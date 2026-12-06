module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, I. Akbarbaglu, M. Asadipour,
   "Convex-Cyclic Weighted Translations On Locally Compact Groups", arXiv:2211.01623,
   https://arxiv.org/abs/2211.01623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.ConvexCyclicity
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.MeasureTheory.Group.WeightedTranslation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2211_01623.Defs

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Papers.arxiv_2211_01623.TheoremA
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Field

/-!
# Example 1: Convex-Cyclic Non-Hypercyclic Weighted Translation on $\mathbb{R}$

This module formalizes Example 2.5 (Example 1) of M. R. Azimi, I. Akbarbaglu, and M. Asadipour,
*Convex-Cyclic Weighted Translations On Locally Compact Groups* (`arXiv:2211.01623`), in Lean
with standard axioms.

For $G = \mathbb{R}$ (modeled multiplicatively as `Multiplicative ℝ`) equipped with Lebesgue
measure, any negative element $g_0 < 0$, and parameters $1 < s < t$, the piecewise weight
$$w(x) = \begin{cases}
  t, & 1 \le x, \\
  -\frac{x}{2} + 1, & -1 < x < 1, \\
  s, & x \le -1
\end{cases}$$
belongs to $\Psi(\mathbb{R})$, $g = \mathrm{ofAdd}(g_0)$ is aperiodic, and for every
$1 \le p < \infty$, the weighted translation operator $T_{g, w}$ on $L^p(\mathbb{R})$ is
convex-transitive and convex-cyclic by Theorem A (with any $\beta \in (s, t)$), while failing
to be hypercyclic or topologically transitive because every forward cocycle product is bounded
below by $(1 / 2)^{M_0}$ with $M_0 = \lfloor 1 / (-g_0) \rfloor + 1$.

## Main declarations

- `Papers.arxiv_2211_01623.example1WeightFun`,
  `Papers.arxiv_2211_01623.example1Weight`: the piecewise weight function $w$ on
  `Multiplicative ℝ` and its bundled `PsiWeight` for $1 < s < t$.
- `Papers.arxiv_2211_01623.example1_aperiodic`: proof that `Multiplicative.ofAdd g₀` is
  aperiodic whenever $g_0 < 0$.
- `Papers.arxiv_2211_01623.example1_isConvexTransitive_and_isConvexCyclic`: convex-transitivity
  and convex-cyclicity of $T_{g, w}$ on $L^p(\mathbb{R})$ ($1 \le p < \infty$) via Theorem A.
- `Papers.arxiv_2211_01623.example1_norm_pow_ge`,
  `Papers.arxiv_2211_01623.example1_not_isHypercyclic`,
  `Papers.arxiv_2211_01623.example1_not_isTopologicallyTransitive`: uniform lower bound on
  $\Vert T_{g, w}^n f \Vert_p$ and failure of hypercyclicity and topological transitivity.
- `Papers.arxiv_2211_01623.example1_summary`: combined statement summarizing all properties of
  Example 1.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 559--576, first
`\begin{example}`):

- Piecewise weight $w$ on $\mathbb{R}$ for $1 < s < t$: `example1WeightFun`, `example1Weight`.
- Aperiodicity of $g < 0$: `example1_aperiodic`.
- Convex-cyclicity (and convex-transitivity) on $L^p(\mathbb{R})$ via Theorem 2.1 (Theorem A):
  `example1_isConvexTransitive_and_isConvexCyclic`, `example1_isConvexTransitive`,
  `example1_isConvexCyclic`.
- Failure of hypercyclicity (and topological transitivity): `example1_norm_pow_ge`,
  `example1_not_isHypercyclic`, `example1_not_isTopologicallyTransitive`, `example1_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_01623

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Piecewise Weight Construction and Bounds -/

section WeightConstruction

/-- Piecewise weight function $w$ on `Multiplicative ℝ` for parameters $s, t \in \mathbb{R}$,
given in additive coordinates $r = \mathrm{toAdd}(x)$ by $t$ for $1 \le r$, $-r / 2 + 1$ for
$-1 < r < 1$, and $s$ for $r \le -1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def example1WeightFun (s t : ℝ) (x : Multiplicative ℝ) : ℝ :=
  let r := Multiplicative.toAdd x
  if 1 ≤ r then t else if -1 < r then -r / 2 + 1 else s

/-- Definitional equality for `example1WeightFun`. -/
lemma example1WeightFun_def (s t : ℝ) :
    example1WeightFun s t = fun x : Multiplicative ℝ ↦
      let r := Multiplicative.toAdd x
      if 1 ≤ r then t else if -1 < r then -r / 2 + 1 else s :=
  rfl

/-- Pointwise evaluation of `example1WeightFun`. -/
@[simp, grind =]
lemma example1WeightFun_apply (s t : ℝ) (x : Multiplicative ℝ) :
    example1WeightFun s t x =
      if 1 ≤ Multiplicative.toAdd x then t
      else if -1 < Multiplicative.toAdd x then -(Multiplicative.toAdd x) / 2 + 1 else s :=
  rfl

/-- On the ray $1 \le \mathrm{toAdd}(x)$, `example1WeightFun s t x` equals $t$. -/
lemma example1WeightFun_of_one_le {s t : ℝ} {x : Multiplicative ℝ}
    (hx : 1 ≤ Multiplicative.toAdd x) :
    example1WeightFun s t x = t := by
  rw [example1WeightFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- On the open interval $-1 < \mathrm{toAdd}(x) < 1$, `example1WeightFun s t x` equals
$-\mathrm{toAdd}(x) / 2 + 1$. -/
lemma example1WeightFun_of_lt_one_of_neg_one_lt {s t : ℝ} {x : Multiplicative ℝ}
    (hx1 : Multiplicative.toAdd x < 1) (hx2 : -1 < Multiplicative.toAdd x) :
    example1WeightFun s t x = -(Multiplicative.toAdd x) / 2 + 1 := by
  rw [example1WeightFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1),
    ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]

/-- On the ray $\mathrm{toAdd}(x) \le -1$, `example1WeightFun s t x` equals $s$. -/
lemma example1WeightFun_of_le_neg_one {s t : ℝ} {x : Multiplicative ℝ}
    (hx : Multiplicative.toAdd x ≤ -1) :
    example1WeightFun s t x = s := by
  have hx1 : ¬ (1 ≤ Multiplicative.toAdd x) := by linarith
  have hx2 : ¬ (-1 < Multiplicative.toAdd x) := not_lt.mpr hx
  rw [example1WeightFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx2]

/-- Borel measurability of `example1WeightFun s t` on `Multiplicative ℝ`. -/
lemma example1WeightFun_measurable (s t : ℝ) :
    Measurable (example1WeightFun s t) := by
  have hr : Measurable (Multiplicative.toAdd : Multiplicative ℝ → ℝ) :=
    continuous_toAdd.measurable
  have hset1 : MeasurableSet {x : Multiplicative ℝ | 1 ≤ Multiplicative.toAdd x} :=
    measurableSet_Ici.preimage hr
  have hset2 : MeasurableSet {x : Multiplicative ℝ | -1 < Multiplicative.toAdd x} :=
    measurableSet_Ioi.preimage hr
  have hmid : Measurable (fun x : Multiplicative ℝ ↦ -(Multiplicative.toAdd x) / 2 + 1) :=
    (hr.neg.div_const 2).add_const 1
  have heq : example1WeightFun s t =
      fun x ↦ if 1 ≤ Multiplicative.toAdd x then t
        else if -1 < Multiplicative.toAdd x then -(Multiplicative.toAdd x) / 2 + 1 else s :=
    funext (example1WeightFun_apply s t)
  rw [heq]
  exact Measurable.ite hset1 measurable_const (Measurable.ite hset2 hmid measurable_const)

/-- Lebesgue measure on $\mathbb{R}$ viewed as a Haar measure on `Multiplicative ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def multiplicativeRealVolume : Measure (Multiplicative ℝ) :=
  (volume : Measure ℝ)

/-- Definitional equality for `multiplicativeRealVolume`. -/
lemma multiplicativeRealVolume_def :
    multiplicativeRealVolume = (volume : Measure ℝ) :=
  rfl

instance instIsMulLeftInvariantMultiplicativeRealVolume :
    multiplicativeRealVolume.IsMulLeftInvariant :=
  TauCeti.instIsMulLeftInvariantMultiplicative (volume : Measure ℝ)

instance instIsFiniteMeasureOnCompactsMultiplicativeRealVolume :
    IsFiniteMeasureOnCompacts multiplicativeRealVolume :=
  TauCeti.instIsFiniteMeasureOnCompactsMultiplicative (volume : Measure ℝ)

instance instIsOpenPosMeasureMultiplicativeRealVolume :
    multiplicativeRealVolume.IsOpenPosMeasure :=
  TauCeti.instIsOpenPosMeasureMultiplicative (volume : Measure ℝ)

instance instRegularMultiplicativeRealVolume :
    multiplicativeRealVolume.Regular :=
  (inferInstance : (volume : Measure ℝ).Regular)

instance instSigmaFiniteMultiplicativeRealVolume :
    SigmaFinite multiplicativeRealVolume :=
  (inferInstance : SigmaFinite (volume : Measure ℝ))

/-- Lebesgue-a.e. strong measurability of `example1WeightFun s t` on `Multiplicative ℝ`. -/
lemma example1WeightFun_aestronglyMeasurable (s t : ℝ) :
    AEStronglyMeasurable (example1WeightFun s t) multiplicativeRealVolume :=
  (example1WeightFun_measurable s t).aestronglyMeasurable

/-- Global lower bound $\min(s, 1 / 2) \le w(x)$ for $1 < s < t$. -/
lemma example1WeightFun_ge {s t : ℝ} (hst : s < t) (x : Multiplicative ℝ) :
    min s (1 / 2) ≤ example1WeightFun s t x := by
  by_cases hx1 : 1 ≤ Multiplicative.toAdd x
  · rw [example1WeightFun_of_one_le hx1]
    exact (min_le_left s (1 / 2)).trans hst.le
  · push Not at hx1
    by_cases hx2 : -1 < Multiplicative.toAdd x
    · rw [example1WeightFun_of_lt_one_of_neg_one_lt hx1 hx2]
      exact (min_le_right s (1 / 2)).trans (by linarith)
    · push Not at hx2
      rw [example1WeightFun_of_le_neg_one hx2]
      exact min_le_left s (1 / 2)

/-- Strict positivity $0 < w(x)$ everywhere on `Multiplicative ℝ` for $1 < s < t$. -/
lemma example1WeightFun_pos {s t : ℝ} (hs : 1 < s) (hst : s < t) (x : Multiplicative ℝ) :
    0 < example1WeightFun s t x := by
  have hmin : (0 : ℝ) < min s (1 / 2) := lt_min (zero_lt_one.trans hs) (by norm_num)
  exact hmin.trans_le (example1WeightFun_ge hst x)

/-- Global upper bound $w(x) \le \max(t, 3 / 2)$ for $1 < s < t$. -/
lemma example1WeightFun_le {s t : ℝ} (hst : s < t) (x : Multiplicative ℝ) :
    example1WeightFun s t x ≤ max t (3 / 2) := by
  by_cases hx1 : 1 ≤ Multiplicative.toAdd x
  · rw [example1WeightFun_of_one_le hx1]
    exact le_max_left t (3 / 2)
  · push Not at hx1
    by_cases hx2 : -1 < Multiplicative.toAdd x
    · rw [example1WeightFun_of_lt_one_of_neg_one_lt hx1 hx2]
      exact (by linarith : -(Multiplicative.toAdd x) / 2 + 1 ≤ 3 / 2).trans (le_max_right t (3 / 2))
    · push Not at hx2
      rw [example1WeightFun_of_le_neg_one hx2]
      exact hst.le.trans (le_max_left t (3 / 2))

/-- Bundled weight $w \in \Psi(\mathbb{R})$ for Example 1 with parameters $1 < s < t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def example1Weight {s t : ℝ} (hs : 1 < s) (hst : s < t) :
    PsiWeight (Multiplicative ℝ) multiplicativeRealVolume where
  toFun := example1WeightFun s t
  aestronglyMeasurable' := example1WeightFun_aestronglyMeasurable s t
  pos' := example1WeightFun_pos hs hst
  exists_le' := ⟨max t (3 / 2), example1WeightFun_le hst⟩

/-- Definitional equality for `example1Weight`. -/
lemma example1Weight_def {s t : ℝ} (hs : 1 < s) (hst : s < t) :
    (example1Weight hs hst).toFun = example1WeightFun s t :=
  rfl

/-- Pointwise evaluation of `example1Weight`. -/
@[simp, grind =]
lemma example1Weight_apply {s t : ℝ} (hs : 1 < s) (hst : s < t) (x : Multiplicative ℝ) :
    example1Weight hs hst x = example1WeightFun s t x :=
  rfl

end WeightConstruction

/-! ### 2. Aperiodicity and Convex-Cyclicity via Theorem A -/

section ConvexCyclicity

private lemma toAdd_mul_inv_pow (g₀ : ℝ) (i : ℕ) (x : Multiplicative ℝ) :
    Multiplicative.toAdd (x * ((Multiplicative.ofAdd g₀) ^ i)⁻¹) =
      Multiplicative.toAdd x - (i : ℝ) * g₀ := by
  rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, sub_eq_add_neg]

private lemma toAdd_mul_inv_inv_pow (g₀ : ℝ) (i : ℕ) (x : Multiplicative ℝ) :
    Multiplicative.toAdd (x * (((Multiplicative.ofAdd g₀)⁻¹) ^ i)⁻¹) =
      Multiplicative.toAdd x + (i : ℝ) * g₀ := by
  rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_inv, toAdd_ofAdd, nsmul_eq_mul, mul_neg, neg_neg]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

private lemma backwardProduct_le_on_toAdd_le {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (b : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (m : ℕ) (x : Multiplicative ℝ),
      Multiplicative.toAdd x ≤ b →
      backwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun m x ≤ C₁ * s ^ m := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b + 1) / (-g₀))
  have hneg_g₀ : 0 < -g₀ := neg_pos.mpr hg₀
  have hN₁_bound : b + (N₁ : ℝ) * g₀ ≤ -1 := by
    have hmul : b + 1 < (N₁ : ℝ) * (-g₀) := (div_lt_iff₀ hneg_g₀).mp hN₁
    linarith
  let M : ℝ := max t (3 / 2)
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hM_ge_s : s ≤ M := hst.le.trans (le_max_left t (3 / 2))
  have hMs_ge_one : 1 ≤ M / s := (one_le_div hs_pos).mpr hM_ge_s
  refine ⟨(M / s) ^ N₁, pow_pos (div_pos (hs_pos.trans_le hM_ge_s) hs_pos) N₁, fun m x hxb ↦ ?_⟩
  rw [backwardProduct_eq_prod_diracConv]
  have hfac : ∀ i ∈ Finset.Icc 1 m,
      diracConv (example1Weight hs hst).toFun
        ((Multiplicative.ofAdd g₀)⁻¹ ^ i) x ≤
        s * (if i < N₁ then M / s else 1) := by
    intro i _
    rw [diracConv_apply, example1Weight_def]
    by_cases hi : i < N₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, mul_div_cancel₀ _ hs_pos.ne']
      exact example1WeightFun_le hst _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_one]
      have hi_ge : (N₁ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (not_lt.mp hi)
      have harg : Multiplicative.toAdd (x * (((Multiplicative.ofAdd g₀)⁻¹) ^ i)⁻¹) ≤ -1 := by
        rw [toAdd_mul_inv_inv_pow]
        nlinarith
      exact (example1WeightFun_of_le_neg_one harg).le
  have hprod_le : (∏ i ∈ Finset.Icc 1 m,
      diracConv (example1Weight hs hst).toFun
        ((Multiplicative.ofAdd g₀)⁻¹ ^ i) x) ≤
      ∏ i ∈ Finset.Icc 1 m, (s * (if i < N₁ then M / s else 1)) := by
    refine finset_prod_le_prod_nonneg (Finset.Icc 1 m) (fun i _ ↦ ?_) hfac
    rw [diracConv_apply, example1Weight_def]
    exact (example1WeightFun_pos hs hst _).le
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    mul_comm (s ^ m)] at hprod_le
  refine hprod_le.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs_pos.le m))
  refine pow_le_pow_right₀ hMs_ge_one ?_
  have hsub : (Finset.Icc 1 m).filter (· < N₁) ⊆ Finset.range N₁ := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range N₁)

private lemma forwardProduct_ge_on_le_toAdd {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (a : ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (m : ℕ) (x : Multiplicative ℝ),
      a ≤ Multiplicative.toAdd x →
      C₂ * t ^ m ≤ forwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun m x := by
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((1 - a) / (-g₀))
  have hneg_g₀ : 0 < -g₀ := neg_pos.mpr hg₀
  have hN₂_bound : 1 ≤ a - (N₂ : ℝ) * g₀ := by
    have hmul : 1 - a < (N₂ : ℝ) * (-g₀) := (div_lt_iff₀ hneg_g₀).mp hN₂
    linarith
  let m₀ : ℝ := min s (1 / 2)
  have hm₀_pos : 0 < m₀ := lt_min (zero_lt_one.trans hs) (by norm_num)
  have ht_pos : 0 < t := (zero_lt_one.trans hs).trans hst
  have hm₀_le_t : m₀ ≤ t := (min_le_left s (1 / 2)).trans hst.le
  have hm₀t_le_one : m₀ / t ≤ 1 := (div_le_one ht_pos).mpr hm₀_le_t
  refine ⟨(m₀ / t) ^ N₂, pow_pos (div_pos hm₀_pos ht_pos) N₂, fun m x hxa ↦ ?_⟩
  rw [forwardProduct_eq_prod_diracConv]
  have hfac : ∀ i ∈ Finset.range m,
      t * (if i < N₂ then m₀ / t else 1) ≤
        diracConv (example1Weight hs hst).toFun
          ((Multiplicative.ofAdd g₀) ^ i) x := by
    intro i _
    rw [diracConv_apply, example1Weight_def]
    by_cases hi : i < N₂
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, mul_div_cancel₀ _ ht_pos.ne']
      exact example1WeightFun_ge hst _
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_one]
      have hi_ge : (N₂ : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (not_lt.mp hi)
      have harg : 1 ≤ Multiplicative.toAdd (x * ((Multiplicative.ofAdd g₀) ^ i)⁻¹) := by
        rw [toAdd_mul_inv_pow]
        nlinarith
      exact (example1WeightFun_of_one_le harg).ge
  have hprod_ge : (∏ i ∈ Finset.range m, (t * (if i < N₂ then m₀ / t else 1))) ≤
      ∏ i ∈ Finset.range m,
        diracConv (example1Weight hs hst).toFun
          ((Multiplicative.ofAdd g₀) ^ i) x := by
    refine finset_prod_le_prod_nonneg (Finset.range m) (fun i _ ↦ ?_) hfac
    split_ifs <;> positivity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    mul_comm (t ^ m)] at hprod_ge
  refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht_pos.le m)).trans hprod_ge
  refine pow_le_pow_of_le_one (div_nonneg hm₀_pos.le ht_pos.le) hm₀t_le_one ?_
  have hsub : (Finset.range m).filter (· < N₂) ⊆ Finset.range N₂ := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range N₂)

/-- For any negative real number $g_0 < 0$, $g = \mathrm{ofAdd}(g_0)$ belongs to the aperiodic
elements $\mathfrak{AP}(\mathbb{R})$ of `Multiplicative ℝ`. -/
theorem example1_aperiodic {g₀ : ℝ} (hg₀ : g₀ < 0) :
    Multiplicative.ofAdd g₀ ∈ aperiodicElements (Multiplicative ℝ) :=
  MeasureTheory.isAperiodicElement_multiplicative_real_of_ne_zero hg₀.ne

/-- **Example 1 (convex-transitivity and convex-cyclicity)**: for $1 < s < t$, $g_0 < 0$, and
$1 \le p < \infty$, the weighted translation operator $T_{g, w}$ on
$L^p(\mathrm{Multiplicative}\ \mathbb{R}, \mathrm{volume})$ is both convex-transitive and
convex-cyclic. -/
theorem example1_isConvexTransitive_and_isConvexCyclic {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dynamics.IsConvexTransitive
        (weightedTranslation multiplicativeRealVolume p
          (Multiplicative.ofAdd g₀) (example1Weight hs hst)) ∧
      Dynamics.IsConvexCyclic
        (weightedTranslation multiplicativeRealVolume p
          (Multiplicative.ofAdd g₀) (example1Weight hs hst)) := by
  let β : ℝ := (s + t) / 2
  have hsβ : s < β := by dsimp [β]; linarith
  have hβt : β < t := by dsimp [β]; linarith
  have hβ : 1 < β := hs.trans hsβ
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have ht_pos : 0 < t := hβ_pos.trans hβt
  refine theoremA_gt_one multiplicativeRealVolume p hp
    (Multiplicative.ofAdd g₀) (example1Weight hs hst) hβ fun K hK_comp _ ↦ ?_
  have hK_img : IsCompact (Multiplicative.toAdd '' K) := hK_comp.image continuous_toAdd
  obtain ⟨a, ha⟩ := hK_img.bddBelow
  obtain ⟨b, hb⟩ := hK_img.bddAbove
  obtain ⟨C₁, hC₁_pos, hback⟩ := backwardProduct_le_on_toAdd_le hs hst hg₀ b
  obtain ⟨C₂, hC₂_pos, hfwd⟩ := forwardProduct_ge_on_le_toAdd hs hst hg₀ a
  let n : ℕ → ℕ := fun k ↦ k + 1
  let B : ℕ → Set (Multiplicative ℝ) := fun _ ↦ K
  refine ⟨n, B, fun _ _ hab ↦ Nat.add_lt_add_right hab 1,
    fun _ ↦ ⟨Set.Subset.rfl, hK_comp.measurableSet⟩, ?_, ?_, ?_⟩
  · simp [B]
  · have hnorm_le : ∀ k : ℕ,
        eLpNorm ((B k).indicator (fun x : Multiplicative ℝ ↦
          β⁻¹ ^ (n k) *
            backwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun (n k) x))
          ∞ multiplicativeRealVolume ≤
          ENNReal.ofReal (C₁ * (s / β) ^ (k + 1)) := by
      intro k
      rw [eLpNorm_exponent_top]
      · refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
        by_cases hxK : x ∈ K
        · have hx_le : backwardProduct (Multiplicative.ofAdd g₀)
              (example1Weight hs hst).toFun (k + 1) x ≤ C₁ * s ^ (k + 1) :=
            hback (k + 1) x (hb ⟨x, hxK, rfl⟩)
          have hval_nonneg : 0 ≤ β⁻¹ ^ (k + 1) *
              backwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun (k + 1) x :=
            mul_nonneg (pow_nonneg (inv_nonneg.mpr hβ_pos.le) _)
              (backwardProduct_pos _ (example1WeightFun_pos hs hst) _ _).le
          have hval_le : β⁻¹ ^ (k + 1) *
              backwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun (k + 1) x ≤
              C₁ * (s / β) ^ (k + 1) := by
            calc β⁻¹ ^ (k + 1) *
                  backwardProduct (Multiplicative.ofAdd g₀)
                    (example1Weight hs hst).toFun (k + 1) x
                ≤ β⁻¹ ^ (k + 1) * (C₁ * s ^ (k + 1)) :=
                  mul_le_mul_of_nonneg_left hx_le (pow_nonneg (inv_nonneg.mpr hβ_pos.le) _)
              _ = C₁ * (s / β) ^ (k + 1) := by
                  rw [div_eq_mul_inv, mul_pow]
                  ring
          dsimp [B, n]
          rw [Set.indicator_of_mem hxK, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hval_nonneg]
          exact ENNReal.ofReal_le_ofReal hval_le
        · dsimp [B]
          rw [Set.indicator_of_notMem hxK, eNorm_zero]
          exact zero_le
      · exact ((aestronglyMeasurable_backwardProduct _ _
          (example1WeightFun_aestronglyMeasurable s t) _).const_mul _).indicator
          hK_comp.measurableSet
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C₁ * (s / β) ^ (k + 1)))
        atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hpow : Tendsto (fun k : ℕ ↦ (s / β) ^ (k + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs_pos.le hβ_pos.le)
          ((div_lt_one hβ_pos).mpr hsβ)).comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim_rhs (fun _ ↦ zero_le) hnorm_le
  · have hfwd_meas : ∀ m : ℕ, Measurable
        (forwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun m) := by
      intro m
      induction m with
      | zero =>
        have h0 : forwardProduct (Multiplicative.ofAdd g₀)
            (example1Weight hs hst).toFun 0 = fun _ ↦ 1 :=
          funext (forwardProduct_zero _ _)
        rw [h0]
        exact measurable_const
      | succ m ih =>
        have heq : forwardProduct (Multiplicative.ofAdd g₀)
            (example1Weight hs hst).toFun (m + 1) =
            fun x ↦ forwardProduct (Multiplicative.ofAdd g₀)
              (example1Weight hs hst).toFun m x *
              example1WeightFun s t (x * ((Multiplicative.ofAdd g₀) ^ m)⁻¹) := by
          ext x
          rw [forwardProduct_succ, diracConv_apply, example1Weight_def]
        rw [heq]
        exact ih.mul ((example1WeightFun_measurable s t).comp (measurable_mul_const _))
    have hnorm_le : ∀ k : ℕ,
        eLpNorm ((B k).indicator (fun x : Multiplicative ℝ ↦
          β ^ (n k) *
            (forwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun (n k) x)⁻¹))
          ∞ multiplicativeRealVolume ≤
          ENNReal.ofReal (C₂⁻¹ * (β / t) ^ (k + 1)) := by
      intro k
      rw [eLpNorm_exponent_top]
      · refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
        by_cases hxK : x ∈ K
        · have hx_ge : C₂ * t ^ (k + 1) ≤
              forwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun (k + 1) x :=
            hfwd (k + 1) x (ha ⟨x, hxK, rfl⟩)
          have hfwd_pos : 0 <
              forwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun (k + 1) x :=
            forwardProduct_pos _ (example1WeightFun_pos hs hst) _ _
          have hval_nonneg : 0 ≤ β ^ (k + 1) *
              (forwardProduct (Multiplicative.ofAdd g₀)
                (example1Weight hs hst).toFun (k + 1) x)⁻¹ :=
            mul_nonneg (pow_nonneg hβ_pos.le _) (inv_nonneg.mpr hfwd_pos.le)
          have hinv_le :
              (forwardProduct (Multiplicative.ofAdd g₀)
                (example1Weight hs hst).toFun (k + 1) x)⁻¹ ≤
                (C₂ * t ^ (k + 1))⁻¹ :=
            inv_anti₀ (mul_pos hC₂_pos (pow_pos ht_pos _)) hx_ge
          have hval_le : β ^ (k + 1) *
              (forwardProduct (Multiplicative.ofAdd g₀)
                (example1Weight hs hst).toFun (k + 1) x)⁻¹ ≤
              C₂⁻¹ * (β / t) ^ (k + 1) := by
            calc β ^ (k + 1) *
                  (forwardProduct (Multiplicative.ofAdd g₀)
                    (example1Weight hs hst).toFun (k + 1) x)⁻¹
                ≤ β ^ (k + 1) * (C₂ * t ^ (k + 1))⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hβ_pos.le _)
              _ = C₂⁻¹ * (β / t) ^ (k + 1) := by
                  rw [mul_inv, div_eq_mul_inv, mul_pow]
                  ring
          dsimp [B, n]
          rw [Set.indicator_of_mem hxK, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hval_nonneg]
          exact ENNReal.ofReal_le_ofReal hval_le
        · dsimp [B]
          rw [Set.indicator_of_notMem hxK, eNorm_zero]
          exact zero_le
      · exact (((hfwd_meas (n k)).inv.const_mul _).aestronglyMeasurable).indicator
          hK_comp.measurableSet
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C₂⁻¹ * (β / t) ^ (k + 1)))
        atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hpow : Tendsto (fun k : ℕ ↦ (β / t) ^ (k + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hβ_pos.le ht_pos.le)
          ((div_lt_one ht_pos).mpr hβt)).comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim_rhs (fun _ ↦ zero_le) hnorm_le

/-- Convex-transitivity of $T_{g, w}$ in Example 1. -/
theorem example1_isConvexTransitive {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dynamics.IsConvexTransitive
      (weightedTranslation multiplicativeRealVolume p
        (Multiplicative.ofAdd g₀) (example1Weight hs hst)) :=
  (example1_isConvexTransitive_and_isConvexCyclic hs hst hg₀ p hp).1

/-- Convex-cyclicity of $T_{g, w}$ in Example 1. -/
theorem example1_isConvexCyclic {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dynamics.IsConvexCyclic
      (weightedTranslation multiplicativeRealVolume p
        (Multiplicative.ofAdd g₀) (example1Weight hs hst)) :=
  (example1_isConvexTransitive_and_isConvexCyclic hs hst hg₀ p hp).2

end ConvexCyclicity

/-! ### 3. Failure of Hypercyclicity and Topological Transitivity -/

section NonHypercyclic

private lemma example1WeightFun_ge_one_of_not_Ioo {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {x : Multiplicative ℝ}
    (hx : ¬ (0 < Multiplicative.toAdd x ∧ Multiplicative.toAdd x < 1)) :
    1 ≤ example1WeightFun s t x := by
  by_cases hx1 : 1 ≤ Multiplicative.toAdd x
  · rw [example1WeightFun_of_one_le hx1]
    exact (hs.trans hst).le
  · push Not at hx1
    have hx0 : Multiplicative.toAdd x ≤ 0 := by
      by_contra! hpos
      exact hx ⟨hpos, hx1⟩
    by_cases hx2 : -1 < Multiplicative.toAdd x
    · rw [example1WeightFun_of_lt_one_of_neg_one_lt hx1 hx2]
      linarith
    · push Not at hx2
      rw [example1WeightFun_of_le_neg_one hx2]
      exact hs.le

private lemma example1_forwardProduct_ge {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (n : ℕ) (x : Multiplicative ℝ) :
    (1 / 2 : ℝ) ^ (Nat.floor (1 / (-g₀)) + 1) ≤
      forwardProduct (Multiplicative.ofAdd g₀) (example1Weight hs hst).toFun n x := by
  let M₀ : ℕ := Nat.floor (1 / (-g₀)) + 1
  have hneg_g₀ : 0 < -g₀ := neg_pos.mpr hg₀
  have hM₀_gt : 1 < (M₀ : ℝ) * (-g₀) := by
    have hfl : 1 / (-g₀) < (M₀ : ℝ) := by
      dsimp [M₀]
      exact_mod_cast Nat.lt_floor_add_one (1 / (-g₀))
    exact (div_lt_iff₀ hneg_g₀).mp hfl
  let S : Finset ℕ := (Finset.range n).filter fun i : ℕ ↦
    0 < Multiplicative.toAdd x - (i : ℝ) * g₀ ∧ Multiplicative.toAdd x - (i : ℝ) * g₀ < 1
  have hS_card : S.card ≤ M₀ := by
    by_cases hS_ne : S.Nonempty
    · let a : ℕ := S.min' hS_ne
      have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
      have ha_prop := (Finset.mem_filter.mp ha_mem).2
      by_contra! hgt
      have hnot_sub : ¬ (S ⊆ Finset.Ico a (a + M₀)) := by
        intro hsub
        have hle := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico a (a + M₀))
        rw [Nat.add_sub_cancel_left] at hle
        omega
      obtain ⟨b, hb_mem, hb_not⟩ := Finset.not_subset.mp hnot_sub
      have ha_le_b : a ≤ b := Finset.min'_le S b hb_mem
      have hb_ge : a + M₀ ≤ b := by
        rw [Finset.mem_Ico] at hb_not
        omega
      have hb_prop := (Finset.mem_filter.mp hb_mem).2
      have hdiff_lt : ((b : ℝ) - (a : ℝ)) * (-g₀) < 1 := by
        have : ((b : ℝ) - (a : ℝ)) * (-g₀) =
            (Multiplicative.toAdd x - (b : ℝ) * g₀) -
              (Multiplicative.toAdd x - (a : ℝ) * g₀) := by ring
        linarith [hb_prop.1, ha_prop.2]
      have hcast : (M₀ : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have hnat : (a : ℝ) + (M₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge
        linarith
      have hdiff_gt : 1 < ((b : ℝ) - (a : ℝ)) * (-g₀) :=
        hM₀_gt.trans_le (mul_le_mul_of_nonneg_right hcast hneg_g₀.le)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.card_empty]
      exact Nat.zero_le M₀
  rw [forwardProduct_eq_prod_diracConv]
  have hfac : ∀ i ∈ Finset.range n,
      (if i ∈ S then (1 / 2 : ℝ) else 1) ≤
        diracConv (example1Weight hs hst).toFun
          ((Multiplicative.ofAdd g₀) ^ i) x := by
    intro i hi
    rw [diracConv_apply, example1Weight_def]
    by_cases hiS : i ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiS h]
      have hmin : (1 / 2 : ℝ) ≤ min s (1 / 2) := le_min (by linarith) le_rfl
      exact hmin.trans (example1WeightFun_ge hst _)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiS]
      have hnot_Ioo : ¬ (0 < Multiplicative.toAdd (x * ((Multiplicative.ofAdd g₀) ^ i)⁻¹) ∧
          Multiplicative.toAdd (x * ((Multiplicative.ofAdd g₀) ^ i)⁻¹) < 1) := by
        rw [toAdd_mul_inv_pow]
        intro hIoo
        exact hiS (Finset.mem_filter.mpr ⟨hi, hIoo⟩)
      exact example1WeightFun_ge_one_of_not_Ioo hs hst hnot_Ioo
  have hprod_ge : (∏ i ∈ Finset.range n, (if i ∈ S then (1 / 2 : ℝ) else 1)) ≤
      ∏ i ∈ Finset.range n,
        diracConv (example1Weight hs hst).toFun
          ((Multiplicative.ofAdd g₀) ^ i) x := by
    refine finset_prod_le_prod_nonneg (Finset.range n) (fun i _ ↦ ?_) hfac
    split_ifs <;> norm_num
  have hS_sub : S ⊆ Finset.range n := Finset.filter_subset _ _
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS_sub, Finset.prod_const] at hprod_ge
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hS_card).trans hprod_ge

/-- Every iterate $T_{g, w}^n$ in Example 1 satisfies the uniform norm lower bound
$(1 / 2)^{\lfloor 1 / (-g_0) \rfloor + 1} \Vert f \Vert_p \le \Vert T_{g, w}^n f \Vert_p$. -/
theorem example1_norm_pow_ge {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    (f : Lp ℂ p multiplicativeRealVolume) :
    (1 / 2 : ℝ) ^ (Nat.floor (1 / (-g₀)) + 1) * ‖f‖ ≤
      ‖((weightedTranslation multiplicativeRealVolume p
        (Multiplicative.ofAdd g₀) (example1Weight hs hst) ^ n) f)‖ := by
  let c : ℝ := (1 / 2 : ℝ) ^ (Nat.floor (1 / (-g₀)) + 1)
  have hc_nonneg : 0 ≤ c := by dsimp [c]; positivity
  let T := weightedTranslation multiplicativeRealVolume p
    (Multiplicative.ofAdd g₀) (example1Weight hs hst)
  have hae : ∀ᵐ x ∂multiplicativeRealVolume,
      ‖((c : ℝ) : ℂ) * (f : Multiplicative ℝ → ℂ) (x * ((Multiplicative.ofAdd g₀) ^ n)⁻¹)‖ ≤
        ‖(((T ^ n) f : Lp ℂ p multiplicativeRealVolume) :
          Multiplicative ℝ → ℂ) x‖ := by
    filter_upwards [weightedTranslation_pow_ae_eq multiplicativeRealVolume p
      (Multiplicative.ofAdd g₀) (example1Weight hs hst) n f] with x hx
    dsimp [T]
    rw [hx, diracConv_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc_nonneg, example1Weight_def,
      Real.norm_of_nonneg (forwardProduct_pos _ (example1WeightFun_pos hs hst) _ _).le,
      ← example1Weight_def hs hst]
    exact mul_le_mul_of_nonneg_right (example1_forwardProduct_ge hs hst hg₀ n x) (norm_nonneg _)
  have hf_shift_meas : AEStronglyMeasurable
      (fun x : Multiplicative ℝ ↦
        ((c : ℝ) : ℂ) * (f : Multiplicative ℝ → ℂ) (x * ((Multiplicative.ofAdd g₀) ^ n)⁻¹))
      multiplicativeRealVolume :=
    ((Lp.aestronglyMeasurable f).comp_measurePreserving
      (measurePreserving_mul_right multiplicativeRealVolume
        ((Multiplicative.ofAdd g₀) ^ n)⁻¹)).const_mul ((c : ℝ) : ℂ)
  have heLp_le :
      eLpNorm (fun x : Multiplicative ℝ ↦
        ((c : ℝ) : ℂ) * (f : Multiplicative ℝ → ℂ) (x * ((Multiplicative.ofAdd g₀) ^ n)⁻¹))
        p multiplicativeRealVolume ≤
      eLpNorm (((T ^ n) f : Lp ℂ p multiplicativeRealVolume) :
        Multiplicative ℝ → ℂ) p multiplicativeRealVolume :=
    eLpNorm_mono_ae hf_shift_meas hae
  have hsmul :
      eLpNorm (fun x : Multiplicative ℝ ↦
        ((c : ℝ) : ℂ) * (f : Multiplicative ℝ → ℂ) (x * ((Multiplicative.ofAdd g₀) ^ n)⁻¹))
        p multiplicativeRealVolume =
      ENNReal.ofReal c * eLpNorm (f : Multiplicative ℝ → ℂ) p multiplicativeRealVolume := by
    have hcongr : (fun x : Multiplicative ℝ ↦
        ((c : ℝ) : ℂ) * (f : Multiplicative ℝ → ℂ) (x * ((Multiplicative.ofAdd g₀) ^ n)⁻¹)) =
        ((c : ℝ) : ℂ) • ((f : Multiplicative ℝ → ℂ) ∘
          fun x : Multiplicative ℝ ↦ x * ((Multiplicative.ofAdd g₀) ^ n)⁻¹) :=
      rfl
    have henorm_c : ‖((c : ℝ) : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
    rw [hcongr, eLpNorm_const_smul, henorm_c,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
        (measurePreserving_mul_right multiplicativeRealVolume
          ((Multiplicative.ofAdd g₀) ^ n)⁻¹)]
  rw [hsmul] at heLp_le
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top ((T ^ n) f)) heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg, ← Lp.norm_def, ← Lp.norm_def] at hreal
  exact hreal

/-- **Example 1 (non-hypercyclicity)**: for $1 < s < t$, $g_0 < 0$, and $1 \le p < \infty$, the
weighted translation operator $T_{g, w}$ on
$L^p(\mathrm{Multiplicative}\ \mathbb{R}, \mathrm{volume})$ is not hypercyclic. -/
theorem example1_not_isHypercyclic {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ Dynamics.IsHypercyclic
      (weightedTranslation multiplicativeRealVolume p
        (Multiplicative.ofAdd g₀) (example1Weight hs hst)) := by
  let T := weightedTranslation multiplicativeRealVolume p
    (Multiplicative.ofAdd g₀) (example1Weight hs hst)
  let c : ℝ := (1 / 2 : ℝ) ^ (Nat.floor (1 / (-g₀)) + 1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  intro hT
  obtain ⟨f₀, hf₀_dense⟩ := Dynamics.isHypercyclic_iff.mp hT
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    let S : Set (Multiplicative ℝ) :=
      {x : Multiplicative ℝ | 0 < Multiplicative.toAdd x ∧ Multiplicative.toAdd x < 1}
    have hS_meas : MeasurableSet S :=
      measurableSet_Ioo.preimage continuous_toAdd.measurable
    have hS_vol : multiplicativeRealVolume S = 1 := by
      change (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) = 1
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    let h₁ : Lp ℂ p multiplicativeRealVolume :=
      indicatorConstLp p hS_meas (by rw [hS_vol]; exact ENNReal.one_ne_top) (1 : ℂ)
    have hh₁_ne : h₁ ≠ 0 := by
      intro hh0
      have hae : (h₁ : Multiplicative ℝ → ℂ) =ᵐ[multiplicativeRealVolume] 0 := by
        rw [hh0]
        exact Lp.coeFn_zero ℂ p multiplicativeRealVolume
      have hind : S.indicator (fun _ : Multiplicative ℝ ↦ (1 : ℂ)) =ᵐ[multiplicativeRealVolume]
          0 :=
        (indicatorConstLp_coeFn (p := p) (hs := hS_meas)
          (hμs := by rw [hS_vol]; exact ENNReal.one_ne_top) (c := (1 : ℂ))).symm.trans hae
      have hnot : ∀ᵐ x ∂multiplicativeRealVolume, x ∉ S := by
        filter_upwards [hind] with x hx hxS
        rw [Set.indicator_of_mem hxS] at hx
        exact one_ne_zero hx
      have hzero : multiplicativeRealVolume S = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr hnot
      rw [hS_vol] at hzero
      exact one_ne_zero hzero
    obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
      Metric.dense_iff.mp hf₀_dense h₁ 1 zero_lt_one
    dsimp only at hy_ball
    rw [h0, map_zero, Metric.mem_ball, dist_zero_left] at hy_ball
    have hh₁_norm : ‖h₁‖ = 1 := by
      rw [norm_indicatorConstLp (hp_ne_zero := (zero_lt_one.trans_le Fact.out).ne')
        (hp_ne_top := hp), Measure.real_def, hS_vol, ENNReal.toReal_one, Real.one_rpow,
        mul_one, norm_one]
    linarith
  have hε_pos : 0 < c * ‖f₀‖ := mul_pos hc_pos (norm_pos_iff.mpr hf₀_ne)
  obtain ⟨_, hy_ball, ⟨n, rfl⟩⟩ :=
    Metric.dense_iff.mp hf₀_dense 0 (c * ‖f₀‖) hε_pos
  rw [Metric.mem_ball, dist_zero_right] at hy_ball
  exact not_lt_of_ge (example1_norm_pow_ge hs hst hg₀ p n f₀) hy_ball

/-- **Example 1 (non-topological-transitivity)**: for $1 < s < t$, $g_0 < 0$, and
$1 \le p < \infty$, the weighted translation operator $T_{g, w}$ on
$L^p(\mathrm{Multiplicative}\ \mathbb{R}, \mathrm{volume})$ is not topologically transitive. -/
theorem example1_not_isTopologicallyTransitive {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ Dynamics.IsTopologicallyTransitive
      (⇑(weightedTranslation multiplicativeRealVolume p
        (Multiplicative.ofAdd g₀) (example1Weight hs hst))) := by
  have hp_fact : Fact (p ≠ ∞) := ⟨hp⟩
  intro hTT
  exact example1_not_isHypercyclic hs hst hg₀ p hp hTT.isHypercyclic

/-- **Example 1 summary**: for $G = \mathbb{R}$ (`Multiplicative ℝ`) with Lebesgue measure, any
$g_0 < 0$, any $1 < s < t$, and any $1 \le p < \infty$, $g = \mathrm{ofAdd}(g_0)$ is aperiodic
and the weighted translation operator $T_{g, w}$ is convex-transitive and convex-cyclic, yet
neither hypercyclic nor topologically transitive. -/
theorem example1_summary {s t : ℝ} (hs : 1 < s) (hst : s < t)
    {g₀ : ℝ} (hg₀ : g₀ < 0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Multiplicative.ofAdd g₀ ∈ aperiodicElements (Multiplicative ℝ) ∧
      Dynamics.IsConvexTransitive
        (weightedTranslation multiplicativeRealVolume p
          (Multiplicative.ofAdd g₀) (example1Weight hs hst)) ∧
      Dynamics.IsConvexCyclic
        (weightedTranslation multiplicativeRealVolume p
          (Multiplicative.ofAdd g₀) (example1Weight hs hst)) ∧
      ¬ Dynamics.IsHypercyclic
        (weightedTranslation multiplicativeRealVolume p
          (Multiplicative.ofAdd g₀) (example1Weight hs hst)) ∧
      ¬ Dynamics.IsTopologicallyTransitive
        (⇑(weightedTranslation multiplicativeRealVolume p
          (Multiplicative.ofAdd g₀) (example1Weight hs hst))) :=
  ⟨example1_aperiodic hg₀,
    (example1_isConvexTransitive_and_isConvexCyclic hs hst hg₀ p hp).1,
    (example1_isConvexTransitive_and_isConvexCyclic hs hst hg₀ p hp).2,
    example1_not_isHypercyclic hs hst hg₀ p hp,
    example1_not_isTopologicallyTransitive hs hst hg₀ p hp⟩

end NonHypercyclic

end Papers.arxiv_2211_01623
