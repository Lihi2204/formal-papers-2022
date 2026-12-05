module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Exponential Linear Independence and Trigonometric Series Uniqueness

This module develops the frequency-density, $L^2[0, \tau]$ exponential linear independence, and
infinite trigonometric series uniqueness results underlying observability and asymptotic error
convergence for infinite-dimensional vibrating flexible structures under standard Lean axioms:

1. **Frequency counting and zero upper uniform frequency density**:
   - The interval frequency counting function `freqCount` and the guarded zero upper uniform
     density predicate `HasZeroUpperFrequencyDensity`, together with its iterated `Filter.limsup`
     equivalence and verification under superlinear, asymptotic-gap, and quadratic growth.
2. **Finite-horizon $L^2[0, \tau]$ linear independence**:
   - Unconditional algebraic linear independence of the two-sided complex exponential system
     `{t ↦ exp(±i ω_j t)}` in $L^2([0, \tau], \mathbb{C})$ and of the real trigonometric system
     `{t ↦ cos(ω_j t), t ↦ sin(ω_j t)}` in $L^2([0, \tau], \mathbb{R})$ for any $\tau > 0$ and any
     sequence of mutually distinct positive frequencies.
3. **Infinite trigonometric series uniqueness on $[0, \infty)$**:
   - Bohr–Fourier ergodic-mean uniqueness for infinite trigonometric series on $[0, \infty)$,
     covering both $\ell^1$-weighted and $\ell^2$-product modal series.

## Main declarations

* `Papers.arxiv_2211_01918.freqCount`,
  `Papers.arxiv_2211_01918.HasZeroUpperFrequencyDensity`,
  `Papers.arxiv_2211_01918.hasZeroUpperFrequencyDensity_iff_limsup`,
  `Papers.arxiv_2211_01918.hasZeroUpperFrequencyDensity_of_tendsto_div_zero`,
  `Papers.arxiv_2211_01918.hasZeroUpperFrequencyDensity_of_tendsto_sub_atTop`,
  `Papers.arxiv_2211_01918.hasZeroUpperFrequencyDensity_of_eventually_quadratic_lower_bound`,
  `Papers.arxiv_2211_01918.hasZeroUpperFrequencyDensity_of_quadratic_lower_bound`,
  `Papers.arxiv_2211_01918.summable_inv_sq_of_eventually_quadratic_lower_bound`,
  `Papers.arxiv_2211_01918.summable_inv_sq_of_quadratic_lower_bound`.
* `Papers.arxiv_2211_01918.expIccLp`, `Papers.arxiv_2211_01918.cosIccLp`,
  `Papers.arxiv_2211_01918.sinIccLp`, `Papers.arxiv_2211_01918.signedExpIccLp`,
  `Papers.arxiv_2211_01918.cosSinIccLp`,
  `Papers.arxiv_2211_01918.linearIndependent_expIccLp`,
  `Papers.arxiv_2211_01918.linearIndependent_signedExpIccLp`,
  `Papers.arxiv_2211_01918.linearIndependent_signedExpIccLp_of_zeroUpperDensity`,
  `Papers.arxiv_2211_01918.linearIndependent_cosSinIccLp`,
  `Papers.arxiv_2211_01918.eq_zero_of_tsum_cos_sin_eq_zero`,
  `Papers.arxiv_2211_01918.eq_zero_of_lp_tsum_cos_sin_eq_zero`.

## Source correspondence

* `root.tex`:
  * Section VI (`\label{sec_beam}`, lines 465–474): frequency counting function
    $Q[a, b)$, zero upper uniform density, and $L^2[0, \tau]$ linear independence of
    $\{e^{\pm i \omega_j t}\}_{j=1}^\infty$.
  * Section VI (`\label{err_sol1}`, lines 521–526): linear independence of
    $\{\cos \omega_j t, \sin \omega_j t\}_{j=1}^\infty$ and uniqueness of the $\ell^2$-weighted
    modal series $\sum_{j=1}^\infty c_{sj} (\xi_j(0) \cos \omega_j t + \eta_j(0) \sin \omega_j t)$.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2211_01918

/-! ### 1. Frequency Counting Function and Zero Upper Uniform Density -/

/-- The index set of modes of `ω : ℕ → ℝ` lying in the half-open interval `[a, b)`. -/
def freqIndexSet (ω : ℕ → ℝ) (a b : ℝ) : Set ℕ :=
  {j : ℕ | ω j ∈ Set.Ico a b}

/-- Definitional unfolding of `freqIndexSet`. -/
theorem freqIndexSet_def (ω : ℕ → ℝ) (a b : ℝ) :
    freqIndexSet ω a b = {j : ℕ | ω j ∈ Set.Ico a b} := rfl

@[simp, grind =]
theorem mem_freqIndexSet_iff {ω : ℕ → ℝ} {a b : ℝ} {j : ℕ} :
    j ∈ freqIndexSet ω a b ↔ a ≤ ω j ∧ ω j < b := Iff.rfl

/-- The frequency counting function $Q[a, b)$, counting the number of indices $j \in \mathbb{N}$
such that $\omega_j \in [a, b)$. -/
def freqCount (ω : ℕ → ℝ) (a b : ℝ) : ℕ :=
  (freqIndexSet ω a b).ncard

/-- Definitional unfolding of `freqCount`. -/
theorem freqCount_def (ω : ℕ → ℝ) (a b : ℝ) :
    freqCount ω a b = (freqIndexSet ω a b).ncard := rfl

@[simp]
theorem freqCount_of_le {ω : ℕ → ℝ} {a b : ℝ} (hab : b ≤ a) :
    freqCount ω a b = 0 := by
  have hempty : freqIndexSet ω a b = ∅ := by
    ext j
    simp only [mem_freqIndexSet_iff, mem_empty_iff_false, iff_false, not_and]
    intro haj hjb
    linarith
  simp [freqCount_def, hempty]

/-- If `ω j → +∞` as `j → ∞`, every half-open interval `[a, b)` contains only finitely many terms
of `ω`. -/
theorem finite_freqIndexSet_of_tendsto_atTop {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    (a b : ℝ) : (freqIndexSet ω a b).Finite := by
  obtain ⟨J, hJ⟩ := (tendsto_atTop.mp hω b).exists_forall_of_atTop
  refine (Set.finite_Iio J).subset fun j hj ↦ ?_
  simp only [mem_Iio]
  by_contra hge
  have hb : b ≤ ω j := hJ j (le_of_not_gt hge)
  exact not_lt_of_ge hb hj.2

/-- Guarded zero upper uniform frequency density condition
$\limsup_{y \to \infty} \limsup_{\tilde{y} \to \infty} Q[y, y + \tilde{y}) / \tilde{y} = 0$,
requiring every bounded interval to contain finitely many modes (preventing infinite-set
truncation of `Set.ncard` to `0`) together with explicit $\varepsilon$-threshold decay. -/
def HasZeroUpperFrequencyDensity (ω : ℕ → ℝ) : Prop :=
  (∀ a b : ℝ, (freqIndexSet ω a b).Finite) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y →
      ∃ Y' : ℝ, 0 < Y' ∧ ∀ y_tilde : ℝ, Y' ≤ y_tilde →
        (freqCount ω y (y + y_tilde) : ℝ) / y_tilde ≤ ε

/-- Definitional unfolding of `HasZeroUpperFrequencyDensity`. -/
theorem hasZeroUpperFrequencyDensity_def (ω : ℕ → ℝ) :
    HasZeroUpperFrequencyDensity ω =
      ((∀ a b : ℝ, (freqIndexSet ω a b).Finite) ∧
        ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y →
          ∃ Y' : ℝ, 0 < Y' ∧ ∀ y_tilde : ℝ, Y' ≤ y_tilde →
            (freqCount ω y (y + y_tilde) : ℝ) / y_tilde ≤ ε) := rfl

@[grind =]
theorem hasZeroUpperFrequencyDensity_iff (ω : ℕ → ℝ) :
    HasZeroUpperFrequencyDensity ω ↔
      (∀ a b : ℝ, (freqIndexSet ω a b).Finite) ∧
        ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y : ℝ, Y ≤ y →
          ∃ Y' : ℝ, 0 < Y' ∧ ∀ y_tilde : ℝ, Y' ≤ y_tilde →
            (freqCount ω y (y + y_tilde) : ℝ) / y_tilde ≤ ε := Iff.rfl

/-- Equivalence between `HasZeroUpperFrequencyDensity ω` and the iterated `Filter.limsup`
formulation guarded against unboundedness and infinite-interval truncation. -/
theorem hasZeroUpperFrequencyDensity_iff_limsup (ω : ℕ → ℝ) :
    HasZeroUpperFrequencyDensity ω ↔
      (∀ a b : ℝ, (freqIndexSet ω a b).Finite) ∧
      (∀ᶠ y : ℝ in atTop,
        IsBoundedUnder (· ≤ ·) atTop (fun y_tilde : ℝ ↦
          (freqCount ω y (y + y_tilde) : ℝ) / y_tilde)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun y : ℝ ↦
        Filter.limsup (fun y_tilde : ℝ ↦
          (freqCount ω y (y + y_tilde) : ℝ) / y_tilde) atTop) ∧
      Filter.limsup (fun y : ℝ ↦
        Filter.limsup (fun y_tilde : ℝ ↦
          (freqCount ω y (y + y_tilde) : ℝ) / y_tilde) atTop) atTop = 0 := by
  let g : ℝ → ℝ → ℝ := fun y y_tilde ↦ (freqCount ω y (y + y_tilde) : ℝ) / y_tilde
  have hg_nonneg : ∀ y : ℝ, ∀ᶠ y_tilde : ℝ in atTop, 0 ≤ g y y_tilde := fun y ↦
    (eventually_gt_atTop 0).mono fun y_tilde hy ↦
      div_nonneg (Nat.cast_nonneg _) hy.le
  have hg_cobdd : ∀ y : ℝ, IsCoboundedUnder (· ≤ ·) atTop (g y) := fun y ↦
    isCoboundedUnder_le_of_eventually_le atTop (hg_nonneg y)
  constructor
  · rintro ⟨hfin, hε⟩
    obtain ⟨Y₁, hY₁⟩ := hε 1 zero_lt_one
    have hbdd_inner : ∀ᶠ y : ℝ in atTop, IsBoundedUnder (· ≤ ·) atTop (g y) := by
      filter_upwards [eventually_ge_atTop Y₁] with y hy
      obtain ⟨Y', _, hY'⟩ := hY₁ y hy
      exact ⟨1, eventually_map.mpr ((eventually_ge_atTop Y').mono hY')⟩
    have hF_nonneg : ∀ᶠ y : ℝ in atTop, 0 ≤ Filter.limsup (g y) atTop := by
      filter_upwards [hbdd_inner] with y hby
      exact le_limsup_of_frequently_le (hg_nonneg y).frequently hby
    have hF_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun y ↦ Filter.limsup (g y) atTop) :=
      isCoboundedUnder_le_of_eventually_le atTop hF_nonneg
    have hF_bdd : IsBoundedUnder (· ≤ ·) atTop (fun y ↦ Filter.limsup (g y) atTop) := by
      refine ⟨1, eventually_map.mpr ?_⟩
      filter_upwards [eventually_ge_atTop Y₁] with y hy
      obtain ⟨Y', _, hY'⟩ := hY₁ y hy
      exact limsup_le_of_le (hg_cobdd y) ((eventually_ge_atTop Y').mono hY')
    refine ⟨hfin, hbdd_inner, hF_bdd, le_antisymm ?_ ?_⟩
    · rw [limsup_le_iff' hF_cobdd hF_bdd]
      intro ε hε_pos
      obtain ⟨Y, hY⟩ := hε ε hε_pos
      filter_upwards [eventually_ge_atTop Y] with y hy
      obtain ⟨Y', _, hY'⟩ := hY y hy
      exact limsup_le_of_le (hg_cobdd y) ((eventually_ge_atTop Y').mono hY')
    · exact le_limsup_of_frequently_le hF_nonneg.frequently hF_bdd
  · rintro ⟨hfin, hbdd_inner, hF_bdd, hlim⟩
    refine ⟨hfin, fun ε hε_pos ↦ ?_⟩
    have hF_nonneg : ∀ᶠ y : ℝ in atTop, 0 ≤ Filter.limsup (g y) atTop := by
      filter_upwards [hbdd_inner] with y hby
      exact le_limsup_of_frequently_le (hg_nonneg y).frequently hby
    have hF_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun y ↦ Filter.limsup (g y) atTop) :=
      isCoboundedUnder_le_of_eventually_le atTop hF_nonneg
    have hle : Filter.limsup (fun y ↦ Filter.limsup (g y) atTop) atTop ≤ 0 := hlim.le
    have hev : ∀ᶠ y : ℝ in atTop, Filter.limsup (g y) atTop ≤ ε / 2 :=
      (limsup_le_iff' hF_cobdd hF_bdd).mp hle (ε / 2) (half_pos hε_pos)
    obtain ⟨Y, hY⟩ := (hev.and hbdd_inner).exists_forall_of_atTop
    refine ⟨Y, fun y hy ↦ ?_⟩
    obtain ⟨hlim_y, hbdd_y⟩ := hY y hy
    have hev_inner : ∀ᶠ y_tilde : ℝ in atTop, g y y_tilde ≤ ε :=
      (limsup_le_iff' (hg_cobdd y) hbdd_y).mp hlim_y ε (half_lt_self hε_pos)
    obtain ⟨Y₀, hY₀⟩ := hev_inner.exists_forall_of_atTop
    exact ⟨max Y₀ 1, by positivity, fun y_tilde hy_tilde ↦ hY₀ y_tilde (le_of_max_le_left hy_tilde)⟩

private lemma tendsto_atTop_of_strictMono_of_tendsto_div_zero {ω : ℕ → ℝ} (hmono : StrictMono ω)
    (hdiv : Tendsto (fun j : ℕ ↦ (j : ℝ) / ω j) atTop (𝓝 0)) :
    Tendsto ω atTop atTop := by
  have hex_pos : ∃ j₀ : ℕ, 0 < ω j₀ := by
    by_contra hle
    push Not at hle
    have hω0_lt : ω 0 < ω 1 := hmono Nat.zero_lt_one
    have hω0_neg : ω 0 < 0 := lt_of_lt_of_le hω0_lt (hle 1)
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hdiv (1 / (-ω 0))
      (div_pos one_pos (neg_pos.mpr hω0_neg))).imp fun J hJ j hj ↦ by
        simpa [Real.dist_eq] using hJ j hj
    let k := max J 1
    have hk1 : 1 ≤ k := le_max_right J 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hωk_le : ω k ≤ 0 := hle k
    have hω0_lt_k : ω 0 < ω k := hmono (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hωk_neg : ω k < 0 := by
      rcases eq_or_lt_of_le hωk_le with h0 | hlt
      · have hsucc := hmono (Nat.lt_succ_self k)
        linarith [hle (k + 1)]
      · exact hlt
    have hlt := hJ k (le_max_left J 1)
    rw [abs_of_neg hωk_neg] at hlt
    have hge : -(ω 0)⁻¹ ≤ (k : ℝ) / (-ω k) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h2 : -ω k ≤ -ω 0 := by linarith
      simpa [one_div] using div_le_div₀ hk_pos.le h1 (neg_pos.mpr hωk_neg) h2
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_pos
  rw [tendsto_atTop]
  intro B
  have hB_pos : 0 < max B 1 := by positivity
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hdiv (1 / max B 1)
    (div_pos one_pos hB_pos)).imp fun J hJ j hj ↦ by
      simpa [Real.dist_eq] using hJ j hj
  refine eventually_atTop.mpr ⟨max (max J j₀) 1, fun j hj ↦ ?_⟩
  have hj_J : J ≤ j := le_trans (le_max_left J j₀) (le_of_max_le_left hj)
  have hj_j₀ : j₀ ≤ j := le_trans (le_max_right J j₀) (le_of_max_le_left hj)
  have hj_1 : 1 ≤ j := le_of_max_le_right hj
  have hωj_pos : 0 < ω j := lt_of_lt_of_le hj₀ (hmono.monotone hj_j₀)
  have hj_ge_one : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_1
  have hlt := hJ j hj_J
  rw [abs_of_pos hωj_pos, ← one_div, div_lt_div_iff₀ hωj_pos hB_pos] at hlt
  have hgt : max B 1 < ω j := by nlinarith
  exact le_trans (le_max_left B 1) hgt.le

/-- Any strictly increasing sequence `ω : ℕ → ℝ` with superlinear growth `(j : ℝ) / ω j → 0`
satisfies `HasZeroUpperFrequencyDensity ω`. -/
theorem hasZeroUpperFrequencyDensity_of_tendsto_div_zero {ω : ℕ → ℝ} (hmono : StrictMono ω)
    (hdiv : Tendsto (fun j : ℕ ↦ (j : ℝ) / ω j) atTop (𝓝 0)) :
    HasZeroUpperFrequencyDensity ω := by
  have hω_top : Tendsto ω atTop atTop :=
    tendsto_atTop_of_strictMono_of_tendsto_div_zero hmono hdiv
  have hfin : ∀ a b : ℝ, (freqIndexSet ω a b).Finite :=
    finite_freqIndexSet_of_tendsto_atTop hω_top
  refine ⟨hfin, fun ε hε_pos ↦ ?_⟩
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hdiv (ε / 4) (by positivity)).imp fun J hJ j hj ↦ by
    simpa [Real.dist_eq] using hJ j hj
  refine ⟨max (ω J) 1, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hy)
  have hy_J : ω J ≤ y := le_of_max_le_left hy
  let Y' := max y (4 / ε)
  refine ⟨Y', lt_of_lt_of_le hy_pos (le_max_left _ _), fun y_tilde hy_tilde ↦ ?_⟩
  have hy_tilde_pos : 0 < y_tilde := lt_of_lt_of_le hy_pos (le_trans (le_max_left _ _) hy_tilde)
  have hy_le_yt : y ≤ y_tilde := le_trans (le_max_left _ _) hy_tilde
  have h4_le_yt : 4 / ε ≤ y_tilde := le_trans (le_max_right _ _) hy_tilde
  by_cases hne : (freqIndexSet ω y (y + y_tilde)).Nonempty
  · let S := (hfin y (y + y_tilde)).toFinset
    have hS_nonempty : S.Nonempty := (Finite.toFinset_nonempty _).mpr hne
    let j_max := S.max' hS_nonempty
    have hj_mem : j_max ∈ freqIndexSet ω y (y + y_tilde) :=
      (Finite.mem_toFinset _).mp (Finset.max'_mem S hS_nonempty)
    have hsub : S ⊆ Finset.range (j_max + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
    have hcard_le : freqCount ω y (y + y_tilde) ≤ j_max + 1 := by
      rw [freqCount_def, Set.ncard_eq_toFinset_card _ (hfin y (y + y_tilde))]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hJ_le_jmax : J ≤ j_max := by
      by_contra hlt
      have hω_lt : ω j_max < ω J := hmono (lt_of_not_ge hlt)
      linarith [hj_mem.1]
    have hω_jmax_pos : 0 < ω j_max := lt_of_lt_of_le hy_pos hj_mem.1
    have hjmax_div : (j_max : ℝ) / ω j_max < ε / 4 := by
      have habs := hJ j_max hJ_le_jmax
      rwa [abs_of_pos hω_jmax_pos] at habs
    have hjmax_le : (j_max : ℝ) ≤ (ε / 4) * (2 * y_tilde) := by
      have h1 : (j_max : ℝ) < (ε / 4) * ω j_max :=
        (div_lt_iff₀ hω_jmax_pos).mp hjmax_div
      have h2 : ω j_max < 2 * y_tilde := by linarith [hj_mem.2]
      nlinarith
    have hone_le : (1 : ℝ) ≤ (ε / 4) * y_tilde := by
      have hmul := mul_le_mul_of_nonneg_left h4_le_yt (by positivity : 0 ≤ ε / 4)
      have hcancel : (ε / 4) * (4 / ε) = 1 := by field_simp [hε_pos.ne']
      linarith
    have hcount_le : (freqCount ω y (y + y_tilde) : ℝ) ≤ ε * y_tilde := by
      have hcast : (freqCount ω y (y + y_tilde) : ℝ) ≤ (j_max : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith
    exact (div_le_iff₀ hy_tilde_pos).mpr hcount_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [freqCount_def, hne, hε_pos.le]

/-- Any sequence `ω : ℕ → ℝ` whose consecutive gaps diverge (`ω (j + 1) - ω j → +∞`, with
`StrictMono ω`) satisfies `HasZeroUpperFrequencyDensity ω`. -/
theorem hasZeroUpperFrequencyDensity_of_tendsto_sub_atTop {ω : ℕ → ℝ} (hmono : StrictMono ω)
    (hgap : Tendsto (fun j : ℕ ↦ ω (j + 1) - ω j) atTop atTop) :
    HasZeroUpperFrequencyDensity ω := by
  have hω_top : Tendsto ω atTop atTop := by
    obtain ⟨J₀, hJ₀⟩ := (tendsto_atTop.mp hgap 1).exists_forall_of_atTop
    have hstep : ∀ k : ℕ, ω J₀ + (k : ℝ) ≤ ω (J₀ + k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hg := hJ₀ (J₀ + k) (Nat.le_add_right J₀ k)
        have hidx : J₀ + (k + 1) = J₀ + k + 1 := by omega
        rw [hidx]
        push_cast
        linarith
    rw [tendsto_atTop]
    intro B
    let K := Nat.ceil (B - ω J₀)
    refine eventually_atTop.mpr ⟨J₀ + K, fun j hj ↦ ?_⟩
    have h1 : ω (J₀ + K) ≤ ω j := hmono.monotone hj
    have h2 : B - ω J₀ ≤ (K : ℝ) := Nat.le_ceil _
    linarith [hstep K]
  have hfin : ∀ a b : ℝ, (freqIndexSet ω a b).Finite :=
    finite_freqIndexSet_of_tendsto_atTop hω_top
  refine ⟨hfin, fun ε hε_pos ↦ ?_⟩
  let M := 2 / ε
  have hM_pos : 0 < M := div_pos two_pos hε_pos
  obtain ⟨J, hJ⟩ := (tendsto_atTop.mp hgap M).exists_forall_of_atTop
  have htel : ∀ i k : ℕ, J ≤ i → (k : ℝ) * M ≤ ω (i + k) - ω i := fun i k hi ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hg := hJ (i + k) (le_trans hi (Nat.le_add_right i k))
      have hidx : i + (k + 1) = i + k + 1 := by omega
      rw [hidx]
      push_cast
      linarith
  refine ⟨ω J, fun y hy ↦ ⟨2 / ε, hM_pos, fun y_tilde hy_tilde ↦ ?_⟩⟩
  have hy_tilde_pos : 0 < y_tilde := lt_of_lt_of_le hM_pos hy_tilde
  by_cases hne : (freqIndexSet ω y (y + y_tilde)).Nonempty
  · let S := (hfin y (y + y_tilde)).toFinset
    have hS_ne : S.Nonempty := (Finite.toFinset_nonempty _).mpr hne
    let j_min := S.min' hS_ne
    let j_max := S.max' hS_ne
    have hj_min_mem : j_min ∈ freqIndexSet ω y (y + y_tilde) :=
      (Finite.mem_toFinset _).mp (Finset.min'_mem S hS_ne)
    have hj_max_mem : j_max ∈ freqIndexSet ω y (y + y_tilde) :=
      (Finite.mem_toFinset _).mp (Finset.max'_mem S hS_ne)
    have hJ_le_jmin : J ≤ j_min := by
      by_contra hlt
      have hω_lt : ω j_min < ω J := hmono (lt_of_not_ge hlt)
      linarith [hj_min_mem.1]
    have hjmin_le_jmax : j_min ≤ j_max :=
      Finset.min'_le S j_max (Finset.max'_mem S hS_ne)
    have hsub : S ⊆ Finset.Icc j_min j_max := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hcard_le : freqCount ω y (y + y_tilde) ≤ j_max - j_min + 1 := by
      rw [freqCount_def, Set.ncard_eq_toFinset_card _ (hfin y (y + y_tilde))]
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
    let k := j_max - j_min
    have hadd : j_min + k = j_max := Nat.add_sub_of_le hjmin_le_jmax
    have hgap_bound : (k : ℝ) * M ≤ y_tilde := by
      have ht := htel j_min k hJ_le_jmin
      rw [hadd] at ht
      linarith [hj_min_mem.1, hj_max_mem.2]
    have hk_le : (k : ℝ) ≤ (ε / 2) * y_tilde := by
      have h1 : (k : ℝ) * (2 / ε) ≤ y_tilde := hgap_bound
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 2)
      have hcancel : (ε / 2) * ((k : ℝ) * (2 / ε)) = (k : ℝ) := by field_simp [hε_pos.ne']
      linarith
    have hone_le : (1 : ℝ) ≤ (ε / 2) * y_tilde := by
      have h1 := mul_le_mul_of_nonneg_left hy_tilde (by positivity : 0 ≤ ε / 2)
      have hcancel : (ε / 2) * (2 / ε) = 1 := by field_simp [hε_pos.ne']
      linarith
    have hcount_le : (freqCount ω y (y + y_tilde) : ℝ) ≤ ε * y_tilde := by
      have hcast : (freqCount ω y (y + y_tilde) : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast hcard_le
      linarith
    exact (div_le_iff₀ hy_tilde_pos).mpr hcount_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [freqCount_def, hne, hε_pos.le]

/-- Any strictly increasing sequence `ω : ℕ → ℝ` satisfying an eventual quadratic lower bound
`c * (j : ℝ) ^ 2 ≤ ω j` (`c > 0`, `j ≥ J`) has zero upper uniform frequency density. -/
theorem hasZeroUpperFrequencyDensity_of_eventually_quadratic_lower_bound {ω : ℕ → ℝ}
    (hmono : StrictMono ω) {c : ℝ} (hc : 0 < c) {J : ℕ}
    (hquad : ∀ j : ℕ, J ≤ j → c * (j : ℝ) ^ 2 ≤ ω j) :
    HasZeroUpperFrequencyDensity ω := by
  apply hasZeroUpperFrequencyDensity_of_tendsto_div_zero hmono
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K := max (max J 1) (Nat.ceil (1 / (c * ε)) + 1)
  refine ⟨K, fun j hj ↦ ?_⟩
  have hj_J : J ≤ j := le_trans (le_max_left J 1) (le_of_max_le_left hj)
  have hj_1 : 1 ≤ j := le_trans (le_max_right J 1) (le_of_max_le_left hj)
  have hj_gt : 1 / (c * ε) < (j : ℝ) := by
    have h1 : Nat.ceil (1 / (c * ε)) + 1 ≤ j := le_of_max_le_right hj
    have h2 : (Nat.ceil (1 / (c * ε)) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (1 / (c * ε))]
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_1
  have hω_ge : c * (j : ℝ) ^ 2 ≤ ω j := hquad j hj_J
  have hω_pos : 0 < ω j := lt_of_lt_of_le (by positivity) hω_ge
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hj_pos hω_pos)]
  have hle : (j : ℝ) / ω j ≤ 1 / (c * (j : ℝ)) := by
    rw [div_le_div_iff₀ hω_pos (by positivity)]
    nlinarith
  have hlt : 1 / (c * (j : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hj_gt (mul_pos hc hε)
    have hcancel : c * ε * (1 / (c * ε)) = 1 := by field_simp [hc.ne', hε.ne']
    nlinarith
  exact lt_of_le_of_lt hle hlt

/-- Any strictly increasing sequence `ω : ℕ → ℝ` with uniform quadratic lower growth
`c * ((j : ℝ) + 1) ^ 2 ≤ ω j` (`c > 0`) satisfies `HasZeroUpperFrequencyDensity ω`. -/
theorem hasZeroUpperFrequencyDensity_of_quadratic_lower_bound {ω : ℕ → ℝ}
    (hmono : StrictMono ω) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ j : ℕ, c * ((j : ℝ) + 1) ^ 2 ≤ ω j) :
    HasZeroUpperFrequencyDensity ω :=
  hasZeroUpperFrequencyDensity_of_eventually_quadratic_lower_bound hmono hc (J := 0) fun j _ ↦
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) hc.le)
      (hquad j)

/-- Any sequence `ω : ℕ → ℝ` satisfying an eventual quadratic lower bound
`c * (j : ℝ) ^ 2 ≤ ω j` (`c > 0`, `j ≥ J`) has summable inverse squares `∑ 1 / (ω j) ^ 2 < ∞`. -/
theorem summable_inv_sq_of_eventually_quadratic_lower_bound {ω : ℕ → ℝ}
    {c : ℝ} (hc : 0 < c) {J : ℕ} (hquad : ∀ j : ℕ, J ≤ j → c * (j : ℝ) ^ 2 ≤ ω j) :
    Summable (fun j : ℕ ↦ 1 / (ω j) ^ 2) := by
  let K := max J 1
  rw [← summable_nat_add_iff K]
  have hp : Summable (fun k : ℕ ↦ ((k + K : ℕ) : ℝ) ^ (-4 : ℝ)) := by
    have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-4 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact (summable_nat_add_iff K).mpr hbase
  have hdom : Summable (fun k : ℕ ↦ (1 / c ^ 2) * ((k + K : ℕ) : ℝ) ^ (-4 : ℝ)) :=
    hp.mul_left (1 / c ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
  have hkK_J : J ≤ k + K := le_trans (le_max_left J 1) (Nat.le_add_left K k)
  have hkK_1 : 1 ≤ k + K := le_trans (le_max_right J 1) (Nat.le_add_left K k)
  have hpos_n : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast hkK_1
  have hω_ge : c * ((k + K : ℕ) : ℝ) ^ 2 ≤ ω (k + K) := hquad (k + K) hkK_J
  have hsq_ge : c ^ 2 * ((k + K : ℕ) : ℝ) ^ 4 ≤ (ω (k + K)) ^ 2 := by
    have hlhs_pos : 0 < c * ((k + K : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hrpow : ((k + K : ℕ) : ℝ) ^ (-4 : ℝ) = 1 / ((k + K : ℕ) : ℝ) ^ 4 := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_n.le, Real.rpow_natCast,
      one_div]
  rw [hrpow]
  have heq : (1 / c ^ 2) * (1 / ((k + K : ℕ) : ℝ) ^ 4) =
      1 / (c ^ 2 * ((k + K : ℕ) : ℝ) ^ 4) := by ring
  rw [heq]
  exact one_div_le_one_div_of_le (by positivity) hsq_ge

/-- Any sequence `ω : ℕ → ℝ` with uniform quadratic lower growth `c * ((j : ℝ) + 1) ^ 2 ≤ ω j`
(`c > 0`) has summable inverse squares `∑ 1 / (ω j) ^ 2 < ∞`. -/
theorem summable_inv_sq_of_quadratic_lower_bound {ω : ℕ → ℝ}
    {c : ℝ} (hc : 0 < c) (hquad : ∀ j : ℕ, c * ((j : ℝ) + 1) ^ 2 ≤ ω j) :
    Summable (fun j : ℕ ↦ 1 / (ω j) ^ 2) :=
  summable_inv_sq_of_eventually_quadratic_lower_bound hc (J := 0) fun j _ ↦
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) hc.le)
      (hquad j)

/-! ### 2. $L^2[0, \tau]$ Linear Independence of Complex Exponentials and Trigonometrics -/

/-- Membership in $L^2([0, \tau], \mathbb{C})$ for $t \mapsto e^{i \lambda t}$. -/
theorem memLp_exp_Icc (τ lam : ℝ) :
    MemLp (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) 2
      (volume.restrict (Icc 0 τ)) := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) := by
    fun_prop
  refine (memLp_const (1 : ℝ)).of_le hcont.aestronglyMeasurable ?_
  refine ae_of_all _ fun t ↦ ?_
  have hexp : Complex.I * (lam : ℂ) * (t : ℂ) = ((lam * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]
  simp

/-- Membership in $L^2([0, \tau], \mathbb{R})$ for $t \mapsto \cos(\lambda t)$. -/
theorem memLp_cos_Icc (τ lam : ℝ) :
    MemLp (fun t : ℝ ↦ Real.cos (lam * t)) 2 (volume.restrict (Icc 0 τ)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (lam * t)) := by fun_prop
  refine (memLp_const (1 : ℝ)).of_le hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  simpa using Real.abs_cos_le_one (lam * t)

/-- Membership in $L^2([0, \tau], \mathbb{R})$ for $t \mapsto \sin(\lambda t)$. -/
theorem memLp_sin_Icc (τ lam : ℝ) :
    MemLp (fun t : ℝ ↦ Real.sin (lam * t)) 2 (volume.restrict (Icc 0 τ)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.sin (lam * t)) := by fun_prop
  refine (memLp_const (1 : ℝ)).of_le hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  simpa using Real.abs_sin_le_one (lam * t)

/-- The equivalence class in $L^2([0, \tau], \mathbb{C})$ of the oscillatory exponential
$t \mapsto e^{i \lambda t}$. -/
def expIccLp (τ lam : ℝ) : Lp ℂ 2 (volume.restrict (Icc 0 τ)) :=
  (memLp_exp_Icc τ lam).toLp (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)))

/-- Definitional unfolding of `expIccLp`. -/
theorem expIccLp_def (τ lam : ℝ) :
    expIccLp τ lam =
      (memLp_exp_Icc τ lam).toLp (fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ))) :=
  rfl

/-- Almost-everywhere representative of `expIccLp τ lam` on `[0, τ]`. -/
theorem coeFn_expIccLp (τ lam : ℝ) :
    (expIccLp τ lam : ℝ → ℂ) =ᵐ[volume.restrict (Icc 0 τ)]
      fun t : ℝ ↦ Complex.exp (Complex.I * (lam : ℂ) * (t : ℂ)) :=
  (memLp_exp_Icc τ lam).coeFn_toLp

/-- The equivalence class in $L^2([0, \tau], \mathbb{R})$ of $t \mapsto \cos(\lambda t)$. -/
def cosIccLp (τ lam : ℝ) : Lp ℝ 2 (volume.restrict (Icc 0 τ)) :=
  (memLp_cos_Icc τ lam).toLp (fun t : ℝ ↦ Real.cos (lam * t))

/-- Definitional unfolding of `cosIccLp`. -/
theorem cosIccLp_def (τ lam : ℝ) :
    cosIccLp τ lam = (memLp_cos_Icc τ lam).toLp (fun t : ℝ ↦ Real.cos (lam * t)) := rfl

/-- Almost-everywhere representative of `cosIccLp τ lam` on `[0, τ]`. -/
theorem coeFn_cosIccLp (τ lam : ℝ) :
    (cosIccLp τ lam : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 τ)] fun t : ℝ ↦ Real.cos (lam * t) :=
  (memLp_cos_Icc τ lam).coeFn_toLp

/-- The equivalence class in $L^2([0, \tau], \mathbb{R})$ of $t \mapsto \sin(\lambda t)$. -/
def sinIccLp (τ lam : ℝ) : Lp ℝ 2 (volume.restrict (Icc 0 τ)) :=
  (memLp_sin_Icc τ lam).toLp (fun t : ℝ ↦ Real.sin (lam * t))

/-- Definitional unfolding of `sinIccLp`. -/
theorem sinIccLp_def (τ lam : ℝ) :
    sinIccLp τ lam = (memLp_sin_Icc τ lam).toLp (fun t : ℝ ↦ Real.sin (lam * t)) := rfl

/-- Almost-everywhere representative of `sinIccLp τ lam` on `[0, τ]`. -/
theorem coeFn_sinIccLp (τ lam : ℝ) :
    (sinIccLp τ lam : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 τ)] fun t : ℝ ↦ Real.sin (lam * t) :=
  (memLp_sin_Icc τ lam).coeFn_toLp

/-- The two-sided complex exponential family
$\{e^{+i\omega_j t}, e^{-i\omega_j t}\}_{j \in \mathbb{N}}$ in $L^2([0, \tau], \mathbb{C})$,
indexed by $\mathbb{N} \oplus \mathbb{N}$. -/
def signedExpIccLp (τ : ℝ) (ω : ℕ → ℝ) :
    ℕ ⊕ ℕ → Lp ℂ 2 (volume.restrict (Icc 0 τ)) :=
  Sum.elim (fun j : ℕ ↦ expIccLp τ (ω j)) (fun j : ℕ ↦ expIccLp τ (-ω j))

/-- Definitional unfolding of `signedExpIccLp`. -/
theorem signedExpIccLp_def (τ : ℝ) (ω : ℕ → ℝ) :
    signedExpIccLp τ ω =
      Sum.elim (fun j : ℕ ↦ expIccLp τ (ω j)) (fun j : ℕ ↦ expIccLp τ (-ω j)) := rfl

@[simp, grind =]
theorem signedExpIccLp_inl (τ : ℝ) (ω : ℕ → ℝ) (j : ℕ) :
    signedExpIccLp τ ω (Sum.inl j) = expIccLp τ (ω j) := rfl

@[simp, grind =]
theorem signedExpIccLp_inr (τ : ℝ) (ω : ℕ → ℝ) (j : ℕ) :
    signedExpIccLp τ ω (Sum.inr j) = expIccLp τ (-ω j) := rfl

/-- The real trigonometric family $\{\cos(\omega_j t), \sin(\omega_j t)\}_{j \in \mathbb{N}}$ in
$L^2([0, \tau], \mathbb{R})$, indexed by $\mathbb{N} \oplus \mathbb{N}$. -/
def cosSinIccLp (τ : ℝ) (ω : ℕ → ℝ) :
    ℕ ⊕ ℕ → Lp ℝ 2 (volume.restrict (Icc 0 τ)) :=
  Sum.elim (fun j : ℕ ↦ cosIccLp τ (ω j)) (fun j : ℕ ↦ sinIccLp τ (ω j))

/-- Definitional unfolding of `cosSinIccLp`. -/
theorem cosSinIccLp_def (τ : ℝ) (ω : ℕ → ℝ) :
    cosSinIccLp τ ω =
      Sum.elim (fun j : ℕ ↦ cosIccLp τ (ω j)) (fun j : ℕ ↦ sinIccLp τ (ω j)) := rfl

@[simp, grind =]
theorem cosSinIccLp_inl (τ : ℝ) (ω : ℕ → ℝ) (j : ℕ) :
    cosSinIccLp τ ω (Sum.inl j) = cosIccLp τ (ω j) := rfl

@[simp, grind =]
theorem cosSinIccLp_inr (τ : ℝ) (ω : ℕ → ℝ) (j : ℕ) :
    cosSinIccLp τ ω (Sum.inr j) = sinIccLp τ (ω j) := rfl

private lemma hasDerivAt_complex_exp_mul (α : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) (α * Complex.exp (α * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t := by
    simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul α
  exact hlin.cexp.congr_deriv (mul_comm _ _)

/-- Pointwise finite complex exponential uniqueness on an open interval: if `α : Fin m → ℂ` is
injective and `∑ i, c i * exp (α i * t) = 0` on `Ioo 0 τ` (`τ > 0`), then `c = 0`. -/
private lemma eq_zero_of_sum_complex_exp_eqOn_Ioo {m : ℕ} {α c : Fin m → ℂ}
    (hα : Function.Injective α) {τ : ℝ} (hτ : 0 < τ)
    (hzero : ∀ t ∈ Ioo 0 τ, ∑ i : Fin m, c i * Complex.exp (α i * (t : ℂ)) = 0) :
    c = 0 := by
  let D : ℕ → ℝ → ℂ := fun k t ↦
    ∑ i : Fin m, c i * α i ^ k * Complex.exp (α i * (t : ℂ))
  have hD_deriv : ∀ (k : ℕ) (t : ℝ), HasDerivAt (D k) (D (k + 1) t) t := fun k t ↦ by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_complex_exp_mul (α i) t).const_mul (c i * α i ^ k)
    refine hsum.congr_deriv ?_
    simp only [D, pow_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hD_zero : ∀ k : ℕ, ∀ t ∈ Ioo 0 τ, D k t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa [D] using hzero t ht
    | succ k ih =>
      intro t ht
      have hev : D k =ᶠ[𝓝 t] (fun _ : ℝ ↦ (0 : ℂ)) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) ih
      have hd1 : deriv (D k) t = D (k + 1) t := (hD_deriv k t).deriv
      have hd2 : deriv (D k) t = 0 := by
        rw [hev.deriv_eq, deriv_const]
      exact hd1.symm.trans hd2
  let t₀ : ℝ := τ / 2
  have ht₀ : t₀ ∈ Ioo 0 τ := ⟨half_pos hτ, half_lt_self hτ⟩
  let d : Fin m → ℂ := fun i ↦ c i * Complex.exp (α i * (t₀ : ℂ))
  have hd_pow : ∀ k : Fin m, ∑ i : Fin m, d i * α i ^ (k : ℕ) = 0 := fun k ↦ by
    have hval := hD_zero (k : ℕ) t₀ ht₀
    simpa [D, d, mul_right_comm] using hval
  have hd_eq : d = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hα hd_pow
  ext i
  have hdi : c i * Complex.exp (α i * (t₀ : ℂ)) = 0 := congr_fun hd_eq i
  exact (mul_eq_zero.mp hdi).resolve_right (Complex.exp_ne_zero _)

/-- Any family of oscillatory exponentials `{t ↦ exp(i λ_k t)}` with mutually distinct real
frequencies `λ : ι → ℝ` is linearly independent in $L^2([0, \tau], \mathbb{C})$ for every
$\tau > 0$. -/
theorem linearIndependent_expIccLp {ι : Type*} {lam : ι → ℝ} (hlam : Function.Injective lam)
    {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℂ (fun k : ι ↦ expIccLp τ (lam k)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  let e := s.equivFin
  let m := s.card
  let α : Fin m → ℂ := fun i ↦ Complex.I * ((lam (e.symm i) : ℝ) : ℂ)
  let c : Fin m → ℂ := fun i ↦ g (e.symm i)
  have hα_inj : Function.Injective α := by
    intro i j hij
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hcast : ((lam (e.symm i) : ℝ) : ℂ) = ((lam (e.symm j) : ℝ) : ℂ) :=
      mul_left_cancel₀ hI hij
    have hreal : lam (e.symm i) = lam (e.symm j) := Complex.ofReal_injective hcast
    exact e.symm.injective (Subtype.ext (hlam hreal))
  have hae_sum :
      (⇑(∑ k ∈ s, g k • expIccLp τ (lam k)) : ℝ → ℂ) =ᵐ[volume.restrict (Icc 0 τ)]
        fun t : ℝ ↦ ∑ k ∈ s, g k * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) := by
    refine (Lp.coeFn_finsetSum s (fun k ↦ g k • expIccLp τ (lam k))).trans ?_
    have h1 : (∑ k ∈ s, (⇑(g k • expIccLp τ (lam k)) : ℝ → ℂ)) =ᵐ[volume.restrict (Icc 0 τ)]
        ∑ k ∈ s, fun t : ℝ ↦ g k * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) :=
      eventuallyEq_sum fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul (g k) (expIccLp τ (lam k)), coeFn_expIccLp τ (lam k)]
          with t hsmul hexp
        exact hsmul.trans (by simp [hexp])
    exact h1.trans (ae_of_all _ fun t ↦ by simp)
  have hae_zero :
      (fun t : ℝ ↦ ∑ k ∈ s, g k * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)))
        =ᵐ[volume.restrict (Icc 0 τ)] (fun _ : ℝ ↦ (0 : ℂ)) := by
    refine hae_sum.symm.trans ?_
    rw [hsum]
    exact Lp.coeFn_zero ℂ 2 (volume.restrict (Icc 0 τ))
  have hcont_lhs : ContinuousOn
      (fun t : ℝ ↦ ∑ k ∈ s, g k * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))) (Icc 0 τ) :=
    Continuous.continuousOn (by fun_prop)
  have heqOn : EqOn
      (fun t : ℝ ↦ ∑ k ∈ s, g k * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)))
      (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 τ) :=
    Measure.eqOn_Icc_of_ae_eq volume hτ.ne hae_zero hcont_lhs continuousOn_const
  have hIoo : ∀ t ∈ Ioo 0 τ, ∑ i : Fin m, c i * Complex.exp (α i * (t : ℂ)) = 0 := by
    intro t ht
    have h0 := heqOn (Ioo_subset_Icc_self ht)
    let f : ι → ℂ := fun k ↦ g k * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))
    have hbij : ∑ i : Fin m, c i * Complex.exp (α i * (t : ℂ)) = ∑ k ∈ s, f k := by
      have h1 : ∑ i : Fin m, c i * Complex.exp (α i * (t : ℂ)) =
          ∑ i : Fin m, f (e.symm i).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [c, α, f, mul_assoc]
      rw [h1, Equiv.sum_comp e.symm (fun x : s ↦ f x.1)]
      exact Finset.sum_attach s f
    exact hbij.trans h0
  have hc0 : c = 0 := eq_zero_of_sum_complex_exp_eqOn_Ioo hα_inj hτ hIoo
  intro k hk
  simpa [c] using congr_fun hc0 (e ⟨k, hk⟩)

private lemma injective_signedFreq {ω : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < ω j)
    (hinj : Function.Injective ω) :
    Function.Injective (Sum.elim ω (fun j : ℕ ↦ -ω j)) := by
  rintro (j | j) (k | k) h
  · exact congrArg Sum.inl (hinj h)
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    linarith [hpos j, hpos k]
  · exfalso
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    linarith [hpos j, hpos k]
  · simp only [Sum.elim_inr, neg_inj] at h
    exact congrArg Sum.inr (hinj h)

/-- For any sequence `ω : ℕ → ℝ` of mutually distinct positive real frequencies and any $\tau > 0$,
the two-sided exponential system $\{e^{\pm i \omega_j t}\}_{j \in \mathbb{N}}$ is linearly
independent in $L^2([0, \tau], \mathbb{C})$. -/
theorem linearIndependent_signedExpIccLp {ω : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < ω j)
    (hinj : Function.Injective ω) {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℂ (signedExpIccLp τ ω) := by
  have hfun : signedExpIccLp τ ω = fun x : ℕ ⊕ ℕ ↦
      expIccLp τ (Sum.elim ω (fun j : ℕ ↦ -ω j) x) := by
    ext (j | j) <;> rfl
  rw [hfun]
  exact linearIndependent_expIccLp (injective_signedFreq hpos hinj) hτ

/-- Specialization of $L^2([0, \tau], \mathbb{C})$ linear independence of
$\{e^{\pm i \omega_j t}\}_{j \in \mathbb{N}}$ to strictly increasing positive sequences satisfying
`HasZeroUpperFrequencyDensity ω`. -/
theorem linearIndependent_signedExpIccLp_of_zeroUpperDensity {ω : ℕ → ℝ}
    (hpos : ∀ j : ℕ, 0 < ω j) (hmono : StrictMono ω)
    (hdens : HasZeroUpperFrequencyDensity ω) {τ : ℝ} (hτ : 0 < τ) :
    (∀ a b : ℝ, (freqIndexSet ω a b).Finite) ∧
      LinearIndependent ℂ (signedExpIccLp τ ω) :=
  ⟨hdens.1, linearIndependent_signedExpIccLp hpos hmono.injective hτ⟩

/-- Pointwise finite real trigonometric uniqueness on an open interval: if `ω : ℕ → ℝ` consists of
mutually distinct positive frequencies and a finite linear combination of `cos(ω_j t)` and
`sin(ω_j t)` vanishes on `Ioo 0 τ` (`τ > 0`), then all coefficients vanish. -/
theorem eq_zero_of_finset_sum_cos_sin_eqOn_Ioo {ω : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < ω j)
    (hinj : Function.Injective ω) {τ : ℝ} (hτ : 0 < τ) (s : Finset ℕ) (a b : ℕ → ℝ)
    (hzero : ∀ t ∈ Ioo 0 τ,
      ∑ j ∈ s, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) = 0) :
    ∀ j ∈ s, a j = 0 ∧ b j = 0 := by
  classical
  let e := s.equivFin
  let n := s.card
  let α : Fin n ⊕ Fin n → ℂ :=
    Sum.elim (fun r : Fin n ↦ Complex.I * (ω (e.symm r) : ℂ))
      (fun r : Fin n ↦ -(Complex.I * (ω (e.symm r) : ℂ)))
  let c : Fin n ⊕ Fin n → ℂ :=
    Sum.elim (fun r : Fin n ↦ ((a (e.symm r) : ℂ) - Complex.I * (b (e.symm r) : ℂ)) / 2)
      (fun r : Fin n ↦ ((a (e.symm r) : ℂ) + Complex.I * (b (e.symm r) : ℂ)) / 2)
  have hα_inj : Function.Injective α := by
    rintro (r₁ | r₁) (r₂ | r₂) h
    · simp only [α, Sum.elim_inl] at h
      have hreal := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)
      exact congrArg Sum.inl (e.symm.injective (Subtype.ext (hinj hreal)))
    · exfalso
      simp only [α, Sum.elim_inl, Sum.elim_inr] at h
      have h1 : Complex.I * ((ω (e.symm r₁) + ω (e.symm r₂) : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination h
      have h2 : ω (e.symm r₁) + ω (e.symm r₂) = 0 :=
        Complex.ofReal_eq_zero.mp (mul_left_cancel₀ Complex.I_ne_zero (h1.trans (mul_zero _).symm))
      linarith [hpos (e.symm r₁), hpos (e.symm r₂)]
    · exfalso
      simp only [α, Sum.elim_inl, Sum.elim_inr] at h
      have h1 : Complex.I * ((ω (e.symm r₁) + ω (e.symm r₂) : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination -h
      have h2 : ω (e.symm r₁) + ω (e.symm r₂) = 0 :=
        Complex.ofReal_eq_zero.mp (mul_left_cancel₀ Complex.I_ne_zero (h1.trans (mul_zero _).symm))
      linarith [hpos (e.symm r₁), hpos (e.symm r₂)]
    · simp only [α, Sum.elim_inr, neg_inj] at h
      have hreal := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h)
      exact congrArg Sum.inr (e.symm.injective (Subtype.ext (hinj hreal)))
  have hsum_exp : ∀ t ∈ Ioo 0 τ,
      ∑ p : Fin n ⊕ Fin n, c p * Complex.exp (α p * (t : ℂ)) = 0 := by
    intro t ht
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    let f : ℕ → ℂ := fun j ↦
      (((a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t) : ℝ) : ℂ))
    have euler_term : ∀ r : Fin n,
        c (Sum.inl r) * Complex.exp (α (Sum.inl r) * (t : ℂ)) +
          c (Sum.inr r) * Complex.exp (α (Sum.inr r) * (t : ℂ)) =
        f (e.symm r).1 := fun r ↦ by
      simp only [c, α, f, Sum.elim_inl, Sum.elim_inr]
      have hexp_pos : Complex.exp (Complex.I * (ω (e.symm r) : ℂ) * (t : ℂ)) =
          (Real.cos (ω (e.symm r) * t) : ℂ) +
            (Real.sin (ω (e.symm r) * t) : ℂ) * Complex.I := by
        have harg : Complex.I * (ω (e.symm r) : ℂ) * (t : ℂ) =
            ((ω (e.symm r) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hexp_neg : Complex.exp (-(Complex.I * (ω (e.symm r) : ℂ)) * (t : ℂ)) =
          (Real.cos (ω (e.symm r) * t) : ℂ) -
            (Real.sin (ω (e.symm r) * t) : ℂ) * Complex.I := by
        have harg : -(Complex.I * (ω (e.symm r) : ℂ)) * (t : ℂ) =
            ((-(ω (e.symm r) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        ring
      rw [hexp_pos, hexp_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -((b (e.symm r) : ℂ) * (Real.sin (ω (e.symm r) * t) : ℂ)) * hI2
    simp_rw [euler_term]
    have hbij : ∑ r : Fin n, f (e.symm r).1 = ∑ j ∈ s, f j :=
      (Equiv.sum_comp e.symm (fun x : s ↦ f x.1)).trans (Finset.sum_attach s f)
    rw [hbij]
    have hcast : ∑ j ∈ s, f j =
        (((∑ j ∈ s, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) : ℝ) : ℂ)) := by
      simp [f]
    rw [hcast, hzero t ht, Complex.ofReal_zero]
  let ef := Fintype.equivFin (Fin n ⊕ Fin n)
  have hc_fin : (c ∘ ef.symm) = 0 := by
    apply eq_zero_of_sum_complex_exp_eqOn_Ioo (hα_inj.comp ef.symm.injective) hτ
    intro t ht
    simpa [Function.comp_apply] using (Equiv.sum_comp ef.symm
      (fun p : Fin n ⊕ Fin n ↦ c p * Complex.exp (α p * (t : ℂ)))).trans (hsum_exp t ht)
  have hc0 : ∀ p : Fin n ⊕ Fin n, c p = 0 := fun p ↦ by
    simpa using congr_fun hc_fin (ef p)
  intro j hj
  let r := e ⟨j, hj⟩
  have he_r : e.symm r = ⟨j, hj⟩ := e.symm_apply_apply ⟨j, hj⟩
  have h1 : ((a j : ℂ) - Complex.I * (b j : ℂ)) / 2 = 0 := by
    simpa [c, r, he_r] using hc0 (Sum.inl r)
  have h2 : ((a j : ℂ) + Complex.I * (b j : ℂ)) / 2 = 0 := by
    simpa [c, r, he_r] using hc0 (Sum.inr r)
  have ha_c : (a j : ℂ) = 0 := by linear_combination h1 + h2
  have hb_I : Complex.I * (b j : ℂ) = 0 := by linear_combination h2 - h1
  have hb_c : (b j : ℂ) = 0 := mul_left_cancel₀ Complex.I_ne_zero (hb_I.trans (mul_zero _).symm)
  exact ⟨Complex.ofReal_injective ha_c, Complex.ofReal_injective hb_c⟩

/-- For any sequence `ω : ℕ → ℝ` of mutually distinct positive real frequencies and any $\tau > 0$,
the real trigonometric system $\{\cos(\omega_j t), \sin(\omega_j t)\}_{j \in \mathbb{N}}$ is
linearly independent in $L^2([0, \tau], \mathbb{R})$. -/
theorem linearIndependent_cosSinIccLp {ω : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < ω j)
    (hinj : Function.Injective ω) {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℝ (cosSinIccLp τ ω) := by
  classical
  rw [linearIndependent_iff']
  intro u g hsum
  let s : Finset ℕ := u.biUnion fun p ↦ match p with | Sum.inl j => {j} | Sum.inr j => {j}
  let a : ℕ → ℝ := fun j ↦ if Sum.inl j ∈ u then g (Sum.inl j) else 0
  let b : ℕ → ℝ := fun j ↦ if Sum.inr j ∈ u then g (Sum.inr j) else 0
  have hu_sub : u ⊆ s.disjSum s := by
    intro p hp
    cases p with
    | inl j =>
      exact Finset.mem_disjSum.mpr
        (Or.inl ⟨j, Finset.mem_biUnion.mpr ⟨Sum.inl j, hp, by simp⟩, rfl⟩)
    | inr j =>
      exact Finset.mem_disjSum.mpr
        (Or.inr ⟨j, Finset.mem_biUnion.mpr ⟨Sum.inr j, hp, by simp⟩, rfl⟩)
  have hsum_s : ∑ j ∈ s, (a j • cosIccLp τ (ω j) + b j • sinIccLp τ (ω j)) = 0 := by
    let F : ℕ ⊕ ℕ → Lp ℝ 2 (volume.restrict (Icc 0 τ)) :=
      Sum.elim (fun j ↦ a j • cosIccLp τ (ω j)) (fun j ↦ b j • sinIccLp τ (ω j))
    have hdisj : ∑ p ∈ s.disjSum s, F p =
        ∑ j ∈ s, a j • cosIccLp τ (ω j) + ∑ j ∈ s, b j • sinIccLp τ (ω j) :=
      Finset.sum_disjSum s s F
    rw [Finset.sum_add_distrib, ← hdisj]
    have hcongr : ∑ p ∈ u, g p • cosSinIccLp τ ω p = ∑ p ∈ u, F p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      cases p <;> simp [F, a, b, hp]
    have hext : ∑ p ∈ u, F p = ∑ p ∈ s.disjSum s, F p := by
      refine Finset.sum_subset hu_sub fun p _ hp_not ↦ ?_
      cases p <;> simp [F, a, b, hp_not]
    exact hext.symm.trans (hcongr.symm.trans hsum)
  have hae_sum :
      (⇑(∑ j ∈ s, (a j • cosIccLp τ (ω j) + b j • sinIccLp τ (ω j))) : ℝ → ℝ)
        =ᵐ[volume.restrict (Icc 0 τ)]
        fun t : ℝ ↦ ∑ j ∈ s, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) := by
    refine (Lp.coeFn_finsetSum s
      (fun j ↦ a j • cosIccLp τ (ω j) + b j • sinIccLp τ (ω j))).trans ?_
    have h1 :
        (∑ j ∈ s, (⇑(a j • cosIccLp τ (ω j) + b j • sinIccLp τ (ω j)) : ℝ → ℝ))
          =ᵐ[volume.restrict (Icc 0 τ)]
        ∑ j ∈ s, fun t : ℝ ↦ a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t) :=
      eventuallyEq_sum fun j _ ↦ by
        filter_upwards [Lp.coeFn_add (a j • cosIccLp τ (ω j)) (b j • sinIccLp τ (ω j)),
          Lp.coeFn_smul (a j) (cosIccLp τ (ω j)), Lp.coeFn_smul (b j) (sinIccLp τ (ω j)),
          coeFn_cosIccLp τ (ω j), coeFn_sinIccLp τ (ω j)] with t hadd hsm1 hsm2 hcos hsin
        rw [hadd]
        change (a j • cosIccLp τ (ω j) : Lp ℝ 2 _) t + (b j • sinIccLp τ (ω j) : Lp ℝ 2 _) t = _
        rw [hsm1, hsm2]
        simp [hcos, hsin]
    exact h1.trans (ae_of_all _ fun t ↦ by simp)
  have hae_zero :
      (fun t : ℝ ↦ ∑ j ∈ s, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)))
        =ᵐ[volume.restrict (Icc 0 τ)] (fun _ : ℝ ↦ (0 : ℝ)) := by
    refine hae_sum.symm.trans ?_
    rw [hsum_s]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Icc 0 τ))
  have hcont_lhs : Continuous
      (fun t : ℝ ↦ ∑ j ∈ s, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t))) := by
    fun_prop
  have heqOn : EqOn
      (fun t : ℝ ↦ ∑ j ∈ s, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)))
      (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 τ) :=
    Measure.eqOn_Icc_of_ae_eq volume hτ.ne hae_zero hcont_lhs.continuousOn continuousOn_const
  have hab0 := eq_zero_of_finset_sum_cos_sin_eqOn_Ioo hpos hinj hτ s a b
    (fun t ht ↦ heqOn (Ioo_subset_Icc_self ht))
  intro p hp
  cases p with
  | inl j =>
    have hj : j ∈ s := Finset.mem_biUnion.mpr ⟨Sum.inl j, hp, by simp⟩
    simpa [a, hp] using (hab0 j hj).1
  | inr j =>
    have hj : j ∈ s := Finset.mem_biUnion.mpr ⟨Sum.inr j, hp, by simp⟩
    simpa [b, hp] using (hab0 j hj).2

/-! ### 3. Bohr–Fourier Uniqueness for Infinite Trigonometric Series on $[0, \infty)$ -/

private lemma integral_cos_mul_rate {α : ℝ} (hα : α ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.cos (α * t) = Real.sin (α * T) / α := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ Real.sin (α * s) / α) (Real.cos (α * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul α
    have h2 := (Real.hasDerivAt_sin (α * t)).comp t h1
    exact (h2.div_const α).congr_deriv (by field_simp [hα])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp

private lemma integral_sin_mul_rate {α : ℝ} (hα : α ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.sin (α * t) = (1 - Real.cos (α * T)) / α := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -Real.cos (α * s) / α) (Real.sin (α * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul α
    have h2 := ((Real.hasDerivAt_cos (α * t)).comp t h1).neg
    exact (h2.div_const α).congr_deriv (by field_simp [hα])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [mul_zero, Real.cos_zero]
  ring

private lemma tendsto_div_atTop_of_bounded {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ T : ℝ, 0 < T → |f T| ≤ C) :
    Tendsto (fun T : ℝ ↦ f T / T) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨C / ε + 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by
    have : 0 ≤ C / ε := div_nonneg hC hε.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hT_pos]
  have h1 : |f T| ≤ C := hbdd T hT_pos
  have h2 : C < ε * T := by
    have hlt : C / ε < T := lt_of_lt_of_le (lt_add_of_pos_right (C / ε) zero_lt_one) hT
    have hmul := mul_lt_mul_of_pos_left hlt hε
    have hcancel : ε * (C / ε) = C := mul_div_cancel₀ C hε.ne'
    linarith
  exact (div_lt_iff₀ hT_pos).mpr (lt_of_le_of_lt h1 h2)

private lemma tendsto_bohr_const :
    Tendsto (fun T : ℝ ↦ (∫ _ in (0 : ℝ)..T, (1 : ℝ)) / T) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
    simp [hT.ne']

private lemma tendsto_bohr_cos_rate {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.cos (γ * t)) / T) atTop (𝓝 0) := by
  refine tendsto_div_atTop_of_bounded (div_nonneg zero_le_one (abs_nonneg γ)) fun T _ ↦ ?_
  rw [integral_cos_mul_rate hγ, abs_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg γ)

private lemma tendsto_bohr_sin_rate {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.sin (γ * t)) / T) atTop (𝓝 0) := by
  refine tendsto_div_atTop_of_bounded (div_nonneg zero_le_two (abs_nonneg γ)) fun T _ ↦ ?_
  have hnum : |1 - Real.cos (γ * T)| ≤ 2 := by
    have hc := abs_le.mp (Real.abs_cos_le_one (γ * T))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [integral_sin_mul_rate hγ, abs_div]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg γ)

private lemma tendsto_bohr_two_terms {f φ₁ φ₂ : ℝ → ℝ} {c₁ c₂ L₁ L₂ : ℝ}
    (h₁ : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, φ₁ t) / T) atTop (𝓝 L₁))
    (h₂ : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, φ₂ t) / T) atTop (𝓝 L₂))
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hf : ∀ t : ℝ, f t = c₁ * φ₁ t + c₂ * φ₂ t) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f t) / T) atTop (𝓝 (c₁ * L₁ + c₂ * L₂)) := by
  have heq : (fun T : ℝ ↦ c₁ * ((∫ t in (0 : ℝ)..T, φ₁ t) / T) +
      c₂ * ((∫ t in (0 : ℝ)..T, φ₂ t) / T)) =
      fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, f t) / T := by
    ext T; simp_rw [hf]
    rw [intervalIntegral.integral_add ((hφ₁.const_mul c₁).intervalIntegrable 0 T)
        ((hφ₂.const_mul c₂).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  exact heq ▸ (h₁.const_mul c₁).add (h₂.const_mul c₂)

private lemma tendsto_bohr_cos_cos_self {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.cos (ω * t) * Real.cos (ω * t)) / T)
      atTop (𝓝 (1 / 2)) := by
  simpa using tendsto_bohr_two_terms (c₁ := 1 / 2) (c₂ := 1 / 2)
    tendsto_bohr_const (tendsto_bohr_cos_rate (γ := 2 * ω) (by positivity))
    continuous_const (by fun_prop) fun t ↦ by
      have h := Real.cos_two_mul (ω * t)
      rw [← mul_assoc] at h; linarith [sq (Real.cos (ω * t))]

private lemma tendsto_bohr_sin_sin_self {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.sin (ω * t) * Real.sin (ω * t)) / T)
      atTop (𝓝 (1 / 2)) := by
  simpa using tendsto_bohr_two_terms (c₁ := 1 / 2) (c₂ := -1 / 2)
    tendsto_bohr_const (tendsto_bohr_cos_rate (γ := 2 * ω) (by positivity))
    continuous_const (by fun_prop) fun t ↦ by
      have h1 := Real.sin_sq_add_cos_sq (ω * t)
      have h2 := Real.cos_two_mul (ω * t)
      rw [← mul_assoc] at h2; linarith [sq (Real.sin (ω * t)), sq (Real.cos (ω * t))]

private lemma tendsto_bohr_cos_cos_ne {α β : ℝ} (hposα : 0 < α) (hposβ : 0 < β) (hne : α ≠ β) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.cos (α * t) * Real.cos (β * t)) / T)
      atTop (𝓝 0) := by
  simpa using tendsto_bohr_two_terms (c₁ := 1 / 2) (c₂ := 1 / 2)
    (tendsto_bohr_cos_rate (sub_ne_zero.mpr hne))
    (tendsto_bohr_cos_rate (γ := α + β) (by linarith))
    (by fun_prop) (by fun_prop) fun t ↦ by
      have h1 := Real.cos_sub (α * t) (β * t); have h2 := Real.cos_add (α * t) (β * t)
      rw [← sub_mul] at h1; rw [← add_mul] at h2; linarith

private lemma tendsto_bohr_sin_sin_ne {α β : ℝ} (hposα : 0 < α) (hposβ : 0 < β) (hne : α ≠ β) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.sin (α * t) * Real.sin (β * t)) / T)
      atTop (𝓝 0) := by
  simpa using tendsto_bohr_two_terms (c₁ := 1 / 2) (c₂ := -1 / 2)
    (tendsto_bohr_cos_rate (sub_ne_zero.mpr hne))
    (tendsto_bohr_cos_rate (γ := α + β) (by linarith))
    (by fun_prop) (by fun_prop) fun t ↦ by
      have h1 := Real.cos_sub (α * t) (β * t); have h2 := Real.cos_add (α * t) (β * t)
      rw [← sub_mul] at h1; rw [← add_mul] at h2; linarith

private lemma tendsto_bohr_sin_cos {α β : ℝ} (hposα : 0 < α) (hposβ : 0 < β) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.sin (α * t) * Real.cos (β * t)) / T)
      atTop (𝓝 0) := by
  by_cases hne : α = β
  · subst hne
    simpa using tendsto_bohr_two_terms (c₁ := 1 / 2) (c₂ := 0)
      (tendsto_bohr_sin_rate (γ := 2 * α) (by positivity))
      (φ₂ := fun _ ↦ 0) (L₂ := 0) (by simp)
      (by fun_prop) continuous_const fun t ↦ by
        have h := Real.sin_two_mul (α * t)
        rw [← mul_assoc] at h; linarith
  · simpa using tendsto_bohr_two_terms (c₁ := 1 / 2) (c₂ := 1 / 2)
      (tendsto_bohr_sin_rate (γ := α + β) (by linarith))
      (tendsto_bohr_sin_rate (sub_ne_zero.mpr hne))
      (by fun_prop) (by fun_prop) fun t ↦ by
        have h1 := Real.sin_add (α * t) (β * t); have h2 := Real.sin_sub (α * t) (β * t)
        rw [← add_mul] at h1; rw [← sub_mul] at h2; linarith

/-- Helper for interchanging an $\ell^1$ trigonometric series with a bounded continuous multiplier
`φ` (`|φ t| ≤ 1`) in a Bohr–Fourier mean on `[0, T]`. -/
private lemma bohr_mean_tsum_eq_zero {ω a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (hzero : ∀ t : ℝ, 0 ≤ t →
      ∑' j : ℕ, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) = 0)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bdd : ∀ t : ℝ, |φ t| ≤ 1)
    {L : ℕ → ℝ}
    (hlim : ∀ j : ℕ, Tendsto (fun T : ℝ ↦
      (∫ t in (0 : ℝ)..T,
        (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t) / T) atTop (𝓝 (L j))) :
    ∑' j : ℕ, L j = 0 := by
  have hdom : Summable (fun j : ℕ ↦ |a j| + |b j|) := ha.abs.add hb.abs
  let F : ℝ → ℕ → ℝ := fun T j ↦
    (∫ t in (0 : ℝ)..T,
      (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t) / T
  have hpt : ∀ (j : ℕ) (t : ℝ),
      ‖(a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t‖ ≤ |a j| + |b j| :=
    fun j t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)| * |φ t|
          ≤ (|a j| * 1 + |b j| * 1) * 1 := by
            gcongr
            · refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul]
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_sin_le_one _
            · exact hφ_bdd t
        _ = |a j| + |b j| := by ring
  have hF_bound : ∀ᶠ T : ℝ in atTop, ∀ j : ℕ, ‖F T j‖ ≤ |a j| + |b j| := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT j
    change ‖(∫ t in (0 : ℝ)..T, _) / T‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT, intervalIntegral.integral_of_le hT.le]
    refine (div_le_iff₀ hT).mpr ?_
    calc |∫ t in Ioc 0 T, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t|
        ≤ ∫ t in Ioc 0 T, (|a j| + |b j|) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ (hpt j))
      _ = (|a j| + |b j|) * T := by simp [Real.volume_real_Ioc_of_le hT.le, mul_comm]
  have htsum_tendsto : Tendsto (fun T : ℝ ↦ ∑' j : ℕ, F T j) atTop (𝓝 (∑' j : ℕ, L j)) :=
    tendsto_tsum_of_dominated_convergence hdom hlim hF_bound
  have htsum_zero : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atTop] fun T : ℝ ↦ ∑' j : ℕ, F T j := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    symm
    have hInt : ∀ j : ℕ, Integrable
        (fun t : ℝ ↦ (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t)
        (volume.restrict (Ioc 0 T)) := fun j ↦ Continuous.integrableOn_Ioc (by fun_prop)
    have hSumInt : Summable (fun j : ℕ ↦ ∫ t in Ioc 0 T,
        ‖(a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) (hdom.mul_right T)
      calc ∫ t in Ioc 0 T, ‖(a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t‖
          ≤ ∫ t in Ioc 0 T, (|a j| + |b j|) :=
            integral_mono (hInt j).norm (integrable_const _) (hpt j)
        _ = (|a j| + |b j|) * T := by simp [Real.volume_real_Ioc_of_le hT.le, mul_comm]
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hInt hSumInt
    have hF_rw : (∑' j : ℕ, F T j) =
        (∑' j : ℕ, ∫ t in Ioc 0 T,
          (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t) / T := by
      rw [← tsum_div_const]
      congr 1; ext j
      change (∫ t in (0 : ℝ)..T, _) / T = _
      rw [intervalIntegral.integral_of_le hT.le]
    rw [hF_rw, hswap]
    have hint_zero : (∫ t in Ioc 0 T,
        ∑' j : ℕ, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) * φ t) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [tsum_mul_right, hzero t ht.1.le, zero_mul]
    rw [hint_zero, zero_div]
  exact tendsto_nhds_unique htsum_tendsto (tendsto_const_nhds.congr' htsum_zero)

/-- Infinite $\ell^1$ trigonometric series uniqueness on $[0, \infty)$: if `ω : ℕ → ℝ` consists of
mutually distinct positive real frequencies, `a, b : ℕ → ℝ` are summable, and
`∑' j, (a j * cos(ω j * t) + b j * sin(ω j * t)) = 0` for all `t ≥ 0`, then `a j = 0` and `b j = 0`
for every `j : ℕ`. -/
theorem eq_zero_of_tsum_cos_sin_eq_zero {ω : ℕ → ℝ} (hpos : ∀ j : ℕ, 0 < ω j)
    (hinj : Function.Injective ω) {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (hzero : ∀ t : ℝ, 0 ≤ t →
      ∑' j : ℕ, (a j * Real.cos (ω j * t) + b j * Real.sin (ω j * t)) = 0) :
    ∀ k : ℕ, a k = 0 ∧ b k = 0 := by
  intro k
  have ha_zero : a k = 0 := by
    have hcos_sum := bohr_mean_tsum_eq_zero ha hb hzero
      (φ := fun t : ℝ ↦ Real.cos (ω k * t)) (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _)
      (L := fun j : ℕ ↦ if j = k then a k / 2 else 0) fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]
          simpa [div_eq_mul_inv] using tendsto_bohr_two_terms (c₁ := a j) (c₂ := b j)
            (tendsto_bohr_cos_cos_self (hpos j)) (tendsto_bohr_sin_cos (hpos j) (hpos j))
            (by fun_prop) (by fun_prop) fun _ ↦ by ring
        · simp only [hjk, ↓reduceIte]
          simpa using tendsto_bohr_two_terms (c₁ := a j) (c₂ := b j)
            (tendsto_bohr_cos_cos_ne (hpos j) (hpos k) (hinj.ne hjk))
            (tendsto_bohr_sin_cos (hpos j) (hpos k))
            (by fun_prop) (by fun_prop) fun _ ↦ by ring
    rw [tsum_ite_eq k (fun _ : ℕ ↦ a k / 2)] at hcos_sum
    linarith
  have hb_zero : b k = 0 := by
    have hsin_sum := bohr_mean_tsum_eq_zero ha hb hzero
      (φ := fun t : ℝ ↦ Real.sin (ω k * t)) (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _)
      (L := fun j : ℕ ↦ if j = k then b k / 2 else 0) fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]
          simpa [div_eq_mul_inv] using tendsto_bohr_two_terms (c₁ := a j) (c₂ := b j)
            (tendsto_bohr_sin_cos (hpos j) (hpos j)) (tendsto_bohr_sin_sin_self (hpos j))
            (by fun_prop) (by fun_prop) fun _ ↦ by ring
        · simp only [hjk, ↓reduceIte]
          simpa using tendsto_bohr_two_terms (c₁ := a j) (c₂ := b j)
            (tendsto_bohr_sin_cos (hpos k) (hpos j))
            (tendsto_bohr_sin_sin_ne (hpos j) (hpos k) (hinj.ne hjk))
            (by fun_prop) (by fun_prop) fun _ ↦ by ring
    rw [tsum_ite_eq k (fun _ : ℕ ↦ b k / 2)] at hsin_sum
    linarith
  exact ⟨ha_zero, hb_zero⟩

/-- Uniqueness for $\ell^2$-weighted infinite modal series on $[0, \infty)$: if `ω : ℕ → ℝ`
consists of mutually distinct positive real frequencies, `c : Fin r → lp (fun _ : ℕ ↦ ℝ) 2`
satisfies `∀ j, ∃ s, c s j ≠ 0`, `ξ, η : lp (fun _ : ℕ ↦ ℝ) 2`, and for every sensor `s` and
every `t ≥ 0`
`∑' j, c s j * (ξ j * cos(ω j * t) + η j * sin(ω j * t)) = 0`,
then `ξ = 0` and `η = 0`. -/
theorem eq_zero_of_lp_tsum_cos_sin_eq_zero {r : ℕ} {ω : ℕ → ℝ}
    (hpos : ∀ j : ℕ, 0 < ω j) (hinj : Function.Injective ω)
    (c : Fin r → lp (fun _ : ℕ ↦ ℝ) 2) (hc_nz : ∀ j : ℕ, ∃ s : Fin r, c s j ≠ 0)
    (ξ η : lp (fun _ : ℕ ↦ ℝ) 2)
    (hzero : ∀ (s : Fin r) (t : ℝ), 0 ≤ t →
      ∑' j : ℕ, c s j * (ξ j * Real.cos (ω j * t) + η j * Real.sin (ω j * t)) = 0) :
    ξ = 0 ∧ η = 0 := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  have hprod : ∀ s : Fin r, ∀ j : ℕ, c s j * ξ j = 0 ∧ c s j * η j = 0 := fun s ↦ by
    have ha_sum : Summable (fun j : ℕ ↦ c s j * ξ j) := by
      refine Summable.of_norm ?_
      simpa [norm_mul] using lp.summable_mul hpq (c s) ξ
    have hb_sum : Summable (fun j : ℕ ↦ c s j * η j) := by
      refine Summable.of_norm ?_
      simpa [norm_mul] using lp.summable_mul hpq (c s) η
    refine eq_zero_of_tsum_cos_sin_eq_zero hpos hinj ha_sum hb_sum fun t ht ↦ ?_
    have hrew : (fun j : ℕ ↦
        (c s j * ξ j) * Real.cos (ω j * t) + (c s j * η j) * Real.sin (ω j * t)) =
        fun j : ℕ ↦ c s j * (ξ j * Real.cos (ω j * t) + η j * Real.sin (ω j * t)) := by
      ext j; ring
    rw [hrew]
    exact hzero s t ht
  constructor
  · ext j
    obtain ⟨s, hs⟩ := hc_nz j
    exact (mul_eq_zero.mp (hprod s j).1).resolve_left hs
  · ext j
    obtain ⟨s, hs⟩ := hc_nz j
    exact (mul_eq_zero.mp (hprod s j).2).resolve_left hs

end Papers.arxiv_2211_01918

