module

/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2205_06694.CopulaBounds
public import Papers.arxiv_2205_06694.SampleAsymptotics

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Extended-Valued Local R-Hat Diagnostics and Discontinuous-Distribution Counterexamples

This module develops the extended $[0, \infty]$-valued (`ℝ≥0∞`) formulations of the population,
sample, and two-chain copula local Gelman--Rubin diagnostics, eliminating division-by-zero
totalization and unbounded real-supremum truncation on separated or discontinuous chains, and
proves counterexamples showing that distribution-freeness of the sample supremum $\hat{R}_\infty$
fails without continuity of the common marginal cumulative distribution function.

## Main declarations

* `Papers.arxiv_2205_06694.localRValExt`, `Papers.arxiv_2205_06694.localRExt`,
  `Papers.arxiv_2205_06694.localRInfExt`: extended-valued ($[0, \infty]$) algebraic and
  functional population local $R(x)$ and supremum $R_\infty$, returning `⊤` ($+\infty$) when
  `withinVar = 0` and `betweenVar ≠ 0` and agreeing via `ENNReal.ofReal` with `localRVal` /
  `localR` / `localRInf` whenever no blowup occurs
  (`Papers.arxiv_2205_06694.localRValExt_eq_ofReal`,
  `Papers.arxiv_2205_06694.localRInfExt_eq_ofReal_localRInf`).
* `Papers.arxiv_2205_06694.localRExt_ge_one`,
  `Papers.arxiv_2205_06694.localRExt_eq_one_iff`,
  `Papers.arxiv_2205_06694.localRExt_cdf_eq_one_iff`,
  `Papers.arxiv_2205_06694.localR_eq_one_and_no_blowup_iff`,
  `Papers.arxiv_2205_06694.tendsto_localRExt_atBot`,
  `Papers.arxiv_2205_06694.tendsto_localRExt_atTop`,
  `Papers.arxiv_2205_06694.continuous_localRExt_of_overlapping`,
  `Papers.arxiv_2205_06694.localRInfExt_lt_top_of_overlapping`: unconditional population
  properties in $[0, \infty]$ valid for arbitrary (not necessarily continuous) cumulative
  distribution functions.
* `Papers.arxiv_2205_06694.empiricalLocalRExt`,
  `Papers.arxiv_2205_06694.empiricalLocalRInfExt`,
  `Papers.arxiv_2205_06694.ncard_range_empiricalLocalRExt_le`,
  `Papers.arxiv_2205_06694.ncard_range_empiricalLocalRExt_le_mul_succ`,
  `Papers.arxiv_2205_06694.empiricalLocalRInfExt_eq_sup'_sample`,
  `Papers.arxiv_2205_06694.empiricalLocalRInfExt_separated_eq_top`,
  `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_comp_quantile`,
  `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_pi_eq_uniform`,
  `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_pi_eq`: extended-valued sample local
  $\hat{R}(x)$ and $\hat{R}_\infty \in [0, \infty]$, exact finite-sample attainment, blowup to
  `⊤` on separated sample chains, and distribution-freeness under continuous target distributions.
* `Papers.arxiv_2205_06694.twoChainRValExt`,
  `Papers.arxiv_2205_06694.twoChainRValExt_mono_right`,
  `Papers.arxiv_2205_06694.twoChainRValExt_le_of_bounds`: unrestricted $[0, \infty]$-valued
  two-chain monotonicity on all of $[0, 1]^2$, including the endpoint pair $(0, 1)$.
* `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInf_not_distributionFree`,
  `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInfExt_not_distributionFree`:
  counterexamples showing that for $m = 2$, $n = 2$ mutually independent i.i.d. chains with common
  law $F$, the law of $\hat{R}_\infty$ (both real-valued and $[0, \infty]$-valued) differs between
  $F = \delta_0$ and $F = \mathcal{U}(0, 1)$.

## Source correspondence

Anchored to `arXiv:2205.06694`:

* Proposition `prop-first` (`content/local_rhat.tex`, lines 47--61; `content/appendix.tex`,
  lines 125--145): `Papers.arxiv_2205_06694.localRExt_ge_one`,
  `Papers.arxiv_2205_06694.localRExt_eq_one_iff`,
  `Papers.arxiv_2205_06694.localRExt_cdf_eq_one_iff`,
  `Papers.arxiv_2205_06694.localR_eq_one_and_no_blowup_iff`,
  `Papers.arxiv_2205_06694.tendsto_localRExt_atBot`,
  `Papers.arxiv_2205_06694.tendsto_localRExt_atTop`,
  `Papers.arxiv_2205_06694.continuous_localRExt_of_overlapping`,
  `Papers.arxiv_2205_06694.localRInfExt_lt_top_of_overlapping`.
* Section 2.2 (`content/local_rhat.tex`, lines 63--75):
  `Papers.arxiv_2205_06694.empiricalLocalRExt`,
  `Papers.arxiv_2205_06694.empiricalLocalRInfExt`,
  `Papers.arxiv_2205_06694.ncard_range_empiricalLocalRExt_le`,
  `Papers.arxiv_2205_06694.ncard_range_empiricalLocalRExt_le_mul_succ`,
  `Papers.arxiv_2205_06694.empiricalLocalRInfExt_eq_sup'_sample`,
  `Papers.arxiv_2205_06694.empiricalLocalRInfExt_separated_eq_top`.
* Proposition `prop:asymptotic_R-hat` (i) (`content/local_rhat.tex`, lines 106--110;
  `content/appendix.tex`, lines 148--166, 562):
  `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_comp_quantile`,
  `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_pi_eq_uniform`,
  `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_pi_eq`,
  `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInf_not_distributionFree`,
  `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInfExt_not_distributionFree`.
* Lemma `lem:copule_bound` (`content/multivariate.tex`, lines 49--61; `content/appendix.tex`,
  lines 236--256): `Papers.arxiv_2205_06694.twoChainRValExt`,
  `Papers.arxiv_2205_06694.twoChainRValExt_mono_right`,
  `Papers.arxiv_2205_06694.twoChainRValExt_le_of_bounds`.

## Formalization Notes

* In Proposition `prop:asymptotic_R-hat` (i) (`content/local_rhat.tex`, lines 106--110 of
  `arXiv:2205.06694`), the theorem statement omits continuity of the common distribution $F$ and
  shared within-chain dependence structure (both of which are assumed in the paper's proof at
  `content/appendix.tex`, lines 148 and 562). Discontinuous distributions create sample ties that
  alter the finite-sample law of $\hat{R}_\infty$; see
  `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInf_not_distributionFree`,
  `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInfExt_not_distributionFree`, and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06694

open Function MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

/-! ### 1. Extended-Valued Algebraic and Population Local $R(x)$ and $R_\infty$ -/

section ExtendedPopulation

variable {m : ℕ} {α : Type*}

/-- Extended-valued local $R$-value in $[0, \infty]$ (`ℝ≥0∞`): returns `⊤` ($+\infty$) when the
within-chain variance vanishes while the between-chain variance is nonzero (separated degenerate
chains), and `ENNReal.ofReal (localRVal p)` otherwise (including `1` when both variances
vanish). -/
def localRValExt (p : Fin m → ℝ) : ℝ≥0∞ :=
  if withinVar p = 0 ∧ betweenVar p ≠ 0 then ⊤
  else ENNReal.ofReal (localRVal p)

/-- Extended-valued pointwise local $R$-function in $[0, \infty]$ (`ℝ≥0∞`) associated with an
$m$-tuple of functions $F : \mathrm{Fin}\, m \to \alpha \to \mathbb{R}$. -/
def localRExt (F : Fin m → α → ℝ) (x : α) : ℝ≥0∞ :=
  localRValExt (fun j ↦ F j x)

/-- Extended-valued supremum diagnostic $R_\infty = \sup_x R(x) \in [0, \infty]$ (`ℝ≥0∞`). -/
def localRInfExt (F : Fin m → α → ℝ) : ℝ≥0∞ :=
  ⨆ x : α, localRExt F x

/-- Explicit formula for `localRValExt`. -/
theorem localRValExt_def (p : Fin m → ℝ) :
    localRValExt p =
      if withinVar p = 0 ∧ betweenVar p ≠ 0 then ⊤
      else ENNReal.ofReal (localRVal p) :=
  (rfl)

/-- Explicit formula for `localRExt`. -/
theorem localRExt_def (F : Fin m → α → ℝ) (x : α) :
    localRExt F x = localRValExt (fun j ↦ F j x) :=
  (rfl)

/-- Explicit formula for `localRInfExt`. -/
theorem localRInfExt_def (F : Fin m → α → ℝ) :
    localRInfExt F = ⨆ x : α, localRExt F x :=
  (rfl)

@[simp]
theorem localRValExt_const (m : ℕ) (c : ℝ) : localRValExt (fun _ : Fin m ↦ c) = 1 := by
  simp [localRValExt_def]

/-- Survival symmetry for `localRValExt`. -/
@[simp]
theorem localRValExt_one_sub (p : Fin m → ℝ) :
    localRValExt (fun j ↦ 1 - p j) = localRValExt p := by
  simp [localRValExt_def]

@[simp]
theorem localRExt_one_sub (F : Fin m → α → ℝ) (x : α) :
    localRExt (fun j y ↦ 1 - F j y) x = localRExt F x :=
  localRValExt_one_sub (fun j ↦ F j x)

/-- Bridge to `localRVal` whenever `withinVar p = 0 → betweenVar p = 0`. -/
theorem localRValExt_eq_ofReal {p : Fin m → ℝ}
    (h : withinVar p = 0 → betweenVar p = 0) :
    localRValExt p = ENNReal.ofReal (localRVal p) := by
  rw [localRValExt_def, ite_eq_right (fun ⟨hw, hb⟩ ↦ hb (h hw))]

/-- Lower bound `1 ≤ localRValExt p` whenever every entry $p_j$ lies in $[0, 1]$. -/
theorem localRValExt_ge_one {p : Fin m → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) :
    1 ≤ localRValExt p := by
  rw [localRValExt_def]
  split_ifs
  · exact le_top
  · exact ENNReal.one_le_ofReal.mpr (localRVal_ge_one hp)

/-- Lower bound `1 ≤ localRExt F x` whenever all $F_j(x)$ lie in $[0, 1]$. -/
theorem localRExt_ge_one {F : Fin m → α → ℝ} {x : α} (hF : ∀ j, F j x ∈ Set.Icc 0 1) :
    1 ≤ localRExt F x :=
  localRValExt_ge_one hF

/-- Characterization of `localRValExt p = ⊤`: `localRValExt p = ⊤` if and only if
`withinVar p = 0` and `betweenVar p ≠ 0`. -/
theorem localRValExt_eq_top_iff (p : Fin m → ℝ) :
    localRValExt p = ⊤ ↔ withinVar p = 0 ∧ betweenVar p ≠ 0 := by
  rw [localRValExt_def]
  split_ifs with h <;> simp [h]

/-- Exact characterization of `localRValExt p = 1` for entries in $[0, 1]$: `localRValExt p = 1`
if and only if all entries $p_j$ coincide. -/
theorem localRValExt_eq_one_iff [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) :
    localRValExt p = 1 ↔ ∀ j k, p j = p k := by
  constructor
  · intro h
    by_cases hw : withinVar p = 0
    · by_cases hb : betweenVar p = 0
      · exact (betweenVar_eq_zero_iff p).mp hb
      · simp [localRValExt_def, hw, hb] at h
    · simp only [localRValExt_def, hw, false_and, ↓reduceIte] at h
      have hge1 : 1 ≤ localRVal p := localRVal_ge_one hp
      have hr1 : localRVal p = 1 := by
        have := congrArg ENNReal.toReal h
        simpa [ENNReal.toReal_ofReal (zero_le_one.trans hge1)] using this
      have hsq : localRVal p ^ 2 = 1 := by rw [hr1, one_pow]
      rw [localRVal_sq hp] at hsq
      have hdiv0 : betweenVar p / withinVar p = 0 := by linarith
      exact (betweenVar_eq_zero_iff p).mp ((div_eq_zero_iff.mp hdiv0).resolve_right hw)
  · intro h
    have hb0 : betweenVar p = 0 := (betweenVar_eq_zero_iff p).mpr h
    simp [localRValExt_def, hb0, localRVal_eq_one_of_const h]

/-- Unconditional equality characterization for $[0, 1]$-valued functions: `localRExt F x = 1` for
all $x$ if and only if $F_j = F_k$ for all $j, k$ (requiring no continuity assumption). -/
theorem localRExt_eq_one_iff [NeZero m] {F : Fin m → α → ℝ}
    (hF : ∀ j x, F j x ∈ Set.Icc 0 1) :
    (∀ x, localRExt F x = 1) ↔ ∀ j k, F j = F k := by
  simp_rw [localRExt_def, fun x ↦ localRValExt_eq_one_iff (fun j ↦ hF j x)]
  exact ⟨fun h j k ↦ funext fun x ↦ h x j k, fun h x j k ↦ congrFun (h j k) x⟩

/-- Unconditional equality characterization for arbitrary Borel measures $\mu_1, \dots, \mu_m$ on
$\mathbb{R}$ (including discrete, atomic, mixed, and separated distributions): the extended local
diagnostic satisfies $R(x) = 1$ for all $x \in \mathbb{R}$ if and only if all cumulative
distribution functions coincide. -/
theorem localRExt_cdf_eq_one_iff [NeZero m] (μ : Fin m → Measure ℝ) :
    (∀ x, localRExt (fun j ↦ cdf (μ j)) x = 1) ↔ ∀ j k, cdf (μ j) = cdf (μ k) := by
  rw [localRExt_eq_one_iff (fun j x ↦ ⟨cdf_nonneg (μ j) x, cdf_le_one (μ j) x⟩)]
  exact ⟨fun h j k ↦ StieltjesFunction.ext fun x ↦ congrFun (h j k) x,
    fun h j k ↦ congrArg (fun f : StieltjesFunction ℝ ↦ (f : ℝ → ℝ)) (h j k)⟩

/-- Real-valued equality characterization with explicit guard against the `0 < B, W = 0` blowup:
for arbitrary $[0, 1]$-valued functions $F_1, \dots, F_m$, `localR F x = 1` and
`withinVar = 0 → betweenVar = 0` hold at every $x$ if and only if $F_j = F_k$ for all $j, k$. -/
theorem localR_eq_one_and_no_blowup_iff [NeZero m] {F : Fin m → α → ℝ}
    (hF : ∀ j x, F j x ∈ Set.Icc 0 1) :
    (∀ x, localR F x = 1 ∧
      (withinVar (fun j ↦ F j x) = 0 → betweenVar (fun j ↦ F j x) = 0)) ↔
      ∀ j k, F j = F k := by
  rw [← localRExt_eq_one_iff hF]
  refine forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨hr, hno⟩
    rw [localRExt_def, localRValExt_eq_ofReal hno, ← localR_def, hr, ENNReal.ofReal_one]
  · intro hext
    have hno : withinVar (fun j ↦ F j x) = 0 → betweenVar (fun j ↦ F j x) = 0 := by
      intro hw
      by_contra hb
      rw [localRExt_def, (localRValExt_eq_top_iff _).mpr ⟨hw, hb⟩] at hext
      exact ENNReal.top_ne_one hext
    rw [localRExt_def, localRValExt_eq_ofReal hno, ← localR_def] at hext
    have hge1 : 1 ≤ localR F x := localR_ge_one (fun j ↦ hF j x)
    have hr : localR F x = 1 := by
      have := congrArg ENNReal.toReal hext
      simpa [ENNReal.toReal_ofReal (zero_le_one.trans hge1)] using this
    exact ⟨hr, hno⟩

/-- Bridge from `localRExt` to `localR` whenever `withinVar = 0 → betweenVar = 0` at `x`. -/
theorem localRExt_eq_ofReal {F : Fin m → α → ℝ} {x : α}
    (h : withinVar (fun j ↦ F j x) = 0 → betweenVar (fun j ↦ F j x) = 0) :
    localRExt F x = ENNReal.ofReal (localR F x) := by
  rw [localRExt_def, localR_def]
  exact localRValExt_eq_ofReal h

/-- Bridge between the extended supremum `localRInfExt` and the real supremum `localRInf` whenever
no `W = 0, B ≠ 0` blowup occurs and `Set.range (localR F)` is bounded above on a nonempty
domain. -/
theorem localRInfExt_eq_ofReal_localRInf [Nonempty α] {F : Fin m → α → ℝ}
    (hF : ∀ j x, F j x ∈ Set.Icc 0 1)
    (hno_top : ∀ x, withinVar (fun j ↦ F j x) = 0 → betweenVar (fun j ↦ F j x) = 0)
    (hbdd : BddAbove (Set.range (localR F))) :
    localRInfExt F = ENNReal.ofReal (localRInf F) := by
  have heq : ∀ x, localRExt F x = ENNReal.ofReal (localR F x) :=
    fun x ↦ localRExt_eq_ofReal (hno_top x)
  rw [localRInfExt_def]
  simp_rw [heq]
  rw [localRInf_def]
  refine le_antisymm (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨x, rfl⟩)) ?_
  rcases hbdd with ⟨M, hM⟩
  have hge1 : ∀ x, 1 ≤ localR F x := fun x ↦ localR_ge_one (fun j ↦ hF j x)
  have hsup_nonneg : 0 ≤ sSup (Set.range (localR F)) := by
    inhabit α
    exact (zero_le_one.trans (hge1 default)).trans (le_csSup ⟨M, hM⟩ ⟨default, rfl⟩)
  have htop : (⨆ y, ENNReal.ofReal (localR F y)) ≤ ENNReal.ofReal M :=
    iSup_le fun y ↦ ENNReal.ofReal_le_ofReal (hM ⟨y, rfl⟩)
  have hne_top : (⨆ y, ENNReal.ofReal (localR F y)) ≠ ⊤ :=
    (lt_of_le_of_lt htop ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne_top, ENNReal.toReal_ofReal hsup_nonneg]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  have hx_le : ENNReal.ofReal (localR F x) ≤ ⨆ y, ENNReal.ofReal (localR F y) :=
    le_iSup (fun y ↦ ENNReal.ofReal (localR F y)) x
  exact ENNReal.toReal_ofReal (zero_le_one.trans (hge1 x)) ▸ ENNReal.toReal_mono hne_top hx_le

/-- Borel measurability of `localRValExt`. -/
@[fun_prop]
theorem measurable_localRValExt : Measurable (localRValExt (m := m)) := by
  change Measurable (fun p : Fin m → ℝ ↦ localRValExt p)
  simp_rw [localRValExt_def]
  have hw : Measurable (withinVar (m := m)) := by
    change Measurable (fun p : Fin m → ℝ ↦ withinVar p); simp_rw [withinVar_def]; fun_prop
  have hb : Measurable (betweenVar (m := m)) := by
    change Measurable (fun p : Fin m → ℝ ↦ betweenVar p); simp_rw [betweenVar_def]; fun_prop
  have hr : Measurable (fun p : Fin m → ℝ ↦ ENNReal.ofReal (localRVal p)) := by
    simp_rw [localRVal_def]
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (measurable_const.add (hb.div hw)))
  have hset : MeasurableSet {p : Fin m → ℝ | withinVar p = 0 ∧ betweenVar p ≠ 0} :=
    (hw (measurableSet_singleton 0)).inter (hb (measurableSet_singleton 0)).compl
  exact Measurable.ite hset measurable_const hr

/-- Lower-tail convergence in $[0, \infty]$: `localRExt (fun j ↦ cdf (μ j)) x → 1` as
$x \to -\infty$ for any $m$-tuple of cumulative distribution functions. -/
theorem tendsto_localRExt_atBot (μ : Fin m → Measure ℝ) :
    Tendsto (localRExt (fun j ↦ cdf (μ j))) atBot (𝓝 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hconst : localRExt (fun j : Fin 0 ↦ cdf (μ j)) = fun _ ↦ 1 := funext fun x ↦ by
      simp [localRExt_def, localRValExt_def, betweenVar_def, withinVar_def, localRVal_def]
    rw [hconst]; exact tendsto_const_nhds
  · have : NeZero m := ⟨hm⟩
    have hev : ∀ᶠ x in atBot, ∀ j : Fin m, cdf (μ j) x < 1 :=
      eventually_all.mpr fun j ↦ (tendsto_cdf_atBot (μ j)).eventually (gt_mem_nhds zero_lt_one)
    have heq : localRExt (fun j ↦ cdf (μ j)) =ᶠ[atBot]
        fun x ↦ ENNReal.ofReal (localR (fun j ↦ cdf (μ j)) x) := by
      filter_upwards [hev] with x hx
      refine localRExt_eq_ofReal fun hw ↦ ?_
      have hall := (withinVar_eq_zero_iff (fun j ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)).mp hw
      have h0 : ∀ j, cdf (μ j) x = 0 := fun j ↦ (hall j).resolve_right (hx j).ne
      exact (betweenVar_eq_zero_iff _).mpr fun j k ↦ (h0 j).trans (h0 k).symm
    simpa using (ENNReal.tendsto_ofReal (tendsto_localR_atBot μ)).congr' heq.symm

/-- Upper-tail convergence in $[0, \infty]$: `localRExt (fun j ↦ cdf (μ j)) x → 1` as
$x \to +\infty$ for any $m$-tuple of cumulative distribution functions. -/
theorem tendsto_localRExt_atTop (μ : Fin m → Measure ℝ) :
    Tendsto (localRExt (fun j ↦ cdf (μ j))) atTop (𝓝 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hconst : localRExt (fun j : Fin 0 ↦ cdf (μ j)) = fun _ ↦ 1 := funext fun x ↦ by
      simp [localRExt_def, localRValExt_def, betweenVar_def, withinVar_def, localRVal_def]
    rw [hconst]; exact tendsto_const_nhds
  · have : NeZero m := ⟨hm⟩
    have hev : ∀ᶠ x in atTop, ∀ j : Fin m, 0 < cdf (μ j) x :=
      eventually_all.mpr fun j ↦ (tendsto_cdf_atTop (μ j)).eventually (lt_mem_nhds zero_lt_one)
    have heq : localRExt (fun j ↦ cdf (μ j)) =ᶠ[atTop]
        fun x ↦ ENNReal.ofReal (localR (fun j ↦ cdf (μ j)) x) := by
      filter_upwards [hev] with x hx
      refine localRExt_eq_ofReal fun hw ↦ ?_
      have hall := (withinVar_eq_zero_iff (fun j ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)).mp hw
      have h1 : ∀ j, cdf (μ j) x = 1 := fun j ↦ (hall j).resolve_left (hx j).ne'
      exact (betweenVar_eq_zero_iff _).mpr fun j k ↦ (h1 j).trans (h1 k).symm
    simpa using (ENNReal.tendsto_ofReal (tendsto_localR_atTop μ)).congr' heq.symm

private lemma no_blowup_of_overlapping [NeZero m] {μ : Fin m → Measure ℝ}
    (hoverlap : ∃ x₀, ∀ j, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1) (x : ℝ)
    (hw : withinVar (fun j ↦ cdf (μ j) x) = 0) :
    betweenVar (fun j ↦ cdf (μ j) x) = 0 := by
  rcases hoverlap with ⟨x₀, hx₀⟩
  have hall := (withinVar_eq_zero_iff (fun j ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)).mp hw
  rcases le_or_gt x x₀ with hxx₀ | hx₀x
  · have h0 : ∀ j, cdf (μ j) x = 0 := fun j ↦
      (hall j).resolve_right fun hj1 ↦ by linarith [monotone_cdf (μ j) hxx₀, (hx₀ j).2]
    exact (betweenVar_eq_zero_iff _).mpr fun j k ↦ (h0 j).trans (h0 k).symm
  · have h1 : ∀ j, cdf (μ j) x = 1 := fun j ↦
      (hall j).resolve_left fun hj0 ↦ by linarith [monotone_cdf (μ j) hx₀x.le, (hx₀ j).1]
    exact (betweenVar_eq_zero_iff _).mpr fun j k ↦ (h1 j).trans (h1 k).symm

/-- Continuity of the extended-valued population local $R(x)$ when all cumulative distribution
functions `cdf (μ j)` are continuous and share an overlapping interior support point. -/
theorem continuous_localRExt_of_overlapping [NeZero m] {μ : Fin m → Measure ℝ}
    (hcont : ∀ j, Continuous (cdf (μ j)))
    (hoverlap : ∃ x₀, ∀ j, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1) :
    Continuous (localRExt (fun j ↦ cdf (μ j))) := by
  have heq : localRExt (fun j ↦ cdf (μ j)) =
      fun x ↦ ENNReal.ofReal (localR (fun j ↦ cdf (μ j)) x) :=
    funext fun x ↦ localRExt_eq_ofReal (no_blowup_of_overlapping hoverlap x)
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (continuous_localR_of_overlapping hcont hoverlap)

/-- Finiteness `localRInfExt < ⊤` of the extended supremum $R_\infty \in [0, \infty]$ when all
cumulative distribution functions `cdf (μ j)` are continuous with overlapping supports. -/
theorem localRInfExt_lt_top_of_overlapping [NeZero m] {μ : Fin m → Measure ℝ}
    (hcont : ∀ j, Continuous (cdf (μ j)))
    (hoverlap : ∃ x₀, ∀ j, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1) :
    localRInfExt (fun j ↦ cdf (μ j)) < ⊤ := by
  rw [localRInfExt_eq_ofReal_localRInf (fun j x ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (no_blowup_of_overlapping hoverlap) (bddAbove_range_localR_of_overlapping hcont hoverlap)]
  exact ENNReal.ofReal_lt_top

/-- On separated degenerate distributions such as $\delta_0$ and $\delta_1$, the extended supremum
diagnostic satisfies $R_\infty = \infty$ (`⊤`). -/
theorem localRInfExt_dirac_zero_one_eq_top :
    localRInfExt (fun j : Fin 2 ↦ cdf (![Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ)] j)) =
      ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [localRInfExt_def]
  refine le_trans ?_
    (le_iSup (fun x : ℝ ↦ localRExt
      (fun j : Fin 2 ↦ cdf (![Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ)] j)) x) 0)
  have hc0 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  have hc1 : cdf (Measure.dirac (1 : ℝ)) 0 = 0 := by
    rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    norm_num
  have hw0 : withinVar
      (fun j : Fin 2 ↦ cdf (![Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ)] j) 0) = 0 := by
    simp [withinVar_def, Fin.sum_univ_two, hc0, hc1]
  have hb0 : betweenVar
      (fun j : Fin 2 ↦ cdf (![Measure.dirac (0 : ℝ), Measure.dirac (1 : ℝ)] j) 0) ≠ 0 := by
    simp [betweenVar_def, Fin.sum_univ_two, hc0, hc1]; norm_num
  rw [localRExt_def, (localRValExt_eq_top_iff _).mpr ⟨hw0, hb0⟩]

end ExtendedPopulation

/-! ### 2. Extended-Valued Sample $\hat{R}(x)$, $\hat{R}_\infty$, and Distribution-Freeness -/

section ExtendedSample

variable {n m : ℕ}

/-- Extended-valued sample local Gelman--Rubin diagnostic $\hat{R}(x) \in [0, \infty]$ (`ℝ≥0∞`),
which evaluates to `⊤` ($+\infty$) whenever $\hat{W}(x) = 0$ and $\hat{B}(x) > 0$ (for instance
between two non-overlapping empirical chains). -/
def empiricalLocalRExt (θ : Fin n → Fin m → ℝ) (x : ℝ) : ℝ≥0∞ :=
  localRExt (empiricalChainCdf θ) x

/-- Extended-valued sample supremum diagnostic
$\hat{R}_\infty = \sup_{x \in \mathbb{R}} \hat{R}(x) \in [0, \infty]$ (`ℝ≥0∞`). -/
def empiricalLocalRInfExt (θ : Fin n → Fin m → ℝ) : ℝ≥0∞ :=
  localRInfExt (empiricalChainCdf θ)

/-- Explicit formula for `empiricalLocalRExt`. -/
theorem empiricalLocalRExt_def (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalLocalRExt θ x = localRExt (empiricalChainCdf θ) x :=
  (rfl)

/-- Explicit formula for `empiricalLocalRInfExt`. -/
theorem empiricalLocalRInfExt_def (θ : Fin n → Fin m → ℝ) :
    empiricalLocalRInfExt θ = localRInfExt (empiricalChainCdf θ) :=
  (rfl)

/-- Lower bound `1 ≤ empiricalLocalRExt θ x` for every sample array `θ` and evaluation point `x`. -/
theorem empiricalLocalRExt_ge_one (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    1 ≤ empiricalLocalRExt θ x :=
  localRExt_ge_one fun j ↦ empiricalChainCdf_mem_Icc θ j x

private def empiricalTotalCount (θ : Fin n → Fin m → ℝ) (x : ℝ) : ℕ :=
  ∑ j : Fin m, ∑ i : Fin n, if θ i j ≤ x then 1 else 0

private lemma empiricalTotalCount_le (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalTotalCount θ x ≤ n * m := by
  unfold empiricalTotalCount
  calc (∑ j : Fin m, ∑ i : Fin n, if θ i j ≤ x then 1 else 0)
      ≤ ∑ _j : Fin m, ∑ _i : Fin n, (1 : ℕ) :=
        sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = n * m := by simp [mul_comm]

private lemma empiricalChainCdf_eq_of_totalCount_eq {θ : Fin n → Fin m → ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hcount : empiricalTotalCount θ x = empiricalTotalCount θ y) :
    (fun j ↦ empiricalChainCdf θ j x) = fun j ↦ empiricalChainCdf θ j y := by
  have hle_j : ∀ j : Fin m,
      (∑ i : Fin n, if θ i j ≤ x then (1 : ℕ) else 0) ≤
        ∑ i : Fin n, if θ i j ≤ y then 1 else 0 := fun j ↦
    sum_le_sum fun i _ ↦ by
      by_cases hix : θ i j ≤ x
      · simp [hix, hix.trans hxy]
      · simp [hix]
  have heq_j : ∀ j : Fin m,
      (∑ i : Fin n, if θ i j ≤ x then (1 : ℕ) else 0) =
        ∑ i : Fin n, if θ i j ≤ y then 1 else 0 := fun j ↦
    (sum_eq_sum_iff_of_le (fun k _ ↦ hle_j k)).mp hcount j (mem_univ j)
  ext j
  rw [empiricalChainCdf_def, empiricalChainCdf_def]
  congr 1
  simpa using congrArg (Nat.cast (R := ℝ)) (heq_j j)

private lemma range_empiricalLocalRExt_subset (θ : Fin n → Fin m → ℝ) :
    Set.range (empiricalLocalRExt θ) ⊆
      Set.range (fun k : Fin (n * m + 1) ↦
        let _ : DecidablePred (fun k : ℕ ↦ ∃ x, empiricalTotalCount θ x = k) :=
          Classical.decPred _
        if h : ∃ x, empiricalTotalCount θ x = k.val then empiricalLocalRExt θ h.choose else 1) := by
  rintro _ ⟨x, rfl⟩
  let k : Fin (n * m + 1) :=
    ⟨empiricalTotalCount θ x, Nat.lt_succ_of_le (empiricalTotalCount_le θ x)⟩
  refine ⟨k, ?_⟩
  have hex : ∃ y, empiricalTotalCount θ y = k.val := ⟨x, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hcount : empiricalTotalCount θ hex.choose = empiricalTotalCount θ x := hex.choose_spec
  rcases le_total hex.choose x with hle | hle
  · simpa [empiricalLocalRExt_def, localRExt_def] using
      congrArg localRValExt (empiricalChainCdf_eq_of_totalCount_eq hle hcount)
  · simpa [empiricalLocalRExt_def, localRExt_def] using
      congrArg localRValExt (empiricalChainCdf_eq_of_totalCount_eq hle hcount.symm).symm

/-- Sharp cardinality bound on the number of distinct values in $[0, \infty]$ taken by the extended
empirical diagnostic `empiricalLocalRExt θ`: at most $n m + 1$. -/
theorem ncard_range_empiricalLocalRExt_le (θ : Fin n → Fin m → ℝ) :
    (Set.range (empiricalLocalRExt θ)).ncard ≤ n * m + 1 := by
  calc (Set.range (empiricalLocalRExt θ)).ncard
      ≤ (Set.range _).ncard :=
        Set.ncard_le_ncard (range_empiricalLocalRExt_subset θ) (Set.finite_range _)
    _ ≤ (Set.univ : Set (Fin (n * m + 1))).ncard := by
        simpa [Set.image_univ] using Set.ncard_image_le (s := (Set.univ : Set (Fin (n * m + 1))))
    _ = n * m + 1 := by simp

/-- Upper bound $m(n + 1)$ on the number of distinct values in $[0, \infty]$ taken by
`empiricalLocalRExt θ` for $m \ge 1$. -/
theorem ncard_range_empiricalLocalRExt_le_mul_succ [NeZero m] (θ : Fin n → Fin m → ℝ) :
    (Set.range (empiricalLocalRExt θ)).ncard ≤ m * (n + 1) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact (ncard_range_empiricalLocalRExt_le θ).trans (by nlinarith)

/-- Exact finite-sample evaluation of the extended supremum $\hat{R}_\infty \in [0, \infty]$: for
$n \ge 1$ and $m \ge 1$, `empiricalLocalRInfExt θ` is attained at the sample points
$\theta^{(i, j)}$ (including when it equals `⊤` on separated chains). -/
theorem empiricalLocalRInfExt_eq_sup'_sample [NeZero n] [NeZero m] (θ : Fin n → Fin m → ℝ) :
    empiricalLocalRInfExt θ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : Fin n × Fin m ↦ empiricalLocalRExt θ (θ ij.1 ij.2)) := by
  rw [empiricalLocalRInfExt_def, localRInfExt_def]
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun ij _ ↦ le_iSup (fun x ↦ localRExt (empiricalChainCdf θ) x)
      (θ ij.1 ij.2))
  refine iSup_le fun x ↦ ?_
  let S : Finset (Fin n × Fin m) := Finset.univ.filter (fun ij ↦ θ ij.1 ij.2 ≤ x)
  by_cases hS : S.Nonempty
  · obtain ⟨ij₀, hij₀_mem, hij₀_max⟩ := S.exists_max_image (fun ij ↦ θ ij.1 ij.2) hS
    have hθ₀_le : θ ij₀.1 ij₀.2 ≤ x := (mem_filter.mp hij₀_mem).2
    have hcdf_eq : (fun j ↦ empiricalChainCdf θ j x) =
        fun j ↦ empiricalChainCdf θ j (θ ij₀.1 ij₀.2) := by
      ext j; rw [empiricalChainCdf_def, empiricalChainCdf_def]; congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hix : θ i j ≤ x
      · simp [hix, hij₀_max (i, j) (mem_filter.mpr ⟨mem_univ _, hix⟩)]
      · have hnot : ¬θ i j ≤ θ ij₀.1 ij₀.2 := fun h ↦ hix (h.trans hθ₀_le)
        simp [hix, hnot]
    have hx_eq : localRExt (empiricalChainCdf θ) x = empiricalLocalRExt θ (θ ij₀.1 ij₀.2) := by
      simp only [empiricalLocalRExt_def, localRExt_def]; exact congrArg localRValExt hcdf_eq
    rw [hx_eq]
    exact Finset.le_sup' (fun ij : Fin n × Fin m ↦ empiricalLocalRExt θ (θ ij.1 ij.2))
      (mem_univ ij₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hlt : ∀ j i, x < θ i j := fun j i ↦ by
      by_contra hle
      have hmem : (i, j) ∈ S := mem_filter.mpr ⟨mem_univ _, not_lt.mp hle⟩
      simp [hS] at hmem
    have hzero : (fun j ↦ empiricalChainCdf θ j x) = fun _ ↦ (0 : ℝ) :=
      funext fun j ↦ empiricalChainCdf_eq_zero_of_forall_lt θ j (hlt j)
    have hx_eq : localRExt (empiricalChainCdf θ) x = 1 := by
      simp [localRExt_def, hzero, localRValExt_const]
    rw [hx_eq]
    let ij₀ : Fin n × Fin m :=
      (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)
    exact (empiricalLocalRExt_ge_one θ (θ ij₀.1 ij₀.2)).trans
      (Finset.le_sup' (fun ij : Fin n × Fin m ↦ empiricalLocalRExt θ (θ ij.1 ij.2))
        (mem_univ ij₀))

/-- If every sample draw in chain $j_1$ is strictly smaller than every sample draw in chain $j_2$
and every other chain lies either wholly $\le \max_i \theta^{(i, j_1)}$ or wholly above it, then
the extended sample supremum satisfies $\hat{R}_\infty = \infty$ (`⊤`); in particular, for two
separated chains ($m = 2$, $n \ge 1$) with $\max_i \theta^{(i, 1)} < \min_i \theta^{(i, 2)}$,
`empiricalLocalRInfExt θ = ⊤`. -/
theorem empiricalLocalRInfExt_separated_eq_top [NeZero n] {θ : Fin n → Fin 2 → ℝ}
    (hsep : ∀ i₁ i₂ : Fin n, θ i₁ 0 < θ i₂ 1) :
    empiricalLocalRInfExt θ = ⊤ := by
  obtain ⟨i₀, _, hi₀_max⟩ :=
    (Finset.univ : Finset (Fin n)).exists_max_image (fun i ↦ θ i 0) Finset.univ_nonempty
  rw [eq_top_iff, empiricalLocalRInfExt_eq_sup'_sample]
  refine le_trans ?_
    (Finset.le_sup' (fun ij : Fin n × Fin 2 ↦ empiricalLocalRExt θ (θ ij.1 ij.2))
      (mem_univ (i₀, (0 : Fin 2))))
  have hc0 : empiricalChainCdf θ 0 (θ i₀ 0) = 1 :=
    empiricalChainCdf_eq_one_of_forall_le θ 0 fun i ↦ hi₀_max i (mem_univ i)
  have hc1 : empiricalChainCdf θ 1 (θ i₀ 0) = 0 :=
    empiricalChainCdf_eq_zero_of_forall_lt θ 1 fun i ↦ hsep i₀ i
  have hw0 : withinVar (fun j : Fin 2 ↦ empiricalChainCdf θ j (θ i₀ 0)) = 0 := by
    simp [withinVar_def, Fin.sum_univ_two, hc0, hc1]
  have hb0 : betweenVar (fun j : Fin 2 ↦ empiricalChainCdf θ j (θ i₀ 0)) ≠ 0 := by
    simp [betweenVar_def, Fin.sum_univ_two, hc0, hc1]; norm_num
  rw [empiricalLocalRExt_def, localRExt_def, (localRValExt_eq_top_iff _).mpr ⟨hw0, hb0⟩]

/-- Measurability of the extended sample supremum diagnostic `empiricalLocalRInfExt` with respect
to the sample array `θ : Fin n → Fin m → ℝ`. -/
@[fun_prop]
theorem measurable_empiricalLocalRInfExt :
    Measurable (fun θ : Fin n → Fin m → ℝ ↦ empiricalLocalRInfExt θ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h : (fun θ : Fin 0 → Fin m → ℝ ↦ empiricalLocalRInfExt θ) = fun _ ↦ 1 := funext fun θ ↦ by
      have hx : ∀ x, localRValExt (fun j ↦ empiricalChainCdf θ j x) = 1 := fun x ↦ by
        simp [empiricalChainCdf_def, localRValExt_const]
      simp [empiricalLocalRInfExt_def, localRInfExt_def, localRExt_def, hx]
    rw [h]; exact measurable_const
  · rcases eq_or_ne m 0 with rfl | hm
    · have h : (fun θ : Fin n → Fin 0 → ℝ ↦ empiricalLocalRInfExt θ) = fun _ ↦ 1 :=
        funext fun θ ↦ by
          have hx : ∀ x, localRValExt (fun j ↦ empiricalChainCdf θ j x) = 1 := fun x ↦ by
            simp [localRValExt_def, localRVal_def, betweenVar_def, withinVar_def]
          simp [empiricalLocalRInfExt_def, localRInfExt_def, localRExt_def, hx]
      rw [h]; exact measurable_const
    · have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      simp_rw [empiricalLocalRInfExt_eq_sup'_sample]
      have hmeas_ij : ∀ ij : Fin n × Fin m,
          Measurable (fun θ : Fin n → Fin m → ℝ ↦ empiricalLocalRExt θ (θ ij.1 ij.2)) := fun ij ↦ by
        refine measurable_localRValExt.comp (measurable_pi_iff.mpr fun j ↦ ?_)
        simp_rw [empiricalChainCdf_def]
        refine measurable_const.mul
          (Finset.measurable_sum (f := fun i (θ : Fin n → Fin m → ℝ) ↦
            if θ i j ≤ θ ij.1 ij.2 then (1 : ℝ) else 0) Finset.univ fun i _ ↦ ?_)
        have hm1 : Measurable (fun θ : Fin n → Fin m → ℝ ↦ θ i j) :=
          (measurable_pi_apply j).comp (measurable_pi_apply i)
        have hm2 : Measurable (fun θ : Fin n → Fin m → ℝ ↦ θ ij.1 ij.2) :=
          (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
        exact Measurable.ite (measurableSet_le hm1 hm2) measurable_const measurable_const
      have hmeas_sup : ∀ (t : Finset (Fin n × Fin m)) (ht : t.Nonempty),
          Measurable (fun θ : Fin n → Fin m → ℝ ↦
            t.sup' ht (fun ij ↦ empiricalLocalRExt θ (θ ij.1 ij.2))) := fun t ht ↦ by
        induction ht using Finset.Nonempty.cons_induction with
        | singleton ij => simpa using hmeas_ij ij
        | cons ij t _ ht ih => simp_rw [Finset.sup'_cons ht]; exact (hmeas_ij ij).sup ih
      exact hmeas_sup Finset.univ Finset.univ_nonempty

/-- Strict monotone invariance of `empiricalLocalRInfExt` on a subset containing all sample
entries. -/
theorem empiricalLocalRInfExt_comp_strictMonoOn {φ : ℝ → ℝ} {S : Set ℝ}
    (hφ : StrictMonoOn φ S) {θ : Fin n → Fin m → ℝ} (hθ : ∀ i j, θ i j ∈ S) :
    empiricalLocalRInfExt (fun i j ↦ φ (θ i j)) = empiricalLocalRInfExt θ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalLocalRInfExt_def, localRInfExt_def, localRExt_def, empiricalChainCdf_def]
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [empiricalLocalRInfExt_def, localRInfExt_def, localRExt_def, localRValExt_def,
        localRVal_def, betweenVar_def, withinVar_def]
    · have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      rw [empiricalLocalRInfExt_eq_sup'_sample, empiricalLocalRInfExt_eq_sup'_sample]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun ij _ ↦ ?_
      have hcdf : (fun j ↦ empiricalChainCdf (fun i j ↦ φ (θ i j)) j (φ (θ ij.1 ij.2))) =
          fun j ↦ empiricalChainCdf θ j (θ ij.1 ij.2) := by
        ext j; rw [empiricalChainCdf_def, empiricalChainCdf_def]; congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        simp [hφ.le_iff_le (hθ i j) (hθ ij.1 ij.2)]
      simp only [empiricalLocalRExt_def, localRExt_def]; exact congrArg localRValExt hcdf

/-- Law-invariance of the extended sample supremum `empiricalLocalRInfExt` under quantile coupling
for any probability measure `F` with continuous cumulative distribution function. -/
theorem map_empiricalLocalRInfExt_comp_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF : Continuous (cdf F)) {U : Ω → Fin n → Fin m → ℝ}
    (hU : ∀ i j, ∀ᵐ ω ∂P, U ω i j ∈ Set.Ioo (0 : ℝ) 1) :
    P.map (fun ω ↦ empiricalLocalRInfExt (fun i j ↦ F.quantile (U ω i j))) =
      P.map (fun ω ↦ empiricalLocalRInfExt (U ω)) := by
  have hall : ∀ᵐ ω ∂P, ∀ i j, U ω i j ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hU i j
  refine Measure.map_congr ?_
  filter_upwards [hall] with ω hω
  exact empiricalLocalRInfExt_comp_strictMonoOn (Measure.strictMonoOn_quantile F hF) hω

/-- Distribution-freeness of the extended sample supremum `empiricalLocalRInfExt` under i.i.d.
product laws for any probability measure `F` with continuous cumulative distribution function. -/
theorem map_empiricalLocalRInfExt_pi_eq_uniform (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) :
    (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F).map empiricalLocalRInfExt =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map empiricalLocalRInfExt := by
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hU_eq : U = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    dsimp only [U]
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    have h1 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by simp
    rw [h1, one_smul]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hq_meas : Measurable F.quantile := Measure.measurable_quantile F
  have hq_map : U.map F.quantile = F := by rw [hU_eq]; exact Measure.map_quantile_volume_Ioo F
  have hpi_inner : (Measure.pi fun _ : Fin m ↦ U).map (fun v j ↦ F.quantile (v j)) =
      Measure.pi fun _ : Fin m ↦ F := by
    rw [Measure.pi_map_pi (fun _ ↦ hq_meas.aemeasurable)]; simp [hq_map]
  have hinner_meas : Measurable (fun v : Fin m → ℝ ↦ fun j ↦ F.quantile (v j)) :=
    measurable_pi_iff.mpr fun j ↦ hq_meas.comp (measurable_pi_apply j)
  have hpi_outer : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ U).map
      (fun θ i j ↦ F.quantile (θ i j)) =
        Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F := by
    rw [Measure.pi_map_pi (fun _ ↦ hinner_meas.aemeasurable)]; simp [hpi_inner]
  have houter_meas : Measurable (fun θ : Fin n → Fin m → ℝ ↦ fun i j ↦ F.quantile (θ i j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      hq_meas.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [← hpi_outer, Measure.map_map measurable_empiricalLocalRInfExt houter_meas]
  have hU_Ioo : ∀ᵐ u ∂U, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hU_eq]; exact ae_restrict_mem measurableSet_Ioo
  have hcoord : ∀ (i : Fin n) (j : Fin m),
      ∀ᵐ θ ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ U),
        θ i j ∈ Set.Ioo (0 : ℝ) 1 := fun i j ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ U) j).comp
      (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ U) i)
      ).quasiMeasurePreserving.ae hU_Ioo
  exact map_empiricalLocalRInfExt_comp_quantile hF hcoord

/-- Equality of i.i.d. laws of the extended sample supremum `empiricalLocalRInfExt` across any two
continuous probability distributions `F₁, F₂` on `ℝ`. -/
theorem map_empiricalLocalRInfExt_pi_eq (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁]
    [IsProbabilityMeasure F₂] (hF₁ : Continuous (cdf F₁)) (hF₂ : Continuous (cdf F₂)) :
    (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F₁).map empiricalLocalRInfExt =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F₂).map empiricalLocalRInfExt :=
  (map_empiricalLocalRInfExt_pi_eq_uniform F₁ hF₁).trans
    (map_empiricalLocalRInfExt_pi_eq_uniform F₂ hF₂).symm

end ExtendedSample

/-! ### 3. Unrestricted Extended Two-Chain Copula Monotonicity -/

section ExtendedTwoChain

/-- Extended-valued algebraic two-chain local $R$-value in $[0, \infty]$ (`ℝ≥0∞`), equal to `⊤` at
the degenerate opposite-corner pair $(0, 1)$ or $(1, 0)$ and `ENNReal.ofReal (twoChainRVal c₁ c₂)`
elsewhere on $[0, 1]^2$. -/
def twoChainRValExt (c₁ c₂ : ℝ) : ℝ≥0∞ :=
  localRValExt ![c₁, c₂]

/-- Explicit formula for `twoChainRValExt`. -/
theorem twoChainRValExt_def (c₁ c₂ : ℝ) :
    twoChainRValExt c₁ c₂ = localRValExt ![c₁, c₂] :=
  (rfl)

/-- Symmetry of `twoChainRValExt`. -/
theorem twoChainRValExt_comm (c₁ c₂ : ℝ) :
    twoChainRValExt c₁ c₂ = twoChainRValExt c₂ c₁ := by
  have hw : withinVar ![c₁, c₂] = withinVar ![c₂, c₁] := by
    simp [withinVar_def, Fin.sum_univ_two, add_comm]
  have hb : betweenVar ![c₁, c₂] = betweenVar ![c₂, c₁] := by
    simp [betweenVar_def, Fin.sum_univ_two, add_comm]
  have hr : localRVal ![c₁, c₂] = localRVal ![c₂, c₁] := by
    simpa [twoChainRVal_def] using twoChainRVal_comm c₁ c₂
  simp [twoChainRValExt_def, localRValExt_def, hw, hb, hr]

/-- Survival symmetry of `twoChainRValExt`. -/
@[simp]
theorem twoChainRValExt_one_sub (c₁ c₂ : ℝ) :
    twoChainRValExt (1 - c₁) (1 - c₂) = twoChainRValExt c₁ c₂ := by
  have hw : withinVar ![1 - c₁, 1 - c₂] = withinVar ![c₁, c₂] := by
    simp [withinVar_def, Fin.sum_univ_two]; ring
  have hb : betweenVar ![1 - c₁, 1 - c₂] = betweenVar ![c₁, c₂] := by
    simp [betweenVar_def, Fin.sum_univ_two]; ring
  have hr : localRVal ![1 - c₁, 1 - c₂] = localRVal ![c₁, c₂] := by
    simpa [twoChainRVal_def] using twoChainRVal_one_sub c₁ c₂
  simp [twoChainRValExt_def, localRValExt_def, hw, hb, hr]

private lemma no_blowup_pair_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hne : ¬(u = 0 ∧ v = 1)) (hw : withinVar ![u, v] = 0) :
    betweenVar ![u, v] = 0 := by
  have hp : ∀ j : Fin 2, (![u, v] j) ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hall := (withinVar_eq_zero_iff hp).mp hw
  have h0 := hall 0; have h1 := hall 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
  · exact (betweenVar_eq_zero_iff _).mpr fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl
  · exact (hne ⟨rfl, rfl⟩).elim
  · linarith
  · exact (betweenVar_eq_zero_iff _).mpr fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl

/-- Unrestricted right-argument monotonicity of `twoChainRValExt a ·` on all of $[a, 1] \subseteq
[0, 1]$, with no exclusion of the corner $(0, 1)$. -/
theorem twoChainRValExt_mono_right {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) :
    twoChainRValExt a b ≤ twoChainRValExt a c := by
  by_cases hac : a = 0 ∧ c = 1
  · rcases hac with ⟨rfl, rfl⟩
    have hw0 : withinVar ![0, 1] = 0 := by simp [withinVar_def, Fin.sum_univ_two]
    have hb0 : betweenVar ![0, 1] ≠ 0 := by simp [betweenVar_def, Fin.sum_univ_two]; norm_num
    rw [twoChainRValExt_def 0 1, (localRValExt_eq_top_iff _).mpr ⟨hw0, hb0⟩]
    exact le_top
  · have hab01 : ¬(a = 0 ∧ b = 1) := fun ⟨ha0, hb1⟩ ↦ hac ⟨ha0, le_antisymm hc (hb1 ▸ hbc)⟩
    rw [twoChainRValExt_def, localRValExt_eq_ofReal (no_blowup_pair_of_le ha hab (hbc.trans hc)
      hab01), twoChainRValExt_def, localRValExt_eq_ofReal (no_blowup_pair_of_le ha (hab.trans hbc)
      hc hac), ← twoChainRVal_def, ← twoChainRVal_def]
    exact ENNReal.ofReal_le_ofReal (twoChainRVal_mono_right ha hab hbc hc hac)

/-- Unrestricted pointwise two-chain monotonicity in $[0, \infty]$: for any
$0 \le c_{\mathrm{lo}} \le c_1, c_2 \le c_{\mathrm{hi}} \le 1$,
`twoChainRValExt c₁ c₂ ≤ twoChainRValExt c_lo c_hi`. -/
theorem twoChainRValExt_le_of_bounds {c₁ c₂ c_lo c_hi : ℝ}
    (hlo0 : 0 ≤ c_lo) (h1_lo : c_lo ≤ c₁) (h1_hi : c₁ ≤ c_hi)
    (h2_lo : c_lo ≤ c₂) (h2_hi : c₂ ≤ c_hi) (hhi1 : c_hi ≤ 1) :
    twoChainRValExt c₁ c₂ ≤ twoChainRValExt c_lo c_hi := by
  suffices hord : ∀ a b : ℝ, c_lo ≤ a → a ≤ b → b ≤ c_hi →
      twoChainRValExt a b ≤ twoChainRValExt c_lo c_hi by
    rcases le_total c₁ c₂ with hle | hle
    · exact hord c₁ c₂ h1_lo hle h2_hi
    · rw [twoChainRValExt_comm]; exact hord c₂ c₁ h2_lo hle h1_hi
  intro a b hloa hab hbhi
  have hstep1 : twoChainRValExt a b ≤ twoChainRValExt c_lo b := by
    rw [← twoChainRValExt_one_sub a b, twoChainRValExt_comm (1 - a) (1 - b),
      ← twoChainRValExt_one_sub c_lo b, twoChainRValExt_comm (1 - c_lo) (1 - b)]
    exact twoChainRValExt_mono_right (by linarith) (by linarith) (by linarith) (by linarith)
  exact hstep1.trans (twoChainRValExt_mono_right hlo0 (hloa.trans hab) hbhi hhi1)

end ExtendedTwoChain

/-! ### 4. Counterexamples to Distribution-Freeness of $\hat{R}_\infty$ Without Continuity -/

section DiscontinuousCounterexample

private def interiorSampleSet : Set (Fin 2 → Fin 2 → ℝ) :=
  Set.univ.pi fun i ↦ Set.univ.pi fun j ↦
    if i = 0 ∧ j = 0 then Set.Ioo (0 : ℝ) (1 / 4)
    else if i = 1 ∧ j = 0 then Set.Ioo (1 / 4 : ℝ) (1 / 2)
    else Set.Ioo (1 / 2 : ℝ) 1

private lemma uniform_pi_interiorSampleSet_pos :
    0 < (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦
      TauCeti.Probability.uniformMeasure (0 : ℝ) 1) interiorSampleSet := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  unfold interiorSampleSet
  rw [Measure.pi_pi]
  simp_rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [and_self, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    and_false, false_and, ↓reduceIte]
  have hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      0 < TauCeti.Probability.uniformMeasure (0 : ℝ) 1 (Set.Ioo a b) := by
    intro a b ha hab hb
    have hsubIoc : Set.Ioo a b ⊆ Set.Ioc 0 1 :=
      fun z hz ↦ ⟨lt_of_le_of_lt ha hz.1, hz.2.le.trans hb⟩
    rw [TauCeti.Probability.uniformMeasure_eq_smul, smul_apply,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsubIoc,
      Real.volume_Ioo]
    simp [sub_pos.mpr hab]
  exact ENNReal.mul_pos
    (ENNReal.mul_pos (hIoo 0 (1 / 4) le_rfl (by norm_num) (by norm_num)).ne'
      (hIoo (1 / 2) 1 (by norm_num) (by norm_num) le_rfl).ne').ne'
    (ENNReal.mul_pos (hIoo (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)).ne'
      (hIoo (1 / 2) 1 (by norm_num) (by norm_num) le_rfl).ne').ne'

private lemma one_lt_empiricalLocalR_on_interiorSampleSet {θ : Fin 2 → Fin 2 → ℝ}
    (hθ : θ ∈ interiorSampleSet) :
    0 < empiricalWithinVar θ (θ 0 0) ∧ 1 < empiricalLocalR θ (θ 0 0) := by
  have h00 : θ 0 0 ∈ Set.Ioo (0 : ℝ) (1 / 4) := by simpa [interiorSampleSet] using hθ 0 ⟨⟩ 0 ⟨⟩
  have h10 : θ 1 0 ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
    simpa [interiorSampleSet] using hθ 1 ⟨⟩ 0 ⟨⟩
  have h01 : θ 0 1 ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa [interiorSampleSet] using hθ 0 ⟨⟩ 1 ⟨⟩
  have h11 : θ 1 1 ∈ Set.Ioo (1 / 2 : ℝ) 1 := by simpa [interiorSampleSet] using hθ 1 ⟨⟩ 1 ⟨⟩
  have hc0 : empiricalChainCdf θ 0 (θ 0 0) = 1 / 2 := by
    rw [empiricalChainCdf_def, Fin.sum_univ_two]
    have hnot : ¬θ 1 0 ≤ θ 0 0 := not_le.mpr (h00.2.trans h10.1)
    simp [hnot]
  have hc1 : empiricalChainCdf θ 1 (θ 0 0) = 0 := by
    rw [empiricalChainCdf_def, Fin.sum_univ_two]
    have hn0 : ¬θ 0 1 ≤ θ 0 0 := not_le.mpr (h00.2.trans (by linarith [h01.1]))
    have hn1 : ¬θ 1 1 ≤ θ 0 0 := not_le.mpr (h00.2.trans (by linarith [h11.1]))
    simp [hn0, hn1]
  have hw : empiricalWithinVar θ (θ 0 0) = 1 / 8 := by
    rw [empiricalWithinVar_def, withinVar_def, Fin.sum_univ_two, hc0, hc1]; norm_num
  have hsq : empiricalLocalR θ (θ 0 0) ^ 2 = 3 / 2 := by
    rw [empiricalLocalR_sq, hw, empiricalBetweenVar_def, betweenVar_def, Fin.sum_univ_two,
      Fin.sum_univ_two, hc0, hc1]; norm_num
  exact ⟨by linarith, by nlinarith [empiricalLocalR_ge_one θ (θ 0 0)]⟩

/-- Counterexample showing that continuity of the common distribution $F$ is necessary for
distribution-freeness of the real-valued sample supremum $\hat{R}_\infty$: for $m = 2$ mutually
independent i.i.d. chains of length $n = 2$, the law of `empiricalLocalRInf` under $F_1 = \delta_0$
is concentrated at $1$, whereas under $F_2 = \mathcal{U}(0, 1)$ it assigns strictly positive
probability to $(1, \infty)$ on events with strictly positive within-chain variance. -/
theorem counterexample_empiricalLocalRInf_not_distributionFree :
    (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)).map
      empiricalLocalRInf ≠
    (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦
      TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map empiricalLocalRInf := by
  set P₁ := Measure.pi (fun _ : Fin 2 ↦ Measure.pi (fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)))
  set P₂ := Measure.pi (fun _ : Fin 2 ↦ Measure.pi (fun _ : Fin 2 ↦
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1))
  intro heq
  let θ₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hP1_sing : P₁ {θ₀} = 1 := by
    dsimp [P₁, θ₀]; rw [Measure.pi_singleton]; simp [Measure.pi_singleton]
  have hval0 : empiricalLocalRInf θ₀ = 1 := by
    rw [empiricalLocalRInf_eq_sup'_sample]
    refine le_antisymm (Finset.sup'_le _ _ fun ij _ ↦ ?_) ?_
    · have hconst : (fun j : Fin 2 ↦ empiricalChainCdf θ₀ j (θ₀ ij.1 ij.2)) = fun _ ↦ 1 :=
        funext fun j ↦ by simp [θ₀, empiricalChainCdf_def]
      simp [empiricalLocalR_def, localR_def, hconst, localRVal_const]
    · exact (empiricalLocalR_ge_one θ₀ 0).trans
        (Finset.le_sup' (fun ij : Fin 2 × Fin 2 ↦ empiricalLocalR θ₀ (θ₀ ij.1 ij.2))
          (mem_univ ((0 : Fin 2), (0 : Fin 2))))
  have h1 : (P₁.map empiricalLocalRInf) (Set.Ioi (1 : ℝ)) = 0 := by
    have hP1_compl : P₁ ({θ₀}ᶜ) = 0 := by
      have htot : P₁ Set.univ = 1 := measure_univ
      have hunion : P₁ ({θ₀} ∪ {θ₀}ᶜ) = P₁ {θ₀} + P₁ ({θ₀}ᶜ) :=
        measure_union disjoint_compl_right (MeasurableSet.singleton θ₀).compl
      rw [Set.union_compl_self, htot, hP1_sing] at hunion
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hunion.symm)
    rw [Measure.map_apply measurable_empiricalLocalRInf measurableSet_Ioi]
    have hsub : empiricalLocalRInf ⁻¹' Set.Ioi (1 : ℝ) ⊆ ({θ₀} : Set (Fin 2 → Fin 2 → ℝ))ᶜ := by
      intro θ hθ hθ₀
      rw [Set.mem_singleton_iff.mp hθ₀] at hθ
      simp [hval0] at hθ
    exact nonpos_iff_eq_zero.mp (hP1_compl ▸ measure_mono hsub)
  have h2 : 0 < (P₂.map empiricalLocalRInf) (Set.Ioi (1 : ℝ)) := by
    rw [Measure.map_apply measurable_empiricalLocalRInf measurableSet_Ioi]
    refine lt_of_lt_of_le uniform_pi_interiorSampleSet_pos (measure_mono fun θ hθ ↦ ?_)
    change 1 < empiricalLocalRInf θ
    refine lt_of_lt_of_le (one_lt_empiricalLocalR_on_interiorSampleSet hθ).2 ?_
    rw [empiricalLocalRInf_eq_sup'_sample]
    exact Finset.le_sup' (fun ij : Fin 2 × Fin 2 ↦ empiricalLocalR θ (θ ij.1 ij.2))
      (mem_univ ((0 : Fin 2), (0 : Fin 2)))
  rw [heq] at h1
  exact h2.ne' h1

/-- Counterexample showing that continuity of the common distribution $F$ is likewise necessary for
distribution-freeness of the $[0, \infty]$-valued sample supremum `empiricalLocalRInfExt` for
$m = 2$, $n = 2$ mutually independent i.i.d. chains ($F_1 = \delta_0$ vs.
$F_2 = \mathcal{U}(0, 1)$). -/
theorem counterexample_empiricalLocalRInfExt_not_distributionFree :
    (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)).map
      empiricalLocalRInfExt ≠
    (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦
      TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map empiricalLocalRInfExt := by
  set P₁ := Measure.pi (fun _ : Fin 2 ↦ Measure.pi (fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)))
  set P₂ := Measure.pi (fun _ : Fin 2 ↦ Measure.pi (fun _ : Fin 2 ↦
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1))
  intro heq
  let θ₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hP1_sing : P₁ {θ₀} = 1 := by
    dsimp [P₁, θ₀]; rw [Measure.pi_singleton]; simp [Measure.pi_singleton]
  have hval0 : empiricalLocalRInfExt θ₀ = 1 := by
    rw [empiricalLocalRInfExt_eq_sup'_sample]
    refine le_antisymm (Finset.sup'_le _ _ fun ij _ ↦ ?_) ?_
    · have hconst : (fun j : Fin 2 ↦ empiricalChainCdf θ₀ j (θ₀ ij.1 ij.2)) = fun _ ↦ 1 :=
        funext fun j ↦ by simp [θ₀, empiricalChainCdf_def]
      simp [empiricalLocalRExt_def, localRExt_def, hconst, localRValExt_const]
    · exact (empiricalLocalRExt_ge_one θ₀ 0).trans
        (Finset.le_sup' (fun ij : Fin 2 × Fin 2 ↦ empiricalLocalRExt θ₀ (θ₀ ij.1 ij.2))
          (mem_univ ((0 : Fin 2), (0 : Fin 2))))
  have h1 : (P₁.map empiricalLocalRInfExt) (Set.Ioi (1 : ℝ≥0∞)) = 0 := by
    have hP1_compl : P₁ ({θ₀}ᶜ) = 0 := by
      have htot : P₁ Set.univ = 1 := measure_univ
      have hunion : P₁ ({θ₀} ∪ {θ₀}ᶜ) = P₁ {θ₀} + P₁ ({θ₀}ᶜ) :=
        measure_union disjoint_compl_right (MeasurableSet.singleton θ₀).compl
      rw [Set.union_compl_self, htot, hP1_sing] at hunion
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hunion.symm)
    rw [Measure.map_apply measurable_empiricalLocalRInfExt measurableSet_Ioi]
    have hsub : empiricalLocalRInfExt ⁻¹' Set.Ioi (1 : ℝ≥0∞) ⊆
        ({θ₀} : Set (Fin 2 → Fin 2 → ℝ))ᶜ := by
      intro θ hθ hθ₀
      rw [Set.mem_singleton_iff.mp hθ₀] at hθ
      simp [hval0] at hθ
    exact nonpos_iff_eq_zero.mp (hP1_compl ▸ measure_mono hsub)
  have h2 : 0 < (P₂.map empiricalLocalRInfExt) (Set.Ioi (1 : ℝ≥0∞)) := by
    rw [Measure.map_apply measurable_empiricalLocalRInfExt measurableSet_Ioi]
    refine lt_of_lt_of_le uniform_pi_interiorSampleSet_pos (measure_mono fun θ hθ ↦ ?_)
    change (1 : ℝ≥0∞) < empiricalLocalRInfExt θ
    rcases one_lt_empiricalLocalR_on_interiorSampleSet hθ with ⟨hw_pos, hgt1⟩
    have hex_gt1 : (1 : ℝ≥0∞) < empiricalLocalRExt θ (θ 0 0) := by
      have hno : ¬(withinVar (fun j ↦ empiricalChainCdf θ j (θ 0 0)) = 0 ∧
          betweenVar (fun j ↦ empiricalChainCdf θ j (θ 0 0)) ≠ 0) := by
        rw [← empiricalWithinVar_def]
        exact fun ⟨hw0, _⟩ ↦ hw_pos.ne' hw0
      rw [empiricalLocalRExt_def, localRExt_def, localRValExt_def, ite_eq_right hno,
        ← localR_def, ← empiricalLocalR_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hgt1)).mpr hgt1 |>
        fun h ↦ by simpa using h
    refine lt_of_lt_of_le hex_gt1 ?_
    rw [empiricalLocalRInfExt_eq_sup'_sample]
    exact Finset.le_sup' (fun ij : Fin 2 × Fin 2 ↦ empiricalLocalRExt θ (θ ij.1 ij.2))
      (mem_univ ((0 : Fin 2), (0 : Fin 2)))
  rw [heq] at h1
  exact h2.ne' h1

end DiscontinuousCounterexample

end Papers.arxiv_2205_06694
