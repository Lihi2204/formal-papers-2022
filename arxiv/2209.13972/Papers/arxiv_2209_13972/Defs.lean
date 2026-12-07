module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bisewski and Grigori Jasnovidov,
   "On the speed of convergence of Piterbarg constants", arXiv:2209.13972v2,
   https://arxiv.org/abs/2209.13972. Original paper copyright (c) 2022 Krzysztof Bisewski and
   Grigori Jasnovidov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode for the
   disclaimer of warranties in Section 5). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See Papers/arxiv_2209_13972/README.md for full attribution details. -/

public import PaperLib.Probability.Gaussian.Extreme.FbmIncrements

import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import PaperLib.Probability.BrownianMotion.ReflectionHitting.TimeInversion
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Core Definitions and Exact Brownian Piterbarg Constants (`arXiv:2209.13972v2`)

This module formalizes the core lattice and stochastic-process definitions of Krzysztof Bisewski
and Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*
(`arXiv:2209.13972v2`, Sections 1–3), together with complete proofs under standard Lean axioms of
the exact Brownian (`α = 1`) supremum tail laws, classical Piterbarg constants on `[0, ∞)` and `ℝ`,
and the discrete-grid reduction at `α = 1`:

1. **Grids and discretized intervals**: `piterbargGrid` (`G(δ) = δℤ` for `δ ≠ 0`, `G(0) = ℝ`) and
   `discretizedIcc` (`[a, b]_η = [a, b] ∩ G(η)`), with origin membership, negation symmetry,
   countability, and mesh-`δ` approximation on `[0, T]`.
2. **Drifted process and Piterbarg constants**: `piterbargDriftProcess`
   (`Z_α(t) = √2 B_α(t) - (1 + d) |t|^α`), `piterbargSup`, `piterbargConst`,
   `discretePiterbargConst`, and `truncatedPiterbargConst`, with monotonicity, union-maximum
   decomposition, and almost-everywhere Borel measurability on intervals and countable grids.
3. **Exact Brownian (`α = 1`) supremum law and Piterbarg constants**: exponential tail
   `P.real {sup_{t ≥ 0} Z_1(t) > x} = exp (-(1 + d) x)`, Pareto tail
   `P.real {piterbargSup B 1 d [0, ∞) > y} = y^{-(1 + d)}`, the layer-cake expectation identity
   for `exp (max U V)` of nonnegative i.i.d. random variables, the closed-form values
   `piterbargConst B P 1 d (Set.Ici 0) = 1 + 1 / d` and
   `piterbargConst B P 1 d Set.univ = 1 + 2 / d - 1 / (2 * d + 1)`, and the discrete-grid bridge
   for `discretePiterbargConst B P 1 δ d` on `Set.Ici 0` and `Set.univ`.

## Main declarations

* `Papers.arxiv_2209_13972.piterbargGrid`, `Papers.arxiv_2209_13972.discretizedIcc`,
  `Papers.arxiv_2209_13972.exists_mem_discretizedIcc_abs_sub_le`.
* `Papers.arxiv_2209_13972.piterbargDriftProcess`, `Papers.arxiv_2209_13972.piterbargSup`,
  `Papers.arxiv_2209_13972.piterbargConst`, `Papers.arxiv_2209_13972.discretePiterbargConst`,
  `Papers.arxiv_2209_13972.truncatedPiterbargConst`,
  `Papers.arxiv_2209_13972.discretePiterbargConst_zero`,
  `Papers.arxiv_2209_13972.piterbargSup_eq_exp_sSup`,
  `Papers.arxiv_2209_13972.piterbargSup_mono`,
  `Papers.arxiv_2209_13972.one_le_piterbargSup`, `Papers.arxiv_2209_13972.piterbargSup_union`,
  `Papers.arxiv_2209_13972.aemeasurable_piterbargSup_of_countable`,
  `Papers.arxiv_2209_13972.aemeasurable_piterbargSup_piterbargGrid_inter`,
  `Papers.arxiv_2209_13972.aemeasurable_piterbargSup_inter_discretizedIcc`,
  `Papers.arxiv_2209_13972.aemeasurable_piterbargSup_Ici`,
  `Papers.arxiv_2209_13972.aemeasurable_piterbargSup_Iic`,
  `Papers.arxiv_2209_13972.aemeasurable_piterbargSup_univ`,
  `Papers.arxiv_2209_13972.aemeasurable_piterbargSup_Icc`.
* `Papers.arxiv_2209_13972.integral_exp_eq_one_add_setIntegral_Ioi`,
  `Papers.arxiv_2209_13972.integrable_exp_max_of_identDistrib`,
  `Papers.arxiv_2209_13972.integral_exp_max_indep_identDistrib`.
* `Papers.arxiv_2209_13972.isBrownianReal_scaled_pos`,
  `Papers.arxiv_2209_13972.ae_bddAbove_piterbargDriftProcess_one_Ici`,
  `Papers.arxiv_2209_13972.measureReal_sSup_piterbargDriftProcess_one_Ici_gt`,
  `Papers.arxiv_2209_13972.measureReal_piterbargSup_one_Ici_gt`,
  `Papers.arxiv_2209_13972.piterbargConst_one_Ici`,
  `Papers.arxiv_2209_13972.piterbargConst_one_univ`.
* `Papers.arxiv_2209_13972.indepFun_sSup_nat_grid_pos_neg`,
  `Papers.arxiv_2209_13972.identDistrib_sSup_nat_grid_pos_neg`,
  `Papers.arxiv_2209_13972.integrable_exp_sSup_nat_grid_one`,
  `Papers.arxiv_2209_13972.discretePiterbargConst_one_Ici_eq`,
  `Papers.arxiv_2209_13972.discretePiterbargConst_one_univ_eq`,
  `Papers.arxiv_2209_13972.discretePiterbargConst_one_univ_eq_two_mul_sub`.

## Source correspondence

* `speed_of_convergence_piterbarg_01_11_2022.tex`:
  * Section 1 (lines 138–178): `piterbargConst`, `discretePiterbargConst`, `piterbargGrid`,
    `discretePiterbargConst_zero`, `piterbargConst_one_univ`, `piterbargConst_one_Ici`.
  * Section 2 (lines 217–226): `truncatedPiterbargConst`, `discretizedIcc`, `discretizedIcc_zero`.
  * Section 3, Eq. (1) (lines 286–289): `piterbargDriftProcess`, `piterbargSup`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2209_13972

/-! ### 1. Grids and Discretized Intervals -/

section Grids

/-- **Piterbarg grid** `G(δ) ⊆ ℝ`: equals `Set.univ` at `δ = 0` and `{δ * k | k : ℤ}` for
`δ ≠ 0`. -/
@[expose] noncomputable def piterbargGrid (δ : ℝ) : Set ℝ :=
  if δ = 0 then Set.univ else Set.range (fun k : ℤ ↦ δ * (k : ℝ))

/-- Definitional unfolding of `piterbargGrid`. -/
theorem piterbargGrid_def (δ : ℝ) :
    piterbargGrid δ = if δ = 0 then Set.univ else Set.range (fun k : ℤ ↦ δ * (k : ℝ)) := rfl

@[simp, grind =]
theorem piterbargGrid_zero : piterbargGrid 0 = Set.univ := by simp [piterbargGrid_def]

/-- For `δ ≠ 0`, `piterbargGrid δ` is `Set.range (fun k : ℤ ↦ δ * k)`. -/
theorem piterbargGrid_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    piterbargGrid δ = Set.range (fun k : ℤ ↦ δ * (k : ℝ)) := by
  rw [piterbargGrid_def, ite_eq_right hδ]

@[simp]
theorem zero_mem_piterbargGrid (δ : ℝ) : (0 : ℝ) ∈ piterbargGrid δ := by
  by_cases hδ : δ = 0
  · simp [hδ]
  · rw [piterbargGrid_of_ne_zero hδ]; exact ⟨0, by simp⟩

/-- Negation symmetry `-x ∈ piterbargGrid δ ↔ x ∈ piterbargGrid δ`. -/
@[simp]
theorem neg_mem_piterbargGrid_iff {δ x : ℝ} :
    -x ∈ piterbargGrid δ ↔ x ∈ piterbargGrid δ := by
  by_cases hδ : δ = 0
  · simp [hδ]
  · rw [piterbargGrid_of_ne_zero hδ]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩⟩

/-- For `δ ≠ 0`, `piterbargGrid δ` is countable. -/
theorem countable_piterbargGrid {δ : ℝ} (hδ : δ ≠ 0) : (piterbargGrid δ).Countable := by
  rw [piterbargGrid_of_ne_zero hδ]; exact countable_range _

/-- **Discretized closed interval** `[a, b]_η = [a, b] ∩ G(η)`. -/
@[expose] noncomputable def discretizedIcc (a b η : ℝ) : Set ℝ :=
  Set.Icc a b ∩ piterbargGrid η

/-- Definitional unfolding of `discretizedIcc`. -/
theorem discretizedIcc_def (a b η : ℝ) :
    discretizedIcc a b η = Set.Icc a b ∩ piterbargGrid η := rfl

@[simp, grind =]
theorem discretizedIcc_zero (a b : ℝ) : discretizedIcc a b 0 = Set.Icc a b := by
  simp [discretizedIcc_def]

/-- For `η ≠ 0`, `discretizedIcc a b η` is `Set.Icc a b ∩ Set.range (fun k : ℤ ↦ η * k)`. -/
theorem discretizedIcc_of_ne_zero (a b : ℝ) {η : ℝ} (hη : η ≠ 0) :
    discretizedIcc a b η = Set.Icc a b ∩ Set.range (fun k : ℤ ↦ η * (k : ℝ)) := by
  rw [discretizedIcc_def, piterbargGrid_of_ne_zero hη]

/-- The origin belongs to `discretizedIcc a b η` whenever `a ≤ 0` and `0 ≤ b`. -/
theorem zero_mem_discretizedIcc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (η : ℝ) :
    (0 : ℝ) ∈ discretizedIcc a b η :=
  ⟨⟨ha, hb⟩, zero_mem_piterbargGrid η⟩

/-- Reflection symmetry of `[-T, T]_η`. -/
@[simp]
theorem neg_mem_discretizedIcc_iff {T η x : ℝ} :
    -x ∈ discretizedIcc (-T) T η ↔ x ∈ discretizedIcc (-T) T η := by
  simp only [discretizedIcc_def, mem_inter_iff, mem_Icc, neg_mem_piterbargGrid_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, hg⟩ ↦ ⟨⟨by linarith, by linarith⟩, hg⟩,
    fun ⟨⟨h1, h2⟩, hg⟩ ↦ ⟨⟨by linarith, by linarith⟩, hg⟩⟩

/-- For `η ≠ 0`, `discretizedIcc a b η` is countable. -/
theorem countable_discretizedIcc (a b : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (discretizedIcc a b η).Countable :=
  (countable_piterbargGrid hη).mono inter_subset_right

/-- **Mesh-`δ` grid approximation on `[0, T]`**: for `0 < δ` and `t ∈ Set.Icc 0 T`, the floor grid
point `s = δ * ⌊t / δ⌋` lies in `discretizedIcc 0 T δ` and satisfies `|t - s| ≤ δ`. -/
theorem exists_mem_discretizedIcc_abs_sub_le {δ T t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc 0 T) :
    ∃ s ∈ discretizedIcc 0 T δ, |t - s| ≤ δ := by
  let k : ℤ := ⌊t / δ⌋
  let s : ℝ := δ * (k : ℝ)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ht.1 hδ.le)
  have hs_le : s ≤ t := (mul_le_mul_of_nonneg_left (Int.floor_le (t / δ)) hδ.le).trans_eq
    (mul_div_cancel₀ t hδ.ne')
  have ht_lt : t < s + δ := by
    calc t = δ * (t / δ) := (mul_div_cancel₀ t hδ.ne').symm
      _ < δ * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t / δ)) hδ
      _ = s + δ := by dsimp [s]; ring
  refine ⟨s, ⟨⟨mul_nonneg hδ.le hk_nn, hs_le.trans ht.2⟩, ?_⟩, ?_⟩
  · rw [piterbargGrid_of_ne_zero hδ.ne']; exact ⟨k, rfl⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hs_le)]; linarith

end Grids

/-! ### 2. Drifted Process, Pathwise Exponential Supremum, and Piterbarg Constants -/

section PiterbargDefinitions

/-- **Drifted fractional Brownian process** `Z_α(t)(ω) = √2 * B t ω - (1 + d) * |t| ^ α`. -/
@[expose] noncomputable def piterbargDriftProcess {Ω : Type*} (B : ℝ → Ω → ℝ) (α d t : ℝ) (ω : Ω) :
    ℝ :=
  √2 * B t ω - (1 + d) * |t| ^ α

/-- Definitional unfolding of `piterbargDriftProcess`. -/
theorem piterbargDriftProcess_def {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) :
    piterbargDriftProcess B α d = fun t ω ↦ √2 * B t ω - (1 + d) * |t| ^ α := rfl

@[grind =]
theorem piterbargDriftProcess_apply {Ω : Type*} (B : ℝ → Ω → ℝ) (α d t : ℝ) (ω : Ω) :
    piterbargDriftProcess B α d t ω = √2 * B t ω - (1 + d) * |t| ^ α := rfl

/-- At `t = 0` with `α ≠ 0`, `piterbargDriftProcess B α d 0 ω = √2 * B 0 ω`. -/
theorem piterbargDriftProcess_zero {Ω : Type*} (B : ℝ → Ω → ℝ) {α : ℝ} (hα : α ≠ 0) (d : ℝ)
    (ω : Ω) :
    piterbargDriftProcess B α d 0 ω = √2 * B 0 ω := by
  rw [piterbargDriftProcess_apply, abs_zero, Real.zero_rpow hα, mul_zero, sub_zero]

/-- Time-reflection identity `Z_α(-t) = Z_α^{B(-·)}(t)`. -/
theorem piterbargDriftProcess_neg {Ω : Type*} (B : ℝ → Ω → ℝ) (α d t : ℝ) (ω : Ω) :
    piterbargDriftProcess B α d (-t) ω = piterbargDriftProcess (fun u ↦ B (-u)) α d t ω := by
  rw [piterbargDriftProcess_apply, piterbargDriftProcess_apply, abs_neg]

/-- **Pathwise exponential supremum** `sup_{t ∈ S} exp(Z_α(t)(ω))` over `S : Set ℝ`. -/
@[expose] noncomputable def piterbargSup {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) (S : Set ℝ) (ω : Ω) :
    ℝ :=
  sSup ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' S)

/-- Definitional unfolding of `piterbargSup`. -/
theorem piterbargSup_def {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) (S : Set ℝ) (ω : Ω) :
    piterbargSup B α d S ω =
      sSup ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' S) := rfl

/-- **Classical continuous Piterbarg constant**
`P_α(d, K) = ∫ ω, sup_{t ∈ ℝ ∩ K} exp(Z_α(t)(ω)) ∂P`. -/
@[expose] noncomputable def piterbargConst {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ)
    (P : Measure Ω) (α d : ℝ) (K : Set ℝ) : ℝ :=
  ∫ ω, piterbargSup B α d (Set.univ ∩ K) ω ∂P

/-- Definitional unfolding of `piterbargConst`. -/
theorem piterbargConst_def {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ)
    (P : Measure Ω) (α d : ℝ) (K : Set ℝ) :
    piterbargConst B P α d K = ∫ ω, piterbargSup B α d (Set.univ ∩ K) ω ∂P := rfl

/-- **Discrete Piterbarg constant** `P_α^δ(d, K) = ∫ ω, sup_{t ∈ G(δ) ∩ K} exp(Z_α(t)(ω)) ∂P`. -/
@[expose] noncomputable def discretePiterbargConst {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ)
    (P : Measure Ω) (α δ d : ℝ) (K : Set ℝ) : ℝ :=
  ∫ ω, piterbargSup B α d (piterbargGrid δ ∩ K) ω ∂P

/-- Definitional unfolding of `discretePiterbargConst`. -/
theorem discretePiterbargConst_def {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ)
    (P : Measure Ω) (α δ d : ℝ) (K : Set ℝ) :
    discretePiterbargConst B P α δ d K =
      ∫ ω, piterbargSup B α d (piterbargGrid δ ∩ K) ω ∂P := rfl

/-- **Truncated Piterbarg constant**
`P_α^δ(d, K; T) = ∫ ω, sup_{t ∈ K ∩ [-T, T]_δ} exp(Z_α(t)(ω)) ∂P`. -/
@[expose] noncomputable def truncatedPiterbargConst {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ)
    (P : Measure Ω) (α δ d : ℝ) (K : Set ℝ) (T : ℝ) : ℝ :=
  ∫ ω, piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω ∂P

/-- Definitional unfolding of `truncatedPiterbargConst`. -/
theorem truncatedPiterbargConst_def {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ)
    (P : Measure Ω) (α δ d : ℝ) (K : Set ℝ) (T : ℝ) :
    truncatedPiterbargConst B P α δ d K T =
      ∫ ω, piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω ∂P := rfl

@[simp]
theorem discretePiterbargConst_zero {Ω : Type*} [MeasurableSpace Ω] (B : ℝ → Ω → ℝ)
    (P : Measure Ω) (α d : ℝ) (K : Set ℝ) :
    discretePiterbargConst B P α 0 d K = piterbargConst B P α d K := by
  simp [discretePiterbargConst_def, piterbargConst_def]

end PiterbargDefinitions

/-! ### 3. Order Properties and Measurability of `piterbargSup` -/

section PiterbargSupAPI

private lemma bddAbove_exp_image_iff {ι : Type*} {f : ι → ℝ} {S : Set ι} :
    BddAbove ((fun t ↦ Real.exp (f t)) '' S) ↔ BddAbove (f '' S) := by
  constructor
  · rintro ⟨M, hM⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · simp
    · have hM_pos : 0 < M := (Real.exp_pos (f t₀)).trans_le (hM ⟨t₀, ht₀, rfl⟩)
      exact ⟨Real.log M, by
        rintro _ ⟨t, ht, rfl⟩; exact (Real.le_log_iff_exp_le hM_pos).mpr (hM ⟨t, ht, rfl⟩)⟩
  · rintro ⟨M, hM⟩
    exact ⟨Real.exp M, by rintro _ ⟨t, ht, rfl⟩; exact Real.exp_le_exp.mpr (hM ⟨t, ht, rfl⟩)⟩

private lemma sSup_exp_image_eq {ι : Type*} {f : ι → ℝ} {S : Set ι}
    (hS : S.Nonempty) (hbdd : BddAbove (f '' S)) :
    sSup ((fun t ↦ Real.exp (f t)) '' S) = Real.exp (sSup (f '' S)) := by
  have hbdd_exp : BddAbove ((fun t ↦ Real.exp (f t)) '' S) := bddAbove_exp_image_iff.mpr hbdd
  refine le_antisymm (csSup_le (hS.image _) ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩; exact Real.exp_le_exp.mpr (le_csSup hbdd ⟨t, ht, rfl⟩)
  · have ⟨t₀, ht₀⟩ := hS
    have hpos : 0 < sSup ((fun t ↦ Real.exp (f t)) '' S) :=
      (Real.exp_pos (f t₀)).trans_le (le_csSup hbdd_exp ⟨t₀, ht₀, rfl⟩)
    rw [← Real.le_log_iff_exp_le hpos]
    refine csSup_le (hS.image f) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (Real.le_log_iff_exp_le hpos).mpr (le_csSup hbdd_exp ⟨t, ht, rfl⟩)

/-- Equivalence between `BddAbove` for `exp (Z_α(t))` and `BddAbove` for `Z_α(t)` over `S`. -/
theorem bddAbove_image_exp_piterbargDriftProcess_iff {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ)
    (S : Set ℝ) (ω : Ω) :
    BddAbove ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' S) ↔
      BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' S) :=
  bddAbove_exp_image_iff

/-- Commutation `piterbargSup B α d S ω = exp (sSup (Z_α(·)(ω) '' S))` for nonempty `S` when
`Z_α(·)(ω)` is bounded above on `S`. -/
theorem piterbargSup_eq_exp_sSup {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) {S : Set ℝ} {ω : Ω}
    (hS : S.Nonempty) (hbdd : BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' S)) :
    piterbargSup B α d S ω =
      Real.exp (sSup ((fun t : ℝ ↦ piterbargDriftProcess B α d t ω) '' S)) :=
  sSup_exp_image_eq hS hbdd

/-- `piterbargSup B α d S ω` is unconditionally nonnegative. -/
theorem piterbargSup_nonneg {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) (S : Set ℝ) (ω : Ω) :
    0 ≤ piterbargSup B α d S ω := by
  rw [piterbargSup_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨t, _, rfl⟩; exact (Real.exp_pos _).le

/-- Monotonicity of `piterbargSup` in `S₁ ⊆ S₂` when `S₁` is nonempty and bounded above on `S₂`. -/
theorem piterbargSup_mono {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) {S₁ S₂ : Set ℝ} {ω : Ω}
    (hsub : S₁ ⊆ S₂) (hne : S₁.Nonempty)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' S₂)) :
    piterbargSup B α d S₁ ω ≤ piterbargSup B α d S₂ ω :=
  csSup_le_csSup hbdd (hne.image _) (image_mono hsub)

/-- Lower bound `1 ≤ piterbargSup B α d S ω` when `0 ∈ S`, `α ≠ 0`, `B 0 ω = 0`, and bounded
above on `S`. -/
theorem one_le_piterbargSup {Ω : Type*} (B : ℝ → Ω → ℝ) {α : ℝ} (hα : α ≠ 0) (d : ℝ) {S : Set ℝ}
    {ω : Ω} (h0 : (0 : ℝ) ∈ S) (hB0 : B 0 ω = 0)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' S)) :
    1 ≤ piterbargSup B α d S ω := by
  have heval : Real.exp (piterbargDriftProcess B α d 0 ω) = 1 := by
    rw [piterbargDriftProcess_zero B hα d ω, hB0, mul_zero, Real.exp_zero]
  exact heval ▸ le_csSup hbdd ⟨0, h0, rfl⟩

/-- Finite-union maximum identity for `piterbargSup` over nonempty `S₁, S₂`. -/
theorem piterbargSup_union {Ω : Type*} (B : ℝ → Ω → ℝ) (α d : ℝ) {S₁ S₂ : Set ℝ} {ω : Ω}
    (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' (S₁ ∪ S₂))) :
    piterbargSup B α d (S₁ ∪ S₂) ω =
      max (piterbargSup B α d S₁ ω) (piterbargSup B α d S₂ ω) := by
  rw [piterbargSup_def, image_union]
  exact csSup_union (hbdd.mono (image_mono subset_union_left)) (hne₁.image _)
    (hbdd.mono (image_mono subset_union_right)) (hne₂.image _)

private lemma sSup_eq_sSup_of_subset_of_image_subset_closure {g : ℝ → ℝ} {D S : Set ℝ}
    (hDS : D ⊆ S) (hclos : ∀ x ∈ S, g x ∈ closure (g '' D)) :
    sSup (g '' S) = sSup (g '' D) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [subset_empty_iff.mp hDS]
  · have ⟨x₀, hx₀⟩ := hS_ne
    have hD_ne : (g '' D).Nonempty := closure_nonempty_iff.mp ⟨g x₀, hclos x₀ hx₀⟩
    have hbdd_iff : BddAbove (g '' S) ↔ BddAbove (g '' D) := by
      refine ⟨fun h ↦ h.mono (image_mono hDS), fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (isClosed_Iic.closure_subset_iff.mpr fun y hy ↦ hM hy) (hclos x hx)
    by_cases hbdd : BddAbove (g '' S)
    · have hbddD : BddAbove (g '' D) := hbdd_iff.mp hbdd
      refine le_antisymm ?_ (csSup_le_csSup hbdd hD_ne (image_mono hDS))
      refine csSup_le (Set.Nonempty.image g hS_ne) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (isClosed_Iic.closure_subset_iff.mpr fun y hy ↦ le_csSup hbddD hy) (hclos x hx)
    · rw [Real.sSup_of_not_bddAbove hbdd,
        Real.sSup_of_not_bddAbove (fun h ↦ hbdd (hbdd_iff.mpr h))]

private lemma dense_rat_inter_Ici (a : ℝ) :
    Set.Ici a ⊆ closure ((Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ici a) := fun x hx ↦
  Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨q, hxq, hqlt⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
    refine ⟨(q : ℝ), ⟨⟨q, mem_univ _, rfl⟩, le_trans hx hxq.le⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxq)]; linarith

/-- `piterbargSup B α d S` is `P`-a.e. measurable for any countable set `S`. -/
theorem aemeasurable_piterbargSup_of_countable {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α d : ℝ) {S : Set ℝ} (hS : S.Countable)
    (hB : ∀ t ∈ S, AEMeasurable (B t) P) :
    AEMeasurable (piterbargSup B α d S) P := by
  have heq : piterbargSup B α d S =
      fun ω ↦ ⨆ t : S, Real.exp (piterbargDriftProcess B α d t.1 ω) := by
    ext ω; rw [piterbargSup_def, image_eq_range]; rfl
  rw [heq]
  have : Countable S := hS.to_subtype
  exact AEMeasurable.iSup fun t ↦ Real.measurable_exp.comp_aemeasurable
    (((hB t.1 t.2).const_mul √2).sub_const ((1 + d) * |t.1| ^ α))

/-- `piterbargSup B α d (piterbargGrid δ ∩ K)` is `P`-a.e. measurable for `δ ≠ 0`. -/
theorem aemeasurable_piterbargSup_piterbargGrid_inter {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (d : ℝ) (K : Set ℝ)
    (hB : ∀ t, AEMeasurable (B t) P) :
    AEMeasurable (piterbargSup B α d (piterbargGrid δ ∩ K)) P :=
  aemeasurable_piterbargSup_of_countable α d
    ((countable_piterbargGrid hδ).mono inter_subset_left) fun t _ ↦ hB t

/-- `piterbargSup B α d (K ∩ discretizedIcc (-T) T δ)` is `P`-a.e. measurable for `δ ≠ 0`. -/
theorem aemeasurable_piterbargSup_inter_discretizedIcc {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (d : ℝ) (K : Set ℝ) (T : ℝ)
    (hB : ∀ t, AEMeasurable (B t) P) :
    AEMeasurable (piterbargSup B α d (K ∩ discretizedIcc (-T) T δ)) P :=
  aemeasurable_piterbargSup_of_countable α d
    ((countable_discretizedIcc (-T) T hδ).mono inter_subset_right) fun t _ ↦ hB t

private lemma aemeasurable_piterbargSup_of_rat_dense {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α d : ℝ) {S : Set ℝ}
    (hdense : S ⊆ closure ((Rat.cast '' (Set.univ : Set ℚ)) ∩ S))
    (hB : ∀ t, AEMeasurable (B t) P) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    AEMeasurable (piterbargSup B α d S) P := by
  let D : Set ℝ := (Rat.cast '' (Set.univ : Set ℚ)) ∩ S
  have hD_cnt : D.Countable := (countable_univ.image Rat.cast).mono inter_subset_left
  refine (aemeasurable_piterbargSup_of_countable α d hD_cnt fun t _ ↦ hB t).congr ?_
  filter_upwards [hcont] with ω hω
  refine (sSup_eq_sSup_of_subset_of_image_subset_closure inter_subset_right fun x hx ↦ ?_).symm
  by_cases hx0 : x = 0
  · subst hx0
    have h0D : (0 : ℝ) ∈ D := ⟨by exact ⟨(0 : ℚ), mem_univ _, Rat.cast_zero⟩, hx⟩
    exact subset_closure ⟨0, h0D, rfl⟩
  · have hrpow : ContinuousAt (fun t : ℝ ↦ |t| ^ α) x :=
      (continuous_abs.continuousAt).rpow_const (Or.inl (abs_ne_zero.mpr hx0))
    have hcat : ContinuousAt (fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) x :=
      (Real.continuous_exp.continuousAt).comp
        (((continuous_const.mul hω).continuousAt).sub (continuous_const.continuousAt.mul hrpow))
    exact mem_closure_image hcat (hdense hx)

/-- `piterbargSup B α d (Set.Ici a)` is `P`-a.e. measurable when paths of `B` are `P`-a.s.
continuous. -/
theorem aemeasurable_piterbargSup_Ici {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α d a : ℝ)
    (hB : ∀ t, AEMeasurable (B t) P) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    AEMeasurable (piterbargSup B α d (Set.Ici a)) P :=
  aemeasurable_piterbargSup_of_rat_dense α d (dense_rat_inter_Ici a) hB hcont

/-- `piterbargSup B α d (Set.Iic b)` is `P`-a.e. measurable when paths of `B` are `P`-a.s.
continuous. -/
theorem aemeasurable_piterbargSup_Iic {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α d b : ℝ)
    (hB : ∀ t, AEMeasurable (B t) P) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    AEMeasurable (piterbargSup B α d (Set.Iic b)) P := by
  refine aemeasurable_piterbargSup_of_rat_dense α d (fun x hx ↦ Metric.mem_closure_iff.mpr ?_)
    hB hcont
  intro ε hε
  obtain ⟨q, hqgt, hqx⟩ := exists_rat_btwn (sub_lt_self x hε)
  refine ⟨(q : ℝ), ⟨⟨q, mem_univ _, rfl⟩, le_trans hqx.le hx⟩, ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqx)]; linarith

/-- `piterbargSup B α d Set.univ` is `P`-a.e. measurable when paths of `B` are `P`-a.s.
continuous. -/
theorem aemeasurable_piterbargSup_univ {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α d : ℝ)
    (hB : ∀ t, AEMeasurable (B t) P) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    AEMeasurable (piterbargSup B α d Set.univ) P := by
  refine aemeasurable_piterbargSup_of_rat_dense α d (fun x _ ↦ ?_) hB hcont
  rw [inter_univ, image_univ]
  exact (Rat.denseRange_cast (𝕜 := ℝ)).closure_range ▸ mem_univ x

/-- `piterbargSup B α d (Set.Icc a b)` is `P`-a.e. measurable when paths of `B` are `P`-a.s.
continuous. -/
theorem aemeasurable_piterbargSup_Icc {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ → Ω → ℝ} {P : Measure Ω} (α d a b : ℝ)
    (hB : ∀ t, AEMeasurable (B t) P) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    AEMeasurable (piterbargSup B α d (Set.Icc a b)) P := by
  rcases lt_or_ge a b with hab | hba
  · refine aemeasurable_piterbargSup_of_rat_dense α d (fun x hx ↦ Metric.mem_closure_iff.mpr ?_)
      hB hcont
    intro ε hε
    have hlt : max a (x - ε) < min b (x + ε) :=
      max_lt (lt_min hab (hx.1.trans_lt (lt_add_of_pos_right x hε)))
        (lt_min ((sub_lt_self x hε).trans_le hx.2) (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have h1 : x - ε < (q : ℝ) := (le_max_right a (x - ε)).trans_lt hq1
    have h2 : (q : ℝ) < x + ε := hq2.trans_le (min_le_right b (x + ε))
    refine ⟨(q : ℝ), ⟨⟨q, mem_univ _, rfl⟩, (le_max_left _ _).trans hq1.le,
      hq2.le.trans (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have hcnt : (Set.Icc a b).Countable := (countable_singleton a).mono fun x hx ↦
      mem_singleton_iff.mpr (le_antisymm (hx.2.trans hba) hx.1)
    exact aemeasurable_piterbargSup_of_countable α d hcnt fun t _ ↦ hB t

end PiterbargSupAPI

/-! ### 4. Layer-Cake Exponential Expectation Identities for I.I.D. Maxima -/

section LayerCakeExponentialMax

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma lintegral_exp_sub_one_eq {U : Ω → ℝ} (hU_nn : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hU_meas : AEMeasurable U P) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (U ω) - 1) ∂P =
      ∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < U ω} * ENNReal.ofReal (Real.exp x) := by
  refine (lintegral_congr_ae ?_).trans (lintegral_comp_eq_lintegral_meas_lt_mul P hU_nn hU_meas
    (fun t _ ↦ Real.continuous_exp.intervalIntegrable 0 t) (.of_forall fun t ↦ (Real.exp_pos t).le))
  filter_upwards [hU_nn] with ω _
  rw [integral_exp, Real.exp_zero]

private lemma integrable_exp_of_integrableOn_exp_mul_tail [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU_nn : ∀ᵐ ω ∂P, 0 ≤ U ω) (hU_meas : AEMeasurable U P)
    (htail : IntegrableOn (fun x : ℝ ↦ Real.exp x * P.real {ω | x < U ω}) (Set.Ioi 0)) :
    Integrable (fun ω ↦ Real.exp (U ω)) P := by
  have hrhs_eq : (∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < U ω} * ENNReal.ofReal (Real.exp x)) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp x * P.real {ω | x < U ω}) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [ENNReal.ofReal_mul (Real.exp_pos x).le, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top P _), mul_comm]
  have hsub_int : Integrable (fun ω ↦ Real.exp (U ω) - 1) P := by
    refine ⟨(Real.measurable_exp.comp_aemeasurable hU_meas).aestronglyMeasurable.sub
      aestronglyMeasurable_const, ?_⟩
    have hnorm : ∀ᵐ ω ∂P, ‖Real.exp (U ω) - 1‖ₑ = ENNReal.ofReal (Real.exp (U ω) - 1) :=
      hU_nn.mono fun ω hω ↦ Real.eNorm_eq_ofReal (sub_nonneg.mpr (Real.one_le_exp hω))
    rw [HasFiniteIntegral, lintegral_congr_ae hnorm, lintegral_exp_sub_one_eq hU_nn hU_meas,
      hrhs_eq]
    exact htail.lintegral_lt_top
  exact (hsub_int.add (integrable_const (1 : ℝ))).congr
    (.of_forall fun ω ↦ sub_add_cancel (Real.exp (U ω)) 1)

private lemma integrableOn_and_integral_exp_eq [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU : ∀ᵐ ω ∂P, 0 ≤ U ω) (hint : Integrable (fun ω ↦ Real.exp (U ω)) P) :
    IntegrableOn (fun x : ℝ ↦ Real.exp x * P.real {ω | x < U ω}) (Set.Ioi 0) ∧
      ∫ ω, Real.exp (U ω) ∂P =
        1 + ∫ x in Set.Ioi (0 : ℝ), Real.exp x * P.real {ω | x < U ω} := by
  have hU_meas : AEMeasurable U P :=
    (Real.measurable_log.comp_aemeasurable hint.aemeasurable).congr
      (.of_forall fun ω ↦ Real.log_exp (U ω))
  have hsub_int : Integrable (fun ω ↦ Real.exp (U ω) - 1) P := hint.sub (integrable_const 1)
  have hkey := lintegral_exp_sub_one_eq hU hU_meas
  have hmeas_rhs : Measurable (fun x : ℝ ↦ Real.exp x * P.real {ω | x < U ω}) :=
    Real.continuous_exp.measurable.mul
      ((Antitone.measurable fun _ _ hxy ↦
        measure_mono fun _ h ↦ lt_of_le_of_lt hxy h).ennreal_toReal)
  have hrhs_eq :
      (∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < U ω} * ENNReal.ofReal (Real.exp x)) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp x * P.real {ω | x < U ω}) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [ENNReal.ofReal_mul (Real.exp_pos x).le, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top P _), mul_comm]
  have hint_tail : IntegrableOn (fun x : ℝ ↦ Real.exp x * P.real {ω | x < U ω}) (Set.Ioi 0) := by
    refine ⟨hmeas_rhs.aestronglyMeasurable, ?_⟩
    have henorm : ∀ x : ℝ, ‖Real.exp x * P.real {ω | x < U ω}‖ₑ =
        ENNReal.ofReal (Real.exp x * P.real {ω | x < U ω}) := fun x ↦
      Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos x).le measureReal_nonneg)
    rw [HasFiniteIntegral, lintegral_congr henorm, ← hrhs_eq, ← hkey]
    exact hsub_int.lintegral_lt_top
  have hlhs_int : ∫ ω, (Real.exp (U ω) - 1) ∂P =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (U ω) - 1) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hU.mono fun ω hω ↦ sub_nonneg.mpr (Real.one_le_exp hω))
      hsub_int.aestronglyMeasurable
  have hrhs_int : ∫ x in Set.Ioi (0 : ℝ), Real.exp x * P.real {ω | x < U ω} =
      (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp x * P.real {ω | x < U ω})).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun x ↦ mul_nonneg (Real.exp_pos x).le measureReal_nonneg)
      hmeas_rhs.aestronglyMeasurable
  have hsub_eq : ∫ ω, (Real.exp (U ω) - 1) ∂P = (∫ ω, Real.exp (U ω) ∂P) - 1 := by
    rw [integral_sub hint (integrable_const 1), integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨hint_tail, ?_⟩
  have heq := hlhs_int.trans (congrArg ENNReal.toReal (hkey.trans hrhs_eq) |>.trans hrhs_int.symm)
  linarith

/-- **Layer-cake exponential expectation formula**: for any `P`-a.e. nonnegative `U : Ω → ℝ` on a
probability space `(Ω, P)` with `Integrable (fun ω ↦ Real.exp (U ω)) P`,
`∫ ω, Real.exp (U ω) ∂P = 1 + ∫ x in Set.Ioi 0, Real.exp x * P.real {ω | x < U ω}`. -/
theorem integral_exp_eq_one_add_setIntegral_Ioi [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU : ∀ᵐ ω ∂P, 0 ≤ U ω) (hint : Integrable (fun ω ↦ Real.exp (U ω)) P) :
    ∫ ω, Real.exp (U ω) ∂P =
      1 + ∫ x in Set.Ioi (0 : ℝ), Real.exp x * P.real {ω | x < U ω} :=
  (integrableOn_and_integral_exp_eq hU hint).2

/-- If `U` and `V` are identically distributed and `exp U` is integrable under `P`, then
`exp (max U V)` is integrable under `P`. -/
theorem integrable_exp_max_of_identDistrib {U V : Ω → ℝ} (hid : IdentDistrib U V P P)
    (hint : Integrable (fun ω ↦ Real.exp (U ω)) P) :
    Integrable (fun ω ↦ Real.exp (max (U ω) (V ω))) P := by
  have hintV : Integrable (fun ω ↦ Real.exp (V ω)) P :=
    (hid.comp Real.measurable_exp).integrable_snd hint
  have heq : (fun ω ↦ Real.exp (max (U ω) (V ω))) =
      fun ω ↦ max (Real.exp (U ω)) (Real.exp (V ω)) :=
    funext fun _ ↦ Real.exp_monotone.map_max
  exact heq ▸ hint.sup hintV

/-- **Exponential expectation of the maximum of two i.i.d. nonnegative random variables**:
for `P`-a.e. nonnegative `U, V : Ω → ℝ` on a probability space `(Ω, P)` with `IndepFun U V P`,
`IdentDistrib U V P P`, and `Integrable (fun ω ↦ Real.exp (U ω)) P`,
`∫ ω, exp (max (U ω) (V ω)) ∂P = 2 * ∫ ω, exp (U ω) ∂P - 1 - ∫ x in Ioi 0, exp x * P(U > x)^2`. -/
theorem integral_exp_max_indep_identDistrib [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : ∀ᵐ ω ∂P, 0 ≤ U ω) (hind : IndepFun U V P) (hid : IdentDistrib U V P P)
    (hint : Integrable (fun ω ↦ Real.exp (U ω)) P) :
    ∫ ω, Real.exp (max (U ω) (V ω)) ∂P =
      2 * (∫ ω, Real.exp (U ω) ∂P) - 1 -
        ∫ x in Set.Ioi (0 : ℝ), Real.exp x * (P.real {ω | x < U ω}) ^ 2 := by
  have hmax_nn : ∀ᵐ ω ∂P, 0 ≤ max (U ω) (V ω) := hU.mono fun ω hω ↦ hω.trans (le_max_left _ _)
  have hmax_int : Integrable (fun ω ↦ Real.exp (max (U ω) (V ω))) P :=
    integrable_exp_max_of_identDistrib hid hint
  obtain ⟨hint1, hEU⟩ := integrableOn_and_integral_exp_eq hU hint
  rw [integral_exp_eq_one_add_setIntegral_Ioi hmax_nn hmax_int, hEU]
  have htail_max : ∀ x : ℝ, P.real {ω | x < max (U ω) (V ω)} =
      2 * P.real {ω | x < U ω} - (P.real {ω | x < U ω}) ^ 2 := fun x ↦ by
    let U' := hid.aemeasurable_fst.mk U
    let V' := hid.aemeasurable_snd.mk V
    have hind' : IndepFun U' V' P := hind.congr hid.aemeasurable_fst.ae_eq_mk
      hid.aemeasurable_snd.ae_eq_mk
    have hset : {ω | x < max (U ω) (V ω)} =ᵐ[P] (U' ⁻¹' Set.Iic x ∩ V' ⁻¹' Set.Iic x)ᶜ := by
      filter_upwards [hid.aemeasurable_fst.ae_eq_mk, hid.aemeasurable_snd.ae_eq_mk] with ω h1 h2
      exact ⟨fun h ⟨hU', hV'⟩ ↦ h.not_ge (max_le (h1.trans_le hU') (h2.trans_le hV')),
        fun h ↦ lt_of_not_ge fun hm ↦ h ⟨h1.symm.trans_le ((le_max_left _ _).trans hm),
          h2.symm.trans_le ((le_max_right _ _).trans hm)⟩⟩
    have hmeas_inter : MeasurableSet (U' ⁻¹' Set.Iic x ∩ V' ⁻¹' Set.Iic x) :=
      (hid.aemeasurable_fst.measurable_mk measurableSet_Iic).inter
        (hid.aemeasurable_snd.measurable_mk measurableSet_Iic)
    have hmul : P (U' ⁻¹' Set.Iic x ∩ V' ⁻¹' Set.Iic x) =
        P (U' ⁻¹' Set.Iic x) * P (V' ⁻¹' Set.Iic x) :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hind') _ _ measurableSet_Iic measurableSet_Iic
    have hPU' : P (U' ⁻¹' Set.Iic x) = P (U ⁻¹' Set.Iic x) :=
      measure_congr (hid.aemeasurable_fst.ae_eq_mk.symm.preimage _)
    have hPV' : P (V' ⁻¹' Set.Iic x) = P (U ⁻¹' Set.Iic x) :=
      (measure_congr (hid.aemeasurable_snd.ae_eq_mk.symm.preimage _)).trans
        (hid.measure_mem_eq measurableSet_Iic).symm
    have hP_le : P.real (U ⁻¹' Set.Iic x) = 1 - P.real {ω | x < U ω} := by
      have hc : U ⁻¹' Set.Iic x = (U ⁻¹' Set.Ioi x)ᶜ := by ext ω; simp [not_lt]
      rw [hc]
      exact probReal_compl_eq_one_sub₀ (hid.aemeasurable_fst.nullMeasurable measurableSet_Ioi)
    rw [measureReal_congr hset, probReal_compl_eq_one_sub hmeas_inter, Measure.real, hmul,
      hPU', hPV', ENNReal.toReal_mul, ← Measure.real, hP_le]
    ring
  have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp x * (P.real {ω | x < U ω}) ^ 2) (Set.Ioi 0) := by
    have hmeas : Measurable (fun x : ℝ ↦ Real.exp x * (P.real {ω | x < U ω}) ^ 2) :=
      Real.continuous_exp.measurable.mul
        (((Antitone.measurable fun _ _ hxy ↦
          measure_mono fun _ h ↦ lt_of_le_of_lt hxy h).ennreal_toReal).pow_const 2)
    refine hint1.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hp0 : 0 ≤ P.real {ω | x < U ω} := measureReal_nonneg
    have hp1 : P.real {ω | x < U ω} ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos x).le
  have hfn : (fun x : ℝ ↦ Real.exp x * P.real {ω | x < max (U ω) (V ω)}) =
      fun x : ℝ ↦ 2 * (Real.exp x * P.real {ω | x < U ω}) -
        Real.exp x * (P.real {ω | x < U ω}) ^ 2 :=
    funext fun x ↦ by rw [htail_max x]; ring
  rw [hfn, integral_sub (hint1.const_mul 2) hint2, integral_const_mul]
  ring

end LayerCakeExponentialMax

/-! ### 5. Exact Brownian (`α = 1`) Supremum Tail Law and Closed-Form Piterbarg Constants -/

section BrownianPiterbargConstants

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω}

/-- At index `α = 1`, the parabolically rescaled positive-ray process
`u ↦ (1 / √2) * B (2 * u)` (`u : ℝ≥0`) is a standard real Brownian motion (`IsBrownianReal`). -/
theorem isBrownianReal_scaled_pos
    (hB : IsTwoSidedFBM (1 / 2) B P) :
    IsBrownianReal (fun u : ℝ≥0 ↦ fun ω ↦ (1 / √2) * B (2 * (u : ℝ)) ω) P := by
  have hscale := (hB.isTwoSidedFBM_scale two_pos).isBrownianReal_pos_of_half
  have hconst : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √2 := by
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, one_div]
  simpa only [hconst] using hscale

private lemma exists_clean_brownian_modification {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∃ W₀ : ℝ≥0 → Ω → ℝ, IsBrownianReal W₀ P ∧ (∀ ω, Continuous (W₀ · ω)) ∧
      (∀ ω, W₀ 0 ω = 0) ∧ (∀ u, Measurable (W₀ u)) ∧
      ∀ᵐ ω ∂P, ∀ u : ℝ≥0, W u ω = W₀ u ω := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (W · ω)}
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ :=
    compl_mem_ae_iff.mpr ((measure_toMeasurable _).trans (ae_iff.mp hW.cont))
  let W₁ : ℝ≥0 → Ω → ℝ := fun u ω ↦ if ω ∈ N₀ then 0 else W u ω
  have hW₁_cont (ω : Ω) : Continuous (W₁ · ω) := by
    by_cases hω : ω ∈ N₀
    · simpa only [W₁, ite_eq_left hω] using continuous_const
    · have hc : Continuous (W · ω) := by by_contra hnc; exact hω (subset_toMeasurable P _ hnc)
      simpa only [W₁, ite_eq_right hω] using hc
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun u ↦ W₁ u ω, hW₁_cont ω⟩
  have hf_ae : AEMeasurable f P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun u _ ↦
      (hW.aemeasurable u).congr (hN₀_ae.mono fun _ hω ↦ (ite_eq_right hω).symm)
  let f' : Ω → C(ℝ≥0, ℝ) := hf_ae.mk f
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  have hN₁_null : P N₁ = 0 := by
    refine (measure_toMeasurable _).trans (ae_iff.mp ?_)
    filter_upwards [hN₀_ae, hW.eval_zero_ae_eq_zero, hf_ae.ae_eq_mk] with ω hω h0 hmk
    have hval : f ω 0 = f' ω 0 := congrFun (congrArg DFunLike.coe hmk) 0
    simpa only [not_not, ← hval, show f ω 0 = W 0 ω from ite_eq_right hω] using h0
  let W₀ : ℝ≥0 → Ω → ℝ := fun u ω ↦ if ω ∈ N₁ then 0 else f' ω u
  have hW₀_cont (ω : Ω) : Continuous (W₀ · ω) := by
    by_cases hω : ω ∈ N₁
    · simpa only [W₀, ite_eq_left hω] using continuous_const
    · simpa only [W₀, ite_eq_right hω] using (f' ω).continuous
  have hW₀_zero (ω : Ω) : W₀ 0 ω = 0 := by
    by_cases hω : ω ∈ N₁
    · exact ite_eq_left hω
    · rw [show W₀ 0 ω = f' ω 0 from ite_eq_right hω]
      by_contra hne; exact hω (subset_toMeasurable P _ hne)
  have hW₀_meas (u : ℝ≥0) : Measurable (W₀ u) :=
    Measurable.ite (measurableSet_toMeasurable P _) measurable_const
      ((ContinuousMap.measurable_eval u).comp hf_ae.measurable_mk)
  have hWW₀ : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, W u ω = W₀ u ω := by
    filter_upwards [hN₀_ae, compl_mem_ae_iff.mpr hN₁_null, hf_ae.ae_eq_mk] with ω h0 h1 hmk u
    have hval : f ω u = f' ω u := congrFun (congrArg DFunLike.coe hmk) u
    have h1' : ω ∉ N₁ := h1
    change W u ω = if ω ∈ N₁ then 0 else f' ω u
    rw [ite_eq_right h1', ← hval]; exact (ite_eq_right h0).symm
  exact ⟨W₀, ⟨hW.toIsPreBrownianReal.congr fun u ↦ hWW₀.mono fun _ h ↦ h u,
    Eventually.of_forall hW₀_cont⟩, hW₀_cont, hW₀_zero, hW₀_meas, hWW₀⟩

omit [MeasurableSpace Ω] in
private lemma piterbargDriftProcess_one_eq_two_mul_driftedBrownian {t : ℝ} (ht : 0 ≤ t) (d : ℝ)
    (ω : Ω) :
    piterbargDriftProcess B 1 d t ω =
      2 * driftedBrownian (-(1 + d)) 1 (fun u ω' ↦ (1 / √2) * B (2 * (u : ℝ)) ω')
        (⟨t / 2, div_nonneg ht zero_le_two⟩ : ℝ≥0) ω := by
  change √2 * B t ω - (1 + d) * |t| ^ (1 : ℝ) =
    2 * (-(1 + d) * (t / 2) + 1 * ((1 / √2) * B (2 * (t / 2)) ω))
  rw [abs_of_nonneg ht, Real.rpow_one, mul_div_cancel₀ t two_ne_zero]
  have hsq2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  field_simp [Real.sqrt_ne_zero'.mpr two_pos]
  calc √2 * (√2 * B t ω - (1 + d) * t)
      = (√2 * √2) * B t ω - √2 * (1 + d) * t := by ring
    _ = -(√2 * (1 + d) * t) + B t ω * 2 := by rw [hsq2]; ring

omit [MeasurableSpace Ω] in
private lemma image_piterbargDriftProcess_one_Ici_eq {W₀ : ℝ≥0 → Ω → ℝ} {d : ℝ} {ω : Ω}
    (hω : ∀ u : ℝ≥0, (1 / √2) * B (2 * (u : ℝ)) ω = W₀ u ω) :
    ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0) =
      Set.range (fun u : ℝ≥0 ↦ 2 * driftedBrownian (-(1 + d)) 1 W₀ u ω) := by
  ext y; constructor
  · rintro ⟨t, ht : 0 ≤ t, rfl⟩
    let u : ℝ≥0 := ⟨t / 2, div_nonneg ht zero_le_two⟩
    refine ⟨u, ?_⟩
    dsimp only
    rw [piterbargDriftProcess_one_eq_two_mul_driftedBrownian ht d ω]
    have h1 : driftedBrownian (-(1 + d)) 1 (fun u ω' ↦ 1 / √2 * B (2 * ↑u) ω') u ω =
        driftedBrownian (-(1 + d)) 1 W₀ u ω := by
      simp only [driftedBrownian_apply, hω]
    rw [← h1]
  · rintro ⟨u, rfl⟩
    have ht : (0 : ℝ) ≤ 2 * (u : ℝ) := mul_nonneg zero_le_two u.coe_nonneg
    refine ⟨2 * (u : ℝ), ht, ?_⟩
    have hu : (⟨2 * (u : ℝ) / 2, div_nonneg ht zero_le_two⟩ : ℝ≥0) = u := by
      ext; exact mul_div_cancel_left₀ (u : ℝ) two_ne_zero
    dsimp only
    rw [piterbargDriftProcess_one_eq_two_mul_driftedBrownian ht d ω]
    have h1 : driftedBrownian (-(1 + d)) 1 (fun u ω' ↦ 1 / √2 * B (2 * ↑u) ω')
        ⟨2 * ↑u / 2, div_nonneg ht zero_le_two⟩ ω = driftedBrownian (-(1 + d)) 1 W₀ u ω := by
      rw [hu]; simp only [driftedBrownian_apply, hω]
    rw [← h1]

omit [MeasurableSpace Ω] in
private lemma bddAbove_and_attainment_driftedBrownian {W₀ : ℝ≥0 → Ω → ℝ} {d : ℝ} (hd : 0 < d)
    {ω : Ω} (hcont : Continuous (W₀ · ω)) (h0 : W₀ 0 ω = 0)
    (hslln : Tendsto (fun u : ℝ≥0 ↦ W₀ u ω / (u : ℝ)) atTop (𝓝 0)) :
    BddAbove (Set.range (fun u : ℝ≥0 ↦ 2 * driftedBrownian (-(1 + d)) 1 W₀ u ω)) ∧
      ∀ a > 0, (2 * a ≤ sSup (Set.range (fun u : ℝ≥0 ↦ 2 * driftedBrownian (-(1 + d)) 1 W₀ u ω)) ↔
        levelPassageTime (driftedBrownian (-(1 + d)) 1 W₀) a ω < ⊤) := by
  let X := driftedBrownian (-(1 + d)) 1 W₀
  have hX_cont : Continuous (X · ω) := continuous_driftedBrownian (-(1 + d)) 1 hcont
  have hX0 : X 0 ω = 0 := by simp [X, driftedBrownian_apply, h0]
  obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.mp hslln ((1 + d) / 2) (by linarith)
  let U : ℝ≥0 := max U₀ 1
  have htail_nonpos : ∀ u : ℝ≥0, U ≤ u → X u ω ≤ 0 := fun u hu ↦ by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by
      exact_mod_cast zero_lt_one.trans_le ((le_max_right U₀ 1).trans hu)
    have hdist := hU₀ u ((le_max_left U₀ 1).trans hu)
    rw [Real.dist_eq, sub_zero] at hdist
    have hW_le : W₀ u ω ≤ (1 + d) / 2 * (u : ℝ) :=
      (div_le_iff₀ hu_pos).mp ((le_abs_self _).trans hdist.le)
    change -(1 + d) * (u : ℝ) + 1 * W₀ u ω ≤ 0
    nlinarith [u.coe_nonneg]
  obtain ⟨u_max, _, hu_max_eq⟩ := exists_mem_Icc_eq_processRunningMax hX_cont U
  have hmax_nn : 0 ≤ processRunningMax X U ω :=
    hX0 ▸ le_processRunningMax_of_mem_Icc hX_cont ⟨bot_le, bot_le⟩
  have hX_le : ∀ u : ℝ≥0, X u ω ≤ processRunningMax X U ω := fun u ↦
    (le_total u U).elim (fun h ↦ le_processRunningMax_of_mem_Icc hX_cont ⟨bot_le, h⟩)
      (fun h ↦ (htail_nonpos u h).trans hmax_nn)
  have hbdd : BddAbove (Set.range (fun u : ℝ≥0 ↦ 2 * X u ω)) :=
    ⟨2 * processRunningMax X U ω, by rintro _ ⟨u, rfl⟩; linarith [hX_le u]⟩
  have hsSup_eq : sSup (Set.range (fun u : ℝ≥0 ↦ 2 * X u ω)) = 2 * processRunningMax X U ω :=
    le_antisymm (csSup_le ⟨2 * X 0 ω, 0, rfl⟩ (by rintro _ ⟨u, rfl⟩; linarith [hX_le u]))
      (hu_max_eq ▸ le_csSup hbdd ⟨u_max, rfl⟩)
  refine ⟨hbdd, fun a _ ↦ ?_⟩
  rw [hsSup_eq]; constructor
  · intro h2a
    exact ((levelPassageTime_le_iff_le_processRunningMax hX_cont U a).mpr (by linarith)).trans_lt
      (WithTop.coe_lt_top U)
  · intro hlt
    cases hτ : levelPassageTime X a ω with
    | top => exact absurd hτ hlt.ne
    | coe T =>
      have haT := (levelPassageTime_le_iff_le_processRunningMax hX_cont T a).mp (hτ ▸ le_rfl)
      obtain ⟨v, _, hv_eq⟩ := exists_mem_Icc_eq_processRunningMax hX_cont T
      linarith [hv_eq ▸ haT, hX_le v]

/-- **Almost-sure boundedness above of the Brownian drift process on `[0, ∞)`**: for any
`IsTwoSidedFBM (1 / 2) B P` and `0 < d`, `Z_1(·)(ω)` is bounded above on
`Set.Ici 0` for `P`-almost every `ω`. -/
theorem ae_bddAbove_piterbargDriftProcess_one_Ici
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂P, BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0) := by
  obtain ⟨W₀, hW₀_bm, hW₀_cont, hW₀_zero, hW₀_meas, hWW₀⟩ :=
    exists_clean_brownian_modification (isBrownianReal_scaled_pos hB)
  have hfilt := hW₀_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    fun u ↦ (hW₀_meas u).stronglyMeasurable
  filter_upwards [hWW₀, hfilt.ae_tendsto_div_atTop_zero (.of_forall hW₀_cont)] with ω hω hslln
  rw [image_piterbargDriftProcess_one_Ici_eq hω]
  exact (bddAbove_and_attainment_driftedBrownian hd (hW₀_cont ω) (hW₀_zero ω) hslln).1

/-- **Exact exponential tail law of the Brownian drift supremum on `[0, ∞)`**: for
`IsTwoSidedFBM (1 / 2) B P`, `0 < d`, and `0 ≤ x`,
`P.real {ω | x < sSup ((fun t ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)} =
  exp (-(1 + d) * x)`. -/
theorem measureReal_sSup_piterbargDriftProcess_one_Ici_gt
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)} =
      Real.exp (-(1 + d) * x) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨W₀, hW₀_bm, hW₀_cont, hW₀_zero, hW₀_meas, hWW₀⟩ :=
    exists_clean_brownian_modification (isBrownianReal_scaled_pos hB)
  have hfilt := hW₀_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    fun u ↦ (hW₀_meas u).stronglyMeasurable
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)
  have hprob_le : ∀ z : ℝ, 0 < z → P.real {ω | z ≤ S ω} = Real.exp (-(1 + d) * z) := fun z hz ↦ by
    have hae_ev : {ω | z ≤ S ω} =ᵐ[P]
        {ω | levelPassageTime (driftedBrownian (-(1 + d)) 1 W₀) (z / 2) ω < ⊤} := by
      filter_upwards [hWW₀, hfilt.ae_tendsto_div_atTop_zero (.of_forall hW₀_cont)] with ω hω hslln
      have hatt := (bddAbove_and_attainment_driftedBrownian hd (hW₀_cont ω) (hW₀_zero ω) hslln).2
        (z / 2) (half_pos hz)
      dsimp only [S]
      rw [image_piterbargDriftProcess_one_Ici_eq hω]
      rw [show 2 * (z / 2) = z from mul_div_cancel₀ z two_ne_zero] at hatt
      exact hatt
    rw [measureReal_congr hae_ev,
      hfilt.probReal_levelPassageTime_driftedBrownian_lt_top_of_neg hW₀_cont hW₀_zero
        (by linarith : -(1 + d) < 0) (half_pos hz)]
    congr 1; ring
  let seq : ℕ → ℝ := fun n ↦ x + ((n : ℝ) + 1)⁻¹
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ add_pos_of_nonneg_of_pos hx (by positivity)
  let E : ℕ → Set Ω := fun n ↦ {ω | seq n ≤ S ω}
  have hE_mono : Monotone E := fun m n hmn _ hω ↦
    (add_le_add_right (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) x)
      |>.trans hω
  have hE_union : (⋃ n : ℕ, E n) = {ω | x < S ω} := by
    ext ω; simp only [mem_iUnion, E, seq, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ (lt_add_of_pos_right x (by positivity : 0 < ((n : ℝ) + 1)⁻¹)).trans_le hn,
      fun hlt ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (S ω - x)⁻¹
    have hinv : ((n : ℝ) + 1)⁻¹ < S ω - x :=
      (inv_lt_comm₀ (by positivity) (sub_pos.mpr hlt)).mpr (hn.trans (lt_add_one _))
    exact ⟨n, by linarith⟩
  have hlim_meas : Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 (P.real {ω | x < S ω})) := by
    rw [← hE_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hE_mono)
  simp_rw [show ∀ n, P.real (E n) = Real.exp (-(1 + d) * seq n) from
    fun n ↦ hprob_le (seq n) (hseq_pos n)] at hlim_meas
  have hseq_lim : Tendsto seq atTop (𝓝 x) := add_zero x ▸ tendsto_const_nhds.add
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact tendsto_nhds_unique hlim_meas
    ((Real.continuous_exp.tendsto _).comp (hseq_lim.const_mul (-(1 + d))))

/-- **Exact Pareto tail law of the Brownian exponential supremum on `[0, ∞)`**: for
`IsTwoSidedFBM (1 / 2) B P`, `0 < d`, and `1 ≤ y`,
`P.real {ω | y < piterbargSup B 1 d (Set.Ici 0) ω} = y ^ (-(1 + d))`. -/
theorem measureReal_piterbargSup_one_Ici_gt
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) {y : ℝ} (hy : 1 ≤ y) :
    P.real {ω | y < piterbargSup B 1 d (Set.Ici 0) ω} = y ^ (-(1 + d)) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hae : {ω | y < piterbargSup B 1 d (Set.Ici 0) ω} =ᵐ[P]
      {ω | Real.log y < sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)} := by
    filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd] with ω hbdd
    rw [piterbargSup_eq_exp_sSup B 1 d ⟨0, le_rfl⟩ hbdd, ← Real.log_lt_iff_lt_exp hy_pos]
  rw [measureReal_congr hae,
    measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB hd (Real.log_nonneg hy),
    Real.rpow_def_of_pos hy_pos, mul_comm]

private lemma indepFun_and_identDistrib_pos_neg_countable {ι : Type*} [Countable ι]
    (hB : IsTwoSidedFBM (1 / 2) B P) (τ : ι → ℝ≥0) :
    IndepFun (fun ω (i : ι) ↦ B (τ i : ℝ) ω) (fun ω (i : ι) ↦ B (-(τ i : ℝ)) ω) P ∧
      IdentDistrib (fun ω (i : ι) ↦ B (τ i : ℝ) ω) (fun ω (i : ι) ↦ B (-(τ i : ℝ)) ω) P P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let proj : (ℝ≥0 → ℝ) → (ι → ℝ) := fun f i ↦ f (τ i)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ i)
  have hpos_ae : AEMeasurable (fun ω (i : ι) ↦ B (τ i : ℝ) ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ hB.aemeasurable (τ i : ℝ)
  have hneg_ae : AEMeasurable (fun ω (i : ι) ↦ B (-(τ i : ℝ)) ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ hB.aemeasurable (-(τ i : ℝ))
  refine ⟨hB.indepFun_pos_neg_of_half.comp hproj hproj,
    (identDistrib_iff_forall_finset_identDistrib hpos_ae hneg_ae).mpr fun I ↦ ?_⟩
  classical
  let J : Finset ℝ≥0 := I.image τ
  let φ : (J → ℝ) → (I → ℝ) := fun g j ↦ g ⟨τ j.1, Finset.mem_image_of_mem τ j.2⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact ((hB.isBrownianReal_pos_of_half.hasLaw J).identDistrib
    (hB.isBrownianReal_neg_of_half.hasLaw J)).comp hφ

private lemma ae_nonneg_and_integrable_exp_sSup_one_Ici
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    (∀ᵐ ω ∂P, 0 ≤ sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)) ∧
    Integrable (fun ω ↦ Real.exp
      (sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0))) P ∧
    ∫ ω, Real.exp (sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)) ∂P =
      1 + 1 / d := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let U : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)
  have hU_nn : ∀ᵐ ω ∂P, 0 ≤ U ω := by
    filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd,
      hB.eval_zero_ae_eq_zero (by norm_num)] with ω hbdd h0
    have hz : piterbargDriftProcess B 1 d 0 ω = 0 := by
      rw [piterbargDriftProcess_zero B one_ne_zero d ω, h0, mul_zero]
    exact hz ▸ le_csSup hbdd ⟨0, le_rfl, rfl⟩
  have hexpU_ae : piterbargSup B 1 d (Set.Ici 0) =ᵐ[P] fun ω ↦ Real.exp (U ω) :=
    (ae_bddAbove_piterbargDriftProcess_one_Ici hB hd).mono fun _ hbdd ↦
      piterbargSup_eq_exp_sSup B 1 d ⟨0, le_rfl⟩ hbdd
  have hU_meas : AEMeasurable U P := by
    refine (Real.measurable_log.comp_aemeasurable
      (aemeasurable_piterbargSup_Ici 1 d 0 hB.aemeasurable hB.ae_continuous)).congr ?_
    filter_upwards [hexpU_ae] with ω hω
    change Real.log (piterbargSup B 1 d (Set.Ici 0) ω) = U ω
    rw [hω, Real.log_exp]
  have htail_eq : EqOn (fun x : ℝ ↦ Real.exp x * P.real {ω | x < U ω})
      (fun x : ℝ ↦ Real.exp (-d * x)) (Set.Ioi 0) := fun x hx ↦ by
    dsimp only
    rw [measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB hd (le_of_lt hx), ← Real.exp_add]
    congr 1; ring
  have hintU : Integrable (fun ω ↦ Real.exp (U ω)) P :=
    integrable_exp_of_integrableOn_exp_mul_tail hU_nn hU_meas
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr_fun htail_eq.symm measurableSet_Ioi)
  refine ⟨hU_nn, hintU, ?_⟩
  rw [integral_exp_eq_one_add_setIntegral_Ioi hU_nn hintU,
    setIntegral_congr_fun measurableSet_Ioi htail_eq,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hd) 0, mul_zero, Real.exp_zero]
  field_simp [hd.ne']

/-- **Exact closed-form one-sided Brownian Piterbarg constant (`α = 1`)**:
for `IsTwoSidedFBM (1 / 2) B P` and `0 < d`,
`piterbargConst B P 1 d (Set.Ici 0) = 1 + 1 / d`. -/
theorem piterbargConst_one_Ici (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ}
    (hd : 0 < d) :
    piterbargConst B P 1 d (Set.Ici 0) = 1 + 1 / d := by
  rw [piterbargConst_def, Set.univ_inter]
  have hae : piterbargSup B 1 d (Set.Ici 0) =ᵐ[P]
      fun ω ↦ Real.exp (sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)) :=
    (ae_bddAbove_piterbargDriftProcess_one_Ici hB hd).mono fun _ hbdd ↦
      piterbargSup_eq_exp_sSup B 1 d ⟨0, le_rfl⟩ hbdd
  rw [integral_congr_ae hae, (ae_nonneg_and_integrable_exp_sSup_one_Ici hB hd).2.2]

/-- **Exact closed-form two-sided Brownian Piterbarg constant (`α = 1`)**:
for `IsTwoSidedFBM (1 / 2) B P` and `0 < d`,
`piterbargConst B P 1 d Set.univ = 1 + 2 / d - 1 / (2 * d + 1)`. -/
theorem piterbargConst_one_univ (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ}
    (hd : 0 < d) :
    piterbargConst B P 1 d Set.univ = 1 + 2 / d - 1 / (2 * d + 1) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let U : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)
  let V : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Iic 0)
  let Qpos := {q : ℚ // 0 ≤ q}
  let τ : Qpos → ℝ≥0 := fun q ↦ ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2⟩
  obtain ⟨hind_q, hid_q⟩ := indepFun_and_identDistrib_pos_neg_countable hB τ
  let g_rat : (Qpos → ℝ) → ℝ := fun f ↦
    sSup ((fun q : Qpos ↦ √2 * f q - (1 + d) * |(q.1 : ℝ)| ^ (1 : ℝ)) '' Set.univ)
  have hg_meas : Measurable g_rat :=
    Measurable.sSup countable_univ fun q _ ↦ by fun_prop
  have hrat_eq_Ici : ∀ {Y : ℝ → Ω → ℝ} {ω : Ω}, Continuous (Y · ω) →
      g_rat (fun q : Qpos ↦ Y (τ q : ℝ) ω) =
        sSup ((fun t : ℝ ↦ piterbargDriftProcess Y 1 d t ω) '' Set.Ici 0) := by
    intro Y ω hcont
    let D : Set ℝ := (Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Ici 0
    have himg : ((fun q : Qpos ↦ √2 * Y (τ q : ℝ) ω - (1 + d) * |(q.1 : ℝ)| ^ (1 : ℝ)) ''
        Set.univ) = ((fun t : ℝ ↦ piterbargDriftProcess Y 1 d t ω) '' D) := by
      ext z; constructor
      · rintro ⟨q, _, rfl⟩
        exact ⟨(q.1 : ℝ), ⟨⟨q.1, mem_univ _, rfl⟩, Rat.cast_nonneg.mpr q.2⟩, rfl⟩
      · rintro ⟨_, ⟨⟨q, _, rfl⟩, hq0⟩, rfl⟩
        exact ⟨⟨q, Rat.cast_nonneg.mp hq0⟩, mem_univ _, rfl⟩
    have hclos : ∀ x ∈ Set.Ici (0 : ℝ), piterbargDriftProcess Y 1 d x ω ∈
        closure ((fun t : ℝ ↦ piterbargDriftProcess Y 1 d t ω) '' D) := fun x hx ↦
      mem_closure_image (((continuous_const.mul hcont).sub (continuous_const.mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr zero_le_one))).continuousAt)
        (dense_rat_inter_Ici 0 hx)
    dsimp only [g_rat]; rw [himg]
    exact (sSup_eq_sSup_of_subset_of_image_subset_closure inter_subset_right hclos).symm
  have hV_neg_img : ∀ ω, ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Iic 0) =
      ((fun t : ℝ ↦ piterbargDriftProcess (fun u ↦ B (-u)) 1 d t ω) '' Set.Ici 0) := fun ω ↦ by
    ext z; constructor
    · rintro ⟨t, ht : t ≤ 0, rfl⟩
      refine ⟨-t, neg_nonneg.mpr ht, ?_⟩
      dsimp only
      rw [← piterbargDriftProcess_neg, neg_neg]
    · rintro ⟨t, ht : 0 ≤ t, rfl⟩
      exact ⟨-t, neg_nonpos.mpr ht, piterbargDriftProcess_neg B 1 d t ω⟩
  have hU_ae : (fun ω ↦ g_rat (fun q : Qpos ↦ B (τ q : ℝ) ω)) =ᵐ[P] U :=
    hB.ae_continuous.mono fun _ hω ↦ hrat_eq_Ici hω
  have hV_ae : (fun ω ↦ g_rat (fun q : Qpos ↦ B (-(τ q : ℝ)) ω)) =ᵐ[P] V :=
    hB.isTwoSidedFBM_neg.ae_continuous.mono fun ω hω ↦
      (hrat_eq_Ici (Y := fun u ↦ B (-u)) hω).trans (congrArg sSup (hV_neg_img ω)).symm
  have hid_comp : IdentDistrib (fun ω ↦ g_rat (fun q : Qpos ↦ B (τ q : ℝ) ω))
      (fun ω ↦ g_rat (fun q : Qpos ↦ B (-(τ q : ℝ)) ω)) P P := hid_q.comp hg_meas
  have hid_UV : IdentDistrib U V P P :=
    (IdentDistrib.of_ae_eq hid_comp.aemeasurable_fst hU_ae).symm.trans
      (hid_comp.trans (IdentDistrib.of_ae_eq hid_comp.aemeasurable_snd hV_ae))
  obtain ⟨hU_nn, hintU, hEU⟩ := ae_nonneg_and_integrable_exp_sSup_one_Ici hB hd
  have hsup_ae : piterbargSup B 1 d (Set.univ ∩ Set.univ) =ᵐ[P]
      fun ω ↦ Real.exp (max (U ω) (V ω)) := by
    filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd,
      ae_bddAbove_piterbargDriftProcess_one_Ici hB.isTwoSidedFBM_neg hd] with ω hbdd_pos hbdd_neg
    have hbdd_Iic : BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Iic 0) := by
      rwa [hV_neg_img ω]
    have huniv : Set.univ ∩ (Set.univ : Set ℝ) = Set.Ici 0 ∪ Set.Iic 0 := by
      ext t; simp
    rw [huniv, piterbargSup_union B 1 d ⟨0, le_rfl⟩ ⟨0, le_rfl⟩
      (bddAbove_exp_image_iff.mpr (by rw [image_union]; exact hbdd_pos.union hbdd_Iic)),
      piterbargSup_eq_exp_sSup B 1 d ⟨0, le_rfl⟩ hbdd_pos,
      piterbargSup_eq_exp_sSup B 1 d ⟨0, le_rfl⟩ hbdd_Iic,
      ← Real.exp_monotone.map_max]
  rw [piterbargConst_def, integral_congr_ae hsup_ae,
    integral_exp_max_indep_identDistrib hU_nn ((hind_q.comp hg_meas hg_meas).congr hU_ae hV_ae)
      hid_UV hintU, hEU]
  have hsq_eq : EqOn (fun x : ℝ ↦ Real.exp x * (P.real {ω | x < U ω}) ^ 2)
      (fun x : ℝ ↦ Real.exp (-(2 * d + 1) * x)) (Set.Ioi 0) := fun x hx ↦ by
    dsimp only
    rw [measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB hd (le_of_lt hx), sq,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsq_eq,
    integral_exp_mul_Ioi (by linarith : -(2 * d + 1) < 0) 0, mul_zero, Real.exp_zero]
  have hd_ne : d ≠ 0 := hd.ne'
  have h2d_ne : 2 * d + 1 ≠ 0 := by linarith
  field_simp [hd_ne, h2d_ne]; ring

/-! ### 6. Discrete-Grid `δ > 0` Bridge at `α = 1` -/

private lemma indepFun_and_identDistrib_sSup_nat_grid
    (hB : IsTwoSidedFBM (1 / 2) B P) {δ : ℝ} (hδ : 0 ≤ δ) (d : ℝ) :
    IndepFun
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d (-((k : ℝ) * δ)) ω) '' Set.univ))
      P ∧
    IdentDistrib
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d (-((k : ℝ) * δ)) ω) '' Set.univ))
      P P := by
  let τ : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * δ, mul_nonneg (Nat.cast_nonneg k) hδ⟩
  obtain ⟨hind, hid⟩ := indepFun_and_identDistrib_pos_neg_countable hB τ
  let g : (ℕ → ℝ) → ℝ := fun f ↦
    sSup ((fun k : ℕ ↦ √2 * f k - (1 + d) * |(k : ℝ) * δ| ^ (1 : ℝ)) '' Set.univ)
  have hg : Measurable g :=
    Measurable.sSup countable_univ fun k _ ↦ by fun_prop
  have hpos_eq : (fun ω ↦ g (fun k ↦ B ((τ k : ℝ)) ω)) =
      fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ) :=
    funext fun ω ↦ by dsimp only [g, τ]; congr 1
  have hneg_eq : (fun ω ↦ g (fun k ↦ B (-(τ k : ℝ)) ω)) =
      fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d (-((k : ℝ) * δ)) ω) '' Set.univ) :=
    funext fun ω ↦ by
      dsimp only [g, τ]
      congr 1; ext z
      simp only [mem_image, mem_univ, true_and, piterbargDriftProcess_apply, abs_neg]; rfl
  have hid_comp : IdentDistrib (fun ω ↦ g (fun k ↦ B ((τ k : ℝ)) ω))
      (fun ω ↦ g (fun k ↦ B (-(τ k : ℝ)) ω)) P P := hid.comp hg
  refine ⟨(hind.comp hg hg).congr (.of_forall (congrFun hpos_eq)) (.of_forall (congrFun hneg_eq)),
    ?_⟩
  rwa [hpos_eq, hneg_eq] at hid_comp

/-- At `α = 1` and `0 ≤ δ`, the positive-ray and negative-ray discrete grid drift suprema
`U_δ` and `V_δ` are independent under `P`. -/
theorem indepFun_sSup_nat_grid_pos_neg (hB : IsTwoSidedFBM (1 / 2) B P)
    {δ : ℝ} (hδ : 0 ≤ δ) (d : ℝ) :
    IndepFun
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d (-((k : ℝ) * δ)) ω) '' Set.univ))
      P :=
  (indepFun_and_identDistrib_sSup_nat_grid hB hδ d).1

/-- At `α = 1` and `0 ≤ δ`, the positive-ray and negative-ray discrete grid drift suprema
`U_δ` and `V_δ` are identically distributed under `P`. -/
theorem identDistrib_sSup_nat_grid_pos_neg (hB : IsTwoSidedFBM (1 / 2) B P)
    {δ : ℝ} (hδ : 0 ≤ δ) (d : ℝ) :
    IdentDistrib
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))
      (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d (-((k : ℝ) * δ)) ω) '' Set.univ))
      P P :=
  (indepFun_and_identDistrib_sSup_nat_grid hB hδ d).2

/-- At `α = 1`, `0 ≤ δ`, and `0 < d`, `exp (U_δ)` is integrable under `P`. -/
theorem integrable_exp_sSup_nat_grid_one (hB : IsTwoSidedFBM (1 / 2) B P)
    {δ : ℝ} (hδ : 0 ≤ δ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun ω ↦ Real.exp
      (sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))) P := by
  obtain ⟨_, hintU, _⟩ := ae_nonneg_and_integrable_exp_sSup_one_Ici hB hd
  have hmeas : AEMeasurable (fun ω ↦ Real.exp
      (sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))) P := by
    refine Real.measurable_exp.comp_aemeasurable ?_
    have heq : (fun ω ↦
        sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)) =
        fun ω ↦ ⨆ k : ℕ, piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω := by
      ext ω; rw [image_univ]; rfl
    rw [heq]
    exact AEMeasurable.iSup fun _ ↦ ((hB.aemeasurable _).const_mul √2).sub_const _
  refine hintU.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd] with ω hbdd
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  refine csSup_le ⟨piterbargDriftProcess B 1 d 0 ω, 0, mem_univ 0, by simp⟩ ?_
  rintro _ ⟨k, _, rfl⟩
  exact le_csSup hbdd ⟨(k : ℝ) * δ, mul_nonneg (Nat.cast_nonneg k) hδ, rfl⟩

private lemma piterbargGrid_inter_Ici_eq_range_nat {δ : ℝ} (hδ : 0 < δ) :
    piterbargGrid δ ∩ Set.Ici 0 = Set.range (fun k : ℕ ↦ (k : ℝ) * δ) := by
  rw [piterbargGrid_of_ne_zero hδ.ne']
  ext x; constructor
  · rintro ⟨⟨z, rfl⟩, hz_pos : 0 ≤ δ * (z : ℝ)⟩
    have hz_int : 0 ≤ z := by exact_mod_cast nonneg_of_mul_nonneg_right hz_pos hδ
    refine ⟨z.toNat, ?_⟩
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_int
    dsimp only; rw [hcast, mul_comm]
  · rintro ⟨k, rfl⟩
    exact ⟨⟨(k : ℤ), by push_cast; ring⟩, mul_nonneg (Nat.cast_nonneg k) hδ.le⟩

private lemma piterbargGrid_eq_range_nat_union_neg {δ : ℝ} (hδ : 0 < δ) :
    piterbargGrid δ =
      Set.range (fun k : ℕ ↦ (k : ℝ) * δ) ∪ Set.range (fun k : ℕ ↦ -((k : ℝ) * δ)) := by
  rw [piterbargGrid_of_ne_zero hδ.ne']
  ext x; constructor
  · rintro ⟨z, rfl⟩
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by push_cast; ring⟩
    · exact Or.inr ⟨k, by push_cast; ring⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨(k : ℤ), by push_cast; ring⟩
    · exact ⟨-(k : ℤ), by push_cast; ring⟩

/-- **One-sided discrete-grid bridge at `α = 1`**: for `IsTwoSidedFBM (1 / 2) B P`,
`0 < δ`, and `0 < d`, expresses `discretePiterbargConst B P 1 δ d (Set.Ici 0)` as the integral
`∫ ω, Real.exp (sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)) ∂P`.
-/
theorem discretePiterbargConst_one_Ici_eq (hB : IsTwoSidedFBM (1 / 2) B P)
    {δ : ℝ} (hδ : 0 < δ) {d : ℝ} (hd : 0 < d) :
    discretePiterbargConst B P 1 δ d (Set.Ici 0) =
      ∫ ω, Real.exp
        (sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)) ∂P := by
  rw [discretePiterbargConst_def, piterbargGrid_inter_Ici_eq_range_nat hδ]
  refine integral_congr_ae ?_
  filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd] with ω hbdd
  have hsub : Set.range (fun k : ℕ ↦ (k : ℝ) * δ) ⊆ Set.Ici 0 := by
    rintro _ ⟨k, rfl⟩; exact mul_nonneg (Nat.cast_nonneg k) hδ.le
  rw [piterbargSup_eq_exp_sSup B 1 d (range_nonempty _) (hbdd.mono (image_mono hsub))]
  congr 1; congr 1; ext z
  simp only [mem_image, mem_range, mem_univ, true_and, exists_exists_eq_and]

/-- **Two-sided discrete-grid bridge at `α = 1`**: for `IsTwoSidedFBM (1 / 2) B P`,
`0 < δ`, and `0 < d`, `discretePiterbargConst B P 1 δ d Set.univ` equals
`∫ ω, Real.exp (max (U_δ ω) (V_δ ω)) ∂P`. -/
theorem discretePiterbargConst_one_univ_eq (hB : IsTwoSidedFBM (1 / 2) B P)
    {δ : ℝ} (hδ : 0 < δ) {d : ℝ} (hd : 0 < d) :
    discretePiterbargConst B P 1 δ d Set.univ =
      ∫ ω, Real.exp (max
        (sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))
        (sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d (-((k : ℝ) * δ)) ω) '' Set.univ))) ∂P := by
  rw [discretePiterbargConst_def, inter_univ, piterbargGrid_eq_range_nat_union_neg hδ]
  refine integral_congr_ae ?_
  filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd,
    ae_bddAbove_piterbargDriftProcess_one_Ici hB.isTwoSidedFBM_neg hd] with ω hbdd_pos hbdd_neg
  let Spos : Set ℝ := Set.range (fun k : ℕ ↦ (k : ℝ) * δ)
  let Sneg : Set ℝ := Set.range (fun k : ℕ ↦ -((k : ℝ) * δ))
  have hbpos : BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Spos) := by
    refine hbdd_pos.mono (image_mono ?_)
    rintro _ ⟨k, rfl⟩; exact mul_nonneg (Nat.cast_nonneg k) hδ.le
  have hbneg : BddAbove ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Sneg) := by
    rcases hbdd_neg with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    dsimp only; rw [piterbargDriftProcess_neg]
    exact hM ⟨(k : ℝ) * δ, mul_nonneg (Nat.cast_nonneg k) hδ.le, rfl⟩
  rw [piterbargSup_union B 1 d (range_nonempty _) (range_nonempty _)
    (bddAbove_exp_image_iff.mpr (by rw [image_union]; exact hbpos.union hbneg)),
    piterbargSup_eq_exp_sSup B 1 d (range_nonempty _) hbpos,
    piterbargSup_eq_exp_sSup B 1 d (range_nonempty _) hbneg,
    ← Real.exp_monotone.map_max]
  congr 1; congr 1
  · congr 1; ext z; simp only [mem_image, mem_range, mem_univ, true_and, exists_exists_eq_and]
  · congr 1; ext z; simp only [mem_image, mem_range, mem_univ, true_and, exists_exists_eq_and]

/-- **Two-sided-to-one-sided discrete Piterbarg reduction at `α = 1`**: for
`IsTwoSidedFBM (1 / 2) B P`, `0 < δ`, and `0 < d`, expresses
`discretePiterbargConst B P 1 δ d Set.univ` via `discretePiterbargConst B P 1 δ d (Set.Ici 0)`
and the squared tail integral of `U_δ`. -/
theorem discretePiterbargConst_one_univ_eq_two_mul_sub
    (hB : IsTwoSidedFBM (1 / 2) B P) {δ : ℝ} (hδ : 0 < δ) {d : ℝ} (hd : 0 < d) :
    discretePiterbargConst B P 1 δ d Set.univ =
      2 * discretePiterbargConst B P 1 δ d (Set.Ici 0) - 1 -
        ∫ x in Set.Ioi (0 : ℝ), Real.exp x *
          (P.real {ω | x <
            sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)}) ^ 2 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hU_nn : ∀ᵐ ω ∂P, 0 ≤
      sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ) := by
    filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd,
      hB.eval_zero_ae_eq_zero (by norm_num)] with ω hbdd h0
    have hbdd_k : BddAbove
        ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ) := by
      rcases hbdd with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨k, _, rfl⟩
      exact hM ⟨(k : ℝ) * δ, mul_nonneg (Nat.cast_nonneg k) hδ.le, rfl⟩
    have hz : piterbargDriftProcess B 1 d ((0 : ℕ) * δ) ω = 0 := by
      rw [Nat.cast_zero, zero_mul, piterbargDriftProcess_zero B one_ne_zero d ω, h0, mul_zero]
    exact hz ▸ le_csSup hbdd_k ⟨0, mem_univ 0, rfl⟩
  rw [discretePiterbargConst_one_univ_eq hB hδ hd, discretePiterbargConst_one_Ici_eq hB hδ hd,
    integral_exp_max_indep_identDistrib hU_nn (indepFun_sSup_nat_grid_pos_neg hB hδ.le d)
      (identDistrib_sSup_nat_grid_pos_neg hB hδ.le d)
      (integrable_exp_sSup_nat_grid_one hB hδ.le hd)]

end BrownianPiterbargConstants

end Papers.arxiv_2209_13972
