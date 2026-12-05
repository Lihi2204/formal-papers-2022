module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Abdul Halim, Mohammad El Smaily,
   "Asymptotic regimes of an integro-difference equation with discontinuous kernel",
   arXiv:2207.12277 (v1), https://arxiv.org/abs/2207.12277. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12277.Convergence

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Intended-Domain Witnesses and Source Discrepancy Disproofs (`arXiv:2207.12277v1`)

This module constructs concrete discontinuous two-patch dispersal kernels, Beverton–Holt growth
nonlinearities, and discontinuous initial distributions on $\Omega = (-a, a)$ to verify:

1. **Benchmark definition sanity**: `twoPatchKernel` genuinely has a patch discontinuity yet
   satisfies `IsPiecewiseContinuousKernel`, while `bevertonHoltFn` satisfies `IsSublinearGrowth`
   and `IsBoundedRightContinuousNonneg` (and `IsBoundedContinuousNonneg` precisely when `b = 0`).
2. **Joint intended-domain non-vacuity**: all hypotheses of `proposition_principal_eigen`,
   `convergence_to_equil`, `r0_theorem`, `nonzero_equilibrium`, and `case_F_zero_pos` hold
   simultaneously on a genuine discontinuous two-patch IDE with nonlinear Beverton–Holt growth.
3. **Compiling source-errata disproofs**: formal counterexamples certifying every mathematical gap
   and mutually inconsistent hypothesis documented in `README.md#formalization-notes`.

## Main declarations

- **Benchmark objects & API**:
  `Papers.arxiv_2207_12277.twoPatchKernel`, `twoPatchKernel_def`, `twoPatchKernel_of_lt`,
  `twoPatchKernel_of_le`, `isPiecewiseContinuousKernel_twoPatchKernel`,
  `not_continuous_twoPatchKernel`, `twoPatchInit`, `twoPatchInit_def`, `twoPatchInit_of_lt`,
  `twoPatchInit_of_le`, `memPiecewiseContinuousL2_twoPatchInit`,
  `not_ae_eq_zero_twoPatchInit`, `bevertonHoltFn`, `bevertonHoltFn_def`, `bevertonHoltFn_of_lt`,
  `bevertonHoltFn_of_nonneg`, `bevertonHoltFn_zero`, `isBoundedContinuousNonneg_bevertonHoltFn`,
  `isBoundedRightContinuousNonneg_bevertonHoltFn`, `isSublinearGrowth_bevertonHoltFn`,
  `not_continuous_bevertonHoltFn_of_pos`.
- **Joint intended-domain witnesses**:
  `Papers.arxiv_2207_12277.witness_proposition_principal_eigen`,
  `Papers.arxiv_2207_12277.witness_convergence_to_equil`,
  `Papers.arxiv_2207_12277.witness_r0_theorem`,
  `Papers.arxiv_2207_12277.witness_nonzero_equilibrium`,
  `Papers.arxiv_2207_12277.witness_case_F_zero_pos`.
- **Errata disproofs**:
  `Papers.arxiv_2207_12277.erratum_1a_piecewise_continuity_gap`,
  `Papers.arxiv_2207_12277.erratum_1b_slice_measurability_missing`,
  `Papers.arxiv_2207_12277.erratum_2_no_two_sided_deriv_at_zero`,
  `Papers.arxiv_2207_12277.erratum_3_r0_theorem_hypotheses_inconsistent`,
  `Papers.arxiv_2207_12277.erratum_4_H2_continuity_incompatible_with_F0_pos`,
  `Papers.arxiv_2207_12277.erratum_pointwise_nonzero_u0_counterexample`.

## Source correspondence

- Validating `paper-Final.tex` hypotheses ,
  , , ,
  , , ,
  , and formalizing all counterexamples in
  `README.md#formalization-notes`.

## Formalization Notes

Disproofs for Errata 1a, 1b, 2, 3, 4, and Theorem 2's pointwise `u₀ ≢ 0` condition are proved
in Section 3 below and paired with their sharp repaired theorems in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_12277

open Filter MeasureTheory Set
open scoped ENNReal Topology Papers.arxiv_2207_12277

/-! ### 1. Concrete benchmark objects: two-patch kernel, initial profile, Beverton–Holt F -/

section BenchmarkObjects

/-- A piecewise constant two-patch dispersal kernel taking value `c₀` for `x < 0` and `c₁`
for `0 ≤ x`. -/
def twoPatchKernel (c₀ c₁ x _y : ℝ) : ℝ :=
  if x < 0 then c₀ else c₁

/-- Definitional unfolding of `twoPatchKernel`. -/
theorem twoPatchKernel_def (c₀ c₁ x y : ℝ) :
    twoPatchKernel c₀ c₁ x y = if x < 0 then c₀ else c₁ := rfl

@[simp]
theorem twoPatchKernel_of_lt {c₀ c₁ x y : ℝ} (hx : x < 0) :
    twoPatchKernel c₀ c₁ x y = c₀ := by
  rw [twoPatchKernel_def]
  split_ifs
  rfl

@[simp]
theorem twoPatchKernel_of_le {c₀ c₁ x y : ℝ} (hx : 0 ≤ x) :
    twoPatchKernel c₀ c₁ x y = c₁ := by
  rw [twoPatchKernel_def]
  split_ifs with h
  · exact absurd h (not_lt_of_ge hx)
  · rfl

/-- `twoPatchKernel c₀ c₁` satisfies `IsPiecewiseContinuousKernel a δ Λ` for every `0 < a`
whenever `δ < c₀ ≤ Λ` and `δ < c₁ ≤ Λ`. -/
theorem isPiecewiseContinuousKernel_twoPatchKernel {a c₀ c₁ δ Λ : ℝ} (ha : 0 < a)
    (hc₀_lo : δ < c₀) (hc₀_hi : c₀ ≤ Λ) (hc₁_lo : δ < c₁) (hc₁_hi : c₁ ≤ Λ) :
    IsPiecewiseContinuousKernel a δ Λ (twoPatchKernel c₀ c₁) := by
  refine ⟨?_, ?_, 1, ![0], fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · intro x _ y _
    rw [twoPatchKernel_def]
    split_ifs <;> exact ⟨‹_›, ‹_›⟩
  · intro x _
    by_cases hx : x < 0
    · rw [show twoPatchKernel c₀ c₁ x = fun _ ↦ c₀ from funext fun _ ↦ twoPatchKernel_of_lt hx]
      exact aestronglyMeasurable_const
    · push Not at hx
      rw [show twoPatchKernel c₀ c₁ x = fun _ ↦ c₁ from funext fun _ ↦ twoPatchKernel_of_le hx]
      exact aestronglyMeasurable_const
  · fin_cases i
    exact ⟨neg_lt_zero.mpr ha, ha⟩
  · fin_cases i
    · refine (continuousOn_const (c := c₀)).congr fun p hp ↦ ?_
      rw [partitionInterval_def] at hp
      have hp1 : p.1 < partitionEndpoint a ![0] (0 : Fin 1).castSucc.succ := hp.1.2
      rw [partitionEndpoint_castSucc_succ] at hp1
      exact twoPatchKernel_of_lt hp1
    · refine (continuousOn_const (c := c₁)).congr fun p hp ↦ ?_
      rw [partitionInterval_def] at hp
      have hp1 : partitionEndpoint a ![0] (0 : Fin 1).castSucc.succ < p.1 := hp.1.1
      rw [partitionEndpoint_castSucc_succ] at hp1
      exact twoPatchKernel_of_le hp1.le

/-- When `c₀ ≠ c₁`, `twoPatchKernel c₀ c₁` is genuinely discontinuous on `ℝ × ℝ`. -/
theorem not_continuous_twoPatchKernel {c₀ c₁ : ℝ} (hne : c₀ ≠ c₁) :
    ¬ Continuous (Function.uncurry (twoPatchKernel c₀ c₁)) := by
  intro hc
  have htend : Tendsto (fun t : ℝ ↦ twoPatchKernel c₀ c₁ t 0) (𝓝[<] 0)
      (𝓝 (twoPatchKernel c₀ c₁ 0 0)) := by
    have hcomp : Continuous fun t : ℝ ↦ Function.uncurry (twoPatchKernel c₀ c₁) (t, 0) :=
      hc.comp (continuous_id.prodMk continuous_const)
    simpa only [Function.uncurry_apply_pair] using
      hcomp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ ↦ c₀) (𝓝[<] (0 : ℝ)) (𝓝 c₁) := by
    have h1 : (fun t : ℝ ↦ twoPatchKernel c₀ c₁ t 0) =ᶠ[𝓝[<] 0] fun _ ↦ c₀ :=
      eventually_nhdsWithin_of_forall fun t ht ↦ twoPatchKernel_of_lt ht
    simpa only [twoPatchKernel_of_le le_rfl] using htend.congr' h1
  exact hne (tendsto_nhds_unique hconst tendsto_const_nhds).symm

/-- A discontinuous two-patch initial profile equal to `0` on `(-∞, 0)` and `1` on `[0, ∞)`. -/
def twoPatchInit (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1

/-- Definitional unfolding of `twoPatchInit`. -/
theorem twoPatchInit_def (x : ℝ) :
    twoPatchInit x = if x < 0 then 0 else 1 := rfl

@[simp]
theorem twoPatchInit_of_lt {x : ℝ} (hx : x < 0) : twoPatchInit x = 0 := by
  rw [twoPatchInit_def]
  split_ifs
  rfl

@[simp]
theorem twoPatchInit_of_le {x : ℝ} (hx : 0 ≤ x) : twoPatchInit x = 1 := by
  rw [twoPatchInit_def]
  split_ifs with h
  · exact absurd h (not_lt_of_ge hx)
  · rfl

/-- `twoPatchInit` takes nonnegative values everywhere. -/
theorem twoPatchInit_nonneg (x : ℝ) : 0 ≤ twoPatchInit x := by
  rw [twoPatchInit_def]
  split_ifs <;> norm_num

/-- `twoPatchInit` satisfies `MemPiecewiseContinuousL2 a` on `(-a, a)` for every `a : ℝ`. -/
theorem memPiecewiseContinuousL2_twoPatchInit {a : ℝ} :
    MemPiecewiseContinuousL2 a twoPatchInit := by
  refine ⟨MemLp.of_bound ?_ 1 (Eventually.of_forall fun x ↦ ?_), ⟨{0}, ?_⟩⟩
  · have hmeas : Measurable twoPatchInit :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact hmeas.aestronglyMeasurable
  · rw [twoPatchInit_def, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · intro x hx
    have hx_ne : x ≠ 0 := by simpa using hx.2
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_const (y := (0 : ℝ))).congr
        (Eventually.mono (isOpen_Iio.mem_nhds hlt) fun y hy ↦ (twoPatchInit_of_lt hy).symm)
    · refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_const (y := (1 : ℝ))).congr
        (Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun y hy ↦ (twoPatchInit_of_le hy.le).symm)

/-- For every `a > 0`, `twoPatchInit` is nonzero in `L²(omegaMeasure a)`. -/
theorem not_ae_eq_zero_twoPatchInit {a : ℝ} (ha : 0 < a) :
    ¬ twoPatchInit =ᵐ[omegaMeasure a] 0 := by
  intro hae
  have hsub : Set.Ioo 0 a ⊆ {x | ¬ twoPatchInit x = 0} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, twoPatchInit_of_le hx.1.le]
    exact one_ne_zero
  have hzero : omegaMeasure a (Set.Ioo 0 a) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  have hpos : 0 < omegaMeasure a (Set.Ioo 0 a) := by
    rw [omegaMeasure_def, Measure.restrict_apply' measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo_left (neg_lt_zero.mpr ha).le),
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
    exact ha
  exact hpos.ne' hzero

/-- Beverton–Holt nonlinearity with optional baseline immigration `b ≥ 0` and slope `r₀ > 0` at
`0⁺`: `0` on `(-∞, 0)` and `b + r₀ * x / (1 + x)` on `[0, ∞)`. -/
def bevertonHoltFn (b r₀ x : ℝ) : ℝ :=
  if x < 0 then 0 else b + r₀ * x / (1 + x)

/-- Definitional unfolding of `bevertonHoltFn`. -/
theorem bevertonHoltFn_def (b r₀ x : ℝ) :
    bevertonHoltFn b r₀ x = if x < 0 then 0 else b + r₀ * x / (1 + x) := rfl

@[simp]
theorem bevertonHoltFn_of_lt {b r₀ x : ℝ} (hx : x < 0) : bevertonHoltFn b r₀ x = 0 := by
  rw [bevertonHoltFn_def]
  split_ifs
  rfl

@[simp]
theorem bevertonHoltFn_of_nonneg {b r₀ x : ℝ} (hx : 0 ≤ x) :
    bevertonHoltFn b r₀ x = b + r₀ * x / (1 + x) := by
  rw [bevertonHoltFn_def]
  split_ifs with h
  · exact absurd h (not_lt_of_ge hx)
  · rfl

/-- Value of `bevertonHoltFn b r₀` at `0`. -/
theorem bevertonHoltFn_zero (b r₀ : ℝ) : bevertonHoltFn b r₀ 0 = b := by
  simp

/-- Uniform bounds `0 ≤ bevertonHoltFn b r₀ x ≤ b + r₀` when `0 ≤ b` and `0 ≤ r₀`. -/
theorem bevertonHoltFn_bounds {b r₀ : ℝ} (hb : 0 ≤ b) (hr₀ : 0 ≤ r₀) (x : ℝ) :
    0 ≤ bevertonHoltFn b r₀ x ∧ bevertonHoltFn b r₀ x ≤ b + r₀ := by
  rw [bevertonHoltFn_def]
  split_ifs with hx
  · exact ⟨le_rfl, add_nonneg hb hr₀⟩
  · push Not at hx
    have hden : 0 < 1 + x := by linarith
    have hdiv_nn : 0 ≤ r₀ * x / (1 + x) := div_nonneg (mul_nonneg hr₀ hx) hden.le
    have hdiv_le : r₀ * x / (1 + x) ≤ r₀ := by
      rw [div_le_iff₀ hden]
      nlinarith
    exact ⟨add_nonneg hb hdiv_nn, add_le_add_right hdiv_le b⟩

/-- `bevertonHoltFn b r₀` is continuous on `[0, ∞)`. -/
theorem continuousOn_bevertonHoltFn_Ici (b r₀ : ℝ) :
    ContinuousOn (bevertonHoltFn b r₀) (Set.Ici 0) := by
  have hrhs : ContinuousOn (fun x : ℝ ↦ b + r₀ * x / (1 + x)) (Set.Ici 0) :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add continuousOn_id) fun x hx ↦ by linarith [Set.mem_Ici.mp hx])
  exact hrhs.congr fun x hx ↦ bevertonHoltFn_of_nonneg hx

/-- When `b = 0`, `bevertonHoltFn 0 r₀` is globally continuous on `ℝ`. -/
theorem continuous_bevertonHoltFn_zero (r₀ : ℝ) : Continuous (bevertonHoltFn 0 r₀) := by
  have heq : bevertonHoltFn 0 r₀ =
      fun x ↦ if (0 : ℝ) ≤ x then 0 + r₀ * x / (1 + x) else 0 := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, bevertonHoltFn_of_lt (not_le.mp hx)]
  rw [heq]
  have h1 : ContinuousOn (fun x : ℝ ↦ 0 + r₀ * x / (1 + x)) {x : ℝ | 0 ≤ x} :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add continuousOn_id) fun x hx ↦ by linarith [show 0 ≤ x from hx])
  exact continuous_if_le continuous_const continuous_id h1 continuousOn_const fun x hx ↦ by
    rw [← hx]; simp

/-- When `0 ≤ r₀`, `bevertonHoltFn 0 r₀` satisfies `IsBoundedContinuousNonneg` with bound `r₀`. -/
theorem isBoundedContinuousNonneg_bevertonHoltFn {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    IsBoundedContinuousNonneg (bevertonHoltFn 0 r₀) r₀ :=
  ⟨continuous_bevertonHoltFn_zero r₀, fun x ↦ by
    simpa only [zero_add] using bevertonHoltFn_bounds le_rfl hr₀ x⟩

/-- When `0 ≤ b` and `0 ≤ r₀`, `bevertonHoltFn b r₀` satisfies
`IsBoundedRightContinuousNonneg` with bound `b + r₀`. -/
theorem isBoundedRightContinuousNonneg_bevertonHoltFn {b r₀ : ℝ} (hb : 0 ≤ b) (hr₀ : 0 ≤ r₀) :
    IsBoundedRightContinuousNonneg (bevertonHoltFn b r₀) (b + r₀) :=
  ⟨continuousOn_bevertonHoltFn_Ici b r₀, bevertonHoltFn_bounds hb hr₀⟩

/-- When `0 ≤ b` and `0 < r₀`, `bevertonHoltFn b r₀` satisfies `IsSublinearGrowth` with right
derivative `r₀` at `0`. -/
theorem isSublinearGrowth_bevertonHoltFn {b r₀ : ℝ} (hb : 0 ≤ b) (hr₀ : 0 < r₀) :
    IsSublinearGrowth (bevertonHoltFn b r₀) r₀ := by
  refine ⟨?_, fun x hx ↦ bevertonHoltFn_of_lt hx, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [bevertonHoltFn_of_nonneg hx, bevertonHoltFn_of_nonneg hy]
    have hx1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hy1 : 0 < 1 + y := by linarith [Set.mem_Ici.mp hy]
    have hfrac : x / (1 + x) < y / (1 + y) := by
      rw [div_lt_div_iff₀ hx1 hy1]
      linarith
    simp_rw [mul_div_assoc]
    linarith [mul_lt_mul_of_pos_left hfrac hr₀]
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x
      rw [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
    rw [hdiff]
    have hsl : (slope (bevertonHoltFn b r₀) 0) =ᶠ[𝓝[>] (0 : ℝ)] fun x ↦ r₀ / (1 + x) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      have h1x : 1 + x ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
      rw [slope_def_field, bevertonHoltFn_of_nonneg (Set.mem_Ioi.mp hx).le,
        bevertonHoltFn_zero]
      field_simp [hx0, h1x]
      ring
    have htend : Tendsto (fun x : ℝ ↦ r₀ / (1 + x)) (𝓝[>] 0) (𝓝 r₀) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ r₀ / (1 + x)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa only [add_zero, div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' hsl.symm
  · intro u v hv hvu
    have hu : 0 < u := hv.trans hvu
    rw [bevertonHoltFn_of_nonneg hu.le, bevertonHoltFn_of_nonneg hv.le]
    have hru : (b + r₀ * u / (1 + u)) / u = b / u + r₀ / (1 + u) := by
      field_simp [hu.ne', (by linarith : 1 + u ≠ 0)]
    have hrv : (b + r₀ * v / (1 + v)) / v = b / v + r₀ / (1 + v) := by
      field_simp [hv.ne', (by linarith : 1 + v ≠ 0)]
    rw [hru, hrv]
    have hb_le : b / u ≤ b / v := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · exact (div_lt_div_of_pos_left hb_pos hv hvu).le
    have hr_lt : r₀ / (1 + u) < r₀ / (1 + v) :=
      div_lt_div_of_pos_left hr₀ (by linarith) (by linarith)
    linarith

/-- When `0 < b`, `bevertonHoltFn b r₀` has a jump discontinuity at `0`, so
`¬ Continuous (bevertonHoltFn b r₀)`. -/
theorem not_continuous_bevertonHoltFn_of_pos {b : ℝ} (hb : 0 < b) (r₀ : ℝ) :
    ¬ Continuous (bevertonHoltFn b r₀) := by
  intro hc
  have htend : Tendsto (bevertonHoltFn b r₀) (𝓝[<] 0) (𝓝 (bevertonHoltFn b r₀ 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 b) := by
    have h1 : bevertonHoltFn b r₀ =ᶠ[𝓝[<] 0] fun _ ↦ 0 :=
      eventually_nhdsWithin_of_forall fun t ht ↦ bevertonHoltFn_of_lt ht
    simpa only [bevertonHoltFn_zero] using htend.congr' h1
  exact hb.ne' (tendsto_nhds_unique hconst tendsto_const_nhds)

end BenchmarkObjects

/-! ### 2. Joint intended-domain non-vacuity witnesses -/

section JointWitnesses

private lemma isPiecewiseContinuousKernel_twoPatch_small :
    IsPiecewiseContinuousKernel 1 (1 / 16) (1 / 4) (twoPatchKernel (1 / 8) (1 / 4)) :=
  isPiecewiseContinuousKernel_twoPatchKernel zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma isPiecewiseContinuousKernel_twoPatch_large :
    IsPiecewiseContinuousKernel 1 (1 / 2) 2 (twoPatchKernel 1 2) :=
  isPiecewiseContinuousKernel_twoPatchKernel zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma one_lt_gelfandRadius_twoPatch_large :
    1 < gelfandRadius (ideLinearOp 1 2 (1 / 2) 2 (twoPatchKernel 1 2) zero_lt_one
      isPiecewiseContinuousKernel_twoPatch_large) := by
  have hlow := lower_estimate_gelfandRadius_ideLinearOp (r₀ := 2) zero_lt_one (by norm_num)
    (by norm_num) isPiecewiseContinuousKernel_twoPatch_large
  linarith

/-- Concrete discontinuous two-patch kernel witness (`twoPatchKernel 1 2` on `(-1, 1)` with
`r₀ = 2`, `δ = 1 / 2`, `Λ = 2`) jointly realizing compactness, cone invariance, spectral-radius
lower bound, and a nonzero nonnegative principal eigenpair of `ideLinearOp`. -/
theorem witness_proposition_principal_eigen :
    let a : ℝ := 1
    let δ : ℝ := 1 / 2
    let Λ : ℝ := 2
    let r₀ : ℝ := 2
    let k := twoPatchKernel 1 2
    have ha : 0 < a := zero_lt_one
    have hk : IsPiecewiseContinuousKernel a δ Λ k :=
      isPiecewiseContinuousKernel_twoPatchKernel ha (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    (¬ Continuous (Function.uncurry k)) ∧
      (IsCompactOperator (ideLinearOp a r₀ δ Λ k ha hk) ∧
        Set.MapsTo (ideLinearOp a r₀ δ Λ k ha hk) (nonnegConeL2 a) (nonnegConeL2 a) ∧
        r₀ * δ * (2 * a) ≤ gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ∧
        0 < gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ∧
        ∃ φ₀ ∈ nonnegConeL2 a, φ₀ ≠ 0 ∧
          ideLinearOp a r₀ δ Λ k ha hk φ₀ =
            gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) • φ₀) :=
  ⟨not_continuous_twoPatchKernel (by norm_num),
    proposition_principal_eigen zero_lt_one (by norm_num) (by norm_num)
      isPiecewiseContinuousKernel_twoPatch_large⟩

/-- Joint non-vacuity witness for `convergence_to_equil` on the discontinuous two-patch kernel
`twoPatchKernel (1 / 8) (1 / 4)` on `(-1, 1)`, Beverton–Holt nonlinearity `bevertonHoltFn 0 2`
(`r₀ = 2 > 1`), and discontinuous initial profile `twoPatchInit` (`MemPiecewiseContinuousL2 1`)
with `gelfandRadius ≤ 1`. -/
theorem witness_convergence_to_equil :
    let a : ℝ := 1
    let δ : ℝ := 1 / 16
    let Λ : ℝ := 1 / 4
    let M : ℝ := 2
    let r₀ : ℝ := 2
    let k := twoPatchKernel (1 / 8) (1 / 4)
    let F := bevertonHoltFn 0 2
    let u₀ := twoPatchInit
    ∃ (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k),
      0 < δ ∧
      (¬ Continuous (Function.uncurry k)) ∧
      IsBoundedContinuousNonneg F M ∧
      IsGrowthNonlinearity F r₀ ∧
      F 0 = 0 ∧
      gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ≤ 1 ∧
      MemPiecewiseContinuousL2 a u₀ ∧
      ((MemPiecewiseContinuousL2 a 0 ∧ IsStationarySolution a k F 0 ∧
        ∀ w : ℝ → ℝ, MemPiecewiseContinuousL2 a w → IsStationarySolution a k F w →
          Set.EqOn w 0 (Set.Ioo (-a) a)) ∧
        ∃ hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a),
          Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀)) atTop (𝓝 0)) := by
  dsimp only
  have hk := isPiecewiseContinuousKernel_twoPatch_small
  have hF₂ : IsBoundedContinuousNonneg (bevertonHoltFn 0 2) 2 :=
    isBoundedContinuousNonneg_bevertonHoltFn (r₀ := 2) (by norm_num)
  have hF₃ : IsGrowthNonlinearity (bevertonHoltFn 0 2) 2 :=
    ⟨isSublinearGrowth_bevertonHoltFn (by norm_num) (by norm_num), by norm_num⟩
  have hlam : gelfandRadius (ideLinearOp 1 2 (1 / 16) (1 / 4) (twoPatchKernel (1 / 8) (1 / 4))
      zero_lt_one hk) ≤ 1 := by
    have hgr_norm : gelfandRadius _ ≤
        ‖ideLinearOp 1 2 (1 / 16) (1 / 4) (twoPatchKernel (1 / 8) (1 / 4)) zero_lt_one hk‖ :=
      gelfandRadius_le_norm _
    have hop_norm :
        ‖ideLinearOp 1 2 (1 / 16) (1 / 4) (twoPatchKernel (1 / 8) (1 / 4)) zero_lt_one hk‖ ≤
          ‖ideLinearKernelL2 1 2 (1 / 16) (1 / 4) (twoPatchKernel (1 / 8) (1 / 4))
            zero_lt_one hk‖ := by
      rw [ideLinearOp_def]
      exact norm_hilbertSchmidtIntegralCLM_apply_le _
    have hK_norm : ‖ideLinearKernelL2 1 2 (1 / 16) (1 / 4) (twoPatchKernel (1 / 8) (1 / 4))
        zero_lt_one hk‖ ≤ 1 := by
      let μ := (omegaMeasure 1).prod (omegaMeasure 1)
      have hK_coe := coeFn_ideLinearKernelL2 1 2 (1 / 16) (1 / 4)
        (twoPatchKernel (1 / 8) (1 / 4)) zero_lt_one hk
      have heLp : eLpNorm (ideLinearKernelL2 1 2 (1 / 16) (1 / 4)
          (twoPatchKernel (1 / 8) (1 / 4)) zero_lt_one hk : ℝ × ℝ → ℝ) 2 μ ≤
          μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (1 / 2) := by
        rw [eLpNorm_congr_ae hK_coe]
        refine eLpNorm_le_of_ae_bound
          ((aestronglyMeasurable_uncurry_of_isPiecewiseContinuousKernel zero_lt_one hk).const_mul 2)
          ?_
        have hae : ∀ᵐ q ∂μ, q.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (-1 : ℝ) 1 :=
          (Measure.quasiMeasurePreserving_fst.ae (mem_Ioo_ae_omegaMeasure 1)).and
            (Measure.quasiMeasurePreserving_snd.ae (mem_Ioo_ae_omegaMeasure 1))
        filter_upwards [hae] with q hq
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
        have hk_le : |twoPatchKernel (1 / 8) (1 / 4) q.1 q.2| ≤ 1 / 4 := by
          have hb := hk.1 q.1 hq.1 q.2 hq.2
          exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
        calc |(2 : ℝ)| * |twoPatchKernel (1 / 8) (1 / 4) q.1 q.2| ≤ 2 * (1 / 4) := by
              rw [show |(2 : ℝ)| = 2 by norm_num]
              exact mul_le_mul_of_nonneg_left hk_le (by norm_num)
          _ = 1 / 2 := by norm_num
      have hμ_univ : μ Set.univ = ENNReal.ofReal 4 := by
        simp only [μ, ← Set.univ_prod_univ, Measure.prod_prod, omegaMeasure_univ]
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      have htoReal : (eLpNorm (ideLinearKernelL2 1 2 (1 / 16) (1 / 4)
          (twoPatchKernel (1 / 8) (1 / 4)) zero_lt_one hk : ℝ × ℝ → ℝ) 2 μ).toReal ≤ 1 := by
        have hne_top : μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (1 / 2) ≠ ⊤ := by
          rw [hμ_univ]
          exact ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top
        calc (eLpNorm (ideLinearKernelL2 1 2 (1 / 16) (1 / 4)
            (twoPatchKernel (1 / 8) (1 / 4)) zero_lt_one hk : ℝ × ℝ → ℝ) 2 μ).toReal
            ≤ (μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (1 / 2)).toReal :=
              ENNReal.toReal_mono hne_top heLp
          _ = (μ Set.univ).toReal ^ (2 : ℝ)⁻¹ * (1 / 2 : ℝ) := by
              rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
                ENNReal.toReal_ofReal (by norm_num)]
          _ = (4 : ℝ) ^ (2 : ℝ)⁻¹ * (1 / 2 : ℝ) := by
              rw [hμ_univ, ENNReal.toReal_ofReal (by norm_num)]
          _ = 1 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
      rwa [Lp.norm_def]
    exact hgr_norm.trans (hop_norm.trans hK_norm)
  exact ⟨zero_lt_one, hk, by norm_num, not_continuous_twoPatchKernel (by norm_num), hF₂, hF₃,
    bevertonHoltFn_zero 0 2, hlam, memPiecewiseContinuousL2_twoPatchInit,
    convergence_to_equil zero_lt_one (by norm_num) hk hF₂ hF₃ (bevertonHoltFn_zero 0 2) hlam
      memPiecewiseContinuousL2_twoPatchInit⟩

/-- Joint non-vacuity witness for `r0_theorem` on the discontinuous two-patch kernel
`twoPatchKernel (1 / 8) (1 / 4)` with sub-unit integral bound (`≤ 1`), Beverton–Holt nonlinearity
`bevertonHoltFn 0 (1 / 2)` (`r₀ = 1 / 2 ≤ 1`), and discontinuous initial profile `twoPatchInit`. -/
theorem witness_r0_theorem :
    let a : ℝ := 1
    let δ : ℝ := 1 / 16
    let Λ : ℝ := 1 / 4
    let M : ℝ := 1 / 2
    let r₀ : ℝ := 1 / 2
    let k := twoPatchKernel (1 / 8) (1 / 4)
    let F := bevertonHoltFn 0 (1 / 2)
    let u₀ := twoPatchInit
    0 < a ∧
      IsPiecewiseContinuousKernel a δ Λ k ∧
      0 < δ ∧
      (¬ Continuous (Function.uncurry k)) ∧
      IsBoundedContinuousNonneg F M ∧
      IsSublinearGrowth F r₀ ∧
      (∀ x ∈ Set.Ioo (-a) a, ∫ y, k x y ∂(omegaMeasure a) ≤ 1) ∧
      F 0 = 0 ∧
      r₀ ≤ 1 ∧
      MemPiecewiseContinuousL2 a u₀ ∧
      ((MemPiecewiseContinuousL2 a 0 ∧ IsStationarySolution a k F 0 ∧
        ∀ w : ℝ → ℝ, MemPiecewiseContinuousL2 a w → IsStationarySolution a k F w →
          Set.EqOn w 0 (Set.Ioo (-a) a)) ∧
        ∃ hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a),
          Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀)) atTop (𝓝 0)) := by
  dsimp only
  have hk := isPiecewiseContinuousKernel_twoPatch_small
  have hF₂ : IsBoundedContinuousNonneg (bevertonHoltFn 0 (1 / 2)) (1 / 2) :=
    isBoundedContinuousNonneg_bevertonHoltFn (r₀ := 1 / 2) (by norm_num)
  have hF₃ : IsSublinearGrowth (bevertonHoltFn 0 (1 / 2)) (1 / 2) :=
    isSublinearGrowth_bevertonHoltFn (by norm_num) (by norm_num)
  have hmort : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      ∫ y, twoPatchKernel (1 / 8) (1 / 4) x y ∂(omegaMeasure 1) ≤ 1 := fun x hx ↦ by
    have hk_int : Integrable (twoPatchKernel (1 / 8) (1 / 4) x) (omegaMeasure 1) :=
      Integrable.of_bound (hk.2.1 x hx) (1 / 4) ((mem_Ioo_ae_omegaMeasure 1).mono fun y hy ↦ by
        have hb := hk.1 x hx y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hb.1])]
        exact hb.2)
    calc ∫ y, twoPatchKernel (1 / 8) (1 / 4) x y ∂(omegaMeasure 1)
        ≤ ∫ _ : ℝ, (1 / 4 : ℝ) ∂(omegaMeasure 1) :=
          integral_mono_ae hk_int (integrable_const (1 / 4))
            ((mem_Ioo_ae_omegaMeasure 1).mono fun y hy ↦ (hk.1 x hx y hy).2)
      _ = 2 * 1 * (1 / 4) := by
          rw [integral_const, smul_eq_mul, omegaMeasure_real_univ zero_le_one]
      _ ≤ 1 := by norm_num
  exact ⟨zero_lt_one, hk, by norm_num, not_continuous_twoPatchKernel (by norm_num), hF₂, hF₃,
    hmort, bevertonHoltFn_zero 0 (1 / 2), by norm_num, memPiecewiseContinuousL2_twoPatchInit,
    r0_theorem zero_lt_one (by norm_num) hk hF₂ hF₃ hmort (bevertonHoltFn_zero 0 (1 / 2))
      (by norm_num) memPiecewiseContinuousL2_twoPatchInit⟩

/-- Joint non-vacuity witness for `nonzero_equilibrium` on the discontinuous two-patch kernel
`twoPatchKernel 1 2` with `1 < gelfandRadius`, Beverton–Holt nonlinearity `bevertonHoltFn 0 2`
(`F 0 = 0`), and discontinuous initial profile `twoPatchInit` nonzero in `L²(omegaMeasure 1)`. -/
theorem witness_nonzero_equilibrium :
    let a : ℝ := 1
    let δ : ℝ := 1 / 2
    let Λ : ℝ := 2
    let M : ℝ := 2
    let r₀ : ℝ := 2
    let k := twoPatchKernel 1 2
    let F := bevertonHoltFn 0 2
    let u₀ := twoPatchInit
    ∃ (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k),
      0 < δ ∧
      (¬ Continuous (Function.uncurry k)) ∧
      IsBoundedContinuousNonneg F M ∧
      IsGrowthNonlinearity F r₀ ∧
      F 0 = 0 ∧
      MemPiecewiseContinuousL2 a u₀ ∧
      (∀ x ∈ Set.Ioo (-a) a, 0 ≤ u₀ x) ∧
      (¬ u₀ =ᵐ[omegaMeasure a] 0) ∧
      1 < gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ∧
      ∃ (w : ℝ → ℝ) (hw_mem : MemLp w 2 (omegaMeasure a))
        (hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a)),
        MemPiecewiseContinuousL2 a w ∧
        IsStationarySolution a k F w ∧
        (∀ x ∈ Set.Ioo (-a) a, 0 < w x) ∧
        (∀ v : ℝ → ℝ, IsStationarySolution a k F v → (∃ x ∈ Set.Ioo (-a) a, v x ≠ 0) →
          Set.EqOn v w (Set.Ioo (-a) a)) ∧
        Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀))
          atTop (𝓝 (hw_mem.toLp w)) := by
  dsimp only
  have hk := isPiecewiseContinuousKernel_twoPatch_large
  have hF₂ : IsBoundedContinuousNonneg (bevertonHoltFn 0 2) 2 :=
    isBoundedContinuousNonneg_bevertonHoltFn (r₀ := 2) (by norm_num)
  have hF₃ : IsGrowthNonlinearity (bevertonHoltFn 0 2) 2 :=
    ⟨isSublinearGrowth_bevertonHoltFn (by norm_num) (by norm_num), by norm_num⟩
  have hu₀_nn : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ twoPatchInit x := fun x _ ↦ twoPatchInit_nonneg x
  exact ⟨zero_lt_one, hk, by norm_num, not_continuous_twoPatchKernel (by norm_num), hF₂, hF₃,
    bevertonHoltFn_zero 0 2, memPiecewiseContinuousL2_twoPatchInit, hu₀_nn,
    not_ae_eq_zero_twoPatchInit zero_lt_one, one_lt_gelfandRadius_twoPatch_large,
    nonzero_equilibrium zero_lt_one (by norm_num) hk hF₂ hF₃ (bevertonHoltFn_zero 0 2)
      memPiecewiseContinuousL2_twoPatchInit hu₀_nn (not_ae_eq_zero_twoPatchInit zero_lt_one)
      one_lt_gelfandRadius_twoPatch_large⟩

/-- Joint non-vacuity witness for `case_F_zero_pos` on the discontinuous two-patch kernel
`twoPatchKernel (1 / 8) (1 / 4)`, Beverton–Holt nonlinearity `bevertonHoltFn 1 2` (`F 0 = 1 > 0`,
so `¬ Continuous F` at `0`), and discontinuous initial profile `twoPatchInit`. -/
theorem witness_case_F_zero_pos :
    let a : ℝ := 1
    let δ : ℝ := 1 / 16
    let Λ : ℝ := 1 / 4
    let M : ℝ := 3
    let r₀ : ℝ := 2
    let k := twoPatchKernel (1 / 8) (1 / 4)
    let F := bevertonHoltFn 1 2
    let u₀ := twoPatchInit
    0 < a ∧
      IsPiecewiseContinuousKernel a δ Λ k ∧
      0 < δ ∧
      (¬ Continuous (Function.uncurry k)) ∧
      (¬ Continuous F) ∧
      IsBoundedRightContinuousNonneg F M ∧
      IsGrowthNonlinearity F r₀ ∧
      0 < F 0 ∧
      MemPiecewiseContinuousL2 a u₀ ∧
      ∃ (w : ℝ → ℝ) (hw_mem : MemLp w 2 (omegaMeasure a))
        (hu_mem : ∀ n : ℕ, MemLp ((ideOp a k F)^[n] u₀) 2 (omegaMeasure a)),
        MemPiecewiseContinuousL2 a w ∧
        IsStationarySolution a k F w ∧
        (∀ x ∈ Set.Ioo (-a) a, 0 < w x) ∧
        (∀ v : ℝ → ℝ, IsStationarySolution a k F v → Set.EqOn v w (Set.Ioo (-a) a)) ∧
        Tendsto (fun n ↦ (hu_mem n).toLp ((ideOp a k F)^[n] u₀))
          atTop (𝓝 (hw_mem.toLp w)) := by
  dsimp only
  have hk := isPiecewiseContinuousKernel_twoPatch_small
  have hF₂ : IsBoundedRightContinuousNonneg (bevertonHoltFn 1 2) 3 := by
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
      isBoundedRightContinuousNonneg_bevertonHoltFn (b := 1) (r₀ := 2) (by norm_num) (by norm_num)
  have hF₃ : IsGrowthNonlinearity (bevertonHoltFn 1 2) 2 :=
    ⟨isSublinearGrowth_bevertonHoltFn (by norm_num) (by norm_num), by norm_num⟩
  have hF0 : 0 < bevertonHoltFn 1 2 0 := by rw [bevertonHoltFn_zero]; norm_num
  exact ⟨zero_lt_one, hk, by norm_num, not_continuous_twoPatchKernel (by norm_num),
    not_continuous_bevertonHoltFn_of_pos (by norm_num) 2, hF₂, hF₃, hF0,
    memPiecewiseContinuousL2_twoPatchInit,
    case_F_zero_pos zero_lt_one (by norm_num) hk hF₂ hF₃ hF0
      memPiecewiseContinuousL2_twoPatchInit⟩

end JointWitnesses

/-! ### 3. Compiling source-errata disproofs -/

section ErrataDisproofs

private def ratDiffSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv :=
    ⟨fun x ↦ ⟨0, by simp⟩,
     fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩,
     fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩⟩

private def vitaliRep (c : Quotient ratDiffSetoid) : ℝ :=
  Quotient.out c - (⌊Quotient.out c⌋ : ℝ)

private def vitaliSet : Set ℝ :=
  Set.range vitaliRep

private theorem vitaliSet_subset_Ico : vitaliSet ⊆ Set.Ico 0 1 := by
  rintro _ ⟨c, rfl⟩
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

private theorem mk_vitaliRep (c : Quotient ratDiffSetoid) :
    Quotient.mk ratDiffSetoid (vitaliRep c) = c := by
  have hrel : ratDiffSetoid.r (vitaliRep c) (Quotient.out c) :=
    ⟨-(⌊Quotient.out c⌋ : ℚ), by simp [vitaliRep]⟩
  exact (Quotient.sound hrel).trans (Quotient.out_eq c)

private theorem pairwise_disjoint_translate_vitaliSet :
    Pairwise fun q₁ q₂ : ℚ ↦
      Disjoint ((· + (q₁ : ℝ)) '' vitaliSet) ((· + (q₂ : ℝ)) '' vitaliSet) := by
  intro q₁ q₂ hne
  rw [Set.disjoint_left]
  rintro z ⟨_, ⟨c₁, rfl⟩, rfl⟩ ⟨_, ⟨c₂, rfl⟩, hz⟩
  have hrel : ratDiffSetoid.r (vitaliRep c₁) (vitaliRep c₂) :=
    ⟨q₂ - q₁, by push_cast; linarith⟩
  have hc : c₁ = c₂ := by
    rw [← mk_vitaliRep c₁, ← mk_vitaliRep c₂]
    exact Quotient.sound hrel
  subst hc
  have hcast : (q₁ : ℝ) = (q₂ : ℝ) := by linarith
  exact hne (Rat.cast_inj.mp hcast)

private theorem Ico_subset_iUnion_translate_vitaliSet :
    Set.Ico (0 : ℝ) 1 ⊆ ⋃ q : ℚ, (· + (q : ℝ)) '' vitaliSet := by
  intro x _
  let c := Quotient.mk ratDiffSetoid x
  have hrel : ratDiffSetoid.r x (vitaliRep c) :=
    Quotient.exact (mk_vitaliRep c).symm
  rcases hrel with ⟨q, hq⟩
  refine Set.mem_iUnion.mpr ⟨q, vitaliRep c, ⟨c, rfl⟩, ?_⟩
  linarith

private theorem not_nullMeasurableSet_vitaliSet : ¬ NullMeasurableSet vitaliSet volume := by
  intro hnull
  let S : ℚ → Set ℝ := fun q ↦ (· + (q : ℝ)) '' vitaliSet
  have hS_pre : ∀ q : ℚ, S q = (fun x : ℝ ↦ x + (-q : ℝ)) ⁻¹' vitaliSet := fun q ↦ by
    ext y
    simp only [S, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨y + (-q : ℝ), hy, by ring⟩
  have hS_vol : ∀ q : ℚ, volume (S q) = volume vitaliSet := fun q ↦ by
    rw [hS_pre q]
    exact measure_preimage_add_right volume (-q : ℝ) vitaliSet
  by_cases h0 : volume vitaliSet = 0
  · have hU0 : volume (⋃ q : ℚ, S q) = 0 :=
      measure_iUnion_null fun q ↦ (hS_vol q).trans h0
    have hIco0 : volume (Set.Ico (0 : ℝ) 1) = 0 :=
      measure_mono_null Ico_subset_iUnion_translate_vitaliSet hU0
    simp at hIco0
  · have htop : volume vitaliSet ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp) (measure_mono vitaliSet_subset_Ico)
    have hpos : 0 < (volume vitaliSet).toReal := ENNReal.toReal_pos h0 htop
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (volume vitaliSet).toReal)
    have hn_pos : 0 < n := by
      have : (0 : ℝ) < n := (div_pos (by norm_num) hpos).trans hn
      exact_mod_cast this
    have hlt : ENNReal.ofReal 2 < (n : ℝ≥0∞) * volume vitaliSet := by
      have h2 : 2 < (n : ℝ) * (volume vitaliSet).toReal := (div_lt_iff₀ hpos).mp hn
      calc ENNReal.ofReal 2 < ENNReal.ofReal ((n : ℝ) * (volume vitaliSet).toReal) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2
        _ = (n : ℝ≥0∞) * volume vitaliSet := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
              ENNReal.ofReal_toReal htop]
    let q : Fin n → ℚ := fun k ↦ (k.1 : ℚ) / (n : ℚ)
    have hq_inj : Function.Injective q := fun k₁ k₂ hk ↦ by
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hval : (k₁.1 : ℚ) = (k₂.1 : ℚ) := (div_left_inj₀ hn0).mp hk
      exact Fin.ext (Nat.cast_inj.mp hval)
    have hS_null : ∀ k : Fin n, NullMeasurableSet (S (q k)) volume := fun k ↦ by
      rw [hS_pre (q k)]
      exact hnull.preimage (measurePreserving_add_right volume (-q k : ℝ)).quasiMeasurePreserving
    have hS_disj : Pairwise (fun k₁ k₂ : Fin n ↦ AEDisjoint volume (S (q k₁)) (S (q k₂))) :=
      fun k₁ k₂ hk ↦ (pairwise_disjoint_translate_vitaliSet (hq_inj.ne hk)).aedisjoint
    have hU_sub : (⋃ k : Fin n, S (q k)) ⊆ Set.Ico (0 : ℝ) 2 := by
      rintro z hz
      rcases Set.mem_iUnion.mp hz with ⟨k, y, hy, rfl⟩
      have hy' := vitaliSet_subset_Ico hy
      have hqk_nn : 0 ≤ (q k : ℝ) := by
        dsimp [q]
        positivity
      have hqk_lt : (q k : ℝ) < 1 := by
        dsimp [q]
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
          div_lt_one (by exact_mod_cast hn_pos)]
        exact_mod_cast k.2
      exact ⟨add_nonneg hy'.1 hqk_nn, by linarith [hy'.2]⟩
    have hU_eq : volume (⋃ k : Fin n, S (q k)) = (n : ℝ≥0∞) * volume vitaliSet := by
      rw [measure_iUnion₀ hS_disj hS_null, tsum_fintype]
      simp [hS_vol]
    have hU_le : volume (⋃ k : Fin n, S (q k)) ≤ ENNReal.ofReal 2 := by
      calc volume (⋃ k : Fin n, S (q k)) ≤ volume (Set.Ico (0 : ℝ) 2) := measure_mono hU_sub
        _ = ENNReal.ofReal 2 := by rw [Real.volume_Ico]; norm_num
    exact hlt.not_ge (hU_eq ▸ hU_le)

private theorem not_aestronglyMeasurable_vitali_slice {a : ℝ} (ha : 1 ≤ a) {f : ℝ → ℝ}
    (hf : ∀ y, y ∈ vitaliSet ↔ f y = 2) :
    ¬ AEStronglyMeasurable f (omegaMeasure a) := by
  intro hm
  have hpre : f ⁻¹' {(2 : ℝ)} = vitaliSet := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (hf y).symm
  have hnull_res : NullMeasurableSet vitaliSet
      (volume.restrict (Set.Ioo (-a) a)) := by
    rw [← omegaMeasure_def, ← hpre]
    exact hm.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 2)
  have hnull_inter : NullMeasurableSet (vitaliSet ∩ Set.Ioo (-a) a) volume :=
    (nullMeasurableSet_restrict measurableSet_Ioo.nullMeasurableSet).mp hnull_res
  have hsub : vitaliSet ⊆ Set.Ioo (-a) a := fun y hy ↦ by
    have hy' := vitaliSet_subset_Ico hy
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  rw [Set.inter_eq_self_of_subset_left hsub] at hnull_inter
  exact not_nullMeasurableSet_vitaliSet hnull_inter

/-- Counterexample showing that requiring `k` to be continuous only on
`partitionInterval a pts i ×ˢ partitionInterval a pts j` for `1 ≤ i.val` and `1 ≤ j.val` (omitting
`i = 0` and `j = 0`) allows bounded kernels on `(-2, 2)^2` with `pts = ![1]` that are constant on
`(1, 2)^2` yet discontinuous on `(-2, 1)^2`, non-measurable on every `x ∈ (-2, 1)` slice, and not
piecewise continuous (`¬ IsPiecewiseContinuousKernel`). -/
theorem erratum_1a_piecewise_continuity_gap :
    let a : ℝ := 2
    let δ : ℝ := 1 / 2
    let Λ : ℝ := 2
    let pts : Fin 1 → ℝ := ![1]
    ∃ k : ℝ → ℝ → ℝ,
      (∀ x ∈ Set.Ioo (-a) a, ∀ y ∈ Set.Ioo (-a) a, δ < k x y ∧ k x y ≤ Λ) ∧
      (∀ i j : Fin 2, 1 ≤ i.val → 1 ≤ j.val →
        ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
          (partitionInterval a pts i ×ˢ partitionInterval a pts j)) ∧
      (¬ ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
        (partitionInterval a pts 0 ×ˢ partitionInterval a pts 0)) ∧
      (∀ x ∈ Set.Ioo (-a) 1, ¬ AEStronglyMeasurable (k x) (omegaMeasure a)) ∧
      ¬ IsPiecewiseContinuousKernel a δ Λ k := by
  classical
  intro a δ Λ pts
  let k : ℝ → ℝ → ℝ := fun x y ↦
    if 1 < x ∧ 1 < y then 1 else if y ∈ vitaliSet then 2 else 1
  have hk_slice : ∀ x < 1, ∀ y, y ∈ vitaliSet ↔ k x y = 2 := fun x hx y ↦ by
    have hnot : ¬ (1 < x ∧ 1 < y) := fun h ↦ hx.not_gt h.1
    by_cases hy : y ∈ vitaliSet
    · simp only [k, hnot, hy, ↓reduceIte]
    · simp only [k, hnot, hy, ↓reduceIte]
      norm_num
  refine ⟨k, fun x _ y _ ↦ ?_, fun i j hi hj ↦ ?_, ?_, fun x hx ↦ ?_, fun hk ↦ ?_⟩
  · dsimp [k]
    split_ifs <;> norm_num [δ, Λ]
  · fin_cases i
    · simp at hi
    · fin_cases j
      · simp at hj
      · refine (continuousOn_const (c := (1 : ℝ))).congr fun p hp ↦ ?_
        rw [partitionInterval_def] at hp
        have hp1 : partitionEndpoint a pts (0 : Fin 1).castSucc.succ < p.1 := hp.1.1
        have hp2 : partitionEndpoint a pts (0 : Fin 1).castSucc.succ < p.2 := hp.2.1
        rw [partitionEndpoint_castSucc_succ] at hp1 hp2
        have h1p1 : 1 < p.1 := by simpa [pts] using hp1
        have h1p2 : 1 < p.2 := by simpa [pts] using hp2
        have hp' : 1 < p.1 ∧ 1 < p.2 := ⟨h1p1, h1p2⟩
        simp only [k, hp', and_self, ↓reduceIte]
  · intro hcont
    have h0_end : partitionEndpoint a pts (0 : Fin 2).castSucc = -2 := by simp [a]
    have h1_end : partitionEndpoint a pts (0 : Fin 2).succ = 1 :=
      partitionEndpoint_castSucc_succ a pts 0
    have h0 : (0 : ℝ) ∈ partitionInterval a pts 0 := by
      rw [partitionInterval_def, h0_end, h1_end, Set.mem_Ioo]
      norm_num
    have hslice_cont : ContinuousOn (k 0) (partitionInterval a pts 0) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨h0, hy⟩
    have hslice_meas : AEStronglyMeasurable (k 0) (volume.restrict (partitionInterval a pts 0)) :=
      hslice_cont.aestronglyMeasurable (isOpen_partitionInterval a pts 0).measurableSet
    have hpre : k 0 ⁻¹' {(2 : ℝ)} = vitaliSet := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (hk_slice 0 (by norm_num) y).symm
    have hnull_res : NullMeasurableSet vitaliSet
        (volume.restrict (partitionInterval a pts 0)) := by
      rw [← hpre]
      exact hslice_meas.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 2)
    have hnull_inter : NullMeasurableSet
        (vitaliSet ∩ partitionInterval a pts 0) volume :=
      (nullMeasurableSet_restrict
        (isOpen_partitionInterval a pts 0).measurableSet.nullMeasurableSet).mp hnull_res
    have hsub : vitaliSet ⊆ partitionInterval a pts 0 := fun y hy ↦ by
      have hy' := vitaliSet_subset_Ico hy
      rw [partitionInterval_def, h0_end, h1_end, Set.mem_Ioo]
      exact ⟨by linarith [hy'.1], hy'.2⟩
    rw [Set.inter_eq_self_of_subset_left hsub] at hnull_inter
    exact not_nullMeasurableSet_vitaliSet hnull_inter
  · exact not_aestronglyMeasurable_vitali_slice (a := a) (by norm_num [a]) (hk_slice x hx.2)
  · exact not_aestronglyMeasurable_vitali_slice (a := a) (by norm_num [a])
      (hk_slice 0 (by norm_num)) (hk.2.1 0 (by norm_num [a]))

/-- Counterexample showing that even when `k` is bounded in `(δ, Λ]` on `(-1, 1)^2` and
continuous on every open rectangle `partitionInterval a pts i ×ˢ partitionInterval a pts j` for
all `i, j : Fin 2`, omitting slice measurability along the partition boundary `x = 0` allows
`k 0` to fail `AEStronglyMeasurable (k 0) (omegaMeasure 1)` (and `IsPiecewiseContinuousKernel`).
-/
theorem erratum_1b_slice_measurability_missing :
    let a : ℝ := 1
    let δ : ℝ := 1 / 2
    let Λ : ℝ := 2
    let pts : Fin 1 → ℝ := ![0]
    ∃ k : ℝ → ℝ → ℝ,
      (∀ x ∈ Set.Ioo (-a) a, ∀ y ∈ Set.Ioo (-a) a, δ < k x y ∧ k x y ≤ Λ) ∧
      (∀ i j : Fin 2, ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
        (partitionInterval a pts i ×ˢ partitionInterval a pts j)) ∧
      ¬ AEStronglyMeasurable (k 0) (omegaMeasure a) ∧
      ¬ IsPiecewiseContinuousKernel a δ Λ k := by
  classical
  intro a δ Λ pts
  let k : ℝ → ℝ → ℝ := fun x y ↦
    if x = 0 then (if y ∈ vitaliSet then 2 else 1) else 1
  have hk0 : ∀ y, y ∈ vitaliSet ↔ k 0 y = 2 := fun y ↦ by
    by_cases hy : y ∈ vitaliSet
    · simp only [k, hy, ↓reduceIte]
    · simp only [k, hy, ↓reduceIte]
      norm_num
  refine ⟨k, fun x _ y _ ↦ ?_, fun i j ↦ ?_, ?_, fun hk ↦ ?_⟩
  · dsimp [k]
    split_ifs <;> norm_num [δ, Λ]
  · refine (continuousOn_const (c := (1 : ℝ))).congr fun p hp ↦ ?_
    have hpx : p.1 ≠ 0 := by
      rw [partitionInterval_def] at hp
      fin_cases i
      · have hp1 : p.1 < partitionEndpoint a pts (0 : Fin 1).castSucc.succ := hp.1.2
        rw [partitionEndpoint_castSucc_succ] at hp1
        exact ne_of_lt (by simpa [pts] using hp1)
      · have hp1 : partitionEndpoint a pts (0 : Fin 1).castSucc.succ < p.1 := hp.1.1
        rw [partitionEndpoint_castSucc_succ] at hp1
        exact ne_of_gt (by simpa [pts] using hp1)
    simp only [k, hpx, ↓reduceIte]
  · exact not_aestronglyMeasurable_vitali_slice (a := a) le_rfl hk0
  · exact not_aestronglyMeasurable_vitali_slice (a := a) le_rfl hk0 (hk.2.1 0 (by norm_num [a]))

/-- Any function `F : ℝ → ℝ` vanishing on `(-∞, 0)` cannot have a two-sided derivative `r₀ > 1`
at `0` (`¬ HasDerivAt F r₀ 0`). -/
theorem erratum_2_no_two_sided_deriv_at_zero {F : ℝ → ℝ} {r₀ : ℝ}
    (hneg : ∀ x < 0, F x = 0) (hr₀ : 1 < r₀) : ¬ HasDerivAt F r₀ 0 := by
  intro hderiv
  have hF0 : F 0 = 0 := by
    have htend : Tendsto F (𝓝[<] 0) (𝓝 (F 0)) :=
      hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 (F 0)) :=
      htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ hneg t ht)
    exact (tendsto_nhds_unique hconst tendsto_const_nhds)
  have hslope : Tendsto (fun t : ℝ ↦ (F t - F 0) / t) (𝓝[<] 0) (𝓝 r₀) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun x hx ↦ ne_of_lt (Set.mem_Iio.mp hx))
    change Tendsto (fun t : ℝ ↦ slope F 0 t) (𝓝[<] 0) (𝓝 r₀) at hs
    simpa [slope_def_field] using hs
  have hzero : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 r₀) :=
    hslope.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [hneg t ht, hF0])
  have hr0 : r₀ = 0 := tendsto_nhds_unique hzero tendsto_const_nhds
  linarith

/-- No function `F : ℝ → ℝ` can satisfy both `IsGrowthNonlinearity F r₀` (which requires `1 < r₀`)
and `r₀ ≤ 1`. -/
theorem erratum_3_r0_theorem_hypotheses_inconsistent {F : ℝ → ℝ} {r₀ : ℝ}
    (hF₃ : IsGrowthNonlinearity F r₀) (hr₀ : r₀ ≤ 1) : False :=
  hr₀.not_gt hF₃.2

/-- Global continuity (`IsBoundedContinuousNonneg F M`) together with vanishing on `(-∞, 0)`
(`IsGrowthNonlinearity F r₀`) forces `F 0 = 0`, contradicting `0 < F 0`. -/
theorem erratum_4_H2_continuity_incompatible_with_F0_pos {F : ℝ → ℝ} {M r₀ : ℝ}
    (hF₂ : IsBoundedContinuousNonneg F M) (hF₃ : IsGrowthNonlinearity F r₀) (hF0 : 0 < F 0) :
    False := by
  have htend : Tendsto F (𝓝[<] 0) (𝓝 (F 0)) :=
    hF₂.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] (0 : ℝ)) (𝓝 (F 0)) :=
    htend.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ hF₃.1.2.1 t ht)
  have heq0 : F 0 = 0 := tendsto_nhds_unique hconst tendsto_const_nhds
  linarith

/-- On `(-1, 1)` with `twoPatchKernel 1 2` and `bevertonHoltFn 0 2` (satisfying
`IsPiecewiseContinuousKernel`, `IsBoundedContinuousNonneg`, `IsGrowthNonlinearity`, `F 0 = 0`, and
`1 < gelfandRadius`), the spike `u₀ x = if x = 0 then 1 else 0` belongs to
`MemPiecewiseContinuousL2 1 u₀`, is nonnegative and pointwise nonzero (`u₀ 0 = 1`), yet
`u₀ =ᵐ[omegaMeasure 1] 0` so `(ideOp 1 k F)^[n + 1] u₀ = 0` for all `n`. -/
theorem erratum_pointwise_nonzero_u0_counterexample :
    let a : ℝ := 1
    let δ : ℝ := 1 / 2
    let Λ : ℝ := 2
    let M : ℝ := 2
    let r₀ : ℝ := 2
    let k := twoPatchKernel 1 2
    let F := bevertonHoltFn 0 2
    let u₀ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    ∃ (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k),
      0 < δ ∧
      IsBoundedContinuousNonneg F M ∧
      IsGrowthNonlinearity F r₀ ∧
      F 0 = 0 ∧
      1 < gelfandRadius (ideLinearOp a r₀ δ Λ k ha hk) ∧
      MemPiecewiseContinuousL2 a u₀ ∧
      (∀ x ∈ Set.Ioo (-a) a, 0 ≤ u₀ x) ∧
      (∃ x ∈ Set.Ioo (-a) a, u₀ x ≠ 0) ∧
      (u₀ =ᵐ[omegaMeasure a] 0) ∧
      (∀ n : ℕ, ∀ x : ℝ, (ideOp a k F)^[n + 1] u₀ x = 0) := by
  classical
  dsimp only
  let u₀ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hzero_pt : omegaMeasure 1 {(0 : ℝ)} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton (0 : ℝ)))
  have hu₀_ae : u₀ =ᵐ[omegaMeasure 1] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hzero_pt
    by_contra hx0
    have hne : x ≠ 0 := hx0
    exact hx (by simp [u₀, hne])
  have hu₀_memLp : MemLp u₀ 2 (omegaMeasure 1) :=
    (MemLp.zero (p := 2) (μ := omegaMeasure 1)).ae_eq hu₀_ae.symm
  have hu₀_pc : IsPiecewiseContinuousOn (Set.Ioo (-1 : ℝ) 1) u₀ := by
    refine ⟨{0}, (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_⟩
    have hx0 : x ≠ 0 := by simpa using hx.2
    dsimp [u₀]
    split_ifs with h0
    · exact absurd h0 hx0
    · rfl
  have h_one : ideOp 1 (twoPatchKernel 1 2) (bevertonHoltFn 0 2) u₀ = 0 := by
    rw [ideOp_congr_ae hu₀_ae]
    funext x
    rw [ideOp_apply]
    simp
  have h_zero_step : ideOp 1 (twoPatchKernel 1 2) (bevertonHoltFn 0 2) 0 = 0 := by
    funext x
    rw [ideOp_apply]
    simp
  have h_iter : ∀ n : ℕ, (ideOp 1 (twoPatchKernel 1 2) (bevertonHoltFn 0 2))^[n + 1] u₀ = 0 :=
    fun n ↦ by
      induction n with
      | zero => exact h_one
      | succ n ih => rw [Function.iterate_succ_apply', ih, h_zero_step]
  refine ⟨zero_lt_one, isPiecewiseContinuousKernel_twoPatch_large, by norm_num,
    isBoundedContinuousNonneg_bevertonHoltFn (r₀ := 2) (by norm_num),
    ⟨isSublinearGrowth_bevertonHoltFn (by norm_num) (by norm_num), by norm_num⟩,
    bevertonHoltFn_zero 0 2, one_lt_gelfandRadius_twoPatch_large, ⟨hu₀_memLp, hu₀_pc⟩,
    fun x _ ↦ ?_, ⟨0, by norm_num, ?_⟩, hu₀_ae, fun n x ↦ by rw [h_iter n, Pi.zero_apply]⟩
  · split_ifs <;> norm_num
  · norm_num

end ErrataDisproofs

end Papers.arxiv_2207_12277
