module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Order.Field

/-!
# Index Functions, Qualification Source Classes, and Covering Relations

This module formalizes the real-analytic theory of index functions, subhomogeneity, exponential
qualification source classes, covering relations, and Hölder and logarithmic benchmark source
functions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_09411.IsIndexFunction`, `Papers.arxiv_2201_09411.indexZeroExt`, and
  `Papers.arxiv_2201_09411.continuous_indexZeroExt_comp_max_zero`.
* `Papers.arxiv_2201_09411.IsLiteralGSubhomogeneous`,
  `Papers.arxiv_2201_09411.not_exists_isLiteralGSubhomogeneous`,
  `Papers.arxiv_2201_09411.IsGSubhomogeneous`, `Papers.arxiv_2201_09411.InSourceClassConst`,
  `Papers.arxiv_2201_09411.InSourceClass`, and `Papers.arxiv_2201_09411.InSourceClassGZeta`.
* `Papers.arxiv_2201_09411.IsCoveredBy`, `Papers.arxiv_2201_09411.IsGloballyCoveredBy`,
  `Papers.arxiv_2201_09411.inSourceClass_of_isCoveredBy`,
  `Papers.arxiv_2201_09411.exists_isCoveredBy_not_inSourceClassGZeta`,
  `Papers.arxiv_2201_09411.exists_inSourceClassGZeta_of_isGloballyCoveredBy`,
  `Papers.arxiv_2201_09411.isCoveredBy_of_monotoneOn_div`, and
  `Papers.arxiv_2201_09411.isCoveredBy_id_of_concaveOn`.
* `Papers.arxiv_2201_09411.holderIndex`, `Papers.arxiv_2201_09411.concaveLogIndex`,
  `Papers.arxiv_2201_09411.inSourceClassConst_holderIndex`,
  `Papers.arxiv_2201_09411.inSourceClassGZeta_holderIndex`,
  `Papers.arxiv_2201_09411.inSourceClass_concaveLogIndex`, and
  `Papers.arxiv_2201_09411.exists_inSourceClassGZeta_concaveLogIndex`.

## Source correspondence

Formalizes Section 2.1 (lines 185–272) of `arXiv:2201.09411v1`
(`ChenZhang.tex`): Definition 1, Definition 2, classes `S_{C_σ}` (Eq. (10)) and `S^g_ζ`
(Eq. (11)), Definition 3, Proposition 2, Example 1, and Lemma 1.

## Formalization Notes

Four statement discrepancies in `arXiv:2201.09411v1` Section 2.1 are formalized with explicit
counterexamples alongside the repaired theorems: (1) antitone vs. monotone `g` in Definition 2
(`not_exists_isLiteralGSubhomogeneous` vs. `IsGSubhomogeneous`); (2) local vs. global covering in
Proposition 2(ii) (`exists_isCoveredBy_not_inSourceClassGZeta` vs.
`exists_inSourceClassGZeta_of_isGloballyCoveredBy`); (3) `g = id` (`p ≠ 1`) and non-integrable
literal `ζ(u) = (log u / 2)^(-p)` in Lemma 1(i) (`not_isGSubhomogeneous_id_holderIndex` and
`not_integrableOn_literalHolderZeta` vs. `inSourceClassGZeta_holderIndex`); and (4) arbitrary vs.
concave tangent extensions beyond `exp(-μ - 1)` in Example 1(ii) and Lemma 1(ii)
(`exists_logIndexExt_not_inSourceClassGZeta` vs. `concaveLogIndex`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_09411

/-! ### Index functions and zero extension -/

/-- A function `φ : ℝ → ℝ` is an index function if on `(0, ∞)` it is strictly positive,
continuous, and strictly increasing, and `φ(x) → 0` as `x → 0⁺`. -/
def IsIndexFunction (φ : ℝ → ℝ) : Prop :=
  (∀ x > 0, 0 < φ x) ∧ ContinuousOn φ (Set.Ioi 0) ∧
    StrictMonoOn φ (Set.Ioi 0) ∧ Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem isIndexFunction_def (φ : ℝ → ℝ) :
    IsIndexFunction φ = ((∀ x > 0, 0 < φ x) ∧ ContinuousOn φ (Set.Ioi 0) ∧
      StrictMonoOn φ (Set.Ioi 0) ∧ Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  rfl

@[simp]
theorem isIndexFunction_iff (φ : ℝ → ℝ) :
    IsIndexFunction φ ↔ (∀ x > 0, 0 < φ x) ∧ ContinuousOn φ (Set.Ioi 0) ∧
      StrictMonoOn φ (Set.Ioi 0) ∧ Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

/-- Strict positivity of an index function on `(0, ∞)`. -/
theorem IsIndexFunction.pos {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {x : ℝ} (hx : 0 < x) :
    0 < φ x := hφ.1 x hx

/-- Nonnegativity of an index function on `(0, ∞)`. -/
theorem IsIndexFunction.nonneg {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {x : ℝ} (hx : 0 < x) :
    0 ≤ φ x := (hφ.pos hx).le

/-- Nonvanishing of an index function on `(0, ∞)`. -/
theorem IsIndexFunction.ne_zero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {x : ℝ} (hx : 0 < x) :
    φ x ≠ 0 := (hφ.pos hx).ne'

/-- Continuity of an index function on `(0, ∞)`. -/
theorem IsIndexFunction.continuousOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    ContinuousOn φ (Set.Ioi 0) := hφ.2.1

/-- Pointwise continuity of an index function at every `x > 0`. -/
theorem IsIndexFunction.continuousAt {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt φ x := hφ.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx)

/-- Strict monotonicity of an index function on `(0, ∞)`. -/
theorem IsIndexFunction.strictMonoOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    StrictMonoOn φ (Set.Ioi 0) := hφ.2.2.1

/-- Monotonicity of an index function on `(0, ∞)`. -/
theorem IsIndexFunction.monotoneOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    MonotoneOn φ (Set.Ioi 0) := hφ.strictMonoOn.monotoneOn

/-- Right-hand limit `φ(x) → 0` as `x → 0⁺` for an index function. -/
theorem IsIndexFunction.tendsto_zero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := hφ.2.2.2

/-- For an index function `φ`, `φ(t⁻¹) → 0` as `t → ∞`. -/
theorem IsIndexFunction.tendsto_inv_atTop {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Filter.Tendsto (fun t : ℝ ↦ φ t⁻¹) Filter.atTop (nhds 0) :=
  hφ.tendsto_zero.comp <| tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
    Filter.eventually_atTop.mpr ⟨1, fun _ ht ↦ inv_pos.mpr (zero_lt_one.trans_le ht)⟩⟩

/-- Order-reflection for `<` on `(0, ∞)` under an index function. -/
theorem IsIndexFunction.lt_iff_lt {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : φ x < φ y ↔ x < y := hφ.strictMonoOn.lt_iff_lt hx hy

/-- Order-reflection for `≤` on `(0, ∞)` under an index function. -/
theorem IsIndexFunction.le_iff_le {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : φ x ≤ φ y ↔ x ≤ y := hφ.strictMonoOn.le_iff_le hx hy

/-- When `x, t > 0` satisfy `1 < x * t`, an index function satisfies `1 < φ x / φ t⁻¹`. -/
theorem IsIndexFunction.one_lt_div_inv_of_one_lt_mul {φ : ℝ → ℝ} (hφ : IsIndexFunction φ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hxt : 1 < x * t) : 1 < φ x / φ t⁻¹ := by
  have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht
  have hlt : t⁻¹ < x := (inv_lt_iff_one_lt_mul₀ ht).mpr (by simpa [mul_comm] using hxt)
  exact (one_lt_div (hφ.pos ht_inv)).mpr (hφ.strictMonoOn ht_inv hx hlt)

/-- If two functions agree on `(0, ∞)` and one is an index function, so is the other. -/
theorem IsIndexFunction.congr {φ ψ : ℝ → ℝ} (hφ : IsIndexFunction φ)
    (h : Set.EqOn φ ψ (Set.Ioi 0)) : IsIndexFunction ψ :=
  ⟨fun _ hx ↦ h hx ▸ hφ.pos hx, hφ.continuousOn.congr h.symm,
    fun _ hx _ hy hxy ↦ h hx ▸ h hy ▸ hφ.strictMonoOn hx hy hxy,
    hφ.tendsto_zero.congr' (eventuallyEq_nhdsWithin_of_eqOn h)⟩

/-- The identity map on `ℝ` is an index function on `(0, ∞)`. -/
theorem isIndexFunction_id : IsIndexFunction id :=
  ⟨fun _ hx ↦ hx, continuousOn_id, strictMono_id.strictMonoOn _,
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩

/-- Canonical extension of `φ : ℝ → ℝ` by `0` on `(-∞, 0]`, used for continuous functional
calculus on nonnegative operators. -/
noncomputable def indexZeroExt (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then φ x else 0

theorem indexZeroExt_def (φ : ℝ → ℝ) :
    indexZeroExt φ = fun x ↦ if 0 < x then φ x else 0 := by rfl

@[simp]
theorem indexZeroExt_apply (φ : ℝ → ℝ) (x : ℝ) :
    indexZeroExt φ x = if 0 < x then φ x else 0 := by rfl

theorem indexZeroExt_of_pos (φ : ℝ → ℝ) {x : ℝ} (hx : 0 < x) : indexZeroExt φ x = φ x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem indexZeroExt_of_nonpos (φ : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) : indexZeroExt φ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem indexZeroExt_zero (φ : ℝ → ℝ) : indexZeroExt φ 0 = 0 :=
  indexZeroExt_of_nonpos φ le_rfl

theorem indexZeroExt_max_zero (φ : ℝ → ℝ) (x : ℝ) :
    indexZeroExt φ (max x 0) = indexZeroExt φ x := by
  by_cases hx : 0 < x
  · rw [max_eq_left hx.le, indexZeroExt_of_pos φ hx]
  · rw [max_eq_right (not_lt.mp hx), indexZeroExt_zero, indexZeroExt_of_nonpos φ (not_lt.mp hx)]

/-- Nonnegativity of `indexZeroExt φ` across all of `ℝ` when `φ` is an index function. -/
theorem IsIndexFunction.indexZeroExt_nonneg {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) (x : ℝ) :
    0 ≤ indexZeroExt φ x := by
  by_cases hx : 0 < x
  · exact indexZeroExt_of_pos φ hx ▸ hφ.nonneg hx
  · simp only [indexZeroExt_of_nonpos φ (not_lt.mp hx), le_refl]

/-- Global monotonicity of `indexZeroExt φ` on `ℝ` when `φ` is an index function. -/
theorem IsIndexFunction.monotone_indexZeroExt {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Monotone (indexZeroExt φ) := by
  intro x y hxy
  by_cases hx : 0 < x
  · rw [indexZeroExt_of_pos φ hx, indexZeroExt_of_pos φ (hx.trans_le hxy)]
    exact hφ.monotoneOn hx (hx.trans_le hxy) hxy
  · exact indexZeroExt_of_nonpos φ (not_lt.mp hx) ▸ hφ.indexZeroExt_nonneg y

/-- Global continuity of `indexZeroExt φ` on `ℝ` for every index function `φ`. -/
theorem continuous_indexZeroExt {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Continuous (indexZeroExt φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact (indexZeroExt_of_nonpos φ hy.le).symm
  · rw [ContinuousAt, indexZeroExt_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ.tendsto_zero ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    by_cases hy0 : 0 < y
    · exact indexZeroExt_of_pos φ hy0 ▸ hlim hy0 hy
    · simp only [indexZeroExt_of_nonpos φ (not_lt.mp hy0), dist_self, hε]
  · refine (hφ.continuousAt hx).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (indexZeroExt_of_pos φ hy).symm

/-- Continuity of `x ↦ indexZeroExt φ (max x 0)` on `ℝ` for continuous functional calculus. -/
theorem continuous_indexZeroExt_comp_max_zero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Continuous (fun x ↦ indexZeroExt φ (max x 0)) :=
  (continuous_indexZeroExt hφ).comp (continuous_id.max continuous_const)

/-! ### Subhomogeneity and qualification source classes -/

/-- Literal subhomogeneity predicate with an antitone multiplier `g` on `(0, ∞)`. -/
def IsLiteralGSubhomogeneous (g φ : ℝ → ℝ) : Prop :=
  IsIndexFunction φ ∧ AntitoneOn g (Set.Ioi 0) ∧ ∀ γ > 0, ∀ x > 0, φ (γ * x) ≤ g γ * φ x

theorem isLiteralGSubhomogeneous_def (g φ : ℝ → ℝ) :
    IsLiteralGSubhomogeneous g φ =
      (IsIndexFunction φ ∧ AntitoneOn g (Set.Ioi 0) ∧ ∀ γ > 0, ∀ x > 0, φ (γ * x) ≤ g γ * φ x) := by
  rfl

@[simp]
theorem isLiteralGSubhomogeneous_iff (g φ : ℝ → ℝ) :
    IsLiteralGSubhomogeneous g φ ↔
      IsIndexFunction φ ∧ AntitoneOn g (Set.Ioi 0) ∧ ∀ γ > 0, ∀ x > 0, φ (γ * x) ≤ g γ * φ x :=
  Iff.rfl

/-- No index function `φ` admits an antitone multiplier `g` on `(0, ∞)` satisfying
`φ(γ x) ≤ g(γ) φ(x)` for all `γ, x > 0`: evaluating at `x = γ⁻¹` as `γ → ∞` forces `φ(1) ≤ 0`. -/
theorem not_exists_isLiteralGSubhomogeneous (g φ : ℝ → ℝ) :
    ¬ IsLiteralGSubhomogeneous g φ := by
  rintro ⟨hφ, hanti, hsub⟩
  have hφ1 : 0 < φ 1 := hφ.pos zero_lt_one
  have hg1_mul : φ 1 ≤ g 1 * φ 1 := by simpa using hsub 1 zero_lt_one 1 zero_lt_one
  have hg1_pos : 0 < g 1 := by
    by_contra hle
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hφ1.le]
  obtain ⟨δ, hδ, hlim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hφ.tendsto_zero (φ 1 / g 1) (div_pos hφ1 hg1_pos)
  set γ : ℝ := max 1 (2 / δ)
  have h1γ : 1 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := zero_lt_one.trans_le h1γ
  have hx_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
  have hx_lt_δ : dist γ⁻¹ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    have hinv_le : γ⁻¹ ≤ δ / 2 := by
      simpa [inv_div] using inv_anti₀ (div_pos two_pos hδ) (le_max_right 1 (2 / δ))
    linarith
  have hφx_lt : φ γ⁻¹ < φ 1 / g 1 := by
    have hdist := hlim hx_pos hx_lt_δ
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hφ.pos hx_pos)] at hdist
  have hbound : φ 1 ≤ g γ * φ γ⁻¹ := by
    simpa [mul_inv_cancel₀ hγ_pos.ne'] using hsub γ hγ_pos γ⁻¹ hx_pos
  have hlt1 : g γ * φ γ⁻¹ ≤ g 1 * φ γ⁻¹ :=
    mul_le_mul_of_nonneg_right (hanti zero_lt_one hγ_pos h1γ) (hφ.nonneg hx_pos)
  linarith [(lt_div_iff₀' hg1_pos).mp hφx_lt]

/-- Repaired `g`-subhomogeneity of an index function `φ`, requiring `g` to be positive and
monotone increasing on `(0, ∞)` with `φ(γ x) ≤ g(γ) φ(x)` for all `γ, x > 0`. -/
def IsGSubhomogeneous (g φ : ℝ → ℝ) : Prop :=
  IsIndexFunction φ ∧ (∀ γ > 0, 0 < g γ) ∧ MonotoneOn g (Set.Ioi 0) ∧
    ∀ γ > 0, ∀ x > 0, φ (γ * x) ≤ g γ * φ x

theorem isGSubhomogeneous_def (g φ : ℝ → ℝ) :
    IsGSubhomogeneous g φ = (IsIndexFunction φ ∧ (∀ γ > 0, 0 < g γ) ∧
      MonotoneOn g (Set.Ioi 0) ∧ ∀ γ > 0, ∀ x > 0, φ (γ * x) ≤ g γ * φ x) := by rfl

@[simp]
theorem isGSubhomogeneous_iff (g φ : ℝ → ℝ) :
    IsGSubhomogeneous g φ ↔ IsIndexFunction φ ∧ (∀ γ > 0, 0 < g γ) ∧
      MonotoneOn g (Set.Ioi 0) ∧ ∀ γ > 0, ∀ x > 0, φ (γ * x) ≤ g γ * φ x := Iff.rfl

theorem IsGSubhomogeneous.isIndexFunction {g φ : ℝ → ℝ} (h : IsGSubhomogeneous g φ) :
    IsIndexFunction φ := h.1

theorem IsGSubhomogeneous.g_pos {g φ : ℝ → ℝ} (h : IsGSubhomogeneous g φ) {γ : ℝ} (hγ : 0 < γ) :
    0 < g γ := h.2.1 γ hγ

theorem IsGSubhomogeneous.monotoneOn_g {g φ : ℝ → ℝ} (h : IsGSubhomogeneous g φ) :
    MonotoneOn g (Set.Ioi 0) := h.2.2.1

theorem IsGSubhomogeneous.apply_mul_le {g φ : ℝ → ℝ} (h : IsGSubhomogeneous g φ) {γ x : ℝ}
    (hγ : 0 < γ) (hx : 0 < x) : φ (γ * x) ≤ g γ * φ x := h.2.2.2 γ hγ x hx

/-- Reciprocal-argument subhomogeneity `φ((γ t)⁻¹) ≤ g(γ⁻¹) φ(t⁻¹)` for `γ, t > 0`. -/
theorem IsGSubhomogeneous.inv_mul_le {g φ : ℝ → ℝ} (h : IsGSubhomogeneous g φ) {γ t : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) : φ (γ * t)⁻¹ ≤ g γ⁻¹ * φ t⁻¹ :=
  mul_inv γ t ▸ h.apply_mul_le (inv_pos.mpr hγ) (inv_pos.mpr ht)

/-- Quantitative exponential qualification source class on `(0, M]` with explicit `Cσ, σ > 0`. -/
def InSourceClassConst (φ : ℝ → ℝ) (M Cσ σ : ℝ) : Prop :=
  IsIndexFunction φ ∧ 0 < Cσ ∧ 0 < σ ∧
    ∀ x ∈ Set.Ioc 0 M, ∀ t > 0, φ x / φ t⁻¹ ≤ Cσ * Real.exp (x * t * σ)

theorem inSourceClassConst_def (φ : ℝ → ℝ) (M Cσ σ : ℝ) :
    InSourceClassConst φ M Cσ σ = (IsIndexFunction φ ∧ 0 < Cσ ∧ 0 < σ ∧
      ∀ x ∈ Set.Ioc 0 M, ∀ t > 0, φ x / φ t⁻¹ ≤ Cσ * Real.exp (x * t * σ)) := by rfl

@[simp]
theorem inSourceClassConst_iff (φ : ℝ → ℝ) (M Cσ σ : ℝ) :
    InSourceClassConst φ M Cσ σ ↔ IsIndexFunction φ ∧ 0 < Cσ ∧ 0 < σ ∧
      ∀ x ∈ Set.Ioc 0 M, ∀ t > 0, φ x / φ t⁻¹ ≤ Cσ * Real.exp (x * t * σ) := Iff.rfl

theorem InSourceClassConst.isIndexFunction {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) : IsIndexFunction φ := h.1

theorem InSourceClassConst.const_pos {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) : 0 < Cσ := h.2.1

theorem InSourceClassConst.sigma_pos {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) : 0 < σ := h.2.2.1

theorem InSourceClassConst.div_le {φ : ℝ → ℝ} {M Cσ σ : ℝ} (h : InSourceClassConst φ M Cσ σ)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 M) {t : ℝ} (ht : 0 < t) :
    φ x / φ t⁻¹ ≤ Cσ * Real.exp (x * t * σ) := h.2.2.2 x hx t ht

/-- Exponential qualification source class on `(0, M]` existentializing over `Cσ > 0`. -/
def InSourceClass (φ : ℝ → ℝ) (M σ : ℝ) : Prop :=
  ∃ Cσ > 0, InSourceClassConst φ M Cσ σ

theorem inSourceClass_def (φ : ℝ → ℝ) (M σ : ℝ) :
    InSourceClass φ M σ = ∃ Cσ > 0, InSourceClassConst φ M Cσ σ := by rfl

@[simp]
theorem inSourceClass_iff (φ : ℝ → ℝ) (M σ : ℝ) :
    InSourceClass φ M σ ↔ ∃ Cσ > 0, InSourceClassConst φ M Cσ σ := Iff.rfl

theorem InSourceClassConst.inSourceClass {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) : InSourceClass φ M σ := ⟨Cσ, h.const_pos, h⟩

theorem InSourceClass.isIndexFunction {φ : ℝ → ℝ} {M σ : ℝ} (h : InSourceClass φ M σ) :
    IsIndexFunction φ := let ⟨_, _, hC⟩ := h; hC.isIndexFunction

theorem InSourceClass.sigma_pos {φ : ℝ → ℝ} {M σ : ℝ} (h : InSourceClass φ M σ) : 0 < σ :=
  let ⟨_, _, hC⟩ := h; hC.sigma_pos

/-- Qualification bound `exp(-x t) indexZeroExt φ x ≤ Cσ φ(t⁻¹) exp(-x t (1 - σ))` on `[0, M]`. -/
theorem InSourceClassConst.exp_neg_mul_indexZeroExt_le {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) {x : ℝ} (hx : x ∈ Set.Icc 0 M) {t : ℝ} (ht : 0 < t) :
    Real.exp (-x * t) * indexZeroExt φ x ≤ Cσ * φ t⁻¹ * Real.exp (-x * t * (1 - σ)) := by
  have ht_pos : 0 < φ t⁻¹ := h.isIndexFunction.pos (inv_pos.mpr ht)
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [indexZeroExt_zero, mul_zero]
    exact mul_nonneg (mul_nonneg h.const_pos.le ht_pos.le) (Real.exp_pos _).le
  · rw [indexZeroExt_of_pos φ hx_pos]
    have hφx : φ x ≤ Cσ * Real.exp (x * t * σ) * φ t⁻¹ :=
      (div_le_iff₀ ht_pos).mp (h.div_le ⟨hx_pos, hx.2⟩ ht)
    calc
      Real.exp (-x * t) * φ x
          ≤ Real.exp (-x * t) * (Cσ * Real.exp (x * t * σ) * φ t⁻¹) :=
        mul_le_mul_of_nonneg_left hφx (Real.exp_pos _).le
      _ = Cσ * φ t⁻¹ * (Real.exp (-x * t) * Real.exp (x * t * σ)) := by ring
      _ = Cσ * φ t⁻¹ * Real.exp (-x * t * (1 - σ)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Showalter qualification bound `exp(-x t) indexZeroExt φ x ≤ Cσ φ(t⁻¹)` on `[0, M]` for
`σ ≤ 1`. -/
theorem InSourceClassConst.exp_neg_mul_indexZeroExt_le_of_sigma_le_one {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) (hσ1 : σ ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc 0 M) {t : ℝ}
    (ht : 0 < t) : Real.exp (-x * t) * indexZeroExt φ x ≤ Cσ * φ t⁻¹ := by
  have hexp_le : Real.exp (-x * t * (1 - σ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hx.1 ht.le, sub_nonneg.mpr hσ1])
  exact (h.exp_neg_mul_indexZeroExt_le hx ht).trans <|
    mul_le_of_le_one_right (mul_nonneg h.const_pos.le (h.isIndexFunction.nonneg (inv_pos.mpr ht)))
      hexp_le

/-- Doubling-argument bound `φ(2 / t) ≤ Cσ exp(2 σ) φ(t⁻¹)` for `t ≥ 2 / M` when `M > 0`. -/
theorem InSourceClassConst.apply_two_div_le {φ : ℝ → ℝ} {M Cσ σ : ℝ}
    (h : InSourceClassConst φ M Cσ σ) (hM : 0 < M) {t : ℝ} (ht : 2 / M ≤ t) :
    φ (2 / t) ≤ Cσ * Real.exp (2 * σ) * φ t⁻¹ := by
  have ht_pos : 0 < t := (div_pos two_pos hM).trans_le ht
  have hx_mem : 2 / t ∈ Set.Ioc 0 M :=
    ⟨div_pos two_pos ht_pos, (div_le_iff₀ ht_pos).mpr (by linarith [(div_le_iff₀ hM).mp ht])⟩
  have hdiv := h.div_le hx_mem ht_pos
  have hprod : 2 / t * t * σ = 2 * σ := by field_simp [ht_pos.ne']
  rw [hprod] at hdiv
  exact (div_le_iff₀ (h.isIndexFunction.pos (inv_pos.mpr ht_pos))).mp hdiv

/-- Integrable-tail subhomogeneous source class, pairing `IsGSubhomogeneous g φ` with a positive,
antitone, integrable tail majorant `ζ` on `(1, ∞)` satisfying
`1 ≤ exp(2 x t) ζ(φ x / φ t⁻¹)` whenever `x, t > 0` and `1 < x t`. -/
def InSourceClassGZeta (g ζ φ : ℝ → ℝ) : Prop :=
  IsGSubhomogeneous g φ ∧ (∀ u > 1, 0 < ζ u) ∧ AntitoneOn ζ (Set.Ioi 1) ∧
    MeasureTheory.IntegrableOn ζ (Set.Ioi 1) MeasureTheory.volume ∧
    ∀ x > 0, ∀ t > 0, 1 < x * t → 1 ≤ Real.exp (2 * x * t) * ζ (φ x / φ t⁻¹)

theorem inSourceClassGZeta_def (g ζ φ : ℝ → ℝ) :
    InSourceClassGZeta g ζ φ =
      (IsGSubhomogeneous g φ ∧ (∀ u > 1, 0 < ζ u) ∧ AntitoneOn ζ (Set.Ioi 1) ∧
        MeasureTheory.IntegrableOn ζ (Set.Ioi 1) MeasureTheory.volume ∧
        ∀ x > 0, ∀ t > 0, 1 < x * t → 1 ≤ Real.exp (2 * x * t) * ζ (φ x / φ t⁻¹)) := by rfl

@[simp]
theorem inSourceClassGZeta_iff (g ζ φ : ℝ → ℝ) :
    InSourceClassGZeta g ζ φ ↔
      IsGSubhomogeneous g φ ∧ (∀ u > 1, 0 < ζ u) ∧ AntitoneOn ζ (Set.Ioi 1) ∧
        MeasureTheory.IntegrableOn ζ (Set.Ioi 1) MeasureTheory.volume ∧
        ∀ x > 0, ∀ t > 0, 1 < x * t → 1 ≤ Real.exp (2 * x * t) * ζ (φ x / φ t⁻¹) := Iff.rfl

theorem InSourceClassGZeta.isGSubhomogeneous {g ζ φ : ℝ → ℝ} (h : InSourceClassGZeta g ζ φ) :
    IsGSubhomogeneous g φ := h.1

theorem InSourceClassGZeta.isIndexFunction {g ζ φ : ℝ → ℝ} (h : InSourceClassGZeta g ζ φ) :
    IsIndexFunction φ := h.1.isIndexFunction

theorem InSourceClassGZeta.zeta_pos {g ζ φ : ℝ → ℝ} (h : InSourceClassGZeta g ζ φ) {u : ℝ}
    (hu : 1 < u) : 0 < ζ u := h.2.1 u hu

theorem InSourceClassGZeta.antitoneOn_zeta {g ζ φ : ℝ → ℝ} (h : InSourceClassGZeta g ζ φ) :
    AntitoneOn ζ (Set.Ioi 1) := h.2.2.1

theorem InSourceClassGZeta.integrableOn_zeta {g ζ φ : ℝ → ℝ} (h : InSourceClassGZeta g ζ φ) :
    MeasureTheory.IntegrableOn ζ (Set.Ioi 1) MeasureTheory.volume := h.2.2.2.1

theorem InSourceClassGZeta.one_le_exp_mul_zeta {g ζ φ : ℝ → ℝ} (h : InSourceClassGZeta g ζ φ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hxt : 1 < x * t) :
    1 ≤ Real.exp (2 * x * t) * ζ (φ x / φ t⁻¹) := h.2.2.2.2 x hx t ht hxt

/-! ### Covering relations and transfer properties -/

/-- Local covering of `φ` by `ψ` on `[t⁻¹, M]` for sufficiently large `t ≥ T`. -/
def IsCoveredBy (φ ψ : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ c > 0, ∃ T > 0, ∀ t ≥ T, ∀ x ∈ Set.Icc t⁻¹ M, c * (ψ t⁻¹ / φ t⁻¹) ≤ ψ x / φ x

theorem isCoveredBy_def (φ ψ : ℝ → ℝ) (M : ℝ) :
    IsCoveredBy φ ψ M =
      (∃ c > 0, ∃ T > 0, ∀ t ≥ T, ∀ x ∈ Set.Icc t⁻¹ M, c * (ψ t⁻¹ / φ t⁻¹) ≤ ψ x / φ x) := by rfl

@[simp]
theorem isCoveredBy_iff (φ ψ : ℝ → ℝ) (M : ℝ) :
    IsCoveredBy φ ψ M ↔
      ∃ c > 0, ∃ T > 0, ∀ t ≥ T, ∀ x ∈ Set.Icc t⁻¹ M, c * (ψ t⁻¹ / φ t⁻¹) ≤ ψ x / φ x := Iff.rfl

/-- Global covering of `φ` by `ψ` across all `t > 0` and `x ≥ t⁻¹`. -/
def IsGloballyCoveredBy (φ ψ : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∀ t > 0, ∀ x ≥ t⁻¹, c * (ψ t⁻¹ / φ t⁻¹) ≤ ψ x / φ x

theorem isGloballyCoveredBy_def (φ ψ : ℝ → ℝ) :
    IsGloballyCoveredBy φ ψ =
      (∃ c > 0, ∀ t > 0, ∀ x ≥ t⁻¹, c * (ψ t⁻¹ / φ t⁻¹) ≤ ψ x / φ x) := by rfl

@[simp]
theorem isGloballyCoveredBy_iff (φ ψ : ℝ → ℝ) :
    IsGloballyCoveredBy φ ψ ↔
      ∃ c > 0, ∀ t > 0, ∀ x ≥ t⁻¹, c * (ψ t⁻¹ / φ t⁻¹) ≤ ψ x / φ x := Iff.rfl

/-- Global covering implies local covering on `[t⁻¹, M]` for every upper bound `M`. -/
theorem IsGloballyCoveredBy.isCoveredBy {φ ψ : ℝ → ℝ} (h : IsGloballyCoveredBy φ ψ) (M : ℝ) :
    IsCoveredBy φ ψ M :=
  let ⟨c, hc, hcov⟩ := h
  ⟨c, hc, 1, zero_lt_one, fun t ht x hx ↦ hcov t (zero_lt_one.trans_le ht) x hx.1⟩

/-- Local covering transfers membership in the exponential qualification class `InSourceClass`. -/
theorem inSourceClass_of_isCoveredBy {φ ψ : ℝ → ℝ} {M σ : ℝ}
    (hφ : IsIndexFunction φ) (hψ : InSourceClass ψ M σ) (hcov : IsCoveredBy φ ψ M) :
    InSourceClass φ M σ := by
  rcases hψ with ⟨Cσ, hCσ, hψ_const⟩
  rcases hcov with ⟨c, hc, T, hT, hcov_ineq⟩
  have hψ_idx : IsIndexFunction ψ := hψ_const.isIndexFunction
  have hσ : 0 < σ := hψ_const.sigma_pos
  by_cases hM : 0 < M
  · have hT_inv_pos : 0 < T⁻¹ := inv_pos.mpr hT
    set Cσ' : ℝ := max 1 (max (Cσ / c) (φ M / φ T⁻¹))
    have hCσ'_pos : 0 < Cσ' := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨Cσ', hCσ'_pos, hφ, hCσ'_pos, hσ, fun x hx t ht ↦ ?_⟩
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    have hexp_ge_one : 1 ≤ Real.exp (x * t * σ) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hx.1.le ht.le) hσ.le)
    by_cases hxt : x ≤ t⁻¹
    · have hdiv_le_one : φ x / φ t⁻¹ ≤ 1 :=
        (div_le_one (hφ.pos ht_inv_pos)).mpr (hφ.monotoneOn hx.1 ht_inv_pos hxt)
      have h1le : (1 : ℝ) ≤ Cσ' := le_max_left _ _
      exact hdiv_le_one.trans (by nlinarith)
    · push Not at hxt
      by_cases htT : T ≤ t
      · have hcov_xt := hcov_ineq t htT x ⟨hxt.le, hx.2⟩
        have hφx_pos : 0 < φ x := hφ.pos hx.1
        have hφt_pos : 0 < φ t⁻¹ := hφ.pos ht_inv_pos
        have hψt_pos : 0 < ψ t⁻¹ := hψ_idx.pos ht_inv_pos
        have hratio : φ x / φ t⁻¹ ≤ (ψ x / ψ t⁻¹) / c := by
          have hcov' : c * ψ t⁻¹ / φ t⁻¹ ≤ ψ x / φ x := by simpa [mul_div_assoc] using hcov_xt
          have hmul := (div_le_div_iff₀ hφt_pos hφx_pos).mp hcov'
          rw [div_le_div_iff₀ hφt_pos hc, div_mul_eq_mul_div, le_div_iff₀ hψt_pos]
          linarith
        have hC_le : Cσ / c ≤ Cσ' := (le_max_left _ _).trans (le_max_right _ _)
        calc
          φ x / φ t⁻¹ ≤ (ψ x / ψ t⁻¹) / c := hratio
          _ ≤ (Cσ * Real.exp (x * t * σ)) / c :=
            div_le_div_of_nonneg_right (hψ_const.div_le hx ht) hc.le
          _ = (Cσ / c) * Real.exp (x * t * σ) := by ring
          _ ≤ Cσ' * Real.exp (x * t * σ) := mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
      · push Not at htT
        have hT_lt_tinv : T⁻¹ < t⁻¹ := inv_strictAnti₀ ht htT
        have hC_le : φ M / φ T⁻¹ ≤ Cσ' := (le_max_right _ _).trans (le_max_right _ _)
        calc
          φ x / φ t⁻¹ ≤ φ M / φ t⁻¹ :=
            div_le_div_of_nonneg_right (hφ.monotoneOn hx.1 hM hx.2) (hφ.nonneg ht_inv_pos)
          _ ≤ φ M / φ T⁻¹ := div_le_div_of_nonneg_left (hφ.nonneg hM) (hφ.pos hT_inv_pos)
            (hφ.monotoneOn hT_inv_pos ht_inv_pos hT_lt_tinv.le)
          _ ≤ Cσ' := hC_le
          _ ≤ Cσ' * Real.exp (x * t * σ) := le_mul_of_one_le_right hCσ'_pos.le hexp_ge_one
  · refine ⟨1, zero_lt_one, hφ, zero_lt_one, hσ, fun x hx _ _ ↦ ?_⟩
    exact absurd (hx.1.trans_le hx.2) hM

/-- Global covering transfers membership in `InSourceClassGZeta` from `ψ` to any index function
`φ`, producing explicit witnesses `g` and `ζ`. -/
theorem exists_inSourceClassGZeta_of_isGloballyCoveredBy {φ ψ g₀ ζ₀ : ℝ → ℝ}
    (hφ : IsIndexFunction φ) (hψ : InSourceClassGZeta g₀ ζ₀ ψ)
    (hcov : IsGloballyCoveredBy φ ψ) :
    ∃ g ζ : ℝ → ℝ, InSourceClassGZeta g ζ φ := by
  rcases hcov with ⟨c, hc, hcov_ineq⟩
  have hψ_idx : IsIndexFunction ψ := hψ.isIndexFunction
  set g : ℝ → ℝ := fun γ ↦ max 1 (g₀ γ / c)
  set ζ : ℝ → ℝ := fun u ↦ if c * u ≤ 2 then max 1 (ζ₀ 2) else ζ₀ (c * u)
  refine ⟨g, ζ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hφ, fun _ _ ↦ zero_lt_one.trans_le (le_max_left _ _),
      fun _ hγ₁ _ hγ₂ h12 ↦
        max_le_max_left 1 (div_le_div_of_nonneg_right (hψ.1.monotoneOn_g hγ₁ hγ₂ h12) hc.le), ?_⟩
    intro γ hγ x hx
    by_cases hγ1 : γ ≤ 1
    · calc
        φ (γ * x) ≤ φ x := hφ.monotoneOn (mul_pos hγ hx) hx (mul_le_of_le_one_left hx.le hγ1)
        _ = 1 * φ x := (one_mul _).symm
        _ ≤ g γ * φ x := mul_le_mul_of_nonneg_right (le_max_left _ _) (hφ.nonneg hx)
    · push Not at hγ1
      have hgx_pos : 0 < γ * x := mul_pos hγ hx
      have hx_le_gx : (x⁻¹)⁻¹ ≤ γ * x := by
        rw [inv_inv]; exact le_mul_of_one_le_left hx.le hγ1.le
      have hcov_x := hcov_ineq x⁻¹ (inv_pos.mpr hx) (γ * x) hx_le_gx
      rw [inv_inv] at hcov_x
      have hφx_pos : 0 < φ x := hφ.pos hx
      have hφgx_pos : 0 < φ (γ * x) := hφ.pos hgx_pos
      have hψx_pos : 0 < ψ x := hψ_idx.pos hx
      have hcov' : c * ψ x / φ x ≤ ψ (γ * x) / φ (γ * x) := by simpa [mul_div_assoc] using hcov_x
      have hcross := (div_le_div_iff₀ hφx_pos hφgx_pos).mp hcov'
      have hsub₀ : ψ (γ * x) ≤ g₀ γ * ψ x := hψ.1.apply_mul_le hγ hx
      have hbound : φ (γ * x) ≤ (g₀ γ / c) * φ x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        have h1 : c * ψ x * φ (γ * x) ≤ g₀ γ * ψ x * φ x :=
          hcross.trans (mul_le_mul_of_nonneg_right hsub₀ hφx_pos.le)
        exact le_of_mul_le_mul_left (a := ψ x) (by linarith) hψx_pos
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hφx_pos.le)
  · intro u _
    dsimp only [ζ]
    split_ifs with hcu
    · exact zero_lt_one.trans_le (le_max_left _ _)
    · exact hψ.zeta_pos (by linarith [not_le.mp hcu])
  · intro u₁ _ u₂ _ h12
    have hcu12 : c * u₁ ≤ c * u₂ := mul_le_mul_of_nonneg_left h12 hc.le
    by_cases h1 : c * u₁ ≤ 2 <;> by_cases h2 : c * u₂ ≤ 2 <;> simp only [ζ, h1, h2, ↓reduceIte]
    · exact le_rfl
    · exact (hψ.antitoneOn_zeta (Set.mem_Ioi.mpr (by norm_num))
        (Set.mem_Ioi.mpr (by linarith [not_le.mp h2])) (not_le.mp h2).le).trans (le_max_right _ _)
    · linarith [not_le.mp h1]
    · exact hψ.antitoneOn_zeta (Set.mem_Ioi.mpr (by linarith [not_le.mp h1]))
        (Set.mem_Ioi.mpr (by linarith [not_le.mp h2])) hcu12
  · set B : ℝ := max 1 (2 / c)
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left 1 (2 / c))]
    refine MeasureTheory.IntegrableOn.union ?_ ?_
    · have hconst : Set.EqOn ζ (fun _ ↦ max 1 (ζ₀ 2)) (Set.Ioc 1 B) := by
        intro u hu
        have hu_le : u ≤ 2 / c := by
          by_cases h2c : 1 ≤ 2 / c
          · simpa [B, max_eq_right h2c] using hu.2
          · exfalso; linarith [hu.1, hu.2, max_eq_left (le_of_not_ge h2c)]
        have hcu : c * u ≤ 2 := by linarith [(le_div_iff₀' hc).mp hu_le]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hcu h
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hconst.symm
        measurableSet_Ioc
    · have hind : MeasureTheory.Integrable ((Set.Ioi (1 : ℝ)).indicator ζ₀) MeasureTheory.volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hψ.integrableOn_zeta
      refine (hind.comp_mul_left' hc.ne').integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hcu_gt : 2 < c * u := (div_lt_iff₀' hc).mp ((le_max_right 1 (2 / c)).trans_lt hu)
      have hcu_mem : c * u ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr (by linarith)
      simp only [ζ, Set.indicator_of_mem hcu_mem, not_le.mpr hcu_gt, ↓reduceIte]
  · intro x hx t ht hxt
    set u : ℝ := φ x / φ t⁻¹
    dsimp only [ζ]
    split_ifs with hcu
    · have hexp : 1 ≤ Real.exp (2 * x * t) := Real.one_le_exp_iff.mpr (by linarith)
      nlinarith [le_max_left (1 : ℝ) (ζ₀ 2)]
    · push Not at hcu
      have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
      have ht_lt_x : t⁻¹ < x := (inv_lt_iff_one_lt_mul₀ ht).mpr (by simpa [mul_comm] using hxt)
      have hφx_pos : 0 < φ x := hφ.pos hx
      have hφt_pos : 0 < φ t⁻¹ := hφ.pos ht_inv_pos
      have hψt_pos : 0 < ψ t⁻¹ := hψ_idx.pos ht_inv_pos
      have hcov' : c * ψ t⁻¹ / φ t⁻¹ ≤ ψ x / φ x := by
        simpa [mul_div_assoc] using hcov_ineq t ht x ht_lt_x.le
      have hcross := (div_le_div_iff₀ hφt_pos hφx_pos).mp hcov'
      have hcu_le_v : c * u ≤ ψ x / ψ t⁻¹ := by
        rw [le_div_iff₀ hψt_pos]
        calc
          c * (φ x / φ t⁻¹) * ψ t⁻¹ = c * ψ t⁻¹ * φ x / φ t⁻¹ := by ring
          _ ≤ ψ x * φ t⁻¹ / φ t⁻¹ := div_le_div_of_nonneg_right hcross hφt_pos.le
          _ = ψ x := mul_div_cancel_right₀ _ hφt_pos.ne'
      have hzeta_le : ζ₀ (ψ x / ψ t⁻¹) ≤ ζ₀ (c * u) :=
        hψ.antitoneOn_zeta (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hcu_le_v
      exact (hψ.one_le_exp_mul_zeta hx ht hxt).trans
        (mul_le_mul_of_nonneg_left hzeta_le (Real.exp_pos _).le)

/-- Monotonicity of `x ↦ ψ x / φ x` on `(0, b]` for some `b > 0` implies `IsCoveredBy φ ψ M` for
every `M : ℝ`. -/
theorem isCoveredBy_of_monotoneOn_div {φ ψ : ℝ → ℝ} (hφ : IsIndexFunction φ)
    (hψ : IsIndexFunction ψ) {b : ℝ} (hb : 0 < b)
    (hmono : MonotoneOn (fun x ↦ ψ x / φ x) (Set.Ioc 0 b)) (M : ℝ) :
    IsCoveredBy φ ψ M := by
  by_cases hbM : M ≤ b
  · refine ⟨1, zero_lt_one, b⁻¹, inv_pos.mpr hb, fun t ht x hx ↦ ?_⟩
    rw [one_mul]
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ((inv_pos.mpr hb).trans_le ht)
    have ht_inv_le_b : t⁻¹ ≤ b := by simpa using inv_anti₀ (inv_pos.mpr hb) ht
    exact hmono ⟨ht_inv_pos, ht_inv_le_b⟩ ⟨ht_inv_pos.trans_le hx.1, hx.2.trans hbM⟩ hx.1
  · push Not at hbM
    have hM_pos : 0 < M := hb.trans hbM
    have hc_pos : 0 < φ b / φ M := div_pos (hφ.pos hb) (hφ.pos hM_pos)
    have hc_lt_one : φ b / φ M < 1 :=
      (div_lt_one (hφ.pos hM_pos)).mpr (hφ.strictMonoOn hb hM_pos hbM)
    refine ⟨φ b / φ M, hc_pos, b⁻¹, inv_pos.mpr hb, fun t ht x hx ↦ ?_⟩
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ((inv_pos.mpr hb).trans_le ht)
    have ht_inv_le_b : t⁻¹ ≤ b := by simpa using inv_anti₀ (inv_pos.mpr hb) ht
    by_cases hxb : x ≤ b
    · have hle := hmono ⟨ht_inv_pos, ht_inv_le_b⟩ ⟨ht_inv_pos.trans_le hx.1, hxb⟩ hx.1
      have hpos : 0 ≤ ψ t⁻¹ / φ t⁻¹ := div_nonneg (hψ.nonneg ht_inv_pos) (hφ.nonneg ht_inv_pos)
      exact (mul_le_of_le_one_left hpos hc_lt_one.le).trans hle
    · push Not at hxb
      have hx_pos : 0 < x := hb.trans hxb
      have h1 : ψ t⁻¹ / φ t⁻¹ ≤ ψ b / φ b :=
        hmono ⟨ht_inv_pos, ht_inv_le_b⟩ ⟨hb, le_rfl⟩ ht_inv_le_b
      calc
        φ b / φ M * (ψ t⁻¹ / φ t⁻¹) ≤ φ b / φ M * (ψ b / φ b) :=
          mul_le_mul_of_nonneg_left h1 hc_pos.le
        _ = ψ b / φ M := by have := hφ.ne_zero hb; field_simp [this]
        _ ≤ ψ x / φ M := div_le_div_of_nonneg_right (hψ.monotoneOn hb hx_pos hxb.le)
          (hφ.nonneg hM_pos)
        _ ≤ ψ x / φ x := div_le_div_of_nonneg_left (hψ.nonneg hx_pos) (hφ.pos hx_pos)
          (hφ.monotoneOn hx_pos hM_pos hx.2)

/-- Concavity of an index function `φ` on `(0, b]` implies monotonicity of `x ↦ x / φ x` on
`(0, b]`. -/
theorem monotoneOn_id_div_of_concaveOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {b : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ioc 0 b) φ) :
    MonotoneOn (fun x ↦ x / φ x) (Set.Ioc 0 b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hy_ne : y - (0 : ℝ) ≠ 0 := by linarith [hy.1]
    have hlim : Filter.Tendsto (fun ε : ℝ ↦ (y - x) / (y - ε) * φ ε + (x - ε) / (y - ε) * φ y)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x / y) * φ y)) := by
      have hc1 : Filter.Tendsto (fun ε : ℝ ↦ (y - x) / (y - ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((y - x) / (y - 0))) :=
        (tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id)
          hy_ne).mono_left nhdsWithin_le_nhds
      have hc2 : Filter.Tendsto (fun ε : ℝ ↦ (x - ε) / (y - ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x - 0) / (y - 0))) :=
        ((tendsto_const_nhds.sub tendsto_id).div (tendsto_const_nhds.sub tendsto_id)
          hy_ne).mono_left nhdsWithin_le_nhds
      simpa [sub_zero] using (hc1.mul hφ.tendsto_zero).add (hc2.mul_const (φ y))
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (y - x) / (y - ε) * φ ε + (x - ε) / (y - ε) * φ y ≤ φ x := by
      have hmem : Set.Ioo 0 x ∈ nhdsWithin 0 (Set.Ioi 0) :=
        mem_nhdsWithin.mpr ⟨Set.Iio x, isOpen_Iio, hx.1, fun _ hz ↦ ⟨hz.2, hz.1⟩⟩
      filter_upwards [hmem] with ε hε
      have hyε : 0 < y - ε := by linarith [hε.2]
      have hab : (y - x) / (y - ε) + (x - ε) / (y - ε) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hyε.ne']; ring
      have hcomb : ((y - x) / (y - ε)) • ε + ((x - ε) / (y - ε)) • y = x := by
        simp only [smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hyε.ne']
        ring
      have h := hconc.2 ⟨hε.1, hε.2.le.trans hx.2⟩ hy
        (div_nonneg (by linarith) hyε.le) (div_nonneg (by linarith [hε.2]) hyε.le) hab
      rw [hcomb] at h
      simpa only [smul_eq_mul] using h
    have hxy_bound : x * φ y / y ≤ φ x := by
      simpa only [div_mul_eq_mul_div] using le_of_tendsto hlim hev
    rw [div_le_div_iff₀ (hφ.pos hx.1) (hφ.pos hy.1)]
    linarith [(div_le_iff₀ hy.1).mp hxy_bound]

/-- If an index function `φ` is concave on `(0, b]` for some `b > 0`, then `φ` is covered by `id`
on `[t⁻¹, M]` for every `M : ℝ`. -/
theorem isCoveredBy_id_of_concaveOn {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {b : ℝ} (hb : 0 < b)
    (hconc : ConcaveOn ℝ (Set.Ioc 0 b) φ) (M : ℝ) : IsCoveredBy φ id M :=
  isCoveredBy_of_monotoneOn_div hφ isIndexFunction_id hb
    (monotoneOn_id_div_of_concaveOn hφ hconc) M

/-- If an index function `φ` is globally concave on `(0, ∞)`, then `φ` is globally covered by any
function `ψ` satisfying `ψ(x) = x` on `(0, ∞)`. -/
theorem isGloballyCoveredBy_of_concaveOn_Ioi {φ ψ : ℝ → ℝ} (hφ : IsIndexFunction φ)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) φ) (hψ : ∀ x > 0, ψ x = x) :
    IsGloballyCoveredBy φ ψ := by
  refine ⟨1, zero_lt_one, fun t ht x hx ↦ ?_⟩
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hx_pos : 0 < x := ht_inv_pos.trans_le hx
  rw [one_mul, hψ t⁻¹ ht_inv_pos, hψ x hx_pos]
  have hconc_x : ConcaveOn ℝ (Set.Ioc 0 x) φ :=
    ⟨convex_Ioc 0 x, fun _ ha _ hb _ _ hu hv huv ↦ hconc.2 ha.1 hb.1 hu hv huv⟩
  exact monotoneOn_id_div_of_concaveOn hφ hconc_x ⟨ht_inv_pos, hx⟩ ⟨hx_pos, le_rfl⟩ hx

/-! ### Hölder and logarithmic benchmark index functions -/

/-- Hölder benchmark index function `φ_p(x) = x^p` on `(0, ∞)` extended by `0` on `(-∞, 0]`. -/
noncomputable def holderIndex (p x : ℝ) : ℝ :=
  if 0 < x then x ^ p else 0

theorem holderIndex_def (p : ℝ) : holderIndex p = fun x ↦ if 0 < x then x ^ p else 0 := by rfl

@[simp]
theorem holderIndex_apply (p x : ℝ) : holderIndex p x = if 0 < x then x ^ p else 0 := by rfl

theorem holderIndex_of_pos (p : ℝ) {x : ℝ} (hx : 0 < x) : holderIndex p x = x ^ p :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem holderIndex_of_nonpos (p : ℝ) {x : ℝ} (hx : x ≤ 0) : holderIndex p x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

@[simp]
theorem indexZeroExt_holderIndex (p : ℝ) : indexZeroExt (holderIndex p) = holderIndex p := by
  ext x; by_cases hx : 0 < x <;> simp [hx]

/-- For every `p > 0`, `holderIndex p` is an index function. -/
theorem isIndexFunction_holderIndex {p : ℝ} (hp : 0 < p) :
    IsIndexFunction (holderIndex p) := by
  refine IsIndexFunction.congr ⟨fun _ hx ↦ Real.rpow_pos_of_pos hx p,
    (Real.continuous_rpow_const hp.le).continuousOn,
    fun _ hx _ _ hxy ↦ Real.rpow_lt_rpow hx.le hxy hp, ?_⟩
    (fun _ hx ↦ (holderIndex_of_pos p hx).symm)
  have hcont := (Real.continuous_rpow_const hp.le).continuousAt (x := 0)
  rw [ContinuousAt, Real.zero_rpow hp.ne'] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- For `p > 0`, `holderIndex p` is `g`-subhomogeneous with multiplier `g = holderIndex p`. -/
theorem isGSubhomogeneous_holderIndex {p : ℝ} (hp : 0 < p) :
    IsGSubhomogeneous (holderIndex p) (holderIndex p) := by
  have hidx := isIndexFunction_holderIndex hp
  refine ⟨hidx, fun _ hγ ↦ hidx.pos hγ, hidx.monotoneOn, fun _ hγ _ hx ↦ ?_⟩
  rw [holderIndex_of_pos p (mul_pos hγ hx), holderIndex_of_pos p hγ, holderIndex_of_pos p hx,
    Real.mul_rpow hγ.le hx.le]

/-- For every `p ≠ 1`, `holderIndex p` is not `g`-subhomogeneous with linear multiplier `g = id`. -/
theorem not_isGSubhomogeneous_id_holderIndex {p : ℝ} (hp : p ≠ 1) :
    ¬ IsGSubhomogeneous id (holderIndex p) := by
  rintro ⟨hidx, _, _, hsub⟩
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have h := hsub (1 / 2) (by norm_num) 1 zero_lt_one
    rw [mul_one, holderIndex_of_pos p (by norm_num), holderIndex_of_pos p zero_lt_one,
      Real.one_rpow, mul_one, id_eq] at h
    have hstrict : (1 / 2 : ℝ) ^ (1 : ℝ) < (1 / 2 : ℝ) ^ p :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hlt
    rw [Real.rpow_one] at hstrict; linarith
  · have h := hsub 2 two_pos 1 zero_lt_one
    rw [mul_one, holderIndex_of_pos p two_pos, holderIndex_of_pos p zero_lt_one,
      Real.one_rpow, mul_one, id_eq] at h
    have hstrict : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ p :=
      (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hgt
    rw [Real.rpow_one] at hstrict; linarith

/-- For every `p > 0`, `u ↦ (Real.log u / 2) ^ (-p)` is not integrable on `(1, ∞)`. -/
theorem not_integrableOn_literalHolderZeta {p : ℝ} (hp : 0 < p) :
    ¬ MeasureTheory.IntegrableOn (fun u ↦ (Real.log u / 2) ^ (-p)) (Set.Ioi 1)
        MeasureTheory.volume := by
  intro hint
  set r : ℝ := 1 / (2 * p)
  have hr_pos : 0 < r := div_pos zero_lt_one (mul_pos two_pos hp)
  set B : ℝ := max 2 ((max p 1) ^ (2 * p))
  have h1B : (1 : ℝ) ≤ B := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hintB := hint.mono_set (Set.Ioi_subset_Ioi h1B)
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun u : ℝ ↦ u ^ (-1 : ℝ))
      (MeasureTheory.volume.restrict (Set.Ioi B)) :=
    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by
      simp only [id_eq]; linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable measurableSet_Ioi
  have hdom : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioi B),
      ‖u ^ (-1 : ℝ)‖ ≤ (Real.log u / 2) ^ (-p) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu2 : 2 < u := (le_max_left 2 _).trans_lt hu
    have hu_pos : 0 < u := by linarith
    have hlog2_pos : 0 < Real.log u / 2 := half_pos (Real.log_pos (by linarith))
    have hlog_r : r * Real.log u ≤ u ^ r := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos r)
      rw [Real.log_rpow hu_pos] at h1; linarith
    have hlog_div2 : Real.log u / 2 ≤ p * u ^ r := by
      have hpr : p * (r * Real.log u) = Real.log u / 2 := by dsimp only [r]; field_simp [hp.ne']
      linarith [mul_le_mul_of_nonneg_left hlog_r hp.le]
    have hp_le_ur : p ≤ u ^ r := by
      have hmax_pos : 0 < max p 1 := lt_max_of_lt_left hp
      have hrpow := Real.rpow_lt_rpow (Real.rpow_nonneg hmax_pos.le (2 * p))
        ((le_max_right 2 _).trans_lt hu) hr_pos
      have hexp : 2 * p * r = 1 := by dsimp only [r]; field_simp [hp.ne']
      rw [← Real.rpow_mul hmax_pos.le, hexp, Real.rpow_one] at hrpow
      exact (le_max_left p 1).trans hrpow.le
    have hlog_le_u1p : Real.log u / 2 ≤ u ^ (1 / p) := calc
      Real.log u / 2 ≤ p * u ^ r := hlog_div2
      _ ≤ u ^ r * u ^ r := mul_le_mul_of_nonneg_right hp_le_ur (Real.rpow_nonneg hu_pos.le r)
      _ = u ^ (r + r) := (Real.rpow_add hu_pos r r).symm
      _ = u ^ (1 / p) := by congr 1; dsimp only [r]; field_simp [hp.ne']; ring
    have hrpow_le : (u ^ (1 / p)) ^ (-p) ≤ (Real.log u / 2) ^ (-p) := by
      rw [Real.rpow_neg (Real.rpow_nonneg hu_pos.le _), Real.rpow_neg hlog2_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlog2_pos p)
        (Real.rpow_le_rpow hlog2_pos.le hlog_le_u1p hp.le)
    have hu_neg1 : (u ^ (1 / p)) ^ (-p) = u ^ (-1 : ℝ) := by
      rw [← Real.rpow_mul hu_pos.le]; congr 1; field_simp [hp.ne']
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), ← hu_neg1]
    exact hrpow_le
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := B) (s := -1) le_rfl (hintB.mono' hmeas hdom)

/-- Sharp exponential qualification bound for `holderIndex p` (`p, σ > 0`) with optimal constant
`Cσ = (p / (exp 1 * σ)) ^ p`. -/
theorem inSourceClassConst_holderIndex {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) (M : ℝ) :
    InSourceClassConst (holderIndex p) M ((p / (Real.exp 1 * σ)) ^ p) σ := by
  have hc_pos : 0 < p / (Real.exp 1 * σ) := div_pos hp (mul_pos (Real.exp_pos 1) hσ)
  refine ⟨isIndexFunction_holderIndex hp, Real.rpow_pos_of_pos hc_pos p, hσ, fun x hx t ht ↦ ?_⟩
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  rw [holderIndex_of_pos p hx.1, holderIndex_of_pos p ht_inv_pos,
    ← Real.div_rpow hx.1.le ht_inv_pos.le p, div_inv_eq_mul]
  have hz : x * t * σ / p ≤ Real.exp (x * t * σ / p - 1) := by
    linarith [Real.add_one_le_exp (x * t * σ / p - 1)]
  have hxt_le : x * t ≤ p / (Real.exp 1 * σ) * Real.exp (x * t * σ / p) := by
    have hmul := mul_le_mul_of_nonneg_left hz (div_pos hp hσ).le
    have hlhs : p / σ * (x * t * σ / p) = x * t := by field_simp [hp.ne', hσ.ne']
    have hrhs : p / σ * Real.exp (x * t * σ / p - 1) =
        p / (Real.exp 1 * σ) * Real.exp (x * t * σ / p) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      field_simp [(Real.exp_pos 1).ne', hσ.ne']
    linarith
  calc
    (x * t) ^ p ≤ (p / (Real.exp 1 * σ) * Real.exp (x * t * σ / p)) ^ p :=
      Real.rpow_le_rpow (mul_nonneg hx.1.le ht.le) hxt_le hp.le
    _ = (p / (Real.exp 1 * σ)) ^ p * (Real.exp (x * t * σ / p)) ^ p :=
      Real.mul_rpow hc_pos.le (Real.exp_pos _).le
    _ = (p / (Real.exp 1 * σ)) ^ p * Real.exp (x * t * σ) := by
      rw [← Real.exp_mul]; congr 2; field_simp [hp.ne']

/-- Membership of `holderIndex p` in `InSourceClass` for all `p, σ > 0` and `M : ℝ`. -/
theorem inSourceClass_holderIndex {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) (M : ℝ) :
    InSourceClass (holderIndex p) M σ :=
  (inSourceClassConst_holderIndex hp hσ M).inSourceClass

/-- Membership of `holderIndex p` (`p > 0`) in `InSourceClassGZeta` with `g = holderIndex p` and
`ζ(u) = exp(-2 u^(1/p))`. -/
theorem inSourceClassGZeta_holderIndex {p : ℝ} (hp : 0 < p) :
    InSourceClassGZeta (holderIndex p) (fun u ↦ Real.exp (-2 * u ^ (1 / p))) (holderIndex p) := by
  refine ⟨isGSubhomogeneous_holderIndex hp, fun _ _ ↦ Real.exp_pos _, ?_, ?_, ?_⟩
  · intro u₁ hu₁ u₂ _ h12
    have hpow := Real.rpow_le_rpow (zero_lt_one.trans hu₁).le h12 (one_div_nonneg.mpr hp.le)
    exact Real.exp_le_exp.mpr (by linarith)
  · have hmaj : MeasureTheory.IntegrableOn (fun u : ℝ ↦ p ^ (2 * p) * u ^ (-2 : ℝ)) (Set.Ioi 1)
        MeasureTheory.volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (p ^ (2 * p))
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun u : ℝ ↦ Real.exp (-2 * u ^ (1 / p)))
        (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).continuousOn)).aestronglyMeasurable
          measurableSet_Ioi
    refine hmaj.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hy : u ^ (1 / p) ≤ p * Real.exp (u ^ (1 / p) / p) := by
      have h2 : u ^ (1 / p) / p ≤ Real.exp (u ^ (1 / p) / p) := by
        linarith [Real.add_one_le_exp (u ^ (1 / p) / p)]
      linarith [(div_le_iff₀ hp).mp h2]
    have hu2_le : u ^ (2 : ℝ) ≤ p ^ (2 * p) * Real.exp (2 * u ^ (1 / p)) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hy (mul_pos two_pos hp).le
      have hlhs : (u ^ (1 / p)) ^ (2 * p) = u ^ (2 : ℝ) := by
        rw [← Real.rpow_mul hu_pos.le]; congr 1; field_simp [hp.ne']
      have hrhs : (p * Real.exp (u ^ (1 / p) / p)) ^ (2 * p) =
          p ^ (2 * p) * Real.exp (2 * u ^ (1 / p)) := by
        rw [Real.mul_rpow hp.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; field_simp [hp.ne']
      linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg hu_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hu_pos 2)]
    calc
      Real.exp (-2 * u ^ (1 / p)) * u ^ (2 : ℝ)
          ≤ Real.exp (-2 * u ^ (1 / p)) * (p ^ (2 * p) * Real.exp (2 * u ^ (1 / p))) :=
        mul_le_mul_of_nonneg_left hu2_le (Real.exp_pos _).le
      _ = p ^ (2 * p) * (Real.exp (-2 * u ^ (1 / p)) * Real.exp (2 * u ^ (1 / p))) := by ring
      _ = p ^ (2 * p) := by
        rw [← Real.exp_add]
        have hsum : -2 * u ^ (1 / p) + 2 * u ^ (1 / p) = 0 := by ring
        rw [hsum, Real.exp_zero, mul_one]
  · intro x hx t ht _
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    rw [holderIndex_of_pos p hx, holderIndex_of_pos p ht_inv_pos,
      ← Real.div_rpow hx.le ht_inv_pos.le p, div_inv_eq_mul]
    dsimp only
    rw [← Real.rpow_mul (mul_pos hx ht).le, mul_one_div_cancel hp.ne', Real.rpow_one,
      ← Real.exp_add]
    have hsum : 2 * x * t + -2 * (x * t) = 0 := by ring
    rw [hsum, Real.exp_zero]

/-! ### Concave `C¹` logarithmic index function and exponential-tail counterexamples -/

/-- Gluing an index function `ψ` on `(0, a]` to `ψ(a) exp(x - a)` beyond `a > 0`. -/
private noncomputable def expTailGlue (ψ : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if 0 < x then if x ≤ a then ψ x else ψ a * Real.exp (x - a) else 0

private theorem isIndexFunction_expTailGlue {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) {a : ℝ}
    (ha : 0 < a) : IsIndexFunction (expTailGlue ψ a) := by
  have hψa : 0 < ψ a := hψ.pos ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [expTailGlue, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    split_ifs with hxa
    · exact hψ.pos hx
    · exact mul_pos hψa (Real.exp_pos _)
  · intro x hx
    rcases lt_trichotomy x a with hlt | hxeq | hgt
    · refine ((hψ.continuousAt hx).congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hx hlt] with y hy
      simp only [expTailGlue, hy.1, hy.2.le, ↓reduceIte]
    · subst x
      have h_union : Set.Ioc 0 a ∪ Set.Ici a = Set.Ioi 0 := by
        ext y; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ici, Set.mem_Ioi]
        exact ⟨fun h ↦ h.elim And.left ha.trans_le,
          fun hy ↦ (le_or_gt y a).imp (⟨hy, ·⟩) le_of_lt⟩
      rw [← h_union, continuousWithinAt_union]
      refine ⟨(hψ.continuousAt ha).continuousWithinAt.congr
        (fun y hy ↦ by simp only [expTailGlue, hy.1, hy.2, ↓reduceIte])
        (by simp only [expTailGlue, ha, le_refl, ↓reduceIte]), ?_⟩
      have hc : ContinuousAt (fun y : ℝ ↦ ψ a * Real.exp (y - a)) a :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_id.sub continuous_const))).continuousAt
      refine hc.continuousWithinAt.congr (fun y hy ↦ ?_) ?_
      · rcases eq_or_lt_of_le hy with rfl | hy_gt
        · simp only [expTailGlue, ha, le_refl, ↓reduceIte, sub_self, Real.exp_zero, mul_one]
        · simp only [expTailGlue, ha.trans hy_gt, not_le.mpr hy_gt, ↓reduceIte]
      · simp only [expTailGlue, ha, le_refl, ↓reduceIte, sub_self, Real.exp_zero, mul_one]
    · have hc : ContinuousAt (fun y : ℝ ↦ ψ a * Real.exp (y - a)) x :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_id.sub continuous_const))).continuousAt
      refine (hc.congr ?_).continuousWithinAt
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      simp only [expTailGlue, ha.trans hy, not_le.mpr hy, ↓reduceIte]
  · intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    by_cases hxa : x ≤ a <;> by_cases hya : y ≤ a <;>
      simp only [expTailGlue, hx0, hy0, hxa, hya, ↓reduceIte]
    · exact hψ.strictMonoOn hx hy hxy
    · exact (hψ.monotoneOn hx ha hxa).trans_lt <|
        lt_mul_of_one_lt_right hψa (Real.one_lt_exp_iff.mpr (sub_pos.mpr (not_le.mp hya)))
    · linarith [not_le.mp hxa]
    · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hψa
  · refine hψ.tendsto_zero.congr' ?_
    have hmem : Set.Ioo 0 a ∈ nhdsWithin 0 (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio a, isOpen_Iio, ha, fun _ hz ↦ ⟨hz.2, hz.1⟩⟩
    filter_upwards [hmem] with x hx
    simp only [expTailGlue, hx.1, hx.2.le, ↓reduceIte]

private theorem not_isGSubhomogeneous_expTailGlue {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) {a : ℝ}
    (ha : 0 < a) (g : ℝ → ℝ) : ¬ IsGSubhomogeneous g (expTailGlue ψ a) := by
  rintro ⟨_, _, _, hsub⟩
  set x : ℝ := max (a + 1) (g 2)
  have hxa : a < x := by linarith [le_max_left (a + 1) (g 2)]
  have hx_pos : 0 < x := ha.trans hxa
  have h2xa : a < 2 * x := by linarith
  have h := hsub 2 two_pos x hx_pos
  simp only [expTailGlue, mul_pos two_pos hx_pos, hx_pos, not_le.mpr h2xa, not_le.mpr hxa,
    ↓reduceIte] at h
  have hrew : ψ a * Real.exp (2 * x - a) = Real.exp x * (ψ a * Real.exp (x - a)) := by
    have hexp : 2 * x - a = x + (x - a) := by ring
    rw [hexp, Real.exp_add]; ring
  rw [hrew] at h
  have hexp_le : Real.exp x ≤ g 2 :=
    le_of_mul_le_mul_right h (mul_pos (hψ.pos ha) (Real.exp_pos _))
  linarith [le_max_right (a + 1) (g 2), Real.add_one_le_exp x]

/-- Disproof of literal local-covering transfer into `InSourceClassGZeta`: for every `M > 0`,
gluing an exponential tail beyond `M` to `holderIndex 1` preserves `IsCoveredBy φ ψ M` while
violating `InSourceClassGZeta g ζ φ` for all `g, ζ`. -/
theorem exists_isCoveredBy_not_inSourceClassGZeta {M : ℝ} (hM : 0 < M) :
    ∃ φ ψ g₀ ζ₀ : ℝ → ℝ,
      IsIndexFunction φ ∧ InSourceClassGZeta g₀ ζ₀ ψ ∧ IsCoveredBy φ ψ M ∧
        ∀ g ζ : ℝ → ℝ, ¬ InSourceClassGZeta g ζ φ := by
  have hψ := isIndexFunction_holderIndex (p := 1) zero_lt_one
  refine ⟨expTailGlue (holderIndex 1) M, holderIndex 1, holderIndex 1,
    fun u ↦ Real.exp (-2 * u ^ (1 / (1 : ℝ))), isIndexFunction_expTailGlue hψ hM,
    inSourceClassGZeta_holderIndex zero_lt_one, ?_,
    fun g _ hgz ↦ not_isGSubhomogeneous_expTailGlue hψ hM g hgz.isGSubhomogeneous⟩
  refine ⟨1, zero_lt_one, M⁻¹, inv_pos.mpr hM, fun t ht x hx ↦ ?_⟩
  have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr ((inv_pos.mpr hM).trans_le ht)
  have ht_inv_le : t⁻¹ ≤ M := by simpa using inv_anti₀ (inv_pos.mpr hM) ht
  have hx_pos : 0 < x := ht_inv_pos.trans_le hx.1
  have hpos_ne : ∀ y > 0, holderIndex 1 y ≠ 0 := fun _ hy ↦ hψ.ne_zero hy
  simp only [expTailGlue, ht_inv_pos, ht_inv_le, hx_pos, hx.2, ↓reduceIte, one_mul,
    div_self (hpos_ne t⁻¹ ht_inv_pos), div_self (hpos_ne x hx_pos), le_refl]

/-- Logarithmic benchmark index function `(log(1/x))^(-μ)` on `(0, exp(-μ - 1)]`, extended by its
`C¹` linear tangent line for `x > exp(-μ - 1)` and by `0` on `(-∞, 0]`. -/
noncomputable def concaveLogIndex (μ x : ℝ) : ℝ :=
  if 0 < x then
    if x ≤ Real.exp (-μ - 1) then (Real.log (1 / x)) ^ (-μ)
    else (μ + 1) ^ (-μ) +
      μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1) * (x - Real.exp (-μ - 1))
  else 0

theorem concaveLogIndex_def (μ : ℝ) :
    concaveLogIndex μ = fun x ↦
      if 0 < x then
        if x ≤ Real.exp (-μ - 1) then (Real.log (1 / x)) ^ (-μ)
        else (μ + 1) ^ (-μ) +
          μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1) * (x - Real.exp (-μ - 1))
      else 0 := by rfl

@[simp]
theorem concaveLogIndex_apply (μ x : ℝ) :
    concaveLogIndex μ x =
      if 0 < x then
        if x ≤ Real.exp (-μ - 1) then (Real.log (1 / x)) ^ (-μ)
        else (μ + 1) ^ (-μ) +
          μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1) * (x - Real.exp (-μ - 1))
      else 0 := by rfl

theorem concaveLogIndex_of_nonpos (μ : ℝ) {x : ℝ} (hx : x ≤ 0) : concaveLogIndex μ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem concaveLogIndex_of_mem_Ioc (μ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioc 0 (Real.exp (-μ - 1))) :
    concaveLogIndex μ x = (Real.log (1 / x)) ^ (-μ) := by
  have hx0 : 0 < x := hx.1
  simp only [concaveLogIndex_apply, hx0, hx.2, ↓reduceIte]

theorem concaveLogIndex_of_gt (μ : ℝ) {x : ℝ} (hx : Real.exp (-μ - 1) < x) :
    concaveLogIndex μ x = (μ + 1) ^ (-μ) +
      μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1) * (x - Real.exp (-μ - 1)) := by
  simp only [concaveLogIndex_apply, (Real.exp_pos _).trans hx, not_le.mpr hx, ↓reduceIte]

@[simp]
theorem indexZeroExt_concaveLogIndex (μ : ℝ) :
    indexZeroExt (concaveLogIndex μ) = concaveLogIndex μ := by
  ext x; by_cases hx : 0 < x <;> simp [hx]

private theorem log_one_div_exp_neg_add_one (μ : ℝ) :
    Real.log (1 / Real.exp (-μ - 1)) = μ + 1 := by
  have h : 1 / Real.exp (-μ - 1) = Real.exp (μ + 1) := by
    rw [one_div, ← Real.exp_neg]; congr 1; ring
  rw [h, Real.log_exp]

private theorem hasDerivAt_log_inv_rpow {μ x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun y : ℝ ↦ (Real.log (1 / y)) ^ (-μ))
      (μ / (x * (Real.log (1 / x)) ^ (μ + 1))) x := by
  have hlog_pos : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx0).mpr hx1)
  have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 / y)) (-x⁻¹) x := by
    have hcongr : (fun y : ℝ ↦ Real.log (1 / y)) = fun y : ℝ ↦ -Real.log y := by
      ext y; rw [one_div, Real.log_inv]
    exact hcongr ▸ (Real.hasDerivAt_log hx0.ne').neg
  refine ((Real.hasDerivAt_rpow_const (p := -μ) (Or.inl hlog_pos.ne')).comp x hd_log).congr_deriv
    ?_
  have hneg : -μ - 1 = -(μ + 1) := by ring
  rw [hneg, Real.rpow_neg hlog_pos.le]
  field_simp [hx0.ne', (Real.rpow_pos_of_pos hlog_pos (μ + 1)).ne']

private noncomputable def concaveLogIndexDeriv (μ x : ℝ) : ℝ :=
  if x ≤ Real.exp (-μ - 1) then μ / (x * (Real.log (1 / x)) ^ (μ + 1))
  else μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1)

private theorem hasDerivAt_concaveLogIndex {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    HasDerivAt (concaveLogIndex μ) (concaveLogIndexDeriv μ x) x := by
  set a : ℝ := Real.exp (-μ - 1)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog_a : Real.log (1 / a) = μ + 1 := log_one_div_exp_neg_add_one μ
  have hslope_eq :
      μ / (a * (Real.log (1 / a)) ^ (μ + 1)) = μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1) := by
    have ha_inv : a⁻¹ = Real.exp (μ + 1) := by
      dsimp only [a]; rw [← Real.exp_neg]; congr 1; ring
    have hpow_inv : ((μ + 1) ^ (μ + 1))⁻¹ = (μ + 1) ^ (-μ - 1) := by
      rw [← Real.rpow_neg (by linarith)]; congr 1; ring
    rw [hlog_a, div_eq_mul_inv, mul_inv, ha_inv, hpow_inv]; ring
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · have hd := hasDerivAt_log_inv_rpow (μ := μ) hx (hlt.trans ha_lt1)
    have hev : concaveLogIndex μ =ᶠ[nhds x] fun y ↦ (Real.log (1 / y)) ^ (-μ) := by
      filter_upwards [Ioo_mem_nhds hx hlt] with y hy
      exact concaveLogIndex_of_mem_Ioc μ ⟨hy.1, hy.2.le⟩
    simpa only [concaveLogIndexDeriv, a, hlt.le, ↓reduceIte] using hd.congr_of_eventuallyEq hev
  · have h_union : Set.Ioc 0 a ∪ Set.Ici a = Set.Ioi 0 := by
      ext y; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ici, Set.mem_Ioi]
      exact ⟨fun h ↦ h.elim And.left ha_pos.trans_le,
        fun hy ↦ (le_or_gt y a).imp (⟨hy, ·⟩) le_of_lt⟩
    have hd_left :
        HasDerivWithinAt (concaveLogIndex μ) (concaveLogIndexDeriv μ a) (Set.Ioc 0 a) a := by
      have hd := (hasDerivAt_log_inv_rpow (μ := μ) ha_pos ha_lt1).hasDerivWithinAt
        (s := Set.Ioc 0 a)
      have hd' := hd.congr (fun _ hy ↦ concaveLogIndex_of_mem_Ioc μ hy)
        (concaveLogIndex_of_mem_Ioc μ ⟨ha_pos, le_rfl⟩)
      simpa only [concaveLogIndexDeriv, a, le_refl, ↓reduceIte] using hd'
    have hd_right :
        HasDerivWithinAt (concaveLogIndex μ) (concaveLogIndexDeriv μ a) (Set.Ici a) a := by
      set s : ℝ := μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1)
      have hd_aff : HasDerivAt (fun y : ℝ ↦ (μ + 1) ^ (-μ) + s * (y - a)) s a := by
        simpa using ((hasDerivAt_id a).sub_const a).const_mul s |>.const_add ((μ + 1) ^ (-μ))
      have hval_ca : concaveLogIndex μ a = (μ + 1) ^ (-μ) := by
        rw [concaveLogIndex_of_mem_Ioc μ ⟨ha_pos, le_rfl⟩, hlog_a]
      have hd' : HasDerivWithinAt (concaveLogIndex μ) s (Set.Ici a) a :=
        (hd_aff.hasDerivWithinAt (s := Set.Ici a)).congr (fun y hy ↦ by
          rcases eq_or_lt_of_le hy with rfl | hy_gt
          · rw [hval_ca, sub_self, mul_zero, add_zero]
          · exact concaveLogIndex_of_gt μ hy_gt) (by rw [hval_ca, sub_self, mul_zero, add_zero])
      have hderiv_a : concaveLogIndexDeriv μ a = s := by
        simp only [concaveLogIndexDeriv, a, le_refl, ↓reduceIte]; exact hslope_eq
      exact hderiv_a ▸ hd'
    exact (hd_left.union hd_right).hasDerivAt (h_union.symm ▸ isOpen_Ioi.mem_nhds ha_pos)
  · set s : ℝ := μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1)
    have hd_aff : HasDerivAt (fun y : ℝ ↦ (μ + 1) ^ (-μ) + s * (y - a)) s x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul s |>.const_add ((μ + 1) ^ (-μ))
    have hev : concaveLogIndex μ =ᶠ[nhds x] fun y ↦ (μ + 1) ^ (-μ) + s * (y - a) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact concaveLogIndex_of_gt μ hy
    simpa only [concaveLogIndexDeriv, a, s, not_le.mpr hgt, ↓reduceIte] using
      hd_aff.congr_of_eventuallyEq hev

/-- For every `μ > 0`, `concaveLogIndex μ` is an index function. -/
theorem isIndexFunction_concaveLogIndex {μ : ℝ} (hμ : 0 < μ) :
    IsIndexFunction (concaveLogIndex μ) := by
  have ha_lt1 : Real.exp (-μ - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcont : ContinuousOn (concaveLogIndex μ) (Set.Ioi 0) :=
    fun _ hx ↦ (hasDerivAt_concaveLogIndex hμ hx).differentiableAt.continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn (concaveLogIndex μ) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
    rw [isOpen_Ioi.interior_eq]
    intro x hx
    rw [(hasDerivAt_concaveLogIndex hμ hx).deriv]
    dsimp only [concaveLogIndexDeriv]
    split_ifs with hxa
    · exact div_pos hμ (mul_pos hx (Real.rpow_pos_of_pos
        (Real.log_pos ((one_lt_div hx).mpr (hxa.trans_lt ha_lt1))) _))
    · exact mul_pos (mul_pos hμ (Real.exp_pos _)) (Real.rpow_pos_of_pos (by linarith) _)
  have htend : Filter.Tendsto (concaveLogIndex μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine ((tendsto_rpow_neg_atTop hμ).comp
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).congr' ?_
    have hmem : Set.Ioo 0 (Real.exp (-μ - 1)) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio (Real.exp (-μ - 1)), isOpen_Iio, Real.exp_pos _,
        fun _ hz ↦ ⟨hz.2, hz.1⟩⟩
    filter_upwards [hmem] with x hx
    simp only [Function.comp_apply, concaveLogIndex_of_mem_Ioc μ ⟨hx.1, hx.2.le⟩, one_div]
  refine ⟨fun x hx ↦ ?_, hcont, hstrict, htend⟩
  rcases le_or_gt x (Real.exp (-μ - 1)) with hxa | hxa
  · rw [concaveLogIndex_of_mem_Ioc μ ⟨hx, hxa⟩]
    exact Real.rpow_pos_of_pos (Real.log_pos ((one_lt_div hx).mpr (hxa.trans_lt ha_lt1))) _
  · rw [concaveLogIndex_of_gt μ hxa]
    exact add_pos (Real.rpow_pos_of_pos (by linarith) _)
      (mul_pos (mul_pos (mul_pos hμ (Real.exp_pos _)) (Real.rpow_pos_of_pos (by linarith) _))
        (sub_pos.mpr hxa))

/-- Disproof of arbitrary index-function extensions in the logarithmic source family: for every
`μ > 0`, gluing an exponential tail beyond `exp(-μ - 1)` produces an index function agreeing with
`(log(1/x))^(-μ)` on `(0, exp(-μ - 1)]` outside `InSourceClassGZeta g ζ` for all `g, ζ`. -/
theorem exists_logIndexExt_not_inSourceClassGZeta {μ : ℝ} (hμ : 0 < μ) :
    ∃ φ : ℝ → ℝ,
      IsIndexFunction φ ∧
        (∀ x ∈ Set.Ioc 0 (Real.exp (-μ - 1)), φ x = (Real.log (1 / x)) ^ (-μ)) ∧
        ∀ g ζ : ℝ → ℝ, ¬ InSourceClassGZeta g ζ φ := by
  have hidx := isIndexFunction_concaveLogIndex hμ
  have ha : 0 < Real.exp (-μ - 1) := Real.exp_pos _
  refine ⟨expTailGlue (concaveLogIndex μ) (Real.exp (-μ - 1)),
    isIndexFunction_expTailGlue hidx ha, fun x hx ↦ ?_,
    fun g _ hgz ↦ not_isGSubhomogeneous_expTailGlue hidx ha g hgz.isGSubhomogeneous⟩
  have hx0 : 0 < x := hx.1
  simp only [expTailGlue, hx0, hx.2, ↓reduceIte, concaveLogIndex_of_mem_Ioc μ hx]

/-- For every `μ > 0`, `concaveLogIndex μ` is globally concave on `(0, ∞)`. -/
theorem concaveOn_Ioi_concaveLogIndex {μ : ℝ} (hμ : 0 < μ) :
    ConcaveOn ℝ (Set.Ioi 0) (concaveLogIndex μ) := by
  set a : ℝ := Real.exp (-μ - 1)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog_a : Real.log (1 / a) = μ + 1 := log_one_div_exp_neg_add_one μ
  have hdiff_on : DifferentiableOn ℝ (concaveLogIndex μ) (interior (Set.Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    exact fun _ hx ↦ (hasDerivAt_concaveLogIndex hμ hx).differentiableAt.differentiableWithinAt
  set q : ℝ → ℝ := fun x ↦ x * (Real.log (1 / x)) ^ (μ + 1)
  have hq_deriv : ∀ x ∈ Set.Ioo 0 a,
      HasDerivAt q ((Real.log (1 / x)) ^ μ * (Real.log (1 / x) - (μ + 1))) x := by
    intro x hx
    have hlog_pos : 0 < Real.log (1 / x) :=
      Real.log_pos ((one_lt_div hx.1).mpr (hx.2.trans ha_lt1))
    have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 / y)) (-x⁻¹) x := by
      have hcongr : (fun y : ℝ ↦ Real.log (1 / y)) = fun y : ℝ ↦ -Real.log y := by
        ext y; rw [one_div, Real.log_inv]
      exact hcongr ▸ (Real.hasDerivAt_log hx.1.ne').neg
    have hd_pow := (Real.hasDerivAt_rpow_const (p := μ + 1) (Or.inl hlog_pos.ne')).comp x hd_log
    refine ((hasDerivAt_id x).mul hd_pow).congr_deriv ?_
    have h1 : (Real.log (1 / x)) ^ (μ + 1 - 1) = (Real.log (1 / x)) ^ μ := by congr 1; ring
    have h2 : (Real.log (1 / x)) ^ (μ + 1) = (Real.log (1 / x)) ^ μ * Real.log (1 / x) :=
      Real.rpow_add_one hlog_pos.ne' μ
    simp only [id_eq, Function.comp_apply]
    rw [h1, h2]; field_simp [hx.1.ne']; ring
  have hq_cont : ContinuousOn q (Set.Ioc 0 a) := by
    intro x hx
    have hlog_pos : 0 < Real.log (1 / x) :=
      Real.log_pos ((one_lt_div hx.1).mpr (hx.2.trans_lt ha_lt1))
    have hc_log : ContinuousAt (fun y : ℝ ↦ Real.log (1 / y)) x :=
      (Real.continuousAt_log (one_div_ne_zero hx.1.ne')).comp
        (continuousAt_const.div continuousAt_id hx.1.ne')
    exact (continuousAt_id.mul (hc_log.rpow_const (Or.inl hlog_pos.ne'))).continuousWithinAt
  have hq_mono : MonotoneOn q (Set.Ioc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 a) hq_cont ?_ ?_
    · rw [interior_Ioc]
      exact fun x hx ↦ (hq_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hq_deriv x hx).deriv]
      have hlog_gt : μ + 1 < Real.log (1 / x) :=
        hlog_a ▸ Real.log_lt_log (div_pos zero_lt_one ha_pos) (one_div_lt_one_div_of_lt hx.1 hx.2)
      exact mul_nonneg (Real.rpow_nonneg (by linarith) μ) (by linarith)
  have hqa_eq : μ / q a = μ * Real.exp (μ + 1) * (μ + 1) ^ (-μ - 1) := by
    have ha_inv : a⁻¹ = Real.exp (μ + 1) := by
      dsimp only [a]; rw [← Real.exp_neg]; congr 1; ring
    have hpow_inv : ((μ + 1) ^ (μ + 1))⁻¹ = (μ + 1) ^ (-μ - 1) := by
      rw [← Real.rpow_neg (by linarith)]; congr 1; ring
    dsimp only [q]; rw [hlog_a, div_eq_mul_inv, mul_inv, ha_inv, hpow_inv]; ring
  have hq_pos : ∀ x ∈ Set.Ioc 0 a, 0 < q x := fun x hx ↦
    mul_pos hx.1 (Real.rpow_pos_of_pos
      (Real.log_pos ((one_lt_div hx.1).mpr (hx.2.trans_lt ha_lt1))) _)
  have h_anti : AntitoneOn (deriv (concaveLogIndex μ)) (interior (Set.Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(hasDerivAt_concaveLogIndex hμ hx).deriv, (hasDerivAt_concaveLogIndex hμ hy).deriv]
    by_cases hxa : x ≤ a <;> by_cases hya : y ≤ a <;>
      simp only [concaveLogIndexDeriv, a, hxa, hya, ↓reduceIte]
    · exact div_le_div_of_nonneg_left hμ.le (hq_pos x ⟨hx, hxa⟩)
        (hq_mono ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy)
    · rw [← hqa_eq]
      exact div_le_div_of_nonneg_left hμ.le (hq_pos x ⟨hx, hxa⟩)
        (hq_mono ⟨hx, hxa⟩ ⟨ha_pos, le_rfl⟩ hxa)
    · linarith [not_le.mp hxa]
    · exact le_rfl
  exact h_anti.concaveOn_of_deriv (convex_Ioi 0) (isIndexFunction_concaveLogIndex hμ).continuousOn
    hdiff_on

/-- Global covering of `concaveLogIndex μ` (`μ > 0`) by `holderIndex 1`. -/
theorem isGloballyCoveredBy_holderIndex_one_concaveLogIndex {μ : ℝ} (hμ : 0 < μ) :
    IsGloballyCoveredBy (concaveLogIndex μ) (holderIndex 1) :=
  isGloballyCoveredBy_of_concaveOn_Ioi (isIndexFunction_concaveLogIndex hμ)
    (concaveOn_Ioi_concaveLogIndex hμ) (fun x hx ↦ by rw [holderIndex_of_pos 1 hx, Real.rpow_one])

/-- Membership of `concaveLogIndex μ` in `InSourceClass` for all `μ, σ > 0` and `M : ℝ`. -/
theorem inSourceClass_concaveLogIndex {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (M : ℝ) :
    InSourceClass (concaveLogIndex μ) M σ :=
  inSourceClass_of_isCoveredBy (isIndexFunction_concaveLogIndex hμ)
    (inSourceClass_holderIndex zero_lt_one hσ M)
    ((isGloballyCoveredBy_holderIndex_one_concaveLogIndex hμ).isCoveredBy M)

/-- Membership of `concaveLogIndex μ` (`μ > 0`) in `InSourceClassGZeta` for suitable `(g, ζ)`. -/
theorem exists_inSourceClassGZeta_concaveLogIndex {μ : ℝ} (hμ : 0 < μ) :
    ∃ g ζ : ℝ → ℝ, InSourceClassGZeta g ζ (concaveLogIndex μ) :=
  exists_inSourceClassGZeta_of_isGloballyCoveredBy (isIndexFunction_concaveLogIndex hμ)
    (inSourceClassGZeta_holderIndex zero_lt_one)
    (isGloballyCoveredBy_holderIndex_one_concaveLogIndex hμ)

end Papers.arxiv_2201_09411
