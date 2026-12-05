module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Woess, "Some old and basic facts
   about random walks on groups", arXiv:2209.00319, https://arxiv.org/abs/2209.00319. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Sequences
public import Papers.arxiv_2209_00319.RatioLimit
public import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Pointwise Relative Compactness, Harmonic Limit Measures, and Ratio Limit Theorem 2

This module formalizes the second half of Section 3 (`\label{sec:specrad}`, equation
`\eqref{eq:conv}` and Theorem 2 `\label{thm:2}`) of Wolfgang Woess's note on random walks on
countable discrete groups (`arXiv:2209.00319`):
* the normalized ratio sequence `normalizedWalkRatio μ n x = μ^{(n)}(x) / μ^{(n)}(1)` and the
  corresponding purely atomic normalized measures `normalizedWalkMeasure μ n`;
* pointwise boundedness and sequential compactness (`normalizedWalkRatio_bddAbove`,
  `exists_strictMono_tendsto_normalizedWalkRatio`) of `(normalizedWalkMeasure μ n)_{n ∈ ℕ}` in the
  topology of pointwise convergence for irreducible aperiodic walks;
* the convolution eigen-equation `\eqref{eq:conv}`
  (`μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν`) and its equivalence
  (`satisfiesConvEigenEq_iff_isRhoHarmonic`) with `ρ(μ)`-harmonicity of `h(x) = ν(x⁻¹)`
  (`IsRhoHarmonic`), together with the proof that every pointwise subsequential limit measure
  satisfies `\eqref{eq:conv}` when `atomSupport μ` is finite
  (`tendsto_normalizedWalkRatio_conv_eq`);
* Theorem 2: convergence of `μ^{(n)}(x) / μ^{(n)}(1)` to `ν(x)` for all `x : Γ`
  whenever every pointwise subsequential limit satisfies property `P` and there is a unique
  normalized positive solution `ν` of `\eqref{eq:conv}` satisfying `P` (`thm_2`, and the
  unconstrained-`P` specialization `thm_2_unique_solution`);
* a concrete `[Nontrivial]` witness on `Multiplicative (ZMod 2)` (`exists_nontrivial_zmod2_thm_2`).

## Main declarations

* `Papers.arxiv_2209_00319.normalizedWalkRatio`,
  `Papers.arxiv_2209_00319.atomicMeasureOfWeight`,
  `Papers.arxiv_2209_00319.normalizedWalkMeasure`.
* `Papers.arxiv_2209_00319.normalizedWalkRatio_bddAbove`,
  `Papers.arxiv_2209_00319.exists_strictMono_tendsto_normalizedWalkRatio`.
* `Papers.arxiv_2209_00319.IsRhoHarmonic`,
  `Papers.arxiv_2209_00319.satisfiesConvEigenEq_iff_isRhoHarmonic`,
  `Papers.arxiv_2209_00319.tendsto_normalizedWalkRatio_conv_eq`.
* `Papers.arxiv_2209_00319.thm_2`,
  `Papers.arxiv_2209_00319.thm_2_unique_solution`.
* `Papers.arxiv_2209_00319.exists_nontrivial_zmod2_thm_2`.

## Source correspondence

* `main.tex` (`arXiv:2209.00319`):
  * Section 3 (`\label{sec:specrad}`, lines 581–596): pointwise relative compactness of
    `(\mu^{(n)} / \mu^{(n)}(e))_{n \in \mathbb{N}}`
    (`exists_strictMono_tendsto_normalizedWalkRatio`), the convolution equation `\eqref{eq:conv}`
    (`tendsto_normalizedWalkRatio_conv_eq`), and equivalence with `\rho(\mu)`-harmonicity of
    `h(x) = \nu(x^{-1})` (`IsRhoHarmonic`, `satisfiesConvEigenEq_iff_isRhoHarmonic`).
  * Theorem 2: `thm_2` (and `thm_2_unique_solution`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2209_00319

/-! ### Normalized ratio functions and purely atomic measures -/

section NormalizedMeasure

/-- The normalized `n`-step mass ratio `((mconvolutionPower μ n) {x}).toReal /
((mconvolutionPower μ n) {1}).toReal`. -/
@[expose] noncomputable def normalizedWalkRatio {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (n : ℕ) (x : Γ) : ℝ :=
  ((mconvolutionPower μ n) {x}).toReal / ((mconvolutionPower μ n) {1}).toReal

/-- Defining identity of `normalizedWalkRatio`. -/
theorem normalizedWalkRatio_def {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (n : ℕ) (x : Γ) :
    normalizedWalkRatio μ n x =
      ((mconvolutionPower μ n) {x}).toReal / ((mconvolutionPower μ n) {1}).toReal := rfl

/-- `normalizedWalkRatio` is everywhere nonnegative. -/
theorem normalizedWalkRatio_nonneg {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (n : ℕ) (x : Γ) :
    0 ≤ normalizedWalkRatio μ n x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- At the identity element `1`, `normalizedWalkRatio` equals `1` whenever the return mass is
positive. -/
theorem normalizedWalkRatio_one_of_pos {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    {μ : Measure Γ} [IsFiniteMeasure μ] {n : ℕ}
    (hpos : 0 < (mconvolutionPower μ n) {1}) :
    normalizedWalkRatio μ n 1 = 1 :=
  div_self ((toReal_mconvolutionPower_pos_iff μ n {1}).mpr hpos).ne'

/-- The purely atomic measure assigning mass `ENNReal.ofReal (w x)` to each point `x`. -/
@[expose] noncomputable def atomicMeasureOfWeight {α : Type*} [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  Measure.sum fun x : α ↦ ENNReal.ofReal (w x) • Measure.dirac x

/-- Defining identity of `atomicMeasureOfWeight`. -/
theorem atomicMeasureOfWeight_def {α : Type*} [MeasurableSpace α] (w : α → ℝ) :
    atomicMeasureOfWeight w = Measure.sum fun x : α ↦ ENNReal.ofReal (w x) • Measure.dirac x := rfl

/-- `atomicMeasureOfWeight w` is s-finite on any countable measurable space. -/
instance instSFiniteAtomicMeasureOfWeight {α : Type*} [Countable α] [MeasurableSpace α]
    (w : α → ℝ) : SFinite (atomicMeasureOfWeight w) := by
  rw [atomicMeasureOfWeight_def]
  infer_instance

/-- Singleton evaluation of `atomicMeasureOfWeight w` when singletons are measurable. -/
@[simp]
theorem atomicMeasureOfWeight_apply_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (x : α) :
    (atomicMeasureOfWeight w) {x} = ENNReal.ofReal (w x) := by
  rw [atomicMeasureOfWeight_def, Measure.sum_apply _ (measurableSet_singleton x), tsum_eq_single x]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton x)]
  · intro y hy
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy), mul_zero]

/-- Real-valued singleton evaluation of `atomicMeasureOfWeight w` for nonnegative weights. -/
theorem toReal_atomicMeasureOfWeight_apply_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} {x : α} (hw : 0 ≤ w x) :
    ((atomicMeasureOfWeight w) {x}).toReal = w x := by
  rw [atomicMeasureOfWeight_apply_singleton, ENNReal.toReal_ofReal hw]

/-- Every singleton has finite measure under `atomicMeasureOfWeight w`. -/
theorem atomicMeasureOfWeight_apply_singleton_ne_top {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (x : α) :
    (atomicMeasureOfWeight w) {x} ≠ ∞ := by
  rw [atomicMeasureOfWeight_apply_singleton]
  exact ENNReal.ofReal_ne_top

/-- Every singleton with strictly positive weight receives strictly positive mass under
`atomicMeasureOfWeight w`. -/
theorem atomicMeasureOfWeight_apply_singleton_pos {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {w : α → ℝ} {x : α} (hw : 0 < w x) :
    0 < (atomicMeasureOfWeight w) {x} := by
  rw [atomicMeasureOfWeight_apply_singleton]
  exact ENNReal.ofReal_pos.mpr hw

/-- The normalized `n`-step walk measure `μ^{(n)} / μ^{(n)}(1)`. -/
@[expose] noncomputable def normalizedWalkMeasure {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (n : ℕ) : Measure Γ :=
  atomicMeasureOfWeight (normalizedWalkRatio μ n)

/-- Defining identity of `normalizedWalkMeasure`. -/
theorem normalizedWalkMeasure_def {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (n : ℕ) :
    normalizedWalkMeasure μ n = atomicMeasureOfWeight (normalizedWalkRatio μ n) := rfl

/-- `normalizedWalkMeasure μ n` is s-finite on any countable group. -/
instance instSFiniteNormalizedWalkMeasure {Γ : Type*} [Group Γ] [Countable Γ]
    [MeasurableSpace Γ] (μ : Measure Γ) (n : ℕ) : SFinite (normalizedWalkMeasure μ n) := by
  rw [normalizedWalkMeasure_def]
  infer_instance

/-- Singleton evaluation of `normalizedWalkMeasure μ n`. -/
@[simp]
theorem normalizedWalkMeasure_apply_singleton {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] (μ : Measure Γ) (n : ℕ) (x : Γ) :
    (normalizedWalkMeasure μ n) {x} = ENNReal.ofReal (normalizedWalkRatio μ n x) :=
  atomicMeasureOfWeight_apply_singleton _ x

/-- Real-valued singleton evaluation of `normalizedWalkMeasure μ n` recovers
`normalizedWalkRatio μ n x`. -/
theorem toReal_normalizedWalkMeasure_apply_singleton {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] (μ : Measure Γ) (n : ℕ) (x : Γ) :
    ((normalizedWalkMeasure μ n) {x}).toReal = normalizedWalkRatio μ n x :=
  toReal_atomicMeasureOfWeight_apply_singleton (normalizedWalkRatio_nonneg μ n x)

end NormalizedMeasure

/-! ### Pointwise boundedness and relative compactness -/

section RelativeCompactness

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- For an irreducible aperiodic probability walk, the `k`-step ratio
`μ^{(n + k)}(x) / μ^{(n)}(x)` converges to `(walkSpectralRadius μ) ^ k` for every `k : ℕ` and
`x : Γ`. -/
theorem IsAperiodicWalk.tendsto_mconvolutionPower_add_div_mconvolutionPower
    {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) (k : ℕ) (x : Γ) :
    Tendsto (fun n : ℕ ↦
      ((mconvolutionPower μ (n + k)) {x}).toReal / ((mconvolutionPower μ n) {x}).toReal)
      atTop (𝓝 ((walkSpectralRadius μ) ^ k)) := by
  induction k with
  | zero =>
    have hev : (fun n : ℕ ↦
        ((mconvolutionPower μ (n + 0)) {x}).toReal / ((mconvolutionPower μ n) {x}).toReal) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [IsAperiodicWalk.eventually_pos_mconvolutionPower ha hirr x] with n hn
      have hpos : 0 < ((mconvolutionPower μ n) {x}).toReal :=
        (toReal_mconvolutionPower_pos_iff μ n {x}).mpr hn
      simp [hpos.ne']
    rw [pow_zero]
    exact tendsto_const_nhds.congr' hev.symm
  | succ k ih =>
    have hstep : Tendsto (fun n : ℕ ↦
        ((mconvolutionPower μ (n + k + 1)) {x}).toReal / ((mconvolutionPower μ (n + k)) {x}).toReal)
        atTop (𝓝 (walkSpectralRadius μ)) :=
      (IsAperiodicWalk.tendsto_div_mconvolutionPower ha hirr x).comp (tendsto_add_atTop_nat k)
    have hmul := hstep.mul ih
    rw [← pow_succ'] at hmul
    have hev_pos : ∀ᶠ n in atTop, 0 < ((mconvolutionPower μ (n + k)) {x}).toReal := by
      filter_upwards [(tendsto_add_atTop_nat k).eventually
        (IsAperiodicWalk.eventually_pos_mconvolutionPower ha hirr x)] with n hn
      exact (toReal_mconvolutionPower_pos_iff μ (n + k) {x}).mpr hn
    refine hmul.congr' ?_
    filter_upwards [hev_pos] with n hn
    rw [Nat.add_succ, ← Nat.succ_add, Nat.add_right_comm n 1 k, Nat.add_assoc n k 1]
    exact div_mul_div_cancel₀ hn.ne'

/-- For an irreducible aperiodic probability walk, the sequence `(normalizedWalkRatio μ n x)_{n}`
is bounded above at every group element `x : Γ`. -/
theorem IsAperiodicWalk.normalizedWalkRatio_bddAbove
    {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) (x : Γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, normalizedWalkRatio μ n x ≤ M := by
  obtain ⟨k, _, hk⟩ := hirr.exists_pos_mconvolutionPower x⁻¹
  have hc_pos : 0 < ((mconvolutionPower μ k) {x⁻¹}).toReal :=
    (toReal_mconvolutionPower_pos_iff μ k {x⁻¹}).mpr hk
  have hbnd_top :=
    (IsAperiodicWalk.tendsto_mconvolutionPower_add_div_mconvolutionPower ha hirr k 1).bddAbove_range
  obtain ⟨B, hB⟩ := hbnd_top
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr)
  let M_init : ℝ := ∑ i ∈ Finset.range N₀, normalizedWalkRatio μ i x
  let M : ℝ := max 0 (max M_init (((mconvolutionPower μ k) {x⁻¹}).toReal⁻¹ * B))
  refine ⟨M, le_max_left 0 _, fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
    have hle_sum : normalizedWalkRatio μ n x ≤ M_init :=
      Finset.single_le_sum (fun i _ ↦ normalizedWalkRatio_nonneg μ i x) hmem
    exact hle_sum.trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hn
    have h1_pos : 0 < ((mconvolutionPower μ n) {1}).toReal :=
      (toReal_mconvolutionPower_pos_iff μ n {1}).mpr (hN₀ n hn)
    have hsuper : ((mconvolutionPower μ n) {x}).toReal * ((mconvolutionPower μ k) {x⁻¹}).toReal ≤
        ((mconvolutionPower μ (n + k)) {1}).toReal := by
      simpa using toReal_mul_le_toReal_mconvolutionPower_add μ n k x x⁻¹
    have hdiv1 : ((mconvolutionPower μ n) {x}).toReal ≤
        ((mconvolutionPower μ k) {x⁻¹}).toReal⁻¹ * ((mconvolutionPower μ (n + k)) {1}).toReal := by
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos]
      exact hsuper
    have hdiv2 : normalizedWalkRatio μ n x ≤
        ((mconvolutionPower μ k) {x⁻¹}).toReal⁻¹ *
          (((mconvolutionPower μ (n + k)) {1}).toReal / ((mconvolutionPower μ n) {1}).toReal) := by
      rw [normalizedWalkRatio_def, div_le_iff₀ h1_pos, mul_assoc,
        div_mul_cancel₀ _ h1_pos.ne']
      exact hdiv1
    have hBr :
        ((mconvolutionPower μ (n + k)) {1}).toReal / ((mconvolutionPower μ n) {1}).toReal ≤ B :=
      hB ⟨n, rfl⟩
    have hprod : ((mconvolutionPower μ k) {x⁻¹}).toReal⁻¹ *
        (((mconvolutionPower μ (n + k)) {1}).toReal / ((mconvolutionPower μ n) {1}).toReal) ≤
        ((mconvolutionPower μ k) {x⁻¹}).toReal⁻¹ * B :=
      mul_le_mul_of_nonneg_left hBr (inv_nonneg.mpr hc_pos.le)
    exact (hdiv2.trans hprod).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Pointwise relative compactness of `(normalizedWalkRatio μ n)_{n}`: for an irreducible aperiodic
probability walk on a countable group `Γ`, every subsequence `ψ` admits a further strictly
increasing subsequence along which `normalizedWalkRatio μ (ψ (α k))` converges pointwise on `Γ` to
a strictly positive limit function `r` with `r 1 = 1`. -/
theorem IsAperiodicWalk.exists_strictMono_tendsto_normalizedWalkRatio
    {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (α : ℕ → ℕ) (r : Γ → ℝ),
      StrictMono α ∧
      (∀ x : Γ, Tendsto (fun k : ℕ ↦ normalizedWalkRatio μ (ψ (α k)) x) atTop (𝓝 (r x))) ∧
      r 1 = 1 ∧
      (∀ x : Γ, 0 < r x) := by
  choose M _ hM using fun x : Γ ↦ IsAperiodicWalk.normalizedWalkRatio_bddAbove ha hirr x
  let K : Set (Γ → ℝ) := Set.univ.pi fun x ↦ Set.Icc 0 (M x)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ m : ℕ, normalizedWalkRatio μ (ψ m) ∈ K := fun m x _ ↦
    ⟨normalizedWalkRatio_nonneg μ (ψ m) x, hM x (ψ m)⟩
  obtain ⟨r, _, α, hα_mono, hα_tend⟩ := hK_compact.isSeqCompact hmem
  have hpt : ∀ x : Γ, Tendsto (fun k : ℕ ↦ normalizedWalkRatio μ (ψ (α k)) x) atTop (𝓝 (r x)) :=
    tendsto_pi_nhds.mp hα_tend
  have hcomp_atTop : Tendsto (fun k : ℕ ↦ ψ (α k)) atTop atTop :=
    (hψ.comp hα_mono).tendsto_atTop
  have hr1 : r 1 = 1 := by
    have hev : (fun k : ℕ ↦ normalizedWalkRatio μ (ψ (α k)) 1) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hcomp_atTop.eventually
        (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr)] with k hk
      exact normalizedWalkRatio_one_of_pos hk
    exact (tendsto_const_nhds_iff.mp ((hpt 1).congr' hev)).symm
  have hr_pos : ∀ x : Γ, 0 < r x := fun x ↦ by
    obtain ⟨m, _, hm⟩ := hirr.exists_pos_mconvolutionPower x
    have hd_pos : 0 < ((mconvolutionPower μ m) {x}).toReal :=
      (toReal_mconvolutionPower_pos_iff μ m {x}).mpr hm
    have hdiv_tend : Tendsto (fun n : ℕ ↦
        ((mconvolutionPower μ n) {1}).toReal / ((mconvolutionPower μ (n + m)) {1}).toReal)
        atTop (𝓝 (((walkSpectralRadius μ) ^ m)⁻¹)) :=
      ((IsAperiodicWalk.tendsto_mconvolutionPower_add_div_mconvolutionPower ha hirr m 1).inv₀
        (pow_ne_zero m (walkSpectralRadius_pos hirr).ne')).congr fun n ↦ inv_div _ _
    have hlow_tend : Tendsto (fun k : ℕ ↦
        ((mconvolutionPower μ m) {x}).toReal *
          (((mconvolutionPower μ (ψ (α k))) {1}).toReal /
            ((mconvolutionPower μ (ψ (α k) + m)) {1}).toReal))
        atTop (𝓝 (((mconvolutionPower μ m) {x}).toReal * ((walkSpectralRadius μ) ^ m)⁻¹)) :=
      (hdiv_tend.comp hcomp_atTop).const_mul _
    have hshift_tend : Tendsto (fun k : ℕ ↦ normalizedWalkRatio μ (ψ (α k) + m) x)
        atTop (𝓝 (r x)) := by
      have hratio_tend : Tendsto (fun n : ℕ ↦
          normalizedWalkRatio μ (n + m) x / normalizedWalkRatio μ n x)
          atTop (𝓝 ((walkSpectralRadius μ) ^ m / (walkSpectralRadius μ) ^ m)) := by
        have hnum :=
          IsAperiodicWalk.tendsto_mconvolutionPower_add_div_mconvolutionPower ha hirr m x
        have hden :=
          IsAperiodicWalk.tendsto_mconvolutionPower_add_div_mconvolutionPower ha hirr m 1
        refine (hnum.div hden (pow_ne_zero m (walkSpectralRadius_pos hirr).ne')).congr' ?_
        filter_upwards [IsAperiodicWalk.eventually_pos_mconvolutionPower ha hirr x,
          IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr,
          (tendsto_add_atTop_nat m).eventually
            (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr)] with n hnx hn1 hnm1
        have hnx' : ((mconvolutionPower μ n) {x}).toReal ≠ 0 :=
          ((toReal_mconvolutionPower_pos_iff μ n {x}).mpr hnx).ne'
        have hn1' : ((mconvolutionPower μ n) {1}).toReal ≠ 0 :=
          ((toReal_mconvolutionPower_pos_iff μ n {1}).mpr hn1).ne'
        have hnm1' : ((mconvolutionPower μ (n + m)) {1}).toReal ≠ 0 :=
          ((toReal_mconvolutionPower_pos_iff μ (n + m) {1}).mpr hnm1).ne'
        simp only [Pi.div_apply, normalizedWalkRatio_def]
        field_simp [hnx', hn1', hnm1']
      have hprod := (hratio_tend.comp hcomp_atTop).mul (hpt x)
      rw [div_self (pow_ne_zero m (walkSpectralRadius_pos hirr).ne'), one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hcomp_atTop.eventually
        (IsAperiodicWalk.eventually_pos_mconvolutionPower ha hirr x),
        hcomp_atTop.eventually
          (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr)] with k hkx hk1
      have hpos_r : normalizedWalkRatio μ (ψ (α k)) x ≠ 0 :=
        div_ne_zero ((toReal_mconvolutionPower_pos_iff μ _ {x}).mpr hkx).ne'
          ((toReal_mconvolutionPower_pos_iff μ _ {1}).mpr hk1).ne'
      exact div_mul_cancel₀ _ hpos_r
    have hle_ev : ∀ᶠ k in atTop,
        ((mconvolutionPower μ m) {x}).toReal *
          (((mconvolutionPower μ (ψ (α k))) {1}).toReal /
            ((mconvolutionPower μ (ψ (α k) + m)) {1}).toReal) ≤
          normalizedWalkRatio μ (ψ (α k) + m) x := by
      filter_upwards [hcomp_atTop.eventually
        ((tendsto_add_atTop_nat m).eventually
          (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr))] with k hkm
      have hkm_pos : 0 < ((mconvolutionPower μ (ψ (α k) + m)) {1}).toReal :=
        (toReal_mconvolutionPower_pos_iff μ _ {1}).mpr hkm
      have hsuper : ((mconvolutionPower μ (ψ (α k))) {1}).toReal *
          ((mconvolutionPower μ m) {x}).toReal ≤
          ((mconvolutionPower μ (ψ (α k) + m)) {x}).toReal := by
        simpa using toReal_mul_le_toReal_mconvolutionPower_add μ (ψ (α k)) m 1 x
      rw [normalizedWalkRatio_def, ← mul_div_assoc, div_le_div_iff_of_pos_right hkm_pos, mul_comm]
      exact hsuper
    have hlim_le := le_of_tendsto_of_tendsto hlow_tend hshift_tend hle_ev
    have hlim_pos : 0 < ((mconvolutionPower μ m) {x}).toReal * ((walkSpectralRadius μ) ^ m)⁻¹ :=
      mul_pos hd_pos (inv_pos.mpr (pow_pos (walkSpectralRadius_pos hirr) m))
    exact lt_of_lt_of_le hlim_pos hlim_le
  exact ⟨α, r, hα_mono, hpt, hr1, hr_pos⟩

end RelativeCompactness

/-! ### Convolution eigen-equation and `ρ`-harmonicity -/

section ConvolutionEquation

/-- A real-valued function `h : Γ → ℝ` is `ρ`-harmonic with respect to `μ` when
`∑_{y ∈ Γ} μ {x⁻¹ * y} * h y = ρ * h x` (with absolute summability) for every `x : Γ`. -/
@[expose] def IsRhoHarmonic {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (ρ : ℝ) (h : Γ → ℝ) : Prop :=
  ∀ x : Γ,
    Summable (fun y : Γ ↦ (μ {x⁻¹ * y}).toReal * h y) ∧
      ∑' y : Γ, (μ {x⁻¹ * y}).toReal * h y = ρ * h x

/-- Defining characterization of `IsRhoHarmonic`. -/
theorem isRhoHarmonic_def {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) (ρ : ℝ) (h : Γ → ℝ) :
    IsRhoHarmonic μ ρ h ↔
      ∀ x : Γ,
        Summable (fun y : Γ ↦ (μ {x⁻¹ * y}).toReal * h y) ∧
          ∑' y : Γ, (μ {x⁻¹ * y}).toReal * h y = ρ * h x := Iff.rfl

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- For a probability measure `μ`, a nonnegative scalar `ρ ≥ 0`, and an s-finite measure `ν` on `Γ`
with finite singletons, the convolution eigen-equation `μ ∗ₘ ν = ENNReal.ofReal ρ • ν` is
equivalent to `ρ`-harmonicity of `h(x) = (ν {x⁻¹}).toReal`. -/
theorem satisfiesConvEigenEq_iff_isRhoHarmonic
    {μ ν : Measure Γ} [IsProbabilityMeasure μ] [SFinite ν]
    (hν_fin : ∀ x : Γ, ν {x} ≠ ∞) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    μ ∗ₘ ν = ENNReal.ofReal ρ • ν ↔ IsRhoHarmonic μ ρ (fun x : Γ ↦ (ν {x⁻¹}).toReal) := by
  rw [isRhoHarmonic_def]
  constructor
  · intro hconv x
    have hz := congrArg (fun m : Measure Γ ↦ m {x⁻¹}) hconv
    rw [mconv_apply_singleton, smul_apply, smul_eq_mul] at hz
    have hne_top : ENNReal.ofReal ρ * ν {x⁻¹} ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hν_fin x⁻¹)
    have htsum_ne : (∑' u : Γ, μ {u} * ν {u⁻¹ * x⁻¹}) ≠ ∞ := hz ▸ hne_top
    have hsum_enn : Summable (fun u : Γ ↦ ((μ {u} * ν {u⁻¹ * x⁻¹}).toReal)) :=
      ENNReal.summable_toReal htsum_ne
    have hsum_eq_enn :
        ∑' u : Γ, (μ {u}).toReal * (ν {u⁻¹ * x⁻¹}).toReal = ρ * (ν {x⁻¹}).toReal := by
      have h1 := congrArg ENNReal.toReal hz
      rw [ENNReal.tsum_toReal_eq (fun u ↦ ENNReal.mul_ne_top (measure_ne_top μ {u}) (hν_fin _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ] at h1
      simpa only [ENNReal.toReal_mul] using h1
    let e : Γ ≃ Γ := Equiv.mulLeft x
    have hsum_y : Summable (fun y : Γ ↦ (μ {x⁻¹ * y}).toReal * (ν {y⁻¹}).toReal) := by
      rw [← e.summable_iff]
      convert hsum_enn using 1
      ext u
      simp [e, mul_inv_rev, ENNReal.toReal_mul]
    refine ⟨hsum_y, ?_⟩
    rw [← e.tsum_eq]
    convert hsum_eq_enn using 1
    exact tsum_congr fun u ↦ by simp [e, mul_inv_rev]
  · intro hharm
    apply Measure.ext_of_singleton
    intro z
    rw [mconv_apply_singleton, smul_apply, smul_eq_mul]
    obtain ⟨hsum_y, heq_y⟩ := hharm z⁻¹
    let e : Γ ≃ Γ := Equiv.mulLeft z⁻¹
    have hsum_u : Summable (fun u : Γ ↦ (μ {u}).toReal * (ν {u⁻¹ * z}).toReal) := by
      have h1 := e.summable_iff.mpr hsum_y
      simpa [Function.comp_def, e, Equiv.coe_mulLeft, mul_inv_cancel_left, mul_inv_rev] using h1
    have htsum_u : ∑' u : Γ, (μ {u}).toReal * (ν {u⁻¹ * z}).toReal = ρ * (ν {z}).toReal := by
      simp only [inv_inv] at heq_y
      rw [← e.tsum_eq] at heq_y
      simpa [e, Equiv.coe_mulLeft, mul_inv_cancel_left, mul_inv_rev] using heq_y
    have hofReal : ∑' u : Γ, ENNReal.ofReal ((μ {u}).toReal * (ν {u⁻¹ * z}).toReal) =
        ENNReal.ofReal (ρ * (ν {z}).toReal) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun u ↦ mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) hsum_u, htsum_u]
    convert hofReal using 1
    · refine tsum_congr fun u ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top μ {u}),
        ENNReal.ofReal_toReal (hν_fin (u⁻¹ * z))]
    · rw [ENNReal.ofReal_mul hρ, ENNReal.ofReal_toReal (hν_fin z)]

/-- When `μ` is an irreducible aperiodic probability measure with finite support `atomSupport μ`,
every pointwise subsequential limit `r` of `normalizedWalkRatio μ (φ k)` satisfies the convolution
equation `∑' y : Γ, (μ {y}).toReal * r (y⁻¹ * x) = walkSpectralRadius μ * r x`, and the
associated limit measure `ν = atomicMeasureOfWeight r` satisfies `ν {1} = 1`,
`μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν`, and `ρ(μ)`-harmonicity of
`x ↦ (ν {x⁻¹}).toReal`. -/
theorem IsAperiodicWalk.tendsto_normalizedWalkRatio_conv_eq
    {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ)
    (hfin : (atomSupport μ).Finite)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {r : Γ → ℝ}
    (hr_tend : ∀ x : Γ, Tendsto (fun k : ℕ ↦ normalizedWalkRatio μ (φ k) x) atTop (𝓝 (r x))) :
    let ν := atomicMeasureOfWeight r
    (∀ x : Γ, 0 ≤ r x) ∧
    ν {1} = 1 ∧
    (∀ x : Γ, ν {x} ≠ ∞) ∧
    μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν ∧
    IsRhoHarmonic μ (walkSpectralRadius μ) (fun x : Γ ↦ (ν {x⁻¹}).toReal) := by
  intro ν
  have hr_nonneg : ∀ x : Γ, 0 ≤ r x := fun x ↦
    ge_of_tendsto' (hr_tend x) fun k ↦ normalizedWalkRatio_nonneg μ (φ k) x
  have hr1 : r 1 = 1 := by
    have hev : (fun k : ℕ ↦ normalizedWalkRatio μ (φ k) 1) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hφ.eventually
        (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr)] with k hk
      exact normalizedWalkRatio_one_of_pos hk
    exact (tendsto_const_nhds_iff.mp ((hr_tend 1).congr' hev)).symm
  have hν1 : ν {1} = 1 := by
    simp [ν, hr1]
  have hν_fin : ∀ x : Γ, ν {x} ≠ ∞ := fun x ↦ atomicMeasureOfWeight_apply_singleton_ne_top r x
  have hconv_pt : ∀ x : Γ, ∑' y : Γ, (μ {y}).toReal * r (y⁻¹ * x) = walkSpectralRadius μ * r x := by
    intro x
    let S : Finset Γ := hfin.toFinset
    have hsupp_zero : ∀ y : Γ, y ∉ S → (μ {y}).toReal = 0 := fun y hy ↦ by
      have hnot : y ∉ atomSupport μ := fun hm ↦ hy (hfin.mem_toFinset.mpr hm)
      have h0 : μ {y} = 0 := by simpa [mem_atomSupport_iff] using hnot
      simp [h0]
    have hfin_step : ∀ n : ℕ, 0 < (mconvolutionPower μ n) {1} →
        ((mconvolutionPower μ (n + 1)) {x}).toReal / ((mconvolutionPower μ n) {1}).toReal =
          ∑ y ∈ S, (μ {y}).toReal * normalizedWalkRatio μ n (y⁻¹ * x) := fun n _ ↦ by
      have hck : (mconvolutionPower μ (n + 1)) {x} =
          ∑' y : Γ, μ {y} * (mconvolutionPower μ n) {y⁻¹ * x} := by
        rw [mconvolutionPower_succ', mconv_apply_singleton]
      have hck_real : ((mconvolutionPower μ (n + 1)) {x}).toReal =
          ∑ y ∈ S, (μ {y}).toReal * ((mconvolutionPower μ n) {y⁻¹ * x}).toReal := by
        have hto := congrArg ENNReal.toReal hck
        rw [ENNReal.tsum_toReal_eq (fun y ↦ ENNReal.mul_ne_top (measure_ne_top μ {y})
          (measure_ne_top _ _))] at hto
        rw [hto, tsum_eq_sum]
        · refine Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
        · intro y hy
          simp [hsupp_zero y hy]
      rw [hck_real, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [normalizedWalkRatio_def, mul_div_assoc]
    have hrhs_tend : Tendsto (fun k : ℕ ↦
        ∑ y ∈ S, (μ {y}).toReal * normalizedWalkRatio μ (φ k) (y⁻¹ * x))
        atTop (𝓝 (∑ y ∈ S, (μ {y}).toReal * r (y⁻¹ * x))) :=
      tendsto_finsetSum S fun y _ ↦ (hr_tend (y⁻¹ * x)).const_mul _
    have hlhs_tend : Tendsto (fun k : ℕ ↦
        ((mconvolutionPower μ (φ k + 1)) {x}).toReal / ((mconvolutionPower μ (φ k)) {1}).toReal)
        atTop (𝓝 (walkSpectralRadius μ * r x)) := by
      have hprod :=
        ((IsAperiodicWalk.tendsto_div_mconvolutionPower ha hirr x).comp hφ).mul (hr_tend x)
      refine hprod.congr' ?_
      filter_upwards [hφ.eventually
        (IsAperiodicWalk.eventually_pos_mconvolutionPower ha hirr x),
        hφ.eventually
          (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr)] with k hkx _
      have hkx' : ((mconvolutionPower μ (φ k)) {x}).toReal ≠ 0 :=
        ((toReal_mconvolutionPower_pos_iff μ _ {x}).mpr hkx).ne'
      simp only [normalizedWalkRatio_def]
      exact div_mul_div_cancel₀ hkx'
    have hlhs_eq_rhs : Tendsto (fun k : ℕ ↦
        ((mconvolutionPower μ (φ k + 1)) {x}).toReal / ((mconvolutionPower μ (φ k)) {1}).toReal)
        atTop (𝓝 (∑ y ∈ S, (μ {y}).toReal * r (y⁻¹ * x))) := by
      refine hrhs_tend.congr' ?_
      filter_upwards [hφ.eventually
        (IsAperiodicWalk.eventually_pos_mconvolutionPower_one ha hirr)] with k hk
      exact (hfin_step (φ k) hk).symm
    have heq_fin : ∑ y ∈ S, (μ {y}).toReal * r (y⁻¹ * x) = walkSpectralRadius μ * r x :=
      tendsto_nhds_unique hlhs_eq_rhs hlhs_tend
    rw [tsum_eq_sum (s := S)]
    · exact heq_fin
    · intro y hy
      simp [hsupp_zero y hy]
  have hconv_meas : μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν := by
    apply Measure.ext_of_singleton
    intro z
    rw [mconv_apply_singleton, smul_apply, smul_eq_mul]
    have hsum_u : Summable (fun u : Γ ↦ (μ {u}).toReal * r (u⁻¹ * z)) := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun u hu ↦ ?_
      have hnot : u ∉ atomSupport μ := fun hm ↦ hu (hfin.mem_toFinset.mpr hm)
      have h0 : μ {u} = 0 := by simpa [mem_atomSupport_iff] using hnot
      simp [h0]
    have htsum_u : ∑' u : Γ, (μ {u}).toReal * r (u⁻¹ * z) = walkSpectralRadius μ * r z :=
      hconv_pt z
    have hofReal : ∑' u : Γ, ENNReal.ofReal ((μ {u}).toReal * r (u⁻¹ * z)) =
        ENNReal.ofReal (walkSpectralRadius μ * r z) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun u ↦ mul_nonneg ENNReal.toReal_nonneg
        (hr_nonneg _)) hsum_u, htsum_u]
    convert hofReal using 1
    · refine tsum_congr fun u ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top μ {u}),
        atomicMeasureOfWeight_apply_singleton]
    · rw [ENNReal.ofReal_mul walkSpectralRadius_nonneg,
        atomicMeasureOfWeight_apply_singleton]
  exact ⟨hr_nonneg, hν1, hν_fin, hconv_meas,
    (satisfiesConvEigenEq_iff_isRhoHarmonic hν_fin walkSpectralRadius_nonneg).mp hconv_meas⟩

end ConvolutionEquation

/-! ### Theorem 2: Ratio limit theorem via uniqueness of harmonic measures -/

section Theorem2

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- **Theorem 2**: Let `μ` be an irreducible, aperiodic probability measure on a
countable discrete group `Γ` with finite support `atomSupport μ`. Suppose `P : Measure Γ → Prop` is
a property of measures such that:
1. every pointwise subsequential limit measure `ν` of `(normalizedWalkMeasure μ n)_{n ∈ ℕ}`
   satisfies `P ν`; and
2. there exists a unique s-finite measure `ν` on `Γ` with finite singletons, `ν {1} = 1`,
   `μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν`, and `P ν`.

Then `((mconvolutionPower μ n) {x}).toReal / ((mconvolutionPower μ n) {1}).toReal` converges to
`(ν {x}).toReal` for every `x : Γ`. -/
theorem thm_2 {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ)
    (hfin : (atomSupport μ).Finite)
    (P : Measure Γ → Prop)
    (hlim : ∀ {φ : ℕ → ℕ} {ν : Measure Γ} [SFinite ν],
      StrictMono φ →
      (∀ x : Γ, ν {x} ≠ ∞) →
      (∀ x : Γ, Tendsto (fun k : ℕ ↦ ((normalizedWalkMeasure μ (φ k)) {x}).toReal)
        atTop (𝓝 (ν {x}).toReal)) →
      P ν)
    (huniq : ∃! ν : Measure Γ,
      SFinite ν ∧ (∀ x : Γ, ν {x} ≠ ∞) ∧ ν {1} = 1 ∧
        μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν ∧ P ν) :
    ∃ ν : Measure Γ,
      SFinite ν ∧ (∀ x : Γ, ν {x} ≠ ∞) ∧ ν {1} = 1 ∧
        μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν ∧ P ν ∧
        ∀ x : Γ,
          Tendsto (fun n : ℕ ↦
            ((mconvolutionPower μ n) {x}).toReal / ((mconvolutionPower μ n) {1}).toReal)
            atTop (𝓝 (ν {x}).toReal) := by
  obtain ⟨ν₀, hν₀_prop, hν₀_uniq⟩ := huniq
  refine ⟨ν₀, hν₀_prop.1, hν₀_prop.2.1, hν₀_prop.2.2.1, hν₀_prop.2.2.2.1, hν₀_prop.2.2.2.2,
    fun x₀ ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  have hex_sub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ m : ℕ, ε ≤ dist (normalizedWalkRatio μ (ψ m) x₀) (ν₀ {x₀}).toReal := by
    have h0 := hfreq 0
    obtain ⟨n₀, _, hn₀⟩ := h0
    let f : ℕ → ℕ := Nat.rec n₀ fun _ prev ↦ Classical.choose (hfreq (prev + 1))
    have hf_step : ∀ m : ℕ, f m + 1 ≤ f (m + 1) ∧
        ε ≤ dist (normalizedWalkRatio μ (f (m + 1)) x₀) (ν₀ {x₀}).toReal :=
      fun m ↦ Classical.choose_spec (hfreq (f m + 1))
    refine ⟨f, strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hf_step m).1, fun m ↦ ?_⟩
    cases m with
    | zero => exact hn₀
    | succ m => exact (hf_step m).2
  obtain ⟨ψ, hψ_mono, hψ_far⟩ := hex_sub
  obtain ⟨α, r, hα_mono, hr_tend, _, _⟩ :=
    IsAperiodicWalk.exists_strictMono_tendsto_normalizedWalkRatio ha hirr hψ_mono
  have hcomp_mono : StrictMono (ψ ∘ α) := hψ_mono.comp hα_mono
  obtain ⟨hr_nonneg, hν1, hν_fin, hconv_meas, _⟩ :=
    IsAperiodicWalk.tendsto_normalizedWalkRatio_conv_eq ha hirr hfin
      hcomp_mono.tendsto_atTop hr_tend
  let ν : Measure Γ := atomicMeasureOfWeight r
  have hν_tend : ∀ x : Γ,
      Tendsto (fun k : ℕ ↦ ((normalizedWalkMeasure μ ((ψ ∘ α) k)) {x}).toReal)
        atTop (𝓝 (ν {x}).toReal) := fun x ↦ by
    simp only [ν, toReal_normalizedWalkMeasure_apply_singleton,
      toReal_atomicMeasureOfWeight_apply_singleton (hr_nonneg x), Function.comp_apply]
    exact hr_tend x
  have hPν : P ν := hlim hcomp_mono hν_fin hν_tend
  have hν_eq : ν = ν₀ :=
    hν₀_uniq ν ⟨instSFiniteAtomicMeasureOfWeight r, hν_fin, hν1, hconv_meas, hPν⟩
  have hr_eq : r x₀ = (ν₀ {x₀}).toReal := by
    rw [← hν_eq]
    exact (toReal_atomicMeasureOfWeight_apply_singleton (hr_nonneg x₀)).symm
  have hdist_tend :
      Tendsto (fun k : ℕ ↦ dist (normalizedWalkRatio μ (ψ (α k)) x₀) (ν₀ {x₀}).toReal)
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ dist (normalizedWalkRatio μ (ψ (α k)) x₀) (r x₀)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (hr_tend x₀)
    simpa only [hr_eq] using h0
  have hcontra : ε ≤ 0 := ge_of_tendsto' hdist_tend fun k ↦ hψ_far (α k)
  linarith

/-- Specialization of Theorem 2 when there is a unique normalized positive
solution of `\eqref{eq:conv}` without side conditions (`P := fun _ ↦ True`, e.g. on Abelian
groups). -/
theorem thm_2_unique_solution {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ)
    (hfin : (atomSupport μ).Finite)
    (huniq : ∃! ν : Measure Γ,
      SFinite ν ∧ (∀ x : Γ, ν {x} ≠ ∞) ∧ ν {1} = 1 ∧
        μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν) :
    ∃ ν : Measure Γ,
      SFinite ν ∧ (∀ x : Γ, ν {x} ≠ ∞) ∧ ν {1} = 1 ∧
        μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν ∧
        ∀ x : Γ,
          Tendsto (fun n : ℕ ↦
            ((mconvolutionPower μ n) {x}).toReal / ((mconvolutionPower μ n) {1}).toReal)
            atTop (𝓝 (ν {x}).toReal) := by
  have huniq' : ∃! ν : Measure Γ,
      SFinite ν ∧ (∀ x : Γ, ν {x} ≠ ∞) ∧ ν {1} = 1 ∧
        μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν ∧ True := by
    obtain ⟨ν₀, h0, hu⟩ := huniq
    exact ⟨ν₀, ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, trivial⟩,
      fun ν h ↦ hu ν ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  obtain ⟨ν, h1, h2, h3, h4, _, h5⟩ :=
    thm_2 ha hirr hfin (fun _ ↦ True) (fun _ _ _ ↦ trivial) huniq'
  exact ⟨ν, h1, h2, h3, h4, h5⟩

end Theorem2

/-! ### Concrete `[Nontrivial]` witness for Theorem 2 -/

section Witness

/-- Concrete `[Nontrivial]` witness for Theorem 2: on `Multiplicative (ZMod 2)`,
the symmetric walk `μ = (1 / 2) • δ₁ + (1 / 2) • δ_{ofAdd 1}` is irreducible and aperiodic with
finite support and spectral radius `1`, `Measure.count` is the unique normalized `1`-harmonic
measure on `Multiplicative (ZMod 2)`, and `μ^{(n)}(x) / μ^{(n)}(1) → 1` for every `x`. -/
theorem exists_nontrivial_zmod2_thm_2 :
    ∃ (μ : Measure (Multiplicative (ZMod 2))),
      μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) ∧
      Nontrivial (Multiplicative (ZMod 2)) ∧
      IsProbabilityMeasure μ ∧
      IsIrreducibleWalk μ ∧
      IsAperiodicWalk μ ∧
      (atomSupport μ).Finite ∧
      walkSpectralRadius μ = 1 ∧
      (∀ x : Multiplicative (ZMod 2),
        Tendsto (fun n : ℕ ↦
          ((mconvolutionPower μ n) {x}).toReal / ((mconvolutionPower μ n) {1}).toReal)
          atTop (𝓝 1)) := by
  let _ : MeasurableSpace (ZMod 2) := ⊤
  have _ : DiscreteMeasurableSpace (ZMod 2) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Multiplicative (ZMod 2)) :=
    inferInstanceAs (MeasurableSingletonClass (ZMod 2))
  have _ : MeasurableMul₂ (Multiplicative (ZMod 2)) := ⟨.of_discrete⟩
  let μ : Measure (Multiplicative (ZMod 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1)
  have h1_ne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by
    intro h
    have h0 := congrArg Multiplicative.toAdd h
    simp at h0
  have h_exhaust : ∀ x : Multiplicative (ZMod 2),
      x ≠ 1 → x ≠ Multiplicative.ofAdd 1 → False := by
    intro x hx1 hxa
    fin_cases x
    · exact hx1 rfl
    · exact hxa rfl
  have hμ1 : μ {1} = 1 / 2 := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_apply, h1_ne.symm, ↓reduceIte, mul_one, mul_zero, add_zero]
  have hμa : μ {Multiplicative.ofAdd 1} = 1 / 2 := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_apply, h1_ne, ↓reduceIte, mul_zero, mul_one, zero_add]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hmem1 : (1 : Multiplicative (ZMod 2)) ∈ atomSupport μ := by
    rw [mem_atomSupport_iff, hμ1]
    simp
  have hmema : Multiplicative.ofAdd (1 : ZMod 2) ∈ atomSupport μ := by
    rw [mem_atomSupport_iff, hμa]
    simp
  have hirr : IsIrreducibleWalk μ := by
    rw [isIrreducibleWalk_iff]
    intro x
    fin_cases x
    · refine ⟨1, one_pos, ?_⟩
      rw [pow_one]
      exact hmem1
    · refine ⟨1, one_pos, ?_⟩
      rw [pow_one]
      exact hmema
  have ha : IsAperiodicWalk μ := by
    rw [isAperiodicWalk_def]
    have hret : 1 ∈ walkReturnTimes μ := mem_walkReturnTimes.mpr ⟨one_pos, by
      rw [mconvolutionPower_one]
      exact mem_atomSupport_iff.mp hmem1⟩
    exact Nat.dvd_one.mp (walkPeriod_dvd_of_mem_walkReturnTimes hret)
  have hfin : (atomSupport μ).Finite := Set.toFinite _
  have hinv_a : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by
    apply Multiplicative.ext
    simp only [toAdd_inv, toAdd_ofAdd]
    decide
  have hrho_eq : walkSpectralRadius μ = 1 := by
    have h_univ : ∀ n : ℕ, 1 ≤ n → (mconvolutionPower μ n) {1} = 1 / 2 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [mconvolutionPower_one]
        exact hμ1
      | succ k hk ih =>
        rw [mconvolutionPower_succ', mconv_apply_singleton, tsum_fintype,
          Fintype.sum_eq_add 1 (Multiplicative.ofAdd 1) h1_ne
            (fun x ⟨hx1, hxa⟩ ↦ False.elim (h_exhaust x hx1 hxa))]
        have hka : (mconvolutionPower μ k) {Multiplicative.ofAdd 1} = 1 / 2 := by
          have htot : ∑ x : Multiplicative (ZMod 2), (mconvolutionPower μ k) {x} = 1 := by
            rw [sum_measure_singleton, Finset.coe_univ]
            exact measure_univ
          rw [Fintype.sum_eq_add 1 (Multiplicative.ofAdd 1) h1_ne
            (fun x ⟨hx1, hxa⟩ ↦ False.elim (h_exhaust x hx1 hxa)), ih] at htot
          have hto := congrArg ENNReal.toReal htot
          rw [ENNReal.toReal_add (by simp) (measure_ne_top _ _)] at hto
          have hreal : ((mconvolutionPower μ k) {Multiplicative.ofAdd 1}).toReal = 1 / 2 := by
            norm_num at hto
            linarith
          have h_half_enn : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hreal, h_half_enn]
        rw [hμ1, hμa, inv_one, one_mul, hinv_a, mul_one, ih, hka, ← add_mul, ENNReal.add_halves,
          one_mul]
    have hlim := IsAperiodicWalk.tendsto_mconvolutionPower_rpow ha hirr 1
    have hev : (fun n : ℕ ↦ (((mconvolutionPower μ n) {1}).toReal) ^ (n : ℝ)⁻¹) =ᶠ[atTop]
        fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [h_univ n hn]
      norm_num
    have hhalf_tend : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ ((1 / 2 : ℝ)) ^ t⁻¹) atTop (𝓝 (((1 / 2 : ℝ)) ^ (0 : ℝ))) :=
        tendsto_const_nhds.rpow tendsto_inv_atTop_zero (Or.inl (by norm_num))
      rw [Real.rpow_zero] at h1
      exact h1.comp tendsto_natCast_atTop_atTop
    exact tendsto_nhds_unique (hlim.congr' hev) hhalf_tend
  have hcount_conv :
      μ ∗ₘ Measure.count = ENNReal.ofReal (walkSpectralRadius μ) • Measure.count := by
    rw [hrho_eq, ENNReal.ofReal_one, one_smul]
    apply Measure.ext_of_singleton
    intro x
    rw [mconv_apply_singleton, tsum_fintype,
      Fintype.sum_eq_add 1 (Multiplicative.ofAdd 1) h1_ne
        (fun u ⟨hu1, hua⟩ ↦ False.elim (h_exhaust u hu1 hua))]
    simp only [Measure.count_apply (measurableSet_singleton _), Set.encard_singleton,
      ENat.toENNReal_one, mul_one, hμ1, hμa]
    exact ENNReal.add_halves 1
  have huniq : ∃! ν : Measure (Multiplicative (ZMod 2)),
      SFinite ν ∧ (∀ x : Multiplicative (ZMod 2), ν {x} ≠ ∞) ∧ ν {1} = 1 ∧
        μ ∗ₘ ν = ENNReal.ofReal (walkSpectralRadius μ) • ν := by
    refine ⟨Measure.count, ⟨inferInstance, fun _ ↦ by simp, by simp, hcount_conv⟩,
      fun ν hν ↦ ?_⟩
    obtain ⟨_, hfin_ν, hν1, hconv_ν⟩ := hν
    rw [hrho_eq, ENNReal.ofReal_one, one_smul] at hconv_ν
    have h0 := congrArg (fun m : Measure (Multiplicative (ZMod 2)) ↦ m {1}) hconv_ν
    rw [mconv_apply_singleton, tsum_fintype,
      Fintype.sum_eq_add 1 (Multiplicative.ofAdd 1) h1_ne
        (fun u ⟨hu1, hua⟩ ↦ False.elim (h_exhaust u hu1 hua)),
      hμ1, hμa, inv_one, one_mul, hν1, hinv_a, mul_one] at h0
    have h0_real := congrArg ENNReal.toReal h0
    rw [ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (hfin_ν _)),
      ENNReal.toReal_mul] at h0_real
    have hνa_real : (ν {Multiplicative.ofAdd 1}).toReal = 1 := by
      norm_num at h0_real
      linarith
    have hνa : ν {Multiplicative.ofAdd 1} = 1 := by
      rw [← ENNReal.ofReal_toReal (hfin_ν _), hνa_real, ENNReal.ofReal_one]
    apply Measure.ext_of_singleton
    intro x
    by_cases hx1 : x = 1
    · rw [hx1, hν1]
      simp
    · by_cases hxa : x = Multiplicative.ofAdd 1
      · rw [hxa, hνa]
        simp
      · exact False.elim (h_exhaust x hx1 hxa)
  obtain ⟨ν, _, hfin_ν, hν1, hconv_ν, hlim_ν⟩ := thm_2_unique_solution ha hirr hfin huniq
  have hν_count : ν = Measure.count := by
    obtain ⟨_, _, huniq_all⟩ := huniq
    exact (huniq_all ν ⟨inferInstance, hfin_ν, hν1, hconv_ν⟩).trans
      (huniq_all Measure.count ⟨inferInstance, fun _ ↦ by simp, by simp, hcount_conv⟩).symm
  refine ⟨μ, rfl, inferInstance, hprob, hirr, ha, hfin, hrho_eq, fun x ↦ ?_⟩
  have hx := hlim_ν x
  rw [hν_count] at hx
  simpa using hx

end Witness

end Papers.arxiv_2209_00319
