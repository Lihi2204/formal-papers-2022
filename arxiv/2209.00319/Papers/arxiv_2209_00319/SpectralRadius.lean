module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfgang Woess, "Some old and basic facts
   about random walks on groups", arXiv:2209.00319v2, https://arxiv.org/abs/2209.00319v2. Original
   paper copyright (c) 2022–2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.SpectralRadius
public import Papers.arxiv_2209_00319.Basic
public import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Spectral Radius and Root Convergence of Random Walks on Groups

This module formalizes Section 3 of Wolfgang Woess's
note on random walks on countable discrete groups (`arXiv:2209.00319v2`):
* the walk spectral radius `walkSpectralRadius μ = (multiplicativeWalk μ).spectralRadius 1`, its
  bounds in `[0, 1]`, positivity and state-independence for irreducible walks, and its
  `\limsup_{n \to \infty} \mu^{(n)}(x)^{1/n}` characterization for all group elements `x`;
* root convergence for irreducible aperiodic walks: convergence of
  `((mconvolutionPower μ n) {x}).toReal ^ (n : ℝ)⁻¹` to `walkSpectralRadius μ` for every `x`,
  convergence from below at the identity `1` (`≤ walkSpectralRadius μ` for `1 ≤ n` and
  `((mconvolutionPower μ n) {1}).toReal ≤ (walkSpectralRadius μ) ^ n` for all `n`), and eventual
  strict inequality `((mconvolutionPower μ n) {1}).toReal < (walkSpectralRadius μ) ^ n` on
  nontrivial groups;
* a formal trivial-group counterexample (`counterexample_lem_roots_trivial_group`) showing the
  strict-inequality conclusion fails on `Multiplicative Unit` and thus requires `[Nontrivial Γ]`;
* a concrete nontrivial witness (`exists_nontrivial_lazyWalkInt_lem_roots`) given by the lazy
  nearest-neighbor random walk on `Multiplicative ℤ`.

## Main declarations

* `Papers.arxiv_2209_00319.walkSpectralRadius`,
  `Papers.arxiv_2209_00319.walkSpectralRadius_def`,
  `Papers.arxiv_2209_00319.walkSpectralRadius_nonneg`,
  `Papers.arxiv_2209_00319.walkSpectralRadius_le_one`,
  `Papers.arxiv_2209_00319.walkSpectralRadius_eq_spectralRadius`,
  `Papers.arxiv_2209_00319.walkSpectralRadius_pos`,
  `Papers.arxiv_2209_00319.walkSpectralRadius_eq_limsup`.
* `Papers.arxiv_2209_00319.IsAperiodicWalk.tendsto_mconvolutionPower_rpow`,
  `Papers.arxiv_2209_00319.IsAperiodicWalk.mconvolutionPower_one_rpow_le`,
  `Papers.arxiv_2209_00319.IsAperiodicWalk.mconvolutionPower_one_le_walkSpectralRadius_pow`,
  `Papers.arxiv_2209_00319.exists_ne_one_mem_atomSupport_of_nontrivial`,
  `IsAperiodicWalk.eventually_mconvolutionPower_one_lt_walkSpectralRadius_pow`,
  `Papers.arxiv_2209_00319.lem_roots`.
* `Papers.arxiv_2209_00319.counterexample_lem_roots_trivial_group`,
  `Papers.arxiv_2209_00319.exists_nontrivial_lazyWalkInt_lem_roots`.

## Source correspondence

* `RWold-2026-02-02.tex` (`arXiv:2209.00319v2`):
  * Section 3 (`RWold-2026-02-02.tex:355-370`): spectral radius `\rho(\mu)` (`walkSpectralRadius`),
    bounds in `[0, 1]` (`walkSpectralRadius_nonneg`, `walkSpectralRadius_le_one`), positivity and
    state-independence (`walkSpectralRadius_pos`, `walkSpectralRadius_eq_spectralRadius`), and
    the `\limsup` formula (`walkSpectralRadius_eq_limsup`).
  * Section 3 Lemma (`RWold-2026-02-02.tex:373-411`): `n`-th root convergence at every group
    element (`IsAperiodicWalk.tendsto_mconvolutionPower_rpow`), convergence from below at `1`
    (`IsAperiodicWalk.mconvolutionPower_one_rpow_le`,
    `IsAperiodicWalk.mconvolutionPower_one_le_walkSpectralRadius_pow`), existence of a non-identity
    support element (`exists_ne_one_mem_atomSupport_of_nontrivial`), eventual strict inequality at
    `1` on nontrivial groups
    (`IsAperiodicWalk.eventually_mconvolutionPower_one_lt_walkSpectralRadius_pow`), and the
    bundled statement (`lem_roots`).

## Formalization Notes

* `lem_roots` and `IsAperiodicWalk.eventually_mconvolutionPower_one_lt_walkSpectralRadius_pow`
  make the implicit `[Nontrivial Γ]` hypothesis explicit: part (3) of the Section 3 Lemma fails on
  the trivial group (`counterexample_lem_roots_trivial_group`), while parts (1)–(2) hold without
  `[Nontrivial Γ]`.
* The spectral-radius properties (`walkSpectralRadius_eq_spectralRadius`, `walkSpectralRadius_pos`,
  `walkSpectralRadius_eq_limsup`) and parts (1)–(2) of the Section 3 Lemma
  (`IsAperiodicWalk.tendsto_mconvolutionPower_rpow`,
  `IsAperiodicWalk.mconvolutionPower_one_rpow_le`,
  `IsAperiodicWalk.mconvolutionPower_one_le_walkSpectralRadius_pow`) reduce `multiplicativeWalk μ`
  to the general Markov-chain spectral radius and aperiodic Fekete convergence theorems proved
  under standard Lean axioms in `PaperLib.Probability.MarkovChain.SpectralRadius`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2209_00319

/-! ### Walk spectral radius and basic properties -/

section WalkSpectralRadiusBasic

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ]

/-- The spectral radius of the random walk with step law `μ`, defined as the spectral radius of
the left-invariant Markov kernel `multiplicativeWalk μ` at the group identity `1`. -/
@[expose] noncomputable def walkSpectralRadius (μ : Measure Γ) : ℝ :=
  (multiplicativeWalk μ).spectralRadius 1

/-- Defining identity of `walkSpectralRadius`. -/
theorem walkSpectralRadius_def (μ : Measure Γ) :
    walkSpectralRadius μ = (multiplicativeWalk μ).spectralRadius 1 := rfl

private lemma spectralRadius_zero_eq {S : Type*} [MeasurableSpace S] (x : S) :
    (0 : Kernel S S).spectralRadius x = 0 := by
  rw [Kernel.spectralRadius_def]
  have hev : (fun n : ℕ ↦ ((((0 : Kernel S S) ^ n) x {x}).toReal) ^ (n : ℝ)⁻¹) =ᶠ[atTop]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rcases n with _ | k
    · simp at hn
    · have hpow : (0 : Kernel S S) ^ (k + 1) = 0 := by
        rw [Kernel.pow_add, pow_one, Kernel.comp_zero]
      have hne : ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      simp [hpow, hne]
  rw [Filter.limsup_congr hev]
  exact Filter.limsup_const 0

/-- The spectral radius of a probability walk is nonnegative. -/
theorem walkSpectralRadius_nonneg {μ : Measure Γ} [IsProbabilityMeasure μ] :
    0 ≤ walkSpectralRadius μ := by
  by_cases hmul : Measurable (fun p : Γ × Γ ↦ p.1 * p.2)
  · have hmeas : MeasurableMul₂ Γ := ⟨hmul⟩
    rw [walkSpectralRadius_def]
    exact Kernel.spectralRadius_nonneg 1
  · have hzero : multiplicativeWalk μ = 0 := by
      rw [multiplicativeWalk_def]
      exact Kernel.map_of_not_measurable _ hmul
    rw [walkSpectralRadius_def, hzero, spectralRadius_zero_eq]

/-- The spectral radius of a probability walk is at most `1`. -/
theorem walkSpectralRadius_le_one {μ : Measure Γ} [IsProbabilityMeasure μ] :
    walkSpectralRadius μ ≤ 1 := by
  by_cases hmul : Measurable (fun p : Γ × Γ ↦ p.1 * p.2)
  · have hmeas : MeasurableMul₂ Γ := ⟨hmul⟩
    rw [walkSpectralRadius_def]
    exact Kernel.spectralRadius_le_one 1
  · have hzero : multiplicativeWalk μ = 0 := by
      rw [multiplicativeWalk_def]
      exact Kernel.map_of_not_measurable _ hmul
    rw [walkSpectralRadius_def, hzero, spectralRadius_zero_eq]
    norm_num

end WalkSpectralRadiusBasic

section WalkSpectralRadiusIrreducible

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- For an irreducible probability walk, `walkSpectralRadius μ` equals the kernel spectral radius
of `multiplicativeWalk μ` at every state `x : Γ`. -/
theorem walkSpectralRadius_eq_spectralRadius {μ : Measure Γ} [IsProbabilityMeasure μ]
    (hirr : IsIrreducibleWalk μ) (x : Γ) :
    walkSpectralRadius μ = (multiplicativeWalk μ).spectralRadius x := by
  have hirr_ker : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp hirr
  rw [walkSpectralRadius_def, Kernel.spectralRadius_eq 1 x]

/-- Every irreducible probability walk has strictly positive spectral radius. -/
theorem walkSpectralRadius_pos {μ : Measure Γ} [IsProbabilityMeasure μ]
    (hirr : IsIrreducibleWalk μ) : 0 < walkSpectralRadius μ := by
  have hirr_ker : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp hirr
  rw [walkSpectralRadius_def]
  exact Kernel.spectralRadius_pos 1

/-- For an irreducible probability walk, the `limsup` of
`((mconvolutionPower μ n) {x}).toReal ^ n⁻¹` equals `walkSpectralRadius μ` for every `x : Γ`. -/
theorem walkSpectralRadius_eq_limsup {μ : Measure Γ} [IsProbabilityMeasure μ]
    (hirr : IsIrreducibleWalk μ) (x : Γ) :
    Filter.atTop.limsup (fun n : ℕ ↦ (((mconvolutionPower μ n) {x}).toReal) ^ (n : ℝ)⁻¹) =
      walkSpectralRadius μ := by
  have hirr_ker : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp hirr
  have hfun : (fun n : ℕ ↦ (((mconvolutionPower μ n) {x}).toReal) ^ (n : ℝ)⁻¹) =
      (fun n : ℕ ↦ (((multiplicativeWalk μ ^ n) 1 {x}).toReal) ^ (n : ℝ)⁻¹) := by
    ext n
    rw [multiplicativeWalk_pow_apply_singleton, inv_one, one_mul]
  rw [hfun, walkSpectralRadius_def]
  exact Kernel.limsup_pow_apply_singleton_rpow_eq_spectralRadius 1 x

end WalkSpectralRadiusIrreducible

/-! ### Root convergence and strict upper bound -/

section RootsLemma

/-- An irreducible walk on a nontrivial group assigns positive probability to at least one
non-identity element. -/
theorem exists_ne_one_mem_atomSupport_of_nontrivial {Γ : Type*} [Group Γ] [Nontrivial Γ]
    [MeasurableSpace Γ] {μ : Measure Γ} (hirr : IsIrreducibleWalk μ) :
    ∃ x₀ ∈ atomSupport μ, x₀ ≠ 1 := by
  by_contra h
  push Not at h
  have hsub : atomSupport μ ⊆ ({1} : Set Γ) := fun x hx ↦ Set.mem_singleton_iff.mpr (h x hx)
  have hpow_sub : ∀ n : ℕ, (atomSupport μ) ^ n ⊆ ({1} : Set Γ) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [Set.mem_singleton_iff.mp (ih ha), Set.mem_singleton_iff.mp (hsub hb), mul_one]
      exact Set.mem_singleton 1
  obtain ⟨x, hx⟩ := exists_ne (1 : Γ)
  obtain ⟨n, _, hxn⟩ := isIrreducibleWalk_iff.mp hirr x
  exact hx (Set.mem_singleton_iff.mp (hpow_sub n hxn))

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]

/-- For an irreducible aperiodic probability walk, `((mconvolutionPower μ n) {x}).toReal ^ n⁻¹`
converges to `walkSpectralRadius μ` for every `x : Γ`. -/
theorem IsAperiodicWalk.tendsto_mconvolutionPower_rpow {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) (x : Γ) :
    Tendsto (fun n : ℕ ↦ (((mconvolutionPower μ n) {x}).toReal) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (walkSpectralRadius μ)) := by
  have hirr_ker : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp hirr
  have ha_ker : (multiplicativeWalk μ).IsAperiodic :=
    (hirr.isAperiodicWalk_iff_isAperiodic).mp ha
  have hfun : (fun n : ℕ ↦ (((mconvolutionPower μ n) {x}).toReal) ^ (n : ℝ)⁻¹) =
      (fun n : ℕ ↦ (((multiplicativeWalk μ ^ n) 1 {x}).toReal) ^ (n : ℝ)⁻¹) := by
    ext n
    rw [multiplicativeWalk_pow_apply_singleton, inv_one, one_mul]
  rw [hfun, walkSpectralRadius_def]
  exact ha_ker.tendsto_pow_apply_singleton_rpow 1 x

/-- For an irreducible aperiodic probability walk, `((mconvolutionPower μ n) {1}).toReal ^ n⁻¹`
converges to `walkSpectralRadius μ` from below: every `n ≥ 1` term is at most
`walkSpectralRadius μ`. -/
theorem IsAperiodicWalk.mconvolutionPower_one_rpow_le {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) {n : ℕ} (hn : 1 ≤ n) :
    (((mconvolutionPower μ n) {1}).toReal) ^ (n : ℝ)⁻¹ ≤ walkSpectralRadius μ := by
  have hirr_ker : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp hirr
  have ha_ker : (multiplicativeWalk μ).IsAperiodic :=
    (hirr.isAperiodicWalk_iff_isAperiodic).mp ha
  rw [walkSpectralRadius_def, ← multiplicativeWalk_pow_apply_singleton_self μ n 1]
  exact ha_ker.rpow_pow_apply_singleton_self_le_spectralRadius hn

/-- For an irreducible aperiodic probability walk, `((mconvolutionPower μ n) {1}).toReal ≤
(walkSpectralRadius μ) ^ n` for every `n : ℕ`. -/
theorem IsAperiodicWalk.mconvolutionPower_one_le_walkSpectralRadius_pow
    {μ : Measure Γ} [IsProbabilityMeasure μ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) (n : ℕ) :
    ((mconvolutionPower μ n) {1}).toReal ≤ (walkSpectralRadius μ) ^ n := by
  have hirr_ker : (multiplicativeWalk μ).IsIrreducible Measure.count :=
    isIrreducibleWalk_iff_isIrreducible_count.mp hirr
  have ha_ker : (multiplicativeWalk μ).IsAperiodic :=
    (hirr.isAperiodicWalk_iff_isAperiodic).mp ha
  rw [walkSpectralRadius_def, ← multiplicativeWalk_pow_apply_singleton_self μ n 1]
  exact ha_ker.pow_apply_singleton_self_le_spectralRadius_pow 1 n

/-- On a nontrivial countable group, for an irreducible aperiodic probability walk, the return
probability at `1` satisfies the strict bound `((mconvolutionPower μ n) {1}).toReal <
(walkSpectralRadius μ) ^ n` for all sufficiently large `n`. -/
theorem IsAperiodicWalk.eventually_mconvolutionPower_one_lt_walkSpectralRadius_pow
    {μ : Measure Γ} [IsProbabilityMeasure μ] [Nontrivial Γ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) :
    ∃ k₀ : ℕ, ∀ n ≥ k₀, ((mconvolutionPower μ n) {1}).toReal < (walkSpectralRadius μ) ^ n := by
  classical
  obtain ⟨x₀, _, hx₀_ne⟩ := exists_ne_one_mem_atomSupport_of_nontrivial hirr
  have hpos1 := ha.eventually_pos_mconvolutionPower hirr x₀
  have hpos2 := ha.eventually_pos_mconvolutionPower hirr x₀⁻¹
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hpos1.and hpos2)
  refine ⟨k₀, fun n hn ↦ ?_⟩
  obtain ⟨hpx, hpx_inv⟩ := hk₀ n hn
  have hpx_real : 0 < ((mconvolutionPower μ n) {x₀}).toReal :=
    (toReal_mconvolutionPower_pos_iff μ n {x₀}).mpr hpx
  have hpx_inv_real : 0 < ((mconvolutionPower μ n) {x₀⁻¹}).toReal :=
    (toReal_mconvolutionPower_pos_iff μ n {x₀⁻¹}).mpr hpx_inv
  have htwo_sum :
      (mconvolutionPower μ n) {1} * (mconvolutionPower μ n) {1} +
        (mconvolutionPower μ n) {x₀} * (mconvolutionPower μ n) {x₀⁻¹} ≤
        (mconvolutionPower μ (n + n)) {1} := by
    rw [mconvolutionPower_add_apply_singleton]
    have hsum :
        ∑ u ∈ ({1, x₀} : Finset Γ),
          (mconvolutionPower μ n) {u} * (mconvolutionPower μ n) {u⁻¹ * 1} ≤
          ∑' u : Γ, (mconvolutionPower μ n) {u} * (mconvolutionPower μ n) {u⁻¹ * 1} :=
      sum_le_tsum ({1, x₀} : Finset Γ)
    have hpair :
        ∑ u ∈ ({1, x₀} : Finset Γ),
          (mconvolutionPower μ n) {u} * (mconvolutionPower μ n) {u⁻¹ * 1} =
          (mconvolutionPower μ n) {1} * (mconvolutionPower μ n) {1} +
            (mconvolutionPower μ n) {x₀} * (mconvolutionPower μ n) {x₀⁻¹} := by
      rw [Finset.sum_pair hx₀_ne.symm]
      simp
    exact hpair ▸ hsum
  have hreal_le :
      ((mconvolutionPower μ n) {1}).toReal ^ 2 +
        ((mconvolutionPower μ n) {x₀}).toReal * ((mconvolutionPower μ n) {x₀⁻¹}).toReal ≤
        ((mconvolutionPower μ (n + n)) {1}).toReal := by
    have hto := ENNReal.toReal_mono (measure_ne_top _ _) htwo_sum
    have hne1 : (mconvolutionPower μ n) {1} * (mconvolutionPower μ n) {1} ≠ ∞ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have hne2 : (mconvolutionPower μ n) {x₀} * (mconvolutionPower μ n) {x₀⁻¹} ≠ ∞ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul, ← sq] at hto
    exact hto
  have hrho_le :
      ((mconvolutionPower μ (n + n)) {1}).toReal ≤ ((walkSpectralRadius μ) ^ n) ^ 2 := by
    calc ((mconvolutionPower μ (n + n)) {1}).toReal
        ≤ (walkSpectralRadius μ) ^ (n + n) :=
          ha.mconvolutionPower_one_le_walkSpectralRadius_pow hirr (n + n)
      _ = ((walkSpectralRadius μ) ^ n) ^ 2 := by rw [pow_add, sq]
  have hsq_lt : ((mconvolutionPower μ n) {1}).toReal ^ 2 < ((walkSpectralRadius μ) ^ n) ^ 2 := by
    nlinarith [mul_pos hpx_real hpx_inv_real]
  exact lt_of_pow_lt_pow_left₀ 2 (pow_nonneg walkSpectralRadius_nonneg n) hsq_lt

/-- Combined root-convergence statement for an irreducible aperiodic probability walk on a
nontrivial countable group:
1. `((mconvolutionPower μ n) {x}).toReal ^ n⁻¹ → walkSpectralRadius μ` for every `x : Γ`;
2. the sequence at `1` converges to `walkSpectralRadius μ` from below (`≤ walkSpectralRadius μ`
   for all `n ≥ 1`);
3. `((mconvolutionPower μ n) {1}).toReal < (walkSpectralRadius μ) ^ n` strictly for all
   sufficiently large `n`. -/
theorem lem_roots {μ : Measure Γ} [IsProbabilityMeasure μ] [Nontrivial Γ]
    (ha : IsAperiodicWalk μ) (hirr : IsIrreducibleWalk μ) :
    (∀ x : Γ, Tendsto (fun n : ℕ ↦ (((mconvolutionPower μ n) {x}).toReal) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (walkSpectralRadius μ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      (((mconvolutionPower μ n) {1}).toReal) ^ (n : ℝ)⁻¹ ≤ walkSpectralRadius μ) ∧
    (∃ k₀ : ℕ, ∀ n ≥ k₀, ((mconvolutionPower μ n) {1}).toReal < (walkSpectralRadius μ) ^ n) :=
  ⟨ha.tendsto_mconvolutionPower_rpow hirr,
   fun _ hn ↦ ha.mconvolutionPower_one_rpow_le hirr hn,
   ha.eventually_mconvolutionPower_one_lt_walkSpectralRadius_pow hirr⟩

end RootsLemma

/-! ### Trivial-group counterexample and concrete nontrivial witness -/

section Witness

/-- Literal-claim counterexample for the Section 3 Lemma (`RWold-2026-02-02.tex:373-382`) on the
trivial one-element group `Multiplicative Unit`: `μ = Measure.dirac 1` is an irreducible,
aperiodic probability measure with `walkSpectralRadius μ = 1`, yet
`((mconvolutionPower μ n) {1}).toReal = (walkSpectralRadius μ) ^ n` for all `n : ℕ`, so the
strict inequality `μ^{(n)}(1) < ρ(μ)^n` fails for every `n`. Thus the `[Nontrivial Γ]`
hypothesis in `lem_roots` is mathematically necessary. -/
theorem counterexample_lem_roots_trivial_group :
    ∃ (μ : Measure (Multiplicative Unit)),
      IsProbabilityMeasure μ ∧
      IsIrreducibleWalk μ ∧
      IsAperiodicWalk μ ∧
      walkSpectralRadius μ = 1 ∧
      (∀ n : ℕ, ((mconvolutionPower μ n) {1}).toReal = (walkSpectralRadius μ) ^ n) ∧
      ¬ ∃ k₀ : ℕ, ∀ n ≥ k₀, ((mconvolutionPower μ n) {1}).toReal < (walkSpectralRadius μ) ^ n := by
  let _ : MeasurableSpace Unit := ⊤
  have _ : DiscreteMeasurableSpace Unit := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Multiplicative Unit) :=
    inferInstanceAs (MeasurableSingletonClass Unit)
  have _ : MeasurableMul₂ (Multiplicative Unit) := ⟨.of_discrete⟩
  let μ : Measure (Multiplicative Unit) := Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hirr : IsIrreducibleWalk μ := by
    rw [isIrreducibleWalk_iff]
    intro x
    refine ⟨1, one_pos, ?_⟩
    have hx : x = 1 := Subsingleton.elim x 1
    rw [pow_one, hx, mem_atomSupport_iff]
    simp [μ]
  have ha : IsAperiodicWalk μ := by
    rw [isAperiodicWalk_def]
    have hret : 1 ∈ walkReturnTimes μ := by
      refine mem_walkReturnTimes.mpr ⟨one_pos, ?_⟩
      rw [mconvolutionPower_one]
      simp [μ]
    exact Nat.dvd_one.mp (walkPeriod_dvd_of_mem_walkReturnTimes hret)
  have hpow : ∀ n : ℕ, ((mconvolutionPower μ n) {1}).toReal = 1 := fun n ↦ by
    rw [show μ = Measure.dirac (1 : Multiplicative Unit) from rfl, mconvolutionPower_dirac,
      one_pow]
    simp
  have hrho : walkSpectralRadius μ = 1 := by
    have ht := ha.tendsto_mconvolutionPower_rpow hirr 1
    have hev : (fun n : ℕ ↦ (((mconvolutionPower μ n) {1}).toReal) ^ (n : ℝ)⁻¹) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [hpow n, Real.one_rpow]
    exact (tendsto_const_nhds_iff.mp (ht.congr' hev)).symm
  refine ⟨μ, hprob, hirr, ha, hrho, fun n ↦ ?_, ?_⟩
  · rw [hpow n, hrho, one_pow]
  · rintro ⟨k₀, hk₀⟩
    have hlt := hk₀ k₀ le_rfl
    rw [hpow k₀, hrho, one_pow] at hlt
    exact lt_irrefl 1 hlt

/-- Concrete nontrivial witness: the lazy nearest-neighbor walk on `Multiplicative ℤ` with step law
`(1 / 2) • δ₁ + (1 / 4) • δ_{ofAdd 1} + (1 / 4) • δ_{ofAdd (-1)}` is an irreducible, aperiodic
probability measure on a nontrivial countable group, satisfying all root-convergence and strict
return-probability conclusions. -/
theorem exists_nontrivial_lazyWalkInt_lem_roots :
    ∃ (μ : Measure (Multiplicative ℤ)),
      μ = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
          (1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1)) ∧
      Nontrivial (Multiplicative ℤ) ∧
      IsProbabilityMeasure μ ∧
      IsIrreducibleWalk μ ∧
      IsAperiodicWalk μ ∧
      (∀ x : Multiplicative ℤ,
        Tendsto (fun n : ℕ ↦ (((mconvolutionPower μ n) {x}).toReal) ^ (n : ℝ)⁻¹)
          atTop (𝓝 (walkSpectralRadius μ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        (((mconvolutionPower μ n) {1}).toReal) ^ (n : ℝ)⁻¹ ≤ walkSpectralRadius μ) ∧
      (∀ n : ℕ, ((mconvolutionPower μ n) {1}).toReal ≤ (walkSpectralRadius μ) ^ n) ∧
      (∃ k₀ : ℕ, ∀ n ≥ k₀, ((mconvolutionPower μ n) {1}).toReal < (walkSpectralRadius μ) ^ n) := by
  have hmsc : MeasurableSingletonClass (Multiplicative ℤ) :=
    inferInstanceAs (MeasurableSingletonClass ℤ)
  have hcnt : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  let μ : Measure (Multiplicative ℤ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd 1) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1))
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hsum : (1 / 2 : ℝ≥0∞) + 1 / 4 + 1 / 4 = 1 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      norm_num [ENNReal.toReal_add]
    exact hsum
  have hmem_one : (1 : Multiplicative ℤ) ∈ atomSupport μ := by
    rw [mem_atomSupport_iff]
    have hle : (1 / 2 : ℝ≥0∞) ≤ μ {1} := by
      have h1 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Multiplicative ℤ)) {1} := by
        simp
      rw [h1]
      exact le_add_right (le_add_right le_rfl)
    exact lt_of_lt_of_le (by simp) hle
  have hmem_pos : Multiplicative.ofAdd (1 : ℤ) ∈ atomSupport μ := by
    rw [mem_atomSupport_iff]
    have hle : (1 / 4 : ℝ≥0∞) ≤ μ {Multiplicative.ofAdd 1} := by
      have h1 : (1 / 4 : ℝ≥0∞) =
          ((1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (1 : ℤ)))
            {Multiplicative.ofAdd 1} := by
        simp
      rw [h1]
      exact le_add_right (le_add_left le_rfl)
    exact lt_of_lt_of_le (by simp) hle
  have hmem_neg : Multiplicative.ofAdd (-1 : ℤ) ∈ atomSupport μ := by
    rw [mem_atomSupport_iff]
    have hle : (1 / 4 : ℝ≥0∞) ≤ μ {Multiplicative.ofAdd (-1)} := by
      have h1 : (1 / 4 : ℝ≥0∞) =
          ((1 / 4 : ℝ≥0∞) • Measure.dirac (Multiplicative.ofAdd (-1 : ℤ)))
            {Multiplicative.ofAdd (-1)} := by
        simp
      rw [h1]
      exact le_add_left le_rfl
    exact lt_of_lt_of_le (by simp) hle
  have hirr : IsIrreducibleWalk μ := by
    rw [isIrreducibleWalk_iff]
    intro x
    rcases Int.lt_trichotomy x.toAdd 0 with hneg | hzero | hpos
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, x.toAdd = -(m + 1 : ℕ) := ⟨(-x.toAdd).toNat - 1, by omega⟩
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      have hpow : (Multiplicative.ofAdd (-1 : ℤ)) ^ (m + 1) = x := by
        apply Multiplicative.ext
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one, hm]
      exact hpow ▸ Set.pow_mem_pow hmem_neg
    · refine ⟨1, one_pos, ?_⟩
      have hx1 : x = 1 := Multiplicative.ext (hzero.trans toAdd_one.symm)
      rw [pow_one, hx1]
      exact hmem_one
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hm_pos : 0 < m := by omega
      refine ⟨m, hm_pos, ?_⟩
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ m = x := by
        apply Multiplicative.ext
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ← hm]
      exact hpow ▸ Set.pow_mem_pow hmem_pos
  have ha : IsAperiodicWalk μ := by
    rw [isAperiodicWalk_def]
    have hret : 1 ∈ walkReturnTimes μ := by
      refine mem_walkReturnTimes.mpr ⟨one_pos, ?_⟩
      rw [mconvolutionPower_one]
      exact (mem_atomSupport_iff).mp hmem_one
    exact Nat.dvd_one.mp (walkPeriod_dvd_of_mem_walkReturnTimes hret)
  have hnt : Nontrivial (Multiplicative ℤ) := inferInstance
  obtain ⟨h1, h2, h3⟩ := lem_roots ha hirr
  exact ⟨μ, rfl, hnt, hprob, hirr, ha, h1, h2,
    ha.mconvolutionPower_one_le_walkSpectralRadius_pow hirr, h3⟩

end Witness

end Papers.arxiv_2209_00319
