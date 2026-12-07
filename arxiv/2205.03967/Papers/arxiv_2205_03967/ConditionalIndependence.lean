module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v2), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2205_03967.ConditionalPoissonLaw

import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.WithDensity

/-!
# Conditional Two-Species Independence (`arXiv:2205.03967v2`, Supp. §2 Proposition 2)

Formalizes Proposition 2 of `supplementary_material.tex` §2
(`\label{prop:ConditionalIntensityTwoSpecies}`, lines 161–194) on the Gibbs point process
probability measure `gibbsMeasure` over `Fin p → PointConfig (Plane × ℝ)`, together with a
non-degenerate joint non-vacuity witness:

- For every saturation parameter `N : ℕ∞` and all species $i_0 \ne i_1$ with
  $\alpha_{i_0, i_1} = \gamma_{i_0, i_1} = 0$, the species point configurations $\xi_{i_0}$ and
  $\xi_{i_1}$ are conditionally independent given the remaining species $\xi_{-\{i_0, i_1\}}$
  (`CondIndepFun`) under `gibbsMeasure` (in both the unmarked and marked cases).

## Main declarations

- `Papers.«arxiv-2205.03967».condIndepFun_twoSpecies_unmarked`,
  `Papers.«arxiv-2205.03967».condIndepFun_twoSpecies_marked`: stochastic Proposition 2 for all
  `N : ℕ∞`.
- `Papers.«arxiv-2205.03967».exists_prop_conditionalIntensityTwoSpecies_witness`: explicit
  non-degenerate finite-saturation ($p = 3, K = 1, N = 2$) witness over $[0, 1]^2 \times [1, 2]$.

## Source correspondence

- `supplementary_material.tex`:
  - §2, `\label{prop:ConditionalIntensityTwoSpecies}` (lines 161–194): conditional independence of
    $\xi_{i_0}$ and $\xi_{i_1}$ given $\xi_{-\{i_0, i_1\}}$.
-/

public section

namespace Papers.arxiv_2205_03967

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Stochastic Proposition 2 (`prop:ConditionalIntensityTwoSpecies`, Supplementary §2) -/

private theorem condIndepFun_twoSpecies_of {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0)
    {C : ℝ} (hC : 0 < C)
    (hm_joint : Measurable fun ω : Fin p → PointConfig (Plane × ℝ) ↦
      modelDensity β₀ X β u v α γ C (jointFinset ω))
    (hm_rest : Measurable fun ω_rest : {j : Fin p // j ≠ i₀ ∧ j ≠ i₁} →
        PointConfig (Plane × ℝ) ↦
      condWeightRest β₀ X β u v α γ i₀ i₁ (restFinset i₀ i₁ ω_rest))
    (hm_left : Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β u v α γ i₀ (speciesFinset i₀ q.2) (restFinset i₀ i₁ q.1))
    (hm_right : Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) ↦
      condWeightBranch β₀ X β u v α γ i₁ (speciesFinset i₁ q.2) (restFinset i₀ i₁ q.1))
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ ≠ ∞) :
    let μ := gibbsMeasure Λ β₀ X β u v α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β u v α γ C
      (gibbsPartitionZ_pos Λ β₀ X β u v α γ hC) hZ_top
    (fun ω ↦ ω i₀) ⟂ᵢ[restConfigs i₀ i₁, measurable_restConfigs i₀ i₁; μ] (fun ω ↦ ω i₁) := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β u v α γ C
    (gibbsPartitionZ_pos Λ β₀ X β u v α γ hC) hZ_top
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    (measurable_pi_apply i₁) (measurable_pi_apply i₀) (measurable_restConfigs i₀ i₁)]
  let ν := refRestMeasure Λ i₀ i₁
  let ρ₀ := poissonConfigMeasure 1 (Λ i₀)
  let ρ₁ := poissonConfigMeasure 1 (Λ i₁)
  let Z := ∫⁻ ω, gibbsDensity β₀ X β u v α γ C ω ∂refMeasure Λ
  let a : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) → ℝ≥0∞ :=
    fun ω_rest ↦ ENNReal.ofReal (C * Real.exp
      (condWeightRest β₀ X β u v α γ i₀ i₁ (restFinset i₀ i₁ ω_rest)))
  let b₀ : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) →
      PointConfig (Plane × ℝ) → ℝ≥0∞ :=
    fun ω_rest ω₀ ↦ ENNReal.ofReal (Real.exp
      (condWeightBranch β₀ X β u v α γ i₀ (speciesFinset i₀ ω₀) (restFinset i₀ i₁ ω_rest)))
  let b₁ : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) →
      PointConfig (Plane × ℝ) → ℝ≥0∞ :=
    fun ω_rest ω₁ ↦ ENNReal.ofReal (Real.exp
      (condWeightBranch β₀ X β u v α γ i₁ (speciesFinset i₁ ω₁) (restFinset i₀ i₁ ω_rest)))
  have hm_a : Measurable a :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp hm_rest))
  have hm_b₀ : Measurable (Function.uncurry b₀) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hm_left)
  have hm_b₁ : Measurable (Function.uncurry b₁) :=
    ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hm_right)
  have ha_pos : ∀ ω_rest, 0 < a ω_rest := fun _ ↦
    ENNReal.ofReal_pos.mpr (mul_pos hC (Real.exp_pos _))
  have ha_top : ∀ ω_rest, a ω_rest ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have hb₀_pos : ∀ ω_rest ω₀, 0 < b₀ ω_rest ω₀ := fun _ _ ↦ ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hb₀_top : ∀ ω_rest ω₀, b₀ ω_rest ω₀ ≠ ∞ := fun _ _ ↦ ENNReal.ofReal_ne_top
  have hb₁_pos : ∀ ω_rest ω₁, 0 < b₁ ω_rest ω₁ := fun _ _ ↦ ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hfac_all : ∀ ω_rest ω₀ ω₁,
      gibbsDensity β₀ X β u v α γ C (joinTwoConfigs i₀ i₁ ω_rest ω₀ ω₁) =
        a ω_rest * b₀ ω_rest ω₀ * b₁ ω_rest ω₁ := fun ω_rest ω₀ ω₁ ↦ by
    rw [gibbsDensity_def, jointFinset_joinTwoConfigs hi,
      modelDensity_conditional_twoSpecies_factor β₀ X β u v hα hγ hi hα₀₁ hγ₀₁ C
        (fun _ hz ↦ mem_speciesFinset hz) (fun _ hz ↦ mem_speciesFinset hz)
        (fun _ hz ↦ mem_restFinset hz),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (Real.exp_pos _).le),
      ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le)]
  let Z₀ : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) → ℝ≥0∞ :=
    fun ω_rest ↦ ∫⁻ ω₀, b₀ ω_rest ω₀ ∂ρ₀
  let Z₁ : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) → ℝ≥0∞ :=
    fun ω_rest ↦ ∫⁻ ω₁, b₁ ω_rest ω₁ ∂ρ₁
  have hm_Z₀ : Measurable Z₀ := hm_b₀.lintegral_prod_right'
  have hm_Z₁ : Measurable Z₁ := hm_b₁.lintegral_prod_right'
  have hZ₀_pos : ∀ ω_rest, 0 < Z₀ ω_rest := fun ω_rest ↦
    (lintegral_pos_iff_support (hm_b₀.comp measurable_prodMk_left)).mpr (by
      have hsupp : Function.support (Function.uncurry b₀ ∘ Prod.mk ω_rest) = Set.univ :=
        Set.ext fun ω₀ ↦ by simp [(hb₀_pos ω_rest ω₀).ne']
      rw [hsupp, measure_univ]
      exact one_pos)
  have hZ₁_pos : ∀ ω_rest, 0 < Z₁ ω_rest := fun ω_rest ↦
    (lintegral_pos_iff_support (hm_b₁.comp measurable_prodMk_left)).mpr (by
      have hsupp : Function.support (Function.uncurry b₁ ∘ Prod.mk ω_rest) = Set.univ :=
        Set.ext fun ω₁ ↦ by simp [(hb₁_pos ω_rest ω₁).ne']
      rw [hsupp, measure_univ]
      exact one_pos)
  let h₁ : (({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
      PointConfig (Plane × ℝ)) → PointConfig (Plane × ℝ) → ℝ≥0∞ :=
    fun q ω₁ ↦ a q.1 * b₀ q.1 q.2 * b₁ q.1 ω₁
  have hm_h₁ : Measurable (Function.uncurry h₁) :=
    ((hm_a.comp measurable_fst).comp measurable_fst).mul
      (hm_b₀.comp measurable_fst) |>.mul
      (hm_b₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  let d₁ : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) →
      PointConfig (Plane × ℝ) → ℝ≥0∞ :=
    fun ω_rest ω₁ ↦ if 0 < Z₁ ω_rest ∧ Z₁ ω_rest < ∞ then (Z₁ ω_rest)⁻¹ * b₁ ω_rest ω₁ else 1
  have hm_d₁ : Measurable (Function.uncurry d₁) := by
    have hset : MeasurableSet {q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ) | 0 < Z₁ q.1 ∧ Z₁ q.1 < ∞} :=
      (measurableSet_lt measurable_const (hm_Z₁.comp measurable_fst)).inter
        (measurableSet_lt (hm_Z₁.comp measurable_fst) measurable_const)
    exact Measurable.ite hset ((hm_Z₁.comp measurable_fst).inv.mul hm_b₁) measurable_const
  let κ₁ : Kernel ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ))
      (PointConfig (Plane × ℝ)) :=
    (Kernel.const _ ρ₁).withDensity d₁
  have : IsMarkovKernel κ₁ := ⟨fun ω_rest ↦ ⟨by
    rw [Kernel.withDensity_apply' _ hm_d₁, setLIntegral_univ, Kernel.const_apply]
    by_cases hgood : 0 < Z₁ ω_rest ∧ Z₁ ω_rest < ∞
    · have hd_eq : d₁ ω_rest = fun ω₁ ↦ (Z₁ ω_rest)⁻¹ * b₁ ω_rest ω₁ := by
        ext ω₁; dsimp [d₁]; rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hgood)]
      rw [hd_eq, lintegral_const_mul _ (f := b₁ ω_rest) (hm_b₁.comp measurable_prodMk_left)]
      exact ENNReal.inv_mul_cancel hgood.1.ne' hgood.2.ne
    · have hd_eq : d₁ ω_rest = fun _ ↦ (1 : ℝ≥0∞) := by
        ext ω₁; dsimp [d₁]; rw [ite_eq_right_iff.mpr fun hpos ↦ False.elim (hgood hpos)]
      rw [hd_eq, lintegral_one, measure_univ]⟩⟩
  have hm_dens : Measurable (gibbsDensity β₀ X β u v α γ C) := by
    have hgd : gibbsDensity β₀ X β u v α γ C =
        fun ω ↦ ENNReal.ofReal (modelDensity β₀ X β u v α γ C (jointFinset ω)) :=
      funext (gibbsDensity_def β₀ X β u v α γ C)
    exact hgd ▸ ENNReal.continuous_ofReal.measurable.comp hm_joint
  have hZ_eq : Z = ∫⁻ ω_rest, a ω_rest * Z₀ ω_rest * Z₁ ω_rest ∂ν := by
    have heq_f : ∀ ω, gibbsDensity β₀ X β u v α γ C ω =
        (fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
          PointConfig (Plane × ℝ) × PointConfig (Plane × ℝ) ↦
          a q.1 * b₀ q.1 q.2.1 * b₁ q.1 q.2.2) (splitTwoSpeciesEquiv hi ω) := fun ω ↦ by
      dsimp only
      rw [← hfac_all, ← splitTwoSpeciesEquiv_symm_apply hi, MeasurableEquiv.symm_apply_apply]
    have hm_rhs : Measurable fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} →
        PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ) × PointConfig (Plane × ℝ) ↦
        a q.1 * b₀ q.1 q.2.1 * b₁ q.1 q.2.2 :=
      ((hm_a.comp measurable_fst).mul
        (hm_b₀.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
        (hm_b₁.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    dsimp only [Z]
    rw [lintegral_congr heq_f]
    have h_emb :
        (∫⁻ ω, (fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} →
          PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ) × PointConfig (Plane × ℝ) ↦
          a q.1 * b₀ q.1 q.2.1 * b₁ q.1 q.2.2) (splitTwoSpeciesEquiv hi ω) ∂refMeasure Λ) =
        ∫⁻ q, a q.1 * b₀ q.1 q.2.1 * b₁ q.1 q.2.2 ∂(ν.prod (ρ₀.prod ρ₁)) :=
      (measurePreserving_splitTwoSpeciesEquiv Λ hi).lintegral_comp_emb
        (f := fun q ↦ a q.1 * b₀ q.1 q.2.1 * b₁ q.1 q.2.2)
        (splitTwoSpeciesEquiv hi).measurableEmbedding
    rw [h_emb, lintegral_prod _ hm_rhs.aemeasurable]
    refine lintegral_congr fun ω_rest ↦ ?_
    dsimp only
    have hm_y : Measurable fun y : PointConfig (Plane × ℝ) × PointConfig (Plane × ℝ) ↦
        a ω_rest * b₀ ω_rest y.1 * b₁ ω_rest y.2 :=
      (measurable_const.mul ((hm_b₀.comp measurable_prodMk_left).comp measurable_fst)).mul
        ((hm_b₁.comp measurable_prodMk_left).comp measurable_snd)
    rw [lintegral_prod (fun y ↦ a ω_rest * b₀ ω_rest y.1 * b₁ ω_rest y.2) hm_y.aemeasurable]
    simp_rw [lintegral_const_mul _ (f := b₁ ω_rest) (hm_b₁.comp measurable_prodMk_left)]
    rw [lintegral_mul_const _ (f := fun x ↦ a ω_rest * b₀ ω_rest x)
      (measurable_const.mul (hm_b₀.comp measurable_prodMk_left)),
      lintegral_const_mul _ (f := b₀ ω_rest) (hm_b₀.comp measurable_prodMk_left)]
  have hZ₀₁_lt : ∀ᵐ ω_rest ∂ν, Z₀ ω_rest < ∞ ∧ Z₁ ω_rest < ∞ := by
    have hm_prod_Z : Measurable fun ω_rest ↦ a ω_rest * Z₀ ω_rest * Z₁ ω_rest :=
      (hm_a.mul hm_Z₀).mul hm_Z₁
    have hlt := ae_lt_top hm_prod_Z (ne_of_eq_of_ne hZ_eq.symm hZ_top)
    filter_upwards [hlt] with ω_rest hω_rest
    refine ⟨?_, ?_⟩
    · by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ha_pos ω_rest).ne',
        ENNReal.top_mul (hZ₁_pos ω_rest).ne'] at hω_rest
      exact hω_rest.false
    · by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top
        (ENNReal.mul_pos (ha_pos ω_rest).ne' (hZ₀_pos ω_rest).ne').ne'] at hω_rest
      exact hω_rest.false
  let e₁ : (Fin p → PointConfig (Plane × ℝ)) ≃ᵐ
      (({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ) :=
    (splitTwoSpeciesEquiv hi).trans MeasurableEquiv.prodAssoc.symm
  have hmp₁ : MeasurePreserving e₁ (refMeasure Λ) ((ν.prod ρ₀).prod ρ₁) :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc ν ρ₀ ρ₁)).comp
      (measurePreserving_splitTwoSpeciesEquiv Λ hi)
  have hmap₁ : μ.map (fun ω ↦ ((restConfigs i₀ i₁ ω, ω i₀), ω i₁)) =
      Z⁻¹ • ((ν.prod ρ₀).prod ρ₁).withDensity (fun p ↦ h₁ p.1 p.2) := by
    have hsp₁ : (fun ω ↦ ((restConfigs i₀ i₁ ω, ω i₀), ω i₁)) = e₁ := by
      ext1 ω
      change _ = MeasurableEquiv.prodAssoc.symm (splitTwoSpeciesEquiv hi ω)
      rw [splitTwoSpeciesEquiv_apply hi]
      rfl
    rw [hsp₁]
    dsimp only [μ]
    rw [gibbsMeasure_def, map_smul_withDensity_equiv e₁ hmp₁ Z⁻¹ hm_dens]
    congr 2
    ext p : 1
    change gibbsDensity β₀ X β u v α γ C
      ((splitTwoSpeciesEquiv hi).symm (MeasurableEquiv.prodAssoc p)) = h₁ p.1 p.2
    rw [splitTwoSpeciesEquiv_symm_apply hi, hfac_all]
    rfl
  have hcd_pair :
      condDistrib (fun ω ↦ ω i₁) (fun ω ↦ (restConfigs i₀ i₁ ω, ω i₀)) μ =ᵐ[
        μ.map (fun ω ↦ (restConfigs i₀ i₁ ω, ω i₀))]
        (κ₁.prodMkRight (PointConfig (Plane × ℝ))) := by
    have hm_d₁' : Measurable (Function.uncurry fun q : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} →
        PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ) ↦ fun ω₁ ↦ d₁ q.1 ω₁) :=
      hm_d₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    refine condDistrib_of_prod_withDensity
      ((measurable_restConfigs i₀ i₁).prodMk (measurable_pi_apply i₀))
      (measurable_pi_apply i₁) (ν.prod ρ₀) ρ₁ h₁ hm_h₁ Z hmap₁
      (fun q ω₁ ↦ d₁ q.1 ω₁) hm_d₁'
      (κ₁.prodMkRight (PointConfig (Plane × ℝ))) ?_ ?_
    · ext q s hs
      dsimp only [κ₁]
      rw [Kernel.prodMkRight_apply, Kernel.withDensity_apply _ hm_d₁, Kernel.const_apply]
      symm
      rw [Kernel.withDensity_apply _ hm_d₁', Kernel.const_apply]
    · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ρ₀)).ae hZ₀₁_lt] with
        q hq ω₁
      obtain ⟨_, hZ₁_fin⟩ := hq
      have hint : ∫⁻ ω₁', h₁ q ω₁' ∂ρ₁ = (a q.1 * b₀ q.1 q.2) * Z₁ q.1 := by
        dsimp only [h₁]
        exact lintegral_const_mul _ (f := b₁ q.1) (hm_b₁.comp measurable_prodMk_left)
      rw [hint]
      dsimp only [d₁, h₁]
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hZ₁_pos q.1, hZ₁_fin⟩)]
      calc ((a q.1 * b₀ q.1 q.2) * Z₁ q.1) * ((Z₁ q.1)⁻¹ * b₁ q.1 ω₁)
          = (a q.1 * b₀ q.1 q.2) * (Z₁ q.1 * (Z₁ q.1)⁻¹) * b₁ q.1 ω₁ := by ring
        _ = (a q.1 * b₀ q.1 q.2) * 1 * b₁ q.1 ω₁ := by
            rw [ENNReal.mul_inv_cancel (hZ₁_pos q.1).ne' hZ₁_fin.ne]
        _ = a q.1 * b₀ q.1 q.2 * b₁ q.1 ω₁ := by ring
  let e₂ : (Fin p → PointConfig (Plane × ℝ)) ≃ᵐ
      (({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) ×
        PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ) :=
    (splitTwoSpeciesEquiv hi).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hmp₂ : MeasurePreserving e₂ (refMeasure Λ) ((ν.prod ρ₁).prod ρ₀) :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc ν ρ₁ ρ₀)).comp
      (((MeasurePreserving.id ν).prod
        ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩).comp
        (measurePreserving_splitTwoSpeciesEquiv Λ hi))
  let h₂ : ({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} → PointConfig (Plane × ℝ)) →
      PointConfig (Plane × ℝ) → ℝ≥0∞ :=
    fun ω_rest ω₁ ↦ (a ω_rest * Z₀ ω_rest) * b₁ ω_rest ω₁
  have hm_h₂ : Measurable (Function.uncurry h₂) :=
    ((hm_a.mul hm_Z₀).comp measurable_fst).mul hm_b₁
  have hmap₂ : μ.map (fun ω ↦ (restConfigs i₀ i₁ ω, ω i₁)) =
      Z⁻¹ • (ν.prod ρ₁).withDensity (fun p ↦ h₂ p.1 p.2) := by
    have hfst_eq : (fun ω ↦ (restConfigs i₀ i₁ ω, ω i₁)) = Prod.fst ∘ e₂ := by
      ext1 ω
      change _ = (MeasurableEquiv.prodAssoc.symm
        (Prod.map id MeasurableEquiv.prodComm (splitTwoSpeciesEquiv hi ω))).1
      rw [splitTwoSpeciesEquiv_apply hi]
      rfl
    have he₂_map : μ.map e₂ =
        Z⁻¹ • ((ν.prod ρ₁).prod ρ₀).withDensity
          (fun q ↦ (a q.1.1 * b₁ q.1.1 q.1.2) * b₀ q.1.1 q.2) := by
      dsimp only [μ]
      rw [gibbsMeasure_def, map_smul_withDensity_equiv e₂ hmp₂ Z⁻¹ hm_dens]
      congr 2
      ext q : 1
      have he₂_symm : e₂.symm q = joinTwoConfigs i₀ i₁ q.1.1 q.2 q.1.2 := by
        change (splitTwoSpeciesEquiv hi).symm
          ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).symm
            (MeasurableEquiv.prodAssoc q)) = _
        rw [splitTwoSpeciesEquiv_symm_apply hi]
        rfl
      rw [he₂_symm, hfac_all q.1.1 q.2 q.1.2]
      ring
    have hm_q : Measurable fun q : (({j : Fin p // j ≠ i₀ ∧ j ≠ i₁} →
        PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ)) × PointConfig (Plane × ℝ) ↦
        (a q.1.1 * b₁ q.1.1 q.1.2) * b₀ q.1.1 q.2 :=
      ((hm_a.comp (measurable_fst.comp measurable_fst)).mul
        (hm_b₁.comp measurable_fst)).mul
        (hm_b₀.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hsmul_fst : (Z⁻¹ • ((ν.prod ρ₁).prod ρ₀).withDensity
        (fun q ↦ (a q.1.1 * b₁ q.1.1 q.1.2) * b₀ q.1.1 q.2)).fst =
        Z⁻¹ • (((ν.prod ρ₁).prod ρ₀).withDensity
          (fun q ↦ (a q.1.1 * b₁ q.1.1 q.1.2) * b₀ q.1.1 q.2)).fst := by
      ext s hs
      rw [Measure.fst_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.fst_apply hs]
    rw [hfst_eq, ← Measure.map_map measurable_fst e₂.measurable, he₂_map, ← Measure.fst,
      hsmul_fst, fst_withDensity_prod (ν.prod ρ₁) ρ₀ hm_q]
    congr 2
    ext p
    dsimp only
    rw [lintegral_const_mul _ (f := b₀ p.1) (hm_b₀.comp measurable_prodMk_left)]
    dsimp only [h₂, Z₀]
    ring
  have hcd_base :
      condDistrib (fun ω ↦ ω i₁) (restConfigs i₀ i₁) μ =ᵐ[μ.map (restConfigs i₀ i₁)] κ₁ := by
    refine condDistrib_of_prod_withDensity (measurable_restConfigs i₀ i₁)
      (measurable_pi_apply i₁) ν ρ₁ h₂ hm_h₂ Z hmap₂ d₁ hm_d₁ κ₁ rfl ?_
    filter_upwards [hZ₀₁_lt] with ω_rest ⟨_, hZ₁_fin⟩ ω₁
    have hint : ∫⁻ ω₁', h₂ ω_rest ω₁' ∂ρ₁ = (a ω_rest * Z₀ ω_rest) * Z₁ ω_rest := by
      dsimp only [h₂]
      exact lintegral_const_mul _ (f := b₁ ω_rest) (hm_b₁.comp measurable_prodMk_left)
    rw [hint]
    dsimp only [d₁, h₂]
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hZ₁_pos ω_rest, hZ₁_fin⟩)]
    calc ((a ω_rest * Z₀ ω_rest) * Z₁ ω_rest) * ((Z₁ ω_rest)⁻¹ * b₁ ω_rest ω₁)
        = (a ω_rest * Z₀ ω_rest) * (Z₁ ω_rest * (Z₁ ω_rest)⁻¹) * b₁ ω_rest ω₁ := by ring
      _ = (a ω_rest * Z₀ ω_rest) * 1 * b₁ ω_rest ω₁ := by
          rw [ENNReal.mul_inv_cancel (hZ₁_pos ω_rest).ne' hZ₁_fin.ne]
      _ = (a ω_rest * Z₀ ω_rest) * b₁ ω_rest ω₁ := by ring
  have hcd_lift :
      (κ₁.prodMkRight (PointConfig (Plane × ℝ))) =ᵐ[
        μ.map (fun ω ↦ (restConfigs i₀ i₁ ω, ω i₀))]
        (condDistrib (fun ω ↦ ω i₁) (restConfigs i₀ i₁) μ).prodMkRight
          (PointConfig (Plane × ℝ)) := by
    have hmap_fst : (μ.map (fun ω ↦ (restConfigs i₀ i₁ ω, ω i₀))).map Prod.fst =
        μ.map (restConfigs i₀ i₁) := by
      rw [Measure.map_map measurable_fst
        ((measurable_restConfigs i₀ i₁).prodMk (measurable_pi_apply i₀))]
      rfl
    have hae_lift := ae_of_ae_map measurable_fst.aemeasurable (hmap_fst ▸ hcd_base.symm)
    filter_upwards [hae_lift] with q hq
    simpa [Kernel.prodMkRight_apply] using hq
  exact hcd_pair.trans hcd_lift

/-- Stochastic Proposition 2 (`supplementary_material.tex` §2,
`\label{prop:ConditionalIntensityTwoSpecies}`, unmarked case, all `N : ℕ∞`): when
$\alpha_{i_0, i_1} = \gamma_{i_0, i_1} = 0$ with $i_0 \ne i_1$, the species configurations
$\xi_{i_0}$ and $\xi_{i_1}$ are conditionally independent given $\xi_{-\{i_0, i_1\}}$ under
`gibbsMeasure`. -/
theorem condIndepFun_twoSpecies_unmarked {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ}
    (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ_m : ∀ i j, Measurable (φ i j)) (hψ_m : ∀ i j, Measurable (ψ i j)) (N : ℕ∞)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0)
    {C : ℝ} (hC : 0 < C)
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C ω
      ∂refMeasure Λ ≠ ∞) :
    let μ := gibbsMeasure Λ β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ C
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ hC) hZ_top
    (fun ω ↦ ω i₀) ⟂ᵢ[restConfigs i₀ i₁, measurable_restConfigs i₀ i₁; μ] (fun ω ↦ ω i₁) :=
  condIndepFun_twoSpecies_of Λ β₀ X β (unmarkedU φ N) (unmarkedV ψ N) hα hγ hi hα₀₁ hγ₀₁ hC
    (measurable_jointModelDensity_unmarked β₀ hX β hφ_m hψ_m N α γ C)
    (measurable_condWeightRest_unmarked β₀ hX β hφ_m hψ_m N hα hγ hi hα₀₁ hγ₀₁)
    (measurable_condWeightBranch_left_unmarked β₀ hX β hφ_m hψ_m N hα hγ hi hα₀₁ hγ₀₁)
    (measurable_condWeightBranch_right_unmarked β₀ hX β hφ_m hψ_m N hα hγ hi hα₀₁ hγ₀₁)
    hZ_top

/-- Marked counterpart of `condIndepFun_twoSpecies_unmarked`
(`supplementary_material.tex` §2, `\label{prop:ConditionalIntensityTwoSpecies}`, all `N : ℕ∞`). -/
theorem condIndepFun_twoSpecies_marked {p K : ℕ} (Λ : Fin p → Measure (Plane × ℝ))
    [∀ i, IsFiniteMeasure (Λ i)] (β₀ : Fin p → ℝ) {X : Fin K → Plane → ℝ}
    (hX : ∀ k, Measurable (X k)) (β : Fin p → Fin K → ℝ) {φ ψ : Fin p → Fin p → ℝ → ℝ}
    (hφ_m : ∀ i j, Measurable (φ i j)) (hψ_m : ∀ i j, Measurable (ψ i j)) (N : ℕ∞)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁) (hα₀₁ : α i₀ i₁ = 0) (hγ₀₁ : γ i₀ i₁ = 0)
    {C : ℝ} (hC : 0 < C)
    (hZ_top : ∫⁻ ω, gibbsDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C ω
      ∂refMeasure Λ ≠ ∞) :
    let μ := gibbsMeasure Λ β₀ X β (markedU φ N) (markedV ψ N) α γ C
    let : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ C
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ hC) hZ_top
    (fun ω ↦ ω i₀) ⟂ᵢ[restConfigs i₀ i₁, measurable_restConfigs i₀ i₁; μ] (fun ω ↦ ω i₁) :=
  condIndepFun_twoSpecies_of Λ β₀ X β (markedU φ N) (markedV ψ N) hα hγ hi hα₀₁ hγ₀₁ hC
    (measurable_jointModelDensity_marked β₀ hX β hφ_m hψ_m N α γ C)
    (measurable_condWeightRest_marked β₀ hX β hφ_m hψ_m N hα hγ hi hα₀₁ hγ₀₁)
    (measurable_condWeightBranch_left_marked β₀ hX β hφ_m hψ_m N hα hγ hi hα₀₁ hγ₀₁)
    (measurable_condWeightBranch_right_marked β₀ hX β hφ_m hψ_m N hα hγ hi hα₀₁ hγ₀₁)
    hZ_top

/-! ### Joint non-vacuity witness for Proposition 2 -/

/-- Joint non-vacuity witness for `condIndepFun_twoSpecies_unmarked` and
`condIndepFun_twoSpecies_marked` on $p = 3, K = 1, N = 2$ with $\alpha_{0, 1} = \gamma_{0, 1} = 0$,
non-constant spatial covariate $X_0(x) = \sin(x_0)$, and non-zero couplings to species $2$ over
$[0, 1]^2 \times [1, 2]$. -/
theorem exists_prop_conditionalIntensityTwoSpecies_witness :
    ∃ (Λ : Fin 3 → Measure (Plane × ℝ)) (hΛ_fin : ∀ i, IsFiniteMeasure (Λ i))
      (β₀ : Fin 3 → ℝ) (X : Fin 1 → Plane → ℝ) (β : Fin 3 → Fin 1 → ℝ)
      (φ ψ : Fin 3 → Fin 3 → ℝ → ℝ) (α γ : Fin 3 → Fin 3 → ℝ) (C : ℝ),
      let : ∀ i, IsFiniteMeasure (Λ i) := hΛ_fin
      (∀ i, 0 < Λ i Set.univ) ∧
      (∀ i, ∀ᵐ x ∂(Λ i), 0 < x.2) ∧
      (∀ k, Measurable (X k)) ∧
      (∃ x y, X 0 x ≠ X 0 y) ∧
      (∀ i k, β i k ≠ 0) ∧
      (∀ i j, Measurable (φ i j)) ∧ (∀ i j, Measurable (ψ i j)) ∧
      (∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂)) ∧
      (∀ i₁ i₂, IsMediumRangePotential 1 2 (ψ i₁ i₂)) ∧
      IsSymmetricMatrix α ∧ IsSymmetricMatrix γ ∧
      α 0 1 = 0 ∧ γ 0 1 = 0 ∧ α 0 2 ≠ 0 ∧ α 1 2 ≠ 0 ∧ γ 0 2 ≠ 0 ∧ γ 1 2 ≠ 0 ∧ 0 < C ∧
      ∫⁻ ω, gibbsDensity β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ C ω ∂refMeasure Λ ≠ ∞ ∧
      ∫⁻ ω, gibbsDensity β₀ X β (markedU φ 2) (markedV ψ 2) α γ C ω ∂refMeasure Λ ≠ ∞ ∧
      (∃ hμ_u : IsProbabilityMeasure
          (gibbsMeasure Λ β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ C),
        let μ := gibbsMeasure Λ β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ C
        let : IsProbabilityMeasure μ := hμ_u
        (fun ω ↦ ω 0) ⟂ᵢ[restConfigs 0 1, measurable_restConfigs 0 1; μ] (fun ω ↦ ω 1)) ∧
      (∃ hμ_m : IsProbabilityMeasure
          (gibbsMeasure Λ β₀ X β (markedU φ 2) (markedV ψ 2) α γ C),
        let μ := gibbsMeasure Λ β₀ X β (markedU φ 2) (markedV ψ 2) α γ C
        let : IsProbabilityMeasure μ := hμ_m
        (fun ω ↦ ω 0) ⟂ᵢ[restConfigs 0 1, measurable_restConfigs 0 1; μ] (fun ω ↦ ω 1)) := by
  classical
  have : IsFiniteMeasure unitBoxMarkMeasure := isFiniteMeasure_unitBoxMarkMeasure
  have : NullSingletonClass unitBoxMarkMeasure := nullSingletonClass_unitBoxMarkMeasure
  let Λ : Fin 3 → Measure (Plane × ℝ) := fun _ ↦ unitBoxMarkMeasure
  have hΛ_fin : ∀ i, IsFiniteMeasure (Λ i) := fun _ ↦ isFiniteMeasure_unitBoxMarkMeasure
  have hΛ_null : ∀ i, NullSingletonClass (Λ i) := fun _ ↦ nullSingletonClass_unitBoxMarkMeasure
  let β₀ : Fin 3 → ℝ := fun _ ↦ 0
  let X : Fin 1 → Plane → ℝ := fun _ x ↦ Real.sin (x 0)
  let β : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  let φ : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
  let ψ : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ ↦ normalPotential 1 2
  let α : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 / 2
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1 / 3
    else 0
  let γ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 / 4
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1 / 5
    else 0
  have hX_m : ∀ k, Measurable (X k) := fun _ ↦
    Real.continuous_sin.measurable.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hX_nc : ∃ x y, X 0 x ≠ X 0 y := by
    refine ⟨0, WithLp.toLp 2 ![Real.pi / 2, 0], ?_⟩
    change Real.sin ((0 : Plane) 0) ≠ Real.sin ((WithLp.toLp 2 ![Real.pi / 2, 0] : Plane) 0)
    simp only [PiLp.zero_apply, Real.sin_zero]
    change (0 : ℝ) ≠ Real.sin (Real.pi / 2)
    rw [Real.sin_pi_div_two]
    exact zero_ne_one
  have hφ_m : ∀ i j, Measurable (φ i j) := fun _ _ ↦ by
    have hst : stepPotential 1 = fun r ↦ if r ∈ Set.Icc (0 : ℝ) 1 then (1 : ℝ) else 0 :=
      funext (stepPotential_def 1)
    rw [show φ 0 0 = stepPotential 1 from rfl, hst]
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const
  have hψ_m : ∀ i j, Measurable (ψ i j) := fun _ _ ↦ by
    have hnm : normalPotential 1 2 = fun r ↦
        Real.exp (-4 * (r - (1 + 2) / 2) ^ 2 * Real.log 2 / (2 - 1) ^ 2) :=
      funext (normalPotential_def 1 2)
    rw [show ψ 0 0 = normalPotential 1 2 from rfl, hnm]
    exact (Real.continuous_exp.comp (by fun_prop)).measurable
  have hφ_sr : ∀ i₁ i₂, IsShortRangePotential 1 (φ i₁ i₂) :=
    fun _ _ ↦ isShortRangePotential_stepPotential zero_le_one
  have hψ_mr : ∀ i₁ i₂, IsMediumRangePotential 1 2 (ψ i₁ i₂) :=
    fun _ _ ↦ isMediumRangePotential_normalPotential (by norm_num : (1 : ℝ) < 2)
  have hα_s : IsSymmetricMatrix α := (isSymmetricMatrix_iff α).mpr fun i₁ i₂ ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> rfl
  have hγ_s : IsSymmetricMatrix γ := (isSymmetricMatrix_iff γ).mpr fun i₁ i₂ ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> rfl
  have hcov : ∀ x i, covariateLogIntensity β₀ X β x i ≤ 1 := fun x i ↦ by
    rw [covariateLogIntensity_def]
    simp only [β₀, β, X, Fin.sum_univ_one, zero_add, one_mul]
    exact Real.sin_le_one _
  have hα_le : ∀ i₁ i₂, α i₁ i₂ ≤ 0 := fun i₁ i₂ ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> norm_num [α]
  have hγ_le : ∀ i₁ i₂, γ i₁ i₂ ≤ 0 := fun i₁ i₂ ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> norm_num [γ]
  have hZ_u := gibbsPartitionZ_lt_top_of_nonpos Λ β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1
    one_pos 1 hcov hα_le hγ_le (unmarkedU_nonneg φ 2) (unmarkedV_nonneg ψ 2)
  have hZ_m := gibbsPartitionZ_lt_top_of_nonpos Λ β₀ X β (markedU φ 2) (markedV ψ 2) α γ 1
    one_pos 1 hcov hα_le hγ_le (markedU_nonneg φ 2) (markedV_nonneg ψ 2)
  have hμ_u : IsProbabilityMeasure
      (gibbsMeasure Λ β₀ X β (unmarkedU φ 2) (unmarkedV ψ 2) α γ 1) :=
    isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ 1
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ one_pos) hZ_u
  have hμ_m : IsProbabilityMeasure
      (gibbsMeasure Λ β₀ X β (markedU φ 2) (markedV ψ 2) α γ 1) :=
    isProbabilityMeasure_gibbsMeasure Λ β₀ X β _ _ α γ 1
      (gibbsPartitionZ_pos Λ β₀ X β _ _ α γ one_pos) hZ_m
  have hi01 : (0 : Fin 3) ≠ 1 := by decide
  have hα01 : α 0 1 = 0 := by simp [α]
  have hγ01 : γ 0 1 = 0 := by simp [γ]
  refine ⟨Λ, hΛ_fin, β₀, X, β, φ, ψ, α, γ, 1,
    fun _ ↦ unitBoxMarkMeasure_univ.symm ▸ one_pos,
    fun _ ↦ ae_posMark_unitBoxMarkMeasure, hX_m, hX_nc, fun _ _ ↦ one_ne_zero,
    hφ_m, hψ_m, hφ_sr, hψ_mr, hα_s, hγ_s,
    hα01, hγ01, by norm_num [α], by norm_num [α], by norm_num [γ], by norm_num [γ], one_pos,
    hZ_u, hZ_m, ⟨hμ_u, ?_⟩, ⟨hμ_m, ?_⟩⟩
  · exact condIndepFun_twoSpecies_unmarked Λ β₀ hX_m β hφ_m hψ_m 2 hα_s hγ_s hi01 hα01 hγ01
      one_pos hZ_u
  · exact condIndepFun_twoSpecies_marked Λ β₀ hX_m β hφ_m hψ_m 2 hα_s hγ_s hi01 hα01 hγ01
      one_pos hZ_m

end Papers.arxiv_2205_03967
