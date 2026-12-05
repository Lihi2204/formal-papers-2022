module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2208_07610.GrowDuality
public import Papers.arxiv_2208_07610.MainTheorem

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Composite Invariant Hypotheses: KL Minimization, GROW, Fixed Priors, and REGROW Counterexample

Formalizes Section 7 (`sec:comp-invar-hypoth`) of Pérez-Ortiz, Lardy, de Heide, and Grünwald,
*E-statistics, group invariance and anytime valid testing* (`arXiv:2208.07610`), both in modular
form (taking the `G`-indexed Theorem 2 mixture-KL minimization equality as a hypothesis) and wired
directly to Theorem 2 (`main_theorem_kl_inf_eq`, `main_theorem_kl_inf_eq_of_bondarAmenable`):

1. **Prior-mixed kernels & marginal factorization**: `priorMixedKernel`, Fubini associativity
   (`mixtureMeasure_priorMixedKernel`), `G`-invariance (`isGroupInvariantKernel_priorMixedKernel`),
   and pushforward along `m` (`map_mixtureMeasure_prod_eq`, `map_priorMixedKernel_eq`).
2. **Composite-invariant KL minimization (`prop:composite_invariant_grow`)**:
   `composite_invariant_kl_inf_eq`, `composite_invariant_kl_inf_eq_of_main_theorem`,
   `composite_invariant_kl_inf_eq_of_bondarAmenable`.
3. **GROW & conditional REGROW (`cor:composite`)**: `composite_invariant_grow`,
   `composite_invariant_grow_of_dom`, `composite_invariant_relGrow_of_const_oracle`,
   `composite_invariant_relGrow_of_subsingleton`, and their Theorem 2-wired counterparts
   `composite_invariant_grow_of_main_theorem`, `composite_invariant_grow_of_dom_of_main_theorem`,
   `composite_invariant_relGrow_of_main_theorem_of_const_oracle`,
   `composite_invariant_relGrow_of_main_theorem_of_subsingleton`.
4. **Fixed priors on the invariant parameter (`cor:delta_fixed_prior`)**:
   `delta_fixed_prior_grow_and_relGrow`, `delta_fixed_prior_grow_and_relGrow_of_main_theorem`.
5. **Counterexample to the unconditional REGROW claim of `cor:composite`**:
   `not_relGrow_cor_composite_when_delta_composite` on `G = Unit`, `Δ₀ = Unit`, `Δ₁ = Fin 2`,
   `Ω = Fin 3`.

## Main declarations

- `Papers.«arxiv-2208.07610».priorMixedKernel`, `Papers.«arxiv-2208.07610».priorMixedKernel_def`,
  `Papers.«arxiv-2208.07610».priorMixedKernel_apply`,
  `Papers.«arxiv-2208.07610».priorMixedKernel_eq_mixtureMeasure_comap`,
  `Papers.«arxiv-2208.07610».mixtureMeasure_priorMixedKernel`,
  `Papers.«arxiv-2208.07610».map_mixtureMeasure_prod_eq`,
  `Papers.«arxiv-2208.07610».map_priorMixedKernel_eq`,
  `Papers.«arxiv-2208.07610».isGroupInvariantKernel_priorMixedKernel`.
- `Papers.«arxiv-2208.07610».composite_invariant_kl_inf_eq`,
  `Papers.«arxiv-2208.07610».composite_invariant_grow`,
  `Papers.«arxiv-2208.07610».composite_invariant_grow_of_dom`,
  `Papers.«arxiv-2208.07610».isRelGrowEStatistic_iff_isGrowEStatistic_of_const_oracle`,
  `Papers.«arxiv-2208.07610».oracleBestGrowth_eq_first_of_isGroupInvariantProd`,
  `Papers.«arxiv-2208.07610».composite_invariant_relGrow_of_const_oracle`,
  `Papers.«arxiv-2208.07610».composite_invariant_relGrow_of_subsingleton`,
  `Papers.«arxiv-2208.07610».delta_fixed_prior_grow_and_relGrow`,
  `Papers.«arxiv-2208.07610».not_relGrow_cor_composite_when_delta_composite`.
- `Papers.«arxiv-2208.07610».composite_invariant_kl_inf_eq_of_bondarAmenable`,
  `Papers.«arxiv-2208.07610».composite_invariant_kl_inf_eq_of_main_theorem`,
  `Papers.«arxiv-2208.07610».composite_invariant_grow_of_main_theorem`,
  `Papers.«arxiv-2208.07610».composite_invariant_grow_of_dom_of_main_theorem`,
  `Papers.«arxiv-2208.07610».composite_invariant_relGrow_of_main_theorem_of_const_oracle`,
  `Papers.«arxiv-2208.07610».composite_invariant_relGrow_of_main_theorem_of_subsingleton`,
  `Papers.«arxiv-2208.07610».delta_fixed_prior_grow_and_relGrow_of_main_theorem`.

## Source correspondence

From `HaarPaper.tex` (`arXiv:2208.07610`, Section 7):
- `\label{prop:composite_invariant_grow}` (`\label{eq:superpair}`,
  `\label{eq:lwr_bd_inf_kl_composite}`, `\label{eq:marginal_kl_minimization}`):
  `priorMixedKernel`, `mixtureMeasure_priorMixedKernel`, `map_mixtureMeasure_prod_eq`,
  `composite_invariant_kl_inf_eq`, `composite_invariant_kl_inf_eq_of_main_theorem`,
  `composite_invariant_kl_inf_eq_of_bondarAmenable`.
- `\label{cor:composite}`: `composite_invariant_grow`, `composite_invariant_grow_of_dom`,
  `composite_invariant_relGrow_of_const_oracle`, `composite_invariant_relGrow_of_subsingleton`,
  `composite_invariant_grow_of_main_theorem`, `composite_invariant_grow_of_dom_of_main_theorem`,
  `composite_invariant_relGrow_of_main_theorem_of_const_oracle`,
  `composite_invariant_relGrow_of_main_theorem_of_subsingleton`,
  `not_relGrow_cor_composite_when_delta_composite`.
- `\label{cor:delta_fixed_prior}`: `delta_fixed_prior_grow_and_relGrow`,
  `delta_fixed_prior_grow_and_relGrow_of_main_theorem`.

-/

@[expose] public section
noncomputable section

open Filter Function Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2208_07610

/-! ### Part 1: Prior-Mixed Kernels and Marginal Factorization -/

section PriorMixedKernel

variable {G Δ Ω ℳ : Type*} [MeasurableSpace G] [MeasurableSpace Δ]
  [MeasurableSpace Ω] [MeasurableSpace ℳ]

/-- The `G`-indexed kernel integrating out `δ : Δ` against a prior `π : Measure Δ`. -/
def priorMixedKernel (κ : Kernel (G × Δ) Ω) (π : Measure Δ) : Kernel G Ω :=
  κ ∘ₖ (Kernel.id ×ₖ Kernel.const G π)

lemma priorMixedKernel_def (κ : Kernel (G × Δ) Ω) (π : Measure Δ) :
    priorMixedKernel κ π = κ ∘ₖ (Kernel.id ×ₖ Kernel.const G π) := rfl

/-- Evaluating `priorMixedKernel κ π` on a measurable set integrates `κ (g, δ) s` against `π`. -/
@[simp, grind =]
lemma priorMixedKernel_apply (κ : Kernel (G × Δ) Ω) (π : Measure Δ) [SFinite π] (g : G)
    {s : Set Ω} (hs : MeasurableSet s) :
    priorMixedKernel κ π g s = ∫⁻ δ, κ (g, δ) s ∂π := by
  rw [priorMixedKernel_def, Kernel.comp_apply' _ _ _ hs,
    Kernel.lintegral_id_prod (Kernel.measurable_coe κ hs), Kernel.const_apply]

/-- Pointwise identification of `priorMixedKernel κ π g` with the Bayes mixture of the slice. -/
lemma priorMixedKernel_eq_mixtureMeasure_comap (κ : Kernel (G × Δ) Ω) (π : Measure Δ) [SFinite π]
    (g : G) :
    priorMixedKernel κ π g =
      mixtureMeasure (κ.comap (fun δ ↦ (g, δ)) (measurable_const.prodMk measurable_id)) π := by
  ext s hs
  rw [priorMixedKernel_apply κ π g hs, mixtureMeasure_apply _ _ hs]
  exact lintegral_congr fun δ ↦ congrArg (fun μ : Measure Ω ↦ μ s) (Kernel.comap_apply _ _ _).symm

/-- Mixing a Markov kernel over `G × Δ` against a probability prior yields a Markov kernel. -/
instance isMarkovKernel_priorMixedKernel (κ : Kernel (G × Δ) Ω) (π : Measure Δ)
    [IsMarkovKernel κ] [IsProbabilityMeasure π] : IsMarkovKernel (priorMixedKernel κ π) := by
  rw [priorMixedKernel_def]; infer_instance

/-- Fubini associativity: mixing `priorMixedKernel κ π` against `ρ` equals mixing `κ` against
`ρ.prod π`. -/
theorem mixtureMeasure_priorMixedKernel (κ : Kernel (G × Δ) Ω) (π : Measure Δ) [SFinite π]
    (ρ : Measure G) :
    mixtureMeasure (priorMixedKernel κ π) ρ = mixtureMeasure κ (ρ.prod π) := by
  ext s hs
  rw [mixtureMeasure_apply _ _ hs, mixtureMeasure_apply _ _ hs,
    lintegral_prod _ (Kernel.measurable_coe κ hs).aemeasurable]
  exact lintegral_congr fun g ↦ priorMixedKernel_apply κ π g hs

/-- Pushing `mixtureMeasure κ μ` along `m` yields `mixtureMeasure κ_M (μ.map Prod.snd)`. -/
theorem map_mixtureMeasure_prod_eq {κ : Kernel (G × Δ) Ω} {κ_M : Kernel Δ ℳ}
    {m : Ω → ℳ} (hm : Measurable m) (hκ : ∀ g δ, (κ (g, δ)).map m = κ_M δ)
    (μ : Measure (G × Δ)) :
    (mixtureMeasure κ μ).map m = mixtureMeasure κ_M (μ.map Prod.snd) := by
  ext s hs
  rw [Measure.map_apply hm hs, mixtureMeasure_apply κ μ (hm hs), mixtureMeasure_apply κ_M _ hs,
    lintegral_map (Kernel.measurable_coe κ_M hs) measurable_snd]
  exact lintegral_congr fun p ↦ by rw [← Measure.map_apply hm hs, hκ p.1 p.2]

/-- Pushing `priorMixedKernel κ π g` along `m` is constant in `g` and equals
`mixtureMeasure κ_M π`. -/
theorem map_priorMixedKernel_eq {κ : Kernel (G × Δ) Ω} {κ_M : Kernel Δ ℳ}
    {m : Ω → ℳ} (hm : Measurable m) (hκ : ∀ g δ, (κ (g, δ)).map m = κ_M δ)
    (π : Measure Δ) [SFinite π] (g : G) :
    (priorMixedKernel κ π g).map m = mixtureMeasure κ_M π := by
  ext s hs
  rw [Measure.map_apply hm hs, priorMixedKernel_apply κ π g (hm hs), mixtureMeasure_apply κ_M π hs]
  exact lintegral_congr fun δ ↦ by rw [← Measure.map_apply hm hs, hκ g δ]

/-- `G`-invariance in the first coordinate is preserved by `priorMixedKernel`. -/
theorem isGroupInvariantKernel_priorMixedKernel [Group G] [MulAction G Ω]
    [MeasurableConstSMul G Ω] {κ : Kernel (G × Δ) Ω}
    (hinv : ∀ g h δ, (κ (h, δ)).map (g • ·) = κ (g * h, δ))
    (π : Measure Δ) [SFinite π] :
    IsGroupInvariantKernel (priorMixedKernel κ π) := by
  rw [isGroupInvariantKernel_iff]
  intro g h; ext s hs
  rw [Measure.map_apply (measurable_const_smul g) hs,
    priorMixedKernel_apply κ π h (measurable_const_smul g hs),
    priorMixedKernel_apply κ π (g * h) hs]
  exact lintegral_congr fun δ ↦ by rw [← Measure.map_apply (measurable_const_smul g) hs, hinv g h δ]

end PriorMixedKernel

/-! ### Part 2: Proposition `prop:composite_invariant_grow` and Corollary `cor:composite` -/

section CompositeInvariantGrow

variable {G Δ₀ Δ₁ Ω ℳ : Type*} [MeasurableSpace G] [MeasurableSpace Δ₀]
  [MeasurableSpace Δ₁] [MeasurableSpace Ω] [MeasurableSpace ℳ]

private lemma isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure (α × β)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (ν.map Prod.snd) :=
  ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **Proposition `prop:composite_invariant_grow`**: minimizing KL over joint probability priors on
`(G × Δ₀, G × Δ₁)` equals the reduced minimum
`klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)` whenever `(π₀s, π₁s)` minimizes the
marginal KL and the induced `G`-indexed mixed kernels satisfy the Theorem 2 KL equality. -/
theorem composite_invariant_kl_inf_eq
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (m : Ω → ℳ) (hm : Measurable m) (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀))
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁s) ρ₁)
          (mixtureMeasure (priorMixedKernel κ₀ π₀s) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)) :
    (⨅ (ν₀ : Measure (G × Δ₀)) (_ : IsProbabilityMeasure ν₀) (ν₁ : Measure (G × Δ₁))
        (_ : IsProbabilityMeasure ν₁), klDiv (mixtureMeasure κ₁ ν₁) (mixtureMeasure κ₀ ν₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) := by
  refine le_antisymm ?_ ?_
  · rw [← hmain]
    refine le_iInf₂ fun ρ₀ hρ₀ ↦ le_iInf₂ fun ρ₁ hρ₁ ↦ ?_
    rw [mixtureMeasure_priorMixedKernel κ₁ π₁s ρ₁, mixtureMeasure_priorMixedKernel κ₀ π₀s ρ₀]
    exact iInf₂_le_of_le (ρ₀.prod π₀s) (inferInstance : IsProbabilityMeasure (ρ₀.prod π₀s))
      (iInf₂_le (ρ₁.prod π₁s) (inferInstance : IsProbabilityMeasure (ρ₁.prod π₁s)))
  · refine le_iInf₂ fun ν₀ hν₀ ↦ le_iInf₂ fun ν₁ hν₁ ↦ ?_
    calc klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)
        ≤ klDiv (mixtureMeasure κ₁_M (ν₁.map Prod.snd)) (mixtureMeasure κ₀_M (ν₀.map Prod.snd)) :=
          hmin _ _ (isProbabilityMeasure_map_snd ν₀) (isProbabilityMeasure_map_snd ν₁)
      _ = klDiv ((mixtureMeasure κ₁ ν₁).map m) ((mixtureMeasure κ₀ ν₀).map m) := by
          rw [map_mixtureMeasure_prod_eq hm hm₁ ν₁, map_mixtureMeasure_prod_eq hm hm₀ ν₀]
      _ ≤ klDiv (mixtureMeasure κ₁ ν₁) (mixtureMeasure κ₀ ν₀) := klDiv_map_le _ _ hm

private lemma exists_prob_of_iInf_klDiv_ne_top {κ₀ κ₁ : Kernel G Ω} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure κ₁ ρ₁) (mixtureMeasure κ₀ ρ₀)) = c) :
    ∃ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀)
      (ρ₁ : Measure G) (_ : IsProbabilityMeasure ρ₁), True := by
  have hlt : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
      (_ : IsProbabilityMeasure ρ₁),
      klDiv (mixtureMeasure κ₁ ρ₁) (mixtureMeasure κ₀ ρ₀)) < ⊤ := hmain ▸ hc.lt_top
  obtain ⟨ρ₀, hρ₀, ρ₁, hρ₁, -⟩ : ∃ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀)
      (ρ₁ : Measure G) (_ : IsProbabilityMeasure ρ₁),
      klDiv (mixtureMeasure κ₁ ρ₁) (mixtureMeasure κ₀ ρ₀) < ⊤ := by
    simpa only [iInf_lt_iff] using hlt
  exact ⟨ρ₀, hρ₀, ρ₁, hρ₁, trivial⟩

/-- **Corollary `cor:composite` (Radon–Nikodym form)**: under the assumptions of
`composite_invariant_kl_inf_eq` together with finite mixture KL, componentwise finite alternative
KL, and null absolute continuity `κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s`, the invariance-reduced
Bayes-marginal likelihood ratio `T*(x) = ((QsM.rnDeriv PsM) (m x)).toReal` is a GROW e-statistic
achieving `growObjective κ₁ T* = (klDiv QsM PsM).toReal` and KL–GROW minimax duality. -/
theorem composite_invariant_grow
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (m : Ω → ℳ) (hm : Measurable m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    (hfin : klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀))
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁s) ρ₁)
          (mixtureMeasure (priorMixedKernel κ₀ π₀s) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    let Tstar : Ω → ℝ := fun x ↦ (QsM.rnDeriv PsM (m x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv QsM PsM).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ p, HasLogGrowth (κ₁ p) T),
        ⨅ p, ((∫ x, Real.log (T x) ∂(κ₁ p) : ℝ) : EReal)) = ((klDiv QsM PsM).toReal : EReal) := by
  intro PsM QsM Tstar
  obtain ⟨ρ₀, hρ₀, ρ₁, hρ₁, -⟩ := exists_prob_of_iInf_klDiv_ne_top hfin hmain
  have hP0_map : (mixtureMeasure κ₀ (ρ₀.prod π₀s)).map m = PsM := by
    rw [map_mixtureMeasure_prod_eq hm hm₀, Measure.map_snd_prod, measure_univ, one_smul]
  have hQ1_map : (mixtureMeasure κ₁ (ρ₁.prod π₁s)).map m = QsM := by
    rw [map_mixtureMeasure_prod_eq hm hm₁, Measure.map_snd_prod, measure_univ, one_smul]
  have hinf := composite_invariant_kl_inf_eq κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hmin hmain
  have hres := ghk_theo1_rnDeriv κ₀ κ₁ m hm (ρ₀.prod π₀s) (ρ₁.prod π₁s)
    (by rwa [hP0_map, hQ1_map]) (fun p ↦ by rw [hm₀ p.1 p.2, hP0_map]; exact hac₀ p.2)
    (fun p ↦ by rw [hm₁ p.1 p.2, hP0_map]; exact hfin₁ p.2)
    (fun ν₀ ν₁ hν₀ hν₁ ↦ by
      rw [hP0_map, hQ1_map, map_mixtureMeasure_prod_eq hm hm₀ ν₀,
        map_mixtureMeasure_prod_eq hm hm₁ ν₁]
      exact hmin _ _ (isProbabilityMeasure_map_snd ν₀) (isProbabilityMeasure_map_snd ν₁))
    (by rwa [hP0_map, hQ1_map])
  simpa only [hP0_map, hQ1_map] using hres

/-- **Corollary `cor:composite` (dominated density-ratio form)**: under a `σ`-finite dominating
measure `μ_M` on `ℳ` with `κ₀_M δ₀ ≪ μ_M` for all `δ₀`, the ratio of Bayes-marginal densities
`T*(x) = (QsM.rnDeriv μ_M (m x)).toReal / (PsM.rnDeriv μ_M (m x)).toReal` is a GROW e-statistic
achieving `growObjective κ₁ T* = (klDiv QsM PsM).toReal` and KL–GROW minimax duality. -/
theorem composite_invariant_grow_of_dom
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (m : Ω → ℳ) (hm : Measurable m) (μ_M : Measure ℳ) [SigmaFinite μ_M]
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (hdom₀ : ∀ δ₀, κ₀_M δ₀ ≪ μ_M)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    (hfin : klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀))
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁s) ρ₁)
          (mixtureMeasure (priorMixedKernel κ₀ π₀s) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    let Tstar : Ω → ℝ := fun x ↦ (QsM.rnDeriv μ_M (m x)).toReal / (PsM.rnDeriv μ_M (m x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv QsM PsM).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ p, HasLogGrowth (κ₁ p) T),
        ⨅ p, ((∫ x, Real.log (T x) ∂(κ₁ p) : ℝ) : EReal)) = ((klDiv QsM PsM).toReal : EReal) := by
  intro PsM QsM Tstar
  obtain ⟨ρ₀, hρ₀, ρ₁, hρ₁, -⟩ := exists_prob_of_iInf_klDiv_ne_top hfin hmain
  have hP0_map : (mixtureMeasure κ₀ (ρ₀.prod π₀s)).map m = PsM := by
    rw [map_mixtureMeasure_prod_eq hm hm₀, Measure.map_snd_prod, measure_univ, one_smul]
  have hQ1_map : (mixtureMeasure κ₁ (ρ₁.prod π₁s)).map m = QsM := by
    rw [map_mixtureMeasure_prod_eq hm hm₁, Measure.map_snd_prod, measure_univ, one_smul]
  have hinf := composite_invariant_kl_inf_eq κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hmin hmain
  have hres := ghk_theo1 κ₀ κ₁ m hm μ_M (fun p ↦ by rw [hm₀ p.1 p.2]; exact hdom₀ p.2)
    (ρ₀.prod π₀s) (ρ₁.prod π₁s) (by rwa [hP0_map, hQ1_map])
    (fun p ↦ by rw [hm₁ p.1 p.2, hP0_map]; exact hfin₁ p.2)
    (fun ν₀ ν₁ hν₀ hν₁ ↦ by
      rw [hP0_map, hQ1_map, map_mixtureMeasure_prod_eq hm hm₀ ν₀,
        map_mixtureMeasure_prod_eq hm hm₁ ν₁]
      exact hmin _ _ (isProbabilityMeasure_map_snd ν₀) (isProbabilityMeasure_map_snd ν₁))
    (by rwa [hP0_map, hQ1_map])
  simpa only [hP0_map, hQ1_map] using hres

private lemma ereal_iInf_sub_const_eq {ι : Type*} (f : ι → ℝ) (c : ℝ) :
    (⨅ i, ((f i - c : ℝ) : EReal)) = (⨅ i, ((f i : ℝ) : EReal)) + ((-c : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ by
    calc (⨅ j, ((f j : ℝ) : EReal)) + ((-c : ℝ) : EReal)
        ≤ ((f i : ℝ) : EReal) + ((-c : ℝ) : EReal) := by gcongr; exact iInf_le _ i
      _ = ((f i - c : ℝ) : EReal) := by rw [← EReal.coe_add, sub_eq_add_neg])
  have hadd : (⨅ i, ((f i - c : ℝ) : EReal)) + ((c : ℝ) : EReal) ≤ ⨅ i, ((f i : ℝ) : EReal) :=
    le_iInf fun i ↦ calc
      (⨅ j, ((f j - c : ℝ) : EReal)) + ((c : ℝ) : EReal)
          ≤ ((f i - c : ℝ) : EReal) + ((c : ℝ) : EReal) := by gcongr; exact iInf_le _ i
        _ = ((f i : ℝ) : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
  calc (⨅ i, ((f i - c : ℝ) : EReal))
      = (⨅ i, ((f i - c : ℝ) : EReal)) + ((c : ℝ) : EReal) + ((-c : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
    _ ≤ (⨅ i, ((f i : ℝ) : EReal)) + ((-c : ℝ) : EReal) := by gcongr

/-- Whenever `oracleBestGrowth P (Q θ₁)` is constant in `θ₁`, relatively GROW and GROW coincide. -/
theorem isRelGrowEStatistic_iff_isGrowEStatistic_of_const_oracle {Θ₀ Θ₁ : Type*}
    {P : Θ₀ → Measure Ω} {Q : Θ₁ → Measure Ω}
    (hconst : ∀ a b : Θ₁, oracleBestGrowth P (Q a) = oracleBestGrowth P (Q b)) (T : Ω → ℝ) :
    IsRelGrowEStatistic P Q T ↔ IsGrowEStatistic P Q T := by
  rcases isEmpty_or_nonempty Θ₁ with _ | ⟨⟨θ₀⟩⟩
  · simp [isRelGrowEStatistic_iff, isGrowEStatistic_iff]
  · set c := oracleBestGrowth P (Q θ₀)
    have hc : ∀ θ₁ : Θ₁, oracleBestGrowth P (Q θ₁) = c := fun θ₁ ↦ hconst θ₁ θ₀
    simp only [isRelGrowEStatistic_iff, isGrowEStatistic_iff, hc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₄_congr fun T' _ _ _ ↦ ?_
    rw [ereal_iInf_sub_const_eq, ereal_iInf_sub_const_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ by gcongr⟩
    have hadd : (⨅ θ₁, ((∫ x, Real.log (T' x) ∂(Q θ₁) : ℝ) : EReal)) + ((-c : ℝ) : EReal) +
        ((c : ℝ) : EReal) ≤ (⨅ θ₁, ((∫ x, Real.log (T x) ∂(Q θ₁) : ℝ) : EReal)) +
        ((-c : ℝ) : EReal) + ((c : ℝ) : EReal) := by gcongr
    rwa [add_assoc, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero,
      add_zero] at hadd

/-- For composite-invariant kernels `κ₀, κ₁` that are `G`-invariant in their first coordinate,
`oracleBestGrowth κ₀ (κ₁ (g, δ₁))` is independent of `g : G`. -/
theorem oracleBestGrowth_eq_first_of_isGroupInvariantProd [Group G] [MulAction G Ω]
    [MeasurableConstSMul G Ω] {κ₀ : Kernel (G × Δ₀) Ω} {κ₁ : Kernel (G × Δ₁) Ω}
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁)) (g h : G) (δ₁ : Δ₁) :
    oracleBestGrowth κ₀ (κ₁ (g, δ₁)) = oracleBestGrowth κ₀ (κ₁ (h, δ₁)) := by
  have hsub : ∀ g₁ g₂ : G,
      {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic κ₀ T ∧
        HasLogGrowth (κ₁ (g₁, δ₁)) T ∧ r = ∫ x, Real.log (T x) ∂(κ₁ (g₁, δ₁))} ⊆
      {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic κ₀ T ∧
        HasLogGrowth (κ₁ (g₂, δ₁)) T ∧ r = ∫ x, Real.log (T x) ∂(κ₁ (g₂, δ₁))} := by
    intro g₁ g₂ r ⟨T, hTm, hTe, hTlog, hr⟩
    set a := g₂ * g₁⁻¹
    have hsmul : Measurable (fun x : Ω ↦ a⁻¹ • x) := measurable_const_smul a⁻¹
    have hmap₁ : (κ₁ (g₂, δ₁)).map (a⁻¹ • ·) = κ₁ (g₁, δ₁) := by rw [hinv₁ a⁻¹ g₂ δ₁]; simp [a]
    refine ⟨fun x ↦ T (a⁻¹ • x), hTm.comp hsmul, fun ⟨k, δ₀⟩ ↦ ?_, ?_, ?_⟩
    · have hmap₀ : (κ₀ (k, δ₀)).map (a⁻¹ • ·) = κ₀ (a⁻¹ * k, δ₀) := hinv₀ a⁻¹ k δ₀
      have hEk := hTe (a⁻¹ * k, δ₀)
      refine ⟨(integrable_map_measure hTm.aestronglyMeasurable hsmul.aemeasurable).1
          (hmap₀ ▸ hEk.integrable), ?_, ?_⟩
      · change ∀ᵐ x ∂(κ₀ (k, δ₀)), 0 ≤ T (a⁻¹ • x)
        exact ae_of_ae_map hsmul.aemeasurable (hmap₀ ▸ hEk.ae_nonneg)
      · rw [← integral_map hsmul.aemeasurable hTm.aestronglyMeasurable, hmap₀]
        exact hEk.integral_le_one
    · exact ⟨ae_of_ae_map hsmul.aemeasurable (hmap₁ ▸ hTlog.ae_pos),
        (integrable_map_measure hTm.log.aestronglyMeasurable hsmul.aemeasurable).1
          (hmap₁ ▸ hTlog.integrable_log)⟩
    · rw [hr, ← integral_map hsmul.aemeasurable hTm.log.aestronglyMeasurable, hmap₁]
  rw [oracleBestGrowth_def, oracleBestGrowth_def]
  exact congrArg sSup (Subset.antisymm (hsub g h) (hsub h g))

/-- **Corollary `cor:composite` (REGROW under constant oracle growth)**: when `oracleBestGrowth`
is constant on `G × Δ₁`, the GROW e-statistic `T*` of `composite_invariant_grow` is also
relatively GROW. -/
theorem composite_invariant_relGrow_of_const_oracle
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (m : Ω → ℳ) (hm : Measurable m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    (hfin : klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀))
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁s) ρ₁)
          (mixtureMeasure (priorMixedKernel κ₀ π₀s) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s))
    (hconst : ∀ p q : G × Δ₁, oracleBestGrowth κ₀ (κ₁ p) = oracleBestGrowth κ₀ (κ₁ q)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    IsRelGrowEStatistic κ₀ κ₁ (fun x ↦ (QsM.rnDeriv PsM (m x)).toReal) :=
  (isRelGrowEStatistic_iff_isGrowEStatistic_of_const_oracle hconst _).2
    (composite_invariant_grow κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hfin hac₀ hfin₁ hmin hmain).1

/-- Specialization of `composite_invariant_relGrow_of_const_oracle` to `[Subsingleton Δ₁]` under
`G`-invariance: constancy of `oracleBestGrowth` holds automatically via
`oracleBestGrowth_eq_first_of_isGroupInvariantProd`. -/
theorem composite_invariant_relGrow_of_subsingleton [Group G] [MulAction G Ω]
    [MeasurableConstSMul G Ω] [Subsingleton Δ₁]
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    (hfin : klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀))
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁s) ρ₁)
          (mixtureMeasure (priorMixedKernel κ₀ π₀s) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    IsRelGrowEStatistic κ₀ κ₁ (fun x ↦ (QsM.rnDeriv PsM (m x)).toReal) := by
  refine composite_invariant_relGrow_of_const_oracle κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s
    hfin hac₀ hfin₁ hmin hmain fun ⟨g, δ⟩ ⟨h, δ'⟩ ↦ ?_
  rw [Subsingleton.elim δ δ']
  exact oracleBestGrowth_eq_first_of_isGroupInvariantProd hinv₀ hinv₁ g h δ'

end CompositeInvariantGrow

/-! ### Part 3: Fixed Proper Priors on the Invariant Parameter (`cor:delta_fixed_prior`) -/

section FixedPrior

variable {G Δ₀ Δ₁ Ω ℳ : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Δ₀]
  [MeasurableSpace Δ₁] [MeasurableSpace Ω] [MeasurableSpace ℳ]
  [MulAction G Ω] [MeasurableConstSMul G Ω]

/-- **Corollary `cor:delta_fixed_prior`**: for any fixed probability priors `π₀t` on `Δ₀` and `π₁t`
on `Δ₁`, if the induced `G`-indexed mixed models `κ₀t = priorMixedKernel κ₀ π₀t` and
`κ₁t = priorMixedKernel κ₁ π₁t` satisfy the Theorem 2 mixture-KL equality and finite marginal KL,
then `Tstar(x) = ((mixtureMeasure κ₁_M π₁t).rnDeriv (mixtureMeasure κ₀_M π₀t) (m x)).toReal` is
both GROW and relatively GROW for testing `κ₀t` against `κ₁t`. -/
theorem delta_fixed_prior_grow_and_relGrow
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀t : Measure Δ₀) [IsProbabilityMeasure π₀t] (π₁t : Measure Δ₁) [IsProbabilityMeasure π₁t]
    (hfin : klDiv (mixtureMeasure κ₁_M π₁t) (mixtureMeasure κ₀_M π₀t) ≠ ⊤)
    (hmain : (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁t) ρ₁)
          (mixtureMeasure (priorMixedKernel κ₀ π₀t) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁t) (mixtureMeasure κ₀_M π₀t)) :
    let κ₀t := priorMixedKernel κ₀ π₀t; let κ₁t := priorMixedKernel κ₁ π₁t
    let PtM := mixtureMeasure κ₀_M π₀t; let QtM := mixtureMeasure κ₁_M π₁t
    let Tstar : Ω → ℝ := fun x ↦ (QtM.rnDeriv PtM (m x)).toReal
    IsGrowEStatistic κ₀t κ₁t Tstar ∧ IsRelGrowEStatistic κ₀t κ₁t Tstar ∧
      growObjective κ₁t Tstar = (klDiv QtM PtM).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀t T)
          (_ : ∀ g, HasLogGrowth (κ₁t g) T),
        ⨅ g, ((∫ x, Real.log (T x) ∂(κ₁t g) : ℝ) : EReal)) = ((klDiv QtM PtM).toReal : EReal) := by
  intro κ₀t κ₁t PtM QtM Tstar
  obtain ⟨hgrow, hobj, hdual⟩ := ghk_theo1_simple_marginal κ₀t κ₁t m hm PtM QtM
    (map_priorMixedKernel_eq hm hm₀ π₀t) (map_priorMixedKernel_eq hm hm₁ π₁t) hfin hmain
  exact ⟨hgrow, (isRelGrowEStatistic_iff_isGrowEStatistic
    (isGroupInvariantKernel_priorMixedKernel hinv₀ π₀t)
    (isGroupInvariantKernel_priorMixedKernel hinv₁ π₁t) Tstar).2 hgrow, hobj, hdual⟩

end FixedPrior

/-! ### Part 4: Counterexample to the REGROW Claim of `cor:composite` -/

section CounterexampleRelGrow

private def fin3Measure (w : Fin 3 → ℝ) : Measure (Fin 3) :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x)

private lemma fin3Measure_singleton (w : Fin 3 → ℝ) (x : Fin 3) :
    fin3Measure w {x} = ENNReal.ofReal (w x) := by
  rw [fin3Measure, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma isFiniteMeasure_fin3Measure (w : Fin 3 → ℝ) : IsFiniteMeasure (fin3Measure w) := ⟨by
  rw [fin3Measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, Fin.sum_univ_three]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
    ENNReal.ofReal_lt_top⟩⟩

private lemma isProbabilityMeasure_fin3Measure {w : Fin 3 → ℝ} (hnn : ∀ x, 0 ≤ w x)
    (hsum : w 0 + w 1 + w 2 = 1) : IsProbabilityMeasure (fin3Measure w) := ⟨by
  rw [fin3Measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, Fin.sum_univ_three, ← ENNReal.ofReal_add (hnn 0) (hnn 1),
    ← ENNReal.ofReal_add (add_nonneg (hnn 0) (hnn 1)) (hnn 2), hsum, ENNReal.ofReal_one]⟩

private lemma ac_fin3Measure {u w : Fin 3 → ℝ} (hw : ∀ x, 0 < w x) :
    fin3Measure u ≪ fin3Measure w := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
  rw [eq_empty_iff_forall_notMem.2 fun y hy ↦ (by rw [fin3Measure_singleton]; exact
    (ENNReal.ofReal_pos.2 (hw y)).ne' : fin3Measure w {y} ≠ 0)
    (measure_mono_null (singleton_subset_iff.2 hy) hs), measure_empty]

private lemma integral_fin3Measure {w : Fin 3 → ℝ} (hnn : ∀ x, 0 ≤ w x) (f : Fin 3 → ℝ) :
    ∫ x, f x ∂(fin3Measure w) = w 0 * f 0 + w 1 * f 1 + w 2 * f 2 := by
  have _ := isFiniteMeasure_fin3Measure w
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [measureReal_def, fin3Measure_singleton, ENNReal.toReal_ofReal (hnn _), smul_eq_mul]

private lemma rnDeriv_fin3Measure {u w : Fin 3 → ℝ} (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 < w x)
    (x : Fin 3) : ((fin3Measure u).rnDeriv (fin3Measure w) x).toReal = u x / w x := by
  have _ := isFiniteMeasure_fin3Measure u; have _ := isFiniteMeasure_fin3Measure w
  have h1 : fin3Measure w {x} ≠ 0 := by
    rw [fin3Measure_singleton]; exact (ENNReal.ofReal_pos.2 (hw x)).ne'
  have h2 : fin3Measure w {x} ≠ ⊤ := by rw [fin3Measure_singleton]; exact ENNReal.ofReal_ne_top
  have hset := congrArg (fun μ : Measure (Fin 3) ↦ μ {x})
    (Measure.withDensity_rnDeriv_eq (fin3Measure u) (fin3Measure w) (ac_fin3Measure hw))
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton] at hset
  have hdiv : (fin3Measure u).rnDeriv (fin3Measure w) x = fin3Measure u {x} / fin3Measure w {x} :=
    (ENNReal.eq_div_iff h1 h2).2 ((mul_comm _ _).trans hset)
  rw [hdiv, fin3Measure_singleton, fin3Measure_singleton, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (hu x), ENNReal.toReal_ofReal (hw x).le]

private lemma toReal_klDiv_fin3Measure {u w : Fin 3 → ℝ} (hu : ∀ x, 0 < u x) (hw : ∀ x, 0 < w x)
    (hus : u 0 + u 1 + u 2 = 1) (hws : w 0 + w 1 + w 2 = 1) :
    (klDiv (fin3Measure u) (fin3Measure w)).toReal =
      u 0 * Real.log (u 0 / w 0) + u 1 * Real.log (u 1 / w 1) + u 2 * Real.log (u 2 / w 2) := by
  have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hu x).le) hus
  have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hw x).le) hws
  have hllr : llr (fin3Measure u) (fin3Measure w) = fun x ↦ Real.log (u x / w x) := by
    ext x; rw [llr_def]; exact congrArg Real.log (rnDeriv_fin3Measure (fun y ↦ (hu y).le) hw x)
  rw [toReal_klDiv_of_measure_eq (ac_fin3Measure hw) (by simp), hllr,
    integral_fin3Measure (fun y ↦ (hu y).le)]

private lemma oracleBestGrowth_singleton_fin3 {u w : Fin 3 → ℝ} (hu : ∀ x, 0 < u x)
    (hw : ∀ x, 0 < w x) (hus : u 0 + u 1 + u 2 = 1) (hws : w 0 + w 1 + w 2 = 1) :
    oracleBestGrowth (fun _ : Unit × Unit ↦ fin3Measure w) (fin3Measure u) =
      (klDiv (fin3Measure u) (fin3Measure w)).toReal := by
  have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hu x).le) hus
  have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hw x).le) hws
  have hfin : klDiv (fin3Measure u) (fin3Measure w) ≠ ⊤ :=
    klDiv_ne_top (ac_fin3Measure hw) Integrable.of_finite
  refine le_antisymm (oracleBestGrowth_le_toReal_klDiv (θ₀ := ((), ())) hfin) ?_
  have hTe : IsCompositeEStatistic (fun _ : Unit × Unit ↦ fin3Measure w) (fun x ↦ u x / w x) :=
    fun _ ↦ ⟨Integrable.of_finite, ae_of_all _ fun x ↦ div_nonneg (hu x).le (hw x).le, by
      rw [integral_fin3Measure (fun x ↦ (hw x).le)]
      have := mul_div_cancel₀ (u 0) (hw 0).ne'; have := mul_div_cancel₀ (u 1) (hw 1).ne'
      have := mul_div_cancel₀ (u 2) (hw 2).ne'; linarith⟩
  exact (by rw [integral_fin3Measure (fun x ↦ (hu x).le), toReal_klDiv_fin3Measure hu hw hus hws] :
      ∫ x, Real.log (u x / w x) ∂(fin3Measure u) = (klDiv (fin3Measure u) (fin3Measure w)).toReal) ▸
    integral_log_le_oracleBestGrowth (measurable_of_countable _) hTe
      ⟨ae_of_all _ fun x ↦ div_pos (hu x) (hw x), Integrable.of_finite⟩ ⟨((), ()), hfin⟩

/-- **Counterexample to the REGROW claim of `cor:composite`**: on `G = Unit`, `Δ₀ = Unit`,
`Δ₁ = Fin 2`, `Ω = Fin 3`, `m = id`, with `P = (1/4, 1/4, 1/2)`, `Q₀ = (1/2, 1/4, 1/4)`, and
`Q₁ = (3/4, 1/8, 1/8)`, all assumptions of `prop:composite_invariant_grow` hold with optimal priors
`π₀s = dirac ()`, `π₁s = dirac 0`. The Bayes-marginal likelihood ratio `T* = Q₀ / P` is GROW, yet
`oracleBestGrowth κ₀ Q₀ ≠ oracleBestGrowth κ₀ Q₁` and `¬ IsRelGrowEStatistic κ₀ κ₁ T*`. -/
theorem not_relGrow_cor_composite_when_delta_composite :
    ∃ (κ₀ : Kernel (Unit × Unit) (Fin 3)) (_ : IsMarkovKernel κ₀)
      (κ₁ : Kernel (Unit × Fin 2) (Fin 3)) (_ : IsMarkovKernel κ₁)
      (κ₀_M : Kernel Unit (Fin 3)) (_ : IsMarkovKernel κ₀_M)
      (κ₁_M : Kernel (Fin 2) (Fin 3)) (_ : IsMarkovKernel κ₁_M)
      (π₀s : Measure Unit) (_ : IsProbabilityMeasure π₀s)
      (π₁s : Measure (Fin 2)) (_ : IsProbabilityMeasure π₁s),
      (∀ g δ₀, (κ₀ (g, δ₀)).map id = κ₀_M δ₀) ∧ (∀ g δ₁, (κ₁ (g, δ₁)).map id = κ₁_M δ₁) ∧
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≠ ⊤ ∧
      (∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s) ∧
      (∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤) ∧
      (∀ (π₀ : Measure Unit) (π₁ : Measure (Fin 2)), IsProbabilityMeasure π₀ →
        IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
          klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀)) ∧
      ((⨅ (ρ₀ : Measure Unit) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure Unit)
          (_ : IsProbabilityMeasure ρ₁), klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁s) ρ₁)
            (mixtureMeasure (priorMixedKernel κ₀ π₀s) ρ₀)) =
        klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)) ∧
      let Tstar : Fin 3 → ℝ :=
        fun x ↦ ((mixtureMeasure κ₁_M π₁s).rnDeriv (mixtureMeasure κ₀_M π₀s) x).toReal
      IsGrowEStatistic κ₀ κ₁ Tstar ∧
        oracleBestGrowth κ₀ (κ₁ ((), 0)) ≠ oracleBestGrowth κ₀ (κ₁ ((), 1)) ∧
        ¬ IsRelGrowEStatistic κ₀ κ₁ Tstar := by
  let wP : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]; let w0 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let w1 : Fin 3 → ℝ := ![3 / 4, 1 / 8, 1 / 8]
  have hwP : ∀ x, 0 < wP x := fun x ↦ by fin_cases x <;> norm_num [wP]
  have hw0 : ∀ x, 0 < w0 x := fun x ↦ by fin_cases x <;> norm_num [w0]
  have hw1 : ∀ x, 0 < w1 x := fun x ↦ by fin_cases x <;> norm_num [w1]
  have hPs : wP 0 + wP 1 + wP 2 = 1 := by norm_num [wP]
  have h0s : w0 0 + w0 1 + w0 2 = 1 := by norm_num [w0]
  have h1s : w1 0 + w1 1 + w1 2 = 1 := by norm_num [w1]
  let P := fin3Measure wP; let Q₀ := fin3Measure w0; let Q₁ := fin3Measure w1
  have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hwP x).le) hPs
  have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hw0 x).le) h0s
  have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hw1 x).le) h1s
  let κ₀_M : Kernel Unit (Fin 3) := Kernel.const Unit P
  let κ₁_M : Kernel (Fin 2) (Fin 3) := ⟨fun i ↦ if i = 0 then Q₀ else Q₁, measurable_of_countable _⟩
  let κ₀ : Kernel (Unit × Unit) (Fin 3) := Kernel.const (Unit × Unit) P
  let κ₁ : Kernel (Unit × Fin 2) (Fin 3) := ⟨fun p ↦ κ₁_M p.2, measurable_of_countable _⟩
  have hκ₁M0 : κ₁_M 0 = Q₀ := rfl; have hκ₁M1 : κ₁_M 1 = Q₁ := rfl
  have hκ₁M_mk : IsMarkovKernel κ₁_M := ⟨fun i ↦ by fin_cases i <;> simpa [κ₁_M]⟩
  have hκ₁_mk : IsMarkovKernel κ₁ := ⟨fun p ↦ by
    change IsProbabilityMeasure (κ₁_M p.2); infer_instance⟩
  have hunit : ∀ (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ), ρ = Measure.dirac () := by
    intro ρ _; ext s _
    by_cases h : () ∈ s
    · rw [show s = Set.univ from Set.eq_univ_of_forall fun u ↦ by rwa [Subsingleton.elim u ()],
        measure_univ, measure_univ]
    · rw [show s = ∅ from Set.eq_empty_of_forall_notMem fun u hu ↦
        h (Subsingleton.elim u () ▸ hu), measure_empty, measure_empty]
  have hfin0 : klDiv Q₀ P ≠ ⊤ := klDiv_ne_top (ac_fin3Measure hwP) Integrable.of_finite
  have hfin1 : klDiv Q₁ P ≠ ⊤ := klDiv_ne_top (ac_fin3Measure hwP) Integrable.of_finite
  have hmin : ∀ (π₀ : Measure Unit) (π₁ : Measure (Fin 2)), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ →
      klDiv (mixtureMeasure κ₁_M (Measure.dirac 0)) (mixtureMeasure κ₀_M (Measure.dirac ())) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀) := by
    intro π₀ π₁ hπ₀ hπ₁
    rw [hunit π₀ hπ₀, mixtureMeasure_dirac, mixtureMeasure_dirac, hκ₁M0]
    change klDiv Q₀ P ≤ klDiv (mixtureMeasure κ₁_M π₁) P
    set t : ℝ := (π₁ {1}).toReal; have ht_nn : 0 ≤ t := ENNReal.toReal_nonneg
    have ht_le : t ≤ 1 := by
      simpa [t] using ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := π₁)))
    let wt : Fin 3 → ℝ := fun x ↦ (1 - t) * w0 x + t * w1 x
    have hwt : ∀ x, 0 < wt x := fun x ↦ by
      have := hw0 x; have := hw1 x; dsimp only [wt]
      rcases eq_or_lt_of_le ht_le with ht1 | htlt
      · rw [ht1]; linarith
      · nlinarith
    have hwts : wt 0 + wt 1 + wt 2 = 1 := by dsimp only [wt]; linear_combination (1-t)*h0s + t*h1s
    have hmix : mixtureMeasure κ₁_M π₁ = fin3Measure wt := by
      have h01 : π₁ {0} + π₁ {1} = 1 := by
        rw [← measure_union (by simp) (measurableSet_singleton 1),
          show ({0} : Set (Fin 2)) ∪ {1} = Set.univ by ext i; fin_cases i <;> simp, measure_univ]
      have hπ0 : (π₁ {0}).toReal = 1 - t := by
        have htr := congrArg ENNReal.toReal h01
        rw [ENNReal.toReal_add (measure_ne_top π₁ _) (measure_ne_top π₁ _),
          ENNReal.toReal_one] at htr; linarith
      have hsum : ∀ w (s : Set (Fin 3)),
          fin3Measure w s = ∑ x : Fin 3, s.indicator (fun y ↦ ENNReal.ofReal (w y)) x :=
        fun w s ↦ by rw [fin3Measure, withDensity_apply _ MeasurableSet.of_discrete,
          ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype]
      ext s _
      rw [mixtureMeasure_apply _ _ MeasurableSet.of_discrete, lintegral_fintype, Fin.sum_univ_two,
        hκ₁M0, hκ₁M1, hsum w0 s, hsum w1 s, hsum wt s, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx]
        rw [← ENNReal.ofReal_toReal (measure_ne_top π₁ {0}), hπ0,
          ← ENNReal.ofReal_toReal (measure_ne_top π₁ {1}), ← ENNReal.ofReal_mul (hw0 x).le,
          ← ENNReal.ofReal_mul (hw1 x).le, ← ENNReal.ofReal_add (by nlinarith [hw0 x])
            (by nlinarith [hw1 x])]
        congr 1; dsimp only [wt]; ring
      · simp [Set.indicator_of_notMem hx]
    rw [hmix]; have _ := isProbabilityMeasure_fin3Measure (fun x ↦ (hwt x).le) hwts
    have hfin_t : klDiv (fin3Measure wt) P ≠ ⊤ :=
      klDiv_ne_top (ac_fin3Measure hwP) Integrable.of_finite
    rw [← ENNReal.toReal_le_toReal hfin0 hfin_t, toReal_klDiv_fin3Measure hw0 hwP h0s hPs,
      toReal_klDiv_fin3Measure hwt hwP hwts hPs]
    have hkl_t0 : 0 ≤ (klDiv (fin3Measure wt) Q₀).toReal := ENNReal.toReal_nonneg
    rw [toReal_klDiv_fin3Measure hwt hw0 hwts h0s] at hkl_t0
    have hsplit : ∀ x, Real.log (wt x / wP x) = Real.log (wt x / w0 x) + Real.log (w0 x / wP x) :=
      fun x ↦ by rw [← Real.log_mul (div_pos (hwt x) (hw0 x)).ne' (div_pos (hw0 x) (hwP x)).ne',
        div_mul_div_cancel₀ (hw0 x).ne']
    simp_rw [hsplit]
    have hstep : w0 0 / wP 0 = 2 ∧ w0 1 / wP 1 = 1 ∧ w0 2 / wP 2 = 2⁻¹ := by norm_num [w0, wP]
    rw [hstep.1, hstep.2.1, hstep.2.2, Real.log_one, Real.log_inv]
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdiff : (wt 0 - w0 0) * Real.log 2 + (wt 2 - w0 2) * (-Real.log 2) =
        (3 / 8 : ℝ) * t * Real.log 2 := by dsimp only [wt]; norm_num [w0, w1]; ring
    nlinarith
  have hmain : (⨅ (ρ₀ : Measure Unit) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure Unit)
      (_ : IsProbabilityMeasure ρ₁),
      klDiv (mixtureMeasure (priorMixedKernel κ₁ (Measure.dirac 0)) ρ₁)
        (mixtureMeasure (priorMixedKernel κ₀ (Measure.dirac ())) ρ₀)) =
    klDiv (mixtureMeasure κ₁_M (Measure.dirac 0)) (mixtureMeasure κ₀_M (Measure.dirac ())) := by
    have hpair : ∀ (ρ₀ ρ₁ : Measure Unit) (_ : IsProbabilityMeasure ρ₀)
        (_ : IsProbabilityMeasure ρ₁),
        mixtureMeasure (priorMixedKernel κ₁ (Measure.dirac 0)) ρ₁ = Q₀ ∧
        mixtureMeasure (priorMixedKernel κ₀ (Measure.dirac ())) ρ₀ = P := fun ρ₀ ρ₁ h0 h1 ↦ by
      rw [hunit ρ₀ h0, hunit ρ₁ h1, mixtureMeasure_dirac, mixtureMeasure_dirac,
        priorMixedKernel_eq_mixtureMeasure_comap, priorMixedKernel_eq_mixtureMeasure_comap,
        mixtureMeasure_dirac, mixtureMeasure_dirac]; simp [κ₁, κ₁_M, κ₀]
    refine le_antisymm ?_ (le_iInf₂ fun ρ₀ hρ₀ ↦ le_iInf₂ fun ρ₁ hρ₁ ↦ ?_)
    · have h0 := hpair (Measure.dirac ()) (Measure.dirac ()) inferInstance inferInstance
      refine (iInf₂_le_of_le (Measure.dirac ()) (inferInstance : IsProbabilityMeasure _)
        (iInf₂_le (Measure.dirac ()) (inferInstance : IsProbabilityMeasure _))).trans ?_
      rw [h0.1, h0.2, mixtureMeasure_dirac, mixtureMeasure_dirac]; simp [κ₀_M, κ₁_M]
    · rw [(hpair ρ₀ ρ₁ hρ₀ hρ₁).1, (hpair ρ₀ ρ₁ hρ₀ hρ₁).2, mixtureMeasure_dirac,
        mixtureMeasure_dirac]; simp [κ₀_M, κ₁_M]
  have hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map id = κ₀_M δ₀ := fun _ _ ↦ by simp [κ₀, κ₀_M]
  have hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map id = κ₁_M δ₁ := fun _ _ ↦ by simp [κ₁]
  have hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M (Measure.dirac ()) := fun _ ↦ by
    rw [mixtureMeasure_dirac]
  have hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M (Measure.dirac ())) ≠ ⊤ := fun δ₁ ↦ by
    rw [mixtureMeasure_dirac]; fin_cases δ₁ <;> simpa [κ₀_M, κ₁_M]
  have hgrow := (composite_invariant_grow κ₀ κ₁ id measurable_id κ₀_M κ₁_M hm₀ hm₁
    (Measure.dirac ()) (Measure.dirac 0) (by simpa [κ₀_M, κ₁_M] using hfin0) hac₀ hfin₁
    hmin hmain).1
  have hor0 : oracleBestGrowth κ₀ Q₀ = (klDiv Q₀ P).toReal :=
    oracleBestGrowth_singleton_fin3 hw0 hwP h0s hPs
  have hor1 : oracleBestGrowth κ₀ Q₁ = (klDiv Q₁ P).toReal :=
    oracleBestGrowth_singleton_fin3 hw1 hwP h1s hPs
  have hkl0 : (klDiv Q₀ P).toReal = (1 / 4 : ℝ) * Real.log 2 := by
    rw [toReal_klDiv_fin3Measure hw0 hwP h0s hPs]
    have h : w0 0 / wP 0 = 2 ∧ w0 1 / wP 1 = 1 ∧ w0 2 / wP 2 = 2⁻¹ := by norm_num [w0, wP]
    rw [h.1, h.2.1, h.2.2, Real.log_one, Real.log_inv]; norm_num [w0]; ring
  have hkl1 : (klDiv Q₁ P).toReal = (3 / 4 : ℝ) * Real.log 3 - (3 / 8 : ℝ) * Real.log 2 := by
    rw [toReal_klDiv_fin3Measure hw1 hwP h1s hPs]
    have h : w1 0 / wP 0 = 3 ∧ w1 1 / wP 1 = 2⁻¹ ∧ w1 2 / wP 2 = (2 ^ 2)⁻¹ := by norm_num [w1, wP]
    rw [h.1, h.2.1, h.2.2, Real.log_inv, Real.log_inv, Real.log_pow]; norm_num [w1]; ring
  refine ⟨κ₀, inferInstance, κ₁, hκ₁_mk, κ₀_M, inferInstance, κ₁_M, hκ₁M_mk,
    Measure.dirac (), inferInstance, Measure.dirac 0, inferInstance,
    hm₀, hm₁, by simpa [κ₀_M, κ₁_M] using hfin0, hac₀, hfin₁, hmin, hmain, hgrow, ?_, ?_⟩
  · change oracleBestGrowth κ₀ Q₀ ≠ oracleBestGrowth κ₀ Q₁; rw [hor0, hor1, hkl0, hkl1]
    have h : Real.log ((2 : ℝ) ^ 5) < Real.log ((3 : ℝ) ^ 6) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  · intro hrel
    let T' : Fin 3 → ℝ := ![8 / 3, 2 / 3, 1 / 3]
    have hT'v : T' 0 = 8 / 3 ∧ T' 1 = 2 / 3 ∧ T' 2 = 1 / 3 := by norm_num [T']
    have hw0v : w0 0 = 1 / 2 ∧ w0 1 = 1 / 4 ∧ w0 2 = 1 / 4 := by norm_num [w0]
    have hw1v : w1 0 = 3 / 4 ∧ w1 1 = 1 / 8 ∧ w1 2 = 1 / 8 := by norm_num [w1]
    have hT'_e : IsCompositeEStatistic κ₀ T' := fun _ ↦
      ⟨Integrable.of_finite, ae_of_all _ fun x ↦ by fin_cases x <;> norm_num [T'], by
        change ∫ x, T' x ∂P ≤ 1; rw [integral_fin3Measure (fun x ↦ (hwP x).le)]; norm_num [wP, T']⟩
    have hT'_log : ∀ p, HasLogGrowth (κ₁ p) T' := fun _ ↦
      ⟨ae_of_all _ fun x ↦ by fin_cases x <;> norm_num [T'], Integrable.of_finite⟩
    have hle1 := (hrel.2.2.2 T' (measurable_of_countable T') hT'_e hT'_log).trans
      (iInf_le _ ((), 1))
    have hTstar : ∀ x, ((mixtureMeasure κ₁_M (Measure.dirac 0)).rnDeriv
        (mixtureMeasure κ₀_M (Measure.dirac ())) x).toReal = w0 x / wP x := fun x ↦ by
      rw [mixtureMeasure_dirac, mixtureMeasure_dirac]
      exact rnDeriv_fin3Measure (fun y ↦ (hw0 y).le) hwP x
    have hstar1 : ∫ x, Real.log (w0 x / wP x) ∂Q₁ - (klDiv Q₁ P).toReal =
        Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
      rw [integral_fin3Measure (fun x ↦ (hw1 x).le), hkl1]
      have hA : w0 0 / wP 0 = 2 ∧ w0 1 / wP 1 = 1 ∧ w0 2 / wP 2 = 2⁻¹ := by norm_num [w0, wP]
      rw [hA.1, hA.2.1, hA.2.2, Real.log_one, Real.log_inv, hw1v.1, hw1v.2.1, hw1v.2.2]; ring
    have hlogT' : Real.log (8 / 3 : ℝ) = 3 * Real.log 2 - Real.log 3 ∧
        Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 ∧ Real.log (1 / 3 : ℝ) = -Real.log 3 := by
      refine ⟨?_, Real.log_div (by norm_num) (by norm_num), by simp⟩
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have hT'0 : ∫ x, Real.log (T' x) ∂Q₀ - (klDiv Q₀ P).toReal =
        (3 / 2 : ℝ) * Real.log 2 - Real.log 3 := by
      rw [integral_fin3Measure (fun x ↦ (hw0 x).le), hkl0, hT'v.1, hT'v.2.1, hT'v.2.2, hw0v.1,
        hw0v.2.1, hw0v.2.2, hlogT'.1, hlogT'.2.1, hlogT'.2.2]; ring
    have hT'1 : ∫ x, Real.log (T' x) ∂Q₁ - (klDiv Q₁ P).toReal =
        (11 / 4 : ℝ) * Real.log 2 - (7 / 4 : ℝ) * Real.log 3 := by
      rw [integral_fin3Measure (fun x ↦ (hw1 x).le), hkl1, hT'v.1, hT'v.2.1, hT'v.2.2, hw1v.1,
        hw1v.2.1, hw1v.2.2, hlogT'.1, hlogT'.2.1, hlogT'.2.2]; ring
    have h34 : Real.log 3 < 2 * Real.log 2 := by
      have h : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h; push_cast at h; exact h
    have h81 : 4 * Real.log 3 < 7 * Real.log 2 := by
      have h : Real.log ((3 : ℝ) ^ 4) < Real.log ((2 : ℝ) ^ 7) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; exact h
    have hlt_lb : ((Real.log 2 - (3 / 4 : ℝ) * Real.log 3 : ℝ) : EReal) <
        ⨅ p : Unit × Fin 2,
          ((∫ x, Real.log (T' x) ∂(κ₁ p) - oracleBestGrowth κ₀ (κ₁ p) : ℝ) : EReal) := by
      have h1 : Real.log 2 - (3 / 4 : ℝ) * Real.log 3 < (3 / 2 : ℝ) * Real.log 2 - Real.log 3 := by
        linarith
      have h2 : Real.log 2 - (3 / 4 : ℝ) * Real.log 3 <
          (11 / 4 : ℝ) * Real.log 2 - (7 / 4 : ℝ) * Real.log 3 := by linarith
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_min h1 h2)) (le_iInf fun ⟨u, i⟩ ↦ ?_)
      obtain rfl : u = () := Subsingleton.elim u ()
      match i with
      | ⟨0, _⟩ =>
        change _ ≤ ((∫ x, Real.log (T' x) ∂Q₀ - oracleBestGrowth κ₀ Q₀ : ℝ) : EReal)
        rw [hor0, hT'0]; exact EReal.coe_le_coe_iff.2 (min_le_left _ _)
      | ⟨1, _⟩ =>
        change _ ≤ ((∫ x, Real.log (T' x) ∂Q₁ - oracleBestGrowth κ₀ Q₁ : ℝ) : EReal)
        rw [hor1, hT'1]; exact EReal.coe_le_coe_iff.2 (min_le_right _ _)
    simp_rw [hTstar] at hle1
    change _ ≤ ((∫ x, Real.log (w0 x / wP x) ∂Q₁ - oracleBestGrowth κ₀ Q₁ : ℝ) : EReal) at hle1
    rw [hor1, hstar1] at hle1; exact not_lt_of_ge hle1 hlt_lb

end CounterexampleRelGrow

/-! ### Part 5: Direct Wiring to Theorem 2 (`MainTheorem`) -/

section CompositeInvariantMainTheorem

open TauCeti

variable {G Δ₀ Δ₁ Ω ℳ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [LocallyCompactSpace G] [PolishSpace G] [BorelSpace G]
  [MeasurableSpace Δ₀] [MeasurableSpace Δ₁]
  [TopologicalSpace Ω] [LocallyCompactSpace Ω] [PolishSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [MulAction G Ω] [ProperSMul G Ω]
  [MeasurableSpace ℳ] [StandardBorelSpace ℳ]

private lemma priorMixedKernel_kl_inf_and_ne_top_of_amenable [Amenable G]
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀ : Measure Δ₀) [IsProbabilityMeasure π₀] (π₁ : Measure Δ₁) [IsProbabilityMeasure π₁]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀ 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁ 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁ 1 ≪ priorMixedKernel κ₀ π₀ 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁ 1) (priorMixedKernel κ₀ π₀ 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁ 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁)) :
    (⨅ (ρ₀ : Measure G) (_ : IsProbabilityMeasure ρ₀) (ρ₁ : Measure G)
        (_ : IsProbabilityMeasure ρ₁),
      klDiv (mixtureMeasure (priorMixedKernel κ₁ π₁) ρ₁)
        (mixtureMeasure (priorMixedKernel κ₀ π₀) ρ₀)) =
      klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀) ∧
    klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀) ≠ ⊤ := by
  have _ : MeasurableConstSMul G Ω := ⟨fun g ↦ (continuous_const_smul g).measurable⟩
  have hmap₀ : (priorMixedKernel κ₀ π₀ 1).map m = mixtureMeasure κ₀_M π₀ :=
    map_priorMixedKernel_eq hm hm₀ π₀ 1
  have hmap₁ : (priorMixedKernel κ₁ π₁ 1).map m = mixtureMeasure κ₁_M π₁ :=
    map_priorMixedKernel_eq hm hm₁ π₁ 1
  have hfin : klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀) ≠ ⊤ := by
    rw [← hmap₀, ← hmap₁]
    exact (klDiv_ne_top_of_integrable_abs_llr_rpow (hQP.map hm) hε (by rwa [hmap₀, hmap₁])).2.1
  have hmain := (main_theorem_kl_inf_eq hfree hm hm_max
    (isGroupInvariantKernel_priorMixedKernel hinv₀ π₀)
    (isGroupInvariantKernel_priorMixedKernel hinv₁ π₁) hχ hμ hdom₀ hdom₁ hQP hε hmomΩ
    (by rwa [hmap₀, hmap₁])).1
  rw [hmap₀, hmap₁] at hmain
  exact ⟨hmain, hfin⟩

/-- **Proposition `prop:composite_invariant_grow` (Bondar Condition $A_1$ form)**: discharges the
`G`-indexed mixture-KL identity directly from `main_theorem_kl_inf_eq_of_bondarAmenable`. -/
theorem composite_invariant_kl_inf_eq_of_bondarAmenable
    (lam : Measure G) [lam.IsHaarMeasure] (hB : HasBondarAmenabilitySeq G lam.inv)
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀s 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁s 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁s 1 ≪ priorMixedKernel κ₀ π₀s 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁s 1) (priorMixedKernel κ₀ π₀s 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁s 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁s))
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀)) :
    (⨅ (ν₀ : Measure (G × Δ₀)) (_ : IsProbabilityMeasure ν₀) (ν₁ : Measure (G × Δ₁))
        (_ : IsProbabilityMeasure ν₁), klDiv (mixtureMeasure κ₁ ν₁) (mixtureMeasure κ₀ ν₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) := by
  have _ : MeasurableConstSMul G Ω := ⟨fun g ↦ (continuous_const_smul g).measurable⟩
  have hmap₀ := map_priorMixedKernel_eq hm hm₀ π₀s 1
  have hmap₁ := map_priorMixedKernel_eq hm hm₁ π₁s 1
  have hmain := (main_theorem_kl_inf_eq_of_bondarAmenable hfree hm hm_max
    (isGroupInvariantKernel_priorMixedKernel hinv₀ π₀s)
    (isGroupInvariantKernel_priorMixedKernel hinv₁ π₁s) hχ hμ hdom₀ hdom₁ hQP hε hmomΩ
    (by rwa [hmap₀, hmap₁]) lam hB).1
  rw [hmap₀, hmap₁] at hmain
  exact composite_invariant_kl_inf_eq κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hmin hmain

/-- **Proposition `prop:composite_invariant_grow` (wired to Theorem 2)**: for locally compact
Polish `Amenable G` under Assumption 1 and the `(1 + ε)` log-likelihood-ratio moment conditions
on `priorMixedKernel κ₁ π₁s 1` and `priorMixedKernel κ₀ π₀s 1`, minimizing KL over joint
probability priors on `(G × Δ₀, G × Δ₁)` equals the reduced minimum
`klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s)`. -/
theorem composite_invariant_kl_inf_eq_of_main_theorem [Amenable G]
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀s 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁s 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁s 1 ≪ priorMixedKernel κ₀ π₀s 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁s 1) (priorMixedKernel κ₀ π₀s 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁s 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁s))
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀)) :
    (⨅ (ν₀ : Measure (G × Δ₀)) (_ : IsProbabilityMeasure ν₀) (ν₁ : Measure (G × Δ₁))
        (_ : IsProbabilityMeasure ν₁), klDiv (mixtureMeasure κ₁ ν₁) (mixtureMeasure κ₀ ν₀)) =
      klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) :=
  composite_invariant_kl_inf_eq κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hmin
    (priorMixedKernel_kl_inf_and_ne_top_of_amenable hfree κ₀ κ₁ hinv₀ hinv₁ m hm hm_max κ₀_M κ₁_M
      hm₀ hm₁ π₀s π₁s hχ hμ hdom₀ hdom₁ hQP hε hmomΩ hmomM).1

/-- **Corollary `cor:composite` (wired to Theorem 2, Radon–Nikodym form)**: discharges both
finiteness of the reduced mixture KL and the `G`-indexed Theorem 2 KL equality directly from
`main_theorem_kl_inf_eq` and `klDiv_ne_top_of_integrable_abs_llr_rpow`. -/
theorem composite_invariant_grow_of_main_theorem [Amenable G]
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀s 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁s 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁s 1 ≪ priorMixedKernel κ₀ π₀s 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁s 1) (priorMixedKernel κ₀ π₀s 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁s 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁s))
    (hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    let Tstar : Ω → ℝ := fun x ↦ (QsM.rnDeriv PsM (m x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv QsM PsM).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ p, HasLogGrowth (κ₁ p) T),
        ⨅ p, ((∫ x, Real.log (T x) ∂(κ₁ p) : ℝ) : EReal)) = ((klDiv QsM PsM).toReal : EReal) :=
  let ⟨hmain, hfin⟩ := priorMixedKernel_kl_inf_and_ne_top_of_amenable hfree κ₀ κ₁ hinv₀ hinv₁ m hm
    hm_max κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hχ hμ hdom₀ hdom₁ hQP hε hmomΩ hmomM
  composite_invariant_grow κ₀ κ₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hfin hac₀ hfin₁ hmin hmain

/-- **Corollary `cor:composite` (wired to Theorem 2, dominated density-ratio form)**. -/
theorem composite_invariant_grow_of_dom_of_main_theorem [Amenable G]
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (μ_M : Measure ℳ) [SigmaFinite μ_M]
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (hdom₀M : ∀ δ₀, κ₀_M δ₀ ≪ μ_M)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀s 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁s 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁s 1 ≪ priorMixedKernel κ₀ π₀s 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁s 1) (priorMixedKernel κ₀ π₀s 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁s 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁s))
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    let Tstar : Ω → ℝ := fun x ↦ (QsM.rnDeriv μ_M (m x)).toReal / (PsM.rnDeriv μ_M (m x)).toReal
    IsGrowEStatistic κ₀ κ₁ Tstar ∧ growObjective κ₁ Tstar = (klDiv QsM PsM).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ p, HasLogGrowth (κ₁ p) T),
        ⨅ p, ((∫ x, Real.log (T x) ∂(κ₁ p) : ℝ) : EReal)) = ((klDiv QsM PsM).toReal : EReal) :=
  let ⟨hmain, hfin⟩ := priorMixedKernel_kl_inf_and_ne_top_of_amenable hfree κ₀ κ₁ hinv₀ hinv₁ m hm
    hm_max κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hχ hμ hdom₀ hdom₁ hQP hε hmomΩ hmomM
  composite_invariant_grow_of_dom κ₀ κ₁ m hm μ_M κ₀_M κ₁_M hm₀ hm₁ hdom₀M π₀s π₁s hfin hfin₁ hmin
    hmain

/-- **Corollary `cor:composite` (wired to Theorem 2, REGROW under constant oracle growth)**. -/
theorem composite_invariant_relGrow_of_main_theorem_of_const_oracle [Amenable G]
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀s 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁s 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁s 1 ≪ priorMixedKernel κ₀ π₀s 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁s 1) (priorMixedKernel κ₀ π₀s 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁s 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁s))
    (hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀))
    (hconst : ∀ p q : G × Δ₁, oracleBestGrowth κ₀ (κ₁ p) = oracleBestGrowth κ₀ (κ₁ q)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    IsRelGrowEStatistic κ₀ κ₁ (fun x ↦ (QsM.rnDeriv PsM (m x)).toReal) :=
  (isRelGrowEStatistic_iff_isGrowEStatistic_of_const_oracle hconst _).2
    (composite_invariant_grow_of_main_theorem hfree κ₀ κ₁ hinv₀ hinv₁ m hm hm_max κ₀_M κ₁_M hm₀ hm₁
      π₀s π₁s hχ hμ hdom₀ hdom₁ hQP hε hmomΩ hmomM hac₀ hfin₁ hmin).1

/-- **Corollary `cor:composite` (wired to Theorem 2, REGROW for `[Subsingleton Δ₁]`)**. -/
theorem composite_invariant_relGrow_of_main_theorem_of_subsingleton [Amenable G] [Subsingleton Δ₁]
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀s : Measure Δ₀) [IsProbabilityMeasure π₀s] (π₁s : Measure Δ₁) [IsProbabilityMeasure π₁s]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀s 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁s 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁s 1 ≪ priorMixedKernel κ₀ π₀s 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁s 1) (priorMixedKernel κ₀ π₀s 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁s 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁s))
    (hac₀ : ∀ δ₀, κ₀_M δ₀ ≪ mixtureMeasure κ₀_M π₀s)
    (hfin₁ : ∀ δ₁, klDiv (κ₁_M δ₁) (mixtureMeasure κ₀_M π₀s) ≠ ⊤)
    (hmin : ∀ (π₀ : Measure Δ₀) (π₁ : Measure Δ₁), IsProbabilityMeasure π₀ →
      IsProbabilityMeasure π₁ → klDiv (mixtureMeasure κ₁_M π₁s) (mixtureMeasure κ₀_M π₀s) ≤
        klDiv (mixtureMeasure κ₁_M π₁) (mixtureMeasure κ₀_M π₀)) :
    let PsM := mixtureMeasure κ₀_M π₀s; let QsM := mixtureMeasure κ₁_M π₁s
    IsRelGrowEStatistic κ₀ κ₁ (fun x ↦ (QsM.rnDeriv PsM (m x)).toReal) := by
  have _ : MeasurableConstSMul G Ω := ⟨fun g ↦ (continuous_const_smul g).measurable⟩
  refine composite_invariant_relGrow_of_main_theorem_of_const_oracle hfree κ₀ κ₁ hinv₀ hinv₁ m hm
    hm_max κ₀_M κ₁_M hm₀ hm₁ π₀s π₁s hχ hμ hdom₀ hdom₁ hQP hε hmomΩ hmomM hac₀ hfin₁ hmin
    fun ⟨g, δ⟩ ⟨h, δ'⟩ ↦ ?_
  rw [Subsingleton.elim δ δ']
  exact oracleBestGrowth_eq_first_of_isGroupInvariantProd hinv₀ hinv₁ g h δ'

/-- **Corollary `cor:delta_fixed_prior` (wired to Theorem 2)**: for any fixed probability priors
`π₀t` on `Δ₀` and `π₁t` on `Δ₁`, under `[Amenable G]`, Assumption 1, and the `(1 + ε)` LLR moment
conditions on `priorMixedKernel κ₁ π₁t 1` and `priorMixedKernel κ₀ π₀t 1`, the Bayes-marginal
likelihood ratio `Tstar(x) = ((mixtureMeasure κ₁_M π₁t).rnDeriv (mixtureMeasure κ₀_M π₀t)
(m x)).toReal` is both GROW and relatively GROW for testing `κ₀t = priorMixedKernel κ₀ π₀t` against
`κ₁t = priorMixedKernel κ₁ π₁t`, achieving `growObjective κ₁t Tstar = (klDiv QtM PtM).toReal` and
KL–GROW minimax duality. -/
theorem delta_fixed_prior_grow_and_relGrow_of_main_theorem [Amenable G]
    (hfree : IsFreeAction G Ω)
    (κ₀ : Kernel (G × Δ₀) Ω) [IsMarkovKernel κ₀] (κ₁ : Kernel (G × Δ₁) Ω) [IsMarkovKernel κ₁]
    (hinv₀ : ∀ g h δ₀, (κ₀ (h, δ₀)).map (g • ·) = κ₀ (g * h, δ₀))
    (hinv₁ : ∀ g h δ₁, (κ₁ (h, δ₁)).map (g • ·) = κ₁ (g * h, δ₁))
    (m : Ω → ℳ) (hm : Measurable m) (hm_max : IsMaximalInvariant G m)
    (κ₀_M : Kernel Δ₀ ℳ) (κ₁_M : Kernel Δ₁ ℳ)
    (hm₀ : ∀ g δ₀, (κ₀ (g, δ₀)).map m = κ₀_M δ₀) (hm₁ : ∀ g δ₁, (κ₁ (g, δ₁)).map m = κ₁_M δ₁)
    (π₀t : Measure Δ₀) [IsProbabilityMeasure π₀t] (π₁t : Measure Δ₁) [IsProbabilityMeasure π₁t]
    {μ : Measure Ω} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    (hdom₀ : priorMixedKernel κ₀ π₀t 1 ≪ μ) (hdom₁ : priorMixedKernel κ₁ π₁t 1 ≪ μ)
    (hQP : priorMixedKernel κ₁ π₁t 1 ≪ priorMixedKernel κ₀ π₀t 1) {ε : ℝ} (hε : 0 < ε)
    (hmomΩ : Integrable (fun x ↦
      |llr (priorMixedKernel κ₁ π₁t 1) (priorMixedKernel κ₀ π₀t 1) x| ^ (1 + ε))
      (priorMixedKernel κ₁ π₁t 1))
    (hmomM : Integrable (fun y ↦
      |llr (mixtureMeasure κ₁_M π₁t) (mixtureMeasure κ₀_M π₀t) y| ^ (1 + ε))
      (mixtureMeasure κ₁_M π₁t)) :
    let κ₀t := priorMixedKernel κ₀ π₀t; let κ₁t := priorMixedKernel κ₁ π₁t
    let PtM := mixtureMeasure κ₀_M π₀t; let QtM := mixtureMeasure κ₁_M π₁t
    let Tstar : Ω → ℝ := fun x ↦ (QtM.rnDeriv PtM (m x)).toReal
    IsGrowEStatistic κ₀t κ₁t Tstar ∧ IsRelGrowEStatistic κ₀t κ₁t Tstar ∧
      growObjective κ₁t Tstar = (klDiv QtM PtM).toReal ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀t T)
          (_ : ∀ g, HasLogGrowth (κ₁t g) T),
        ⨅ g, ((∫ x, Real.log (T x) ∂(κ₁t g) : ℝ) : EReal)) = ((klDiv QtM PtM).toReal : EReal) :=
  let ⟨hmain, hfin⟩ := priorMixedKernel_kl_inf_and_ne_top_of_amenable hfree κ₀ κ₁ hinv₀ hinv₁ m hm
    hm_max κ₀_M κ₁_M hm₀ hm₁ π₀t π₁t hχ hμ hdom₀ hdom₁ hQP hε hmomΩ hmomM
  delta_fixed_prior_grow_and_relGrow κ₀ κ₁ hinv₀ hinv₁ m hm κ₀_M κ₁_M hm₀ hm₁ π₀t π₁t hfin hmain

end CompositeInvariantMainTheorem

end Papers.arxiv_2208_07610
