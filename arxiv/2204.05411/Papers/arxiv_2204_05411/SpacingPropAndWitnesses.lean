module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Qing, Henry B. Moss, Tom Dhaene,
   Ivo Couckuyt, "$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for
   Multi-Objective Bayesian Optimization", arXiv:2204.05411 (v1),
   https://arxiv.org/abs/2204.05411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05411.SpacingLowerBound
public import Papers.arxiv_2204_05411.MopiConnection
public import Mathlib.Probability.StrongLaw

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Proposition 1, SLLN Limit, Algorithms 1–2 & Witnesses for `arxiv-2204.05411`

Formalizes Appendix D Proposition 1 (pointwise, expectation, constrained MOO, and strong-law
Monte Carlo limit as `|F̃| → ∞`), Algorithms 1–2 (`{PF}²ES-c` and `{PF}²ES-lb`), the `M = 3`
counterexample showing that `maxSpacingShift` fails to preserve the lower-bound inclusion for
`M > 2` (L955), and a continuous 2D Gaussian non-vacuity witness for `arXiv:2204.05411v1`, under
standard Lean axioms.

## Main declarations

- Appendix D Proposition 1 (L913–916, L953–955):
  `pf2esIntegrand_shifted_le_exact`, `pf2esExactENNReal_shifted_le_mutualInfo`,
  `pf2esExact_shifted_le_toReal_mutualInfo`, `cmoo_pf2esExact_shifted_le_toReal_mutualInfo`,
  `pf2esEmpirical_shifted_tendsto_ae`, `prop1_shifted_pf2esEmpirical_tendsto_le_mutualInfo`,
  `cmoo_prop1_shifted_pf2esEmpirical_tendsto_le_mutualInfo`.
- Appendix D Algorithms 1–2 (L976–1017):
  `pf2esC`, `pf2esLB`, `pf2esLB_le_pf2esEmpirical_exact`, `pf2esLB_tendsto_le_mutualInfo`.
- 3D Counterexample & 2D Non-Vacuity (L955):
  `counterexample_M3_maxSpacingShift_fails_inclusion`, `nonvacuity_prop1_intendedDomain`.

## Source correspondence

Formalized from `sample_paper.tex` (`arXiv:2204.05411v1`):
- Appendix D Proposition 1 (, L913–916, L953–955),
  Algorithms 1–2 (, , L976–1017), and the `M > 2`
  remark (L955).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05411

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-! ### Appendix D Proposition 1: Pointwise, Expectation & Constrained Lower Bounds -/

section Proposition1Bounds

/-- Pointwise shifted $\{\text{PF}\}^2$ES integrand bound (Appendix D, L953): for a 2D Pareto
frontier `F`, finite extrema-preserving `Ftilde ⊆ F` with `2 ≤ Ftilde.card`, and shift
`ε ≥ maxSpacingShift Ftilde`, the shifted integrand is bounded above by the exact integrand. -/
theorem pf2esIntegrand_shifted_le_exact {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν]
    (F : Set (Fin 2 → ℝ)) (hF : IsParetoFront F)
    (Ftilde : Finset (Fin 2 → ℝ)) (hsub : (Ftilde : Set (Fin 2 → ℝ)) ⊆ F)
    (hcard : 2 ≤ Ftilde.card)
    (hextrema : ∀ f ∈ F, ∀ k : Fin 2,
      f k ≤ Ftilde.sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    {ε : Fin 2 → ℝ} (hε : maxSpacingShift Ftilde ≤ ε)
    (hlt : ν.real (unconstrainedNonDomRegion F) < 1) :
    pf2esIntegrand (ν.real (unconstrainedNonDomRegion (shiftFront Ftilde ε : Set (Fin 2 → ℝ)))) ≤
      pf2esIntegrand (ν.real (unconstrainedNonDomRegion F)) :=
  pf2esIntegrand_mono measureReal_nonneg hlt
    (measureReal_mono (lemma2_shifted_nonDom_subset_exact F hF Ftilde hsub hcard hextrema hε))

/-- Extended-real expectation lower bound for shifted 2D finite frontiers (Appendix D,
Proposition 1). -/
theorem pf2esExactENNReal_shifted_le_mutualInfo {ΩF : Type*} [MeasurableSpace ΩF]
    (ρ : Measure (ΩF × (Fin 2 → ℝ))) [IsProbabilityMeasure ρ]
    (F : ΩF → Set (Fin 2 → ℝ)) (Ftilde : ΩF → Finset (Fin 2 → ℝ)) (ε : ΩF → Fin 2 → ℝ)
    (hF : ∀ᵐ ω ∂ρ.fst, IsParetoFront (F ω))
    (hsub : ∀ᵐ ω ∂ρ.fst, (Ftilde ω : Set (Fin 2 → ℝ)) ⊆ F ω)
    (hcard : ∀ᵐ ω ∂ρ.fst, 2 ≤ (Ftilde ω).card)
    (hextrema : ∀ᵐ ω ∂ρ.fst, ∀ h : 2 ≤ (Ftilde ω).card, ∀ f ∈ F ω, ∀ k : Fin 2,
      f k ≤ (Ftilde ω).sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    (hε : ∀ᵐ ω ∂ρ.fst, maxSpacingShift (Ftilde ω) ≤ ε ω)
    (hpA : ∀ᵐ ω ∂ρ.fst, ρ.condKernel ω (unconstrainedNonDomRegion (F ω)) = 0) :
    pf2esExactENNReal ρ.fst ρ.snd
        (fun ω ↦ unconstrainedNonDomRegion (shiftFront (Ftilde ω) (ε ω) : Set (Fin 2 → ℝ))) ≤
      mutualInfo ρ := by
  refine moo_pf2esExactENNReal_le_mutualInfo ρ (fun ω ↦ shiftFront (Ftilde ω) (ε ω)) ?_
  filter_upwards [hF, hsub, hcard, hextrema, hε, hpA] with ω hFω hsubω hcardω hextω hεω hpAω
  exact measure_mono_null
    (lemma2_shifted_nonDom_subset_exact (F ω) hFω (Ftilde ω) hsubω hcardω (hextω hcardω) hεω) hpAω

/-- Real-valued expectation lower bound for shifted 2D finite frontiers (Appendix D,
Proposition 1, L913–916 & L953): the expected shifted $\{\text{PF}\}^2$ES integrand is bounded
above by `(mutualInfo ρ).toReal`. -/
theorem pf2esExact_shifted_le_toReal_mutualInfo {ΩF : Type*} [MeasurableSpace ΩF]
    (ρ : Measure (ΩF × (Fin 2 → ℝ))) [IsProbabilityMeasure ρ]
    (F : ΩF → Set (Fin 2 → ℝ)) (Ftilde : ΩF → Finset (Fin 2 → ℝ)) (ε : ΩF → Fin 2 → ℝ)
    (hF : ∀ᵐ ω ∂ρ.fst, IsParetoFront (F ω))
    (hsub : ∀ᵐ ω ∂ρ.fst, (Ftilde ω : Set (Fin 2 → ℝ)) ⊆ F ω)
    (hcard : ∀ᵐ ω ∂ρ.fst, 2 ≤ (Ftilde ω).card)
    (hextrema : ∀ᵐ ω ∂ρ.fst, ∀ h : 2 ≤ (Ftilde ω).card, ∀ f ∈ F ω, ∀ k : Fin 2,
      f k ≤ (Ftilde ω).sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    (hε : ∀ᵐ ω ∂ρ.fst, maxSpacingShift (Ftilde ω) ≤ ε ω)
    (hpA : ∀ᵐ ω ∂ρ.fst, ρ.condKernel ω (unconstrainedNonDomRegion (F ω)) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun ω ↦ pf2esIntegrand
      (ρ.snd.real (unconstrainedNonDomRegion
        (shiftFront (Ftilde ω) (ε ω) : Set (Fin 2 → ℝ))))) ρ.fst) :
    pf2esExact ρ.fst ρ.snd
        (fun ω ↦ unconstrainedNonDomRegion (shiftFront (Ftilde ω) (ε ω) : Set (Fin 2 → ℝ))) ≤
      (mutualInfo ρ).toReal := by
  refine moo_pf2esExact_le_toReal_mutualInfo ρ (fun ω ↦ shiftFront (Ftilde ω) (ε ω)) ?_ hmi hmeas
  filter_upwards [hF, hsub, hcard, hextrema, hε, hpA] with ω hFω hsubω hcardω hextω hεω hpAω
  exact measure_mono_null
    (lemma2_shifted_nonDom_subset_exact (F ω) hFω (Ftilde ω) hsubω hcardω (hextω hcardω) hεω) hpAω

/-- Constrained MOO expectation lower bound for shifted 2D finite frontiers (Appendix D, L955). -/
theorem cmoo_pf2esExact_shifted_le_toReal_mutualInfo {ΩF : Type*} [MeasurableSpace ΩF] {C : ℕ}
    (ρ : Measure (ΩF × ((Fin 2 → ℝ) × (Fin C → ℝ)))) [IsProbabilityMeasure ρ]
    (F : ΩF → Set (Fin 2 → ℝ)) (Ftilde : ΩF → Finset (Fin 2 → ℝ)) (ε : ΩF → Fin 2 → ℝ)
    (hF : ∀ᵐ ω ∂ρ.fst, IsParetoFront (F ω))
    (hsub : ∀ᵐ ω ∂ρ.fst, (Ftilde ω : Set (Fin 2 → ℝ)) ⊆ F ω)
    (hcard : ∀ᵐ ω ∂ρ.fst, 2 ≤ (Ftilde ω).card)
    (hextrema : ∀ᵐ ω ∂ρ.fst, ∀ h : 2 ≤ (Ftilde ω).card, ∀ f ∈ F ω, ∀ k : Fin 2,
      f k ≤ (Ftilde ω).sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    (hε : ∀ᵐ ω ∂ρ.fst, maxSpacingShift (Ftilde ω) ≤ ε ω)
    (hpA : ∀ᵐ ω ∂ρ.fst, ρ.condKernel ω (feasibleNonDomRegion (C := C) (F ω)) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (hmeas : AEStronglyMeasurable (fun ω ↦ pf2esIntegrand
      (ρ.snd.real (feasibleNonDomRegion (C := C)
        (shiftFront (Ftilde ω) (ε ω) : Set (Fin 2 → ℝ))))) ρ.fst) :
    pf2esExact ρ.fst ρ.snd
        (fun ω ↦ feasibleNonDomRegion (C := C)
          (shiftFront (Ftilde ω) (ε ω) : Set (Fin 2 → ℝ))) ≤
      (mutualInfo ρ).toReal := by
  refine cmoo_pf2esExact_le_toReal_mutualInfo ρ (fun ω ↦ shiftFront (Ftilde ω) (ε ω)) ?_ hmi hmeas
  filter_upwards [hF, hsub, hcard, hextrema, hε, hpA] with ω hFω hsubω hcardω hextω hεω hpAω
  exact measure_mono_null
    (lemma2_feasibleNonDom_subset_exact (C := C) (F ω) hFω (Ftilde ω) hsubω hcardω
      (hextω hcardω) hεω) hpAω

end Proposition1Bounds

/-! ### Appendix D Proposition 1: Strong Law of Large Numbers Limit & Algorithms 1–2 -/

section SLLNAndAlgorithms

/-- Strong Law of Large Numbers convergence for the Monte Carlo empirical $\{\text{PF}\}^2$ES
estimator (Appendix D, Proposition 1, L914 & L953): for i.i.d. frontier samples `X : ℕ → Ω → ΩF`
with law `μF`, `pf2esEmpirical` converges almost surely as `N → ∞` to `pf2esExact`. -/
theorem pf2esEmpirical_shifted_tendsto_ae {Ω ΩF H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩF] [MeasurableSpace H]
    (P : Measure Ω) (μF : Measure ΩF) (ν : Measure H)
    (A : ΩF → Set H) (X : ℕ → Ω → ΩF)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : P.map (X 0) = μF)
    (hX_indep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hA_meas : Measurable (fun f : ΩF ↦ pf2esIntegrand (ν.real (A f))))
    (hint : Integrable (fun f : ΩF ↦ pf2esIntegrand (ν.real (A f))) μF) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
        pf2esEmpirical (fun i : Fin N ↦ ν.real (A (X i ω))))
      atTop (𝓝 (pf2esExact μF ν A)) := by
  let g : ΩF → ℝ := fun f ↦ pf2esIntegrand (ν.real (A f))
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_int : Integrable (Y 0) P := by
    have hcomp : Integrable (g ∘ X 0) P := by
      rw [← integrable_map_measure hA_meas.aestronglyMeasurable (hX_meas 0), hX_law]
      exact hint
    exact hcomp
  have hY_indep : Pairwise fun i j ↦ Y i ⟂ᵢ[P] Y j := fun i j hij ↦
    (hX_indep hij).comp hA_meas hA_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hX_ident i).comp hA_meas
  have hmean : P[Y 0] = pf2esExact μF ν A := by
    rw [pf2esExact_def, ← hX_law, integral_map (hX_meas 0) hA_meas.aestronglyMeasurable]
  have hslln := strong_law_ae_real Y hY_int hY_indep hY_ident
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  refine hω.congr fun N ↦ ?_
  symm
  rw [pf2esEmpirical_def, div_eq_inv_mul, Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω)]

/-- **Appendix D Proposition 1 (, L913–916, L953)**: for a joint
probability distribution `ρ` on `ΩF × ℝ²` with finite mutual information and i.i.d. frontier
samples `X : ℕ → Ω → ΩF` of law `ρ.fst`, the Monte Carlo shifted $\{\text{PF}\}^2$ES estimator
converges `P`-almost surely as `N → ∞` to `pf2esExact`, which is bounded above by
`(mutualInfo ρ).toReal`. -/
theorem prop1_shifted_pf2esEmpirical_tendsto_le_mutualInfo {Ω ΩF : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩF]
    (P : Measure Ω)
    (ρ : Measure (ΩF × (Fin 2 → ℝ))) [IsProbabilityMeasure ρ]
    (F : ΩF → Set (Fin 2 → ℝ)) (Ftilde : ΩF → Finset (Fin 2 → ℝ)) (ε : ΩF → Fin 2 → ℝ)
    (hF : ∀ᵐ ω ∂ρ.fst, IsParetoFront (F ω))
    (hsub : ∀ᵐ ω ∂ρ.fst, (Ftilde ω : Set (Fin 2 → ℝ)) ⊆ F ω)
    (hcard : ∀ᵐ ω ∂ρ.fst, 2 ≤ (Ftilde ω).card)
    (hextrema : ∀ᵐ ω ∂ρ.fst, ∀ h : 2 ≤ (Ftilde ω).card, ∀ f ∈ F ω, ∀ k : Fin 2,
      f k ≤ (Ftilde ω).sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    (hε : ∀ᵐ ω ∂ρ.fst, maxSpacingShift (Ftilde ω) ≤ ε ω)
    (hpA : ∀ᵐ ω ∂ρ.fst, ρ.condKernel ω (unconstrainedNonDomRegion (F ω)) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (X : ℕ → Ω → ΩF) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : P.map (X 0) = ρ.fst)
    (hX_indep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hA_meas : Measurable (fun f : ΩF ↦ pf2esIntegrand
      (ρ.snd.real (unconstrainedNonDomRegion
        (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ)))))) :
    (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
        pf2esEmpirical (fun i : Fin N ↦ ρ.snd.real (unconstrainedNonDomRegion
          (shiftFront (Ftilde (X i ω)) (ε (X i ω)) : Set (Fin 2 → ℝ)))))
      atTop (𝓝 (pf2esExact ρ.fst ρ.snd
        (fun f ↦ unconstrainedNonDomRegion (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ)))))) ∧
    pf2esExact ρ.fst ρ.snd
        (fun f ↦ unconstrainedNonDomRegion (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ))) ≤
      (mutualInfo ρ).toReal := by
  let A : ΩF → Set (Fin 2 → ℝ) := fun f ↦
    unconstrainedNonDomRegion (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ))
  have hpA_shift : ∀ᵐ f ∂ρ.fst, ρ.condKernel f (A f) = 0 := by
    filter_upwards [hF, hsub, hcard, hextrema, hε, hpA] with f hFf hsubf hcardf hextf hεf hpAf
    exact measure_mono_null
      (lemma2_shifted_nonDom_subset_exact (F f) hFf (Ftilde f) hsubf hcardf (hextf hcardf) hεf)
      hpAf
  have hAm_shift : ∀ᵐ f ∂ρ.fst, MeasurableSet (A f) :=
    ae_of_all _ fun f ↦ measurableSet_unconstrainedNonDomRegion_finset (shiftFront (Ftilde f) (ε f))
  have hsnd : (ρ.fst ⊗ₘ ρ.condKernel).snd = ρ.snd :=
    congrArg Measure.snd (ρ.disintegrate ρ.condKernel)
  have hint : Integrable (fun f ↦ pf2esIntegrand (ρ.snd.real (A f))) ρ.fst := by
    have h := integrable_pf2esIntegrand_of_mutualInfo_ne_top_compProd ρ.fst ρ.condKernel A
      hAm_shift hpA_shift (by rwa [ρ.disintegrate ρ.condKernel])
      (by rw [hsnd]; exact hA_meas.aestronglyMeasurable)
    rwa [hsnd] at h
  refine ⟨pf2esEmpirical_shifted_tendsto_ae P ρ.fst ρ.snd A X hX_meas hX_law hX_indep hX_ident
    hA_meas hint, ?_⟩
  exact pf2esExact_shifted_le_toReal_mutualInfo ρ F Ftilde ε hF hsub hcard hextrema hε hpA hmi
    hA_meas.aestronglyMeasurable

/-- **Appendix D Proposition 1 for CMOO (L955)**: constrained multi-objective counterpart of
`prop1_shifted_pf2esEmpirical_tendsto_le_mutualInfo` on `ΩF × (ℝ² × ℝ^C)` using
`feasibleNonDomRegion`. -/
theorem cmoo_prop1_shifted_pf2esEmpirical_tendsto_le_mutualInfo {Ω ΩF : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩF] {C : ℕ}
    (P : Measure Ω)
    (ρ : Measure (ΩF × ((Fin 2 → ℝ) × (Fin C → ℝ)))) [IsProbabilityMeasure ρ]
    (F : ΩF → Set (Fin 2 → ℝ)) (Ftilde : ΩF → Finset (Fin 2 → ℝ)) (ε : ΩF → Fin 2 → ℝ)
    (hF : ∀ᵐ ω ∂ρ.fst, IsParetoFront (F ω))
    (hsub : ∀ᵐ ω ∂ρ.fst, (Ftilde ω : Set (Fin 2 → ℝ)) ⊆ F ω)
    (hcard : ∀ᵐ ω ∂ρ.fst, 2 ≤ (Ftilde ω).card)
    (hextrema : ∀ᵐ ω ∂ρ.fst, ∀ h : 2 ≤ (Ftilde ω).card, ∀ f ∈ F ω, ∀ k : Fin 2,
      f k ≤ (Ftilde ω).sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    (hε : ∀ᵐ ω ∂ρ.fst, maxSpacingShift (Ftilde ω) ≤ ε ω)
    (hpA : ∀ᵐ ω ∂ρ.fst, ρ.condKernel ω (feasibleNonDomRegion (C := C) (F ω)) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (X : ℕ → Ω → ΩF) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : P.map (X 0) = ρ.fst)
    (hX_indep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hA_meas : Measurable (fun f : ΩF ↦ pf2esIntegrand
      (ρ.snd.real (feasibleNonDomRegion (C := C)
        (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ)))))) :
    (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
        pf2esEmpirical (fun i : Fin N ↦ ρ.snd.real (feasibleNonDomRegion (C := C)
          (shiftFront (Ftilde (X i ω)) (ε (X i ω)) : Set (Fin 2 → ℝ)))))
      atTop (𝓝 (pf2esExact ρ.fst ρ.snd
        (fun f ↦ feasibleNonDomRegion (C := C)
          (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ)))))) ∧
    pf2esExact ρ.fst ρ.snd
        (fun f ↦ feasibleNonDomRegion (C := C)
          (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ))) ≤
      (mutualInfo ρ).toReal := by
  let A : ΩF → Set ((Fin 2 → ℝ) × (Fin C → ℝ)) := fun f ↦
    feasibleNonDomRegion (C := C) (shiftFront (Ftilde f) (ε f) : Set (Fin 2 → ℝ))
  have hpA_shift : ∀ᵐ f ∂ρ.fst, ρ.condKernel f (A f) = 0 := by
    filter_upwards [hF, hsub, hcard, hextrema, hε, hpA] with f hFf hsubf hcardf hextf hεf hpAf
    exact measure_mono_null
      (lemma2_feasibleNonDom_subset_exact (C := C) (F f) hFf (Ftilde f) hsubf hcardf
        (hextf hcardf) hεf)
      hpAf
  have hAm_shift : ∀ᵐ f ∂ρ.fst, MeasurableSet (A f) :=
    ae_of_all _ fun f ↦ measurableSet_feasibleNonDomRegion_finset (shiftFront (Ftilde f) (ε f))
  have hsnd : (ρ.fst ⊗ₘ ρ.condKernel).snd = ρ.snd :=
    congrArg Measure.snd (ρ.disintegrate ρ.condKernel)
  have hint : Integrable (fun f ↦ pf2esIntegrand (ρ.snd.real (A f))) ρ.fst := by
    have h := integrable_pf2esIntegrand_of_mutualInfo_ne_top_compProd ρ.fst ρ.condKernel A
      hAm_shift hpA_shift (by rwa [ρ.disintegrate ρ.condKernel])
      (by rw [hsnd]; exact hA_meas.aestronglyMeasurable)
    rwa [hsnd] at h
  refine ⟨pf2esEmpirical_shifted_tendsto_ae P ρ.fst ρ.snd A X hX_meas hX_law hX_indep hX_ident
    hA_meas hint, ?_⟩
  exact cmoo_pf2esExact_shifted_le_toReal_mutualInfo ρ F Ftilde ε hF hsub hcard hextrema hε hpA hmi
    hA_meas.aestronglyMeasurable

/-- **Appendix D Algorithm 1 (, L976–994)**: practical $\{\text{PF}\}^2$ES-c
acquisition function using the heuristic percentage shift `heuristicShift (Ftilde i) _ c`. -/
noncomputable def pf2esC {M N : ℕ} (ν : Measure (Fin M → ℝ))
    (Ftilde : Fin N → Finset (Fin M → ℝ)) (hne : ∀ i, (Ftilde i).Nonempty) (c : ℝ) : ℝ :=
  pf2esEmpirical (fun i : Fin N ↦
    ν.real (unconstrainedNonDomRegion
      (shiftFront (Ftilde i) (heuristicShift (Ftilde i) (hne i) c) : Set (Fin M → ℝ))))

theorem pf2esC_def {M N : ℕ} (ν : Measure (Fin M → ℝ))
    (Ftilde : Fin N → Finset (Fin M → ℝ)) (hne : ∀ i, (Ftilde i).Nonempty) (c : ℝ) :
    pf2esC ν Ftilde hne c =
      pf2esEmpirical (fun i : Fin N ↦
        ν.real (unconstrainedNonDomRegion
          (shiftFront (Ftilde i) (heuristicShift (Ftilde i) (hne i) c) : Set (Fin M → ℝ)))) := by
  rfl

/-- **Appendix D Algorithm 2 (, L999–1017)**: provable lower-bound
$\{\text{PF}\}^2$ES-lb acquisition function using `maxSpacingShift (Ftilde i)`. -/
noncomputable def pf2esLB {M N : ℕ} (ν : Measure (Fin M → ℝ))
    (Ftilde : Fin N → Finset (Fin M → ℝ)) : ℝ :=
  pf2esEmpirical (fun i : Fin N ↦
    ν.real (unconstrainedNonDomRegion
      (shiftFront (Ftilde i) (maxSpacingShift (Ftilde i)) : Set (Fin M → ℝ))))

theorem pf2esLB_def {M N : ℕ} (ν : Measure (Fin M → ℝ))
    (Ftilde : Fin N → Finset (Fin M → ℝ)) :
    pf2esLB ν Ftilde =
      pf2esEmpirical (fun i : Fin N ↦
        ν.real (unconstrainedNonDomRegion
          (shiftFront (Ftilde i) (maxSpacingShift (Ftilde i)) : Set (Fin M → ℝ)))) := by
  rfl

/-- Finite-sample dominance of Algorithm 2 (`pf2esLB`) over the exact-frontier empirical
$\{\text{PF}\}^2$ES average for 2D frontiers satisfying the Proposition 1 assumptions. -/
theorem pf2esLB_le_pf2esEmpirical_exact {N : ℕ} {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν]
    (F : Fin N → Set (Fin 2 → ℝ)) (Ftilde : Fin N → Finset (Fin 2 → ℝ))
    (hF : ∀ i, IsParetoFront (F i))
    (hsub : ∀ i, (Ftilde i : Set (Fin 2 → ℝ)) ⊆ F i)
    (hcard : ∀ i, 2 ≤ (Ftilde i).card)
    (hextrema : ∀ i, ∀ f ∈ F i, ∀ k : Fin 2,
      f k ≤ (Ftilde i).sup' (Finset.card_pos.mp (by have := hcard i; omega)) (fun g ↦ g k))
    (hlt : ∀ i, ν.real (unconstrainedNonDomRegion (F i)) < 1) :
    pf2esLB ν Ftilde ≤
      pf2esEmpirical (fun i : Fin N ↦ ν.real (unconstrainedNonDomRegion (F i))) := by
  rw [pf2esLB_def, pf2esEmpirical_def, pf2esEmpirical_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact pf2esIntegrand_shifted_le_exact (F i) (hF i) (Ftilde i) (hsub i) (hcard i) (hextrema i)
    le_rfl (hlt i)

/-- **Appendix D Algorithm 2 SLLN Guarantee (L999–1017)**: as the number of i.i.d. sampled
frontiers `N → ∞`, `pf2esLB` converges `P`-almost surely to a limit bounded above by
`(mutualInfo ρ).toReal`. -/
theorem pf2esLB_tendsto_le_mutualInfo {Ω ΩF : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩF]
    (P : Measure Ω)
    (ρ : Measure (ΩF × (Fin 2 → ℝ))) [IsProbabilityMeasure ρ]
    (F : ΩF → Set (Fin 2 → ℝ)) (Ftilde : ΩF → Finset (Fin 2 → ℝ))
    (hF : ∀ᵐ ω ∂ρ.fst, IsParetoFront (F ω))
    (hsub : ∀ᵐ ω ∂ρ.fst, (Ftilde ω : Set (Fin 2 → ℝ)) ⊆ F ω)
    (hcard : ∀ᵐ ω ∂ρ.fst, 2 ≤ (Ftilde ω).card)
    (hextrema : ∀ᵐ ω ∂ρ.fst, ∀ h : 2 ≤ (Ftilde ω).card, ∀ f ∈ F ω, ∀ k : Fin 2,
      f k ≤ (Ftilde ω).sup' (Finset.card_pos.mp (by omega)) (fun g ↦ g k))
    (hpA : ∀ᵐ ω ∂ρ.fst, ρ.condKernel ω (unconstrainedNonDomRegion (F ω)) = 0)
    (hmi : mutualInfo ρ ≠ ⊤)
    (X : ℕ → Ω → ΩF) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_law : P.map (X 0) = ρ.fst)
    (hX_indep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hA_meas : Measurable (fun f : ΩF ↦ pf2esIntegrand
      (ρ.snd.real (unconstrainedNonDomRegion
        (shiftFront (Ftilde f) (maxSpacingShift (Ftilde f)) : Set (Fin 2 → ℝ)))))) :
    (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ pf2esLB ρ.snd (fun i : Fin N ↦ Ftilde (X i ω)))
      atTop (𝓝 (pf2esExact ρ.fst ρ.snd
        (fun f ↦ unconstrainedNonDomRegion
          (shiftFront (Ftilde f) (maxSpacingShift (Ftilde f)) : Set (Fin 2 → ℝ)))))) ∧
    pf2esExact ρ.fst ρ.snd
        (fun f ↦ unconstrainedNonDomRegion
          (shiftFront (Ftilde f) (maxSpacingShift (Ftilde f)) : Set (Fin 2 → ℝ))) ≤
      (mutualInfo ρ).toReal :=
  prop1_shifted_pf2esEmpirical_tendsto_le_mutualInfo P ρ F Ftilde
    (fun f ↦ maxSpacingShift (Ftilde f)) hF hsub hcard hextrema (ae_of_all _ fun _ ↦ le_rfl)
    hpA hmi X hX_meas hX_law hX_indep hX_ident hA_meas

end SLLNAndAlgorithms

/-! ### Appendix D (L955): `M = 3` Counterexample & 2D Intended-Domain Non-Vacuity -/

section CounterexampleAndWitness

private lemma maxSpacingShift_le_quarter_of_grid {M : ℕ} (F : Finset (Fin M → ℝ)) (k : Fin M)
    (hmem_grid : ∀ f ∈ F, f k = 0 ∨ f k = 1 / 4 ∨ f k = 1 / 2 ∨ f k = 3 / 4 ∨ f k = 1)
    (hcover : ∀ t : ℝ, (t = 0 ∨ t = 1 / 4 ∨ t = 1 / 2 ∨ t = 3 / 4 ∨ t = 1) →
      ∃ f ∈ F, f k = t) :
    maxSpacingShift F k ≤ 1 / 4 := by
  rw [maxSpacingShift_def]
  dsimp only
  by_cases hpos : 0 < (sortedCoords F k).length - 1
  · rw [dite_eq_left hpos]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hsort : (sortedCoords F k).Pairwise (· ≤ ·) := by
      rw [sortedCoords_def]
      exact Multiset.pairwise_sort _ _
    have hmem_L : ∀ x ∈ sortedCoords F k,
        x = 0 ∨ x = 1 / 4 ∨ x = 1 / 2 ∨ x = 3 / 4 ∨ x = 1 := by
      intro x hx
      rw [sortedCoords_def, Multiset.mem_sort] at hx
      rcases Multiset.mem_map.mp hx with ⟨f, hf, rfl⟩
      exact hmem_grid f (Finset.mem_def.mpr hf)
    have hcov_L : ∀ t : ℝ,
        (t = 0 ∨ t = 1 / 4 ∨ t = 1 / 2 ∨ t = 3 / 4 ∨ t = 1) → t ∈ sortedCoords F k := by
      intro t ht
      rcases hcover t ht with ⟨f, hf, rfl⟩
      rw [sortedCoords_def, Multiset.mem_sort]
      exact Multiset.mem_map.mpr ⟨f, Finset.mem_def.mpr hf, rfl⟩
    have ha : (sortedCoords F k).get ⟨i.1, by omega⟩ = 0 ∨
        (sortedCoords F k).get ⟨i.1, by omega⟩ = 1 / 4 ∨
        (sortedCoords F k).get ⟨i.1, by omega⟩ = 1 / 2 ∨
        (sortedCoords F k).get ⟨i.1, by omega⟩ = 3 / 4 ∨
        (sortedCoords F k).get ⟨i.1, by omega⟩ = 1 :=
      hmem_L _ (List.get_mem (sortedCoords F k) ⟨i.1, by omega⟩)
    have hb : (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ = 0 ∨
        (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ = 1 / 4 ∨
        (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ = 1 / 2 ∨
        (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ = 3 / 4 ∨
        (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ = 1 :=
      hmem_L _ (List.get_mem (sortedCoords F k) ⟨i.1 + 1, by omega⟩)
    have hno_between : ∀ m : ℝ, m ∈ sortedCoords F k →
        ¬ ((sortedCoords F k).get ⟨i.1, by omega⟩ < m ∧
          m < (sortedCoords F k).get ⟨i.1 + 1, by omega⟩) := by
      intro m hm ⟨ham, hmb⟩
      rcases List.mem_iff_get.mp hm with ⟨j, rfl⟩
      rcases le_or_gt j.1 i.1 with hjle | hjgt
      · have hle : (sortedCoords F k).get j ≤ (sortedCoords F k).get ⟨i.1, by omega⟩ := by
          rcases eq_or_lt_of_le hjle with heq | hlt
          · exact le_of_eq (congrArg (sortedCoords F k).get (Fin.ext heq))
          · exact (List.pairwise_iff_get.mp hsort) j ⟨i.1, by omega⟩ hlt
        linarith
      · have hge : (sortedCoords F k).get ⟨i.1 + 1, by omega⟩ ≤ (sortedCoords F k).get j := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjgt) with heq | hlt
          · exact le_of_eq (congrArg (sortedCoords F k).get (Fin.ext heq))
          · exact (List.pairwise_iff_get.mp hsort) ⟨i.1 + 1, by omega⟩ j hlt
        linarith
    have hm14 := hno_between (1 / 4) (hcov_L (1 / 4) (by norm_num))
    have hm12 := hno_between (1 / 2) (hcov_L (1 / 2) (by norm_num))
    have hm34 := hno_between (3 / 4) (hcov_L (3 / 4) (by norm_num))
    rcases ha with ha | ha | ha | ha | ha <;>
      rcases hb with hb | hb | hb | hb | hb <;>
      (try linarith) <;>
      (exfalso; first
        | exact hm14 ⟨by linarith, by linarith⟩
        | exact hm12 ⟨by linarith, by linarith⟩
        | exact hm34 ⟨by linarith, by linarith⟩)
  · rw [dite_eq_right hpos]; norm_num

/-- **Appendix D Remark (`M > 2` failure, L955)**: for `M = 3`, the continuous 2-simplex Pareto
frontier `F = {f ∈ ℝ³≥0 | f₀ + f₁ + f₂ = 1}` admits an 8-point extrema-preserving finite
approximation `Ftilde ⊆ F` such that `unconstrainedNonDomRegion (shiftFront Ftilde
(maxSpacingShift Ftilde))` is NOT contained in `unconstrainedNonDomRegion F` (nor even in
`strictNonDomRegion F`). -/
theorem counterexample_M3_maxSpacingShift_fails_inclusion :
    ∃ (F : Set (Fin 3 → ℝ)) (Ftilde : Finset (Fin 3 → ℝ)) (hne : Ftilde.Nonempty),
      IsParetoFront F ∧
      (Ftilde : Set (Fin 3 → ℝ)) ⊆ F ∧
      2 ≤ Ftilde.card ∧
      (∀ f ∈ F, ∀ k : Fin 3, f k ≤ Ftilde.sup' hne (fun g ↦ g k)) ∧
      ¬ (unconstrainedNonDomRegion
          (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 3 → ℝ)) ⊆
        unconstrainedNonDomRegion F) ∧
      ¬ (unconstrainedNonDomRegion
          (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 3 → ℝ)) ⊆
        strictNonDomRegion F) := by
  classical
  let F : Set (Fin 3 → ℝ) := {f | (∀ k : Fin 3, 0 ≤ f k) ∧ f 0 + f 1 + f 2 = 1}
  let p0 : Fin 3 → ℝ := ![1, 0, 0]
  let p1 : Fin 3 → ℝ := ![0, 1, 0]
  let p2 : Fin 3 → ℝ := ![0, 0, 1]
  let p3 : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]
  let p4 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let p5 : Fin 3 → ℝ := ![1 / 4, 0, 3 / 4]
  let p6 : Fin 3 → ℝ := ![0, 3 / 4, 1 / 4]
  let p7 : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  let Ftilde : Finset (Fin 3 → ℝ) := {p0, p1, p2, p3, p4, p5, p6, p7}
  have hF : IsParetoFront F := by
    rw [isParetoFront_iff]
    intro f hf g hg hlt
    have hle : ∀ k : Fin 3, f k ≤ g k := hlt.le
    have hsum_eq : f 0 + f 1 + f 2 = g 0 + g 1 + g 2 := hf.2.trans hg.2.symm
    have heq : f = g := by
      ext k
      fin_cases k
      · change f 0 = g 0; linarith [hle 0, hle 1, hle 2]
      · change f 1 = g 1; linarith [hle 0, hle 1, hle 2]
      · change f 2 = g 2; linarith [hle 0, hle 1, hle 2]
    exact hlt.ne heq
  have hsub : (Ftilde : Set (Fin 3 → ℝ)) ⊆ F := by
    intro f hf
    simp only [Finset.mem_coe, Ftilde, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun k ↦ by fin_cases k <;> norm_num [p0, p1, p2, p3, p4, p5, p6, p7],
        by norm_num [p0, p1, p2, p3, p4, p5, p6, p7]⟩
  have hcard : 2 ≤ Ftilde.card := by
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have h0 := congrFun h 0
      norm_num [p0, p1] at h0
    have hsub2 : ({p0, p1} : Finset (Fin 3 → ℝ)) ⊆ Ftilde := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Ftilde]
    have h2 : ({p0, p1} : Finset (Fin 3 → ℝ)).card = 2 := Finset.card_pair hp01
    have hle := Finset.card_le_card hsub2
    omega
  have hne : Ftilde.Nonempty := Finset.card_pos.mp (by omega)
  have hextrema : ∀ f ∈ F, ∀ k : Fin 3, f k ≤ Ftilde.sup' hne (fun g ↦ g k) := by
    intro f hf k
    fin_cases k
    · change f 0 ≤ Ftilde.sup' hne (fun g ↦ g 0)
      have h := Finset.le_sup' (s := Ftilde) (f := fun g : Fin 3 → ℝ ↦ g 0)
        (by simp [Ftilde] : p0 ∈ Ftilde)
      have hp : p0 0 = 1 := by norm_num [p0]
      linarith [hf.1 0, hf.1 1, hf.1 2, hf.2]
    · change f 1 ≤ Ftilde.sup' hne (fun g ↦ g 1)
      have h := Finset.le_sup' (s := Ftilde) (f := fun g : Fin 3 → ℝ ↦ g 1)
        (by simp [Ftilde] : p1 ∈ Ftilde)
      have hp : p1 1 = 1 := by norm_num [p1]
      linarith [hf.1 0, hf.1 1, hf.1 2, hf.2]
    · change f 2 ≤ Ftilde.sup' hne (fun g ↦ g 2)
      have h := Finset.le_sup' (s := Ftilde) (f := fun g : Fin 3 → ℝ ↦ g 2)
        (by simp [Ftilde] : p2 ∈ Ftilde)
      have hp : p2 2 = 1 := by norm_num [p2]
      linarith [hf.1 0, hf.1 1, hf.1 2, hf.2]
  have hsp : ∀ k : Fin 3, maxSpacingShift Ftilde k ≤ 1 / 4 := by
    intro k
    refine maxSpacingShift_le_quarter_of_grid Ftilde k ?_ ?_
    · intro f hf
      simp only [Ftilde, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        fin_cases k <;> norm_num [p0, p1, p2, p3, p4, p5, p6, p7]
    · intro t ht
      fin_cases k <;> rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact ⟨p1, by simp [Ftilde], by norm_num [p1]⟩
      · exact ⟨p5, by simp [Ftilde], by norm_num [p5]⟩
      · exact ⟨p4, by simp [Ftilde], by norm_num [p4]⟩
      · exact ⟨p3, by simp [Ftilde], by norm_num [p3]⟩
      · exact ⟨p0, by simp [Ftilde], by norm_num [p0]⟩
      · exact ⟨p0, by simp [Ftilde], by norm_num [p0]⟩
      · exact ⟨p3, by simp [Ftilde], by norm_num [p3]⟩
      · exact ⟨p4, by simp [Ftilde], by norm_num [p4]⟩
      · exact ⟨p6, by simp [Ftilde], by norm_num [p6]⟩
      · exact ⟨p1, by simp [Ftilde], by norm_num [p1]⟩
      · exact ⟨p0, by simp [Ftilde], by norm_num [p0]⟩
      · exact ⟨p6, by simp [Ftilde], by norm_num [p6]⟩
      · exact ⟨p7, by simp [Ftilde], by norm_num [p7]⟩
      · exact ⟨p5, by simp [Ftilde], by norm_num [p5]⟩
      · exact ⟨p2, by simp [Ftilde], by norm_num [p2]⟩
  let y : Fin 3 → ℝ := ![3 / 10, 3 / 10, 3 / 10]
  have hy_in_shifted :
      y ∈ unconstrainedNonDomRegion
        (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 3 → ℝ)) := by
    rw [mem_unconstrainedNonDomRegion_iff]
    intro g hg hle
    rw [Finset.mem_coe, mem_shiftFront_iff] at hg
    rcases hg with ⟨f, hf, rfl⟩
    have hzero : ∃ k : Fin 3, f k = 0 := by
      simp only [Ftilde, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by norm_num [p0]⟩
      · exact ⟨0, by norm_num [p1]⟩
      · exact ⟨0, by norm_num [p2]⟩
      · exact ⟨2, by norm_num [p3]⟩
      · exact ⟨2, by norm_num [p4]⟩
      · exact ⟨1, by norm_num [p5]⟩
      · exact ⟨0, by norm_num [p6]⟩
      · exact ⟨0, by norm_num [p7]⟩
    rcases hzero with ⟨k, hfk⟩
    have hk := hle k
    dsimp only [Pi.add_apply] at hk
    have hsp_k := hsp k
    have hyk : y k = 3 / 10 := by fin_cases k <;> norm_num [y]
    linarith
  let z : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have hz_mem : z ∈ F :=
    ⟨fun k ↦ by fin_cases k <;> norm_num [z], by norm_num [z]⟩
  have hy_lt_z : y < z := by
    refine lt_of_le_of_ne (fun k ↦ by fin_cases k <;> norm_num [y, z]) ?_
    intro heq
    have h0 := congrFun heq 0
    norm_num [y, z] at h0
  have hy_not_strict : y ∉ strictNonDomRegion F := by
    rw [mem_strictNonDomRegion_iff]
    push Not
    exact ⟨z, hz_mem, hy_lt_z⟩
  have hy_not_nondom : y ∉ unconstrainedNonDomRegion F := fun h ↦
    hy_not_strict (unconstrainedNonDomRegion_subset_strictNonDomRegion F h)
  exact ⟨F, Ftilde, hne, hF, hsub, hcard, hextrema,
    fun hsub' ↦ hy_not_nondom (hsub' hy_in_shifted),
    fun hsub' ↦ hy_not_strict (hsub' hy_in_shifted)⟩

/-- **Intended-domain non-vacuity witness for Appendix D Proposition 1 & Lemmas 1–2**:
on the continuous 2D Pareto frontier `F = {(t, 1 - t) | t ∈ [0, 1]}`, the 3-point finite
approximation `Ftilde = {(0, 1), (1/2, 1/2), (1, 0)}` preserves both coordinatewise maxima,
satisfies `A(Ftilde + ε_t) ⊆ A(F)`, and under the standard 2D Gaussian posterior `ν = 𝒩(0, I₂)`
has strictly positive shifted probability `0 < ν.real (A(Ftilde + ε_t))` and `ν.real (A(F)) < 1`
(so the integrand inequality is finite and non-trivial). -/
theorem nonvacuity_prop1_intendedDomain :
    ∃ (F : Set (Fin 2 → ℝ)) (Ftilde : Finset (Fin 2 → ℝ)) (hne : Ftilde.Nonempty)
      (ν : Measure (Fin 2 → ℝ)),
      IsProbabilityMeasure ν ∧
      IsParetoFront F ∧
      (Ftilde : Set (Fin 2 → ℝ)) ⊆ F ∧
      2 ≤ Ftilde.card ∧
      (∀ f ∈ F, ∀ k : Fin 2, f k ≤ Ftilde.sup' hne (fun g ↦ g k)) ∧
      unconstrainedNonDomRegion (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 2 → ℝ)) ⊆
        unconstrainedNonDomRegion F ∧
      ν.real (unconstrainedNonDomRegion F) < 1 ∧
      0 < pf2esIntegrand
        (ν.real (unconstrainedNonDomRegion
          (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 2 → ℝ)))) ∧
      pf2esIntegrand
        (ν.real (unconstrainedNonDomRegion
          (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 2 → ℝ)))) ≤
        pf2esIntegrand (ν.real (unconstrainedNonDomRegion F)) := by
  classical
  let F : Set (Fin 2 → ℝ) := {f | 0 ≤ f 0 ∧ f 0 ≤ 1 ∧ f 1 = 1 - f 0}
  let q0 : Fin 2 → ℝ := ![0, 1]
  let q1 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let q2 : Fin 2 → ℝ := ![1, 0]
  let Ftilde : Finset (Fin 2 → ℝ) := {q0, q1, q2}
  let ν : Measure (Fin 2 → ℝ) := indepGaussianMeasure (0 : Fin 2 → ℝ) (fun _ ↦ 1)
  have hν_prob : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hF : IsParetoFront F := by
    rw [isParetoFront_iff]
    intro f hf g hg hlt
    have h0 : f 0 ≤ g 0 := hlt.le 0
    have h1 : f 1 ≤ g 1 := hlt.le 1
    have heq : f = g := by
      ext k
      fin_cases k
      · change f 0 = g 0; linarith [hf.2.2, hg.2.2]
      · change f 1 = g 1; linarith [hf.2.2, hg.2.2]
    exact hlt.ne heq
  have hsub : (Ftilde : Set (Fin 2 → ℝ)) ⊆ F := by
    intro f hf
    simp only [Finset.mem_coe, Ftilde, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> exact ⟨by norm_num [q0, q1, q2], by norm_num [q0, q1, q2],
      by norm_num [q0, q1, q2]⟩
  have hcard : 2 ≤ Ftilde.card := by
    have hq02 : q0 ≠ q2 := fun h ↦ by
      have h0 := congrFun h 0; norm_num [q0, q2] at h0
    have hsub2 : ({q0, q2} : Finset (Fin 2 → ℝ)) ⊆ Ftilde := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Ftilde]
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_pair hq02] at hle
    exact hle
  have hne : Ftilde.Nonempty := Finset.card_pos.mp (by omega)
  have hextrema : ∀ f ∈ F, ∀ k : Fin 2, f k ≤ Ftilde.sup' hne (fun g ↦ g k) := by
    intro f hf k
    fin_cases k
    · change f 0 ≤ Ftilde.sup' hne (fun g ↦ g 0)
      have h := Finset.le_sup' (s := Ftilde) (f := fun g : Fin 2 → ℝ ↦ g 0)
        (by simp [Ftilde] : q2 ∈ Ftilde)
      have hq : q2 0 = 1 := by norm_num [q2]
      linarith [hf.2.1]
    · change f 1 ≤ Ftilde.sup' hne (fun g ↦ g 1)
      have h := Finset.le_sup' (s := Ftilde) (f := fun g : Fin 2 → ℝ ↦ g 1)
        (by simp [Ftilde] : q0 ∈ Ftilde)
      have hq : q0 1 = 1 := by norm_num [q0]
      linarith [hf.1, hf.2.2]
  have hlem2 := lemma2_shifted_nonDom_subset_exact F hF Ftilde hsub hcard hextrema le_rfl
  have hlt1 : ν.real (unconstrainedNonDomRegion F) < 1 := by
    have hft_ne : (Ftilde : Set (Fin 2 → ℝ)).Nonempty :=
      ⟨q0, Finset.mem_coe.mpr (by simp [Ftilde])⟩
    have hlt_ft : ν.real (unconstrainedNonDomRegion (Ftilde : Set (Fin 2 → ℝ))) < 1 := by
      rw [← mopi_def]
      exact mopi_indepGaussian_lt_one (0 : Fin 2 → ℝ) (fun _ ↦ one_ne_zero) hft_ne
    exact lt_of_le_of_lt (measureReal_mono (unconstrainedNonDomRegion_anti hsub)) hlt_ft
  have hshift_pos :
      0 < ν.real (unconstrainedNonDomRegion
        (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 2 → ℝ))) := by
    let Mval : ℝ := 1 + max (maxSpacingShift Ftilde 0) (maxSpacingShift Ftilde 1)
    let box : AxisBox 2 := ⟨fun _ ↦ Mval + 1, fun _ ↦ Mval + 2⟩
    have hbox_sub :
        axisBoxSet box ⊆
          unconstrainedNonDomRegion
            (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 2 → ℝ)) := by
      intro y hy
      rw [mem_axisBoxSet_iff] at hy
      rw [mem_unconstrainedNonDomRegion_iff]
      intro g hg hle
      rw [Finset.mem_coe, mem_shiftFront_iff] at hg
      rcases hg with ⟨f, hf, rfl⟩
      have hf0 : f 0 ≤ 1 := (hsub (Finset.mem_coe.mpr hf)).2.1
      have h0 := hle 0
      have hy0 := (hy 0).1
      dsimp only [Pi.add_apply, box, Mval] at h0 hy0
      have hmax0 : maxSpacingShift Ftilde 0 ≤
          max (maxSpacingShift Ftilde 0) (maxSpacingShift Ftilde 1) := le_max_left _ _
      linarith
    have hbox_pos : 0 < ν.real (axisBoxSet box) := by
      have h1 : (fun _ : Fin 2 ↦ (1 : ℝ≥0)) = fun _ ↦ NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) := by
        ext k; norm_num
      have hbox_eq := indepGaussian_axisBoxSet_real (0 : Fin 2 → ℝ) (fun _ ↦ 1)
        (fun _ ↦ by norm_num) box (fun k ↦ by dsimp [box]; linarith)
      rw [show ν = indepGaussianMeasure (0 : Fin 2 → ℝ)
        (fun _ ↦ NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1)) from by rw [← h1]]
      rw [hbox_eq]
      refine Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_
      rw [standardNormalCDF_def, standardNormalCDF_def]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by dsimp [box]; linarith)
    exact lt_of_lt_of_le hbox_pos (measureReal_mono hbox_sub)
  have hshift_lt1 :
      ν.real (unconstrainedNonDomRegion
        (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 2 → ℝ))) < 1 :=
    lt_of_le_of_lt (measureReal_mono hlem2) hlt1
  have hpf_pos :
      0 < pf2esIntegrand
        (ν.real (unconstrainedNonDomRegion
          (shiftFront Ftilde (maxSpacingShift Ftilde) : Set (Fin 2 → ℝ)))) := by
    rw [← pf2esIntegrand_zero]
    exact strictMonoOn_pf2esIntegrand ⟨le_rfl, by norm_num⟩ ⟨hshift_pos.le, hshift_lt1⟩ hshift_pos
  exact ⟨F, Ftilde, hne, ν, hν_prob, hF, hsub, hcard, hextrema, hlem2, hlt1, hpf_pos,
    pf2esIntegrand_shifted_le_exact F hF Ftilde hsub hcard hextrema le_rfl hlt1⟩

end CounterexampleAndWitness

end Papers.arxiv_2204_05411

end
