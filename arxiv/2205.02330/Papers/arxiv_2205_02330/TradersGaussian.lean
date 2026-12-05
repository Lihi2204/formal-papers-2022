module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Papers.arxiv_2205_02330.TradersProblem

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.Independence.Sup

/-!
# Gaussian Distribution of the Optimal Trader Inventory (`arXiv:2205.02330v1`, Appendix B.2)

This module formalizes the Gaussian distribution claim in Appendix B.2 (`main.tex:970-979`) of
Angiuli, Detering, Fouque, Laurière, and Lin (`arXiv:2205.02330v1`) for the finite-horizon
Linear-Quadratic Trader's Problem, building on `Papers.arxiv_2205_02330.TradersProblem` and
`PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic`:

1. **Deterministic Itô-to-Wiener identification and Gaussian law**: for any filtered pre-Brownian
   motion `(ℱ, W, P)` with a.s. continuous sample paths, any deterministic `BrownianIntegrable`
   integrand agrees a.e. at time `t` with `hW.toIsPreBrownianReal.wienerIntegralL2 t`, hence is
   centered Gaussian with variance `∫ s, h s ^ 2 ∂(timeMeasure t)` (specialized to continuous
   `f : ℝ → ℝ` and `traderNoiseIntegrand p`).
2. **Independence of deterministic Itô integrals from `ℱ 0`**: proved by approximating
   deterministic `L²(timeMeasure t)` integrands with deterministic finite-grid `simpleHolding`
   processes and passing independence from `ℱ 0` through a.e. convergence
   (`indep_comap_of_ae_tendsto`).
3. **Gaussian marginal law of `traderOptimalX`**: when `X₀` is `ℱ 0`-measurable with law
   `gaussianReal x₀ σ₀Sq`, `traderOptimalX hW p x₀ X₀ t` has exact law
   `gaussianReal (traderMeanX p x₀ t) V(t)` where
   `V(t) = σ₀² exp(-(2 / c_α) ∫₀ᵗ η(s) ds) + σ² ∫₀ᵗ exp(-(2 / c_α) ∫_sᵗ η(u) du) ds`.
4. **Non-degenerate `σ₀² > 0` benchmark witness**: explicit product probability space
   `ℝ × MultiWienerSpace Unit` with `X₀ ~ N(1, 1/4)` (`σ₀ = 0.5`, `x₀ = 1` from `main.tex:578`)
   and `p = benchmarkTraderLQParams`, witnessing strict positivity of both `Var[X₀; P]` and
   `Var[X_1; P]` together with the exact Gaussian law of `X_1`.

## Main declarations

* `Papers.arxiv_2205_02330.itoIntegral_det_ae_eq_wienerIntegralL2`,
  `Papers.arxiv_2205_02330.hasLaw_itoIntegral_det`,
  `Papers.arxiv_2205_02330.brownianIntegrable_of_continuous`,
  `Papers.arxiv_2205_02330.itoIntegral_continuous_ae_eq_wienerIntegralL2`,
  `Papers.arxiv_2205_02330.hasLaw_itoIntegral_continuous`,
  `Papers.arxiv_2205_02330.itoIntegral_traderNoiseIntegrand_ae_eq_wienerIntegralL2`,
  `Papers.arxiv_2205_02330.hasLaw_itoIntegral_traderNoiseIntegrand`
* `Papers.arxiv_2205_02330.indep_comap_itoIntegral_det`,
  `Papers.arxiv_2205_02330.indepFun_itoIntegral_det_of_stronglyMeasurable_zero`,
  `Papers.arxiv_2205_02330.indepFun_itoIntegral_continuous_of_stronglyMeasurable_zero`,
  `Papers.arxiv_2205_02330.indepFun_itoIntegral_traderNoiseIntegrand_of_stronglyMeasurable_zero`
* `Papers.arxiv_2205_02330.hasLaw_traderOptimalX`
* `Papers.arxiv_2205_02330.traderGaussian_nondegenerate_witness`

## Source correspondence

* `main.tex` (`arXiv:2205.02330v1`):
  *  (Appendix B.2, lines 970–979): Gaussian law of `X_t` under
    `X₀ ~ N(x₀, σ₀²)` independent of `W`.
  *  (Section 5.2, line 578): benchmark parameters with `x₀ = 1`, `σ₀ = 0.5`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02330

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

section DeterministicWienerIdentification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma timeMeasure_restrict_Iic_le (S t : ℝ≥0) :
    (timeMeasure S).restrict (Set.Iic t) ≤ timeMeasure t := by
  rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
  refine Measure.restrict_mono_set _ ?_
  rintro s ⟨hs1, hs2⟩
  exact ⟨hs2.1, hs1⟩

private lemma memLp_det_of_brownianIntegrable (hW : IsFilteredPreBrownianReal ℱ W P)
    (t : ℝ≥0) {h : ℝ≥0 → ℝ} (hH : BrownianIntegrable ℱ P (fun s _ ↦ h s)) :
    MemLp h 2 (timeMeasure t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hae : ∀ᵐ _ ∂P, MemLp h 2 (timeMeasure t) :=
    ((hH.memLp_timeMeasure t).comp_measurePreserving
      (Measure.measurePreserving_swap (μ := P) (ν := timeMeasure t))).ae_memLp_prod_right
  exact hae.exists.choose_spec

private lemma detCut_brownianIntegrable {mΩ' : MeasurableSpace Ω} {ℱ' : Filtration ℝ≥0 mΩ'}
    {P' : Measure Ω} [IsFiniteMeasure P'] (t : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Measurable g)
    (hg_lp : MemLp g 2 (timeMeasure t)) :
    BrownianIntegrable ℱ' P' (fun s (_ : Ω) ↦ if s ≤ t then g s else 0) := by
  have hcut_m : Measurable (fun s : ℝ≥0 ↦ if s ≤ t then g s else 0) :=
    hg.ite measurableSet_Iic measurable_const
  refine ⟨(hcut_m.comp ℱ'.measurable_fst_predictable).stronglyMeasurable, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have heq : (fun s : ℝ≥0 ↦ if s ≤ t then g s else 0) = (Set.Iic t).indicator g := by
    ext s; by_cases hs : s ≤ t <;> simp [hs]
  have hcut_lp : MemLp (fun s : ℝ≥0 ↦ if s ≤ t then g s else 0) 2 (timeMeasure S) := by
    rw [heq, memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet]
    exact hg_lp.mono_measure (timeMeasure_restrict_Iic_le S t)
  exact hcut_lp.comp_fst P'

private lemma detCut_ae_eq_of_ae_eq (t : ℝ≥0) {g₁ g₂ : ℝ≥0 → ℝ}
    (hg : g₁ =ᵐ[timeMeasure t] g₂) (S : ℝ≥0) :
    Function.uncurry (fun s (_ : Ω) ↦ if s ≤ t then g₁ s else 0) =ᵐ[(timeMeasure S).prod P]
      Function.uncurry (fun s (_ : Ω) ↦ if s ≤ t then g₂ s else 0) := by
  have hae_S : (fun s : ℝ≥0 ↦ if s ≤ t then g₁ s else 0) =ᵐ[timeMeasure S]
      fun s : ℝ≥0 ↦ if s ≤ t then g₂ s else 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine le_antisymm ?_ bot_le
    calc timeMeasure S {s | (if s ≤ t then g₁ s else 0) ≠ (if s ≤ t then g₂ s else 0)}
        ≤ timeMeasure S ({s | s ≤ t} ∩ {s | g₁ s ≠ g₂ s}) := by
          refine measure_mono fun s hs ↦ ?_
          by_cases hst : s ≤ t
          · exact ⟨hst, by simpa [hst] using hs⟩
          · exact False.elim (hs (by simp [hst]))
      _ = (timeMeasure S).restrict (Set.Iic t) {s | g₁ s ≠ g₂ s} := by
          rw [Measure.restrict_apply' measurableSet_Iic, Set.inter_comm]; rfl
      _ ≤ timeMeasure t {s | g₁ s ≠ g₂ s} := timeMeasure_restrict_Iic_le S t _
      _ = 0 := ae_iff.mp hg
  exact (Measure.quasiMeasurePreserving_fst (μ := timeMeasure S) (ν := P)).ae hae_S

private def detItoCLM (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    Lp ℝ 2 (timeMeasure t) →L[ℝ] Lp ℝ 2 P :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi (φ : Lp ℝ 2 (timeMeasure t)) :
      BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) :=
    detCut_brownianIntegrable t (Lp.stronglyMeasurable φ).measurable (Lp.memLp φ)
  let toFun (φ : Lp ℝ 2 (timeMeasure t)) : Lp ℝ 2 P :=
    (hW.memLp_itoIntegral hc (hbi φ) t).toLp
      (hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) t)
  have hmap_add : ∀ φ ψ, toFun (φ + ψ) = toFun φ + toFun ψ := fun φ ψ ↦ by
    have hcut_split :
        (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s + (ψ : ℝ≥0 → ℝ) s else 0) =
          (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) +
            (fun s (_ : Ω) ↦ if s ≤ t then (ψ : ℝ≥0 → ℝ) s else 0) := by
      ext s ω; by_cases hs : s ≤ t <;> simp [hs]
    have hind1 : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (⇑(φ + ψ)) s else 0) ≡ᵐ[P]
        hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s + (ψ : ℝ≥0 → ℝ) s
          else 0) :=
      hW.itoIntegral_congr_indist hc (hbi (φ + ψ))
        (hcut_split ▸ ((hbi φ).add (hbi ψ)).isStronglyPredictable)
        (fun S ↦ detCut_ae_eq_of_ae_eq t (Lp.coeFn_add φ ψ) S)
    have hind2 : hW.itoIntegral
        (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s + (ψ : ℝ≥0 → ℝ) s else 0) ≡ᵐ[P]
        hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) +
          hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (ψ : ℝ≥0 → ℝ) s else 0) := by
      rw [hcut_split]; exact hW.itoIntegral_add_indist hc (hbi φ) (hbi ψ)
    apply Lp.ext
    filter_upwards [(hW.memLp_itoIntegral hc (hbi (φ + ψ)) t).coeFn_toLp,
      Lp.coeFn_add (toFun φ) (toFun ψ),
      (hW.memLp_itoIntegral hc (hbi φ) t).coeFn_toLp,
      (hW.memLp_itoIntegral hc (hbi ψ) t).coeFn_toLp,
      (hind1.trans hind2).ae_eq_eval t] with ω hL hadd hφ hψ heq
    rw [hL, hadd, Pi.add_apply, hφ, hψ]
    exact heq
  have hmap_smul : ∀ (c : ℝ) φ, toFun (c • φ) = (RingHom.id ℝ) c • toFun φ := fun c φ ↦ by
    have hae_smul : ⇑(c • φ) =ᵐ[timeMeasure t] fun s ↦ c * (φ : ℝ≥0 → ℝ) s :=
      (Lp.coeFn_smul c φ).mono fun _ hs ↦ by simp [hs]
    have hind1 : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (⇑(c • φ)) s else 0) ≡ᵐ[P]
        hW.itoIntegral (fun s (_ : Ω) ↦ c * if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) :=
      hW.itoIntegral_congr_indist hc (hbi (c • φ)) ((hbi φ).const_mul c).isStronglyPredictable
        (fun S ↦ (detCut_ae_eq_of_ae_eq t hae_smul S).trans
          (.of_forall fun ⟨s, _⟩ ↦ by by_cases hs : s ≤ t <;> simp [hs]))
    have hind2 : hW.itoIntegral (fun s (_ : Ω) ↦ c * if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) ≡ᵐ[P]
        fun s ω ↦ c *
          hW.itoIntegral (fun s' (_ : Ω) ↦ if s' ≤ t then (φ : ℝ≥0 → ℝ) s' else 0) s ω :=
      hW.itoIntegral_const_mul_indist hc (hbi φ) c
    apply Lp.ext
    filter_upwards [(hW.memLp_itoIntegral hc (hbi (c • φ)) t).coeFn_toLp,
      Lp.coeFn_smul c (toFun φ),
      (hW.memLp_itoIntegral hc (hbi φ) t).coeFn_toLp,
      (hind1.trans hind2).ae_eq_eval t] with ω hL hsm hφ heq
    simp only [RingHom.id_apply]
    rw [hL, hsm, Pi.smul_apply, smul_eq_mul, hφ]
    exact heq
  LinearMap.mkContinuous { toFun := toFun, map_add' := hmap_add, map_smul' := hmap_smul } 1
    fun φ ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      change (eLpNorm (⇑(toFun φ)) 2 P).toReal ≤ (eLpNorm (⇑φ) 2 (timeMeasure t)).toReal
      have h1 : eLpNorm (⇑(toFun φ)) 2 P =
          eLpNorm (hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) t) 2 P :=
        eLpNorm_congr_ae (hW.memLp_itoIntegral hc (hbi φ) t).coeFn_toLp
      have h2 :
          eLpNorm (hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) t) 2 P =
          eLpNorm (Function.uncurry (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0)) 2
            ((timeMeasure t).prod P) :=
        hW.eLpNorm_itoIntegral_eq hc (hbi φ) t
      have hae_le : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
        rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
      have hae_prod :
          Function.uncurry (fun s (_ : Ω) ↦ if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) =ᵐ[
            (timeMeasure t).prod P] (⇑φ) ∘ Prod.fst :=
        (Measure.quasiMeasurePreserving_fst (μ := timeMeasure t) (ν := P)).ae
          (p := fun s : ℝ≥0 ↦ (if s ≤ t then (φ : ℝ≥0 → ℝ) s else 0) = (φ : ℝ≥0 → ℝ) s)
          (hae_le.mono fun _ hst ↦ ite_eq_left hst)
      have h3 : eLpNorm ((⇑φ) ∘ Prod.fst) 2 ((timeMeasure t).prod P) =
          eLpNorm (⇑φ) 2 (timeMeasure t) :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable φ) measurePreserving_fst
      rw [h1, h2, eLpNorm_congr_ae hae_prod, h3]

private lemma detItoCLM_eq_wienerIntegralL2 (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    detItoCLM hW hc t = (hW.toIsPreBrownianReal.wienerIntegralL2 t).toContinuousLinearMap := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine hW.toIsPreBrownianReal.eq_wienerIntegralL2_of_indicatorConstLp_Ioc t
    (detItoCLM hW hc t) fun a b hab ↦ ?_
  let g : Lp ℝ 2 (timeMeasure t) :=
    indicatorConstLp 2 (s := Set.Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
  let τ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then min a t else min b t
  have hτ : MonotoneOn τ (Set.Iic 1) := fun i _ j _ hij ↦ by
    dsimp [τ]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact min_le_min_right t hab
    · omega
    · exact le_rfl
  let c : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hc_m : ∀ j < 1, StronglyMeasurable[ℱ (τ j)] (c j) := fun _ _ ↦ stronglyMeasurable_const
  have hc_lp : ∀ j < 1, MemLp (c j) 2 P := fun _ _ ↦ memLp_const 1
  have hbi_g : BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ if s ≤ t then (g : ℝ≥0 → ℝ) s else 0) :=
    detCut_brownianIntegrable t (Lp.stronglyMeasurable g).measurable (Lp.memLp g)
  have hg_ae : (g : ℝ≥0 → ℝ) =ᵐ[timeMeasure t] (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hprod_eq : ∀ S : ℝ≥0,
      Function.uncurry (fun s (_ : Ω) ↦ if s ≤ t then (g : ℝ≥0 → ℝ) s else 0) =ᵐ[
        (timeMeasure S).prod P] Function.uncurry (simpleHolding τ 1 c) := by
    intro S
    refine (detCut_ae_eq_of_ae_eq t hg_ae S).trans (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    change (if s ≤ t then (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) s else 0) =
      simpleHolding τ 1 c s ω
    have hτ0 : τ 0 = min a t := rfl
    have hτ1 : τ 1 = min b t := rfl
    rw [simpleHolding_def, Finset.sum_range_one, hτ0, hτ1]
    dsimp only [c]
    by_cases hst : s ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h]
      have hm : s ∈ Set.Ioc (min a t) (min b t) ↔ s ∈ Set.Ioc a b := by
        simp only [Set.mem_Ioc, min_lt_iff, le_min_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1.resolve_right hst.not_gt, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2, hst⟩⟩
      by_cases hs : s ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hm.mpr hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hm.mp hs)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
      exact (Set.indicator_of_notMem
        (fun (hs : s ∈ Set.Ioc (min a t) (min b t)) ↦ hst (hs.2.trans (min_le_right b t)))
        _).symm
  have hind1 := hW.itoIntegral_congr_indist hc hbi_g
    (brownianIntegrable_simpleHolding hc_m hc_lp).isStronglyPredictable hprod_eq
  have hind2 := hW.itoIntegral_simpleHolding_indist hc hτ hc_m hc_lp
  apply Lp.ext
  filter_upwards [(hW.memLp_itoIntegral hc hbi_g t).coeFn_toLp,
    (hind1.trans hind2).ae_eq_eval t,
    Lp.coeFn_sub (hW.toIsPreBrownianReal.toL2 (min b t)) (hW.toIsPreBrownianReal.toL2 (min a t)),
    hW.toIsPreBrownianReal.coeFn_toL2 (min b t),
    hW.toIsPreBrownianReal.coeFn_toL2 (min a t)] with ω hL heq hsub hWb hWa
  have h1 : (detItoCLM hW hc t g : Lp ℝ 2 P) ω =
      hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (g : ℝ≥0 → ℝ) s else 0) t ω := hL
  have h2 : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (g : ℝ≥0 → ℝ) s else 0) t ω =
      simpleGains τ 1 c W t ω := heq
  have h3 : simpleGains τ 1 c W t ω = W (min b t) ω - W (min a t) ω := by
    simp [simpleGains_def, τ, c]
  rw [h1, h2, h3, hsub, Pi.sub_apply, hWb, hWa]

/-- **Deterministic Itô-to-Wiener identification**: for any deterministic `BrownianIntegrable`
integrand `h : ℝ≥0 → ℝ` and `hLp : Lp ℝ 2 (timeMeasure t)` representing `h` on `(0, t]`,
`hW.itoIntegral (fun s _ ↦ h s) t` agrees `P`-a.e. with
`hW.toIsPreBrownianReal.wienerIntegralL2 t hLp`. -/
theorem itoIntegral_det_ae_eq_wienerIntegralL2 (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) {h : ℝ≥0 → ℝ}
    (hH : BrownianIntegrable ℱ P (fun s _ ↦ h s)) {hLp : Lp ℝ 2 (timeMeasure t)}
    (hh : ⇑hLp =ᵐ[timeMeasure t] h) :
    hW.itoIntegral (fun s _ ↦ h s) t =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegralL2 t hLp := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi_rep : BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ if s ≤ t then (hLp : ℝ≥0 → ℝ) s else 0) :=
    detCut_brownianIntegrable t (Lp.stronglyMeasurable hLp).measurable (Lp.memLp hLp)
  have hind_cut : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then h s else 0) ≡ᵐ[P]
      fun u ω ↦ hW.itoIntegral (fun s _ ↦ h s) (min u t) ω :=
    hW.itoIntegral_indicator_Iic_indist hc hH t
  have hind_rep : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then h s else 0) ≡ᵐ[P]
      hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (hLp : ℝ≥0 → ℝ) s else 0) :=
    hW.itoIntegral_congr_indist hc (hH.ite_le_const t) hbi_rep.isStronglyPredictable
      (fun S ↦ detCut_ae_eq_of_ae_eq t hh.symm S)
  have hclm_eq : detItoCLM hW hc t hLp = hW.toIsPreBrownianReal.wienerIntegralL2 t hLp := by
    rw [detItoCLM_eq_wienerIntegralL2 hW hc t]; rfl
  filter_upwards [hind_cut.ae_eq_eval t, hind_rep.ae_eq_eval t,
    (hW.memLp_itoIntegral hc hbi_rep t).coeFn_toLp] with ω hcut hrep hcoe
  have hcut' : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then h s else 0) t ω =
      hW.itoIntegral (fun s _ ↦ h s) t ω := by
    simpa only [min_self] using hcut
  have hrep' : hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then h s else 0) t ω =
      hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (hLp : ℝ≥0 → ℝ) s else 0) t ω := hrep
  have hcoe' : (detItoCLM hW hc t hLp : Lp ℝ 2 P) ω =
      hW.itoIntegral (fun s (_ : Ω) ↦ if s ≤ t then (hLp : ℝ≥0 → ℝ) s else 0) t ω := hcoe
  rw [← hcut', hrep', ← hcoe', hclm_eq]

/-- **Centered Gaussian law for general deterministic `BrownianIntegrable` integrands**:
`hW.itoIntegral (fun s _ ↦ h s) t` has law `N(0, ∫ s, h s ^ 2 ∂(timeMeasure t))`. -/
theorem hasLaw_itoIntegral_det (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) {h : ℝ≥0 → ℝ}
    (hH : BrownianIntegrable ℱ P (fun s _ ↦ h s)) :
    HasLaw (hW.itoIntegral (fun s _ ↦ h s) t)
      (gaussianReal 0
        (NNReal.mk (∫ s, (h s) ^ 2 ∂(timeMeasure t)) (integral_nonneg fun _ ↦ sq_nonneg _)))
      P := by
  have hmem := memLp_det_of_brownianIntegrable hW t hH
  let hLp := hmem.toLp h
  have hae := itoIntegral_det_ae_eq_wienerIntegralL2 hW hc t hH hmem.coeFn_toLp
  have hlaw := (hW.toIsPreBrownianReal.hasLaw_wienerIntegralL2 t hLp).congr hae
  have hvar : ‖hLp‖₊ ^ 2 =
      NNReal.mk (∫ s, (h s) ^ 2 ∂(timeMeasure t)) (integral_nonneg fun _ ↦ sq_nonneg _) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow, coe_nnNorm, NNReal.coe_mk, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with s hs
    dsimp only [hLp]; rw [RCLike.inner_apply, conj_trivial, hs, sq]
  rwa [hvar] at hlaw

/-- Any continuous function `f : ℝ → ℝ` induces a `BrownianIntegrable` deterministic integrand on
`ℝ≥0`. -/
theorem brownianIntegrable_of_continuous [IsFiniteMeasure P] {f : ℝ → ℝ} (hf : Continuous f) :
    BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) := by
  have hf_nn : Continuous (fun s : ℝ≥0 ↦ f (s : ℝ)) := hf.comp NNReal.continuous_coe
  have hpred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hf_nn)
  refine ⟨hpred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_nn.continuousOn (s := Set.Icc (0 : ℝ≥0) S))
  have hm_prod : AEStronglyMeasurable (Function.uncurry fun (s : ℝ≥0) (_ : Ω) ↦ f (s : ℝ))
      ((timeMeasure S).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine MemLp.of_bound hm_prod (max M 0) ?_
  have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), p.1 ≤ S :=
    Measure.quasiMeasurePreserving_fst.ae (p := fun s : ℝ≥0 ↦ s ≤ S)
      (by rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2)
  filter_upwards [hae_le] with ⟨s, ω⟩ hsS
  change ‖f (s : ℝ)‖ ≤ max M 0
  exact (hM s ⟨bot_le, hsS⟩).trans (le_max_left M 0)

/-- For any continuous `f : ℝ → ℝ`, `hW.itoIntegral (fun s _ ↦ f (s : ℝ)) t` agrees a.e. with
`hW.toIsPreBrownianReal.wienerIntegralL2 t fLp` for any `fLp : Lp ℝ 2 (timeMeasure t)` representing
`s ↦ f (s : ℝ)`. -/
theorem itoIntegral_continuous_ae_eq_wienerIntegralL2 (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0)
    {fLp : Lp ℝ 2 (timeMeasure t)} (hfLp : ⇑fLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ f (s : ℝ)) :
    hW.itoIntegral (fun s _ ↦ f (s : ℝ)) t =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegralL2 t fLp :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  itoIntegral_det_ae_eq_wienerIntegralL2 hW hc t (brownianIntegrable_of_continuous hf) hfLp

/-- For any continuous `f : ℝ → ℝ` and `t : ℝ≥0`, `hW.itoIntegral (fun s _ ↦ f (s : ℝ)) t` has
centered Gaussian law `gaussianReal 0 (NNReal.mk (∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2) _)`. -/
theorem hasLaw_itoIntegral_continuous (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    HasLaw (hW.itoIntegral (fun s _ ↦ f (s : ℝ)) t)
      (gaussianReal 0
        (NNReal.mk (∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2)
          (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _)))
      P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hlaw := hasLaw_itoIntegral_det hW hc t (brownianIntegrable_of_continuous (ℱ := ℱ) (P :=
    P) hf)
  have hint_eq : ∫ s, f (s : ℝ) ^ 2 ∂(timeMeasure t) = ∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2 := by
    rw [integral_timeMeasure_eq_setIntegral, ← intervalIntegral.integral_of_le t.coe_nonneg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    rw [Real.coe_toNNReal s hs.1.le]
  rwa [show NNReal.mk (∫ s in (0 : ℝ)..(t : ℝ), f s ^ 2)
      (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _) =
      NNReal.mk _ (integral_nonneg fun _ ↦ sq_nonneg _) from NNReal.coe_injective hint_eq.symm]

/-- For `(t : ℝ) ≤ p.T`, `hW.itoIntegral (traderNoiseIntegrand p) t` agrees a.e. with
`hW.toIsPreBrownianReal.wienerIntegralL2 t fLp` for any `fLp` representing
`s ↦ (traderPhi p s)⁻¹`. -/
theorem itoIntegral_traderNoiseIntegrand_ae_eq_wienerIntegralL2
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) {fLp : Lp ℝ 2 (timeMeasure t)}
    (hfLp : ⇑fLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ (traderPhi p (s : ℝ))⁻¹) :
    hW.itoIntegral (traderNoiseIntegrand p) t =ᵐ[P]
      hW.toIsPreBrownianReal.wienerIntegralL2 t fLp := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have hae_le : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
    rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
  have hh : ⇑fLp =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦
      if (s : ℝ) ≤ p.T then (traderPhi p (s : ℝ))⁻¹ else 0 := by
    filter_upwards [hfLp, hae_le] with s hs hst
    rw [hs, ite_eq_left ((NNReal.coe_le_coe.mpr hst).trans ht)]
  rw [traderNoiseIntegrand_def]
  exact itoIntegral_det_ae_eq_wienerIntegralL2 hW hc t hbi hh

/-- For `(t : ℝ) ≤ p.T`, `hW.itoIntegral (traderNoiseIntegrand p) t` has centered Gaussian law
with variance `∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2`. -/
theorem hasLaw_itoIntegral_traderNoiseIntegrand (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    HasLaw (hW.itoIntegral (traderNoiseIntegrand p) t)
      (gaussianReal 0
        (NNReal.mk (∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2)
          (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _)))
      P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := brownianIntegrable_traderNoiseIntegrand (ℱ := ℱ) (P := P) hα hg hT
  have hlaw := hasLaw_itoIntegral_det hW hc t hbi
  have hint_eq :
      ∫ s, (if (s : ℝ) ≤ p.T then (traderPhi p (s : ℝ))⁻¹ else 0) ^ 2 ∂(timeMeasure t) =
        ∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2 := by
    rw [integral_timeMeasure_eq_setIntegral, ← intervalIntegral.integral_of_le t.coe_nonneg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le t.coe_nonneg] at hs
    rw [Real.coe_toNNReal s hs.1.le, ite_eq_left (hs.2.trans ht)]
  rwa [show NNReal.mk (∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2)
      (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _) =
      NNReal.mk _ (integral_nonneg fun _ ↦ sq_nonneg _) from NNReal.coe_injective hint_eq.symm]

end DeterministicWienerIdentification

section IndependenceFromInitialSigma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma indep_comap_simpleGains_det (hW : IsFilteredPreBrownianReal ℱ W P)
    (τ : ℕ → ℝ≥0) (n : ℕ) (c : ℕ → ℝ) (t : ℝ≥0) (hτ : MonotoneOn τ (Set.Iic n)) :
    Indep (ℱ 0) (MeasurableSpace.comap (simpleGains τ n (fun j _ ↦ c j) W t) inferInstance) P ∧
      Measurable (simpleGains τ n (fun j _ ↦ c j) W t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j ∈ Finset.range k, c j * (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω)
  have hind : ∀ k ≤ n,
      Measurable[ℱ (min (τ k) t)] (S k) ∧
        Indep (MeasurableSpace.comap (S k) inferInstance) (ℱ 0) P := by
    intro k
    induction k with
    | zero =>
      intro _
      have hS0 : S 0 = fun _ ↦ 0 := by ext ω; simp [S]
      refine ⟨by rw [hS0]; exact measurable_const, ?_⟩
      rw [hS0, MeasurableSpace.comap_const]
      exact indep_bot_left (ℱ 0)
    | succ k ih =>
      intro hk1
      obtain ⟨hSk_m, hSk_ind⟩ := ih (Nat.le_of_succ_le hk1)
      let u := min (τ k) t
      let v := min (τ (k + 1)) t
      have huv : u ≤ v := min_le_min_right t
        (hτ (Nat.le_of_succ_le hk1) hk1 (Nat.le_succ k))
      let D : Ω → ℝ := fun ω ↦ c k * (W v ω - W u ω)
      have hSk1_eq : S (k + 1) = fun ω ↦ S k ω + D ω := by
        ext ω; dsimp only [S, D, u, v]; exact Finset.sum_range_succ _ k
      have hD_mv : Measurable[ℱ v] D :=
        measurable_const.mul
          ((hW.adapted v).sub ((hW.adapted u).mono (ℱ.mono huv) le_rfl))
      have hSk1_mv : Measurable[ℱ v] (S (k + 1)) := by
        rw [hSk1_eq]; exact (hSk_m.mono (ℱ.mono huv) le_rfl).add hD_mv
      have hD_ind_Fu : Indep (MeasurableSpace.comap D inferInstance) (ℱ u) P := by
        refine indep_of_indep_of_le_left (hW.indep_sub huv) ?_
        have hD_comp : Measurable[MeasurableSpace.comap (W v - W u) inferInstance] D :=
          (measurable_const.mul measurable_id).comp (comap_measurable (W v - W u))
        exact hD_comp.comap_le
      have hSk_le_Fu : MeasurableSpace.comap (S k) inferInstance ≤ ℱ u := hSk_m.comap_le
      have hF0_le_Fu : ℱ 0 ≤ ℱ u := ℱ.mono zero_le
      have hD_ind_sup : Indep (MeasurableSpace.comap D inferInstance)
          (MeasurableSpace.comap (S k) inferInstance ⊔ ℱ 0) P :=
        indep_of_indep_of_le_right hD_ind_Fu (sup_le hSk_le_Fu hF0_le_Fu)
      have hsup : Indep (MeasurableSpace.comap (S k) inferInstance ⊔
            MeasurableSpace.comap D inferInstance) (ℱ 0) P :=
        hSk_ind.sup_left hD_ind_sup
          (hSk_le_Fu.trans (ℱ.le u)) ((hD_mv.mono (ℱ.le v) le_rfl).comap_le) (ℱ.le 0)
      have hSk1_le : MeasurableSpace.comap (S (k + 1)) inferInstance ≤
          MeasurableSpace.comap (S k) inferInstance ⊔ MeasurableSpace.comap D inferInstance := by
        let _ : MeasurableSpace Ω :=
          MeasurableSpace.comap (S k) inferInstance ⊔ MeasurableSpace.comap D inferInstance
        refine Measurable.comap_le ?_
        rw [hSk1_eq]
        exact ((comap_measurable (S k)).mono le_sup_left le_rfl).add
          ((comap_measurable D).mono le_sup_right le_rfl)
      exact ⟨hSk1_mv, indep_of_indep_of_le_left hsup hSk1_le⟩
  obtain ⟨hSn_m, hSn_ind⟩ := hind n le_rfl
  have hS_eq : S n = simpleGains τ n (fun j _ ↦ c j) W t := by
    ext ω; simp [S, simpleGains_def]
  rw [hS_eq] at hSn_m hSn_ind
  exact ⟨hSn_ind.symm, hSn_m.mono (ℱ.le _) le_rfl⟩

/-- **Independence of deterministic Itô integrals from `ℱ 0`**: for any deterministic
`BrownianIntegrable` integrand `h : ℝ≥0 → ℝ` and time `t : ℝ≥0`, `hW.itoIntegral (fun s _ ↦ h s) t`
is independent of the initial `σ`-algebra `ℱ 0`. -/
theorem indep_comap_itoIntegral_det (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) {h : ℝ≥0 → ℝ}
    (hH : BrownianIntegrable ℱ P (fun s _ ↦ h s)) :
    Indep (ℱ 0) (MeasurableSpace.comap (hW.itoIntegral (fun s _ ↦ h s) t) inferInstance) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmem := memLp_det_of_brownianIntegrable hW t hH
  let hLp := hmem.toLp h
  have hrep_m : Measurable (hLp : ℝ≥0 → ℝ) := (Lp.stronglyMeasurable hLp).measurable
  let Hcut : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ t then (hLp : ℝ≥0 → ℝ) s else 0
  have hbi_cut : BrownianIntegrable ℱ P Hcut :=
    detCut_brownianIntegrable t hrep_m (Lp.memLp hLp)
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) :=
    ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl, fun _ ↦ bot_le⟩
  let H₀ : ℝ≥0 → Unit → ℝ := fun s _ ↦ if s ≤ t then (hLp : ℝ≥0 → ℝ) s else 0
  have hbi₀ : BrownianIntegrable ℱ₀ (Measure.dirac ()) H₀ :=
    detCut_brownianIntegrable (ℱ' := ℱ₀) (P' := Measure.dirac ()) t hrep_m (Lp.memLp hLp)
  obtain ⟨n, τ, a, -, -, hτ, -, -, herr⟩ := hbi₀.exists_seq_simpleHolding_tendsto_eLpNorm
  let aΩ (m j : ℕ) (_ : Ω) : ℝ := a m j ()
  have haΩ_m (m j : ℕ) (_ : j < n m) : StronglyMeasurable[ℱ (τ m j)] (aΩ m j) :=
    stronglyMeasurable_const
  have haΩ_lp (m j : ℕ) (_ : j < n m) : MemLp (aΩ m j) 2 P := memLp_const _
  have herr_Ω : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (aΩ m) p.1 p.2 - Hcut p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have heq (m : ℕ) : eLpNorm
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (aΩ m) p.1 p.2 - Hcut p.1 p.2) 2
          ((timeMeasure t).prod P) =
        eLpNorm (fun p : ℝ≥0 × Unit ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H₀ p.1 p.2) 2
          ((timeMeasure t).prod (Measure.dirac ())) := by
      let u : ℝ≥0 → ℝ := fun s ↦
        (∑ j ∈ Finset.range (n m), (Set.Ioc (τ m j) (τ m (j + 1))).indicator
          (fun _ ↦ a m j ()) s) - (if s ≤ t then (hLp : ℝ≥0 → ℝ) s else 0)
      have hu_m : AEStronglyMeasurable u (timeMeasure t) :=
        ((Finset.measurable_sum _ fun _ _ ↦
          measurable_const.indicator measurableSet_Ioc).sub
          (hrep_m.ite measurableSet_Iic measurable_const)).aestronglyMeasurable
      have h1 : (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (aΩ m) p.1 p.2 - Hcut p.1 p.2) =
          u ∘ Prod.fst := by
        ext ⟨s, ω⟩; simp [u, simpleHolding_def, aΩ, Hcut]
      have h2 : (fun p : ℝ≥0 × Unit ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H₀ p.1 p.2) =
          u ∘ Prod.fst := by
        ext ⟨s, x⟩; cases x; simp [u, simpleHolding_def, H₀]
      rw [h1, h2, eLpNorm_comp_measurePreserving hu_m measurePreserving_fst,
        eLpNorm_comp_measurePreserving hu_m measurePreserving_fst]
    simp_rw [heq]; exact herr t
  have htend_eLp : Tendsto (fun m ↦
      eLpNorm (simpleGains (τ m) (n m) (aΩ m) W t - hW.itoIntegral Hcut t) 2 P) atTop (𝓝 0) :=
    (hW.isBrownianItoIntegral_itoIntegral hc hbi_cut).tendsto_simpleGains t n τ aΩ
      (fun m ↦ (hτ m).monotoneOn) haΩ_m haΩ_lp herr_Ω
  have htend_meas : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (aΩ m) W t) atTop
      (hW.itoIntegral Hcut t) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero htend_eLp
  obtain ⟨ns, -, hlim_cut⟩ := htend_meas.exists_seq_tendsto_ae
  have hind_cut : hW.itoIntegral Hcut t =ᵐ[P] hW.itoIntegral (fun s _ ↦ h s) t := by
    have h1 := (hW.itoIntegral_indicator_Iic_indist hc hH t).ae_eq_eval t
    have h2 := (hW.itoIntegral_congr_indist hc (hH.ite_le_const t) hbi_cut.isStronglyPredictable
      (fun S ↦ detCut_ae_eq_of_ae_eq t hmem.coeFn_toLp.symm S)).ae_eq_eval t
    filter_upwards [h1, h2] with ω h1ω h2ω
    have h1' : hW.itoIntegral (fun s _ ↦ if s ≤ t then h s else 0) t ω =
        hW.itoIntegral (fun s _ ↦ h s) t ω := by simpa only [min_self] using h1ω
    have h2' : hW.itoIntegral (fun s _ ↦ if s ≤ t then h s else 0) t ω =
        hW.itoIntegral Hcut t ω := h2ω
    exact h2'.symm.trans h1'
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ simpleGains (τ (ns k)) (n (ns k)) (aΩ (ns k)) W t ω)
      atTop (𝓝 (hW.itoIntegral (fun s _ ↦ h s) t ω)) := by
    filter_upwards [hlim_cut, hind_cut] with ω hω heq
    rwa [← heq]
  exact indep_comap_of_ae_tendsto (ℱ.le 0)
    (fun k ↦ (indep_comap_simpleGains_det hW (τ (ns k)) (n (ns k)) (fun j ↦ a (ns k) j ()) t
      (hτ (ns k)).monotoneOn).2.aemeasurable)
    (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable.aemeasurable
    (fun k ↦ (indep_comap_simpleGains_det hW (τ (ns k)) (n (ns k)) (fun j ↦ a (ns k) j ()) t
      (hτ (ns k)).monotoneOn).1)
    hlim

/-- **Independence of a deterministic Itô integral from any `ℱ 0`-measurable random variable**:
if `X₀ : Ω → ℝ` is `StronglyMeasurable[ℱ 0]` and `h : ℝ≥0 → ℝ` induces a `BrownianIntegrable`
integrand, then `hW.itoIntegral (fun s _ ↦ h s) t` and `X₀` are independent under `P`. -/
theorem indepFun_itoIntegral_det_of_stronglyMeasurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (t : ℝ≥0) {h : ℝ≥0 → ℝ} (hH : BrownianIntegrable ℱ P (fun s _ ↦ h s))
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    IndepFun (hW.itoIntegral (fun s _ ↦ h s) t) X₀ P :=
  indep_of_indep_of_le_right (indep_comap_itoIntegral_det hW hc t hH).symm hX₀.measurable.comap_le

/-- Independence from any `ℱ 0`-measurable `X₀ : Ω → ℝ` for continuous deterministic integrands. -/
theorem indepFun_itoIntegral_continuous_of_stronglyMeasurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) {X₀ : Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    IndepFun (hW.itoIntegral (fun s _ ↦ f (s : ℝ)) t) X₀ P :=
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  indepFun_itoIntegral_det_of_stronglyMeasurable_zero hW hc t
    (brownianIntegrable_of_continuous hf) hX₀

/-- Independence from any `ℱ 0`-measurable `X₀ : Ω → ℝ` for
`hW.itoIntegral (traderNoiseIntegrand p) t`. -/
theorem indepFun_itoIntegral_traderNoiseIntegrand_of_stronglyMeasurable_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {p : TraderLQParams} (hα : 0 < p.cAlpha) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T) (t : ℝ≥0)
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    IndepFun (hW.itoIntegral (traderNoiseIntegrand p) t) X₀ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [traderNoiseIntegrand_def]
  exact indepFun_itoIntegral_det_of_stronglyMeasurable_zero hW hc t
    (by rw [← traderNoiseIntegrand_def]; exact brownianIntegrable_traderNoiseIntegrand hα hg hT)
    hX₀

end IndependenceFromInitialSigma

section TraderGaussianLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma traderOptimalX_eq_mean_add_centered (hW : IsFilteredPreBrownianReal ℱ W P)
    {p : TraderLQParams} (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    (x₀ : ℝ) (X₀ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    traderOptimalX hW p x₀ X₀ t ω =
      traderMeanX p x₀ (traderClampTime p t) +
        traderPhiClamped p t * (X₀ ω - x₀) +
        p.σ * traderPhiClamped p t * hW.itoIntegral (traderNoiseIntegrand p) t ω := by
  have hvoc := traderMeanX_eq_variation_of_constants hα hX hg hT x₀
    (le_min t.coe_nonneg hT) (min_le_right _ _)
  rw [traderOptimalX_apply, traderPhiClamped_def, traderClampTime_def] at *
  linarith

/-- **Exact Gaussian distribution of the optimal trader inventory (`arXiv:2205.02330v1`,
Appendix B.2, `main.tex:970-979`)**: if `X₀` is `ℱ 0`-measurable with distribution
`gaussianReal x₀ σ₀Sq`, then for every `t : ℝ≥0` with `t ≤ T`, `traderOptimalX hW p x₀ X₀ t`
has normal distribution `N(E[X_t], Var(X_t))` with
`E[X_t] = traderMeanX p x₀ t` and
`Var(X_t) = σ₀² exp(-(2 / c_α) ∫₀ᵗ η(s) ds) + σ² ∫₀ᵗ exp(-(2 / c_α) ∫_sᵗ η(u) du) ds`. -/
theorem hasLaw_traderOptimalX (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {p : TraderLQParams}
    (hα : 0 < p.cAlpha) (hX : 0 < p.cX) (hg : 0 ≤ p.cG) (hT : 0 ≤ p.T)
    {x₀ : ℝ} {σ₀Sq : ℝ≥0} {X₀ : Ω → ℝ}
    (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_law : HasLaw X₀ (gaussianReal x₀ σ₀Sq) P)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ p.T) :
    HasLaw (traderOptimalX hW p x₀ X₀ t)
      (gaussianReal (traderMeanX p x₀ (t : ℝ))
        (NNReal.mk
          ((σ₀Sq : ℝ) * Real.exp (-(2 / p.cAlpha) * ∫ s in (0 : ℝ)..(t : ℝ), traderEta p s) +
            p.σ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (-(2 / p.cAlpha) * ∫ u in s..(t : ℝ), traderEta p u))
          (add_nonneg (mul_nonneg σ₀Sq.coe_nonneg (Real.exp_pos _).le)
            (mul_nonneg (sq_nonneg _)
              (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ (Real.exp_pos _).le)))))
      P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let a : ℝ := traderMeanX p x₀ (t : ℝ) - traderPhi p (t : ℝ) * x₀
  let b : ℝ := traderPhi p (t : ℝ)
  let c : ℝ := p.σ * traderPhi p (t : ℝ)
  let A : Ω → ℝ := fun ω ↦ a + b * X₀ ω
  let B : Ω → ℝ := fun ω ↦ c * hW.itoIntegral (traderNoiseIntegrand p) t ω
  have hsplit : traderOptimalX hW p x₀ X₀ t = A + B := by
    ext ω
    rw [Pi.add_apply, traderOptimalX_eq_mean_add_centered hW hα hX hg hT x₀ X₀ t ω,
      traderClampTime_of_le ht, traderPhiClamped_def, traderClampTime_of_le ht]
    dsimp only [A, B, a, b, c]
    ring
  have hX₀_m : Measurable X₀ := hX₀.measurable.mono (ℱ.le 0) le_rfl
  have hA_law : HasLaw A (gaussianReal (a + b * x₀) (NNReal.mk (b ^ 2) (sq_nonneg b) * σ₀Sq)) P :=
    ⟨(measurable_const.add (measurable_const.mul hX₀_m)).aemeasurable,
      by
        have hcomp : A = (fun x ↦ a + b * x) ∘ X₀ := rfl
        rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX₀_law.aemeasurable,
          hX₀_law.map_eq, gaussianReal_map_const_add_const_mul]⟩
  have hI_law := hasLaw_itoIntegral_traderNoiseIntegrand hW hc hα hg hT ht
  have hB_law : HasLaw B
      (gaussianReal 0
        (NNReal.mk (c ^ 2) (sq_nonneg c) *
          NNReal.mk (∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2)
            (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _)))
      P := by
    simpa only [mul_zero, B] using gaussianReal_const_mul hI_law c
  have hAB_ind : IndepFun A B P :=
    (indepFun_itoIntegral_traderNoiseIntegrand_of_stronglyMeasurable_zero hW hc hα hg hT t
      hX₀).symm.comp (measurable_const.add (measurable_const.mul measurable_id))
      (measurable_const.mul measurable_id)
  have hsum_map := gaussianReal_add_gaussianReal_of_indepFun hAB_ind hA_law hB_law
  have hmean : (a + b * x₀) + 0 = traderMeanX p x₀ (t : ℝ) := by dsimp only [a, b]; ring
  have hphi_exp : traderPhi p (t : ℝ) =
      Real.exp (-(1 / p.cAlpha) * ∫ s in (0 : ℝ)..(t : ℝ), traderEta p s) := by
    have h1 := traderPhi_div_eq_exp_neg_integral hα hg hT t.coe_nonneg ht
    rwa [traderPhi_zero hα hg hT, div_one] at h1
  have hvar :
      NNReal.mk (b ^ 2) (sq_nonneg b) * σ₀Sq +
          NNReal.mk (c ^ 2) (sq_nonneg c) *
            NNReal.mk (∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2)
              (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ sq_nonneg _) =
        NNReal.mk
          ((σ₀Sq : ℝ) * Real.exp (-(2 / p.cAlpha) * ∫ s in (0 : ℝ)..(t : ℝ), traderEta p s) +
            p.σ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
              Real.exp (-(2 / p.cAlpha) * ∫ u in s..(t : ℝ), traderEta p u))
          (add_nonneg (mul_nonneg σ₀Sq.coe_nonneg (Real.exp_pos _).le)
            (mul_nonneg (sq_nonneg _)
              (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ (Real.exp_pos _).le))) := by
    apply NNReal.coe_injective
    have ht1 : b ^ 2 * (σ₀Sq : ℝ) =
        (σ₀Sq : ℝ) * Real.exp (-(2 / p.cAlpha) * ∫ s in (0 : ℝ)..(t : ℝ), traderEta p s) := by
      dsimp only [b]
      rw [hphi_exp, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_comm _ (σ₀Sq : ℝ)]
      congr 2; ring
    have ht2 : c ^ 2 * (∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2) =
        p.σ ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-(2 / p.cAlpha) * ∫ u in s..(t : ℝ), traderEta p u) := by
      dsimp only [c]
      rw [show (p.σ * traderPhi p (t : ℝ)) ^ 2 *
            (∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2) =
          p.σ ^ 2 * ((traderPhi p (t : ℝ)) ^ 2 *
            ∫ s in (0 : ℝ)..(t : ℝ), ((traderPhi p s)⁻¹) ^ 2) by ring,
        ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le t.coe_nonneg] at hs
      have hratio := traderPhi_div_eq_exp_neg_integral hα hg hT hs.2 ht
      rw [show (traderPhi p (t : ℝ)) ^ 2 * ((traderPhi p s)⁻¹) ^ 2 =
          (traderPhi p (t : ℝ) / traderPhi p s) ^ 2 by ring,
        hratio, ← Real.exp_nat_mul, Nat.cast_ofNat]
      congr 1; ring
    simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk] using congrArg₂ (· + ·) ht1 ht2
  rw [hsplit]
  refine ⟨hA_law.aemeasurable.add hB_law.aemeasurable, ?_⟩
  rwa [hmean, hvar] at hsum_map

end TraderGaussianLaw

section Witness

/-- **Non-degenerate `σ₀² > 0` Gaussian witness (`main.tex:578`, `main.tex:970-979`)**:
on the nontrivial product probability space `Ω := ℝ × MultiWienerSpace Unit` equipped with
`P := (gaussianReal 1 (1 / 4 : ℝ≥0)).prod (multiWienerMeasure Unit)` and initial-product
filtration `ℱ t := MeasurableSpace.prod inferInstance (multiWienerFiltration Unit t)`,
`W t ω := multiWienerCoord () t ω.2` is a path-continuous filtered pre-Brownian motion,
`X₀ ω := ω.1` is `ℱ 0`-measurable with `X₀ ~ N(1, 1/4)` (`σ₀ = 0.5`, `Var[X₀; P] > 0`), and at
`p = benchmarkTraderLQParams` and terminal horizon `t = 1`, `traderOptimalX hW p 1 X₀ 1` has
strictly positive variance and exact Gaussian law `N(traderMeanX p 1 1, Var(X_1))`. -/
theorem traderGaussian_nondegenerate_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (X₀ : Ω → ℝ),
      Nontrivial Ω ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      StronglyMeasurable[ℱ 0] X₀ ∧
      HasLaw X₀ (gaussianReal 1 (1 / 4 : ℝ≥0)) P ∧
      0 < variance X₀ P ∧
      0 < variance (traderOptimalX hW benchmarkTraderLQParams 1 X₀ 1) P ∧
      HasLaw (traderOptimalX hW benchmarkTraderLQParams 1 X₀ 1)
        (gaussianReal (traderMeanX benchmarkTraderLQParams 1 1)
          (NNReal.mk
            ((1 / 4 : ℝ) * Real.exp (-(2 / benchmarkTraderLQParams.cAlpha) *
                ∫ s in (0 : ℝ)..(1 : ℝ), traderEta benchmarkTraderLQParams s) +
              benchmarkTraderLQParams.σ ^ 2 * ∫ s in (0 : ℝ)..(1 : ℝ),
                Real.exp (-(2 / benchmarkTraderLQParams.cAlpha) *
                  ∫ u in s..(1 : ℝ), traderEta benchmarkTraderLQParams u))
            (add_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
              (mul_nonneg (sq_nonneg _)
                (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le)))))
        P := by
  let Ω := ℝ × MultiWienerSpace Unit
  let μ₀ : Measure ℝ := gaussianReal 1 (1 / 4 : ℝ≥0)
  let P : Measure Ω := μ₀.prod (multiWienerMeasure Unit)
  let ℱ₀ := multiWienerFiltration Unit
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    { seq := fun t ↦ MeasurableSpace.prod inferInstance (ℱ₀ t)
      mono' := fun _ _ hst ↦ MeasurableSpace.prod_mono le_rfl (ℱ₀.mono hst)
      le' := fun t ↦ MeasurableSpace.prod_mono le_rfl (ℱ₀.le t) }
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ multiWienerCoord (κ := Unit) () t ω.2
  have hadapt : Adapted ℱ W := fun t ↦ by
    have hm : Measurable[ℱ t, ℱ₀ t] (Prod.snd : Ω → MultiWienerSpace Unit) :=
      @measurable_snd ℝ (MultiWienerSpace Unit) inferInstance (ℱ₀ t)
    exact (adapted_multiWienerCoord (κ := Unit) () t).comp hm
  have h0 : ∀ᵐ ω ∂P, W 0 ω = 0 := .of_forall fun ω ↦ multiWienerCoord_zero () ω.2
  have hlaw : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (W t - W s) (gaussianReal 0 (t - s)) P :=
    fun s t hst ↦ (hasLaw_sub_multiWienerCoord (κ := Unit) () hst).fun_comp
      measurePreserving_snd.hasLaw
  have hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (W t - W s) inferInstance) (ℱ s) P := by
    intro s t hst
    have hm : MeasurableSpace.comap
        (multiWienerCoord (κ := Unit) () t - multiWienerCoord (κ := Unit) () s) inferInstance ≤
        (inferInstance : MeasurableSpace (MultiWienerSpace Unit)) :=
      (((adapted_multiWienerCoord (κ := Unit) () t).mono (ℱ₀.le t) le_rfl).sub
        ((adapted_multiWienerCoord (κ := Unit) () s).mono (ℱ₀.le s) le_rfl)).comap_le
    let S₁ : Set (Set Ω) :=
      {E | MeasurableSet[(MeasurableSpace.comap
        (multiWienerCoord (κ := Unit) () t - multiWienerCoord (κ := Unit) () s) inferInstance).comap
        (Prod.snd : Ω → MultiWienerSpace Unit)] E}
    let S₂ : Set (Set Ω) :=
      {E | ∃ A₀ B, MeasurableSet A₀ ∧ MeasurableSet[ℱ₀ s] B ∧ E = A₀ ×ˢ B}
    have hcomap : MeasurableSpace.comap (W t - W s) inferInstance =
        (MeasurableSpace.comap
          (multiWienerCoord (κ := Unit) () t - multiWienerCoord (κ := Unit) () s)
          inferInstance).comap (Prod.snd : Ω → MultiWienerSpace Unit) := by
      rw [MeasurableSpace.comap_comp]; rfl
    have hm₁ : (MeasurableSpace.comap
        (multiWienerCoord (κ := Unit) () t - multiWienerCoord (κ := Unit) () s) inferInstance).comap
        (Prod.snd : Ω → MultiWienerSpace Unit) ≤ (inferInstance : MeasurableSpace Ω) :=
      (MeasurableSpace.comap_mono hm).trans
        (measurable_snd : Measurable (Prod.snd : Ω → MultiWienerSpace Unit)).comap_le
    have hpi₁ : IsPiSystem S₁ := fun A hA B hB _ ↦
      @MeasurableSet.inter _ ((MeasurableSpace.comap
        (multiWienerCoord (κ := Unit) () t - multiWienerCoord (κ := Unit) () s) inferInstance).comap
        Prod.snd) _ _ hA hB
    have hpi₂ : IsPiSystem S₂ := by
      rintro _ ⟨A₀, B₀, hA₀, hB₀, rfl⟩ _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _
      refine ⟨A₀ ∩ A₁, B₀ ∩ B₁, hA₀.inter hA₁,
        (@MeasurableSet.inter _ (ℱ₀ s) _ _ hB₀ hB₁), ?_⟩
      rw [Set.prod_inter_prod]
    have hgen₁ : (MeasurableSpace.comap
        (multiWienerCoord (κ := Unit) () t - multiWienerCoord (κ := Unit) () s) inferInstance).comap
        (Prod.snd : Ω → MultiWienerSpace Unit) = MeasurableSpace.generateFrom S₁ :=
      (@MeasurableSpace.generateFrom_measurableSet Ω ((MeasurableSpace.comap
        (multiWienerCoord (κ := Unit) () t - multiWienerCoord (κ := Unit) () s) inferInstance).comap
        Prod.snd)).symm
    have hgen₂ : ℱ s = MeasurableSpace.generateFrom S₂ := by
      change MeasurableSpace.prod inferInstance (ℱ₀ s) = MeasurableSpace.generateFrom S₂
      have hgp := @generateFrom_prod ℝ (MultiWienerSpace Unit) inferInstance (ℱ₀ s)
      refine hgp.symm.trans ?_
      congr 1; ext E
      simp only [S₂, Set.mem_image2, Set.mem_ofPred_eq]
      exact ⟨fun ⟨A₀, hA₀, B, hB, hE⟩ ↦ ⟨A₀, B, hA₀, hB, hE.symm⟩,
        fun ⟨A₀, B, hA₀, hB, hE⟩ ↦ ⟨A₀, hA₀, B, hB, hE.symm⟩⟩
    rw [hcomap]
    refine IndepSets.indep hm₁ (ℱ.le s) hpi₁ hpi₂ hgen₁ hgen₂ ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨C, hC, rfl⟩ ⟨A₀, B, hA₀, hB, rfl⟩
    have hpre : (Prod.snd ⁻¹' C) ∩ (A₀ ×ˢ B) = A₀ ×ˢ (C ∩ B) := by
      ext ⟨ω₀, ω⟩; simp [Set.mem_prod, and_left_comm]
    have hfst : Prod.snd ⁻¹' C = (Set.univ : Set ℝ) ×ˢ C := by
      ext ⟨ω₀, ω⟩; simp
    have hC_m : MeasurableSet C := hm _ hC
    have hB_m : MeasurableSet B := (ℱ₀.le s) _ hB
    rw [hpre, hfst, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    have hCB : multiWienerMeasure Unit (C ∩ B) =
        multiWienerMeasure Unit C * multiWienerMeasure Unit B :=
      (Indep_iff _ _ _).mp ((isFilteredPreBrownianReal_multiWienerCoord ()).indep_sub hst)
        C B hC hB
    rw [hCB, measure_univ, one_mul]; ring
  have hW : IsFilteredPreBrownianReal ℱ W P := hadapt.isFilteredPreBrownianReal h0 hlaw hindep
  have hcW : ∀ ω : Ω, Continuous (fun t ↦ W t ω) := fun ω ↦ continuous_multiWienerCoord () ω.2
  let X₀ : Ω → ℝ := fun ω ↦ ω.1
  have hnt : Nontrivial Ω :=
    ⟨(0, fun _ _ ↦ 0), (1, fun _ _ ↦ 0), fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩
  have hm_fst : Measurable[ℱ 0, inferInstance] X₀ :=
    @measurable_fst ℝ (MultiWienerSpace Unit) inferInstance (ℱ₀ 0)
  have hX₀ : StronglyMeasurable[ℱ 0] X₀ := stronglyMeasurable_id.comp_measurable hm_fst
  have hX₀_law : HasLaw X₀ μ₀ P := measurePreserving_fst.hasLaw
  have hvar_X₀ : 0 < variance X₀ P := by
    rw [hX₀_law.variance_eq, variance_id_gaussianReal]
    norm_num
  obtain ⟨hα, hX, hg, hT, -, -, -⟩ := benchmarkTraderLQParams_pos
  have ht1 : ((1 : ℝ≥0) : ℝ) ≤ benchmarkTraderLQParams.T := by
    rw [benchmarkTraderLQParams_def]; norm_num
  have hXt_law := hasLaw_traderOptimalX hW (.of_forall hcW) hα hX hg hT hX₀ hX₀_law ht1
  have hvar_Xt : 0 < variance (traderOptimalX hW benchmarkTraderLQParams 1 X₀ 1) P := by
    rw [hXt_law.variance_eq, variance_id_gaussianReal, NNReal.coe_mk]
    refine add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (Real.exp_pos _)) ?_
    exact mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le)
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, X₀,
    hnt, hcW, hX₀, hX₀_law, hvar_X₀, hvar_Xt, ?_⟩
  simpa only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat] using hXt_law

end Witness

end Papers.arxiv_2205_02330

end
end
