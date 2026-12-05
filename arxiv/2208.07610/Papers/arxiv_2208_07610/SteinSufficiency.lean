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

public import Papers.arxiv_2208_07610.MainTheorem
public import Papers.arxiv_2208_07610.SequentialAndCounterexample

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Moments.Basic
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Locally Compact Stein Sufficiency, Corollary 5.3, and the Noncompact `ScaleGroup` t-Test

This module formalizes Section 5 (Theorem 5.1 `theo:stein_invariantly_sufficient`, Proposition 5.2
`prop:max_inv_suff_kl_equivalence`, Corollary 5.3 `cor:e-statistic-sufficiency`, and the continuing
Gaussian t-test example `ex:t-test`) of Pérez-Ortiz, Lardy, de Heide, and Grünwald
(`arXiv:2208.07610`) in full locally compact Polish generality without `[Fintype G]` and without
any callback hypotheses (`hwijs`, `hfactor_mS`, `hf_comp`, `hf_meas`):

1. **Measurable descent and locally-compact Wijsman Radon–Nikodym theorem**:
   - `exists_measurable_descend_maxInv`: any measurable `G`-invariant function `φ : X → Z` factors
     measurably through any measurable maximal invariant `mX : X → YX` into a `StandardBorelSpace`,
     via `bondarEquiv` and Lusin–Suslin (`MeasurableEmbedding`).
   - `wijsman_rnDeriv_ae_eq_locallyCompact` (and `wijsman_rnDeriv_ae_eq_of_relLeftInvariant`):
     derives the Wijsman Radon–Nikodym identity for `((P θ₁).map mX).rnDeriv ((P θ₀).map mX)` from
     `bondarEquiv`, `exists_prod_factorization_of_smulInvariantMeasure`, `map_snd_withDensity_prod`,
     and `wijsman_representation`.
2. **Locally-compact Stein sufficiency, KL equivalence, and Corollary 5.3**:
   - `stein_invariantly_sufficient_locallyCompact` (`theo:stein_invariantly_sufficient`): discharges
     measurable factorization, Wijsman representation, and `mS`-descent directly.
   - `maxInv_suff_klDiv_eq_locallyCompact` (`prop:max_inv_suff_kl_equivalence`): KL equivalence
     between `mX` and `mS ∘ s`.
   - `maxInv_suff_rnDeriv_ae_eq_locallyCompact` & `eStatistic_sufficiency_locallyCompact`
     (`cor:e-statistic-sufficiency`): a.e. equality of maximal-invariant likelihood ratios and full
     GROW + REGROW optimality (`IsGrowEStatistic`, `IsRelGrowEStatistic`, and exact `growObjective`)
     of the invariantly sufficient statistic's likelihood ratio under `cor:main_corollary`.
3. **Non-finite intended-domain witness (`Example [continues=ex:t-test]`)**:
   - `scaleTTest_steinSufficiency_grow_regrow`: instantiates all locally-compact Stein sufficiency
     theorems on the noncompact group `ScaleGroup = (ℝ⁺, ·)` with sufficient statistic
     `s(x) = (sampleMean x, √(sampleSumSqDev x / 2))` on `ℝ × ScaleGroup` and maximal invariant
     `mS (μ̂, σ̂) = μ̂ / σ̂` (the Gaussian t-statistic `tTestStatistic`), proving that the
     t-statistic likelihood ratio is GROW and REGROW with strictly positive growth rate.

All proofs use standard Lean axioms only.

## Main declarations

- `Papers.«arxiv-2208.07610».exists_measurable_descend_maxInv`
- `Papers.«arxiv-2208.07610».wijsman_rnDeriv_ae_eq_locallyCompact`
- `Papers.«arxiv-2208.07610».wijsman_rnDeriv_ae_eq_of_relLeftInvariant`
- `Papers.«arxiv-2208.07610».stein_invariantly_sufficient_locallyCompact`
- `Papers.«arxiv-2208.07610».maxInv_suff_klDiv_eq_locallyCompact`
- `Papers.«arxiv-2208.07610».maxInv_suff_rnDeriv_ae_eq_locallyCompact`
- `Papers.«arxiv-2208.07610».eStatistic_sufficiency_locallyCompact`
- `Papers.«arxiv-2208.07610».TTestSuffSpace`
- `Papers.«arxiv-2208.07610».tTestSuffStatistic`
- `Papers.«arxiv-2208.07610».tTestSuffGaussian`
- `Papers.«arxiv-2208.07610».scaleTTest_steinSufficiency_grow_regrow`

## Source correspondence

From `HaarPaper.tex` (`arXiv:2208.07610`, lines 1234–1297):
- `\label{eq:papi_wijsman}`: `wijsman_rnDeriv_ae_eq_locallyCompact`,
  `wijsman_rnDeriv_ae_eq_of_relLeftInvariant`.
- `\label{theo:stein_invariantly_sufficient}`: `stein_invariantly_sufficient_locallyCompact`.
- `\label{prop:max_inv_suff_kl_equivalence}`: `maxInv_suff_klDiv_eq_locallyCompact`.
- `\label{cor:e-statistic-sufficiency}`: `maxInv_suff_rnDeriv_ae_eq_locallyCompact`,
  `eStatistic_sufficiency_locallyCompact`.
- `Example [continues=ex:t-test]`: `TTestSuffSpace`, `tTestSuffStatistic`, `tTestSuffGaussian`,
  `scaleTTest_steinSufficiency_grow_regrow`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti Topology
open scoped ENNReal NNReal Pointwise MeasureTheory ProbabilityTheory Papers.arxiv_2208_07610

namespace Papers.arxiv_2208_07610

/-! ### 1. Measurable descent and locally-compact Wijsman Radon–Nikodym theorem -/

section LocallyCompactWijsman

private lemma map_withDensity_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) (e : α ≃ᵐ β) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    lintegral_map ((hf.comp e.symm.measurable).indicator hs) e.measurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ s
  · simp [hx]
  · simp [hx]

private lemma rnDeriv_withDensity_div_ae' {α : Type*} [MeasurableSpace α]
    {β : Measure α} [SigmaFinite β] {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (β.withDensity f)] [IsFiniteMeasure (β.withDensity g)] :
    (β.withDensity f).rnDeriv (β.withDensity g) =ᵐ[β.withDensity g] fun x ↦ f x / g x := by
  have h1 : β.withDensity f ≪ β := withDensity_absolutelyContinuous β f
  have h2 : β.withDensity g ≪ β := withDensity_absolutelyContinuous β g
  filter_upwards [Measure.rnDeriv_eq_div h1 h2, h2 (Measure.rnDeriv_withDensity β hf),
    h2 (Measure.rnDeriv_withDensity β hg)] with x hx hfx hgx
  rw [hx, hfx, hgx]

/-- **Measurable descent through a maximal invariant into a standard Borel space**:
for a free proper action of a Polish group `G` on a locally compact Polish space `X`, any
measurable `G`-invariant function `φ : X → Z` (with `[Nonempty Z]`) factors measurably through
any measurable maximal invariant `mX : X → YX` valued in a `StandardBorelSpace YX`. -/
theorem exists_measurable_descend_maxInv {G X YX Z : Type*} [Group G] [TopologicalSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X)
    [MeasurableSpace YX] [StandardBorelSpace YX]
    {mX : X → YX} (hmX_meas : Measurable mX) (hmX_max : IsMaximalInvariant G mX)
    [MeasurableSpace Z] [Nonempty Z]
    {φ : X → Z} (hφ_meas : Measurable φ) (hφ_inv : ∀ (g : G) (x : X), φ (g • x) = φ x) :
    ∃ f : YX → Z, Measurable f ∧ ∀ x : X, f (mX x) = φ x := by
  classical
  let Q := MulAction.orbitRel.Quotient G X
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  have _ : PolishSpace Q := orbitQuotientPolishSpace (G := G) (X := X)
  have _ : StandardBorelSpace Q := orbitQuotientStandardBorelSpace (G := G) (X := X)
  let e : X ≃ᵐ G × Q := bondarEquiv hfree
  have he_snd : ∀ x : X, (e x).2 = Quotient.mk (MulAction.orbitRel G X) x := bondarEquiv_snd hfree
  let σ : Q → X := fun q ↦ e.symm (1, q)
  have hσ_meas : Measurable σ := e.symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hsec : ∀ q : Q, Quotient.mk (MulAction.orbitRel G X) (σ q) = q := fun q ↦ by
    have h1 := he_snd (σ q)
    rw [show e (σ q) = (1, q) from e.apply_symm_apply (1, q)] at h1
    exact h1.symm
  let ι : Q → YX := fun q ↦ mX (σ q)
  have hι_meas : Measurable ι := hmX_meas.comp hσ_meas
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ h
    obtain ⟨g, hg⟩ := hmX_max.2 (σ q₁) (σ q₂) h
    have hmk := congrArg (Quotient.mk (MulAction.orbitRel G X)) hg
    have hq : Quotient.mk (MulAction.orbitRel G X) (g • σ q₁) =
        Quotient.mk (MulAction.orbitRel G X) (σ q₁) :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    rw [hq, hsec, hsec] at hmk
    exact hmk
  have hι_emb : MeasurableEmbedding ι := hι_meas.measurableEmbedding hι_inj
  have hι_comp : ∀ x : X, ι (e x).2 = mX x := fun x ↦ by
    have hrel : MulAction.orbitRel G X (σ (e x).2) x :=
      Quotient.exact ((hsec (e x).2).trans (he_snd x))
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hrel
    dsimp only [ι]
    rw [← hg, hmX_max.1 g x]
  let ψQ : Q → Z := fun q ↦ φ (σ q)
  have hψQ_meas : Measurable ψQ := hφ_meas.comp hσ_meas
  have hψQ_comp : ∀ x : X, ψQ (e x).2 = φ x := fun x ↦ by
    have hrel : MulAction.orbitRel G X (σ (e x).2) x :=
      Quotient.exact ((hsec (e x).2).trans (he_snd x))
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hrel
    dsimp only [ψQ]
    rw [← hg, hφ_inv g x]
  let z₀ : Z := Classical.arbitrary Z
  let f : YX → Z := fun y ↦ if hy : y ∈ Set.range ι then ψQ hy.choose else z₀
  have hf_ι : ∀ q : Q, f (ι q) = ψQ q := fun q ↦ by
    dsimp only [f]
    split_ifs with h
    · exact congrArg ψQ (hι_inj h.choose_spec)
    · exact absurd ⟨q, rfl⟩ h
  have hf_meas : Measurable f := fun B hB ↦ by
    by_cases hz : z₀ ∈ B
    · have hpre : f ⁻¹' B = (ι '' (ψQ ⁻¹' B)) ∪ (Set.range ι)ᶜ := by
        ext y; simp only [mem_preimage, mem_union, mem_image, mem_compl_iff]
        by_cases hy : y ∈ Set.range ι
        · obtain ⟨q, rfl⟩ := hy; rw [hf_ι q]
          exact ⟨fun hqB ↦ Or.inl ⟨q, hqB, rfl⟩,
            fun h ↦ h.elim (fun ⟨q', hq'B, hqq⟩ ↦ hι_inj hqq ▸ hq'B) fun hnr ↦ (hnr ⟨q, rfl⟩).elim⟩
        · have hfy : f y = z₀ := dite_eq_right_iff.mpr fun h ↦ absurd h hy
          rw [hfy]; exact ⟨fun _ ↦ Or.inr hy, fun _ ↦ hz⟩
      rw [hpre]
      exact (hι_emb.measurableSet_image' (hψQ_meas hB)).union hι_emb.measurableSet_range.compl
    · have hpre : f ⁻¹' B = ι '' (ψQ ⁻¹' B) := by
        ext y; simp only [mem_preimage, mem_image]
        by_cases hy : y ∈ Set.range ι
        · obtain ⟨q, rfl⟩ := hy; rw [hf_ι q]
          exact ⟨fun hqB ↦ ⟨q, hqB, rfl⟩, fun ⟨q', hq'B, hqq⟩ ↦ hι_inj hqq ▸ hq'B⟩
        · have hfy : f y = z₀ := dite_eq_right_iff.mpr fun h ↦ absurd h hy
          rw [hfy]; exact ⟨fun h ↦ (hz h).elim, fun ⟨q, _, hq⟩ ↦ (hy ⟨q, hq⟩).elim⟩
      rw [hpre]; exact hι_emb.measurableSet_image' (hψQ_meas hB)
  exact ⟨f, hf_meas, fun x ↦ by rw [← hι_comp x, hf_ι (e x).2, hψQ_comp x]⟩

/-- **Locally-compact Wijsman Radon–Nikodym theorem (`eq:papi_wijsman`)**:
for a free proper action of a locally compact Polish group `G` on a locally compact Polish
space `X`, a σ-finite left-invariant dominating measure `ν`, a measurable maximal invariant
`mX : X → YX` valued in a `StandardBorelSpace YX`, and densities `P θ = ν.withDensity (p θ)`
satisfying `p (u • θ) x = p θ (u⁻¹ • x)`, the maximal-invariant Radon–Nikodym derivative satisfies
`((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x) =ᵐ[P θ₀] (∫⁻ u, p (u • θ₁) x ∂lam.inv) /
(∫⁻ u, p (u • θ₀) x ∂lam.inv)`. -/
theorem wijsman_rnDeriv_ae_eq_locallyCompact {G Θ X YX : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X)
    [MeasurableSpace YX] [StandardBorelSpace YX]
    {mX : X → YX} (hmX_meas : Measurable mX) (hmX_max : IsMaximalInvariant G mX)
    (lam : Measure G) [lam.IsHaarMeasure] [lam.InnerRegular]
    {ν : Measure X} [SigmaFinite ν] [SMulInvariantMeasure G X ν]
    [MulAction G Θ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = ν.withDensity (p θ))
    (hp_shift : ∀ (u : G) (θ : Θ) (x : X), p (u • θ) x = p θ (u⁻¹ • x))
    (θ₁ θ₀ : Θ) :
    (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
      fun x ↦ (∫⁻ u, p (u • θ₁) x ∂lam.inv) / (∫⁻ u, p (u • θ₀) x ∂lam.inv) := by
  let Q := MulAction.orbitRel.Quotient G X
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  have _ : PolishSpace Q := orbitQuotientPolishSpace (G := G) (X := X)
  have _ : StandardBorelSpace Q := orbitQuotientStandardBorelSpace (G := G) (X := X)
  let e : X ≃ᵐ G × Q := bondarEquiv hfree
  have he_smul : ∀ (g : G) (x : X), e (g • x) = (g * (e x).1, (e x).2) := bondarEquiv_smul hfree
  have he_snd : ∀ x : X, (e x).2 = Quotient.mk (MulAction.orbitRel G X) x := bondarEquiv_snd hfree
  let φ : Q → YX := fun q ↦ mX (e.symm (1, q))
  have hφ_meas : Measurable φ :=
    hmX_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hsec : ∀ q : Q, Quotient.mk (MulAction.orbitRel G X) (e.symm (1, q)) = q := fun q ↦ by
    have h1 := he_snd (e.symm (1, q)); rw [e.apply_symm_apply] at h1; exact h1.symm
  have hφ_comp : ∀ x : X, φ (e x).2 = mX x := fun x ↦ by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (a := e.symm (1, (e x).2))
      (b := x) ((hsec (e x).2).trans (he_snd x)))
    dsimp only [φ]; rw [← hg, hmX_max.1 g x]
  have hφ_emb : MeasurableEmbedding φ := hφ_meas.measurableEmbedding fun q₁ q₂ h ↦ by
    obtain ⟨g, hg⟩ := hmX_max.2 _ _ h
    have hmk := congrArg (Quotient.mk (MulAction.orbitRel G X)) hg
    have hq : Quotient.mk (MulAction.orbitRel G X) (g • e.symm (1, q₁)) =
        Quotient.mk (MulAction.orbitRel G X) (e.symm (1, q₁)) :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    rw [hq, hsec, hsec] at hmk; exact hmk
  let νGQ : Measure (G × Q) := ν.map e
  have _ : SigmaFinite νGQ := e.sigmaFinite_map
  have _ : SMulInvariantMeasure G (G × Q) νGQ := ⟨fun g s hs ↦ by
    rw [Measure.map_apply e.measurable (hs.preimage (measurable_const_smul g)),
      Measure.map_apply e.measurable hs,
      show e ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (e ⁻¹' s) by
        ext x; simp only [mem_preimage, prodLeft_smul_def, ← he_smul g x]]
    exact SMulInvariantMeasure.measure_preimage_smul g (e.measurable hs)⟩
  obtain ⟨β, hβ_sf, hνGQ_eq⟩ := exists_prod_factorization_of_smulInvariantMeasure lam νGQ
  have hmap_snd : ∀ θ : Θ,
      (P θ).map (Prod.snd ∘ e) = β.withDensity (marginalDensity lam (p θ ∘ e.symm)) := fun θ ↦ by
    have hPe : (P θ).map e = (lam.prod β).withDensity (p θ ∘ e.symm) := by
      rw [hP_dens θ, map_withDensity_measurableEquiv ν (hp_meas θ) e,
        show ν.map e = νGQ from rfl, hνGQ_eq]
    rw [← Measure.map_map measurable_snd e.measurable, hPe]
    have hm1 := map_snd_withDensity_prod lam β ((hp_meas θ).comp e.symm.measurable) (1 : G)
    simpa only [inv_one, one_mul, Prod.mk.eta, Function.comp_def] using hm1
  have hmap_mX : ∀ θ : Θ,
      (P θ).map mX = (β.withDensity (marginalDensity lam (p θ ∘ e.symm))).map φ := fun θ ↦ by
    rw [← hmap_snd θ, Measure.map_map hφ_meas (measurable_snd.comp e.measurable)]
    congr 1; funext x; exact (hφ_comp x).symm
  let μ₁ : Measure Q := β.withDensity (marginalDensity lam (p θ₁ ∘ e.symm))
  let μ₀ : Measure Q := β.withDensity (marginalDensity lam (p θ₀ ∘ e.symm))
  have _ : IsProbabilityMeasure μ₁ := ⟨by
    rw [show μ₁ = (P θ₁).map (Prod.snd ∘ e) from (hmap_snd θ₁).symm,
      Measure.map_apply (measurable_snd.comp e.measurable) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have _ : IsProbabilityMeasure μ₀ := ⟨by
    rw [show μ₀ = (P θ₀).map (Prod.snd ∘ e) from (hmap_snd θ₀).symm,
      Measure.map_apply (measurable_snd.comp e.measurable) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hr_q : (fun q ↦ (μ₁.map φ).rnDeriv (μ₀.map φ) (φ q)) =ᵐ[μ₀]
      fun q ↦ marginalDensity lam (p θ₁ ∘ e.symm) q /
        marginalDensity lam (p θ₀ ∘ e.symm) q := by
    have hdiv := rnDeriv_withDensity_div_ae' (β := β)
      (measurable_marginalDensity lam ((hp_meas θ₁).comp e.symm.measurable))
      (measurable_marginalDensity lam ((hp_meas θ₀).comp e.symm.measurable))
    exact (hφ_emb.rnDeriv_map μ₁ μ₀).trans hdiv
  have hmeas_lhs : Measurable (fun q : Q ↦ (μ₁.map φ).rnDeriv (μ₀.map φ) (φ q)) :=
    (Measure.measurable_rnDeriv _ _).comp hφ_meas
  have hmeas_rhs : Measurable (fun q : Q ↦
      marginalDensity lam (p θ₁ ∘ e.symm) q / marginalDensity lam (p θ₀ ∘ e.symm) q) :=
    (measurable_marginalDensity lam ((hp_meas θ₁).comp e.symm.measurable)).div
      (measurable_marginalDensity lam ((hp_meas θ₀).comp e.symm.measurable))
  have hr_q' : ∀ᵐ q ∂(P θ₀).map (Prod.snd ∘ e),
      (μ₁.map φ).rnDeriv (μ₀.map φ) (φ q) =
        marginalDensity lam (p θ₁ ∘ e.symm) q / marginalDensity lam (p θ₀ ∘ e.symm) q := by
    rw [hmap_snd θ₀]; exact hr_q
  have hr_x : ∀ᵐ x ∂P θ₀,
      (μ₁.map φ).rnDeriv (μ₀.map φ) (φ (e x).2) =
        marginalDensity lam (p θ₁ ∘ e.symm) (e x).2 /
          marginalDensity lam (p θ₀ ∘ e.symm) (e x).2 :=
    (ae_map_iff (measurable_snd.comp e.measurable).aemeasurable
      (measurableSet_eq_fun hmeas_lhs hmeas_rhs)).mp hr_q'
  filter_upwards [hr_x] with x hx
  rw [hmap_mX θ₁, hmap_mX θ₀, ← hφ_comp x, hx]
  have hw := wijsman_representation e he_smul lam (hp_meas θ₀) (hp_meas θ₁) x
  have h1 : (∫⁻ u, p (u • θ₁) x ∂lam.inv) = ∫⁻ u, p θ₁ (u⁻¹ • x) ∂lam.inv :=
    lintegral_congr fun u ↦ hp_shift u θ₁ x
  have h0 : (∫⁻ u, p (u • θ₀) x ∂lam.inv) = ∫⁻ u, p θ₀ (u⁻¹ • x) ∂lam.inv :=
    lintegral_congr fun u ↦ hp_shift u θ₀ x
  rw [h1, h0, hw]

/-- **Locally-compact Wijsman Radon–Nikodym theorem under a relatively left-invariant base measure
(`rem:dominated_models_left_invariant`, `eq:papi_wijsman`)**:
when `μ` is relatively left-invariant with measurable multiplier `χ : G →* ℝ≥0` and
`P θ = μ.withDensity (q θ)` satisfies `q (u • θ) x = (χ u)⁻¹ * q θ (u⁻¹ • x)`, Bourbaki reduction
yields the Wijsman Radon–Nikodym formula directly in terms of `q` and `χ`. -/
theorem wijsman_rnDeriv_ae_eq_of_relLeftInvariant {G Θ X YX : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfree : IsFreeAction G X)
    [MeasurableSpace YX] [StandardBorelSpace YX]
    {mX : X → YX} (hmX_meas : Measurable mX) (hmX_max : IsMaximalInvariant G mX)
    (lam : Measure G) [lam.IsHaarMeasure] [lam.InnerRegular]
    {μ : Measure X} [SigmaFinite μ] {χ : G →* ℝ≥0} (hχ : Measurable χ)
    (hμ : IsRelativelyLeftInvariantMeasure G μ χ)
    [MulAction G Θ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {q : Θ → X → ℝ≥0∞} (hq_meas : ∀ θ, Measurable (q θ))
    (hP_dens : ∀ θ, P θ = μ.withDensity (q θ))
    (hq_shift : ∀ (u : G) (θ : Θ) (x : X), q (u • θ) x = ((χ u : ℝ≥0∞))⁻¹ * q θ (u⁻¹ • x))
    (θ₁ θ₀ : Θ) :
    (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
      fun x ↦ (∫⁻ u, q (u • θ₁) x ∂lam.inv) / (∫⁻ u, q (u • θ₀) x ∂lam.inv) := by
  let Q := MulAction.orbitRel.Quotient G X
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  let e : X ≃ᵐ G × Q := bondarEquiv hfree
  have he_smul := bondarEquiv_smul hfree
  let ν : Measure X := bourbakiLeftInvariantMeasure e μ χ
  have _ : SMulInvariantMeasure G X ν :=
    smulInvariantMeasure_bourbakiLeftInvariantMeasure e he_smul μ hχ hμ
  let φ : X → ℝ≥0∞ := fun x ↦ (bourbakiMultiplier e χ x : ℝ≥0∞)
  have hφ_meas : Measurable φ :=
    measurable_coe_nnreal_ennreal.comp (measurable_bourbakiMultiplier e hχ)
  let p : Θ → X → ℝ≥0∞ := fun θ x ↦ φ x * q θ x
  have hp_meas : ∀ θ, Measurable (p θ) := fun θ ↦ hφ_meas.mul (hq_meas θ)
  have hP_ν : ∀ θ, P θ = ν.withDensity (p θ) := fun θ ↦
    (hP_dens θ).trans (withDensity_bourbaki_eq e μ hχ (hq_meas θ)).symm
  have hp_shift : ∀ (u : G) (θ : Θ) (x : X), p (u • θ) x = p θ (u⁻¹ • x) := fun u θ x ↦ by
    dsimp only [p, φ]
    rw [hq_shift u θ x, bourbakiMultiplier_smul e he_smul χ u⁻¹ x, map_inv, ENNReal.coe_mul,
      ENNReal.coe_inv (multiplier_pos χ u).ne', ← mul_assoc,
      mul_comm (bourbakiMultiplier e χ x : ℝ≥0∞)]
  have hw := wijsman_rnDeriv_ae_eq_locallyCompact hfree hmX_meas hmX_max lam (ν := ν) hp_meas hP_ν
    hp_shift θ₁ θ₀
  filter_upwards [hw] with x hx
  rw [hx]
  have hφ0 : φ x ≠ 0 := multiplier_coe_ne_zero χ (e x).1
  have hφt : φ x ≠ ∞ := ENNReal.coe_ne_top
  have h1 : (∫⁻ u, p (u • θ₁) x ∂lam.inv) = φ x * ∫⁻ u, q (u • θ₁) x ∂lam.inv :=
    lintegral_const_mul' (φ x) (fun u ↦ q (u • θ₁) x) hφt
  have h0 : (∫⁻ u, p (u • θ₀) x ∂lam.inv) = φ x * ∫⁻ u, q (u • θ₀) x ∂lam.inv :=
    lintegral_const_mul' (φ x) (fun u ↦ q (u • θ₀) x) hφt
  rw [h1, h0, ENNReal.mul_div_mul_left _ _ hφ0 hφt]

end LocallyCompactWijsman

/-! ### 2. Locally-compact Stein sufficiency, KL equivalence, and Corollary 5.3 -/

section LocallyCompactStein

private lemma exists_measurable_descend_haarRatio {G Θ S YS : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace S] [LocallyCompactSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [MulAction G S] [ProperSMul G S] (hfreeS : IsFreeAction G S)
    [MeasurableSpace YS] [StandardBorelSpace YS]
    {mS : S → YS} (hmS_meas : Measurable mS) (hmS_max : IsMaximalInvariant G mS)
    (lam : Measure G) [lam.IsHaarMeasure] [lam.InnerRegular]
    [MulAction G Θ] {g : Θ → S → ℝ≥0∞} (hg_meas : ∀ θ, Measurable (g θ))
    (hg_shift : ∀ (u : G) (θ : Θ) (y : S), g (u • θ) y = g θ (u⁻¹ • y))
    (θ₁ θ₀ : Θ) :
    ∃ ψ : YS → ℝ≥0∞, Measurable ψ ∧
      ∀ y : S, ψ (mS y) = (∫⁻ u, g (u • θ₁) y ∂lam.inv) / (∫⁻ u, g (u • θ₀) y ∂lam.inv) := by
  let QS := MulAction.orbitRel.Quotient G S
  let _ : MeasurableSpace QS := borel QS
  have _ : BorelSpace QS := ⟨rfl⟩
  let eS : S ≃ᵐ G × QS := bondarEquiv hfreeS
  have heS_smul := bondarEquiv_smul hfreeS
  let r : S → ℝ≥0∞ := fun y ↦
    marginalDensity lam (g θ₁ ∘ eS.symm) (eS y).2 /
      marginalDensity lam (g θ₀ ∘ eS.symm) (eS y).2
  have hr_eq : ∀ y : S,
      (∫⁻ u, g (u • θ₁) y ∂lam.inv) / (∫⁻ u, g (u • θ₀) y ∂lam.inv) = r y := fun y ↦ by
    have h1 : (∫⁻ u, g (u • θ₁) y ∂lam.inv) = ∫⁻ u, g θ₁ (u⁻¹ • y) ∂lam.inv :=
      lintegral_congr fun u ↦ hg_shift u θ₁ y
    have h0 : (∫⁻ u, g (u • θ₀) y ∂lam.inv) = ∫⁻ u, g θ₀ (u⁻¹ • y) ∂lam.inv :=
      lintegral_congr fun u ↦ hg_shift u θ₀ y
    rw [h1, h0]
    exact wijsman_representation eS heS_smul lam (hg_meas θ₀) (hg_meas θ₁) y
  have hr_meas : Measurable r :=
    ((measurable_marginalDensity lam ((hg_meas θ₁).comp eS.symm.measurable)).comp
      (measurable_snd.comp eS.measurable)).div
    ((measurable_marginalDensity lam ((hg_meas θ₀).comp eS.symm.measurable)).comp
      (measurable_snd.comp eS.measurable))
  have hr_inv : ∀ (v : G) (y : S), r (v • y) = r y := fun v y ↦ by
    dsimp only [r]
    rw [heS_smul v y]
  obtain ⟨ψ, hψ_meas, hψ_eq⟩ :=
    exists_measurable_descend_maxInv hfreeS hmS_meas hmS_max hr_meas hr_inv
  exact ⟨ψ, hψ_meas, fun y ↦ (hψ_eq y).trans (hr_eq y).symm⟩

private lemma haar_innerRegular {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] :
    (Measure.haar : Measure G).InnerRegular :=
  inferInstance

/-- **C. Stein's Theorem (`theo:stein_invariantly_sufficient`, full locally compact generality)**:
Under Assumption 1 on `(G, X)` and `(G, S)` (locally compact Polish spaces with continuous free
proper `G`-actions, measurable maximal invariants `mX : X → YX` and `mS : S → YS` into standard
Borel spaces, measurable `G`-equivariant sufficient statistic `s : X → S`), a σ-finite
left-invariant dominating measure `ν`, and a Fisher–Neyman factorized invariant density family
`p θ x = g θ (s x) * h x`, there exists a measurable map `f : YX → YS` with `f (mX x) = mS (s x)`
that is likelihood-ratio sufficient for the maximal-invariant model `θ ↦ (P θ).map mX`. -/
theorem stein_invariantly_sufficient_locallyCompact {G Θ X S YX YS : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    [MulAction G X] [ProperSMul G X] (hfreeX : IsFreeAction G X)
    [TopologicalSpace S] [LocallyCompactSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [MulAction G S] [ProperSMul G S] (hfreeS : IsFreeAction G S)
    [MeasurableSpace YX] [StandardBorelSpace YX]
    [MeasurableSpace YS] [StandardBorelSpace YS]
    {mX : X → YX} (hmX_meas : Measurable mX) (hmX_max : IsMaximalInvariant G mX)
    {mS : S → YS} (hmS_meas : Measurable mS) (hmS_max : IsMaximalInvariant G mS)
    {s : X → S} (hs_meas : Measurable s) (hs_eqv : ∀ (u : G) (x : X), s (u • x) = u • s x)
    {ν : Measure X} [SigmaFinite ν] [SMulInvariantMeasure G X ν]
    [MulAction G Θ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    (h_ac : ∀ θ₁ θ₀, (P θ₁).map mX ≪ (P θ₀).map mX)
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = ν.withDensity (p θ))
    (hp_shift : ∀ (u : G) (θ : Θ) (x : X), p (u • θ) x = p θ (u⁻¹ • x))
    {g : Θ → S → ℝ≥0∞} (hg_meas : ∀ θ, Measurable (g θ))
    (hg_shift : ∀ (u : G) (θ : Θ) (y : S), g (u • θ) y = g θ (u⁻¹ • y))
    {h : X → ℝ≥0∞} (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞) :
    ∃ f : YX → YS, Measurable f ∧ (∀ x : X, f (mX x) = mS (s x)) ∧
      IsLikelihoodRatioSufficient (fun θ ↦ (P θ).map mX) f := by
  let lam : Measure G := Measure.haar
  have _ : lam.InnerRegular := haar_innerRegular
  have _ : Nonempty YS := ⟨mS (s (Classical.arbitrary X))⟩
  have hmSs_inv : ∀ (u : G) (x : X), mS (s (u • x)) = mS (s x) := fun u x ↦ by
    rw [hs_eqv u x, hmS_max.1 u (s x)]
  obtain ⟨f, hf_meas, hf_comp⟩ :=
    exists_measurable_descend_maxInv hfreeX hmX_meas hmX_max (hmS_meas.comp hs_meas) hmSs_inv
  have hwijs := wijsman_rnDeriv_ae_eq_locallyCompact hfreeX hmX_meas hmX_max lam hp_meas hP_dens
    hp_shift
  have hfactor := exists_measurable_descend_haarRatio hfreeS hmS_meas hmS_max lam hg_meas hg_shift
  exact ⟨f, hf_meas, hf_comp, stein_invariantly_sufficient hmX_meas h_ac hf_meas hf_comp hfact
    hh_pos hh_fin hwijs fun θ₁ θ₀ ↦
      let ⟨ψ, hψ, hψeq⟩ := hfactor θ₁ θ₀
      ⟨ψ, hψ, fun x ↦ hψeq (s x)⟩⟩

/-- **Proposition 5.2 (`prop:max_inv_suff_kl_equivalence`, full locally compact generality)**:
under the locally-compact Stein sufficiency hypotheses (no `[Fintype G]`, no callback hypotheses),
the KL divergence between the laws of the data maximal invariant `mX` equals the KL divergence
between the laws of the invariantly sufficient statistic `mS ∘ s`. -/
theorem maxInv_suff_klDiv_eq_locallyCompact {G Θ X S YX YS : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfreeX : IsFreeAction G X)
    [TopologicalSpace S] [LocallyCompactSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [MulAction G S] [ProperSMul G S] (hfreeS : IsFreeAction G S)
    [MeasurableSpace YX] [StandardBorelSpace YX]
    [MeasurableSpace YS] [StandardBorelSpace YS]
    {mX : X → YX} (hmX_meas : Measurable mX) (hmX_max : IsMaximalInvariant G mX)
    {mS : S → YS} (hmS_meas : Measurable mS) (hmS_max : IsMaximalInvariant G mS)
    {s : X → S} (hs_meas : Measurable s) (hs_eqv : ∀ (u : G) (x : X), s (u • x) = u • s x)
    {ν : Measure X} [SigmaFinite ν] [SMulInvariantMeasure G X ν]
    [MulAction G Θ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = ν.withDensity (p θ))
    (hp_shift : ∀ (u : G) (θ : Θ) (x : X), p (u • θ) x = p θ (u⁻¹ • x))
    {g : Θ → S → ℝ≥0∞} (hg_meas : ∀ θ, Measurable (g θ))
    (hg_shift : ∀ (u : G) (θ : Θ) (y : S), g (u • θ) y = g θ (u⁻¹ • y))
    {h : X → ℝ≥0∞} (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞)
    (h_ac : ∀ θ₁ θ₀, (P θ₁).map mX ≪ (P θ₀).map mX)
    (θ₁ θ₀ : Θ) :
    klDiv ((P θ₁).map mX) ((P θ₀).map mX) =
      klDiv ((P θ₁).map (mS ∘ s)) ((P θ₀).map (mS ∘ s)) := by
  have _ : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : P θ₀ univ = 1 := measure_univ
    simp [Set.univ_eq_empty_iff.mpr hne] at h1
  obtain ⟨f, hf_meas, hf_comp, hsuff⟩ := stein_invariantly_sufficient_locallyCompact hfreeX hfreeS
    hmX_meas hmX_max hmS_meas hmS_max hs_meas hs_eqv h_ac hp_meas hP_dens hp_shift hg_meas hg_shift
    hfact hh_pos hh_fin
  have hcomp_map : ∀ θ, ((P θ).map mX).map f = (P θ).map (mS ∘ s) := fun θ ↦ by
    rw [Measure.map_map hf_meas hmX_meas]
    congr 1; funext x; exact hf_comp x
  rw [← hcomp_map θ₁, ← hcomp_map θ₀]
  exact (hsuff.klDiv_map_eq hf_meas (h_ac θ₁ θ₀)).symm

/-- **Corollary 5.3, Part (a) (`cor:e-statistic-sufficiency`, full locally compact generality)**:
the likelihood ratio of the data maximal invariant `mX` and the likelihood ratio of the invariantly
sufficient statistic `mS ∘ s` agree `(P θ₀)`-almost everywhere. -/
theorem maxInv_suff_rnDeriv_ae_eq_locallyCompact {G Θ X S YX YS : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfreeX : IsFreeAction G X)
    [TopologicalSpace S] [LocallyCompactSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [MulAction G S] [ProperSMul G S] (hfreeS : IsFreeAction G S)
    [MeasurableSpace YX] [StandardBorelSpace YX]
    [MeasurableSpace YS] [StandardBorelSpace YS]
    {mX : X → YX} (hmX_meas : Measurable mX) (hmX_max : IsMaximalInvariant G mX)
    {mS : S → YS} (hmS_meas : Measurable mS) (hmS_max : IsMaximalInvariant G mS)
    {s : X → S} (hs_meas : Measurable s) (hs_eqv : ∀ (u : G) (x : X), s (u • x) = u • s x)
    {ν : Measure X} [SigmaFinite ν] [SMulInvariantMeasure G X ν]
    [MulAction G Θ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = ν.withDensity (p θ))
    (hp_shift : ∀ (u : G) (θ : Θ) (x : X), p (u • θ) x = p θ (u⁻¹ • x))
    {g : Θ → S → ℝ≥0∞} (hg_meas : ∀ θ, Measurable (g θ))
    (hg_shift : ∀ (u : G) (θ : Θ) (y : S), g (u • θ) y = g θ (u⁻¹ • y))
    {h : X → ℝ≥0∞} (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞)
    (h_ac : ∀ θ₁ θ₀, (P θ₁).map mX ≪ (P θ₀).map mX)
    (θ₁ θ₀ : Θ) :
    (fun x ↦ ((P θ₁).map mX).rnDeriv ((P θ₀).map mX) (mX x)) =ᵐ[P θ₀]
      fun x ↦ ((P θ₁).map (mS ∘ s)).rnDeriv ((P θ₀).map (mS ∘ s)) (mS (s x)) := by
  have _ : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : P θ₀ univ = 1 := measure_univ
    simp [Set.univ_eq_empty_iff.mpr hne] at h1
  obtain ⟨f, hf_meas, hf_comp, hsuff⟩ := stein_invariantly_sufficient_locallyCompact hfreeX hfreeS
    hmX_meas hmX_max hmS_meas hmS_max hs_meas hs_eqv h_ac hp_meas hP_dens hp_shift hg_meas hg_shift
    hfact hh_pos hh_fin
  have hcomp_map : ∀ θ, ((P θ).map mX).map f = (P θ).map (mS ∘ s) := fun θ ↦ by
    rw [Measure.map_map hf_meas hmX_meas]
    congr 1; funext x; exact hf_comp x
  have h_ae := hsuff θ₁ θ₀
  rw [hcomp_map θ₁, hcomp_map θ₀] at h_ae
  have hmeas_lhs : Measurable (((P θ₁).map mX).rnDeriv ((P θ₀).map mX)) :=
    Measure.measurable_rnDeriv _ _
  have hmeas_rhs : Measurable
      (fun z ↦ ((P θ₁).map (mS ∘ s)).rnDeriv ((P θ₀).map (mS ∘ s)) (f z)) :=
    (Measure.measurable_rnDeriv _ _).comp hf_meas
  rw [Filter.EventuallyEq, ae_map_iff hmX_meas.aemeasurable
    (measurableSet_eq_fun hmeas_lhs hmeas_rhs)] at h_ae
  filter_upwards [h_ae] with x hx
  simpa only [hf_comp x] using hx

private lemma isGrow_isRelGrow_of_ae_eq {Θ₀ Θ₁ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ₀ → Measure Ω} {Q : Θ₁ → Measure Ω} {T₁ T₂ : Ω → ℝ}
    (hT₂_meas : Measurable T₂)
    (haeP : ∀ θ₀, T₁ =ᵐ[P θ₀] T₂) (haeQ : ∀ θ₁, T₁ =ᵐ[Q θ₁] T₂)
    (hgrow : IsGrowEStatistic P Q T₁) (hregrow : IsRelGrowEStatistic P Q T₁) :
    IsGrowEStatistic P Q T₂ ∧ IsRelGrowEStatistic P Q T₂ ∧
      growObjective Q T₂ = growObjective Q T₁ := by
  have he : IsCompositeEStatistic P T₂ := fun θ₀ ↦ by
    have h1 := hgrow.2.1 θ₀
    refine ⟨h1.integrable.congr (haeP θ₀), ?_, ?_⟩
    · filter_upwards [h1.ae_nonneg, haeP θ₀] with x hx heq; exact heq ▸ hx
    · rw [← integral_congr_ae (haeP θ₀)]; exact h1.integral_le_one
  have hlog : ∀ θ₁, HasLogGrowth (Q θ₁) T₂ := fun θ₁ ↦ by
    have h1 := hgrow.2.2.1 θ₁
    refine ⟨?_, h1.integrable_log.congr ((haeQ θ₁).mono fun _ hx ↦ congrArg Real.log hx)⟩
    filter_upwards [h1.ae_pos, haeQ θ₁] with x hx heq; exact heq ▸ hx
  have hint_eq : ∀ θ₁, ∫ x, Real.log (T₂ x) ∂(Q θ₁) = ∫ x, Real.log (T₁ x) ∂(Q θ₁) := fun θ₁ ↦
    integral_congr_ae ((haeQ θ₁).symm.mono fun _ hx ↦ congrArg Real.log hx)
  refine ⟨⟨hT₂_meas, he, hlog, fun T' hT'm hT'e hT'l ↦ ?_⟩,
    ⟨hT₂_meas, he, hlog, fun T' hT'm hT'e hT'l ↦ ?_⟩, ?_⟩
  · simpa only [hint_eq] using hgrow.2.2.2 T' hT'm hT'e hT'l
  · simpa only [hint_eq] using hregrow.2.2.2 T' hT'm hT'e hT'l
  · simp only [growObjective_def, hint_eq]

private lemma mul_abs_log_rpow_le_pow_aux {p r : ℝ} (hp : 1 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * |Real.log r| ^ p ≤ p ^ p := by
  have hp0 : 0 < p := by linarith
  rcases hr0.eq_or_lt with rfl | hrpos
  · simp [Real.rpow_nonneg hp0.le]
  · set u : ℝ := -Real.log r; have hu0 : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hrpos.le hr1)
    have hexp : u / p ≤ Real.exp (u / p) := by linarith [Real.add_one_le_exp (u / p)]
    have hpow : (u / p) ^ p ≤ r⁻¹ := by
      have h1 := Real.rpow_le_rpow (div_nonneg hu0 hp0.le) hexp hp0.le
      rwa [← Real.exp_mul, div_mul_cancel₀ u hp0.ne', Real.exp_neg, Real.exp_log hrpos] at h1
    rw [abs_of_nonpos (Real.log_nonpos hrpos.le hr1)]
    calc r * u ^ p = r * (p ^ p * (u / p) ^ p) := by
          rw [Real.div_rpow hu0 hp0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp0 p).ne']
      _ ≤ r * (p ^ p * r⁻¹) := by gcongr
      _ = p ^ p := by field_simp [hrpos.ne']

private lemma integrable_abs_llr_map_rpow_aux {Ω ℳ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℳ]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    {m : Ω → ℳ} (hm : Measurable m) {ε : ℝ} (hε : 0 < ε)
    (hmom : Integrable (fun x ↦ |llr μ ν x| ^ (1 + ε)) μ) :
    Integrable (fun y ↦ |llr (μ.map m) (ν.map m) y| ^ (1 + ε)) (μ.map m) := by
  set p : ℝ := 1 + ε; have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun r ↦ max 1 r * (Real.log (max 1 r)) ^ p
  have hmax_pos : ∀ r : ℝ, 0 < max 1 r := fun r ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
  have hg_cont : Continuous g := (continuous_const.max continuous_id).mul <|
    ((continuous_const.max continuous_id).log fun r ↦ (hmax_pos r).ne').rpow_const
      fun _ ↦ Or.inr hp0.le
  have hg_mono : Monotone g := fun a b hab ↦
    mul_le_mul (max_le_max_left 1 hab) (Real.rpow_le_rpow (Real.log_nonneg (le_max_left 1 a))
      (Real.log_le_log (hmax_pos a) (max_le_max_left 1 hab)) hp0.le)
      (Real.rpow_nonneg (Real.log_nonneg (le_max_left 1 a)) p) (hmax_pos b).le
  have hg_eq : ∀ r : ℝ, 1 ≤ r → g r = r * (Real.log r) ^ p := fun r hr ↦ by
    simp [g, max_eq_right hr]
  have hg_zero : ∀ r : ℝ, r ≤ 1 → g r = 0 := fun r hr ↦ by
    simp [g, max_eq_left hr, Real.zero_rpow hp0.ne']
  have hg_cvx1 : ConvexOn ℝ (Ici (1 : ℝ)) g := by
    let g' : ℝ → ℝ := fun r ↦ (Real.log r) ^ p + p * (Real.log r) ^ (p - 1)
    have hderiv : ∀ r ∈ interior (Ici (1 : ℝ)), HasDerivAt g (g' r) r := fun r hr ↦ by
      rw [interior_Ici] at hr; have hr0 : 0 < r := zero_lt_one.trans hr
      have h1 : HasDerivAt (fun t ↦ t * (Real.log t) ^ p) (g' r) r := by
        have hpow := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (Real.log_pos hr).ne')).comp r
          (Real.hasDerivAt_log hr0.ne')
        refine ((hasDerivAt_id r).mul hpow).congr_deriv ?_
        change 1 * (Real.log r) ^ p + r * (p * (Real.log r) ^ (p - 1) * r⁻¹) = _
        dsimp only [g']; field_simp [hr0.ne']
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hr] with t ht using hg_eq t ht.le
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 1) hg_cont.continuousOn
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro a ha b hb hab
    have ha' : a ∈ interior (Ici (1 : ℝ)) := by rwa [interior_Ici]
    have hb' : b ∈ interior (Ici (1 : ℝ)) := by rwa [interior_Ici]
    rw [(hderiv a ha').deriv, (hderiv b hb').deriv]
    have hlab := Real.log_le_log (zero_lt_one.trans ha) hab
    exact add_le_add (Real.rpow_le_rpow (Real.log_pos ha).le hlab hp0.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_pos ha).le hlab (by linarith)) hp0.le)
  have hg_cvx0 : ConvexOn ℝ (Ici (0 : ℝ)) g := ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
    have hle : a * x + b * y ≤ a * max 1 x + b * max 1 y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_right 1 x) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 1 y) hb)
    have hgx : g (max 1 x) = g x := by simp [g]
    have hgy : g (max 1 y) = g y := by simp [g]
    simpa [smul_eq_mul, hgx, hgy] using
      (hg_mono hle).trans (hg_cvx1.2 (le_max_left 1 x) (le_max_left 1 y) ha hb hab)⟩
  have hg_int : Integrable (fun x ↦ g (μ.rnDeriv ν x).toReal) ν := by
    refine ((integrable_toReal_rnDeriv_mul_iff hμν).mpr hmom).mono'
      (hg_cont.measurable.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    set r := (μ.rnDeriv ν x).toReal
    have hgnn : 0 ≤ g r :=
      mul_nonneg (hmax_pos r).le (Real.rpow_nonneg (Real.log_nonneg (le_max_left 1 r)) p)
    rw [Real.norm_eq_abs, abs_of_nonneg hgnn, llr_def]; dsimp only
    rcases le_or_gt 1 r with h1 | h1
    · rw [hg_eq r h1, abs_of_nonneg (Real.log_nonneg h1)]
    · rw [hg_zero r h1.le]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
  have hmap_g := hg_cvx0.integrable_comp_rnDeriv_map hμν hm hg_cont.stronglyMeasurable
    hg_cont.continuousWithinAt hg_int
  refine (integrable_toReal_rnDeriv_mul_iff (hμν.map hm)).mp <|
    (hmap_g.add (integrable_const (p ^ p))).mono'
      (((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul
        ((continuous_abs.measurable.comp (measurable_llr _ _)).pow_const p)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
  set r := ((μ.map m).rnDeriv (ν.map m) y).toReal
  have hgnn : 0 ≤ g r :=
    mul_nonneg (hmax_pos r).le (Real.rpow_nonneg (Real.log_nonneg (le_max_left 1 r)) p)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (abs_nonneg _) p)), llr_def]; simp only [Pi.add_apply]
  rcases le_or_gt 1 r with h1 | h1
  · rw [hg_eq r h1, abs_of_nonneg (Real.log_nonneg h1)]; linarith [Real.rpow_nonneg hp0.le p]
  · linarith [mul_abs_log_rpow_le_pow_aux hp1 ENNReal.toReal_nonneg h1.le]

/-- **Corollary 5.3 (`cor:e-statistic-sufficiency`, full locally compact generality)**:
under the locally-compact Stein sufficiency hypotheses together with `[Amenable G]` and the
`(1 + ε)` log-likelihood moment condition of Corollary 3.2 (`cor:main_corollary`), the likelihood
ratio `T_S(x) = (((κ₁ 1).map (mS ∘ s)).rnDeriv ((κ₀ 1).map (mS ∘ s)) (mS (s x))).toReal` of the
invariantly sufficient statistic `mS ∘ s` agrees `(κ₀ 1)`-a.e. with that of `mX`, is both GROW
(`IsGrowEStatistic κ₀ κ₁ T_S`) and relatively GROW (`IsRelGrowEStatistic κ₀ κ₁ T_S`), and achieves
`growObjective κ₁ T_S = (klDiv ((κ₁ 1).map (mS ∘ s)) ((κ₀ 1).map (mS ∘ s))).toReal`. -/
theorem eStatistic_sufficiency_locallyCompact {G Θ X S YX YS : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [Amenable G]
    [TopologicalSpace X] [LocallyCompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ProperSMul G X] (hfreeX : IsFreeAction G X)
    [TopologicalSpace S] [LocallyCompactSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    [MulAction G S] [ProperSMul G S] (hfreeS : IsFreeAction G S)
    [MeasurableSpace YX] [StandardBorelSpace YX]
    [MeasurableSpace YS] [StandardBorelSpace YS]
    {mX : X → YX} (hmX_meas : Measurable mX) (hmX_max : IsMaximalInvariant G mX)
    {mS : S → YS} (hmS_meas : Measurable mS) (hmS_max : IsMaximalInvariant G mS)
    {s : X → S} (hs_meas : Measurable s) (hs_eqv : ∀ (u : G) (x : X), s (u • x) = u • s x)
    {ν : Measure X} [SigmaFinite ν] [SMulInvariantMeasure G X ν]
    [MulAction G Θ] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {p : Θ → X → ℝ≥0∞} (hp_meas : ∀ θ, Measurable (p θ))
    (hP_dens : ∀ θ, P θ = ν.withDensity (p θ))
    (hp_shift : ∀ (u : G) (θ : Θ) (x : X), p (u • θ) x = p θ (u⁻¹ • x))
    {g : Θ → S → ℝ≥0∞} (hg_meas : ∀ θ, Measurable (g θ))
    (hg_shift : ∀ (u : G) (θ : Θ) (y : S), g (u • θ) y = g θ (u⁻¹ • y))
    {h : X → ℝ≥0∞} (hfact : ∀ θ x, p θ x = g θ (s x) * h x)
    (hh_pos : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ 0) (hh_fin : ∀ θ, ∀ᵐ x ∂P θ, h x ≠ ∞)
    (h_ac : ∀ θ₁ θ₀, (P θ₁).map mX ≪ (P θ₀).map mX)
    (θ₁ θ₀ : Θ)
    {κ₀ κ₁ : Kernel G X} [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hκ₀ : IsGroupInvariantKernel κ₀) (hκ₁ : IsGroupInvariantKernel κ₁)
    (hκ₀_one : κ₀ 1 = P θ₀) (hκ₁_one : κ₁ 1 = P θ₁)
    (hQP : P θ₁ ≪ P θ₀) {ε : ℝ} (hε : 0 < ε)
    (hmomX : Integrable (fun x ↦ |llr (P θ₁) (P θ₀) x| ^ (1 + ε)) (P θ₁)) :
    let T_S : X → ℝ :=
      fun x ↦ (((κ₁ 1).map (mS ∘ s)).rnDeriv ((κ₀ 1).map (mS ∘ s)) (mS (s x))).toReal
    ((fun x ↦ ((κ₁ 1).map mX).rnDeriv ((κ₀ 1).map mX) (mX x)) =ᵐ[κ₀ 1]
      fun x ↦ ((κ₁ 1).map (mS ∘ s)).rnDeriv ((κ₀ 1).map (mS ∘ s)) (mS (s x))) ∧
    IsGrowEStatistic κ₀ κ₁ T_S ∧ IsRelGrowEStatistic κ₀ κ₁ T_S ∧
      growObjective κ₁ T_S =
        (klDiv ((κ₁ 1).map (mS ∘ s)) ((κ₀ 1).map (mS ∘ s))).toReal := by
  intro T_S
  have hkl_eq := maxInv_suff_klDiv_eq_locallyCompact hfreeX hfreeS hmX_meas hmX_max hmS_meas hmS_max
    hs_meas hs_eqv hp_meas hP_dens hp_shift hg_meas hg_shift hfact hh_pos hh_fin h_ac θ₁ θ₀
  have hrn_ae := maxInv_suff_rnDeriv_ae_eq_locallyCompact hfreeX hfreeS hmX_meas hmX_max hmS_meas
    hmS_max hs_meas hs_eqv hp_meas hP_dens hp_shift hg_meas hg_shift hfact hh_pos hh_fin h_ac θ₁ θ₀
  have hdom₀ : κ₀ 1 ≪ ν := by rw [hκ₀_one, hP_dens θ₀]; exact withDensity_absolutelyContinuous _ _
  have hdom₁ : κ₁ 1 ≪ ν := by rw [hκ₁_one, hP_dens θ₁]; exact withDensity_absolutelyContinuous _ _
  have hQP' : κ₁ 1 ≪ κ₀ 1 := by rwa [hκ₀_one, hκ₁_one]
  have hmomX' : Integrable (fun x ↦ |llr (κ₁ 1) (κ₀ 1) x| ^ (1 + ε)) (κ₁ 1) := by
    rwa [hκ₀_one, hκ₁_one]
  have hmomM := integrable_abs_llr_map_rpow_aux hQP' hmX_meas hε hmomX'
  have hν_rel : IsRelativelyLeftInvariantMeasure G ν 1 :=
    (isRelativelyLeftInvariantMeasure_one_iff ν).mpr inferInstance
  obtain ⟨_, hgrowX, hregrowX, hobjX⟩ := also_regrow_of_moment hfreeX hmX_meas hmX_max hκ₀ hκ₁
    (χ := 1) measurable_const hν_rel hdom₀ hdom₁ hQP' hε hmomX' hmomM
  let T_X : X → ℝ := fun x ↦ (((κ₁ 1).map mX).rnDeriv ((κ₀ 1).map mX) (mX x)).toReal
  have hTX_meas : Measurable T_X := (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp hmX_meas
  have hTS_meas : Measurable T_S :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp (hmS_meas.comp hs_meas)
  have hTX_inv : ∀ (u : G) (x : X), T_X (u • x) = T_X x := fun u x ↦ by
    dsimp only [T_X]; rw [hmX_max.1 u x]
  have hTS_inv : ∀ (u : G) (x : X), T_S (u • x) = T_S x := fun u x ↦ by
    dsimp only [T_S]; rw [hs_eqv u x, hmS_max.1 u (s x)]
  have hrn_ae' : (fun x ↦ ((κ₁ 1).map mX).rnDeriv ((κ₀ 1).map mX) (mX x)) =ᵐ[κ₀ 1]
      fun x ↦ ((κ₁ 1).map (mS ∘ s)).rnDeriv ((κ₀ 1).map (mS ∘ s)) (mS (s x)) := by
    rwa [hκ₀_one, hκ₁_one]
  have hT_ae₀_one : T_X =ᵐ[κ₀ 1] T_S := hrn_ae'.mono fun _ hx ↦ congrArg ENNReal.toReal hx
  have hT_ae₁_one : T_X =ᵐ[κ₁ 1] T_S := hQP'.ae_le hT_ae₀_one
  have hT_ae₀ : ∀ u : G, T_X =ᵐ[κ₀ u] T_S := fun u ↦ by
    rw [show κ₀ u = (κ₀ 1).map (u • ·) by simpa using (hκ₀ u 1).symm]
    rw [Filter.EventuallyEq, ae_map_iff (continuous_const_smul u).measurable.aemeasurable
      (measurableSet_eq_fun hTX_meas hTS_meas)]
    filter_upwards [hT_ae₀_one] with x hx
    simpa only [hTX_inv u x, hTS_inv u x] using hx
  have hT_ae₁ : ∀ u : G, T_X =ᵐ[κ₁ u] T_S := fun u ↦ by
    rw [show κ₁ u = (κ₁ 1).map (u • ·) by simpa using (hκ₁ u 1).symm]
    rw [Filter.EventuallyEq, ae_map_iff (continuous_const_smul u).measurable.aemeasurable
      (measurableSet_eq_fun hTX_meas hTS_meas)]
    filter_upwards [hT_ae₁_one] with x hx
    simpa only [hTX_inv u x, hTS_inv u x] using hx
  obtain ⟨hgrowS, hregrowS, hobj_eq⟩ :=
    isGrow_isRelGrow_of_ae_eq hTS_meas hT_ae₀ hT_ae₁ hgrowX hregrowX
  refine ⟨hrn_ae', hgrowS, hregrowS, ?_⟩
  rw [hobj_eq, hobjX, hκ₀_one, hκ₁_one, hkl_eq]

end LocallyCompactStein

/-! ### 3. Noncompact `ScaleGroup` Gaussian t-test instantiation (`ex:t-test`) -/

section ScaleTTestSteinWitness

local instance instIsTopologicalGroupScaleGroupStein : IsTopologicalGroup ScaleGroup where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_subtype_val.inv₀ fun c ↦ c.2.ne') _

local instance instLocallyCompactSpaceScaleGroupStein : LocallyCompactSpace ScaleGroup :=
  (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace

local instance instPolishSpaceScaleGroupStein : PolishSpace ScaleGroup :=
  (isOpen_Ioi (a := (0 : ℝ))).polishSpace

local instance instAmenableScaleGroupStein : Amenable ScaleGroup := Amenable.of_commGroup

/-- Sample space `{x : Fin 2 → ℝ // x 0 ≠ 0 ∧ x 0 ≠ x 1}` for the Gaussian t-test Stein sufficiency
instantiation, ensuring both `tTestMaxInv` is maximally invariant and the sample standard deviation
`√(sampleSumSqDev x / 2)` is strictly positive. -/
abbrev TTestSuffSpace : Type := {x : Fin 2 → ℝ // x 0 ≠ 0 ∧ x 0 ≠ x 1}

private lemma isOpen_tTestSuffSpaceSet : IsOpen {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1} :=
  (isOpen_ne.preimage (continuous_apply 0)).inter
    (isOpen_ne_fun (continuous_apply 0) (continuous_apply 1))

scoped instance instLocallyCompactSpaceTTestSuffSpace : LocallyCompactSpace TTestSuffSpace :=
  isOpen_tTestSuffSpaceSet.locallyCompactSpace

scoped instance instPolishSpaceTTestSuffSpace : PolishSpace TTestSuffSpace :=
  isOpen_tTestSuffSpaceSet.polishSpace

/-- Positive scaling action of `ScaleGroup` on `TTestSuffSpace`. -/
scoped instance instMulActionScaleGroupTTestSuffSpace : MulAction ScaleGroup TTestSuffSpace where
  smul c x := ⟨scaleDataAction c x.1, mul_ne_zero c.2.ne' x.2.1,
    fun h ↦ x.2.2 (mul_left_cancel₀ c.2.ne' h)⟩
  one_smul x := Subtype.ext <| funext fun i ↦ by change (1 : ScaleGroup).1 * x.1 i = x.1 i; simp
  mul_smul c₁ c₂ x := Subtype.ext <| funext fun i ↦ by
    change (c₁.1 * c₂.1) * x.1 i = c₁.1 * (c₂.1 * x.1 i); ring

scoped instance instContinuousSMulScaleGroupTTestSuffSpace :
    ContinuousSMul ScaleGroup TTestSuffSpace where
  continuous_smul := Continuous.subtype_mk (continuous_pi fun i ↦
    (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _

scoped instance instProperSMulScaleGroupTTestSuffSpace :
    ProperSMul ScaleGroup TTestSuffSpace := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 y x hlim ↦ ?_⟩
  have h1 : Tendsto (fun p : ScaleGroup × TTestSuffSpace ↦ p.1.1 * p.2.1 0) 𝒰 (𝓝 (y.1 0)) :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).tendsto (y, x)
      |>.comp hlim
  have h2 : Tendsto (fun p : ScaleGroup × TTestSuffSpace ↦ p.2.1 0) 𝒰 (𝓝 (x.1 0)) :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).tendsto (y, x)
      |>.comp hlim
  have hdiv : Tendsto (fun p : ScaleGroup × TTestSuffSpace ↦ p.1.1) 𝒰 (𝓝 (y.1 0 / x.1 0)) :=
    (h1.div h2 x.2.1).congr' (.of_forall fun p ↦ mul_div_cancel_right₀ p.1.1 p.2.2.1)
  have hpos : 0 < y.1 0 / x.1 0 :=
    (ge_of_tendsto hdiv (.of_forall fun p ↦ p.1.2.le)).lt_of_ne' (div_ne_zero y.2.1 x.2.1)
  exact ⟨⟨y.1 0 / x.1 0, hpos⟩,
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : ScaleGroup → ℝ)).tendsto_nhds_iff.mpr hdiv⟩

/-- Positive scaling action of `ScaleGroup` on `ℝ × ScaleGroup` via `scaleParamAction`. -/
scoped instance instMulActionScaleGroupParam : MulAction ScaleGroup (ℝ × ScaleGroup) where
  smul := scaleParamAction
  one_smul θ := Prod.ext (one_mul θ.1) (one_mul θ.2)
  mul_smul c₁ c₂ θ := Prod.ext (mul_assoc c₁.1 c₂.1 θ.1) (mul_assoc c₁ c₂ θ.2)

scoped instance instContinuousSMulScaleGroupParam :
    ContinuousSMul ScaleGroup (ℝ × ScaleGroup) where
  continuous_smul :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.mul (continuous_snd.comp continuous_snd))

scoped instance instProperSMulScaleGroupParam :
    ProperSMul ScaleGroup (ℝ × ScaleGroup) := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 y x hlim ↦ ?_⟩
  have h1 : Tendsto (fun p : ScaleGroup × (ℝ × ScaleGroup) ↦ p.1.1 * p.2.2.1) 𝒰 (𝓝 y.2.1) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).tendsto (y, x) |>.comp hlim
  have h2 : Tendsto (fun p : ScaleGroup × (ℝ × ScaleGroup) ↦ p.2.2.1) 𝒰 (𝓝 x.2.1) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).tendsto (y, x) |>.comp hlim
  have hdiv : Tendsto (fun p : ScaleGroup × (ℝ × ScaleGroup) ↦ p.1.1) 𝒰 (𝓝 (y.2.1 / x.2.1)) :=
    (h1.div h2 x.2.2.ne').congr' (.of_forall fun p ↦ mul_div_cancel_right₀ p.1.1 p.2.2.2.ne')
  have hpos : 0 < y.2.1 / x.2.1 := div_pos y.2.2 x.2.2
  exact ⟨⟨y.2.1 / x.2.1, hpos⟩,
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : ScaleGroup → ℝ)).tendsto_nhds_iff.mpr hdiv⟩

/-- On `TTestSuffSpace`, the sample sum of squared deviations is strictly positive. -/
lemma sampleSumSqDev_pos_of_suffSpace (x : TTestSuffSpace) :
    0 < sampleSumSqDev x.1 := by
  refine (sampleSumSqDev_nonneg x.1).lt_of_ne' fun h0 ↦ x.2.2 ?_
  exact (sampleSumSqDev_eq_zero_iff_eq x.1).mp h0 0 1

/-- Sufficient statistic `s(x) = (sampleMean x, √(sampleSumSqDev x / 2))` on `TTestSuffSpace`
valued in `ℝ × ScaleGroup`. -/
def tTestSuffStatistic (x : TTestSuffSpace) : ℝ × ScaleGroup :=
  (sampleMean x.1,
    ⟨Real.sqrt (sampleSumSqDev x.1 / 2),
      Real.sqrt_pos.mpr (div_pos (sampleSumSqDev_pos_of_suffSpace x) two_pos)⟩)

/-- Definitional unfolding of `tTestSuffStatistic`. -/
lemma tTestSuffStatistic_def :
    tTestSuffStatistic = fun x : TTestSuffSpace ↦
      (sampleMean x.1,
        ⟨Real.sqrt (sampleSumSqDev x.1 / 2),
          Real.sqrt_pos.mpr (div_pos (sampleSumSqDev_pos_of_suffSpace x) two_pos)⟩) := by
  rfl

/-- Pointwise evaluation of `tTestSuffStatistic`. -/
@[simp, grind =]
lemma tTestSuffStatistic_apply (x : TTestSuffSpace) :
    tTestSuffStatistic x =
      (sampleMean x.1,
        ⟨Real.sqrt (sampleSumSqDev x.1 / 2),
          Real.sqrt_pos.mpr (div_pos (sampleSumSqDev_pos_of_suffSpace x) two_pos)⟩) := by
  rfl

/-- Measurability of `tTestSuffStatistic`. -/
lemma measurable_tTestSuffStatistic : Measurable tTestSuffStatistic := by
  rw [tTestSuffStatistic_def]
  have hmean : Measurable (fun x : TTestSuffSpace ↦ sampleMean x.1) :=
    (by rw [sampleMean_def]; fun_prop : Measurable (sampleMean : (Fin 2 → ℝ) → ℝ)).comp
      measurable_subtype_coe
  have hstd : Measurable (fun x : TTestSuffSpace ↦ Real.sqrt (sampleSumSqDev x.1 / 2)) :=
    ((measurable_sampleSumSqDev.comp measurable_subtype_coe).div_const 2).sqrt
  exact hmean.prodMk hstd.subtype_mk

/-- `ScaleGroup`-equivariance of `tTestSuffStatistic`. -/
lemma tTestSuffStatistic_smul (c : ScaleGroup) (x : TTestSuffSpace) :
    tTestSuffStatistic (c • x) = c • tTestSuffStatistic x := by
  apply Prod.ext
  · change sampleMean (scaleDataAction c x.1) = c.1 * sampleMean x.1
    simpa [scaleDataAction_def] using sampleMean_const_mul c.1 x.1
  · apply Subtype.ext
    change Real.sqrt (sampleSumSqDev (scaleDataAction c x.1) / 2) =
      c.1 * Real.sqrt (sampleSumSqDev x.1 / 2)
    rw [show sampleSumSqDev (scaleDataAction c x.1) = c.1 ^ 2 * sampleSumSqDev x.1 by
        simpa [scaleDataAction_def] using sampleSumSqDev_const_mul c.1 x.1,
      mul_div_assoc, Real.sqrt_mul (sq_nonneg c.1), Real.sqrt_sq c.2.le]

/-- Composing `tTestEffectSize` with `tTestSuffStatistic` yields `tTestStatistic`. -/
lemma tTestEffectSize_tTestSuffStatistic (x : TTestSuffSpace) :
    tTestEffectSize (tTestSuffStatistic x) = tTestStatistic x.1 := by
  simp [tTestEffectSize_apply, tTestSuffStatistic_apply, tTestStatistic_apply]

/-- Restricted Gaussian family `N(μ, σ²)^⊗2` on `TTestSuffSpace`. -/
def tTestSuffGaussian (θ : ℝ × ScaleGroup) : Measure TTestSuffSpace :=
  (tTestGaussianMeasure 1 θ).comap Subtype.val

/-- Definitional unfolding of `tTestSuffGaussian`. -/
lemma tTestSuffGaussian_def (θ : ℝ × ScaleGroup) :
    tTestSuffGaussian θ = (tTestGaussianMeasure 1 θ).comap Subtype.val := by
  rfl

private lemma tTestGaussian_eq_withDensity_prod (θ : ℝ × ScaleGroup) :
    tTestGaussianMeasure 1 θ =
      volume.withDensity (fun x : Fin 2 → ℝ ↦
        ∏ i : Fin 2, gaussianPDF θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _)) (x i)) := by
  have hv : (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _) : ℝ≥0) ≠ 0 := by
    intro h; exact (pow_pos θ.2.2 2).ne' (congrArg Subtype.val h)
  have hf : ∀ _ : Fin 2, gaussianReal θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _)) =
      volume.withDensity (gaussianPDF θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _))) :=
    fun _ ↦ gaussianReal_of_var_ne_zero θ.1 hv
  have hsf : ∀ _ : Fin 2,
      SigmaFinite (volume.withDensity (gaussianPDF θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _)))) :=
    fun i ↦ by rw [← hf i]; infer_instance
  rw [tTestGaussianMeasure_def,
    show (Measure.pi fun _ : Fin 2 ↦ gaussianReal θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _))) =
      Measure.pi fun _ : Fin 2 ↦
        volume.withDensity (gaussianPDF θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _))) from
        congrArg Measure.pi (funext hf),
    @TauCeti.pi_withDensity (Fin 2) _ _ _ (fun _ ↦ volume) _ _
      (fun _ ↦ measurable_gaussianPDF _ _) hsf]
  rfl

private lemma volume_tTestSuffSpaceSet_compl :
    (volume : Measure (Fin 2 → ℝ)) {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1}ᶜ = 0 := by
  have hsub : {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1}ᶜ ⊆
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) : Set (Fin 2 → ℝ)) ∪
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) : Set (Fin 2 → ℝ)) := by
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_not] at hx
    rcases hx with h0 | h01
    · exact Or.inl (by simp [LinearMap.mem_ker, h0])
    · exact Or.inr (by simp [LinearMap.mem_ker, h01])
  have hker0 : LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ≠ ⊤ := fun h ↦ by
    have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) := by rw [h]; trivial
    simp [LinearMap.mem_ker] at hmem
  have hker01 : LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ≠ ⊤ := fun h ↦ by
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
          LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) := by rw [h]; trivial
    simp [LinearMap.mem_ker] at hmem
  exact measure_mono_null hsub (measure_union_null (Measure.addHaar_submodule volume _ hker0)
    (Measure.addHaar_submodule volume _ hker01))

private lemma tTestGaussian_suffCompl_null (θ : ℝ × ScaleGroup) :
    tTestGaussianMeasure 1 θ {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1}ᶜ = 0 :=
  (tTestGaussian_eq_withDensity_prod θ ▸ withDensity_absolutelyContinuous _ _)
    volume_tTestSuffSpaceSet_compl

scoped instance instIsProbabilityMeasureTTestSuffGaussian (θ : ℝ × ScaleGroup) :
    IsProbabilityMeasure (tTestSuffGaussian θ) := by
  have hemb : MeasurableEmbedding (Subtype.val : TTestSuffSpace → Fin 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_tTestSuffSpaceSet.measurableSet
  refine ⟨?_⟩
  rw [tTestSuffGaussian_def, hemb.comap_apply, Set.image_univ,
    show Set.range (Subtype.val : TTestSuffSpace → Fin 2 → ℝ) =
      {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1} by ext x; simp,
    (prob_compl_eq_zero_iff isOpen_tTestSuffSpaceSet.measurableSet).mp
      (tTestGaussian_suffCompl_null θ)]

private lemma map_val_tTestSuffGaussian (θ : ℝ × ScaleGroup) :
    (tTestSuffGaussian θ).map Subtype.val = tTestGaussianMeasure 1 θ := by
  have hemb : MeasurableEmbedding (Subtype.val : TTestSuffSpace → Fin 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_tTestSuffSpaceSet.measurableSet
  ext s hs
  have himg : (Subtype.val : TTestSuffSpace → Fin 2 → ℝ) '' (Subtype.val ⁻¹' s) =
      s ∩ {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1} := by ext x; simp [and_comm]
  rw [Measure.map_apply hemb.measurable hs, tTestSuffGaussian_def, hemb.comap_apply, himg]
  have hdiff : tTestGaussianMeasure 1 θ (s \ {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1}) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) (tTestGaussian_suffCompl_null θ)
  have hdisj : Disjoint (s ∩ {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1})
      (s \ {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1}) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  conv_rhs =>
    rw [← Set.inter_union_sdiff s {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1},
      measure_union hdisj (hs.diff isOpen_tTestSuffSpaceSet.measurableSet), hdiff, add_zero]

/-- `ScaleGroup`-invariant Markov kernel `c ↦ (tTestSuffGaussian θ).map (c • ·)` on
`TTestSuffSpace`. -/
def tTestSuffKernel (θ : ℝ × ScaleGroup) : Kernel ScaleGroup TTestSuffSpace where
  toFun c := (tTestSuffGaussian θ).map (c • ·)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have heq : (fun c : ScaleGroup ↦ (tTestSuffGaussian θ).map (c • ·) s) =
        fun c ↦ ∫⁻ x, s.indicator (1 : TTestSuffSpace → ℝ≥0∞) (c • x) ∂(tTestSuffGaussian θ) :=
      funext fun c ↦ by
        rw [Measure.map_apply (continuous_const_smul c).measurable hs,
          ← lintegral_indicator_one (hs.preimage (continuous_const_smul c).measurable)]
        exact lintegral_congr fun x ↦ by by_cases hx : c • x ∈ s <;> simp [hx]
    rw [heq]
    exact ((measurable_const.indicator hs).comp continuous_smul.measurable).lintegral_prod_right'

/-- Pointwise evaluation of `tTestSuffKernel`. -/
@[simp, grind =]
lemma tTestSuffKernel_apply (θ : ℝ × ScaleGroup) (c : ScaleGroup) :
    tTestSuffKernel θ c = (tTestSuffGaussian θ).map (c • ·) := by
  rfl

scoped instance instIsMarkovKernelTTestSuffKernel (θ : ℝ × ScaleGroup) :
    IsMarkovKernel (tTestSuffKernel θ) := ⟨fun c ↦
  ⟨by rw [tTestSuffKernel_apply, Measure.map_apply (continuous_const_smul c).measurable
    MeasurableSet.univ]; simp⟩⟩

/-- At the identity `1 : ScaleGroup`, `tTestSuffKernel θ 1` equals `tTestSuffGaussian θ`. -/
lemma tTestSuffKernel_one (θ : ℝ × ScaleGroup) : tTestSuffKernel θ 1 = tTestSuffGaussian θ := by
  change (tTestSuffGaussian θ).map ((1 : ScaleGroup) • ·) = tTestSuffGaussian θ; simp

/-- `tTestSuffKernel θ` is a `ScaleGroup`-invariant Markov kernel. -/
lemma isGroupInvariantKernel_tTestSuffKernel (θ : ℝ × ScaleGroup) :
    IsGroupInvariantKernel (tTestSuffKernel θ) := fun c₁ c₂ ↦ by
  change ((tTestSuffGaussian θ).map (c₂ • ·)).map (c₁ • ·) =
    (tTestSuffGaussian θ).map ((c₁ * c₂) • ·)
  rw [Measure.map_map (continuous_const_smul c₁).measurable (continuous_const_smul c₂).measurable]
  congr 1; funext x; exact (mul_smul c₁ c₂ x).symm

private lemma prod_gaussianPDF_eq_suff (θ : ℝ × ScaleGroup) (x : Fin 2 → ℝ) :
    (∏ i : Fin 2, gaussianPDF θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _)) (x i)) =
      ENNReal.ofReal ((2 * π * θ.2.1 ^ 2)⁻¹ *
        Real.exp (-((sampleMean x - θ.1) ^ 2 + sampleSumSqDev x / 2) / θ.2.1 ^ 2)) := by
  rw [Fin.prod_univ_two, gaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1; simp only [gaussianPDFReal_def, NNReal.coe_mk]
  have hsq : Real.sqrt (2 * π * θ.2.1 ^ 2) * Real.sqrt (2 * π * θ.2.1 ^ 2) =
      2 * π * θ.2.1 ^ 2 := Real.mul_self_sqrt (by positivity)
  have hsum : (x 0 - θ.1) ^ 2 + (x 1 - θ.1) ^ 2 =
      sampleSumSqDev x + 2 * (sampleMean x - θ.1) ^ 2 := by
    have h := sum_sq_sub_const_eq_sampleSumSqDev_add x θ.1
    rw [Fin.sum_univ_two] at h; simpa [Fintype.card_fin] using h
  have hσ : θ.2.1 ^ 2 ≠ 0 := (pow_pos θ.2.2 2).ne'
  calc (Real.sqrt (2 * π * θ.2.1 ^ 2))⁻¹ * Real.exp (-(x 0 - θ.1) ^ 2 / (2 * θ.2.1 ^ 2)) *
        ((Real.sqrt (2 * π * θ.2.1 ^ 2))⁻¹ * Real.exp (-(x 1 - θ.1) ^ 2 / (2 * θ.2.1 ^ 2)))
      = ((Real.sqrt (2 * π * θ.2.1 ^ 2) * Real.sqrt (2 * π * θ.2.1 ^ 2))⁻¹) *
          (Real.exp (-(x 0 - θ.1) ^ 2 / (2 * θ.2.1 ^ 2)) *
            Real.exp (-(x 1 - θ.1) ^ 2 / (2 * θ.2.1 ^ 2))) := by rw [mul_inv]; ring
    _ = (2 * π * θ.2.1 ^ 2)⁻¹ *
          Real.exp (-((x 0 - θ.1) ^ 2 + (x 1 - θ.1) ^ 2) / (2 * θ.2.1 ^ 2)) := by
        rw [hsq, ← Real.exp_add]; congr 2; ring
    _ = (2 * π * θ.2.1 ^ 2)⁻¹ *
          Real.exp (-((sampleMean x - θ.1) ^ 2 + sampleSumSqDev x / 2) / θ.2.1 ^ 2) := by
        rw [hsum]; congr 2; field_simp [hσ]; ring

private lemma tTestSuffGaussian_eq_comap_withDensity (θ : ℝ × ScaleGroup) :
    let μ : Measure TTestSuffSpace := (volume : Measure (Fin 2 → ℝ)).comap Subtype.val
    tTestSuffGaussian θ = μ.withDensity (fun x : TTestSuffSpace ↦
      ENNReal.ofReal ((2 * π * θ.2.1 ^ 2)⁻¹ *
        Real.exp (-((sampleMean x.1 - θ.1) ^ 2 + sampleSumSqDev x.1 / 2) / θ.2.1 ^ 2))) := by
  intro μ
  have hemb : MeasurableEmbedding (Subtype.val : TTestSuffSpace → Fin 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_tTestSuffSpaceSet.measurableSet
  set f : (Fin 2 → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * π * θ.2.1 ^ 2)⁻¹ *
      Real.exp (-((sampleMean x - θ.1) ^ 2 + sampleSumSqDev x / 2) / θ.2.1 ^ 2))
  have hf_meas : Measurable f := by
    have hmean : Measurable (sampleMean : (Fin 2 → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
    exact ENNReal.measurable_ofReal.comp <| measurable_const.mul <|
      ((((hmean.sub measurable_const).pow_const 2).add
        (measurable_sampleSumSqDev.div_const 2)).neg.div_const _).exp
  have hfull : tTestGaussianMeasure 1 θ = volume.withDensity f := by
    rw [tTestGaussian_eq_withDensity_prod θ]; congr 1; funext x; exact prod_gaussianPDF_eq_suff θ x
  ext s hs
  rw [tTestSuffGaussian_def, hemb.comap_apply, hfull,
    withDensity_apply _ (hemb.measurableSet_image.mpr hs), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  have hmap_μ : μ.map Subtype.val = volume.restrict {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 0 ≠ x 1} := by
    ext t ht
    rw [Measure.map_apply hemb.measurable ht, Measure.restrict_apply ht,
      show μ = volume.comap Subtype.val from rfl, hemb.comap_apply]
    congr 1; ext x; simp [and_comm]
  rw [show ∫⁻ x, s.indicator (fun x : TTestSuffSpace ↦ f x.1) x ∂μ =
      ∫⁻ y, (Subtype.val '' s).indicator f y ∂(μ.map Subtype.val) by
    rw [lintegral_map (hf_meas.indicator (hemb.measurableSet_image.mpr hs)) hemb.measurable]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_image_of_mem Subtype.val hx)]
    · have hni : x.1 ∉ Subtype.val '' s := fun ⟨y, hy, hyx⟩ ↦ hx (Subtype.val_injective hyx ▸ hy)
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hni],
    hmap_μ, lintegral_indicator (hemb.measurableSet_image.mpr hs),
    Measure.restrict_restrict (hemb.measurableSet_image.mpr hs),
    Set.inter_eq_left.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.2)]

/-- **Noncompact `ScaleGroup` Gaussian t-test instantiation (`Example [continues=ex:t-test]`,
`HaarPaper.tex:1286–1297`)**:
on the noncompact locally compact Polish group `ScaleGroup = (ℝ⁺, ·)` acting on `TTestSuffSpace`
and on the sufficient statistic space `ℝ × ScaleGroup` via `s(x) = (sampleMean x, √(sampleSumSqDev x
/ 2))`, with data maximal invariant `mX(x) = tTestMaxInv x` and sufficient-statistic maximal
invariant `mS(μ̂, σ̂) = μ̂ / σ̂` (yielding `mS(s(x)) = tTestStatistic x`), all hypotheses of
`stein_invariantly_sufficient_locallyCompact`, `maxInv_suff_klDiv_eq_locallyCompact`, and
`eStatistic_sufficiency_locallyCompact` hold jointly, establishing:
1. invariant sufficiency of the t-statistic for the maximal-invariant model
   (`theo:stein_invariantly_sufficient`),
2. exact KL equality between `tTestMaxInv` and `tTestStatistic`
   (`prop:max_inv_suff_kl_equivalence`),
3. a.e. equality of their likelihood ratios, GROW & REGROW optimality of the t-statistic likelihood
   ratio `T_t`, exact `growObjective`, and strict positivity `0 < growObjective κ₁ T_t`
   (`cor:e-statistic-sufficiency`). -/
theorem scaleTTest_steinSufficiency_grow_regrow :
    let mX : TTestSuffSpace → (Fin 2 → ℝ) := fun x ↦ tTestMaxInv x.1
    let mT : TTestSuffSpace → ℝ := fun x ↦ tTestStatistic x.1
    let κ₀ : Kernel ScaleGroup TTestSuffSpace := tTestSuffKernel (0, 1)
    let κ₁ : Kernel ScaleGroup TTestSuffSpace := tTestSuffKernel (1, 1)
    let T_t : TTestSuffSpace → ℝ :=
      fun x ↦ (((κ₁ 1).map mT).rnDeriv ((κ₀ 1).map mT) (mT x)).toReal
    (∃ f : (Fin 2 → ℝ) → ℝ, Measurable f ∧ (∀ x : TTestSuffSpace, f (mX x) = mT x) ∧
      IsLikelihoodRatioSufficient (fun θ ↦ (tTestSuffGaussian θ).map mX) f) ∧
    klDiv ((κ₁ 1).map mX) ((κ₀ 1).map mX) = klDiv ((κ₁ 1).map mT) ((κ₀ 1).map mT) ∧
    ((fun x ↦ ((κ₁ 1).map mX).rnDeriv ((κ₀ 1).map mX) (mX x)) =ᵐ[κ₀ 1]
      fun x ↦ ((κ₁ 1).map mT).rnDeriv ((κ₀ 1).map mT) (mT x)) ∧
    IsGrowEStatistic κ₀ κ₁ T_t ∧ IsRelGrowEStatistic κ₀ κ₁ T_t ∧
    growObjective κ₁ T_t = (klDiv ((κ₁ 1).map mT) ((κ₀ 1).map mT)).toReal ∧
    0 < growObjective κ₁ T_t := by
  intro mX mT κ₀ κ₁ T_t
  have _ : Nonempty TTestSuffSpace := ⟨⟨![1, 0], by norm_num, by norm_num⟩⟩
  have hfreeX : IsFreeAction ScaleGroup TTestSuffSpace := fun c x hcx ↦ Subtype.ext <| by
    have h0 : c.1 * x.1 0 = x.1 0 := congrFun (congrArg Subtype.val hcx) 0
    exact mul_right_cancel₀ x.2.1 (by simpa using h0)
  have hfreeS : IsFreeAction ScaleGroup (ℝ × ScaleGroup) := fun c y hcy ↦ by
    have h2 : c * y.2 = y.2 := congrArg Prod.snd hcy
    simpa using h2
  have hmX_meas : Measurable mX := measurable_tTestMaxInv.comp measurable_subtype_coe
  have hmX_max : IsMaximalInvariant ScaleGroup mX :=
    ⟨fun c x ↦ ((tTestMaxInv_maxInv x.2.1 (mul_ne_zero c.2.ne' x.2.1)).mpr ⟨c, rfl⟩).symm,
     fun x y hxy ↦ by
       obtain ⟨c, hc⟩ := (tTestMaxInv_maxInv x.2.1 y.2.1).mp hxy
       exact ⟨c, Subtype.ext hc⟩⟩
  have hmS_meas : Measurable tTestEffectSize :=
    (continuous_fst.div (continuous_subtype_val.comp continuous_snd) fun y ↦ y.2.2.ne').measurable
  have hmS_max : IsMaximalInvariant ScaleGroup tTestEffectSize :=
    ⟨fun c y ↦ ((tTestEffectSize_maxInv y (c • y)).mpr ⟨c, rfl⟩).symm,
     fun y₁ y₂ h ↦ (tTestEffectSize_maxInv y₁ y₂).mp h⟩
  let _ : MulAction ScaleGroup (Fin 2 → ℝ) :=
    { smul := scaleDataAction
      one_smul := fun x ↦ funext fun i ↦ by change (1 : ScaleGroup).1 * x i = x i; simp
      mul_smul := fun c₁ c₂ x ↦ funext fun i ↦ by
        change (c₁.1 * c₂.1) * x i = c₁.1 * (c₂.1 * x i); ring }
  have _ : ContinuousConstSMul ScaleGroup (Fin 2 → ℝ) := ⟨fun c ↦
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)⟩
  let χ : ScaleGroup →* ℝ≥0 :=
    { toFun := fun c ↦ Real.toNNReal (c.1 ^ 2)
      map_one' := by ext; change max ((1 : ℝ) ^ 2) 0 = 1; norm_num
      map_mul' := fun a b ↦ by
        ext; simp [Real.coe_toNNReal _ (sq_nonneg _),
          Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow] }
  have hvol_rel : IsRelativelyLeftInvariantMeasure ScaleGroup (volume : Measure (Fin 2 → ℝ)) χ :=
    fun c ↦ by
      let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := c.1 • LinearMap.id
      have hf_det : LinearMap.det f = c.1 ^ 2 := by simp [f, LinearMap.det_smul]
      have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := (volume : Measure (Fin 2 → ℝ))) (f := f) (by rw [hf_det]; exact pow_ne_zero 2 c.2.ne')
      change (volume : Measure (Fin 2 → ℝ)).map f = _
      rw [hmap, hf_det, abs_inv, abs_of_pos (pow_pos c.2 2),
        ENNReal.ofReal_inv_of_pos (pow_pos c.2 2)]; rfl
  let μ : Measure TTestSuffSpace := (volume : Measure (Fin 2 → ℝ)).comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : TTestSuffSpace → Fin 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_tTestSuffSpaceSet.measurableSet
  have _ : SigmaFinite μ := ⟨⟨{
    set := fun n ↦ Subtype.val ⁻¹' (spanningSets volume n)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [hemb.comap_apply]
      exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
        (measure_spanningSets_lt_top volume n)
    spanning := by rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ] }⟩⟩
  have hμ_rel : IsRelativelyLeftInvariantMeasure ScaleGroup μ χ := fun c ↦ by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (continuous_const_smul c).measurable hA, smul_apply, hemb.comap_apply,
      hemb.comap_apply]
    have himg : Subtype.val '' ((fun x : TTestSuffSpace ↦ c • x) ⁻¹' A) =
        (c • ·) ⁻¹' (Subtype.val '' A) := by
      ext x; constructor
      · rintro ⟨⟨x, hx⟩, hxA, rfl⟩; exact ⟨c • ⟨x, hx⟩, hxA, rfl⟩
      · rintro ⟨⟨y, hy⟩, hyA, hcx⟩
        have hcx' : c • x = y := hcx.symm
        have hxS : x 0 ≠ 0 ∧ x 0 ≠ x 1 := by
          have h0 : c.1 * x 0 = y 0 := congrFun hcx' 0
          have h1 : c.1 * x 1 = y 1 := congrFun hcx' 1
          exact ⟨fun hz ↦ hy.1 (by rw [← h0, hz, mul_zero]),
            fun heq ↦ hy.2 (by rw [← h0, ← h1, heq])⟩
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        change c • (⟨x, hxS⟩ : TTestSuffSpace) ∈ A
        rwa [show c • (⟨x, hxS⟩ : TTestSuffSpace) = ⟨y, hy⟩ from Subtype.ext hcx']
    rw [himg, ← Measure.map_apply (continuous_const_smul c).measurable
      (hemb.measurableSet_image.mpr hA), hvol_rel c, smul_apply]
  have h0m : Measurable (fun x : TTestSuffSpace ↦ |x.1 0| ^ 2) :=
    ((continuous_abs.comp ((continuous_apply 0).comp continuous_subtype_val)).pow 2).measurable
  let w : TTestSuffSpace → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((|x.1 0| ^ 2)⁻¹)
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp h0m.inv
  let ν : Measure TTestSuffSpace := μ.withDensity w
  have _ : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  have _ : SMulInvariantMeasure ScaleGroup TTestSuffSpace ν := ⟨fun c A hA ↦ by
    rw [withDensity_apply _ (hA.preimage (continuous_const_smul c).measurable),
      withDensity_apply _ hA]
    have hlhs : ∫⁻ x in (c • ·) ⁻¹' A, w x ∂μ =
        ∫⁻ x, A.indicator (fun y ↦ w (c⁻¹ • y)) (c • x) ∂μ := by
      rw [← lintegral_indicator (hA.preimage (continuous_const_smul c).measurable)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : c • x ∈ A
      · simp [hx, inv_smul_smul]
      · simp [hx]
    have hwc_meas : Measurable (fun y : TTestSuffSpace ↦ w (c⁻¹ • y)) :=
      hw_meas.comp (continuous_const_smul c⁻¹).measurable
    rw [hlhs, ← lintegral_map (hwc_meas.indicator hA) (continuous_const_smul c).measurable,
      hμ_rel c, lintegral_smul_measure, lintegral_indicator hA, smul_eq_mul,
      ← lintegral_const_mul _ hwc_meas]
    refine setLIntegral_congr_fun hA fun y _ ↦ ?_
    have hχc : ((χ c : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((c.1 ^ 2)⁻¹) := by
      change (ENNReal.ofReal (c.1 ^ 2))⁻¹ = _
      exact (ENNReal.ofReal_inv_of_pos (pow_pos c.2 2)).symm
    rw [hχc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg c.1))]
    congr 1
    change (c.1 ^ 2)⁻¹ * (|(c.1⁻¹ * y.1 0)| ^ 2)⁻¹ = (|y.1 0| ^ 2)⁻¹
    rw [abs_mul, abs_of_pos (inv_pos.mpr c.2), mul_pow, inv_pow, mul_inv, inv_inv]
    field_simp [c.2.ne']⟩
  let g : (ℝ × ScaleGroup) → (ℝ × ScaleGroup) → ℝ≥0∞ := fun θ y ↦
    ENNReal.ofReal (y.2.1 ^ 2 * (2 * π * θ.2.1 ^ 2)⁻¹ *
      Real.exp (-((y.1 - θ.1) ^ 2 + y.2.1 ^ 2) / θ.2.1 ^ 2))
  let h : TTestSuffSpace → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (|x.1 0| ^ 2 / (sampleSumSqDev x.1 / 2))
  let p : (ℝ × ScaleGroup) → TTestSuffSpace → ℝ≥0∞ := fun θ x ↦ g θ (tTestSuffStatistic x) * h x
  have hg_meas : ∀ θ, Measurable (g θ) := fun θ ↦ by
    have h1 : Measurable (fun y : ℝ × ScaleGroup ↦ y.1) := measurable_fst
    have h2 : Measurable (fun y : ℝ × ScaleGroup ↦ y.2.1) :=
      measurable_subtype_coe.comp measurable_snd
    exact ENNReal.measurable_ofReal.comp <|
      ((h2.pow_const 2).mul measurable_const).mul
        ((((h1.sub measurable_const).pow_const 2).add (h2.pow_const 2)).neg.div_const _).exp
  have hh_meas : Measurable h := ENNReal.measurable_ofReal.comp <|
    h0m.div ((measurable_sampleSumSqDev.comp measurable_subtype_coe).div_const 2)
  have hp_meas : ∀ θ, Measurable (p θ) := fun θ ↦
    ((hg_meas θ).comp measurable_tTestSuffStatistic).mul hh_meas
  have hg_shift : ∀ (c : ScaleGroup) (θ y : ℝ × ScaleGroup), g (c • θ) y = g θ (c⁻¹ • y) :=
    fun c θ y ↦ by
      dsimp only [g]; congr 1
      change y.2.1 ^ 2 * (2 * π * (c.1 * θ.2.1) ^ 2)⁻¹ *
          Real.exp (-((y.1 - c.1 * θ.1) ^ 2 + y.2.1 ^ 2) / (c.1 * θ.2.1) ^ 2) =
        (c.1⁻¹ * y.2.1) ^ 2 * (2 * π * θ.2.1 ^ 2)⁻¹ *
          Real.exp (-((c.1⁻¹ * y.1 - θ.1) ^ 2 + (c.1⁻¹ * y.2.1) ^ 2) / θ.2.1 ^ 2)
      have hc : c.1 ≠ 0 := c.2.ne'
      have hσ : θ.2.1 ≠ 0 := θ.2.2.ne'
      congr 1
      · field_simp [hc, hσ]
      · congr 1; field_simp [hc, hσ]
  have hh_inv : ∀ (c : ScaleGroup) (x : TTestSuffSpace), h (c • x) = h x := fun c x ↦ by
    dsimp only [h]; congr 1
    change |c.1 * x.1 0| ^ 2 / (sampleSumSqDev (scaleDataAction c x.1) / 2) =
      |x.1 0| ^ 2 / (sampleSumSqDev x.1 / 2)
    rw [abs_mul, abs_of_pos c.2, mul_pow,
      show sampleSumSqDev (scaleDataAction c x.1) = c.1 ^ 2 * sampleSumSqDev x.1 by
        simpa [scaleDataAction_def] using sampleSumSqDev_const_mul c.1 x.1]
    field_simp [c.2.ne', (sampleSumSqDev_pos_of_suffSpace x).ne']
  have hp_shift : ∀ (c : ScaleGroup) (θ : ℝ × ScaleGroup) (x : TTestSuffSpace),
      p (c • θ) x = p θ (c⁻¹ • x) := fun c θ x ↦ by
    dsimp only [p]
    rw [hg_shift c θ (tTestSuffStatistic x), ← tTestSuffStatistic_smul c⁻¹ x, hh_inv c⁻¹ x]
  have hh_pos : ∀ θ, ∀ᵐ x ∂tTestSuffGaussian θ, h x ≠ 0 := fun _ ↦ .of_forall fun x ↦ by
    dsimp only [h]
    exact (ENNReal.ofReal_pos.mpr (div_pos (sq_pos_of_pos (abs_pos.mpr x.2.1))
      (div_pos (sampleSumSqDev_pos_of_suffSpace x) two_pos))).ne'
  have hh_fin : ∀ θ, ∀ᵐ x ∂tTestSuffGaussian θ, h x ≠ ∞ := fun _ ↦ .of_forall fun _ ↦
    ENNReal.ofReal_ne_top
  have hP_dens : ∀ θ, tTestSuffGaussian θ = ν.withDensity (p θ) := fun θ ↦ by
    rw [tTestSuffGaussian_eq_comap_withDensity θ, show ν = μ.withDensity w from rfl,
      ← withDensity_mul μ hw_meas (hp_meas θ)]
    congr 1; funext x; simp only [Pi.mul_apply, w, p, g, h, tTestSuffStatistic_apply]
    have hss : 0 < sampleSumSqDev x.1 / 2 := div_pos (sampleSumSqDev_pos_of_suffSpace x) two_pos
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.sq_sqrt hss.le]
    field_simp [hss.ne', (sampleSumSqDev_pos_of_suffSpace x).ne', (abs_pos.mpr x.2.1).ne',
      θ.2.2.ne']
    exact (div_self (sampleSumSqDev_pos_of_suffSpace x).ne').symm
  have hp_pos_all : ∀ θ x, 0 < p θ x := fun θ x ↦ by
    dsimp only [p, g, h, tTestSuffStatistic_apply]
    have hss : 0 < sampleSumSqDev x.1 / 2 := div_pos (sampleSumSqDev_pos_of_suffSpace x) two_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by
      have h1 : 0 < Real.sqrt (sampleSumSqDev x.1 / 2) ^ 2 := by rw [Real.sq_sqrt hss.le]; exact hss
      have h2 : 0 < (2 * π * θ.2.1 ^ 2)⁻¹ :=
        inv_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (pow_pos θ.2.2 2))
      exact mul_pos (mul_pos h1 h2) (Real.exp_pos _))).ne'
      (ENNReal.ofReal_pos.mpr (div_pos (sq_pos_of_pos (abs_pos.mpr x.2.1)) hss)).ne'
  have hP_ac_all : ∀ θ₁ θ₀, tTestSuffGaussian θ₁ ≪ tTestSuffGaussian θ₀ := fun θ₁ θ₀ ↦ by
    have hν_ac : ν ≪ tTestSuffGaussian θ₀ := by
      rw [hP_dens θ₀]; refine Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_
      rw [withDensity_apply _ hA, lintegral_eq_zero_iff (hp_meas θ₀)] at h0
      have hbot : ∀ᵐ x ∂(ν.restrict A), False := h0.mono fun x hx ↦ (hp_pos_all θ₀ x).ne' hx
      simpa [ae_iff, Measure.restrict_apply_univ] using hbot
    exact (hP_dens θ₁ ▸ withDensity_absolutelyContinuous ν (p θ₁)).trans hν_ac
  have h_ac_mX : ∀ θ₁ θ₀, (tTestSuffGaussian θ₁).map mX ≪ (tTestSuffGaussian θ₀).map mX :=
    fun θ₁ θ₀ ↦ (hP_ac_all θ₁ θ₀).map hmX_meas
  have hstein := stein_invariantly_sufficient_locallyCompact hfreeX hfreeS hmX_meas hmX_max
    hmS_meas hmS_max measurable_tTestSuffStatistic tTestSuffStatistic_smul h_ac_mX hp_meas hP_dens
    hp_shift hg_meas hg_shift (fun _ _ ↦ rfl) hh_pos hh_fin
  have hkl_eq := maxInv_suff_klDiv_eq_locallyCompact hfreeX hfreeS hmX_meas hmX_max hmS_meas hmS_max
    measurable_tTestSuffStatistic tTestSuffStatistic_smul hp_meas hP_dens hp_shift hg_meas hg_shift
    (fun _ _ ↦ rfl) hh_pos hh_fin h_ac_mX (1, 1) (0, 1)
  have hmT_eq : mT = tTestEffectSize ∘ tTestSuffStatistic :=
    funext fun x ↦ (tTestEffectSize_tTestSuffStatistic x).symm
  have hmomX : Integrable (fun x ↦ |llr (tTestSuffGaussian (1, 1)) (tTestSuffGaussian (0, 1)) x| ^
      (1 + (1 : ℝ))) (tTestSuffGaussian (1, 1)) := by
    have hpi : ∀ μ₀ : ℝ, tTestGaussianMeasure 1 (μ₀, 1) =
        Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₀ 1 := fun μ₀ ↦ by
      rw [tTestGaussianMeasure_def]; congr 1; funext _; congr 1; ext; simp
    have h10 : tTestGaussianMeasure 1 (1, 1) ≪ tTestGaussianMeasure 1 (0, 1) := by
      rw [hpi 1, hpi 0]
      have h12 : gaussianReal 1 1 ≪ gaussianReal 0 1 :=
        (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
          (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
      let he := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
      have hm : ∀ μ₀ : ℝ, (Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₀ 1) =
          ((gaussianReal μ₀ 1).prod (gaussianReal μ₀ 1)).map he.symm := fun μ₀ ↦
        (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal μ₀ 1)).symm.map_eq.symm
      rw [hm 1, hm 0]; exact (h12.prod h12).map he.symm.measurable
    have hmom_full : Integrable (fun x ↦ |llr (tTestGaussianMeasure 1 (1, 1))
        (tTestGaussianMeasure 1 (0, 1)) x| ^ (1 + (1 : ℝ))) (tTestGaussianMeasure 1 (1, 1)) := by
      rw [hpi 1, hpi 0]
      let L : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1 - 1
      have hL_meas : Measurable L :=
        ((measurable_pi_apply 0).add (measurable_pi_apply 1)).sub measurable_const
      have hgL : Measurable (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (Real.exp (L x))) :=
        ENNReal.measurable_ofReal.comp hL_meas.exp
      have hP1P0 : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) =
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).withDensity
            (fun x ↦ ENNReal.ofReal (Real.exp (L x))) := by
        have h0 := tTestGaussian_eq_withDensity_prod (0, 1)
        have h1 := tTestGaussian_eq_withDensity_prod (1, 1)
        rw [hpi 0] at h0; rw [hpi 1] at h1
        have hmp0 : Measurable (fun x : Fin 2 → ℝ ↦ ∏ i : Fin 2,
            gaussianPDF (0, (1 : ScaleGroup)).1
              (NNReal.mk ((0, (1 : ScaleGroup)).2.1 ^ 2) (sq_nonneg _)) (x i)) :=
          Finset.measurable_prod _ fun i _ ↦
            (measurable_gaussianPDF _ _).comp (measurable_pi_apply i)
        rw [h1, h0, ← withDensity_mul volume hmp0 hgL]
        congr 1; funext x; dsimp only [Pi.mul_apply, L]
        rw [prod_gaussianPDF_eq_suff (1, 1) x, prod_gaussianPDF_eq_suff (0, 1) x,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [show (1 : ScaleGroup).1 = 1 from rfl, one_pow, mul_one, div_one, sub_zero,
          sampleMean_apply, sampleSumSqDev_apply, Fin.sum_univ_two, Fintype.card_fin]
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hllr : llr (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1)
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =ᵐ[Measure.pi fun _ : Fin 2 ↦
            gaussianReal 1 1] L := by
        have hac' : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) ≪
            (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by rwa [← hpi 1, ← hpi 0]
        filter_upwards [hac'.ae_le (hP1P0.symm ▸ Measure.rnDeriv_withDensity _ hgL)] with x hx
        simp only [llr_def, hx, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
      have hcoord : ∀ i : Fin 2,
          MemLp (fun x : Fin 2 → ℝ ↦ x i) 2 (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) :=
        fun i ↦ by
          have hmp := (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 1 1) i).map_eq
          exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
            (measurable_pi_apply i).aemeasurable).mp (hmp.symm ▸ memLp_id_gaussianReal 2)
      have hL2 : Integrable (fun x ↦ |L x| ^ (1 + (1 : ℝ)))
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1) := by
        simpa [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs] using
          (((hcoord 0).add (hcoord 1)).sub (memLp_const 1)).integrable_sq
      exact hL2.congr (hllr.mono fun x hx ↦ by simp [hx])
    have hmom' : Integrable (fun y ↦ |llr ((tTestSuffGaussian (1, 1)).map Subtype.val)
        ((tTestSuffGaussian (0, 1)).map Subtype.val) y| ^ (1 + (1 : ℝ)))
        ((tTestSuffGaussian (1, 1)).map Subtype.val) := by
      rwa [map_val_tTestSuffGaussian (1, 1), map_val_tTestSuffGaussian (0, 1)]
    refine ((integrable_map_measure ((continuous_abs.measurable.comp
      (measurable_llr _ _)).pow_const (1 + (1 : ℝ))).aestronglyMeasurable
      hemb.measurable.aemeasurable).mp hmom').congr ?_
    filter_upwards [(hP_ac_all (1, 1) (0, 1)).ae_le
      (hemb.rnDeriv_map (tTestSuffGaussian (1, 1)) (tTestSuffGaussian (0, 1)))] with _ hx
    exact congrArg (fun r ↦ |Real.log r.toReal| ^ (1 + (1 : ℝ))) hx
  have hcor := eStatistic_sufficiency_locallyCompact hfreeX hfreeS hmX_meas hmX_max hmS_meas hmS_max
    measurable_tTestSuffStatistic tTestSuffStatistic_smul hp_meas hP_dens hp_shift hg_meas hg_shift
    (fun _ _ ↦ rfl) hh_pos hh_fin h_ac_mX (1, 1) (0, 1)
    (isGroupInvariantKernel_tTestSuffKernel _) (isGroupInvariantKernel_tTestSuffKernel _)
    (tTestSuffKernel_one _) (tTestSuffKernel_one _) (hP_ac_all (1, 1) (0, 1)) zero_lt_one hmomX
  obtain ⟨hrn_ae, hgrow, hregrow, hobj⟩ := hcor
  have hmT_meas : Measurable mT := hmS_meas.comp measurable_tTestSuffStatistic
  have hne : (κ₁ 1).map mT ≠ (κ₀ 1).map mT := by
    intro heq
    have hEqS := congrArg (fun ρ : Measure ℝ ↦ ρ (Ioi 0)) heq
    have heval : ∀ μ₀ : ℝ,
        (tTestSuffGaussian (μ₀, 1)).map mT (Ioi 0) = gaussianReal μ₀ (1 / 2) (Ioi 0) :=
      fun μ₀ ↦ by
        have hpre : mT ⁻¹' Ioi 0 = Subtype.val ⁻¹' (sampleMean ⁻¹' Ioi 0) := by
          ext x
          have hpos : 0 < Real.sqrt (sampleSumSqDev x.1 / 2) :=
            Real.sqrt_pos.mpr (div_pos (sampleSumSqDev_pos_of_suffSpace x) two_pos)
          simp only [mem_preimage, mem_Ioi, mT, tTestStatistic_apply, one_add_one_eq_two,
            Nat.cast_ofNat, div_pos_iff_of_pos_right hpos]
        have hmean_meas : Measurable (sampleMean : (Fin 2 → ℝ) → ℝ) := by
          rw [sampleMean_def]; fun_prop
        rw [Measure.map_apply hmT_meas measurableSet_Ioi, hpre,
          ← Measure.map_apply hemb.measurable (hmean_meas measurableSet_Ioi),
          map_val_tTestSuffGaussian (μ₀, 1), ← Measure.map_apply hmean_meas measurableSet_Ioi]
        have hpi : tTestGaussianMeasure 1 (μ₀, 1) =
            Measure.pi fun _ : Fin 2 ↦ gaussianReal μ₀ 1 := by
          rw [tTestGaussianMeasure_def]; congr 1; funext _; congr 1; ext; simp
        have hlaw :=
          (hasLaw_sampleMean_pi_gaussianReal (ι := Fin 2) μ₀ (σ := (1 : ℝ)) zero_lt_one).map_eq
        have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by ext; simp
        have hv2 : (⟨(1 : ℝ) ^ 2 / ↑(Fintype.card (Fin 2)), by positivity⟩ : ℝ≥0) = 1 / 2 := by
          ext; simp [Fintype.card_fin]; rfl
        rw [hv1, hv2] at hlaw
        rw [hpi]; exact congrArg (fun ρ : Measure ℝ ↦ ρ (Ioi 0)) hlaw
    rw [tTestSuffKernel_one, tTestSuffKernel_one, heval 1, heval 0] at hEqS
    have hshift : gaussianReal 1 (1 / 2) (Ioi 0) = gaussianReal 0 (1 / 2) (Ioi (-1)) := by
      have hadd := gaussianReal_map_add_const (μ := 0) (v := (1 / 2 : ℝ≥0)) 1
      rw [zero_add] at hadd
      rw [← hadd, Measure.map_apply (measurable_add_const (1 : ℝ)) measurableSet_Ioi]
      congr 1; ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro <;> linarith
    have hsplit : Ioi (-1 : ℝ) = Ioi 0 ∪ Ioc (-1) 0 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ (lt_or_ge 0 t).imp id fun ht ↦ ⟨h, ht⟩,
        fun h ↦ h.elim (fun ht ↦ by linarith) fun h ↦ h.1⟩
    have hdisj : Disjoint (Ioi (0 : ℝ)) (Ioc (-1) 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1
    rw [hshift, hsplit, measure_union hdisj measurableSet_Ioc] at hEqS
    have hzero : gaussianReal 0 (1 / 2) (Ioc (-1) 0) = 0 := by
      by_contra hne0; exact (ENNReal.lt_add_right (measure_ne_top _ _) hne0).ne hEqS.symm
    have _ : (gaussianReal 0 (1 / 2)).IsOpenPosMeasure :=
      (gaussianReal_absolutelyContinuous' 0 (by norm_num)).isOpenPosMeasure
    exact (isOpen_Ioo.measure_pos _ ⟨-1 / 2, by norm_num, by norm_num⟩).ne'
      (measure_mono_null Ioo_subset_Ioc_self hzero)
  have hmomT :=
    integrable_abs_llr_map_rpow_aux (hP_ac_all (1, 1) (0, 1)) hmT_meas zero_lt_one hmomX
  have hfinT := (klDiv_ne_top_of_integrable_abs_llr_rpow
    ((hP_ac_all (1, 1) (0, 1)).map hmT_meas) zero_lt_one hmomT).2.1
  have hpos_obj : 0 < growObjective κ₁ T_t := by
    rw [show T_t = fun x ↦ (((κ₁ 1).map (tTestEffectSize ∘ tTestSuffStatistic)).rnDeriv
        ((κ₀ 1).map (tTestEffectSize ∘ tTestSuffStatistic))
        (tTestEffectSize (tTestSuffStatistic x))).toReal by funext x; simp [T_t, hmT_eq], hobj]
    have hne' : (κ₁ 1).map (tTestEffectSize ∘ tTestSuffStatistic) ≠
        (κ₀ 1).map (tTestEffectSize ∘ tTestSuffStatistic) := by rwa [← hmT_eq]
    have hfinT' : klDiv ((κ₁ 1).map (tTestEffectSize ∘ tTestSuffStatistic))
        ((κ₀ 1).map (tTestEffectSize ∘ tTestSuffStatistic)) ≠ ⊤ := by
      rwa [← hmT_eq, tTestSuffKernel_one, tTestSuffKernel_one]
    exact ENNReal.toReal_pos (fun h0 ↦ hne' (klDiv_eq_zero_iff.mp h0)) hfinT'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpos_obj⟩
  · obtain ⟨f, hf_meas, hf_comp, hsuff⟩ := hstein
    exact ⟨f, hf_meas, fun x ↦ (hf_comp x).trans (tTestEffectSize_tTestSuffStatistic x), hsuff⟩
  · dsimp only [κ₀, κ₁]; simpa only [tTestSuffKernel_one, ← hmT_eq] using hkl_eq
  · simpa only [← hmT_eq, tTestEffectSize_tTestSuffStatistic] using hrn_ae
  · simpa only [← hmT_eq, tTestEffectSize_tTestSuffStatistic] using hgrow
  · simpa only [← hmT_eq, tTestEffectSize_tTestSuffStatistic] using hregrow
  · simpa only [← hmT_eq, tTestEffectSize_tTestSuffStatistic] using hobj

end ScaleTTestSteinWitness

end Papers.arxiv_2208_07610
