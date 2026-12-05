module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Fedor Petrov, "A
   combinatorial proof of the Burdzy-Pitman conjecture", arXiv:2204.07219,
   https://arxiv.org/abs/2204.07219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07219.BurdzyPitman

/-!
# Coherent and Coherent Independent Joint Distributions on `ℝ × ℝ` (`arXiv:2204.07219`)

Properties and sharp spread supremum for coherent joint distributions (`IsCoherentDist`) and
coherent independent joint distributions (`IsCoherentIndepDist`) on $\mathbb{R} \times \mathbb{R}$,
formalizing Section 1 (lines 64–79) of Stanisław Cichomski and Fedor Petrov, *"A combinatorial proof
of the Burdzy–Pitman conjecture"* (`BiPv2.tex`).

## Main declarations

- `Papers.«arxiv-2204.07219».IsCoherentDist.isProbabilityMeasure`: every coherent joint distribution
  on `ℝ × ℝ` is a probability measure.
- `Papers.«arxiv-2204.07219».IsCoherentDist.ae_mem_Icc_prod`: every coherent joint distribution is
  supported almost everywhere on `[0, 1] ×ˢ [0, 1]`.
- `Papers.«arxiv-2204.07219».IsCoherentIndepDist.isCoherentDist`: every coherent independent joint
  distribution is a coherent joint distribution.
- `Papers.«arxiv-2204.07219».IsCoherentIndepDist.isProbabilityMeasure`: every coherent independent
  joint distribution is a probability measure.
- `Papers.«arxiv-2204.07219».IsCoherentIndepDist.eq_prod_marginals`: every coherent independent
  joint distribution factors as the product of its marginals.
- `Papers.«arxiv-2204.07219».IsCoherentIndepDist.measureReal_abs_sub_ge_le`: sharp
  `2 * δ * (1 - δ)` tail bound for every coherent independent joint distribution when
  `δ ∈ (1 / 2, 1]`.
- `Papers.«arxiv-2204.07219».sSup_measureReal_abs_sub_ge_isCoherentIndepDist`: literal supremum
  `2 * δ * (1 - δ)` over all coherent independent joint distributions on `ℝ × ℝ`.
-/

public section

namespace Papers.arxiv_2204_07219

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma measurableSet_abs_sub_ge (δ : ℝ) :
    MeasurableSet {p : ℝ × ℝ | δ ≤ |p.1 - p.2|} :=
  (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs).measurableSet

/-- Every coherent joint distribution on `ℝ × ℝ` is a probability measure. -/
theorem IsCoherentDist.isProbabilityMeasure.{u} {μ : Measure (ℝ × ℝ)}
    (hμ : IsCoherentDist.{u} μ) : IsProbabilityMeasure μ := by
  rcases hμ with ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
  have := hXY.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (hXY.aemeasurable_left.prodMk hXY.aemeasurable_right)).mpr inferInstance

/-- Every coherent joint distribution on `ℝ × ℝ` is supported almost everywhere on the unit square
`Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1`. -/
theorem IsCoherentDist.ae_mem_Icc_prod.{u} {μ : Measure (ℝ × ℝ)}
    (hμ : IsCoherentDist.{u} μ) :
    ∀ᵐ p ∂μ, p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rcases hμ with ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
  exact (ae_map_iff (hXY.aemeasurable_left.prodMk hXY.aemeasurable_right)
    (measurableSet_Icc.prod measurableSet_Icc)).mpr hXY.ae_mem_Icc

/-- Every coherent independent joint distribution is a coherent joint distribution. -/
theorem IsCoherentIndepDist.isCoherentDist.{u} {μ : Measure (ℝ × ℝ)}
    (hμ : IsCoherentIndepDist.{u} μ) : IsCoherentDist.{u} μ := by
  rcases hμ with ⟨Ω, mΩ, P, X, Y, hXY, hmap⟩
  exact ⟨Ω, mΩ, P, X, Y, hXY.isCoherentPair, hmap⟩

/-- Every coherent independent joint distribution on `ℝ × ℝ` is a probability measure. -/
theorem IsCoherentIndepDist.isProbabilityMeasure.{u} {μ : Measure (ℝ × ℝ)}
    (hμ : IsCoherentIndepDist.{u} μ) : IsProbabilityMeasure μ :=
  hμ.isCoherentDist.isProbabilityMeasure

/-- Every coherent independent joint distribution `μ` on `ℝ × ℝ` factors as the product of its two
marginal distributions `(μ.map Prod.fst).prod (μ.map Prod.snd)`. -/
theorem IsCoherentIndepDist.eq_prod_marginals.{u} {μ : Measure (ℝ × ℝ)}
    (hμ : IsCoherentIndepDist.{u} μ) :
    μ = (μ.map Prod.fst).prod (μ.map Prod.snd) := by
  rcases hμ with ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
  have := hXY.isProbabilityMeasure
  have hX := hXY.isCoherentPair.aemeasurable_left
  have hY := hXY.isCoherentPair.aemeasurable_right
  have hfst : (Measure.map (fun ω ↦ (X ω, Y ω)) P).map Prod.fst = Measure.map X P :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hX.prodMk hY)
  have hsnd : (Measure.map (fun ω ↦ (X ω, Y ω)) P).map Prod.snd = Measure.map Y P :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hX.prodMk hY)
  rw [hfst, hsnd]
  exact (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY.indepFun

/-- For every coherent independent joint distribution `μ` on `ℝ × ℝ` and every `δ ∈ (1 / 2, 1]`,
`μ.real {p : ℝ × ℝ | δ ≤ |p.1 - p.2|} ≤ 2 * δ * (1 - δ)`. -/
theorem IsCoherentIndepDist.measureReal_abs_sub_ge_le.{u} {μ : Measure (ℝ × ℝ)}
    (hμ : IsCoherentIndepDist.{u} μ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    μ.real {p : ℝ × ℝ | δ ≤ |p.1 - p.2|} ≤ 2 * δ * (1 - δ) := by
  rcases hμ with ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
  have hX := hXY.isCoherentPair.aemeasurable_left
  have hY := hXY.isCoherentPair.aemeasurable_right
  rw [measureReal_def,
    Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_abs_sub_ge δ),
    ← measureReal_def]
  exact hXY.measureReal_abs_sub_ge_le hδ

/-- Supremum of `μ.real {p : ℝ × ℝ | δ ≤ |p.1 - p.2|}` over all coherent independent joint
distributions `μ` on `ℝ × ℝ` (in universe `u`) equals `2 * δ * (1 - δ)` for every
`δ ∈ (1 / 2, 1]`. -/
theorem sSup_measureReal_abs_sub_ge_isCoherentIndepDist.{u} {δ : ℝ}
    (hδ : δ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    sSup {r : ℝ | ∃ μ : Measure (ℝ × ℝ),
      IsCoherentIndepDist.{u} μ ∧ μ.real {p : ℝ × ℝ | δ ≤ |p.1 - p.2|} = r} =
      2 * δ * (1 - δ) := by
  have hset : {r : ℝ | ∃ μ : Measure (ℝ × ℝ),
      IsCoherentIndepDist.{u} μ ∧ μ.real {p : ℝ × ℝ | δ ≤ |p.1 - p.2|} = r} =
      coherentIndepSpreadSet.{u} δ := by
    ext r
    constructor
    · rintro ⟨μ, ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩, rfl⟩
      have hX := hXY.isCoherentPair.aemeasurable_left
      have hY := hXY.isCoherentPair.aemeasurable_right
      refine ⟨Ω, mΩ, P, X, Y, hXY, ?_⟩
      symm
      rw [measureReal_def,
        Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_abs_sub_ge δ),
        ← measureReal_def]
      rfl
    · rintro ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩
      have hX := hXY.isCoherentPair.aemeasurable_left
      have hY := hXY.isCoherentPair.aemeasurable_right
      refine ⟨Measure.map (fun ω ↦ (X ω, Y ω)) P, ⟨Ω, mΩ, P, X, Y, hXY, rfl⟩, ?_⟩
      rw [measureReal_def,
        Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_abs_sub_ge δ),
        ← measureReal_def]
      rfl
  rw [hset]
  exact sSup_coherentIndepSpreadSet.{u} hδ

end Papers.arxiv_2204_07219

end
