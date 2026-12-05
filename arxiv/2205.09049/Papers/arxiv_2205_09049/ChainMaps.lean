module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09049.Probability

/-!
# Chain Maps and Pushforwards to Simpler Graphs

Formalizes Section 6 (from `\label{def:expressed}` through `\label{thm:chain maps and probability}`)
of Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph embeddings with general edge
potentials* (`arXiv:2205.09049v1`), on canonical Euclidean, multigraph, and Tjur-conditioning
carriers under standard Lean axioms:

- **Functions expressed in terms of a simpler graph**: `IsExpressedInTermsOf`, measurable section
  descent via `(homPullbackEuclidean (Fin d) f0).moorePenroseInverse`, and pushforward expectation
  identities `integral_eq_integral_map_of_eq_comp` /
  `integral_eq_integral_map_of_isExpressedInTermsOf`.
- **Chain maps and induced pullback diagrams**: `IsChainMap` (`bdy G ∘ₗ f1 = f0 ∘ₗ bdy G'`) and
  commutativity `IsChainMap.homPullbackEuclidean_comp_bdyStar` (`f1* ∘ₗ bdyStar G d = bdyStar G' d
  ∘ₗ f0*`).
- **Linear-algebraic transfer for injective equal-cycle-rank chain maps**: loop-space isomorphism
  `IsChainMap.map_loopSpace_eq`, range/comap correspondence `IsChainMap.map_range_bdyStar_eq` and
  `IsChainMap.comap_range_bdyStar_eq`, topological linear equivalence
  `chainMapIDEquiv : ID G d ≃L[ℝ] ID G' d`, projection commutation
  `IsChainMap.projIDSub_comp_pullback`, fiber pushforward
  `IsChainMap.preimage_projIDSub_eq_image`, and admissibility pushforward
  `IsAdmissibleMeasure.map_pullback`.
- **Pushforward of graph compatibility and Tjur decompositions**: `chainMap_pushforwards` and
  `chainMap_pushforwards_condDistZero`.
- **Main probability pushforward theorem and source discrepancy repair**:
  `chainMaps_and_probability_map_eq` (the unconditional measure pushforward identity),
  `IsChainMap.map_ker_bdyStar_eq` and `IsChainMap.map_ker_bdyStar_eq_iff`,
  `chainMap_invariant_reduced`, `chainMaps_and_probability`, and the explicit counterexample
  `chainMaps_erratum_counterexample`.

## Main declarations

- `Papers.arxiv_2205_09049.IsExpressedInTermsOf`,
  `Papers.arxiv_2205_09049.integral_eq_integral_map_of_eq_comp`,
  `Papers.arxiv_2205_09049.integral_eq_integral_map_of_isExpressedInTermsOf`
- `Papers.arxiv_2205_09049.IsChainMap`,
  `Papers.arxiv_2205_09049.IsChainMap.homPullbackEuclidean_comp_bdyStar`
- `Papers.arxiv_2205_09049.IsChainMap.map_loopSpace_eq`,
  `Papers.arxiv_2205_09049.IsChainMap.ker_pullback_le_range_bdyStar`,
  `Papers.arxiv_2205_09049.IsChainMap.map_range_bdyStar_eq`,
  `Papers.arxiv_2205_09049.IsChainMap.comap_range_bdyStar_eq`,
  `Papers.arxiv_2205_09049.chainMapIDEquiv`,
  `Papers.arxiv_2205_09049.IsChainMap.projIDSub_comp_pullback`,
  `Papers.arxiv_2205_09049.IsChainMap.preimage_projIDSub_eq_image`,
  `Papers.arxiv_2205_09049.IsAdmissibleMeasure.map_pullback`
- `Papers.arxiv_2205_09049.chainMap_pushforwards`,
  `Papers.arxiv_2205_09049.chainMap_pushforwards_of_connected`,
  `Papers.arxiv_2205_09049.chainMap_pushforwards_condDistZero`
- `Papers.arxiv_2205_09049.IsChainMap.map_ker_bdyStar_le`,
  `Papers.arxiv_2205_09049.IsChainMap.map_ker_bdyStar_eq`,
  `Papers.arxiv_2205_09049.IsChainMap.map_ker_bdyStar_eq_iff`,
  `Papers.arxiv_2205_09049.chainMap_orthInvariant_reduced`,
  `Papers.arxiv_2205_09049.chainMap_invariant_reduced`,
  `Papers.arxiv_2205_09049.chainMaps_and_probability_map_eq`,
  `Papers.arxiv_2205_09049.chainMaps_and_probability_starProjection_map_eq`,
  `Papers.arxiv_2205_09049.chainMaps_and_probability_integral_eq`,
  `Papers.arxiv_2205_09049.chainMaps_and_probability`,
  `Papers.arxiv_2205_09049.chainMaps_erratum_counterexample`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{def:expressed}`, `\label{prop:expectations under pushforwards}`:
  `IsExpressedInTermsOf`, `isExpressedInTermsOf_def`, `isExpressedInTermsOf_iff`,
  `integral_eq_integral_map_of_eq_comp`, `integral_eq_integral_map_of_isExpressedInTermsOf`.
- `\label{eq:diagrams}`: `IsChainMap`, `isChainMap_def`, `isChainMap_iff`,
  `IsChainMap.homPullbackEuclidean_comp_bdyStar`.
- `\label{claim:chain maps}`: `IsChainMap.map_loopSpace_eq`,
  `IsChainMap.ker_pullback_le_range_bdyStar`.
- `\label{claim:images}`: `IsChainMap.map_range_bdyStar_eq`, `IsChainMap.comap_range_bdyStar_eq`.
- `\label{claim:id isomorphism}`: `chainMapIDEquiv`, `chainMapIDEquiv_apply`.
- `\label{claim:proj f1 proj is proj f1}`: `IsChainMap.projIDSub_comp_pullback`.
- `\label{claim:fiber is pushforward of fiber}`: `IsChainMap.preimage_projIDSub_eq_image`.
- `\label{prop:chain map pushforwards}`: `IsAdmissibleMeasure.map_pullback`,
  `chainMap_pushforwards`, `chainMap_pushforwards_of_connected`,
  `chainMap_pushforwards_condDistZero`.
- `\label{claim:f0star and ker bdystar}`: `IsChainMap.map_ker_bdyStar_le`,
  `IsChainMap.map_ker_bdyStar_eq`, `IsChainMap.map_ker_bdyStar_eq_iff`.
- `\label{thm:chain maps and probability}`: `chainMap_invariant_reduced`,
  `chainMaps_and_probability_map_eq`, `chainMaps_and_probability_starProjection_map_eq`,
  `chainMaps_and_probability_integral_eq`, `chainMaps_and_probability`,
  `chainMaps_erratum_counterexample`.

## Formalization Notes

In `general-potentials.tex` (`arXiv:2205.09049v1`), the proof of
`\label{claim:f0star and ker bdystar}` asserts that `f_0(\im \bdy') \subset \im \bdy` implies
`\ker (\bdy')^* \subset f_0^*(\ker \bdy^*)`; in fact annihilator duality reverses inclusions, giving
the opposite inclusion `f_0^*(\ker \bdy^*) \subset \ker (\bdy')^*`. When `d ≥ 1` and
`\im f_0 \subset \im \bdy` (i.e. `\sum_v (f_0 x')_v = 0` for all `x' \in \VC'`, which is consistent
with injectivity of `f_0`, `f_1`, connectedness, and equal cycle rank whenever `|V'| ≤ |V| - 1`),
`f_0^*(\ker \bdy^*) = \{0\} \neq \ker (\bdy')^*`, so `\label{claim:f0star and ker bdystar}`,
translation invariance of `g'`, and the expectation identity of
`\label{thm:chain maps and probability}` can fail (see `chainMaps_erratum_counterexample`). The
pushforward measure identity `(\proj_{\im (\bdy')^{*+}} f_0^*)_\sharp \nu_G = \nu_{G'}` holds
unconditionally (`chainMaps_and_probability_map_eq`), and for `d ≥ 1` the remaining claims hold iff
`\exists x' : VC V', \sum v, f_0 x' v ≠ 0` (`IsChainMap.map_ker_bdyStar_eq_iff`).
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function InnerProductSpace Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Functions Expressed in Terms of a Simpler Graph -/

section ExpressedFunctions

/-- A function `g : VP V d → ℝ` is **expressed in terms of** a vertex-chain map
`f0 : VC V' →ₗ[ℝ] VC V` if `g = g' ∘ homPullbackEuclidean (Fin d) f0` for some
`g' : VP V' d → ℝ`. -/
def IsExpressedInTermsOf {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {d : ℕ}
    (f0 : VC V' →ₗ[ℝ] VC V) (g : VP V d → ℝ) : Prop :=
  ∃ g' : VP V' d → ℝ, g = g' ∘ homPullbackEuclidean (Fin d) f0

/-- Definitional expansion of `IsExpressedInTermsOf`. -/
theorem isExpressedInTermsOf_def {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {d : ℕ}
    (f0 : VC V' →ₗ[ℝ] VC V) (g : VP V d → ℝ) :
    IsExpressedInTermsOf f0 g =
      (∃ g' : VP V' d → ℝ, g = g' ∘ homPullbackEuclidean (Fin d) f0) := by rfl

@[simp]
theorem isExpressedInTermsOf_iff {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {d : ℕ}
    {f0 : VC V' →ₗ[ℝ] VC V} {g : VP V d → ℝ} :
    IsExpressedInTermsOf f0 g ↔
      ∃ g' : VP V' d → ℝ, g = g' ∘ homPullbackEuclidean (Fin d) f0 := Iff.rfl

/-- If `f0 : VC V' →ₗ[ℝ] VC V` is injective, then `homPullbackEuclidean ιW f0` is surjective. -/
theorem surjective_homPullbackEuclidean_of_injective (ιW : Type*)
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    {f : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV} (hf : Function.Injective f) :
    Function.Surjective (homPullbackEuclidean ιW f) := by
  rw [homPullbackEuclidean_def]
  exact ((homEuclideanEquiv ιU ιW).symm.surjective).comp
    ((surjective_homPullback_of_injective hf).comp (homEuclideanEquiv ιV ιW).surjective)

/-- When `f0` is injective, `(homPullbackEuclidean (Fin d) f0).moorePenroseInverse` is a right
inverse of `homPullbackEuclidean (Fin d) f0`. -/
theorem homPullbackEuclidean_comp_moorePenroseInverse_of_injective (ιW : Type*) [Fintype ιW]
    {ιU ιV : Type*} [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV]
    {f : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV} (hf : Function.Injective f) :
    homPullbackEuclidean ιW f ∘ₗ (homPullbackEuclidean ιW f).moorePenroseInverse =
      LinearMap.id := by
  ext1 X
  obtain ⟨Y, rfl⟩ := surjective_homPullbackEuclidean_of_injective ιW hf X
  exact (homPullbackEuclidean ιW f).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply Y

/-- If `f0` is injective and `g = g' ∘ homPullbackEuclidean (Fin d) f0` is measurable, then `g'`
is measurable (via the continuous linear right inverse `(f0*).moorePenroseInverse`). -/
theorem measurable_of_eq_comp_pullback {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {d : ℕ} {f0 : VC V' →ₗ[ℝ] VC V}
    (hf0 : Function.Injective f0) {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0) (hg_meas : Measurable g) :
    Measurable g' := by
  let T := homPullbackEuclidean (Fin d) f0
  have hsec : T ∘ₗ T.moorePenroseInverse = LinearMap.id :=
    homPullbackEuclidean_comp_moorePenroseInverse_of_injective (Fin d) hf0
  have hg'_eq : g' = g ∘ T.moorePenroseInverse := by
    ext X'
    have hTX' : T (T.moorePenroseInverse X') = X' := LinearMap.congr_fun hsec X'
    rw [Function.comp_apply, hg, Function.comp_apply]
    change g' X' = g' (T (T.moorePenroseInverse X'))
    rw [hTX']
  rw [hg'_eq]
  exact hg_meas.comp (LinearMap.continuous_of_finiteDimensional T.moorePenroseInverse).measurable

/-- Integrability equivalence under `homPullbackEuclidean (Fin d) f0` for measurable `g'`. -/
theorem integrable_comp_pullback_iff {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {d : ℕ} (f0 : VC V' →ₗ[ℝ] VC V)
    (ν : Measure (VP V d)) {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0) (hg'_meas : Measurable g') :
    Integrable g ν ↔ Integrable g' (ν.map (homPullbackEuclidean (Fin d) f0)) := by
  let T := homPullbackEuclidean (Fin d) f0
  have hT_meas : AEMeasurable T ν :=
    (LinearMap.continuous_of_finiteDimensional T).aemeasurable
  rw [hg]
  exact (integrable_map_measure hg'_meas.aestronglyMeasurable hT_meas).symm

/-- Pushforward expectation identity for `g = g' ∘ homPullbackEuclidean (Fin d) f0` when `g'` is
measurable. -/
theorem integral_eq_integral_map_of_eq_comp {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {d : ℕ} (f0 : VC V' →ₗ[ℝ] VC V)
    (ν : Measure (VP V d)) {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0) (hg'_meas : Measurable g') :
    ∫ X, g X ∂ν = ∫ X', g' X' ∂(ν.map (homPullbackEuclidean (Fin d) f0)) := by
  let T := homPullbackEuclidean (Fin d) f0
  have hT_meas : AEMeasurable T ν :=
    (LinearMap.continuous_of_finiteDimensional T).aemeasurable
  rw [hg]
  exact (integral_map hT_meas hg'_meas.aestronglyMeasurable).symm

/-- Pushforward expectation identity and integrability transfer for
`g = g' ∘ homPullbackEuclidean (Fin d) f0` when `f0` is injective and `g` is measurable. -/
theorem integral_eq_integral_map_of_eq_comp_of_injective {V V' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] {d : ℕ}
    {f0 : VC V' →ₗ[ℝ] VC V} (hf0 : Function.Injective f0) (ν : Measure (VP V d))
    {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0) (hg_meas : Measurable g) :
    Measurable g' ∧
      (Integrable g ν ↔ Integrable g' (ν.map (homPullbackEuclidean (Fin d) f0))) ∧
      ∫ X, g X ∂ν = ∫ X', g' X' ∂(ν.map (homPullbackEuclidean (Fin d) f0)) := by
  have hg'_meas : Measurable g' := measurable_of_eq_comp_pullback hf0 hg hg_meas
  exact ⟨hg'_meas, integrable_comp_pullback_iff f0 ν hg hg'_meas,
    integral_eq_integral_map_of_eq_comp f0 ν hg hg'_meas⟩

/-- Existential pushforward expectation identity when `IsExpressedInTermsOf f0 g` holds with
injective `f0` and measurable `g`. -/
theorem integral_eq_integral_map_of_isExpressedInTermsOf {V V' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] {d : ℕ}
    {f0 : VC V' →ₗ[ℝ] VC V} (hf0 : Function.Injective f0) (ν : Measure (VP V d))
    {g : VP V d → ℝ} (hexp : IsExpressedInTermsOf f0 g) (hg_meas : Measurable g) :
    ∃ g' : VP V' d → ℝ,
      g = g' ∘ homPullbackEuclidean (Fin d) f0 ∧
      Measurable g' ∧
      (Integrable g ν ↔ Integrable g' (ν.map (homPullbackEuclidean (Fin d) f0))) ∧
      ∫ X, g X ∂ν = ∫ X', g' X' ∂(ν.map (homPullbackEuclidean (Fin d) f0)) := by
  obtain ⟨g', hg⟩ := hexp
  exact ⟨g', hg, integral_eq_integral_map_of_eq_comp_of_injective hf0 ν hg hg_meas⟩

end ExpressedFunctions

/-! ### Chain Maps and Induced Pullback Diagrams -/

section ChainMapDefs

/-- A pair of linear maps `f0 : VC V' →ₗ[ℝ] VC V` and `f1 : EC E' →ₗ[ℝ] EC E` is a **chain map**
from `G'` to `G` if `bdy G ∘ₗ f1 = f0 ∘ₗ bdy G'`. -/
def IsChainMap {V E V' E' : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (G : DirectedMultigraph V E) (G' : DirectedMultigraph V' E')
    (f0 : VC V' →ₗ[ℝ] VC V) (f1 : EC E' →ₗ[ℝ] EC E) : Prop :=
  bdy G ∘ₗ f1 = f0 ∘ₗ bdy G'

/-- Definitional expansion of `IsChainMap`. -/
theorem isChainMap_def {V E V' E' : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (G : DirectedMultigraph V E) (G' : DirectedMultigraph V' E')
    (f0 : VC V' →ₗ[ℝ] VC V) (f1 : EC E' →ₗ[ℝ] EC E) :
    IsChainMap G G' f0 f1 = (bdy G ∘ₗ f1 = f0 ∘ₗ bdy G') := by rfl

@[simp]
theorem isChainMap_iff {V E V' E' : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E} :
    IsChainMap G G' f0 f1 ↔ bdy G ∘ₗ f1 = f0 ∘ₗ bdy G' := Iff.rfl

/-- Contravariant diagram commutation `f1* ∘ₗ bdyStar G d = bdyStar G' d ∘ₗ f0*`. -/
theorem IsChainMap.homPullbackEuclidean_comp_bdyStar {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1) (d : ℕ) :
    homPullbackEuclidean (Fin d) f1 ∘ₗ bdyStar G d =
      bdyStar G' d ∘ₗ homPullbackEuclidean (Fin d) f0 := by
  rw [bdyStar_def, bdyStar_def, ← homPullbackEuclidean_comp, ← homPullbackEuclidean_comp,
    isChainMap_iff.mp hchain]

end ChainMapDefs

/-! ### Linear-Algebraic Claims for Injective Equal-Cycle-Rank Chain Maps -/

section ChainMapLinearAlgebra

/-- Two connected directed multigraphs satisfying `|E| - |V| + 1 = |E'| - |V'| + 1` have equal
cyclomatic numbers. -/
theorem cyclomaticNumber_eq_of_connected {V E V' E' : Type*}
    [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (hconn : G.toGraph.Connected) (hconn' : G'.toGraph.Connected)
    (hcyc : (Fintype.card E : ℤ) - Fintype.card V + 1 =
      (Fintype.card E' : ℤ) - Fintype.card V' + 1) :
    G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber := by
  classical
  have h1 := finrank_loopSpace_cast_int_of_connected hconn
  have h2 := finrank_loopSpace_cast_int_of_connected hconn'
  rw [finrank_loopSpace_eq_cyclomaticNumber] at h1 h2
  omega

/-- For an injective equal-cycle-rank chain map, `f1` maps `loopSpace G'` onto `loopSpace G`
(`\label{claim:chain maps}`, first assertion). -/
theorem IsChainMap.map_loopSpace_eq {V E V' E' : Type*}
    [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Finite V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf1 : Function.Injective f1) :
    Submodule.map f1 (loopSpace G') = loopSpace G := by
  have hle : Submodule.map f1 (loopSpace G') ≤ loopSpace G := by
    rintro _ ⟨w', hw', rfl⟩
    rw [SetLike.mem_coe, mem_loopSpace] at hw'
    rw [mem_loopSpace]
    have hcomp := LinearMap.congr_fun (isChainMap_iff.mp hchain) w'
    simp only [LinearMap.comp_apply] at hcomp
    rw [hcomp, hw', map_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [((loopSpace G').equivMapOfInjective f1 hf1).finrank_eq.symm,
    finrank_loopSpace_eq_cyclomaticNumber, finrank_loopSpace_eq_cyclomaticNumber, hcyc]

/-- For an injective equal-cycle-rank chain map, `ker (f1*) ≤ range (bdyStar G d)`
(`\label{claim:chain maps}`, second assertion). -/
theorem IsChainMap.ker_pullback_le_range_bdyStar {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Finite V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf1 : Function.Injective f1) (d : ℕ) :
    LinearMap.ker (homPullbackEuclidean (Fin d) f1) ≤ LinearMap.range (bdyStar G d) := by
  intro W hW
  rw [← SetLike.mem_coe, range_bdyStar_eq, Set.mem_ofPred_eq]
  intro u hu
  rw [← hchain.map_loopSpace_eq hcyc hf1, Submodule.mem_map] at hu
  obtain ⟨u', _, rfl⟩ := hu
  have heq : homPullbackEuclidean (Fin d) f1 W = 0 := LinearMap.mem_ker.mp hW
  have hpull : edEquivHom E d W (f1 u') =
      edEquivHom E' d (homPullbackEuclidean (Fin d) f1 W) u' := by
    rw [edEquivHom_def, edEquivHom_def, homEuclideanEquiv_homPullbackEuclidean,
      homPullback_apply_apply]
  rw [hpull, heq, map_zero, LinearMap.zero_apply]

/-- For a chain map with `f0` injective, `f1*` maps `range (bdyStar G d)` onto
`range (bdyStar G' d)` (`\label{claim:images}`, first assertion). -/
theorem IsChainMap.map_range_bdyStar_eq {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1) (hf0 : Function.Injective f0) (d : ℕ) :
    Submodule.map (homPullbackEuclidean (Fin d) f1) (LinearMap.range (bdyStar G d)) =
      LinearMap.range (bdyStar G' d) := by
  ext Y'
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    refine ⟨homPullbackEuclidean (Fin d) f0 X, ?_⟩
    exact (LinearMap.congr_fun (hchain.homPullbackEuclidean_comp_bdyStar d) X).symm
  · rintro ⟨X', rfl⟩
    obtain ⟨X, rfl⟩ := surjective_homPullbackEuclidean_of_injective (Fin d) hf0 X'
    refine ⟨bdyStar G d X, ⟨X, rfl⟩, ?_⟩
    exact LinearMap.congr_fun (hchain.homPullbackEuclidean_comp_bdyStar d) X

/-- For an injective equal-cycle-rank chain map, the preimage `(f1*)⁻¹(range (bdyStar G' d))`
equals `range (bdyStar G d)` (`\label{claim:images}`, second assertion). -/
theorem IsChainMap.comap_range_bdyStar_eq {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1) (d : ℕ) :
    (LinearMap.range (bdyStar G' d)).comap (homPullbackEuclidean (Fin d) f1) =
      LinearMap.range (bdyStar G d) := by
  ext W
  rw [Submodule.mem_comap]
  constructor
  · intro hW
    rw [← hchain.map_range_bdyStar_eq hf0 d, Submodule.mem_map] at hW
    obtain ⟨W₀, hW₀, hW₀_eq⟩ := hW
    have hdiff : W₀ - W ∈ LinearMap.ker (homPullbackEuclidean (Fin d) f1) := by
      rw [LinearMap.mem_ker, map_sub, hW₀_eq, sub_self]
    have hdiff_range := hchain.ker_pullback_le_range_bdyStar hcyc hf1 d hdiff
    simpa using Submodule.sub_mem _ hW₀ hdiff_range
  · rintro ⟨X, rfl⟩
    refine ⟨homPullbackEuclidean (Fin d) f0 X, ?_⟩
    exact (LinearMap.congr_fun (hchain.homPullbackEuclidean_comp_bdyStar d) X).symm

/-- Linear homeomorphism `ID G d ≃L[ℝ] ID G' d` given by `W ↦ projIDSub G' d (f1* W)` for an
injective equal-cycle-rank chain map. -/
noncomputable def chainMapIDEquiv {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (G : DirectedMultigraph V E) (G' : DirectedMultigraph V' E')
    (f0 : VC V' →ₗ[ℝ] VC V) (f1 : EC E' →ₗ[ℝ] EC E)
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1) (d : ℕ) :
    ID G d ≃L[ℝ] ID G' d :=
  let φ : ID G d →ₗ[ℝ] ID G' d :=
    (projIDSub G' d).toLinearMap ∘ₗ homPullbackEuclidean (Fin d) f1 ∘ₗ (ID G d).subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro W hW
    have hproj0 : projIDSub G' d (homPullbackEuclidean (Fin d) f1 (W : ED E d)) = 0 :=
      LinearMap.mem_ker.mp hW
    have hker : homPullbackEuclidean (Fin d) f1 (W : ED E d) ∈ LinearMap.ker (projID G' d) := by
      rw [LinearMap.mem_ker, ← coe_projIDSub_apply, hproj0, ZeroMemClass.coe_zero]
    rw [ker_projID_eq_range_bdyStar] at hker
    have hmem_range : (W : ED E d) ∈ LinearMap.range (bdyStar G d) :=
      (SetLike.ext_iff.mp (hchain.comap_range_bdyStar_eq hcyc hf0 hf1 d) (W : ED E d)).mp hker
    rw [← orthogonal_ID] at hmem_range
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp
      ((Submodule.inf_orthogonal_eq_bot (ID G d)).le ⟨W.2, hmem_range⟩))
  have hfin : Module.finrank ℝ (ID G d) = Module.finrank ℝ (ID G' d) := by
    rw [finrank_ID_eq, finrank_ID_eq, hcyc]
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  let e : ID G d ≃ₗ[ℝ] ID G' d := LinearEquiv.ofBijective φ hbij
  { toLinearEquiv := e
    continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap }

@[simp]
theorem chainMapIDEquiv_apply {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    (G : DirectedMultigraph V E) (G' : DirectedMultigraph V' E')
    (f0 : VC V' →ₗ[ℝ] VC V) (f1 : EC E' →ₗ[ℝ] EC E)
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1) (d : ℕ)
    (W : ID G d) :
    chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d W =
      projIDSub G' d (homPullbackEuclidean (Fin d) f1 (W : ED E d)) := by rfl

/-- Projection commutation `projIDSub G' d (f1* W) = chainMapIDEquiv (projIDSub G d W)`. -/
theorem IsChainMap.projIDSub_comp_pullback {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1) (d : ℕ)
    (W : ED E d) :
    projIDSub G' d (homPullbackEuclidean (Fin d) f1 W) =
      chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d (projIDSub G d W) := by
  have hsub : W - (projIDSub G d W : ED E d) ∈ LinearMap.range (bdyStar G d) := by
    rw [coe_projIDSub_apply]
    exact sub_projID_mem_range_bdyStar G d W
  have himg : homPullbackEuclidean (Fin d) f1 (W - (projIDSub G d W : ED E d)) ∈
      LinearMap.range (bdyStar G' d) := by
    rw [← hchain.map_range_bdyStar_eq hf0 d]
    exact ⟨_, hsub, rfl⟩
  rw [← ker_projID_eq_range_bdyStar, LinearMap.mem_ker, map_sub, map_sub] at himg
  ext1
  rw [coe_projIDSub_apply, chainMapIDEquiv_apply, coe_projIDSub_apply]
  exact sub_eq_zero.mp himg

/-- Fiber pushforward identity
`projIDSub G' d ⁻¹' {chainMapIDEquiv W} = f1* '' (projIDSub G d ⁻¹' {W})`. -/
theorem IsChainMap.preimage_projIDSub_eq_image {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1) (d : ℕ)
    (W : ID G d) :
    projIDSub G' d ⁻¹' {chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d W} =
      homPullbackEuclidean (Fin d) f1 '' (projIDSub G d ⁻¹' {W}) := by
  ext Z'
  simp only [mem_preimage, mem_singleton_iff, mem_image]
  constructor
  · intro hZ'
    obtain ⟨Z, rfl⟩ := surjective_homPullbackEuclidean_of_injective (Fin d) hf1 Z'
    refine ⟨Z, ?_, rfl⟩
    rw [hchain.projIDSub_comp_pullback hcyc hf0 hf1 d Z] at hZ'
    exact (chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d).injective hZ'
  · rintro ⟨Z, hZW, rfl⟩
    rw [hchain.projIDSub_comp_pullback hcyc hf0 hf1 d Z, hZW]

/-- Pushing forward an admissible edge-displacement measure along `homPullbackEuclidean (Fin d) f1`
yields an admissible measure on `ED E' d`. -/
theorem IsAdmissibleMeasure.map_pullback {E E' : Type*}
    [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] {d : ℕ}
    {μ : Measure (ED E d)} (h : IsAdmissibleMeasure E d μ) (f1 : EC E' →ₗ[ℝ] EC E) :
    IsAdmissibleMeasure E' d (μ.map (homPullbackEuclidean (Fin d) f1)) := by
  let T : ED E d →ₗ[ℝ] ED E' d := homPullbackEuclidean (Fin d) f1
  let Tclm : ED E d →L[ℝ] ED E' d :=
    ⟨T, LinearMap.continuous_of_finiteDimensional T⟩
  have hT_cont : Continuous T := Tclm.continuous
  have _ : IsFiniteMeasure μ := h.isFiniteMeasure
  rw [isAdmissibleMeasure_iff]
  refine ⟨Measure.isFiniteMeasure_map μ T, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ, preimage_univ]
    exact h.measure_univ_pos
  · rw [integrable_map_measure continuous_norm.aestronglyMeasurable hT_cont.aemeasurable]
    refine (h.integrable_norm.const_mul ‖Tclm‖).mono'
      (continuous_norm.comp hT_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun W ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)]
    exact Tclm.le_opNorm W
  · rw [isOrthInvariantED_iff]
    intro Q
    have hcomm : (orthAct E' Q : ED E' d → ED E' d) ∘ T = T ∘ (orthAct E Q : ED E d → ED E d) :=
      funext fun W ↦ (homPullbackEuclidean_orthAct f1 Q W).symm
    rw [Measure.map_map (orthAct E' Q).continuous.measurable hT_cont.measurable, hcomm,
      ← Measure.map_map hT_cont.measurable (orthAct E Q).continuous.measurable,
      isOrthInvariantED_iff.mp h.isOrthInvariantED Q]

end ChainMapLinearAlgebra

/-! ### Pushforward of Graph Compatibility and Tjur Decompositions -/

section ChainMapPushforwards

private lemma idMeasure_map_chainMapIDEquiv {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    (d : ℕ) (μ : Measure (ED E d)) :
    idMeasure G' d (μ.map (homPullbackEuclidean (Fin d) f1)) =
      (idMeasure G d μ).map (chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d) := by
  let f1star := homPullbackEuclidean (Fin d) f1
  let φ := chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d
  have hf1_cont : Continuous f1star := LinearMap.continuous_of_finiteDimensional f1star
  have hcomm : (projIDSub G' d : ED E' d → ID G' d) ∘ f1star =
      (φ : ID G d → ID G' d) ∘ projIDSub G d :=
    funext (hchain.projIDSub_comp_pullback hcyc hf0 hf1 d)
  rw [idMeasure_def, idMeasure_def,
    Measure.map_map (projIDSub G' d).continuous.measurable hf1_cont.measurable,
    hcomm, ← Measure.map_map φ.continuous.measurable (projIDSub G d).continuous.measurable]

private lemma mem_support_map_homeomorph {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure X} (φ : X ≃ₜ Y) {y : Y} (hy : φ.symm y ∈ ν.support) :
    y ∈ (ν.map φ).support := by
  rw [Measure.mem_support_iff_forall]
  intro V hV_nhds
  obtain ⟨V₀, hV₀V, hV₀_open, hyV₀⟩ := mem_nhds_iff.mp hV_nhds
  have hpre_open : IsOpen (φ ⁻¹' V₀) := hV₀_open.preimage φ.continuous
  have hpre_mem : φ.symm y ∈ φ ⁻¹' V₀ := by simpa using hyV₀
  have hpos : 0 < ν (φ ⁻¹' V₀) :=
    (Measure.mem_support_iff_forall (φ.symm y)).mp hy (φ ⁻¹' V₀) (hpre_open.mem_nhds hpre_mem)
  have hmap_pos : 0 < (ν.map φ) V₀ := by
    rw [Measure.map_apply φ.continuous.measurable hV₀_open.measurableSet]
    exact hpos
  exact lt_of_lt_of_le hmap_pos (measure_mono hV₀V)

/-- Pushforward of graph compatibility and Tjur conditional distributions along an injective
equal-cycle-rank chain map. -/
theorem chainMap_pushforwards {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    {d : ℕ} {μ : Measure (ED E d)} (hcompat : IsGraphCompatible G d μ) :
    IsGraphCompatible G' d (μ.map (homPullbackEuclidean (Fin d) f1)) ∧
      ∃ r r' : ℝ, 0 < r ∧ 0 < r' ∧
        Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support ∧
        Metric.ball (0 : ID G' d) r' ⊆
          (idMeasure G' d (μ.map (homPullbackEuclidean (Fin d) f1))).support ∧
        ∀ W' ∈ Metric.ball (0 : ID G' d) r',
          (chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d).symm W' ∈
              Metric.ball (0 : ID G d) r ∧
            condDist G' d (μ.map (homPullbackEuclidean (Fin d) f1)) W' =
              (condDist G d μ
                ((chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d).symm W')).map
                  (homPullbackEuclidean (Fin d) f1) := by
  rw [isGraphCompatible_iff] at hcompat
  obtain ⟨hadm, r, hr, hsupp, hcond⟩ := hcompat
  have _ : IsFiniteMeasure μ := hadm.isFiniteMeasure
  have _ : IsFiniteMeasure (idMeasure G d μ) := isFiniteMeasure_idMeasure G d
  let f1star := homPullbackEuclidean (Fin d) f1
  have hf1_cont : Continuous f1star := LinearMap.continuous_of_finiteDimensional f1star
  let μ' := μ.map f1star
  have _ : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map μ f1star
  have _ : IsFiniteMeasure (idMeasure G' d μ') := isFiniteMeasure_idMeasure G' d
  have hadm' : IsAdmissibleMeasure E' d μ' := hadm.map_pullback f1
  let φ := chainMapIDEquiv G G' f0 f1 hchain hcyc hf0 hf1 d
  have hid' : idMeasure G' d μ' = (idMeasure G d μ).map φ :=
    idMeasure_map_chainMapIDEquiv hchain hcyc hf0 hf1 d μ
  have hpre_open : IsOpen (φ.symm ⁻¹' Metric.ball (0 : ID G d) r) :=
    Metric.isOpen_ball.preimage φ.symm.continuous
  have h0_pre : (0 : ID G' d) ∈ φ.symm ⁻¹' Metric.ball (0 : ID G d) r := by
    simp [Metric.mem_ball, hr]
  obtain ⟨r', hr', hr'_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
  let U : Set (ID G d) := Metric.ball (0 : ID G d) r
  let U' : Set (ID G' d) := Metric.ball (0 : ID G' d) r'
  have hsupp' : U' ⊆ (idMeasure G' d μ').support := fun W' hW' ↦ by
    rw [hid']
    exact mem_support_map_homeomorph φ.toHomeomorph (hsupp (hr'_sub hW'))
  have hdecomp : IsTjurDecomposition μ (projIDSub G d) U (condDist G d μ) (idMeasure G d μ) :=
    isTjurDecomposition_condDist Metric.isOpen_ball hsupp hcond
  let t' : ED E d → ID G' d := φ ∘ projIDSub G d
  let fam : ID G' d → Measure (ED E d) := fun W' ↦ condDist G d μ (φ.symm W')
  have hdecomp_t' : IsTjurDecomposition μ t' U' fam (idMeasure G' d μ') := by
    rw [isTjurDecomposition_iff]
    refine ⟨fun W' hW' ↦ hdecomp.isProbabilityMeasure (hr'_sub hW'),
      fun f ↦ (hdecomp.continuousOn_integral f).comp φ.symm.continuous.continuousOn
        (fun W' hW' ↦ hr'_sub hW'),
      fun W' hW' ↦ ?_, fun f ↦ ?_⟩
    · have hfib : t' ⁻¹' {W'} = projIDSub G d ⁻¹' {φ.symm W'} := by
        ext Z
        simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, t']
        constructor <;> intro hZ
        · rw [← hZ, φ.symm_apply_apply]
        · rw [hZ, φ.apply_symm_apply]
      rw [hfib]
      exact hdecomp.measure_compl_fiber_eq_zero (hr'_sub hW')
    · let B : Set (ID G d) := φ ⁻¹' U'
      have hB_open : IsOpen B := Metric.isOpen_ball.preimage φ.continuous
      have hBU : B ⊆ U := fun W hW ↦ by
        have hmem := hr'_sub hW
        simp only [mem_preimage, φ.symm_apply_apply] at hmem
        exact hmem
      have hpre_eq : t' ⁻¹' U' = projIDSub G d ⁻¹' B := rfl
      rw [hpre_eq,
        hdecomp.setIntegral_fiber_eq Metric.isOpen_ball (projIDSub G d).continuous f
          hB_open.measurableSet hBU,
        hid', Measure.restrict_map φ.continuous.measurable Metric.isOpen_ball.measurableSet]
      let Φ : ID G' d → ℝ := fun W' ↦ ∫ Z, f Z ∂fam W'
      have hΦ_cont : ContinuousOn Φ U' :=
        (hdecomp.continuousOn_integral f).comp φ.symm.continuous.continuousOn
          fun W' hW' ↦ hr'_sub hW'
      have hΦ_meas : AEStronglyMeasurable Φ (((idMeasure G d μ).restrict B).map φ) := by
        rw [← Measure.restrict_map φ.continuous.measurable Metric.isOpen_ball.measurableSet]
        exact hΦ_cont.aestronglyMeasurable Metric.isOpen_ball.measurableSet
      rw [integral_map φ.continuous.aemeasurable hΦ_meas]
      refine setIntegral_congr_fun hB_open.measurableSet fun W _ ↦ ?_
      simp [Φ, fam]
  have hdecomp' : IsTjurDecomposition μ' (projIDSub G' d) U'
      (fun W' ↦ (fam W').map f1star) (μ'.map (projIDSub G' d)) := by
    rw [← idMeasure_def]
    exact tjurDecomposition_map hf1_cont (projIDSub G' d).continuous
      (funext (hchain.projIDSub_comp_pullback hcyc hf0 hf1 d)) Metric.isOpen_ball hdecomp_t'
  have hcond' : ∀ W' ∈ U', IsTjurCondProb μ' (projIDSub G' d) W' ((fam W').map f1star) :=
    fun W' hW' ↦ hdecomp'.isTjurCondProb (projIDSub G' d).continuous Metric.isOpen_ball hW'
  have hcompat' : IsGraphCompatible G' d μ' :=
    isGraphCompatible_iff.mpr
      ⟨hadm', r', hr', hsupp', fun W' hW' ↦ ⟨(fam W').map f1star, hcond' W' hW'⟩⟩
  refine ⟨hcompat', r, r', hr, hr', hsupp, hsupp', fun W' hW' ↦ ⟨hr'_sub hW', ?_⟩⟩
  exact condDist_eq_of_isTjurCondProb (hsupp' hW') (hcond' W' hW')

/-- Connected integer-cycle-rank version of `chainMap_pushforwards`. -/
theorem chainMap_pushforwards_of_connected {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (hconn : G.toGraph.Connected) (hconn' : G'.toGraph.Connected)
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : (Fintype.card E : ℤ) - Fintype.card V + 1 =
      (Fintype.card E' : ℤ) - Fintype.card V' + 1)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    {d : ℕ} {μ : Measure (ED E d)} (hcompat : IsGraphCompatible G d μ) :
    IsGraphCompatible G' d (μ.map (homPullbackEuclidean (Fin d) f1)) ∧
      ∃ r r' : ℝ, 0 < r ∧ 0 < r' ∧
        Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support ∧
        Metric.ball (0 : ID G' d) r' ⊆
          (idMeasure G' d (μ.map (homPullbackEuclidean (Fin d) f1))).support ∧
        ∀ W' ∈ Metric.ball (0 : ID G' d) r',
          let hce := cyclomaticNumber_eq_of_connected hconn hconn' hcyc
          (chainMapIDEquiv G G' f0 f1 hchain hce hf0 hf1 d).symm W' ∈
              Metric.ball (0 : ID G d) r ∧
            condDist G' d (μ.map (homPullbackEuclidean (Fin d) f1)) W' =
              (condDist G d μ
                ((chainMapIDEquiv G G' f0 f1 hchain hce hf0 hf1 d).symm W')).map
                  (homPullbackEuclidean (Fin d) f1) :=
  chainMap_pushforwards hchain (cyclomaticNumber_eq_of_connected hconn hconn' hcyc)
    hf0 hf1 hcompat

/-- Equality of zero-fiber Tjur conditional distributions
`condDistZero G' d ((f1*)_♯ μ) = (f1*)_♯ (condDistZero G d μ)`. -/
theorem chainMap_pushforwards_condDistZero {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    {d : ℕ} {μ : Measure (ED E d)} (hcompat : IsGraphCompatible G d μ) :
    condDistZero G' d (μ.map (homPullbackEuclidean (Fin d) f1)) =
      (condDistZero G d μ).map (homPullbackEuclidean (Fin d) f1) := by
  obtain ⟨_, _, r', _, hr', _, _, hcond⟩ :=
    chainMap_pushforwards hchain hcyc hf0 hf1 hcompat
  have h0 : (0 : ID G' d) ∈ Metric.ball (0 : ID G' d) r' := Metric.mem_ball_self hr'
  have h0eq := (hcond 0 h0).2
  simpa [condDistZero_def] using h0eq

end ChainMapPushforwards

/-! ### Main Theorem on Chain Maps, Probability Pushforwards, and Source Discrepancy -/

section ChainMapProbabilityMain

/-- Unconditional inclusion `Submodule.map (f0*) (ker (bdyStar G d)) ≤ ker (bdyStar G' d)` for
any chain map (`\label{claim:f0star and ker bdystar}`, valid direction). -/
theorem IsChainMap.map_ker_bdyStar_le {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1) (d : ℕ) :
    Submodule.map (homPullbackEuclidean (Fin d) f0) (LinearMap.ker (bdyStar G d)) ≤
      LinearMap.ker (bdyStar G' d) := by
  rintro _ ⟨X, hX, rfl⟩
  rw [LinearMap.mem_ker]
  have hcomm := LinearMap.congr_fun (hchain.homPullbackEuclidean_comp_bdyStar d) X
  simp only [LinearMap.comp_apply] at hcomm
  rw [← hcomm, LinearMap.mem_ker.mp hX, map_zero]

private lemma homPullbackEuclidean_constPos_apply {V V' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (f0 : VC V' →ₗ[ℝ] VC V) (d : ℕ) (Z : EuclideanSpace ℝ (Fin d)) (kv' : Fin d × V') :
    homPullbackEuclidean (Fin d) f0 (constPos V d Z) kv' =
      Z kv'.1 * ∑ v : V, f0 (EuclideanSpace.single kv'.2 1) v := by
  rw [homPullbackEuclidean_apply]
  simp [constPos_apply, ← Finset.mul_sum]

private lemma exists_sum_single_ne_zero_of_exists_sum_ne_zero {V V' : Type*}
    [Fintype V] [Finite V'] [DecidableEq V']
    {f0 : VC V' →ₗ[ℝ] VC V} (hsum : ∃ x' : VC V', ∑ v : V, f0 x' v ≠ 0) :
    ∃ v' : V', ∑ v : V, f0 (EuclideanSpace.single v' 1) v ≠ 0 := by
  classical
  have _ : Fintype V' := Fintype.ofFinite V'
  by_contra h
  push Not at h
  obtain ⟨x', hx'⟩ := hsum
  apply hx'
  have hadj : f0.adjoint (onesVec V) = 0 := by
    ext v'
    have hv' : ⟪f0.adjoint (onesVec V), EuclideanSpace.single v' (1 : ℝ)⟫_ℝ = 0 := by
      rw [LinearMap.adjoint_inner_left, inner_onesVec_left]
      exact h v'
    simpa [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply] using hv'
  rw [← inner_onesVec_left, ← LinearMap.adjoint_inner_left, hadj, inner_zero_left]

/-- Exact sharp repair of `\label{claim:f0star and ker bdystar}`: on connected `G` and `G'`,
if `∃ x' : VC V', ∑ v, f0 x' v ≠ 0` (i.e. `¬ LinearMap.range f0 ≤ LinearMap.range (bdy G)`),
then `Submodule.map (f0*) (ker (bdyStar G d)) = ker (bdyStar G' d)`. -/
theorem IsChainMap.map_ker_bdyStar_eq {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (hconn : G.toGraph.Connected) (hconn' : G'.toGraph.Connected)
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hsum : ∃ x' : VC V', ∑ v : V, f0 x' v ≠ 0) (d : ℕ) :
    Submodule.map (homPullbackEuclidean (Fin d) f0) (LinearMap.ker (bdyStar G d)) =
      LinearMap.ker (bdyStar G' d) := by
  refine Submodule.eq_of_le_of_finrank_eq (hchain.map_ker_bdyStar_le d) ?_
  obtain ⟨v', hv'⟩ := exists_sum_single_ne_zero_of_exists_sum_ne_zero hsum
  let K := LinearMap.ker (bdyStar G d)
  let f0star := homPullbackEuclidean (Fin d) f0
  have hinj : Function.Injective (f0star.domRestrict K) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨X, hXK⟩ hX0
    have hX_const : X ∈ LinearMap.range (constPos V d) := by
      rwa [← ker_bdyStar_eq_range_constPos hconn d]
    obtain ⟨Z, rfl⟩ := hX_const
    have hZ0 : Z = 0 := by
      ext k
      have hk := congrArg (fun Y : VP V' d ↦ Y (k, v')) (LinearMap.mem_ker.mp hX0)
      change f0star (constPos V d Z) (k, v') = 0 at hk
      rw [homPullbackEuclidean_constPos_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_right hv'
    ext1
    simp [hZ0]
  have hrange : LinearMap.range (f0star.domRestrict K) = Submodule.map f0star K := by
    ext Y'
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
      Subtype.exists]
    exact ⟨fun ⟨X, hX, hY'⟩ ↦ ⟨X, hX, hY'⟩, fun ⟨X, hX, hY'⟩ ↦ ⟨X, hX, hY'⟩⟩
  rw [← hrange, (LinearEquiv.ofInjective (f0star.domRestrict K) hinj).finrank_eq.symm,
    finrank_ker_bdyStar hconn d, finrank_ker_bdyStar hconn' d]

/-- Exact characterization for `d > 0` on connected `G` and `G'`:
`Submodule.map (f0*) (ker (bdyStar G d)) = ker (bdyStar G' d) ↔ ∃ x', ∑ v, f0 x' v ≠ 0`. -/
theorem IsChainMap.map_ker_bdyStar_eq_iff {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (hconn : G.toGraph.Connected) (hconn' : G'.toGraph.Connected)
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1) {d : ℕ} (hd : 0 < d) :
    Submodule.map (homPullbackEuclidean (Fin d) f0) (LinearMap.ker (bdyStar G d)) =
        LinearMap.ker (bdyStar G' d) ↔
      ∃ x' : VC V', ∑ v : V, f0 x' v ≠ 0 := by
  refine ⟨fun heq ↦ ?_, fun hsum ↦ hchain.map_ker_bdyStar_eq hconn hconn' hsum d⟩
  by_contra hsum
  have hall0 : ∀ x' : VC V', ∑ v : V, f0 x' v = 0 := by
    simpa [not_exists] using hsum
  have hbot :
      Submodule.map (homPullbackEuclidean (Fin d) f0) (LinearMap.ker (bdyStar G d)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨X, hX, rfl⟩
    rw [SetLike.mem_coe, ker_bdyStar_eq_range_constPos hconn d] at hX
    obtain ⟨Z, rfl⟩ := hX
    ext ⟨k, v'⟩
    rw [homPullbackEuclidean_constPos_apply, hall0, mul_zero, PiLp.zero_apply]
  rw [hbot] at heq
  have hfin := congrArg (fun S : Submodule ℝ (VP V' d) ↦ Module.finrank ℝ S) heq
  rw [finrank_bot, finrank_ker_bdyStar hconn' d] at hfin
  omega

/-- Descent of `O(d)`-invariance along `homPullbackEuclidean (Fin d) f0` for injective `f0`. -/
theorem chainMap_orthInvariant_reduced {V V' : Type*}
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] {d : ℕ}
    {f0 : VC V' →ₗ[ℝ] VC V} (hf0 : Function.Injective f0)
    {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0)
    (hg_orth : ∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : VP V d),
      g (orthAct V Q X) = g X) :
    ∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X' : VP V' d),
      g' (orthAct V' Q X') = g' X' := by
  intro Q X'
  obtain ⟨X, rfl⟩ := surjective_homPullbackEuclidean_of_injective (Fin d) hf0 X'
  calc g' (orthAct V' Q (homPullbackEuclidean (Fin d) f0 X))
    _ = g' (homPullbackEuclidean (Fin d) f0 (orthAct V Q X)) := by
        rw [homPullbackEuclidean_orthAct]
    _ = g (orthAct V Q X) := by rw [hg, Function.comp_apply]
    _ = g X := hg_orth Q X
    _ = g' (homPullbackEuclidean (Fin d) f0 X) := by rw [hg, Function.comp_apply]

/-- Descent of `O(d)`-invariance and translation invariance along a chain map when
`∃ x' : VC V', ∑ v, f0 x' v ≠ 0`. -/
theorem chainMap_invariant_reduced {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E'] {d : ℕ}
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (hconn : G.toGraph.Connected) (hconn' : G'.toGraph.Connected)
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1) (hf0 : Function.Injective f0)
    (hsum : ∃ x' : VC V', ∑ v : V, f0 x' v ≠ 0)
    {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0)
    (hg_orth : ∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : VP V d),
      g (orthAct V Q X) = g X)
    (hg_trans : ∀ Y ∈ LinearMap.ker (bdyStar G d), ∀ X : VP V d, g (X + Y) = g X) :
    (∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X' : VP V' d),
        g' (orthAct V' Q X') = g' X') ∧
      (∀ Y' ∈ LinearMap.ker (bdyStar G' d), ∀ X' : VP V' d, g' (X' + Y') = g' X') := by
  refine ⟨chainMap_orthInvariant_reduced hf0 hg hg_orth, fun Y' hY' X' ↦ ?_⟩
  rw [← hchain.map_ker_bdyStar_eq hconn hconn' hsum d, Submodule.mem_map] at hY'
  obtain ⟨Y, hY, rfl⟩ := hY'
  obtain ⟨X, rfl⟩ := surjective_homPullbackEuclidean_of_injective (Fin d) hf0 X'
  calc g' (homPullbackEuclidean (Fin d) f0 X + homPullbackEuclidean (Fin d) f0 Y)
    _ = g' (homPullbackEuclidean (Fin d) f0 (X + Y)) := by rw [← map_add]
    _ = g (X + Y) := by rw [hg, Function.comp_apply]
    _ = g X := hg_trans Y hY X
    _ = g' (homPullbackEuclidean (Fin d) f0 X) := by rw [hg, Function.comp_apply]

private lemma bdyStar_moorePenroseInverse_comp_eq_starProjection {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    (bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d =
      (LinearMap.range (bdyStar G d).moorePenroseInverse).starProjection.toLinearMap := by
  ext1 X
  symm
  change (LinearMap.range (bdyStar G d).moorePenroseInverse).starProjection X =
    (bdyStar G d).moorePenroseInverse (bdyStar G d X)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨bdyStar G d X, rfl⟩ ?_
  rintro _ ⟨W, rfl⟩
  rw [inner_sub_left, sub_eq_zero]
  have hsymm := (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp' X
    ((bdyStar G d).moorePenroseInverse W)
  simpa [LinearMap.comp_apply,
    (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply' W] using hsymm.symm

/-- Unconditional measure pushforward identity
`((bdyStar G' d)⁺ ∘ₗ bdyStar G' d ∘ₗ f0*)_♯ νG = νG'` (`\label{thm:chain maps and probability}`,
first conclusion). -/
theorem chainMaps_and_probability_map_eq {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    {d : ℕ} {μ : Measure (ED E d)} (hcompat : IsGraphCompatible G d μ) :
    let μ' := μ.map (homPullbackEuclidean (Fin d) f1)
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    let νG' := (condDistZero G' d μ').map (bdyStar G' d).moorePenroseInverse
    νG.map ((bdyStar G' d).moorePenroseInverse ∘ₗ bdyStar G' d ∘ₗ
        homPullbackEuclidean (Fin d) f0) = νG' := by
  intro μ' νG νG'
  have hS : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hS' : Measurable (bdyStar G' d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hf1star : Measurable (homPullbackEuclidean (Fin d) f1) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcomp_meas : Measurable ((bdyStar G' d).moorePenroseInverse ∘ₗ
      bdyStar G' d ∘ₗ homPullbackEuclidean (Fin d) f0) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcomm : ((bdyStar G' d).moorePenroseInverse ∘ₗ bdyStar G' d ∘ₗ
      homPullbackEuclidean (Fin d) f0) ∘ (bdyStar G d).moorePenroseInverse =
      ((bdyStar G' d).moorePenroseInverse ∘ₗ homPullbackEuclidean (Fin d) f1) ∘
        (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) := by
    ext1 W
    simp only [Function.comp_apply, LinearMap.comp_apply]
    have hdiag := LinearMap.congr_fun (hchain.homPullbackEuclidean_comp_bdyStar d)
      ((bdyStar G d).moorePenroseInverse W)
    simp only [LinearMap.comp_apply] at hdiag
    rw [← hdiag]
  have hae : (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse : ED E d → ED E d) =ᵐ[
      condDistZero G d μ] id := by
    rw [Filter.EventuallyEq, ae_iff]
    have hzero : condDistZero G d μ (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0 :=
      (disintegration_orthInvariant hcompat).1
    refine measure_mono_null (fun W hW ↦ ?_) hzero
    rintro ⟨X, rfl⟩
    exact hW ((bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply X)
  have hsplit : (⇑((bdyStar G' d).moorePenroseInverse ∘ₗ homPullbackEuclidean (Fin d) f1)) =
      (bdyStar G' d).moorePenroseInverse ∘ homPullbackEuclidean (Fin d) f1 := rfl
  dsimp only [νG, νG']
  rw [Measure.map_map hcomp_meas hS, hcomm,
    ← Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable
      (LinearMap.continuous_of_finiteDimensional _).measurable,
    Measure.map_congr hae, Measure.map_id, hsplit, ← Measure.map_map hS' hf1star,
    ← chainMap_pushforwards_condDistZero hchain hcyc hf0 hf1 hcompat]

/-- Orthogonal-projection form of `chainMaps_and_probability_map_eq`:
`(\proj_{\im (\bdy')^{*+}} f_0^*)_\sharp \nu_G = \nu_{G'}`. -/
theorem chainMaps_and_probability_starProjection_map_eq {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    {d : ℕ} {μ : Measure (ED E d)} (hcompat : IsGraphCompatible G d μ) :
    let μ' := μ.map (homPullbackEuclidean (Fin d) f1)
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    let νG' := (condDistZero G' d μ').map (bdyStar G' d).moorePenroseInverse
    νG.map ((LinearMap.range (bdyStar G' d).moorePenroseInverse).starProjection.toLinearMap ∘ₗ
        homPullbackEuclidean (Fin d) f0) = νG' := by
  rw [← bdyStar_moorePenroseInverse_comp_eq_starProjection, LinearMap.comp_assoc]
  exact chainMaps_and_probability_map_eq hchain hcyc hf0 hf1 hcompat

/-- Expectation and integrability transfer for translation-invariant measurable functions
`g = g' ∘ f0*` under `hsum : ∃ x', ∑ v, f0 x' v ≠ 0`. -/
theorem chainMaps_and_probability_integral_eq {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (hconn : G.toGraph.Connected) (hconn' : G'.toGraph.Connected)
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    (hsum : ∃ x' : VC V', ∑ v : V, f0 x' v ≠ 0)
    {d : ℕ} {μ : Measure (ED E d)} (hcompat : IsGraphCompatible G d μ)
    {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0) (hg_meas : Measurable g)
    (hg_trans : ∀ Y ∈ LinearMap.ker (bdyStar G d), ∀ X : VP V d, g (X + Y) = g X) :
    let μ' := μ.map (homPullbackEuclidean (Fin d) f1)
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    let νG' := (condDistZero G' d μ').map (bdyStar G' d).moorePenroseInverse
    Measurable g' ∧ (Integrable g νG ↔ Integrable g' νG') ∧ ∫ X, g X ∂νG = ∫ X', g' X' ∂νG' := by
  intro μ' νG νG'
  have hg'_meas : Measurable g' := measurable_of_eq_comp_pullback hf0 hg hg_meas
  have hmap_eq : νG' = νG.map ((bdyStar G' d).moorePenroseInverse ∘ₗ bdyStar G' d ∘ₗ
      homPullbackEuclidean (Fin d) f0) :=
    (chainMaps_and_probability_map_eq hchain hcyc hf0 hf1 hcompat).symm
  let P' : VP V' d →ₗ[ℝ] VP V' d := (bdyStar G' d).moorePenroseInverse ∘ₗ bdyStar G' d
  have hP'_meas : Measurable P' := (LinearMap.continuous_of_finiteDimensional P').measurable
  have hf0_meas : Measurable (homPullbackEuclidean (Fin d) f0) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hnu_split : νG' = (νG.map (homPullbackEuclidean (Fin d) f0)).map P' := by
    rw [hmap_eq, Measure.map_map hP'_meas hf0_meas]
    rfl
  have hg'_trans : ∀ Y' ∈ LinearMap.ker (bdyStar G' d), ∀ X' : VP V' d, g' (X' + Y') = g' X' := by
    intro Y' hY' X'
    rw [← hchain.map_ker_bdyStar_eq hconn hconn' hsum d, Submodule.mem_map] at hY'
    obtain ⟨Y, hY, rfl⟩ := hY'
    obtain ⟨X, rfl⟩ := surjective_homPullbackEuclidean_of_injective (Fin d) hf0 X'
    calc g' (homPullbackEuclidean (Fin d) f0 X + homPullbackEuclidean (Fin d) f0 Y)
      _ = g' (homPullbackEuclidean (Fin d) f0 (X + Y)) := by rw [← map_add]
      _ = g (X + Y) := by rw [hg, Function.comp_apply]
      _ = g X := hg_trans Y hY X
      _ = g' (homPullbackEuclidean (Fin d) f0 X) := by rw [hg, Function.comp_apply]
  have hg'_proj : g' ∘ P' = g' := by
    ext X'
    have hdiff_ker : P' X' - X' ∈ LinearMap.ker (bdyStar G' d) := by
      rw [LinearMap.mem_ker, map_sub]
      change bdyStar G' d ((bdyStar G' d).moorePenroseInverse (bdyStar G' d X')) -
        bdyStar G' d X' = 0
      rw [(bdyStar G' d).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply X', sub_self]
    have hadd := hg'_trans (P' X' - X') hdiff_ker X'
    simpa [Function.comp_apply] using hadd
  refine ⟨hg'_meas, ?_, ?_⟩
  · rw [integrable_comp_pullback_iff f0 νG hg hg'_meas, hnu_split,
      integrable_map_measure hg'_meas.aestronglyMeasurable hP'_meas.aemeasurable, hg'_proj]
  · rw [integral_eq_integral_map_of_eq_comp f0 νG hg hg'_meas, hnu_split,
      integral_map hP'_meas.aemeasurable hg'_meas.aestronglyMeasurable]
    change _ = ∫ X', (g' ∘ P') X' ∂(νG.map (homPullbackEuclidean (Fin d) f0))
    rw [hg'_proj]

/-- Main theorem on chain maps and probability pushforwards, under the sharp condition
`hsum : ∃ x' : VC V', ∑ v, f0 x' v ≠ 0` repairing `\label{claim:f0star and ker bdystar}`. -/
theorem chainMaps_and_probability {V E V' E' : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : DirectedMultigraph V E} {G' : DirectedMultigraph V' E'}
    (hconn : G.toGraph.Connected) (hconn' : G'.toGraph.Connected)
    {f0 : VC V' →ₗ[ℝ] VC V} {f1 : EC E' →ₗ[ℝ] EC E}
    (hchain : IsChainMap G G' f0 f1)
    (hcyc : G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1)
    (hsum : ∃ x' : VC V', ∑ v : V, f0 x' v ≠ 0)
    {d : ℕ} {μ : Measure (ED E d)} (hcompat : IsGraphCompatible G d μ)
    {g : VP V d → ℝ} {g' : VP V' d → ℝ}
    (hg : g = g' ∘ homPullbackEuclidean (Fin d) f0) (hg_meas : Measurable g)
    (hg_orth : ∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : VP V d),
      g (orthAct V Q X) = g X)
    (hg_trans : ∀ Y ∈ LinearMap.ker (bdyStar G d), ∀ X : VP V d, g (X + Y) = g X) :
    let μ' := μ.map (homPullbackEuclidean (Fin d) f1)
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    let νG' := (condDistZero G' d μ').map (bdyStar G' d).moorePenroseInverse
    IsGraphCompatible G' d μ' ∧
      νG.map ((bdyStar G' d).moorePenroseInverse ∘ₗ bdyStar G' d ∘ₗ
        homPullbackEuclidean (Fin d) f0) = νG' ∧
      (∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X' : VP V' d),
        g' (orthAct V' Q X') = g' X') ∧
      (∀ Y' ∈ LinearMap.ker (bdyStar G' d), ∀ X' : VP V' d, g' (X' + Y') = g' X') ∧
      Measurable g' ∧ (Integrable g νG ↔ Integrable g' νG') ∧
      ∫ X, g X ∂νG = ∫ X', g' X' ∂νG' := by
  obtain ⟨hcompat', -⟩ := chainMap_pushforwards hchain hcyc hf0 hf1 hcompat
  have hmap := chainMaps_and_probability_map_eq hchain hcyc hf0 hf1 hcompat
  obtain ⟨hg'_orth, hg'_trans⟩ :=
    chainMap_invariant_reduced hconn hconn' hchain hf0 hsum hg hg_orth hg_trans
  obtain ⟨hg'_meas, hint, hint_eq⟩ :=
    chainMaps_and_probability_integral_eq hconn hconn' hchain hcyc hf0 hf1 hsum hcompat
      hg hg_meas hg_trans
  exact ⟨hcompat', hmap, hg'_orth, hg'_trans, hg'_meas, hint, hint_eq⟩

private def erratumG : DirectedMultigraph (Fin 3) (Fin 2) where
  src e := ⟨e.1, by omega⟩
  tgt e := ⟨e.1 + 1, by omega⟩

private def erratumG' : DirectedMultigraph (Fin 2) (Fin 1) where
  src _ := 0
  tgt _ := 1

private lemma erratumG_connected : erratumG.toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 : erratumG.toGraph.Reachable 0 1 :=
    Graph.IsLink.reachable (e := (0 : Fin 2)) (by simp [erratumG])
  have h12 : erratumG.toGraph.Reachable 1 2 :=
    Graph.IsLink.reachable (e := (1 : Fin 2)) (by simp [erratumG])
  have h02 : erratumG.toGraph.Reachable 0 2 := h01.trans h12
  fin_cases x <;> fin_cases y
  · exact Graph.Reachable.refl (by simp)
  · exact h01
  · exact h02
  · exact h01.symm
  · exact Graph.Reachable.refl (by simp)
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact Graph.Reachable.refl (by simp)

private lemma erratumG'_connected : erratumG'.toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have h01 : erratumG'.toGraph.Reachable 0 1 :=
    Graph.IsLink.reachable (e := (0 : Fin 1)) (by simp [erratumG'])
  fin_cases x <;> fin_cases y
  · exact Graph.Reachable.refl (by simp)
  · exact h01
  · exact h01.symm
  · exact Graph.Reachable.refl (by simp)

private noncomputable def erratumF0 : VC (Fin 2) →ₗ[ℝ] VC (Fin 3) where
  toFun x' := WithLp.toLp 2 fun v : Fin 3 ↦
    match v with
    | ⟨0, _⟩ => x' 0
    | ⟨1, _⟩ => -(x' 0 + x' 1)
    | ⟨2, _⟩ => x' 1
  map_add' x' y' := by
    ext v
    fin_cases v
    · simp
    · simp; ring
    · simp
  map_smul' c x' := by
    ext v
    fin_cases v
    · simp
    · simp; ring
    · simp

private noncomputable def erratumF1 : EC (Fin 1) →ₗ[ℝ] EC (Fin 2) where
  toFun w' := WithLp.toLp 2 fun _ : Fin 2 ↦ w' 0
  map_add' _ _ := by ext e; simp
  map_smul' _ _ := by ext e; simp

private lemma erratum_isChainMap : IsChainMap erratumG erratumG' erratumF0 erratumF1 := by
  rw [isChainMap_iff]
  ext w' v
  simp only [LinearMap.comp_apply]
  fin_cases v <;>
    simp [erratumG, erratumG', erratumF0, erratumF1, bdy_def, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, bdyMatrix_apply, Fin.sum_univ_two]

private lemma erratumF0_injective : Function.Injective erratumF0 := by
  intro x' y' hxy
  have h0 := congrArg (fun z : VC (Fin 3) ↦ z 0) hxy
  have h2 := congrArg (fun z : VC (Fin 3) ↦ z 2) hxy
  ext v'
  fin_cases v'
  · simpa [erratumF0] using h0
  · simpa [erratumF0] using h2

private lemma erratumF1_injective : Function.Injective erratumF1 := by
  intro w' u' hwu
  have h0 := congrArg (fun z : EC (Fin 2) ↦ z 0) hwu
  ext e'
  fin_cases e'
  simpa [erratumF1] using h0

private lemma orthAct_finOne_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (Q 0 0 = 1 ∧ ∀ X : EuclideanSpace ℝ (Fin 1 × ι), orthAct ι Q X = X) ∨
      (Q 0 0 = -1 ∧ ∀ X : EuclideanSpace ℝ (Fin 1 × ι), orthAct ι Q X = -X) := by
  have hQT : (Q : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (Q : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hsq : (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ^ 2 = 1 := by
    rw [sq]
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hQT
  have hpm : (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 ∨
      (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := sq_eq_one_iff.mp hsq
  rcases hpm with h1 | h1
  · left
    refine ⟨h1, fun X ↦ ?_⟩
    ext ⟨k, i⟩
    fin_cases k
    rw [orthAct_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, h1]
  · right
    refine ⟨h1, fun X ↦ ?_⟩
    ext ⟨k, i⟩
    fin_cases k
    rw [orthAct_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, h1]

/-- Compiling counterexample establishing the erratum in `\label{claim:f0star and ker bdystar}`
and `\label{thm:chain maps and probability}` of `arXiv:2205.09049v1` (`general-potentials.tex`
L1603–L1660): all standing assumptions of `\label{thm:chain maps and probability}` (injective
chain maps between connected multigraphs of equal cycle rank `0`, `G`-compatible admissible measure
`μ`, measurable `O(1)`- and translation-invariant `g = g' ∘ f0*`) hold, yet
`f0*(ker (bdyStar G 1)) ≠ ker (bdyStar G' 1)`, `g'` is not translation-invariant on `G'`, and
`∫ X, g X ∂νG ≠ ∫ X', g' X' ∂νG'`. -/
theorem chainMaps_erratum_counterexample :
    ∃ (G : DirectedMultigraph (Fin 3) (Fin 2)) (G' : DirectedMultigraph (Fin 2) (Fin 1))
      (f0 : VC (Fin 2) →ₗ[ℝ] VC (Fin 3)) (f1 : EC (Fin 1) →ₗ[ℝ] EC (Fin 2))
      (μ : Measure (ED (Fin 2) 1)) (g : VP (Fin 3) 1 → ℝ) (g' : VP (Fin 2) 1 → ℝ),
      G.toGraph.Connected ∧ G'.toGraph.Connected ∧
      G.toGraph.cyclomaticNumber = G'.toGraph.cyclomaticNumber ∧
      IsChainMap G G' f0 f1 ∧ Function.Injective f0 ∧ Function.Injective f1 ∧
      IsGraphCompatible G 1 μ ∧
      g = g' ∘ homPullbackEuclidean (Fin 1) f0 ∧ Measurable g ∧
      (∀ (Q : Matrix.orthogonalGroup (Fin 1) ℝ) (X : VP (Fin 3) 1),
        g (orthAct (Fin 3) Q X) = g X) ∧
      (∀ Y ∈ LinearMap.ker (bdyStar G 1), ∀ X : VP (Fin 3) 1, g (X + Y) = g X) ∧
      Submodule.map (homPullbackEuclidean (Fin 1) f0) (LinearMap.ker (bdyStar G 1)) ≠
        LinearMap.ker (bdyStar G' 1) ∧
      ¬ (∀ Y' ∈ LinearMap.ker (bdyStar G' 1), ∀ X' : VP (Fin 2) 1, g' (X' + Y') = g' X') ∧
      let μ' := μ.map (homPullbackEuclidean (Fin 1) f1)
      let νG := (condDistZero G 1 μ).map (bdyStar G 1).moorePenroseInverse
      let νG' := (condDistZero G' 1 μ').map (bdyStar G' 1).moorePenroseInverse
      ∫ X, g X ∂νG ≠ ∫ X', g' X' ∂νG' := by
  let W₀ : ED (Fin 2) 1 := EuclideanSpace.single ((0 : Fin 1), (0 : Fin 2)) (1 : ℝ)
  let μ : Measure (ED (Fin 2) 1) :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac W₀) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-W₀))
  let g' : VP (Fin 2) 1 → ℝ := fun X' ↦ (X' (0, 0) + X' (0, 1)) ^ 2
  let g : VP (Fin 3) 1 → ℝ := g' ∘ homPullbackEuclidean (Fin 1) erratumF0
  have hcyc : erratumG.toGraph.cyclomaticNumber = erratumG'.toGraph.cyclomaticNumber :=
    cyclomaticNumber_eq_of_connected erratumG_connected erratumG'_connected (by norm_num)
  have hfin_G : Module.finrank ℝ (ID erratumG 1) = 0 := by
    rw [finrank_ID_eq]
    have h1 := finrank_loopSpace_cast_int_of_connected erratumG_connected
    rw [finrank_loopSpace_eq_cyclomaticNumber] at h1
    norm_num at h1
    omega
  have hsub_G : Subsingleton (ID erratumG 1) :=
    finrank_zero_iff_forall_zero.mp hfin_G |> fun hz ↦ ⟨fun a b ↦ by
      rw [hz a, hz b]⟩
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hadm : IsAdmissibleMeasure (Fin 2) 1 μ := by
    rw [isAdmissibleMeasure_iff]
    have _ : IsProbabilityMeasure μ := hμ_prob
    refine ⟨inferInstance, by simp, ?_, ?_⟩
    · exact ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num)).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
    · rw [isOrthInvariantED_iff]
      intro Q
      rcases orthAct_finOne_eq_smul (ι := Fin 2) Q with ⟨_, hQ1⟩ | ⟨_, hQ1⟩
      · have hid : (orthAct (Fin 2) Q : ED (Fin 2) 1 → ED (Fin 2) 1) = id := funext hQ1
        rw [hid, Measure.map_id]
      · have hneg : (orthAct (Fin 2) Q : ED (Fin 2) 1 → ED (Fin 2) 1) = Neg.neg := funext hQ1
        rw [hneg, Measure.map_add _ _ continuous_neg.measurable,
          Measure.map_smul (1 / 2 : ℝ≥0∞) continuous_neg.aemeasurable,
          Measure.map_smul (1 / 2 : ℝ≥0∞) continuous_neg.aemeasurable,
          Measure.map_dirac W₀, Measure.map_dirac (-W₀), neg_neg, add_comm]
  have hid_eq : idMeasure erratumG 1 μ = Measure.dirac (0 : ID erratumG 1) := by
    have _ : IsProbabilityMeasure μ := hμ_prob
    have hconst : (projIDSub erratumG 1 : ED (Fin 2) 1 → ID erratumG 1) = fun _ ↦ 0 :=
      funext fun W ↦ @Subsingleton.elim _ hsub_G _ _
    rw [idMeasure_def, hconst, Measure.map_const, measure_univ, one_smul]
  have hcond0 : IsTjurCondProb μ (projIDSub erratumG 1) 0 μ := by
    rw [isTjurCondProb_iff]
    refine ⟨hμ_prob, fun f ε hε ↦ ⟨Set.univ, isOpen_univ, trivial, fun B hB _ hBpos ↦ ?_⟩⟩
    have h0B : (0 : ID erratumG 1) ∈ B := by
      by_contra h0B
      have hpre : projIDSub erratumG 1 ⁻¹' B = ∅ := by
        ext Z
        simp only [mem_preimage, Set.mem_empty_iff_false, iff_false]
        have hz : projIDSub erratumG 1 Z = 0 := @Subsingleton.elim _ hsub_G _ _
        rwa [hz]
      rw [Measure.map_apply (projIDSub erratumG 1).continuous.measurable hB, hpre, measure_empty]
        at hBpos
      exact lt_irrefl 0 hBpos
    have hpre : projIDSub erratumG 1 ⁻¹' B = Set.univ := by
      ext Z
      simp only [mem_preimage, Set.mem_univ, iff_true]
      have hz : projIDSub erratumG 1 Z = 0 := @Subsingleton.elim _ hsub_G _ _
      rwa [hz]
    have hmap_real : (μ.map (projIDSub erratumG 1)).real B = 1 := by
      rw [← idMeasure_def, hid_eq, Measure.real, Measure.dirac_apply_of_mem h0B]
      simp
    rw [hmap_real, hpre, Measure.restrict_univ, inv_one, one_mul, sub_self, abs_zero]
    exact hε
  have h0_supp : (0 : ID erratumG 1) ∈ (idMeasure erratumG 1 μ).support := by
    rw [hid_eq, Measure.mem_support_iff_forall]
    intro s hs
    simp [mem_of_mem_nhds hs]
  have hcompat : IsGraphCompatible erratumG 1 μ := by
    rw [isGraphCompatible_iff]
    refine ⟨hadm, 1, zero_lt_one, fun W _ ↦ ?_, fun W _ ↦ ?_⟩
    · have hW0 : W = 0 := @Subsingleton.elim _ hsub_G W 0
      rwa [hW0]
    · have hW0 : W = 0 := @Subsingleton.elim _ hsub_G W 0
      rw [hW0]
      exact ⟨μ, hcond0⟩
  have hcondZero_eq : condDistZero erratumG 1 μ = μ := by
    rw [condDistZero_def]
    exact condDist_eq_of_isTjurCondProb h0_supp hcond0
  have hf0_eval : ∀ X : VP (Fin 3) 1,
      homPullbackEuclidean (Fin 1) erratumF0 X (0, 0) = X (0, 0) - X (0, 1) ∧
      homPullbackEuclidean (Fin 1) erratumF0 X (0, 1) = X (0, 2) - X (0, 1) := by
    intro X
    constructor
    · rw [homPullbackEuclidean_apply, Fin.sum_univ_three]
      simp [erratumF0, EuclideanSpace.single]
      ring
    · rw [homPullbackEuclidean_apply, Fin.sum_univ_three]
      simp [erratumF0, EuclideanSpace.single]
      ring
  have hg_formula : ∀ X : VP (Fin 3) 1, g X = (X (0, 0) - 2 * X (0, 1) + X (0, 2)) ^ 2 := by
    intro X
    have h01 := hf0_eval X
    change (homPullbackEuclidean (Fin 1) erratumF0 X (0, 0) +
      homPullbackEuclidean (Fin 1) erratumF0 X (0, 1)) ^ 2 = _
    rw [h01.1, h01.2]
    ring
  have hg_cont : Continuous g := by
    have hfun : g = fun X : VP (Fin 3) 1 ↦ (X (0, 0) - 2 * X (0, 1) + X (0, 2)) ^ 2 :=
      funext hg_formula
    rw [hfun]
    have hc : ∀ i : Fin 1 × Fin 3, Continuous fun X : VP (Fin 3) 1 ↦ X i :=
      fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 1 × Fin 3 ↦ ℝ) i
    exact (((hc (0, 0)).sub (continuous_const.mul (hc (0, 1)))).add (hc (0, 2))).pow 2
  have hg_orth : ∀ (Q : Matrix.orthogonalGroup (Fin 1) ℝ) (X : VP (Fin 3) 1),
      g (orthAct (Fin 3) Q X) = g X := by
    intro Q X
    rcases orthAct_finOne_eq_smul (ι := Fin 3) Q with ⟨_, hQ1⟩ | ⟨_, hQ1⟩
    · rw [hQ1 X]
    · rw [hQ1 X, hg_formula, hg_formula]
      simp only [PiLp.neg_apply]
      ring
  have hg_trans : ∀ Y ∈ LinearMap.ker (bdyStar erratumG 1), ∀ X : VP (Fin 3) 1,
      g (X + Y) = g X := by
    intro Y hY X
    rw [ker_bdyStar_eq_range_constPos erratumG_connected 1] at hY
    obtain ⟨Z, rfl⟩ := hY
    rw [hg_formula, hg_formula]
    simp only [PiLp.add_apply, constPos_apply]
    ring
  have hker_ne : Submodule.map (homPullbackEuclidean (Fin 1) erratumF0)
      (LinearMap.ker (bdyStar erratumG 1)) ≠ LinearMap.ker (bdyStar erratumG' 1) := by
    intro heq
    rw [erratum_isChainMap.map_ker_bdyStar_eq_iff erratumG_connected erratumG'_connected
      zero_lt_one] at heq
    obtain ⟨x', hx'⟩ := heq
    apply hx'
    rw [Fin.sum_univ_three]
    simp [erratumF0]
  have hg'_not_trans :
      ¬ (∀ Y' ∈ LinearMap.ker (bdyStar erratumG' 1), ∀ X' : VP (Fin 2) 1,
        g' (X' + Y') = g' X') := by
    intro htr
    let Y' : VP (Fin 2) 1 := constPos (Fin 2) 1 (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    have hY' : Y' ∈ LinearMap.ker (bdyStar erratumG' 1) := by
      rw [ker_bdyStar_eq_range_constPos erratumG'_connected 1]
      exact ⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ), rfl⟩
    have h0 := htr Y' hY' 0
    simp only [zero_add, g', Y', constPos_apply, PiLp.zero_apply, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    norm_num at h0
  let μ' := μ.map (homPullbackEuclidean (Fin 1) erratumF1)
  let νG := (condDistZero erratumG 1 μ).map (bdyStar erratumG 1).moorePenroseInverse
  let νG' := (condDistZero erratumG' 1 μ').map (bdyStar erratumG' 1).moorePenroseInverse
  have hνG_int : ∫ X, g X ∂νG = 1 := by
    have hS : Measurable (bdyStar erratumG 1).moorePenroseInverse :=
      (LinearMap.continuous_of_finiteDimensional _).measurable
    rw [show νG = μ.map (bdyStar erratumG 1).moorePenroseInverse from by simp [νG, hcondZero_eq],
      integral_map hS.aemeasurable hg_cont.aestronglyMeasurable]
    have hgS_cont : Continuous (fun W : ED (Fin 2) 1 ↦
        g ((bdyStar erratumG 1).moorePenroseInverse W)) :=
      hg_cont.comp (LinearMap.continuous_of_finiteDimensional _)
    have hdisp : bdyStar erratumG 1 ((bdyStar erratumG 1).moorePenroseInverse W₀) = W₀ := by
      have hsurj : Function.Surjective (bdyStar erratumG 1) := by
        rw [← LinearMap.range_eq_top, ← orthogonal_ID erratumG 1]
        have hbot : ID erratumG 1 = ⊥ := by
          rw [Submodule.eq_bot_iff]
          exact fun a ha ↦ congrArg Subtype.val (@Subsingleton.elim _ hsub_G ⟨a, ha⟩ 0)
        rw [hbot, Submodule.bot_orthogonal_eq_top]
      obtain ⟨X₀, hX₀⟩ := hsurj W₀
      rw [← hX₀]
      exact (bdyStar erratumG 1).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply X₀
    have hgS_W₀ : g ((bdyStar erratumG 1).moorePenroseInverse W₀) = 1 := by
      let X₀ := (bdyStar erratumG 1).moorePenroseInverse W₀
      have he0 := congrArg (fun W : ED (Fin 2) 1 ↦ W (0, 0)) hdisp
      have he1 := congrArg (fun W : ED (Fin 2) 1 ↦ W (0, 1)) hdisp
      rw [bdyStar_apply] at he0 he1
      have hW00 : W₀ (0, 0) = 1 := by simp [W₀, EuclideanSpace.single]
      have hW01 : W₀ (0, 1) = 0 := by simp [W₀, EuclideanSpace.single]
      change g X₀ = 1
      rw [hg_formula X₀]
      have hd0 : X₀ (0, 1) - X₀ (0, 0) = 1 := by
        simpa [X₀, erratumG, hW00] using he0
      have hd1 : X₀ (0, 2) - X₀ (0, 1) = 0 := by
        simpa [X₀, erratumG, hW01] using he1
      have hlin : X₀ (0, 0) - 2 * X₀ (0, 1) + X₀ (0, 2) = -1 := by linarith
      rw [hlin]
      norm_num
    have hgS_negW₀ : g ((bdyStar erratumG 1).moorePenroseInverse (-W₀)) = 1 := by
      rw [map_neg, hg_formula]
      simp only [PiLp.neg_apply]
      have hsq : (-((bdyStar erratumG 1).moorePenroseInverse W₀) (0, 0) -
          2 * -((bdyStar erratumG 1).moorePenroseInverse W₀) (0, 1) +
          -((bdyStar erratumG 1).moorePenroseInverse W₀) (0, 2)) ^ 2 =
          g ((bdyStar erratumG 1).moorePenroseInverse W₀) := by
        rw [hg_formula]; ring
      rw [hsq, hgS_W₀]
    dsimp only [μ]
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))
      ((integrable_dirac eNorm_lt_top).smul_measure (by norm_num))]
    simp only [integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, integral_dirac' _ _ hgS_cont.stronglyMeasurable,
      hgS_W₀, hgS_negW₀]
    norm_num
  have hνG'_int : ∫ X', g' X' ∂νG' = 0 := by
    have hνG'_supp : νG' (LinearMap.range (bdyStar erratumG' 1).moorePenroseInverse :
        Set (VP (Fin 2) 1))ᶜ = 0 := by
      have hS' : Measurable (bdyStar erratumG' 1).moorePenroseInverse :=
        (LinearMap.continuous_of_finiteDimensional _).measurable
      have hclosed : IsClosed
          (LinearMap.range (bdyStar erratumG' 1).moorePenroseInverse : Set (VP (Fin 2) 1)) :=
        Submodule.isClosed_of_finiteDimensional _
      dsimp only [νG']
      rw [Measure.map_apply hS' hclosed.measurableSet.compl]
      have hempty : (bdyStar erratumG' 1).moorePenroseInverse ⁻¹'
          (LinearMap.range (bdyStar erratumG' 1).moorePenroseInverse : Set (VP (Fin 2) 1))ᶜ =
          ∅ := by
        ext W; simp
      simp [hempty]
    have hae0 : g' =ᵐ[νG'] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun X' hX' ↦ ?_) hνG'_supp
      intro hmem
      rw [SetLike.mem_coe,
        range_bdyStar_moorePenroseInverse_eq_centeredSubspace erratumG'_connected 1,
        mem_centeredSubspace_iff, isCentered_iff] at hmem
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hmem
      simp only [centerOfMass_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
        PiLp.zero_apply] at hk
      have hsum0 : X' (0, 0) + X' (0, 1) = 0 := by linarith
      exact hX' (by simp [g', hsum0])
    exact integral_eq_zero_of_ae hae0
  refine ⟨erratumG, erratumG', erratumF0, erratumF1, μ, g, g',
    erratumG_connected, erratumG'_connected, hcyc, erratum_isChainMap,
    erratumF0_injective, erratumF1_injective, hcompat, rfl, hg_cont.measurable,
    hg_orth, hg_trans, hker_ne, hg'_not_trans, ?_⟩
  change ∫ X, g X ∂νG ≠ ∫ X', g' X' ∂νG'
  rw [hνG_int, hνG'_int]
  exact one_ne_zero

end ChainMapProbabilityMain

end Papers.arxiv_2205_09049
