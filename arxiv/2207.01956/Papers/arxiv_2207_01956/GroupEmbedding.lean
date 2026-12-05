module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, "An embedding theorem for
   uniform measures on topological groups", arXiv:2207.01956 (v2),
   https://arxiv.org/abs/2207.01956. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.RoelckeUniformity
public import Papers.arxiv_2207_01956.Pseudometrics
public import Papers.arxiv_2207_01956.UniformMeasures
public import Papers.arxiv_2207_01956.UniformCompletion
public import Papers.arxiv_2207_01956.FreeUniformMeasures

import Mathlib.Topology.Metrizable.Uniformity
import Papers.arxiv_2207_01956.GeneralEmbedding

/-!
# Embedding Theorem for Uniform Measures on Topological Groups

Formalization of Section 4 (`\ref{sec:embgroup}`, lines 835–946) and the group-level completion
and sharpness results in Section 1 (`\ref{sec:summary}`, lines 108–179) of Jan Pachl, *"An
embedding theorem for uniform measures on topological groups"* (`arXiv:2207.01956v2`).

## Main declarations
- `upperUniformity_eq_twoSidedUniformSpace`, `lowerUniformity_eq_roelckeUniformSpace`:
  identifications with `IsTopologicalGroup.twoSidedUniformSpace` and `roelckeUniformSpace`.
- `uniformContinuous_left_spikeFun`, `lemma_spikef`, `lemma_spikef_right`: left and right uniform
  continuity of spike functions associated with left- or right-invariant continuous pseudometrics.
- `theorem_embedgroup_injective`, `theorem_embedgroup_isEmbedding_positive`,
  `theorem_embedgroup_range_inter`, `theorem_embedgroup`, `theorem_embedgroup_roelcke`,
  `theorem_embedgroup_completion`: injectivity of the five canonical pushforwards,
  $\mathsf{UEB}$-embeddings on positive cones and completions, and range-intersection identities in
  $\mathfrak{M}_u(\mathsf{u_\wedge} G)$ and $\widehat{\mathsf{u_\wedge} G}$.
- `uniformMeasurePointMass`, `isUniformAddGroup_uniformMeasure`,
  `isUniformInducing_uniformMeasurePointMass`, `eq_of_isInducing_uniformMeasureMap_id`,
  `uniformities_pairwise_ne_of_left_ne_right`, `not_isEmbedding_uniformMeasure_of_left_ne_right`,
  `not_isEmbedding_uniformMeasure_of_not_isSINGroup`: uniform subspace embedding of $X$ into
  $\mathfrak{M}_u(X)$ and non-embedding of full spaces when $\mathsf{u_L} G \neq \mathsf{u_R} G$.
- `leftUniformity_ne_rightUniformity_permNat`, `not_isSINGroup_permNat`,
  `instIsRoelckePrecompactPermNat`, `theorem_embedgroup_permNat`,
  `not_isEmbedding_uniformMeasure_permNat`: intended-domain non-vacuity on `Equiv.Perm ℕ`.

## Source correspondence
- `main.tex` Section 4 (`\ref{sec:embgroup}`, lines 835–946):
  Lemma 4.1 (, lines 850–869) and Theorem 4.2 (,
  equation , lines 915–945).
- `main.tex` Section 1 (`\ref{sec:summary}`, lines 108–179):
  Diagram (1) completion embeddings and range intersection, and non-embedding of the full
  uniform-measure spaces when $\mathsf{u_L} G \neq \mathsf{u_R} G$.

## Formalization Notes
None.
-/

public section
noncomputable section
open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise UniformConvergence Uniformity
namespace Papers.arxiv_2207_01956

/-- Subspace $\mathsf{UEB}$ topology on $\mathfrak{M}_u(X, u)$. -/
abbrev uebUmTopology {X : Type*} (u : UniformSpace X) : TopologicalSpace (@UniformMeasure X u) :=
  @instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace X u)
/-- Subspace $\mathsf{UEB}$ topology on the positive cone $\mathfrak{M}_u(X, u)^+$. -/
abbrev uebPosTopology {X : Type*} (u : UniformSpace X) :
    TopologicalSpace (@PositiveUniformMeasure X u) :=
  @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace X u))
/-- Canonical pushforward $\mathfrak{M}_u(\iota) : \mathfrak{M}_u(S, u_1) \to
\mathfrak{M}_u(S, u_2)$ induced by a uniformity refinement `u₁ ≤ u₂`. -/
abbrev uniformMeasureMapOfLe {S : Type*} (u₁ u₂ : UniformSpace S) (hle : u₁ ≤ u₂) :
    @UniformMeasure S u₁ →ₗ[ℝ] @UniformMeasure S u₂ :=
  @UniformMeasure.map S S u₁ u₂ id (Filter.tendsto_id'.2 hle)
/-- Restriction of `uniformMeasureMapOfLe` to positive cones $\mathfrak{M}_u(S, u_1)^+ \to
\mathfrak{M}_u(S, u_2)^+$. -/
abbrev positiveUniformMeasureMapOfLe {S : Type*} (u₁ u₂ : UniformSpace S) (hle : u₁ ≤ u₂) :
    @PositiveUniformMeasure S u₁ → @PositiveUniformMeasure S u₂ :=
  @positiveUniformMeasureMap S S u₁ u₂ id (Filter.tendsto_id'.2 hle)
/-- Subspace $\mathsf{UEB}$ topology on the uniform completion $\widehat{(X, u)}$. -/
abbrev uebCompTopology {X : Type*} (u : UniformSpace X) :
    TopologicalSpace (@UniformCompletion X u) :=
  @instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace X u)
/-- Canonical extension $\widehat{\iota} : \widehat{(S, u_1)} \to \widehat{(S, u_2)}$ induced by a
uniformity refinement `u₁ ≤ u₂`. -/
abbrev uniformCompletionMapOfLe {S : Type*} (u₁ u₂ : UniformSpace S) (hle : u₁ ≤ u₂) :
    @UniformCompletion S u₁ → @UniformCompletion S u₂ :=
  @uniformCompletionMap S S u₁ u₂ id (Filter.tendsto_id'.2 hle)

/-! ### Bridges to `PaperLib.Topology.Algebra.RoelckeUniformity` -/
section UniformityBridges
/-- `upperUniformity G` coincides with `IsTopologicalGroup.twoSidedUniformSpace G`. -/
theorem upperUniformity_eq_twoSidedUniformSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    upperUniformity G = IsTopologicalGroup.twoSidedUniformSpace G :=
  (IsTopologicalGroup.twoSidedUniformSpace_eq_inf G).symm
/-- `lowerUniformity G` coincides with `IsTopologicalGroup.roelckeUniformSpace G`. -/
theorem lowerUniformity_eq_roelckeUniformSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    lowerUniformity G = IsTopologicalGroup.roelckeUniformSpace G :=
  (IsTopologicalGroup.roelckeUniformSpace_eq_sup G).symm
end UniformityBridges

/-! ### Spike-function uniform continuity on topological groups -/
section SpikeFunctions
private lemma uniformContinuous_real_iff_group {X : Type*} {u : UniformSpace X} {f : X → ℝ} :
    @UniformContinuous X ℝ u inferInstance f ↔
      ∀ ε > 0, {p : X × X | |f p.1 - f p.2| < ε} ∈ 𝓤[u] := by
  have hbasis : 𝓤[(inferInstance : UniformSpace ℝ)].HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {p : ℝ × ℝ | |p.1 - p.2| < ε}) := by
    simpa only [Real.dist_eq] using (Metric.uniformity_basis_dist (α := ℝ))
  rw [UniformContinuous, hbasis.tendsto_right_iff]; rfl
/-- For any left-invariant continuous pseudometric `Δ` on a topological group `G` and `z : G`,
the spike function `spikeFun Δ z` is left-uniformly continuous. -/
theorem uniformContinuous_left_spikeFun {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Δ : G → G → ℝ} (hΔ : IsLeftInvariantPseudometric Δ)
    (hcont : Continuous (Function.uncurry Δ)) (z : G) :
    @UniformContinuous G ℝ (leftUniformity G) inferInstance (spikeFun Δ z) :=
  uniformContinuous_spikeFun (hΔ.mem_uniformPseudometrics_left hcont) z
/-- For any left-invariant continuous pseudometric `Δ` on a topological group `G` and `z : G`,
the spike function `spikeFun Δ z` is right-uniformly continuous. -/
theorem lemma_spikef {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Δ : G → G → ℝ} (hΔ : IsLeftInvariantPseudometric Δ)
    (hcont : Continuous (Function.uncurry Δ)) (z : G) :
    @UniformContinuous G ℝ (rightUniformity G) inferInstance (spikeFun Δ z) := by
  let Δ' : G → G → ℝ := fun x y ↦ Δ (x⁻¹ * z) (y⁻¹ * z)
  have hΔ'_rinv : IsRightInvariantPseudometric Δ' :=
    ⟨⟨fun x ↦ hΔ.1.self (x⁻¹ * z), fun x y ↦ hΔ.1.comm (x⁻¹ * z) (y⁻¹ * z),
      fun x y w ↦ hΔ.1.triangle (x⁻¹ * z) (y⁻¹ * z) (w⁻¹ * z)⟩, fun x y g ↦ by
        change Δ ((x * g)⁻¹ * z) ((y * g)⁻¹ * z) = Δ (x⁻¹ * z) (y⁻¹ * z)
        simpa [mul_inv_rev, mul_assoc] using hΔ.2 (x⁻¹ * z) (y⁻¹ * z) g⁻¹⟩
  have hΔ'_cont : Continuous (Function.uncurry Δ') :=
    hcont.comp ((continuous_inv.mul continuous_const).prodMap (continuous_inv.mul continuous_const))
  rw [uniformContinuous_real_iff_group]; intro ε hε
  refine Filter.mem_of_superset ((hΔ'_rinv.mem_uniformPseudometrics_right hΔ'_cont).2 ε hε)
    fun p hp ↦ ?_
  have hx : spikeFun Δ z p.1 = Δ 1 (p.1⁻¹ * z) := by simpa using (hΔ.2 p.1 z p.1⁻¹).symm
  have hy : spikeFun Δ z p.2 = Δ 1 (p.2⁻¹ * z) := by simpa using (hΔ.2 p.2 z p.2⁻¹).symm
  exact lt_of_le_of_lt (hx ▸ hy ▸ hΔ.1.abs_sub_le_right (p.1⁻¹ * z) (p.2⁻¹ * z) 1) hp
/-- By left-right symmetry, for any right-invariant continuous pseudometric `Δ` on a topological
group `G` and `z : G`, the spike function `spikeFun Δ z` is left-uniformly continuous. -/
theorem lemma_spikef_right {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Δ : G → G → ℝ} (hΔ : IsRightInvariantPseudometric Δ)
    (hcont : Continuous (Function.uncurry Δ)) (z : G) :
    @UniformContinuous G ℝ (leftUniformity G) inferInstance (spikeFun Δ z) := by
  let Δ' : G → G → ℝ := fun x y ↦ Δ (z * x⁻¹) (z * y⁻¹)
  have hΔ'_linv : IsLeftInvariantPseudometric Δ' :=
    ⟨⟨fun x ↦ hΔ.1.self (z * x⁻¹), fun x y ↦ hΔ.1.comm (z * x⁻¹) (z * y⁻¹),
      fun x y w ↦ hΔ.1.triangle (z * x⁻¹) (z * y⁻¹) (z * w⁻¹)⟩, fun x y g ↦ by
        change Δ (z * (g * x)⁻¹) (z * (g * y)⁻¹) = Δ (z * x⁻¹) (z * y⁻¹)
        simpa [mul_inv_rev, mul_assoc] using hΔ.2 (z * x⁻¹) (z * y⁻¹) g⁻¹⟩
  have hΔ'_cont : Continuous (Function.uncurry Δ') :=
    hcont.comp ((continuous_const.mul continuous_inv).prodMap (continuous_const.mul continuous_inv))
  rw [uniformContinuous_real_iff_group]; intro ε hε
  refine Filter.mem_of_superset ((hΔ'_linv.mem_uniformPseudometrics_left hΔ'_cont).2 ε hε)
    fun p hp ↦ ?_
  have hx : spikeFun Δ z p.1 = Δ 1 (z * p.1⁻¹) := by simpa using (hΔ.2 p.1 z p.1⁻¹).symm
  have hy : spikeFun Δ z p.2 = Δ 1 (z * p.2⁻¹) := by simpa using (hΔ.2 p.2 z p.2⁻¹).symm
  exact lt_of_le_of_lt (hx ▸ hy ▸ hΔ.1.abs_sub_le_right (z * p.1⁻¹) (z * p.2⁻¹) 1) hp
end SpikeFunctions

/-! ### Embedding theorem for topological groups -/
section GroupEmbeddingTheorem
private lemma umMapId_injective_congr {S : Type*} {uX uY uX' uY' : UniformSpace S}
    (hX : uX = uX') (hY : uY = uY')
    {hφ : @UniformContinuous S S uX uY id} {hφ' : @UniformContinuous S S uX' uY' id}
    (hinj : Function.Injective (@UniformMeasure.map S S uX uY id hφ)) :
    Function.Injective (@UniformMeasure.map S S uX' uY' id hφ') := by
  subst hX; subst hY; exact hinj
private lemma posUmMapId_isEmbedding_congr {S : Type*} {uX uY uX' uY' : UniformSpace S}
    (hX : uX = uX') (hY : uY = uY')
    {hφ : @UniformContinuous S S uX uY id} {hφ' : @UniformContinuous S S uX' uY' id}
    (hemb : @IsEmbedding _ _ (uebPosTopology uX) (uebPosTopology uY)
      (@positiveUniformMeasureMap S S uX uY id hφ)) :
    @IsEmbedding _ _ (uebPosTopology uX') (uebPosTopology uY')
      (@positiveUniformMeasureMap S S uX' uY' id hφ') := by
  subst hX; subst hY; exact hemb
private lemma umMapId_range_inter_congr {S : Type*}
    {uV u₀ u₁ uW uV' u₀' u₁' uW' : UniformSpace S}
    (hV : uV = uV') (h₀ : u₀ = u₀') (h₁ : u₁ = u₁') (hW : uW = uW')
    {hVW : @UniformContinuous S S uV uW id} {h0W : @UniformContinuous S S u₀ uW id}
    {h1W : @UniformContinuous S S u₁ uW id} {hVW' : @UniformContinuous S S uV' uW' id}
    {h0W' : @UniformContinuous S S u₀' uW' id} {h1W' : @UniformContinuous S S u₁' uW' id}
    (hrange : Set.range (@UniformMeasure.map S S uV uW id hVW) =
      Set.range (@UniformMeasure.map S S u₀ uW id h0W) ∩
        Set.range (@UniformMeasure.map S S u₁ uW id h1W)) :
    Set.range (@UniformMeasure.map S S uV' uW' id hVW') =
      Set.range (@UniformMeasure.map S S u₀' uW' id h0W') ∩
        Set.range (@UniformMeasure.map S S u₁' uW' id h1W') := by
  subst hV; subst h₀; subst h₁; subst hW; exact hrange

/-- Embedding theorem for uniform measures on a Hausdorff topological group `G`: injectivity of
all five canonical pushforwards, $\mathsf{UEB}$-topological embeddings on positive cones, and the
range-intersection identity in $\mathfrak{M}_u(\mathsf{u_\wedge} G)$. -/
theorem theorem_embedgroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] :
    (Function.Injective (uniformMeasureMapOfLe (upperUniformity G) (leftUniformity G) inf_le_left) ∧
      Function.Injective
        (uniformMeasureMapOfLe (upperUniformity G) (rightUniformity G) inf_le_right) ∧
      Function.Injective
        (uniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∧
      Function.Injective
        (uniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) ∧
      Function.Injective
        (uniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup)) ∧
    (@IsEmbedding _ _ (uebPosTopology (upperUniformity G)) (uebPosTopology (leftUniformity G))
        (positiveUniformMeasureMapOfLe (upperUniformity G) (leftUniformity G) inf_le_left) ∧
      @IsEmbedding _ _ (uebPosTopology (upperUniformity G)) (uebPosTopology (rightUniformity G))
        (positiveUniformMeasureMapOfLe (upperUniformity G) (rightUniformity G) inf_le_right) ∧
      @IsEmbedding _ _ (uebPosTopology (leftUniformity G)) (uebPosTopology (lowerUniformity G))
        (positiveUniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∧
      @IsEmbedding _ _ (uebPosTopology (rightUniformity G)) (uebPosTopology (lowerUniformity G))
        (positiveUniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) ∧
      @IsEmbedding _ _ (uebPosTopology (upperUniformity G)) (uebPosTopology (lowerUniformity G))
        (positiveUniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup)) ∧
    Set.range (uniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup) =
      Set.range (uniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∩
        Set.range (uniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) := by
  let P₀ : Set (G → G → ℝ) :=
    {Δ | IsLeftInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
  let P₁ : Set (G → G → ℝ) :=
    {Δ | IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
  have hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ := fun _ h ↦ h.1.1
  have hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ := fun _ h ↦ h.1.1
  have hL : inducedUniformSpace P₀ hP₀ = leftUniformity G :=
    (leftUniformity_eq_induced_leftInvariant G).symm
  have hR : inducedUniformSpace P₁ hP₁ = rightUniformity G :=
    (rightUniformity_eq_induced_rightInvariant G).symm
  have hU : inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ = upperUniformity G :=
    (congrArg₂ (· ⊓ ·) hL hR).trans (rfl : leftUniformity G ⊓ rightUniformity G = upperUniformity G)
  have hW : inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁ = lowerUniformity G :=
    (congrArg₂ (· ⊔ ·) hL hR).trans (rfl : leftUniformity G ⊔ rightUniformity G = lowerUniformity G)
  obtain ⟨hinj, hemb, hrange⟩ := theorem_embedgen hP₀ hP₁
    (fun _ _ hne ↦ let ⟨Δ, hl, hc, hd⟩ :=
      pointSeparating_leftInvariant_continuous_pseudometrics G hne; ⟨Δ, ⟨hl, hc⟩, hd⟩)
    (fun _ _ hne ↦ let ⟨Δ, hr, hc, hd⟩ :=
      pointSeparating_rightInvariant_continuous_pseudometrics G hne; ⟨Δ, ⟨hr, hc⟩, hd⟩)
    (fun _ hΔ z ↦ hR.symm ▸ lemma_spikef hΔ.1 hΔ.2 z)
    (fun _ hΔ z ↦ hL.symm ▸ lemma_spikef_right hΔ.1 hΔ.2 z)
  exact ⟨⟨umMapId_injective_congr hU hL hinj.1, umMapId_injective_congr hU hR hinj.2.1,
      umMapId_injective_congr hL hW hinj.2.2.1, umMapId_injective_congr hR hW hinj.2.2.2.1,
      umMapId_injective_congr hU hW hinj.2.2.2.2⟩,
    ⟨posUmMapId_isEmbedding_congr hU hL hemb.1, posUmMapId_isEmbedding_congr hU hR hemb.2.1,
      posUmMapId_isEmbedding_congr hL hW hemb.2.2.1,
      posUmMapId_isEmbedding_congr hR hW hemb.2.2.2.1,
      posUmMapId_isEmbedding_congr hU hW hemb.2.2.2.2⟩,
    umMapId_range_inter_congr hU hL hR hW hrange⟩

/-- On any Hausdorff topological group `G`, all five canonical uniform-measure pushforwards
between `upperUniformity G`, `leftUniformity G`, `rightUniformity G`, and `lowerUniformity G`
are injective. -/
theorem theorem_embedgroup_injective (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    Function.Injective (uniformMeasureMapOfLe (upperUniformity G) (leftUniformity G) inf_le_left) ∧
      Function.Injective
        (uniformMeasureMapOfLe (upperUniformity G) (rightUniformity G) inf_le_right) ∧
      Function.Injective
        (uniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∧
      Function.Injective
        (uniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) ∧
      Function.Injective
        (uniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup) :=
  (theorem_embedgroup G).1

/-- On any Hausdorff topological group `G`, the restrictions of all five canonical
uniform-measure pushforwards to `PositiveUniformMeasure` are topological embeddings. -/
theorem theorem_embedgroup_isEmbedding_positive (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    @IsEmbedding _ _ (uebPosTopology (upperUniformity G)) (uebPosTopology (leftUniformity G))
        (positiveUniformMeasureMapOfLe (upperUniformity G) (leftUniformity G) inf_le_left) ∧
      @IsEmbedding _ _ (uebPosTopology (upperUniformity G)) (uebPosTopology (rightUniformity G))
        (positiveUniformMeasureMapOfLe (upperUniformity G) (rightUniformity G) inf_le_right) ∧
      @IsEmbedding _ _ (uebPosTopology (leftUniformity G)) (uebPosTopology (lowerUniformity G))
        (positiveUniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∧
      @IsEmbedding _ _ (uebPosTopology (rightUniformity G)) (uebPosTopology (lowerUniformity G))
        (positiveUniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) ∧
      @IsEmbedding _ _ (uebPosTopology (upperUniformity G)) (uebPosTopology (lowerUniformity G))
        (positiveUniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup) :=
  (theorem_embedgroup G).2.1

/-- On any Hausdorff topological group `G`, the image of $\mathfrak{M}_u(\mathsf{u_\vee} G)$ in
$\mathfrak{M}_u(\mathsf{u_\wedge} G)$ equals the intersection of the images of
$\mathfrak{M}_u(\mathsf{u_L} G)$ and $\mathfrak{M}_u(\mathsf{u_R} G)$. -/
theorem theorem_embedgroup_range_inter (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    Set.range (uniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup) =
      Set.range (uniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∩
        Set.range (uniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) :=
  (theorem_embedgroup G).2.2

open IsTopologicalGroup in
/-- Direct formulation of the group embedding theorem on `twoSidedUniformSpace G`,
`leftUniformSpace G`, `rightUniformSpace G`, and `roelckeUniformSpace G`. -/
theorem theorem_embedgroup_roelcke (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    (Function.Injective (uniformMeasureMapOfLe (twoSidedUniformSpace G) (leftUniformSpace G)
          (twoSidedUniformSpace_le_leftUniformSpace G)) ∧
      Function.Injective (uniformMeasureMapOfLe (twoSidedUniformSpace G) (rightUniformSpace G)
          (twoSidedUniformSpace_le_rightUniformSpace G)) ∧
      Function.Injective (uniformMeasureMapOfLe (leftUniformSpace G) (roelckeUniformSpace G)
          (leftUniformSpace_le_roelckeUniformSpace G)) ∧
      Function.Injective (uniformMeasureMapOfLe (rightUniformSpace G) (roelckeUniformSpace G)
          (rightUniformSpace_le_roelckeUniformSpace G)) ∧
      Function.Injective (uniformMeasureMapOfLe (twoSidedUniformSpace G) (roelckeUniformSpace G)
          (twoSidedUniformSpace_le_roelckeUniformSpace G))) ∧
    (@IsEmbedding _ _ (uebPosTopology (twoSidedUniformSpace G))
        (uebPosTopology (leftUniformSpace G))
        (positiveUniformMeasureMapOfLe (twoSidedUniformSpace G) (leftUniformSpace G)
          (twoSidedUniformSpace_le_leftUniformSpace G)) ∧
      @IsEmbedding _ _ (uebPosTopology (twoSidedUniformSpace G))
        (uebPosTopology (rightUniformSpace G))
        (positiveUniformMeasureMapOfLe (twoSidedUniformSpace G) (rightUniformSpace G)
          (twoSidedUniformSpace_le_rightUniformSpace G)) ∧
      @IsEmbedding _ _ (uebPosTopology (leftUniformSpace G))
        (uebPosTopology (roelckeUniformSpace G))
        (positiveUniformMeasureMapOfLe (leftUniformSpace G) (roelckeUniformSpace G)
          (leftUniformSpace_le_roelckeUniformSpace G)) ∧
      @IsEmbedding _ _ (uebPosTopology (rightUniformSpace G))
        (uebPosTopology (roelckeUniformSpace G))
        (positiveUniformMeasureMapOfLe (rightUniformSpace G) (roelckeUniformSpace G)
          (rightUniformSpace_le_roelckeUniformSpace G)) ∧
      @IsEmbedding _ _ (uebPosTopology (twoSidedUniformSpace G))
        (uebPosTopology (roelckeUniformSpace G))
        (positiveUniformMeasureMapOfLe (twoSidedUniformSpace G) (roelckeUniformSpace G)
          (twoSidedUniformSpace_le_roelckeUniformSpace G))) ∧
    Set.range (uniformMeasureMapOfLe (twoSidedUniformSpace G) (roelckeUniformSpace G)
        (twoSidedUniformSpace_le_roelckeUniformSpace G)) =
      Set.range (uniformMeasureMapOfLe (leftUniformSpace G) (roelckeUniformSpace G)
          (leftUniformSpace_le_roelckeUniformSpace G)) ∩
        Set.range (uniformMeasureMapOfLe (rightUniformSpace G) (roelckeUniformSpace G)
          (rightUniformSpace_le_roelckeUniformSpace G)) := by
  have hU := upperUniformity_eq_twoSidedUniformSpace G
  have hW := lowerUniformity_eq_roelckeUniformSpace G
  obtain ⟨hinj, hemb, hrange⟩ := theorem_embedgroup G
  exact ⟨⟨umMapId_injective_congr hU rfl hinj.1, umMapId_injective_congr hU rfl hinj.2.1,
      umMapId_injective_congr rfl hW hinj.2.2.1, umMapId_injective_congr rfl hW hinj.2.2.2.1,
      umMapId_injective_congr hU hW hinj.2.2.2.2⟩,
    ⟨posUmMapId_isEmbedding_congr hU rfl hemb.1, posUmMapId_isEmbedding_congr hU rfl hemb.2.1,
      posUmMapId_isEmbedding_congr rfl hW hemb.2.2.1,
      posUmMapId_isEmbedding_congr rfl hW hemb.2.2.2.1,
      posUmMapId_isEmbedding_congr hU hW hemb.2.2.2.2⟩,
    umMapId_range_inter_congr hU rfl rfl hW hrange⟩

private lemma compMapId_isEmbedding_congr {S : Type*} {uX uY uX' uY' : UniformSpace S}
    (hX : uX = uX') (hY : uY = uY')
    {hφ : @UniformContinuous S S uX uY id} {hφ' : @UniformContinuous S S uX' uY' id}
    (hemb : @IsEmbedding _ _ (uebCompTopology uX) (uebCompTopology uY)
      (@uniformCompletionMap S S uX uY id hφ)) :
    @IsEmbedding _ _ (uebCompTopology uX') (uebCompTopology uY')
      (@uniformCompletionMap S S uX' uY' id hφ') := by
  subst hX; subst hY; exact hemb

private lemma compMapId_range_inter_congr {S : Type*}
    {uV u₀ u₁ uW uV' u₀' u₁' uW' : UniformSpace S}
    (hV : uV = uV') (h₀ : u₀ = u₀') (h₁ : u₁ = u₁') (hW : uW = uW')
    {hVW : @UniformContinuous S S uV uW id} {h0W : @UniformContinuous S S u₀ uW id}
    {h1W : @UniformContinuous S S u₁ uW id} {hVW' : @UniformContinuous S S uV' uW' id}
    {h0W' : @UniformContinuous S S u₀' uW' id} {h1W' : @UniformContinuous S S u₁' uW' id}
    (hrange : Set.range (@uniformCompletionMap S S uV uW id hVW) =
      Set.range (@uniformCompletionMap S S u₀ uW id h0W) ∩
        Set.range (@uniformCompletionMap S S u₁ uW id h1W)) :
    Set.range (@uniformCompletionMap S S uV' uW' id hVW') =
      Set.range (@uniformCompletionMap S S u₀' uW' id h0W') ∩
        Set.range (@uniformCompletionMap S S u₁' uW' id h1W') := by
  subst hV; subst h₀; subst h₁; subst hW; exact hrange

/-- Diagram (1) completion embedding theorem (`main.tex:124–130, 171`, Roelcke–Dierolf [10.9]
for groups): on any Hausdorff topological group `G`, all five canonical maps between the uniform
completions of $\mathsf{u_\vee} G$, $\mathsf{u_L} G$, $\mathsf{u_R} G$, and $\mathsf{u_\wedge} G$
are topological embeddings, and the image of $\widehat{\mathsf{u_\vee} G}$ in
$\widehat{\mathsf{u_\wedge} G}$ equals the intersection of the images of $\widehat{\mathsf{u_L} G}$
and $\widehat{\mathsf{u_R} G}$. -/
theorem theorem_embedgroup_completion (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    (@IsEmbedding _ _ (uebCompTopology (upperUniformity G)) (uebCompTopology (leftUniformity G))
        (uniformCompletionMapOfLe (upperUniformity G) (leftUniformity G) inf_le_left) ∧
      @IsEmbedding _ _ (uebCompTopology (upperUniformity G)) (uebCompTopology (rightUniformity G))
        (uniformCompletionMapOfLe (upperUniformity G) (rightUniformity G) inf_le_right) ∧
      @IsEmbedding _ _ (uebCompTopology (leftUniformity G)) (uebCompTopology (lowerUniformity G))
        (uniformCompletionMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∧
      @IsEmbedding _ _ (uebCompTopology (rightUniformity G)) (uebCompTopology (lowerUniformity G))
        (uniformCompletionMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) ∧
      @IsEmbedding _ _ (uebCompTopology (upperUniformity G)) (uebCompTopology (lowerUniformity G))
        (uniformCompletionMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup)) ∧
    Set.range (uniformCompletionMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup) =
      Set.range (uniformCompletionMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∩
        Set.range (uniformCompletionMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) :=
  by
  let P₀ : Set (G → G → ℝ) :=
    {Δ | IsLeftInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
  let P₁ : Set (G → G → ℝ) :=
    {Δ | IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
  have hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ := fun _ h ↦ h.1.1
  have hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ := fun _ h ↦ h.1.1
  have hL : inducedUniformSpace P₀ hP₀ = leftUniformity G :=
    (leftUniformity_eq_induced_leftInvariant G).symm
  have hR : inducedUniformSpace P₁ hP₁ = rightUniformity G :=
    (rightUniformity_eq_induced_rightInvariant G).symm
  have hU : inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ = upperUniformity G :=
    (congrArg₂ (· ⊓ ·) hL hR).trans (rfl : leftUniformity G ⊓ rightUniformity G = upperUniformity G)
  have hW : inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁ = lowerUniformity G :=
    (congrArg₂ (· ⊔ ·) hL hR).trans (rfl : leftUniformity G ⊔ rightUniformity G = lowerUniformity G)
  obtain ⟨hemb, hrange⟩ := theorem_embedgen_completion hP₀ hP₁
    (fun _ _ hne ↦ let ⟨Δ, hl, hc, hd⟩ :=
      pointSeparating_leftInvariant_continuous_pseudometrics G hne; ⟨Δ, ⟨hl, hc⟩, hd⟩)
    (fun _ _ hne ↦ let ⟨Δ, hr, hc, hd⟩ :=
      pointSeparating_rightInvariant_continuous_pseudometrics G hne; ⟨Δ, ⟨hr, hc⟩, hd⟩)
    (fun _ hΔ z ↦ hR.symm ▸ lemma_spikef hΔ.1 hΔ.2 z)
    (fun _ hΔ z ↦ hL.symm ▸ lemma_spikef_right hΔ.1 hΔ.2 z)
  exact ⟨⟨compMapId_isEmbedding_congr hU hL hemb.1, compMapId_isEmbedding_congr hU hR hemb.2.1,
      compMapId_isEmbedding_congr hL hW hemb.2.2.1, compMapId_isEmbedding_congr hR hW hemb.2.2.2.1,
      compMapId_isEmbedding_congr hU hW hemb.2.2.2.2⟩,
    compMapId_range_inter_congr hU hL hR hW hrange⟩
end GroupEmbeddingTheorem

/-! ### Non-embedding of full uniform-measure spaces when $\mathsf{u_L} G \neq \mathsf{u_R} G$ -/
section FullSpaceSharpness
/-- Group inversion pulls `leftUniformity G` back to `rightUniformity G`. -/
theorem comap_inv_leftUniformity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    UniformSpace.comap (Inv.inv : G → G) (leftUniformity G) = rightUniformity G := by
  apply UniformSpace.ext
  rw [uniformity_comap, uniformity_eq_comap_nhds_one_left, uniformity_eq_comap_nhds_one',
    Filter.comap_comap]
  refine Filter.ext fun E ↦ ⟨fun ⟨U, hU, hUE⟩ ↦ ?_, fun ⟨U, hU, hUE⟩ ↦ ?_⟩
  · refine Filter.mem_comap.2 ⟨U⁻¹, inv_mem_nhds_one G hU, fun p hp ↦ hUE ?_⟩
    simpa [Function.comp_def, mul_inv_rev] using (Set.mem_inv.1 hp : (p.2 * p.1⁻¹)⁻¹ ∈ U)
  · refine Filter.mem_comap.2 ⟨U⁻¹, inv_mem_nhds_one G hU, fun p hp ↦ hUE ?_⟩
    simpa [Function.comp_def, mul_inv_rev] using (Set.mem_inv.1 hp : ((p.1⁻¹)⁻¹ * p.2⁻¹)⁻¹ ∈ U)
private lemma comap_inv_rightUniformity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    UniformSpace.comap (Inv.inv : G → G) (rightUniformity G) = leftUniformity G := by
  rw [← comap_inv_leftUniformity G, ← UniformSpace.comap_comap,
    show (Inv.inv : G → G) ∘ Inv.inv = id from funext inv_inv, UniformSpace.comap_id]; rfl
private lemma not_left_le_right_and_not_right_le_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hne : leftUniformity G ≠ rightUniformity G) :
    ¬ (leftUniformity G ≤ rightUniformity G) ∧ ¬ (rightUniformity G ≤ leftUniformity G) := by
  refine ⟨fun hle ↦ hne (le_antisymm hle ?_), fun hle ↦ hne (le_antisymm ?_ hle)⟩
  · have h : UniformSpace.comap (Inv.inv : G → G) (leftUniformity G) ≤
        UniformSpace.comap (Inv.inv : G → G) (rightUniformity G) := UniformSpace.comap_monotone hle
    rwa [comap_inv_leftUniformity G, comap_inv_rightUniformity G] at h
  · have h : UniformSpace.comap (Inv.inv : G → G) (rightUniformity G) ≤
        UniformSpace.comap (Inv.inv : G → G) (leftUniformity G) := UniformSpace.comap_monotone hle
    rwa [comap_inv_rightUniformity G, comap_inv_leftUniformity G] at h
/-- Whenever `leftUniformity G ≠ rightUniformity G`, all five uniformity pairs in the group
uniformity lattice are strictly unequal. -/
theorem uniformities_pairwise_ne_of_left_ne_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hne : leftUniformity G ≠ rightUniformity G) :
    upperUniformity G ≠ leftUniformity G ∧ upperUniformity G ≠ rightUniformity G ∧
      leftUniformity G ≠ lowerUniformity G ∧ rightUniformity G ≠ lowerUniformity G ∧
      upperUniformity G ≠ lowerUniformity G := by
  obtain ⟨hnLR, hnRL⟩ := not_left_le_right_and_not_right_le_left hne
  have hUL : upperUniformity G ≤ leftUniformity G := inf_le_left
  have hUR : upperUniformity G ≤ rightUniformity G := inf_le_right
  have hLW : leftUniformity G ≤ lowerUniformity G := le_sup_left
  have hRW : rightUniformity G ≤ lowerUniformity G := le_sup_right
  exact ⟨fun h ↦ hnLR (h ▸ hUR), fun h ↦ hnRL (h ▸ hUL), fun h ↦ hnRL (h ▸ hRW),
    fun h ↦ hnLR (h ▸ hLW), fun h ↦ hnLR (hLW.trans (h.symm.trans_le hUR))⟩
private lemma isUniformAddGroup_comap_hom {A B : Type*} [AddGroup A] [AddGroup B]
    [uB : UniformSpace B] [IsUniformAddGroup B] (φ : A →+ B) :
    @IsUniformAddGroup A (UniformSpace.comap φ uB) _ := by
  let _ : UniformSpace A := UniformSpace.comap φ uB
  refine ⟨uniformContinuous_comap' ?_⟩
  rw [show φ ∘ (fun p : A × A ↦ p.1 - p.2) = (fun q : B × B ↦ q.1 - q.2) ∘ Prod.map φ φ by
    ext p; exact map_sub φ p.1 p.2]
  exact uniformContinuous_sub.comp ((uniformContinuous_comap.comp uniformContinuous_fst).prodMk
    (uniformContinuous_comap.comp uniformContinuous_snd))
/-- `UniformMeasure X` equipped with the subspace uniformity of `uebUniformSpace X` is a
uniform additive group. -/
theorem isUniformAddGroup_uniformMeasure (X : Type*) [UniformSpace X] :
    @IsUniformAddGroup (UniformMeasure X)
      (UniformSpace.comap Subtype.val (uebUniformSpace X)) _ := by
  have hUb : @IsUniformAddGroup (UbDual X) (uebUniformSpace X) _ :=
    @isUniformAddGroup_comap_hom (UbDual X) _ _ _ inferInstance inferInstance
      (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ {H | IsUEB X H}).toAddMonoidHom
  exact @isUniformAddGroup_comap_hom (UniformMeasure X) (UbDual X) _ _
    (uebUniformSpace X) hUb (UniformMeasure X).subtype
private lemma hasBasis_uniformity_ueb_local (X : Type*) [UniformSpace X] :
    (@uniformity (UbDual X) (uebUniformSpace X)).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {p : UbDual X × UbDual X | ∀ f ∈ Hε.1, dist (p.1 f) (p.2 f) < Hε.2}) := by
  have h_coe := UniformConvergenceCLM.isUniformInducing_coeFn (RingHom.id ℝ) ℝ {H | IsUEB X H}
  have hbas := UniformOnFun.hasBasis_uniformity (α := BoundedUniformContinuousFunction X) (β := ℝ)
    {H | IsUEB X H} ⟨{BoundedUniformContinuousFunction.one X}, IsUEB.singleton_one⟩
    (fun H₁ hH₁ H₂ hH₂ ↦ ⟨H₁ ∪ H₂, hH₁.union hH₂, Set.subset_union_left, Set.subset_union_right⟩)
  rw [show @uniformity (UbDual X) (uebUniformSpace X) =
      Filter.comap (fun p : UbDual X × UbDual X ↦
        (UniformOnFun.ofFun {H | IsUEB X H} (p.1 : BoundedUniformContinuousFunction X → ℝ),
         UniformOnFun.ofFun {H | IsUEB X H} (p.2 : BoundedUniformContinuousFunction X → ℝ)))
        (𝓤 (BoundedUniformContinuousFunction X →ᵤ[{H | IsUEB X H}] ℝ)) by
    rw [uniformity_comap, ← h_coe.comap_uniformity, Filter.comap_comap]; rfl]
  refine (hbas.comap _).to_hasBasis ?_ ?_
  · rintro ⟨H, V⟩ ⟨hH, hV⟩
    obtain ⟨ε, hε, hεV⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hV
    exact ⟨⟨H, ε⟩, ⟨hH, hε⟩, fun p hp f hf ↦ hεV (hp f hf)⟩
  · rintro ⟨H, ε⟩ ⟨hH, hε⟩
    exact ⟨⟨H, {q : ℝ × ℝ | dist q.1 q.2 < ε}⟩, ⟨hH, Metric.dist_mem_uniformity hε⟩, fun _ hp ↦ hp⟩

private lemma exists_pseudometric_of_mem_uniformity_local {S : Type*} (u : UniformSpace S)
    {W : Set (S × S)} (hW : W ∈ 𝓤[u]) :
    ∃ Δ : S → S → ℝ, Δ ∈ @uniformPseudometrics S u ∧ (∀ x y, Δ x y ≤ 1) ∧
      {p : S × S | Δ p.1 p.2 < 1 / 2} ⊆ W := by
  classical
  let Good := {E : Set (S × S) // E ∈ 𝓤[u] ∧ Prod.swap ⁻¹' E = E}
  have step : ∀ E : Good, ∃ E' : Good, SetRel.comp (SetRel.comp E'.1 E'.1) E'.1 ⊆ E.1 := fun E ↦ by
    obtain ⟨E₁, hE₁, hcomp1⟩ := @comp_mem_uniformity_sets S u E.1 E.2.1
    obtain ⟨E₂, hE₂, hcomp2⟩ := @comp_mem_uniformity_sets S u E₁ hE₁
    exact ⟨⟨E₂ ∩ Prod.swap ⁻¹' E₂, Filter.inter_mem hE₂ (@symm_le_uniformity S u E₂ hE₂),
      by ext p; simp [and_comm]⟩, fun ⟨a, d⟩ ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦
        hcomp1 ⟨c, hcomp2 ⟨b, hab.1, hbc.1⟩, hcomp2 ⟨d, hcd.1, @refl_mem_uniformity S u d E₂ hE₂⟩⟩⟩
  choose next hnext using step
  let seq : ℕ → Good := Nat.rec
    ⟨W ∩ Prod.swap ⁻¹' W, Filter.inter_mem hW (@symm_le_uniformity S u W hW),
      by ext p; simp [and_comm]⟩ (fun _ prev ↦ next prev)
  let E : ℕ → Set (S × S) := fun n ↦ (seq n).1
  have hrefl : ∀ n (x : S), (x, x) ∈ E n := fun n x ↦ @refl_mem_uniformity S u x _ (seq n).2.1
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun n p hp ↦
    hnext (seq n) ⟨p.2, ⟨p.2, hp, hrefl (n + 1) p.2⟩, hrefl (n + 1) p.2⟩
  let d : S → S → ℝ≥0 := fun x y ↦ if h : ∃ n, (x, y) ∉ E n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d, hrefl]
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by
    have hiff : ∀ n, (x, y) ∈ E n ↔ (y, x) ∈ E n := fun n ↦ by
      have hsym := (seq n).2.2
      exact ⟨fun h ↦ by change (x, y) ∈ (seq n).1 at h; rw [← hsym] at h; exact h,
        fun h ↦ by change (x, y) ∈ (seq n).1; rw [← hsym]; exact h⟩
    simp only [d, hiff]
  have half_pow_le : ∀ {x y : S} {n : ℕ}, (1 / 2 : ℝ≥0) ^ n ≤ d x y ↔ (x, y) ∉ E n :=
    fun {x y n} ↦ by
      have hr₁ : (0 : ℝ≥0) < 1 / 2 := half_pos one_pos
      have hr₂ : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
      simp only [d]; split_ifs with h
      · rw [(pow_right_strictAnti₀ hr₁ hr₂).le_iff_ge, Nat.find_le_iff]
        exact ⟨fun ⟨m, hmn, hm⟩ hn ↦ hm (hE_anti hmn hn), fun hn ↦ ⟨n, le_rfl, hn⟩⟩
      · push Not at h; simp only [h n, not_true, (pow_pos hr₁ n).not_ge]
  have hd_four : ∀ x₁ x₂ x₃ x₄ : S, d x₁ x₄ ≤ 2 * max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) :=
    fun x₁ x₂ x₃ x₄ ↦ by
      by_cases Hfind : ∃ n, (x₁, x₄) ∉ E n
      · rw [show d x₁ x₄ = (1 / 2 : ℝ≥0) ^ Nat.find Hfind by simp only [d, Hfind, ↓reduceDIte],
          ← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ,
          le_max_iff, le_max_iff, half_pow_le, half_pow_le, half_pow_le]
        by_contra hnot; push Not at hnot
        exact Nat.find_spec Hfind
          (hnext (seq (Nat.find Hfind)) ⟨x₃, ⟨x₂, hnot.1, hnot.2.1⟩, hnot.2.2⟩)
      · rw [show d x₁ x₄ = 0 by simp only [d, Hfind, ↓reduceDIte]]; exact zero_le
  let pm : PseudoMetricSpace S := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  let Δ₀ : S → S → ℝ := fun x y ↦ @dist S pm.toDist x y
  have hΔ_bd := isBoundedPseudometric_minPseudometricOne
    (Δ := Δ₀) ⟨pm.dist_self, pm.dist_comm, pm.dist_triangle⟩
  refine ⟨minPseudometricOne Δ₀, ⟨hΔ_bd.1, fun ε hε ↦ ?_⟩, fun _ _ ↦ min_le_left _ _, fun p hp ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.mem_of_superset (seq n).2.1 fun p hp ↦ ?_
    have hnot : ¬ ((1 / 2 : ℝ≥0) ^ n ≤ d p.1 p.2) := by
      rw [half_pow_le, Classical.not_not]; exact hp
    have hd_lt : (d p.1 p.2 : ℝ) < (1 / 2 : ℝ) ^ n := by exact_mod_cast not_le.1 hnot
    exact (min_le_right 1 _).trans_lt ((PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm
      p.1 p.2).trans_lt (lt_trans hd_lt hn))
  · change min 1 (Δ₀ p.1 p.2) < 1 / 2 at hp
    have hlt0 : Δ₀ p.1 p.2 < 1 / 2 := by
      by_contra hge; push Not at hge; linarith [le_min (by norm_num : (1 / 2 : ℝ) ≤ 1) hge]
    have hmemE₀ : p ∈ E 0 := by
      by_contra hnot
      have hfind : ∃ k, p ∉ E k := ⟨0, hnot⟩
      have hd_eq : d p.1 p.2 = 1 := by
        simp only [d, hfind, ↓reduceDIte, (Nat.find_eq_zero hfind).mpr hnot, pow_zero]
      have := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm hd_four p.1 p.2
      rw [hd_eq] at this; have h2le : (1 : ℝ) ≤ 2 * Δ₀ p.1 p.2 := by exact_mod_cast this
      linarith
    exact hmemE₀.1

/-- Canonical point-mass map $\partial : X \to \mathfrak{M}_u(X)$ sending $x \mapsto \partial(x)$.
-/
def uniformMeasurePointMass (X : Type*) [UniformSpace X] (x : X) : UniformMeasure X :=
  ⟨pointMass X x, by
    let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
    have _ := continuousAdd_ueb X
    have _ : ContinuousConstSMul ℝ (UbDual X) :=
      ⟨fun c ↦ (continuousSMul_ueb X).continuous_smul.comp (continuous_const.prodMk continuous_id)⟩
    exact Submodule.le_topologicalClosure (molecularSubmodule X) (Submodule.subset_span ⟨x, rfl⟩)⟩

@[simp]
theorem uniformMeasurePointMass_coe (X : Type*) [UniformSpace X] (x : X) :
    (uniformMeasurePointMass X x : UbDual X) = pointMass X x := by
  rfl

private def pointMassDiff {X : Type*} (u : UniformSpace X) (x y : X) : @UniformMeasure X u := by
  let _ := u; exact uniformMeasurePointMass X x - uniformMeasurePointMass X y

private lemma pointMassDiff_apply {X : Type*} (u : UniformSpace X) (x y : X)
    (f : @BoundedUniformContinuousFunction X u) :
    (pointMassDiff u x y).1 f = f x - f y := by
  let _ := u; rfl

/-- Every uniform space `X` embeds uniformly (`IsUniformInducing`) into `UniformMeasure X`
equipped with its additive `uebUniformSpace` uniformity via `uniformMeasurePointMass X`. -/
theorem isUniformInducing_uniformMeasurePointMass (X : Type*) [UniformSpace X] :
    @IsUniformInducing X (UniformMeasure X) ‹UniformSpace X›
      (UniformSpace.comap Subtype.val (uebUniformSpace X)) (uniformMeasurePointMass X) := by
  refine @IsUniformInducing.mk X (UniformMeasure X) ‹UniformSpace X›
    (UniformSpace.comap Subtype.val (uebUniformSpace X)) (uniformMeasurePointMass X) ?_
  rw [@uniformity_comap _ _ (uebUniformSpace X) Subtype.val, Filter.comap_comap]
  refine Filter.ext fun W ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
  · obtain ⟨⟨H, ε⟩, ⟨hH, hε⟩, hsub⟩ :=
      ((hasBasis_uniformity_ueb_local X).comap
        (fun p : X × X ↦ (pointMass X p.1, pointMass X p.2))).mem_iff.1 hW
    exact Filter.mem_of_superset
      (hH.1 {q : ℝ × ℝ | dist q.1 q.2 < ε} (Metric.dist_mem_uniformity hε))
      fun p hp ↦ hsub fun f hf ↦ hp ⟨f, hf⟩
  · obtain ⟨Δ, hΔ, hΔ_le, hΔW⟩ := exists_pseudometric_of_mem_uniformity_local ‹UniformSpace X› hW
    let sp : X → BoundedUniformContinuousFunction X := fun z ↦
      ⟨spikeFun Δ z, uniformContinuous_spikeFun hΔ z, ⟨1, fun x y ↦ by
        rw [Real.dist_eq, spikeFun_apply, spikeFun_apply]
        exact (hΔ.1.abs_sub_le x y z).trans (hΔ_le x y)⟩⟩
    have hH : IsUEB X (Set.range sp) := by
      refine ⟨fun U hU ↦ ?_, isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩⟩
      · obtain ⟨ε, hε, hεU⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hU
        filter_upwards [hΔ.2 ε hε] with p hp ⟨_, z, rfl⟩
        exact hεU (by
          change dist (spikeFun Δ z p.1) (spikeFun Δ z p.2) < ε
          rw [Real.dist_eq, spikeFun_apply, spikeFun_apply]
          exact (hΔ.1.abs_sub_le p.1 p.2 z).trans_lt hp)
      · rintro _ ⟨z, rfl⟩
        rw [BoundedUniformContinuousFunction.norm_le zero_le_one]; intro x
        rw [BoundedUniformContinuousFunction.coe_mk, spikeFun_apply,
          abs_of_nonneg (hΔ.1.nonneg x z)]
        exact hΔ_le x z
    refine ((hasBasis_uniformity_ueb_local X).comap
      (fun p : X × X ↦ (pointMass X p.1, pointMass X p.2))).mem_iff.2
      ⟨⟨Set.range sp, 1 / 2⟩, ⟨hH, by norm_num⟩, fun p hp ↦ hΔW ?_⟩
    have hpy := hp (sp p.2) ⟨p.2, rfl⟩
    simp only [pointMass_apply, sp, BoundedUniformContinuousFunction.coe_mk, spikeFun_apply,
      hΔ.1.self p.2, Real.dist_eq, sub_zero, abs_of_nonneg (hΔ.1.nonneg p.1 p.2)] at hpy
    exact hpy

private lemma hasBasis_nhds_zero_uniformMeasure {X : Type*} (u : UniformSpace X) :
    (@nhds (@UniformMeasure X u) (uebUmTopology u) 0).HasBasis
      (fun Hε : Set (@BoundedUniformContinuousFunction X u) × ℝ ↦ @IsUEB X u Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {m : @UniformMeasure X u | ∀ f ∈ Hε.1, dist (m.1 f) 0 < Hε.2}) := by
  have hnhds : @nhds (@UniformMeasure X u) (uebUmTopology u) 0 =
      Filter.comap Subtype.val (Filter.comap (Prod.mk (0 : @UbDual X u))
        (@uniformity (@UbDual X u) (@uebUniformSpace X u))) := by
    rw [@nhds_induced _ _ (@uebTopologicalSpace X u) Subtype.val 0]
    change Filter.comap Subtype.val
      (@nhds (@UbDual X u) (@uebUniformSpace X u).toTopologicalSpace 0) = _
    rw [@UniformSpace.nhds_eq_comap_uniformity _ (@uebUniformSpace X u)]; rfl
  rw [hnhds]
  refine (((@hasBasis_uniformity_ueb_local X u).comap _).comap _).congr
    (fun _ ↦ Iff.rfl) fun _ _ ↦ ?_
  let _ := u; ext m; simp only [Set.mem_preimage, Set.mem_ofPred_eq, zero_apply, dist_comm]

/-- If `u₁ ≤ u₂` on `S` and `UniformMeasure.map` along `id : (S, u₁) → (S, u₂)` is `IsInducing`
for the `uebTopologicalSpace` subtype topologies, then `u₁ = u₂`. -/
theorem eq_of_isInducing_uniformMeasureMap_id {S : Type*} {u₁ u₂ : UniformSpace S}
    (hle : u₁ ≤ u₂)
    (hind : @IsInducing _ _ (uebUmTopology u₁) (uebUmTopology u₂)
      (uniformMeasureMapOfLe u₁ u₂ hle)) :
    u₁ = u₂ := by
  refine le_antisymm hle (UniformSpace.le_def.2 fun W hW ↦ ?_)
  let L := uniformMeasureMapOfLe u₁ u₂ hle
  have hL0 : L 0 = 0 := Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
  obtain ⟨heq_ind⟩ := hind
  obtain ⟨hcomap⟩ := @isUniformInducing_uniformMeasurePointMass S u₁
  have hW_comap : W ∈ Filter.comap
      (Prod.map (@uniformMeasurePointMass S u₁) (@uniformMeasurePointMass S u₁))
      𝓤[UniformSpace.comap Subtype.val (@uebUniformSpace S u₁)] := hcomap.symm ▸ hW
  rw [@uniformity_comap _ _ (@uebUniformSpace S u₁) Subtype.val, Filter.comap_comap] at hW_comap
  obtain ⟨⟨H₁, ε₁⟩, ⟨hH₁, hε₁⟩, hsub₁⟩ :=
    ((@hasBasis_uniformity_ueb_local S u₁).comap
      (fun p : S × S ↦ (@pointMass S u₁ p.1, @pointMass S u₁ p.2))).mem_iff.1 hW_comap
  have hU₁ : {m : @UniformMeasure S u₁ | ∀ f ∈ H₁, dist (m.1 f) 0 < ε₁} ∈
      @nhds (@UniformMeasure S u₁) (uebUmTopology u₁) 0 :=
    (hasBasis_nhds_zero_uniformMeasure u₁).mem_of_mem (i := ⟨H₁, ε₁⟩) ⟨hH₁, hε₁⟩
  rw [heq_ind, @nhds_induced _ _ (uebUmTopology u₂) L 0, hL0] at hU₁
  obtain ⟨⟨H₂, ε₂⟩, ⟨hH₂, hε₂⟩, hsub₂⟩ :=
    ((hasBasis_nhds_zero_uniformMeasure u₂).comap L).mem_iff.1 hU₁
  refine Filter.mem_of_superset
    (hH₂.1 {q : ℝ × ℝ | dist q.1 q.2 < ε₂} (Metric.dist_mem_uniformity hε₂))
    fun p hp ↦ hsub₁ fun f hf ↦ ?_
  have hm_mem : pointMassDiff u₁ p.1 p.2 ∈
      {n : @UniformMeasure S u₁ | ∀ f' ∈ H₁, dist (n.1 f') 0 < ε₁} := by
    refine hsub₂ fun g hg ↦ ?_
    have hLg : (L (pointMassDiff u₁ p.1 p.2)).1 g = g p.1 - g p.2 := by
      rw [UniformMeasure.map_of_le_apply hle, pointMassDiff_apply]; rfl
    rw [hLg, Real.dist_eq, sub_zero, ← Real.dist_eq]; exact hp ⟨g, hg⟩
  have hmf := hm_mem f hf
  rw [pointMassDiff_apply, Real.dist_eq, sub_zero, ← Real.dist_eq] at hmf
  simpa only [@pointMass_apply S u₁] using hmf

/-- If `u₁ ≤ u₂` on `S` and `UniformMeasure.map` along `id : (S, u₁) → (S, u₂)` is a topological
embedding in the `uebTopologicalSpace` subtype topologies, then `u₁ = u₂`. -/
theorem eq_of_isEmbedding_uniformMeasureMap_id {S : Type*} {u₁ u₂ : UniformSpace S}
    (hle : u₁ ≤ u₂)
    (hemb : @IsEmbedding _ _ (uebUmTopology u₁) (uebUmTopology u₂)
      (uniformMeasureMapOfLe u₁ u₂ hle)) :
    u₁ = u₂ := by
  obtain ⟨⟨heq_ind⟩, _⟩ := hemb
  exact eq_of_isInducing_uniformMeasureMap_id hle
    (@IsInducing.mk _ _ (uebUmTopology u₁) (uebUmTopology u₂) _ heq_ind)

/-- Whenever `leftUniformity G ≠ rightUniformity G`, none of the five canonical pushforward
mappings between the full uniform-measure spaces on `G` is a topological embedding. -/
theorem not_isEmbedding_uniformMeasure_of_left_ne_right {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hne : leftUniformity G ≠ rightUniformity G) :
    ¬ @IsEmbedding _ _ (uebUmTopology (upperUniformity G)) (uebUmTopology (leftUniformity G))
        (uniformMeasureMapOfLe (upperUniformity G) (leftUniformity G) inf_le_left) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (upperUniformity G)) (uebUmTopology (rightUniformity G))
        (uniformMeasureMapOfLe (upperUniformity G) (rightUniformity G) inf_le_right) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (leftUniformity G)) (uebUmTopology (lowerUniformity G))
        (uniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (rightUniformity G)) (uebUmTopology (lowerUniformity G))
        (uniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (upperUniformity G)) (uebUmTopology (lowerUniformity G))
        (uniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup) := by
  obtain ⟨hUL, hUR, hLW, hRW, hUW⟩ := uniformities_pairwise_ne_of_left_ne_right hne
  exact ⟨fun h ↦ hUL (eq_of_isEmbedding_uniformMeasureMap_id inf_le_left h),
    fun h ↦ hUR (eq_of_isEmbedding_uniformMeasureMap_id inf_le_right h),
    fun h ↦ hLW (eq_of_isEmbedding_uniformMeasureMap_id le_sup_left h),
    fun h ↦ hRW (eq_of_isEmbedding_uniformMeasureMap_id le_sup_right h),
    fun h ↦ hUW (eq_of_isEmbedding_uniformMeasureMap_id inf_le_sup h)⟩

/-- Whenever `G` is not a SIN group (`¬ TopologicalGroup.IsSINGroup G`), none of the five
canonical pushforward mappings between the full uniform-measure spaces on `G` is an embedding. -/
theorem not_isEmbedding_uniformMeasure_of_not_isSINGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hSIN : ¬ TopologicalGroup.IsSINGroup G) :
    ¬ @IsEmbedding _ _ (uebUmTopology (upperUniformity G)) (uebUmTopology (leftUniformity G))
        (uniformMeasureMapOfLe (upperUniformity G) (leftUniformity G) inf_le_left) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (upperUniformity G)) (uebUmTopology (rightUniformity G))
        (uniformMeasureMapOfLe (upperUniformity G) (rightUniformity G) inf_le_right) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (leftUniformity G)) (uebUmTopology (lowerUniformity G))
        (uniformMeasureMapOfLe (leftUniformity G) (lowerUniformity G) le_sup_left) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (rightUniformity G)) (uebUmTopology (lowerUniformity G))
        (uniformMeasureMapOfLe (rightUniformity G) (lowerUniformity G) le_sup_right) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology (upperUniformity G)) (uebUmTopology (lowerUniformity G))
        (uniformMeasureMapOfLe (upperUniformity G) (lowerUniformity G) inf_le_sup) :=
  not_isEmbedding_uniformMeasure_of_left_ne_right fun heq ↦
    hSIN ((TopologicalGroup.leftUniformSpace_eq_rightUniformSpace_iff_isSINGroup G).mp heq)
end FullSpaceSharpness

/-! ### Intended-domain non-vacuity and sharpness on `Equiv.Perm ℕ` -/
section PermNatWitness
/-- Left uniformity on `Equiv.Perm ℕ` equipped with pointwise convergence. -/
abbrev permNatLeftU : UniformSpace (Equiv.Perm ℕ) :=
  @leftUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat
/-- Right uniformity on `Equiv.Perm ℕ` equipped with pointwise convergence. -/
abbrev permNatRightU : UniformSpace (Equiv.Perm ℕ) :=
  @rightUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat
/-- Upper uniformity on `Equiv.Perm ℕ` equipped with pointwise convergence. -/
abbrev permNatUpperU : UniformSpace (Equiv.Perm ℕ) :=
  @upperUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat
/-- Lower (Roelcke) uniformity on `Equiv.Perm ℕ` equipped with pointwise convergence. -/
abbrev permNatLowerU : UniformSpace (Equiv.Perm ℕ) :=
  @lowerUniformity (Equiv.Perm ℕ) _ instTopologicalSpacePermNat instIsTopologicalGroupPermNat

/-- On `Equiv.Perm ℕ` with pointwise convergence, left and right uniformities are distinct. -/
theorem leftUniformity_ne_rightUniformity_permNat : permNatLeftU ≠ permNatRightU := by
  intro heq
  have hlow : permNatLowerU = permNatRightU :=
    (congrArg (· ⊔ permNatRightU) heq).trans (@sup_idem (UniformSpace (Equiv.Perm ℕ)) _ _)
  let _ : UniformSpace (Equiv.Perm ℕ) := permNatRightU
  obtain ⟨f, hf_unbdd⟩ := exists_unbounded_uniformlyContinuousFunction_right_permNat
  obtain ⟨C, hC⟩ := forall_bounded_uniformlyContinuousFunction_lower_permNat
    (@UniformlyContinuousFunction.mk (Equiv.Perm ℕ) permNatLowerU f.toFun
      (hlow ▸ f.uniformContinuous_toFun))
  obtain ⟨σ, hσ⟩ := hf_unbdd C
  have hle : f σ ≤ C := (le_abs_self (f σ)).trans (hC σ)
  linarith

/-- `Equiv.Perm ℕ` equipped with the topology of pointwise convergence fails `IsSINGroup`. -/
theorem not_isSINGroup_permNat :
    ¬ @TopologicalGroup.IsSINGroup (Equiv.Perm ℕ) _ instTopologicalSpacePermNat := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat
  have _ : IsTopologicalGroup (Equiv.Perm ℕ) := instIsTopologicalGroupPermNat
  exact fun hSIN ↦ leftUniformity_ne_rightUniformity_permNat
    ((TopologicalGroup.leftUniformSpace_eq_rightUniformSpace_iff_isSINGroup (Equiv.Perm ℕ)).mpr
      hSIN)

/-- `Equiv.Perm ℕ` equipped with the topology of pointwise convergence is Roelcke precompact. -/
theorem instIsRoelckePrecompactPermNat :
    @TopologicalGroup.IsRoelckePrecompact (Equiv.Perm ℕ) _
      instTopologicalSpacePermNat instIsTopologicalGroupPermNat := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := instTopologicalSpacePermNat
  have _ : IsTopologicalGroup (Equiv.Perm ℕ) := instIsTopologicalGroupPermNat
  refine ⟨?_⟩; have h := totallyBounded_lowerUniformity_permNat
  rwa [lowerUniformity_eq_roelckeUniformSpace (Equiv.Perm ℕ)] at h

/-- Concrete instantiation of the group embedding theorem on `Equiv.Perm ℕ`. -/
theorem theorem_embedgroup_permNat :
    (Function.Injective (uniformMeasureMapOfLe permNatUpperU permNatLeftU inf_le_left) ∧
      Function.Injective (uniformMeasureMapOfLe permNatUpperU permNatRightU inf_le_right) ∧
      Function.Injective (uniformMeasureMapOfLe permNatLeftU permNatLowerU le_sup_left) ∧
      Function.Injective (uniformMeasureMapOfLe permNatRightU permNatLowerU le_sup_right) ∧
      Function.Injective (uniformMeasureMapOfLe permNatUpperU permNatLowerU inf_le_sup)) ∧
    (@IsEmbedding _ _ (uebPosTopology permNatUpperU) (uebPosTopology permNatLeftU)
        (positiveUniformMeasureMapOfLe permNatUpperU permNatLeftU inf_le_left) ∧
      @IsEmbedding _ _ (uebPosTopology permNatUpperU) (uebPosTopology permNatRightU)
        (positiveUniformMeasureMapOfLe permNatUpperU permNatRightU inf_le_right) ∧
      @IsEmbedding _ _ (uebPosTopology permNatLeftU) (uebPosTopology permNatLowerU)
        (positiveUniformMeasureMapOfLe permNatLeftU permNatLowerU le_sup_left) ∧
      @IsEmbedding _ _ (uebPosTopology permNatRightU) (uebPosTopology permNatLowerU)
        (positiveUniformMeasureMapOfLe permNatRightU permNatLowerU le_sup_right) ∧
      @IsEmbedding _ _ (uebPosTopology permNatUpperU) (uebPosTopology permNatLowerU)
        (positiveUniformMeasureMapOfLe permNatUpperU permNatLowerU inf_le_sup)) ∧
    Set.range (uniformMeasureMapOfLe permNatUpperU permNatLowerU inf_le_sup) =
      Set.range (uniformMeasureMapOfLe permNatLeftU permNatLowerU le_sup_left) ∩
        Set.range (uniformMeasureMapOfLe permNatRightU permNatLowerU le_sup_right) :=
  @theorem_embedgroup (Equiv.Perm ℕ) _ instTopologicalSpacePermNat
    instIsTopologicalGroupPermNat t2SpacePermNat

/-- Concrete sharpness instantiation on `Equiv.Perm ℕ`: none of the five full-space maps
$\mathfrak{M}_u(\cdot)$ on `Equiv.Perm ℕ` is a topological embedding. -/
theorem not_isEmbedding_uniformMeasure_permNat :
    ¬ @IsEmbedding _ _ (uebUmTopology permNatUpperU) (uebUmTopology permNatLeftU)
        (uniformMeasureMapOfLe permNatUpperU permNatLeftU inf_le_left) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology permNatUpperU) (uebUmTopology permNatRightU)
        (uniformMeasureMapOfLe permNatUpperU permNatRightU inf_le_right) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology permNatLeftU) (uebUmTopology permNatLowerU)
        (uniformMeasureMapOfLe permNatLeftU permNatLowerU le_sup_left) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology permNatRightU) (uebUmTopology permNatLowerU)
        (uniformMeasureMapOfLe permNatRightU permNatLowerU le_sup_right) ∧
      ¬ @IsEmbedding _ _ (uebUmTopology permNatUpperU) (uebUmTopology permNatLowerU)
        (uniformMeasureMapOfLe permNatUpperU permNatLowerU inf_le_sup) :=
  @not_isEmbedding_uniformMeasure_of_left_ne_right (Equiv.Perm ℕ) _
    instTopologicalSpacePermNat instIsTopologicalGroupPermNat
    leftUniformity_ne_rightUniformity_permNat
end PermNatWitness
end Papers.arxiv_2207_01956
