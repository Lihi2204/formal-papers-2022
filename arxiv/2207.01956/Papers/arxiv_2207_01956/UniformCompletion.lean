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

public import Papers.arxiv_2207_01956.Pseudometrics
public import Papers.arxiv_2207_01956.UniformMeasures

import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.Cauchy
import Papers.arxiv_2207_01956.GeneralEmbedding
import Papers.arxiv_2207_01956.UniformMeasureProperties

/-!
# Point-Mass Embedding, Uniform Completion, Completeness, and Functorial Uniqueness

Formalization of Section 2.3 (lines 469–504) and Section 1 (lines 132–145, 171) of Jan Pachl,
*"An embedding theorem for uniform measures on topological groups"* (`arXiv:2207.01956v2`),
establishing the uniform completion $\widehat{X}$ inside $\mathfrak{M}_u(X)^+ \subseteq
\mathfrak{M}_u(X)$, $\mathsf{UEB}$-completeness, solidity, functorial uniqueness, and induced
completion embeddings.

## Main declarations
- `uniformContinuous_pointMass`, `isUniformInducing_pointMass`, `pointMass_injective`,
  `isUniformEmbedding_pointMass`: $\partial : X \to U_b(X)^*$ uniform embedding API.
- `uniformCompletionSet`, `UniformCompletion`, `pointMassUniformCompletion`,
  `uniformCompletionToPositiveUniformMeasure`, `denseRange_pointMass_uniformCompletion`:
  realization of $\widehat{X}$ inside $\mathfrak{M}_u(X)^+ \subseteq \mathfrak{M}_u(X)$.
- `isComplete_uniformMeasureSet`, `completeSpace_uniformMeasure`, `isComplete_uniformCompletionSet`,
  `completeSpace_uniformCompletion`: $\mathsf{UEB}$-completeness of $\mathfrak{M}_u(X)$ and
  $\widehat{X}$.
- `mem_uniformMeasureSet_of_nonneg_le`, `mem_uniformMeasureSet_of_abs_le`: solid property of
  $\mathfrak{M}_u(X)$ in $U_b(X)^*$.
- `ubDualMap_mem_uniformCompletionSet`, `uniformCompletionMap`, `UniformMeasure.map_unique`,
  `isEmbedding_uniformCompletionMap_of_positive`,
  `mem_uniformCompletionSet_of_isEmbedding_positive`,
  `theorem_prep_isEmbedding_completion`, `theorem_embedgen_isEmbedding_completion`,
  `theorem_embedgen_range_inter_completion`, `theorem_embedgen_completion`.

## Source correspondence
- `main.tex` Section 2.3 (lines 469–504) and Section 1
  (`\ref{sec:summary}`, lines 124–145, 164–171, 203–209, 231–232); Pachl (2013), Chapter 6.

## Formalization Notes
None.
-/

public section
noncomputable section
open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise UniformConvergence Uniformity
namespace Papers.arxiv_2207_01956

/-! ### Private $\mathsf{UEB}$ basis and pseudometric helpers -/
section Helpers
private lemma uniformEquicontinuous_real_iff_uc {X ι : Type*} [UniformSpace X] (F : ι → X → ℝ) :
    UniformEquicontinuous F ↔
      ∀ ε > 0, ∃ U ∈ 𝓤 X, ∀ {x y : X}, (x, y) ∈ U → ∀ i : ι, dist (F i x) (F i y) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVH⟩ := Filter.eventually_iff_exists_mem.1 (h _ (Metric.dist_mem_uniformity hε))
    exact ⟨V, hV, fun hxy i ↦ hVH _ hxy i⟩
  · obtain ⟨ε, hε, hεU⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hU
    obtain ⟨V, hV, hVH⟩ := h ε hε; filter_upwards [hV] with p hp i; exact hεU (hVH hp i)
private lemma hasBasis_uniformity_ueb_uc (X : Type*) [UniformSpace X] :
    (@uniformity (UbDual X) (uebUniformSpace X)).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {p : UbDual X × UbDual X | ∀ f ∈ Hε.1, dist (p.1 f) (p.2 f) < Hε.2}) := by
  have h_coe := UniformConvergenceCLM.isUniformInducing_coeFn (RingHom.id ℝ) ℝ {H | IsUEB X H}
  have hbas := UniformOnFun.hasBasis_uniformity (α := BoundedUniformContinuousFunction X) (β := ℝ)
    {H | IsUEB X H} ⟨{BoundedUniformContinuousFunction.one X}, IsUEB.singleton_one⟩
    (fun H₁ hH₁ H₂ hH₂ ↦ ⟨H₁ ∪ H₂, hH₁.union hH₂, Set.subset_union_left, Set.subset_union_right⟩)
  rw [show @uniformity (UbDual X) (uebUniformSpace X) = Filter.comap (fun p : UbDual X × UbDual X ↦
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
private lemma hasBasis_nhds_ueb_uc {X : Type*} [UniformSpace X] (m : UbDual X) :
    (@nhds (UbDual X) (uebTopologicalSpace X) m).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {n : UbDual X | ∀ f ∈ Hε.1, dist (n f) (m f) < Hε.2}) := by
  rw [@UniformSpace.nhds_eq_comap_uniformity _ (uebUniformSpace X)]
  refine ((hasBasis_uniformity_ueb_uc X).comap _).congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ ?_)
  ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist_comm]
private lemma uniformContinuous_eval_ueb {X : Type*} [UniformSpace X]
    (f : BoundedUniformContinuousFunction X) :
    @UniformContinuous (UbDual X) ℝ (uebUniformSpace X) inferInstance (fun m ↦ m f) := by
  change Filter.Tendsto (Prod.map (fun m : UbDual X ↦ m f) (fun m ↦ m f))
    (@uniformity (UbDual X) (uebUniformSpace X)) (𝓤 ℝ)
  rw [(Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]; intro ε hε
  exact (hasBasis_uniformity_ueb_uc X).eventually_iff.2
    ⟨⟨{f}, ε⟩, ⟨IsUEB.singleton f, hε⟩, fun _ hp ↦ hp f (Set.mem_singleton f)⟩
private lemma exists_pseudometric_of_entourage {X : Type*} [UniformSpace X]
    {W : Set (X × X)} (hW : W ∈ 𝓤 X) :
    ∃ Δ : X → X → ℝ, Δ ∈ uniformPseudometrics ‹UniformSpace X› ∧
      (∀ x y, Δ x y ≤ 1) ∧ {p : X × X | Δ p.1 p.2 < 1 / 2} ⊆ W := by
  classical
  let Good := {E : Set (X × X) // E ∈ 𝓤 X ∧ Prod.swap ⁻¹' E = E}
  have step : ∀ E : Good, ∃ E' : Good, SetRel.comp (SetRel.comp E'.1 E'.1) E'.1 ⊆ E.1 := fun E ↦ by
    obtain ⟨E₁, hE₁, hcomp1⟩ := comp_mem_uniformity_sets E.2.1
    obtain ⟨E₂, hE₂, hcomp2⟩ := comp_mem_uniformity_sets hE₁
    exact ⟨⟨E₂ ∩ Prod.swap ⁻¹' E₂, Filter.inter_mem hE₂ (symm_le_uniformity hE₂),
      by ext p; simp [and_comm]⟩, fun ⟨a, d⟩ ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦
        hcomp1 ⟨c, hcomp2 ⟨b, hab.1, hbc.1⟩, hcomp2 ⟨d, hcd.1, refl_mem_uniformity hE₂⟩⟩⟩
  choose next hnext using step
  let E₀ : Good := ⟨W ∩ Prod.swap ⁻¹' W, Filter.inter_mem hW (symm_le_uniformity hW),
    by ext p; simp [and_comm]⟩
  let seq : ℕ → Good := Nat.rec E₀ (fun _ prev ↦ next prev)
  let E : ℕ → Set (X × X) := fun n ↦ (seq n).1
  have hrefl : ∀ n (x : X), (x, x) ∈ E n := fun n _ ↦ refl_mem_uniformity (seq n).2.1
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun n p hp ↦
    hnext (seq n) ⟨p.2, ⟨p.2, hp, hrefl (n + 1) p.2⟩, hrefl (n + 1) p.2⟩
  let d : X → X → ℝ≥0 := fun x y ↦ if h : ∃ n, (x, y) ∉ E n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d, hrefl]
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by
    have hiff : ∀ n, (x, y) ∈ E n ↔ (y, x) ∈ E n := fun n ↦ by
      have hsym := (seq n).2.2
      exact ⟨fun h ↦ by change (x, y) ∈ (seq n).1 at h; rw [← hsym] at h; exact h,
        fun h ↦ by change (x, y) ∈ (seq n).1; rw [← hsym]; exact h⟩
    simp only [d, hiff]
  have half_pow_le : ∀ {x y : X} {n : ℕ}, (1 / 2 : ℝ≥0) ^ n ≤ d x y ↔ (x, y) ∉ E n := by
    intro x y n; have hr₁ : (0 : ℝ≥0) < 1 / 2 := half_pos one_pos
    have hr₂ : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
    simp only [d]; split_ifs with h
    · rw [(pow_right_strictAnti₀ hr₁ hr₂).le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨m, hmn, hm⟩ hn ↦ hm (hE_anti hmn hn), fun hn ↦ ⟨n, le_rfl, hn⟩⟩
    · push Not at h; simp only [h n, not_true, (pow_pos hr₁ n).not_ge]
  have hd_four : ∀ x₁ x₂ x₃ x₄ : X, d x₁ x₄ ≤ 2 * max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) := by
    intro x₁ x₂ x₃ x₄; by_cases Hfind : ∃ n, (x₁, x₄) ∉ E n
    · rw [show d x₁ x₄ = (1 / 2 : ℝ≥0) ^ Nat.find Hfind by simp only [d, Hfind, ↓reduceDIte],
        ← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ,
        le_max_iff, le_max_iff, half_pow_le, half_pow_le, half_pow_le]
      by_contra hnot; push Not at hnot; exact Nat.find_spec Hfind
        (hnext (seq (Nat.find Hfind)) ⟨x₃, ⟨x₂, hnot.1, hnot.2.1⟩, hnot.2.2⟩)
    · rw [show d x₁ x₄ = 0 by simp only [d, Hfind, ↓reduceDIte]]; exact zero_le
  let pm : PseudoMetricSpace X := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  let Δ₀ : X → X → ℝ := fun x y ↦ @dist X pm.toDist x y; let Δ := minPseudometricOne Δ₀
  have hΔ_bd :=
    isBoundedPseudometric_minPseudometricOne ⟨pm.dist_self, pm.dist_comm, pm.dist_triangle⟩
  refine ⟨Δ, ⟨hΔ_bd.1, fun ε hε ↦ ?_⟩, fun _ _ ↦ min_le_left _ _, fun p hp ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.mem_of_superset (seq n).2.1 fun p hp ↦ ?_
    have hnot : ¬ ((1 / 2 : ℝ≥0) ^ n ≤ d p.1 p.2) := by
      rw [half_pow_le, Classical.not_not]; exact hp
    have hd_lt : (d p.1 p.2 : ℝ) < (1 / 2 : ℝ) ^ n := by rw [not_le] at hnot; exact_mod_cast hnot
    exact (min_le_right 1 _).trans_lt
      ((PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm p.1 p.2).trans_lt (hd_lt.trans hn))
  · change min 1 (Δ₀ p.1 p.2) < 1 / 2 at hp
    have hlt0 : Δ₀ p.1 p.2 < 1 / 2 := by
      by_contra hge; push Not at hge; linarith [le_min (by norm_num : (1 / 2 : ℝ) ≤ 1) hge]
    by_contra hnot; have hnotE : p ∉ E 0 := fun h0 ↦ hnot h0.1
    have hfind : ∃ k, p ∉ E k := ⟨0, hnotE⟩
    have hd_eq : d p.1 p.2 = 1 := by
      simp only [d, hfind, ↓reduceDIte, (Nat.find_eq_zero hfind).mpr hnotE, pow_zero]
    have h2le : (1 : ℝ) ≤ 2 * Δ₀ p.1 p.2 := by
      have := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm hd_four p.1 p.2
      rw [hd_eq] at this; exact_mod_cast this
    linarith
private def spikeUbFun {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics ‹UniformSpace X›) (hΔ1 : ∀ x y, Δ x y ≤ 1) (z : X) :
    BoundedUniformContinuousFunction X where
  toFun := spikeFun Δ z; uniformContinuous_toFun := uniformContinuous_spikeFun hΔ z
  map_bounded' := ⟨1, fun x y ↦ by
    rw [Real.dist_eq, spikeFun_apply, spikeFun_apply, abs_le]
    constructor <;> linarith [hΔ.1.nonneg x z, hΔ.1.nonneg y z, hΔ1 x z, hΔ1 y z]⟩
private lemma isUEB_range_spikeUbFun {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics ‹UniformSpace X›) (hΔ1 : ∀ x y, Δ x y ≤ 1) :
    IsUEB X (Set.range (spikeUbFun hΔ hΔ1)) := by
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩⟩
  · rw [uniformEquicontinuous_real_iff_uc]; intro ε hε
    refine ⟨{p : X × X | Δ p.1 p.2 < ε}, hΔ.2 ε hε, fun {x y} hxy ⟨_, z, rfl⟩ ↦ ?_⟩
    rw [Real.dist_eq]; change |Δ x z - Δ y z| < ε; exact (hΔ.1.abs_sub_le x y z).trans_lt hxy
  · rintro _ ⟨z, rfl⟩; rw [BoundedUniformContinuousFunction.norm_le zero_le_one]; intro x
    change |Δ x z| ≤ 1; rw [abs_of_nonneg (hΔ.1.nonneg x z)]; exact hΔ1 x z
end Helpers

/-! ### Point-mass uniform isomorphism -/
section PointMassIsomorphism
/-- $\partial : X \to U_b(X)^*$ is uniformly continuous into the $\mathsf{UEB}$ uniformity. -/
theorem uniformContinuous_pointMass (X : Type*) [UniformSpace X] :
    @UniformContinuous X (UbDual X) ‹UniformSpace X› (uebUniformSpace X) (pointMass X) := by
  change Filter.Tendsto (Prod.map (pointMass X) (pointMass X)) (𝓤 X)
    (@uniformity (UbDual X) (uebUniformSpace X))
  rw [(hasBasis_uniformity_ueb_uc X).tendsto_right_iff]; rintro ⟨H, ε⟩ ⟨hH, hε⟩
  obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff_uc _).1 hH.1 ε hε
  filter_upwards [hU] with ⟨x, y⟩ hxy f hf
  simpa only [Prod.map_apply, pointMass_apply] using hUH hxy ⟨f, hf⟩

/-- $\partial : X \to U_b(X)^*$ is continuous into the $\mathsf{UEB}$ topology. -/
theorem continuous_pointMass (X : Type*) [UniformSpace X] :
    @Continuous X (UbDual X) _ (uebTopologicalSpace X) (pointMass X) :=
  @UniformContinuous.continuous _ _ _ (uebUniformSpace X) _ (uniformContinuous_pointMass X)

/-- $\partial : X \to U_b(X)^*$ is uniformly inducing into the $\mathsf{UEB}$ uniformity. -/
theorem isUniformInducing_pointMass (X : Type*) [UniformSpace X] :
    @IsUniformInducing X (UbDual X) ‹UniformSpace X› (uebUniformSpace X) (pointMass X) := by
  refine @IsUniformInducing.mk _ _ _ (uebUniformSpace X) _ (le_antisymm ?_
    (Filter.tendsto_iff_comap.1 (uniformContinuous_pointMass X)))
  intro W hW; obtain ⟨Δ, hΔ, hΔ1, hΔW⟩ := exists_pseudometric_of_entourage hW; rw [Filter.mem_comap]
  refine ⟨{q | ∀ f ∈ Set.range (spikeUbFun hΔ hΔ1), dist (q.1 f) (q.2 f) < 1 / 2},
    (hasBasis_uniformity_ueb_uc X).mem_of_mem (i := (Set.range (spikeUbFun hΔ hΔ1), 1 / 2))
      ⟨isUEB_range_spikeUbFun hΔ hΔ1, by norm_num⟩, fun p hp ↦ hΔW ?_⟩
  have htest := hp (spikeUbFun hΔ hΔ1 p.2) ⟨p.2, rfl⟩; dsimp only at htest
  rw [pointMass_apply, pointMass_apply, Real.dist_eq] at htest
  change |Δ p.1 p.2 - Δ p.2 p.2| < 1 / 2 at htest
  rwa [hΔ.1.self p.2, sub_zero, abs_of_nonneg (hΔ.1.nonneg p.1 p.2)] at htest

/-- On a $T_0$ uniform space `X`, $\partial : X \to U_b(X)^*$ is injective. -/
theorem pointMass_injective (X : Type*) [UniformSpace X] [T0Space X] :
    Function.Injective (pointMass X) :=
  @IsInducing.injective X (UbDual X) _ (uebTopologicalSpace X) _ _
    (@IsUniformInducing.isInducing _ _ _ (uebUniformSpace X) _ (isUniformInducing_pointMass X))

/-- On a $T_0$ uniform space `X`, $\partial : X \to U_b(X)^*$ is a uniform embedding into the
$\mathsf{UEB}$ uniformity. -/
theorem isUniformEmbedding_pointMass (X : Type*) [UniformSpace X] [T0Space X] :
    @IsUniformEmbedding X (UbDual X) ‹UniformSpace X› (uebUniformSpace X) (pointMass X) :=
  @IsUniformEmbedding.mk _ _ _ (uebUniformSpace X) _ (isUniformInducing_pointMass X)
    (pointMass_injective X)

/-- On a $T_0$ uniform space `X`, $\partial : X \to U_b(X)^*$ is a topological embedding into the
$\mathsf{UEB}$ topology. -/
theorem isEmbedding_pointMass (X : Type*) [UniformSpace X] [T0Space X] :
    @IsEmbedding X (UbDual X) _ (uebTopologicalSpace X) (pointMass X) :=
  @IsUniformEmbedding.isEmbedding _ _ _ (uebUniformSpace X) _ (isUniformEmbedding_pointMass X)
end PointMassIsomorphism

/-! ### Uniform completion $\widehat{X}$ and chain $X \subseteq \widehat{X} \subseteq
\mathfrak{M}_u(X)^+ \subseteq \mathfrak{M}_u(X)$ -/
section UniformCompletionChain
/-- $\mathfrak{M}_u(X) \subseteq U_b(X)^*$ is closed in the $\mathsf{UEB}$ topology. -/
theorem isClosed_uniformMeasureSet (X : Type*) [UniformSpace X] :
    @IsClosed (UbDual X) (uebTopologicalSpace X) (uniformMeasureSet X) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  rw [← closure_subset_iff_isClosed]; intro m hm
  refine mem_uniformMeasureSet_of_continuousOn_isUEB fun H hH f₀ hf₀ ↦ ?_
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn_um, hn_ball⟩ :=
    (mem_closure_iff_nhds_basis (hasBasis_nhds_ueb_uc m)).1 hm ⟨H, ε / 3⟩ ⟨hH, by positivity⟩
  filter_upwards [Metric.tendsto_nhds.1 (continuousOn_isUEB_pointwise hn_um hH f₀ hf₀)
    (ε / 3) (by positivity), self_mem_nhdsWithin] with f hfn hfH
  have h1 : dist (m f) (n f) < ε / 3 := by rw [dist_comm]; exact hn_ball f hfH
  linarith [dist_triangle4 (m f) (n f) (n f₀) (m f₀), hn_ball f₀ hf₀]

/-- Every point mass $\partial(x)$ belongs to $\mathfrak{M}_u(X)$. -/
theorem UniformMeasure.pointMass_mem (X : Type*) [UniformSpace X] (x : X) :
    pointMass X x ∈ uniformMeasureSet X := by
  refine mem_uniformMeasureSet_of_continuousOn_isUEB fun H _ ↦ ?_
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  rw [show (pointMass X x : BoundedUniformContinuousFunction X → ℝ) = fun f ↦ f x from
    funext fun f ↦ pointMass_apply X x f]
  exact (continuous_eval_pointwiseUb X x).continuousOn

/-- The uniform completion subset $\widehat{X} \subseteq U_b(X)^*$, defined as the
$\mathsf{UEB}$-closure of $\partial(X)$. -/
@[expose] def uniformCompletionSet (X : Type*) [UniformSpace X] : Set (UbDual X) :=
  @closure (UbDual X) (uebTopologicalSpace X) (Set.range (pointMass X))

theorem uniformCompletionSet_def (X : Type*) [UniformSpace X] :
    uniformCompletionSet X =
      @closure (UbDual X) (uebTopologicalSpace X) (Set.range (pointMass X)) := rfl

/-- `uniformCompletionSet X` is closed in $U_b(X)^*$ for the $\mathsf{UEB}$ topology. -/
theorem isClosed_uniformCompletionSet (X : Type*) [UniformSpace X] :
    @IsClosed (UbDual X) (uebTopologicalSpace X) (uniformCompletionSet X) :=
  @isClosed_closure (UbDual X) (uebTopologicalSpace X) (Set.range (pointMass X))

/-- The uniform completion $\widehat{X}$ realized as the subtype of `uniformCompletionSet X`. -/
abbrev UniformCompletion (X : Type*) [UniformSpace X] :=
  {m : UbDual X // m ∈ uniformCompletionSet X}

/-- The image of `X` under `pointMass X` is contained in `uniformCompletionSet X`. -/
theorem range_pointMass_subset_uniformCompletionSet (X : Type*) [UniformSpace X] :
    Set.range (pointMass X) ⊆ uniformCompletionSet X :=
  @subset_closure (UbDual X) (uebTopologicalSpace X) (Set.range (pointMass X))

/-- Every point mass $\partial(x)$ lies in `uniformCompletionSet X`. -/
theorem pointMass_mem_uniformCompletionSet (X : Type*) [UniformSpace X] (x : X) :
    pointMass X x ∈ uniformCompletionSet X :=
  range_pointMass_subset_uniformCompletionSet X ⟨x, rfl⟩

/-- Canonical point-mass map $X \to \widehat{X}$ into the uniform completion. -/
@[expose] def pointMassUniformCompletion (X : Type*) [UniformSpace X] (x : X) :
    UniformCompletion X :=
  ⟨pointMass X x, pointMass_mem_uniformCompletionSet X x⟩

@[simp] theorem coe_pointMassUniformCompletion (X : Type*) [UniformSpace X] (x : X) :
    (pointMassUniformCompletion X x).1 = pointMass X x := rfl

/-- Inclusion $\widehat{X} \subseteq \mathfrak{M}_u(X)$. -/
theorem uniformCompletionSet_subset_uniformMeasureSet (X : Type*) [UniformSpace X] :
    uniformCompletionSet X ⊆ uniformMeasureSet X := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X; rw [uniformCompletionSet_def]
  refine (isClosed_uniformMeasureSet X).closure_subset_iff.2 ?_
  rintro _ ⟨x, rfl⟩; exact UniformMeasure.pointMass_mem X x

/-- Every element of $\widehat{X}$ is a nonnegative functional in $U_b(X)^*$. -/
theorem uniformCompletionSet_nonneg (X : Type*) [UniformSpace X] :
    ∀ m ∈ uniformCompletionSet X, 0 ≤ m := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  have hclosed : IsClosed {m : UbDual X | 0 ≤ m} := by
    rw [show {m : UbDual X | 0 ≤ m} =
        ⋂ (f : BoundedUniformContinuousFunction X) (_ : 0 ≤ f), {m : UbDual X | 0 ≤ m f} by
      ext m; simp [ubDual_nonneg_iff]]
    exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
      (@UniformContinuous.continuous _ _ (uebUniformSpace X) inferInstance _
        (uniformContinuous_eval_ueb f))
  exact fun m hm ↦
    hclosed.closure_subset_iff.2 (by rintro _ ⟨x, rfl⟩; exact pointMass_nonneg X x) hm

/-- Canonical inclusion $\widehat{X} \hookrightarrow \mathfrak{M}_u(X)^+$. -/
@[expose] def uniformCompletionToPositiveUniformMeasure {X : Type*} [UniformSpace X]
    (m : UniformCompletion X) : PositiveUniformMeasure X :=
  ⟨⟨m.1, uniformCompletionSet_subset_uniformMeasureSet X m.2⟩,
    uniformCompletionSet_nonneg X m.1 m.2⟩

@[simp] theorem coe_uniformCompletionToPositiveUniformMeasure {X : Type*} [UniformSpace X]
    (m : UniformCompletion X) : (uniformCompletionToPositiveUniformMeasure m).1.1 = m.1 := rfl

/-- The canonical inclusion $\widehat{X} \to \mathfrak{M}_u(X)^+$ is injective. -/
theorem uniformCompletionToPositiveUniformMeasure_injective (X : Type*) [UniformSpace X] :
    Function.Injective (uniformCompletionToPositiveUniformMeasure (X := X)) :=
  fun _ _ h ↦ Subtype.ext (congr_arg (fun p : PositiveUniformMeasure X ↦ p.1.1) h)

private abbrev uebCompTop (X : Type*) [UniformSpace X] : TopologicalSpace (UniformCompletion X) :=
  @instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)
private abbrev uebPosTop' (X : Type*) [UniformSpace X] :
    TopologicalSpace (PositiveUniformMeasure X) :=
  @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))

/-- $\widehat{X} \hookrightarrow \mathfrak{M}_u(X)^+$ is a topological embedding for the
$\mathsf{UEB}$ subtype topologies. -/
theorem isEmbedding_uniformCompletionToPositiveUniformMeasure (X : Type*) [UniformSpace X] :
    @IsEmbedding (UniformCompletion X) (PositiveUniformMeasure X)
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)))
      uniformCompletionToPositiveUniformMeasure := by
  refine @IsEmbedding.mk _ _ (uebCompTop X) (uebPosTop' X) _
    (@IsInducing.mk _ _ (uebCompTop X) (uebPosTop' X) _ ?_)
    (uniformCompletionToPositiveUniformMeasure_injective X)
  refine TopologicalSpace.ext_iff.2 fun U ↦ ?_; simp only [isOpen_induced_iff]
  exact ⟨fun ⟨V, hV, hVU⟩ ↦ ⟨_, ⟨_, ⟨V, hV, rfl⟩, rfl⟩, hVU⟩,
    fun ⟨_, ⟨_, ⟨V, hV, rfl⟩, rfl⟩, hVU⟩ ↦ ⟨V, hV, hVU⟩⟩

/-- $X \to \widehat{X}$ has dense range in $\widehat{X}$ for the $\mathsf{UEB}$ subtype
topology. -/
theorem denseRange_pointMass_uniformCompletion (X : Type*) [UniformSpace X] :
    @DenseRange (UniformCompletion X) (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      X (pointMassUniformCompletion X) := by
  intro m; rw [@mem_closure_iff_nhds (UniformCompletion X) (uebCompTop X) m]; intro U hU
  rw [@nhds_induced _ _ (uebTopologicalSpace X) Subtype.val m, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨_, hV_mem, x, rfl⟩ :=
    (@mem_closure_iff_nhds (UbDual X) (uebTopologicalSpace X) m.1 _).1 m.2 V hV
  exact ⟨pointMassUniformCompletion X x, hVU hV_mem, x, rfl⟩

/-- $X \to \widehat{X}$ is uniformly inducing for the $\mathsf{UEB}$ subtype uniformity. -/
theorem isUniformInducing_pointMass_uniformCompletion (X : Type*) [UniformSpace X] :
    @IsUniformInducing X (UniformCompletion X) ‹UniformSpace X›
      (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) (pointMassUniformCompletion X) := by
  obtain ⟨hcomap⟩ := isUniformInducing_pointMass X
  refine @IsUniformInducing.mk _ _ _ (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) _ ?_
  change Filter.comap (Prod.map (pointMassUniformCompletion X) (pointMassUniformCompletion X))
    (Filter.comap (Prod.map Subtype.val Subtype.val)
      (@uniformity (UbDual X) (uebUniformSpace X))) = 𝓤 X
  rw [Filter.comap_comap]; exact hcomap

/-- On a $T_0$ uniform space `X`, $X \to \widehat{X}$ is a uniform embedding into $\widehat{X}$. -/
theorem isUniformEmbedding_pointMass_uniformCompletion (X : Type*) [UniformSpace X] [T0Space X] :
    @IsUniformEmbedding X (UniformCompletion X) ‹UniformSpace X›
      (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) (pointMassUniformCompletion X) :=
  @IsUniformEmbedding.mk _ _ _ (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) _
    (isUniformInducing_pointMass_uniformCompletion X)
    (fun _ _ h ↦ pointMass_injective X (congr_arg Subtype.val h))
end UniformCompletionChain

/-! ### $\mathsf{UEB}$-completeness of $\mathfrak{M}_u(X)$ and $\widehat{X}$ -/
section Completeness
private lemma isUEB_dyadic_scaled_seq {X : Type*} [UniformSpace X]
    (f : ℕ → BoundedUniformContinuousFunction X) (hf : ∀ n, ‖f n‖ ≤ 1) :
    IsUEB X (Set.range fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) • f n) := by
  let g : ℕ → BoundedUniformContinuousFunction X := fun n ↦ ((1 / 2 : ℝ) ^ n) • f n
  have hg_norm : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) n)]
    exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (hf n)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨n, rfl⟩; exact hg_norm n⟩⟩
  rw [uniformEquicontinuous_real_iff_uc]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hfin : (⋂ n ∈ Finset.range N, {p : X × X | dist (g n p.1) (g n p.2) < ε}) ∈ 𝓤 X :=
    (Filter.biInter_finset_mem (Finset.range N)).2 fun n _ ↦
      (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1 (g n).uniformContinuous_toFun ε hε
  refine ⟨_, hfin, fun {x y} hxy ⟨_, n, rfl⟩ ↦ ?_⟩; by_cases hn : n < N
  · exact Set.mem_iInter₂.1 hxy n (Finset.mem_range.2 hn)
  · push Not at hn
    rw [Real.dist_eq, BoundedUniformContinuousFunction.smul_apply,
      BoundedUniformContinuousFunction.smul_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)]
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hfx : |f n x - f n y| ≤ 2 := by
      linarith [((f n).abs_apply_le_norm x).trans (hf n),
        ((f n).abs_apply_le_norm y).trans (hf n), abs_sub (f n x) (f n y)]
    exact (mul_le_mul hpow hfx (abs_nonneg _) (pow_nonneg (by norm_num) N)).trans_lt
      ((mul_lt_mul_of_pos_right hN zero_lt_two).trans_eq (by ring))
private lemma exists_clm_of_cauchy_ueb {X : Type*} [UniformSpace X] {ℱ : Filter (UbDual X)}
    (hℱ : @Cauchy (UbDual X) (uebUniformSpace X) ℱ) :
    ∃ L : UbDual X, Filter.Tendsto id ℱ (@nhds (UbDual X) (uebTopologicalSpace X) L) := by
  have _ : ℱ.NeBot := hℱ.1
  have hex_lim : ∀ f : BoundedUniformContinuousFunction X,
      ∃ r : ℝ, Filter.Tendsto (fun m : UbDual X ↦ m f) ℱ (𝓝 r) := fun f ↦ by
    obtain ⟨r, -, hr⟩ := isComplete_univ _
      (@Cauchy.map (UbDual X) ℝ (uebUniformSpace X) inferInstance ℱ _ hℱ
        (uniformContinuous_eval_ueb f)) (Filter.le_principal_iff.2 Filter.univ_mem)
    exact ⟨r, Filter.tendsto_map'_iff.1 hr⟩
  choose L₀ hL₀ using hex_lim
  have hunif : ∀ {H : Set (BoundedUniformContinuousFunction X)}, IsUEB X H → ∀ {ε : ℝ}, 0 < ε →
      {m : UbDual X | ∀ f ∈ H, dist (m f) (L₀ f) < ε} ∈ ℱ := fun {H} hH {ε} hε ↦ by
    obtain ⟨S, hS, hSS⟩ := Filter.mem_prod_self_iff.1 (hℱ.2
      ((hasBasis_uniformity_ueb_uc X).mem_of_mem (i := (H, ε / 2)) ⟨hH, half_pos hε⟩))
    refine Filter.mem_of_superset hS fun m hm f hf ↦ ?_
    have hclosed_mem : {n : UbDual X | n f ∈ Metric.closedBall (m f) (ε / 2)} ∈ ℱ :=
      Filter.mem_of_superset hS fun n hn ↦ by
        change dist (n f) (m f) ≤ ε / 2; rw [dist_comm]; exact (hSS (Set.mk_mem_prod hm hn) f hf).le
    have hL_ball := Metric.isClosed_closedBall.mem_of_tendsto (hL₀ f) hclosed_mem
    rw [Metric.mem_closedBall, dist_comm] at hL_ball; exact hL_ball.trans_lt (half_lt_self hε)
  have hL_add : ∀ f g, L₀ (f + g) = L₀ f + L₀ g := fun f g ↦
    tendsto_nhds_unique (by simpa only [map_add] using hL₀ (f + g)) ((hL₀ f).add (hL₀ g))
  have hL_smul : ∀ (c : ℝ) f, L₀ (c • f) = c * L₀ f := fun c f ↦
    tendsto_nhds_unique (by simpa only [map_smul, smul_eq_mul] using hL₀ (c • f))
      ((hL₀ f).const_mul c)
  have hbdd_unit : ∃ C : ℝ, ∀ f : BoundedUniformContinuousFunction X, ‖f‖ ≤ 1 → |L₀ f| ≤ C := by
    by_contra hnot; push Not at hnot
    choose f hf_norm hf_gt using fun n : ℕ ↦ hnot ((n : ℝ) * (2 : ℝ) ^ n)
    let g : ℕ → BoundedUniformContinuousFunction X := fun n ↦ ((1 / 2 : ℝ) ^ n) • f n
    obtain ⟨m, hm⟩ := Filter.nonempty_of_mem (hunif (isUEB_dyadic_scaled_seq f hf_norm) zero_lt_one)
    obtain ⟨n, hn⟩ := exists_nat_gt (‖m‖ + 1)
    have hgn_norm : ‖g n‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by norm_num) n)]
      exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (hf_norm n)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hm_le : |m (g n)| ≤ ‖m‖ :=
      (m.le_opNorm (g n)).trans
        ((mul_le_mul_of_nonneg_left hgn_norm (norm_nonneg m)).trans_eq (mul_one _))
    have hdist : |m (g n) - L₀ (g n)| < 1 := by simpa [Real.dist_eq] using hm (g n) ⟨n, rfl⟩
    have hL_gn : (n : ℝ) < |L₀ (g n)| := by
      rw [hL_smul, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]
      have hmul := mul_lt_mul_of_pos_left (hf_gt n) (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
      have hcancel : (1 / 2 : ℝ) ^ n * ((n : ℝ) * (2 : ℝ) ^ n) = (n : ℝ) := by
        rw [← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ n), mul_assoc, ← mul_pow]; norm_num
      linarith
    linarith [abs_sub_abs_le_abs_sub (L₀ (g n)) (m (g n)), abs_sub_comm (L₀ (g n)) (m (g n))]
  obtain ⟨C₀, hC₀⟩ := hbdd_unit; let C : ℝ := max 0 C₀
  have hL_bound : ∀ f : BoundedUniformContinuousFunction X, ‖L₀ f‖ ≤ C * ‖f‖ := fun f ↦ by
    rw [Real.norm_eq_abs]; by_cases hf0 : ‖f‖ = 0
    · rw [norm_eq_zero.1 hf0, show L₀ 0 = 0 by simpa using hL_smul 0 0, abs_zero, norm_zero,
        mul_zero]
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      have hu_norm : ‖(‖f‖⁻¹) • f‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hf_pos.le), inv_mul_cancel₀ hf_pos.ne']
      have hu_le : |L₀ ((‖f‖⁻¹) • f)| ≤ C := (hC₀ _ hu_norm).trans (le_max_right 0 C₀)
      rw [show L₀ f = ‖f‖ * L₀ ((‖f‖⁻¹) • f) by
          rw [hL_smul, ← mul_assoc, mul_inv_cancel₀ hf_pos.ne', one_mul],
        abs_mul, abs_of_pos hf_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_le hf_pos.le
  let L : UbDual X := LinearMap.mkContinuous
    { toFun := L₀, map_add' := hL_add, map_smul' := hL_smul } C hL_bound
  exact ⟨L, (hasBasis_nhds_ueb_uc L).tendsto_right_iff.2 fun ⟨_, _⟩ ⟨hH, hε⟩ ↦ hunif hH hε⟩

/-- $\mathfrak{M}_u(X)$ is complete in the $\mathsf{UEB}$ uniformity on $U_b(X)^*$. -/
theorem isComplete_uniformMeasureSet (X : Type*) [UniformSpace X] :
    @IsComplete (UbDual X) (uebUniformSpace X) (uniformMeasureSet X) := by
  intro ℱ hℱ hℱ_le; obtain ⟨L, hL_lim⟩ := exists_clm_of_cauchy_ueb hℱ
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X; have _ : ℱ.NeBot := hℱ.1
  exact ⟨L, (isClosed_uniformMeasureSet X).mem_of_tendsto hL_lim (Filter.le_principal_iff.1 hℱ_le),
    hL_lim⟩

/-- `UniformMeasure X` is a complete uniform space in the $\mathsf{UEB}$ subtype uniformity. -/
theorem completeSpace_uniformMeasure (X : Type*) [UniformSpace X] :
    @CompleteSpace (UniformMeasure X) (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) := by
  refine (@completeSpace_iff_isComplete_range (UniformMeasure X) (UbDual X)
    (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) (uebUniformSpace X) Subtype.val
    (@IsUniformInducing.mk _ _ (@instUniformSpaceSubtype _ _ (uebUniformSpace X))
      (uebUniformSpace X) Subtype.val rfl)).2 ?_
  rw [Subtype.range_coe_subtype]; exact isComplete_uniformMeasureSet X

/-- `uniformCompletionSet X` is complete in the $\mathsf{UEB}$ uniformity on $U_b(X)^*$. -/
theorem isComplete_uniformCompletionSet (X : Type*) [UniformSpace X] :
    @IsComplete (UbDual X) (uebUniformSpace X) (uniformCompletionSet X) := by
  intro ℱ hℱ hℱ_le; obtain ⟨L, hL_lim⟩ := exists_clm_of_cauchy_ueb hℱ
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X; have _ : ℱ.NeBot := hℱ.1
  exact ⟨L,
    (isClosed_uniformCompletionSet X).mem_of_tendsto hL_lim (Filter.le_principal_iff.1 hℱ_le),
    hL_lim⟩

/-- `UniformCompletion X` is a complete uniform space in the $\mathsf{UEB}$ subtype uniformity. -/
theorem completeSpace_uniformCompletion (X : Type*) [UniformSpace X] :
    @CompleteSpace (UniformCompletion X) (@instUniformSpaceSubtype _ _ (uebUniformSpace X)) :=
  (@completeSpace_coe_iff_isComplete (UbDual X) (uebUniformSpace X) (uniformCompletionSet X)).2
    (isComplete_uniformCompletionSet X)
end Completeness

/-! ### Solid / order-ideal property of $\mathfrak{M}_u(X)$ -/
section SolidProperty
private lemma isUEB_abs_sub_const {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H)
    (f₀ : BoundedUniformContinuousFunction X) :
    IsUEB X ((fun f ↦ |f - f₀|) '' H) := by
  have hsub : IsUEB X ((fun f ↦ f - f₀) '' H) := by
    refine ⟨?_, ?_⟩
    · rw [uniformEquicontinuous_real_iff_uc]; intro η hη
      obtain ⟨W₁, hW₁, hWH⟩ := (uniformEquicontinuous_real_iff_uc _).1 hH.1 (η / 2) (half_pos hη)
      have hW₂ := (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1
        f₀.uniformContinuous_toFun (η / 2) (half_pos hη)
      refine ⟨W₁ ∩ {p | dist (f₀ p.1) (f₀ p.2) < η / 2}, Filter.inter_mem hW₁ hW₂,
        fun {x y} hxy ⟨_, f, hf, rfl⟩ ↦ ?_⟩
      have h1 : |f x - f y| < η / 2 := by simpa [Real.dist_eq] using hWH hxy.1 ⟨f, hf⟩
      have h2 : |f₀ x - f₀ y| < η / 2 := by simpa [Real.dist_eq] using hxy.2
      rw [Real.dist_eq, BoundedUniformContinuousFunction.sub_apply,
        BoundedUniformContinuousFunction.sub_apply,
        show f x - f₀ x - (f y - f₀ y) = (f x - f y) - (f₀ x - f₀ y) by ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hH.2
      exact isBounded_iff_forall_norm_le.2 ⟨C + ‖f₀‖,
        by rintro _ ⟨f, hf, rfl⟩; exact (norm_sub_le f f₀).trans (add_le_add (hC f hf) le_rfl)⟩
  rw [← show ((fun g ↦ |g|) '' ((fun f ↦ f - f₀) '' H)) = (fun f ↦ |f - f₀|) '' H by
    ext g; simp [Set.mem_image]]
  exact hsub.abs
private lemma abs_apply_ub {X : Type*} [UniformSpace X]
    (g : BoundedUniformContinuousFunction X) (x : X) : (|g|) x = |g x| := by
  change max (g x) (-g x) = |g x|; rw [abs_eq_max_neg]

/-- Order-ideal domination: if $\mathfrak{m} \in \mathfrak{M}_u(X)$ and
$0 \le \mathfrak{n} \le \mathfrak{m}$ in $U_b(X)^*$, then $\mathfrak{n} \in \mathfrak{M}_u(X)$. -/
theorem mem_uniformMeasureSet_of_nonneg_le {X : Type*} [UniformSpace X]
    {m n : UbDual X} (hm : m ∈ uniformMeasureSet X) (hn₀ : 0 ≤ n) (hnm : n ≤ m) :
    n ∈ uniformMeasureSet X := by
  refine mem_uniformMeasureSet_of_continuousOn_isUEB fun H hH f₀ hf₀ ↦ ?_
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  let Φ : BoundedUniformContinuousFunction X → BoundedUniformContinuousFunction X :=
    fun f ↦ |f - f₀|
  have hΦ_cont : Continuous Φ := by
    rw [(isEmbedding_coeFn_pointwiseUb X).continuous_iff, continuous_pi_iff]; intro x
    change Continuous fun f : BoundedUniformContinuousFunction X ↦ Φ f x
    rw [show (fun f : BoundedUniformContinuousFunction X ↦ Φ f x) = fun f ↦ |f x - f₀ x| from
      funext fun f ↦ by simp only [Φ, abs_apply_ub, BoundedUniformContinuousFunction.sub_apply]]
    exact ((continuous_eval_pointwiseUb X x).sub continuous_const).abs
  have hm_cont := continuousOn_isUEB_pointwise hm (isUEB_abs_sub_const hH f₀)
  have htend_m : Filter.Tendsto (fun f ↦ m (Φ f)) (𝓝[H] f₀) (𝓝 0) := by
    rw [← show m 0 = 0 from map_zero m, ← show Φ f₀ = 0 by simp [Φ]]
    exact (hm_cont (Φ f₀) ⟨f₀, hf₀, rfl⟩).tendsto.comp
      (hΦ_cont.continuousWithinAt.tendsto_nhdsWithin (Set.mapsTo_image Φ H))
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 htend_m ε hε] with f hf_lt
  have hpos_abs : 0 ≤ Φ f := BoundedUniformContinuousFunction.le_def.2 fun x ↦ by
    rw [abs_apply_ub]; exact abs_nonneg _
  have hn_abs : |n (f - f₀)| ≤ n (Φ f) := by
    rw [abs_le]; constructor
    · have h1 := ubDual_nonneg_iff.1 hn₀ (Φ f + (f - f₀))
        (BoundedUniformContinuousFunction.le_def.2 fun x ↦ by
          change 0 ≤ (|f - f₀|) x + (f - f₀) x
          rw [abs_apply_ub]; exact neg_le_iff_add_nonneg'.1 (neg_abs_le _))
      rw [map_add] at h1; linarith
    · have h2 := ubDual_nonneg_iff.1 hn₀ (Φ f - (f - f₀))
        (BoundedUniformContinuousFunction.le_def.2 fun x ↦ by
          change 0 ≤ (|f - f₀|) x - (f - f₀) x
          rw [abs_apply_ub]; exact sub_nonneg.2 (le_abs_self _))
      rw [map_sub] at h2; linarith
  have hnm_abs : n (Φ f) ≤ m (Φ f) := ubDual_le_def.1 hnm (Φ f) hpos_abs
  have hm_nonneg : 0 ≤ m (Φ f) := (ubDual_nonneg_iff.1 hn₀ (Φ f) hpos_abs).trans hnm_abs
  rw [Real.dist_eq, ← map_sub]; rw [Real.dist_eq, sub_zero, abs_of_nonneg hm_nonneg] at hf_lt
  exact (hn_abs.trans hnm_abs).trans_lt hf_lt

/-- Solid property of $\mathfrak{M}_u(X)$ in $U_b(X)^*$: if $\mathfrak{m} \in \mathfrak{M}_u(X)$
and $\mathfrak{n}^+ + \mathfrak{n}^- \le \mathfrak{m}^+ + \mathfrak{m}^-$, then
$\mathfrak{n} \in \mathfrak{M}_u(X)$. -/
theorem mem_uniformMeasureSet_of_abs_le {X : Type*} [UniformSpace X]
    {m n : UbDual X} (hm : m ∈ uniformMeasureSet X)
    (habs : posPart n + negPart n ≤ posPart m + negPart m) :
    n ∈ uniformMeasureSet X := by
  have hm_abs : posPart m + negPart m ∈ uniformMeasureSet X :=
    (uniformMeasureSubmodule X).add_mem (posPart_mem_uniformMeasureSet hm)
      (negPart_mem_uniformMeasureSet hm)
  have hpos_le : posPart n ≤ posPart m + negPart m :=
    (ubDual_le_def.2 fun f hf ↦
      le_add_of_nonneg_right (ubDual_nonneg_iff.1 (negPart_nonneg n) f hf)).trans habs
  have hneg_le : negPart n ≤ posPart m + negPart m :=
    (ubDual_le_def.2 fun f hf ↦
      le_add_of_nonneg_left (ubDual_nonneg_iff.1 (posPart_nonneg n) f hf)).trans habs
  rw [← posPart_sub_negPart n]
  exact (uniformMeasureSubmodule X).sub_mem
    (mem_uniformMeasureSet_of_nonneg_le hm_abs (posPart_nonneg n) hpos_le)
    (mem_uniformMeasureSet_of_nonneg_le hm_abs (negPart_nonneg n) hneg_le)
end SolidProperty

/-! ### Functorial uniqueness, completion preservation, and induced completion embeddings -/
section FunctorialUniqueness
/-- Dual pushforward along $\varphi : X \to Y$ maps `uniformCompletionSet X` into
`uniformCompletionSet Y`. -/
theorem ubDualMap_mem_uniformCompletionSet {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) {m : UbDual X} (hm : m ∈ uniformCompletionSet X) :
    ubDualMap hφ m ∈ uniformCompletionSet Y := by
  have hmaps : Set.MapsTo (ubDualMap hφ) (Set.range (pointMass X)) (Set.range (pointMass Y)) := by
    rintro _ ⟨x, rfl⟩; rw [ubDualMap_pointMass hφ x]; exact ⟨φ x, rfl⟩
  exact (@Set.MapsTo.closure _ _ (uebTopologicalSpace X) (uebTopologicalSpace Y) (ubDualMap hφ)
    _ _ hmaps (continuous_ubDualMap_ueb hφ)) hm

/-- Functorial extension $\widehat{\varphi} : \widehat{X} \to \widehat{Y}$ to uniform
completions. -/
@[expose] def uniformCompletionMap {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (m : UniformCompletion X) : UniformCompletion Y :=
  ⟨ubDualMap hφ m.1, ubDualMap_mem_uniformCompletionSet hφ m.2⟩

@[simp] theorem coe_uniformCompletionMap {X Y : Type*} [UniformSpace X] [UniformSpace Y] {φ : X → Y}
    (hφ : UniformContinuous φ) (m : UniformCompletion X) :
    (uniformCompletionMap hφ m).1 = ubDualMap hφ m.1 := rfl
@[simp] theorem uniformCompletionMap_pointMass {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) (x : X) :
    uniformCompletionMap hφ (pointMassUniformCompletion X x) =
      pointMassUniformCompletion Y (φ x) := Subtype.ext (ubDualMap_pointMass hφ x)

/-- $\widehat{\varphi} : \widehat{X} \to \widehat{Y}$ is uniformly continuous for the
$\mathsf{UEB}$ subtype uniformities. -/
theorem uniformContinuous_uniformCompletionMap {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @UniformContinuous (UniformCompletion X) (UniformCompletion Y)
      (@instUniformSpaceSubtype _ _ (uebUniformSpace X))
      (@instUniformSpaceSubtype _ _ (uebUniformSpace Y)) (uniformCompletionMap hφ) := by
  let _ : UniformSpace (UbDual X) := uebUniformSpace X
  let _ : UniformSpace (UbDual Y) := uebUniformSpace Y
  exact ((uniformContinuous_ubDualMap_ueb hφ).comp uniformContinuous_subtype_val).subtype_mk _
/-- $\widehat{\varphi} : \widehat{X} \to \widehat{Y}$ is continuous for the $\mathsf{UEB}$ subtype
topologies. -/
theorem continuous_uniformCompletionMap {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) :
    @Continuous (UniformCompletion X) (UniformCompletion Y)
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)) (uniformCompletionMap hφ) :=
  @UniformContinuous.continuous _ _ (@instUniformSpaceSubtype _ _ (uebUniformSpace X))
    (@instUniformSpaceSubtype _ _ (uebUniformSpace Y)) _ (uniformContinuous_uniformCompletionMap hφ)
/-- Uniqueness of the continuous extension $\widehat{\varphi} : \widehat{X} \to \widehat{Y}$. -/
theorem uniformCompletionMap_unique {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) {g : UniformCompletion X → UniformCompletion Y}
    (hg_cont : @Continuous (UniformCompletion X) (UniformCompletion Y)
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)) g)
    (hg_pt : ∀ x : X, g (pointMassUniformCompletion X x) = pointMassUniformCompletion Y (φ x)) :
    g = uniformCompletionMap hφ := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := uebTopologicalSpace Y
  have _ : T2Space (UbDual Y) := t2Space_ueb Y
  have hclosed : IsClosed {m | g m = uniformCompletionMap hφ m} :=
    isClosed_eq hg_cont (continuous_uniformCompletionMap hφ)
  have hsub : Set.range (pointMassUniformCompletion X) ⊆
      {m | g m = uniformCompletionMap hφ m} := by
    rintro _ ⟨x, rfl⟩; exact (hg_pt x).trans (uniformCompletionMap_pointMass hφ x).symm
  funext m; exact hclosed.closure_subset_iff.2 hsub (denseRange_pointMass_uniformCompletion X m)
/-- $\widehat{\varphi} : \widehat{X} \to \widehat{Y}$ is the restriction of
$\mathfrak{M}_u(\varphi)|_{\mathfrak{M}_u(X)^+}$. -/
theorem positiveUniformMeasureMap_comp_uniformCompletion {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (m : UniformCompletion X) :
    positiveUniformMeasureMap hφ (uniformCompletionToPositiveUniformMeasure m) =
      uniformCompletionToPositiveUniformMeasure (uniformCompletionMap hφ m) :=
  Subtype.ext (Subtype.ext rfl)
/-- Functorial uniqueness of $\mathfrak{M}_u(\varphi) : \mathfrak{M}_u(X) \to \mathfrak{M}_u(Y)$:
any $\mathsf{UEB}$-continuous linear map extending $\varphi$ on point masses coincides with
`UniformMeasure.map hφ`. -/
theorem UniformMeasure.map_unique {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {φ : X → Y} (hφ : UniformContinuous φ) (T : UniformMeasure X →ₗ[ℝ] UniformMeasure Y)
    (hT_cont : @Continuous (UniformMeasure X) (UniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)) T)
    (hT_pt : ∀ x : X,
      (T ⟨pointMass X x, UniformMeasure.pointMass_mem X x⟩).1 = pointMass Y (φ x)) :
    T = UniformMeasure.map hφ := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := uebTopologicalSpace Y
  have _ : T2Space (UbDual Y) := t2Space_ueb Y
  have hclosed : IsClosed {q : UniformMeasure X | T q = UniformMeasure.map hφ q} :=
    isClosed_eq hT_cont (UniformMeasure.continuous_map_ueb hφ)
  have hpt_eq : ∀ x : X, T ⟨pointMass X x, UniformMeasure.pointMass_mem X x⟩ =
      UniformMeasure.map hφ ⟨pointMass X x, UniformMeasure.pointMass_mem X x⟩ :=
    fun x ↦ Subtype.ext ((hT_pt x).trans (ubDualMap_pointMass hφ x).symm)
  have hpos_eq : ∀ p : PositiveUniformMeasure X, T p.1 = UniformMeasure.map hφ p.1 := fun p ↦ by
    refine hclosed.closure_subset ?_
    rw [@mem_closure_iff_nhds _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)) p.1]
    intro U hU; rw [@nhds_induced _ _ (uebTopologicalSpace X) Subtype.val p.1, Filter.mem_comap]
      at hU; obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨⟨H, ε⟩, ⟨hH, hε⟩, hball⟩ := (hasBasis_nhds_ueb_uc p.1.1).mem_iff.1 hV
    obtain ⟨μ₀, ⟨s, w, -, rfl⟩, hμ₀⟩ := dense_positiveMolecularSet p hH hε
    let q : UniformMeasure X :=
      ∑ x ∈ s, w x • (⟨pointMass X x, UniformMeasure.pointMass_mem X x⟩ : UniformMeasure X)
    have hq_val : q.1 = ∑ x ∈ s, w x • pointMass X x := by simp [q]
    have hq_eq : T q = UniformMeasure.map hφ q := by simp only [q, map_sum, map_smul, hpt_eq]
    refine ⟨q, hVU (hball fun f hf ↦ ?_), hq_eq⟩; rw [hq_val]; exact hμ₀ f hf
  ext m : 1
  let mPos : PositiveUniformMeasure X :=
    ⟨⟨posPart m.1, posPart_mem_uniformMeasureSet m.2⟩, posPart_nonneg m.1⟩
  let mNeg : PositiveUniformMeasure X :=
    ⟨⟨negPart m.1, negPart_mem_uniformMeasureSet m.2⟩, negPart_nonneg m.1⟩
  rw [show m = mPos.1 - mNeg.1 from Subtype.ext (posPart_sub_negPart m.1).symm,
    map_sub, map_sub, hpos_eq mPos, hpos_eq mNeg]
/-- Whenever $\mathfrak{M}_u(\varphi)|_{\mathfrak{M}_u(X)^+}$ is a topological embedding for the
$\mathsf{UEB}$ subtype topologies, $\widehat{\varphi} : \widehat{X} \to \widehat{Y}$ is also a
topological embedding. -/
theorem isEmbedding_uniformCompletionMap_of_positive {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (hemb : @IsEmbedding (PositiveUniformMeasure X) (PositiveUniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)))
      (positiveUniformMeasureMap hφ)) :
    @IsEmbedding (UniformCompletion X) (UniformCompletion Y)
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
      (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)) (uniformCompletionMap hφ) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := uebTopologicalSpace Y
  let _ : TopologicalSpace (PositiveUniformMeasure X) := uebPosTop' X
  let _ : TopologicalSpace (PositiveUniformMeasure Y) := uebPosTop' Y
  have hcomp : IsEmbedding (uniformCompletionToPositiveUniformMeasure ∘ uniformCompletionMap hφ) :=
    by simpa only [Function.comp_def, ← positiveUniformMeasureMap_comp_uniformCompletion hφ] using
      hemb.comp (isEmbedding_uniformCompletionToPositiveUniformMeasure X)
  exact Topology.IsEmbedding.of_comp (continuous_uniformCompletionMap hφ)
    (isEmbedding_uniformCompletionToPositiveUniformMeasure Y).continuous hcomp
/-- Induced completion embedding when `X` is projectively generated by a point-separating set of
pseudometrics whose spike functions are uniformly continuous on `Y`. -/
theorem theorem_prep_isEmbedding_completion {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ) (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uY : UniformSpace S} (hle : inducedUniformSpace P hP ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z)) :
    @IsEmbedding (@UniformCompletion S (inducedUniformSpace P hP)) (@UniformCompletion S uY)
      (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P hP)))
      (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S uY))
      (@uniformCompletionMap S S (inducedUniformSpace P hP) uY id (Filter.tendsto_id'.2 hle)) :=
  @isEmbedding_uniformCompletionMap_of_positive S S (inducedUniformSpace P hP) uY id
    (Filter.tendsto_id'.2 hle) (theorem_prep_isEmbedding_positive hP hP_sep hle hspike)

private lemma negPart_eq_zero_of_nonneg {X : Type*} [UniformSpace X] {m : UbDual X}
    (hm : 0 ≤ m) : negPart m = 0 := by
  refine le_antisymm ?_ (negPart_nonneg m)
  rw [ubDual_le_def]; intro f hf
  rw [negPart_def, sub_apply, zero_apply, sub_nonpos, posPart_apply_nonneg m hf]
  refine csSup_le ⟨0, 0, le_rfl, hf, map_zero m⟩ ?_; rintro _ ⟨g, _, hgf, rfl⟩
  have hsub : 0 ≤ m (f - g) := ubDual_nonneg_iff.1 hm (f - g) (sub_nonneg.2 hgf)
  rw [map_sub] at hsub; linarith

/-- If $\varphi : X \to Y$ is uniformly continuous and surjective and
$\mathfrak{M}_u(\varphi)|_{\mathfrak{M}_u(X)^+}$ is a $\mathsf{UEB}$-topological embedding, then
every $p \in \mathfrak{M}_u(X)^+$ whose pushforward lies in $\widehat{Y}$ already lies in
$\widehat{X}$. -/
theorem mem_uniformCompletionSet_of_isEmbedding_positive {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] {φ : X → Y} (hφ : UniformContinuous φ)
    (hsurj : Function.Surjective φ)
    (hemb : @IsEmbedding (PositiveUniformMeasure X) (PositiveUniformMeasure Y)
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)))
      (positiveUniformMeasureMap hφ))
    {p : PositiveUniformMeasure X}
    (hp : (positiveUniformMeasureMap hφ p).1.1 ∈ uniformCompletionSet Y) :
    p.1.1 ∈ uniformCompletionSet X := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  let _ : TopologicalSpace (UbDual Y) := uebTopologicalSpace Y
  let _ : TopologicalSpace (UniformMeasure X) :=
    @instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)
  let _ : TopologicalSpace (UniformMeasure Y) :=
    @instTopologicalSpaceSubtype _ _ (uebTopologicalSpace Y)
  let _ : TopologicalSpace (PositiveUniformMeasure X) := uebPosTop' X
  let _ : TopologicalSpace (PositiveUniformMeasure Y) := uebPosTop' Y
  have hindX : IsInducing (fun r : PositiveUniformMeasure X ↦ r.1.1) :=
    (⟨rfl⟩ : IsInducing (Subtype.val : UniformMeasure X → UbDual X)).comp
      (⟨rfl⟩ : IsInducing (Subtype.val : PositiveUniformMeasure X → UniformMeasure X))
  have hindY : IsInducing (fun s : PositiveUniformMeasure Y ↦ s.1.1) :=
    (⟨rfl⟩ : IsInducing (Subtype.val : UniformMeasure Y → UbDual Y)).comp
      (⟨rfl⟩ : IsInducing (Subtype.val : PositiveUniformMeasure Y → UniformMeasure Y))
  rw [uniformCompletionSet_def, @mem_closure_iff_nhds _ (uebTopologicalSpace X)]
  intro U hU
  have hU_pos : {r : PositiveUniformMeasure X | r.1.1 ∈ U} ∈ 𝓝 p :=
    hindX.continuous.continuousAt.preimage_mem_nhds hU
  rw [hemb.isInducing.nhds_eq_comap p, hindY.nhds_eq_comap, Filter.comap_comap,
    Filter.mem_comap] at hU_pos
  obtain ⟨V, hV, hVU⟩ := hU_pos
  obtain ⟨_, hVy, y, rfl⟩ :=
    (@mem_closure_iff_nhds _ (uebTopologicalSpace Y) _ _).1 hp V hV
  obtain ⟨x, rfl⟩ := hsurj y
  let rx : PositiveUniformMeasure X :=
    uniformCompletionToPositiveUniformMeasure (pointMassUniformCompletion X x)
  have hrx : rx.1.1 ∈ U := hVU (by
    change (positiveUniformMeasureMap hφ rx).1.1 ∈ V
    rw [positiveUniformMeasureMap_comp_uniformCompletion hφ, uniformCompletionMap_pointMass hφ x]
    exact hVy)
  exact ⟨pointMass X x, hrx, x, rfl⟩

private lemma negPart_map_id_congr {S : Type*} {P : Set (S → S → ℝ)}
    (hP : ∀ Δ ∈ P, IsPseudometric Δ) (hP_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0)
    {uX uY : UniformSpace S} (huX : inducedUniformSpace P hP = uX) (hle : uX ≤ uY)
    (hspike : ∀ Δ ∈ P, ∀ z : S, @UniformContinuous S ℝ uY inferInstance (spikeFun Δ z))
    (m : @UniformMeasure S uX) :
    (@UniformMeasure.map S S uX uY id (Filter.tendsto_id'.2 hle)
      ⟨@negPart S uX m.1, @negPart_mem_uniformMeasureSet S uX m.1 m.2⟩).1 =
      @negPart S uY (@UniformMeasure.map S S uX uY id (Filter.tendsto_id'.2 hle) m).1 := by
  subst huX
  exact congr_arg Subtype.val ((theorem_prep_posPart_negPart hP hP_sep hle hspike m).2)

/-- Under the hypotheses of Theorem 3.3 (`\ref{th:embedgen}`), all five canonical extensions
between the uniform completions of $X_0 \vee X_1$, $X_0$, $X_1$, and $X_0 \wedge X_1$ are
topological embeddings. -/
theorem theorem_embedgen_isEmbedding_completion {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z)) :
    @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀) id (Filter.tendsto_id'.2 inf_le_left)) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₁ hP₁) id (Filter.tendsto_id'.2 inf_le_right)) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_left :
            inducedUniformSpace P₀ hP₀ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_right :
            inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (inf_le_sup :
            inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) := by
  let u₀ := inducedUniformSpace P₀ hP₀
  let u₁ := inducedUniformSpace P₁ hP₁
  let uV := u₀ ⊓ u₁
  let uW := u₀ ⊔ u₁
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    theorem_embedgen_isEmbedding_positive hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁
  exact ⟨@isEmbedding_uniformCompletionMap_of_positive S S uV u₀ id
      (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀)) h1,
    @isEmbedding_uniformCompletionMap_of_positive S S uV u₁ id
      (Filter.tendsto_id'.2 (inf_le_right : uV ≤ u₁)) h2,
    @isEmbedding_uniformCompletionMap_of_positive S S u₀ uW id
      (Filter.tendsto_id'.2 (le_sup_left : u₀ ≤ uW)) h3,
    @isEmbedding_uniformCompletionMap_of_positive S S u₁ uW id
      (Filter.tendsto_id'.2 (le_sup_right : u₁ ≤ uW)) h4,
    @isEmbedding_uniformCompletionMap_of_positive S S uV uW id
      (Filter.tendsto_id'.2 (inf_le_sup : uV ≤ uW)) h5⟩

/-- Under the hypotheses of Theorem 3.3 (`\ref{th:embedgen}`), the image of
$\widehat{X_0 \vee X_1}$ in $\widehat{X_0 \wedge X_1}$ equals the intersection of the images of
$\widehat{X_0}$ and $\widehat{X_1}$. -/
theorem theorem_embedgen_range_inter_completion {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z)) :
    Set.range (@uniformCompletionMap S S
        (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
        (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
        (Filter.tendsto_id'.2 (inf_le_sup :
          inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
            inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) =
      Set.range (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_left :
            inducedUniformSpace P₀ hP₀ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∩
        Set.range (@uniformCompletionMap S S (inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_right :
            inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) := by
  let u₀ := inducedUniformSpace P₀ hP₀
  let u₁ := inducedUniformSpace P₁ hP₁
  let uV := u₀ ⊓ u₁
  let uW := u₀ ⊔ u₁
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨cV, rfl⟩
    exact ⟨⟨@uniformCompletionMap S S uV u₀ id (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀)) cV,
        Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)⟩,
      ⟨@uniformCompletionMap S S uV u₁ id (Filter.tendsto_id'.2 (inf_le_right : uV ≤ u₁)) cV,
        Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)⟩⟩
  · rintro cW ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩
    let m₀ : @UniformMeasure S u₀ := (@uniformCompletionToPositiveUniformMeasure S u₀ c₀).1
    let m₁ : @UniformMeasure S u₁ := (@uniformCompletionToPositiveUniformMeasure S u₁ c₁).1
    let mW : @UniformMeasure S uW := (@uniformCompletionToPositiveUniformMeasure S uW cW).1
    have hc₀_val : (@uniformCompletionMap S S u₀ uW id
        (Filter.tendsto_id'.2 (le_sup_left : u₀ ≤ uW)) c₀).1 = cW.1 := congr_arg Subtype.val hc₀
    have hc₁_val : (@uniformCompletionMap S S u₁ uW id
        (Filter.tendsto_id'.2 (le_sup_right : u₁ ≤ uW)) c₁).1 = cW.1 := congr_arg Subtype.val hc₁
    have hm₀W : @UniformMeasure.map S S u₀ uW id
        (Filter.tendsto_id'.2 (le_sup_left : u₀ ≤ uW)) m₀ = mW := Subtype.ext hc₀_val
    have hm₁W : @UniformMeasure.map S S u₁ uW id
        (Filter.tendsto_id'.2 (le_sup_right : u₁ ≤ uW)) m₁ = mW := Subtype.ext hc₁_val
    obtain ⟨n, hnW⟩ : mW ∈ Set.range (@UniformMeasure.map S S uV uW id
        (Filter.tendsto_id'.2 (inf_le_sup : uV ≤ uW))) := by
      rw [theorem_embedgen_range_inter hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁]
      exact ⟨⟨m₀, hm₀W⟩, ⟨m₁, hm₁W⟩⟩
    obtain ⟨hinjV₀, _, hinj₀W, _, _⟩ :=
      theorem_embedgen_injective hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁
    obtain ⟨hembV₀, _, _, _, _⟩ :=
      theorem_embedgen_isEmbedding_positive hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁
    have hn₀ : @UniformMeasure.map S S uV u₀ id
        (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀)) n = m₀ :=
      hinj₀W (by
        have hcomp : @UniformMeasure.map S S u₀ uW id
            (Filter.tendsto_id'.2 (le_sup_left : u₀ ≤ uW))
            (@UniformMeasure.map S S uV u₀ id
              (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀)) n) =
            @UniformMeasure.map S S uV uW id
              (Filter.tendsto_id'.2 (inf_le_sup : uV ≤ uW)) n :=
          Subtype.ext (ContinuousLinearMap.ext fun _ ↦ rfl)
        exact hcomp.trans (hnW.trans hm₀W.symm))
    have hP_union : ∀ Δ ∈ P₀ ∪ P₁, IsPseudometric Δ := fun Δ h ↦ h.elim (hP₀ Δ) (hP₁ Δ)
    have hP_union_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀ ∪ P₁, Δ x y ≠ 0 := fun x y hne ↦
      let ⟨Δ, hΔ, hne'⟩ := hP₀_sep x y hne; ⟨Δ, Or.inl hΔ, hne'⟩
    have hneg_map : (@UniformMeasure.map S S uV u₀ id
        (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀))
        ⟨@negPart S uV n.1, @negPart_mem_uniformMeasureSet S uV n.1 n.2⟩).1 =
        @negPart S u₀ m₀.1 := by
      rw [← hn₀]
      exact negPart_map_id_congr hP_union hP_union_sep inducedUniformSpace_union
        (inf_le_left : uV ≤ u₀)
        (fun Δ hΔ z ↦ hΔ.elim
          (fun h0 ↦
            uniformContinuous_spikeFun (subset_uniformPseudometrics_inducedUniformSpace h0) z)
          (fun h1 ↦ hspike₁ Δ h1 z)) n
    have hm₀_neg : @negPart S u₀ m₀.1 = 0 :=
      @negPart_eq_zero_of_nonneg S u₀ m₀.1 (@uniformCompletionSet_nonneg S u₀ c₀.1 c₀.2)
    have hn_neg : @negPart S uV n.1 = 0 := by
      have hzero : @UniformMeasure.map S S uV u₀ id
          (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀))
          ⟨@negPart S uV n.1, @negPart_mem_uniformMeasureSet S uV n.1 n.2⟩ = 0 :=
        Subtype.ext (hneg_map.trans hm₀_neg)
      exact congr_arg Subtype.val (hinjV₀ (hzero.trans (map_zero _).symm))
    have hn_nonneg : 0 ≤ n.1 := by
      rw [← @posPart_sub_negPart S uV n.1, hn_neg, sub_zero]
      exact @posPart_nonneg S uV n.1
    let nPos : @PositiveUniformMeasure S uV := ⟨n, hn_nonneg⟩
    have hn_comp : n.1 ∈ @uniformCompletionSet S uV :=
      @mem_uniformCompletionSet_of_isEmbedding_positive S S uV u₀ id
        (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀)) Function.surjective_id hembV₀ nPos
        (by
          have hval : (@positiveUniformMeasureMap S S uV u₀ id
              (Filter.tendsto_id'.2 (inf_le_left : uV ≤ u₀)) nPos).1.1 = c₀.1 :=
            congr_arg Subtype.val hn₀
          rw [hval]; exact c₀.2)
    have hnW_val : (@UniformMeasure.map S S uV uW id
        (Filter.tendsto_id'.2 (inf_le_sup : uV ≤ uW)) n).1 = cW.1 := congr_arg Subtype.val hnW
    exact ⟨⟨n.1, hn_comp⟩, Subtype.ext hnW_val⟩

/-- Combined completion embedding and range-intersection theorem for $X_0 \vee X_1$, $X_0$, $X_1$,
and $X_0 \wedge X_1$. -/
theorem theorem_embedgen_completion {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    (hP₀ : ∀ Δ ∈ P₀, IsPseudometric Δ) (hP₁ : ∀ Δ ∈ P₁, IsPseudometric Δ)
    (hP₀_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₀, Δ x y ≠ 0)
    (hP₁_sep : ∀ x y, x ≠ y → ∃ Δ ∈ P₁, Δ x y ≠ 0)
    (hspike₀ : ∀ Δ ∈ P₀, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₁ hP₁) inferInstance (spikeFun Δ z))
    (hspike₁ : ∀ Δ ∈ P₁, ∀ z : S,
      @UniformContinuous S ℝ (inducedUniformSpace P₀ hP₀) inferInstance (spikeFun Δ z)) :
    (@IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀) id (Filter.tendsto_id'.2 inf_le_left)) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₁ hP₁) id (Filter.tendsto_id'.2 inf_le_right)) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_left :
            inducedUniformSpace P₀ hP₀ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _ (@uebTopologicalSpace S (inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (le_sup_right :
            inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∧
      @IsEmbedding (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁))
        (@UniformCompletion S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)))
        (@instTopologicalSpaceSubtype _ _
          (@uebTopologicalSpace S (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))
        (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (inf_le_sup :
            inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁)))) ∧
      Set.range (@uniformCompletionMap S S
          (inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁)
          (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
          (Filter.tendsto_id'.2 (inf_le_sup :
            inducedUniformSpace P₀ hP₀ ⊓ inducedUniformSpace P₁ hP₁ ≤
              inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) =
        Set.range (@uniformCompletionMap S S (inducedUniformSpace P₀ hP₀)
            (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
            (Filter.tendsto_id'.2 (le_sup_left :
              inducedUniformSpace P₀ hP₀ ≤
                inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) ∩
          Set.range (@uniformCompletionMap S S (inducedUniformSpace P₁ hP₁)
            (inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁) id
            (Filter.tendsto_id'.2 (le_sup_right :
              inducedUniformSpace P₁ hP₁ ≤
                inducedUniformSpace P₀ hP₀ ⊔ inducedUniformSpace P₁ hP₁))) :=
  ⟨theorem_embedgen_isEmbedding_completion hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁,
    theorem_embedgen_range_inter_completion hP₀ hP₁ hP₀_sep hP₁_sep hspike₀ hspike₁⟩
end FunctorialUniqueness
end Papers.arxiv_2207_01956
