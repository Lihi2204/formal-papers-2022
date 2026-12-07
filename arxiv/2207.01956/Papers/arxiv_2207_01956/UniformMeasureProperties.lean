module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, "An embedding theorem for
   uniform measures on topological groups", arXiv:2207.01956 (v4),
   https://arxiv.org/abs/2207.01956. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01956.Pseudometrics
public import Papers.arxiv_2207_01956.UniformMeasures

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Metrizable.Uniformity
/-!
# Pachl (2013) Chapter 6 Properties of Uniform Measures

Foundational properties of uniform measures from Chapter 6 of Jan Pachl, *Uniform Spaces and
Measures* (2013), used in Section 2.3 and Section 3 of Jan Pachl, *"An embedding theorem for
uniform measures on topological groups"* (`arXiv:2207.01956v4`, lines 482–495, 621–625, 782–818).

## Main declarations
- `pointwiseUbTopology`: topology of pointwise convergence on $U_b(X)$.
- `continuousOn_isUEB_pointwise`, `mem_uniformMeasureSet_of_continuousOn_isUEB`,
  `mem_uniformMeasureSet_iff_continuousOn_isUEB`, `exists_ubDual_of_continuousOn_isUEB`,
  `continuousOn_isUEB_iff_exists_uniformMeasure` (Pachl 2013, 6.25).
- `posPart_mem_uniformMeasureSet`, `negPart_mem_uniformMeasureSet` (Pachl 2013, 6.17).
- `dense_positiveMolecularSet`, `subset_closure_positiveMolecularSet` (Pachl 2013, 6.6).
- `isInducing_positiveUniformMeasure_weak_to_ueb`,
  `isEmbedding_positiveUniformMeasure_weak_to_ueb` (Pachl 2013, 6.13).
- `mem_uniformMeasureSet_inf_of_restrictions`: restriction criterion on $X_0 \vee X_1$.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction NNReal Pointwise UniformConvergence Uniformity
namespace Papers.arxiv_2207_01956
/-! ### Basis and `IsUEB` helpers -/
section Bases
private lemma uniformEquicontinuous_real_iff' {X ι : Type*} [UniformSpace X] (F : ι → X → ℝ) :
    UniformEquicontinuous F ↔
      ∀ ε > 0, ∃ U ∈ 𝓤 X, ∀ {x y : X}, (x, y) ∈ U → ∀ i : ι, dist (F i x) (F i y) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVH⟩ := Filter.eventually_iff_exists_mem.1 (h _ (Metric.dist_mem_uniformity hε))
    exact ⟨V, hV, fun hxy i ↦ hVH _ hxy i⟩
  · obtain ⟨ε, hε, hεU⟩ := (Metric.uniformity_basis_dist (α := ℝ)).mem_iff.1 hU
    obtain ⟨V, hV, hVH⟩ := h ε hε; filter_upwards [hV] with p hp i; exact hεU (hVH hp i)
private lemma hasBasis_uniformity_ueb' (X : Type*) [UniformSpace X] :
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
private lemma hasBasis_nhds_ueb' {X : Type*} [UniformSpace X] (m : UbDual X) :
    (@nhds (UbDual X) (uebTopologicalSpace X) m).HasBasis
      (fun Hε : Set (BoundedUniformContinuousFunction X) × ℝ ↦ IsUEB X Hε.1 ∧ 0 < Hε.2)
      (fun Hε ↦ {n : UbDual X | ∀ f ∈ Hε.1, dist (n f) (m f) < Hε.2}) := by
  rw [@UniformSpace.nhds_eq_comap_uniformity _ (uebUniformSpace X)]
  refine ((hasBasis_uniformity_ueb' X).comap _).congr (fun _ ↦ Iff.rfl) (fun _ _ ↦ ?_)
  ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist_comm]
private lemma mem_uniformMeasureSet_iff_approx {X : Type*} [UniformSpace X] {m : UbDual X} :
    m ∈ uniformMeasureSet X ↔
      ∀ {H : Set (BoundedUniformContinuousFunction X)}, IsUEB X H → ∀ {ε : ℝ}, 0 < ε →
        ∃ μ ∈ molecularSubmodule X, ∀ f ∈ H, dist (μ f) (m f) < ε := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  change m ∈ closure (molecularSubmodule X : Set (UbDual X)) ↔ _
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_ueb' m)]
  exact ⟨fun h H hH ε hε ↦ h ⟨H, ε⟩ ⟨hH, hε⟩, fun h ⟨H, ε⟩ ⟨hH, hε⟩ ↦ h hH hε⟩
private lemma hasBasis_nhds_pi_zero (X : Type*) :
    (@nhds (X → ℝ) inferInstance 0).HasBasis
      (fun sδ : Finset X × ℝ ↦ 0 < sδ.2)
      (fun sδ ↦ {ψ : X → ℝ | ∀ x ∈ sδ.1, |ψ x| < sδ.2}) := by
  classical
  rw [nhds_pi]; refine (Filter.hasBasis_pi fun _ : X ↦ Metric.nhds_basis_ball).to_hasBasis ?_ ?_
  · rintro ⟨I, r⟩ ⟨hIfin, hr⟩; let s : Finset X := hIfin.toFinset
    by_cases hs : s.Nonempty
    · refine ⟨(s, s.inf' hs r), (Finset.lt_inf'_iff hs).2 fun x hx ↦ hr x (hIfin.mem_toFinset.1 hx),
        fun ψ hψ x hx ↦ ?_⟩; have hxs : x ∈ s := hIfin.mem_toFinset.2 hx
      simp only [Metric.mem_ball, Pi.zero_apply, Real.dist_eq, sub_zero]
      exact (hψ x hxs).trans_le (Finset.inf'_le r hxs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨(∅, 1), zero_lt_one, fun _ _ x hx ↦ ?_⟩
      have hxs : x ∈ s := hIfin.mem_toFinset.2 hx; rw [hs] at hxs
      exact absurd hxs (Finset.notMem_empty x)
  · rintro ⟨s, δ⟩ hδ; exact ⟨(↑s, fun _ ↦ δ), ⟨s.finite_toSet, fun _ _ ↦ hδ⟩,
      fun ψ hψ x hx ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hψ x hx⟩
private lemma isUEB_neg {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) :
    IsUEB X ((fun f ↦ -f) '' H) := by
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ?_⟩
  · rw [uniformEquicontinuous_real_iff']; intro η hη
    obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 η hη
    refine ⟨U, hU, fun {x y} hxy ⟨_, f, hf, rfl⟩ ↦ ?_⟩
    dsimp only [Real.dist_eq, BoundedUniformContinuousFunction.neg_apply]
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact hUH hxy ⟨f, hf⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hH.2
    exact ⟨C, by rintro _ ⟨f, hf, rfl⟩; simpa using hC f hf⟩
private lemma isUEB_sub_const {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H)
    (f₀ : BoundedUniformContinuousFunction X) :
    IsUEB X ((fun f ↦ f - f₀) '' H) := by
  refine ⟨?_, ?_⟩
  · rw [uniformEquicontinuous_real_iff']; intro η hη
    obtain ⟨W₁, hW₁, hWH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 (η / 2) (half_pos hη)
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
private lemma abs_eval_le_of_nonneg {X : Type*} [UniformSpace X] {n : UbDual X} (hn₀ : 0 ≤ n)
    {g b : BoundedUniformContinuousFunction X} (hgb : ∀ x, |g x| ≤ b x) :
    |n g| ≤ n b := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · have := hn₀ (g - -b) (sub_nonneg.2 fun x ↦ (abs_le.1 (hgb x)).1)
    change (0 : ℝ) ≤ n (g - -b) at this; rw [map_sub, map_neg, sub_neg_eq_add] at this; linarith
  · have := hn₀ (b - g) (sub_nonneg.2 fun x ↦ (abs_le.1 (hgb x)).2)
    change (0 : ℝ) ≤ n (b - g) at this; rw [map_sub] at this; linarith
end Bases
/-! ### Topology of pointwise convergence on $U_b(X)$ -/
section PointwiseTopology

variable (X : Type*) [UniformSpace X]

/-- The topology of pointwise convergence on $U_b(X)$, induced by evaluation
`f ↦ (fun x ↦ f x)`. -/
@[instance_reducible]
def pointwiseUbTopology : TopologicalSpace (BoundedUniformContinuousFunction X) :=
  TopologicalSpace.induced
    (fun (f : BoundedUniformContinuousFunction X) (x : X) ↦ f x) inferInstance

/-- Pointwise evaluation `f ↦ (fun x ↦ f x)` is a topological embedding for
`pointwiseUbTopology X`. -/
theorem isEmbedding_coeFn_pointwiseUb :
    @IsEmbedding (BoundedUniformContinuousFunction X) (X → ℝ)
      (pointwiseUbTopology X) inferInstance
      (fun (f : BoundedUniformContinuousFunction X) (x : X) ↦ f x) := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  exact { toIsInducing := ⟨rfl⟩
          injective := fun _ _ h ↦ BoundedUniformContinuousFunction.ext fun x ↦ congr_fun h x }

/-- Evaluation at any point `x : X` is continuous on $U_b(X)$ for `pointwiseUbTopology X`. -/
theorem continuous_eval_pointwiseUb (x : X) :
    @Continuous (BoundedUniformContinuousFunction X) ℝ (pointwiseUbTopology X) inferInstance
      (fun f ↦ f x) := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  exact (continuous_apply x).comp (isEmbedding_coeFn_pointwiseUb X).continuous
private lemma hasBasis_nhds_pointwiseUb_zero :
    (@nhds (BoundedUniformContinuousFunction X) (pointwiseUbTopology X) 0).HasBasis
      (fun sδ : Finset X × ℝ ↦ 0 < sδ.2)
      (fun sδ ↦ {f : BoundedUniformContinuousFunction X | ∀ x ∈ sδ.1, |f x| < sδ.2}) := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  rw [(isEmbedding_coeFn_pointwiseUb X).nhds_eq_comap]; exact (hasBasis_nhds_pi_zero X).comap _
end PointwiseTopology
/-! ### Pachl (2013), Theorem 6.25: Pointwise continuity on $\mathsf{UEB}(X)$ sets -/
section PointwiseCharacterization
private lemma exists_finset_lt_of_continuousWithinAt_zero {X : Type*} [UniformSpace X]
    (m : UbDual X) {K : Set (BoundedUniformContinuousFunction X)}
    (hm0 : @ContinuousWithinAt _ _ (pointwiseUbTopology X) inferInstance m K 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (δ : ℝ), 0 < δ ∧ ∀ g ∈ K, (∀ x ∈ s, |g x| < δ) → |m g| < ε := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  have hmem : {r : ℝ | |r| < ε} ∈ 𝓝 (m 0) := by
    rw [map_zero, show ({r : ℝ | |r| < ε} : Set ℝ) = Metric.ball 0 ε by
      ext r; simp [Metric.mem_ball]]
    exact Metric.ball_mem_nhds 0 hε
  obtain ⟨U, hU_nhds, V, hV_prin, hUV⟩ := Filter.mem_inf_iff.1 (hm0.preimage_mem_nhdsWithin hmem)
  obtain ⟨⟨s, δ⟩, hδ, hsδ⟩ := (hasBasis_nhds_pointwiseUb_zero X).mem_iff.1 hU_nhds
  exact ⟨s, δ, hδ, fun g hgK hgs ↦ (Set.ext_iff.1 hUV g).2 ⟨hsδ hgs, hV_prin hgK⟩⟩

/-- Every uniform measure $\mathfrak{m} \in \mathfrak{M}_u(X)$ is continuous on every
$\mathsf{UEB}(X)$ subset of $U_b(X)$ in the topology of pointwise convergence. -/
theorem continuousOn_isUEB_pointwise {X : Type*} [UniformSpace X] {m : UbDual X}
    (hm : m ∈ uniformMeasureSet X) {H : Set (BoundedUniformContinuousFunction X)}
    (hH : IsUEB X H) :
    @ContinuousOn (BoundedUniformContinuousFunction X) ℝ (pointwiseUbTopology X) inferInstance
      m H := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  have hmol_cont : ∀ μ ∈ molecularSubmodule X, @Continuous (BoundedUniformContinuousFunction X) ℝ
        (pointwiseUbTopology X) inferInstance μ := by
    intro μ hμ; change μ ∈ Submodule.span ℝ (Set.range (pointMass X)) at hμ
    rw [Submodule.mem_span] at hμ
    let P : Submodule ℝ (UbDual X) :=
      { carrier := {n | @Continuous (BoundedUniformContinuousFunction X) ℝ
          (pointwiseUbTopology X) inferInstance n}
        zero_mem' := continuous_const, add_mem' := fun ha hb ↦ ha.add hb
        smul_mem' := fun _ _ ha ↦ continuous_const.mul ha }
    exact hμ P (by rintro _ ⟨x, rfl⟩; exact continuous_eval_pointwiseUb X x)
  intro f₀ hf₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨μ, hμ_mol, hμ_approx⟩ :=
    mem_uniformMeasureSet_iff_approx.1 hm hH (by positivity : 0 < ε / 3)
  have hμ_nhds : ∀ᶠ f in 𝓝 f₀, dist (μ f) (μ f₀) < ε / 3 :=
    Metric.tendsto_nhds.1 (hmol_cont μ hμ_mol).continuousAt (ε / 3) (by positivity)
  rw [eventually_nhdsWithin_iff]; filter_upwards [hμ_nhds] with f hfU hfH
  have h1 : dist (m f) (μ f) < ε / 3 := by rw [dist_comm]; exact hμ_approx f hfH
  calc dist (m f) (m f₀)
      ≤ dist (m f) (μ f) + dist (μ f) (μ f₀) + dist (μ f₀) (m f₀) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 hfU) (hμ_approx f₀ hf₀)
    _ = ε := by ring
private def uebHull {X : Type*} [UniformSpace X] (H : Set (BoundedUniformContinuousFunction X)) :
    Set (BoundedUniformContinuousFunction X) :=
  {g | ‖g‖ ≤ max 1 (sSup (norm '' H)) ∧
    ∀ x y, |g x - g y| ≤ sSup ((fun f : BoundedUniformContinuousFunction X ↦ |f x - f y|) '' H)}
private lemma norm_le_uebHull_const {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H)
    {f : BoundedUniformContinuousFunction X} (hf : f ∈ H) : ‖f‖ ≤ max 1 (sSup (norm '' H)) := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hH.2; have hbdd : BddAbove (norm '' H) :=
    ⟨max 0 C₀, by rintro _ ⟨g, hg, rfl⟩; exact (hC₀ g hg).trans (le_max_right 0 C₀)⟩
  exact (le_csSup hbdd ⟨f, hf, rfl⟩).trans (le_max_right 1 _)
private lemma abs_sub_le_uebHull_mod {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H)
    {f : BoundedUniformContinuousFunction X} (hf : f ∈ H) (x y : X) :
    |f x - f y| ≤ sSup ((fun g : BoundedUniformContinuousFunction X ↦ |g x - g y|) '' H) :=
  le_csSup ⟨2 * max 1 (sSup (norm '' H)), by
    rintro _ ⟨g, hg, rfl⟩; have h1 := norm_le_uebHull_const hH hg
    linarith [abs_sub (g x) (g y), g.abs_apply_le_norm x, g.abs_apply_le_norm y]⟩ ⟨f, hf, rfl⟩
private lemma subset_uebHull {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) : H ⊆ uebHull H :=
  fun _ hf ↦ ⟨norm_le_uebHull_const hH hf, abs_sub_le_uebHull_mod hH hf⟩
private lemma zero_mem_uebHull {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) (hHne : H.Nonempty) :
    (0 : BoundedUniformContinuousFunction X) ∈ uebHull H := by
  obtain ⟨f₀, hf₀⟩ := hHne; refine ⟨by simp, fun x y ↦ ?_⟩
  simpa using (abs_nonneg _).trans (abs_sub_le_uebHull_mod hH hf₀ x y)
private lemma neg_mem_uebHull {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} {g : BoundedUniformContinuousFunction X}
    (hg : g ∈ uebHull H) : -g ∈ uebHull H := by
  refine ⟨by simpa using hg.1, fun x y ↦ ?_⟩; simp only [BoundedUniformContinuousFunction.neg_apply]
  rw [show -g x - -g y = -(g x - g y) by ring, abs_neg]; exact hg.2 x y
private lemma sup_zero_mem_uebHull {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} {g : BoundedUniformContinuousFunction X}
    (hg : g ∈ uebHull H) : g ⊔ 0 ∈ uebHull H := by
  have hC : 0 ≤ max 1 (sSup (norm '' H)) := zero_le_one.trans (le_max_left 1 _)
  refine ⟨(BoundedUniformContinuousFunction.norm_le hC).2 fun x ↦ ?_,
    fun x y ↦ (abs_max_sub_max_le_abs (g x) (g y) 0).trans (hg.2 x y)⟩
  change |max (g x) 0| ≤ _; rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((g.apply_le_norm x).trans hg.1) hC
private lemma convex_uebHull {X : Type*} [UniformSpace X]
    (H : Set (BoundedUniformContinuousFunction X)) : Convex ℝ (uebHull H) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab; refine ⟨?_, fun x y ↦ ?_⟩
  · have h1 := norm_add_le (a • g₁) (b • g₂)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h1
    have h2 : a * ‖g₁‖ + b * ‖g₂‖ ≤ (a + b) * max 1 (sSup (norm '' H)) := by
      nlinarith [hg₁.1, hg₂.1]
    rw [hab, one_mul] at h2; exact h1.trans h2
  · simp only [BoundedUniformContinuousFunction.add_apply,
      BoundedUniformContinuousFunction.smul_apply]
    rw [show a * g₁ x + b * g₂ x - (a * g₁ y + b * g₂ y) =
      a * (g₁ x - g₁ y) + b * (g₂ x - g₂ y) by ring]
    have h1 := abs_add_le (a * (g₁ x - g₁ y)) (b * (g₂ x - g₂ y))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    have h2 : a * |g₁ x - g₁ y| + b * |g₂ x - g₂ y| ≤
        (a + b) * sSup ((fun f : BoundedUniformContinuousFunction X ↦ |f x - f y|) '' H) := by
      nlinarith [hg₁.2 x y, hg₂.2 x y]
    rw [hab, one_mul] at h2; exact h1.trans h2
private lemma isUEB_uebHull {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) (hHne : H.Nonempty) :
    IsUEB X (uebHull H) := by
  obtain ⟨f₀, hf₀⟩ := hHne
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ⟨max 1 (sSup (norm '' H)), fun _ hg ↦ hg.1⟩⟩
  rw [uniformEquicontinuous_real_iff']; intro ε hε
  obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 (ε / 2) (half_pos hε)
  refine ⟨U, hU, fun {x y} hxy ⟨g, hg⟩ ↦ ?_⟩
  have hmod : sSup ((fun f : BoundedUniformContinuousFunction X ↦ |f x - f y|) '' H) ≤ ε / 2 :=
    csSup_le ⟨|f₀ x - f₀ y|, f₀, hf₀, rfl⟩ (by rintro _ ⟨f, hf, rfl⟩; exact (hUH hxy ⟨f, hf⟩).le)
  rw [Real.dist_eq]; exact (hg.2 x y).trans_lt (hmod.trans_lt (half_lt_self hε))
private lemma isCompact_uebHull_pointwise {X : Type*} [UniformSpace X]
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) (hHne : H.Nonempty) :
    @IsCompact (BoundedUniformContinuousFunction X) (pointwiseUbTopology X) (uebHull H) := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  rw [(isEmbedding_coeFn_pointwiseUb X).isCompact_iff]; let C : ℝ := max 1 (sSup (norm '' H))
  let S : Set (X → ℝ) := (fun (g : BoundedUniformContinuousFunction X) (x : X) ↦ g x) '' uebHull H
  have hsub : S ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-C) C := by
    rintro _ ⟨g, hg, rfl⟩ x -
    exact ⟨(neg_le_neg hg.1).trans (g.neg_norm_le_apply x), (g.apply_le_norm x).trans hg.1⟩
  have hclosed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]; intro φ hφ; have hφ_bd : ∀ x, |φ x| ≤ C := fun x ↦ by
      have hmem := image_closure_subset_closure_image (continuous_apply x) ⟨φ, hφ, rfl⟩
      exact abs_le.2 (isClosed_Icc.closure_subset_iff.2 (by
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨(neg_le_neg hg.1).trans (g.neg_norm_le_apply x),
          (g.apply_le_norm x).trans hg.1⟩) hmem)
    have hφ_mod : ∀ x y,
        |φ x - φ y| ≤ sSup ((fun f : BoundedUniformContinuousFunction X ↦ |f x - f y|) '' H) := by
      intro x y; have hmem := image_closure_subset_closure_image
        ((continuous_apply x).sub (continuous_apply y)).abs ⟨φ, hφ, rfl⟩
      exact isClosed_Iic.closure_subset_iff.2
        (by rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact hg.2 x y) hmem
    have hφ_uc : UniformContinuous φ := by
      rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]; intro ε hε
      obtain ⟨U, hU, hUH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 (ε / 2) (half_pos hε)
      obtain ⟨f₀, hf₀⟩ := hHne; filter_upwards [hU] with p hp; have hmod :
          sSup ((fun f : BoundedUniformContinuousFunction X ↦ |f p.1 - f p.2|) '' H) ≤ ε / 2 :=
        csSup_le ⟨|f₀ p.1 - f₀ p.2|, f₀, hf₀, rfl⟩
          (by rintro _ ⟨f, hf, rfl⟩; exact (hUH hp ⟨f, hf⟩).le)
      rw [Real.dist_eq]; exact (hφ_mod p.1 p.2).trans_lt (hmod.trans_lt (half_lt_self hε))
    have hφ_bdd : ∃ M, ∀ x y, dist (φ x) (φ y) ≤ M := ⟨2 * C, fun x y ↦ by
      rw [Real.dist_eq]; linarith [abs_sub (φ x) (φ y), hφ_bd x, hφ_bd y]⟩
    exact ⟨⟨φ, hφ_uc, hφ_bdd⟩,
      ⟨(BoundedUniformContinuousFunction.norm_le (zero_le_one.trans (le_max_left 1 _))).2 hφ_bd,
        hφ_mod⟩, rfl⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
private lemma isClosed_add_cone_finset {ι : Type*} [Finite ι]
    {A : Set ((ι → ℝ) × ℝ)} (hA : IsCompact A) :
    IsClosed (A + {p : (ι → ℝ) × ℝ | (∀ x : ι, 0 ≤ p.1 x) ∧ p.2 = 0}) := by
  let Cone : Set ((ι → ℝ) × ℝ) := {p : (ι → ℝ) × ℝ | (∀ x : ι, 0 ≤ p.1 x) ∧ p.2 = 0}
  have hCone : IsClosed Cone := by
    rw [show Cone = (⋂ x : ι, {p : (ι → ℝ) × ℝ | 0 ≤ p.1 x}) ∩ {p : (ι → ℝ) × ℝ | p.2 = 0} by
      ext p; simp [Cone]]
    exact (isClosed_iInter fun x : ι ↦ isClosed_le continuous_const
      ((continuous_apply x).comp (continuous_fst : Continuous fun p : (ι → ℝ) × ℝ ↦ p.1))).inter
      (isClosed_eq continuous_snd continuous_const)
  rw [← isSeqClosed_iff_isClosed]; intro seq z hseq hlim
  choose a ha c hc hsum using fun n ↦ Set.mem_add.1 (hseq n)
  obtain ⟨a₀, ha₀, φ, hφ_mono, hφ_lim⟩ := hA.tendsto_subseq ha
  have hc_lim : Tendsto (c ∘ φ) Filter.atTop (𝓝 (z - a₀)) := by
    rw [show (c ∘ φ) = fun n ↦ seq (φ n) - a (φ n) from
      funext fun n ↦ eq_sub_of_add_eq' (hsum (φ n))]
    exact (hlim.comp hφ_mono.tendsto_atTop).sub hφ_lim
  exact ⟨a₀, ha₀, z - a₀,
    hCone.mem_of_tendsto hc_lim (Filter.Eventually.of_forall fun n ↦ hc (φ n)),
    add_sub_cancel a₀ z⟩
private lemma exists_molecular_approx_of_hahnBanach {X : Type*} [UniformSpace X] {m : UbDual X}
    {H : Set (BoundedUniformContinuousFunction X)} {s : Finset X}
    (hK_conv : Convex ℝ (uebHull H))
    (hK_zero : (0 : BoundedUniformContinuousFunction X) ∈ uebHull H)
    {ε : ℝ} (hε : 0 < ε) {Cone : Set ((s → ℝ) × ℝ)}
    (hCone_conv : Convex ℝ Cone) (hCone_zero : (0 : (s → ℝ) × ℝ) ∈ Cone)
    (hCone_smul : ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Cone, t • v ∈ Cone)
    (hClosed : IsClosed ((fun g : BoundedUniformContinuousFunction X ↦
      ((fun x : s ↦ g x.1), m g)) '' uebHull H + Cone))
    (hNotMem : ((0 : s → ℝ), ε) ∉ ((fun g : BoundedUniformContinuousFunction X ↦
      ((fun x : s ↦ g x.1), m g)) '' uebHull H + Cone)) :
    ∃ (w : X → ℝ),
      (∀ x : s, (by classical exact (Pi.single x (1 : ℝ), (0 : ℝ))) ∈ Cone → 0 ≤ w x.1) ∧
      ∀ g ∈ uebHull H, dist ((∑ x ∈ s, w x • pointMass X x) g) (m g) < ε := by
  classical
  let Φ : BoundedUniformContinuousFunction X →ₗ[ℝ] (s → ℝ) × ℝ :=
    { toFun := fun g ↦ (fun x : s ↦ g x.1, m g)
      map_add' := fun g₁ g₂ ↦ Prod.ext (funext fun _ ↦ rfl) (map_add m g₁ g₂)
      map_smul' := fun c g ↦ Prod.ext (funext fun _ ↦ rfl) (map_smul m c g) }
  obtain ⟨L, u, hLu_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point ((hK_conv.linear_image Φ).add hCone_conv) hClosed hNotMem
  have hu_pos : 0 < u := by
    simpa using hLu_lt 0 ⟨Φ 0, ⟨0, hK_zero, rfl⟩, 0, hCone_zero, by ext <;> simp [Φ]⟩
  let α : ℝ := L ((0 : s → ℝ), (1 : ℝ)); have hL_eps : L ((0 : s → ℝ), ε) = ε * α := by
    rw [show ((0 : s → ℝ), ε) = ε • ((0 : s → ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
  have hα_pos : 0 < α := (mul_pos_iff_of_pos_left hε).1 (by linarith [hL_eps ▸ hu_lt])
  let c : s → ℝ := fun x ↦ L (Pi.single x (1 : ℝ), (0 : ℝ))
  have hL_eval : ∀ (v : s → ℝ) (t : ℝ), L (v, t) = (∑ x : s, v x * c x) + t * α := by
    intro v t; have hvt : (v, t) = (v, (0 : ℝ)) + t • ((0 : s → ℝ), (1 : ℝ)) := by ext <;> simp
    have hv : (v, (0 : ℝ)) = ∑ x : s, v x • (Pi.single x (1 : ℝ), (0 : ℝ)) := by
      ext y
      · rw [Prod.fst_sum, Finset.sum_apply]; simp [Pi.single_apply]
      · change (0 : ℝ) = (∑ x : s, v x • (Pi.single x (1 : ℝ), (0 : ℝ))).2; rw [Prod.snd_sum]; simp
    rw [hvt, map_add, map_smul, smul_eq_mul, hv, map_sum]; simp only [map_smul, smul_eq_mul, c, α]
  let w : X → ℝ := fun x ↦ if hx : x ∈ s then -(c ⟨x, hx⟩ / α) else 0
  refine ⟨w, ?_, fun g hgK ↦ ?_⟩
  · intro x hray; have hc_nonpos : c x ≤ 0 := by
      by_contra hpos; push Not at hpos
      let t : ℝ := (|u| + 1) / c x; have ht : 0 ≤ t := by positivity
      have h1 := hLu_lt (t • (Pi.single x (1 : ℝ), (0 : ℝ)))
        ⟨Φ 0, ⟨0, hK_zero, rfl⟩, _, hCone_smul t ht _ hray, by ext y <;> simp [Φ]⟩
      rw [map_smul, smul_eq_mul] at h1
      have hmul : t * c x = |u| + 1 := div_mul_cancel₀ _ hpos.ne'; linarith [le_abs_self u]
    simp only [w, x.2, ↓reduceDIte]
    exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hc_nonpos hα_pos.le)
  · have hpos_side := hLu_lt (Φ g) ⟨Φ g, ⟨g, hgK, rfl⟩, 0, hCone_zero, add_zero _⟩
    have hneg_side := hLu_lt (Φ (-g))
      ⟨Φ (-g), ⟨-g, neg_mem_uebHull hgK, rfl⟩, 0, hCone_zero, add_zero _⟩
    rw [hL_eval] at hpos_side hneg_side; change (∑ x : s, g x.1 * c x) + m g * α < u at hpos_side
    change (∑ x : s, (-g) x.1 * c x) + m (-g) * α < u at hneg_side
    have hneg_eq : (∑ x : s, (-g) x.1 * c x) + m (-g) * α =
        -((∑ x : s, g x.1 * c x) + m g * α) := by
      have hs : ∑ x : s, (-g) x.1 * c x = -∑ x : s, g x.1 * c x := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by simp [neg_mul]
      rw [hs, map_neg]; ring
    rw [hneg_eq] at hneg_side; have habs_lt : |(∑ x : s, g x.1 * c x) + m g * α| < ε * α :=
      abs_lt.2 ⟨by linarith [hL_eps ▸ hu_lt], by linarith [hL_eps ▸ hu_lt]⟩
    have hμg : (∑ x ∈ s, w x • pointMass X x) g = -(∑ x : s, g x.1 * c x) / α := by
      simp only [sum_apply, smul_apply, smul_eq_mul, pointMass_apply]
      rw [← Finset.sum_coe_sort s (fun x ↦ w x * g x)]
      simp_rw [show ∀ x : s, w x.1 * g x.1 = -((g x.1 * c x) * α⁻¹) from fun x ↦ by
        simp only [w, x.2, ↓reduceDIte]; ring, Finset.sum_neg_distrib, ← Finset.sum_mul,
        ← div_eq_mul_inv]; ring
    rw [Real.dist_eq, hμg,
      show -(∑ x : s, g x.1 * c x) / α - m g = -((∑ x : s, g x.1 * c x) + m g * α) / α by
        field_simp [hα_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos hα_pos, div_lt_iff₀ hα_pos]; exact habs_lt

/-- Pachl (2013), Theorem 6.25 (sufficiency): if a functional $\mathfrak{m} \in U_b(X)^*$ is
continuous on every $\mathsf{UEB}(X)$ subset of $U_b(X)$ in the topology of pointwise convergence,
then $\mathfrak{m} \in \mathfrak{M}_u(X)$. -/
theorem mem_uniformMeasureSet_of_continuousOn_isUEB {X : Type*} [UniformSpace X] {m : UbDual X}
    (hcont : ∀ H, IsUEB X H →
      @ContinuousOn (BoundedUniformContinuousFunction X) ℝ (pointwiseUbTopology X) inferInstance
        m H) :
    m ∈ uniformMeasureSet X := by
  classical
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  rw [mem_uniformMeasureSet_iff_approx]; intro H hH ε hε; by_cases hHne : H.Nonempty
  · let K := uebHull H
    have hK_zero : (0 : BoundedUniformContinuousFunction X) ∈ K := zero_mem_uebHull hH hHne
    have hK_cont : ContinuousOn m K := hcont K (isUEB_uebHull hH hHne)
    obtain ⟨s, δ, hδ, hsmall⟩ :=
      exists_finset_lt_of_continuousWithinAt_zero m (hK_cont 0 hK_zero) hε
    let Cone : Set ((s → ℝ) × ℝ) := {0}
    have hClosed : IsClosed ((fun g : BoundedUniformContinuousFunction X ↦
        ((fun x : s ↦ g x.1), m g)) '' K + Cone) := by
      simpa [Cone, add_singleton] using ((isCompact_uebHull_pointwise hH hHne).image_of_continuousOn
        ((continuous_pi fun x : s ↦
          continuous_eval_pointwiseUb X x.1).continuousOn.prodMk hK_cont)).isClosed
    have hNotMem : ((0 : s → ℝ), ε) ∉ ((fun g : BoundedUniformContinuousFunction X ↦
        ((fun x : s ↦ g x.1), m g)) '' K + Cone) := by
      rintro ⟨_, ⟨g, hgK, rfl⟩, v, hv, hEq⟩
      dsimp only at hEq; rw [Set.mem_singleton_iff] at hv; rw [hv, add_zero] at hEq
      have hgs : ∀ x ∈ s, |g x| < δ := fun x hx ↦ by
        have hgx : g x = 0 := congr_fun (Prod.mk.inj hEq).1 ⟨x, hx⟩; simpa [hgx] using hδ
      have hlt := hsmall g hgK hgs
      rw [(Prod.mk.inj hEq).2, abs_of_pos hε] at hlt; exact lt_irrefl ε hlt
    obtain ⟨w, -, happrox⟩ := exists_molecular_approx_of_hahnBanach
      (convex_uebHull H) hK_zero hε (convex_singleton 0) rfl
      (fun t _ v hv ↦ by rw [Set.mem_singleton_iff] at hv ⊢; rw [hv, smul_zero]) hClosed hNotMem
    refine ⟨∑ x ∈ s, w x • pointMass X x, ?_, fun f hf ↦ happrox f (subset_uebHull hH hf)⟩
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hHne; subst hHne; exact ⟨0, zero_mem _, by simp⟩

/-- Pachl (2013), Theorem 6.25: a functional $\mathfrak{m} \in U_b(X)^*$ belongs to
$\mathfrak{M}_u(X)$ if and only if $\mathfrak{m}$ is continuous on every $\mathsf{UEB}(X)$
subset of $U_b(X)$ in the topology of pointwise convergence. -/
theorem mem_uniformMeasureSet_iff_continuousOn_isUEB {X : Type*} [UniformSpace X] {m : UbDual X} :
    m ∈ uniformMeasureSet X ↔
      ∀ H, IsUEB X H →
        @ContinuousOn (BoundedUniformContinuousFunction X) ℝ (pointwiseUbTopology X) inferInstance
          m H :=
  ⟨fun hm _ hH ↦ continuousOn_isUEB_pointwise hm hH, mem_uniformMeasureSet_of_continuousOn_isUEB⟩

/-- Every linear functional on $U_b(X)$ that is pointwise continuous on every $\mathsf{UEB}(X)$
set is norm-continuous (belongs to $U_b(X)^*$). -/
theorem exists_ubDual_of_continuousOn_isUEB {X : Type*} [UniformSpace X]
    (m : BoundedUniformContinuousFunction X →ₗ[ℝ] ℝ)
    (hm : ∀ H, IsUEB X H → @ContinuousOn _ ℝ (@pointwiseUbTopology X _) inferInstance m H) :
    ∃ μ : UbDual X, ∀ f, μ f = m f := by
  classical
  have hbdd : ∃ C : ℝ, ∀ f, ‖m f‖ ≤ C * ‖f‖ := by
    by_contra hnot; push Not at hnot; choose f hf_lt using fun n : ℕ ↦ hnot ((n + 1 : ℝ) ^ 2)
    have hf_pos : ∀ n : ℕ, 0 < ‖f n‖ := fun n ↦ by
      by_contra hle; push Not at hle
      have hlt := hf_lt n; simp [norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))] at hlt
    let g : ℕ → BoundedUniformContinuousFunction X := fun n ↦ ((n + 1 : ℝ) * ‖f n‖)⁻¹ • f n
    have hg_norm : ∀ n : ℕ, ‖g n‖ = 1 / (n + 1 : ℝ) := fun n ↦ by
      have hfn := hf_pos n
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]; field_simp [hfn.ne']
    have hg_abs : ∀ n : ℕ, (n + 1 : ℝ) < |m (g n)| := fun n ↦ by
      have hfn := hf_pos n
      have hlt := mul_lt_mul_of_pos_left (by simpa [Real.norm_eq_abs] using hf_lt n)
        (by positivity : 0 < ((n + 1 : ℝ) * ‖f n‖)⁻¹)
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
      rwa [show ((n + 1 : ℝ) * ‖f n‖)⁻¹ * ((n + 1 : ℝ) ^ 2 * ‖f n‖) = n + 1 by
        field_simp [hfn.ne']] at hlt
    have hH : IsUEB X (insert 0 (Set.range g)) := by
      rw [Set.insert_eq]
      refine (IsUEB.singleton 0).union ⟨?_, isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩⟩
      · rw [uniformEquicontinuous_real_iff']; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
        have hN_lt : 2 / ((N : ℝ) + 1) < ε :=
          (div_lt_iff₀ (by positivity)).2 (by nlinarith [(div_lt_iff₀ hε).1 hN])
        refine ⟨⋂ k ∈ Finset.range N, {p : X × X | dist (g k p.1) (g k p.2) < ε},
          (Filter.biInter_finset_mem (Finset.range N)).2 fun k _ ↦
            (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1
              (g k).uniformContinuous_toFun ε hε, fun {x y} hxy ⟨_, n, rfl⟩ ↦ ?_⟩
        by_cases hn : n < N
        · exact Set.mem_iInter₂.1 hxy n (Finset.mem_range.2 hn)
        · rw [not_lt] at hn
          have hdiv : 2 / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := div_le_div_of_nonneg_left zero_le_two
            (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
          have hx_bd := abs_le.1 ((g n).abs_apply_le_norm x |>.trans_eq (hg_norm n))
          have hy_bd := abs_le.1 ((g n).abs_apply_le_norm y |>.trans_eq (hg_norm n))
          have h2 : 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by ring
          rw [Real.dist_eq, abs_lt]; change -ε < g n x - g n y ∧ g n x - g n y < ε
          constructor <;> linarith
      · rintro _ ⟨n, rfl⟩; rw [hg_norm n, div_le_one (by positivity)]
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
    have hg_tendsto : Tendsto g Filter.atTop (𝓝 (0 : BoundedUniformContinuousFunction X)) := by
      rw [(hasBasis_nhds_pointwiseUb_zero X).tendsto_right_iff]
      rintro ⟨_, δ⟩ hδ; rw [Filter.eventually_atTop]; obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn x _ ↦ ((g n).abs_apply_le_norm x).trans_lt ?_⟩
      have hn1 : (N : ℝ) < n + 1 := by exact_mod_cast lt_of_le_of_lt hn (Nat.lt_succ_self n)
      rw [hg_norm n, div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hδ).1 hN]
    have hm0 : ContinuousWithinAt m _ 0 := hm _ hH 0 (Set.mem_insert 0 _)
    rw [ContinuousWithinAt, map_zero] at hm0
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (hm0.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg_tendsto
        (Filter.Eventually.of_forall fun n ↦ Set.mem_insert_of_mem _ ⟨n, rfl⟩)))
      1 zero_lt_one).exists
    rw [Real.dist_eq, sub_zero] at hn; change |m (g n)| < 1 at hn
    linarith [hg_abs n, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  exact hbdd.elim fun C hC ↦ ⟨LinearMap.mkContinuous m C hC, LinearMap.mkContinuous_apply m C hC⟩

/-- Algebraic-functional form of Pachl (2013), Theorem 6.25 (`main.tex:492–494`): a bare linear
functional on `U_b(X)` is a uniform measure iff it is pointwise continuous on every `UEB(X)`
set. -/
theorem continuousOn_isUEB_iff_exists_uniformMeasure {X : Type*} [UniformSpace X]
    (m : BoundedUniformContinuousFunction X →ₗ[ℝ] ℝ) :
    (∀ H, IsUEB X H → @ContinuousOn _ ℝ (@pointwiseUbTopology X _) inferInstance m H) ↔
      ∃ μ : UniformMeasure X, ∀ f, m f = μ.1 f := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  refine ⟨fun hm ↦ ?_, fun ⟨μ, hμ⟩ H hH ↦
    (continuousOn_isUEB_pointwise μ.2 hH).congr fun f _ ↦ hμ f⟩
  obtain ⟨ν, hν⟩ := exists_ubDual_of_continuousOn_isUEB m hm
  exact ⟨⟨ν, mem_uniformMeasureSet_of_continuousOn_isUEB fun H hH ↦
    (hm H hH).congr fun f _ ↦ hν f⟩, fun f ↦ (hν f).symm⟩
end PointwiseCharacterization
/-! ### Pachl (2013), Theorem 6.17: Band / lattice stability of $\mathfrak{M}_u(X)$ -/
section LatticeStability
private def mulUb {X : Type*} [UniformSpace X]
    (f g : BoundedUniformContinuousFunction X) : BoundedUniformContinuousFunction X where
  toFun x := f x * g x; uniformContinuous_toFun := by
    rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]; intro ε hε
    let Bf : ℝ := ‖f‖ + 1; let Bg : ℝ := ‖g‖ + 1
    have hBf : 0 < Bf := by positivity
    have hBg : 0 < Bg := by positivity
    filter_upwards [(Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1
        f.uniformContinuous_toFun (ε / (2 * Bg)) (by positivity),
      (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1
        g.uniformContinuous_toFun (ε / (2 * Bf)) (by positivity)] with p hfp hgp
    rw [Real.dist_eq] at hfp hgp ⊢; rw [show f p.1 * g p.1 - f p.2 * g p.2 =
      (f p.1 - f p.2) * g p.1 + f p.2 * (g p.1 - g p.2) by ring]
    have h1 : |(f p.1 - f p.2) * g p.1| < ε / 2 := by
      rw [abs_mul]
      calc |f p.1 - f p.2| * |g p.1| ≤ (ε / (2 * Bg)) * ‖g‖ :=
            mul_le_mul hfp.le (g.abs_apply_le_norm p.1) (abs_nonneg _) (by positivity)
        _ < (ε / (2 * Bg)) * Bg := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hBg.ne']
    have h2 : |f p.2 * (g p.1 - g p.2)| < ε / 2 := by
      rw [abs_mul]
      calc |f p.2| * |g p.1 - g p.2| ≤ ‖f‖ * (ε / (2 * Bf)) :=
            mul_le_mul (f.abs_apply_le_norm p.2) hgp.le (abs_nonneg _) (norm_nonneg f)
        _ < Bf * (ε / (2 * Bf)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hBf.ne']
    exact (abs_add_le _ _).trans_lt (by linarith)
  map_bounded' := ⟨2 * (‖f‖ * ‖g‖), fun x y ↦ by
    rw [Real.dist_eq]
    have hx :=
      mul_le_mul (f.abs_apply_le_norm x) (g.abs_apply_le_norm x) (abs_nonneg _) (norm_nonneg f)
    have hy :=
      mul_le_mul (f.abs_apply_le_norm y) (g.abs_apply_le_norm y) (abs_nonneg _) (norm_nonneg f)
    have habs : |f x * g x - f y * g y| ≤ |f x| * |g x| + |f y| * |g y| := by
      simpa [abs_mul] using abs_sub (f x * g x) (f y * g y)
    linarith⟩
@[simp] private lemma mulUb_apply {X : Type*} [UniformSpace X]
    (f g : BoundedUniformContinuousFunction X) (x : X) : mulUb f g x = f x * g x := rfl
private lemma double_uniformPseudometric {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) :
    (fun x y ↦ 2 * Δ x y) ∈ uniformPseudometrics inferInstance := by
  refine ⟨⟨fun x ↦ by simp [hΔ.1.self], fun x y ↦ by simp [hΔ.1.comm],
    fun x y z ↦ by linarith [hΔ.1.triangle x y z]⟩, fun r hr ↦ ?_⟩
  filter_upwards [hΔ.2 (r / 2) (half_pos hr)] with p hp; linarith
private def spikeBumpFun {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) (z : X) :
    BoundedUniformContinuousFunction X where
  toFun y := max 0 (1 - Δ z y); uniformContinuous_toFun := by
    rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]
    intro ε hε; filter_upwards [hΔ.2 ε hε] with p hp; rw [Real.dist_eq]
    have h0 : |max 0 (1 - Δ z p.1) - max 0 (1 - Δ z p.2)| ≤ |(1 - Δ z p.1) - (1 - Δ z p.2)| := by
      simpa [max_comm] using abs_max_sub_max_le_abs (1 - Δ z p.1) (1 - Δ z p.2) 0
    have h1 : |max 0 (1 - Δ z p.1) - max 0 (1 - Δ z p.2)| ≤ |Δ z p.1 - Δ z p.2| := h0.trans_eq
      (by rw [show (1 - Δ z p.1) - (1 - Δ z p.2) = -(Δ z p.1 - Δ z p.2) by ring, abs_neg])
    exact h1.trans_lt ((hΔ.1.abs_sub_le_right p.1 p.2 z).trans_lt hp)
  map_bounded' := ⟨1, fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    have hx1 : max 0 (1 - Δ z x) ≤ 1 := max_le zero_le_one (by linarith [hΔ.1.nonneg z x])
    have hy1 : max 0 (1 - Δ z y) ≤ 1 := max_le zero_le_one (by linarith [hΔ.1.nonneg z y])
    constructor <;> linarith [le_max_left (0 : ℝ) (1 - Δ z x), le_max_left (0 : ℝ) (1 - Δ z y)]⟩
@[simp] private lemma spikeBumpFun_apply {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) (z y : X) :
    spikeBumpFun hΔ z y = max 0 (1 - Δ z y) := rfl
private def finsetBumpFun {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) (t : Finset X) :
    BoundedUniformContinuousFunction X :=
  if ht : t.Nonempty then t.sup' ht (fun z ↦ spikeBumpFun hΔ z) else 0
private lemma finsetBumpFun_apply_of_nonempty {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) {t : Finset X} (ht : t.Nonempty) (y : X) :
    finsetBumpFun hΔ t y = t.sup' ht (fun z ↦ spikeBumpFun hΔ z y) := by
  simp only [finsetBumpFun, ht, ↓reduceDIte]; refine le_antisymm ?_
    (Finset.sup'_le ht _ fun z hz ↦ Finset.le_sup' (fun w ↦ spikeBumpFun hΔ w) hz y)
  refine Finset.sup'_induction ht (fun z ↦ spikeBumpFun hΔ z)
    (p := fun g : BoundedUniformContinuousFunction X ↦
      g y ≤ t.sup' ht (fun z ↦ spikeBumpFun hΔ z y))
    (fun _ h₁ _ h₂ ↦ max_le h₁ h₂) (fun z hz ↦ Finset.le_sup' (fun w ↦ spikeBumpFun hΔ w y) hz)
private lemma finsetBumpFun_nonneg {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) (t : Finset X) :
    0 ≤ finsetBumpFun hΔ t := fun y ↦ by
  by_cases ht : t.Nonempty
  · obtain ⟨z, hz⟩ := ht; rw [finsetBumpFun_apply_of_nonempty hΔ ⟨z, hz⟩ y]
    exact (le_max_left 0 _).trans (Finset.le_sup' (fun w ↦ spikeBumpFun hΔ w y) hz)
  · simp [finsetBumpFun, ht]
private lemma finsetBumpFun_le_one {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) (t : Finset X) :
    finsetBumpFun hΔ t ≤ BoundedUniformContinuousFunction.one X := fun y ↦ by
  by_cases ht : t.Nonempty
  · rw [finsetBumpFun_apply_of_nonempty hΔ ht y]
    exact Finset.sup'_le ht _ fun z _ ↦ max_le (by change (0 : ℝ) ≤ 1; exact zero_le_one)
      (by change 1 - Δ z y ≤ 1; linarith [hΔ.1.nonneg z y])
  · simp [finsetBumpFun, ht]
private lemma finsetBumpFun_eq_one_of_mem {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) {t : Finset X} {z : X} (hz : z ∈ t) :
    finsetBumpFun hΔ t z = 1 := by
  apply le_antisymm (finsetBumpFun_le_one hΔ t z); rw [finsetBumpFun_apply_of_nonempty hΔ ⟨z, hz⟩ z]
  have hzz : spikeBumpFun hΔ z z = (BoundedUniformContinuousFunction.one X) z := by
    simp [hΔ.1.self z]
  rw [← hzz]; exact Finset.le_sup' (fun w ↦ spikeBumpFun hΔ w z) hz
private lemma exists_mem_lt_one_of_finsetBumpFun_pos {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) {t : Finset X} {y : X}
    (hpos : 0 < finsetBumpFun hΔ t y) : ∃ z ∈ t, Δ z y < 1 := by
  by_cases ht : t.Nonempty
  · rw [finsetBumpFun_apply_of_nonempty hΔ ht y, Finset.lt_sup'_iff] at hpos
    obtain ⟨z, hz, hz_pos⟩ := hpos
    simp only [spikeBumpFun_apply, lt_max_iff, lt_irrefl, false_or, sub_pos] at hz_pos
    exact ⟨z, hz, hz_pos⟩
  · simp [finsetBumpFun, ht] at hpos
private lemma finsetBumpFun_abs_sub_le {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) (t : Finset X) (x y : X) :
    |finsetBumpFun hΔ t x - finsetBumpFun hΔ t y| ≤ Δ x y := by
  by_cases ht : t.Nonempty
  · rw [finsetBumpFun_apply_of_nonempty hΔ ht x, finsetBumpFun_apply_of_nonempty hΔ ht y,
      abs_sub_le_iff]
    have step : ∀ a b : X,
        t.sup' ht (fun z ↦ spikeBumpFun hΔ z a) - t.sup' ht (fun z ↦ spikeBumpFun hΔ z b) ≤
          Δ a b := fun a b ↦ by
      rw [sub_le_iff_le_add]; refine Finset.sup'_le ht _ fun z hz ↦ ?_
      have hab0 : |max 0 (1 - Δ z a) - max 0 (1 - Δ z b)| ≤ |(1 - Δ z a) - (1 - Δ z b)| := by
        simpa [max_comm] using abs_max_sub_max_le_abs (1 - Δ z a) (1 - Δ z b) 0
      have hab : |max 0 (1 - Δ z a) - max 0 (1 - Δ z b)| ≤ Δ a b :=
        (hab0.trans_eq (by rw [show (1 - Δ z a) - (1 - Δ z b) = -(Δ z a - Δ z b) by ring,
          abs_neg])).trans (hΔ.1.abs_sub_le_right a b z)
      have hz_le : max 0 (1 - Δ z b) ≤ t.sup' ht (fun w ↦ spikeBumpFun hΔ w b) :=
        Finset.le_sup' (fun w ↦ spikeBumpFun hΔ w b) hz
      change max 0 (1 - Δ z a) ≤ Δ a b + t.sup' ht (fun w ↦ spikeBumpFun hΔ w b)
      linarith [(abs_le.1 hab).2]
    exact ⟨step x y, by rw [hΔ.1.comm x y]; exact step y x⟩
  · simp [finsetBumpFun, ht, hΔ.1.nonneg x y]
private lemma isUEB_finsetBump_mul {X : Type*} [UniformSpace X] {Δ : X → X → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics inferInstance) (ψ : BoundedUniformContinuousFunction X) :
    IsUEB X (Set.range fun t : Finset X ↦ mulUb (finsetBumpFun hΔ t) ψ) := by
  refine ⟨?_, isBounded_iff_forall_norm_le.2 ⟨‖ψ‖, ?_⟩⟩
  · rw [uniformEquicontinuous_real_iff']; intro ε hε
    let B : ℝ := ‖ψ‖ + 1; have hB : 0 < B := by positivity
    obtain ⟨U, hU, hUΔ⟩ := Filter.eventually_iff_exists_mem.1 (hΔ.2 (ε / (2 * B)) (by positivity))
    obtain ⟨V, hV, hVψ⟩ := Filter.eventually_iff_exists_mem.1
      ((Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff.1
        ψ.uniformContinuous_toFun (ε / 2) (half_pos hε))
    refine ⟨U ∩ V, Filter.inter_mem hU hV, fun {x y} hxy ⟨_, t, rfl⟩ ↦ ?_⟩
    have hpΔ := hUΔ _ hxy.1; have hpψ := hVψ _ hxy.2
    change dist (ψ x) (ψ y) < ε / 2 at hpψ; rw [Real.dist_eq] at hpψ ⊢; simp only [mulUb_apply]
    rw [show finsetBumpFun hΔ t x * ψ x - finsetBumpFun hΔ t y * ψ y =
      (finsetBumpFun hΔ t x - finsetBumpFun hΔ t y) * ψ x +
        finsetBumpFun hΔ t y * (ψ x - ψ y) by ring]
    have hb1 : ∀ z, |finsetBumpFun hΔ t z| ≤ 1 := fun z ↦ by
      rw [abs_of_nonneg (finsetBumpFun_nonneg hΔ t z)]; exact finsetBumpFun_le_one hΔ t z
    have h1 : |(finsetBumpFun hΔ t x - finsetBumpFun hΔ t y) * ψ x| < ε / 2 := by
      rw [abs_mul]
      calc |finsetBumpFun hΔ t x - finsetBumpFun hΔ t y| * |ψ x| ≤ (ε / (2 * B)) * ‖ψ‖ :=
            mul_le_mul ((finsetBumpFun_abs_sub_le hΔ t x y).trans hpΔ.le)
              (ψ.abs_apply_le_norm x) (abs_nonneg _) (by positivity)
        _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hB.ne']
    have h2 : |finsetBumpFun hΔ t y * (ψ x - ψ y)| < ε / 2 := by
      rw [abs_mul]; nlinarith [hb1 y, abs_nonneg (ψ x - ψ y)]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · rintro _ ⟨t, rfl⟩; rw [BoundedUniformContinuousFunction.norm_le (norm_nonneg ψ)]; intro x
    simp only [mulUb_apply, abs_mul]; have hb : |finsetBumpFun hΔ t x| ≤ 1 := by
      rw [abs_of_nonneg (finsetBumpFun_nonneg hΔ t x)]; exact finsetBumpFun_le_one hΔ t x
    exact (mul_le_mul hb (ψ.abs_apply_le_norm x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
private lemma exists_cutoff_mul_of_mem_uniformMeasureSet {X : Type*} [UniformSpace X]
    {m : UbDual X} (hm : m ∈ uniformMeasureSet X)
    {Δ : X → X → ℝ} (hΔ : Δ ∈ uniformPseudometrics inferInstance)
    (ψ : BoundedUniformContinuousFunction X) {η : ℝ} (hη : 0 < η) :
    ∃ t : Finset X, |m (mulUb (finsetBumpFun hΔ t) ψ) - m ψ| < η := by
  classical
  obtain ⟨μ, hμ_mol, hμ_approx⟩ := mem_uniformMeasureSet_iff_approx.1 hm
    ((isUEB_finsetBump_mul hΔ ψ).union (IsUEB.singleton ψ)) (by positivity : 0 < η / 2)
  change μ ∈ Submodule.span ℝ (Set.range (pointMass X)) at hμ_mol
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hμ_mol; obtain ⟨c, rfl⟩ := hμ_mol
  let t : Finset X := c.support
  have hμ_eq : (∑ x ∈ t, c x • pointMass X x) (mulUb (finsetBumpFun hΔ t) ψ) =
      (∑ x ∈ t, c x • pointMass X x) ψ := by
    simp only [sum_apply, smul_apply, smul_eq_mul, pointMass_apply, mulUb_apply]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [finsetBumpFun_eq_one_of_mem hΔ hx, one_mul]
  have hsum_eq : c.sum (fun x a ↦ a • pointMass X x) = ∑ x ∈ t, c x • pointMass X x := rfl
  rw [hsum_eq] at hμ_approx; refine ⟨t, ?_⟩; have h1 : |m (mulUb (finsetBumpFun hΔ t) ψ) -
      (∑ x ∈ t, c x • pointMass X x) (mulUb (finsetBumpFun hΔ t) ψ)| < η / 2 := by
    rw [← Real.dist_eq, dist_comm]; exact hμ_approx _ (Or.inl ⟨t, rfl⟩)
  have h2 : |(∑ x ∈ t, c x • pointMass X x) ψ - m ψ| < η / 2 := by
    rw [← Real.dist_eq]; exact hμ_approx ψ (Or.inr rfl)
  rw [← hμ_eq] at h2; exact (abs_sub_le _ _ _).trans_lt (by linarith)
private lemma list_sum_nonneg_ub {X : Type*} [UniformSpace X]
    (l : List (BoundedUniformContinuousFunction X)) (hl : ∀ f ∈ l, 0 ≤ f) : 0 ≤ l.sum := by
  induction l with
  | nil => exact le_rfl
  | cons f fs ih =>
    rw [List.sum_cons]
    exact add_nonneg (hl f (List.mem_cons_self ..)) (ih fun g hg ↦ hl g (List.mem_cons_of_mem _ hg))
private lemma list_sum_le_of_pairwise_disjoint {X : Type*} [UniformSpace X] {C : ℝ} (hC : 0 ≤ C)
    (l : List (BoundedUniformContinuousFunction X)) (h0 : ∀ f ∈ l, 0 ≤ f)
    (hbd : ∀ f ∈ l, ∀ y, f y ≤ C) (hdisj : l.Pairwise fun f₁ f₂ ↦ ∀ y, 0 < f₁ y → f₂ y = 0) :
    ∀ y, l.sum y ≤ C := fun y ↦ by
  induction l with
  | nil => exact hC
  | cons f fs ih =>
    rw [List.sum_cons, BoundedUniformContinuousFunction.add_apply]
    rcases List.pairwise_cons.1 hdisj with ⟨hf_fs, hfs_p⟩; by_cases hfy : 0 < f y
    · have hrest0 : fs.sum y = 0 := by
        clear ih hfs_p h0 hbd hdisj; induction fs with
        | nil => rfl
        | cons g gs ih' =>
          rw [List.sum_cons, BoundedUniformContinuousFunction.add_apply,
            hf_fs g (List.mem_cons_self ..) y hfy, zero_add]
          exact ih' fun g' hg' ↦ hf_fs g' (List.mem_cons_of_mem _ hg')
      rw [hrest0, add_zero]; exact hbd f (List.mem_cons_self ..) y
    · push Not at hfy; rw [le_antisymm hfy (h0 f (List.mem_cons_self ..) y), zero_add]
      exact ih (fun g hg ↦ h0 g (List.mem_cons_of_mem _ hg))
        (fun g hg ↦ hbd g (List.mem_cons_of_mem _ hg)) hfs_p
private lemma continuousWithinAt_posPart_zero_of_isUEB {X : Type*} [UniformSpace X]
    {m : UbDual X} (hm : m ∈ uniformMeasureSet X) {K : Set (BoundedUniformContinuousFunction X)}
    (hK : IsUEB X K) (hK_nonneg : ∀ h ∈ K, 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (δ : ℝ), 0 < δ ∧ ∀ h ∈ K, (∀ x ∈ s, |h x| < δ) → posPart m h < ε := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hK.2
  let oneF := BoundedUniformContinuousFunction.one X
  let C : ℝ := max 1 C₀; have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hKC : ∀ h ∈ K, ‖h‖ ≤ C := fun h hh ↦ (hC₀ h hh).trans (le_max_right 1 C₀)
  let StepData := Σ' (g : BoundedUniformContinuousFunction X) (t : Finset X) (Δ : X → X → ℝ),
    0 ≤ g ∧ (∀ y, g y ≤ C) ∧ ε / 8 < m g ∧ Δ ∈ uniformPseudometrics inferInstance ∧
    (∀ x y, Δ x y < 1 → ∀ h ∈ K, |h x - h y| < ε / (8 * C * (posPart m oneF + 1))) ∧
    (∀ y, 0 < g y → ∃ z ∈ t, Δ z y < 1 / 2)
  have hterm_le : ∀ (l : List StepData) (d : StepData), d ∈ l → ∀ y,
      (2 * C) * finsetBumpFun d.2.2.2.2.2.2.1 d.2.1 y ≤
        (l.map fun d' ↦ (2 * C) • finsetBumpFun d'.2.2.2.2.2.2.1 d'.2.1).sum y := fun l ↦ by
    induction l with
    | nil => intro _ hd; cases hd
    | cons d' ds ih =>
      intro d hd y; simp only [List.map_cons, List.sum_cons,
        BoundedUniformContinuousFunction.add_apply, BoundedUniformContinuousFunction.smul_apply]
      rcases List.mem_cons.1 hd with rfl | hmem
      · exact le_add_of_nonneg_right (list_sum_nonneg_ub _ (fun f hf ↦ by
          obtain ⟨d'', _, rfl⟩ := List.mem_map.1 hf
          exact fun z ↦ mul_nonneg (by positivity) (finsetBumpFun_nonneg _ _ z)) y)
      · linarith [ih d hmem y,
          mul_nonneg (by positivity : 0 ≤ 2 * C) (finsetBumpFun_nonneg d'.2.2.2.2.2.2.1 d'.2.1 y)]
  have hmem_foldr : ∀ (l : List StepData) (d : StepData),
      d ∈ l → ∀ z ∈ d.2.1, z ∈ l.foldr (fun d' acc ↦ d'.2.1 ∪ acc) ∅ := fun l ↦ by
    induction l with
    | nil => intro _ h; cases h
    | cons d' ds ih =>
      intro d h z hz; simp only [List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.1 h with rfl | hmem
      · exact Or.inl hz
      · exact Or.inr (ih d hmem z hz)
  have hbar_zero_of_all : ∀ (l : List StepData) (y : X),
      (∀ d ∈ l, finsetBumpFun d.2.2.2.2.2.2.1 d.2.1 y ≤ 0) →
      (l.map fun d ↦ (2 * C) • finsetBumpFun d.2.2.2.2.2.2.1 d.2.1).sum y = 0 := fun l y ↦ by
    induction l with
    | nil => intro _; rfl
    | cons d' ds ih =>
      intro hl; simp only [List.map_cons, List.sum_cons,
        BoundedUniformContinuousFunction.add_apply, BoundedUniformContinuousFunction.smul_apply]
      have h0 : finsetBumpFun d'.2.2.2.2.2.2.1 d'.2.1 y = 0 :=
        le_antisymm (hl d' (List.mem_cons_self ..)) (finsetBumpFun_nonneg _ _ y)
      rw [h0, mul_zero, zero_add]; exact ih fun d'' hd'' ↦ hl d'' (List.mem_cons_of_mem _ hd'')
  have build_step : ∀ (prev : List StepData), ∃ nxt : StepData,
      ∀ d ∈ prev, ∀ y, 0 < nxt.1 y → d.1 y = 0 := fun prev ↦ by
    let η_mod : ℝ := ε / (8 * C * (posPart m oneF + 1)); have hη_mod : 0 < η_mod := by
      have hp0 : (0 : ℝ) ≤ posPart m oneF := posPart_nonneg m _ (fun _ ↦ zero_le_one); positivity
    obtain ⟨W, hW, hWK⟩ := (uniformEquicontinuous_real_iff' _).1 hK.1 η_mod hη_mod
    obtain ⟨Δ, hΔ_up, -, hΔW⟩ :=
      exists_bounded_uniformPseudometric_of_mem_uniformity inferInstance hW
    let Δ' : X → X → ℝ := fun x y ↦ 2 * Δ x y
    have hΔ'_up : Δ' ∈ uniformPseudometrics inferInstance := double_uniformPseudometric hΔ_up
    let Δ'' : X → X → ℝ := fun x y ↦ 2 * Δ' x y
    have hΔ''_up : Δ'' ∈ uniformPseudometrics inferInstance := double_uniformPseudometric hΔ'_up
    have hΔ'_mod : ∀ x y, Δ' x y < 1 → ∀ h ∈ K, |h x - h y| < η_mod := fun x y hlt h hh ↦ by
      have hlt' : Δ x y < 1 / 2 := by change 2 * Δ x y < 1 at hlt; linarith
      simpa [Real.dist_eq] using hWK (hΔW hlt') ⟨h, hh⟩
    let barrier : BoundedUniformContinuousFunction X :=
      (prev.map fun d ↦ (2 * C) • finsetBumpFun d.2.2.2.2.2.2.1 d.2.1).sum
    let s : Finset X := prev.foldr (fun d acc ↦ d.2.1 ∪ acc) ∅
    obtain ⟨h, hhK, hhs, hh_pos⟩ := hnot s (min (1 / 2) η_mod) (lt_min (by norm_num) hη_mod)
    have h_split : h ≤ ((h - barrier) ⊔ 0) + (h ⊓ barrier) := fun y ↦ by
      change h y ≤ max (h y - barrier y) 0 + min (h y) (barrier y)
      rcases le_total (h y) (barrier y) with hle | hle
      · rw [max_eq_right (sub_nonpos.2 hle), min_eq_left hle, zero_add]
      · rw [max_eq_left (sub_nonneg.2 hle), min_eq_right hle]; linarith
    have hbar0_all : 0 ≤ barrier := list_sum_nonneg_ub _ fun f hf ↦ by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hf
      exact fun y ↦ mul_nonneg (by positivity) (finsetBumpFun_nonneg _ _ y)
    have h_min_le : h ⊓ barrier ≤ (2 * η_mod) • oneF := by
      intro y; change min (h y) (barrier y) ≤ 2 * η_mod * 1; rw [mul_one]
      by_cases hex : ∃ d ∈ prev, 0 < finsetBumpFun d.2.2.2.2.2.2.1 d.2.1 y
      · obtain ⟨d, hd_mem, hd_pos⟩ := hex
        obtain ⟨z, hzt, hzΔ⟩ := exists_mem_lt_one_of_finsetBumpFun_pos d.2.2.2.2.2.2.1 hd_pos
        have h1 : h z < η_mod :=
          (lt_of_abs_lt (hhs z (hmem_foldr prev d hd_mem z hzt))).trans_le (min_le_right _ _)
        have hhzy := d.2.2.2.2.2.2.2.1 z y hzΔ h hhK
        exact (min_le_left _ _).trans (by linarith [(abs_le.1 hhzy.le).1])
      · push Not at hex
        exact (min_le_right _ _).trans (by rw [hbar_zero_of_all prev y hex]; positivity)
    have hpos_mono : ∀ {f₁ f₂ : BoundedUniformContinuousFunction X}, 0 ≤ f₁ → f₁ ≤ f₂ →
        posPart m f₁ ≤ posPart m f₂ := fun {f₁ f₂} _ h12 ↦ by
      have h0 : (0 : ℝ) ≤ posPart m (f₂ - f₁) := posPart_nonneg m _ (sub_nonneg.2 h12)
      have hadd : posPart m f₂ = posPart m f₁ + posPart m (f₂ - f₁) := by
        rw [← map_add, add_sub_cancel]
      linarith
    have hsub_nonneg : 0 ≤ (h - barrier) ⊔ 0 := fun _ ↦ le_max_right _ _
    have hpos_min : posPart m (h ⊓ barrier) < ε / 4 := by
      have hle := (hpos_mono (fun y ↦ le_min (hK_nonneg h hhK y) (hbar0_all y)) h_min_le).trans_eq
        (map_smul (posPart m) (2 * η_mod) oneF)
      have hp0 : (0 : ℝ) ≤ posPart m oneF := posPart_nonneg m _ (fun _ ↦ zero_le_one)
      have hlt : (2 * η_mod) * posPart m oneF < ε / 4 := by
        dsimp [η_mod]; rw [← mul_div_assoc, div_mul_eq_mul_div,
          div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hP1 : posPart m oneF < C * (posPart m oneF + 1) := by nlinarith
        have hmul2 : 8 * posPart m oneF < 8 * (C * (posPart m oneF + 1)) := by linarith
        nlinarith [show 2 * ε * posPart m oneF * 4 = ε * (8 * posPart m oneF) by ring]
      exact hle.trans_lt hlt
    have hlt_sup : ε / 4 < sSup {r : ℝ | ∃ g, 0 ≤ g ∧ g ≤ (h - barrier) ⊔ 0 ∧ m g = r} := by
      have hpos_sub := (hpos_mono (hK_nonneg h hhK) h_split).trans_eq (map_add _ _ _)
      rw [← posPart_apply_nonneg m hsub_nonneg]; linarith
    obtain ⟨_, ⟨ψ, hψ0, hψ_le, rfl⟩, hmψ⟩ :=
      (lt_csSup_iff (posPartSet_bddAbove m ((h - barrier) ⊔ 0))
        (posPartSet_nonempty m hsub_nonneg)).1 hlt_sup
    obtain ⟨t, hcut⟩ :=
      exists_cutoff_mul_of_mem_uniformMeasureSet hm hΔ''_up ψ (by positivity : 0 < ε / 8)
    let g := mulUb (finsetBumpFun hΔ''_up t) ψ
    have hg0 : 0 ≤ g := fun y ↦ mul_nonneg (finsetBumpFun_nonneg hΔ''_up t y) (hψ0 y)
    have hg_le_sub : g ≤ (h - barrier) ⊔ 0 := fun y ↦
      (mul_le_mul_of_nonneg_right (finsetBumpFun_le_one hΔ''_up t y) (hψ0 y)).trans
        ((one_mul _).trans_le (hψ_le y))
    have hgC : ∀ y, g y ≤ C := fun y ↦ (hg_le_sub y).trans (max_le (by
      have hbar0y : 0 ≤ barrier y := hbar0_all y
      change h y - barrier y ≤ C; linarith [(h.apply_le_norm y).trans (hKC h hhK)]) hC_pos.le)
    have hg_supp : ∀ y, 0 < g y → ∃ z ∈ t, Δ' z y < 1 / 2 := fun y hgy ↦ by
      have hb_pos : 0 < finsetBumpFun hΔ''_up t y := by
        by_contra hle; push Not at hle
        have hb0 := le_antisymm hle (finsetBumpFun_nonneg hΔ''_up t y); simp [g, hb0] at hgy
      obtain ⟨z, hzt, hz_lt1⟩ := exists_mem_lt_one_of_finsetBumpFun_pos hΔ''_up hb_pos
      exact ⟨z, hzt, by dsimp [Δ''] at hz_lt1; linarith⟩
    refine ⟨⟨g, t, Δ', hg0, hgC, by linarith [(abs_le.1 hcut.le).1], hΔ'_up, hΔ'_mod, hg_supp⟩,
      fun d hd y hgy ↦ ?_⟩; have hbar_lt : barrier y < h y := by
      rcases lt_max_iff.1 (hgy.trans_le (hg_le_sub y) : 0 < max (h y - barrier y) 0) with h1 | h2
      · linarith
      · exact absurd h2 (lt_irrefl 0)
    have hd_term_le := hterm_le prev d hd y
    have hh_le_C : h y ≤ C := (h.apply_le_norm y).trans (hKC h hhK)
    have hb_lt_half : finsetBumpFun d.2.2.2.2.2.2.1 d.2.1 y < 1 / 2 := by nlinarith
    by_contra hdy_ne
    obtain ⟨z, hzt, hzΔ⟩ := d.2.2.2.2.2.2.2.2 y (lt_of_le_of_ne (d.2.2.2.1 y) (Ne.symm hdy_ne))
    have hsp_le : spikeBumpFun d.2.2.2.2.2.2.1 z y ≤ finsetBumpFun d.2.2.2.2.2.2.1 d.2.1 y := by
      rw [finsetBumpFun_apply_of_nonempty d.2.2.2.2.2.2.1 ⟨z, hzt⟩ y]
      exact Finset.le_sup' (fun w ↦ spikeBumpFun d.2.2.2.2.2.2.1 w y) hzt
    have hsp_gt : 1 / 2 < spikeBumpFun d.2.2.2.2.2.2.1 z y := by
      simp only [spikeBumpFun_apply, lt_max_iff]; right; linarith
    linarith
  choose next hnext using build_step
  let seq : ℕ → List StepData := Nat.rec [] (fun _ prev ↦ next prev :: prev)
  have hpairwise : ∀ n, (seq n).Pairwise fun d₁ d₂ ↦ ∀ y, 0 < d₁.1 y → d₂.1 y = 0 := fun n ↦ by
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih => exact List.Pairwise.cons (fun d hd y hgy ↦ hnext (seq n) d hd y hgy) ih
  have hlen : ∀ n, (seq n).length = n := fun n ↦ by
    induction n with | zero => rfl | succ n ih => simp [seq, ih]
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖m‖ * C) / (ε / 8))
  let S_N : BoundedUniformContinuousFunction X := ((seq N).map fun d ↦ d.1).sum
  have hSN_nonneg : 0 ≤ S_N := list_sum_nonneg_ub _ fun f hf ↦ by
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hf; exact d.2.2.2.1
  have hSN_le_C : ∀ y, S_N y ≤ C := list_sum_le_of_pairwise_disjoint hC_pos.le _
    (fun f hf ↦ by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hf; exact d.2.2.2.1)
    (fun f hf ↦ by obtain ⟨d, _, rfl⟩ := List.mem_map.1 hf; exact d.2.2.2.2.1)
    (List.Pairwise.map (fun d : StepData ↦ d.1) (fun _ _ h ↦ h) (hpairwise N))
  have hSN_norm : ‖S_N‖ ≤ C := (BoundedUniformContinuousFunction.norm_le hC_pos.le).2 fun y ↦ by
    rw [abs_of_nonneg (hSN_nonneg y)]; exact hSN_le_C y
  have hm_upper : m S_N ≤ ‖m‖ * C := (Real.le_norm_self _).trans ((m.le_opNorm S_N).trans
      (mul_le_mul_of_nonneg_left hSN_norm (norm_nonneg m)))
  have hN_pos : 0 < N := by
    by_contra h0; rw [not_lt, Nat.le_zero] at h0; subst h0; simp only [Nat.cast_zero] at hN
    linarith [div_nonneg (mul_nonneg (norm_nonneg m) hC_pos.le) (by positivity : 0 ≤ ε / 8)]
  have hm_lower : (N : ℝ) * (ε / 8) < m S_N := by
    have hgt : ∀ l : List StepData, (∀ d ∈ l, ε / 8 < m d.1) →
        (l.length : ℝ) * (ε / 8) ≤ m (l.map fun d ↦ d.1).sum := fun l hl ↦ by
      induction l with
      | nil => simp
      | cons d ds ih =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons,
          map_add]; linarith [(hl d (List.mem_cons_self ..)).le,
          ih fun d' hd' ↦ hl d' (List.mem_cons_of_mem _ hd')]
    cases hseq : seq N with
    | nil => have := hlen N; rw [hseq] at this; simp at this; omega
    | cons d ds =>
      have hN1 : (N : ℝ) = (ds.length : ℝ) + 1 := by
        have := hlen N; rw [hseq, List.length_cons] at this; exact_mod_cast this.symm
      dsimp only [S_N]; rw [hN1, hseq]; simp only [List.map_cons, List.sum_cons, map_add]
      linarith [d.2.2.2.2.2.1, hgt ds fun d' hd' ↦ d'.2.2.2.2.2.1]
  have hN_mul : ‖m‖ * C < (N : ℝ) * (ε / 8) := (div_lt_iff₀ (by positivity)).1 hN; linarith
private lemma continuousOn_posPart_isUEB {X : Type*} [UniformSpace X]
    {m : UbDual X} (hm : m ∈ uniformMeasureSet X)
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) :
    @ContinuousOn (BoundedUniformContinuousFunction X) ℝ (pointwiseUbTopology X) inferInstance
      (posPart m) H := by
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  intro f₀ hf₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨s₁, δ₁, hδ₁, hs₁⟩ := continuousWithinAt_posPart_zero_of_isUEB hm
    ((IsUEB.singleton 0).union (hH.posPart_sub_const f₀))
    (by rintro h (rfl | ⟨_, _, rfl⟩); exacts [le_rfl, fun _ ↦ le_max_right _ _])
    (by positivity : 0 < ε / 2)
  obtain ⟨s₂, δ₂, hδ₂, hs₂⟩ := continuousWithinAt_posPart_zero_of_isUEB hm
    ((IsUEB.singleton 0).union ((isUEB_neg hH).posPart_sub_const (-f₀)))
    (by rintro h (rfl | ⟨_, _, rfl⟩); exacts [le_rfl, fun _ ↦ le_max_right _ _])
    (by positivity : 0 < ε / 2)
  let U : Set (BoundedUniformContinuousFunction X) := (fun f (x : X) ↦ f x) ⁻¹'
      ((⋂ x ∈ s₁, {ψ : X → ℝ | |max (ψ x - f₀ x) 0| < δ₁}) ∩
       (⋂ x ∈ s₂, {ψ : X → ℝ | |max (-ψ x - -f₀ x) 0| < δ₂}))
  have hU_open : IsOpen U := (isEmbedding_coeFn_pointwiseUb X).continuous.isOpen_preimage _
    (IsOpen.inter
      (isOpen_biInter_finset fun x _ ↦
        isOpen_lt (((continuous_apply x).sub continuous_const).max continuous_const).abs
          continuous_const)
      (isOpen_biInter_finset fun x _ ↦
        isOpen_lt ((((continuous_apply x).neg).sub continuous_const).max continuous_const).abs
          continuous_const))
  rw [eventually_nhdsWithin_iff]; filter_upwards [hU_open.mem_nhds
    ⟨Set.mem_iInter₂.2 fun x _ ↦ by
       change |max (f₀ x - f₀ x) 0| < δ₁; rw [sub_self, max_self, abs_zero]; exact hδ₁,
     Set.mem_iInter₂.2 fun x _ ↦ by
       change |max (-f₀ x - -f₀ x) 0| < δ₂; rw [sub_self, max_self, abs_zero]; exact hδ₂⟩] with
    f hfU hfH; have hdecomp : f - f₀ = ((f - f₀) ⊔ 0) - (((-f) - (-f₀)) ⊔ 0) := by
    ext x; change f x - f₀ x = max (f x - f₀ x) 0 - max (-f x - -f₀ x) 0
    rcases le_total 0 (f x - f₀ x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub]; ring
  have hp1 := posPart_nonneg m ((f - f₀) ⊔ 0) (fun _ ↦ le_max_right _ _)
  have hp2 := posPart_nonneg m (((-f) - (-f₀)) ⊔ 0) (fun _ ↦ le_max_right _ _)
  have hlt1 := hs₁ _ (Set.mem_insert_of_mem _ ⟨f, hfH, rfl⟩) (Set.mem_iInter₂.1 hfU.1)
  have hlt2 := hs₂ _ (Set.mem_insert_of_mem _ ⟨-f, ⟨f, hfH, rfl⟩, rfl⟩) (Set.mem_iInter₂.1 hfU.2)
  rw [Real.dist_eq, ← map_sub, hdecomp, map_sub]
  have habs := abs_sub (posPart m ((f - f₀) ⊔ 0)) (posPart m (((-f) - (-f₀)) ⊔ 0))
  rw [abs_of_nonneg hp1, abs_of_nonneg hp2] at habs; linarith

/-- Pachl (2013), Theorem 6.17 (positive part): if $\mathfrak{m} \in \mathfrak{M}_u(X)$, then
$\mathfrak{m}^+ \in \mathfrak{M}_u(X)$. -/
theorem posPart_mem_uniformMeasureSet {X : Type*} [UniformSpace X] {m : UbDual X}
    (hm : m ∈ uniformMeasureSet X) : posPart m ∈ uniformMeasureSet X :=
  mem_uniformMeasureSet_of_continuousOn_isUEB fun _ hH ↦ continuousOn_posPart_isUEB hm hH

/-- Pachl (2013), Theorem 6.17 (negative part): if $\mathfrak{m} \in \mathfrak{M}_u(X)$, then
$\mathfrak{m}^- \in \mathfrak{M}_u(X)$. -/
theorem negPart_mem_uniformMeasureSet {X : Type*} [UniformSpace X] {m : UbDual X}
    (hm : m ∈ uniformMeasureSet X) : negPart m ∈ uniformMeasureSet X :=
  (uniformMeasureSubmodule X).sub_mem (posPart_mem_uniformMeasureSet hm) hm
end LatticeStability
/-! ### Pachl (2013), Proposition 6.6: Density of $\mathsf{Mol}(X)^+$ in $\mathfrak{M}_u(X)^+$ -/
section PositiveDensity

/-- Pachl (2013), Proposition 6.6 (uniform $\mathsf{UEB}$-approximation): every nonnegative
uniform measure $\mathfrak{m} \in \mathfrak{M}_u(X)^+$ is approximated uniformly on every
$\mathsf{UEB}(X)$ set by positive molecular measures $\mu \in \mathsf{Mol}(X)^+$. -/
theorem dense_positiveMolecularSet {X : Type*} [UniformSpace X] (m : PositiveUniformMeasure X)
    {H : Set (BoundedUniformContinuousFunction X)} (hH : IsUEB X H) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ positiveMolecularSet X, ∀ f ∈ H, dist (μ f) (m.1.1 f) < ε := by
  classical
  let _ : TopologicalSpace (BoundedUniformContinuousFunction X) := pointwiseUbTopology X
  by_cases hHne : H.Nonempty
  · let K := uebHull H
    have hK_zero : (0 : BoundedUniformContinuousFunction X) ∈ K := zero_mem_uebHull hH hHne
    have hK_cont : ContinuousOn m.1.1 K :=
      continuousOn_isUEB_pointwise m.1.2 (isUEB_uebHull hH hHne)
    obtain ⟨s, δ, hδ, hsmall⟩ :=
      exists_finset_lt_of_continuousWithinAt_zero m.1.1 (hK_cont 0 hK_zero) (half_pos hε)
    let Cone : Set ((s → ℝ) × ℝ) := {p : (s → ℝ) × ℝ | (∀ x : s, 0 ≤ p.1 x) ∧ p.2 = 0}
    have hCone_conv : Convex ℝ Cone := fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦
      ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp₁.1 x)) (mul_nonneg hb (hp₂.1 x)),
        by simp [hp₁.2, hp₂.2]⟩
    have hClosed := isClosed_add_cone_finset
      ((isCompact_uebHull_pointwise hH hHne).image_of_continuousOn
        ((continuous_pi fun x : s ↦
          continuous_eval_pointwiseUb X x.1).continuousOn.prodMk hK_cont))
    have hNotMem : ((0 : s → ℝ), ε) ∉ ((fun g : BoundedUniformContinuousFunction X ↦
        ((fun x : s ↦ g x.1), m.1.1 g)) '' K + Cone) := by
      rintro ⟨_, ⟨g, hgK, rfl⟩, v, hv, hEq⟩; have hgv : ∀ x : s, g x.1 = -v.1 x := fun x ↦ by
        have := congr_fun (Prod.mk.inj hEq).1 x; dsimp at this; linarith
      have hmg : m.1.1 g = ε := by
        have := (Prod.mk.inj hEq).2; dsimp at this; linarith [hv.2]
      have hg_decomp : g = (g ⊔ 0) - ((-g) ⊔ 0) := by
        ext x; change g x = max (g x) 0 - max (-g x) 0; rcases le_total 0 (g x) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
      have hgpos_s : ∀ x ∈ s, |(g ⊔ 0) x| < δ := fun x hx ↦ by
        have hle0 : g x ≤ 0 := by linarith [hgv ⟨x, hx⟩, hv.1 ⟨x, hx⟩]
        simpa [max_eq_right hle0] using hδ
      have hmgpos : m.1.1 (g ⊔ 0) < ε / 2 :=
        (le_abs_self _).trans_lt (hsmall (g ⊔ 0) (sup_zero_mem_uebHull hgK) hgpos_s)
      have hmgneg : 0 ≤ m.1.1 ((-g) ⊔ 0) := m.2 _ (fun _ ↦ le_max_right _ _)
      rw [hg_decomp, map_sub] at hmg; linarith
    obtain ⟨w, hw_nonneg, happrox⟩ := exists_molecular_approx_of_hahnBanach
      (convex_uebHull H) hK_zero hε hCone_conv ⟨fun _ ↦ le_rfl, rfl⟩
      (fun t ht v hv ↦ ⟨fun x ↦ mul_nonneg ht (hv.1 x), by simp [hv.2]⟩) hClosed hNotMem
    refine ⟨∑ x ∈ s, w x • pointMass X x, ⟨s, w, fun x hx ↦ ?_, rfl⟩,
      fun f hf ↦ happrox f (subset_uebHull hH hf)⟩
    refine hw_nonneg ⟨x, hx⟩ ⟨fun y ↦ ?_, rfl⟩; by_cases hy : y = ⟨x, hx⟩ <;> simp [hy]
  · rw [Set.not_nonempty_iff_eq_empty] at hHne; subst hHne
    exact ⟨0, ⟨∅, fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp⟩, by simp⟩

/-- Pachl (2013), Proposition 6.6: the positive cone $\mathfrak{M}_u(X)^+$ lies in the
$\mathsf{UEB}$-closure of $\mathsf{Mol}(X)^+$. -/
theorem subset_closure_positiveMolecularSet (X : Type*) [UniformSpace X] :
    {m : UbDual X | m ∈ uniformMeasureSet X ∧ 0 ≤ m} ⊆
      @closure (UbDual X) (uebTopologicalSpace X) (positiveMolecularSet X) := by
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X; rintro m ⟨hm_um, hm_nonneg⟩
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_ueb' m)]; rintro ⟨H, ε⟩ ⟨hH, hε⟩
  obtain ⟨μ, hμ_pos, hμ_approx⟩ := dense_positiveMolecularSet ⟨⟨m, hm_um⟩, hm_nonneg⟩ hH hε
  exact ⟨μ, hμ_pos, hμ_approx⟩
end PositiveDensity
/-! ### Pachl (2013), Proposition 6.13: Coincidence of weak and $\mathsf{UEB}$ topologies on
$\mathfrak{M}_u(X)^+$ -/
section PositiveConeEmbedding
private def telescopicPartition {X : Type*} [UniformSpace X]
    (φ : X → BoundedUniformContinuousFunction X) : List X →
      BoundedUniformContinuousFunction X × List (X × BoundedUniformContinuousFunction X)
  | [] => (0, [])
  | x :: xs =>
    let (acc, rest) := telescopicPartition φ xs; (acc ⊔ φ x, (x, (φ x - acc) ⊔ 0) :: rest)
private lemma telescopicPartition_spec {X : Type*} [UniformSpace X]
    {φ : X → BoundedUniformContinuousFunction X}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ BoundedUniformContinuousFunction.one X) :
    ∀ l : List X, let (acc, ψs) := telescopicPartition φ l
      0 ≤ acc ∧ acc ≤ BoundedUniformContinuousFunction.one X ∧
      (∀ x ∈ l, φ x ≤ acc) ∧ (ψs.map Prod.snd).sum = acc ∧ (∀ p ∈ ψs, 0 ≤ p.2 ∧ p.2 ≤ φ p.1)
  | [] => ⟨le_rfl, fun _ ↦ zero_le_one, (fun _ h ↦ by cases h), rfl, (fun _ h ↦ by cases h)⟩
  | x :: xs => by
    have ih := telescopicPartition_spec hφ0 hφ1 xs; dsimp only [telescopicPartition] at ih ⊢
    rcases ih with ⟨hacc0, hacc1, hacc_mem, hsum, hψs⟩
    refine ⟨fun y ↦ (hacc0 y).trans (le_max_left _ _), fun y ↦ max_le (hacc1 y) (hφ1 x y),
      fun z hz ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hmem
      · exact fun y ↦ le_max_right _ _
      · exact fun y ↦ (hacc_mem z hmem y).trans (le_max_left _ _)
    · simp only [List.map_cons, List.sum_cons, hsum]; ext y
      change max (φ x y - (telescopicPartition φ xs).1 y) 0 +
        (telescopicPartition φ xs).1 y = max ((telescopicPartition φ xs).1 y) (φ x y)
      rcases le_total ((telescopicPartition φ xs).1 y) (φ x y) with hle | hle
      · rw [max_eq_left (sub_nonneg.2 hle), max_eq_right hle, sub_add_cancel]
      · rw [max_eq_right (sub_nonpos.2 hle), max_eq_left hle, zero_add]
    · intro p hp; rcases List.mem_cons.1 hp with rfl | hmem
      · refine ⟨fun _ ↦ le_max_right _ _, fun y ↦ ?_⟩
        have h0 : 0 ≤ (telescopicPartition φ xs).1 y := hacc0 y
        change max (φ x y - (telescopicPartition φ xs).1 y) 0 ≤ φ x y
        exact max_le (by linarith) (hφ0 x y)
      · exact hψs p hmem

/-- Pachl (2013), Proposition 6.13 (inducing map): on the positive cone $\mathfrak{M}_u(X)^+$,
the $U_b(X)$-weak topology coincides with the $\mathsf{UEB}$ topology. -/
theorem isInducing_positiveUniformMeasure_weak_to_ueb (X : Type*) [UniformSpace X] :
    @IsInducing (PositiveUniformMeasure X) (PositiveUniformMeasure X)
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)))
      id := by
  classical
  let τ_weak : TopologicalSpace (PositiveUniformMeasure X) :=
    @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace X))
  let τ_ueb : TopologicalSpace (PositiveUniformMeasure X) :=
    @instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X))
  have hle : τ_ueb ≤ τ_weak :=
    induced_mono (induced_mono (uebTopologicalSpace_le_weakUbTopologicalSpace X))
  refine @IsInducing.mk _ _ τ_weak τ_ueb id ?_; rw [induced_id]; refine le_antisymm ?_ hle
  intro U hU; rw [@isOpen_iff_mem_nhds _ τ_weak]; intro m₀ hm₀U
  have hU_sub : U ∈ @nhds (PositiveUniformMeasure X) τ_ueb m₀ :=
    @IsOpen.mem_nhds _ τ_ueb m₀ U hU hm₀U
  have hτ_eq : τ_ueb = TopologicalSpace.induced (fun m : PositiveUniformMeasure X ↦ m.1.1)
      (uebTopologicalSpace X) := by
    dsimp [τ_ueb, instTopologicalSpaceSubtype]; rw [induced_compose]; rfl
  let _ : TopologicalSpace (UbDual X) := uebTopologicalSpace X
  rw [hτ_eq, nhds_induced, Filter.mem_comap] at hU_sub
  obtain ⟨V₂, hV₂, hV₂_sub⟩ := hU_sub
  obtain ⟨⟨H, ε⟩, ⟨hH, hε⟩, hball⟩ := (hasBasis_nhds_ueb' m₀.1.1).mem_iff.1 hV₂
  suffices hweak_nhds :
      {m : PositiveUniformMeasure X | ∀ f ∈ H, dist (m.1.1 f) (m₀.1.1 f) < ε} ∈
        @nhds _ τ_weak m₀ from
    Filter.mem_of_superset hweak_nhds fun m hm ↦ hV₂_sub (hball hm)
  by_cases hHne : H.Nonempty
  · obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hH.2
    let oneF := BoundedUniformContinuousFunction.one X
    let C : ℝ := max 1 C₀; have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left 1 C₀)
    have hHC : ∀ f ∈ H, ‖f‖ ≤ C := fun f hf ↦ (hC₀ f hf).trans (le_max_right 1 C₀)
    let η : ℝ := ε / (16 * C); have hη : 0 < η := by positivity
    let M : ℝ := m₀.1.1 oneF + η + 1
    have hM_pos : 0 < M := by
      have hm1 : (0 : ℝ) ≤ m₀.1.1 oneF := m₀.2 oneF (fun _ ↦ zero_le_one); positivity
    let η' : ℝ := ε / (8 * M); have hη' : 0 < η' := by positivity
    obtain ⟨W, hW, hWH⟩ := (uniformEquicontinuous_real_iff' _).1 hH.1 η' hη'
    obtain ⟨Δ, hΔ_up, -, hΔW⟩ :=
      exists_bounded_uniformPseudometric_of_mem_uniformity inferInstance hW
    let Δ' : X → X → ℝ := fun x y ↦ 2 * Δ x y
    have hΔ'_up : Δ' ∈ uniformPseudometrics inferInstance := double_uniformPseudometric hΔ_up
    let φ : X → BoundedUniformContinuousFunction X := fun x ↦ spikeBumpFun hΔ'_up x
    have hφ0 : ∀ x, 0 ≤ φ x := fun x y ↦ le_max_left _ _
    have hφ1 : ∀ x, φ x ≤ oneF := fun x y ↦
      max_le (by change (0 : ℝ) ≤ 1; exact zero_le_one)
        (by change 1 - Δ' x y ≤ 1; linarith [hΔ'_up.1.nonneg x y])
    have hH₁ : IsUEB X ((H ∪ {oneF}) ∪ Set.range fun t : Finset X ↦ finsetBumpFun hΔ'_up t) := by
      refine (hH.union IsUEB.singleton_one).union ?_
      have hmul := isUEB_finsetBump_mul hΔ'_up oneF
      have heq : (Set.range fun t : Finset X ↦ mulUb (finsetBumpFun hΔ'_up t) oneF) =
          Set.range fun t : Finset X ↦ finsetBumpFun hΔ'_up t := by
        ext g; simp only [Set.mem_range]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by ext x; have h := DFunLike.congr_fun ht x; simpa [oneF] using h⟩,
          fun ⟨t, ht⟩ ↦ ⟨t, by ext x; have h := DFunLike.congr_fun ht x; simpa [oneF] using h⟩⟩
      rwa [heq] at hmul
    obtain ⟨μ, hμ_pos, hμ_approx⟩ := dense_positiveMolecularSet m₀ hH₁ hη
    obtain ⟨s, w, -, rfl⟩ := hμ_pos; let part := telescopicPartition φ s.toList
    let acc := part.1; let ψs := part.2
    obtain ⟨hacc0, hacc1, hacc_mem, hsum_ψ, hψ_bounds⟩ := telescopicPartition_spec hφ0 hφ1 s.toList
    have hbump_le_acc : finsetBumpFun hΔ'_up s ≤ acc := fun y ↦ by
      simp only [finsetBumpFun]; split_ifs with hs
      · exact Finset.sup'_le hs _ (fun z hz ↦ hacc_mem z (Finset.mem_toList.2 hz)) y
      · exact hacc0 y
    let δ_w : ℝ := ε / (4 * C * ((ψs.length : ℝ) + 1)); have hδ_w : 0 < δ_w := by positivity
    let WeakSet : Set (PositiveUniformMeasure X) :=
      {m | dist (m.1.1 oneF) (m₀.1.1 oneF) < η ∧ dist (m.1.1 acc) (m₀.1.1 acc) < η ∧
          ∀ p ∈ ψs, dist (m.1.1 p.2) (m₀.1.1 p.2) < δ_w}
    have hWeak_open : @IsOpen _ τ_weak WeakSet := by
      let _ : TopologicalSpace (PositiveUniformMeasure X) := τ_weak
      change IsOpen WeakSet
      have hev_weak : ∀ g : BoundedUniformContinuousFunction X,
          Continuous (fun m : PositiveUniformMeasure X ↦ m.1.1 g) := fun g ↦ by
        let _ : TopologicalSpace (UbDual X) := weakUbTopologicalSpace X
        exact
          ((WeakDual.eval_continuous (𝕜 := ℝ) g).comp (isEmbedding_toWeakDual X).continuous).comp
            (continuous_subtype_val.comp continuous_subtype_val)
      dsimp only [WeakSet]; rw [Set.ofPred_and, Set.ofPred_and]
      refine IsOpen.inter (isOpen_lt ((hev_weak _).dist continuous_const) continuous_const)
        (IsOpen.inter (isOpen_lt ((hev_weak _).dist continuous_const) continuous_const) ?_)
      induction ψs with
      | nil => simp [isOpen_univ]
      | cons p ps ih =>
        have heq : {m : PositiveUniformMeasure X |
            ∀ q ∈ p :: ps, dist (m.1.1 q.2) (m₀.1.1 q.2) < δ_w} =
            {m | dist (m.1.1 p.2) (m₀.1.1 p.2) < δ_w} ∩
              {m | ∀ q ∈ ps, dist (m.1.1 q.2) (m₀.1.1 q.2) < δ_w} := by ext m; simp
        rw [heq]; exact (isOpen_lt ((hev_weak p.2).dist continuous_const) continuous_const).inter ih
    refine Filter.mem_of_superset
      (@IsOpen.mem_nhds _ τ_weak m₀ WeakSet hWeak_open
        ⟨by simp [hη], by simp [hη], fun _ _ ↦ by simp [hδ_w]⟩)
      fun m hmW f hfH ↦ ?_
    rcases hmW with ⟨hm1, hmacc, hmψ⟩; let rem := oneF - acc
    have hrem0 : 0 ≤ rem := fun y ↦ sub_nonneg.2 (hacc1 y)
    have hμ_bump : (∑ x ∈ s, w x • pointMass X x) (finsetBumpFun hΔ'_up s) =
        (∑ x ∈ s, w x • pointMass X x) oneF := by
      simp only [sum_apply, smul_apply, smul_eq_mul, pointMass_apply, oneF,
        BoundedUniformContinuousFunction.one_apply]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [finsetBumpFun_eq_one_of_mem hΔ'_up hx]
    have hm₀_rem : m₀.1.1 rem < 2 * η := by
      have h1 := hμ_approx _ (Or.inl (Or.inr rfl)); have h2 := hμ_approx _ (Or.inr ⟨s, rfl⟩)
      have h3 : m₀.1.1 (finsetBumpFun hΔ'_up s) ≤ m₀.1.1 acc := by
        have := m₀.2 (acc - finsetBumpFun hΔ'_up s) (sub_nonneg.2 hbump_le_acc)
        change (0 : ℝ) ≤ m₀.1.1 (acc - finsetBumpFun hΔ'_up s) at this
        rw [map_sub, sub_nonneg] at this; exact this
      have heq0 : m₀.1.1 rem = m₀.1.1 oneF - m₀.1.1 acc := map_sub m₀.1.1 _ _
      rw [hμ_bump, Real.dist_eq] at h2; rw [Real.dist_eq] at h1; dsimp only at h2
      linarith [(abs_lt.1 h1).1, (abs_lt.1 h2).2]
    have hm_rem : m.1.1 rem < 4 * η := by
      rw [Real.dist_eq] at hm1 hmacc; linarith [map_sub m.1.1 oneF acc, map_sub m₀.1.1 oneF acc,
        (abs_le.1 hm1.le).2, (abs_le.1 hmacc.le).1]
    have hm_one_le : m.1.1 oneF ≤ M := by rw [Real.dist_eq] at hm1; linarith [(abs_le.1 hm1.le).2]
    have hm₀_one_le : m₀.1.1 oneF ≤ M := by dsimp [M]; linarith
    let term1 := mulUb f rem; let term2 := (ψs.map fun p ↦
      mulUb (f - BoundedUniformContinuousFunction.const X (f p.1)) p.2).sum
    let term3 := (ψs.map fun p ↦ f p.1 • p.2).sum
    have hf_decomp : f = term1 + term2 + term3 := by
      ext y; have hlist_sum : ∀ l : List (X × BoundedUniformContinuousFunction X),
          (l.map fun p ↦ mulUb (f - BoundedUniformContinuousFunction.const X (f p.1)) p.2).sum y +
            (l.map fun p ↦ f p.1 • p.2).sum y = f y * (l.map Prod.snd).sum y := fun l ↦ by
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, BoundedUniformContinuousFunction.add_apply,
            mulUb_apply, BoundedUniformContinuousFunction.sub_apply,
            BoundedUniformContinuousFunction.const_apply,
            BoundedUniformContinuousFunction.smul_apply]
          linarith [show (f y - f p.1) * p.2 y + f p.1 * p.2 y = f y * p.2 y by ring]
      simp only [term1, term2, term3, BoundedUniformContinuousFunction.add_apply, mulUb_apply, rem,
        oneF, BoundedUniformContinuousFunction.sub_apply,
        BoundedUniformContinuousFunction.one_apply]
      have h23 := hlist_sum ψs; rw [hsum_ψ] at h23; linarith
    have hterm1_bd : ∀ y, |term1 y| ≤ (C • rem) y := fun y ↦ by
      simp only [term1, mulUb_apply, BoundedUniformContinuousFunction.smul_apply, abs_mul,
        abs_of_nonneg (hrem0 y)]
      exact mul_le_mul_of_nonneg_right ((f.abs_apply_le_norm y).trans (hHC f hfH)) (hrem0 y)
    have hterm1_m := (abs_eval_le_of_nonneg m.2 hterm1_bd).trans_eq (map_smul m.1.1 C rem)
    have hterm1_m₀ := (abs_eval_le_of_nonneg m₀.2 hterm1_bd).trans_eq (map_smul m₀.1.1 C rem)
    have hterm2_bd : ∀ y, |term2 y| ≤ (η' • acc) y := fun y ↦ by
      change |term2 y| ≤ η' * acc y; dsimp only [term2, acc, part]; rw [← hsum_ψ]
      have haux2 : ∀ l : List (X × BoundedUniformContinuousFunction X),
          (∀ p ∈ l, 0 ≤ p.2 ∧ p.2 ≤ φ p.1) →
          |(l.map fun p ↦
              mulUb (f - BoundedUniformContinuousFunction.const X (f p.1)) p.2).sum y| ≤
            η' * (l.map Prod.snd).sum y := by
        intro l; induction l with
        | nil => intro _; simp
        | cons p ps ih =>
          intro hall; simp only [List.map_cons, List.sum_cons,
            BoundedUniformContinuousFunction.add_apply, mulUb_apply,
            BoundedUniformContinuousFunction.sub_apply,
            BoundedUniformContinuousFunction.const_apply, mul_add]
          have hp_bd : |(f y - f p.1) * p.2 y| ≤ η' * p.2 y := by
            rw [abs_mul, abs_of_nonneg ((hall p (List.mem_cons_self ..)).1 y)]
            by_cases hpy : 0 < p.2 y
            · have hφ_pos := hpy.trans_le ((hall p (List.mem_cons_self ..)).2 y)
              have hΔ'_lt : Δ' p.1 y < 1 := by
                by_contra hge; push Not at hge
                have h0 : φ p.1 y = 0 := max_eq_left (by linarith); linarith
              have hfy : |f p.1 - f y| < η' := by
                have hlt' : Δ p.1 y < 1 / 2 := by change 2 * Δ p.1 y < 1 at hΔ'_lt; linarith
                simpa [Real.dist_eq] using hWH (hΔW hlt') ⟨f, hfH⟩
              rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_right hfy.le ((hall p (List.mem_cons_self ..)).1 y)
            · push Not at hpy; simp [le_antisymm hpy ((hall p (List.mem_cons_self ..)).1 y)]
          exact (abs_add_le _ _).trans
            (add_le_add hp_bd (ih fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)))
      exact haux2 ψs hψ_bounds
    have hacc_le_one : ∀ (n : PositiveUniformMeasure X), n.1.1 acc ≤ n.1.1 oneF := fun n ↦ by
      have := n.2 (oneF - acc) (fun y ↦ sub_nonneg.2 (hacc1 y))
      change (0 : ℝ) ≤ n.1.1 (oneF - acc) at this; rw [map_sub, sub_nonneg] at this; exact this
    have hterm2_m : |m.1.1 term2| ≤ η' * M := (abs_eval_le_of_nonneg m.2 hterm2_bd).trans
      ((map_smul m.1.1 η' acc).trans_le
        (mul_le_mul_of_nonneg_left ((hacc_le_one m).trans hm_one_le) hη'.le))
    have hterm2_m₀ : |m₀.1.1 term2| ≤ η' * M := (abs_eval_le_of_nonneg m₀.2 hterm2_bd).trans
      ((map_smul m₀.1.1 η' acc).trans_le
        (mul_le_mul_of_nonneg_left ((hacc_le_one m₀).trans hm₀_one_le) hη'.le))
    have hterm3 : |m.1.1 term3 - m₀.1.1 term3| ≤ C * (ψs.length : ℝ) * δ_w := by
      have haux : ∀ l : List (X × BoundedUniformContinuousFunction X),
          (∀ p ∈ l, dist (m.1.1 p.2) (m₀.1.1 p.2) < δ_w) →
          |m.1.1 (l.map fun p ↦ f p.1 • p.2).sum -
            m₀.1.1 (l.map fun p ↦ f p.1 • p.2).sum| ≤ C * (l.length : ℝ) * δ_w := by
        intro l; induction l with
        | nil => intro _; simp
        | cons p ps ih =>
          intro hl; simp only [List.map_cons, List.sum_cons, map_add, map_smul, smul_eq_mul,
            List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [show (f p.1 * m.1.1 p.2 + m.1.1 (ps.map fun q ↦ f q.1 • q.2).sum) -
              (f p.1 * m₀.1.1 p.2 + m₀.1.1 (ps.map fun q ↦ f q.1 • q.2).sum) =
              f p.1 * (m.1.1 p.2 - m₀.1.1 p.2) + (m.1.1 (ps.map fun q ↦ f q.1 • q.2).sum -
                  m₀.1.1 (ps.map fun q ↦ f q.1 • q.2).sum) by ring]
          have h1 : |f p.1 * (m.1.1 p.2 - m₀.1.1 p.2)| ≤ C * δ_w := by
            rw [abs_mul]; have hdist := hl p (List.mem_cons_self ..); rw [Real.dist_eq] at hdist
            exact mul_le_mul ((f.abs_apply_le_norm p.1).trans (hHC f hfH)) hdist.le
              (abs_nonneg _) hC_pos.le
          exact (abs_add_le _ _).trans
            (by linarith [(ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))])
      exact haux ψs hmψ
    have hb1 : C * m.1.1 rem < ε / 4 := by
      have := mul_lt_mul_of_pos_left hm_rem hC_pos; dsimp [η] at this
      linarith [show C * (4 * (ε / (16 * C))) = ε / 4 by field_simp [hC_pos.ne']; ring]
    have hb1₀ : C * m₀.1.1 rem < ε / 8 := by
      have := mul_lt_mul_of_pos_left hm₀_rem hC_pos; dsimp [η] at this
      linarith [show C * (2 * (ε / (16 * C))) = ε / 8 by field_simp [hC_pos.ne']; ring]
    have hb2 : η' * M = ε / 8 := by dsimp [η']; field_simp [hM_pos.ne']
    have hb3 : C * (ψs.length : ℝ) * δ_w < ε / 4 := by
      dsimp [δ_w]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    rw [Real.dist_eq, hf_decomp, map_add, map_add, map_add, map_add,
      show (m.1.1 term1 + m.1.1 term2 + m.1.1 term3) -
          (m₀.1.1 term1 + m₀.1.1 term2 + m₀.1.1 term3) =
        (m.1.1 term1 - m₀.1.1 term1) + (m.1.1 term2 - m₀.1.1 term2) +
          (m.1.1 term3 - m₀.1.1 term3) by ring]
    rw [smul_eq_mul] at hterm1_m hterm1_m₀
    have h1_diff := (abs_sub (m.1.1 term1) (m₀.1.1 term1)).trans_lt (by linarith : _ < 3 * ε / 8)
    have h2_diff := (abs_sub (m.1.1 term2) (m₀.1.1 term2)).trans (by linarith : _ ≤ ε / 4)
    linarith [abs_add_le (m.1.1 term1 - m₀.1.1 term1 + (m.1.1 term2 - m₀.1.1 term2))
      (m.1.1 term3 - m₀.1.1 term3), abs_add_le (m.1.1 term1 - m₀.1.1 term1)
      (m.1.1 term2 - m₀.1.1 term2), h1_diff, h2_diff, hterm3, hb3]
  · rw [Set.not_nonempty_iff_eq_empty] at hHne; subst hHne; simp

/-- Pachl (2013), Proposition 6.13: the identity map from $\mathfrak{M}_u(X)^+$ equipped with
the $U_b(X)$-weak topology to $\mathfrak{M}_u(X)^+$ equipped with the $\mathsf{UEB}$ topology
is a topological embedding. -/
theorem isEmbedding_positiveUniformMeasure_weak_to_ueb (X : Type*) [UniformSpace X] :
    @IsEmbedding (PositiveUniformMeasure X) (PositiveUniformMeasure X)
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace X)))
      (@instTopologicalSpaceSubtype _ _
        (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)))
      id :=
  @IsEmbedding.mk _ _
    (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (weakUbTopologicalSpace X)))
    (@instTopologicalSpaceSubtype _ _ (@instTopologicalSpaceSubtype _ _ (uebTopologicalSpace X)))
    id (isInducing_positiveUniformMeasure_weak_to_ueb X) Function.injective_id
end PositiveConeEmbedding
/-! ### Restriction criterion on $X_0 \vee X_1$ (`u₀ ⊓ u₁`) -/
section InfRestriction
private lemma finsetMinDistUb_abs_sub_le {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    {F : Finset S} (hF : F.Nonempty) (x y : S) :
    |F.inf' hF (fun a ↦ Δ x a) - F.inf' hF (fun a ↦ Δ y a)| ≤ Δ x y := by
  have step : ∀ u v : S, F.inf' hF (fun a ↦ Δ u a) - Δ u v ≤ F.inf' hF (fun a ↦ Δ v a) :=
    fun u v ↦ Finset.le_inf' hF (fun a ↦ Δ v a) fun a ha ↦ by
      linarith [Finset.inf'_le (fun a' ↦ Δ u a') ha, hΔ.triangle u v a]
  rw [abs_sub_le_iff]; exact ⟨by linarith [step x y], by rw [hΔ.comm x y]; linarith [step y x]⟩
private def finsetMinDistUb {S : Type*} {u : UniformSpace S} {Δ : S → S → ℝ}
    (hΔ : Δ ∈ @uniformPseudometrics S u) (hΔ1 : ∀ x y, Δ x y ≤ 1)
    {F : Finset S} (hF : F.Nonempty) : @BoundedUniformContinuousFunction S u where
  toFun x := F.inf' hF (fun a ↦ Δ x a); uniformContinuous_toFun := by
    rw [UniformContinuous, (Metric.uniformity_basis_dist (α := ℝ)).tendsto_right_iff]
    intro ε hε; filter_upwards [hΔ.2 ε hε] with p hp; rw [Real.dist_eq]
    exact (finsetMinDistUb_abs_sub_le hΔ.1 hF p.1 p.2).trans_lt hp
  map_bounded' := ⟨1, fun x y ↦ by
    rw [Real.dist_eq, abs_le]; obtain ⟨a₀, ha₀⟩ := hF
    have hx0 := Finset.le_inf' ⟨a₀, ha₀⟩ (fun a ↦ Δ x a) fun a _ ↦ hΔ.1.nonneg x a
    have hy0 := Finset.le_inf' ⟨a₀, ha₀⟩ (fun a ↦ Δ y a) fun a _ ↦ hΔ.1.nonneg y a
    constructor <;> linarith [(Finset.inf'_le (fun a ↦ Δ x a) ha₀).trans (hΔ1 x a₀),
      (Finset.inf'_le (fun a ↦ Δ y a) ha₀).trans (hΔ1 y a₀)]⟩
private lemma isUEB_finsetMinDistUb {S : Type*} {u : UniformSpace S} {Δ : S → S → ℝ}
    (hΔ : Δ ∈ @uniformPseudometrics S u) (hΔ1 : ∀ x y, Δ x y ≤ 1) :
    @IsUEB S u (insert 0 {g : @BoundedUniformContinuousFunction S u |
      ∃ (F : Finset S) (hF : F.Nonempty), g = finsetMinDistUb hΔ hΔ1 hF}) := by
  let Φ := {g : @BoundedUniformContinuousFunction S u |
    ∃ (F : Finset S) (hF : F.Nonempty), g = finsetMinDistUb hΔ hΔ1 hF}
  refine (@IsUEB.singleton S u 0).union ⟨(uniformEquicontinuous_real_iff' _).2 fun ε hε ↦ ?_,
    @isBounded_iff_forall_norm_le _ _ _ |>.2 ⟨1, by
      rintro _ ⟨F, ⟨a₀, ha₀⟩, rfl⟩
      rw [@BoundedUniformContinuousFunction.norm_le S u _ _ zero_le_one]
      intro x; have h0 := Finset.le_inf' ⟨a₀, ha₀⟩ (fun a ↦ Δ x a) fun a _ ↦ hΔ.1.nonneg x a
      change |F.inf' ⟨a₀, ha₀⟩ (fun a ↦ Δ x a)| ≤ 1; rw [abs_of_nonneg h0]
      exact (Finset.inf'_le (fun a ↦ Δ x a) ha₀).trans (hΔ1 x a₀)⟩⟩
  obtain ⟨U, hU, hUΔ⟩ := Filter.eventually_iff_exists_mem.1 (hΔ.2 ε hε)
  refine ⟨U, hU, fun hxy ⟨_, F, hF, rfl⟩ ↦ ?_⟩
  rw [Real.dist_eq]; exact (finsetMinDistUb_abs_sub_le hΔ.1 hF _ _).trans_lt (hUΔ _ hxy)

/-- If a nonnegative functional `n` on $U_b(X_0 \vee X_1)$ restricts to uniform measures on $X_0$
and $X_1$, then `n` is a uniform measure on $X_0 \vee X_1$. -/
theorem mem_uniformMeasureSet_inf_of_restrictions {S : Type*} {u₀ u₁ : UniformSpace S}
    {n : @UbDual S (u₀ ⊓ u₁)} (hn₀ : 0 ≤ n)
    (hm₀ : @ubDualMap S S (u₀ ⊓ u₁) u₀ id (Filter.tendsto_id'.2 inf_le_left) n ∈
      @uniformMeasureSet S u₀)
    (hm₁ : @ubDualMap S S (u₀ ⊓ u₁) u₁ id (Filter.tendsto_id'.2 inf_le_right) n ∈
      @uniformMeasureSet S u₁) : n ∈ @uniformMeasureSet S (u₀ ⊓ u₁) := by
  classical
  let u := u₀ ⊓ u₁
  let _ : TopologicalSpace (@BoundedUniformContinuousFunction S u) := @pointwiseUbTopology S u
  refine @mem_uniformMeasureSet_of_continuousOn_isUEB S u n fun H hH f₀ hf₀ ↦ ?_
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let K := insert (0 : @BoundedUniformContinuousFunction S u) ((fun f ↦ |f - f₀|) '' H)
  have hK : @IsUEB S u K := by
    dsimp only [K]; rw [Set.insert_eq]
    exact (@IsUEB.singleton S u 0).union ((@IsUEB.abs S u _ (isUEB_sub_const hH f₀)).subset
      (by rintro _ ⟨f, hf, rfl⟩; exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩))
  suffices hzero : ∃ (s : Finset S) (δ : ℝ), 0 < δ ∧ ∀ h ∈ K, (∀ x ∈ s, |h x| < δ) → n h < ε by
    obtain ⟨s, δ, hδ, hsδ⟩ := hzero
    let U : Set (@BoundedUniformContinuousFunction S u) := ⋂ x ∈ s, {f | |(f - f₀) x| < δ}
    have hU_open : IsOpen U := isOpen_biInter_finset fun x _ ↦
      isOpen_lt ((@continuous_eval_pointwiseUb S u x).sub continuous_const).abs continuous_const
    have hf₀U : f₀ ∈ U := Set.mem_iInter₂.2 fun x _ ↦ by
      simpa [BoundedUniformContinuousFunction.zero_apply] using hδ
    rw [eventually_nhdsWithin_iff]; filter_upwards [hU_open.mem_nhds hf₀U] with f hfU hfH
    have habs_n : |n f - n f₀| ≤ n |f - f₀| :=
      map_sub n f f₀ ▸ abs_eval_le_of_nonneg hn₀ fun _ ↦ le_rfl
    rw [Real.dist_eq]; exact habs_n.trans_lt (hsδ _ (Set.mem_insert_of_mem _ ⟨f, hfH, rfl⟩)
      fun x hx ↦ by change |(|f x - f₀ x|)| < δ; rw [abs_abs]; exact Set.mem_iInter₂.1 hfU x hx)
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS; obtain ⟨C₀, hC₀⟩ := @isBounded_iff_forall_norm_le _ _ K |>.1 hK.2
    let oneF := @BoundedUniformContinuousFunction.one S u
    have hn1 : (0 : ℝ) ≤ n oneF := hn₀ oneF (fun _ ↦ zero_le_one)
    let C : ℝ := max 1 C₀; have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left 1 C₀)
    have hKC : ∀ h ∈ K, ‖h‖ ≤ C := fun h hh ↦ (hC₀ h hh).trans (le_max_right 1 C₀)
    let ε' : ℝ := ε / (4 * (n oneF + 1)); have hε' : 0 < ε' := by positivity
    obtain ⟨W, hW, hWK⟩ := (uniformEquicontinuous_real_iff' _).1 hK.1 ε' hε'
    obtain ⟨W₀, hW₀, W₁, hW₁, hW_eq⟩ := Filter.mem_inf_iff.1 ((@inf_uniformity S u₀ u₁).symm ▸ hW)
    obtain ⟨Δ₀, hΔ₀, hΔ₀1, hΔ₀W⟩ := exists_bounded_uniformPseudometric_of_mem_uniformity u₀ hW₀
    obtain ⟨Δ₁, hΔ₁, hΔ₁1, hΔ₁W⟩ := exists_bounded_uniformPseudometric_of_mem_uniformity u₁ hW₁
    let hi₀ := Filter.tendsto_id'.2 (inf_le_left : u₀ ⊓ u₁ ≤ u₀)
    let hi₁ := Filter.tendsto_id'.2 (inf_le_right : u₀ ⊓ u₁ ≤ u₁)
    let m₀ := @ubDualMap S S u u₀ id hi₀ n; let m₁ := @ubDualMap S S u u₁ id hi₁ n
    let η_C : ℝ := ε / (16 * C); have hη_C : 0 < η_C := by positivity
    have get_finset : ∀ {u' : UniformSpace S} {m' : @UbDual S u'} {Δ' : S → S → ℝ}
        (hΔ' : Δ' ∈ @uniformPseudometrics S u') (hΔ'1 : ∀ x y, Δ' x y ≤ 1),
        m' ∈ @uniformMeasureSet S u' →
        ∃ (F : Finset S) (hF : F.Nonempty), |m' (finsetMinDistUb hΔ' hΔ'1 hF)| < η_C := by
      intro u' m' Δ' hΔ' hΔ'1 hm'; let Φ' := insert (0 : @BoundedUniformContinuousFunction S u')
        {g | ∃ (F : Finset S) (hF : F.Nonempty), g = finsetMinDistUb hΔ' hΔ'1 hF}
      obtain ⟨s', δ', hδ', hsδ'⟩ := @exists_finset_lt_of_continuousWithinAt_zero S u' m' Φ'
        (@continuousOn_isUEB_pointwise S u' m' hm' Φ' (isUEB_finsetMinDistUb hΔ' hΔ'1)
          0 (Set.mem_insert 0 _)) η_C hη_C
      refine ⟨insert x₀ s', ⟨x₀, Finset.mem_insert_self _ _⟩,
        hsδ' _ (Set.mem_insert_of_mem _ ⟨insert x₀ s', ⟨x₀, Finset.mem_insert_self _ _⟩, rfl⟩)
          fun x hx ↦ ?_⟩
      have h0 : finsetMinDistUb hΔ' hΔ'1 ⟨x₀, Finset.mem_insert_self _ _⟩ x = 0 :=
        le_antisymm ((Finset.inf'_le (fun a ↦ Δ' x a) (Finset.mem_insert_of_mem hx)).trans
          (by simp [hΔ'.1.self x])) (Finset.le_inf' ⟨x₀, Finset.mem_insert_self _ _⟩
          (fun a ↦ Δ' x a) fun a _ ↦ hΔ'.1.nonneg x a)
      simpa [h0] using hδ'
    obtain ⟨F₀, hF₀, hm₀_lt⟩ := get_finset hΔ₀ hΔ₀1 hm₀
    obtain ⟨F₁, hF₁, hm₁_lt⟩ := get_finset hΔ₁ hΔ₁1 hm₁
    let g₀ := finsetMinDistUb hΔ₀ hΔ₀1 hF₀; let g₁ := finsetMinDistUb hΔ₁ hΔ₁1 hF₁
    have hg₀_nonneg : ∀ y, 0 ≤ g₀ y := fun y ↦ Finset.le_inf' hF₀ _ fun _ _ ↦ hΔ₀.1.nonneg y _
    have hg₁_nonneg : ∀ y, 0 ≤ g₁ y := fun y ↦ Finset.le_inf' hF₁ _ fun _ _ ↦ hΔ₁.1.nonneg y _
    let hasWit : S × S → Prop := fun p ↦ ∃ z : S, Δ₀ z p.1 < 1 / 4 ∧ Δ₁ z p.2 < 1 / 4
    let pickWit : S × S → S := fun p ↦ if h : hasWit p then Classical.choose h else x₀
    let s : Finset S := ((F₀ ×ˢ F₁).filter hasWit).image pickWit
    refine ⟨s, ε', hε', fun h hhK hhs ↦ ?_⟩
    have h_ptwise : ∀ x : S, h x ≤ 2 * ε' + 4 * C * g₀ x + 4 * C * g₁ x := fun x ↦ by
      by_cases hboth : g₀ x < 1 / 4 ∧ g₁ x < 1 / 4
      · obtain ⟨a₀, ha₀F, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hF₀ (fun a ↦ Δ₀ x a)
        obtain ⟨a₁, ha₁F, ha₁_eq⟩ := Finset.exists_mem_eq_inf' hF₁ (fun a ↦ Δ₁ x a)
        have hwit : hasWit (a₀, a₁) := ⟨x, ha₀_eq ▸ hboth.1, ha₁_eq ▸ hboth.2⟩
        let z := pickWit (a₀, a₁)
        have hz_mem : z ∈ s := Finset.mem_image.2
          ⟨(a₀, a₁), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha₀F, ha₁F⟩, hwit⟩, rfl⟩
        have hz_spec : Δ₀ z a₀ < 1 / 4 ∧ Δ₁ z a₁ < 1 / 4 := by
          simp only [z, pickWit, hwit, ↓reduceDIte]; exact Classical.choose_spec hwit
        have hΔ₀_xz : Δ₀ x z < 1 / 2 :=
          lt_of_le_of_lt ((hΔ₀.1.triangle x a₀ z).trans_eq (by rw [hΔ₀.1.comm a₀ z]))
            (by linarith [(ha₀_eq ▸ hboth.1 : Δ₀ x a₀ < 1 / 4), hz_spec.1])
        have hΔ₁_xz : Δ₁ x z < 1 / 2 :=
          lt_of_le_of_lt ((hΔ₁.1.triangle x a₁ z).trans_eq (by rw [hΔ₁.1.comm a₁ z]))
            (by linarith [(ha₁_eq ▸ hboth.2 : Δ₁ x a₁ < 1 / 4), hz_spec.2])
        have hxzW : (x, z) ∈ W := by rw [hW_eq]; exact ⟨hΔ₀W hΔ₀_xz, hΔ₁W hΔ₁_xz⟩
        linarith [(abs_le.1 (by simpa [Real.dist_eq] using hWK hxzW ⟨h, hhK⟩ :
            |h x - h z| < ε').le).2, (abs_le.1 (hhs z hz_mem).le).2,
          mul_nonneg (by positivity : 0 ≤ 4 * C) (hg₀_nonneg x),
          mul_nonneg (by positivity : 0 ≤ 4 * C) (hg₁_nonneg x)]
      · rw [not_and_or, not_lt, not_lt] at hboth
        have hhC : h x ≤ C := (h.apply_le_norm x).trans (hKC h hhK)
        rcases hboth with h0_ge | h1_ge <;> nlinarith [hg₀_nonneg x, hg₁_nonneg x]
    have hn_le : n h ≤ n ((2 * ε') • oneF +
        (4 * C) • (@BoundedUniformContinuousFunction.precomp S u S u₀ id hi₀ g₀) +
        (4 * C) • (@BoundedUniformContinuousFunction.precomp S u S u₁ id hi₁ g₁)) :=
      sub_nonneg.1 (map_sub n _ h ▸ hn₀ _ (sub_nonneg.2 fun x ↦ by
        have := h_ptwise x; change h x ≤ 2 * ε' * 1 + 4 * C * g₀ x + 4 * C * g₁ x; linarith))
    simp only [map_add, map_smul, smul_eq_mul] at hn_le
    change n h ≤ 2 * ε' * n oneF + 4 * C * m₀ g₀ + 4 * C * m₁ g₁ at hn_le
    rw [abs_of_nonneg (@ubDualMap_nonneg S S u u₀ id hi₀ n hn₀ g₀ hg₀_nonneg)] at hm₀_lt
    rw [abs_of_nonneg (@ubDualMap_nonneg S S u u₁ id hi₁ n hn₀ g₁ hg₁_nonneg)] at hm₁_lt
    have hb_one : 2 * ε' * n oneF < ε / 2 := by
      dsimp [ε']; rw [← mul_div_assoc, div_mul_eq_mul_div,
        div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h4C : 4 * C * η_C = ε / 4 := by dsimp [η_C]; field_simp [hC_pos.ne']; ring
    linarith [mul_lt_mul_of_pos_left hm₀_lt (by positivity : 0 < 4 * C),
      mul_lt_mul_of_pos_left hm₁_lt (by positivity : 0 < 4 * C)]
  · rw [not_nonempty_iff] at hS; refine ⟨∅, 1, zero_lt_one, fun h _ _ ↦ ?_⟩
    rw [@BoundedUniformContinuousFunction.ext S u h 0 fun x ↦ IsEmpty.elim hS x, map_zero]
    exact hε
end InfRestriction
end Papers.arxiv_2207_01956
