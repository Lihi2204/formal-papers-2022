module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, Michael Levin, Jeremy Siegert,
   "Mardesic factorization theorem for asymptotic dimension", arXiv:2203.03274,
   https://arxiv.org/abs/2203.03274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.EuclideanDimension
public import PaperLib.Topology.MetricSpace.UrysohnSpace.Basic
public import Papers.arxiv_2203_03274.Factorization

/-!
# Universal Metric Space for Separable Spaces of Bounded Asymptotic Dimension (`arXiv:2203.03274v1`)

This module formalizes Section 3 and Theorem 1.2 of Jerzy Dydak, Michael
Levin, and Jeremy Siegert, *Mardesic factorization theorem for asymptotic dimension*
(`arXiv:2203.03274v1`), under standard Lean axioms:

1. **Point-separating pointed witnessing subspaces (`exists_pointed_separatesPoints_witness`)**:
   replacing a pointed space `(X, b)` with `asdim X ≤ n` by a coarsely equivalent pointed subspace
   admitting a witnessing sequence that respects the basepoint and separates all points.
2. **Wedge sum and amalgamated covers (`Wedge`, `wedgeIncl`, `wedgeCovers`)**:
   for a family `(X α, b α)` equipped with basepoint-respecting, point-separating witnessing
   sequences `ℱ α`, the wedge sum $X = \bigvee_\alpha X^\alpha$ with basepoint `none` and
   amalgamated covers $\mathcal{F}_{ij}$ obtained by taking the union of the basepoint cells.
3. **Proposition 3.1**:
   - `wedge_definesAsymptoticDimLE` & `wedge_separatesPoints` (Proposition 3.1(i)):
     $\mathcal{F}$ defines $\mathrm{asdim} \le n$ and separates points on $X$, so
     $\mathrm{asdim}(X, d_{\mathcal{F}}) \le n$.
   - `wedge_isCoarseEmbedding` (Proposition 3.1(ii)): each $(X^\alpha, d^\alpha)$ coarsely embeds
     into $(X, d_{\mathcal{F}})$.
   - `wedge_to_coarselyContinuous` (Proposition 3.1(iii)): any map $f : X \to Y$ restricting to an
     isometry on each $(X^\alpha, d_{\mathcal{F}})$ is coarsely continuous.
4. **Theorem 1.2 (, Bell–Nagórko universal space)**:
   - `universal_separable_asymptoticDim_space`: for every $n : \mathbb{N}$ (and every universe `u`),
     there exists a separable metric space $Z$ with $\mathrm{asdim}(Z) = n$ that contains a
     coarsely equivalent copy of every separable metric space $M$ with $\mathrm{asdim}(M) \le n$.
-/

@[expose] public section

namespace Papers.arxiv_2203_03274

open Set
open scoped Cardinal

universe u v

section PointedSeparatingSubspace

/-- Every pointed metric space `(X, b)` with `asdim X ≤ n` admits a pointed subspace `Z ⊆ X`
(`b ∈ Z`), coarsely equivalent to `X` via `Subtype.val : Z → X`, together with a sequence of covers
`(ℱ', R, r)` on `Z` witnessing `asdim ≤ n`, respecting `⟨b, hbZ⟩`, and separating all points of
`Z`. -/
theorem exists_pointed_separatesPoints_witness {X : Type u} [MetricSpace X] {n : ℕ}
    (hX : HasAsdimLE n X) (b : X) :
    ∃ (Z : Set X) (hbZ : b ∈ Z) (ℱ' : ℕ → Fin (n + 1) → Set (Set Z)) (R r : ℕ → ℝ),
      IsCoarseEquiv (Subtype.val : Z → X) ∧
      WitnessesAsymptoticDimLE n ℱ' R r ∧
      RespectsBasepoint ℱ' r ⟨b, hbZ⟩ ∧
      SeparatesPoints ℱ' Set.univ := by
  classical
  obtain ⟨ℱ, R, r, hW, hBase⟩ :=
    exists_witnessing_sequence_pointed (hasAsdimLE_iff_hasAsymptoticDimLE.mp hX) b
  obtain ⟨Z, ⟨hbZ, hZ_sep⟩, hZ_max⟩ :=
      zorn_subset {S : Set X | b ∈ S ∧ SeparatesPoints ℱ S} fun C hC hchain ↦ by
    refine ⟨insert b (⋃₀ C), ⟨mem_insert b _, fun x hx y hy hxy ↦ ?_⟩,
      fun S hSC ↦ (subset_sUnion_of_mem hSC).trans (subset_insert b _)⟩
    rcases mem_insert_iff.mp hx with rfl | hxU
    · rcases mem_insert_iff.mp hy with rfl | hyU
      · exact (hxy rfl).elim
      · rcases mem_sUnion.mp hyU with ⟨S, hSC, hyS⟩
        exact (hC hSC).2 x (hC hSC).1 y hyS hxy
    · rcases mem_sUnion.mp hxU with ⟨S₁, hS₁C, hxS₁⟩
      rcases mem_insert_iff.mp hy with rfl | hyU
      · exact (hC hS₁C).2 x hxS₁ y (hC hS₁C).1 hxy
      · rcases mem_sUnion.mp hyU with ⟨S₂, hS₂C, hyS₂⟩
        rcases hchain.total hS₁C hS₂C with h12 | h21
        · exact (hC hS₂C).2 x (h12 hxS₁) y hyS₂ hxy
        · exact (hC hS₁C).2 x hxS₁ y (h21 hyS₂) hxy
  have hZ_dense : ∀ x : X, ∃ z ∈ Z, dist x z ≤ R 0 := by
    intro x
    by_cases hxZ : x ∈ Z
    · exact ⟨x, hxZ, by simp [(hW.R_pos 0).le]⟩
    · have hnot : ¬ (b ∈ insert x Z ∧ SeparatesPoints ℱ (insert x Z)) := by
        intro hmem
        have hsub := hZ_max hmem (subset_insert x Z)
        exact hxZ (hsub (mem_insert x Z))
      have hnot_sep : ¬ SeparatesPoints ℱ (insert x Z) := fun hsep ↦ hnot ⟨Or.inr hbZ, hsep⟩
      rw [separatesPoints_def] at hnot_sep
      push Not at hnot_sep
      rcases hnot_sep with ⟨u, hu, v, hv, huv, hnot_uv⟩
      rw [separates_iff, disjoint_singleton_right] at hnot_uv
      have hv_star : v ∈ starSet {u} (⋃ j, ℱ 0 j) := not_not.mp hnot_uv
      have hdist_uv : ∀ {p q : X}, q ∈ starSet {p} (⋃ j, ℱ 0 j) → dist p q ≤ R 0 := by
        intro p q hq
        rcases mem_starSet_singleton_iff.mp hq with rfl | ⟨F, hF, hpF, hqF⟩
        · simp [(hW.R_pos 0).le]
        · rcases mem_iUnion.mp hF with ⟨j, hFj⟩
          exact (Metric.isBoundedCover_def _ _).mp (hW.isBoundedCover 0 j) F hFj p hpF q hqF
      rcases mem_insert_iff.mp hu with rfl | huZ
      · rcases mem_insert_iff.mp hv with rfl | hvZ
        · exact (huv rfl).elim
        · exact ⟨v, hvZ, hdist_uv hv_star⟩
      · rcases mem_insert_iff.mp hv with rfl | hvZ
        · exact ⟨u, huZ, by rw [dist_comm]; exact hdist_uv hv_star⟩
        · exact (hnot_uv (disjoint_singleton_right.mp
            (separates_iff.mp (hZ_sep u huZ v hvZ huv)))).elim
  choose z_of hz_of_mem hz_of_dist using hZ_dense
  let proj : X → Z := fun x ↦ ⟨z_of x, hz_of_mem x⟩
  have hval_cont : IsCoarselyContinuous (Subtype.val : Z → X) := by
    rw [isCoarselyContinuous_def]
    intro D hD 𝒰 _ h𝒰
    refine ⟨D, hD, ?_⟩
    rw [Metric.isBoundedCover_def] at h𝒰 ⊢
    rintro _ ⟨U, hU, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
    exact h𝒰 U hU a ha c hc
  have hproj_cont : IsCoarselyContinuous proj := by
    rw [isCoarselyContinuous_def]
    intro D hD 𝒰 _ h𝒰
    refine ⟨D + 2 * R 0, by linarith [hW.R_pos 0], ?_⟩
    rw [Metric.isBoundedCover_def] at h𝒰 ⊢
    rintro _ ⟨U, hU, rfl⟩ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rw [Subtype.dist_eq]
    have h1 : dist (z_of x₁) x₁ ≤ R 0 := by rw [dist_comm]; exact hz_of_dist x₁
    have h12 : dist x₁ x₂ ≤ D := h𝒰 U hU x₁ hx₁ x₂ hx₂
    have h2 : dist x₂ (z_of x₂) ≤ R 0 := hz_of_dist x₂
    have htri := dist_triangle4 (z_of x₁) x₁ x₂ (z_of x₂)
    linarith
  have heq_val : IsCoarseEquiv (Subtype.val : Z → X) := by
    refine ⟨hval_cont, proj, hproj_cont,
      ⟨R 0 + 1, by linarith [hW.R_pos 0], fun z ↦ ?_⟩,
      ⟨R 0 + 1, by linarith [hW.R_pos 0], fun x ↦ ?_⟩⟩
    · rw [Function.comp_apply, id_eq, Subtype.dist_eq]
      have hd : dist (z_of z.1) z.1 ≤ R 0 := by rw [dist_comm]; exact hz_of_dist z.1
      linarith
    · rw [Function.comp_apply, id_eq]
      have hd : dist (z_of x) x ≤ R 0 := by rw [dist_comm]; exact hz_of_dist x
      linarith
  let ℱ' : ℕ → Fin (n + 1) → Set (Set Z) := fun i j ↦ (Set.preimage Subtype.val) '' (ℱ i j)
  have hW' : WitnessesAsymptoticDimLE n ℱ' R r := by
    refine ⟨hW.r_pos, hW.r_lt_R, hW.step_lt, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [Metric.isBoundedCover_def]
      rintro _ ⟨F, hF, rfl⟩ a ha c hc
      rw [Subtype.dist_eq]
      exact (Metric.isBoundedCover_def _ _).mp (hW.isBoundedCover i j) F hF a.1 ha c.1 hc
    · rw [Metric.hasLebesgueNumberGE_def]
      intro B hBne hB
      obtain ⟨F, hF, hBF⟩ := (Metric.hasLebesgueNumberGE_def _ _).mp
        (hW.hasLebesgueNumberGE i) (Subtype.val '' B) (hBne.image Subtype.val) fun a ha c hc ↦ by
          obtain ⟨u, hu, rfl⟩ := ha
          obtain ⟨v, hv, rfl⟩ := hc
          exact hB u hu v hv
      rcases mem_iUnion.mp hF with ⟨j, hFj⟩
      refine ⟨Subtype.val ⁻¹' F, mem_iUnion.mpr ⟨j, mem_image_of_mem _ hFj⟩, fun u hu ↦ ?_⟩
      exact hBF (mem_image_of_mem Subtype.val hu)
    · rw [Metric.isScaleDisjointFamily_iff]
      rintro _ _ ⟨F₁, hF₁, rfl⟩ ⟨F₂, hF₂, rfl⟩ hne a ha c hc
      have hF12 : F₁ ≠ F₂ := fun h ↦ hne (congrArg (Set.preimage Subtype.val) h)
      rw [Subtype.dist_eq]
      exact (Metric.isScaleDisjointFamily_iff.mp (hW.isScaleDisjointFamily i j))
        hF₁ hF₂ hF12 a.1 ha c.1 hc
  have hBase' : RespectsBasepoint ℱ' r ⟨b, hbZ⟩ := by
    intro i j
    obtain ⟨F, hF, hball⟩ := hBase i j
    refine ⟨Subtype.val ⁻¹' F, mem_image_of_mem _ hF, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq] at hu
    exact hball (Metric.mem_closedBall.mpr hu)
  have hSep' : SeparatesPoints ℱ' Set.univ := by
    intro u _ v _ huv
    rw [separates_singleton_iff]
    refine ⟨huv, ?_⟩
    intro U hU ⟨huF, hvF⟩
    simp only [mem_iUnion] at hU
    rcases hU with ⟨j, F, hF, rfl⟩
    have hval_ne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    exact (separates_singleton_iff.mp (hZ_sep u.1 u.2 v.1 v.2 hval_ne)).2 F
      (mem_iUnion.mpr ⟨j, hF⟩) ⟨huF, hvF⟩
  exact ⟨Z, hbZ, ℱ', R, r, heq_val, hW', hBase', hSep'⟩

end PointedSeparatingSubspace

section WholeSpaceWitnessMetric

/-- The witness metric induced on the whole space `Y` when `ℱ` defines `asdim ≤ n` and separates
all points of `Y` (`Set.univ`). -/
@[instance_reducible]
noncomputable def univWitnessMetric {Y : Type*} {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set Y)} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hSep : SeparatesPoints ℱ Set.univ) : MetricSpace Y :=
  MetricSpace.induced (fun y : Y ↦ (⟨y, mem_univ y⟩ : ↥(Set.univ : Set Y)))
    (fun _ _ h ↦ Subtype.ext_iff.mp h) (witnessMetricSpace hℱ hSep)

private lemma isCoarseEquiv_of_surjective_isometry {A : Type u} {B : Type v}
    [MetricSpace A] [MetricSpace B] {ψ : A → B} (hψ : Isometry ψ) (hsurj : Function.Surjective ψ) :
    IsCoarseEquiv ψ := by
  let inv : B → A := Function.surjInv hsurj
  have hψ_cont : IsCoarselyContinuous ψ := by
    rw [isCoarselyContinuous_def]
    intro D hD 𝒰 _ h𝒰
    refine ⟨D, hD, ?_⟩
    rw [Metric.isBoundedCover_def] at h𝒰 ⊢
    rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hψ.dist_eq]
    exact h𝒰 U hU x hx y hy
  have hinv_cont : IsCoarselyContinuous inv := by
    rw [isCoarselyContinuous_def]
    intro D hD 𝒰 _ h𝒰
    refine ⟨D, hD, ?_⟩
    rw [Metric.isBoundedCover_def] at h𝒰 ⊢
    rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← hψ.dist_eq, Function.surjInv_eq hsurj x, Function.surjInv_eq hsurj y]
    exact h𝒰 U hU x hx y hy
  refine ⟨hψ_cont, inv, hinv_cont,
    ⟨1, zero_lt_one, fun a ↦ ?_⟩, ⟨1, zero_lt_one, fun b ↦ ?_⟩⟩
  · rw [Function.comp_apply, id_eq, ← hψ.dist_eq, Function.surjInv_eq hsurj (ψ a), dist_self]
    exact zero_le_one
  · rw [Function.comp_apply, id_eq, Function.surjInv_eq hsurj b, dist_self]
    exact zero_le_one

private lemma univWitness_hasAsdimLE {Y : Type*} {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set Y)} (hℱ : DefinesAsymptoticDimLE n ℱ)
    (hSep : SeparatesPoints ℱ Set.univ) :
    @HasAsdimLE n Y (univWitnessMetric hℱ hSep) := by
  let mY : MetricSpace Y := univWitnessMetric hℱ hSep
  let mU : MetricSpace ↥(Set.univ : Set Y) := witnessMetricSpace hℱ hSep
  let toU : Y → ↥(Set.univ : Set Y) := fun y ↦ ⟨y, mem_univ y⟩
  have htoU_isom : @Isometry Y ↥(Set.univ : Set Y) mY.toPseudoEMetricSpace
      mU.toPseudoEMetricSpace toU := by
    intro _ _
    rfl
  have heq : @IsCoarseEquiv Y ↥(Set.univ : Set Y) mY mU toU :=
    @isCoarseEquiv_of_surjective_isometry Y ↥(Set.univ : Set Y) mY mU toU
      htoU_isom fun ⟨y, _⟩ ↦ ⟨y, rfl⟩
  have hasdimU : @CoarseSpace.HasAsymptoticDimLE n ↥(Set.univ : Set Y)
      (@CoarseSpace.ofPseudoMetricSpace ↥(Set.univ : Set Y) mU.toPseudoMetricSpace) :=
    (@hasAsdimLE_iff_hasAsymptoticDimLE n ↥(Set.univ : Set Y) mU).mp
      (witnessMetric_hasAsdimLE hℱ hSep)
  have hce := (@isCoarseEquiv_iff Y ↥(Set.univ : Set Y) mY mU).mp heq
  have hce_emb := @CoarseSpace.IsCoarseEquiv.isCoarseEmbedding Y ↥(Set.univ : Set Y)
    (@CoarseSpace.ofPseudoMetricSpace Y mY.toPseudoMetricSpace)
    (@CoarseSpace.ofPseudoMetricSpace ↥(Set.univ : Set Y) mU.toPseudoMetricSpace) toU hce
  exact (@hasAsdimLE_iff_hasAsymptoticDimLE n Y mY).mpr
    (@CoarseSpace.IsCoarseEmbedding.hasAsymptoticDimLE Y ↥(Set.univ : Set Y)
      (@CoarseSpace.ofPseudoMetricSpace Y mY.toPseudoMetricSpace)
      (@CoarseSpace.ofPseudoMetricSpace ↥(Set.univ : Set Y) mU.toPseudoMetricSpace)
      toU hce_emb n hasdimU)

private lemma univWitness_id_isCoarseEquiv {Y : Type*} (instY : MetricSpace Y) {n : ℕ}
    {ℱ : ℕ → Fin (n + 1) → Set (Set Y)} {R r : ℕ → ℝ}
    (hW : WitnessesAsymptoticDimLE n ℱ R r) (hSep : SeparatesPoints ℱ Set.univ) :
    @IsCoarseEquiv Y Y instY (univWitnessMetric hW.definesAsymptoticDimLE hSep) id := by
  let mU_d : MetricSpace ↥(Set.univ : Set Y) := @Subtype.metricSpace Y (fun _ ↦ True) instY
  let mU_w : MetricSpace ↥(Set.univ : Set Y) :=
    witnessMetricSpace hW.definesAsymptoticDimLE hSep
  let toU : Y → ↥(Set.univ : Set Y) := fun y ↦ ⟨y, mem_univ y⟩
  have h1_isom : @Isometry Y ↥(Set.univ : Set Y) instY.toPseudoEMetricSpace
      mU_d.toPseudoEMetricSpace toU := by
    intro _ _
    rfl
  have h1 : @IsCoarseEquiv Y ↥(Set.univ : Set Y) instY mU_d toU :=
    @isCoarseEquiv_of_surjective_isometry Y ↥(Set.univ : Set Y) instY mU_d toU
      h1_isom fun ⟨y, _⟩ ↦ ⟨y, rfl⟩
  have h2 : @IsCoarseEquiv ↥(Set.univ : Set Y) ↥(Set.univ : Set Y) mU_d mU_w id :=
    @witnessMetric_id_isCoarseEquiv Y instY n ℱ R r Set.univ hW hSep
  let mW : MetricSpace Y := univWitnessMetric hW.definesAsymptoticDimLE hSep
  have h3_isom : @Isometry ↥(Set.univ : Set Y) Y mU_w.toPseudoEMetricSpace
      mW.toPseudoEMetricSpace Subtype.val := by
    intro _ _
    rfl
  have h3 : @IsCoarseEquiv ↥(Set.univ : Set Y) Y mU_w mW Subtype.val :=
    @isCoarseEquiv_of_surjective_isometry ↥(Set.univ : Set Y) Y mU_w mW Subtype.val
      h3_isom fun y ↦ ⟨⟨y, mem_univ y⟩, rfl⟩
  have h1c := (@isCoarseEquiv_iff Y ↥(Set.univ : Set Y) instY mU_d).mp h1
  have h2c := (@isCoarseEquiv_iff ↥(Set.univ : Set Y) ↥(Set.univ : Set Y) mU_d mU_w).mp h2
  have h3c := (@isCoarseEquiv_iff ↥(Set.univ : Set Y) Y mU_w mW).mp h3
  exact (@isCoarseEquiv_iff Y Y instY mW).mpr
    (@CoarseSpace.IsCoarseEquiv.comp Y ↥(Set.univ : Set Y) Y
      (@CoarseSpace.ofPseudoMetricSpace Y instY.toPseudoMetricSpace)
      (@CoarseSpace.ofPseudoMetricSpace ↥(Set.univ : Set Y) mU_w.toPseudoMetricSpace)
      (@CoarseSpace.ofPseudoMetricSpace Y mW.toPseudoMetricSpace)
      Subtype.val toU h3c
      (@CoarseSpace.IsCoarseEquiv.comp Y ↥(Set.univ : Set Y) ↥(Set.univ : Set Y)
        (@CoarseSpace.ofPseudoMetricSpace Y instY.toPseudoMetricSpace)
        (@CoarseSpace.ofPseudoMetricSpace ↥(Set.univ : Set Y) mU_d.toPseudoMetricSpace)
        (@CoarseSpace.ofPseudoMetricSpace ↥(Set.univ : Set Y) mU_w.toPseudoMetricSpace)
        id toU h2c h1c))

end WholeSpaceWitnessMetric

section WedgeSumAndProp31

/-- The wedge sum $\bigvee_{\alpha \in I} (X^\alpha, b^\alpha)$, realized with `none` as the
common basepoint and `some ⟨α, ⟨x, hx⟩⟩` for `x ≠ b α`. -/
def Wedge {I : Type u} (X : I → Type u) (b : ∀ α, X α) : Type u :=
  Option (Σ α : I, {x : X α // x ≠ b α})

/-- Canonical inclusion of the `α`-th summand `X α` into `Wedge X b`, sending `b α` to `none`. -/
noncomputable def wedgeIncl {I : Type u} {X : I → Type u} (b : ∀ α, X α) (α : I) (x : X α) :
    Wedge X b := by
  classical exact if hx : x = b α then none else some ⟨α, ⟨x, hx⟩⟩

@[simp]
theorem wedgeIncl_base {I : Type u} {X : I → Type u} (b : ∀ α, X α) (α : I) :
    wedgeIncl b α (b α) = none := by
  classical
  simp [wedgeIncl]
  rfl

theorem wedgeIncl_of_ne {I : Type u} {X : I → Type u} {b : ∀ α, X α} {α : I} {x : X α}
    (hx : x ≠ b α) : wedgeIncl b α x = some ⟨α, ⟨x, hx⟩⟩ := by
  classical
  simp [wedgeIncl, hx]
  rfl

theorem wedgeIncl_injective {I : Type u} {X : I → Type u} (b : ∀ α, X α) (α : I) :
    Function.Injective (wedgeIncl b α : X α → Wedge X b) := by
  intro x y hxy
  by_cases hx : x = b α <;> by_cases hy : y = b α
  · exact hx.trans hy.symm
  · rw [hx, wedgeIncl_base, wedgeIncl_of_ne hy] at hxy
    cases hxy
  · rw [hy, wedgeIncl_base, wedgeIncl_of_ne hx] at hxy
    cases hxy
  · rw [wedgeIncl_of_ne hx, wedgeIncl_of_ne hy] at hxy
    change (some ⟨α, ⟨x, hx⟩⟩ : Option (Σ α : I, {x : X α // x ≠ b α})) =
      some ⟨α, ⟨y, hy⟩⟩ at hxy
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Subtype.mk.injEq] at hxy
    exact hxy.2

private lemma wedgeIncl_eq_iff {I : Type u} {X : I → Type u} {b : ∀ α, X α}
    {α β : I} {x : X α} {y : X β} (hx : x ≠ b α) (hy : y ≠ b β) :
    wedgeIncl b α x = wedgeIncl b β y ↔ ∃ h : α = β, h ▸ x = y := by
  rw [wedgeIncl_of_ne hx, wedgeIncl_of_ne hy]
  change (some ⟨α, ⟨x, hx⟩⟩ : Option (Σ α : I, {x : X α // x ≠ b α})) =
    some ⟨β, ⟨y, hy⟩⟩ ↔ _
  simp only [Option.some.injEq, Sigma.mk.injEq]
  constructor
  · rintro ⟨rfl, hxy⟩
    exact ⟨rfl, Subtype.ext_iff.mp (eq_of_heq hxy)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, HEq.rfl⟩

/-- The amalgamated basepoint cell in `Wedge X b` at scale `i` and color `j`. -/
noncomputable def wedgeBaseCell {I : Type u} {X : I → Type u} (b : ∀ α, X α) {n : ℕ}
    (ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))) (i : ℕ) (j : Fin (n + 1)) :
    Set (Wedge X b) :=
  insert (none : Wedge X b) (⋃ (α : I) (F ∈ ℱ α i j) (_ : b α ∈ F), (wedgeIncl b α) '' F)

/-- The amalgamated cover family $\mathcal{F}_{ij}$ on `Wedge X b` of Section 3. -/
noncomputable def wedgeCovers {I : Type u} {X : I → Type u} (b : ∀ α, X α) {n : ℕ}
    (ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))) (i : ℕ) (j : Fin (n + 1)) :
    Set (Set (Wedge X b)) :=
  insert (wedgeBaseCell b ℱ i j)
    {U : Set (Wedge X b) |
      ∃ α : I, ∃ F ∈ ℱ α i j, F.Nonempty ∧ b α ∉ F ∧ (wedgeIncl b α) '' F = U}

private lemma mem_wedgeBaseCell_iff {I : Type u} {X : I → Type u} {b : ∀ α, X α} {n : ℕ}
    {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))} {i : ℕ} {j : Fin (n + 1)} {w : Wedge X b} :
    w ∈ wedgeBaseCell b ℱ i j ↔
      w = none ∨ ∃ (α : I) (F : Set (X α)) (_ : F ∈ ℱ α i j) (_ : b α ∈ F) (x : X α),
        x ∈ F ∧ wedgeIncl b α x = w := by
  refine or_congr_right ?_
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]

private lemma wedgeBaseCell_preimage {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    (α : I) (i : ℕ) (j : Fin (n + 1)) :
    ∃ F₀ ∈ ℱ α i j, b α ∈ F₀ ∧ (wedgeIncl b α) ⁻¹' (wedgeBaseCell b ℱ i j) = F₀ := by
  obtain ⟨F₀, hF₀, hball⟩ := hBase α i j
  have hbF₀ : b α ∈ F₀ := hball (Metric.mem_closedBall_self ((hW α).r_pos i).le)
  refine ⟨F₀, hF₀, hbF₀, ?_⟩
  ext x
  simp only [mem_preimage, mem_wedgeBaseCell_iff]
  constructor
  · rintro (hnone | ⟨β, F, hF, hbF, y, hyF, hyx⟩)
    · have hx_eq : x = b α := (wedgeIncl_injective b α) (hnone.trans (wedgeIncl_base b α).symm)
      exact hx_eq ▸ hbF₀
    · by_cases hxb : x = b α
      · exact hxb ▸ hbF₀
      · have hyb : y ≠ b β := by
          intro hyb
          have h1 : wedgeIncl b β y = none := by rw [hyb, wedgeIncl_base]
          exact hxb ((wedgeIncl_injective b α)
            ((hyx.symm.trans h1).trans (wedgeIncl_base b α).symm))
        obtain ⟨rfl, heq_yx⟩ := (wedgeIncl_eq_iff hyb hxb).mp hyx
        subst heq_yx
        have hFF₀ : F = F₀ := by
          by_contra hne
          exact Set.disjoint_left.mp
            ((hW _).definesAsymptoticDimLE.pairwiseDisjoint i j hF hF₀ hne) hbF hbF₀
        exact hFF₀ ▸ hyF
  · intro hxF₀
    exact Or.inr ⟨α, F₀, hF₀, hbF₀, x, hxF₀, rfl⟩

private lemma wedgeCovers_preimage_of_mem {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    {α : I} {i : ℕ} {j : Fin (n + 1)} {U : Set (Wedge X b)}
    (hU : U ∈ wedgeCovers b ℱ i j) {x : X α} (hxU : wedgeIncl b α x ∈ U) :
    ∃ F ∈ ℱ α i j, (wedgeIncl b α) ⁻¹' U = F := by
  rcases hU with rfl | ⟨β, G, hG, _, hbG, rfl⟩
  · obtain ⟨F₀, hF₀, _, hpre₀⟩ := wedgeBaseCell_preimage hW hBase α i j
    exact ⟨F₀, hF₀, hpre₀⟩
  · rcases hxU with ⟨y, hyG, hyx⟩
    have hyb : y ≠ b β := fun h ↦ hbG (h ▸ hyG)
    have hxb : x ≠ b α := fun h ↦ by
      rw [h, wedgeIncl_base, wedgeIncl_of_ne hyb] at hyx
      cases hyx
    obtain ⟨rfl, rfl⟩ := (wedgeIncl_eq_iff hyb hxb).mp hyx
    exact ⟨G, hG, preimage_image_eq G (wedgeIncl_injective b _)⟩

private lemma wedgeCovers_pairwiseDisjoint {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (i : ℕ) (j : Fin (n + 1)) :
    (wedgeCovers b ℱ i j).Pairwise Disjoint := by
  rintro U₁ (rfl | ⟨α₁, F₁, hF₁, _, hbF₁, rfl⟩) U₂ (rfl | ⟨α₂, F₂, hF₂, _, hbF₂, rfl⟩) hne
  · exact (hne rfl).elim
  · rw [Set.disjoint_left]
    rintro _ h1 ⟨y, hyF₂, rfl⟩
    have hyb : y ≠ b α₂ := fun h ↦ hbF₂ (h ▸ hyF₂)
    rcases mem_wedgeBaseCell_iff.mp h1 with hnone | ⟨β, G, hG, hbG, x, hxG, hxy⟩
    · rw [wedgeIncl_of_ne hyb] at hnone
      cases hnone
    · have hxb : x ≠ b β := by
        intro hxb
        have h1' : wedgeIncl b β x = none := by rw [hxb, wedgeIncl_base]
        exact hyb ((wedgeIncl_injective b α₂)
          ((hxy.symm.trans h1').trans (wedgeIncl_base b α₂).symm))
      obtain ⟨rfl, rfl⟩ := (wedgeIncl_eq_iff hxb hyb).mp hxy
      have hGF₂ : G = F₂ := by
        by_contra hGne
        exact Set.disjoint_left.mp
          ((hW _).definesAsymptoticDimLE.pairwiseDisjoint i j hG hF₂ hGne) hxG hyF₂
      exact hbF₂ (hGF₂ ▸ hbG)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hxF₁, rfl⟩ h2
    have hxb : x ≠ b α₁ := fun h ↦ hbF₁ (h ▸ hxF₁)
    rcases mem_wedgeBaseCell_iff.mp h2 with hnone | ⟨β, G, hG, hbG, y, hyG, hyx⟩
    · rw [wedgeIncl_of_ne hxb] at hnone
      cases hnone
    · have hyb : y ≠ b β := by
        intro hyb
        have h1' : wedgeIncl b β y = none := by rw [hyb, wedgeIncl_base]
        exact hxb ((wedgeIncl_injective b α₁)
          ((hyx.symm.trans h1').trans (wedgeIncl_base b α₁).symm))
      obtain ⟨rfl, rfl⟩ := (wedgeIncl_eq_iff hyb hxb).mp hyx
      have hGF₁ : G = F₁ := by
        by_contra hGne
        exact Set.disjoint_left.mp
          ((hW _).definesAsymptoticDimLE.pairwiseDisjoint i j hG hF₁ hGne) hyG hxF₁
      exact hbF₁ (hGF₁ ▸ hbG)
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hxF₁, rfl⟩ ⟨y, hyF₂, hyx⟩
    have hxb : x ≠ b α₁ := fun h ↦ hbF₁ (h ▸ hxF₁)
    have hyb : y ≠ b α₂ := fun h ↦ hbF₂ (h ▸ hyF₂)
    obtain ⟨rfl, rfl⟩ := (wedgeIncl_eq_iff hyb hxb).mp hyx
    have hF12 : F₁ = F₂ := by
      by_contra hFne
      exact Set.disjoint_left.mp
        ((hW _).definesAsymptoticDimLE.pairwiseDisjoint i j hF₁ hF₂ hFne) hxF₁ hyF₂
    exact hne (congrArg (Set.image (wedgeIncl b _)) hF12)

private lemma starSet_sub_wedgeBaseCell {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    {i : ℕ} (j : Fin (n + 1)) (u : Wedge X b)
    (hnone : none ∈ starSet {u} (⋃ k, wedgeCovers b ℱ i k)) :
    starSet {u} (⋃ k, wedgeCovers b ℱ i k) ⊆ wedgeBaseCell b ℱ (i + 1) j := by
  intro w hw
  have hu_rad : ∀ {α : I} {x : X α}, u = wedgeIncl b α x → dist x (b α) ≤ R α i := by
    intro α x hux
    rcases mem_starSet_singleton_iff.mp hnone with rfl | ⟨U, hU, huU, hnoneU⟩
    · have hx_eq : x = b α := (wedgeIncl_injective b α) (hux.symm.trans (wedgeIncl_base b α).symm)
      rw [hx_eq, dist_self]
      exact ((hW α).R_pos i).le
    · rcases mem_iUnion.mp hU with ⟨k, hUk⟩
      rcases hUk with rfl | ⟨β, F, hF, _, hbF, rfl⟩
      · obtain ⟨F₀, hF₀, hbF₀, hpre₀⟩ := wedgeBaseCell_preimage hW hBase α i k
        have hxF₀ : x ∈ F₀ := by
          rw [← hpre₀, mem_preimage, ← hux]
          exact huU
        exact (Metric.isBoundedCover_def _ _).mp ((hW α).isBoundedCover i k) F₀ hF₀ x hxF₀
          (b α) hbF₀
      · rcases hnoneU with ⟨y, hyF, hy_none⟩
        have hy_eq : y = b β := (wedgeIncl_injective b β) (hy_none.trans (wedgeIncl_base b β).symm)
        exact (hbF (hy_eq ▸ hyF)).elim
  have hstep : ∀ {α : I} {y : X α}, dist y (b α) ≤ 2 * R α i →
      wedgeIncl b α y ∈ wedgeBaseCell b ℱ (i + 1) j := by
    intro α y hyd
    obtain ⟨F₁, hF₁, hball₁⟩ := hBase α (i + 1) j
    have hbF₁ : b α ∈ F₁ := hball₁ (Metric.mem_closedBall_self ((hW α).r_pos (i + 1)).le)
    have hyF₁ : y ∈ F₁ := hball₁ (Metric.mem_closedBall.mpr
      (hyd.trans ((hW α).two_mul_R_lt_r_succ i).le))
    exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F₁, hF₁, hbF₁, y, hyF₁, rfl⟩)
  rcases mem_starSet_singleton_iff.mp hw with rfl | ⟨U, hU, huU, hwU⟩
  · rcases w with _ | ⟨α, ⟨x, hx⟩⟩
    · exact mem_insert _ _
    · rw [← wedgeIncl_of_ne hx]
      exact hstep ((hu_rad (wedgeIncl_of_ne hx).symm).trans
        (by linarith [((hW α).R_pos i)]))
  · rcases mem_iUnion.mp hU with ⟨k, hUk⟩
    rcases hUk with rfl | ⟨α, F, hF, _, hbF, rfl⟩
    · rcases mem_wedgeBaseCell_iff.mp hwU with rfl | ⟨α, G, hG, hbG, y, hyG, rfl⟩
      · exact mem_insert _ _
      · have hyd : dist y (b α) ≤ R α i :=
          (Metric.isBoundedCover_def _ _).mp ((hW α).isBoundedCover i k) G hG y hyG
            (b α) hbG
        exact hstep (hyd.trans (by linarith [((hW α).R_pos i)]))
    · rcases huU with ⟨x, hxF, rfl⟩
      rcases hwU with ⟨y, hyF, rfl⟩
      have hxb : dist x (b α) ≤ R α i := hu_rad rfl
      have hyx : dist y x ≤ R α i :=
        (Metric.isBoundedCover_def _ _).mp ((hW α).isBoundedCover i k) F hF y hyF x hxF
      exact hstep ((dist_triangle y x (b α)).trans (by linarith))

/-- **Proposition 3.1(i) (, point separation)**: if each `ℱ α` separates points
on `X α`, then `wedgeCovers b ℱ` separates all points of `Wedge X b`. -/
theorem wedge_separatesPoints {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    (hSep : ∀ α, SeparatesPoints (ℱ α) Set.univ) :
    SeparatesPoints (wedgeCovers b ℱ) Set.univ := by
  intro u _ v _ huv
  rw [separates_singleton_iff]
  refine ⟨huv, ?_⟩
  rintro U hU ⟨huU, hvU⟩
  rcases mem_iUnion.mp hU with ⟨j, hUj⟩
  rcases hUj with rfl | ⟨α, F, hF, _, hbF, rfl⟩
  · have hpre_all := fun α ↦ wedgeBaseCell_preimage hW hBase α 0 j
    rcases u with _ | ⟨α, ⟨x, hx⟩⟩
    · rcases v with _ | ⟨β, ⟨y, hy⟩⟩
      · exact huv rfl
      · obtain ⟨F₀, hF₀, hbF₀, hpre₀⟩ := hpre_all β
        have hyF : y ∈ (wedgeIncl b β) ⁻¹' (wedgeBaseCell b ℱ 0 j) := by
          rw [mem_preimage, wedgeIncl_of_ne hy]
          exact hvU
        rw [hpre₀] at hyF
        exact (separates_singleton_iff.mp (hSep β (b β) (mem_univ _) y (mem_univ _) hy.symm)).2
          F₀ (mem_iUnion.mpr ⟨j, hF₀⟩) ⟨hbF₀, hyF⟩
    · obtain ⟨F₀, hF₀, hbF₀, hpre₀⟩ := hpre_all α
      have hxF : x ∈ (wedgeIncl b α) ⁻¹' (wedgeBaseCell b ℱ 0 j) := by
        rw [mem_preimage, wedgeIncl_of_ne hx]
        exact huU
      rw [hpre₀] at hxF
      exact (separates_singleton_iff.mp (hSep α (b α) (mem_univ _) x (mem_univ _) hx.symm)).2
        F₀ (mem_iUnion.mpr ⟨j, hF₀⟩) ⟨hbF₀, hxF⟩
  · rcases huU with ⟨x, hxF, hxu⟩
    rcases hvU with ⟨y, hyF, hyv⟩
    have hxy : x ≠ y := fun h ↦ huv (hxu.symm.trans (h ▸ hyv))
    exact (separates_singleton_iff.mp (hSep α x (mem_univ _) y (mem_univ _) hxy)).2
      F (mem_iUnion.mpr ⟨j, hF⟩) ⟨hxF, hyF⟩

/-- **Proposition 3.1(i) (, defining `asdim ≤ n`)**: the amalgamated sequence
`wedgeCovers b ℱ` defines `asdim ≤ n` on `Wedge X b`. -/
theorem wedge_definesAsymptoticDimLE {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α)) :
    DefinesAsymptoticDimLE n (wedgeCovers b ℱ) := by
  refine ⟨fun i u ↦ ?_, fun i j ↦ wedgeCovers_pairwiseDisjoint hW i j, fun i ↦ ?_, fun i j ↦ ?_,
    fun u v ↦ ?_⟩
  · rcases u with _ | ⟨α, ⟨x, hx⟩⟩
    · exact ⟨wedgeBaseCell b ℱ i 0, mem_iUnion.mpr ⟨0, mem_insert _ _⟩, mem_insert _ _⟩
    · obtain ⟨F, hF, hxF⟩ := (hW α).isCoverFamily i x
      rcases mem_iUnion.mp hF with ⟨j, hFj⟩
      by_cases hbF : b α ∈ F
      · refine ⟨wedgeBaseCell b ℱ i j, mem_iUnion.mpr ⟨j, mem_insert _ _⟩, ?_⟩
        rw [← wedgeIncl_of_ne hx]
        exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F, hFj, hbF, x, hxF, rfl⟩)
      · refine ⟨(wedgeIncl b α) '' F, mem_iUnion.mpr ⟨j, mem_insert_of_mem _
          ⟨α, F, hFj, ⟨x, hxF⟩, hbF, rfl⟩⟩, ?_⟩
        rw [← wedgeIncl_of_ne hx]
        exact mem_image_of_mem (wedgeIncl b α) hxF
  · intro V hV
    rcases mem_starCover_iff.mp hV with ⟨u, rfl⟩
    by_cases hnone : none ∈ starSet {u} (⋃ k, wedgeCovers b ℱ i k)
    · exact ⟨wedgeBaseCell b ℱ (i + 1) 0, mem_iUnion.mpr ⟨0, mem_insert _ _⟩,
        starSet_sub_wedgeBaseCell hW hBase 0 u hnone⟩
    · rcases u with _ | ⟨α, ⟨x, hx⟩⟩
      · exact (hnone (subset_starSet {none} _ (mem_singleton none))).elim
      · have hnot_base_mem : ∀ k (U : Set (Wedge X b)), U ∈ wedgeCovers b ℱ i k →
            wedgeIncl b α x ∈ U →
            ∃ F ∈ ℱ α i k, F.Nonempty ∧ b α ∉ F ∧ (wedgeIncl b α) '' F = U := by
          rintro k _ hUk huU
          rcases hUk with rfl | ⟨β, F, hF, hFne, hbF, rfl⟩
          · rw [wedgeIncl_of_ne hx] at huU
            exact (hnone (mem_starSet_singleton_iff.mpr (Or.inr ⟨wedgeBaseCell b ℱ i k,
              mem_iUnion.mpr ⟨k, mem_insert _ _⟩, huU, mem_insert _ _⟩))).elim
          · rcases huU with ⟨y, hyF, hyx⟩
            have hyb : y ≠ b β := fun h ↦ hbF (h ▸ hyF)
            obtain ⟨rfl, rfl⟩ := (wedgeIncl_eq_iff hyb hx).mp hyx
            exact ⟨F, hF, hFne, hbF, rfl⟩
        obtain ⟨G, hG, hstarG⟩ := (Metric.coverRefines_def _ _).mp
          ((hW α).definesAsymptoticDimLE.star_refines i)
          (starSet {x} (⋃ k, ℱ α i k)) (mem_range_self x)
        rcases mem_iUnion.mp hG with ⟨j, hGj⟩
        by_cases hbG : b α ∈ G
        · refine ⟨wedgeBaseCell b ℱ (i + 1) j, mem_iUnion.mpr ⟨j, mem_insert _ _⟩, fun w hw ↦ ?_⟩
          rcases mem_starSet_singleton_iff.mp hw with rfl | ⟨U, hU, huU, hwU⟩
          · rw [← wedgeIncl_of_ne hx]
            have hxG : x ∈ G := hstarG (subset_starSet {x} _ (mem_singleton x))
            exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, G, hGj, hbG, x, hxG, rfl⟩)
          · rcases mem_iUnion.mp hU with ⟨k, hUk⟩
            obtain ⟨F, hF, _, _, rfl⟩ := hnot_base_mem k U hUk (wedgeIncl_of_ne hx ▸ huU)
            rcases hwU with ⟨y, hyF, rfl⟩
            rcases wedgeIncl_of_ne hx ▸ huU with ⟨x', hx'F, hx'x⟩
            obtain rfl := wedgeIncl_injective b α hx'x
            have hyG : y ∈ G := hstarG (mem_starSet_singleton_iff.mpr
              (Or.inr ⟨F, mem_iUnion.mpr ⟨k, hF⟩, hx'F, hyF⟩))
            exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, G, hGj, hbG, y, hyG, rfl⟩)
        · have hxG : x ∈ G := hstarG (subset_starSet {x} _ (mem_singleton x))
          refine ⟨(wedgeIncl b α) '' G, mem_iUnion.mpr ⟨j, mem_insert_of_mem _
            ⟨α, G, hGj, ⟨x, hxG⟩, hbG, rfl⟩⟩, fun w hw ↦ ?_⟩
          rcases mem_starSet_singleton_iff.mp hw with rfl | ⟨U, hU, huU, hwU⟩
          · rw [← wedgeIncl_of_ne hx]
            exact mem_image_of_mem (wedgeIncl b α) hxG
          · rcases mem_iUnion.mp hU with ⟨k, hUk⟩
            obtain ⟨F, hF, _, _, rfl⟩ := hnot_base_mem k U hUk (wedgeIncl_of_ne hx ▸ huU)
            rcases hwU with ⟨y, hyF, rfl⟩
            rcases wedgeIncl_of_ne hx ▸ huU with ⟨x', hx'F, hx'x⟩
            obtain rfl := wedgeIncl_injective b α hx'x
            have hyG : y ∈ G := hstarG (mem_starSet_singleton_iff.mpr
              (Or.inr ⟨F, mem_iUnion.mpr ⟨k, hF⟩, hx'F, hyF⟩))
            exact mem_image_of_mem (wedgeIncl b α) hyG
  · intro U₁ hU₁ U₂ hU₂ hne
    rw [separates_iff, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases mem_starSet_iff.mp hz₁ with hz₁U₁ | ⟨E, hE, ⟨u, huU₁, huE⟩, hzE⟩
    · exact Set.disjoint_left.mp (wedgeCovers_pairwiseDisjoint hW (i + 1) j hU₁ hU₂ hne)
        hz₁U₁ hz₂
    · by_cases hnone : none ∈ starSet {u} (⋃ k, wedgeCovers b ℱ i k)
      · have hsub_base := starSet_sub_wedgeBaseCell hW hBase j u hnone
        have hu_base : u ∈ wedgeBaseCell b ℱ (i + 1) j :=
          hsub_base (subset_starSet {u} _ (mem_singleton u))
        have hz_base : z ∈ wedgeBaseCell b ℱ (i + 1) j :=
          hsub_base (mem_starSet_singleton_iff.mpr (Or.inr ⟨E, hE, huE, hzE⟩))
        have hU₁_eq : U₁ = wedgeBaseCell b ℱ (i + 1) j := by
          by_contra h1ne
          exact Set.disjoint_left.mp (wedgeCovers_pairwiseDisjoint hW (i + 1) j hU₁
            (mem_insert _ _) h1ne) huU₁ hu_base
        have hU₂_eq : U₂ = wedgeBaseCell b ℱ (i + 1) j := by
          by_contra h2ne
          exact Set.disjoint_left.mp (wedgeCovers_pairwiseDisjoint hW (i + 1) j hU₂
            (mem_insert _ _) h2ne) hz₂ hz_base
        exact hne (hU₁_eq.trans hU₂_eq.symm)
      · rcases u with _ | ⟨α, ⟨x, hx⟩⟩
        · exact (hnone (subset_starSet {none} _ (mem_singleton none))).elim
        · rcases mem_iUnion.mp hE with ⟨k, hEk⟩
          rcases hEk with rfl | ⟨β, F, hF, _, hbF, rfl⟩
          · exact (hnone (mem_starSet_singleton_iff.mpr (Or.inr ⟨wedgeBaseCell b ℱ i k,
              mem_iUnion.mpr ⟨k, mem_insert _ _⟩, huE, mem_insert _ _⟩))).elim
          · rcases huE with ⟨x', hx'F, hx'u⟩
            have hx'b : x' ≠ b β := fun h ↦ hbF (h ▸ hx'F)
            rw [← wedgeIncl_of_ne hx] at hx'u
            obtain ⟨rfl, hxx'⟩ := (wedgeIncl_eq_iff hx'b hx).mp hx'u
            subst hxx'
            rcases hzE with ⟨y, hyF, rfl⟩
            obtain ⟨G₁, hG₁, hpre₁⟩ :=
              wedgeCovers_preimage_of_mem hW hBase hU₁ (wedgeIncl_of_ne hx ▸ huU₁)
            obtain ⟨G₂, hG₂, hpre₂⟩ := wedgeCovers_preimage_of_mem hW hBase hU₂ hz₂
            have hxG₁ : x' ∈ G₁ := by
              rw [← hpre₁, mem_preimage, wedgeIncl_of_ne hx]
              exact huU₁
            have hyG₂ : y ∈ G₂ := by
              rw [← hpre₂, mem_preimage]
              exact hz₂
            have hG12 : G₁ ≠ G₂ := by
              rintro rfl
              have hxU₂ : wedgeIncl b _ x' ∈ U₂ := by
                have hxpre : x' ∈ (wedgeIncl b _) ⁻¹' U₂ := hpre₂ ▸ hxG₁
                exact hxpre
              exact Set.disjoint_left.mp
                (wedgeCovers_pairwiseDisjoint hW (i + 1) j hU₁ hU₂ hne)
                (wedgeIncl_of_ne hx ▸ huU₁) hxU₂
            have hsep := (hW _).definesAsymptoticDimLE.separates_succ i j hG₁ hG₂ hG12
            rw [separates_iff, Set.disjoint_left] at hsep
            exact hsep (mem_starSet_iff.mpr
              (Or.inr ⟨F, mem_iUnion.mpr ⟨k, hF⟩, ⟨x', hxG₁, hx'F⟩, hyF⟩)) hyG₂
  · rcases u with _ | ⟨α, ⟨x, hx⟩⟩
    · rcases v with _ | ⟨β, ⟨y, hy⟩⟩
      · exact ⟨0, subset_starSet {none} _ (mem_singleton none)⟩
      · obtain ⟨i, hi⟩ := (hW β).exists_r_gt (dist y (b β))
        obtain ⟨F, hF, hball⟩ := hBase β i 0
        have hbF : b β ∈ F := hball (Metric.mem_closedBall_self ((hW β).r_pos i).le)
        have hyF : y ∈ F := hball (Metric.mem_closedBall.mpr hi.le)
        refine ⟨i, mem_starSet_singleton_iff.mpr (Or.inr ⟨wedgeBaseCell b ℱ i 0,
          mem_iUnion.mpr ⟨0, mem_insert _ _⟩, mem_insert _ _, ?_⟩)⟩
        rw [← wedgeIncl_of_ne hy]
        exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨β, F, hF, hbF, y, hyF, rfl⟩)
    · rcases v with _ | ⟨β, ⟨y, hy⟩⟩
      · obtain ⟨i, hi⟩ := (hW α).exists_r_gt (dist x (b α))
        obtain ⟨F, hF, hball⟩ := hBase α i 0
        have hbF : b α ∈ F := hball (Metric.mem_closedBall_self ((hW α).r_pos i).le)
        have hxF : x ∈ F := hball (Metric.mem_closedBall.mpr hi.le)
        refine ⟨i, mem_starSet_singleton_iff.mpr (Or.inr ⟨wedgeBaseCell b ℱ i 0,
          mem_iUnion.mpr ⟨0, mem_insert _ _⟩, ?_, mem_insert _ _⟩)⟩
        rw [← wedgeIncl_of_ne hx]
        exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F, hF, hbF, x, hxF, rfl⟩)
      · by_cases hαβ : α = β
        · subst hαβ
          obtain ⟨i, hi⟩ := (hW α).definesAsymptoticDimLE.exists_starSet_mem x y
          rcases mem_starSet_singleton_iff.mp hi with rfl | ⟨F, hF, hxF, hyF⟩
          · exact ⟨0, subset_starSet _ _ (mem_singleton _)⟩
          · rcases mem_iUnion.mp hF with ⟨j, hFj⟩
            by_cases hbF : b α ∈ F
            · refine ⟨i, mem_starSet_singleton_iff.mpr (Or.inr ⟨wedgeBaseCell b ℱ i j,
                mem_iUnion.mpr ⟨j, mem_insert _ _⟩, ?_, ?_⟩)⟩
              · rw [← wedgeIncl_of_ne hx]
                exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F, hFj, hbF, x, hxF, rfl⟩)
              · rw [← wedgeIncl_of_ne hy]
                exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F, hFj, hbF, y, hyF, rfl⟩)
            · refine ⟨i, mem_starSet_singleton_iff.mpr (Or.inr ⟨(wedgeIncl b α) '' F,
                mem_iUnion.mpr ⟨j, mem_insert_of_mem _ ⟨α, F, hFj, ⟨x, hxF⟩, hbF, rfl⟩⟩, ?_, ?_⟩)⟩
              · rw [← wedgeIncl_of_ne hx]
                exact mem_image_of_mem (wedgeIncl b α) hxF
              · rw [← wedgeIncl_of_ne hy]
                exact mem_image_of_mem (wedgeIncl b α) hyF
        · obtain ⟨i₁, hi₁⟩ := (hW α).exists_r_gt (dist x (b α))
          obtain ⟨i₂, hi₂⟩ := (hW β).exists_r_gt (dist y (b β))
          let i := max i₁ i₂
          obtain ⟨F₁, hF₁, hball₁⟩ := hBase α i 0
          obtain ⟨F₂, hF₂, hball₂⟩ := hBase β i 0
          have hbF₁ : b α ∈ F₁ := hball₁ (Metric.mem_closedBall_self ((hW α).r_pos i).le)
          have hbF₂ : b β ∈ F₂ := hball₂ (Metric.mem_closedBall_self ((hW β).r_pos i).le)
          have hxF₁ : x ∈ F₁ := hball₁ (Metric.mem_closedBall.mpr
            (hi₁.le.trans ((hW α).r_strictMono.monotone (le_max_left i₁ i₂))))
          have hyF₂ : y ∈ F₂ := hball₂ (Metric.mem_closedBall.mpr
            (hi₂.le.trans ((hW β).r_strictMono.monotone (le_max_right i₁ i₂))))
          refine ⟨i, mem_starSet_singleton_iff.mpr (Or.inr ⟨wedgeBaseCell b ℱ i 0,
            mem_iUnion.mpr ⟨0, mem_insert _ _⟩, ?_, ?_⟩)⟩
          · rw [← wedgeIncl_of_ne hx]
            exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F₁, hF₁, hbF₁, x, hxF₁, rfl⟩)
          · rw [← wedgeIncl_of_ne hy]
            exact mem_wedgeBaseCell_iff.mpr (Or.inr ⟨β, F₂, hF₂, hbF₂, y, hyF₂, rfl⟩)

private theorem wedgeIncl_isometry_aux {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    (hDefW : DefinesAsymptoticDimLE n (wedgeCovers b ℱ))
    (hSepW : SeparatesPoints (wedgeCovers b ℱ) Set.univ)
    (hSep : ∀ α, SeparatesPoints (ℱ α) Set.univ) (α : I) :
    @Isometry (X α) (Wedge X b)
      (univWitnessMetric (hW α).definesAsymptoticDimLE (hSep α)).toPseudoEMetricSpace
      (univWitnessMetric hDefW hSepW).toPseudoEMetricSpace
      (wedgeIncl b α) := by
  have hDefα : DefinesAsymptoticDimLE n (ℱ α) := (hW α).definesAsymptoticDimLE
  have hSepα : SeparatesPoints (ℱ α) Set.univ := hSep α
  refine @Isometry.of_dist_eq (X α) (Wedge X b)
    (univWitnessMetric hDefα hSepα).toPseudoMetricSpace
    (univWitnessMetric hDefW hSepW).toPseudoMetricSpace (wedgeIncl b α) fun x y ↦ ?_
  change (witnessDistNat hDefW (wedgeIncl b α x) (wedgeIncl b α y) : ℝ) =
    (witnessDistNat hDefα x y : ℝ)
  congr 1
  apply le_antisymm
  · rw [witnessDistNat_le_iff_mem_starSet hDefW]
    have hmem : y ∈ starSet {x} (⋃ j, ℱ α (witnessDistNat hDefα x y) j) :=
      (witnessDistNat_le_iff_mem_starSet hDefα).mp le_rfl
    rcases mem_starSet_singleton_iff.mp hmem with rfl | ⟨F, hF, hxF, hyF⟩
    · exact subset_starSet _ _ (mem_singleton _)
    · rcases mem_iUnion.mp hF with ⟨j, hFj⟩
      by_cases hbF : b α ∈ F
      · exact mem_starSet_singleton_iff.mpr (Or.inr ⟨wedgeBaseCell b ℱ _ j,
          mem_iUnion.mpr ⟨j, mem_insert _ _⟩,
          mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F, hFj, hbF, x, hxF, rfl⟩),
          mem_wedgeBaseCell_iff.mpr (Or.inr ⟨α, F, hFj, hbF, y, hyF, rfl⟩)⟩)
      · exact mem_starSet_singleton_iff.mpr (Or.inr ⟨(wedgeIncl b α) '' F,
          mem_iUnion.mpr ⟨j, mem_insert_of_mem _ ⟨α, F, hFj, ⟨x, hxF⟩, hbF, rfl⟩⟩,
          mem_image_of_mem (wedgeIncl b α) hxF, mem_image_of_mem (wedgeIncl b α) hyF⟩)
  · rw [witnessDistNat_le_iff_mem_starSet hDefα]
    have hmem : wedgeIncl b α y ∈
        starSet {wedgeIncl b α x}
          (⋃ j, wedgeCovers b ℱ (witnessDistNat hDefW (wedgeIncl b α x) (wedgeIncl b α y)) j) :=
      (witnessDistNat_le_iff_mem_starSet hDefW).mp le_rfl
    rcases mem_starSet_singleton_iff.mp hmem with hyx | ⟨U, hU, hxU, hyU⟩
    · obtain rfl := wedgeIncl_injective b _ hyx
      exact subset_starSet _ _ (mem_singleton _)
    · rcases mem_iUnion.mp hU with ⟨j, hUj⟩
      obtain ⟨F, hF, hpre⟩ := wedgeCovers_preimage_of_mem hW hBase hUj hxU
      have hxF : x ∈ F := by
        rw [← hpre, mem_preimage]
        exact hxU
      have hyF : y ∈ F := by
        rw [← hpre, mem_preimage]
        exact hyU
      exact mem_starSet_singleton_iff.mpr (Or.inr ⟨F, mem_iUnion.mpr ⟨j, hF⟩, hxF, hyF⟩)

private theorem wedge_isCoarseEmbedding_aux {I : Type u} {X : I → Type u}
    [instX : ∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    (hDefW : DefinesAsymptoticDimLE n (wedgeCovers b ℱ))
    (hSepW : SeparatesPoints (wedgeCovers b ℱ) Set.univ)
    (hSep : ∀ α, SeparatesPoints (ℱ α) Set.univ) (α : I) :
    @IsCoarseEmbedding (X α) (Wedge X b) (instX α)
      (univWitnessMetric hDefW hSepW) (wedgeIncl b α) := by
  have hDefα : DefinesAsymptoticDimLE n (ℱ α) := (hW α).definesAsymptoticDimLE
  have hSepα : SeparatesPoints (ℱ α) Set.univ := hSep α
  have hisom := wedgeIncl_isometry_aux hW hBase hDefW hSepW hSep α
  rw [@isCoarseEmbedding_iff_preimage_isBounded (X α) (Wedge X b) (instX α)
    (univWitnessMetric hDefW hSepW)]
  have heqα := univWitness_id_isCoarseEquiv (instX α) (hW α) (hSep α)
  refine ⟨?_, fun D hD 𝒱 h𝒱 ↦ ?_⟩
  · rw [@isCoarselyContinuous_def (X α) (Wedge X b) (instX α) (univWitnessMetric hDefW hSepW)]
    intro D hD 𝒰 h𝒰cov h𝒰bdd
    obtain ⟨S₁, hS₁₀, hS₁⟩ := heqα.1 D hD 𝒰 h𝒰cov h𝒰bdd
    refine ⟨S₁, hS₁₀, ?_⟩
    rw [@Metric.isBoundedCover_def (Wedge X b) (univWitnessMetric hDefW hSepW).toPseudoMetricSpace]
    rintro _ ⟨U, hU, rfl⟩ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rw [@Isometry.dist_eq (X α) (Wedge X b) (univWitnessMetric hDefα hSepα).toPseudoMetricSpace
      (univWitnessMetric hDefW hSepW).toPseudoMetricSpace (wedgeIncl b α) hisom]
    exact (@Metric.isBoundedCover_def (X α) (univWitnessMetric hDefα hSepα).toPseudoMetricSpace
      S₁ _).mp hS₁
      (id '' U) (mem_image_of_mem _ hU) (id x₁) (mem_image_of_mem id hx₁)
      (id x₂) (mem_image_of_mem id hx₂)
  · let 𝒱' : Set (Set (X α)) := (Set.preimage (wedgeIncl b α)) '' 𝒱
    have h𝒱'bdd : @Metric.IsBoundedCover (X α)
        (univWitnessMetric hDefα hSepα).toPseudoMetricSpace D 𝒱' := by
      rw [@Metric.isBoundedCover_def (X α) (univWitnessMetric hDefα hSepα).toPseudoMetricSpace]
      rintro _ ⟨V, hV, rfl⟩ x₁ hx₁ x₂ hx₂
      rw [← @Isometry.dist_eq (X α) (Wedge X b)
        (univWitnessMetric hDefα hSepα).toPseudoMetricSpace
        (univWitnessMetric hDefW hSepW).toPseudoMetricSpace (wedgeIncl b α) hisom]
      exact (@Metric.isBoundedCover_def (Wedge X b)
        (univWitnessMetric hDefW hSepW).toPseudoMetricSpace D 𝒱).mp h𝒱
        V hV (wedgeIncl b α x₁) hx₁ (wedgeIncl b α x₂) hx₂
    rcases heqα with ⟨_, gα, hgα, hgα_id, _⟩
    obtain ⟨S₂, hS₂₀, hS₂⟩ :=
      @IsCoarselyContinuous.isBoundedCover_image (X α) (X α)
        (univWitnessMetric hDefα hSepα) (instX α)
        gα hgα D hD 𝒱' h𝒱'bdd
    rcases hgα_id with ⟨rc, hrc, hrc_bound⟩
    refine ⟨2 * rc + S₂, by linarith, ?_⟩
    rw [@Metric.isBoundedCover_def (X α) (instX α).toPseudoMetricSpace]
    rintro _ ⟨V, hV, rfl⟩ x₁ hx₁ x₂ hx₂
    have h1 : @Dist.dist (X α) (instX α).toDist (gα x₁) x₁ ≤ rc := hrc_bound x₁
    have h2 : @Dist.dist (X α) (instX α).toDist (gα x₂) x₂ ≤ rc := hrc_bound x₂
    have h12 : @Dist.dist (X α) (instX α).toDist (gα x₁) (gα x₂) ≤ S₂ :=
      (@Metric.isBoundedCover_def (X α) (instX α).toPseudoMetricSpace S₂ _).mp hS₂
        (gα '' ((wedgeIncl b α) ⁻¹' V)) (mem_image_of_mem _ (mem_image_of_mem _ hV))
        (gα x₁) (mem_image_of_mem gα hx₁) (gα x₂) (mem_image_of_mem gα hx₂)
    rw [@dist_comm (X α) (instX α).toPseudoMetricSpace] at h1
    have htri := @dist_triangle4 (X α) (instX α).toPseudoMetricSpace x₁ (gα x₁) (gα x₂) x₂
    linarith

/-- **Proposition 3.1(ii)**: each summand `(X α, d α)` coarsely embeds into
`(Wedge X b, d_ℱ)` via `wedgeIncl b α`. -/
theorem wedge_isCoarseEmbedding {I : Type u} {X : I → Type u} [instX : ∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    (hSep : ∀ α, SeparatesPoints (ℱ α) Set.univ) (α : I) :
    @IsCoarseEmbedding (X α) (Wedge X b) (instX α)
      (univWitnessMetric (wedge_definesAsymptoticDimLE hW hBase)
        (wedge_separatesPoints hW hBase hSep))
      (wedgeIncl b α) :=
  wedge_isCoarseEmbedding_aux hW hBase (wedge_definesAsymptoticDimLE hW hBase)
    (wedge_separatesPoints hW hBase hSep) hSep α

private lemma wedge_to_coarselyContinuous_aux {I : Type u} {X : I → Type u}
    [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    (hDefW : DefinesAsymptoticDimLE n (wedgeCovers b ℱ))
    (hSepW : SeparatesPoints (wedgeCovers b ℱ) Set.univ)
    (hSep : ∀ α, SeparatesPoints (ℱ α) Set.univ)
    {Y : Type v} [instY : MetricSpace Y] {f : Wedge X b → Y}
    (hf_isom : ∀ α : I, @Isometry (X α) Y
      (univWitnessMetric (hW α).definesAsymptoticDimLE (hSep α)).toPseudoEMetricSpace
      instY.toPseudoEMetricSpace (f ∘ wedgeIncl b α)) :
    @IsCoarselyContinuous (Wedge X b) Y (univWitnessMetric hDefW hSepW) instY f := by
  rw [@isCoarselyContinuous_def (Wedge X b) Y (univWitnessMetric hDefW hSepW) instY]
  intro D _ 𝒰 _ h𝒰
  obtain ⟨i, hi⟩ := exists_nat_ge D
  refine ⟨2 * ((i + 1 : ℕ) : ℝ), by positivity, ?_⟩
  rw [@Metric.isBoundedCover_def Y instY.toPseudoMetricSpace]
  rintro _ ⟨U, hU, rfl⟩ _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hd : (witnessDistNat hDefW u v : ℝ) ≤ D :=
    (@Metric.isBoundedCover_def (Wedge X b)
      (univWitnessMetric hDefW hSepW).toPseudoMetricSpace D 𝒰).mp h𝒰 U hU u hu v hv
  have hle_i : witnessDistNat hDefW u v ≤ i := by exact_mod_cast hd.trans hi
  have hv_star : v ∈ starSet {u} (⋃ j, wedgeCovers b ℱ i j) :=
    (witnessDistNat_le_iff_mem_starSet hDefW).mp hle_i
  obtain ⟨F, hF, hstarF⟩ := (Metric.coverRefines_def _ _).mp (hDefW.star_refines i)
    (starSet {u} (⋃ j, wedgeCovers b ℱ i j)) (mem_range_self u)
  have huF : u ∈ F := hstarF (subset_starSet {u} _ (mem_singleton u))
  have hvF : v ∈ F := hstarF hv_star
  rcases mem_iUnion.mp hF with ⟨j, hFj⟩
  rcases hFj with rfl | ⟨α, G, hG, hGne, hbG, rfl⟩
  · have hrad : ∀ w ∈ wedgeBaseCell b ℱ (i + 1) j,
        @Dist.dist Y instY.toDist (f w) (f none) ≤ ((i + 1 : ℕ) : ℝ) := by
      intro w hw
      have hw_nat : witnessDistNat hDefW w none ≤ i + 1 :=
        (witnessDistNat_le_iff_mem_starSet hDefW).mpr
          (mem_starSet_singleton_iff.mpr
            (Or.inr ⟨wedgeBaseCell b ℱ (i + 1) j, mem_iUnion.mpr ⟨j, mem_insert _ _⟩,
              hw, mem_insert _ _⟩))
      have hw_dist : (witnessDistNat hDefW w none : ℝ) ≤ ((i + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hw_nat
      rcases w with _ | ⟨α, ⟨x, hx⟩⟩
      · exact (@dist_self Y instY.toPseudoMetricSpace (f none)).le.trans (by positivity)
      · have h1 : f (some ⟨α, ⟨x, hx⟩⟩) = (f ∘ wedgeIncl b α) x := by
          rw [Function.comp_apply, wedgeIncl_of_ne hx]
        have h2 : f none = (f ∘ wedgeIncl b α) (b α) := by
          rw [Function.comp_apply, wedgeIncl_base]
        have hd1 : @Dist.dist Y instY.toDist ((f ∘ wedgeIncl b α) x) ((f ∘ wedgeIncl b α) (b α)) =
            (witnessDistNat (hW α).definesAsymptoticDimLE x (b α) : ℝ) :=
          @Isometry.dist_eq (X α) Y
            (univWitnessMetric (hW α).definesAsymptoticDimLE (hSep α)).toPseudoMetricSpace
            instY.toPseudoMetricSpace (f ∘ wedgeIncl b α) (hf_isom α) x (b α)
        have hd2 : (witnessDistNat hDefW (wedgeIncl b α x) (wedgeIncl b α (b α)) : ℝ) =
            (witnessDistNat (hW α).definesAsymptoticDimLE x (b α) : ℝ) :=
          @Isometry.dist_eq (X α) (Wedge X b)
            (univWitnessMetric (hW α).definesAsymptoticDimLE (hSep α)).toPseudoMetricSpace
            (univWitnessMetric hDefW hSepW).toPseudoMetricSpace
            (wedgeIncl b α) (wedgeIncl_isometry_aux hW hBase hDefW hSepW hSep α) x (b α)
        rw [h1, h2, hd1, ← hd2, wedgeIncl_of_ne hx, wedgeIncl_base]
        exact hw_dist
    have h1 := hrad u huF
    have h2 := hrad v hvF
    rw [@dist_comm Y instY.toPseudoMetricSpace] at h2
    have htri := @dist_triangle Y instY.toPseudoMetricSpace (f u) (f none) (f v)
    linarith
  · obtain ⟨x, hxG, rfl⟩ := huF
    obtain ⟨y, hyG, rfl⟩ := hvF
    have huv_nat : witnessDistNat hDefW (wedgeIncl b α x) (wedgeIncl b α y) ≤ i + 1 :=
      (witnessDistNat_le_iff_mem_starSet hDefW).mpr
        (mem_starSet_singleton_iff.mpr
          (Or.inr ⟨(wedgeIncl b α) '' G,
            mem_iUnion.mpr ⟨j, mem_insert_of_mem _ ⟨α, G, hG, hGne, hbG, rfl⟩⟩,
            mem_image_of_mem (wedgeIncl b α) hxG, mem_image_of_mem (wedgeIncl b α) hyG⟩))
    have huv_dist : (witnessDistNat hDefW (wedgeIncl b α x) (wedgeIncl b α y) : ℝ) ≤
        ((i + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr huv_nat
    have hd1 : @Dist.dist Y instY.toDist ((f ∘ wedgeIncl b α) x) ((f ∘ wedgeIncl b α) y) =
        (witnessDistNat (hW α).definesAsymptoticDimLE x y : ℝ) :=
      @Isometry.dist_eq (X α) Y
        (univWitnessMetric (hW α).definesAsymptoticDimLE (hSep α)).toPseudoMetricSpace
        instY.toPseudoMetricSpace (f ∘ wedgeIncl b α) (hf_isom α) x y
    have hd2 : (witnessDistNat hDefW (wedgeIncl b α x) (wedgeIncl b α y) : ℝ) =
        (witnessDistNat (hW α).definesAsymptoticDimLE x y : ℝ) :=
      @Isometry.dist_eq (X α) (Wedge X b)
        (univWitnessMetric (hW α).definesAsymptoticDimLE (hSep α)).toPseudoMetricSpace
        (univWitnessMetric hDefW hSepW).toPseudoMetricSpace
        (wedgeIncl b α) (wedgeIncl_isometry_aux hW hBase hDefW hSepW hSep α) x y
    change @Dist.dist Y instY.toDist ((f ∘ wedgeIncl b α) x) ((f ∘ wedgeIncl b α) y) ≤
      2 * ((i + 1 : ℕ) : ℝ)
    linarith

/-- **Proposition 3.1(iii)**: if `f : Wedge X b → Y` restricts to an isometry
on each `(X α, d_ℱ)`, then `f` is coarsely continuous. -/
theorem wedge_to_coarselyContinuous {I : Type u} {X : I → Type u} [∀ α, MetricSpace (X α)]
    {b : ∀ α, X α} {n : ℕ} {ℱ : ∀ α, ℕ → Fin (n + 1) → Set (Set (X α))}
    {R r : I → ℕ → ℝ} (hW : ∀ α, WitnessesAsymptoticDimLE n (ℱ α) (R α) (r α))
    (hBase : ∀ α, RespectsBasepoint (ℱ α) (r α) (b α))
    (hSep : ∀ α, SeparatesPoints (ℱ α) Set.univ)
    {Y : Type v} [instY : MetricSpace Y] {f : Wedge X b → Y}
    (hf_isom : ∀ α : I, @Isometry (X α) Y
      (univWitnessMetric (hW α).definesAsymptoticDimLE (hSep α)).toPseudoEMetricSpace
      instY.toPseudoEMetricSpace (f ∘ wedgeIncl b α)) :
    @IsCoarselyContinuous (Wedge X b) Y
      (univWitnessMetric (wedge_definesAsymptoticDimLE hW hBase)
        (wedge_separatesPoints hW hBase hSep))
      instY f :=
  wedge_to_coarselyContinuous_aux hW hBase (wedge_definesAsymptoticDimLE hW hBase)
    (wedge_separatesPoints hW hBase hSep) hSep hf_isom

end WedgeSumAndProp31

section Theorem12UniversalSpace

private structure SeparableAsdimRep (n : ℕ) : Type where
  carrier : Set (Set (ℕ × ℕ))
  instNonempty : Nonempty carrier
  instMetric : MetricSpace carrier
  instSep : @TopologicalSpace.SeparableSpace carrier instMetric.toUniformSpace.toTopologicalSpace
  hasAsdim : @HasAsdimLE n carrier instMetric

private lemma separableSpace_ulift {A : Type v} (mA : MetricSpace A)
    (hSep : @TopologicalSpace.SeparableSpace A mA.toUniformSpace.toTopologicalSpace) :
    @TopologicalSpace.SeparableSpace (ULift.{u} A)
      (@MetricSpace.induced (ULift.{u} A) A ULift.down ULift.down_injective
        mA).toUniformSpace.toTopologicalSpace := by
  let mU : MetricSpace (ULift.{u} A) :=
    @MetricSpace.induced (ULift.{u} A) A ULift.down ULift.down_injective mA
  obtain ⟨s, hsc, hsd⟩ :=
    @TopologicalSpace.SeparableSpace.exists_countable_dense
      A mA.toUniformSpace.toTopologicalSpace hSep
  refine ⟨⟨ULift.up '' s, hsc.image _, ?_⟩⟩
  rw [@Metric.dense_iff (ULift.{u} A) mU.toPseudoMetricSpace]
  rintro ⟨a⟩ ε hε
  obtain ⟨y, hy_ball, hy_s⟩ :=
    (@Metric.dense_iff A mA.toPseudoMetricSpace).mp hsd a ε hε
  exact ⟨ULift.up y, hy_ball, mem_image_of_mem ULift.up hy_s⟩

private theorem isometry_to_separableAsdimRep {M : Type u} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [Nonempty M] {n : ℕ} (hM : HasAsdimLE n M) :
    ∃ α : SeparableAsdimRep n, ∃ ψ : M → ULift.{u} α.carrier,
      @Isometry M (ULift.{u} α.carrier) _
        (@MetricSpace.induced (ULift.{u} α.carrier) α.carrier ULift.down
          ULift.down_injective α.instMetric).toPseudoEMetricSpace ψ ∧
      Function.Bijective ψ := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq M
  let φ : M → Set (ℕ × ℕ) := fun x ↦ {(k, m) : ℕ × ℕ | dist x (d k) < 1 / ((m : ℝ) + 1)}
  have hφ_inj : Function.Injective φ := by
    intro x y heq
    by_contra hne
    have hdist : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hdist)
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hd x) (1 / ((m : ℝ) + 1)) hε
    have hx_mem : (k, m) ∈ φ x := by
      simpa [φ, dist_comm] using hk
    rw [heq] at hx_mem
    have hy_lt : dist y (d k) < 1 / ((m : ℝ) + 1) := hx_mem
    have hx_lt : dist x (d k) < 1 / ((m : ℝ) + 1) := by simpa [dist_comm] using hk
    have h2 : 2 * (1 / ((m : ℝ) + 1)) < dist x y := by
      have hm' : 1 / ((m : ℝ) + 1) < dist x y / 2 := by simpa using hm
      linarith
    have htri := dist_triangle x (d k) y
    rw [dist_comm (d k) y] at htri
    linarith
  let A : Set (Set (ℕ × ℕ)) := Set.range φ
  let e : M ≃ A := Equiv.ofInjective φ hφ_inj
  let _instA : MetricSpace A := @MetricSpace.induced A M e.symm e.symm.injective inferInstance
  have he_isom : @Isometry M A _ _instA.toPseudoEMetricSpace e :=
    @Isometry.of_dist_eq M A _ _instA.toPseudoMetricSpace e fun x y ↦ by
      change @Dist.dist M _ (e.symm (e x)) (e.symm (e y)) = dist x y
      simp
  have hAne : Nonempty A := ⟨e (Classical.arbitrary M)⟩
  have hASep : @TopologicalSpace.SeparableSpace A _instA.toUniformSpace.toTopologicalSpace := by
    have hcont : @Continuous M A _ _instA.toUniformSpace.toTopologicalSpace e :=
      @Isometry.continuous M A _ _instA.toPseudoEMetricSpace e he_isom
    exact ⟨⟨Set.range (fun k ↦ e (d k)), Set.countable_range _, by
      have hsub : e '' Set.range d ⊆ Set.range (fun k ↦ e (d k)) := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      exact Dense.mono hsub (e.surjective.denseRange.dense_image hcont hd)⟩⟩
  have hAasdim : @HasAsdimLE n A _instA := by
    rw [@hasAsdimLE_def n A _instA]
    intro r hr
    obtain ⟨D, hD, ℱ, hBdd, hDisj, hCov⟩ := hM r hr
    refine ⟨D, hD, fun j ↦ (Set.image e) '' (ℱ j), fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · rw [@Metric.isBoundedCover_def A _instA.toPseudoMetricSpace]
      rintro _ ⟨F, hF, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [@Isometry.dist_eq M A _ _instA.toPseudoMetricSpace e he_isom]
      exact (Metric.isBoundedCover_def _ _).mp (hBdd j) F hF x hx y hy
    · rw [@Metric.isScaleDisjointFamily_iff A _instA.toPseudoMetricSpace]
      rintro _ _ ⟨F₁, hF₁, rfl⟩ ⟨F₂, hF₂, rfl⟩ hne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hF12 : F₁ ≠ F₂ := fun h ↦ hne (congrArg (Set.image e) h)
      rw [@Isometry.dist_eq M A _ _instA.toPseudoMetricSpace e he_isom]
      exact (Metric.isScaleDisjointFamily_iff.mp (hDisj j)) hF₁ hF₂ hF12 x hx y hy
    · rw [Metric.isCoverFamily_def]
      intro a
      obtain ⟨F, hF, haF⟩ := (Metric.isCoverFamily_def _).mp hCov (e.symm a)
      rcases mem_iUnion.mp hF with ⟨j, hFj⟩
      refine ⟨e '' F, mem_iUnion.mpr ⟨j, mem_image_of_mem _ hFj⟩, e.symm a, haF, ?_⟩
      simp
  let α : SeparableAsdimRep n := ⟨A, hAne, _instA, hASep, hAasdim⟩
  refine ⟨α, ULift.up ∘ e, ?_, ULift.up_bijective.comp e.bijective⟩
  exact @Isometry.of_dist_eq M (ULift.{u} A) _
    (@MetricSpace.induced (ULift.{u} A) A ULift.down
      ULift.down_injective _instA).toPseudoMetricSpace
    (ULift.up ∘ e) fun x y ↦ by
      change @Dist.dist A _instA.toDist (e x) (e y) = dist x y
      exact @Isometry.dist_eq M A _ _instA.toPseudoMetricSpace e he_isom x y

/-- **Theorem 1.2 (, Bell–Nagórko universal space)**: for every `n : ℕ`
(and every universe `u`), there exists a separable metric space `Z : Type u` with
`asdim Z = n` which is universal for separable metric spaces of asymptotic dimension at most `n`
(every separable metric space `M : Type u` with `asdim M ≤ n` is coarsely equivalent to a subspace
of `Z`). -/
theorem universal_separable_asymptoticDim_space (n : ℕ) :
    ∃ (Z : Type u) (_ : MetricSpace Z),
      TopologicalSpace.SeparableSpace Z ∧
      @CoarseSpace.asymptoticDim Z (CoarseSpace.ofPseudoMetricSpace Z) = n ∧
      ∀ (M : Type u) [MetricSpace M],
        TopologicalSpace.SeparableSpace M →
        @CoarseSpace.HasAsymptoticDimLE n M (CoarseSpace.ofPseudoMetricSpace M) →
        ∃ (Z_M : Set Z) (φ : M → Z_M), IsCoarseEquiv φ := by
  classical
  let I : Type u := ULift.{u} (SeparableAsdimRep n)
  let X₀ : I → Type u := fun α ↦ ULift.{u} α.down.carrier
  let _instX₀ : ∀ α : I, MetricSpace (X₀ α) := fun α ↦
    @MetricSpace.induced (X₀ α) α.down.carrier ULift.down ULift.down_injective α.down.instMetric
  have hX₀_ne : ∀ α : I, Nonempty (X₀ α) := fun α ↦
    let ⟨c⟩ := α.down.instNonempty
    ⟨ULift.up c⟩
  let b₀ : ∀ α : I, X₀ α := fun α ↦ Classical.choice (hX₀_ne α)
  have hX₀_asdim : ∀ α : I, @HasAsdimLE n (X₀ α) (_instX₀ α) := by
    intro α
    rw [@hasAsdimLE_def n (X₀ α) (_instX₀ α)]
    intro r hr
    obtain ⟨D, hD, ℱ, hBdd, hDisj, hCov⟩ := α.down.hasAsdim r hr
    refine ⟨D, hD, fun j ↦ (Set.preimage ULift.down) '' (ℱ j), fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · rw [@Metric.isBoundedCover_def (X₀ α) (_instX₀ α).toPseudoMetricSpace]
      rintro _ ⟨F, hF, rfl⟩ x hx y hy
      exact (@Metric.isBoundedCover_def α.down.carrier α.down.instMetric.toPseudoMetricSpace D
        (ℱ j)).mp (hBdd j) F hF x.down hx y.down hy
    · rw [@Metric.isScaleDisjointFamily_iff (X₀ α) (_instX₀ α).toPseudoMetricSpace]
      rintro _ _ ⟨F₁, hF₁, rfl⟩ ⟨F₂, hF₂, rfl⟩ hne x hx y hy
      have hF12 : F₁ ≠ F₂ := fun h ↦ hne (congrArg (Set.preimage ULift.down) h)
      exact (@Metric.isScaleDisjointFamily_iff α.down.carrier α.down.instMetric.toPseudoMetricSpace
        r (ℱ j)).mp (hDisj j) hF₁ hF₂ hF12 x.down hx y.down hy
    · rw [Metric.isCoverFamily_def]
      intro x
      obtain ⟨F, hF, hxF⟩ := (Metric.isCoverFamily_def _).mp hCov x.down
      rcases mem_iUnion.mp hF with ⟨j, hFj⟩
      exact ⟨ULift.down ⁻¹' F, mem_iUnion.mpr ⟨j, mem_image_of_mem _ hFj⟩, hxF⟩
  have hex_sub : ∀ α : I,
      ∃ (Z_sub : Set (X₀ α)) (hbZ : b₀ α ∈ Z_sub)
        (ℱ' : ℕ → Fin (n + 1) → Set (Set Z_sub)) (R r : ℕ → ℝ),
        @IsCoarseEquiv Z_sub (X₀ α)
          (@Subtype.metricSpace (X₀ α) (fun x ↦ x ∈ Z_sub) (_instX₀ α)) (_instX₀ α) Subtype.val ∧
        @WitnessesAsymptoticDimLE Z_sub
          (@Subtype.metricSpace (X₀ α) (fun x ↦ x ∈ Z_sub) (_instX₀ α)) n ℱ' R r ∧
        @RespectsBasepoint Z_sub
          (@Subtype.metricSpace (X₀ α) (fun x ↦ x ∈ Z_sub) (_instX₀ α)).toPseudoMetricSpace
          n ℱ' r ⟨b₀ α, hbZ⟩ ∧
        SeparatesPoints ℱ' Set.univ := fun α ↦
    @exists_pointed_separatesPoints_witness (X₀ α) (_instX₀ α) n (hX₀_asdim α) (b₀ α)
  choose Z_sub hbZ ℱ R r heq_sub hW hBase hSep using hex_sub
  let X : I → Type u := fun α ↦ ↥(Z_sub α)
  let _instX : ∀ α : I, MetricSpace (X α) := fun α ↦
    @Subtype.metricSpace (X₀ α) (fun x ↦ x ∈ Z_sub α) (_instX₀ α)
  let b : ∀ α : I, X α := fun α ↦ ⟨b₀ α, hbZ α⟩
  let W : Type u := Wedge X b
  let hDefW := @wedge_definesAsymptoticDimLE I X _instX b n ℱ R r hW hBase
  let hSepW := @wedge_separatesPoints I X _instX b n ℱ R r hW hBase hSep
  let _instMW : MetricSpace W := univWitnessMetric hDefW hSepW
  have hX_sep : ∀ α : I,
      @TopologicalSpace.SeparableSpace (X α)
        (@univWitnessMetric (X α) n (ℱ α)
          (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
            (hW α))
          (hSep α)).toUniformSpace.toTopologicalSpace := by
    intro α
    have hSepX₀ : @TopologicalSpace.SeparableSpace (X₀ α)
        ((_instX₀ α).toUniformSpace.toTopologicalSpace) :=
      separableSpace_ulift α.down.instMetric α.down.instSep
    have hSepSub : @TopologicalSpace.SeparableSpace (X α)
        ((_instX α).toUniformSpace.toTopologicalSpace) := by
      obtain ⟨s, hsc, hsd⟩ :=
        @TopologicalSpace.SeparableSpace.exists_countable_dense (X₀ α)
          ((_instX₀ α).toUniformSpace.toTopologicalSpace) hSepX₀
      have : Countable s := hsc.to_subtype
      let P : s × ℕ → Prop := fun p ↦
        ∃ y : X α, @Dist.dist (X₀ α) (_instX₀ α).toDist y.1 p.1.1 < 1 / ((p.2 : ℝ) + 1)
      let pt : s × ℕ → X α := fun p ↦ if hp : P p then Classical.choose hp else b α
      refine ⟨⟨Set.range pt, Set.countable_range pt, ?_⟩⟩
      rw [@Metric.dense_iff (X α) (_instX α).toPseudoMetricSpace]
      intro x ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      have hδ : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have hδ_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by simpa using hm
      obtain ⟨z, hz_ball, hz_s⟩ :=
        (@Metric.dense_iff (X₀ α) (_instX₀ α).toPseudoMetricSpace).mp hsd x.1
          (1 / ((m : ℝ) + 1)) hδ
      let p : s × ℕ := (⟨z, hz_s⟩, m)
      have hp : P p := by
        refine ⟨x, ?_⟩
        change @Dist.dist (X₀ α) (_instX₀ α).toDist x.1 z < 1 / ((m : ℝ) + 1)
        rw [@dist_comm (X₀ α) (_instX₀ α).toPseudoMetricSpace]
        exact hz_ball
      have hpt : @Dist.dist (X₀ α) (_instX₀ α).toDist (pt p).1 z < 1 / ((m : ℝ) + 1) := by
        have hspec := Classical.choose_spec hp
        simpa [pt, hp] using hspec
      refine ⟨pt p, ?_, mem_range_self p⟩
      change @Dist.dist (X α) (_instX α).toDist (pt p) x < ε
      have htri := @dist_triangle (X₀ α) (_instX₀ α).toPseudoMetricSpace (pt p).1 z x.1
      have hz_dist : @Dist.dist (X₀ α) (_instX₀ α).toDist z x.1 < 1 / ((m : ℝ) + 1) := hz_ball
      exact htri.trans_lt (by linarith)
    obtain ⟨sSub, hscSub, hsdSub⟩ :=
      @TopologicalSpace.SeparableSpace.exists_countable_dense (X α)
        ((_instX α).toUniformSpace.toTopologicalSpace) hSepSub
    refine @TopologicalSpace.SeparableSpace.mk (X α)
      (@univWitnessMetric (X α) n (ℱ α)
        (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
          (hW α))
        (hSep α)).toUniformSpace.toTopologicalSpace ⟨sSub, hscSub, ?_⟩
    rw [@Metric.dense_iff (X α)
      (@univWitnessMetric (X α) n (ℱ α)
        (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
          (hW α))
        (hSep α)).toPseudoMetricSpace]
    intro x ε hε
    obtain ⟨y, hy_ball, hy_s⟩ :=
      (@Metric.dense_iff (X α) (_instX α).toPseudoMetricSpace).mp hsdSub x
        (r α 0) ((hW α).r_pos 0)
    have hy_dist : @Dist.dist (X α) (_instX α).toDist y x < r α 0 := hy_ball
    refine ⟨y, (?_ : (witnessDistNat (hW α).definesAsymptoticDimLE y x : ℝ) < ε), hy_s⟩
    have h0 : witnessDistNat (hW α).definesAsymptoticDimLE y x = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [witnessDistNat_le_iff_mem_starSet (hW α).definesAsymptoticDimLE]
      obtain ⟨F, hF, hball⟩ := (@Metric.hasLebesgueNumberGE_def (X α)
        (_instX α).toPseudoMetricSpace (r α 0) (⋃ j, ℱ α 0 j)).mp
        ((hW α).hasLebesgueNumberGE 0) {y, x}
        (insert_nonempty y {x}) fun a ha c hc ↦ by
          rcases ha with rfl | ha <;> rcases hc with rfl | hc
          · simp [((hW α).r_pos 0).le]
          · rw [mem_singleton_iff.mp hc]; exact hy_dist.le
          · rw [mem_singleton_iff.mp ha, @dist_comm (X α) (_instX α).toPseudoMetricSpace]
            exact hy_dist.le
          · rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hc]; simp [((hW α).r_pos 0).le]
      exact mem_starSet_singleton_iff.mpr
        (Or.inr ⟨F, hF, hball (mem_insert y _), hball (mem_insert_of_mem y (mem_singleton _))⟩)
    rw [h0, Nat.cast_zero]
    exact hε
  let u₀ : Metric.UrysohnSpace := Classical.arbitrary Metric.UrysohnSpace
  have hex_urysohn : ∀ α : I, ∃ ψ : X α → Metric.UrysohnSpace,
      @Isometry (X α) Metric.UrysohnSpace
        (@univWitnessMetric (X α) n (ℱ α)
          (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
            (hW α))
          (hSep α)).toPseudoEMetricSpace _ ψ ∧ ψ (b α) = u₀ := fun α ↦
    @Metric.exists_isometry_urysohnSpace_pointed (X α)
      (@univWitnessMetric (X α) n (ℱ α)
        (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
          (hW α))
        (hSep α))
      (hX_sep α) (b α) u₀
  choose ψ hψ_isom hψ_base using hex_urysohn
  let U_u : Type u := ULift.{u} Metric.UrysohnSpace
  let _instUu : MetricSpace U_u :=
    @MetricSpace.induced U_u Metric.UrysohnSpace ULift.down ULift.down_injective inferInstance
  let f : W → U_u := fun w ↦ match w with
    | none => ULift.up u₀
    | some ⟨α, ⟨x, _⟩⟩ => ULift.up (ψ α x)
  have hf_isom : ∀ α : I, @Isometry (X α) U_u
      (@univWitnessMetric (X α) n (ℱ α)
        (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
          (hW α))
        (hSep α)).toPseudoEMetricSpace _instUu.toPseudoEMetricSpace
      (f ∘ wedgeIncl b α) := by
    intro α
    let _instMWα : MetricSpace (X α) :=
      @univWitnessMetric (X α) n (ℱ α)
        (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
          (hW α))
        (hSep α)
    refine @Isometry.of_dist_eq (X α) U_u _instMWα.toPseudoMetricSpace
      _instUu.toPseudoMetricSpace (f ∘ wedgeIncl b α) fun x y ↦ ?_
    have hfx : f (wedgeIncl b α x) = ULift.up (ψ α x) := by
      by_cases hx : x = b α
      · subst hx
        simp [f, hψ_base α]
      · simp [f, wedgeIncl_of_ne hx]
    have hfy : f (wedgeIncl b α y) = ULift.up (ψ α y) := by
      by_cases hy : y = b α
      · subst hy
        simp [f, hψ_base α]
      · simp [f, wedgeIncl_of_ne hy]
    rw [Function.comp_apply, Function.comp_apply, hfx, hfy]
    exact @Isometry.dist_eq (X α) Metric.UrysohnSpace _instMWα.toPseudoMetricSpace _
      (ψ α) (hψ_isom α) x y
  have hf_cont : @IsCoarselyContinuous W U_u _instMW _instUu f :=
    @wedge_to_coarselyContinuous I X _instX b n ℱ R r hW hBase hSep U_u _instUu f hf_isom
  have hwUu_le : @TopologicalSpace.topologicalWeight U_u _instUu.toUniformSpace.toTopologicalSpace ≤
      Cardinal.aleph0 := by
    have : MetricSpace U_u := _instUu
    have hSepUu : TopologicalSpace.SeparableSpace U_u :=
      separableSpace_ulift inferInstance inferInstance
    exact TopologicalSpace.topologicalWeight_le_aleph0_of_separableSpace U_u
  have hwUu_ge : Cardinal.aleph0 ≤
      @TopologicalSpace.topologicalWeight U_u _instUu.toUniformSpace.toTopologicalSpace := by
    obtain ⟨ψ_real, hψ_real⟩ := Metric.exists_isometry_urysohnSpace (X := ℝ)
    let emb : ℝ → U_u := ULift.up ∘ ψ_real
    have hemb_isom : @Isometry ℝ U_u _ _instUu.toPseudoEMetricSpace emb :=
      @Isometry.of_dist_eq ℝ U_u _ _instUu.toPseudoMetricSpace emb fun x y ↦
        hψ_real.dist_eq x y
    have hemb_top : @Topology.IsEmbedding ℝ U_u _ _instUu.toUniformSpace.toTopologicalSpace emb :=
      @Isometry.isEmbedding ℝ U_u _ _instUu.toPseudoEMetricSpace emb hemb_isom
    have hle := @TopologicalSpace.topologicalWeight_le_of_isEmbedding_lift ℝ U_u
      _ _instUu.toUniformSpace.toTopologicalSpace emb hemb_top
    rw [TopologicalSpace.topologicalWeight_real] at hle
    exact Cardinal.lift_le.{u, u}.mp (by simpa using hle)
  have hW_asdim : @HasAsdimLE n W _instMW :=
    univWitness_hasAsdimLE hDefW hSepW
  obtain ⟨Z, instZ, g, h, hg, hh, hcomp, hasdimZ, hwZ⟩ :=
    @mardesic_factorization_of_hasAsdimLE W U_u _instMW _instUu f hf_cont hwUu_ge n hW_asdim
  have hSepZ : @TopologicalSpace.SeparableSpace Z instZ.toUniformSpace.toTopologicalSpace :=
    @TopologicalSpace.separableSpace_of_topologicalWeight_le_aleph0 Z
      instZ.toUniformSpace.toTopologicalSpace (hwZ.trans hwUu_le)
  have huniv : ∀ (M : Type u) [MetricSpace M],
      TopologicalSpace.SeparableSpace M →
      @CoarseSpace.HasAsymptoticDimLE n M (CoarseSpace.ofPseudoMetricSpace M) →
      ∃ (Z_M : Set Z) (φ : M → Z_M),
        @IsCoarseEquiv M Z_M _ (@Subtype.metricSpace Z (fun z ↦ z ∈ Z_M) instZ) φ := by
    intro M _instM hSepM hAsdimM
    by_cases hM_empty : IsEmpty M
    · refine ⟨∅, isEmptyElim, ?_⟩
      let _instEmpty : MetricSpace (∅ : Set Z) :=
        @Subtype.metricSpace Z (fun z ↦ z ∈ (∅ : Set Z)) instZ
      refine ⟨?_, fun z ↦ False.elim z.2, ?_,
        ⟨1, zero_lt_one, fun x ↦ isEmptyElim x⟩,
        ⟨1, zero_lt_one, fun z ↦ False.elim z.2⟩⟩
      · rw [@isCoarselyContinuous_def M (∅ : Set Z) _ _instEmpty]
        intro D _ 𝒰 _ _
        refine ⟨0, le_rfl, ?_⟩
        rw [@Metric.isBoundedCover_def (∅ : Set Z) _instEmpty.toPseudoMetricSpace]
        rintro _ ⟨U, _, rfl⟩ _ ⟨x, _, rfl⟩
        exact isEmptyElim x
      · rw [@isCoarselyContinuous_def (∅ : Set Z) M _instEmpty _instM]
        intro D _ 𝒰 _ _
        refine ⟨0, le_rfl, ?_⟩
        rw [Metric.isBoundedCover_def]
        rintro _ ⟨U, _, rfl⟩ _ ⟨z, _, rfl⟩
        exact False.elim z.2
    · rw [not_isEmpty_iff] at hM_empty
      obtain ⟨α₀, ψ₀, hψ₀_isom, hψ₀_bij⟩ :=
        isometry_to_separableAsdimRep (hasAsdimLE_iff_hasAsymptoticDimLE.mpr hAsdimM)
      let α : I := ULift.up α₀
      have heq₁ : @IsCoarseEquiv M (X₀ α) _ (_instX₀ α) ψ₀ :=
        @isCoarseEquiv_of_surjective_isometry M (X₀ α) _ (_instX₀ α) ψ₀ hψ₀_isom hψ₀_bij.2
      obtain ⟨inv_sub, hinv_sub_cont, hinv_left, hinv_right⟩ := (heq_sub α).2
      have heq₂ : @IsCoarseEquiv (X₀ α) (X α) (_instX₀ α) (_instX α) inv_sub :=
        ⟨hinv_sub_cont, Subtype.val, (heq_sub α).1, hinv_right, hinv_left⟩
      have hemb₃ : @IsCoarseEmbedding (X α) W (_instX α) _instMW (wedgeIncl b α) :=
        @wedge_isCoarseEmbedding I X _instX b n ℱ R r hW hBase hSep α
      have hemb₄ : @IsCoarseEmbedding (X α) Z (_instX α) instZ (g ∘ wedgeIncl b α) := by
        rw [@isCoarseEmbedding_iff_preimage_isBounded (X α) Z (_instX α) instZ]
        have hcont₃ : @IsCoarselyContinuous (X α) W (_instX α) _instMW (wedgeIncl b α) := by
          rw [@isCoarselyContinuous_iff_isBornologous (X α) W (_instX α) _instMW]
          exact @CoarseSpace.IsCoarseEmbedding.isBornologous (X α) W
            (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace)
            (@CoarseSpace.ofPseudoMetricSpace W _instMW.toPseudoMetricSpace)
            (wedgeIncl b α)
            ((@isCoarseEmbedding_iff (X α) W (_instX α) _instMW).mp hemb₃)
        refine ⟨@IsCoarselyContinuous.comp (X α) W Z (_instX α) _instMW instZ g (wedgeIncl b α)
          hg hcont₃, fun D hD 𝒱 h𝒱 ↦ ?_⟩
        obtain ⟨Sh, hSh₀, hSh⟩ := hh.isBoundedCover_image hD h𝒱
        have hf_emb : @IsCoarseEmbedding (X α) U_u (_instX α) _instUu (f ∘ wedgeIncl b α) := by
          let _instMWα : MetricSpace (X α) :=
            @univWitnessMetric (X α) n (ℱ α)
              (@WitnessesAsymptoticDimLE.definesAsymptoticDimLE (X α) (_instX α) n (ℱ α) (R α) (r α)
                (hW α))
              (hSep α)
          have hid_eq := @univWitness_id_isCoarseEquiv (X α) (_instX α) n (ℱ α) (R α) (r α)
            (hW α) (hSep α)
          have hisom_emb : @IsCoarseEmbedding (X α) U_u _instMWα _instUu (f ∘ wedgeIncl b α) := by
            rw [@isCoarseEmbedding_iff_preimage_isBounded (X α) U_u _instMWα _instUu]
            refine ⟨?_, fun D' hD' 𝒱' h𝒱' ↦ ⟨D', hD', ?_⟩⟩
            · rw [@isCoarselyContinuous_def (X α) U_u _instMWα _instUu]
              intro D' hD' 𝒰' _ h𝒰'
              refine ⟨D', hD', ?_⟩
              rw [@Metric.isBoundedCover_def U_u _instUu.toPseudoMetricSpace]
              rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
              rw [@Isometry.dist_eq (X α) U_u _instMWα.toPseudoMetricSpace
                _instUu.toPseudoMetricSpace (f ∘ wedgeIncl b α) (hf_isom α)]
              exact (@Metric.isBoundedCover_def (X α) _instMWα.toPseudoMetricSpace D' 𝒰').mp
                h𝒰' U hU x hx y hy
            · rw [@Metric.isBoundedCover_def (X α) _instMWα.toPseudoMetricSpace]
              rintro _ ⟨V, hV, rfl⟩ x hx y hy
              rw [← @Isometry.dist_eq (X α) U_u _instMWα.toPseudoMetricSpace
                _instUu.toPseudoMetricSpace (f ∘ wedgeIncl b α) (hf_isom α)]
              exact (@Metric.isBoundedCover_def U_u _instUu.toPseudoMetricSpace D' 𝒱').mp
                h𝒱' V hV _ hx _ hy
          rw [@isCoarseEmbedding_iff (X α) U_u (_instX α) _instUu]
          rw [@isCoarseEmbedding_iff (X α) U_u _instMWα _instUu] at hisom_emb
          rw [@isCoarseEquiv_iff (X α) (X α) (_instX α) _instMWα] at hid_eq
          have hid_emb := @CoarseSpace.IsCoarseEquiv.isCoarseEmbedding (X α) (X α)
            (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace)
            (@CoarseSpace.ofPseudoMetricSpace (X α) _instMWα.toPseudoMetricSpace) id hid_eq
          exact @CoarseSpace.IsCoarseEmbedding.comp (X α) (X α) U_u
            (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace)
            (@CoarseSpace.ofPseudoMetricSpace (X α) _instMWα.toPseudoMetricSpace)
            (@CoarseSpace.ofPseudoMetricSpace U_u _instUu.toPseudoMetricSpace)
            (f ∘ wedgeIncl b α) id hisom_emb hid_emb
        obtain ⟨S_all, hS_all₀, hS_all⟩ :=
          ((@isCoarseEmbedding_iff_preimage_isBounded (X α) U_u (_instX α) _instUu).mp hf_emb).2
            Sh hSh₀ ((Set.image h) '' 𝒱) hSh
        refine ⟨S_all, hS_all₀, ?_⟩
        rw [@Metric.isBoundedCover_def (X α) (_instX α).toPseudoMetricSpace]
        rintro _ ⟨V, hV, rfl⟩ x hx y hy
        have hsub : (g ∘ wedgeIncl b α) ⁻¹' V ⊆ (f ∘ wedgeIncl b α) ⁻¹' (h '' V) := by
          intro z hz
          rw [mem_preimage, Function.comp_apply, hcomp, Function.comp_apply]
          exact mem_image_of_mem h hz
        exact (@Metric.isBoundedCover_def (X α) (_instX α).toPseudoMetricSpace S_all _).mp hS_all
          ((f ∘ wedgeIncl b α) ⁻¹' (h '' V)) (mem_image_of_mem _ (mem_image_of_mem _ hV))
          x (hsub hx) y (hsub hy)
      let fullMap : M → Z := (g ∘ wedgeIncl b α) ∘ inv_sub ∘ ψ₀
      have hfull_emb : @IsCoarseEmbedding M Z _ instZ fullMap := by
        rw [@isCoarseEmbedding_iff M Z _ instZ]
        have h1 : @CoarseSpace.IsCoarseEquiv M (X₀ α)
            (CoarseSpace.ofPseudoMetricSpace M)
            (@CoarseSpace.ofPseudoMetricSpace (X₀ α) (_instX₀ α).toPseudoMetricSpace) ψ₀ :=
          (@isCoarseEquiv_iff M (X₀ α) _ (_instX₀ α)).mp heq₁
        have h2 : @CoarseSpace.IsCoarseEquiv (X₀ α) (X α)
            (@CoarseSpace.ofPseudoMetricSpace (X₀ α) (_instX₀ α).toPseudoMetricSpace)
            (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace) inv_sub :=
          (@isCoarseEquiv_iff (X₀ α) (X α) (_instX₀ α) (_instX α)).mp heq₂
        have h3 : @CoarseSpace.IsCoarseEmbedding (X α) Z
            (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace)
            (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace) (g ∘ wedgeIncl b α) :=
          (@isCoarseEmbedding_iff (X α) Z (_instX α) instZ).mp hemb₄
        have h12_emb := @CoarseSpace.IsCoarseEquiv.isCoarseEmbedding M (X α)
          (CoarseSpace.ofPseudoMetricSpace M)
          (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace)
          (inv_sub ∘ ψ₀)
          (@CoarseSpace.IsCoarseEquiv.comp M (X₀ α) (X α)
            (CoarseSpace.ofPseudoMetricSpace M)
            (@CoarseSpace.ofPseudoMetricSpace (X₀ α) (_instX₀ α).toPseudoMetricSpace)
            (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace)
            inv_sub ψ₀ h2 h1)
        exact @CoarseSpace.IsCoarseEmbedding.comp M (X α) Z
          (CoarseSpace.ofPseudoMetricSpace M)
          (@CoarseSpace.ofPseudoMetricSpace (X α) (_instX α).toPseudoMetricSpace)
          (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace)
          (g ∘ wedgeIncl b α) (inv_sub ∘ ψ₀) h3 h12_emb
      exact ⟨Set.range fullMap, Set.rangeFactorization fullMap,
        (@isCoarseEmbedding_def M Z _ instZ fullMap).mp hfull_emb⟩
  have hasdim_eq : @CoarseSpace.asymptoticDim Z
      (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace) = n := by
    apply le_antisymm
    · exact (@CoarseSpace.asymptoticDim_le_natCast_iff Z
        (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace) n).mpr hasdimZ
    · let E_n : Type u := ULift.{u} (Fin n → ℝ)
      let _instEn : MetricSpace E_n :=
        @MetricSpace.induced E_n (Fin n → ℝ) ULift.down ULift.down_injective inferInstance
      have hSepEn : @TopologicalSpace.SeparableSpace E_n
          _instEn.toUniformSpace.toTopologicalSpace :=
        separableSpace_ulift inferInstance inferInstance
      have heq_En : @IsCoarseEquiv E_n (Fin n → ℝ) _instEn _ ULift.down :=
        @isCoarseEquiv_of_surjective_isometry E_n (Fin n → ℝ) _instEn _ ULift.down
          (@Isometry.of_dist_eq E_n (Fin n → ℝ) _instEn.toPseudoMetricSpace _ ULift.down
            fun _ _ ↦ rfl)
          ULift.down_surjective
      have hasdim_En : @CoarseSpace.asymptoticDim E_n
          (@CoarseSpace.ofPseudoMetricSpace E_n _instEn.toPseudoMetricSpace) = n := by
        have h1 := (@isCoarseEquiv_iff E_n (Fin n → ℝ) _instEn _).mp heq_En
        have hdim_eq := @CoarseSpace.IsCoarseEquiv.asymptoticDim_eq E_n (Fin n → ℝ)
          (@CoarseSpace.ofPseudoMetricSpace E_n _instEn.toPseudoMetricSpace)
          (CoarseSpace.ofPseudoMetricSpace (Fin n → ℝ)) ULift.down h1
        exact hdim_eq.trans (Metric.asymptoticDim_pi_real n)
      obtain ⟨Z_En, φ, hφ⟩ := @huniv E_n _instEn hSepEn
        ((@CoarseSpace.asymptoticDim_le_natCast_iff E_n
          (@CoarseSpace.ofPseudoMetricSpace E_n _instEn.toPseudoMetricSpace) n).mp hasdim_En.le)
      let _instZEn : MetricSpace Z_En := @Subtype.metricSpace Z (fun z ↦ z ∈ Z_En) instZ
      have hval_emb : @CoarseSpace.IsCoarseEmbedding Z_En Z
          (@CoarseSpace.ofPseudoMetricSpace Z_En _instZEn.toPseudoMetricSpace)
          (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace) Subtype.val := by
        rw [← @isCoarseEmbedding_iff Z_En Z _instZEn instZ,
          @isCoarseEmbedding_iff_preimage_isBounded Z_En Z _instZEn instZ]
        refine ⟨?_, fun D hD 𝒱 h𝒱 ↦ ⟨D, hD, ?_⟩⟩
        · rw [@isCoarselyContinuous_def Z_En Z _instZEn instZ]
          refine fun D hD 𝒰 _ h𝒰 ↦ ⟨D, hD, ?_⟩
          rw [@Metric.isBoundedCover_def Z instZ.toPseudoMetricSpace]
          rintro _ ⟨U, hU, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩
          exact (@Metric.isBoundedCover_def Z_En
            _instZEn.toPseudoMetricSpace D 𝒰).mp h𝒰 U hU a ha c hc
        · rw [@Metric.isBoundedCover_def Z_En _instZEn.toPseudoMetricSpace]
          rintro _ ⟨V, hV, rfl⟩ a ha c hc
          exact (@Metric.isBoundedCover_def Z
            instZ.toPseudoMetricSpace D 𝒱).mp h𝒱 V hV a.1 ha c.1 hc
      have hφ_emb := @CoarseSpace.IsCoarseEquiv.isCoarseEmbedding E_n Z_En
        (@CoarseSpace.ofPseudoMetricSpace E_n _instEn.toPseudoMetricSpace)
        (@CoarseSpace.ofPseudoMetricSpace Z_En _instZEn.toPseudoMetricSpace) φ
        ((@isCoarseEquiv_iff E_n Z_En _instEn _instZEn).mp hφ)
      have hcomp_emb : @CoarseSpace.IsCoarseEmbedding E_n Z
          (@CoarseSpace.ofPseudoMetricSpace E_n _instEn.toPseudoMetricSpace)
          (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace)
          (Subtype.val ∘ φ) :=
        @CoarseSpace.IsCoarseEmbedding.comp E_n Z_En Z
          (@CoarseSpace.ofPseudoMetricSpace E_n _instEn.toPseudoMetricSpace)
          (@CoarseSpace.ofPseudoMetricSpace Z_En _instZEn.toPseudoMetricSpace)
          (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace)
          Subtype.val φ hval_emb hφ_emb
      exact hasdim_En ▸ @CoarseSpace.IsCoarseEmbedding.asymptoticDim_le E_n Z
        (@CoarseSpace.ofPseudoMetricSpace E_n _instEn.toPseudoMetricSpace)
        (@CoarseSpace.ofPseudoMetricSpace Z instZ.toPseudoMetricSpace)
        (Subtype.val ∘ φ) hcomp_emb
  exact ⟨Z, instZ, hSepZ, hasdim_eq, fun M instM hSepM hAsdimM ↦ @huniv M instM hSepM hAsdimM⟩

end Theorem12UniversalSpace

end Papers.arxiv_2203_03274
