module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14286.AugmentedHomology
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Combinatorial Homology Tools: Restrictions, Simplicial Vertices, and Skeletons

Combinatorial applications of the augmented simplicial chain complex engine supporting Sections 3,
4, and 6 of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum Algorithms for
Topological Data Analysis* (`arXiv:2209.14286`).

## Main definitions

* `Papers.arxiv_2209_14286.restrictComplex`: restriction of a simplicial complex to a vertex
  subset.
* `Papers.arxiv_2209_14286.closedStarSub`: closed star of a vertex in a simplicial complex.
* `Papers.arxiv_2209_14286.indepOn`: induced independence complex `I(F[S])`.
* `Papers.arxiv_2209_14286.kSkeletonSimplex`: `k`-skeleton of the `n`-simplex (`main.tex:540`).

## Main results

* `Papers.arxiv_2209_14286.simplicialBettiNumber_cliqueComplex_disjointUnion`: additivity of
  Betti numbers across disconnected components of a graph.
* `Papers.arxiv_2209_14286.simplicialBettiNumber_congr_iso`: graph-isomorphism invariance of
  clique-complex Betti numbers.
* `Papers.arxiv_2209_14286.reducedBettiNumber_indepOn_of_isClique`: reduced Betti numbers of
  independence complexes on cliques.
* `Papers.arxiv_2209_14286.reducedBettiNumber_indepOn_of_simplicial`: simplicial-vertex
  splitting formula for induced independence complexes.
* `Papers.arxiv_2209_14286.simplicialBettiNumber_cliqueComplex_eq_zero_of_vertexCover`:
  universal homology vanishing above the size of a vertex cover of `Gᶜ`.
* `Papers.arxiv_2209_14286.simplicialBettiNumber_kSkeletonSimplex`:
  `β_k(skel_k Δ^n) = choose n (k + 1)` (`main.tex:540`).
-/

public section

namespace Papers.arxiv_2209_14286

universe u

section Combinatorial

variable {V : Type*}

/-- Restriction of a simplicial complex `K` to faces contained in a vertex subset `S`. -/
def restrictComplex (K : PreAbstractSimplicialComplex V) (S : Set V) :
    PreAbstractSimplicialComplex V where
  faces := {σ ∈ K | ∀ v ∈ σ, v ∈ S}
  isRelLowerSet_faces := fun _ ⟨hK, hS⟩ =>
    ⟨(K.isRelLowerSet_faces hK).1, fun _ hsub hne =>
      ⟨(K.isRelLowerSet_faces hK).2 hsub hne, fun v hv => hS v (hsub hv)⟩⟩

/-- Membership in `restrictComplex K S`. -/
theorem mem_restrictComplex_iff {K : PreAbstractSimplicialComplex V} {S : Set V} {σ : Finset V} :
    σ ∈ restrictComplex K S ↔ σ ∈ K ∧ ∀ v ∈ σ, v ∈ S :=
  Iff.rfl

/-- Closed star of a vertex `v` in a simplicial complex `K`: faces `σ ∈ K` such that
`insert v σ ∈ K`. -/
def closedStarSub [DecidableEq V] (K : PreAbstractSimplicialComplex V) (v : V) :
    PreAbstractSimplicialComplex V where
  faces := {σ ∈ K | insert v σ ∈ K}
  isRelLowerSet_faces := fun _ ⟨hK, hins⟩ =>
    ⟨(K.isRelLowerSet_faces hK).1, fun _ hsub hne =>
      ⟨(K.isRelLowerSet_faces hK).2 hsub hne,
        (K.isRelLowerSet_faces hins).2 (Finset.insert_subset_insert v hsub)
          (Finset.insert_nonempty v _)⟩⟩

/-- Whenever `{v} ∈ K`, `closedStarSub K v` is a cone with apex `v`. -/
theorem isConeApex_closedStarSub [LinearOrder V] {K : PreAbstractSimplicialComplex V} {v : V}
    (hv : {v} ∈ K) :
    IsConeApex (closedStarSub K v) v := by
  refine ⟨⟨hv, by simpa using hv⟩, fun σ ⟨_, hins⟩ => ⟨hins, by simpa using hins⟩⟩

/-- The induced independence complex `I(F[S])` of a graph `F` on vertex subset `S : Finset V`. -/
def indepOn (F : SimpleGraph V) (S : Finset V) : PreAbstractSimplicialComplex V :=
  restrictComplex (cliqueComplex Fᶜ).toPreAbstractSimplicialComplex (S : Set V)

/-- Membership in `indepOn F S`. -/
theorem mem_indepOn_iff {F : SimpleGraph V} {S : Finset V} {σ : Finset V} :
    σ ∈ indepOn F S ↔ σ.Nonempty ∧ (∀ v ∈ σ, v ∈ S) ∧ F.IsIndepSet (σ : Set V) := by
  simp only [indepOn, mem_restrictComplex_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_cliqueComplex_iff, SimpleGraph.isIndepSet_iff, SimpleGraph.isClique_iff,
    Set.Pairwise, SimpleGraph.compl_adj, ne_eq]
  constructor
  · rintro ⟨⟨hne, hcl⟩, hS⟩
    exact ⟨hne, hS, fun x hx y hy hxy => (hcl hx hy hxy).2⟩
  · rintro ⟨hne, hS, hind⟩
    exact ⟨⟨hne, fun x hx y hy hxy => ⟨hxy, hind hx hy hxy⟩⟩, hS⟩

/-- On the full vertex set, `indepOn F Finset.univ` equals `cliqueComplex Fᶜ`. -/
theorem indepOn_univ [Fintype V] (F : SimpleGraph V) :
    indepOn F Finset.univ = (cliqueComplex Fᶜ).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun σ => ?_
  simp [indepOn, mem_restrictComplex_iff]

/-- On the empty vertex set, `indepOn F ∅ = ⊥`. -/
theorem indepOn_empty (F : SimpleGraph V) : indepOn F ∅ = ⊥ := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_indepOn_iff, Finset.notMem_empty, imp_false]
  constructor
  · rintro ⟨⟨v, hv⟩, h, _⟩
    exact (h v hv).elim
  · exact False.elim

end Combinatorial

section FiniteCombinatorial

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Reduced Betti numbers of `restrictComplex (cliqueComplex G) S` agree with those of
`cliqueComplex (G.induce S)`. -/
theorem reducedBettiNumber_restrictComplex_cliqueComplex (G : SimpleGraph V) (S : Set V)
    [Fintype S] (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    reducedBettiNumber
        (restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex S) 𝕜 m =
      reducedBettiNumber (cliqueComplex (G.induce S)).toPreAbstractSimplicialComplex 𝕜 m := by
  classical
  let K₁ := restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex S
  let K₂ := (cliqueComplex (G.induce S)).toPreAbstractSimplicialComplex
  let faceEquiv : ∀ r, AugFace K₂ r ≃ AugFace K₁ r := fun r =>
    { toFun := fun s =>
        ⟨s.1.map ⟨Subtype.val, Subtype.val_injective⟩, by
          refine ⟨?_, by rw [Finset.card_map, s.2.2]⟩
          rcases s.2.1 with h0 | hmem
          · left; simp [h0]
          · right
            obtain ⟨hne, hcl⟩ := mem_cliqueComplex_iff.mp hmem
            refine ⟨mem_cliqueComplex_iff.mpr ⟨hne.map, ?_⟩, ?_⟩
            · intro x hx y hy hxy
              rw [Finset.mem_coe, Finset.mem_map] at hx hy
              obtain ⟨⟨x', hxS⟩, hx', rfl⟩ := hx
              obtain ⟨⟨y', hyS⟩, hy', rfl⟩ := hy
              exact hcl hx' hy' (fun h => hxy (congrArg Subtype.val h))
            · intro x hx
              rw [Finset.mem_map] at hx
              obtain ⟨⟨x', hxS⟩, _, rfl⟩ := hx
              exact hxS⟩
      invFun := fun s =>
        ⟨s.1.preimage (Subtype.val : S → V) Subtype.val_injective.injOn, by
          have hsub : ∀ v ∈ s.1, v ∈ S := by
            intro v hv
            rcases s.2.1 with h0 | hmem
            · rw [h0] at hv; exact (Finset.notMem_empty v hv).elim
            · exact hmem.2 v hv
          have hcard :
              (s.1.preimage (Subtype.val : S → V) Subtype.val_injective.injOn).card = r := by
            have hmap :
                (s.1.preimage (Subtype.val : S → V) Subtype.val_injective.injOn).map
                  ⟨Subtype.val, Subtype.val_injective⟩ = s.1 := by
              ext x
              simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hx; exact ⟨⟨x, hsub x hx⟩, hx, rfl⟩
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap, s.2.2]
          refine ⟨?_, hcard⟩
          rcases s.2.1 with h0 | hmem
          · left; simp [h0]
          · right
            obtain ⟨hne, hcl⟩ := mem_cliqueComplex_iff.mp hmem.1
            refine mem_cliqueComplex_iff.mpr ⟨?_, ?_⟩
            · obtain ⟨v, hv⟩ := hne
              exact ⟨⟨v, hsub v hv⟩, Finset.mem_preimage.mpr hv⟩
            · intro x hx y hy hxy
              exact hcl (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy)
                (fun h => hxy (Subtype.ext h))⟩
      left_inv := fun s => by
        apply Subtype.ext
        ext x
        simp
      right_inv := fun s => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hx
          have hxS : x ∈ S := by
            rcases s.2.1 with h0 | hmem
            · rw [h0] at hx; exact (Finset.notMem_empty x hx).elim
            · exact hmem.2 x hx
          exact ⟨⟨x, hxS⟩, hx, rfl⟩ }
  let e : ∀ r, AugChain K₂ 𝕜 r ≃ₗ[𝕜] AugChain K₁ 𝕜 r := fun r =>
    Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (faceEquiv r)
  have hcomm : ∀ r x,
      augBoundary K₁ 𝕜 r (e (r + 1) x) = e r (augBoundary K₂ 𝕜 r x) := by
    intro r x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single s c =>
      simp only [e, Finsupp.domLCongr_single, augBoundary_single, map_smul]
      congr 1
      rw [augBoundaryCell_eq_sum, augBoundaryCell_eq_sum]
      rw [map_sum]
      symm
      refine Finset.sum_bij
        (fun a _ => (⟨a.1.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩ :
          {x // x ∈ (faceEquiv (r + 1) s).1}))
        (fun _ _ => Finset.mem_attach _ _)
        (fun a₁ _ a₂ _ h => Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : {x // x ∈ (faceEquiv (r + 1) s).1} → V) h)))
        (fun b _ => by
          obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp b.2
          exact ⟨⟨a, ha⟩, Finset.mem_attach _ _, Subtype.ext hab⟩)
        (fun a _ => ?_)
      simp only [map_smul, Finsupp.domLCongr_single]
      have hsign : posSign 𝕜 (faceEquiv (r + 1) s).1 a.1.1 = posSign 𝕜 s.1 a.1 := by
        rw [posSign_eq_pow, posSign_eq_pow]
        congr 1
        have hEq : (faceEquiv (r + 1) s).1.filter (· < a.1.1) =
            (s.1.filter (· < a.1)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext x
          simp only [faceEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
            exact ⟨y, ⟨hy, hlt⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, hlt⟩
        rw [hEq, Finset.card_map]
      have her :
          augErase (faceEquiv (r + 1) s) (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩) =
            faceEquiv r (augErase s a.2) := by
        apply Subtype.ext
        ext x
        simp only [augErase_val, faceEquiv, Equiv.coe_fn_mk, Finset.mem_erase, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hne, y, hy, rfl⟩
          exact ⟨y, ⟨fun h => hne (congrArg Subtype.val h), hy⟩, rfl⟩
        · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
          exact ⟨fun h => hne (Subtype.ext h), y, hy, rfl⟩
      rw [hsign, her]
  exact (FiniteChainComplex.betti_eq_of_iso (A := augChainComplex K₂ 𝕜)
    (B := augChainComplex K₁ 𝕜) e hcomm m).symm

/-- Disjoint-union additivity of simplicial Betti numbers of clique complexes: if `S` and `Sᶜ`
are nonempty and have no edges between them in `G`, then
`β_k(Cl(G)) = β_k(Cl(G[S])) + β_k(Cl(G[Sᶜ]))` for every `k : ℕ`. -/
theorem simplicialBettiNumber_cliqueComplex_disjointUnion (G : SimpleGraph V) (S : Finset V)
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v)
    (𝕜 : Type*) [Field 𝕜] (k : ℕ) :
    simplicialBettiNumber (cliqueComplex G) 𝕜 k =
      simplicialBettiNumber (cliqueComplex (G.induce (S : Set V))) 𝕜 k +
        simplicialBettiNumber (cliqueComplex (G.induce ((Sᶜ : Finset V) : Set V))) 𝕜 k := by
  let A := restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex (S : Set V)
  let B :=
    restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex ((Sᶜ : Finset V) : Set V)
  have hsup : A ⊔ B = (cliqueComplex G).toPreAbstractSimplicialComplex := by
    apply le_antisymm
    · exact sup_le (fun _ h => h.1) (fun _ h => h.1)
    · intro σ hσ
      obtain ⟨⟨v, hvσ⟩, hcl⟩ := mem_cliqueComplex_iff.mp hσ
      by_cases hvS : v ∈ S
      · refine Or.inl ⟨hσ, fun w hwσ => ?_⟩
        by_contra hwS
        have hvw : v ≠ w := fun h => hwS (h ▸ hvS)
        exact hcut v hvS w hwS (hcl hvσ hwσ hvw)
      · refine Or.inr ⟨hσ, fun w hwσ => Finset.mem_compl.mpr ?_⟩
        intro hwS
        have hvw : w ≠ v := fun h => hvS (h ▸ hwS)
        exact hcut w hwS v hvS (hcl hwσ hvσ hvw)
  have hinf : A ⊓ B = ⊥ := by
    refine SetLike.ext fun σ => ?_
    rw [PreAbstractSimplicialComplex.mem_inf]
    constructor
    · rintro ⟨⟨hσ, hσS⟩, ⟨_, hσSc⟩⟩
      obtain ⟨v, hv⟩ := (mem_cliqueComplex_iff.mp hσ).1
      exact (Finset.mem_compl.mp (hσSc v hv) (hσS v hv)).elim
    · exact False.elim
  have hAeq : ∀ m, reducedBettiNumber A 𝕜 m =
      reducedBettiNumber
        (cliqueComplex (G.induce (S : Set V))).toPreAbstractSimplicialComplex 𝕜 m :=
    reducedBettiNumber_restrictComplex_cliqueComplex G (S : Set V) 𝕜
  have hBeq : ∀ m, reducedBettiNumber B 𝕜 m =
      reducedBettiNumber
        (cliqueComplex (G.induce ((Sᶜ : Finset V) : Set V))).toPreAbstractSimplicialComplex 𝕜 m :=
    reducedBettiNumber_restrictComplex_cliqueComplex G ((Sᶜ : Finset V) : Set V) 𝕜
  cases k with
  | zero =>
    obtain ⟨v₁, hv₁⟩ := hS
    obtain ⟨v₂, hv₂⟩ := hSc
    have : Nonempty V := ⟨v₁⟩
    have : Nonempty (S : Set V) := ⟨⟨v₁, hv₁⟩⟩
    have : Nonempty ((Sᶜ : Finset V) : Set V) := ⟨⟨v₂, hv₂⟩⟩
    have hA0 : reducedBettiNumber A 𝕜 0 = 0 :=
      reducedBettiNumber_zero_of_singleton_mem
        (mem_restrictComplex_iff.mpr
          ⟨(cliqueComplex G).singleton_mem v₁,
            fun w hw => (Finset.mem_singleton.mp hw) ▸ hv₁⟩) 𝕜
    have hB0 : reducedBettiNumber B 𝕜 0 = 0 :=
      reducedBettiNumber_zero_of_singleton_mem
        (mem_restrictComplex_iff.mpr
          ⟨(cliqueComplex G).singleton_mem v₂,
            fun w hw => (Finset.mem_singleton.mp hw) ▸ hv₂⟩) 𝕜
    have h1 := reducedBettiNumber_sup_of_inf_bot_one hinf 𝕜 hA0 hB0
    rw [hsup, hAeq 1, hBeq 1] at h1
    have hG := reducedBettiNumber_one_add_one (cliqueComplex G) 𝕜
    have hG1 := reducedBettiNumber_one_add_one (cliqueComplex (G.induce (S : Set V))) 𝕜
    have hG2 := reducedBettiNumber_one_add_one
      (cliqueComplex (G.induce ((Sᶜ : Finset V) : Set V))) 𝕜
    omega
  | succ m =>
    have h2 := reducedBettiNumber_sup_of_inf_bot_succ hinf 𝕜 m
    rw [hsup, hAeq (m + 2), hBeq (m + 2)] at h2
    rw [← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber,
      ← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber,
      ← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber]
    exact h2

/-- Helper for `simplicialBettiNumber_congr_iso`: order-preserving graph isomorphisms preserve
reduced Betti numbers. -/
private theorem reducedBettiNumber_congr_orderIso {V₁ W : Type u} [Fintype V₁] [Fintype W]
    [LinearOrder V₁] [LinearOrder W] {G : SimpleGraph V₁} {H : SimpleGraph W} (e : G ≃g H)
    (hord : ∀ x y : V₁, x < y ↔ e x < e y) (𝕜 : Type u) [Field 𝕜] (m : ℕ) :
    reducedBettiNumber (cliqueComplex G).toPreAbstractSimplicialComplex 𝕜 m =
      reducedBettiNumber (cliqueComplex H).toPreAbstractSimplicialComplex 𝕜 m := by
  let faceEquiv : ∀ r,
      AugFace (cliqueComplex G).toPreAbstractSimplicialComplex r ≃
        AugFace (cliqueComplex H).toPreAbstractSimplicialComplex r := fun r =>
    { toFun := fun s =>
        ⟨s.1.map e.toEquiv.toEmbedding, by
          refine ⟨?_, by rw [Finset.card_map, s.2.2]⟩
          rcases s.2.1 with h0 | hmem
          · left; simp [h0]
          · right
            obtain ⟨hne, hcl⟩ := mem_cliqueComplex_iff.mp hmem
            refine mem_cliqueComplex_iff.mpr ⟨hne.map, ?_⟩
            intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_map] at hx hy
            obtain ⟨x', hx', rfl⟩ := hx
            obtain ⟨y', hy', rfl⟩ := hy
            exact e.map_rel_iff.mpr (hcl hx' hy' (fun h => hxy (congrArg e h)))⟩
      invFun := fun s =>
        ⟨s.1.map e.symm.toEquiv.toEmbedding, by
          refine ⟨?_, by rw [Finset.card_map, s.2.2]⟩
          rcases s.2.1 with h0 | hmem
          · left; simp [h0]
          · right
            obtain ⟨hne, hcl⟩ := mem_cliqueComplex_iff.mp hmem
            refine mem_cliqueComplex_iff.mpr ⟨hne.map, ?_⟩
            intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_map] at hx hy
            obtain ⟨x', hx', rfl⟩ := hx
            obtain ⟨y', hy', rfl⟩ := hy
            exact e.symm.map_rel_iff.mpr (hcl hx' hy' (fun h => hxy (congrArg e.symm h)))⟩
      left_inv := fun s => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
      right_inv := fun s => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩ }
  let eqv : ∀ r,
      AugChain (cliqueComplex G).toPreAbstractSimplicialComplex 𝕜 r ≃ₗ[𝕜]
        AugChain (cliqueComplex H).toPreAbstractSimplicialComplex 𝕜 r := fun r =>
    Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (faceEquiv r)
  have hcomm : ∀ r x,
      augBoundary (cliqueComplex H).toPreAbstractSimplicialComplex 𝕜 r (eqv (r + 1) x) =
        eqv r (augBoundary (cliqueComplex G).toPreAbstractSimplicialComplex 𝕜 r x) := by
    intro r x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | single s c =>
      simp only [eqv, Finsupp.domLCongr_single, augBoundary_single, map_smul]
      congr 1
      rw [augBoundaryCell_eq_sum, augBoundaryCell_eq_sum]
      rw [map_sum]
      symm
      refine Finset.sum_bij
        (fun a _ => ⟨e a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun a₁ _ a₂ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
        (fun b _ => by
          obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp b.2
          exact ⟨⟨a, ha⟩, Finset.mem_attach _ _, Subtype.ext hab⟩)
        (fun a _ => ?_)
      simp only [map_smul, Finsupp.domLCongr_single]
      have hsign : posSign 𝕜 (faceEquiv (r + 1) s).1 (e a.1) = posSign 𝕜 s.1 a.1 := by
        rw [posSign_eq_pow, posSign_eq_pow]
        congr 1
        have hEq : (faceEquiv (r + 1) s).1.filter (· < e a.1) =
            (s.1.filter (· < a.1)).map e.toEquiv.toEmbedding := by
          ext x
          simp only [faceEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_map,
            Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hlt⟩
            exact ⟨y, ⟨hy, (hord y a.1).mpr hlt⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
            exact ⟨⟨y, hy, rfl⟩, (hord y a.1).mp hlt⟩
        rw [hEq, Finset.card_map]
      have her :
          augErase (faceEquiv (r + 1) s) (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩) =
            faceEquiv r (augErase s a.2) := by
        apply Subtype.ext
        ext x
        simp only [augErase_val, faceEquiv, Equiv.coe_fn_mk, Finset.mem_erase, Finset.mem_map,
          Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨hne, y, hy, rfl⟩
          exact ⟨y, ⟨fun h => hne (congrArg e h), hy⟩, rfl⟩
        · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
          exact ⟨fun h => hne (e.injective h), y, hy, rfl⟩
      rw [hsign, her]
  exact FiniteChainComplex.betti_eq_of_iso
    (A := augChainComplex (cliqueComplex G).toPreAbstractSimplicialComplex 𝕜)
    (B := augChainComplex (cliqueComplex H).toPreAbstractSimplicialComplex 𝕜)
    eqv hcomm m

/-- On a clique `C` of `F`, `indepOn F C` has only `0`-simplices; its reduced Betti numbers are
`1` at `m = 0` iff `C = ∅`, and `0` for all `m ≥ 2`. -/
theorem reducedBettiNumber_indepOn_of_isClique {F : SimpleGraph V} {C : Finset V}
    (hC : F.IsClique (C : Set V)) (𝕜 : Type*) [Field 𝕜] :
    (reducedBettiNumber (indepOn F C) 𝕜 0 = if C = ∅ then 1 else 0) ∧
    (∀ m, reducedBettiNumber (indepOn F C) 𝕜 (m + 2) = 0) := by
  have hcard_le_one : ∀ σ ∈ indepOn F C, σ.card = 1 := by
    intro σ hσ
    obtain ⟨⟨v, hv⟩, hsub, hind⟩ := mem_indepOn_iff.mp hσ
    have hEq : σ = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw => by
      by_contra hne
      exact hind hw hv hne (hC (hsub w hw) (hsub v hv) hne)⟩
    rw [hEq, Finset.card_singleton]
  constructor
  · by_cases hCe : C = ∅
    · subst hCe
      simp only [↓reduceIte, indepOn_empty, reducedBettiNumber_bot_zero]
    · simp only [hCe, ↓reduceIte]
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hCe
      have hv_mem : ({v} : Finset V) ∈ indepOn F C :=
        mem_indepOn_iff.mpr ⟨Finset.singleton_nonempty v,
          fun w hw => (Finset.mem_singleton.mp hw) ▸ hv, by simp [SimpleGraph.isIndepSet_iff]⟩
      exact reducedBettiNumber_zero_of_singleton_mem hv_mem 𝕜
  · intro m
    rw [reducedBettiNumber_eq_betti, FiniteChainComplex.betti_eq]
    have : IsEmpty (AugFace (indepOn F C) (m + 2)) :=
      ⟨fun s => by
        have hne : s.1 ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
        have hc := hcard_le_one s.1 (s.2.1.resolve_left hne)
        have h2 := s.2.2
        omega⟩
    have h0 : Module.finrank 𝕜 (AugChain (indepOn F C) 𝕜 (m + 2)) = 0 := by
      have : Subsingleton (AugChain (indepOn F C) 𝕜 (m + 2)) := Unique.instSubsingleton
      exact Module.finrank_zero_of_subsingleton
    have hle : Module.finrank 𝕜 ((augChainComplex (indepOn F C) 𝕜).cycles (m + 2)) ≤ 0 :=
      h0 ▸ Submodule.finrank_le _
    omega

/-- **Simplicial-Vertex Splitting Theorem**: if `v ∈ S` is a simplicial vertex of `F[S]` (its
neighbors in `S` form a clique in `F`), then for every `m : ℕ`,
`β̃_m(I(F[S])) = ∑_{u ∈ N_F(v) ∩ S} β̃_{m-1}(I(F[S \ (N_F[v] ∪ N_F[u])]))`. -/
theorem reducedBettiNumber_indepOn_of_simplicial (F : SimpleGraph V) [DecidableRel F.Adj]
    (S : Finset V) {v : V} (hvS : v ∈ S)
    (hsimp : ∀ x ∈ S, ∀ y ∈ S, F.Adj v x → F.Adj v y → x ≠ y → F.Adj x y)
    (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    reducedBettiNumber (indepOn F S) 𝕜 (m + 1) =
      ∑ u ∈ S.filter (fun u => F.Adj v u),
        reducedBettiNumber
          (indepOn F (S.filter fun x => x ≠ v ∧ ¬F.Adj v x ∧ x ≠ u ∧ ¬F.Adj u x)) 𝕜 m := by
  classical
  let K := indepOn F S
  have hv_mem : ({v} : Finset V) ∈ K :=
    mem_indepOn_iff.mpr ⟨Finset.singleton_nonempty v,
      fun w hw => (Finset.mem_singleton.mp hw) ▸ hvS, by simp [SimpleGraph.isIndepSet_iff]⟩
  let StV := closedStarSub K v
  have hStV_acyc : ∀ r, reducedBettiNumber StV 𝕜 r = 0 :=
    reducedBettiNumber_eq_zero_of_isCone (isConeApex_closedStarSub hv_mem) 𝕜
  let N := S.filter (fun u => F.Adj v u)
  let U : Finset V → PreAbstractSimplicialComplex V :=
    fun T => StV ⊔ T.sup (fun u => closedStarSub K u)
  have hU_step : ∀ T : Finset V, T ⊆ N →
      reducedBettiNumber (U T) 𝕜 (m + 1) =
        ∑ u ∈ T,
          reducedBettiNumber
            (indepOn F (S.filter fun x => x ≠ v ∧ ¬F.Adj v x ∧ x ≠ u ∧ ¬F.Adj u x)) 𝕜 m := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [U, Finset.sup_empty, sup_bot_eq, Finset.sum_empty]
      exact hStV_acyc (m + 1)
    | insert u T huT ih =>
      intro hsub
      have huN : u ∈ N := hsub (Finset.mem_insert_self u T)
      have huS : u ∈ S := (Finset.mem_filter.mp huN).1
      have hvu : F.Adj v u := (Finset.mem_filter.mp huN).2
      have hTN : T ⊆ N := (Finset.subset_insert u T).trans hsub
      have hu_mem : ({u} : Finset V) ∈ K :=
        mem_indepOn_iff.mpr ⟨Finset.singleton_nonempty u,
          fun w hw => (Finset.mem_singleton.mp hw) ▸ huS, by simp [SimpleGraph.isIndepSet_iff]⟩
      have hStU_acyc : ∀ r, reducedBettiNumber (closedStarSub K u) 𝕜 r = 0 :=
        reducedBettiNumber_eq_zero_of_isCone (isConeApex_closedStarSub hu_mem) 𝕜
      have hU_eq : U (insert u T) = U T ⊔ closedStarSub K u := by
        simp only [U, Finset.sup_insert]
        ac_rfl
      let L := indepOn F (S.filter fun x => x ≠ v ∧ ¬F.Adj v x ∧ x ≠ u ∧ ¬F.Adj u x)
      have hinter : U T ⊓ closedStarSub K u = L := by
        refine SetLike.ext fun σ => ?_
        rw [PreAbstractSimplicialComplex.mem_inf]
        constructor
        · rintro ⟨hσUT, hσK, hσu⟩
          obtain ⟨hne, hσS, hind⟩ := mem_indepOn_iff.mp hσK
          have hσu_ind := (mem_indepOn_iff.mp hσu).2.2
          refine mem_indepOn_iff.mpr
            ⟨hne, fun x hx => Finset.mem_filter.mpr ⟨hσS x hx, ?_⟩, hind⟩
          have hxu : x ≠ u := by
            intro hEq
            have hu_not_UT : ∀ τ ∈ U T, u ∉ τ := by
              intro τ hτ huτ
              rcases hτ with hτV | hτT
              · have hvτ := (mem_indepOn_iff.mp hτV.2).2.2
                exact hvτ (Finset.mem_insert_self v τ) (Finset.mem_insert_of_mem huτ)
                  (F.ne_of_adj hvu) hvu
              · obtain ⟨w, hwT, hτw⟩ := by
                  have hmem_sup : ∀ (R : Finset V), τ ∈ R.sup (fun w => closedStarSub K w) →
                      ∃ w ∈ R, τ ∈ closedStarSub K w := by
                    intro R
                    induction R using Finset.induction_on with
                    | empty =>
                      rw [Finset.sup_empty]
                      exact False.elim
                    | insert a R' _ ihR =>
                      rw [Finset.sup_insert]
                      rintro (ha | hR')
                      · exact ⟨a, Finset.mem_insert_self a R', ha⟩
                      · obtain ⟨w, hwR', hτw⟩ := ihR hR'
                        exact ⟨w, Finset.mem_insert_of_mem hwR', hτw⟩
                  exact hmem_sup T hτT
                have hwN := hTN hwT
                have hwu : w ≠ u := fun h => huT (h ▸ hwT)
                have haw : F.Adj w u :=
                  hsimp w (Finset.mem_filter.mp hwN).1 u huS
                    (Finset.mem_filter.mp hwN).2 hvu hwu
                have hwτ := (mem_indepOn_iff.mp hτw.2).2.2
                exact hwτ (Finset.mem_insert_self w τ) (Finset.mem_insert_of_mem huτ) hwu haw
            exact hu_not_UT σ hσUT (hEq ▸ hx)
          have hnot_ux : ¬F.Adj u x := fun h =>
            hσu_ind (Finset.mem_insert_self u σ) (Finset.mem_insert_of_mem hx) hxu.symm h
          have hxv : x ≠ v := fun h => hnot_ux (h ▸ hvu.symm)
          have hnot_vx : ¬F.Adj v x := fun hvx =>
            hnot_ux (hsimp u huS x (hσS x hx) hvu hvx hxu.symm)
          exact ⟨hxv, hnot_vx, hxu, hnot_ux⟩
        · intro hσL
          obtain ⟨hne, hσF, hind⟩ := mem_indepOn_iff.mp hσL
          have hσK : σ ∈ K := mem_indepOn_iff.mpr
            ⟨hne, fun x hx => (Finset.mem_filter.mp (hσF x hx)).1, hind⟩
          have hσV : σ ∈ StV := by
            refine ⟨hσK, mem_indepOn_iff.mpr ⟨Finset.insert_nonempty v σ, ?_, ?_⟩⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxσ
              · exact hvS
              · exact (Finset.mem_filter.mp (hσF x hxσ)).1
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
                rcases Finset.mem_insert.mp hy with rfl | hyσ
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hσF y hyσ)).2.2.1
              · exact fun h => (Finset.mem_filter.mp (hσF x hxσ)).2.2.1 h.symm
              · exact hind hxσ hyσ hxy
          have hσU : σ ∈ closedStarSub K u := by
            refine ⟨hσK, mem_indepOn_iff.mpr ⟨Finset.insert_nonempty u σ, ?_, ?_⟩⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxσ
              · exact huS
              · exact (Finset.mem_filter.mp (hσF x hxσ)).1
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
                rcases Finset.mem_insert.mp hy with rfl | hyσ
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp (hσF y hyσ)).2.2.2.2
              · exact fun h => (Finset.mem_filter.mp (hσF x hxσ)).2.2.2.2 h.symm
              · exact hind hxσ hyσ hxy
          exact ⟨Or.inl hσV, hσU⟩
      have hL_StV : U T ⊓ closedStarSub K u ≤ StV := by
        rw [hinter]
        intro σ hσL
        obtain ⟨hne, hσF, hind⟩ := mem_indepOn_iff.mp hσL
        have hσK : σ ∈ K := mem_indepOn_iff.mpr
          ⟨hne, fun x hx => (Finset.mem_filter.mp (hσF x hx)).1, hind⟩
        refine ⟨hσK, mem_indepOn_iff.mpr ⟨Finset.insert_nonempty v σ, ?_, ?_⟩⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxσ
          · exact hvS
          · exact (Finset.mem_filter.mp (hσF x hxσ)).1
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
            rcases Finset.mem_insert.mp hy with rfl | hyσ
          · exact (hxy rfl).elim
          · exact (Finset.mem_filter.mp (hσF y hyσ)).2.2.1
          · exact fun h => (Finset.mem_filter.mp (hσF x hxσ)).2.2.1 h.symm
          · exact hind hxσ hyσ hxy
      rw [hU_eq, reducedBettiNumber_sup_eq_add_of_acyclic_factor 𝕜 m
        (hStU_acyc (m + 1)) (hStU_acyc m) hL_StV le_sup_left
        (hStV_acyc (m + 1)) (hStV_acyc m), hinter, ih hTN, Finset.sum_insert huT, add_comm]
  have hUN : U N = K := by
    apply le_antisymm
    · refine sup_le (fun _ h => h.1) ?_
      exact Finset.sup_le fun u _ _ h => h.1
    · intro σ hσ
      by_cases hhit : ∃ u ∈ σ, F.Adj v u
      · obtain ⟨u, huσ, hvu⟩ := hhit
        have huS : u ∈ S := (mem_indepOn_iff.mp hσ).2.1 u huσ
        have huN : u ∈ N := Finset.mem_filter.mpr ⟨huS, hvu⟩
        have hσu : σ ∈ closedStarSub K u := ⟨hσ, by rwa [Finset.insert_eq_of_mem huσ]⟩
        exact Or.inr (Finset.le_sup (f := fun w => closedStarSub K w) huN hσu)
      · push Not at hhit
        have hσV : σ ∈ StV := by
          obtain ⟨hne, hσS, hind⟩ := mem_indepOn_iff.mp hσ
          refine ⟨hσ, mem_indepOn_iff.mpr ⟨Finset.insert_nonempty v σ, ?_, ?_⟩⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxσ
            · exact hvS
            · exact hσS x hxσ
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
              rcases Finset.mem_insert.mp hy with rfl | hyσ
            · exact (hxy rfl).elim
            · exact hhit y hyσ
            · exact fun h => hhit x hxσ h.symm
            · exact hind hxσ hyσ hxy
        exact Or.inl hσV
  change reducedBettiNumber K 𝕜 (m + 1) = _
  rw [← hUN]
  exact hU_step N (Finset.Subset.refl N)

/-- **Complement-Vertex-Cover Homology Vanishing Theorem**:
if `W ⊆ S` is a vertex cover of the complement of `G[S]` (i.e., `S \ W` is a clique in `G`),
then for every `k ≥ W.card`, `β̃_k(Cl(G[S])) = 0`. -/
theorem reducedBettiNumber_cliqueOn_eq_zero_of_vertexCover (G : SimpleGraph V) (𝕜 : Type*)
    [Field 𝕜] :
    ∀ (W S : Finset V),
      (∀ u ∈ S, u ∉ W → ∀ v ∈ S, v ∉ W → u ≠ v → G.Adj u v) →
      ∀ k : ℕ, W.card ≤ k →
        reducedBettiNumber (restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex
          (S : Set V)) 𝕜 (k + 1) = 0 := by
  classical
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro S hcl k _
    by_cases hSe : S = ∅
    · subst hSe
      have hbot : restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex
          ((∅ : Finset V) : Set V) = ⊥ := by
        refine SetLike.ext fun σ => ?_
        simp only [mem_restrictComplex_iff, Finset.coe_empty, Set.mem_empty_iff_false, imp_false]
        constructor
        · rintro ⟨hK, h⟩
          obtain ⟨v, hv⟩ := (mem_cliqueComplex_iff.mp hK).1
          exact (h v hv).elim
        · exact False.elim
      rw [hbot]
      exact reducedBettiNumber_bot_succ 𝕜 k
    · obtain ⟨v, hvS⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
      have hv_apex : IsConeApex
          (restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex (S : Set V)) v := by
        refine ⟨⟨mem_cliqueComplex_iff.mpr ⟨Finset.singleton_nonempty v,
            by simp [SimpleGraph.isClique_iff]⟩,
            fun w hw => (Finset.mem_singleton.mp hw) ▸ hvS⟩, fun σ ⟨hσK, hσS⟩ => ?_⟩
        refine ⟨mem_cliqueComplex_iff.mpr ⟨Finset.insert_nonempty v σ, ?_⟩, fun w hw => ?_⟩
        · intro x hx y hy hxy
          have hxS : x ∈ S := by
            rcases Finset.mem_insert.mp hx with rfl | hxσ
            · exact hvS
            · exact hσS x hxσ
          have hyS : y ∈ S := by
            rcases Finset.mem_insert.mp hy with rfl | hyσ
            · exact hvS
            · exact hσS y hyσ
          exact hcl x hxS (Finset.notMem_empty x) y hyS (Finset.notMem_empty y) hxy
        · rcases Finset.mem_insert.mp hw with rfl | hwσ
          · exact hvS
          · exact hσS w hwσ
      exact reducedBettiNumber_eq_zero_of_isCone hv_apex 𝕜 (k + 1)
  | insert x W hxW ih =>
    intro S hcl k hk
    rw [Finset.card_insert_of_notMem hxW] at hk
    by_cases hxS : x ∈ S
    · let K := restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex (S : Set V)
      let A := restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex
        ((S.erase x : Finset V) : Set V)
      let B := closedStarSub K x
      have hx_mem : ({x} : Finset V) ∈ K :=
        ⟨mem_cliqueComplex_iff.mpr ⟨Finset.singleton_nonempty x,
          by simp [SimpleGraph.isClique_iff]⟩,
          fun w hw => (Finset.mem_singleton.mp hw) ▸ hxS⟩
      have hB_acyc : ∀ r, reducedBettiNumber B 𝕜 r = 0 :=
        reducedBettiNumber_eq_zero_of_isCone (isConeApex_closedStarSub hx_mem) 𝕜
      have hsup : A ⊔ B = K := by
        apply le_antisymm
        · refine sup_le (fun σ ⟨hσK, hσS⟩ => ⟨hσK, fun v hv =>
            Finset.mem_of_mem_erase (hσS v hv)⟩) (fun _ h => h.1)
        · intro σ hσ
          by_cases hxσ : x ∈ σ
          · exact Or.inr ⟨hσ, by rwa [Finset.insert_eq_of_mem hxσ]⟩
          · exact Or.inl ⟨hσ.1, fun v hv =>
              Finset.mem_erase.mpr ⟨fun h => hxσ (h ▸ hv), hσ.2 v hv⟩⟩
      let Sx := S.filter (fun v => G.Adj x v)
      have hinter : A ⊓ B =
          restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex (Sx : Set V) := by
        refine SetLike.ext fun σ => ?_
        rw [PreAbstractSimplicialComplex.mem_inf]
        constructor
        · rintro ⟨⟨hσK, hσE⟩, ⟨_, hσx⟩⟩
          refine ⟨hσK, fun v hv => Finset.mem_filter.mpr
            ⟨Finset.mem_of_mem_erase (hσE v hv), ?_⟩⟩
          have hvx : v ≠ x := (Finset.mem_erase.mp (hσE v hv)).1
          exact (mem_cliqueComplex_iff.mp hσx.1).2 (Finset.mem_insert_self x σ)
            (Finset.mem_insert_of_mem hv) hvx.symm
        · rintro ⟨hσK, hσN⟩
          have hσE : σ ∈ A := ⟨hσK, fun v hv =>
            have hvf := Finset.mem_filter.mp (hσN v hv)
            Finset.mem_erase.mpr ⟨(G.ne_of_adj hvf.2).symm, hvf.1⟩⟩
          have hσK_mem : σ ∈ K := ⟨hσK, fun v hv => (Finset.mem_filter.mp (hσN v hv)).1⟩
          have hσx : insert x σ ∈ K := by
            refine ⟨mem_cliqueComplex_iff.mpr ⟨Finset.insert_nonempty x σ, ?_⟩, fun v hv => ?_⟩
            · intro u hu w hw huw
              rcases Finset.mem_insert.mp hu with rfl | huσ <;>
                rcases Finset.mem_insert.mp hw with rfl | hwσ
              · exact (huw rfl).elim
              · exact (Finset.mem_filter.mp (hσN w hwσ)).2
              · exact (Finset.mem_filter.mp (hσN u huσ)).2.symm
              · exact (mem_cliqueComplex_iff.mp hσK).2 huσ hwσ huw
            · rcases Finset.mem_insert.mp hv with rfl | hvσ
              · exact hxS
              · exact (Finset.mem_filter.mp (hσN v hvσ)).1
          exact ⟨hσE, ⟨hσK_mem, hσx⟩⟩
      have hA_zero : reducedBettiNumber A 𝕜 (k + 1) = 0 := by
        refine ih (S.erase x) (fun u hu huW v hv hvW huv => ?_) k (by omega)
        have hux : u ≠ x := (Finset.mem_erase.mp hu).1
        have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
        exact hcl u (Finset.mem_of_mem_erase hu) (by simp [hux, huW])
          v (Finset.mem_of_mem_erase hv) (by simp [hvx, hvW]) huv
      have hI_zero : reducedBettiNumber (A ⊓ B) 𝕜 k = 0 := by
        rw [hinter]
        cases k with
        | zero => omega
        | succ m =>
          refine ih Sx (fun u hu huW v hv hvW huv => ?_) m (by omega)
          have huf := Finset.mem_filter.mp hu
          have hvf := Finset.mem_filter.mp hv
          exact hcl u huf.1 (by simp [(G.ne_of_adj huf.2).symm, huW])
            v hvf.1 (by simp [(G.ne_of_adj hvf.2).symm, hvW]) huv
      have hle := reducedBettiNumber_sup_le_add_of_acyclic_right (A := A) (B := B) 𝕜 k
        (hB_acyc (k + 1))
      rw [hsup, hA_zero, hI_zero] at hle
      change reducedBettiNumber K 𝕜 (k + 1) = 0
      omega
    · refine ih S (fun u hu huW v hv hvW huv => ?_) k (by omega)
      have hux : u ≠ x := fun h => hxS (h ▸ hu)
      have hvx : v ≠ x := fun h => hxS (h ▸ hv)
      exact hcl u hu (by simp [hux, huW]) v hv (by simp [hvx, hvW]) huv

end FiniteCombinatorial

/-- Graph-isomorphism invariance of simplicial Betti numbers of clique complexes. -/
theorem simplicialBettiNumber_congr_iso {V W : Type u} [Finite V] [Finite W]
    [loV : LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (𝕜 : Type u) [Field 𝕜] (k : ℕ) :
    simplicialBettiNumber (cliqueComplex G) 𝕜 k =
      simplicialBettiNumber (cliqueComplex H) 𝕜 k := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  let lo' : LinearOrder V := LinearOrder.lift' e.toEquiv e.injective
  have hord := simplicialBettiNumber_congr_order (K := cliqueComplex G) (𝕜 := 𝕜)
    (o₁ := loV) (o₂ := lo') k
  refine hord.trans ?_
  have hred : ∀ m,
      @reducedBettiNumber V _ lo' (cliqueComplex G).toPreAbstractSimplicialComplex 𝕜 _ m =
        reducedBettiNumber (cliqueComplex H).toPreAbstractSimplicialComplex 𝕜 m :=
    fun m => @reducedBettiNumber_congr_orderIso V W _ _ lo' _ G H e (fun _ _ => Iff.rfl) 𝕜 _ m
  cases k with
  | zero =>
    by_cases hV : Nonempty V
    · have : Nonempty V := hV
      have : Nonempty W := ⟨e hV.some⟩
      have h1 := @reducedBettiNumber_one_add_one V _ lo' _ (cliqueComplex G) 𝕜 _
      have h2 := reducedBettiNumber_one_add_one (cliqueComplex H) 𝕜
      have h12 := hred 1
      omega
    · have hcardV : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => hV ⟨v⟩⟩
      have hcardW : Fintype.card W = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun w => hV ⟨e.symm w⟩⟩
      rw [@simplicialBettiNumber_eq_zero_of_card_le V lo' (cliqueComplex G) 𝕜 _ _ 0 (by omega),
        simplicialBettiNumber_eq_zero_of_card_le (K := cliqueComplex H) (𝕜 := 𝕜) (by omega)]
  | succ m =>
    rw [← @reducedBettiNumber_succ_succ_eq_simplicialBettiNumber V _ lo' (cliqueComplex G) 𝕜 _ m,
      ← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber (cliqueComplex H) 𝕜 m]
    exact hred (m + 2)

/-- Unreduced Betti-number corollary: if `W` is a vertex cover of `Gᶜ`, then `β_k(Cl(G)) = 0` for
all `k ≥ max W.card 1`. -/
theorem simplicialBettiNumber_cliqueComplex_eq_zero_of_vertexCover {V : Type*} [Finite V]
    [LinearOrder V] (G : SimpleGraph V) (W : Finset V)
    (hW : ∀ u ∉ W, ∀ v ∉ W, u ≠ v → G.Adj u v)
    (𝕜 : Type*) [Field 𝕜] {k : ℕ} (hk1 : 1 ≤ k) (hkW : W.card ≤ k) :
    simplicialBettiNumber (cliqueComplex G) 𝕜 k = 0 := by
  have := Fintype.ofFinite V
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber]
  have hEq : (cliqueComplex G).toPreAbstractSimplicialComplex =
      restrictComplex (cliqueComplex G).toPreAbstractSimplicialComplex
        ((Finset.univ : Finset V) : Set V) := by
    refine SetLike.ext fun σ => ?_
    simp [mem_restrictComplex_iff]
  rw [hEq]
  exact reducedBettiNumber_cliqueOn_eq_zero_of_vertexCover G 𝕜 W Finset.univ
    (fun u _ hu v _ hv huv => hW u hu v hv huv) (m + 1) hkW

/-- The `k`-skeleton of the `n`-simplex on `Fin (n + 1)` (`main.tex:540`): all nonempty subsets
of cardinality at most `k + 1`. -/
def kSkeletonSimplex (n k : ℕ) : AbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s : Finset (Fin (n + 1)) | s.Nonempty ∧ s.card ≤ k + 1}
  isRelLowerSet_faces := fun _ ⟨hne, hle⟩ =>
    ⟨hne, fun _ hsub hne' => ⟨hne', (Finset.card_le_card hsub).trans hle⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- **Section 6 `k`-skeleton Betti number** (`main.tex:540`):
for `1 ≤ k ≤ n`, the `k`-th Betti number of the `k`-skeleton of the `n`-simplex equals
`Nat.choose n (k + 1)`. -/
theorem simplicialBettiNumber_kSkeletonSimplex {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (𝕜 : Type*) [Field 𝕜] :
    simplicialBettiNumber (kSkeletonSimplex n k) 𝕜 k = Nat.choose n (k + 1) := by
  let K := kSkeletonSimplex n k
  have htop_acyc :
      ∀ m, reducedBettiNumber (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 m = 0 :=
    reducedBettiNumber_eq_zero_of_isCone
      ⟨Finset.singleton_nonempty 0, fun s _ => Finset.insert_nonempty 0 s⟩ 𝕜
  have hK_eq_top : ∀ j ≤ k,
      simplexCount K.toPreAbstractSimplicialComplex j = Nat.choose (n + 1) (j + 1) := by
    intro j hj
    have hEq : kSimplices K.toPreAbstractSimplicialComplex j =
        kSimplices (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) j := by
      ext s
      rw [mem_kSimplices_iff, mem_kSimplices_iff]
      constructor
      · rintro ⟨⟨hne, _⟩, hc⟩
        exact ⟨hne, hc⟩
      · rintro ⟨hne, hc⟩
        exact ⟨⟨hne, by omega⟩, hc⟩
    rw [simplexCount_eq_card_kSimplices, hEq, ← simplexCount_eq_card_kSimplices, simplexCount_top,
      Fintype.card_fin]
  have hK_zero : ∀ j, k < j → simplexCount K.toPreAbstractSimplicialComplex j = 0 := by
    intro j hj
    rw [simplexCount_eq_card_kSimplices, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    obtain ⟨⟨_, hle⟩, hc⟩ := mem_kSimplices_iff.mp hs
    omega
  have hbetti_lt : ∀ j < k,
      simplicialBettiNumber K 𝕜 j = if j = 0 then 1 else 0 := by
    intro j hj
    let hface_eq : ∀ r ≤ k + 1,
        AugFace K.toPreAbstractSimplicialComplex r ≃
          AugFace (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) r := fun r hr =>
      { toFun := fun s => ⟨s.1, s.2.1.imp id (fun h => h.1), s.2.2⟩
        invFun := fun s => ⟨s.1, s.2.1.imp id (fun h => ⟨h, by omega⟩), s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hbdry_rank : ∀ r ≤ k,
        Module.finrank 𝕜 (LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 r)) =
          Module.finrank 𝕜
            (LinearMap.range
              (augBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 r)) := by
      intro r hr
      let e₁ := Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (hface_eq (r + 1) (by omega))
      let e₀ := Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (hface_eq r (by omega))
      have hcomm :
          (augBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 r).comp e₁.toLinearMap =
            e₀.toLinearMap.comp (augBoundary K.toPreAbstractSimplicialComplex 𝕜 r) := by
        refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
        simp only [e₁, e₀, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
          Finsupp.domLCongr_single, augBoundary_single, one_smul]
        rw [augBoundaryCell_eq_sum, augBoundaryCell_eq_sum]
        rw [map_sum]
        dsimp only [hface_eq, Equiv.coe_fn_mk]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, Finsupp.domLCongr_single]
        rfl
      have hmap :
          Submodule.map e₀.toLinearMap
              (LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 r)) =
            LinearMap.range
              (augBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 r) := by
        rw [← LinearMap.range_comp, ← hcomm,
          LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e₁)]
      rw [← hmap, LinearEquiv.finrank_map_eq]
    have hker_dim : ∀ r ≤ k,
        Module.finrank 𝕜 (LinearMap.ker (augBoundary K.toPreAbstractSimplicialComplex 𝕜 r)) =
          Module.finrank 𝕜
            (LinearMap.ker (augBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 r)) := by
      intro r hr
      have h1 := LinearMap.finrank_range_add_finrank_ker
        (augBoundary K.toPreAbstractSimplicialComplex 𝕜 r)
      have h2 := LinearMap.finrank_range_add_finrank_ker
        (augBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 r)
      have hX : Module.finrank 𝕜 (AugChain K.toPreAbstractSimplicialComplex 𝕜 (r + 1)) =
          Module.finrank 𝕜
            (AugChain (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 (r + 1)) :=
        LinearEquiv.finrank_eq (Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (hface_eq (r + 1) (by omega)))
      have hrk := hbdry_rank r hr
      omega
    have hred_eq : reducedBettiNumber K.toPreAbstractSimplicialComplex 𝕜 (j + 1) =
        reducedBettiNumber (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 (j + 1) := by
      rw [reducedBettiNumber_eq_betti, FiniteChainComplex.betti_eq, reducedBettiNumber_eq_betti,
        FiniteChainComplex.betti_eq]
      change Module.finrank 𝕜 (LinearMap.ker (augBoundary K.toPreAbstractSimplicialComplex 𝕜 j)) -
          Module.finrank 𝕜
            (LinearMap.range (augBoundary K.toPreAbstractSimplicialComplex 𝕜 (j + 1))) =
        Module.finrank 𝕜
            (LinearMap.ker (augBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 j)) -
          Module.finrank 𝕜
            (LinearMap.range
              (augBoundary (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) 𝕜 (j + 1)))
      rw [hker_dim j (by omega), hbdry_rank (j + 1) (by omega)]
    rw [htop_acyc (j + 1)] at hred_eq
    cases j with
    | zero =>
      simp only [↓reduceIte]
      rw [← reducedBettiNumber_one_add_one K 𝕜, hred_eq]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber K 𝕜 m, hred_eq]
  have hep := euler_poincare K 𝕜
  have hLHS : eulerChar K.toPreAbstractSimplicialComplex =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose (n + 1) (j + 1) : ℤ) := by
    rw [eulerChar_eq_sum_simplexCount, Fintype.card_fin]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun j _ hnot => by
      have hgt : k < j := by
        rw [Finset.mem_range] at hnot
        omega
      rw [hK_zero j hgt]
      simp)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hK_eq_top j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hRHS :
      ∑ j ∈ Finset.range (Fintype.card (Fin (n + 1))),
          (-1 : ℤ) ^ j * (simplicialBettiNumber K 𝕜 j : ℤ) =
        1 + (-1 : ℤ) ^ k * (simplicialBettiNumber K 𝕜 k : ℤ) := by
    rw [Fintype.card_fin]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun j _ hnot => by
      have hgt : k < j := by
        rw [Finset.mem_range] at hnot
        omega
      have hle := simplicialBettiNumber_le_simplexCount K 𝕜 j
      rw [hK_zero j hgt] at hle
      have h0 : simplicialBettiNumber K 𝕜 j = 0 := by omega
      rw [h0]
      simp)]
    rw [Finset.sum_range_succ]
    refine congrArg (· + _) ?_
    rw [Finset.sum_eq_single 0]
    · rw [hbetti_lt 0 (by omega)]
      simp
    · intro j hj hj0
      rw [hbetti_lt j (Finset.mem_range.mp hj)]
      simp [hj0]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  have hpascal_all : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose (n + 1) (j + 1) : ℤ) =
        1 + (-1 : ℤ) ^ m * (Nat.choose n (m + 1) : ℤ) := by
    intro m
    induction m with
    | zero =>
      simp [Nat.choose_one_right]
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ (-1 : ℤ) m]
      ring
  have heq : (1 : ℤ) + (-1 : ℤ) ^ k * (simplicialBettiNumber K 𝕜 k : ℤ) =
      1 + (-1 : ℤ) ^ k * (Nat.choose n (k + 1) : ℤ) := by
    rw [← hRHS, ← hep, hLHS, hpascal_all k]
  have hmul : (-1 : ℤ) ^ k * (simplicialBettiNumber K 𝕜 k : ℤ) =
      (-1 : ℤ) ^ k * (Nat.choose n (k + 1) : ℤ) := by omega
  have hunit : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact_mod_cast mul_left_cancel₀ hunit hmul

end Papers.arxiv_2209_14286
