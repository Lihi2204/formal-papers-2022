module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2205_09668.IrrelevantSets

/-!
# Automorphisms of TAR Reconfiguration Graphs and Zero Forcing Polynomials (`arXiv:2205.09668`)

This module formalizes Sections 2.2 and 2.3 of Bong, Carlson, Curtis, Haas, and Hogben,
*Isomorphisms and properties of TAR reconfiguration graphs for zero forcing and other $X$-set
parameters* (`arXiv:2205.09668v1`):

1. **Perfect matchings and automorphism group generation (Section 2.2, Proposition 2.17,
   Theorem 2.18, Example 2.19)**:
   - Existence of a perfect matching in $\mathscr{X}^{\mathrm{TAR}}(G)$ whenever an automorphism of
     $\mathscr{X}^{\mathrm{TAR}}(G)$ moves $V(G)$, together with the counterexample on $K_3$ with
     domination (`README.md#formalization-notes`).
   - Factorization and subgroup generation of $\mathrm{Aut}(\mathscr{X}^{\mathrm{TAR}}(G))$ by
     irrelevant-set involutions $\{\nu_R\}$ and minimal-$X$-set permutations $M_X(G)$.
   - Example on $P_4$ of a permutation in $M_Z(P_4)$ inducing an automorphism of
     $\mathscr{Z}^{\mathrm{TAR}}(P_4)$ without being a graph automorphism of $P_4$.
2. **Irrelevant sets across $Z$, $\gamma_P$, $\gamma$, and $Z_+$ (Propositions 2.20, 2.21, 2.23,
   2.25, Remark 2.22, Corollaries 2.24 & 2.26)**:
   - Exact $Z$-irrelevant sets of coronas $H \circ r K_1$ ($r \ge 2$) and $\gamma_P$-irrelevant sets
     of partial clique coronas $G(r, \ell)$.
   - Absence of nonempty $\gamma$-irrelevant and $Z_+$-irrelevant sets, and automatic cardinality
     preservation and vertex-bijection inducement for $\mathscr{D}^{\mathrm{TAR}}$ and
     $\mathscr{Z}_+^{\mathrm{TAR}}$ isomorphisms.
3. **Zero forcing polynomials (Section 2.3, Corollaries 2.27 & 2.29)**:
   - Equality of zero forcing polynomials under $\mathscr{Z}^{\mathrm{TAR}}(G) \cong
     \mathscr{Z}^{\mathrm{TAR}}(G')$ on isolate-free graphs, and coefficientwise monotonicity under
     minimal-ZFS-preserving vertex bijections.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Section 2.2, Proposition 2.17 (`main.tex:577–582`)**:
  The statement in `arXiv:2205.09668v1` writes "If there exists an automorphism
  $\varphi \in \mathrm{aut}(G)$ that does not fix $V(G)$, then $\mathscr{X}^{\mathrm{TAR}}(G)$
  has a perfect matching", whereas the proof applies Theorem 2.10 to $\varphi(V(G)) \subseteq V(G)$
  as a vertex of $\mathscr{X}^{\mathrm{TAR}}(G)$ (so $\mathrm{aut}(G)$ is a typo for
  $\mathrm{aut}(\mathscr{X}^{\mathrm{TAR}}(G))$). Indeed, every graph automorphism
  $\varphi : G \simeq_g G$ satisfies $\varphi '' V(G) = V(G)$, and on $G = K_3$
  (`completeGraph (Fin 3)`) with $X = \gamma$ (`dominationParam`), $\mathrm{Aut}(K_3)$ contains
  non-identity automorphisms while $|\mathscr{D}^{\mathrm{TAR}}(K_3)| = 2^3 - 1 = 7$ is odd, so
  $\mathscr{D}^{\mathrm{TAR}}(K_3)$ has no perfect matching
  (`counterexample_dtar_completeGraph_fin_three_no_perfectMatching`). We formalize the repaired
  statement for $\varphi : \mathscr{X}^{\mathrm{TAR}}(G) \simeq_g \mathscr{X}^{\mathrm{TAR}}(G)$
  satisfying $(\varphi(V(G))).1 \ne V(G)$ (`XSetParam.exists_isPerfectMatching_xtar_of_ne_univ`).
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

universe u

/-! ### 1. Perfect Matchings from Non-Univ-Fixing TAR Automorphisms (Proposition 2.17) -/

section PerfectMatchings

namespace XSetParam

variable (X : XSetParam.{u}) {V : Type u}

/-- Any $X$-irrelevant vertex `v` induces a fixed-point-free involution `nuAut {v}` whose orbits
form a perfect matching of `X.xtar G`. -/
theorem exists_isPerfectMatching_xtar_of_isXIrrelevantVertex [Finite V] {G : SimpleGraph V}
    {v : V} (hv : X.IsXIrrelevantVertex G v) :
    ∃ M : (X.xtar G).Subgraph, M.IsPerfectMatching := by
  have hR : X.IsXIrrelevantSet G {v} := by
    rw [X.isXIrrelevantSet_iff]; rintro u rfl; exact hv
  let τ := X.nuAut hR
  have hadj_τ : ∀ S : {A : Set V // X.IsXSet G A}, (X.xtar G).Adj S (τ S) := fun S ↦ by
    rw [X.xtar_adj_iff_exists_singleton]
    refine ⟨v, Set.ext fun z ↦ ?_⟩
    by_cases hzv : z = v
    · subst hzv
      by_cases hzS : z ∈ S.1 <;> simp [τ, Set.mem_symmDiff, hzS]
    · by_cases hzS : z ∈ S.1 <;> simp [τ, Set.mem_symmDiff, hzv, hzS]
  let M : (X.xtar G).Subgraph :=
    { verts := Set.univ
      Adj := fun S T ↦ T = τ S
      adj_sub := fun h ↦ h ▸ hadj_τ _
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun S T h ↦ by
        rw [h]
        exact (Subtype.ext (by rw [X.nuAut_val, X.nuAut_val, nuSet_nuSet])).symm⟩ }
  exact ⟨M, Subgraph.isPerfectMatching_iff.mpr fun S ↦ ⟨τ S, rfl, fun _ h ↦ h⟩⟩

/-- **Proposition 2.17** (`main.tex:577–582`; repaired from `aut(G)` to `aut(xtar G)`, see
`README.md#formalization-notes`): if an automorphism `φ : X.xtar G ≃g X.xtar G` on a finite graph
does not fix
`Set.univ`, then `X.xtar G` admits a perfect matching. -/
theorem exists_isPerfectMatching_xtar_of_ne_univ [Finite V] {G : SimpleGraph V}
    (φ : X.xtar G ≃g X.xtar G)
    (hne : (φ ⟨Set.univ, X.isXSet_univ G⟩).1 ≠ Set.univ) :
    ∃ M : (X.xtar G).Subgraph, M.IsPerfectMatching := by
  have hR := X.isXIrrelevantSet_univ_sdiff_image_univ φ
  have hdiff_ne : (Set.univ \ (φ ⟨Set.univ, X.isXSet_univ G⟩).1).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hne (Set.Subset.antisymm (Set.subset_univ _) hempty)
  obtain ⟨v, hv⟩ := hdiff_ne
  exact X.exists_isPerfectMatching_xtar_of_isXIrrelevantVertex
    ((X.isXIrrelevantSet_iff _ _).mp hR v hv)

end XSetParam

/-- **Counterexample (`README.md#formalization-notes`)** to the literal `aut(G)` wording of
Proposition 2.17: on
`G = completeGraph (Fin 3)` (`X = dominationParam`), `Equiv.swap 0 1` defines a non-identity graph
automorphism of `G`, every `φ : G ≃g G` fixes `Set.univ`, `dtar G` has `7` vertices, and `dtar G`
has no perfect matching. -/
theorem counterexample_dtar_completeGraph_fin_three_no_perfectMatching :
    let G := completeGraph (Fin 3)
    (∃ φ : G ≃g G, φ ≠ Iso.refl) ∧
      (∀ φ : G ≃g G, φ '' (Set.univ : Set (Fin 3)) = Set.univ) ∧
      Nat.card {S : Set (Fin 3) // G.IsDominatingSet S} = 7 ∧
      ¬ ∃ M : (dtar G).Subgraph, M.IsPerfectMatching := by
  dsimp only
  let G := completeGraph (Fin 3)
  have hdom_iff : ∀ S : Set (Fin 3), G.IsDominatingSet S ↔ S ≠ ∅ := by
    intro S
    refine ⟨fun h h0 ↦ dominationParam.not_isXSet_empty G (h0 ▸ h), fun hne v hvS ↦ ?_⟩
    obtain ⟨u, huS⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have huv : v ≠ u := fun h ↦ hvS (h ▸ huS)
    exact ⟨u, huS, huv⟩
  let eDom : {S : Set (Fin 3) // G.IsDominatingSet S} ≃ {S : Set (Fin 3) // S ≠ ∅} :=
    { toFun := fun S ↦ ⟨S.1, (hdom_iff S.1).mp S.2⟩
      invFun := fun S ↦ ⟨S.1, (hdom_iff S.1).mpr S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eSet : Set (Fin 3) ≃ (Fin 3 → Bool) :=
    { toFun := fun A i ↦ by classical exact decide (i ∈ A)
      invFun := fun f ↦ {i | f i = true}
      left_inv := fun A ↦ by classical ext i; simp
      right_inv := fun f ↦ by
        classical
        funext i
        cases hfi : f i <;> simp [hfi] }
  have hcard_set : Nat.card (Set (Fin 3)) = 8 := by
    rw [Nat.card_congr eSet, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    rfl
  have hcard_dom : Nat.card {S : Set (Fin 3) // G.IsDominatingSet S} = 7 := by
    rw [Nat.card_congr eDom]
    have hc : Nat.card {S : Set (Fin 3) // S ≠ ∅} = ({∅}ᶜ : Set (Set (Fin 3))).ncard :=
      Nat.card_coe_set_eq ({∅}ᶜ : Set (Set (Fin 3)))
    have hsum := Set.ncard_add_ncard_compl ({∅} : Set (Set (Fin 3)))
    rw [Set.ncard_singleton, hcard_set] at hsum
    omega
  refine ⟨⟨{ toEquiv := Equiv.swap 0 1, map_rel_iff' := by simp }, fun h ↦ ?_⟩,
    fun φ ↦ by rw [Set.image_univ, φ.surjective.range_eq],
    hcard_dom, ?_⟩
  · have h0 := DFunLike.congr_fun h (0 : Fin 3)
    change Equiv.swap (0 : Fin 3) 1 0 = 0 at h0
    simp at h0
  · rintro ⟨M, hM⟩
    let instFin : Fintype {S : Set (Fin 3) // G.IsDominatingSet S} :=
      Fintype.ofFinite {S : Set (Fin 3) // G.IsDominatingSet S}
    have heven : Even (Fintype.card {S : Set (Fin 3) // G.IsDominatingSet S}) := hM.even_card
    rw [← Nat.card_eq_fintype_card, hcard_dom] at heven
    exact absurd heven (by decide)

end PerfectMatchings

/-! ### 2. Automorphism Group of $\mathscr{X}^{\mathrm{TAR}}(G)$ (Theorem 2.18 & Example 2.19) -/

section AutomorphismGroup

namespace XSetParam

variable (X : XSetParam.{u}) {V : Type u}

/-- Membership in $M_X(G)$ (`main.tex:584–585`): permutations `ψ : Equiv.Perm V` mapping minimal
$X$-sets of `G` to minimal $X$-sets of `G` (automatically of the same cardinality). -/
def IsMinimalXSetPerm (G : SimpleGraph V) (ψ : Equiv.Perm V) : Prop :=
  ∀ S : Set V, X.IsMinimalXSet G S → X.IsMinimalXSet G (ψ '' S)

lemma isMinimalXSetPerm_def (G : SimpleGraph V) (ψ : Equiv.Perm V) :
    X.IsMinimalXSetPerm G ψ =
      (∀ S : Set V, X.IsMinimalXSet G S → X.IsMinimalXSet G (ψ '' S)) := by exact rfl

@[simp, grind =]
lemma isMinimalXSetPerm_iff (G : SimpleGraph V) (ψ : Equiv.Perm V) :
    X.IsMinimalXSetPerm G ψ ↔
      ∀ S : Set V, X.IsMinimalXSet G S → X.IsMinimalXSet G (ψ '' S) := by exact Iff.rfl

/-- Every `ψ` satisfying `IsMinimalXSetPerm G ψ` preserves minimal-$X$-set cardinalities. -/
lemma isMinimalXSetPerm_iff_ncard_eq (G : SimpleGraph V) (ψ : Equiv.Perm V) :
    X.IsMinimalXSetPerm G ψ ↔
      ∀ S : Set V, X.IsMinimalXSet G S →
        X.IsMinimalXSet G (ψ '' S) ∧ (ψ '' S).ncard = S.ncard :=
  ⟨fun h S hS ↦ ⟨h S hS, Set.ncard_image_of_injective S ψ.injective⟩,
    fun h S hS ↦ (h S hS).1⟩

/-- On a finite graph, any `ψ ∈ M_X(G)` permutes the finite collection of minimal $X$-sets
surjectively and therefore induces an automorphism of `X.xtar G` (`Theorem 2.15(3)`). -/
def xtarPermAut [Finite V] {G : SimpleGraph V} {ψ : Equiv.Perm V}
    (hψ : X.IsMinimalXSetPerm G ψ) : X.xtar G ≃g X.xtar G := by
  have hsurj : ∀ M' : Set V, X.IsMinimalXSet G M' →
      ∃ M : Set V, X.IsMinimalXSet G M ∧ M' = ψ '' M := by
    let f : {M : Set V // X.IsMinimalXSet G M} → {M : Set V // X.IsMinimalXSet G M} :=
      fun M ↦ ⟨ψ '' M.1, hψ M.1 M.2⟩
    have hinj : Function.Injective f := fun M₁ M₂ h ↦
      Subtype.ext ((Set.image_injective.mpr ψ.injective) (Subtype.mk.inj h))
    have hf_surj : Function.Surjective f := Finite.surjective_of_injective hinj
    intro M' hM'
    obtain ⟨M, hM⟩ := hf_surj ⟨M', hM'⟩
    exact ⟨M.1, M.2, (congrArg Subtype.val hM).symm⟩
  exact X.xtarMapMinimalIso ψ hψ hsurj

@[simp]
lemma xtarPermAut_val [Finite V] {G : SimpleGraph V} {ψ : Equiv.Perm V}
    (hψ : X.IsMinimalXSetPerm G ψ) (S : {A : Set V // X.IsXSet G A}) :
    (X.xtarPermAut hψ S).1 = ψ '' S.1 :=
  X.xtarMapMinimalIso_val ψ hψ _ S

/-- Generating set $\{\nu_R : R \text{ is } X\text{-irrelevant}\}$ inside
`X.xtar G ≃g X.xtar G`. -/
def irrelAutSet [Finite V] (G : SimpleGraph V) : Set (X.xtar G ≃g X.xtar G) :=
  {φ | ∃ (R : Set V) (hR : X.IsXIrrelevantSet G R), φ = X.nuAut hR}

lemma irrelAutSet_def [Finite V] (G : SimpleGraph V) :
    X.irrelAutSet G = {φ | ∃ (R : Set V) (hR : X.IsXIrrelevantSet G R), φ = X.nuAut hR} := by
  exact rfl

/-- Generating set $M_X(G)$ embedded as TAR automorphisms inside `X.xtar G ≃g X.xtar G`. -/
def minPermAutSet [Finite V] (G : SimpleGraph V) : Set (X.xtar G ≃g X.xtar G) :=
  {φ | ∃ (ψ : Equiv.Perm V) (hψ : X.IsMinimalXSetPerm G ψ), φ = X.xtarPermAut hψ}

lemma minPermAutSet_def [Finite V] (G : SimpleGraph V) :
    X.minPermAutSet G =
      {φ | ∃ (ψ : Equiv.Perm V) (hψ : X.IsMinimalXSetPerm G ψ), φ = X.xtarPermAut hψ} := by
  exact rfl

/-- **Theorem 2.18 (Factorization)** (`main.tex:597–599`): on a finite isolate-free graph `G`, every
automorphism `φ : X.xtar G ≃g X.xtar G` factors as `φ = X.nuAut hR * X.xtarPermAut hψ`
(`(X.xtarPermAut hψ).trans (X.nuAut hR)`) for `R = Set.univ \ (φ ⟨Set.univ, _⟩).1` and some
`ψ ∈ M_X(G)`. -/
theorem xtar_aut_eq_nuAut_mul_xtarPermAut [Finite V] {G : SimpleGraph V}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (φ : X.xtar G ≃g X.xtar G) :
    ∃ (hR : X.IsXIrrelevantSet G (Set.univ \ (φ ⟨Set.univ, X.isXSet_univ G⟩).1))
      (ψ : Equiv.Perm V) (hψ : X.IsMinimalXSetPerm G ψ),
      φ = X.nuAut hR * X.xtarPermAut hψ := by
  obtain ⟨hR, _, hcard⟩ := X.isXIrrelevantSet_sdiff_univ_and_ncard_nuAut_comp hG hG φ
  let φ₁ := φ.trans (X.nuAut hR)
  obtain ⟨ψ, hψ_img⟩ := (X.forall_ncard_eq_iff_exists_equiv hG hG φ₁).mp hcard
  have hψ : X.IsMinimalXSetPerm G ψ := by
    intro M hM
    let uM : {A : Set V // X.IsXSet G A} := ⟨M, ((X.isMinimalXSet_iff G M).mp hM).1⟩
    have hmin' : X.IsMinimalXSet G (φ₁ uM).1 :=
      (X.isMinimalXSet_map_iff_of_ncard_eq hG hG φ₁ (hcard uM)).mpr hM
    rwa [hψ_img uM] at hmin'
  refine ⟨hR, ψ, hψ, RelIso.ext fun S ↦ Subtype.ext ?_⟩
  change (φ S).1 = (X.nuAut hR (X.xtarPermAut hψ S)).1
  rw [X.nuAut_val, X.xtarPermAut_val, ← hψ_img S]
  change (φ S).1 = nuSet _ (X.nuAut hR (φ S)).1
  rw [X.nuAut_val, nuSet_nuSet]

/-- **Theorem 2.18** (`main.tex:587–600`): on a finite isolate-free graph `G`, the automorphism
group `X.xtar G ≃g X.xtar G` is generated by `X.irrelAutSet G ∪ X.minPermAutSet G`. -/
theorem closure_irrelAutSet_union_minPermAutSet [Finite V] {G : SimpleGraph V}
    (hG : ∀ v : V, ¬ G.IsIsolated v) :
    Subgroup.closure (X.irrelAutSet G ∪ X.minPermAutSet G) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  obtain ⟨hR, ψ, hψ, hfac⟩ := X.xtar_aut_eq_nuAut_mul_xtarPermAut hG φ
  rw [hfac]
  exact mul_mem
    (Subgroup.subset_closure (Or.inl ⟨_, hR, rfl⟩))
    (Subgroup.subset_closure (Or.inr ⟨ψ, hψ, rfl⟩))

end XSetParam

/-- Minimal zero forcing sets of `pathGraph 4` (`Fin 4`): `{0}`, `{3}`, and `{1, 2}`. -/
theorem isMinimalZeroForcingSet_pathGraph_four_iff {S : Set (Fin 4)} :
    (pathGraph 4).IsMinimalZeroForcingSet S ↔
      S = {0} ∨ S = {3} ∨ S = {1, 2} := by
  have hz0 : (pathGraph 4).IsMinimalZeroForcingSet {0} := by
    refine ⟨(isZeroForcingSet_pathGraph_iff (by decide)).mpr (Or.inl (Set.mem_singleton 0)),
      fun T hT hTzf ↦ ?_⟩
    have hT0 : T = ∅ :=
      (Set.subset_singleton_iff_eq.mp hT.1).resolve_right fun h ↦ hT.2 h.ge
    exact zeroForcingParam.not_isXSet_empty (pathGraph 4) (hT0 ▸ hTzf)
  have hz3 : (pathGraph 4).IsMinimalZeroForcingSet {3} := by
    refine ⟨(isZeroForcingSet_pathGraph_iff (by decide)).mpr
      (Or.inr (Or.inl (Set.mem_singleton 3))), fun T hT hTzf ↦ ?_⟩
    have hT0 : T = ∅ :=
      (Set.subset_singleton_iff_eq.mp hT.1).resolve_right fun h ↦ hT.2 h.ge
    exact zeroForcingParam.not_isXSet_empty (pathGraph 4) (hT0 ▸ hTzf)
  have hz12 : (pathGraph 4).IsMinimalZeroForcingSet {1, 2} := by
    have hadj12 : (pathGraph 4).Adj 1 2 := pathGraph_adj.mpr (Or.inl rfl)
    refine ⟨(isZeroForcingSet_pathGraph_iff (by decide)).mpr
      (Or.inr (Or.inr ⟨1, by simp, 2, by simp, hadj12⟩)), fun T hT hTzf ↦ ?_⟩
    rcases (isZeroForcingSet_pathGraph_iff (by decide)).mp hTzf with h0 | h3 | ⟨u, hu, v, hv, hadj⟩
    · have := hT.1 h0; simp at this
    · have := hT.1 h3; simp at this
    · have hu12 := hT.1 hu
      have hv12 := hT.1 hv
      have huv : u ≠ v := (pathGraph 4).ne_of_adj hadj
      have hsub : ({1, 2} : Set (Fin 4)) ⊆ T := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu12 hv12
        rcases hu12 with rfl | rfl <;> rcases hv12 with rfl | rfl
        · exact (huv rfl).elim
        · exact Set.pair_subset hu hv
        · exact Set.pair_subset hv hu
        · exact (huv rfl).elim
      exact hT.2 hsub
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_cases h0 : (0 : Fin 4) ∈ S
    · refine Or.inl (by_contra fun hne ↦ hS.2 {0}
        ⟨Set.singleton_subset_iff.mpr h0, fun h ↦ hne (Set.Subset.antisymm h
          (Set.singleton_subset_iff.mpr h0))⟩ hz0.1)
    · by_cases h3 : (3 : Fin 4) ∈ S
      · refine Or.inr (Or.inl (by_contra fun hne ↦ hS.2 {3}
          ⟨Set.singleton_subset_iff.mpr h3, fun h ↦ hne (Set.Subset.antisymm h
            (Set.singleton_subset_iff.mpr h3))⟩ hz3.1))
      · have hsub12 : S ⊆ {1, 2} := by
          intro x hx
          fin_cases x <;> simp_all
        rcases (isZeroForcingSet_pathGraph_iff (by decide)).mp hS.1 with
          h0' | h3' | ⟨u, hu, v, hv, hadj⟩
        · exact (h0 h0').elim
        · exact (h3 h3').elim
        · have hu12 := hsub12 hu
          have hv12 := hsub12 hv
          have huv : u ≠ v := (pathGraph 4).ne_of_adj hadj
          have h12sub : ({1, 2} : Set (Fin 4)) ⊆ S := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu12 hv12
            rcases hu12 with rfl | rfl <;> rcases hv12 with rfl | rfl
            · exact (huv rfl).elim
            · exact Set.pair_subset hu hv
            · exact Set.pair_subset hv hu
            · exact (huv rfl).elim
          exact Or.inr (Or.inr (Set.Subset.antisymm hsub12 h12sub))
  · rintro (rfl | rfl | rfl)
    · exact hz0
    · exact hz3
    · exact hz12

/-- **Example 2.19** (`main.tex:602–605`): on `pathGraph 4`, `Equiv.swap 0 3` belongs to $M_Z(P_4)$
(hence induces an automorphism of `ztar (pathGraph 4)`), yet is not a graph automorphism of
`pathGraph 4` (`0` and `1` are adjacent while `3` and `1` are not). -/
theorem example_pathGraph_four_swap_ztar_aut_not_graph_aut :
    zeroForcingParam.IsMinimalXSetPerm (pathGraph 4) (Equiv.swap 0 3) ∧
      (pathGraph 4).Adj 0 1 ∧
      ¬ (pathGraph 4).Adj (Equiv.swap (0 : Fin 4) 3 0) (Equiv.swap (0 : Fin 4) 3 1) ∧
      ¬ ∃ e : pathGraph 4 ≃g pathGraph 4, (e : Fin 4 → Fin 4) = Equiv.swap 0 3 := by
  have hperm : zeroForcingParam.IsMinimalXSetPerm (pathGraph 4) (Equiv.swap 0 3) := by
    intro S hS
    rw [zeroForcingParam_isMinimalXSet, isMinimalZeroForcingSet_pathGraph_four_iff] at hS ⊢
    rcases hS with rfl | rfl | rfl
    · refine Or.inr (Or.inl ?_)
      ext x; fin_cases x <;> simp
    · refine Or.inl ?_
      ext x; fin_cases x <;> simp
    · refine Or.inr (Or.inr ?_)
      ext x; fin_cases x <;> simp [Equiv.swap_apply_def]
  have hadj01 : (pathGraph 4).Adj 0 1 := pathGraph_adj.mpr (Or.inl rfl)
  have hnadj31 : ¬ (pathGraph 4).Adj (Equiv.swap (0 : Fin 4) 3 0)
      (Equiv.swap (0 : Fin 4) 3 1) := by
    rw [pathGraph_adj]; decide
  refine ⟨hperm, hadj01, hnadj31, ?_⟩
  rintro ⟨e, he⟩
  have hadj' := e.map_adj_iff.mpr hadj01
  rw [he] at hadj'
  exact hnadj31 hadj'

end AutomorphismGroup

/-! ### 3. Irrelevant Sets for $Z$, $\gamma_P$, $\gamma$, and $Z_+$ (Propositions 2.20–2.25) -/

section ParameterIrrelevantSets

/-- **Proposition 2.20** (`main.tex:609–613`): for `H : SimpleGraph V` and `2 ≤ r`, a subset `T` of
`H.corona (⊥ : SimpleGraph (Fin r))` is $Z$-irrelevant if and only if `T ⊆ Set.range Sum.inl`
(i.e. `T ⊆ V(H)`). -/
theorem isZIrrelevantSet_corona_bot_iff {V : Type u} (H : SimpleGraph V) {r : ℕ}
    (hr : 2 ≤ r) {T : Set (V ⊕ (V × Fin r))} :
    IsZIrrelevantSet (H.corona (⊥ : SimpleGraph (Fin r))) T ↔ T ⊆ Set.range Sum.inl := by
  let G := H.corona (⊥ : SimpleGraph (Fin r))
  have hv_iff : ∀ x : V ⊕ (V × Fin r), IsZIrrelevantVertex G x ↔ x ∈ Set.range Sum.inl := by
    intro x
    rcases x with v₀ | ⟨v₀, j₀⟩
    · simp only [Set.mem_range, exists_apply_eq_apply, iff_true, isZIrrelevantVertex_iff]
      intro S hS hv₀
      have hzf : G.IsZeroForcingSet (S \ {Sum.inl v₀}) := by
        rw [isZeroForcingSet_corona_bot_iff hr]
        intro v
        have hfib : {j : Fin r | Sum.inr (v, j) ∈ S \ {Sum.inl v₀}} =
            {j : Fin r | Sum.inr (v, j) ∈ S} := by ext j; simp
        rw [hfib]
        exact (isZeroForcingSet_corona_bot_iff hr).mp hS.1 v
      exact hS.2 (S \ {Sum.inl v₀}) ⟨Set.sdiff_subset, fun h ↦ (h hv₀).2 rfl⟩ hzf
    · simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false,
        isZIrrelevantVertex_iff, not_forall, Classical.not_not]
      classical
      let dropIdx : V → Fin r := fun v ↦
        if v = v₀ then (if j₀.1 = 0 then ⟨1, hr⟩ else ⟨0, by omega⟩) else ⟨0, by omega⟩
      have hj₀_ne : j₀ ≠ dropIdx v₀ := by
        apply Fin.ne_of_val_ne
        by_cases h0 : j₀.1 = 0 <;> simp [dropIdx, h0]
      let S : Set (V ⊕ (V × Fin r)) :=
        {y | ∃ (v : V) (j : Fin r), y = Sum.inr (v, j) ∧ j ≠ dropIdx v}
      have hfibS : ∀ v : V, {j : Fin r | Sum.inr (v, j) ∈ S} = ({dropIdx v}ᶜ : Set (Fin r)) := by
        intro v; ext j; simp [S]
      have hcard_compl : ∀ k : Fin r, ({k}ᶜ : Set (Fin r)).ncard = r - 1 := fun k ↦ by
        have hsum := Set.ncard_add_ncard_compl ({k} : Set (Fin r))
        rw [Set.ncard_singleton, Nat.card_fin] at hsum; omega
      have hSzf : G.IsZeroForcingSet S :=
        (isZeroForcingSet_corona_bot_iff hr).mpr fun v ↦ by rw [hfibS v, hcard_compl]
      refine ⟨S, (G.isMinimalZeroForcingSet_iff_sdiff_singleton S).mpr
        ⟨hSzf, fun y hy hdiff ↦ ?_⟩, ⟨v₀, j₀, rfl, hj₀_ne⟩⟩
      obtain ⟨v, k, rfl, hkne⟩ := hy
      have hge := (isZeroForcingSet_corona_bot_iff hr).mp hdiff v
      have hfib_diff : {j : Fin r | Sum.inr (v, j) ∈ S \ {Sum.inr (v, k)}} =
          ({dropIdx v}ᶜ : Set (Fin r)) \ {k} := by
        ext j
        simp [S, Set.mem_sdiff]
      rw [hfib_diff] at hge
      have hk_mem : k ∈ ({dropIdx v}ᶜ : Set (Fin r)) := hkne
      have h1 := Set.ncard_sdiff_singleton_add_one hk_mem (Set.toFinite _)
      rw [hcard_compl] at h1
      omega
  rw [isZIrrelevantSet_iff]
  exact ⟨fun h x hx ↦ (hv_iff x).mp (h x hx), fun h x hx ↦ (hv_iff x).mpr (h hx)⟩

/-- Classification of minimal power dominating sets of `cliquePartialCorona r ℓ` (`3 ≤ r`,
`ℓ + 2 ≤ r`): the minimal power dominating sets are precisely the clique singletons
`{Sum.inl i}`. -/
theorem isMinimalPowerDominatingSet_cliquePartialCorona_iff {r ℓ : ℕ} (hr : 3 ≤ r)
    (hℓr : ℓ + 2 ≤ r) {S : Set (Fin r ⊕ Fin ℓ)} :
    (cliquePartialCorona r ℓ).IsMinimalPowerDominatingSet S ↔ ∃ i : Fin r, S = {Sum.inl i} := by
  let G := cliquePartialCorona r ℓ
  have hsingle_pd : ∀ i : Fin r, G.IsPowerDominatingSet {Sum.inl i} := fun i ↦
    isZeroForcingSet_cliquePartialCorona_inl (by omega) i
  have hsingle_min : ∀ i : Fin r, G.IsMinimalPowerDominatingSet {Sum.inl i} := fun i ↦ by
    refine ⟨hsingle_pd i, fun T hT hTpd ↦ ?_⟩
    have hT0 : T = ∅ :=
      (Set.subset_singleton_iff_eq.mp hT.1).resolve_right fun h ↦ hT.2 h.ge
    have : Nonempty (Fin r ⊕ Fin ℓ) := ⟨Sum.inl ⟨0, by omega⟩⟩
    exact powerDominationParam.not_isXSet_empty G (hT0 ▸ hTpd)
  refine ⟨fun hS ↦ ?_, fun ⟨i, hS⟩ ↦ hS ▸ hsingle_min i⟩
  have hex_inl : ∃ i : Fin r, Sum.inl i ∈ S := by
    by_contra hno
    push Not at hno
    have hsub_inr : S ⊆ Set.range Sum.inr := by
      rintro (i | k) hx
      · exact (hno i hx).elim
      · exact ⟨k, rfl⟩
    exact not_isZeroForcingSet_cliquePartialCorona_range_inr hℓr (hS.1.mono hsub_inr)
  obtain ⟨i, hiS⟩ := hex_inl
  refine ⟨i, by_contra fun hne ↦ hS.2 {Sum.inl i}
    ⟨Set.singleton_subset_iff.mpr hiS,
      fun h ↦ hne (Set.Subset.antisymm h (Set.singleton_subset_iff.mpr hiS))⟩ (hsingle_pd i)⟩

/-- **Proposition 2.21** (`main.tex:660–665`): for `3 ≤ r` and `ℓ + 2 ≤ r`, a subset `T` of
`cliquePartialCorona r ℓ` ($G(r, \ell)$) is $\gamma_P$-irrelevant if and only if
`T ⊆ (cliquePartialCorona r ℓ).leafSet`. -/
theorem isPdIrrelevantSet_cliquePartialCorona_iff {r ℓ : ℕ} (hr : 3 ≤ r) (hℓr : ℓ + 2 ≤ r)
    {T : Set (Fin r ⊕ Fin ℓ)} :
    IsPdIrrelevantSet (cliquePartialCorona r ℓ) T ↔
      T ⊆ (cliquePartialCorona r ℓ).leafSet := by
  rw [leafSet_cliquePartialCorona hr (by omega), isPdIrrelevantSet_iff]
  refine ⟨fun h x hxT ↦ ?_, fun h x hxT S hS hxS ↦ ?_⟩
  · rcases x with i | k
    · exfalso
      exact h (Sum.inl i) hxT {Sum.inl i}
        ((isMinimalPowerDominatingSet_cliquePartialCorona_iff hr hℓr).mpr ⟨i, rfl⟩)
        (Set.mem_singleton _)
    · exact ⟨k, rfl⟩
  · obtain ⟨k, rfl⟩ := h hxT
    obtain ⟨i, rfl⟩ := (isMinimalPowerDominatingSet_cliquePartialCorona_iff hr hℓr).mp hS
    exact Sum.inr_ne_inl (Set.mem_singleton_iff.mp hxS)

/-- **Remark 2.22** (`\label{r:all-min-dom}`, `main.tex:672–674`): every vertex `v` of a finite
graph `G` belongs to a minimal dominating set of `G`. -/
theorem exists_isMinimalXSet_dominationParam_mem {V : Type u} [Finite V] (G : SimpleGraph V)
    (v : V) :
    ∃ S : Set V, dominationParam.IsMinimalXSet G S ∧ v ∈ S := by
  obtain ⟨S, hdom, hmin, hv⟩ := G.exists_isMinimalDominatingSet_mem v
  exact ⟨S, (dominationParam.isMinimalXSet_iff G S).mpr ⟨hdom, hmin⟩, hv⟩

/-- **Proposition 2.23** (`\label{p:no-dom-irrel}`, `main.tex:678–680`): every $\gamma$-irrelevant
set of a finite graph is empty. -/
theorem eq_empty_of_isDomIrrelevantSet {V : Type u} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsDomIrrelevantSet G S) : S = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hvS
  obtain ⟨M, hM, hvM⟩ := exists_isMinimalXSet_dominationParam_mem G v
  exact isDomIrrelevantSet_iff G S |>.mp hS v hvS M hM hvM

theorem isDomIrrelevantSet_iff_eq_empty {V : Type u} [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsDomIrrelevantSet G S ↔ S = ∅ :=
  ⟨eq_empty_of_isDomIrrelevantSet, fun h ↦ by simp [h]⟩

private def dtarCongrAcrossUniv {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : dtar G ≃g dtar H where
  toFun S := ⟨e '' S.1, (e.isDominatingSet_image_iff S.1).mpr S.2⟩
  invFun T := ⟨e.symm '' T.1, (e.symm.isDominatingSet_image_iff T.1).mpr T.2⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext y; simp)
  map_rel_iff' {S₁ S₂} := by
    let T₁ : {S : Set W // dominationParam.IsXSet H S} :=
      ⟨e '' S₁.1, (e.isDominatingSet_image_iff S₁.1).mpr S₁.2⟩
    let T₂ : {S : Set W // dominationParam.IsXSet H S} :=
      ⟨e '' S₂.1, (e.isDominatingSet_image_iff S₂.1).mpr S₂.2⟩
    let U₁ : {S : Set V // dominationParam.IsXSet G S} := ⟨S₁.1, S₁.2⟩
    let U₂ : {S : Set V // dominationParam.IsXSet G S} := ⟨S₂.1, S₂.2⟩
    change (dominationParam.xtar H).Adj T₁ T₂ ↔ (dominationParam.xtar G).Adj U₁ U₂
    rw [dominationParam.xtar_adj, dominationParam.xtar_adj]
    change (symmDiff (e '' S₁.1) (e '' S₂.1)).encard = 1 ↔ (symmDiff S₁.1 S₂.1).encard = 1
    have hsd : symmDiff (e '' S₁.1) (e '' S₂.1) = e '' symmDiff S₁.1 S₂.1 := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y
      simp [Set.mem_symmDiff, e.injective.mem_set_image]
    rw [hsd, e.injective.injOn.encard_image]

/-- **Corollary 2.24** (`main.tex:684–685`): every domination TAR isomorphism
`φ : dtar G ≃g dtar G'` between finite isolate-free graphs automatically preserves set cardinalities
and is induced by a vertex bijection `ψ : V ≃ W`. -/
theorem ncard_eq_and_exists_equiv_of_dtar_iso {V : Type*} {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ : dtar G ≃g dtar G') :
    (∀ S : {A : Set V // G.IsDominatingSet A}, (φ S).1.ncard = S.1.ncard) ∧
      ∃ ψ : V ≃ W, ∀ S : {A : Set V // G.IsDominatingSet A}, (φ S).1 = ψ '' S.1 := by
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let G₀ : SimpleGraph (Fin (Nat.card V)) := G.comap eV.symm
  let G'₀ : SimpleGraph (Fin (Nat.card W)) := G'.comap eW.symm
  let eG : G ≃g G₀ := { toEquiv := eV, map_rel_iff' := by simp [G₀, eV.symm_apply_apply] }
  let eG' : G' ≃g G'₀ := { toEquiv := eW, map_rel_iff' := by simp [G'₀, eW.symm_apply_apply] }
  have hG₀ : ∀ i, ¬ G₀.IsIsolated i := fun i hi ↦
    hG (eG.symm i) fun v hv ↦
      hi (eG v) (by simpa [eG.apply_symm_apply] using eG.map_adj_iff.mpr hv)
  have hG'₀ : ∀ j, ¬ G'₀.IsIsolated j := fun j hj ↦
    hG' (eG'.symm j) fun w hw ↦
      hj (eG' w) (by simpa [eG'.apply_symm_apply] using eG'.map_adj_iff.mpr hw)
  let φ₀ : dominationParam.xtar G₀ ≃g dominationParam.xtar G'₀ :=
    ((dtarCongrAcrossUniv eG).symm.trans φ).trans (dtarCongrAcrossUniv eG')
  have hR' := dominationParam.isXIrrelevantSet_univ_sdiff_image_univ φ₀
  have hR'_empty : Set.univ \ (φ₀ ⟨Set.univ, dominationParam.isXSet_univ G₀⟩).1 = ∅ :=
    eq_empty_of_isDomIrrelevantSet ((isDomIrrelevantSet_def _ _).symm ▸ hR')
  have hUniv₀ : (φ₀ ⟨Set.univ, dominationParam.isXSet_univ G₀⟩).1 = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (Set.sdiff_eq_empty.mp hR'_empty)
  have hcard₀ := dominationParam.ncard_eq_of_xtar_iso_of_map_univ hG₀ hG'₀ φ₀ hUniv₀
  obtain ⟨ψ₀, hψ₀⟩ := (dominationParam.forall_ncard_eq_iff_exists_equiv hG₀ hG'₀ φ₀).mp hcard₀
  let ψ : V ≃ W := (eV.trans ψ₀).trans eW.symm
  have hψ_all : ∀ S : {A : Set V // G.IsDominatingSet A}, (φ S).1 = ψ '' S.1 := by
    intro S
    let S₀ : {A : Set (Fin (Nat.card V)) // G₀.IsDominatingSet A} :=
      dtarCongrAcrossUniv eG S
    have h1 := hψ₀ S₀
    have hφ₀_val : (φ₀ S₀).1 = eW '' (φ S).1 := by
      change (eW '' ((φ ((dtarCongrAcrossUniv eG).symm (dtarCongrAcrossUniv eG S))).1)) = _
      rw [(dtarCongrAcrossUniv eG).symm_apply_apply]
    rw [hφ₀_val] at h1
    apply Set.image_injective.mpr eW.injective
    rw [h1]
    change ψ₀ '' (eV '' S.1) = eW '' (ψ '' S.1)
    rw [Set.image_image, Set.image_image]
    congr 1; funext x; simp [ψ]
  exact ⟨fun S ↦ by rw [hψ_all S, Set.ncard_image_of_injective S.1 ψ.injective], ⟨ψ, hψ_all⟩⟩

/-- **Proposition 2.25** (`main.tex:689–691`, Ekstrand et al.): for every vertex `v` of a finite
graph `G`, there exists a minimum PSD zero forcing set containing `v`. -/
theorem exists_isMinimumPsdZeroForcingSet_mem_vertex {V : Type u} [Finite V] (G : SimpleGraph V)
    (v : V) :
    ∃ S : Set V, G.IsMinimumPsdZeroForcingSet S ∧ v ∈ S :=
  G.exists_isMinimumPsdZeroForcingSet_mem v

/-- Every $Z_+$-irrelevant set of a finite graph is empty. -/
theorem eq_empty_of_isPsdZIrrelevantSet {V : Type u} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsPsdZIrrelevantSet G S) : S = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hvS
  obtain ⟨M, hM, hvM⟩ := G.exists_isMinimalPsdZeroForcingSet_mem v
  exact isPsdZIrrelevantSet_iff G S |>.mp hS v hvS M hM hvM

theorem isPsdZIrrelevantSet_iff_eq_empty {V : Type u} [Finite V] (G : SimpleGraph V) (S : Set V) :
    IsPsdZIrrelevantSet G S ↔ S = ∅ :=
  ⟨eq_empty_of_isPsdZIrrelevantSet, fun h ↦ by simp [h]⟩

private def psdztarCongrAcrossUniv {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : psdztar G ≃g psdztar H where
  toFun S := ⟨e '' S.1, (e.isPsdZeroForcingSet_image_iff S.1).mpr S.2⟩
  invFun T := ⟨e.symm '' T.1, (e.symm.isPsdZeroForcingSet_image_iff T.1).mpr T.2⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext y; simp)
  map_rel_iff' {S₁ S₂} := by
    let T₁ : {S : Set W // psdZeroForcingParam.IsXSet H S} :=
      ⟨e '' S₁.1, (e.isPsdZeroForcingSet_image_iff S₁.1).mpr S₁.2⟩
    let T₂ : {S : Set W // psdZeroForcingParam.IsXSet H S} :=
      ⟨e '' S₂.1, (e.isPsdZeroForcingSet_image_iff S₂.1).mpr S₂.2⟩
    let U₁ : {S : Set V // psdZeroForcingParam.IsXSet G S} := ⟨S₁.1, S₁.2⟩
    let U₂ : {S : Set V // psdZeroForcingParam.IsXSet G S} := ⟨S₂.1, S₂.2⟩
    change (psdZeroForcingParam.xtar H).Adj T₁ T₂ ↔ (psdZeroForcingParam.xtar G).Adj U₁ U₂
    rw [psdZeroForcingParam.xtar_adj, psdZeroForcingParam.xtar_adj]
    change (symmDiff (e '' S₁.1) (e '' S₂.1)).encard = 1 ↔ (symmDiff S₁.1 S₂.1).encard = 1
    have hsd : symmDiff (e '' S₁.1) (e '' S₂.1) = e '' symmDiff S₁.1 S₂.1 := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y
      simp [Set.mem_symmDiff, e.injective.mem_set_image]
    rw [hsd, e.injective.injOn.encard_image]

/-- **Corollary 2.26** (`\label{p:no-Zp-irrel}`, `main.tex:693–695`): every PSD zero forcing TAR
isomorphism `φ : psdztar G ≃g psdztar G'` between finite isolate-free graphs automatically preserves
set cardinalities and is induced by a vertex bijection `ψ : V ≃ W`. -/
theorem ncard_eq_and_exists_equiv_of_psdztar_iso {V : Type*} {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ : psdztar G ≃g psdztar G') :
    (∀ S : {A : Set V // G.IsPsdZeroForcingSet A}, (φ S).1.ncard = S.1.ncard) ∧
      ∃ ψ : V ≃ W, ∀ S : {A : Set V // G.IsPsdZeroForcingSet A}, (φ S).1 = ψ '' S.1 := by
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let eW : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let G₀ : SimpleGraph (Fin (Nat.card V)) := G.comap eV.symm
  let G'₀ : SimpleGraph (Fin (Nat.card W)) := G'.comap eW.symm
  let eG : G ≃g G₀ := { toEquiv := eV, map_rel_iff' := by simp [G₀, eV.symm_apply_apply] }
  let eG' : G' ≃g G'₀ := { toEquiv := eW, map_rel_iff' := by simp [G'₀, eW.symm_apply_apply] }
  have hG₀ : ∀ i, ¬ G₀.IsIsolated i := fun i hi ↦
    hG (eG.symm i) fun v hv ↦
      hi (eG v) (by simpa [eG.apply_symm_apply] using eG.map_adj_iff.mpr hv)
  have hG'₀ : ∀ j, ¬ G'₀.IsIsolated j := fun j hj ↦
    hG' (eG'.symm j) fun w hw ↦
      hj (eG' w) (by simpa [eG'.apply_symm_apply] using eG'.map_adj_iff.mpr hw)
  let φ₀ : psdZeroForcingParam.xtar G₀ ≃g psdZeroForcingParam.xtar G'₀ :=
    ((psdztarCongrAcrossUniv eG).symm.trans φ).trans (psdztarCongrAcrossUniv eG')
  have hR' := psdZeroForcingParam.isXIrrelevantSet_univ_sdiff_image_univ φ₀
  have hR'_empty : Set.univ \ (φ₀ ⟨Set.univ, psdZeroForcingParam.isXSet_univ G₀⟩).1 = ∅ :=
    eq_empty_of_isPsdZIrrelevantSet ((isPsdZIrrelevantSet_def _ _).symm ▸ hR')
  have hUniv₀ : (φ₀ ⟨Set.univ, psdZeroForcingParam.isXSet_univ G₀⟩).1 = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (Set.sdiff_eq_empty.mp hR'_empty)
  have hcard₀ := psdZeroForcingParam.ncard_eq_of_xtar_iso_of_map_univ hG₀ hG'₀ φ₀ hUniv₀
  obtain ⟨ψ₀, hψ₀⟩ :=
    (psdZeroForcingParam.forall_ncard_eq_iff_exists_equiv hG₀ hG'₀ φ₀).mp hcard₀
  let ψ : V ≃ W := (eV.trans ψ₀).trans eW.symm
  have hψ_all : ∀ S : {A : Set V // G.IsPsdZeroForcingSet A}, (φ S).1 = ψ '' S.1 := by
    intro S
    let S₀ : {A : Set (Fin (Nat.card V)) // G₀.IsPsdZeroForcingSet A} :=
      psdztarCongrAcrossUniv eG S
    have h1 := hψ₀ S₀
    have hφ₀_val : (φ₀ S₀).1 = eW '' (φ S).1 := by
      change (eW '' ((φ ((psdztarCongrAcrossUniv eG).symm
        (psdztarCongrAcrossUniv eG S))).1)) = _
      rw [(psdztarCongrAcrossUniv eG).symm_apply_apply]
    rw [hφ₀_val] at h1
    apply Set.image_injective.mpr eW.injective
    rw [h1]
    change ψ₀ '' (eV '' S.1) = eW '' (ψ '' S.1)
    rw [Set.image_image, Set.image_image]
    congr 1; funext x; simp [ψ]
  exact ⟨fun S ↦ by rw [hψ_all S, Set.ncard_image_of_injective S.1 ψ.injective], ⟨ψ, hψ_all⟩⟩

end ParameterIrrelevantSets

/-! ### 4. Zero Forcing TAR Graphs and Zero Forcing Polynomials (Section 2.3) -/

section ZeroForcingPolynomials

/-- **Corollary 2.27** (`\label{isomorph-zfpoly}`, `main.tex:704`): if `ztar G ≃g ztar G'` on finite
isolate-free graphs, then `G` and `G'` have equal zero forcing polynomials. -/
theorem zeroForcingPolynomial_eq_of_ztar_iso {V : Type*} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (e : ztar G ≃g ztar G') :
    G.zeroForcingPolynomial = G'.zeroForcingPolynomial := by
  obtain ⟨ψ, hψ⟩ := exists_equiv_isZeroForcingSet_iff_of_ztar_iso hG hG' ⟨e⟩
  ext k
  rw [G.coeff_zeroForcingPolynomial k, G'.coeff_zeroForcingPolynomial k, Nat.cast_inj,
    G.zeroForcingCount_def, G'.zeroForcingCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun S ↦ ⟨S.1.map ψ.toEmbedding, by
        have hS := (G.mem_zeroForcingSetsOfCard k S.1).mp S.2
        exact (G'.mem_zeroForcingSetsOfCard k _).mpr
          ⟨by simpa [Finset.coe_map] using (hψ (S.1 : Set V)).mp hS.1, by simp [hS.2]⟩⟩
      invFun := fun T ↦ ⟨T.1.map ψ.symm.toEmbedding, by
        have hT := (G'.mem_zeroForcingSetsOfCard k T.1).mp T.2
        have himg : ψ '' ((T.1.map ψ.symm.toEmbedding : Finset V) : Set V) = (T.1 : Set W) := by
          ext w; simp
        exact (G.mem_zeroForcingSetsOfCard k _).mpr
          ⟨(hψ _).mpr (himg ▸ hT.1), by simp [hT.2]⟩⟩
      left_inv := fun S ↦ Subtype.ext (by ext v; simp)
      right_inv := fun T ↦ Subtype.ext (by ext w; simp) }

/-- If a bijection `ψ : V ≃ W` maps minimal zero forcing sets of `G` to minimal zero forcing sets
of `G'`, then `G.zeroForcingCount k ≤ G'.zeroForcingCount k` for every `k : ℕ`. -/
theorem zeroForcingCount_le_of_maps_minimal {V : Type*} {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hmin : ∀ S : Set V, G.IsMinimalZeroForcingSet S → G'.IsMinimalZeroForcingSet (ψ '' S))
    (k : ℕ) :
    G.zeroForcingCount k ≤ G'.zeroForcingCount k := by
  have hzf_map : ∀ S : Set V, G.IsZeroForcingSet S → G'.IsZeroForcingSet (ψ '' S) := by
    intro S hS
    obtain ⟨M, hMS, hMmin⟩ := hS.exists_subset_isMinimalZeroForcingSet
    exact (hmin M hMmin).1.mono (Set.image_mono hMS)
  rw [G.zeroForcingCount_def, G'.zeroForcingCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  let f : G.zeroForcingSetsOfCard k → G'.zeroForcingSetsOfCard k := fun S ↦
    ⟨S.1.map ψ.toEmbedding, by
      have hS := (G.mem_zeroForcingSetsOfCard k S.1).mp S.2
      exact (G'.mem_zeroForcingSetsOfCard k _).mpr
        ⟨by simpa [Finset.coe_map] using hzf_map (S.1 : Set V) hS.1, by simp [hS.2]⟩⟩
  have hinj : Function.Injective f := fun S₁ S₂ h ↦ Subtype.ext <| by
    have hm : S₁.1.map ψ.toEmbedding = S₂.1.map ψ.toEmbedding := Subtype.mk.inj h
    ext v
    have hv := Finset.ext_iff.mp hm (ψ v)
    simpa using hv
  exact Fintype.card_le_of_injective f hinj

/-- **Corollary 2.29** (`main.tex:755–759`): if a bijection `ψ : V ≃ W` maps minimal zero forcing
sets of `G` to minimal zero forcing sets of `G'`, then every coefficient of
`G.zeroForcingPolynomial` is bounded above by the corresponding coefficient of
`G'.zeroForcingPolynomial`. -/
theorem coeff_zeroForcingPolynomial_le_of_maps_minimal {V : Type*} {W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hmin : ∀ S : Set V, G.IsMinimalZeroForcingSet S → G'.IsMinimalZeroForcingSet (ψ '' S))
    (k : ℕ) :
    (G.zeroForcingPolynomial).coeff k ≤ (G'.zeroForcingPolynomial).coeff k := by
  rw [G.coeff_zeroForcingPolynomial k, G'.coeff_zeroForcingPolynomial k]
  exact Nat.cast_le.mpr (zeroForcingCount_le_of_maps_minimal ψ hmin k)

end ZeroForcingPolynomials

end Papers.arxiv_2205_09668
