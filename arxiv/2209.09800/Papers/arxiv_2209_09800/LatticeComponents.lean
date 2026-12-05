module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Lavollée, Konrad Swanepoel, "A Tight
   Bound for the Number of Edges of Matchstick Graphs", arXiv:2209.09800,
   https://arxiv.org/abs/2209.09800, DOI: https://doi.org/10.1007/s00454-023-00530-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09800.BasicClaims
public import Papers.arxiv_2209_09800.LatticeBoundary

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Lattice Components and Claims 7–9

Maximal $2$-connected triangular-lattice subgraphs (`IsLatticeComponent` and `latticeComponents`),
structural properties (inducedness, unique supporting lattice, pairwise edge-disjointness,
containment of every triangular inner face), and Claims 7–9 for Jérémy Lavollée and Konrad
Swanepoel, *A tight bound for the number of edges of matchstick graphs* (`arXiv:2209.09800`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Lattice components**: `IsLatticeComponent`, `isLatticeComponent_def`,
  `isLatticeComponent_iff`, `IsLatticeComponent.isVertexConnected_two`,
  `IsLatticeComponent.three_le_natCard_verts`, `IsLatticeComponent.liesOnTriangularLattice`,
  `IsLatticeComponent.isInduced`, `IsLatticeComponent.edgeSet_disjoint`,
  `exists_isLatticeComponent_of_mem_innerFaces_three`, `latticeComponents`,
  `latticeComponents_def`, `mem_latticeComponents_iff`.
- **Claim 7**: `claim7_matchstickPhi_le_outerLength`.
- **Claim 8**: `claim8_lower_card_verts`,
  `claim8_upper_card_verts`.
- **Claim 9**: `claim9_exists_largest_latticeComponent`.

## Source correspondence

Citing `main.tex` (`arXiv:2209.09800`):
- Section 2.5 (`main.tex:331–336`): definition of lattice components and edge-disjointness.
- Claim 7 (`\label{lattice-boundary}`, `main.tex:338–347`): `claim7_matchstickPhi_le_outerLength`.
- Claim 8 (`\label{lattice-components}`, `main.tex:351–371`): `claim8_lower_card_verts` and
  `claim8_upper_card_verts`.
- Claim 9 (`\label{n1bound}`, `main.tex:376–424`): `claim9_exists_largest_latticeComponent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_09800

open EuclideanGeometry Function MeasureTheory Set SimpleGraph

/-! ### 1. Structural properties of maximal 2-connected lattice components -/

section LatticeComponentAPI

variable {V : Type*}

/-- Restricting a matchstick drawing `(G, p)` to a subgraph `H : G.Subgraph` yields a matchstick
drawing of `H.coe` via `p ∘ Subtype.val`. -/
theorem IsMatchstickDrawing.subgraph {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hD : IsMatchstickDrawing G p) (H : G.Subgraph) :
    IsMatchstickDrawing H.coe (p ∘ Subtype.val) :=
  (hD.induce H.verts).mono (H := H.coe) fun _ _ h ↦ H.adj_sub h

/-- A **lattice component** of a graph `G` placed at `p` is a maximal $2$-vertex-connected
subgraph whose placed vertices lie on a triangular lattice (`main.tex:332`). -/
def IsLatticeComponent (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (K : G.Subgraph) : Prop :=
  Maximal
    (fun H : G.Subgraph ↦ H.coe.IsVertexConnected 2 ∧ LiesOnTriangularLattice (p '' H.verts)) K

/-- Explicit unfolding of `IsLatticeComponent`. -/
theorem isLatticeComponent_def (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (K : G.Subgraph) :
    IsLatticeComponent G p K ↔
      Maximal
        (fun H : G.Subgraph ↦ H.coe.IsVertexConnected 2 ∧ LiesOnTriangularLattice (p '' H.verts))
        K := Iff.rfl

/-- Characterization of `IsLatticeComponent`. -/
@[simp, grind =]
theorem isLatticeComponent_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {K : G.Subgraph} :
    IsLatticeComponent G p K ↔
      Maximal
        (fun H : G.Subgraph ↦ H.coe.IsVertexConnected 2 ∧ LiesOnTriangularLattice (p '' H.verts))
        K := Iff.rfl

private lemma isVertexConnected_of_le {W : Type*} {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂)
    {k : ℕ} (h₁ : H₁.IsVertexConnected k) : H₂.IsVertexConnected k := by
  rw [SimpleGraph.isVertexConnected_iff] at h₁ ⊢
  refine ⟨h₁.1, fun s hs x y ↦ ?_⟩
  obtain ⟨q⟩ := h₁.2 hs x y
  let f : H₁.induce sᶜ →g H₂.induce sᶜ := ⟨id, fun hadj ↦ hle hadj⟩
  exact ⟨q.map f⟩

private lemma finite_subgraph [Finite V] (G : SimpleGraph V) : Finite G.Subgraph := by
  let f : G.Subgraph → Set V × (V → V → Prop) := fun H ↦ (H.verts, H.Adj)
  have hinj : Function.Injective f := fun H₁ H₂ h ↦
    Subgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Finite.of_injective f hinj

private lemma exists_le_maximal_subgraph [Finite V] (G : SimpleGraph V)
    {P : G.Subgraph → Prop} {H : G.Subgraph} (hH : P H) :
    ∃ K : G.Subgraph, Maximal P K ∧ H ≤ K := by
  classical
  let _ : Finite G.Subgraph := finite_subgraph G
  let _ : Fintype G.Subgraph := Fintype.ofFinite G.Subgraph
  let S : Finset G.Subgraph := Finset.univ.filter fun K ↦ P K ∧ H ≤ K
  have hHS : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, le_rfl⟩
  let f : G.Subgraph → ℕ := fun K ↦ K.verts.ncard + K.edgeSet.ncard
  obtain ⟨K, hKS, hmax⟩ := S.exists_max_image f ⟨H, hHS⟩
  obtain ⟨hPK, hHK⟩ := (Finset.mem_filter.mp hKS).2
  refine ⟨K, ⟨hPK, fun K' hPK' hKK' ↦ ?_⟩, hHK⟩
  have hK'S : K' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPK', hHK.trans hKK'⟩
  have hf_le : f K' ≤ f K := hmax K' hK'S
  have hV_sub : K.verts ⊆ K'.verts := hKK'.1
  have hE_sub : K.edgeSet ⊆ K'.edgeSet := fun e he ↦
    Sym2.ind (fun _ _ hadj ↦ hKK'.2 hadj) e he
  have hV_ncard : K.verts.ncard ≤ K'.verts.ncard := Set.ncard_le_ncard hV_sub (Set.toFinite _)
  have hE_ncard : K.edgeSet.ncard ≤ K'.edgeSet.ncard := Set.ncard_le_ncard hE_sub (Set.toFinite _)
  have hV_eq : K.verts = K'.verts :=
    Set.eq_of_subset_of_ncard_le hV_sub (by dsimp [f] at hf_le; omega) (Set.toFinite _)
  have hE_eq : K.edgeSet = K'.edgeSet :=
    Set.eq_of_subset_of_ncard_le hE_sub (by dsimp [f] at hf_le; omega) (Set.toFinite _)
  exact le_of_eq (Subgraph.ext hV_eq.symm (funext₂ fun u v ↦ propext (by
    rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, hE_eq])))

namespace IsLatticeComponent

/-- Every lattice component is $2$-connected. -/
theorem isVertexConnected_two {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {K : G.Subgraph} (hK : IsLatticeComponent G p K) : K.coe.IsVertexConnected 2 := hK.prop.1

/-- Every lattice component of a finite graph has at least $3$ vertices. -/
theorem three_le_natCard_verts [Finite V] {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {K : G.Subgraph} (hK : IsLatticeComponent G p K) : 3 ≤ Nat.card K.verts := by
  have hcard : (3 : ℕ∞) ≤ ENat.card K.verts := hK.isVertexConnected_two.add_one_le_card
  rw [ENat.card_eq_coe_natCard] at hcard
  exact_mod_cast hcard

/-- The vertices of a lattice component map into a single unit triangular lattice. -/
theorem liesOnTriangularLattice {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {K : G.Subgraph} (hK : IsLatticeComponent G p K) :
    LiesOnTriangularLattice (p '' K.verts) := hK.prop.2

/-- Range form of `IsLatticeComponent.liesOnTriangularLattice` for the restricted placement. -/
theorem liesOnTriangularLattice_range {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {K : G.Subgraph} (hK : IsLatticeComponent G p K) :
    LiesOnTriangularLattice (Set.range (p ∘ (Subtype.val : K.verts → V))) := by
  simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
    hK.liesOnTriangularLattice

/-- Every lattice component is an induced subgraph of `G`. -/
theorem isInduced {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    {K : G.Subgraph} (hK : IsLatticeComponent G p K) : K.IsInduced := by
  let K' : G.Subgraph :=
    { verts := K.verts
      Adj := fun u v ↦ u ∈ K.verts ∧ v ∈ K.verts ∧ G.Adj u v
      adj_sub := fun h ↦ h.2.2
      edge_vert := fun h ↦ h.1
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
  have hle : K ≤ K' := ⟨le_rfl, fun _ _ h ↦ ⟨K.edge_vert h, K.edge_vert h.symm, K.adj_sub h⟩⟩
  have hcoe : K.coe ≤ K'.coe := fun _ _ h ↦ hle.2 h
  have hK' : K' ≤ K := hK.2
    ⟨isVertexConnected_of_le hcoe hK.isVertexConnected_two, hK.liesOnTriangularLattice⟩ hle
  intro u hu v hv hadj
  exact hK'.2 ⟨hu, hv, hadj⟩

/-- Two distinct lattice components of a matchstick drawing `(G, p)` cannot share an edge
(`main.tex:336`). -/
theorem edgeSet_disjoint {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hD : IsMatchstickDrawing G p) {K₁ K₂ : G.Subgraph}
    (hK₁ : IsLatticeComponent G p K₁) (hK₂ : IsLatticeComponent G p K₂) (hne : K₁ ≠ K₂) :
    Disjoint K₁.edgeSet K₂.edgeSet := by
  refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
  refine Sym2.ind (fun a b he₁ he₂ ↦ ?_) e he₁ he₂
  rw [Subgraph.mem_edgeSet] at he₁ he₂
  have ha₁ : a ∈ K₁.verts := K₁.edge_vert he₁
  have hb₁ : b ∈ K₁.verts := K₁.edge_vert he₁.symm
  have ha₂ : a ∈ K₂.verts := K₂.edge_vert he₂
  have hb₂ : b ∈ K₂.verts := K₂.edge_vert he₂.symm
  have hab : a ≠ b := he₁.ne
  have hdist : Dist.dist (p a) (p b) = 1 := hD.dist_eq_one (K₁.adj_sub he₁)
  obtain ⟨L₁, hL₁, hsub₁⟩ := liesOnTriangularLattice_iff.mp hK₁.liesOnTriangularLattice
  obtain ⟨L₂, hL₂, hsub₂⟩ := liesOnTriangularLattice_iff.mp hK₂.liesOnTriangularLattice
  have hL_eq : L₁ = L₂ :=
    eq_of_isTriangularLattice_of_dist_eq_one hL₁ hL₂
      (hsub₁ (mem_image_of_mem p ha₁)) (hsub₁ (mem_image_of_mem p hb₁))
      (hsub₂ (mem_image_of_mem p ha₂)) (hsub₂ (mem_image_of_mem p hb₂)) hdist
  have hlat_sup : LiesOnTriangularLattice (p '' (K₁ ⊔ K₂).verts) := by
    refine liesOnTriangularLattice_iff.mpr ⟨L₁, hL₁, ?_⟩
    rw [Subgraph.verts_sup, Set.image_union]
    exact Set.union_subset hsub₁ (hL_eq ▸ hsub₂)
  have h2_sup : (K₁ ⊔ K₂).coe.IsVertexConnected 2 :=
    isVertexConnected_two_sup_of_two_mem_inter hK₁.isVertexConnected_two hK₂.isVertexConnected_two
      ⟨a, b, hab, ha₁, ha₂, hb₁, hb₂⟩
  have h1 : K₁ ⊔ K₂ ≤ K₁ := hK₁.2 ⟨h2_sup, hlat_sup⟩ le_sup_left
  have h2 : K₁ ⊔ K₂ ≤ K₂ := hK₂.2 ⟨h2_sup, hlat_sup⟩ le_sup_right
  exact (le_antisymm (le_sup_right.trans h1) (le_sup_left.trans h2)).symm

end IsLatticeComponent

/-- Every triangular simple cycle `C` (`C.length = 3`) in a finite matchstick drawing `(G, p)`
is contained in some lattice component `K`. -/
theorem exists_isLatticeComponent_of_isSimpleCycle_three [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hD : IsMatchstickDrawing G p)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) (hlen : C.length = 3) :
    ∃ K : G.Subgraph, IsLatticeComponent G p K ∧ cycleSubgraph G C ≤ K := by
  let a := C[0]'(by omega)
  let b := C[1]'(by omega)
  have hab : G.Adj a b := by
    simpa [a, b, Nat.mod_eq_of_lt (by omega : 1 < C.length)] using hC.2.2 0 (by omega)
  obtain ⟨L, ⟨hL, haL, hbL⟩, -⟩ :=
    existsUnique_isTriangularLattice_of_dist_eq_one (hD.dist_eq_one hab)
  have hC_subL : LiesOnTriangularLattice (p '' (cycleSubgraph G C).verts) := by
    refine liesOnTriangularLattice_iff.mpr ⟨L, hL, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [cycleSubgraph_verts, mem_ofPred_eq] at hx
    exact forall_mem_isTriangularLattice_of_length_eq_three hD hL hC hlen hab.ne
      (List.getElem_mem _) (List.getElem_mem _) haL hbL x hx
  exact exists_le_maximal_subgraph G ⟨isVertexConnected_two_cycleSubgraph hC, hC_subL⟩

/-- The finite set of all lattice components of a finite placed graph `(G, p)`. -/
noncomputable def latticeComponents [Finite V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin 2)) : Finset G.Subgraph := by
  classical
  let _ : Finite G.Subgraph := finite_subgraph G
  let _ : Fintype G.Subgraph := Fintype.ofFinite G.Subgraph
  exact Finset.univ.filter (IsLatticeComponent G p)

/-- Explicit filter unfolding of `latticeComponents`. -/
theorem latticeComponents_def [Finite V] (G : SimpleGraph V)
    (p : V → EuclideanSpace ℝ (Fin 2)) :
    ∀ K : G.Subgraph, K ∈ latticeComponents G p ↔ IsLatticeComponent G p K := fun K ↦ by
  classical
  simp [latticeComponents]

/-- Membership characterization for `latticeComponents`. -/
@[simp, grind =]
theorem mem_latticeComponents_iff [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} {K : G.Subgraph} :
    K ∈ latticeComponents G p ↔ IsLatticeComponent G p K :=
  latticeComponents_def G p K

/-- Every triangular inner face of `D` belongs to some lattice component in `latticeComponents`. -/
theorem exists_mem_latticeComponents_of_mem_innerFaces_three [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    {C : List V} (hC : C ∈ D.innerFaces) (hlen : C.length = 3) :
    ∃ K ∈ latticeComponents G p, cycleSubgraph G C ≤ K := by
  obtain ⟨K, hK, hle⟩ := exists_isLatticeComponent_of_isSimpleCycle_three D.matchstick
    (D.inner_isSimpleCycle C hC) hlen
  exact ⟨K, mem_latticeComponents_iff.mpr hK, hle⟩

end LatticeComponentAPI

/-! ### 2. Claim 7: boundary lower bound for lattice components -/

section ClaimSeven

variable {V : Type*}

/-- **Claim 7 (`\label{lattice-boundary}`, `main.tex:338–347`)**: for every lattice component `K`
of `(G, p)` with polygonal face decomposition `D_K`, the outer boundary length of `K` satisfies
`φ(|V(K)|) ≤ D_K.outerLength`. -/
theorem claim7_matchstickPhi_le_outerLength {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} {K : G.Subgraph}
    (hK : IsLatticeComponent G p K)
    (D_K : MatchstickFaceDecomp K.coe (p ∘ Subtype.val)) :
    matchstickPhi (Nat.card K.verts : ℝ) ≤ (D_K.outerLength : ℝ) :=
  matchstickPhi_natCard_le_outerLength_of_liesOnTriangularLattice D_K
    hK.liesOnTriangularLattice_range

end ClaimSeven

/-! ### 3. Claim 8: vertex-coverage bounds for lattice components -/

section ClaimEight

universe u

variable {V : Type u}

private lemma ncard_cycleEdgeSet_incident_mem' {H : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle H C) {v : V} (hv : v ∈ C) :
    ({e ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ e}).ncard = 2 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  have hn : 3 ≤ C.length := hC.2.1
  let kp : ℕ := if k = 0 then C.length - 1 else k - 1
  let kn : ℕ := if k + 1 = C.length then 0 else k + 1
  have hkp : kp < C.length := by dsimp [kp]; split_ifs <;> omega
  have hkn : kn < C.length := by dsimp [kn]; split_ifs <;> omega
  have hkn_mod : (k + 1) % C.length = kn := by
    dsimp [kn]; split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hkp_succ : (kp + 1) % C.length = k := by
    dsimp [kp]; split_ifs with h
    · subst h; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]
  let e₁ : Sym2 V := s(C[k], C[kn])
  let e₂ : Sym2 V := s(C[kp], C[k])
  have hidx : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
      C[a]'ha = C[b]'hb → a = b := fun _ _ h ↦ (List.Nodup.getElem_inj_iff hC.1).mp h
  have hne : e₁ ≠ e₂ := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · have := hidx hk hkp h1; dsimp [kp] at this; split_ifs at this <;> omega
    · have := hidx hkn hkp h2; dsimp [kn, kp] at this; split_ifs at this <;> omega
  have hset : {e ∈ ChenYuPlanar.cycleEdgeSet C | C[k] ∈ e} = {e₁, e₂} := by
    ext e; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hmem⟩
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · have hik : i = k := (hidx hk hi h1).symm; subst hik; left; simp only [e₁, hkn_mod]
      · have hi1 : (i + 1) % C.length = k := (hidx hk _ h2).symm
        have hikp : i = kp := by
          dsimp [kp]; by_cases hi_end : i + 1 = C.length
          · rw [hi_end, Nat.mod_self] at hi1; subst hi1; simp; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hi1; subst hi1; simp
        subst hikp; right; simp only [e₂, hkp_succ]
    · rintro (rfl | rfl)
      · refine ⟨⟨k, hk, ?_⟩, Sym2.mem_mk_left _ _⟩; simp only [e₁, hkn_mod]
      · refine ⟨⟨kp, hkp, ?_⟩, Sym2.mem_mk_right _ _⟩; simp only [e₂, hkp_succ]
  rw [hset, Set.ncard_pair hne]

/-- **Claim 8, lower bound (`\label{lattice-components}`, `main.tex:355–362`)**: the lattice
components cover all but at most `2 * D.faceExcess` vertices, hence
`n - 2F ≤ ∑ K ∈ latticeComponents G p, |V(K)|`. -/
theorem claim8_lower_card_verts [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard) :
    Nat.card V - 2 * D.faceExcess ≤ ∑ K ∈ latticeComponents G p, Nat.card K.verts := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let U : Finset V := Finset.univ.filter fun v ↦ ∀ K ∈ latticeComponents G p, v ∉ K.verts
  let Cov : Finset V := Finset.univ.filter fun v ↦ ∃ K ∈ latticeComponents G p, v ∈ K.verts
  have hcov_card : Cov.card ≤ ∑ K ∈ latticeComponents G p, Nat.card K.verts := by
    have hsub : Cov ⊆ (latticeComponents G p).biUnion fun K ↦ K.verts.toFinset := by
      intro v hv
      obtain ⟨K, hK, hvK⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨K, hK, Set.mem_toFinset.mpr hvK⟩
    calc
      Cov.card ≤ ((latticeComponents G p).biUnion fun K ↦ K.verts.toFinset).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ K ∈ latticeComponents G p, K.verts.toFinset.card := Finset.card_biUnion_le
      _ = ∑ K ∈ latticeComponents G p, Nat.card K.verts :=
        Finset.sum_congr rfl fun K _ ↦ by rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  have htot : Cov.card + U.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hdisj : Disjoint Cov U := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      obtain ⟨K, hK, hvK⟩ := (Finset.mem_filter.mp h1).2
      exact (Finset.mem_filter.mp h2).2 K hK hvK
    have hunion : Cov ∪ U = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Cov, U]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      by_cases h : ∃ K ∈ latticeComponents G p, v ∈ K.verts
      · exact Or.inl h
      · exact Or.inr (by push Not at h; exact h)
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let nonTri : Finset (List V) := D.innerFaces.filter fun C ↦ 4 ≤ C.length
  have hinc_ge2 : ∀ v ∈ U, 2 ≤ (nonTri.filter fun C ↦ v ∈ C).card := fun v hvU ↦ by
    have hv_not3 : ∀ C ∈ D.innerFaces, v ∈ C → 4 ≤ C.length := fun C hC hvC ↦ by
      have h3 := D.three_le_length_innerFace hC
      by_contra hlt4
      have hlen3 : C.length = 3 := by omega
      obtain ⟨K, hK, hle⟩ := exists_mem_latticeComponents_of_mem_innerFaces_three D hC hlen3
      have hvK : v ∈ K.verts := hle.1 (by rw [cycleSubgraph_verts]; exact hvC)
      exact (Finset.mem_filter.mp hvU).2 K hK hvK
    have hfilt_eq : nonTri.filter (fun C ↦ v ∈ C) = D.innerFaces.filter (fun C ↦ v ∈ C) := by
      ext C; simp only [Finset.mem_filter, nonTri]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hv_not3 C h.1 h.2⟩, h.2⟩⟩
    rw [hfilt_eq]
    have hd := hdeg v
    by_cases hvOut : v ∈ D.outerCycle
    · have hcard := D.card_innerFaces_filter_mem_of_mem_outerCycle hvOut
      omega
    · have hcard := D.card_innerFaces_filter_mem_of_notMem_outerCycle hvOut
      omega
  have hdouble : 2 * U.card ≤ ∑ C ∈ nonTri, C.length := by
    have h1 : 2 * U.card = ∑ _v ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ _v ∈ U, 2 ≤ ∑ v ∈ U, (nonTri.filter fun C ↦ v ∈ C).card :=
      Finset.sum_le_sum hinc_ge2
    have hswap : ∑ v ∈ U, (nonTri.filter fun C ↦ v ∈ C).card =
        ∑ C ∈ nonTri, (U.filter fun v ↦ v ∈ C).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have h3 : ∑ C ∈ nonTri, (U.filter fun v ↦ v ∈ C).card ≤ ∑ C ∈ nonTri, C.length := by
      refine Finset.sum_le_sum fun C hC ↦ ?_
      have hsub : U.filter (fun v ↦ v ∈ C) ⊆ C.toFinset := fun v hv ↦
        List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      exact (Finset.card_le_card hsub).trans
        (List.toFinset_card_of_nodup (D.inner_isSimpleCycle C (Finset.mem_filter.mp hC).1).1).le
    omega
  have hlen_le : ∑ C ∈ nonTri, C.length ≤ 4 * D.faceExcess := by
    rw [MatchstickFaceDecomp.faceExcess_def]
    have hsum_split : ∑ C ∈ nonTri, 4 * (C.length - 3) ≤
        ∑ C ∈ D.innerFaces, 4 * (C.length - 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
    have hsum_le : ∑ C ∈ nonTri, C.length ≤ ∑ C ∈ nonTri, 4 * (C.length - 3) :=
      Finset.sum_le_sum fun C hC ↦ by have := (Finset.mem_filter.mp hC).2; omega
    simp only [← Finset.mul_sum] at hsum_split hsum_le
    exact hsum_le.trans hsum_split
  omega

/-- **Claim 8, upper bound (`\label{lattice-components}`, `main.tex:363–371`)**: no vertex belongs
to too many lattice components without nearby non-triangular inner faces, hence
`∑ K ∈ latticeComponents G p, |V(K)| ≤ n + 4F`. -/
theorem claim8_upper_card_verts [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p) :
    ∑ K ∈ latticeComponents G p, Nat.card K.verts ≤ Nat.card V + 4 * D.faceExcess := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let L := latticeComponents G p
  let nonTri : Finset (List V) := D.innerFaces.filter fun C ↦ 4 ≤ C.length
  have hsum_swap : ∑ K ∈ L, Nat.card K.verts =
      ∑ v : V, (L.filter fun K ↦ v ∈ K.verts).card := by
    have h1 : ∑ K ∈ L, Nat.card K.verts = ∑ K ∈ L, (Finset.univ.filter fun v ↦ v ∈ K.verts).card :=
      Finset.sum_congr rfl fun K _ ↦ by
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
        congr 1; ext v; simp
    rw [h1]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hv_bound : ∀ v : V, (L.filter fun K ↦ v ∈ K.verts).card - 1 ≤
      (nonTri.filter fun C ↦ v ∈ C).card := by
    intro v
    set Lv : Finset G.Subgraph := L.filter fun K ↦ v ∈ K.verts
    by_cases hLv_empty : Lv.card = 0
    · rw [hLv_empty]; simp
    have hLv_pos : 0 < Lv.card := Nat.pos_of_ne_zero hLv_empty
    let Ev := {e : Sym2 V // e ∈ G.edgeSet ∧ v ∈ e}
    let Fv : SimpleGraph Ev :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ C ∈ D.innerFaces, v ∈ C ∧
          x.1 ∈ ChenYuPlanar.cycleEdgeSet C ∧ y.1 ∈ ChenYuPlanar.cycleEdgeSet C
        symm := ⟨fun _ _ ⟨hne, C, hC, hvC, hx, hy⟩ ↦ ⟨hne.symm, C, hC, hvC, hy, hx⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    let Tv : SimpleGraph Ev :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ C ∈ D.innerFaces, C.length = 3 ∧ v ∈ C ∧
          x.1 ∈ ChenYuPlanar.cycleEdgeSet C ∧ y.1 ∈ ChenYuPlanar.cycleEdgeSet C
        symm := ⟨fun _ _ ⟨hne, C, hC, h3, hvC, hx, hy⟩ ↦ ⟨hne.symm, C, hC, h3, hvC, hy, hx⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hTF : Tv ≤ Fv := fun _ _ ⟨hne, C, hC, _, hvC, hx, hy⟩ ↦ ⟨hne, C, hC, hvC, hx, hy⟩
    have hK_edge : ∀ K ∈ Lv, ∃ x : Ev, x.1 ∈ K.edgeSet := by
      intro K hK
      have hKL : IsLatticeComponent G p K :=
        mem_latticeComponents_iff.mp (Finset.mem_filter.mp hK).1
      have hvK : v ∈ K.verts := (Finset.mem_filter.mp hK).2
      have h3 := hKL.three_le_natCard_verts
      have hgt1 : 1 < Nat.card K.verts := by omega
      let _ : Fintype K.verts := Fintype.ofFinite K.verts
      have hgt1' : 1 < Fintype.card K.verts := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨w, hw_ne⟩ := Fintype.exists_ne_of_one_lt_card hgt1' ⟨v, hvK⟩
      obtain ⟨q⟩ := (hKL.isVertexConnected_two.connected (by decide)).preconnected ⟨v, hvK⟩ w
      cases q with
      | nil => exact (hw_ne rfl).elim
      | @cons _ u _ hadj _ =>
        refine ⟨⟨s(v, u.1), G.mem_edgeSet.mpr (K.adj_sub hadj), Sym2.mem_mk_left _ _⟩, ?_⟩
        exact Subgraph.mem_edgeSet.mpr hadj
    choose edgeOf hedgeOf using hK_edge
    have hFv_conn : Fv.Connected := by
      obtain ⟨K₀, hK₀⟩ := Finset.card_pos.mp hLv_pos
      have : Nonempty Ev := ⟨edgeOf K₀ hK₀⟩
      refine ⟨fun x y ↦ ?_⟩
      have hchain := D.vertex_innerFaces_chain v x.2.1 y.2.1 x.2.2 y.2.2
      suffices h : ∀ e₂,
          Relation.ReflTransGen
            (fun f₁ f₂ ↦ ∃ C ∈ D.innerFaces, v ∈ C ∧ v ∈ f₁ ∧ v ∈ f₂ ∧
              f₁ ∈ ChenYuPlanar.cycleEdgeSet C ∧ f₂ ∈ ChenYuPlanar.cycleEdgeSet C)
            x.1 e₂ →
          ∀ (he₂G : e₂ ∈ G.edgeSet) (hve₂ : v ∈ e₂), Fv.Reachable x ⟨e₂, he₂G, hve₂⟩ by
        exact h y.1 hchain y.2.1 y.2.2
      intro e₂ hrel
      induction hrel with
      | refl => intro _ _; exact Reachable.refl x
      | @tail e₁ e₂' _ hstep ih =>
        intro he₂G hve₂
        obtain ⟨C, hC, hvC, hve₁, _, he₁C, he₂C⟩ := hstep
        have he₁G : e₁ ∈ G.edgeSet := Sym2.ind (fun _ _ h ↦ G.mem_edgeSet.mpr
          ((D.inner_isSimpleCycle C hC).adj_of_mem_cycleEdgeSet h)) e₁ he₁C
        have hih := ih he₁G hve₁
        by_cases heq : e₁ = e₂'
        · have hx_eq : (⟨e₁, he₁G, hve₁⟩ : Ev) = ⟨e₂', he₂G, hve₂⟩ := Subtype.ext heq
          exact hx_eq ▸ hih
        · have hadj : Fv.Adj ⟨e₁, he₁G, hve₁⟩ ⟨e₂', he₂G, hve₂⟩ :=
            ⟨fun h ↦ heq (congrArg Subtype.val h), C, hC, hvC, he₁C, he₂C⟩
          exact hih.trans hadj.reachable
    have hTv_pres : ∀ {K : G.Subgraph} (hK : K ∈ Lv) {x y : Ev},
        x.1 ∈ K.edgeSet → Tv.Reachable x y → y.1 ∈ K.edgeSet := by
      intro K hK x y hxK hxy
      obtain ⟨p⟩ := hxy
      induction p with
      | nil => exact hxK
      | @cons a b c hab _ ih =>
        apply ih
        obtain ⟨_, C, hC, h3, _, haC, hbC⟩ := hab
        obtain ⟨KC, hKC, hleC⟩ := exists_mem_latticeComponents_of_mem_innerFaces_three D hC h3
        have haKC : a.1 ∈ KC.edgeSet :=
          Sym2.ind (fun _ _ h ↦ hleC.2 ((cycleSubgraph_adj G C).mpr
            ⟨(D.inner_isSimpleCycle C hC).adj_of_mem_cycleEdgeSet h, h⟩)) a.1 haC
        have hbKC : b.1 ∈ KC.edgeSet :=
          Sym2.ind (fun _ _ h ↦ hleC.2 ((cycleSubgraph_adj G C).mpr
            ⟨(D.inner_isSimpleCycle C hC).adj_of_mem_cycleEdgeSet h, h⟩)) b.1 hbC
        have hK_eq : K = KC := by
          by_contra hne
          exact Set.disjoint_left.mp
            (IsLatticeComponent.edgeSet_disjoint D.matchstick
              (mem_latticeComponents_iff.mp (Finset.mem_filter.mp hK).1)
              (mem_latticeComponents_iff.mp hKC) hne)
            hxK haKC
        exact hK_eq ▸ hbKC
    have hcomp_inj : ∀ (K₁) (hK₁ : K₁ ∈ Lv) (K₂) (hK₂ : K₂ ∈ Lv),
        Tv.connectedComponentMk (edgeOf K₁ hK₁) =
          Tv.connectedComponentMk (edgeOf K₂ hK₂) → K₁ = K₂ := by
      intro K₁ hK₁ K₂ hK₂ heq
      have hreach : Tv.Reachable (edgeOf K₁ hK₁) (edgeOf K₂ hK₂) :=
        ConnectedComponent.exact heq
      have hmem₂ : (edgeOf K₂ hK₂).1 ∈ K₁.edgeSet := hTv_pres hK₁ (hedgeOf K₁ hK₁) hreach
      by_contra hne
      exact Set.disjoint_left.mp
        (IsLatticeComponent.edgeSet_disjoint D.matchstick
          (mem_latticeComponents_iff.mp (Finset.mem_filter.mp hK₁).1)
          (mem_latticeComponents_iff.mp (Finset.mem_filter.mp hK₂).1) hne)
        hmem₂ (hedgeOf K₂ hK₂)
    have hLv_le_comp : Lv.card ≤ Nat.card Tv.ConnectedComponent := by
      let f : ↥(Lv : Set G.Subgraph) → Tv.ConnectedComponent := fun K ↦
        Tv.connectedComponentMk (edgeOf K.1 K.2)
      have hinj : Function.Injective f := fun K₁ K₂ heq ↦
        Subtype.ext (hcomp_inj K₁.1 K₁.2 K₂.1 K₂.2 heq)
      have hle := Nat.card_le_card_of_injective f hinj
      simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hle
    have hsdiff_le : (Fv.edgeSet \ Tv.edgeSet).ncard ≤ (nonTri.filter fun C ↦ v ∈ C).card := by
      have hexC : ∀ e ∈ Fv.edgeSet \ Tv.edgeSet, ∃ C ∈ nonTri.filter (fun C ↦ v ∈ C),
          ∃ x y : Ev, x ≠ y ∧ e = s(x, y) ∧
            x.1 ∈ ChenYuPlanar.cycleEdgeSet C ∧ y.1 ∈ ChenYuPlanar.cycleEdgeSet C := by
        rintro e ⟨heF, henotT⟩
        refine Sym2.ind (fun x y hxF hxT ↦ ?_) e heF henotT
        rw [mem_edgeSet] at hxF hxT
        obtain ⟨hne, C, hC, hvC, hxC, hyC⟩ := hxF
        have h3 := D.three_le_length_innerFace hC
        have hne3 : C.length ≠ 3 := fun h3' ↦ hxT ⟨hne, C, hC, h3', hvC, hxC, hyC⟩
        exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC, by omega⟩, hvC⟩,
          x, y, hne, rfl, hxC, hyC⟩
      let faceOf : Sym2 Ev → List V := fun e ↦
        if h : e ∈ Fv.edgeSet \ Tv.edgeSet then Classical.choose (hexC e h) else []
      have hmaps : ∀ e ∈ Fv.edgeSet \ Tv.edgeSet,
          faceOf e ∈ (nonTri.filter (fun C ↦ v ∈ C) : Set (List V)) :=
        fun e he ↦ by
          dsimp [faceOf]; rw [dite_eq_left he]
          exact Finset.mem_coe.mpr (Classical.choose_spec (hexC e he)).1
      have hinjOn : Set.InjOn faceOf (Fv.edgeSet \ Tv.edgeSet) := by
        intro e₁ he₁ e₂ he₂ heq
        dsimp [faceOf] at heq
        rw [dite_eq_left he₁, dite_eq_left he₂] at heq
        set C := Classical.choose (hexC e₁ he₁)
        obtain ⟨hC₁, x₁, y₁, hne₁, he₁_eq, hx₁, hy₁⟩ := Classical.choose_spec (hexC e₁ he₁)
        obtain ⟨hC₂, x₂, y₂, hne₂, he₂_eq, hx₂, hy₂⟩ := Classical.choose_spec (hexC e₂ he₂)
        rw [← heq] at hx₂ hy₂
        have hC_in : C ∈ D.innerFaces := (Finset.mem_filter.mp (Finset.mem_filter.mp hC₁).1).1
        have hvC : v ∈ C := (Finset.mem_filter.mp hC₁).2
        have hncard2 : ({f ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ f} : Set (Sym2 V)).ncard = 2 :=
          ncard_cycleEdgeSet_incident_mem' (D.inner_isSimpleCycle C hC_in) hvC
        have hfin : ({f ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ f} : Set (Sym2 V)).Finite :=
          Set.toFinite _
        have hne₁' : x₁.1 ≠ y₁.1 := fun h ↦ hne₁ (Subtype.ext h)
        have hne₂' : x₂.1 ≠ y₂.1 := fun h ↦ hne₂ (Subtype.ext h)
        have hsub₁ : ({x₁.1, y₁.1} : Set (Sym2 V)) ⊆ {f ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ f} := by
          rintro f (rfl | rfl) <;> [exact ⟨hx₁, x₁.2.2⟩; exact ⟨hy₁, y₁.2.2⟩]
        have hsub₂ : ({x₂.1, y₂.1} : Set (Sym2 V)) ⊆ {f ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ f} := by
          rintro f (rfl | rfl) <;> [exact ⟨hx₂, x₂.2.2⟩; exact ⟨hy₂, y₂.2.2⟩]
        have heq₁ : ({x₁.1, y₁.1} : Set (Sym2 V)) = {f ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ f} :=
          Set.eq_of_subset_of_ncard_le hsub₁ (by rw [hncard2, Set.ncard_pair hne₁']) hfin
        have heq₂ : ({x₂.1, y₂.1} : Set (Sym2 V)) = {f ∈ ChenYuPlanar.cycleEdgeSet C | v ∈ f} :=
          Set.eq_of_subset_of_ncard_le hsub₂ (by rw [hncard2, Set.ncard_pair hne₂']) hfin
        have hpair : ({x₁.1, y₁.1} : Set (Sym2 V)) = {x₂.1, y₂.1} := heq₁.trans heq₂.symm
        have hx₁_mem : x₁.1 ∈ ({x₂.1, y₂.1} : Set (Sym2 V)) := hpair ▸ Set.mem_insert _ _
        have hy₁_mem : y₁.1 ∈ ({x₂.1, y₂.1} : Set (Sym2 V)) :=
          hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
        rcases hx₁_mem with hx12 | hx1y
        · rcases hy₁_mem with hy1x | hy12
          · exact absurd (hx12.trans hy1x.symm) hne₁'
          · rw [he₁_eq, he₂_eq, Subtype.ext hx12, Subtype.ext hy12]
        · rcases hy₁_mem with hy1x | hy12
          · rw [he₁_eq, he₂_eq, Subtype.ext hx1y, Subtype.ext hy1x, Sym2.eq_swap]
          · exact absurd (hx1y.trans hy12.symm) hne₁'
      have hcard_le := Set.ncard_le_ncard_of_injOn faceOf hmaps hinjOn (Set.toFinite _)
      simpa only [Set.ncard_coe_finset] using hcard_le
    have hconn_comp := natCard_connectedComponent_le_add_one_of_edge_sdiff hTF hFv_conn
    omega
  have hsum_deg : ∑ v : V, (L.filter fun K ↦ v ∈ K.verts).card ≤
      Nat.card V + ∑ v : V, (nonTri.filter fun C ↦ v ∈ C).card := by
    have hstep : ∑ v : V, (L.filter fun K ↦ v ∈ K.verts).card ≤
        ∑ v : V, (1 + (nonTri.filter fun C ↦ v ∈ C).card) :=
      Finset.sum_le_sum fun v _ ↦ by have := hv_bound v; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at hstep
    exact hstep
  have hswap_nonTri : ∑ v : V, (nonTri.filter fun C ↦ v ∈ C).card =
      ∑ C ∈ nonTri, (Finset.univ.filter fun v : V ↦ v ∈ C).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hface_len : ∑ C ∈ nonTri, (Finset.univ.filter fun v : V ↦ v ∈ C).card ≤
      4 * D.faceExcess := by
    have h1 : ∑ C ∈ nonTri, (Finset.univ.filter fun v : V ↦ v ∈ C).card ≤
        ∑ C ∈ nonTri, C.length := Finset.sum_le_sum fun C hC ↦ by
      have hsub : Finset.univ.filter (fun v : V ↦ v ∈ C) ⊆ C.toFinset := fun v hv ↦
        List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      exact (Finset.card_le_card hsub).trans
        (List.toFinset_card_of_nodup (D.inner_isSimpleCycle C (Finset.mem_filter.mp hC).1).1).le
    have h2 : ∑ C ∈ nonTri, C.length ≤ ∑ C ∈ nonTri, 4 * (C.length - 3) :=
      Finset.sum_le_sum fun C hC ↦ by have := (Finset.mem_filter.mp hC).2; omega
    have h3 : ∑ C ∈ nonTri, 4 * (C.length - 3) ≤ 4 * D.faceExcess := by
      rw [← Finset.mul_sum, MatchstickFaceDecomp.faceExcess_def]
      exact Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _)
    exact h1.trans (h2.trans h3)
  linarith only [hsum_swap, hsum_deg, hswap_nonTri, hface_len]

end ClaimEight

/-! ### 4. Claim 9: the largest lattice component has size `> 3n / 4` -/

section ClaimNine

universe u

variable {V : Type u}

/-- **Claim 9 (`\label{n1bound}`, `main.tex:376–424`)**: under Claims 1–8, there exists a
maximum-size lattice component `K₁ ∈ latticeComponents G p` having strictly more than `3n / 4`
vertices. -/
theorem claim9_exists_largest_latticeComponent [Finite V] {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (D : MatchstickFaceDecomp G p)
    (h2 : G.IsVertexConnected 2) (hn : 4 < Nat.card V)
    (hmax : ∀ G' : SimpleGraph V, IsMatchstickGraph G' → G'.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hgt : 3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3) <
      (G.edgeSet.ncard : ℝ))
    (hIH : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      Nat.card W < Nat.card V → IsMatchstickGraph H →
      (Nat.card H.edgeSet : ℝ) ≤
        3 * (Nat.card W : ℝ) - Real.sqrt (12 * (Nat.card W : ℝ) - 3))
    (hdeg : ∀ v : V, 3 ≤ (G.neighborSet v).ncard) :
    ∃ K₁ ∈ latticeComponents G p,
      (∀ K ∈ latticeComponents G p, Nat.card K.verts ≤ Nat.card K₁.verts) ∧
        3 * (Nat.card V : ℝ) / 4 < (Nat.card K₁.verts : ℝ) := by
  classical
  have h6 := claim6_card_ge_147_and_faceExcess_lt D h2 hn hmax hgt hIH
  obtain ⟨hn147, _, hF_ub⟩ := h6
  have h8_lo := claim8_lower_card_verts D hdeg
  have h8_hi := claim8_upper_card_verts D
  let L := latticeComponents G p
  set k : ℕ := L.card
  let e : ↥(L : Set G.Subgraph) ≃ Fin k := Fintype.equivFinOfCardEq (by simp [L, k])
  let Kof : Fin k → G.Subgraph := fun i ↦ (e.symm i).1
  let hKof : ∀ i : Fin k, IsLatticeComponent G p (Kof i) := fun i ↦
    mem_latticeComponents_iff.mp (e.symm i).2
  let DK : ∀ i : Fin k, MatchstickFaceDecomp (Kof i).coe (p ∘ Subtype.val) := fun i ↦
    (D.matchstick.subgraph (Kof i)).faceDecomp (hKof i).isVertexConnected_two
  let sz : Fin k → ℕ := fun i ↦ Nat.card (Kof i).verts
  have hsum_sz : ∑ i : Fin k, sz i = ∑ K ∈ L, Nat.card K.verts := by
    rw [← L.sum_coe_sort (fun K ↦ Nat.card K.verts)]
    exact Equiv.sum_comp e.symm (fun K : ↥(L : Set G.Subgraph) ↦ Nat.card K.1.verts)
  let nonTri : Finset (List V) := D.innerFaces.filter fun C ↦ 4 ≤ C.length
  let outerE : Fin k → Set (Sym2 V) := fun i ↦
    Sym2.map Subtype.val '' ChenYuPlanar.cycleEdgeSet (DK i).outerCycle
  have houter_ncard : ∀ i : Fin k, (outerE i).ncard = (DK i).outerLength := fun i ↦ by
    have hinj : Function.Injective (Sym2.map (Subtype.val : (Kof i).verts → V)) :=
      Sym2.map.injective Subtype.val_injective
    rw [Set.ncard_image_of_injective _ hinj, MatchstickFaceDecomp.outerLength_def]
    let C := (DK i).outerCycle
    have hC := (DK i).outer_isOuterCycle.cycle
    let f : Fin C.length → Sym2 (Kof i).verts := fun j ↦
      s(C[j.1], C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos))
    have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
      have hn3 : 3 ≤ C.length := hC.2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
      · exfalso
        have ha : j₁.1 = (j₂.1 + 1) % C.length := (List.Nodup.getElem_inj_iff hC.1).mp h1
        have hb : (j₁.1 + 1) % C.length = j₂.1 := (List.Nodup.getElem_inj_iff hC.1).mp h2
        by_cases h1lt : j₁.1 + 1 < C.length <;> by_cases h2lt : j₂.1 + 1 < C.length
        · rw [Nat.mod_eq_of_lt h1lt] at hb; rw [Nat.mod_eq_of_lt h2lt] at ha; omega
        · have hj2 : j₂.1 + 1 = C.length := by have := j₂.2; omega
          rw [Nat.mod_eq_of_lt h1lt] at hb; rw [hj2, Nat.mod_self] at ha; omega
        · have hj1 : j₁.1 + 1 = C.length := by have := j₁.2; omega
          rw [hj1, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt h2lt] at ha; omega
        · have hj1 : j₁.1 + 1 = C.length := by have := j₁.2; omega
          have hj2 : j₂.1 + 1 = C.length := by have := j₂.2; omega
          rw [hj2, Nat.mod_self] at ha; omega
    have hrange : Set.range f = ChenYuPlanar.cycleEdgeSet C := by
      ext e; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj.symm⟩, fun ⟨j, hj, he⟩ ↦ ⟨⟨j, hj⟩, he.symm⟩⟩
    rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]
  have houter_subK : ∀ i : Fin k, outerE i ⊆ (Kof i).edgeSet := by
    intro i _ h
    obtain ⟨eH, heH, rfl⟩ := h
    refine Sym2.ind (fun u v heH ↦ ?_) eH heH
    have hadj := ((DK i).outer_isOuterCycle.cycle).adj_of_mem_cycleEdgeSet heH
    exact Subgraph.mem_edgeSet.mpr hadj
  have houter_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint outerE := by
    intro i _ j _ hij
    have hKne : Kof i ≠ Kof j := fun heq ↦ hij (e.symm.injective (Subtype.ext heq))
    exact (IsLatticeComponent.edgeSet_disjoint D.matchstick (hKof i) (hKof j) hKne).mono
      (houter_subK i) (houter_subK j)
  have houter_cov : (⋃ i : Fin k, outerE i) ⊆
      ChenYuPlanar.cycleEdgeSet D.outerCycle ∪
        ⋃ Γ ∈ nonTri, ChenYuPlanar.cycleEdgeSet Γ := by
    intro edge hedge
    rw [Set.mem_iUnion] at hedge
    obtain ⟨i, hi⟩ := hedge
    by_cases hOut : edge ∈ ChenYuPlanar.cycleEdgeSet D.outerCycle
    · exact Or.inl hOut
    · right
      obtain ⟨Γ, hΓ, heΓ, hnotle⟩ :=
        exists_outside_innerFace_of_mem_subgraph_outerCycle D (DK i) hi hOut
      refine Set.mem_iUnion₂.mpr ⟨Γ, Finset.mem_filter.mpr ⟨hΓ, ?_⟩, heΓ⟩
      have h3 := D.three_le_length_innerFace hΓ
      by_contra hlt4
      have hlen3 : Γ.length = 3 := by omega
      obtain ⟨KΓ, hKΓ, hleΓ⟩ := exists_mem_latticeComponents_of_mem_innerFaces_three D hΓ hlen3
      have heKΓ : edge ∈ KΓ.edgeSet := Sym2.ind (fun _ _ h ↦ hleΓ.2 ((cycleSubgraph_adj G Γ).mpr
        ⟨(D.inner_isSimpleCycle Γ hΓ).adj_of_mem_cycleEdgeSet h, h⟩)) edge heΓ
      have hK_eq : KΓ = Kof i := by
        by_contra hne
        exact Set.disjoint_left.mp
          (IsLatticeComponent.edgeSet_disjoint D.matchstick
            (mem_latticeComponents_iff.mp hKΓ) (hKof i) hne)
          heKΓ (houter_subK i hi)
      exact hnotle (hK_eq ▸ hleΓ)
  have hsum_outer_eq : ∑ i : Fin k, (DK i).outerLength = (⋃ i : Fin k, outerE i).ncard := by
    have hsum_set : ∀ t : Finset (Fin k),
        (⋃ i ∈ t, outerE i).ncard = ∑ i ∈ t, (outerE i).ncard := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        have hbi : (⋃ j ∈ insert i t, outerE j) = outerE i ∪ ⋃ j ∈ t, outerE j := by
          ext x; simp
        have hdj : Disjoint (outerE i) (⋃ j ∈ t, outerE j) := by
          refine Set.disjoint_left.mpr fun x hxi hxt ↦ ?_
          simp only [Set.mem_iUnion, exists_prop] at hxt
          obtain ⟨j, hj, hxj⟩ := hxt
          have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
          exact Set.disjoint_left.mp (houter_disj (by simp) (by simp) hij) hxi hxj
        rw [hbi, Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _),
          Finset.sum_insert hi, ih]
    have hEq : (⋃ i : Fin k, outerE i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), outerE i := by
      ext x; simp
    rw [hEq, hsum_set Finset.univ]
    exact Finset.sum_congr rfl fun i _ ↦ (houter_ncard i).symm
  have hcov_ncard : (⋃ i : Fin k, outerE i).ncard ≤ D.outerLength + 4 * D.faceExcess := by
    have hle1 : (⋃ i : Fin k, outerE i).ncard ≤
        (ChenYuPlanar.cycleEdgeSet D.outerCycle ∪
          ⋃ Γ ∈ nonTri, ChenYuPlanar.cycleEdgeSet Γ).ncard :=
      Set.ncard_le_ncard houter_cov (Set.toFinite _)
    have hle2 : (ChenYuPlanar.cycleEdgeSet D.outerCycle ∪
          ⋃ Γ ∈ nonTri, ChenYuPlanar.cycleEdgeSet Γ).ncard ≤
        (ChenYuPlanar.cycleEdgeSet D.outerCycle).ncard +
          (⋃ Γ ∈ nonTri, ChenYuPlanar.cycleEdgeSet Γ).ncard :=
      Set.ncard_union_le _ _
    have hcyc_out : (ChenYuPlanar.cycleEdgeSet D.outerCycle).ncard = D.outerLength := by
      rw [MatchstickFaceDecomp.outerLength_def]
      let C := D.outerCycle
      have hC := D.outer_isOuterCycle.cycle
      let f : Fin C.length → Sym2 V := fun j ↦
        s(C[j.1], C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hC.length_pos))
      have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
        have hn3 : 3 ≤ C.length := hC.2.1
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp h1)
        · exfalso
          have ha : j₁.1 = (j₂.1 + 1) % C.length := (List.Nodup.getElem_inj_iff hC.1).mp h1
          have hb : (j₁.1 + 1) % C.length = j₂.1 := (List.Nodup.getElem_inj_iff hC.1).mp h2
          by_cases h1lt : j₁.1 + 1 < C.length <;> by_cases h2lt : j₂.1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt h1lt] at hb; rw [Nat.mod_eq_of_lt h2lt] at ha; omega
          · have hj2 : j₂.1 + 1 = C.length := by have := j₂.2; omega
            rw [Nat.mod_eq_of_lt h1lt] at hb; rw [hj2, Nat.mod_self] at ha; omega
          · have hj1 : j₁.1 + 1 = C.length := by have := j₁.2; omega
            rw [hj1, Nat.mod_self] at hb; rw [Nat.mod_eq_of_lt h2lt] at ha; omega
          · have hj1 : j₁.1 + 1 = C.length := by have := j₁.2; omega
            have hj2 : j₂.1 + 1 = C.length := by have := j₂.2; omega
            rw [hj2, Nat.mod_self] at ha; omega
      have hrange : Set.range f = ChenYuPlanar.cycleEdgeSet C := by
        ext e; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj.symm⟩, fun ⟨j, hj, he⟩ ↦ ⟨⟨j, hj⟩, he.symm⟩⟩
      rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]
    have hbi_le : (⋃ Γ ∈ nonTri, ChenYuPlanar.cycleEdgeSet Γ).ncard ≤ 4 * D.faceExcess := by
      have hsum := Finset.set_ncard_biUnion_le nonTri ChenYuPlanar.cycleEdgeSet
      have hsum_ncard : ∑ Γ ∈ nonTri, (ChenYuPlanar.cycleEdgeSet Γ).ncard ≤
          ∑ Γ ∈ nonTri, Γ.length := Finset.sum_le_sum fun Γ hΓ ↦ by
        have hΓ_in := (Finset.mem_filter.mp hΓ).1
        have hC := D.inner_isSimpleCycle Γ hΓ_in
        let f : Fin Γ.length → Sym2 V := fun j ↦
          s(Γ[j.1], Γ[(j.1 + 1) % Γ.length]'(Nat.mod_lt _ hC.length_pos))
        have hrange : Set.range f = ChenYuPlanar.cycleEdgeSet Γ := by
          ext e; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj.symm⟩, fun ⟨j, hj, he⟩ ↦ ⟨⟨j, hj⟩, he.symm⟩⟩
        rw [← hrange, ← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite _)).trans_eq (by rw [Set.ncard_univ, Nat.card_fin])
      have hsum_len : ∑ Γ ∈ nonTri, Γ.length ≤ 4 * D.faceExcess := by
        have h1 : ∑ Γ ∈ nonTri, Γ.length ≤ ∑ Γ ∈ nonTri, 4 * (Γ.length - 3) :=
          Finset.sum_le_sum fun Γ hΓ ↦ by have := (Finset.mem_filter.mp hΓ).2; omega
        have h2 : ∑ Γ ∈ nonTri, 4 * (Γ.length - 3) ≤ 4 * D.faceExcess := by
          rw [← Finset.mul_sum, MatchstickFaceDecomp.faceExcess_def]
          exact Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _)
        exact h1.trans h2
      linarith [hsum, hsum_ncard, hsum_len]
    omega
  have hphi_ub : (∑ i : Fin k, matchstickPhi (sz i : ℝ)) <
      (14 / 11) * Real.sqrt (12 * (Nat.card V : ℝ) - 3) - 6 := by
    have hsum7 : ∑ i : Fin k, matchstickPhi (sz i : ℝ) ≤
        ∑ i : Fin k, ((DK i).outerLength : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ claim7_matchstickPhi_le_outerLength (hKof i) (DK i)
    have hsum_cast : ∑ i : Fin k, ((DK i).outerLength : ℝ) ≤
        (D.outerLength : ℝ) + 4 * (D.faceExcess : ℝ) := by
      have hnat : ∑ i : Fin k, (DK i).outerLength ≤ D.outerLength + 4 * D.faceExcess := by
        linarith only [hsum_outer_eq, hcov_ncard]
      exact_mod_cast hnat
    have hb_lt := claim3_outerLength_lt D hgt
    rw [matchstickPhi_eq] at hb_lt
    linarith only [hsum7, hsum_cast, hb_lt, hF_ub]
  obtain ⟨i₀, hi₀⟩ := exists_gt_three_quarters_of_claim9 hn147 hF_ub
    (fun i ↦ (hKof i).three_le_natCard_verts) (hsum_sz ▸ h8_lo) (hsum_sz ▸ h8_hi) hphi_ub
  have hL_ne : L.Nonempty := ⟨Kof i₀, mem_latticeComponents_iff.mpr (hKof i₀)⟩
  obtain ⟨K₁, hK₁, hK₁_max⟩ := L.exists_max_image (fun K ↦ Nat.card K.verts) hL_ne
  refine ⟨K₁, hK₁, hK₁_max, ?_⟩
  have hle_real : (sz i₀ : ℝ) ≤ (Nat.card K₁.verts : ℝ) := by
    exact_mod_cast hK₁_max (Kof i₀) (mem_latticeComponents_iff.mpr (hKof i₀))
  linarith

end ClaimNine

end Papers.arxiv_2209_09800
