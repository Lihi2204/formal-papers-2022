module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Wang, Zuozheng Zhang, Yuanqiu Huang,
   "The generalized 3-connectivity of burnt pancake graphs and godan graphs", arXiv:2211.05619
   (arXiv:2211.05619v1), https://arxiv.org/abs/2211.05619. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Preliminary Connectivity Bridges, Indexed Fans, and Subtree Gluing

Graph-theoretic preliminary bridges from Section 2 of Wang–Zhang–Huang (`arXiv:2211.05619`) and
reusable induced-walk lifting and subtree-gluing constructions for generalized $3$-connectivity,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Degree and regularity upper bounds**: `vertexConnectivity_le_degree` and
   `genConnectivity_three_le_sub_one_of_isRegularOfDegree` (`\label{lemupperK}`).
2. **Indexed Menger and fan bridges**: `exists_internallyDisjoint_xy_paths` (`\label{lemxypath}`),
   `exists_fan_indexed` (`\label{lemKfan}`, allowing $x \in \mathrm{range}(u)$),
   `exists_disjoint_XY_paths`, and `exists_disjoint_XY_paths_indexed` (`\label{lemXYpaths}`).
3. **Induced-subgraph lifting**: `exists_isSubtree_in_set`, `map_walk_induce`,
   `exists_internallyDisjoint_xy_paths_in`, `exists_fan_indexed_in`, and
   `exists_disjoint_XY_paths_indexed_in`.
4. **Subtree gluing for generalized $3$-connectivity** (`\label{lemBPn4}`, `\label{thmBPn}`,
   `\label{thmEAn}`): `attach_three_leaves_isSubtree`, `attach_three_paths_isSubtree`,
   `choose_first_neighbor_of_isPath`, `exists_trees_of_subset_plus_one`,
   `exists_trees_of_same_cluster_plus_one`, `localGenConnectivity_of_same_cluster_plus_one`,
   `exists_trees_of_two_clusters`, `exists_trees_of_two_clusters_of_isVertexConnected`,
   `exists_trees_of_three_clusters`, and `exists_trees_of_three_clusters_of_isVertexConnected`.
-/

public section

namespace Papers.arxiv_2211_05619

open SimpleGraph Finset

/-! ### 1. Connectivity Upper Bounds by Degree -/

section DegreeBounds

variable {V : Type*}

/-- In any finite simple graph `G`, `G.vertexConnectivity ≤ G.degree v` for every vertex `v`. -/
theorem vertexConnectivity_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) : G.vertexConnectivity ≤ G.degree v := by
  classical
  have : Nonempty V := ⟨v⟩
  rw [← not_lt]; intro hlt
  have hle : ((G.degree v + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt hlt
  have hconn : G.IsVertexConnected ((G.degree v + 1 : ℕ) : ℕ∞) :=
    (G.isVertexConnected_iff_le_vertexConnectivity (G.degree v + 1)).mpr hle
  by_cases hex : ∃ w : V, w ≠ v ∧ ¬G.Adj v w
  · obtain ⟨w, hwv, hnotadj⟩ := hex
    have hs_card : (G.neighborSet v).encard = (G.degree v : ℕ∞) :=
      (congrArg Set.encard (G.coe_neighborFinset v).symm).trans
        (by rw [Set.encard_coe_eq_coe_finsetCard, G.card_neighborFinset_eq_degree])
    have hs_lt : (G.neighborSet v).encard < ((G.degree v + 1 : ℕ) : ℕ∞) := by
      rw [hs_card]; exact_mod_cast Nat.lt_succ_self (G.degree v)
    obtain ⟨p, hp⟩ := SimpleGraph.isVertexReachable_iff_exists_walk.mp
      (hconn.isVertexReachable v w) hs_lt (by simp) (by simpa [mem_neighborSet] using hnotadj)
    cases p with
    | nil => exact hwv rfl
    | @cons _ u _ hadj q => exact hp u (List.mem_cons_of_mem v q.start_mem_support) hadj
  · push Not at hex
    have hfinset : G.neighborFinset v = Finset.univ.erase v := by
      ext w; simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
      exact ⟨fun h ↦ h.ne', hex w⟩
    have hdeg : G.degree v = Fintype.card V - 1 := by
      rw [← G.card_neighborFinset_eq_degree, hfinset, card_erase_of_mem (mem_univ v), card_univ]
    have hcard := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card, hdeg] at hcard
    have hvpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega

/-- Regular-graph form of `\label{lemupperK}`: `G.genConnectivity 3 ≤ d - 1`. -/
theorem genConnectivity_three_le_sub_one_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d)
    (hcard : 3 ≤ Fintype.card V) : G.genConnectivity 3 ≤ (d - 1 : ℕ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := G.exists_minimal_degree_vertex
  have hmin : G.minDegree = d := hu₀.trans (hreg u₀)
  obtain ⟨v₀, hv₀⟩ : (G.neighborFinset u₀).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg u₀]; exact hd
  have hbound := G.genConnectivity_three_le_minDegree_sub_one hcard
    ⟨u₀, v₀, (G.mem_neighborFinset u₀ v₀).mp hv₀,
      (hreg u₀).trans hmin.symm, (hreg v₀).trans hmin.symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hd)
  rw [hmin] at hbound; simpa using hbound

end DegreeBounds

/-! ### 2. Indexed Fan and Menger Bridges -/

section MengerAndFan

variable {V : Type*}

private lemma exists_perm_of_injective_range {ι : Type*} [Finite ι] {f g : ι → V}
    (_hf : Function.Injective f) (hg : Function.Injective g) (hsub : ∀ j, ∃ i, f i = g j) :
    ∃ σ : Equiv.Perm ι, ∀ i, g (σ i) = f i := by
  choose e he using hsub
  have he_inj : Function.Injective e := fun j₁ j₂ h ↦
    hg ((he j₁).symm.trans ((congrArg f h).trans (he j₂)))
  let τ : Equiv.Perm ι := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he_inj)
  refine ⟨τ.symm, fun i ↦ ?_⟩
  have hτ : f (τ (τ.symm i)) = g (τ.symm i) := he (τ.symm i)
  simpa using hτ.symm

/-- Menger's theorem for distinct vertices `x ≠ y` (`\label{lemxypath}`). -/
theorem exists_internallyDisjoint_xy_paths [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) {x y : V} (hxy : x ≠ y) :
    ∃ P : Fin k → G.Walk x y, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) :=
  (G.isVertexConnected_iff_forall_exists_paths (Nat.lt_of_succ_le hG.add_one_le_natCard)).mp
    hG x y hxy

private lemma exists_fan_indexed_of_notMem [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (x : V) (u : Fin k → V) (hu : Function.Injective u)
    (hx : x ∉ Set.range u) :
    ∃ P : ∀ i : Fin k, G.Walk x (u i), (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ x → v ≠ u i → v ∉ Set.range u) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).support, v ∈ (P j).support → v = x := by
  classical
  let U : Finset V := Finset.univ.image u
  have hxU : x ∉ U := by simpa [U] using hx
  have hUcard : k ≤ #U := by rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
  obtain ⟨u', P', hu'inj, hu'U, hP'path, hP'avoid, hP'disj⟩ := hG.exists_fan hxU hUcard
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective_range hu hu'inj (fun j ↦ by simpa [U] using hu'U j)
  refine ⟨fun i ↦ (P' (σ i)).copy rfl (hσ i), fun i ↦ by simpa using hP'path (σ i),
    fun i v hv _ hvu ↦ ?_, fun i j hij v hvi hvj ↦ ?_⟩
  · rw [Walk.support_copy] at hv
    have hvU : v ∉ U := hP'avoid (σ i) v hv (by rwa [hσ i])
    exact fun ⟨m, hm⟩ ↦ hvU (hm ▸ Finset.mem_image_of_mem u (Finset.mem_univ m))
  · rw [Walk.support_copy] at hvi hvj
    exact hP'disj (σ.injective.ne hij) v hvi hvj

/-- **Indexed fan lemma** (`\label{lemKfan}`), allowing `x ∈ Set.range u` via a trivial walk. -/
theorem exists_fan_indexed [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (x : V) (u : Fin k → V) (hu : Function.Injective u) :
    ∃ P : ∀ i : Fin k, G.Walk x (u i), (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ x → v ≠ u i → v ∉ Set.range u) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).support, v ∈ (P j).support → v = x := by
  classical
  by_cases hx : x ∈ Set.range u
  · obtain ⟨i₀, hi₀⟩ := hx
    let e : {i : Fin k // i ≠ i₀} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq
      (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])
    let u₁ : Fin (k - 1) → V := fun j ↦ u (e.symm j).1
    obtain ⟨P₁, hP₁path, hP₁avoid, hP₁disj⟩ := exists_fan_indexed_of_notMem
      (hG.anti (Nat.cast_le.mpr (Nat.sub_le k 1))) x u₁
      (hu.comp (Subtype.val_injective.comp e.symm.injective))
      (fun ⟨j, hj⟩ ↦ (e.symm j).2 (hu (hj.trans hi₀.symm)))
    have hu₁_eq : ∀ (i : Fin k) (hi : i ≠ i₀), u₁ (e ⟨i, hi⟩) = u i := fun _ _ ↦ by simp [u₁]
    let P : ∀ i : Fin k, G.Walk x (u i) := fun i ↦
      if hi : i = i₀ then Walk.nil.copy rfl (hi ▸ hi₀.symm)
      else (P₁ (e ⟨i, hi⟩)).copy rfl (hu₁_eq i hi)
    refine ⟨P, fun i ↦ ?_, fun i v hv hvx hvu ↦ ?_, fun i j hij v hvi hvj ↦ ?_⟩
    · dsimp only [P]; split_ifs with hi <;> [simp; simpa using hP₁path (e ⟨i, hi⟩)]
    · dsimp only [P] at hv; split_ifs at hv with hi
      · simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hv
        exact absurd hv hvx
      · rw [Walk.support_copy] at hv
        have hv_not := hP₁avoid (e ⟨i, hi⟩) v hv hvx (by rwa [hu₁_eq i hi])
        rintro ⟨m, rfl⟩
        exact if hm : m = i₀ then hvx (hm ▸ hi₀) else hv_not ⟨e ⟨m, hm⟩, hu₁_eq m hm⟩
    · dsimp only [P] at hvi hvj; split_ifs at hvi with hi
      · simpa [Walk.support_copy] using hvi
      · split_ifs at hvj with hj
        · simpa [Walk.support_copy] using hvj
        · rw [Walk.support_copy] at hvi hvj
          exact hP₁disj (fun h ↦ hij (congrArg Subtype.val (e.injective h))) v hvi hvj
  · exact exists_fan_indexed_of_notMem hG x u hu hx

/-- Set-to-set vertex-disjoint Menger bridge (`\label{lemXYpaths}`). -/
theorem exists_disjoint_XY_paths [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) {A B : Finset V} (hA : k ≤ #A) (hB : k ≤ #B) :
    ∃ (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  refine (G.forall_exists_walk_iff_exists_paths A B k).mp fun X hX ↦ ?_
  obtain ⟨a, haA, haX⟩ := Finset.exists_mem_notMem_of_card_lt_card (hX.trans_le hA)
  obtain ⟨b, hbB, hbX⟩ := Finset.exists_mem_notMem_of_card_lt_card (hX.trans_le hB)
  have hsX : ((X : Set V)).encard < (k : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX
  obtain ⟨p, hp⟩ :=
    SimpleGraph.isVertexReachable_iff_exists_walk.mp (hG.isVertexReachable a b) hsX haX hbX
  exact ⟨a, haA, b, hbB, p, hp⟩

/-- Indexed form of `\label{lemXYpaths}` matching injective `a b : Fin k → V` up to `σ`. -/
theorem exists_disjoint_XY_paths_indexed [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexConnected k) (a b : Fin k → V) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    ∃ (σ : Equiv.Perm (Fin k)) (P : ∀ i, G.Walk (a i) (b (σ i))),
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b (σ i) → v ∉ Set.range a ∧ v ∉ Set.range b) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  let A : Finset V := Finset.univ.image a; let B : Finset V := Finset.univ.image b
  obtain ⟨a', b', P', ha'A, hb'B, hP'path, hP'int, hP'disj⟩ := exists_disjoint_XY_paths hG
    (by rw [Finset.card_image_of_injective _ ha, Finset.card_fin])
    (by rw [Finset.card_image_of_injective _ hb, Finset.card_fin])
  have ha'inj : Function.Injective a' := fun j₁ j₂ h ↦ by
    by_contra hne
    exact (hP'disj hne) (P' j₁).start_mem_support (by rw [h]; exact (P' j₂).start_mem_support)
  have hb'inj : Function.Injective b' := fun j₁ j₂ h ↦ by
    by_contra hne
    exact (hP'disj hne) (P' j₁).end_mem_support (by rw [h]; exact (P' j₂).end_mem_support)
  obtain ⟨σa, hσa⟩ := exists_perm_of_injective_range ha ha'inj (fun j ↦ by simpa [A] using ha'A j)
  obtain ⟨σb, hσb⟩ := exists_perm_of_injective_range hb hb'inj (fun j ↦ by simpa [B] using hb'B j)
  let σ : Equiv.Perm (Fin k) := σb.symm * σa
  have hσb' : ∀ i, b' (σa i) = b (σ i) := fun i ↦ by simpa [σ] using hσb (σ i)
  refine ⟨σ, fun i ↦ (P' (σa i)).copy (hσa i) (hσb' i), fun i ↦ by simpa using hP'path (σa i),
    fun i v hv hva hvb ↦ ?_,
    fun i j hij ↦ by simpa [Walk.support_copy] using hP'disj (σa.injective.ne hij)⟩
  rw [Walk.support_copy] at hv
  obtain ⟨hvA, hvB⟩ := hP'int (σa i) v hv (by rwa [hσa i]) (by rwa [hσb' i])
  exact ⟨fun ⟨m, hm⟩ ↦ hvA (hm ▸ Finset.mem_image_of_mem a (Finset.mem_univ m)),
    fun ⟨m, hm⟩ ↦ hvB (hm ▸ Finset.mem_image_of_mem b (Finset.mem_univ m))⟩

end MengerAndFan

/-! ### 3. Lifting Induced Walks and Subtrees into `G` -/

section InducedLifting

variable {V : Type*}

/-- Spanning subtree inside a connected induced vertex set `A ⊇ S`. -/
theorem exists_isSubtree_in_set {G : SimpleGraph V} {A : Set V} (hconn : (G.induce A).Connected)
    {S : Set V} (hSA : S ⊆ A) :
    ∃ T : G.Subgraph, T.IsSubtree ∧ S ⊆ T.verts ∧ T.verts ⊆ A := by
  let K : G.Subgraph := (⊤ : G.Subgraph).induce A
  have hKverts : K.verts = A := by simp [K]
  let e : K.coe ≃g G.induce A :=
    { toFun := fun v ↦ ⟨v.1, by simpa [K] using v.2⟩
      invFun := fun v ↦ ⟨v.1, by simp [K, v.2]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        have huA : u.1 ∈ A := by simpa [K] using u.2
        have hvA : v.1 ∈ A := by simpa [K] using v.2
        simp [K, Subgraph.coe_adj, Subgraph.induce_adj, huA, hvA] }
  obtain ⟨T, _, hTsub, hTverts⟩ :=
    (K.connected_iff'.mpr (e.connected_iff.mpr hconn)).exists_isSubtree_le
  exact ⟨T, hTsub, by rwa [hTverts, hKverts], by rw [hTverts, hKverts]⟩

/-- Push a walk in the induced graph `G.induce A` forward into the ambient graph `G`. -/
def map_walk_induce {G : SimpleGraph V} {A : Set V} {a b : A}
    (p : (G.induce A).Walk a b) : G.Walk a.1 b.1 :=
  p.map (Embedding.induce A (G := G)).toHom

theorem map_walk_induce_def {G : SimpleGraph V} {A : Set V} {a b : A} :
    map_walk_induce (G := G) (A := A) (a := a) (b := b) =
      fun p ↦ p.map (Embedding.induce A (G := G)).toHom := by rfl

@[simp]
theorem map_walk_induce_apply {G : SimpleGraph V} {A : Set V} {a b : A}
    (p : (G.induce A).Walk a b) :
    map_walk_induce p = p.map (Embedding.induce A (G := G)).toHom := by rfl

theorem support_map_walk_induce {G : SimpleGraph V} {A : Set V} {a b : A}
    (p : (G.induce A).Walk a b) :
    (map_walk_induce p).support = p.support.map Subtype.val := by
  exact Walk.support_map (Embedding.induce A (G := G)).toHom p

theorem map_walk_induce_isPath {G : SimpleGraph V} {A : Set V} {a b : A}
    {p : (G.induce A).Walk a b} (hp : p.IsPath) : (map_walk_induce p).IsPath := by
  rw [map_walk_induce_apply]; exact hp.map (Embedding.induce A (G := G)).injective

theorem mem_support_map_walk_induce {G : SimpleGraph V} {A : Set V} {a b : A}
    {p : (G.induce A).Walk a b} {v : V} (hv : v ∈ (map_walk_induce p).support) : v ∈ A := by
  rw [support_map_walk_induce, List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv; exact u.2

theorem map_walk_induce_injective {G : SimpleGraph V} {A : Set V} {a b : A} :
    Function.Injective (map_walk_induce (G := G) (A := A) (a := a) (b := b)) := by
  rw [map_walk_induce_def]
  exact SimpleGraph.Walk.map_injective_of_injective (Embedding.induce A (G := G)).injective a b

private lemma mem_support_map_walk_induce_pair {G : SimpleGraph V} {A : Set V}
    {a₁ b₁ a₂ b₂ : A} {p₁ : (G.induce A).Walk a₁ b₁} {p₂ : (G.induce A).Walk a₂ b₂} {v : V}
    (h₁ : v ∈ (map_walk_induce p₁).support) (h₂ : v ∈ (map_walk_induce p₂).support) :
    ∃ u : A, u.1 = v ∧ u ∈ p₁.support ∧ u ∈ p₂.support := by
  rw [support_map_walk_induce, List.mem_map] at h₁ h₂
  obtain ⟨u₁, hu₁, rfl⟩ := h₁; obtain ⟨u₂, hu₂, h⟩ := h₂
  exact ⟨u₁, rfl, hu₁, Subtype.ext h ▸ hu₂⟩

/-- Induced-subgraph version of `exists_internallyDisjoint_xy_paths`. -/
theorem exists_internallyDisjoint_xy_paths_in [Finite V] {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (hA : (G.induce A).IsVertexConnected k) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ∃ P : Fin k → G.Walk x y, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ∈ A) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  obtain ⟨P₀, hP₀inj, hP₀path, hP₀disj⟩ := exists_internallyDisjoint_xy_paths hA
    (show (⟨x, hx⟩ : A) ≠ ⟨y, hy⟩ from fun h ↦ hxy (congrArg Subtype.val h))
  refine ⟨fun i ↦ map_walk_induce (P₀ i), map_walk_induce_injective.comp hP₀inj,
    fun i ↦ map_walk_induce_isPath (hP₀path i),
    fun i _ hv ↦ mem_support_map_walk_induce hv, fun i j hij ↦ ?_⟩
  dsimp only; rw [Walk.internallyDisjoint_def]; intro v hvi hvj
  obtain ⟨u, rfl, hu₁, hu₂⟩ := mem_support_map_walk_induce_pair hvi hvj
  exact (Walk.internallyDisjoint_def.mp (hP₀disj hij) u hu₁ hu₂).imp
    (congrArg Subtype.val) (congrArg Subtype.val)

/-- Induced-subgraph version of `exists_fan_indexed` (allowing `x ∈ Set.range u`). -/
theorem exists_fan_indexed_in [Finite V] {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (hA : (G.induce A).IsVertexConnected k) {x : V} (hx : x ∈ A) (u : Fin k → V)
    (huA : ∀ i, u i ∈ A) (hu : Function.Injective u) :
    ∃ P : ∀ i : Fin k, G.Walk x (u i), (∀ i, (P i).IsPath) ∧ (∀ i, ∀ v ∈ (P i).support, v ∈ A) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ x → v ≠ u i → v ∉ Set.range u) ∧
      Pairwise fun i j ↦ ∀ v ∈ (P i).support, v ∈ (P j).support → v = x := by
  obtain ⟨P₀, hP₀path, hP₀avoid, hP₀disj⟩ := exists_fan_indexed hA ⟨x, hx⟩
    (fun i ↦ ⟨u i, huA i⟩) (fun i j h ↦ hu (congrArg Subtype.val h))
  refine ⟨fun i ↦ map_walk_induce (P₀ i), fun i ↦ map_walk_induce_isPath (hP₀path i),
    fun i _ hv ↦ mem_support_map_walk_induce hv, fun i v hv hvx hvu ↦ ?_,
    fun i j hij v hvi hvj ↦ ?_⟩
  · rw [support_map_walk_induce, List.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
    exact fun ⟨m, hm⟩ ↦ hP₀avoid i w hw (fun h ↦ hvx (congrArg Subtype.val h))
      (fun h ↦ hvu (congrArg Subtype.val h)) ⟨m, Subtype.ext hm⟩
  · obtain ⟨w, rfl, hw₁, hw₂⟩ := mem_support_map_walk_induce_pair hvi hvj
    exact congrArg Subtype.val (hP₀disj hij w hw₁ hw₂)

/-- Induced-subgraph version of `exists_disjoint_XY_paths_indexed`. -/
theorem exists_disjoint_XY_paths_indexed_in [Finite V] {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (hA : (G.induce A).IsVertexConnected k) (a b : Fin k → V) (haA : ∀ i, a i ∈ A)
    (hbA : ∀ i, b i ∈ A) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ (σ : Equiv.Perm (Fin k)) (P : ∀ i, G.Walk (a i) (b (σ i))),
      (∀ i, (P i).IsPath) ∧ (∀ i, ∀ v ∈ (P i).support, v ∈ A) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  obtain ⟨σ, P₀, hP₀path, _, hP₀disj⟩ := exists_disjoint_XY_paths_indexed hA
    (fun i ↦ ⟨a i, haA i⟩) (fun i ↦ ⟨b i, hbA i⟩)
    (fun i j h ↦ ha (congrArg Subtype.val h)) (fun i j h ↦ hb (congrArg Subtype.val h))
  refine ⟨σ, fun i ↦ map_walk_induce (P₀ i), fun i ↦ map_walk_induce_isPath (hP₀path i),
    fun i _ hv ↦ mem_support_map_walk_induce hv, fun i j hij ↦ ?_⟩
  dsimp only; intro v hvi hvj
  obtain ⟨w, rfl, hw₁, hw₂⟩ := mem_support_map_walk_induce_pair hvi hvj
  exact hP₀disj hij hw₁ hw₂

end InducedLifting

/-! ### 4. Subtree Gluing Lemmas for Generalized $3$-Connectivity -/

section SubtreeGluing

variable {V : Type*}

private lemma mem_edges_of_mem_edgeSet_toSubgraph {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.toSubgraph.edgeSet) : e ∈ p.edges := by
  induction p with
  | nil => simp [Walk.toSubgraph] at he
  | @cons a b c hadj q ih =>
    simp only [Walk.toSubgraph, Subgraph.edgeSet_sup, Set.mem_union,
      SimpleGraph.edgeSet_subgraphOfAdj, Set.mem_singleton_iff] at he
    exact List.mem_cons.mpr (he.imp id ih)

private lemma endpoints_mem_verts_of_mem_edgeSet {G : SimpleGraph V} {H : G.Subgraph}
    {a b : V} (he : s(a, b) ∈ H.edgeSet) : a ∈ H.verts ∧ b ∈ H.verts := by
  rw [Subgraph.mem_edgeSet] at he; exact ⟨H.edge_vert he, H.edge_vert he.symm⟩

private lemma sup_subgraphOfAdj_verts_eq {G : SimpleGraph V} {H : G.Subgraph} {a x : V}
    (hadj : G.Adj a x) (ha : a ∈ H.verts) :
    (H ⊔ G.subgraphOfAdj hadj).verts = H.verts ∪ {x} := by
  ext w
  simp only [Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rcases h with hw | rfl | rfl; exacts [Or.inl hw, Or.inl ha, Or.inr rfl],
    fun h ↦ by rcases h with hw | rfl; exacts [Or.inl hw, Or.inr (Or.inr rfl)]⟩

/-- Attaching three distinct new leaf vertices `x, y, z ∉ T₀.verts` to `a, b, c ∈ T₀.verts`. -/
theorem attach_three_leaves_isSubtree {G : SimpleGraph V} {T₀ : G.Subgraph} (hT₀ : T₀.IsSubtree)
    {x y z a b c : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∉ T₀.verts) (hy : y ∉ T₀.verts) (hz : z ∉ T₀.verts)
    (ha : a ∈ T₀.verts) (hb : b ∈ T₀.verts) (hc : c ∈ T₀.verts)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hzc : G.Adj z c) :
    ∃ T : G.Subgraph, T.IsSubtree ∧ T.verts = T₀.verts ∪ {x, y, z} ∧
      ∀ e ∈ T.edgeSet, e ∈ T₀.edgeSet ∨ e = s(x, a) ∨ e = s(y, b) ∨ e = s(z, c) := by
  let T₁ := T₀ ⊔ G.subgraphOfAdj hxa.symm
  have hT₁ : T₁.IsSubtree := hT₀.sup_subgraphOfAdj hxa.symm ha hx
  have hT₁v : T₁.verts = T₀.verts ∪ {x} := sup_subgraphOfAdj_verts_eq hxa.symm ha
  have hb₁ : b ∈ T₁.verts := by rw [hT₁v]; exact Or.inl hb
  let T₂ := T₁ ⊔ G.subgraphOfAdj hyb.symm
  have hT₂ : T₂.IsSubtree := hT₁.sup_subgraphOfAdj hyb.symm hb₁ (by simp [hT₁v, hy, hxy.symm])
  have hT₂v : T₂.verts = T₀.verts ∪ {x} ∪ {y} := hT₁v ▸ sup_subgraphOfAdj_verts_eq hyb.symm hb₁
  have hc₂ : c ∈ T₂.verts := by rw [hT₂v]; exact Or.inl (Or.inl hc)
  let T₃ := T₂ ⊔ G.subgraphOfAdj hzc.symm
  have hT₃ : T₃.IsSubtree :=
    hT₂.sup_subgraphOfAdj hzc.symm hc₂ (by simp [hT₂v, hz, hxz.symm, hyz.symm])
  have hT₃v : T₃.verts = T₀.verts ∪ {x} ∪ {y} ∪ {z} :=
    hT₂v ▸ sup_subgraphOfAdj_verts_eq hzc.symm hc₂
  refine ⟨T₃, hT₃, ?_, ?_⟩
  · ext w; simp only [hT₃v, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · intro e he
    simp only [T₃, T₂, T₁, Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj,
      Set.mem_union, Set.mem_singleton_iff] at he
    rw [Sym2.eq_swap (a := a), Sym2.eq_swap (a := b), Sym2.eq_swap (a := c)] at he; tauto

private lemma attach_one_path_isSubtree {G : SimpleGraph V} {T : G.Subgraph} (hT : T.IsSubtree)
    {B C : Set V} (hTB : T.verts ⊆ B) (hBC : Disjoint B C) {x u a : V} {p : G.Walk x u}
    (hp : p.IsPath) (hpC : ∀ v ∈ p.support, v ∈ C) (ha : a ∈ T.verts) (hadj : G.Adj u a) :
    (T ⊔ G.subgraphOfAdj hadj.symm ⊔ p.toSubgraph).IsSubtree ∧
      (T ⊔ G.subgraphOfAdj hadj.symm ⊔ p.toSubgraph).verts = T.verts ∪ {v | v ∈ p.support} := by
  have hu_mem_p : u ∈ p.support := p.end_mem_support
  have hu_not_T : u ∉ T.verts := fun huT ↦ hBC.notMem_of_mem_left (hTB huT) (hpC u hu_mem_p)
  have hT' : (T ⊔ G.subgraphOfAdj hadj.symm).IsSubtree :=
    hT.sup_subgraphOfAdj hadj.symm ha hu_not_T
  have hinter : ∀ w ∈ p.reverse.support, w ∈ (T ⊔ G.subgraphOfAdj hadj.symm).verts → w = u := by
    intro w hw hwT'
    rw [Walk.support_reverse, List.mem_reverse] at hw
    rw [sup_subgraphOfAdj_verts_eq hadj.symm ha, Set.mem_union, Set.mem_singleton_iff] at hwT'
    exact hwT'.elim (fun hwT ↦ absurd (hpC w hw) (hBC.notMem_of_mem_left (hTB hwT))) id
  have hsub := hT'.sup_isPath hp.reverse (by simp) hinter
  rw [Walk.toSubgraph_reverse] at hsub
  refine ⟨hsub, ?_⟩
  ext w
  simp only [Subgraph.verts_sup, sup_subgraphOfAdj_verts_eq hadj.symm ha,
    Walk.mem_verts_toSubgraph, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred]
  exact ⟨fun h ↦ by rcases h with (hw | rfl) | hw; exacts [Or.inl hw, Or.inr hu_mem_p, Or.inr hw],
    fun h ↦ h.elim (Or.inl ∘ Or.inl) Or.inr⟩

/-- Attaching three paths `p₁, p₂, p₃` in pairwise-disjoint sets `C₁, C₂, C₃` (each disjoint from
`A ⊇ T₀.verts`) to `T₀` via cross-edges `u₁ -- a₁`, `u₂ -- a₂`, `u₃ -- a₃` yields a subtree. -/
theorem attach_three_paths_isSubtree {G : SimpleGraph V} {T₀ : G.Subgraph} (hT₀ : T₀.IsSubtree)
    {A C₁ C₂ C₃ : Set V} (hT₀A : T₀.verts ⊆ A)
    (hAC₁ : Disjoint A C₁) (hAC₂ : Disjoint A C₂) (hAC₃ : Disjoint A C₃)
    (hC₁₂ : Disjoint C₁ C₂) (hC₁₃ : Disjoint C₁ C₃) (hC₂₃ : Disjoint C₂ C₃)
    {x y z u₁ u₂ u₃ a₁ a₂ a₃ : V}
    {p₁ : G.Walk x u₁} {p₂ : G.Walk y u₂} {p₃ : G.Walk z u₃}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (hp₁C : ∀ v ∈ p₁.support, v ∈ C₁) (hp₂C : ∀ v ∈ p₂.support, v ∈ C₂)
    (hp₃C : ∀ v ∈ p₃.support, v ∈ C₃)
    (ha₁ : a₁ ∈ T₀.verts) (ha₂ : a₂ ∈ T₀.verts) (ha₃ : a₃ ∈ T₀.verts)
    (h₁ : G.Adj u₁ a₁) (h₂ : G.Adj u₂ a₂) (h₃ : G.Adj u₃ a₃) :
    ∃ T : G.Subgraph, T.IsSubtree ∧
      T.verts = T₀.verts ∪ {v | v ∈ p₁.support} ∪ {v | v ∈ p₂.support} ∪
        {v | v ∈ p₃.support} ∧
      ∀ e ∈ T.edgeSet, e ∈ T₀.edgeSet ∨ e ∈ p₁.edges ∨ e ∈ p₂.edges ∨ e ∈ p₃.edges ∨
        e = s(u₁, a₁) ∨ e = s(u₂, a₂) ∨ e = s(u₃, a₃) := by
  obtain ⟨hT₁, hT₁v⟩ := attach_one_path_isSubtree hT₀ hT₀A hAC₁ hp₁ hp₁C ha₁ h₁
  let T₁ := T₀ ⊔ G.subgraphOfAdj h₁.symm ⊔ p₁.toSubgraph
  have hT₁_sub : T₁.verts ⊆ A ∪ C₁ := hT₁v ▸ Set.union_subset_union hT₀A hp₁C
  have ha₂' : a₂ ∈ T₁.verts := by rw [hT₁v]; exact Or.inl ha₂
  obtain ⟨hT₂, hT₂v⟩ :=
    attach_one_path_isSubtree hT₁ hT₁_sub (hAC₂.sup_left hC₁₂) hp₂ hp₂C ha₂' h₂
  let T₂ := T₁ ⊔ G.subgraphOfAdj h₂.symm ⊔ p₂.toSubgraph
  have hT₂_sub : T₂.verts ⊆ A ∪ C₁ ∪ C₂ := hT₂v ▸ Set.union_subset_union hT₁_sub hp₂C
  have ha₃' : a₃ ∈ T₂.verts := by rw [hT₂v, hT₁v]; exact Or.inl (Or.inl ha₃)
  obtain ⟨hT₃, hT₃v⟩ := attach_one_path_isSubtree hT₂ hT₂_sub
    ((hAC₃.sup_left hC₁₃).sup_left hC₂₃) hp₃ hp₃C ha₃' h₃
  let T₃ := T₂ ⊔ G.subgraphOfAdj h₃.symm ⊔ p₃.toSubgraph
  refine ⟨T₃, hT₃, by rw [hT₃v, hT₂v, hT₁v], fun e he ↦ ?_⟩
  simp only [T₃, T₂, T₁, Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj,
    Set.mem_union, Set.mem_singleton_iff] at he
  rw [Sym2.eq_swap (a := a₁), Sym2.eq_swap (a := a₂), Sym2.eq_swap (a := a₃)] at he
  rcases he with (((((he₀ | he₁c) | he₁p) | he₂c) | he₂p) | he₃c) | he₃p
  exacts [Or.inl he₀, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he₁c)))),
    Or.inr (Or.inl (mem_edges_of_mem_edgeSet_toSubgraph p₁ he₁p)),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he₂c))))),
    Or.inr (Or.inr (Or.inl (mem_edges_of_mem_edgeSet_toSubgraph p₂ he₂p))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he₃c))))),
    Or.inr (Or.inr (Or.inr (Or.inl (mem_edges_of_mem_edgeSet_toSubgraph p₃ he₃p))))]

private lemma eq_nil_of_isPath_self {G : SimpleGraph V} {x : V} (q : G.Walk x x) (hq : q.IsPath) :
    q = Walk.nil := by
  cases q with
  | nil => rfl
  | @cons _ _ _ _ r =>
    have hnd := hq.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact absurd r.end_mem_support hnd.1

/-- Extracts injective first-step neighbors `u i` of `x` along distinct internally disjoint paths
`P i : G.Walk x y` (`x ≠ y`). -/
theorem choose_first_neighbor_of_isPath {G : SimpleGraph V} {x y : V} {r : ℕ}
    {P : Fin r → G.Walk x y} (hPinj : Function.Injective P) (hPpath : ∀ i, (P i).IsPath)
    (hPdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) (hxy : x ≠ y) :
    ∃ u : Fin r → V, Function.Injective u ∧ (∀ i, u i ∈ (P i).support) ∧
      (∀ i, u i ≠ x) ∧ (∀ i, G.Adj x (u i)) := by
  have hcons : ∀ i, ∃ (u : V) (hadj : G.Adj x u) (q : G.Walk u y), P i = Walk.cons hadj q :=
    fun i ↦ by
      cases hp : P i with
      | nil => exact absurd rfl hxy
      | cons hadj q => exact ⟨_, hadj, q, rfl⟩
  choose u hadj q hPeq using hcons
  have hu_mem : ∀ i, u i ∈ (P i).support := fun i ↦ by
    rw [hPeq i, Walk.support_cons]; exact List.mem_cons_of_mem x (q i).start_mem_support
  have hu_ne : ∀ i, u i ≠ x := fun i ↦ (hadj i).ne.symm
  have hwalk_eq : ∀ i (huy : u i = y), P i = (huy ▸ hadj i).toWalk := fun i huy ↦ by
    have hp := hPeq i
    have hq : (q i).IsPath := ((hPeq i ▸ hPpath i : (Walk.cons (hadj i) (q i)).IsPath)).of_cons
    cases huy; rwa [eq_nil_of_isPath_self (q i) hq] at hp
  refine ⟨u, fun i j hij ↦ ?_, hu_mem, hu_ne, hadj⟩
  by_contra hne
  have huy : u i = y :=
    (Walk.internallyDisjoint_def.mp (hPdisj hne) (u i) (hu_mem i) (hij ▸ hu_mem j)).resolve_left
      (hu_ne i)
  exact hne (hPinj ((hwalk_eq i huy).trans (hwalk_eq j (hij.symm.trans huy)).symm))

private lemma pairwise_snoc {α : Type*} {r : ℕ} {R : α → α → Prop}
    (hsymm : ∀ ⦃a b⦄, R a b → R b a) {f : Fin r → α} {x : α}
    (hf : Pairwise fun i j ↦ R (f i) (f j)) (hx : ∀ i, R (f i) x) :
    Pairwise fun i j ↦ R (Fin.snoc (α := fun _ ↦ α) f x i) (Fin.snoc (α := fun _ ↦ α) f x j) := by
  intro i j; refine i.lastCases ?_ fun i₀ ↦ ?_
  · refine j.lastCases (fun hij ↦ absurd rfl hij) fun j₀ _ ↦ ?_
    dsimp only; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hsymm (hx j₀)
  · refine j.lastCases ?_ fun j₀ hij ↦ ?_
    · intro _; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hx i₀
    · dsimp only; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hf fun h ↦ hij (congrArg Fin.castSucc h)

/-- Extends `r` `{x, y, z}`-trees supported in `A` by one tree through a connected `Aᶜ`. -/
theorem exists_trees_of_subset_plus_one {G : SimpleGraph V} {A : Set V} {x y z a b c : V}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℕ}
    {T₀ : Fin r → G.Subgraph} (hT₀ : G.InternallyEdgeDisjointTrees {x, y, z} T₀)
    (hT₀A : ∀ i, (T₀ i).verts ⊆ A) (hconn : (G.induce Aᶜ).Connected) (ha : a ∉ A) (hb : b ∉ A)
    (hc : c ∉ A) (hxa : G.Adj x a) (hyb : G.Adj y b) (hzc : G.Adj z c) :
    ∃ T : Fin (r + 1) → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  obtain ⟨Tout, hTout_sub, habc_mem, hTout_verts⟩ := exists_isSubtree_in_set hconn
    (show ({a, b, c} : Set V) ⊆ Aᶜ by
      intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption)
  obtain ⟨Tlast, hTlast_sub, hTlast_verts, hTlast_edges⟩ :=
    attach_three_leaves_isSubtree hTout_sub hxy hxz hyz
      (fun h ↦ hTout_verts h hx) (fun h ↦ hTout_verts h hy) (fun h ↦ hTout_verts h hz)
      (habc_mem (by simp)) (habc_mem (by simp)) (habc_mem (by simp)) hxa hyb hzc
  have hTlast_S : ({x, y, z} : Set V) ⊆ Tlast.verts := hTlast_verts ▸ Set.subset_union_right
  have hinter_last : ∀ i : Fin r, (T₀ i).verts ∩ Tlast.verts = {x, y, z} := fun i ↦ Set.ext fun w ↦
    ⟨fun ⟨hw₁, hw₂⟩ ↦ ((Set.mem_union _ _ _).mp (hTlast_verts ▸ hw₂)).resolve_left
      fun hw_out ↦ hTout_verts hw_out (hT₀A i hw₁),
     fun hw ↦ ⟨hT₀.subset_verts i hw, hTlast_S hw⟩⟩
  have hdisj_last : ∀ i : Fin r, Disjoint (T₀ i).edgeSet Tlast.edgeSet := fun i ↦ by
    rw [Set.disjoint_left]; intro e he₁ he₂; induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := endpoints_mem_verts_of_mem_edgeSet he₁
      have huA : u ∈ A := hT₀A i hu; have hvA : v ∈ A := hT₀A i hv
      rcases hTlast_edges s(u, v) he₂ with he_out | he_xa | he_yb | he_zc
      · exact hTout_verts (endpoints_mem_verts_of_mem_edgeSet he_out).1 huA
      · rcases Sym2.eq_iff.mp he_xa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ha hvA; exact ha huA]
      · rcases Sym2.eq_iff.mp he_yb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hb hvA; exact hb huA]
      · rcases Sym2.eq_iff.mp he_zc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc hvA; exact hc huA]
  exact ⟨Fin.snoc T₀ Tlast,
    fun i ↦ i.lastCases (by simpa using hTlast_sub) (fun j ↦ by simpa using hT₀.isSubtree j),
    fun i ↦ i.lastCases (by simpa using hTlast_S) (fun j ↦ by simpa using hT₀.subset_verts j),
    pairwise_snoc (R := fun H₁ H₂ : G.Subgraph ↦ H₁.verts ∩ H₂.verts = {x, y, z})
      (fun _ _ h ↦ by rwa [Set.inter_comm]) hT₀.2.2.1 hinter_last,
    pairwise_snoc (R := fun H₁ H₂ : G.Subgraph ↦ Disjoint H₁.edgeSet H₂.edgeSet)
      (fun _ _ h ↦ h.symm) hT₀.2.2.2 hdisj_last⟩

/-- Same-cluster induction step lifting `r` `{x, y, z}`-trees in `G.induce A` to `r + 1` in `G`. -/
theorem exists_trees_of_same_cluster_plus_one {G : SimpleGraph V} {A : Set V} {x y z a b c : V}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℕ}
    (hT₀ : ∃ T₀ : Fin r → (G.induce A).Subgraph,
      (G.induce A).InternallyEdgeDisjointTrees ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Set A) T₀)
    (hconn : (G.induce Aᶜ).Connected) (ha : a ∉ A) (hb : b ∉ A) (hc : c ∉ A)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hzc : G.Adj z c) :
    ∃ T : Fin (r + 1) → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  obtain ⟨T₀, hT₀'⟩ := hT₀
  have hmap := hT₀'.map (Embedding.induce A (G := G)).toHom (Embedding.induce A (G := G)).injective
  have himg : (Embedding.induce A (G := G)).toHom ''
      ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Set A) = {x, y, z} := by
    ext w; simp [Set.mem_insert_iff, eq_comm]
  rw [himg] at hmap
  refine exists_trees_of_subset_plus_one hx hy hz hxy hxz hyz hmap (fun i w hw ↦ ?_)
    hconn ha hb hc hxa hyb hzc
  rw [Subgraph.map_verts] at hw; obtain ⟨u, _, rfl⟩ := hw; exact u.2

/-- Local generalized connectivity form of `exists_trees_of_same_cluster_plus_one`. -/
theorem localGenConnectivity_of_same_cluster_plus_one {G : SimpleGraph V} {A : Set V}
    {x y z a b c : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℕ}
    (hr : (r : ℕ∞) ≤ (G.induce A).localGenConnectivity ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Set A))
    (hconn : (G.induce Aᶜ).Connected) (ha : a ∉ A) (hb : b ∉ A) (hc : c ∉ A)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hzc : G.Adj z c) :
    ((r + 1 : ℕ) : ℕ∞) ≤ G.localGenConnectivity {x, y, z} := by
  rw [SimpleGraph.natCast_le_localGenConnectivity_iff] at hr ⊢
  exact exists_trees_of_same_cluster_plus_one hx hy hz hxy hxz hyz hr hconn ha hb hc hxa hyb hzc

private lemma disjoint_edgeSet_of_internallyDisjoint_ne {G : SimpleGraph V} {x y : V}
    {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath) (hpq : p ≠ q)
    (hdisj : p.InternallyDisjoint q) :
    Disjoint p.toSubgraph.edgeSet q.toSubgraph.edgeSet := by
  rw [Set.disjoint_left]; intro e hep heq; induction e using Sym2.ind with | _ a b =>
    have hab_p := mem_edges_of_mem_edgeSet_toSubgraph p hep
    have hab_q := mem_edges_of_mem_edgeSet_toSubgraph q heq
    have hab_ne : a ≠ b := (p.adj_of_mem_edges hab_p).ne
    have hdisj' := Walk.internallyDisjoint_def.mp hdisj
    have hxy_eq : s(a, b) = s(x, y) := by
      rcases hdisj' a (p.fst_mem_support_of_mem_edges hab_p)
          (q.fst_mem_support_of_mem_edges hab_q) with rfl | rfl <;>
        rcases hdisj' b (p.snd_mem_support_of_mem_edges hab_p)
          (q.snd_mem_support_of_mem_edges hab_q) with rfl | rfl
      exacts [absurd rfl hab_ne, rfl, Sym2.eq_swap, absurd rfl hab_ne]
    have hlen1 : ∀ {r : G.Walk x y}, r.IsPath → s(x, y) ∈ r.edges →
        ∃ h : G.Adj x y, r = h.toWalk := fun {r} hr hmem ↦ by
      cases r with
      | nil => simp at hmem
      | @cons _ w _ hw r' =>
        rcases List.mem_cons.mp hmem with hhead | htail
        · rcases Sym2.eq_iff.mp hhead with ⟨_, rfl⟩ | ⟨rfl, _⟩
          exacts [⟨hw, by rw [eq_nil_of_isPath_self r' hr.of_cons]⟩, absurd rfl hw.ne]
        · have hnd := hr.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
          exact absurd (r'.fst_mem_support_of_mem_edges htail) hnd.1
    obtain ⟨_, hp_eq⟩ := hlen1 hp (hxy_eq ▸ hab_p)
    obtain ⟨_, hq_eq⟩ := hlen1 hq (hxy_eq ▸ hab_q)
    exact hpq (hp_eq.trans hq_eq.symm)

private lemma not_same_edge_of_fan {G : SimpleGraph V} {s t₁ t₂ a b : V}
    {W₁ : G.Walk s t₁} {W₂ : G.Walk s t₂} (hdisj : ∀ m ∈ W₁.support, m ∈ W₂.support → m = s)
    (hm₁ : s(a, b) ∈ W₁.edges) (hm₂ : s(a, b) ∈ W₂.edges) : False :=
  (W₁.adj_of_mem_edges hm₁).ne
    ((hdisj a (W₁.fst_mem_support_of_mem_edges hm₁) (W₂.fst_mem_support_of_mem_edges hm₂)).trans
      (hdisj b (W₁.snd_mem_support_of_mem_edges hm₁) (W₂.snd_mem_support_of_mem_edges hm₂)).symm)

/-- **Two-cluster subtree gluing**: glues `r` distinct internally disjoint `(x, y)`-paths in `A`
to an indexed `r`-fan from `z` in `Aᶜ` via cross-edges `u i -- uhat i` (allowing `z = uhat i`). -/
theorem exists_trees_of_two_clusters {G : SimpleGraph V} {A : Set V} {x y z : V} {r : ℕ}
    {P : Fin r → G.Walk x y} (hPinj : Function.Injective P) (hPpath : ∀ i, (P i).IsPath)
    (hPA : ∀ i, ∀ v ∈ (P i).support, v ∈ A)
    (hPdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    {u uhat : Fin r → V} (huP : ∀ i, u i ∈ (P i).support) (huinj : Function.Injective u)
    (huhatA : ∀ i, uhat i ∉ A) (hadj : ∀ i, G.Adj (u i) (uhat i))
    {Q : ∀ i : Fin r, G.Walk z (uhat i)} (hQpath : ∀ i, (Q i).IsPath)
    (hQA : ∀ i, ∀ v ∈ (Q i).support, v ∉ A)
    (hQdisj : Pairwise fun i j ↦ ∀ v ∈ (Q i).support, v ∈ (Q j).support → v = z) :
    ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  let T : Fin r → G.Subgraph := fun i ↦
    (P i).toSubgraph ⊔ G.subgraphOfAdj (hadj i) ⊔ (Q i).toSubgraph
  have hTi : ∀ i, (T i).IsSubtree ∧
      (T i).verts = {v | v ∈ (P i).support} ∪ {v | v ∈ (Q i).support} := fun i ↦ by
    obtain ⟨hsub, hverts⟩ := attach_one_path_isSubtree (hPpath i).isSubtree_toSubgraph
      (fun v hv ↦ hPA i v ((Walk.mem_verts_toSubgraph _).mp hv)) disjoint_compl_right
      (hQpath i) (hQA i) ((Walk.mem_verts_toSubgraph _).mpr (huP i)) (hadj i).symm
    have hsupp : (P i).toSubgraph.verts = {v | v ∈ (P i).support} :=
      Set.ext fun _ ↦ Walk.mem_verts_toSubgraph _
    exact ⟨hsub, hverts.trans (by rw [hsupp])⟩
  have hS : ∀ i, ({x, y, z} : Set V) ⊆ (T i).verts := fun i w hw ↦ by
    rw [(hTi i).2]; rcases hw with rfl | rfl | rfl
    exacts [Or.inl (P i).start_mem_support, Or.inl (P i).end_mem_support,
      Or.inr (Q i).start_mem_support]
  refine ⟨T, fun i ↦ (hTi i).1, hS, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only; ext w; refine ⟨fun ⟨hwi, hwj⟩ ↦ ?_, fun hw ↦ ⟨hS i hw, hS j hw⟩⟩
    rw [(hTi i).2] at hwi; rw [(hTi j).2] at hwj
    rcases hwi with hwiP | hwiQ
    · rcases Walk.internallyDisjoint_def.mp (hPdisj hij) w hwiP
        (hwj.resolve_right fun hwjQ ↦ hQA j w hwjQ (hPA i w hwiP)) with rfl | rfl <;> simp
    · simp [hQdisj hij w hwiQ (hwj.resolve_left fun hwjP ↦ hQA i w hwiQ (hPA j w hwjP))]
  · dsimp only; rw [Set.disjoint_left]; intro e hei hej
    induction e using Sym2.ind with | _ a b =>
      have hclass : ∀ k, s(a, b) ∈ (T k).edgeSet →
          (a ∈ A ∧ b ∈ A ∧ s(a, b) ∈ (P k).toSubgraph.edgeSet) ∨
          ((a ∈ A ↔ b ∉ A) ∧ s(a, b) = s(u k, uhat k)) ∨
          (a ∉ A ∧ b ∉ A ∧ s(a, b) ∈ (Q k).toSubgraph.edgeSet) := fun k hk ↦ by
        simp only [T, Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj,
          Set.mem_union, Set.mem_singleton_iff] at hk
        rcases hk with (hkP | hkC) | hkQ
        · obtain ⟨haP, hbP⟩ := endpoints_mem_verts_of_mem_edgeSet hkP
          exact Or.inl ⟨hPA k a ((Walk.mem_verts_toSubgraph _).mp haP),
            hPA k b ((Walk.mem_verts_toSubgraph _).mp hbP), hkP⟩
        · have huAk : u k ∈ A := hPA k (u k) (huP k); have huhatAk : uhat k ∉ A := huhatA k
          refine Or.inr (Or.inl ⟨?_, hkC⟩)
          rcases Sym2.eq_iff.mp hkC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        · obtain ⟨haQ, hbQ⟩ := endpoints_mem_verts_of_mem_edgeSet hkQ
          exact Or.inr (Or.inr ⟨hQA k a ((Walk.mem_verts_toSubgraph _).mp haQ),
            hQA k b ((Walk.mem_verts_toSubgraph _).mp hbQ), hkQ⟩)
      rcases hclass i hei with ⟨haA, hbA, heiP⟩ | ⟨hiff, heiC⟩ | ⟨hnaA, hnbA, heiQ⟩ <;>
        rcases hclass j hej with ⟨haAj, hbAj, hejP⟩ | ⟨hiffj, hejC⟩ | ⟨hnaAj, hnbAj, hejQ⟩
      exacts [(disjoint_edgeSet_of_internallyDisjoint_ne (hPpath i) (hPpath j)
          (hPinj.ne hij) (hPdisj hij)).notMem_of_mem_left heiP hejP,
        absurd hbA (hiffj.mp haA), hnaAj haA, absurd hbAj (hiff.mp haAj),
        (Sym2.eq_iff.mp (heiC.symm.trans hejC)).elim (fun ⟨hu_eq, _⟩ ↦ hij (huinj hu_eq))
          (fun ⟨hcross, _⟩ ↦ huhatA j (hcross ▸ hPA i (u i) (huP i))),
        hnaAj (hiff.mpr hnbAj), hnaA haAj, hnaA (hiffj.mpr hnbA),
        not_same_edge_of_fan (hQdisj hij) (mem_edges_of_mem_edgeSet_toSubgraph (Q i) heiQ)
          (mem_edges_of_mem_edgeSet_toSubgraph (Q j) hejQ)]

/-- Connectivity-driven wrapper for `exists_trees_of_two_clusters`. -/
theorem exists_trees_of_two_clusters_of_isVertexConnected [Finite V] {G : SimpleGraph V}
    {A : Set V} {r : ℕ} (hA : (G.induce A).IsVertexConnected r)
    (hAc : (G.induce Aᶜ).IsVertexConnected r) {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∉ A)
    (hxy : x ≠ y) {out : V → V} (houtA : ∀ v ∈ A, out v ∉ A) (houtAdj : ∀ v ∈ A, G.Adj v (out v))
    (houtInj : Set.InjOn out A) :
    ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  obtain ⟨P, hPinj, hPpath, hPA, hPdisj⟩ := exists_internallyDisjoint_xy_paths_in hA hx hy hxy
  obtain ⟨u, huinj, huP, _, _⟩ := choose_first_neighbor_of_isPath hPinj hPpath hPdisj hxy
  have huA : ∀ i, u i ∈ A := fun i ↦ hPA i (u i) (huP i)
  obtain ⟨Q, hQpath, hQAc, _, hQdisj⟩ := exists_fan_indexed_in hAc hz (fun i ↦ out (u i))
    (fun i ↦ houtA (u i) (huA i)) (fun i j h ↦ huinj (houtInj (huA i) (huA j) h))
  exact exists_trees_of_two_clusters hPinj hPpath hPA hPdisj huP huinj
    (fun i ↦ houtA (u i) (huA i)) (fun i ↦ houtAdj (u i) (huA i)) hQpath hQAc hQdisj

/-- **Three-cluster subtree gluing**: glues indexed fans `P, Q, L` from `x, y, z` in `C₁, C₂, C₃`
into pairwise-disjoint connected external sets `D i` via cross-edges `u i -- a i`, `v i -- b i`,
`w i -- c i`. -/
theorem exists_trees_of_three_clusters {G : SimpleGraph V} {C₁ C₂ C₃ : Set V}
    (hC₁₂ : Disjoint C₁ C₂) (hC₁₃ : Disjoint C₁ C₃) (hC₂₃ : Disjoint C₂ C₃) {r : ℕ}
    {D : Fin r → Set V} (hDdisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hC₁D : ∀ i, Disjoint C₁ (D i)) (hC₂D : ∀ i, Disjoint C₂ (D i))
    (hC₃D : ∀ i, Disjoint C₃ (D i)) (hDconn : ∀ i, (G.induce (D i)).Connected)
    {x y z : V} {u v w a b c : Fin r → V} (ha : ∀ i, a i ∈ D i) (hb : ∀ i, b i ∈ D i)
    (hc : ∀ i, c i ∈ D i) (hadj₁ : ∀ i, G.Adj (u i) (a i)) (hadj₂ : ∀ i, G.Adj (v i) (b i))
    (hadj₃ : ∀ i, G.Adj (w i) (c i)) {P : ∀ i : Fin r, G.Walk x (u i)}
    {Q : ∀ i : Fin r, G.Walk y (v i)} {L : ∀ i : Fin r, G.Walk z (w i)}
    (hPpath : ∀ i, (P i).IsPath) (hQpath : ∀ i, (Q i).IsPath) (hLpath : ∀ i, (L i).IsPath)
    (hPC : ∀ i, ∀ q ∈ (P i).support, q ∈ C₁) (hQC : ∀ i, ∀ q ∈ (Q i).support, q ∈ C₂)
    (hLC : ∀ i, ∀ q ∈ (L i).support, q ∈ C₃)
    (hPdisj : Pairwise fun i j ↦ ∀ q ∈ (P i).support, q ∈ (P j).support → q = x)
    (hQdisj : Pairwise fun i j ↦ ∀ q ∈ (Q i).support, q ∈ (Q j).support → q = y)
    (hLdisj : Pairwise fun i j ↦ ∀ q ∈ (L i).support, q ∈ (L j).support → q = z) :
    ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  choose T₀ hT₀_sub habc_mem hT₀D using fun i ↦
    exists_isSubtree_in_set (hDconn i) (show ({a i, b i, c i} : Set V) ⊆ D i by
      intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl; exacts [ha i, hb i, hc i])
  choose T hT_sub hT_verts hT_edges using fun i ↦
    attach_three_paths_isSubtree (hT₀_sub i) (hT₀D i)
      (hC₁D i).symm (hC₂D i).symm (hC₃D i).symm hC₁₂ hC₁₃ hC₂₃
      (hPpath i) (hQpath i) (hLpath i) (hPC i) (hQC i) (hLC i)
      (habc_mem i (by simp)) (habc_mem i (by simp)) (habc_mem i (by simp))
      (hadj₁ i) (hadj₂ i) (hadj₃ i)
  have hS : ∀ i, ({x, y, z} : Set V) ⊆ (T i).verts := fun i q hq ↦ by
    rw [hT_verts i]; rcases hq with rfl | rfl | rfl
    exacts [Or.inl (Or.inl (Or.inr (P i).start_mem_support)),
      Or.inl (Or.inr (Q i).start_mem_support), Or.inr (L i).start_mem_support]
  have hnot_Di : ∀ {i j : Fin r}, i ≠ j → ∀ {q : V}, q ∈ D i → q ∉ (T j).verts := by
    intro i j hij q hqDi hqTj; rw [hT_verts j] at hqTj
    rcases hqTj with ((hqT₀ | hqP) | hqQ) | hqL
    exacts [(hDdisj hij).notMem_of_mem_left hqDi (hT₀D j hqT₀),
      (hC₁D i).notMem_of_mem_left (hPC j q hqP) hqDi,
      (hC₂D i).notMem_of_mem_left (hQC j q hqQ) hqDi,
      (hC₃D i).notMem_of_mem_left (hLC j q hqL) hqDi]
  refine ⟨T, hT_sub, hS, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only; ext q; refine ⟨fun ⟨hqi, hqj⟩ ↦ ?_, fun hq ↦ ⟨hS i hq, hS j hq⟩⟩
    have hv_red : ∀ {k l : Fin r}, k ≠ l → q ∈ (T k).verts → q ∈ (T l).verts →
        (q ∈ C₁ ∧ q ∈ (P k).support) ∨ (q ∈ C₂ ∧ q ∈ (Q k).support) ∨
          (q ∈ C₃ ∧ q ∈ (L k).support) := fun {k _} hkl hqk hql ↦ by
      rw [hT_verts k] at hqk; rcases hqk with ((hq₀ | hqP) | hqQ) | hqL
      exacts [absurd hql (hnot_Di hkl (hT₀D k hq₀)), Or.inl ⟨hPC k q hqP, hqP⟩,
        Or.inr (Or.inl ⟨hQC k q hqQ, hqQ⟩), Or.inr (Or.inr ⟨hLC k q hqL, hqL⟩)]
    rcases hv_red hij hqi hqj with ⟨hqC₁, hqPi⟩ | ⟨hqC₂, hqQi⟩ | ⟨hqC₃, hqLi⟩ <;>
      rcases hv_red hij.symm hqj hqi with ⟨hqC₁', hqPj⟩ | ⟨hqC₂', hqQj⟩ | ⟨hqC₃', hqLj⟩
    exacts [by simp [hPdisj hij q hqPi hqPj], absurd hqC₂' (hC₁₂.notMem_of_mem_left hqC₁),
      absurd hqC₃' (hC₁₃.notMem_of_mem_left hqC₁), absurd hqC₂ (hC₁₂.notMem_of_mem_left hqC₁'),
      by simp [hQdisj hij q hqQi hqQj], absurd hqC₃' (hC₂₃.notMem_of_mem_left hqC₂),
      absurd hqC₃ (hC₁₃.notMem_of_mem_left hqC₁'), absurd hqC₃ (hC₂₃.notMem_of_mem_left hqC₂'),
      by simp [hLdisj hij q hqLi hqLj]]
  · dsimp only; rw [Set.disjoint_left]; intro e hei hej
    induction e using Sym2.ind with | _ p q =>
      have hred : ∀ {k l : Fin r}, k ≠ l → s(p, q) ∈ (T k).edgeSet → s(p, q) ∈ (T l).edgeSet →
          (p ∈ C₁ ∧ s(p, q) ∈ (P k).edges) ∨ (p ∈ C₂ ∧ s(p, q) ∈ (Q k).edges) ∨
            (p ∈ C₃ ∧ s(p, q) ∈ (L k).edges) := fun {k _} hkl hek hel ↦ by
        obtain ⟨hpTl, hqTl⟩ := endpoints_mem_verts_of_mem_edgeSet hel
        have hcross : ∀ {x₀ d₀ : V}, d₀ ∈ D k → s(p, q) = s(x₀, d₀) → False := fun hd₀ heq ↦
          (Sym2.eq_iff.mp heq).elim (fun ⟨_, hqd⟩ ↦ hnot_Di hkl (hqd ▸ hd₀) hqTl)
            (fun ⟨hpd, _⟩ ↦ hnot_Di hkl (hpd ▸ hd₀) hpTl)
        rcases hT_edges k s(p, q) hek with he₀ | heP | heQ | heL | he₁ | he₂ | he₃
        exacts [absurd hpTl (hnot_Di hkl (hT₀D k (endpoints_mem_verts_of_mem_edgeSet he₀).1)),
          Or.inl ⟨hPC k p ((P k).fst_mem_support_of_mem_edges heP), heP⟩,
          Or.inr (Or.inl ⟨hQC k p ((Q k).fst_mem_support_of_mem_edges heQ), heQ⟩),
          Or.inr (Or.inr ⟨hLC k p ((L k).fst_mem_support_of_mem_edges heL), heL⟩),
          (hcross (ha k) he₁).elim, (hcross (hb k) he₂).elim, (hcross (hc k) he₃).elim]
      rcases hred hij hei hej with ⟨hpC₁, hePi⟩ | ⟨hpC₂, heQi⟩ | ⟨hpC₃, heLi⟩ <;>
        rcases hred hij.symm hej hei with ⟨hpC₁', hePj⟩ | ⟨hpC₂', heQj⟩ | ⟨hpC₃', heLj⟩
      exacts [not_same_edge_of_fan (hPdisj hij) hePi hePj,
        hC₁₂.notMem_of_mem_left hpC₁ hpC₂', hC₁₃.notMem_of_mem_left hpC₁ hpC₃',
        hC₁₂.notMem_of_mem_left hpC₁' hpC₂, not_same_edge_of_fan (hQdisj hij) heQi heQj,
        hC₂₃.notMem_of_mem_left hpC₂ hpC₃', hC₁₃.notMem_of_mem_left hpC₁' hpC₃,
        hC₂₃.notMem_of_mem_left hpC₂' hpC₃, not_same_edge_of_fan (hLdisj hij) heLi heLj]

/-- Connectivity-driven wrapper for `exists_trees_of_three_clusters`. -/
theorem exists_trees_of_three_clusters_of_isVertexConnected [Finite V] {G : SimpleGraph V}
    {C₁ C₂ C₃ : Set V} (hC₁₂ : Disjoint C₁ C₂) (hC₁₃ : Disjoint C₁ C₃) (hC₂₃ : Disjoint C₂ C₃)
    {r : ℕ} (hconn₁ : (G.induce C₁).IsVertexConnected r)
    (hconn₂ : (G.induce C₂).IsVertexConnected r) (hconn₃ : (G.induce C₃).IsVertexConnected r)
    {D : Fin r → Set V} (hDdisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hC₁D : ∀ i, Disjoint C₁ (D i)) (hC₂D : ∀ i, Disjoint C₂ (D i))
    (hC₃D : ∀ i, Disjoint C₃ (D i)) (hDconn : ∀ i, (G.induce (D i)).Connected)
    {x y z : V} (hx : x ∈ C₁) (hy : y ∈ C₂) (hz : z ∈ C₃) {u v w a b c : Fin r → V}
    (huC : ∀ i, u i ∈ C₁) (hvC : ∀ i, v i ∈ C₂) (hwC : ∀ i, w i ∈ C₃)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (ha : ∀ i, a i ∈ D i) (hb : ∀ i, b i ∈ D i) (hc : ∀ i, c i ∈ D i)
    (hadj₁ : ∀ i, G.Adj (u i) (a i)) (hadj₂ : ∀ i, G.Adj (v i) (b i))
    (hadj₃ : ∀ i, G.Adj (w i) (c i)) :
    ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees {x, y, z} T := by
  obtain ⟨P, hPpath, hPC, _, hPdisj⟩ := exists_fan_indexed_in hconn₁ hx u huC hu
  obtain ⟨Q, hQpath, hQC, _, hQdisj⟩ := exists_fan_indexed_in hconn₂ hy v hvC hv
  obtain ⟨L, hLpath, hLC, _, hLdisj⟩ := exists_fan_indexed_in hconn₃ hz w hwC hw
  exact exists_trees_of_three_clusters hC₁₂ hC₁₃ hC₂₃ hDdisj hC₁D hC₂D hC₃D hDconn ha hb hc
    hadj₁ hadj₂ hadj₃ hPpath hQpath hLpath hPC hQC hLC hPdisj hQdisj hLdisj

end SubtreeGluing

end Papers.arxiv_2211_05619
