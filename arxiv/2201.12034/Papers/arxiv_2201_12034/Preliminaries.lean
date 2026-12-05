module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CliqueShadow

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preliminaries and $k$-Partite Hypergraph Eigenvector Centrality

Formalizes Sections 2 and 3 of Clark, Thomaz, and Stephen, *"On the Effect of Data Dimensionality
on Eigenvector Centrality"* (`arXiv:2201.12034v1`), under standard Lean axioms.

## Main declarations

- **Principal eigenpair & variational characterization**: `normSphere`, `normSphere_def`,
  `mem_normSphere_iff`, `polyForm`, `polyForm_def`, `cooperDutle_principalEigenpair`,
  `cooperDutle_variationalMax`, `eigenequation_iff`,
  `cliqueShadow_linkCount_eq_cooccurrenceMatrix`.
- **Cioabă's independent-set centrality bounds**: `cioaba_graph_bound`, `cioaba_graph_eq_iff`,
  `cioaba_hypergraph_bound`, `cioaba_hypergraph_eq_iff`,
  `cioaba_hypergraph_eq_of_isKCylinder`.
- **Counterexample witness**: `erratum_kCylinder_converse`.

## Source correspondence

- Section 2 (Equation (1), Lemma 1, Definition 1, Remark 1): `normSphere`,
  `polyForm`, `cooperDutle_principalEigenpair`, `cooperDutle_variationalMax`, `eigenequation_iff`,
  `cliqueShadow_linkCount_eq_cooccurrenceMatrix`.
- Section 3 (Theorem 2, Theorem 3):
  `cioaba_graph_bound`, `cioaba_graph_eq_iff`, `cioaba_hypergraph_bound`,
  `cioaba_hypergraph_eq_iff`, `cioaba_hypergraph_eq_of_isKCylinder`,
  `erratum_kCylinder_converse`. (For Theorem 3, the literal `k`-cylinder converse fails for
  `k ≥ 3`, as witnessed by `erratum_kCylinder_converse`, and exact equality is characterized in
  `cioaba_hypergraph_eq_iff`; see `README.md`.)
-/

@[expose] public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 2: Principal eigenpair and variational formulation -/

section Section2

/-- The real `ℓ_k` unit sphere `{z : V → ℝ | ∑ v : V, |z v| ^ k = 1}`. -/
def normSphere (k : ℕ) (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {z | ∑ v : V, |z v| ^ k = 1}

lemma normSphere_def (k : ℕ) (V : Type*) [Fintype V] :
    normSphere k V = {z : V → ℝ | ∑ v : V, |z v| ^ k = 1} := rfl

@[simp, grind =]
theorem mem_normSphere_iff {k : ℕ} {V : Type*} [Fintype V] {z : V → ℝ} :
    z ∈ normSphere k V ↔ ∑ v : V, |z v| ^ k = 1 := Iff.rfl

/-- The multilinear polynomial form `F_{𝒜(H)}(z) = k * ∑ e ∈ E(H), ∏ v ∈ e, z v`. -/
noncomputable def polyForm (k : ℕ) {V : Type*} [Fintype V] (H : Hypergraph V) (z : V → ℝ) : ℝ :=
  (k : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, z v

@[simp, grind =]
lemma polyForm_def (k : ℕ) {V : Type*} [Fintype V] (H : Hypergraph V) (z : V → ℝ) :
    polyForm k H z = (k : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, z v := rfl

/-- Cooper–Dutle principal eigenpair theorem: a connected `k`-uniform hypergraph (`2 ≤ k`,
`[Nontrivial V]`, `V(H) = Set.univ`) admits a unique strictly positive `ℓ_k`-unit eigenvector `y`
of `H.adjTensor k`. -/
theorem cooperDutle_principalEigenpair {V : Type*} [Fintype V] [Nontrivial V] {k : ℕ}
    (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) :
    ∃! y : V → ℝ, y ∈ Hypermatrix.unitSphereNonneg k V ∧ y ∈ Hypermatrix.posOrthant V ∧
      ∃ ρ : ℝ, (H.adjTensor k).IsEigenvector ρ y :=
  H.existsUnique_principalEigenvec_of_isConnected hk hV hU hConn

/-- Cooper–Dutle variational characterization: for a connected `k`-uniform hypergraph (`2 ≤ k`),
`H.spectralRadius k` is the maximum of `polyForm k H z` over `z ∈ normSphere k V`. -/
theorem cooperDutle_variationalMax {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected) :
    IsGreatest ((polyForm k H) '' normSphere k V) (H.spectralRadius k) := by
  obtain ⟨v, _⟩ := hV ▸ hConn.1
  have : Nonempty V := ⟨v⟩
  obtain ⟨hmem_nn, hub_nn⟩ := H.isGreatest_eval_adjTensor_of_isConnected hk hU
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy_nn, hy_eq⟩ := hmem_nn
    refine ⟨y, ?_, hy_eq⟩
    rw [mem_normSphere_iff, ← hy_nn.2]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [abs_of_nonneg (hy_nn.1 v)]
  · rintro _ ⟨z, hz, rfl⟩
    let absZ : V → ℝ := fun v ↦ |z v|
    have habsZ_nn : absZ ∈ Hypermatrix.unitSphereNonneg k V :=
      ⟨fun v ↦ abs_nonneg (z v), by simpa [absZ] using (mem_normSphere_iff.mp hz)⟩
    have hle_eval : polyForm k H z ≤ polyForm k H absZ := by
      rw [polyForm_def, polyForm_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (Nat.cast_nonneg k)
      exact (le_abs_self _).trans_eq (Finset.abs_prod e z)
    exact hle_eval.trans (hub_nn ⟨absZ, habsZ_nn, rfl⟩)

/-- Hypergraph eigenequation equivalence: for `2 ≤ k`, `H.IsUniform k`, and nonzero `z : V → ℝ`
(`hz : z ≠ 0`), `(H.adjTensor k).IsEigenvector ρ z` holds if and only if
`ρ * z i ^ (k - 1) = ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ e.erase i, z v` for every `i : V`. -/
theorem eigenequation_iff {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) {ρ : ℝ} {z : V → ℝ} (hz : z ≠ 0) :
    (H.adjTensor k).IsEigenvector ρ z ↔
      ∀ i : V, ρ * z i ^ (k - 1) =
        ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ (by classical exact e.erase i), z v := by
  rw [Hypermatrix.isEigenvector_iff, and_iff_right hz, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [H.contract_adjTensor_apply (by omega) hU z i, Pi.smul_apply, smul_eq_mul,
    Hypermatrix.powVec_apply, eq_comm]

/-- Multiplicity correspondence between the clique-shadow multigraph `∂* H` and the co-occurrence
matrix of `H`: for any finite hypergraph `H` and vertices `u, v : V`, the number of link labels in
`H.cliqueShadow` joining `u` and `v` equals `H.cooccurrenceMatrix u v`. -/
theorem cliqueShadow_linkCount_eq_cooccurrenceMatrix {V : Type*} [Finite V]
    (H : Hypergraph V) (u v : V) :
    ({ep : Sym2 V × ℕ | H.cliqueShadow.IsLink ep u v}.ncard : ℝ) =
      H.cooccurrenceMatrix u v := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [H.cooccurrenceMatrix_apply_of_ne huv]
    have hfin : {e ∈ E(H) | u ∈ e ∧ v ∈ e}.Finite :=
      (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).subset fun _ he ↦ he.1
    set N := {e ∈ E(H) | u ∈ e ∧ v ∈ e}.ncard
    have heq : {ep : Sym2 V × ℕ | H.cliqueShadow.IsLink ep u v} =
        (fun k : ℕ ↦ (s(u, v), k)) '' (Finset.range N : Set ℕ) := by
      ext ⟨p, k⟩
      simp only [Set.mem_ofPred_eq, H.cliqueShadow_isLink, huv, ne_eq, not_false_eq_true, true_and,
        Set.mem_image, Finset.mem_coe, Finset.mem_range, Prod.mk.injEq, ← hfin.cast_ncard_eq,
        Nat.cast_lt]
      exact ⟨fun ⟨hp, hk⟩ ↦ ⟨k, hk, hp.symm, rfl⟩,
        fun ⟨k', hk', hp, hk⟩ ↦ ⟨hp.symm, hk ▸ hk'⟩⟩
    rw [heq, Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Set.ncard_coe_finset, Finset.card_range]

end Section2

/-! ### Section 3: Principal eigenvector of a $k$-partite $k$-graph -/

section Section3

/-- Cioabă's graph centrality bound: if `S` is an independent set of a connected graph `G`
(`[Nontrivial V]`), then `∑ i ∈ S, Matrix.perronVec (G.adjMatrix ℝ) i ^ 2 ≤ 1 / 2`. -/
theorem cioaba_graph_bound {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {S : Finset V}
    (hIndep : G.IsIndepSet (S : Set V)) :
    ∑ i ∈ S, Matrix.perronVec (G.adjMatrix ℝ) i ^ 2 ≤ 1 / 2 :=
  SimpleGraph.sum_sq_perronVec_le_half hConn hIndep

/-- Cioabă's graph equality characterization: equality holds if and only if `G` is bipartite with
`(S, (S : Set V)ᶜ)` as its bipartition. -/
theorem cioaba_graph_eq_iff {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {S : Finset V}
    (hIndep : G.IsIndepSet (S : Set V)) :
    ∑ i ∈ S, Matrix.perronVec (G.adjMatrix ℝ) i ^ 2 = 1 / 2 ↔
      G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ :=
  SimpleGraph.sum_sq_perronVec_eq_half_iff hConn hIndep

/-- Hypergraph independent-set centrality bound: if `S` is a `1`-independent set of a connected
`k`-uniform hypergraph `H` (`2 ≤ k`, `[Nontrivial V]`, `V(H) = Set.univ`), then
`∑ i ∈ S, H.principalEigenvec k i ^ k ≤ 1 / (k : ℝ)`. -/
theorem cioaba_hypergraph_bound {V : Type*} [Fintype V] [Nontrivial V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected)
    {S : Finset V} (hIndep : H.IsTIndepSet 1 (S : Set V)) :
    ∑ i ∈ S, H.principalEigenvec k i ^ k ≤ 1 / (k : ℝ) :=
  H.sum_pow_principalEigenvec_le_inv hk hV hU hConn hIndep

/-- Exact equality characterization for the hypergraph independent-set centrality bound: equality
`∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ)` holds if and only if every hyperedge
`e ∈ E(H)` intersects `S` in a unique vertex. -/
theorem cioaba_hypergraph_eq_iff {V : Type*} [Fintype V] [Nontrivial V] {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected)
    {S : Finset V} (hIndep : H.IsTIndepSet 1 (S : Set V)) :
    ∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ) ↔
      ∀ e ∈ E(H), ∃! v : V, v ∈ e ∧ v ∈ S :=
  H.sum_pow_principalEigenvec_eq_inv_iff hk hV hU hConn hIndep

/-- Sufficient condition for hypergraph independent-set centrality equality: every color class `S`
of a connected `k`-cylinder (`k`-partite `k`-uniform hypergraph) is `1`-independent and attains
`∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ)`. -/
theorem cioaba_hypergraph_eq_of_isKCylinder {V : Type*} [Fintype V] [Nontrivial V] {k : ℕ}
    (hk : 2 ≤ k) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k)
    (hConn : H.IsConnected) (P : Fin k → Set V)
    (hedges : ∀ e ∈ E(H), ∀ i : Fin k, ∃! v : V, v ∈ e ∧ v ∈ P i)
    (c : Fin k) {S : Finset V} (hS : (S : Set V) = P c) :
    H.IsTIndepSet 1 (S : Set V) ∧ ∑ i ∈ S, H.principalEigenvec k i ^ k = 1 / (k : ℝ) :=
  H.sum_pow_principalEigenvec_eq_inv_of_isPartite hk hV hU hConn P hedges c hS

/-- Counterexample refuting the literal `k`-cylinder converse for `k = 3`: on `V = Fin 4`,
`Hypergraph.finFourThreeStar` is connected, `3`-uniform, and has `1`-independent set `S = {0}`
attaining `∑ i ∈ S, y i ^ 3 = 1 / 3`, yet `¬ H.IsPartite 3`. -/
theorem erratum_kCylinder_converse :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (H : Hypergraph V) (S : Finset V),
      V(H) = Set.univ ∧ H.IsUniform 3 ∧ H.IsConnected ∧ H.IsTIndepSet 1 (S : Set V) ∧
        (∑ i ∈ S, H.principalEigenvec 3 i ^ 3 = 1 / 3) ∧ ¬ H.IsPartite 3 :=
  ⟨Fin 4, inferInstance, inferInstance, Hypergraph.finFourThreeStar, {0}, rfl,
    Hypergraph.finFourThreeStar_attains_bound_and_not_isPartite⟩

end Section3

end Papers.arxiv_2201_12034
