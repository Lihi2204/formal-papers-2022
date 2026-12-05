module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14366.ChromaticCategorification
public import TauCeti.Algebra.Homology.EulerCharacteristic.Finite
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Chromatic Cochain Complex, Cohomology, Euler--Poincaré, and Categorification

Section 7.1 continuation of `arXiv:2203.14366` under standard Lean axioms:
1. Cochain groups: `EdgeVec`, `chromSubgraph`, `chromSummand`, `chromSummandDeg`,
   `chromCochainGroup`, `chromCochainDeg`.
2. Coboundaries & Lemma 7.2 (`\label{lemma7d}`): `compMap`, `chromTensorMerge`, `chromEdgeDiff`,
   `chromDifferential`, `chromDifferentialDeg`, `chromDifferential_comp_chromDifferential`.
3. Complex, cohomology, Euler--Poincaré (`chromEulerChar`), and weighted dimensions
   (`chromCochainFQDim`, `chromCochainComplFQDim`).
4. Repaired `\label{Thm:ChromaticCate}` (counterexamples and Example 7.1 live in
   `ChromaticCategorificationExamples.lean`).
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson CategoryTheory CategoryTheory.Limits
open scoped Graph TensorProduct DirectSum

/-! ### 1. Edge vectors, restricted subgraphs, and chromatic cochain groups -/
section CochainGroups

/-- An edge vector `ε ∈ {0, 1}^E(G)` indexing a spanning subgraph `G_ε` of `G`. -/
abbrev EdgeVec {α β : Type*} (G : Graph α β) : Type _ := ↥E(G) → Bool

/-- Number `l(ε)` of `1` entries in an edge vector `ε : EdgeVec G`. -/
noncomputable def edgeVecWeight {α β : Type*} {G : Graph α β} (ε : EdgeVec G) : ℕ :=
  Nat.card {e : ↥E(G) // ε e = true}
theorem edgeVecWeight_def {α β : Type*} {G : Graph α β} (ε : EdgeVec G) :
    edgeVecWeight ε = Nat.card {e : ↥E(G) // ε e = true} := by rfl
theorem edgeVecWeight_eq_card_filter {α β : Type*} {G : Graph α β} (ε : EdgeVec G)
    [Fintype ↥E(G)] : edgeVecWeight ε = #(univ.filter fun e : ↥E(G) ↦ ε e = true) := by
  rw [edgeVecWeight_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Canonical bijection between edge vectors `EdgeVec G` and subsets `Finset ↥E(G)`. -/
noncomputable def edgeVecEquiv {α β : Type*} (G : Graph α β) [Finite E(G)] :
    EdgeVec G ≃ Finset ↥E(G) :=
  let _ := Classical.decEq ↥E(G)
  let _ := Fintype.ofFinite ↥E(G)
  ⟨fun ε ↦ univ.filter (ε · = true), fun S e ↦ decide (e ∈ S),
    fun ε ↦ funext fun e ↦ by cases h : ε e <;> simp [h], fun S ↦ by ext e; simp⟩
@[simp] theorem mem_edgeVecEquiv_iff {α β : Type*} (G : Graph α β) [Finite E(G)]
    (ε : EdgeVec G) (e : ↥E(G)) : e ∈ edgeVecEquiv G ε ↔ ε e = true := by
  classical simp [edgeVecEquiv]
@[simp] theorem edgeVecEquiv_symm_apply_eq_true {α β : Type*} (G : Graph α β) [Finite E(G)]
    (S : Finset ↥E(G)) (e : ↥E(G)) : (edgeVecEquiv G).symm S e = true ↔ e ∈ S := by
  classical simp [edgeVecEquiv]
@[simp] theorem card_edgeVecEquiv {α β : Type*} (G : Graph α β) [Finite E(G)]
    (ε : EdgeVec G) : #(edgeVecEquiv G ε) = edgeVecWeight ε := by
  classical
  let _ := Fintype.ofFinite ↥E(G)
  rw [edgeVecWeight_eq_card_filter,
    show edgeVecEquiv G ε = univ.filter (fun e ↦ ε e = true) by ext e; simp]

/-- Bijection between weight-`q` edge vectors $\mathcal{E}^q(G(s))$ and `q`-edge subsets. -/
noncomputable def edgeVecCardEquiv {α β : Type*} (G : Graph α β) [Finite E(G)] (q : ℕ) :
    {ε : EdgeVec G // edgeVecWeight ε = q} ≃ {S : Finset ↥E(G) // #S = q} :=
  Equiv.subtypeEquiv (edgeVecEquiv G) fun ε ↦ by rw [card_edgeVecEquiv]
@[simp] theorem edgeVecCardEquiv_coe {α β : Type*} (G : Graph α β) [Finite E(G)] (q : ℕ)
    (ε : {ε : EdgeVec G // edgeVecWeight ε = q}) :
    (edgeVecCardEquiv G q ε).1 = edgeVecEquiv G ε.1 := by rfl

/-- Spanning subgraph $G_\epsilon = G \upharpoonright S$ corresponding to edge subset `S`. -/
def chromSubgraph {α β : Type*} (G : Graph α β) (S : Finset ↥E(G)) : Graph α β :=
  G.restrict ((↑) '' (S : Set ↥E(G)))
theorem chromSubgraph_def {α β : Type*} (G : Graph α β) (S : Finset ↥E(G)) :
    chromSubgraph G S = G.restrict ((↑) '' (S : Set ↥E(G))) := by rfl
@[simp] theorem vertexSet_chromSubgraph {α β : Type*} (G : Graph α β) (S : Finset ↥E(G)) :
    V(chromSubgraph G S) = V(G) := by rw [chromSubgraph_def, Graph.vertexSet_restrict]
@[simp] theorem edgeSet_chromSubgraph {α β : Type*} (G : Graph α β) (S : Finset ↥E(G)) :
    E(chromSubgraph G S) = ((↑) '' (S : Set ↥E(G))) := by
  rw [chromSubgraph_def, Graph.edgeSet_restrict, Set.inter_eq_right]
  rintro _ ⟨e, _, rfl⟩; exact e.2
@[simp] theorem chromSubgraph_isLink {α β : Type*} (G : Graph α β) (S : Finset ↥E(G))
    (e : β) (x y : α) : (chromSubgraph G S).IsLink e x y ↔
      e ∈ ((↑) '' (S : Set ↥E(G))) ∧ G.IsLink e x y := by
  rw [chromSubgraph_def, Graph.restrict_isLink]
theorem chromSubgraph_mono {α β : Type*} (G : Graph α β) {S₁ S₂ : Finset ↥E(G)}
    (hS : S₁ ⊆ S₂) : chromSubgraph G S₁ ≤ chromSubgraph G S₂ :=
  G.restrict_mono_right (Set.image_mono (Finset.coe_subset.mpr hS))
scoped instance instFiniteVertexSetChromSubgraph {α β : Type*} (G : Graph α β) [Finite V(G)]
    (S : Finset ↥E(G)) : Finite V(chromSubgraph G S) := by
  rw [vertexSet_chromSubgraph]; infer_instance

/-- Tensor summand $M^{\otimes k(G_\epsilon)}$ attached to an edge subset `S`. -/
abbrev chromSummand {α β : Type*} (G : Graph α β) (S : Finset ↥E(G)) : Type _ :=
  ⨂[ℤ] (_ : (chromSubgraph G S).ConnectedComponent), ChromAlgM
/-- Degree-`j` homogeneous submodule of `chromSummand G S`. -/
noncomputable def chromSummandDeg {α β : Type*} (G : Graph α β) [Finite V(G)]
    (S : Finset ↥E(G)) (j : ℕ) : Submodule ℤ (chromSummand G S) :=
  let _ := Fintype.ofFinite (chromSubgraph G S).ConnectedComponent
  chromTensorDeg (chromSubgraph G S).ConnectedComponent j
theorem chromSummandDeg_eq_chromTensorDeg {α β : Type*} (G : Graph α β) [Finite V(G)]
    (S : Finset ↥E(G)) (j : ℕ) [Fintype (chromSubgraph G S).ConnectedComponent] :
    chromSummandDeg G S j = chromTensorDeg (chromSubgraph G S).ConnectedComponent j := by
  unfold chromSummandDeg; convert rfl
theorem mem_chromSummandDeg_iff {α β : Type*} (G : Graph α β) [Finite V(G)]
    {S : Finset ↥E(G)} {j : ℕ} [Fintype (chromSubgraph G S).ConnectedComponent]
    {x : chromSummand G S} : x ∈ chromSummandDeg G S j ↔
      ∀ a : (chromSubgraph G S).ConnectedComponent → Bool, chromTensorWeight a ≠ j →
        (chromTensorEquivFinsupp (chromSubgraph G S).ConnectedComponent x) a = 0 := by
  rw [chromSummandDeg_eq_chromTensorDeg, mem_chromTensorDeg_iff]
theorem tprod_basis_mem_chromSummandDeg {α β : Type*} (G : Graph α β) [Finite V(G)]
    (S : Finset ↥E(G)) [Fintype (chromSubgraph G S).ConnectedComponent]
    (a : (chromSubgraph G S).ConnectedComponent → Bool) :
    (⨂ₜ[ℤ] c, chromAlgMBasis (a c)) ∈ chromSummandDeg G S (chromTensorWeight a) := by
  rw [chromSummandDeg_eq_chromTensorDeg]; exact tprod_basis_mem_chromTensorDeg a
instance instModuleFiniteChromSummand {α β : Type*} (G : Graph α β) [Finite V(G)]
    (S : Finset ↥E(G)) : Module.Finite ℤ (chromSummand G S) :=
  let κ := (chromSubgraph G S).ConnectedComponent
  let _ := Fintype.ofFinite (κ → Bool)
  Module.Finite.equiv
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (κ → Bool)).symm.trans (chromTensorEquivFinsupp κ).symm)
instance instModuleFiniteChromSummandDeg {α β : Type*} (G : Graph α β) [Finite V(G)]
    (S : Finset ↥E(G)) (j : ℕ) : Module.Finite ℤ ↥(chromSummandDeg G S j) := by
  let _ := Fintype.ofFinite (chromSubgraph G S).ConnectedComponent
  rw [chromSummandDeg_eq_chromTensorDeg]; infer_instance
/-- Graded dimension of `chromSummandDeg G S` is `(1 + X) ^ (chromSubgraph G S).componentCount`.
-/
theorem gradedQDim_chromSummandDeg {α β : Type*} (G : Graph α β) [Finite V(G)]
    (S : Finset ↥E(G)) : gradedQDim (fun j ↦ ↥(chromSummandDeg G S j)) =
      (1 + Polynomial.X) ^ (chromSubgraph G S).componentCount := by
  let κ := (chromSubgraph G S).ConnectedComponent; let _ := Fintype.ofFinite κ
  rw [← gradedQDim_chromTensor κ (by rw [Graph.componentCount_def, Nat.card_eq_fintype_card]),
    gradedQDim_def, gradedQDim_def]
  exact finsum_congr fun j ↦ by
    rw [chromZRank_congr (LinearEquiv.ofEq _ _ (chromSummandDeg_eq_chromTensorDeg G S j))]

/-- The `q`-th chromatic cochain group $C^q(G(s)) = \bigoplus_{|S| = q} M^{\otimes k(G_S)}$. -/
abbrev chromCochainGroup {α β : Type*} (G : Graph α β) (q : ℕ) : Type _ :=
  ⨁ S : {S : Finset ↥E(G) // #S = q}, chromSummand G S.1
/-- Degree-`j` homogeneous summand $C^{q, j}(G(s))$ of `chromCochainGroup G q`. -/
abbrev chromCochainDeg {α β : Type*} (G : Graph α β) [Finite V(G)] (q j : ℕ) : Type _ :=
  ⨁ S : {S : Finset ↥E(G) // #S = q}, ↥(chromSummandDeg G S.1 j)
noncomputable instance instAddCommGroupChromSummandDeg {α β : Type*} (G : Graph α β)
    [Finite V(G)] (S : Finset ↥E(G)) (j : ℕ) : AddCommGroup ↥(chromSummandDeg G S j) :=
  Submodule.addCommGroup _
instance instModuleFiniteChromCochainGroup {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (q : ℕ) : Module.Finite ℤ (chromCochainGroup G q) :=
  let _ := Fintype.ofFinite {S : Finset ↥E(G) // #S = q}
  Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℤ _ _).symm
instance instModuleFiniteChromCochainDeg {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (q j : ℕ) : Module.Finite ℤ (chromCochainDeg G q j) :=
  let _ := Fintype.ofFinite {S : Finset ↥E(G) // #S = q}
  Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℤ _ _).symm

private lemma chromZRank_chromTensorDeg_eq_zero_of_gt {κ : Type*} [Fintype κ] {j : ℕ}
    (hj : Fintype.card κ < j) : chromZRank ↥(chromTensorDeg κ j) = 0 := by
  classical
  let M := (univ : Finset (κ → Bool)).sup chromTensorWeight
  have hq := congrArg (fun p : Polynomial ℝ ↦ p.coeff j) (gradedQDim_chromTensor κ rfl)
  rw [gradedQDim_eq_sum (S := range (max M j + 1)) fun i hi ↦ by
      rw [chromZRank_congr (chromTensorDegEquivFinsupp κ i), chromZRank_finsupp]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun a ↦ absurd
        (le_sup (f := chromTensorWeight) (mem_univ a.1))
        (by simp only [mem_range, not_lt] at hi; omega)⟩, ← Polynomial.lcoeff_apply, map_sum] at hq
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hq
  rw [sum_eq_single j (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij)
    (fun h ↦ absurd (mem_range.mpr (by omega)) h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hq
  have hdeg : ((1 + Polynomial.X : Polynomial ℝ) ^ Fintype.card κ).natDegree ≤ Fintype.card κ :=
    Polynomial.natDegree_pow_le.trans (by simp)
  exact Nat.cast_eq_zero.mp (hq.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)))

private lemma subsingleton_chromSummandDeg_of_gt {α β : Type*} (G : Graph α β)
    [Finite V(G)] (S : Finset ↥E(G)) {j : ℕ} (hj : V(G).ncard < j) :
    Subsingleton ↥(chromSummandDeg G S j) := by
  classical
  let κ := (chromSubgraph G S).ConnectedComponent; let _ := Fintype.ofFinite κ
  have hle : Fintype.card κ ≤ V(G).ncard := by
    rw [← Nat.card_eq_fintype_card, ← Graph.componentCount_def, ← vertexSet_chromSubgraph G S]
    exact (chromSubgraph G S).componentCount_le_ncard_vertexSet
  have hz := chromZRank_chromTensorDeg_eq_zero_of_gt (lt_of_le_of_lt hle hj)
  rw [chromZRank_congr (chromTensorDegEquivFinsupp κ j), chromZRank_finsupp] at hz
  have : IsEmpty {a : κ → Bool // chromTensorWeight a = j} := Fintype.card_eq_zero_iff.mp hz
  rw [chromSummandDeg_eq_chromTensorDeg]
  exact ⟨fun _ _ ↦ (chromTensorDegEquivFinsupp κ j).injective (Finsupp.ext fun a ↦ isEmptyElim a)⟩

private lemma chromZRank_chromSummandDeg_eq_zero_of_gt {α β : Type*} (G : Graph α β)
    [Finite V(G)] (S : Finset ↥E(G)) {j : ℕ} (hj : V(G).ncard < j) :
    chromZRank ↥(chromSummandDeg G S j) = 0 :=
  let _ := subsingleton_chromSummandDeg_of_gt G S hj; chromZRank_eq_zero_of_subsingleton _

private lemma chromZRank_chromCochainDeg_eq_zero_of_gt {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (q : ℕ) {j : ℕ} (hj : V(G).ncard < j) :
    chromZRank (chromCochainDeg G q j) = 0 := by
  let _ := Fintype.ofFinite {S : Finset ↥E(G) // #S = q}
  rw [chromZRank_directSum]
  exact sum_eq_zero fun S _ ↦ chromZRank_chromSummandDeg_eq_zero_of_gt G S.1 hj

/-- Graded dimension of $C^q(G(s))$ equals $\sum_{|S|=q} (1 + X)^{k(G_S)}$. -/
theorem gradedQDim_chromCochainDeg {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (q : ℕ) :
    gradedQDim (fun j ↦ chromCochainDeg G q j) =
      ∑ᶠ S : {S : Finset ↥E(G) // #S = q},
        (1 + Polynomial.X) ^ (chromSubgraph G S.1).componentCount := by
  classical
  let _ := Fintype.ofFinite {S : Finset ↥E(G) // #S = q}
  rw [finsum_eq_sum_of_fintype, gradedQDim_eq_sum (S := range (V(G).ncard + 1)) fun j hj ↦
    chromZRank_chromCochainDeg_eq_zero_of_gt G q (by simp at hj; omega)]
  simp_rw [fun j ↦ chromZRank_directSum (fun S : {S : Finset ↥E(G) // #S = q} ↦
    ↥(chromSummandDeg G S.1 j)), Nat.cast_sum, map_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun S _ ↦ by
    rw [← gradedQDim_chromSummandDeg G S.1, gradedQDim_eq_sum (S := range (V(G).ncard + 1))
      fun j hj ↦ chromZRank_chromSummandDeg_eq_zero_of_gt G S.1 (by simp at hj; omega)]

end CochainGroups

/-! ### 2. Component maps, tensor merge, coboundary, and Lemma 7.2 -/
section Coboundary

/-- Induced map on connected components for a subgraph inclusion `S₁ ⊆ S₂`. -/
noncomputable def compMap {α β : Type*} (G : Graph α β) {S₁ S₂ : Finset ↥E(G)} (hS : S₁ ⊆ S₂) :
    (chromSubgraph G S₁).ConnectedComponent → (chromSubgraph G S₂).ConnectedComponent :=
  Graph.ConnectedComponent.mapOfLE (chromSubgraph_mono G hS)

private lemma compMap_of {α β : Type*} (G : Graph α β) {S₁ S₂ : Finset ↥E(G)} (hS : S₁ ⊆ S₂)
    {x : α} (hx : x ∈ V(chromSubgraph G S₁)) :
    compMap G hS ((chromSubgraph G S₁).connectedComponentOf x hx) =
      (chromSubgraph G S₂).connectedComponentOf x (by simpa using hx) :=
  Graph.ConnectedComponent.mapOfLE_connectedComponentOf (chromSubgraph_mono G hS) hx

@[simp] theorem compMap_id {α β : Type*} (G : Graph α β) (S : Finset ↥E(G))
    (C : (chromSubgraph G S).ConnectedComponent) : compMap G (Subset.refl S) C = C := by
  rw [compMap, Graph.ConnectedComponent.mapOfLE_eq_iff]

theorem compMap_comp {α β : Type*} (G : Graph α β) {S₁ S₂ S₃ : Finset ↥E(G)}
    (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) (C : (chromSubgraph G S₁).ConnectedComponent) :
    compMap G h₂₃ (compMap G h₁₂ C) = compMap G (h₁₂.trans h₂₃) C := by
  obtain ⟨x, hx⟩ := C.property.nonempty; simp only [C.eq_connectedComponentOf hx, compMap_of]

theorem compMap_surjective {α β : Type*} (G : Graph α β) {S₁ S₂ : Finset ↥E(G)}
    (hS : S₁ ⊆ S₂) : Function.Surjective (compMap G hS) := fun D ↦ by
  obtain ⟨x, hx⟩ := D.property.nonempty
  exact ⟨(chromSubgraph G S₁).connectedComponentOf x
    (by simpa using D.property.le.vertexSet_mono hx),
    by rw [compMap_of, ← D.eq_connectedComponentOf hx]⟩

private theorem reachable_chromSubgraph_insert_cases {α β : Type*} {G : Graph α β}
    [DecidableEq ↥E(G)] {S : Finset ↥E(G)} {e₀ : ↥E(G)} {u v : α} (huv : G.IsLink e₀.1 u v)
    {x y : α} (hr : (chromSubgraph G (insert e₀ S)).Reachable x y) :
    (chromSubgraph G S).Reachable x y ∨
      ((chromSubgraph G S).Reachable x u ∧ (chromSubgraph G S).Reachable v y) ∨
      ((chromSubgraph G S).Reachable x v ∧ (chromSubgraph G S).Reachable u y) := by
  have hu : u ∈ V(chromSubgraph G S) := by simpa using huv.left_mem
  have hv : v ∈ V(chromSubgraph G S) := by simpa using huv.right_mem
  obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr
  induction p with
  | nil => exact Or.inl (Graph.Reachable.refl (by simpa using hx))
  | @cons a b c e he w ih =>
    rcases (chromSubgraph_isLink G (insert e₀ S) e a b).mp he with ⟨⟨d, hd, rfl⟩, hdab⟩
    rcases mem_insert.mp hd with rfl | hdS
    · rcases huv.eq_and_eq_or_eq_and_eq hdab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih (by simpa using hdab.right_mem) with h | ⟨hbu, hvy⟩ | ⟨hbv, huy⟩
      exacts [Or.inr (Or.inl ⟨.refl hu, h⟩), Or.inl (hbu.symm.trans hvy), Or.inl huy,
        Or.inr (Or.inr ⟨.refl hv, h⟩), Or.inl hvy, Or.inl (hbv.symm.trans huy)]
    · have hl := ((chromSubgraph_isLink G S d.1 a b).mpr ⟨⟨d, hdS, rfl⟩, hdab⟩).reachable
      rcases ih (by simpa using hdab.right_mem) with h | ⟨hbu, hvy⟩ | ⟨hbv, huy⟩
      exacts [Or.inl (hl.trans h), Or.inr (Or.inl ⟨hl.trans hbu, hvy⟩),
        Or.inr (Or.inr ⟨hl.trans hbv, huy⟩)]

/-- **Case 1**: when endpoints of `e₀` lie in the same component of `chromSubgraph G S`,
`compMap G (subset_insert e₀ S)` is bijective. -/
theorem compMap_insert_bijective_of_reachable {α β : Type*} (G : Graph α β)
    [DecidableEq ↥E(G)] {S : Finset ↥E(G)} {e₀ : ↥E(G)} {u v : α} (huv : G.IsLink e₀.1 u v)
    (hreach : (chromSubgraph G S).Reachable u v) :
    Function.Bijective (compMap G (subset_insert e₀ S)) := by
  refine ⟨fun C₁ C₂ hC ↦ ?_, compMap_surjective G (subset_insert e₀ S)⟩
  obtain ⟨x, hx₁⟩ := C₁.property.nonempty; obtain ⟨y, hy₂⟩ := C₂.property.nonempty
  rw [C₁.eq_connectedComponentOf hx₁, C₂.eq_connectedComponentOf hy₂, compMap_of, compMap_of,
    Graph.connectedComponentOf_eq_connectedComponentOf_iff] at hC
  rw [C₁.eq_connectedComponentOf hx₁, C₂.eq_connectedComponentOf hy₂,
    Graph.connectedComponentOf_eq_connectedComponentOf_iff
      (C₁.property.le.vertexSet_mono hx₁) (C₂.property.le.vertexSet_mono hy₂)]
  rcases reachable_chromSubgraph_insert_cases huv hC with h | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
  exacts [h, hxu.trans (hreach.trans hvy), hxv.trans (hreach.symm.trans huy)]

/-- **Case 2**: when endpoints of `e₀` lie in distinct components `cu ≠ cv` of
`chromSubgraph G S`, `compMap G (subset_insert e₀ S)` merges only `cu` and `cv` into `cw`. -/
theorem compMap_insert_merge_two_of_not_reachable {α β : Type*} (G : Graph α β)
    [DecidableEq ↥E(G)] {S : Finset ↥E(G)} {e₀ : ↥E(G)}
    [Fintype (chromSubgraph G S).ConnectedComponent]
    [DecidableEq (chromSubgraph G S).ConnectedComponent]
    [DecidableEq (chromSubgraph G (insert e₀ S)).ConnectedComponent]
    {u v : α} (huv : G.IsLink e₀.1 u v) (hnr : ¬ (chromSubgraph G S).Reachable u v) :
    let H₁ := chromSubgraph G S; let H₂ := chromSubgraph G (insert e₀ S)
    let cu := H₁.connectedComponentOf u (vertexSet_chromSubgraph G S ▸ huv.left_mem)
    let cv := H₁.connectedComponentOf v (vertexSet_chromSubgraph G S ▸ huv.right_mem)
    let cw := H₂.connectedComponentOf u (vertexSet_chromSubgraph G (insert e₀ S) ▸ huv.left_mem)
    cu ≠ cv ∧
      (univ.filter fun c : H₁.ConnectedComponent ↦ compMap G (subset_insert e₀ S) c = cw) =
        {cu, cv} ∧
      ∀ w' ≠ cw, ∃ c : H₁.ConnectedComponent,
        (univ.filter fun c₁ : H₁.ConnectedComponent ↦ compMap G (subset_insert e₀ S) c₁ = w') =
          {c} := by
  dsimp only
  have hu₁ : u ∈ V(chromSubgraph G S) := vertexSet_chromSubgraph G S ▸ huv.left_mem
  have hv₁ : v ∈ V(chromSubgraph G S) := vertexSet_chromSubgraph G S ▸ huv.right_mem
  have hu₂ : u ∈ V(chromSubgraph G (insert e₀ S)) :=
    vertexSet_chromSubgraph G (insert e₀ S) ▸ huv.left_mem
  let cu := (chromSubgraph G S).connectedComponentOf u hu₁
  let cv := (chromSubgraph G S).connectedComponentOf v hv₁
  let cw := (chromSubgraph G (insert e₀ S)).connectedComponentOf u hu₂
  have hne : cu ≠ cv :=
    fun h ↦ hnr ((Graph.connectedComponentOf_eq_connectedComponentOf_iff hu₁ hv₁).mp h)
  have hπu : compMap G (subset_insert e₀ S) cu = cw := compMap_of G _ hu₁
  have hπv : compMap G (subset_insert e₀ S) cv = cw := by
    rw [compMap_of, Graph.connectedComponentOf_eq_connectedComponentOf_iff _ hu₂]
    exact (Graph.IsLink.reachable (e := e₀.1) ((chromSubgraph_isLink G (insert e₀ S) e₀.1 u v).mpr
      ⟨⟨e₀, mem_insert_self _ _, rfl⟩, huv⟩)).symm
  have hker (c₁ c₂ : (chromSubgraph G S).ConnectedComponent)
      (hπ : compMap G (subset_insert e₀ S) c₁ = compMap G (subset_insert e₀ S) c₂) :
      c₁ = c₂ ∨ (c₁ = cu ∧ c₂ = cv) ∨ (c₁ = cv ∧ c₂ = cu) := by
    obtain ⟨x, hx₁⟩ := c₁.property.nonempty; obtain ⟨y, hy₂⟩ := c₂.property.nonempty
    have hc₁ := c₁.eq_connectedComponentOf hx₁; have hc₂ := c₂.eq_connectedComponentOf hy₂
    rw [hc₁, hc₂, compMap_of, compMap_of, Graph.connectedComponentOf_eq_connectedComponentOf_iff]
      at hπ
    have heq {a b : α} (ha : a ∈ V(chromSubgraph G S)) (hb : b ∈ V(chromSubgraph G S))
        (hab : (chromSubgraph G S).Reachable a b) :
        (chromSubgraph G S).connectedComponentOf a ha =
          (chromSubgraph G S).connectedComponentOf b hb :=
      (Graph.connectedComponentOf_eq_connectedComponentOf_iff ha hb).mpr hab
    rcases reachable_chromSubgraph_insert_cases huv hπ with hxy | ⟨hxu, hvy⟩ | ⟨hxv, huy⟩
    exacts [Or.inl (hc₁.trans ((heq _ _ hxy).trans hc₂.symm)),
      Or.inr (Or.inl ⟨hc₁.trans (heq _ hu₁ hxu), hc₂.trans (heq _ hv₁ hvy.symm)⟩),
      Or.inr (Or.inr ⟨hc₁.trans (heq _ hv₁ hxv), hc₂.trans (heq _ hu₁ huy.symm)⟩)]
  refine ⟨hne, ?_, fun w' hw' ↦ ?_⟩
  · ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hc ↦ ?_, by rintro (rfl | rfl) <;> [exact hπu; exact hπv]⟩
    rcases hker c cu (hc.trans hπu.symm) with rfl | ⟨rfl, hc'⟩ | ⟨rfl, _⟩
    exacts [Or.inl rfl, absurd hc' hne, Or.inr rfl]
  · obtain ⟨c, hc⟩ := compMap_surjective G (subset_insert e₀ S) w'
    refine ⟨c, ?_⟩; ext c₁; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun hc₁ ↦ ?_, fun hc₁ ↦ hc₁ ▸ hc⟩
    rcases hker c₁ c (hc₁.trans hc.symm) with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [rfl, absurd (hc₁.symm.trans hπu) hw', absurd (hc₁.symm.trans hπv) hw']

private lemma prod_filter_update {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [DecidableEq κ₂] (π : κ₁ → κ₂) (x : κ₁ → ChromAlgM) (i : κ₁) (m : ChromAlgM) :
    (fun c₂ ↦ ∏ c₁ ∈ univ.filter (fun c₁ ↦ π c₁ = c₂), Function.update x i m c₁) =
      Function.update (fun c₂ ↦ ∏ c₁ ∈ (univ.filter fun c₁ ↦ π c₁ = c₂).erase i, x c₁)
        (π i) (m * ∏ c₁ ∈ (univ.filter fun c₁ ↦ π c₁ = π i).erase i, x c₁) := by
  funext c₂; by_cases hc : c₂ = π i
  · subst hc; have hi : i ∈ univ.filter (fun c₁ ↦ π c₁ = π i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [Function.update_self, ← mul_prod_erase _ _ hi, Function.update_self]
    exact congrArg (m * ·) <| prod_congr rfl fun j hj ↦
      Function.update_of_ne (ne_of_mem_erase hj) _ x
  · rw [Function.update_of_ne hc]
    exact prod_congr (erase_eq_of_notMem fun h ↦ hc (mem_filter.mp h).2.symm).symm
      fun j hj ↦ Function.update_of_ne (ne_of_mem_erase hj) _ x

/-- Fiberwise product merge map `M^{\otimes \kappa_1} \to M^{\otimes \kappa_2}` induced by
`π : κ₁ → κ₂`. -/
noncomputable def chromTensorMerge {κ₁ κ₂ : Type*} [Fintype κ₁] (π : κ₁ → κ₂) :
    (⨂[ℤ] (_ : κ₁), ChromAlgM) →ₗ[ℤ] (⨂[ℤ] (_ : κ₂), ChromAlgM) := by
  let _ := Classical.decEq κ₁; let _ := Classical.decEq κ₂
  refine PiTensorProduct.lift
    { toFun := fun x ↦ ⨂ₜ[ℤ] c₂, ∏ c₁ ∈ univ.filter (fun c₁ ↦ π c₁ = c₂), x c₁
      map_update_add' := fun x i m₁ m₂ ↦ by
        simp_rw [prod_filter_update, add_mul]
        exact (PiTensorProduct.tprod ℤ (s := fun _ : κ₂ ↦ ChromAlgM)).map_update_add _ (π i) _ _
      map_update_smul' := fun x i r m ↦ by
        simp_rw [prod_filter_update, smul_mul_assoc]
        exact (PiTensorProduct.tprod ℤ (s := fun _ : κ₂ ↦ ChromAlgM)).map_update_smul
          _ (π i) r _ }

@[simp] theorem chromTensorMerge_tprod {κ₁ κ₂ : Type*} [Fintype κ₁]
    [DecidableEq κ₂] (π : κ₁ → κ₂) (x : κ₁ → ChromAlgM) :
    chromTensorMerge π (⨂ₜ[ℤ] c₁, x c₁) =
      ⨂ₜ[ℤ] c₂, ∏ c₁ ∈ univ.filter (fun c₁ ↦ π c₁ = c₂), x c₁ := by
  unfold chromTensorMerge; rw [PiTensorProduct.lift.tprod]
  exact congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₂ ↦
    prod_congr (by ext c₁; simp) fun _ _ ↦ rfl

@[simp] theorem chromTensorMerge_id {κ : Type*} [Fintype κ] :
    chromTensorMerge (id : κ → κ) = LinearMap.id := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
  change chromTensorMerge id (⨂ₜ[ℤ] c, x c) = ⨂ₜ[ℤ] c, x c; rw [chromTensorMerge_tprod]
  exact congrArg (PiTensorProduct.tprod ℤ) <| funext fun c ↦ by
    rw [show (univ.filter fun c₁ : κ ↦ id c₁ = c) = {c} by ext c₁; simp [eq_comm], prod_singleton]

theorem chromTensorMerge_comp {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂]
    (π₁₂ : κ₁ → κ₂) (π₂₃ : κ₂ → κ₃) :
    (chromTensorMerge π₂₃).comp (chromTensorMerge π₁₂) = chromTensorMerge (π₂₃ ∘ π₁₂) := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
  change chromTensorMerge π₂₃ (chromTensorMerge π₁₂ (⨂ₜ[ℤ] c₁, x c₁)) =
    chromTensorMerge (π₂₃ ∘ π₁₂) (⨂ₜ[ℤ] c₁, x c₁)
  rw [chromTensorMerge_tprod, chromTensorMerge_tprod, chromTensorMerge_tprod]
  refine congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₃ ↦ ?_
  rw [show (univ.filter fun c₁ : κ₁ ↦ (π₂₃ ∘ π₁₂) c₁ = c₃) =
      (univ.filter fun c₂ : κ₂ ↦ π₂₃ c₂ = c₃).biUnion
        (fun c₂ ↦ univ.filter fun c₁ : κ₁ ↦ π₁₂ c₁ = c₂) by ext c₁; simp, prod_biUnion]
  exact fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)

/-- **Case 1** specialization for equivalences and arbitrary bijections. -/
theorem chromTensorMerge_equiv {κ₁ κ₂ : Type*} [Fintype κ₁]
    (e : κ₁ ≃ κ₂) (x : κ₁ → ChromAlgM) :
    chromTensorMerge (⇑e) (⨂ₜ[ℤ] c₁, x c₁) = ⨂ₜ[ℤ] c₂, x (e.symm c₂) := by
  classical
  rw [chromTensorMerge_tprod]; exact congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₂ ↦ by
    rw [show (univ.filter fun c₁ : κ₁ ↦ e c₁ = c₂) = {e.symm c₂} by
      ext c₁; simp [e.eq_symm_apply.symm], prod_singleton]

theorem chromTensorMerge_of_bijective {κ₁ κ₂ : Type*} [Fintype κ₁]
    {π : κ₁ → κ₂} (hπ : Function.Bijective π) (x : κ₁ → ChromAlgM) :
    chromTensorMerge π (⨂ₜ[ℤ] c₁, x c₁) = ⨂ₜ[ℤ] c₂, x ((Equiv.ofBijective π hπ).symm c₂) :=
  chromTensorMerge_equiv (Equiv.ofBijective π hπ) x

/-- **Case 2** specialization: merging two distinct factors `u ≠ v` at `w`. -/
theorem chromTensorMerge_of_merge_two {κ₁ κ₂ : Type*} [Fintype κ₁]
    [DecidableEq κ₁] [DecidableEq κ₂] (π : κ₁ → κ₂) {u v : κ₁} {w : κ₂} (huv : u ≠ v)
    (hw : univ.filter (fun c₁ ↦ π c₁ = w) = {u, v})
    (f : κ₂ → κ₁) (hf : ∀ w' ≠ w, univ.filter (fun c₁ ↦ π c₁ = w') = {f w'})
    (x : κ₁ → ChromAlgM) :
    chromTensorMerge π (⨂ₜ[ℤ] c₁, x c₁) =
      ⨂ₜ[ℤ] w', if w' = w then x u * x v else x (f w') := by
  rw [chromTensorMerge_tprod]; refine congrArg (PiTensorProduct.tprod ℤ) <| funext fun w' ↦ ?_
  split_ifs with hww
  · subst hww; rw [hw, prod_pair huv]
  · rw [hf w' hww, prod_singleton]

/-- Basis multiplication check for Case 2 (`m(1⊗1)=1`, `m(1⊗x)=m(x⊗1)=x`, `m(x⊗x)=0`). -/
theorem chromTensorMerge_of_merge_two_basis {κ₁ κ₂ : Type*} [Fintype κ₁]
    [DecidableEq κ₁] [DecidableEq κ₂] (π : κ₁ → κ₂) {u v : κ₁} {w : κ₂} (huv : u ≠ v)
    (hw : univ.filter (fun c₁ ↦ π c₁ = w) = {u, v})
    (f : κ₂ → κ₁) (hf : ∀ w' ≠ w, univ.filter (fun c₁ ↦ π c₁ = w') = {f w'})
    (a : κ₁ → Bool) :
    chromTensorMerge π (⨂ₜ[ℤ] c₁, chromAlgMBasis (a c₁)) =
      if a u && a v then 0
      else ⨂ₜ[ℤ] w', chromAlgMBasis (if w' = w then a u || a v else a (f w')) := by
  rw [chromTensorMerge_of_merge_two π huv hw f hf]
  split_ifs with hboth
  · exact (PiTensorProduct.tprod ℤ).map_coord_zero w (by simp [chromAlgMBasis_mul, hboth])
  · exact congrArg (PiTensorProduct.tprod ℤ) <| funext fun w' ↦ by
      split_ifs <;> simp [chromAlgMBasis_mul, hboth]

private lemma chromAlgMX_pow_eq (n : ℕ) : (chromAlgMX ^ n : ChromAlgM) =
    if n = 0 then chromAlgMBasis false else if n = 1 then chromAlgMBasis true else 0 := by
  rcases n with _ | _ | k
  · simp
  · simp
  · have h2 : chromAlgMX * chromAlgMX = 0 := by simpa [sq] using chromAlgMX_sq
    simp [pow_add, mul_assoc, h2]

private lemma chromTensorWeight_eq_card_filter {κ : Type*} [Fintype κ] (a : κ → Bool) :
    chromTensorWeight a = #(univ.filter fun c ↦ a c = true) :=
  chromTensorWeight_def a

/-- `chromTensorMerge π` preserves the homogeneous grading `chromTensorDeg` for any `π`. -/
theorem chromTensorMerge_mem_deg {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (π : κ₁ → κ₂) {j : ℕ} {x : ⨂[ℤ] (_ : κ₁), ChromAlgM} (hx : x ∈ chromTensorDeg κ₁ j) :
    chromTensorMerge π x ∈ chromTensorDeg κ₂ j := by
  classical
  have hbasis (a : κ₁ → Bool) (ha : chromTensorWeight a = j) :
      chromTensorMerge π (⨂ₜ[ℤ] c₁, chromAlgMBasis (a c₁)) ∈ chromTensorDeg κ₂ j := by
    rw [chromTensorMerge_tprod]
    let F : κ₂ → Finset κ₁ := fun c₂ ↦ univ.filter fun c₁ ↦ π c₁ = c₂ ∧ a c₁ = true
    have hprod (c₂ : κ₂) : (∏ c₁ ∈ univ.filter (fun c₁ ↦ π c₁ = c₂), chromAlgMBasis (a c₁)) =
        chromAlgMX ^ #(F c₂) := by
      rw [← prod_filter_mul_prod_filter_not (univ.filter fun c₁ ↦ π c₁ = c₂) (a · = true),
        show (univ.filter fun c₁ ↦ π c₁ = c₂).filter (a · = true) = F c₂ by ext; simp [F],
        show (∏ c₁ ∈ F c₂, chromAlgMBasis (a c₁)) = chromAlgMX ^ #(F c₂) by
          rw [← prod_const (s := F c₂) chromAlgMX]
          exact prod_congr rfl fun c₁ hc₁ ↦ by simp [(mem_filter.mp hc₁).2.2],
        prod_eq_one fun c₁ hc₁ ↦ by simp [(Bool.eq_false_iff.mpr (mem_filter.mp hc₁).2)], mul_one]
    simp_rw [hprod, chromAlgMX_pow_eq]
    by_cases hle : ∀ c₂ : κ₂, #(F c₂) ≤ 1
    · let b : κ₂ → Bool := fun c₂ ↦ decide (#(F c₂) = 1)
      have hb : chromTensorWeight b = j := by
        have hsum : ∑ c₂ : κ₂, #(F c₂) = #(univ.filter fun c₁ ↦ a c₁ = true) := by
          rw [← card_biUnion fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
            hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)]
          congr 1; ext; simp [F]
        rw [← ha, chromTensorWeight_eq_card_filter, chromTensorWeight_eq_card_filter, ← hsum,
          card_filter]
        refine sum_congr rfl fun c₂ _ ↦ ?_
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle c₂) with h0 | h1 <;> simp [b, *]
      rw [← hb]; convert tprod_basis_mem_chromTensorDeg b using 3; rename_i c₂
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle c₂) with h0 | h1 <;> simp [b, *]
    · push Not at hle; obtain ⟨c₂, hc₂⟩ := hle
      rw [(PiTensorProduct.tprod ℤ).map_coord_zero c₂
        (by simp [show #(F c₂) ≠ 0 by omega, show #(F c₂) ≠ 1 by omega])]
      exact zero_mem _
  have hdecomp : x = ∑ a ∈ (chromTensorEquivFinsupp κ₁ x).support,
      (chromTensorEquivFinsupp κ₁ x a) • (⨂ₜ[ℤ] c₁, chromAlgMBasis (a c₁)) := by
    apply (chromTensorEquivFinsupp κ₁).injective; rw [map_sum]
    simp_rw [map_smul, ← chromTensorEquivFinsupp_symm_single, LinearEquiv.apply_symm_apply,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.sum_single (chromTensorEquivFinsupp κ₁ x)).symm
  rw [hdecomp, map_sum]; refine Submodule.sum_mem _ fun a ha ↦ ?_; rw [map_smul]
  exact Submodule.smul_mem _ _ (hbasis a <| by
    by_contra hne; exact Finsupp.mem_support_iff.mp ha ((mem_chromTensorDeg_iff.mp hx) a hne))

/-- Sign `(-1) ^ #{e' ∈ S | s e' < s e₀}` in the chromatic coboundary formula. -/
def chromEdgeSign {α β Ω : Type*} [LinearOrder Ω] {G : Graph α β} (s : ↥E(G) ≃ Ω)
    (S : Finset ↥E(G)) (e₀ : ↥E(G)) : ℤ := by
  classical exact (-1 : ℤ) ^ #(S.filter fun e' ↦ s e' < s e₀)

theorem chromEdgeSign_eq {α β Ω : Type*} [LinearOrder Ω] {G : Graph α β} (s : ↥E(G) ≃ Ω)
    (S : Finset ↥E(G)) (e₀ : ↥E(G)) :
    chromEdgeSign s S e₀ = (-1 : ℤ) ^ #(S.filter fun e' ↦ s e' < s e₀) := by
  unfold chromEdgeSign; congr 1

/-- Single-edge merge map
$\widetilde{d}_\epsilon : M^{\otimes k(G_S)} \to M^{\otimes k(G_{S \cup \{e₀\}})}$. -/
noncomputable def chromEdgeDiff {α β : Type*} (G : Graph α β) [DecidableEq ↥E(G)]
    [Finite V(G)] (S : Finset ↥E(G)) (e₀ : ↥E(G)) :
    chromSummand G S →ₗ[ℤ] chromSummand G (insert e₀ S) := by
  classical
  let _ : Fintype (chromSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (chromSubgraph G (insert e₀ S)).ConnectedComponent := Fintype.ofFinite _
  exact chromTensorMerge (compMap G (subset_insert e₀ S))

theorem chromEdgeDiff_mem_deg {α β : Type*} (G : Graph α β) [DecidableEq ↥E(G)]
    [Finite V(G)] (S : Finset ↥E(G)) (e₀ : ↥E(G)) {j : ℕ} {x : chromSummand G S}
    (hx : x ∈ chromSummandDeg G S j) :
    chromEdgeDiff G S e₀ x ∈ chromSummandDeg G (insert e₀ S) j := by
  classical
  let _ : Fintype (chromSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (chromSubgraph G (insert e₀ S)).ConnectedComponent := Fintype.ofFinite _
  rw [chromSummandDeg_eq_chromTensorDeg] at hx ⊢; unfold chromEdgeDiff
  simpa using chromTensorMerge_mem_deg (compMap G (subset_insert e₀ S)) hx

/-- Homogeneous degree-`j` restriction of `chromEdgeDiff`. -/
noncomputable def chromEdgeDiffDeg {α β : Type*} (G : Graph α β) [DecidableEq ↥E(G)]
    [Finite V(G)] (S : Finset ↥E(G)) (e₀ : ↥E(G)) (j : ℕ) :
    ↥(chromSummandDeg G S j) →ₗ[ℤ] ↥(chromSummandDeg G (insert e₀ S) j) :=
  (chromEdgeDiff G S e₀).restrict fun _ hx ↦ chromEdgeDiff_mem_deg G S e₀ hx

@[simp] theorem coe_chromEdgeDiffDeg_apply {α β : Type*} (G : Graph α β)
    [DecidableEq ↥E(G)] [Finite V(G)] (S : Finset ↥E(G)) (e₀ : ↥E(G)) (j : ℕ)
    (x : ↥(chromSummandDeg G S j)) :
    ((chromEdgeDiffDeg G S e₀ j x : chromSummand G (insert e₀ S))) =
      chromEdgeDiff G S e₀ x.1 := by rfl

/-- The `q`-th chromatic coboundary operator $d^q : C^q(G(s)) \to C^{q+1}(G(s))$. -/
noncomputable def chromDifferential {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (q : ℕ) :
    chromCochainGroup G q →ₗ[ℤ] chromCochainGroup G (q + 1) := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite ↥E(G)
  refine DirectSum.toModule ℤ {S : Finset ↥E(G) // #S = q} (chromCochainGroup G (q + 1)) fun S ↦
    ∑ e₀ : {e₀ : ↥E(G) // e₀ ∉ S.1}, chromEdgeSign s S.1 e₀.1 •
      ((DirectSum.lof ℤ {T : Finset ↥E(G) // #T = q + 1} (fun T ↦ chromSummand G T.1)
        ⟨insert e₀.1 S.1, by rw [card_insert_of_notMem e₀.2, S.2]⟩).comp
        (chromEdgeDiff G S.1 e₀.1))

private lemma lof_chromTensorMerge_congr {α β : Type*} (G : Graph α β) {q : ℕ}
    [DecidableEq {T : Finset ↥E(G) // #T = q}] {S T₁ T₂ : Finset ↥E(G)} (hT : T₁ = T₂)
    (hS₁ : S ⊆ T₁) (hS₂ : S ⊆ T₂) (hcard₁ : #T₁ = q) (hcard₂ : #T₂ = q)
    [Fintype (chromSubgraph G S).ConnectedComponent] (x : chromSummand G S) :
    DirectSum.lof ℤ {T : Finset ↥E(G) // #T = q} (fun T ↦ chromSummand G T.1)
        ⟨T₁, hcard₁⟩ (chromTensorMerge (compMap G hS₁) x) =
      DirectSum.lof ℤ {T : Finset ↥E(G) // #T = q} (fun T ↦ chromSummand G T.1)
        ⟨T₂, hcard₂⟩ (chromTensorMerge (compMap G hS₂) x) := by subst hT; congr 2

private lemma chromEdgeSign_insert_lt_opp {α β Ω : Type*} [LinearOrder Ω] {G : Graph α β}
    [DecidableEq ↥E(G)] (s : ↥E(G) ≃ Ω) {S : Finset ↥E(G)} {e₁ e₂ : ↥E(G)} (he₁ : e₁ ∉ S)
    (hlt : s e₁ < s e₂) :
    chromEdgeSign s S e₁ * chromEdgeSign s (insert e₁ S) e₂ =
      -(chromEdgeSign s S e₂ * chromEdgeSign s (insert e₂ S) e₁) := by
  classical
  have h1 : #((insert e₁ S).filter fun e' ↦ s e' < s e₂) =
      #(S.filter fun e' ↦ s e' < s e₂) + 1 := by
    rw [filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      card_insert_of_notMem fun h ↦ he₁ (mem_filter.mp h).1]
  have h2 : #((insert e₂ S).filter fun e' ↦ s e' < s e₁) =
      #(S.filter fun e' ↦ s e' < s e₁) := by
    rw [filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hlt)]
  simp only [chromEdgeSign_eq]; rw [h1, h2, pow_succ]; ring

private lemma chromEdgeDiff_comp_chromEdgeDiff {α β : Type*} (G : Graph α β)
    [DecidableEq ↥E(G)] [Finite V(G)] (S : Finset ↥E(G)) (e₁ e₂ : ↥E(G))
    [Fintype (chromSubgraph G S).ConnectedComponent] :
    (chromEdgeDiff G (insert e₁ S) e₂).comp (chromEdgeDiff G S e₁) =
      chromTensorMerge (compMap G ((subset_insert e₁ S).trans
        (subset_insert e₂ (insert e₁ S)))) := by
  classical
  let _ : Fintype (chromSubgraph G (insert e₁ S)).ConnectedComponent := Fintype.ofFinite _
  unfold chromEdgeDiff; convert (chromTensorMerge_comp (compMap G (subset_insert e₁ S))
    (compMap G (subset_insert e₂ (insert e₁ S)))).trans _
  congr 1; funext c; exact compMap_comp G _ _ c

private lemma sum_subtype_eq {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (g : {x : α // p x} → M) (h : α → M)
    (hg : ∀ x : {x : α // p x}, g x = h x.1) (h0 : ∀ x, ¬ p x → h x = 0) :
    (∑ x : {x : α // p x}, g x) = ∑ x : α, h x := by
  classical
  rw [← sum_subset (subset_univ (univ.filter p)) fun x _ hx ↦ h0 x (by simpa using hx),
    ← sum_coe_sort (univ.filter p)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun x ↦ hg x

private lemma sum_antisymm_pairs_eq_zero {α Ω M : Type*} [Fintype α] [LinearOrder Ω]
    [AddCommGroup M] (s : α ≃ Ω) (f : α → α → M) (hdiag : ∀ a, f a a = 0)
    (hanti : ∀ a b, s a < s b → f a b + f b a = 0) : ∑ a : α, ∑ b : α, f a b = 0 := by
  classical
  have hsplit : (∑ a : α, ∑ b : α, f a b) = (∑ a, ∑ b, if s a < s b then f a b else 0) +
      ∑ a, ∑ b, if s b < s a then f a b else 0 := by
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy (s a) (s b) with h | h | h
    · simp [h, not_lt_of_gt h]
    · obtain rfl := s.injective h; simp [hdiag]
    · simp [h, not_lt_of_gt h]
  rw [hsplit, sum_comm (f := fun a b ↦ if s b < s a then f a b else 0), ← sum_add_distrib]
  exact sum_eq_zero fun a _ ↦ by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun b _ ↦ by split_ifs with h <;> [exact hanti a b h; exact add_zero 0]

/-- **Lemma 7.2 (2)**: $d^{q+1} \circ d^q = 0$. -/
theorem chromDifferential_comp_chromDifferential {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (q : ℕ) :
    (chromDifferential G s (q + 1)).comp (chromDifferential G s q) = 0 := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite ↥E(G)
  let _ (T : Finset ↥E(G)) : Fintype (chromSubgraph G T).ConnectedComponent := Fintype.ofFinite _
  refine DirectSum.linearMap_ext ℤ fun S ↦ LinearMap.ext fun x ↦ ?_
  have hlof {k : ℕ} (T : {T : Finset ↥E(G) // #T = k}) (y : chromSummand G T.1) :
      chromDifferential G s k
          (DirectSum.lof ℤ {T : Finset ↥E(G) // #T = k} (fun T ↦ chromSummand G T.1) T y) =
        ∑ e₀ : {e₀ : ↥E(G) // e₀ ∉ T.1}, chromEdgeSign s T.1 e₀.1 •
          DirectSum.lof ℤ {U : Finset ↥E(G) // #U = k + 1} (fun U ↦ chromSummand G U.1)
            ⟨insert e₀.1 T.1, by rw [card_insert_of_notMem e₀.2, T.2]⟩
            (chromEdgeDiff G T.1 e₀.1 y) := by
    unfold chromDifferential; rw [DirectSum.toModule_lof]; simp
  change chromDifferential G s (q + 1) (chromDifferential G s q
    (DirectSum.lof ℤ {S : Finset ↥E(G) // #S = q} (fun S ↦ chromSummand G S.1) S x)) = 0
  rw [hlof, map_sum]; simp_rw [map_smul, hlof, smul_sum, smul_smul]
  let term : ↥E(G) → ↥E(G) → chromCochainGroup G (q + 2) := fun e₁ e₂ ↦
    if h : e₁ ∉ S.1 ∧ e₂ ∉ S.1 ∧ e₁ ≠ e₂ then
      (chromEdgeSign s S.1 e₁ * chromEdgeSign s (insert e₁ S.1) e₂) •
        DirectSum.lof ℤ {U : Finset ↥E(G) // #U = q + 2} (fun U ↦ chromSummand G U.1)
          ⟨insert e₂ (insert e₁ S.1), by
            rw [card_insert_of_notMem (by simp [h.2.1, h.2.2.symm]),
              card_insert_of_notMem h.1, S.2]⟩
          (chromTensorMerge (compMap G ((subset_insert e₁ S.1).trans
            (subset_insert e₂ (insert e₁ S.1)))) x)
    else 0
  rw [sum_subtype_eq (· ∉ S.1) _ (fun e₁ ↦ ∑ e₂ : ↥E(G), term e₁ e₂)
    (fun ⟨e₁, he₁⟩ ↦ sum_subtype_eq (· ∉ insert e₁ S.1) _ (term e₁)
      (fun ⟨e₂, he₂⟩ ↦ by
        have hp : e₁ ∉ S.1 ∧ e₂ ∉ S.1 ∧ e₁ ≠ e₂ :=
          ⟨he₁, fun h ↦ he₂ (mem_insert_of_mem h), fun h ↦ he₂ (h ▸ mem_insert_self _ _)⟩
        dsimp only [term]; split_ifs
        rw [← LinearMap.comp_apply (chromEdgeDiff G (insert e₁ S.1) e₂),
          chromEdgeDiff_comp_chromEdgeDiff])
      (fun e₂ he₂ ↦ by
        have hn : ¬ (e₁ ∉ S.1 ∧ e₂ ∉ S.1 ∧ e₁ ≠ e₂) := fun h ↦ he₂ (by simp [h.2.1, h.2.2.symm])
        dsimp only [term]; split_ifs; rfl))
    (fun e₁ he₁ ↦ sum_eq_zero fun e₂ _ ↦ by
      have hn : ¬ (e₁ ∉ S.1 ∧ e₂ ∉ S.1 ∧ e₁ ≠ e₂) := fun h ↦ he₁ h.1
      dsimp only [term]; split_ifs; rfl)]
  refine sum_antisymm_pairs_eq_zero s term (fun e ↦ by simp [term]) fun e₁ e₂ hlt ↦ ?_
  dsimp only [term]; split_ifs <;> try exact add_zero 0
  · rename_i h1 _
    rw [lof_chromTensorMerge_congr G (insert_comm e₂ e₁ S.1)
      ((subset_insert e₁ S.1).trans (subset_insert e₂ (insert e₁ S.1)))
      ((subset_insert e₂ S.1).trans (subset_insert e₁ (insert e₂ S.1))) _
      (by rw [card_insert_of_notMem (by simp [h1.1, h1.2.2]), card_insert_of_notMem h1.2.1, S.2]) x,
      chromEdgeSign_insert_lt_opp s h1.1 hlt, neg_smul, neg_add_cancel]
  · rename_i h1 h2; exact absurd ⟨h1.2.1, h1.1, h1.2.2.symm⟩ h2
  · rename_i h1 h2; exact absurd ⟨h2.2.1, h2.1, h2.2.2.symm⟩ h1

/-- Degree-`j` restriction of the chromatic coboundary operator $d^q : C^{q,j} \to C^{q+1,j}$. -/
noncomputable def chromDifferentialDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j q : ℕ) :
    chromCochainDeg G q j →ₗ[ℤ] chromCochainDeg G (q + 1) j := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite ↥E(G)
  refine DirectSum.toModule ℤ {S : Finset ↥E(G) // #S = q} (chromCochainDeg G (q + 1) j) fun S ↦
    ∑ e₀ : {e₀ : ↥E(G) // e₀ ∉ S.1}, chromEdgeSign s S.1 e₀.1 •
      ((DirectSum.lof ℤ {T : Finset ↥E(G) // #T = q + 1} (fun T ↦ ↥(chromSummandDeg G T.1 j))
        ⟨insert e₀.1 S.1, by rw [card_insert_of_notMem e₀.2, S.2]⟩).comp
        (chromEdgeDiffDeg G S.1 e₀.1 j))

/-- Canonical inclusion `C^{q, j}(G(s)) → C^q(G(s))`. -/
noncomputable def degToCochain {α β : Type*} (G : Graph α β) [Finite V(G)] (q j : ℕ) :
    chromCochainDeg G q j →ₗ[ℤ] chromCochainGroup G q :=
  DirectSum.lmap fun S ↦ (chromSummandDeg G S.1 j).subtype

theorem degToCochain_injective {α β : Type*} (G : Graph α β) [Finite V(G)] (q j : ℕ) :
    Function.Injective (degToCochain G q j) := by
  rw [degToCochain, DirectSum.lmap_injective]; exact fun S ↦ Submodule.subtype_injective _

/-- **Lemma 7.2 (1)**: `chromDifferential` preserves homogeneous degree `j`. -/
theorem degToCochain_comp_chromDifferentialDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j q : ℕ) :
    (chromDifferential G s q).comp (degToCochain G q j) =
      (degToCochain G (q + 1) j).comp (chromDifferentialDeg G s j q) := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite ↥E(G)
  refine DirectSum.linearMap_ext ℤ fun S ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply]; unfold degToCochain chromDifferential chromDifferentialDeg
  simp only [DirectSum.lmap_lof, Submodule.coe_subtype, DirectSum.toModule_lof,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul,
    coe_chromEdgeDiffDeg_apply]

/-- **Lemma 7.2 (2)** on each degree-`j` subcomplex: $d^{q+1} \circ d^q = 0$. -/
theorem chromDifferentialDeg_comp_chromDifferentialDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j q : ℕ) :
    (chromDifferentialDeg G s j (q + 1)).comp (chromDifferentialDeg G s j q) = 0 := by
  refine LinearMap.ext fun x ↦ degToCochain_injective G (q + 2) j ?_
  have hq1 := LinearMap.congr_fun (degToCochain_comp_chromDifferentialDeg G s j (q + 1))
    (chromDifferentialDeg G s j q x)
  have hq := LinearMap.congr_fun (degToCochain_comp_chromDifferentialDeg G s j q) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at hq1 hq ⊢
  rw [← hq1, ← hq]
  exact LinearMap.congr_fun (chromDifferential_comp_chromDifferential G s q) (degToCochain G q j x)

end Coboundary

/-! ### 3. Cochain complex, cohomology, Euler--Poincaré, and weighted graded dimensions -/
section ComplexAndEuler

private noncomputable def chromCochainComplexNat {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun q ↦ ModuleCat.of ℤ (chromCochainGroup G q))
    (fun q ↦ ModuleCat.ofHom (chromDifferential G s q))
    (fun q ↦ ModuleCat.hom_ext (chromDifferential_comp_chromDifferential G s q))

private noncomputable def chromCochainComplexDegNat {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j : ℕ) :
    CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun q ↦ ModuleCat.of ℤ (chromCochainDeg G q j))
    (fun q ↦ ModuleCat.ofHom (chromDifferentialDeg G s j q))
    (fun q ↦ ModuleCat.hom_ext (chromDifferentialDeg_comp_chromDifferentialDeg G s j q))

/-- Chromatic cochain complex $(C^\bullet(G(s)), d^\bullet)$ in `CochainComplex (ModuleCat ℤ) ℤ`.
-/
noncomputable def chromCochainComplex {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    CochainComplex (ModuleCat ℤ) ℤ :=
  (chromCochainComplexNat G s).extend ComplexShape.embeddingUpNat

/-- Degree-`j` chromatic cochain subcomplex $(C^{\bullet, j}(G(s)), d^\bullet)$. -/
noncomputable def chromCochainComplexDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j : ℕ) :
    CochainComplex (ModuleCat ℤ) ℤ :=
  (chromCochainComplexDegNat G s j).extend ComplexShape.embeddingUpNat

private lemma isEmpty_finset_card_of_gt {α β : Type*} (G : Graph α β) [Finite E(G)]
    {q : ℕ} (hq : E(G).ncard < q) : IsEmpty {S : Finset ↥E(G) // #S = q} :=
  let _ := Fintype.ofFinite ↥E(G)
  ⟨fun S ↦ by
    have h1 : #S.1 ≤ Fintype.card ↥E(G) := S.1.card_le_univ
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1; omega⟩

private lemma extend_isStrictlyLE (K : CochainComplex (ModuleCat ℤ) ℕ) (N : ℕ)
    (hK : ∀ n : ℕ, N < n → Subsingleton (K.X n)) :
    CochainComplex.IsStrictlyLE (K.extend ComplexShape.embeddingUpNat) (N : ℤ) :=
  (CochainComplex.isStrictlyLE_iff _ (N : ℤ)).2 fun n hn ↦ by
    lift n to ℕ using (by omega)
    exact (ModuleCat.isZero_iff_subsingleton.mpr (hK n (by omega))).of_iso
      (K.extendXIso ComplexShape.embeddingUpNat (by simp : ComplexShape.embeddingUpNat.f n = n))

private lemma extend_moduleFinite (K : CochainComplex (ModuleCat ℤ) ℕ)
    (hK : ∀ n : ℕ, Module.Finite ℤ (K.X n)) (n : ℤ) :
    Module.Finite ℤ ((K.extend ComplexShape.embeddingUpNat).X n) := by
  rcases lt_or_ge n 0 with hn | hn
  · have : Subsingleton ((K.extend ComplexShape.embeddingUpNat).X n) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (CochainComplex.isZero_of_isStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0 n hn)
    infer_instance
  · lift n to ℕ using hn; have := hK n
    exact Module.Finite.equiv (K.extendXIso ComplexShape.embeddingUpNat
      (by simp : ComplexShape.embeddingUpNat.f n = (n : ℤ))).toLinearEquiv.symm

instance instIsStrictlyGEChromCochainComplex {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    (chromCochainComplex G s).IsStrictlyGE 0 := by unfold chromCochainComplex; infer_instance
instance instIsStrictlyLEChromCochainComplex {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    (chromCochainComplex G s).IsStrictlyLE (E(G).ncard : ℤ) :=
  extend_isStrictlyLE _ E(G).ncard fun _ hn ↦
    let _ := isEmpty_finset_card_of_gt G hn; ⟨fun _ _ ↦ DFinsupp.ext fun i ↦ isEmptyElim i⟩
instance instIsStrictlyGEChromCochainComplexDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j : ℕ) :
    (chromCochainComplexDeg G s j).IsStrictlyGE 0 := by
  unfold chromCochainComplexDeg; infer_instance
instance instIsStrictlyLEChromCochainComplexDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j : ℕ) :
    (chromCochainComplexDeg G s j).IsStrictlyLE (E(G).ncard : ℤ) :=
  extend_isStrictlyLE _ E(G).ncard fun _ hn ↦
    let _ := isEmpty_finset_card_of_gt G hn; ⟨fun _ _ ↦ DFinsupp.ext fun i ↦ isEmptyElim i⟩
instance instModuleFiniteChromCochainComplex {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (n : ℤ) :
    Module.Finite ℤ ((chromCochainComplex G s).X n) :=
  extend_moduleFinite _ (fun m ↦ inferInstanceAs (Module.Finite ℤ (chromCochainGroup G m))) n
instance instModuleFiniteChromCochainComplexDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j : ℕ) (n : ℤ) :
    Module.Finite ℤ ((chromCochainComplexDeg G s j).X n) :=
  extend_moduleFinite _ (fun m ↦ inferInstanceAs (Module.Finite ℤ (chromCochainDeg G m j))) n

/-- The `q`-th chromatic cohomology group $H^q(G)$ of `chromCochainComplex G s`. -/
noncomputable def chromCohomology {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (q : ℕ) : ModuleCat ℤ :=
  (chromCochainComplex G s).homology (q : ℤ)
/-- The degree-`j` chromatic cohomology group $H^{q, j}(G)$ of `chromCochainComplexDeg G s j`. -/
noncomputable def chromCohomologyDeg {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (j q : ℕ) : ModuleCat ℤ :=
  (chromCochainComplexDeg G s j).homology (q : ℤ)

private lemma chromZRank_chromCohomologyDeg_eq_zero_of_gt {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) {j : ℕ}
    (hj : V(G).ncard < j) (q : ℕ) : chromZRank (chromCohomologyDeg G s j q) = 0 := by
  have hzeroX : IsZero ((chromCochainComplexDeg G s j).X (q : ℤ)) :=
    (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun _ _ ↦ DFinsupp.ext fun S ↦
      @Subsingleton.elim _ (subsingleton_chromSummandDeg_of_gt G S.1 hj) _ _⟩).of_iso
      ((chromCochainComplexDegNat G s j).extendXIso ComplexShape.embeddingUpNat
        (by simp : ComplexShape.embeddingUpNat.f q = (q : ℤ)))
  have : Subsingleton (chromCohomologyDeg G s j q) := ModuleCat.isZero_iff_subsingleton.mp
    (HomologicalComplex.ExactAt.of_isZero hzeroX).isZero_homology
  exact chromZRank_eq_zero_of_subsingleton _

/-- Graded Euler number $Euler_i(C) = \sum_i (-1)^i q\mathrm{dim}(H^i)$ of the chromatic complex.
-/
noncomputable def chromEulerChar {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) : Polynomial ℝ :=
  ∑ i ∈ range (E(G).ncard + 1),
    (-1 : Polynomial ℝ) ^ i * gradedQDim (fun j ↦ chromCohomologyDeg G s j i)

private lemma sum_Icc_zero_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    (∑ m ∈ Finset.Icc (0 : ℤ) (n : ℤ), f m) = ∑ i ∈ range (n + 1), f (i : ℤ) :=
  (sum_bij (fun (i : ℕ) _ ↦ (i : ℤ))
    (fun _ hi ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by simp at hi; omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun m hm ↦ by
      obtain ⟨h0, _⟩ := Finset.mem_Icc.mp hm; lift m to ℕ using h0
      exact ⟨m, mem_range.mpr (by omega), rfl⟩) fun _ _ ↦ rfl).symm

private lemma sum_neg_one_pow_mul_gradedQDim (m n : ℕ) (M : ℕ → ℕ → Type*)
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℤ (M i j)]
    (hsupp : ∀ i j, j ∉ range (n + 1) → chromZRank (M i j) = 0) :
    (∑ i ∈ range (m + 1), (-1 : Polynomial ℝ) ^ i * gradedQDim (fun j ↦ M i j)) =
      ∑ j ∈ range (n + 1), Polynomial.C (∑ i ∈ range (m + 1),
        (-1 : ℝ) ^ i * (chromZRank (M i j) : ℝ)) * Polynomial.X ^ j := by
  simp_rw [fun i ↦ gradedQDim_eq_sum (M := fun j ↦ M i j) (hsupp i), mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  simp_rw [map_sum, map_mul, map_pow, map_neg, map_one, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Euler--Poincaré identity for the chromatic cochain complex**:
$\sum_i (-1)^i q\mathrm{dim}(H^i) = \sum_i (-1)^i q\mathrm{dim}(C^i)$, proved via
`CochainComplex.eulerChar_eq_homologyEulerChar`. -/
theorem chromEulerChar_eq_sum_cochain {α β Ω : Type*} [LinearOrder Ω]
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    chromEulerChar G s =
      ∑ i ∈ range (E(G).ncard + 1),
        (-1 : Polynomial ℝ) ^ i * gradedQDim (fun j ↦ chromCochainDeg G i j) := by
  have heq (j : ℕ) :
      (∑ i ∈ range (E(G).ncard + 1), (-1 : ℤ) ^ i * (chromZRank (chromCohomologyDeg G s j i) : ℤ)) =
        ∑ i ∈ range (E(G).ncard + 1), (-1 : ℤ) ^ i * (chromZRank (chromCochainDeg G i j) : ℤ) := by
    let K := chromCochainComplexDeg G s j
    have hneg (i : ℕ) : ((i : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ i := by simp [Int.negOnePow_def]
    have hX : K.eulerChar = ∑ i ∈ range (E(G).ncard + 1),
        (-1 : ℤ) ^ i * (chromZRank (chromCochainDeg G i j) : ℤ) := by
      rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset K
          (Finset.Icc 0 (E(G).ncard : ℤ)) (HomologicalComplex.finrankSupport_X_subset_Icc K _ _),
        sum_Icc_zero_eq_sum_range]
      refine sum_congr rfl fun i _ ↦ ?_; simp only [ComplexShape.eulerCharSignsUpInt_χ]
      have hiso : K.X (i : ℤ) ≅ ModuleCat.of ℤ (chromCochainDeg G i j) :=
        (chromCochainComplexDegNat G s j).extendXIso ComplexShape.embeddingUpNat
          (by simp : ComplexShape.embeddingUpNat.f i = (i : ℤ))
      rw [hneg, chromZRank_eq_finrank, hiso.toLinearEquiv.finrank_eq]
    have hH : K.homologyEulerChar = ∑ i ∈ range (E(G).ncard + 1),
        (-1 : ℤ) ^ i * (chromZRank (chromCohomologyDeg G s j i) : ℤ) := by
      rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset K
          (Finset.Icc 0 (E(G).ncard : ℤ))
          (HomologicalComplex.finrankSupport_homology_subset_Icc K _ _), sum_Icc_zero_eq_sum_range]
      exact sum_congr rfl fun i _ ↦ by
        simp only [ComplexShape.eulerCharSignsUpInt_χ]; rw [hneg, chromZRank_eq_finrank]; rfl
    rw [← hH, ← hX,
      CochainComplex.eulerChar_eq_homologyEulerChar K inferInstance 0 (E(G).ncard : ℤ)]
  rw [chromEulerChar, sum_neg_one_pow_mul_gradedQDim E(G).ncard V(G).ncard _
      (fun i j hj ↦ chromZRank_chromCohomologyDeg_eq_zero_of_gt G s (by simp at hj; omega) i),
    sum_neg_one_pow_mul_gradedQDim E(G).ncard V(G).ncard _
      fun i j hj ↦ chromZRank_chromCochainDeg_eq_zero_of_gt G i (by simp at hj; omega)]
  exact sum_congr rfl fun j _ ↦ by congr 2; exact_mod_cast heq j

private noncomputable def chromCochainWeightedFQDim {α β : Type*}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (w : Finset ↥E(G) → ℝ) (q : ℕ) :
    Polynomial ℝ :=
  let _ := Fintype.ofFinite {S : Finset ↥E(G) // #S = q}
  gradedFQDim (fun (S : {S : Finset ↥E(G) // #S = q}) (j : ℕ) ↦ ↥(chromSummandDeg G S.1 j))
    (fun S ↦ w S.1)

/-- Weighted graded dimension $fq\mathrm{dim}(C^q(G(s)))$ with weight
$S \mapsto \widetilde{f}(s(S))$. -/
noncomputable def chromCochainFQDim {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (f : Space Ω d) (q : ℕ) :
    Polynomial ℝ :=
  chromCochainWeightedFQDim G
    (fun S ↦ upwardExt f (labelImage (⇑s) ((Subtype.val : ↥E(G) → β) '' (S : Set ↥E(G))))) q

/-- Weighted graded dimension of $C^q(G(s))$ with complement weight
$S \mapsto \widetilde{f}(s(E(G) \setminus S))$. -/
noncomputable def chromCochainComplFQDim {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) (f : Space Ω d) (q : ℕ) :
    Polynomial ℝ :=
  chromCochainWeightedFQDim G (fun S ↦
    upwardExt f (labelImage s (E(G) \ ((Subtype.val : ↥E(G) → β) '' (S : Set ↥E(G)))))) q

private lemma chromCochainWeightedFQDim_eq_finsum {α β : Type*}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (w : Finset ↥E(G) → ℝ) (q : ℕ) :
    chromCochainWeightedFQDim G w q = ∑ᶠ S : {S : Finset ↥E(G) // #S = q},
      Polynomial.C (w S.1) * (1 + Polynomial.X) ^ (chromSubgraph G S.1).componentCount := by
  classical
  let _ : Fintype {S : Finset ↥E(G) // #S = q} := Fintype.ofFinite _
  unfold chromCochainWeightedFQDim
  rw [gradedFQDim_sum _ _ (S := range (V(G).ncard + 1)) fun S j hj ↦
      chromZRank_chromSummandDeg_eq_zero_of_gt G S.1 (by simp at hj; omega),
    finsum_eq_sum_of_fintype]
  exact sum_congr rfl fun S _ ↦ by rw [gradedQDim_chromSummandDeg]

theorem chromCochainFQDim_eq_finsum {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (f : Space Ω d) (q : ℕ) :
    chromCochainFQDim G s f q = ∑ᶠ S : {S : Finset ↥E(G) // #S = q},
      Polynomial.C (upwardExt f (labelImage (⇑s) ((↑) '' (S.1 : Set ↥E(G))))) *
        (1 + Polynomial.X) ^ (chromSubgraph G S.1).componentCount :=
  chromCochainWeightedFQDim_eq_finsum G _ q

theorem chromCochainFQDim_eq_sum {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Fintype ↥E(G)] (s : ↥E(G) ≃ Ω) (f : Space Ω d) (q : ℕ) :
    chromCochainFQDim G s f q = ∑ S ∈ (univ : Finset ↥E(G)).powersetCard q,
      Polynomial.C (upwardExt f (labelImage (⇑s) ((↑) '' (S : Set ↥E(G))))) *
        (1 + Polynomial.X) ^ (chromSubgraph G S).componentCount := by
  classical
  rw [chromCochainFQDim_eq_finsum]
  let _ : Fintype {S : Finset ↥E(G) // #S = q} := Fintype.ofFinite _; rw [finsum_eq_sum_of_fintype]
  exact sum_bij (fun S _ ↦ S.1) (fun S _ ↦ mem_powersetCard.mpr ⟨subset_univ S.1, S.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun S hS ↦ ⟨⟨S, (mem_powersetCard.mp hS).2⟩, mem_univ _, rfl⟩) fun _ _ ↦ rfl

theorem chromCochainComplFQDim_eq_finsum {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) (f : Space Ω d) (q : ℕ) :
    chromCochainComplFQDim G s f q = ∑ᶠ S : {S : Finset ↥E(G) // #S = q},
      Polynomial.C (upwardExt f (labelImage s (E(G) \ ((↑) '' (S.1 : Set ↥E(G)))))) *
        (1 + Polynomial.X) ^ (chromSubgraph G S.1).componentCount :=
  chromCochainWeightedFQDim_eq_finsum G _ q

/-- Weighted graded Euler number $wEuler(C) = \sum_q (-1)^q fq\mathrm{dim}(C^q(G(s)))$. -/
noncomputable def chromWeightedEulerChar {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (f : Space Ω d) :
    Polynomial ℝ :=
  ∑ q ∈ range (E(G).ncard + 1), (-1 : Polynomial ℝ) ^ q * chromCochainFQDim G s f q

/-- Definitional expansion of `chromWeightedEulerChar`. -/
theorem chromWeightedEulerChar_def {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (f : Space Ω d) :
    chromWeightedEulerChar G s f =
      ∑ q ∈ range (E(G).ncard + 1), (-1 : Polynomial ℝ) ^ q * chromCochainFQDim G s f q := by rfl

/-- Weighted graded Euler number using complement weights `chromCochainComplFQDim`. -/
noncomputable def chromWeightedComplEulerChar {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) (f : Space Ω d) :
    Polynomial ℝ :=
  ∑ q ∈ range (E(G).ncard + 1), (-1 : Polynomial ℝ) ^ q * chromCochainComplFQDim G s f q

end ComplexAndEuler

/-! ### 4. Repaired `Thm:ChromaticCate` and source discrepancy #4 counterexamples -/
section ChromaticCategorificationTheorem

private theorem sum_weighted_chromSubgraph_eq_sum_range {α β : Type*}
    (G : Graph α β) [Finite E(G)] (w : Set β → ℝ) :
    (∑ q ∈ range (E(G).ncard + 1), (-1 : Polynomial ℝ) ^ q *
        ((∑ᶠ S : {S : Finset ↥E(G) // #S = q},
          Polynomial.C (w (Subtype.val '' (S.1 : Set ↥E(G)))) *
            (1 + Polynomial.X) ^ (chromSubgraph G S.1).componentCount).comp
            (Polynomial.X - 1))) =
      ∑ᶠ A : {A : Set β // A ⊆ E(G)}, Polynomial.C (w A.1) *
        (-1 : Polynomial ℝ) ^ (A : Set β).ncard *
        Polynomial.X ^ (G.restrict (A : Set β)).componentCount := by
  classical
  let _ := Fintype.ofFinite ↥E(G)
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ := Fintype.ofFinite {A : Set β // A ⊆ E(G)}
  let eSet : Finset ↥E(G) ≃ {A : Set β // A ⊆ E(G)} :=
    ⟨fun S ↦ ⟨Subtype.val '' (S : Set ↥E(G)), by rintro _ ⟨e, _, rfl⟩; exact e.2⟩,
      fun A ↦ univ.filter fun e : ↥E(G) ↦ (e : β) ∈ A.1, fun S ↦ by ext e; simp,
      fun A ↦ Subtype.ext <| by ext x; exact ⟨fun ⟨_, he, h⟩ ↦ h ▸ (mem_filter.mp he).2,
        fun hx ↦ ⟨⟨x, A.2 hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩⟩⟩
  trans ∑ S : Finset ↥E(G), Polynomial.C (w (Subtype.val '' (S : Set ↥E(G)))) *
      (-1 : Polynomial ℝ) ^ #S * Polynomial.X ^ (chromSubgraph G S).componentCount
  · rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (E(G).ncard + 1))
      (g := fun S : Finset ↥E(G) ↦ #S) (fun S _ ↦ mem_range.mpr (by
        have h := S.card_le_univ; rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
        omega))]
    refine sum_congr rfl fun q _ ↦ ?_
    let _ := Fintype.ofFinite {S : Finset ↥E(G) // #S = q}
    rw [finsum_eq_sum_of_fintype, Polynomial.sum_comp, mul_sum]
    exact sum_bij (fun (S : {S : Finset ↥E(G) // #S = q}) _ ↦ S.1)
      (fun S _ ↦ mem_filter.mpr ⟨mem_univ _, S.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (mem_filter.mp hS).2⟩, mem_univ _, rfl⟩) fun S _ ↦ by
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
          Polynomial.one_comp, Polynomial.X_comp, add_sub_cancel, S.2]; ring
  · rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp eSet]
    exact sum_congr rfl fun S _ ↦ by
      rw [show (eSet S).1.ncard = #S by
        change (Subtype.val '' (S : Set ↥E(G))).ncard = #S
        rw [Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_coe_finset]]; rfl

/-- **Complement-weight categorification identity** (arbitrary `f : Space Ω d`, arbitrary `s`):
$\chi_f(G(s); \lambda) =
\sum_q (-1)^q fq\mathrm{dim}_{\mathrm{compl}}(C^q(G(s)))|_{\lambda - 1}$. -/
theorem weightedChromaticPoly_eq_chromCochainComplFQDim {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Space Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) :
    weightedChromaticPoly f G s =
      ∑ q ∈ range (E(G).ncard + 1),
        (-1 : Polynomial ℝ) ^ q * (chromCochainComplFQDim G s f q).comp (Polynomial.X - 1) := by
  simp_rw [chromCochainComplFQDim_eq_finsum]
  rw [sum_weighted_chromSubgraph_eq_sum_range G (fun A ↦ upwardExt f (labelImage s (E(G) \ A))),
    weightedChromaticPoly_eq_finsum]

/-- **Repaired `\label{Thm:ChromaticCate}` (polynomial form)**: for `f ∈ harmonicSpace Ω d` and
bijective `s : ↥E(G) ≃ Ω`,
$\chi_f(G(s); \lambda) = (-1)^d \sum_q (-1)^q fq\mathrm{dim}(C^q(G(s)))(\lambda - 1)$. -/
theorem weightedChromaticPoly_eq_chromCochainFQDim {α β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {d : ℕ} {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    weightedChromaticPoly f G (⇑s) = (-1 : Polynomial ℝ) ^ d *
      ∑ q ∈ range (E(G).ncard + 1),
        (-1 : Polynomial ℝ) ^ q * (chromCochainFQDim G s f q).comp (Polynomial.X - 1) := by
  classical
  rw [weightedChromaticPoly_eq_chromCochainComplFQDim f G (⇑s), mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  let _ := Fintype.ofFinite {S : Finset ↥E(G) // #S = q}
  have hq : chromCochainComplFQDim G (⇑s) f q =
      (-1 : Polynomial ℝ) ^ d * chromCochainFQDim G s f q := by
    rw [chromCochainComplFQDim_eq_finsum, chromCochainFQDim_eq_finsum,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
    exact sum_congr rfl fun S _ ↦ by
      rw [labelImage_sdiff_of_equiv s _, upwardExt_compl_of_mem_harmonicSpace hf, map_mul, map_pow,
        map_neg, map_one, mul_assoc]
  rw [hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp]; ring

theorem weightedChromaticPoly_eq_neg_one_pow_mul_chromWeightedEulerChar_comp
    {α β Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ} {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    weightedChromaticPoly f G (⇑s) =
      (-1 : Polynomial ℝ) ^ d * (chromWeightedEulerChar G s f).comp (Polynomial.X - 1) := by
  rw [weightedChromaticPoly_eq_chromCochainFQDim hf G s, chromWeightedEulerChar,
    Polynomial.sum_comp]
  congr 1; exact sum_congr rfl fun q _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp]

/-- **Repaired `\label{Thm:ChromaticCate}` (invariant form)** summing over `s : ↥E(G) ≃ Ω`. -/
theorem weightedChromaticInv_eq_sum_chromCochainFQDim {α β Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] {d : ℕ} {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    weightedChromaticInv f G = (-1 : Polynomial ℝ) ^ d *
      ∑ᶠ s : ↥E(G) ≃ Ω, ∑ q ∈ range (E(G).ncard + 1),
        (-1 : Polynomial ℝ) ^ q * (chromCochainFQDim G s f q).comp (Polynomial.X - 1) := by
  classical
  let _ := Fintype.ofFinite ↥E(G)
  rw [weightedChromaticInv_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
  exact sum_congr rfl fun s _ ↦ weightedChromaticPoly_eq_chromCochainFQDim hf G s

/-- Complement-weight invariant categorification identity for arbitrary `f : Space Ω d`. -/
theorem weightedChromaticInv_eq_sum_chromCochainComplFQDim {α β Ω : Type*}
    [Fintype Ω] {d : ℕ} (f : Space Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    weightedChromaticInv f G =
      ∑ᶠ s : ↥E(G) ≃ Ω, ∑ q ∈ range (E(G).ncard + 1),
        (-1 : Polynomial ℝ) ^ q * (chromCochainComplFQDim G (⇑s) f q).comp (Polynomial.X - 1) := by
  rw [weightedChromaticInv_def]
  exact finsum_congr fun s ↦ weightedChromaticPoly_eq_chromCochainComplFQDim f G (⇑s)


end ChromaticCategorificationTheorem

end Papers.arxiv_2203_14366
