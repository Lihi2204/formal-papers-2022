module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Ikenmeyer, Igor Pak, and Greta Panova, "Positivity of the Symmetric Group Characters
Is as Hard as the Polynomial Time Hierarchy", arXiv:2207.05423 (IMRN 2023,
https://doi.org/10.1093/imrn/rnad273), https://arxiv.org/abs/2207.05423. Original paper copyright
(c) 2022-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_05423.MatchingGadgets

import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm

/-!
# Auxiliary SetPartition Gadget and Core Matching Equivalence

This file formalizes the auxiliary `SetPartition` construction (Section 4.3) from Ikenmeyer,
Pak, and Panova (`arXiv:2207.05423`),
including the base-`r` 10-coordinate item and bin weights, item list `auxItemList`, bin list
`auxBinList`, the offset-tolerant radix characterization `isAuxAssignWithOffset_iff`, and the
exact `δ`-to-1 bijection `auxAssignEquiv` between zero-offset auxiliary bin assignments and pairs
of a 4D-matching of `J` with bin/dummy-vertex permutations.

## Main declarations

* `realVertexVec`, `dummyVertexVec`, `hyperedgeVec`, `binVec`, `realVertexWeight`,
  `dummyVertexWeight`, `hyperedgeWeight`, `binWeight`: 10-coordinate vectors and base-`r` weights.
* `auxItemList`, `auxBinList`, `auxSpecialVertIdx`, `auxFirstEdgeIdx`, `auxSecondEdgeIdx`: the
  auxiliary `SetPartition` instance (`auxItemList_length`, `auxItemList_pos`, `auxItemList_sum`).
* `ValidAuxItem`, `validItemVec`, `auxItemEquiv`, `IsAuxAssignWithOffset`,
  `isAuxAssignWithOffset_iff`, `AuxPlacementSymm`, `card_auxPlacementSymm`, `auxAssignEquiv`,
  `auxAssignEquiv_mem_iff`: canonical indexing of auxiliary items and the `δ`-to-1 bijection with
  4D-matchings of `J`.

## Source correspondence

* `\label{subsec:auxsetpartition}`: `realVertexWeight`, `dummyVertexWeight`, `hyperedgeWeight`,
  `binWeight`, `auxItemList`, `auxBinList`, `auxItemList_length`, `auxItemList_sum`.
* Core bijection for `\label{lem:auxplacement}` and `\label{lem:deltaPcd}`:
  `isAuxAssignWithOffset_iff`, `auxAssignEquiv`, `auxAssignEquiv_mem_iff`, `card_auxPlacementSymm`.

## Formalization Notes

* In line 829 of `main.tex`, the prose coordinate tuple for the special vertex `(u, 4)` reads
  `[0,0,0,1, 0, 0,0,u, 0, 3]` instead of `[0,0,0,1, 0, 0,0,0,u, 3]` per the defining formula
  `[\eta_j^4, 0, i · \eta_j^4, 3]` on line 816.
-/

public section

namespace Papers.arxiv_2207_05423

/-! ### 10-Coordinate Weight Vectors and Radix Weights -/

section WeightVectors

private def vertexVec (u : ℕ) (i : Fin u) (j : Fin 4) (c : ℕ) (k : Fin 10) : ℕ :=
  if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
  else if k.1 = 4 then 0
  else if k.1 < 9 then (if k.1 - 5 = j.1 then i.1 + 1 else 0)
  else c

/-- The 10-coordinate coefficient vector `[η_j^4, 0, (i.1 + 1) · η_j^4, 3]` for a real vertex
item `(i, j) ∈ Fin u × Fin 4` (with 1-based vertex label `i.1 + 1`). -/
def realVertexVec (u : ℕ) (i : Fin u) (j : Fin 4) (k : Fin 10) : ℕ :=
  if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
  else if k.1 = 4 then 0
  else if k.1 < 9 then (if k.1 - 5 = j.1 then i.1 + 1 else 0)
  else 3

/-- Unfolding lemma for `realVertexVec`. -/
theorem realVertexVec_def (u : ℕ) (i : Fin u) (j : Fin 4) (k : Fin 10) :
    realVertexVec u i j k =
      if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
      else if k.1 = 4 then 0
      else if k.1 < 9 then (if k.1 - 5 = j.1 then i.1 + 1 else 0)
      else 3 := by rfl

/-- The 10-coordinate coefficient vector `[η_j^4, 0, (i.1 + 1) · η_j^4, β(j)]` for a dummy
vertex item `(i, j) ∈ Fin u × Fin 4`. -/
def dummyVertexVec (u : ℕ) (i : Fin u) (j : Fin 4) (k : Fin 10) : ℕ :=
  if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
  else if k.1 = 4 then 0
  else if k.1 < 9 then (if k.1 - 5 = j.1 then i.1 + 1 else 0)
  else betaCoeff j

/-- Unfolding lemma for `dummyVertexVec`. -/
theorem dummyVertexVec_def (u : ℕ) (i : Fin u) (j : Fin 4) (k : Fin 10) :
    dummyVertexVec u i j k =
      if k.1 < 4 then (if k.1 = j.1 then 1 else 0)
      else if k.1 = 4 then 0
      else if k.1 < 9 then (if k.1 - 5 = j.1 then i.1 + 1 else 0)
      else betaCoeff j := by rfl

private lemma realVertexVec_eq_vertexVec (u : ℕ) (i : Fin u) (j : Fin 4) :
    realVertexVec u i j = vertexVec u i j 3 := by rfl

private lemma dummyVertexVec_eq_vertexVec (u : ℕ) (i : Fin u) (j : Fin 4) :
    dummyVertexVec u i j = vertexVec u i j (betaCoeff j) := by rfl

/-- The 10-coordinate coefficient vector `[0^4, 1, u - (e_1 + 1), ..., u - (e_4 + 1), 0]` for a
hyperedge `e ∈ (Fin u)^4`. -/
def hyperedgeVec (u : ℕ) (e : Fin u × Fin u × Fin u × Fin u) (k : Fin 10) : ℕ :=
  if k.1 < 4 then 0
  else if k.1 = 4 then 1
  else if hk : k.1 < 9 then u - ((fourTupleCoord e ⟨k.1 - 5, by omega⟩).1 + 1)
  else 0

/-- Unfolding lemma for `hyperedgeVec`. -/
theorem hyperedgeVec_def (u : ℕ) (e : Fin u × Fin u × Fin u × Fin u) (k : Fin 10) :
    hyperedgeVec u e k =
      if k.1 < 4 then 0
      else if k.1 = 4 then 1
      else if hk : k.1 < 9 then u - ((fourTupleCoord e ⟨k.1 - 5, by omega⟩).1 + 1)
      else 0 := by rfl

/-- The 10-coordinate coefficient vector `[1, 1, 1, 1, 1, u, u, u, u, 12]` for each bin. -/
def binVec (u : ℕ) (k : Fin 10) : ℕ :=
  if k.1 < 5 then 1 else if k.1 < 9 then u else 12

/-- Unfolding lemma for `binVec`. -/
theorem binVec_def (u : ℕ) (k : Fin 10) :
    binVec u k = if k.1 < 5 then 1 else if k.1 < 9 then u else 12 := by rfl

/-- The base-`r` integer weight of a real vertex item `(i, j) ∈ Fin u × Fin 4`. -/
def realVertexWeight (u r : ℕ) (i : Fin u) (j : Fin 4) : ℕ :=
  radixPack r (realVertexVec u i j)

/-- Unfolding lemma for `realVertexWeight`. -/
theorem realVertexWeight_def (u r : ℕ) (i : Fin u) (j : Fin 4) :
    realVertexWeight u r i j = radixPack r (realVertexVec u i j) := by rfl

/-- The base-`r` integer weight of a dummy vertex item `(i, j) ∈ Fin u × Fin 4`. -/
def dummyVertexWeight (u r : ℕ) (i : Fin u) (j : Fin 4) : ℕ :=
  radixPack r (dummyVertexVec u i j)

/-- Unfolding lemma for `dummyVertexWeight`. -/
theorem dummyVertexWeight_def (u r : ℕ) (i : Fin u) (j : Fin 4) :
    dummyVertexWeight u r i j = radixPack r (dummyVertexVec u i j) := by rfl

/-- The base-`r` integer weight of a hyperedge item `e ∈ (Fin u)^4`. -/
def hyperedgeWeight (u r : ℕ) (e : Fin u × Fin u × Fin u × Fin u) : ℕ :=
  radixPack r (hyperedgeVec u e)

/-- Unfolding lemma for `hyperedgeWeight`. -/
theorem hyperedgeWeight_def (u r : ℕ) (e : Fin u × Fin u × Fin u × Fin u) :
    hyperedgeWeight u r e = radixPack r (hyperedgeVec u e) := by rfl

/-- The base-`r` integer weight of each auxiliary bin. -/
def binWeight (u r : ℕ) : ℕ := radixPack r (binVec u)

/-- Unfolding lemma for `binWeight`. -/
theorem binWeight_def (u r : ℕ) : binWeight u r = radixPack r (binVec u) := by rfl

private lemma vertexVec_lt4 {u c : ℕ} (i : Fin u) (j : Fin 4) {k : Fin 10} (hk : k.1 < 4) :
    vertexVec u i j c k = if k.1 = j.1 then 1 else 0 := by rw [vertexVec, ite_eq_left hk]

private lemma vertexVec_4 {u c : ℕ} (i : Fin u) (j : Fin 4) :
    vertexVec u i j c ⟨4, by omega⟩ = 0 := by rw [vertexVec]; simp

private lemma vertexVec_mid {u c : ℕ} (i : Fin u) (j : Fin 4) (j₀ : Fin 4) :
    vertexVec u i j c ⟨j₀.1 + 5, by omega⟩ = if j = j₀ then i.1 + 1 else 0 := by
  rw [vertexVec, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
    ite_eq_left (by dsimp; omega)]
  congr 1; exact propext ⟨fun h ↦ Fin.ext (by dsimp at h; omega), fun h ↦ by simp [h]⟩

private lemma vertexVec_9 {u c : ℕ} (i : Fin u) (j : Fin 4) :
    vertexVec u i j c ⟨9, by omega⟩ = c := by rw [vertexVec]; simp

private lemma hyperedgeVec_lt4 {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) {k : Fin 10}
    (hk : k.1 < 4) : hyperedgeVec u e k = 0 := by rw [hyperedgeVec_def, ite_eq_left hk]

private lemma hyperedgeVec_4 {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    hyperedgeVec u e ⟨4, by omega⟩ = 1 := by rw [hyperedgeVec_def]; simp

private lemma hyperedgeVec_mid {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) (j₀ : Fin 4) :
    hyperedgeVec u e ⟨j₀.1 + 5, by omega⟩ = u - ((fourTupleCoord e j₀).1 + 1) := by
  rw [hyperedgeVec_def, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
    dite_eq_left (by dsimp; omega)]
  rfl

private lemma hyperedgeVec_9 {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    hyperedgeVec u e ⟨9, by omega⟩ = 0 := by rw [hyperedgeVec_def]; simp

private lemma vertexVec_le_max {u c : ℕ} (hc : c ≤ 4) (i : Fin u) (j : Fin 4) (k : Fin 10) :
    vertexVec u i j c k ≤ max 4 u := by rw [vertexVec]; split_ifs <;> omega

private lemma hyperedgeVec_le_max (u : ℕ) (e : Fin u × Fin u × Fin u × Fin u) (k : Fin 10) :
    hyperedgeVec u e k ≤ max 4 u := by rw [hyperedgeVec_def]; split_ifs <;> omega

private lemma binVec_lt_auxRadix {u m : ℕ} (hm : 1 ≤ m) (k : Fin 10) :
    binVec u k < auxRadix u m := by
  rw [binVec_def, auxRadix_def]
  have h4 : u ≤ max 4 u := le_max_right 4 u
  have hmul : max 4 u * 1 ≤ max 4 u * (5 * m) := Nat.mul_le_mul_left _ (by omega)
  split_ifs <;> omega

private lemma radix_le_of_one_le {r : ℕ} {v : Fin 10 → ℕ} {k : Fin 10} (hk : 1 ≤ v k) :
    r ≤ radixPack r v := by
  rw [radixPack_def]
  have hle := Finset.single_le_sum (f := fun i : Fin 10 ↦ v i * r ^ (i.1 + 1))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  exact le_trans (Nat.le_self_pow (by omega) r) (le_trans (Nat.le_mul_of_pos_left _ hk) hle)

private lemma radix_le_realVertexWeight {u r : ℕ} (i : Fin u) (j : Fin 4) :
    r ≤ realVertexWeight u r i j :=
  radix_le_of_one_le (k := ⟨j.1, by omega⟩) (by rw [realVertexVec_def]; simp [j.isLt])

private lemma radix_le_dummyVertexWeight {u r : ℕ} (i : Fin u) (j : Fin 4) :
    r ≤ dummyVertexWeight u r i j :=
  radix_le_of_one_le (k := ⟨j.1, by omega⟩) (by rw [dummyVertexVec_def]; simp [j.isLt])

private lemma radix_le_hyperedgeWeight {u r : ℕ} (e : Fin u × Fin u × Fin u × Fin u) :
    r ≤ hyperedgeWeight u r e :=
  radix_le_of_one_le (k := ⟨4, by omega⟩) (by rw [hyperedgeVec_def]; simp)

private lemma radix_le_binWeight {u r : ℕ} : r ≤ binWeight u r :=
  radix_le_of_one_le (k := ⟨0, by omega⟩) (by rw [binVec_def]; simp)

end WeightVectors

/-! ### Auxiliary SetPartition Instance (Section 4.3) -/

section AuxInstance

/-- Canonical integer key for ordering 4-tuples `(Fin u)^4` deterministically. -/
def fourTupleKey (u : ℕ) (e : Fin u × Fin u × Fin u × Fin u) : ℕ :=
  ((e.1.1 * u + e.2.1.1) * u + e.2.2.1.1) * u + e.2.2.2.1

/-- Unfolding lemma for `fourTupleKey`. -/
theorem fourTupleKey_def (u : ℕ) (e : Fin u × Fin u × Fin u × Fin u) :
    fourTupleKey u e = ((e.1.1 * u + e.2.1.1) * u + e.2.2.1.1) * u + e.2.2.2.1 := by rfl

private lemma add_mul_eq_iff {u a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < u) (hb₂ : b₂ < u) :
    a₁ * u + b₁ = a₂ * u + b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hu : 0 < u := lt_of_le_of_lt (Nat.zero_le _) hb₁
    have hdiv := congrArg (· / u) h
    rw [mul_comm a₁ u, mul_comm a₂ u, Nat.mul_add_div hu, Nat.mul_add_div hu,
      Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, add_zero, add_zero] at hdiv
    exact ⟨hdiv, by subst hdiv; omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma fourTupleKey_injective {u : ℕ} : Function.Injective (fourTupleKey u) := by
  intro e₁ e₂ h; simp only [fourTupleKey_def] at h
  obtain ⟨h1, hz⟩ := (add_mul_eq_iff e₁.2.2.2.isLt e₂.2.2.2.isLt).mp h
  obtain ⟨h2, hy⟩ := (add_mul_eq_iff e₁.2.2.1.isLt e₂.2.2.1.isLt).mp h1
  obtain ⟨hw, hx⟩ := (add_mul_eq_iff e₁.2.1.isLt e₂.2.1.isLt).mp h2
  exact Prod.ext (Fin.ext hw) (Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hz)))

/-- Deterministic total order on `(Fin u)^4` induced by `fourTupleKey u`. -/
def fourTupleLE (u : ℕ) (e₁ e₂ : Fin u × Fin u × Fin u × Fin u) : Prop :=
  fourTupleKey u e₁ ≤ fourTupleKey u e₂

/-- Unfolding lemma for `fourTupleLE`. -/
theorem fourTupleLE_def (u : ℕ) (e₁ e₂ : Fin u × Fin u × Fin u × Fin u) :
    fourTupleLE u e₁ e₂ ↔ fourTupleKey u e₁ ≤ fourTupleKey u e₂ := Iff.rfl

/-- Decidability of `fourTupleLE u`. -/
instance instDecidableRelFourTupleLE (u : ℕ) : DecidableRel (fourTupleLE u) :=
  fun e₁ e₂ ↦ inferInstanceAs (Decidable (fourTupleKey u e₁ ≤ fourTupleKey u e₂))

/-- Transitivity of `fourTupleLE u`. -/
instance instIsTransFourTupleLE (u : ℕ) : IsTrans _ (fourTupleLE u) :=
  ⟨fun _ _ _ ↦ Nat.le_trans⟩

/-- Antisymmetry of `fourTupleLE u`. -/
instance instStdAntisymmFourTupleLE (u : ℕ) : Std.Antisymm (fourTupleLE u) :=
  ⟨fun _ _ h₁ h₂ ↦ fourTupleKey_injective (Nat.le_antisymm h₁ h₂)⟩

/-- Totality of `fourTupleLE u`. -/
instance instStdTotalFourTupleLE (u : ℕ) : Std.Total (fourTupleLE u) :=
  ⟨fun _ _ ↦ Nat.le_total _ _⟩

private def allVertices (u : ℕ) : List (Fin u × Fin 4) :=
  (List.finRange u).flatMap fun i ↦ (List.finRange 4).map fun j ↦ (i, j)

private lemma mem_allVertices {u : ℕ} (p : Fin u × Fin 4) : p ∈ allVertices u := by
  simp [allVertices]

private lemma nodup_allVertices (u : ℕ) : (allVertices u).Nodup := by
  rw [allVertices, List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_finRange 4).map fun _ _ h ↦ (Prod.mk.inj h).2, ?_⟩
  rw [List.pairwise_iff_getElem]; intro a b ha hb hab x hx₁ hx₂
  simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
  rcases hx₁ with ⟨_, rfl⟩; rcases hx₂ with ⟨_, hEq⟩
  have hval := congrArg Fin.val (congrArg Prod.fst hEq)
  simp only [List.getElem_finRange, Fin.val_cast] at hval; omega

/-- The deterministic, computable item-size list `a` of the auxiliary `SetPartition` instance
from Section 4.3, with the special vertex item `(⟨u - 1, _⟩, 3)` at index `0`, the first special
hyperedge `H` at index `1`, and the second special hyperedge `H'` at index `2`. -/
def auxItemList {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : List ℕ :=
  let r := auxRadix u J.card
  let v0 : Fin u × Fin 4 := (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4))
  let verts := (List.finRange u).flatMap fun i ↦ (List.finRange 4).map fun j ↦ (i, j)
  let remVerts := (verts.filter fun p ↦ decide (p ≠ v0)).map fun p ↦
    realVertexWeight u r p.1 p.2
  let dummyVerts := verts.flatMap fun p ↦
    (List.finRange (vertexMult J p.1 p.2 - 1)).map fun _ ↦ dummyVertexWeight u r p.1 p.2
  let remEdges := (((J.erase H).erase H').sort (fourTupleLE u)).map (hyperedgeWeight u r)
  realVertexWeight u r v0.1 v0.2 :: hyperedgeWeight u r H :: hyperedgeWeight u r H' ::
    (remVerts ++ dummyVerts ++ remEdges)

/-- Unfolding lemma for `auxItemList`. -/
theorem auxItemList_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) :
    auxItemList J H H' =
      let r := auxRadix u J.card
      let v0 : Fin u × Fin 4 := (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4))
      let verts := (List.finRange u).flatMap fun i ↦ (List.finRange 4).map fun j ↦ (i, j)
      let remVerts := (verts.filter fun p ↦ decide (p ≠ v0)).map fun p ↦
        realVertexWeight u r p.1 p.2
      let dummyVerts := verts.flatMap fun p ↦
        (List.finRange (vertexMult J p.1 p.2 - 1)).map fun _ ↦ dummyVertexWeight u r p.1 p.2
      let remEdges := (((J.erase H).erase H').sort (fourTupleLE u)).map (hyperedgeWeight u r)
      realVertexWeight u r v0.1 v0.2 :: hyperedgeWeight u r H :: hyperedgeWeight u r H' ::
        (remVerts ++ dummyVerts ++ remEdges) := by rfl

/-- The bin-size list `b` of length `J.card`, with every entry equal to `binWeight u r`. -/
def auxBinList {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : List ℕ :=
  List.replicate J.card (binWeight u (auxRadix u J.card))

/-- Unfolding lemma for `auxBinList`. -/
theorem auxBinList_def {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    auxBinList J = List.replicate J.card (binWeight u (auxRadix u J.card)) := by rfl

/-- Length of `auxBinList J`. -/
@[simp, grind =]
theorem auxBinList_length {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    (auxBinList J).length = J.card := by rw [auxBinList_def, List.length_replicate]

/-- Every bin size in `auxBinList J` is at least `auxRadix u J.card`. -/
theorem auxRadix_le_mem_auxBinList {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    {x : ℕ} (hx : x ∈ auxBinList J) : auxRadix u J.card ≤ x := by
  rw [auxBinList_def, List.mem_replicate] at hx; rw [hx.2]; exact radix_le_binWeight

/-- Every bin size in `auxBinList J` is positive. -/
theorem auxBinList_pos {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    {x : ℕ} (hx : x ∈ auxBinList J) : 0 < x :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega) (sixteen_le_auxRadix u J.card))
    (auxRadix_le_mem_auxBinList J hx)

/-- Sum of `auxBinList J`. -/
@[simp, grind =]
theorem auxBinList_sum {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) :
    (auxBinList J).sum = J.card * binWeight u (auxRadix u J.card) := by
  rw [auxBinList_def, List.sum_replicate, smul_eq_mul]

/-- Every item size in `auxItemList J H H'` is at least `auxRadix u J.card`. -/
theorem auxRadix_le_mem_auxItemList {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) {x : ℕ} (hx : x ∈ auxItemList J H H') :
    auxRadix u J.card ≤ x := by
  rw [auxItemList_def] at hx; dsimp only at hx
  rcases List.mem_cons.mp hx with hx_eq | hx
  · rw [hx_eq]; exact radix_le_realVertexWeight _ _
  · rcases List.mem_cons.mp hx with hx_eq | hx
    · rw [hx_eq]; exact radix_le_hyperedgeWeight _
    · rcases List.mem_cons.mp hx with hx_eq | hx
      · rw [hx_eq]; exact radix_le_hyperedgeWeight _
      · simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx
        rcases hx with (⟨p, _, hx_eq⟩ | ⟨p, _, _, _, hx_eq⟩) | ⟨e, _, hx_eq⟩
        · rw [← hx_eq]; exact radix_le_realVertexWeight p.1 p.2
        · rw [← hx_eq]; exact radix_le_dummyVertexWeight p.1 p.2
        · rw [← hx_eq]; exact radix_le_hyperedgeWeight e

/-- Every item size in `auxItemList J H H'` is positive. -/
theorem auxItemList_pos {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) {x : ℕ} (hx : x ∈ auxItemList J H H') : 0 < x :=
  lt_of_lt_of_le (lt_of_lt_of_le (by omega) (sixteen_le_auxRadix u J.card))
    (auxRadix_le_mem_auxItemList J H H' hx)

/-- Every item list `auxItemList J H H'` has at least 3 items. -/
theorem three_le_auxItemList_length {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : 3 ≤ (auxItemList J H H').length := by
  rw [auxItemList_def]; simp

/-- Index `0` of `auxItemList J H H'`, corresponding to `(⟨u - 1, _⟩, 3)`. -/
def auxSpecialVertIdx {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : Fin (auxItemList J H H').length :=
  ⟨0, Nat.lt_of_lt_of_le (by decide) (three_le_auxItemList_length J H H')⟩

/-- Index `1` of `auxItemList J H H'`, corresponding to the first special hyperedge `H`. -/
def auxFirstEdgeIdx {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : Fin (auxItemList J H H').length :=
  ⟨1, Nat.lt_of_lt_of_le (by decide) (three_le_auxItemList_length J H H')⟩

/-- Index `2` of `auxItemList J H H'`, corresponding to the second special hyperedge `H'`. -/
def auxSecondEdgeIdx {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : Fin (auxItemList J H H').length :=
  ⟨2, Nat.lt_of_lt_of_le (by decide) (three_le_auxItemList_length J H H')⟩

@[simp, grind =]
theorem val_auxSpecialVertIdx {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : (auxSpecialVertIdx J H H').1 = 0 := by rfl

@[simp, grind =]
theorem val_auxFirstEdgeIdx {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : (auxFirstEdgeIdx J H H').1 = 1 := by rfl

@[simp, grind =]
theorem val_auxSecondEdgeIdx {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (H H' : Fin u × Fin u × Fin u × Fin u) : (auxSecondEdgeIdx J H H').1 = 2 := by rfl

/-- Canonical tagged index type of the `5 * J.card` items in the auxiliary `SetPartition`
instance: real vertex items, dummy vertex items, and hyperedge items. -/
abbrev ValidAuxItem {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u)) : Type :=
  (Fin u × Fin 4) ⊕ (Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1)) ⊕
    {e : Fin u × Fin u × Fin u × Fin u // e ∈ J}

/-- The 10-coordinate coefficient vector associated with each tagged item in `ValidAuxItem J`. -/
def validItemVec {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)} :
    ValidAuxItem J → Fin 10 → ℕ
  | Sum.inl p => realVertexVec u p.1 p.2
  | Sum.inr (Sum.inl ⟨p, _⟩) => dummyVertexVec u p.1 p.2
  | Sum.inr (Sum.inr ⟨e, _⟩) => hyperedgeVec u e

private lemma validItemVec_le_max {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    (v : ValidAuxItem J) (k : Fin 10) : validItemVec v k ≤ max 4 u := by
  rcases v with p | ⟨p, _⟩ | ⟨e, _⟩
  · rw [validItemVec, realVertexVec_eq_vertexVec]; exact vertexVec_le_max (by omega) p.1 p.2 k
  · have hb : ∀ j : Fin 4, betaCoeff j ≤ 4 := by decide
    rw [validItemVec, dummyVertexVec_eq_vertexVec]; exact vertexVec_le_max (hb p.2) p.1 p.2 k
  · exact hyperedgeVec_le_max u e k

private def validAuxList {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) :
    List (ValidAuxItem J) :=
  let v0 : Fin u × Fin 4 := (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4))
  let remV := ((allVertices u).filter fun p ↦ decide (p ≠ v0)).map Sum.inl
  let dumV := (allVertices u).flatMap fun p ↦
    (List.finRange (vertexMult J p.1 p.2 - 1)).map fun t ↦ Sum.inr (Sum.inl ⟨p, t⟩)
  let remE := (((J.erase H).erase H').sort (fourTupleLE u)).pmap
    (fun e he ↦ Sum.inr (Sum.inr ⟨e, Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp he))⟩))
    (fun _ h ↦ h)
  Sum.inl v0 :: Sum.inr (Sum.inr ⟨H, hH_mem⟩) :: Sum.inr (Sum.inr ⟨H', hH'_mem⟩) ::
    (remV ++ dumV ++ remE)

private lemma auxItemList_eq_map_valid {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) :
    auxItemList J H H' =
      (validAuxList hH_mem hH'_mem).map
        (fun v ↦ radixPack (auxRadix u J.card) (validItemVec v)) := by
  rw [auxItemList_def, validAuxList]
  simp only [allVertices, List.map_cons, List.map_append, List.map_map, List.map_flatMap,
    List.map_pmap, validItemVec, realVertexWeight_def, dummyVertexWeight_def, hyperedgeWeight_def]
  congr 3; congr 2
  rw [List.pmap_eq_map]
  rfl

private lemma validAuxList_nodup {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') : (validAuxList hH_mem hH'_mem).Nodup := by
  rw [validAuxList]
  set v0 : Fin u × Fin 4 := (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4))
  set remV := ((allVertices u).filter fun p ↦ decide (p ≠ v0)).map
    (Sum.inl : Fin u × Fin 4 → ValidAuxItem J)
  set dumV := (allVertices u).flatMap fun p ↦
    (List.finRange (vertexMult J p.1 p.2 - 1)).map fun t ↦
      (Sum.inr (Sum.inl ⟨p, t⟩) : ValidAuxItem J)
  set remE : List (ValidAuxItem J) := (((J.erase H).erase H').sort (fourTupleLE u)).pmap
    (fun e he ↦ Sum.inr (Sum.inr ⟨e, Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp he))⟩))
    (fun _ h ↦ h)
  have h1 : remV.Nodup := ((nodup_allVertices u).filter _).map fun _ _ h ↦ Sum.inl.inj h
  have h2 : dumV.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ ↦ (List.nodup_finRange _).map fun _ _ h ↦
      eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inr.inj h))).2, ?_⟩
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab x hx₁ hx₂
    simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨_, rfl⟩; rcases hx₂ with ⟨_, hEq⟩
    exact absurd ((nodup_allVertices u).getElem_inj_iff.mp
      (Sigma.ext_iff.mp (Sum.inl.inj (Sum.inr.inj hEq))).1) (Nat.ne_of_lt hab).symm
  have h3 : remE.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h ↦ congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h)))
      (Finset.sort_nodup _ _)
  have hd12 : List.Disjoint remV dumV := by
    intro _ h₁ h₂; simp only [remV, dumV, List.mem_map, List.mem_flatMap] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, _, _, hEq⟩; cases hEq
  have hd13 : List.Disjoint (remV ++ dumV) remE := by
    intro _ h₁ h₂; simp only [remE, List.mem_pmap] at h₂; rcases h₂ with ⟨_, _, rfl⟩
    simp only [List.mem_append, remV, dumV, List.mem_map, List.mem_flatMap] at h₁
    rcases h₁ with ⟨_, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
    ⟨?_, (h1.append h2 hd12).append h3 hd13⟩⟩⟩
  · intro hm; rcases List.mem_cons.mp hm with hEq | hm; · cases hEq
    rcases List.mem_cons.mp hm with hEq | hm; · cases hEq
    simp only [List.mem_append, remV, dumV, remE, List.mem_map, List.mem_filter,
      List.mem_flatMap, List.mem_pmap, decide_eq_true_eq] at hm
    rcases hm with (⟨⟨_, ⟨_, hp⟩, hEq⟩ | ⟨_, _, _, _, hEq⟩⟩) | ⟨_, _, hEq⟩
    · exact hp (Sum.inl.inj hEq)
    · cases hEq
    · cases hEq
  · intro hm; rcases List.mem_cons.mp hm with hEq | hm
    · exact hH_ne (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hEq)))
    simp only [List.mem_append, remV, dumV, remE, List.mem_map, List.mem_flatMap,
      List.mem_pmap] at hm
    rcases hm with (⟨_, _, hEq⟩ | ⟨_, _, _, _, hEq⟩) | ⟨e, he, hEq⟩
    · cases hEq
    · cases hEq
    · have hv : e = H := by
        simpa using congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hEq))
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_sort _).mp he)).2).1 hv
  · intro hm
    simp only [List.mem_append, remV, dumV, remE, List.mem_map, List.mem_flatMap,
      List.mem_pmap] at hm
    rcases hm with (⟨_, _, hEq⟩ | ⟨_, _, _, _, hEq⟩) | ⟨e, he, hEq⟩
    · cases hEq
    · cases hEq
    · have hv : e = H' := by
        simpa using congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj hEq))
      exact (Finset.mem_erase.mp ((Finset.mem_sort _).mp he)).1 hv

private lemma mem_validAuxList {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (v : ValidAuxItem J) : v ∈ validAuxList hH_mem hH'_mem := by
  rw [validAuxList]
  rcases v with p | ⟨p, t⟩ | ⟨e, heJ⟩
  · by_cases hp : p = (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4))
    · subst hp; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨mem_allVertices _, by simp [hp]⟩, rfl⟩)))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨p, mem_allVertices _, List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩⟩)))))
  · by_cases heH : e = H
    · subst heH; exact List.mem_cons_of_mem _ List.mem_cons_self
    · by_cases heH' : e = H'
      · subst heH'; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_pmap.mpr ⟨e, (Finset.mem_sort _).mpr
            (Finset.mem_erase.mpr ⟨heH', Finset.mem_erase.mpr ⟨heH, heJ⟩⟩), rfl⟩))))

/-- Bijection between positions in `auxItemList J H H'` and tagged items in `ValidAuxItem J`. -/
def auxItemEquiv {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') : Fin (auxItemList J H H').length ≃ ValidAuxItem J :=
  (finCongr (by rw [auxItemList_eq_map_valid hH_mem hH'_mem, List.length_map])).trans
    { toFun := fun k ↦ (validAuxList hH_mem hH'_mem)[k]
      invFun := fun v ↦ ⟨(validAuxList hH_mem hH'_mem).idxOf v,
        List.idxOf_lt_length_of_mem (mem_validAuxList hH_mem hH'_mem v)⟩
      left_inv := fun k ↦ Fin.ext
        ((validAuxList_nodup hH_mem hH'_mem hH_ne).idxOf_getElem k.1 k.isLt)
      right_inv := fun v ↦ List.getElem_idxOf
        (List.idxOf_lt_length_of_mem (mem_validAuxList hH_mem hH'_mem v)) }

/-- Index `0` of `auxItemList` corresponds to the special real vertex `(u - 1, 3)`. -/
theorem auxItemEquiv_zero {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') :
    auxItemEquiv hH_mem hH'_mem hH_ne (auxSpecialVertIdx J H H') =
      Sum.inl (⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩, (3 : Fin 4)) := by rfl

/-- Index `1` of `auxItemList` corresponds to the first special hyperedge `H`. -/
theorem auxItemEquiv_one {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') :
    auxItemEquiv hH_mem hH'_mem hH_ne (auxFirstEdgeIdx J H H') =
      Sum.inr (Sum.inr ⟨H, hH_mem⟩) := by rfl

/-- Index `2` of `auxItemList` corresponds to the second special hyperedge `H'`. -/
theorem auxItemEquiv_two {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hH_mem : H ∈ J) (hH'_mem : H' ∈ J)
    (hH_ne : H ≠ H') :
    auxItemEquiv hH_mem hH'_mem hH_ne (auxSecondEdgeIdx J H H') =
      Sum.inr (Sum.inr ⟨H', hH'_mem⟩) := by rfl

private lemma list_getElem_eq_map_cast {α β : Type*} {l₁ : List β} {l₂ : List α} {f : α → β}
    (h : l₁ = l₂.map f) (hlen : l₁.length = l₂.length) (j : Fin l₁.length) :
    l₁[j.1] = f (l₂[finCongr hlen j]) := by
  subst h; simp

/-- Entry `k` of `auxItemList J H H'` equals the base-`r` radix packing of
`validItemVec (auxItemEquiv ... k)`. -/
theorem auxItemList_getElem_eq_radixPack {u : ℕ}
    {J : Finset (Fin u × Fin u × Fin u × Fin u)} {H H' : Fin u × Fin u × Fin u × Fin u}
    (hH_mem : H ∈ J) (hH'_mem : H' ∈ J) (hH_ne : H ≠ H')
    (k : Fin (auxItemList J H H').length) :
    (auxItemList J H H')[k.1] =
      radixPack (auxRadix u J.card) (validItemVec (auxItemEquiv hH_mem hH'_mem hH_ne k)) :=
  list_getElem_eq_map_cast (auxItemList_eq_map_valid hH_mem hH'_mem)
    (by rw [auxItemList_eq_map_valid hH_mem hH'_mem, List.length_map]) k

private lemma u_le_card_of_coversFourD {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hcov : CoversFourD J) : u ≤ J.card := by
  calc u = ∑ _i : Fin u, 1 := by simp
    _ ≤ ∑ i : Fin u, vertexMult J i 0 :=
      Finset.sum_le_sum fun i _ ↦ vertexMult_pos_of_coversFourD hcov i 0
    _ = J.card := sum_vertexMult_eq_card J 0

private lemma card_validAuxItem {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hcov : CoversFourD J) : Fintype.card (ValidAuxItem J) = 5 * J.card := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_sigma, Fintype.card_coe]
  have hsum_mult : ∑ p : Fin u × Fin 4, vertexMult J p.1 p.2 = 4 * J.card := by
    rw [Fintype.sum_prod_type_right]; simp_rw [sum_vertexMult_eq_card]; simp [Nat.mul_comm]
  have hsplit : (∑ p : Fin u × Fin 4, (vertexMult J p.1 p.2 - 1)) + 4 * u = 4 * J.card := by
    calc (∑ p : Fin u × Fin 4, (vertexMult J p.1 p.2 - 1)) + 4 * u
        = ∑ p : Fin u × Fin 4, ((vertexMult J p.1 p.2 - 1) + 1) := by
          rw [Finset.sum_add_distrib]; simp [Nat.mul_comm]
      _ = ∑ p : Fin u × Fin 4, vertexMult J p.1 p.2 := Finset.sum_congr rfl fun p _ ↦ by
          have := vertexMult_pos_of_coversFourD hcov p.1 p.2; omega
      _ = 4 * J.card := hsum_mult
  have := u_le_card_of_coversFourD hcov
  simp only [Fintype.card_fin]; omega

/-- The number of items in `auxItemList J H H'` is `5 * J.card`. -/
theorem auxItemList_length {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') :
    (auxItemList J H H').length = 5 * J.card := by
  have hcard := Fintype.card_congr (auxItemEquiv hH_mem hH'_mem hH_ne)
  rw [Fintype.card_fin] at hcard
  exact hcard.trans (card_validAuxItem hcov)

/-- The sum of all item sizes in `auxItemList J H H'` equals the sum of all bin sizes in
`auxBinList J`. -/
theorem auxItemList_sum {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {H H' : Fin u × Fin u × Fin u × Fin u} (hcov : CoversFourD J) (hH_mem : H ∈ J)
    (hH'_mem : H' ∈ J) (hH_ne : H ≠ H') :
    (auxItemList J H H').sum = (auxBinList J).sum := by
  let r := auxRadix u J.card
  rw [← Fin.sum_univ_getElem (auxItemList J H H')]
  have hget : (∑ k : Fin (auxItemList J H H').length, (auxItemList J H H')[k.1]) =
      ∑ v : ValidAuxItem J, radixPack r (validItemVec v) :=
    Fintype.sum_equiv (auxItemEquiv hH_mem hH'_mem hH_ne) _ _ fun k ↦
      auxItemList_getElem_eq_radixPack hH_mem hH'_mem hH_ne k
  rw [hget, sum_radixPack, auxBinList_sum, binWeight_def, radixPack_def]
  have hV : ∀ f : Fin u → Fin 4 → ℕ,
      (∑ i : Fin u, ∑ j : Fin 4, f i j) +
        (∑ i : Fin u, ∑ j : Fin 4, (vertexMult J i j - 1) * f i j) =
      ∑ i : Fin u, ∑ j : Fin 4, vertexMult J i j * f i j := fun f ↦ by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := vertexMult_pos_of_coversFourD hcov i j
    calc f i j + (vertexMult J i j - 1) * f i j = (1 + (vertexMult J i j - 1)) * f i j := by
          rw [Nat.add_mul, one_mul]
      _ = vertexMult J i j * f i j := by congr 1; omega
  have hvec : ∀ c : Fin 10, (∑ v : ValidAuxItem J, validItemVec v c) = J.card * binVec u c := by
    intro c
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
    simp only [validItemVec, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hcoe : (∑ x : {e : Fin u × Fin u × Fin u × Fin u // e ∈ J}, hyperedgeVec u x.1 c) =
        ∑ e ∈ J, hyperedgeVec u e c := by
      rw [← Finset.sum_attach J (fun e ↦ hyperedgeVec u e c)]; rfl
    have hdum : (∑ x : Fin u × Fin 4, (vertexMult J x.1 x.2 - 1) * dummyVertexVec u x.1 x.2 c) =
        ∑ i : Fin u, ∑ j : Fin 4, (vertexMult J i j - 1) * dummyVertexVec u i j c :=
      Fintype.sum_prod_type _
    rw [hcoe, hdum, binVec_def]
    by_cases hc4 : c.1 < 4
    · simp_rw [realVertexVec_eq_vertexVec, dummyVertexVec_eq_vertexVec, vertexVec_lt4 _ _ hc4]
      have he0 : ∑ e ∈ J, hyperedgeVec u e c = 0 :=
        Finset.sum_eq_zero fun e _ ↦ hyperedgeVec_lt4 e hc4
      rw [he0, add_zero, hV (fun _ j ↦ if c.1 = j.1 then 1 else 0),
        ite_eq_left (by omega), mul_one]
      have hj0 : (∑ i : Fin u, ∑ j : Fin 4, vertexMult J i j * (if c.1 = j.1 then 1 else 0)) =
          ∑ i : Fin u, vertexMult J i ⟨c.1, hc4⟩ := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single ⟨c.1, hc4⟩]
        · simp
        · intro j _ hj; simp [show c.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hj0, sum_vertexMult_eq_card]
    · by_cases hcEq4 : c.1 = 4
      · have hce : c = ⟨4, by decide⟩ := Fin.ext hcEq4
        rw [hce]
        simp_rw [realVertexVec_eq_vertexVec, dummyVertexVec_eq_vertexVec, vertexVec_4,
          hyperedgeVec_4]
        simp
      · by_cases hc9 : c.1 < 9
        · let j₀ : Fin 4 := ⟨c.1 - 5, by omega⟩
          have hce : c = ⟨j₀.1 + 5, by omega⟩ := Fin.ext (by simp [j₀]; omega)
          rw [hce]
          simp_rw [realVertexVec_eq_vertexVec, dummyVertexVec_eq_vertexVec, vertexVec_mid,
            hyperedgeVec_mid]
          rw [← add_assoc, hV (fun i j ↦ if j = j₀ then i.1 + 1 else 0),
            ite_eq_right (by omega), ite_eq_left (by omega)]
          have hj0 : (∑ i : Fin u, ∑ j : Fin 4,
              vertexMult J i j * (if j = j₀ then i.1 + 1 else 0)) =
              ∑ i : Fin u, vertexMult J i j₀ * (i.1 + 1) := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfw : (∑ i : Fin u, ∑ e ∈ J.filter (fun e ↦ fourTupleCoord e j₀ = i),
                ((fourTupleCoord e j₀).1 + 1)) = ∑ e ∈ J, ((fourTupleCoord e j₀).1 + 1) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
          have hfib : ∑ e ∈ J, ((fourTupleCoord e j₀).1 + 1) =
              ∑ i : Fin u, vertexMult J i j₀ * (i.1 + 1) := by
            rw [← hfw]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hc : ∑ e ∈ J.filter (fun e ↦ fourTupleCoord e j₀ = i),
                ((fourTupleCoord e j₀).1 + 1) =
                ∑ _e ∈ J.filter (fun e ↦ fourTupleCoord e j₀ = i), (i.1 + 1) :=
              Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
            rw [hc, Finset.sum_const, smul_eq_mul, vertexMult_def]
          rw [hj0, ← hfib, ← Finset.sum_add_distrib]
          calc ∑ e ∈ J, (((fourTupleCoord e j₀).1 + 1) + (u - ((fourTupleCoord e j₀).1 + 1)))
              = ∑ _e ∈ J, u := Finset.sum_congr rfl fun e _ ↦ by
                have := (fourTupleCoord e j₀).isLt; omega
            _ = J.card * u := by simp [smul_eq_mul]
        · have hc10 := c.isLt
          have hce : c = ⟨9, by decide⟩ := Fin.ext (by change c.1 = 9; omega)
          rw [hce]
          simp_rw [realVertexVec_eq_vertexVec, dummyVertexVec_eq_vertexVec, vertexVec_9,
            hyperedgeVec_9]
          rw [Finset.sum_const_zero, add_zero, ite_eq_right (by decide),
            ite_eq_right (by decide)]
          have hreal : ∑ _i : Fin u, ∑ _j : Fin 4, 3 = 12 * u := by simp [Nat.mul_comm]
          have hbeta : ∑ j : Fin 4, betaCoeff j = 12 := by decide
          have hdummy : (∑ i : Fin u, ∑ j : Fin 4, (vertexMult J i j - 1) * betaCoeff j) =
              (J.card - u) * 12 := by
            rw [Finset.sum_comm]
            have hinner : ∀ j : Fin 4, (∑ i : Fin u, (vertexMult J i j - 1) * betaCoeff j) =
                (J.card - u) * betaCoeff j := fun j ↦ by
              rw [← Finset.sum_mul]; congr 1
              have h1 : (∑ i : Fin u, (vertexMult J i j - 1)) + u =
                  ∑ i : Fin u, vertexMult J i j := by
                calc (∑ i : Fin u, (vertexMult J i j - 1)) + u
                    = ∑ i : Fin u, ((vertexMult J i j - 1) + 1) := by
                      rw [Finset.sum_add_distrib]; simp
                  _ = ∑ i : Fin u, vertexMult J i j := Finset.sum_congr rfl fun i _ ↦ by
                      have := vertexMult_pos_of_coversFourD hcov i j; omega
              rw [sum_vertexMult_eq_card] at h1; omega
            simp_rw [hinner, ← Finset.mul_sum, hbeta]
          have huJ := u_le_card_of_coversFourD hcov
          rw [hreal, hdummy, Nat.sub_mul]
          have h12 : 12 * u ≤ 12 * J.card := Nat.mul_le_mul_left 12 huJ
          rw [Nat.mul_comm J.card 12]; omega
  rw [radixPack_def]; simp_rw [hvec, mul_assoc, ← Finset.mul_sum]; rfl

end AuxInstance

/-! ### Abstract Matching Removal and Auxiliary Assignment Equivalence -/

section AuxPlacementCore

/-- For any hypergraph `J ⊆ (Fin u)^4` in which `H ≠ H'` are the unique hyperedges with 4th
coordinate `u - 1`, a 4D-matching of `J \ {H'}` is precisely a 4D-matching of `J` containing
`H`. -/
theorem isFourDMatching_mem_first_iff_erase_second {u : ℕ}
    {J : Finset (Fin u × Fin u × Fin u × Fin u)} {H H' : Fin u × Fin u × Fin u × Fin u}
    (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u) (hH'_last : H'.2.2.2.1 + 1 = u)
    (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H')
    {M : Finset (Fin u × Fin u × Fin u × Fin u)} :
    IsFourDMatching (J.erase H') M ↔ IsFourDMatching J M ∧ H ∈ M := by
  constructor
  · intro hM
    have hsub : M ⊆ J := hM.1.trans (Finset.erase_subset _ _)
    have hMJ : IsFourDMatching J M := ⟨hsub, hM.2.1, hM.2.2⟩
    refine ⟨hMJ, ?_⟩
    obtain ⟨e, ⟨heM, he4⟩, _⟩ :=
      hMJ.existsUnique_coords.2.2.2 ⟨u - 1, Nat.sub_lt H.1.pos Nat.one_pos⟩
    have he4_val : e.2.2.2.1 + 1 = u := by
      have := congrArg Fin.val he4; dsimp at this; have := H.1.pos; omega
    rcases honly e (hsub heM) he4_val with rfl | rfl
    · exact heM
    · exact absurd (hM.1 heM) (Finset.notMem_erase _ _)
  · rintro ⟨hMJ, hHM⟩
    refine ⟨fun e heM ↦ Finset.mem_erase.mpr ⟨fun heH' ↦ ?_, hMJ.1 heM⟩, hMJ.2.1, hMJ.2.2⟩
    have he4 : e.2.2.2.1 + 1 = u := heH' ▸ hH'_last
    exact (hMJ.2.2 e heM H hHM (fun h ↦ hH_ne (h.symm.trans heH'))).2.2.2 (Fin.ext (by omega))

/-- Symmetric form of `isFourDMatching_mem_first_iff_erase_second`: a 4D-matching of `J \ {H}`
is precisely a 4D-matching of `J` containing `H'`. -/
theorem isFourDMatching_mem_second_iff_erase_first {u : ℕ}
    {J : Finset (Fin u × Fin u × Fin u × Fin u)} {H H' : Fin u × Fin u × Fin u × Fin u}
    (hH_ne : H ≠ H') (hH_last : H.2.2.2.1 + 1 = u) (hH'_last : H'.2.2.2.1 + 1 = u)
    (honly : ∀ e ∈ J, e.2.2.2.1 + 1 = u → e = H ∨ e = H')
    {M : Finset (Fin u × Fin u × Fin u × Fin u)} :
    IsFourDMatching (J.erase H) M ↔ IsFourDMatching J M ∧ H' ∈ M :=
  isFourDMatching_mem_first_iff_erase_second hH_ne.symm hH'_last hH_last
    (fun e heJ he4 ↦ (honly e heJ he4).symm)

/-- An assignment `g : ValidAuxItem J → Fin J.card` of auxiliary items to bins satisfies
`IsAuxAssignWithOffset J off g` if each bin's radix-packed item sum plus `off b` equals
`binWeight u (auxRadix u J.card)`. -/
def IsAuxAssignWithOffset {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (off : Fin J.card → ℤ) (g : ValidAuxItem J → Fin J.card) : Prop :=
  ∀ b : Fin J.card,
    off b + (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
      (radixPack (auxRadix u J.card) (validItemVec v) : ℤ)) =
      (binWeight u (auxRadix u J.card) : ℤ)

/-- When every bin offset lies strictly in `(-r, r)`, `IsAuxAssignWithOffset J off g` holds iff
every offset vanishes and each bin matches `binVec u` coordinatewise across all 10 coordinates. -/
theorem isAuxAssignWithOffset_iff {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hcov : CoversFourD J) (hJ_pos : 1 ≤ J.card) {off : Fin J.card → ℤ}
    (hoff_lo : ∀ b, -(auxRadix u J.card : ℤ) < off b)
    (hoff_hi : ∀ b, off b < (auxRadix u J.card : ℤ))
    (g : ValidAuxItem J → Fin J.card) :
    IsAuxAssignWithOffset J off g ↔
      (∀ b, off b = 0) ∧
      ∀ b : Fin J.card, ∀ k : Fin 10,
        (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) = binVec u k := by
  let r := auxRadix u J.card
  have hstep : ∀ b : Fin J.card,
      (off b + (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
        (radixPack r (validItemVec v) : ℤ)) = (binWeight u r : ℤ)) ↔
      (off b = 0 ∧
        ∀ k : Fin 10, (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) =
          binVec u k) := fun b ↦ by
    have hsum : (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b),
        (radixPack r (validItemVec v) : ℤ)) =
        (radixPack r (fun k ↦ ∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) :
          ℤ) := by rw [← Nat.cast_sum, sum_radixPack]
    rw [hsum, binWeight_def]
    have hv : ∀ k : Fin 10,
        (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) < r := fun k ↦ by
      calc (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v ↦ g v = b), max 4 u :=
            Finset.sum_le_sum fun v _ ↦ validItemVec_le_max v k
        _ = (Finset.univ.filter (fun v ↦ g v = b)).card * max 4 u := by simp [smul_eq_mul]
        _ ≤ Fintype.card (ValidAuxItem J) * max 4 u :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = max 4 u * (5 * J.card) := by rw [card_validAuxItem hcov, Nat.mul_comm]
        _ < r := max_mul_five_lt_auxRadix u J.card
    rw [radixPack_int_offset_eq_iff (hoff_lo b) (hoff_hi b) hv (binVec_lt_auxRadix hJ_pos)]
    simp [funext_iff]
  exact ⟨fun h ↦ ⟨fun b ↦ ((hstep b).mp (h b)).1, fun b ↦ ((hstep b).mp (h b)).2⟩,
    fun ⟨h0, hbin⟩ b ↦ (hstep b).mpr ⟨h0 b, hbin b⟩⟩

private lemma sum_validItemVec_filter {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (g : ValidAuxItem J → Fin J.card) (b : Fin J.card) (k : Fin 10) :
    (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b),
        realVertexVec u p.1 p.2 k) +
      (∑ x ∈ Finset.univ.filter (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
        g (Sum.inr (Sum.inl x)) = b), dummyVertexVec u x.1.1 x.1.2 k) +
      (∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b),
        hyperedgeVec u e.1 k) := by
  simp only [Finset.sum_filter, Fintype.sum_sum_type, add_assoc]; rfl

private lemma gEdge_bijective {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {g : ValidAuxItem J → Fin J.card}
    (hbin : ∀ b : Fin J.card, ∀ k : Fin 10,
      (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) = binVec u k) :
    Function.Bijective (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e))) := by
  have hcard1 : ∀ b : Fin J.card,
      (Finset.univ.filter fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b).card = 1 := by
    intro b; have h4 := hbin b ⟨4, by omega⟩; rw [sum_validItemVec_filter] at h4
    have hr0 : (∑ p ∈ Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b),
        realVertexVec u p.1 p.2 ⟨4, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by rw [realVertexVec_eq_vertexVec, vertexVec_4]
    have hd0 : (∑ x ∈ Finset.univ.filter
        (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
          g (Sum.inr (Sum.inl x)) = b),
        dummyVertexVec u x.1.1 x.1.2 ⟨4, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [dummyVertexVec_eq_vertexVec, vertexVec_4]
    have he1 : (∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b),
        hyperedgeVec u e.1 ⟨4, by omega⟩) =
        (Finset.univ.filter fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b).card := by
      simp_rw [hyperedgeVec_4]; simp
    have hb4 : binVec u ⟨4, by omega⟩ = 1 := by rw [binVec_def]; simp
    omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun e₁ e₂ heq ↦ ?_, by simp⟩
  exact Finset.card_le_one.mp (hcard1 (g (Sum.inr (Sum.inr e₁)))).le
    e₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    e₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)

private lemma sum_vertexVec_split {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (g : ValidAuxItem J → Fin J.card) (b : Fin J.card) (k : Fin 10)
    (w : Fin u → Fin 4 → ℕ) (hw_r : ∀ i j, realVertexVec u i j k = w i j)
    (hw_d : ∀ i j, dummyVertexVec u i j k = w i j) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b),
      realVertexVec u p.1 p.2 k) +
      (∑ x ∈ Finset.univ.filter (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
        g (Sum.inr (Sum.inl x)) = b), dummyVertexVec u x.1.1 x.1.2 k) =
      ∑ j : Fin 4,
        ((∑ i ∈ Finset.univ.filter (fun i : Fin u ↦ g (Sum.inl (i, j)) = b), w i j) +
         (∑ x ∈ Finset.univ.filter (fun x : Σ i : Fin u, Fin (vertexMult J i j - 1) ↦
           g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b), w x.1 j)) := by
  simp only [hw_r, hw_d, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_add_distrib]; congr 1
  rw [Fintype.sum_sigma, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma]

private lemma part_card_eq_one {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {g : ValidAuxItem J → Fin J.card}
    (hbin : ∀ b : Fin J.card, ∀ k : Fin 10,
      (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) = binVec u k)
    (b : Fin J.card) (j : Fin 4) :
    (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, j)) = b).card +
      (Finset.univ.filter fun x : Σ i : Fin u, Fin (vertexMult J i j - 1) ↦
        g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b).card = 1 := by
  have hk := hbin b ⟨j.1, by omega⟩; rw [sum_validItemVec_filter] at hk
  have he0 : (∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b),
      hyperedgeVec u e.1 ⟨j.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ hyperedgeVec_lt4 e.1 j.isLt
  have hreal : ∀ i j', realVertexVec u i j' ⟨j.1, by omega⟩ = if j' = j then 1 else 0 :=
    fun i j' ↦ by
      rw [realVertexVec_eq_vertexVec, vertexVec_lt4 _ _ j.isLt]
      congr 1; simp [Fin.ext_iff, eq_comm]
  have hdum : ∀ i j', dummyVertexVec u i j' ⟨j.1, by omega⟩ = if j' = j then 1 else 0 :=
    fun i j' ↦ by
      rw [dummyVertexVec_eq_vertexVec, vertexVec_lt4 _ _ j.isLt]
      congr 1; simp [Fin.ext_iff, eq_comm]
  rw [sum_vertexVec_split J g b ⟨j.1, by omega⟩ (fun _ j' ↦ if j' = j then 1 else 0) hreal hdum,
    he0, add_zero, Finset.sum_eq_single j] at hk
  · have hbinj : binVec u ⟨j.1, by omega⟩ = 1 := by
      rw [binVec_def, ite_eq_left (by omega : j.1 < 5)]
    simp only [↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one] at hk; omega
  · intro j' _ hj'; simp [hj']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma vertex_coord_eq_of_bin {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {g : ValidAuxItem J → Fin J.card}
    (hbin : ∀ b : Fin J.card, ∀ k : Fin 10,
      (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) = binVec u k)
    {b : Fin J.card} {e : {e // e ∈ J}} (he : g (Sum.inr (Sum.inr e)) = b)
    {i : Fin u} {j : Fin 4}
    (hvert : g (Sum.inl (i, j)) = b ∨
      ∃ t : Fin (vertexMult J i j - 1), g (Sum.inr (Sum.inl ⟨(i, j), t⟩)) = b) :
    i = fourTupleCoord e.1 j := by
  have hk := hbin b ⟨j.1 + 5, by omega⟩; rw [sum_validItemVec_filter] at hk
  have hcard_e := gEdge_bijective hbin
  have hfe : Finset.univ.filter (fun e' : {e' // e' ∈ J} ↦ g (Sum.inr (Sum.inr e')) = b) = {e} := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ hcard_e.1 (h.trans he.symm), fun h ↦ h ▸ he⟩
  have he_sum : (∑ e' ∈ Finset.univ.filter (fun e' : {e' // e' ∈ J} ↦ g (Sum.inr (Sum.inr e')) = b),
      hyperedgeVec u e'.1 ⟨j.1 + 5, by omega⟩) = u - ((fourTupleCoord e.1 j).1 + 1) := by
    rw [hfe, Finset.sum_singleton, hyperedgeVec_mid]
  have hreal : ∀ i' j', realVertexVec u i' j' ⟨j.1 + 5, by omega⟩ =
      if j' = j then i'.1 + 1 else 0 := fun i' j' ↦ by
    rw [realVertexVec_eq_vertexVec, vertexVec_mid]
  have hdum : ∀ i' j', dummyVertexVec u i' j' ⟨j.1 + 5, by omega⟩ =
      if j' = j then i'.1 + 1 else 0 := fun i' j' ↦ by
    rw [dummyVertexVec_eq_vertexVec, vertexVec_mid]
  rw [sum_vertexVec_split J g b ⟨j.1 + 5, by omega⟩ (fun i' j' ↦ if j' = j then i'.1 + 1 else 0)
    hreal hdum, he_sum, Finset.sum_eq_single j] at hk
  · have hpc := part_card_eq_one hbin b j
    have hbin_u : binVec u ⟨j.1 + 5, by omega⟩ = u := by
      rw [binVec_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
    have hv_sum : (∑ i' ∈ Finset.univ.filter (fun i' : Fin u ↦ g (Sum.inl (i', j)) = b),
        (i'.1 + 1)) +
        (∑ x ∈ Finset.univ.filter (fun x : Σ i' : Fin u, Fin (vertexMult J i' j - 1) ↦
          g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b), (x.1.1 + 1)) = i.1 + 1 := by
      rcases hvert with hr | ⟨t, hd⟩
      · have hf1 : Finset.univ.filter (fun i' : Fin u ↦ g (Sum.inl (i', j)) = b) = {i} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩,
            fun i' hi' ↦ Finset.card_le_one.mp (by omega :
              (Finset.univ.filter fun i' : Fin u ↦ g (Sum.inl (i', j)) = b).card ≤ 1)
              i' hi' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩
        have hpos1 : 0 < (Finset.univ.filter fun i' : Fin u ↦ g (Sum.inl (i', j)) = b).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
        have hf2 : Finset.univ.filter (fun x : Σ i' : Fin u, Fin (vertexMult J i' j - 1) ↦
            g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b) = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hf1, hf2, Finset.sum_singleton, Finset.sum_empty, add_zero]
      · have hf2 : Finset.univ.filter (fun x : Σ i' : Fin u, Fin (vertexMult J i' j - 1) ↦
            g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b) = {⟨i, t⟩} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
            fun x hx ↦ Finset.card_le_one.mp (by omega :
              (Finset.univ.filter fun x : Σ i' : Fin u, Fin (vertexMult J i' j - 1) ↦
                g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b).card ≤ 1)
              x hx ⟨i, t⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)⟩
        have hpos2 : 0 < (Finset.univ.filter fun x : Σ i' : Fin u, Fin (vertexMult J i' j - 1) ↦
            g (Sum.inr (Sum.inl ⟨(x.1, j), x.2⟩)) = b).card :=
          Finset.card_pos.mpr ⟨⟨i, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
        have hf1 : Finset.univ.filter (fun i' : Fin u ↦ g (Sum.inl (i', j)) = b) = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        rw [hf1, hf2, Finset.sum_empty, Finset.sum_singleton, zero_add]
    simp only [↓reduceIte] at hk; rw [hv_sum, hbin_u] at hk
    exact Fin.ext (by have := (fourTupleCoord e.1 j).isLt; omega)
  · intro j' _ hj'; simp [hj']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma purity_of_bin {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {g : ValidAuxItem J → Fin J.card}
    (hbin : ∀ b : Fin J.card, ∀ k : Fin 10,
      (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) = binVec u k)
    (b : Fin J.card) (j : Fin 4) :
    (∃ i : Fin u, g (Sum.inl (i, j)) = b) ↔ (∃ i : Fin u, g (Sum.inl (i, 0)) = b) := by
  classical
  let c : Fin 4 → Bool := fun j' ↦ decide (∃ i : Fin u, g (Sum.inl (i, j')) = b)
  have hk := hbin b ⟨9, by omega⟩; rw [sum_validItemVec_filter] at hk
  have he0 : (∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)) = b),
      hyperedgeVec u e.1 ⟨9, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ hyperedgeVec_9 e.1
  have hreal : (∑ p ∈ Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b),
      realVertexVec u p.1 p.2 ⟨9, by omega⟩) = ∑ j' : Fin 4, if c j' then 3 else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hpc := part_card_eq_one hbin b j'
    by_cases hc : c j' = true
    · obtain ⟨i₀, hi₀⟩ := decide_eq_true_eq.mp hc
      have hfilt : Finset.univ.filter (fun i : Fin u ↦ g (Sum.inl (i, j')) = b) = {i₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩,
          fun i' hi' ↦ Finset.card_le_one.mp (by omega :
            (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, j')) = b).card ≤ 1)
            i' hi' i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)⟩
      simp_rw [realVertexVec_eq_vertexVec, vertexVec_9]
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton, hc]; rfl
    · have hnone : ∀ i : Fin u, g (Sum.inl (i, j')) ≠ b := fun i hi ↦ hc (decide_eq_true ⟨i, hi⟩)
      simp [Bool.eq_false_iff.mpr hc, hnone]
  have hdum : (∑ x ∈ Finset.univ.filter
      (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
        g (Sum.inr (Sum.inl x)) = b),
      dummyVertexVec u x.1.1 x.1.2 ⟨9, by omega⟩) =
      ∑ j' : Fin 4, if c j' then 0 else betaCoeff j' := by
    rw [Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hpc := part_card_eq_one hbin b j'
    simp_rw [dummyVertexVec_eq_vertexVec, vertexVec_9]
    have hsig := (Fintype.sum_sigma (fun x : Σ i : Fin u, Fin (vertexMult J i j' - 1) ↦
      if g (Sum.inr (Sum.inl ⟨(x.1, j'), x.2⟩)) = b then betaCoeff j' else 0)).symm
    rw [hsig, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    by_cases hc : c j' = true
    · obtain ⟨i₀, hi₀⟩ := decide_eq_true_eq.mp hc
      have hc1 : 0 < (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, j')) = b).card :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      rw [(by omega : (Finset.univ.filter fun x : Σ i : Fin u, Fin (vertexMult J i j' - 1) ↦
        g (Sum.inr (Sum.inl ⟨(x.1, j'), x.2⟩)) = b).card = 0), zero_mul, hc]; rfl
    · have hnone : (Finset.univ.filter fun i : Fin u ↦ g (Sum.inl (i, j')) = b).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦
          hc (decide_eq_true ⟨i, hi⟩))
      rw [(by omega : (Finset.univ.filter fun x : Σ i : Fin u, Fin (vertexMult J i j' - 1) ↦
        g (Sum.inr (Sum.inl ⟨(x.1, j'), x.2⟩)) = b).card = 1), one_mul,
        Bool.eq_false_iff.mpr hc]; rfl
  have hb9 : binVec u ⟨9, by omega⟩ = 12 := by rw [binVec_def]; simp
  rw [hreal, hdum, he0, add_zero, hb9, ← Finset.sum_add_distrib] at hk
  have hite : ∀ (q : Bool) (x y : ℕ), (if q = true then x else 0) + (if q = true then 0 else y) =
      if q = true then x else y := fun q x y ↦ by cases q <;> simp
  have hsplit : (∑ j' : Fin 4, ((if c j' then 3 else 0) + (if c j' then 0 else betaCoeff j'))) =
      (if c 0 then 3 else betaCoeff 0) + (if c 1 then 3 else betaCoeff 1) +
        (if c 2 then 3 else betaCoeff 2) + (if c 3 then 3 else betaCoeff 3) := by
    rw [Fin.sum_univ_four]; simp only [hite]
  rw [hsplit, tenth_coord_purity_iff] at hk
  have hall : ∀ j' : Fin 4, c j' = c 0 := fun j' ↦ by
    rcases j' with ⟨_ | _ | _ | _ | _, _⟩
    · rfl
    · exact hk.1.symm
    · exact hk.2.1.symm.trans hk.1.symm
    · exact hk.2.2.symm.trans (hk.2.1.symm.trans hk.1.symm)
    · omega
  simpa [c, decide_eq_true_eq] using congrArg (· = true) (hall j)

/-- Symmetry fiber over a fixed 4D-matching `M` of `J`: a bin-to-hyperedge bijection together
with dummy-item assignments for each vertex `(i, j)` onto the unmatched hyperedges incident to
`(i, j)`. -/
abbrev AuxPlacementSymm {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (M : Finset (Fin u × Fin u × Fin u × Fin u)) : Type :=
  (Fin J.card ≃ {e : Fin u × Fin u × Fin u × Fin u // e ∈ J}) ×
    ∀ p : Fin u × Fin 4,
      Fin (vertexMult J p.1 p.2 - 1) ≃
        {e : Fin u × Fin u × Fin u × Fin u //
          e ∈ (J.filter (fun e ↦ fourTupleCoord e p.2 = p.1)) \ M}

private lemma card_sdiff_matching {u : ℕ} {J M : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hM : IsFourDMatching J M) (p : Fin u × Fin 4) :
    Fintype.card {e : Fin u × Fin u × Fin u × Fin u //
        e ∈ (J.filter (fun e ↦ fourTupleCoord e p.2 = p.1)) \ M} =
      vertexMult J p.1 p.2 - 1 := by
  have hex : ∃! e, e ∈ M ∧ fourTupleCoord e p.2 = p.1 := by
    rcases p.2 with ⟨_ | _ | _ | _ | _, _⟩
    · exact hM.existsUnique_coords.1 p.1
    · exact hM.existsUnique_coords.2.1 p.1
    · exact hM.existsUnique_coords.2.2.1 p.1
    · exact hM.existsUnique_coords.2.2.2 p.1
    · omega
  obtain ⟨e0, ⟨he0M, he0p⟩, he0uniq⟩ := hex
  have hsdiff : (J.filter (fun e ↦ fourTupleCoord e p.2 = p.1)) \ M =
      (J.filter (fun e ↦ fourTupleCoord e p.2 = p.1)).erase e0 := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨heJ, hep⟩, heM⟩ ↦ ⟨fun h ↦ heM (h ▸ he0M), heJ, hep⟩,
      fun ⟨hne, heJ, hep⟩ ↦ ⟨⟨heJ, hep⟩, fun heM ↦ hne (he0uniq e ⟨heM, hep⟩)⟩⟩
  rw [Fintype.card_coe, hsdiff,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hM.1 he0M, he0p⟩), vertexMult_def]

/-- The cardinality of the symmetry fiber `AuxPlacementSymm J M` equals `deltaFactor J` for every
4D-matching `M` of `J`. -/
theorem card_auxPlacementSymm {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    {M : Finset (Fin u × Fin u × Fin u × Fin u)} (hM : IsFourDMatching J M) :
    Fintype.card (AuxPlacementSymm J M) = deltaFactor J := by
  classical
  rw [Fintype.card_prod, Fintype.card_pi, deltaFactor_def]
  have eJ : Fin J.card ≃ {e : Fin u × Fin u × Fin u × Fin u // e ∈ J} :=
    Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_equiv eJ, Fintype.card_fin]; congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have ep := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, card_sdiff_matching hM p] :
      Fintype.card (Fin (vertexMult J p.1 p.2 - 1)) =
      Fintype.card {e : Fin u × Fin u × Fin u × Fin u //
        e ∈ (J.filter (fun e ↦ fourTupleCoord e p.2 = p.1)) \ M})
  rw [Fintype.card_equiv ep, Fintype.card_fin]

private noncomputable def matchEdgeAt {u : ℕ} {J M : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hM : IsFourDMatching J M) (i : Fin u) (j : Fin 4) :
    {e : Fin u × Fin u × Fin u × Fin u // e ∈ M ∧ fourTupleCoord e j = i} :=
  have hex : ∃! e, e ∈ M ∧ fourTupleCoord e j = i := by
    rcases j with ⟨_ | _ | _ | _ | _, _⟩
    · exact hM.existsUnique_coords.1 i
    · exact hM.existsUnique_coords.2.1 i
    · exact hM.existsUnique_coords.2.2.1 i
    · exact hM.existsUnique_coords.2.2.2 i
    · omega
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

private lemma matchEdgeAt_unique {u : ℕ} {J M : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hM : IsFourDMatching J M) {i : Fin u} {j : Fin 4} {e : Fin u × Fin u × Fin u × Fin u}
    (heM : e ∈ M) (hej : fourTupleCoord e j = i) : e = (matchEdgeAt hM i j).1 := by
  have hex : ∃! e', e' ∈ M ∧ fourTupleCoord e' j = i := by
    rcases j with ⟨_ | _ | _ | _ | _, _⟩
    · exact hM.existsUnique_coords.1 i
    · exact hM.existsUnique_coords.2.1 i
    · exact hM.existsUnique_coords.2.2.1 i
    · exact hM.existsUnique_coords.2.2.2 i
    · omega
  exact ((Classical.choose_spec hex).2 e ⟨heM, hej⟩).trans
    ((Classical.choose_spec hex).2 _ (matchEdgeAt hM i j).2).symm

private lemma hyperedge_plus_four_vertex {u : ℕ} (e : Fin u × Fin u × Fin u × Fin u)
    (c : Fin 4 → ℕ) (hc : ∑ j : Fin 4, c j = 12) (k : Fin 10) :
    (∑ j : Fin 4, vertexVec u (fourTupleCoord e j) j (c j) k) + hyperedgeVec u e k =
      binVec u k := by
  rw [binVec_def]
  by_cases hc4 : k.1 < 4
  · have hs : (∑ j : Fin 4, vertexVec u (fourTupleCoord e j) j (c j) k) = 1 := by
      rw [Finset.sum_eq_single ⟨k.1, hc4⟩]
      · rw [vertexVec_lt4 _ _ hc4]; simp
      · intro j _ hj; rw [vertexVec_lt4 _ _ hc4, ite_eq_right (fun h ↦ hj (Fin.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs, hyperedgeVec_lt4 e hc4, add_zero, ite_eq_left (by omega)]
  · by_cases hcEq4 : k.1 = 4
    · have hce : k = ⟨4, by decide⟩ := Fin.ext hcEq4
      rw [hce]
      have hs : (∑ j : Fin 4, vertexVec u (fourTupleCoord e j) j (c j) ⟨4, by decide⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ vertexVec_4 _ _
      rw [hs, hyperedgeVec_4, zero_add, ite_eq_left (by decide)]
    · by_cases hc9 : k.1 < 9
      · let j₀ : Fin 4 := ⟨k.1 - 5, by omega⟩
        have hce : k = ⟨j₀.1 + 5, by omega⟩ := Fin.ext (by simp [j₀]; omega)
        rw [hce]
        have hs : (∑ j : Fin 4, vertexVec u (fourTupleCoord e j) j (c j) ⟨j₀.1 + 5, by omega⟩) =
            (fourTupleCoord e j₀).1 + 1 := by
          rw [Finset.sum_eq_single j₀]
          · rw [vertexVec_mid]; simp
          · intro j _ hj; rw [vertexVec_mid, ite_eq_right hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs, hyperedgeVec_mid, ite_eq_right (by change ¬(j₀.1 + 5 < 5); omega),
          ite_eq_left (by change j₀.1 + 5 < 9; omega)]
        have := (fourTupleCoord e j₀).isLt; omega
      · have hk10 := k.isLt
        have hce : k = ⟨9, by decide⟩ := Fin.ext (by change k.1 = 9; omega)
        rw [hce]
        simp_rw [vertexVec_9, hyperedgeVec_9]
        rw [hc, add_zero, ite_eq_right (by decide), ite_eq_right (by decide)]

private lemma zero_lt_auxRadix_int (u m : ℕ) : (0 : ℤ) < (auxRadix u m : ℤ) := by
  have := sixteen_le_auxRadix u m; omega

private lemma neg_auxRadix_lt_zero_int (u m : ℕ) : -(auxRadix u m : ℤ) < 0 := by
  have := sixteen_le_auxRadix u m; omega

private lemma auxPlacementSymm_heq {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    {M₁ M₂ : {M // IsFourDMatching J M}} (hM : M₁ = M₂)
    {d₁ : AuxPlacementSymm J M₁.1} {d₂ : AuxPlacementSymm J M₂.1}
    (hπ : d₁.1 = d₂.1) (hψ : ∀ p t, (d₁.2 p t).1 = (d₂.2 p t).1) :
    HEq d₁ d₂ := by
  subst hM
  exact heq_of_eq (Prod.ext hπ (funext fun p ↦ Equiv.ext fun t ↦ Subtype.ext (hψ p t)))

private noncomputable def auxAssignMatching {u : ℕ}
    (J : Finset (Fin u × Fin u × Fin u × Fin u))
    {g : ValidAuxItem J → Fin J.card}
    (hbin : ∀ b : Fin J.card, ∀ k : Fin 10,
      (∑ v ∈ Finset.univ.filter (fun v ↦ g v = b), validItemVec v k) = binVec u k) :
    {M : Finset (Fin u × Fin u × Fin u × Fin u) // IsFourDMatching J M} := by
  classical
  let eBij := Equiv.ofBijective (fun e : {e // e ∈ J} ↦ g (Sum.inr (Sum.inr e)))
    (gEdge_bijective hbin)
  let π := eBij.symm
  let M : Finset (Fin u × Fin u × Fin u × Fin u) := J.filter fun e ↦
    ∃ he : e ∈ J, ∃ i : Fin u, g (Sum.inl (i, 0)) = g (Sum.inr (Sum.inr ⟨e, he⟩))
  have hM_mem : ∀ e, e ∈ M ↔ ∃ he : e ∈ J, ∃ i : Fin u,
      g (Sum.inl (i, 0)) = g (Sum.inr (Sum.inr ⟨e, he⟩)) := fun e ↦ by
    simp only [M, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun ⟨he, i, hi⟩ ↦ ⟨he, he, i, hi⟩⟩
  have hex_coord : ∀ (j : Fin 4) (i : Fin u), ∃! e, e ∈ M ∧ fourTupleCoord e j = i := by
    intro j i
    let b := g (Sum.inl (i, j)); let e := π b
    have he_edge : g (Sum.inr (Sum.inr e)) = b := eBij.apply_symm_apply b
    have he_coord : i = fourTupleCoord e.1 j := vertex_coord_eq_of_bin hbin he_edge (Or.inl rfl)
    have he_M : e.1 ∈ M := (hM_mem e.1).mpr ⟨e.2, by
      obtain ⟨i₀, hi₀⟩ := (purity_of_bin hbin b j).mp ⟨i, rfl⟩
      exact ⟨i₀, hi₀.trans he_edge.symm⟩⟩
    refine ⟨e.1, ⟨he_M, he_coord.symm⟩, fun e' ⟨he'M, he'coord⟩ ↦ ?_⟩
    obtain ⟨he'J, i₀, hi₀⟩ := (hM_mem e').mp he'M
    obtain ⟨i', hi'⟩ := (purity_of_bin hbin (g (Sum.inr (Sum.inr ⟨e', he'J⟩))) j).mpr ⟨i₀, hi₀⟩
    have he'coord2 : i' = fourTupleCoord e' j := vertex_coord_eq_of_bin hbin rfl (Or.inl hi')
    have hb_eq : g (Sum.inr (Sum.inr ⟨e', he'J⟩)) = b :=
      hi'.symm.trans (congrArg (fun x ↦ g (Sum.inl (x, j))) (he'coord2.trans he'coord))
    exact congrArg Subtype.val (eBij.injective (hb_eq.trans he_edge.symm))
  refine ⟨M, Finset.filter_subset _ _, ?_, ?_⟩
  · have hbij : Function.Bijective (fun e : M ↦ e.1.1) :=
      ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦
        Subtype.ext ((hex_coord 0 e₁.1).unique ⟨he₁, rfl⟩ ⟨he₂, h.symm⟩),
      fun i ↦ by rcases hex_coord 0 i with ⟨e, ⟨heM, he1⟩, _⟩; exact ⟨⟨e, heM⟩, he1⟩⟩
    simpa [Fintype.card_coe] using Fintype.card_of_bijective hbij
  · intro e₁ he₁ e₂ he₂ hne
    refine ⟨fun h ↦ hne ((hex_coord 0 e₁.1).unique ⟨he₁, rfl⟩ ⟨he₂, h.symm⟩),
      fun h ↦ hne ((hex_coord 1 e₁.2.1).unique ⟨he₁, rfl⟩ ⟨he₂, h.symm⟩),
      fun h ↦ hne ((hex_coord 2 e₁.2.2.1).unique ⟨he₁, rfl⟩ ⟨he₂, h.symm⟩),
      fun h ↦ hne ((hex_coord 3 e₁.2.2.2).unique ⟨he₁, rfl⟩ ⟨he₂, h.symm⟩)⟩

private noncomputable def auxAssignToFun {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (hcov : CoversFourD J) (hJ_pos : 1 ≤ J.card)
    (g : {g : ValidAuxItem J → Fin J.card // IsAuxAssignWithOffset J 0 g}) :
    Σ M : {M // IsFourDMatching J M}, AuxPlacementSymm J M.1 := by
  classical
  let hbin := ((isAuxAssignWithOffset_iff hcov hJ_pos
    (fun _ ↦ neg_auxRadix_lt_zero_int u J.card)
    (fun _ ↦ zero_lt_auxRadix_int u J.card) g.1).mp g.2).2
  let eBij := Equiv.ofBijective (fun e : {e // e ∈ J} ↦ g.1 (Sum.inr (Sum.inr e)))
    (gEdge_bijective hbin)
  let π := eBij.symm
  let M := auxAssignMatching J hbin
  have hM_mem : ∀ e, e ∈ M.1 ↔ ∃ he : e ∈ J, ∃ i : Fin u,
      g.1 (Sum.inl (i, 0)) = g.1 (Sum.inr (Sum.inr ⟨e, he⟩)) := fun e ↦ by
    simp only [M, auxAssignMatching, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun ⟨he, i, hi⟩ ↦ ⟨he, he, i, hi⟩⟩
  let ψ : ∀ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ≃
      {e : Fin u × Fin u × Fin u × Fin u //
        e ∈ (J.filter (fun e ↦ fourTupleCoord e p.2 = p.1)) \ M.1} := fun p ↦ by
    have hmap : ∀ t : Fin (vertexMult J p.1 p.2 - 1),
        (π (g.1 (Sum.inr (Sum.inl ⟨p, t⟩)))).1 ∈
          (J.filter (fun e ↦ fourTupleCoord e p.2 = p.1)) \ M.1 := by
      intro t; let b := g.1 (Sum.inr (Sum.inl ⟨p, t⟩)); let e := π b
      have he_edge : g.1 (Sum.inr (Sum.inr e)) = b := eBij.apply_symm_apply b
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨e.2, (vertex_coord_eq_of_bin hbin he_edge (Or.inr ⟨t, rfl⟩)).symm⟩, fun heM ↦ ?_⟩
      obtain ⟨heJ, i₀, hi₀⟩ := (hM_mem e.1).mp heM
      obtain ⟨i', hi'⟩ := (purity_of_bin hbin b p.2).mpr ⟨i₀, hi₀.trans he_edge⟩
      have hpc := part_card_eq_one hbin b p.2
      have h1 : 0 < (Finset.univ.filter fun i : Fin u ↦ g.1 (Sum.inl (i, p.2)) = b).card :=
        Finset.card_pos.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩⟩
      have h2 : 0 < (Finset.univ.filter fun x : Σ i : Fin u, Fin (vertexMult J i p.2 - 1) ↦
          g.1 (Sum.inr (Sum.inl ⟨(x.1, p.2), x.2⟩)) = b).card :=
        Finset.card_pos.mpr ⟨⟨p.1, t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      omega
    refine Equiv.ofBijective (fun t ↦ ⟨_, hmap t⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun t₁ t₂ ht ↦ ?_,
        by rw [Fintype.card_fin, card_sdiff_matching M.2 p]⟩)
    dsimp only at ht
    have hval : (π (g.1 (Sum.inr (Sum.inl ⟨p, t₁⟩)))).1 =
        (π (g.1 (Sum.inr (Sum.inl ⟨p, t₂⟩)))).1 := by simpa using congrArg Subtype.val ht
    have hb : g.1 (Sum.inr (Sum.inl ⟨p, t₁⟩)) = g.1 (Sum.inr (Sum.inl ⟨p, t₂⟩)) :=
      π.injective (Subtype.ext hval)
    have hpc := part_card_eq_one hbin (g.1 (Sum.inr (Sum.inl ⟨p, t₁⟩))) p.2
    have hx := Finset.card_le_one.mp (by omega :
      (Finset.univ.filter fun x : Σ i : Fin u, Fin (vertexMult J i p.2 - 1) ↦
        g.1 (Sum.inr (Sum.inl ⟨(x.1, p.2), x.2⟩)) = g.1 (Sum.inr (Sum.inl ⟨p, t₁⟩))).card ≤ 1)
      ⟨p.1, t₁⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      ⟨p.1, t₂⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm⟩)
    exact eq_of_heq (Sigma.ext_iff.mp hx).2
  exact ⟨M, π, ψ⟩

private noncomputable def auxAssignInvFunMap {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    (x : Σ M : {M // IsFourDMatching J M}, AuxPlacementSymm J M.1) :
    ValidAuxItem J → Fin J.card :=
  fun v ↦
    match v with
    | Sum.inl (i, j) =>
        x.2.1.symm ⟨(matchEdgeAt x.1.2 i j).1, x.1.2.1 (matchEdgeAt x.1.2 i j).2.1⟩
    | Sum.inr (Sum.inl ⟨p, t⟩) =>
        x.2.1.symm ⟨(x.2.2 p t).1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (x.2.2 p t).2).1).1⟩
    | Sum.inr (Sum.inr e) => x.2.1.symm e

private noncomputable def auxAssignInvFun {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (hcov : CoversFourD J) (hJ_pos : 1 ≤ J.card)
    (x : Σ M : {M // IsFourDMatching J M}, AuxPlacementSymm J M.1) :
    {g : ValidAuxItem J → Fin J.card // IsAuxAssignWithOffset J 0 g} := by
  classical
  rcases x with ⟨M, π, ψ⟩
  let g := auxAssignInvFunMap ⟨M, π, ψ⟩
  refine ⟨g, (isAuxAssignWithOffset_iff hcov hJ_pos
    (fun _ ↦ neg_auxRadix_lt_zero_int u J.card)
    (fun _ ↦ zero_lt_auxRadix_int u J.card) g).mpr ⟨fun _ ↦ rfl, fun b k ↦ ?_⟩⟩
  rw [sum_validItemVec_filter]; let e := π b
  have hfe : Finset.univ.filter (fun e' : {e' // e' ∈ J} ↦ g (Sum.inr (Sum.inr e')) = b) = {e} := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, g,
      auxAssignInvFunMap]
    exact ⟨fun h ↦ π.symm_apply_eq.mp h, fun h ↦ by subst h; simp [e]⟩
  by_cases heM : e.1 ∈ M.1
  · have hreal : Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b) =
        Finset.univ.image (fun j : Fin 4 ↦ (fourTupleCoord e.1 j, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g,
        auxAssignInvFunMap, π.symm_apply_eq, Subtype.ext_iff, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨j, by have hc := (matchEdgeAt M.2 i j).2.2; rw [h] at hc; exact hc, rfl⟩,
        fun ⟨_, h1, h2⟩ ↦ by subst h1 h2; exact (matchEdgeAt_unique M.2 heM rfl).symm⟩
    have hdum : Finset.univ.filter (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
        g (Sum.inr (Sum.inl x)) = b) = ∅ := Finset.filter_eq_empty_iff.mpr fun ⟨p, t⟩ _ h ↦ by
      simp only [g, auxAssignInvFunMap, π.symm_apply_eq, Subtype.ext_iff] at h
      exact (Finset.mem_sdiff.mp (ψ p t).2).2 (h ▸ heM)
    rw [hreal, hdum, hfe, Finset.sum_empty, add_zero, Finset.sum_singleton,
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    simp_rw [realVertexVec_eq_vertexVec]
    exact hyperedge_plus_four_vertex e.1 (fun _ ↦ 3) (by decide) k
  · have hreal : Finset.univ.filter (fun p : Fin u × Fin 4 ↦ g (Sum.inl p) = b) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ⟨i, j⟩ _ h ↦ by
        simp only [g, auxAssignInvFunMap, π.symm_apply_eq, Subtype.ext_iff] at h
        exact heM (h ▸ (matchEdgeAt M.2 i j).2.1)
    have hmem_sdiff : ∀ j : Fin 4,
        e.1 ∈ (J.filter (fun e' ↦ fourTupleCoord e' j = fourTupleCoord e.1 j)) \ M.1 := fun j ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨e.2, rfl⟩, heM⟩
    have hdum : Finset.univ.filter (fun x : Σ p : Fin u × Fin 4, Fin (vertexMult J p.1 p.2 - 1) ↦
        g (Sum.inr (Sum.inl x)) = b) =
        Finset.univ.image (fun j : Fin 4 ↦
          ⟨(fourTupleCoord e.1 j, j), (ψ (fourTupleCoord e.1 j, j)).symm ⟨e.1, hmem_sdiff j⟩⟩) := by
      ext ⟨⟨i, j⟩, t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g,
        auxAssignInvFunMap, π.symm_apply_eq, Subtype.ext_iff]
      constructor
      · intro h
        have h1 : (ψ (i, j) t).1 = e.1 := h
        have hc : i = fourTupleCoord e.1 j := by
          have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ψ (i, j) t).2).1).2
          rw [← h1]; exact this.symm
        subst hc
        have hsub : ψ (fourTupleCoord e.1 j, j) t = ⟨e.1, hmem_sdiff j⟩ := Subtype.ext h1
        exact ⟨j, Sigma.ext rfl (heq_of_eq ((Equiv.eq_symm_apply _).mpr hsub).symm)⟩
      · rintro ⟨j', hj'⟩
        have hp := congrArg Sigma.fst hj'
        have hj_eq : j' = j := (Prod.mk.inj hp).2; subst hj_eq
        have hi_eq : fourTupleCoord e.1 j' = i := (Prod.mk.inj hp).1; subst hi_eq
        have ht : (ψ (fourTupleCoord e.1 j', j')).symm ⟨e.1, hmem_sdiff j'⟩ = t :=
          eq_of_heq (Sigma.ext_iff.mp hj').2
        rw [← ht, Equiv.apply_symm_apply]
    rw [hreal, hdum, hfe, Finset.sum_empty, zero_add, Finset.sum_singleton,
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (congrArg Sigma.fst h)).2)]
    simp_rw [dummyVertexVec_eq_vertexVec]
    exact hyperedge_plus_four_vertex e.1 betaCoeff (by decide) k

/-- Exact bijection between zero-offset auxiliary assignments `g : ValidAuxItem J → Fin J.card`
and pairs `(M, (π, ψ))` of a 4D-matching `M` of `J` together with bin and dummy-item
symmetries in `AuxPlacementSymm J M.1`. -/
noncomputable def auxAssignEquiv {u : ℕ} (J : Finset (Fin u × Fin u × Fin u × Fin u))
    (hcov : CoversFourD J) (hJ_pos : 1 ≤ J.card) :
    {g : ValidAuxItem J → Fin J.card // IsAuxAssignWithOffset J 0 g} ≃
      Σ M : {M // IsFourDMatching J M}, AuxPlacementSymm J M.1 where
  toFun := auxAssignToFun J hcov hJ_pos
  invFun := auxAssignInvFun J hcov hJ_pos
  left_inv g := by
    apply Subtype.ext; funext v
    have hbin := ((isAuxAssignWithOffset_iff hcov hJ_pos
      (fun _ ↦ neg_auxRadix_lt_zero_int u J.card)
      (fun _ ↦ zero_lt_auxRadix_int u J.card) g.1).mp g.2).2
    let eBij := Equiv.ofBijective (fun e : {e // e ∈ J} ↦ g.1 (Sum.inr (Sum.inr e)))
      (gEdge_bijective hbin)
    rcases v with ⟨i, j⟩ | ⟨⟨i, j⟩, t⟩ | e
    · dsimp only [auxAssignInvFun, auxAssignToFun, auxAssignInvFunMap]
      simp only [Equiv.symm_symm]
      let b := g.1 (Sum.inl (i, j)); let e := eBij.symm b
      have he_edge : g.1 (Sum.inr (Sum.inr e)) = b := eBij.apply_symm_apply b
      have he_coord := vertex_coord_eq_of_bin hbin he_edge (Or.inl rfl)
      have he_M : e.1 ∈ (auxAssignMatching J hbin).1 := by
        change e.1 ∈ J.filter _
        refine Finset.mem_filter.mpr ⟨e.2, e.2, ?_⟩
        obtain ⟨i₀, hi₀⟩ := (purity_of_bin hbin b j).mp ⟨i, rfl⟩
        exact ⟨i₀, hi₀.trans he_edge.symm⟩
      have heq : (⟨(matchEdgeAt (auxAssignMatching J hbin).2 i j).1,
          (auxAssignMatching J hbin).2.1
            (matchEdgeAt (auxAssignMatching J hbin).2 i j).2.1⟩ : {e' // e' ∈ J}) = e :=
        Subtype.ext (matchEdgeAt_unique (auxAssignMatching J hbin).2 he_M he_coord.symm).symm
      change eBij ⟨(matchEdgeAt (auxAssignMatching J hbin).2 i j).1, _⟩ = b
      rw [heq]; exact he_edge
    · dsimp only [auxAssignInvFun, auxAssignToFun, auxAssignInvFunMap]
      simp only [Equiv.symm_symm, Equiv.ofBijective_apply]
      have hsub : ∀ hmem : (eBij.symm (g.1 (Sum.inr (Sum.inl ⟨(i, j), t⟩)))).1 ∈ J,
          (⟨(eBij.symm (g.1 (Sum.inr (Sum.inl ⟨(i, j), t⟩)))).1, hmem⟩ : {e' // e' ∈ J}) =
            eBij.symm (g.1 (Sum.inr (Sum.inl ⟨(i, j), t⟩))) := fun _ ↦ Subtype.ext rfl
      rw [hsub]
      exact eBij.apply_symm_apply _
    · dsimp only [auxAssignInvFun, auxAssignToFun, auxAssignInvFunMap]
      simp only [Equiv.symm_symm, Equiv.ofBijective_apply]
  right_inv := fun ⟨M, π, ψ⟩ ↦ by
    classical
    dsimp only [auxAssignToFun, auxAssignInvFun]
    have hM' : ∀ {hbin : ∀ b k, (∑ v ∈ Finset.univ.filter
        (fun v ↦ auxAssignInvFunMap ⟨M, π, ψ⟩ v = b), validItemVec v k) = binVec u k},
        auxAssignMatching J hbin = M := fun {hbin} ↦ by
      apply Subtype.ext; ext e
      change e ∈ J.filter (fun e' ↦ ∃ he' : e' ∈ J, ∃ i : Fin u,
        auxAssignInvFunMap ⟨M, π, ψ⟩ (Sum.inl (i, 0)) =
          auxAssignInvFunMap ⟨M, π, ψ⟩ (Sum.inr (Sum.inr ⟨e', he'⟩))) ↔ e ∈ M.1
      rw [Finset.mem_filter]
      refine ⟨fun ⟨_, heJ, i, hi⟩ ↦ ?_, fun heM ↦ ⟨M.2.1 heM, M.2.1 heM, e.1, ?_⟩⟩
      · have hsub : (⟨(matchEdgeAt M.2 i 0).1, M.2.1 (matchEdgeAt M.2 i 0).2.1⟩ :
            {e' // e' ∈ J}) = ⟨e, heJ⟩ := π.symm.injective hi
        have heq : (matchEdgeAt M.2 i 0).1 = e := congrArg Subtype.val hsub
        exact heq ▸ (matchEdgeAt M.2 i 0).2.1
      · change π.symm ⟨(matchEdgeAt M.2 e.1 0).1, _⟩ = π.symm ⟨e, M.2.1 heM⟩
        exact congrArg π.symm (Subtype.ext (matchEdgeAt_unique M.2 heM rfl).symm)
    have hπ_eq : ∀ {hb}, (Equiv.ofBijective (fun e : {e // e ∈ J} ↦ π.symm e) hb).symm = π := by
      intro hb; apply Equiv.ext; intro b; apply Subtype.ext
      have h1 : π.symm ((Equiv.ofBijective (fun e : {e // e ∈ J} ↦ π.symm e) hb).symm b) = b :=
        (Equiv.ofBijective (fun e : {e // e ∈ J} ↦ π.symm e) hb).apply_symm_apply b
      exact congrArg Subtype.val ((Equiv.symm_apply_eq π).mp h1)
    apply Sigma.ext
    · dsimp only; exact hM'
    · dsimp only; refine auxPlacementSymm_heq hM' hπ_eq fun p t ↦ ?_
      rw [Equiv.ofBijective_apply]
      exact congrArg Subtype.val (Equiv.symm_apply_apply (Equiv.ofBijective _ _)
        ⟨(ψ p t).1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ψ p t).2).1).1⟩)

/-- Under `auxAssignEquiv`, a real vertex item `p = (i, j)` shares a bin with an incident
hyperedge `e ∈ J` iff `e` belongs to the corresponding 4D-matching. -/
theorem auxAssignEquiv_mem_iff {u : ℕ} {J : Finset (Fin u × Fin u × Fin u × Fin u)}
    (hcov : CoversFourD J) (hJ_pos : 1 ≤ J.card)
    (g : {g : ValidAuxItem J → Fin J.card // IsAuxAssignWithOffset J 0 g})
    (e : {e // e ∈ J}) (p : Fin u × Fin 4) (hep : fourTupleCoord e.1 p.2 = p.1) :
    g.1 (Sum.inl p) = g.1 (Sum.inr (Sum.inr e)) ↔
      e.1 ∈ (auxAssignEquiv J hcov hJ_pos g).1.1 := by
  have hbin := ((isAuxAssignWithOffset_iff hcov hJ_pos
    (fun _ ↦ neg_auxRadix_lt_zero_int u J.card)
    (fun _ ↦ zero_lt_auxRadix_int u J.card) g.1).mp g.2).2
  change _ ↔ e.1 ∈ J.filter fun e' ↦ ∃ he' : e' ∈ J, ∃ i₀ : Fin u,
    g.1 (Sum.inl (i₀, 0)) = g.1 (Sum.inr (Sum.inr ⟨e', he'⟩))
  rw [Finset.mem_filter]
  constructor
  · intro heq
    obtain ⟨i₀, hi₀⟩ := (purity_of_bin hbin (g.1 (Sum.inr (Sum.inr e))) p.2).mp ⟨p.1, heq⟩
    exact ⟨e.2, e.2, i₀, hi₀⟩
  · rintro ⟨_, _, i₀, hi₀⟩
    obtain ⟨i', hi'⟩ := (purity_of_bin hbin (g.1 (Sum.inr (Sum.inr e))) p.2).mpr ⟨i₀, hi₀⟩
    have hc := vertex_coord_eq_of_bin hbin rfl (Or.inl hi')
    have hp : i' = p.1 := hc.trans hep
    rw [show p = (p.1, p.2) from rfl, ← hp]; exact hi'

end AuxPlacementCore

end Papers.arxiv_2207_05423


