module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2212_07580.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Partite Setup and Auxiliary Bipartite Graph for Fixed Matching Size

Foundational definitions, permutation-matching encodings, indicator vectors over `ZMod P`, and the
auxiliary bipartite graph used in the fixed-matching-size lower bound from Cosmin Pohoata, Lisa
Sauermann, and Dmitrii Zakharov, *Sharp bounds for rainbow matchings in hypergraphs*
(`main.tex`).

## Main declarations

- `Papers.arxiv_2212_07580.partVertexEquiv`,
  `Papers.arxiv_2212_07580.completePartiteHypergraph`,
  `Papers.arxiv_2212_07580.permTupleMatching`,
  `Papers.arxiv_2212_07580.permTupleVec`: complete `r`-partite `r`-uniform hypergraph on
  `t * r` vertices, permutation matchings, and `ZMod P` edge indicators.
- `Papers.arxiv_2212_07580.isSizedMatching_permTupleMatching`: verification that each permutation
  tuple produces a valid matching of size `t` in `completePartiteHypergraph r t`.
- `Papers.arxiv_2212_07580.auxiliaryBipartiteGraph`,
  `Papers.arxiv_2212_07580.le_card_connectedComponent_auxiliaryBipartiteGraph`: auxiliary
  bipartite graph on `Fin t ⊕ Fin t` and rank-nullity connected-component lower bound.

## Source correspondence (`main.tex`)

- `\label{def-auxiliary-bipartite-graph}`: `Papers.arxiv_2212_07580.auxiliaryBipartiteGraph`.
- `\label{claim-number-connected-components}`:
  `Papers.arxiv_2212_07580.le_card_connectedComponent_auxiliaryBipartiteGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset
open scoped BigOperators Nat

/-! ### Partite vertex encoding, complete `r`-partite hypergraph, and permutation matchings -/

section PartiteSetup

/-- Equivalence between `r`-partite coordinates `Fin r × Fin t` and flat vertex indices
`Fin (t * r)`. -/
def partVertexEquiv (r t : ℕ) : Fin r × Fin t ≃ Fin (t * r) :=
  finProdFinEquiv.trans (finCongr (mul_comm r t))

/-- Definitional unfolding of `Papers.arxiv_2212_07580.partVertexEquiv`. -/
lemma partVertexEquiv_def (r t : ℕ) :
    partVertexEquiv r t = finProdFinEquiv.trans (finCongr (mul_comm r t)) := (rfl)

/-- Permutation on part `k : Fin r` associated to `π : Fin (r - 1) → Equiv.Perm (Fin t)`:
the identity on part `0` and `π ⟨k.val - 1, _⟩` on parts `k` with `0 < k.val`. -/
def permAt {r t : ℕ} (π : Fin (r - 1) → Equiv.Perm (Fin t)) (k : Fin r) : Equiv.Perm (Fin t) :=
  if h : 0 < k.val then π ⟨k.val - 1, by omega⟩ else 1

/-- Definitional unfolding of `Papers.arxiv_2212_07580.permAt`. -/
lemma permAt_def {r t : ℕ} (π : Fin (r - 1) → Equiv.Perm (Fin t)) (k : Fin r) :
    permAt π k = if h : 0 < k.val then π ⟨k.val - 1, by omega⟩ else 1 := (rfl)

/-- On part `0`, `permAt π` acts as the identity permutation. -/
@[simp]
lemma permAt_zero {r t : ℕ} (hr : 0 < r) (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    permAt π ⟨0, hr⟩ = 1 := by simp [permAt]

/-- On part `k + 1`, `permAt π` acts as `π k`. -/
@[simp]
lemma permAt_succ_val {r t : ℕ} (π : Fin (r - 1) → Equiv.Perm (Fin t)) (k : Fin (r - 1)) :
    permAt π ⟨k.val + 1, by omega⟩ = π k := by simp [permAt]

/-- The `ZMod P` indicator vector in `Fin (t * r) → ZMod P` of the `i`-th edge in the
matching corresponding to `π : Fin (r - 1) → Equiv.Perm (Fin t)`. -/
def permTupleVec {r t : ℕ} (P : ℕ) (π : Fin (r - 1) → Equiv.Perm (Fin t)) (i : Fin t) :
    Fin (t * r) → ZMod P :=
  fun s ↦ let kv := (partVertexEquiv r t).symm s; if kv.2 = permAt π kv.1 i then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2212_07580.permTupleVec`. -/
lemma permTupleVec_def {r t : ℕ} (P : ℕ) (π : Fin (r - 1) → Equiv.Perm (Fin t)) (i : Fin t) :
    permTupleVec P π i =
      fun s ↦ let kv := (partVertexEquiv r t).symm s; if kv.2 = permAt π kv.1 i then 1 else 0 :=
  (rfl)

/-- Evaluation of `permTupleVec P π i` at a partite vertex `partVertexEquiv r t (k, v)`. -/
@[simp]
lemma permTupleVec_apply_partVertexEquiv {r t : ℕ} (P : ℕ)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) (i : Fin t) (k : Fin r) (v : Fin t) :
    permTupleVec P π i (partVertexEquiv r t (k, v)) = if v = permAt π k i then 1 else 0 := by
  simp [permTupleVec]

/-- At each vertex `s`, a unique indicator vector `permTupleVec P π i` equals `1` and all others
vanish. -/
lemma permTupleVec_unique_one {r t : ℕ} (P : ℕ)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) (s : Fin (t * r)) :
    ∃ i : Fin t, permTupleVec P π i s = 1 ∧ ∀ i' ≠ i, permTupleVec P π i' s = 0 := by
  obtain ⟨⟨k, v⟩, rfl⟩ := (partVertexEquiv r t).surjective s
  refine ⟨(permAt π k).symm v, by simp, fun i' hi' ↦ ?_⟩
  have hne : v ≠ permAt π k i' := fun h ↦ hi' (by rw [h, Equiv.symm_apply_apply])
  simp [hne]

/-- The sum of the `t` edge indicator vectors `permTupleVec P π i` is the all-ones vector. -/
lemma sum_permTupleVec {r t : ℕ} (P : ℕ) (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    ∑ i : Fin t, permTupleVec P π i = fun _ ↦ 1 := by
  ext s; obtain ⟨⟨k, v⟩, rfl⟩ := (partVertexEquiv r t).surjective s
  simp only [Finset.sum_apply, permTupleVec_apply_partVertexEquiv]
  rw [Finset.sum_eq_single ((permAt π k).symm v)]
  · simp
  · intro i _ hi
    have hne : v ≠ permAt π k i := fun h ↦ hi (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · simp

/-- The all-ones vector lies in the `ZMod P`-span of `Set.range (permTupleVec P π)`. -/
lemma ones_mem_span_permTupleVec {r t : ℕ} (P : ℕ)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    (fun _ : Fin (t * r) ↦ (1 : ZMod P)) ∈
      Submodule.span (ZMod P) (Set.range (permTupleVec P π)) := by
  rw [← sum_permTupleVec P π]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩

/-- Equality of `i`-th indicator vectors over `ZMod P` (`P` prime) forces `π k i = π' k i` for
every `k : Fin (r - 1)`. -/
lemma eq_of_permTupleVec_eq {r t P : ℕ} (hp : Nat.Prime P)
    {π π' : Fin (r - 1) → Equiv.Perm (Fin t)} {i : Fin t}
    (h : permTupleVec P π i = permTupleVec P π' i) : ∀ k : Fin (r - 1), π k i = π' k i := by
  have : Fact (Nat.Prime P) := ⟨hp⟩; intro k
  have hk := congr_fun h (partVertexEquiv r t (⟨k.val + 1, by omega⟩, π k i))
  simp only [permTupleVec_apply_partVertexEquiv, permAt_succ_val, ↓reduceIte] at hk
  by_contra hne; simp [hne] at hk

/-- For `1 ≤ r` and prime `P`, the `t` indicator vectors `permTupleVec P π` are linearly
independent over `ZMod P`. -/
lemma linearIndependent_permTupleVec {r t P : ℕ} (hr : 1 ≤ r) (hp : Nat.Prime P)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) : LinearIndependent (ZMod P) (permTupleVec P π) := by
  have : Fact (Nat.Prime P) := ⟨hp⟩; rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congr_fun hc (partVertexEquiv r t (⟨0, hr⟩, i))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, permTupleVec_apply_partVertexEquiv,
    permAt_zero, Equiv.Perm.coe_one, id_eq, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single i] at h0
  · simpa using h0
  · intro j _ hji; simp [Ne.symm hji]
  · simp

/-- Replacing the last edge vector by the all-ones vector preserves `ZMod P`-linear
independence. -/
lemma linearIndependent_cons_ones_permTupleVec {r t P : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hp : Nat.Prime P) (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    LinearIndependent (ZMod P)
      (Fin.cons (fun _ : Fin (t * r) ↦ (1 : ZMod P))
        (fun j : Fin (t - 1) ↦ permTupleVec P π ⟨j.val, by omega⟩)) := by
  have : Fact (Nat.Prime P) := ⟨hp⟩; rw [Fintype.linearIndependent_iff]; intro c hc
  have hlast : c 0 = 0 := by
    have hv := congr_fun hc (partVertexEquiv r t (⟨0, hr⟩, ⟨t - 1, by omega⟩))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, permTupleVec_apply_partVertexEquiv,
      permAt_zero, Equiv.Perm.coe_one, id_eq] at hv
    have hsum0 : ∑ j : Fin (t - 1), c j.succ *
        (if (⟨t - 1, by omega⟩ : Fin t) = ⟨j.val, by omega⟩ then (1 : ZMod P) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : (⟨t - 1, by omega⟩ : Fin t) ≠ ⟨j.val, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
    rw [hsum0, mul_one, add_zero] at hv; exact hv
  intro i; cases i using Fin.cases with
  | zero => exact hlast
  | succ i' =>
    have hv := congr_fun hc (partVertexEquiv r t (⟨0, hr⟩, ⟨i'.val, by omega⟩))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, permTupleVec_apply_partVertexEquiv,
      permAt_zero, Equiv.Perm.coe_one, id_eq, hlast, zero_mul, zero_add] at hv
    rw [Finset.sum_eq_single i'] at hv
    · simpa using hv
    · intro j _ hji
      simp [show (⟨i'.val, by omega⟩ : Fin t) ≠ ⟨j.val, by omega⟩ from
        fun h ↦ hji (Fin.ext (congrArg Fin.val h).symm)]
    · simp

/-- The `i`-th edge of the matching determined by `π : Fin (r - 1) → Equiv.Perm (Fin t)` inside
`Fin (t * r)`. -/
def partiteEdge (r t : ℕ) (π : Fin (r - 1) → Equiv.Perm (Fin t)) (i : Fin t) :
    Finset (Fin (t * r)) :=
  Finset.univ.image fun k : Fin r ↦ partVertexEquiv r t (k, permAt π k i)

/-- Definitional unfolding of `Papers.arxiv_2212_07580.partiteEdge`. -/
lemma partiteEdge_def (r t : ℕ) (π : Fin (r - 1) → Equiv.Perm (Fin t)) (i : Fin t) :
    partiteEdge r t π i =
      Finset.univ.image fun k : Fin r ↦ partVertexEquiv r t (k, permAt π k i) := (rfl)

/-- Membership characterization for `partiteEdge r t π i`. -/
@[simp]
lemma mem_partiteEdge_iff {r t : ℕ} {π : Fin (r - 1) → Equiv.Perm (Fin t)} {i : Fin t}
    {k : Fin r} {v : Fin t} :
    partVertexEquiv r t (k, v) ∈ partiteEdge r t π i ↔ v = permAt π k i := by
  simp only [partiteEdge, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨w, hw⟩ ↦ by
    obtain ⟨rfl, hv⟩ := Prod.ext_iff.mp ((partVertexEquiv r t).injective hw); exact hv.symm,
    fun hv ↦ ⟨k, by rw [hv]⟩⟩

/-- The matching of size `t` corresponding to `π : Fin (r - 1) → Equiv.Perm (Fin t)`. -/
def permTupleMatching (r t : ℕ) (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    Finset (Finset (Fin (t * r))) :=
  Finset.univ.image (partiteEdge r t π)

/-- Definitional unfolding of `Papers.arxiv_2212_07580.permTupleMatching`. -/
lemma permTupleMatching_def (r t : ℕ) (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    permTupleMatching r t π = Finset.univ.image (partiteEdge r t π) := (rfl)

/-- The complete `r`-partite `r`-uniform hypergraph on `Fin (t * r)` with parts `k × Fin t`
(`k : Fin r`) transported along `partVertexEquiv r t`. -/
noncomputable def completePartiteHypergraph (r t : ℕ) : UniformHypergraph r (Fin (t * r)) where
  edges := by
    classical exact Finset.univ.filter fun e : Finset (Fin (t * r)) ↦
      e.card = r ∧ ∀ k : Fin r, ∃! v : Fin t, partVertexEquiv r t (k, v) ∈ e
  edge_card e he := by classical exact (Finset.mem_filter.mp he).2.1

/-- The complete `r`-partite hypergraph `completePartiteHypergraph r t` is `r`-partite (`0 < r`). -/
lemma completePartiteHypergraph_isPartiteUniform {r t : ℕ} (hr : 0 < r) :
    IsPartiteUniform (completePartiteHypergraph r t) := by
  classical
  let P : Fin r → Finset (Fin (t * r)) := fun k ↦
    Finset.univ.image fun v : Fin t ↦ partVertexEquiv r t (k, v)
  refine isPartiteUniform_of_partition _ hr P ?_ ?_
  · intro k₁ k₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨_, -, hv₂⟩ := Finset.mem_image.mp hx₂
    exact hne (Prod.ext_iff.mp ((partVertexEquiv r t).injective hv₂)).1.symm
  · intro e he k; dsimp only [completePartiteHypergraph] at he
    obtain ⟨v, hv_mem, hv_uniq⟩ := (Finset.mem_filter.mp he).2.2 k
    refine ⟨partVertexEquiv r t (k, v),
      ⟨hv_mem, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩, ?_⟩
    rintro w ⟨hwe, hwP⟩; obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hwP; rw [hv_uniq v' hwe]

/-- Each edge `partiteEdge r t π i` belongs to `completePartiteHypergraph r t`. -/
lemma partiteEdge_mem_completePartiteHypergraph {r t : ℕ}
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) (i : Fin t) :
    partiteEdge r t π i ∈ (completePartiteHypergraph r t).edges := by
  classical dsimp only [completePartiteHypergraph]; rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, fun k ↦
    ⟨permAt π k i, mem_partiteEdge_iff.mpr rfl, fun v hv ↦ mem_partiteEdge_iff.mp hv⟩⟩
  rw [partiteEdge, Finset.card_image_of_injective _ fun k₁ k₂ hk ↦
    (Prod.ext_iff.mp ((partVertexEquiv r t).injective hk)).1, Finset.card_fin]

/-- Distinct `i ≠ j` yield disjoint edges `partiteEdge r t π i` and `partiteEdge r t π j`. -/
lemma disjoint_partiteEdge_of_ne {r t : ℕ} (π : Fin (r - 1) → Equiv.Perm (Fin t))
    {i j : Fin t} (hij : i ≠ j) :
    Disjoint (partiteEdge r t π i) (partiteEdge r t π j) := by
  rw [Finset.disjoint_left]; intro s hsi hsj
  obtain ⟨⟨k, v⟩, rfl⟩ := (partVertexEquiv r t).surjective s
  rw [mem_partiteEdge_iff] at hsi hsj
  exact hij ((permAt π k).injective (hsi.symm.trans hsj))

/-- `permTupleMatching r t π` is a matching of size `t` in `completePartiteHypergraph r t`. -/
lemma isSizedMatching_permTupleMatching {r t : ℕ} (hr : 1 ≤ r)
    (π : Fin (r - 1) → Equiv.Perm (Fin t)) :
    IsSizedMatching (completePartiteHypergraph r t) t (permTupleMatching r t π) := by
  refine isSizedMatching_iff.mpr ⟨?_, ?_, ?_⟩
  · intro e he; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact partiteEdge_mem_completePartiteHypergraph π i
  · rintro e₁ he₁ e₂ he₂ hne
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp he₂
    exact disjoint_partiteEdge_of_ne π fun h ↦ hne (by rw [h])
  · rw [permTupleMatching, Finset.card_image_of_injective _ fun i₁ i₂ h ↦ ?_,
      Finset.card_fin]
    have hmem : partVertexEquiv r t (⟨0, hr⟩, i₁) ∈ partiteEdge r t π i₁ := by simp
    rw [h, mem_partiteEdge_iff, permAt_zero] at hmem; exact hmem

end PartiteSetup

/-! ### Auxiliary bipartite graph and connected-component bound -/

section AuxiliaryGraph

/-- **Auxiliary bipartite graph**: on vertex set
`Fin t ⊕ Fin t`, `Sum.inl i` and `Sum.inr j` are adjacent iff `z i` and `z' j` share a `1`-entry
at some coordinate `s`. -/
def auxiliaryBipartiteGraph {V : Type*} (P : ℕ) {t : ℕ}
    (z z' : Fin t → V → ZMod P) : SimpleGraph (Fin t ⊕ Fin t) where
  Adj := Sum.elim
    (fun i ↦ Sum.elim (fun _ ↦ False) (fun j ↦ ∃ s, z i s = 1 ∧ z' j s = 1))
    (fun j ↦ Sum.elim (fun i ↦ ∃ s, z i s = 1 ∧ z' j s = 1) (fun _ ↦ False))
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Definitional unfolding of `Papers.arxiv_2212_07580.auxiliaryBipartiteGraph`. -/
lemma auxiliaryBipartiteGraph_def {V : Type*} (P : ℕ) {t : ℕ}
    (z z' : Fin t → V → ZMod P) :
    (auxiliaryBipartiteGraph P z z').Adj =
      Sum.elim
        (fun i ↦ Sum.elim (fun _ ↦ False) (fun j ↦ ∃ s, z i s = 1 ∧ z' j s = 1))
        (fun j ↦ Sum.elim (fun i ↦ ∃ s, z i s = 1 ∧ z' j s = 1) (fun _ ↦ False)) := (rfl)

/-- Adjacency between `Sum.inl i` and `Sum.inr j` in `auxiliaryBipartiteGraph`. -/
@[simp, grind =]
lemma auxiliaryBipartiteGraph_adj_inl_inr {V : Type*} (P : ℕ) {t : ℕ}
    (z z' : Fin t → V → ZMod P) (i j : Fin t) :
    (auxiliaryBipartiteGraph P z z').Adj (Sum.inl i) (Sum.inr j) ↔
      ∃ s, z i s = 1 ∧ z' j s = 1 := Iff.rfl

/-- Adjacency between `Sum.inr j` and `Sum.inl i` in `auxiliaryBipartiteGraph`. -/
@[simp, grind =]
lemma auxiliaryBipartiteGraph_adj_inr_inl {V : Type*} (P : ℕ) {t : ℕ}
    (z z' : Fin t → V → ZMod P) (j i : Fin t) :
    (auxiliaryBipartiteGraph P z z').Adj (Sum.inr j) (Sum.inl i) ↔
      ∃ s, z i s = 1 ∧ z' j s = 1 := Iff.rfl

/-- Left vertices of `auxiliaryBipartiteGraph` are non-adjacent. -/
@[simp]
lemma not_auxiliaryBipartiteGraph_adj_inl_inl {V : Type*} (P : ℕ) {t : ℕ}
    (z z' : Fin t → V → ZMod P) (i j : Fin t) :
    ¬ (auxiliaryBipartiteGraph P z z').Adj (Sum.inl i) (Sum.inl j) := id

/-- Right vertices of `auxiliaryBipartiteGraph` are non-adjacent. -/
@[simp]
lemma not_auxiliaryBipartiteGraph_adj_inr_inr {V : Type*} (P : ℕ) {t : ℕ}
    (z z' : Fin t → V → ZMod P) (i j : Fin t) :
    ¬ (auxiliaryBipartiteGraph P z z').Adj (Sum.inr i) (Sum.inr j) := id

/-- Difference linear map `a ↦ ∑ i, a (inl i) • z i - ∑ j, a (inr j) • z' j` whose range is
`span(z, z')` and whose kernel is constant on connected components of
`auxiliaryBipartiteGraph`. -/
def diffLinearMap {P n t : ℕ} (z z' : Fin t → Fin n → ZMod P) :
    (Fin t ⊕ Fin t → ZMod P) →ₗ[ZMod P] (Fin n → ZMod P) where
  toFun a := ∑ i : Fin t, a (Sum.inl i) • z i - ∑ j : Fin t, a (Sum.inr j) • z' j
  map_add' a b := by
    ext s; simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib]; ring
  map_smul' c a := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum]; ring

/-- Evaluation of `diffLinearMap z z'` at `a`. -/
@[simp]
lemma diffLinearMap_apply {P n t : ℕ} (z z' : Fin t → Fin n → ZMod P)
    (a : Fin t ⊕ Fin t → ZMod P) :
    diffLinearMap z z' a =
      ∑ i : Fin t, a (Sum.inl i) • z i - ∑ j : Fin t, a (Sum.inr j) • z' j := (rfl)

/-- The range of `diffLinearMap z z'` equals the `ZMod P`-span of `Sum.elim z z'`. -/
lemma range_diffLinearMap {P n t : ℕ} (z z' : Fin t → Fin n → ZMod P) :
    LinearMap.range (diffLinearMap z z') =
      Submodule.span (ZMod P) (Set.range (Sum.elim z z')) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  · rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩; cases u with
    | inl i =>
      refine ⟨Pi.single (Sum.inl i) 1, ?_⟩; ext s; simp [diffLinearMap_apply, Pi.single_apply]
    | inr j =>
      refine ⟨-Pi.single (Sum.inr j) 1, ?_⟩; ext s; simp [diffLinearMap_apply, Pi.single_apply]

private lemma reachable_const_of_adj_const {V : Type*} {G : SimpleGraph V} {α : Type*}
    (a : V → α) (hadj : ∀ u v, G.Adj u v → a u = a v) {u v : V} (h : G.Reachable u v) :
    a u = a v := by
  obtain ⟨w⟩ := h; induction w with
  | nil => rfl
  | cons hadj' _ ih => exact (hadj _ _ hadj').trans ih

/-- **Connected-component lower bound**: if each
coordinate `s` has a unique `1`-entry (and `0` elsewhere) in both `z` and `z'`, then
`2 * t - dim span(z, z')` is at most the number of connected components of
`auxiliaryBipartiteGraph P z z'`. -/
theorem le_card_connectedComponent_auxiliaryBipartiteGraph {P n t : ℕ}
    (hp : Nat.Prime P) {z z' : Fin t → Fin n → ZMod P}
    (hz : ∀ s, ∃ i, z i s = 1 ∧ ∀ i' ≠ i, z i' s = 0)
    (hz' : ∀ s, ∃ j, z' j s = 1 ∧ ∀ j' ≠ j, z' j' s = 0) :
    2 * t - Module.finrank (ZMod P) (Submodule.span (ZMod P) (Set.range (Sum.elim z z'))) ≤
      Nat.card (auxiliaryBipartiteGraph P z z').ConnectedComponent := by
  classical
  have : Fact (Nat.Prime P) := ⟨hp⟩
  let G := auxiliaryBipartiteGraph P z z'
  have hker_adj :
      ∀ a ∈ LinearMap.ker (diffLinearMap z z'), ∀ u v, G.Adj u v → a u = a v := by
    intro a ha u v huv
    have ha0 : ∑ i : Fin t, a (Sum.inl i) • z i = ∑ j : Fin t, a (Sum.inr j) • z' j :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp ha)
    have hstep : ∀ i j, (∃ s, z i s = 1 ∧ z' j s = 1) → a (Sum.inl i) = a (Sum.inr j) := by
      rintro i j ⟨s, hzi, hz'j⟩
      obtain ⟨i₀, hi₀1, hi₀0⟩ := hz s
      have hii₀ : i = i₀ := by by_contra hne; rw [hi₀0 i hne] at hzi; exact zero_ne_one hzi
      subst hii₀
      obtain ⟨j₀, hj₀1, hj₀0⟩ := hz' s
      have hjj₀ : j = j₀ := by by_contra hne; rw [hj₀0 j hne] at hz'j; exact zero_ne_one hz'j
      subst hjj₀
      have hs := congr_fun ha0 s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
      have hlhs : ∑ x : Fin t, a (Sum.inl x) * z x s = a (Sum.inl i) := by
        rw [Finset.sum_eq_single i] <;> simp_all
      have hrhs : ∑ y : Fin t, a (Sum.inr y) * z' y s = a (Sum.inr j) := by
        rw [Finset.sum_eq_single j] <;> simp_all
      rw [hlhs, hrhs] at hs; exact hs
    cases u with
    | inl i => cases v with
      | inl i' => exact False.elim ((not_auxiliaryBipartiteGraph_adj_inl_inl P z z' i i') huv)
      | inr j => exact hstep i j ((auxiliaryBipartiteGraph_adj_inl_inr P z z' i j).mp huv)
    | inr j => cases v with
      | inl i =>
        exact (hstep i j ((auxiliaryBipartiteGraph_adj_inr_inl P z z' j i).mp huv)).symm
      | inr j' => exact False.elim ((not_auxiliaryBipartiteGraph_adj_inr_inr P z z' j j') huv)
  let rep : G.ConnectedComponent → Fin t ⊕ Fin t :=
    fun c ↦ Classical.choose (Quot.exists_rep c)
  have hrep_eq : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c := fun c ↦
    Classical.choose_spec (Quot.exists_rep c)
  let toComp :
      LinearMap.ker (diffLinearMap z z') →ₗ[ZMod P] (G.ConnectedComponent → ZMod P) :=
    { toFun := fun a c ↦ a.1 (rep c), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have htoComp_inj : Function.Injective toComp := fun a b hab ↦ by
    ext u
    have hreach : G.Reachable u (rep (G.connectedComponentMk u)) :=
      SimpleGraph.ConnectedComponent.exact (hrep_eq (G.connectedComponentMk u)).symm
    exact (reachable_const_of_adj_const a.1 (hker_adj a.1 a.2) hreach).trans
      ((congr_fun hab (G.connectedComponentMk u)).trans
        (reachable_const_of_adj_const b.1 (hker_adj b.1 b.2) hreach).symm)
  have hfin_ker : Module.finrank (ZMod P) (LinearMap.ker (diffLinearMap z z')) ≤
      Nat.card G.ConnectedComponent := by
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have hle := LinearMap.finrank_le_finrank_of_injective htoComp_inj
    rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hle
  dsimp only [G] at hfin_ker
  have hrk := LinearMap.finrank_range_add_finrank_ker (diffLinearMap z z')
  rw [range_diffLinearMap, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin] at hrk
  omega

end AuxiliaryGraph

end Papers.arxiv_2212_07580

end
