module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, "Determinants from
   homomorphisms", arXiv:2204.10718 (v1), https://arxiv.org/abs/2204.10718. Original paper
   copyright (c) 2022 Radu Curticapean, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor

import Mathlib.Data.Fintype.Inv
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.SigmaCongr
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Partial Cycle Covers, Cycle-Cover Digraphs, and Automorphism Counts

This module formalizes the foundational algebraic and graph-theoretic definitions and identities
from Section 1 and Section 2 of Radu Curticapean, *Determinants from homomorphisms*
(`arXiv:2204.10718v1`), under standard Lean axioms:

1. **Leibniz determinant expansion, cycle-count sign, and Girard–Newton identity**:
   the row-indexed Leibniz formula for `Matrix.det`, the cycle-count sign formulas
   `sgn(π) = (-1)^(n + σ(π))` in terms of `TauCeti.orbitCount` and `Equiv.Perm.partition`, and the
   Girard–Newton recurrence relating elementary symmetric functions `Multiset.esymm` and power sums.
2. **`k`-partial cycle covers, formats, signs, and `k`-partial determinants**:
   the edge-set carrier `PartialCycleCover n k`, its equivalence `partialCycleCoverEquivSigmaPerm`
   with pairs `(S, π)` of a `k`-element vertex subset and a permutation of `S`, its characterization
   as a union of pairwise vertex-disjoint directed cycles of total length `k`, its cycle count,
   partition format, and sign, and the expansion of `partialDet k A` over `k`-partial cycle covers.
3. **Canonical directed cycles, cycle-cover digraphs, automorphism counts, and embedding fibers**:
   the canonical directed cycle `cycleDigraph ℓ`, the canonical cycle-cover digraph
   `cycleCoverDigraph p` for `p : Nat.Partition k`, the weighted subgraph count `subCount p A` and
   format-grouped expansion of `partialDet k A`, the automorphism count `autCount P` with closed
   formulas for `cycleDigraph ℓ` and `cycleCoverDigraph p`, and the fiber cardinality theorem
   `card_fiber_inducedCycleCover` relating injective vertex maps to cycle-cover automorphisms.

## Main declarations

* `Papers.arxiv_2204_10718.det_eq_sum_perm_sign_prod`,
  `Papers.arxiv_2204_10718.perm_sign_eq_neg_one_pow_add_orbitCount`,
  `Papers.arxiv_2204_10718.perm_sign_eq_neg_one_pow_add_card_parts`,
  `Papers.arxiv_2204_10718.girard_newton_esymm`
* `Papers.arxiv_2204_10718.PartialCycleCover`,
  `Papers.arxiv_2204_10718.partialCycleCoverEquivSigmaPerm`,
  `Papers.arxiv_2204_10718.IsDirectedCycle`, `Papers.arxiv_2204_10718.partialDet`,
  `Papers.arxiv_2204_10718.exists_partialCycleCover_iff_disjoint_cycles`,
  `Papers.arxiv_2204_10718.partialDet_eq_sum_partialCycleCover`
* `Papers.arxiv_2204_10718.cycleDigraph`, `Papers.arxiv_2204_10718.cycleNext`,
  `Papers.arxiv_2204_10718.CycleCoverVertex`, `Papers.arxiv_2204_10718.cycleCoverNext`,
  `Papers.arxiv_2204_10718.cycleCoverDigraph`, `Papers.arxiv_2204_10718.cycleCoverSign`,
  `Papers.arxiv_2204_10718.subCount`,
  `Papers.arxiv_2204_10718.partialDet_eq_sum_partition_subCount`
* `Papers.arxiv_2204_10718.autCount`, `Papers.arxiv_2204_10718.autCount_cycleDigraph`,
  `Papers.arxiv_2204_10718.autCount_cycleCoverDigraph`,
  `Papers.arxiv_2204_10718.autCount_cycleCoverDigraph_of_le`,
  `Papers.arxiv_2204_10718.inducedCycleCover`,
  `Papers.arxiv_2204_10718.card_fiber_inducedCycleCover`

## Source correspondence

* Section 1 (`\label{eq: leibniz}`, cycle-count sign, Girard–Newton identity):
  `det_eq_sum_perm_sign_prod`, `perm_sign_eq_neg_one_pow_add_orbitCount`,
  `perm_sign_eq_neg_one_pow_add_card_parts`, `girard_newton_esymm`.
* Section 2.1 (`\mathcal{C}(n, k)`, `\label{eq: def-partial-sign}`, `\det_k(A)`,
  `\label{eq: det-cc}`, `\label{eq: cycles-by-format}`):
  `PartialCycleCover`, `PartialCycleCover.format`, `PartialCycleCover.sign`, `partialDet`,
  `partialDet_eq_sum_partialCycleCover`, `subCount`, `partialDet_eq_sum_partition_subCount`.
* Section 2.2 (`C_\ell`, `C_\lambda`, `\mathrm{aut}(P)`, `\label{eq: aut-cc}`, fiber bridge for
  `\label{eq: sub-emb-aut}`):
  `cycleDigraph`, `cycleCoverDigraph`, `autCount`, `autCount_cycleDigraph`,
  `autCount_cycleCoverDigraph`, `autCount_cycleCoverDigraph_of_le`, `inducedCycleCover`,
  `format_inducedCycleCover`, `prod_edges_inducedCycleCover`, `card_fiber_inducedCycleCover`.
-/

public section

namespace Papers.arxiv_2204_10718

/-! ### Section 1: Leibniz Formula, Permutation Cycle-Count Sign, and Girard–Newton Identity -/

/-- Row-indexed Leibniz formula expanding the determinant of an `n × n` matrix over all
permutations of `Fin n`. -/
theorem det_eq_sum_perm_sign_prod {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.det = ∑ π : Equiv.Perm (Fin n), Equiv.Perm.sign π • ∏ i : Fin n, A i (π i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

/-- The sign of a permutation `π` of `Fin n` equals `(-1) ^ (n + π.partition.parts.card)`, where
`π.partition.parts.card` counts all cycles of `π` including fixed points. -/
theorem perm_sign_eq_neg_one_pow_add_card_parts {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign π : ℤ) = (-1) ^ (n + π.partition.parts.card) := by
  have h := congrArg Units.val (Equiv.Perm.sign_of_parts_partition π)
  simpa [Fintype.card_fin, Units.val_pow_eq_pow_val] using h

/-- The sign of a permutation `π` of `Fin n` equals `(-1) ^ (n + TauCeti.orbitCount π)`. -/
theorem perm_sign_eq_neg_one_pow_add_orbitCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign π : ℤ) = (-1) ^ (n + TauCeti.orbitCount π) := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition, perm_sign_eq_neg_one_pow_add_card_parts]

/-- The Girard–Newton identity relating the elementary symmetric functions of `n` elements in a
commutative ring to their power sums. -/
theorem girard_newton_esymm {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (k : ℕ) :
    (k : R) * (List.ofFn x : Multiset R).esymm k =
      ∑ i ∈ Finset.Icc 1 k,
        (-1 : R) ^ (i - 1) * (List.ofFn x : Multiset R).esymm (k - i) * ∑ j : Fin n, x j ^ i := by
  rw [(List.ofFn x : Multiset R).mul_esymm_eq_sum k, Finset.mul_sum]
  refine Finset.sum_bij (fun a _ ↦ a.2) ?_ ?_ ?_ ?_
  · intro a ha
    have hlt := (Finset.mem_filter.mp ha).2
    have hsum := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have h₁ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₁).1
    have h₂ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha₂).1
    exact Prod.ext (by omega) heq
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    exact ⟨(k - i, i), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩,
      rfl⟩
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨had, hlt⟩
    have hsum := Finset.mem_antidiagonal.mp had
    have ha1 : a.1 = k - a.2 := by omega
    have hpar : k + 1 + a.1 = (a.2 - 1) + 2 * (k - a.2 + 1) := by omega
    have hpow : ((List.ofFn x : Multiset R).map (· ^ a.2)).sum = ∑ j : Fin n, x j ^ a.2 := by
      rw [Multiset.map_coe, Multiset.sum_coe, ← List.ofFn_comp', List.sum_ofFn]
    rw [hpow, ← mul_assoc, ← mul_assoc, ← pow_add, hpar, pow_add, pow_mul]
    simp [ha1]

/-- Variant of `girard_newton_esymm` written with `Finset.univ.val.map x` as the multiset of
variables. -/
theorem girard_newton_esymm_univ {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (k : ℕ) :
    (k : R) * (Finset.univ.val.map x).esymm k =
      ∑ i ∈ Finset.Icc 1 k,
        (-1 : R) ^ (i - 1) * (Finset.univ.val.map x).esymm (k - i) * ∑ j : Fin n, x j ^ i := by
  simpa only [Fin.univ_val_map] using girard_newton_esymm x k

/-! ### Section 2.1: `k`-Partial Cycle Covers, Formats, Signs, and `k`-Partial Determinants -/

private lemma card_filter_map_proj {α : Type*} [Fintype α] {n : ℕ}
    (e : α ↪ Fin n × Fin n) (proj : Fin n × Fin n → Fin n)
    (hp : Function.Injective (proj ∘ e)) (u : Fin n) :
    ((Finset.univ.map e).filter (fun p ↦ proj p = u)).card =
      (Finset.univ.filter (fun x : α ↦ proj (e x) = u)).card := by
  have hex : ∀ p, p ∈ (Finset.univ.map e).filter (fun p ↦ proj p = u) →
      ∃! x : α, proj (e x) = proj p := fun p hp' ↦ by
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hp').1 with ⟨x, _, hx⟩
    exact ⟨x, congrArg proj hx, fun y hy ↦ hp (hy.trans (congrArg proj hx).symm)⟩
  refine Finset.card_bij (fun p hp' ↦ Fintype.choose _ (hex p hp')) ?_ ?_ ?_
  · exact fun p hp' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Fintype.choose_spec _ (hex p hp')).trans (Finset.mem_filter.mp hp').2⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hp₁).1 with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hp₂).1 with ⟨x₂, _, hx₂⟩
    have hc₁ : Fintype.choose _ (hex p₁ hp₁) = x₁ :=
      hp ((Fintype.choose_spec _ (hex p₁ hp₁)).trans (congrArg proj hx₁).symm)
    have hc₂ : Fintype.choose _ (hex p₂ hp₂) = x₂ :=
      hp ((Fintype.choose_spec _ (hex p₂ hp₂)).trans (congrArg proj hx₂).symm)
    exact hx₁.symm.trans ((hc₁.symm.trans (hEq.trans hc₂)) ▸ hx₂)
  · intro x hx
    refine ⟨e x, Finset.mem_filter.mpr
      ⟨Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩, (Finset.mem_filter.mp hx).2⟩, ?_⟩
    exact hp (Fintype.choose_spec (fun y ↦ proj (e y) = proj (e x)) _)

private lemma deg_cond_map_perm {α : Type*} [Fintype α] {n : ℕ}
    (f : α → Fin n) (hf : Function.Injective f) (σ : Equiv.Perm α) (u : Fin n) :
    let e : α ↪ Fin n × Fin n := ⟨fun x ↦ (f x, f (σ x)), fun _ _ h ↦ hf (congrArg Prod.fst h)⟩
    ((Finset.univ.map e).filter (fun p ↦ p.1 = u)).card =
      ((Finset.univ.map e).filter (fun p ↦ p.2 = u)).card ∧
    ((Finset.univ.map e).filter (fun p ↦ p.1 = u)).card ≤ 1 := by
  intro e
  rw [card_filter_map_proj e Prod.fst hf u,
    card_filter_map_proj e Prod.snd (hf.comp σ.injective) u]
  refine ⟨Finset.card_bij (fun x _ ↦ σ.symm x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hxu : f x = u := (Finset.mem_filter.mp hx).2
      change f (σ (σ.symm x)) = u
      rwa [σ.apply_symm_apply]⟩)
    (fun _ _ _ _ h ↦ σ.symm.injective h)
    (fun y hy ↦ ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
      σ.symm_apply_apply y⟩),
    Finset.card_le_one.mpr fun x hx y hy ↦
      hf ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)⟩

/-- A `k`-partial cycle cover on vertex set `Fin n`, represented as a set of `k` directed edges in
`Fin n × Fin n` at which every vertex has equal out-degree and in-degree of value at most `1`. -/
@[ext]
structure PartialCycleCover (n k : ℕ) where
  /-- The directed edge set of the partial cycle cover. -/
  edges : Finset (Fin n × Fin n)
  /-- The partial cycle cover contains `k` directed edges. -/
  card_edges : edges.card = k
  /-- Every vertex in `Fin n` has equal out-degree and in-degree in `edges`, at most `1`. -/
  deg_cond : ∀ u : Fin n,
    (edges.filter (fun e ↦ e.1 = u)).card = (edges.filter (fun e ↦ e.2 = u)).card ∧
      (edges.filter (fun e ↦ e.1 = u)).card ≤ 1
  deriving DecidableEq

/-- Finite-type instance for `PartialCycleCover n k` via its edge-set subtype representation. -/
instance instFintypePartialCycleCover (n k : ℕ) : Fintype (PartialCycleCover n k) :=
  Fintype.ofEquiv
    {E : Finset (Fin n × Fin n) //
      E.card = k ∧ ∀ u : Fin n,
        (E.filter (fun e ↦ e.1 = u)).card = (E.filter (fun e ↦ e.2 = u)).card ∧
          (E.filter (fun e ↦ e.1 = u)).card ≤ 1}
    { toFun := fun E ↦ ⟨E.1, E.2.1, E.2.2⟩
      invFun := fun C ↦ ⟨C.edges, C.card_edges, C.deg_cond⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

namespace PartialCycleCover

variable {n k : ℕ}

/-- Every vertex has equal out-degree and in-degree in a partial cycle cover. -/
theorem card_out_eq_card_in (C : PartialCycleCover n k) (u : Fin n) :
    (C.edges.filter (fun e ↦ e.1 = u)).card = (C.edges.filter (fun e ↦ e.2 = u)).card :=
  (C.deg_cond u).1

/-- Every vertex has out-degree at most `1` in a partial cycle cover. -/
theorem card_out_le_one (C : PartialCycleCover n k) (u : Fin n) :
    (C.edges.filter (fun e ↦ e.1 = u)).card ≤ 1 :=
  (C.deg_cond u).2

/-- Every vertex has in-degree at most `1` in a partial cycle cover. -/
theorem card_in_le_one (C : PartialCycleCover n k) (u : Fin n) :
    (C.edges.filter (fun e ↦ e.2 = u)).card ≤ 1 :=
  C.card_out_eq_card_in u ▸ C.card_out_le_one u

private theorem injOn_fst (C : PartialCycleCover n k) :
    Set.InjOn Prod.fst (C.edges : Set (Fin n × Fin n)) := fun e₁ he₁ e₂ he₂ heq ↦
  Finset.card_le_one.mp (C.card_out_le_one e₁.1)
    e₁ (Finset.mem_filter.mpr ⟨he₁, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨he₂, heq.symm⟩)

private theorem injOn_snd (C : PartialCycleCover n k) :
    Set.InjOn Prod.snd (C.edges : Set (Fin n × Fin n)) := fun e₁ he₁ e₂ he₂ heq ↦
  Finset.card_le_one.mp (C.card_in_le_one e₁.2)
    e₁ (Finset.mem_filter.mpr ⟨he₁, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨he₂, heq.symm⟩)

/-- The set of vertices covered by `C`, given by the tails of all directed edges in `C.edges`. -/
def vertices (C : PartialCycleCover n k) : Finset (Fin n) :=
  C.edges.image Prod.fst

/-- Definitional unfolding of `PartialCycleCover.vertices`. -/
theorem vertices_def (C : PartialCycleCover n k) : C.vertices = C.edges.image Prod.fst := by
  rfl

/-- A vertex `u` belongs to `C.vertices` if and only if `C` has an outgoing edge from `u`. -/
@[simp]
theorem mem_vertices_iff {C : PartialCycleCover n k} {u : Fin n} :
    u ∈ C.vertices ↔ ∃ v, (u, v) ∈ C.edges := by
  simp [vertices, Prod.exists]

/-- The image of `C.edges` under `Prod.snd` coincides with `C.vertices`. -/
theorem image_snd_edges (C : PartialCycleCover n k) :
    C.edges.image Prod.snd = C.vertices := by
  ext u
  have hout : (∃ v, (u, v) ∈ C.edges) ↔ 0 < (C.edges.filter (fun e ↦ e.1 = u)).card := by
    rw [Finset.card_pos]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨(u, v), Finset.mem_filter.mpr ⟨hv, rfl⟩⟩,
      fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨b, by rcases Finset.mem_filter.mp hab with ⟨he, rfl⟩; exact he⟩⟩
  have hin : (∃ v, (v, u) ∈ C.edges) ↔ 0 < (C.edges.filter (fun e ↦ e.2 = u)).card := by
    rw [Finset.card_pos]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨(v, u), Finset.mem_filter.mpr ⟨hv, rfl⟩⟩,
      fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨a, by rcases Finset.mem_filter.mp hab with ⟨he, rfl⟩; exact he⟩⟩
  simp only [Finset.mem_image, Prod.exists, exists_eq_right, mem_vertices_iff]
  rw [hin, hout, C.card_out_eq_card_in u]

/-- A vertex `u` belongs to `C.vertices` if and only if `C` has an incoming edge into `u`. -/
theorem mem_vertices_iff_in {C : PartialCycleCover n k} {u : Fin n} :
    u ∈ C.vertices ↔ ∃ v, (v, u) ∈ C.edges := by
  rw [← C.image_snd_edges]
  simp [Prod.exists]

/-- Both endpoints of any edge in `C.edges` lie in `C.vertices`. -/
theorem endpoints_mem_vertices {C : PartialCycleCover n k} {e : Fin n × Fin n}
    (he : e ∈ C.edges) : e.1 ∈ C.vertices ∧ e.2 ∈ C.vertices :=
  ⟨Finset.mem_image_of_mem Prod.fst he, C.image_snd_edges ▸ Finset.mem_image_of_mem Prod.snd he⟩

/-- A `k`-partial cycle cover covers exactly `k` vertices. -/
@[simp]
theorem card_vertices (C : PartialCycleCover n k) : C.vertices.card = k := by
  rw [vertices, Finset.card_image_of_injOn C.injOn_fst, C.card_edges]

private theorem existsUnique_out (C : PartialCycleCover n k) (u : C.vertices) :
    ∃! v : C.vertices, (u.1, v.1) ∈ C.edges := by
  obtain ⟨v₀, hv₀⟩ := mem_vertices_iff.mp u.2
  exact ⟨⟨v₀, (C.endpoints_mem_vertices hv₀).2⟩, hv₀,
    fun v hv ↦ Subtype.ext (congrArg Prod.snd (C.injOn_fst hv hv₀ rfl))⟩

private theorem existsUnique_in (C : PartialCycleCover n k) (v : C.vertices) :
    ∃! u : C.vertices, (u.1, v.1) ∈ C.edges := by
  obtain ⟨u₀, hu₀⟩ := mem_vertices_iff_in.mp v.2
  exact ⟨⟨u₀, (C.endpoints_mem_vertices hu₀).1⟩, hu₀,
    fun u hu ↦ Subtype.ext (congrArg Prod.fst (C.injOn_snd hu hu₀ rfl))⟩

/-- The permutation induced by a partial cycle cover `C` on its covered vertex set `C.vertices`,
sending each covered vertex to its unique out-neighbor in `C.edges`. -/
def perm (C : PartialCycleCover n k) : Equiv.Perm C.vertices where
  toFun u := Fintype.choose (fun v : C.vertices ↦ (u.1, v.1) ∈ C.edges) (C.existsUnique_out u)
  invFun v := Fintype.choose (fun u : C.vertices ↦ (u.1, v.1) ∈ C.edges) (C.existsUnique_in v)
  left_inv u := by
    have h₁ :=
      Fintype.choose_spec (fun v : C.vertices ↦ (u.1, v.1) ∈ C.edges) (C.existsUnique_out u)
    set v := Fintype.choose (fun v : C.vertices ↦ (u.1, v.1) ∈ C.edges) (C.existsUnique_out u)
    have h₂ :=
      Fintype.choose_spec (fun w : C.vertices ↦ (w.1, v.1) ∈ C.edges) (C.existsUnique_in v)
    exact Subtype.ext (congrArg Prod.fst (C.injOn_snd h₂ h₁ rfl))
  right_inv v := by
    have h₁ :=
      Fintype.choose_spec (fun u : C.vertices ↦ (u.1, v.1) ∈ C.edges) (C.existsUnique_in v)
    set u := Fintype.choose (fun u : C.vertices ↦ (u.1, v.1) ∈ C.edges) (C.existsUnique_in v)
    have h₂ :=
      Fintype.choose_spec (fun w : C.vertices ↦ (u.1, w.1) ∈ C.edges) (C.existsUnique_out u)
    exact Subtype.ext (congrArg Prod.snd (C.injOn_fst h₂ h₁ rfl))

/-- For every `u : C.vertices`, the pair `(u, C.perm u)` is an edge of `C`. -/
@[simp]
theorem mem_edges_perm (C : PartialCycleCover n k) (u : C.vertices) :
    (u.1, (C.perm u).1) ∈ C.edges :=
  Fintype.choose_spec (fun v : C.vertices ↦ (u.1, v.1) ∈ C.edges) (C.existsUnique_out u)

/-- For covered vertices `u, v : C.vertices`, `(u, v) ∈ C.edges` holds iff `C.perm u = v`. -/
theorem mem_edges_iff_perm {C : PartialCycleCover n k} {u v : C.vertices} :
    (u.1, v.1) ∈ C.edges ↔ C.perm u = v :=
  ⟨fun h ↦ Subtype.ext (congrArg Prod.snd (C.injOn_fst (C.mem_edges_perm u) h rfl)),
    fun h ↦ h ▸ C.mem_edges_perm u⟩

/-- `C.edges` is the image of `C.vertices` under `u ↦ (u, C.perm u)`. -/
theorem edges_eq_map_perm (C : PartialCycleCover n k) :
    C.edges = Finset.univ.map
      ⟨fun u : C.vertices ↦ (u.1, (C.perm u).1),
        fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩ := by
  ext ⟨a, b⟩
  rw [Finset.mem_map]
  refine ⟨fun he ↦ ?_, fun ⟨u, _, h⟩ ↦ ?_⟩
  · have ha : a ∈ C.vertices := (C.endpoints_mem_vertices he).1
    have hb : b ∈ C.vertices := (C.endpoints_mem_vertices he).2
    have hp : C.perm ⟨a, ha⟩ = ⟨b, hb⟩ := mem_edges_iff_perm.mp he
    exact ⟨⟨a, ha⟩, Finset.mem_univ _, Prod.ext rfl (congrArg Subtype.val hp)⟩
  · change (u.1, (C.perm u).1) = (a, b) at h
    exact h ▸ C.mem_edges_perm u

/-- Construct a `k`-partial cycle cover from a `k`-element vertex subset `S` and `π : Perm S`. -/
def ofPerm (S : Finset (Fin n)) (hS : S.card = k) (π : Equiv.Perm S) : PartialCycleCover n k where
  edges := Finset.univ.map
    ⟨fun u : S ↦ (u.1, (π u).1), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩
  card_edges := by simp [hS]
  deg_cond := deg_cond_map_perm Subtype.val Subtype.val_injective π

/-- Edge set of `PartialCycleCover.ofPerm`. -/
@[simp]
theorem edges_ofPerm (S : Finset (Fin n)) (hS : S.card = k) (π : Equiv.Perm S) :
    (ofPerm S hS π).edges = Finset.univ.map
      ⟨fun u : S ↦ (u.1, (π u).1), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩ := by
  rfl

/-- Covered vertex set of `PartialCycleCover.ofPerm`. -/
@[simp]
theorem vertices_ofPerm (S : Finset (Fin n)) (hS : S.card = k) (π : Equiv.Perm S) :
    (ofPerm S hS π).vertices = S := by
  ext u
  rw [vertices, edges_ofPerm, Finset.mem_image]
  refine ⟨fun ⟨e, he, hfst⟩ ↦ ?_, fun hu ↦
    ⟨(u, (π ⟨u, hu⟩).1), Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩, rfl⟩⟩
  rcases Finset.mem_map.mp he with ⟨x, _, hx⟩
  change (x.1, (π x).1) = e at hx
  exact (hfst.symm.trans (congrArg Prod.fst hx).symm) ▸ x.2

/-- Number of directed cycles (including self-loops) in a partial cycle cover `C`. -/
noncomputable def cycleCount (C : PartialCycleCover n k) : ℕ :=
  TauCeti.orbitCount C.perm

/-- Definitional unfolding of `PartialCycleCover.cycleCount`. -/
theorem cycleCount_def (C : PartialCycleCover n k) : C.cycleCount = TauCeti.orbitCount C.perm := by
  rfl

/-- The partition format `λ ⊢ k` of cycle lengths of a `k`-partial cycle cover `C`. -/
def format (C : PartialCycleCover n k) : Nat.Partition k where
  parts := C.perm.partition.parts
  parts_pos := C.perm.partition.parts_pos
  parts_sum :=
    C.perm.partition.parts_sum.trans ((Fintype.card_coe C.vertices).trans C.card_vertices)

/-- The multiset of parts of `C.format` is `C.perm.partition.parts`. -/
@[simp]
theorem parts_format (C : PartialCycleCover n k) : C.format.parts = C.perm.partition.parts := by
  rfl

/-- The number of parts in `C.format` equals `C.cycleCount`. -/
theorem card_parts_format (C : PartialCycleCover n k) : C.format.parts.card = C.cycleCount :=
  (Equiv.Perm.orbitCount_eq_card_parts_partition C.perm).symm

/-- The sign `(-1) ^ (|C| + σ(C))` of a partial cycle cover `C`. -/
noncomputable def sign (C : PartialCycleCover n k) : ℤ :=
  (-1) ^ (C.edges.card + C.cycleCount)

/-- Definitional unfolding of `PartialCycleCover.sign`. -/
theorem sign_def (C : PartialCycleCover n k) : C.sign = (-1) ^ (C.edges.card + C.cycleCount) := by
  rfl

/-- The sign of `C` equals `(-1) ^ (k + C.format.parts.card)`. -/
theorem sign_eq_neg_one_pow_format (C : PartialCycleCover n k) :
    C.sign = (-1) ^ (k + C.format.parts.card) := by
  rw [sign_def, C.card_edges, card_parts_format]

/-- The sign of `C` agrees with the permutation sign of `C.perm`. -/
theorem sign_eq_perm_sign (C : PartialCycleCover n k) :
    C.sign = (Equiv.Perm.sign C.perm : ℤ) := by
  have h := congrArg Units.val (Equiv.Perm.sign_of_parts_partition C.perm)
  simp only [Fintype.card_coe, C.card_vertices, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h
  rw [sign_eq_neg_one_pow_format, parts_format, h]

end PartialCycleCover

private lemma sigma_perm_ext {n k : ℕ} {S₁ S₂ : {S : Finset (Fin n) // S.card = k}}
    {π₁ : Equiv.Perm S₁.1} {π₂ : Equiv.Perm S₂.1}
    (hS : S₁.1 = S₂.1)
    (hπ : ∀ u : S₁.1, (π₁ u).1 = (π₂ ⟨u.1, hS ▸ u.2⟩).1) :
    (⟨S₁, π₁⟩ : Σ S : {S : Finset (Fin n) // S.card = k}, Equiv.Perm S.1) = ⟨S₂, π₂⟩ := by
  rcases S₁ with ⟨s₁, hs₁⟩
  rcases S₂ with ⟨s₂, hs₂⟩
  dsimp at hS hπ
  subst hS
  congr 1
  exact Equiv.ext fun u ↦ Subtype.ext (hπ u)

/-- Equivalence between `k`-partial cycle covers on `Fin n` and pairs `(S, π)` consisting of a
`k`-element vertex subset `S ⊆ Fin n` together with a permutation `π` of `S`. -/
def partialCycleCoverEquivSigmaPerm (n k : ℕ) :
    PartialCycleCover n k ≃ Σ S : {S : Finset (Fin n) // S.card = k}, Equiv.Perm S.1 where
  toFun C := ⟨⟨C.vertices, C.card_vertices⟩, C.perm⟩
  invFun p := PartialCycleCover.ofPerm p.1.1 p.1.2 p.2
  left_inv C := PartialCycleCover.ext C.edges_eq_map_perm.symm
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, π⟩
    have hvS : (PartialCycleCover.ofPerm S hS π).vertices = S :=
      PartialCycleCover.vertices_ofPerm S hS π
    refine sigma_perm_ext hvS fun u ↦ ?_
    have huS : u.1 ∈ S := (Finset.ext_iff.mp hvS u.1).mp u.2
    let uS : S := ⟨u.1, huS⟩
    have hedge : (u.1, (π uS).1) ∈ (PartialCycleCover.ofPerm S hS π).edges := by
      rw [PartialCycleCover.edges_ofPerm]
      exact Finset.mem_map.mpr ⟨uS, Finset.mem_univ uS, rfl⟩
    have hv : (π uS).1 ∈ (PartialCycleCover.ofPerm S hS π).vertices :=
      (Finset.ext_iff.mp hvS (π uS).1).mpr (π uS).2
    have hp : (PartialCycleCover.ofPerm S hS π).perm u = ⟨(π uS).1, hv⟩ :=
      PartialCycleCover.mem_edges_iff_perm.mp hedge
    exact congrArg Subtype.val hp

/-- Forward evaluation of `partialCycleCoverEquivSigmaPerm`. -/
@[simp]
theorem partialCycleCoverEquivSigmaPerm_apply {n k : ℕ} (C : PartialCycleCover n k) :
    partialCycleCoverEquivSigmaPerm n k C = ⟨⟨C.vertices, C.card_vertices⟩, C.perm⟩ := by
  rfl

/-- Edge set of `(partialCycleCoverEquivSigmaPerm n k).symm`. -/
@[simp]
theorem partialCycleCoverEquivSigmaPerm_symm_edges {n k : ℕ}
    (S : {S : Finset (Fin n) // S.card = k}) (π : Equiv.Perm S.1) :
    ((partialCycleCoverEquivSigmaPerm n k).symm ⟨S, π⟩).edges =
      Finset.univ.map
        ⟨fun u : S.1 ↦ (u.1, (π u).1), fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)⟩ := by
  rfl

/-- Vertex set of `(partialCycleCoverEquivSigmaPerm n k).symm`. -/
@[simp]
theorem partialCycleCoverEquivSigmaPerm_symm_vertices {n k : ℕ}
    (S : {S : Finset (Fin n) // S.card = k}) (π : Equiv.Perm S.1) :
    ((partialCycleCoverEquivSigmaPerm n k).symm ⟨S, π⟩).vertices = S.1 :=
  PartialCycleCover.vertices_ofPerm S.1 S.2 π

/-- Sign of `(partialCycleCoverEquivSigmaPerm n k).symm ⟨S, π⟩`. -/
@[simp]
theorem partialCycleCoverEquivSigmaPerm_symm_sign {n k : ℕ}
    (S : {S : Finset (Fin n) // S.card = k}) (π : Equiv.Perm S.1) :
    ((partialCycleCoverEquivSigmaPerm n k).symm ⟨S, π⟩).sign = (Equiv.Perm.sign π : ℤ) := by
  set C := (partialCycleCoverEquivSigmaPerm n k).symm ⟨S, π⟩
  have hEq : partialCycleCoverEquivSigmaPerm n k C = ⟨S, π⟩ :=
    (partialCycleCoverEquivSigmaPerm n k).apply_symm_apply ⟨S, π⟩
  have hV : C.vertices = S.1 := congrArg (fun q ↦ q.1.1) hEq
  let e : C.vertices ≃ S.1 := Equiv.subtypeEquivRight fun x ↦ by rw [hV]
  have he : e.permCongr C.perm = π := by
    apply Equiv.ext
    intro x
    have hedge : ((e.symm x).1, (π x).1) ∈ C.edges := by
      change ((e.symm x).1, (π x).1) ∈ (PartialCycleCover.ofPerm S.1 S.2 π).edges
      rw [PartialCycleCover.edges_ofPerm]
      exact Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩
    have hp : C.perm (e.symm x) = e.symm (π x) := PartialCycleCover.mem_edges_iff_perm.mp hedge
    simpa [Equiv.permCongr_apply] using congrArg e hp
  rw [C.sign_eq_perm_sign, ← he, Equiv.Perm.sign_permCongr]

/-- The `k`-partial determinant `det_k(A)` of an `n × n` matrix `A`, summing `det(A[S])` over all
`k`-element subsets `S ⊆ Fin n`. -/
def partialDet {R : Type*} [CommRing R] {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)).det

/-- Definitional unfolding of `partialDet`. -/
theorem partialDet_def {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    partialDet k A =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)).det := by
  rfl

/-- `partialDet k A` agrees with `Matrix.principalMinorSum A k`. -/
theorem partialDet_eq_principalMinorSum {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    partialDet k A = A.principalMinorSum k := by
  rw [partialDet_def, Matrix.principalMinorSum_def]
  exact Finset.sum_congr rfl fun S _ ↦ (Matrix.principalMinor_def A S).symm

/-- At `k = 0`, `partialDet 0 A = 1`. -/
@[simp]
theorem partialDet_zero {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    partialDet 0 A = 1 := by
  rw [partialDet_eq_principalMinorSum, A.principalMinorSum_zero]

/-- At `k = n`, `partialDet n A = A.det`. -/
@[simp]
theorem partialDet_self {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    partialDet n A = A.det := by
  simpa [partialDet_eq_principalMinorSum] using A.principalMinorSum_card

/-- For `n < k`, `partialDet k A = 0`. -/
theorem partialDet_of_gt {R : Type*} [CommRing R] {n k : ℕ} (h : n < k)
    (A : Matrix (Fin n) (Fin n) R) :
    partialDet k A = 0 := by
  rw [partialDet_eq_principalMinorSum]
  exact A.principalMinorSum_eq_zero_of_card_lt (by simpa using h)

/-- Expansion of the `k`-partial determinant `partialDet k A` as a signed sum of edge-weight
products over all `k`-partial cycle covers in `PartialCycleCover n k`. -/
theorem partialDet_eq_sum_partialCycleCover {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    partialDet k A = ∑ C : PartialCycleCover n k, C.sign • ∏ e ∈ C.edges, A e.1 e.2 := by
  rw [← (partialCycleCoverEquivSigmaPerm n k).symm.sum_comp, Fintype.sum_sigma, partialDet_def]
  have hpow :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (A.submatrix (fun i : S ↦ i.1) (fun j : S ↦ j.1)).det =
      ∑ S : {S : Finset (Fin n) // S.card = k},
        (A.submatrix (fun i : S.1 ↦ i.1) (fun j : S.1 ↦ j.1)).det :=
    Finset.sum_bij (fun S hS ↦ ⟨S, Finset.mem_powersetCard_univ.mp hS⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun S _ ↦ ⟨S.1, Finset.mem_powersetCard_univ.mpr S.2, rfl⟩) (fun _ _ ↦ rfl)
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [partialCycleCoverEquivSigmaPerm_symm_sign, partialCycleCoverEquivSigmaPerm_symm_edges,
    Finset.prod_map, Units.smul_def]
  rfl

/-! ### Canonical Directed Cycles, Cycle-Cover Digraphs, Automorphisms, and Embedding Fibers -/

/-- The canonical directed cycle digraph `C_ℓ` on `Fin ℓ`, with directed arcs `i → (i + 1) mod ℓ`
(including a single self-loop when `ℓ = 1` and empty when `ℓ = 0`). -/
def cycleDigraph (ℓ : ℕ) : Digraph (Fin ℓ) where
  Adj i j := (i.val + 1) % ℓ = j.val

/-- Definitional unfolding of `cycleDigraph`. -/
theorem cycleDigraph_def (ℓ : ℕ) :
    cycleDigraph ℓ = { Adj := fun i j ↦ (i.val + 1) % ℓ = j.val } := by
  rfl

/-- Adjacency characterization in `cycleDigraph ℓ`. -/
@[simp]
theorem cycleDigraph_adj_iff {ℓ : ℕ} {i j : Fin ℓ} :
    (cycleDigraph ℓ).Adj i j ↔ (i.val + 1) % ℓ = j.val :=
  .rfl

/-- The cyclic shift permutation `i ↦ (i + 1) mod ℓ` on `Fin ℓ` (identity when `ℓ = 0`). -/
def cycleNext {ℓ : ℕ} : Equiv.Perm (Fin ℓ) :=
  finRotate ℓ

/-- Underlying natural-number value of `cycleNext i`. -/
@[simp]
theorem val_cycleNext {ℓ : ℕ} (i : Fin ℓ) : (cycleNext i).val = (i.val + 1) % ℓ := by
  rcases ℓ with _ | m
  · exact i.elim0
  · rcases m with _ | m'
    · have hi : i.val = 0 := by omega
      have h0 : (cycleNext i).val = 0 := by omega
      rw [h0, hi]
    · change (finRotate (m' + 2) i).val = (i.val + 1) % (m' + 2)
      rw [finRotate_apply, Fin.add_def, Fin.val_one]

/-- Adjacency in `cycleDigraph ℓ` holds if and only if `j = cycleNext i`. -/
theorem cycleDigraph_adj_iff_eq_cycleNext {ℓ : ℕ} {i j : Fin ℓ} :
    (cycleDigraph ℓ).Adj i j ↔ j = cycleNext i := by
  rw [cycleDigraph_adj_iff, Fin.ext_iff, val_cycleNext, eq_comm]

private theorem fullCycleType_cycleNext {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (cycleNext (ℓ := ℓ)).fullCycleType = {ℓ} := by
  by_cases h2 : 2 ≤ ℓ
  · change (finRotate ℓ).fullCycleType = {ℓ}
    rw [Equiv.Perm.fullCycleType_eq_cycleType (support_finRotate_of_le h2),
      cycleType_finRotate_of_le h2]
  · have h1 : ℓ = 1 := by omega
    subst h1
    have hc : (cycleNext (ℓ := 1)) = 1 := Subsingleton.elim _ _
    rw [hc, Equiv.Perm.fullCycleType_one, Fintype.card_fin]
    rfl

/-- A set of directed edges `γ ⊆ Fin n × Fin n` is a directed cycle (allowing `1`-cycles, i.e.,
self-loops) if it is the arc image of `cycleDigraph ℓ` along an injective vertex map
`Fin ℓ ↪ Fin n` for some `ℓ ≥ 1`. -/
def IsDirectedCycle {n : ℕ} (γ : Finset (Fin n × Fin n)) : Prop :=
  ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ) (v : Fin ℓ ↪ Fin n),
    γ = Finset.univ.map
      ⟨fun i : Fin ℓ ↦ (v i, v (cycleNext i)), fun _ _ h ↦ v.injective (congrArg Prod.fst h)⟩

/-- Definitional unfolding of `IsDirectedCycle`. -/
theorem isDirectedCycle_iff {n : ℕ} {γ : Finset (Fin n × Fin n)} :
    IsDirectedCycle γ ↔
      ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ) (v : Fin ℓ ↪ Fin n),
        γ = Finset.univ.map
          ⟨fun i : Fin ℓ ↦ (v i, v (cycleNext i)),
            fun _ _ h ↦ v.injective (congrArg Prod.fst h)⟩ :=
  .rfl

/-- Vertex type of the canonical cycle-cover digraph `C_p` associated with a partition
`p : Nat.Partition k`, indexed by the parts of `p.parts.toList` and positions within each cycle. -/
abbrev CycleCoverVertex {k : ℕ} (p : Nat.Partition k) : Type :=
  Σ idx : Fin p.parts.toList.length, Fin (p.parts.toList[idx.val])

/-- Every part entry in `p.parts.toList` is at least `1`. -/
theorem one_le_getElem_parts_toList {k : ℕ} (p : Nat.Partition k)
    (idx : Fin p.parts.toList.length) :
    1 ≤ p.parts.toList[idx.val] :=
  p.parts_pos (Multiset.mem_toList.mp (List.getElem_mem idx.isLt))

/-- Every part entry in `p.parts.toList` is at most `k`. -/
theorem getElem_parts_toList_le {k : ℕ} (p : Nat.Partition k)
    (idx : Fin p.parts.toList.length) :
    p.parts.toList[idx.val] ≤ k :=
  Nat.Partition.le_of_mem_parts (Multiset.mem_toList.mp (List.getElem_mem idx.isLt))

private lemma sum_fin_getElem_eq_sum : ∀ L : List ℕ, (∑ idx : Fin L.length, L[idx.val]) = L.sum
  | [] => by simp
  | a :: L => by
    change (∑ idx : Fin (L.length + 1), (a :: L)[idx.val]) = (a :: L).sum
    rw [Fin.sum_univ_succ]
    simp [sum_fin_getElem_eq_sum L]

private lemma sum_singleton_multiset_eq_coe :
    ∀ L : List ℕ, (∑ idx : Fin L.length, ({L[idx.val]} : Multiset ℕ)) = (L : Multiset ℕ)
  | [] => by simp
  | a :: L => by
    change (∑ idx : Fin (L.length + 1), ({(a :: L)[idx.val]} : Multiset ℕ)) =
      ((a :: L) : Multiset ℕ)
    rw [Fin.sum_univ_succ]
    simp [sum_singleton_multiset_eq_coe L]

/-- The canonical cycle-cover vertex type `CycleCoverVertex p` has cardinality `k`. -/
theorem card_cycleCoverVertex {k : ℕ} (p : Nat.Partition k) :
    Fintype.card (CycleCoverVertex p) = k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [sum_fin_getElem_eq_sum, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

/-- The canonical successor permutation on `CycleCoverVertex p`, acting by `cycleNext` on each
cycle component independently. -/
noncomputable def cycleCoverNext {k : ℕ} (p : Nat.Partition k) :
    Equiv.Perm (CycleCoverVertex p) :=
  Equiv.sigmaCongrRight fun _ ↦ cycleNext

/-- Action of `cycleCoverNext p` on a component-position pair `⟨idx, i⟩`. -/
@[simp]
theorem cycleCoverNext_mk {k : ℕ} (p : Nat.Partition k) (idx : Fin p.parts.toList.length)
    (i : Fin (p.parts.toList[idx.val])) :
    cycleCoverNext p ⟨idx, i⟩ = ⟨idx, cycleNext i⟩ := by
  rfl

/-- First projection of `cycleCoverNext p u`. -/
@[simp]
theorem fst_cycleCoverNext {k : ℕ} (p : Nat.Partition k) (u : CycleCoverVertex p) :
    (cycleCoverNext p u).1 = u.1 := by
  rfl

/-- Full cycle partition parts of `cycleCoverNext p` equal `p.parts`. -/
@[simp]
theorem parts_partition_cycleCoverNext {k : ℕ} (p : Nat.Partition k) :
    (cycleCoverNext p).partition.parts = p.parts := by
  classical
  have hsig : (cycleCoverNext p).partition.parts =
      ∑ idx : Fin p.parts.toList.length,
        (cycleNext (ℓ := p.parts.toList[idx.val])).partition.parts := by
    convert Equiv.Perm.parts_partition_sigmaCongrRight
      (fun idx : Fin p.parts.toList.length ↦ (cycleNext (ℓ := p.parts.toList[idx.val])))
    exact Equiv.ext fun ⟨_, _⟩ ↦ rfl
  rw [hsig]
  refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans
    ((sum_singleton_multiset_eq_coe p.parts.toList).trans (Multiset.coe_toList p.parts))
  rw [← Equiv.Perm.fullCycleType_def,
    fullCycleType_cycleNext (one_le_getElem_parts_toList p idx)]

/-- The canonical cycle-cover digraph `C_p` for `p : Nat.Partition k`, consisting of vertex-disjoint
directed cycles of lengths given by the parts of `p`. -/
noncomputable def cycleCoverDigraph {k : ℕ} (p : Nat.Partition k) :
    Digraph (CycleCoverVertex p) where
  Adj u v := v = cycleCoverNext p u

/-- Adjacency in `cycleCoverDigraph p` holds iff `v = cycleCoverNext p u`. -/
@[simp]
theorem cycleCoverDigraph_adj_iff {k : ℕ} {p : Nat.Partition k} {u v : CycleCoverVertex p} :
    (cycleCoverDigraph p).Adj u v ↔ v = cycleCoverNext p u :=
  .rfl

/-- Componentwise sigma characterization of adjacency in `cycleCoverDigraph p`: `u` is adjacent to
`v` iff they lie in the same cycle component `u.1 = v.1` and their positions are adjacent in
`cycleDigraph`. -/
theorem cycleCoverDigraph_adj_sigma_iff {k : ℕ} {p : Nat.Partition k}
    {u v : CycleCoverVertex p} :
    (cycleCoverDigraph p).Adj u v ↔
      ∃ h : u.1 = v.1, (cycleDigraph (p.parts.toList[v.1.val])).Adj (h ▸ u.2) v.2 := by
  rcases u with ⟨idx₁, i⟩
  rcases v with ⟨idx₂, j⟩
  rw [cycleCoverDigraph_adj_iff, cycleCoverNext_mk, Sigma.mk.inj_iff]
  constructor
  · rintro ⟨hidx, hj⟩
    cases hidx
    rw [heq_eq_eq] at hj
    exact ⟨rfl, cycleDigraph_adj_iff_eq_cycleNext.mpr hj⟩
  · rintro ⟨hidx, hadj⟩
    dsimp at hidx hadj
    cases hidx
    exact ⟨rfl, heq_of_eq (cycleDigraph_adj_iff_eq_cycleNext.mp hadj)⟩

/-- Sign `(-1) ^ (k + |p|)` shared by all `k`-partial cycle covers of format `p`. -/
def cycleCoverSign {k : ℕ} (p : Nat.Partition k) : ℤ :=
  (-1) ^ (k + p.parts.card)

/-- Definitional unfolding of `cycleCoverSign`. -/
theorem cycleCoverSign_def {k : ℕ} (p : Nat.Partition k) :
    cycleCoverSign p = (-1) ^ (k + p.parts.card) := by rfl

/-- Every partial cycle cover `C` has sign `cycleCoverSign C.format`. -/
theorem sign_eq_cycleCoverSign {n k : ℕ} (C : PartialCycleCover n k) :
    C.sign = cycleCoverSign C.format := C.sign_eq_neg_one_pow_format

/-- If `C.format = p`, then `C.sign = cycleCoverSign p`. -/
theorem sign_eq_cycleCoverSign_of_format {n k : ℕ} {C : PartialCycleCover n k}
    {p : Nat.Partition k} (h : C.format = p) : C.sign = cycleCoverSign p := by
  rw [sign_eq_cycleCoverSign, h]

/-- Weighted subgraph count `sub(C_p → A)`, summing edge-weight products over all `k`-partial
cycle covers on `Fin n` of format `p`. -/
noncomputable def subCount {R : Type*} [CommSemiring R] {n k : ℕ} (p : Nat.Partition k)
    (A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ C ∈ Finset.univ.filter (fun C : PartialCycleCover n k ↦ C.format = p), ∏ e ∈ C.edges, A e.1 e.2

/-- Definitional unfolding of `subCount`. -/
theorem subCount_def {R : Type*} [CommSemiring R] {n k : ℕ} (p : Nat.Partition k)
    (A : Matrix (Fin n) (Fin n) R) :
    subCount p A =
      ∑ C ∈ Finset.univ.filter (fun C : PartialCycleCover n k ↦ C.format = p),
        ∏ e ∈ C.edges, A e.1 e.2 := by rfl

/-- Expansion of `partialDet k A` grouped by partition format `p : Nat.Partition k`. -/
theorem partialDet_eq_sum_partition_subCount {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    partialDet k A = ∑ p : Nat.Partition k, cycleCoverSign p • subCount p A := by
  rw [partialDet_eq_sum_partialCycleCover]
  rw [← Finset.sum_fiberwise_of_maps_to (g := PartialCycleCover.format)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [subCount_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  rw [sign_eq_cycleCoverSign_of_format (Finset.mem_filter.mp hC).2]

/-! ### Embedding-to-Cycle-Cover Bridge and Disjoint-Cycle Characterization -/

/-- The `k`-partial cycle cover on `Fin n` induced by an injective vertex map
`f : CycleCoverVertex p ↪ Fin n`. -/
noncomputable def inducedCycleCover {n k : ℕ} (p : Nat.Partition k)
    (f : CycleCoverVertex p ↪ Fin n) : PartialCycleCover n k where
  edges := Finset.univ.map
    ⟨fun u : CycleCoverVertex p ↦ (f u, f (cycleCoverNext p u)),
      fun _ _ h ↦ f.injective (congrArg Prod.fst h)⟩
  card_edges := by
    rw [Finset.card_map, Finset.card_univ]
    exact card_cycleCoverVertex p
  deg_cond := deg_cond_map_perm f f.injective (cycleCoverNext p)

/-- Edge set of `inducedCycleCover p f`. -/
@[simp]
theorem edges_inducedCycleCover {n k : ℕ} (p : Nat.Partition k)
    (f : CycleCoverVertex p ↪ Fin n) :
    (inducedCycleCover p f).edges = Finset.univ.map
      ⟨fun u : CycleCoverVertex p ↦ (f u, f (cycleCoverNext p u)),
        fun _ _ h ↦ f.injective (congrArg Prod.fst h)⟩ := by
  rfl

/-- Covered vertex set of `inducedCycleCover p f`. -/
@[simp]
theorem vertices_inducedCycleCover {n k : ℕ} (p : Nat.Partition k)
    (f : CycleCoverVertex p ↪ Fin n) :
    (inducedCycleCover p f).vertices = Finset.univ.map f := by
  ext v
  rw [PartialCycleCover.vertices_def, edges_inducedCycleCover, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases Finset.mem_map.mp he with ⟨u, _, hu⟩
    change (f u, f (cycleCoverNext p u)) = e at hu
    exact ⟨u, Finset.mem_univ u, congrArg Prod.fst hu⟩
  · rintro ⟨u, _, rfl⟩
    exact ⟨(f u, f (cycleCoverNext p u)), Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩, rfl⟩

/-- Every cycle cover induced by an embedding of `CycleCoverVertex p` has format `p`. -/
@[simp]
theorem format_inducedCycleCover {n k : ℕ} (p : Nat.Partition k)
    (f : CycleCoverVertex p ↪ Fin n) :
    (inducedCycleCover p f).format = p := by
  have hex : ∀ v : (inducedCycleCover p f).vertices, ∃! u : CycleCoverVertex p, f u = v.1 := by
    intro v
    have hv : v.1 ∈ Finset.univ.map f :=
      (Finset.ext_iff.mp (vertices_inducedCycleCover p f) v.1).mp v.2
    rcases Finset.mem_map.mp hv with ⟨u, _, hu⟩
    exact ⟨u, hu, fun w hw ↦ f.injective (hw.trans hu.symm)⟩
  let ef : CycleCoverVertex p ≃ (inducedCycleCover p f).vertices :=
    { toFun := fun u ↦ ⟨f u, (Finset.ext_iff.mp (vertices_inducedCycleCover p f) (f u)).mpr
        (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩)⟩
      invFun := fun v ↦ Fintype.choose (fun u ↦ f u = v.1) (hex v)
      left_inv := fun u ↦ f.injective (Fintype.choose_spec (fun w ↦ f w = f u) _)
      right_inv := fun v ↦ Subtype.ext (Fintype.choose_spec (fun w ↦ f w = v.1) (hex v)) }
  have hperm : ef.permCongr (cycleCoverNext p) = (inducedCycleCover p f).perm := by
    apply Equiv.ext
    intro x
    obtain ⟨u, rfl⟩ := ef.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    symm
    apply PartialCycleCover.mem_edges_iff_perm.mp
    rw [edges_inducedCycleCover]
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
  apply Nat.Partition.ext
  rw [PartialCycleCover.parts_format, ← hperm, Equiv.Perm.parts_partition_permCongr,
    parts_partition_cycleCoverNext]

/-- Product of matrix edge weights over `(inducedCycleCover p f).edges`. -/
theorem prod_edges_inducedCycleCover {R : Type*} [CommSemiring R] {n k : ℕ}
    (p : Nat.Partition k) (f : CycleCoverVertex p ↪ Fin n) (A : Matrix (Fin n) (Fin n) R) :
    (∏ e ∈ (inducedCycleCover p f).edges, A e.1 e.2) =
      ∏ u : CycleCoverVertex p, A (f u) (f (cycleCoverNext p u)) := by
  rw [edges_inducedCycleCover, Finset.prod_map]
  rfl

private theorem exists_embedding_inducedCycleCover_eq {n k : ℕ} (p : Nat.Partition k)
    (C : PartialCycleCover n k) (hC : C.format = p) :
    ∃ f : CycleCoverVertex p ↪ Fin n, inducedCycleCover p f = C := by
  have hcard : Fintype.card (CycleCoverVertex p) = Fintype.card C.vertices := by
    rw [card_cycleCoverVertex, Fintype.card_coe, C.card_vertices]
  let e₀ : CycleCoverVertex p ≃ C.vertices := Fintype.equivOfCardEq hcard
  let τ : Equiv.Perm (CycleCoverVertex p) := e₀.symm.permCongr C.perm
  have hpart : (cycleCoverNext p).partition = τ.partition := by
    apply Nat.Partition.ext
    rw [parts_partition_cycleCoverNext, Equiv.Perm.parts_partition_permCongr,
      ← C.parts_format, hC]
  obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr hpart.symm)
  let e : CycleCoverVertex p ≃ C.vertices := g.symm.trans e₀
  have he : ∀ u : CycleCoverVertex p, e (cycleCoverNext p u) = C.perm (e u) := by
    intro u
    have hgu : τ (g.symm u) = g.symm (cycleCoverNext p u) := by
      have h1 : (g * τ * g⁻¹) u = cycleCoverNext p u := Equiv.Perm.ext_iff.mp hg u
      have h2 : g (τ (g.symm u)) = cycleCoverNext p u := by simpa [Equiv.Perm.mul_apply] using h1
      exact g.injective (by simpa using h2)
    change e₀ (g.symm (cycleCoverNext p u)) = C.perm (e₀ (g.symm u))
    rw [← hgu]
    simp [τ, Equiv.permCongr_apply]
  let f : CycleCoverVertex p ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f, PartialCycleCover.ext ?_⟩
  rw [edges_inducedCycleCover, C.edges_eq_map_perm]
  ext ⟨a, b⟩
  rw [Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨u, _, h⟩
    change (f u, f (cycleCoverNext p u)) = (a, b) at h
    refine ⟨e u, Finset.mem_univ _, ?_⟩
    change ((e u).1, (C.perm (e u)).1) = (a, b)
    rwa [← he u]
  · rintro ⟨v, _, h⟩
    change (v.1, (C.perm v).1) = (a, b) at h
    refine ⟨e.symm v, Finset.mem_univ _, ?_⟩
    change ((e (e.symm v)).1, (e (cycleCoverNext p (e.symm v))).1) = (a, b)
    rwa [he, Equiv.apply_symm_apply]

/-- Characterization of `k`-partial cycle covers as `k`-edge subsets partitioned into pairwise
vertex-disjoint directed cycles. -/
theorem exists_partialCycleCover_iff_disjoint_cycles {n k : ℕ} (E : Finset (Fin n × Fin n)) :
    (∃ C : PartialCycleCover n k, C.edges = E) ↔
      E.card = k ∧ ∃ 𝒟 : Finset (Finset (Fin n × Fin n)),
        (∀ γ ∈ 𝒟, IsDirectedCycle γ) ∧
        (𝒟 : Set (Finset (Fin n × Fin n))).Pairwise
          (fun γ₁ γ₂ ↦ Disjoint (γ₁.image Prod.fst) (γ₂.image Prod.fst)) ∧
        𝒟.biUnion id = E := by
  classical
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨C.card_edges, ?_⟩
    obtain ⟨f, hf⟩ := exists_embedding_inducedCycleCover_eq C.format C rfl
    let L := C.format.parts.toList
    let cyc : Fin L.length → Finset (Fin n × Fin n) := fun idx ↦
      Finset.univ.map
        ⟨fun i : Fin L[idx.val] ↦ (f ⟨idx, i⟩, f ⟨idx, cycleNext i⟩),
          fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (f.injective (congrArg Prod.fst h))).2⟩
    refine ⟨Finset.univ.image cyc, ?_, ?_, ?_⟩
    · intro γ hγ
      rcases Finset.mem_image.mp hγ with ⟨idx, _, rfl⟩
      exact ⟨L[idx.val], one_le_getElem_parts_toList C.format idx,
        ⟨fun i ↦ f ⟨idx, i⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (f.injective h)).2⟩, rfl⟩
    · intro γ₁ hγ₁ γ₂ hγ₂ hne
      rcases Finset.mem_image.mp hγ₁ with ⟨idx₁, _, rfl⟩
      rcases Finset.mem_image.mp hγ₂ with ⟨idx₂, _, rfl⟩
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
      rcases Finset.mem_image.mp hv₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_map.mp he₁ with ⟨i₁, _, hi₁⟩
      change (f ⟨idx₁, i₁⟩, f ⟨idx₁, cycleNext i₁⟩) = e₁ at hi₁
      rcases Finset.mem_image.mp hv₂ with ⟨e₂, he₂, hfst⟩
      rcases Finset.mem_map.mp he₂ with ⟨i₂, _, hi₂⟩
      change (f ⟨idx₂, i₂⟩, f ⟨idx₂, cycleNext i₂⟩) = e₂ at hi₂
      have hf12 : f ⟨idx₂, i₂⟩ = f ⟨idx₁, i₁⟩ :=
        (congrArg Prod.fst hi₂).trans (hfst.trans (congrArg Prod.fst hi₁).symm)
      exact congrArg cyc (Sigma.mk.inj_iff.mp (f.injective hf12)).1.symm
    · ext ⟨a, b⟩
      rw [← hf, edges_inducedCycleCover, Finset.mem_biUnion, Finset.mem_map]
      exact ⟨fun ⟨γ, hγ, heγ⟩ ↦ by
          rcases Finset.mem_image.mp hγ with ⟨idx, _, rfl⟩
          rcases Finset.mem_map.mp heγ with ⟨i, _, hi⟩
          exact ⟨⟨idx, i⟩, Finset.mem_univ _, hi⟩,
        fun ⟨⟨idx, i⟩, _, hi⟩ ↦ ⟨cyc idx, Finset.mem_image_of_mem cyc (Finset.mem_univ idx),
          Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩⟩⟩
  · rintro ⟨hcard, 𝒟, hcyc, hdisj, rfl⟩
    have himg_snd : ∀ γ ∈ 𝒟, γ.image Prod.snd = γ.image Prod.fst := by
      intro γ hγ
      rcases hcyc γ hγ with ⟨ℓ, _, v, rfl⟩
      ext u
      simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨i, hi⟩, rfl⟩
        change (v i, v (cycleNext i)) = e at hi
        exact ⟨(v (cycleNext i), v (cycleNext (cycleNext i))), ⟨cycleNext i, rfl⟩,
          (congrArg Prod.snd hi).symm ▸ rfl⟩
      · rintro ⟨e, ⟨i, hi⟩, rfl⟩
        change (v i, v (cycleNext i)) = e at hi
        refine ⟨(v (cycleNext.symm i), v i), ⟨cycleNext.symm i, ?_⟩,
          (congrArg Prod.fst hi).symm ▸ rfl⟩
        change (v (cycleNext.symm i), v (cycleNext (cycleNext.symm i))) =
          (v (cycleNext.symm i), v i)
        rw [Equiv.apply_symm_apply]
    refine ⟨⟨𝒟.biUnion id, hcard, fun u ↦ ?_⟩, rfl⟩
    by_cases hu : ∃ γ ∈ 𝒟, u ∈ γ.image Prod.fst
    · rcases hu with ⟨γ₀, hγ₀, hu₀⟩
      have huniq : ∀ γ ∈ 𝒟, γ ≠ γ₀ →
          (γ.filter (fun e ↦ e.1 = u)) = ∅ ∧ (γ.filter (fun e ↦ e.2 = u)) = ∅ := by
        intro γ hγ hne
        have hnot : u ∉ γ.image Prod.fst := Finset.disjoint_right.mp (hdisj hγ hγ₀ hne) hu₀
        have hnot₂ : u ∉ γ.image Prod.snd := by rwa [himg_snd γ hγ]
        exact ⟨Finset.filter_eq_empty_iff.mpr fun e he heu ↦
            hnot (heu ▸ Finset.mem_image_of_mem Prod.fst he),
          Finset.filter_eq_empty_iff.mpr fun e he heu ↦
            hnot₂ (heu ▸ Finset.mem_image_of_mem Prod.snd he)⟩
      have hf₁ : (𝒟.biUnion id).filter (fun e ↦ e.1 = u) = γ₀.filter (fun e ↦ e.1 = u) :=
        Finset.ext fun e ↦ by
          simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
          refine ⟨fun ⟨⟨γ, hγ, he⟩, heu⟩ ↦ ?_, fun ⟨he, heu⟩ ↦ ⟨⟨γ₀, hγ₀, he⟩, heu⟩⟩
          by_cases h : γ = γ₀
          · exact ⟨h ▸ he, heu⟩
          · exact False.elim (Finset.notMem_empty e
              ((huniq γ hγ h).1 ▸ Finset.mem_filter.mpr ⟨he, heu⟩))
      have hf₂ : (𝒟.biUnion id).filter (fun e ↦ e.2 = u) = γ₀.filter (fun e ↦ e.2 = u) :=
        Finset.ext fun e ↦ by
          simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
          refine ⟨fun ⟨⟨γ, hγ, he⟩, heu⟩ ↦ ?_, fun ⟨he, heu⟩ ↦ ⟨⟨γ₀, hγ₀, he⟩, heu⟩⟩
          by_cases h : γ = γ₀
          · exact ⟨h ▸ he, heu⟩
          · exact False.elim (Finset.notMem_empty e
              ((huniq γ hγ h).2 ▸ Finset.mem_filter.mpr ⟨he, heu⟩))
      rw [hf₁, hf₂]
      rcases hcyc γ₀ hγ₀ with ⟨ℓ, _, v, rfl⟩
      exact deg_cond_map_perm v v.injective cycleNext u
    · push Not at hu
      have hf₁ : (𝒟.biUnion id).filter (fun e ↦ e.1 = u) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he heu ↦ by
          rcases Finset.mem_biUnion.mp he with ⟨γ, hγ, heγ⟩
          exact hu γ hγ (heu ▸ Finset.mem_image_of_mem Prod.fst heγ)
      have hf₂ : (𝒟.biUnion id).filter (fun e ↦ e.2 = u) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he heu ↦ by
          rcases Finset.mem_biUnion.mp he with ⟨γ, hγ, heγ⟩
          exact hu γ hγ (himg_snd γ hγ ▸ heu ▸ Finset.mem_image_of_mem Prod.snd heγ)
      rw [hf₁, hf₂]
      simp

/-! ### Digraph Automorphism Counts and Cycle-Cover Automorphism Formula -/

/-- The number of automorphisms `aut(P)` of a digraph `P`. -/
noncomputable def autCount {V : Type*} (P : Digraph V) : ℕ :=
  Nat.card (Digraph.Iso P P)

/-- Definitional unfolding of `autCount`. -/
theorem autCount_def {V : Type*} (P : Digraph V) :
    autCount P = Nat.card (Digraph.Iso P P) := by
  rfl

/-- Every finite digraph has at least one automorphism (the identity). -/
theorem autCount_pos {V : Type*} [Finite V] (P : Digraph V) : 0 < autCount P := by
  have hfin : Finite (Digraph.Iso P P) :=
    Finite.of_injective (fun φ : Digraph.Iso P P ↦ φ.toEquiv) RelIso.toEquiv_injective
  have hne : Nonempty (Digraph.Iso P P) := ⟨RelIso.refl P.Adj⟩
  exact Nat.card_pos

private def functionalDigraphIsoEquiv {V : Type*} (D : Digraph V) (σ : Equiv.Perm V)
    (hD : ∀ u v : V, D.Adj u v ↔ v = σ u) :
    Digraph.Iso D D ≃ {e : Equiv.Perm V // ∀ u : V, e (σ u) = σ (e u)} where
  toFun φ := ⟨φ.toEquiv, fun u ↦ (hD _ _).mp (φ.map_rel_iff.mpr ((hD _ _).mpr rfl))⟩
  invFun e :=
    { toEquiv := e.1
      map_rel_iff' := by
        intro u v
        rw [hD, hD, ← e.2 u]
        exact e.1.injective.eq_iff }
  left_inv _ := rfl
  right_inv _ := rfl

private def finAddShift {ℓ : ℕ} (hℓ : 0 < ℓ) (k : Fin ℓ) : Equiv.Perm (Fin ℓ) where
  toFun i := ⟨(i.val + k.val) % ℓ, Nat.mod_lt _ hℓ⟩
  invFun i := ⟨(i.val + (ℓ - k.val)) % ℓ, Nat.mod_lt _ hℓ⟩
  left_inv i := by
    apply Fin.ext
    change ((i.val + k.val) % ℓ + (ℓ - k.val)) % ℓ = i.val
    have hsum : i.val + k.val + (ℓ - k.val) = i.val + ℓ := by omega
    rw [Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    change ((i.val + (ℓ - k.val)) % ℓ + k.val) % ℓ = i.val
    have hsum : i.val + (ℓ - k.val) + k.val = i.val + ℓ := by omega
    rw [Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp]
private lemma val_finAddShift {ℓ : ℕ} (hℓ : 0 < ℓ) (k i : Fin ℓ) :
    (finAddShift hℓ k i).val = (i.val + k.val) % ℓ :=
  rfl

/-- For `1 ≤ ℓ`, the canonical directed cycle `cycleDigraph ℓ` has exactly `ℓ` automorphisms. -/
theorem autCount_cycleDigraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : autCount (cycleDigraph ℓ) = ℓ := by
  have hpos : 0 < ℓ := by omega
  rw [autCount_def]
  let z0 : Fin ℓ := ⟨0, hpos⟩
  have hpow : ∀ (m : ℕ) (hm : m < ℓ), ((cycleNext (ℓ := ℓ)) ^ m) z0 = ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), Fin.ext_iff, val_cycleNext,
        Nat.mod_eq_of_lt hm]
  have hcomm_pow : ∀ (e : Equiv.Perm (Fin ℓ)),
      (∀ i, e (cycleNext i) = cycleNext (e i)) →
      ∀ (m : ℕ) (x : Fin ℓ),
        e (((cycleNext (ℓ := ℓ)) ^ m) x) = ((cycleNext (ℓ := ℓ)) ^ m) (e x) := by
    intro e he m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, he, ih, Equiv.Perm.mul_apply]
  have hshift_pow : ∀ (m : ℕ) (k : Fin ℓ),
      (((cycleNext (ℓ := ℓ)) ^ m) k).val = (k.val + m) % ℓ := by
    intro m k
    induction m with
    | zero => simp [Nat.mod_eq_of_lt k.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, val_cycleNext, ih, Nat.mod_add_mod, Nat.add_assoc]
  let equivFin : {e : Equiv.Perm (Fin ℓ) // ∀ i, e (cycleNext i) = cycleNext (e i)} ≃ Fin ℓ :=
    { toFun := fun e ↦ e.1 z0
      invFun := fun k ↦
        ⟨finAddShift hpos k, fun i ↦ by
          apply Fin.ext
          rw [val_finAddShift, val_cycleNext, val_cycleNext, val_finAddShift,
            Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        apply Subtype.ext
        apply Equiv.ext
        rintro ⟨m, hm⟩
        apply Fin.ext
        change (m + (e z0).val) % ℓ = (e ⟨m, hm⟩).val
        rw [← hpow m hm, hcomm_pow e he m z0, hshift_pow, Nat.add_comm]
      right_inv := fun k ↦ by
        apply Fin.ext
        rw [val_finAddShift]
        change (0 + k.val) % ℓ = k.val
        rw [Nat.zero_add, Nat.mod_eq_of_lt k.isLt] }
  have hcard := Nat.card_congr
    ((functionalDigraphIsoEquiv (cycleDigraph ℓ) cycleNext
      fun _ _ ↦ cycleDigraph_adj_iff_eq_cycleNext).trans equivFin)
  rwa [Nat.card_fin] at hcard

/-- Multiplicative grouping of a product over `p.parts.toList` by part multiplicity over
`Finset.Icc 1 k`. -/
theorem prod_parts_toList_eq_prod_Icc {M : Type*} [CommMonoid M] {k : ℕ}
    (p : Nat.Partition k) (g : ℕ → M) :
    (∏ idx : Fin p.parts.toList.length, g (p.parts.toList[idx.val])) =
      ∏ ℓ ∈ Finset.Icc 1 k, g ℓ ^ (p.parts.count ℓ) := by
  have hlist : ∀ L : List ℕ, (∏ idx : Fin L.length, g L[idx.val]) = (L.map g).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      change (∏ idx : Fin (L.length + 1), g (a :: L)[idx.val]) = ((a :: L).map g).prod
      rw [Fin.prod_univ_succ]
      simp [ih]
  rw [hlist, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 k := fun ℓ hℓ ↦ by
    have hm : ℓ ∈ p.parts := Multiset.mem_toFinset.mp hℓ
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
  have hmult : ∀ m : Multiset ℕ, (m.map g).prod = ∏ ℓ ∈ m.toFinset, g ℓ ^ (m.count ℓ) := by
    classical
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih]
      by_cases ha : a ∈ m.toFinset
      · have htf : (a ::ₘ m).toFinset = m.toFinset := by
          ext x
          simp only [Multiset.mem_toFinset, Multiset.mem_cons]
          exact ⟨fun h ↦ h.elim (fun hxa ↦ hxa ▸ Multiset.mem_toFinset.mp ha) id, Or.inr⟩
        rw [htf, ← Finset.mul_prod_erase m.toFinset (fun ℓ ↦ g ℓ ^ ((a ::ₘ m).count ℓ)) ha,
          ← Finset.mul_prod_erase m.toFinset (fun ℓ ↦ g ℓ ^ (m.count ℓ)) ha,
          Multiset.count_cons_self, pow_succ', mul_assoc]
        refine congrArg (g a * ·) (congrArg (g a ^ m.count a * ·)
          (Finset.prod_congr rfl fun ℓ hℓ ↦ ?_))
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hℓ)]
      · have htf : (a ::ₘ m).toFinset = insert a m.toFinset := by simp
        have hcnt0 : m.count a = 0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp ha)
        rw [htf, Finset.prod_insert ha, Multiset.count_cons_self, hcnt0, zero_add, pow_one]
        refine congrArg (g a * ·) (Finset.prod_congr rfl fun ℓ hℓ ↦ ?_)
        have hne : ℓ ≠ a := by rintro rfl; exact ha hℓ
        rw [Multiset.count_cons_of_ne hne]
  rw [hmult p.parts]
  refine Finset.prod_subset hsub fun ℓ _ hnot ↦ ?_
  rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnot), pow_zero]

private lemma card_subtype_getElem_eq_count :
    ∀ (L : List ℕ) (ℓ : ℕ), Fintype.card {idx : Fin L.length // L[idx.val] = ℓ} = L.count ℓ
  | [], _ => by simp
  | a :: L, ℓ => by
    let e : {idx : Fin (a :: L).length // (a :: L)[idx.val] = ℓ} ≃
        {u : Unit // a = ℓ} ⊕ {idx : Fin L.length // L[idx.val] = ℓ} :=
      { toFun := fun ⟨idx, h⟩ ↦
          Fin.cases (fun h0 ↦ Sum.inl ⟨(), h0⟩) (fun j hj ↦ Sum.inr ⟨j, hj⟩) idx h
        invFun := Sum.elim (fun ⟨_, h0⟩ ↦ ⟨0, h0⟩) (fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩)
        left_inv := fun ⟨idx, h⟩ ↦ by cases idx using Fin.cases <;> rfl
        right_inv := by rintro (⟨⟨⟩, h0⟩ | ⟨j, hj⟩) <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_sum, card_subtype_getElem_eq_count L ℓ, List.count_cons]
    by_cases ha : a = ℓ
    · subst ha
      let _ : Unique {u : Unit // a = a} := { default := ⟨(), rfl⟩, uniq := fun ⟨⟨⟩, _⟩ ↦ rfl }
      simp [Fintype.card_unique, Nat.add_comm]
    · let _ : IsEmpty {u : Unit // a = ℓ} := ⟨fun x ↦ ha x.2⟩
      simp [ha]

private lemma cycleCoverNext_pow_apply {k : ℕ} (p : Nat.Partition k) :
    ∀ (m : ℕ) (u : CycleCoverVertex p),
      ((cycleCoverNext p) ^ m) u =
        ⟨u.1, ⟨(u.2.val + m) % p.parts.toList[u.1.val],
          Nat.mod_lt _ (one_le_getElem_parts_toList p u.1)⟩⟩
  | 0, ⟨idx, ⟨i, hi⟩⟩ =>
    Sigma.ext rfl (heq_of_eq (Fin.ext (by
      change i = (i + 0) % p.parts.toList[idx.val]
      rw [Nat.add_zero, Nat.mod_eq_of_lt hi])))
  | m + 1, u => by
    rw [pow_succ', Equiv.Perm.mul_apply, cycleCoverNext_pow_apply p m u, cycleCoverNext_mk]
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    rw [val_cycleNext]
    change ((u.2.val + m) % p.parts.toList[u.1.val] + 1) % p.parts.toList[u.1.val] =
      (u.2.val + (m + 1)) % p.parts.toList[u.1.val]
    rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma comm_cycleCoverNext_pow {k : ℕ} {p : Nat.Partition k}
    (e : Equiv.Perm (CycleCoverVertex p))
    (he : ∀ u, e (cycleCoverNext p u) = cycleCoverNext p (e u)) :
    ∀ (m : ℕ) (u : CycleCoverVertex p),
      e (((cycleCoverNext p) ^ m) u) = ((cycleCoverNext p) ^ m) (e u)
  | 0, _ => rfl
  | m + 1, u => by
    rw [pow_succ', Equiv.Perm.mul_apply, he, comm_cycleCoverNext_pow e he m, Equiv.Perm.mul_apply]

private lemma cycleCoverNext_pow_zero_eq {k : ℕ} (p : Nat.Partition k)
    (idx : Fin p.parts.toList.length) (i : Fin p.parts.toList[idx.val]) :
    ((cycleCoverNext p) ^ i.val) ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩ = ⟨idx, i⟩ := by
  rw [cycleCoverNext_pow_apply]
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  change (0 + i.val) % p.parts.toList[idx.val] = i.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]

private lemma fst_eq_of_comm_cycleCoverNext {k : ℕ} {p : Nat.Partition k}
    (e : Equiv.Perm (CycleCoverVertex p))
    (he : ∀ u, e (cycleCoverNext p u) = cycleCoverNext p (e u))
    (idx : Fin p.parts.toList.length) (i : Fin p.parts.toList[idx.val]) :
    (e ⟨idx, i⟩).1 = (e ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).1 := by
  rw [← cycleCoverNext_pow_zero_eq p idx i, comm_cycleCoverNext_pow e he, cycleCoverNext_pow_apply]

private lemma partLen_le_of_comm_cycleCoverNext {k : ℕ} {p : Nat.Partition k}
    (e : Equiv.Perm (CycleCoverVertex p))
    (he : ∀ u, e (cycleCoverNext p u) = cycleCoverNext p (e u))
    (idx : Fin p.parts.toList.length) :
    p.parts.toList[(e ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).1.val] ≤
      p.parts.toList[idx.val] := by
  have he' : ∀ u, e.symm (cycleCoverNext p u) = cycleCoverNext p (e.symm u) :=
    fun u ↦ e.injective (by simp [he])
  set v₀ := e ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩
  have hj_all : ∀ r : Fin p.parts.toList[v₀.1.val], (e.symm ⟨v₀.1, r⟩).1 = idx := fun r ↦
    (fst_eq_of_comm_cycleCoverNext e.symm he' v₀.1 r).trans
      ((fst_eq_of_comm_cycleCoverNext e.symm he' v₀.1 v₀.2).symm.trans
        (congrArg Sigma.fst (e.symm_apply_apply _)))
  let φ : Fin p.parts.toList[v₀.1.val] → Fin p.parts.toList[idx.val] := fun r ↦
    ⟨(e.symm ⟨v₀.1, r⟩).2.val, lt_of_lt_of_eq (e.symm ⟨v₀.1, r⟩).2.isLt
      (congrArg (fun t : Fin p.parts.toList.length ↦ p.parts.toList[t.val]) (hj_all r))⟩
  have hinj : Function.Injective φ := fun r₁ r₂ hEq ↦ by
    have hfst : (e.symm ⟨v₀.1, r₁⟩).1 = (e.symm ⟨v₀.1, r₂⟩).1 :=
      (hj_all r₁).trans (hj_all r₂).symm
    have hsig : e.symm ⟨v₀.1, r₁⟩ = e.symm ⟨v₀.1, r₂⟩ :=
      Sigma.ext hfst ((Fin.heq_ext_iff (congrArg
        (fun t : Fin p.parts.toList.length ↦ p.parts.toList[t.val]) hfst)).mpr
          (congrArg Fin.val hEq))
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.symm.injective hsig)).2
  have hle := Fintype.card_le_of_injective φ hinj
  rwa [Fintype.card_fin, Fintype.card_fin] at hle

private noncomputable abbrev mkBasePerm {k : ℕ} (p : Nat.Partition k)
    (e : {e : Equiv.Perm (CycleCoverVertex p) //
      ∀ u, e (cycleCoverNext p u) = cycleCoverNext p (e u)}) :
    {π : Equiv.Perm (Fin p.parts.toList.length) //
      ∀ idx : Fin p.parts.toList.length,
        p.parts.toList[(π idx).val] = p.parts.toList[idx.val]} :=
  have he' : ∀ u, e.1.symm (cycleCoverNext p u) = cycleCoverNext p (e.1.symm u) :=
    fun u ↦ e.1.injective (by simp [e.2])
  ⟨{ toFun := fun idx ↦ (e.1 ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).1
     invFun := fun idx ↦ (e.1.symm ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).1
     left_inv := fun idx ↦ by
       set v := e.1 ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩
       exact (fst_eq_of_comm_cycleCoverNext e.1.symm he' v.1 v.2).symm.trans
         (congrArg Sigma.fst (e.1.symm_apply_apply _))
     right_inv := fun idx ↦ by
       set u := e.1.symm ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩
       exact (fst_eq_of_comm_cycleCoverNext e.1 e.2 u.1 u.2).symm.trans
         (congrArg Sigma.fst (e.1.apply_symm_apply _)) },
   fun idx ↦ by
     have h1 := partLen_le_of_comm_cycleCoverNext e.1 e.2 idx
     set j := (e.1 ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).1
     have hj_inv : (e.1.symm ⟨j, ⟨0, one_le_getElem_parts_toList p j⟩⟩).1 = idx :=
       (fst_eq_of_comm_cycleCoverNext e.1.symm he' j ⟨0, one_le_getElem_parts_toList p j⟩).trans
         ((fst_eq_of_comm_cycleCoverNext e.1.symm he' j
           (e.1 ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).2).symm.trans
             (congrArg Sigma.fst (e.1.symm_apply_apply _)))
     have h2 := partLen_le_of_comm_cycleCoverNext e.1.symm he' j
     exact le_antisymm h1 (le_of_eq_of_le
       (congrArg (fun t : Fin p.parts.toList.length ↦ p.parts.toList[t.val]) hj_inv.symm) h2)⟩

private noncomputable def cycleCoverAutDecompEquiv {k : ℕ} (p : Nat.Partition k) :
    {e : Equiv.Perm (CycleCoverVertex p) //
      ∀ u, e (cycleCoverNext p u) = cycleCoverNext p (e u)} ≃
    {π : Equiv.Perm (Fin p.parts.toList.length) //
      ∀ idx : Fin p.parts.toList.length,
        p.parts.toList[(π idx).val] = p.parts.toList[idx.val]} ×
      (∀ idx : Fin p.parts.toList.length, Fin p.parts.toList[idx.val]) where
  toFun e :=
    (mkBasePerm p e,
      fun idx ↦ Fin.cast ((mkBasePerm p e).2 idx)
        (e.1 ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).2)
  invFun := fun ⟨⟨π, hπ⟩, s⟩ ↦
    ⟨Equiv.sigmaCongr π (fun idx ↦
        (finAddShift (one_le_getElem_parts_toList p idx) (s idx)).trans (finCongr (hπ idx).symm)),
      fun ⟨idx, i⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change (finAddShift (one_le_getElem_parts_toList p idx) (s idx) (cycleNext i)).val =
          (cycleNext (Fin.cast (hπ idx).symm
            (finAddShift (one_le_getElem_parts_toList p idx) (s idx) i))).val
        rw [val_finAddShift, val_cycleNext, val_cycleNext, Fin.val_cast, val_finAddShift,
          hπ idx, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]⟩
  left_inv e := by
    apply Subtype.ext; apply Equiv.ext; rintro ⟨idx, i⟩
    have hfst_eq : (mkBasePerm p e).1 idx = (e.1 ⟨idx, i⟩).1 :=
      (fst_eq_of_comm_cycleCoverNext e.1 e.2 idx i).symm
    refine Sigma.ext hfst_eq ((Fin.heq_ext_iff (congrArg
      (fun t : Fin p.parts.toList.length ↦ p.parts.toList[t.val]) hfst_eq)).mpr ?_)
    let v₀ := e.1 ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩
    have heval : (e.1 ⟨idx, i⟩).2.val = (v₀.2.val + i.val) % p.parts.toList[v₀.1.val] := by
      conv_lhs => rw [← cycleCoverNext_pow_zero_eq p idx i, comm_cycleCoverNext_pow e.1 e.2,
        cycleCoverNext_pow_apply]
    have hlen : p.parts.toList[v₀.1.val] = p.parts.toList[idx.val] := (mkBasePerm p e).2 idx
    change (Fin.cast ((mkBasePerm p e).2 idx).symm
      (finAddShift (one_le_getElem_parts_toList p idx)
        (Fin.cast ((mkBasePerm p e).2 idx)
          (e.1 ⟨idx, ⟨0, one_le_getElem_parts_toList p idx⟩⟩).2) i)).val = (e.1 ⟨idx, i⟩).2.val
    rw [Fin.val_cast, val_finAddShift, Fin.val_cast, heval]
    change (i.val + v₀.2.val) % p.parts.toList[idx.val] =
      (v₀.2.val + i.val) % p.parts.toList[v₀.1.val]
    rw [Nat.add_comm i.val]
    exact congrArg ((v₀.2.val + i.val) % ·) hlen.symm
  right_inv := fun ⟨⟨π, hπ⟩, s⟩ ↦ by
    refine Prod.ext (Subtype.ext (Equiv.ext fun _ ↦ rfl)) (funext fun idx ↦ Fin.ext ?_)
    change (0 + (s idx).val) % p.parts.toList[idx.val] = (s idx).val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (s idx).isLt]

private noncomputable def permPartsFiberEquiv {k : ℕ} (p : Nat.Partition k) :
    {π : Equiv.Perm (Fin p.parts.toList.length) //
      ∀ idx : Fin p.parts.toList.length,
        p.parts.toList[(π idx).val] = p.parts.toList[idx.val]} ≃
      ∀ ℓ : Finset.Icc 1 k,
        Equiv.Perm {idx : Fin p.parts.toList.length // p.parts.toList[idx.val] = ℓ.1} := by
  classical
  have hmemIcc : ∀ idx : Fin p.parts.toList.length, p.parts.toList[idx.val] ∈ Finset.Icc 1 k :=
    fun idx ↦ Finset.mem_Icc.mpr ⟨one_le_getElem_parts_toList p idx, getElem_parts_toList_le p idx⟩
  exact
    { toFun := fun ⟨π, hπ⟩ ℓ ↦ π.subtypePerm fun idx ↦ by rw [hπ idx]
      invFun := fun g ↦
        have hcast_symm : ∀ (m : Finset.Icc 1 k) (y : Fin p.parts.toList.length)
            (hy : p.parts.toList[y.val] = m.1),
            ((g ⟨p.parts.toList[y.val], hmemIcc y⟩).symm ⟨y, rfl⟩).1 = ((g m).symm ⟨y, hy⟩).1 :=
          fun ⟨_, _⟩ _ hy ↦ by dsimp at hy; subst hy; rfl
        have hcast_app : ∀ (m : Finset.Icc 1 k) (y : Fin p.parts.toList.length)
            (hy : p.parts.toList[y.val] = m.1),
            (g ⟨p.parts.toList[y.val], hmemIcc y⟩ ⟨y, rfl⟩).1 = (g m ⟨y, hy⟩).1 :=
          fun ⟨_, _⟩ _ hy ↦ by dsimp at hy; subst hy; rfl
        ⟨{ toFun := fun idx ↦ (g ⟨p.parts.toList[idx.val], hmemIcc idx⟩ ⟨idx, rfl⟩).1
           invFun := fun idx ↦ ((g ⟨p.parts.toList[idx.val], hmemIcc idx⟩).symm ⟨idx, rfl⟩).1
           left_inv := fun idx ↦
             (hcast_symm _ _ (g ⟨p.parts.toList[idx.val], hmemIcc idx⟩ ⟨idx, rfl⟩).2).trans
               (congrArg Subtype.val
                 ((g ⟨p.parts.toList[idx.val], hmemIcc idx⟩).symm_apply_apply _))
           right_inv := fun idx ↦
             (hcast_app _ _ ((g ⟨p.parts.toList[idx.val], hmemIcc idx⟩).symm ⟨idx, rfl⟩).2).trans
               (congrArg Subtype.val
                 ((g ⟨p.parts.toList[idx.val], hmemIcc idx⟩).apply_symm_apply _)) },
         fun idx ↦ (g ⟨p.parts.toList[idx.val], hmemIcc idx⟩ ⟨idx, rfl⟩).2⟩
      left_inv := fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun g ↦ by
        funext ⟨ℓv, hℓv⟩; apply Equiv.ext; rintro ⟨idx, hidx⟩; dsimp at hidx; subst hidx; rfl }

/-- Closed-form automorphism count for the canonical cycle-cover digraph `cycleCoverDigraph p`:
`aut(C_p) = ∏_{ℓ=1}^k s_ℓ(p)! · ℓ^{s_ℓ(p)}`. -/
theorem autCount_cycleCoverDigraph {k : ℕ} (p : Nat.Partition k) :
    autCount (cycleCoverDigraph p) =
      ∏ ℓ ∈ Finset.Icc 1 k, (p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) := by
  classical
  rw [autCount_def, Nat.card_congr
    ((functionalDigraphIsoEquiv (cycleCoverDigraph p) (cycleCoverNext p) fun _ _ ↦ Iff.rfl).trans
      ((cycleCoverAutDecompEquiv p).trans
        (Equiv.prodCongr (permPartsFiberEquiv p) (Equiv.refl _)))),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin, card_subtype_getElem_eq_count]
  have hprod₁ :
      (∏ ℓ : Finset.Icc 1 k, (p.parts.toList.count ℓ.1).factorial) =
        ∏ ℓ ∈ Finset.Icc 1 k, (p.parts.count ℓ).factorial := by
    rw [Finset.prod_coe_sort (Finset.Icc 1 k) (fun ℓ ↦ (p.parts.toList.count ℓ).factorial)]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← Multiset.coe_count, Multiset.coe_toList]
  rw [hprod₁, prod_parts_toList_eq_prod_Icc p (fun ℓ ↦ ℓ), ← Finset.prod_mul_distrib]

/-- Closed-form automorphism count for `cycleCoverDigraph p` indexed up to `n` when `k ≤ n`. -/
theorem autCount_cycleCoverDigraph_of_le {k n : ℕ} (hkn : k ≤ n) (p : Nat.Partition k) :
    autCount (cycleCoverDigraph p) =
      ∏ ℓ ∈ Finset.Icc 1 n, (p.parts.count ℓ).factorial * ℓ ^ (p.parts.count ℓ) := by
  rw [autCount_cycleCoverDigraph]
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hkn) fun ℓ hℓn hℓk ↦ ?_
  have hgt : k < ℓ := by
    rcases Finset.mem_Icc.mp hℓn with ⟨h1, _⟩
    by_contra hle
    exact hℓk (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
  have hnot : ℓ ∉ p.parts := fun hm ↦ by have := Nat.Partition.le_of_mem_parts hm; omega
  rw [Multiset.count_eq_zero_of_notMem hnot]
  simp

private noncomputable def fiberInvPair {n k : ℕ} (p : Nat.Partition k)
    (C : PartialCycleCover n k) (f₀ : CycleCoverVertex p ↪ Fin n)
    (hf₀ : inducedCycleCover p f₀ = C)
    (x : {f : CycleCoverVertex p ↪ Fin n //
      f ∈ Finset.univ.filter (fun f ↦ inducedCycleCover p f = C)}) :
    {φ : Digraph.Iso (cycleCoverDigraph p) (cycleCoverDigraph p) //
      ∀ u, f₀ (φ u) = x.1 u} := by
  classical
  rcases x with ⟨f, hf⟩
  have hCf : inducedCycleCover p f = C := (Finset.mem_filter.mp hf).2
  have hVf : Finset.univ.map f = Finset.univ.map f₀ := by
    rw [← vertices_inducedCycleCover, hCf, ← hf₀, vertices_inducedCycleCover]
  have hex₁ : ∀ u, ∃! w, f₀ w = f u := fun u ↦ by
    rcases Finset.mem_map.mp (hVf ▸ Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩) with
      ⟨w, _, hw⟩
    exact ⟨w, hw, fun w' hw' ↦ f₀.injective (hw'.trans hw.symm)⟩
  have hex₂ : ∀ w, ∃! u, f u = f₀ w := fun w ↦ by
    rcases Finset.mem_map.mp (hVf.symm ▸ Finset.mem_map.mpr ⟨w, Finset.mem_univ w, rfl⟩) with
      ⟨u, _, hu⟩
    exact ⟨u, hu, fun u' hu' ↦ f.injective (hu'.trans hu.symm)⟩
  let e : Equiv.Perm (CycleCoverVertex p) :=
    { toFun := fun u ↦ Fintype.choose (fun w ↦ f₀ w = f u) (hex₁ u)
      invFun := fun w ↦ Fintype.choose (fun u ↦ f u = f₀ w) (hex₂ w)
      left_inv := fun u ↦ f.injective
        ((Fintype.choose_spec (fun u' ↦ f u' = f₀ _) (hex₂ _)).trans
          (Fintype.choose_spec (fun w ↦ f₀ w = f u) (hex₁ u)))
      right_inv := fun w ↦ f₀.injective
        ((Fintype.choose_spec (fun w' ↦ f₀ w' = f _) (hex₁ _)).trans
          (Fintype.choose_spec (fun u ↦ f u = f₀ w) (hex₂ w))) }
  have hf₀e : ∀ u, f₀ (e u) = f u :=
    fun u ↦ Fintype.choose_spec (fun w ↦ f₀ w = f u) (hex₁ u)
  have hcomm : ∀ u, e (cycleCoverNext p u) = cycleCoverNext p (e u) := fun u ↦ by
    have hmem : (f u, f (cycleCoverNext p u)) ∈ (inducedCycleCover p f₀).edges := by
      rw [hf₀, ← hCf, edges_inducedCycleCover]
      exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
    rw [edges_inducedCycleCover] at hmem
    rcases Finset.mem_map.mp hmem with ⟨w, _, hw⟩
    change (f₀ w, f₀ (cycleCoverNext p w)) = (f u, f (cycleCoverNext p u)) at hw
    have hwe : w = e u := f₀.injective ((congrArg Prod.fst hw).trans (hf₀e u).symm)
    exact f₀.injective ((hf₀e _).trans ((congrArg Prod.snd hw).symm.trans (by rw [hwe])))
  exact ⟨{ toEquiv := e
           map_rel_iff' := by
             intro u v
             rw [cycleCoverDigraph_adj_iff, cycleCoverDigraph_adj_iff, ← hcomm u]
             exact e.injective.eq_iff }, hf₀e⟩

/-- For any `k`-partial cycle cover `C` on `Fin n` of format `p`, the number of injective vertex
maps `f : CycleCoverVertex p ↪ Fin n` inducing `C` equals `autCount (cycleCoverDigraph p)`. -/
theorem card_fiber_inducedCycleCover {n k : ℕ} (p : Nat.Partition k)
    (C : PartialCycleCover n k) (hC : C.format = p) :
    (Finset.univ.filter (fun f : CycleCoverVertex p ↪ Fin n ↦ inducedCycleCover p f = C)).card =
      autCount (cycleCoverDigraph p) := by
  obtain ⟨f₀, hf₀⟩ := exists_embedding_inducedCycleCover_eq p C hC
  let fiberEquiv :
      Digraph.Iso (cycleCoverDigraph p) (cycleCoverDigraph p) ≃
        {f : CycleCoverVertex p ↪ Fin n //
          f ∈ Finset.univ.filter (fun f ↦ inducedCycleCover p f = C)} :=
    { toFun := fun φ ↦
        ⟨φ.toEquiv.toEmbedding.trans f₀, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, PartialCycleCover.ext ?_⟩
          rw [← hf₀, edges_inducedCycleCover, edges_inducedCycleCover]
          have hcomm : ∀ u, φ (cycleCoverNext p u) = cycleCoverNext p (φ u) :=
            fun u ↦ φ.map_rel_iff.mpr rfl
          ext ⟨a, b⟩
          rw [Finset.mem_map, Finset.mem_map]
          constructor
          · rintro ⟨u, _, h⟩
            change (f₀ (φ u), f₀ (φ (cycleCoverNext p u))) = (a, b) at h
            refine ⟨φ u, Finset.mem_univ _, ?_⟩
            change (f₀ (φ u), f₀ (cycleCoverNext p (φ u))) = (a, b)
            rwa [← hcomm u]
          · rintro ⟨w, _, h⟩
            change (f₀ w, f₀ (cycleCoverNext p w)) = (a, b) at h
            refine ⟨φ.symm w, Finset.mem_univ _, ?_⟩
            change (f₀ (φ (φ.symm w)), f₀ (φ (cycleCoverNext p (φ.symm w)))) = (a, b)
            rwa [hcomm, RelIso.apply_symm_apply]⟩
      invFun := fun x ↦ (fiberInvPair p C f₀ hf₀ x).1
      left_inv := fun φ ↦ RelIso.ext fun u ↦ f₀.injective ((fiberInvPair p C f₀ hf₀ _).2 u)
      right_inv := fun x ↦
        Subtype.ext (Function.Embedding.ext fun u ↦ (fiberInvPair p C f₀ hf₀ x).2 u) }
  rw [autCount_def, Nat.card_congr fiberEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]

end Papers.arxiv_2204_10718
