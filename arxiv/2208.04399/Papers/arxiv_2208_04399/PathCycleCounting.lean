module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2208_04399.ExpanderMixing
public import Papers.arxiv_2208_04399.PaleyColored

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum.Prime

/-!
# Second Cycle Counting Lemma and Distribution of Paths

This module formalizes labeled pinned walks `pinnedWalkCount` (`p_k(x, y)`), labeled walks
`walkCount` (`P_k(U)`), and labeled (possibly degenerate) closed walks `closedWalkCount`
(`C_m(U)`) in finite simple graphs, bridges them to `SimpleGraph.Walk`, establishes single-edge
and double-edge convolution decompositions, and proves the second cycle counting lemma, its
closed-walk recurrence corollary, and the
quantitative and asymptotic path-distribution bounds.

## Main declarations

* `Papers.arxiv_2208_04399.pinnedWalkCount`, `walkCount`, `closedWalkCount`,
  `walkLengthEquivTuple`, `walkLengthEquivTuple_coe_apply`,
  `walkLengthEquivTuple_symm_coe_getVert`, `walkCount_eq_ncard_walk`,
  `closedWalkCount_eq_ncard_walk`:
  canonical labeled walk and closed-walk counts and `SimpleGraph.Walk` bijections.
* `Papers.arxiv_2208_04399.pinnedWalkCount_add`, `pinnedWalkCount_add_of_mem`,
  `closedWalkCount_eq_sum_pinnedWalkCount`, `closedWalkCount_two_mul_add_one_eq_sum`,
  `closedWalkCount_two_mul_eq_sum`, `closedWalkCount_two_mul_eq_sum_two_edges`,
  `closedWalkCount_two_mul_add_one_eq_sum_two_edges`, `sum_sq_sum_pinnedWalkCount`,
  `sum_sq_pinnedWalkCount`, `sum_mul_sum_pinnedWalkCount`:
  structural, convolution, and `L²` norm identities for walks and closed walks.
* `Papers.arxiv_2208_04399.IsNdlGraph.abs_closedWalkCount_odd_sub_sum_pinnedWalkCount_le`,
  `IsNdlGraph.abs_closedWalkCount_even_sub_sum_pinnedWalkCount_le`,
  `IsNdlGraph.abs_closedWalkCount_odd_sub_walkCount_le`,
  `IsNdlGraph.abs_closedWalkCount_even_sub_walkCount_le`:
  second counting lemma and closed-walk recurrence corollary.
* `Papers.arxiv_2208_04399.IsNdlGraph.abs_walkCount_odd_sub_le`,
  `IsNdlGraph.abs_walkCount_even_sub_le`, `exists_const_abs_walkCount_sub_le`,
  `walkCount_sub_isBigO`, `walkCount_sub_isBigO_of_isLittleO`,
  `walkCount_univ_of_isRegularOfDegree`, `walkCount_erase_one_of_isRegularOfDegree`,
  `card_galoisField_mod_four_eq_one`, `paleyGraph_zmod_five_walkCount_univ_witness`,
  `paleyGraph_galoisField_five_walkCount_not_isTheta`,
  `paleyGraph_galoisField_five_walkCount_erase_zero_witness`:
  path recurrences (`\eqref{eq:odd}`, `\eqref{even}`), quantitative and asymptotic path
  distribution, asymptotic `=Θ[Filter.atTop]` counterexample on
  `paleyGraph (GaloisField 5 (i + 2))`, and proper-subset asymptotic non-vacuity witness.

## Source correspondence

* `main.tex`:
  * Lines 153, 555, 589: `pinnedWalkCount`, `walkCount`, `closedWalkCount`,
    `walkLengthEquivTuple`, `walkCount_eq_ncard_walk`, `closedWalkCount_eq_ncard_walk`.
  *  (lines 554–572): `closedWalkCount_two_mul_add_one_eq_sum`,
    `closedWalkCount_two_mul_eq_sum`,
    `IsNdlGraph.abs_closedWalkCount_odd_sub_sum_pinnedWalkCount_le`,
    `IsNdlGraph.abs_closedWalkCount_even_sub_sum_pinnedWalkCount_le`.
  * Lines 573–585: `sum_sq_sum_pinnedWalkCount`,
    `sum_sq_pinnedWalkCount`, `sum_mul_sum_pinnedWalkCount`,
    `IsNdlGraph.abs_closedWalkCount_odd_sub_walkCount_le`,
    `IsNdlGraph.abs_closedWalkCount_even_sub_walkCount_le`.
  *  (lines 588–655, `\eqref{eq:odd}`, `\eqref{even}`):
    `IsNdlGraph.abs_walkCount_odd_sub_le`, `IsNdlGraph.abs_walkCount_even_sub_le`,
    `exists_const_abs_walkCount_sub_le`, `walkCount_sub_isBigO`,
    `walkCount_sub_isBigO_of_isLittleO`, `walkCount_univ_of_isRegularOfDegree`,
    `walkCount_erase_one_of_isRegularOfDegree`, `paleyGraph_zmod_five_walkCount_univ_witness`,
    `paleyGraph_galoisField_five_walkCount_not_isTheta`,
    `paleyGraph_galoisField_five_walkCount_erase_zero_witness`.
  * Lines 680, 712–716, 779: `closedWalkCount_two_mul_eq_sum_two_edges`,
    `closedWalkCount_two_mul_add_one_eq_sum_two_edges`.

## Formalization Notes

On line 590 of `main.tex` (`arXiv:2208.04399`),
writes `P_k(U) = [1 + \Theta(\lambda n / (d |U|))] |U|^{k+1} d^k / n^k` as shorthand for the
two-sided upper and lower error bound `[1 \pm O(\lambda n / (d |U|))] |U|^{k+1} d^k / n^k`
derived in the proof on lines 650–653. Along `G_i = paleyGraph (GaloisField 5 (i + 2))` with
`U_i = Finset.univ` (`paleyGraph_galoisField_five_walkCount_not_isTheta`), all hypotheses of
 hold (including `(\lambda_i n_i / d_i) =o[Filter.atTop] #U_i`), while
`walkCount_univ_of_isRegularOfDegree` gives `P_k(V_i) = n_i d_i^k = |V_i|^{k+1} d_i^k / n_i^k`
with zero discrepancy, refuting `=Θ[Filter.atTop]` for every `k : ℕ`.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph FiniteField Asymptotics
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Canonical Labeled Walk Counts and `SimpleGraph.Walk` Bridges -/

section WalkDefsAndBridges

/-- Number `p_k(x, y)` of labeled walks of length `k` in `G` from `x` to `y` whose strictly
internal vertices (`0 < i < k`) belong to `U`. -/
noncomputable def pinnedWalkCount {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) (x y : V) : ℕ := by
  classical
  exact #((Finset.univ : Finset (Fin (k + 1) → V)).filter fun u ↦
    u 0 = x ∧ u (Fin.last k) = y ∧
      (∀ i : Fin (k + 1), 0 < (i : ℕ) → (i : ℕ) < k → u i ∈ U) ∧
      ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ))

/-- Definitional expansion of `pinnedWalkCount` under decidability instances. -/
theorem pinnedWalkCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (x y : V) :
    pinnedWalkCount G U k x y =
      #((Finset.univ : Finset (Fin (k + 1) → V)).filter fun u ↦
        u 0 = x ∧ u (Fin.last k) = y ∧
          (∀ i : Fin (k + 1), 0 < (i : ℕ) → (i : ℕ) < k → u i ∈ U) ∧
          ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) := by
  unfold pinnedWalkCount; congr 1; ext u; simp

/-- Number `P_k(U)` of labeled walks of length `k` in `G` with all `k + 1` vertices in `U`. -/
noncomputable def walkCount {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) : ℕ := by
  classical
  exact #((Finset.univ : Finset (Fin (k + 1) → V)).filter fun u ↦
    (∀ i : Fin (k + 1), u i ∈ U) ∧ ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ))

/-- Definitional expansion of `walkCount` under decidability instances. -/
theorem walkCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (k : ℕ) :
    walkCount G U k =
      #((Finset.univ : Finset (Fin (k + 1) → V)).filter fun u ↦
        (∀ i : Fin (k + 1), u i ∈ U) ∧ ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) := by
  unfold walkCount; congr 1; ext u; simp

/-- Number `C_m(U)` of labeled (possibly degenerate) closed walks of length `m` in `G` with all
vertices in `U` (with convention `C_0(U) = #U`). -/
noncomputable def closedWalkCount {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (m : ℕ) : ℕ := by
  classical
  exact if hm : m = 0 then #U else
    #((Finset.univ : Finset (Fin m → V)).filter fun v ↦
      (∀ i : Fin m, v i ∈ U) ∧
      ∀ i : Fin m, G.Adj (v i) (v ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩))

/-- Definitional expansion of `closedWalkCount` under decidability instances. -/
theorem closedWalkCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (m : ℕ) :
    closedWalkCount G U m =
      if hm : m = 0 then #U else
        #((Finset.univ : Finset (Fin m → V)).filter fun v ↦
          (∀ i : Fin m, v i ∈ U) ∧
          ∀ i : Fin m,
            G.Adj (v i) (v ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩)) := by
  unfold closedWalkCount; split_ifs <;> [rfl; (congr 1; ext v; simp)]

private lemma walk_ext_getVert {V : Type*} {G : SimpleGraph V} {x y : V}
    {w₁ w₂ : G.Walk x y} (hlen : w₁.length = w₂.length)
    (hvert : ∀ i ≤ w₁.length, w₁.getVert i = w₂.getVert i) : w₁ = w₂ := by
  induction w₁ with
  | nil => cases w₂ <;> [rfl; simp at hlen]
  | @cons _ v _ _ _ ih =>
    cases w₂ with
    | nil => simp at hlen
    | @cons _ v' _ _ _ =>
      obtain rfl : v = v' := by simpa using hvert 1 (Nat.succ_le_succ (Nat.zero_le _))
      exact congrArg _ <| ih (Nat.succ.inj hlen) fun i hi ↦ by
        simpa using hvert (i + 1) (Nat.succ_le_succ hi)

private def walkOfTuple {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (u : Fin (k + 1) → V),
      (∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) → G.Walk (u 0) (u (Fin.last k))
  | 0, _, _ => Walk.nil
  | _ + 1, u, hadj => Walk.cons (hadj 0) (walkOfTuple (fun j ↦ u j.succ) fun j ↦ hadj j.succ)

private lemma walkOfTuple_length {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (u : Fin (k + 1) → V) (hadj : ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)),
      (walkOfTuple u hadj).length = k
  | 0, _, _ => rfl
  | _ + 1, u, _ => congrArg (· + 1) (walkOfTuple_length (fun j ↦ u j.succ) _)

private lemma walkOfTuple_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} (u : Fin (k + 1) → V) (hadj : ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ))
      (i : Fin (k + 1)), (walkOfTuple u hadj).getVert i = u i
  | 0, _, _, i => by rw [Fin.eq_zero i]; rfl
  | _ + 1, u, _, i => Fin.cases rfl (fun j ↦ walkOfTuple_getVert (fun r ↦ u r.succ) _ j) i

private lemma walk_copy_length {V : Type*} {G : SimpleGraph V} {x y x' y' : V}
    (p : G.Walk x y) (hx : x = x') (hy : y = y') : (p.copy hx hy).length = p.length := by
  subst hx hy; rfl

private lemma walk_copy_getVert {V : Type*} {G : SimpleGraph V} {x y x' y' : V}
    (p : G.Walk x y) (hx : x = x') (hy : y = y') (i : ℕ) :
    (p.copy hx hy).getVert i = p.getVert i := by
  subst hx hy; rfl

/-- Canonical equivalence between length-`k` `SimpleGraph.Walk`s from `x` to `y` in `G` and
`(k + 1)`-tuples of vertices from `x` to `y` with adjacent consecutive entries. -/
def walkLengthEquivTuple {V : Type*} (G : SimpleGraph V) (k : ℕ) (x y : V) :
    {w : G.Walk x y // w.length = k} ≃
      {u : Fin (k + 1) → V //
        u 0 = x ∧ u (Fin.last k) = y ∧ ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)} where
  toFun w := ⟨fun i ↦ w.1.getVert i, w.1.getVert_zero, by simpa [w.2] using w.1.getVert_length,
    fun i ↦ by simpa using w.1.adj_getVert_succ (by have := w.2; omega)⟩
  invFun u := ⟨(walkOfTuple u.1 u.2.2.2).copy u.2.1 u.2.2.1,
    (walk_copy_length _ _ _).trans (walkOfTuple_length _ _)⟩
  left_inv w := Subtype.ext <| walk_ext_getVert
    ((walk_copy_length _ _ _).trans ((walkOfTuple_length _ _).trans w.2.symm)) fun i hi ↦ by
      rw [walk_copy_length, walkOfTuple_length] at hi
      exact (walk_copy_getVert _ _ _ i).trans (walkOfTuple_getVert _ _ ⟨i, Nat.lt_succ_of_le hi⟩)
  right_inv u := Subtype.ext <| funext fun i ↦
    (walk_copy_getVert _ _ _ i).trans (walkOfTuple_getVert u.1 u.2.2.2 i)

/-- Forward evaluation of `walkLengthEquivTuple` extracts `SimpleGraph.Walk.getVert`. -/
@[simp]
theorem walkLengthEquivTuple_coe_apply {V : Type*} (G : SimpleGraph V) (k : ℕ) (x y : V)
    (w : {w : G.Walk x y // w.length = k}) (i : Fin (k + 1)) :
    (walkLengthEquivTuple G k x y w : Fin (k + 1) → V) i = w.1.getVert i := by rfl

/-- Inverse evaluation of `walkLengthEquivTuple` recovers the vertex tuple via `getVert`. -/
@[simp]
theorem walkLengthEquivTuple_symm_coe_getVert {V : Type*} (G : SimpleGraph V) (k : ℕ) (x y : V)
    (u : {u : Fin (k + 1) → V //
      u 0 = x ∧ u (Fin.last k) = y ∧ ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)})
    (i : Fin (k + 1)) :
    ((walkLengthEquivTuple G k x y).symm u).1.getVert i = u.1 i :=
  (walk_copy_getVert _ _ _ i).trans (walkOfTuple_getVert u.1 u.2.2.2 i)

private lemma forall_mem_support_iff_getVert {V : Type*} {G : SimpleGraph V} {x y : V}
    {w : G.Walk x y} {k : ℕ} (hw : w.length = k) (U : Finset V) :
    (∀ v ∈ w.support, v ∈ U) ↔ ∀ i : Fin (k + 1), w.getVert i ∈ U := by
  refine ⟨fun h i ↦ h _ (w.getVert_mem_support i), fun h v hv ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [w.support_getElem_eq_getVert hi]
  exact h ⟨i, by simpa [w.length_support, hw] using hi⟩

/-- `walkCount G U k` equals the cardinality (`Set.ncard`) of the set of all length-`k`
`SimpleGraph.Walk`s in `G` whose support is contained in `U`. -/
theorem walkCount_eq_ncard_walk {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (k : ℕ) :
    walkCount G U k =
      {p : Σ x y : V, G.Walk x y | p.2.2.length = k ∧ ∀ v ∈ p.2.2.support, v ∈ U}.ncard := by
  classical
  rw [walkCount_def, ← Set.ncard_coe_finset]; symm
  refine Set.ncard_congr (fun p _ ↦ fun i : Fin (k + 1) ↦ p.2.2.getVert i) ?_ ?_ ?_
  · rintro ⟨x, y, w⟩ ⟨hw_len, hw_supp⟩
    dsimp only at hw_len hw_supp
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨(forall_mem_support_iff_getVert hw_len U).mp hw_supp,
      fun i ↦ by simpa using w.adj_getVert_succ (by omega)⟩
  · rintro ⟨x₁, y₁, w₁⟩ ⟨x₂, y₂, w₂⟩ ⟨hl₁, _⟩ ⟨hl₂, _⟩ hfun
    dsimp only at hl₁ hl₂ hfun
    obtain rfl : x₁ = x₂ := by simpa using congrFun hfun 0
    have hlast : w₁.getVert k = w₂.getVert k := congrFun hfun (Fin.last k)
    rw [← hl₁, w₁.getVert_length, hl₁, ← hl₂, w₂.getVert_length] at hlast
    subst hlast; congr 2
    exact walk_ext_getVert (hl₁.trans hl₂.symm) fun i hi ↦
      congrFun hfun ⟨i, Nat.lt_succ_of_le (hl₁ ▸ hi)⟩
  · intro u hu
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu
    let w := walkOfTuple u hu.2
    have hw_len : w.length = k := walkOfTuple_length u hu.2
    have hw_get := walkOfTuple_getVert u hu.2
    exact ⟨⟨u 0, u (Fin.last k), w⟩,
      ⟨hw_len, (forall_mem_support_iff_getVert hw_len U).mpr fun i ↦ hw_get i ▸ hu.1 i⟩,
      funext hw_get⟩

/-- `closedWalkCount G U m` equals the cardinality (`Set.ncard`) of the set of all length-`m`
closed `SimpleGraph.Walk`s in `G` whose support is contained in `U`. -/
theorem closedWalkCount_eq_ncard_walk {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (m : ℕ) :
    closedWalkCount G U m =
      {p : Σ x : V, G.Walk x x | p.2.length = m ∧ ∀ v ∈ p.2.support, v ∈ U}.ncard := by
  classical
  rw [closedWalkCount_def]
  split_ifs with hm
  · subst hm; rw [← Set.ncard_coe_finset]; symm
    refine Set.ncard_congr (fun p _ ↦ p.1) (fun ⟨x, w⟩ ⟨_, hs⟩ ↦ hs x w.start_mem_support) ?_ ?_
    · rintro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ ⟨hl₁, _⟩ ⟨hl₂, _⟩ (rfl : x₁ = x₂)
      dsimp only at hl₁ hl₂; congr 1
      exact walk_ext_getVert (hl₁.trans hl₂.symm) fun i hi ↦ by
        rw [hl₁] at hi; obtain rfl := Nat.eq_zero_of_le_zero hi; simp
    · intro x hx
      refine ⟨⟨x, Walk.nil⟩, ⟨rfl, fun v hv ↦ ?_⟩, rfl⟩
      simp only [Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ mem_coe.mp hx
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [← Set.ncard_coe_finset]; symm
    refine Set.ncard_congr (fun p _ ↦ fun i : Fin m ↦ p.2.getVert i) ?_ ?_ ?_
    · rintro ⟨x, w⟩ ⟨hw_len, hw_supp⟩
      dsimp only at hw_len hw_supp
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨fun i ↦ hw_supp _ (w.getVert_mem_support i), fun i ↦ ?_⟩
      have hadj := w.adj_getVert_succ (i := i) (by omega)
      by_cases hi : (i : ℕ) + 1 < m
      · simpa [Nat.mod_eq_of_lt hi] using hadj
      · have him : (i : ℕ) + 1 = m := by omega
        have hend : w.getVert ((i : ℕ) + 1) = x := by rw [him, ← hw_len, w.getVert_length]
        have hmod : ((i : ℕ) + 1) % m = 0 := by rw [him, Nat.mod_self]
        rw [hmod, w.getVert_zero]
        rwa [hend] at hadj
    · rintro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ ⟨hl₁, _⟩ ⟨hl₂, _⟩ hfun
      dsimp only at hl₁ hl₂ hfun
      obtain rfl : x₁ = x₂ := by simpa using congrFun hfun ⟨0, hm_pos⟩
      congr 1
      refine walk_ext_getVert (hl₁.trans hl₂.symm) fun i hi ↦ ?_
      rw [hl₁] at hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact congrFun hfun ⟨i, hlt⟩
      · rw [← hl₁, w₁.getVert_length, hl₁, ← hl₂, w₂.getVert_length]
    · intro v hv
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hv
      let u : Fin (m + 1) → V := fun i ↦ v ⟨(i : ℕ) % m, Nat.mod_lt _ hm_pos⟩
      have hu_adj : ∀ i : Fin m, G.Adj (u i.castSucc) (u i.succ) := fun i ↦ by
        simpa [u, Nat.mod_eq_of_lt i.isLt] using hv.2 i
      have hu0 : u 0 = v ⟨0, hm_pos⟩ := by simp [u]
      have hul : u (Fin.last m) = v ⟨0, hm_pos⟩ := by simp [u]
      let w := (walkOfTuple u hu_adj).copy hu0 hul
      have hw_len : w.length = m := (walk_copy_length _ _ _).trans (walkOfTuple_length u hu_adj)
      have hw_get : ∀ i : Fin (m + 1), w.getVert i = u i := fun i ↦
        (walk_copy_getVert _ _ _ i).trans (walkOfTuple_getVert u hu_adj i)
      refine ⟨⟨v ⟨0, hm_pos⟩, w⟩, ⟨hw_len, ?_⟩, funext fun i ↦ ?_⟩
      · exact (forall_mem_support_iff_getVert hw_len U).mpr fun i ↦ hw_get i ▸ hv.1 _
      · simpa [u, Nat.mod_eq_of_lt i.isLt] using hw_get i.castSucc

end WalkDefsAndBridges

/-! ### 2. Structural, Decomposition, and Convolution Identities -/

section StructuralIdentities

variable {V : Type*} [Fintype V]

/-- Zero-step pinned walk count is `1` on the diagonal `x = y` and `0` off-diagonal. -/
@[simp]
theorem pinnedWalkCount_zero [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (x y : V) :
    pinnedWalkCount G U 0 x y = if x = y then 1 else 0 := by
  classical
  rw [pinnedWalkCount_def]
  split_ifs with hxy
  · subst hxy
    have hsingleton :
        ((Finset.univ : Finset (Fin 1 → V)).filter fun u ↦
          u 0 = x ∧ u (Fin.last 0) = x ∧
            (∀ i : Fin 1, 0 < (i : ℕ) → (i : ℕ) < 0 → u i ∈ U) ∧
            ∀ i : Fin 0, G.Adj (u i.castSucc) (u i.succ)) = {fun _ ↦ x} := by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hu ↦ funext fun i ↦ Fin.eq_zero i ▸ hu.1,
        fun hu ↦ ⟨congrFun hu 0, congrFun hu (Fin.last 0), fun _ _ h ↦ by omega,
          fun i ↦ Fin.elim0 i⟩⟩
    rw [hsingleton, card_singleton]
  · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ hu ↦ hxy (hu.1.symm.trans hu.2.1))

/-- One-step pinned walk count is the `{0, 1}`-indicator of `G.Adj x y`. -/
theorem pinnedWalkCount_one (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x y : V) :
    pinnedWalkCount G U 1 x y = if G.Adj x y then 1 else 0 := by
  classical
  rw [pinnedWalkCount_def]
  split_ifs with hadj
  · have hsingleton :
        ((Finset.univ : Finset (Fin 2 → V)).filter fun u ↦
          u 0 = x ∧ u (Fin.last 1) = y ∧
            (∀ i : Fin 2, 0 < (i : ℕ) → (i : ℕ) < 1 → u i ∈ U) ∧
            ∀ i : Fin 1, G.Adj (u i.castSucc) (u i.succ)) = {Fin.cons x (fun _ ↦ y)} := by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨h0, h1, _, _⟩ ↦ funext (Fin.cases h0 fun j ↦ Fin.eq_zero j ▸ h1), fun hu ↦ ?_⟩
      subst hu; exact ⟨rfl, rfl, fun _ _ _ ↦ by omega, fun i ↦ Fin.eq_zero i ▸ hadj⟩
    rw [hsingleton, card_singleton]
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u _ ⟨h0, h1, _, hu_adj⟩ ↦ ?_)
    have h := hu_adj 0
    rw [show (0 : Fin 1).castSucc = 0 from rfl, show (0 : Fin 1).succ = Fin.last 1 from rfl,
      h0, h1] at h
    exact hadj h

/-- Walk reversal symmetry `p_k(x, y) = p_k(y, x)` in an undirected simple graph `G`. -/
theorem pinnedWalkCount_symm (G : SimpleGraph V) (U : Finset V) (k : ℕ) (x y : V) :
    pinnedWalkCount G U k x y = pinnedWalkCount G U k y x := by
  classical
  rw [pinnedWalkCount_def, pinnedWalkCount_def]
  have hrev : ∀ {u : Fin (k + 1) → V} {a b : V},
      (u 0 = a ∧ u (Fin.last k) = b ∧
        (∀ i : Fin (k + 1), 0 < (i : ℕ) → (i : ℕ) < k → u i ∈ U) ∧
        ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)) →
      (u (0 : Fin (k + 1)).rev = b ∧ u (Fin.last k).rev = a ∧
        (∀ i : Fin (k + 1), 0 < (i : ℕ) → (i : ℕ) < k → u i.rev ∈ U) ∧
        ∀ i : Fin k, G.Adj (u i.castSucc.rev) (u i.succ.rev)) := by
    rintro u a b ⟨h0, hlast, hint, hadj⟩
    refine ⟨by simpa using hlast, by simpa using h0, fun i _ _ ↦ ?_, fun i ↦ ?_⟩
    · exact hint i.rev (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)
    · rw [Fin.rev_castSucc, Fin.rev_succ]; exact (hadj i.rev).symm
  refine card_bij (fun u _ ↦ fun i ↦ u i.rev)
    (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, hrev (mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.rev)
    (fun u hu ↦ ⟨fun i ↦ u i.rev, mem_filter.mpr ⟨mem_univ _, hrev (mem_filter.mp hu).2⟩,
      funext fun i ↦ by simp⟩)

/-- Convolution identity for `pinnedWalkCount` over the strictly internal split vertex (`0 < a`,
`0 < b`). -/
theorem pinnedWalkCount_add (G : SimpleGraph V) (U : Finset V) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (x y : V) :
    pinnedWalkCount G U (a + b) x y =
      ∑ z ∈ U, pinnedWalkCount G U a x z * pinnedWalkCount G U b z y := by
  classical
  rw [pinnedWalkCount_def]
  let S := (Finset.univ : Finset (Fin (a + b + 1) → V)).filter fun u ↦
    u 0 = x ∧ u (Fin.last (a + b)) = y ∧
      (∀ i : Fin (a + b + 1), 0 < (i : ℕ) → (i : ℕ) < a + b → u i ∈ U) ∧
      ∀ i : Fin (a + b), G.Adj (u i.castSucc) (u i.succ)
  change #S = _
  let ia : Fin (a + b + 1) := ⟨a, by omega⟩
  have hpart : S = U.biUnion (fun z ↦ S.filter fun u ↦ u ia = z) := by
    ext u; simp only [S, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun hu ↦ ⟨u ia, hu.2.2.1 ia ha (by simp [ia]; omega), hu, rfl⟩,
      fun ⟨_, _, hu, _⟩ ↦ hu⟩
  have hdisj : (U : Set V).PairwiseDisjoint (fun z ↦ S.filter fun u ↦ u ia = z) := by
    intro z₁ _ z₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂; exact hne ((mem_filter.mp hu₁).2.symm.trans (mem_filter.mp hu₂).2)
  rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [pinnedWalkCount_def, pinnedWalkCount_def, ← card_product]
  refine card_bij
    (fun u _ ↦ (fun i : Fin (a + 1) ↦ u ⟨i, by omega⟩,
      fun j : Fin (b + 1) ↦ u ⟨a + j, by omega⟩)) ?_ ?_ ?_
  · intro u hu
    simp only [S, mem_filter, mem_univ, true_and, mem_product] at hu ⊢
    rcases hu with ⟨⟨hu0, hulast, huint, huadj⟩, huia⟩
    refine ⟨⟨hu0, huia, fun i hi0 _ ↦ huint ⟨i, by omega⟩ hi0 (by simp; omega),
      fun i ↦ huadj ⟨i, by omega⟩⟩,
      ⟨huia, (congrArg u (Fin.ext (by simp))).trans hulast,
        fun j _ _ ↦ huint ⟨a + j, by omega⟩ (by simp; omega) (by simp; omega), fun j ↦ ?_⟩⟩
    convert huadj ⟨a + j, by omega⟩ using 2 <;> ext <;> simp [Nat.add_assoc]
  · intro u₁ _ u₂ _ hprod; ext k
    by_cases hk : (k : ℕ) ≤ a
    · exact congrFun (congrArg Prod.fst hprod) ⟨k, by omega⟩
    · simpa [Nat.add_sub_of_le (show a ≤ (k : ℕ) by omega)] using
        congrFun (congrArg Prod.snd hprod) ⟨(k : ℕ) - a, by omega⟩
  · rintro ⟨u₁, u₂⟩ hprod
    simp only [mem_product, mem_filter, mem_univ, true_and] at hprod
    rcases hprod with ⟨⟨hu₁0, hu₁last, hu₁int, hu₁adj⟩, ⟨hu₂0, hu₂last, hu₂int, hu₂adj⟩⟩
    let u : Fin (a + b + 1) → V := fun k ↦
      if hk : (k : ℕ) ≤ a then u₁ ⟨k, by omega⟩ else u₂ ⟨(k : ℕ) - a, by omega⟩
    have huL : ∀ i : Fin (a + 1), u ⟨i, by omega⟩ = u₁ i := fun i ↦ by
      simp [u, Nat.le_of_lt_succ i.isLt]
    have huR : ∀ j : Fin (b + 1), u ⟨a + j, by omega⟩ = u₂ j := fun j ↦ by
      rcases eq_or_ne (j : ℕ) 0 with hj | hj
      · obtain rfl : j = 0 := Fin.ext hj
        simp only [u, Fin.val_zero, add_zero, le_refl, ↓reduceDIte]
        exact hu₁last.trans hu₂0.symm
      · simp [u, show ¬ a + (j : ℕ) ≤ a by omega]
    refine ⟨u, ?_, Prod.ext (funext huL) (funext huR)⟩
    simp only [S, mem_filter, mem_univ, true_and]
    refine ⟨⟨(huL 0).trans hu₁0, ?_, ?_, ?_⟩, (huL (Fin.last a)).trans hu₁last⟩
    · rw [show (Fin.last (a + b) : Fin (a + b + 1)) = ⟨a + (Fin.last b : ℕ), by omega⟩ from
        Fin.ext (by simp), huR (Fin.last b), hu₂last]
    · intro k hk0 _
      rcases lt_trichotomy (k : ℕ) a with hlt | heq | hgt
      · rw [show k = ⟨(k : ℕ), by omega⟩ from rfl, huL ⟨k, by omega⟩]
        exact hu₁int ⟨k, by omega⟩ hk0 hlt
      · rw [show k = ia from Fin.ext heq, show ia = ⟨(Fin.last a : ℕ), by omega⟩ from rfl,
          huL (Fin.last a), hu₁last]
        exact hz
      · rw [show k = ⟨a + ((k : ℕ) - a), by omega⟩ from Fin.ext (by simp; omega),
          huR ⟨(k : ℕ) - a, by omega⟩]
        exact hu₂int ⟨(k : ℕ) - a, by omega⟩ (by simp; omega) (by simp; omega)
    · intro k
      by_cases hlt : (k : ℕ) < a
      · rw [show k.castSucc = ⟨(⟨k, hlt⟩ : Fin a).castSucc, by omega⟩ from rfl,
          show k.succ = ⟨(⟨k, hlt⟩ : Fin a).succ, by omega⟩ from rfl, huL, huL]
        exact hu₁adj ⟨k, hlt⟩
      · let j : Fin b := ⟨(k : ℕ) - a, by omega⟩
        rw [show k.castSucc = ⟨a + (j.castSucc : ℕ), by omega⟩ from Fin.ext (by simp [j]; omega),
          show k.succ = ⟨a + (j.succ : ℕ), by omega⟩ from Fin.ext (by simp [j]; omega),
          huR j.castSucc, huR j.succ]
        exact hu₂adj j

/-- Convolution identity for `pinnedWalkCount` for arbitrary `a, b : ℕ` when both endpoints belong
to `U`. -/
theorem pinnedWalkCount_add_of_mem (G : SimpleGraph V) {U : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (a b : ℕ) :
    pinnedWalkCount G U (a + b) x y =
      ∑ z ∈ U, pinnedWalkCount G U a x z * pinnedWalkCount G U b z y := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hx]
  · rcases eq_or_ne b 0 with rfl | hb
    · simp [hy]
    · exact pinnedWalkCount_add G U (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) x y

/-- Zero-step walk count in `U` equals `#U`. -/
@[simp]
theorem walkCount_zero (G : SimpleGraph V) (U : Finset V) : walkCount G U 0 = #U := by
  classical
  rw [walkCount_def]
  refine card_bij (fun u _ ↦ u 0) (fun _ hu ↦ (mem_filter.mp hu).2.1 0)
    (fun _ _ _ _ h0 ↦ funext fun i ↦ Fin.eq_zero i ▸ h0)
    (fun x hx ↦ ⟨fun _ ↦ x, by simp [hx], rfl⟩)

/-- Decomposition of `walkCount G U k` by summing `pinnedWalkCount G U k x y` over endpoints
`x, y ∈ U`. -/
theorem walkCount_eq_sum_pinnedWalkCount (G : SimpleGraph V) (U : Finset V) (k : ℕ) :
    walkCount G U k = ∑ x ∈ U, ∑ y ∈ U, pinnedWalkCount G U k x y := by
  classical
  rw [walkCount_def, ← sum_product']
  let S := (Finset.univ : Finset (Fin (k + 1) → V)).filter fun u ↦
    (∀ i : Fin (k + 1), u i ∈ U) ∧ ∀ i : Fin k, G.Adj (u i.castSucc) (u i.succ)
  change #S = _
  have hpart :
      S = (U ×ˢ U).biUnion (fun p ↦ S.filter fun u ↦ u 0 = p.1 ∧ u (Fin.last k) = p.2) := by
    ext u; simp only [S, mem_biUnion, mem_product, mem_filter, mem_univ, true_and]
    exact ⟨fun hu ↦ ⟨(u 0, u (Fin.last k)), ⟨hu.1 0, hu.1 (Fin.last k)⟩, hu, rfl, rfl⟩,
      fun ⟨_, _, hu, _, _⟩ ↦ hu⟩
  have hdisj :
      ((U ×ˢ U : Finset (V × V)) : Set (V × V)).PairwiseDisjoint
        (fun p ↦ S.filter fun u ↦ u 0 = p.1 ∧ u (Fin.last k) = p.2) := by
    intro p₁ _ p₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂; simp only [mem_filter] at hu₁ hu₂
    exact hne (Prod.ext (hu₁.2.1.symm.trans hu₂.2.1) (hu₁.2.2.symm.trans hu₂.2.2))
  rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun ⟨x, y⟩ hp ↦ ?_
  rw [mem_product] at hp; rw [pinnedWalkCount_def]; congr 1; ext u
  simp only [S, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨⟨hall, hadj⟩, h0, hlast⟩ ↦ ⟨h0, hlast, fun i _ _ ↦ hall i, hadj⟩,
    fun ⟨h0, hlast, hint, hadj⟩ ↦ ⟨⟨fun i ↦ ?_, hadj⟩, h0, hlast⟩⟩
  rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
  · rw [show i = 0 from Fin.ext hi0, h0]; exact hp.1
  · rcases eq_or_ne (i : ℕ) k with hik | hik
    · rw [show i = Fin.last k from Fin.ext hik, hlast]; exact hp.2
    · exact hint i (Nat.pos_of_ne_zero hi0) (by omega)

/-- One-step walk count in `U` equals the ordered edge count `G.edgeCountBetween U U`. -/
theorem walkCount_one_eq_edgeCountBetween (G : SimpleGraph V) (U : Finset V) :
    walkCount G U 1 = G.edgeCountBetween U U := by
  classical
  rw [walkCount_eq_sum_pinnedWalkCount, G.edgeCountBetween_eq_card_filter, card_filter,
    sum_product]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ pinnedWalkCount_one G U x y

/-- Zero-step closed walk count in `U` equals `#U`. -/
@[simp]
theorem closedWalkCount_zero (G : SimpleGraph V) (U : Finset V) : closedWalkCount G U 0 = #U := by
  unfold closedWalkCount; simp

/-- Every closed walk count `closedWalkCount G U m` equals the trace sum
`∑ x ∈ U, pinnedWalkCount G U m x x`. -/
theorem closedWalkCount_eq_sum_pinnedWalkCount (G : SimpleGraph V) (U : Finset V) (m : ℕ) :
    closedWalkCount G U m = ∑ x ∈ U, pinnedWalkCount G U m x x := by
  classical
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [closedWalkCount_def]; simp only [hm, ↓reduceDIte]
    let S := (Finset.univ : Finset (Fin m → V)).filter fun v ↦
      (∀ i : Fin m, v i ∈ U) ∧
      ∀ i : Fin m, G.Adj (v i) (v ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm_pos⟩)
    change #S = _
    let i₀ : Fin m := ⟨0, hm_pos⟩
    have hpart : S = U.biUnion (fun x ↦ S.filter fun v ↦ v i₀ = x) := by
      ext v; simp only [S, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun hv ↦ ⟨v i₀, hv.1 i₀, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
    have hdisj : (U : Set V).PairwiseDisjoint (fun x ↦ S.filter fun v ↦ v i₀ = x) := by
      intro x₁ _ x₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂; exact hne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
    rw [hpart, card_biUnion hdisj]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [pinnedWalkCount_def]
    refine card_bij (fun v _ ↦ fun j : Fin (m + 1) ↦ v ⟨(j : ℕ) % m, Nat.mod_lt _ hm_pos⟩)
      ?_ ?_ ?_
    · intro v hv
      simp only [S, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv with ⟨⟨hmem, hadj⟩, hv0⟩
      refine ⟨by simpa [i₀] using hv0, by simpa [i₀] using hv0, fun _ _ _ ↦ hmem _, fun i ↦ ?_⟩
      simpa [Nat.mod_eq_of_lt i.isLt] using hadj i
    · intro v₁ _ v₂ _ hfun; ext i
      simpa [Nat.mod_eq_of_lt i.isLt] using congrFun hfun i.castSucc
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      rcases hu with ⟨hu0, hulast, huint, huadj⟩
      refine ⟨fun i : Fin m ↦ u i.castSucc, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, by simpa [i₀] using hu0⟩
        · rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
          · rw [show i.castSucc = 0 from Fin.ext hi0, hu0]; exact hx
          · exact huint i.castSucc (Nat.pos_of_ne_zero hi0) i.isLt
        · by_cases hi : (i : ℕ) + 1 < m
          · rw [show (⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m).castSucc = i.succ
              from Fin.ext (Nat.mod_eq_of_lt hi)]
            exact huadj i
          · have him : (i : ℕ) + 1 = m := by omega
            have hmod : (⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m).castSucc = 0 :=
              Fin.ext (by simp [him])
            have hsucc : i.succ = Fin.last m := Fin.ext (by simpa using him)
            rw [hmod, hu0, ← hulast, ← hsucc]; exact huadj i
      · ext j
        by_cases hj : (j : ℕ) < m
        · exact congrArg u (Fin.ext (Nat.mod_eq_of_lt hj))
        · obtain rfl : j = Fin.last m := Fin.ext (by simp; omega)
          simpa using hu0.trans hulast.symm

/-- Loops are absent in `SimpleGraph`, so `closedWalkCount G U 1 = 0`. -/
@[simp]
theorem closedWalkCount_one (G : SimpleGraph V) (U : Finset V) : closedWalkCount G U 1 = 0 := by
  classical
  rw [closedWalkCount_eq_sum_pinnedWalkCount]
  exact sum_eq_zero fun x _ ↦ by simp [pinnedWalkCount_one]

/-- Closed walks of length `2` in `U` are in bijection with directed edges in `U`. -/
theorem closedWalkCount_two_eq_walkCount_one (G : SimpleGraph V) (U : Finset V) :
    closedWalkCount G U 2 = walkCount G U 1 := by
  classical
  rw [closedWalkCount_eq_sum_pinnedWalkCount, walkCount_eq_sum_pinnedWalkCount]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [pinnedWalkCount_add_of_mem G hx hx 1 1]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [pinnedWalkCount_symm G U 1 y x, pinnedWalkCount_one]; split_ifs <;> simp

private lemma pinnedWalkCount_add_one_add_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {x w : V} (hx : x ∈ U) (hw : w ∈ U) (a b : ℕ) :
    (pinnedWalkCount G U (a + 1 + b) x w : ℝ) =
      ∑ y ∈ U, ∑ z ∈ U,
        if G.Adj y z then (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b z w : ℝ)
        else 0 := by
  rw [show a + 1 + b = a + (1 + b) by omega, pinnedWalkCount_add_of_mem G hx hw a (1 + b),
    Nat.cast_sum]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [pinnedWalkCount_add_of_mem G hy hw 1 b, Nat.cast_mul, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [pinnedWalkCount_one, Nat.cast_mul]; split_ifs <;> ring

/-- Single-edge pinned decomposition of `C_{2k+1}(U)` over adjacent endpoint pairs in `U`. -/
theorem closedWalkCount_two_mul_add_one_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) :
    (closedWalkCount G U (2 * k + 1) : ℝ) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U,
        if G.Adj y z then (pinnedWalkCount G U k x y : ℝ) * (pinnedWalkCount G U k x z : ℝ)
        else 0 := by
  rw [closedWalkCount_eq_sum_pinnedWalkCount, Nat.cast_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [show 2 * k + 1 = k + 1 + k by omega, pinnedWalkCount_add_one_add_of_mem G hx hx k k]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by rw [pinnedWalkCount_symm G U k z x]

/-- Single-edge pinned decomposition of `C_{2k}(U)` for `1 ≤ k` over adjacent endpoint pairs in
`U`. -/
theorem closedWalkCount_two_mul_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    (closedWalkCount G U (2 * k) : ℝ) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U,
        if G.Adj y z then
          (pinnedWalkCount G U k x y : ℝ) * (pinnedWalkCount G U (k - 1) x z : ℝ)
        else 0 := by
  rw [closedWalkCount_eq_sum_pinnedWalkCount, Nat.cast_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [show 2 * k = k + 1 + (k - 1) by omega, pinnedWalkCount_add_one_add_of_mem G hx hx k (k - 1)]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
    rw [pinnedWalkCount_symm G U (k - 1) z x]

private lemma closedWalkCount_one_add_one_add_eq_sum_two_edges (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (a b : ℕ) :
    (closedWalkCount G U (1 + a + 1 + b) : ℝ) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U, ∑ w ∈ U,
        if G.Adj x z ∧ G.Adj y w then
          (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b z w : ℝ)
        else 0 := by
  have hstep :
      (closedWalkCount G U (1 + a + 1 + b) : ℝ) =
        ∑ z ∈ U, ∑ x ∈ U, ∑ y ∈ U, ∑ w ∈ U,
          if G.Adj x z ∧ G.Adj y w then
            (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b z w : ℝ)
          else 0 := by
    rw [closedWalkCount_eq_sum_pinnedWalkCount, Nat.cast_sum]
    refine sum_congr rfl fun z hz ↦ ?_
    rw [show 1 + a + 1 + b = 1 + (a + 1 + b) by omega,
      pinnedWalkCount_add_of_mem G hz hz 1 (a + 1 + b), Nat.cast_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [Nat.cast_mul, pinnedWalkCount_one, pinnedWalkCount_add_one_add_of_mem G hx hz a b,
      mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [pinnedWalkCount_symm G U b w z]
    have hzx : G.Adj z x ↔ G.Adj x z := G.adj_comm z x
    by_cases hxz : G.Adj x z <;> by_cases hyw : G.Adj y w <;> simp [hzx, hxz, hyw]
  rw [hstep, sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm

/-- Double-edge tensor decomposition of `C_{2k}(U)` for `2 ≤ k` into pairs of length-`(k - 1)`
pinned walks joined by opposite edges. -/
theorem closedWalkCount_two_mul_eq_sum_two_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    (closedWalkCount G U (2 * k) : ℝ) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U, ∑ w ∈ U,
        if G.Adj x z ∧ G.Adj y w then
          (pinnedWalkCount G U (k - 1) x y : ℝ) * (pinnedWalkCount G U (k - 1) z w : ℝ)
        else 0 := by
  rw [show 2 * k = 1 + (k - 1) + 1 + (k - 1) by omega]
  exact closedWalkCount_one_add_one_add_eq_sum_two_edges G U (k - 1) (k - 1)

/-- Double-edge tensor decomposition of `C_{2k+1}(U)` for `1 ≤ k` into length-`k` and
length-`(k - 1)` pinned walks joined by opposite edges. -/
theorem closedWalkCount_two_mul_add_one_eq_sum_two_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    (closedWalkCount G U (2 * k + 1) : ℝ) =
      ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U, ∑ w ∈ U,
        if G.Adj x z ∧ G.Adj y w then
          (pinnedWalkCount G U k x y : ℝ) * (pinnedWalkCount G U (k - 1) z w : ℝ)
        else 0 := by
  rw [show 2 * k + 1 = 1 + k + 1 + (k - 1) by omega]
  exact closedWalkCount_one_add_one_add_eq_sum_two_edges G U k (k - 1)

private lemma walkCount_add_eq_sum_mul_sum (G : SimpleGraph V) (U : Finset V) (a b : ℕ) :
    (walkCount G U (a + b) : ℝ) =
      ∑ x ∈ U, (∑ y ∈ U, (pinnedWalkCount G U a x y : ℝ)) *
        (∑ z ∈ U, (pinnedWalkCount G U b x z : ℝ)) := by
  rw [walkCount_eq_sum_pinnedWalkCount, Nat.cast_sum]
  calc ∑ y ∈ U, ↑(∑ z ∈ U, pinnedWalkCount G U (a + b) y z)
      = ∑ y ∈ U, ∑ z ∈ U, ∑ x ∈ U,
          (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b x z : ℝ) := by
        refine sum_congr rfl fun y hy ↦ ?_
        rw [Nat.cast_sum]; refine sum_congr rfl fun z hz ↦ ?_
        rw [pinnedWalkCount_add_of_mem G hy hz a b, Nat.cast_sum]
        exact sum_congr rfl fun x _ ↦ by rw [pinnedWalkCount_symm G U a y x, Nat.cast_mul]
    _ = ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U,
          (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b x z : ℝ) := by
        conv_lhs => arg 2; ext y; rw [sum_comm]
        rw [sum_comm]
    _ = ∑ x ∈ U, (∑ y ∈ U, (pinnedWalkCount G U a x y : ℝ)) *
          (∑ z ∈ U, (pinnedWalkCount G U b x z : ℝ)) :=
        sum_congr rfl fun x _ ↦ by simp_rw [← mul_sum, ← sum_mul]

/-- Squared marginal walk identity `∑_{x ∈ U} (∑_{y ∈ U} p_k(x, y))^2 = P_{2k}(U)`. -/
theorem sum_sq_sum_pinnedWalkCount (G : SimpleGraph V) (U : Finset V) (k : ℕ) :
    (∑ x ∈ U, (∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ)) ^ 2) = (walkCount G U (2 * k) : ℝ) := by
  rw [show 2 * k = k + k by omega, walkCount_add_eq_sum_mul_sum]
  exact sum_congr rfl fun _ _ ↦ sq _

/-- Squared `L²` pinned-walk identity `∑_{x, y ∈ U} p_k(x, y)^2 = C_{2k}(U)`. -/
theorem sum_sq_pinnedWalkCount (G : SimpleGraph V) (U : Finset V) (k : ℕ) :
    (∑ x ∈ U, ∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ) ^ 2) =
      (closedWalkCount G U (2 * k) : ℝ) := by
  rw [show 2 * k = k + k by omega, closedWalkCount_eq_sum_pinnedWalkCount, Nat.cast_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [pinnedWalkCount_add_of_mem G hx hx k k, Nat.cast_sum]
  exact sum_congr rfl fun y _ ↦ by rw [pinnedWalkCount_symm G U k y x]; simp [sq]

/-- Mixed marginal walk identity
`∑_{x ∈ U} (∑_{y ∈ U} p_k(x, y)) (∑_{z ∈ U} p_{k-1}(x, z)) = P_{2k-1}(U)` for `1 ≤ k`. -/
theorem sum_mul_sum_pinnedWalkCount (G : SimpleGraph V) (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    (∑ x ∈ U, (∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ)) *
        (∑ z ∈ U, (pinnedWalkCount G U (k - 1) x z : ℝ))) =
      (walkCount G U (2 * k - 1) : ℝ) := by
  rw [show 2 * k - 1 = k + (k - 1) by omega, walkCount_add_eq_sum_mul_sum]

end StructuralIdentities

/-! ### 3. Second Counting Lemma and Corollary -/

section SecondCountingLemma

private lemma abs_sum_adj_subset_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d : ℕ} {lam : ℝ}
    (hG : IsNdlGraph G n d lam) (U : Finset V) (a b : V → ℝ) :
    |(∑ y ∈ U, ∑ z ∈ U, if G.Adj y z then a y * b z else 0) -
        ((d : ℝ) / (n : ℝ)) * (∑ y ∈ U, a y) * (∑ z ∈ U, b z)| ≤
      lam * Real.sqrt (∑ y ∈ U, a y ^ 2) * Real.sqrt (∑ z ∈ U, b z ^ 2) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  let f : V → ℝ := fun y ↦ if y ∈ U then a y else 0
  let g : V → ℝ := fun z ↦ if z ∈ U then b z else 0
  have hbd := hG.abs_sum_interedges_sub_le f g
  have hinter :
      (∑ p ∈ G.toDigraph.interedges univ univ, f p.1 * g p.2) =
        ∑ y ∈ U, ∑ z ∈ U, if G.Adj y z then a y * b z else 0 := by
    have heq : G.toDigraph.interedges univ univ =
        (univ ×ˢ univ).filter fun p : V × V ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩; simp [Digraph.mem_interedges_iff]
    rw [heq, sum_filter, sum_product]
    trans ∑ y ∈ U, ∑ z : V, if G.Adj y z then f y * g z else 0
    · rw [← sum_subset (subset_univ U)]; intro y _ hyU; simp [f, hyU]
    · refine sum_congr rfl fun y hyU ↦ ?_
      rw [← sum_subset (subset_univ U)]
      · exact sum_congr rfl fun z hzU ↦ by simp [f, g, hyU, hzU]
      · intro z _ hzU; simp [g, hzU]
  have hexp_f : univExpect f = (n : ℝ)⁻¹ * ∑ y ∈ U, a y := by
    rw [univExpect_def, hG.card_eq]; congr 1; simp [f, sum_ite_mem]
  have hexp_g : univExpect g = (n : ℝ)⁻¹ * ∑ z ∈ U, b z := by
    rw [univExpect_def, hG.card_eq]; congr 1; simp [g, sum_ite_mem]
  have hmean :
      (d : ℝ) * (Fintype.card V : ℝ) * univExpect f * univExpect g =
        ((d : ℝ) / (n : ℝ)) * (∑ y ∈ U, a y) * (∑ z ∈ U, b z) := by
    rw [hG.card_eq, hexp_f, hexp_g]; field_simp [hn_pos.ne']
  have hl2_f : univL2Norm f = Real.sqrt (∑ y ∈ U, a y ^ 2) := by
    rw [univL2Norm_def]; congr 1
    have hpt : ∀ y : V, |f y| ^ 2 = if y ∈ U then a y ^ 2 else 0 := fun y ↦ by
      by_cases hy : y ∈ U <;> simp [f, hy, sq_abs]
    simp [hpt, sum_ite_mem]
  have hl2_g : univL2Norm g = Real.sqrt (∑ z ∈ U, b z ^ 2) := by
    rw [univL2Norm_def]; congr 1
    have hpt : ∀ z : V, |g z| ^ 2 = if z ∈ U then b z ^ 2 else 0 := fun z ↦ by
      by_cases hz : z ∈ U <;> simp [g, hz, sq_abs]
    simp [hpt, sum_ite_mem]
  rwa [hinter, hmean, hl2_f, hl2_g] at hbd

/-- **Second counting lemma for odd closed walks**: in an `(n, d, λ)`-graph `G`, for every subset
`U : Finset V` and `k : ℕ`,
`|C_{2k+1}(U) - (d / n) ∑_{x ∈ U} (∑_{y ∈ U} p_k(x, y))^2| ≤ λ ∑_{x, y ∈ U} p_k(x, y)^2`. -/
theorem IsNdlGraph.abs_closedWalkCount_odd_sub_sum_pinnedWalkCount_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) (k : ℕ) :
    |(closedWalkCount G U (2 * k + 1) : ℝ) -
        ((d : ℝ) / (n : ℝ)) * ∑ x ∈ U, (∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ)) ^ 2| ≤
      lam * ∑ x ∈ U, ∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ) ^ 2 := by
  classical
  rw [closedWalkCount_two_mul_add_one_eq_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  have h := abs_sum_adj_subset_sub_le hG U (fun y ↦ (pinnedWalkCount G U k x y : ℝ))
    (fun z ↦ (pinnedWalkCount G U k x z : ℝ))
  rw [mul_assoc lam, Real.mul_self_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
  simpa only [sq, mul_assoc] using h

/-- **Second counting lemma for even closed walks**: in an `(n, d, λ)`-graph `G`, for every
`U : Finset V` and `1 ≤ k`,
`|C_{2k}(U) - (d / n) ∑_{x ∈ U} (∑_{y ∈ U} p_k(x, y)) (∑_{z ∈ U} p_{k-1}(x, z))| ≤
λ ∑_{x ∈ U} √(∑_{y ∈ U} p_k(x, y)^2) √(∑_{z ∈ U} p_{k-1}(x, z)^2)`. -/
theorem IsNdlGraph.abs_closedWalkCount_even_sub_sum_pinnedWalkCount_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    |(closedWalkCount G U (2 * k) : ℝ) -
        ((d : ℝ) / (n : ℝ)) *
          ∑ x ∈ U, (∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ)) *
            (∑ z ∈ U, (pinnedWalkCount G U (k - 1) x z : ℝ))| ≤
      lam * ∑ x ∈ U, Real.sqrt (∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ) ^ 2) *
        Real.sqrt (∑ z ∈ U, (pinnedWalkCount G U (k - 1) x z : ℝ) ^ 2) := by
  classical
  rw [closedWalkCount_two_mul_eq_sum G U hk, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  simpa only [mul_assoc] using
    abs_sum_adj_subset_sub_le hG U (fun y ↦ (pinnedWalkCount G U k x y : ℝ))
      (fun z ↦ (pinnedWalkCount G U (k - 1) x z : ℝ))

/-- **Odd closed-walk recurrence**: in an `(n, d, λ)`-graph `G`,
`|C_{2k+1}(U) - (d / n) P_{2k}(U)| ≤ λ C_{2k}(U)`. -/
theorem IsNdlGraph.abs_closedWalkCount_odd_sub_walkCount_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) (k : ℕ) :
    |(closedWalkCount G U (2 * k + 1) : ℝ) - ((d : ℝ) / (n : ℝ)) * (walkCount G U (2 * k) : ℝ)| ≤
      lam * (closedWalkCount G U (2 * k) : ℝ) := by
  rw [← sum_sq_sum_pinnedWalkCount G U k, ← sum_sq_pinnedWalkCount G U k]
  exact hG.abs_closedWalkCount_odd_sub_sum_pinnedWalkCount_le U k

/-- **Even closed-walk recurrence**: in an `(n, d, λ)`-graph `G`, for `1 ≤ k`,
`|C_{2k}(U) - (d / n) P_{2k-1}(U)| ≤ λ √(C_{2k}(U) C_{2k-2}(U))`. -/
theorem IsNdlGraph.abs_closedWalkCount_even_sub_walkCount_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    |(closedWalkCount G U (2 * k) : ℝ) -
        ((d : ℝ) / (n : ℝ)) * (walkCount G U (2 * k - 1) : ℝ)| ≤
      lam * Real.sqrt ((closedWalkCount G U (2 * k) : ℝ) *
        (closedWalkCount G U (2 * k - 2) : ℝ)) := by
  rw [← sum_mul_sum_pinnedWalkCount G U hk]
  refine (hG.abs_closedWalkCount_even_sub_sum_pinnedWalkCount_le U hk).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hG.lam_nonneg
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt U
    (fun x ↦ Real.sqrt (∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ) ^ 2))
    (fun x ↦ Real.sqrt (∑ z ∈ U, (pinnedWalkCount G U (k - 1) x z : ℝ) ^ 2))
  have h1 : (∑ x ∈ U, Real.sqrt (∑ y ∈ U, (pinnedWalkCount G U k x y : ℝ) ^ 2) ^ 2) =
      (closedWalkCount G U (2 * k) : ℝ) := by
    rw [← sum_sq_pinnedWalkCount G U k]
    exact sum_congr rfl fun x _ ↦ Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : (∑ x ∈ U, Real.sqrt (∑ z ∈ U, (pinnedWalkCount G U (k - 1) x z : ℝ) ^ 2) ^ 2) =
      (closedWalkCount G U (2 * k - 2) : ℝ) := by
    rw [show 2 * k - 2 = 2 * (k - 1) by omega, ← sum_sq_pinnedWalkCount G U (k - 1)]
    exact sum_congr rfl fun x _ ↦ Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rwa [h1, h2, ← Real.sqrt_mul (Nat.cast_nonneg _)] at hcs

end SecondCountingLemma

/-! ### 4. Distribution of Paths and Full-Vertex Zero-Error Witness -/

section PathDistribution

private lemma abs_walkCount_add_one_add_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (U : Finset V)
    (a b : ℕ) :
    |(walkCount G U (a + 1 + b) : ℝ) -
        (d : ℝ) * (walkCount G U a : ℝ) * (walkCount G U b : ℝ) / (n : ℝ)| ≤
      lam * Real.sqrt ((walkCount G U (2 * a) : ℝ) * (walkCount G U (2 * b) : ℝ)) := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := hG.card_eq ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let fa : V → ℝ := fun y ↦ ∑ x ∈ U, (pinnedWalkCount G U a x y : ℝ)
  let fb : V → ℝ := fun z ↦ ∑ w ∈ U, (pinnedWalkCount G U b z w : ℝ)
  have hsum_adj :
      (∑ y ∈ U, ∑ z ∈ U, if G.Adj y z then fa y * fb z else 0) =
        (walkCount G U (a + 1 + b) : ℝ) := by
    rw [walkCount_eq_sum_pinnedWalkCount, Nat.cast_sum]
    calc (∑ y ∈ U, ∑ z ∈ U, if G.Adj y z then fa y * fb z else 0)
        = ∑ y ∈ U, ∑ z ∈ U, ∑ x ∈ U, ∑ w ∈ U,
            if G.Adj y z then
              (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b z w : ℝ)
            else 0 :=
          sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
            split_ifs <;> [simp_rw [fa, fb, sum_mul, mul_sum]; simp]
      _ = ∑ x ∈ U, ∑ w ∈ U, ∑ y ∈ U, ∑ z ∈ U,
            if G.Adj y z then
              (pinnedWalkCount G U a x y : ℝ) * (pinnedWalkCount G U b z w : ℝ)
            else 0 := by
          rw [sum_comm]; conv_lhs => arg 2; ext z; rw [sum_comm]
          rw [sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_comm]; conv_lhs => arg 2; ext z; rw [sum_comm]
          rw [sum_comm]
      _ = ∑ x ∈ U, ↑(∑ w ∈ U, pinnedWalkCount G U (a + 1 + b) x w) :=
          sum_congr rfl fun x hx ↦ by
            rw [Nat.cast_sum]
            exact sum_congr rfl fun w hw ↦ (pinnedWalkCount_add_one_add_of_mem G hx hw a b).symm
  have hsum_a : ∑ y ∈ U, fa y = (walkCount G U a : ℝ) := by
    dsimp only [fa]; rw [walkCount_eq_sum_pinnedWalkCount, sum_comm, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ (Nat.cast_sum _ _).symm
  have hsum_b : ∑ z ∈ U, fb z = (walkCount G U b : ℝ) := by
    dsimp only [fb]; rw [walkCount_eq_sum_pinnedWalkCount, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ (Nat.cast_sum _ _).symm
  have hsq_a : ∑ y ∈ U, fa y ^ 2 = (walkCount G U (2 * a) : ℝ) := by
    rw [← sum_sq_sum_pinnedWalkCount G U a]
    exact sum_congr rfl fun y _ ↦ congrArg (· ^ 2)
      (sum_congr rfl fun x _ ↦ by rw [pinnedWalkCount_symm G U a x y])
  have hbd := abs_sum_adj_subset_sub_le hG U fa fb
  rw [hsum_adj, hsum_a, hsum_b, hsq_a, sum_sq_sum_pinnedWalkCount G U b] at hbd
  rw [mul_assoc lam, ← Real.sqrt_mul (Nat.cast_nonneg _)] at hbd
  have hmean :
      ((d : ℝ) / (n : ℝ)) * (walkCount G U a : ℝ) * (walkCount G U b : ℝ) =
        (d : ℝ) * (walkCount G U a : ℝ) * (walkCount G U b : ℝ) / (n : ℝ) := by
    field_simp [hn_ne]
  rwa [hmean] at hbd

/-- **Odd path recurrence**: in an `(n, d, λ)`-graph `G`,
`|P_{2k+1}(U) - d P_k(U)^2 / n| ≤ λ P_{2k}(U)`. -/
theorem IsNdlGraph.abs_walkCount_odd_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) (k : ℕ) :
    |(walkCount G U (2 * k + 1) : ℝ) - (d : ℝ) * (walkCount G U k : ℝ) ^ 2 / (n : ℝ)| ≤
      lam * (walkCount G U (2 * k) : ℝ) := by
  have h := abs_walkCount_add_one_add_sub_le hG U k k
  rw [show k + 1 + k = 2 * k + 1 by omega, Real.sqrt_mul_self (Nat.cast_nonneg _)] at h
  simpa only [sq, mul_assoc] using h

/-- **Even path recurrence**: in an `(n, d, λ)`-graph `G`, for `1 ≤ k`,
`|P_{2k}(U) - d P_k(U) P_{k-1}(U) / n| ≤ λ √(P_{2k}(U) P_{2k-2}(U))`. -/
theorem IsNdlGraph.abs_walkCount_even_sub_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam)
    (U : Finset V) {k : ℕ} (hk : 1 ≤ k) :
    |(walkCount G U (2 * k) : ℝ) -
        (d : ℝ) * (walkCount G U k : ℝ) * (walkCount G U (k - 1) : ℝ) / (n : ℝ)| ≤
      lam * Real.sqrt ((walkCount G U (2 * k) : ℝ) * (walkCount G U (2 * k - 2) : ℝ)) := by
  have h := abs_walkCount_add_one_add_sub_le hG U k (k - 1)
  rwa [show k + 1 + (k - 1) = 2 * k by omega, show 2 * (k - 1) = 2 * k - 2 by omega] at h

private def walkErrorConst : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    if (k + 2) % 2 = 1 then
      let m := (k + 1) / 2
      1 + walkErrorConst (2 * m) + walkErrorConst m * (2 + walkErrorConst m)
    else
      let m := k / 2
      let c2m := walkErrorConst (2 * m)
      let ka := walkErrorConst (m + 1) * (1 + walkErrorConst m) + walkErrorConst m
      (1 + c2m) * (2 + ka + c2m) + ka
termination_by k => k
decreasing_by all_goals omega

private lemma walkErrorConst_pos : ∀ k : ℕ, 0 < walkErrorConst k := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => simp [walkErrorConst]
    | k + 2 =>
      rw [walkErrorConst]; split_ifs
      · have := ih ((k + 1) / 2) (by omega); have := ih (2 * ((k + 1) / 2)) (by omega); positivity
      · have := ih (k / 2) (by omega); have := ih (k / 2 + 1) (by omega)
        have := ih (2 * (k / 2)) (by omega); positivity

private lemma le_one_add_mul_of_abs_sub_le {P M C η : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hη : η ≤ 1)
    (h : |P - M| ≤ C * η * M) : P ≤ (1 + C) * M := by
  have h1 : P - M ≤ C * η * M := (le_abs_self _).trans h
  have h2 : C * η * M ≤ C * 1 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη hC) hM
  linarith

private lemma odd_step_bound {Pm P2m P2m1 Mm M2m M2m1 d n lam η cm c2m : ℝ}
    (hPm : 0 ≤ Pm) (hMm : 0 ≤ Mm) (hM2m : 0 ≤ M2m) (hd : 0 ≤ d) (hn : 0 < n)
    (hlam_nn : 0 ≤ lam) (hη_le : η ≤ 1) (hcm : 0 < cm) (hc2m : 0 < c2m)
    (hrec : |P2m1 - d * Pm ^ 2 / n| ≤ lam * P2m)
    (hih_m : |Pm - Mm| ≤ cm * η * Mm) (hih_2m : |P2m - M2m| ≤ c2m * η * M2m)
    (hM_odd : d * Mm ^ 2 / n = M2m1) (hlam_M : lam * M2m = η * M2m1) :
    |P2m1 - M2m1| ≤ (1 + c2m + cm * (2 + cm)) * η * M2m1 := by
  have hPm_le := le_one_add_mul_of_abs_sub_le hMm hcm.le hη_le hih_m
  have hP2m_le := le_one_add_mul_of_abs_sub_le hM2m hc2m.le hη_le hih_2m
  have hsq_diff : |d * Pm ^ 2 / n - M2m1| ≤ cm * (2 + cm) * η * M2m1 := by
    rw [← hM_odd, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hn,
      sq_sub_sq, abs_mul]
    have hsum_le : |Pm + Mm| ≤ (2 + cm) * Mm := by
      rw [abs_of_nonneg (add_nonneg hPm hMm)]; linarith only [hPm_le]
    have hprod := mul_le_mul hsum_le hih_m (abs_nonneg _) (by positivity)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hd) hn.le).trans_eq ?_
    ring
  have htri : |P2m1 - M2m1| ≤ lam * P2m + cm * (2 + cm) * η * M2m1 :=
    (abs_sub_le _ (d * Pm ^ 2 / n) _).trans (add_le_add hrec hsq_diff)
  have hlam_bd : lam * P2m ≤ (1 + c2m) * η * M2m1 :=
    calc lam * P2m
        ≤ lam * ((1 + c2m) * M2m) := mul_le_mul_of_nonneg_left hP2m_le hlam_nn
      _ = (1 + c2m) * (lam * M2m) := by ring
      _ = (1 + c2m) * η * M2m1 := by rw [hlam_M]; ring
  linarith only [htri, hlam_bd]

private lemma even_step_bound {Pm Pm1 P2m P2m2 Mm Mm1 M2m M2m2 d n lam η cm cm1 c2m : ℝ}
    (hPm : 0 ≤ Pm) (hPm1 : 0 ≤ Pm1) (hP2m : 0 ≤ P2m) (hP2m2 : 0 ≤ P2m2)
    (hMm : 0 ≤ Mm) (hMm1 : 0 ≤ Mm1) (hM2m : 0 ≤ M2m) (hM2m2 : 0 ≤ M2m2)
    (hd : 0 ≤ d) (hn : 0 < n) (hlam_nn : 0 ≤ lam) (hη_nn : 0 ≤ η) (hη_le : η ≤ 1)
    (hcm : 0 < cm) (hcm1 : 0 < cm1) (hc2m : 0 < c2m)
    (hrec : |P2m2 - d * Pm1 * Pm / n| ≤ lam * Real.sqrt (P2m2 * P2m))
    (hih_m : |Pm - Mm| ≤ cm * η * Mm) (hih_m1 : |Pm1 - Mm1| ≤ cm1 * η * Mm1)
    (hih_2m : |P2m - M2m| ≤ c2m * η * M2m)
    (hM_even : d * Mm1 * Mm / n = M2m2) (hlam_sq : lam ^ 2 * M2m = η ^ 2 * M2m2) :
    |P2m2 - M2m2| ≤
      ((1 + c2m) * (2 + (cm1 * (1 + cm) + cm) + c2m) + (cm1 * (1 + cm) + cm)) * η * M2m2 := by
  have hPm_le := le_one_add_mul_of_abs_sub_le hMm hcm.le hη_le hih_m
  have hP2m_le := le_one_add_mul_of_abs_sub_le hM2m hc2m.le hη_le hih_2m
  let ka := cm1 * (1 + cm) + cm; have hka_pos : 0 < ka := by positivity
  let A := d * Pm1 * Pm / n; let B := lam * Real.sqrt P2m; let x := Real.sqrt P2m2
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
  have hrec' : |P2m2 - A| ≤ B * x := by
    rw [Real.sqrt_mul hP2m2] at hrec; exact hrec.trans_eq (by dsimp only [B, x]; ring)
  have hx_le : x ≤ Real.sqrt A + B := by
    have hsq : (x - B / 2) ^ 2 ≤ (Real.sqrt A + B / 2) ^ 2 := by
      have h1 : x ^ 2 - A ≤ B * x := by rw [Real.sq_sqrt hP2m2]; exact (le_abs_self _).trans hrec'
      linarith only [h1, Real.sq_sqrt hA_nn, mul_nonneg hB_nn (Real.sqrt_nonneg A),
        show (x - B / 2) ^ 2 = x ^ 2 - B * x + B ^ 2 / 4 by ring,
        show (Real.sqrt A + B / 2) ^ 2 = Real.sqrt A ^ 2 + B * Real.sqrt A + B ^ 2 / 4 by ring]
    linarith only [(abs_le_of_sq_le_sq' hsq (by positivity)).2]
  have hA_diff : |A - M2m2| ≤ ka * η * M2m2 := by
    have hp : |Pm1 * Pm - Mm1 * Mm| ≤ ka * η * (Mm1 * Mm) := by
      rw [show Pm1 * Pm - Mm1 * Mm = (Pm1 - Mm1) * Pm + Mm1 * (Pm - Mm) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hPm, abs_mul, abs_of_nonneg hMm1]
      exact (add_le_add (mul_le_mul hih_m1 hPm_le hPm (by positivity))
        (mul_le_mul_of_nonneg_left hih_m hMm1)).trans_eq (by dsimp only [ka]; ring)
    rw [show A - M2m2 = d * (Pm1 * Pm - Mm1 * Mm) / n by rw [← hM_even]; dsimp [A]; ring,
      abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hn]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hd) hn.le).trans_eq
      (by rw [← hM_even]; ring)
  let sM := Real.sqrt M2m2; have hsM_nn : 0 ≤ sM := Real.sqrt_nonneg _
  have hsM_sq : sM ^ 2 = M2m2 := Real.sq_sqrt hM2m2
  have hsqrtA : Real.sqrt A ≤ (1 + ka) * sM := (abs_le_of_sq_le_sq' (calc
    Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
    _ ≤ (1 + ka) * M2m2 := le_one_add_mul_of_abs_sub_le hM2m2 hka_pos.le hη_le hA_diff
    _ ≤ (1 + ka) ^ 2 * M2m2 := mul_le_mul_of_nonneg_right (by nlinarith only [hka_pos]) hM2m2
    _ = ((1 + ka) * sM) ^ 2 := by rw [← hsM_sq]; ring) (by positivity)).2
  have hB_le : B ≤ (1 + c2m) * η * sM := (abs_le_of_sq_le_sq' (calc
    B ^ 2 = lam ^ 2 * P2m := by simp [B, mul_pow, Real.sq_sqrt hP2m]
    _ ≤ lam ^ 2 * ((1 + c2m) * M2m) := mul_le_mul_of_nonneg_left hP2m_le (sq_nonneg _)
    _ = (1 + c2m) * (η ^ 2 * M2m2) := by rw [← hlam_sq]; ring
    _ ≤ (1 + c2m) ^ 2 * (η ^ 2 * M2m2) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hc2m]) (mul_nonneg (sq_nonneg η) hM2m2)
    _ = ((1 + c2m) * η * sM) ^ 2 := by rw [← hsM_sq]; ring) (by positivity)).2
  have hx_bd : x ≤ (2 + ka + c2m) * sM := by
    have hB_sM : B ≤ (1 + c2m) * sM := hB_le.trans <| by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη_le (by positivity : (0 : ℝ) ≤ 1 + c2m)) hsM_nn
    linarith only [hx_le, hsqrtA, hB_sM]
  have hBx : B * x ≤ (1 + c2m) * (2 + ka + c2m) * η * M2m2 :=
    (mul_le_mul hB_le hx_bd hx_nn (by positivity)).trans_eq (by rw [← hsM_sq]; ring)
  exact (((abs_sub_le P2m2 A M2m2).trans (add_le_add hrec' hA_diff)).trans
    (add_le_add_left hBx (ka * η * M2m2))).trans_eq (by dsimp only [ka]; ring)

private lemma abs_walkCount_sub_le_walkErrorConst (k : ℕ) {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNdlGraph G n d lam) (hd : 0 < d)
    (U : Finset V) (hU : lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ)) :
    |(walkCount G U k : ℝ) - (#U : ℝ) ^ (k + 1) * (d : ℝ) ^ k / (n : ℝ) ^ k| ≤
      walkErrorConst k * (lam * (n : ℝ) / ((d : ℝ) * (#U : ℝ))) *
        ((#U : ℝ) ^ (k + 1) * (d : ℝ) ^ k / (n : ℝ) ^ k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := hG.card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hU_pos : (0 : ℝ) < (#U : ℝ) := zero_lt_one.trans ((hG.one_lt_lam_mul_div hd).trans_le hU)
  let η : ℝ := lam * (n : ℝ) / ((d : ℝ) * (#U : ℝ))
  have hη_nn : 0 ≤ η := by have := hG.lam_nonneg; positivity
  have hη_le : η ≤ 1 := by
    rw [div_le_one (mul_pos hd_pos hU_pos)]; linarith [(div_le_iff₀ hd_pos).mp hU]
  let M : ℕ → ℝ := fun j ↦ (#U : ℝ) ^ (j + 1) * (d : ℝ) ^ j / (n : ℝ) ^ j
  have hM_nn : ∀ j : ℕ, 0 ≤ M j := fun j ↦ by positivity
  change |(walkCount G U k : ℝ) - M k| ≤ walkErrorConst k * η * M k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [walkCount_zero, show M 0 = (#U : ℝ) by simp [M], sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (walkErrorConst_pos 0).le hη_nn) hU_pos.le
    | 1 =>
      rw [walkCount_one_eq_edgeCountBetween]
      have hmix := hG.abs_edgeCountBetween_sub_le U U
      rw [Real.sqrt_mul_self hU_pos.le] at hmix
      have hlhs : (d : ℝ) / (n : ℝ) * (#U : ℝ) * (#U : ℝ) = M 1 := by
        simp only [M]; field_simp [hn_pos.ne']
      have hrhs : lam * (#U : ℝ) = walkErrorConst 1 * η * M 1 := by
        simp only [walkErrorConst, η, M]; field_simp [hn_pos.ne', hd_pos.ne', hU_pos.ne']
      rwa [hlhs, hrhs] at hmix
    | k + 2 =>
      by_cases hodd : (k + 2) % 2 = 1
      · let m : ℕ := (k + 1) / 2
        rw [show walkErrorConst (k + 2) =
            1 + walkErrorConst (2 * m) + walkErrorConst m * (2 + walkErrorConst m) by
          rw [walkErrorConst]; simp only [hodd, ↓reduceIte, m], show k + 2 = 2 * m + 1 by omega]
        refine odd_step_bound (Nat.cast_nonneg _) (hM_nn m) (hM_nn (2 * m)) hd_pos.le hn_pos
          hG.lam_nonneg hη_le (walkErrorConst_pos m) (walkErrorConst_pos (2 * m))
          (hG.abs_walkCount_odd_sub_le U m) (ih m (by omega)) (ih (2 * m) (by omega)) ?_ ?_
        · simp only [M]; field_simp [hn_pos.ne']; ring
        · simp only [η, M]; field_simp [hn_pos.ne', hd_pos.ne', hU_pos.ne']; ring
      · let m : ℕ := k / 2
        have hconst : walkErrorConst (k + 2) =
            (1 + walkErrorConst (2 * m)) *
              (2 + (walkErrorConst (m + 1) * (1 + walkErrorConst m) + walkErrorConst m) +
                walkErrorConst (2 * m)) +
              (walkErrorConst (m + 1) * (1 + walkErrorConst m) + walkErrorConst m) := by
          rw [walkErrorConst]; simp only [hodd, ↓reduceIte, m]
        have hrec := hG.abs_walkCount_even_sub_le U (k := m + 1) (Nat.succ_pos m)
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, show m + 1 - 1 = m by omega,
          show 2 * m + 2 - 2 = 2 * m by omega] at hrec
        rw [hconst, show k + 2 = 2 * m + 2 by omega]
        refine even_step_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (hM_nn m) (hM_nn (m + 1)) (hM_nn (2 * m)) (hM_nn (2 * m + 2))
          hd_pos.le hn_pos hG.lam_nonneg hη_nn hη_le (walkErrorConst_pos m)
          (walkErrorConst_pos (m + 1)) (walkErrorConst_pos (2 * m)) hrec
          (ih m (by omega)) (ih (m + 1) (by omega)) (ih (2 * m) (by omega)) ?_ ?_
        · simp only [M]; field_simp [hn_pos.ne']; ring
        · simp only [η, M]; field_simp [hn_pos.ne', hd_pos.ne', hU_pos.ne']; ring

/-- **Quantitative distribution of paths**: for every `k : ℕ`, there exists an absolute constant
`C > 0` (depending only on `k`) such that for every `(n, d, λ)`-graph `G` with `0 < d` on a
nonempty finite vertex set and every subset `U` with `λ n / d ≤ #U`,
`|P_k(U) - #U^{k+1} d^k / n^k| ≤ C (λ n / (d #U)) (#U^{k+1} d^k / n^k)`. -/
theorem exists_const_abs_walkCount_sub_le (k : ℕ) :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ},
      IsNdlGraph G n d lam → 0 < d → ∀ U : Finset V, lam * (n : ℝ) / (d : ℝ) ≤ (#U : ℝ) →
        |(walkCount G U k : ℝ) - (#U : ℝ) ^ (k + 1) * (d : ℝ) ^ k / (n : ℝ) ^ k| ≤
          C * (lam * (n : ℝ) / ((d : ℝ) * (#U : ℝ))) *
            ((#U : ℝ) ^ (k + 1) * (d : ℝ) ^ k / (n : ℝ) ^ k) :=
  ⟨walkErrorConst k, walkErrorConst_pos k, fun hG hd U hU ↦
    abs_walkCount_sub_le_walkErrorConst k hG hd U hU⟩

/-- **Asymptotic distribution of paths (`Filter.Tendsto` form)**: along any filter `l : Filter ι`,
for families of `(n_i, d_i, λ_i)`-graphs `G_i` with `0 < d_i`, eventually nonempty subsets `U_i`,
and `λ_i n_i / (d_i #U_i) → 0`, the path discrepancy is
`O((λ_i n_i / (d_i #U_i)) (#U_i^{k+1} d_i^k / n_i^k))`. -/
theorem walkCount_sub_isBigO {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} {n d : ι → ℕ} {lam : ι → ℝ}
    {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (hU : ∀ᶠ i in l, (U i).Nonempty)
    (htend : Filter.Tendsto (fun i ↦ lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ)))
      l (nhds 0)) (k : ℕ) :
    (fun i ↦ (walkCount (G i) (U i) k : ℝ) -
        (#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k) =O[l]
      (fun i ↦ (lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))) *
        ((#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k)) := by
  obtain ⟨C, -, hC⟩ := exists_const_abs_walkCount_sub_le k
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  have hev_lt : ∀ᶠ i in l, |lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))| < 1 := by
    filter_upwards [htend (Metric.ball_mem_nhds 0 zero_lt_one)] with i hi
    simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] using hi
  filter_upwards [hU, hev_lt] with i hi_ne hi_lt
  have hd_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
  have hU_pos : (0 : ℝ) < (#(U i) : ℝ) := Nat.cast_pos.mpr hi_ne.card_pos
  have hn_pos : (0 : ℝ) < (n i : ℝ) := (hG i).card_eq ▸ Nat.cast_pos.mpr Fintype.card_pos
  have hlam_nn : 0 ≤ lam i := (hG i).lam_nonneg
  have hle : lam i * (n i : ℝ) / (d i : ℝ) ≤ (#(U i) : ℝ) := by
    have h1 := (div_le_one (mul_pos hd_pos hU_pos)).mp ((le_abs_self _).trans hi_lt.le)
    rw [div_le_iff₀ hd_pos]; linarith
  have hrhs_nn : 0 ≤ (lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))) *
      ((#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn, ← mul_assoc]
  exact hC (hG i) (hd i) (U i) hle

/-- **Asymptotic distribution of paths (`IsLittleO` form)**: under `(λ_i n_i / d_i) =o[l] #U_i`,
eventual nonemptiness of `U_i` follows automatically from `1 < λ_i n_i / d_i`, yielding the
asymptotic `O(...)` error bound. -/
theorem walkCount_sub_isBigO_of_isLittleO {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)} {n d : ι → ℕ} {lam : ι → ℝ}
    {U : ∀ i, Finset (V i)} {l : Filter ι}
    (hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) (hd : ∀ i, 0 < d i)
    (ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[l] (fun i ↦ (#(U i) : ℝ))) (k : ℕ) :
    (fun i ↦ (walkCount (G i) (U i) k : ℝ) -
        (#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k) =O[l]
      (fun i ↦ (lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))) *
        ((#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k)) := by
  have hU : ∀ᶠ i in l, (U i).Nonempty := by
    filter_upwards [ho.bound zero_lt_one] with i hi
    have hgt : 1 < lam i * (n i : ℝ) / (d i : ℝ) := (hG i).one_lt_lam_mul_div (hd i)
    have h1 : lam i * (n i : ℝ) / (d i : ℝ) ≤ |(#(U i) : ℝ)| := by
      simpa only [Real.norm_eq_abs, one_mul] using (le_abs_self _).trans hi
    rw [abs_of_nonneg (Nat.cast_nonneg #(U i))] at h1
    exact card_pos.mp (Nat.cast_pos.mp (zero_lt_one.trans (hgt.trans_le h1)))
  exact walkCount_sub_isBigO hG hd hU (by simpa only [div_div] using ho.tendsto_div_nhds_zero) k

/-- Exact full-vertex walk count on a `d`-regular finite simple graph:
`walkCount G Finset.univ k = |V| * d ^ k`. -/
theorem walkCount_univ_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    walkCount G Finset.univ k = Fintype.card V * d ^ k := by
  have hnbhd : ∀ y : V, (G.neighborSet y).ncard = d := fun y ↦ by
    rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg y]
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : walkCount G univ (k + 1) = walkCount G univ k * d := by
      rw [walkCount_eq_sum_pinnedWalkCount, walkCount_eq_sum_pinnedWalkCount, sum_mul]
      refine sum_congr rfl fun x hx ↦ ?_
      calc ∑ z ∈ univ, pinnedWalkCount G univ (k + 1) x z
          = ∑ z ∈ univ, ∑ y ∈ univ, pinnedWalkCount G univ k x y * pinnedWalkCount G univ 1 y z :=
            sum_congr rfl fun z hz ↦ pinnedWalkCount_add_of_mem G hx hz k 1
        _ = ∑ y ∈ univ, pinnedWalkCount G univ k x y * ∑ z ∈ univ, pinnedWalkCount G univ 1 y z :=
            by rw [sum_comm]; exact sum_congr rfl fun y _ ↦ (mul_sum _ _ _).symm
        _ = (∑ y ∈ univ, pinnedWalkCount G univ k x y) * d := by
            rw [sum_mul]; refine sum_congr rfl fun y _ ↦ congrArg (_ * ·) ?_
            have h1 : (∑ z ∈ univ, pinnedWalkCount G univ 1 y z) =
                #(univ.filter fun z ↦ G.Adj y z) := by
              rw [card_filter]; exact sum_congr rfl fun z _ ↦ pinnedWalkCount_one G univ y z
            rw [h1, ← Set.ncard_coe_finset, ← hnbhd y]; congr 1; ext z; simp [G.mem_neighborSet]
    rw [hstep, ih, pow_succ, mul_assoc]

/-- Concrete intended-domain and zero-error witness on `paleyGraph (ZMod 5)`: `G` is a
`(5, 2, (√5 + 1) / 2)`-graph satisfying the threshold `λ n / d ≤ #univ` and `0 < λ n / (d #univ)`,
while for every `k : ℕ` the discrepancy `P_k(univ) - #univ^{k+1} d^k / n^k` vanishes identically. -/
theorem paleyGraph_zmod_five_walkCount_univ_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let G := paleyGraph (ZMod 5) (by decide)
    let lam : ℝ := (Real.sqrt 5 + 1) / 2
    let U : Finset (ZMod 5) := Finset.univ
    IsNdlGraph G 5 2 lam ∧ lam * (5 : ℝ) / (2 : ℝ) ≤ (#U : ℝ) ∧
      0 < lam * (5 : ℝ) / ((2 : ℝ) * (#U : ℝ)) ∧
      ∀ k : ℕ, (walkCount G U k : ℝ) - (#U : ℝ) ^ (k + 1) * (2 : ℝ) ^ k / (5 : ℝ) ^ k = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let G := paleyGraph (ZMod 5) (by decide); let lam : ℝ := (Real.sqrt 5 + 1) / 2
  let U : Finset (ZMod 5) := Finset.univ
  have hG : IsNdlGraph G 5 2 lam := isNdlGraph_paleyGraph_zmod (p := 5) rfl
  have hcard : (#U : ℝ) = 5 := by simp [U]
  have hsqrt5_lt : Real.sqrt 5 < 3 := (abs_lt_of_sq_lt_sq'
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2)
    (by norm_num)).2
  have hlam_pos : 0 < lam := by positivity
  refine ⟨hG, by rw [hcard]; linarith [show lam = (Real.sqrt 5 + 1) / 2 from rfl],
    by rw [hcard]; positivity, fun k ↦ ?_⟩
  classical
  have hw : walkCount G U k = 5 * 2 ^ k := by
    simpa [U] using walkCount_univ_of_isRegularOfDegree hG.isRegularOfDegree k
  rw [hw, hcard]; push_cast; field_simp; ring

/-- Exact length-`1` walk count on `Finset.univ.erase v₀` in a `d`-regular finite simple graph:
deleting one vertex removes its `d` outgoing and `d` incoming directed edges (`G` is loopless),
so `walkCount G (Finset.univ.erase v₀) 1 + 2 * d = Fintype.card V * d`. -/
theorem walkCount_erase_one_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [LocallyFinite G] {d : ℕ} (hreg : G.IsRegularOfDegree d) (v₀ : V) :
    walkCount G (Finset.univ.erase v₀) 1 + 2 * d = Fintype.card V * d := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  have hrow : ∀ x : V, (∑ y ∈ univ, if G.Adj x y then (1 : ℕ) else 0) = d := fun x ↦ by
    rw [← card_filter, show univ.filter (G.Adj x) = G.neighborFinset x by ext y; simp,
      G.card_neighborFinset_eq_degree, hreg x]
  have hcol : (∑ x ∈ univ.erase v₀, if G.Adj x v₀ then (1 : ℕ) else 0) = d := by
    have h1 := add_sum_erase univ (fun x ↦ if G.Adj x v₀ then (1 : ℕ) else 0) (mem_univ v₀)
    simp only [G.loopless.irrefl v₀, ↓reduceIte, zero_add] at h1
    exact h1.trans (by simpa only [G.adj_comm] using hrow v₀)
  have htot : (∑ x ∈ univ, ∑ y ∈ univ, if G.Adj x y then (1 : ℕ) else 0) =
      Fintype.card V * d := by simp [hrow]
  rw [← add_sum_erase univ (fun x ↦ ∑ y ∈ univ, if G.Adj x y then (1 : ℕ) else 0) (mem_univ v₀),
    hrow v₀] at htot
  have hsplit : (∑ x ∈ univ.erase v₀, ∑ y ∈ univ, if G.Adj x y then (1 : ℕ) else 0) =
      d + walkCount G (univ.erase v₀) 1 := by
    rw [← hcol, walkCount_eq_sum_pinnedWalkCount, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← add_sum_erase univ (fun y ↦ if G.Adj x y then (1 : ℕ) else 0) (mem_univ v₀)]
    exact congrArg ((if G.Adj x v₀ then 1 else 0) + ·)
      (sum_congr rfl fun y _ ↦ (pinnedWalkCount_one G (univ.erase v₀) x y).symm)
  omega

/-- For any prime `p` with `p % 4 = 1` and any nonzero `k : ℕ`, the cardinality `p ^ k` of
`GaloisField p k` is congruent to `1` modulo `4`. -/
theorem card_galoisField_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) {k : ℕ}
    (hk : k ≠ 0) [Fintype (GaloisField p k)] : Fintype.card (GaloisField p k) % 4 = 1 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk, Nat.pow_mod, hp, one_pow]; rfl

private lemma nat_add_one_sq_le_five_pow_add_two (i : ℕ) :
    ((i : ℝ) + 1) ^ 2 ≤ (5 : ℝ) ^ (i + 2) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [Nat.cast_succ, show i + 1 + 2 = (i + 2) + 1 by omega, pow_succ (5 : ℝ) (i + 2)]; nlinarith

private lemma paleyGraph_galoisField_isLittleO {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 1) [∀ i : ℕ, Fintype (GaloisField p (i + 2))]
    {U : ∀ i : ℕ, Finset (GaloisField p (i + 2))}
    (hU : ∀ i : ℕ, Fintype.card (GaloisField p (i + 2)) - 1 ≤ #(U i)) :
    (fun i ↦ ((Real.sqrt (Fintype.card (GaloisField p (i + 2))) + 1) / 2) *
        (Fintype.card (GaloisField p (i + 2)) : ℝ) /
        (((Fintype.card (GaloisField p (i + 2)) - 1) / 2 : ℕ) : ℝ)) =o[Filter.atTop]
      (fun i ↦ (#(U i) : ℝ)) := by
  let n : ℕ → ℕ := fun i ↦ Fintype.card (GaloisField p (i + 2))
  let d : ℕ → ℕ := fun i ↦ (n i - 1) / 2; let lam : ℕ → ℝ := fun i ↦ (Real.sqrt (n i) + 1) / 2
  have hn_eq : ∀ i, n i = p ^ (i + 2) := fun i ↦ by
    dsimp only [n]; rw [← Nat.card_eq_fintype_card, GaloisField.card p (i + 2) (by omega)]
  have hn_ge25 : ∀ i, 25 ≤ n i := fun i ↦ by
    rw [hn_eq i]; exact (Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_add_left 2 i)).trans
      (Nat.pow_le_pow_left hp5 (i + 2))
  have hcard : ∀ i, n i % 4 = 1 :=
    fun i ↦ card_galoisField_mod_four_eq_one hp4 (Nat.succ_ne_zero (i + 1))
  have hU_ge : ∀ i, (n i : ℝ) - 1 ≤ (#(U i) : ℝ) := fun i ↦ by
    have h1 : ((n i - 1 : ℕ) : ℝ) ≤ (#(U i) : ℝ) := Nat.cast_le.mpr (hU i)
    rwa [Nat.cast_sub (by have := hn_ge25 i; omega), Nat.cast_one] at h1
  change (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[Filter.atTop] (fun i ↦ (#(U i) : ℝ))
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Filter.Tendsto (fun i : ℕ ↦ (8 : ℝ) / ((i : ℝ) + 1)) Filter.atTop (nhds 0) from
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop))
      (fun i ↦ by dsimp only [lam]; positivity) (fun i ↦ ?_)
    have hni_ge : (25 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn_ge25 i
    have hdi_real : 2 * (d i : ℝ) = (n i : ℝ) - 1 := by
      have hdi_mul : 2 * d i = n i - 1 := by
        dsimp only [d]; have := hcard i; have := hn_ge25 i; omega
      simpa [Nat.cast_sub (by have := hn_ge25 i; omega : 1 ≤ n i)] using
        congrArg (Nat.cast (R := ℝ)) hdi_mul
    have hUi := hU_ge i
    have hsqrt_ge1 : 1 ≤ Real.sqrt (n i : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
    have hlam_le : lam i ≤ Real.sqrt (n i : ℝ) := by dsimp only [lam]; linarith
    have hsqrt_ge_i : (i : ℝ) + 1 ≤ Real.sqrt (n i : ℝ) := (abs_le_of_sq_le_sq' (by
      rw [Real.sq_sqrt (by linarith), hn_eq i, Nat.cast_pow]
      exact (nat_add_one_sq_le_five_pow_add_two i).trans
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp5) (i + 2)))
      (Real.sqrt_nonneg _)).2
    have hprod_le : lam i * ((i : ℝ) + 1) ≤ (n i : ℝ) :=
      (mul_le_mul hlam_le hsqrt_ge_i (by positivity) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (by linarith))
    rw [div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [show 0 ≤ lam i from by dsimp only [lam]; positivity]
  · refine Filter.Eventually.of_forall fun i h0 ↦ ?_
    have hni_ge : (25 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn_ge25 i
    linarith [hU_ge i]

/-- Asymptotic counterexample on `G_i = paleyGraph (GaloisField 5 (i + 2))` with
`U_i = Finset.univ` along `Filter.atTop`: all standing hypotheses of the path-distribution
bound hold (`IsNdlGraph`, `0 < d_i`, and `(λ_i n_i / d_i) =o[Filter.atTop] #U_i`), yet for every
`k : ℕ` the discrepancy `P_k(U_i) - #U_i^{k+1} d_i^k / n_i^k` vanishes identically and therefore
is NOT `=Θ[Filter.atTop]` of `(λ_i n_i / (d_i #U_i)) (#U_i^{k+1} d_i^k / n_i^k)`. -/
theorem paleyGraph_galoisField_five_walkCount_not_isTheta :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : ∀ i : ℕ, Fintype (GaloisField 5 (i + 2)) := fun _ ↦ Fintype.ofFinite _
    let hcard : ∀ i : ℕ, Fintype.card (GaloisField 5 (i + 2)) % 4 = 1 :=
      fun i ↦ card_galoisField_mod_four_eq_one rfl (Nat.succ_ne_zero (i + 1))
    let G : ∀ i : ℕ, SimpleGraph (GaloisField 5 (i + 2)) :=
      fun i ↦ paleyGraph (GaloisField 5 (i + 2)) (hcard i)
    let n : ℕ → ℕ := fun i ↦ Fintype.card (GaloisField 5 (i + 2))
    let d : ℕ → ℕ := fun i ↦ (n i - 1) / 2; let lam : ℕ → ℝ := fun i ↦ (Real.sqrt (n i) + 1) / 2
    let U : ∀ i : ℕ, Finset (GaloisField 5 (i + 2)) := fun _ ↦ Finset.univ
    (∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) ∧ (∀ i, 0 < d i) ∧
      ((fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[Filter.atTop] (fun i ↦ (#(U i) : ℝ))) ∧
      (∀ k : ℕ,
        ¬ ((fun i ↦ (walkCount (G i) (U i) k : ℝ) -
              (#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k) =Θ[Filter.atTop]
            (fun i ↦ (lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))) *
              ((#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k)))) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : ∀ i : ℕ, Fintype (GaloisField 5 (i + 2)) := fun _ ↦ Fintype.ofFinite _
  let hcard : ∀ i : ℕ, Fintype.card (GaloisField 5 (i + 2)) % 4 = 1 :=
    fun i ↦ card_galoisField_mod_four_eq_one rfl (Nat.succ_ne_zero (i + 1))
  let G : ∀ i : ℕ, SimpleGraph (GaloisField 5 (i + 2)) :=
    fun i ↦ paleyGraph (GaloisField 5 (i + 2)) (hcard i)
  let n : ℕ → ℕ := fun i ↦ Fintype.card (GaloisField 5 (i + 2))
  let d : ℕ → ℕ := fun i ↦ (n i - 1) / 2; let lam : ℕ → ℝ := fun i ↦ (Real.sqrt (n i) + 1) / 2
  let U : ∀ i : ℕ, Finset (GaloisField 5 (i + 2)) := fun _ ↦ Finset.univ
  have hn_ge25 : ∀ i, 25 ≤ n i := fun i ↦ by
    dsimp only [n]; rw [← Nat.card_eq_fintype_card, GaloisField.card 5 (i + 2) (by omega)]
    exact Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_add_left 2 i)
  have hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i) := fun i ↦ isNdlGraph_paleyGraph (hcard i)
  have hd : ∀ i, 0 < d i := fun i ↦ by dsimp only [d]; have := hn_ge25 i; omega
  have ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[Filter.atTop] (fun i ↦ (#(U i) : ℝ)) :=
    paleyGraph_galoisField_isLittleO le_rfl rfl fun i ↦ by simp [U]
  refine ⟨hG, hd, ho, fun k hΘ ↦ ?_⟩
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hΘ.isBigO_symm; obtain ⟨i, hi⟩ := hc.exists
  have hn_pos : (0 : ℝ) < (n i : ℝ) := by have := hn_ge25 i; exact_mod_cast (by omega : 0 < n i)
  have hd_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
  have hlam_pos : 0 < lam i := by dsimp only [lam]; positivity
  have hU_eq : (#(U i) : ℝ) = (n i : ℝ) := by simp [U, n]
  have herr_zero : (walkCount (G i) (U i) k : ℝ) -
      (#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k = 0 := by
    classical
    have hw : walkCount (G i) (U i) k = n i * (d i) ^ k := by
      simpa [U, n] using walkCount_univ_of_isRegularOfDegree (hG i).isRegularOfDegree k
    rw [hw, hU_eq]; push_cast; field_simp [hn_pos.ne']; ring
  have hrhs_pos : 0 < (lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))) *
      ((#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k) := by rw [hU_eq]; positivity
  rw [herr_zero, norm_zero, mul_zero, Real.norm_eq_abs, abs_of_pos hrhs_pos] at hi; linarith

/-- Intended-domain proper-subset asymptotic witness for `walkCount_sub_isBigO_of_isLittleO` on
`G_i = paleyGraph (GaloisField 5 (i + 2))` with `U_i = Finset.univ.erase 0`
(`U_i ≠ Finset.univ`, `#U_i = 5^{i+2} - 1`): all hypotheses hold along `Filter.atTop`, the
asymptotic `O(...)` path bound holds for every `k : ℕ`, and at `k = 1` the discrepancy equals
`-d_i / n_i ≠ 0` for every `i : ℕ`. -/
theorem paleyGraph_galoisField_five_walkCount_erase_zero_witness :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : ∀ i : ℕ, Fintype (GaloisField 5 (i + 2)) := fun _ ↦ Fintype.ofFinite _
    let _ : ∀ i : ℕ, DecidableEq (GaloisField 5 (i + 2)) := fun _ ↦ Classical.decEq _
    let hcard : ∀ i : ℕ, Fintype.card (GaloisField 5 (i + 2)) % 4 = 1 :=
      fun i ↦ card_galoisField_mod_four_eq_one rfl (Nat.succ_ne_zero (i + 1))
    let G : ∀ i : ℕ, SimpleGraph (GaloisField 5 (i + 2)) :=
      fun i ↦ paleyGraph (GaloisField 5 (i + 2)) (hcard i)
    let n : ℕ → ℕ := fun i ↦ Fintype.card (GaloisField 5 (i + 2))
    let d : ℕ → ℕ := fun i ↦ (n i - 1) / 2; let lam : ℕ → ℝ := fun i ↦ (Real.sqrt (n i) + 1) / 2
    let U : ∀ i : ℕ, Finset (GaloisField 5 (i + 2)) := fun _ ↦ Finset.univ.erase 0
    (∀ i, IsNdlGraph (G i) (n i) (d i) (lam i)) ∧ (∀ i, 0 < d i) ∧ (∀ i, U i ≠ Finset.univ) ∧
      ((fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[Filter.atTop] (fun i ↦ (#(U i) : ℝ))) ∧
      (∀ i, (walkCount (G i) (U i) 1 : ℝ) -
          (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ) ≠ 0) ∧
      (∀ k : ℕ,
        (fun i ↦ (walkCount (G i) (U i) k : ℝ) -
            (#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k) =O[Filter.atTop]
          (fun i ↦ (lam i * (n i : ℝ) / ((d i : ℝ) * (#(U i) : ℝ))) *
            ((#(U i) : ℝ) ^ (k + 1) * (d i : ℝ) ^ k / (n i : ℝ) ^ k))) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : ∀ i : ℕ, Fintype (GaloisField 5 (i + 2)) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ i : ℕ, DecidableEq (GaloisField 5 (i + 2)) := fun _ ↦ Classical.decEq _
  let hcard : ∀ i : ℕ, Fintype.card (GaloisField 5 (i + 2)) % 4 = 1 :=
    fun i ↦ card_galoisField_mod_four_eq_one rfl (Nat.succ_ne_zero (i + 1))
  let G : ∀ i : ℕ, SimpleGraph (GaloisField 5 (i + 2)) :=
    fun i ↦ paleyGraph (GaloisField 5 (i + 2)) (hcard i)
  let n : ℕ → ℕ := fun i ↦ Fintype.card (GaloisField 5 (i + 2))
  let d : ℕ → ℕ := fun i ↦ (n i - 1) / 2; let lam : ℕ → ℝ := fun i ↦ (Real.sqrt (n i) + 1) / 2
  let U : ∀ i : ℕ, Finset (GaloisField 5 (i + 2)) := fun _ ↦ Finset.univ.erase 0
  have hn_ge25 : ∀ i, 25 ≤ n i := fun i ↦ by
    dsimp only [n]; rw [← Nat.card_eq_fintype_card, GaloisField.card 5 (i + 2) (by omega)]
    exact Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.le_add_left 2 i)
  have hG : ∀ i, IsNdlGraph (G i) (n i) (d i) (lam i) := fun i ↦ isNdlGraph_paleyGraph (hcard i)
  have hd : ∀ i, 0 < d i := fun i ↦ by dsimp only [d]; have := hn_ge25 i; omega
  have hU_ne : ∀ i, U i ≠ Finset.univ := fun i hU_eq ↦
    notMem_erase 0 Finset.univ (hU_eq ▸ mem_univ (0 : GaloisField 5 (i + 2)))
  have hU_card : ∀ i, #(U i) = n i - 1 := fun i ↦ by
    dsimp only [U, n]; rw [card_erase_of_mem (mem_univ 0), card_univ]
  have ho : (fun i ↦ lam i * (n i : ℝ) / (d i : ℝ)) =o[Filter.atTop] (fun i ↦ (#(U i) : ℝ)) :=
    paleyGraph_galoisField_isLittleO le_rfl rfl fun i ↦ (hU_card i).ge
  refine ⟨hG, hd, hU_ne, ho, fun i ↦ ?_, fun k ↦ walkCount_sub_isBigO_of_isLittleO hG hd ho k⟩
  let _ : LocallyFinite (G i) := fun _ ↦ Fintype.ofFinite _
  have hw_real : (walkCount (G i) (U i) 1 : ℝ) + 2 * (d i : ℝ) = (n i : ℝ) * (d i : ℝ) := by
    exact_mod_cast walkCount_erase_one_of_isRegularOfDegree (hG i).isRegularOfDegree
      (0 : GaloisField 5 (i + 2))
  have hU_real : (#(U i) : ℝ) = (n i : ℝ) - 1 := by
    rw [hU_card i, Nat.cast_sub (by have := hn_ge25 i; omega), Nat.cast_one]
  have hn_pos : (0 : ℝ) < (n i : ℝ) := by have := hn_ge25 i; exact_mod_cast (by omega : 0 < n i)
  have hd_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd i)
  have hdiff : (walkCount (G i) (U i) 1 : ℝ) - (#(U i) : ℝ) ^ 2 * (d i : ℝ) / (n i : ℝ) =
      -((d i : ℝ) / (n i : ℝ)) := by
    rw [show (walkCount (G i) (U i) 1 : ℝ) = (n i : ℝ) * (d i : ℝ) - 2 * (d i : ℝ) by linarith,
      hU_real]
    field_simp [hn_pos.ne']; ring
  rw [hdiff]; exact neg_ne_zero.mpr (div_pos hd_pos hn_pos).ne'

end PathDistribution

end Papers.arxiv_2208_04399
