module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Thankachy, Elias John Thomas, Ullas
   Chandran, James Tuite, Gabriele Di Stefano, Grahame Erskine, "On the Vertex Position Number
   of Graphs", arXiv:2209.00359, https://arxiv.org/abs/2209.00359. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00359.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Separating Graph $G(r)$ for $\mathrm{vp}^-$, $\mathrm{gp}$, and $\mathrm{vp}$

Formalization of Figure 2.2 and Lemma 2.3 (lines 287–508 of
`main.tex`, Thankachy, Thomas, Chandran, Tuite, Di Stefano, and
Erskine, `arXiv:2209.00359`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_00359.SepVertex`, `Papers.arxiv_2209_00359.sepGraph`: the graph $G(r)$
  on $7r + 1$ vertices (`none` for $x$ and `some (i, j)` for $u_{i+1,j+1}$).
- `Papers.arxiv_2209_00359.sepGraph_connected`: connectedness of $G(r)$ for $r \ge 3$.
- `Papers.arxiv_2209_00359.lowerVertexPositionNum_sepGraph`: $\mathrm{vp}^-(G(r)) = r$ for
  $r \ge 3$ (attained at $x$).
- `Papers.arxiv_2209_00359.generalPositionNum_sepGraph`: $\mathrm{gp}(G(r)) = 2r$ for $r \ge 3$.
- `Papers.arxiv_2209_00359.upperVertexPositionNum_sepGraph`: $\mathrm{vp}(G(r)) = 6r - 4$ for
  $r \ge 3$ (attained at $u_{4,1}$).

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

/-! ### 1. Construction and Basic Properties of $G(r)$ (`Figure 2.2`) -/

section Definition

/-- Vertex set of $G(r)$: `none` represents $x$, and `some (i, j)` represents $u_{i+1, j+1}$
for $0 \le i \le 6$ and $0 \le j < r$. -/
abbrev SepVertex (r : ℕ) := Option (Fin 7 × Fin r)

/-- Spine coordinates `(i, j)` corresponding to $u_{3,1}, u_{4,1}, u_{5,1}$. -/
def isSpineCoord {r : ℕ} (i : Fin 7) (j : Fin r) : Prop :=
  j.val = 0 ∧ (i.val = 2 ∨ i.val = 3 ∨ i.val = 4)

instance instDecidableIsSpineCoord {r : ℕ} (i : Fin 7) (j : Fin r) :
    Decidable (isSpineCoord i j) :=
  inferInstanceAs (Decidable (j.val = 0 ∧ (i.val = 2 ∨ i.val = 3 ∨ i.val = 4)))

/-- Adjacency relation of $G(r)$. -/
def sepAdj (r : ℕ) : SepVertex r → SepVertex r → Prop
  | none, none => False
  | none, some (i, _) => i.val = 0
  | some (i, _), none => i.val = 0
  | some (i, j), some (i', j') =>
    if isSpineCoord i j ∨ isSpineCoord i' j' then
      j.val = 0 ∧ j'.val = 0 ∧ (i.val + 1 = i'.val ∨ i'.val + 1 = i.val)
    else
      (i = i' ∧ j ≠ j') ∨ i.val + 1 = i'.val ∨ i'.val + 1 = i.val

instance instDecidableSepAdj (r : ℕ) : DecidableRel (sepAdj r)
  | none, none => isFalse id
  | none, some (i, _) => inferInstanceAs (Decidable (i.val = 0))
  | some (i, _), none => inferInstanceAs (Decidable (i.val = 0))
  | some (i, j), some (i', j') => by unfold sepAdj; infer_instance

/-- The graph $G(r)$ of Figure 2.2. -/
def sepGraph (r : ℕ) : SimpleGraph (SepVertex r) where
  Adj := sepAdj r
  symm := ⟨fun {u v} h ↦ by
    cases u with
    | none => cases v with | none => exact False.elim h | some _ => exact h
    | some a =>
      rcases a with ⟨i, j⟩
      cases v with
      | none => exact h
      | some b =>
        rcases b with ⟨i', j'⟩
        dsimp only [sepAdj] at h ⊢
        split_ifs at h ⊢ with h1 h2 h2
        · exact ⟨h.2.1, h.1, h.2.2.symm⟩
        · exact False.elim (h2 h1.symm)
        · exact False.elim (h1 h2.symm)
        · rcases h with ⟨rfl, hj⟩ | hstep
          · exact Or.inl ⟨rfl, hj.symm⟩
          · exact Or.inr hstep.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some a => rcases a with ⟨i, j⟩; dsimp only [sepAdj] at h; split_ifs at h <;> omega⟩

instance instDecidableRelSepGraphAdj (r : ℕ) : DecidableRel (sepGraph r).Adj :=
  fun u v ↦ instDecidableSepAdj r u v

lemma card_sepVertex (r : ℕ) : Fintype.card (SepVertex r) = 7 * r + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, add_comm]

@[simp]
lemma sepGraph_adj_none_some (r : ℕ) (i : Fin 7) (j : Fin r) :
    (sepGraph r).Adj none (some (i, j)) ↔ i.val = 0 := Iff.rfl

@[simp]
lemma sepGraph_adj_some_none (r : ℕ) (i : Fin 7) (j : Fin r) :
    (sepGraph r).Adj (some (i, j)) none ↔ i.val = 0 := Iff.rfl

lemma sepGraph_adj_col {r : ℕ} (j : Fin r) {i i' : Fin 7}
    (h : i.val + 1 = i'.val ∨ i'.val + 1 = i.val) :
    (sepGraph r).Adj (some (i, j)) (some (i', j)) := by
  change sepAdj r (some (i, j)) (some (i', j))
  dsimp only [sepAdj]
  split_ifs with hs
  · rcases hs with ⟨hj, _⟩ | ⟨hj, _⟩ <;> exact ⟨hj, hj, h⟩
  · exact Or.inr h

lemma sepGraph_adj_nonspine {r : ℕ} {i i' : Fin 7} {j j' : Fin r}
    (hi : ¬ isSpineCoord i j) (hi' : ¬ isSpineCoord i' j')
    (h : (i = i' ∧ j ≠ j') ∨ i.val + 1 = i'.val ∨ i'.val + 1 = i.val) :
    (sepGraph r).Adj (some (i, j)) (some (i', j')) := by
  change sepAdj r (some (i, j)) (some (i', j'))
  dsimp only [sepAdj]
  split_ifs with hs
  · exact False.elim (Or.elim hs hi hi')
  · exact h

end Definition

/-! ### 2. Layer Metric, Geodesics, and Spine Exit Bounds -/

section Metric

lemma walk_dist_le {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    G.dist u v ≤ p.length := by
  have h1 : (G.dist u v : ℕ∞) ≤ p.length := by
    rw [Reachable.coe_dist_eq_edist ⟨p⟩]; exact Walk.edist_le p
  exact Nat.cast_le.mp h1

/-- Layer index: `0` for `none`, and `i.val + 1` for `some (i, j)`. -/
def sepLayer {r : ℕ} : SepVertex r → ℕ
  | none => 0
  | some (i, _) => i.val + 1

lemma sepLayer_diff_le_one_of_adj {r : ℕ} {u v : SepVertex r} (h : (sepGraph r).Adj u v) :
    Int.natAbs ((sepLayer u : ℤ) - (sepLayer v : ℤ)) ≤ 1 := by
  change sepAdj r u v at h
  cases u with
  | none => cases v with
    | none => exact False.elim h
    | some b => rcases b with ⟨i', j'⟩; dsimp only [sepAdj] at h; simp only [sepLayer]; omega
  | some a =>
    rcases a with ⟨i, j⟩
    cases v with
    | none => dsimp only [sepAdj] at h; simp only [sepLayer]; omega
    | some b =>
      rcases b with ⟨i', j'⟩
      dsimp only [sepAdj] at h; simp only [sepLayer]
      split_ifs at h
      · omega
      · rcases h with ⟨rfl, _⟩ | h1 | h2 <;> omega

lemma sepLayer_diff_le_length {r : ℕ} {u v : SepVertex r} (p : (sepGraph r).Walk u v) :
    Int.natAbs ((sepLayer u : ℤ) - (sepLayer v : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons _ _ _ hadj _ ih =>
    have h1 := sepLayer_diff_le_one_of_adj hadj; dsimp only [Walk.length]; omega

lemma sepLayer_diff_le_dist {r : ℕ} {u v : SepVertex r} (hr : (sepGraph r).Reachable u v) :
    Int.natAbs ((sepLayer u : ℤ) - (sepLayer v : ℤ)) ≤ (sepGraph r).dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]; exact sepLayer_diff_le_length p

lemma isGeodesic_of_length_eq_sepLayer_diff {r : ℕ} {u v : SepVertex r}
    (p : (sepGraph r).Walk u v)
    (hlen : p.length = Int.natAbs ((sepLayer u : ℤ) - (sepLayer v : ℤ))) :
    p.IsGeodesic := by
  apply le_antisymm _ (walk_dist_le p)
  rw [hlen]; exact sepLayer_diff_le_dist ⟨p⟩

/-- Geodesic walk from `none` down column `j` to `some (⟨k, hk⟩, j)`. -/
def colWalk (r : ℕ) (j : Fin r) : (k : ℕ) → (hk : k < 7) →
    (sepGraph r).Walk none (some (⟨k, hk⟩, j))
  | 0, _ => Walk.cons (by simp) Walk.nil
  | k + 1, hk =>
    (colWalk r j k (by omega)).append (Walk.cons (sepGraph_adj_col j (Or.inl rfl)) Walk.nil)

lemma colWalk_length (r : ℕ) (j : Fin r) (k : ℕ) (hk : k < 7) :
    (colWalk r j k hk).length = k + 1 := by
  induction k with | zero => rfl | succ k ih => simp [colWalk, ih]

lemma colWalk_isGeodesic (r : ℕ) (j : Fin r) (k : ℕ) (hk : k < 7) :
    (colWalk r j k hk).IsGeodesic := by
  apply isGeodesic_of_length_eq_sepLayer_diff
  rw [colWalk_length]; simp only [sepLayer]; omega

lemma mem_colWalk_support (r : ℕ) (j : Fin r) {k₁ k₂ : ℕ} (hk₂ : k₂ < 7) (h : k₁ ≤ k₂) :
    some (⟨k₁, by omega⟩, j) ∈ (colWalk r j k₂ hk₂).support := by
  induction k₂ with
  | zero =>
    have hk₁ : k₁ = 0 := by omega
    subst hk₁
    simp [colWalk]
  | succ k₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact Walk.end_mem_support _
    · simp only [colWalk, Walk.support_append, List.mem_append]
      exact Or.inl (ih (by omega) (by omega))

/-- Subsegment walk along column `j` from `i₁` to `i₁ + k`. -/
def colSegWalk (r : ℕ) (j : Fin r) (i₁ : Fin 7) : (k : ℕ) → (hk : i₁.val + k < 7) →
    (sepGraph r).Walk (some (i₁, j)) (some (⟨i₁.val + k, hk⟩, j))
  | 0, _ => Walk.nil
  | k + 1, hk =>
    (colSegWalk r j i₁ k (by omega)).append (Walk.cons (sepGraph_adj_col j (Or.inl rfl)) Walk.nil)

lemma colSegWalk_length (r : ℕ) (j : Fin r) (i₁ : Fin 7) (k : ℕ) (hk : i₁.val + k < 7) :
    (colSegWalk r j i₁ k hk).length = k := by
  induction k with | zero => rfl | succ k ih => simp [colSegWalk, ih]

lemma colSegWalk_isGeodesic (r : ℕ) (j : Fin r) (i₁ : Fin 7) (k : ℕ) (hk : i₁.val + k < 7) :
    (colSegWalk r j i₁ k hk).IsGeodesic := by
  apply isGeodesic_of_length_eq_sepLayer_diff
  rw [colSegWalk_length]; simp only [sepLayer]; omega

lemma mem_colSegWalk_support (r : ℕ) (j : Fin r) (i₁ : Fin 7) {m k : ℕ}
    (hk : i₁.val + k < 7) (hm : m ≤ k) :
    some (⟨i₁.val + m, by omega⟩, j) ∈ (colSegWalk r j i₁ k hk).support := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [colSegWalk]
  | succ k ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact Walk.end_mem_support _
    · simp only [colSegWalk, Walk.support_append, List.mem_append]
      exact Or.inl (ih (by omega) (by omega))

/-- Predicate asserting that a vertex lies on the deleted-edge spine
`{u_{3,1}, u_{4,1}, u_{5,1}}`. -/
def isSpineVertex {r : ℕ} : SepVertex r → Prop
  | none => False
  | some (i, j) => isSpineCoord i j

/-- Lower bound on any walk exiting the spine `{u_{3,1}, u_{4,1}, u_{5,1}}` to a non-spine
vertex `w`: it must pass through `u_{2,1}` (`layer = 2`) or `u_{6,1}` (`layer = 6`). -/
lemma walk_from_spine_bound {r : ℕ} {i : Fin 7} {j : Fin r} (hsp : isSpineCoord i j)
    {w : SepVertex r} (hw : ¬ isSpineVertex w)
    (p : (sepGraph r).Walk (some (i, j)) w) :
    ((i.val - 1) + Int.natAbs (2 - (sepLayer w : ℤ)) ≤ p.length) ∨
    ((5 - i.val) + Int.natAbs (6 - (sepLayer w : ℤ)) ≤ p.length) := by
  suffices hgen : ∀ (u : SepVertex r) (hu : isSpineVertex u)
      (q : (sepGraph r).Walk u w),
      match u with
      | none => False
      | some (i₀, _) =>
        ((i₀.val - 1) + Int.natAbs (2 - (sepLayer w : ℤ)) ≤ q.length) ∨
        ((5 - i₀.val) + Int.natAbs (6 - (sepLayer w : ℤ)) ≤ q.length) from
    hgen (some (i, j)) hsp p
  intro u hu q; clear p
  induction q with
  | nil => exact False.elim (hw hu)
  | @cons u u' w' hadj q ih =>
    cases u with
    | none => exact False.elim hu
    | some a =>
      rcases a with ⟨i₀, j₀⟩; rcases hu with ⟨hj₀, hi₀⟩
      cases u' with
      | none => change sepAdj r (some (i₀, j₀)) none at hadj; dsimp only [sepAdj] at hadj; omega
      | some b =>
        rcases b with ⟨i₁, j₁⟩
        change sepAdj r (some (i₀, j₀)) (some (i₁, j₁)) at hadj
        dsimp only [sepAdj] at hadj
        split_ifs at hadj with hcond
        · have hadj' : j₁.val = 0 ∧ (i₀.val + 1 = i₁.val ∨ i₁.val + 1 = i₀.val) := hadj.2
          by_cases hu' : isSpineVertex (some (i₁, j₁))
          · have ih' := ih hw hu'; dsimp only [Walk.length] at ih' ⊢
            rcases hu' with ⟨_, hi₁⟩; omega
          · have hql := sepLayer_diff_le_length q
            have hlayer1 : sepLayer (some (i₁, j₁)) = i₁.val + 1 := rfl
            rw [hlayer1] at hql
            dsimp only [Walk.length]
            simp only [isSpineVertex, isSpineCoord] at hu'
            omega
        · exact False.elim (hcond (Or.inl ⟨hj₀, hi₀⟩))

end Metric

/-! ### 3. Connectivity and Minimum Vertex Position Number ($\mathrm{vp}^-(G(r)) = r$) -/

section ConnectivityAndLower

/-- Lemma 2.3 (connectivity): $G(r)$ is connected for all $r \ge 3$. -/
theorem sepGraph_connected (r : ℕ) (hr : 3 ≤ r) : (sepGraph r).Connected := by
  let j₁ : Fin r := ⟨1, by omega⟩
  have hreach_none : ∀ v : SepVertex r, (sepGraph r).Reachable none v := by
    intro v
    cases v with
    | none => exact Reachable.refl none
    | some a =>
      rcases a with ⟨i, j⟩
      by_cases hj0 : j.val = 0
      · exact ⟨colWalk r j i.val i.isLt⟩
      · by_cases hi0 : i.val = 0
        · have hi_eq : (⟨0, by decide⟩ : Fin 7) = i := Fin.ext hi0.symm
          exact ⟨hi_eq ▸ colWalk r j 0 (by decide)⟩
        · have hadj : (sepGraph r).Adj (some (⟨i.val - 1, by omega⟩, j₁)) (some (i, j)) :=
            sepGraph_adj_nonspine (by simp [isSpineCoord, j₁]) (by simp [isSpineCoord, hj0])
              (Or.inr (Or.inl (by dsimp; omega)))
          exact ⟨(colWalk r j₁ (i.val - 1) (by omega)).append (Walk.cons hadj Walk.nil)⟩
  refine ⟨fun u v ↦ (hreach_none u).symm.trans (hreach_none v)⟩

/-- Every vertex $v \in V(G(r))$ satisfies $p_v(G(r)) \ge r$ when $r \ge 3$. -/
theorem r_le_vertexPositionNum_sepGraph (r : ℕ) (hr : 3 ≤ r) (v : SepVertex r) :
    r ≤ vertexPositionNum (sepGraph r) v := by
  have hr0 : 0 < r := by omega
  have hinj_row : ∀ i : Fin 7,
      Function.Injective (fun j : Fin r ↦ (some (i, j) : SepVertex r)) :=
    fun i a b h ↦ by injection h with h'; exact (Prod.mk.inj h').2
  have hcard_adj : ∀ (S : Finset (SepVertex r)) (w : SepVertex r),
      S.card = r → (S : Set (SepVertex r)) ⊆ (sepGraph r).neighborSet w →
      r ≤ vertexPositionNum (sepGraph r) w :=
    fun S w hc hs ↦ hc.symm.trans_le
      ((isVertexPositionSet_neighborSet (sepGraph r) w).mono hs).card_le_vertexPositionNum
  cases v with
  | none =>
    let S : Finset (SepVertex r) := Finset.univ.image fun j : Fin r ↦ some (⟨0, by decide⟩, j)
    refine hcard_adj S none (by rw [Finset.card_image_of_injective _ (hinj_row _)]; simp) ?_
    intro u hu; rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j, _, rfl⟩; simp
  | some a =>
    rcases a with ⟨i, j⟩
    by_cases hsp : isSpineCoord i j
    · let S : Finset (SepVertex r) := Finset.univ.image fun j' : Fin r ↦ some (⟨0, by decide⟩, j')
      have hScard : S.card = r := by
        rw [Finset.card_image_of_injective _ (hinj_row _)]; simp
      have hSsub : (S : Set (SepVertex r)) ⊆
          {w : SepVertex r | (sepGraph r).edist (some (i, j)) w = (i.val : ℕ∞)} := by
        intro w hw
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨j', _, rfl⟩
        rw [Set.mem_ofPred_eq, ← ((sepGraph_connected r hr) _ _).coe_dist_eq_edist]
        congr 1; apply le_antisymm
        · rcases hsp with ⟨hj0, _⟩
          have hj_eq : j = ⟨0, hr0⟩ := Fin.ext hj0
          rw [hj_eq]
          have h10 : (sepGraph r).Adj (some (⟨1, by decide⟩, ⟨0, hr0⟩))
              (some (⟨0, by decide⟩, j')) :=
            sepGraph_adj_nonspine (by simp [isSpineCoord]) (by simp [isSpineCoord])
              (Or.inr (Or.inr rfl))
          have hdown : ∀ (d : ℕ) (hd : 1 + d < 7),
              (sepGraph r).dist (some (⟨1 + d, hd⟩, ⟨0, hr0⟩))
                (some (⟨1, by decide⟩, ⟨0, hr0⟩)) ≤ d := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              let wstep : (sepGraph r).Walk (some (⟨1 + (d + 1), hd⟩, ⟨0, hr0⟩))
                  (some (⟨1 + d, by omega⟩, ⟨0, hr0⟩)) :=
                Walk.cons (sepGraph_adj_col ⟨0, hr0⟩ (Or.inr (by dsimp; omega))) Walk.nil
              have htri := (sepGraph_connected r hr).dist_triangle
                (u := some (⟨1 + (d + 1), hd⟩, ⟨0, hr0⟩))
                (v := some (⟨1 + d, by omega⟩, ⟨0, hr0⟩))
                (w := some (⟨1, by decide⟩, ⟨0, hr0⟩))
              have hw1 : wstep.length = 1 := by simp [wstep]
              have hd1 := walk_dist_le wstep
              have hih := ih (by omega)
              omega
          have hi_eq : (⟨1 + (i.val - 1), by omega⟩ : Fin 7) = i := Fin.ext (by dsimp; omega)
          have htri := (sepGraph_connected r hr).dist_triangle (u := some (i, ⟨0, hr0⟩))
            (v := some (⟨1, by decide⟩, ⟨0, hr0⟩)) (w := some (⟨0, by decide⟩, j'))
          have hd1 := walk_dist_le (Walk.cons h10 Walk.nil)
          simp only [Walk.length_cons, Walk.length_nil] at hd1
          have hd0 := hdown (i.val - 1) (by omega)
          rw [hi_eq] at hd0; omega
        · have hlow := sepLayer_diff_le_dist ((sepGraph_connected r hr)
            (some (i, j)) (some (⟨0, by decide⟩, j')))
          simp only [sepLayer] at hlow; omega
      exact hScard.symm.trans_le
        ((isVertexPositionSet_edist_eq (sepGraph r) (some (i, j))
          (i.val : ℕ∞)).mono hSsub).card_le_vertexPositionNum
    · by_cases hmid : i.val = 2 ∨ i.val = 3 ∨ i.val = 4
      · have hj_ne0 : j.val ≠ 0 := fun hj0 ↦ hsp ⟨hj0, hmid⟩
        let j₀ : Fin r := ⟨0, hr0⟩
        have hj₀_mem : j₀ ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨fun h ↦ hj_ne0 (congrArg Fin.val h).symm, Finset.mem_univ j₀⟩
        let N_same : Finset (SepVertex r) :=
          ((Finset.univ.erase j).erase j₀).image fun j' : Fin r ↦ some (i, j')
        let e1 : SepVertex r := some (⟨i.val - 1, by omega⟩, j)
        let e2 : SepVertex r := some (⟨i.val + 1, by omega⟩, j)
        have he1_not : e1 ∉ N_same := by
          simp only [e1, N_same, Finset.mem_image]; rintro ⟨j', _, h⟩
          injection h with h'; have h1 := congrArg Fin.val (Prod.mk.inj h').1
          dsimp only at h1; omega
        have he2_not : e2 ∉ insert e1 N_same := by
          simp only [e1, e2, N_same, Finset.mem_insert, Finset.mem_image]
          rintro (h | ⟨j', _, h⟩) <;>
            (injection h with h'; have h1 := congrArg Fin.val (Prod.mk.inj h').1;
              dsimp only at h1; omega)
        let S : Finset (SepVertex r) := insert e2 (insert e1 N_same)
        have hScard : S.card = r := by
          rw [Finset.card_insert_of_notMem he2_not, Finset.card_insert_of_notMem he1_not,
            Finset.card_image_of_injective _ (hinj_row i),
            Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
          omega
        refine hcard_adj S (some (i, j)) hScard ?_
        intro u hu
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert] at hu
        rcases hu with rfl | rfl | hu'
        · exact sepGraph_adj_col j (Or.inl rfl)
        · exact sepGraph_adj_col j (Or.inr (by dsimp only; omega))
        · rcases Finset.mem_image.mp hu' with ⟨j', hj', rfl⟩
          rw [Finset.mem_erase, Finset.mem_erase] at hj'
          have hj'0 : j'.val ≠ 0 := fun h ↦ hj'.1 (Fin.ext h)
          have hsp' : ¬ isSpineCoord i j' := fun h ↦ hj'0 h.1
          exact sepGraph_adj_nonspine hsp hsp' (Or.inl ⟨rfl, hj'.2.1.symm⟩)
      · let N_same : Finset (SepVertex r) :=
          (Finset.univ.erase j).image fun j' : Fin r ↦ some (i, j')
        let extra : SepVertex r :=
          if hi0 : i.val = 0 then none else some (⟨i.val - 1, by omega⟩, j)
        have hextra_not_mem : extra ∉ N_same := by
          simp only [extra, N_same, Finset.mem_image]
          split_ifs <;> rintro ⟨j', _, h⟩
          · simp at h
          · injection h with h'
            have h1 := congrArg Fin.val (Prod.mk.inj h').1
            dsimp only at h1; omega
        let S : Finset (SepVertex r) := insert extra N_same
        have hScard : S.card = r := by
          rw [Finset.card_insert_of_notMem hextra_not_mem,
            Finset.card_image_of_injective _ (hinj_row i),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        refine hcard_adj S (some (i, j)) hScard ?_
        intro u hu
        rw [Finset.mem_coe, Finset.mem_insert] at hu
        rcases hu with rfl | hu'
        · simp only [extra, mem_neighborSet]
          split_ifs with hi0
          · simp [hi0]
          · exact sepGraph_adj_col j (Or.inr (by dsimp only; omega))
        · rcases Finset.mem_image.mp hu' with ⟨j', hj', rfl⟩
          rw [Finset.mem_erase] at hj'
          have hsp' : ¬ isSpineCoord i j' := fun h ↦ hmid h.2
          exact sepGraph_adj_nonspine hsp hsp' (Or.inl ⟨rfl, hj'.1.symm⟩)

/-- Upper bound `p_x(G(r)) ≤ r` at `x = none` via the `r` disjoint column geodesics. -/
theorem vertexPositionNum_sepGraph_none_le (r : ℕ) (hr : 3 ≤ r) :
    vertexPositionNum (sepGraph r) none ≤ r := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq (sepGraph r) none
  rw [← hcard]
  by_cases hnone : none ∈ S
  · have hsub : S ⊆ {none} := by
      intro y hy; rw [Finset.mem_singleton]; by_contra hy_ne
      exact hS.not_mem_self ((sepGraph_connected r hr) none y) hy hy_ne hnone
    exact (Finset.card_le_card hsub).trans (by simp; omega)
  · let col (j : Fin r) : Finset (SepVertex r) := Finset.univ.image fun i : Fin 7 ↦ some (i, j)
    have hcov : S ⊆ Finset.univ.biUnion col := by
      intro u hu
      cases u with
      | none => exact False.elim (hnone hu)
      | some a =>
        rcases a with ⟨i, j⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hcol_le : ∀ j : Fin r, (S ∩ col j).card ≤ 1 := by
      intro j; rw [Finset.card_le_one]; intro u hu v hv
      rw [Finset.mem_inter, Finset.mem_image] at hu hv
      rcases hu with ⟨huS, i₁, _, rfl⟩; rcases hv with ⟨hvS, i₂, _, rfl⟩
      rcases le_total i₁.val i₂.val with hle | hle
      · exact hS hvS (colWalk_isGeodesic r j i₂.val i₂.isLt)
          (mem_colWalk_support r j i₂.isLt hle) huS
      · exact (hS huS (colWalk_isGeodesic r j i₁.val i₁.isLt)
          (mem_colWalk_support r j i₁.isLt hle) hvS).symm
    have hpart : S = Finset.univ.biUnion (fun j : Fin r ↦ S ∩ col j) := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun hu ↦ ?_, fun ⟨_, hu, _⟩ ↦ hu⟩
      rcases Finset.mem_biUnion.mp (hcov hu) with ⟨j, _, hj⟩; exact ⟨j, hu, hj⟩
    calc S.card = (Finset.univ.biUnion (fun j : Fin r ↦ S ∩ col j)).card :=
          congrArg Finset.card hpart
      _ ≤ ∑ j : Fin r, (S ∩ col j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin r, 1 := Finset.sum_le_sum fun j _ ↦ hcol_le j
      _ = r := by simp

/-- Lemma 2.3 (`\mathrm{vp}^-(G(r)) = r`): for $r \ge 3$, $\mathrm{vp}^-(G(r)) = r$. -/
theorem lowerVertexPositionNum_sepGraph (r : ℕ) (hr : 3 ≤ r) :
    lowerVertexPositionNum (sepGraph r) = r := by
  apply le_antisymm
  · exact (lowerVertexPositionNum_le_vertexPositionNum (sepGraph r) none).trans
      (vertexPositionNum_sepGraph_none_le r hr)
  · exact Finset.le_inf' _ _ fun v _ ↦ r_le_vertexPositionNum_sepGraph r hr v

end ConnectivityAndLower

/-! ### 4. General Position Number ($\mathrm{gp}(G(r)) = 2r$) -/

section GeneralPosition

/-- Witness general position set of size `2 * r` consisting of layers 1 and 7 (`i = 0, 6`). -/
def gpWitness (r : ℕ) : Finset (SepVertex r) :=
  (Finset.univ.image fun j : Fin r ↦ some (⟨0, by decide⟩, j)) ∪
    (Finset.univ.image fun j : Fin r ↦ some (⟨6, by decide⟩, j))

lemma gpWitness_card (r : ℕ) : (gpWitness r).card = 2 * r := by
  have hdisj : Disjoint
      (Finset.univ.image fun j : Fin r ↦ (some (⟨0, by decide⟩, j) : SepVertex r))
      (Finset.univ.image fun j : Fin r ↦ (some (⟨6, by decide⟩, j) : SepVertex r)) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨_, _, h⟩; simp at h
  rw [gpWitness, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h ↦ by
      injection h with h'; exact Prod.mk.inj h' |>.2),
    Finset.card_image_of_injective _ (fun a b h ↦ by
      injection h with h'; exact Prod.mk.inj h' |>.2),
    Finset.card_univ, Fintype.card_fin]
  omega

lemma dist_layer0_layer6_eq_six (r : ℕ) (hr : 3 ≤ r) (j j' : Fin r) :
    (sepGraph r).dist (some (⟨0, by decide⟩, j)) (some (⟨6, by decide⟩, j')) = 6 := by
  apply le_antisymm
  · let j₁ : Fin r := ⟨1, by omega⟩
    let w : (sepGraph r).Walk (some (⟨0, by decide⟩, j)) (some (⟨6, by decide⟩, j')) :=
      Walk.cons (v := some (⟨1, by decide⟩, j₁))
        (sepGraph_adj_nonspine (by simp [isSpineCoord]) (by simp [isSpineCoord, j₁])
          (Or.inr (Or.inl rfl)))
        ((colSegWalk r j₁ ⟨1, by decide⟩ 4 (by decide)).append
          (Walk.cons (sepGraph_adj_nonspine (by simp [isSpineCoord, j₁])
            (by simp [isSpineCoord]) (Or.inr (Or.inl rfl))) Walk.nil))
    exact (walk_dist_le w).trans (by simp [w, colSegWalk_length])
  · have hlow := sepLayer_diff_le_dist ((sepGraph_connected r hr)
      (some (⟨0, by decide⟩, j)) (some (⟨6, by decide⟩, j')))
    simp only [sepLayer] at hlow; omega

lemma isGeneralPositionSet_gpWitness (r : ℕ) (hr : 3 ≤ r) :
    IsGeneralPositionSet (sepGraph r) (gpWitness r) := by
  intro u v hu hv p hp z hz hzS
  obtain ⟨q₁, q₂, rfl⟩ := p.mem_support_iff_exists_append.mp hz
  have hlen : q₁.length + q₂.length = (sepGraph r).dist u v := by
    rw [← Walk.length_append]; exact hp
  have hq₁_dist : (sepGraph r).dist u z ≤ q₁.length := walk_dist_le q₁
  have hq₂_dist : (sepGraph r).dist z v ≤ q₂.length := walk_dist_le q₂
  have hmem : ∀ w ∈ (gpWitness r : Set (SepVertex r)),
      ∃ i j, w = some (i, j) ∧ (i.val = 0 ∨ i.val = 6) := by
    intro w hw
    rw [Finset.mem_coe, gpWitness, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
    rcases hw with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact ⟨⟨0, by decide⟩, j, rfl, Or.inl rfl⟩
    · exact ⟨⟨6, by decide⟩, j, rfl, Or.inr rfl⟩
  rcases hmem u hu with ⟨iᵤ, jᵤ, rfl, hiᵤ⟩
  rcases hmem v hv with ⟨iᵥ, jᵥ, rfl, hiᵥ⟩
  rcases hmem z hzS with ⟨i_z, j_z, rfl, hi_z⟩
  by_cases hi_eq : iᵤ = iᵥ
  · subst hi_eq
    by_cases hj_eq : jᵤ = jᵥ
    · subst hj_eq; simp only [dist_self] at hlen
      cases q₁ with | nil => exact Or.inl rfl | cons _ _ => simp at hlen
    · have hadj : (sepGraph r).Adj (some (iᵤ, jᵤ)) (some (iᵤ, jᵥ)) :=
        sepGraph_adj_nonspine (by simp only [isSpineCoord]; omega)
          (by simp only [isSpineCoord]; omega) (Or.inl ⟨rfl, hj_eq⟩)
      have hd1 : (sepGraph r).dist (some (iᵤ, jᵤ)) (some (iᵤ, jᵥ)) ≤ 1 :=
        (walk_dist_le (Walk.cons hadj Walk.nil)).trans (by simp)
      cases q₁ with
      | nil => exact Or.inl rfl
      | cons _ _ => cases q₂ with | nil => exact Or.inr rfl | cons _ _ => simp at hlen; omega
  · have hd6 : (sepGraph r).dist (some (iᵤ, jᵤ)) (some (iᵥ, jᵥ)) = 6 := by
      rcases hiᵤ with h0 | h6 <;> rcases hiᵥ with h0' | h6'
      · exact False.elim (hi_eq (Fin.ext (h0.trans h0'.symm)))
      · have h1 : iᵤ = ⟨0, by decide⟩ := Fin.ext h0
        have h2 : iᵥ = ⟨6, by decide⟩ := Fin.ext h6'
        subst h1; subst h2; exact dist_layer0_layer6_eq_six r hr jᵤ jᵥ
      · have h1 : iᵤ = ⟨6, by decide⟩ := Fin.ext h6
        have h2 : iᵥ = ⟨0, by decide⟩ := Fin.ext h0'
        subst h1; subst h2; rw [dist_comm]; exact dist_layer0_layer6_eq_six r hr jᵥ jᵤ
      · exact False.elim (hi_eq (Fin.ext (h6.trans h6'.symm)))
    have hval_ne : iᵤ.val ≠ iᵥ.val := fun h ↦ hi_eq (Fin.ext h)
    by_cases hiz_eq : i_z = iᵤ
    · subst hiz_eq
      have hlow := sepLayer_diff_le_dist ((sepGraph_connected r hr)
        (some (i_z, j_z)) (some (iᵥ, jᵥ)))
      simp only [sepLayer] at hlow
      have hq1_zero : q₁.length = 0 := by omega
      cases q₁ with | nil => exact Or.inl rfl | cons _ _ => simp at hq1_zero
    · have hiz_eq' : i_z = iᵥ := Fin.ext (by omega)
      subst hiz_eq'
      have hlow := sepLayer_diff_le_dist ((sepGraph_connected r hr)
        (some (iᵤ, jᵤ)) (some (i_z, j_z)))
      simp only [sepLayer] at hlow
      have hq2_zero : q₂.length = 0 := by omega
      cases q₂ with | nil => exact Or.inr rfl | cons _ _ => simp at hq2_zero

/-- Lemma 2.3 (`\mathrm{gp}(G(r)) = 2r`): for $r \ge 3$, $\mathrm{gp}(G(r)) = 2r$. -/
theorem generalPositionNum_sepGraph (r : ℕ) (hr : 3 ≤ r) :
    generalPositionNum (sepGraph r) = 2 * r := by
  classical
  apply le_antisymm
  · let F := Finset.univ.filter fun S : Finset (SepVertex r) ↦
      IsGeneralPositionSet (sepGraph r) (S : Set (SepVertex r))
    change F.sup Finset.card ≤ 2 * r
    refine Finset.sup_le fun S hSF ↦ ?_
    have hS : IsGeneralPositionSet (sepGraph r) (S : Set (SepVertex r)) :=
      (Finset.mem_filter.mp hSF).2
    let col (j : Fin r) : Finset (SepVertex r) := Finset.univ.image fun i : Fin 7 ↦ some (i, j)
    have hcol_le_two : ∀ j : Fin r, (S ∩ col j).card ≤ 2 := by
      intro j; by_contra hgt; push Not at hgt
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ col j).card)
      obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_erase_of_mem hu]; omega : 1 < ((S ∩ col j).erase u).card)
      rw [Finset.mem_erase] at hv hw
      rw [Finset.mem_inter, Finset.mem_image] at hu hv hw
      rcases hu with ⟨huS, i₁, _, rfl⟩
      rcases hv.2 with ⟨hvS, i₂, _, rfl⟩
      rcases hw.2 with ⟨hwS, i₃, _, rfl⟩
      have h12 : i₁.val ≠ i₂.val := fun h ↦ hv.1 (by rw [Fin.ext h])
      have h13 : i₁.val ≠ i₃.val := fun h ↦ hw.1 (by rw [Fin.ext h])
      have h23 : i₂.val ≠ i₃.val := fun h ↦ hvw (by rw [Fin.ext h])
      have hmid : ∀ (a b c : Fin 7), some (a, j) ∈ S → some (b, j) ∈ S → some (c, j) ∈ S →
          a.val < b.val → b.val < c.val → False := by
        intro a b c haS hbS hcS hab hbc
        have hk : a.val + (c.val - a.val) < 7 := by omega
        let c' : Fin 7 := ⟨a.val + (c.val - a.val), hk⟩
        have hc_eq : c' = c := Fin.ext (by dsimp [c']; omega)
        have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin 7) = b := Fin.ext (by dsimp; omega)
        have hgeo : (colSegWalk r j a (c.val - a.val) hk).IsGeodesic :=
          colSegWalk_isGeodesic r j a (c.val - a.val) hk
        have hsupp : some (b, j) ∈ (colSegWalk r j a (c.val - a.val) hk).support := by
          have hm' := mem_colSegWalk_support r j a hk (by omega : b.val - a.val ≤ c.val - a.val)
          rwa [hb_eq] at hm'
        have hc'S : some (c', j) ∈ S := by rwa [hc_eq]
        rcases hS haS hc'S hgeo hsupp hbS with hba | hbc'
        · injection hba with h'; have := congrArg Fin.val (Prod.mk.inj h').1; omega
        · injection hbc' with h'; have := congrArg Fin.val (Prod.mk.inj h').1
          dsimp [c'] at this; omega
      have hno3 : ∀ (a b c : Fin 7), some (a, j) ∈ S → some (b, j) ∈ S → some (c, j) ∈ S →
          a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val → False := by
        intro a b c ha hb hc hab hac hbc
        rcases lt_or_gt_of_ne hab with hab' | hba'
        · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
          · exact hmid a b c ha hb hc hab' hbc'
          · rcases lt_or_gt_of_ne hac with hac' | hca'
            · exact hmid a c b ha hc hb hac' hcb'
            · exact hmid c a b hc ha hb hca' hab'
        · rcases lt_or_gt_of_ne hac with hac' | hca'
          · exact hmid b a c hb ha hc hba' hac'
          · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
            · exact hmid b c a hb hc ha hbc' hca'
            · exact hmid c b a hc hb ha hcb' hba'
      exact hno3 i₁ i₂ i₃ huS hvS hwS h12 h13 h23
    by_cases hnone : none ∈ S
    · have hcol_le_one : ∀ j : Fin r, (S ∩ col j).card ≤ 1 := by
        intro j; rw [Finset.card_le_one]; intro u hu v hv
        rw [Finset.mem_inter, Finset.mem_image] at hu hv
        rcases hu with ⟨huS, i₁, _, rfl⟩; rcases hv with ⟨hvS, i₂, _, rfl⟩
        rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
        · rcases hS hnone hvS (colWalk_isGeodesic r j i₂.val i₂.isLt)
              (mem_colWalk_support r j i₂.isLt hlt.le) huS with h1 | h2
          · simp at h1
          · exact h2
        · exact congrArg (fun x : Fin 7 ↦ some (x, j)) (Fin.ext heq)
        · rcases hS hnone huS (colWalk_isGeodesic r j i₁.val i₁.isLt)
              (mem_colWalk_support r j i₁.isLt hgt.le) hvS with h1 | h2
          · simp at h1
          · exact h2.symm
      have hcov : S ⊆ insert none (Finset.univ.biUnion fun j : Fin r ↦ S ∩ col j) := by
        intro u hu; rw [Finset.mem_insert, Finset.mem_biUnion]
        cases u with
        | none => exact Or.inl rfl
        | some a =>
          rcases a with ⟨i, j⟩
          exact Or.inr ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr
            ⟨hu, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩
      calc S.card ≤ (insert none (Finset.univ.biUnion fun j : Fin r ↦ S ∩ col j)).card :=
            Finset.card_le_card hcov
        _ ≤ (Finset.univ.biUnion fun j : Fin r ↦ S ∩ col j).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (∑ j : Fin r, (S ∩ col j).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ _j : Fin r, 1) + 1 :=
            Nat.add_le_add_right (Finset.sum_le_sum fun j _ ↦ hcol_le_one j) 1
        _ = r + 1 := by simp
        _ ≤ 2 * r := by omega
    · have hcov : S ⊆ Finset.univ.biUnion fun j : Fin r ↦ S ∩ col j := by
        intro u hu; rw [Finset.mem_biUnion]
        cases u with
        | none => exact False.elim (hnone hu)
        | some a =>
          rcases a with ⟨i, j⟩
          exact ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr
            ⟨hu, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩
      calc S.card ≤ (Finset.univ.biUnion fun j : Fin r ↦ S ∩ col j).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ j : Fin r, (S ∩ col j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin r, 2 := Finset.sum_le_sum fun j _ ↦ hcol_le_two j
        _ = 2 * r := by simp [Nat.mul_comm]
  · let F := Finset.univ.filter fun S : Finset (SepVertex r) ↦
      IsGeneralPositionSet (sepGraph r) (S : Set (SepVertex r))
    have hmem : gpWitness r ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), isGeneralPositionSet_gpWitness r hr⟩
    calc 2 * r = (gpWitness r).card := (gpWitness_card r).symm
      _ ≤ F.sup Finset.card := Finset.le_sup hmem

end GeneralPosition

/-! ### 5. Upper Vertex Position Number ($\mathrm{vp}(G(r)) = 6r - 4$, `Lemma 2.3`) -/

section UpperVertexPosition

/-- Membership predicate for `vpWitness r`. -/
def vpWitnessPred {r : ℕ} : SepVertex r → Prop
  | none => False
  | some (i, j) =>
    i.val = 0 ∨ i.val = 6 ∨
      ((i.val = 1 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 5) ∧ j.val ≠ 0)

instance instDecidableVpWitnessPred {r : ℕ} : DecidablePred (@vpWitnessPred r)
  | none => isFalse id
  | some (i, j) => by unfold vpWitnessPred; infer_instance

/-- Maximum $u_{4,1}$-position set in $G(r)$ (shown in red in Figure 2.2), of size `6 * r - 4`. -/
def vpWitness (r : ℕ) : Finset (SepVertex r) :=
  Finset.univ.filter (@vpWitnessPred r)

lemma vpWitness_card (r : ℕ) (hr : 3 ≤ r) : (vpWitness r).card = 6 * r - 4 := by
  have hr0 : 0 < r := by omega
  let A : Finset (Fin 7) := {⟨0, by decide⟩, ⟨6, by decide⟩}
  let B : Finset (Fin 7) := {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}
  let P : Finset (Fin 7 × Fin r) := (A ×ˢ Finset.univ) ∪ (B ×ˢ Finset.univ.erase ⟨0, hr0⟩)
  have heq : vpWitness r = P.image Option.some := by
    ext u
    cases u with
    | none => simp [vpWitness, vpWitnessPred, P]
    | some a =>
      rcases a with ⟨i, j⟩
      simp only [vpWitness, P, A, B, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, Option.some.injEq, exists_eq_right, Finset.mem_union,
        Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        ne_eq, Fin.ext_iff, and_true]
      dsimp only [vpWitnessPred]; omega
  have hdisj : Disjoint (A ×ˢ (Finset.univ : Finset (Fin r)))
      (B ×ˢ Finset.univ.erase ⟨0, hr0⟩) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_product] at hx1 hx2
    exact Finset.disjoint_left.mp (by decide : Disjoint A B) hx1.1 hx2.1
  rw [heq, Finset.card_image_of_injective _ (Option.some_injective _),
    Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hA : A.card = 2 := by decide
  have hB : B.card = 4 := by decide
  rw [hA, hB]; omega

lemma isVertexPositionSet_vpWitness (r : ℕ) (hr : 3 ≤ r) :
    IsVertexPositionSet (sepGraph r) (some (⟨3, by decide⟩, ⟨0, by omega⟩)) (vpWitness r) := by
  have hr0 : 0 < r := by omega
  let v₀ : SepVertex r := some (⟨3, by decide⟩, ⟨0, hr0⟩)
  have hsub : (vpWitness r : Set (SepVertex r)) ⊆
      {u : SepVertex r | (sepGraph r).edist v₀ u = (3 : ℕ∞)} := by
    intro u hu
    rw [Finset.mem_coe, vpWitness, Finset.mem_filter] at hu
    cases u with
    | none => exact False.elim hu.2
    | some a =>
      rcases a with ⟨i, j⟩
      dsimp only [vpWitnessPred] at hu
      rw [Set.mem_ofPred_eq, ← ((sepGraph_connected r hr) v₀ _).coe_dist_eq_edist]
      congr 1; apply le_antisymm
      · have h32 : (sepGraph r).Adj v₀ (some (⟨2, by decide⟩, ⟨0, hr0⟩)) :=
          sepGraph_adj_col ⟨0, hr0⟩ (Or.inr rfl)
        have h21 : (sepGraph r).Adj (some (⟨2, by decide⟩, ⟨0, hr0⟩))
            (some (⟨1, by decide⟩, ⟨0, hr0⟩)) :=
          sepGraph_adj_col ⟨0, hr0⟩ (Or.inr rfl)
        have h34 : (sepGraph r).Adj v₀ (some (⟨4, by decide⟩, ⟨0, hr0⟩)) :=
          sepGraph_adj_col ⟨0, hr0⟩ (Or.inl rfl)
        have h45 : (sepGraph r).Adj (some (⟨4, by decide⟩, ⟨0, hr0⟩))
            (some (⟨5, by decide⟩, ⟨0, hr0⟩)) :=
          sepGraph_adj_col ⟨0, hr0⟩ (Or.inl rfl)
        have h1_nonsp : ¬ isSpineCoord (⟨1, by decide⟩ : Fin 7) ⟨0, hr0⟩ := by simp [isSpineCoord]
        have h5_nonsp : ¬ isSpineCoord (⟨5, by decide⟩ : Fin 7) ⟨0, hr0⟩ := by simp [isSpineCoord]
        have hvia1 : ∀ (k : Fin 7) (hk : k.val = 0 ∨ ((k.val = 1 ∨ k.val = 2) ∧ j.val ≠ 0)),
            (sepGraph r).dist v₀ (some (k, j)) ≤ 3 := by
          intro k hk
          have h1k : (sepGraph r).Adj (some (⟨1, by decide⟩, ⟨0, hr0⟩)) (some (k, j)) := by
            rcases hk with h0 | ⟨h12, hj⟩
            · exact sepGraph_adj_nonspine h1_nonsp (by simp [isSpineCoord, h0])
                (Or.inr (Or.inr (by dsimp; omega)))
            · refine sepGraph_adj_nonspine h1_nonsp (by simp [isSpineCoord, hj]) ?_
              rcases h12 with h1 | h2
              · exact Or.inl ⟨Fin.ext h1.symm, fun h ↦ hj (congrArg Fin.val h).symm⟩
              · exact Or.inr (Or.inl (by dsimp; omega))
          exact (walk_dist_le (Walk.cons h32 (Walk.cons h21 (Walk.cons h1k Walk.nil)))).trans
            (by simp)
        have hvia5 : ∀ (k : Fin 7) (hk : k.val = 6 ∨ ((k.val = 4 ∨ k.val = 5) ∧ j.val ≠ 0)),
            (sepGraph r).dist v₀ (some (k, j)) ≤ 3 := by
          intro k hk
          have h5k : (sepGraph r).Adj (some (⟨5, by decide⟩, ⟨0, hr0⟩)) (some (k, j)) := by
            rcases hk with h6 | ⟨h45', hj⟩
            · exact sepGraph_adj_nonspine h5_nonsp (by simp [isSpineCoord, h6])
                (Or.inr (Or.inl (by dsimp; omega)))
            · refine sepGraph_adj_nonspine h5_nonsp (by simp [isSpineCoord, hj]) ?_
              rcases h45' with h4 | h5
              · exact Or.inr (Or.inr (by dsimp; omega))
              · exact Or.inl ⟨Fin.ext h5.symm, fun h ↦ hj (congrArg Fin.val h).symm⟩
          exact (walk_dist_le (Walk.cons h34 (Walk.cons h45 (Walk.cons h5k Walk.nil)))).trans
            (by simp)
        rcases hu.2 with hi0 | hi6 | ⟨hi1 | hi2 | hi4 | hi5, hj_ne⟩
        · exact hvia1 i (Or.inl hi0)
        · exact hvia5 i (Or.inl hi6)
        · exact hvia1 i (Or.inr ⟨Or.inl hi1, hj_ne⟩)
        · exact hvia1 i (Or.inr ⟨Or.inr hi2, hj_ne⟩)
        · exact hvia5 i (Or.inr ⟨Or.inl hi4, hj_ne⟩)
        · exact hvia5 i (Or.inr ⟨Or.inr hi5, hj_ne⟩)
      · obtain ⟨p, hp⟩ := ((sepGraph_connected r hr) v₀ (some (i, j))).exists_walk_length_eq_dist
        dsimp only [v₀] at p ⊢
        rw [← hp]
        by_cases hi15 : i.val = 1 ∨ i.val = 5
        · have hj_ne : j.val ≠ 0 := by
            rcases hu.2 with h0 | h6 | ⟨_, hj⟩ <;> omega
          cases p with
          | nil => simp at *
          | @cons _ w₁ _ h01 p₁ =>
            cases w₁ with
            | none => dsimp only [Adj, sepGraph, sepAdj] at h01; omega
            | some a₁ =>
              rcases a₁ with ⟨i₁, j₁⟩
              have h01' : sepAdj r (some (⟨3, by decide⟩, ⟨0, hr0⟩)) (some (i₁, j₁)) := h01
              dsimp only [sepAdj] at h01'
              split_ifs at h01' with hsp1
              · cases p₁ with
                | nil => omega
                | @cons _ w₂ _ h12 p₂ =>
                  cases w₂ with
                  | none =>
                    have h12' : sepAdj r (some (i₁, j₁)) none := h12
                    dsimp only [sepAdj] at h12'; omega
                  | some a₂ =>
                    rcases a₂ with ⟨i₂, j₂⟩
                    have h12' : sepAdj r (some (i₁, j₁)) (some (i₂, j₂)) := h12
                    dsimp only [sepAdj] at h12'
                    split_ifs at h12' with hsp2
                    · cases p₂ with
                      | nil => omega
                      | cons _ _ => simp only [Walk.length_cons]; omega
                    · exfalso; apply hsp2; left
                      refine ⟨h01'.2.1, ?_⟩
                      rcases h01'.2.2 with hstep | hstep <;> omega
              · exfalso; apply hsp1; left; simp [isSpineCoord]
        · have hnonsp : ¬ isSpineVertex (some (i, j)) := by
            simp only [isSpineVertex, isSpineCoord]; omega
          have hb := walk_from_spine_bound (i := ⟨3, by decide⟩) (j := ⟨0, hr0⟩)
            (by simp [isSpineCoord]) hnonsp p
          simp only [sepLayer] at hb
          omega
  exact (isVertexPositionSet_edist_eq (sepGraph r) v₀ (3 : ℕ∞)).mono hsub

lemma walk_mem_support_of_append_eq {V : Type*} {G : SimpleGraph V}
    {v u₁ u₂ w : V} {q₁ : G.Walk v u₁} {r₁ : G.Walk u₁ w}
    {q₂ : G.Walk v u₂} {r₂ : G.Walk u₂ w}
    (happ : q₁.append r₁ = q₂.append r₂) (hlen : q₁.length ≤ q₂.length) :
    u₁ ∈ q₂.support := by
  induction q₁ with
  | nil => exact Walk.start_mem_support q₂
  | @cons _ _ _ _ q₁' ih =>
    cases q₂ with
    | nil => simp at hlen
    | @cons _ _ _ _ q₂' =>
      simp only [Walk.cons_append, Walk.cons.injEq] at happ
      rcases happ with ⟨rfl, htail⟩
      simp only [Walk.support_cons, List.mem_cons]
      exact Or.inr (ih (eq_of_heq htail) (by simp at hlen; omega))

lemma IsVertexPositionSet.card_inter_support_le_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v w : V} {S : Finset V}
    (hS : IsVertexPositionSet G v (S : Set V)) {p : G.Walk v w} (hp : p.IsGeodesic) :
    (S.filter (· ∈ p.support)).card ≤ 1 := by
  rw [Finset.card_le_one]; intro u₁ hu₁ u₂ hu₂
  rw [Finset.mem_filter] at hu₁ hu₂
  obtain ⟨q₁, r₁, hcat₁⟩ := p.mem_support_iff_exists_append.mp hu₁.2
  obtain ⟨q₂, r₂, hcat₂⟩ := p.mem_support_iff_exists_append.mp hu₂.2
  have hp₁ : (q₁.append r₁).IsGeodesic := hcat₁ ▸ hp
  have hp₂ : (q₂.append r₂).IsGeodesic := hcat₂ ▸ hp
  rcases le_total q₁.length q₂.length with hle | hle
  · exact hS hu₂.1 hp₂.of_append_left
      (walk_mem_support_of_append_eq (hcat₁.symm.trans hcat₂) hle) hu₁.1
  · exact (hS hu₁.1 hp₁.of_append_left
      (walk_mem_support_of_append_eq (hcat₂.symm.trans hcat₁) hle) hu₂.1).symm

/-- A chain `C` is a *`v`-geodesic chain* if its vertices all lie on some `v`-geodesic walk. -/
def IsSepGeodesicChain (r : ℕ) (v : SepVertex r) (C : Finset (SepVertex r)) : Prop :=
  ∃ (w : SepVertex r) (p : (sepGraph r).Walk v w), p.IsGeodesic ∧ ∀ u ∈ C, u ∈ p.support

/-- Counting bound: if `chains` is a family of pairwise disjoint `v`-geodesic chains inside
`univ.erase v`, then `|S| + ∑_{C ∈ chains} |C| ≤ (|V| - 1) + |chains|` for every `v`-position
set `S` with `v ∉ S`. -/
lemma card_le_of_disjoint_geodesic_chains (r : ℕ) {v : SepVertex r} {S : Finset (SepVertex r)}
    (hS : IsVertexPositionSet (sepGraph r) v (S : Set (SepVertex r))) (hvS : v ∉ S)
    (chains : Finset (Finset (SepVertex r)))
    (hsub : ∀ C ∈ chains, C ⊆ Finset.univ.erase v)
    (hdisj : (chains : Set (Finset (SepVertex r))).PairwiseDisjoint id)
    (hgeo : ∀ C ∈ chains, IsSepGeodesicChain r v C) :
    S.card + chains.sum Finset.card ≤ 7 * r + chains.card := by
  let U : Finset (SepVertex r) := chains.biUnion id
  have hU_card : U.card = chains.sum Finset.card := Finset.card_biUnion hdisj
  have hU_sub : U ⊆ Finset.univ.erase v := Finset.biUnion_subset.mpr hsub
  have hSU_le : (S ∩ U).card ≤ chains.card := by
    have hSU_eq : S ∩ U = chains.biUnion (fun C ↦ S ∩ C) := by
      ext x; simp only [U, Finset.mem_inter, Finset.mem_biUnion, id_eq]; tauto
    calc (S ∩ U).card = (chains.biUnion (fun C ↦ S ∩ C)).card := congrArg Finset.card hSU_eq
      _ ≤ chains.sum (fun C ↦ (S ∩ C).card) := Finset.card_biUnion_le
      _ ≤ chains.sum (fun _ ↦ 1) := by
        refine Finset.sum_le_sum fun C hC ↦ ?_
        obtain ⟨w, p, hp, hCsupp⟩ := hgeo C hC
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        rw [Finset.mem_inter] at hx hy
        obtain ⟨q₁, r₁, hcat₁⟩ := p.mem_support_iff_exists_append.mp (hCsupp x hx.2)
        obtain ⟨q₂, r₂, hcat₂⟩ := p.mem_support_iff_exists_append.mp (hCsupp y hy.2)
        have hp₁ : (q₁.append r₁).IsGeodesic := hcat₁ ▸ hp
        have hp₂ : (q₂.append r₂).IsGeodesic := hcat₂ ▸ hp
        rcases le_total q₁.length q₂.length with hle | hle
        · exact hS hy.1 hp₂.of_append_left
            (walk_mem_support_of_append_eq (hcat₁.symm.trans hcat₂) hle) hx.1
        · exact (hS hx.1 hp₁.of_append_left
            (walk_mem_support_of_append_eq (hcat₂.symm.trans hcat₁) hle) hy.1).symm
      _ = chains.card := by simp
  have hSdiff_le : (S \ U).card ≤ 7 * r - U.card := by
    have hdiff_sub : S \ U ⊆ (Finset.univ.erase v) \ U := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun hxv ↦ hvS (hxv ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ x⟩,
        (Finset.mem_sdiff.mp hx).2⟩
    calc (S \ U).card ≤ ((Finset.univ.erase v) \ U).card := Finset.card_le_card hdiff_sub
      _ = (Finset.univ.erase v).card - U.card := Finset.card_sdiff_of_subset hU_sub
      _ = 7 * r - U.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, card_sepVertex]; omega
  have hsplit : S.card = (S ∩ U).card + (S \ U).card :=
    (Finset.card_inter_add_card_sdiff S U).symm
  have hU_le : U.card ≤ 7 * r := by
    have h1 := Finset.card_le_card hU_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, card_sepVertex] at h1; omega
  omega

lemma card_fin7_ge (m : ℕ) (hm : m ≤ 4) :
    7 - m ≤ (Finset.univ.filter fun k : Fin 7 ↦ m ≤ k.val).card := by
  match m with | 0 | 1 | 2 | 3 | 4 => decide | m + 5 => omega

lemma card_fin7_le (m : ℕ) (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    m + 1 ≤ (Finset.univ.filter fun k : Fin 7 ↦ k.val ≤ m).card := by
  match m with | 3 | 4 | 5 | 6 => decide | 0 | 1 | 2 | m + 7 => omega

/-- Backward geodesic chain `{none} ∪ {some (k, j) | k < i}` from `some (i, j)`. -/
def backChain (r : ℕ) (i : Fin 7) (j : Fin r) : Finset (SepVertex r) :=
  insert none ((Finset.univ.filter fun k : Fin 7 ↦ k.val < i.val).image fun k ↦ some (k, j))

lemma backChain_card (r : ℕ) (i : Fin 7) (j : Fin r) :
    (backChain r i j).card = i.val + 1 := by
  rw [backChain, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun a b h ↦ by
      injection h with h'; exact Prod.mk.inj h' |>.1)]
  have hlt : (Finset.univ.filter fun k : Fin 7 ↦ k.val < i.val).card = i.val := by
    fin_cases i <;> decide
  omega

lemma backChain_isGeodesicChain (r : ℕ) (i : Fin 7) (j : Fin r) :
    IsSepGeodesicChain r (some (i, j)) (backChain r i j) := by
  refine ⟨none, (colWalk r j i.val i.isLt).reverse, ?_, ?_⟩
  · apply isGeodesic_of_length_eq_sepLayer_diff
    rw [Walk.length_reverse, colWalk_length]; simp only [sepLayer]; omega
  · intro u hu
    rw [Walk.support_reverse, List.mem_reverse]
    rw [backChain, Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with rfl | ⟨k, hk, rfl⟩
    · exact Walk.start_mem_support _
    · exact mem_colWalk_support r j i.isLt (Finset.mem_filter.mp hk).2.le

/-- Forward geodesic chain `{some (k, j) | i < k}` from `some (i, j)`. -/
def fwdChain (r : ℕ) (i : Fin 7) (j : Fin r) : Finset (SepVertex r) :=
  (Finset.univ.filter fun k : Fin 7 ↦ i.val < k.val).image fun k ↦ some (k, j)

lemma fwdChain_card (r : ℕ) (i : Fin 7) (j : Fin r) :
    (fwdChain r i j).card = 6 - i.val := by
  rw [fwdChain, Finset.card_image_of_injective _ (fun a b h ↦ by
    injection h with h'; exact Prod.mk.inj h' |>.1)]
  fin_cases i <;> decide

lemma fwdChain_isGeodesicChain (r : ℕ) (i : Fin 7) (j : Fin r) (hi : i.val < 6) :
    IsSepGeodesicChain r (some (i, j)) (fwdChain r i j) := by
  refine ⟨some (⟨i.val + (6 - i.val), by omega⟩, j),
    colSegWalk r j i (6 - i.val) (by omega),
    colSegWalk_isGeodesic r j i (6 - i.val) (by omega), ?_⟩
  intro u hu
  rw [fwdChain, Finset.mem_image] at hu
  rcases hu with ⟨k, hk, rfl⟩
  have hk_val := (Finset.mem_filter.mp hk).2
  have hk_lt : k.val < 7 := k.isLt
  have hk_eq : (⟨i.val + (k.val - i.val), by omega⟩ : Fin 7) = k := Fin.ext (by dsimp; omega)
  have hsupp := mem_colSegWalk_support r j i
    (m := k.val - i.val) (k := 6 - i.val) (by omega) (by omega)
  rwa [hk_eq] at hsupp

/-- Tail geodesic chain `{some (k, j') | m ≤ k}` when `some (i, j) ~ some (m, j')` with
`m = i + 1`. -/
lemma isGeodesicChain_colTail (r : ℕ) (i : Fin 7) (j j' : Fin r) (m : ℕ)
    (hm1 : 1 ≤ m) (hm6 : m ≤ 6) (hi_eq : i.val + 1 = m)
    (hadj : (sepGraph r).Adj (some (i, j)) (some (⟨m, by omega⟩, j'))) :
    IsSepGeodesicChain r (some (i, j))
      ((Finset.univ.filter fun k : Fin 7 ↦ m ≤ k.val).image fun k ↦ some (k, j')) := by
  let mFin : Fin 7 := ⟨m, by omega⟩
  have hmFin : mFin.val = m := rfl
  let w : (sepGraph r).Walk (some (i, j)) (some (⟨mFin.val + (6 - m), by omega⟩, j')) :=
    Walk.cons (v := some (mFin, j')) hadj (colSegWalk r j' mFin (6 - m) (by omega))
  refine ⟨some (⟨mFin.val + (6 - m), by omega⟩, j'), w, ?_, ?_⟩
  · apply isGeodesic_of_length_eq_sepLayer_diff
    have hlen : w.length = (6 - m) + 1 := by simp [w, colSegWalk_length]
    rw [hlen]; simp only [sepLayer]; omega
  · intro u hu
    rw [Finset.mem_image] at hu
    rcases hu with ⟨k, hk, rfl⟩
    have hmk := (Finset.mem_filter.mp hk).2
    have hk_lt : k.val < 7 := k.isLt
    simp only [w, Walk.support_cons, List.mem_cons]
    refine Or.inr ?_
    have hk_eq : (⟨mFin.val + (k.val - m), by omega⟩ : Fin 7) = k :=
      Fin.ext (by dsimp [mFin]; omega)
    have hs := mem_colSegWalk_support r j' mFin (m := k.val - m) (k := 6 - m) (by omega) (by omega)
    rwa [hk_eq] at hs

/-- Head geodesic chain `{some (k, j') | k ≤ m}` when `some (i, j) ~ some (m, j')` with
`i = m + 1`. -/
lemma isGeodesicChain_colHead (r : ℕ) (i : Fin 7) (j j' : Fin r) (m : ℕ)
    (hm6 : m < 6) (hi_eq : i.val = m + 1)
    (hadj : (sepGraph r).Adj (some (i, j)) (some (⟨m, by omega⟩, j'))) :
    IsSepGeodesicChain r (some (i, j))
      ((Finset.univ.filter fun k : Fin 7 ↦ k.val ≤ m).image fun k ↦ some (k, j')) := by
  let w : (sepGraph r).Walk (some (i, j)) none :=
    Walk.cons hadj (colWalk r j' m (by omega)).reverse
  refine ⟨none, w, ?_, ?_⟩
  · apply isGeodesic_of_length_eq_sepLayer_diff
    have hlen : w.length = (m + 1) + 1 := by simp [w, colWalk_length]
    rw [hlen]; simp only [sepLayer]; omega
  · intro u hu
    rw [Finset.mem_image] at hu
    rcases hu with ⟨k, hk, rfl⟩
    have hkm := (Finset.mem_filter.mp hk).2
    simp only [w, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
    exact Or.inr (mem_colWalk_support r j' (by omega) hkm)

private lemma isGeodesic_walk_spine_to_col3 {r : ℕ} (hr : 3 ≤ r) {i : Fin 7} {j j' : Fin r}
    (hsp : isSpineCoord i j) (hj'0 : j'.val ≠ 0)
    (w : (sepGraph r).Walk (some (i, j)) (some (⟨3, by decide⟩, j')))
    (hlen : w.length ≤ (i.val - 1) + 2 ∧ w.length ≤ (5 - i.val) + 2) :
    w.IsGeodesic := by
  apply le_antisymm _ (walk_dist_le w)
  obtain ⟨q, hq⟩ := ((sepGraph_connected r hr)
    (some (i, j)) (some (⟨3, by decide⟩, j'))).exists_walk_length_eq_dist
  rw [← hq]
  have hb := walk_from_spine_bound hsp (by simp [isSpineVertex, isSpineCoord, hj'0]) q
  simp only [sepLayer] at hb; omega

/-- Geodesic chain `{some (2, j'), some (3, j')}` from spine vertex `some (i, 0)` (`i ∈ {2, 3}`). -/
lemma isGeodesicChain_spine_to_col23 (r : ℕ) (hr : 3 ≤ r) (i : Fin 7) (j j' : Fin r)
    (hj0 : j.val = 0) (hj'0 : j'.val ≠ 0) (hi23 : i.val = 2 ∨ i.val = 3) :
    IsSepGeodesicChain r (some (i, j)) {some (⟨2, by decide⟩, j'), some (⟨3, by decide⟩, j')} := by
  have hr0 : 0 < r := by omega
  have hj_eq : j = ⟨0, hr0⟩ := Fin.ext hj0; subst hj_eq
  have hadj12 : (sepGraph r).Adj (some (⟨1, by decide⟩, ⟨0, hr0⟩))
      (some (⟨2, by decide⟩, j')) :=
    sepGraph_adj_nonspine (by simp [isSpineCoord]) (by simp [isSpineCoord, hj'0])
      (Or.inr (Or.inl rfl))
  rcases hi23 with hi2 | hi3
  · have hi_eq : i = ⟨2, by decide⟩ := Fin.ext hi2; subst hi_eq
    let w : (sepGraph r).Walk (some (⟨2, by decide⟩, ⟨0, hr0⟩))
        (some (⟨3, by decide⟩, j')) :=
      Walk.cons (v := some (⟨1, by decide⟩, ⟨0, hr0⟩))
        (sepGraph_adj_col ⟨0, hr0⟩ (Or.inr rfl))
        (Walk.cons (v := some (⟨2, by decide⟩, j')) hadj12
          (Walk.cons (sepGraph_adj_col j' (Or.inl rfl)) Walk.nil))
    refine ⟨some (⟨3, by decide⟩, j'), w,
      isGeodesic_walk_spine_to_col3 hr (by simp [isSpineCoord]) hj'0 w (by simp [w]), ?_⟩
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [w]
  · have hi_eq : i = ⟨3, by decide⟩ := Fin.ext hi3; subst hi_eq
    let w : (sepGraph r).Walk (some (⟨3, by decide⟩, ⟨0, hr0⟩))
        (some (⟨3, by decide⟩, j')) :=
      Walk.cons (v := some (⟨2, by decide⟩, ⟨0, hr0⟩))
        (sepGraph_adj_col ⟨0, hr0⟩ (Or.inr rfl))
        (Walk.cons (v := some (⟨1, by decide⟩, ⟨0, hr0⟩))
          (sepGraph_adj_col ⟨0, hr0⟩ (Or.inr rfl))
          (Walk.cons (v := some (⟨2, by decide⟩, j')) hadj12
            (Walk.cons (sepGraph_adj_col j' (Or.inl rfl)) Walk.nil)))
    refine ⟨some (⟨3, by decide⟩, j'), w,
      isGeodesic_walk_spine_to_col3 hr (by simp [isSpineCoord]) hj'0 w (by simp [w]), ?_⟩
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [w]

/-- Geodesic chain `{some (4, j'), some (3, j')}` from spine vertex `some (4, 0)`. -/
lemma isGeodesicChain_spine4_to_col43 (r : ℕ) (hr : 3 ≤ r) (i : Fin 7) (j j' : Fin r)
    (hj0 : j.val = 0) (hj'0 : j'.val ≠ 0) (hi4 : i.val = 4) :
    IsSepGeodesicChain r (some (i, j)) {some (⟨4, by decide⟩, j'), some (⟨3, by decide⟩, j')} := by
  have hr0 : 0 < r := by omega
  have hj_eq : j = ⟨0, hr0⟩ := Fin.ext hj0; subst hj_eq
  have hi_eq : i = ⟨4, by decide⟩ := Fin.ext hi4; subst hi_eq
  have hadj54 : (sepGraph r).Adj (some (⟨5, by decide⟩, ⟨0, hr0⟩))
      (some (⟨4, by decide⟩, j')) :=
    sepGraph_adj_nonspine (by simp [isSpineCoord]) (by simp [isSpineCoord, hj'0])
      (Or.inr (Or.inr rfl))
  let w : (sepGraph r).Walk (some (⟨4, by decide⟩, ⟨0, hr0⟩))
      (some (⟨3, by decide⟩, j')) :=
    Walk.cons (v := some (⟨5, by decide⟩, ⟨0, hr0⟩))
      (sepGraph_adj_col ⟨0, hr0⟩ (Or.inl rfl))
      (Walk.cons (v := some (⟨4, by decide⟩, j')) hadj54
        (Walk.cons (sepGraph_adj_col j' (Or.inr rfl)) Walk.nil))
  refine ⟨some (⟨3, by decide⟩, j'), w,
    isGeodesic_walk_spine_to_col3 hr (by simp [isSpineCoord]) hj'0 w (by simp [w]), ?_⟩
  intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl <;> simp [w]

private lemma vertexPositionNum_sepGraph_some_le_of_col_chains (r : ℕ) (hr : 3 ≤ r)
    (i : Fin 7) (j : Fin r) (C_col : Fin r → Finset (SepVertex r))
    (hCcol_in_col : ∀ j' : Fin r, ∀ u ∈ C_col j', ∃ k : Fin 7, u = some (k, j'))
    (hCcol_nonempty : ∀ j' : Fin r, (C_col j').Nonempty)
    (hCcol_geo : ∀ j' ∈ Finset.univ.erase j, IsSepGeodesicChain r (some (i, j)) (C_col j'))
    (hzero : j.val = 0 → ∀ j' ∈ Finset.univ.erase j, 2 ≤ (C_col j').card)
    (hnonzero : j.val ≠ 0 →
      ∀ j' ∈ (Finset.univ.erase j).erase ⟨0, by omega⟩, 3 ≤ (C_col j').card) :
    vertexPositionNum (sepGraph r) (some (i, j)) ≤ 6 * r - 4 := by
  classical
  have hr0 : 0 < r := by omega
  let v : SepVertex r := some (i, j)
  obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq (sepGraph r) v
  rw [← hcard]
  by_cases hvS : v ∈ S
  · have hsub : S ⊆ {v} := by
      intro y hy; rw [Finset.mem_singleton]; by_contra hyv
      exact hS.not_mem_self ((sepGraph_connected r hr) v y) hy hyv hvS
    exact (Finset.card_le_card hsub).trans (by simp; omega)
  · let cols : Finset (Finset (SepVertex r)) := (Finset.univ.erase j).image C_col
    let chains : Finset (Finset (SepVertex r)) :=
      insert (backChain r i j) (insert (fwdChain r i j) cols)
    have hback_ne_fwd : backChain r i j ≠ fwdChain r i j := by
      intro h; have hnone : none ∈ fwdChain r i j := h ▸ Finset.mem_insert_self none _
      simp [fwdChain] at hnone
    have hback_not_cols : backChain r i j ∉ cols := by
      rw [Finset.mem_image]; rintro ⟨j', _, h⟩
      rcases hCcol_in_col j' none (h ▸ Finset.mem_insert_self none _) with ⟨_, h'⟩; simp at h'
    have hfwd_not_cols : fwdChain r i j ∉ cols := by
      rw [Finset.mem_image]; rintro ⟨j', hj', h⟩
      obtain ⟨w, hw⟩ := hCcol_nonempty j'
      rcases hCcol_in_col j' w hw with ⟨k, rfl⟩
      have hw' : some (k, j') ∈ fwdChain r i j := h.symm ▸ hw
      rw [fwdChain, Finset.mem_image] at hw'
      rcases hw' with ⟨_, _, h'⟩; injection h' with h''
      exact (Finset.mem_erase.mp hj').1 (Prod.mk.inj h'').2.symm
    have hCcol_inj : ∀ j₁ ∈ Finset.univ.erase j, ∀ j₂ ∈ Finset.univ.erase j,
        C_col j₁ = C_col j₂ → j₁ = j₂ := by
      intro j₁ _ j₂ _ heq
      obtain ⟨u, hu⟩ := hCcol_nonempty j₁
      rcases hCcol_in_col j₁ u hu with ⟨_, rfl⟩
      rcases hCcol_in_col j₂ _ (heq ▸ hu) with ⟨_, h'⟩
      injection h' with h''; exact (Prod.mk.inj h'').2
    have hchains_card : chains.card = r + 1 := by
      have hj_lt : j.val < r := j.isLt
      dsimp only [chains]
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert]; exact not_or.mpr ⟨hback_ne_fwd, hback_not_cols⟩),
        Finset.card_insert_of_notMem hfwd_not_cols, Finset.card_image_of_injOn hCcol_inj,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    have hloc : ∀ C ∈ chains, ∀ w ∈ C,
        (C = backChain r i j ∧ (w = none ∨ ∃ k : Fin 7, w = some (k, j) ∧ k.val < i.val)) ∨
        (C = fwdChain r i j ∧ ∃ k : Fin 7, w = some (k, j) ∧ i.val < k.val) ∨
        (∃ j' ∈ Finset.univ.erase j, C = C_col j' ∧ ∃ k : Fin 7, w = some (k, j')) := by
      intro C hC w hw
      dsimp only [chains] at hC; simp only [Finset.mem_insert] at hC
      rcases hC with rfl | rfl | hcols
      · rw [backChain, Finset.mem_insert, Finset.mem_image] at hw
        rcases hw with rfl | ⟨k, hk, rfl⟩
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact Or.inl ⟨rfl, Or.inr ⟨k, rfl, (Finset.mem_filter.mp hk).2⟩⟩
      · rw [fwdChain, Finset.mem_image] at hw
        rcases hw with ⟨k, hk, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, k, rfl, (Finset.mem_filter.mp hk).2⟩)
      · rw [Finset.mem_image] at hcols
        rcases hcols with ⟨j', hj', rfl⟩
        exact Or.inr (Or.inr ⟨j', hj', rfl, hCcol_in_col j' w hw⟩)
    have hsub : ∀ C ∈ chains, C ⊆ Finset.univ.erase v := by
      intro C hC u hu
      rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ u⟩
      rcases hloc C hC u hu with ⟨_, rfl | ⟨k, rfl, hk⟩⟩ | ⟨_, k, rfl, hk⟩ | ⟨j', hj', _, k, rfl⟩
      · simp [v]
      · intro heq; injection heq with h'; have := congrArg Fin.val (Prod.mk.inj h').1; omega
      · intro heq; injection heq with h'; have := congrArg Fin.val (Prod.mk.inj h').1; omega
      · intro heq; injection heq with h'; exact (Finset.mem_erase.mp hj').1 (Prod.mk.inj h').2
    have hdisj : (chains : Set (Finset (SepVertex r))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      change Disjoint C₁ C₂; rw [Finset.disjoint_left]; intro u hu₁ hu₂
      rcases hloc C₁ hC₁ u hu₁ with ⟨rfl, h1⟩ | ⟨rfl, k₁, hu1, hk₁⟩ | ⟨j₁, hj₁, rfl, k₁, hu1⟩ <;>
      rcases hloc C₂ hC₂ u hu₂ with ⟨hC2, h2⟩ | ⟨hC2, k₂, hu2, hk₂⟩ | ⟨j₂, hj₂, hC2, k₂, hu2⟩
      · exact hne hC2.symm
      · rcases h1 with rfl | ⟨k₁, hu1, hk₁⟩
        · simp at hu2
        · rw [hu1] at hu2; injection hu2 with h'; have := congrArg Fin.val (Prod.mk.inj h').1; omega
      · rcases h1 with rfl | ⟨k₁, hu1, _⟩
        · simp at hu2
        · rw [hu1] at hu2; injection hu2 with h'
          exact (Finset.mem_erase.mp hj₂).1 (Prod.mk.inj h').2.symm
      · rcases h2 with rfl | ⟨k₂, hu2, hk₂⟩
        · simp at hu1
        · rw [hu1] at hu2; injection hu2 with h'; have := congrArg Fin.val (Prod.mk.inj h').1; omega
      · exact hne hC2.symm
      · rw [hu1] at hu2; injection hu2 with h'
        exact (Finset.mem_erase.mp hj₂).1 (Prod.mk.inj h').2.symm
      · rcases h2 with rfl | ⟨k₂, hu2, _⟩
        · simp at hu1
        · rw [hu1] at hu2; injection hu2 with h'
          exact (Finset.mem_erase.mp hj₁).1 (Prod.mk.inj h').2
      · rw [hu1] at hu2; injection hu2 with h'
        exact (Finset.mem_erase.mp hj₁).1 (Prod.mk.inj h').2
      · rw [hu1] at hu2; injection hu2 with h'; have hj12 : j₁ = j₂ := (Prod.mk.inj h').2
        subst hj12; exact hne hC2.symm
    have hgeo : ∀ C ∈ chains, IsSepGeodesicChain r v C := by
      intro C hC
      dsimp only [chains] at hC; simp only [Finset.mem_insert] at hC
      rcases hC with rfl | rfl | hcols
      · exact backChain_isGeodesicChain r i j
      · by_cases hi6 : i.val < 6
        · exact fwdChain_isGeodesicChain r i j hi6
        · have hemp : fwdChain r i j = ∅ := by
            ext u; simp only [fwdChain, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
            intro k hk _; omega
          rw [hemp]; exact ⟨v, Walk.nil, by simp, by simp⟩
      · rw [Finset.mem_image] at hcols
        rcases hcols with ⟨j', hj', rfl⟩
        exact hCcol_geo j' hj'
    have hcols_ge : 2 * (r - 1) ≤ (Finset.univ.erase j).sum (fun j' ↦ (C_col j').card) := by
      have hj_lt : j.val < r := j.isLt
      by_cases hj0 : j.val = 0
      · calc 2 * (r - 1) = (Finset.univ.erase j).sum (fun _ ↦ 2) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
          _ ≤ (Finset.univ.erase j).sum (fun j' ↦ (C_col j').card) :=
              Finset.sum_le_sum (hzero hj0)
      · let j₀ : Fin r := ⟨0, hr0⟩
        have hj₀_mem : j₀ ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨fun h ↦ hj0 (congrArg Fin.val h).symm, Finset.mem_univ j₀⟩
        let rest := (Finset.univ.erase j).erase j₀
        have hrest_card : rest.card = r - 2 := by
          rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]; omega
        have hsum_split : (Finset.univ.erase j).sum (fun j' ↦ (C_col j').card) =
            (C_col j₀).card + rest.sum (fun j' ↦ (C_col j').card) :=
          (Finset.add_sum_erase _ _ hj₀_mem).symm
        have hj₀_ge : 1 ≤ (C_col j₀).card := Finset.card_pos.mpr (hCcol_nonempty j₀)
        have hrest_sum : 3 * (r - 2) ≤ rest.sum (fun j' ↦ (C_col j').card) := by
          calc 3 * (r - 2) = rest.sum (fun _ ↦ 3) := by
                rw [Finset.sum_const, hrest_card, smul_eq_mul, Nat.mul_comm]
            _ ≤ rest.sum (fun j' ↦ (C_col j').card) := Finset.sum_le_sum (hnonzero hj0)
        rw [hsum_split]; omega
    have hsum_ge : 2 * r + 5 ≤ chains.sum Finset.card := by
      have hj_lt : j.val < r := j.isLt
      have hchains_sum : chains.sum Finset.card =
          (backChain r i j).card + (fwdChain r i j).card +
            (Finset.univ.erase j).sum (fun j' ↦ (C_col j').card) := by
        dsimp only [chains]
        rw [Finset.sum_insert (by
            simp only [Finset.mem_insert]; exact not_or.mpr ⟨hback_ne_fwd, hback_not_cols⟩),
          Finset.sum_insert hfwd_not_cols, Finset.sum_image hCcol_inj]
        omega
      have hbf : (backChain r i j).card + (fwdChain r i j).card = 7 := by
        rw [backChain_card, fwdChain_card]; omega
      rw [hchains_sum, hbf]; omega
    have hbound := card_le_of_disjoint_geodesic_chains r hS hvS chains hsub hdisj hgeo
    omega

/-- Upper bound `p_v(G(r)) ≤ 6r - 4` for `v = some (i, j)` with `i.val ≤ 3`. -/
lemma vertexPositionNum_sepGraph_some_le_of_le_three (r : ℕ) (hr : 3 ≤ r)
    (i : Fin 7) (j : Fin r) (hi3 : i.val ≤ 3) :
    vertexPositionNum (sepGraph r) (some (i, j)) ≤ 6 * r - 4 := by
  have hr0 : 0 < r := by omega
  let C_col (j' : Fin r) : Finset (SepVertex r) :=
    if i.val = 0 then
      (Finset.univ.filter fun k : Fin 7 ↦ 1 ≤ k.val).image fun k ↦ some (k, j')
    else if i.val = 1 then
      if j'.val = 0 then {some (⟨0, by decide⟩, j')}
      else (Finset.univ.filter fun k : Fin 7 ↦ 2 ≤ k.val).image fun k ↦ some (k, j')
    else if j.val = 0 then
      {some (⟨2, by decide⟩, j'), some (⟨3, by decide⟩, j')}
    else if j'.val = 0 then
      {some (⟨1, by decide⟩, j'), some (⟨0, by decide⟩, j')}
    else if i.val = 2 then
      (Finset.univ.filter fun k : Fin 7 ↦ 3 ≤ k.val).image fun k ↦ some (k, j')
    else
      (Finset.univ.filter fun k : Fin 7 ↦ 4 ≤ k.val).image fun k ↦ some (k, j')
  have hinj_col : ∀ j' : Fin r,
      Function.Injective (fun k : Fin 7 ↦ (some (k, j') : SepVertex r)) :=
    fun j' a b h ↦ by injection h with h'; exact (Prod.mk.inj h').1
  have hCcol_in_col : ∀ j' : Fin r, ∀ u ∈ C_col j', ∃ k : Fin 7, u = some (k, j') := by
    intro j' u hu; dsimp only [C_col] at hu; split_ifs at hu
    all_goals first
      | (rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩)
      | (simp only [Finset.mem_insert, Finset.mem_singleton] at hu
         rcases hu with rfl | rfl <;> exact ⟨_, rfl⟩)
  have hCcol_nonempty : ∀ j' : Fin r, (C_col j').Nonempty := by
    intro j'; dsimp only [C_col]; split_ifs
    · exact Finset.Nonempty.image ⟨(⟨1, by decide⟩ : Fin 7), by decide⟩ _
    · exact ⟨_, Finset.mem_singleton_self _⟩
    · exact Finset.Nonempty.image ⟨(⟨2, by decide⟩ : Fin 7), by decide⟩ _
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact Finset.Nonempty.image ⟨(⟨3, by decide⟩ : Fin 7), by decide⟩ _
    · exact Finset.Nonempty.image ⟨(⟨4, by decide⟩ : Fin 7), by decide⟩ _
  refine vertexPositionNum_sepGraph_some_le_of_col_chains r hr i j C_col
    hCcol_in_col hCcol_nonempty ?_ ?_ ?_
  · intro j' hj'
    have hj'_ne : j' ≠ j := (Finset.mem_erase.mp hj').1
    dsimp only [C_col]; split_ifs with hi0 hi1 hj'0 hj0 hj'0' hi2
    · exact isGeodesicChain_colTail r i j j' 1 (by decide) (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hi0]) (by simp [isSpineCoord])
          (Or.inr (Or.inl (by dsimp; omega))))
    · let w : (sepGraph r).Walk (some (i, j)) (some (⟨0, by decide⟩, j')) :=
        Walk.cons (sepGraph_adj_nonspine (by simp [isSpineCoord, hi1])
          (by simp [isSpineCoord]) (Or.inr (Or.inr (by dsimp; omega)))) Walk.nil
      refine ⟨some (⟨0, by decide⟩, j'), w, ?_, ?_⟩
      · apply isGeodesic_of_length_eq_sepLayer_diff
        simp only [w, sepLayer, Walk.length_cons, Walk.length_nil]; omega
      · intro u hu; rw [Finset.mem_singleton] at hu; subst hu; simp [w]
    · exact isGeodesicChain_colTail r i j j' 2 (by decide) (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hi1]) (by simp [isSpineCoord, hj'0])
          (Or.inr (Or.inl (by dsimp; omega))))
    · exact isGeodesicChain_spine_to_col23 r hr i j j' hj0
        (fun h ↦ hj'_ne (Fin.ext (h.trans hj0.symm))) (by omega)
    · have hj'_eq : j' = ⟨0, hr0⟩ := Fin.ext hj'0'; subst hj'_eq
      let w : (sepGraph r).Walk (some (i, j)) (some (⟨0, by decide⟩, ⟨0, hr0⟩)) :=
        if hi2' : i.val = 2 then
          Walk.cons (v := some (⟨1, by decide⟩, ⟨0, hr0⟩))
            (sepGraph_adj_nonspine (by simp [isSpineCoord, hj0]) (by simp [isSpineCoord])
              (Or.inr (Or.inr (by dsimp; omega))))
            (Walk.cons (sepGraph_adj_col ⟨0, hr0⟩ (Or.inr rfl)) Walk.nil)
        else
          Walk.cons (v := some (⟨2, by decide⟩, j))
            (sepGraph_adj_col j (Or.inr (by dsimp; omega)))
            (Walk.cons (v := some (⟨1, by decide⟩, ⟨0, hr0⟩))
              (sepGraph_adj_nonspine (by simp [isSpineCoord, hj0]) (by simp [isSpineCoord])
                (Or.inr (Or.inr rfl)))
              (Walk.cons (sepGraph_adj_col ⟨0, hr0⟩ (Or.inr rfl)) Walk.nil))
      refine ⟨some (⟨0, by decide⟩, ⟨0, hr0⟩), w, ?_, ?_⟩
      · apply isGeodesic_of_length_eq_sepLayer_diff
        have hwlen : w.length = i.val := by
          dsimp only [w]; split_ifs <;> (simp only [Walk.length_cons, Walk.length_nil]; omega)
        rw [hwlen]; simp only [sepLayer]; omega
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        dsimp only [w]; split_ifs <;> (rcases hu with rfl | rfl <;> simp)
    · exact isGeodesicChain_colTail r i j j' 3 (by decide) (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hj0]) (by simp [isSpineCoord, hj'0'])
          (Or.inr (Or.inl (by dsimp; omega))))
    · exact isGeodesicChain_colTail r i j j' 4 (by decide) (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hj0]) (by simp [isSpineCoord, hj'0'])
          (Or.inr (Or.inl (by dsimp; omega))))
  · intro hj0 j' hj'
    have hj'_ne0 : j'.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj').1 (Fin.ext (h.trans hj0.symm))
    dsimp only [C_col]; split_ifs
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_ge 1 (by decide))
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_ge 2 (by decide))
    · rw [Finset.card_pair (by intro h; injection h with h'; simp at h')]
  · intro hj0 j' hj'
    have hj'_ne0 : j'.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj').1 (Fin.ext h)
    dsimp only [C_col]; split_ifs
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_ge 1 (by decide))
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_ge 2 (by decide))
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_ge 3 (by decide))
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_ge 4 (by decide))

/-- Upper bound `p_v(G(r)) ≤ 6r - 4` for `v = some (i, j)` with `4 ≤ i.val`. -/
lemma vertexPositionNum_sepGraph_some_le_of_ge_four (r : ℕ) (hr : 3 ≤ r)
    (i : Fin 7) (j : Fin r) (hi4 : 4 ≤ i.val) :
    vertexPositionNum (sepGraph r) (some (i, j)) ≤ 6 * r - 4 := by
  let C_col (j' : Fin r) : Finset (SepVertex r) :=
    if i.val = 6 then
      (Finset.univ.filter fun k : Fin 7 ↦ k.val ≤ 5).image fun k ↦ some (k, j')
    else if i.val = 5 then
      if j'.val = 0 then {some (⟨6, by decide⟩, j')}
      else (Finset.univ.filter fun k : Fin 7 ↦ k.val ≤ 4).image fun k ↦ some (k, j')
    else if j.val = 0 then
      {some (⟨4, by decide⟩, j'), some (⟨3, by decide⟩, j')}
    else if j'.val = 0 then
      {some (⟨5, by decide⟩, j'), some (⟨6, by decide⟩, j')}
    else
      (Finset.univ.filter fun k : Fin 7 ↦ k.val ≤ 3).image fun k ↦ some (k, j')
  have hinj_col : ∀ j' : Fin r,
      Function.Injective (fun k : Fin 7 ↦ (some (k, j') : SepVertex r)) :=
    fun j' a b h ↦ by injection h with h'; exact (Prod.mk.inj h').1
  have hCcol_in_col : ∀ j' : Fin r, ∀ u ∈ C_col j', ∃ k : Fin 7, u = some (k, j') := by
    intro j' u hu; dsimp only [C_col] at hu; split_ifs at hu
    all_goals first
      | (rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩)
      | (simp only [Finset.mem_insert, Finset.mem_singleton] at hu
         rcases hu with rfl | rfl <;> exact ⟨_, rfl⟩)
  have hCcol_nonempty : ∀ j' : Fin r, (C_col j').Nonempty := by
    intro j'; dsimp only [C_col]; split_ifs
    · exact Finset.Nonempty.image ⟨(⟨0, by decide⟩ : Fin 7), by decide⟩ _
    · exact ⟨_, Finset.mem_singleton_self _⟩
    · exact Finset.Nonempty.image ⟨(⟨0, by decide⟩ : Fin 7), by decide⟩ _
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact Finset.Nonempty.image ⟨(⟨0, by decide⟩ : Fin 7), by decide⟩ _
  refine vertexPositionNum_sepGraph_some_le_of_col_chains r hr i j C_col
    hCcol_in_col hCcol_nonempty ?_ ?_ ?_
  · intro j' hj'
    have hj'_ne : j' ≠ j := (Finset.mem_erase.mp hj').1
    dsimp only [C_col]; split_ifs with hi6 hi5 hj'0 hj0 hj'0'
    · exact isGeodesicChain_colHead r i j j' 5 (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hi6]) (by simp [isSpineCoord])
          (Or.inr (Or.inr (by dsimp; omega))))
    · let w : (sepGraph r).Walk (some (i, j)) (some (⟨6, by decide⟩, j')) :=
        Walk.cons (sepGraph_adj_nonspine (by simp [isSpineCoord, hi5])
          (by simp [isSpineCoord]) (Or.inr (Or.inl (by dsimp; omega)))) Walk.nil
      refine ⟨some (⟨6, by decide⟩, j'), w, ?_, ?_⟩
      · apply isGeodesic_of_length_eq_sepLayer_diff
        simp only [w, sepLayer, Walk.length_cons, Walk.length_nil]; omega
      · intro u hu; rw [Finset.mem_singleton] at hu; subst hu; simp [w]
    · exact isGeodesicChain_colHead r i j j' 4 (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hi5]) (by simp [isSpineCoord, hj'0])
          (Or.inr (Or.inr (by dsimp; omega))))
    · exact isGeodesicChain_spine4_to_col43 r hr i j j' hj0
        (fun h ↦ hj'_ne (Fin.ext (h.trans hj0.symm))) (by omega)
    · exact isGeodesicChain_colTail r i j j' 5 (by decide) (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hj0]) (by simp [isSpineCoord])
          (Or.inr (Or.inl (by dsimp; omega))))
    · exact isGeodesicChain_colHead r i j j' 3 (by decide) (by omega)
        (sepGraph_adj_nonspine (by simp [isSpineCoord, hj0]) (by simp [isSpineCoord, hj'0'])
          (Or.inr (Or.inr (by dsimp; omega))))
  · intro hj0 j' hj'
    have hj'_ne0 : j'.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj').1 (Fin.ext (h.trans hj0.symm))
    dsimp only [C_col]; split_ifs
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_le 5 (by decide) (by decide))
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_le 4 (by decide) (by decide))
    · rw [Finset.card_pair (by intro h; injection h with h'; simp at h')]
  · intro hj0 j' hj'
    have hj'_ne0 : j'.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj').1 (Fin.ext h)
    dsimp only [C_col]; split_ifs
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_le 5 (by decide) (by decide))
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_le 4 (by decide) (by decide))
    · rw [Finset.card_image_of_injective _ (hinj_col j')]
      exact le_trans (by decide) (card_fin7_le 3 (by decide) (by decide))

/-- Lemma 2.3 (`\mathrm{vp}(G(r)) = 6r - 4`): for $r \ge 3$, $\mathrm{vp}(G(r)) = 6r - 4$. -/
theorem upperVertexPositionNum_sepGraph (r : ℕ) (hr : 3 ≤ r) :
    upperVertexPositionNum (sepGraph r) = 6 * r - 4 := by
  have hr0 : 0 < r := by omega
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    cases v with
    | none => exact (vertexPositionNum_sepGraph_none_le r hr).trans (by omega)
    | some a =>
      rcases a with ⟨i, j⟩
      by_cases hi3 : i.val ≤ 3
      · exact vertexPositionNum_sepGraph_some_le_of_le_three r hr i j hi3
      · exact vertexPositionNum_sepGraph_some_le_of_ge_four r hr i j (by omega)
  · let v₀ : SepVertex r := some (⟨3, by decide⟩, ⟨0, hr0⟩)
    calc 6 * r - 4 = (vpWitness r).card := (vpWitness_card r hr).symm
      _ ≤ vertexPositionNum (sepGraph r) v₀ :=
        (isVertexPositionSet_vpWitness r hr).card_le_vertexPositionNum
      _ ≤ upperVertexPositionNum (sepGraph r) :=
        vertexPositionNum_le_upperVertexPositionNum (sepGraph r) v₀

end UpperVertexPosition

end Papers.arxiv_2209_00359
