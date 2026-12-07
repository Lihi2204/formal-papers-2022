module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02599.Defs
public import Papers.arxiv_2202_02599.StrongOrdering
import Mathlib.Data.Finset.Sort

/-!
# Cerioli et al. Longest-Path Edge-Hitting Lemma for Bipartite Permutation Graphs

This module proves the Spinrad–Brandstädt–Stewart canonical Hamiltonian path theorem for
connected bipartite permutation graphs and derives the Cerioli et al. (2018) longest-path
edge-hitting lemma cited in Section 4.2 of Gómez and Gutiérrez, *Path eccentricity of graphs*
(`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Cut-box adjacency for strong bipartite orderings**:
  `IsStrongBipartiteOrdering.adj_of_cross_box`.
- **Cerioli et al. (2018) longest-path edge-hitting lemma**:
  `cerioli_longestPath_meets_edge`.

## Source correspondence

- `longest.tex` lines 202–205 (Cerioli et al., 2018): `cerioli_longestPath_meets_edge`.

## Formalization Notes

None in the material formalized in this module (using the paper's standing connectedness
assumption from `intro.tex` line 1).
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

section CerioliLongestBPG

variable {V : Type*}

/-- Cut-box adjacency lemma for strong bipartite orderings: if `i ≤ t ≤ k`, `c ≤ s ≤ d`,
`(xOrd i).1 ~ (yOrd d).1`, and `(xOrd k).1 ~ (yOrd c).1`, then `(xOrd t).1 ~ (yOrd s).1`. -/
theorem IsStrongBipartiteOrdering.adj_of_cross_box {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd)
    {i t k : Fin n} {c s d : Fin m} (hit : i ≤ t) (htk : t ≤ k) (hcs : c ≤ s) (hsd : s ≤ d)
    (hid : G.Adj (xOrd i).1 (yOrd d).1) (hkc : G.Adj (xOrd k).1 (yOrd c).1) :
    G.Adj (xOrd t).1 (yOrd s).1 := by
  have hcross := hS.cross (le_trans hit htk) (le_trans hcs hsd) hid hkc
  have htc := hS.xConvex hit htk hcross.1 hkc
  have htd := hS.xConvex hit htk hid hcross.2
  exact hS.yConvex hcs hsd htc htd

/-! ### Part 1: Canonical Hamiltonian Path Theorem for Bipartite Permutation Graphs -/

/-- Number of adjacent pairs in a list where one element satisfies `P_A` and the other `P_B`. -/
private def countCrossPairs {α : Type*} (P_A P_B : α → Prop) [DecidablePred P_A]
    [DecidablePred P_B] : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs =>
    (if (P_A x ∧ P_B y) ∨ (P_B x ∧ P_A y) then 1 else 0) + countCrossPairs P_A P_B (y :: xs)

/-- Exact degree-sum identity along a list `l` (without `ℕ`-subtraction hazards):
`2 * #{z ∈ l : P z} = #(adjacent pairs with P on left) + #(adjacent pairs with P on right)
  + [P (head l)] + [P (getLast l)]`, written using simple additive bounds:
1. If every adjacent edge incident to `P_A` goes to `P_B`, then
   `2 * countP P_A l ≤ countCrossPairs P_A P_B l + [P_A head] + [P_A last]`.
2. If `P_A` and `P_B` are disjoint, then
   `countCrossPairs P_A P_B l + countCrossPairs P_B (¬P_A ∧ ¬P_B) l + [P_B head] + [P_B last]
     ≤ 2 * countP P_B l`. -/
private theorem two_mul_countP_le_cross_add_ends {P_A P_B : V → Prop}
    [DecidablePred P_A] [DecidablePred P_B] (hdisj : ∀ z, ¬ (P_A z ∧ P_B z)) :
    ∀ (l : List V) (hl : l ≠ []),
      (∀ x y, (x :: y :: [] <:+: l ∨ y :: x :: [] <:+: l) → P_A x → P_B y) →
      2 * (l.countP (fun z ↦ decide (P_A z))) ≤
        countCrossPairs P_A P_B l +
          (if P_A (l.head hl) then 1 else 0) +
          (if P_A (l.getLast hl) then 1 else 0) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro _ _; simp only [List.countP_cons, List.countP_nil, countCrossPairs, List.head_cons,
        List.getLast_singleton]
      by_cases hx : P_A x <;> simp [hx]
    | cons y ys =>
      intro _ hpair
      have hxy : P_A x → P_B y := hpair x y (Or.inl ⟨[], ys, rfl⟩)
      have hyx : P_A y → P_B x := hpair y x (Or.inr ⟨[], ys, rfl⟩)
      have ih_rec := ih (List.cons_ne_nil y ys) fun u v huv huA ↦
        hpair u v (huv.elim (fun ⟨p, s, h⟩ ↦ Or.inl ⟨x :: p, s, by simp [h]⟩)
          (fun ⟨p, s, h⟩ ↦ Or.inr ⟨x :: p, s, by simp [h]⟩)) huA
      rw [List.getLast_cons (List.cons_ne_nil y ys)]
      have hcp : countCrossPairs P_A P_B (x :: y :: ys) =
          (if (P_A x ∧ P_B y) ∨ (P_B x ∧ P_A y) then 1 else 0) +
            countCrossPairs P_A P_B (y :: ys) := rfl
      rw [hcp, List.head_cons]
      rw [List.head_cons] at ih_rec
      have hc : (x :: y :: ys).countP (fun z ↦ decide (P_A z)) =
          (if P_A x then 1 else 0) + (y :: ys).countP (fun z ↦ decide (P_A z)) := by
        rw [List.countP_cons]; split_ifs <;> simp_all [Nat.add_comm]
      rw [hc]
      by_cases hx : P_A x <;> by_cases hy : P_A y
      · exact absurd ⟨hy, hxy hx⟩ (hdisj y)
      · have hby := hxy hx
        simp only [hx, hy, ↓reduceIte] at ih_rec ⊢
        split_ifs at ih_rec ⊢ <;> first | omega | simp_all
      · have hbx := hyx hy
        simp only [hx, hy, ↓reduceIte] at ih_rec ⊢
        split_ifs at ih_rec ⊢ <;> first | omega | simp_all
      · simp only [hx, hy, ↓reduceIte] at ih_rec ⊢
        split_ifs at ih_rec ⊢ <;> omega

private theorem cross_add_ends_le_two_mul_countP (P_A P_B : V → Prop) [DecidablePred P_A]
    [DecidablePred P_B] (hdisj : ∀ z, ¬ (P_A z ∧ P_B z)) :
    ∀ (l : List V) (hl : l ≠ []),
      countCrossPairs P_A P_B l +
        countCrossPairs P_B (fun z ↦ ¬ P_A z ∧ ¬ P_B z) l +
        (if P_B (l.head hl) then 1 else 0) +
        (if P_B (l.getLast hl) then 1 else 0) ≤
        2 * (l.countP (fun z ↦ decide (P_B z))) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro _; simp only [countCrossPairs, List.head_cons, List.getLast_singleton,
        List.countP_cons, List.countP_nil]
      by_cases hx : P_B x <;> simp [hx]
    | cons y ys =>
      intro _
      have ih_rec := ih (List.cons_ne_nil y ys)
      rw [List.getLast_cons (List.cons_ne_nil y ys)]
      have hcp1 : countCrossPairs P_A P_B (x :: y :: ys) =
          (if (P_A x ∧ P_B y) ∨ (P_B x ∧ P_A y) then 1 else 0) +
            countCrossPairs P_A P_B (y :: ys) := rfl
      have hcp2 : countCrossPairs P_B (fun z ↦ ¬ P_A z ∧ ¬ P_B z) (x :: y :: ys) =
          (if (P_B x ∧ ¬ P_A y ∧ ¬ P_B y) ∨ ((¬ P_A x ∧ ¬ P_B x) ∧ P_B y) then 1 else 0) +
            countCrossPairs P_B (fun z ↦ ¬ P_A z ∧ ¬ P_B z) (y :: ys) := rfl
      rw [hcp1, hcp2, List.head_cons]
      rw [List.head_cons] at ih_rec
      have hc : (x :: y :: ys).countP (fun z ↦ decide (P_B z)) =
          (if P_B x then 1 else 0) + (y :: ys).countP (fun z ↦ decide (P_B z)) := by
        rw [List.countP_cons]; split_ifs <;> simp_all [Nat.add_comm]
      rw [hc]
      have hx := hdisj x; have hy := hdisj y
      by_cases hxA : P_A x <;> by_cases hxB : P_B x <;>
        by_cases hyA : P_A y <;> by_cases hyB : P_B y <;>
        simp_all <;> omega

private theorem countCrossPairs_ge_one_of_split {P_A P_B : V → Prop}
    [DecidablePred P_A] [DecidablePred P_B] :
    ∀ {l : List V}, (∃ z ∈ l, P_A z ∨ P_B z) → (∃ z ∈ l, ¬ P_A z ∧ ¬ P_B z) →
      1 ≤ countCrossPairs (fun z ↦ P_A z ∨ P_B z) (fun z ↦ ¬ P_A z ∧ ¬ P_B z) l := by
  intro l h1 h2
  induction l with
  | nil => obtain ⟨_, hu, _⟩ := h1; simp at hu
  | cons x xs ih =>
    obtain ⟨u, hu, huP⟩ := h1; obtain ⟨v, hv, hvP⟩ := h2
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hu hv
      subst hu; subst hv; tauto
    | cons y ys =>
      simp only [countCrossPairs]
      by_cases hx : P_A x ∨ P_B x <;> by_cases hy : P_A y ∨ P_B y
      · have hv' : ∃ z ∈ y :: ys, ¬ P_A z ∧ ¬ P_B z := by
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd hx (not_or.mpr hvP)
          · exact ⟨v, hv', hvP⟩
        have := ih ⟨y, List.mem_cons_self, hy⟩ hv'; omega
      · have hnot : ¬ P_A y ∧ ¬ P_B y := not_or.mp hy
        have hc : ((P_A x ∨ P_B x) ∧ (¬ P_A y ∧ ¬ P_B y)) ∨
            ((¬ P_A x ∧ ¬ P_B x) ∧ (P_A y ∨ P_B y)) := Or.inl ⟨hx, hnot⟩
        simp only [hc, ↓reduceIte]; omega
      · have hnot : ¬ P_A x ∧ ¬ P_B x := not_or.mp hx
        have hc : ((P_A x ∨ P_B x) ∧ (¬ P_A y ∧ ¬ P_B y)) ∨
            ((¬ P_A x ∧ ¬ P_B x) ∧ (P_A y ∨ P_B y)) := Or.inr ⟨hnot, hy⟩
        simp only [hc, ↓reduceIte]; omega
      · have hu' : ∃ z ∈ y :: ys, P_A z ∨ P_B z := by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd huP hx
          · exact ⟨u, hu', huP⟩
        have hnoty : ¬ P_A y ∧ ¬ P_B y := not_or.mp hy
        have := ih hu' ⟨y, List.mem_cons_self, hnoty⟩; omega

private theorem countCrossPairs_eq_of_no_edge {P_A P_B : V → Prop}
    [DecidablePred P_A] [DecidablePred P_B] (l : List V)
    (hno : ∀ x y, (x :: y :: [] <:+: l ∨ y :: x :: [] <:+: l) → P_A x → ¬ P_B y → P_A y ∨ P_B y) :
    countCrossPairs (fun z ↦ P_A z ∨ P_B z) (fun z ↦ ¬ P_A z ∧ ¬ P_B z) l =
      countCrossPairs P_B (fun z ↦ ¬ P_A z ∧ ¬ P_B z) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have ih_rec := ih fun u v huv ↦
        hno u v (huv.elim (fun ⟨p, s, h⟩ ↦ Or.inl ⟨x :: p, s, by simp [h]⟩)
          (fun ⟨p, s, h⟩ ↦ Or.inr ⟨x :: p, s, by simp [h]⟩))
      have hxy := hno x y (Or.inl ⟨[], ys, rfl⟩)
      have hyx := hno y x (Or.inr ⟨[], ys, rfl⟩)
      simp only [countCrossPairs, ih_rec]
      by_cases hxA : P_A x <;> by_cases hxB : P_B x <;>
        by_cases hyA : P_A y <;> by_cases hyB : P_B y <;>
        simp_all

private theorem adj_of_infix_walk_support {G : SimpleGraph V} {a b : V} (W : G.Walk a b)
    {x y : V} (h : x :: y :: [] <:+: W.support ∨ y :: x :: [] <:+: W.support) :
    G.Adj x y := by
  have hmem : ∀ {p q : V} (Q : G.Walk p q) {u v : V}, u :: v :: [] <:+: Q.support → G.Adj u v := by
    intro p q Q u v ⟨pre, suf, heq⟩
    induction Q generalizing pre with
    | nil =>
      simp only [Walk.support_nil] at heq
      have hlen := congr_arg List.length heq
      simp at hlen
      omega
    | @cons p' r' q' hpr' Q' ih =>
      cases pre with
      | nil =>
        simp only [List.nil_append, Walk.support_cons, List.cons_append] at heq
        rcases List.cons.inj heq with ⟨rfl, heq'⟩
        cases Q' with
        | nil =>
          simp only [Walk.support_nil] at heq'
          rcases List.cons.inj heq' with ⟨rfl, _⟩; exact hpr'
        | cons _ _ =>
          simp only [Walk.support_cons] at heq'
          rcases List.cons.inj heq' with ⟨rfl, _⟩; exact hpr'
      | cons t pre' =>
        simp only [List.cons_append, Walk.support_cons] at heq
        exact ih pre' (List.cons.inj heq).2
  rcases h with h1 | h2
  · exact hmem W h1
  · exact (hmem W h2).symm

private theorem head_support_walk {G : SimpleGraph V} {a b : V} (W : G.Walk a b) :
    W.support.head W.support_ne_nil = a := by
  cases W <;> rfl

private theorem getLast_support_walk {G : SimpleGraph V} {a b : V} (W : G.Walk a b) :
    W.support.getLast W.support_ne_nil = b := by
  induction W with
  | nil => rfl
  | cons _ _ ih => simp [Walk.support_cons, ih]

private theorem countP_eq_card_of_nodup_mem {l : List V} (hnodup : l.Nodup)
    (hmem : ∀ z : V, z ∈ l) (S : Finset V) [DecidablePred (fun z ↦ z ∈ S)] :
    l.countP (fun z ↦ decide (z ∈ S)) = S.card := by
  classical
  rw [List.countP_eq_length_filter]
  have hf : (l.filter (fun z ↦ decide (z ∈ S))).toFinset = S := by
    ext z; simp [hmem z]
  rw [← List.toFinset_card_of_nodup (hnodup.filter _), hf]

/-- Master Hamiltonian-path cut-counting inequality: along a Hamiltonian path `P` of `G`, if
`A, B : Finset V` are disjoint sets with `∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B`, then
`2 * A.card + #(ends of P in B) + cross_outside ≤ 2 * B.card + #(ends of P in A)`. -/
private theorem hamiltonian_cut_ineq [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {P : G.Walk a b} (hP : P.IsHamiltonian) {A B : Finset V}
    (hdisj : ∀ z : V, ¬ (z ∈ A ∧ z ∈ B))
    (hNA : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ B) :
    2 * A.card + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) ≤
      2 * B.card + (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) ∧
    ((∃ z : V, z ∈ A ∨ z ∈ B) → (∃ z : V, z ∉ A ∧ z ∉ B) →
      2 * A.card + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) + 1 ≤
        2 * B.card + (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0)) := by
  classical
  have hnodup := hP.isPath.support_nodup
  have hmem := hP.mem_support
  have hA := countP_eq_card_of_nodup_mem hnodup hmem A
  have hB := countP_eq_card_of_nodup_mem hnodup hmem B
  have h1 := two_mul_countP_le_cross_add_ends (P_A := fun z ↦ z ∈ A) (P_B := fun z ↦ z ∈ B)
    hdisj P.support P.support_ne_nil
    fun x y hxy hxA ↦ hNA x hxA y (adj_of_infix_walk_support P hxy)
  have h2 := cross_add_ends_le_two_mul_countP (fun z ↦ z ∈ A) (fun z ↦ z ∈ B) hdisj
    P.support P.support_ne_nil
  have h3 := countCrossPairs_eq_of_no_edge (P_A := fun z ↦ z ∈ A) (P_B := fun z ↦ z ∈ B)
    P.support fun x y hxy hxA hyB ↦
      absurd (hNA x hxA y (adj_of_infix_walk_support P hxy)) hyB
  rw [head_support_walk, getLast_support_walk, hA] at h1
  rw [head_support_walk, getLast_support_walk, hB] at h2
  refine ⟨by omega, fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ?_⟩
  have h4 := countCrossPairs_ge_one_of_split (P_A := fun z ↦ z ∈ A) (P_B := fun z ↦ z ∈ B)
    ⟨z₁, hmem z₁, hz₁⟩ ⟨z₂, hmem z₂, hz₂⟩
  rw [h3] at h4
  omega

private theorem strongOrdering_hamiltonian_bounds [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd)
    {a b : V} {P : G.Walk a b} (hP : P.IsHamiltonian) :
    n ≤ m + 1 ∧ m ≤ n + 1 ∧
      (∀ {t : ℕ} (htn : t < n) (htm : t < m), G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨t, htm⟩).1) ∧
      (n ≤ m → ∀ {t : ℕ} (htn : t < n) (htm : t + 1 < m),
        ¬ G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨t + 1, htm⟩).1 →
        n = m ∧ (∃ ja : Fin n, ja.1 ≤ t ∧ (a = (xOrd ja).1 ∨ b = (xOrd ja).1)) ∧
          (∀ cb : Fin m, cb.1 ≤ t → a ≠ (yOrd cb).1 ∧ b ≠ (yOrd cb).1)) := by
  classical
  have hcardX : (Finset.univ.image (fun j : Fin n ↦ (xOrd j).1)).card = n := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ xOrd.injective (Subtype.ext h)),
      Finset.card_fin]
  have hcardY : (Finset.univ.image (fun b : Fin m ↦ (yOrd b).1)).card = m := by
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ yOrd.injective (Subtype.ext h)),
      Finset.card_fin]
  have hX_le_Y : n ≤ m + 1 := by
    let A := Finset.univ.image (fun j : Fin n ↦ (xOrd j).1)
    let B := Finset.univ.image (fun b : Fin m ↦ (yOrd b).1)
    have h := (hamiltonian_cut_ineq hP (A := A) (B := B)
      (fun z ⟨hzA, hzB⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hzB
        exact hS.xOrd_ne_yOrd j b hb.symm)
      (fun x hxA y hxy ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨b, hby, _⟩ := hS.adj_xOrd_imp hxy
        exact hby ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)).1
    rw [hcardX, hcardY] at h
    split_ifs at h <;> omega
  have hY_le_X : m ≤ n + 1 := by
    let A := Finset.univ.image (fun b : Fin m ↦ (yOrd b).1)
    let B := Finset.univ.image (fun j : Fin n ↦ (xOrd j).1)
    have h := (hamiltonian_cut_ineq hP (A := A) (B := B)
      (fun z ⟨hzA, hzB⟩ ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzB
        exact hS.xOrd_ne_yOrd j b hj)
      (fun y hyA x hyx ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hyA
        obtain ⟨j, hjx, _⟩ := hS.adj_yOrd_imp hyx.symm
        exact hjx ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).1
    rw [hcardX, hcardY] at h
    split_ifs at h <;> omega
  have hcut_of_not_adj : ∀ {t : ℕ} (htn : t < n) {s : ℕ} (hsm : s < m),
      ¬ G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨s, hsm⟩).1 →
      (∀ (i : Fin n) (d : Fin m), i.1 ≤ t → s ≤ d.1 → ¬ G.Adj (xOrd i).1 (yOrd d).1) ∨
      (∀ (k : Fin n) (c : Fin m), t ≤ k.1 → c.1 ≤ s → ¬ G.Adj (xOrd k).1 (yOrd c).1) := by
    intro t htn s hsm hnot
    by_contra hboth
    rw [not_or] at hboth
    push Not at hboth
    obtain ⟨⟨i, d, hit, hsd, hid⟩, ⟨k, c, htk, hcs, hkc⟩⟩ := hboth
    exact hnot (hS.adj_of_cross_box hit htk hcs hsd hid hkc)
  have hpref_X : ∀ (t s : ℕ), t < n → s ≤ m →
      (∀ (i : Fin n) (d : Fin m), i.1 ≤ t → s ≤ d.1 → ¬ G.Adj (xOrd i).1 (yOrd d).1) →
      let A := (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ t)).image (fun j ↦ (xOrd j).1)
      let B := (Finset.univ.filter (fun b : Fin m ↦ b.1 < s)).image (fun b ↦ (yOrd b).1)
      (2 * (t + 1) + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) ≤
        2 * s + (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0)) ∧
      ((t + 1 < n ∨ s < m) →
        2 * (t + 1) + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) + 1 ≤
          2 * s + (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0)) := by
    intro t s htn hsm hno A B
    have hA_card : A.card = t + 1 := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ xOrd.injective (Subtype.ext h))]
      have hf : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ t) =
          (Finset.range (t + 1)).attachFin (fun _ hx ↦
            lt_of_lt_of_le (Finset.mem_range.mp hx) htn) := by
        ext j; simp
      rw [hf, Finset.card_attachFin, Finset.card_range]
    have hB_card : B.card = s := by
      rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ yOrd.injective (Subtype.ext h))]
      have hf : Finset.univ.filter (fun b : Fin m ↦ b.1 < s) =
          (Finset.range s).attachFin (fun _ hy ↦
            lt_of_lt_of_le (Finset.mem_range.mp hy) hsm) := by
        ext c; simp
      rw [hf, Finset.card_attachFin, Finset.card_range]
    have hcut := hamiltonian_cut_ineq hP (A := A) (B := B)
      (fun z ⟨hzA, hzB⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hzB
        exact hS.xOrd_ne_yOrd j c hc.symm)
      (fun x hxA y hxy ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxA
        have hj' : j.1 ≤ t := (Finset.mem_filter.mp hj).2
        obtain ⟨c, hcy, hc_adj⟩ := hS.adj_xOrd_imp hxy
        have hcs : c.1 < s := by
          by_contra hcge
          exact hno j c hj' (Nat.le_of_not_lt hcge) hc_adj
        exact hcy ▸ Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcs⟩, rfl⟩)
    rw [hA_card, hB_card] at hcut
    refine ⟨hcut.1, fun hout ↦ hcut.2 ⟨(xOrd ⟨0, Nat.zero_lt_of_lt htn⟩).1,
      Or.inl (Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_of_lt htn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le t⟩, rfl⟩)⟩ ?_⟩
    rcases hout with htn' | hsm'
    · refine ⟨(xOrd ⟨t + 1, htn'⟩).1, ?_, ?_⟩
      · intro hmem
        obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem
        have hj1 : j = ⟨t + 1, htn'⟩ := xOrd.injective (Subtype.ext hj_eq)
        have hj2 : j.1 ≤ t := (Finset.mem_filter.mp hj).2
        rw [hj1] at hj2; exact absurd hj2 (by simp)
      · intro hmem
        obtain ⟨c, _, hc_eq⟩ := Finset.mem_image.mp hmem
        exact hS.xOrd_ne_yOrd ⟨t + 1, htn'⟩ c hc_eq.symm
    · refine ⟨(yOrd ⟨s, hsm'⟩).1, ?_, ?_⟩
      · intro hmem
        obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hmem
        exact hS.xOrd_ne_yOrd j ⟨s, hsm'⟩ hj_eq
      · intro hmem
        obtain ⟨c, hc, hc_eq⟩ := Finset.mem_image.mp hmem
        have hc1 : c = ⟨s, hsm'⟩ := yOrd.injective (Subtype.ext hc_eq)
        have hc2 : c.1 < s := (Finset.mem_filter.mp hc).2
        rw [hc1] at hc2; exact absurd hc2 (by simp)
  have hsuf_X : ∀ (t s : ℕ), t < n → s < m →
      (∀ (k : Fin n) (c : Fin m), t ≤ k.1 → c.1 ≤ s → ¬ G.Adj (xOrd k).1 (yOrd c).1) →
      let A := (Finset.univ.filter (fun j : Fin n ↦ t ≤ j.1)).image (fun j ↦ (xOrd j).1)
      let B := (Finset.univ.filter (fun b : Fin m ↦ s < b.1)).image (fun b ↦ (yOrd b).1)
      (2 * (n - t) + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) ≤
        2 * (m - 1 - s) + (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0)) ∧
      ((0 < t ∨ 0 ≤ s) →
        2 * (n - t) + (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) + 1 ≤
          2 * (m - 1 - s) + (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0)) := by
    intro t s htn hsm hno A B
    have hA_card : A.card = n - t := by
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ xOrd.injective (Subtype.ext h))]
      have hf : Finset.univ.filter (fun j : Fin n ↦ t ≤ j.1) =
          (Finset.Ico t n).attachFin (fun _ hx ↦ (Finset.mem_Ico.mp hx).2) := by
        ext j; simp
      rw [hf, Finset.card_attachFin, Nat.card_Ico]
    have hB_card : B.card = m - 1 - s := by
      rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ yOrd.injective (Subtype.ext h))]
      have hf : Finset.univ.filter (fun b : Fin m ↦ s < b.1) =
          (Finset.Ico (s + 1) m).attachFin (fun _ hy ↦ (Finset.mem_Ico.mp hy).2) := by
        ext c; simp
      rw [hf, Finset.card_attachFin, Nat.card_Ico]; omega
    have hcut := hamiltonian_cut_ineq hP (A := A) (B := B)
      (fun z ⟨hzA, hzB⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hzB
        exact hS.xOrd_ne_yOrd j c hc.symm)
      (fun x hxA y hxy ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxA
        have hk' : t ≤ k.1 := (Finset.mem_filter.mp hk).2
        obtain ⟨c, hcy, hc_adj⟩ := hS.adj_xOrd_imp hxy
        have hcs : s < c.1 := by
          by_contra hcle
          exact hno k c hk' (Nat.le_of_not_lt hcle) hc_adj
        exact hcy ▸ Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcs⟩, rfl⟩)
    rw [hA_card, hB_card] at hcut
    refine ⟨hcut.1, fun _ ↦ hcut.2 ⟨(xOrd ⟨t, htn⟩).1,
      Or.inl (Finset.mem_image.mpr ⟨⟨t, htn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)⟩
      ⟨(yOrd ⟨0, Nat.zero_lt_of_lt hsm⟩).1, fun hm ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        exact hS.xOrd_ne_yOrd j ⟨0, Nat.zero_lt_of_lt hsm⟩ hj,
      fun hm ↦ by
        obtain ⟨c, hc, hc_eq⟩ := Finset.mem_image.mp hm
        have hc1 : c = ⟨0, Nat.zero_lt_of_lt hsm⟩ := yOrd.injective (Subtype.ext hc_eq)
        have hc2 : s < c.1 := (Finset.mem_filter.mp hc).2
        rw [hc1] at hc2; exact absurd hc2 (by simp)⟩⟩
  have h_ends_same_Y : m = n + 1 → a ∈ Y ∧ b ∈ Y := by
    intro hmn
    let A := Finset.univ.image (fun c : Fin m ↦ (yOrd c).1)
    let B := Finset.univ.image (fun j : Fin n ↦ (xOrd j).1)
    have h := (hamiltonian_cut_ineq hP (A := A) (B := B)
      (fun z ⟨hzA, hzB⟩ ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzB
        exact hS.xOrd_ne_yOrd j c hj)
      (fun y hyA x hyx ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hyA
        obtain ⟨j, hjx, _⟩ := hS.adj_yOrd_imp hyx.symm
        exact hjx ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).1
    have hA' : A.card = m := hcardY
    have hB' : B.card = n := hcardX
    rw [hA', hB', hmn] at h
    have haA : a ∈ A := by split_ifs at h <;> first | assumption | omega
    have hbA : b ∈ A := by split_ifs at h <;> first | assumption | omega
    obtain ⟨ca, _, ha_eq⟩ := Finset.mem_image.mp haA
    obtain ⟨cb, _, hb_eq⟩ := Finset.mem_image.mp hbA
    exact ⟨ha_eq ▸ (yOrd ca).2, hb_eq ▸ (yOrd cb).2⟩
  have h_ends_opp : n = m → (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ X) := by
    intro _
    -- Compare the `AX`/`AY` cut inequalities in both directions to deduce opposite endpoint
    -- parity when `n = m`.
    let AX := Finset.univ.image (fun j : Fin n ↦ (xOrd j).1)
    let AY := Finset.univ.image (fun c : Fin m ↦ (yOrd c).1)
    have h1 := (hamiltonian_cut_ineq hP (A := AX) (B := AY)
      (fun z ⟨hzA, hzB⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hzB
        exact hS.xOrd_ne_yOrd j c hc.symm)
      (fun x hxA y hxy ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA
        obtain ⟨c, hcy, _⟩ := hS.adj_xOrd_imp hxy
        exact hcy ▸ Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)).1
    have h2 := (hamiltonian_cut_ineq hP (A := AY) (B := AX)
      (fun z ⟨hzA, hzB⟩ ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hzA
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzB
        exact hS.xOrd_ne_yOrd j c hj)
      (fun y hyA x hyx ↦ by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hyA
        obtain ⟨j, hjx, _⟩ := hS.adj_yOrd_imp hyx.symm
        exact hjx ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)).1
    have hAX' : AX.card = n := hcardX
    have hAY' : AY.card = m := hcardY
    rw [hAX', hAY'] at h1 h2
    have ha_mem : a ∈ AX ∨ a ∈ AY := by
      rcases hS.cover ▸ Set.mem_univ a with haX | haY
      · obtain ⟨ja, hja⟩ := mem_xOrd_of_mem xOrd haX
        exact Or.inl (hja ▸ Finset.mem_image.mpr ⟨ja, Finset.mem_univ _, rfl⟩)
      · obtain ⟨ca, hca⟩ := mem_xOrd_of_mem yOrd haY
        exact Or.inr (hca ▸ Finset.mem_image.mpr ⟨ca, Finset.mem_univ _, rfl⟩)
    have hb_mem : b ∈ AX ∨ b ∈ AY := by
      rcases hS.cover ▸ Set.mem_univ b with hbX | hbY
      · obtain ⟨jb, hjb⟩ := mem_xOrd_of_mem xOrd hbX
        exact Or.inl (hjb ▸ Finset.mem_image.mpr ⟨jb, Finset.mem_univ _, rfl⟩)
      · obtain ⟨cb, hcb⟩ := mem_xOrd_of_mem yOrd hbY
        exact Or.inr (hcb ▸ Finset.mem_image.mpr ⟨cb, Finset.mem_univ _, rfl⟩)
    have hdisj : ∀ z, ¬ (z ∈ AX ∧ z ∈ AY) := fun z ⟨hz1, hz2⟩ ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hz2
      exact hS.xOrd_ne_yOrd j c hc.symm
    rcases ha_mem with haX | haY <;> rcases hb_mem with hbX | hbY
    · exfalso
      have haAY : a ∉ AY := fun h ↦ hdisj a ⟨haX, h⟩
      have hbAY : b ∉ AY := fun h ↦ hdisj b ⟨hbX, h⟩
      simp only [haX, hbX, haAY, hbAY, ↓reduceIte] at h1 h2; omega
    · obtain ⟨ja, _, ha_eq⟩ := Finset.mem_image.mp haX
      obtain ⟨cb, _, hb_eq⟩ := Finset.mem_image.mp hbY
      exact Or.inl ⟨ha_eq ▸ (xOrd ja).2, hb_eq ▸ (yOrd cb).2⟩
    · obtain ⟨jb, _, hb_eq⟩ := Finset.mem_image.mp hbX
      obtain ⟨ca, _, ha_eq⟩ := Finset.mem_image.mp haY
      exact Or.inr ⟨ha_eq ▸ (yOrd ca).2, hb_eq ▸ (xOrd jb).2⟩
    · exfalso
      have haAX : a ∉ AX := fun h ↦ hdisj a ⟨h, haY⟩
      have hbAX : b ∉ AX := fun h ↦ hdisj b ⟨h, hbY⟩
      simp only [haAX, hbAX, haY, hbY, ↓reduceIte] at h1 h2; omega
  have hx_not_img : ∀ (p : Fin n → Prop) [DecidablePred p] {z : V}, z ∈ Y →
      z ∉ (Finset.univ.filter p).image (fun j ↦ (xOrd j).1) := fun p _ z hzY hmem ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact Set.disjoint_left.mp hS.bipartite.disjoint (hj ▸ (xOrd j).2) hzY
  have hy_not_img : ∀ (p : Fin m → Prop) [DecidablePred p] {z : V}, z ∈ X →
      z ∉ (Finset.univ.filter p).image (fun c ↦ (yOrd c).1) := fun p _ z hzX hmem ↦ by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
    exact Set.disjoint_left.mp hS.bipartite.disjoint hzX (hc ▸ (yOrd c).2)
  refine ⟨hX_le_Y, hY_le_X, ?_, ?_⟩
  · intro t htn htm
    by_contra hnot
    rcases hcut_of_not_adj htn htm hnot with hno1 | hno2
    · have hc := (hpref_X t t htn htm.le hno1).2 (Or.inr htm)
      split_ifs at hc <;> omega
    · have hc := (hsuf_X t t htn htm hno2).2 (Or.inr (Nat.zero_le t))
      rcases le_or_gt m n with hmn | hnm
      · split_ifs at hc <;> omega
      · obtain ⟨haY, hbY⟩ := h_ends_same_Y (by omega)
        simp only [hx_not_img _ haY, hx_not_img _ hbY, ↓reduceIte] at hc
        split_ifs at hc <;> omega
  · intro hnm_le t htn htm hnot
    rcases hcut_of_not_adj htn htm hnot with hno1 | hno2
    · have hc := (hpref_X t (t + 1) htn htm.le hno1).2 (Or.inr htm)
      rcases eq_or_lt_of_le hnm_le with hnm | hlt
      · refine ⟨hnm, ?_, ?_⟩
        · have ha_or : a ∈ (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ t)).image
              (fun j ↦ (xOrd j).1) ∨
              b ∈ (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ t)).image
                (fun j ↦ (xOrd j).1) := by
            by_contra hno; push Not at hno
            simp only [hno.1, hno.2, ↓reduceIte] at hc
            split_ifs at hc <;> omega
          rcases ha_or with haA | hbA
          · obtain ⟨ja, hja, hja_eq⟩ := Finset.mem_image.mp haA
            exact ⟨ja, (Finset.mem_filter.mp hja).2, Or.inl hja_eq.symm⟩
          · obtain ⟨jb, hjb, hjb_eq⟩ := Finset.mem_image.mp hbA
            exact ⟨jb, (Finset.mem_filter.mp hjb).2, Or.inr hjb_eq.symm⟩
        · have hnotB : a ∉ (Finset.univ.filter (fun c : Fin m ↦ c.1 < t + 1)).image
              (fun c ↦ (yOrd c).1) ∧
              b ∉ (Finset.univ.filter (fun c : Fin m ↦ c.1 < t + 1)).image
                (fun c ↦ (yOrd c).1) := by
            obtain ⟨haX, hbY⟩ | ⟨haY, hbX⟩ := h_ends_opp hnm
            · have hb_notA := hx_not_img (fun j : Fin n ↦ j.1 ≤ t) hbY
              have ha_notB := hy_not_img (fun c : Fin m ↦ c.1 < t + 1) haX
              simp only [hb_notA, ha_notB, ↓reduceIte] at hc
              by_cases hbB : b ∈ (Finset.univ.filter (fun c : Fin m ↦ c.1 < t + 1)).image
                  (fun c ↦ (yOrd c).1)
              · simp only [hbB, ↓reduceIte] at hc; split_ifs at hc <;> omega
              · exact ⟨ha_notB, hbB⟩
            · have ha_notA := hx_not_img (fun j : Fin n ↦ j.1 ≤ t) haY
              have hb_notB := hy_not_img (fun c : Fin m ↦ c.1 < t + 1) hbX
              simp only [ha_notA, hb_notB, ↓reduceIte] at hc
              by_cases haB : a ∈ (Finset.univ.filter (fun c : Fin m ↦ c.1 < t + 1)).image
                  (fun c ↦ (yOrd c).1)
              · simp only [haB, ↓reduceIte] at hc; split_ifs at hc <;> omega
              · exact ⟨haB, hb_notB⟩
          intro cb hcb
          refine ⟨fun hca ↦ hnotB.1 (Finset.mem_image.mpr
            ⟨cb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hcb⟩, hca.symm⟩),
            fun hcb_eq ↦ hnotB.2 (Finset.mem_image.mpr
            ⟨cb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hcb⟩, hcb_eq.symm⟩)⟩
      · exfalso
        obtain ⟨haY, hbY⟩ := h_ends_same_Y (by omega)
        simp only [hx_not_img _ haY, hx_not_img _ hbY, ↓reduceIte] at hc
        split_ifs at hc <;> omega
    · exfalso
      have hc := (hsuf_X t (t + 1) htn htm hno2).2 (Or.inr (Nat.zero_le _))
      rcases eq_or_lt_of_le hY_le_X with hmn | hlt
      · obtain ⟨haY, hbY⟩ := h_ends_same_Y hmn
        simp only [hx_not_img _ haY, hx_not_img _ hbY, ↓reduceIte] at hc
        split_ifs at hc <;> omega
      · split_ifs at hc <;> omega

/-- If `H` is a finite connected graph with a strong bipartite ordering `(xOrd, yOrd)` (`0 < n`,
`0 < m`) and `H` admits a Hamiltonian path `P`, then:
1. `n ≤ m + 1` and `m ≤ n + 1`,
2. for every `t < min n m`, `(xOrd t).1` and `(yOrd t).1` are adjacent,
3. if `n = m + 1`, then `(yOrd t).1 ~ (xOrd (t + 1)).1` for every `t < m`,
4. if `m = n + 1`, then `(xOrd t).1 ~ (yOrd (t + 1)).1` for every `t < n`,
5. if `n = m`, then either `(∀ t, t + 1 < n → G.Adj (yOrd t).1 (xOrd (t + 1)).1)` or
   `(∀ t, t + 1 < n → G.Adj (xOrd t).1 (yOrd (t + 1)).1)`. -/
private theorem strongOrdering_hamiltonian_adjs [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V}
    {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd)
    {a b : V} {P : G.Walk a b} (hP : P.IsHamiltonian) :
    n ≤ m + 1 ∧ m ≤ n + 1 ∧
      (∀ (t : ℕ) (htn : t < n) (htm : t < m), G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨t, htm⟩).1) ∧
      ((n = m + 1 → ∀ (t : ℕ) (htm : t < m) (htn : t + 1 < n),
          G.Adj (yOrd ⟨t, htm⟩).1 (xOrd ⟨t + 1, htn⟩).1)) ∧
      ((m = n + 1 → ∀ (t : ℕ) (htn : t < n) (htm : t + 1 < m),
          G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨t + 1, htm⟩).1)) ∧
      ((n = m →
          (∀ (t : ℕ) (htm : t < m) (htn : t + 1 < n),
            G.Adj (yOrd ⟨t, htm⟩).1 (xOrd ⟨t + 1, htn⟩).1) ∨
          (∀ (t : ℕ) (htn : t < n) (htm : t + 1 < m),
            G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨t + 1, htm⟩).1))) := by
  classical
  obtain ⟨hX_le_Y, hY_le_X, hadj_diag, hstep_XY⟩ := strongOrdering_hamiltonian_bounds hS hP
  obtain ⟨_, _, _, hstep_YX⟩ := strongOrdering_hamiltonian_bounds hS.symm hP
  refine ⟨hX_le_Y, hY_le_X, fun t htn htm ↦ hadj_diag htn htm, ?_, ?_, ?_⟩
  · intro hnm t htm htn
    by_contra hnot
    obtain ⟨heq, _⟩ := hstep_YX (by omega) htm htn hnot
    omega
  · intro hmn t htn htm
    by_contra hnot
    obtain ⟨heq, _⟩ := hstep_XY (by omega) htn htm hnot
    omega
  · intro hnm
    by_contra hboth
    rw [not_or] at hboth
    push Not at hboth
    obtain ⟨⟨t₂, hm₂, hn₂, hnot₂⟩, ⟨t₁, hn₁, hm₁, hnot₁⟩⟩ := hboth
    obtain ⟨_, ⟨j₁, hj₁, hj₁_eq⟩, hnotY₁⟩ := hstep_XY hnm.le hn₁ hm₁ hnot₁
    obtain ⟨_, ⟨c₂, hc₂, hc₂_eq⟩, hnotX₂⟩ := hstep_YX hnm.symm.le hm₂ hn₂ hnot₂
    rcases le_total t₁ t₂ with hle | hle
    · rcases hj₁_eq with heq | heq
      · exact (hnotX₂ j₁ (le_trans hj₁ hle)).1 heq
      · exact (hnotX₂ j₁ (le_trans hj₁ hle)).2 heq
    · rcases hc₂_eq with heq | heq
      · exact (hnotY₁ c₂ (le_trans hc₂ hle)).1 heq
      · exact (hnotY₁ c₂ (le_trans hc₂ hle)).2 heq

/-- Canonical alternating walk `x_0 - y_0 - ... - x_k` visiting `{x_i : i ≤ k}` and `{y_c : c < k}`,
constructed for `k < n` and `k ≤ m`. -/
private def canonXWalk {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y)
    (hxy : ∀ (t : ℕ) (htn : t < n) (htm : t < m), G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨t, htm⟩).1)
    (hyx : ∀ (t : ℕ) (htm : t < m) (htn : t + 1 < n),
      G.Adj (yOrd ⟨t, htm⟩).1 (xOrd ⟨t + 1, htn⟩).1) :
    (k : ℕ) → (hkn : k < n) → (hkm : k ≤ m) →
      G.Walk (xOrd ⟨0, Nat.zero_lt_of_lt hkn⟩).1 (xOrd ⟨k, hkn⟩).1
  | 0, _, _ => Walk.nil
  | k + 1, hkn, hkm =>
    have hk0 : k < n := Nat.lt_of_succ_lt hkn
    have hk0m : k < m := hkm
    ((canonXWalk xOrd yOrd hxy hyx k hk0 hk0m.le).concat
      (hxy k hk0 hk0m)).concat (hyx k hk0m hkn)

private theorem canonXWalk_props {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y)
    (hdisj : ∀ (j : Fin n) (c : Fin m), (xOrd j).1 ≠ (yOrd c).1)
    (hxy : ∀ (t : ℕ) (htn : t < n) (htm : t < m), G.Adj (xOrd ⟨t, htn⟩).1 (yOrd ⟨t, htm⟩).1)
    (hyx : ∀ (t : ℕ) (htm : t < m) (htn : t + 1 < n),
      G.Adj (yOrd ⟨t, htm⟩).1 (xOrd ⟨t + 1, htn⟩).1) :
    ∀ (k : ℕ) (hkn : k < n) (hkm : k ≤ m),
      let W := canonXWalk xOrd yOrd hxy hyx k hkn hkm
      W.IsPath ∧ W.length = 2 * k ∧
        (∀ z ∈ W.support,
          (∃ j : Fin n, j.1 ≤ k ∧ z = (xOrd j).1) ∨
          (∃ c : Fin m, c.1 < k ∧ z = (yOrd c).1)) ∧
        (∀ hk1 : 0 < k, ∃ (W' : G.Walk (xOrd ⟨0, Nat.zero_lt_of_lt hkn⟩).1
            (yOrd ⟨k - 1, by omega⟩).1),
          W'.IsPath ∧ W'.length + 1 = W.length ∧
            ∀ z ∈ W'.support, z ∈ W.support) := by
  intro k hkn hkm
  induction k with
  | zero =>
    refine ⟨Walk.IsPath.nil, rfl, fun z hz ↦ ?_, fun hk1 ↦ absurd hk1 (Nat.lt_irrefl 0)⟩
    simp only [canonXWalk, Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl ⟨⟨0, hkn⟩, le_rfl, hz⟩
  | succ k ih =>
    have hk0 : k < n := Nat.lt_of_succ_lt hkn
    have hk0m : k < m := hkm
    obtain ⟨hW0_path, hW0_len, hW0_supp, _⟩ := ih hk0 hk0m.le
    let W0 := canonXWalk xOrd yOrd hxy hyx k hk0 hk0m.le
    let W1 := W0.concat (hxy k hk0 hk0m)
    have hy_not_W0 : (yOrd ⟨k, hk0m⟩).1 ∉ W0.support := fun hm ↦ by
      rcases hW0_supp _ hm with ⟨j, _, hj⟩ | ⟨c, hc, hc_eq⟩
      · exact hdisj j ⟨k, hk0m⟩ hj.symm
      · have hce : c = ⟨k, hk0m⟩ := yOrd.injective (Subtype.ext hc_eq.symm)
        rw [hce] at hc; exact Nat.lt_irrefl k hc
    have hW1_path : W1.IsPath := hW0_path.concat hy_not_W0 (hxy k hk0 hk0m)
    have hW1_supp : ∀ z ∈ W1.support, z ∈ W0.support ∨ z = (yOrd ⟨k, hk0m⟩).1 := fun z hz ↦ by
      simpa [W1, Walk.support_concat] using hz
    have hx_not_W1 : (xOrd ⟨k + 1, hkn⟩).1 ∉ W1.support := fun hm ↦ by
      rcases hW1_supp _ hm with hm0 | hm_eq
      · rcases hW0_supp _ hm0 with ⟨j, hj, hj_eq⟩ | ⟨c, _, hc_eq⟩
        · have hje : j = ⟨k + 1, hkn⟩ := xOrd.injective (Subtype.ext hj_eq.symm)
          rw [hje] at hj; exact absurd hj (by simp)
        · exact hdisj ⟨k + 1, hkn⟩ c hc_eq
      · exact hdisj ⟨k + 1, hkn⟩ ⟨k, hk0m⟩ hm_eq
    have hW_path : (W1.concat (hyx k hk0m hkn)).IsPath :=
      hW1_path.concat hx_not_W1 (hyx k hk0m hkn)
    refine ⟨hW_path, by simp [canonXWalk, hW0_len]; omega, fun z hz ↦ ?_, fun _ ↦ ?_⟩
    · have hz1 : z ∈ W1.support ∨ z = (xOrd ⟨k + 1, hkn⟩).1 := by
        have hz' : z ∈ (W1.concat (hyx k hk0m hkn)).support := hz
        simpa [Walk.support_concat] using hz'
      rcases hz1 with hz1' | rfl
      · rcases hW1_supp z hz1' with hz0 | rfl
        · rcases hW0_supp z hz0 with ⟨j, hj, rfl⟩ | ⟨c, hc, rfl⟩
          · exact Or.inl ⟨j, Nat.le_succ_of_le hj, rfl⟩
          · exact Or.inr ⟨c, Nat.lt_succ_of_lt hc, rfl⟩
        · exact Or.inr ⟨⟨k, hk0m⟩, Nat.lt_succ_self k, rfl⟩
      · exact Or.inl ⟨⟨k + 1, hkn⟩, le_rfl, rfl⟩
    · refine ⟨W1, hW1_path, by simp [canonXWalk, W0, W1], fun z hz ↦ ?_⟩
      change z ∈ (W1.concat (hyx k hk0m hkn)).support
      rw [Walk.support_concat]
      exact List.mem_append.mpr (Or.inl hz)

private theorem exists_canonical_max_end_path [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y)
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd)
    {a b : V} {P : G.Walk a b} (hP : P.IsHamiltonian) :
    ∃ (s : V) (P' : G.Walk s (xOrd ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).1)
      (Q' : G.Walk s (yOrd ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1),
      (P'.IsPath ∧ P'.length = n + m - 1 ∧
        Q'.IsPath ∧ Q'.length + 1 = n + m - 1 ∧ ∀ z ∈ Q'.support, z ∈ P'.support) ∨
      (Q'.IsPath ∧ Q'.length = n + m - 1 ∧
        P'.IsPath ∧ P'.length + 1 = n + m - 1 ∧ ∀ z ∈ P'.support, z ∈ Q'.support) := by
  classical
  obtain ⟨hXY, hYX, hdiag, h_nm1, h_mn1, h_eq⟩ := strongOrdering_hamiltonian_adjs hS hP
  let xMax := (xOrd ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).1
  let yMax := (yOrd ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1
  by_cases h_case : n = m + 1
  · have hyx := h_nm1 h_case
    have hkn : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have hkm : n - 1 ≤ m := by omega
    obtain ⟨hP'path, hP'len, _, hdrop⟩ :=
      canonXWalk_props xOrd yOrd (fun j c ↦ hS.xOrd_ne_yOrd j c) hdiag hyx (n - 1) hkn hkm
    obtain ⟨Q0, hQ0path, hQ0len, hQ0sub⟩ := hdrop (by omega)
    let hEnd : (yOrd ⟨n - 1 - 1, by omega⟩).1 = yMax := by
      dsimp [yMax]; congr 1; exact congrArg yOrd (Fin.ext (by simp; omega))
    let Q' : G.Walk _ yMax := Q0.copy rfl hEnd
    have hP'len2 : (canonXWalk xOrd yOrd hdiag hyx (n - 1) hkn hkm).length = n + m - 1 := by
      rw [hP'len]; omega
    have hQ'len2 : Q'.length + 1 = n + m - 1 := by
      rw [Walk.length_copy, hQ0len, hP'len]; omega
    refine ⟨_, canonXWalk xOrd yOrd hdiag hyx (n - 1) hkn hkm, Q',
      Or.inl ⟨hP'path, hP'len2, by simpa [Q'] using hQ0path, hQ'len2,
        fun z hz ↦ hQ0sub z (by simpa [Q'] using hz)⟩⟩
  · by_cases h_case2 : m = n + 1
    · have hxy := h_mn1 h_case2
      have hdiag' : ∀ (t : ℕ) (htm : t < m) (htn : t < n),
          G.Adj (yOrd ⟨t, htm⟩).1 (xOrd ⟨t, htn⟩).1 :=
        fun t htm htn ↦ (hdiag t htn htm).symm
      have hkm : m - 1 < m := Nat.sub_lt hm Nat.one_pos
      have hkn : m - 1 ≤ n := by omega
      obtain ⟨hQ'path, hQ'len, _, hdrop⟩ :=
        canonXWalk_props yOrd xOrd (fun c j ↦ (hS.xOrd_ne_yOrd j c).symm) hdiag' hxy
          (m - 1) hkm hkn
      obtain ⟨P0, hP0path, hP0len, hP0sub⟩ := hdrop (by omega)
      let hEnd : (xOrd ⟨m - 1 - 1, by omega⟩).1 = xMax := by
        dsimp [xMax]; congr 1; exact congrArg xOrd (Fin.ext (by simp; omega))
      let P' : G.Walk _ xMax := P0.copy rfl hEnd
      have hQ'len2 : (canonXWalk yOrd xOrd hdiag' hxy (m - 1) hkm hkn).length = n + m - 1 := by
        rw [hQ'len]; omega
      have hP'len2 : P'.length + 1 = n + m - 1 := by
        rw [Walk.length_copy, hP0len, hQ'len]; omega
      refine ⟨_, P', canonXWalk yOrd xOrd hdiag' hxy (m - 1) hkm hkn,
        Or.inr ⟨hQ'path, hQ'len2, by simpa [P'] using hP0path, hP'len2,
          fun z hz ↦ hP0sub z (by simpa [P'] using hz)⟩⟩
    · have hnm : n = m := by omega
      rcases h_eq hnm with hyx | hxy
      · have hkn : n - 1 < n := Nat.sub_lt hn Nat.one_pos
        have hkm : n - 1 ≤ m := by omega
        obtain ⟨hW0path, hW0len, hW0supp, _⟩ :=
          canonXWalk_props xOrd yOrd (fun j c ↦ hS.xOrd_ne_yOrd j c) hdiag hyx (n - 1) hkn hkm
        let W0 := canonXWalk xOrd yOrd hdiag hyx (n - 1) hkn hkm
        have hadj_last : G.Adj (xOrd ⟨n - 1, hkn⟩).1 yMax := by
          have := hdiag (n - 1) hkn (by omega)
          dsimp [yMax]
          have heq : (yOrd ⟨n - 1, by omega⟩).1 = (yOrd ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1 :=
            congrArg (fun z ↦ z.1) (congrArg yOrd (Fin.ext (by simp [hnm])))
          exact heq ▸ this
        have hy_not_W0 : yMax ∉ W0.support := fun hm_mem ↦ by
          rcases hW0supp _ hm_mem with ⟨j, _, hj⟩ | ⟨c, hc, hc_eq⟩
          · exact hS.xOrd_ne_yOrd j ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ hj.symm
          · have hce : c = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
              yOrd.injective (Subtype.ext hc_eq.symm)
            rw [hce] at hc; change m - 1 < n - 1 at hc; omega
        let Q' := W0.concat hadj_last
        have hQ'path : Q'.IsPath := hW0path.concat hy_not_W0 hadj_last
        have hQ'len : Q'.length = n + m - 1 := by rw [Walk.length_concat, hW0len]; omega
        have hW0len2 : W0.length + 1 = n + m - 1 := by rw [hW0len]; omega
        refine ⟨_, W0, Q', Or.inr ⟨hQ'path, hQ'len, hW0path, hW0len2, fun z hz ↦ ?_⟩⟩
        change z ∈ (W0.concat hadj_last).support
        rw [Walk.support_concat]; exact List.mem_append.mpr (Or.inl hz)
      · have hdiag' : ∀ (t : ℕ) (htm : t < m) (htn : t < n),
            G.Adj (yOrd ⟨t, htm⟩).1 (xOrd ⟨t, htn⟩).1 :=
          fun t htm htn ↦ (hdiag t htn htm).symm
        have hkm : m - 1 < m := Nat.sub_lt hm Nat.one_pos
        have hkn : m - 1 ≤ n := by omega
        obtain ⟨hW0path, hW0len, hW0supp, _⟩ :=
          canonXWalk_props yOrd xOrd (fun c j ↦ (hS.xOrd_ne_yOrd j c).symm) hdiag' hxy
            (m - 1) hkm hkn
        let W0 := canonXWalk yOrd xOrd hdiag' hxy (m - 1) hkm hkn
        have hadj_last : G.Adj (yOrd ⟨m - 1, hkm⟩).1 xMax := by
          have := (hdiag (n - 1) (Nat.sub_lt hn Nat.one_pos) (by omega)).symm
          dsimp [xMax]
          have heq2 : (yOrd ⟨m - 1, hkm⟩).1 = (yOrd ⟨n - 1, by omega⟩).1 :=
            congrArg (fun z ↦ z.1) (congrArg yOrd (Fin.ext (by simp [hnm])))
          exact heq2 ▸ this
        have hx_not_W0 : xMax ∉ W0.support := fun hx_mem ↦ by
          rcases hW0supp _ hx_mem with ⟨c, _, hc⟩ | ⟨j, hj, hj_eq⟩
          · exact hS.xOrd_ne_yOrd ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ c hc
          · have hje : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
              xOrd.injective (Subtype.ext hj_eq.symm)
            rw [hje] at hj; change n - 1 < m - 1 at hj; omega
        let P' := W0.concat hadj_last
        have hP'path : P'.IsPath := hW0path.concat hx_not_W0 hadj_last
        have hP'len : P'.length = n + m - 1 := by rw [Walk.length_concat, hW0len]; omega
        have hW0len2 : W0.length + 1 = n + m - 1 := by rw [hW0len]; omega
        refine ⟨_, P', W0, Or.inl ⟨hP'path, hP'len, hW0path, hW0len2, fun z hz ↦ ?_⟩⟩
        change z ∈ (W0.concat hadj_last).support
        rw [Walk.support_concat]; exact List.mem_append.mpr (Or.inl hz)

/-! ### Part 2: Induced Strong Ordering and Longest-Path Edge-Hitting Lemma -/

private theorem exists_induced_strongBipartiteOrdering {G : SimpleGraph V}
    {X Y : Set V} {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) (S : Set V) :
    ∃ (n' m' : ℕ) (xOrd' : Fin n' ≃ ↑{z : ↑S | (z : V) ∈ X})
      (yOrd' : Fin m' ≃ ↑{z : ↑S | (z : V) ∈ Y})
      (fx : Fin n' ↪o Fin n) (fy : Fin m' ↪o Fin m),
      IsStrongBipartiteOrdering (G.induce S) {z : ↑S | (z : V) ∈ X} {z : ↑S | (z : V) ∈ Y}
        xOrd' yOrd' ∧
      (∀ j : Fin n', ((xOrd' j).1 : V) = (xOrd (fx j)).1) ∧
      (∀ c : Fin m', ((yOrd' c).1 : V) = (yOrd (fy c)).1) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let sX : Finset (Fin n) := Finset.univ.filter (fun j ↦ (xOrd j).1 ∈ S)
  let sY : Finset (Fin m) := Finset.univ.filter (fun c ↦ (yOrd c).1 ∈ S)
  let fx : Fin sX.card ↪o Fin n := sX.orderEmbOfFin rfl
  let fy : Fin sY.card ↪o Fin m := sY.orderEmbOfFin rfl
  let X' : Set ↑S := {z | (z : V) ∈ X}
  let Y' : Set ↑S := {z | (z : V) ∈ Y}
  have hfx_mem : ∀ j : Fin sX.card, (xOrd (fx j)).1 ∈ S := fun j ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sX rfl j)).2
  have hfy_mem : ∀ c : Fin sY.card, (yOrd (fy c)).1 ∈ S := fun c ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem sY rfl c)).2
  let xOrd' : Fin sX.card ≃ ↑X' :=
    Equiv.ofBijective (fun j ↦ ⟨⟨(xOrd (fx j)).1, hfx_mem j⟩, (xOrd (fx j)).2⟩)
      ⟨fun j₁ j₂ h ↦ fx.injective (xOrd.injective (Subtype.ext
        (congr_arg (fun z : ↑X' ↦ (z.1 : V)) h))),
       fun ⟨⟨v, hvS⟩, hvX⟩ ↦ by
         obtain ⟨j0, hj0⟩ := mem_xOrd_of_mem xOrd hvX
         have hj_mem : j0 ∈ sX :=
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hj0]; exact hvS⟩
         have hrange : j0 ∈ Set.range fx := by
           simpa [fx, Finset.range_orderEmbOfFin] using hj_mem
         obtain ⟨j, hj⟩ := hrange
         refine ⟨j, Subtype.ext (Subtype.ext ?_)⟩
         change (xOrd (fx j)).1 = v; rw [hj]; exact hj0.symm⟩
  let yOrd' : Fin sY.card ≃ ↑Y' :=
    Equiv.ofBijective (fun c ↦ ⟨⟨(yOrd (fy c)).1, hfy_mem c⟩, (yOrd (fy c)).2⟩)
      ⟨fun c₁ c₂ h ↦ fy.injective (yOrd.injective (Subtype.ext
        (congr_arg (fun z : ↑Y' ↦ (z.1 : V)) h))),
       fun ⟨⟨v, hvS⟩, hvY⟩ ↦ by
         obtain ⟨c0, hc0⟩ := mem_xOrd_of_mem yOrd hvY
         have hc_mem : c0 ∈ sY :=
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hc0]; exact hvS⟩
         have hrange : c0 ∈ Set.range fy := by
           simpa [fy, Finset.range_orderEmbOfFin] using hc_mem
         obtain ⟨c, hc⟩ := hrange
         refine ⟨c, Subtype.ext (Subtype.ext ?_)⟩
         change (yOrd (fy c)).1 = v; rw [hc]; exact hc0.symm⟩
  refine ⟨sX.card, sY.card, xOrd', yOrd', fx, fy, ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact Set.disjoint_left.mpr fun ⟨z, _⟩ hzX hzY ↦
      Set.disjoint_left.mp hS.bipartite.disjoint hzX hzY
  · intro ⟨u, _⟩ ⟨v, _⟩ huv
    rcases hS.bipartite.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · ext ⟨z, _⟩
    simp only [Set.mem_union, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
    exact Set.mem_union z X Y |>.mp (hS.cover ▸ Set.mem_univ z)
  · intro i k a c hik hac hic hka
    simp only [induce_adj] at hic hka ⊢
    exact hS.cross (fx.monotone hik) (fy.monotone hac) hic hka
  · intro i j k a hij hjk hia hka
    simp only [induce_adj] at hia hka ⊢
    exact hS.xConvex (fx.monotone hij) (fx.monotone hjk) hia hka
  · intro i a b c hab hbc hia hic
    simp only [induce_adj] at hia hic ⊢
    exact hS.yConvex (fy.monotone hab) (fy.monotone hbc) hia hic

private theorem exists_shortest_path_between_sets {G : SimpleGraph V}
    (hconn : G.Connected) {S T : Set V} (hSne : S.Nonempty) (hTne : T.Nonempty) :
    ∃ (p₀ w₀ : V) (Q : G.Walk p₀ w₀),
      p₀ ∈ S ∧ w₀ ∈ T ∧ Q.IsPath ∧
      (∀ q ∈ Q.support, q ∈ S → q = p₀) ∧
      (∀ q ∈ Q.support, q ∈ T → q = w₀) := by
  classical
  have hex : ∃ (n : ℕ), ∃ (p₀ w₀ : V) (Q : G.Walk p₀ w₀),
      p₀ ∈ S ∧ w₀ ∈ T ∧ Q.length = n := by
    obtain ⟨p₀, hp₀⟩ := hSne; obtain ⟨w₀, hw₀⟩ := hTne
    obtain ⟨Q⟩ := hconn p₀ w₀
    exact ⟨Q.length, p₀, w₀, Q, hp₀, hw₀, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨p₀, w₀, Q, hp₀, hw₀, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ (p' w' : V) (Q' : G.Walk p' w'), p' ∈ S → w' ∈ T → n₀ ≤ Q'.length :=
    fun p' w' Q' hp' hw' ↦ Nat.find_min' hex ⟨p', w', Q', hp', hw', rfl⟩
  have hQ_path : Q.IsPath := by
    by_contra hnot
    have hlt : Q.bypass.length < Q.length := by
      have hle := Q.length_bypass_le_length
      have hne : ¬ Q.length ≤ Q.bypass.length := fun h ↦
        hnot ((Q.length_le_bypass_length_iff).mp h ▸ Q.bypass_isPath)
      omega
    have := hmin p₀ w₀ Q.bypass hp₀ hw₀
    omega
  refine ⟨p₀, w₀, Q, hp₀, hw₀, hQ_path, fun q hq hqS ↦ ?_, fun q hq hqT ↦ ?_⟩
  · by_contra hne
    have hlen' := hmin q w₀ (Q.dropUntil q hq) hqS hw₀
    have hsum := congr_arg Walk.length (Q.take_spec hq)
    rw [Walk.length_append] at hsum
    have hpos : 0 < (Q.takeUntil q hq).length := by
      by_contra h0
      have heq0 : (Q.takeUntil q hq).length = 0 := by omega
      exact hne (Walk.eq_of_length_eq_zero heq0).symm
    omega
  · by_contra hne
    have hlen' := hmin p₀ q (Q.takeUntil q hq) hp₀ hqT
    have hsum := congr_arg Walk.length (Q.take_spec hq)
    rw [Walk.length_append] at hsum
    have hpos : 0 < (Q.dropUntil q hq).length := by
      by_contra h0
      have heq0 : (Q.dropUntil q hq).length = 0 := by omega
      exact hne (Walk.eq_of_length_eq_zero heq0)
    omega

private theorem dropUntil_cons_ne {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {x y c : α} (hxy : G.Adj x y) (Q' : G.Walk y c) {w : α} (hwQ' : w ∈ Q'.support)
    (hxw : x ≠ w) :
    (Walk.cons hxy Q').dropUntil w (List.mem_cons_of_mem x hwQ') = Q'.dropUntil w hwQ' := by
  change (if hx : x = w then _ else Q'.dropUntil w _) = _
  split_ifs with h
  · exact absurd h hxw
  · rfl

private theorem walk_first_cross_prefix {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (B A : Set α) (hsplit : ∀ z : α, z ∈ B ∨ z ∈ A) (hdisj : ∀ z : α, ¬ (z ∈ B ∧ z ∈ A))
    {p₀ w₀ : α} {Q : G.Walk p₀ w₀} (hQ : Q.IsPath) (hp : p₀ ∈ B) (hw : w₀ ∈ A) :
    ∃ (z w : α) (hwQ : w ∈ Q.support), z ∈ B ∧ w ∈ A ∧ G.Adj z w ∧
      (Q.dropUntil w hwQ).IsPath ∧
      (∀ q ∈ (Q.dropUntil w hwQ).support, q ∈ Q.support ∧ q ≠ p₀) := by
  induction Q with
  | nil => exact absurd ⟨hp, hw⟩ (hdisj _)
  | @cons x y c hxy Q' ih =>
    have hQ' : Q'.IsPath := hQ.of_cons
    have hx_not_Q' : x ∉ Q'.support := (List.nodup_cons.mp hQ.support_nodup).1
    by_cases hyA : y ∈ A
    · have hwQ : y ∈ (Walk.cons hxy Q').support := List.mem_cons_of_mem x Q'.start_mem_support
      have hdrop : (Walk.cons hxy Q').dropUntil y hwQ = Q' := by
        rw [dropUntil_cons_ne hxy Q' Q'.start_mem_support (G.ne_of_adj hxy), Walk.dropUntil_first]
      refine ⟨x, y, hwQ, hp, hyA, hxy, ?_, fun q hq ↦ ?_⟩
      · rw [hdrop]; exact hQ'
      · rw [hdrop] at hq
        exact ⟨List.mem_cons_of_mem x hq, fun hqx ↦ hx_not_Q' (hqx ▸ hq)⟩
    · have hyB : y ∈ B := (hsplit y).resolve_right hyA
      obtain ⟨z, w, hwQ', hzB, hwA, hzw, hdrop_path, hdrop_sub⟩ := ih hQ' hyB hw
      have hwQ : w ∈ (Walk.cons hxy Q').support := List.mem_cons_of_mem x hwQ'
      have hxw : x ≠ w := fun hxeq ↦ hdisj x ⟨hp, hxeq ▸ hwA⟩
      have hdrop : (Walk.cons hxy Q').dropUntil w hwQ = Q'.dropUntil w hwQ' :=
        dropUntil_cons_ne hxy Q' hwQ' hxw
      refine ⟨z, w, hwQ, hzB, hwA, hzw, hdrop ▸ hdrop_path, fun q hq ↦ ?_⟩
      rw [hdrop] at hq
      obtain ⟨hqQ', _⟩ := hdrop_sub q hq
      exact ⟨List.mem_cons_of_mem x hqQ', fun hqx ↦ hx_not_Q' (hqx ▸ hqQ')⟩

private theorem walk_first_cross_split_aux {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (L R : Set α) (hsplit : ∀ z : α, z ∈ L ∨ z ∈ R) (hdisj : ∀ z : α, ¬ (z ∈ L ∧ z ∈ R))
    {a b : α} {P : G.Walk a b} (hP : P.IsPath) (ha : a ∈ L) (hR : ∃ w ∈ P.support, w ∈ R) :
    ∃ (z w : α) (hzP : z ∈ P.support) (hwP : w ∈ P.support),
      G.Adj z w ∧ z ∈ L ∧ w ∈ R ∧
      (P.takeUntil z hzP).length + 1 + (P.dropUntil w hwP).length = P.length ∧
      (∀ q ∈ (P.takeUntil z hzP).support, q ∈ (P.dropUntil w hwP).support → False) := by
  induction P with
  | nil =>
    obtain ⟨w, hw, hwR⟩ := hR
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw; exact absurd ⟨ha, hwR⟩ (hdisj _)
  | @cons x y b' hxy P' ih =>
    have hP' : P'.IsPath := hP.of_cons
    have hx_not_P' : x ∉ P'.support := (List.nodup_cons.mp hP.support_nodup).1
    by_cases hyR : y ∈ R
    · have hxP : x ∈ (Walk.cons hxy P').support := List.mem_cons_self
      have hyP : y ∈ (Walk.cons hxy P').support :=
        List.mem_cons_of_mem x P'.start_mem_support
      have htake : (Walk.cons hxy P').takeUntil x hxP = Walk.nil := Walk.takeUntil_first _
      have hdrop : (Walk.cons hxy P').dropUntil y hyP = P' := by
        rw [dropUntil_cons_ne hxy P' P'.start_mem_support (G.ne_of_adj hxy), Walk.dropUntil_first]
      refine ⟨x, y, hxP, hyP, hxy, ha, hyR, ?_, fun q hq1 hq2 ↦ ?_⟩
      · rw [htake, hdrop]; simp [Walk.length_cons]; omega
      · rw [htake] at hq1; rw [hdrop] at hq2
        simp only [Walk.support_nil, List.mem_singleton] at hq1
        exact hx_not_P' (hq1 ▸ hq2)
    · have hyL : y ∈ L := (hsplit y).resolve_right hyR
      obtain ⟨w, hw, hwR⟩ := hR
      have hw' : w ∈ P'.support := by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact absurd ⟨ha, hwR⟩ (hdisj w)
        · exact hw'
      obtain ⟨z, w₀, hzP', hwP', hzw, hzL, hwR', hlen, hinter⟩ :=
        ih hP' hyL ⟨w, hw', hwR⟩
      have hzP : z ∈ (Walk.cons hxy P').support := List.mem_cons_of_mem x hzP'
      have hwP : w₀ ∈ (Walk.cons hxy P').support := List.mem_cons_of_mem x hwP'
      have hxz : x ≠ z := fun hxeq ↦ hx_not_P' (hxeq.symm ▸ hzP')
      have hxw : x ≠ w₀ := fun hxeq ↦ hx_not_P' (hxeq.symm ▸ hwP')
      have htake : (Walk.cons hxy P').takeUntil z hzP =
          Walk.cons hxy (P'.takeUntil z hzP') := Walk.takeUntil_cons hzP' hxz hxy
      have hdrop : (Walk.cons hxy P').dropUntil w₀ hwP = P'.dropUntil w₀ hwP' :=
        dropUntil_cons_ne hxy P' hwP' hxw
      refine ⟨z, w₀, hzP, hwP, hzw, hzL, hwR', ?_, fun q hq1 hq2 ↦ ?_⟩
      · rw [htake, hdrop, Walk.length_cons, Walk.length_cons]; omega
      · rw [htake] at hq1; rw [hdrop] at hq2
        rcases List.mem_cons.mp hq1 with rfl | hq1'
        · exact hx_not_P' ((P'.support_dropUntil_subset_support hwP') hq2)
        · exact hinter q hq1' hq2

private theorem walk_first_cross_split {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    (L R : Set α) (hsplit : ∀ z : α, z ∈ L ∨ z ∈ R) (hdisj : ∀ z : α, ¬ (z ∈ L ∧ z ∈ R))
    {a b : α} {P : G.Walk a b} (hP : P.IsPath)
    (hL : ∃ z ∈ P.support, z ∈ L) (hR : ∃ w ∈ P.support, w ∈ R) :
    ∃ (z w : α) (hzP : z ∈ P.support) (hwP : w ∈ P.support),
      G.Adj z w ∧ ((z ∈ L ∧ w ∈ R) ∨ (w ∈ L ∧ z ∈ R)) ∧
      (P.takeUntil z hzP).length + 1 + (P.dropUntil w hwP).length = P.length ∧
      (∀ q ∈ (P.takeUntil z hzP).support, q ∈ (P.dropUntil w hwP).support → False) := by
  rcases hsplit a with haL | haR
  · obtain ⟨z, w, hzP, hwP, hzw, hzL, hwR, hlen, hinter⟩ :=
      walk_first_cross_split_aux L R hsplit hdisj hP haL hR
    exact ⟨z, w, hzP, hwP, hzw, Or.inl ⟨hzL, hwR⟩, hlen, hinter⟩
  · obtain ⟨z, w, hzP, hwP, hzw, hzR, hwL, hlen, hinter⟩ :=
      walk_first_cross_split_aux R L (fun z ↦ (hsplit z).symm)
        (fun z ⟨h1, h2⟩ ↦ hdisj z ⟨h2, h1⟩) hP haR hL
    exact ⟨z, w, hzP, hwP, hzw, Or.inr ⟨hwL, hzR⟩, hlen, hinter⟩

private theorem splice_disjoint_isPath {G : SimpleGraph V} {a b c : V}
    {P : G.Walk a b} {R : G.Walk b c} (hP : P.IsPath) (hR : R.IsPath)
    (hinter : ∀ q ∈ P.support, q ∈ R.support → q = b) :
    (P.append R).IsPath := by
  refine (Walk.isPath_append P R).mpr ⟨hP, hR.tail, ?_⟩
  intro z hzP hzR
  have hzb := hinter z hzP (List.mem_of_mem_tail hzR)
  have hb_not_tail : b ∉ R.support.tail := by
    cases R with
    | nil => simp
    | cons _ _ => exact (List.nodup_cons.mp hR.support_nodup).1
  exact hb_not_tail (hzb ▸ hzR)

private theorem not_avoid_edge_of_strong [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {X Y : Set V} {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd)
    {a b : V} (P : G.Walk a b) (hP : IsLongestPath G P)
    {u v : V} (huv : G.Adj u v) (huP : u ∉ P.support) (hvP : v ∉ P.support) :
    False := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  suffices hmain : ∀ {X₀ Y₀ : Set V} {n₀ m₀ : ℕ}
      {xO : Fin n₀ ≃ ↑X₀} {yO : Fin m₀ ≃ ↑Y₀},
      IsStrongBipartiteOrdering G X₀ Y₀ xO yO →
      ∀ {i₀ : Fin n₀} {a₀ : Fin m₀}, u = (xO i₀).1 → v = (yO a₀).1 → False by
    rcases hS.bipartite.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · obtain ⟨i₀, hui⟩ := mem_xOrd_of_mem xOrd huX
      obtain ⟨a₀, hva⟩ := mem_xOrd_of_mem yOrd hvY
      exact hmain hS hui hva
    · obtain ⟨a₀, hua⟩ := mem_xOrd_of_mem yOrd huY
      obtain ⟨i₀, hvi⟩ := mem_xOrd_of_mem xOrd hvX
      exact hmain hS.symm hua hvi
  suffices hleft : ∀ {X₀ Y₀ : Set V} {n₀ m₀ : ℕ}
      {xO : Fin n₀ ≃ ↑X₀} {yO : Fin m₀ ≃ ↑Y₀}
      (hS₀ : IsStrongBipartiteOrdering G X₀ Y₀ xO yO)
      {i₀ : Fin n₀} {a₀ : Fin m₀},
      u = (xO i₀).1 → v = (yO a₀).1 →
      (∀ z ∈ P.support,
        (∃ i : Fin n₀, i < i₀ ∧ z = (xO i).1) ∨
        (∃ a : Fin m₀, a < a₀ ∧ z = (yO a).1)) →
      False by
    intro X₀ Y₀ n₀ m₀ xO yO hS₀ i₀ a₀ hu_eq hv_eq
    let L : Set V := {z | (∃ i : Fin n₀, i < i₀ ∧ z = (xO i).1) ∨
      (∃ a : Fin m₀, a < a₀ ∧ z = (yO a).1)}
    let R : Set V := {z | (∃ i : Fin n₀, i₀ ≤ i ∧ z = (xO i).1) ∨
      (∃ a : Fin m₀, a₀ ≤ a ∧ z = (yO a).1)}
    have hsplit_LR : ∀ z : V, z ∈ L ∨ z ∈ R := fun z ↦ by
      rcases hS₀.exists_ord z with ⟨i, rfl⟩ | ⟨a', rfl⟩
      · rcases lt_or_ge i i₀ with hlt | hge
        · exact Or.inl (Or.inl ⟨i, hlt, rfl⟩)
        · exact Or.inr (Or.inl ⟨i, hge, rfl⟩)
      · rcases lt_or_ge a' a₀ with hlt | hge
        · exact Or.inl (Or.inr ⟨a', hlt, rfl⟩)
        · exact Or.inr (Or.inr ⟨a', hge, rfl⟩)
    have hdisj_LR_set : ∀ z : V, ¬ (z ∈ L ∧ z ∈ R) := fun z ⟨hzL, hzR⟩ ↦ by
      rcases hzL with ⟨i, hi, rfl⟩ | ⟨a', ha', rfl⟩ <;> rcases hzR with ⟨j, hj, heq⟩ | ⟨c, hc, heq⟩
      · have := xO.injective (Subtype.ext heq); omega
      · exact hS₀.xOrd_ne_yOrd i c heq
      · exact hS₀.xOrd_ne_yOrd j a' heq.symm
      · have := yO.injective (Subtype.ext heq); omega
    have hR_strict : ∀ z ∈ P.support, z ∈ R →
        (∃ i : Fin n₀, i₀ < i ∧ z = (xO i).1) ∨
        (∃ a : Fin m₀, a₀ < a ∧ z = (yO a).1) := fun z hz hzR ↦ by
      rcases hzR with ⟨i, hi, rfl⟩ | ⟨a', ha', rfl⟩
      · rcases eq_or_lt_of_le hi with rfl | hgt
        · exact absurd (hu_eq ▸ hz) huP
        · exact Or.inl ⟨i, hgt, rfl⟩
      · rcases eq_or_lt_of_le ha' with rfl | hgt
        · exact absurd (hv_eq ▸ hz) hvP
        · exact Or.inr ⟨a', hgt, rfl⟩
    have hno_cross_step : ∀ {z w : V}, z ∈ P.support → w ∈ P.support →
        z ∈ L → w ∈ R → G.Adj z w →
        (G.Adj z u ∧ G.Adj v w) ∨ (G.Adj z v ∧ G.Adj u w) := by
      intro z w _ hwP hzL hwR hzw
      have huv_ord : G.Adj (xO i₀).1 (yO a₀).1 := hu_eq ▸ hv_eq ▸ huv
      have hwR' := hR_strict w hwP hwR
      rcases hzL with ⟨i, hi, rfl⟩ | ⟨a', ha', rfl⟩ <;>
        rcases hwR' with ⟨k, hk, rfl⟩ | ⟨c, hc, rfl⟩
      · exact absurd hzw (fun hadj ↦ by
          rcases hS₀.bipartite.mem_of_adj hadj with ⟨_, hkY⟩ | ⟨hiY, _⟩
          · exact Set.disjoint_left.mp hS₀.bipartite.disjoint (xO k).2 hkY
          · exact Set.disjoint_left.mp hS₀.bipartite.disjoint (xO i).2 hiY)
      · have hcr := hS₀.cross (le_of_lt hi) (le_of_lt hc) hzw huv_ord
        exact Or.inr ⟨hv_eq ▸ hcr.1, hu_eq ▸ hcr.2⟩
      · have hcr := hS₀.cross (le_of_lt hk) (le_of_lt ha') huv_ord hzw.symm
        exact Or.inl ⟨hu_eq ▸ hcr.1.symm, hv_eq ▸ hcr.2.symm⟩
      · exact absurd hzw (fun hadj ↦ by
          rcases hS₀.bipartite.mem_of_adj hadj with ⟨haX, _⟩ | ⟨_, hcX⟩
          · exact Set.disjoint_left.mp hS₀.bipartite.disjoint haX (yO a').2
          · exact Set.disjoint_left.mp hS₀.bipartite.disjoint hcX (yO c).2)
    by_cases hPL : ∃ z ∈ P.support, z ∈ L
    · by_cases hPR : ∃ w ∈ P.support, w ∈ R
      · obtain ⟨z, w, hzP, hwP, hzw, hLR, hlen_sum, hdisj_LR⟩ :=
          walk_first_cross_split L R hsplit_LR hdisj_LR_set hP.1 hPL hPR
        let P₁ := P.takeUntil z hzP
        let P₂ := P.dropUntil w hwP
        have hP₁ : P₁.IsPath := hP.1.takeUntil hzP
        have hP₂ : P₂.IsPath := hP.1.dropUntil hwP
        have hP₁_sub : ∀ q ∈ P₁.support, q ∈ P.support :=
          fun q hq ↦ P.support_takeUntil_subset_support hzP hq
        have hP₂_sub : ∀ q ∈ P₂.support, q ∈ P.support :=
          fun q hq ↦ P.support_dropUntil_subset_support hwP hq
        have h_lr_adj : (G.Adj z u ∧ G.Adj v w) ∨ (G.Adj z v ∧ G.Adj u w) := by
          rcases hLR with ⟨hzL, hwR⟩ | ⟨hwL, hzR⟩
          · exact hno_cross_step (P.support_takeUntil_subset_support hzP P₁.end_mem_support)
              (P.support_dropUntil_subset_support hwP P₂.start_mem_support) hzL hwR hzw
          · rcases hno_cross_step (P.support_dropUntil_subset_support hwP P₂.start_mem_support)
                (P.support_takeUntil_subset_support hzP P₁.end_mem_support)
                hwL hzR hzw.symm with ⟨hwu, hvz⟩ | ⟨hwv, huz⟩
            · exact Or.inr ⟨hvz.symm, hwu.symm⟩
            · exact Or.inl ⟨huz.symm, hwv.symm⟩
        have hglue : ∀ {u' v' : V}, (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) →
            G.Adj z u' → G.Adj u' v' → G.Adj v' w → False := by
          intro u' v' hu'v' hzu' huv' hvw'
          have hu'P : u' ∉ P.support :=
            hu'v'.elim (fun ⟨h1, _⟩ ↦ h1 ▸ huP) (fun ⟨h1, _⟩ ↦ h1 ▸ hvP)
          have hv'P : v' ∉ P.support :=
            hu'v'.elim (fun ⟨_, h2⟩ ↦ h2 ▸ hvP) (fun ⟨_, h2⟩ ↦ h2 ▸ huP)
          let Q : G.Walk a b := (P₁.concat hzu').append (Walk.cons huv' (Walk.cons hvw' P₂))
          have hQ_tail : (Walk.cons huv' (Walk.cons hvw' P₂)).IsPath :=
            Walk.IsPath.cons (Walk.IsPath.cons hP₂ fun hv' ↦ hv'P (hP₂_sub v' hv'))
              fun hu' ↦ by
                simp only [Walk.support_cons, List.mem_cons] at hu'
                rcases hu' with h_eq | huP2
                · exact G.ne_of_adj huv' h_eq
                · exact hu'P (hP₂_sub u' huP2)
          have hQ_path : Q.IsPath :=
            splice_disjoint_isPath (hP₁.concat (fun hu' ↦ hu'P (hP₁_sub u' hu')) hzu') hQ_tail
              fun q hq1 hq2 ↦ by
                simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hq1
                simp only [Walk.support_cons, List.mem_cons] at hq2
                rcases hq1 with hqP1 | rfl
                · rcases hq2 with hqu | hqv | hqP2
                  · exact absurd (hqu ▸ hP₁_sub q hqP1) hu'P
                  · exact absurd (hqv ▸ hP₁_sub q hqP1) hv'P
                  · exact False.elim (hdisj_LR q hqP1 hqP2)
                · rfl
          have hlen := hP.2 a b Q hQ_path
          have hQ_len : Q.length = P₁.length + 1 + 1 + 1 + P₂.length := by
            simp [Q, Walk.length_append, Walk.length_concat]; omega
          dsimp [P₁, P₂] at hQ_len; omega
        rcases h_lr_adj with ⟨hzu, hvw⟩ | ⟨hzv, huw⟩
        · exact hglue (Or.inl ⟨rfl, rfl⟩) hzu huv hvw
        · exact hglue (Or.inr ⟨rfl, rfl⟩) hzv huv.symm huw
      · exact hleft hS₀ hu_eq hv_eq fun z hz ↦ (hsplit_LR z).resolve_right
          fun hzR ↦ hPR ⟨z, hz, hzR⟩
    · have hP_sub_R : ∀ z ∈ P.support, z ∈ R := fun z hz ↦
        (hsplit_LR z).resolve_left fun hzL ↦ hPL ⟨z, hz, hzL⟩
      refine hleft hS₀.rev (i₀ := Fin.rev i₀) (a₀ := Fin.rev a₀)
        (by change u = (xO (Fin.rev (Fin.rev i₀))).1; simpa using hu_eq)
        (by change v = (yO (Fin.rev (Fin.rev a₀))).1; simpa using hv_eq) fun z hz ↦ ?_
      rcases hR_strict z hz (hP_sub_R z hz) with ⟨i, hi, rfl⟩ | ⟨a', ha', rfl⟩
      · exact Or.inl ⟨Fin.rev i, Fin.rev_lt_rev.mpr hi,
          by change (xO i).1 = (xO (Fin.rev (Fin.rev i))).1; simp⟩
      · exact Or.inr ⟨Fin.rev a', Fin.rev_lt_rev.mpr ha',
          by change (yO a').1 = (yO (Fin.rev (Fin.rev a'))).1; simp⟩
  intro X₀ Y₀ n₀ m₀ xO yO hS₀ i₀ a₀ hu_eq hv_eq hP_in_L
  have hP_len_pos : 0 < P.length := by
    by_contra h0
    have heq0 : P.length = 0 := by omega
    have hab : a = b := Walk.eq_of_length_eq_zero heq0
    subst hab
    have hnt : Nontrivial V := ⟨⟨u, v, G.ne_of_adj huv⟩⟩
    obtain ⟨w, haw⟩ := hconn.preconnected.exists_adj_of_nontrivial a
    have h1 := hP.2 a w (Walk.cons haw Walk.nil)
      (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj haw]))
    simp [heq0] at h1
  let S : Set V := {z | z ∈ P.support}
  let X' : Set ↑S := {z | (z : V) ∈ X₀}
  let Y' : Set ↑S := {z | (z : V) ∈ Y₀}
  obtain ⟨n', m', xOrd', yOrd', fx, fy, hS', hx'_eq, hy'_eq⟩ :=
    exists_induced_strongBipartiteOrdering hS₀ S
  have hP_edge : ∃ w, G.Adj a w ∧ w ∈ S := by
    cases P with
    | nil => simp at hP_len_pos
    | cons hadj Q₁ => exact ⟨_, hadj, List.mem_cons_of_mem a Q₁.start_mem_support⟩
  obtain ⟨w₁_P, haw₁, hw₁S⟩ := hP_edge
  have hn' : 0 < n' := by
    by_contra h0; have hn0 : n' = 0 := by omega
    rcases hS₀.bipartite.mem_of_adj haw₁ with ⟨haX, _⟩ | ⟨_, hbX⟩
    · exact absurd (xOrd'.symm ⟨⟨a, P.start_mem_support⟩, haX⟩).2 (by omega)
    · exact absurd (xOrd'.symm ⟨⟨w₁_P, hw₁S⟩, hbX⟩).2 (by omega)
  have hm' : 0 < m' := by
    by_contra h0; have hm0 : m' = 0 := by omega
    rcases hS₀.bipartite.mem_of_adj haw₁ with ⟨_, hbY⟩ | ⟨haY, _⟩
    · exact absurd (yOrd'.symm ⟨⟨w₁_P, hw₁S⟩, hbY⟩).2 (by omega)
    · exact absurd (yOrd'.symm ⟨⟨a, P.start_mem_support⟩, haY⟩).2 (by omega)
  let _ : DecidableEq ↑S := Classical.decEq ↑S
  let hP_sub_S : ∀ z ∈ P.support, z ∈ S := fun _ hz ↦ hz
  let P_S : (G.induce S).Walk ⟨a, P.start_mem_support⟩ ⟨b, P.end_mem_support⟩ :=
    P.induce S hP_sub_S
  have hPS_len : P_S.length = P.length := by
    have hmap := congr_arg Walk.length (Walk.map_induce P hP_sub_S)
    rwa [Walk.length_map] at hmap
  have hPS_path : P_S.IsPath :=
    Walk.IsPath.of_map ((Walk.map_induce P hP_sub_S).symm ▸ hP.1)
  have hPS_ham : P_S.IsHamiltonian := fun ⟨z, hzS⟩ ↦ by
    have hmem_ind : (⟨z, hzS⟩ : ↑S) ∈ P_S.support := by
      change (⟨z, hzS⟩ : ↑S) ∈ (P.induce S hP_sub_S).support
      rw [Walk.support_induce, List.mem_attachWith]
      exact hzS
    exact @List.count_eq_one_of_mem ↑S instBEqOfDecidableEq _ ⟨z, hzS⟩ P_S.support
      hPS_path.support_nodup hmem_ind
  obtain ⟨s₀, P_ind, Q_ind, h_canon⟩ :=
    exists_canonical_max_end_path hn' hm' xOrd' yOrd' hS' hPS_ham
  let xMaxIdx : Fin n₀ := fx ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩
  let yMaxIdx : Fin m₀ := fy ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩
  let xMax : V := (xO xMaxIdx).1
  let yMax : V := (yO yMaxIdx).1
  have hxMax_mem_S : xMax ∈ S := by
    change (xO (fx ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩)).1 ∈ S
    rw [← hx'_eq]; exact (xOrd' ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩).1.2
  have hyMax_mem_S : yMax ∈ S := by
    change (yO (fy ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩)).1 ∈ S
    rw [← hy'_eq]; exact (yOrd' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩).1.2
  have hxMax_lt : xMaxIdx < i₀ := by
    rcases hP_in_L xMax hxMax_mem_S with ⟨i, hi, heq⟩ | ⟨c, _, heq⟩
    · have : xMaxIdx = i := xO.injective (Subtype.ext heq); exact this ▸ hi
    · exact absurd heq (hS₀.xOrd_ne_yOrd xMaxIdx c)
  have hyMax_lt : yMaxIdx < a₀ := by
    rcases hP_in_L yMax hyMax_mem_S with ⟨i, _, heq⟩ | ⟨c, hc, heq⟩
    · exact absurd heq.symm (hS₀.xOrd_ne_yOrd i yMaxIdx)
    · have : yMaxIdx = c := yO.injective (Subtype.ext heq); exact this ▸ hc
  have hS_le_max : ∀ z ∈ S,
      (∃ i : Fin n₀, i ≤ xMaxIdx ∧ z = (xO i).1) ∨
      (∃ c : Fin m₀, c ≤ yMaxIdx ∧ z = (yO c).1) := by
    intro z hzS
    rcases hS₀.exists_ord z with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨j, hj⟩ := mem_xOrd_of_mem xOrd' (show (⟨(xO i).1, hzS⟩ : ↑S) ∈ X' from (xO i).2)
      have hji : fx j = i := xO.injective (Subtype.ext (by
        rw [← hx'_eq j]; exact (congr_arg Subtype.val hj).symm))
      exact Or.inl ⟨i, hji ▸ fx.monotone (Nat.le_sub_one_of_lt j.2), rfl⟩
    · obtain ⟨j, hj⟩ := mem_xOrd_of_mem yOrd' (show (⟨(yO c).1, hzS⟩ : ↑S) ∈ Y' from (yO c).2)
      have hjc : fy j = c := yO.injective (Subtype.ext (by
        rw [← hy'_eq j]; exact (congr_arg Subtype.val hj).symm))
      exact Or.inr ⟨c, hjc ▸ fy.monotone (Nat.le_sub_one_of_lt j.2), rfl⟩
  have hS_card_eq : n' + m' = P.length + 1 := by
    have hcard_S : Nat.card ↑S = n' + m' := by
      let _ : Fintype ↑S := Fintype.ofFinite ↑S
      rw [Nat.card_eq_fintype_card]
      let _ : DecidablePred (· ∈ X') := Classical.decPred _
      have e : Fin n' ⊕ Fin m' ≃ ↑S :=
        { toFun := fun | .inl j => (xOrd' j).1 | .inr c => (yOrd' c).1
          invFun := fun z =>
            if hz : z ∈ X' then .inl (xOrd'.symm ⟨z, hz⟩)
            else .inr (yOrd'.symm ⟨z,
              (Set.mem_union z X' Y' |>.mp (hS'.cover ▸ Set.mem_univ z)).resolve_left hz⟩)
          left_inv := fun
            | .inl j => by
              dsimp; split_ifs with h
              · exact congrArg Sum.inl (xOrd'.symm_apply_apply j)
              · exact absurd (xOrd' j).2 h
            | .inr c => by
              dsimp; split_ifs with h
              · exact absurd h (fun hx ↦
                  Set.disjoint_left.mp hS'.bipartite.disjoint hx (yOrd' c).2)
              · exact congrArg Sum.inr (yOrd'.symm_apply_apply c)
          right_inv := fun z => by
            dsimp; split_ifs with hz <;> simp }
      exact (Fintype.card_congr e).symm.trans (by simp [Fintype.card_sum])
    have hcard_P : Nat.card ↑S = P_S.length + 1 := by
      let _ : Fintype ↑S := Fintype.ofFinite ↑S
      rw [Nat.card_eq_fintype_card, hPS_ham.length_eq]
      have hpos : 0 < Fintype.card ↑S := Fintype.card_pos_iff.mpr ⟨⟨a, P.start_mem_support⟩⟩
      omega
    omega
  have hxMax_adj_yMax : G.Adj xMax yMax := by
    obtain ⟨_, _, hdiag', h_nm1', h_mn1', _⟩ := strongOrdering_hamiltonian_adjs hS' hPS_ham
    have hadj_ind : (G.induce S).Adj (xOrd' ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩).1
        (yOrd' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩).1 := by
      rcases lt_trichotomy n' m' with hlt | heq | hgt
      · have h := h_mn1' (by omega) (n' - 1) (Nat.sub_lt hn' Nat.one_pos) (by omega)
        have hf : (⟨(n' - 1) + 1, by omega⟩ : Fin m') =
            ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        exact congrArg (fun j ↦ (yOrd' j).1) hf ▸ h
      · have h := hdiag' (n' - 1) (Nat.sub_lt hn' Nat.one_pos) (by omega)
        have hf : (⟨n' - 1, by omega⟩ : Fin m') =
            ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        exact congrArg (fun j ↦ (yOrd' j).1) hf ▸ h
      · have h := h_nm1' (by omega) (m' - 1) (Nat.sub_lt hm' Nat.one_pos) (by omega)
        have hf : (⟨(m' - 1) + 1, by omega⟩ : Fin n') =
            ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        exact (congrArg (fun j ↦ (xOrd' j).1) hf ▸ h).symm
    simpa [hx'_eq, hy'_eq, xMax, yMax, xMaxIdx, yMaxIdx] using hadj_ind
  let B_P : Set V := {z | (∃ i : Fin n₀, i ≤ xMaxIdx ∧ z = (xO i).1) ∨
    (∃ c : Fin m₀, c ≤ yMaxIdx ∧ z = (yO c).1)}
  let A_P : Set V := {z | (∃ i : Fin n₀, xMaxIdx < i ∧ z = (xO i).1) ∨
    (∃ c : Fin m₀, yMaxIdx < c ∧ z = (yO c).1)}
  have hsplit_BA : ∀ z : V, z ∈ B_P ∨ z ∈ A_P := fun z ↦ by
    rcases hS₀.exists_ord z with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · rcases le_or_gt i xMaxIdx with hle | hgt
      · exact Or.inl (Or.inl ⟨i, hle, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, hgt, rfl⟩)
    · rcases le_or_gt c yMaxIdx with hle | hgt
      · exact Or.inl (Or.inr ⟨c, hle, rfl⟩)
      · exact Or.inr (Or.inr ⟨c, hgt, rfl⟩)
  have hdisj_BA : ∀ z : V, ¬ (z ∈ B_P ∧ z ∈ A_P) := fun z ⟨hzB, hzA⟩ ↦ by
    rcases hzB with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩ <;> rcases hzA with ⟨j, hj, heq⟩ | ⟨d, hd, heq⟩
    · have := xO.injective (Subtype.ext heq); omega
    · exact hS₀.xOrd_ne_yOrd i d heq
    · exact hS₀.xOrd_ne_yOrd j c heq.symm
    · have := yO.injective (Subtype.ext heq); omega
  have hST_disj : Disjoint S {u, v} := Set.disjoint_left.mpr fun z hzS hzT ↦ by
    rcases hzT with rfl | rfl
    · exact huP hzS
    · exact hvP hzS
  obtain ⟨p₀, w₀, Q, hp₀, hw₀, hQ_path, hQS_only, hQT_only⟩ :=
    exists_shortest_path_between_sets hconn (S := S) (T := {u, v})
      ⟨a, P.start_mem_support⟩ ⟨u, Set.mem_insert u {v}⟩
  have hw₀_A : w₀ ∈ A_P := by
    rcases hw₀ with rfl | rfl
    · exact Or.inl ⟨i₀, hxMax_lt, hu_eq⟩
    · exact Or.inr ⟨a₀, hyMax_lt, hv_eq⟩
  obtain ⟨z', w', hw'Q, hz'B, hw'A, hzw', hQ'_path, hQ'_sub⟩ :=
    walk_first_cross_prefix B_P A_P hsplit_BA hdisj_BA hQ_path (hS_le_max p₀ hp₀) hw₀_A
  let w₁ : V := if w₀ = u then v else u
  have hw₀₁ : G.Adj w₀ w₁ := by
    rcases hw₀ with rfl | rfl
    · simp [w₁, huv]
    · simp only [w₁, (G.ne_of_adj huv).symm, ↓reduceIte]; exact huv.symm
  have hw₁_not_Q' : w₁ ∉ (Q.dropUntil w' hw'Q).support := fun hm ↦ by
    have heq := hQT_only w₁ (hQ'_sub w₁ hm).1 (by rcases hw₀ with rfl | rfl <;> simp [w₁])
    exact G.ne_of_adj hw₀₁ heq.symm
  let R : G.Walk w' w₁ := (Q.dropUntil w' hw'Q).concat hw₀₁
  have hR_path : R.IsPath := hQ'_path.concat hw₁_not_Q' hw₀₁
  have hR_len : 1 ≤ R.length := by simp [R]
  have hR_disj_S : ∀ q ∈ R.support, q ∉ S := fun q hqR hqS ↦ by
    simp only [R, Walk.support_concat, List.mem_append, List.mem_singleton] at hqR
    rcases hqR with hqQ' | rfl
    · exact (hQ'_sub q hqQ').2 (hQS_only q (hQ'_sub q hqQ').1 hqS)
    · exact Set.disjoint_left.mp hST_disj hqS (by rcases hw₀ with rfl | rfl <;> simp [w₁])
  let P_G := P_ind.map (Embedding.induce (G := G) S).toHom
  let Q_G := Q_ind.map (Embedding.induce (G := G) S).toHom
  have hmap_sub : ∀ {s₁ t₁ : ↑S} (W : (G.induce S).Walk s₁ t₁),
      ∀ q ∈ (W.map (Embedding.induce (G := G) S).toHom).support, q ∈ S := by
    intro s₁ t₁ W q hq; rw [Walk.support_map] at hq
    obtain ⟨⟨q', hqS⟩, _, rfl⟩ := List.mem_map.mp hq; exact hqS
  have hsplice : ∀ {end₀ : V} (GWalk : G.Walk ((Embedding.induce (G := G) S).toHom s₀) end₀),
      GWalk.IsPath → (∀ q ∈ GWalk.support, q ∈ S) →
      G.Adj end₀ w' → GWalk.length + 1 ≥ P.length → False := by
    intro end₀ GWalk hGWalk_path hGWalk_sub hadj_end hlen_big
    let W : G.Walk ((Embedding.induce (G := G) S).toHom s₀) w₁ := (GWalk.concat hadj_end).append R
    have hw'_not_G : w' ∉ GWalk.support := fun hm ↦
      hR_disj_S w' R.start_mem_support (hGWalk_sub w' hm)
    have hW_path : W.IsPath :=
      splice_disjoint_isPath (hGWalk_path.concat hw'_not_G hadj_end) hR_path
        fun q hq1 hq2 ↦ by
          simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hq1
          rcases hq1 with hqG | rfl
          · exact absurd (hGWalk_sub q hqG) (hR_disj_S q hq2)
          · rfl
    have hlen := hP.2 ((Embedding.induce (G := G) S).toHom s₀) w₁ W hW_path
    have hW_len : W.length = GWalk.length + 1 + R.length := by
      simp only [W, R, Walk.length_append, Walk.length_concat]
    omega
  rcases hw'A with ⟨j', hj', hw'_eq⟩ | ⟨c', hc', hw'_eq⟩
  · have hyMax_adj_w' : G.Adj ((Embedding.induce (G := G) S).toHom
        (yOrd' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩).1) w' := by
      have hz'Y : ∃ c : Fin m₀, c ≤ yMaxIdx ∧ z' = (yO c).1 := by
        rcases hz'B with ⟨i, _, rfl⟩ | h
        · exact absurd (hw'_eq ▸ hzw') (fun hadj ↦ by
            rcases hS₀.bipartite.mem_of_adj hadj with ⟨_, hjY⟩ | ⟨hiY, _⟩
            · exact Set.disjoint_left.mp hS₀.bipartite.disjoint (xO j').2 hjY
            · exact Set.disjoint_left.mp hS₀.bipartite.disjoint (xO i).2 hiY)
        · exact h
      obtain ⟨c, hc, rfl⟩ := hz'Y
      have hcr := hS₀.cross (le_of_lt hj') hc hxMax_adj_yMax (hw'_eq ▸ hzw'.symm)
      have heqY : ((Embedding.induce (G := G) S).toHom
          (yOrd' ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩).1) = yMax := hy'_eq _
      exact heqY ▸ (hw'_eq ▸ hcr.2.symm)
    rcases h_canon with ⟨_, _, hQpath, hQlen, _⟩ | ⟨hQpath, hQlen, _, _, _⟩
    · exact hsplice Q_G (hQpath.map Subtype.val_injective) (hmap_sub Q_ind) hyMax_adj_w'
        (by rw [Walk.length_map]; omega)
    · exact hsplice Q_G (hQpath.map Subtype.val_injective) (hmap_sub Q_ind) hyMax_adj_w'
        (by rw [Walk.length_map]; omega)
  · have hxMax_adj_w' : G.Adj ((Embedding.induce (G := G) S).toHom
        (xOrd' ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩).1) w' := by
      have hz'X : ∃ i : Fin n₀, i ≤ xMaxIdx ∧ z' = (xO i).1 := by
        rcases hz'B with h | ⟨c, _, rfl⟩
        · exact h
        · exact absurd (hw'_eq ▸ hzw') (fun hadj ↦ by
            rcases hS₀.bipartite.mem_of_adj hadj with ⟨hcX, _⟩ | ⟨_, hc'X⟩
            · exact Set.disjoint_left.mp hS₀.bipartite.disjoint hcX (yO c).2
            · exact Set.disjoint_left.mp hS₀.bipartite.disjoint hc'X (yO c').2)
      obtain ⟨i, hi, rfl⟩ := hz'X
      have hcr := hS₀.cross hi (le_of_lt hc') (hw'_eq ▸ hzw') hxMax_adj_yMax
      have heqX : ((Embedding.induce (G := G) S).toHom
          (xOrd' ⟨n' - 1, Nat.sub_lt hn' Nat.one_pos⟩).1) = xMax := hx'_eq _
      exact heqX ▸ (hw'_eq ▸ hcr.2)
    rcases h_canon with ⟨hPpath, hPlen, _, _, _⟩ | ⟨_, _, hPpath, hPlen, _⟩
    · exact hsplice P_G (hPpath.map Subtype.val_injective) (hmap_sub P_ind) hxMax_adj_w'
        (by rw [Walk.length_map]; omega)
    · exact hsplice P_G (hPpath.map Subtype.val_injective) (hmap_sub P_ind) hxMax_adj_w'
        (by rw [Walk.length_map]; omega)

/-- **Cerioli et al. (2018) longest-path edge-hitting lemma**: in a finite connected bipartite
permutation graph `G`, every longest path contains at least one endpoint of every edge `u ~ v`. -/
theorem cerioli_longestPath_meets_edge [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hG : IsBipartitePermutationGraph G) {a b : V} (P : G.Walk a b) (hP : IsLongestPath G P)
    {u v : V} (huv : G.Adj u v) :
    u ∈ P.support ∨ v ∈ P.support := by
  classical
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨huP, hvP⟩ := hnot
  have hcard : 2 ≤ Nat.card V := by
    let _ : Fintype V := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨u, v, G.ne_of_adj huv⟩⟩
  obtain ⟨X, Y, n, m, xOrd, yOrd, _, _, hS⟩ := hG.exists_strongBipartiteOrdering hconn hcard
  exact not_avoid_edge_of_strong hconn hS P hP huv huP hvP

end CerioliLongestBPG

end Papers.arxiv_2202_02599
