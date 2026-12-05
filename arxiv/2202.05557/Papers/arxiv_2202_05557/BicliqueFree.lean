/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v1, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05557.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polynomial Chromatic Bound for $K_{t,t}$-Free and $H_s$-Free Graphs

This module gives a self-contained, unconditional proof under standard Lean axioms of
 in Alex Scott and Paul Seymour, *Polynomial bounds for chromatic number. V.
Excluding a tree of radius two and a complete multipartite graph* (`arXiv:2202.05557v1`,
`main.tex`).

Specifically, every finite graph `G` that is induced-$H_s$-free (where $s \ge 2$ and
$H_s = \mathrm{radiusTwoTree}\ s\ s$) and satisfies $\tau_2(G) < t$ (equivalently, contains no
$K_{t, t}$ subgraph) has chromatic number at most $(s (s^2 + s + 1) t)^{120 (s^2 + s + 1)}$.

The proof proceeds in five elementary combinatorial steps using only `ℕ` and `Finset`:
1. An elementary factorial/binomial bound `pow_succ_le_six_mul`: $t^t \le 6 (t - 1)^t$ for
   $t \ge 2$.
2. A double-counting bound `card_heavy_le` showing that in a $K_{t, t}$-free graph, fewer than
   $6 t$ vertices of any set `X` can miss at most $|Y| / (2 t)$ neighbors in a set `Y` of size at
   least $2 t^2$.
3. Independent-set extraction `exists_indepSet_across_parts` choosing `s` vertices from each of
   `s` large pools so that all $s^2$ chosen vertices are pairwise nonadjacent.
4. Minimum-degree private-neighborhood extraction `radiusTwoTree_of_many_external_neighbors`
   producing an induced copy of $H_s$ from a root vertex whose neighborhood has many vertices with
   large external degree.
5. Subgraph degeneracy `isSubgraphDegenerate_of_radiusTwoTree_free_of_tau2_lt`, yielding
   `colorable_poly1better` and `poly1better`.

## Main declarations

- `pow_succ_le_six_mul`: $t^t \le 6 (t - 1)^t$ for all $t \ge 2$.
- `heavy`, `heavy_def`, `mem_heavy`, `card_heavy_le`: heavy vertices relative to a target set
  and their $6 (t - 1)$ upper bound in $K_{t, t}$-free graphs.
- `exists_indepSet_across_parts`: extraction of pairwise nonadjacent $s$-tuples across `s` large
  vertex sets in a $K_{t, t}$-free graph.
- `radiusTwoTree_of_many_external_neighbors`: induced $H_s$ embedding from a vertex with many
  neighbors of large external degree.
- `isSubgraphDegenerate_of_radiusTwoTree_free_of_tau2_lt`: polynomial subgraph degeneracy of
  $H_s$-free, $K_{t, t}$-free graphs.
- `colorable_poly1better`, `poly1better`: unconditional colorability and chromatic-number bounds
  for .

## Source correspondence

Corresponds to `main.tex`,  (proved directly
here via elementary double-counting and subgraph degeneracy under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2202_05557

open scoped SimpleGraph

/-! ### 1. Elementary Exponential Bound on `ℕ` -/

section ExponentialBound

private lemma two_pow_sub_one_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := two_pow_sub_one_le_factorial (n + 1) (by omega)
    rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
    calc 2 * 2 ^ (n + 1 - 1) ≤ 2 * (n + 1).factorial := Nat.mul_le_mul_left 2 ih
      _ ≤ (n + 2) * (n + 1).factorial := Nat.mul_le_mul_right _ (by omega)

private lemma choose_mul_two_pow_sub_one_le_pow (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    k.choose j * 2 ^ (j - 1) ≤ k ^ j := by
  calc k.choose j * 2 ^ (j - 1)
      ≤ k.choose j * j.factorial :=
        Nat.mul_le_mul_left _ (two_pow_sub_one_le_factorial j hj)
    _ = j.factorial * k.choose j := mul_comm _ _
    _ = k.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose k j).symm
    _ ≤ k ^ j := Nat.descFactorial_le_pow k j

private lemma sum_Icc_two_pow_add_two (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j)) + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hlast : 2 ^ (k + 1 + 1 - (k + 1)) = 2 := by
      rw [show k + 1 + 1 - (k + 1) = 1 by omega, pow_one]
    have hshift : ∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 + 1 - j) =
        2 * ∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [show k + 1 + 1 - j = (k + 1 - j) + 1 by omega, pow_succ']
    rw [hlast, hshift]
    calc 2 + 2 * (∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j)) + 2
        = 2 * ((∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j)) + 2) := by ring
      _ = 2 * 2 ^ (k + 1) := by rw [ih]
      _ = 2 ^ (k + 1 + 1) := (pow_succ' 2 (k + 1)).symm

private lemma succ_pow_le_three_mul_pow (k : ℕ) : (k + 1) ^ k ≤ 3 * k ^ k := by
  have hmul : 2 ^ k * (k + 1) ^ k ≤ 2 ^ k * (3 * k ^ k) := by
    have hexp : (k + 1) ^ k = ∑ j ∈ Finset.range (k + 1), k ^ (k - j) * k.choose j := by
      calc (k + 1) ^ k = (1 + k) ^ k := by rw [add_comm]
        _ = ∑ j ∈ Finset.range (k + 1), 1 ^ j * k ^ (k - j) * k.choose j := add_pow 1 k k
        _ = ∑ j ∈ Finset.range (k + 1), k ^ (k - j) * k.choose j :=
            Finset.sum_congr rfl fun j _ ↦ by simp
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 k := by simp
    rw [hexp, Finset.mul_sum, hrange, Finset.sum_insert hnotmem]
    have h0 : 2 ^ k * (k ^ (k - 0) * k.choose 0) = 2 ^ k * k ^ k := by simp
    have hrest : ∑ j ∈ Finset.Icc 1 k, 2 ^ k * (k ^ (k - j) * k.choose j) ≤
        k ^ k * 2 ^ (k + 1) := by
      calc ∑ j ∈ Finset.Icc 1 k, 2 ^ k * (k ^ (k - j) * k.choose j)
          ≤ ∑ j ∈ Finset.Icc 1 k, k ^ k * 2 ^ (k + 1 - j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            simp only [Finset.mem_Icc] at hj
            have h2split : 2 ^ k = 2 ^ (j - 1) * 2 ^ (k + 1 - j) := by
              rw [← pow_add, show j - 1 + (k + 1 - j) = k by omega]
            have hksplit : k ^ j * k ^ (k - j) = k ^ k := by
              rw [← pow_add, show j + (k - j) = k by omega]
            calc 2 ^ k * (k ^ (k - j) * k.choose j)
                = (k.choose j * 2 ^ (j - 1)) * k ^ (k - j) * 2 ^ (k + 1 - j) := by
                  rw [h2split]; ring
              _ ≤ k ^ j * k ^ (k - j) * 2 ^ (k + 1 - j) := by
                  exact Nat.mul_le_mul_right _
                    (Nat.mul_le_mul_right _ (choose_mul_two_pow_sub_one_le_pow k hj.1))
              _ = k ^ k * 2 ^ (k + 1 - j) := by rw [hksplit]
        _ = k ^ k * ∑ j ∈ Finset.Icc 1 k, 2 ^ (k + 1 - j) := (Finset.mul_sum ..).symm
        _ ≤ k ^ k * 2 ^ (k + 1) :=
            Nat.mul_le_mul_left _ (by have := sum_Icc_two_pow_add_two k; omega)
    rw [h0]
    calc 2 ^ k * k ^ k + ∑ j ∈ Finset.Icc 1 k, 2 ^ k * (k ^ (k - j) * k.choose j)
        ≤ 2 ^ k * k ^ k + k ^ k * 2 ^ (k + 1) := Nat.add_le_add_left hrest _
      _ = 2 ^ k * (3 * k ^ k) := by rw [pow_succ']; ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- For every integer `t ≥ 2`, $t^t \le 6 (t - 1)^t$. -/
theorem pow_succ_le_six_mul {t : ℕ} (ht : 2 ≤ t) : t ^ t ≤ 6 * (t - 1) ^ t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel]
  calc (k + 1) ^ (k + 1) = (k + 1) * (k + 1) ^ k := pow_succ' (k + 1) k
    _ ≤ (2 * k) * (3 * k ^ k) := Nat.mul_le_mul (by omega) (succ_pow_le_three_mul_pow k)
    _ = 6 * (k * k ^ k) := by ring
    _ = 6 * k ^ (k + 1) := by rw [← pow_succ']

end ExponentialBound

/-! ### 2. Heavy-Vertex Double-Counting Bound -/

section HeavyVertices

private lemma completeEquipartiteGraph_two_isContained_of_complete {V : Type*}
    {G : SimpleGraph V} {t : ℕ} {S T : Finset V}
    (hS : S.card = t) (hT : T.card = t) (hST : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) :
    SimpleGraph.completeEquipartiteGraph 2 t ⊑ G := by
  let eS : Fin t ≃ S := (S.equivFinOfCardEq hS).symm
  let eT : Fin t ≃ T := (T.equivFinOfCardEq hT).symm
  let φ : Fin 2 × Fin t → V := fun p ↦ if p.1 = 0 then (eS p.2).1 else (eT p.2).1
  have hφ_inj : Function.Injective φ := by
    intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    dsimp only [φ] at heq
    by_cases h₁ : i₁ = 0 <;> by_cases h₂ : i₂ = 0
    · simp only [h₁, h₂, ↓reduceIte] at heq
      have hk : k₁ = k₂ := eS.injective (Subtype.ext heq)
      exact Prod.ext (h₁.trans h₂.symm) hk
    · simp only [h₁, h₂, ↓reduceIte] at heq
      have hadj : G.Adj (eS k₁).1 (eT k₂).1 := hST _ (eS k₁).2 _ (eT k₂).2
      rw [heq] at hadj
      exact (G.loopless.irrefl _ hadj).elim
    · simp only [h₁, h₂, ↓reduceIte] at heq
      have hadj : G.Adj (eS k₂).1 (eT k₁).1 := hST _ (eS k₂).2 _ (eT k₁).2
      rw [← heq] at hadj
      exact (G.loopless.irrefl _ hadj).elim
    · simp only [h₁, h₂, ↓reduceIte] at heq
      have hi : i₁ = i₂ := by
        apply Fin.ext
        have hi₁ : i₁.1 ≠ 0 := fun h ↦ h₁ (Fin.ext h)
        have hi₂ : i₂.1 ≠ 0 := fun h ↦ h₂ (Fin.ext h)
        omega
      have hk : k₁ = k₂ := eT.injective (Subtype.ext heq)
      exact Prod.ext hi hk
  refine ⟨⟨⟨φ, fun {p q} hadj ↦ ?_⟩, hφ_inj⟩⟩
  rw [SimpleGraph.completeEquipartiteGraph_adj] at hadj
  dsimp only [φ]
  by_cases hp : p.1 = 0
  · have hq : q.1 ≠ 0 := fun h ↦ hadj (hp.trans h.symm)
    simp only [hp, hq, ↓reduceIte]
    exact hST _ (eS p.2).2 _ (eT q.2).2
  · have hq : q.1 = 0 := by
      apply Fin.ext
      have hp1 : p.1.1 ≠ 0 := fun h ↦ hp (Fin.ext h)
      have hne : p.1.1 ≠ q.1.1 := fun h ↦ hadj (Fin.ext h)
      omega
    simp only [hp, hq, ↓reduceIte]
    exact (hST _ (eS q.2).2 _ (eT p.2).2).symm

private lemma ncard_adj_eq_card_filter {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (Y : Finset V) (x : V) :
    ({y : V | y ∈ Y ∧ G.Adj x y} : Set V).ncard = (Y.filter (G.Adj x)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

/-- The finset of vertices in `X` that are adjacent to at least `Y.card - Y.card / (2 * t)`
vertices of `Y`. -/
noncomputable def heavy {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (X Y : Finset V) : Finset V :=
  X.filter (fun x ↦ Y.card - Y.card / (2 * t) ≤ ({y : V | y ∈ Y ∧ G.Adj x y} : Set V).ncard)

/-- Definitional expansion of `heavy`. -/
lemma heavy_def {V : Type*} (G : SimpleGraph V) (t : ℕ) (X Y : Finset V) :
    heavy G t X Y =
      X.filter (fun x ↦ Y.card - Y.card / (2 * t) ≤ ({y : V | y ∈ Y ∧ G.Adj x y} : Set V).ncard) :=
  by rfl

/-- Membership characterization for `heavy`. -/
@[simp, grind =]
lemma mem_heavy {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {X Y : Finset V} {x : V} :
    x ∈ heavy G t X Y ↔
      x ∈ X ∧ Y.card - Y.card / (2 * t) ≤ ({y : V | y ∈ Y ∧ G.Adj x y} : Set V).ncard := by
  simp [heavy_def]

private lemma choose_le_six_mul_choose_sub_div {t m : ℕ} (ht : 2 ≤ t) (hm : 2 * t ^ 2 ≤ m) :
    m.choose t ≤ 6 * (m - m / (2 * t)).choose t := by
  set q := m / (2 * t)
  set d := m - q
  have h2tq : 2 * t * q ≤ m := Nat.mul_div_le m (2 * t)
  have hqm : q ≤ m := by nlinarith
  have hd_add : d + q = m := Nat.sub_add_cancel hqm
  have hstep : ∀ j ∈ Finset.range t, (t - 1) * (m - j) ≤ t * (d - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2j : 2 * j ≤ m := by nlinarith
    have htqj : t * q + j ≤ m := by nlinarith
    have hqj : q + j ≤ m := by nlinarith
    have hdm : d - j + q = m - j := by omega
    have h1 : (t - 1) * (m - j) + (m - j) = t * (m - j) := by
      have : t - 1 + 1 = t := by omega
      calc (t - 1) * (m - j) + (m - j) = (t - 1 + 1) * (m - j) := by ring
        _ = t * (m - j) := by rw [this]
    have h2 : t * (d - j) + t * q = t * (m - j) := by
      rw [← mul_add, hdm]
    omega
  have hprod : (t - 1) ^ t * m.descFactorial t ≤ (t - 1) ^ t * (6 * d.descFactorial t) := by
    calc (t - 1) ^ t * m.descFactorial t
        = (∏ _j ∈ Finset.range t, (t - 1)) * ∏ j ∈ Finset.range t, (m - j) := by
          rw [Finset.prod_const, Finset.card_range, Nat.descFactorial_eq_prod_range]
      _ = ∏ j ∈ Finset.range t, ((t - 1) * (m - j)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ j ∈ Finset.range t, (t * (d - j)) := Finset.prod_le_prod hstep
      _ = (∏ _j ∈ Finset.range t, t) * ∏ j ∈ Finset.range t, (d - j) := Finset.prod_mul_distrib
      _ = t ^ t * d.descFactorial t := by
          rw [Finset.prod_const, Finset.card_range, Nat.descFactorial_eq_prod_range]
      _ ≤ (6 * (t - 1) ^ t) * d.descFactorial t :=
          Nat.mul_le_mul_right _ (pow_succ_le_six_mul ht)
      _ = (t - 1) ^ t * (6 * d.descFactorial t) := by ring
  have hdesc : m.descFactorial t ≤ 6 * d.descFactorial t :=
    Nat.le_of_mul_le_mul_left hprod (pow_pos (by omega) t)
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hdesc' : t.factorial * m.choose t ≤ t.factorial * (6 * d.choose t) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hdesc' (Nat.factorial_pos t)

/-- **Heavy-vertex double-counting bound**: if `2 ≤ t`, `completeEquipartiteNum G 2 < t`, and
`2 * t ^ 2 ≤ Y.card`, then at most `6 * (t - 1)` vertices of `X` belong to `heavy G t X Y`. -/
theorem card_heavy_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht : 2 ≤ t) (htau : completeEquipartiteNum G 2 < t)
    {X Y : Finset V} (hY : 2 * t ^ 2 ≤ Y.card) :
    (heavy G t X Y).card ≤ 6 * (t - 1) := by
  classical
  set H := heavy G t X Y
  set m := Y.card
  set q := m / (2 * t)
  set d := m - q
  have h2tq : 2 * t * q ≤ m := Nat.mul_div_le m (2 * t)
  have h4q : 4 * q ≤ m := by nlinarith
  have h4t : 4 * t ≤ m := by nlinarith
  have htd : t ≤ d := by omega
  have hchoose_pos : 0 < d.choose t := Nat.choose_pos htd
  have hchoose_le : m.choose t ≤ 6 * d.choose t := choose_le_six_mul_choose_sub_div ht hY
  have hlow : H.card * d.choose t ≤
      ∑ x ∈ H, ((Y.powersetCard t).filter (fun T ↦ ∀ y ∈ T, G.Adj x y)).card := by
    calc H.card * d.choose t
        = ∑ _x ∈ H, d.choose t := by simp
      _ ≤ ∑ x ∈ H, ((Y.powersetCard t).filter (fun T ↦ ∀ y ∈ T, G.Adj x y)).card := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hdeg : d ≤ (Y.filter (G.Adj x)).card := by
            rw [← ncard_adj_eq_card_filter]
            exact (mem_heavy.mp hx).2
          calc d.choose t
              ≤ (Y.filter (G.Adj x)).card.choose t := Nat.choose_le_choose t hdeg
            _ = ((Y.filter (G.Adj x)).powersetCard t).card := (Finset.card_powersetCard _ _).symm
            _ ≤ ((Y.powersetCard t).filter (fun T ↦ ∀ y ∈ T, G.Adj x y)).card := by
                refine Finset.card_le_card fun T hT ↦ ?_
                rw [Finset.mem_powersetCard] at hT
                rw [Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨hT.1.trans (Finset.filter_subset _ Y), hT.2⟩, fun y hy ↦ ?_⟩
                exact (Finset.mem_filter.mp (hT.1 hy)).2
  have hswap :
      ∑ x ∈ H, ((Y.powersetCard t).filter (fun T ↦ ∀ y ∈ T, G.Adj x y)).card =
      ∑ T ∈ Y.powersetCard t, (H.filter (fun x ↦ ∀ y ∈ T, G.Adj x y)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hhigh :
      ∑ T ∈ Y.powersetCard t, (H.filter (fun x ↦ ∀ y ∈ T, G.Adj x y)).card ≤
      (6 * (t - 1)) * d.choose t := by
    have hCT : ∀ T ∈ Y.powersetCard t,
        (H.filter (fun x ↦ ∀ y ∈ T, G.Adj x y)).card ≤ t - 1 := by
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      by_contra hlt
      push Not at hlt
      have hge : t ≤ (H.filter (fun x ↦ ∀ y ∈ T, G.Adj x y)).card := by omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
      have hST : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y := fun x hx y hy ↦
        (Finset.mem_filter.mp (hSsub hx)).2 y hy
      have hsub := completeEquipartiteGraph_two_isContained_of_complete hScard hT.2 hST
      exact (completeEquipartiteNum_lt_iff (by omega : 1 ≤ 2)).mp htau hsub
    calc ∑ T ∈ Y.powersetCard t, (H.filter (fun x ↦ ∀ y ∈ T, G.Adj x y)).card
        ≤ ∑ _T ∈ Y.powersetCard t, (t - 1) := Finset.sum_le_sum hCT
      _ = m.choose t * (t - 1) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
      _ ≤ (6 * d.choose t) * (t - 1) := Nat.mul_le_mul_right _ hchoose_le
      _ = (6 * (t - 1)) * d.choose t := by ring
  exact Nat.le_of_mul_le_mul_right (hlow.trans (hswap.trans_le hhigh)) hchoose_pos

end HeavyVertices

/-! ### 3. Independent-Set Extraction Across `s` Large Pools -/

section IndepSetExtraction

private lemma card_filter_ne_and_not_adj_ge_div {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {Y : Finset V} {x : V}
    (hnot : (Y.filter (G.Adj x)).card < Y.card - Y.card / (2 * t)) :
    Y.card / (2 * t) ≤ (Y.filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)).card := by
  have hcov : Y ⊆ (Y.filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)) ∪ (Y.filter (G.Adj x)) ∪ {x} := by
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    by_cases hyx : y = x
    · exact Or.inr hyx
    · by_cases hadj : G.Adj x y
      · exact Or.inl (Or.inr ⟨hy, hadj⟩)
      · exact Or.inl (Or.inl ⟨hy, hyx, hadj⟩)
  have hcard : Y.card ≤ (Y.filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)).card +
      (Y.filter (G.Adj x)).card + 1 := by
    calc Y.card
        ≤ ((Y.filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)) ∪ (Y.filter (G.Adj x)) ∪ {x}).card :=
          Finset.card_le_card hcov
      _ ≤ ((Y.filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)) ∪ (Y.filter (G.Adj x))).card +
            ({x} : Finset V).card := Finset.card_union_le _ _
      _ ≤ (Y.filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)).card + (Y.filter (G.Adj x)).card + 1 := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
  omega

/-- **Independent-set extraction across `s` pools**: in a $K_{t, t}$-free graph with `2 ≤ t`,
given `s` vertex pools `S q` each of size at least
`(6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2)`, there exist `s` distinct vertices in each
`S q` such that all `s ^ 2` chosen vertices are pairwise nonadjacent. -/
theorem exists_indepSet_across_parts {V : Type*} [Finite V] {G : SimpleGraph V} {s t : ℕ}
    (ht : 2 ≤ t) (htau : completeEquipartiteNum G 2 < t)
    {S : Fin s → Finset V}
    (hcard : ∀ q, (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) ≤ (S q).card) :
    ∃ b : Fin s → Fin s → V,
      (∀ q k, b q k ∈ S q) ∧
      (∀ q, Function.Injective (b q)) ∧
      (∀ q₁ q₂ k₁ k₂, ¬ G.Adj (b q₁ k₁) (b q₂ k₂)) := by
  classical
  set C := 6 * s * t + 2 * t ^ 2 + 2
  have hstep : ∀ r ≤ s ^ 2,
      ∃ (X T : Fin s → Finset V),
        (∀ q, X q ⊆ S q) ∧
        (∀ q, (X q).card ≤ s) ∧
        (∑ q : Fin s, (X q).card = r) ∧
        (∀ p q, ∀ u ∈ X p, ∀ v ∈ X q, ¬ G.Adj u v) ∧
        (∀ q, T q ⊆ S q) ∧
        (∀ q, Disjoint (T q) (X q)) ∧
        (∀ p q, ∀ u ∈ X p, ∀ y ∈ T q, ¬ G.Adj u y) ∧
        (∀ q, C * (2 * t) ^ (s ^ 2 - r) ≤ (T q).card) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨fun _ ↦ ∅, S, fun _ ↦ Finset.empty_subset _, fun _ ↦ Nat.zero_le s, by simp,
        fun _ _ _ hu ↦ (Finset.notMem_empty _ hu).elim, fun _ ↦ Finset.Subset.rfl,
        fun _ ↦ Finset.disjoint_empty_right _, fun _ _ _ hu ↦ (Finset.notMem_empty _ hu).elim,
        fun q ↦ by simpa using hcard q⟩
    | succ r ih =>
      obtain ⟨X, T, hXsub, hXle, hXsum, hXind, hTsub, hdisj, hXT, hTcard⟩ :=
        ih (Nat.le_of_succ_le hr)
      have hq₀ : ∃ q₀ : Fin s, (X q₀).card < s := by
        by_contra hall
        push Not at hall
        have hge : s ^ 2 ≤ ∑ q : Fin s, (X q).card := by
          calc s ^ 2 = ∑ _q : Fin s, s := by simp [sq]
            _ ≤ ∑ q : Fin s, (X q).card := Finset.sum_le_sum fun q _ ↦ hall q
        omega
      obtain ⟨q₀, hq₀lt⟩ := hq₀
      let Bad : Finset V := Finset.univ.biUnion (fun p : Fin s ↦ heavy G t (T q₀) (T p))
      have hBad_card : Bad.card ≤ 6 * s * t := by
        calc Bad.card
            ≤ ∑ p : Fin s, (heavy G t (T q₀) (T p)).card := Finset.card_biUnion_le
          _ ≤ ∑ _p : Fin s, (6 * t) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hTp_ge : 2 * t ^ 2 ≤ (T p).card := by
                have hpow : 1 ≤ (2 * t) ^ (s ^ 2 - r) := Nat.one_le_pow _ _ (by omega)
                calc 2 * t ^ 2 ≤ C := by omega
                  _ = C * 1 := (mul_one C).symm
                  _ ≤ C * (2 * t) ^ (s ^ 2 - r) := Nat.mul_le_mul_left C hpow
                  _ ≤ (T p).card := hTcard p
              exact (card_heavy_le ht htau hTp_ge).trans (by omega)
          _ = 6 * s * t := by simp; ring
      have hBad_lt : Bad.card < (T q₀).card := by
        have hpow : 1 ≤ (2 * t) ^ (s ^ 2 - r) := Nat.one_le_pow _ _ (by omega)
        have hTq0 : C ≤ (T q₀).card := by
          calc C = C * 1 := (mul_one C).symm
            _ ≤ C * (2 * t) ^ (s ^ 2 - r) := Nat.mul_le_mul_left C hpow
            _ ≤ (T q₀).card := hTcard q₀
        omega
      obtain ⟨x, hxTq₀, hxnotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
      have hxnotX : x ∉ X q₀ := Finset.disjoint_left.mp (hdisj q₀) hxTq₀
      have hx_not_heavy : ∀ p : Fin s,
          ((T p).filter (G.Adj x)).card < (T p).card - (T p).card / (2 * t) := by
        intro p
        have hnot : x ∉ heavy G t (T q₀) (T p) := fun hmem ↦
          hxnotBad (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hmem⟩)
        rw [mem_heavy, ncard_adj_eq_card_filter] at hnot
        push Not at hnot
        exact hnot hxTq₀
      let X' : Fin s → Finset V := fun q ↦ if q = q₀ then insert x (X q₀) else X q
      let T' : Fin s → Finset V := fun q ↦ (T q).filter (fun y ↦ y ≠ x ∧ ¬ G.Adj x y)
      refine ⟨X', T', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro q
        dsimp only [X']
        split_ifs with hq
        · rw [hq]
          exact Finset.insert_subset (hTsub q₀ hxTq₀) (hXsub q₀)
        · exact hXsub q
      · intro q
        dsimp only [X']
        split_ifs with hq
        · rw [Finset.card_insert_of_notMem hxnotX]
          omega
        · exact hXle q
      · have hsum : ∑ q : Fin s, (X' q).card = (∑ q : Fin s, (X q).card) + 1 := by
          have hsplit1 := (Finset.add_sum_erase (s := Finset.univ) (f := fun q ↦ (X' q).card)
            (a := q₀) (Finset.mem_univ q₀)).symm
          have hsplit2 := (Finset.add_sum_erase (s := Finset.univ) (f := fun q ↦ (X q).card)
            (a := q₀) (Finset.mem_univ q₀)).symm
          rw [hsplit1, hsplit2]
          have hrest : ∑ q ∈ Finset.univ.erase q₀, (X' q).card =
              ∑ q ∈ Finset.univ.erase q₀, (X q).card := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
            simp [X', hne]
          rw [hrest]
          have hq₀card : (X' q₀).card = (X q₀).card + 1 := by
            simp [X', Finset.card_insert_of_notMem hxnotX]
          omega
        omega
      · intro p q u hu v hv
        dsimp only [X'] at hu hv
        have hu' : u = x ∨ u ∈ X p := by
          split_ifs at hu with hp
          · rcases Finset.mem_insert.mp hu with hu_eq | huX
            · exact Or.inl hu_eq
            · exact Or.inr (hp ▸ huX)
          · exact Or.inr hu
        have hv' : v = x ∨ v ∈ X q := by
          split_ifs at hv with hq
          · rcases Finset.mem_insert.mp hv with hv_eq | hvX
            · exact Or.inl hv_eq
            · exact Or.inr (hq ▸ hvX)
          · exact Or.inr hv
        rcases hu' with hu_eq | huX <;> rcases hv' with hv_eq | hvX
        · rw [hu_eq, hv_eq]; exact G.loopless.irrefl x
        · rw [hu_eq]; exact fun hadj ↦ hXT q q₀ v hvX x hxTq₀ hadj.symm
        · rw [hv_eq]; exact hXT p q₀ u huX x hxTq₀
        · exact hXind p q u huX v hvX
      · intro q
        exact (Finset.filter_subset _ (T q)).trans (hTsub q)
      · intro q
        refine Finset.disjoint_left.mpr fun y hyT' hyX' ↦ ?_
        have hyT : y ∈ T q := (Finset.mem_filter.mp hyT').1
        have hyne : y ≠ x := (Finset.mem_filter.mp hyT').2.1
        dsimp only [X'] at hyX'
        split_ifs at hyX' with hq
        · rcases Finset.mem_insert.mp hyX' with hy_eq | hyX
          · exact hyne hy_eq
          · exact Finset.disjoint_left.mp (hdisj q) hyT (hq ▸ hyX)
        · exact Finset.disjoint_left.mp (hdisj q) hyT hyX'
      · intro p q u hu y hy
        have hyT : y ∈ T q := (Finset.mem_filter.mp hy).1
        have hyna : ¬ G.Adj x y := (Finset.mem_filter.mp hy).2.2
        dsimp only [X'] at hu
        split_ifs at hu with hp
        · rcases Finset.mem_insert.mp hu with hu_eq | huX
          · rw [hu_eq]; exact hyna
          · exact hXT p q u (hp ▸ huX) y hyT
        · exact hXT p q u hu y hyT
      · intro q
        have hdiv : (T q).card / (2 * t) ≤ (T' q).card :=
          card_filter_ne_and_not_adj_ge_div (hx_not_heavy q)
        have hexp : s ^ 2 - r = (s ^ 2 - (r + 1)) + 1 := by omega
        have hmul : C * (2 * t) ^ (s ^ 2 - (r + 1)) * (2 * t) ≤ (T q).card := by
          calc C * (2 * t) ^ (s ^ 2 - (r + 1)) * (2 * t)
              = C * ((2 * t) ^ (s ^ 2 - (r + 1)) * (2 * t)) := by ring
            _ = C * (2 * t) ^ ((s ^ 2 - (r + 1)) + 1) := by rw [← pow_succ]
            _ = C * (2 * t) ^ (s ^ 2 - r) := by rw [← hexp]
            _ ≤ (T q).card := hTcard q
        exact ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr hmul).trans hdiv
  obtain ⟨X, _, hXsub, hXle, hXsum, hXind, _, _, _, _⟩ := hstep (s ^ 2) le_rfl
  have hXeq : ∀ q : Fin s, (X q).card = s := by
    intro q
    by_contra hne
    have hlt : (X q).card < s := lt_of_le_of_ne (hXle q) hne
    have hsumlt : ∑ p : Fin s, (X p).card < ∑ _p : Fin s, s :=
      Finset.sum_lt_sum (fun p _ ↦ hXle p) ⟨q, Finset.mem_univ q, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsumlt
    have : s * s = s ^ 2 := (sq s).symm
    omega
  refine ⟨fun q k ↦ ((X q).equivFinOfCardEq (hXeq q) |>.symm k).1,
    fun q k ↦ hXsub q ((X q).equivFinOfCardEq (hXeq q) |>.symm k).2,
    fun q ↦ Subtype.val_injective.comp ((X q).equivFinOfCardEq (hXeq q)).symm.injective,
    fun q₁ q₂ k₁ k₂ ↦ hXind q₁ q₂ _ ((X q₁).equivFinOfCardEq (hXeq q₁) |>.symm k₁).2
      _ ((X q₂).equivFinOfCardEq (hXeq q₂) |>.symm k₂).2⟩

end IndepSetExtraction

/-! ### 4. Minimum-Degree Private-Neighborhood Extraction of $H_s$ -/

section RadiusTwoTreeExtraction

/-- **Minimum-degree private-neighborhood extraction**: in a $K_{t, t}$-free graph with `2 ≤ s`,
`2 ≤ t`, if `r` is adjacent to all vertices of `A` and nonadjacent to all vertices of `B`, with
`(14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s ≤ A.card` and every `a ∈ A` having at least
`(6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s` neighbors in `B`, then `G`
contains `SimpleGraph.radiusTwoTree s s` as an induced subgraph. -/
theorem radiusTwoTree_of_many_external_neighbors {V : Type*} [Finite V] {G : SimpleGraph V}
    {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (htau : completeEquipartiteNum G 2 < t) (r : V) {A B : Finset V}
    (hA_adj : ∀ a ∈ A, G.Adj r a) (hB_nonadj : ∀ b ∈ B, ¬ G.Adj r b)
    (hA_card : (14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s ≤ A.card)
    (hAB : ∀ a ∈ A,
      (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s ≤
        ({b : V | b ∈ B ∧ G.Adj a b} : Set V).ncard) :
    SimpleGraph.radiusTwoTree s s ⊴ G := by
  classical
  have hAB' : ∀ a ∈ A,
      (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s ≤
        (B.filter (G.Adj a)).card := fun a ha ↦ by
    rw [← ncard_adj_eq_card_filter]
    exact hAB a ha
  set M₀ := (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2)
  have hM₀_ge : 2 * t ^ 2 ≤ M₀ := by
    have hpow : 1 ≤ (2 * t) ^ (s ^ 2) := Nat.one_le_pow _ _ (by omega)
    calc 2 * t ^ 2 ≤ 6 * s * t + 2 * t ^ 2 + 2 := by omega
      _ = (6 * s * t + 2 * t ^ 2 + 2) * 1 := (mul_one _).symm
      _ ≤ M₀ := Nat.mul_le_mul_left _ hpow
  have hstep : ∀ i ≤ s,
      ∃ (a : Fin i → V) (S : Fin i → Finset V) (Ai Bi : Finset V),
        (∀ p, a p ∈ A) ∧
        (∀ p q, ¬ G.Adj (a p) (a q)) ∧
        (∀ p, S p ⊆ B) ∧
        (∀ p, M₀ * (2 * t) ^ (s - i) ≤ (S p).card) ∧
        (∀ p q, ∀ b ∈ S q, G.Adj (a p) b ↔ p = q) ∧
        (Ai ⊆ A) ∧
        (∀ x ∈ Ai, ∀ p, ¬ G.Adj (a p) x) ∧
        ((14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) * (2 * t) ^ (s - i) ≤ Ai.card) ∧
        (Bi ⊆ B) ∧
        (∀ y ∈ Bi, ∀ p, ¬ G.Adj (a p) y) ∧
        (∀ x ∈ Ai, M₀ * (2 * t) ^ (s - i) ≤ (Bi.filter (G.Adj x)).card) ∧
        (∀ x ∈ Ai, ∀ p, ((S p).filter (G.Adj x)).card < (S p).card - (S p).card / (2 * t)) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, A, B, fun p ↦ p.elim0, fun p ↦ p.elim0,
        fun p ↦ p.elim0, fun p ↦ p.elim0, fun p ↦ p.elim0, Finset.Subset.rfl,
        fun _ _ p ↦ p.elim0, by simpa using hA_card, Finset.Subset.rfl,
        fun _ _ p ↦ p.elim0, by simpa using hAB', fun _ _ p ↦ p.elim0⟩
    | succ i ih =>
      obtain ⟨a, S, Ai, Bi, ha_mem, ha_indep, hS_sub, hS_card, haS_adj,
        hAi_sub, hAi_nonadj, hAi_card, hBi_sub, hBi_nonadj, hAiBi, hAi_nh⟩ :=
        ih (Nat.le_of_succ_le hi)
      have hexp : s - i = (s - (i + 1)) + 1 := by omega
      have hpow_ge1 : 1 ≤ (2 * t) ^ (s - (i + 1)) := Nat.one_le_pow _ _ (by omega)
      have hpow_i_ge1 : 1 ≤ (2 * t) ^ (s - i) := Nat.one_le_pow _ _ (by omega)
      have hcoeff_sub : 14 * (i + 1) * s * t ≤ 14 * s ^ 2 * t := by
        calc 14 * (i + 1) * s * t = (i + 1) * (14 * s * t) := by ring
          _ ≤ s * (14 * s * t) := Nat.mul_le_mul_right _ hi
          _ = 14 * s ^ 2 * t := by ring
      have h14_add : 14 * i * s * t + 14 * s * t = 14 * (i + 1) * s * t := by ring
      have hci_ge : 14 * s * t + 2 * t ^ 2 + 2 ≤
          14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t := by omega
      have hAi_ge : 14 * s * t + 2 * t ^ 2 + 2 ≤ Ai.card := by
        calc 14 * s * t + 2 * t ^ 2 + 2
            ≤ (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) * 1 := by omega
          _ ≤ (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) * (2 * t) ^ (s - i) :=
              Nat.mul_le_mul_left _ hpow_i_ge1
          _ ≤ Ai.card := hAi_card
      have hheavy_Ai : (heavy G t Ai Ai).card ≤ 6 * (t - 1) :=
        card_heavy_le ht htau (by omega)
      have h6t_le : 6 * t ≤ 6 * s * t := by
        calc 6 * t = 1 * (6 * t) := (one_mul _).symm
          _ ≤ s * (6 * t) := Nat.mul_le_mul_right _ (by omega)
          _ = 6 * s * t := by ring
      have h12_le : 6 * s * t + 6 * s * t ≤ 14 * s * t := by
        have h1 : 6 * s * t + 6 * s * t = 12 * (s * t) := by ring
        have h2 : 14 * s * t = 14 * (s * t) := by ring
        omega
      let Ai' : Finset V := Ai \ heavy G t Ai Ai
      have hAi'_nonempty : Ai'.Nonempty := by
        rw [← Finset.card_pos]
        have hle : Ai.card - (heavy G t Ai Ai).card ≤ Ai'.card :=
          Finset.le_card_sdiff (heavy G t Ai Ai) Ai
        omega
      obtain ⟨a_new, ha_new', ha_new_min⟩ :=
        Finset.exists_min_image Ai' (fun x ↦ (Bi.filter (G.Adj x)).card) hAi'_nonempty
      have ha_new_Ai : a_new ∈ Ai := (Finset.mem_sdiff.mp ha_new').1
      have ha_new_nh : a_new ∉ heavy G t Ai Ai := (Finset.mem_sdiff.mp ha_new').2
      let S_new : Finset V := Bi.filter (G.Adj a_new)
      let S'_old : Fin i → Finset V := fun p ↦ (S p).filter (fun y ↦ ¬ G.Adj a_new y)
      let B_next : Finset V := Bi \ S_new
      have hS_new_card : M₀ * (2 * t) ^ (s - i) ≤ S_new.card := hAiBi a_new ha_new_Ai
      have hS_new_ge : 2 * t ^ 2 ≤ S_new.card := by
        calc 2 * t ^ 2 ≤ M₀ * 1 := by omega
          _ ≤ M₀ * (2 * t) ^ (s - i) := Nat.mul_le_mul_left M₀ hpow_i_ge1
          _ ≤ S_new.card := hS_new_card
      have hS'_old_card : ∀ p : Fin i, M₀ * (2 * t) ^ (s - (i + 1)) ≤ (S'_old p).card := by
        intro p
        have hnh := hAi_nh a_new ha_new_Ai p
        have hpart := Finset.card_filter_add_card_filter_not (s := S p) (p := G.Adj a_new)
        have hdiv : (S p).card / (2 * t) ≤ (S'_old p).card := by
          dsimp only [S'_old]
          omega
        have hmul : M₀ * (2 * t) ^ (s - (i + 1)) * (2 * t) ≤ (S p).card := by
          calc M₀ * (2 * t) ^ (s - (i + 1)) * (2 * t)
              = M₀ * ((2 * t) ^ (s - (i + 1)) * (2 * t)) := by ring
            _ = M₀ * (2 * t) ^ ((s - (i + 1)) + 1) := by rw [← pow_succ]
            _ = M₀ * (2 * t) ^ (s - i) := by rw [← hexp]
            _ ≤ (S p).card := hS_card p
        exact ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr hmul).trans hdiv
      let A_mid : Finset V := Ai'.filter (fun x ↦ x ≠ a_new ∧ ¬ G.Adj a_new x)
      let Bad : Finset V :=
        heavy G t A_mid S_new ∪ Finset.univ.biUnion (fun p : Fin i ↦ heavy G t A_mid (S'_old p))
      let A_next : Finset V := A_mid \ Bad
      have hBad_card : Bad.card ≤ 6 * s * t := by
        have h1 : (heavy G t A_mid S_new).card ≤ 6 * t :=
          (card_heavy_le ht htau hS_new_ge).trans (by omega)
        have h2 : (Finset.univ.biUnion (fun p : Fin i ↦ heavy G t A_mid (S'_old p))).card ≤
            i * (6 * t) := by
          calc (Finset.univ.biUnion (fun p : Fin i ↦ heavy G t A_mid (S'_old p))).card
              ≤ ∑ p : Fin i, (heavy G t A_mid (S'_old p)).card := Finset.card_biUnion_le
            _ ≤ ∑ _p : Fin i, (6 * t) := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                have hge : 2 * t ^ 2 ≤ (S'_old p).card := by
                  calc 2 * t ^ 2 ≤ M₀ * 1 := by omega
                    _ ≤ M₀ * (2 * t) ^ (s - (i + 1)) := Nat.mul_le_mul_left M₀ hpow_ge1
                    _ ≤ (S'_old p).card := hS'_old_card p
                exact (card_heavy_le ht htau hge).trans (by omega)
            _ = i * (6 * t) := by simp
        calc Bad.card
            ≤ (heavy G t A_mid S_new).card +
                (Finset.univ.biUnion (fun p : Fin i ↦ heavy G t A_mid (S'_old p))).card :=
              Finset.card_union_le _ _
          _ ≤ 6 * t + i * (6 * t) := Nat.add_le_add h1 h2
          _ = (i + 1) * (6 * t) := by ring
          _ ≤ s * (6 * t) := Nat.mul_le_mul_right _ hi
          _ = 6 * s * t := by ring
      have hA_next_card :
          (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * (i + 1) * s * t) * (2 * t) ^ (s - (i + 1)) ≤
            A_next.card := by
        have hnh_lt : (Ai.filter (G.Adj a_new)).card < Ai.card - Ai.card / (2 * t) := by
          rw [mem_heavy, ncard_adj_eq_card_filter] at ha_new_nh
          push Not at ha_new_nh
          exact ha_new_nh ha_new_Ai
        have hnonadj_ge : Ai.card / (2 * t) ≤
            (Ai.filter (fun x ↦ x ≠ a_new ∧ ¬ G.Adj a_new x)).card :=
          card_filter_ne_and_not_adj_ge_div hnh_lt
        have hsub_mid : (Ai.filter (fun x ↦ x ≠ a_new ∧ ¬ G.Adj a_new x)) \
            heavy G t Ai Ai ⊆ A_mid := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_filter, A_mid, Ai'] at hx ⊢
          exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
        have hAmid_ge : Ai.card / (2 * t) - (heavy G t Ai Ai).card ≤ A_mid.card := by
          have h1 := Finset.le_card_sdiff (heavy G t Ai Ai)
            (Ai.filter (fun x ↦ x ≠ a_new ∧ ¬ G.Adj a_new x))
          have h2 := Finset.card_le_card hsub_mid
          omega
        have hAnext_ge : Ai.card / (2 * t) - (heavy G t Ai Ai).card - Bad.card ≤ A_next.card := by
          have h1 : A_mid.card - Bad.card ≤ A_next.card := Finset.le_card_sdiff Bad A_mid
          omega
        have hdiv_ge : (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) *
            (2 * t) ^ (s - (i + 1)) ≤ Ai.card / (2 * t) := by
          refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr ?_
          calc (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) *
                (2 * t) ^ (s - (i + 1)) * (2 * t)
              = (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) *
                  ((2 * t) ^ (s - (i + 1)) * (2 * t)) := by ring
            _ = (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) *
                  (2 * t) ^ ((s - (i + 1)) + 1) := by rw [← pow_succ]
            _ = (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t) *
                  (2 * t) ^ (s - i) := by rw [← hexp]
            _ ≤ Ai.card := hAi_card
        have hsplit : (14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * (i + 1) * s * t) + 14 * s * t =
            14 * s ^ 2 * t + 2 * t ^ 2 + 2 - 14 * i * s * t := by omega
        have hloss : (heavy G t Ai Ai).card + Bad.card ≤ 14 * s * t := by omega
        have h14pow : 14 * s * t ≤ 14 * s * t * (2 * t) ^ (s - (i + 1)) :=
          Nat.le_mul_of_pos_right _ (by omega)
        rw [← hsplit, add_mul] at hdiv_ge
        omega
      let a' : Fin (i + 1) → V := Fin.snoc a a_new
      let S' : Fin (i + 1) → Finset V := Fin.snoc S'_old S_new
      refine ⟨a', S', A_next, B_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA_next_card, ?_, ?_, ?_, ?_⟩
      · intro p
        refine Fin.lastCases ?_ (fun p ↦ ?_) p
        · simpa [a'] using hAi_sub ha_new_Ai
        · simpa [a'] using ha_mem p
      · intro p q
        refine Fin.lastCases ?_ (fun p ↦ ?_) p <;> refine Fin.lastCases ?_ (fun q ↦ ?_) q
        · simp [a']
        · simpa [a', SimpleGraph.adj_comm] using hAi_nonadj a_new ha_new_Ai q
        · simpa [a'] using hAi_nonadj a_new ha_new_Ai p
        · simpa [a'] using ha_indep p q
      · intro p
        refine Fin.lastCases ?_ (fun p ↦ ?_) p
        · simpa [S', S_new] using (Finset.filter_subset _ Bi).trans hBi_sub
        · simpa [S', S'_old] using (Finset.filter_subset _ (S p)).trans (hS_sub p)
      · intro p
        refine Fin.lastCases ?_ (fun p ↦ ?_) p
        · simp only [S', Fin.snoc_last]
          have hle : (2 * t) ^ (s - (i + 1)) ≤ (2 * t) ^ (s - i) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact (Nat.mul_le_mul_left M₀ hle).trans hS_new_card
        · simpa [S'] using hS'_old_card p
      · intro p q
        refine Fin.lastCases ?_ (fun p ↦ ?_) p <;> refine Fin.lastCases ?_ (fun q ↦ ?_) q
        · intro b hb
          simp only [a', S', Fin.snoc_last, iff_true] at hb ⊢
          exact (Finset.mem_filter.mp hb).2
        · intro b hb
          simp only [a', S', Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last q).ne',
            iff_false] at hb ⊢
          exact (Finset.mem_filter.mp hb).2
        · intro b hb
          simp only [a', S', Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last p).ne,
            iff_false] at hb ⊢
          exact hBi_nonadj b (Finset.mem_filter.mp hb).1 p
        · intro b hb
          simp only [a', S', Fin.snoc_castSucc, Fin.castSucc_inj] at hb ⊢
          exact haS_adj p q b (Finset.mem_filter.mp hb).1
      · intro x hx
        exact hAi_sub (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).1
      · intro x hx p
        have hxMid : x ∈ A_mid := (Finset.mem_sdiff.mp hx).1
        have hxAi : x ∈ Ai := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxMid).1).1
        refine Fin.lastCases ?_ (fun p ↦ ?_) p
        · simp only [a', Fin.snoc_last]
          exact (Finset.mem_filter.mp hxMid).2.2
        · simpa [a'] using hAi_nonadj x hxAi p
      · exact Finset.sdiff_subset.trans hBi_sub
      · intro y hy p
        have hyBi : y ∈ Bi := (Finset.mem_sdiff.mp hy).1
        have hyNotS : y ∉ S_new := (Finset.mem_sdiff.mp hy).2
        refine Fin.lastCases ?_ (fun p ↦ ?_) p
        · simp only [a', Fin.snoc_last]
          intro hadj
          exact hyNotS (Finset.mem_filter.mpr ⟨hyBi, hadj⟩)
        · simpa [a'] using hBi_nonadj y hyBi p
      · intro x hx
        have hxMid : x ∈ A_mid := (Finset.mem_sdiff.mp hx).1
        have hxNotBad : x ∉ Bad := (Finset.mem_sdiff.mp hx).2
        have hxAi' : x ∈ Ai' := (Finset.mem_filter.mp hxMid).1
        have hxNotH : x ∉ heavy G t A_mid S_new := fun h ↦
          hxNotBad (Finset.mem_union_left _ h)
        rw [mem_heavy, ncard_adj_eq_card_filter] at hxNotH
        push Not at hxNotH
        have hlt : (S_new.filter (G.Adj x)).card < S_new.card - S_new.card / (2 * t) :=
          hxNotH hxMid
        have hmin : S_new.card ≤ (Bi.filter (G.Adj x)).card := ha_new_min x hxAi'
        have hcov : Bi.filter (G.Adj x) ⊆ B_next.filter (G.Adj x) ∪ S_new.filter (G.Adj x) := by
          intro y hy
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, B_next] at hy ⊢
          by_cases hyS : y ∈ S_new
          · exact Or.inr ⟨hyS, hy.2⟩
          · exact Or.inl ⟨⟨hy.1, hyS⟩, hy.2⟩
        have hsum : (Bi.filter (G.Adj x)).card ≤
            (B_next.filter (G.Adj x)).card + (S_new.filter (G.Adj x)).card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hdiv : S_new.card / (2 * t) ≤ (B_next.filter (G.Adj x)).card := by omega
        have hmul : M₀ * (2 * t) ^ (s - (i + 1)) * (2 * t) ≤ S_new.card := by
          calc M₀ * (2 * t) ^ (s - (i + 1)) * (2 * t)
              = M₀ * ((2 * t) ^ (s - (i + 1)) * (2 * t)) := by ring
            _ = M₀ * (2 * t) ^ ((s - (i + 1)) + 1) := by rw [← pow_succ]
            _ = M₀ * (2 * t) ^ (s - i) := by rw [← hexp]
            _ ≤ S_new.card := hS_new_card
        exact ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr hmul).trans hdiv
      · intro x hx p
        have hxMid : x ∈ A_mid := (Finset.mem_sdiff.mp hx).1
        have hxNotBad : x ∉ Bad := (Finset.mem_sdiff.mp hx).2
        refine Fin.lastCases ?_ (fun p ↦ ?_) p
        · simp only [S', Fin.snoc_last]
          have hnot : x ∉ heavy G t A_mid S_new := fun h ↦
            hxNotBad (Finset.mem_union_left _ h)
          rw [mem_heavy, ncard_adj_eq_card_filter] at hnot
          push Not at hnot
          exact hnot hxMid
        · simp only [S', Fin.snoc_castSucc]
          have hnot : x ∉ heavy G t A_mid (S'_old p) := fun h ↦
            hxNotBad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, h⟩))
          rw [mem_heavy, ncard_adj_eq_card_filter] at hnot
          push Not at hnot
          exact hnot hxMid
  obtain ⟨a, S, _, _, ha_mem, ha_indep, hS_sub, hS_card, haS_adj, _, _, _, _, _, _, _⟩ :=
    hstep s le_rfl
  have hS_M₀ : ∀ q : Fin s, (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) ≤ (S q).card := by
    intro q
    simpa [M₀] using hS_card q
  obtain ⟨b, hb_mem, hb_inj, hb_indep⟩ := exists_indepSet_across_parts ht htau hS_M₀
  exact radiusTwoTree_isIndContained_of_witness hs r a b
    (fun i ↦ hA_adj _ (ha_mem i))
    (fun i j _ ↦ ha_indep i j)
    (fun i k ↦ hB_nonadj _ (hS_sub i (hb_mem i k)))
    (fun i j k ↦ haS_adj i j _ (hb_mem j k))
    hb_inj hb_indep

end RadiusTwoTreeExtraction

/-! ### 5. Subgraph Degeneracy and  -/

section Poly1Better

/-- **Polynomial subgraph degeneracy for $H_s$-free, $K_{t, t}$-free graphs**: if `2 ≤ s`,
`2 ≤ t`, `G` is induced-$H_s$-free, and `completeEquipartiteNum G 2 < t`, then `G` is
subgraph-degenerate with degeneracy bounded by
`(14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s +`
`t * ((6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s) + 2 * t`. -/
theorem isSubgraphDegenerate_of_radiusTwoTree_free_of_tau2_lt
    {V : Type*} [Finite V] {G : SimpleGraph V} {s t : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (htau : completeEquipartiteNum G 2 < t) :
    G.IsSubgraphDegenerate
      ((14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s +
        t * ((6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s) + 2 * t) := by
  classical
  set P := (14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s
  set Q := (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s
  set D := P + t * Q + 2 * t
  rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  intro S hSne
  let W := (S : Set V)
  let G' : SimpleGraph W := G.induce W
  have hWne : (Finset.univ : Finset W).Nonempty := by
    obtain ⟨v, hv⟩ := hSne
    exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset W)
      (fun v ↦ (Finset.univ.filter (G'.Adj v)).card) hWne
  have hdeg_eq : ∀ v : W, G'.degree v = (Finset.univ.filter (G'.Adj v)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  set δ := (Finset.univ.filter (G'.Adj r)).card
  by_cases hδ : δ ≤ D
  · exact ⟨r, by rw [hdeg_eq r]; exact hδ⟩
  · exfalso
    have hD_le : D ≤ δ := by omega
    have hG' : G'.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s) := hG.induce W
    have htau' : completeEquipartiteNum G' 2 < t :=
      lt_of_le_of_lt (completeEquipartiteNum_induce_le G W 2) htau
    let N_r : Finset W := Finset.univ.filter (G'.Adj r)
    let B : Finset W := Finset.univ.filter (fun v ↦ v ≠ r ∧ ¬ G'.Adj r v)
    let A : Finset W := N_r.filter (fun a ↦ Q ≤ (B.filter (G'.Adj a)).card)
    have hA_lt : A.card < P := by
      by_contra hge
      push Not at hge
      have htree := radiusTwoTree_of_many_external_neighbors (G := G') (B := B) hs ht htau' r
        (fun a ha ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
        (fun b hb ↦ (Finset.mem_filter.mp hb).2.2)
        hge
        (fun a ha ↦ by
          rw [ncard_adj_eq_card_filter]
          exact (Finset.mem_filter.mp ha).2)
      exact hG' htree
    have hNr_diff : t ≤ (N_r \ A).card := by
      have hsub : A ⊆ N_r := Finset.filter_subset _ N_r
      have hcard : (N_r \ A).card = N_r.card - A.card := Finset.card_sdiff_of_subset hsub
      change (N_r \ A).card = δ - A.card at hcard
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hNr_diff
    have hnonadj_le : ∀ u ∈ T, (N_r.filter (fun v ↦ ¬ G'.Adj u v)).card ≤ Q := by
      intro u hu
      have hu_diff : u ∈ N_r \ A := hTsub hu
      have hu_Nr : u ∈ N_r := (Finset.mem_sdiff.mp hu_diff).1
      have hu_notA : u ∉ A := (Finset.mem_sdiff.mp hu_diff).2
      have hBu_lt : (B.filter (G'.Adj u)).card < Q := by
        by_contra hge
        push Not at hge
        exact hu_notA (Finset.mem_filter.mpr ⟨hu_Nr, hge⟩)
      have hcov : Finset.univ.filter (G'.Adj u) ⊆
          (N_r.filter (G'.Adj u)) ∪ (B.filter (G'.Adj u)) ∪ {r} := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, N_r, B] at hv ⊢
        by_cases hvr : v = r
        · exact Or.inr hvr
        · by_cases hrv : G'.Adj r v
          · exact Or.inl (Or.inl ⟨hrv, hv⟩)
          · exact Or.inl (Or.inr ⟨⟨hvr, hrv⟩, hv⟩)
      have hdeg_le : δ ≤ (N_r.filter (G'.Adj u)).card + (B.filter (G'.Adj u)).card + 1 := by
        calc δ ≤ (Finset.univ.filter (G'.Adj u)).card := hr_min u (Finset.mem_univ u)
          _ ≤ ((N_r.filter (G'.Adj u)) ∪ (B.filter (G'.Adj u)) ∪ {r}).card :=
              Finset.card_le_card hcov
          _ ≤ ((N_r.filter (G'.Adj u)) ∪ (B.filter (G'.Adj u))).card + ({r} : Finset W).card :=
              Finset.card_union_le _ _
          _ ≤ (N_r.filter (G'.Adj u)).card + (B.filter (G'.Adj u)).card + 1 := by
              rw [Finset.card_singleton]
              exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
      have hpart := Finset.card_filter_add_card_filter_not (s := N_r) (p := G'.Adj u)
      change (N_r.filter (G'.Adj u)).card + (N_r.filter (fun v ↦ ¬ G'.Adj u v)).card = δ at hpart
      omega
    let U : Finset W := N_r.filter (fun v ↦ ∀ u ∈ T, G'.Adj u v)
    have hU_ge : t ≤ U.card := by
      have hdiff_sub : N_r \ U ⊆ T.biUnion (fun u ↦ N_r.filter (fun v ↦ ¬ G'.Adj u v)) := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_filter, U] at hv
        have hnot : ¬ ∀ u ∈ T, G'.Adj u v := fun hall ↦ hv.2 ⟨hv.1, hall⟩
        push Not at hnot
        obtain ⟨u, huT, hna⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨u, huT, Finset.mem_filter.mpr ⟨hv.1, hna⟩⟩
      have hdiff_le : (N_r \ U).card ≤ t * Q := by
        calc (N_r \ U).card
            ≤ (T.biUnion (fun u ↦ N_r.filter (fun v ↦ ¬ G'.Adj u v))).card :=
              Finset.card_le_card hdiff_sub
          _ ≤ ∑ u ∈ T, (N_r.filter (fun v ↦ ¬ G'.Adj u v)).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ T, Q := Finset.sum_le_sum hnonadj_le
          _ = t * Q := by rw [Finset.sum_const, smul_eq_mul, hTcard]
      have hU_eq : (N_r \ U).card = N_r.card - U.card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ N_r)
      have hU_le : U.card ≤ N_r.card := Finset.card_le_card (Finset.filter_subset _ N_r)
      change (N_r \ U).card = δ - U.card at hU_eq
      change U.card ≤ δ at hU_le
      omega
    obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hU_ge
    have hTU' : ∀ u ∈ T, ∀ v ∈ U', G'.Adj u v := fun u hu v hv ↦
      (Finset.mem_filter.mp (hU'sub hv)).2 u hu
    have hKtt := completeEquipartiteGraph_two_isContained_of_complete hTcard hU'card hTU'
    exact (completeEquipartiteNum_lt_iff (by omega : 1 ≤ 2)).mp htau' hKtt

private lemma degeneracy_bound_le_poly1better {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s +
      t * ((6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s) + 2 * t + 1 ≤
    (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) := by
  set N := s ^ 2 + s + 1 with hN_def
  set B := s * N * t with hB_def
  have hN_ge : 7 ≤ N := by nlinarith
  have hB_ge : 28 ≤ B := by
    calc 28 = 2 * 7 * 2 := by norm_num
      _ ≤ s * N * t := Nat.mul_le_mul (Nat.mul_le_mul hs hN_ge) ht
  have h2t_le : 2 * t ≤ B := by
    calc 2 * t = 2 * 1 * t := by ring
      _ ≤ s * N * t := Nat.mul_le_mul_right t (Nat.mul_le_mul hs (by omega))
  have ht_le : t ≤ B := by omega
  have hcoeff1 : 14 * s ^ 2 * t + 2 * t ^ 2 + 2 ≤ B ^ 2 := by
    have h1 : 14 * s ^ 2 * t ≤ 7 * B := by
      have hsN : s ^ 2 ≤ N := by omega
      calc 14 * s ^ 2 * t = 7 * (2 * s ^ 2 * t) := by ring
        _ ≤ 7 * (s * N * t) :=
            Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right t (Nat.mul_le_mul hs hsN))
    have h2 : 2 * (7 * B + 2) ≤ B ^ 2 := by nlinarith
    have h3 : 2 * (2 * t ^ 2) ≤ B ^ 2 := by nlinarith
    omega
  have hcoeff2 : 6 * s * t + 2 * t ^ 2 + 2 ≤ B ^ 2 := by
    have hst : 6 * s * t ≤ 14 * s ^ 2 * t := by
      calc 6 * s * t ≤ 14 * s * t :=
            Nat.mul_le_mul_right t (Nat.mul_le_mul_right s (by omega))
        _ = 14 * (s * 1) * t := by ring
        _ ≤ 14 * (s * s) * t :=
            Nat.mul_le_mul_right t (Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left s (by omega)))
        _ = 14 * s ^ 2 * t := by ring
    omega
  have hM₀_le : (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) ≤ B ^ (s ^ 2 + 2) := by
    calc (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2)
        ≤ B ^ 2 * B ^ (s ^ 2) := Nat.mul_le_mul hcoeff2 (Nat.pow_le_pow_left h2t_le _)
      _ = B ^ (s ^ 2 + 2) := by rw [← pow_add, add_comm]
  have hQ_le : (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s ≤ B ^ (N + 1) := by
    calc (6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s
        ≤ B ^ (s ^ 2 + 2) * B ^ s := Nat.mul_le_mul hM₀_le (Nat.pow_le_pow_left h2t_le s)
      _ = B ^ (s ^ 2 + 2 + s) := (pow_add B _ _).symm
      _ = B ^ (N + 1) := by congr 1; omega
  have htQ_le : t * ((6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s) ≤
      B ^ (N + 2) := by
    calc t * ((6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s)
        ≤ B * B ^ (N + 1) := Nat.mul_le_mul ht_le hQ_le
      _ = B ^ (N + 2) := by rw [← pow_succ']
  have hP_le : (14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s ≤ B ^ (N + 2) := by
    calc (14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s
        ≤ B ^ 2 * B ^ s := Nat.mul_le_mul hcoeff1 (Nat.pow_le_pow_left h2t_le s)
      _ = B ^ (s + 2) := by rw [← pow_add, add_comm]
      _ ≤ B ^ (N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2t_pow : 2 * t ≤ B ^ (N + 2) := by
    calc 2 * t ≤ B := h2t_le
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ (N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_pow : 1 ≤ B ^ (N + 2) := Nat.one_le_pow _ _ (by omega)
  calc (14 * s ^ 2 * t + 2 * t ^ 2 + 2) * (2 * t) ^ s +
        t * ((6 * s * t + 2 * t ^ 2 + 2) * (2 * t) ^ (s ^ 2) * (2 * t) ^ s) + 2 * t + 1
      ≤ B ^ (N + 2) + B ^ (N + 2) + B ^ (N + 2) + B ^ (N + 2) := by omega
    _ = 4 * B ^ (N + 2) := by ring
    _ ≤ B * B ^ (N + 2) := Nat.mul_le_mul_right _ (by omega)
    _ = B ^ (N + 3) := (pow_succ' B (N + 2)).symm
    _ ≤ B ^ (120 * N) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Colorability form of **: if `2 ≤ s`, `G` is a finite induced-$H_s$-free
graph, and `completeEquipartiteNum G 2 < t`, then `G` is
`((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)))`-colorable. -/
theorem colorable_poly1better {V : Type*} [Finite V] {G : SimpleGraph V} {s t : ℕ}
    (hs : 2 ≤ s) (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G 2 < t) :
    G.Colorable ((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1))) := by
  by_cases ht2 : 2 ≤ t
  · have hdeg := isSubgraphDegenerate_of_radiusTwoTree_free_of_tau2_lt hs ht2 hG ht
    exact hdeg.colorable_of_finite.mono (degeneracy_bound_le_poly1better hs ht2)
  · have ht1 : t = 1 := by omega
    subst ht1
    have hnoedge : ∀ u v : V, ¬ G.Adj u v := by
      intro u v hadj
      have hK21 := completeEquipartiteGraph_two_isContained_of_complete
        (S := {u}) (T := {v}) (Finset.card_singleton u) (Finset.card_singleton v)
        (fun x hx y hy ↦ by
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
          exact hadj)
      exact (completeEquipartiteNum_lt_iff (by omega : 1 ≤ 2)).mp ht hK21
    have hcol1 : G.Colorable 1 :=
      ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 1)) fun {u v} hadj _ ↦ hnoedge u v hadj⟩
    have hpos : 1 ≤ (s * (s ^ 2 + s + 1) * 1) ^ (120 * (s ^ 2 + s + 1)) :=
      Nat.one_le_pow _ _ (by nlinarith)
    exact hcol1.mono hpos

/-- **Chromatic-number bound**: if `2 ≤ s`, `G` is a finite
induced-$H_s$-free graph, and `completeEquipartiteNum G 2 < t`, then
`G.chromaticNumber ≤ (s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1))`. -/
theorem poly1better {V : Type*} [Finite V] {G : SimpleGraph V} {s t : ℕ}
    (hs : 2 ≤ s) (hG : G.IsInducedSubgraphFree (SimpleGraph.radiusTwoTree s s))
    (ht : completeEquipartiteNum G 2 < t) :
    G.chromaticNumber ≤ (((s * (s ^ 2 + s + 1) * t) ^ (120 * (s ^ 2 + s + 1)) : ℕ) : ℕ∞) :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_poly1better hs hG ht)

end Poly1Better

end Papers.arxiv_2202_05557
