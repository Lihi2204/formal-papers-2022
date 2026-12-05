module

/- Source paper attribution (adapted work):
Adapted from "On the Shannon capacity of sums and products of graphs" by Alexander Schrijver,
arXiv:2204.06853 (https://arxiv.org/abs/2204.06853).
Copyright © 2022 Alexander Schrijver.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Alexander Schrijver has not endorsed or reviewed this adapted work. -/

public import Papers.arxiv_2204_06853.ShannonInequality
public import Papers.arxiv_2204_06853.SchlafliWitness

/-!
# Equivalence of Strict Product and Sum Inequalities for Shannon Capacity

This module formalizes Schrijver's elementary proof that strict supermultiplicativity of Shannon
capacity under strong graph products is equivalent to strict superadditivity under disjoint graph
sums (`main.tex`, Section 3), together with concrete equality and
strict-inequality witnesses on `cycleGraph 5` and Haemers's Schläfli graph:

1. **Cross-power strong-product upper bound**: Under `(G ⊠ H).shannonCapacity ≤
   G.shannonCapacity * H.shannonCapacity`, multiplying `(G.strongPow i ⊠ H.strongPow j)` by
   `(G.strongPow j ⊠ H.strongPow i)` yields `(G ⊠ H).strongPow (i + j)` up to isomorphism and
   establishes `(G.strongPow i ⊠ H.strongPow j).shannonCapacity ≤ G.shannonCapacity ^ i *
   H.shannonCapacity ^ j` for all `i j : ℕ` (including empty-graph and zero-exponent cases).
2. **Binomial independence bound and sum upper bound**: Combining `indepNum_sum_strongPow` with the
   cross-power bound gives `(((G ⊕g H).strongPow n).indepNum : ℝ) ≤ (G.shannonCapacity +
   H.shannonCapacity) ^ n`, and taking `1 / n`-th roots as `n → ∞` via Fekete's limit theorem
   gives `(G ⊕g H).shannonCapacity ≤ G.shannonCapacity + H.shannonCapacity`.
3. **Product-versus-sum equivalence and concrete witnesses**: Combining the forward implication
   from `Papers.arxiv_2204_06853.ShannonInequality` with contraposition yields both the strict
   equivalence `Θ(G) * Θ(H) < Θ(G ⊠ H) ↔ Θ(G) + Θ(H) < Θ(G ⊕g H)` and the equality equivalence
   `Θ(G ⊠ H) = Θ(G) * Θ(H) ↔ Θ(G ⊕g H) = Θ(G) + Θ(H)`, illustrated by equality on
   `(cycleGraph 5, cycleGraph 5)` and strict inequality on Haemers's Schläfli pair
   `(schlafliGraph, schlafliGraphᶜ)`.

## Main declarations

* `Papers.arxiv_2204_06853.shannonCapacity_strongPow_mul_strongPow_le`: cross-power upper bound
  `(G.strongPow i ⊠ H.strongPow j).shannonCapacity ≤ G.shannonCapacity ^ i * H.shannonCapacity ^ j`
  assuming `(G ⊠ H).shannonCapacity ≤ G.shannonCapacity * H.shannonCapacity`.
* `Papers.arxiv_2204_06853.indepNum_sum_strongPow_le_add_pow`: binomial upper bound
  `(((G ⊕g H).strongPow n).indepNum : ℝ) ≤ (G.shannonCapacity + H.shannonCapacity) ^ n`.
* `Papers.arxiv_2204_06853.shannonCapacity_add_le_of_strongProd_le`: sum upper bound
  `(G ⊕g H).shannonCapacity ≤ G.shannonCapacity + H.shannonCapacity` from strong-product
  submultiplicativity.
* `Papers.arxiv_2204_06853.shannonCapacity_strongProd_gt_iff_add_gt`: equivalence of strict
  supermultiplicativity and strict superadditivity for Shannon capacity.
* `Papers.arxiv_2204_06853.shannonCapacity_strongProd_eq_iff_add_eq`: equivalence of
  strong-product multiplicativity and disjoint-sum additivity for Shannon capacity.
* `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five_strongProd_eq`,
  `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five_add_eq`, and
  `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five_add`: concrete equality witnesses on
  `(cycleGraph 5, cycleGraph 5)` giving `(cycleGraph 5 ⊕g cycleGraph 5).shannonCapacity =
  2 * Real.sqrt 5`.
* `Papers.arxiv_2204_06853.shannonCapacity_schlafliGraph_add_gt` and
  `Papers.arxiv_2204_06853.exists_shannonCapacity_strongProd_gt_and_add_gt`: unconditional strict
  superadditivity witness on Haemers's Schläfli pair `(schlafliGraph, schlafliGraphᶜ)`.

## Source correspondence

Corresponds to `main.tex` (Section 1, line 169, and Section 3):
* Cross-power inequality $\Theta(G^i H^j) \leq \Theta(G)^i \Theta(H)^j$:
  `Papers.arxiv_2204_06853.shannonCapacity_strongPow_mul_strongPow_le`.
* Binomial independence bound and limit `(G ⊕g H).shannonCapacity ≤ G.shannonCapacity +
  H.shannonCapacity`: `Papers.arxiv_2204_06853.indepNum_sum_strongPow_le_add_pow`,
  `Papers.arxiv_2204_06853.shannonCapacity_add_le_of_strongProd_le`.
* Strict product-versus-sum equivalence (and equality form):
  `Papers.arxiv_2204_06853.shannonCapacity_strongProd_gt_iff_add_gt`,
  `Papers.arxiv_2204_06853.shannonCapacity_strongProd_eq_iff_add_eq`.
* Concrete $5$-cycle witness:
  `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five_strongProd_eq`,
  `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five_add_eq`,
  `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five_add`.
* Concrete Schläfli graph strict-sum witness (`main.tex`, line 169):
  `Papers.arxiv_2204_06853.shannonCapacity_schlafliGraph_add_gt`,
  `Papers.arxiv_2204_06853.exists_shannonCapacity_strongProd_gt_and_add_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06853

open SimpleGraph

/-! ### 1. Cross-Power and Binomial Upper Bounds -/

section ProductToSumConverse

private def strongProdStrongPowSwapIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (i j : ℕ) :
    (G.strongPow i ⊠ H.strongPow j) ⊠ (G.strongPow j ⊠ H.strongPow i) ≃g
      (G ⊠ H).strongPow (i + j) :=
  ((Iso.strongProdAssoc.trans
      (Iso.strongProdCongr Iso.refl
        (Iso.strongProdAssoc.symm.trans
          ((Iso.strongProdCongr Iso.strongProdComm Iso.refl).trans Iso.strongProdAssoc)))).trans
    Iso.strongProdAssoc.symm).trans
    (((Iso.strongProdCongr Iso.refl Iso.strongProdComm).trans
      (Iso.strongProdCongr (Iso.strongPowAdd G i j).symm (Iso.strongPowAdd H i j).symm)).trans
      (Iso.strongProdStrongPow G H (i + j)).symm)

/-- Under strong-product submultiplicativity `(G ⊠ H).shannonCapacity ≤ G.shannonCapacity *
H.shannonCapacity`, the Shannon capacity of every mixed strong power `G.strongPow i ⊠
H.strongPow j` is bounded above by `G.shannonCapacity ^ i * H.shannonCapacity ^ j`. -/
theorem shannonCapacity_strongPow_mul_strongPow_le {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hprod : (G ⊠ H).shannonCapacity ≤ G.shannonCapacity * H.shannonCapacity) (i j : ℕ) :
    (G.strongPow i ⊠ H.strongPow j).shannonCapacity ≤
      G.shannonCapacity ^ i * H.shannonCapacity ^ j := by
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · have hG_pos : 0 < G.shannonCapacity := zero_lt_one.trans_le G.one_le_shannonCapacity
      have hH_pos : 0 < H.shannonCapacity := zero_lt_one.trans_le H.one_le_shannonCapacity
      have hden_pos : 0 < G.shannonCapacity ^ j * H.shannonCapacity ^ i := by positivity
      have hmul :
          (G.strongPow i ⊠ H.strongPow j).shannonCapacity *
              (G.shannonCapacity ^ j * H.shannonCapacity ^ i) ≤
            (G.shannonCapacity ^ i * H.shannonCapacity ^ j) *
              (G.shannonCapacity ^ j * H.shannonCapacity ^ i) := by
        calc (G.strongPow i ⊠ H.strongPow j).shannonCapacity *
                (G.shannonCapacity ^ j * H.shannonCapacity ^ i)
          _ = (G.strongPow i ⊠ H.strongPow j).shannonCapacity *
                ((G.strongPow j).shannonCapacity * (H.strongPow i).shannonCapacity) := by
            rw [G.shannonCapacity_strongPow j, H.shannonCapacity_strongPow i]
          _ ≤ (G.strongPow i ⊠ H.strongPow j).shannonCapacity *
                (G.strongPow j ⊠ H.strongPow i).shannonCapacity :=
            mul_le_mul_of_nonneg_left
              ((G.strongPow j).shannonCapacity_mul_le_strongProd (H.strongPow i))
              (G.strongPow i ⊠ H.strongPow j).shannonCapacity_nonneg
          _ ≤ ((G.strongPow i ⊠ H.strongPow j) ⊠
                (G.strongPow j ⊠ H.strongPow i)).shannonCapacity :=
            (G.strongPow i ⊠ H.strongPow j).shannonCapacity_mul_le_strongProd _
          _ = ((G ⊠ H).strongPow (i + j)).shannonCapacity :=
            (strongProdStrongPowSwapIso G H i j).shannonCapacity_eq
          _ = (G ⊠ H).shannonCapacity ^ (i + j) := (G ⊠ H).shannonCapacity_strongPow (i + j)
          _ ≤ (G.shannonCapacity * H.shannonCapacity) ^ (i + j) :=
            pow_le_pow_left₀ (G ⊠ H).shannonCapacity_nonneg hprod (i + j)
          _ = (G.shannonCapacity ^ i * H.shannonCapacity ^ j) *
                (G.shannonCapacity ^ j * H.shannonCapacity ^ i) := by ring
      exact le_of_mul_le_mul_right hmul hden_pos
    · have : IsEmpty W := not_nonempty_iff.mp hW
      rcases j with _ | j
      · have hiso : G.strongPow i ⊠ H.strongPow 0 ≃g G.strongPow i :=
          (Iso.strongProdCongr Iso.refl (Iso.strongPowZero H)).trans
            (Iso.strongProdUnitRight (G.strongPow i))
        rw [hiso.shannonCapacity_eq, G.shannonCapacity_strongPow i, pow_zero, mul_one]
      · have : IsEmpty (Fin (j + 1) → W) := ⟨fun f ↦ IsEmpty.false (f 0)⟩
        rw [shannonCapacity_strongProd_eq_zero_of_isEmpty_right,
          H.shannonCapacity_eq_zero_of_isEmpty, zero_pow (Nat.succ_ne_zero j), mul_zero]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rcases i with _ | i
    · have hiso : G.strongPow 0 ⊠ H.strongPow j ≃g H.strongPow j :=
        (Iso.strongProdCongr (Iso.strongPowZero G) Iso.refl).trans
          (Iso.strongProdUnitLeft (H.strongPow j))
      rw [hiso.shannonCapacity_eq, H.shannonCapacity_strongPow j, pow_zero, one_mul]
    · have : IsEmpty (Fin (i + 1) → V) := ⟨fun f ↦ IsEmpty.false (f 0)⟩
      rw [shannonCapacity_strongProd_eq_zero_of_isEmpty_left, G.shannonCapacity_eq_zero_of_isEmpty,
        zero_pow (Nat.succ_ne_zero i), zero_mul]

/-- Binomial independence upper bound for strong powers of a disjoint sum: assuming
`(G ⊠ H).shannonCapacity ≤ G.shannonCapacity * H.shannonCapacity`,
`(((G ⊕g H).strongPow n).indepNum : ℝ) ≤ (G.shannonCapacity + H.shannonCapacity) ^ n`. -/
theorem indepNum_sum_strongPow_le_add_pow {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hprod : (G ⊠ H).shannonCapacity ≤ G.shannonCapacity * H.shannonCapacity) (n : ℕ) :
    (((G ⊕g H).strongPow n).indepNum : ℝ) ≤ (G.shannonCapacity + H.shannonCapacity) ^ n := by
  rw [indepNum_sum_strongPow G H n, add_pow]
  push_cast
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 : ((G.strongPow k ⊠ H.strongPow (n - k)).indepNum : ℝ) ≤
      (G.strongPow k ⊠ H.strongPow (n - k)).shannonCapacity :=
    (G.strongPow k ⊠ H.strongPow (n - k)).indepNum_le_shannonCapacity
  have h2 : (G.strongPow k ⊠ H.strongPow (n - k)).shannonCapacity ≤
      G.shannonCapacity ^ k * H.shannonCapacity ^ (n - k) :=
    shannonCapacity_strongPow_mul_strongPow_le G H hprod k (n - k)
  calc (n.choose k : ℝ) * ((G.strongPow k ⊠ H.strongPow (n - k)).indepNum : ℝ)
    _ ≤ (n.choose k : ℝ) * (G.shannonCapacity ^ k * H.shannonCapacity ^ (n - k)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
    _ = G.shannonCapacity ^ k * H.shannonCapacity ^ (n - k) * (n.choose k : ℝ) := by ring

/-- Subadditivity of Shannon capacity under disjoint sums from strong-product submultiplicativity:
if `(G ⊠ H).shannonCapacity ≤ G.shannonCapacity * H.shannonCapacity`, then
`(G ⊕g H).shannonCapacity ≤ G.shannonCapacity + H.shannonCapacity`. -/
theorem shannonCapacity_add_le_of_strongProd_le {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hprod : (G ⊠ H).shannonCapacity ≤ G.shannonCapacity * H.shannonCapacity) :
    (G ⊕g H).shannonCapacity ≤ G.shannonCapacity + H.shannonCapacity := by
  refine le_of_tendsto_of_tendsto (G ⊕g H).tendsto_indepNum_strongPow_rpow_shannonCapacity
    tendsto_const_nhds (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have h1 : (((G ⊕g H).strongPow n).indepNum : ℝ) ≤ (G.shannonCapacity + H.shannonCapacity) ^ n :=
    indepNum_sum_strongPow_le_add_pow G H hprod n
  have h2 : (((G ⊕g H).strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ)) ≤
      ((G.shannonCapacity + H.shannonCapacity) ^ n) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
  have hsum_nn : 0 ≤ G.shannonCapacity + H.shannonCapacity :=
    add_nonneg G.shannonCapacity_nonneg H.shannonCapacity_nonneg
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h3 : ((G.shannonCapacity + H.shannonCapacity) ^ n) ^ (1 / (n : ℝ)) =
      G.shannonCapacity + H.shannonCapacity := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn, mul_one_div_cancel hn_ne, Real.rpow_one]
  exact h2.trans_eq h3

end ProductToSumConverse

/-! ### 2. Equivalence Theorem and Concrete Equality and Strict Witnesses -/

section EquivalenceAndWitness

/-- **Equivalence of strict product and sum inequalities for Shannon capacity**: for any finite
simple graphs `G` and `H`, `G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity` if
and only if `G.shannonCapacity + H.shannonCapacity < (G ⊕g H).shannonCapacity`. -/
theorem shannonCapacity_strongProd_gt_iff_add_gt {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity ↔
      G.shannonCapacity + H.shannonCapacity < (G ⊕g H).shannonCapacity := by
  refine ⟨shannonCapacity_add_gt_of_strongProd_gt G H, fun h ↦ ?_⟩
  by_contra! hle
  exact h.not_ge (shannonCapacity_add_le_of_strongProd_le G H hle)

/-- **Equality equivalence for strong products and disjoint sums**: for any finite simple graphs
`G` and `H`, `(G ⊠ H).shannonCapacity = G.shannonCapacity * H.shannonCapacity` if and only if
`(G ⊕g H).shannonCapacity = G.shannonCapacity + H.shannonCapacity`. -/
theorem shannonCapacity_strongProd_eq_iff_add_eq {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).shannonCapacity = G.shannonCapacity * H.shannonCapacity ↔
      (G ⊕g H).shannonCapacity = G.shannonCapacity + H.shannonCapacity := by
  refine ⟨fun h ↦ le_antisymm (shannonCapacity_add_le_of_strongProd_le G H h.le)
    (shannonCapacity_add_ge G H), fun h ↦ ?_⟩
  have hle : (G ⊠ H).shannonCapacity ≤ G.shannonCapacity * H.shannonCapacity := by
    by_contra! hlt
    exact ((shannonCapacity_strongProd_gt_iff_add_gt G H).mp hlt).ne' h
  exact le_antisymm hle (G.shannonCapacity_mul_le_strongProd H)

/-- Concrete equality witness on `cycleGraph 5`: the strong product `cycleGraph 5 ⊠ cycleGraph 5`
satisfies `(cycleGraph 5 ⊠ cycleGraph 5).shannonCapacity = (cycleGraph 5).shannonCapacity *
(cycleGraph 5).shannonCapacity`. -/
theorem shannonCapacity_cycleGraph_five_strongProd_eq :
    (cycleGraph 5 ⊠ cycleGraph 5).shannonCapacity =
      (cycleGraph 5).shannonCapacity * (cycleGraph 5).shannonCapacity := by
  have hiso : (cycleGraph 5).strongPow 2 ≃g cycleGraph 5 ⊠ cycleGraph 5 :=
    (Iso.strongPowSucc (cycleGraph 5) 1).trans
      (Iso.strongProdCongr Iso.refl (Iso.strongPowOne (cycleGraph 5)))
  rw [← hiso.shannonCapacity_eq, (cycleGraph 5).shannonCapacity_strongPow 2, sq]

/-- Concrete equality witness on `cycleGraph 5`: the disjoint sum `cycleGraph 5 ⊕g cycleGraph 5`
satisfies `(cycleGraph 5 ⊕g cycleGraph 5).shannonCapacity = (cycleGraph 5).shannonCapacity +
(cycleGraph 5).shannonCapacity`. -/
theorem shannonCapacity_cycleGraph_five_add_eq :
    (cycleGraph 5 ⊕g cycleGraph 5).shannonCapacity =
      (cycleGraph 5).shannonCapacity + (cycleGraph 5).shannonCapacity :=
  (shannonCapacity_strongProd_eq_iff_add_eq (cycleGraph 5) (cycleGraph 5)).mp
    shannonCapacity_cycleGraph_five_strongProd_eq

/-- Exact Shannon capacity of the disjoint sum of two `5`-cycles:
`(cycleGraph 5 ⊕g cycleGraph 5).shannonCapacity = 2 * Real.sqrt 5`. -/
theorem shannonCapacity_cycleGraph_five_add :
    (cycleGraph 5 ⊕g cycleGraph 5).shannonCapacity = 2 * Real.sqrt 5 := by
  rw [shannonCapacity_cycleGraph_five_add_eq, shannonCapacity_cycleGraph_five, two_mul]

/-- Unconditional strict superadditivity witness on Haemers's Schläfli graph pair
`(schlafliGraph, schlafliGraphᶜ)` (`main.tex`, line 169):
`schlafliGraph.shannonCapacity + (schlafliGraphᶜ).shannonCapacity <
(schlafliGraph ⊕g schlafliGraphᶜ).shannonCapacity`. -/
theorem shannonCapacity_schlafliGraph_add_gt :
    schlafliGraph.shannonCapacity + (schlafliGraphᶜ).shannonCapacity <
      (schlafliGraph ⊕g schlafliGraphᶜ).shannonCapacity :=
  shannonCapacity_add_gt_of_strongProd_gt schlafliGraph schlafliGraphᶜ
    shannonCapacity_schlafliGraph_mul_lt_strongProd

/-- Unconditional joint witness establishing non-vacuity of the strict side of the
product-versus-sum equivalence (`main.tex`, line 169, and Theorem 2): there exist finite simple
graphs `G` and `H` such that `G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity` and
`G.shannonCapacity + H.shannonCapacity < (G ⊕g H).shannonCapacity`. -/
theorem exists_shannonCapacity_strongProd_gt_and_add_gt :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W),
      G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity ∧
        G.shannonCapacity + H.shannonCapacity < (G ⊕g H).shannonCapacity :=
  ⟨SchlafliLine, SchlafliLine, inferInstance, inferInstance,
    schlafliGraph, schlafliGraphᶜ,
    shannonCapacity_schlafliGraph_mul_lt_strongProd,
    shannonCapacity_schlafliGraph_add_gt⟩

end EquivalenceAndWitness

end Papers.arxiv_2204_06853
