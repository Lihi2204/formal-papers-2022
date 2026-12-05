module

/- Source paper attribution (adapted work):
Adapted from "On the Shannon capacity of sums and products of graphs" by Alexander Schrijver,
arXiv:2204.06853 (https://arxiv.org/abs/2204.06853).
Copyright © 2022 Alexander Schrijver.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Alexander Schrijver has not endorsed or reviewed this adapted work. -/

public import PaperLib.Combinatorics.SpectralGraph.ShannonPower

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Shannon's Sum Inequality and Strict Product-to-Sum Implication

This module formalizes Shannon's superadditivity inequality for the Shannon zero-error capacity of
disjoint graph sums, together with Schrijver's elementary proof and the quadratic strict
inequality implication from strict supermultiplicativity on strong products
(`main.tex`, Sections 1 and 2):

1. **Divisibility and binomial independence lower bounds on strong powers of sums**:
   Splitting exponents via `k = t * (k / t) + k % t`, we obtain
   `(G.strongPow t).indepNum ^ (k / t) ≤ (G.strongPow k).indepNum`, sum over binomial strata via
   `indepNum_sum_strongPow`, and deduce the real binomial-inverse lower bound on
   `((G ⊕g H).strongPow n).indepNum`.
2. **Shannon's sum inequality**:
   Taking `1 / n`-th powers and passing `n → ∞` gives the finite-power lower bound
   `α(G^t)^{1/t} + α(H^t)^{1/t} ≤ Θ(G ⊕g H)` for `1 ≤ t`, and passing `t → ∞` via Fekete's
   convergence theorem (together with empty-vertex boundary identities) yields
   `G.shannonCapacity + H.shannonCapacity ≤ (G ⊕g H).shannonCapacity` for all finite graphs.
3. **Quadratic expansion and strict sum inequality**:
   Decomposing `(G ⊕g H).strongPow 2` into `G.strongPow 2 ⊕g ((G ⊠ H) ⊕g (G ⊠ H)) ⊕g H.strongPow 2`
   establishes both `(G.shannonCapacity + H.shannonCapacity) ^ 2 ≤ (G ⊕g H).shannonCapacity ^ 2`
   and the strict implication `Θ(G) * Θ(H) < Θ(G ⊠ H) → Θ(G) + Θ(H) < Θ(G ⊕g H)`.

## Main declarations

* `Papers.arxiv_2204_06853.indepNum_sum_eq_add`,
  `Papers.arxiv_2204_06853.indepNum_mul_le_strongProd`,
  `Papers.arxiv_2204_06853.indepNum_cycleGraph_five_sq_lt_strongProd`,
  `Papers.arxiv_2204_06853.tendsto_indepNum_strongPow_rpow_shannonCapacity`,
  `Papers.arxiv_2204_06853.shannonCapacity_mul_le_strongProd`,
  `Papers.arxiv_2204_06853.shannonCapacity_strongPow`,
  `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five`:
  Section 1 recalls of basic properties of `SimpleGraph.indepNum` and
  `SimpleGraph.shannonCapacity`.
* `Papers.arxiv_2204_06853.indepNum_pow_div_le_strongPow`: quotient-power lower bound
  `(G.strongPow t).indepNum ^ (k / t) ≤ (G.strongPow k).indepNum`.
* `Papers.arxiv_2204_06853.indepNum_sum_strongPow_ge_floor`: floor-exponent binomial sum lower
  bound for `((G ⊕g H).strongPow n).indepNum`.
* `Papers.arxiv_2204_06853.indepNum_sum_strongPow_ge_binomial_inv`: real binomial-inverse lower
  bound for `((G ⊕g H).strongPow n).indepNum`.
* `Papers.arxiv_2204_06853.add_rpow_indepNum_strongPow_le_shannonCapacity`: finite-power lower
  bound on `(G ⊕g H).shannonCapacity` for `1 ≤ t`.
* `Papers.arxiv_2204_06853.shannonCapacity_add_ge`: Shannon's superadditivity inequality
  `G.shannonCapacity + H.shannonCapacity ≤ (G ⊕g H).shannonCapacity`.
* `Papers.arxiv_2204_06853.shannonCapacity_add_sq_ge`: quadratic superadditivity inequality
  `(G.shannonCapacity + H.shannonCapacity) ^ 2 ≤ (G ⊕g H).shannonCapacity ^ 2`.
* `Papers.arxiv_2204_06853.shannonCapacity_add_sq_gt_of_strongProd_gt` and
  `Papers.arxiv_2204_06853.shannonCapacity_add_gt_of_strongProd_gt`: strict product-to-sum
  inequality implications.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 2):
*  (Section 1, Eq. (1)): `Papers.arxiv_2204_06853.indepNum_sum_eq_add`.
*  (Section 1, Eq. (2)): `Papers.arxiv_2204_06853.indepNum_mul_le_strongProd`.
* Section 1 (line 113): `Papers.arxiv_2204_06853.indepNum_cycleGraph_five_sq_lt_strongProd`.
*  (Section 1, Eq. (3)):
  `Papers.arxiv_2204_06853.tendsto_indepNum_strongPow_rpow_shannonCapacity`.
*  (Section 1, Eq. (4)):
  `Papers.arxiv_2204_06853.shannonCapacity_mul_le_strongProd`.
*  (Section 1, Eq. (5)): `Papers.arxiv_2204_06853.shannonCapacity_strongPow`.
* Section 1 (Lovász [1979]): `Papers.arxiv_2204_06853.shannonCapacity_cycleGraph_five`.
*  (Section 2): `Papers.arxiv_2204_06853.indepNum_pow_div_le_strongPow`,
  `Papers.arxiv_2204_06853.indepNum_sum_strongPow_ge_floor`,
  `Papers.arxiv_2204_06853.indepNum_sum_strongPow_ge_binomial_inv`,
  `Papers.arxiv_2204_06853.add_rpow_indepNum_strongPow_le_shannonCapacity`.
*  (Section 1 and Section 2): `Papers.arxiv_2204_06853.shannonCapacity_add_ge`.
*  (Section 1): `Papers.arxiv_2204_06853.shannonCapacity_add_sq_ge`,
  `Papers.arxiv_2204_06853.shannonCapacity_add_sq_gt_of_strongProd_gt`,
  `Papers.arxiv_2204_06853.shannonCapacity_add_gt_of_strongProd_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06853

open SimpleGraph
open scoped Finset Topology

/-! ### 0. Section 1 Recalls -/

section SectionOneRecalls

/-- Independence number of a disjoint graph sum (, Eq. (1)):
`(G ⊕g H).indepNum = G.indepNum + H.indepNum`. -/
theorem indepNum_sum_eq_add {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepNum = G.indepNum + H.indepNum :=
  SimpleGraph.indepNum_sum_eq_add G H

/-- Supermultiplicativity of independence number under strong product
(, Eq. (2)): `G.indepNum * H.indepNum ≤ (G ⊠ H).indepNum`. -/
theorem indepNum_mul_le_strongProd {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.indepNum * H.indepNum ≤ (G ⊠ H).indepNum :=
  SimpleGraph.indepNum_mul_le_strongProd G H

/-- Strict supermultiplicativity of independence number on the $5$-cycle
(Section 1, line 113):
`(cycleGraph 5).indepNum * (cycleGraph 5).indepNum < (cycleGraph 5 ⊠ cycleGraph 5).indepNum`. -/
theorem indepNum_cycleGraph_five_sq_lt_strongProd :
    (cycleGraph 5).indepNum * (cycleGraph 5).indepNum <
      (cycleGraph 5 ⊠ cycleGraph 5).indepNum :=
  SimpleGraph.indepNum_cycleGraph_five_sq_lt_strongProd

/-- Fekete limit characterization of Shannon capacity (, Eq. (3)):
`((G.strongPow k).indepNum : ℝ) ^ (1 / (k : ℝ))` tends to `G.shannonCapacity` as `k → ∞`. -/
theorem tendsto_indepNum_strongPow_rpow_shannonCapacity {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Filter.Tendsto (fun k : ℕ ↦ ((G.strongPow k).indepNum : ℝ) ^ (1 / (k : ℝ)))
      Filter.atTop (𝓝 G.shannonCapacity) :=
  SimpleGraph.tendsto_indepNum_strongPow_rpow_shannonCapacity G

/-- Supermultiplicativity of Shannon capacity under strong product
(, Eq. (4)):
`G.shannonCapacity * H.shannonCapacity ≤ (G ⊠ H).shannonCapacity`. -/
theorem shannonCapacity_mul_le_strongProd {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.shannonCapacity * H.shannonCapacity ≤ (G ⊠ H).shannonCapacity :=
  SimpleGraph.shannonCapacity_mul_le_strongProd G H

/-- Power scaling of Shannon capacity (, Eq. (5)):
`(G.strongPow n).shannonCapacity = G.shannonCapacity ^ n`. -/
theorem shannonCapacity_strongPow {V : Type*} [Finite V]
    (G : SimpleGraph V) (n : ℕ) :
    (G.strongPow n).shannonCapacity = G.shannonCapacity ^ n :=
  SimpleGraph.shannonCapacity_strongPow G n

/-- Lovász's evaluation of the Shannon capacity of the $5$-cycle
(Section 1, Lovász [1979]): `(cycleGraph 5).shannonCapacity = Real.sqrt 5`. -/
theorem shannonCapacity_cycleGraph_five :
    (cycleGraph 5).shannonCapacity = Real.sqrt 5 :=
  SimpleGraph.shannonCapacity_cycleGraph_five

end SectionOneRecalls

/-! ### 1. Strong-Power Floor and Binomial Lower Bounds -/

section BinomialLowerBounds

/-- Quotient-power lower bound on strong graph powers: for any nonempty finite simple graph `G`
and natural numbers `k, t`, `(G.strongPow t).indepNum ^ (k / t) ≤ (G.strongPow k).indepNum`. -/
theorem indepNum_pow_div_le_strongPow {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k t : ℕ) :
    (G.strongPow t).indepNum ^ (k / t) ≤ (G.strongPow k).indepNum := by
  rcases Nat.eq_zero_or_pos (k / t) with hq | hq
  · rw [hq, pow_zero]
    have : Nonempty (Fin k → V) := ⟨fun _ ↦ Classical.choice ‹Nonempty V›⟩
    exact (G.strongPow k).one_le_indepNum
  · have hmul : (G.strongPow t).indepNum ^ (k / t) ≤
        (G.strongPow (t * (k / t))).indepNum := by
      rw [indepNum_eq_of_iso (Iso.strongPowMul G t (k / t))]
      exact (G.strongPow t).indepNum_pow_le_strongPow hq
    have hrem : 1 ≤ (G.strongPow (k % t)).indepNum := by
      have : Nonempty (Fin (k % t) → V) := ⟨fun _ ↦ Classical.choice ‹Nonempty V›⟩
      exact (G.strongPow (k % t)).one_le_indepNum
    calc (G.strongPow t).indepNum ^ (k / t)
      _ ≤ (G.strongPow (t * (k / t))).indepNum := hmul
      _ ≤ (G.strongPow (t * (k / t))).indepNum * (G.strongPow (k % t)).indepNum :=
        Nat.le_mul_of_pos_right _ hrem
      _ ≤ (G.strongPow (t * (k / t)) ⊠ G.strongPow (k % t)).indepNum :=
        (G.strongPow (t * (k / t))).indepNum_mul_le_strongProd (G.strongPow (k % t))
      _ = (G.strongPow (t * (k / t) + k % t)).indepNum :=
        (indepNum_eq_of_iso (Iso.strongPowAdd G (t * (k / t)) (k % t))).symm
      _ = (G.strongPow k).indepNum := by rw [Nat.div_add_mod]

/-- Floor-exponent binomial sum lower bound for strong powers of a disjoint sum of nonempty finite
graphs `G` and `H`. -/
theorem indepNum_sum_strongPow_ge_floor {V W : Type*} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) (n t : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      n.choose k * (G.strongPow t).indepNum ^ (k / t) *
        (H.strongPow t).indepNum ^ ((n - k) / t) ≤
      ((G ⊕g H).strongPow n).indepNum := by
  rw [indepNum_sum_strongPow G H n]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  calc (G.strongPow t).indepNum ^ (k / t) * (H.strongPow t).indepNum ^ ((n - k) / t)
    _ ≤ (G.strongPow k).indepNum * (H.strongPow (n - k)).indepNum :=
      Nat.mul_le_mul (indepNum_pow_div_le_strongPow G k t)
        (indepNum_pow_div_le_strongPow H (n - k) t)
    _ ≤ (G.strongPow k ⊠ H.strongPow (n - k)).indepNum :=
      (G.strongPow k).indepNum_mul_le_strongProd (H.strongPow (n - k))

private lemma real_div_sub_one_le_nat_div {k t : ℕ} (ht : 1 ≤ t) :
    (k : ℝ) / (t : ℝ) - 1 ≤ ((k / t : ℕ) : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [sub_le_iff_le_add, div_le_iff₀ ht_pos]
  have hnat : k ≤ (k / t + 1) * t := by
    have hmod := Nat.mod_lt k ht
    have hdiv := Nat.div_add_mod k t
    nlinarith
  exact_mod_cast hnat

private lemma rpow_div_mul_inv_le_pow_div {x : ℝ} (hx : 1 ≤ x) {k t : ℕ} (ht : 1 ≤ t) :
    (x ^ (1 / (t : ℝ))) ^ k * x⁻¹ ≤ x ^ (k / t) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [← Real.rpow_natCast (x ^ (1 / (t : ℝ))) k, ← Real.rpow_mul hx_pos.le,
    ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos, ← Real.rpow_natCast x (k / t)]
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  rw [one_div, inv_mul_eq_div, ← sub_eq_add_neg]
  exact real_div_sub_one_le_nat_div ht

/-- Real binomial-inverse lower bound on the independence number of `(G ⊕g H).strongPow n` for
nonempty finite graphs `G`, `H` and `1 ≤ t`. -/
theorem indepNum_sum_strongPow_ge_binomial_inv {V W : Type*} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    {n t : ℕ} (ht : 1 ≤ t) :
    (((G.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ)) +
        ((H.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ))) ^ n *
      (((G.strongPow t).indepNum : ℝ)⁻¹ * ((H.strongPow t).indepNum : ℝ)⁻¹) ≤
      (((G ⊕g H).strongPow n).indepNum : ℝ) := by
  have ha_ge : (1 : ℝ) ≤ ((G.strongPow t).indepNum : ℝ) := by
    have : Nonempty (Fin t → V) := ⟨fun _ ↦ Classical.choice ‹Nonempty V›⟩
    exact_mod_cast (G.strongPow t).one_le_indepNum
  have hb_ge : (1 : ℝ) ≤ ((H.strongPow t).indepNum : ℝ) := by
    have : Nonempty (Fin t → W) := ⟨fun _ ↦ Classical.choice ‹Nonempty W›⟩
    exact_mod_cast (H.strongPow t).one_le_indepNum
  have hfloor :
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((G.strongPow t).indepNum : ℝ) ^ (k / t) *
          ((H.strongPow t).indepNum : ℝ) ^ ((n - k) / t) ≤
        (((G ⊕g H).strongPow n).indepNum : ℝ) := by
    exact_mod_cast indepNum_sum_strongPow_ge_floor G H n t
  refine le_trans ?_ hfloor
  rw [add_pow, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have ha_term := rpow_div_mul_inv_le_pow_div ha_ge (k := k) ht
  have hb_term := rpow_div_mul_inv_le_pow_div hb_ge (k := n - k) ht
  have hmul_terms := mul_le_mul ha_term hb_term (by positivity)
    (pow_nonneg (zero_le_one.trans ha_ge) _)
  calc (((G.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ))) ^ k *
          (((H.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ))) ^ (n - k) * (n.choose k : ℝ) *
          (((G.strongPow t).indepNum : ℝ)⁻¹ * ((H.strongPow t).indepNum : ℝ)⁻¹)
    _ = (n.choose k : ℝ) *
          ((((G.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ))) ^ k *
            ((G.strongPow t).indepNum : ℝ)⁻¹ *
            ((((H.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ))) ^ (n - k) *
              ((H.strongPow t).indepNum : ℝ)⁻¹)) := by ring
    _ ≤ (n.choose k : ℝ) *
          (((G.strongPow t).indepNum : ℝ) ^ (k / t) *
            ((H.strongPow t).indepNum : ℝ) ^ ((n - k) / t)) :=
      mul_le_mul_of_nonneg_left hmul_terms (Nat.cast_nonneg _)
    _ = (n.choose k : ℝ) * ((G.strongPow t).indepNum : ℝ) ^ (k / t) *
          ((H.strongPow t).indepNum : ℝ) ^ ((n - k) / t) := by ring

end BinomialLowerBounds

/-! ### 2. Shannon's Inequality for Disjoint Graph Sums -/

section ShannonsInequality

/-- Finite-power lower bound on the Shannon capacity of a disjoint sum: for nonempty finite
graphs `G`, `H` and `1 ≤ t`, the sum of `t`-th roots of independence numbers of `G.strongPow t`
and `H.strongPow t` is at most `(G ⊕g H).shannonCapacity`. -/
theorem add_rpow_indepNum_strongPow_le_shannonCapacity {V W : Type*} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    {t : ℕ} (ht : 1 ≤ t) :
    ((G.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ)) +
      ((H.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ)) ≤
      (G ⊕g H).shannonCapacity := by
  let A : ℝ :=
    ((G.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ)) +
      ((H.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ))
  let c : ℝ := ((G.strongPow t).indepNum : ℝ)⁻¹ * ((H.strongPow t).indepNum : ℝ)⁻¹
  have hA_nn : 0 ≤ A := by positivity
  have ha_pos : (0 : ℝ) < (G.strongPow t).indepNum := by
    have : Nonempty (Fin t → V) := ⟨fun _ ↦ Classical.choice ‹Nonempty V›⟩
    exact_mod_cast (G.strongPow t).one_le_indepNum
  have hb_pos : (0 : ℝ) < (H.strongPow t).indepNum := by
    have : Nonempty (Fin t → W) := ⟨fun _ ↦ Classical.choice ‹Nonempty W›⟩
    exact_mod_cast (H.strongPow t).one_le_indepNum
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr ha_pos) (inv_pos.mpr hb_pos)
  have htend_c :
      Filter.Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) Filter.atTop (𝓝 1) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow : Filter.Tendsto (fun x : ℝ ↦ c ^ x) (𝓝 0) (𝓝 (c ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hc_pos.ne').tendsto
    simpa [Function.comp_def, Real.rpow_zero] using hrpow.comp hdiv
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ A * c ^ (1 / (n : ℝ))) Filter.atTop (𝓝 A) := by
    simpa [mul_one] using tendsto_const_nhds.mul htend_c
  refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have h1 : A ^ n * c ≤ (((G ⊕g H).strongPow n).indepNum : ℝ) :=
    indepNum_sum_strongPow_ge_binomial_inv G H ht
  have h2 : (A ^ n * c) ^ (1 / (n : ℝ)) ≤
      (((G ⊕g H).strongPow n).indepNum : ℝ) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (mul_nonneg (pow_nonneg hA_nn n) hc_pos.le) h1 (by positivity)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h3 : (A ^ n * c) ^ (1 / (n : ℝ)) = A * c ^ (1 / (n : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hA_nn n) hc_pos.le, ← Real.rpow_natCast A n,
      ← Real.rpow_mul hA_nn, mul_one_div_cancel hn_ne, Real.rpow_one]
  exact h3 ▸ h2.trans ((G ⊕g H).indepNum_rpow_le_shannonCapacity hn)

/-- **Shannon's sum inequality**: for all finite simple graphs `G` and `H`,
`G.shannonCapacity + H.shannonCapacity ≤ (G ⊕g H).shannonCapacity`. -/
theorem shannonCapacity_add_ge {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.shannonCapacity + H.shannonCapacity ≤ (G ⊕g H).shannonCapacity := by
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · have htend := G.tendsto_indepNum_strongPow_rpow_shannonCapacity.add
        H.tendsto_indepNum_strongPow_rpow_shannonCapacity
      exact le_of_tendsto htend
        (Filter.eventually_atTop.mpr ⟨1, fun _ ht ↦
          add_rpow_indepNum_strongPow_le_shannonCapacity G H ht⟩)
    · have : IsEmpty W := not_nonempty_iff.mp hW
      rw [H.shannonCapacity_eq_zero_of_isEmpty, add_zero, shannonCapacity_sum_eq_left_of_isEmpty]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [G.shannonCapacity_eq_zero_of_isEmpty, zero_add, shannonCapacity_sum_eq_right_of_isEmpty]

end ShannonsInequality

/-! ### 3. Quadratic Expansion and Strict Product-to-Sum Implication -/

section StrictProductToSum

private def strongPowTwoIso {V : Type*} (G : SimpleGraph V) :
    G.strongPow 2 ≃g G ⊠ G :=
  (Iso.strongPowSucc G 1).trans (Iso.strongProdCongr Iso.refl (Iso.strongPowOne G))

private def isoSumStrongPowTwo {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).strongPow 2 ≃g
      G.strongPow 2 ⊕g (((G ⊠ H) ⊕g (G ⊠ H)) ⊕g H.strongPow 2) :=
  (strongPowTwoIso (G ⊕g H)).trans <|
    (Iso.strongProdSumDistrib G H (G ⊕g H)).trans <|
      (Iso.sumCongr (Iso.strongProdSumDistribRight G G H)
        (Iso.strongProdSumDistribRight H G H)).trans <|
        (Iso.sumCongr (Iso.sumCongr (strongPowTwoIso G).symm Iso.refl)
          (Iso.sumCongr Iso.strongProdComm (strongPowTwoIso H).symm)).trans <|
          Iso.sumAssoc.trans (Iso.sumCongr Iso.refl Iso.sumAssoc.symm)

private lemma shannonCapacity_sq_add_two_mul_strongProd_le_sum_sq {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.shannonCapacity ^ 2 + 2 * (G ⊠ H).shannonCapacity + H.shannonCapacity ^ 2 ≤
      (G ⊕g H).shannonCapacity ^ 2 := by
  rw [← (G ⊕g H).shannonCapacity_strongPow 2, (isoSumStrongPowTwo G H).shannonCapacity_eq]
  have h1 := shannonCapacity_add_ge (G.strongPow 2) (((G ⊠ H) ⊕g (G ⊠ H)) ⊕g H.strongPow 2)
  have h2 := shannonCapacity_add_ge ((G ⊠ H) ⊕g (G ⊠ H)) (H.strongPow 2)
  have h3 := shannonCapacity_add_ge (G ⊠ H) (G ⊠ H)
  rw [G.shannonCapacity_strongPow 2] at h1
  rw [H.shannonCapacity_strongPow 2] at h2
  linarith

/-- Quadratic Shannon superadditivity inequality for disjoint graph sums:
`(G.shannonCapacity + H.shannonCapacity) ^ 2 ≤ (G ⊕g H).shannonCapacity ^ 2`. -/
theorem shannonCapacity_add_sq_ge {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.shannonCapacity + H.shannonCapacity) ^ 2 ≤ (G ⊕g H).shannonCapacity ^ 2 := by
  have hmul := G.shannonCapacity_mul_le_strongProd H
  have hchain := shannonCapacity_sq_add_two_mul_strongProd_le_sum_sq G H
  have hsq : (G.shannonCapacity + H.shannonCapacity) ^ 2 =
      G.shannonCapacity ^ 2 + 2 * (G.shannonCapacity * H.shannonCapacity) +
        H.shannonCapacity ^ 2 := by ring
  linarith

/-- Quadratic strict sum inequality from strict strong-product supermultiplicativity:
if `G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity`, then
`(G.shannonCapacity + H.shannonCapacity) ^ 2 < (G ⊕g H).shannonCapacity ^ 2`. -/
theorem shannonCapacity_add_sq_gt_of_strongProd_gt {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (h : G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity) :
    (G.shannonCapacity + H.shannonCapacity) ^ 2 < (G ⊕g H).shannonCapacity ^ 2 := by
  have hchain := shannonCapacity_sq_add_two_mul_strongProd_le_sum_sq G H
  have hsq : (G.shannonCapacity + H.shannonCapacity) ^ 2 =
      G.shannonCapacity ^ 2 + 2 * (G.shannonCapacity * H.shannonCapacity) +
        H.shannonCapacity ^ 2 := by ring
  linarith

/-- Strict Shannon sum inequality from strict strong-product supermultiplicativity:
if `G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity`, then
`G.shannonCapacity + H.shannonCapacity < (G ⊕g H).shannonCapacity`. -/
theorem shannonCapacity_add_gt_of_strongProd_gt {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (h : G.shannonCapacity * H.shannonCapacity < (G ⊠ H).shannonCapacity) :
    G.shannonCapacity + H.shannonCapacity < (G ⊕g H).shannonCapacity :=
  lt_of_pow_lt_pow_left₀ 2 (G ⊕g H).shannonCapacity_nonneg
    (shannonCapacity_add_sq_gt_of_strongProd_gt G H h)

end StrictProductToSum

end Papers.arxiv_2204_06853
