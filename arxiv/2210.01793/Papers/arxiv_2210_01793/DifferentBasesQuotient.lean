module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Martinian, Andrés R. Vindas-Meléndez,
   "On the critical group of hinge graphs", arXiv:2210.01793, https://arxiv.org/abs/2210.01793.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01793.DifferentBases
public import Papers.arxiv_2210_01793.DifferentBasesStructure

import Mathlib.Tactic.Ring

/-!
# Quotient Factorization, Remark 4.5, and Example 4.10 Divisor Orders

This module formalizes the quotient identities for `|K(hingeGraph k)| / |δ_{x,y}|`, the sharp
two-factor factorization into `lcm_i (|ε_{x,y,i}| / |δ_{x,y}|)` and small invariant-factor step
quotients, the Remark 4.5 (`\label{rmk:lcmep}`) divisibility of `lcm_{i ∈ S} |ε_{x,y,i}|` into
`hingeLargeFactor k`, and the Example 4.10 divisor-order verification in *On the critical group of
hinge graphs* (`arXiv:2210.01793v3`) by Aren Martinian and Andrés R. Vindas-Meléndez, under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.01793».natCard_criticalGroup_eq_mul_order_hingeDelta`,
  `Papers.«arxiv-2210.01793».natCard_div_order_hingeDelta_eq_prod_div_lcm`,
  `Papers.«arxiv-2210.01793».natCard_div_order_hingeDelta_eq_gcd_erase_prod`,
  `Papers.«arxiv-2210.01793».natCard_div_order_hingeDelta_eq_lcm_mul_prod`,
  `Papers.«arxiv-2210.01793».hingeLargeFactor_eq_order_hingeDelta_mul_lcm`.
* `Papers.«arxiv-2210.01793».lcm_addOrderOf_hingeEpsilonDiv_eq_mul_lcm`,
  `Papers.«arxiv-2210.01793».lcm_addOrderOf_hingeEpsilonDiv_dvd_hingeLargeFactor`.
* `Papers.«arxiv-2210.01793».quotient_factorization_witness_H234`,
  `Papers.«arxiv-2210.01793».example_4_10_divisor_orders`.

## Source correspondence

* Section 4 (`arXiv:2210.01793v3`): Remark 4.5 (`\label{rmk:lcmep}`, `arxiv.tex:815-818`),
  Theorem 4.9 quotient reduction (`arxiv.tex:1012-1014`), and Example 4.10 (`arxiv.tex:1053-1066`).

## Formalization notes

None. (Theorem 4.9 is refuted in `DifferentBasesStructure.lean`.)
-/

public section

namespace Papers.arxiv_2210_01793

open Finset Matrix SimpleGraph

/-- Local finiteness instance for the critical group of any hinge graph `hingeGraph k`. -/
local instance instFiniteHingeGraphCriticalGroupQuot {n : ℕ} (k : Fin n → ℕ) :
    Finite (hingeGraph k).criticalGroup :=
  SimpleGraph.finite_criticalGroup (hingeGraph k)

/-- Exact product relation `|K(hingeGraph k)| = |δ_{x,y}| * ((∏ i, (k i - 1)) / lcm_i (k i - 1))`.
-/
theorem natCard_criticalGroup_eq_mul_order_hingeDelta {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    Nat.card (hingeGraph k).criticalGroup =
      addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) *
        ((∏ i, (k i - 1)) / Finset.univ.lcm (fun i ↦ k i - 1)) := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  set a : ℕ := ∏ i, d i
  set b : ℕ := Finset.univ.lcm d
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  have hb_dvd_a : b ∣ a := Finset.lcm_dvd fun i hi ↦ Finset.dvd_prod_of_mem _ hi
  rw [natCard_criticalGroup_hingeGraph_div hk, addOrderOf_hingeDeltaDiv hk]
  change a + ∑ i : Fin n, a / d i = (b + ∑ i : Fin n, b / d i) * (a / b)
  rw [Nat.add_mul, Nat.mul_div_cancel' hb_dvd_a, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ((b / d i) * (a / b)) * d i = a := by
    calc ((b / d i) * (a / b)) * d i = ((b / d i) * d i) * (a / b) := by ring
      _ = b * (a / b) := by rw [Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ i))]
      _ = a := Nat.mul_div_cancel' hb_dvd_a
  have hdiv : a / d i = ((b / d i) * (a / b)) * d i / d i := by rw [hmul]
  rw [hdiv, Nat.mul_div_cancel _ (hd_pos i)]

/-- Quotient identity `|K(hingeGraph k)| / |δ_{x,y}| = (∏ i, (k i - 1)) / lcm_i (k i - 1)`. -/
theorem natCard_div_order_hingeDelta_eq_prod_div_lcm {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    Nat.card (hingeGraph k).criticalGroup /
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) =
      (∏ i, (k i - 1)) / Finset.univ.lcm (fun i ↦ k i - 1) := by
  have hd_pos : ∀ i : Fin n, 0 < k i - 1 := fun i ↦ by have := hk i; omega
  have hb_pos : 0 < Finset.univ.lcm (fun i ↦ k i - 1) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne')
  have hord_pos :
      0 < addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) := by
    rw [addOrderOf_hingeDeltaDiv hk]; exact Nat.add_pos_left hb_pos _
  rw [natCard_criticalGroup_eq_mul_order_hingeDelta hk, Nat.mul_div_cancel_left _ hord_pos]

/-- Omitted-factor greatest common divisor form of `|K(hingeGraph k)| / |δ_{x,y}|` for `1 ≤ n`. -/
theorem natCard_div_order_hingeDelta_eq_gcd_erase_prod {n : ℕ} (hn : 1 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    Nat.card (hingeGraph k).criticalGroup /
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) =
      Finset.univ.gcd (fun i ↦ ∏ j ∈ Finset.univ.erase i, (k j - 1)) := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  have hb_pos : 0 < Finset.univ.lcm d :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne')
  rw [natCard_div_order_hingeDelta_eq_prod_div_lcm hk]
  change (∏ i, d i) / Finset.univ.lcm d =
    Finset.univ.gcd (fun i ↦ ∏ j ∈ Finset.univ.erase i, d j)
  rw [← lcm_mul_gcd_erase_prod_eq_prod hn hd_pos, Nat.mul_div_cancel_left _ hb_pos]

/-- Sharp two-factor factorization of `|K(hingeGraph k)| / |δ_{x,y}|` for `2 ≤ n` into the least
common multiple of `|ε_{x,y,i}| / |δ_{x,y}|` and the product of the `n - 2` small invariant-factor
step quotients `hingeSmallFactor`. -/
theorem natCard_div_order_hingeDelta_eq_lcm_mul_prod {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    Nat.card (hingeGraph k).criticalGroup /
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) =
      (Finset.univ.lcm fun i ↦
          addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) /
            addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))) *
        ∏ r : Fin (n - 2), hingeSmallFactor (fun i ↦ k i - 1) r := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  rw [natCard_div_order_hingeDelta_eq_gcd_erase_prod (by omega) hk,
    ← subsetProdGcd_sub_one_eq_gcd_erase_prod (by omega) d,
    subsetProdGcd_pred_eq_mul_lcm_pairwise_gcd hn hd_pos,
    ← prod_hingeSmallFactor_eq hn hd_pos]
  have hlcm : (Finset.univ.lcm fun i ↦
      addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) /
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))) =
      (Finset.univ.offDiag).lcm (fun p ↦ Nat.gcd (d p.1) (d p.2)) := by
    rw [Finset.lcm_congr rfl fun i _ ↦ addOrderOf_hingeEpsilonDiv_div_hingeDeltaDiv hk i]
    exact lcm_erase_lcm_mul_div_eq_lcm_pairwise_gcd hn hd_pos
  rw [hlcm, Nat.mul_comm]

/-- Exact formula for the largest invariant factor `hingeLargeFactor k` (`2 ≤ n`) as the product
of `|δ_{x,y}|` and `lcm_i (|ε_{x,y,i}| / |δ_{x,y}|)`. -/
theorem hingeLargeFactor_eq_order_hingeDelta_mul_lcm {n : ℕ} (hn : 2 ≤ n) {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    hingeLargeFactor k =
      addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) *
        Finset.univ.lcm fun i ↦
          addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) /
            addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) := by
  set d : Fin n → ℕ := fun i ↦ k i - 1
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by dsimp only [d]; have := hk i; omega
  have hsub_pos : 0 < subsetProdGcd d (n - 2) := subsetProdGcd_pos hd_pos (by omega)
  refine Nat.eq_of_mul_eq_mul_left hsub_pos ?_
  rw [mul_hingeLargeFactor_eq hk, ← natCard_criticalGroup_hingeGraph hk,
    natCard_criticalGroup_eq_mul_order_hingeDelta hk,
    ← natCard_div_order_hingeDelta_eq_prod_div_lcm hk,
    natCard_div_order_hingeDelta_eq_lcm_mul_prod hn hk,
    prod_hingeSmallFactor_eq hn hd_pos]
  ring

private lemma finset_lcm_mul_left {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (d : ℕ)
    (g : ι → ℕ) : S.lcm (fun i ↦ d * g i) = d * S.lcm g := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat _ ih =>
    change (Finset.cons a t hat).fold GCDMonoid.lcm 1 (fun i ↦ d * g i) =
      d * (Finset.cons a t hat).fold GCDMonoid.lcm 1 g
    rw [Finset.fold_cons hat, Finset.fold_cons hat]
    change GCDMonoid.lcm (d * g a) (t.lcm fun i ↦ d * g i) = d * GCDMonoid.lcm (g a) (t.lcm g)
    rw [ih, lcm_mul_left, normalize_eq]

/-- Least-common-multiple factorization for nonempty subsets of `ε_{x,y,i}`:
`lcm_{i ∈ S} |ε_{x,y,i}| = |δ_{x,y}| * lcm_{i ∈ S} (|ε_{x,y,i}| / |δ_{x,y}|)`. -/
theorem lcm_addOrderOf_hingeEpsilonDiv_eq_mul_lcm {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) (S : Finset (Fin n)) (hS : S.Nonempty) :
    S.lcm (fun i ↦ addOrderOf ((hingeGraph_connected k).toCriticalGroup
        (hingeEpsilonDiv k i (hk i)))) =
      addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) *
        S.lcm (fun i ↦ addOrderOf ((hingeGraph_connected k).toCriticalGroup
            (hingeEpsilonDiv k i (hk i))) /
          addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))) := by
  have hd_pos : ∀ i : Fin n, 0 < k i - 1 := fun i ↦ by have := hk i; omega
  have hb_pos : 0 < Finset.univ.lcm (fun i ↦ k i - 1) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hd_pos i).ne')
  have hord_pos :
      0 < addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) := by
    rw [addOrderOf_hingeDeltaDiv hk]; exact Nat.add_pos_left hb_pos _
  have hcongr : ∀ i ∈ S,
      addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) =
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) *
          (addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) /
            addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))) := by
    intro i _
    rw [addOrderOf_hingeEpsilonDiv_eq_gcd_mul hk i, Nat.mul_div_cancel _ hord_pos, Nat.mul_comm]
  rw [Finset.lcm_congr rfl hcongr, finset_lcm_mul_left hS]

/-- For `2 ≤ n` and any subset `S` of cycles, `lcm_{i ∈ S} |ε_{x,y,i}|` divides
`hingeLargeFactor k`. -/
theorem lcm_addOrderOf_hingeEpsilonDiv_dvd_hingeLargeFactor {n : ℕ} (hn : 2 ≤ n)
    {k : Fin n → ℕ} (hk : ∀ i : Fin n, 3 ≤ k i) (S : Finset (Fin n)) :
    S.lcm (fun i ↦ addOrderOf ((hingeGraph_connected k).toCriticalGroup
        (hingeEpsilonDiv k i (hk i)))) ∣ hingeLargeFactor k := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Finset.lcm_empty]; exact one_dvd _
  · rw [lcm_addOrderOf_hingeEpsilonDiv_eq_mul_lcm hk S hS,
      hingeLargeFactor_eq_order_hingeDelta_mul_lcm hn hk]
    exact Nat.mul_dvd_mul_left _ (Finset.lcm_mono (Finset.subset_univ S))

/-- Positive standing-hypothesis witness on `H_{2,3,4}` (`k = ![3, 4, 5]`): pairwise distinct
cycle lengths `≥ 3`, connected hinge graph, `|K(H_{2,3,4})| = 50`, `|δ_{x,y}| = 25`, and exact
quotient `|K(H_{2,3,4})| / |δ_{x,y}| = 2`. -/
theorem quotient_factorization_witness_H234 :
    let k : Fin 3 → ℕ := ![3, 4, 5]
    Function.Injective k ∧
      (∀ i : Fin 3, 3 ≤ k i) ∧
      (hingeGraph k).Connected ∧
      Nat.card (hingeGraph k).criticalGroup = 50 ∧
      addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) = 25 ∧
      Nat.card (hingeGraph k).criticalGroup /
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) = 2 := by
  dsimp only []
  set k : Fin 3 → ℕ := ![3, 4, 5]
  have hk : ∀ i : Fin 3, 3 ≤ k i := by decide
  have hcard : Nat.card (hingeGraph k).criticalGroup = 50 := by
    rw [natCard_criticalGroup_hingeGraph hk]; decide
  have hdelta : addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) = 25 := by
    rw [addOrderOf_hingeDeltaDiv hk]; decide
  exact ⟨by decide, hk, hingeGraph_connected k, hcard, hdelta, by rw [hcard, hdelta]⟩

/-- Divisor-order verification on `k = ![5, 5, 5, 7, 7, 25, 8]`: `|δ_{x,y}| = 381`,
`lcm_i |ε_{x,y,i}| = 4572`, and `hingeLargeFactor k = 4572`. -/
theorem example_4_10_divisor_orders :
    let k : Fin 7 → ℕ := ![5, 5, 5, 7, 7, 25, 8]
    have hk : ∀ i : Fin 7, 3 ≤ k i := by decide
    addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) = 381 ∧
      Finset.univ.lcm (fun i ↦ addOrderOf ((hingeGraph_connected k).toCriticalGroup
          (hingeEpsilonDiv k i (hk i)))) = 4572 ∧
      hingeLargeFactor k = 4572 := by
  dsimp only []
  set k : Fin 7 → ℕ := ![5, 5, 5, 7, 7, 25, 8]
  have hk : ∀ i : Fin 7, 3 ≤ k i := by decide
  have hdelta :
      addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) = 381 := by
    rw [addOrderOf_hingeDeltaDiv hk]; decide
  have hlcm_div :
      (Finset.univ.lcm fun i ↦
          addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) /
            addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))) = 12 := by
    rw [Finset.lcm_congr rfl fun i _ ↦ addOrderOf_hingeEpsilonDiv_div_hingeDeltaDiv hk i]
    decide
  have hlcm :
      Finset.univ.lcm (fun i ↦ addOrderOf ((hingeGraph_connected k).toCriticalGroup
          (hingeEpsilonDiv k i (hk i)))) = 4572 := by
    rw [lcm_addOrderOf_hingeEpsilonDiv_eq_mul_lcm hk Finset.univ Finset.univ_nonempty, hlcm_div,
      hdelta]
  have hlarge : hingeLargeFactor k = 4572 := by
    rw [hingeLargeFactor_eq_order_hingeDelta_mul_lcm (by decide : 2 ≤ 7) hk, hlcm_div, hdelta]
  exact ⟨hdelta, hlcm, hlarge⟩

end Papers.arxiv_2210_01793
