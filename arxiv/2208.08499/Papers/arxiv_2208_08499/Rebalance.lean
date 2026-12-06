module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natasha Morrison, JD Nir, Sergey Norin, Paweł Rzążewski, and Alexandra Wesolek,
"Every graph is eventually Turán-good", arXiv:2208.08499, https://arxiv.org/abs/2208.08499
(J. Combin. Theory Ser. B, 2023-09-01, DOI https://doi.org/10.1016/j.jctb.2023.06.004).
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Rebalancing Lemma and Slice Estimates (`arXiv:2208.08499`, Section 2)

This module formalizes Section 2 (Lemma 2.1 through Lemma 2.3) of
*Every graph is eventually Turán-good* (`arXiv:2208.08499v2`): $\delta$-dense extension bounds,
the multiplicative Bernoulli inequality, the density lower bound on the complementary host
`G \ (A ∪ B)`, the `Δ(S)` slice decomposition for `|S| ≤ 2` and `|S| ≥ 3`, and the
vertex-deletion rebalancing lemma between two complete-between independent sets `A` and `B`.

## Main declarations

* `Papers.arxiv_2208_08499.IsDeltaDense`,
  `Papers.arxiv_2208_08499.card_copy_extend_of_isDeltaDense`,
  `Papers.arxiv_2208_08499.mul_pow_le_labelledCopyCount_of_isDeltaDense`: $\delta$-dense graph
  predicate and injective homomorphism extension lower bounds.
* `Papers.arxiv_2208_08499.one_sub_mul_one_sub_pow_ge`: multiplicative Bernoulli inequality
  `(1 - x) * (1 - y) ^ p ≥ 1 - x - p * y` for `0 ≤ x` and `0 ≤ y ≤ 2` (sharp repaired form).
* `Papers.arxiv_2208_08499.labelledCopyCount_sdiff_ge`: lower bound on `inj(H \ S, G \ (A ∪ B))`.
* `Papers.arxiv_2208_08499.sum_delta_card_le_two_ge`,
  `Papers.arxiv_2208_08499.sum_delta_card_ge_three_ge`: lower bounds on the small- and large-slice
  sums `∑ Δ(S)`.
* `Papers.arxiv_2208_08499.labelledCopyCount_rebalance`: vertex-deletion rebalancing lemma
  between independent parts `A` and `B` with `|A| ≥ |B| ≥ 1`.
* `Papers.arxiv_2208_08499.labelledCopyCount_rebalance_of_bounds`: parametric rebalancing
  inequality taking explicit size bounds on `V \ {b}`, `V \ (A ∪ B)`, and `|A| + |B|` (used for
  both `labelledCopyCount_rebalance` and the `r`-partite comparison lemma).

## Source correspondence

Corresponds to `turangood.tex` (`arXiv:2208.08499v2`, Section 2):
* Lines 142–144 (Lemma 2.1, `l:lowerbound`): `Papers.arxiv_2208_08499.IsDeltaDense`,
  `Papers.arxiv_2208_08499.card_copy_extend_of_isDeltaDense`.
* Lines 163–166 (Corollary 2.2, `l:iJG`):
  `Papers.arxiv_2208_08499.mul_pow_le_labelledCopyCount_of_isDeltaDense`.
* Lines 198–200 (Claim 2.3.1, `e:iiSGo`): `Papers.arxiv_2208_08499.labelledCopyCount_sdiff_ge`.
* Lines 215–218 (Claim 2.3.2, `clm:xyp`): `Papers.arxiv_2208_08499.one_sub_mul_one_sub_pow_ge`
  (sharp repaired form with `y ≤ 2`).
* Lines 234–236 (Claim 2.3.3, `clm:DeltaS2`): `Papers.arxiv_2208_08499.sum_delta_card_le_two_ge`.
* Lines 266–268 (Claim 2.3.4, `clm:DeltaS3`):
  `Papers.arxiv_2208_08499.sum_delta_card_ge_three_ge`.
* Lines 170–178 (Lemma 2.3, `l:rebalance`): `Papers.arxiv_2208_08499.labelledCopyCount_rebalance`.

## Source notes

See `README.md` (`## Formalization Notes`): Claim 2.3.2 (`clm:xyp`) requires
`y ≤ 2` in addition to `0 ≤ y` (the sharp validity threshold; the source's inductive proof step
requires `y ≤ 1`, and all applications in the paper satisfy `y = 2δ ≤ 1/2`).
-/

public section

namespace Papers.arxiv_2208_08499

open Finset SimpleGraph

/-! ### 0. $\delta$-Dense Graphs and Extension Counts (`l:lowerbound`, `l:iJG`) -/

/-- A finite simple graph `G` is **$\delta$-dense** if every vertex `v` has degree at least
`(1 - δ) * |V|` (recalled from `SimpleGraph.IsDeltaDense`). -/
abbrev IsDeltaDense {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) : Prop :=
  SimpleGraph.IsDeltaDense G δ

/-- **Partial injective homomorphism extension in $\delta$-dense graphs.** If `G` is $\delta$-dense
(`0 ≤ δ`) and `X ⊆ V(H)`, then every injective homomorphism `φ' : H[X] →g G` extends to at least
`(1 - δ * (v(H) - |X|) * v(H)) * v(G) ^ (v(H) - |X|)` injective homomorphisms `φ : H →g G`
(recalled from `SimpleGraph.card_copy_extend_of_isDeltaDense`). -/
theorem card_copy_extend_of_isDeltaDense {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : IsDeltaDense G δ) (X : Finset W)
    (φ' : (H.induce (X : Set W)).Copy G) :
    (1 - δ * ((Fintype.card W - X.card : ℕ) : ℝ) * (Fintype.card W : ℝ)) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - X.card) ≤
      (Nat.card {φ : H.Copy G // ∀ x : X, φ x.1 = φ' x} : ℝ) :=
  SimpleGraph.card_copy_extend_of_isDeltaDense hδ hG X φ'

/-- **Dense graph injective homomorphism lower bound.** If `G` is $\delta$-dense (`0 ≤ δ`), then
`inj(H, G) ≥ (1 - δ * v(H)²) * v(G) ^ v(H)`
(recalled from `SimpleGraph.mul_pow_le_labelledCopyCount_of_isDeltaDense`). -/
theorem mul_pow_le_labelledCopyCount_of_isDeltaDense {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : IsDeltaDense G δ) :
    (1 - δ * (Fintype.card W : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ (Fintype.card W) ≤
      (G.labelledCopyCount H : ℝ) :=
  SimpleGraph.mul_pow_le_labelledCopyCount_of_isDeltaDense H hδ hG

/-! ### 1. Multiplicative Bernoulli Inequality (`clm:xyp`) -/

/-- **Bernoulli-type product bound (sharp repaired form with `y ≤ 2`).** For reals `0 ≤ x`,
`0 ≤ y ≤ 2`, and `p : ℕ`, `(1 - x) * (1 - y) ^ p ≥ 1 - x - p * y`. -/
theorem one_sub_mul_one_sub_pow_ge {x y : ℝ} (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy2 : y ≤ 2) (p : ℕ) :
    1 - x - (p : ℝ) * y ≤ (1 - x) * (1 - y) ^ p := by
  by_cases hy1 : y ≤ 1
  · induction p generalizing x with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, le_refl]
    | succ p ih =>
      have hxy : 0 ≤ x + y := add_nonneg hx hy0
      have hpow : 0 ≤ (1 - y) ^ p := pow_nonneg (sub_nonneg.mpr hy1) p
      have h1 : 1 - (x + y) - (p : ℝ) * y ≤ (1 - (x + y)) * (1 - y) ^ p := ih hxy
      have h2 : (1 - (x + y)) * (1 - y) ^ p ≤ (1 - x) * (1 - y) * (1 - y) ^ p := by
        refine mul_le_mul_of_nonneg_right ?_ hpow
        nlinarith
      have hrhs : (1 - x) * (1 - y) ^ (p + 1) = (1 - x) * (1 - y) * (1 - y) ^ p := by ring
      have hlhs : 1 - x - ((p + 1 : ℕ) : ℝ) * y = 1 - (x + y) - (p : ℝ) * y := by
        push_cast; ring
      linarith
  · have hy_gt : 1 < y := lt_of_not_ge hy1
    match p with
    | 0 =>
      simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, le_refl]
    | 1 =>
      simp only [Nat.cast_one, one_mul, pow_one]
      nlinarith
    | p + 2 =>
      have habs : |1 - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hpow_abs : |(1 - y) ^ (p + 2)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) habs
      obtain ⟨hpow_ge, hpow_le⟩ := abs_le.mp hpow_abs
      by_cases hx1 : x ≤ 1
      · have hmul : -(1 - x) ≤ (1 - x) * (1 - y) ^ (p + 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hpow_ge (sub_nonneg.mpr hx1)]
        have hpy : (2 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) * y := by
          have hp2 : (2 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 p
          nlinarith
        linarith
      · have hx_gt : 1 < x := lt_of_not_ge hx1
        have hmul : 1 - x ≤ (1 - x) * (1 - y) ^ (p + 2) := by
          have := mul_le_mul_of_nonpos_left hpow_le (sub_nonpos.mpr hx_gt.le)
          linarith
        have hpy : 0 ≤ ((p + 2 : ℕ) : ℝ) * y := by positivity
        linarith

/-! ### 2. Complementary Density and Slice Decomposition -/

private lemma card_coe_set_finset {α : Type*} (X : Finset α)
    [Fintype ↥(X : Set α)] :
    Fintype.card ↥(X : Set α) = X.card := by
  classical
  have heq : Fintype.card ↥(X : Set α) = Fintype.card ↥X :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact heq.trans (Fintype.card_coe X)

private lemma card_indepSet_le_delta {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ : ℝ} (hG : G.IsDeltaDense δ) {A : Finset V} (hAne : A.Nonempty)
    (hA : G.IsIndepSet (A : Set V)) :
    (A.card : ℝ) ≤ δ * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨v, hv⟩ := hAne
  have hsub : G.neighborFinset v ⊆ Finset.univ \ A := by
    intro w hw
    rw [mem_neighborFinset] at hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwA ↦ ?_⟩
    exact hA hv hwA (G.ne_of_adj hw) hw
  have hle : G.degree v ≤ Fintype.card V - A.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hA_le : A.card ≤ Fintype.card V := Finset.card_le_univ A
  have hsum : G.degree v + A.card ≤ Fintype.card V := by omega
  have hr : (G.degree v : ℝ) + (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsum
  linarith [hG v]

private lemma isDeltaDense_induce_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hG : G.IsDeltaDense δ) {A B : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) :
    (G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).IsDeltaDense (2 * δ) ∧
      (1 - 2 * δ) * (Fintype.card V : ℝ) ≤ (((A ∪ B)ᶜ : Finset V).card : ℝ) := by
  classical
  have hA_le := card_indepSet_le_delta hG hAne hA
  have hB_le := card_indepSet_le_delta hG hBne hB
  have hAB_le : ((A ∪ B).card : ℝ) ≤ 2 * δ * (Fintype.card V : ℝ) := by
    have hu : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_le A B
    linarith
  have hAB_sub : (A ∪ B).card ≤ Fintype.card V := Finset.card_le_univ _
  have hV0_ge : (1 - 2 * δ) * (Fintype.card V : ℝ) ≤ (((A ∪ B)ᶜ : Finset V).card : ℝ) := by
    rw [Finset.card_compl]
    have hsub_r : ((Fintype.card V - (A ∪ B).card : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - ((A ∪ B).card : ℝ) := by
      exact_mod_cast Int.ofNat_sub hAB_sub
    linarith
  have hcard_eq : Fintype.card ↥(((A ∪ B)ᶜ : Finset V) : Set V) = ((A ∪ B)ᶜ : Finset V).card :=
    card_coe_set_finset _
  have hV_half : (Fintype.card V : ℝ) ≤
      2 * (Fintype.card ↥(((A ∪ B)ᶜ : Finset V) : Set V) : ℝ) := by
    rw [hcard_eq]
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * δ := by linarith
    have hnn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨fun v ↦ ?_, hV0_ge⟩
  let G₀ := G.induce (((A ∪ B)ᶜ : Finset V) : Set V)
  let nonG₀ : Finset ↥(((A ∪ B)ᶜ : Finset V) : Set V) :=
    Finset.univ.filter fun w ↦ ¬ G₀.Adj v w
  let nonG : Finset V := Finset.univ.filter fun w : V ↦ ¬ G.Adj v.1 w
  have hinj : Function.Injective (fun w : nonG₀ ↦ (⟨w.1.1, by
      have hw := (Finset.mem_filter.mp w.2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩ : nonG)) := fun w₁ w₂ h ↦ by
    have hval : w₁.1.1 = w₂.1.1 := congrArg (fun x : nonG ↦ x.1) h
    exact Subtype.ext (Subtype.ext hval)
  have hnon_le : nonG₀.card ≤ nonG.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hpartG : G.degree v.1 + nonG.card = Fintype.card V := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset v.1 = Finset.univ.filter fun w : V ↦ G.Adj v.1 w := by
      ext w; simp [mem_neighborFinset]
    rw [hnb]
    exact Finset.card_filter_add_card_filter_not _
  have hpartG0 : G₀.degree v + nonG₀.card =
      Fintype.card ↥(((A ∪ B)ᶜ : Finset V) : Set V) := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : G₀.neighborFinset v = Finset.univ.filter fun w ↦ G₀.Adj v w := by
      ext w; simp [mem_neighborFinset]
    rw [hnb, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have hnonG_r : (nonG.card : ℝ) ≤ δ * (Fintype.card V : ℝ) := by
    have h1 : (G.degree v.1 : ℝ) + (nonG.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hpartG
    linarith [hG v.1]
  have hnonG0_r : (nonG₀.card : ℝ) ≤ 2 * δ *
      (Fintype.card ↥(((A ∪ B)ᶜ : Finset V) : Set V) : ℝ) := by
    have h1 : (nonG₀.card : ℝ) ≤ (nonG.card : ℝ) := by exact_mod_cast hnon_le
    nlinarith
  have hsumG0_r : (G₀.degree v : ℝ) + (nonG₀.card : ℝ) =
      (Fintype.card ↥(((A ∪ B)ᶜ : Finset V) : Set V) : ℝ) := by exact_mod_cast hpartG0
  linarith

/-- **Complementary host lower bound.** Lower bound on `inj(H \ S, G \ (A ∪ B))` when `G` is
`δ`-dense and `A, B` are nonempty independent sets. -/
theorem labelledCopyCount_sdiff_ge {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] (H : SimpleGraph W) {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hG : G.IsDeltaDense δ)
    {A B : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V)) (S : Finset W) :
    (1 - 2 * δ * (Fintype.card W : ℝ) ^ 2) *
        (((A ∪ B)ᶜ : Finset V).card : ℝ) ^ (Fintype.card W - S.card) ≤
      ((G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
        (H.induce ((Sᶜ : Finset W) : Set W)) : ℝ) := by
  classical
  have hdense := (isDeltaDense_induce_sdiff hδ0 hδ1 hG hAne hBne hA hB).1
  have hcov := mul_pow_le_labelledCopyCount_of_isDeltaDense (H.induce ((Sᶜ : Finset W) : Set W))
    (by linarith : 0 ≤ 2 * δ) hdense
  have hcard_S : Fintype.card ↥((Sᶜ : Finset W) : Set W) = Fintype.card W - S.card := by
    rw [card_coe_set_finset, Finset.card_compl]
  have hcard_V0 : Fintype.card ↥(((A ∪ B)ᶜ : Finset V) : Set V) = ((A ∪ B)ᶜ : Finset V).card :=
    card_coe_set_finset _
  rw [hcard_S, hcard_V0] at hcov
  have hle_W : ((Fintype.card W - S.card : ℕ) : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast Nat.sub_le (Fintype.card W) S.card
  have hsq : ((Fintype.card W - S.card : ℕ) : ℝ) ^ 2 ≤ (Fintype.card W : ℝ) ^ 2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card W - S.card)]) hle_W
  have hcoef : 1 - 2 * δ * (Fintype.card W : ℝ) ^ 2 ≤
      1 - 2 * δ * ((Fintype.card W - S.card : ℕ) : ℝ) ^ 2 := by nlinarith
  have hpow : 0 ≤ (((A ∪ B)ᶜ : Finset V).card : ℝ) ^ (Fintype.card W - S.card) :=
    pow_nonneg (Nat.cast_nonneg _) _
  exact (mul_le_mul_of_nonneg_right hcoef hpow).trans hcov

/-- Copies of `H` in `G \ c` whose preimage of `A ∪ B` equals `S`. -/
@[expose] def sliceCopy {W V : Type*} [DecidableEq V] {G : SimpleGraph V} (A B : Finset V)
    (c : V) (H : SimpleGraph W) (S : Finset W) : Type _ :=
  {φ : H.Copy (G.induce ({c}ᶜ : Set V)) // ∀ w : W, (φ w).1 ∈ A ∪ B ↔ w ∈ S}

/-- Definitional unfolding of `Papers.arxiv_2208_08499.sliceCopy`. -/
theorem sliceCopy_def {W V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (c : V) (H : SimpleGraph W) (S : Finset W) :
    sliceCopy (G := G) A B c H S =
      {φ : H.Copy (G.induce ({c}ᶜ : Set V)) // ∀ w : W, (φ w).1 ∈ A ∪ B ↔ w ∈ S} := rfl

/-- Signed difference `Δ(S) = |INJ_S(H, G \ a)| - |INJ_S(H, G \ b)|`. -/
@[expose] noncomputable def sliceDelta {W V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (a b : V) (H : SimpleGraph W) (S : Finset W) : ℝ :=
  (Nat.card (sliceCopy (G := G) A B a H S) : ℝ) -
    (Nat.card (sliceCopy (G := G) A B b H S) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2208_08499.sliceDelta`. -/
theorem sliceDelta_def {W V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (a b : V) (H : SimpleGraph W) (S : Finset W) :
    sliceDelta G A B a b H S =
      (Nat.card (sliceCopy (G := G) A B a H S) : ℝ) -
        (Nat.card (sliceCopy (G := G) A B b H S) : ℝ) := rfl

private lemma labelledCopyCount_erase_eq_sum_sliceCopy {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (c : V) (H : SimpleGraph W) :
    (G.induce ({c}ᶜ : Set V)).labelledCopyCount H =
      ∑ S : Finset W, Nat.card (sliceCopy (G := G) A B c H S) := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount]
  let equivCopy : {φ : H →g G.induce ({c}ᶜ : Set V) // Function.Injective φ} ≃
      H.Copy (G.induce ({c}ᶜ : Set V)) :=
    { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
      invFun := fun φ ↦ ⟨φ.1, φ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr equivCopy]
  let π : H.Copy (G.induce ({c}ᶜ : Set V)) → Finset W :=
    fun φ ↦ Finset.univ.filter fun w : W ↦ (φ w).1 ∈ A ∪ B
  have hfib (S : Finset W) :
      {φ : H.Copy (G.induce ({c}ᶜ : Set V)) // π φ = S} ≃ sliceCopy (G := G) A B c H S :=
    { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, fun w ↦ by rw [← hφ]; simp [π]⟩
      invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Finset.ext fun w ↦ by simpa [π] using hφ w⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  exact Finset.sum_congr rfl fun S _ ↦ Nat.card_congr (hfib S)

private lemma sub_labelledCopyCount_eq_sum_sliceDelta {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (a b : V) (H : SimpleGraph W) :
    ((G.induce ({a}ᶜ : Set V)).labelledCopyCount H : ℝ) -
        ((G.induce ({b}ᶜ : Set V)).labelledCopyCount H : ℝ) =
      ∑ S : Finset W, sliceDelta G A B a b H S := by
  rw [labelledCopyCount_erase_eq_sum_sliceCopy G A B a H,
    labelledCopyCount_erase_eq_sum_sliceCopy G A B b H]
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp only [sliceDelta]

private lemma card_sliceCopy_eq_mul {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {c : V} (hc : c ∈ A ∪ B)
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    (H : SimpleGraph W) (S : Finset W) :
    Nat.card (sliceCopy (G := G) A B c H S) =
      (G.induce (((A ∪ B).erase c : Finset V) : Set V)).labelledCopyCount (H.induce (S : Set W)) *
        (G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
          (H.induce ((Sᶜ : Finset W) : Set W)) := by
  classical
  have hcomplete : ∀ x ∈ A ∪ B, ∀ y : V, y ∉ A ∪ B → G.Adj x y := fun x hx y hy ↦ by
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact hAc x hxA y fun h ↦ hy (Finset.mem_union_left B h)
    · exact hBc x hxB y fun h ↦ hy (Finset.mem_union_right A h)
  let U : Set V := ((A ∪ B).erase c : Finset V)
  let V₀ : Set V := (((A ∪ B)ᶜ : Finset V) : Set V)
  let fInv (φ₁ : (H.induce (S : Set W)).Copy (G.induce U))
      (φ₂ : (H.induce ((Sᶜ : Finset W) : Set W)).Copy (G.induce V₀)) (w : W) : ↥({c}ᶜ : Set V) :=
    if hw : w ∈ S then ⟨(φ₁ ⟨w, hw⟩).1, (Finset.mem_erase.mp (φ₁ ⟨w, hw⟩).2).1⟩
    else ⟨(φ₂ ⟨w, Finset.mem_compl.mpr hw⟩).1, fun h ↦
      Finset.mem_compl.mp (φ₂ ⟨w, Finset.mem_compl.mpr hw⟩).2 (h ▸ hc)⟩
  let e : sliceCopy (G := G) A B c H S ≃
      (H.induce (S : Set W)).Copy (G.induce U) ×
        (H.induce ((Sᶜ : Finset W) : Set W)).Copy (G.induce V₀) :=
    { toFun := fun ⟨φ, hφ⟩ ↦
        (⟨{ toFun := fun w ↦ ⟨(φ w.1).1, Finset.mem_erase.mpr ⟨(φ w.1).2, (hφ w.1).mpr w.2⟩⟩
            map_rel' := fun hab ↦ φ.toHom.map_adj hab },
          fun w₁ w₂ hEq ↦ by
            have h1 : (φ w₁.1).1 = (φ w₂.1).1 := congrArg (fun x : ↥U ↦ x.1) hEq
            exact Subtype.ext (φ.injective (Subtype.ext h1))⟩,
         ⟨{ toFun := fun w ↦ ⟨(φ w.1).1, Finset.mem_compl.mpr (mt (hφ w.1).mp
              (Finset.mem_compl.mp w.2))⟩
            map_rel' := fun hab ↦ φ.toHom.map_adj hab },
          fun w₁ w₂ hEq ↦ by
            have h1 : (φ w₁.1).1 = (φ w₂.1).1 := congrArg (fun x : ↥V₀ ↦ x.1) hEq
            exact Subtype.ext (φ.injective (Subtype.ext h1))⟩)
      invFun := fun ⟨φ₁, φ₂⟩ ↦
        ⟨⟨{ toFun := fInv φ₁ φ₂
            map_rel' := by
              intro x y hxy
              by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
              · simp only [fInv, hx, hy, ↓reduceDIte, induce_adj]
                exact φ₁.toHom.map_adj hxy
              · simp only [fInv, hx, hy, ↓reduceDIte, induce_adj]
                have hxAB : (φ₁ ⟨x, hx⟩).1 ∈ A ∪ B := (Finset.mem_erase.mp (φ₁ ⟨x, hx⟩).2).2
                have hy0 : (φ₂ ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ A ∪ B :=
                  Finset.mem_compl.mp (φ₂ ⟨y, Finset.mem_compl.mpr hy⟩).2
                exact hcomplete _ hxAB _ hy0
              · simp only [fInv, hx, hy, ↓reduceDIte, induce_adj]
                have hyAB : (φ₁ ⟨y, hy⟩).1 ∈ A ∪ B := (Finset.mem_erase.mp (φ₁ ⟨y, hy⟩).2).2
                have hx0 : (φ₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ A ∪ B :=
                  Finset.mem_compl.mp (φ₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
                exact (hcomplete _ hyAB _ hx0).symm
              · simp only [fInv, hx, hy, ↓reduceDIte, induce_adj]
                exact φ₂.toHom.map_adj hxy },
          fun x y hEq ↦ by
            have hEq' : (fInv φ₁ φ₂ x).1 = (fInv φ₁ φ₂ y).1 :=
              congrArg (fun p : ↥({c}ᶜ : Set V) ↦ p.1) hEq
            by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
            · simp only [fInv, hx, hy, ↓reduceDIte] at hEq'
              exact congrArg Subtype.val (φ₁.injective (Subtype.ext hEq'))
            · simp only [fInv, hx, hy, ↓reduceDIte] at hEq'
              have hxAB : (φ₁ ⟨x, hx⟩).1 ∈ A ∪ B := (Finset.mem_erase.mp (φ₁ ⟨x, hx⟩).2).2
              have hy0 : (φ₂ ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ A ∪ B :=
                Finset.mem_compl.mp (φ₂ ⟨y, Finset.mem_compl.mpr hy⟩).2
              exact absurd (hEq' ▸ hxAB) hy0
            · simp only [fInv, hx, hy, ↓reduceDIte] at hEq'
              have hyAB : (φ₁ ⟨y, hy⟩).1 ∈ A ∪ B := (Finset.mem_erase.mp (φ₁ ⟨y, hy⟩).2).2
              have hx0 : (φ₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ A ∪ B :=
                Finset.mem_compl.mp (φ₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
              exact absurd (hEq'.symm ▸ hyAB) hx0
            · simp only [fInv, hx, hy, ↓reduceDIte] at hEq'
              exact congrArg Subtype.val (φ₂.injective (Subtype.ext hEq'))⟩,
         fun w ↦ by
           by_cases hw : w ∈ S
           · simp [fInv, hw, (Finset.mem_erase.mp (φ₁ ⟨w, hw⟩).2).2]
           · have hnot : (φ₂ ⟨w, Finset.mem_compl.mpr hw⟩).1 ∉ A ∪ B :=
               Finset.mem_compl.mp (φ₂ ⟨w, Finset.mem_compl.mpr hw⟩).2
             simp [fInv, hw, hnot]⟩
      left_inv := fun ⟨φ, hφ⟩ ↦ by
        apply Subtype.ext; apply Copy.ext; intro w; apply Subtype.ext
        by_cases hw : w ∈ S <;> simp [fInv]
      right_inv := fun ⟨φ₁, φ₂⟩ ↦ by
        refine Prod.ext (Copy.ext fun w ↦ Subtype.ext ?_) (Copy.ext fun w ↦ Subtype.ext ?_)
        · simp [fInv]
        · have hw : w.1 ∉ S := Finset.mem_compl.mp w.2
          simp [fInv, hw] }
  rw [Nat.card_congr e, Nat.card_prod]
  simp only [← card_injective_hom_eq_labelledCopyCount]
  congr 1 <;> exact Nat.card_congr
    { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
      invFun := fun φ ↦ ⟨φ.1, φ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma labelledCopyCount_bot_eq_descFactorial {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph V) :
    G.labelledCopyCount (⊥ : SimpleGraph W) = (Fintype.card V).descFactorial (Fintype.card W) := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount]
  let e : {φ : (⊥ : SimpleGraph W) →g G // Function.Injective φ} ≃ (W ↪ V) :=
    { toFun := fun φ ↦ ⟨φ.1, φ.2⟩
      invFun := fun f ↦ ⟨⟨f, fun h ↦ False.elim h⟩, f.injective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]

private lemma sliceDelta_eq_zero_of_isIndepSet {W V : Type*} [Finite W] [Finite V]
    [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    (H : SimpleGraph W) {S : Finset W} (hS : H.IsIndepSet (S : Set W)) :
    sliceDelta G A B a b H S = 0 := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  have hind : H.induce (S : Set W) = ⊥ := by
    ext x y
    simp only [induce_adj, bot_adj, iff_false]
    exact fun hadj ↦ hS x.2 y.2 (H.ne_of_adj hadj) hadj
  have haU : a ∈ A ∪ B := Finset.mem_union_left B ha
  have hbU : b ∈ A ∪ B := Finset.mem_union_right A hb
  have hca : Nat.card (sliceCopy (G := G) A B a H S) =
      ((A ∪ B).card - 1).descFactorial S.card *
        (G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
          (H.induce ((Sᶜ : Finset W) : Set W)) := by
    rw [card_sliceCopy_eq_mul haU hAc hBc, hind, labelledCopyCount_bot_eq_descFactorial,
      card_coe_set_finset, Finset.card_erase_of_mem haU, card_coe_set_finset]
  have hcb : Nat.card (sliceCopy (G := G) A B b H S) =
      ((A ∪ B).card - 1).descFactorial S.card *
        (G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
          (H.induce ((Sᶜ : Finset W) : Set W)) := by
    rw [card_sliceCopy_eq_mul hbU hAc hBc, hind, labelledCopyCount_bot_eq_descFactorial,
      card_coe_set_finset, Finset.card_erase_of_mem hbU, card_coe_set_finset]
  rw [sliceDelta, hca, hcb, sub_self]

private lemma labelledCopyCount_top_two_completeBipartite {α β : Type*} [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) =
      2 * Fintype.card α * Fintype.card β := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount]
  let toProd (φ : {φ : (⊤ : SimpleGraph (Fin 2)) →g completeBipartiteGraph α β //
      Function.Injective φ}) : Bool × α × β :=
    if h0 : (φ.1 0).isLeft then
      (false, (φ.1 0).getLeft h0, (φ.1 1).getRight (by
        have hadj := φ.1.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
        cases hA : φ.1 0 <;> cases hB : φ.1 1 <;> simp_all))
    else
      (true, (φ.1 1).getLeft (by
        have hadj := φ.1.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
        cases hA : φ.1 0 <;> cases hB : φ.1 1 <;> simp_all),
        (φ.1 0).getRight (by cases hA : φ.1 0 <;> simp_all))
  let ofProd (p : Bool × α × β) :
      {φ : (⊤ : SimpleGraph (Fin 2)) →g completeBipartiteGraph α β // Function.Injective φ} :=
    ⟨{ toFun := fun i ↦ if p.1 then if i = 0 then .inr p.2.2 else .inl p.2.1
          else if i = 0 then .inl p.2.1 else .inr p.2.2
       map_rel' := by
         intro i j hij
         rcases p with ⟨b, x, y⟩
         fin_cases i <;> fin_cases j <;> cases b <;> simp at hij ⊢ },
     fun i j h ↦ by
       rcases p with ⟨b, x, y⟩
       fin_cases i <;> fin_cases j <;> cases b <;> simp at h ⊢⟩
  have hleft : Function.LeftInverse ofProd toProd := fun φ ↦ by
    apply Subtype.ext; ext i
    have hadj := φ.1.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    by_cases h0 : (φ.1 0).isLeft
    · dsimp only [ofProd, toProd]
      rw [dite_eq_left h0]
      fin_cases i <;> simp [Sum.inl_getLeft, Sum.inr_getRight]
    · dsimp only [ofProd, toProd]
      rw [dite_eq_right h0]
      fin_cases i <;> simp [Sum.inl_getLeft, Sum.inr_getRight]
  have hright : Function.RightInverse ofProd toProd := fun ⟨b, x, y⟩ ↦ by
    cases b <;> simp [ofProd, toProd]
  let e : {φ : (⊤ : SimpleGraph (Fin 2)) →g completeBipartiteGraph α β // Function.Injective φ} ≃
      Bool × α × β := ⟨toProd, ofProd, hleft, hright⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, mul_assoc]

private lemma labelledCopyCount_bipartite_edge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    (G.induce ((A ∪ B : Finset V) : Set V)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) =
      2 * A.card * B.card := by
  classical
  let eV : ↥(A ∪ B : Finset V) ≃ ↥A ⊕ ↥B :=
    { toFun := fun v ↦
        if hv : v.1 ∈ A then .inl ⟨v.1, hv⟩
        else .inr ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left B x.2⟩)
        (fun y ↦ ⟨y.1, Finset.mem_union_right A y.2⟩)
      left_inv := fun v ↦ by
        by_cases hv : v.1 ∈ A
        · simp [hv]
        · simp [hv]
      right_inv := by
        rintro (x | y)
        · dsimp only [Sum.elim_inl]; simp [x.2]
        · have hy : y.1 ∉ A := Finset.disjoint_right.mp hdisj y.2
          dsimp only [Sum.elim_inr]; simp [hy] }
  let iso : G.induce ((A ∪ B : Finset V) : Set V) ≃g completeBipartiteGraph ↥A ↥B :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        dsimp only [eV]
        simp only [Equiv.coe_fn_mk]
        by_cases hu : u.1 ∈ A <;> by_cases hv : v.1 ∈ A
        · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isLeft_inl,
            Sum.isRight_inl, Bool.false_eq_true, and_false, false_and, or_self, induce_adj,
            false_iff]
          exact fun hadj ↦ hA hu hv (G.ne_of_adj hadj) hadj
        · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isLeft_inl,
            Sum.isRight_inr, Sum.isRight_inl, Sum.isLeft_inr, Bool.false_eq_true, and_self,
            or_false, induce_adj, true_iff]
          exact hAB u.1 hu v.1 ((Finset.mem_union.mp v.2).resolve_left hv)
        · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isLeft_inr,
            Sum.isRight_inl, Sum.isRight_inr, Sum.isLeft_inl, Bool.false_eq_true,
            and_self, false_or, induce_adj, true_iff]
          exact (hAB v.1 hv u.1 ((Finset.mem_union.mp u.2).resolve_left hu)).symm
        · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, Sum.isLeft_inr,
            Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, induce_adj,
            false_iff]
          exact fun hadj ↦ hB ((Finset.mem_union.mp u.2).resolve_left hu)
            ((Finset.mem_union.mp v.2).resolve_left hv) (G.ne_of_adj hadj) hadj }
  rw [labelledCopyCount_iso_congr iso .refl, labelledCopyCount_top_two_completeBipartite,
    Fintype.card_coe, Fintype.card_coe]

private lemma sliceDelta_of_adj {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) (hB1 : 1 ≤ B.card)
    (H : SimpleGraph W) {u v : W} (huv : H.Adj u v) :
    sliceDelta G A B a b H {u, v} =
      2 * ((A.card : ℝ) - (B.card : ℝ)) *
        ((G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
          (H.induce ((({u, v} : Finset W)ᶜ : Finset W) : Set W)) : ℝ) := by
  classical
  have hu_ne_v : u ≠ v := H.ne_of_adj huv
  let eH : H.induce (({u, v} : Finset W) : Set W) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv :=
        { toFun := fun x ↦ if x.1 = u then 0 else 1
          invFun := fun i ↦ if i = 0 then ⟨u, Finset.mem_insert_self u {v}⟩
            else ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
          left_inv := fun x ↦ by
            rcases Finset.mem_insert.mp x.2 with h | h
            · apply Subtype.ext; simp [h]
            · apply Subtype.ext; simp [Finset.mem_singleton.mp h, hu_ne_v.symm]
          right_inv := fun i ↦ by fin_cases i <;> simp [hu_ne_v.symm] }
      map_rel_iff' := fun {x y} ↦ by
        rcases Finset.mem_insert.mp x.2 with hx | hx <;>
          rcases Finset.mem_insert.mp y.2 with hy | hy
        · simp [hx, hy]
        · have hy' := Finset.mem_singleton.mp hy
          simp [hx, hy', huv, hu_ne_v.symm]
        · have hx' := Finset.mem_singleton.mp hx
          simp [hx', hy, huv.symm, hu_ne_v.symm]
        · have hx' := Finset.mem_singleton.mp hx
          have hy' := Finset.mem_singleton.mp hy
          simp [hx', hy'] }
  have haU : a ∈ A ∪ B := Finset.mem_union_left B ha
  have hbU : b ∈ A ∪ B := Finset.mem_union_right A hb
  have hAe_eq : (A ∪ B).erase a = A.erase a ∪ B := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, hxA | hxB⟩
      · exact .inl ⟨hne, hxA⟩
      · exact .inr hxB
    · rintro (⟨hne, hxA⟩ | hxB)
      · exact ⟨hne, .inl hxA⟩
      · exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ ha) hxB, .inr hxB⟩
  have hBe_eq : (A ∪ B).erase b = A ∪ B.erase b := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, hxA | hxB⟩
      · exact .inl hxA
      · exact .inr ⟨hne, hxB⟩
    · rintro (hxA | ⟨hne, hxB⟩)
      · exact ⟨fun h ↦ Finset.disjoint_right.mp hdisj (h ▸ hb) hxA, .inl hxA⟩
      · exact ⟨hne, .inr hxB⟩
  have hcnt_a :
      (G.induce (((A ∪ B).erase a : Finset V) : Set V)).labelledCopyCount
        (H.induce (({u, v} : Finset W) : Set W)) = 2 * (A.card - 1) * B.card := by
    have hdisj' : Disjoint (A.erase a) B := hdisj.mono_left (Finset.erase_subset a A)
    have hA' : G.IsIndepSet ((A.erase a : Finset V) : Set V) :=
      fun x hx y hy ↦ hA (Finset.erase_subset a A hx) (Finset.erase_subset a A hy)
    have hAB' : ∀ x ∈ A.erase a, ∀ y ∈ B, G.Adj x y := fun x hx y hy ↦
      hAc x (Finset.erase_subset a A hx) y (Finset.disjoint_right.mp hdisj hy)
    have hlab := labelledCopyCount_bipartite_edge hdisj' hA' hB hAB'
    have hiso : G.induce (((A ∪ B).erase a : Finset V) : Set V) ≃g
        G.induce ((A.erase a ∪ B : Finset V) : Set V) := by
      rw [hAe_eq]
    rw [labelledCopyCount_iso_congr hiso eH, hlab, Finset.card_erase_of_mem ha]
  have hcnt_b :
      (G.induce (((A ∪ B).erase b : Finset V) : Set V)).labelledCopyCount
        (H.induce (({u, v} : Finset W) : Set W)) = 2 * A.card * (B.card - 1) := by
    have hdisj' : Disjoint A (B.erase b) := hdisj.mono_right (Finset.erase_subset b B)
    have hB' : G.IsIndepSet ((B.erase b : Finset V) : Set V) :=
      fun x hx y hy ↦ hB (Finset.erase_subset b B hx) (Finset.erase_subset b B hy)
    have hAB' : ∀ x ∈ A, ∀ y ∈ B.erase b, G.Adj x y := fun x hx y hy ↦
      hAc x hx y (Finset.disjoint_right.mp hdisj (Finset.erase_subset b B hy))
    have hlab := labelledCopyCount_bipartite_edge hdisj' hA hB' hAB'
    have hiso : G.induce (((A ∪ B).erase b : Finset V) : Set V) ≃g
        G.induce ((A ∪ B.erase b : Finset V) : Set V) := by
      rw [hBe_eq]
    rw [labelledCopyCount_iso_congr hiso eH, hlab, Finset.card_erase_of_mem hb]
  have hA1 : 1 ≤ A.card := hB1.trans hAB
  rw [sliceDelta, card_sliceCopy_eq_mul haU hAc hBc, card_sliceCopy_eq_mul hbU hAc hBc,
    hcnt_a, hcnt_b]
  push_cast
  have hA_cast : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub hA1
  have hB_cast : ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub hB1
  rw [hA_cast, hB_cast]
  ring

private lemma sliceDelta_edge_ge_of_bounds {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H ≠ ⊥) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) (hB1 : 1 ≤ B.card)
    (hG_dense : G.IsDeltaDense δ) {M : ℝ} (hM : 0 ≤ M)
    (hG0_ge : (1 - 2 * δ) * M ≤ (((A ∪ B)ᶜ : Finset V).card : ℝ))
    {e : Sym2 W} (he : e ∈ H.edgeFinset) :
    2 * ((A.card : ℝ) - (B.card : ℝ)) *
        (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) ≤
      sliceDelta G A B a b H e.toFinset := by
  classical
  obtain ⟨u₀, v₀, hu₀v₀⟩ := ne_bot_iff_exists_adj.mp hH
  have hW2 : 2 ≤ Fintype.card W := by
    have hcard : ({u₀, v₀} : Finset W).card = 2 := Finset.card_pair (H.ne_of_adj hu₀v₀)
    exact hcard ▸ Finset.card_le_univ _
  have hAB_r : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAB
  have hMpow_nonneg : 0 ≤ M ^ (Fintype.card W - 2) := pow_nonneg hM _
  induction e using Sym2.ind with | _ u v =>
  have huv : H.Adj u v := mem_edgeFinset.mp he
  have hne : u ≠ v := H.ne_of_adj huv
  have hto : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_toFinset]
  rw [hto, sliceDelta_of_adj hdisj hA hB hAc hBc ha hb hAB hB1 H huv]
  by_cases hneg : 1 - 2 * δ * (Fintype.card W : ℝ) ^ 2 ≤ 0
  · have hW_le : (Fintype.card W : ℝ) ^ 2 ≤ (Fintype.card W : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (Fintype.card W : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card W)
      nlinarith [sq_nonneg (Fintype.card W : ℝ)]
    have hneg3 : 1 - 2 * δ * (Fintype.card W : ℝ) ^ 3 ≤ 0 := by nlinarith
    have hLHS_le : 2 * ((A.card : ℝ) - (B.card : ℝ)) *
        (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg3)
        hMpow_nonneg
    have hRHS_nn : 0 ≤ 2 * ((A.card : ℝ) - (B.card : ℝ)) *
        ((G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
          (H.induce ((({u, v} : Finset W)ᶜ : Finset W) : Set W)) : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    exact hLHS_le.trans hRHS_nn
  · push Not at hneg
    have hsdiff := labelledCopyCount_sdiff_ge H hδ0.le hδ1 hG_dense ⟨a, ha⟩ ⟨b, hb⟩ hA hB {u, v}
    rw [Finset.card_pair hne] at hsdiff
    have hpow_le : ((1 - 2 * δ) * M) ^ (Fintype.card W - 2) ≤
        (((A ∪ B)ᶜ : Finset V).card : ℝ) ^ (Fintype.card W - 2) :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hM) hG0_ge _
    have hmul_le : (1 - 2 * δ * (Fintype.card W : ℝ) ^ 2) *
        ((1 - 2 * δ) * M) ^ (Fintype.card W - 2) ≤
        ((G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
          (H.induce ((({u, v} : Finset W)ᶜ : Finset W) : Set W)) : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow_le hneg.le).trans hsdiff
    have hber := one_sub_mul_one_sub_pow_ge (x := 2 * δ * (Fintype.card W : ℝ) ^ 2) (y := 2 * δ)
      (by positivity) (by linarith) (by linarith) (Fintype.card W - 2)
    have hW_cube : (Fintype.card W : ℝ) ^ 2 + ((Fintype.card W - 2 : ℕ) : ℝ) ≤
        (Fintype.card W : ℝ) ^ 3 := by
      have hW3 : Fintype.card W ^ 3 = Fintype.card W ^ 2 * Fintype.card W := by ring
      have h2W : 2 * Fintype.card W ^ 2 ≤ Fintype.card W ^ 3 := by nlinarith
      have hW_le2 : Fintype.card W - 2 ≤ Fintype.card W ^ 2 := by
        have := Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card W)
        omega
      have hW_nat : Fintype.card W ^ 2 + (Fintype.card W - 2) ≤ Fintype.card W ^ 3 := by omega
      exact_mod_cast hW_nat
    have hcoef : 1 - 2 * δ * (Fintype.card W : ℝ) ^ 3 ≤
        (1 - 2 * δ * (Fintype.card W : ℝ) ^ 2) * (1 - 2 * δ) ^ (Fintype.card W - 2) := by
      nlinarith [hber]
    have hstep : (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) ≤
        ((G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
          (H.induce ((({u, v} : Finset W)ᶜ : Finset W) : Set W)) : ℝ) := by
      calc (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2)
          ≤ ((1 - 2 * δ * (Fintype.card W : ℝ) ^ 2) * (1 - 2 * δ) ^ (Fintype.card W - 2)) *
              M ^ (Fintype.card W - 2) := mul_le_mul_of_nonneg_right hcoef hMpow_nonneg
        _ = (1 - 2 * δ * (Fintype.card W : ℝ) ^ 2) *
              ((1 - 2 * δ) * M) ^ (Fintype.card W - 2) := by rw [mul_pow]; ring
        _ ≤ ((G.induce (((A ∪ B)ᶜ : Finset V) : Set V)).labelledCopyCount
              (H.induce ((({u, v} : Finset W)ᶜ : Finset W) : Set W)) : ℝ) := hmul_le
    nlinarith

private lemma sum_sliceDelta_le_two_eq_sum_edgeFinset {W V : Type*} [Fintype W] [Finite V]
    [DecidableEq W] [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A B : Finset V}
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ S.card ≤ 2), sliceDelta G A B a b H S =
      ∑ e ∈ H.edgeFinset, sliceDelta G A B a b H e.toFinset := by
  classical
  let nonInd := (Finset.univ.filter fun S : Finset W ↦ S.card ≤ 2).filter
    fun S : Finset W ↦ ¬ H.IsIndepSet (S : Set W)
  have hsum_split :
      ∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ S.card ≤ 2), sliceDelta G A B a b H S =
        ∑ S ∈ nonInd, sliceDelta G A B a b H S := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun S : Finset W ↦ S.card ≤ 2)
      (fun S : Finset W ↦ ¬ H.IsIndepSet (S : Set W))]
    have hzero : ∑ S ∈ (Finset.univ.filter fun S : Finset W ↦ S.card ≤ 2).filter
        (fun S : Finset W ↦ ¬¬ H.IsIndepSet (S : Set W)), sliceDelta G A B a b H S = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by
        have hind := not_not.mp (Finset.mem_filter.mp hS).2
        exact sliceDelta_eq_zero_of_isIndepSet ha hb hAc hBc H hind
    rw [hzero, add_zero]
  have hsum_bij :
      ∑ e ∈ H.edgeFinset, sliceDelta G A B a b H e.toFinset =
        ∑ S ∈ nonInd, sliceDelta G A B a b H S := by
    refine Finset.sum_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      have huv : H.Adj u v := mem_edgeFinset.mp he
      have hne : u ≠ v := H.ne_of_adj huv
      have hto : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_toFinset]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hto, Finset.card_pair hne]
      · intro hind
        have huS : u ∈ (s(u, v).toFinset : Set W) := by
          rw [hto]; exact Finset.mem_coe.mpr (Finset.mem_insert_self u {v})
        have hvS : v ∈ (s(u, v).toFinset : Set W) := by
          rw [hto]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        exact hind huS hvS hne huv
    · intro e₁ he₁ e₂ _h2 hEq
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have h1 : (s(u₁, v₁) : Sym2 W).toFinset = {u₁, v₁} := by ext x; simp [Sym2.mem_toFinset]
      have h2 : (s(u₂, v₂) : Sym2 W).toFinset = {u₂, v₂} := by ext x; simp [Sym2.mem_toFinset]
      rw [h1, h2] at hEq
      have hu1 : u₁ ∈ ({u₂, v₂} : Finset W) := hEq ▸ Finset.mem_insert_self u₁ {v₁}
      have hv1 : v₁ ∈ ({u₂, v₂} : Finset W) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      have hne1 : u₁ ≠ v₁ := H.ne_of_adj (mem_edgeFinset.mp he₁)
      rcases Finset.mem_insert.mp hu1 with rfl | hu1'
      · rcases Finset.mem_insert.mp hv1 with h | hv1'
        · exact absurd h.symm hne1
        · rw [Finset.mem_singleton.mp hv1']
      · have h_u1 : u₁ = v₂ := Finset.mem_singleton.mp hu1'
        subst h_u1
        rcases Finset.mem_insert.mp hv1 with rfl | hv1'
        · exact Sym2.eq_swap
        · exact absurd (Finset.mem_singleton.mp hv1').symm hne1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_filter] at hS
      obtain ⟨⟨_, hcard⟩, hnind⟩ := hS
      simp only [IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall, not_not] at hnind
      obtain ⟨u, hu, v, hv, hne, huv⟩ := hnind
      have hsub : ({u, v} : Finset W) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hu
        · rw [Finset.mem_singleton.mp hx']; exact hv
      have hEq : S = {u, v} := (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hne]; exact hcard)).symm
      refine ⟨s(u, v), mem_edgeFinset.mpr huv, ?_⟩
      ext x; rw [hEq]; simp [Sym2.mem_toFinset]
  exact hsum_split.trans hsum_bij.symm

private lemma sum_delta_card_le_two_ge_of_bounds {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H ≠ ⊥) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) (hB1 : 1 ≤ B.card)
    (hG_dense : G.IsDeltaDense δ)
    {M : ℝ} (hM : 0 ≤ M)
    (hG0_ge : (1 - 2 * δ) * M ≤ (((A ∪ B)ᶜ : Finset V).card : ℝ)) :
    2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
        (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ S.card ≤ 2), sliceDelta G A B a b H S := by
  classical
  rw [sum_sliceDelta_le_two_eq_sum_edgeFinset hAc hBc ha hb]
  calc 2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
          (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2)
      = ∑ _e ∈ H.edgeFinset, 2 * ((A.card : ℝ) - (B.card : ℝ)) *
          (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ e ∈ H.edgeFinset, sliceDelta G A B a b H e.toFinset :=
        Finset.sum_le_sum fun _ he ↦
          sliceDelta_edge_ge_of_bounds hH hδ0 hδ1 hdisj hA hB hAc hBc ha hb hAB hB1 hG_dense hM
            hG0_ge he

/-- **Small-slice lower bound for subsets of size at most 2.** -/
theorem sum_delta_card_le_two_ge {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDeltaDense δ)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) (hB1 : 1 ≤ B.card) :
    2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
        (1 - 2 * δ * (Fintype.card W : ℝ) ^ 3) * (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ S.card ≤ 2), sliceDelta G A B a b H S :=
  sum_delta_card_le_two_ge_of_bounds hH hδ0 hδ1 hdisj hA hB hAc hBc ha hb hAB hB1 hG
    (Nat.cast_nonneg _) (isDeltaDense_induce_sdiff hδ0.le hδ1 hG ⟨a, ha⟩ ⟨b, hb⟩ hA hB).2

/-! ### 3. Large-Slice Injection and Bound (`clm:DeltaS3`) -/

private structure SwapInvolution {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (a b : V) where
  A' : Finset V
  a_mem : a ∈ A'
  A'_sub : A' ⊆ A
  A'_card : A'.card = B.card
  ι : V → V
  ι_inv : ∀ v : V, ι (ι v) = v
  ι_inj : Function.Injective ι
  ι_a : ι a = b
  ι_adj : ∀ {u v : V}, u ∉ A \ A' → v ∉ A \ A' → G.Adj u v → G.Adj (ι u) (ι v)
  ι_mem_AB : ∀ {v : V}, v ∉ A \ A' → (ι v ∈ A ∪ B ↔ v ∈ A ∪ B)

private noncomputable def mkSwapInvolution {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) : SwapInvolution G A B a b := by
  classical
  have hAe_card : B.card - 1 ≤ (A.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  let hA₀_spec := Finset.exists_subset_card_eq hAe_card
  let A₀ : Finset V := hA₀_spec.choose
  have hA₀_sub : A₀ ⊆ A.erase a := hA₀_spec.choose_spec.1
  have hA₀_card : A₀.card = B.card - 1 := hA₀_spec.choose_spec.2
  let A' : Finset V := insert a A₀
  have ha_not_A0 : a ∉ A₀ := fun h ↦ (Finset.mem_erase.mp (hA₀_sub h)).1 rfl
  have hA'_sub : A' ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨ha, hA₀_sub.trans (Finset.erase_subset a A)⟩
  have hB1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
  have hA'_card : A'.card = B.card := by
    rw [Finset.card_insert_of_notMem ha_not_A0, hA₀_card]; omega
  have ha_A' : a ∈ A' := Finset.mem_insert_self a A₀
  have hcard_er : Fintype.card ↥(A'.erase a) = Fintype.card ↥(B.erase b) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem ha_A',
      Finset.card_erase_of_mem hb, hA'_card]
  let e₀ : ↥(A'.erase a) ≃ ↥(B.erase b) := Fintype.equivOfCardEq hcard_er
  let σ : ↥A' ≃ ↥B :=
    { toFun := fun x ↦
        if hx : x.1 = a then ⟨b, hb⟩
        else ⟨(e₀ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1,
          Finset.erase_subset b B (e₀ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩
      invFun := fun y ↦
        if hy : y.1 = b then ⟨a, ha_A'⟩
        else ⟨(e₀.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
          Finset.erase_subset a A' (e₀.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
      left_inv := fun x ↦ by
        by_cases hx : x.1 = a
        · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
        · have he0_ne : (e₀ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1 ≠ b :=
            (Finset.mem_erase.mp (e₀ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2).1
          simp only [hx, ↓reduceDIte, he0_ne]
          have hval : (e₀.symm ⟨(e₀ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1,
              Finset.mem_erase.mpr ⟨he0_ne,
                Finset.erase_subset b B (e₀ ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2⟩⟩).1 =
              x.1 :=
            congrArg (fun p : ↥(A'.erase a) ↦ p.1)
              (e₀.symm_apply_apply ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩)
          exact Subtype.ext hval
      right_inv := fun y ↦ by
        by_cases hy : y.1 = b
        · simp only [hy, ↓reduceDIte]; exact Subtype.ext hy.symm
        · have he0_ne : (e₀.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ a :=
            (Finset.mem_erase.mp (e₀.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2).1
          simp only [hy, ↓reduceDIte, he0_ne]
          have hval : (e₀ ⟨(e₀.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
              Finset.mem_erase.mpr ⟨he0_ne,
                Finset.erase_subset a A' (e₀.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩⟩).1 =
              y.1 :=
            congrArg (fun p : ↥(B.erase b) ↦ p.1)
              (e₀.apply_symm_apply ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩)
          exact Subtype.ext hval }
  have hσa : (σ ⟨a, ha_A'⟩).1 = b := by simp [σ]
  let ι : V → V := fun v ↦
    if hvA : v ∈ A' then (σ ⟨v, hvA⟩).1
    else if hvB : v ∈ B then (σ.symm ⟨v, hvB⟩).1
    else v
  have hι_mem_B {v : V} (hv : v ∈ A') : ι v ∈ B := by
    simp only [ι, hv, ↓reduceDIte]; exact (σ ⟨v, hv⟩).2
  have hι_mem_A' {v : V} (hv : v ∈ B) : ι v ∈ A' := by
    have hv' : v ∉ A' := fun h ↦ Finset.disjoint_left.mp hdisj (hA'_sub h) hv
    simp only [ι, hv', ↓reduceDIte, hv]; exact (σ.symm ⟨v, hv⟩).2
  have hι_inv (v : V) : ι (ι v) = v := by
    by_cases hvA : v ∈ A'
    · have hBmem : ι v ∈ B := hι_mem_B hvA
      have hnotA' : ι v ∉ A' := fun h ↦ Finset.disjoint_left.mp hdisj (hA'_sub h) hBmem
      have h1 : ι v = (σ ⟨v, hvA⟩).1 := by simp [ι, hvA]
      have h2 : ι (ι v) = (σ.symm ⟨ι v, hBmem⟩).1 := by simp [ι, hnotA', hBmem]
      have h3 : (⟨ι v, hBmem⟩ : ↥B) = σ ⟨v, hvA⟩ := Subtype.ext h1
      rw [h2]; exact congrArg Subtype.val (σ.symm_apply_eq.mpr h3)
    · by_cases hvB : v ∈ B
      · have hA'mem : ι v ∈ A' := hι_mem_A' hvB
        have h1 : ι v = (σ.symm ⟨v, hvB⟩).1 := by simp [ι, hvA, hvB]
        have h2 : ι (ι v) = (σ ⟨ι v, hA'mem⟩).1 := by simp [ι, hA'mem]
        have h3 : σ.symm ⟨v, hvB⟩ = ⟨ι v, hA'mem⟩ := Subtype.ext h1.symm
        rw [h2]; exact congrArg Subtype.val (σ.eq_symm_apply.mp h3.symm)
      · simp [ι, hvA, hvB]
  have hι_inj : Function.Injective ι := fun u v h ↦ by
    have h2 := congrArg ι h; rwa [hι_inv, hι_inv] at h2
  have hι_a : ι a = b := by simp [ι, ha_A', hσa]
  have hι_adj : ∀ {u v : V}, u ∉ A \ A' → v ∉ A \ A' → G.Adj u v → G.Adj (ι u) (ι v) := by
    intro u v hu hv huv
    have hnot_AA' : ∀ x : V, x ∉ A \ A' → x ∈ A' ∨ x ∈ B ∨ x ∉ A ∪ B := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · left; by_contra hxA'; exact hx (Finset.mem_sdiff.mpr ⟨hxA, hxA'⟩)
      · by_cases hxB : x ∈ B
        · right; left; exact hxB
        · right; right; simp [hxA, hxB]
    have hAB_adj : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := fun x hx y hy ↦
      hAc x hx y (Finset.disjoint_right.mp hdisj hy)
    have hA'0_adj : ∀ x ∈ A', ∀ y : V, y ∉ A ∪ B → G.Adj x y := fun x hx y hy ↦
      hAc x (hA'_sub hx) y fun h ↦ hy (Finset.mem_union_left B h)
    have hB0_adj : ∀ x ∈ B, ∀ y : V, y ∉ A ∪ B → G.Adj x y := fun x hx y hy ↦
      hBc x hx y fun h ↦ hy (Finset.mem_union_right A h)
    have hfix : ∀ x : V, x ∉ A ∪ B → ι x = x := fun x hx ↦ by
      have hxA' : x ∉ A' := fun h ↦ hx (Finset.mem_union_left B (hA'_sub h))
      have hxB : x ∉ B := fun h ↦ hx (Finset.mem_union_right A h)
      simp [ι, hxA', hxB]
    rcases hnot_AA' u hu with huA' | huB | hu0 <;>
      rcases hnot_AA' v hv with hvA' | hvB | hv0
    · exact absurd huv (fun h ↦ hA (hA'_sub huA') (hA'_sub hvA') (G.ne_of_adj h) h)
    · exact (hAB_adj _ (hA'_sub (hι_mem_A' hvB)) _ (hι_mem_B huA')).symm
    · rw [hfix v hv0]; exact hB0_adj _ (hι_mem_B huA') v hv0
    · exact hAB_adj _ (hA'_sub (hι_mem_A' huB)) _ (hι_mem_B hvA')
    · exact absurd huv (fun h ↦ hB huB hvB (G.ne_of_adj h) h)
    · rw [hfix v hv0]; exact hA'0_adj _ (hι_mem_A' huB) v hv0
    · rw [hfix u hu0]; exact (hB0_adj _ (hι_mem_B hvA') u hu0).symm
    · rw [hfix u hu0]; exact (hA'0_adj _ (hι_mem_A' hvB) u hu0).symm
    · rw [hfix u hu0, hfix v hv0]; exact huv
  have hι_mem_AB : ∀ {v : V}, v ∉ A \ A' → (ι v ∈ A ∪ B ↔ v ∈ A ∪ B) := by
    intro v hv
    by_cases hvA' : v ∈ A'
    · simp [hι_mem_B hvA', hA'_sub hvA']
    · by_cases hvB : v ∈ B
      · simp [hA'_sub (hι_mem_A' hvB), hvB]
      · have hvA : v ∉ A := fun h ↦ hv (Finset.mem_sdiff.mpr ⟨h, hvA'⟩)
        simp [ι, hvA', hvB, hvA]
  exact ⟨A', ha_A', hA'_sub, hA'_card, ι, hι_inv, hι_inj, hι_a, hι_adj, hι_mem_AB⟩

private lemma sliceDelta_ge_neg_bad {W V : Type*} [Finite W] [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {a b : V} (sd : SwapInvolution G A B a b)
    (H : SimpleGraph W) (S : Finset W) :
    -(Nat.card {φ : sliceCopy (G := G) A B b H S //
        (∃ w : W, (φ.1 w).1 = a) ∧ ∃ w : W, (φ.1 w).1 ∈ A \ sd.A'} : ℝ) ≤
      sliceDelta G A B a b H S := by
  classical
  let Good := {φ : sliceCopy (G := G) A B b H S //
    (∀ w : W, (φ.1 w).1 ≠ a) ∨ ∀ w : W, (φ.1 w).1 ∉ A \ sd.A'}
  let Bad := {φ : sliceCopy (G := G) A B b H S //
    (∃ w : W, (φ.1 w).1 = a) ∧ ∃ w : W, (φ.1 w).1 ∈ A \ sd.A'}
  have : Finite Good := Finite.of_injective (fun ψ ↦ (⇑ψ.1.1 : W → ↥({b}ᶜ : Set V)))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Subtype.ext (Copy.ext (congrFun h))))
  have : Finite Bad := Finite.of_injective (fun ψ ↦ (⇑ψ.1.1 : W → ↥({b}ᶜ : Set V)))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Subtype.ext (Copy.ext (congrFun h))))
  have : Finite (sliceCopy (G := G) A B a H S) :=
    Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → ↥({a}ᶜ : Set V)))
      (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  let e : sliceCopy (G := G) A B b H S ≃ Good ⊕ Bad :=
    { toFun := fun φ ↦
        if h : (∀ w, (φ.1 w).1 ≠ a) ∨ ∀ w, (φ.1 w).1 ∉ A \ sd.A' then .inl ⟨φ, h⟩
        else .inr ⟨φ, by push Not at h; exact h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun φ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := by
        rintro (⟨φ, h⟩ | ⟨φ, h⟩)
        · exact dite_eq_left h
        · exact dite_eq_right (by push Not; exact h) }
  have hpart : Nat.card (sliceCopy (G := G) A B b H S) ≤ Nat.card Good + Nat.card Bad := by
    rw [Nat.card_congr e, Nat.card_sum]
  let toA (φ : Good) : sliceCopy (G := G) A B a H S :=
    if hnoa : ∀ w : W, (φ.1.1 w).1 ≠ a then
      ⟨⟨{ toFun := fun w ↦ ⟨(φ.1.1 w).1, hnoa w⟩
          map_rel' := fun hab ↦ φ.1.1.toHom.map_adj hab },
        fun x y hEq ↦ φ.1.1.injective (Subtype.ext
          (congrArg (fun p : ↥({a}ᶜ : Set V) ↦ p.1) hEq))⟩,
       φ.1.2⟩
    else
      have hAA' : ∀ w : W, (φ.1.1 w).1 ∉ A \ sd.A' := φ.2.resolve_left hnoa
      ⟨⟨{ toFun := fun w ↦ ⟨sd.ι (φ.1.1 w).1, fun hEq ↦ by
            have hbv := congrArg sd.ι hEq
            rw [sd.ι_inv, sd.ι_a] at hbv
            exact (φ.1.1 w).2 hbv⟩
          map_rel' := fun {x y} hab ↦
            sd.ι_adj (hAA' x) (hAA' y) (φ.1.1.toHom.map_adj hab) },
        fun x y hEq ↦ φ.1.1.injective (Subtype.ext (sd.ι_inj
          (congrArg (fun p : ↥({a}ᶜ : Set V) ↦ p.1) hEq)))⟩,
       fun w ↦ by
         change sd.ι (φ.1.1 w).1 ∈ A ∪ B ↔ w ∈ S
         rw [sd.ι_mem_AB (hAA' w)]; exact φ.1.2 w⟩
  have htoA_noa (φ : Good) (h : ∀ w : W, (φ.1.1 w).1 ≠ a) (w : W) :
      ((toA φ).1 w).1 = (φ.1.1 w).1 :=
    congrArg (fun ψ : sliceCopy (G := G) A B a H S ↦ (ψ.1 w).1) (dite_eq_left h)
  have htoA_a (φ : Good) (h : ¬ ∀ w : W, (φ.1.1 w).1 ≠ a) (w : W) :
      ((toA φ).1 w).1 = sd.ι (φ.1.1 w).1 :=
    congrArg (fun ψ : sliceCopy (G := G) A B a H S ↦ (ψ.1 w).1) (dite_eq_right h)
  have htoA_inj : Function.Injective toA := fun φ₁ φ₂ hEq ↦ by
    by_cases h₁ : ∀ w : W, (φ₁.1.1 w).1 ≠ a <;> by_cases h₂ : ∀ w : W, (φ₂.1.1 w).1 ≠ a
    · apply Subtype.ext; apply Subtype.ext; apply Copy.ext; intro w; apply Subtype.ext
      have hval := congrArg (fun ψ : sliceCopy (G := G) A B a H S ↦ (ψ.1 w).1) hEq
      rwa [htoA_noa φ₁ h₁ w, htoA_noa φ₂ h₂ w] at hval
    · push Not at h₂
      obtain ⟨w₀, hw₀⟩ := h₂
      have hb₁ : ((toA φ₁).1 w₀).1 ≠ b := by
        rw [htoA_noa φ₁ h₁ w₀]; exact (φ₁.1.1 w₀).2
      have hb₂ : ((toA φ₂).1 w₀).1 = b := by
        rw [htoA_a φ₂ (fun h ↦ h w₀ hw₀) w₀, hw₀, sd.ι_a]
      exact absurd ((congrArg (fun ψ : sliceCopy (G := G) A B a H S ↦ (ψ.1 w₀).1) hEq).trans
        hb₂) hb₁
    · push Not at h₁
      obtain ⟨w₀, hw₀⟩ := h₁
      have hb₁ : ((toA φ₁).1 w₀).1 = b := by
        rw [htoA_a φ₁ (fun h ↦ h w₀ hw₀) w₀, hw₀, sd.ι_a]
      have hb₂ : ((toA φ₂).1 w₀).1 ≠ b := by
        rw [htoA_noa φ₂ h₂ w₀]; exact (φ₂.1.1 w₀).2
      exact absurd ((congrArg (fun ψ : sliceCopy (G := G) A B a H S ↦ (ψ.1 w₀).1) hEq).symm.trans
        hb₁) hb₂
    · apply Subtype.ext; apply Subtype.ext; apply Copy.ext; intro w; apply Subtype.ext
      have hval := congrArg (fun ψ : sliceCopy (G := G) A B a H S ↦ (ψ.1 w).1) hEq
      rw [htoA_a φ₁ h₁ w, htoA_a φ₂ h₂ w] at hval
      exact sd.ι_inj hval
  have hGood : Nat.card Good ≤ Nat.card (sliceCopy (G := G) A B a H S) :=
    Nat.card_le_card_of_injective toA htoA_inj
  have h1 : (Nat.card (sliceCopy (G := G) A B b H S) : ℝ) ≤
      (Nat.card (sliceCopy (G := G) A B a H S) : ℝ) + (Nat.card Bad : ℝ) := by
    exact_mod_cast hpart.trans (Nat.add_le_add_right hGood _)
  rw [sliceDelta]
  linarith

private lemma card_badTotal_le {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B) {a b : V}
    (sd : SwapInvolution G A B a b) (H : SimpleGraph W) :
    Nat.card {φ : H.Copy (G.induce ({b}ᶜ : Set V)) //
        3 ≤ (Finset.univ.filter fun w : W ↦ (φ w).1 ∈ A ∪ B).card ∧
          (∃ w : W, (φ w).1 = a) ∧ (∃ w : W, (φ w).1 ∈ A \ sd.A')} ≤
      Fintype.card W ^ 3 * (A.card - B.card) * (A.card + B.card) *
        Fintype.card ({b}ᶜ : Set V) ^ (Fintype.card W - 3) := by
  classical
  let BadTotal := {φ : H.Copy (G.induce ({b}ᶜ : Set V)) //
    3 ≤ (Finset.univ.filter fun w : W ↦ (φ w).1 ∈ A ∪ B).card ∧
      (∃ w : W, (φ w).1 = a) ∧ (∃ w : W, (φ w).1 ∈ A \ sd.A')}
  let Triples := {t : W × W × W // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  have hcard_rest (t : Triples) :
      Fintype.card ↥(Finset.univ \ ({t.1.1, t.1.2.1, t.1.2.2} : Finset W)) =
        Fintype.card W - 3 := by
    have hcard3 : ({t.1.1, t.1.2.1, t.1.2.2} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair t.2.2.2]
      simp [t.2.1, t.2.2.1]
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      hcard3]
  let enum (t : Triples) :
      Fin (Fintype.card W - 3) ≃ ↥(Finset.univ \ ({t.1.1, t.1.2.1, t.1.2.2} : Finset W)) :=
    (Fintype.equivFinOfCardEq (hcard_rest t)).symm
  let Target := Triples × ↥(A \ sd.A') × ↥(A ∪ B) × (Fin (Fintype.card W - 3) → ↥({b}ᶜ : Set V))
  let enc (φ : BadTotal) : Target :=
    let w₁ : W := Classical.choose φ.2.2.1
    let hw₁ : (φ.1 w₁).1 = a := Classical.choose_spec φ.2.2.1
    let w₂ : W := Classical.choose φ.2.2.2
    let hw₂ : (φ.1 w₂).1 ∈ A \ sd.A' := Classical.choose_spec φ.2.2.2
    have hw12 : w₁ ≠ w₂ := fun h ↦ by
      have hw2' : (φ.1 w₁).1 ∈ A \ sd.A' := h ▸ hw₂
      rw [hw₁] at hw2'
      exact (Finset.mem_sdiff.mp hw2').2 sd.a_mem
    let Sφ := Finset.univ.filter fun w : W ↦ (φ.1 w).1 ∈ A ∪ B
    have hrem_ne : (Sφ \ {w₁, w₂}).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (Sφ \ {w₁, w₂}).card + ({w₁, w₂} : Finset W).card ≥ Sφ.card := by
        have := Finset.card_sdiff_add_card_inter Sφ {w₁, w₂}
        have hi : (Sφ ∩ {w₁, w₂}).card ≤ ({w₁, w₂} : Finset W).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have h2 : ({w₁, w₂} : Finset W).card ≤ 2 := Finset.card_le_two
      have h3 : 3 ≤ Sφ.card := φ.2.1
      omega
    let w₃ : W := hrem_ne.choose
    have hw₃_mem : w₃ ∈ Sφ \ {w₁, w₂} := hrem_ne.choose_spec
    have hw13 : w₁ ≠ w₃ := fun h ↦
      (Finset.mem_sdiff.mp hw₃_mem).2 (h ▸ Finset.mem_insert_self w₁ {w₂})
    have hw23 : w₂ ≠ w₃ := fun h ↦
      (Finset.mem_sdiff.mp hw₃_mem).2
        (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
    have hw₃AB : (φ.1 w₃).1 ∈ A ∪ B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₃_mem).1).2
    let t : Triples := ⟨(w₁, w₂, w₃), hw12, hw13, hw23⟩
    (t, ⟨(φ.1 w₂).1, hw₂⟩, ⟨(φ.1 w₃).1, hw₃AB⟩, fun i ↦ φ.1 (enum t i).1)
  have henc_inj : Function.Injective enc := fun φ ψ hEq ↦ by
    have ht : (enc φ).1 = (enc ψ).1 := congrArg Prod.fst hEq
    have hx2 : (enc φ).2.1 = (enc ψ).2.1 := congrArg (fun p : Target ↦ p.2.1) hEq
    have hx3 : (enc φ).2.2.1 = (enc ψ).2.2.1 := congrArg (fun p : Target ↦ p.2.2.1) hEq
    have hxR : (enc φ).2.2.2 = (enc ψ).2.2.2 := congrArg (fun p : Target ↦ p.2.2.2) hEq
    let t := (enc φ).1
    have hw₁_def : t.1.1 = Classical.choose φ.2.2.1 := rfl
    have hw₂_def : t.1.2.1 = Classical.choose φ.2.2.2 := rfl
    have hw₁_eq : Classical.choose φ.2.2.1 = Classical.choose ψ.2.2.1 :=
      congrArg (fun q : Triples ↦ q.1.1) ht
    have hw₂_eq : Classical.choose φ.2.2.2 = Classical.choose ψ.2.2.2 :=
      congrArg (fun q : Triples ↦ q.1.2.1) ht
    have hw₃_eq : t.1.2.2 = (enc ψ).1.1.2.2 := congrArg (fun q : Triples ↦ q.1.2.2) ht
    apply Subtype.ext; apply Copy.ext; intro w
    by_cases h1 : w = t.1.1
    · subst h1
      apply Subtype.ext
      have hφ1 : (φ.1 t.1.1).1 = a := Classical.choose_spec φ.2.2.1
      have hψ1 : (ψ.1 t.1.1).1 = a := by
        rw [hw₁_def, hw₁_eq]; exact Classical.choose_spec ψ.2.2.1
      exact hφ1.trans hψ1.symm
    · by_cases h2 : w = t.1.2.1
      · subst h2
        apply Subtype.ext
        have hφ2 : (φ.1 t.1.2.1).1 = ((enc φ).2.1).1 := rfl
        have hψ2 : (ψ.1 t.1.2.1).1 = ((enc ψ).2.1).1 := by
          change (ψ.1 (Classical.choose φ.2.2.2)).1 = (ψ.1 (Classical.choose ψ.2.2.2)).1
          rw [hw₂_eq]
        exact hφ2.trans ((congrArg Subtype.val hx2).trans hψ2.symm)
      · by_cases h3 : w = t.1.2.2
        · subst h3
          apply Subtype.ext
          have hφ3 : (φ.1 t.1.2.2).1 = ((enc φ).2.2.1).1 := rfl
          have hψ3 : (ψ.1 t.1.2.2).1 = ((enc ψ).2.2.1).1 := by
            change (ψ.1 (enc φ).1.1.2.2).1 = (ψ.1 (enc ψ).1.1.2.2).1
            rw [ht]
          exact hφ3.trans ((congrArg Subtype.val hx3).trans hψ3.symm)
        · have hw_mem : w ∈ Finset.univ \ ({t.1.1, t.1.2.1, t.1.2.2} : Finset W) := by
            simp [h1, h2, h3]
          let i : Fin (Fintype.card W - 3) := (enum t).symm ⟨w, hw_mem⟩
          have hi : (enum t i).1 = w :=
            congrArg Subtype.val ((enum t).apply_symm_apply ⟨w, hw_mem⟩)
          have hRi := congrFun hxR i
          change φ.1 (enum (enc φ).1 i).1 = ψ.1 (enum (enc ψ).1 i).1 at hRi
          rw [← ht] at hRi
          exact hi ▸ hRi
  have hle := Nat.card_le_card_of_injective enc henc_inj
  have hcard_T : Nat.card Target =
      Fintype.card Triples * (A.card - B.card) * (A.card + B.card) *
        Fintype.card ({b}ᶜ : Set V) ^ (Fintype.card W - 3) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset sd.A'_sub, sd.A'_card,
      Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
    ring
  have htri_le : Fintype.card Triples ≤ Fintype.card W ^ 3 := by
    calc Fintype.card Triples ≤ Fintype.card (W × W × W) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = Fintype.card W ^ 3 := by rw [Fintype.card_prod, Fintype.card_prod]; ring
  calc Nat.card BadTotal
      ≤ Nat.card Target := hle
    _ = Fintype.card Triples * (A.card - B.card) * (A.card + B.card) *
          Fintype.card ({b}ᶜ : Set V) ^ (Fintype.card W - 3) := hcard_T
    _ ≤ Fintype.card W ^ 3 * (A.card - B.card) * (A.card + B.card) *
          Fintype.card ({b}ᶜ : Set V) ^ (Fintype.card W - 3) := by gcongr

private lemma sum_delta_card_ge_three_ge_of_bounds {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H ≠ ⊥) {δ : ℝ} (hδ0 : 0 < δ)
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card)
    {M : ℝ} (hM : 0 ≤ M)
    (hVb_le : (Fintype.card ({b}ᶜ : Set V) : ℝ) ≤ M)
    (hAB_le : (A.card : ℝ) + (B.card : ℝ) ≤ 2 * δ * M) :
    -2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
        (δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ 3 ≤ S.card), sliceDelta G A B a b H S := by
  classical
  let sd := mkSwapInvolution hdisj hA hB hAc hBc ha hb hAB
  let S3 : Finset (Finset W) := Finset.univ.filter fun S : Finset W ↦ 3 ≤ S.card
  let Bad (S : Finset W) := {φ : sliceCopy (G := G) A B b H S //
    (∃ w : W, (φ.1 w).1 = a) ∧ ∃ w : W, (φ.1 w).1 ∈ A \ sd.A'}
  let BadTotal := {φ : H.Copy (G.induce ({b}ᶜ : Set V)) //
    3 ≤ (Finset.univ.filter fun w : W ↦ (φ w).1 ∈ A ∪ B).card ∧
      (∃ w : W, (φ w).1 = a) ∧ (∃ w : W, (φ w).1 ∈ A \ sd.A')}
  have : Finite BadTotal := Finite.of_injective (fun ψ ↦ (⇑ψ.1 : W → ↥({b}ᶜ : Set V)))
    (fun ψ₁ ψ₂ h ↦ Subtype.ext (Copy.ext (congrFun h)))
  have hfin_bad (S : S3) : Finite (Bad S.1) :=
    Finite.of_injective (fun ψ ↦ (⇑ψ.1.1 : W → ↥({b}ᶜ : Set V)))
      (fun ψ₁ ψ₂ h ↦ Subtype.ext (Subtype.ext (Copy.ext (congrFun h))))
  have hsum_bad : (∑ S ∈ S3, Nat.card (Bad S)) ≤ Nat.card BadTotal := by
    let toBadTotal (p : Σ S : S3, Bad S.1) : BadTotal :=
      ⟨p.2.1.1, by
        have hfeq : Finset.univ.filter (fun w : W ↦ (p.2.1.1 w).1 ∈ A ∪ B) = p.1.1 :=
          Finset.ext fun w ↦ by simpa using p.2.1.2 w
        rw [hfeq]
        exact (Finset.mem_filter.mp p.1.2).2, p.2.2⟩
    have hinj : Function.Injective toBadTotal := fun ⟨S₁, φ₁⟩ ⟨S₂, φ₂⟩ hEq ↦ by
      have hφ : φ₁.1.1 = φ₂.1.1 := congrArg Subtype.val hEq
      have hS_eq : S₁ = S₂ := Subtype.ext <| Finset.ext fun w ↦ by
        rw [← φ₁.1.2 w, ← φ₂.1.2 w, hφ]
      subst hS_eq
      congr 1
      exact Subtype.ext (Subtype.ext hφ)
    have hsum_sig : (∑ S ∈ S3, Nat.card (Bad S)) = Nat.card (Σ S : S3, Bad S.1) := by
      rw [Nat.card_sigma, ← Finset.sum_coe_sort S3 fun S ↦ Nat.card (Bad S)]
    rw [hsum_sig]
    exact Nat.card_le_card_of_injective toBadTotal hinj
  have hedg1 : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (edgeFinset_nonempty.mpr hH)
  have hAB_diff : 0 ≤ (A.card : ℝ) - (B.card : ℝ) := by
    have : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAB
    linarith
  have hBadTotal_le :
      (Nat.card BadTotal : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
        (δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) := by
    by_cases hW3 : Fintype.card W < 3
    · have hemp : IsEmpty BadTotal := ⟨fun φ ↦ by
        have hle : (Finset.univ.filter fun w : W ↦ (φ.1 w).1 ∈ A ∪ B).card ≤ Fintype.card W :=
          Finset.card_le_univ _
        have := φ.2.1
        omega⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      have hMp : 0 ≤ M ^ (Fintype.card W - 2) := pow_nonneg hM _
      positivity
    · push Not at hW3
      have hcard_r : (Nat.card BadTotal : ℝ) ≤
          (Fintype.card W : ℝ) ^ 3 * ((A.card : ℝ) - (B.card : ℝ)) *
            ((A.card : ℝ) + (B.card : ℝ)) *
            (Fintype.card ({b}ᶜ : Set V) : ℝ) ^ (Fintype.card W - 3) := by
        have h1 : (Nat.card BadTotal : ℝ) ≤
            (((Fintype.card W ^ 3 * (A.card - B.card) * (A.card + B.card) *
              Fintype.card ({b}ᶜ : Set V) ^ (Fintype.card W - 3) : ℕ) : ℝ)) := by
          exact_mod_cast card_badTotal_le hdisj sd H
        push_cast [Nat.cast_sub hAB] at h1
        exact h1
      have hpow_le : (Fintype.card ({b}ᶜ : Set V) : ℝ) ^ (Fintype.card W - 3) ≤
          M ^ (Fintype.card W - 3) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hVb_le _
      have hM_mul : M ^ (Fintype.card W - 3) * M = M ^ (Fintype.card W - 2) := by
        have hpow_eq : Fintype.card W - 2 = (Fintype.card W - 3) + 1 := by omega
        rw [hpow_eq, pow_succ]
      have hW3_nn : 0 ≤ (Fintype.card W : ℝ) ^ 3 * ((A.card : ℝ) - (B.card : ℝ)) := by positivity
      calc (Nat.card BadTotal : ℝ)
          ≤ (Fintype.card W : ℝ) ^ 3 * ((A.card : ℝ) - (B.card : ℝ)) *
              ((A.card : ℝ) + (B.card : ℝ)) *
              (Fintype.card ({b}ᶜ : Set V) : ℝ) ^ (Fintype.card W - 3) := hcard_r
        _ ≤ (Fintype.card W : ℝ) ^ 3 * ((A.card : ℝ) - (B.card : ℝ)) *
              (2 * δ * M) * M ^ (Fintype.card W - 3) := by
            have hVb_nn : 0 ≤ (Fintype.card ({b}ᶜ : Set V) : ℝ) ^ (Fintype.card W - 3) :=
              pow_nonneg (Nat.cast_nonneg _) _
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hAB_le hW3_nn) hVb_nn
            have h2 := mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg hW3_nn (by positivity : 0 ≤ 2 * δ * M))
            exact h1.trans h2
        _ = 2 * 1 * ((A.card : ℝ) - (B.card : ℝ)) *
              (δ * (Fintype.card W : ℝ) ^ 3) * (M ^ (Fintype.card W - 3) * M) := by ring
        _ = 2 * 1 * ((A.card : ℝ) - (B.card : ℝ)) *
              (δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) := by rw [hM_mul]
        _ ≤ 2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
              (δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) := by
            have hrest_nn : 0 ≤ ((A.card : ℝ) - (B.card : ℝ)) *
                (δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) := by
              have hMp : 0 ≤ M ^ (Fintype.card W - 2) := pow_nonneg hM _
              positivity
            nlinarith
  have hsum_bad_r : ∑ S ∈ S3, (Nat.card (Bad S) : ℝ) ≤ (Nat.card BadTotal : ℝ) := by
    exact_mod_cast hsum_bad
  have hsum_ge : -∑ S ∈ S3, (Nat.card (Bad S) : ℝ) ≤ ∑ S ∈ S3, sliceDelta G A B a b H S := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun S _ ↦ sliceDelta_ge_neg_bad sd H S
  linarith [hBadTotal_le]

/-- **Large-slice lower bound for subsets of size at least 3.** -/
theorem sum_delta_card_ge_three_ge {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDeltaDense δ)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) :
    -2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
        (δ * (Fintype.card W : ℝ) ^ 3) * (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      ∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ 3 ≤ S.card), sliceDelta G A B a b H S := by
  have hA_le := card_indepSet_le_delta hG ⟨a, ha⟩ hA
  have hB_le := card_indepSet_le_delta hG ⟨b, hb⟩ hB
  have hVb_le : (Fintype.card ({b}ᶜ : Set V) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (Subtype.val : ({b}ᶜ : Set V) → V)
      Subtype.val_injective
  exact sum_delta_card_ge_three_ge_of_bounds hH hδ0 hdisj hA hB hAc hBc ha hb hAB
    (Nat.cast_nonneg _) hVb_le (by linarith)

/-! ### 4. Rebalancing Lemma (`l:rebalance`) -/

/-- **Parametric rebalancing lemma** under explicit size bounds `M` on `V \ {b}`, `V \ (A ∪ B)`,
and `|A| + |B|` (instantiated at `M = v(G)` for `labelledCopyCount_rebalance` and at `M = n` for
the `r`-partite rebalancing step). -/
theorem labelledCopyCount_rebalance_of_bounds {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDeltaDense δ)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) (hB1 : 1 ≤ B.card)
    {M : ℝ} (hM : 0 ≤ M)
    (hVb_le : (Fintype.card ({b}ᶜ : Set V) : ℝ) ≤ M)
    (hG0_ge : (1 - 2 * δ) * M ≤ (((A ∪ B)ᶜ : Finset V).card : ℝ))
    (hAB_le : (A.card : ℝ) + (B.card : ℝ) ≤ 2 * δ * M) :
    ((G.induce ({b}ᶜ : Set V)).labelledCopyCount H : ℝ) +
        2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
          (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) * M ^ (Fintype.card W - 2) ≤
      ((G.induce ({a}ᶜ : Set V)).labelledCopyCount H : ℝ) := by
  classical
  have h2 := sum_delta_card_le_two_ge_of_bounds hH hδ0 hδ1 hdisj hA hB hAc hBc ha hb hAB hB1
    hG hM hG0_ge
  have h3 := sum_delta_card_ge_three_ge_of_bounds hH hδ0 hdisj hA hB hAc hBc ha hb hAB
    hM hVb_le hAB_le
  have hsplit : ∑ S : Finset W, sliceDelta G A B a b H S =
      (∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ S.card ≤ 2), sliceDelta G A B a b H S) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset W ↦ 3 ≤ S.card), sliceDelta G A B a b H S) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset W ↦ S.card ≤ 2)]
    congr 1; congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    omega
  have hdiff := sub_labelledCopyCount_eq_sum_sliceDelta G A B a b H
  linarith

/-- **Vertex-deletion rebalancing lemma.** Let `H` have at least one edge,
`0 < δ ≤ 1/4`, `G` be `δ`-dense, and `A, B ⊆ V(G)` be disjoint independent sets with
`|A| ≥ |B| ≥ 1`, such that every vertex in `A` is adjacent to `V(G) \ A` and every vertex in `B`
is adjacent to `V(G) \ B`. Then deleting `a ∈ A` leaves at least
`inj(H, G \ b) + 2 * e(H) * (|A| - |B|) * (1 - 3 * δ * v(H)^3) * v(G)^(v(H) - 2)`
injective homomorphisms from `H`. -/
theorem labelledCopyCount_rebalance {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H ≠ ⊥)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDeltaDense δ)
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hAc : ∀ x ∈ A, ∀ y : V, y ∉ A → G.Adj x y)
    (hBc : ∀ x ∈ B, ∀ y : V, y ∉ B → G.Adj x y)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hAB : B.card ≤ A.card) (hB1 : 1 ≤ B.card) :
    ((G.induce ({b}ᶜ : Set V)).labelledCopyCount H : ℝ) +
        2 * (H.edgeFinset.card : ℝ) * ((A.card : ℝ) - (B.card : ℝ)) *
          (1 - 3 * δ * (Fintype.card W : ℝ) ^ 3) * (Fintype.card V : ℝ) ^ (Fintype.card W - 2) ≤
      ((G.induce ({a}ᶜ : Set V)).labelledCopyCount H : ℝ) := by
  have hA_le := card_indepSet_le_delta hG ⟨a, ha⟩ hA
  have hB_le := card_indepSet_le_delta hG ⟨b, hb⟩ hB
  have hVb_le : (Fintype.card ({b}ᶜ : Set V) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (Subtype.val : ({b}ᶜ : Set V) → V)
      Subtype.val_injective
  have hG0_ge := (isDeltaDense_induce_sdiff hδ0.le hδ1 hG ⟨a, ha⟩ ⟨b, hb⟩ hA hB).2
  exact labelledCopyCount_rebalance_of_bounds hH hδ0 hδ1 hG hdisj hA hB hAc hBc ha hb hAB hB1
    (Nat.cast_nonneg _) hVb_le hG0_ge (by linarith)

end Papers.arxiv_2208_08499
