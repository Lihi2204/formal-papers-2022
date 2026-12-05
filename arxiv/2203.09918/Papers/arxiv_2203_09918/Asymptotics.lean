module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.TransitionNormalization
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Asymptotic Probabilities and Rational Mean Distance (`Corollary 1` & `Corollary 2`)

This module formalizes the two closing corollaries of Section 2.3 (`main.tex` lines 580–592) under
standard Lean axioms on the canonical De Bruijn and Kautz digraphs `networkDigraph kind α D`:

- **Corollary 1(1)**: `P_in(i) ~ 1 / d^(D - i)` as `d → ∞` for `1 ≤ i ≤ D`
  (`inputProb_isEquivalent_inv_pow`).
- **Corollary 1(2)**: for `1 ≤ i ≤ j < D` and `5 ≤ d`, `P_t(i, j) ≤ 1 / d`
  (`transProb_le_inv_deg`, `eventually_transProb_le_inv_deg`).
- **Corollary 1(3)**: for `1 ≤ i ≤ D`, `P_t^{true}(i, D) ~ 1`, `P_t(i, D) ~ 1`, and
  `1 - ∑_{j=i}^{D-1} P_t(i, j) ~ 1` as `d → ∞` (`trueTransProb_dim_isEquivalent_one`,
  `transProb_dim_isEquivalent_one`, `transProb_complement_dim_isEquivalent_one`).
- **Corollary 2**: the mean directed distance `Digraph.averageDist` of `B(d, D)` or `K(d, D)`
  equals `∑_{i=1}^D i * P_in(i)` (`averageDist_networkDigraph_eq_sum_inputProb`) and admits an
  explicit rational-fraction representation `P(d) / Q(d)` in `d` (`exists_ratFun_inputProb`,
  `exists_ratFun_averageDist_networkDigraph`).

## Main declarations

- `inputProb_isEquivalent_inv_pow`: Corollary 1(1).
- `transProb_le_inv_deg`, `eventually_transProb_le_inv_deg`: Corollary 1(2).
- `trueTransProb_dim_isEquivalent_one`, `transProb_dim_isEquivalent_one`,
  `transProb_complement_dim_isEquivalent_one`: Corollary 1(3) for all three formulations.
- `averageDist_networkDigraph_eq_sum_inputProb`: Corollary 2, part 1.
- `exists_ratFun_inputProb`, `exists_ratFun_averageDist_networkDigraph`: Corollary 2, part 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Section 2.3:
- `Corollary 1` (lines 580–587): `inputProb_isEquivalent_inv_pow`, `transProb_le_inv_deg`,
  `eventually_transProb_le_inv_deg`, `trueTransProb_dim_isEquivalent_one`,
  `transProb_dim_isEquivalent_one`, `transProb_complement_dim_isEquivalent_one`.
- `Corollary 2` (lines 589–592): `averageDist_networkDigraph_eq_sum_inputProb`,
  `exists_ratFun_inputProb`, `exists_ratFun_averageDist_networkDigraph`.

## Formalization Notes

- For `Corollary 1(2)`, the upper bound `P_t(i, j) ≤ 1 / d` (`1 ≤ i ≤ j < D`) holds for the
  paper's `transProb` for all `d ≥ 5` (`transProb_le_inv_deg`), whereas it fails for the
  Bayes-normalized `trueTransProb` on `B(d, 2)` at `i = j = 1` for every `d ≥ 2` (see
  `trueTransProb_gt_inv_deg_deBruijn2` in `TransitionNormalization.lean`).
-/

public section

namespace Papers.arxiv_2203_09918

open Finset Filter Topology Asymptotics

section CardinalityAndLimitHelpers

private lemma mul_sum_pow_le_pow {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (d - 1) * ∑ k ∈ Finset.range m, d ^ k + 1 = d ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hmul : (d - 1) * d ^ m + 1 * d ^ m = (d - 1 + 1) * d ^ m := (add_mul _ _ _).symm
    rw [one_mul, Nat.sub_add_cancel (by omega)] at hmul
    have : (d - 1) * d ^ m + d ^ m = d ^ m * d := by linarith [mul_comm d (d ^ m)]
    omega

private lemma sum_pow_real_le {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    (∑ k ∈ Finset.range m, (d : ℝ) ^ k) ≤ (d : ℝ) ^ m / ((d : ℝ) - 1) := by
  rw [le_div_iff₀ (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd])]
  have hcast : ((d - 1 : ℕ) : ℝ) * (∑ k ∈ Finset.range m, (d : ℝ) ^ k) + 1 = (d : ℝ) ^ m := by
    exact_mod_cast mul_sum_pow_le_pow hd m
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcast; linarith

private lemma distLayerFinset_card_bounds {kind : NetworkKind} {α : Type*} [Fintype α]
    {d D i : ℕ} (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (hiD : i ≤ D) (v : NetworkVertex kind α D) :
    (d : ℝ) ^ i * (1 - ((d : ℝ) - 1)⁻¹) ≤ ((distLayerFinset kind D v i).card : ℝ) ∧
      ((distLayerFinset kind D v i).card : ℝ) ≤ (d : ℝ) ^ i := by
  have hcast : ((distLayerFinset kind D v i).card : ℝ) +
      ∑ k ∈ Finset.range i, (distLayerCoeff kind D v i k : ℝ) * (d : ℝ) ^ k = (d : ℝ) ^ i := by
    exact_mod_cast card_distLayerFinset_add_sum hcard hD v hiD
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range i, (distLayerCoeff kind D v i k : ℝ) * (d : ℝ) ^ k :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_le : (∑ k ∈ Finset.range i, (distLayerCoeff kind D v i k : ℝ) * (d : ℝ) ^ k) ≤
      (d : ℝ) ^ i / ((d : ℝ) - 1) :=
    (Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_right
      (by exact_mod_cast distLayerCoeff_le_one v i k) (pow_nonneg (Nat.cast_nonneg d) k)).trans_eq
      (one_mul _)).trans (sum_pow_real_le hd i)
  exact ⟨by rw [mul_sub, mul_one, ← div_eq_mul_inv]; linarith, by linarith⟩

private lemma tendsto_inv_natCast_real : Tendsto (fun d : ℕ ↦ ((d : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_natCast_sub_one : Tendsto (fun d : ℕ ↦ ((d : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)

private lemma tendsto_inv_pow_natCast {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun d : ℕ ↦ ((d : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by omega : n ≠ 0)).comp tendsto_natCast_atTop_atTop)

private lemma tendsto_pow_div_vertexCount_sub_one (kind : NetworkKind) {D : ℕ} (hD : 1 ≤ D) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ D / ((vertexCount kind d D : ℝ) - 1)) atTop (𝓝 1) := by
  cases kind with
  | deBruijn =>
    have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) - ((d : ℝ) ^ D)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_pow_natCast hD)
    refine (show Tendsto (fun d : ℕ ↦ (1 - ((d : ℝ) ^ D)⁻¹)⁻¹) atTop (𝓝 1) by
      simpa using h1.inv₀ (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hpow_ne : (d : ℝ) ^ D ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr (by omega))
    simp only [vertexCount_deBruijn, Nat.cast_pow]; field_simp [hpow_ne]
  | kautz =>
    have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) + ((d : ℝ))⁻¹ - ((d : ℝ) ^ D)⁻¹) atTop
        (𝓝 (1 + 0 - 0)) :=
      (tendsto_const_nhds.add tendsto_inv_natCast_real).sub (tendsto_inv_pow_natCast hD)
    refine (show Tendsto (fun d : ℕ ↦ (1 + ((d : ℝ))⁻¹ - ((d : ℝ) ^ D)⁻¹)⁻¹) atTop (𝓝 1) by
      simpa using h1.inv₀ (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : (d : ℝ) ^ D ≠ 0 := pow_ne_zero D hd_ne
    have hpow_split : (d : ℝ) ^ D = (d : ℝ) ^ (D - 1) * (d : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hD, pow_succ]
    simp only [vertexCount_kautz, Nat.cast_add, Nat.cast_pow]
    rw [hpow_split] at hpow_ne ⊢; field_simp [hd_ne, hpow_ne]

private lemma two_le_vertexCount (kind : NetworkKind) {d D : ℕ} (hd : 2 ≤ d) (hD : 1 ≤ D) :
    2 ≤ vertexCount kind d D := by
  cases kind with
  | deBruijn => exact hd.trans (Nat.le_self_pow (by omega) d)
  | kautz => have := hd.trans (Nat.le_self_pow (by omega : D ≠ 0) d); rw [vertexCount_kautz]; omega

end CardinalityAndLimitHelpers

section Corollary1Part1

/-- **Corollary 1(1) (`main.tex` line 583)**: For fixed network family `kind` and `1 ≤ i ≤ D`,
`P_in(i) ~ 1 / d^(D - i)` as `d → ∞`. -/
theorem inputProb_isEquivalent_inv_pow (kind : NetworkKind) {D i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (fun d : ℕ ↦ inputProb kind (Fin (alphabetCard kind d)) D i) ~[Filter.atTop]
      (fun d : ℕ ↦ ((d : ℝ) ^ (D - i))⁻¹) := by
  have hD : 1 ≤ D := hi1.trans hiD
  apply Asymptotics.isEquivalent_of_tendsto_one
  let U : ℕ → ℝ := fun d ↦ (d : ℝ) ^ D / ((vertexCount kind d D : ℝ) - 1)
  let L : ℕ → ℝ := fun d ↦ (1 - ((d : ℝ) - 1)⁻¹) * U d
  have hU : Tendsto U atTop (𝓝 1) := tendsto_pow_div_vertexCount_sub_one kind hD
  have hL : Tendsto L atTop (𝓝 1) := by
    simpa [L] using (tendsto_const_nhds.sub tendsto_inv_natCast_sub_one).mul hU
  have hbounds : ∀ᶠ d : ℕ in atTop,
      L d ≤ inputProb kind (Fin (alphabetCard kind d)) D i / ((d : ℝ) ^ (D - i))⁻¹ ∧
        inputProb kind (Fin (alphabetCard kind d)) D i / ((d : ℝ) ^ (D - i))⁻¹ ≤ U d := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hcard := Fintype.card_fin (alphabetCard kind d)
    have hV := card_networkVertex kind hD hcard
    have hV_ge2 := two_le_vertexCount kind hd hD
    have hV_pos : (0 : ℝ) < (vertexCount kind d D : ℝ) := by exact_mod_cast (by omega : 0 < _)
    have hV1_pos : (0 : ℝ) < (vertexCount kind d D : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ (vertexCount kind d D : ℝ) by exact_mod_cast hV_ge2]
    have hsum_lo : (vertexCount kind d D : ℝ) * ((d : ℝ) ^ i * (1 - ((d : ℝ) - 1)⁻¹)) ≤
        ∑ v : NetworkVertex kind (Fin (alphabetCard kind d)) D,
          ((distLayerFinset kind D v i).card : ℝ) :=
      (Finset.sum_le_sum fun v _ ↦ (distLayerFinset_card_bounds hd hcard hD hiD v).1).trans'
        (by rw [Finset.sum_const, Finset.card_univ, hV, nsmul_eq_mul])
    have hsum_hi : (∑ v : NetworkVertex kind (Fin (alphabetCard kind d)) D,
        ((distLayerFinset kind D v i).card : ℝ)) ≤ (vertexCount kind d D : ℝ) * (d : ℝ) ^ i :=
      (Finset.sum_le_sum fun v _ ↦ (distLayerFinset_card_bounds hd hcard hD hiD v).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, hV, nsmul_eq_mul])
    have hpow_mul : (d : ℝ) ^ i * (d : ℝ) ^ (D - i) = (d : ℝ) ^ D := by
      rw [← pow_add, Nat.add_sub_of_le hiD]
    rw [inputProb_eq_sum_distLayer_card kind _ hi1, hV, div_inv_eq_mul]
    have hden_pos := mul_pos hV_pos hV1_pos
    have hpow_nn : (0 : ℝ) ≤ (d : ℝ) ^ (D - i) := by positivity
    refine ⟨(mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_lo hden_pos.le)
        hpow_nn).trans' ?_,
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_hi hden_pos.le)
        hpow_nn).trans_eq ?_⟩
    · dsimp only [L, U]; rw [← hpow_mul]; field_simp [hV_pos.ne', hV1_pos.ne']; rfl
    · dsimp only [U]; rw [← hpow_mul]; field_simp [hV_pos.ne', hV1_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end Corollary1Part1

section Corollary1Part2

private lemma vertexTransProb_le_inv_sub_one {kind : NetworkKind} {α : Type*} [Fintype α]
    {d D i j : ℕ} (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d)
    (hD : 1 ≤ D) (v : NetworkVertex kind α D) (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D) :
    vertexTransProb kind D v i j ≤ ((d : ℝ) - 1)⁻¹ := by
  classical
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hcand := vertexTransProb_eq_candidate hd hcard hD v hi1 hij hj
  by_cases hne : (interDistNeighbors kind D v i j).Nonempty
  · rw [hcand.1 hne]
    set w := deflectionCandidate kind D v i j
    have hpos : (0 : ℝ) < ((distLayerFinset kind D v i).card : ℝ) :=
      Nat.cast_pos.mpr (distLayerFinset_card_pos hd hcard hD v (hij.trans hj.le))
    have hp_le : ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) ≤ 1 := by
      rw [div_le_one hpos]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    have hq_nn : 0 ≤ ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) := div_nonneg (Nat.cast_nonneg _) hpos.le
    have hq_le : ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) ≤ 1 := by
      rw [div_le_one hpos]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    calc
      _ ≤ ((d : ℝ) - 1)⁻¹ * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp_le (inv_nonneg.mpr hd1_pos.le))
          (by linarith) (by linarith) (by positivity)
      _ = ((d : ℝ) - 1)⁻¹ := by ring
  · rw [hcand.2 hne]; exact inv_nonneg.mpr hd1_pos.le

private lemma vertexTransProb_le_sharp_of_pred_nonempty {kind : NetworkKind} {α : Type*}
    [Fintype α] {d D i j : ℕ} (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d)
    (hD : 1 ≤ D) (v : NetworkVertex kind α D) (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D)
    (hpred : (interDistNeighbors kind D v i j).Nonempty →
      ((networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer (deflectionCandidate kind D v i j) (i - 1)).Nonempty) :
    vertexTransProb kind D v i j ≤
      ((d : ℝ) - 1)⁻¹ * (((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) - 1))) ^ 2 := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hcand := vertexTransProb_eq_candidate hd hcard hD v hi1 hij hj
  by_cases hne : (interDistNeighbors kind D v i j).Nonempty
  · rw [hcand.1 hne]
    set w := deflectionCandidate kind D v i j
    have hne_w : (interWalkNeighbors kind D v i j).Nonempty :=
      let ⟨u, hu⟩ := hne; ⟨u, interDistNeighbors_subset_interWalkNeighbors hu⟩
    have hw1 : w ∈ walkLayer kind D v 1 := (deflectionCandidate_mem_of_nonempty hne_w).1
    have hw_dist : ((networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer w j).Nonempty := by
      obtain ⟨_, heq, _⟩ := (interDistNeighbors_nonempty_iff hd hcard hD v hij hj).2.mp hne
      have hw_mem : w ∈ interDistNeighbors kind D v i j := by
        rw [heq, interWalkNeighbors_eq_singleton_deflectionCandidate hd hcard hD hij hj hne_w]
        exact Set.mem_singleton w
      exact hw_mem.2
    have hcas1 := distLayer_inter_card_cas1 hd hcard hD hw1 hi1 hij hj.le (hpred hne) hw_dist
    have hcard_pos : (0 : ℝ) < ((distLayerFinset kind D v i).card : ℝ) :=
      Nat.cast_pos.mpr (distLayerFinset_card_pos hd hcard hD v (hij.trans hj.le))
    set p : ℝ := ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
      ((distLayerFinset kind D v i).card : ℝ)
    set q : ℝ := ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
      ((distLayerFinset kind D v i).card : ℝ)
    have hpq : p + q = 1 := by
      have hsum : ((distLayerFinset kind D v i).card : ℝ) =
          ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) +
            ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) := by
        exact_mod_cast hcas1.2.1
      dsimp only [p, q]; rw [← add_div, add_comm, ← hsum, div_self hcard_pos.ne']
    have hq_num_ge : (d : ℝ) ^ (i - 1) * (((d : ℝ) - 2) / ((d : ℝ) - 1)) ≤
        ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) := by
      have hadd_b : ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) +
          ∑ k ∈ Finset.range (i - 1), (interPredCoeff kind D v w i k : ℝ) * (d : ℝ) ^ k =
          (d : ℝ) ^ (i - 1) := by exact_mod_cast hcas1.2.2.1.1
      have hsum_b :
          (∑ k ∈ Finset.range (i - 1), (interPredCoeff kind D v w i k : ℝ) * (d : ℝ) ^ k) ≤
            (d : ℝ) ^ (i - 1) / ((d : ℝ) - 1) :=
        (Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_right
          (by exact_mod_cast interPredCoeff_le_one v w i k)
          (pow_nonneg (Nat.cast_nonneg d) k)).trans_eq (one_mul _)).trans (sum_pow_real_le hd _)
      rw [show (d : ℝ) ^ (i - 1) * (((d : ℝ) - 2) / ((d : ℝ) - 1)) =
          (d : ℝ) ^ (i - 1) - (d : ℝ) ^ (i - 1) / ((d : ℝ) - 1) by
        field_simp [hd1_pos.ne']; ring]
      linarith
    have hq_ge : ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1)) ≤ q := by
      have hpow_i : (d : ℝ) ^ i = (d : ℝ) ^ (i - 1) * (d : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ]
      have hnum_nn : (0 : ℝ) ≤ (d : ℝ) ^ (i - 1) * (((d : ℝ) - 2) / ((d : ℝ) - 1)) :=
        mul_nonneg (by positivity)
          (div_nonneg (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]) hd1_pos.le)
      refine (div_le_div_of_nonneg_right hq_num_ge hcard_pos.le).trans'
        ((div_le_div_of_nonneg_left hnum_nn hcard_pos
          (distLayerFinset_card_bounds hd hcard hD (hij.trans hj.le) v).2).trans' (le_of_eq ?_))
      rw [hpow_i]; have hne' := pow_ne_zero (i - 1) hd_pos.ne'
      field_simp [hd_pos.ne', hd1_pos.ne', hne']
    have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1q_le : 1 - q ≤ ((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) - 1)) := by
      have halg : 1 - ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1)) =
          ((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) - 1)) := by
        field_simp [hd_pos.ne', hd1_pos.ne']; ring
      linarith
    rw [show ((d : ℝ) - 1)⁻¹ * p * (1 - q) = ((d : ℝ) - 1)⁻¹ * (1 - q) ^ 2 by
      rw [show p = 1 - q by linarith]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1q_le 2)
      (inv_nonneg.mpr hd1_pos.le)
  · rw [hcand.2 hne]; positivity

private lemma deBruijn_last_two_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    {d D : ℕ} (hcard : Fintype.card α = alphabetCard .deBruijn d) (hD2 : 2 ≤ D) :
    (Finset.univ.filter fun v : NetworkVertex .deBruijn α D ↦
      v.seq[D - 2]'(by rw [v.length_seq]; omega) =
        v.seq[D - 1]'(by rw [v.length_seq]; omega)).card = d ^ (D - 1) := by
  have hbij : (Finset.univ.filter fun v : NetworkVertex .deBruijn α D ↦
      v.seq[D - 2]'(by rw [v.length_seq]; omega) =
        v.seq[D - 1]'(by rw [v.length_seq]; omega)).card =
      Fintype.card (NetworkVertex .deBruijn α (D - 1)) := by
    refine Finset.card_bij
      (fun v _ ↦ NetworkVertex.mkDeBruijn (v.seq.take (D - 1)) (by simp [v.length_seq]))
      (fun _ _ ↦ Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_) (fun u _ ↦ ?_)
    · have hseq_take : v₁.seq.take (D - 1) = v₂.seq.take (D - 1) := congrArg NetworkVertex.seq h
      apply NetworkVertex.ext; apply List.ext_getElem (by rw [v₁.length_seq, v₂.length_seq])
      intro k hk1 _; rw [v₁.length_seq] at hk1
      by_cases hk : k < D - 1
      · have hget := (List.ext_getElem_iff.mp hseq_take).2 k
          (by simp [v₁.length_seq]; omega) (by simp [v₂.length_seq]; omega)
        simpa [List.getElem_take] using hget
      · obtain rfl : k = D - 1 := by omega
        have hget := (List.ext_getElem_iff.mp hseq_take).2 (D - 2)
          (by simp [v₁.length_seq]; omega) (by simp [v₂.length_seq]; omega)
        simp only [List.getElem_take] at hget
        exact (Finset.mem_filter.mp hv₁).2.symm.trans (hget.trans (Finset.mem_filter.mp hv₂).2)
    · have hu_len : u.seq.length = D - 1 := u.length_seq
      let c : α := u.seq[D - 2]'(by omega)
      let v : NetworkVertex .deBruijn α D :=
        NetworkVertex.mkDeBruijn (u.seq ++ [c]) (by simp [hu_len]; omega)
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have h1 : v.seq[D - 2]'(by rw [v.length_seq]; omega) = c := by
          simp only [v, NetworkVertex.seq_mkDeBruijn]; rw [List.getElem_append_left (by omega)]
        have h2 : v.seq[D - 1]'(by rw [v.length_seq]; omega) = c := by
          simp only [v, NetworkVertex.seq_mkDeBruijn]; rw [List.getElem_append_right (by omega)]
          have hidx : D - 1 - u.seq.length = 0 := by omega
          simp only [hidx, List.getElem_singleton]
        exact h1.trans h2.symm
      · apply NetworkVertex.ext; exact List.take_left' hu_len
  rw [hbij, card_networkVertex .deBruijn (by omega) hcard, vertexCount_deBruijn]

/-- **Corollary 1(2) (`main.tex` line 584, explicit threshold `5 ≤ d`)**: For any network family
`kind`, any alphabet `α` of size `alphabetCard kind d` with `5 ≤ d`, and any `1 ≤ i ≤ j < D`,
`P_t(i, j) ≤ 1 / d`. -/
theorem transProb_le_inv_deg {kind : NetworkKind} {α : Type*} [Fintype α]
    {d D i j : ℕ} (hd : 5 ≤ d) (hcard : Fintype.card α = alphabetCard kind d)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D) :
    transProb kind α D i j ≤ ((d : ℝ))⁻¹ := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hD : 1 ≤ D := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let M₁ : ℝ :=
    ((d : ℝ) - 1)⁻¹ * (((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) - 1))) ^ 2
  let M₂ : ℝ := ((d : ℝ) - 1)⁻¹
  have hM1_le_inv : M₁ ≤ ((d : ℝ))⁻¹ := by
    dsimp only [M₁]
    have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 3 := by positivity
    rw [show ((d : ℝ) - 1)⁻¹ * (((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) - 1))) ^ 2 =
        ((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) ^ 2 / ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 3) by
      field_simp [hd_pos.ne', hd1_pos.ne'], div_le_iff₀ hden_pos,
      show ((d : ℝ))⁻¹ * ((d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 3) =
        (d : ℝ) * ((d : ℝ) - 1) ^ 3 by field_simp [hd_pos.ne']]
    nlinarith [show 0 ≤ ((d : ℝ) - 5) * ((d : ℝ) ^ 2 + 7) + 31 by nlinarith]
  have hV_eq := card_networkVertex kind hD hcard
  have hV_pos : (0 : ℝ) < (Fintype.card (NetworkVertex kind α D) : ℝ) := by
    rw [hV_eq]; exact_mod_cast (by have := two_le_vertexCount kind hd2 hD; omega)
  cases kind with
  | kautz =>
    rw [transProb_def]
    have hle : ∀ v : NetworkVertex .kautz α D, vertexTransProb .kautz D v i j ≤ M₁ := fun v ↦
      vertexTransProb_le_sharp_of_pred_nonempty hd2 hcard hD v hi1 hij hj fun hne ↦ by
        have hw1 := (deflectionCandidate_mem_of_nonempty
          (let ⟨u, hu⟩ := hne; ⟨u, interDistNeighbors_subset_interWalkNeighbors hu⟩)).1
        exact Set.nonempty_iff_ne_empty.mpr fun hempty ↦ by
          cases ((distLayer_inter_pred_eq_empty_iff hd2 hcard hD hw1 hi1
            (hij.trans hj.le)).mp hempty).1
    exact ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hle v)
      (inv_nonneg.mpr hV_pos.le)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hV_pos.ne', one_mul])).trans hM1_le_inv
  | deBruijn =>
    let B : Finset (NetworkVertex .deBruijn α D) := Finset.univ.filter fun v ↦
      v.seq[D - 2]'(by rw [v.length_seq]; omega) = v.seq[D - 1]'(by rw [v.length_seq]; omega)
    have hB_card : B.card = d ^ (D - 1) := deBruijn_last_two_eq_card hcard (by omega)
    have hV_db : Fintype.card (NetworkVertex .deBruijn α D) = d ^ D := by
      rw [hV_eq, vertexCount_deBruijn]
    have hBc_card : (Finset.univ \ B).card = d ^ D - d ^ (D - 1) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hV_db, hB_card]
    have hBc_bound : ∀ v ∈ Finset.univ \ B, vertexTransProb .deBruijn D v i j ≤ M₁ := fun v hv ↦
      vertexTransProb_le_sharp_of_pred_nonempty hd2 hcard hD v hi1 hij hj fun hne ↦ by
        have hw1 := (deflectionCandidate_mem_of_nonempty
          (let ⟨u, hu⟩ := hne; ⟨u, interDistNeighbors_subset_interWalkNeighbors hu⟩)).1
        exact Set.nonempty_iff_ne_empty.mpr fun hempty ↦ (Finset.mem_sdiff.mp hv).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((distLayer_inter_pred_eq_empty_iff hd2 hcard hD hw1 hi1
              (hij.trans hj.le)).mp hempty).2.1 (D - 2) (by omega) (by omega)⟩)
    have hpow_split : (d : ℝ) ^ D = (d : ℝ) ^ (D - 1) * (d : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hD, pow_succ]
    have hsum_le : (∑ v : NetworkVertex .deBruijn α D, vertexTransProb .deBruijn D v i j) ≤
        (d : ℝ) ^ (D - 1) * M₂ + ((d : ℝ) ^ D - (d : ℝ) ^ (D - 1)) * M₁ := by
      rw [← Finset.union_sdiff_of_subset (Finset.subset_univ B),
        Finset.sum_union Finset.disjoint_sdiff]
      have h1 := (Finset.sum_le_sum fun v (_ : v ∈ B) ↦
        vertexTransProb_le_inv_sub_one hd2 hcard hD v hi1 hij hj).trans_eq
        (by rw [Finset.sum_const, hB_card, nsmul_eq_mul, Nat.cast_pow])
      have h2 := (Finset.sum_le_sum hBc_bound).trans_eq (by
        rw [Finset.sum_const, hBc_card, nsmul_eq_mul,
          Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega)), Nat.cast_pow, Nat.cast_pow])
      linarith
    have hcomb : ((d : ℝ))⁻¹ * M₂ + (((d : ℝ) - 1) / (d : ℝ)) * M₁ ≤ ((d : ℝ))⁻¹ := by
      dsimp only [M₁, M₂]
      have hden_pos : (0 : ℝ) < (d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ 2 := by positivity
      rw [show ((d : ℝ))⁻¹ * ((d : ℝ) - 1)⁻¹ + ((d : ℝ) - 1) / (d : ℝ) * (((d : ℝ) - 1)⁻¹ *
            (((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) / ((d : ℝ) * ((d : ℝ) - 1))) ^ 2) =
          ((d : ℝ) ^ 2 * ((d : ℝ) - 1) + ((d : ℝ) ^ 2 - 2 * (d : ℝ) + 2) ^ 2) /
            ((d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ 2) by field_simp [hd_pos.ne', hd1_pos.ne'],
        div_le_iff₀ hden_pos, show ((d : ℝ))⁻¹ * ((d : ℝ) ^ 3 * ((d : ℝ) - 1) ^ 2) =
          (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2 by field_simp [hd_pos.ne']]
      nlinarith [show 0 ≤ ((d : ℝ) - 5) * ((d : ℝ) ^ 2 - (d : ℝ) + 3) + 11 by nlinarith]
    rw [transProb_def]
    refine ((mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hV_pos.le)).trans_eq ?_).trans hcomb
    rw [hV_db, Nat.cast_pow, hpow_split]
    have hpow_ne := pow_ne_zero (D - 1) hd_pos.ne'; field_simp [hd_pos.ne', hpow_ne]

/-- **Corollary 1(2) (`main.tex` line 584, asymptotic form)**: For fixed `kind` and `1 ≤ i ≤ j < D`,
eventually as `d → ∞`, `P_t(i, j) ≤ 1 / d`. -/
theorem eventually_transProb_le_inv_deg (kind : NetworkKind) {D i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D) :
    ∀ᶠ d : ℕ in Filter.atTop,
      transProb kind (Fin (alphabetCard kind d)) D i j ≤ ((d : ℝ))⁻¹ := by
  filter_upwards [eventually_ge_atTop 5] with d hd
  exact transProb_le_inv_deg hd (Fintype.card_fin _) hi1 hij hj

end Corollary1Part2

section Corollary1Part3

private lemma trueTransProb_le_inv_sub_one {kind : NetworkKind} {α : Type*} [Fintype α]
    {d D i j : ℕ} (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d)
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D) :
    trueTransProb kind α D i j ≤ ((d : ℝ) - 1)⁻¹ := by
  classical
  have hD : 1 ≤ D := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hV_pos : (0 : ℝ) < (Fintype.card (NetworkVertex kind α D) : ℝ) := by
    rw [card_networkVertex kind hD hcard]
    exact_mod_cast (by have := two_le_vertexCount kind hd hD; omega)
  have hv_le : ∀ v : NetworkVertex kind α D, trueVertexTransProb kind D v i j ≤ ((d : ℝ) - 1)⁻¹ :=
    fun v ↦ by
      have hcand := trueVertexTransProb_eq_candidate hd hcard hD v hi1 hij hj
      by_cases hne : (interDistNeighbors kind D v i j).Nonempty
      · rw [hcand.1 hne, mul_div_assoc]
        have hpos : (0 : ℝ) < ((distLayerFinset kind D v i).card : ℝ) :=
          Nat.cast_pos.mpr (distLayerFinset_card_pos hd hcard hD v (hij.trans hj.le))
        have hratio : ((distLayerFinset kind D v i ∩
            distLayerFinset kind D (deflectionCandidate kind D v i j) j).card : ℝ) /
            ((distLayerFinset kind D v i).card : ℝ) ≤ 1 := by
          rw [div_le_one hpos]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        exact (mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hd1_pos.le)).trans_eq (mul_one _)
      · rw [hcand.2 hne]; exact inv_nonneg.mpr hd1_pos.le
  rw [trueTransProb_def]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hv_le v)
    (inv_nonneg.mpr hV_pos.le)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hV_pos.ne', one_mul])

/-- **Corollary 1(3) (`main.tex` line 585, Bayes-normalized `trueTransProb`)**: For fixed `kind`
and `1 ≤ i ≤ D`, `P_t^{true}(i, D) ~ 1` as `d → ∞`. -/
theorem trueTransProb_dim_isEquivalent_one (kind : NetworkKind) {D i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (fun d : ℕ ↦ trueTransProb kind (Fin (alphabetCard kind d)) D i D) ~[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hD : 1 ≤ D := hi1.trans hiD
  apply (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr
  have hL : Tendsto (fun d : ℕ ↦ 1 - ((D - i : ℕ) : ℝ) * ((d : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_natCast_sub_one)
  have hbounds : ∀ᶠ d : ℕ in atTop,
      1 - ((D - i : ℕ) : ℝ) * ((d : ℝ) - 1)⁻¹ ≤
        trueTransProb kind (Fin (alphabetCard kind d)) D i D ∧
      trueTransProb kind (Fin (alphabetCard kind d)) D i D ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    rw [trueTransProb_dim_eq_one_sub_sum hd (Fintype.card_fin _) hD hi1 hiD]
    have hsum_nn := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico i D) ↦
      trueTransProb_nonneg kind (Fin (alphabetCard kind d)) D i j
    have hsum_le : (∑ j ∈ Finset.Ico i D,
        trueTransProb kind (Fin (alphabetCard kind d)) D i j) ≤
        ((D - i : ℕ) : ℝ) * ((d : ℝ) - 1)⁻¹ :=
      (Finset.sum_le_sum fun j hj ↦ trueTransProb_le_inv_sub_one hd (Fintype.card_fin _) hi1
        (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- **Corollary 1(3) (`main.tex` line 585, `Theorem p_iD` formula `transProb`)**: For fixed `kind`
and `1 ≤ i ≤ D`, `P_t(i, D) ~ 1` as `d → ∞`. -/
theorem transProb_dim_isEquivalent_one (kind : NetworkKind) {D i : ℕ}
    (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (fun d : ℕ ↦ transProb kind (Fin (alphabetCard kind d)) D i D) ~[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hD : 1 ≤ D := hi1.trans hiD
  apply (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr
  have htrue := (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mp
    (trueTransProb_dim_isEquivalent_one kind hi1 hiD)
  have hratio_zero :
      Tendsto (fun d : ℕ ↦ ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun d : ℕ ↦ (1 - ((d : ℝ))⁻¹) / ((d : ℝ) - 2)) atTop (𝓝 0) := by
      have hden := tendsto_inv_atTop_zero.comp
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (-2 : ℝ))))
      simpa [div_eq_mul_inv, sub_eq_add_neg] using
        (tendsto_const_nhds.sub tendsto_inv_natCast_real).mul hden
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
    field_simp [hd_ne, hd2_ne]
  have hL : Tendsto (fun d : ℕ ↦ (1 - ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2))) *
      trueTransProb kind (Fin (alphabetCard kind d)) D i D) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hratio_zero).mul htrue
  have hbounds : ∀ᶠ d : ℕ in atTop,
      (1 - ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2))) *
          trueTransProb kind (Fin (alphabetCard kind d)) D i D ≤
        transProb kind (Fin (alphabetCard kind d)) D i D ∧
      transProb kind (Fin (alphabetCard kind d)) D i D ≤
        trueTransProb kind (Fin (alphabetCard kind d)) D i D := by
    filter_upwards [eventually_ge_atTop 3] with d hd
    have hd2 : 2 ≤ d := by omega
    have hcard := Fintype.card_fin (alphabetCard kind d)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
    let r : ℝ := 1 - ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2))
    have hv_bounds : ∀ v : NetworkVertex kind (Fin (alphabetCard kind d)) D,
        r * trueVertexTransProb kind D v i D ≤ vertexTransProb kind D v i D ∧
        vertexTransProb kind D v i D ≤ trueVertexTransProb kind D v i D := fun v ↦ by
      rw [vertexTransProb_def, trueVertexTransProb_eq_sum hd2 hcard hD v hi1 hiD, Finset.mul_sum,
        Finset.mul_sum]
      have hterm : ∀ w ∈ walkLayerFinset kind D v 1,
          r * (((d : ℝ) - 1)⁻¹ *
            (((distLayerFinset kind D v i ∩ distLayerFinset kind D w D).card : ℝ) /
              ((distLayerFinset kind D v i).card : ℝ))) ≤
            condEdgeTransProb kind D v w i D * deflectStepProb kind D v i w ∧
          condEdgeTransProb kind D v w i D * deflectStepProb kind D v i w ≤
            ((d : ℝ) - 1)⁻¹ *
              (((distLayerFinset kind D v i ∩ distLayerFinset kind D w D).card : ℝ) /
                ((distLayerFinset kind D v i).card : ℝ)) := fun w hw ↦ by
        rw [condEdgeTransProb_eq_card_div,
          deflectStepProb_eq_one_sub hd2 hcard hD hi1 hiD (mem_walkLayerFinset.mp hw)]
        set p : ℝ := ((distLayerFinset kind D v i ∩ distLayerFinset kind D w D).card : ℝ) /
          ((distLayerFinset kind D v i).card : ℝ)
        set q : ℝ := ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
          ((distLayerFinset kind D v i).card : ℝ)
        have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hq_nn : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hq_le : q ≤ ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) - 2)) := by
          have hnum_le :
              ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) ≤
                (d : ℝ) ^ (i - 1) :=
            (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans
              (distLayerFinset_card_bounds hd2 hcard hD (by omega) w).2
          have hden_ge : (d : ℝ) ^ i * (((d : ℝ) - 2) / ((d : ℝ) - 1)) ≤
              ((distLayerFinset kind D v i).card : ℝ) := by
            have h1 := (distLayerFinset_card_bounds hd2 hcard hD hiD v).1
            rwa [show 1 - ((d : ℝ) - 1)⁻¹ = ((d : ℝ) - 2) / ((d : ℝ) - 1) by
              field_simp [hd1_pos.ne']; ring] at h1
          have hpow_i : (d : ℝ) ^ i = (d : ℝ) ^ (i - 1) * (d : ℝ) := by
            conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ]
          refine (div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)).trans
            ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge).trans_eq ?_)
          rw [hpow_i]; have hne' := pow_ne_zero (i - 1) hd_pos.ne'
          field_simp [hd_pos.ne', hd1_pos.ne', hd2_pos.ne', hne']
        have hprod_nn : 0 ≤ ((d : ℝ) - 1)⁻¹ * p := mul_nonneg (inv_nonneg.mpr hd1_pos.le) hp_nn
        rw [show p * (((d : ℝ) - 1)⁻¹ * (1 - q)) = (1 - q) * (((d : ℝ) - 1)⁻¹ * p) by ring]
        exact ⟨mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) hprod_nn,
          (mul_le_mul_of_nonneg_right (by linarith) hprod_nn).trans_eq (one_mul _)⟩
      exact ⟨Finset.sum_le_sum fun w hw ↦ (hterm w hw).1,
        Finset.sum_le_sum fun w hw ↦ (hterm w hw).2⟩
    rw [transProb_def, trueTransProb_def]
    let cV : ℝ := ((Fintype.card (NetworkVertex kind (Fin (alphabetCard kind d)) D) : ℝ))⁻¹
    have hV_inv_nn : 0 ≤ cV := inv_nonneg.mpr (Nat.cast_nonneg _)
    refine ⟨?_, mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ (hv_bounds v).2) hV_inv_nn⟩
    change r * (cV * ∑ v, trueVertexTransProb kind D v i D) ≤ cV * ∑ v, vertexTransProb kind D v i D
    rw [show r * (cV * ∑ v, trueVertexTransProb kind D v i D) =
        cV * ∑ v, r * trueVertexTransProb kind D v i D by rw [← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ (hv_bounds v).1) hV_inv_nn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL htrue
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- **Corollary 1(3) (`main.tex` line 585, complement formula)**: For fixed `kind` and
`1 ≤ i`, `1 - ∑_{j=i}^{D-1} P_t(i, j) ~ 1` as `d → ∞`. -/
theorem transProb_complement_dim_isEquivalent_one (kind : NetworkKind) {D i : ℕ} (hi1 : 1 ≤ i) :
    (fun d : ℕ ↦ 1 - ∑ j ∈ Finset.Ico i D,
        transProb kind (Fin (alphabetCard kind d)) D i j) ~[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  apply (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr
  have hL : Tendsto (fun d : ℕ ↦ 1 - ((D - i : ℕ) : ℝ) * ((d : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_natCast_real)
  have hbounds : ∀ᶠ d : ℕ in atTop,
      1 - ((D - i : ℕ) : ℝ) * ((d : ℝ))⁻¹ ≤
        1 - ∑ j ∈ Finset.Ico i D, transProb kind (Fin (alphabetCard kind d)) D i j ∧
      1 - ∑ j ∈ Finset.Ico i D, transProb kind (Fin (alphabetCard kind d)) D i j ≤ 1 := by
    filter_upwards [eventually_ge_atTop 5] with d hd
    have hsum_nn := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico i D) ↦
      transProb_nonneg kind (Fin (alphabetCard kind d)) D i j
    have hsum_le : (∑ j ∈ Finset.Ico i D,
        transProb kind (Fin (alphabetCard kind d)) D i j) ≤ ((D - i : ℕ) : ℝ) * ((d : ℝ))⁻¹ :=
      (Finset.sum_le_sum fun j hj ↦ transProb_le_inv_deg hd (Fintype.card_fin _) hi1
        (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul])
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end Corollary1Part3

section Corollary2

/-- **Corollary 2, part 1 (`main.tex` line 589)**: The mean directed distance `Digraph.averageDist`
of `B(d, D)` or `K(d, D)` (`2 ≤ d`) equals `∑_{i=1}^D i * P_in(i)`. -/
theorem averageDist_networkDigraph_eq_sum_inputProb {kind : NetworkKind} {α : Type*} [Fintype α]
    {d D : ℕ} (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d) :
    (networkDigraph kind α D).averageDist =
      ∑ i ∈ Finset.Icc 1 D, (i : ℝ) * inputProb kind α D i := by
  classical
  have hsc := isStronglyConnected_networkDigraph kind α D
  have hdiam := diam_networkDigraph kind (α := α) (D := D) hd hcard
  rw [Digraph.averageDist_eq_sum_filter]
  let layerPairs : ℕ → NetworkVertex kind α D →
      Finset (NetworkVertex kind α D × NetworkVertex kind α D) := fun i v ↦
    (distLayerFinset kind D v i).map ⟨fun u ↦ (v, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpart :
      (Finset.univ.filter fun p : NetworkVertex kind α D × NetworkVertex kind α D ↦ p.1 ≠ p.2) =
        (Finset.Icc 1 D).biUnion fun i ↦ Finset.univ.biUnion (layerPairs i) := by
    ext ⟨u, v⟩
    simp only [layerPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_map, mem_distLayerFinset, hsc.mem_distLayer_iff_dist]
    refine ⟨fun hne ↦ ⟨(networkDigraph kind α D).dist u v,
      ⟨hsc.dist_pos_of_ne hne, (hsc.dist_le_diam u v).trans_eq hdiam⟩, u, v, rfl, rfl⟩, ?_⟩
    rintro ⟨i, ⟨hi1, _⟩, x, y, hdist, hxy⟩
    obtain rfl : x = u := congrArg Prod.fst hxy
    obtain rfl : y = v := congrArg Prod.snd hxy
    intro huv; rw [huv, Digraph.dist_self] at hdist; omega
  have hdisj_i : Set.PairwiseDisjoint (Finset.Icc 1 D : Set ℕ)
      (fun i ↦ Finset.univ.biUnion (layerPairs i)) := by
    intro i _ j _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hi hj
    simp only [layerPairs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, mem_distLayerFinset,
      hsc.mem_distLayer_iff_dist, true_and] at hi hj
    obtain ⟨v₁, u₁, h1, rfl⟩ := hi; obtain ⟨v₂, u₂, h2, hp2⟩ := hj
    obtain rfl : v₂ = v₁ := congrArg Prod.fst hp2
    obtain rfl : u₂ = u₁ := congrArg Prod.snd hp2
    exact hne (h1.symm.trans h2)
  have hdisj_v : ∀ i, Set.PairwiseDisjoint
      ((Finset.univ : Finset (NetworkVertex kind α D)) : Set (NetworkVertex kind α D))
      (layerPairs i) := by
    intro i v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
    simp only [layerPairs, Finset.mem_map] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hp2⟩ := h2
    exact hne (congrArg Prod.fst hp2).symm
  rw [hpart, Finset.sum_biUnion hdisj_i, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_biUnion (hdisj_v i)]
  have hinner : ∀ v : NetworkVertex kind α D,
      (∑ p ∈ layerPairs i v, ((networkDigraph kind α D).dist p.1 p.2 : ℝ)) =
        (i : ℝ) * ((distLayerFinset kind D v i).card : ℝ) := fun v ↦ by
    dsimp only [layerPairs]; rw [Finset.sum_map]
    have hconst : ∀ u ∈ distLayerFinset kind D v i,
        ((networkDigraph kind α D).dist v u : ℝ) = (i : ℝ) := fun u hu ↦ by
      exact_mod_cast (hsc.mem_distLayer_iff_dist).mp (mem_distLayerFinset.mp hu)
    exact (Finset.sum_congr rfl hconst).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  rw [Finset.sum_congr rfl (fun v _ ↦ hinner v), ← Finset.mul_sum,
    inputProb_eq_sum_distLayer_card kind α (Finset.mem_Icc.mp hi).1, mul_div_assoc]

private lemma canonicalPattern_def' {kind : NetworkKind} {γ : Type*} [DecidableEq γ] {D : ℕ}
    (w : NetworkVertex kind γ D) : canonicalPattern w = w.seq.map w.seq.dedup.idxOf := rfl

private lemma seq_eq_iff_canonicalPattern_getElem {kind : NetworkKind} {γ : Type*}
    [DecidableEq γ] {D : ℕ} (w : NetworkVertex kind γ D)
    {x y : ℕ} (hx : x < D) (hy : y < D) :
    w.seq[x]'(by rw [w.length_seq]; exact hx) = w.seq[y]'(by rw [w.length_seq]; exact hy) ↔
      (canonicalPattern w)[x]'(by rw [length_canonicalPattern]; exact hx) =
        (canonicalPattern w)[y]'(by rw [length_canonicalPattern]; exact hy) := by
  simp only [canonicalPattern_def', List.getElem_map]
  refine ⟨fun h ↦ by simp only [h], fun h ↦ ?_⟩
  have hx_lt := List.idxOf_lt_length_of_mem
    (List.mem_dedup.mpr (List.getElem_mem (by rw [w.length_seq]; exact hx)))
  have hy_lt := List.idxOf_lt_length_of_mem
    (List.mem_dedup.mpr (List.getElem_mem (by rw [w.length_seq]; exact hy)))
  have h3 : w.seq.dedup[w.seq.dedup.idxOf (w.seq[x]'(by rw [w.length_seq]; exact hx))]'hx_lt =
      w.seq.dedup[w.seq.dedup.idxOf (w.seq[y]'(by rw [w.length_seq]; exact hy))]'hy_lt := by
    congr 1
  exact (List.getElem_idxOf hx_lt).symm.trans (h3.trans (List.getElem_idxOf hy_lt))

private lemma subseq_eq_imp_of_same_pattern {kind : NetworkKind} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {D : ℕ}
    {u : NetworkVertex kind α D} {v : NetworkVertex kind β D}
    (hpat : canonicalPattern u = canonicalPattern v) (a b c e : ℕ)
    (heq : u.subseq a b = u.subseq c e) : v.subseq a b = v.subseq c e := by
  have hlen_u1 : (u.subseq a b).length = min (b - (a - 1)) (D - (a - 1)) := by
    simp [NetworkVertex.subseq_eq_drop_take, u.length_seq]
  have hlen_u2 : (u.subseq c e).length = min (e - (c - 1)) (D - (c - 1)) := by
    simp [NetworkVertex.subseq_eq_drop_take, u.length_seq]
  have hlen_v1 : (v.subseq a b).length = min (b - (a - 1)) (D - (a - 1)) := by
    simp [NetworkVertex.subseq_eq_drop_take, v.length_seq]
  have hlen_v2 : (v.subseq c e).length = min (e - (c - 1)) (D - (c - 1)) := by
    simp [NetworkVertex.subseq_eq_drop_take, v.length_seq]
  apply List.ext_getElem (by rw [hlen_v1, hlen_v2, ← hlen_u1, ← hlen_u2, heq])
  intro k hk1 hk2
  have hk1' : k < b - (a - 1) ∧ a - 1 + k < D := by rw [hlen_v1] at hk1; omega
  have hk2' : k < e - (c - 1) ∧ c - 1 + k < D := by rw [hlen_v2] at hk2; omega
  have hg := (List.ext_getElem_iff.mp heq).2 k (by rw [hlen_u1]; omega) (by rw [hlen_u2]; omega)
  rw [u.getElem_subseq hk1'.1 hk1'.2, u.getElem_subseq hk2'.1 hk2'.2] at hg
  rw [v.getElem_subseq hk1'.1 hk1'.2, v.getElem_subseq hk2'.1 hk2'.2]
  have hpu := (seq_eq_iff_canonicalPattern_getElem u hk1'.2 hk2'.2).mp hg
  exact (seq_eq_iff_canonicalPattern_getElem v hk1'.2 hk2'.2).mpr (by simpa only [hpat] using hpu)

private lemma subseq_eq_iff_of_same_pattern {kind : NetworkKind} {α β : Type*}
    [DecidableEq α] [DecidableEq β] {D : ℕ}
    {u : NetworkVertex kind α D} {v : NetworkVertex kind β D}
    (hpat : canonicalPattern u = canonicalPattern v) (a b c e : ℕ) :
    u.subseq a b = u.subseq c e ↔ v.subseq a b = v.subseq c e :=
  ⟨subseq_eq_imp_of_same_pattern hpat a b c e, subseq_eq_imp_of_same_pattern hpat.symm a b c e⟩

private lemma walkLayer_nonempty_of_le {kind : NetworkKind} {γ : Type*} [Fintype γ]
    {d D k : ℕ} (hd : 2 ≤ d) (hcard : Fintype.card γ = alphabetCard kind d)
    (hkD : k ≤ D) (w : NetworkVertex kind γ D) : (walkLayer kind D w k).Nonempty := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
    rw [card_walkLayerFinset hcard w hkD]; exact pow_pos (by omega) k)
  exact ⟨z, mem_walkLayerFinset.mp hz⟩

private lemma distLayerCoeff_eq_of_same_pattern {kind : NetworkKind} {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {d₁ d₂ D i k : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hcard₁ : Fintype.card α = alphabetCard kind d₁)
    (hcard₂ : Fintype.card β = alphabetCard kind d₂)
    (hD : 1 ≤ D) (hiD : i ≤ D) (hki : k < i)
    {u : NetworkVertex kind α D} {v : NetworkVertex kind β D}
    (hpat : canonicalPattern u = canonicalPattern v) :
    distLayerCoeff kind D u i k = distLayerCoeff kind D v i k := by
  have hiff : distLayerCoeff kind D u i k = 1 ↔ distLayerCoeff kind D v i k = 1 := by
    by_cases hvalid : i < D ∨ kind = .deBruijn ∨ k + 1 < D
    · have hvalid' : i < D ∨ kind = .deBruijn ∨ k + 1 < D ∨ k = D :=
        hvalid.imp_right (Or.imp_right Or.inl)
      rw [distLayerCoeff_eq_one_iff, distLayerCoeff_eq_one_iff,
        show (minimalWalkLayer kind D u k i).Nonempty ↔
          minimalWalkLayer kind D u k i = walkLayer kind D u k from
          ⟨minimalWalkLayer_eq_walkLayer_of_nonempty,
            fun h ↦ h ▸ walkLayer_nonempty_of_le hd₁ hcard₁ (hki.le.trans hiD) u⟩,
        show (minimalWalkLayer kind D v k i).Nonempty ↔
          minimalWalkLayer kind D v k i = walkLayer kind D v k from
          ⟨minimalWalkLayer_eq_walkLayer_of_nonempty,
            fun h ↦ h ▸ walkLayer_nonempty_of_le hd₂ hcard₂ (hki.le.trans hiD) v⟩,
        minimalWalkLayer_eq_walkLayer_iff_subseq hd₁ hcard₁ hD u hki.le hiD hvalid',
        minimalWalkLayer_eq_walkLayer_iff_subseq hd₂ hcard₂ hD v hki.le hiD hvalid']
      exact and_congr (subseq_eq_iff_of_same_pattern hpat _ _ _ _)
        (forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
          not_congr (subseq_eq_iff_of_same_pattern hpat _ _ _ _))
    · push Not at hvalid
      obtain rfl : i = D := le_antisymm hiD hvalid.1
      obtain rfl : kind = .kautz := by cases kind <;> simp_all
      obtain rfl : k = i - 1 := by omega
      simp [distLayerCoeff_eq_one_iff, minimalWalkLayer_pred_kautz hd₁ hcard₁ hD u hD (le_refl i),
        minimalWalkLayer_pred_kautz hd₂ hcard₂ hD v hD (le_refl i)]
  rcases distLayerCoeff_mem_zero_one u i k with hu | hu <;>
    rcases distLayerCoeff_mem_zero_one v i k with hv | hv <;> simp_all

private def patternRefVertex (kind : NetworkKind) {D s : ℕ}
    (p : Fin D → Fin D) (hp : p ∈ CanonicalPatternSet kind D s) :
    NetworkVertex kind (Fin (D + 3)) D :=
  NetworkVertex.mk kind (List.ofFn fun k : Fin D ↦ ⟨(p k).1, by omega⟩) List.length_ofFn fun hk ↦
    List.isChain_iff_getElem.mpr fun m hm ↦ by
      rw [List.length_ofFn] at hm; simp only [List.getElem_ofFn]; intro heq
      have hch := List.isChain_iff_getElem.mp ((mem_canonicalPatternSet.mp hp).2 hk) m
        (by simpa using hm)
      simp only [List.getElem_ofFn] at hch; exact hch (congrArg (fun x : Fin (D + 3) ↦ x.1) heq)

private lemma canonicalPattern_patternRefVertex {kind : NetworkKind} {D s : ℕ}
    (p : Fin D → Fin D) (hp : p ∈ CanonicalPatternSet kind D s) :
    canonicalPattern (patternRefVertex kind p hp) = List.ofFn (fun k : Fin D ↦ (p k).1) := by
  set v := patternRefVertex kind p hp
  have hv_seq : v.seq = List.ofFn (fun k : Fin D ↦ (⟨(p k).1, by omega⟩ : Fin (D + 3))) := by
    simp [v, patternRefVertex]
  let patList : List ℕ := List.ofFn fun k : Fin D ↦ (p k).1
  have hdedup_pat : patList.dedup = List.range s := (mem_canonicalPatternSet.mp hp).1
  have hmem_s : ∀ k : Fin D, (p k).1 < s := fun k ↦ by
    have hm : (p k).1 ∈ patList := List.mem_ofFn.mpr ⟨k, rfl⟩
    rwa [← List.mem_dedup, hdedup_pat, List.mem_range] at hm
  have hdedup_map : (v.seq.dedup).map Fin.val = patList.dedup := by
    have haux : ∀ l : List (Fin (D + 3)), (l.map Fin.val).dedup = l.dedup.map Fin.val := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        have hmem : a.val ∈ t.map Fin.val ↔ a ∈ t := by simp [Fin.val_injective.eq_iff]
        by_cases ha : a ∈ t
        · simp [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem (hmem.mpr ha), ih]
        · simp [List.dedup_cons_of_notMem ha, List.dedup_cons_of_notMem (mt hmem.mp ha), ih]
    rw [show patList = v.seq.map Fin.val by rw [hv_seq, List.map_ofFn]; rfl, haux]
  apply List.ext_getElem (by simp [length_canonicalPattern])
  intro k hk1 _; rw [length_canonicalPattern] at hk1
  have hlen_dedup : v.seq.dedup.length = s := by
    have hl := congrArg List.length hdedup_map
    rwa [List.length_map, hdedup_pat, List.length_range] at hl
  have hget_dedup : v.seq.dedup[(p ⟨k, hk1⟩).1]'(by have := hmem_s ⟨k, hk1⟩; omega) =
      v.seq[k]'(by rw [v.length_seq]; exact hk1) := by
    apply Fin.ext
    have hget := (List.ext_getElem_iff.mp (hdedup_map.trans hdedup_pat)).2 (p ⟨k, hk1⟩).1
      (by rw [List.length_map, hlen_dedup]; exact hmem_s ⟨k, hk1⟩)
      (by rw [List.length_range]; exact hmem_s ⟨k, hk1⟩)
    simp only [List.getElem_map, List.getElem_range] at hget; exact hget.trans (by simp [hv_seq])
  have hidx_eq : ∀ (l : List (Fin (D + 3))) (hnd : l.Nodup) (m : ℕ) (hm : m < l.length),
      l.idxOf (l[m]'hm) = m := fun l hnd m hm ↦ by
    induction l generalizing m with
    | nil => simp at hm
    | cons a t ih =>
      cases m with
      | zero => simp
      | succ m' =>
        rw [List.nodup_cons] at hnd
        have hne : a ≠ t[m']'(by simpa using hm) := fun h ↦ hnd.1 (h ▸ List.getElem_mem _)
        simp [List.idxOf_cons, beq_false_of_ne hne, ih hnd.2 m' (by simpa using hm)]
  simp only [canonicalPattern_def', List.getElem_map, List.getElem_ofFn, ← hget_dedup]
  exact hidx_eq v.seq.dedup (List.nodup_dedup v.seq) (p ⟨k, hk1⟩).1 _

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ a ∈ s, f a).eval x = ∑ a ∈ s, (f a).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Polynomial.eval_add, ih, Finset.sum_insert hat]

private lemma eval_descPochhammer_natCast (n s : ℕ) :
    (descPochhammer ℝ s).eval (n : ℝ) = ((n.descFactorial s : ℕ) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [descPochhammer_succ_eval, ih, Nat.descFactorial_succ]
    by_cases h : s ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show n < s by omega), show n - s = 0 by omega]

private noncomputable def alphabetCardPoly : NetworkKind → Polynomial ℝ
  | .deBruijn => Polynomial.X
  | .kautz => Polynomial.X + 1

private lemma eval_alphabetCardPoly (kind : NetworkKind) (d : ℕ) :
    (alphabetCardPoly kind).eval (d : ℝ) = (alphabetCard kind d : ℝ) := by
  cases kind <;> simp [alphabetCardPoly]

private noncomputable def vertexCountPoly (kind : NetworkKind) (D : ℕ) : Polynomial ℝ :=
  match kind with
  | .deBruijn => Polynomial.X ^ D
  | .kautz => Polynomial.X ^ D + Polynomial.X ^ (D - 1)

private lemma eval_vertexCountPoly (kind : NetworkKind) (D d : ℕ) :
    (vertexCountPoly kind D).eval (d : ℝ) = (vertexCount kind d D : ℝ) := by
  cases kind <;> simp [vertexCountPoly]

private noncomputable def inputProbNumPoly (kind : NetworkKind) (D i : ℕ) : Polynomial ℝ :=
  ∑ s ∈ Finset.range (D + 1), ∑ p ∈ (CanonicalPatternSet kind D s).attach,
    (descPochhammer ℝ s).comp (alphabetCardPoly kind) *
      (Polynomial.X ^ i - ∑ k ∈ Finset.range i,
        Polynomial.C (distLayerCoeff kind D (patternRefVertex kind p.1 p.2) i k : ℝ) *
          Polynomial.X ^ k)

private lemma classCount_def' (kind : NetworkKind) (D s : ℕ) :
    classCount kind D s = (CanonicalPatternSet kind D s).card := rfl

private lemma eval_inputProbNumPoly_eq_sum_distLayer_card {kind : NetworkKind} {α : Type*}
    [Fintype α] {d D i : ℕ} (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d)
    (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    (inputProbNumPoly kind D i).eval (d : ℝ) =
      ∑ v : NetworkVertex kind α D, ((distLayerFinset kind D v i).card : ℝ) := by
  classical
  have hD : 1 ≤ D := hi1.trans hiD
  let dRef : ℕ := match kind with | .deBruijn => D + 3 | .kautz => D + 2
  have hd_ref : 2 ≤ dRef := by cases kind <;> dsimp [dRef] <;> omega
  have hcard_ref : Fintype.card (Fin (D + 3)) = alphabetCard kind dRef := by
    cases kind <;> simp [dRef]
  rw [inputProbNumPoly, poly_eval_finset_sum]
  have houter :
      ∑ s ∈ Finset.range (D + 1),
        (∑ p ∈ (CanonicalPatternSet kind D s).attach,
          (descPochhammer ℝ s).comp (alphabetCardPoly kind) *
            (Polynomial.X ^ i - ∑ k ∈ Finset.range i,
              Polynomial.C (distLayerCoeff kind D (patternRefVertex kind p.1 p.2) i k : ℝ) *
                Polynomial.X ^ k)).eval (d : ℝ) =
      ∑ s ∈ Finset.range (D + 1), ∑ p ∈ (CanonicalPatternSet kind D s).attach,
        (((alphabetCard kind d).descFactorial s : ℕ) : ℝ) *
          ((d : ℝ) ^ i - ∑ k ∈ Finset.range i,
            (distLayerCoeff kind D (patternRefVertex kind p.1 p.2) i k : ℝ) * (d : ℝ) ^ k) := by
    refine Finset.sum_congr rfl fun s _ ↦ (poly_eval_finset_sum _ _ _).trans
      (Finset.sum_congr rfl fun p _ ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, eval_alphabetCardPoly,
      eval_descPochhammer_natCast, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      poly_eval_finset_sum, Polynomial.eval_C]
  rw [houter, ← sum_vertexClassesFinset_eq_univ]
  let classesWithSymbols : ℕ → Finset (Finset (NetworkVertex kind α D)) := fun s ↦
    (vertexClassesFinset kind α D).filter (fun C ↦ ∀ v ∈ C, distinctSymbolCount v = s)
  have hpart_classes :
      (Finset.range (D + 1)).biUnion classesWithSymbols = vertexClassesFinset kind α D := by
    ext C; simp only [classesWithSymbols, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hC, _⟩ ↦ hC, fun hC ↦ ?_⟩
    obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp hC
    exact ⟨distinctSymbolCount u, Nat.lt_succ_of_le (u.seq.toFinset_card_le.trans_eq u.length_seq),
      hC, fun v hv ↦ (distinctSymbolCount_eq_of_equiv (mem_vertexClass.mp hv)).symm⟩
  have hdisj_classes : (Finset.range (D + 1) : Set ℕ).PairwiseDisjoint classesWithSymbols := by
    intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro C h1 h2
    obtain ⟨u, hu⟩ := vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp h1).1
    exact hne (((Finset.mem_filter.mp h1).2 u hu).symm.trans ((Finset.mem_filter.mp h2).2 u hu))
  rw [← hpart_classes, Finset.sum_biUnion hdisj_classes]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs_le : s ≤ Fintype.card α
  · have hpat_lt : ∀ v : NetworkVertex kind α D,
        distinctSymbolCount v = s → ∀ x ∈ canonicalPattern v, x < D := fun v hv x hx ↦ by
      have hmx : x ∈ (canonicalPattern v).dedup := List.mem_dedup.mpr hx
      rw [dedup_canonicalPattern, hv, List.mem_range] at hmx
      have := hv.symm.trans_le (v.seq.toFinset_card_le.trans_eq v.length_seq); omega
    have hpat_mem : ∀ (v : NetworkVertex kind α D) (hds : distinctSymbolCount v = s),
        (fun k : Fin D ↦ (⟨(canonicalPattern v)[k.1]'(by rw [length_canonicalPattern]; exact k.2),
          hpat_lt v hds _ (List.getElem_mem _)⟩ : Fin D)) ∈
          CanonicalPatternSet kind D s := fun v hds ↦ by
      have hofn : List.ofFn (fun k : Fin D ↦
          (canonicalPattern v)[k.1]'(by rw [length_canonicalPattern]; exact k.2)) =
          canonicalPattern v :=
        List.ext_getElem (by simp [length_canonicalPattern]) fun _ _ _ ↦ by simp
      rw [mem_canonicalPatternSet, hofn]
      refine ⟨by simpa [hds] using dedup_canonicalPattern v, fun hk ↦ ?_⟩
      subst hk; refine List.isChain_iff_getElem.mpr fun m hm ↦ ?_
      rw [length_canonicalPattern] at hm; intro heq
      exact List.isChain_iff_getElem.mp v.isChain_seq_of_kautz m (by rw [v.length_seq]; exact hm)
        ((seq_eq_iff_canonicalPattern_getElem v (by omega) hm).mpr heq)
    let toPat : ∀ C ∈ classesWithSymbols s, { p // p ∈ CanonicalPatternSet kind D s } :=
      fun C hC ↦
        let v := (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC).1).choose
        have hds := (Finset.mem_filter.mp hC).2 v
          (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC).1).choose_spec
        ⟨fun k ↦ ⟨(canonicalPattern v)[k.1]'(by rw [length_canonicalPattern]; exact k.2),
          hpat_lt v hds _ (List.getElem_mem _)⟩, hpat_mem v hds⟩
    have htoPat_inj : ∀ C₁ (hC₁ : C₁ ∈ classesWithSymbols s) C₂ (hC₂ : C₂ ∈ classesWithSymbols s),
        toPat C₁ hC₁ = toPat C₂ hC₂ → C₁ = C₂ := fun C₁ hC₁ C₂ hC₂ heq ↦ by
      obtain ⟨u₁, hu₁⟩ := mem_vertexClassesFinset.mp (Finset.mem_filter.mp hC₁).1
      obtain ⟨u₂, hu₂⟩ := mem_vertexClassesFinset.mp (Finset.mem_filter.mp hC₂).1
      let v₁ := (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC₁).1).choose
      let v₂ := (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC₂).1).choose
      have hv₁ : v₁ ∈ vertexClass kind D u₁ :=
        hu₁ ▸ (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC₁).1).choose_spec
      have hv₂ : v₂ ∈ vertexClass kind D u₂ :=
        hu₂ ▸ (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC₂).1).choose_spec
      have hpat : canonicalPattern v₁ = canonicalPattern v₂ :=
        List.ext_getElem (by simp [length_canonicalPattern]) fun m hm1 _ ↦ by
          rw [length_canonicalPattern] at hm1
          exact congrArg (fun q : { p // p ∈ CanonicalPatternSet kind D s } ↦ (q.1 ⟨m, hm1⟩).1) heq
      rw [canonicalPattern_eq_iff] at hpat; rw [← hu₁, ← hu₂, vertexClass_eq_iff]
      have heqv := equivalence_vertexPermEquiv kind α D
      exact heqv.trans (mem_vertexClass.mp hv₁)
        (heqv.trans hpat (heqv.symm (mem_vertexClass.mp hv₂)))
    have htoPat_surj : ∀ q ∈ (CanonicalPatternSet kind D s).attach,
        ∃ C, ∃ hC : C ∈ classesWithSymbols s, toPat C hC = q := by
      let img := (classesWithSymbols s).attach.image (fun x ↦ toPat x.1 x.2)
      have himg_eq : img = (CanonicalPatternSet kind D s).attach := by
        refine Finset.eq_of_subset_of_card_le (fun _ _ ↦ Finset.mem_attach _ _) ?_
        rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦
            Subtype.ext (htoPat_inj x₁.1 x₁.2 x₂.1 x₂.2 h)),
          Finset.card_attach, Finset.card_attach, card_vertexClassesFinset_with_symbols kind D s,
          ite_eq_left_iff.mpr (fun h ↦ absurd hs_le h), classCount_def']
      intro q hq; rw [← himg_eq, Finset.mem_image] at hq
      obtain ⟨⟨C, hC⟩, _, rfl⟩ := hq; exact ⟨C, hC, rfl⟩
    refine (Finset.sum_bij toPat (fun _ _ ↦ Finset.mem_attach _ _) htoPat_inj htoPat_surj ?_).symm
    intro C hC
    let v := (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC).1).choose
    have hv : v ∈ C := (vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC).1).choose_spec
    have hds : distinctSymbolCount v = s := (Finset.mem_filter.mp hC).2 v hv
    obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp (Finset.mem_filter.mp hC).1
    have hconst : ∀ w ∈ vertexClass kind D u,
        ((distLayerFinset kind D w i).card : ℝ) = ((distLayerFinset kind D v i).card : ℝ) := by
      intro w hw; have heqv := equivalence_vertexPermEquiv kind α D
      obtain ⟨σ, hσ⟩ := heqv.trans (heqv.symm (mem_vertexClass.mp hv)) (mem_vertexClass.mp hw)
      rw [← hσ, card_distLayerFinset_mapEquiv]
    have hcard_C : (vertexClass kind D u).card = (alphabetCard kind d).descFactorial s := by
      rw [card_vertexClass u, hcard,
        (distinctSymbolCount_eq_of_equiv (mem_vertexClass.mp hv)).trans hds]
    have hpoly_v : ((distLayerFinset kind D v i).card : ℝ) =
        (d : ℝ) ^ i - ∑ k ∈ Finset.range i, (distLayerCoeff kind D v i k : ℝ) * (d : ℝ) ^ k := by
      have hcast : ((distLayerFinset kind D v i).card : ℝ) +
          ∑ k ∈ Finset.range i, (distLayerCoeff kind D v i k : ℝ) * (d : ℝ) ^ k = (d : ℝ) ^ i := by
        exact_mod_cast card_distLayerFinset_add_sum hcard hD v hiD
      linarith
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_C, hpoly_v]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_; congr 2
    have hpat_ref : canonicalPattern v =
        canonicalPattern (patternRefVertex kind (toPat (vertexClass kind D u) hC).1
          (toPat (vertexClass kind D u) hC).2) := by
      rw [canonicalPattern_patternRefVertex]
      exact List.ext_getElem (by simp [length_canonicalPattern]) fun _ _ _ ↦ by simp [toPat, v]
    exact distLayerCoeff_eq_of_same_pattern hd hd_ref hcard hcard_ref hD hiD
      (Finset.mem_range.mp hk) hpat_ref
  · have hdesc0 := Nat.descFactorial_eq_zero_iff_lt.mpr (show alphabetCard kind d < s by omega)
    have hempty : classesWithSymbols s = ∅ := by
      rw [← Finset.card_eq_zero, card_vertexClassesFinset_with_symbols kind D s,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs_le)]
    simp [hdesc0, hempty]

private lemma vertexCountPoly_denom_eval_ne_zero (kind : NetworkKind) {d D : ℕ}
    (hd : 2 ≤ d) (hD : 1 ≤ D) :
    (vertexCountPoly kind D * (vertexCountPoly kind D - 1)).eval (d : ℝ) ≠ 0 := by
  have h2 : (2 : ℝ) ≤ (vertexCount kind d D : ℝ) := by
    exact_mod_cast two_le_vertexCount kind hd hD
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, eval_vertexCountPoly]
  nlinarith

/-- Rational-fraction representation of `P_in(i)` (`1 ≤ i ≤ D`) as a quotient of fixed real
polynomials `N_i(d) / Q(d)` independent of `d` and `α`. -/
theorem exists_ratFun_inputProb (kind : NetworkKind) {D i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D) :
    ∃ P Q : Polynomial ℝ,
      ∀ {d : ℕ}, 2 ≤ d → ∀ {α : Type*} [Fintype α],
        Fintype.card α = alphabetCard kind d →
        Q.eval (d : ℝ) ≠ 0 ∧
        inputProb kind α D i = P.eval (d : ℝ) / Q.eval (d : ℝ) := by
  have hD : 1 ≤ D := hi1.trans hiD
  refine ⟨inputProbNumPoly kind D i, vertexCountPoly kind D * (vertexCountPoly kind D - 1), ?_⟩
  intro d hd α _ hcard
  refine ⟨vertexCountPoly_denom_eval_ne_zero kind hd hD, ?_⟩
  rw [inputProb_eq_sum_distLayer_card kind α hi1,
    eval_inputProbNumPoly_eq_sum_distLayer_card hd hcard hi1 hiD]
  simp [eval_vertexCountPoly, card_networkVertex kind hD hcard]

/-- **Corollary 2, part 2 (`main.tex` line 589)**: For fixed `kind` and `D ≥ 1`, there exist
polynomials `P Q : Polynomial ℝ` (with `Q.eval d ≠ 0` for all `d ≥ 2`) such that for every `d ≥ 2`
and every finite alphabet `α` of cardinality `alphabetCard kind d`, the mean directed distance of
`networkDigraph kind α D` equals `P.eval (d : ℝ) / Q.eval (d : ℝ)`. -/
theorem exists_ratFun_averageDist_networkDigraph (kind : NetworkKind) {D : ℕ} (hD : 1 ≤ D) :
    ∃ P Q : Polynomial ℝ,
      ∀ {d : ℕ}, 2 ≤ d → ∀ {α : Type*} [Fintype α],
        Fintype.card α = alphabetCard kind d →
        Q.eval (d : ℝ) ≠ 0 ∧
        (networkDigraph kind α D).averageDist = P.eval (d : ℝ) / Q.eval (d : ℝ) := by
  let P : Polynomial ℝ :=
    ∑ i ∈ Finset.Icc 1 D, Polynomial.C (i : ℝ) * inputProbNumPoly kind D i
  let Q : Polynomial ℝ := vertexCountPoly kind D * (vertexCountPoly kind D - 1)
  refine ⟨P, Q, ?_⟩
  intro d hd α _ hcard
  refine ⟨vertexCountPoly_denom_eval_ne_zero kind hd hD, ?_⟩
  rw [averageDist_networkDigraph_eq_sum_inputProb hd hcard]
  have hP_eval : P.eval (d : ℝ) =
      ∑ i ∈ Finset.Icc 1 D, (i : ℝ) * (inputProbNumPoly kind D i).eval (d : ℝ) := by
    simp [P, poly_eval_finset_sum]
  have hQ_eval : Q.eval (d : ℝ) =
      (Fintype.card (NetworkVertex kind α D) : ℝ) *
        ((Fintype.card (NetworkVertex kind α D) : ℝ) - 1) := by
    simp [Q, eval_vertexCountPoly, card_networkVertex kind hD hcard]
  rw [hP_eval, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inputProb_eq_sum_distLayer_card kind α (Finset.mem_Icc.mp hi).1,
    eval_inputProbNumPoly_eq_sum_distLayer_card hd hcard
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2, hQ_eval, mul_div_assoc]

end Corollary2

end Papers.arxiv_2203_09918
