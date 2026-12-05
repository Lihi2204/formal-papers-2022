module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rory McClenagan, "Perfectly packing a cube
   by cubes of nearly harmonic sidelength", arXiv:2204.06038, https://arxiv.org/abs/2204.06038v1,
   DOI: https://doi.org/10.4153/s0008439523000140. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06038.HarmonicStep
public import Papers.arxiv_2204_06038.PreliminaryLemmas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Inductive Packing Proposition and Main Cube-Packing Theorem

This module formalizes Section 3 and Theorem `\label{r-main}` of Rory
McClenagan's paper *Perfectly packing a cube by cubes of nearly harmonic sidelength*
(`arXiv:2204.06038`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `exists_harmonic_cube_packing_Ico` (Proposition `\label{r-ind_pack}`): downward-inductive
  packing of cubes of sidelength `n ^ (-t)` (`n₀ ≤ n < n_max`) into any finite interior-disjoint
  brick family of matching tail volume, controlled `δ`-weighted surface area, and bounded height.
* `exists_perfect_harmonic_cube_packing` (Theorem `\label{r-main}`): for `1 < d` and
  `1 / d < t < 1 / (d - 1)`, for every sufficiently large `n₀ : ℕ`, the cubes of sidelength
  `(n₀ + k) ^ (-t)` (`k : ℕ`) perfectly pack a `d`-dimensional cube of volume
  `∑' k : ℕ, ((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t))`.
* `exists_perfect_harmonic_cube_packing_exists_cube`: existential cube formulation of
  `exists_perfect_harmonic_cube_packing` returning an explicit `Q : Brick d` with `Q.IsCube`
  and `volume Q.toSet = ENNReal.ofReal (∑' k : ℕ, ((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t)))`.
* `exists_perfect_harmonic_cube_packing_witness`: unconditional non-degenerate witness
  instantiating `exists_perfect_harmonic_cube_packing` at `d = 2, t = 3 / 4` and
  `d = 3, t = 5 / 12`.

## Source correspondence

* `main.tex` Theorem `\label{r-main}` (lines 82–84, proof
  lines 171–175) and Proposition `\label{r-ind_pack}` (lines 153–167, proof lines 205–219).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06038

open MeasureTheory Set Filter Topology

/-! ### Analytic bounds on power sums and tails -/

section PowerSeriesBounds

private theorem hasDerivAt_rpow_one_sub_div {x p : ℝ} (hx : 0 < x) (hp1 : p ≠ 1) :
    HasDerivAt (fun y : ℝ ↦ y ^ (1 - p) / (1 - p)) (x ^ (-p)) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx.ne')).div_const (1 - p)
  have hval : (1 - p) * x ^ ((1 - p) - 1) / (1 - p) = x ^ (-p) := by
    rw [show (1 - p) - 1 = -p by ring, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp1.symm)]
  rwa [hval] at hd

private theorem rpow_neg_bounds_sub_div {a b p : ℝ} (ha : 0 < a) (hab : a < b)
    (hp0 : 0 < p) (hp1 : p ≠ 1) :
    b ^ (-p) * (b - a) ≤ (b ^ (1 - p) - a ^ (1 - p)) / (1 - p) ∧
      (b ^ (1 - p) - a ^ (1 - p)) / (1 - p) ≤ a ^ (-p) * (b - a) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (1 - p) / (1 - p)
  let L : ℝ → ℝ → ℝ := fun c x ↦ a ^ (1 - p) / (1 - p) + c * (x - a)
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_rpow_one_sub_div (ha.trans_le hx.1) hp1).continuousAt.continuousWithinAt
  have hf_deriv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt f (x ^ (-p)) (Set.Ici x) x := fun x hx ↦
    (hasDerivAt_rpow_one_sub_div (ha.trans_le hx.1) hp1).hasDerivWithinAt
  have hL_cont (c : ℝ) : ContinuousOn (L c) (Set.Icc a b) := by fun_prop
  have hL_deriv (c : ℝ) : ∀ x ∈ Set.Ico a b, HasDerivWithinAt (L c) c (Set.Ici x) x := fun x _ ↦ by
    have hd : HasDerivAt (L c) c x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
      simpa only [mul_one] using (hsub.const_mul c).const_add (a ^ (1 - p) / (1 - p))
    exact hd.hasDerivWithinAt
  have hlo_b := image_le_of_deriv_right_le_deriv_boundary (hL_cont (b ^ (-p))) (hL_deriv _)
    (by simp [L, f]) hf_cont hf_deriv
    (fun x hx ↦ Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hx.2.le (neg_nonpos.mpr hp0.le))
    (Set.right_mem_Icc.mpr hab.le)
  have hhi_b := image_le_of_deriv_right_le_deriv_boundary hf_cont hf_deriv
    (by simp [L, f]) (hL_cont (a ^ (-p))) (hL_deriv _)
    (fun x hx ↦ Real.rpow_le_rpow_of_nonpos ha hx.1 (neg_nonpos.mpr hp0.le))
    (Set.right_mem_Icc.mpr hab.le)
  dsimp [L, f] at hlo_b hhi_b
  rw [sub_div]
  exact ⟨by linarith, by linarith⟩

private theorem sum_Ico_rpow_sub_telescope (p : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b,
        ((((m + 1 : ℕ) : ℝ) ^ (1 - p) - (m : ℝ) ^ (1 - p)) / (1 - p)) =
      ((b : ℝ) ^ (1 - p) - (a : ℝ) ^ (1 - p)) / (1 - p) := by
  refine Nat.le_induction (by simp) (fun k hak ih ↦ ?_) b hab
  rw [Finset.sum_Ico_succ_top hak, ih]; ring

private theorem sum_Ico_rpow_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, ((m + 1 : ℕ) : ℝ) ^ (-p)) ≤
      ((b : ℝ) ^ (1 - p) - (a : ℝ) ^ (1 - p)) / (1 - p) ∧
    ((b : ℝ) ^ (1 - p) - (a : ℝ) ^ (1 - p)) / (1 - p) ≤
      ∑ m ∈ Finset.Ico a b, (m : ℝ) ^ (-p) := by
  rw [← sum_Ico_rpow_sub_telescope p hab]
  have hbnd (m : ℕ) (hm : m ∈ Finset.Ico a b) :=
    rpow_neg_bounds_sub_div (Nat.cast_pos.mpr (ha.trans (Finset.mem_Ico.mp hm).1))
      (by exact_mod_cast Nat.lt_succ_self m : (m : ℝ) < ((m + 1 : ℕ) : ℝ)) hp0 hp1
  exact ⟨Finset.sum_le_sum fun m hm ↦ by simpa [Nat.cast_add] using (hbnd m hm).1,
    Finset.sum_le_sum fun m hm ↦ by simpa [Nat.cast_add] using (hbnd m hm).2⟩

private theorem summable_nat_add_rpow_neg {p : ℝ} (hp : 1 < p) (n₀ : ℕ) :
    Summable (fun k : ℕ ↦ (((n₀ + k : ℕ) : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-p)) := Real.summable_nat_rpow.mpr (by linarith)
  simpa only [add_comm] using (summable_nat_add_iff n₀).mpr h1

private theorem tsum_nat_add_rpow_ge {p : ℝ} (hp : 1 < p) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    (n₀ : ℝ) ^ (1 - p) / (p - 1) ≤ ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-p)) := by
  have hsum := summable_nat_add_rpow_neg hp n₀
  have hlim : Tendsto (fun K : ℕ ↦ ((n₀ : ℝ) ^ (1 - p) - ((n₀ + K : ℕ) : ℝ) ^ (1 - p)) / (p - 1))
      atTop (𝓝 ((n₀ : ℝ) ^ (1 - p) / (p - 1))) := by
    have ht1 : Tendsto (fun K : ℕ ↦ ((n₀ + K : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat n₀).congr fun K ↦ Nat.add_comm K n₀)
    have ht3 : Tendsto (fun K : ℕ ↦ ((n₀ + K : ℕ) : ℝ) ^ (1 - p)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp ht1).congr fun K ↦ by simp [neg_sub]
    simpa only [sub_zero] using (tendsto_const_nhds.sub ht3).div_const (p - 1)
  refine le_of_tendsto' hlim fun K ↦ ?_
  have htel := (sum_Ico_rpow_bounds (zero_lt_one.trans hp) hp.ne' hn₀ (Nat.le_add_right n₀ K)).2
  have hsub : (((n₀ + K : ℕ) : ℝ) ^ (1 - p) - (n₀ : ℝ) ^ (1 - p)) / (1 - p) =
      ((n₀ : ℝ) ^ (1 - p) - ((n₀ + K : ℕ) : ℝ) ^ (1 - p)) / (p - 1) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hsub, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left] at htel
  exact htel.trans
    (hsum.sum_le_tsum (Finset.range K) fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem tsum_nat_add_rpow_le {p : ℝ} (hp : 1 < p) {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-p)) ≤
      ((2 : ℝ) ^ (p - 1) / (p - 1)) * (n₀ : ℝ) ^ (1 - p) := by
  refine (summable_nat_add_rpow_neg hp n₀).tsum_le_of_sum_range_le fun K ↦ ?_
  have hico : ∑ k ∈ Finset.range K, (((n₀ + k : ℕ) : ℝ) ^ (-p)) =
      ∑ m ∈ Finset.Ico (n₀ - 1) (n₀ - 1 + K), ((m + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
  rw [hico]
  have htel := (sum_Ico_rpow_bounds (zero_lt_one.trans hp) hp.ne'
    (by omega : 1 ≤ n₀ - 1) (Nat.le_add_right _ K)).1
  have hsub : (((n₀ - 1 + K : ℕ) : ℝ) ^ (1 - p) - ((n₀ - 1 : ℕ) : ℝ) ^ (1 - p)) / (1 - p) ≤
      ((n₀ - 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1) := by
    rw [show (((n₀ - 1 + K : ℕ) : ℝ) ^ (1 - p) - ((n₀ - 1 : ℕ) : ℝ) ^ (1 - p)) / (1 - p) =
      (((n₀ - 1 : ℕ) : ℝ) ^ (1 - p) - ((n₀ - 1 + K : ℕ) : ℝ) ^ (1 - p)) / (p - 1) by
        rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sub_nonneg.mpr hp.le)
  have hhalf : (n₀ : ℝ) / 2 ≤ ((n₀ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    rw [Nat.cast_sub (by omega : 1 ≤ n₀)]; push_cast; linarith
  have hrpow_half : ((n₀ - 1 : ℕ) : ℝ) ^ (1 - p) ≤ (2 : ℝ) ^ (p - 1) * (n₀ : ℝ) ^ (1 - p) := by
    have h1 := Real.rpow_le_rpow_of_nonpos
      (div_pos (Nat.cast_pos.mpr (by omega)) zero_lt_two) hhalf (by linarith : 1 - p ≤ 0)
    rwa [Real.div_rpow (Nat.cast_nonneg n₀) zero_le_two,
      show (2 : ℝ) ^ (1 - p) = ((2 : ℝ) ^ (p - 1))⁻¹ by
        rw [← Real.rpow_neg zero_le_two, neg_sub], div_inv_eq_mul, mul_comm] at h1
  calc
    ∑ m ∈ Finset.Ico (n₀ - 1) (n₀ - 1 + K), ((m + 1 : ℕ) : ℝ) ^ (-p)
        ≤ ((n₀ - 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1) := htel.trans hsub
    _ ≤ ((2 : ℝ) ^ (p - 1) * (n₀ : ℝ) ^ (1 - p)) / (p - 1) :=
          div_le_div_of_nonneg_right hrpow_half (sub_nonneg.mpr hp.le)
    _ = ((2 : ℝ) ^ (p - 1) / (p - 1)) * (n₀ : ℝ) ^ (1 - p) := by ring

private theorem sum_Ico_one_rpow_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ((n₀ : ℝ) ^ (1 - p) - 1) / (1 - p) ≤ ∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-p)) := by
  simpa using (sum_Ico_rpow_bounds hp0 hp1.ne le_rfl hn₀).2

private theorem sum_Ico_one_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-p)) ≤ (1 + 1 / (1 - p)) * (n₀ : ℝ) ^ (1 - p) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hone_le_rpow : (1 : ℝ) ≤ (n₀ : ℝ) ^ (1 - p) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn₀) h1p_pos.le
  rcases Nat.eq_or_lt_of_le hn₀ with rfl | hgt
  · have hnn : 0 ≤ (1 + 1 / (1 - p)) * (1 : ℝ) ^ (1 - p) := by positivity
    simpa only [Finset.Ico_self, Finset.sum_empty, Nat.cast_one] using hnn
  · rw [Finset.sum_eq_sum_Ico_succ_bot hgt, Nat.cast_one, Real.one_rpow]
    have hico : ∑ k ∈ Finset.Ico 2 n₀, ((k : ℝ) ^ (-p)) =
        ∑ m ∈ Finset.Ico 1 (n₀ - 1), ((m + 1 : ℕ) : ℝ) ^ (-p) := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show n₀ - 2 = n₀ - 1 - 1 by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
    rw [hico]
    have htel := (sum_Ico_rpow_bounds hp0 hp1.ne le_rfl (by omega : 1 ≤ n₀ - 1)).1
    have hsub_le : (((n₀ - 1 : ℕ) : ℝ) ^ (1 - p) - (1 : ℝ) ^ (1 - p)) / (1 - p) ≤
        (n₀ : ℝ) ^ (1 - p) / (1 - p) := by
      refine div_le_div_of_nonneg_right ?_ h1p_pos.le
      have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.sub_le n₀ 1)) h1p_pos.le
      linarith [Real.one_rpow (1 - p)]
    rw [Nat.cast_one] at htel
    calc
      1 + ∑ m ∈ Finset.Ico 1 (n₀ - 1), ((m + 1 : ℕ) : ℝ) ^ (-p)
          ≤ (n₀ : ℝ) ^ (1 - p) + (n₀ : ℝ) ^ (1 - p) / (1 - p) :=
            add_le_add hone_le_rpow (htel.trans hsub_le)
      _ = (1 + 1 / (1 - p)) * (n₀ : ℝ) ^ (1 - p) := by ring

end PowerSeriesBounds

/-! ### Inductive packing proposition and main theorem -/

section MainReductions

private theorem sortedSide_originCube_congr {d : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h : w₁ = w₂) :
    (Brick.originCube d w₁ hw₁).sortedSide = (Brick.originCube d w₂ hw₂).sortedSide := by
  subst h; rfl

private theorem disjoint_openSet_toSet_of_disjoint_openSet {d : ℕ} {A B : Brick d}
    (h : Disjoint (interior A.toSet) (interior B.toSet)) :
    Disjoint (interior A.toSet) B.toSet :=
  Brick.disjoint_toSet_interior_of_disjoint_interior h.symm |>.symm

private theorem exists_slice_brick_width {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (R : Brick d) {W Δ : ℝ} (hW0 : 0 < W) (hΔ0 : 0 < Δ) (hWR : W ≤ R.width) :
    ∃ (S : Brick d) (m : ℕ) (B_rem : Fin m → Brick d),
      W ≤ S.width ∧ S.width ≤ W + Δ ∧ S.height ≤ R.height ∧
      IsBrickRemainderPartition R.toSet (fun _ : Unit ↦ S) B_rem ∧
      brickFamilyWeightedSurf δ B_rem ≤ R.weightedSurf δ ∧
      ∀ j : Fin m, (B_rem j).height ≤ R.height := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty R.sideLen
  have hk₀_w : R.sideLen k₀ = R.width := by
    rw [R.width_eq_sortedSide_zero hd]
    have hge : R.sortedSide ⟨0, hd⟩ ≤ R.sideLen k₀ :=
      R.width_eq_sortedSide_zero hd ▸ R.width_le_sideLen k₀
    obtain ⟨k₁, hk₁⟩ := R.exists_sideLen_eq_width hd
    have hle : R.sideLen k₀ ≤ R.sortedSide ⟨0, hd⟩ := by
      rw [← R.width_eq_sortedSide_zero hd, ← hk₁]
      exact hk₀_min.symm ▸ Finset.inf'_le R.sideLen (Finset.mem_univ k₁)
    exact le_antisymm hle hge
  by_cases hle : R.sideLen k₀ ≤ W + Δ
  · refine ⟨R, 0, Fin.elim0, hWR, hk₀_w ▸ hle, le_rfl, ⟨⟨?_, ?_⟩, ?_⟩, ?_, fun j ↦ Fin.elim0 j⟩
    · rintro (u₁ | j₁) (u₂ | j₂) hne
      · exact absurd (Subsingleton.elim u₁ u₂ ▸ rfl) hne
      · exact Fin.elim0 j₂
      · exact Fin.elim0 j₁
      · exact Fin.elim0 j₁
    · rintro (u | j)
      · exact Set.Subset.rfl
      · exact Fin.elim0 j
    · ext x; simp
    · simp [Brick.weightedSurf_nonneg]
  · push Not at hle
    let cut : ℝ := R.lower k₀ + W
    have hcut_lo : R.lower k₀ < cut := lt_add_of_pos_right _ hW0
    have hcut_hi : cut < R.upper k₀ := by have := R.sideLen_def k₀; dsimp [cut]; linarith
    let S : Brick d := ⟨R.lower, Function.update R.upper k₀ cut, fun k ↦ by
      by_cases hk : k = k₀ <;> simp [hk, hcut_lo, R.lower_lt_upper k]⟩
    let R_rem : Brick d := ⟨Function.update R.lower k₀ cut, R.upper, fun k ↦ by
      by_cases hk : k = k₀ <;> simp [hk, hcut_hi, R.lower_lt_upper k]⟩
    have hS_side (k : Fin d) : S.sideLen k = if k = k₀ then W else R.sideLen k := by
      by_cases hk : k = k₀ <;> simp [S, Brick.sideLen_def, cut, hk]
    have hS_le (k : Fin d) : S.sideLen k ≤ R.sideLen k := by
      rw [hS_side]; split_ifs with hk
      · exact hk ▸ (hk₀_w ▸ hWR)
      · exact le_rfl
    have hRrem_side (k : Fin d) :
        R_rem.sideLen k = if k = k₀ then R.sideLen k₀ - W else R.sideLen k := by
      by_cases hk : k = k₀ <;> simp [R_rem, Brick.sideLen_def, cut, hk]; ring
    have hRrem_le (k : Fin d) : R_rem.sideLen k ≤ R.sideLen k := by
      rw [hRrem_side]; split_ifs with hk
      · subst hk; linarith
      · exact le_rfl
    have hS_w_ge : W ≤ S.width := by
      rw [S.le_width_iff hd]; intro k; rw [hS_side]
      split_ifs with hk
      · exact le_rfl
      · exact hWR.trans (R.width_le_sideLen k)
    have hS_w_le : S.width ≤ W + Δ := by
      have h1 : S.width ≤ S.sideLen k₀ := S.width_le_sideLen k₀
      have h2 : S.sideLen k₀ = W := by simp [hS_side]
      linarith
    have hS_h : S.height ≤ R.height := Brick.height_mono hS_le
    have hRrem_h : R_rem.height ≤ R.height := Brick.height_mono hRrem_le
    have hdisj_SR : Disjoint (interior S.toSet) (interior R_rem.toSet) := by
      rw [Brick.disjoint_interior_iff_exists_coord_sep]; exact ⟨k₀, Or.inl (by simp [S, R_rem])⟩
    refine ⟨S, 1, fun _ ↦ R_rem, hS_w_ge, hS_w_le, hS_h, ⟨⟨?_, ?_⟩, ?_⟩, ?_, fun _ ↦ hRrem_h⟩
    · rintro (u₁ | j₁) (u₂ | j₂) hne
      · exact absurd (Subsingleton.elim u₁ u₂ ▸ rfl) hne
      · exact hdisj_SR
      · exact hdisj_SR.symm
      · exact absurd (Subsingleton.elim j₁ j₂ ▸ rfl) hne
    · rintro (u | j)
      · intro x hx k; dsimp only [Sum.elim_inl] at hx
        have h1 := (hx k).1; have h2 := (hx k).2
        by_cases hk : k = k₀
        · subst hk; dsimp [S] at h1 h2; simp only [Function.update_self] at h1 h2
          exact ⟨h1, h2.trans hcut_hi.le⟩
        · dsimp [S] at h1 h2; simp only [Function.update_of_ne hk] at h1 h2; exact ⟨h1, h2⟩
      · intro x hx k; dsimp only [Sum.elim_inr] at hx
        have h1 := (hx k).1; have h2 := (hx k).2
        by_cases hk : k = k₀
        · subst hk; dsimp [R_rem] at h1 h2; simp only [Function.update_self] at h1 h2
          exact ⟨hcut_lo.le.trans h1, h2⟩
        · dsimp [R_rem] at h1 h2; simp only [Function.update_of_ne hk] at h1 h2; exact ⟨h1, h2⟩
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, Unique.exists_iff, Brick.mem_toSet]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases hxk : x k₀ ≤ cut
        · refine Or.inl fun k ↦ ?_
          by_cases hk : k = k₀
          · subst hk; exact ⟨(hx k).1, by simpa [S] using hxk⟩
          · simp [S, hk, (hx k).1, (hx k).2]
        · refine Or.inr fun k ↦ ?_
          by_cases hk : k = k₀
          · subst hk; exact ⟨by simpa [R_rem] using le_of_not_ge hxk, (hx k).2⟩
          · simp [R_rem, hk, (hx k).1, (hx k).2]
      · rintro (hxS | hxR) k
        · by_cases hk : k = k₀
          · subst hk
            have h1 := (hxS k).1; have h2 := (hxS k).2
            dsimp [S] at h1 h2; simp only [Function.update_self] at h1 h2
            exact ⟨h1, h2.trans hcut_hi.le⟩
          · simpa [S, hk] using hxS k
        · by_cases hk : k = k₀
          · subst hk
            have h1 := (hxR k).1; have h2 := (hxR k).2
            dsimp [R_rem] at h1 h2; simp only [Function.update_self] at h1 h2
            exact ⟨hcut_lo.le.trans h1, h2⟩
          · simpa [R_rem, hk] using hxR k
    · simp only [brickFamilyWeightedSurf_def, Finset.univ_unique, Finset.sum_singleton]
      exact Brick.weightedSurf_mono hδ0 hRrem_le

private theorem replace_brick_in_packing {d : ℕ} {δ : ℝ} {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] (B : ι → Brick d) (i₀ : ι) {k_step : ℕ}
    {P_step : Fin k_step → Brick d} {B_step : μ → Brick d}
    (hB_pack : IsBrickPacking B)
    (hpart : IsBrickRemainderPartition (B i₀).toSet P_step B_step) :
    let B' : Sum {i : ι // i ≠ i₀} μ → Brick d := Sum.elim (fun i ↦ B i.1) B_step
    IsBrickPacking B' ∧
    brickFamilyVol B' + brickFamilyVol P_step = brickFamilyVol B ∧
    brickFamilyWeightedSurf δ B' + (B i₀).weightedSurf δ =
      brickFamilyWeightedSurf δ B + brickFamilyWeightedSurf δ B_step ∧
    ∀ {k_rest : ℕ} (P_rest : Fin k_rest → Brick d),
      IsBrickPackingIn P_rest (⋃ j, (B' j).toSet) →
      IsBrickPackingIn (Fin.append P_step P_rest) (⋃ i, (B i).toSet) := by
  intro B'
  have hB'_sub (j : Sum {i : ι // i ≠ i₀} μ) : (B' j).toSet ⊆ ⋃ i, (B i).toSet := by
    rcases j with i | m
    · exact Set.subset_iUnion (fun i ↦ (B i).toSet) i.1
    · exact (hpart.1.2 (Sum.inr m)).trans (Set.subset_iUnion (fun i ↦ (B i).toSet) i₀)
  have hP_disj_B' (k : Fin k_step) (j : Sum {i : ι // i ≠ i₀} μ) :
      Disjoint (interior (P_step k).toSet) (B' j).toSet := by
    rcases j with i | m
    · exact (disjoint_openSet_toSet_of_disjoint_openSet (hB_pack i.2.symm)).mono_left
        (interior_mono (hpart.1.2 (Sum.inl k)))
    · exact disjoint_openSet_toSet_of_disjoint_openSet
        (hpart.1.1 (show (Sum.inl k : Fin k_step ⊕ μ) ≠ Sum.inr m by simp))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i₁ | m₁) (i₂ | m₂) hne
    · exact hB_pack fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
    · exact (hB_pack i₁.2).mono_right (interior_mono (hpart.1.2 (Sum.inr m₂)))
    · exact ((hB_pack i₂.2).mono_right (interior_mono (hpart.1.2 (Sum.inr m₁)))).symm
    · exact hpart.1.1 (fun h ↦ hne (congrArg Sum.inr (Sum.inr.inj h)))
  · have herase := Finset.add_sum_erase Finset.univ (fun i ↦ (B i).vol) (Finset.mem_univ i₀)
    have hsub : ∑ i : {i : ι // i ≠ i₀}, (B i.1).vol = ∑ i ∈ Finset.univ.erase i₀, (B i).vol :=
      (Finset.sum_subtype (Finset.univ.erase i₀)
        (fun i ↦ Finset.mem_erase.trans ⟨And.left, fun h ↦ ⟨h, Finset.mem_univ i⟩⟩)
        (fun i ↦ (B i).vol)).symm
    have hB'v : brickFamilyVol B' =
        (∑ i ∈ Finset.univ.erase i₀, (B i).vol) + brickFamilyVol B_step := by
      rw [show B' = Sum.elim (fun i : {i : ι // i ≠ i₀} ↦ B i.1) B_step from rfl,
        brickFamilyVol_sumElim, brickFamilyVol_def, hsub]
    have hpart_v := hpart.vol_eq_add
    rw [hB'v]; change _ = (∑ x : ι, (B x).vol); linarith
  · have herase :=
      Finset.add_sum_erase Finset.univ (fun i ↦ (B i).weightedSurf δ) (Finset.mem_univ i₀)
    have hsub : ∑ i : {i : ι // i ≠ i₀}, (B i.1).weightedSurf δ =
        ∑ i ∈ Finset.univ.erase i₀, (B i).weightedSurf δ :=
      (Finset.sum_subtype (Finset.univ.erase i₀)
        (fun i ↦ Finset.mem_erase.trans ⟨And.left, fun h ↦ ⟨h, Finset.mem_univ i⟩⟩)
        (fun i ↦ (B i).weightedSurf δ)).symm
    have hB's : brickFamilyWeightedSurf δ B' =
        (∑ i ∈ Finset.univ.erase i₀, (B i).weightedSurf δ) + brickFamilyWeightedSurf δ B_step := by
      rw [show B' = Sum.elim (fun i : {i : ι // i ≠ i₀} ↦ B i.1) B_step from rfl,
        brickFamilyWeightedSurf_sumElim, brickFamilyWeightedSurf_def, hsub]
    rw [hB's]; change _ = (∑ x : ι, (B x).weightedSurf δ) + _; linarith
  · intro k_rest P_rest hP_rest
    refine ⟨fun x₁ x₂ hne ↦ ?_, fun x ↦ ?_⟩
    · revert hne
      refine Fin.addCases (fun k₁ ↦ ?_) (fun r₁ ↦ ?_) x₁ <;>
        refine Fin.addCases (fun k₂ ↦ ?_) (fun r₂ ↦ ?_) x₂ <;> intro hne
      · simp only [Fin.append_left]
        exact hpart.1.1 (fun h ↦ hne (congrArg (Fin.castAdd k_rest) (Sum.inl.inj h)))
      · simp only [Fin.append_left, Fin.append_right]
        exact ((Set.disjoint_iUnion_right.mpr (hP_disj_B' k₁)).mono_right
          (hP_rest.2 r₂)).mono_right interior_subset
      · simp only [Fin.append_right, Fin.append_left]
        exact (((Set.disjoint_iUnion_right.mpr (hP_disj_B' k₂)).mono_right
          (hP_rest.2 r₁)).mono_right interior_subset).symm
      · simp only [Fin.append_right]
        exact hP_rest.1 (fun h ↦ hne (congrArg (Fin.natAdd k_step) h))
    · refine Fin.addCases (fun k ↦ ?_) (fun r ↦ ?_) x
      · simp only [Fin.append_left]
        exact (hpart.1.2 (Sum.inl k)).trans (Set.subset_iUnion (fun i ↦ (B i).toSet) i₀)
      · simp only [Fin.append_right]
        exact (hP_rest.2 r).trans (Set.iUnion_subset hB'_sub)

/-- **Proposition**: Fix `1 < d`, `1 / d < t < 1 / (d - 1)`, `0 < δ < 1`
with `(d - 1) * t + δ * t < 1`, and positive constants `C_surf` and `C_height`. For a
sufficiently large scale `M` and sufficiently large `N₀` (depending on `M`), whenever
`N₀ ≤ n₀ ≤ n_max` and `B` is a nonempty finite family of pairwise interior-disjoint bricks with
total volume `∑' k : ℕ, ((n₀ + k : ℕ) : ℝ) ^ (-(d * t))`, `δ`-weighted surface area at most
`C_surf * M ^ (-(1 - δ / 2)) * ∑ n ∈ Finset.Ico 1 n₀, (n : ℝ) ^ (-((d - 1) * t + δ * t))`, and
all heights bounded by `C_height`, the union `⋃ i, (B i).toSet` packs the cubes of sidelength
`(n₀ + k) ^ (-t)` for `0 ≤ k < n_max - n₀`. -/
theorem exists_harmonic_cube_packing_Ico {d : ℕ} (hd : 1 < d) {t : ℝ}
    (ht_lo : (1 : ℝ) / (d : ℝ) < t) (ht_hi : t < (1 : ℝ) / ((d - 1 : ℕ) : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (htδ : ((d - 1 : ℕ) : ℝ) * t + δ * t < 1)
    {C_surf C_height : ℝ} (hCsurf : 0 < C_surf) (hCheight : 0 < C_height) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ M' : ℕ, M ≤ M' →
      ∃ (N₀ : ℕ) (hN₀ : 1 ≤ N₀), ∀ (n₀ n_max : ℕ) (hn₀ : N₀ ≤ n₀), n₀ ≤ n_max →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → Brick d),
          IsBrickPacking B →
          brickFamilyVol B = ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t))) →
          brickFamilyWeightedSurf δ B ≤
            C_surf * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
              ∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) * t + δ * t))) →
          (∀ i : ι, (B i).height ≤ C_height) →
          ∃ P : Fin (n_max - n₀) → Brick d,
            IsConfigurationOf
              (fun k : Fin (n_max - n₀) ↦ Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
                (Real.rpow_pos_of_pos
                  (Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one
                    (hN₀.trans hn₀)) k.1)) _)) P ∧
            IsBrickPackingIn P (⋃ i : ι, (B i).toSet) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have ht0 : 0 < t := lt_trans (by positivity) ht_lo
  let p_vol : ℝ := (d : ℝ) * t
  have hp_vol : 1 < p_vol := (div_lt_iff₀' (Nat.cast_pos.mpr hd0)).mp ht_lo
  let α : ℝ := ((d - 1 : ℕ) : ℝ) * t + δ * t
  have hα0 : 0 < α := by
    have hm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  have h1δ0 : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨C_cor, M_min, hC_cor_pos, _, hcor⟩ :=
    exists_efficient_harmonic_cube_step hd ht_lo ht_hi hδ0 hδ1 htδ zero_le_one
  let c_w : ℝ := (1 / (p_vol - 1)) / (C_surf * (1 + 1 / (1 - α)))
  have hc_w_pos : 0 < c_w := by
    have : 0 < p_vol - 1 := sub_pos.mpr hp_vol; have : 0 < 1 - α := sub_pos.mpr htδ; positivity
  let M_w : ℕ := Nat.ceil (((c_w ^ ((1 : ℝ) / (1 - δ)))⁻¹) ^ ((1 - δ) / (δ / 2)))
  let M_s : ℕ := Nat.ceil ((C_cor / C_surf) ^ ((2 : ℝ) / δ))
  let M : ℕ := max M_min (max 1 (max M_w M_s))
  refine ⟨M, (le_max_left 1 _).trans (le_max_right _ _), fun M' hM' ↦ ?_⟩
  have hM'_pos : (0 : ℝ) < (M' : ℝ) :=
    Nat.cast_pos.mpr (by have := (le_max_left 1 _).trans ((le_max_right _ _).trans hM'); omega)
  obtain ⟨N_cor, η₀, hN_cor, hη₀, hstep⟩ := hcor M' ((le_max_left _ _).trans hM')
  let γ : ℝ := 1 - ((d - 1 : ℕ) : ℝ) * t
  have hγ_pos : 0 < γ := by
    have hm : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : ((d - 1 : ℕ) : ℝ) * t < 1 := (lt_div_iff₀' hm).mp ht_hi
    dsimp [γ]; linarith
  let N₀ : ℕ := max N_cor (Nat.ceil (((C_height / (M' : ℝ)) ^ (d - 1) / η₀) ^ ((1 : ℝ) / γ)))
  have hN_cor_le : N_cor ≤ N₀ := le_max_left _ _
  have hN₀ : 1 ≤ N₀ := hN_cor.trans hN_cor_le
  refine ⟨N₀, hN₀, fun n₀ n_max hn₀ hn_le {ι} _ _ B hB_pack hB_vol hB_surf hB_height ↦ ?_⟩
  have hmain : ∀ (rem : ℕ) (n₀ : ℕ) (hn₀ : N₀ ≤ n₀), n₀ ≤ n_max → n_max - n₀ = rem →
      ∀ (ι : Type _) [Fintype ι] [Nonempty ι] (B : ι → Brick d),
        IsBrickPacking B →
        brickFamilyVol B = ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-p_vol)) →
        brickFamilyWeightedSurf δ B ≤
          C_surf * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
            ∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-α)) →
        (∀ i : ι, (B i).height ≤ C_height) →
        ∃ P : Fin (n_max - n₀) → Brick d,
          IsConfigurationOf
            (fun k : Fin (n_max - n₀) ↦ Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
              (Real.rpow_pos_of_pos
                (Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one
                  (hN₀.trans hn₀)) k.1)) _)) P ∧
          IsBrickPackingIn P (⋃ i : ι, (B i).toSet) := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro n₀ hn₀ hn_le hrem ι _ _ B hB_pack hB_vol hB_surf hB_height
      rcases Nat.eq_or_lt_of_le hn_le with rfl | hlt_max
      · exact ⟨fun k ↦ Fin.elim0 ⟨k.1, Nat.sub_self n₀ ▸ k.2⟩,
          fun k ↦ (Nat.not_lt_zero k.1 (Nat.sub_self n₀ ▸ k.2)).elim,
          ⟨fun i ↦ (Nat.not_lt_zero i.1 (Nat.sub_self n₀ ▸ i.2)).elim,
           fun i ↦ (Nat.not_lt_zero i.1 (Nat.sub_self n₀ ▸ i.2)).elim⟩⟩
      · have hn₀1 : 1 ≤ n₀ := hN₀.trans hn₀
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hvol_ge : (n₀ : ℝ) ^ (1 - p_vol) / (p_vol - 1) ≤ brickFamilyVol B :=
          hB_vol ▸ tsum_nat_add_rpow_ge hp_vol hn₀1
        have hico_le := sum_Ico_one_rpow_le hα0 htδ hn₀1
        have hsurf_pos : 0 < brickFamilyWeightedSurf δ B := by
          rw [brickFamilyWeightedSurf_def]
          exact Finset.sum_pos (fun i _ ↦ (B i).weightedSurf_pos δ hd0) Finset.univ_nonempty
        have hsurf_le2 : brickFamilyWeightedSurf δ B ≤
            (C_surf * (1 + 1 / (1 - α))) * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
              (n₀ : ℝ) ^ (1 - α) :=
          (hB_surf.trans (mul_le_mul_of_nonneg_left hico_le (by positivity))).trans_eq (by ring)
        have hratio_ge : c_w * (M' : ℝ) ^ ((1 : ℝ) - δ / 2) * (n₀ : ℝ) ^ (-((1 - δ) * t)) ≤
            brickFamilyVol B / brickFamilyWeightedSurf δ B := by
          have hexp : (1 - p_vol) - (1 - α) = -((1 - δ) * t) := by
            dsimp [p_vol, α]; rw [Nat.cast_sub hd1]; push_cast; ring
          have hrpow_div : (n₀ : ℝ) ^ (1 - p_vol) / (n₀ : ℝ) ^ (1 - α) =
              (n₀ : ℝ) ^ (-((1 - δ) * t)) := by rw [← Real.rpow_sub hn₀_pos, hexp]
          have hM_inv : ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2)))⁻¹ = (M' : ℝ) ^ ((1 : ℝ) - δ / 2) := by
            rw [Real.rpow_neg hM'_pos.le, inv_inv]
          have h1α_pos : 0 < 1 - α := sub_pos.mpr htδ
          have hp_pos : 0 < p_vol - 1 := sub_pos.mpr hp_vol
          have hnum_nn : 0 ≤ (n₀ : ℝ) ^ (1 - p_vol) / (p_vol - 1) := by positivity
          calc
            c_w * (M' : ℝ) ^ ((1 : ℝ) - δ / 2) * (n₀ : ℝ) ^ (-((1 - δ) * t))
                = ((n₀ : ℝ) ^ (1 - p_vol) / (p_vol - 1)) /
                    ((C_surf * (1 + 1 / (1 - α))) * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
                      (n₀ : ℝ) ^ (1 - α)) := by
                  dsimp [c_w]; rw [← hrpow_div, ← hM_inv]; field_simp
            _ ≤ brickFamilyVol B /
                  ((C_surf * (1 + 1 / (1 - α))) * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
                    (n₀ : ℝ) ^ (1 - α)) := div_le_div_of_nonneg_right hvol_ge (by positivity)
            _ ≤ brickFamilyVol B / brickFamilyWeightedSurf δ B :=
                  div_le_div_of_nonneg_left (brickFamilyVol_nonneg B) hsurf_pos hsurf_le2
        have hwidth_ge : (M' : ℝ) * (n₀ : ℝ) ^ (-t) ≤
            (brickFamilyVol B / brickFamilyWeightedSurf δ B) ^ ((1 : ℝ) / (1 - δ)) := by
          have h1 := Real.rpow_le_rpow (by positivity) hratio_ge
            (by positivity : 0 ≤ (1 : ℝ) / (1 - δ))
          have hM_fac : 1 ≤ c_w ^ ((1 : ℝ) / (1 - δ)) * (M' : ℝ) ^ ((δ / 2) / (1 - δ)) := by
            have hceil : ((c_w ^ ((1 : ℝ) / (1 - δ)))⁻¹) ^ ((1 - δ) / (δ / 2)) ≤ (M' : ℝ) :=
              Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans hM')))
            have hrp := Real.rpow_le_rpow (by positivity) hceil
              (by positivity : 0 ≤ (δ / 2) / (1 - δ))
            rw [← Real.rpow_mul (by positivity),
              show ((1 - δ) / (δ / 2)) * ((δ / 2) / (1 - δ)) = 1 by field_simp,
              Real.rpow_one] at hrp
            calc
              1 = c_w ^ ((1 : ℝ) / (1 - δ)) * (c_w ^ ((1 : ℝ) / (1 - δ)))⁻¹ :=
                (mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_w_pos _).ne').symm
              _ ≤ c_w ^ ((1 : ℝ) / (1 - δ)) * (M' : ℝ) ^ ((δ / 2) / (1 - δ)) :=
                mul_le_mul_of_nonneg_left hrp (by positivity)
          have hpow_expand :
              (c_w * (M' : ℝ) ^ ((1 : ℝ) - δ / 2) * (n₀ : ℝ) ^ (-((1 - δ) * t))) ^
                ((1 : ℝ) / (1 - δ)) =
              (c_w ^ ((1 : ℝ) / (1 - δ)) * (M' : ℝ) ^ ((δ / 2) / (1 - δ))) *
                ((M' : ℝ) * (n₀ : ℝ) ^ (-t)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hc_w_pos.le (by positivity),
              ← Real.rpow_mul hM'_pos.le, ← Real.rpow_mul hn₀_pos.le]
            have he1 : ((1 : ℝ) - δ / 2) * ((1 : ℝ) / (1 - δ)) = 1 + (δ / 2) / (1 - δ) := by
              field_simp; ring
            have he2 : -((1 - δ) * t) * ((1 : ℝ) / (1 - δ)) = -t := by field_simp
            rw [he1, he2, Real.rpow_add hM'_pos, Real.rpow_one]; ring
          calc
            (M' : ℝ) * (n₀ : ℝ) ^ (-t)
                = 1 * ((M' : ℝ) * (n₀ : ℝ) ^ (-t)) := (one_mul _).symm
            _ ≤ (c_w ^ ((1 : ℝ) / (1 - δ)) * (M' : ℝ) ^ ((δ / 2) / (1 - δ))) *
                  ((M' : ℝ) * (n₀ : ℝ) ^ (-t)) := mul_le_mul_of_nonneg_right hM_fac (by positivity)
            _ ≤ (brickFamilyVol B / brickFamilyWeightedSurf δ B) ^ ((1 : ℝ) / (1 - δ)) := by
                rw [← hpow_expand]; exact h1
        obtain ⟨i₀, hi₀_w⟩ := brick_exists_width_ge hd0 hδ0.le hδ1 B
        obtain ⟨S, m_sl, B_sl, hS_w1, hS_w2, hS_h, hpart_sl, hsurf_sl, hB_sl_h⟩ :=
          exists_slice_brick_width hd0 hδ0.le (B i₀)
            (mul_pos hM'_pos (Real.rpow_pos_of_pos hn₀_pos _))
            (Real.rpow_pos_of_pos hn₀_pos _) (hwidth_ge.trans hi₀_w)
        have hS_w_band : (M' : ℝ) * (n₀ : ℝ) ^ (-t) ≤ S.width ∧
            S.width ≤ ((M' : ℝ) + 1) * (n₀ : ℝ) ^ (-t) := ⟨hS_w1, hS_w2.trans_eq (by ring)⟩
        have hS_ecc : S.ecc ≤ η₀ * (n₀ : ℝ) := by
          have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
          obtain ⟨kw, hkw⟩ := S.exists_sideLen_eq_width hd0
          have hvol_le : S.vol ≤ S.width * C_height ^ (d - 1) := by
            rw [S.vol_eq_prod_sideLen, ← hkw,
              ← Finset.mul_prod_erase Finset.univ S.sideLen (Finset.mem_univ kw), hkw]
            refine mul_le_mul_of_nonneg_left ?_ S.width_nonneg
            calc
              ∏ k ∈ Finset.univ.erase kw, S.sideLen k
                  ≤ ∏ _k ∈ Finset.univ.erase kw, C_height :=
                    Finset.prod_le_prod₀ (fun k _ ↦ S.sideLen_nonneg k)
                      (fun k _ ↦ (S.sideLen_le_height k).trans (hS_h.trans (hB_height i₀)))
              _ = C_height ^ (d - 1) := by
                    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ kw),
                      Finset.card_fin]
          have hSw_pos : 0 < S.width := S.width_pos hd0
          have hecc1 : S.ecc ≤ (C_height / (M' : ℝ)) ^ (d - 1) *
              (n₀ : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t) := by
            rw [Brick.ecc_def]
            have hpow_d : S.width ^ d = S.width * S.width ^ (d - 1) := by
              cases d with
              | zero => omega
              | succ m => simp [pow_succ']
            rw [hpow_d]
            calc
              S.vol / (S.width * S.width ^ (d - 1))
                  ≤ (S.width * C_height ^ (d - 1)) / (S.width * S.width ^ (d - 1)) :=
                    div_le_div_of_nonneg_right hvol_le (by positivity)
              _ = C_height ^ (d - 1) / S.width ^ (d - 1) := mul_div_mul_left _ _ hSw_pos.ne'
              _ ≤ C_height ^ (d - 1) / ((M' : ℝ) * (n₀ : ℝ) ^ (-t)) ^ (d - 1) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (pow_le_pow_left₀ (by positivity) hS_w1 _)
              _ = (C_height / (M' : ℝ)) ^ (d - 1) * (n₀ : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t) := by
                    rw [mul_pow, div_pow, ← Real.rpow_natCast ((n₀ : ℝ) ^ (-t)),
                      ← Real.rpow_mul hn₀_pos.le, neg_mul, Real.rpow_neg hn₀_pos.le,
                      div_mul_eq_div_div, div_inv_eq_mul, mul_comm t]
          have hpow_γ : ((C_height / (M' : ℝ)) ^ (d - 1) / η₀) ≤ (n₀ : ℝ) ^ γ := by
            have hceil : ((C_height / (M' : ℝ)) ^ (d - 1) / η₀) ^ ((1 : ℝ) / γ) ≤ (n₀ : ℝ) :=
              Nat.ceil_le.mp ((le_max_right _ _).trans hn₀)
            have hrp := Real.rpow_le_rpow (by positivity) hceil hγ_pos.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne',
              Real.rpow_one] at hrp
          calc
            S.ecc ≤ (C_height / (M' : ℝ)) ^ (d - 1) * (n₀ : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t) := hecc1
            _ ≤ (η₀ * (n₀ : ℝ) ^ γ) * (n₀ : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t) := by
                  gcongr; exact ((div_le_iff₀ hη₀).mp hpow_γ).trans_eq (mul_comm _ _)
            _ = η₀ * (n₀ : ℝ) := by
                  rw [mul_assoc, ← Real.rpow_add hn₀_pos]; dsimp [γ]; simp
        obtain ⟨n₀', P_step, m_cor, B_cor, hn₀_lt, _, _, hP_step_conf, hpart_cor, hsurf_cor⟩ :=
          hstep n₀ (hN_cor_le.trans hn₀) S hS_w_band hS_ecc
        have hpart_i₀ : IsBrickRemainderPartition (B i₀).toSet P_step (Sum.elim B_sl B_cor) :=
          isBrickRemainderPartition_trans hpart_sl hpart_cor
        by_cases hdone : n_max ≤ n₀'
        · refine ⟨fun k : Fin (n_max - n₀) ↦ P_step ⟨k.1, by omega⟩,
            fun k ↦ hP_step_conf ⟨k.1, by omega⟩, ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩⟩
          · exact hpart_i₀.1.1 (show (Sum.inl ⟨i.1, by omega⟩ : Fin (n₀' - n₀) ⊕ _) ≠
              Sum.inl ⟨j.1, by omega⟩ by intro h; exact hij (Fin.ext (Fin.mk.inj (Sum.inl.inj h))))
          · exact (hpart_i₀.1.2 (Sum.inl ⟨k.1, by omega⟩)).trans
              (Set.subset_iUnion (fun i ↦ (B i).toSet) i₀)
        · push Not at hdone
          obtain ⟨hB'_pack, hB'_vol, hB'_surf, hB'_append⟩ :=
            replace_brick_in_packing B i₀ hB_pack hpart_i₀
          let B' := Sum.elim (fun i : {i : ι // i ≠ i₀} ↦ B i.1) (Sum.elim B_sl B_cor)
          have hP_vol : brickFamilyVol P_step =
              ∑ k ∈ Finset.range (n₀' - n₀), (((n₀ + k : ℕ) : ℝ) ^ (-p_vol)) := by
            simp only [brickFamilyVol_def]; rw [Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkr : k < n₀' - n₀ := Finset.mem_range.mp hk
            have hite : (if h : k < n₀' - n₀ then (P_step ⟨k, h⟩).vol else 0) =
                (P_step ⟨k, hkr⟩).vol := dite_eq_left_of_eq_true (eq_true hkr)
            rw [hite, hP_step_conf.vol_eq ⟨k, hkr⟩, Brick.vol_originCube, ← Real.rpow_natCast,
              ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul, mul_comm t]
          have hB'_vol_eq : brickFamilyVol B' =
              ∑' k : ℕ, (((n₀' + k : ℕ) : ℝ) ^ (-p_vol)) := by
            have hsplit :=
              ((summable_nat_add_rpow_neg hp_vol n₀).sum_add_tsum_nat_add (n₀' - n₀)).symm
            change brickFamilyVol B' + brickFamilyVol P_step = brickFamilyVol B at hB'_vol
            rw [hB_vol, hP_vol] at hB'_vol
            have hshift : ∑' k : ℕ, (((n₀ + (k + (n₀' - n₀)) : ℕ) : ℝ) ^ (-p_vol)) =
                ∑' k : ℕ, (((n₀' + k : ℕ) : ℝ) ^ (-p_vol)) := by
              congr 1; ext k; congr 2; omega
            linarith
          have : Nonempty (Sum {i : ι // i ≠ i₀} (Fin m_sl ⊕ Fin m_cor)) := by
            by_contra hempty
            have _ : IsEmpty (Sum {i : ι // i ≠ i₀} (Fin m_sl ⊕ Fin m_cor)) :=
              not_nonempty_iff.mp hempty
            have hzero : brickFamilyVol B' = 0 := brickFamilyVol_of_isEmpty B'
            have hpos : 0 < brickFamilyVol B' := by
              rw [hB'_vol_eq]
              exact (summable_nat_add_rpow_neg hp_vol n₀').tsum_pos
                (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 0
                (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
            linarith
          have hC_cor_le : C_cor * ((1 : ℝ) / (M' : ℝ)) ≤
              C_surf * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) := by
            have hceil : (C_cor / C_surf) ^ ((2 : ℝ) / δ) ≤ (M' : ℝ) :=
              Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans hM')))
            have hrp := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ δ / 2)
            rw [← Real.rpow_mul (by positivity),
              show ((2 : ℝ) / δ) * (δ / 2) = 1 by field_simp, Real.rpow_one] at hrp
            calc
              C_cor * ((1 : ℝ) / (M' : ℝ))
                  = (C_cor / C_surf) * (C_surf * (M' : ℝ)⁻¹) := by field_simp
              _ ≤ (M' : ℝ) ^ (δ / 2) * (C_surf * (M' : ℝ)⁻¹) :=
                    mul_le_mul_of_nonneg_right hrp (by positivity)
              _ = C_surf * ((M' : ℝ) ^ (δ / 2) * (M' : ℝ) ^ (-1 : ℝ)) := by
                    rw [Real.rpow_neg_one]; ring
              _ = C_surf * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) := by
                    rw [← Real.rpow_add hM'_pos]; congr 2; ring
          have hB'_surf_le : brickFamilyWeightedSurf δ B' ≤
              C_surf * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
                ∑ n ∈ Finset.Ico 1 n₀', ((n : ℝ) ^ (-α)) := by
            have hsum_step : ∑ k ∈ Finset.range (n₀' - n₀), (((n₀ + k : ℕ) : ℝ) ^ (-α)) =
                ∑ n ∈ Finset.Ico n₀ n₀', ((n : ℝ) ^ (-α)) := by rw [Finset.sum_Ico_eq_sum_range]
            have hstep_s : brickFamilyWeightedSurf δ (Sum.elim B_sl B_cor) ≤
                (B i₀).weightedSurf δ +
                  C_surf * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
                    ∑ n ∈ Finset.Ico n₀ n₀', ((n : ℝ) ^ (-α)) := by
              rw [brickFamilyWeightedSurf_sumElim]
              refine add_le_add hsurf_sl (hsurf_cor.trans ?_)
              rw [hsum_step]
              exact mul_le_mul_of_nonneg_right hC_cor_le
                (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
            have hico_cat :
                (∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-α))) +
                  (∑ n ∈ Finset.Ico n₀ n₀', ((n : ℝ) ^ (-α))) =
                ∑ n ∈ Finset.Ico 1 n₀', ((n : ℝ) ^ (-α)) :=
              Finset.sum_Ico_consecutive _ hn₀1 hn₀_lt.le
            have hB'_surf_eq : brickFamilyWeightedSurf δ B' + (B i₀).weightedSurf δ =
                brickFamilyWeightedSurf δ B +
                  brickFamilyWeightedSurf δ (Sum.elim B_sl B_cor) := hB'_surf
            have hdist := mul_add (C_surf * ((M' : ℝ) ^ (-((1 : ℝ) - δ / 2))))
              (∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-α)))
              (∑ n ∈ Finset.Ico n₀ n₀', ((n : ℝ) ^ (-α)))
            rw [hico_cat] at hdist
            linarith
          have hB'_height : ∀ j : Sum {i : ι // i ≠ i₀} (Fin m_sl ⊕ Fin m_cor),
              (B' j).height ≤ C_height := by
            rintro (i | (j | j))
            · exact hB_height i.1
            · exact (hB_sl_h j).trans (hB_height i₀)
            · rw [Brick.height_le_iff _ hd0]; intro k
              have hsub := hpart_cor.1.2 (Sum.inr j)
              dsimp only [Sum.elim_inr] at hsub
              have hlo_m := hsub (a := WithLp.toLp 2 (B_cor j).lower)
                (fun l ↦ ⟨le_rfl, (B_cor j).lower_le_upper l⟩)
              have hhi_m := hsub (a := WithLp.toLp 2 (B_cor j).upper)
                (fun l ↦ ⟨(B_cor j).lower_le_upper l, le_rfl⟩)
              have hsl : (B_cor j).sideLen k ≤ S.sideLen k := by
                simp only [Brick.sideLen_def]; linarith [(hlo_m k).1, (hhi_m k).2]
              exact hsl.trans ((S.sideLen_le_height k).trans (hS_h.trans (hB_height i₀)))
          obtain ⟨P_rest, hP_rest_conf, hP_rest_pack⟩ :=
            ih (n_max - n₀') (by omega) n₀' (by omega) hdone.le rfl
              (Sum {i : ι // i ≠ i₀} (Fin m_sl ⊕ Fin m_cor))
              B' hB'_pack hB'_vol_eq hB'_surf_le hB'_height
          let e_cat : Fin (n_max - n₀) ≃ Fin ((n₀' - n₀) + (n_max - n₀')) := finCongr (by omega)
          let P : Fin (n_max - n₀) → Brick d := fun k ↦ Fin.append P_step P_rest (e_cat k)
          refine ⟨P, fun k ↦ ?_, ?_⟩
          · dsimp [P]
            by_cases hlt : (k : ℕ) < n₀' - n₀
            · have hk_eq : e_cat k = Fin.castAdd (n_max - n₀') ⟨k.1, hlt⟩ := Fin.ext rfl
              rw [hk_eq, Fin.append_left]
              exact hP_step_conf ⟨k.1, hlt⟩
            · have hge : n₀' - n₀ ≤ (k : ℕ) := Nat.le_of_not_lt hlt
              have hr_lt : (k : ℕ) - (n₀' - n₀) < n_max - n₀' := by omega
              let r₁ : Fin (n_max - n₀') := ⟨(k : ℕ) - (n₀' - n₀), hr_lt⟩
              have hk_eq : e_cat k = Fin.natAdd (n₀' - n₀) r₁ := by
                ext; dsimp [e_cat, r₁]; omega
              rw [hk_eq, Fin.append_right]
              have hidx : n₀' + r₁.1 = n₀ + k.1 := by dsimp [r₁]; omega
              refine (hP_rest_conf r₁).trans (sortedSide_originCube_congr _ _ ?_)
              rw [hidx]
          · have hpack_app := hB'_append P_rest hP_rest_pack
            refine ⟨fun i j hij ↦ hpack_app.1 (e_cat.injective.ne hij),
              fun k ↦ hpack_app.2 (e_cat k)⟩
  exact hmain (n_max - n₀) n₀ hn₀ hn_le rfl ι B hB_pack hB_vol hB_surf hB_height

/-- **Main Theorem**: If `1 < d` and `1 / d < t < 1 / (d - 1)`, then for
every sufficiently large `n₀ : ℕ`, the `d`-dimensional cubes of sidelength `(n₀ + k) ^ (-t)`
(`k : ℕ`) can perfectly pack a `d`-dimensional cube of volume
`∑' k : ℕ, ((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t))`. -/
theorem exists_perfect_harmonic_cube_packing {d : ℕ} (hd : 1 < d) {t : ℝ}
    (ht_lo : (1 : ℝ) / (d : ℝ) < t) (ht_hi : t < (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :
    ∃ (N₀ : ℕ) (hN₀ : 1 ≤ N₀), ∀ (n₀ : ℕ) (hn₀ : N₀ ≤ n₀),
      let V : ℝ := ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t)))
      ∃ (hV : 0 < V),
        HasPerfectBrickPackingIn
          (fun k : ℕ ↦ Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
            (Real.rpow_pos_of_pos
              (Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one
                (hN₀.trans hn₀)) k)) _))
          (Brick.originCube d (V ^ ((1 : ℝ) / (d : ℝ)))
            (Real.rpow_pos_of_pos hV _)).toSet := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd0
  have hm_r : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := lt_trans (by positivity) ht_lo
  let δ : ℝ := (1 : ℝ) / ((d - 1 : ℕ) : ℝ) - t
  have hδ0 : 0 < δ := sub_pos.mpr ht_hi
  have hδ1 : δ < 1 := by
    have h1 : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_self zero_le_one (Nat.one_le_cast.mpr (by omega))
    dsimp [δ]; linarith
  have htδ : ((d - 1 : ℕ) : ℝ) * t + δ * t < 1 := by
    have hfac1 : 0 < 1 - ((d - 1 : ℕ) : ℝ) * t := sub_pos.mpr ((lt_div_iff₀' hm_r).mp ht_hi)
    have hfac2 : 0 < 1 - t / ((d - 1 : ℕ) : ℝ) := by
      have ht1 : t < 1 :=
        ht_hi.trans_le (div_le_self zero_le_one (Nat.one_le_cast.mpr (by omega)))
      have hdiv_le : t / ((d - 1 : ℕ) : ℝ) ≤ t :=
        div_le_self ht0.le (Nat.one_le_cast.mpr (by omega))
      linarith
    have hid : 1 - (((d - 1 : ℕ) : ℝ) * t + δ * t) =
        (1 - ((d - 1 : ℕ) : ℝ) * t) * (1 - t / ((d - 1 : ℕ) : ℝ)) := by
      dsimp [δ]; field_simp; ring
    linarith [mul_pos hfac1 hfac2]
  let p_vol : ℝ := (d : ℝ) * t
  have hp_vol : 1 < p_vol := (div_lt_iff₀' hd_r).mp ht_lo
  let α : ℝ := ((d - 1 : ℕ) : ℝ) * t + δ * t
  have hα0 : 0 < α := by positivity
  let C_tail : ℝ := (2 : ℝ) ^ (p_vol - 1) / (p_vol - 1)
  have hC_tail_pos : 0 < C_tail := by have : 0 < p_vol - 1 := sub_pos.mpr hp_vol; positivity
  let C_height : ℝ := max 1 (C_tail ^ ((1 : ℝ) / (d : ℝ)))
  obtain ⟨M, hM1, hpack_M⟩ := exists_harmonic_cube_packing_Ico hd ht_lo ht_hi hδ0 hδ1 htδ
    zero_lt_one (by positivity : 0 < C_height)
  obtain ⟨N₁, hN₁, hpack⟩ := hpack_M M le_rfl
  let C_surf_const : ℝ :=
    (C_tail ^ (((d : ℝ) - 1 + δ) / (d : ℝ))) * (M : ℝ) ^ ((1 : ℝ) - δ / 2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCs_pos : 0 < C_surf_const := by positivity
  let β : ℝ := (1 - δ) / (d : ℝ)
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hδ1) hd_r
  let N_thr1 : ℕ := Nat.ceil ((2 : ℝ) ^ ((1 : ℝ) / (1 - α)))
  let N_thr2 : ℕ := Nat.ceil ((2 * C_surf_const * (1 - α)) ^ ((1 : ℝ) / β))
  let N₀ : ℕ := max 2 (max N₁ (max N_thr1 N_thr2))
  refine ⟨N₀, by omega, fun n₀ hn₀ ↦ ?_⟩
  have hn₀_2 : 2 ≤ n₀ := (le_max_left 2 _).trans hn₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only
  set V : ℝ := ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-p_vol))
  have hV_pos : 0 < V :=
    (summable_nat_add_rpow_neg hp_vol n₀).tsum_pos
      (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) 0 (Real.rpow_pos_of_pos hn₀_pos _)
  refine ⟨hV_pos, ?_⟩
  let C : Brick d := Brick.originCube d (V ^ ((1 : ℝ) / (d : ℝ))) (Real.rpow_pos_of_pos hV_pos _)
  have hV_le : V ≤ C_tail * (n₀ : ℝ) ^ (1 - p_vol) := tsum_nat_add_rpow_le hp_vol hn₀_2
  have hV_le_tail : V ≤ C_tail := by
    have hrp : (n₀ : ℝ) ^ (1 - p_vol) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (by omega)) (by linarith)
    exact hV_le.trans ((mul_le_mul_of_nonneg_left hrp hC_tail_pos.le).trans_eq (mul_one _))
  have hC_vol : C.vol = V := by
    rw [Brick.vol_originCube, ← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le,
      one_div_mul_cancel hd_r.ne', Real.rpow_one]
  have hC_height : C.height ≤ C_height := by
    have hC_eq : C.height = V ^ ((1 : ℝ) / (d : ℝ)) := by
      have h1 : ∀ k : Fin d, C.sideLen k ≤ V ^ ((1 : ℝ) / (d : ℝ)) := fun k ↦ by simp [C]
      have h2 : V ^ ((1 : ℝ) / (d : ℝ)) ≤ C.height := by
        simpa [C, Brick.width_originCube hd0] using C.width_le_height
      exact le_antisymm ((C.height_le_iff hd0).mpr h1) h2
    rw [hC_eq]
    exact (Real.rpow_le_rpow hV_pos.le hV_le_tail (by positivity)).trans (le_max_right 1 _)
  have hC_surf : C.weightedSurf δ ≤
      (1 : ℝ) * ((M : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
        ∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-α)) := by
    have hws_eq : C.weightedSurf δ = V ^ (((d : ℝ) - 1 + δ) / (d : ℝ)) := by
      rw [(Brick.isCube_originCube _ _).weightedSurf_eq hd0, Brick.width_originCube hd0,
        ← Real.rpow_mul hV_pos.le]
      congr 1; ring
    have hexp_id : (1 - p_vol) * (((d : ℝ) - 1 + δ) / (d : ℝ)) = (1 - α) - β := by
      dsimp [p_vol, α, β]; rw [Nat.cast_sub hd1]; push_cast; field_simp; ring
    have hV_rpow : V ^ (((d : ℝ) - 1 + δ) / (d : ℝ)) ≤
        (C_tail ^ (((d : ℝ) - 1 + δ) / (d : ℝ))) * (n₀ : ℝ) ^ ((1 - α) - β) := by
      have hexp_nn : 0 ≤ ((d : ℝ) - 1 + δ) / (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
        positivity
      calc
        V ^ (((d : ℝ) - 1 + δ) / (d : ℝ))
            ≤ (C_tail * (n₀ : ℝ) ^ (1 - p_vol)) ^ (((d : ℝ) - 1 + δ) / (d : ℝ)) :=
              Real.rpow_le_rpow hV_pos.le hV_le hexp_nn
        _ = (C_tail ^ (((d : ℝ) - 1 + δ) / (d : ℝ))) * (n₀ : ℝ) ^ ((1 - α) - β) := by
              rw [Real.mul_rpow hC_tail_pos.le (by positivity), ← Real.rpow_mul hn₀_pos.le, hexp_id]
    have h1α_pos : 0 < 1 - α := sub_pos.mpr htδ
    have hn₀_1α : 2 ≤ (n₀ : ℝ) ^ (1 - α) := by
      have hceil : (2 : ℝ) ^ ((1 : ℝ) / (1 - α)) ≤ (n₀ : ℝ) :=
        Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hn₀)))
      have hrp := Real.rpow_le_rpow (by positivity) hceil h1α_pos.le
      rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel h1α_pos.ne', Real.rpow_one] at hrp
    have hn₀_β : 2 * C_surf_const * (1 - α) ≤ (n₀ : ℝ) ^ β := by
      have hceil : (2 * C_surf_const * (1 - α)) ^ ((1 : ℝ) / β) ≤ (n₀ : ℝ) :=
        Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hn₀)))
      have hrp := Real.rpow_le_rpow (by positivity) hceil hβ_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hrp
    have hsub_β : (n₀ : ℝ) ^ ((1 - α) - β) ≤
        ((n₀ : ℝ) ^ (1 - α) - 1) / (C_surf_const * (1 - α)) := by
      rw [Real.rpow_sub hn₀_pos, div_le_div_iff₀ (by positivity) (mul_pos hCs_pos h1α_pos)]
      have hhalf : (n₀ : ℝ) ^ (1 - α) ≤ 2 * ((n₀ : ℝ) ^ (1 - α) - 1) := by linarith
      calc
        (n₀ : ℝ) ^ (1 - α) * (C_surf_const * (1 - α))
            ≤ (2 * ((n₀ : ℝ) ^ (1 - α) - 1)) * (C_surf_const * (1 - α)) :=
              mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = ((n₀ : ℝ) ^ (1 - α) - 1) * (2 * C_surf_const * (1 - α)) := by ring
        _ ≤ ((n₀ : ℝ) ^ (1 - α) - 1) * (n₀ : ℝ) ^ β :=
              mul_le_mul_of_nonneg_left hn₀_β (by linarith)
    have hM_inv : (M : ℝ) ^ ((1 : ℝ) - δ / 2) * (M : ℝ) ^ (-((1 : ℝ) - δ / 2)) = 1 := by
      rw [← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero]
    have hico_ge := sum_Ico_one_rpow_ge hα0 htδ (by omega : 1 ≤ n₀)
    have htail_nn : 0 ≤ C_tail ^ (((d : ℝ) - 1 + δ) / (d : ℝ)) := by positivity
    calc
      C.weightedSurf δ ≤ (C_tail ^ (((d : ℝ) - 1 + δ) / (d : ℝ))) * (n₀ : ℝ) ^ ((1 - α) - β) :=
        hws_eq ▸ hV_rpow
      _ ≤ (C_tail ^ (((d : ℝ) - 1 + δ) / (d : ℝ))) *
            (((n₀ : ℝ) ^ (1 - α) - 1) / (C_surf_const * (1 - α))) :=
          mul_le_mul_of_nonneg_left hsub_β htail_nn
      _ = ((M : ℝ) ^ (-((1 : ℝ) - δ / 2))) * (((n₀ : ℝ) ^ (1 - α) - 1) / (1 - α)) := by
          dsimp [C_surf_const]
          have hne1 : (1 - α) ≠ 0 := h1α_pos.ne'
          have hne2 : C_tail ^ (((d : ℝ) - 1 + δ) / (d : ℝ)) ≠ 0 :=
            (Real.rpow_pos_of_pos hC_tail_pos _).ne'
          have hne3 : (M : ℝ) ^ ((1 : ℝ) - δ / 2) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
          rw [show (1 : ℝ) - δ / 2 = (2 - δ) / 2 by ring] at hM_inv
          field_simp [hne1, hne2, hne3]; rw [mul_assoc, hM_inv, mul_one]
      _ ≤ (1 : ℝ) * ((M : ℝ) ^ (-((1 : ℝ) - δ / 2))) *
            ∑ n ∈ Finset.Ico 1 n₀, ((n : ℝ) ^ (-α)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hico_ge (by positivity)
  refine hasPerfectBrickPackingIn_of_forall_nat (Brick.isCompact_toSet C) (fun N ↦ ?_) ?_
  · obtain ⟨P, hP_conf, hP_pack⟩ :=
      hpack n₀ (n₀ + N) ((le_max_left _ _).trans ((le_max_right _ _).trans hn₀))
        (Nat.le_add_right n₀ N) (fun _ : Unit ↦ C)
        (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
        (by simp [hC_vol, V, p_vol, Nat.cast_add])
        (by simpa [brickFamilyWeightedSurf_def, α] using hC_surf)
        (fun _ ↦ hC_height)
    let e_N : Fin N ≃ Fin (n₀ + N - n₀) := finCongr (Nat.add_sub_cancel_left n₀ N).symm
    refine ⟨fun k : Fin N ↦ P (e_N k), fun k ↦ ?_,
      ⟨fun i j hij ↦ hP_pack.1 (e_N.injective.ne hij), fun k ↦ by
        have hk := hP_pack.2 (e_N k)
        rwa [Set.iUnion_const] at hk⟩⟩
    have hidx : n₀ + (e_N k).1 = n₀ + k.1 := by simp [e_N]
    refine (hP_conf (e_N k)).trans (sortedSide_originCube_congr _ _ ?_)
    rw [hidx]
  · rw [Brick.volume_toSet C, hC_vol]
    have hsum_v := summable_nat_add_rpow_neg hp_vol n₀
    have hterm_eq (k : ℕ) :
        ENNReal.ofReal ((Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)).vol) =
        ENNReal.ofReal (((n₀ + k : ℕ) : ℝ) ^ (-p_vol)) := by
      congr 1; rw [Brick.vol_originCube, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        neg_mul, mul_comm t]
    simp_rw [hterm_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum_v).symm

/-- Existential cube formulation of Theorem `\label{r-main}`
(`exists_perfect_harmonic_cube_packing`), returning an explicit `Q : Brick d` with `Q.IsCube` and
Lebesgue measure equal to `ENNReal.ofReal (∑' k : ℕ, ((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t)))`. -/
theorem exists_perfect_harmonic_cube_packing_exists_cube {d : ℕ} (hd : 1 < d) {t : ℝ}
    (ht_lo : (1 : ℝ) / (d : ℝ) < t) (ht_hi : t < (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :
    ∃ (N₀ : ℕ) (hN₀ : 1 ≤ N₀), ∀ (n₀ : ℕ) (hn₀ : N₀ ≤ n₀),
      ∃ (Q : Brick d), Q.IsCube ∧
        MeasureTheory.volume Q.toSet =
          ENNReal.ofReal (∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t)))) ∧
        HasPerfectBrickPackingIn
          (fun k : ℕ ↦ Brick.originCube d (((n₀ + k : ℕ) : ℝ) ^ (-t))
            (Real.rpow_pos_of_pos
              (Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one
                (hN₀.trans hn₀)) k)) _))
          Q.toSet := by
  obtain ⟨N₀, hN₀, hmain⟩ := exists_perfect_harmonic_cube_packing hd ht_lo ht_hi
  refine ⟨N₀, hN₀, fun n₀ hn₀ ↦ ?_⟩
  obtain ⟨hV, hpack⟩ := hmain n₀ hn₀
  let V : ℝ := ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-((d : ℝ) * t)))
  let Q : Brick d := Brick.originCube d (V ^ ((1 : ℝ) / (d : ℝ))) (Real.rpow_pos_of_pos hV _)
  refine ⟨Q, Brick.isCube_originCube _ _, ?_, hpack⟩
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Brick.volume_toSet Q, Brick.vol_originCube, ← Real.rpow_natCast, ← Real.rpow_mul hV.le,
    one_div_mul_cancel hd_ne, Real.rpow_one]

/-- Unconditional non-degenerate witness instantiating Theorem `\label{r-main}`
(`exists_perfect_harmonic_cube_packing`) in dimensions `d = 2` (`t = 3 / 4`) and `d = 3`
(`t = 5 / 12`). -/
theorem exists_perfect_harmonic_cube_packing_witness :
    (∃ (N₂ : ℕ) (hN₂ : 1 ≤ N₂), ∀ (n₀ : ℕ) (hn₀ : N₂ ≤ n₀),
      let V : ℝ := ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-((2 : ℝ) * (3 / 4 : ℝ))))
      ∃ (hV : 0 < V),
        HasPerfectBrickPackingIn
          (fun k : ℕ ↦ Brick.originCube 2 (((n₀ + k : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)))
            (Real.rpow_pos_of_pos
              (Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one
                (hN₂.trans hn₀)) k)) _))
          (Brick.originCube 2 (V ^ ((1 : ℝ) / (2 : ℝ)))
            (Real.rpow_pos_of_pos hV _)).toSet) ∧
    (∃ (N₃ : ℕ) (hN₃ : 1 ≤ N₃), ∀ (n₀ : ℕ) (hn₀ : N₃ ≤ n₀),
      let V : ℝ := ∑' k : ℕ, (((n₀ + k : ℕ) : ℝ) ^ (-((3 : ℝ) * (5 / 12 : ℝ))))
      ∃ (hV : 0 < V),
        HasPerfectBrickPackingIn
          (fun k : ℕ ↦ Brick.originCube 3 (((n₀ + k : ℕ) : ℝ) ^ (-(5 / 12 : ℝ)))
            (Real.rpow_pos_of_pos
              (Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one
                (hN₃.trans hn₀)) k)) _))
          (Brick.originCube 3 (V ^ ((1 : ℝ) / (3 : ℝ)))
            (Real.rpow_pos_of_pos hV _)).toSet) := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      exists_perfect_harmonic_cube_packing (d := 2) (t := 3 / 4)
        (by decide) (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using
      exists_perfect_harmonic_cube_packing (d := 3) (t := 5 / 12)
        (by decide) (by norm_num) (by norm_num)

end MainReductions

end Papers.arxiv_2204_06038
