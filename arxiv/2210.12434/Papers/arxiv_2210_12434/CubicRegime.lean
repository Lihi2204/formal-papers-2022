module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Ren, "Box dimension of the graphs of
   the generalized Weierstrass-type functions", arXiv:2210.12434,
   https://arxiv.org/abs/2210.12434, DOI: https://doi.org/10.3934/dcds.2023068. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CubeBoxDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2210_12434.PlanarSeparation
public import Papers.arxiv_2210_12434.Preliminaries

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Cubic-Regime Open Sets and Box-Counting Dimension

Formalization of the cubic-regime open-set covering refinement and graph box-counting dimension
theorem (`b * lam ^ 3 > c₀`) from Section 3 of Haojie Ren, *Box dimension of the graphs of the
generalized Weierstrass-type functions* (`arXiv:2210.12434v1`), plus a reusable slice-ball graph
dimension assembly theorem.

## Main declarations

- `Papers.arxiv_2210_12434.one_div_lt_of_cubicThreshold_lt`: deduction of `1 / b < lam`.
- `Papers.arxiv_2210_12434.cubic_oneStep_range_add_ball_subset`: one-step planar $b$-adic
  thickening cover.
- `Papers.arxiv_2210_12434.cubic_oneStep_pointwise`,
  `Papers.arxiv_2210_12434.cubic_oneStep_subset`: one-step `weierstrassType` covering refinement.
- `Papers.arxiv_2210_12434.exists_cubic_tower`, `Papers.arxiv_2210_12434.cubic_mStep_subset`:
  coherent inductive digit tower (`Nat.rec`) and $m$-step open-set refinement.
- `Papers.arxiv_2210_12434.cubic_openSet_subset_image_Icc`,
  `Papers.arxiv_2210_12434.ball_subset_image_Icc_of_cubic`: open-set and open-disk inclusions
  inside `W '' [k / b ^ n, (k + 1) / b ^ n]`.
- `Papers.arxiv_2210_12434.adicCubeCoveringNumber_image_Ico_ge_of_ball_subset_image_Icc`,
  `Papers.arxiv_2210_12434.adicCubeCoveringNumber_image_Ico_ge_of_cubic`: slice covering-number
  lower bounds.
- `Papers.arxiv_2210_12434.boxDim_graph_weierstrassType_of_slice_ball`: reusable slice-ball
  dimension assembly.
- `Papers.arxiv_2210_12434.boxDim_weierstrassType_of_cubicThreshold_lt`,
  `Papers.arxiv_2210_12434.exists_cubic_threshold_boxDim_weierstrassType`,
  `Papers.arxiv_2210_12434.exists_cubic_threshold_boxDim_prod_graph`: cubic-regime graph
  box-dimension theorems for `Metric.graphOnUnitInterval` and product graphs in `ℝ × ℝ²`.

## Source correspondence

- Eqs. `(3.6)`–`(3.9)`, line 236 (Section 3):
  `Papers.arxiv_2210_12434.cubic_oneStep_range_add_ball_subset`,
  `Papers.arxiv_2210_12434.cubic_oneStep_subset`, `Papers.arxiv_2210_12434.exists_cubic_tower`,
  `Papers.arxiv_2210_12434.cubic_mStep_subset`.
- Lemma 3.2, Eq. `(3.5)` (Section 3):
  `Papers.arxiv_2210_12434.cubic_openSet_subset_image_Icc`,
  `Papers.arxiv_2210_12434.ball_subset_image_Icc_of_cubic`.
- Theorem 3.1, Eq. `(3.10)` (Section 3):
  `Papers.arxiv_2210_12434.adicCubeCoveringNumber_image_Ico_ge_of_cubic`,
  `Papers.arxiv_2210_12434.exists_cubic_threshold_boxDim_weierstrassType`, and
  `Papers.arxiv_2210_12434.exists_cubic_threshold_boxDim_prod_graph` (via the shared slice-ball
  assembly `Papers.arxiv_2210_12434.boxDim_graph_weierstrassType_of_slice_ball`).

## Formalization notes

Proof displays on lines 233 and 236 of `main.tex` write radius
exponents `n + 4` and `n + m + 2` instead of `n + 3` and `n + m + 1`; the formalization uses the
consistent exponent `n + m + 1`. For Lemma 3.2 and Theorem 3.1, `cubicThreshold L ε < b * lam ^ 3`
already implies `1 / b < lam`. See `README.md#formalization-notes` for Section 3 display notes on
Eq. `(3.10)` (lines 261 and 264) and Definition 3.1 (lines 246–247).
-/

@[expose] public section

namespace Papers.arxiv_2210_12434

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### One-step and $m$-step open-set refinement in the cubic regime -/

/-- `cubicThreshold L ε < b * lam ^ 3` with `0 < lam < 1` and `1 ≤ b` implies `1 / b < lam`. -/
theorem one_div_lt_of_cubicThreshold_lt {L ε lam : ℝ} {b : ℕ}
    (hL : 0 < L) (hε : 0 < ε) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 1 ≤ b)
    (hc : cubicThreshold L ε < (b : ℝ) * lam ^ 3) : 1 / (b : ℝ) < lam :=
  (div_lt_iff₀' (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ))).mpr
    (cubicThreshold_error_bound hL hε hlam0 hlam1 hb hc).1

section CubicRefinement

variable {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} {ε lam : ℝ} {b : ℕ}

/-- One-step planar thickening inclusion: `Set.range φ + Metric.ball 0 (ε * lam)` is covered by
`{φ (j / b)} + lam • Set.range φ + Metric.ball 0 (L / b)` over `j : Fin b`. -/
theorem cubic_oneStep_range_add_ball_subset (hφ_lip : LipschitzWith L φ)
    (hφ_per : Function.Periodic φ 1) (hsep : SeparatesBallFromInfty (Set.range φ) ε)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Set.range φ + Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) ⊆
      ⋃ j : Fin b, ({φ ((j : ℝ) / (b : ℝ))} : Set (EuclideanSpace ℝ (Fin 2))) +
        lam • Set.range φ + Metric.ball 0 ((L : ℝ) / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hL_pos : 0 < (L : ℝ) := lipschitz_pos_of_separatesBallFromInfty hφ_lip hφ_per hsep
  intro x hx
  rcases mem_iUnion₂.mp
      (range_add_ball_subset_iUnion_smul hφ_lip.continuous hφ_per hsep hlam0 hlam1 hx) with
    ⟨s, hs, y', hy', hxy⟩
  have hs0 : 0 ≤ s * (b : ℝ) := mul_nonneg hs.1 hb_pos.le
  let j : Fin b :=
    ⟨⌊s * (b : ℝ)⌋₊, (Nat.floor_lt hs0).mpr ((mul_lt_iff_lt_one_left hb_pos).mpr hs.2)⟩
  have hs_ge : (j : ℝ) / (b : ℝ) ≤ s := (div_le_iff₀ hb_pos).mpr (Nat.floor_le hs0)
  have hs_lt : s < (j : ℝ) / (b : ℝ) + 1 / (b : ℝ) := by
    rw [← add_div]; exact (lt_div_iff₀ hb_pos).mpr (Nat.lt_floor_add_one (s * (b : ℝ)))
  have hs_dist : dist s ((j : ℝ) / (b : ℝ)) < 1 / (b : ℝ) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]; linarith
  have hq_ball : φ s - φ ((j : ℝ) / (b : ℝ)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ((L : ℝ) / (b : ℝ)) := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact (hφ_lip.dist_le_mul _ _).trans_lt
      ((mul_lt_mul_of_pos_left hs_dist hL_pos).trans_eq (mul_one_div _ _))
  refine mem_iUnion.mpr ⟨j, φ ((j : ℝ) / (b : ℝ)) + lam • y',
    ⟨φ ((j : ℝ) / (b : ℝ)), mem_singleton _, lam • y', smul_mem_smul_set hy', rfl⟩,
    φ s - φ ((j : ℝ) / (b : ℝ)), hq_ball, ?_⟩
  dsimp only; rw [← hxy]; abel_nf

/-- Pointwise one-step cubic refinement:
`W(z_{n, k}) + lam ^ n • y + p - lam ^ n • φ 0 = W(z_{n + 1, k * b + j}) + lam ^ (n + 1) • y' + p'`
with `j : Fin b`, `y' ∈ Set.range φ`, and `‖p'‖ < ε * lam ^ (n + 2)`. -/
theorem cubic_oneStep_pointwise (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3)
    (n k : ℕ) {y p : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Set.range φ)
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 1))) :
    ∃ (j : Fin b) (y' p' : EuclideanSpace ℝ (Fin 2)),
      y' ∈ Set.range φ ∧ p' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 2)) ∧
      weierstrassType φ lam (b : ℝ) (adicNode b n k) + lam ^ n • y + p - lam ^ n • φ 0 =
        weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) +
          lam ^ (n + 1) • y' + p' := by
  have hL_pos : 0 < (L : ℝ) := lipschitz_pos_of_separatesBallFromInfty hφ_lip hφ_per hsep
  have hlamn_pos : 0 < lam ^ n := pow_pos hlam0 n
  have ⟨hblam, herr⟩ := cubicThreshold_error_bound hL_pos hsep.1 hlam0 hlam1 (by omega) hc
  let p₀ : EuclideanSpace ℝ (Fin 2) := (lam ^ n)⁻¹ • p
  have hp₀ : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlamn_pos, inv_mul_lt_iff₀ hlamn_pos]
    simpa only [pow_succ, mul_left_comm] using hp
  rcases mem_iUnion.mp (cubic_oneStep_range_add_ball_subset hφ_lip hφ_per hsep hb hlam0 hlam1
    (add_mem_add hy hp₀)) with ⟨j, u, ⟨v, hv, w, hw, rfl⟩, q₁, hq₁, hEq⟩
  rcases mem_singleton_iff.mp hv with rfl
  rcases mem_smul_set.mp hw with ⟨y', hy', rfl⟩
  let err₁ := (lam ^ n)⁻¹ • (weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
      weierstrassType φ lam (b : ℝ) (adicNode b n k)) - (φ ((j : ℝ) / (b : ℝ)) - φ 0)
  have herr₁ := norm_scaled_weierstrassType_sub_le hφ_lip hφ_per hb hlam0 hlam1 hblam n k j j.isLt
  dsimp only at herr₁
  rw [mul_div_assoc] at herr₁
  have hq₁_norm : ‖q₁‖ < (L : ℝ) * (b : ℝ)⁻¹ := by
    rw [mem_ball_zero_iff, ← mul_one_div, one_div] at hq₁; exact hq₁
  have hq'_norm : ‖q₁ - err₁‖ < ε * lam ^ 2 := calc
    ‖q₁ - err₁‖ ≤ ‖q₁‖ + ‖err₁‖ := norm_sub_le q₁ err₁
    _ < (L : ℝ) * ((b : ℝ)⁻¹ + ((b : ℝ) * lam)⁻¹ / (1 - ((b : ℝ) * lam)⁻¹)) := by
      rw [mul_add]; exact add_lt_add_of_lt_of_le hq₁_norm herr₁
    _ < ε * lam ^ 2 := herr
  let p' : EuclideanSpace ℝ (Fin 2) := lam ^ n • (q₁ - err₁)
  have hp' : p' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 2)) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hlamn_pos]
    exact (mul_lt_mul_of_pos_left hq'_norm hlamn_pos).trans_eq (by rw [pow_add]; ring)
  refine ⟨j, y', p', hy', hp', ?_⟩
  have hlamn_p₀ : lam ^ n • p₀ = p := by simp [p₀, smul_smul, mul_inv_cancel₀ hlamn_pos.ne']
  have hlamn_err : lam ^ n • err₁ = weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
      weierstrassType φ lam (b : ℝ) (adicNode b n k) - lam ^ n • (φ ((j : ℝ) / (b : ℝ)) - φ 0) := by
    simp only [err₁, smul_sub, smul_smul, mul_inv_cancel₀ hlamn_pos.ne', one_smul]
  rw [← hlamn_p₀, add_assoc (weierstrassType φ lam (b : ℝ) (adicNode b n k)), ← smul_add,
    ← hEq, smul_add, smul_add, smul_smul, ← pow_succ,
    show p' = lam ^ n • q₁ - lam ^ n • err₁ from smul_sub _ _ _, hlamn_err, smul_sub]
  abel

/-- Set-inclusion form of the one-step cubic open-set refinement. -/
theorem cubic_oneStep_subset (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3) (n k : ℕ) :
    ({weierstrassType φ lam (b : ℝ) (adicNode b n k)} : Set (EuclideanSpace ℝ (Fin 2))) +
        lam ^ n • Set.range φ + Metric.ball 0 (ε * lam ^ (n + 1)) - {lam ^ n • φ 0} ⊆
      ⋃ j : Fin b,
        ({weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j))} :
          Set (EuclideanSpace ℝ (Fin 2))) +
          lam ^ (n + 1) • Set.range φ + Metric.ball 0 (ε * lam ^ (n + 2)) := by
  rintro z ⟨a, ⟨u, ⟨v, hv, w, hw, huv⟩, p, hp, hua⟩, c, hc_mem, hcz⟩
  rcases mem_smul_set.mp hw with ⟨y, hy, rfl⟩
  rw [mem_singleton_iff] at hv hc_mem; subst hv hc_mem huv hua hcz
  obtain ⟨j, y', p', hy', hp', hEq⟩ :=
    cubic_oneStep_pointwise hφ_lip hφ_per hsep hb hlam0 hlam1 hc n k hy hp
  refine mem_iUnion.mpr ⟨j, ?_⟩
  dsimp only; rw [hEq]
  exact ⟨_, ⟨_, mem_singleton _, _, smul_mem_smul_set hy', rfl⟩, p', hp', rfl⟩

/-- Coherent inductive tower of $b$-adic digits and node indices via `Nat.rec`. -/
theorem exists_cubic_tower (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3)
    (n k : ℕ) {y₀ p₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ Set.range φ)
    (hp₀ : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 1))) :
    ∃ (k_seq r_seq : ℕ → ℕ) (j_seq : ℕ → Fin b) (y_seq p_seq : ℕ → EuclideanSpace ℝ (Fin 2)),
      k_seq 0 = k ∧ (∀ m, k_seq (m + 1) = k_seq m * b + j_seq m) ∧
      (∀ m, k_seq m = k * b ^ m + r_seq m ∧ r_seq m < b ^ m) ∧
      (∀ m, y_seq m ∈ Set.range φ) ∧
      (∀ m, p_seq m ∈ Metric.ball 0 (ε * lam ^ (n + m + 1))) ∧
      (∀ m, weierstrassType φ lam (b : ℝ) (adicNode b n k) + lam ^ n • y₀ + p₀ -
          (∑ i ∈ Finset.range m, lam ^ (n + i)) • φ 0 =
        weierstrassType φ lam (b : ℝ) (adicNode b (n + m) (k_seq m)) +
          lam ^ (n + m) • y_seq m + p_seq m) := by
  classical
  let W := weierstrassType φ lam (b : ℝ)
  let State (m : ℕ) :=
    { q : ℕ × ℕ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) //
      q.1 = k * b ^ m + q.2.1 ∧ q.2.1 < b ^ m ∧
      q.2.2.1 ∈ Set.range φ ∧ q.2.2.2 ∈ Metric.ball 0 (ε * lam ^ (n + m + 1)) ∧
      W (adicNode b n k) + lam ^ n • y₀ + p₀ - (∑ i ∈ Finset.range m, lam ^ (n + i)) • φ 0 =
        W (adicNode b (n + m) q.1) + lam ^ (n + m) • q.2.2.1 + q.2.2.2 }
  let base : State 0 := ⟨(k, 0, y₀, p₀), by simp [hy₀, hp₀]⟩
  let step : ∀ (m : ℕ) (st : State m),
      Σ' (j : Fin b) (st' : State (m + 1)), st'.1.1 = st.1.1 * b + j := fun m st ↦ by
    rcases st with ⟨⟨k_m, r_m, y_m, p_m⟩, hkm, hrm, hym, hpm, heq_m⟩
    have hex := cubic_oneStep_pointwise hφ_lip hφ_per hsep hb hlam0 hlam1 hc (n + m) k_m hym hpm
    let j : Fin b := hex.choose
    let y' := hex.choose_spec.choose
    let p' := hex.choose_spec.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec.choose_spec
    have hr' : r_m * b + j < b ^ (m + 1) := calc
      r_m * b + j < (r_m + 1) * b := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left j.isLt _
      _ ≤ b ^ m * b := Nat.mul_le_mul_right b hrm
      _ = b ^ (m + 1) := (pow_succ b m).symm
    have heq' : W (adicNode b n k) + lam ^ n • y₀ + p₀ -
        (∑ i ∈ Finset.range (m + 1), lam ^ (n + i)) • φ 0 =
        W (adicNode b (n + (m + 1)) (k_m * b + j)) + lam ^ (n + (m + 1)) • y' + p' := by
      rw [Finset.sum_range_succ, add_smul, ← sub_sub, heq_m, show n + (m + 1) = n + m + 1 by omega]
      exact hspec.2.2
    exact ⟨j, ⟨(k_m * b + j, r_m * b + j, y', p'), ⟨by
      dsimp only at hkm ⊢; rw [hkm, pow_succ]; ring, hr', hspec.1,
      by simpa only [show n + (m + 1) + 1 = n + m + 2 by omega] using hspec.2.1, heq'⟩⟩, rfl⟩
  let tower : ∀ m : ℕ, State m := Nat.rec base (fun m st ↦ (step m st).2.1)
  exact ⟨fun m ↦ (tower m).1.1, fun m ↦ (tower m).1.2.1, fun m ↦ (step m (tower m)).1,
    fun m ↦ (tower m).1.2.2.1, fun m ↦ (tower m).1.2.2.2, rfl,
    fun m ↦ (step m (tower m)).2.2, fun m ↦ ⟨(tower m).2.1, (tower m).2.2.1⟩,
    fun m ↦ (tower m).2.2.2.1, fun m ↦ (tower m).2.2.2.2.1, fun m ↦ (tower m).2.2.2.2.2⟩

/-- $m$-step open-set refinement in the cubic regime. -/
theorem cubic_mStep_subset (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3) (n k m : ℕ) :
    ({weierstrassType φ lam (b : ℝ) (adicNode b n k)} : Set (EuclideanSpace ℝ (Fin 2))) +
        lam ^ n • Set.range φ + Metric.ball 0 (ε * lam ^ (n + 1)) -
        {(lam ^ n * ((1 - lam ^ m) / (1 - lam))) • φ 0} ⊆
      ⋃ j ∈ Finset.range (b ^ m),
        ({weierstrassType φ lam (b : ℝ) (adicNode b (n + m) (k * b ^ m + j))} :
          Set (EuclideanSpace ℝ (Fin 2))) +
          lam ^ (n + m) • Set.range φ + Metric.ball 0 (ε * lam ^ (n + m + 1)) := by
  rintro z ⟨a, ⟨u, ⟨v, hv, w, hw, huv⟩, p₀, hp₀, hua⟩, c, hc_mem, hcz⟩
  rcases mem_smul_set.mp hw with ⟨y₀, hy₀, rfl⟩
  rw [mem_singleton_iff] at hv hc_mem; subst hv hc_mem huv hua hcz
  obtain ⟨k_seq, r_seq, _, y_seq, p_seq, _, _, hkr, hy_seq, hp_seq, hEq⟩ :=
    exists_cubic_tower hφ_lip hφ_per hsep hb hlam0 hlam1 hc n k hy₀ hp₀
  have hsum : ∑ i ∈ Finset.range m, lam ^ (n + i) = lam ^ n * ((1 - lam ^ m) / (1 - lam)) := by
    simp_rw [pow_add lam n, ← Finset.mul_sum, geom_sum_eq hlam1.ne m]
    field_simp [(sub_pos.mpr hlam1).ne', show lam - 1 ≠ 0 by linarith]; ring
  have hm_eq := hEq m
  rw [hsum, (hkr m).1] at hm_eq
  refine mem_iUnion₂.mpr ⟨r_seq m, Finset.mem_range.mpr (hkr m).2, ?_⟩
  dsimp only; rw [hm_eq]
  exact ⟨_, ⟨_, mem_singleton _, _, smul_mem_smul_set (hy_seq m), rfl⟩, p_seq m, hp_seq m, rfl⟩

/-! ### Open-set and slice-ball inclusions (Lemma 3.2) -/

/-- Open-set inclusion in the cubic regime:
`{W(z_{n, k}) - (lam ^ n / (1 - lam)) • φ 0} + lam ^ n • (range φ + ball 0 (ε * lam))`
is contained in `W '' [k / b ^ n, (k + 1) / b ^ n]`. -/
theorem cubic_openSet_subset_image_Icc (hφ_lip : LipschitzWith L φ)
    (hφ_per : Function.Periodic φ 1) (hsep : SeparatesBallFromInfty (Set.range φ) ε)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3) (n k : ℕ) :
    ({weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0} :
        Set (EuclideanSpace ℝ (Fin 2))) +
        lam ^ n • (Set.range φ + Metric.ball 0 (ε * lam)) ⊆
      weierstrassType φ lam (b : ℝ) ''
        Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := by
  rintro z ⟨a, ha, u, hu, hzu⟩
  rcases mem_smul_set.mp hu with ⟨_, ⟨y₀, hy₀, q₀, hq₀, rfl⟩, rfl⟩
  rw [mem_singleton_iff] at ha; subst ha hzu
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  have hlamn_pos : (0 : ℝ) < lam ^ n := pow_pos hlam0 n
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam0]
  let p₀ : EuclideanSpace ℝ (Fin 2) := lam ^ n • q₀
  have hp₀ : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 1)) := by
    rw [mem_ball_zero_iff] at hq₀ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlamn_pos]
    exact (mul_lt_mul_of_pos_left hq₀ hlamn_pos).trans_eq (by rw [pow_succ]; ring)
  obtain ⟨k_seq, r_seq, j_seq, y_seq, p_seq, hk0, hstep_k, hkr, hy_seq, hp_seq, hEq⟩ :=
    exists_cubic_tower hφ_lip hφ_per hsep hb hlam0 hlam1 hc n k hy₀ hp₀
  let x : ℕ → ℝ := fun m ↦ adicNode b (n + m) (k_seq m)
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun m ↦ by
    dsimp only [x]
    rw [show n + (m + 1) = n + m + 1 by omega, hstep_k m, adicNode_mul_add (by omega)]
    exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hb_pos.le _))
  have hx_bdd : ∀ m, x m ≤ ((k : ℝ) + 1) / (b : ℝ) ^ n := fun m ↦ by
    dsimp only [x]
    rw [adicNode_def, pow_add, ← div_div, div_right_comm, div_le_div_iff_of_pos_right hbn_pos]
    have hk_le : k_seq m ≤ (k + 1) * b ^ m := by
      rw [(hkr m).1]; exact (Nat.add_le_add_left (hkr m).2.le _).trans_eq (by ring)
    exact (div_le_iff₀ (pow_pos hb_pos m)).mpr (by exact_mod_cast hk_le)
  let sStar : ℝ := ⨆ m : ℕ, x m
  have hW_tend : Tendsto (fun m ↦ weierstrassType φ lam (b : ℝ) (x m)) atTop
      (𝓝 (weierstrassType φ lam (b : ℝ) sStar)) :=
    (continuous_weierstrassType hφ_lip.continuous hφ_per hlam_abs).continuousAt.tendsto.comp
      (tendsto_atTop_ciSup hx_mono ⟨((k : ℝ) + 1) / (b : ℝ) ^ n, forall_mem_range.mpr hx_bdd⟩)
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuous_periodic hφ_lip.continuous hφ_per
  have hpow_zero := tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
  have hy_tend : Tendsto (fun m : ℕ ↦ lam ^ (n + m) • y_seq m) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (by simpa only [mul_zero] using hpow_zero.const_mul (lam ^ n * M)))
    obtain ⟨t, ht⟩ := hy_seq m
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hlam0 _), pow_add]
    calc lam ^ n * lam ^ m * ‖y_seq m‖ = lam ^ n * ‖y_seq m‖ * lam ^ m := by ring
      _ ≤ lam ^ n * M * lam ^ m := by gcongr; exact ht ▸ hM t
  have hp_tend : Tendsto p_seq atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (by simpa only [mul_zero] using hpow_zero.const_mul (ε * lam ^ (n + 1))))
    have hm := mem_ball_zero_iff.mp (hp_seq m)
    rw [show n + m + 1 = (n + 1) + m by omega, pow_add] at hm; nlinarith [hm]
  have hgeom : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, lam ^ (n + i)) atTop
      (𝓝 (lam ^ n / (1 - lam))) := by
    simp_rw [pow_add lam n, ← Finset.mul_sum]
    have hgt := (summable_geometric_of_lt_one hlam0.le hlam1).hasSum.tendsto_sum_nat
    rw [tsum_geometric_of_lt_one hlam0.le hlam1] at hgt
    simpa only [div_eq_mul_inv] using hgt.const_mul (lam ^ n)
  have hlhs_tend : Tendsto (fun m ↦ weierstrassType φ lam (b : ℝ) (adicNode b n k) +
      lam ^ n • y₀ + p₀ - (∑ i ∈ Finset.range m, lam ^ (n + i)) • φ 0) atTop
      (𝓝 (weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0 +
        lam ^ n • (y₀ + q₀))) := by
    rw [show weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0 +
        lam ^ n • (y₀ + q₀) = weierstrassType φ lam (b : ℝ) (adicNode b n k) + lam ^ n • y₀ +
        p₀ - (lam ^ n / (1 - lam)) • φ 0 by simp only [p₀, smul_add]; abel]
    exact tendsto_const_nhds.sub (hgeom.smul tendsto_const_nhds)
  rw [show (fun m ↦ weierstrassType φ lam (b : ℝ) (adicNode b n k) + lam ^ n • y₀ + p₀ -
      (∑ i ∈ Finset.range m, lam ^ (n + i)) • φ 0) =
      (fun m ↦ weierstrassType φ lam (b : ℝ) (x m) + lam ^ (n + m) • y_seq m + p_seq m)
    from funext hEq] at hlhs_tend
  exact ⟨sStar, ⟨(by simp [x, hk0, adicNode_def] : x 0 = (k : ℝ) / (b : ℝ) ^ n) ▸
      le_ciSup ⟨((k : ℝ) + 1) / (b : ℝ) ^ n, forall_mem_range.mpr hx_bdd⟩ 0, ciSup_le hx_bdd⟩,
    tendsto_nhds_unique (by simpa only [add_zero] using (hW_tend.add hy_tend).add hp_tend)
      hlhs_tend⟩

/-- Open-disk specialization of `cubic_openSet_subset_image_Icc` using `φ 0 ∈ Set.range φ`. -/
theorem ball_subset_image_Icc_of_cubic (hφ_lip : LipschitzWith L φ)
    (hφ_per : Function.Periodic φ 1) (hsep : SeparatesBallFromInfty (Set.range φ) ε)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3) (n k : ℕ) :
    Metric.ball (weierstrassType φ lam (b : ℝ) (adicNode b n k) -
        (lam ^ n / (1 - lam)) • φ 0 + lam ^ n • φ 0) (ε * lam ^ (n + 1)) ⊆
      weierstrassType φ lam (b : ℝ) ''
        Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := by
  have hlamn_pos : 0 < lam ^ n := pow_pos hlam0 n
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  let w := weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0
  let q₀ : EuclideanSpace ℝ (Fin 2) := (lam ^ n)⁻¹ • (z - (w + lam ^ n • φ 0))
  have hq₀ : q₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlamn_pos,
      inv_mul_lt_iff₀ hlamn_pos]
    simpa only [w, pow_succ, mul_left_comm, mul_assoc] using hz
  refine cubic_openSet_subset_image_Icc hφ_lip hφ_per hsep hb hlam0 hlam1 hc n k
    ⟨w, mem_singleton w, lam ^ n • (φ 0 + q₀),
      smul_mem_smul_set (add_mem_add (mem_range_self 0) hq₀), ?_⟩
  simp only [q₀, smul_add, smul_smul, mul_inv_cancel₀ hlamn_pos.ne', one_smul]; abel

end CubicRefinement

/-- Lower bound on `Metric.adicCubeCoveringNumber b n (f '' [k / b ^ n, (k + 1) / b ^ n))` from
an open disk inside `f '' [k / b ^ n, (k + 1) / b ^ n]`. -/
theorem adicCubeCoveringNumber_image_Ico_ge_of_ball_subset_image_Icc
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {b n k : ℕ} {w : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hb : 1 ≤ b) (hf_bdd : Bornology.IsBounded (Set.range f)) (hr : 0 ≤ r)
    (hball : Metric.ball w r ⊆
      f '' Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) :
    Real.pi * r ^ 2 * (b : ℝ) ^ (2 * n) ≤
      (Metric.adicCubeCoveringNumber b n
        (f '' Set.Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) : ℝ) := by
  let pt : EuclideanSpace ℝ (Fin 2) := f (((k : ℝ) + 1) / (b : ℝ) ^ n)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball w r \ {pt}
  have hUA : U ⊆ f '' Set.Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := by
    intro z ⟨hz_ball, hz_ne⟩
    obtain ⟨s, hs, rfl⟩ := hball hz_ball
    exact ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun hEq ↦ hz_ne (by simp only [pt, hEq]; rfl)⟩, rfl⟩
  have hpt_null : volume ({pt} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    measure_mono_null (fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ mem_closedBall_self le_rfl)
      (by rw [EuclideanSpace.volume_closedBall_fin_two]; simp : volume (Metric.closedBall pt 0) = 0)
  have hvol_U : volume.real U = Real.pi * r ^ 2 := by
    rw [Measure.real_def, show U = Metric.ball w r \ {pt} from rfl, measure_sdiff_null hpt_null,
      EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  have hstep := Metric.volume_real_mul_pow_le_adicCubeCoveringNumber (d := 2) (n := n) hb
    (hf_bdd.subset (Set.image_subset_range _ _)) hUA
  rwa [hvol_U, mul_comm n 2] at hstep

/-- Cubic-regime lower bound on the planar $b$-adic cube covering number of the slice
`W '' [k / b ^ n, (k + 1) / b ^ n)`. -/
theorem adicCubeCoveringNumber_image_Ico_ge_of_cubic
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} {ε lam : ℝ} {b : ℕ}
    (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3) (n k : ℕ) :
    Real.pi * ε ^ 2 * lam ^ (2 + 2 * n) * (b : ℝ) ^ (2 * n) ≤
      (Metric.adicCubeCoveringNumber b n
        (weierstrassType φ lam (b : ℝ) ''
          Set.Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) : ℝ) := by
  have hstep := adicCubeCoveringNumber_image_Ico_ge_of_ball_subset_image_Icc (by omega)
    (isBounded_range_weierstrassType hφ_lip.continuous hφ_per (by rwa [abs_of_pos hlam0]))
    (mul_nonneg hsep.1.le (pow_nonneg hlam0.le _))
    (ball_subset_image_Icc_of_cubic hφ_lip hφ_per hsep hb hlam0 hlam1 hc n k)
  rw [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 + 2 * n by omega] at hstep
  linarith [hstep]

/-! ### Reusable Graph-Dimension Assembly and Cubic-Regime Dimension Theorem -/

/-- Reusable lower and upper box-counting dimension assembly for `weierstrassType` from slice-ball
inclusions of radius `ε * lam ^ (n + 1)` over `[k / b ^ n, (k + 1) / b ^ n]`
(`n ≥ 1`, `k < b ^ n`). -/
theorem boxDim_graph_weierstrassType_of_slice_ball
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} {b : ℕ} {lam ε : ℝ}
    (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hb : 2 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hblam : 1 < (b : ℝ) * lam) (hε : 0 < ε)
    (hball : ∀ n : ℕ, 1 ≤ n → ∀ k < b ^ n, ∃ w : EuclideanSpace ℝ (Fin 2),
      Metric.ball w (ε * lam ^ (n + 1)) ⊆ weierstrassType φ lam (b : ℝ) ''
        Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) :
    Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
        ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
      Metric.upperBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
        ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt1
  have hW_bdd := isBounded_range_weierstrassType (b := b) hφ_lip.continuous hφ_per
    (by rwa [abs_of_pos hlam0])
  let s : ℝ := 3 + 2 * Real.logb (b : ℝ) lam
  have hupper : Metric.upperBoxDim
      (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) ≤ ENNReal.ofReal s := by
    obtain ⟨C, hC⟩ := holderOnWith_Ico_weierstrassType hφ_lip hφ_per hb hlam0 hlam1 hblam
    obtain ⟨hα_eq, _, hα_lt⟩ := holderExponent_spec hb hlam0 hlam1 hblam
    rw [hα_eq] at hα_lt
    have hα_le : Real.toNNReal (Real.log lam⁻¹ / Real.log (b : ℝ)) ≤ 1 := by
      rw [← NNReal.coe_le_coe, hα_eq, NNReal.coe_one]; exact hα_lt.le
    have hle := Metric.upperBoxDim_graphOnUnitInterval_le_of_holderOnWith hα_le hC
    push_cast at hle
    rwa [show ((2 : ℝ) + 1 - (2 : ℝ) *
        (Real.toNNReal (Real.log lam⁻¹ / Real.log (b : ℝ)) : ℝ)) = s by
      rw [hα_eq]; dsimp only [s]; rw [← Real.log_div_log, dim_formula_eq_sub_log_inv]; ring] at hle
  have hlower : ENNReal.ofReal s ≤
      Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) := by
    let c : ℝ := Real.pi * ε ^ 2 * lam ^ 2
    refine Metric.le_lowerBoxDim_of_eventually_adicCubeCoveringNumber_ge (d := 3) (by omega) hb
      (by positivity : 0 < c) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [Metric.adicCubeCoveringNumber_graphOnUnitInterval (by omega)
      (hW_bdd.subset (Set.image_subset_range _ _))]
    have hsum : (b : ℝ) ^ n * (Real.pi * (ε * lam ^ (n + 1)) ^ 2 * (b : ℝ) ^ (2 * n)) ≤
        ((∑ k ∈ Finset.range (b ^ n), Metric.adicCubeCoveringNumber b n
          (weierstrassType φ lam (b : ℝ) ''
            Set.Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) : ℕ) : ℝ) := by
      push_cast
      calc (b : ℝ) ^ n * (Real.pi * (ε * lam ^ (n + 1)) ^ 2 * (b : ℝ) ^ (2 * n))
          = ∑ _k ∈ Finset.range (b ^ n),
              Real.pi * (ε * lam ^ (n + 1)) ^ 2 * (b : ℝ) ^ (2 * n) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (b ^ n), (Metric.adicCubeCoveringNumber b n
              (weierstrassType φ lam (b : ℝ) ''
                Set.Ico ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n)) : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            obtain ⟨w, hw⟩ := hball n hn k (Finset.mem_range.mp hk)
            exact adicCubeCoveringNumber_image_Ico_ge_of_ball_subset_image_Icc (by omega) hW_bdd
              (mul_nonneg hε.le (pow_nonneg hlam0.le _)) hw
    have hrpow : (b : ℝ) ^ (s * (n : ℝ)) = (b : ℝ) ^ (3 * n) * lam ^ (2 * n) := by
      rw [show s * (n : ℝ) = (3 * n : ℕ) + Real.logb (b : ℝ) lam * (2 * n : ℕ) by
        dsimp only [s]; push_cast; ring, Real.rpow_add hb_pos, Real.rpow_natCast,
        Real.rpow_mul hb_pos.le, Real.rpow_logb hb_pos hb_gt1.ne' hlam0, Real.rpow_natCast]
    have hprod : c * (b : ℝ) ^ (s * (n : ℝ)) =
        (b : ℝ) ^ n * (Real.pi * (ε * lam ^ (n + 1)) ^ 2 * (b : ℝ) ^ (2 * n)) := by
      dsimp only [c]
      rw [hrpow, show (b : ℝ) ^ (3 * n) = (b : ℝ) ^ n * (b : ℝ) ^ (2 * n) by
        rw [← pow_add, show n + 2 * n = 3 * n by omega]]
      calc Real.pi * ε ^ 2 * lam ^ 2 * ((b : ℝ) ^ n * (b : ℝ) ^ (2 * n) * lam ^ (2 * n))
          = (b : ℝ) ^ n * (Real.pi * ε ^ 2 * (lam ^ 2 * lam ^ (2 * n)) * (b : ℝ) ^ (2 * n)) := by
            ring
        _ = (b : ℝ) ^ n * (Real.pi * (ε * lam ^ (n + 1)) ^ 2 * (b : ℝ) ^ (2 * n)) := by
            rw [show lam ^ 2 * lam ^ (2 * n) = (lam ^ (n + 1)) ^ 2 by
              rw [← pow_add, ← pow_mul, show 2 + 2 * n = (n + 1) * 2 by omega], mul_pow]; ring
    exact hprod ▸ hsum
  exact ⟨le_antisymm ((Metric.lowerBoxDim_le_upperBoxDim _).trans hupper) hlower,
    le_antisymm hupper (hlower.trans (Metric.lowerBoxDim_le_upperBoxDim _))⟩

/-- Explicit cubic-threshold box-counting dimension theorem for `weierstrassType` when
`φ` separates `Metric.ball 0 ε` from infinity and `cubicThreshold L ε < b * lam ^ 3`. -/
theorem boxDim_weierstrassType_of_cubicThreshold_lt
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} {ε lam : ℝ} {b : ℕ}
    (hφ_lip : LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 1 < b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hc : cubicThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 3) :
    Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
        ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
      Metric.upperBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
        ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) :=
  boxDim_graph_weierstrassType_of_slice_ball hφ_lip hφ_per (by omega) hlam0 hlam1
    (cubicThreshold_error_bound (lipschitz_pos_of_separatesBallFromInfty hφ_lip hφ_per hsep)
      hsep.1 hlam0 hlam1 (by omega) hc).1 hsep.1 fun n _ k _ ↦
    ⟨_, ball_subset_image_Icc_of_cubic hφ_lip hφ_per hsep (by omega) hlam0 hlam1 hc n k⟩

/-- Cubic-regime box-counting dimension theorem: if `φ : ℝ → EuclideanSpace ℝ (Fin 2)` is
Lipschitz and `1`-periodic with disconnected complement `(Set.range φ)ᶜ`, then there exists
`c₀ ≥ 1` such that for every integer `b > 1` and `0 < lam < 1` with `c₀ < b * lam ^ 3`, the
graph of `weierstrassType φ lam b` over `[0, 1)` has box-counting dimension
`3 + 2 * Real.logb b lam`. -/
theorem exists_cubic_threshold_boxDim_weierstrassType
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (Set.range φ)ᶜ) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ {b : ℕ} {lam : ℝ}, 1 < b → 0 < lam → lam < 1 → c₀ < (b : ℝ) * lam ^ 3 →
        Metric.lowerBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
          Metric.upperBoxDim (Metric.graphOnUnitInterval (weierstrassType φ lam (b : ℝ))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  obtain ⟨L, hL_lip⟩ := hφ_lip
  obtain ⟨z₀, ε, hsep, _⟩ := exists_translate_separatesBallFromInfty hL_lip.continuous hφ_per hdisc
  let φ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ φ x - z₀
  have hφ'_lip : LipschitzWith L φ' := fun x y ↦ by
    simpa only [φ', edist_dist, dist_eq_norm, sub_sub_sub_cancel_right] using hL_lip x y
  have hφ'_per : Function.Periodic φ' 1 := fun x ↦ by simp only [φ', hφ_per x]
  refine ⟨cubicThreshold (L : ℝ) ε,
    (one_lt_cubicThreshold (lipschitz_pos_of_separatesBallFromInfty hφ'_lip hφ'_per hsep)
      hsep.1).le, fun {b lam} hb hlam0 hlam1 hc ↦ ?_⟩
  have hdim' := boxDim_weierstrassType_of_cubicThreshold_lt hφ'_lip hφ'_per hsep hb hlam0 hlam1 hc
  have hshift : weierstrassType φ lam (b : ℝ) =
      fun x ↦ weierstrassType φ' lam (b : ℝ) x + (1 - lam)⁻¹ • z₀ := by
    ext x
    rw [weierstrassType_sub_const hL_lip.continuous hφ_per (by rwa [abs_of_pos hlam0]) z₀ x,
      sub_add_cancel]
  rw [hshift, Metric.lowerBoxDim_graphOnUnitInterval_add_const,
    Metric.upperBoxDim_graphOnUnitInterval_add_const]
  exact hdim'

/-- Product-graph corollary of `exists_cubic_threshold_boxDim_weierstrassType` in
`ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_cubic_threshold_boxDim_prod_graph
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ_lip : ∃ L : ℝ≥0, LipschitzWith L φ) (hφ_per : Function.Periodic φ 1)
    (hdisc : ¬ IsConnected (Set.range φ)ᶜ) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ {b : ℕ} {lam : ℝ}, 1 < b → 0 < lam → lam < 1 → c₀ < (b : ℝ) * lam ^ 3 →
        Metric.lowerBoxDim ((fun s ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Ico (0 : ℝ) 1 :
            Set (ℝ × EuclideanSpace ℝ (Fin 2))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) ∧
          Metric.upperBoxDim ((fun s ↦ (s, weierstrassType φ lam (b : ℝ) s)) '' Set.Ico (0 : ℝ) 1 :
              Set (ℝ × EuclideanSpace ℝ (Fin 2))) =
            ENNReal.ofReal (3 + 2 * Real.logb (b : ℝ) lam) := by
  obtain ⟨c₀, hc₀, hdim⟩ := exists_cubic_threshold_boxDim_weierstrassType hφ_lip hφ_per hdisc
  refine ⟨c₀, hc₀, fun hb hlam0 hlam1 hc ↦ ?_⟩
  rw [Metric.lowerBoxDim_prod_graph_eq_graphOnUnitInterval,
    Metric.upperBoxDim_prod_graph_eq_graphOnUnitInterval]
  exact hdim hb hlam0 hlam1 hc

end Papers.arxiv_2210_12434

end
