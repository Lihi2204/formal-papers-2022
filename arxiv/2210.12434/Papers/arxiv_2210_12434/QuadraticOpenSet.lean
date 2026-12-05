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

public import Papers.arxiv_2210_12434.PlanarSeparation
public import Papers.arxiv_2210_12434.Preliminaries

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Quadratic-Regime Open-Set Inclusion for Generalized Weierstrass-Type Functions

This file formalizes the quadratic-regime open-set inclusion (`b * λ² > c₂`) from Section 4 of
Haojie Ren, *Box dimension of the graphs of the generalized Weierstrass-type functions*
(`arXiv:2210.12434`).

## Main declarations

* `Papers.arxiv_2210_12434.quadThreshold_max_eq`: for a `1`-periodic Lipschitz planar curve
  separating a ball of radius `ε` from infinity, `max (quadThreshold L ε) (2 * L / diam (range φ)) =
  quadThreshold L ε`.
* `Papers.arxiv_2210_12434.quadratic_step_refinement`: single-step refinement transferring a
  perturbed point at scale `n` around `adicNode b n k` to scale `n + 1` around `adicNode b (n + 1)
  (k * b + j)`.
* `Papers.arxiv_2210_12434.quadratic_openSet_subset_image_Icc`: general quadratic-regime open-set
  inclusion for `lam ∈ (0, 1)` satisfying `L / (diam (range φ) * (1 - lam)) < b * lam` and
  `quadThreshold L ε < b * lam ^ 2`, and `1 ≤ n`, `k : ℕ`.
* `Papers.arxiv_2210_12434.quadratic_openSet_subset_image_Icc_of_lt_half`: specialization to `lam
  < 1 / 2` and `max (quadThreshold L ε) (2 * L / diam (range φ)) < b * lam ^ 2` (`1 ≤ n`, `k : ℕ`).
* `Papers.arxiv_2210_12434.quadratic_openSet_subset_image_Icc_inter_unit`: restriction to `[0, 1]`
  when `k < b ^ n`.
* `Papers.arxiv_2210_12434.exists_ball_subset_image_Icc_of_quadratic`: explicit open disk of
  radius `ε * lam ^ (n + 1)` contained in `W '' Set.Icc (k / b ^ n) ((k + 1) / b ^ n)`.

## Source correspondence

* `\label{OpenSet2}`, `\label{lem4.2.0}` (Section 4, lines 305–350):
  `Papers.arxiv_2210_12434.quadratic_openSet_subset_image_Icc`,
  `Papers.arxiv_2210_12434.quadratic_openSet_subset_image_Icc_of_lt_half`,
  `Papers.arxiv_2210_12434.quadratic_openSet_subset_image_Icc_inter_unit`, and
  `Papers.arxiv_2210_12434.exists_ball_subset_image_Icc_of_quadratic`.
* `c₂ = max {c₁, 2 L / D(φ)}` (line 307) and `c = max {2 c₀, c₁}` (line 352):
  `Papers.arxiv_2210_12434.quadThreshold_max_eq`.
* `\label{4.2.1}`–`\label{lem3.2.4}` (Section 4, lines 314–349):
  `Papers.arxiv_2210_12434.quadratic_step_refinement`.

## Formalization notes

* Line 335 states "Combine (4.4) with $\beta = k / b$ and (2.2) to obtain (4.5)"; the error radius
  $3 L / b + L \gamma^2 / (1 - \gamma)$ in (4.5) actually comes from combining
  (4.3) (`\label{4.2.3}`, which has radius $3 L / b$) with (2.2).
* Lemma 4.2 assumes $k < b^n$, which is only needed to ensure $[k / b^n, (k +
  1) / b^n] \subseteq [0, 1]$ (`quadratic_openSet_subset_image_Icc_inter_unit`); the unrestricted
  inclusion holds for all $k : \mathbb{N}$.
* Line 352 writes "For the case $\lambda \in (1/2, 1)$ ... For the other case"; the boundary value
  $\lambda = 1/2$ is already covered by the cubic-regime bound $b \lambda^3 \ge \frac{1}{2} b
  \lambda^2 > c_0$ (as noted on line 274) and also satisfies the general hypothesis of
  `Papers.arxiv_2210_12434.quadratic_openSet_subset_image_Icc`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_12434

open Bornology Metric Set
open scoped NNReal Pointwise

/-- For a `1`-periodic Lipschitz planar curve separating a ball of radius `ε` from infinity,
`max (quadThreshold L ε) (2 * L / Metric.diam (Set.range φ)) = quadThreshold L ε`. -/
theorem quadThreshold_max_eq {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} {ε : ℝ}
    (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) :
    max (quadThreshold (L : ℝ) ε) (2 * (L : ℝ) / Metric.diam (Set.range φ)) =
      quadThreshold (L : ℝ) ε := by
  have hbd := isBounded_range_of_continuous_periodic hlip.continuous hper
  have hLpos := lipschitz_pos_of_separatesBallFromInfty hlip hper hsep
  exact max_eq_left (two_mul_div_diam_lt_quadThreshold hbd hsep hLpos).le

private lemma perturbedCurve_apply_zero (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ) (b : ℕ)
    (β : ℝ) :
    perturbedCurve φ lam b β 0 = φ 0 := by
  simp only [perturbedCurve_def, zero_div, add_zero, sub_self, smul_zero, add_zero]

private lemma smul_inv_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε lam : ℝ} {n : ℕ} (hlam0 : 0 < lam) {p : E}
    (hp : p ∈ Metric.ball (0 : E) (ε * lam ^ (n + 1))) :
    (lam ^ n)⁻¹ • p ∈ Metric.ball (0 : E) (ε * lam) := by
  have hlamn_pos : 0 < lam ^ n := pow_pos hlam0 n
  rw [Metric.mem_ball, dist_zero_right] at hp ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlamn_pos, inv_mul_lt_iff₀ hlamn_pos]
  calc ‖p‖ < ε * lam ^ (n + 1) := hp
    _ = lam ^ n * (ε * lam) := by rw [pow_succ]; ring

private lemma norm_perturbedCurve_sub_floor_div_le {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0}
    {lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hblam : 1 < (b : ℝ) * lam) (β : ℝ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    let j := Nat.floor (s * (b : ℝ))
    j < b ∧
      ‖perturbedCurve φ lam b β s - perturbedCurve φ lam b β ((j : ℝ) / (b : ℝ))‖ ≤
        2 * (L : ℝ) / (b : ℝ) := by
  intro j
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsb_nonneg : 0 ≤ s * (b : ℝ) := mul_nonneg hs.1 hbpos.le
  have hj_lt : j < b := (Nat.floor_lt hsb_nonneg).mpr (by nlinarith [hs.2])
  have hj_le : (j : ℝ) ≤ s * (b : ℝ) := Nat.floor_le hsb_nonneg
  have hsb_lt : s * (b : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one (s * (b : ℝ))
  have hsub_nonneg : 0 ≤ s - (j : ℝ) / (b : ℝ) := by rw [sub_nonneg, div_le_iff₀ hbpos]; exact hj_le
  have hsub_lt : s - (j : ℝ) / (b : ℝ) < 1 / (b : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hbpos]; linarith
  have habs_le : |s - (j : ℝ) / (b : ℝ)| ≤ 1 / (b : ℝ) := by
    rw [abs_of_nonneg hsub_nonneg]; exact hsub_lt.le
  have hγ_lt : ((b : ℝ) * lam)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hblam
  have hb1 : 1 ≤ b := by omega
  have hcurve := norm_perturbedCurve_sub_le hlip hlam0 hb1 β s ((j : ℝ) / (b : ℝ))
  refine ⟨hj_lt, hcurve.trans ?_⟩
  calc (L : ℝ) * (1 + ((b : ℝ) * lam)⁻¹) * |s - (j : ℝ) / (b : ℝ)|
      ≤ (L : ℝ) * 2 * (1 / (b : ℝ)) := by gcongr; linarith
    _ = 2 * (L : ℝ) / (b : ℝ) := by ring

/-- Single-step refinement in the quadratic regime: for `1 ≤ n`, any point of the form
`W(z_{n, k}) + lam ^ n • ℓ_{k/b}(u₀) + p₀ - lam ^ n • φ 0` with `u₀ ∈ [0, 1)` and
`p₀ ∈ B(0, ε * lam ^ (n + 1))` can be written as
`W(z_{n+1, k * b + j}) + lam ^ (n + 1) • ℓ_{(k * b + j)/b}(u₁) + p₁` for some `j < b`,
`u₁ ∈ [0, 1)`, and `p₁ ∈ B(0, ε * lam ^ (n + 2))`. -/
theorem quadratic_step_refinement {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0} {ε lam : ℝ}
    {b : ℕ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1)
    (hdiam : (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam)) < (b : ℝ) * lam)
    (hc : quadThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 2)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ico (0 : ℝ) 1)
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 1))) :
    ∃ j : ℕ, j < b ∧ ∃ u₁ ∈ Set.Ico (0 : ℝ) 1,
      ∃ p₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 2)),
        weierstrassType φ lam (b : ℝ) (adicNode b n k) +
            lam ^ n • perturbedCurve φ lam b ((k : ℝ) / (b : ℝ)) u₀ + p₀ -
            lam ^ n • φ 0 =
          weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) +
            lam ^ (n + 1) • perturbedCurve φ lam b (((k * b + j : ℕ) : ℝ) / (b : ℝ)) u₁ + p₁ := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos := lipschitz_pos_of_separatesBallFromInfty hlip hper hsep
  have hεpos : 0 < ε := hsep.1
  obtain ⟨hc1_lt, _, herr_lt⟩ := quadThreshold_error_bounds hLpos hεpos hlam0 hlam1 hb hc
  have hblam : 1 < (b : ℝ) * lam := (one_lt_quadThreshold hLpos hεpos).trans hc1_lt
  have hlamn_pos : 0 < lam ^ n := pow_pos hlam0 n
  let q₀ : EuclideanSpace ℝ (Fin 2) := (lam ^ n)⁻¹ • p₀
  have hq₀ : q₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) :=
    smul_inv_mem_ball hlam0 hp₀
  obtain ⟨s, hs, w, ⟨u, rfl⟩, hcover⟩ :=
    exists_mem_range_of_mem_perturbedCurve_add_ball hlip hper hsep hb hlam0 hlam1
      ((k : ℝ) / (b : ℝ)) hdiam hu₀ hq₀
  obtain ⟨u₁, hu₁, hu_eq⟩ := hper.exists_mem_Ico₀ zero_lt_one u
  rw [hu_eq] at hcover
  set j : ℕ := Nat.floor (s * (b : ℝ))
  obtain ⟨hj_lt, hr₁_norm⟩ := norm_perturbedCurve_sub_floor_div_le hlip hb hlam0 hblam
    ((k : ℝ) / (b : ℝ)) hs
  let ℓ := perturbedCurve φ lam b ((k : ℝ) / (b : ℝ))
  let ℓ' := perturbedCurve φ lam b (((k * b + j : ℕ) : ℝ) / (b : ℝ))
  let r₁ : EuclideanSpace ℝ (Fin 2) := ℓ s - ℓ ((j : ℝ) / (b : ℝ))
  let r₂ : EuclideanSpace ℝ (Fin 2) := lam • (φ u₁ - perturbedCurve φ lam b ((j : ℝ) / (b : ℝ)) u₁)
  let δ : EuclideanSpace ℝ (Fin 2) :=
    (lam ^ n)⁻¹ • (weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
        weierstrassType φ lam (b : ℝ) (adicNode b n k)) -
      (φ ((j : ℝ) / (b : ℝ)) - φ 0 +
        lam⁻¹ • (φ ((k : ℝ) / (b : ℝ) + (j : ℝ) / (b : ℝ) ^ 2) - φ ((k : ℝ) / (b : ℝ))))
  have hr₂_norm : ‖r₂‖ ≤ (L : ℝ) / (b : ℝ) := by
    have hb1 : 1 ≤ b := by omega
    have hpert := norm_perturbedCurve_sub_self_le hlip hlam0 hb1 ((j : ℝ) / (b : ℝ)) hu₁
    rw [norm_sub_rev] at hpert
    calc ‖r₂‖ = lam * ‖φ u₁ - perturbedCurve φ lam b ((j : ℝ) / (b : ℝ)) u₁‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam0]
      _ ≤ lam * ((L : ℝ) / ((b : ℝ) * lam)) := mul_le_mul_of_nonneg_left hpert hlam0.le
      _ = (L : ℝ) / (b : ℝ) := by field_simp [hbpos.ne', hlam0.ne']
  have hδ_norm : ‖δ‖ ≤ (L : ℝ) * (((b : ℝ) * lam)⁻¹ ^ 2 / (1 - ((b : ℝ) * lam)⁻¹)) := by
    simpa only [mul_div_assoc] using norm_scaled_weierstrassType_sub_second_order_le hlip hper hb
      hlam0 hlam1 hblam hn k j hj_lt
  let p₁ : EuclideanSpace ℝ (Fin 2) := lam ^ n • (r₁ + r₂ - δ)
  have hp₁_ball : p₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 2)) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hlamn_pos]
    have hsum_lt : ‖r₁ + r₂ - δ‖ < ε * lam ^ 2 := by
      have htri : ‖r₁ + r₂ - δ‖ ≤ ‖r₁‖ + ‖r₂‖ + ‖δ‖ := by
        linarith [norm_sub_le (r₁ + r₂) δ, norm_add_le r₁ r₂]
      have hbound : ‖r₁‖ + ‖r₂‖ + ‖δ‖ ≤
          (L : ℝ) * (3 / (b : ℝ) + ((b : ℝ) * lam)⁻¹ ^ 2 / (1 - ((b : ℝ) * lam)⁻¹)) := by
        calc ‖r₁‖ + ‖r₂‖ + ‖δ‖
            ≤ 2 * (L : ℝ) / (b : ℝ) + (L : ℝ) / (b : ℝ) +
                (L : ℝ) * (((b : ℝ) * lam)⁻¹ ^ 2 / (1 - ((b : ℝ) * lam)⁻¹)) := by gcongr
          _ = (L : ℝ) * (3 / (b : ℝ) + ((b : ℝ) * lam)⁻¹ ^ 2 / (1 - ((b : ℝ) * lam)⁻¹)) := by
              ring
      exact (htri.trans hbound).trans_lt herr_lt
    calc lam ^ n * ‖r₁ + r₂ - δ‖ < lam ^ n * (ε * lam ^ 2) :=
          mul_lt_mul_of_pos_left hsum_lt hlamn_pos
      _ = ε * lam ^ (n + 2) := by rw [pow_add]; ring
  refine ⟨j, hj_lt, u₁, hu₁, p₁, hp₁_ball, ?_⟩
  have hℓ'_eq : ℓ' u₁ = perturbedCurve φ lam b ((j : ℝ) / (b : ℝ)) u₁ :=
    perturbedCurve_add_nat_div hper lam (by omega) k j u₁
  have hℓ_j_eq : ℓ ((j : ℝ) / (b : ℝ)) - φ 0 =
      φ ((j : ℝ) / (b : ℝ)) - φ 0 +
        lam⁻¹ • (φ ((k : ℝ) / (b : ℝ) + (j : ℝ) / (b : ℝ) ^ 2) - φ ((k : ℝ) / (b : ℝ))) := by
    simp only [ℓ, perturbedCurve_def, div_div, ← sq]; abel
  have hW_rel : weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
      weierstrassType φ lam (b : ℝ) (adicNode b n k) =
      lam ^ n • (ℓ ((j : ℝ) / (b : ℝ)) - φ 0 + δ) := by
    have hδ' : (lam ^ n)⁻¹ • (weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) -
        weierstrassType φ lam (b : ℝ) (adicNode b n k)) = ℓ ((j : ℝ) / (b : ℝ)) - φ 0 + δ := by
      rw [hℓ_j_eq]; simp only [δ]; abel
    have hmul := congrArg (lam ^ n • ·) hδ'
    rwa [smul_inv_smul₀ hlamn_pos.ne'] at hmul
  have hp₀_eq : p₀ = lam ^ n • q₀ := by simp only [q₀, smul_inv_smul₀ hlamn_pos.ne']
  have hstep1 : ℓ u₀ + q₀ = ℓ ((j : ℝ) / (b : ℝ)) + lam • ℓ' u₁ + r₁ + r₂ := by
    dsimp only [ℓ, ℓ', r₁, r₂]; rw [hcover, ← hℓ'_eq]; simp only [smul_sub]; abel
  calc weierstrassType φ lam (b : ℝ) (adicNode b n k) + lam ^ n • ℓ u₀ + p₀ - lam ^ n • φ 0
      = weierstrassType φ lam (b : ℝ) (adicNode b n k) + lam ^ n • (ℓ u₀ + q₀ - φ 0) := by
          rw [hp₀_eq]; simp only [smul_add, smul_sub]; abel
    _ = weierstrassType φ lam (b : ℝ) (adicNode b n k) +
          lam ^ n • (ℓ ((j : ℝ) / (b : ℝ)) - φ 0 + δ) +
          lam ^ n • (lam • ℓ' u₁) + lam ^ n • (r₁ + r₂ - δ) := by
          rw [hstep1]; simp only [smul_add, smul_sub]; abel
    _ = weierstrassType φ lam (b : ℝ) (adicNode b (n + 1) (k * b + j)) +
          lam ^ (n + 1) • ℓ' u₁ + p₁ := by
          rw [← hW_rel, smul_smul, ← pow_succ]; simp only [p₁]; abel

private lemma adicNode_mem_Icc_of_bounds {b n k m km : ℕ} (hb : 2 ≤ b)
    (hlo : k * b ^ m ≤ km) (hhi : km < (k + 1) * b ^ m) :
    adicNode b (n + m) km ∈ Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hbpos m
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hbpos n
  simp only [adicNode_def, Set.mem_Icc]
  constructor
  · have hcast : (k : ℝ) * (b : ℝ) ^ m ≤ (km : ℝ) := by exact_mod_cast hlo
    rw [div_le_div_iff₀ hbn_pos (pow_pos hbpos (n + m)), pow_add]; nlinarith [hbn_pos]
  · have hcast : (km : ℝ) ≤ ((k : ℝ) + 1) * (b : ℝ) ^ m := by exact_mod_cast hhi.le
    rw [div_le_div_iff₀ (pow_pos hbpos (n + m)) hbn_pos, pow_add]; nlinarith [hbn_pos]

/-- **Quadratic-regime open-set inclusion (general form)**: for any `lam ∈ (0, 1)` satisfying
`L / (diam (range φ) * (1 - lam)) < b * lam` and `quadThreshold L ε < b * lam ^ 2`, and any
`1 ≤ n`, `k : ℕ`, the scaled perturbed-curve neighborhood
`{W(z_{n, k}) - (lam ^ n / (1 - lam)) • φ 0} + lam ^ n • (ℓ_{k/b} '' [0, 1) + B(0, ε * lam))`
is contained in `W '' [k / b ^ n, (k + 1) / b ^ n]`. -/
theorem quadratic_openSet_subset_image_Icc {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0}
    {ε lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1)
    (hdiam : (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam)) < (b : ℝ) * lam)
    (hc : quadThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 2)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ({weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0} :
        Set (EuclideanSpace ℝ (Fin 2))) +
      lam ^ n • (perturbedCurve φ lam b ((k : ℝ) / (b : ℝ)) '' Set.Ico (0 : ℝ) 1 +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam)) ⊆
      weierstrassType φ lam (b : ℝ) ''
        Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := by
  classical
  intro z hz
  rw [Set.mem_add] at hz; rcases hz with ⟨_, rfl, _, ⟨w, hw, rfl⟩, rfl⟩
  rw [Set.mem_add] at hw; rcases hw with ⟨_, ⟨u₀, hu₀, rfl⟩, q₀, hq₀, rfl⟩
  set z₀ : EuclideanSpace ℝ (Fin 2) :=
    weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0 +
      lam ^ n • (perturbedCurve φ lam b ((k : ℝ) / (b : ℝ)) u₀ + q₀)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlamn_pos : 0 < lam ^ n := pow_pos hlam0 n
  let p₀ : EuclideanSpace ℝ (Fin 2) := lam ^ n • q₀
  have hp₀ : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + 1)) := by
    rw [Metric.mem_ball, dist_zero_right] at hq₀ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlamn_pos]
    calc lam ^ n * ‖q₀‖ < lam ^ n * (ε * lam) := mul_lt_mul_of_pos_left hq₀ hlamn_pos
      _ = ε * lam ^ (n + 1) := by rw [pow_succ]; ring
  let State (m : ℕ) :=
    { data : ℕ × ℝ × EuclideanSpace ℝ (Fin 2) //
      k * b ^ m ≤ data.1 ∧ data.1 < (k + 1) * b ^ m ∧
      data.2.1 ∈ Set.Ico (0 : ℝ) 1 ∧
      data.2.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + m + 1)) ∧
      z₀ = weierstrassType φ lam (b : ℝ) (adicNode b (n + m) data.1) +
        lam ^ (n + m) • perturbedCurve φ lam b ((data.1 : ℝ) / (b : ℝ)) data.2.1 +
        data.2.2 - (lam ^ (n + m) / (1 - lam)) • φ 0 }
  have hbase : State 0 := ⟨(k, u₀, p₀), by simp, by simp, hu₀, hp₀, by
    dsimp only [z₀, p₀]
    rw [add_zero, smul_add, sub_add_eq_add_sub, add_assoc (weierstrassType _ _ _ _)]⟩
  have hstep : ∀ m : ℕ, State m → State (m + 1) := fun m s ↦ by
    rcases s with ⟨⟨km, um, pm⟩, hlo, hhi, hum, hpm, hz⟩
    have hrefine := quadratic_step_refinement hlip hper hsep hb hlam0 hlam1 hdiam hc
      (show 1 ≤ n + m by omega) km hum (by simpa only [Nat.add_assoc] using hpm)
    let j := hrefine.choose
    let u₁ := hrefine.choose_spec.2.choose
    let p₁ := hrefine.choose_spec.2.choose_spec.2.choose
    have hj_lt : j < b := hrefine.choose_spec.1
    have hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1 := hrefine.choose_spec.2.choose_spec.1
    have hp₁_spec := hrefine.choose_spec.2.choose_spec.2.choose_spec
    have hp₁ : p₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam ^ (n + (m + 1) + 1)) := by
      simpa only [Nat.add_assoc] using hp₁_spec.1
    have htail_split : lam ^ (n + m) / (1 - lam) =
        lam ^ (n + m) + lam ^ (n + m + 1) / (1 - lam) := by
      rw [pow_succ]; field_simp [h1lam.ne']; ring
    have hz_next : z₀ = weierstrassType φ lam (b : ℝ) (adicNode b (n + (m + 1)) (km * b + j)) +
        lam ^ (n + (m + 1)) •
          perturbedCurve φ lam b (((km * b + j : ℕ) : ℝ) / (b : ℝ)) u₁ + p₁ -
        (lam ^ (n + (m + 1)) / (1 - lam)) • φ 0 := by
      have hshift : z₀ + (lam ^ (n + m + 1) / (1 - lam)) • φ 0 =
          weierstrassType φ lam (b : ℝ) (adicNode b (n + m) km) +
            lam ^ (n + m) • perturbedCurve φ lam b ((km : ℝ) / (b : ℝ)) um + pm -
            lam ^ (n + m) • φ 0 := by rw [hz, htail_split, add_smul]; abel
      rw [show n + (m + 1) = n + m + 1 by omega]
      exact eq_sub_of_add_eq (hshift.trans hp₁_spec.2)
    refine ⟨(km * b + j, u₁, p₁), ?_, ?_, hu₁, hp₁, hz_next⟩
    · calc k * b ^ (m + 1) = (k * b ^ m) * b := by rw [pow_succ]; ring
        _ ≤ km * b := Nat.mul_le_mul_right b hlo
        _ ≤ km * b + j := Nat.le_add_right _ _
    · calc km * b + j < km * b + b := Nat.add_lt_add_left hj_lt _
        _ = (km + 1) * b := by ring
        _ ≤ ((k + 1) * b ^ m) * b := Nat.mul_le_mul_right b hhi
        _ = (k + 1) * b ^ (m + 1) := by rw [pow_succ]; ring
  let seq : ∀ m : ℕ, State m := Nat.rec hbase hstep
  let x_seq : ℕ → ℝ := fun m ↦ adicNode b (n + m) (seq m).1.1
  have hx_mem : ∀ m : ℕ,
      x_seq m ∈ Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := fun m ↦
    adicNode_mem_Icc_of_bounds hb (seq m).2.1 (seq m).2.2.1
  obtain ⟨s_star, hs_star, φ_sub, hφ_sub, hlim_x⟩ := isCompact_Icc.tendsto_subseq hx_mem
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuous_periodic hlip.continuous hper
  have hcurve_bd : ∀ (β u : ℝ), ‖perturbedCurve φ lam b β u‖ ≤ M + lam⁻¹ * (2 * M) := fun β u ↦ by
    rw [perturbedCurve_def]
    calc ‖φ u + lam⁻¹ • (φ (β + u / (b : ℝ)) - φ β)‖
        ≤ ‖φ u‖ + ‖lam⁻¹ • (φ (β + u / (b : ℝ)) - φ β)‖ := norm_add_le _ _
      _ = ‖φ u‖ + lam⁻¹ * ‖φ (β + u / (b : ℝ)) - φ β‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam0]
      _ ≤ M + lam⁻¹ * (‖φ (β + u / (b : ℝ))‖ + ‖φ β‖) := by
          gcongr
          · exact hM u
          · exact norm_sub_le _ _
      _ ≤ M + lam⁻¹ * (2 * M) := by gcongr; linarith [hM (β + u / (b : ℝ)), hM β]
  have hW_tendsto : Filter.Tendsto (fun m ↦ weierstrassType φ lam (b : ℝ) (x_seq m))
      Filter.atTop (nhds z₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C : ℝ := M + lam⁻¹ * (2 * M) + ε * lam + M / (1 - lam)
    have hpow : Filter.Tendsto (fun m : ℕ ↦ C * lam ^ (n + m)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun m : ℕ ↦ lam ^ m) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
      simpa only [mul_zero, pow_add, mul_assoc] using h0.const_mul (C * lam ^ n)
    refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) hpow
    have hz_eq := (seq m).2.2.2.2.2
    have hdiff : weierstrassType φ lam (b : ℝ) (x_seq m) - z₀ =
        (lam ^ (n + m) / (1 - lam)) • φ 0 -
          lam ^ (n + m) • perturbedCurve φ lam b (((seq m).1.1 : ℝ) / (b : ℝ)) (seq m).1.2.1 -
          (seq m).1.2.2 := by
      conv_lhs => rw [hz_eq]
      dsimp only [x_seq]; abel
    rw [hdiff]
    have hpm_norm : ‖(seq m).1.2.2‖ < ε * lam ^ (n + m + 1) := by
      simpa only [Metric.mem_ball, dist_zero_right] using (seq m).2.2.2.2.1
    have hlamnm_pos : 0 ≤ lam ^ (n + m) := pow_nonneg hlam0.le (n + m)
    have h1 : ‖(lam ^ (n + m) / (1 - lam)) • φ 0‖ ≤ lam ^ (n + m) * (M / (1 - lam)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlamnm_pos h1lam.le)]
      calc lam ^ (n + m) / (1 - lam) * ‖φ 0‖
          ≤ lam ^ (n + m) / (1 - lam) * M := by gcongr; exact hM 0
        _ = lam ^ (n + m) * (M / (1 - lam)) := by ring
    have h2 : ‖lam ^ (n + m) •
        perturbedCurve φ lam b (((seq m).1.1 : ℝ) / (b : ℝ)) (seq m).1.2.1‖ ≤
        lam ^ (n + m) * (M + lam⁻¹ * (2 * M)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlamnm_pos]
      exact mul_le_mul_of_nonneg_left (hcurve_bd _ _) hlamnm_pos
    have h3 : ‖(seq m).1.2.2‖ ≤ lam ^ (n + m) * (ε * lam) := by
      calc ‖(seq m).1.2.2‖ ≤ ε * lam ^ (n + m + 1) := hpm_norm.le
        _ = lam ^ (n + m) * (ε * lam) := by rw [pow_succ]; ring
    calc ‖(lam ^ (n + m) / (1 - lam)) • φ 0 -
          lam ^ (n + m) • perturbedCurve φ lam b (((seq m).1.1 : ℝ) / (b : ℝ)) (seq m).1.2.1 -
          (seq m).1.2.2‖
        ≤ ‖(lam ^ (n + m) / (1 - lam)) • φ 0‖ +
            ‖lam ^ (n + m) •
              perturbedCurve φ lam b (((seq m).1.1 : ℝ) / (b : ℝ)) (seq m).1.2.1‖ +
            ‖(seq m).1.2.2‖ := by
          linarith [norm_sub_le ((lam ^ (n + m) / (1 - lam)) • φ 0 -
              lam ^ (n + m) • perturbedCurve φ lam b (((seq m).1.1 : ℝ) / (b : ℝ)) (seq m).1.2.1)
              (seq m).1.2.2,
            norm_sub_le ((lam ^ (n + m) / (1 - lam)) • φ 0)
              (lam ^ (n + m) • perturbedCurve φ lam b (((seq m).1.1 : ℝ) / (b : ℝ)) (seq m).1.2.1)]
      _ ≤ lam ^ (n + m) * (M / (1 - lam)) + lam ^ (n + m) * (M + lam⁻¹ * (2 * M)) +
            lam ^ (n + m) * (ε * lam) := by gcongr
      _ = C * lam ^ (n + m) := by simp only [C]; ring
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam0]
  have hW_cont : Continuous (weierstrassType φ lam (b : ℝ)) :=
    continuous_weierstrassType hlip.continuous hper hlam_abs
  exact ⟨s_star, hs_star, tendsto_nhds_unique
    ((hW_cont.continuousAt.tendsto).comp hlim_x) (hW_tendsto.comp hφ_sub.tendsto_atTop)⟩

/-- **Quadratic-regime open-set inclusion (`lam < 1 / 2`)**: when `φ` is `1`-periodic,
Lipschitz with constant `L`, separates `B(0, ε)` from infinity, `2 ≤ b`, `0 < lam < 1 / 2`, and
`max (quadThreshold L ε) (2 * L / diam (range φ)) < b * lam ^ 2`, the scaled perturbed-curve
neighborhood
`{W(z_{n, k}) - (lam ^ n / (1 - lam)) • φ 0} + lam ^ n • (ℓ_{k/b} '' [0, 1) + B(0, ε * lam))`
is contained in `W '' [k / b ^ n, (k + 1) / b ^ n]` for every `1 ≤ n` and `k : ℕ`. -/
theorem quadratic_openSet_subset_image_Icc_of_lt_half {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} {ε lam : ℝ} {b : ℕ} (hsep : SeparatesBallFromInfty (Set.range φ) ε)
    (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam_half : lam < 1 / 2)
    (hc2 : max (quadThreshold (L : ℝ) ε) (2 * (L : ℝ) / Metric.diam (Set.range φ)) <
      (b : ℝ) * lam ^ 2)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ({weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0} :
        Set (EuclideanSpace ℝ (Fin 2))) +
      lam ^ n • (perturbedCurve φ lam b ((k : ℝ) / (b : ℝ)) '' Set.Ico (0 : ℝ) 1 +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam)) ⊆
      weierstrassType φ lam (b : ℝ) ''
        Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam1 : lam < 1 := by linarith
  have hc1 : quadThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 2 :=
    (le_max_left _ _).trans_lt hc2
  have h2L_lt : 2 * (L : ℝ) / Metric.diam (Set.range φ) < (b : ℝ) * lam ^ 2 :=
    (le_max_right _ _).trans_lt hc2
  have hLpos := lipschitz_pos_of_separatesBallFromInfty hlip hper hsep
  have hDpos := diam_pos_of_separatesBallFromInfty
    (isBounded_range_of_continuous_periodic hlip.continuous hper) hsep
  have h1lam_gt : 1 / 2 < 1 - lam := by linarith
  have hdiam : (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam)) < (b : ℝ) * lam := by
    have hdiv_lt : (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam)) <
        2 * (L : ℝ) / Metric.diam (Set.range φ) := by
      have hmul_lt : Metric.diam (Set.range φ) * (1 / 2) <
          Metric.diam (Set.range φ) * (1 - lam) := mul_lt_mul_of_pos_left h1lam_gt hDpos
      calc (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam))
          < (L : ℝ) / (Metric.diam (Set.range φ) * (1 / 2)) :=
            div_lt_div_of_pos_left hLpos (mul_pos hDpos (by norm_num)) hmul_lt
        _ = 2 * (L : ℝ) / Metric.diam (Set.range φ) := by ring
    have hpow_lt : (b : ℝ) * lam ^ 2 < (b : ℝ) * lam :=
      mul_lt_mul_of_pos_left (by nlinarith) hbpos
    exact hdiv_lt.trans (h2L_lt.trans hpow_lt)
  exact quadratic_openSet_subset_image_Icc hlip hper hsep hb hlam0 hlam1 hdiam hc1 hn k

/-- When `k < b ^ n` and `lam < 1 / 2` satisfies
`max (quadThreshold L ε) (2 * L / diam (range φ)) < b * lam ^ 2`, the scaled perturbed-curve
neighborhood is contained in
`weierstrassType φ lam b '' ([k / b ^ n, (k + 1) / b ^ n] ∩ [0, 1])`. -/
theorem quadratic_openSet_subset_image_Icc_inter_unit {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} {ε lam : ℝ} {b : ℕ} (hsep : SeparatesBallFromInfty (Set.range φ) ε)
    (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam_half : lam < 1 / 2)
    (hc2 : max (quadThreshold (L : ℝ) ε) (2 * (L : ℝ) / Metric.diam (Set.range φ)) <
      (b : ℝ) * lam ^ 2)
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k < b ^ n) :
    ({weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0} :
        Set (EuclideanSpace ℝ (Fin 2))) +
      lam ^ n • (perturbedCurve φ lam b ((k : ℝ) / (b : ℝ)) '' Set.Ico (0 : ℝ) 1 +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam)) ⊆
      weierstrassType φ lam (b : ℝ) ''
        (Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) ∩ Set.Icc 0 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  have hsub : Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) ⊆ Set.Icc 0 1 := by
    rintro s ⟨hs0, hs1⟩
    have hk1 : (k : ℝ) + 1 ≤ (b : ℝ) ^ n := by exact_mod_cast hk
    exact ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hbpos.le) hs0,
      hs1.trans ((div_le_one hbpos).mpr hk1)⟩
  rw [Set.inter_eq_left.mpr hsub]
  exact quadratic_openSet_subset_image_Icc_of_lt_half hsep hlip hper hb hlam0 hlam_half hc2 hn k

/-- Open disk contained in `weierstrassType φ lam b '' Set.Icc (k / b ^ n) ((k + 1) / b ^ n)` in
the quadratic regime: for any `lam ∈ (0, 1)` satisfying
`L / (diam (range φ) * (1 - lam)) < b * lam` and `quadThreshold L ε < b * lam ^ 2`, and any
`1 ≤ n`, `k : ℕ`, the ball of radius `ε * lam ^ (n + 1)` centered at
`W(z_{n, k}) - (lam ^ n / (1 - lam)) • φ 0 + lam ^ n • φ 0` lies in the image of
`[k / b ^ n, (k + 1) / b ^ n]` under `W`. -/
theorem exists_ball_subset_image_Icc_of_quadratic {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {L : ℝ≥0}
    {ε lam : ℝ} {b : ℕ} (hlip : LipschitzWith L φ) (hper : Function.Periodic φ 1)
    (hsep : SeparatesBallFromInfty (Set.range φ) ε) (hb : 2 ≤ b) (hlam0 : 0 < lam)
    (hlam1 : lam < 1)
    (hdiam : (L : ℝ) / (Metric.diam (Set.range φ) * (1 - lam)) < (b : ℝ) * lam)
    (hc : quadThreshold (L : ℝ) ε < (b : ℝ) * lam ^ 2)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Metric.ball
        (weierstrassType φ lam (b : ℝ) (adicNode b n k) -
          (lam ^ n / (1 - lam)) • φ 0 + lam ^ n • φ 0)
        (ε * lam ^ (n + 1)) ⊆
      weierstrassType φ lam (b : ℝ) ''
        Set.Icc ((k : ℝ) / (b : ℝ) ^ n) (((k : ℝ) + 1) / (b : ℝ) ^ n) := by
  intro z hz
  have hlamn_pos : 0 < lam ^ n := pow_pos hlam0 n
  set center : EuclideanSpace ℝ (Fin 2) :=
    weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0 +
      lam ^ n • φ 0
  let q : EuclideanSpace ℝ (Fin 2) := (lam ^ n)⁻¹ • (z - center)
  have hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam) :=
    smul_inv_mem_ball hlam0 (by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hz)
  have hmem_lhs : z ∈
      ({weierstrassType φ lam (b : ℝ) (adicNode b n k) - (lam ^ n / (1 - lam)) • φ 0} :
          Set (EuclideanSpace ℝ (Fin 2))) +
        lam ^ n • (perturbedCurve φ lam b ((k : ℝ) / (b : ℝ)) '' Set.Ico (0 : ℝ) 1 +
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (ε * lam)) := by
    refine ⟨_, rfl, _, ⟨_, ⟨φ 0, ⟨0, ⟨le_rfl, zero_lt_one⟩,
      perturbedCurve_apply_zero φ lam b ((k : ℝ) / (b : ℝ))⟩, q, hq, rfl⟩, rfl⟩, ?_⟩
    dsimp only; rw [smul_add, smul_inv_smul₀ hlamn_pos.ne']; simp only [center]; abel
  exact quadratic_openSet_subset_image_Icc hlip hper hsep hb hlam0 hlam1 hdiam hc hn k hmem_lhs

end Papers.arxiv_2210_12434
