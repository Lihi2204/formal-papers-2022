module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bisewski and Grigori Jasnovidov,
   "On the speed of convergence of Piterbarg constants", arXiv:2209.13972v2,
   https://arxiv.org/abs/2209.13972. Original paper copyright (c) 2022 Krzysztof Bisewski and
   Grigori Jasnovidov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode for the
   disclaimer of warranties in Section 5). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See Papers/arxiv_2209_13972/README.md for full attribution details. -/

public import Papers.arxiv_2209_13972.Defs

import Papers.arxiv_2209_13972.FbmModulus
import Papers.arxiv_2209_13972.TailAndStandardized

/-!
# Truncation Error and Speed of Convergence for Piterbarg Constants (`arXiv:2209.13972v2`)

This module formalizes under standard Lean axioms Theorems 2.1 and 2.2 and the Monte Carlo
truncation error bound of Krzysztof Bisewski and Grigori Jasnovidov, *On the speed of convergence of
Piterbarg constants* (`arXiv:2209.13972v2`, Sections 2 and 3):

1. **Truncation error bound (Theorem 2.2, lines 231–238)**:
   for `0 < α < 2` and `0 < d`, uniformly in `δ ≥ 0` and for all sufficiently large `T`,
   `discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K T ≤
   Real.exp (-C * T ^ α)`.
2. **Speed of convergence (Theorem 2.1, lines 204–212)**:
   for `0 < α < 2`, `0 < d`, and `K ∈ {Set.Ici 0, Set.univ}`, as `δ → 0⁺`,
   `piterbargConst B P α d K - discretePiterbargConst B P α δ d K ≤
   C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ)`.
3. **Monte Carlo truncation corollary (Section 2, lines 242–255)**:
   setting `S_δ = (-Real.log δ) ^ (2 / α)` for sufficiently small `δ > 0`,
   `piterbargConst B P α d K - truncatedPiterbargConst B P α δ d K S_δ ≤
   C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ)`.

## Main declarations

* `Papers.arxiv_2209_13972.exists_const_truncatedPiterbargConst_sub_le` (Theorem 2.2).
* `Papers.arxiv_2209_13972.exists_const_piterbargConst_sub_discrete_le` (Theorem 2.1).
* `Papers.arxiv_2209_13972.exists_const_piterbargConst_sub_truncated_le` (Section 2 corollary).

## Source correspondence

* `speed_of_convergence_piterbarg_01_11_2022.tex`
  (`arXiv:2209.13972v2`):
  * Theorem 2.2 (lines 231–238; proof lines 419–447):
    `exists_const_truncatedPiterbargConst_sub_le`.
  * Theorem 2.1 (lines 204–212; proof lines 356–417):
    `exists_const_piterbargConst_sub_discrete_le`.
  * Section 2, Monte Carlo simulation error bound (lines 242–255):
    `exists_const_piterbargConst_sub_truncated_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2209_13972

section Helpers

private lemma integral_mul_le_rpow_mul_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hqp : 1 / q + 1 / p = 1) (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω) (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hXq_int : Integrable (fun ω ↦ (X ω) ^ q) P) (hYp_int : Integrable (fun ω ↦ (Y ω) ^ p) P)
    (hXY_int : Integrable (fun ω ↦ X ω * Y ω) P) :
    ∫ ω, X ω * Y ω ∂P ≤
      (∫ ω, (X ω) ^ q ∂P) ^ (1 / q) * (∫ ω, (Y ω) ^ p ∂P) ^ (1 / p) := by
  set A : ℝ := (∫ ω, (X ω) ^ q ∂P) ^ (1 / q)
  set B : ℝ := (∫ ω, (Y ω) ^ p ∂P) ^ (1 / p)
  have hIq_nn : 0 ≤ ∫ ω, (X ω) ^ q ∂P :=
    integral_nonneg_of_ae (hX_nn.mono fun _ hω ↦ Real.rpow_nonneg hω q)
  have hIp_nn : 0 ≤ ∫ ω, (Y ω) ^ p ∂P :=
    integral_nonneg_of_ae (hY_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hIq_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hIp_nn _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hIq0 : ∫ ω, (X ω) ^ q ∂P = 0 := by
      calc ∫ ω, (X ω) ^ q ∂P = ((∫ ω, (X ω) ^ q ∂P) ^ (1 / q)) ^ q := by
            rw [← Real.rpow_mul hIq_nn, one_div_mul_cancel hq.ne', Real.rpow_one]
        _ = A ^ q := rfl
        _ = 0 := by rw [← hA0, Real.zero_rpow hq.ne']
    have hX0 : (fun ω ↦ (X ω) ^ q) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hX_nn.mono fun _ hω ↦ Real.rpow_nonneg hω q) hXq_int).mp
        hIq0
    have hXY0 : (fun ω ↦ X ω * Y ω) =ᵐ[P] 0 := by
      filter_upwards [hX_nn, hX0] with ω hω (hωq : (X ω) ^ q = 0)
      have hx : X ω = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hω (Ne.symm hne)) q).ne' hωq
      simp [hx]
    rw [integral_eq_zero_of_ae hXY0, ← hA0, zero_mul]
  · rcases hB_nn.eq_or_lt with hB0 | hB_pos
    · have hIp0 : ∫ ω, (Y ω) ^ p ∂P = 0 := by
        calc ∫ ω, (Y ω) ^ p ∂P = ((∫ ω, (Y ω) ^ p ∂P) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hIp_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
          _ = B ^ p := rfl
          _ = 0 := by rw [← hB0, Real.zero_rpow hp.ne']
      have hY0 : (fun ω ↦ (Y ω) ^ p) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hY_nn.mono fun _ hω ↦ Real.rpow_nonneg hω p) hYp_int).mp
          hIp0
      have hXY0 : (fun ω ↦ X ω * Y ω) =ᵐ[P] 0 := by
        filter_upwards [hY_nn, hY0] with ω hω (hωp : (Y ω) ^ p = 0)
        have hy : Y ω = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hω (Ne.symm hne)) p).ne' hωp
        simp [hy]
      rw [integral_eq_zero_of_ae hXY0, ← hB0, mul_zero]
    · have hAq : A ^ q = ∫ ω, (X ω) ^ q ∂P := by
        dsimp [A]; rw [← Real.rpow_mul hIq_nn, one_div_mul_cancel hq.ne', Real.rpow_one]
      have hBp : B ^ p = ∫ ω, (Y ω) ^ p ∂P := by
        dsimp [B]; rw [← Real.rpow_mul hIp_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
      have hyoung : ∀ᵐ ω ∂P,
          X ω * Y ω / (A * B) ≤ (1 / q) * ((X ω) ^ q / A ^ q) + (1 / p) * ((Y ω) ^ p / B ^ p) := by
        filter_upwards [hX_nn, hY_nn] with ω hωX hωY
        have hgm : ((X ω) ^ q / A ^ q) ^ (1 / q) * ((Y ω) ^ p / B ^ p) ^ (1 / p) ≤
            (1 / q) * ((X ω) ^ q / A ^ q) + (1 / p) * ((Y ω) ^ p / B ^ p) :=
          Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr hq.le)
            (one_div_nonneg.mpr hp.le)
            (div_nonneg (Real.rpow_nonneg hωX q) (Real.rpow_nonneg hA_pos.le q))
            (div_nonneg (Real.rpow_nonneg hωY p) (Real.rpow_nonneg hB_pos.le p)) hqp
        rw [Real.div_rpow (Real.rpow_nonneg hωX q) (Real.rpow_nonneg hA_pos.le q),
          Real.div_rpow (Real.rpow_nonneg hωY p) (Real.rpow_nonneg hB_pos.le p),
          ← Real.rpow_mul hωX, mul_one_div_cancel hq.ne', Real.rpow_one,
          ← Real.rpow_mul hA_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one,
          ← Real.rpow_mul hωY, mul_one_div_cancel hp.ne', Real.rpow_one,
          ← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one,
          div_mul_div_comm] at hgm
        exact hgm
      have hint_lhs : Integrable (fun ω ↦ X ω * Y ω / (A * B)) P := hXY_int.div_const _
      have hint_rhs : Integrable
          (fun ω ↦ (1 / q) * ((X ω) ^ q / A ^ q) + (1 / p) * ((Y ω) ^ p / B ^ p)) P :=
        ((hXq_int.div_const _).const_mul _).add ((hYp_int.div_const _).const_mul _)
      have hmono := integral_mono_ae hint_lhs hint_rhs hyoung
      rw [integral_div, integral_add ((hXq_int.div_const _).const_mul _)
        ((hYp_int.div_const _).const_mul _), integral_const_mul, integral_div,
        integral_const_mul, integral_div, ← hAq, ← hBp,
        div_self (Real.rpow_pos_of_pos hA_pos q).ne',
        div_self (Real.rpow_pos_of_pos hB_pos p).ne', mul_one, mul_one, hqp] at hmono
      exact (div_le_one (mul_pos hA_pos hB_pos)).mp hmono

private lemma abs_exp_sub_exp_le {x y : ℝ} :
    |Real.exp x - Real.exp y| ≤ Real.exp (max x y) * |x - y| := by
  have h1 : ∀ a b : ℝ, a ≤ b → Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := fun a b hab ↦ by
    have hsub : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab)
    have hlin : 1 - Real.exp (a - b) ≤ b - a := by
      have := Real.add_one_le_exp (a - b); linarith
    calc Real.exp b - Real.exp a
        = Real.exp b * (1 - Real.exp (a - b)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos b).le
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, max_eq_right hxy]
    exact h1 x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx]
    exact h1 y x hyx

private lemma abs_rpow_sub_rpow_le_of_le_one {α t s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |t ^ α - s ^ α| ≤ |t - s| ^ α := by
  rcases le_total s t with hst | hts
  · have hmono : s ^ α ≤ t ^ α := Real.rpow_le_rpow hs hst hα0.le
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hst)]
    have hadd := Real.rpow_add_le_add_rpow hs (sub_nonneg.mpr hst) hα0.le hα1
    rw [add_sub_cancel] at hadd
    linarith
  · have hmono : t ^ α ≤ s ^ α := Real.rpow_le_rpow ht hts hα0.le
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    have hadd := Real.rpow_add_le_add_rpow ht (sub_nonneg.mpr hts) hα0.le hα1
    rw [add_sub_cancel] at hadd
    linarith

private lemma abs_rpow_sub_rpow_le_of_one_lt {α T t s : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hT : 1 ≤ T) (ht : t ∈ Set.Icc (0 : ℝ) T) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    |t ^ α - s ^ α| ≤ 3 * α * T ^ (α - 1) * |t - s| := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hα1_nn : 0 ≤ α - 1 := sub_nonneg.mpr hα1.le
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hmono_bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      b ^ α - a ^ α ≤ 3 * α * T ^ (α - 1) * (b - a) := fun a b ha hab hbT ↦ by
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [Real.zero_rpow hα0.ne', sub_zero, sub_zero]
      have hba : b ^ (α - 1) ≤ T ^ (α - 1) := Real.rpow_le_rpow hab hbT hα1_nn
      calc b ^ α = b ^ (α - 1) * b := by
              rw [← Real.rpow_add_one' hab (by linarith : α - 1 + 1 ≠ 0), sub_add_cancel]
        _ ≤ T ^ (α - 1) * b := mul_le_mul_of_nonneg_right hba hab
        _ = 1 * (T ^ (α - 1) * b) := (one_mul _).symm
        _ ≤ (3 * α) * (T ^ (α - 1) * b) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 3 * α * T ^ (α - 1) * b := by ring
    · by_cases hbig : a ≤ b - a
      · have hb_le : b ≤ 2 * (b - a) := by linarith
        have hba : b ^ (α - 1) ≤ T ^ (α - 1) := Real.rpow_le_rpow (ha_pos.le.trans hab) hbT hα1_nn
        calc b ^ α - a ^ α ≤ b ^ α := sub_le_self _ (Real.rpow_nonneg ha_pos.le α)
          _ = b ^ (α - 1) * b := by
              rw [← Real.rpow_add_one (ha_pos.trans_le hab).ne', sub_add_cancel]
          _ ≤ T ^ (α - 1) * (2 * (b - a)) :=
              mul_le_mul hba hb_le (ha_pos.le.trans hab) (by positivity)
          _ ≤ T ^ (α - 1) * (3 * α * (b - a)) :=
              mul_le_mul_of_nonneg_left (by nlinarith [sub_nonneg.mpr hab]) (by positivity)
          _ = 3 * α * T ^ (α - 1) * (b - a) := by ring
      · push Not at hbig
        let u : ℝ := (b - a) / a
        have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr hab) ha_pos.le
        have hu_le1 : u ≤ 1 := (div_le_one ha_pos).mpr hbig.le
        have hb_eq : b = a * (1 + u) := by dsimp [u]; field_simp [ha_pos.ne']; ring
        have h1u_pow : (1 + u) ^ α ≤ 1 + 3 * u := by
          have h1 : (1 + u) ^ α ≤ (1 + u) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hα2.le
          rw [Real.rpow_two] at h1
          nlinarith [sq_nonneg u]
        have ha_pow : a ^ (α - 1) ≤ T ^ (α - 1) :=
          Real.rpow_le_rpow ha_pos.le (hab.trans hbT) hα1_nn
        calc b ^ α - a ^ α
            = a ^ α * ((1 + u) ^ α - 1) := by
                rw [hb_eq, Real.mul_rpow ha_pos.le (by linarith)]; ring
          _ ≤ a ^ α * (3 * u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 3 * (a ^ (α - 1) * a) * ((b - a) / a) := by
                dsimp [u]; rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]; ring
          _ = 3 * a ^ (α - 1) * (b - a) := by field_simp [ha_pos.ne']
          _ ≤ 3 * α * T ^ (α - 1) * (b - a) := by
              have h1 : 3 * a ^ (α - 1) ≤ 3 * α * T ^ (α - 1) := by
                nlinarith [Real.rpow_pos_of_pos ha_pos (α - 1)]
              exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hs.1 hst hα0.le)),
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hmono_bound s t hs.1 hst ht.2
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ht.1 hts hα0.le)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact hmono_bound t s ht.1 hts hs.2

end Helpers

/-! ### 1. Truncation Error Bound (Theorem 2.2) -/

section Theorem22

/-- **Truncation error bound for Piterbarg constants (Theorem 2.2, lines 231–238)**:
for `0 < α < 2` and `0 < d`, there exist constants `C > 0` and `T₀ > 0` (independent of
`Ω, P, B, K, δ, T`) such that for any two-sided fractional Brownian motion `B` with index `α` under
`P`, `K ∈ {Set.Ici 0, Set.univ}`, any `0 ≤ δ`, and every `T ≥ T₀`,
`discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K T ≤
Real.exp (-C * T ^ α)`. -/
theorem exists_const_truncatedPiterbargConst_sub_le {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    ∃ C > 0, ∃ T₀ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ {K : Set ℝ}, K = Set.Ici 0 ∨ K = Set.univ →
        ∀ {δ T : ℝ}, 0 ≤ δ → T₀ ≤ T →
          discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K T ≤
            Real.exp (-C * T ^ α) := by
  obtain ⟨q, hq1, M_q, hMq_pos, hsup_lq⟩ :=
    exists_gt_one_integrable_rpow_piterbargSup_univ hα0 hα2 hd
  obtain ⟨C_cr, hCcr_pos, c_cr, hccr_pos, hcross⟩ := exists_crossing_tail_bound hα0 hα2 hd
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  let p : ℝ := q / (q - 1)
  have hp_pos : 0 < p := div_pos hq_pos (sub_pos.mpr hq1)
  have hqp : 1 / q + 1 / p = 1 := by dsimp [p]; field_simp [hq_pos.ne', (sub_pos.mpr hq1).ne']; ring
  let c₁ : ℝ := c_cr * (2 : ℝ) ^ (-α) / p
  have hc₁_pos : 0 < c₁ := by positivity
  let C_tr : ℝ := c₁ / 2
  have hCtr_pos : 0 < C_tr := half_pos hc₁_pos
  let K_pre : ℝ := M_q * C_cr ^ (1 / p)
  have hKpre_pos : 0 < K_pre := by positivity
  let T₀ : ℝ := max 1 ((max 0 (Real.log K_pre) / (c₁ / 2)) ^ (1 / α))
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_tr, hCtr_pos, T₀, hT₀_pos, ?_⟩
  intro Ω _ P B hB K hK δ T hδ hT_ge
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h0K : (0 : ℝ) ∈ K := by
    rcases hK with rfl | rfl
    · exact le_rfl
    · exact mem_univ 0
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT_ge
  have hT_pos : 0 < T := zero_lt_one.trans_le hT1
  let Q_far := {r : ℚ // T / 2 < |(r : ℝ)|}
  let E_T : Set Ω := ⋃ r : Q_far, {ω | 0 < piterbargDriftProcess B α d (r.1 : ℝ) ω}
  have hE_null : NullMeasurableSet E_T P := by
    refine NullMeasurableSet.iUnion fun r ↦ ?_
    have hm : AEMeasurable (piterbargDriftProcess B α d (r.1 : ℝ)) P :=
      ((hB.aemeasurable (r.1 : ℝ)).const_mul √2).sub aemeasurable_const
    exact hm.nullMeasurable measurableSet_Ioi
  have hE_sub : E_T ⊆ {ω | ∃ t : ℝ, T / 2 ≤ |t| ∧ 0 < piterbargDriftProcess B α d t ω} := by
    intro ω hω
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hω
    exact ⟨(r.1 : ℝ), r.2.le, hr⟩
  have hE_prob : P.real E_T ≤ C_cr * Real.exp (-c_cr * (T / 2) ^ α) :=
    (measureReal_mono hE_sub (measure_ne_top P _)).trans (hcross hB (T / 2) (half_pos hT_pos).le)
  have h0_trunc : (0 : ℝ) ∈ K ∩ discretizedIcc (-T) T δ :=
    ⟨h0K, zero_mem_discretizedIcc (neg_nonpos.mpr hT_pos.le) hT_pos.le δ⟩
  have h0_full : (0 : ℝ) ∈ piterbargGrid δ ∩ K := ⟨zero_mem_piterbargGrid δ, h0K⟩
  have hae_diff :
      (fun ω ↦ piterbargSup B α d (piterbargGrid δ ∩ K) ω -
        piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω) ≤ᵐ[P]
      fun ω ↦ piterbargSup B α d Set.univ ω * E_T.indicator (1 : Ω → ℝ) ω := by
    filter_upwards [hB.ae_continuous, ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd,
      hB.eval_zero_ae_eq_zero (half_pos hα0)] with ω hcont hbdd hB0
    have hbdd_exp :
        BddAbove ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' Set.univ) :=
      (bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd
    have hZ0 : piterbargDriftProcess B α d 0 ω = 0 := by
      rw [piterbargDriftProcess_zero B hα0.ne', hB0, mul_zero]
    have h1_le_trunc : 1 ≤ piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω :=
      one_le_piterbargSup B hα0.ne' d h0_trunc hB0 (hbdd_exp.mono (image_mono (subset_univ _)))
    by_cases hωE : ω ∈ E_T
    · simp only [Set.indicator_of_mem hωE, Pi.one_apply, mul_one]
      have hle_univ : piterbargSup B α d (piterbargGrid δ ∩ K) ω ≤
          piterbargSup B α d Set.univ ω :=
        piterbargSup_mono B α d (subset_univ _) ⟨0, h0_full⟩ hbdd_exp
      have h0_le : 0 ≤ piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω :=
        zero_le_one.trans h1_le_trunc
      linarith
    · simp only [Set.indicator_of_notMem hωE, mul_zero]
      have hfull_le_trunc : piterbargSup B α d (piterbargGrid δ ∩ K) ω ≤
          piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω := by
        refine csSup_le (Set.Nonempty.image _ ⟨0, h0_full⟩) ?_
        rintro _ ⟨t, ⟨ht_grid, htK⟩, rfl⟩
        by_cases htT : |t| ≤ T
        · have ht_mem : t ∈ K ∩ discretizedIcc (-T) T δ :=
            ⟨htK, ⟨abs_le.mp htT, ht_grid⟩⟩
          exact le_csSup (hbdd_exp.mono (image_mono (subset_univ _))) ⟨t, ht_mem, rfl⟩
        · push Not at htT
          have hZt_le0 : piterbargDriftProcess B α d t ω ≤ 0 := by
            by_contra hpos
            push Not at hpos
            have hcont_Z : Continuous (fun s : ℝ ↦ piterbargDriftProcess B α d s ω) :=
              (continuous_const.mul hcont).sub
                (continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr hα0.le)))
            let U : Set ℝ := {s : ℝ | T / 2 < |s|} ∩
              {s : ℝ | 0 < piterbargDriftProcess B α d s ω}
            have hU_open : IsOpen U :=
              (isOpen_lt continuous_const continuous_abs).inter
                (isOpen_lt continuous_const hcont_Z)
            have htU : t ∈ U := ⟨show T / 2 < |t| by linarith, hpos⟩
            obtain ⟨r, hrU⟩ := Rat.denseRange_cast.exists_mem_open hU_open ⟨t, htU⟩
            exact hωE (Set.mem_iUnion.mpr ⟨⟨r, hrU.1⟩, hrU.2⟩)
          exact (Real.exp_le_one_iff.mpr hZt_le0).trans h1_le_trunc
      linarith
  have hm_full : AEMeasurable (fun ω ↦ piterbargSup B α d (piterbargGrid δ ∩ K) ω) P := by
    by_cases hδ0 : δ = 0
    · subst hδ0
      rw [piterbargGrid_zero, univ_inter]
      rcases hK with rfl | rfl
      · exact aemeasurable_piterbargSup_Ici α d 0 hB.aemeasurable hB.ae_continuous
      · exact aemeasurable_piterbargSup_univ α d hB.aemeasurable hB.ae_continuous
    · exact aemeasurable_piterbargSup_piterbargGrid_inter α hδ0 d K hB.aemeasurable
  have hm_trunc : AEMeasurable (fun ω ↦ piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω) P := by
    by_cases hδ0 : δ = 0
    · subst hδ0
      rw [discretizedIcc_zero]
      rcases hK with rfl | rfl
      · have heq : Set.Ici (0 : ℝ) ∩ Set.Icc (-T) T = Set.Icc 0 T := by
          ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
        rw [heq]
        exact aemeasurable_piterbargSup_Icc α d 0 T hB.aemeasurable hB.ae_continuous
      · rw [univ_inter]
        exact aemeasurable_piterbargSup_Icc α d (-T) T hB.aemeasurable hB.ae_continuous
    · exact aemeasurable_piterbargSup_inter_discretizedIcc α hδ0 d K T hB.aemeasurable
  have hint_full : Integrable (fun ω ↦ piterbargSup B α d (piterbargGrid δ ∩ K) ω) P :=
    integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, h0_full⟩ hm_full
  have hint_trunc : Integrable (fun ω ↦ piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω) P :=
    integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, h0_trunc⟩ hm_trunc
  obtain ⟨hXq_int, hXq_ub⟩ := hsup_lq hB
  let E_m : Set Ω := toMeasurable P E_T
  have hEm_meas : MeasurableSet E_m := measurableSet_toMeasurable P E_T
  have hEm_ae : E_m =ᵐ[P] E_T := hE_null.toMeasurable_ae_eq
  have hind_ae : E_m.indicator (1 : Ω → ℝ) =ᵐ[P] E_T.indicator (1 : Ω → ℝ) := by
    filter_upwards [hEm_ae] with ω hω
    by_cases h1 : ω ∈ E_m
    · have h2 : ω ∈ E_T := hω.mp h1
      simp [h1, h2]
    · have h2 : ω ∉ E_T := fun h2 ↦ h1 (hω.mpr h2)
      simp [h1, h2]
  have hind_m_int : Integrable (E_m.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hEm_meas
  have hYp_eq : (fun ω ↦ (E_T.indicator (1 : Ω → ℝ) ω) ^ p) = E_T.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases hω : ω ∈ E_T
    · simp [hω, Real.one_rpow]
    · simp [hω, Real.zero_rpow hp_pos.ne']
  have hYp_int : Integrable (fun ω ↦ (E_T.indicator (1 : Ω → ℝ) ω) ^ p) P := by
    rw [hYp_eq]; exact hind_m_int.congr hind_ae
  have hXY_int :
      Integrable (fun ω ↦ piterbargSup B α d Set.univ ω * E_T.indicator (1 : Ω → ℝ) ω) P := by
    have hint_u : Integrable (fun ω ↦ piterbargSup B α d Set.univ ω) P :=
      integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, mem_univ 0⟩
        (aemeasurable_piterbargSup_univ α d hB.aemeasurable hB.ae_continuous)
    refine hint_u.mono' (hint_u.aestronglyMeasurable.mul
      (hind_m_int.congr hind_ae).aestronglyMeasurable) ?_
    filter_upwards with ω
    by_cases hω : ω ∈ E_T
    · simp [hω, abs_of_nonneg (piterbargSup_nonneg B α d Set.univ ω)]
    · simp [hω, piterbargSup_nonneg]
  have hholder := integral_mul_le_rpow_mul_rpow hq_pos hp_pos hqp
    (ae_of_all _ fun ω ↦ piterbargSup_nonneg _ _ _ _ ω)
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    hXq_int hYp_int hXY_int
  have hYp_int_eq : (∫ ω, (E_T.indicator (1 : Ω → ℝ) ω) ^ p ∂P) ^ (1 / p) =
      (P.real E_T) ^ (1 / p) := by
    rw [hYp_eq, ← integral_congr_ae hind_ae, integral_indicator_one hEm_meas,
      measureReal_congr hEm_ae]
  have htail_rpow : (P.real E_T) ^ (1 / p) ≤ K_pre / M_q * Real.exp (-c₁ * T ^ α) := by
    have h1 := Real.rpow_le_rpow measureReal_nonneg hE_prob (one_div_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow hCcr_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at h1
    have hpow2 : (T / 2) ^ α = (2 : ℝ) ^ (-α) * T ^ α := by
      rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (inv_nonneg.mpr zero_le_two) hT_pos.le,
        Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    have hexp_eq : -c_cr * (T / 2) ^ α * (1 / p) = -c₁ * T ^ α := by
      rw [hpow2]; dsimp [c₁]; ring
    rw [hexp_eq] at h1
    have hK_div : K_pre / M_q = C_cr ^ (1 / p) := by
      dsimp [K_pre]; exact mul_div_cancel_left₀ _ hMq_pos.ne'
    rwa [← hK_div] at h1
  have hKpre_le : K_pre ≤ Real.exp ((c₁ / 2) * T ^ α) := by
    have hlog_le : Real.log K_pre ≤ (c₁ / 2) * T ^ α := by
      have hT_rpow : ((max 0 (Real.log K_pre) / (c₁ / 2)) ^ (1 / α)) ^ α ≤ T ^ α :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) ((le_max_right _ _).trans hT_ge)
          hα0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at hT_rpow
      have h2 := (div_le_iff₀' (half_pos hc₁_pos)).mp hT_rpow
      exact (le_max_right 0 (Real.log K_pre)).trans h2
    calc K_pre = Real.exp (Real.log K_pre) := (Real.exp_log hKpre_pos).symm
      _ ≤ Real.exp ((c₁ / 2) * T ^ α) := Real.exp_le_exp.mpr hlog_le
  calc discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K T
      = ∫ ω, (piterbargSup B α d (piterbargGrid δ ∩ K) ω -
          piterbargSup B α d (K ∩ discretizedIcc (-T) T δ) ω) ∂P :=
        (integral_sub hint_full hint_trunc).symm
    _ ≤ ∫ ω, piterbargSup B α d Set.univ ω * E_T.indicator (1 : Ω → ℝ) ω ∂P :=
        integral_mono_ae (hint_full.sub hint_trunc) hXY_int hae_diff
    _ ≤ (∫ ω, (piterbargSup B α d Set.univ ω) ^ q ∂P) ^ (1 / q) *
          (∫ ω, (E_T.indicator (1 : Ω → ℝ) ω) ^ p ∂P) ^ (1 / p) := hholder
    _ ≤ M_q * (P.real E_T) ^ (1 / p) := by
        rw [hYp_int_eq]
        exact mul_le_mul_of_nonneg_right hXq_ub (Real.rpow_nonneg measureReal_nonneg _)
    _ ≤ M_q * (K_pre / M_q * Real.exp (-c₁ * T ^ α)) :=
        mul_le_mul_of_nonneg_left htail_rpow hMq_pos.le
    _ = K_pre * Real.exp (-c₁ * T ^ α) := by field_simp [hMq_pos.ne']
    _ ≤ Real.exp ((c₁ / 2) * T ^ α) * Real.exp (-c₁ * T ^ α) :=
        mul_le_mul_of_nonneg_right hKpre_le (Real.exp_pos _).le
    _ = Real.exp (-C_tr * T ^ α) := by
        rw [← Real.exp_add]; congr 1; dsimp [C_tr]; ring

end Theorem22

/-! ### 2. Speed of Convergence on `[0, T]` and Infinite Horizon (Theorem 2.1) -/

section Theorem21

private lemma integral_piterbargSup_Icc_sub_discretizedIcc_le {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    ∃ C_mod > 0, ∃ C_dr > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ {T δ : ℝ}, 1 ≤ T → 0 < δ → δ < T / 4 →
          ∫ ω, (piterbargSup B α d (Set.Icc 0 T) ω -
            piterbargSup B α d (discretizedIcc 0 T δ) ω) ∂P ≤
          C_mod * δ ^ (α / 2) * √(|Real.log (δ / T)|) +
            C_dr * (if α ≤ 1 then δ ^ α else T ^ (α - 1) * δ) := by
  obtain ⟨q, hq1, M_q, hMq_pos, hsup_lq⟩ :=
    exists_gt_one_integrable_rpow_piterbargSup_univ hα0 hα2 hd
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  let p : ℝ := q / (q - 1)
  have hp_pos : 0 < p := div_pos hq_pos (sub_pos.mpr hq1)
  have hqp : 1 / q + 1 / p = 1 := by dsimp [p]; field_simp [hq_pos.ne', (sub_pos.mpr hq1).ne']; ring
  obtain ⟨K_mod, hKmod_pos, hmod_lp⟩ :=
    exists_const_rpow_integral_fbmModulus_le_of_lt_quarter hp_pos hα0 hα2
  let C_mod : ℝ := √2 * M_q * K_mod
  let C_dr : ℝ := (1 + d) * M_q * (if α ≤ 1 then 1 else 3 * α)
  refine ⟨C_mod, by positivity, C_dr, by positivity, ?_⟩
  intro Ω _ P B hB T δ hT1 hδ0 hδ_lt
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hT_pos : 0 < T := zero_lt_one.trans_le hT1
  let step_dr : ℝ := (1 + d) * (if α ≤ 1 then δ ^ α else 3 * α * T ^ (α - 1) * δ)
  have hstep_nn : 0 ≤ step_dr := by
    dsimp [step_dr]; split_ifs <;> positivity
  have hae_pw :
      (fun ω ↦ piterbargSup B α d (Set.Icc 0 T) ω -
        piterbargSup B α d (discretizedIcc 0 T δ) ω) ≤ᵐ[P]
      fun ω ↦ piterbargSup B α d Set.univ ω * (√2 * fbmModulus B T δ ω + step_dr) := by
    filter_upwards [hB.ae_continuous, ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd] with
      ω hcont hbdd
    have hcont_Z : Continuous (fun t : ℝ ↦ piterbargDriftProcess B α d t ω) :=
      (continuous_const.mul hcont).sub
        (continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr hα0.le)))
    have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) :=
      Real.continuous_exp.comp hcont_Z
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, le_rfl, hT_pos.le⟩ : (Set.Icc (0 : ℝ) T).Nonempty) hcont_exp.continuousOn
    obtain ⟨s₀, hs₀, hts₀⟩ := exists_mem_discretizedIcc_abs_sub_le hδ0 ht₀
    have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) T := hs₀.1
    have hsup_le_t₀ : piterbargSup B α d (Set.Icc 0 T) ω ≤
        Real.exp (piterbargDriftProcess B α d t₀ ω) := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, hT_pos.le⟩) ?_
      rintro _ ⟨t, ht, rfl⟩; exact ht₀_max ht
    have hs₀_le_sup : Real.exp (piterbargDriftProcess B α d s₀ ω) ≤
        piterbargSup B α d (discretizedIcc 0 T δ) ω :=
      le_csSup (((bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd).mono
        (image_mono (subset_univ _))) ⟨s₀, hs₀, rfl⟩
    have hexp_diff : Real.exp (piterbargDriftProcess B α d t₀ ω) -
        Real.exp (piterbargDriftProcess B α d s₀ ω) ≤
        Real.exp (max (piterbargDriftProcess B α d t₀ ω) (piterbargDriftProcess B α d s₀ ω)) *
          |piterbargDriftProcess B α d t₀ ω - piterbargDriftProcess B α d s₀ ω| :=
      (le_abs_self _).trans abs_exp_sub_exp_le
    have hmax_le_univ :
        Real.exp (max (piterbargDriftProcess B α d t₀ ω) (piterbargDriftProcess B α d s₀ ω)) ≤
          piterbargSup B α d Set.univ ω := by
      rcases le_total (piterbargDriftProcess B α d t₀ ω) (piterbargDriftProcess B α d s₀ ω) with
        hle | hle
      · rw [max_eq_right hle]
        exact le_csSup ((bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd)
          ⟨s₀, mem_univ _, rfl⟩
      · rw [max_eq_left hle]
        exact le_csSup ((bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd)
          ⟨t₀, mem_univ _, rfl⟩
    have hmod_le : |B t₀ ω - B s₀ ω| ≤ fbmModulus B T δ ω := by
      have hbdd_mod : BddAbove ((fun p : ℝ × ℝ ↦ |B p.1 ω - B p.2 ω|) ''
          {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T ∧ |p.1 - p.2| ≤ δ}) := by
        have hcomp : IsCompact
            {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T ∧ |p.1 - p.2| ≤ δ} := by
          have heq : {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T ∧ |p.1 - p.2| ≤ δ} =
              (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) ∩ {p : ℝ × ℝ | |p.1 - p.2| ≤ δ} := by
            ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc]
            tauto
          rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).inter_right
            (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const)
        exact hcomp.bddAbove_image
          ((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).abs.continuousOn
      rw [fbmModulus_def]
      exact le_csSup hbdd_mod ⟨(t₀, s₀), ⟨ht₀, hs₀_Icc, hts₀⟩, rfl⟩
    have hdr_le : (1 + d) * |t₀ ^ α - s₀ ^ α| ≤ step_dr := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      by_cases hα1 : α ≤ 1
      · simp only [hα1, ↓reduceIte]
        exact (abs_rpow_sub_rpow_le_of_le_one hα0 hα1 ht₀.1 hs₀_Icc.1).trans
          (Real.rpow_le_rpow (abs_nonneg _) hts₀ hα0.le)
      · push Not at hα1
        simp only [not_le.mpr hα1, ↓reduceIte]
        exact (abs_rpow_sub_rpow_le_of_one_lt hα1 hα2 hT1 ht₀ hs₀_Icc).trans
          (mul_le_mul_of_nonneg_left hts₀ (by positivity))
    have hZ_diff : |piterbargDriftProcess B α d t₀ ω - piterbargDriftProcess B α d s₀ ω| ≤
        √2 * fbmModulus B T δ ω + step_dr := by
      rw [piterbargDriftProcess_apply, piterbargDriftProcess_apply,
        abs_of_nonneg ht₀.1, abs_of_nonneg hs₀_Icc.1]
      have heq : √2 * B t₀ ω - (1 + d) * t₀ ^ α - (√2 * B s₀ ω - (1 + d) * s₀ ^ α) =
          √2 * (B t₀ ω - B s₀ ω) - (1 + d) * (t₀ ^ α - s₀ ^ α) := by ring
      rw [heq]
      calc |√2 * (B t₀ ω - B s₀ ω) - (1 + d) * (t₀ ^ α - s₀ ^ α)|
          ≤ |√2 * (B t₀ ω - B s₀ ω)| + |(1 + d) * (t₀ ^ α - s₀ ^ α)| := abs_sub _ _
        _ = √2 * |B t₀ ω - B s₀ ω| + (1 + d) * |t₀ ^ α - s₀ ^ α| := by
            rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr two_pos),
              abs_mul, abs_of_pos (by linarith : 0 < 1 + d)]
        _ ≤ √2 * fbmModulus B T δ ω + step_dr :=
            add_le_add (mul_le_mul_of_nonneg_left hmod_le (Real.sqrt_nonneg 2)) hdr_le
    calc piterbargSup B α d (Set.Icc 0 T) ω - piterbargSup B α d (discretizedIcc 0 T δ) ω
        ≤ Real.exp (piterbargDriftProcess B α d t₀ ω) -
            Real.exp (piterbargDriftProcess B α d s₀ ω) := by linarith
      _ ≤ Real.exp (max (piterbargDriftProcess B α d t₀ ω) (piterbargDriftProcess B α d s₀ ω)) *
            |piterbargDriftProcess B α d t₀ ω - piterbargDriftProcess B α d s₀ ω| := hexp_diff
      _ ≤ piterbargSup B α d Set.univ ω * (√2 * fbmModulus B T δ ω + step_dr) :=
          mul_le_mul hmax_le_univ hZ_diff (abs_nonneg _)
            (piterbargSup_nonneg B α d Set.univ ω)
  have hint_Icc : Integrable (fun ω ↦ piterbargSup B α d (Set.Icc 0 T) ω) P :=
    integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, le_rfl, hT_pos.le⟩
      (aemeasurable_piterbargSup_Icc α d 0 T hB.aemeasurable hB.ae_continuous)
  have hint_dIcc : Integrable (fun ω ↦ piterbargSup B α d (discretizedIcc 0 T δ) ω) P := by
    have heq : discretizedIcc 0 T δ = Set.Ici (0 : ℝ) ∩ discretizedIcc (-T) T δ := by
      ext t; simp only [discretizedIcc_def, mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨h0, htT⟩, hg⟩ ↦ ⟨h0, ⟨by linarith, htT⟩, hg⟩,
        fun ⟨h0, ⟨_, htT⟩, hg⟩ ↦ ⟨⟨h0, htT⟩, hg⟩⟩
    rw [heq]
    exact integrable_piterbargSup_of_nonempty hB hα0 hα2 hd
      ⟨0, le_rfl, zero_mem_discretizedIcc (neg_nonpos.mpr hT_pos.le) hT_pos.le δ⟩
      (aemeasurable_piterbargSup_inter_discretizedIcc α hδ0.ne' d (Set.Ici 0) T hB.aemeasurable)
  obtain ⟨hXq_int, hXq_ub⟩ := hsup_lq hB
  obtain ⟨hYp_int, hYp_ub⟩ := hmod_lp hT_pos hB hδ0 hδ_lt
  have hint_u : Integrable (fun ω ↦ piterbargSup B α d Set.univ ω) P :=
    integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, mem_univ 0⟩
      (aemeasurable_piterbargSup_univ α d hB.aemeasurable hB.ae_continuous)
  have hint_u_lq : (∫ ω, piterbargSup B α d Set.univ ω ∂P) ≤ M_q := by
    have h1 := integral_mul_le_rpow_mul_rpow hq_pos hp_pos hqp
      (ae_of_all _ fun ω ↦ piterbargSup_nonneg _ _ _ _ ω)
      (ae_of_all _ fun _ ↦ zero_le_one)
      hXq_int (by simp [Real.one_rpow])
      (by simpa using hint_u)
    simpa [Real.one_rpow] using h1.trans (mul_le_mul_of_nonneg_right hXq_ub (by norm_num))
  have hXY_int : Integrable (fun ω ↦ piterbargSup B α d Set.univ ω * fbmModulus B T δ ω) P := by
    have hprod_meas : AEMeasurable
        (fun ω ↦ piterbargSup B α d Set.univ ω * fbmModulus B T δ ω) P :=
      hint_u.aestronglyMeasurable.aemeasurable.mul
        (aemeasurable_fbmModulus hB.aemeasurable hB.ae_continuous hT_pos hδ0)
    refine ((hXq_int.div_const q).add (hYp_int.div_const p)).mono'
      hprod_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    have hX0 : 0 ≤ piterbargSup B α d Set.univ ω := piterbargSup_nonneg _ _ _ _ ω
    have hY0 : 0 ≤ fbmModulus B T δ ω := fbmModulus_nonneg _ _ _ ω
    rw [Real.norm_of_nonneg (mul_nonneg hX0 hY0)]
    have hgm : (piterbargSup B α d Set.univ ω ^ q) ^ (1 / q) *
        (fbmModulus B T δ ω ^ p) ^ (1 / p) ≤
        (1 / q) * piterbargSup B α d Set.univ ω ^ q + (1 / p) * fbmModulus B T δ ω ^ p :=
      Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr hq_pos.le)
        (one_div_nonneg.mpr hp_pos.le) (Real.rpow_nonneg hX0 q) (Real.rpow_nonneg hY0 p) hqp
    rw [← Real.rpow_mul hX0, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hY0, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hgm
    calc piterbargSup B α d Set.univ ω * fbmModulus B T δ ω
        ≤ (1 / q) * piterbargSup B α d Set.univ ω ^ q +
            (1 / p) * fbmModulus B T δ ω ^ p := hgm
      _ = ((fun x ↦ piterbargSup B α d Set.univ x ^ q / q) +
            fun x ↦ fbmModulus B T δ x ^ p / p) ω := by simp only [Pi.add_apply]; ring
  have hrhs_int : Integrable
      (fun ω ↦ piterbargSup B α d Set.univ ω * (√2 * fbmModulus B T δ ω + step_dr)) P := by
    have heq : (fun ω ↦ piterbargSup B α d Set.univ ω * (√2 * fbmModulus B T δ ω + step_dr)) =
        fun ω ↦ √2 * (piterbargSup B α d Set.univ ω * fbmModulus B T δ ω) +
          step_dr * piterbargSup B α d Set.univ ω := by ext ω; ring
    rw [heq]; exact (hXY_int.const_mul √2).add (hint_u.const_mul step_dr)
  have hholder := integral_mul_le_rpow_mul_rpow hq_pos hp_pos hqp
    (ae_of_all _ fun ω ↦ piterbargSup_nonneg _ _ _ _ ω)
    (ae_of_all _ fun ω ↦ fbmModulus_nonneg _ _ _ ω)
    hXq_int hYp_int hXY_int
  calc ∫ ω, (piterbargSup B α d (Set.Icc 0 T) ω -
          piterbargSup B α d (discretizedIcc 0 T δ) ω) ∂P
      ≤ ∫ ω, piterbargSup B α d Set.univ ω * (√2 * fbmModulus B T δ ω + step_dr) ∂P :=
        integral_mono_ae (hint_Icc.sub hint_dIcc) hrhs_int hae_pw
    _ = √2 * (∫ ω, piterbargSup B α d Set.univ ω * fbmModulus B T δ ω ∂P) +
          step_dr * (∫ ω, piterbargSup B α d Set.univ ω ∂P) := by
        have heq : (fun ω ↦ piterbargSup B α d Set.univ ω * (√2 * fbmModulus B T δ ω + step_dr)) =
            fun ω ↦ √2 * (piterbargSup B α d Set.univ ω * fbmModulus B T δ ω) +
              step_dr * piterbargSup B α d Set.univ ω := by ext ω; ring
        rw [heq, integral_add (hXY_int.const_mul √2) (hint_u.const_mul step_dr),
          integral_const_mul, integral_const_mul]
    _ ≤ √2 * (M_q * (K_mod * δ ^ (α / 2) * √(|Real.log (δ / T)|))) + step_dr * M_q :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul hXq_ub hYp_ub
            (Real.rpow_nonneg (integral_nonneg_of_ae (ae_of_all _ fun ω ↦
              Real.rpow_nonneg (fbmModulus_nonneg _ _ _ ω) p)) _) hMq_pos.le))
            (Real.sqrt_nonneg 2))
          (mul_le_mul_of_nonneg_left hint_u_lq hstep_nn)
    _ = C_mod * δ ^ (α / 2) * √(|Real.log (δ / T)|) +
          C_dr * (if α ≤ 1 then δ ^ α else T ^ (α - 1) * δ) := by
        dsimp [C_mod, C_dr, step_dr]; split_ifs <;> ring

private lemma truncatedPiterbargConst_zero_sub_le_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ → Ω → ℝ} {α d T δ : ℝ}
    (hB : IsTwoSidedFBM (α / 2) B P) (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d)
    (hT : 0 ≤ T) (hδ : 0 < δ) {K : Set ℝ} (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    truncatedPiterbargConst B P α 0 d K T - truncatedPiterbargConst B P α δ d K T ≤
      (∫ ω, (piterbargSup B α d (Set.Icc 0 T) ω -
        piterbargSup B α d (discretizedIcc 0 T δ) ω) ∂P) +
      (∫ ω, (piterbargSup (fun u ↦ B (-u)) α d (Set.Icc 0 T) ω -
        piterbargSup (fun u ↦ B (-u)) α d (discretizedIcc 0 T δ) ω) ∂P) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hint_Icc : ∀ Y : ℝ → Ω → ℝ, IsTwoSidedFBM (α / 2) Y P →
      Integrable (fun ω ↦ piterbargSup Y α d (Set.Icc 0 T) ω) P := fun Y hY ↦
    integrable_piterbargSup_of_nonempty hY hα0 hα2 hd ⟨0, le_rfl, hT⟩
      (aemeasurable_piterbargSup_Icc α d 0 T hY.aemeasurable hY.ae_continuous)
  have hint_dIcc : ∀ Y : ℝ → Ω → ℝ, IsTwoSidedFBM (α / 2) Y P →
      Integrable (fun ω ↦ piterbargSup Y α d (discretizedIcc 0 T δ) ω) P := fun Y hY ↦ by
    have heq : discretizedIcc 0 T δ = Set.Ici (0 : ℝ) ∩ discretizedIcc (-T) T δ := by
      ext t; simp only [discretizedIcc_def, mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨⟨h0, htT⟩, hg⟩ ↦ ⟨h0, ⟨by linarith, htT⟩, hg⟩,
        fun ⟨h0, ⟨_, htT⟩, hg⟩ ↦ ⟨⟨h0, htT⟩, hg⟩⟩
    rw [heq]
    exact integrable_piterbargSup_of_nonempty hY hα0 hα2 hd
      ⟨0, le_rfl, zero_mem_discretizedIcc (neg_nonpos.mpr hT) hT δ⟩
      (aemeasurable_piterbargSup_inter_discretizedIcc α hδ.ne' d (Set.Ici 0) T hY.aemeasurable)
  rcases hK with rfl | rfl
  · have hset0 : Set.Ici (0 : ℝ) ∩ discretizedIcc (-T) T 0 = Set.Icc 0 T := by
      ext t; simp only [discretizedIcc_zero, mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨h0, _, htT⟩ ↦ ⟨h0, htT⟩, fun ⟨h0, htT⟩ ↦ ⟨h0, by linarith, htT⟩⟩
    have hsetδ : Set.Ici (0 : ℝ) ∩ discretizedIcc (-T) T δ = discretizedIcc 0 T δ := by
      ext t; simp only [discretizedIcc_def, mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun ⟨h0, ⟨_, htT⟩, hg⟩ ↦ ⟨⟨h0, htT⟩, hg⟩,
        fun ⟨⟨h0, htT⟩, hg⟩ ↦ ⟨h0, ⟨by linarith, htT⟩, hg⟩⟩
    rw [truncatedPiterbargConst_def, truncatedPiterbargConst_def, hset0, hsetδ,
      ← integral_sub (hint_Icc B hB) (hint_dIcc B hB)]
    have hnn : 0 ≤ ∫ ω, (piterbargSup (fun u ↦ B (-u)) α d (Set.Icc 0 T) ω -
        piterbargSup (fun u ↦ B (-u)) α d (discretizedIcc 0 T δ) ω) ∂P := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_bddAbove_piterbargDriftProcess_univ hB.isTwoSidedFBM_neg hα0 hα2 hd] with
        ω hbdd
      simp only [Pi.zero_apply]
      have hsub : discretizedIcc 0 T δ ⊆ Set.Icc 0 T := inter_subset_left
      have hne : (discretizedIcc 0 T δ).Nonempty := ⟨0, zero_mem_discretizedIcc le_rfl hT δ⟩
      linarith [piterbargSup_mono (fun u ↦ B (-u)) α d hsub hne
        (((bddAbove_image_exp_piterbargDriftProcess_iff
          (fun u ↦ B (-u)) α d Set.univ ω).mpr hbdd).mono (image_mono (subset_univ _)))]
    linarith
  · have hset0 : Set.univ ∩ discretizedIcc (-T) T 0 = Set.Icc (-T) T := by
      rw [univ_inter, discretizedIcc_zero]
    have hsetδ : Set.univ ∩ discretizedIcc (-T) T δ = discretizedIcc (-T) T δ := univ_inter _
    have hint_t0 :
        Integrable (fun ω ↦ piterbargSup B α d (Set.univ ∩ discretizedIcc (-T) T 0) ω) P := by
      rw [hset0]
      exact integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, neg_nonpos.mpr hT, hT⟩
        (aemeasurable_piterbargSup_Icc α d (-T) T hB.aemeasurable hB.ae_continuous)
    have hint_tδ :
        Integrable (fun ω ↦ piterbargSup B α d (Set.univ ∩ discretizedIcc (-T) T δ) ω) P :=
      integrable_piterbargSup_of_nonempty hB hα0 hα2 hd
        ⟨0, mem_univ 0, zero_mem_discretizedIcc (neg_nonpos.mpr hT) hT δ⟩
        (aemeasurable_piterbargSup_inter_discretizedIcc α hδ.ne' d Set.univ T hB.aemeasurable)
    have hint_rhs1 : Integrable (fun ω ↦ piterbargSup B α d (Set.Icc 0 T) ω -
        piterbargSup B α d (discretizedIcc 0 T δ) ω) P := (hint_Icc B hB).sub (hint_dIcc B hB)
    have hint_rhs2 : Integrable (fun ω ↦ piterbargSup (fun u ↦ B (-u)) α d (Set.Icc 0 T) ω -
        piterbargSup (fun u ↦ B (-u)) α d (discretizedIcc 0 T δ) ω) P :=
      (hint_Icc (fun u ↦ B (-u)) hB.isTwoSidedFBM_neg).sub
        (hint_dIcc (fun u ↦ B (-u)) hB.isTwoSidedFBM_neg)
    rw [truncatedPiterbargConst_def, truncatedPiterbargConst_def,
      ← integral_sub hint_t0 hint_tδ, hset0, hsetδ,
      ← integral_add hint_rhs1 hint_rhs2]
    have hint_lhs : Integrable
        (fun ω ↦ piterbargSup B α d (Set.Icc (-T) T) ω -
          piterbargSup B α d (discretizedIcc (-T) T δ) ω) P := by
      have h := hint_t0.sub hint_tδ
      rw [hset0, hsetδ] at h
      exact h
    refine integral_mono_ae hint_lhs (hint_rhs1.add hint_rhs2) ?_
    filter_upwards [ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd] with ω hbdd
    have hbdd_exp :
        BddAbove ((fun t : ℝ ↦ Real.exp (piterbargDriftProcess B α d t ω)) '' Set.univ) :=
      (bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd
    have hunion0 : Set.Icc (-T) T = Set.Icc (-T) 0 ∪ Set.Icc 0 T :=
      (Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT) hT).symm
    have hunionδ : discretizedIcc (-T) T δ = discretizedIcc (-T) 0 δ ∪ discretizedIcc 0 T δ := by
      rw [discretizedIcc_def, hunion0, union_inter_distrib_right]; rfl
    have hne_Icc_l : (Set.Icc (-T) 0).Nonempty := ⟨0, neg_nonpos.mpr hT, le_rfl⟩
    have hne_Icc_r : (Set.Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
    have hne_dIcc_l : (discretizedIcc (-T) 0 δ).Nonempty :=
      ⟨0, zero_mem_discretizedIcc (neg_nonpos.mpr hT) le_rfl δ⟩
    have hne_dIcc_r : (discretizedIcc 0 T δ).Nonempty :=
      ⟨0, zero_mem_discretizedIcc le_rfl hT δ⟩
    have hsup0_eq : piterbargSup B α d (Set.Icc (-T) T) ω =
        max (piterbargSup B α d (Set.Icc (-T) 0) ω) (piterbargSup B α d (Set.Icc 0 T) ω) := by
      rw [hunion0]
      exact piterbargSup_union B α d hne_Icc_l hne_Icc_r
        (hbdd_exp.mono (image_mono (subset_univ _)))
    have hsupδ_eq : piterbargSup B α d (discretizedIcc (-T) T δ) ω =
        max (piterbargSup B α d (discretizedIcc (-T) 0 δ) ω)
          (piterbargSup B α d (discretizedIcc 0 T δ) ω) := by
      rw [hunionδ]
      exact piterbargSup_union B α d hne_dIcc_l hne_dIcc_r
        (hbdd_exp.mono (image_mono (subset_univ _)))
    have hrefl_Icc : piterbargSup B α d (Set.Icc (-T) 0) ω =
        piterbargSup (fun u ↦ B (-u)) α d (Set.Icc 0 T) ω := by
      rw [piterbargSup_def, piterbargSup_def]; congr 1; ext y; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          by simp [piterbargDriftProcess_apply]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
          by simp [piterbargDriftProcess_apply]⟩
    have hrefl_dIcc : piterbargSup B α d (discretizedIcc (-T) 0 δ) ω =
        piterbargSup (fun u ↦ B (-u)) α d (discretizedIcc 0 T δ) ω := by
      rw [piterbargSup_def, piterbargSup_def]; congr 1; ext y; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨-t, ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩,
          neg_mem_piterbargGrid_iff.mpr ht.2⟩, by simp [piterbargDriftProcess_apply]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨-u, ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩,
          neg_mem_piterbargGrid_iff.mpr hu.2⟩, by simp [piterbargDriftProcess_apply]⟩
    have hle_neg : piterbargSup (fun u ↦ B (-u)) α d (discretizedIcc 0 T δ) ω ≤
        piterbargSup (fun u ↦ B (-u)) α d (Set.Icc 0 T) ω := by
      rw [← hrefl_dIcc, ← hrefl_Icc]
      exact piterbargSup_mono B α d inter_subset_left
        ⟨0, zero_mem_discretizedIcc (neg_nonpos.mpr hT) le_rfl δ⟩
        (hbdd_exp.mono (image_mono (subset_univ _)))
    have hle_pos : piterbargSup B α d (discretizedIcc 0 T δ) ω ≤
        piterbargSup B α d (Set.Icc 0 T) ω :=
      piterbargSup_mono B α d inter_subset_left ⟨0, zero_mem_discretizedIcc le_rfl hT δ⟩
        (hbdd_exp.mono (image_mono (subset_univ _)))
    rw [hsup0_eq, hsupδ_eq, hrefl_Icc, hrefl_dIcc, sub_le_iff_le_add]
    set a := piterbargSup (fun u ↦ B (-u)) α d (Set.Icc 0 T) ω
    set b := piterbargSup B α d (Set.Icc 0 T) ω
    set c := piterbargSup (fun u ↦ B (-u)) α d (discretizedIcc 0 T δ) ω
    set e := piterbargSup B α d (discretizedIcc 0 T δ) ω
    exact max_le (by linarith [le_max_left c e]) (by linarith [le_max_right c e])

/-- **Speed of convergence of discrete Piterbarg constants (Theorem 2.1, lines 204–212)**:
for `0 < α < 2`, `0 < d`, and `K ∈ {Set.Ici 0, Set.univ}`, there exist constants `C > 0` and
`δ₀ > 0` (`δ₀ < 1`, independent of `Ω, P, B, K, δ`) such that for any two-sided fractional
Brownian motion `B` with index `α` under `P` and every `0 < δ < δ₀`,
`piterbargConst B P α d K - discretePiterbargConst B P α δ d K ≤
C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ)`. -/
theorem exists_const_piterbargConst_sub_discrete_le {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    ∃ C > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ {K : Set ℝ}, K = Set.Ici 0 ∨ K = Set.univ →
        ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
          piterbargConst B P α d K - discretePiterbargConst B P α δ d K ≤
            C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_tr, hCtr_pos, T₀, hT₀_pos, htrunc⟩ :=
    exists_const_truncatedPiterbargConst_sub_le hα0 hα2 hd
  obtain ⟨C_mod, hCmod_pos, C_dr, hCdr_pos, hmod_Icc⟩ :=
    integral_piterbargSup_Icc_sub_discretizedIcc_le hα0 hα2 hd
  let L_min : ℝ := max 1 (max (T₀ ^ (α / 2)) ((2 / α) * (1 / C_tr) + 1))
  have hLmin_ge1 : 1 ≤ L_min := le_max_left _ _
  let δ₁ : ℝ := Real.exp (-L_min)
  have hδ₁_pos : 0 < δ₁ := Real.exp_pos _
  have hδ₁_lt1 : δ₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let δ₀ : ℝ := min δ₁ (1 / 16)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (by norm_num)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hhalf_lt : 0 < 1 - α / 2 := by linarith
  let C_sup : ℝ := 2 * C_mod * √(1 + 2 / α) + 2 * C_dr * (1 + 1 / (1 - α / 2)) + 1
  refine ⟨C_sup, by positivity, δ₀, hδ₀_pos, hδ₀_lt1, ?_⟩
  intro Ω _ P B hB K hK δ hδ0 hδ_lt
  have hδ_lt_δ₁ : δ < δ₁ := hδ_lt.trans_le (min_le_left _ _)
  have hδ_lt_16 : δ < 1 / 16 := hδ_lt.trans_le (min_le_right _ _)
  have hδ_lt1 : δ < 1 := hδ_lt.trans hδ₀_lt1
  let L : ℝ := -Real.log δ
  have hL_ge : L_min ≤ L := by
    have hlog : Real.log δ ≤ -L_min := (Real.log_lt_iff_lt_exp hδ0).mpr hδ_lt_δ₁ |>.le
    dsimp [L]; linarith
  have hL_ge1 : 1 ≤ L := hLmin_ge1.trans hL_ge
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  let T_δ : ℝ := L ^ (2 / α)
  have hT_ge1 : 1 ≤ T_δ := Real.one_le_rpow hL_ge1 (by positivity)
  have hT_pos : 0 < T_δ := zero_lt_one.trans_le hT_ge1
  have hT_ge_T₀ : T₀ ≤ T_δ := by
    have h1 : T₀ ^ (α / 2) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
    calc T₀ = (T₀ ^ (α / 2)) ^ (2 / α) := by
          rw [← Real.rpow_mul hT₀_pos.le, show α / 2 * (2 / α) = 1 by field_simp [hα0.ne'],
            Real.rpow_one]
      _ ≤ L ^ (2 / α) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hδ_lt_quarter : δ < T_δ / 4 := by linarith
  have h0K : (0 : ℝ) ∈ K := by
    rcases hK with rfl | rfl
    · exact le_rfl
    · exact mem_univ 0
  have htrunc_step : piterbargConst B P α d K - truncatedPiterbargConst B P α 0 d K T_δ ≤
      Real.exp (-C_tr * T_δ ^ α) := by
    rw [← discretePiterbargConst_zero]
    exact htrunc hB hK le_rfl hT_ge_T₀
  have hexp_trunc_le : Real.exp (-C_tr * T_δ ^ α) ≤ δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by
    have hT_pow : T_δ ^ α = L ^ (2 : ℝ) := by
      dsimp [T_δ]; rw [← Real.rpow_mul hL_pos.le, div_mul_cancel₀ _ hα0.ne']
    have hC_L : (α / 2) * L ≤ C_tr * T_δ ^ α := by
      rw [hT_pow, Real.rpow_two]
      have hL_bound : (2 / α) * (1 / C_tr) ≤ L :=
        by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge]
      have h1 : α / 2 ≤ 2 / α := by
        rw [div_le_div_iff₀ (by norm_num) hα0]; nlinarith
      have h2 : 2 / α ≤ C_tr * L := by
        have hm := mul_le_mul_of_nonneg_left hL_bound hCtr_pos.le
        have heq : C_tr * ((2 / α) * (1 / C_tr)) = 2 / α := by field_simp [hCtr_pos.ne']
        linarith
      nlinarith [hL_pos]
    have hexp_le_δ : Real.exp (-C_tr * T_δ ^ α) ≤ δ ^ (α / 2) := by
      rw [Real.rpow_def_of_pos hδ0, show Real.log δ * (α / 2) = -(α / 2) * L by dsimp [L]; ring]
      exact Real.exp_le_exp.mpr (by linarith)
    have h1_le_L : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    nlinarith [Real.rpow_pos_of_pos hδ0 (α / 2)]
  have hdisc_nonneg :
      truncatedPiterbargConst B P α δ d K T_δ ≤ discretePiterbargConst B P α δ d K := by
    have : IsProbabilityMeasure P := hB.isProbabilityMeasure
    have hsub : K ∩ discretizedIcc (-T_δ) T_δ δ ⊆ piterbargGrid δ ∩ K := fun t ⟨htK, htIcc⟩ ↦
      ⟨by rw [discretizedIcc_def (-T_δ) T_δ δ] at htIcc; exact htIcc.2, htK⟩
    have h0_tr : (0 : ℝ) ∈ K ∩ discretizedIcc (-T_δ) T_δ δ :=
      ⟨h0K, zero_mem_discretizedIcc (neg_nonpos.mpr hT_pos.le) hT_pos.le δ⟩
    have hint_tr : Integrable (fun ω ↦ piterbargSup B α d (K ∩ discretizedIcc (-T_δ) T_δ δ) ω) P :=
      integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, h0_tr⟩
        (aemeasurable_piterbargSup_inter_discretizedIcc α hδ0.ne' d K T_δ hB.aemeasurable)
    have hint_fl : Integrable (fun ω ↦ piterbargSup B α d (piterbargGrid δ ∩ K) ω) P :=
      integrable_piterbargSup_of_nonempty hB hα0 hα2 hd ⟨0, zero_mem_piterbargGrid δ, h0K⟩
        (aemeasurable_piterbargSup_piterbargGrid_inter α hδ0.ne' d K hB.aemeasurable)
    refine integral_mono_ae hint_tr hint_fl ?_
    filter_upwards [ae_bddAbove_piterbargDriftProcess_univ hB hα0 hα2 hd] with ω hbdd
    exact piterbargSup_mono B α d hsub ⟨0, h0_tr⟩
      (((bddAbove_image_exp_piterbargDriftProcess_iff B α d Set.univ ω).mpr hbdd).mono
        (image_mono (subset_univ _)))
  have hlog_ratio : √(|Real.log (δ / T_δ)|) ≤ √(1 + 2 / α) * L ^ (1 / 2 : ℝ) := by
    have hlog_T : Real.log T_δ = (2 / α) * Real.log L := Real.log_rpow hL_pos (2 / α)
    have hlog_L_le : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have hdiv_neg : Real.log (δ / T_δ) < 0 := by
      rw [Real.log_div hδ0.ne' hT_pos.ne', hlog_T]
      have : 0 ≤ (2 / α) * Real.log L := mul_nonneg (by positivity) (Real.log_nonneg hL_ge1)
      dsimp [L] at hL_pos; linarith
    have habs_le : |Real.log (δ / T_δ)| ≤ (1 + 2 / α) * L := by
      rw [abs_of_neg hdiv_neg, Real.log_div hδ0.ne' hT_pos.ne', hlog_T]
      have : -Real.log δ = L := rfl
      nlinarith [show 0 < 2 / α by positivity]
    calc √(|Real.log (δ / T_δ)|) ≤ √((1 + 2 / α) * L) := Real.sqrt_le_sqrt habs_le
      _ = √(1 + 2 / α) * √L := Real.sqrt_mul (by positivity) L
      _ = √(1 + 2 / α) * L ^ (1 / 2 : ℝ) := by congr 1; exact Real.sqrt_eq_rpow L
  have hdr_term : (if α ≤ 1 then δ ^ α else T_δ ^ (α - 1) * δ) ≤
      (1 + 1 / (1 - α / 2)) * δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by
    have h1_le_L : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    by_cases hα1 : α ≤ 1
    · simp only [hα1, ↓reduceIte]
      have hδa : δ ^ α ≤ δ ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hδ_lt1.le (by linarith)
      have h1 : 1 ≤ (1 + 1 / (1 - α / 2)) * L ^ (1 / 2 : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ 1 / (1 - α / 2) by positivity]
      calc δ ^ α ≤ δ ^ (α / 2) := hδa
        _ ≤ ((1 + 1 / (1 - α / 2)) * L ^ (1 / 2 : ℝ)) * δ ^ (α / 2) := by
            simpa using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδ0.le (α / 2))
        _ = (1 + 1 / (1 - α / 2)) * δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by ring
    · push Not at hα1
      simp only [not_le.mpr hα1, ↓reduceIte]
      have hpow_T : T_δ ^ (α - 1) = L ^ (2 * (α - 1) / α) := by
        dsimp [T_δ]; rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
      have hL_pow_le : L ^ (2 * (α - 1) / α) ≤ L := by
        calc L ^ (2 * (α - 1) / α) ≤ L ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hL_ge1
                ((div_le_one hα0).mpr (by linarith))
          _ = L := Real.rpow_one L
      let γ : ℝ := 1 - α / 2
      have hγ_pos : 0 < γ := by dsimp [γ]; linarith
      have hL_δγ : L * δ ^ γ ≤ 1 / γ := by
        have hexp_γ : γ * L ≤ δ ^ (-γ) := by
          rw [Real.rpow_def_of_pos hδ0, show Real.log δ * (-γ) = γ * L by dsimp [L]; ring]
          linarith [Real.add_one_le_exp (γ * L)]
        have hmul := mul_le_mul_of_nonneg_right hexp_γ (Real.rpow_nonneg hδ0.le γ)
        rw [← Real.rpow_add hδ0, neg_add_cancel, Real.rpow_zero] at hmul
        exact (le_div_iff₀' hγ_pos).mpr (by linarith)
      have hδ_split : δ = δ ^ γ * δ ^ (α / 2) := by
        rw [← Real.rpow_add hδ0]; dsimp [γ]; ring_nf; exact (Real.rpow_one δ).symm
      calc T_δ ^ (α - 1) * δ ≤ L * δ :=
            mul_le_mul_of_nonneg_right (hpow_T ▸ hL_pow_le) hδ0.le
        _ = L * (δ ^ γ * δ ^ (α / 2)) := congrArg (L * ·) hδ_split
        _ = (L * δ ^ γ) * δ ^ (α / 2) := by ring
        _ ≤ (1 / γ) * δ ^ (α / 2) :=
            mul_le_mul_of_nonneg_right hL_δγ (Real.rpow_nonneg hδ0.le _)
        _ ≤ (1 + 1 / γ) * δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by
            have h1 : 1 / γ ≤ (1 + 1 / γ) * L ^ (1 / 2 : ℝ) := by
              nlinarith [show 0 < 1 / γ by positivity]
            calc (1 / γ) * δ ^ (α / 2)
                ≤ ((1 + 1 / γ) * L ^ (1 / 2 : ℝ)) * δ ^ (α / 2) :=
                  mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδ0.le _)
              _ = (1 + 1 / γ) * δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by ring
  have hmid_step :
      truncatedPiterbargConst B P α 0 d K T_δ - truncatedPiterbargConst B P α δ d K T_δ ≤
      (2 * C_mod * √(1 + 2 / α) + 2 * C_dr * (1 + 1 / (1 - α / 2))) *
        δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by
    have h2 := (truncatedPiterbargConst_zero_sub_le_two_mul hB hα0 hα2 hd hT_pos.le hδ0 hK).trans
      (add_le_add (hmod_Icc hB hT_ge1 hδ0 hδ_lt_quarter)
        (hmod_Icc hB.isTwoSidedFBM_neg hT_ge1 hδ0 hδ_lt_quarter))
    have hsum : 2 * (C_mod * δ ^ (α / 2) * √(|Real.log (δ / T_δ)|) +
          C_dr * (if α ≤ 1 then δ ^ α else T_δ ^ (α - 1) * δ)) ≤
        (2 * C_mod * √(1 + 2 / α) + 2 * C_dr * (1 + 1 / (1 - α / 2))) *
          δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hlog_ratio
        (mul_nonneg hCmod_pos.le (Real.rpow_nonneg hδ0.le (α / 2)))
      have hm2 := mul_le_mul_of_nonneg_left hdr_term hCdr_pos.le
      nlinarith
    linarith
  calc piterbargConst B P α d K - discretePiterbargConst B P α δ d K
      ≤ (piterbargConst B P α d K - truncatedPiterbargConst B P α 0 d K T_δ) +
          (truncatedPiterbargConst B P α 0 d K T_δ - truncatedPiterbargConst B P α δ d K T_δ) := by
        linarith [hdisc_nonneg]
    _ ≤ δ ^ (α / 2) * L ^ (1 / 2 : ℝ) +
          (2 * C_mod * √(1 + 2 / α) + 2 * C_dr * (1 + 1 / (1 - α / 2))) *
            δ ^ (α / 2) * L ^ (1 / 2 : ℝ) :=
        add_le_add (htrunc_step.trans hexp_trunc_le) hmid_step
    _ = C_sup * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) := by
        dsimp [C_sup, L]; ring

/-- **Monte Carlo simulation truncation error bound (Section 2, lines 242–255)**: for `0 < α < 2`,
`0 < d`, and `K ∈ {Set.Ici 0, Set.univ}`, there exist constants `C > 0` and `δ₀ > 0` (`δ₀ < 1`,
independent of `Ω, P, B, K, δ`) such that setting `S_δ = (-Real.log δ) ^ (2 / α)` for every
`0 < δ < δ₀`,
`piterbargConst B P α d K - truncatedPiterbargConst B P α δ d K ((-Real.log δ) ^ (2 / α)) ≤
C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ)`. -/
theorem exists_const_piterbargConst_sub_truncated_le {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hd : 0 < d) :
    ∃ C > 0, ∃ δ₀ > 0, δ₀ < 1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ},
        IsTwoSidedFBM (α / 2) B P →
        ∀ {K : Set ℝ}, K = Set.Ici 0 ∨ K = Set.univ →
        ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
          piterbargConst B P α d K -
            truncatedPiterbargConst B P α δ d K ((-Real.log δ) ^ (2 / α)) ≤
            C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hδ₁_lt1, hspeed⟩ :=
    exists_const_piterbargConst_sub_discrete_le hα0 hα2 hd
  obtain ⟨C_tr, hCtr_pos, T₀, hT₀_pos, htrunc⟩ :=
    exists_const_truncatedPiterbargConst_sub_le hα0 hα2 hd
  let L_min : ℝ := max 1 (max (T₀ ^ (α / 2)) ((2 / α) * (1 / C_tr) + 1))
  let δ₀ : ℝ := min δ₁ (Real.exp (-L_min))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (Real.exp_pos _)
  have hδ₀_lt1 : δ₀ < 1 := (min_le_left _ _).trans_lt hδ₁_lt1
  refine ⟨C₁ + 1, by positivity, δ₀, hδ₀_pos, hδ₀_lt1, ?_⟩
  intro Ω _ P B hB K hK δ hδ0 hδ_lt
  have hδ_lt1 : δ < 1 := hδ_lt.trans hδ₀_lt1
  let L : ℝ := -Real.log δ
  have hL_ge : L_min ≤ L := by
    have hlog : Real.log δ ≤ -L_min :=
      (Real.log_lt_iff_lt_exp hδ0).mpr (hδ_lt.trans_le (min_le_right _ _)) |>.le
    dsimp [L]; linarith
  have hL_ge1 : 1 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  let S_δ : ℝ := L ^ (2 / α)
  have hS_ge_T₀ : T₀ ≤ S_δ := by
    have h1 : T₀ ^ (α / 2) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
    calc T₀ = (T₀ ^ (α / 2)) ^ (2 / α) := by
          rw [← Real.rpow_mul hT₀_pos.le, show α / 2 * (2 / α) = 1 by field_simp [hα0.ne'],
            Real.rpow_one]
      _ ≤ L ^ (2 / α) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have htrunc_step :
      discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K S_δ ≤
        δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by
    have hS_pow : S_δ ^ α = L ^ (2 : ℝ) := by
      dsimp [S_δ]; rw [← Real.rpow_mul hL_pos.le, div_mul_cancel₀ _ hα0.ne']
    have hC_L : (α / 2) * L ≤ C_tr * S_δ ^ α := by
      rw [hS_pow, Real.rpow_two]
      have hL_bound : (2 / α) * (1 / C_tr) ≤ L :=
        by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge]
      have h1 : α / 2 ≤ 2 / α := by
        rw [div_le_div_iff₀ (by norm_num) hα0]; nlinarith
      have h2 : 2 / α ≤ C_tr * L := by
        have hm := mul_le_mul_of_nonneg_left hL_bound hCtr_pos.le
        have heq : C_tr * ((2 / α) * (1 / C_tr)) = 2 / α := by field_simp [hCtr_pos.ne']
        linarith
      nlinarith [hL_pos]
    have hexp_le_δ : Real.exp (-C_tr * S_δ ^ α) ≤ δ ^ (α / 2) := by
      rw [Real.rpow_def_of_pos hδ0, show Real.log δ * (α / 2) = -(α / 2) * L by dsimp [L]; ring]
      exact Real.exp_le_exp.mpr (by linarith)
    have h1_le_L : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    calc discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K S_δ
        ≤ Real.exp (-C_tr * S_δ ^ α) := htrunc hB hK hδ0.le hS_ge_T₀
      _ ≤ δ ^ (α / 2) := hexp_le_δ
      _ ≤ δ ^ (α / 2) * L ^ (1 / 2 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hδ0 (α / 2)]
  have h1 := hspeed hB hK hδ0 (hδ_lt.trans_le (min_le_left _ _))
  calc piterbargConst B P α d K - truncatedPiterbargConst B P α δ d K S_δ
      = (piterbargConst B P α d K - discretePiterbargConst B P α δ d K) +
          (discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K S_δ) := by
        ring
    _ ≤ C₁ * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) + δ ^ (α / 2) * L ^ (1 / 2 : ℝ) :=
        add_le_add h1 htrunc_step
    _ = (C₁ + 1) * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) := by
        dsimp [L]; ring

/-- **Concrete unconditional non-vacuity witness for Theorems 2.1, 2.2, and the Section 2 Monte
Carlo bound**: for every `0 < α < 2` and `0 < d`, there exist a probability measure `P` on `ℝ → ℝ`,
an everywhere-continuous two-sided fractional Brownian motion `B` (`IsTwoSidedFBM (α / 2) B P`), and
constants `C > 0`, `C_tr > 0`, `T₀ > 0`, `0 < δ₀ < 1` simultaneously witnessing `1 ≤ P_α^δ(d, K) ≤
P_α(d, K)`, Theorem 2.2, Theorem 2.1, and the Monte Carlo bound on `Set.Ici 0` and `Set.univ`. -/
theorem exists_piterbargConst_speed_witness {α d : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hd : 0 < d) :
    ∃ (P : Measure (ℝ → ℝ)) (B : ℝ → (ℝ → ℝ) → ℝ) (C C_tr T₀ δ₀ : ℝ),
      IsProbabilityMeasure P ∧ IsTwoSidedFBM (α / 2) B P ∧ (∀ ω, Continuous (B · ω)) ∧
      0 < C ∧ 0 < C_tr ∧ 0 < T₀ ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ K : Set ℝ, K = Set.Ici 0 ∨ K = Set.univ →
        1 ≤ piterbargConst B P α d K ∧
        (∀ δ T : ℝ, 0 ≤ δ → T₀ ≤ T →
          discretePiterbargConst B P α δ d K - truncatedPiterbargConst B P α δ d K T ≤
            Real.exp (-C_tr * T ^ α)) ∧
        (∀ δ : ℝ, 0 < δ → δ < δ₀ →
          piterbargConst B P α d K - discretePiterbargConst B P α δ d K ≤
            C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) ∧
          piterbargConst B P α d K -
            truncatedPiterbargConst B P α δ d K ((-Real.log δ) ^ (2 / α)) ≤
            C * δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨B, hB, hcont⟩ :=
    exists_continuous_isTwoSidedFBM (H := α / 2) (half_pos hα0) (by linarith)
  obtain ⟨C_tr, hCtr, T₀, hT₀, htrunc⟩ :=
    exists_const_truncatedPiterbargConst_sub_le hα0 hα2 hd
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hδ₁_1, hsp⟩ :=
    exists_const_piterbargConst_sub_discrete_le hα0 hα2 hd
  obtain ⟨C₂, hC₂, δ₂, hδ₂, hδ₂_1, hmc⟩ :=
    exists_const_piterbargConst_sub_truncated_le hα0 hα2 hd
  refine ⟨_, B, max C₁ C₂, C_tr, T₀, min δ₁ δ₂, hB.isProbabilityMeasure, hB, hcont,
    lt_of_lt_of_le hC₁ (le_max_left _ _), hCtr, hT₀, lt_min hδ₁ hδ₂,
    (min_le_left _ _).trans_lt hδ₁_1, fun K hK ↦ ⟨one_le_piterbargConst hB hα0 hα2 hd hK,
      fun δ T hδ hT ↦ htrunc hB hK hδ hT, fun δ hδ0 hδ ↦ ⟨?_, ?_⟩⟩⟩
  · refine (hsp hB hK hδ0 (hδ.trans_le (min_le_left _ _))).trans ?_
    have hfac : 0 ≤ δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hδ0.le _)
        (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ0.le
          (hδ.trans ((min_le_left _ _).trans_lt hδ₁_1)).le)) _)
    nlinarith [le_max_left C₁ C₂]
  · refine (hmc hB hK hδ0 (hδ.trans_le (min_le_right _ _))).trans ?_
    have hfac : 0 ≤ δ ^ (α / 2) * (-Real.log δ) ^ (1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hδ0.le _)
        (Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hδ0.le
          (hδ.trans ((min_le_left _ _).trans_lt hδ₁_1)).le)) _)
    nlinarith [le_max_right C₁ C₂]

end Theorem21

end Papers.arxiv_2209_13972
