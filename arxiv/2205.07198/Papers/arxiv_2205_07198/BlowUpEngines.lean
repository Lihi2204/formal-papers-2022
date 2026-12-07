module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.ClassicalEquivalence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Blow-Up Engines for One-Dimensional Nonlinear Wave Inequalities

Provides the three finite-time blow-up engines used in Section 8 of `arXiv:2205.07198v4` under
standard Lean axioms:

1. `ode_riccati_blowup`: Riccati comparison blow-up for continuous functions satisfying
   `\varphi(t) \ge 2 c_0 + A \int_{t_0}^t |\varphi(s)|^p \, ds` on `[t_0, T]` (`p > 1`).
2. `duhamelOp_ge_quarter_char_integral` and its corollaries `duhamelOp_ge_quarter_rect` and
   `duhamelOp_ge_quarter_triangle`: characteristic coordinate change `(y, s) = ((\alpha-\beta)/2,
   (\alpha+\beta)/2)` with Jacobian determinant `1/2`, relating the Duhamel operator `duhamelOp`
   to iterated integrals in characteristic variables `(\alpha, \beta)` (where restricting `\alpha`
   to `[\beta, t + x]` keeps `y \ge 0` inside `D_+`, repairing `MST_arXiv3.tex:2438, 2463`).
3. `cone_iteration_blowup`: unified forward-cone iteration engine on `D_+ = {(x, t) : x \ge 0,
   t - x \ge R}` covering both `(a_1, b_1) = (0, 0)` and `(a_1, b_1) = (1, 0)`.

## Main declarations

- `Papers.arxiv_2205_07198.toYS`: inverse characteristic map `(\alpha, \beta) \mapsto
  ((\alpha - \beta)/2, (\alpha + \beta)/2)`.
- `Papers.arxiv_2205_07198.ode_riccati_blowup`: ODE comparison blow-up along characteristic
  lines.
- `Papers.arxiv_2205_07198.duhamelOp_ge_quarter_char_integral`, `duhamelOp_ge_quarter_rect`,
  `duhamelOp_ge_quarter_triangle`: characteristic lower bounds for `duhamelOp`.
- `Papers.arxiv_2205_07198.cone_iteration_blowup`: unified polynomial-growth iteration blow-up
  on `D_+`.

## Source correspondence

- Section 8 (lines 2243–2555) in `MST_arXiv3.tex`
  (`arXiv:2205.07198v4`).

## Formalization Notes

None (note: restricting `\alpha` to `[\beta, t + x]` in `duhamelOp_ge_quarter_triangle` and
`cone_iteration_blowup` keeps `y = (\alpha - \beta)/2 \ge 0` inside `D_+` when applying the
inductive estimate, repairing the integration domain slip at `MST_arXiv3.tex:2438, 2463` and
changing `C_7 = (q - 1)^2 / 4` to `(q - 1)^2 / 8`).
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Engine 1: Riccati Integral Comparison Blow-Up -/

/-- Riccati integral comparison blow-up: if `\varphi` is continuous on `[t_0, T]` and satisfies
`\varphi(t) \ge 2 c_0 + A \int_{t_0}^t |\varphi(s)|^p \, ds` for `p > 1`, `A > 0`, `c_0 > 0`,
then `T < t_0 + ((p - 1) A c_0^{p - 1})^{-1}`. -/
theorem ode_riccati_blowup {p A t₀ c₀ T : ℝ} {φ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 < A) (hc₀ : 0 < c₀) (ht₀T : t₀ ≤ T)
    (hφ_cont : ContinuousOn φ (Icc t₀ T))
    (hφ_ineq : ∀ t ∈ Icc t₀ T, 2 * c₀ + A * ∫ s in t₀..t, |φ s| ^ p ≤ φ t) :
    T < t₀ + ((p - 1) * A * c₀ ^ (p - 1))⁻¹ := by
  by_contra hnot; push Not at hnot
  set T_blow : ℝ := t₀ + ((p - 1) * A * c₀ ^ (p - 1))⁻¹
  have hp1 : 0 < p - 1 := by linarith
  have hT_gt : t₀ < T_blow := by
    dsimp only [T_blow]
    linarith [inv_pos.mpr (by positivity : 0 < (p - 1) * A * c₀ ^ (p - 1))]
  set D : ℝ → ℝ := fun t ↦ c₀ ^ (-(p - 1)) - (p - 1) * A * (t - t₀)
  have hD_eq : ∀ t, D t = (p - 1) * A * (T_blow - t) := fun t ↦ by
    dsimp only [D, T_blow]; rw [Real.rpow_neg (le_of_lt hc₀)]
    have hne : (p - 1) * A ≠ 0 := by positivity
    field_simp [hne]; ring
  have hD_pos : ∀ t, t < T_blow → 0 < D t := fun t ht ↦ by
    rw [hD_eq]; exact mul_pos (mul_pos hp1 hA) (sub_pos.mpr ht)
  set z : ℝ → ℝ := fun t ↦ (D t) ^ (-(1 / (p - 1)))
  have hz_t₀ : z t₀ = c₀ := by
    dsimp only [z, D]; simp only [sub_self, mul_zero, sub_zero]
    rw [← Real.rpow_mul (le_of_lt hc₀),
      show (-(p - 1)) * (-(1 / (p - 1))) = 1 by field_simp [ne_of_gt hp1], Real.rpow_one]
  have hz_pos : ∀ t, t < T_blow → 0 < z t := fun t ht ↦ Real.rpow_pos_of_pos (hD_pos t ht) _
  have hz_deriv : ∀ t, t < T_blow → HasDerivAt z (A * |z t| ^ p) t := fun t ht ↦ by
    have hDt := hD_pos t ht
    have hD_deriv : HasDerivAt D (-(p - 1) * A) t := by
      have h1 : HasDerivAt (fun s ↦ c₀ ^ (-(p - 1)) - (p - 1) * A * (s - t₀))
          (0 - (p - 1) * A * 1) t :=
        (hasDerivAt_const t _).sub (((hasDerivAt_id t).sub_const t₀).const_mul ((p - 1) * A))
      exact h1.congr_deriv (by ring)
    refine (hD_deriv.rpow_const (p := -(1 / (p - 1))) (Or.inl (ne_of_gt hDt))).congr_deriv ?_
    rw [show -(1 / (p - 1)) - 1 = (-(1 / (p - 1))) * p by field_simp [ne_of_gt hp1]; ring,
      Real.rpow_mul (le_of_lt hDt)]
    change -(p - 1) * A * -(1 / (p - 1)) * (z t) ^ p = A * |z t| ^ p
    rw [abs_of_pos (hz_pos t ht)]; field_simp [ne_of_gt hp1]
  have hz_cont : ContinuousOn z (Iio T_blow) :=
    fun t ht ↦ ((hz_deriv t ht).continuousAt).continuousWithinAt
  have hz_int : ∀ t ∈ Ico t₀ T_blow, z t = c₀ + A * ∫ s in t₀..t, |z s| ^ p := fun t ht ↦ by
    have hsub : Icc t₀ t ⊆ Iio T_blow := fun s hs ↦ lt_of_le_of_lt hs.2 ht.2
    have hcp : ContinuousOn (fun s ↦ A * |z s| ^ p) (Icc t₀ t) :=
      continuousOn_const.mul ((hz_cont.mono hsub).abs.rpow_const fun _ _ ↦ Or.inr (by linarith))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hz_cont.mono hsub)
      (fun s hs ↦ hz_deriv s (lt_of_lt_of_le hs.2 (le_of_lt ht.2)))
      (hcp.intervalIntegrable_of_Icc ht.1)
    rw [intervalIntegral.integral_const_mul, hz_t₀] at hint; linarith
  have hz_lt_φ : ∀ t ∈ Ico t₀ T_blow, z t < φ t := fun t ht ↦ by
    by_contra hle; push Not at hle
    set S₁ : Set ℝ := {s ∈ Icc t₀ t | φ s ≤ z s}
    have hsub_T : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right (le_trans (le_of_lt ht.2) hnot)
    have hsub_z : Icc t₀ t ⊆ Iio T_blow := fun s hs ↦ lt_of_le_of_lt hs.2 ht.2
    have hS₁_closed : IsClosed S₁ := by
      rw [show S₁ = Icc t₀ t ∩ (fun s ↦ φ s - z s) ⁻¹' Iic 0 by ext s; simp [S₁]]
      exact ((hφ_cont.mono hsub_T).sub (hz_cont.mono hsub_z)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hS₁_bdd : BddBelow S₁ := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    set t_star : ℝ := sInf S₁
    have ht_mem : t_star ∈ S₁ := hS₁_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hle⟩ hS₁_bdd
    have ht_gt : t₀ < t_star := by
      rcases eq_or_lt_of_le ht_mem.1.1 with heq | hlt
      · have h0 := hφ_ineq t₀ ⟨le_rfl, ht₀T⟩
        rw [intervalIntegral.integral_same, mul_zero, add_zero] at h0
        have hle0 := ht_mem.2; rw [← heq, hz_t₀] at hle0; linarith
      · exact hlt
    have ht_lt_blow : t_star < T_blow := lt_of_le_of_lt ht_mem.1.2 ht.2
    have hz_lt_on : ∀ s ∈ Ico t₀ t_star, z s < φ s := fun s hs ↦ by
      by_contra hs_le; push Not at hs_le
      exact not_le_of_gt hs.2
        (csInf_le hS₁_bdd ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht_mem.1.2⟩, hs_le⟩)
    have hsub_t : Icc t₀ t_star ⊆ Icc t₀ T :=
      Icc_subset_Icc_right (le_trans (le_of_lt ht_lt_blow) hnot)
    have hsub_zt : Icc t₀ t_star ⊆ Iio T_blow := fun s hs ↦ lt_of_le_of_lt hs.2 ht_lt_blow
    have hz_le_at : z t_star ≤ φ t_star := by
      let seq : ℕ → ℝ := fun n ↦ t_star - (t_star - t₀) / 2 * (1 / ((n : ℝ) + 1))
      have hseq_mem : ∀ n : ℕ, seq n ∈ Ico t₀ t_star := fun n ↦ by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have : 0 < (t_star - t₀) / 2 * (1 / ((n : ℝ) + 1)) := by positivity
        have : (t_star - t₀) / 2 * (1 / ((n : ℝ) + 1)) ≤ (t_star - t₀) / 2 := by nlinarith
        exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩
      have hseq_tend : Filter.Tendsto seq Filter.atTop (nhdsWithin t_star (Icc t₀ t_star)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦ Ico_subset_Icc_self (hseq_mem n)⟩
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [seq] using tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
      exact le_of_tendsto_of_tendsto
        ((hz_cont.mono hsub_zt t_star ⟨le_of_lt ht_gt, le_rfl⟩).tendsto.comp hseq_tend)
        ((hφ_cont.mono hsub_t t_star ⟨le_of_lt ht_gt, le_rfl⟩).tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall fun n ↦ le_of_lt (hz_lt_on (seq n) (hseq_mem n)))
    have hpow_le : ∀ s ∈ Icc t₀ t_star, |z s| ^ p ≤ |φ s| ^ p := fun s hs ↦ by
      have hzs := hz_pos s (lt_of_le_of_lt hs.2 ht_lt_blow)
      have hle_s : z s ≤ φ s :=
        hs.2.eq_or_lt.elim (fun heq ↦ heq ▸ hz_le_at) fun hlt ↦ le_of_lt (hz_lt_on s ⟨hs.1, hlt⟩)
      rw [abs_of_pos hzs, abs_of_pos (lt_of_lt_of_le hzs hle_s)]
      exact Real.rpow_le_rpow (le_of_lt hzs) hle_s (by linarith)
    have hi_z : IntervalIntegrable (fun s ↦ |z s| ^ p) volume t₀ t_star :=
      ((hz_cont.mono hsub_zt).abs.rpow_const
        fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable_of_Icc (le_of_lt ht_gt)
    have hi_φ : IntervalIntegrable (fun s ↦ |φ s| ^ p) volume t₀ t_star :=
      ((hφ_cont.mono hsub_t).abs.rpow_const
        fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable_of_Icc (le_of_lt ht_gt)
    have hint_le := intervalIntegral.integral_mono_on (le_of_lt ht_gt) hi_z hi_φ hpow_le
    have hz_eq := hz_int t_star ⟨le_of_lt ht_gt, ht_lt_blow⟩
    have hφ_ge := hφ_ineq t_star (hsub_t ⟨le_of_lt ht_gt, le_rfl⟩)
    exact not_lt_of_ge ht_mem.2 (by nlinarith)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨le_rfl, ht₀T⟩⟩ hφ_cont
  set K : ℝ := max (φ t_max) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ : ℝ := min ((T_blow - t₀) / 2) (K ^ (-(p - 1)) / (2 * (p - 1) * A))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  set t₁ : ℝ := T_blow - δ
  have ht₁_mem : t₁ ∈ Ico t₀ T_blow :=
    ⟨by linarith [min_le_left ((T_blow - t₀) / 2) (K ^ (-(p - 1)) / (2 * (p - 1) * A))],
      by linarith⟩
  have hD₁_pos : 0 < D t₁ := hD_pos t₁ ht₁_mem.2
  have hD₁_lt : D t₁ < K ^ (-(p - 1)) := by
    rw [hD_eq, show T_blow - t₁ = δ by dsimp only [t₁]; ring]
    have hδ2 : δ ≤ K ^ (-(p - 1)) / (2 * (p - 1) * A) := min_le_right _ _
    have hmul : (p - 1) * A * δ ≤ K ^ (-(p - 1)) / 2 := by
      calc (p - 1) * A * δ ≤ (p - 1) * A * (K ^ (-(p - 1)) / (2 * (p - 1) * A)) :=
            mul_le_mul_of_nonneg_left hδ2 (by positivity)
        _ = K ^ (-(p - 1)) / 2 := by field_simp [show (p - 1) * A ≠ 0 by positivity]
    linarith [Real.rpow_pos_of_pos hK_pos (-(p - 1))]
  have hK_lt_z : K < z t₁ := by
    have hinv : (K ^ (-(p - 1))) ^ (-(1 / (p - 1))) < z t₁ := by
      dsimp only [z]
      rw [Real.rpow_neg (Real.rpow_nonneg (le_of_lt hK_pos) _), Real.rpow_neg (le_of_lt hD₁_pos)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hD₁_pos _)
        (Real.rpow_lt_rpow (le_of_lt hD₁_pos) hD₁_lt (by positivity))
    rwa [← Real.rpow_mul (le_of_lt hK_pos),
      show (-(p - 1)) * (-(1 / (p - 1))) = 1 by field_simp [ne_of_gt hp1], Real.rpow_one] at hinv
  exact not_lt_of_ge (le_trans (ht_max ⟨ht₁_mem.1, le_trans (le_of_lt ht₁_mem.2) hnot⟩)
    (le_max_left _ _)) (lt_trans hK_lt_z (hz_lt_φ t₁ ht₁_mem))

/-! ### Engine 2: Characteristic Coordinate Change for `duhamelOp` -/

/-- Inverse characteristic coordinate map `(\alpha, \beta) \mapsto ((\alpha - \beta)/2,
(\alpha + \beta)/2)` sending characteristic coordinates `(\alpha, \beta) = (s + y, s - y)` back
to physical coordinates `(y, s)`. -/
noncomputable def toYS (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - p.2) / 2, (p.1 + p.2) / 2)

theorem toYS_def (p : ℝ × ℝ) : toYS p = ((p.1 - p.2) / 2, (p.1 + p.2) / 2) := by
  unfold toYS; rfl

@[simp]
theorem toYS_apply (p : ℝ × ℝ) : toYS p = ((p.1 - p.2) / 2, (p.1 + p.2) / 2) := by
  unfold toYS; rfl

private noncomputable def toYSCLM : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma toYSCLM_apply (p : ℝ × ℝ) : toYSCLM p = toYS p := by
  dsimp only [toYSCLM, toYS]; ext <;> simp <;> ring

private lemma toYSCLM_inj : Function.Injective toYSCLM := fun p q hpq ↦ by
  have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
  rw [toYSCLM_apply, toYSCLM_apply, toYS_apply, toYS_apply] at h1 h2
  ext <;> simp at h1 h2 ⊢ <;> linarith

private lemma toYSCLM_det : toYSCLM.det = (1 / 2 : ℝ) := by
  change LinearMap.det (toYSCLM : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = (1 / 2 : ℝ)
  rw [LinearMap.det_finTwoProd]
  change (toYSCLM (1, 0)).1 * (toYSCLM (0, 1)).2 -
      (toYSCLM (1, 0)).2 * (toYSCLM (0, 1)).1 = 1 / 2
  rw [toYSCLM_apply, toYSCLM_apply, toYS_apply, toYS_apply]; norm_num

private lemma duhamelCone_isClosed (x t : ℝ) :
    IsClosed {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ t ∧ x - t + q.2 ≤ q.1 ∧ q.1 ≤ x + t - q.2} :=
  (isClosed_le (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ)) continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      ((isClosed_le (by fun_prop : Continuous fun q : ℝ × ℝ ↦ x - t + q.2)
          continuous_fst).inter
        (isClosed_le continuous_fst (by fun_prop : Continuous fun q : ℝ × ℝ ↦ x + t - q.2))))

private lemma duhamelOp_eq_half_setIntegral {Φ : ℝ × ℝ → ℝ} {x t : ℝ} (ht : 0 ≤ t)
    (hΦ_cont : ContinuousOn Φ (Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t)) :
    duhamelOp Φ x t =
      (1 / 2 : ℝ) *
        ∫ q in {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ t ∧ x - t + q.2 ≤ q.1 ∧ q.1 ≤ x + t - q.2},
          Φ q := by
  let D : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ t ∧ x - t + q.2 ≤ q.1 ∧ q.1 ≤ x + t - q.2}
  let Rbox : Set (ℝ × ℝ) := Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t
  have hD_sub : D ⊆ Rbox := fun ⟨y, s⟩ ⟨hs0, hst, hy1, hy2⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨hs0, hst⟩⟩
  have hD_meas : MeasurableSet D := (duhamelCone_isClosed x t).measurableSet
  have hΦ_swap_int : IntegrableOn (fun p : ℝ × ℝ ↦ D.indicator Φ p.swap)
      (Icc (0 : ℝ) t ×ˢ Icc (x - t) (x + t)) := by
    have hsw : ContinuousOn Prod.swap (Icc (0 : ℝ) t ×ˢ Icc (x - t) (x + t)) :=
      continuous_swap.continuousOn
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ Φ p.swap)
        (Icc (0 : ℝ) t ×ˢ Icc (x - t) (x + t)) volume :=
      (hΦ_cont.comp hsw fun _ hp ↦ ⟨hp.2, hp.1⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    refine (h1.indicator (measurable_swap hD_meas)).congr_fun (fun p _ ↦ ?_)
      (measurableSet_Icc.prod measurableSet_Icc)
    by_cases hp : p ∈ Prod.swap ⁻¹' D <;> simp_all [Set.indicator_of_mem, Set.indicator_of_notMem]
  have h_eq1 : ∫ q in D, Φ q = ∫ q in Rbox, D.indicator Φ q := by
    rw [setIntegral_indicator hD_meas, inter_eq_right.mpr hD_sub]
  have h_eq2 : ∫ q in Rbox, D.indicator Φ q =
      ∫ s in Icc (0 : ℝ) t, ∫ y in Icc (x - t) (x + t), D.indicator Φ (y, s) := by
    dsimp only [Rbox]; rw [Measure.volume_eq_prod ℝ ℝ,
      ← setIntegral_prod_swap (Icc (x - t) (x + t)) (Icc (0 : ℝ) t) (D.indicator Φ)]
    exact setIntegral_prod (fun p : ℝ × ℝ ↦ D.indicator Φ p.swap) hΦ_swap_int
  have h_eq3 : (∫ s in Icc (0 : ℝ) t, ∫ y in Icc (x - t) (x + t), D.indicator Φ (y, s)) =
      ∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), Φ (y, s) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hind_y : ∀ y ∈ Icc (x - t) (x + t),
        D.indicator Φ (y, s) = (Icc (x - t + s) (x + t - s)).indicator (fun z ↦ Φ (z, s)) y := by
      intro y _
      by_cases hy : y ∈ Icc (x - t + s) (x + t - s)
      · have hyD : (y, s) ∈ D := ⟨hs.1, hs.2, hy.1, hy.2⟩; simp [hy, hyD]
      · have hyD : (y, s) ∉ D := fun h ↦ hy ⟨h.2.2.1, h.2.2.2⟩; simp [hy, hyD]
    rw [setIntegral_congr_fun measurableSet_Icc hind_y, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.1])),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hs.2])]
  rw [duhamelOp_apply, h_eq1, h_eq2, h_eq3]

/-- **Characteristic change of variables for `duhamelOp`**: for `t ≥ 0` and `Φ ≥ 0` continuous
on `[x - t, x + t] × [0, t]`, any measurable set `S ⊆ {(α, β) : 0 ≤ α + β, β ≤ t - x, α ≤ t + x}`
satisfies `∫ p in S, Φ (toYS p) ≤ 4 * duhamelOp Φ x t`. -/
theorem duhamelOp_ge_quarter_char_integral {Φ : ℝ × ℝ → ℝ} {x t : ℝ} {S : Set (ℝ × ℝ)}
    (ht : 0 ≤ t)
    (hΦ_cont : ContinuousOn Φ (Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t))
    (hΦ_nn : ∀ q ∈ Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t, 0 ≤ Φ q)
    (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {p : ℝ × ℝ | 0 ≤ p.1 + p.2 ∧ p.2 ≤ t - x ∧ p.1 ≤ t + x}) :
    ∫ p in S, Φ (toYS p) ≤ 4 * duhamelOp Φ x t := by
  let D : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ t ∧ x - t + q.2 ≤ q.1 ∧ q.1 ≤ x + t - q.2}
  have hD_sub : D ⊆ Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t := fun ⟨y, s⟩ ⟨hs0, hst, hy1, hy2⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨hs0, hst⟩⟩
  have hD_meas : MeasurableSet D := (duhamelCone_isClosed x t).measurableSet
  have hD_int : IntegrableOn Φ D :=
    (hΦ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hD_sub
  have himg_sub : toYSCLM '' S ⊆ D := by
    rintro _ ⟨⟨α, β⟩, hpS, rfl⟩; obtain ⟨h0, hβ, hα⟩ := hS_sub hpS
    rw [toYSCLM_apply, toYS_apply]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hmono : ∫ q in toYSCLM '' S, Φ q ≤ ∫ q in D, Φ q :=
    setIntegral_mono_set hD_int (ae_restrict_of_forall_mem hD_meas fun q hq ↦ hΦ_nn q (hD_sub hq))
      himg_sub.eventuallySubset
  have hjac : ∫ q in toYSCLM '' S, Φ q = ∫ p in S, |toYSCLM.det| • Φ (toYSCLM p) := by
    rw [← Module.Basis.addHaar_finTwoProd]
    exact MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (Module.Basis.finTwoProd ℝ).addHaar hS_meas
      (fun p _ ↦ toYSCLM.hasFDerivAt.hasFDerivWithinAt) toYSCLM_inj.injOn Φ
  have hjac_simpl : ∫ q in toYSCLM '' S, Φ q = (1 / 2 : ℝ) * ∫ p in S, Φ (toYS p) := by
    rw [hjac, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun hS_meas fun p _ ↦ ?_
    rw [toYSCLM_det, abs_of_pos (by positivity), smul_eq_mul, toYSCLM_apply]
  rw [hjac_simpl] at hmono; rw [duhamelOp_eq_half_setIntegral ht hΦ_cont]; linarith

private lemma continuousOn_comp_toYS_swap {Φ : ℝ × ℝ → ℝ} {x t a₁ b₁ a₂ b₂ : ℝ}
    (hΦ_cont : ContinuousOn Φ (Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t))
    (h1 : x - t ≤ (a₂ - b₁) / 2) (h2 : (b₂ - a₁) / 2 ≤ x + t)
    (h3 : 0 ≤ (a₂ + a₁) / 2) (h4 : (b₂ + b₁) / 2 ≤ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Φ (toYS p.swap)) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ toYS p.swap) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    (toYSCLM.continuous.comp continuous_swap).continuousOn.congr fun p _ ↦
      (toYSCLM_apply p.swap).symm
  refine hΦ_cont.comp hmap fun ⟨β, α⟩ ⟨hβ, hα⟩ ↦ ?_
  simp only [Prod.swap, toYS_apply, mem_prod, mem_Icc]
  exact ⟨⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩,
    ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩⟩

/-- Rectangular characteristic lower bound for `duhamelOp` on `D_+` (`0 ≤ x`, `R ≤ t - x`):
for `-R ≤ a₀ ≤ b₀ ≤ R`,
`(1/4) ∫_{a₀}^{b₀} ∫_R^{t+x} Φ((α-β)/2, (α+β)/2) dα dβ ≤ duhamelOp Φ x t`. -/
theorem duhamelOp_ge_quarter_rect {Φ : ℝ × ℝ → ℝ} {R x t a₀ b₀ : ℝ}
    (hx : 0 ≤ x) (hRx : R ≤ t - x) (hab : a₀ ≤ b₀) (ha₀ : -R ≤ a₀) (hb₀ : b₀ ≤ R)
    (hΦ_cont : ContinuousOn Φ (Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t))
    (hΦ_nn : ∀ q ∈ Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t, 0 ≤ Φ q) :
    (1 / 4 : ℝ) *
        ∫ β in a₀..b₀, ∫ α in R..(t + x), Φ ((α - β) / 2, (α + β) / 2) ≤
      duhamelOp Φ x t := by
  have hR : 0 ≤ R := by linarith
  let S : Set (ℝ × ℝ) := Ioc R (t + x) ×ˢ Ioc a₀ b₀
  have h_swap_int : IntegrableOn (fun p : ℝ × ℝ ↦ Φ (toYS p.swap))
      (Ioc a₀ b₀ ×ˢ Ioc R (t + x)) :=
    ((continuousOn_comp_toYS_swap hΦ_cont (by linarith) (by linarith) (by linarith)
      (by linarith)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h_set_eq : ∫ p in S, Φ (toYS p) =
      ∫ β in a₀..b₀, ∫ α in R..(t + x), Φ ((α - β) / 2, (α + β) / 2) := by
    dsimp only [S]; rw [Measure.volume_eq_prod ℝ ℝ,
      ← setIntegral_prod_swap (Ioc R (t + x)) (Ioc a₀ b₀) (fun p ↦ Φ (toYS p)),
      setIntegral_prod (fun p : ℝ × ℝ ↦ Φ (toYS p.swap)) h_swap_int,
      ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    rw [← intervalIntegral.integral_of_le (by linarith : R ≤ t + x)]; simp [toYS_apply]
  have h_char := duhamelOp_ge_quarter_char_integral (S := S) (by linarith) hΦ_cont hΦ_nn
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (fun ⟨_, _⟩ ⟨hα, hβ⟩ ↦ ⟨by linarith [hα.1, hβ.1], by linarith [hβ.2], hα.2⟩)
  rw [h_set_eq] at h_char; linarith

/-- Triangular characteristic lower bound for `duhamelOp` on `D_+` (`0 ≤ R`, `0 ≤ x`,
`R ≤ t - x`), restricting `α` to `[β, t + x]` so `(α - β)/2 ≥ 0` stays inside `D_+`. -/
theorem duhamelOp_ge_quarter_triangle {Φ : ℝ × ℝ → ℝ} {R x t : ℝ}
    (hR : 0 ≤ R) (hx : 0 ≤ x) (hRx : R ≤ t - x)
    (hΦ_cont : ContinuousOn Φ (Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t))
    (hΦ_nn : ∀ q ∈ Icc (x - t) (x + t) ×ˢ Icc (0 : ℝ) t, 0 ≤ Φ q) :
    (1 / 4 : ℝ) *
        ∫ β in R..(t - x), ∫ α in β..(t + x), Φ ((α - β) / 2, (α + β) / 2) ≤
      duhamelOp Φ x t := by
  let Bbox : Set (ℝ × ℝ) := Ioc R (t + x) ×ˢ Ioc R (t - x)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioc R (t - x) ∧ p.1 ∈ Ioc p.2 (t + x)}
  have hS_meas : MeasurableSet S := (measurable_snd measurableSet_Ioc).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter (measurable_fst measurableSet_Iic))
  have h_swap_int : IntegrableOn (fun p : ℝ × ℝ ↦ (S.indicator (fun q ↦ Φ (toYS q))) p.swap)
      (Ioc R (t - x) ×ˢ Ioc R (t + x)) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ Φ (toYS p.swap)) (Ioc R (t - x) ×ˢ Ioc R (t + x)) :=
      ((continuousOn_comp_toYS_swap hΦ_cont (by linarith) (by linarith) (by linarith)
        (by linarith)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine (h1.indicator (measurable_swap hS_meas)).congr_fun (fun p _ ↦ ?_)
      (measurableSet_Ioc.prod measurableSet_Ioc)
    by_cases hp : p ∈ Prod.swap ⁻¹' S <;> simp_all [Set.indicator_of_mem, Set.indicator_of_notMem]
  have h_inter : S ∩ Bbox = S :=
    inter_eq_left.mpr fun p hp ↦ ⟨⟨lt_trans hp.1.1 hp.2.1, hp.2.2⟩, hp.1⟩
  have h_set_eq : ∫ p in S, Φ (toYS p) =
      ∫ β in R..(t - x), ∫ α in β..(t + x), Φ ((α - β) / 2, (α + β) / 2) := by
    rw [← h_inter, inter_comm S Bbox, ← setIntegral_indicator hS_meas]
    dsimp only [Bbox]; rw [Measure.volume_eq_prod ℝ ℝ,
      ← setIntegral_prod_swap (Ioc R (t + x)) (Ioc R (t - x)) (S.indicator fun q ↦ Φ (toYS q)),
      setIntegral_prod (fun p : ℝ × ℝ ↦ (S.indicator fun q ↦ Φ (toYS q)) p.swap) h_swap_int]
    conv_rhs => rw [intervalIntegral.integral_of_le hRx]
    refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc R (t - x))) fun β hβ ↦ ?_
    have hind : ∀ α ∈ Ioc R (t + x), S.indicator (fun q ↦ Φ (toYS q)) (α, β) =
        (Ioc β (t + x)).indicator (fun a ↦ Φ (toYS (a, β))) α := fun α _ ↦ by
      by_cases hmem : α ∈ Ioc β (t + x)
      · have hSmem : (α, β) ∈ S := ⟨hβ, hmem⟩; simp [hmem, hSmem]
      · have hSnot : (α, β) ∉ S := fun h ↦ hmem h.2; simp [hmem, hSnot]
    dsimp only [Prod.swap]
    rw [setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc R (t + x))) hind,
      setIntegral_indicator (measurableSet_Ioc : MeasurableSet (Ioc β (t + x))),
      inter_eq_right.mpr (Ioc_subset_Ioc_left (le_of_lt hβ.1)),
      ← intervalIntegral.integral_of_le (by linarith [hβ.2] : β ≤ t + x)]
    simp [toYS_apply]
  have h_char := duhamelOp_ge_quarter_char_integral (S := S) (by linarith) hΦ_cont hΦ_nn hS_meas
    (fun ⟨_, _⟩ ⟨hβ, hα⟩ ↦ ⟨by linarith [hβ.1, hα.1], hβ.2, hα.2⟩)
  rw [h_set_eq] at h_char; linarith

/-! ### Engine 3: Unified `D_+`-Iteration Blow-Up -/

private noncomputable def iterExp (q x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => q * iterExp q x₀ n + 1

private lemma iterExp_eq {q : ℝ} (hq : 1 < q) (x₀ : ℝ) (n : ℕ) :
    iterExp q x₀ n = (q ^ n - 1) / (q - 1) + x₀ * q ^ n := by
  induction n with
  | zero => simp [iterExp]
  | succ n ih =>
    dsimp only [iterExp]; rw [ih]; field_simp [show q - 1 ≠ 0 by linarith]; ring

private lemma iterExp_nonneg {q x₀ : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x₀) (n : ℕ) :
    0 ≤ iterExp q x₀ n := by
  induction n with
  | zero => exact hx
  | succ n ih => exact add_nonneg (mul_nonneg hq ih) zero_le_one

private lemma iterExp_mono {q x₀ y₀ : ℝ} (hq : 0 ≤ q) (hxy : x₀ ≤ y₀) (n : ℕ) :
    iterExp q x₀ n ≤ iterExp q y₀ n := by
  induction n with
  | zero => exact hxy
  | succ n ih => exact add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl

private lemma iterExp_le {q x₀ : ℝ} (hq : 1 < q) (hx : x₀ ≤ 1) (n : ℕ) :
    iterExp q x₀ n ≤ q ^ (n + 1) / (q - 1) := by
  rw [iterExp_eq hq]; have hq1 : 0 < q - 1 := by linarith
  have hqn : 0 ≤ q ^ n := by positivity
  calc (q ^ n - 1) / (q - 1) + x₀ * q ^ n
      ≤ (q ^ n - 1) / (q - 1) + 1 * q ^ n := by gcongr
    _ = (q ^ (n + 1) - 1) / (q - 1) := by field_simp [ne_of_gt hq1]; ring
    _ ≤ q ^ (n + 1) / (q - 1) := by gcongr; linarith

private lemma sum_j_add_two_div_pow_eq {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 2) / q ^ (j + 1) =
      (2 * q - 1) / (q - 1) ^ 2 -
        (((n : ℝ) + 2) * q - ((n : ℝ) + 1)) / ((q - 1) ^ 2 * q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; push_cast
    field_simp [show q - 1 ≠ 0 by linarith, pow_ne_zero n (by linarith : q ≠ 0),
      (by linarith : q ≠ 0)]
    ring

private lemma sum_j_add_two_div_pow_le {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 2) / q ^ (j + 1) ≤ (2 * q - 1) / (q - 1) ^ 2 := by
  rw [sum_j_add_two_div_pow_eq hq]
  have hnum : 0 < ((n : ℝ) + 2) * q - ((n : ℝ) + 1) := by nlinarith
  have hden : 0 < (q - 1) ^ 2 * q ^ n := by positivity
  linarith [div_pos hnum hden]

private noncomputable def iterCoeff (B q M₁ : ℝ) : ℕ → ℝ
  | 0 => M₁
  | n + 1 => B * ((q - 1) ^ 2 / 8) * q ^ (-(2 * ((n + 2 : ℕ) : ℝ))) * (iterCoeff B q M₁ n) ^ q

private lemma iterCoeff_pos {B q M₁ : ℝ} (hB : 0 < B) (hq : 1 < q) (hM₁ : 0 < M₁) (n : ℕ) :
    0 < iterCoeff B q M₁ n := by
  induction n with
  | zero => exact hM₁
  | succ n ih =>
    dsimp only [iterCoeff]
    have h1 := Real.rpow_pos_of_pos (by linarith : 0 < q) (-(2 * ((n + 2 : ℕ) : ℝ)))
    have h2 := Real.rpow_pos_of_pos ih q
    positivity

private lemma log_iterCoeff_eq {B q M₁ : ℝ} (hB : 0 < B) (hq : 1 < q) (hM₁ : 0 < M₁) (n : ℕ) :
    Real.log (iterCoeff B q M₁ n) =
      (∑ i ∈ Finset.range n, q ^ i) * Real.log (B * ((q - 1) ^ 2 / 8)) -
        2 * Real.log q * (∑ i ∈ Finset.range n, ((n + 1 - i : ℕ) : ℝ) * q ^ i) +
          q ^ n * Real.log M₁ := by
  set K : ℝ := B * ((q - 1) ^ 2 / 8)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hq0 : 0 < q := by linarith
  induction n with
  | zero => simp [iterCoeff]
  | succ n ih =>
    dsimp only [iterCoeff]
    have hMn := iterCoeff_pos hB hq hM₁ n
    have hpow := Real.rpow_pos_of_pos hq0 (-(2 * ((n + 2 : ℕ) : ℝ)))
    have hMnq := Real.rpow_pos_of_pos hMn q
    change Real.log (K * q ^ (-(2 * ((n + 2 : ℕ) : ℝ))) * (iterCoeff B q M₁ n) ^ q) = _
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hq0, Real.log_rpow hMn, ih]
    have hs1 : ∑ i ∈ Finset.range (n + 1), q ^ i = 1 + q * ∑ i ∈ Finset.range n, q ^ i := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; ring_nf
    have hcon : ∑ i ∈ Finset.range n, (((n + 1) + 1 - (i + 1) : ℕ) : ℝ) * q ^ (i + 1) =
        q * ∑ i ∈ Finset.range n, ((n + 1 - i : ℕ) : ℝ) * q ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (n + 1) + 1 - (i + 1) = n + 1 - i by omega, pow_succ]; ring
    have hs2 : ∑ i ∈ Finset.range (n + 1), (((n + 1) + 1 - i : ℕ) : ℝ) * q ^ i =
        ((n + 2 : ℕ) : ℝ) + q * ∑ i ∈ Finset.range n, ((n + 1 - i : ℕ) : ℝ) * q ^ i := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero, hcon]; push_cast; ring
    rw [hs1, hs2]; push_cast; ring

private lemma log_iterCoeff_ge {B q M₁ : ℝ} (hB : 0 < B) (hq : 1 < q) (hM₁ : 0 < M₁) (n : ℕ) :
    -(1 / (q - 1)) * Real.log (B * ((q - 1) ^ 2 / 8)) +
        q ^ n * ((1 / (q - 1)) * Real.log (B * ((q - 1) ^ 2 / 8)) -
          2 * ((2 * q - 1) / (q - 1) ^ 2) * Real.log q + Real.log M₁) ≤
      Real.log (iterCoeff B q M₁ n) := by
  rw [log_iterCoeff_eq hB hq hM₁ n, geom_sum_eq (ne_of_gt hq) n]
  have hsum_le : ∑ i ∈ Finset.range n, ((n + 1 - i : ℕ) : ℝ) * q ^ i ≤
      q ^ n * ((2 * q - 1) / (q - 1) ^ 2) := by
    rw [← Finset.sum_range_reflect (fun i ↦ ((n + 1 - i : ℕ) : ℝ) * q ^ i) n]
    have hrew : ∑ j ∈ Finset.range n, ((n + 1 - (n - 1 - j) : ℕ) : ℝ) * q ^ (n - 1 - j) =
        q ^ n * ∑ j ∈ Finset.range n, ((j : ℝ) + 2) / q ^ (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpe : q ^ (n - 1 - j) = q ^ n / q ^ (j + 1) := by
        rw [eq_div_iff (pow_ne_zero _ (by linarith)), ← pow_add]; congr 1; omega
      rw [show n + 1 - (n - 1 - j) = j + 2 by omega, hpe]; push_cast; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left (sum_j_add_two_div_pow_le hq n) (by positivity)
  have hlogq := Real.log_pos hq
  have hbound := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * Real.log q)
  linarith [show -(1 / (q - 1)) * Real.log (B * ((q - 1) ^ 2 / 8)) +
      q ^ n * ((1 / (q - 1)) * Real.log (B * ((q - 1) ^ 2 / 8)) -
        2 * ((2 * q - 1) / (q - 1) ^ 2) * Real.log q + Real.log M₁) =
      (q ^ n - 1) / (q - 1) * Real.log (B * ((q - 1) ^ 2 / 8)) -
        2 * Real.log q * (q ^ n * ((2 * q - 1) / (q - 1) ^ 2)) + q ^ n * Real.log M₁ by
    field_simp [show q - 1 ≠ 0 by linarith]; ring]

private lemma continuous_parametric_intervalIntegral_left {Φ : ℝ × ℝ → ℝ} (hΦ : Continuous Φ)
    (b : ℝ) :
    Continuous fun β ↦ ∫ α in β..b, Φ ((α - β) / 2, (α + β) / 2) := by
  have hchange : ∀ β, (∫ α in β..b, Φ ((α - β) / 2, (α + β) / 2)) =
      (b - β) * ∫ τ in (0 : ℝ)..1,
        Φ (((β + τ * (b - β)) - β) / 2, ((β + τ * (b - β)) + β) / 2) := by
    intro β; by_cases hdiff : b - β = 0
    · simp [show β = b by linarith]
    · have h2 := intervalIntegral.integral_comp_mul_right
        (fun y ↦ Φ (((β + y) - β) / 2, ((β + y) + β) / 2)) hdiff (a := 0) (b := 1)
      have h3 := intervalIntegral.integral_comp_add_left
        (fun α ↦ Φ ((α - β) / 2, (α + β) / 2)) β (a := 0) (b := b - β)
      simp only [zero_mul, one_mul, smul_eq_mul, add_zero, add_sub_cancel] at h2 h3
      rw [← h3, h2]; field_simp [hdiff]
  simp_rw [hchange]
  exact (continuous_const.sub continuous_id).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun β τ ↦ Φ (((β + τ * (b - β)) - β) / 2, ((β + τ * (b - β)) + β) / 2))
      (hΦ.comp (Continuous.prodMk (by fun_prop) (by fun_prop))) 0 1)

/-- **Unified `D_+`-iteration blow-up engine**: if `u` is continuous on `ℝ × [0, T]` and on
`D_+ = {(x, t) : 0 ≤ x, R ≤ t - x, t ≤ T}` satisfies both
`u(x,t) ≥ M₁ (t + x - R)^{a₁} (t - x - R)^{b₁}` (`0 ≤ b₁ ≤ a₁ ≤ 1`) and the triangular
characteristic inequality `u(x,t) ≥ (B/4) ∫_R^{t-x} ∫_β^{t+x} |u((α-β)/2, (α+β)/2)|^q dα dβ`,
then no point `(x₀, t₀) ∈ D_+` with `R < t₀ - x₀` can satisfy the supercritical growth threshold. -/
theorem cone_iteration_blowup {R B q T a₁ b₁ M₁ x₀ t₀ : ℝ} {u : ℝ × ℝ → ℝ}
    (hR : 0 < R) (hB : 0 < B) (hq : 1 < q) (hT : 0 < T)
    (hu_cont : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) T))
    (hb₁ : 0 ≤ b₁) (hba : b₁ ≤ a₁) (ha₁ : a₁ ≤ 1) (hM₁ : 0 < M₁)
    (hbase : ∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T →
      M₁ * (t + x - R) ^ a₁ * (t - x - R) ^ b₁ ≤ u (x, t))
    (hiter : ∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T →
      (B / 4) * ∫ β in R..(t - x), ∫ α in β..(t + x),
        |u ((α - β) / 2, (α + β) / 2)| ^ q ≤ u (x, t))
    (hx₀ : 0 ≤ x₀) (hRx₀ : R < t₀ - x₀) (ht₀T : t₀ ≤ T)
    (hZ : 1 < (B * ((q - 1) ^ 2 / 8)) *
      q ^ (-(2 * (q - 1) * ((2 * q - 1) / (q - 1) ^ 2))) *
      M₁ ^ (q - 1) * (t₀ + x₀ - R) ^ (1 + (q - 1) * a₁) *
      (t₀ - x₀ - R) ^ (1 + (q - 1) * b₁)) :
    False := by
  let a : ℕ → ℝ := iterExp q a₁
  let b : ℕ → ℝ := iterExp q b₁
  let M : ℕ → ℝ := iterCoeff B q M₁
  let u₀ : ℝ × ℝ → ℝ := fun p ↦ u (p.1, clampTime T p.2)
  have hu₀_cont : Continuous u₀ :=
    hu_cont.comp_continuous (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
      fun p ↦ ⟨trivial, clampTime_mem_Icc (le_of_lt hT) p.2⟩
  have h_ind : ∀ n : ℕ, ∀ x t, 0 ≤ x → R ≤ t - x → t ≤ T →
      M n * (t + x - R) ^ (a n) * (t - x - R) ^ (b n) ≤ u (x, t) := by
    intro n; induction n with
    | zero => exact hbase
    | succ n ih =>
      intro x t hx hRx htT
      set u₁ : ℝ := t + x - R; set v₁ : ℝ := t - x - R
      have hv₁_nn : 0 ≤ v₁ := by dsimp only [v₁]; linarith
      have hv₁_le : v₁ ≤ u₁ := by dsimp only [u₁, v₁]; linarith
      have hu₁_nn : 0 ≤ u₁ := le_trans hv₁_nn hv₁_le
      have han_nn : 0 ≤ a n := iterExp_nonneg (by linarith) (le_trans hb₁ hba) n
      have hbn_nn : 0 ≤ b n := iterExp_nonneg (by linarith) hb₁ n
      have hba_n : b n ≤ a n := iterExp_mono (by linarith) hba n
      have ha_next_le : a (n + 1) ≤ q ^ (n + 2) / (q - 1) := iterExp_le hq ha₁ (n + 1)
      have ha_next_eq : a (n + 1) = q * a n + 1 := rfl
      have hb_next_eq : b (n + 1) = q * b n + 1 := rfl
      have hMn_pos : 0 < M n := iterCoeff_pos hB hq hM₁ n
      have h_inner_mono : ∀ β ∈ Icc R (t - x),
          (M n) ^ q * (β - R) ^ (q * b n) *
            ((u₁ ^ (q * a n + 1) - (β - R) ^ (q * a n + 1)) / (q * a n + 1)) ≤
          ∫ α in β..(t + x), |u ((α - β) / 2, (α + β) / 2)| ^ q := fun β hβ ↦ by
        have hβtx : β ≤ t + x := by linarith [hβ.2]
        have h_pw : ∀ α ∈ Icc β (t + x),
            (M n) ^ q * (β - R) ^ (q * b n) * (α - R) ^ (q * a n) ≤
              |u ((α - β) / 2, (α + β) / 2)| ^ q := fun α hα ↦ by
          have hih := ih ((α - β) / 2) ((α + β) / 2)
            (by linarith [hα.1]) (by linarith [hβ.1]) (by linarith [hα.2, hβ.2])
          rw [show (α + β) / 2 + (α - β) / 2 - R = α - R by ring,
            show (α + β) / 2 - (α - β) / 2 - R = β - R by ring] at hih
          have hαR : 0 ≤ α - R := by linarith [hβ.1, hα.1]
          have hβR : 0 ≤ β - R := by linarith [hβ.1]
          have hr := Real.rpow_le_rpow (by positivity) (le_trans hih (le_abs_self _))
            (by linarith : 0 ≤ q)
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (le_of_lt hMn_pos) (by positivity),
            ← Real.rpow_mul hαR, ← Real.rpow_mul hβR, mul_comm (a n) q, mul_comm (b n) q] at hr
          linarith
        have hcL : ContinuousOn
            (fun α ↦ (M n) ^ q * (β - R) ^ (q * b n) * (α - R) ^ (q * a n)) (Icc β (t + x)) :=
          continuousOn_const.mul
            ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity))
        have hcR : ContinuousOn (fun α ↦ |u ((α - β) / 2, (α + β) / 2)| ^ q) (Icc β (t + x)) :=
          (hu_cont.comp (by fun_prop) fun α hα ↦
            ⟨trivial, by linarith [hβ.1, hα.1], by linarith [hβ.2, hα.2]⟩).abs.rpow_const
            fun _ _ ↦ Or.inr (by linarith)
        have hm := intervalIntegral.integral_mono_on hβtx
          (hcL.intervalIntegrable_of_Icc (μ := volume) hβtx)
          (hcR.intervalIntegrable_of_Icc (μ := volume) hβtx) h_pw
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun τ ↦ τ ^ (q * a n)) R,
          integral_rpow (Or.inl (by linarith [mul_nonneg (by linarith : 0 ≤ q) han_nn]))] at hm
        exact hm
      have h_rhs_cont : ContinuousOn
          (fun β ↦ ∫ α in β..(t + x), |u ((α - β) / 2, (α + β) / 2)| ^ q) (Icc R (t - x)) := by
        have h_eq : EqOn (fun β ↦ ∫ α in β..(t + x), |u ((α - β) / 2, (α + β) / 2)| ^ q)
            (fun β ↦ ∫ α in β..(t + x), |u₀ ((α - β) / 2, (α + β) / 2)| ^ q) (Icc R (t - x)) := by
          intro β hβ; refine intervalIntegral.integral_congr fun α hα ↦ ?_
          rw [uIcc_of_le (by linarith [hβ.2])] at hα
          dsimp only [u₀]
          rw [clampTime_of_mem_Icc ⟨by linarith [hβ.1, hα.1], by linarith [hβ.2, hα.2]⟩]
        exact (continuous_parametric_intervalIntegral_left
          (hu₀_cont.abs.rpow_const fun _ ↦ Or.inr (by linarith)) (t + x)).continuousOn.congr h_eq
      have h_lhs_cont : ContinuousOn
          (fun β ↦ (M n) ^ q * (β - R) ^ (q * b n) *
            ((u₁ ^ (q * a n + 1) - (β - R) ^ (q * a n + 1)) / (q * a n + 1))) (Icc R (t - x)) :=
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr (by positivity))).mul
          ((continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).rpow_const
            fun _ _ ↦ Or.inr (by positivity))).div_const _)
      have h_outer_mono := intervalIntegral.integral_mono_on hRx
        (h_lhs_cont.intervalIntegrable_of_Icc (μ := volume) hRx)
        (h_rhs_cont.intervalIntegrable_of_Icc (μ := volume) hRx) h_inner_mono
      have h_outer_eval : ∫ β in R..(t - x),
          (M n) ^ q * (β - R) ^ (q * b n) *
            ((u₁ ^ (q * a n + 1) - (β - R) ^ (q * a n + 1)) / (q * a n + 1)) =
          ((M n) ^ q / (q * a n + 1)) *
            (u₁ ^ (q * a n + 1) * (v₁ ^ (q * b n + 1) / (q * b n + 1)) -
              v₁ ^ (q * b n + q * a n + 2) / (q * b n + q * a n + 2)) := by
        rw [show (fun β : ℝ ↦ (M n) ^ q * (β - R) ^ (q * b n) *
            ((u₁ ^ (q * a n + 1) - (β - R) ^ (q * a n + 1)) / (q * a n + 1))) =
            fun β ↦ ((M n) ^ q / (q * a n + 1)) * ((β - R) ^ (q * b n) *
              (u₁ ^ (q * a n + 1) - (β - R) ^ (q * a n + 1))) by ext β; ring,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right
            (fun σ ↦ σ ^ (q * b n) * (u₁ ^ (q * a n + 1) - σ ^ (q * a n + 1))) R, sub_self]
        have h_split : EqOn
            (fun σ : ℝ ↦ σ ^ (q * b n) * (u₁ ^ (q * a n + 1) - σ ^ (q * a n + 1)))
            (fun σ ↦ u₁ ^ (q * a n + 1) * σ ^ (q * b n) - σ ^ (q * b n + q * a n + 1))
            (uIcc 0 v₁) := fun σ hσ ↦ by
          rw [uIcc_of_le hv₁_nn] at hσ
          rcases eq_or_lt_of_le hσ.1 with rfl | hσp
          · simp [Real.zero_rpow (by positivity : q * a n + 1 ≠ 0),
              Real.zero_rpow (by positivity : q * b n + q * a n + 1 ≠ 0)]
            ring
          · dsimp only
            rw [mul_sub, mul_comm (σ ^ (q * b n)), ← Real.rpow_add hσp, add_assoc]
        have hi1 : IntervalIntegrable (fun σ : ℝ ↦ u₁ ^ (q * a n + 1) * σ ^ (q * b n))
            volume 0 v₁ :=
          (continuousOn_const.mul (continuousOn_id.rpow_const
            fun _ _ ↦ Or.inr (by positivity)) :
              ContinuousOn (fun σ : ℝ ↦ u₁ ^ (q * a n + 1) * σ ^ (q * b n))
                (Icc 0 v₁)).intervalIntegrable_of_Icc hv₁_nn
        have hi2 : IntervalIntegrable (fun σ : ℝ ↦ σ ^ (q * b n + q * a n + 1)) volume 0 v₁ :=
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by positivity) :
            ContinuousOn (fun σ : ℝ ↦ σ ^ (q * b n + q * a n + 1))
              (Icc 0 v₁)).intervalIntegrable_of_Icc hv₁_nn
        rw [show t - x - R = v₁ by rfl, intervalIntegral.integral_congr h_split,
          intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith [mul_nonneg (by linarith : 0 ≤ q) hbn_nn])),
          integral_rpow (Or.inl (by
            linarith [mul_nonneg (by linarith : 0 ≤ q) hbn_nn,
              mul_nonneg (by linarith : 0 ≤ q) han_nn])),
          Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
        simp only [sub_zero, show q * b n + q * a n + 1 + 1 = q * b n + q * a n + 2 by ring]
      have h_pow_bound :
          v₁ ^ (q * b n + q * a n + 2) ≤ u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1) := by
        rcases eq_or_lt_of_le hv₁_nn with h0 | hv_pos
        · simp [← h0, Real.zero_rpow (by positivity : q * b n + q * a n + 2 ≠ 0),
            Real.zero_rpow (by positivity : q * b n + 1 ≠ 0)]
        · rw [show v₁ ^ (q * b n + q * a n + 2) = v₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1) by
            rw [← Real.rpow_add hv_pos]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hv₁_nn hv₁_le (by positivity)) (Real.rpow_nonneg hv₁_nn _)
      have hqa1_pos : 0 < q * a n + 1 := by positivity
      have hqb1_pos : 0 < q * b n + 1 := by positivity
      have hqba2_pos : 0 < q * b n + q * a n + 2 := by positivity
      have h_diff_ge :
          u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1) *
              ((q * b n + 1)⁻¹ - (q * b n + q * a n + 2)⁻¹) ≤
            u₁ ^ (q * a n + 1) * (v₁ ^ (q * b n + 1) / (q * b n + 1)) -
              v₁ ^ (q * b n + q * a n + 2) / (q * b n + q * a n + 2) := by
        have h1 := div_le_div_of_nonneg_right h_pow_bound (le_of_lt hqba2_pos)
        linarith [show u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1) *
            ((q * b n + 1)⁻¹ - (q * b n + q * a n + 2)⁻¹) =
          u₁ ^ (q * a n + 1) * (v₁ ^ (q * b n + 1) / (q * b n + 1)) -
            u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1) / (q * b n + q * a n + 2) by ring]
      have h_denom_le :
          4 * (q * b n + 1) * (q * b n + q * a n + 2) ≤ 8 / (q - 1) ^ 2 * q ^ (2 * (n + 2)) := by
        have hbaq : q * b n ≤ q * a n := mul_le_mul_of_nonneg_left hba_n (by linarith)
        have h3 : (q * a n + 1) ^ 2 ≤ (q ^ (n + 2) / (q - 1)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [mul_nonneg (by linarith : 0 ≤ q) han_nn]) ha_next_le 2
        calc 4 * (q * b n + 1) * (q * b n + q * a n + 2)
            ≤ 4 * (q * a n + 1) * (2 * (q * a n + 1)) := by gcongr; linarith
          _ = 8 * (q * a n + 1) ^ 2 := by ring
          _ ≤ 8 * (q ^ (n + 2) / (q - 1)) ^ 2 := by gcongr
          _ = 8 / (q - 1) ^ 2 * q ^ (2 * (n + 2)) := by
              rw [div_pow, ← pow_mul, mul_comm (n + 2) 2]; ring
      have h_coeff_le :
          M (n + 1) ≤ (B / 4) * ((M n) ^ q / ((q * b n + 1) * (q * b n + q * a n + 2))) := by
        have h_inv_le := inv_anti₀
          (by positivity : 0 < 4 * (q * b n + 1) * (q * b n + q * a n + 2)) h_denom_le
        have hqn_eq : q ^ (-(2 * ((n + 2 : ℕ) : ℝ))) = (q ^ (2 * (n + 2)))⁻¹ := by
          rw [Real.rpow_neg (by linarith), ← Real.rpow_natCast]; norm_cast
        have hL : M (n + 1) = B * (M n) ^ q * (8 / (q - 1) ^ 2 * q ^ (2 * (n + 2)))⁻¹ := by
          change B * ((q - 1) ^ 2 / 8) * q ^ (-(2 * ((n + 2 : ℕ) : ℝ))) * (M n) ^ q = _
          rw [hqn_eq]
          field_simp [show q - 1 ≠ 0 by linarith, pow_ne_zero (2 * (n + 2)) (by linarith : q ≠ 0)]
        have hR' : (B / 4) * ((M n) ^ q / ((q * b n + 1) * (q * b n + q * a n + 2))) =
            B * (M n) ^ q * (4 * (q * b n + 1) * (q * b n + q * a n + 2))⁻¹ := by
          field_simp [ne_of_gt hqb1_pos, ne_of_gt hqba2_pos]
        rw [hL, hR']; exact mul_le_mul_of_nonneg_left h_inv_le (by positivity)
      have h_inv_simp :
          (q * a n + 1)⁻¹ * ((q * b n + 1)⁻¹ - (q * b n + q * a n + 2)⁻¹) =
            ((q * b n + 1) * (q * b n + q * a n + 2))⁻¹ := by
        field_simp [ne_of_gt hqa1_pos, ne_of_gt hqb1_pos, ne_of_gt hqba2_pos]; ring
      have h_alg :
          (B / 4) * ((M n) ^ q / ((q * b n + 1) * (q * b n + q * a n + 2))) *
              (u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1)) =
            (B / 4) * (((M n) ^ q / (q * a n + 1)) * (u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1) *
              ((q * b n + 1)⁻¹ - (q * b n + q * a n + 2)⁻¹))) := by
        calc _ = (B / 4) * ((M n) ^ q * (u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1)) *
                ((q * b n + 1) * (q * b n + q * a n + 2))⁻¹) := by ring
          _ = (B / 4) * ((M n) ^ q * (u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1)) *
                ((q * a n + 1)⁻¹ * ((q * b n + 1)⁻¹ - (q * b n + q * a n + 2)⁻¹))) := by
              rw [h_inv_simp]
          _ = _ := by ring
      have h_step : M (n + 1) * u₁ ^ (a (n + 1)) * v₁ ^ (b (n + 1)) ≤
          (B / 4) * ∫ β in R..(t - x),
            ∫ α in β..(t + x), |u ((α - β) / 2, (α + β) / 2)| ^ q := by
        calc M (n + 1) * u₁ ^ (a (n + 1)) * v₁ ^ (b (n + 1))
            = M (n + 1) * (u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1)) := by
              rw [ha_next_eq, hb_next_eq]; ring
          _ ≤ (B / 4) * ((M n) ^ q / ((q * b n + 1) * (q * b n + q * a n + 2))) *
                (u₁ ^ (q * a n + 1) * v₁ ^ (q * b n + 1)) :=
              mul_le_mul_of_nonneg_right h_coeff_le (by positivity)
          _ = _ := h_alg
          _ ≤ (B / 4) * (((M n) ^ q / (q * a n + 1)) *
                (u₁ ^ (q * a n + 1) * (v₁ ^ (q * b n + 1) / (q * b n + 1)) -
                  v₁ ^ (q * b n + q * a n + 2) / (q * b n + q * a n + 2))) := by gcongr
          _ = (B / 4) * ∫ β in R..(t - x), (M n) ^ q * (β - R) ^ (q * b n) *
                ((u₁ ^ (q * a n + 1) - (β - R) ^ (q * a n + 1)) / (q * a n + 1)) := by
              rw [h_outer_eval]
          _ ≤ (B / 4) * ∫ β in R..(t - x),
                ∫ α in β..(t + x), |u ((α - β) / 2, (α + β) / 2)| ^ q := by gcongr
      exact le_trans h_step (hiter x t hx hRx htT)
  set u₀ : ℝ := t₀ + x₀ - R; set v₀ : ℝ := t₀ - x₀ - R
  have hv₀_pos : 0 < v₀ := by dsimp only [v₀]; linarith
  have hu₀_pos : 0 < u₀ := by dsimp only [u₀]; linarith
  set K : ℝ := B * ((q - 1) ^ 2 / 8)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set Sq : ℝ := (2 * q - 1) / (q - 1) ^ 2
  set Z : ℝ := (1 / (q - 1)) * Real.log K - 2 * Sq * Real.log q + Real.log M₁ +
    (1 / (q - 1) + a₁) * Real.log u₀ + (1 / (q - 1) + b₁) * Real.log v₀
  have hZ_pos : 0 < Z := by
    have hq0 : 0 < q := by linarith
    have hq1 : 0 < q - 1 := by linarith
    have hlog := Real.log_pos hZ
    have hqpow := Real.rpow_pos_of_pos hq0 (-(2 * (q - 1) * Sq))
    have hmpow := Real.rpow_pos_of_pos hM₁ (q - 1)
    have hupow := Real.rpow_pos_of_pos hu₀_pos (1 + (q - 1) * a₁)
    have hvpow := Real.rpow_pos_of_pos hv₀_pos (1 + (q - 1) * b₁)
    change 0 < Real.log (K * q ^ (-(2 * (q - 1) * Sq)) * M₁ ^ (q - 1) *
      u₀ ^ (1 + (q - 1) * a₁) * v₀ ^ (1 + (q - 1) * b₁)) at hlog
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hq0, Real.log_rpow hM₁, Real.log_rpow hu₀_pos, Real.log_rpow hv₀_pos] at hlog
    have hmul : 0 < (q - 1) * Z := by
      convert hlog using 1; dsimp only [Z]; field_simp [ne_of_gt hq1]; ring
    exact (mul_pos_iff_of_pos_left hq1).mp hmul
  set C₈ : ℝ := Real.exp (-(1 / (q - 1)) * Real.log (K * u₀ * v₀))
  have hC₈_pos : 0 < C₈ := Real.exp_pos _
  have h_exp_bound : ∀ n : ℕ, C₈ * Real.exp (q ^ n * Z) ≤ u (x₀, t₀) := fun n ↦ by
    have hMn_pos : 0 < M n := iterCoeff_pos hB hq hM₁ n
    have hup := Real.rpow_pos_of_pos hu₀_pos (a n)
    have hvp := Real.rpow_pos_of_pos hv₀_pos (b n)
    have h_log_ge : -(1 / (q - 1)) * Real.log (K * u₀ * v₀) + q ^ n * Z ≤
        Real.log (M n * u₀ ^ (a n) * v₀ ^ (b n)) := by
      conv_lhs =>
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
      conv_rhs =>
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_rpow hu₀_pos, Real.log_rpow hv₀_pos]
      have hM_ge := log_iterCoeff_ge hB hq hM₁ n
      change -(1 / (q - 1)) * Real.log K +
          q ^ n * ((1 / (q - 1)) * Real.log K - 2 * Sq * Real.log q + Real.log M₁) ≤
        Real.log (M n) at hM_ge
      dsimp only [a, b]; rw [iterExp_eq hq a₁ n, iterExp_eq hq b₁ n]
      linarith [show -(1 / (q - 1)) * (Real.log K + Real.log u₀ + Real.log v₀) +
          q ^ n * Z = (-(1 / (q - 1)) * Real.log K +
            q ^ n * ((1 / (q - 1)) * Real.log K - 2 * Sq * Real.log q + Real.log M₁)) +
          ((q ^ n - 1) / (q - 1) + a₁ * q ^ n) * Real.log u₀ +
          ((q ^ n - 1) / (q - 1) + b₁ * q ^ n) * Real.log v₀ by
        dsimp only [Z]; field_simp [show q - 1 ≠ 0 by linarith]; ring]
    have h_exp := Real.exp_le_exp.mpr h_log_ge
    rw [Real.exp_add, Real.exp_log (by positivity)] at h_exp
    exact le_trans h_exp (h_ind n x₀ t₀ hx₀ (le_of_lt hRx₀) ht₀T)
  obtain ⟨N, hN⟩ := exists_nat_gt ((u (x₀, t₀) / C₈) / ((q - 1) * Z))
  have hbern : 1 + (N : ℝ) * (q - 1) ≤ q ^ N := by
    simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) N
  have hexp_ge := Real.add_one_le_exp (q ^ N * Z)
  rw [div_lt_iff₀ (mul_pos (by linarith : 0 < q - 1) hZ_pos)] at hN
  have h2 := mul_le_mul_of_nonneg_right hbern (le_of_lt hZ_pos)
  have h1 : u (x₀, t₀) / C₈ < Real.exp (q ^ N * Z) := by linarith
  exact not_lt_of_ge (h_exp_bound N) (by rw [mul_comm C₈]; exact (div_lt_iff₀ hC₈_pos).mp h1)

end

end Papers.arxiv_2205_07198
