module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2207_12023.Defs
public import Papers.arxiv_2207_12023.EnergyQLyapunov

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2207_12023.MoreauTikhonov

/-!
# Fast `O(1 / (t^2 b(t)))` Convergence Rates and Integrability Estimates for `arxiv-2207.12023`

Lyapunov convergence rates and `L^1([t₀, ∞))` integral estimates from Section 3 (Theorem `Th_0`) of
Csetnek–Karapetyants (`arXiv:2207.12023`): `O(1 / (t^2 b(t)))` Moreau envelope value decay,
`O(1 / t)` damped velocity decay, and `L^1([t₀, ∞))` integrability of the weighted Tikhonov,
value-gap, and gradient terms under `α ≥ 3`, together with trajectory boundedness, finite limit of
`energyQ`, and extra `L^1` integrability of `t ‖x'(t)‖^2` and `t b(t) (Φ_{λ(t)}(x(t)) - Φ^*)`
under `α > 3` and `\eqref{A_6}`.

## Main declarations

* `Papers.arxiv_2207_12023.tendsto_t_mul_moreauEnvelope_sub_zero`: asymptotic vanishing of
  `t (Φ_{λ(t)}(x(t)) - Φ^*)` deduced from `O(1 / (t^2 b(t)))` decay and `\eqref{tbt}`.
* `Papers.arxiv_2207_12023.fastRates_bigO_and_integrability`: first part of Theorem `Th_0`,
  establishing `O(1 / (t^2 b(t)))` Moreau envelope decay, `O(1 / t)` damped velocity decay, and
  `L^1([t₀, ∞))` estimates for all `α ≥ 3`.
* `Papers.arxiv_2207_12023.exists_tendsto_energyQ`: convergence of `energyQ` to a finite limit
  for every `q ∈ [α - 1 - δ, α - 1]` under `α > 3` and `\eqref{A_6}`.
* `Papers.arxiv_2207_12023.fastRates_extra_integrability`: second part of Theorem `Th_0`,
  establishing trajectory boundedness and `L^1([t₀, ∞))` integrability of `t ‖x'(t)‖^2` and
  `t b(t) (Φ_{λ(t)}(x(t)) - Φ^*)`.

## Source correspondence

* `arXiv:2207.12023`, Section 3 (, lines
  327–447): `fastRates_bigO_and_integrability`, `exists_tendsto_energyQ`,
  `fastRates_extra_integrability`.

## Formalization Notes

* Section 1 states `α, β, t₀ > 0`, whereas all Section 3 proofs and rate estimates hold for
  `0 ≤ β` (including the first-order case `β = 0`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section Th0Section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Under `\eqref{tbt}` and monotonicity of `b`, `Φ_{λ(t)}(x(t)) - Φ^* = O(1 / (t^2 b(t)))`
implies `t (Φ_{λ(t)}(x(t)) - Φ^*) → 0` as `t → +∞`. -/
theorem tendsto_t_mul_moreauEnvelope_sub_zero {Φ : H → EReal} {t₀ a : ℝ}
    {lam b : ℝ → ℝ} {x : ℝ → H} (ht₀ : 0 < t₀) (ha : 1 ≤ a) (β : ℝ)
    (hb_mono : MonotoneOn b (Ici t₀)) (hTbt : condTbt t₀ β a b)
    (hbigO_env : (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)
      =O[atTop] (fun t ↦ 1 / (t ^ 2 * b t))) :
    Tendsto (fun t ↦ t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ))
      atTop (𝓝 0) := by
  have hb_pos : 0 < b t₀ :=
    lt_of_le_of_lt (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le) hTbt.2
  have hmul_raw := (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) atTop).mul hbigO_env
  have hmul : (fun t ↦ t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ))
      =O[atTop] (fun t ↦ 1 / (t * b t)) :=
    hmul_raw.congr' EventuallyEq.rfl
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by field_simp [ht.ne'])
  have htb : Tendsto (fun t ↦ t * b t) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop t₀).mono fun t ht ↦
      mul_le_mul_of_nonneg_left (hb_mono le_rfl ht ht) (ht₀.trans_le ht).le)
      (tendsto_id.atTop_mul_const hb_pos)
  exact hmul.trans_tendsto ((tendsto_inv_atTop_zero.comp htb).congr fun t ↦ (one_div _).symm)

private lemma bounded_norm_sub_of_bounded_v {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ q β M : ℝ} {lam : ℝ → ℝ} {xStar : H} {x dx : ℝ → H}
    (ht₀ : 0 < t₀) (hq : 0 < q) (hβ : 0 ≤ β) (hxStar : xStar ∈ argminSet Φ)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hM : 0 ≤ M)
    (hderiv_x : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t)
    (hdx_cont : ContinuousOn dx (Ici t₀))
    (hv_bdd : ∀ t ≥ t₀, ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ≤ M) :
    ∀ t ≥ t₀, ‖x t - xStar‖ ≤ ‖x t₀ - xStar‖ + M / q := by
  intro t ht
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hx_cont : ContinuousOn x (Ici t₀) := fun s hs ↦ (hderiv_x s hs).continuousWithinAt
  have hsub : Icc t₀ t ⊆ Ici t₀ := fun _ hs ↦ hs.1
  have hpq_cont : ContinuousOn (fun s : ℝ ↦ s ^ q) (Icc t₀ t) :=
    ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'
  have haux : ∀ δ : ℝ, 0 < δ →
      ‖x t - xStar‖ ≤ Real.sqrt (‖x t₀ - xStar‖ ^ 2 + δ) + Real.sqrt δ + M / q := by
    intro δ hδ
    set u : ℝ → ℝ := fun s ↦ Real.sqrt (‖x s - xStar‖ ^ 2 + δ)
    set f : ℝ → ℝ := fun s ↦ s ^ q * u s
    set g : ℝ → ℝ := fun s ↦ (q * Real.sqrt δ + M) * s ^ (q - 1)
    have hu_pos : ∀ s, 0 < u s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hx_le_u : ∀ s, ‖x s - xStar‖ ≤ u s := fun s ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (x s - xStar))]; exact Real.sqrt_le_sqrt (by linarith)
    have hxs_cont : ContinuousOn (fun s ↦ ‖x s - xStar‖ ^ 2 + δ) (Icc t₀ t) :=
      (((hx_cont.mono hsub).sub continuousOn_const).norm.pow 2).add continuousOn_const
    have hf_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt f (s ^ (q - 1) / u s *
        (q * (‖x s - xStar‖ ^ 2 + δ) + s * ⟪x s - xStar, dx s⟫)) s := fun s hs ↦ by
      have hs_pos : 0 < s := ht₀.trans hs.1
      have hu_d : HasDerivAt u ((2 * ⟪x s - xStar, dx s⟫) / (2 * u s)) s :=
        ((((hderiv_x s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).sub_const xStar).norm_sq.add_const
          δ).sqrt (by positivity)
      have hp_d : HasDerivAt (fun r : ℝ ↦ r ^ q) (q * s ^ (q - 1)) s := by
        simpa only [mul_one, one_mul, id_eq] using
          (hasDerivAt_id s).rpow_const (p := q) (Or.inl hs_pos.ne')
      have hs_pow : s ^ q = s ^ (q - 1) * s := by
        simpa only [sub_add_cancel, Real.rpow_one] using Real.rpow_add hs_pos (q - 1) 1
      refine (hp_d.mul hu_d).congr_deriv ?_
      have hu_ne : u s ≠ 0 := (hu_pos s).ne'
      rw [hs_pow]; field_simp; rw [Real.sq_sqrt (by positivity)]
    have hf'_le : ∀ s ∈ Ioo t₀ t,
        s ^ (q - 1) / u s * (q * (‖x s - xStar‖ ^ 2 + δ) + s * ⟪x s - xStar, dx s⟫) ≤ g s := by
      intro s hs
      have hs_pos : 0 < s := ht₀.trans hs.1
      have hmono := inner_moreauGrad_argmin_nonneg hΦ hconv hlsc (hlam_pos s hs.1.le) (x s) hxStar
      have hinner_v : ⟪q • (x s - xStar) + s • (dx s + β • moreauGrad Φ (lam s) (x s)),
          x s - xStar⟫ = q * ‖x s - xStar‖ ^ 2 + s * ⟪x s - xStar, dx s⟫ +
          s * β * ⟪moreauGrad Φ (lam s) (x s), x s - xStar⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm (dx s)]; ring
      have hcs : ⟪q • (x s - xStar) + s • (dx s + β • moreauGrad Φ (lam s) (x s)),
          x s - xStar⟫ ≤ M * ‖x s - xStar‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hv_bdd s hs.1.le) (norm_nonneg _))
      have hmain : q * ‖x s - xStar‖ ^ 2 + s * ⟪x s - xStar, dx s⟫ ≤ M * u s := by
        nlinarith [mul_nonneg (mul_nonneg hs_pos.le hβ) hmono,
          mul_le_mul_of_nonneg_left (hx_le_u s) hM]
      have hqd : q * δ ≤ q * Real.sqrt δ * u s := by
        have hu_lb : Real.sqrt δ ≤ u s :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x s - xStar‖])
        nlinarith [Real.mul_self_sqrt hδ.le,
          mul_le_mul_of_nonneg_left hu_lb (by positivity : 0 ≤ q * Real.sqrt δ)]
      have hnum_le : (q * (‖x s - xStar‖ ^ 2 + δ) + s * ⟪x s - xStar, dx s⟫) / u s ≤
          q * Real.sqrt δ + M := by rw [div_le_iff₀ (hu_pos s)]; linarith
      calc s ^ (q - 1) / u s * (q * (‖x s - xStar‖ ^ 2 + δ) + s * ⟪x s - xStar, dx s⟫)
          = s ^ (q - 1) * ((q * (‖x s - xStar‖ ^ 2 + δ) + s * ⟪x s - xStar, dx s⟫) / u s) := by
            ring
        _ ≤ s ^ (q - 1) * (q * Real.sqrt δ + M) :=
            mul_le_mul_of_nonneg_left hnum_le (Real.rpow_nonneg hs_pos.le _)
        _ = g s := by ring
    have hg_deriv : ∀ s ∈ Ioo t₀ t,
        HasDerivAt (fun r : ℝ ↦ (Real.sqrt δ + M / q) * r ^ q) (g s) s := fun s hs ↦ by
      have hp_d : HasDerivAt (fun r : ℝ ↦ r ^ q) (q * s ^ (q - 1)) s := by
        simpa only [mul_one, one_mul, id_eq] using
          (hasDerivAt_id s).rpow_const (p := q) (Or.inl (ht₀.trans hs.1).ne')
      have hq_ne : q ≠ 0 := hq.ne'
      refine (hp_d.const_mul (Real.sqrt δ + M / q)).congr_deriv ?_; simp only [g]; field_simp
    have hpqm1_cont : ContinuousOn (fun s : ℝ ↦ s ^ (q - 1)) (Icc t₀ t) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ht₀.trans_le hs.1).ne'
    have hf'_cont_Icc : ContinuousOn (fun s ↦ s ^ (q - 1) / u s *
        (q * (‖x s - xStar‖ ^ 2 + δ) + s * ⟪x s - xStar, dx s⟫)) (Icc t₀ t) :=
      (hpqm1_cont.div hxs_cont.sqrt fun s _ ↦ (hu_pos s).ne').mul
        ((continuousOn_const.mul hxs_cont).add
          (continuousOn_id.mul (((hx_cont.mono hsub).sub continuousOn_const).inner
            (hdx_cont.mono hsub))))
    have hf'_int : IntervalIntegrable (fun s ↦ s ^ (q - 1) / u s *
        (q * (‖x s - xStar‖ ^ 2 + δ) + s * ⟪x s - xStar, dx s⟫)) volume t₀ t := by
      rw [← uIcc_of_le ht] at hf'_cont_Icc; exact hf'_cont_Icc.intervalIntegrable
    have hg_cont_Icc : ContinuousOn g (Icc t₀ t) := continuousOn_const.mul hpqm1_cont
    have hg_int : IntervalIntegrable g volume t₀ t := by
      rw [← uIcc_of_le ht] at hg_cont_Icc; exact hg_cont_Icc.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo ht hf'_int hg_int hf'_le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hpq_cont.mul hxs_cont.sqrt)
        hf_deriv hf'_int,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (continuousOn_const.mul hpq_cont) hg_deriv hg_int] at hmono
    have hft_le : t ^ q * u t ≤ t₀ ^ q * u t₀ + (Real.sqrt δ + M / q) * t ^ q := by
      have hsub_nn : 0 ≤ (Real.sqrt δ + M / q) * t₀ ^ q :=
        mul_nonneg (by positivity) (Real.rpow_nonneg ht₀.le q)
      change f t - f t₀ ≤ (Real.sqrt δ + M / q) * t ^ q - (Real.sqrt δ + M / q) * t₀ ^ q at hmono
      dsimp only [f] at hmono; linarith
    have hdiv : u t ≤ (t₀ / t) ^ q * u t₀ + (Real.sqrt δ + M / q) := by
      have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
      rw [show u t = (t ^ q * u t) / t ^ q by field_simp,
        ← show (t₀ ^ q * u t₀ + (Real.sqrt δ + M / q) * t ^ q) / t ^ q =
          (t₀ / t) ^ q * u t₀ + (Real.sqrt δ + M / q) by
          rw [Real.div_rpow ht₀.le ht_pos.le]; field_simp]
      exact div_le_div_of_nonneg_right hft_le htq_pos.le
    have ht0t_le : (t₀ / t) ^ q ≤ 1 := Real.rpow_le_one (div_nonneg ht₀.le ht_pos.le)
      ((div_le_one ht_pos).mpr ht) hq.le
    have hmul : (t₀ / t) ^ q * u t₀ ≤ u t₀ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht0t_le (hu_pos t₀).le
    exact (hx_le_u t).trans (by linarith)
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ Real.sqrt (‖x t₀ - xStar‖ ^ 2 + δ) + Real.sqrt δ + M / q)
      (𝓝[>] 0) (𝓝 (‖x t₀ - xStar‖ + M / q)) := by
    have h1 : Tendsto (fun δ : ℝ ↦ Real.sqrt (‖x t₀ - xStar‖ ^ 2 + δ)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (‖x t₀ - xStar‖ ^ 2 + 0))) :=
      (tendsto_const_nhds.add (tendsto_id : Tendsto (fun δ : ℝ ↦ δ) _ _)).sqrt.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      tendsto_id.sqrt.mono_left nhdsWithin_le_nhds
    simpa only [add_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg (x t₀ - xStar))] using
      (h1.add h2).add tendsto_const_nhds
  exact ge_of_tendsto hlim_rhs (eventually_nhdsWithin_of_forall haux)

private lemma energyQ_exists_tendsto_of_q {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β q a : ℝ} {lam b eps : ℝ → ℝ}
    {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hβ : 0 ≤ β) (ha : 1 ≤ a) (hq_nn : 0 ≤ q) (hq_ub : q ≤ α - 1)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hIntT : condIntT t₀ eps) (hTbt : condTbt t₀ β a b)
    (hcoeff_phi : ∀ t ≥ t₀,
      ((2 - q) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (2 - α)) ≤ 0)
    (hcoeff_eps : 2 - q ≤ 0)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let xStar := minNormMinimizer hconv hlsc hne
    let dx := derivWithin x (Ici t₀)
    ∃ L : ℝ, Tendsto (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx) atTop (𝓝 L) := by
  intro xStar dx
  set T : ℝ := max t₀ (β / (b t₀ - 1 / a))
  have hT_ge : t₀ ≤ T := le_max_left _ _
  obtain ⟨hac, _, hpost⟩ := energyQ_ac_and_ae_deriv_le (q := q) hΦ hconv hlsc ht₀ hβ ha
    (minNormMinimizer_mem_argminSet hconv hlsc hne)
    hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_anti heps_diff hsol
  have hbdd_T : BddBelow (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx '' Ici T) :=
    (energyQ_bddBelow_on (q := q) (xStar := xStar) (x := x) (dx := dx)
      hΦ hconv hlsc hne ht₀ hβ hq_nn hq_ub hlam_pos hb_mono heps_nonneg hTbt).2.mono
      (image_mono (Ici_subset_Ici.mpr hT_ge))
  set g : ℝ → ℝ := fun t ↦ q * t * (eps t / 2) * ‖xStar‖ ^ 2
  have hg_int : IntegrableOn g (Ici T) := by
    have hmul : g = fun t ↦ (q * ‖xStar‖ ^ 2 / 2) * (t * eps t) := by ext t; dsimp only [g]; ring
    rw [hmul]; exact (hIntT.mono_set (Ici_subset_Ici.mpr hT_ge)).const_mul _
  have hae_T : ∀ᵐ t ∂volume.restrict (Ici T),
      deriv (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx) t ≤ g t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT_ge)
      (hpost hq_nn hTbt.1), ae_restrict_mem measurableSet_Ici] with t hle ht
    have ht_ge : t₀ ≤ t := hT_ge.trans ht; have ht_pos : 0 < t := ht₀.trans_le ht_ge
    have henv : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
      sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht_ge) (x t))
    have hc3 := (energyQ_coeff_nonneg_of_condTbt ht₀ hβ hq_ub hlam_mono hb_mono hTbt t ht).2
    have hc4 := eps_deriv_coeff_nonpos hA9 heps_nonneg (by linarith : 2 ≤ q) ht_pos ht_ge
    have hp1 := mul_nonpos_of_nonpos_of_nonneg (hcoeff_phi t ht_ge) henv
    have hp2 : (q + 1 - α) * t * ‖dx t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)
        (sq_nonneg _)
    have hp3 := mul_nonneg hc3 (sq_nonneg ‖moreauGrad Φ (lam t) (x t)‖)
    have hp4 := mul_nonpos_of_nonpos_of_nonneg hc4 (sq_nonneg ‖x t‖)
    have hp5 : 0 ≤ q * t * (eps t / 2) * ‖x t - xStar‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hq_nn ht_pos.le) (by linarith [heps_nonneg t ht_ge]))
        (sq_nonneg _)
    dsimp only [g, dx, xStar] at hle ⊢; linarith
  exact exists_tendsto_of_ae_deriv_le_integrableOn
    (fun c d hc hcd ↦ hac c d (hT_ge.trans hc) hcd) hbdd_T ⟨g, hg_int, hae_T⟩

/-- First part of Theorem `Th_0` (Section 3, lines 329–340): under `α ≥ 3` and `\eqref{A_6_0}`,
`\eqref{A_9}`, `\eqref{integrability_T}`, `\eqref{tbt}`, the Moreau envelope values satisfy
`Φ_{λ(t)}(x(t)) - Φ^* = O(1 / (t^2 b(t)))`, the damped velocity satisfies
`‖x'(t) + β ∇Φ_{λ(t)}(x(t))‖ = O(1 / t)`, and all four Section 3 energy terms are integrable on
`[t₀, ∞)` for every `a' ≥ 1`. -/
theorem fastRates_bigO_and_integrability {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 ≤ α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA6₀ : condA6_0 t₀ α β b) (hA9 : condA9 t₀ β a eps)
    (hIntT : condIntT t₀ eps) (hTbt : condTbt t₀ β a b)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let xStar := minNormMinimizer hconv hlsc hne
    let dx := derivWithin x (Ici t₀)
    (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) =O[atTop]
        (fun t ↦ 1 / (t ^ 2 * b t)) ∧
      (fun t ↦ ‖dx t + β • moreauGrad Φ (lam t) (x t)‖) =O[atTop] (fun t ↦ 1 / t) ∧
      IntegrableOn (fun t ↦ t * eps t * ‖x t - xStar‖ ^ 2) (Ici t₀) ∧
      IntegrableOn (fun t ↦ t * eps t * ‖x t‖ ^ 2) (Ici t₀) ∧
      IntegrableOn
        (fun t ↦ ((α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α)) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) (Ici t₀) ∧
      (∀ a' : ℝ, 1 ≤ a' →
        IntegrableOn
          (fun t ↦ ((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
            β ^ 2 * t + β * t ^ 2 * (b t - 1 / a')) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2)
          (Ici t₀)) := by
  intro xStar dx
  have hxStar_mem := minNormMinimizer_mem_argminSet hconv hlsc hne
  have hb_pos_t₀ : 0 < b t₀ :=
    lt_of_le_of_lt (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le) hTbt.2
  have hq_nn : 0 ≤ α - 1 := by linarith
  have ⟨L, hL⟩ := energyQ_exists_tendsto_of_q hΦ hconv hlsc hne ht₀ hβ ha hq_nn le_rfl
    hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
    hA9 hIntT hTbt (fun t ht ↦ by have := hA6₀ t ht; linarith) (by linarith) hsol
  obtain ⟨hac, _, hpost⟩ := energyQ_ac_and_ae_deriv_le (q := α - 1) hΦ hconv hlsc ht₀ hβ ha
    hxStar_mem hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_anti heps_diff hsol
  obtain ⟨M, _, hE_le⟩ := bddAbove_on_Ici_of_ac_tendsto hac hL
  obtain ⟨_, _, hdx_cont, hderiv_x, _, _, _, _, _, _, _, _, _⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  have hbdd_parts := (energyQ_bddBelow_on (q := α - 1) (xStar := xStar) (x := x) (dx := dx)
    hΦ hconv hlsc hne ht₀ hβ hq_nn le_rfl hlam_pos hb_mono heps_nonneg hTbt).1
  have hbigO_env :
      (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) =O[atTop]
        (fun t ↦ 1 / (t ^ 2 * b t)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * M, eventually_atTop.mpr ⟨max t₀ (2 * β / b t₀), fun t ht ↦ ?_⟩⟩
    have ht_ge : t₀ ≤ t := (le_max_left _ _).trans ht; have ht_pos : 0 < t := ht₀.trans_le ht_ge
    have hb_ge : b t₀ ≤ b t := hb_mono le_rfl ht_ge ht_ge
    have hb_pos : 0 < b t := hb_pos_t₀.trans_le hb_ge
    have h2β : 2 * β ≤ t * b t₀ := (div_le_iff₀ hb_pos_t₀).mp ((le_max_right _ _).trans ht)
    have hcoeff_lb : (1 / 2) * (t ^ 2 * b t) ≤ t ^ 2 * b t - β * ((α - 1) + 2 - α) * t := by
      have htb_le : β ≤ (1 / 2) * (t * b t) := by
        linarith [mul_le_mul_of_nonneg_left hb_ge ht_pos.le]
      nlinarith [mul_le_mul_of_nonneg_left
        (by linarith : t * b t - (1 / 2) * (t * b t) ≤ t * b t - β) ht_pos.le]
    have henv_nn : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
      sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht_ge) (x t))
    have hden_pos : 0 < t ^ 2 * b t := by positivity
    have hprod_le : (t ^ 2 * b t / 2) *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) ≤ M := by
      have htmp := (mul_le_mul_of_nonneg_right hcoeff_lb henv_nn).trans
        ((hbdd_parts t ht_ge).2.1.trans (hE_le t ht_ge))
      linarith [show (1 / 2) * (t ^ 2 * b t) * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) -
        optimalValue Φ) = (t ^ 2 * b t / 2) * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) -
        optimalValue Φ) by ring]
    rw [Real.norm_of_nonneg henv_nn, Real.norm_of_nonneg (one_div_nonneg.mpr hden_pos.le)]
    have hdiv_le := (le_div_iff₀' (half_pos hden_pos)).mpr hprod_le
    linarith [show M / ((t ^ 2 * b t) / 2) = 2 * M * (1 / (t ^ 2 * b t)) by ring]
  have hv_bdd : ∀ t ≥ t₀, ‖(α - 1) • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ≤
      Real.sqrt (2 * M) := fun t ht ↦ by
    have hsq_le : ‖(α - 1) • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 ≤
        2 * M := by linarith [(hbdd_parts t ht).1, hE_le t ht]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq_le
  have hq_pos : 0 < α - 1 := by linarith
  have hx_bdd := bounded_norm_sub_of_bounded_v hΦ hconv hlsc ht₀ hq_pos hβ hxStar_mem hlam_pos
    (Real.sqrt_nonneg _) hderiv_x hdx_cont hv_bdd
  set Rx : ℝ := ‖x t₀ - xStar‖ + Real.sqrt (2 * M) / (α - 1)
  have hbigO_vel : (fun t ↦ ‖dx t + β • moreauGrad Φ (lam t) (x t)‖) =O[atTop] (fun t ↦ 1 / t) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (2 * M) + (α - 1) * Rx, eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩⟩
    have ht_pos : 0 < t := ht₀.trans_le ht
    have htri : ‖t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ≤
        Real.sqrt (2 * M) + (α - 1) * Rx := by
      rw [show t • (dx t + β • moreauGrad Φ (lam t) (x t)) = ((α - 1) • (x t - xStar) + t •
        (dx t + β • moreauGrad Φ (lam t) (x t))) - (α - 1) • (x t - xStar) by abel]
      have hsub_le := norm_sub_le ((α - 1) • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t)
        (x t))) ((α - 1) • (x t - xStar))
      rw [norm_smul, Real.norm_of_nonneg hq_pos.le] at hsub_le
      nlinarith [hv_bdd t ht, hx_bdd t ht]
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, ← le_div_iff₀' ht_pos] at htri
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (one_div_nonneg.mpr ht_pos.le)]
    linarith [show (Real.sqrt (2 * M) + (α - 1) * Rx) / t =
      (Real.sqrt (2 * M) + (α - 1) * Rx) * (1 / t) by ring]
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hderiv_x t ht).continuousWithinAt
  have heps_cont := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  have hg_cont := continuousOn_moreauGrad_comp hΦ hconv hlsc hlam_pos hlam_diff hx_cont
  have henv_cont := continuousOn_moreauEnvelope_sub hΦ hconv hlsc hlam_pos hlam_mono hlam_diff
    hdx_cont hderiv_x (phiStar := optimalValue Φ)
  have hint_eps_sub : IntegrableOn (fun t ↦ t * eps t * ‖x t - xStar‖ ^ 2) (Ici t₀) := by
    refine integrableOn_Ici_of_tail_le le_rfl (fun c d hc hcd ↦
      intervalIntegrable_of_continuousOn ((continuousOn_id.mul heps_cont).mul
        ((hx_cont.sub continuousOn_const).norm.pow 2)) hc hcd)
      ?_ (hIntT.const_mul (Rx ^ 2))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hsq : ‖x t - xStar‖ ^ 2 ≤ Rx ^ 2 := by nlinarith [norm_nonneg (x t - xStar), hx_bdd t ht]
    refine ⟨mul_nonneg (mul_nonneg (ht₀.trans_le ht).le (heps_nonneg t ht)) (sq_nonneg _), ?_⟩
    nlinarith [mul_nonneg (ht₀.trans_le ht).le (heps_nonneg t ht)]
  set Rx0 : ℝ := Rx + ‖xStar‖
  have hint_eps_x : IntegrableOn (fun t ↦ t * eps t * ‖x t‖ ^ 2) (Ici t₀) := by
    refine integrableOn_Ici_of_tail_le le_rfl (fun c d hc hcd ↦
      intervalIntegrable_of_continuousOn ((continuousOn_id.mul heps_cont).mul
        (hx_cont.norm.pow 2)) hc hcd)
      ?_ (hIntT.const_mul (Rx0 ^ 2))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hnx : ‖x t‖ ≤ Rx0 := by simpa only [sub_add_cancel] using
      (norm_add_le (x t - xStar) xStar).trans (add_le_add (hx_bdd t ht) le_rfl)
    have hsq : ‖x t‖ ^ 2 ≤ Rx0 ^ 2 := by nlinarith [norm_nonneg (x t)]
    refine ⟨mul_nonneg (mul_nonneg (ht₀.trans_le ht).le (heps_nonneg t ht)) (sq_nonneg _), ?_⟩
    nlinarith [mul_nonneg (ht₀.trans_le ht).le (heps_nonneg t ht)]
  set T₁ : ℝ := max t₀ (β / (b t₀ - 1 / a))
  have hT₁_ge : t₀ ≤ T₁ := le_max_left _ _
  set g_phi : ℝ → ℝ := fun t ↦
    ((α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α)) *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)
  set g_lam : ℝ → ℝ := fun t ↦ ((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
    β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2
  have hg_phi_loc : ∀ c d, t₀ ≤ c → c ≤ d → IntervalIntegrable g_phi volume c d :=
    fun c d hc hcd ↦ by
    have hterm1 := intervalIntegrable_of_continuousOn
      ((((continuousOn_const (c := α - 3).mul continuousOn_id).mul hb_cont).add
        (continuousOn_const (c := β * (2 - α)))).mul henv_cont) hc hcd
    have hterm2 := intervalIntegrable_mul_derivWithin hb_mono hb_diff
      ((continuousOn_id.pow 2).mul henv_cont) hc hcd
    exact (hterm1.sub hterm2).congr fun t _ ↦ by
      dsimp only [g_phi]
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, id_eq]
      ring
  have hg_lam_loc : ∀ a' c d : ℝ, t₀ ≤ c → c ≤ d →
      IntervalIntegrable (fun t ↦ ((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
        β ^ 2 * t + β * t ^ 2 * (b t - 1 / a')) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2)
        volume c d := fun a' c d hc hcd ↦ by
    have hterm1 := intervalIntegrable_mul_derivWithin hlam_mono hlam_diff
      ((((((continuousOn_id.pow 2).mul hb_cont).sub
        ((continuousOn_const (c := β)).mul continuousOn_id)).div_const 2)).mul
        (hg_cont.norm.pow 2)) hc hcd
    have hterm2 := intervalIntegrable_of_continuousOn
      (((((continuousOn_const (c := β ^ 2)).mul continuousOn_id).neg).add
        (((continuousOn_const (c := β)).mul (continuousOn_id.pow 2)).mul
          (hb_cont.sub (continuousOn_const (c := 1 / a'))))).mul (hg_cont.norm.pow 2))
      hc hcd
    exact (hterm1.add hterm2).congr fun t _ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, id_eq]
      ring
  have hbdd_T₁ : BddBelow (energyQ Φ α β (α - 1) (optimalValue Φ) lam b eps xStar x dx '' Ici T₁) :=
    (energyQ_bddBelow_on (q := α - 1) (xStar := xStar) (x := x) (dx := dx)
      hΦ hconv hlsc hne ht₀ hβ hq_nn le_rfl hlam_pos hb_mono heps_nonneg hTbt).2.mono
      (image_mono (Ici_subset_Ici.mpr hT₁_ge))
  have hterm_nn : ∀ᵐ t ∂volume.restrict (Ici T₁), 0 ≤ g_phi t ∧ 0 ≤ g_lam t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht_ge : t₀ ≤ t := hT₁_ge.trans ht
    have h1 := mul_nonneg (hA6₀ t ht_ge)
      (sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht_ge) (x t)))
    have h2 := mul_nonneg (energyQ_coeff_nonneg_of_condTbt (α := α) (q := α - 1) ht₀ hβ le_rfl
      hlam_mono hb_mono hTbt t ht).2 (sq_nonneg ‖moreauGrad Φ (lam t) (x t)‖)
    rw [show α - 1 + 2 - α = 1 by ring, mul_one] at h2
    exact ⟨h1, h2⟩
  have hsum_int : IntegrableOn (fun t ↦ g_phi t + g_lam t) (Ici t₀) := by
    have hh_int : IntegrableOn (fun t ↦ (α - 1) * t * (eps t / 2) * ‖xStar‖ ^ 2) (Ici t₀) :=
      IntegrableOn.congr_fun (hIntT.const_mul ((α - 1) * ‖xStar‖ ^ 2 / 2))
        (fun t _ ↦ by ring) measurableSet_Ici
    refine integrableOn_ae_bound_of_energyQ hT₁_ge hac hbdd_T₁
      (fun c d hc hcd ↦ (hg_phi_loc c d hc hcd).add (hg_lam_loc a c d hc hcd)) ?_ hh_int ?_
    · filter_upwards [hterm_nn] with t ⟨h1, h2⟩; exact add_nonneg h1 h2
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT₁_ge)
        (hpost hq_nn hTbt.1), ae_restrict_mem measurableSet_Ici] with t hle ht
      have ht_ge : t₀ ≤ t := hT₁_ge.trans ht; have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have hp4 := mul_nonpos_of_nonpos_of_nonneg
        (eps_deriv_coeff_nonpos hA9 heps_nonneg (by linarith : (2 : ℝ) ≤ α - 1) ht_pos ht_ge)
        (sq_nonneg ‖x t‖)
      have hp5 : 0 ≤ (α - 1) * t * (eps t / 2) * ‖x t - xStar‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hq_nn ht_pos.le) (by linarith [heps_nonneg t ht_ge]))
          (sq_nonneg _)
      dsimp only [g_phi, g_lam]
      have hw : t ^ 2 * b t - β * (α - 1 + 2 - α) * t = t ^ 2 * b t - β * t := by ring
      have hdx_le : (α - 1 + 1 - α) * t * ‖dx t‖ ^ 2 = 0 := by ring
      linarith
  have hint_phi : IntegrableOn g_phi (Ici t₀) := by
    refine integrableOn_Ici_of_tail_le hT₁_ge hg_phi_loc ?_ hsum_int
    filter_upwards [hterm_nn] with t ⟨h1, h2⟩; exact ⟨h1, le_add_of_nonneg_right h2⟩
  have hint_lam_a : IntegrableOn g_lam (Ici t₀) := by
    refine integrableOn_Ici_of_tail_le hT₁_ge (hg_lam_loc a) ?_ hsum_int
    filter_upwards [hterm_nn] with t ⟨h1, h2⟩; exact ⟨h2, le_add_of_nonneg_left h1⟩
  refine ⟨hbigO_env, hbigO_vel, hint_eps_sub, hint_eps_x, hint_phi, fun a' ha' ↦ ?_⟩
  by_cases hβ0 : β = 0
  · subst hβ0
    exact IntegrableOn.congr_fun hint_lam_a (fun t _ ↦ by dsimp only [g_lam]; ring)
      measurableSet_Ici
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hba_pos : 0 < b t₀ - 1 / a := sub_pos.mpr hTbt.2
    set T₂ : ℝ := max T₁ (2 * β / (b t₀ - 1 / a))
    have hT₂_ge : t₀ ≤ T₂ := hT₁_ge.trans (le_max_left _ _)
    set C : ℝ := 1 + 2 * |1 / a - 1 / a'| / (b t₀ - 1 / a)
    have hlam'_T₂ : IntegrableOn
        (fun t ↦ ((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
          β ^ 2 * t + β * t ^ 2 * (b t - 1 / a')) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2)
        (Ici T₂) := by
      refine ((hint_lam_a.mono_set (Ici_subset_Ici.mpr hT₂_ge)).const_mul C).mono'
        (aestronglyMeasurable_of_intervalIntegrable_Ici hT₂_ge (hg_lam_loc a')) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
      have ht_ge : t₀ ≤ t := hT₁_ge.trans ht_T₁; have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have h2β : 2 * β ≤ t * (b t₀ - 1 / a) :=
        (div_le_iff₀ hba_pos).mp ((le_max_right _ _).trans ht)
      have hcoeff_t := energyQ_coeff_nonneg_of_condTbt ht₀ hβ (q := α - 1) le_rfl hlam_mono hb_mono
        hTbt t ht_T₁
      have htb1 : 0 ≤ t ^ 2 * b t - β * t := by
        have := hcoeff_t.1; rw [show α - 1 + 2 - α = 1 by ring, mul_one] at this; exact this
      have hbt_sub : b t₀ - 1 / a ≤ b t - 1 / a := by linarith [hb_mono le_rfl ht_ge ht_ge]
      have hca_lb : (β * (b t₀ - 1 / a) / 2) * t ^ 2 ≤ (t ^ 2 * b t - β * t) *
          (derivWithin lam (Ici t₀) t / 2) - β ^ 2 * t + β * t ^ 2 * (b t - 1 / a) := by
        have h1 := mul_nonneg htb1
          (div_nonneg (monotoneOn_derivWithin_nonneg hlam_mono t) zero_le_two)
        have hmul := mul_le_mul_of_nonneg_left h2β (mul_nonneg hβ_pos.le ht_pos.le)
        nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hbt_sub)
          (mul_nonneg hβ_pos.le (sq_nonneg t))]
      have hcoeff_eq : |β * t ^ 2 * (1 / a - 1 / a')| =
          (2 * |1 / a - 1 / a'| / (b t₀ - 1 / a)) * ((β * (b t₀ - 1 / a) / 2) * t ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hβ_pos.le, abs_of_nonneg (sq_nonneg t),
          show (2 * |1 / a - 1 / a'| / (b t₀ - 1 / a)) * ((β * (b t₀ - 1 / a) / 2) * t ^ 2) =
            (|1 / a - 1 / a'| * β * t ^ 2) * ((b t₀ - 1 / a) / (b t₀ - 1 / a)) by ring,
          div_self hba_pos.ne', mul_one]
        ring
      have hdiff_le := hcoeff_eq ▸ mul_le_mul_of_nonneg_left hca_lb (by positivity :
        0 ≤ 2 * |1 / a - 1 / a'| / (b t₀ - 1 / a))
      have hca_nn : 0 ≤ (t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
          β ^ 2 * t + β * t ^ 2 * (b t - 1 / a) := by
        have := hcoeff_t.2; rw [show α - 1 + 2 - α = 1 by ring, mul_one] at this; exact this
      have habs_c : |((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
          β ^ 2 * t + β * t ^ 2 * (b t - 1 / a'))| ≤ C * ((t ^ 2 * b t - β * t) *
          (derivWithin lam (Ici t₀) t / 2) - β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) := by
        have hadd := abs_add_le ((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
          β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) (β * t ^ 2 * (1 / a - 1 / a'))
        rw [abs_of_nonneg hca_nn] at hadd
        have hc_eq : ((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
            β ^ 2 * t + β * t ^ 2 * (b t - 1 / a')) = ((t ^ 2 * b t - β * t) *
            (derivWithin lam (Ici t₀) t / 2) - β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) +
            β * t ^ 2 * (1 / a - 1 / a') := by ring
        rw [hc_eq]; dsimp only [C]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖moreauGrad Φ (lam t) (x t)‖)]
      refine (mul_le_mul_of_nonneg_right habs_c (sq_nonneg _)).trans_eq ?_
      dsimp only [g_lam]; ring
    exact integrableOn_Ici_of_Icc_and_Ici hT₂_ge (hg_lam_loc a' t₀ T₂ le_rfl hT₂_ge) hlam'_T₂

/-- Under `α > 3` and `\eqref{A_6}` (with witness `δ ∈ (0, α - 3)`), `\eqref{A_9}`,
`\eqref{integrability_T}`, and `\eqref{tbt}`, the Section 3 Lyapunov energy `energyQ` converges to
a finite limit as `t → +∞` for every `q ∈ [α - 1 - δ, α - 1]`. -/
theorem exists_tendsto_energyQ {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hIntT : condIntT t₀ eps) (hTbt : condTbt t₀ β a b)
    (hA6 : condA6 t₀ α β b)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let xStar := minNormMinimizer hconv hlsc hne
    let dx := derivWithin x (Ici t₀)
    ∃ δ ∈ Ioo 0 (α - 3),
      (∀ t ≥ t₀, δ * t * b t ≤ (α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t +
        β * (2 - α)) ∧
      ∀ q ∈ Icc (α - 1 - δ) (α - 1),
        ∃ L : ℝ, Tendsto (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx)
          atTop (𝓝 L) := by
  intro xStar dx
  have hα3 : 0 < α - 3 := sub_pos.mpr hα
  rw [condA6_iff] at hA6; obtain ⟨δ, hδ, hA6_δ⟩ := hA6
  refine ⟨δ, hδ, hA6_δ, fun q hq ↦ ?_⟩
  have hb_nn : ∀ t ≥ t₀, 0 ≤ b t := fun t ht ↦
    (lt_of_le_of_lt (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le) hTbt.2).le.trans
      (hb_mono le_rfl ht ht)
  have hcoeff_phi : ∀ t ≥ t₀,
      ((2 - q) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (2 - α)) ≤ 0 := fun t ht ↦ by
    have htb_nn : 0 ≤ t * b t := mul_nonneg (ht₀.trans_le ht).le (hb_nn t ht)
    have hδ_le := mul_le_mul_of_nonneg_right (by linarith [hq.1] : 2 - q ≤ 3 - α + δ) htb_nn
    linarith [hA6_δ t ht]
  exact energyQ_exists_tendsto_of_q hΦ hconv hlsc hne ht₀ hβ ha (by linarith [hα3, hδ.2, hq.1])
    hq.2 hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
    hA9 hIntT hTbt hcoeff_phi (by linarith [hα3, hδ.2, hq.1]) hsol

/-- Second part of Theorem `Th_0` (Section 3, lines 341–348): under `α > 3` and `\eqref{A_6}`,
`\eqref{A_9}`, `\eqref{integrability_T}`, `\eqref{tbt}`, the trajectory `x` is bounded on
`[t₀, ∞)`, and both `t ‖x'(t)‖^2` and `t b(t) (Φ_{λ(t)}(x(t)) - Φ^*)` belong to
`L^1([t₀, ∞))`. -/
theorem fastRates_extra_integrability {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hIntT : condIntT t₀ eps) (hTbt : condTbt t₀ β a b)
    (hA6 : condA6 t₀ α β b)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let dx := derivWithin x (Ici t₀)
    Bornology.IsBounded (x '' Ici t₀) ∧
      IntegrableOn (fun t ↦ t * ‖dx t‖ ^ 2) (Ici t₀) ∧
      IntegrableOn
        (fun t ↦ t * b t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ))
        (Ici t₀) := by
  intro dx
  have hxStar_mem := minNormMinimizer_mem_argminSet hconv hlsc hne
  set xStar := minNormMinimizer hconv hlsc hne
  have hb_pos_t₀ : 0 < b t₀ :=
    lt_of_le_of_lt (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le) hTbt.2
  have hb_nonneg : ∀ t ≥ t₀, 0 ≤ b t := fun t ht ↦ hb_pos_t₀.le.trans (hb_mono le_rfl ht ht)
  obtain ⟨δ, hδ, hA6_δ, hlim_q⟩ := exists_tendsto_energyQ hΦ hconv hlsc hne ht₀ hα hβ ha
    hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
    hA9 hIntT hTbt hA6 hsol
  set q := α - 1 - δ; have ⟨L, hL⟩ := hlim_q q ⟨le_rfl, by linarith [hδ.1]⟩
  have hq_gt2 : 2 < q := by linarith [hδ.2]
  have hq_nn : 0 ≤ q := by linarith
  have hq_ub : q ≤ α - 1 := by linarith [hδ.1]
  obtain ⟨hac, _, hpost⟩ := energyQ_ac_and_ae_deriv_le (q := q) hΦ hconv hlsc ht₀ hβ ha
    hxStar_mem hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_anti heps_diff hsol
  obtain ⟨M, _, hE_le⟩ := bddAbove_on_Ici_of_ac_tendsto hac hL
  have hbdd_parts := energyQ_bddBelow_on (q := q) (xStar := xStar) (x := x) (dx := dx)
    hΦ hconv hlsc hne ht₀ hβ hq_nn hq_ub hlam_pos hb_mono heps_nonneg hTbt
  have hc4_pos : 0 < q * (α - 1 - q) / 2 := by
    rw [show α - 1 - q = δ by ring]; exact div_pos (mul_pos (by linarith) hδ.1) zero_lt_two
  have hx_bdd : Bornology.IsBounded (x '' Ici t₀) := by
    rw [Metric.isBounded_iff]
    set R : ℝ := Real.sqrt (M / (q * (α - 1 - q) / 2))
    refine ⟨2 * R, fun y hy z hz ↦ ?_⟩
    obtain ⟨ty, hty, rfl⟩ := hy; obtain ⟨tz, htz, rfl⟩ := hz
    have hle : ∀ t ≥ t₀, ‖x t - xStar‖ ≤ R := fun t ht ↦ by
      have hsq : ‖x t - xStar‖ ^ 2 ≤ M / (q * (α - 1 - q) / 2) := by
        rw [le_div_iff₀' hc4_pos]; exact (hbdd_parts.1 t ht).2.2.trans (hE_le t ht)
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
    calc dist (x ty) (x tz) = ‖(x ty - xStar) - (x tz - xStar)‖ := by
          rw [dist_eq_norm, sub_sub_sub_cancel_right]
      _ ≤ ‖x ty - xStar‖ + ‖x tz - xStar‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hle ty hty, hle tz htz]
  obtain ⟨_, _, hdx_cont, hderiv_x, _, _, _, _, _, _, _, _, _⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  set T₁ : ℝ := max t₀ (β / (b t₀ - 1 / a))
  have hT₁_ge : t₀ ≤ T₁ := le_max_left _ _
  have hbdd_T₁ : BddBelow (energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx '' Ici T₁) :=
    hbdd_parts.2.mono (image_mono (Ici_subset_Ici.mpr hT₁_ge))
  have hint_δdx : IntegrableOn (fun t ↦ δ * t * ‖dx t‖ ^ 2) (Ici t₀) := by
    have hh_int : IntegrableOn (fun t ↦ q * t * (eps t / 2) * ‖xStar‖ ^ 2) (Ici t₀) :=
      IntegrableOn.congr_fun (hIntT.const_mul (q * ‖xStar‖ ^ 2 / 2))
        (fun t _ ↦ by ring) measurableSet_Ici
    refine integrableOn_ae_bound_of_energyQ hT₁_ge hac hbdd_T₁
      (fun c d hc hcd ↦ intervalIntegrable_of_continuousOn
        ((continuousOn_const.mul continuousOn_id).mul (hdx_cont.norm.pow 2)) hc hcd) ?_ hh_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact mul_nonneg (mul_nonneg hδ.1.le (ht₀.trans_le (hT₁_ge.trans ht)).le) (sq_nonneg _)
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT₁_ge)
        (hpost hq_nn hTbt.1), ae_restrict_mem measurableSet_Ici] with t hle ht
      have ht_ge : t₀ ≤ t := hT₁_ge.trans ht; have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have hc1 : (2 - q) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (2 - α) ≤ 0 := by
        rw [show (2 - q) = (3 - α + δ) by dsimp only [q]; ring]; linarith [hA6_δ t ht_ge]
      have henv_nn : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
        sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht_ge) (x t))
      have hp1 := mul_nonpos_of_nonpos_of_nonneg hc1 henv_nn
      have hp3 := mul_nonneg
        (energyQ_coeff_nonneg_of_condTbt ht₀ hβ hq_ub hlam_mono hb_mono hTbt t ht).2
        (sq_nonneg ‖moreauGrad Φ (lam t) (x t)‖)
      have hp4 := mul_nonpos_of_nonpos_of_nonneg
        (eps_deriv_coeff_nonpos hA9 heps_nonneg hq_gt2.le ht_pos ht_ge) (sq_nonneg ‖x t‖)
      have hp5 : 0 ≤ q * t * (eps t / 2) * ‖x t - xStar‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hq_nn ht_pos.le) (by linarith [heps_nonneg t ht_ge]))
          (sq_nonneg _)
      have hqdx : (q + 1 - α) * t * ‖dx t‖ ^ 2 = -(δ * t * ‖dx t‖ ^ 2) := by
        dsimp only [q]; ring
      dsimp only [dx] at hle ⊢; linarith
  have hint_dx : IntegrableOn (fun t ↦ t * ‖dx t‖ ^ 2) (Ici t₀) :=
    IntegrableOn.congr_fun (hint_δdx.const_mul δ⁻¹)
      (fun t _ ↦ by field_simp [hδ.1.ne']) measurableSet_Ici
  have hint_phi_A6₀ := (fastRates_bigO_and_integrability hΦ hconv hlsc hne ht₀ hα.le hβ ha
    hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
    (condA6_imp_condA6_0 ht₀ hb_nonneg hA6) hA9 hIntT hTbt hsol).2.2.2.2.1
  have henv_cont := continuousOn_moreauEnvelope_sub hΦ hconv hlsc hlam_pos hlam_mono hlam_diff
    hdx_cont hderiv_x (phiStar := optimalValue Φ)
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  have hint_δtb : IntegrableOn (fun t ↦ δ * (t * b t *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ))) (Ici t₀) := by
    refine integrableOn_Ici_of_tail_le le_rfl (fun c d hc hcd ↦
      (intervalIntegrable_of_continuousOn ((continuousOn_id.mul hb_cont).mul henv_cont) hc
        hcd).const_mul δ) ?_ hint_phi_A6₀
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have henv_nn : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
      sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht) (x t))
    refine ⟨mul_nonneg hδ.1.le (mul_nonneg (mul_nonneg (ht₀.trans_le ht).le (hb_nonneg t ht))
      henv_nn), ?_⟩
    linarith [mul_le_mul_of_nonneg_right (hA6_δ t ht) henv_nn]
  have hint_tb : IntegrableOn (fun t ↦ t * b t *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) (Ici t₀) :=
    IntegrableOn.congr_fun (hint_δtb.const_mul δ⁻¹)
      (fun t _ ↦ by field_simp [hδ.1.ne']) measurableSet_Ici
  exact ⟨hx_bdd, hint_dx, hint_tb⟩

end Th0Section

end Papers.arxiv_2207_12023
