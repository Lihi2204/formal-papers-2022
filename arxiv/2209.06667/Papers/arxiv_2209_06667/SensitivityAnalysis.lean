module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Elias, Klemens Fellner, Peter Hofer,
   Monika Oberer, Renate Schreiber, Rudolf Zechner, "The potential roles of transacylation in
   intracellular lipolysis and related QSSA approximations", arXiv:2209.06667 (v1),
   https://arxiv.org/abs/2209.06667. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06667.QssaSensitivity

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Basic

/-!
# Full-System `κ`-Sensitivity Analysis and Opposite-Sign Disagreement Theorem

This module formalizes under standard Lean axioms the full four-species `κ`-sensitivity ODE system,
its conservation laws and global well-posedness, genuine `κ`-differentiability of `lipolysisSol*`,
and the headline opposite-sign monoacylglycerol (MG) `κ`-sensitivity disagreement theorem from
Section 6 of Elias, Fellner, Hofer, Oberer, Schreiber, and Zechner (`arXiv:2209.06667v1`,
lines 1682–1759).

## Main declarations

- `Papers.arxiv_2209_06667.IsFullKappaSensitivitySolution`,
  `Papers.arxiv_2209_06667.full_sensitivity_conservation`,
  `Papers.arxiv_2209_06667.existsUnique_fullKappaSensitivitySolution`,
  `Papers.arxiv_2209_06667.fullSensS`, `Papers.arxiv_2209_06667.fullSensQ`,
  `Papers.arxiv_2209_06667.fullSensP`, `Papers.arxiv_2209_06667.fullSensF`,
  `Papers.arxiv_2209_06667.isFullKappaSensitivitySolution_fullSens`: full four-species
  `κ`-sensitivity ODE system, exact glycerol and fatty-acid conservation laws, and global
  well-posedness on `[0, ∞)`.
- `Papers.arxiv_2209_06667.hasDerivWithinAt_lipolysisSol_kappa`,
  `Papers.arxiv_2209_06667.hasDerivAt_lipolysisSol_kappa`: genuine `κ`-differentiability of all
  four species of the full lipolysis flow `lipolysisSol*`.
- `Papers.arxiv_2209_06667.opposite_sign_mg_kappa_sensitivity`,
  `Papers.arxiv_2209_06667.opposite_sign_mg_kappa_sensitivity_benchmark`: opposite-sign MG
  `κ`-sensitivity disagreement on `(0, δ)` between the full lipolysis system (`d p / d κ > 0`) and
  the zero-order QSSA system (`d p̃ / d κ < 0`), together with benchmark instantiation at
  `L = 1, K = 1, κ = 16` across `V ∈ {1 / 10, 1, 2, 10}`.

## Source correspondence

- `ArXiv.tex`, Section 6 (`\eqref{eq:03}`, lines 1682–1759):
  `IsFullKappaSensitivitySolution`, `full_sensitivity_conservation`,
  `existsUnique_fullKappaSensitivitySolution`, `fullSensS`, `fullSensQ`, `fullSensP`, `fullSensF`,
  `hasDerivWithinAt_lipolysisSol_kappa`, `hasDerivAt_lipolysisSol_kappa`,
  `opposite_sign_mg_kappa_sensitivity`, `opposite_sign_mg_kappa_sensitivity_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2209_06667

private lemma gronwallBound_zero_le {A ε t T : ℝ}
    (hA : 0 < A) (hε : 0 ≤ ε) (htT : t ≤ T) :
    gronwallBound 0 A ε t ≤ (ε / A) * (Real.exp (A * T) - 1) := by
  rw [gronwallBound_of_K_ne_0 hA.ne']
  dsimp only; rw [zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hA.le)]) (div_nonneg hε hA.le)

private lemma nhdsWithin_Icc_kappa_mem {κ κ_lo κ_hi : ℝ}
    (hκ : 0 ≤ κ) (hlo : κ_lo = κ / 2) (hhi : κ_hi = κ + 1) :
    Icc κ_lo κ_hi ∈ 𝓝[Ici 0] κ := by
  subst hlo hhi
  rcases eq_or_lt_of_le hκ with rfl | _
  · rw [zero_div, zero_add]
    exact mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds zero_lt_one))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  · exact nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))

private lemma hasDerivWithinAt_of_quad_bound {f : ℝ → ℝ} {κ df κ_lo κ_hi C : ℝ}
    (hmem : Icc κ_lo κ_hi ∈ 𝓝[Ici 0] κ)
    (hquad : ∀ κ' ∈ Icc κ_lo κ_hi, |f κ' - f κ - (κ' - κ) * df| ≤ C * (κ' - κ) ^ 2) :
    HasDerivWithinAt f df (Ici 0) κ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ κ' in 𝓝[Ici 0 \ {κ}] κ, ‖slope f κ κ' - df‖ ≤ C * |κ' - κ| := by
    filter_upwards [nhdsWithin_mono κ sdiff_subset hmem, self_mem_nhdsWithin]
      with κ' hκ' (hdiff : κ' ∈ Ici 0 \ {κ})
    have hne : κ' - κ ≠ 0 := sub_ne_zero.mpr hdiff.2
    rw [Real.norm_eq_abs, slope_def_field,
      show (f κ' - f κ) / (κ' - κ) - df = (f κ' - f κ - (κ' - κ) * df) / (κ' - κ) by
        field_simp [hne], abs_div]
    calc |f κ' - f κ - (κ' - κ) * df| / |κ' - κ|
      _ ≤ (C * (κ' - κ) ^ 2) / |κ' - κ| := div_le_div_of_nonneg_right (hquad κ' hκ') (abs_nonneg _)
      _ = C * |κ' - κ| := by
          rw [← sq_abs (κ' - κ), sq, mul_div_assoc]; field_simp [abs_ne_zero.mpr hne]
  have hlim : Tendsto (fun κ' ↦ C * |κ' - κ|) (𝓝[Ici 0 \ {κ}] κ) (𝓝 0) := by
    have h0 : Tendsto (fun κ' ↦ C * |κ' - κ|) (𝓝 κ) (𝓝 (C * |κ - κ|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto κ
    simp only [sub_self, abs_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hlim)

/-! ## Full Lipolysis `κ`-Sensitivity ODE, `κ`-Derivatives, and Opposite-Sign MG Theorem -/

/-- Solution predicate on `[0, ∞)` for the full four-species lipolysis `κ`-sensitivity ODE system
subject to homogeneous initial conditions at `t = 0`. -/
def IsFullKappaSensitivitySolution (K L V κ : ℝ)
    (s q sSens qSens pSens fSens : ℝ → ℝ) : Prop :=
  sSens 0 = 0 ∧ qSens 0 = 0 ∧ pSens 0 = 0 ∧ fSens 0 = 0 ∧
  ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt sSens
      (-m1Deriv K (s t) * sSens t + V * q t ^ 2 + 2 * V * κ * q t * qSens t) (Ici 0) t ∧
    HasDerivWithinAt qSens
      (L * (m1Deriv K (s t) * sSens t - 2 * V * q t ^ 2 -
        V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * qSens t)) (Ici 0) t ∧
    HasDerivWithinAt pSens
      (V * (q t ^ 2 + (1 / (1 + q t) ^ 2 + 2 * κ * q t) * qSens t)) (Ici 0) t ∧
    HasDerivWithinAt fSens
      (m1Deriv K (s t) * sSens t + V * (1 / (1 + q t) ^ 2) * qSens t) (Ici 0) t

/-- Defining equality for `IsFullKappaSensitivitySolution`. -/
theorem isFullKappaSensitivitySolution_def (K L V κ : ℝ)
    (s q sSens qSens pSens fSens : ℝ → ℝ) :
    IsFullKappaSensitivitySolution K L V κ s q sSens qSens pSens fSens =
      (sSens 0 = 0 ∧ qSens 0 = 0 ∧ pSens 0 = 0 ∧ fSens 0 = 0 ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt sSens
            (-m1Deriv K (s t) * sSens t + V * q t ^ 2 + 2 * V * κ * q t * qSens t)
            (Ici 0) t ∧
          HasDerivWithinAt qSens
            (L * (m1Deriv K (s t) * sSens t - 2 * V * q t ^ 2 -
              V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * qSens t)) (Ici 0) t ∧
          HasDerivWithinAt pSens
            (V * (q t ^ 2 + (1 / (1 + q t) ^ 2 + 2 * κ * q t) * qSens t)) (Ici 0) t ∧
          HasDerivWithinAt fSens
            (m1Deriv K (s t) * sSens t + V * (1 / (1 + q t) ^ 2) * qSens t) (Ici 0) t) := rfl

@[simp, grind =]
theorem isFullKappaSensitivitySolution_iff {K L V κ : ℝ}
    {s q sSens qSens pSens fSens : ℝ → ℝ} :
    IsFullKappaSensitivitySolution K L V κ s q sSens qSens pSens fSens ↔
      (sSens 0 = 0 ∧ qSens 0 = 0 ∧ pSens 0 = 0 ∧ fSens 0 = 0 ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt sSens
            (-m1Deriv K (s t) * sSens t + V * q t ^ 2 + 2 * V * κ * q t * qSens t)
            (Ici 0) t ∧
          HasDerivWithinAt qSens
            (L * (m1Deriv K (s t) * sSens t - 2 * V * q t ^ 2 -
              V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * qSens t)) (Ici 0) t ∧
          HasDerivWithinAt pSens
            (V * (q t ^ 2 + (1 / (1 + q t) ^ 2 + 2 * κ * q t) * qSens t)) (Ici 0) t ∧
          HasDerivWithinAt fSens
            (m1Deriv K (s t) * sSens t + V * (1 / (1 + q t) ^ 2) * qSens t) (Ici 0) t) := Iff.rfl

/-- Exact glycerol and fatty-acid conservation laws for the full `κ`-sensitivity system:
`sSens t + qSens t / L + pSens t = 0` and
`3 * sSens t + 2 * qSens t / L + pSens t + fSens t = 0`. -/
theorem full_sensitivity_conservation {K L V κ : ℝ} {s q sSens qSens pSens fSens : ℝ → ℝ}
    (hL : 0 < L) (hsol : IsFullKappaSensitivitySolution K L V κ s q sSens qSens pSens fSens)
    {t : ℝ} (ht : 0 ≤ t) :
    sSens t + qSens t / L + pSens t = 0 ∧
    3 * sSens t + 2 * qSens t / L + pSens t + fSens t = 0 := by
  obtain ⟨hs0, hq0, hp0, hf0, hderiv⟩ := hsol
  refine ⟨?_, ?_⟩
  · have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero
        (g := fun τ ↦ sSens τ + qSens τ / L + pSens τ) (fun τ hτ ↦ by
      obtain ⟨ds, dq, dp, _⟩ := hderiv τ hτ
      exact ((ds.add (dq.div_const L)).add dp).congr_deriv (by field_simp [hL.ne']; ring)) ht
    simpa [hs0, hq0, hp0] using hconst
  · have hconst := eq_zero_on_Ici_of_hasDerivWithinAt_zero
        (g := fun τ ↦ 3 * sSens τ + 2 * qSens τ / L + pSens τ + fSens τ) (fun τ hτ ↦ by
      obtain ⟨ds, dq, dp, df⟩ := hderiv τ hτ
      exact ((((ds.const_mul 3).add ((dq.const_mul 2).div_const L)).add dp).add df).congr_deriv
        (by field_simp [hL.ne']; ring)) ht
    simpa [hs0, hq0, hp0, hf0] using hconst

private noncomputable def fullSensSQField (K L V κ q₀ : ℝ) (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  let s := lipolysisSolS K L V κ q₀ t; let q := lipolysisSolQ K L V κ q₀ t;
  (-m1Deriv K s * u.1 + V * q ^ 2 + 2 * V * κ * q * u.2,
   L * (m1Deriv K s * u.1 - 2 * V * q ^ 2 - V * (1 / (1 + q) ^ 2 + 4 * κ * q) * u.2))

/-- Global existence and uniqueness on `[0, ∞)` for the full four-species `κ`-sensitivity ODE
system along `(lipolysisSolS K L V κ q₀, lipolysisSolQ K L V κ q₀)`. -/
theorem existsUnique_fullKappaSensitivitySolution {K L V κ q₀ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀) :
    ∃ sSens qSens pSens fSens : ℝ → ℝ,
      IsFullKappaSensitivitySolution K L V κ
        (lipolysisSolS K L V κ q₀) (lipolysisSolQ K L V κ q₀) sSens qSens pSens fSens ∧
      ∀ sSens' qSens' pSens' fSens' : ℝ → ℝ,
        IsFullKappaSensitivitySolution K L V κ
          (lipolysisSolS K L V κ q₀) (lipolysisSolQ K L V κ q₀) sSens' qSens' pSens' fSens' →
        EqOn sSens' sSens (Ici 0) ∧ EqOn qSens' qSens (Ici 0) ∧
        EqOn pSens' pSens (Ici 0) ∧ EqOn fSens' fSens (Ici 0) := by
  obtain ⟨hcan, hs0, hq0, hp0, hf0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ hq₀
  let s := lipolysisSolS K L V κ q₀; let q := lipolysisSolQ K L V κ q₀
  have hsq := hcan.toSQSubsystem
  have hbd : ∀ t ∈ Ici (0 : ℝ), (0 ≤ s t ∧ s t ≤ 1 + 2 * q₀ / (3 * L)) ∧
      (0 ≤ q t ∧ q t ≤ L + q₀) := fun t ht ↦ by
    simpa [s, q, hq0] using hcan.explicit_bounds hK hL hV hκ hs0 (by linarith [hq0]) ht
  let qMax : ℝ := L + q₀
  let Lip : ℝ := max (1 / K + 2 * V * κ * qMax) (L * (1 / K + V * (1 + 4 * κ * qMax)))
  have hLip_nn : 0 ≤ Lip := by positivity
  let f := fullSensSQField K L V κ q₀
  have hf_cont : ∀ u : ℝ × ℝ, ContinuousOn (fun t ↦ f t u) (Ici 0) := fun u ↦ by
    have hm1d_c : ContinuousOn (fun t ↦ m1Deriv K (s t)) (Ici 0) := fun t ht ↦
      (hasDerivAt_m1Deriv (by linarith [(hbd t ht).1.1])).continuousAt.comp_continuousWithinAt
        (hsq.continuousOn_s t ht)
    have h1q_c : ContinuousOn (fun t ↦ 1 / (1 + q t) ^ 2) (Ici 0) :=
      continuousOn_const.div ((continuousOn_const.add hsq.continuousOn_q).pow 2) fun t ht ↦
        (sq_pos_of_pos (by linarith [(hbd t ht).2.1])).ne'
    have h1 : ContinuousOn (fun t ↦ (f t u).1) (Ici 0) :=
      ((hm1d_c.neg.mul_const u.1).add ((hsq.continuousOn_q.pow 2).const_mul V)).add
        ((hsq.continuousOn_q.const_mul (2 * V * κ)).mul_const u.2)
    have h2 : ContinuousOn (fun t ↦ (f t u).2) (Ici 0) :=
      continuousOn_const.mul (((hm1d_c.mul_const u.1).sub
        ((hsq.continuousOn_q.pow 2).const_mul (2 * V))).sub
        (((h1q_c.add (hsq.continuousOn_q.const_mul (4 * κ))).const_mul V).mul_const u.2))
    exact h1.prodMk h2
  have hLip : ∀ t ∈ Ici (0 : ℝ), ∀ u v : ℝ × ℝ, ‖f t u - f t v‖ ≤ Lip * ‖u - v‖ := by
    intro t ht u v
    obtain ⟨⟨hs_nn, _⟩, ⟨hq_nn, hq_le⟩⟩ := hbd t ht
    have hm1d_nn : 0 ≤ m1Deriv K (s t) := (m1Deriv_pos hK (by linarith)).le
    have hm1d_le : m1Deriv K (s t) ≤ 1 / K := m1Deriv_le_inv_K hK hs_nn
    have h1q_nn : 0 ≤ 1 / (1 + q t) ^ 2 := by positivity
    have h1q_le : 1 / (1 + q t) ^ 2 ≤ 1 := div_le_one_of_le₀
      (one_le_pow₀ (by linarith) : 1 ≤ (1 + q t) ^ 2) (by positivity)
    have hc1 : |(f t u).1 - (f t v).1| ≤ (1 / K + 2 * V * κ * qMax) * ‖u - v‖ := by
      have hid : (f t u).1 - (f t v).1 =
          -m1Deriv K (s t) * (u.1 - v.1) + 2 * V * κ * q t * (u.2 - v.2) := by
        dsimp only [f, fullSensSQField]; ring
      rw [hid]
      have ha : |-m1Deriv K (s t) * (u.1 - v.1)| ≤ (1 / K) * ‖u - v‖ := by
        rw [abs_mul, abs_neg, abs_of_nonneg hm1d_nn]
        exact mul_le_mul hm1d_le (norm_fst_le (u - v)) (abs_nonneg _) (by positivity)
      have hb : |2 * V * κ * q t * (u.2 - v.2)| ≤ (2 * V * κ * qMax) * ‖u - v‖ := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * V * κ * q t by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by positivity))
          (norm_snd_le (u - v)) (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (by linarith)
    have hc2 : |(f t u).2 - (f t v).2| ≤
        L * (1 / K + V * (1 + 4 * κ * qMax)) * ‖u - v‖ := by
      have hid : (f t u).2 - (f t v).2 = L * (m1Deriv K (s t) * (u.1 - v.1) -
          V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * (u.2 - v.2)) := by
        dsimp only [f, fullSensSQField]; ring
      rw [hid, abs_mul, abs_of_pos hL]
      have ha : |m1Deriv K (s t) * (u.1 - v.1)| ≤ (1 / K) * ‖u - v‖ := by
        rw [abs_mul, abs_of_nonneg hm1d_nn]
        exact mul_le_mul hm1d_le (norm_fst_le (u - v)) (abs_nonneg _) (by positivity)
      have hb : |V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) * (u.2 - v.2)| ≤
          V * (1 + 4 * κ * qMax) * ‖u - v‖ := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ V * (1 / (1 + q t) ^ 2 + 4 * κ * q t) by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (add_le_add h1q_le (mul_le_mul_of_nonneg_left hq_le (by positivity))) hV.le)
          (norm_snd_le (u - v)) (abs_nonneg _) (by positivity)
      have hsub := (abs_sub _ _).trans (add_le_add ha hb)
      exact (mul_le_mul_of_nonneg_left hsub hL.le).trans_eq (by ring)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (hc1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (hc2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  obtain ⟨u, hu⟩ := ODE.exists_isGlobalODESolutionIci (f := f) (L := fun _ ↦ Lip)
    continuousOn_const hf_cont hLip (0, 0)
  let S : ℝ → ℝ := fun t ↦ (u t).1; let Q : ℝ → ℝ := fun t ↦ (u t).2
  let P : ℝ → ℝ := fun t ↦ -(S t + Q t / L)
  let F : ℝ → ℝ := fun t ↦ -(2 * S t + Q t / L)
  have hS0 : S 0 = 0 := congrArg Prod.fst hu.apply_zero
  have hQ0 : Q 0 = 0 := congrArg Prod.snd hu.apply_zero
  have hdS : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt S (f t (u t)).1 (Ici 0) t := fun t ht ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
  have hdQ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Q (f t (u t)).2 (Ici 0) t := fun t ht ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu.hasDerivWithinAt ht)
  have hsol : IsFullKappaSensitivitySolution K L V κ s q S Q P F := by
    refine ⟨hS0, hQ0, by simp [P, hS0, hQ0], by simp [F, hS0, hQ0], fun t ht ↦ ?_⟩
    refine ⟨hdS t ht, hdQ t ht, ?_, ?_⟩
    · exact ((hdS t ht).add ((hdQ t ht).div_const L)).neg.congr_deriv
        (by dsimp only [f, fullSensSQField]; field_simp [hL.ne']; ring)
    · exact (((hdS t ht).const_mul 2).add ((hdQ t ht).div_const L)).neg.congr_deriv
        (by dsimp only [f, fullSensSQField]; field_simp [hL.ne']; ring)
  refine ⟨S, Q, P, F, hsol, fun S' Q' P' F' hsol' ↦ ?_⟩
  have hS'_c : ContinuousOn S' (Ici 0) := fun t ht ↦ (hsol'.2.2.2.2 t ht).1.continuousWithinAt
  have hQ'_c : ContinuousOn Q' (Ici 0) := fun t ht ↦ (hsol'.2.2.2.2 t ht).2.1.continuousWithinAt
  have hu' : ODE.IsGlobalODESolutionIci f (0, 0) (fun t ↦ (S' t, Q' t)) :=
    ⟨hS'_c.prodMk hQ'_c, by simp [hsol'.1, hsol'.2.1],
      fun t ht ↦ HasDerivWithinAt.prodMk (hsol'.2.2.2.2 t ht).1 (hsol'.2.2.2.2 t ht).2.1⟩
  have heq := ODE.eqOn_of_isGlobalODESolutionIci continuousOn_const hLip hu' hu
  have heqS : EqOn S' S (Ici 0) := fun t ht ↦ congrArg Prod.fst (heq ht)
  have heqQ : EqOn Q' Q (Ici 0) := fun t ht ↦ congrArg Prod.snd (heq ht)
  refine ⟨heqS, heqQ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hc := (full_sensitivity_conservation hL hsol' ht).1
    rw [heqS ht, heqQ ht] at hc
    dsimp only [P]; linarith
  · have ⟨hc1, hc2⟩ := full_sensitivity_conservation hL hsol' ht
    rw [heqS ht, heqQ ht] at hc1
    rw [heqS ht, heqQ ht, mul_div_assoc] at hc2
    dsimp only [F]; linarith

/-- Canonical global TG `κ`-sensitivity `d s / d κ` on `[0, ∞)` along `lipolysisSol*`. -/
def fullSensS (K L V κ q₀ : ℝ) : ℝ → ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ then
    (existsUnique_fullKappaSensitivitySolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
  else 0

/-- Defining equality for `fullSensS`. -/
theorem fullSensS_def (K L V κ q₀ : ℝ) :
    fullSensS K L V κ q₀ =
      if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ then
        (existsUnique_fullKappaSensitivitySolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
      else 0 := rfl

/-- Canonical global DG `κ`-sensitivity `d q / d κ` on `[0, ∞)` along `lipolysisSol*`. -/
def fullSensQ (K L V κ q₀ : ℝ) : ℝ → ℝ :=
  if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ then
    (existsUnique_fullKappaSensitivitySolution
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.choose
  else 0

/-- Defining equality for `fullSensQ`. -/
theorem fullSensQ_def (K L V κ q₀ : ℝ) :
    fullSensQ K L V κ q₀ =
      if h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ then
        (existsUnique_fullKappaSensitivitySolution
          h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose_spec.choose
      else 0 := rfl

/-- Canonical global MG `κ`-sensitivity `d p / d κ` on `[0, ∞)` along `lipolysisSol*`. -/
def fullSensP (K L V κ q₀ t : ℝ) : ℝ :=
  -(fullSensS K L V κ q₀ t + fullSensQ K L V κ q₀ t / L)

/-- Defining equality for `fullSensP`. -/
theorem fullSensP_def (K L V κ q₀ t : ℝ) :
    fullSensP K L V κ q₀ t = -(fullSensS K L V κ q₀ t + fullSensQ K L V κ q₀ t / L) := rfl

/-- Canonical global FA `κ`-sensitivity `d f / d κ` on `[0, ∞)` along `lipolysisSol*`. -/
def fullSensF (K L V κ q₀ t : ℝ) : ℝ :=
  -(2 * fullSensS K L V κ q₀ t + fullSensQ K L V κ q₀ t / L)

/-- Defining equality for `fullSensF`. -/
theorem fullSensF_def (K L V κ q₀ t : ℝ) :
    fullSensF K L V κ q₀ t = -(2 * fullSensS K L V κ q₀ t + fullSensQ K L V κ q₀ t / L) := rfl

/-- Defining ODE and initial-value properties of `(fullSensS, fullSensQ, fullSensP, fullSensF)`. -/
theorem isFullKappaSensitivitySolution_fullSens {K L V κ q₀ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀) :
    IsFullKappaSensitivitySolution K L V κ
      (lipolysisSolS K L V κ q₀) (lipolysisSolQ K L V κ q₀)
      (fullSensS K L V κ q₀) (fullSensQ K L V κ q₀)
      (fullSensP K L V κ q₀) (fullSensF K L V κ q₀) := by
  have h : 0 < K ∧ 0 < L ∧ 0 < V ∧ 0 ≤ κ ∧ 0 ≤ q₀ := ⟨hK, hL, hV, hκ, hq₀⟩
  have hspec :=
    (existsUnique_fullKappaSensitivitySolution hK hL hV hκ hq₀).choose_spec.choose_spec
  have hS : fullSensS K L V κ q₀ =
      (existsUnique_fullKappaSensitivitySolution hK hL hV hκ hq₀).choose := by
    rw [fullSensS_def, dite_eq_left_of_eq_true (eq_true h)]
  have hQ : fullSensQ K L V κ q₀ =
      (existsUnique_fullKappaSensitivitySolution hK hL hV hκ hq₀).choose_spec.choose := by
    rw [fullSensQ_def, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨P', F', hsol', _⟩ := hspec
  have hSP_eq : EqOn (fullSensP K L V κ q₀) P' (Ici 0) := fun t ht ↦ by
    have hc := (full_sensitivity_conservation hL hsol' ht).1
    rw [fullSensP_def, hS, hQ]; linarith
  have hSF_eq : EqOn (fullSensF K L V κ q₀) F' (Ici 0) := fun t ht ↦ by
    have ⟨hc1, hc2⟩ := full_sensitivity_conservation hL hsol' ht
    rw [mul_div_assoc] at hc2
    rw [fullSensF_def, hS, hQ]; linarith
  refine ⟨by rw [hS]; exact hsol'.1, by rw [hQ]; exact hsol'.2.1,
    by simp [fullSensP_def, hS, hQ, hsol'.1, hsol'.2.1],
    by simp [fullSensF_def, hS, hQ, hsol'.1, hsol'.2.1], fun t ht ↦ ?_⟩
  obtain ⟨dS, dQ, dP, dF⟩ := hsol'.2.2.2.2 t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hS, hQ]; exact dS
  · rw [hS, hQ]; exact dQ
  · have dP' := dP.congr (fun τ hτ ↦ hSP_eq hτ) (hSP_eq ht)
    rw [hQ]; exact dP'
  · have dF' := dF.congr (fun τ hτ ↦ hSF_eq hτ) (hSF_eq ht)
    rw [hS, hQ]; exact dF'

private lemma lipolysisSol_lip_kappa {K L V κ κ_lo κ_hi q₀ T : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ_lo : 0 ≤ κ_lo) (hq₀ : 0 ≤ q₀)
    (hκ : κ ∈ Icc κ_lo κ_hi) (hT : 0 ≤ T) :
    let qMax := L + q₀;
    let A := max (1 / K + 2 * V * κ_hi * qMax) (L * (1 / K + V * (1 + 4 * κ_hi * qMax)));
    let B := max (V * qMax ^ 2) (2 * L * V * qMax ^ 2);
    let C := (B / A) * (Real.exp (A * T) - 1);
    0 ≤ C ∧ ∀ {κ' : ℝ}, κ' ∈ Icc κ_lo κ_hi → ∀ τ ∈ Icc 0 T,
      |lipolysisSolS K L V κ' q₀ τ - lipolysisSolS K L V κ q₀ τ| ≤ C * |κ' - κ| ∧
      |lipolysisSolQ K L V κ' q₀ τ - lipolysisSolQ K L V κ q₀ τ| ≤ C * |κ' - κ| := by
  intro qMax A B C
  have hκ_hi : 0 ≤ κ_hi := hκ_lo.trans (hκ.1.trans hκ.2)
  have hqMax : 0 ≤ qMax := by linarith
  have hA_pos : 0 < A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨mul_nonneg (div_nonneg hB_nn hA_pos.le)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hA_pos.le hT))), fun {κ'} hκ' τ hτ ↦ ?_⟩
  have hκ'_nn : 0 ≤ κ' := hκ_lo.trans hκ'.1; have hκ0_nn : 0 ≤ κ := hκ_lo.trans hκ.1
  obtain ⟨hsol', hs'0, hq'0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ'_nn hq₀
  obtain ⟨hsol0, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ0_nn hq₀
  let s₁ := lipolysisSolS K L V κ' q₀; let q₁ := lipolysisSolQ K L V κ' q₀
  let s₀ := lipolysisSolS K L V κ q₀; let q₀f := lipolysisSolQ K L V κ q₀
  let z : ℝ → ℝ × ℝ := fun u ↦ (s₁ u - s₀ u, q₁ u - q₀f u)
  have hz_c : ContinuousOn z (Icc 0 T) :=
    ((hsol'.continuousOn_s.sub hsol0.continuousOn_s).prodMk
      (hsol'.continuousOn_q.sub hsol0.continuousOn_q)).mono Icc_subset_Ici_self
  let dz : ℝ → ℝ × ℝ := fun u ↦
    ((-m1 K (s₁ u) + V * κ' * q₁ u ^ 2) - (-m1 K (s₀ u) + V * κ * q₀f u ^ 2),
     L * (m1 K (s₁ u) - V * dgLoss κ' (q₁ u)) - L * (m1 K (s₀ u) - V * dgLoss κ (q₀f u)))
  have hz_d : ∀ u ∈ Ico 0 T, HasDerivWithinAt z (dz u) (Ici u) u := fun u hu ↦
    HasDerivWithinAt.prodMk
      (((hsol' u hu.1).1.sub (hsol0 u hu.1).1).mono (Ici_subset_Ici.mpr hu.1))
      (((hsol' u hu.1).2.1.sub (hsol0 u hu.1).2.1).mono (Ici_subset_Ici.mpr hu.1))
  have hbd : ∀ u ∈ Ico 0 T, ‖dz u‖ ≤ A * ‖z u‖ + B * |κ' - κ| := fun u hu ↦ by
    obtain ⟨⟨hs₁_nn, _⟩, ⟨hq₁_nn, hq₁_le⟩⟩ :=
      hsol'.explicit_bounds hK hL hV hκ'_nn hs'0 (by linarith [hq'0]) hu.1
    obtain ⟨⟨hs₀_nn, _⟩, ⟨hq₀_nn, hq₀_le⟩⟩ :=
      hsol0.explicit_bounds hK hL hV hκ0_nn hs0 (by linarith [hq0]) hu.1
    rw [hq'0] at hq₁_le; rw [hq0] at hq₀_le
    have hm1_d := abs_m1_sub_le hK hs₁_nn hs₀_nn
    have hm2_d : |m2 (q₁ u) - m2 (q₀f u)| ≤ |q₁ u - q₀f u| := by
      have hm := abs_m1_sub_le zero_lt_one hq₁_nn hq₀_nn
      simp only [m1_def, m2_def, div_one, one_mul] at hm ⊢
      exact hm
    have hq2_d : |q₁ u ^ 2 - q₀f u ^ 2| ≤ 2 * qMax * |q₁ u - q₀f u| := by
      rw [show q₁ u ^ 2 - q₀f u ^ 2 = (q₁ u + q₀f u) * (q₁ u - q₀f u) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hq₁_nn hq₀_nn)]
      exact mul_le_mul (by linarith) le_rfl (abs_nonneg _) (by positivity)
    have hc1 : |(dz u).1| ≤ (1 / K + 2 * V * κ_hi * qMax) * ‖z u‖ + V * qMax ^ 2 * |κ' - κ| := by
      rw [show (dz u).1 = -(m1 K (s₁ u) - m1 K (s₀ u)) + V * (κ' - κ) * q₀f u ^ 2 +
          V * κ' * (q₁ u ^ 2 - q₀f u ^ 2) by dsimp only [dz]; ring]
      have ha : |-(m1 K (s₁ u) - m1 K (s₀ u))| ≤ (1 / K) * ‖z u‖ := by
        rw [abs_neg]
        exact hm1_d.trans (mul_le_mul_of_nonneg_left (norm_fst_le (z u)) (by positivity))
      have hb : |V * (κ' - κ) * q₀f u ^ 2| ≤ V * qMax ^ 2 * |κ' - κ| := by
        rw [show V * (κ' - κ) * q₀f u ^ 2 = (V * q₀f u ^ 2) * (κ' - κ) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hq₀_nn hq₀_le 2) hV.le) (abs_nonneg _)).trans_eq (by ring)
      have hc : |V * κ' * (q₁ u ^ 2 - q₀f u ^ 2)| ≤ (2 * V * κ_hi * qMax) * ‖z u‖ := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hV.le hκ'_nn)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hκ'.2 hV.le) (hq2_d.trans
          (mul_le_mul_of_nonneg_left (norm_snd_le (z u)) (by positivity)))
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have h1 := (abs_add_le (-(m1 K (s₁ u) - m1 K (s₀ u)) + V * (κ' - κ) * q₀f u ^ 2)
        (V * κ' * (q₁ u ^ 2 - q₀f u ^ 2))).trans
        (add_le_add (abs_add_le (-(m1 K (s₁ u) - m1 K (s₀ u))) (V * (κ' - κ) * q₀f u ^ 2)) le_rfl)
      linarith
    have hc2 : |(dz u).2| ≤
        L * (1 / K + V * (1 + 4 * κ_hi * qMax)) * ‖z u‖ + 2 * L * V * qMax ^ 2 * |κ' - κ| := by
      have hid : (dz u).2 = L * ((m1 K (s₁ u) - m1 K (s₀ u)) - V * (m2 (q₁ u) - m2 (q₀f u)) -
          2 * V * (κ' - κ) * q₀f u ^ 2 - 2 * V * κ' * (q₁ u ^ 2 - q₀f u ^ 2)) := by
        dsimp only [dz]; rw [dgLoss_def, dgLoss_def]; ring
      rw [hid, abs_mul, abs_of_pos hL]
      have ha : |m1 K (s₁ u) - m1 K (s₀ u)| ≤ (1 / K) * ‖z u‖ :=
        hm1_d.trans (mul_le_mul_of_nonneg_left (norm_fst_le (z u)) (by positivity))
      have hb : |V * (m2 (q₁ u) - m2 (q₀f u))| ≤ V * ‖z u‖ := by
        rw [abs_mul, abs_of_pos hV]
        exact mul_le_mul_of_nonneg_left
          (hm2_d.trans (Real.norm_eq_abs _ ▸ norm_snd_le (z u))) hV.le
      have hc : |2 * V * (κ' - κ) * q₀f u ^ 2| ≤ 2 * V * qMax ^ 2 * |κ' - κ| := by
        rw [show 2 * V * (κ' - κ) * q₀f u ^ 2 = (2 * V * q₀f u ^ 2) * (κ' - κ) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hq₀_nn hq₀_le 2) (by positivity)) (abs_nonneg _)).trans_eq (by ring)
      have hd : |2 * V * κ' * (q₁ u ^ 2 - q₀f u ^ 2)| ≤ 4 * V * κ_hi * qMax * ‖z u‖ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * V * κ')]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hκ'.2 (by positivity))
          (hq2_d.trans (mul_le_mul_of_nonneg_left (norm_snd_le (z u)) (by positivity)))
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htri4 : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ - x₂ - x₃ - x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
        fun x₁ x₂ x₃ x₄ ↦ (abs_sub (x₁ - x₂ - x₃) x₄).trans (add_le_add
          ((abs_sub (x₁ - x₂) x₃).trans (add_le_add (abs_sub x₁ x₂) le_rfl)) le_rfl)
      have hsum := htri4 (m1 K (s₁ u) - m1 K (s₀ u)) (V * (m2 (q₁ u) - m2 (q₀f u)))
        (2 * V * (κ' - κ) * q₀f u ^ 2) (2 * V * κ' * (q₁ u ^ 2 - q₀f u ^ 2))
      have hinner : |(m1 K (s₁ u) - m1 K (s₀ u)) - V * (m2 (q₁ u) - m2 (q₀f u)) -
          2 * V * (κ' - κ) * q₀f u ^ 2 - 2 * V * κ' * (q₁ u ^ 2 - q₀f u ^ 2)| ≤
          (1 / K + V * (1 + 4 * κ_hi * qMax)) * ‖z u‖ + 2 * V * qMax ^ 2 * |κ' - κ| :=
        hsum.trans (by linarith)
      calc L * |_ - _ - _ - _|
        _ ≤ L * ((1 / K + V * (1 + 4 * κ_hi * qMax)) * ‖z u‖ + 2 * V * qMax ^ 2 * |κ' - κ|) :=
            mul_le_mul_of_nonneg_left hinner hL.le
        _ = L * (1 / K + V * (1 + 4 * κ_hi * qMax)) * ‖z u‖ + 2 * L * V * qMax ^ 2 * |κ' - κ| :=
            by ring
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le
      (hc1.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))))
      (hc2.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))))
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hz_c hz_d
    (by simp [z, s₁, s₀, q₁, q₀f, hs'0, hs0, hq'0, hq0] : ‖z 0‖ ≤ (0 : ℝ)) hbd τ hτ
  have hle : ‖z τ‖ ≤ C * |κ' - κ| := by
    calc ‖z τ‖
      _ ≤ gronwallBound 0 A (B * |κ' - κ|) (τ - 0) := hgron
      _ ≤ ((B * |κ' - κ|) / A) * (Real.exp (A * T) - 1) :=
          gronwallBound_zero_le hA_pos (mul_nonneg hB_nn (abs_nonneg (κ' - κ)))
            (by linarith [hτ.2])
      _ = C * |κ' - κ| := by dsimp only [C]; ring
  exact ⟨(Real.norm_eq_abs _ ▸ norm_fst_le (z τ)).trans hle,
    (Real.norm_eq_abs _ ▸ norm_snd_le (z τ)).trans hle⟩

private lemma sq_quad_deriv_bound {K L V κ κ' qMax C_lip s₁ s₀ q₁ q₀f S Q : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ0_nn : 0 ≤ κ)
    (hs₁_nn : 0 ≤ s₁) (hs₀_nn : 0 ≤ s₀) (hq₁_nn : 0 ≤ q₁) (hq₀_nn : 0 ≤ q₀f)
    (hq₁_ub : q₁ ≤ qMax) (hq₀_ub : q₀f ≤ qMax)
    (hs_u : |s₁ - s₀| ≤ C_lip * |κ' - κ|) (hq_u : |q₁ - q₀f| ≤ C_lip * |κ' - κ|) :
    let h := κ' - κ;
    let e : ℝ × ℝ := (s₁ - s₀ - h * S, q₁ - q₀f - h * Q);
    let de : ℝ × ℝ :=
      ((-m1 K s₁ + V * κ' * q₁ ^ 2) - (-m1 K s₀ + V * κ * q₀f ^ 2) -
          h * (-m1Deriv K s₀ * S + V * q₀f ^ 2 + 2 * V * κ * q₀f * Q),
       L * (m1 K s₁ - V * dgLoss κ' q₁) - L * (m1 K s₀ - V * dgLoss κ q₀f) -
          h * (L * (m1Deriv K s₀ * S - 2 * V * q₀f ^ 2 -
            V * (1 / (1 + q₀f) ^ 2 + 4 * κ * q₀f) * Q)));
    let A := max (1 / K + 2 * V * κ * qMax) (L * (1 / K + V * (1 + 4 * κ * qMax)));
    let R := max (C_lip ^ 2 / K ^ 2 + 2 * V * qMax * C_lip + V * κ * C_lip ^ 2)
      (L * (C_lip ^ 2 / K ^ 2 + V * C_lip ^ 2 + 4 * V * qMax * C_lip + 2 * V * κ * C_lip ^ 2));
    ‖de‖ ≤ A * ‖e‖ + R * h ^ 2 := by
  intro h e de A R
  have hqMax_nn : 0 ≤ qMax := hq₁_nn.trans hq₁_ub
  have hm1_rem : |m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)| ≤ (C_lip ^ 2 / K ^ 2) * h ^ 2 := by
    have hsq : (s₁ - s₀) ^ 2 ≤ (C_lip * |h|) ^ 2 := by
      rw [← sq_abs (s₁ - s₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hs_u 2
    exact ((m1_sub_m1Deriv_bound hK hs₁_nn hs₀_nn).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))).trans_eq (by rw [mul_pow, sq_abs]; ring)
  have hm2_rem : |m2 q₁ - m2 q₀f - (1 / (1 + q₀f) ^ 2) * (q₁ - q₀f)| ≤ C_lip ^ 2 * h ^ 2 := by
    have hsq : (q₁ - q₀f) ^ 2 ≤ (C_lip * |h|) ^ 2 := by
      rw [← sq_abs (q₁ - q₀f)]; exact pow_le_pow_left₀ (abs_nonneg _) hq_u 2
    have hb := m1_sub_m1Deriv_bound (K := 1) zero_lt_one hq₁_nn hq₀_nn
    simp only [m1_def, m2_def, m1Deriv_def, one_div, one_pow, inv_one, one_mul] at hb ⊢
    exact hb.trans (hsq.trans_eq (by rw [mul_pow, sq_abs]))
  have hq2_rem : |q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f)| ≤ C_lip ^ 2 * h ^ 2 := by
    rw [show q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f) = (q₁ - q₀f) ^ 2 by ring, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hq_u 2).trans_eq (by rw [mul_pow, sq_abs])
  have hq2_lin : |q₁ ^ 2 - q₀f ^ 2| ≤ 2 * qMax * C_lip * |h| := by
    rw [show q₁ ^ 2 - q₀f ^ 2 = (q₁ + q₀f) * (q₁ - q₀f) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hq₁_nn hq₀_nn)]
    exact (mul_le_mul (show q₁ + q₀f ≤ 2 * qMax by linarith) hq_u (abs_nonneg _)
      (mul_nonneg zero_le_two hqMax_nn)).trans_eq (by ring)
  have hm1d_nn : 0 ≤ m1Deriv K s₀ := (m1Deriv_pos hK (by linarith)).le
  have hm1d_le : m1Deriv K s₀ ≤ 1 / K := m1Deriv_le_inv_K hK hs₀_nn
  have h1q_le : 1 / (1 + q₀f) ^ 2 ≤ 1 := div_le_one_of_le₀
    (one_le_pow₀ (by linarith) : 1 ≤ (1 + q₀f) ^ 2) (by positivity)
  have htri4 : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
    fun x₁ x₂ x₃ x₄ ↦ (abs_add_le (x₁ + x₂ + x₃) x₄).trans (add_le_add
      ((abs_add_le (x₁ + x₂) x₃).trans (add_le_add (abs_add_le x₁ x₂) le_rfl)) le_rfl)
  have hc1 : |de.1| ≤ (1 / K + 2 * V * κ * qMax) * ‖e‖ +
      (C_lip ^ 2 / K ^ 2 + 2 * V * qMax * C_lip + V * κ * C_lip ^ 2) * h ^ 2 := by
    have hid : de.1 = -m1Deriv K s₀ * e.1 + 2 * V * κ * q₀f * e.2 +
        -(m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)) +
        (V * h * (q₁ ^ 2 - q₀f ^ 2) + V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f))) := by
      dsimp only [de, e, h]; ring
    have ha : |-m1Deriv K s₀ * e.1| ≤ (1 / K) * ‖e‖ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hm1d_nn]
      exact mul_le_mul hm1d_le (norm_fst_le e) (abs_nonneg _) (by positivity)
    have hb : |2 * V * κ * q₀f * e.2| ≤ (2 * V * κ * qMax) * ‖e‖ := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * V * κ * q₀f by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq₀_ub (by positivity))
        (norm_snd_le e) (abs_nonneg _) (by positivity)
    have hr2 : |V * h * (q₁ ^ 2 - q₀f ^ 2)| ≤ 2 * V * qMax * C_lip * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hV]
      calc V * |h| * |q₁ ^ 2 - q₀f ^ 2|
        _ ≤ V * |h| * (2 * qMax * C_lip * |h|) :=
            mul_le_mul_of_nonneg_left hq2_lin (mul_nonneg hV.le (abs_nonneg h))
        _ = 2 * V * qMax * C_lip * h ^ 2 := by rw [← sq_abs]; ring
    have hr3 : |V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f))| ≤
        V * κ * C_lip ^ 2 * h ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hV.le hκ0_nn)]
      exact (mul_le_mul_of_nonneg_left hq2_rem (mul_nonneg hV.le hκ0_nn)).trans_eq (by ring)
    have htri3 := htri4 (-m1Deriv K s₀ * e.1) (2 * V * κ * q₀f * e.2)
      (-(m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)))
      (V * h * (q₁ ^ 2 - q₀f ^ 2) + V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f)))
    have hrem2 := abs_add_le (V * h * (q₁ ^ 2 - q₀f ^ 2))
      (V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f)))
    rw [hid]; rw [abs_neg] at htri3
    rw [add_mul (1 / K) (2 * V * κ * qMax),
      add_mul (C_lip ^ 2 / K ^ 2 + 2 * V * qMax * C_lip), add_mul (C_lip ^ 2 / K ^ 2)]
    linarith
  have hc2 : |de.2| ≤ L * (1 / K + V * (1 + 4 * κ * qMax)) * ‖e‖ +
      L * (C_lip ^ 2 / K ^ 2 + V * C_lip ^ 2 + 4 * V * qMax * C_lip +
        2 * V * κ * C_lip ^ 2) * h ^ 2 := by
    have hid : de.2 = L * ((m1Deriv K s₀ * e.1 -
        V * (1 / (1 + q₀f) ^ 2 + 4 * κ * q₀f) * e.2) +
        ((m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)) -
          V * (m2 q₁ - m2 q₀f - (1 / (1 + q₀f) ^ 2) * (q₁ - q₀f)) -
          2 * V * h * (q₁ ^ 2 - q₀f ^ 2) -
          2 * V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f)))) := by
      dsimp only [de, e, h]; rw [dgLoss_def, dgLoss_def]; ring
    rw [hid, abs_mul, abs_of_pos hL]
    have ha : |m1Deriv K s₀ * e.1| ≤ (1 / K) * ‖e‖ := by
      rw [abs_mul, abs_of_nonneg hm1d_nn]
      exact mul_le_mul hm1d_le (norm_fst_le e) (abs_nonneg _) (by positivity)
    have hb : |V * (1 / (1 + q₀f) ^ 2 + 4 * κ * q₀f) * e.2| ≤
        V * (1 + 4 * κ * qMax) * ‖e‖ := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ V * (1 / (1 + q₀f) ^ 2 + 4 * κ * q₀f) by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add h1q_le (mul_le_mul_of_nonneg_left hq₀_ub (by positivity))) hV.le)
        (norm_snd_le e) (abs_nonneg _) (by positivity)
    have hr2 : |V * (m2 q₁ - m2 q₀f - (1 / (1 + q₀f) ^ 2) * (q₁ - q₀f))| ≤
        V * C_lip ^ 2 * h ^ 2 := by
      rw [abs_mul, abs_of_pos hV]
      exact (mul_le_mul_of_nonneg_left hm2_rem hV.le).trans_eq (by ring)
    have hr3 : |2 * V * h * (q₁ ^ 2 - q₀f ^ 2)| ≤ 4 * V * qMax * C_lip * h ^ 2 := by
      have h2V : 0 < 2 * V := by positivity
      rw [abs_mul, abs_mul, abs_of_pos h2V]
      calc 2 * V * |h| * |q₁ ^ 2 - q₀f ^ 2|
        _ ≤ 2 * V * |h| * (2 * qMax * C_lip * |h|) :=
            mul_le_mul_of_nonneg_left hq2_lin (mul_nonneg h2V.le (abs_nonneg h))
        _ = 4 * V * qMax * C_lip * h ^ 2 := by rw [← sq_abs]; ring
    have hr4 : |2 * V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f))| ≤
        2 * V * κ * C_lip ^ 2 * h ^ 2 := by
      have h2vk : 0 ≤ 2 * V * κ := by positivity
      rw [abs_mul, abs_of_nonneg h2vk]
      exact (mul_le_mul_of_nonneg_left hq2_rem h2vk).trans_eq (by ring)
    have hlin := abs_sub (m1Deriv K s₀ * e.1) (V * (1 / (1 + q₀f) ^ 2 + 4 * κ * q₀f) * e.2)
    have hrem : |(m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)) -
        V * (m2 q₁ - m2 q₀f - (1 / (1 + q₀f) ^ 2) * (q₁ - q₀f)) -
        2 * V * h * (q₁ ^ 2 - q₀f ^ 2) -
        2 * V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f))| ≤
        (C_lip ^ 2 / K ^ 2 + V * C_lip ^ 2 + 4 * V * qMax * C_lip +
          2 * V * κ * C_lip ^ 2) * h ^ 2 := by
      have htri_sub : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ - x₂ - x₃ - x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
        fun x₁ x₂ x₃ x₄ ↦ (abs_sub (x₁ - x₂ - x₃) x₄).trans (add_le_add
          ((abs_sub (x₁ - x₂) x₃).trans (add_le_add (abs_sub x₁ x₂) le_rfl)) le_rfl)
      refine (htri_sub _ _ _ _).trans ?_
      rw [add_mul _ (2 * V * κ * C_lip ^ 2), add_mul _ (4 * V * qMax * C_lip),
        add_mul (C_lip ^ 2 / K ^ 2)]
      linarith
    have hsum : |(m1Deriv K s₀ * e.1 - V * (1 / (1 + q₀f) ^ 2 + 4 * κ * q₀f) * e.2) +
          ((m1 K s₁ - m1 K s₀ - m1Deriv K s₀ * (s₁ - s₀)) -
            V * (m2 q₁ - m2 q₀f - (1 / (1 + q₀f) ^ 2) * (q₁ - q₀f)) -
            2 * V * h * (q₁ ^ 2 - q₀f ^ 2) -
            2 * V * κ * (q₁ ^ 2 - q₀f ^ 2 - 2 * q₀f * (q₁ - q₀f)))| ≤
        (1 / K + V * (1 + 4 * κ * qMax)) * ‖e‖ +
          (C_lip ^ 2 / K ^ 2 + V * C_lip ^ 2 + 4 * V * qMax * C_lip +
            2 * V * κ * C_lip ^ 2) * h ^ 2 := by
      refine ((abs_add_le _ _).trans (add_le_add hlin hrem)).trans ?_
      rw [add_mul (1 / K)]
      linarith
    calc L * |_ + _|
      _ ≤ L * ((1 / K + V * (1 + 4 * κ * qMax)) * ‖e‖ +
            (C_lip ^ 2 / K ^ 2 + V * C_lip ^ 2 + 4 * V * qMax * C_lip +
              2 * V * κ * C_lip ^ 2) * h ^ 2) := mul_le_mul_of_nonneg_left hsum hL.le
      _ = L * (1 / K + V * (1 + 4 * κ * qMax)) * ‖e‖ +
            L * (C_lip ^ 2 / K ^ 2 + V * C_lip ^ 2 + 4 * V * qMax * C_lip +
              2 * V * κ * C_lip ^ 2) * h ^ 2 := by ring
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le
    (hc1.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h))))
    (hc2.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg h))))

private lemma lipolysisSol_quad_kappa {K L V κ κ_lo κ_hi q₀ T C_lip : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ_lo : 0 ≤ κ_lo) (hq₀ : 0 ≤ q₀)
    (hκ : κ ∈ Icc κ_lo κ_hi) (hC : 0 ≤ C_lip)
    (hlip : ∀ {κ' : ℝ}, κ' ∈ Icc κ_lo κ_hi → ∀ τ ∈ Icc 0 T,
      |lipolysisSolS K L V κ' q₀ τ - lipolysisSolS K L V κ q₀ τ| ≤ C_lip * |κ' - κ| ∧
      |lipolysisSolQ K L V κ' q₀ τ - lipolysisSolQ K L V κ q₀ τ| ≤ C_lip * |κ' - κ|)
    {κ' t : ℝ} (hκ' : κ' ∈ Icc κ_lo κ_hi) (ht : t ∈ Icc 0 T) :
    let qMax := L + q₀;
    let A := max (1 / K + 2 * V * κ * qMax) (L * (1 / K + V * (1 + 4 * κ * qMax)));
    let R := max (C_lip ^ 2 / K ^ 2 + 2 * V * qMax * C_lip + V * κ * C_lip ^ 2)
      (L * (C_lip ^ 2 / K ^ 2 + V * C_lip ^ 2 + 4 * V * qMax * C_lip + 2 * V * κ * C_lip ^ 2));
    |lipolysisSolS K L V κ' q₀ t - lipolysisSolS K L V κ q₀ t -
        (κ' - κ) * fullSensS K L V κ q₀ t| ≤ (R / A) * (Real.exp (A * T) - 1) * (κ' - κ) ^ 2 ∧
    |lipolysisSolQ K L V κ' q₀ t - lipolysisSolQ K L V κ q₀ t -
        (κ' - κ) * fullSensQ K L V κ q₀ t| ≤ (R / A) * (Real.exp (A * T) - 1) * (κ' - κ) ^ 2 := by
  intro qMax A R
  have hκ'_nn : 0 ≤ κ' := hκ_lo.trans hκ'.1; have hκ0_nn : 0 ≤ κ := hκ_lo.trans hκ.1
  have hqMax : 0 ≤ qMax := by linarith
  have hA_pos : 0 < A := by positivity
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨hsol', hs'0, hq'0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ'_nn hq₀
  obtain ⟨hsol0, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ0_nn hq₀
  have hsens := isFullKappaSensitivitySolution_fullSens hK hL hV hκ0_nn hq₀
  let s₁ := lipolysisSolS K L V κ' q₀; let q₁ := lipolysisSolQ K L V κ' q₀
  let s₀ := lipolysisSolS K L V κ q₀; let q₀f := lipolysisSolQ K L V κ q₀
  let S := fullSensS K L V κ q₀; let Q := fullSensQ K L V κ q₀; let h := κ' - κ
  let e : ℝ → ℝ × ℝ := fun u ↦ (s₁ u - s₀ u - h * S u, q₁ u - q₀f u - h * Q u)
  have he_c : ContinuousOn e (Icc 0 T) :=
    (((hsol'.continuousOn_s.sub hsol0.continuousOn_s).sub
      (continuousOn_const.mul fun u hu ↦ (hsens.2.2.2.2 u hu).1.continuousWithinAt)).prodMk
      ((hsol'.continuousOn_q.sub hsol0.continuousOn_q).sub
      (continuousOn_const.mul fun u hu ↦ (hsens.2.2.2.2 u hu).2.1.continuousWithinAt))).mono
      Icc_subset_Ici_self
  let de : ℝ → ℝ × ℝ := fun u ↦
    ((-m1 K (s₁ u) + V * κ' * q₁ u ^ 2) - (-m1 K (s₀ u) + V * κ * q₀f u ^ 2) -
        h * (-m1Deriv K (s₀ u) * S u + V * q₀f u ^ 2 + 2 * V * κ * q₀f u * Q u),
     L * (m1 K (s₁ u) - V * dgLoss κ' (q₁ u)) - L * (m1 K (s₀ u) - V * dgLoss κ (q₀f u)) -
        h * (L * (m1Deriv K (s₀ u) * S u - 2 * V * q₀f u ^ 2 -
          V * (1 / (1 + q₀f u) ^ 2 + 4 * κ * q₀f u) * Q u)))
  have he_d : ∀ u ∈ Ico 0 T, HasDerivWithinAt e (de u) (Ici u) u := fun u hu ↦
    HasDerivWithinAt.prodMk
      ((((hsol' u hu.1).1.sub (hsol0 u hu.1).1).sub
        ((hsens.2.2.2.2 u hu.1).1.const_mul h)).mono (Ici_subset_Ici.mpr hu.1))
      ((((hsol' u hu.1).2.1.sub (hsol0 u hu.1).2.1).sub
        ((hsens.2.2.2.2 u hu.1).2.1.const_mul h)).mono (Ici_subset_Ici.mpr hu.1))
  have hbd : ∀ u ∈ Ico 0 T, ‖de u‖ ≤ A * ‖e u‖ + R * h ^ 2 := fun u hu ↦ by
    obtain ⟨⟨hs₁_nn, _⟩, ⟨hq₁_nn, hq₁_le⟩⟩ :=
      hsol'.explicit_bounds hK hL hV hκ'_nn hs'0 (by linarith [hq'0]) hu.1
    obtain ⟨⟨hs₀_nn, _⟩, ⟨hq₀_nn, hq₀_le⟩⟩ :=
      hsol0.explicit_bounds hK hL hV hκ0_nn hs0 (by linarith [hq0]) hu.1
    obtain ⟨hs_u, hq_u⟩ := hlip hκ' u (Ico_subset_Icc_self hu)
    exact sq_quad_deriv_bound hK hL hV hκ0_nn hs₁_nn hs₀_nn hq₁_nn hq₀_nn
      (by simpa only [q₁, qMax, hq'0] using hq₁_le) (by simpa only [q₀f, qMax, hq0] using hq₀_le)
      hs_u hq_u
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le he_c he_d
    (by simp [e, s₁, s₀, q₁, q₀f, S, Q, hs'0, hs0, hq'0, hq0, hsens.1, hsens.2.1] :
      ‖e 0‖ ≤ (0 : ℝ)) hbd t ht
  have hle : ‖e t‖ ≤ (R / A) * (Real.exp (A * T) - 1) * h ^ 2 := by
    calc ‖e t‖
      _ ≤ gronwallBound 0 A (R * h ^ 2) (t - 0) := hgron
      _ ≤ ((R * h ^ 2) / A) * (Real.exp (A * T) - 1) :=
          gronwallBound_zero_le hA_pos (mul_nonneg hR_nn (sq_nonneg h)) (by linarith [ht.2])
      _ = (R / A) * (Real.exp (A * T) - 1) * h ^ 2 := by ring
  exact ⟨(Real.norm_eq_abs _ ▸ norm_fst_le (e t)).trans hle,
    (Real.norm_eq_abs _ ▸ norm_snd_le (e t)).trans hle⟩

/-- Genuine `κ`-differentiability within `[0, ∞)` of all four species of the full lipolysis
solution (`lipolysisSolS`, `lipolysisSolQ`, `lipolysisSolP`, `lipolysisSolF`) at any `(K, L, V, κ,
q₀)` with `0 < K`, `0 < L`, `0 < V`, `0 ≤ κ`, `0 ≤ q₀`, and `0 ≤ t`. -/
theorem hasDerivWithinAt_lipolysisSol_kappa {K L V κ q₀ t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hq₀ : 0 ≤ q₀) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun κ' ↦ lipolysisSolS K L V κ' q₀ t)
      (fullSensS K L V κ q₀ t) (Ici 0) κ ∧
    HasDerivWithinAt (fun κ' ↦ lipolysisSolQ K L V κ' q₀ t)
      (fullSensQ K L V κ q₀ t) (Ici 0) κ ∧
    HasDerivWithinAt (fun κ' ↦ lipolysisSolP K L V κ' q₀ t)
      (fullSensP K L V κ q₀ t) (Ici 0) κ ∧
    HasDerivWithinAt (fun κ' ↦ lipolysisSolF K L V κ' q₀ t)
      (fullSensF K L V κ q₀ t) (Ici 0) κ := by
  let κ_lo : ℝ := κ / 2; let κ_hi : ℝ := κ + 1
  have hκ_lo : 0 ≤ κ_lo := by positivity
  have hκ_mem : κ ∈ Icc κ_lo κ_hi :=
    ⟨by dsimp only [κ_lo]; linarith, by dsimp only [κ_hi]; linarith⟩
  obtain ⟨hC, hlip⟩ := lipolysisSol_lip_kappa hK hL hV hκ_lo hq₀ hκ_mem
    (zero_le_one.trans (le_max_right t 1))
  have hmem : Icc κ_lo κ_hi ∈ 𝓝[Ici 0] κ := nhdsWithin_Icc_kappa_mem hκ rfl rfl
  have hs_d : HasDerivWithinAt (fun κ' ↦ lipolysisSolS K L V κ' q₀ t)
      (fullSensS K L V κ q₀ t) (Ici 0) κ :=
    hasDerivWithinAt_of_quad_bound hmem fun κ' hκ' ↦
      (lipolysisSol_quad_kappa hK hL hV hκ_lo hq₀ hκ_mem hC hlip hκ' ⟨ht, le_max_left t 1⟩).1
  have hq_d : HasDerivWithinAt (fun κ' ↦ lipolysisSolQ K L V κ' q₀ t)
      (fullSensQ K L V κ q₀ t) (Ici 0) κ :=
    hasDerivWithinAt_of_quad_bound hmem fun κ' hκ' ↦
      (lipolysisSol_quad_kappa hK hL hV hκ_lo hq₀ hκ_mem hC hlip hκ' ⟨ht, le_max_left t 1⟩).2
  have hp_eq : ∀ κ' ≥ 0, lipolysisSolP K L V κ' q₀ t =
      1 + q₀ / L - lipolysisSolS K L V κ' q₀ t - lipolysisSolQ K L V κ' q₀ t / L := by
    intro κ' hκ'
    obtain ⟨hsol', hs0, hq0, hp0, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ' hq₀
    have hgl := nondim_glycerol_conservation hL hsol' hs0 hp0 ht
    rw [hq0] at hgl; linarith
  have hf_eq : ∀ κ' ≥ 0, lipolysisSolF K L V κ' q₀ t =
      2 + q₀ / L - 2 * lipolysisSolS K L V κ' q₀ t - lipolysisSolQ K L V κ' q₀ t / L := by
    intro κ' hκ'
    obtain ⟨hsol', hs0, hq0, hp0, hf0⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ' hq₀
    have hfa := nondim_reduced_fattyAcid_conservation hL hsol' hs0 hp0 hf0 ht
    rw [hq0] at hfa; linarith
  have hp_d : HasDerivWithinAt (fun κ' ↦ lipolysisSolP K L V κ' q₀ t)
      (fullSensP K L V κ q₀ t) (Ici 0) κ := by
    refine (((((hasDerivWithinAt_const κ (Ici 0) (1 + q₀ / L)).sub hs_d).sub
      (hq_d.div_const L))).congr (fun κ' hκ' ↦ hp_eq κ' hκ') (hp_eq κ hκ)).congr_deriv ?_
    rw [fullSensP_def]; ring
  have hf_d : HasDerivWithinAt (fun κ' ↦ lipolysisSolF K L V κ' q₀ t)
      (fullSensF K L V κ q₀ t) (Ici 0) κ := by
    refine (((((hasDerivWithinAt_const κ (Ici 0) (2 + q₀ / L)).sub (hs_d.const_mul 2)).sub
      (hq_d.div_const L))).congr (fun κ' hκ' ↦ hf_eq κ' hκ') (hf_eq κ hκ)).congr_deriv ?_
    rw [fullSensF_def]; ring
  exact ⟨hs_d, hq_d, hp_d, hf_d⟩

/-- Two-sided genuine `κ`-differentiability of all four species of `lipolysisSol*` at any
`0 < κ`. -/
theorem hasDerivAt_lipolysisSol_kappa {K L V κ q₀ t : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 < κ) (hq₀ : 0 ≤ q₀) (ht : 0 ≤ t) :
    HasDerivAt (fun κ' ↦ lipolysisSolS K L V κ' q₀ t) (fullSensS K L V κ q₀ t) κ ∧
    HasDerivAt (fun κ' ↦ lipolysisSolQ K L V κ' q₀ t) (fullSensQ K L V κ q₀ t) κ ∧
    HasDerivAt (fun κ' ↦ lipolysisSolP K L V κ' q₀ t) (fullSensP K L V κ q₀ t) κ ∧
    HasDerivAt (fun κ' ↦ lipolysisSolF K L V κ' q₀ t) (fullSensF K L V κ q₀ t) κ :=
  have ⟨hs, hq, hp, hf⟩ := hasDerivWithinAt_lipolysisSol_kappa hK hL hV hκ.le hq₀ ht
  ⟨hs.hasDerivAt (Ici_mem_nhds hκ), hq.hasDerivAt (Ici_mem_nhds hκ),
    hp.hasDerivAt (Ici_mem_nhds hκ), hf.hasDerivAt (Ici_mem_nhds hκ)⟩

private lemma abs_le_of_hasDerivWithinAt_le_mul_pow {f f' : ℝ → ℝ} {b C : ℝ} (n : ℕ)
    (hf : ContinuousOn f (Icc 0 b))
    (hf' : ∀ τ ∈ Ico 0 b, HasDerivWithinAt f (f' τ) (Ici τ) τ)
    (hf0 : f 0 = 0) (hbd : ∀ τ ∈ Ico 0 b, |f' τ| ≤ C * τ ^ n) :
    ∀ u ∈ Icc 0 b, |f u| ≤ (C / (n + 1)) * u ^ (n + 1) := by
  intro u hu
  let B : ℝ → ℝ := fun τ ↦ (C / (n + 1)) * τ ^ (n + 1)
  have hB : ∀ τ : ℝ, HasDerivAt B (C * τ ^ n) τ := fun τ ↦ by
    have hp := (hasDerivAt_pow (n + 1) τ).const_mul (C / (n + 1))
    refine hp.congr_deriv ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hn]
  have hpos : f u ≤ B u := image_le_of_deriv_right_le_deriv_boundary hf hf'
    (by simp [B, hf0]) (fun τ _ ↦ (hB τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hB τ).hasDerivWithinAt) (fun τ hτ ↦ (le_abs_self (f' τ)).trans (hbd τ hτ)) hu
  have hneg : -f u ≤ B u := image_le_of_deriv_right_le_deriv_boundary hf.neg
    (fun τ hτ ↦ (hf' τ hτ).neg) (by simp [B, hf0])
    (fun τ _ ↦ (hB τ).continuousAt.continuousWithinAt) (fun τ _ ↦ (hB τ).hasDerivWithinAt)
    (fun τ hτ ↦ (neg_le_abs (f' τ)).trans (hbd τ hτ)) hu
  exact abs_le.mpr ⟨by linarith, hpos⟩

private lemma fullSensQ_cubic_bound_near_zero {K L V κ δ₁ Cq : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hδ₁_le : δ₁ ≤ 1)
    (hq_ub : ∀ u ∈ Icc 0 δ₁, lipolysisSolQ K L V κ 0 u ≤ Cq * u) :
    ∃ C₃ ≥ 0, ∀ u ∈ Icc 0 δ₁, |fullSensQ K L V κ 0 u| ≤ C₃ * u ^ 3 := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsens := isFullKappaSensitivitySolution_fullSens hK hL hV hκ le_rfl
  let s := lipolysisSolS K L V κ 0; let q := lipolysisSolQ K L V κ 0
  let S := fullSensS K L V κ 0; let Q := fullSensQ K L V κ 0
  have hbd_sq : ∀ u ∈ Ici (0 : ℝ), 0 ≤ s u ∧ 0 ≤ q u ∧ q u ≤ L := fun u hu ↦ by
    have hb := hsol.explicit_bounds hK hL hV hκ hs0 (by linarith [hq0]) hu
    rw [hq0, add_zero] at hb; exact ⟨hb.1.1, hb.2.1, hb.2.2⟩
  have hS_cont : ContinuousOn S (Ici 0) := fun u hu ↦ (hsens.2.2.2.2 u hu).1.continuousWithinAt
  have hQ_cont : ContinuousOn Q (Ici 0) := fun u hu ↦ (hsens.2.2.2.2 u hu).2.1.continuousWithinAt
  let A_S : ℝ := 1 / K + 2 * V * κ * L; let B_Q : ℝ := 1 / K + V * (1 + 4 * κ * L)
  have hS'_pt : ∀ τ ∈ Ici (0 : ℝ),
      |-m1Deriv K (s τ) * S τ + V * q τ ^ 2 + 2 * V * κ * q τ * Q τ| ≤
        A_S * max |S τ| |Q τ| + V * q τ ^ 2 := fun τ hτ ↦ by
    obtain ⟨hs_nn, hq_nn, hq_le⟩ := hbd_sq τ hτ
    have hm1d_nn : 0 ≤ m1Deriv K (s τ) := (m1Deriv_pos hK (by linarith)).le
    have ha : |-m1Deriv K (s τ) * S τ| ≤ (1 / K) * max |S τ| |Q τ| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hm1d_nn]
      exact mul_le_mul (m1Deriv_le_inv_K hK hs_nn) (le_max_left _ _) (abs_nonneg _) (by positivity)
    have hb : |V * q τ ^ 2| = V * q τ ^ 2 := abs_of_nonneg (by positivity)
    have hc : |2 * V * κ * q τ * Q τ| ≤ 2 * V * κ * L * max |S τ| |Q τ| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * V * κ * q τ by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by positivity))
        (le_max_right _ _) (abs_nonneg _) (by positivity)
    have htri := (abs_add_le (-m1Deriv K (s τ) * S τ + V * q τ ^ 2)
      (2 * V * κ * q τ * Q τ)).trans (add_le_add
        (abs_add_le (-m1Deriv K (s τ) * S τ) (V * q τ ^ 2)) le_rfl)
    dsimp only [A_S]; linarith
  have hQ'_pt : ∀ τ ∈ Ici (0 : ℝ),
      |L * (m1Deriv K (s τ) * S τ - 2 * V * q τ ^ 2 -
        V * (1 / (1 + q τ) ^ 2 + 4 * κ * q τ) * Q τ)| ≤
        L * (B_Q * max |S τ| |Q τ| + 2 * V * q τ ^ 2) := fun τ hτ ↦ by
    obtain ⟨hs_nn, hq_nn, hq_le⟩ := hbd_sq τ hτ
    have hm1d_nn : 0 ≤ m1Deriv K (s τ) := (m1Deriv_pos hK (by linarith)).le
    have h1q_le : 1 / (1 + q τ) ^ 2 ≤ 1 := div_le_one_of_le₀
      (one_le_pow₀ (by linarith) : 1 ≤ (1 + q τ) ^ 2) (by positivity)
    have ha : |m1Deriv K (s τ) * S τ| ≤ (1 / K) * max |S τ| |Q τ| := by
      rw [abs_mul, abs_of_nonneg hm1d_nn]
      exact mul_le_mul (m1Deriv_le_inv_K hK hs_nn) (le_max_left _ _) (abs_nonneg _) (by positivity)
    have hb : |2 * V * q τ ^ 2| = 2 * V * q τ ^ 2 := abs_of_nonneg (by positivity)
    have hc : |V * (1 / (1 + q τ) ^ 2 + 4 * κ * q τ) * Q τ| ≤
        V * (1 + 4 * κ * L) * max |S τ| |Q τ| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ V * (1 / (1 + q τ) ^ 2 + 4 * κ * q τ) by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add h1q_le (mul_le_mul_of_nonneg_left hq_le (by positivity))) hV.le)
        (le_max_right _ _) (abs_nonneg _) (by positivity)
    have htri := (abs_sub (m1Deriv K (s τ) * S τ - 2 * V * q τ ^ 2)
      (V * (1 / (1 + q τ) ^ 2 + 4 * κ * q τ) * Q τ)).trans
      (add_le_add (abs_sub (m1Deriv K (s τ) * S τ) (2 * V * q τ ^ 2)) le_rfl)
    rw [abs_mul, abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_left (by dsimp only [B_Q]; linarith) hL.le).trans_eq rfl
  obtain ⟨M_S, hM_S⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hS_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
  obtain ⟨M_Q, hM_Q⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hQ_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
  let M₀ : ℝ := max (max M_S M_Q) 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  let M₁ : ℝ := max (A_S * M₀ + V * L ^ 2) (L * (B_Q * M₀ + 2 * V * L ^ 2))
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hSQ_1 : ∀ u ∈ Icc 0 δ₁, |S u| ≤ M₁ * u ^ 1 ∧ |Q u| ≤ M₁ * u ^ 1 := by
    have hbd_0 : ∀ τ ∈ Ico 0 δ₁, max |S τ| |Q τ| ≤ M₀ ∧ q τ ^ 2 ≤ L ^ 2 := fun τ hτ ↦ by
      have hτ1 : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.le.trans hδ₁_le⟩
      exact ⟨max_le ((Real.norm_eq_abs _ ▸ hM_S τ hτ1).trans
          (le_trans (le_max_left _ _) (le_max_left _ _)))
        ((Real.norm_eq_abs _ ▸ hM_Q τ hτ1).trans
          (le_trans (le_max_right _ _) (le_max_left _ _))),
        pow_le_pow_left₀ (hbd_sq τ hτ.1).2.1 (hbd_sq τ hτ.1).2.2 2⟩
    have hS1 := abs_le_of_hasDerivWithinAt_le_mul_pow (C := M₁) 0
      (hS_cont.mono Icc_subset_Ici_self)
      (fun τ hτ ↦ (hsens.2.2.2.2 τ hτ.1).1.mono (Ici_subset_Ici.mpr hτ.1)) hsens.1 fun τ hτ ↦ by
        obtain ⟨hm, hq2⟩ := hbd_0 τ hτ
        rw [pow_zero, mul_one]
        exact ((hS'_pt τ hτ.1).trans (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
          (mul_le_mul_of_nonneg_left hq2 hV.le))).trans (le_max_left _ _)
    have hQ1 := abs_le_of_hasDerivWithinAt_le_mul_pow (C := M₁) 0
      (hQ_cont.mono Icc_subset_Ici_self)
      (fun τ hτ ↦ (hsens.2.2.2.2 τ hτ.1).2.1.mono (Ici_subset_Ici.mpr hτ.1)) hsens.2.1 fun τ hτ ↦ by
        obtain ⟨hm, hq2⟩ := hbd_0 τ hτ
        rw [pow_zero, mul_one]
        exact ((hQ'_pt τ hτ.1).trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
            (mul_le_mul_of_nonneg_left hq2 (by positivity))) hL.le)).trans (le_max_right _ _)
    exact fun u hu ↦ ⟨by simpa using hS1 u hu, by simpa using hQ1 u hu⟩
  let M₂ : ℝ := max (A_S * M₁ + V * Cq ^ 2) (L * (B_Q * M₁ + 2 * V * Cq ^ 2))
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hSQ_2 : ∀ u ∈ Icc 0 δ₁, |S u| ≤ (M₂ / 2) * u ^ 2 ∧ |Q u| ≤ (M₂ / 2) * u ^ 2 := by
    have hbd_1 : ∀ τ ∈ Ico 0 δ₁, max |S τ| |Q τ| ≤ M₁ * τ ∧ q τ ^ 2 ≤ Cq ^ 2 * τ := fun τ hτ ↦ by
      have hτ_mem := Ico_subset_Icc_self hτ
      obtain ⟨hSτ, hQτ⟩ := hSQ_1 τ hτ_mem
      have hq2 : q τ ^ 2 ≤ Cq ^ 2 * τ :=
        calc q τ ^ 2 ≤ (Cq * τ) ^ 2 := pow_le_pow_left₀ (hbd_sq τ hτ.1).2.1 (hq_ub τ hτ_mem) 2
          _ = Cq ^ 2 * (τ * τ) := by ring
          _ ≤ Cq ^ 2 * (1 * τ) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hτ.2.le.trans hδ₁_le) hτ.1) (sq_nonneg _)
          _ = Cq ^ 2 * τ := by ring
      exact ⟨max_le (by simpa using hSτ) (by simpa using hQτ), hq2⟩
    have hS2 := abs_le_of_hasDerivWithinAt_le_mul_pow (C := M₂) 1
      (hS_cont.mono Icc_subset_Ici_self)
      (fun τ hτ ↦ (hsens.2.2.2.2 τ hτ.1).1.mono (Ici_subset_Ici.mpr hτ.1)) hsens.1 fun τ hτ ↦ by
        obtain ⟨hm, hq2⟩ := hbd_1 τ hτ
        rw [pow_one]
        calc _ ≤ A_S * (M₁ * τ) + V * (Cq ^ 2 * τ) := (hS'_pt τ hτ.1).trans
              (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
                (mul_le_mul_of_nonneg_left hq2 hV.le))
          _ = (A_S * M₁ + V * Cq ^ 2) * τ := by ring
          _ ≤ M₂ * τ := mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.1
    have hQ2 := abs_le_of_hasDerivWithinAt_le_mul_pow (C := M₂) 1
      (hQ_cont.mono Icc_subset_Ici_self)
      (fun τ hτ ↦ (hsens.2.2.2.2 τ hτ.1).2.1.mono (Ici_subset_Ici.mpr hτ.1)) hsens.2.1 fun τ hτ ↦ by
        obtain ⟨hm, hq2⟩ := hbd_1 τ hτ
        rw [pow_one]
        calc _ ≤ L * (B_Q * (M₁ * τ) + 2 * V * (Cq ^ 2 * τ)) := (hQ'_pt τ hτ.1).trans
              (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left hm (by positivity))
                (mul_le_mul_of_nonneg_left hq2 (by positivity))) hL.le)
          _ = (L * (B_Q * M₁ + 2 * V * Cq ^ 2)) * τ := by ring
          _ ≤ M₂ * τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.1
    exact fun u hu ↦ ⟨(hS2 u hu).trans_eq (by norm_num), (hQ2 u hu).trans_eq (by norm_num)⟩
  let M₃ : ℝ := L * (B_Q * (M₂ / 2) + 2 * V * Cq ^ 2)
  have hM₃_nn : 0 ≤ M₃ := by positivity
  refine ⟨M₃ / 3, by positivity, fun u hu ↦ ?_⟩
  have hQ3 := abs_le_of_hasDerivWithinAt_le_mul_pow (C := M₃) 2
    (hQ_cont.mono Icc_subset_Ici_self)
    (fun τ hτ ↦ (hsens.2.2.2.2 τ hτ.1).2.1.mono (Ici_subset_Ici.mpr hτ.1)) hsens.2.1 fun τ hτ ↦ by
      have hτ_mem := Ico_subset_Icc_self hτ
      obtain ⟨hSτ, hQτ⟩ := hSQ_2 τ hτ_mem
      have hq2 : q τ ^ 2 ≤ Cq ^ 2 * τ ^ 2 :=
        (pow_le_pow_left₀ (hbd_sq τ hτ.1).2.1 (hq_ub τ hτ_mem) 2).trans_eq (by ring)
      have hm : max |S τ| |Q τ| ≤ (M₂ / 2) * τ ^ 2 := max_le hSτ hQτ
      calc _ ≤ L * (B_Q * ((M₂ / 2) * τ ^ 2) + 2 * V * (Cq ^ 2 * τ ^ 2)) :=
            (hQ'_pt τ hτ.1).trans (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hm (by positivity))
              (mul_le_mul_of_nonneg_left hq2 (by positivity))) hL.le)
        _ = M₃ * τ ^ 2 := by dsimp only [M₃]; ring
  exact (hQ3 u hu).trans_eq (by norm_num)

private lemma fullSensP_pos_near_zero {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < fullSensP K L V κ 0 t := by
  obtain ⟨hsol, hs0, hq0, _, _⟩ := isLipolysisSolution_lipolysisSol hK hL hV hκ le_rfl
  have hsq := hsol.toSQSubsystem
  have hsens := isFullKappaSensitivitySolution_fullSens hK hL hV hκ le_rfl
  let s := lipolysisSolS K L V κ 0; let q := lipolysisSolQ K L V κ 0
  let Q := fullSensQ K L V κ 0; let P := fullSensP K L V κ 0
  have hq'_cont : ContinuousWithinAt (fun u ↦ L * (m1 K (s u) - V * dgLoss κ (q u))) (Ici 0) 0 := by
    have hm1_c : ContinuousWithinAt (fun u ↦ m1 K (s u)) (Ici 0) 0 :=
      (hasDerivAt_m1 (by linarith [hs0])).continuousAt.comp_continuousWithinAt
        (hsq.continuousOn_s 0 le_rfl)
    have hdg_c : ContinuousWithinAt (fun u ↦ dgLoss κ (q u)) (Ici 0) 0 :=
      (hasDerivAt_dgLoss κ (by linarith [hq0])).continuousAt.comp_continuousWithinAt
        (hsq.continuousOn_q 0 le_rfl)
    exact continuousWithinAt_const.mul (hm1_c.sub (continuousWithinAt_const.mul hdg_c))
  have hm1_1_pos : 0 < m1 K 1 := m1_pos hK zero_lt_one
  let cq : ℝ := L * m1 K 1 / 2
  have hcq_pos : 0 < cq := by dsimp only [cq]; positivity
  have hq'_lt0 : cq < L * (m1 K (s 0) - V * dgLoss κ (q 0)) := by
    dsimp only [s, q]; rw [hs0, hq0, dgLoss_zero, mul_zero, sub_zero]
    exact half_lt_self (mul_pos hL hm1_1_pos)
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hq'_cont.eventually (Ici_mem_nhds hq'_lt0)))
  let δ₁ := min 1 (δ₀ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (half_pos hδ₀)
  have hq_lb : ∀ t ∈ Icc 0 δ₁, cq * t ≤ q t := fun t ht ↦ by
    have hlin : ∀ u ∈ Ico 0 t, cq ≤ L * (m1 K (s u) - V * dgLoss κ (q u)) := fun u hu ↦
      hδ₀_spec (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        exact lt_trans (lt_of_lt_of_le hu.2 (ht.2.trans (min_le_right _ _)))
          (half_lt_self hδ₀)) hu.1
    exact image_le_of_deriv_right_le_deriv_boundary
      (f := fun u ↦ cq * u) (f' := fun _ ↦ cq) (B := q)
      (B' := fun u ↦ L * (m1 K (s u) - V * dgLoss κ (q u)))
      (by fun_prop) (fun u _ ↦ ((hasDerivAt_id u).const_mul _).hasDerivWithinAt.congr_deriv
        (by ring)) (by dsimp only [q]; simp [hq0]) (hsq.continuousOn_q.mono Icc_subset_Ici_self)
      (fun u hu ↦ (hsol u hu.1).2.1.mono (Ici_subset_Ici.mpr hu.1)) hlin ⟨ht.1, le_rfl⟩
  have hbd_sq : ∀ u ∈ Ici (0 : ℝ), 0 ≤ s u ∧ 0 ≤ q u ∧ q u ≤ L := fun u hu ↦ by
    have hb := hsol.explicit_bounds hK hL hV hκ hs0 (by linarith [hq0]) hu
    rw [hq0, add_zero] at hb; exact ⟨hb.1.1, hb.2.1, hb.2.2⟩
  let Cq : ℝ := L * (1 + V * (1 + 2 * κ * L ^ 2))
  have hq_ub : ∀ u ∈ Icc 0 δ₁, q u ≤ Cq * u := fun u hu ↦ by
    have hq_d : ∀ τ ∈ Ico 0 u, HasDerivWithinAt q (L * (m1 K (s τ) - V * dgLoss κ (q τ)))
        (Ici τ) τ := fun τ hτ ↦ (hsol τ hτ.1).2.1.mono (Ici_subset_Ici.mpr hτ.1)
    have hq_b : ∀ τ ∈ Ico 0 u, ‖L * (m1 K (s τ) - V * dgLoss κ (q τ))‖ ≤ Cq := fun τ hτ ↦ by
      obtain ⟨hs_nn, hq_nn, hq_le⟩ := hbd_sq τ hτ.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL]
      have hm1_abs : |m1 K (s τ)| ≤ 1 := by
        rw [abs_of_nonneg (m1_nonneg hK hs_nn)]; exact (m1_lt_one hK hs_nn).le
      have hdg_abs : |dgLoss κ (q τ)| ≤ 1 + 2 * κ * L ^ 2 := by
        rw [abs_of_nonneg (dgLoss_nonneg hκ hq_nn), dgLoss_def]
        exact add_le_add (m2_lt_one hq_nn).le
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nn hq_le 2) (by positivity))
      have htri : |m1 K (s τ) - V * dgLoss κ (q τ)| ≤ 1 + V * (1 + 2 * κ * L ^ 2) := by
        have hsub := abs_sub (m1 K (s τ)) (V * dgLoss κ (q τ))
        rw [abs_mul, abs_of_pos hV] at hsub
        exact hsub.trans (add_le_add hm1_abs (mul_le_mul_of_nonneg_left hdg_abs hV.le))
      exact (mul_le_mul_of_nonneg_left htri hL.le).trans_eq rfl
    have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
      (hsq.continuousOn_q.mono Icc_subset_Ici_self) hq_d hq_b u ⟨hu.1, le_rfl⟩
    rw [hq0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hbd_sq u hu.1).2.1] at hmvt
    simpa [sub_zero] using hmvt
  obtain ⟨C₃, hC₃_nn, hQ_3⟩ := fullSensQ_cubic_bound_near_zero hK hL hV hκ (min_le_left _ _) hq_ub
  have hP_cont : ContinuousOn P (Ici 0) := fun u hu ↦ (hsens.2.2.2.2 u hu).2.2.1.continuousWithinAt
  let CP : ℝ := (1 + 2 * κ * L) * C₃
  have hCP_nn : 0 ≤ CP := by positivity
  let δ : ℝ := min δ₁ (cq ^ 2 / (2 * (CP + 1)))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hP_mono : StrictMonoOn P (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) (hP_cont.mono Icc_subset_Ici_self)
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_δ : u ∈ Icc 0 δ₁ := ⟨hu.1.le, hu.2.le.trans (ht.2.le.trans (min_le_left _ _))⟩
    have hu_lt : u < cq ^ 2 / (2 * (CP + 1)) := hu.2.trans (ht.2.trans_le (min_le_right _ _))
    have hPd := (hsens.2.2.2.2 u hu.1.le).2.2.1.hasDerivAt (Ici_mem_nhds hu.1)
    rw [hPd.deriv]
    obtain ⟨_, hq_nn, hq_le⟩ := hbd_sq u hu.1.le
    have hq_low : cq ^ 2 * u ^ 2 ≤ q u ^ 2 := by
      calc cq ^ 2 * u ^ 2 = (cq * u) ^ 2 := by ring
        _ ≤ q u ^ 2 := pow_le_pow_left₀ (mul_nonneg hcq_pos.le hu.1.le) (hq_lb u hu_δ) 2
    have h1q_le : 1 / (1 + q u) ^ 2 ≤ 1 := div_le_one_of_le₀
      (one_le_pow₀ (by linarith) : 1 ≤ (1 + q u) ^ 2) (by positivity)
    have hcoeff_nn : 0 ≤ 1 / (1 + q u) ^ 2 + 2 * κ * q u := by positivity
    have hcoeff_le : 1 / (1 + q u) ^ 2 + 2 * κ * q u ≤ 1 + 2 * κ * L :=
      add_le_add h1q_le (mul_le_mul_of_nonneg_left hq_le (by positivity))
    have hQ_abs : |(1 / (1 + q u) ^ 2 + 2 * κ * q u) * Q u| ≤ CP * u ^ 3 := by
      rw [abs_mul, abs_of_nonneg hcoeff_nn]
      exact (mul_le_mul hcoeff_le (hQ_3 u hu_δ) (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp only [CP]; ring)
    have hQ_ge : -(CP * u ^ 3) ≤ (1 / (1 + q u) ^ 2 + 2 * κ * q u) * Q u :=
      (abs_le.mp hQ_abs).1
    have hCPu : CP * u < cq ^ 2 / 2 := by
      calc CP * u ≤ (CP + 1) * u := mul_le_mul_of_nonneg_right (by linarith) hu.1.le
        _ < (CP + 1) * (cq ^ 2 / (2 * (CP + 1))) := mul_lt_mul_of_pos_left hu_lt (by positivity)
        _ = cq ^ 2 / 2 := by field_simp [(by positivity : CP + 1 ≠ 0)]
    have hsq_pos : 0 < (cq ^ 2 / 2) * u ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hu.1)
    have hdiff_pos : 0 < q u ^ 2 + (1 / (1 + q u) ^ 2 + 2 * κ * q u) * Q u := by
      nlinarith [show CP * u ^ 3 = (CP * u) * u ^ 2 by ring, sq_nonneg u]
    exact mul_pos hV hdiff_pos
  have hP0 : P 0 = 0 := hsens.2.2.1
  have hlt : P 0 < P t := hP_mono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
  rwa [hP0] at hlt

/-- Opposite-sign MG `κ`-sensitivity disagreement: in the pure-TG initial regime (`q₀ = 0`), for
every admissible parameter tuple `(K, L, V, κ)` (`0 < K, 0 < L, 0 < V, 0 ≤ κ`, and
`0 < κ ∨ m1 K 1 < V`), there exists `δ > 0` such that on `(0, δ)`:
- the true `κ`-sensitivity derivative of MG production in the full lipolysis model is **strictly
  positive** (`0 < derivWithin (fun κ' ↦ lipolysisSolP K L V κ' 0 t) (Ici 0) κ`, and `0 < deriv`
  when `0 < κ`);
- while the true `κ`-sensitivity derivative of MG production in the zero-order QSSA model is
  **strictly negative** (`derivWithin (fun κ' ↦ zeroOrderQssaSolP K V κ' t) (Ici 0) κ < 0`, and
  `deriv < 0` when `0 < κ`). -/
theorem opposite_sign_mg_kappa_sensitivity {K L V κ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hV : 0 < V) (hκ : 0 ≤ κ) (hadm : 0 < κ ∨ m1 K 1 < V) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      0 < derivWithin (fun κ' ↦ lipolysisSolP K L V κ' 0 t) (Ici 0) κ ∧
      derivWithin (fun κ' ↦ zeroOrderQssaSolP K V κ' t) (Ici 0) κ < 0 ∧
      (0 < κ →
        0 < deriv (fun κ' ↦ lipolysisSolP K L V κ' 0 t) κ ∧
        deriv (fun κ' ↦ zeroOrderQssaSolP K V κ' t) κ < 0) := by
  obtain ⟨δ, hδ_pos, hP_pos⟩ := fullSensP_pos_near_zero hK hL hV hκ
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have hfull_w := (hasDerivWithinAt_lipolysisSol_kappa hK hL hV hκ le_rfl ht.1.le).2.2.1
  have hqssa_w := (hasDerivWithinAt_zeroOrderQssaSol_kappa hK hV hκ hadm ht.1.le).2.1
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) κ := uniqueDiffOn_Ici 0 κ hκ
  have h1 : 0 < derivWithin (fun κ' ↦ lipolysisSolP K L V κ' 0 t) (Ici 0) κ := by
    rw [hfull_w.derivWithin hu]; exact hP_pos t ht
  have h2 : derivWithin (fun κ' ↦ zeroOrderQssaSolP K V κ' t) (Ici 0) κ < 0 := by
    rw [hqssa_w.derivWithin hu]
    exact (qssaSensS_pos_and_qssaSensP_neg hK hV hκ hadm ht.1).2
  refine ⟨h1, h2, fun hκ_pos ↦ ?_⟩
  have hfull_d := (hasDerivAt_lipolysisSol_kappa hK hL hV hκ_pos le_rfl ht.1.le).2.2.1
  have hqssa_d := (hasDerivAt_zeroOrderQssaSol_kappa hK hV hκ_pos ht.1.le).2.1
  exact ⟨by rw [hfull_d.deriv]; exact hP_pos t ht,
    by rw [hqssa_d.deriv]; exact (qssaSensS_pos_and_qssaSensP_neg hK hV hκ hadm ht.1).2⟩

/-- Instantiation of the opposite-sign MG `κ`-sensitivity disagreement on the benchmark parameter
family `L = 1, K = 1, κ = 16` across `V ∈ {1 / 10, 1, 2, 10}` (in particular including `V = 2`). -/
theorem opposite_sign_mg_kappa_sensitivity_benchmark :
    ∀ V ∈ ({(1 / 10 : ℝ), 1, 2, 10} : Set ℝ), ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
      0 < deriv (fun κ' ↦ lipolysisSolP 1 1 V κ' 0 t) 16 ∧
      deriv (fun κ' ↦ zeroOrderQssaSolP 1 V κ' t) 16 < 0 := by
  intro V hV_mem
  have hV_pos : 0 < V := by
    rcases hV_mem with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨δ, hδ, hspec⟩ := opposite_sign_mg_kappa_sensitivity zero_lt_one zero_lt_one hV_pos
    (by norm_num : (0 : ℝ) ≤ 16) (Or.inl (by norm_num : (0 : ℝ) < 16))
  exact ⟨δ, hδ, fun t ht ↦ (hspec t ht).2.2 (by norm_num)⟩

end Papers.arxiv_2209_06667
end
