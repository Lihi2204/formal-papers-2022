module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, "Multiscale
   linearization of nonautonomous systems", arXiv:2203.03694, https://arxiv.org/abs/2203.03694,
   DOI: https://doi.org/10.1017/prm.2022.63. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03694.ContinuousEvol

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Half-Line Evolution Family and Center-Zero Integrability

Global existence, uniqueness, cocycle property, and joint continuity of the nonlinear evolution
family `U : ℝ → ℝ → X → X` for the semilinear differential equation `\eqref{sde}` (`x' = A(t) x +
f(t, x)`, `t ≥ 0`) on a real Banach space `X` under a locally interval-integrable Lipschitz bound,
together with the derivation of such a locally interval-integrable Lipschitz bound from the
continuous-time standing assumptions `\eqref{c1}`–`\eqref{c4}` when the center component vanishes
(`Kc = ∅` or `P k t (f t x) = 0` for all `k ∈ Kc`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2203.03694».exists_isHalfLineNonlinearEvol_of_intervalIntegrable_lip`: existence
  and joint continuity of the nonlinear half-line evolution family `U` for `x' = A(t) x + f(t, x)`
  under a nonnegative locally interval-integrable Lipschitz bound `L`.
- `Papers.«arxiv-2203.03694».exists_intervalIntegrable_lip_of_center_zero`: construction of a
  nonnegative locally interval-integrable Lipschitz bound `L` for `f` from
  `IsContinuousMultiscale`, `HasContinuousStandingAssumptions`, componentwise `μ k`-Lipschitz
  bounds along `Ks ∪ Ku`, and vanishing center nonlinearity.
- `Papers.«arxiv-2203.03694».exists_isHalfLineNonlinearEvol_of_center_zero`: existence and joint
  continuity of the nonlinear half-line evolution family `U` under the center-zero standing
  assumptions.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{CT}`):

- `\eqref{sde}` and the nonlinear evolution family `U(t, s)` (lines 573–581):
  `Papers.«arxiv-2203.03694».exists_isHalfLineNonlinearEvol_of_intervalIntegrable_lip`.
- `\eqref{c2}`, `\eqref{c4}`, `\eqref{c2c}`, and the center-zero specialization in `\label{THM2}`
  (lines 596–607, 617–645):
  `Papers.«arxiv-2203.03694».exists_intervalIntegrable_lip_of_center_zero`,
  `Papers.«arxiv-2203.03694».exists_isHalfLineNonlinearEvol_of_center_zero`.
-/

public section

namespace Papers.arxiv_2203_03694

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Bielecki weight and contraction on `[0, T]` -/

section BieleckiWeight

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma uIoc_subset_Ioc_of_mem {a b c d : ℝ} (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) :
    uIoc a b ⊆ Ioc c d :=
  fun _ hr ↦ ⟨(le_min ha.1 hb.1).trans_lt hr.1, hr.2.trans (max_le ha.2 hb.2)⟩

private noncomputable def bieleckiRate (A : ℝ → X →L[ℝ] X) (L : ℝ → ℝ) (r : ℝ) : ℝ :=
  ‖A r‖ + max (L r) 0

private lemma bieleckiRate_nonneg (A : ℝ → X →L[ℝ] X) (L : ℝ → ℝ) (r : ℝ) :
    0 ≤ bieleckiRate A L r :=
  add_nonneg (norm_nonneg _) (le_max_right _ _)

private lemma intervalIntegrable_bieleckiRate {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {L : ℝ → ℝ}
    (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (bieleckiRate A L) volume 0 T := by
  have hA_cont : ContinuousOn (fun r ↦ ‖A r‖) (uIcc 0 T) :=
    (hA.mono (fun _ hr ↦ (uIcc_of_le hT ▸ hr).1)).norm
  have hL_max : IntervalIntegrable (fun r ↦ max (L r) 0) volume 0 T := by
    refine (((hL_int T hT).add (hL_int T hT).norm).const_mul (2 : ℝ)⁻¹).congr fun r _ ↦ ?_
    rw [Real.norm_eq_abs]
    rcases le_total (L r) 0 with h | h
    · simp [max_eq_right h, abs_of_nonpos h]
    · simp [max_eq_left h, abs_of_nonneg h]; ring
  exact hA_cont.intervalIntegrable.add hL_max

private noncomputable def bieleckiCumul (A : ℝ → X →L[ℝ] X) (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, bieleckiRate A L r

private lemma bieleckiCumul_ac {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (bieleckiCumul A L) 0 T :=
  (intervalIntegrable_bieleckiRate hA hL_int hT).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)

private lemma monotoneOn_bieleckiCumul {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) :
    MonotoneOn (bieleckiCumul A L) (Icc 0 T) := by
  have hint := intervalIntegrable_bieleckiRate hA hL_int hT
  intro a ha b hb hab
  have ha' : IntervalIntegrable (bieleckiRate A L) volume 0 a :=
    hint.mono_set' (by rw [uIoc_of_le hT]; exact uIoc_subset_Ioc_of_mem ⟨le_rfl, hT⟩ ha)
  have hb' : IntervalIntegrable (bieleckiRate A L) volume 0 b :=
    hint.mono_set' (by rw [uIoc_of_le hT]; exact uIoc_subset_Ioc_of_mem ⟨le_rfl, hT⟩ hb)
  have hsub := intervalIntegral.integral_interval_sub_left hb' ha'
  have hnn : 0 ≤ ∫ r in a..b, bieleckiRate A L r :=
    intervalIntegral.integral_nonneg hab fun r _ ↦ bieleckiRate_nonneg A L r
  change bieleckiCumul A L b - bieleckiCumul A L a = _ at hsub
  linarith

private noncomputable def bieleckiWeight (A : ℝ → X →L[ℝ] X) (L : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (2 * |bieleckiCumul A L t - bieleckiCumul A L s|)

private lemma bieleckiWeight_pos (A : ℝ → X →L[ℝ] X) (L : ℝ → ℝ) (s t : ℝ) :
    0 < bieleckiWeight A L s t :=
  Real.exp_pos _

private lemma continuousOn_bieleckiWeight {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    ContinuousOn (bieleckiWeight A L s) (Icc 0 T) := by
  have hΛ : ContinuousOn (bieleckiCumul A L) (Icc 0 T) := by
    rw [← uIcc_of_le hT]; exact (bieleckiCumul_ac hA hL_int hT).continuousOn
  exact ((hΛ.sub continuousOn_const).abs.const_mul 2).rexp

private lemma bieleckiWeight_le_exp_cumul {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    bieleckiWeight A L s t ≤ Real.exp (2 * bieleckiCumul A L T) := by
  have hmono := monotoneOn_bieleckiCumul hA hL_int hT
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have h0 : bieleckiCumul A L 0 = 0 := by simp [bieleckiCumul]
  have hs0 : 0 ≤ bieleckiCumul A L s := h0 ▸ hmono h0T hs hs.1
  have hsT : bieleckiCumul A L s ≤ bieleckiCumul A L T := hmono hs hTT hs.2
  have ht0 : 0 ≤ bieleckiCumul A L t := h0 ▸ hmono h0T ht ht.1
  have htT : bieleckiCumul A L t ≤ bieleckiCumul A L T := hmono ht hTT ht.2
  have habs : |bieleckiCumul A L t - bieleckiCumul A L s| ≤ bieleckiCumul A L T :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact Real.exp_le_exp.mpr (by linarith)

private lemma integral_exp_bieleckiCumul {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {L : ℝ → ℝ}
    (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) (s σ : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hab : a ≤ b) :
    ∫ r in a..b, (2 * σ) * (bieleckiRate A L r *
        Real.exp ((2 * σ) * (bieleckiCumul A L r - bieleckiCumul A L s))) =
      Real.exp ((2 * σ) * (bieleckiCumul A L b - bieleckiCumul A L s)) -
        Real.exp ((2 * σ) * (bieleckiCumul A L a - bieleckiCumul A L s)) := by
  have hK_int := intervalIntegrable_bieleckiRate hA hL_int hT
  have hmono := monotoneOn_bieleckiCumul hA hL_int hT
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hsub : uIcc a b ⊆ uIcc 0 T := by
    rw [uIcc_of_le hab, uIcc_of_le hT]; exact Icc_subset_Icc ha.1 hb.2
  let g : ℝ → ℝ := fun y ↦ Real.exp ((2 * σ) * (y - bieleckiCumul A L s))
  have hg_c1 : ContDiffOn ℝ 1 g (uIcc (bieleckiCumul A L 0) (bieleckiCumul A L T)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  obtain ⟨Kg, hKg⟩ := hg_c1.exists_lipschitzOnWith (by decide) (convex_uIcc _ _) isCompact_uIcc
  have hmaps : MapsTo (bieleckiCumul A L) (uIcc a b)
      (uIcc (bieleckiCumul A L 0) (bieleckiCumul A L T)) := by
    intro r hr
    have hrT : r ∈ Icc 0 T := by rw [← uIcc_of_le hT]; exact hsub hr
    rw [uIcc_of_le (hmono h0T hTT hT)]
    exact ⟨hmono h0T hrT hrT.1, hmono hrT hTT hrT.2⟩
  have hφ_ac : AbsolutelyContinuousOnInterval (g ∘ bieleckiCumul A L) a b :=
    hKg.comp_absolutelyContinuousOnInterval hmaps
      ((bieleckiCumul_ac hA hL_int hT).mono hsub)
  have h_ae : ∀ᵐ r : ℝ, r ∈ uIoc a b →
      (2 * σ) * (bieleckiRate A L r * g (bieleckiCumul A L r)) =
        deriv (g ∘ bieleckiCumul A L) r := by
    filter_upwards [hK_int.ae_hasDerivAt_integral] with r hr hr_mem
    have hd_Λ := hr (hsub (uIoc_subset_uIcc hr_mem)) 0 (by rw [uIcc_of_le hT]; exact h0T)
    change HasDerivAt (bieleckiCumul A L) (bieleckiRate A L r) r at hd_Λ
    have hd_φ : HasDerivAt (g ∘ bieleckiCumul A L)
        (g (bieleckiCumul A L r) * ((2 * σ) * bieleckiRate A L r)) r := by
      simpa [Function.comp_def, g] using ((hd_Λ.sub_const _).const_mul (2 * σ)).exp
    rw [hd_φ.deriv]; ring
  rw [intervalIntegral.integral_congr_ae h_ae]
  exact hφ_ac.integral_deriv_eq_sub

private lemma integral_bieleckiRate_mul_weight {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {L : ℝ → ℝ}
    (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∫ r in (min s t)..(max s t), bieleckiRate A L r * bieleckiWeight A L s r =
      (bieleckiWeight A L s t - 1) / 2 := by
  have hmono := monotoneOn_bieleckiCumul hA hL_int hT
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst]
    have hftc := integral_exp_bieleckiCumul hA hL_int hT s 1 hs ht hst
    have hcongr : ∫ r in s..t, (2 * (1 : ℝ)) * (bieleckiRate A L r *
        Real.exp ((2 * 1) * (bieleckiCumul A L r - bieleckiCumul A L s))) =
        2 * ∫ r in s..t, bieleckiRate A L r * bieleckiWeight A L s r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr_Icc : r ∈ Icc s t := uIcc_of_le hst ▸ hr
      have hrT : r ∈ Icc 0 T := ⟨hs.1.trans hr_Icc.1, hr_Icc.2.trans ht.2⟩
      simp only [bieleckiWeight, abs_of_nonneg (sub_nonneg.mpr (hmono hs hrT hr_Icc.1))]
      ring
    rw [hcongr] at hftc
    have hwt : Real.exp ((2 * (1 : ℝ)) * (bieleckiCumul A L t - bieleckiCumul A L s)) =
        bieleckiWeight A L s t := by
      simp [bieleckiWeight, abs_of_nonneg (sub_nonneg.mpr (hmono hs ht hst))]
    simp only [sub_self, mul_zero, Real.exp_zero] at hftc
    linarith
  · rw [min_eq_right hts, max_eq_left hts]
    have hftc := integral_exp_bieleckiCumul hA hL_int hT s (-1) ht hs hts
    have hcongr : ∫ r in t..s, (2 * (-1 : ℝ)) * (bieleckiRate A L r *
        Real.exp ((2 * (-1)) * (bieleckiCumul A L r - bieleckiCumul A L s))) =
        -(2 * ∫ r in t..s, bieleckiRate A L r * bieleckiWeight A L s r) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr_Icc : r ∈ Icc t s := uIcc_of_le hts ▸ hr
      have hrT : r ∈ Icc 0 T := ⟨ht.1.trans hr_Icc.1, hr_Icc.2.trans hs.2⟩
      simp only [bieleckiWeight, abs_of_nonpos (sub_nonpos.mpr (hmono hrT hs hr_Icc.2))]
      ring_nf
    rw [hcongr] at hftc
    have hwt : Real.exp ((2 * (-1 : ℝ)) * (bieleckiCumul A L t - bieleckiCumul A L s)) =
        bieleckiWeight A L s t := by
      simp only [bieleckiWeight, abs_of_nonpos (sub_nonpos.mpr (hmono ht hs hts))]
      ring_nf
    simp only [sub_self, mul_zero, Real.exp_zero] at hftc
    linarith

end BieleckiWeight

/-! ### Local Picard operator on `Icc 0 T` and global nonlinear propagator -/

section LocalPicard

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def clampToIcc {T : ℝ} (hT : 0 ≤ T) (r : ℝ) : ↥(Icc (0 : ℝ) T) :=
  ⟨max 0 (min r T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma continuous_clampToIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampToIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clampToIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    clampToIcc hT r = ⟨r, hr⟩ := by
  ext; simp [clampToIcc, min_eq_left hr.2, max_eq_right hr.1]

private noncomputable def bieleckiCurve (A : ℝ → X →L[ℝ] X) (L : ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (s : ℝ) (v : X) (u : ↥(Icc (0 : ℝ) T) →ᵇ X) (r : ℝ) : X :=
  v + bieleckiWeight A L s r • u (clampToIcc hT r)

private lemma continuousOn_bieleckiCurve {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) (s : ℝ) (v : X) (u : ↥(Icc (0 : ℝ) T) →ᵇ X) :
    ContinuousOn (bieleckiCurve A L hT s v u) (Icc 0 T) :=
  continuousOn_const.add ((continuousOn_bieleckiWeight hA hL_int hT s).smul
    (u.continuous.comp (continuous_clampToIcc hT)).continuousOn)

private lemma norm_bieleckiCurve_sub_le {A : ℝ → X →L[ℝ] X} (L : ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (s : ℝ) (v₁ v₂ : X) (u₁ u₂ : ↥(Icc (0 : ℝ) T) →ᵇ X) (r : ℝ) :
    ‖bieleckiCurve A L hT s v₁ u₁ r - bieleckiCurve A L hT s v₂ u₂ r‖ ≤
      (‖v₁ - v₂‖ + dist u₁ u₂) * bieleckiWeight A L s r := by
  have hw_pos := bieleckiWeight_pos A L s r
  have h1w : 1 ≤ bieleckiWeight A L s r := Real.one_le_exp (by positivity)
  have heq : bieleckiCurve A L hT s v₁ u₁ r - bieleckiCurve A L hT s v₂ u₂ r =
      (v₁ - v₂) + bieleckiWeight A L s r • (u₁ (clampToIcc hT r) - u₂ (clampToIcc hT r)) := by
    simp only [bieleckiCurve, smul_sub]; abel
  rw [heq]
  calc
    ‖(v₁ - v₂) + bieleckiWeight A L s r • (u₁ (clampToIcc hT r) - u₂ (clampToIcc hT r))‖
        ≤ ‖v₁ - v₂‖ +
            ‖bieleckiWeight A L s r • (u₁ (clampToIcc hT r) - u₂ (clampToIcc hT r))‖ :=
          norm_add_le _ _
    _ = ‖v₁ - v₂‖ + bieleckiWeight A L s r *
          dist (u₁ (clampToIcc hT r)) (u₂ (clampToIcc hT r)) := by
          rw [norm_smul, Real.norm_of_nonneg hw_pos.le, dist_eq_norm]
    _ ≤ ‖v₁ - v₂‖ * bieleckiWeight A L s r + bieleckiWeight A L s r * dist u₁ u₂ := by
          gcongr
          · exact le_mul_of_one_le_right (norm_nonneg _) h1w
          · exact u₁.dist_coe_le_dist _
    _ = (‖v₁ - v₂‖ + dist u₁ u₂) * bieleckiWeight A L s r := by ring

private noncomputable def bieleckiPicardMap (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (L : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) (s : ℝ) (v : X)
    (u : ↥(Icc (0 : ℝ) T) →ᵇ X) (t : ℝ) : X :=
  (bieleckiWeight A L s t)⁻¹ •
    ∫ r in s..t, (A r (bieleckiCurve A L hT s v u r) + f r (bieleckiCurve A L hT s v u r))

private lemma bieleckiIntegrand_continuousOn {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {f : ℝ → X → X}
    (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) (s : ℝ) (v : X) (u : ↥(Icc (0 : ℝ) T) →ᵇ X) :
    ContinuousOn
      (fun r ↦ A r (bieleckiCurve A L hT s v u r) + f r (bieleckiCurve A L hT s v u r))
      (Icc 0 T) := by
  have hc := continuousOn_bieleckiCurve hA hL_int hT s v u
  have hA_Icc : ContinuousOn A (Icc 0 T) := hA.mono fun _ hr ↦ hr.1
  exact (hA_Icc.clm_apply hc).add
    (hf_cont.comp (continuousOn_id.prodMk hc) (fun _ hr ↦ ⟨hr.1, mem_univ _⟩))

private lemma continuousOn_bieleckiPicardMap {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {f : ℝ → X → X}
    (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (v : X)
    (u : ↥(Icc (0 : ℝ) T) →ᵇ X) :
    ContinuousOn (bieleckiPicardMap A f L hT s v u) (Icc 0 T) := by
  have hcont := bieleckiIntegrand_continuousOn hA hf_cont hL_int hT s v u
  have hint : IntervalIntegrable
      (fun r ↦ A r (bieleckiCurve A L hT s v u r) + f r (bieleckiCurve A L hT s v u r))
      volume 0 T := by
    rw [← uIcc_of_le hT] at hcont; exact hcont.intervalIntegrable
  have hprim : ContinuousOn
      (fun t ↦ ∫ r in s..t,
        (A r (bieleckiCurve A L hT s v u r) + f r (bieleckiCurve A L hT s v u r)))
      (Icc 0 T) := by
    rw [← uIcc_of_le hT] at hs ⊢
    exact intervalIntegral.continuousOn_primitive_interval' hint hs
  exact ((continuousOn_bieleckiWeight hA hL_int hT s).inv₀
    (fun t _ ↦ (bieleckiWeight_pos A L s t).ne')).smul hprim

private noncomputable def bieleckiPicardOp {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {f : ℝ → X → X}
    (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (v : X)
    (u : ↥(Icc (0 : ℝ) T) →ᵇ X) : ↥(Icc (0 : ℝ) T) →ᵇ X :=
  have : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  BoundedContinuousFunction.mkOfCompact
    ⟨Set.domRestrict (Icc 0 T) (bieleckiPicardMap A f L hT s v u),
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_bieleckiPicardMap hA hf_cont hL_int hT hs v u)⟩

private lemma bieleckiPicardOp_apply {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {f : ℝ → X → X}
    (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {L : ℝ → ℝ} (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (v : X)
    (u : ↥(Icc (0 : ℝ) T) →ᵇ X) (t : ↥(Icc (0 : ℝ) T)) :
    bieleckiPicardOp hA hf_cont hL_int hT hs v u t =
      bieleckiPicardMap A f L hT s v u t.1 := by
  simp [bieleckiPicardOp, BoundedContinuousFunction.mkOfCompact_apply]

private lemma dist_bieleckiPicardOp_le {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {f : ℝ → X → X}
    (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {L : ℝ → ℝ} (hL_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t)
    (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    (hf_lip : ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖f t x - f t y‖ ≤ L t * ‖x - y‖)
    {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (v₁ v₂ : X) (u₁ u₂ : ↥(Icc (0 : ℝ) T) →ᵇ X) :
    dist (bieleckiPicardOp hA hf_cont hL_int hT hs v₁ u₁)
      (bieleckiPicardOp hA hf_cont hL_int hT hs v₂ u₂) ≤
      (‖v₁ - v₂‖ + dist u₁ u₂) / 2 := by
  have : Nonempty ↥(Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro t
  have ht : t.1 ∈ Icc (0 : ℝ) T := t.2
  have hw_pos := bieleckiWeight_pos A L s t.1
  rw [dist_eq_norm, bieleckiPicardOp_apply, bieleckiPicardOp_apply,
    bieleckiPicardMap, bieleckiPicardMap, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
  let F₁ : ℝ → X := fun r ↦
    A r (bieleckiCurve A L hT s v₁ u₁ r) + f r (bieleckiCurve A L hT s v₁ u₁ r)
  let F₂ : ℝ → X := fun r ↦
    A r (bieleckiCurve A L hT s v₂ u₂ r) + f r (bieleckiCurve A L hT s v₂ u₂ r)
  have hF₁_int : IntervalIntegrable F₁ volume 0 T := by
    have hcont := bieleckiIntegrand_continuousOn hA hf_cont hL_int hT s v₁ u₁
    rw [← uIcc_of_le hT] at hcont; exact hcont.intervalIntegrable
  have hF₂_int : IntervalIntegrable F₂ volume 0 T := by
    have hcont := bieleckiIntegrand_continuousOn hA hf_cont hL_int hT s v₂ u₂
    rw [← uIcc_of_le hT] at hcont; exact hcont.intervalIntegrable
  have hF₁_st : IntervalIntegrable F₁ volume s t.1 :=
    hF₁_int.mono_set' (by rw [uIoc_of_le hT]; exact uIoc_subset_Ioc_of_mem hs ht)
  have hF₂_st : IntervalIntegrable F₂ volume s t.1 :=
    hF₂_int.mono_set' (by rw [uIoc_of_le hT]; exact uIoc_subset_Ioc_of_mem hs ht)
  have hnorm_diff : ∀ r ∈ Icc 0 T,
      ‖F₁ r - F₂ r‖ ≤
        (‖v₁ - v₂‖ + dist u₁ u₂) * (bieleckiRate A L r * bieleckiWeight A L s r) := by
    intro r hr
    let γ₁ := bieleckiCurve A L hT s v₁ u₁ r
    let γ₂ := bieleckiCurve A L hT s v₂ u₂ r
    have h1 : F₁ r - F₂ r = A r (γ₁ - γ₂) + (f r γ₁ - f r γ₂) := by
      simp only [F₁, F₂, γ₁, γ₂, map_sub]; abel
    have hK_eq : ‖A r‖ + L r = bieleckiRate A L r := by
      simp [bieleckiRate, max_eq_left (hL_nonneg r hr.1)]
    have hle1 : ‖F₁ r - F₂ r‖ ≤ (‖A r‖ + L r) * ‖γ₁ - γ₂‖ := by
      rw [h1]
      nlinarith [norm_add_le (A r (γ₁ - γ₂)) (f r γ₁ - f r γ₂), (A r).le_opNorm (γ₁ - γ₂),
        hf_lip r hr.1 γ₁ γ₂]
    rw [hK_eq] at hle1
    exact hle1.trans ((mul_le_mul_of_nonneg_left (norm_bieleckiCurve_sub_le L hT s v₁ v₂ u₁ u₂ r)
      (bieleckiRate_nonneg A L r)).trans_eq (by ring))
  have hKw_int : IntervalIntegrable
      (fun r ↦ bieleckiRate A L r * bieleckiWeight A L s r) volume (min s t.1) (max s t.1) := by
    have hw := continuousOn_bieleckiWeight hA hL_int hT s
    rw [← uIcc_of_le hT] at hw
    refine ((intervalIntegrable_bieleckiRate hA hL_int hT).mul_continuousOn hw).mono_set' ?_
    rw [uIoc_of_le min_le_max, uIoc_of_le hT]
    exact Ioc_subset_Ioc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have hdiff_norm_int :
      IntervalIntegrable (fun r ↦ ‖F₁ r - F₂ r‖) volume (min s t.1) (max s t.1) :=
    (hF₁_st.sub hF₂_st).norm.mono_set' (by rw [uIoc_of_le min_le_max]; rfl)
  have hnorm_le : ‖∫ r in s..t.1, (F₁ r - F₂ r)‖ ≤
      ∫ r in (min s t.1)..(max s t.1), ‖F₁ r - F₂ r‖ := by
    rcases le_total s t.1 with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact intervalIntegral.norm_integral_le_integral_norm hle
    · rw [min_eq_right hle, max_eq_left hle, intervalIntegral.integral_symm (a := t.1) (b := s),
        norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm hle
  have hmono_int : ∫ r in (min s t.1)..(max s t.1), ‖F₁ r - F₂ r‖ ≤
      ∫ r in (min s t.1)..(max s t.1),
        (‖v₁ - v₂‖ + dist u₁ u₂) * (bieleckiRate A L r * bieleckiWeight A L s r) :=
    intervalIntegral.integral_mono_on min_le_max hdiff_norm_int (hKw_int.const_mul _) fun r hr ↦
      hnorm_diff r ⟨(le_min hs.1 ht.1).trans hr.1, hr.2.trans (max_le hs.2 ht.2)⟩
  rw [intervalIntegral.integral_const_mul,
    integral_bieleckiRate_mul_weight hA hL_int hT hs ht] at hmono_int
  have hhalf : (bieleckiWeight A L s t.1 - 1) / 2 ≤ bieleckiWeight A L s t.1 / 2 := by linarith
  rw [intervalIntegral.integral_sub hF₁_st hF₂_st] at hnorm_le
  calc
    (bieleckiWeight A L s t.1)⁻¹ * ‖(∫ r in s..t.1, F₁ r) - ∫ r in s..t.1, F₂ r‖
        ≤ (bieleckiWeight A L s t.1)⁻¹ *
            ((‖v₁ - v₂‖ + dist u₁ u₂) * ((bieleckiWeight A L s t.1 - 1) / 2)) :=
          mul_le_mul_of_nonneg_left (hnorm_le.trans hmono_int) (inv_nonneg.mpr hw_pos.le)
    _ ≤ (bieleckiWeight A L s t.1)⁻¹ *
          ((‖v₁ - v₂‖ + dist u₁ u₂) * (bieleckiWeight A L s t.1 / 2)) := by gcongr
    _ = (‖v₁ - v₂‖ + dist u₁ u₂) / 2 := by field_simp [hw_pos.ne']

private lemma contractingWith_bieleckiPicardOp {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {f : ℝ → X → X}
    (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {L : ℝ → ℝ} (hL_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t)
    (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    (hf_lip : ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖f t x - f t y‖ ≤ L t * ‖x - y‖)
    {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (v : X) :
    ContractingWith (1 / 2 : ℝ≥0) (bieleckiPicardOp hA hf_cont hL_int hT hs v) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  have hbd := dist_bieleckiPicardOp_le hA hf_cont hL_nonneg hL_int hf_lip hT hs v v u₁ u₂
  rw [sub_self, norm_zero, zero_add] at hbd
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast]
  linarith

/-- Existence and joint continuity of the global nonlinear evolution family `U : ℝ → ℝ → X → X`
on `[0, ∞)` associated to `x' = A(t) x + f(t, x)` under a nonnegative locally
interval-integrable Lipschitz bound `L`. -/
theorem exists_isHalfLineNonlinearEvol_of_intervalIntegrable_lip [CompleteSpace X]
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {L : ℝ → ℝ} (hL_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t)
    (hL_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T)
    (hf_lip : ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖f t x - f t y‖ ≤ L t * ‖x - y‖) :
    ∃ U : ℝ → ℝ → X → X, IsHalfLineNonlinearEvol A f U ∧
      ContinuousOn (fun q : (ℝ × ℝ) × X ↦ U q.1.1 q.1.2 q.2) ((Ici 0 ×ˢ Ici 0) ×ˢ univ) := by
  let localSol (T : ℝ) (hT : 0 ≤ T) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (v : X) : ℝ → X :=
    bieleckiCurve A L hT s v
      (ContractingWith.fixedPoint _
        (contractingWith_bieleckiPicardOp hA hf_cont hL_nonneg hL_int hf_lip hT hs v))
  have hlocal_int : ∀ {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (v : X)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T),
      localSol T hT s hs v t = v + ∫ r in s..t,
        (A r (localSol T hT s hs v r) + f r (localSol T hT s hs v r)) := by
    intro T hT s hs v t ht
    have hc := contractingWith_bieleckiPicardOp hA hf_cont hL_nonneg hL_int hf_lip hT hs v
    have hpt := congrArg (fun w : ↥(Icc (0 : ℝ) T) →ᵇ X ↦ w ⟨t, ht⟩)
      (ContractingWith.fixedPoint_isFixedPt hc)
    rw [bieleckiPicardOp_apply, bieleckiPicardMap] at hpt
    dsimp only [bieleckiCurve] at hpt
    dsimp only [localSol, bieleckiCurve]
    rw [clampToIcc_of_mem hT ht, ← hpt, smul_inv_smul₀ (bieleckiWeight_pos A L s t).ne']
  have hlocal_uniq : ∀ {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
      {y : ℝ → X}, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Icc (0 : ℝ) T, y t = y s + ∫ r in s..t, (A r (y r) + f r (y r))) →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) T → y t = localSol T hT s hs (y s) t := by
    intro T hT s hs y hy_cont hy_int t ht
    have : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have h_inv_w : ContinuousOn (fun r ↦ (bieleckiWeight A L s r)⁻¹ • (y r - y s)) (Icc 0 T) :=
      ((continuousOn_bieleckiWeight hA hL_int hT s).inv₀
        (fun r _ ↦ (bieleckiWeight_pos A L s r).ne')).smul (hy_cont.sub continuousOn_const)
    let uy : ↥(Icc (0 : ℝ) T) →ᵇ X := BoundedContinuousFunction.mkOfCompact
      ⟨Set.domRestrict (Icc 0 T) (fun r ↦ (bieleckiWeight A L s r)⁻¹ • (y r - y s)),
        continuousOn_iff_continuous_domRestrict.mp h_inv_w⟩
    have hcurve_eq : ∀ r ∈ Icc (0 : ℝ) T, bieleckiCurve A L hT s (y s) uy r = y r := by
      intro r hr
      dsimp only [bieleckiCurve]
      rw [clampToIcc_of_mem hT hr]
      change y s + bieleckiWeight A L s r • ((bieleckiWeight A L s r)⁻¹ • (y r - y s)) = y r
      rw [smul_inv_smul₀ (bieleckiWeight_pos A L s r).ne', add_sub_cancel]
    have huy_fix : Function.IsFixedPt (bieleckiPicardOp hA hf_cont hL_int hT hs (y s)) uy := by
      ext ⟨r, hr⟩
      rw [bieleckiPicardOp_apply, bieleckiPicardMap]
      have hcongr : ∫ u in s..r,
          (A u (bieleckiCurve A L hT s (y s) uy u) + f u (bieleckiCurve A L hT s (y s) uy u)) =
          ∫ u in s..r, (A u (y u) + f u (y u)) :=
        intervalIntegral.integral_congr fun u hu ↦ by rw [hcurve_eq u (uIcc_subset_Icc hs hr hu)]
      have hsub_y : ∫ u in s..r, (A u (y u) + f u (y u)) = y r - y s := by
        rw [hy_int r hr]; abel
      dsimp only
      rw [hcongr, hsub_y]
      rfl
    have heq_fp := ContractingWith.fixedPoint_unique huy_fix
      (hf := contractingWith_bieleckiPicardOp hA hf_cont hL_nonneg hL_int hf_lip hT hs (y s))
    calc
      y t = bieleckiCurve A L hT s (y s) uy t := (hcurve_eq t ht).symm
      _ = localSol T hT s hs (y s) t := by dsimp only [localSol]; rw [heq_fp]
  have hlocal_lip : ∀ {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (v₁ v₂ : X)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T),
      ‖localSol T hT s hs v₁ t - localSol T hT s hs v₂ t‖ ≤
        2 * Real.exp (2 * bieleckiCumul A L T) * ‖v₁ - v₂‖ := by
    intro T hT s hs v₁ v₂ t ht
    have hc₁ := contractingWith_bieleckiPicardOp hA hf_cont hL_nonneg hL_int hf_lip hT hs v₁
    have hc₂ := contractingWith_bieleckiPicardOp hA hf_cont hL_nonneg hL_int hf_lip hT hs v₂
    have hdist_op := dist_bieleckiPicardOp_le hA hf_cont hL_nonneg hL_int hf_lip hT hs v₁ v₂
      (ContractingWith.fixedPoint _ hc₁) (ContractingWith.fixedPoint _ hc₂)
    rw [ContractingWith.fixedPoint_isFixedPt hc₁,
      ContractingWith.fixedPoint_isFixedPt hc₂] at hdist_op
    have hdist_u : dist (ContractingWith.fixedPoint _ hc₁) (ContractingWith.fixedPoint _ hc₂) ≤
        ‖v₁ - v₂‖ := by linarith
    have hw_le := bieleckiWeight_le_exp_cumul hA hL_int hT hs ht
    calc
      ‖localSol T hT s hs v₁ t - localSol T hT s hs v₂ t‖
          ≤ (‖v₁ - v₂‖ + dist (ContractingWith.fixedPoint _ hc₁)
              (ContractingWith.fixedPoint _ hc₂)) * bieleckiWeight A L s t :=
            norm_bieleckiCurve_sub_le L hT s v₁ v₂ _ _ t
      _ ≤ (‖v₁ - v₂‖ + ‖v₁ - v₂‖) * Real.exp (2 * bieleckiCumul A L T) := by
            gcongr; exact (bieleckiWeight_pos A L s t).le
      _ = 2 * Real.exp (2 * bieleckiCumul A L T) * ‖v₁ - v₂‖ := by ring
  let U (t s : ℝ) (v : X) : X :=
    if h : 0 ≤ t ∧ 0 ≤ s then
      localSol (max t s) (h.1.trans (le_max_left t s)) s ⟨h.2, le_max_right t s⟩ v t
    else v
  have hU_eq : ∀ {T : ℝ} (hT : 0 ≤ T) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
      (hs : s ∈ Icc (0 : ℝ) T) (v : X), U t s v = localSol T hT s hs v t := by
    intro T hT t s ht hs v
    dsimp only [U]
    split_ifs with h_nn
    · have hy_at_s : localSol T hT s hs v s = v := by simpa using hlocal_int hT hs v hs
      have heq := hlocal_uniq (ht.1.trans (le_max_left t s)) ⟨hs.1, le_max_right t s⟩
        (y := localSol T hT s hs v)
        ((continuousOn_bieleckiCurve hA hL_int hT s v _).mono
          (Icc_subset_Icc_right (max_le ht.2 hs.2)))
        (fun r hr ↦ by
          rw [hy_at_s]
          exact hlocal_int hT hs v ⟨hr.1, hr.2.trans (max_le ht.2 hs.2)⟩)
        ⟨ht.1, le_max_left t s⟩
      rw [hy_at_s] at heq
      exact heq.symm
    · exact absurd ⟨ht.1, hs.1⟩ h_nn
  have hdiag : ∀ t : ℝ, 0 ≤ t → ∀ x : X, U t t x = x := by
    intro t ht x
    rw [hU_eq ht ⟨ht, le_rfl⟩ ⟨ht, le_rfl⟩ x]
    simpa using hlocal_int ht ⟨ht, le_rfl⟩ x ⟨ht, le_rfl⟩
  have hsol : ∀ s : ℝ, 0 ≤ s → ∀ v : X, IsHalfLineNonlinearSol A f (fun t ↦ U t s v) := by
    intro s hs v
    refine IsHalfLineNonlinearIntegralSol.isHalfLineNonlinearSol hA hf_cont ?_
    rw [isHalfLineNonlinearIntegralSol_iff, isHalfLineForcedIntegralSol_iff]
    have hcont : ContinuousOn (fun t ↦ U t s v) (Ici 0) := by
      intro t₀ ht₀
      let T : ℝ := max t₀ s + 1
      have hT : 0 ≤ T := by linarith [le_max_left t₀ s, show (0 : ℝ) ≤ t₀ from ht₀]
      have hlt : t₀ < T := lt_add_of_le_of_pos (le_max_left t₀ s) zero_lt_one
      have hsT : s ∈ Icc (0 : ℝ) T :=
        ⟨hs, (le_max_right t₀ s).trans (le_add_of_nonneg_right zero_le_one)⟩
      have heq : EqOn (fun t ↦ U t s v) (localSol T hT s hsT v) (Ico 0 T) :=
        fun t ht ↦ hU_eq hT ⟨ht.1, ht.2.le⟩ hsT v
      have hcT : ContinuousWithinAt (localSol T hT s hsT v) (Ico 0 T) t₀ :=
        ((continuousOn_bieleckiCurve hA hL_int hT s v _).continuousWithinAt
          ⟨ht₀, hlt.le⟩).mono Ico_subset_Icc_self
      have hc_inter : ContinuousWithinAt (fun t ↦ U t s v) (Ici 0 ∩ Iio T) t₀ := by
        rw [Ici_inter_Iio]; exact hcT.congr heq (heq ⟨ht₀, hlt⟩)
      exact (continuousWithinAt_inter'
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))).mp hc_inter
    refine ⟨hcont, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
    let T : ℝ := max s (max t₁ t₂)
    have hT : 0 ≤ T := hs.trans (le_max_left _ _)
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, le_max_left _ _⟩
    have ht₁T : t₁ ∈ Icc (0 : ℝ) T := ⟨ht₁, (le_max_left t₁ t₂).trans (le_max_right _ _)⟩
    have ht₂T : t₂ ∈ Icc (0 : ℝ) T := ⟨ht₂, (le_max_right t₁ t₂).trans (le_max_right _ _)⟩
    let y : ℝ → X := localSol T hT s hsT v
    have hy_eq : ∀ r ∈ Icc (0 : ℝ) T, U r s v = y r := fun r hr ↦ hU_eq hT hr hsT v
    have hf_cont_Icc : ContinuousOn (fun r ↦ f r (y r)) (Icc 0 T) :=
      hf_cont.comp (continuousOn_id.prodMk (continuousOn_bieleckiCurve hA hL_int hT s v _))
        (fun _ hr ↦ ⟨hr.1, mem_univ _⟩)
    have hf_int_U : IntervalIntegrable (fun r ↦ f r (U r s v)) volume t₂ t₁ :=
      ((hf_cont_Icc.mono (uIcc_subset_Icc ht₂T ht₁T)).intervalIntegrable).congr fun r hr ↦ by
        rw [hy_eq r (uIcc_subset_Icc ht₂T ht₁T (uIoc_subset_uIcc hr))]
    refine ⟨hf_int_U, ?_⟩
    have hF_int : IntervalIntegrable (fun r ↦ A r (y r) + f r (y r)) volume 0 T := by
      have hc : ContinuousOn (fun r ↦ A r (y r) + f r (y r)) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        have hA_Icc : ContinuousOn A (Icc 0 T) := hA.mono (fun _ hr ↦ hr.1)
        exact (hA_Icc.clm_apply (continuousOn_bieleckiCurve hA hL_int hT s v _)).add hf_cont_Icc
      exact hc.intervalIntegrable
    have hF_int₁ : IntervalIntegrable (fun r ↦ A r (y r) + f r (y r)) volume s t₁ :=
      hF_int.mono_set' (by rw [uIoc_of_le hT]; exact uIoc_subset_Ioc_of_mem hsT ht₁T)
    have hF_int₂ : IntervalIntegrable (fun r ↦ A r (y r) + f r (y r)) volume s t₂ :=
      hF_int.mono_set' (by rw [uIoc_of_le hT]; exact uIoc_subset_Ioc_of_mem hsT ht₂T)
    have hy₁ := hlocal_int hT hsT v ht₁T
    have hy₂ := hlocal_int hT hsT v ht₂T
    have hsub := intervalIntegral.integral_interval_sub_left hF_int₁ hF_int₂
    have hcongr : ∫ r in t₂..t₁, (A r (y r) + f r (y r)) =
        ∫ r in t₂..t₁, (A r (U r s v) + f r (U r s v)) :=
      intervalIntegral.integral_congr fun r hr ↦ by rw [hy_eq r (uIcc_subset_Icc ht₂T ht₁T hr)]
    dsimp only [y] at hy_eq hy₁ hy₂ hsub hcongr
    rw [hy_eq t₁ ht₁T, hy_eq t₂ ht₂T, hy₁, hy₂, ← hcongr, ← hsub]
    abel
  have huniq : ∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
      ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → y t = U t s (y s) := by
    intro y hy t s ht hs
    have hy_int := (isHalfLineNonlinearIntegralSol_iff.trans isHalfLineForcedIntegralSol_iff).mp
      (hy.isHalfLineNonlinearIntegralSol hA hf_cont)
    let T : ℝ := max t s
    have hT : 0 ≤ T := ht.trans (le_max_left _ _)
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht, le_max_left _ _⟩
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, le_max_right _ _⟩
    rw [hU_eq hT htT hsT (y s)]
    exact hlocal_uniq hT hsT (hy_int.1.mono fun _ hr ↦ hr.1)
      (fun r hr ↦ (hy_int.2 r s hr.1 hs).2) htT
  have hcocycle : ∀ t s r : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ r → ∀ x : X,
      U t s (U s r x) = U t r x :=
    fun t s r ht hs hr x ↦ (huniq (fun τ ↦ U τ r x) (hsol r hr x) t s ht hs).symm
  have hjoint :
      ContinuousOn (fun q : (ℝ × ℝ) × X ↦ U q.1.1 q.1.2 q.2) ((Ici 0 ×ˢ Ici 0) ×ˢ univ) := by
    rintro ⟨⟨t₀, s₀⟩, v₀⟩ ⟨⟨ht₀, hs₀⟩, _⟩
    let T : ℝ := max t₀ s₀ + 1
    have hT : 0 ≤ T := by linarith [le_max_left t₀ s₀, show (0 : ℝ) ≤ t₀ from ht₀]
    let C : ℝ := 2 * Real.exp (2 * bieleckiCumul A L T)
    let 𝓝q := 𝓝[((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ×ˢ (univ : Set X))] ((t₀, s₀), v₀)
    have hsol_cont : ContinuousOn (fun r ↦ U r s₀ v₀) (Ici 0) :=
      ((isHalfLineNonlinearIntegralSol_iff.trans isHalfLineForcedIntegralSol_iff).mp
        ((hsol s₀ hs₀ v₀).isHalfLineNonlinearIntegralSol hA hf_cont)).1
    have ht_tend : Tendsto (fun q : (ℝ × ℝ) × X ↦ q.1.1) 𝓝q (𝓝[Ici 0] t₀) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_fst.comp continuous_fst).continuousAt.continuousWithinAt.tendsto,
          eventually_nhdsWithin_of_forall fun _ hq ↦ hq.1.1⟩
    have hs_tend : Tendsto (fun q : (ℝ × ℝ) × X ↦ q.1.2) 𝓝q (𝓝[Ici 0] s₀) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_snd.comp continuous_fst).continuousAt.continuousWithinAt.tendsto,
          eventually_nhdsWithin_of_forall fun _ hq ↦ hq.1.2⟩
    have hv_tend : Tendsto (fun q : (ℝ × ℝ) × X ↦ q.2) 𝓝q (𝓝 v₀) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht_lt : ∀ᶠ q : (ℝ × ℝ) × X in 𝓝q, q.1.1 < T :=
      ht_tend.eventually (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (lt_add_of_le_of_pos (le_max_left t₀ s₀) zero_lt_one)))
    have hs_lt : ∀ᶠ q : (ℝ × ℝ) × X in 𝓝q, q.1.2 < T :=
      hs_tend.eventually (mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (lt_add_of_le_of_pos (le_max_right t₀ s₀) zero_lt_one)))
    have hterm1 : Tendsto (fun q : (ℝ × ℝ) × X ↦ ‖q.2 - v₀‖) 𝓝q (𝓝 0) := by
      simpa using (hv_tend.sub (tendsto_const_nhds (x := v₀))).norm
    have hterm2 : Tendsto (fun q : (ℝ × ℝ) × X ↦ ‖U s₀ s₀ v₀ - U q.1.2 s₀ v₀‖) 𝓝q (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := U s₀ s₀ v₀)).sub
        ((hsol_cont s₀ hs₀).tendsto.comp hs_tend)).norm
    have hterm3 : Tendsto (fun q : (ℝ × ℝ) × X ↦ ‖U q.1.1 s₀ v₀ - U t₀ s₀ v₀‖) 𝓝q (𝓝 0) := by
      simpa using (((hsol_cont t₀ ht₀).tendsto.comp ht_tend).sub
        (tendsto_const_nhds (x := U t₀ s₀ v₀))).norm
    have hsum_tend : Tendsto
        (fun q : (ℝ × ℝ) × X ↦
          C * (‖q.2 - v₀‖ + ‖U s₀ s₀ v₀ - U q.1.2 s₀ v₀‖) + ‖U q.1.1 s₀ v₀ - U t₀ s₀ v₀‖)
        𝓝q (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).mul (hterm1.add hterm2)).add hterm3
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_tend)
    filter_upwards [ht_lt, hs_lt, self_mem_nhdsWithin] with q hqt hqs hq
    have hqt_Icc : q.1.1 ∈ Icc (0 : ℝ) T := ⟨hq.1.1, hqt.le⟩
    have hqs_Icc : q.1.2 ∈ Icc (0 : ℝ) T := ⟨hq.1.2, hqs.le⟩
    have hlip := hlocal_lip hT hqs_Icc q.2 (U q.1.2 s₀ v₀) hqt_Icc
    rw [← hU_eq hT hqt_Icc hqs_Icc q.2, ← hU_eq hT hqt_Icc hqs_Icc (U q.1.2 s₀ v₀)] at hlip
    change ‖U q.1.1 q.1.2 q.2 - U q.1.1 q.1.2 (U q.1.2 s₀ v₀)‖ ≤ C * ‖q.2 - U q.1.2 s₀ v₀‖ at hlip
    have htri1 : ‖U q.1.1 q.1.2 q.2 - U t₀ s₀ v₀‖ ≤
        ‖U q.1.1 q.1.2 q.2 - U q.1.1 q.1.2 (U q.1.2 s₀ v₀)‖ + ‖U q.1.1 s₀ v₀ - U t₀ s₀ v₀‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq
        (by rw [hcocycle q.1.1 q.1.2 s₀ hq.1.1 hq.1.2 hs₀ v₀])
    have htri2 : ‖q.2 - U q.1.2 s₀ v₀‖ ≤ ‖q.2 - v₀‖ + ‖U s₀ s₀ v₀ - U q.1.2 s₀ v₀‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (by rw [hdiag s₀ hs₀ v₀])
    calc
      ‖U q.1.1 q.1.2 q.2 - U t₀ s₀ v₀‖
          ≤ C * ‖q.2 - U q.1.2 s₀ v₀‖ + ‖U q.1.1 s₀ v₀ - U t₀ s₀ v₀‖ :=
        htri1.trans (add_le_add hlip le_rfl)
      _ ≤ C * (‖q.2 - v₀‖ + ‖U s₀ s₀ v₀ - U q.1.2 s₀ v₀‖) + ‖U q.1.1 s₀ v₀ - U t₀ s₀ v₀‖ := by
        gcongr
  have hsec_cont : ∀ s : ℝ, 0 ≤ s → ContinuousOn (fun p : ℝ × X ↦ U s p.1 p.2) (Ici 0 ×ˢ univ) :=
    fun s hs ↦ hjoint.comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
      (fun p hp ↦ ⟨⟨hs, hp.1⟩, mem_univ _⟩)
  exact ⟨U, isHalfLineNonlinearEvol_iff.mpr ⟨hdiag, hcocycle, hsec_cont, hsol, huniq⟩, hjoint⟩

end LocalPicard

/-! ### Locally integrable Lipschitz bound from center-zero standing assumptions -/

section CenterZero

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma norm_proj_diff_le_of_evol {ι : Type*} {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {f : ℝ → X → X} {μ : ι → ℝ → ℝ}
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (x y : X) :
    ‖P k t (f t x) - P k t (f t y)‖ ≤
      ‖halfLineLinearEvol A t s‖ * ‖(halfLineLinearEvol A s t).comp (P k t)‖ *
        μ k t * ‖x - y‖ := by
  let z : X := P k t (f t x) - P k t (f t y)
  have hk_all : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc := hk.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  have hz_eq : P k t z = z := by
    simp only [z, map_sub, hmulti.proj_idem_apply hk_all ht]
  have hz_evol : z = halfLineLinearEvol A t s (((halfLineLinearEvol A s t).comp (P k t)) z) := by
    rw [ContinuousLinearMap.comp_apply, hz_eq, halfLineLinearEvol_comp_symm_apply hA t s z]
  have hz_norm :
      ‖z‖ ≤ ‖halfLineLinearEvol A t s‖ * ‖(halfLineLinearEvol A s t).comp (P k t)‖ * ‖z‖ := by
    conv_lhs => rw [hz_evol]
    exact ((halfLineLinearEvol A t s).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (((halfLineLinearEvol A s t).comp (P k t)).le_opNorm z)
        (norm_nonneg _)) |>.trans_eq (by ring)
  have hlip := hf_lip k hk t ht x y
  exact hz_norm.trans
    ((mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq (by ring))

private lemma intervalIntegrable_mul_continuous_of_integrableOn_Ioc
    {a b : ℝ} (hab : a ≤ b) {h g : ℝ → ℝ}
    (hh : Continuous h) (hg : IntegrableOn g (Ioc a b) volume) :
    IntervalIntegrable (fun r ↦ h r * g r) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn (s := Icc a b)
  have hmeas : AEStronglyMeasurable (fun r ↦ h r * g r) (volume.restrict (Ioc a b)) :=
    hh.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hint : IntegrableOn (fun r ↦ h r * g r) (Ioc a b) volume := by
    refine (hg.norm.const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    calc
      ‖h r * g r‖ = ‖h r‖ * ‖g r‖ := norm_mul _ _
      _ ≤ M * ‖g r‖ := by gcongr; exact hM r ⟨hr.1.le, hr.2⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint

/-- Existence of a nonnegative locally interval-integrable Lipschitz bound `L` for `f` on
`[0, ∞)` when the center nonlinearity vanishes (`Kc = ∅` or `P k t (f t x) = 0` for `k ∈ Kc`),
derived from `IsContinuousMultiscale`, `HasContinuousStandingAssumptions`, and the componentwise
`μ k`-Lipschitz bounds along `Ks ∪ Ku`. -/
theorem exists_intervalIntegrable_lip_of_center_zero {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    (hKc : Kc = ∅ ∨ ∀ k ∈ Kc, ∀ t : ℝ, 0 ≤ t → ∀ x : X, P k t (f t x) = 0) :
    ∃ L : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 ≤ L t) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable L volume 0 T) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖f t x - f t y‖ ≤ L t * ‖x - y‖) := by
  rcases hasContinuousStandingAssumptions_iff.mp hstand with ⟨hstand₁, hstandKs, hstandKu⟩
  let L : ℝ → ℝ := fun t ↦
    (∑ k ∈ Ks, ‖halfLineLinearEvol A t (Nat.ceil t : ℝ)‖ *
      ‖(halfLineLinearEvol A (Nat.ceil t : ℝ) t).comp (P k t)‖ * μ k t) +
    (∑ k ∈ Ku, ‖halfLineLinearEvol A t 0‖ *
      ‖(halfLineLinearEvol A 0 t).comp (P k t)‖ * μ k t)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro t ht
    refine add_nonneg (Finset.sum_nonneg fun k hk ↦ ?_) (Finset.sum_nonneg fun k hk ↦ ?_)
    · have hμ := (hstand₁ k (Or.inl hk)).2.2.2.1 t ht; positivity
    · have hμ := (hstand₁ k (Or.inr hk)).2.2.2.1 t ht; positivity
  · intro T hT
    have hKs_int : ∀ k ∈ Ks, IntervalIntegrable
        (fun t ↦ ‖halfLineLinearEvol A t (Nat.ceil t : ℝ)‖ *
          ‖(halfLineLinearEvol A (Nat.ceil t : ℝ) t).comp (P k t)‖ * μ k t) volume 0 T := by
      intro k hk
      have hstep : ∀ m : ℕ, IntervalIntegrable
          (fun t ↦ ‖halfLineLinearEvol A t (Nat.ceil t : ℝ)‖ *
            ‖(halfLineLinearEvol A (Nat.ceil t : ℝ) t).comp (P k t)‖ * μ k t)
          volume (m : ℝ) ((m : ℝ) + 1) := by
        intro m
        have hceil : ∀ t ∈ Ioc (m : ℝ) ((m : ℝ) + 1), Nat.ceil t = m + 1 := fun t ht ↦
          (Nat.ceil_eq_iff (Nat.succ_ne_zero m)).mpr
            ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
        have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
        have hg_sub : IntervalIntegrable
            (fun t ↦ ‖(halfLineLinearEvol A ((m + 1 : ℕ) : ℝ) t).comp (P k t)‖ * μ k t)
            volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
          refine ((hstandKs k hk).2.2.1 ((m + 1 : ℕ) : ℝ) hm1_nn).mono_set' ?_
          rw [uIoc_of_le (by exact_mod_cast Nat.le_succ m), uIoc_of_le hm1_nn]
          exact Ioc_subset_Ioc (Nat.cast_nonneg m) le_rfl
        rw [Nat.cast_add, Nat.cast_one] at hg_sub
        have hg_Ioc : IntegrableOn
            (fun t ↦ ‖(halfLineLinearEvol A ((m : ℝ) + 1) t).comp (P k t)‖ * μ k t)
            (Ioc (m : ℝ) ((m : ℝ) + 1)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hm_le).mp hg_sub
        have hh_cont : Continuous (fun t : ℝ ↦ ‖halfLineLinearEvol A t ((m : ℝ) + 1)‖) :=
          ((continuous_halfLineLinearEvol hA).comp (continuous_id.prodMk continuous_const)).norm
        refine (intervalIntegrable_mul_continuous_of_integrableOn_Ioc hm_le hh_cont hg_Ioc).congr
          fun t ht ↦ ?_
        have hct : (Nat.ceil t : ℝ) = (m : ℝ) + 1 := by
          rw [hceil t (uIoc_of_le hm_le ▸ ht), Nat.cast_add, Nat.cast_one]
        simp only [hct, mul_assoc]
      have hnat : ∀ N : ℕ, IntervalIntegrable
          (fun t ↦ ‖halfLineLinearEvol A t (Nat.ceil t : ℝ)‖ *
            ‖(halfLineLinearEvol A (Nat.ceil t : ℝ) t).comp (P k t)‖ * μ k t)
          volume 0 (N : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ m ih => exact ih.trans (by simpa [Nat.cast_add, Nat.cast_one] using hstep m)
      refine (hnat (Nat.ceil T)).mono_set' ?_
      rw [uIoc_of_le hT, uIoc_of_le (Nat.cast_nonneg _)]
      exact Ioc_subset_Ioc_right (Nat.le_ceil T)
    have hKu_int : ∀ k ∈ Ku, IntervalIntegrable
        (fun t ↦ ‖halfLineLinearEvol A t 0‖ *
          ‖(halfLineLinearEvol A 0 t).comp (P k t)‖ * μ k t) volume 0 T := by
      intro k hk
      have hg_Ioc : IntegrableOn
          (fun t ↦ ‖(halfLineLinearEvol A 0 t).comp (P k t)‖ * μ k t) (Ioc 0 T) volume :=
        ((hstandKu k hk).2.2.1 0 le_rfl).mono_set (fun _ hr ↦ hr.1)
      have hh_cont : Continuous (fun t : ℝ ↦ ‖halfLineLinearEvol A t 0‖) :=
        ((continuous_halfLineLinearEvol hA).comp (continuous_id.prodMk continuous_const)).norm
      exact (intervalIntegrable_mul_continuous_of_integrableOn_Ioc hT hh_cont hg_Ioc).congr
        fun _ _ ↦ by ring
    exact ((IntervalIntegrable.sum Ks hKs_int).add (IntervalIntegrable.sum Ku hKu_int)).congr
      fun t _ ↦ by simp [L]
  · intro t ht x y
    have hsum_id : (∑ k ∈ Ks, P k t) + (∑ k ∈ Ku, P k t) + (∑ k ∈ Kc, P k t) =
        ContinuousLinearMap.id ℝ X :=
      (isContinuousMultiscale_iff.mp hmulti).2.2.2.1 t ht
    have hkc_zero : ∑ k ∈ Kc, P k t (f t x - f t y) = 0 := by
      rcases hKc with rfl | hKc_all
      · simp
      · exact Finset.sum_eq_zero fun k hk ↦ by
          rw [map_sub, hKc_all k hk t ht x, hKc_all k hk t ht y, sub_self]
    have hdecomp : f t x - f t y =
        (∑ k ∈ Ks, (P k t (f t x) - P k t (f t y))) +
          (∑ k ∈ Ku, (P k t (f t x) - P k t (f t y))) := by
      have hid := DFunLike.congr_fun hsum_id (f t x - f t y)
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.id_apply] at hid
      rw [hkc_zero, add_zero] at hid
      simpa only [map_sub] using hid.symm
    have hKs_le : ∑ k ∈ Ks, ‖P k t (f t x) - P k t (f t y)‖ ≤
        (∑ k ∈ Ks, ‖halfLineLinearEvol A t (Nat.ceil t : ℝ)‖ *
          ‖(halfLineLinearEvol A (Nat.ceil t : ℝ) t).comp (P k t)‖ * μ k t) * ‖x - y‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk ↦
        norm_proj_diff_le_of_evol hA hmulti hf_lip (Or.inl hk) ht (Nat.ceil t : ℝ) x y
    have hKu_le : ∑ k ∈ Ku, ‖P k t (f t x) - P k t (f t y)‖ ≤
        (∑ k ∈ Ku, ‖halfLineLinearEvol A t 0‖ *
          ‖(halfLineLinearEvol A 0 t).comp (P k t)‖ * μ k t) * ‖x - y‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk ↦
        norm_proj_diff_le_of_evol hA hmulti hf_lip (Or.inr hk) ht 0 x y
    have hnorm_sum : ‖f t x - f t y‖ ≤
        (∑ k ∈ Ks, ‖P k t (f t x) - P k t (f t y)‖) +
          (∑ k ∈ Ku, ‖P k t (f t x) - P k t (f t y)‖) := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    exact hnorm_sum.trans ((add_le_add hKs_le hKu_le).trans_eq (by simp only [L, add_mul]))

/-- Existence and joint continuity of the global nonlinear evolution family `U : ℝ → ℝ → X → X`
on `[0, ∞)` associated to `x' = A(t) x + f(t, x)` under `IsContinuousMultiscale`,
`HasContinuousStandingAssumptions`, componentwise `μ k`-Lipschitz bounds along `Ks ∪ Ku`,
and vanishing center nonlinearity (`Kc = ∅` or `P k t (f t x) = 0` for `k ∈ Kc`). -/
theorem exists_isHalfLineNonlinearEvol_of_center_zero {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    (hKc : Kc = ∅ ∨ ∀ k ∈ Kc, ∀ t : ℝ, 0 ≤ t → ∀ x : X, P k t (f t x) = 0) :
    ∃ U : ℝ → ℝ → X → X, IsHalfLineNonlinearEvol A f U ∧
      ContinuousOn (fun q : (ℝ × ℝ) × X ↦ U q.1.1 q.1.2 q.2) ((Ici 0 ×ˢ Ici 0) ×ˢ univ) := by
  obtain ⟨L, hL_nonneg, hL_int, hL_lip⟩ :=
    exists_intervalIntegrable_lip_of_center_zero hA hmulti hstand hf_lip hKc
  exact exists_isHalfLineNonlinearEvol_of_intervalIntegrable_lip hA hf_cont hL_nonneg hL_int
    hL_lip

end CenterZero

end Papers.arxiv_2203_03694
