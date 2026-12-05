module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Yarcev, "Limit case of
   Hardy-Littlewood-Sobolev inequality for martingales", arXiv:2212.12080,
   https://arxiv.org/abs/2212.12080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12080.ConjugateContinuity
public import Papers.arxiv_2212_12080.H1BMODuality

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Martingale.Convergence

/-!
# Limit Case of the Martingale Hardy-Littlewood-Sobolev Inequality (`L^r → BMO`)

Formalizes Theorem 2.2 (`main.tex:81-86, 259`) of Dmitry Yarcev,
*Limit case of Hardy--Littlewood--Sobolev inequality for martingales* (`arXiv:2212.12080`):
for all `1 < r < ∞` and `α = 1 / r`, the martingale Riesz potential `I_α` maps `L^r(X)`
continuously into `BMO(X, {ℱ_n})`, with the partial sums `I_{α,N}[F]` converging in `BMO` and
satisfying `‖I_α[F]‖_{BMO} ≤ C(r) ‖F‖_{L^r}`.

## Main declarations

* `Papers.arxiv_2212_12080.rieszPotentialLimit`: the `L^{1/α}` limit `I_α[F]` of the partial
  sums `I_{α,N}[F]` for `α > 0`.
* `rieszPotential_continuous_Lp_to_BMO`: Theorem 2.2, proving `BMO` convergence of `I_{α,N}[F]` to
  `rieszPotentialLimit ℱ P (1 / r) F` and the bound `‖I_α[F]‖_{BMO} ≤ C(r) ‖F‖_{L^r}`.

## Source correspondence

* Section 2 (`main.tex:81-86`):
  `rieszPotentialLimit`, `rieszPotential_continuous_Lp_to_BMO`.
* Section 8 (`main.tex:259`): `rieszPotential_continuous_Lp_to_BMO`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2212_12080

/-! ### `L^r` convergence of `I_{α,N}[F]` and Theorem 2.2 (`L^r → BMO`) -/

section MainTheorem

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The `L^{1/α}` limit `I_α[F] = lim_{N → ∞} ∑_{n=1}^N M_n (E_n - E_{n-1}) F`
(`main.tex:70, 82`) for `α > 0`. -/
@[expose] noncomputable def rieszPotentialLimit (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (α : ℝ)
    (F : Ω → ℝ) : Ω → ℝ :=
  @dite _ (∃ u : Lp ℝ (ENNReal.ofReal (1 / α)) P,
      Tendsto (fun N ↦ eLpNorm (rieszPotentialPartial ℱ P α N F - (u : Ω → ℝ))
        (ENNReal.ofReal (1 / α)) P) atTop (𝓝 0))
    (Classical.propDecidable _)
    (fun h ↦ ((Classical.choose h : Lp ℝ (ENNReal.ofReal (1 / α)) P) : Ω → ℝ))
    (fun _ ↦ 0)

private lemma eLpNorm_le_of_dual_pairing {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 1 < r) {U : Ω → ℝ} (hU : MemLp U (ENNReal.ofReal r) P)
    {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ g : Ω → ℝ, StronglyMeasurable[mΩ] g → (∃ M : ℝ, ∀ ω, |g ω| ≤ M) →
      |∫ ω, U ω * g ω ∂P| ≤
        K * (eLpNorm g (ENNReal.ofReal (r / (r - 1))) P).toReal) :
    eLpNorm U (ENNReal.ofReal r) P ≤ ENNReal.ofReal K := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le
  set q : ℝ := r / (r - 1)
  have hq0 : 0 < q := div_pos hr0 hr1
  have hrq_exp : (r - 1) * q = r := by dsimp only [q]; field_simp [hr1.ne']
  set U' : Ω → ℝ := hU.aestronglyMeasurable.mk U
  have hU'_meas : StronglyMeasurable[mΩ] U' := hU.aestronglyMeasurable.stronglyMeasurable_mk
  have hU_ae : U =ᵐ[P] U' := hU.aestronglyMeasurable.ae_eq_mk
  have hU'_mem : MemLp U' (ENNReal.ofReal r) P := hU.ae_eq hU_ae
  let trunc (M : ℕ) (ω : Ω) : ℝ := max (-(M : ℝ)) (min (M : ℝ) (U' ω))
  have htrunc_meas : ∀ M : ℕ, StronglyMeasurable[mΩ] (trunc M) := fun M ↦
    stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hU'_meas)
  have htrunc_bdd : ∀ (M : ℕ) (ω : Ω), |trunc M ω| ≤ (M : ℝ) := fun M ω ↦
    abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have htrunc_mem : ∀ M : ℕ, MemLp (trunc M) (ENNReal.ofReal r) P := fun M ↦
    MemLp.of_bound (htrunc_meas M).aestronglyMeasurable (M : ℝ)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using htrunc_bdd M ω)
  have htrunc_le_K : ∀ M : ℕ, (eLpNorm (trunc M) (ENNReal.ofReal r) P).toReal ≤ K := by
    intro M
    set A : ℝ := (eLpNorm (trunc M) (ENNReal.ofReal r) P).toReal
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ A) with hA0 | hA_pos
    · linarith
    · let g : Ω → ℝ := fun ω ↦ (Real.sign (trunc M ω) * |trunc M ω| ^ (r - 1)) / A ^ (r - 1)
      have hg_meas : StronglyMeasurable[mΩ] g := by
        have hm_t : Measurable (trunc M) := (htrunc_meas M).measurable
        have hm_sign : Measurable (fun ω ↦ Real.sign (trunc M ω)) :=
          Measurable.ite (measurableSet_lt hm_t measurable_const) measurable_const
            (Measurable.ite (measurableSet_lt measurable_const hm_t) measurable_const
              measurable_const)
        have hm_abs : Measurable (fun ω ↦ |trunc M ω|) := by
          simpa [Real.norm_eq_abs] using hm_t.norm
        exact ((hm_sign.mul (hm_abs.pow_const (r - 1))).div_const _).stronglyMeasurable
      have hg_abs : ∀ ω : Ω, |g ω| = |trunc M ω| ^ (r - 1) / A ^ (r - 1) := fun ω ↦ by
        dsimp only [g]
        rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_pos (Real.rpow_pos_of_pos hA_pos _)]
        by_cases ht0 : trunc M ω = 0
        · simp [ht0, Real.zero_rpow hr1.ne']
        · rcases lt_or_gt_of_ne ht0 with hlt | hgt
          · simp [Real.sign_of_neg hlt, A]
          · simp [Real.sign_of_pos hgt, A]
      have hg_bdd : ∀ ω : Ω, |g ω| ≤ (M : ℝ) ^ (r - 1) / A ^ (r - 1) := fun ω ↦ by
        rw [hg_abs]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) (htrunc_bdd M ω) hr1.le)
          (Real.rpow_nonneg hA_pos.le _)
      have hg_mem_q : MemLp g (ENNReal.ofReal q) P := MemLp.of_bound hg_meas.aestronglyMeasurable
        ((M : ℝ) ^ (r - 1) / A ^ (r - 1))
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
      have hg_norm : (eLpNorm g (ENNReal.ofReal q) P).toReal = 1 := by
        have hg_rpow : (fun ω ↦ |g ω| ^ q) = fun ω ↦ |trunc M ω| ^ r / A ^ r := by
          ext ω
          rw [hg_abs,
            Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hA_pos.le _),
            ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hA_pos.le, hrq_exp]
        have h1 : ∫ ω, |g ω| ^ q ∂P = (eLpNorm g (ENNReal.ofReal q) P).toReal ^ q := by
          have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
            ENNReal.ofReal_ne_top hg_mem_q.aestronglyMeasurable
          rw [ENNReal.toReal_ofReal hq0.le] at h
          have hl : ∫⁻ ω, ‖g ω‖ₑ ^ q ∂P = eLpNorm g (ENNReal.ofReal q) P ^ q := by
            rw [h, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            ((hg_mem_q.aestronglyMeasurable.norm).aemeasurable.pow_const q).aestronglyMeasurable]
          have hc : ∫⁻ ω, ENNReal.ofReal (|g ω| ^ q) ∂P = ∫⁻ ω, ‖g ω‖ₑ ^ q ∂P :=
            lintegral_congr fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
          rw [hc, hl, ENNReal.toReal_rpow]
        have h2 : ∫ ω, |trunc M ω| ^ r ∂P = A ^ r := by
          have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
            ENNReal.ofReal_ne_top (htrunc_mem M).aestronglyMeasurable
          rw [ENNReal.toReal_ofReal hr0.le] at h
          have hl : ∫⁻ ω, ‖trunc M ω‖ₑ ^ r ∂P = eLpNorm (trunc M) (ENNReal.ofReal r) P ^ r := by
            rw [h, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
            (((htrunc_mem M).aestronglyMeasurable.norm).aemeasurable.pow_const
              r).aestronglyMeasurable]
          have hc : ∫⁻ ω, ENNReal.ofReal (|trunc M ω| ^ r) ∂P = ∫⁻ ω, ‖trunc M ω‖ₑ ^ r ∂P :=
            lintegral_congr fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
          rw [hc, hl, ENNReal.toReal_rpow]
        rw [hg_rpow, integral_div, h2, div_self (Real.rpow_pos_of_pos hA_pos r).ne'] at h1
        by_contra hne
        have hpos_eLp : 0 < (eLpNorm g (ENNReal.ofReal q) P).toReal := by
          by_contra hle0
          have heq0 : (eLpNorm g (ENNReal.ofReal q) P).toReal = 0 :=
            le_antisymm (not_lt.mp hle0) ENNReal.toReal_nonneg
          rw [heq0, Real.zero_rpow hq0.ne'] at h1; linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := Real.rpow_lt_one hpos_eLp.le hlt hq0; linarith
        · have := Real.one_lt_rpow hgt hq0; linarith
      have h_pt : ∀ ω : Ω, |trunc M ω| ^ r / A ^ (r - 1) ≤ U' ω * g ω := fun ω ↦ by
        dsimp only [g]; rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hA_pos.le _)
        have hfac : |trunc M ω| ^ r = |trunc M ω| * |trunc M ω| ^ (r - 1) := by
          rcases eq_or_lt_of_le (abs_nonneg (trunc M ω)) with h0 | hp
          · simp [← h0, Real.zero_rpow hr0.ne']
          · conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hp, Real.rpow_one]
        rcases lt_trichotomy (U' ω) 0 with hlt | heq | hgt
        · by_cases hM0 : M = 0
          · simp [hM0, trunc, Real.zero_rpow hr0.ne']
          · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
            have ht_neg : trunc M ω < 0 := by
              dsimp only [trunc]
              rw [min_eq_right (hlt.le.trans (Nat.cast_nonneg M))]
              exact max_lt (by linarith) hlt
            have ht_abs : |trunc M ω| ≤ |U' ω| := by
              dsimp only [trunc]
              rw [min_eq_right (hlt.le.trans (Nat.cast_nonneg M)), abs_of_neg hlt,
                abs_of_nonpos (max_le (by linarith) hlt.le)]
              linarith [le_max_right (-(M : ℝ)) (U' ω)]
            rw [Real.sign_of_neg ht_neg,
              show U' ω * (-1 * |trunc M ω| ^ (r - 1)) = |U' ω| * |trunc M ω| ^ (r - 1) by
                rw [abs_of_neg hlt]; ring, hfac]
            exact mul_le_mul_of_nonneg_right ht_abs (Real.rpow_nonneg (abs_nonneg _) _)
        · simp [heq, trunc, Real.zero_rpow hr0.ne']
        · by_cases hM0 : M = 0
          · simp [hM0, trunc, Real.zero_rpow hr0.ne']
          · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
            have ht_pos : 0 < trunc M ω := by
              dsimp only [trunc]
              rw [max_eq_right ((by linarith : -(M : ℝ) ≤ 0).trans (le_min hM_pos.le hgt.le))]
              exact lt_min hM_pos hgt
            have ht_abs : |trunc M ω| ≤ |U' ω| := by
              dsimp only [trunc]
              rw [max_eq_right ((by linarith : -(M : ℝ) ≤ 0).trans (le_min hM_pos.le hgt.le)),
                abs_of_pos hgt, abs_of_nonneg (le_min hM_pos.le hgt.le)]
              exact min_le_right _ _
            rw [Real.sign_of_pos ht_pos,
              show U' ω * (1 * |trunc M ω| ^ (r - 1)) = |U' ω| * |trunc M ω| ^ (r - 1) by
                rw [abs_of_pos hgt]; ring, hfac]
            exact mul_le_mul_of_nonneg_right ht_abs (Real.rpow_nonneg (abs_nonneg _) _)
      have htr_int : Integrable (fun ω ↦ |trunc M ω| ^ r) P :=
        ((htrunc_mem M).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
          ENNReal.ofReal_ne_top).congr
          (Eventually.of_forall fun ω ↦ by
            simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le])
      have hU'g_int : Integrable (fun ω ↦ U' ω * g ω) P :=
        (hU'_mem.mono_exponent hr_ge1).integrable_mul
          (MemLp.of_bound (p := ∞) hg_meas.aestronglyMeasurable ((M : ℝ) ^ (r - 1) / A ^ (r - 1))
            (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω))
      have htr_eq : ∫ ω, |trunc M ω| ^ r ∂P = A ^ r := by
        have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
          ENNReal.ofReal_ne_top (htrunc_mem M).aestronglyMeasurable
        rw [ENNReal.toReal_ofReal hr0.le] at h
        have hl : ∫⁻ ω, ‖trunc M ω‖ₑ ^ r ∂P = eLpNorm (trunc M) (ENNReal.ofReal r) P ^ r := by
          rw [h, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
        rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
          htr_int.aestronglyMeasurable]
        have hc : ∫⁻ ω, ENNReal.ofReal (|trunc M ω| ^ r) ∂P = ∫⁻ ω, ‖trunc M ω‖ₑ ^ r ∂P :=
          lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
        rw [hc, hl, ENNReal.toReal_rpow]
      have hA_le : A ≤ ∫ ω, U ω * g ω ∂P := by
        have hUg_congr : ∫ ω, U ω * g ω ∂P = ∫ ω, U' ω * g ω ∂P :=
          integral_congr_ae (hU_ae.mono fun ω (hω : U ω = U' ω) ↦ by simp only [hω])
        rw [hUg_congr]
        have hm := integral_mono (htr_int.div_const _) hU'g_int h_pt
        rw [integral_div, htr_eq, ← Real.rpow_sub hA_pos, sub_sub_cancel, Real.rpow_one] at hm
        exact hm
      have hp := hpair g hg_meas ⟨(M : ℝ) ^ (r - 1) / A ^ (r - 1), hg_bdd⟩
      rw [hg_norm, mul_one] at hp
      exact hA_le.trans ((le_abs_self _).trans hp)
  have hm_enorm : ∀ M : ℕ, Measurable (fun ω ↦ ‖trunc M ω‖ₑ ^ r) := fun M ↦
    (htrunc_meas M).measurable.eNorm.pow_const r
  have hmono_enorm : Monotone (fun M ω ↦ ‖trunc M ω‖ₑ ^ r) := fun M₁ M₂ hM ω ↦ by
    have hM' : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hM
    have habs : |trunc M₁ ω| ≤ |trunc M₂ ω| := by
      dsimp only [trunc]
      rcases le_total (U' ω) 0 with hle0 | hge0
      · rw [min_eq_right (hle0.trans (Nat.cast_nonneg M₁)),
          min_eq_right (hle0.trans (Nat.cast_nonneg M₂)),
          abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg M₁)) hle0),
          abs_of_nonpos (max_le (neg_nonpos.mpr (Nat.cast_nonneg M₂)) hle0)]
        linarith [max_le_max_right (U' ω) (neg_le_neg hM')]
      · rw [max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg M₁)).trans
            (le_min (Nat.cast_nonneg M₁) hge0)),
          max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg M₂)).trans
            (le_min (Nat.cast_nonneg M₂) hge0)),
          abs_of_nonneg (le_min (Nat.cast_nonneg M₁) hge0),
          abs_of_nonneg (le_min (Nat.cast_nonneg M₂) hge0)]
        exact min_le_min_right (U' ω) hM'
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal habs) hr0.le
  have hsup_enorm : ∀ ω : Ω, (⨆ M : ℕ, ‖trunc M ω‖ₑ ^ r) = ‖U' ω‖ₑ ^ r := fun ω ↦ by
    refine le_antisymm (iSup_le fun M ↦ ?_) ?_
    · have habs : |trunc M ω| ≤ |U' ω| := by
        dsimp only [trunc]; have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; rw [abs_le]
        refine ⟨?_, max_le (by linarith [abs_nonneg (U' ω)])
          ((min_le_right _ _).trans (le_abs_self _))⟩
        rcases le_total (U' ω) (M : ℝ) with h | h
        · exact (neg_abs_le (U' ω)).trans (le_max_of_le_right (le_min h le_rfl))
        · have habsU : |U' ω| = U' ω := abs_of_nonneg (hM0.trans h)
          exact le_max_of_le_left (by linarith)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal habs) hr0.le
    · obtain ⟨M, hM⟩ := exists_nat_ge |U' ω|
      refine le_iSup_of_le M ?_
      have heq : trunc M ω = U' ω := by
        dsimp only [trunc]
        rw [min_eq_right ((le_abs_self (U' ω)).trans hM),
          max_eq_right (by linarith [neg_abs_le (U' ω)])]
      rw [heq]
  have hlint_le : ∫⁻ ω, ‖U ω‖ₑ ^ r ∂P ≤ ENNReal.ofReal K ^ r := by
    have hcongr : ∫⁻ ω, ‖U ω‖ₑ ^ r ∂P = ∫⁻ ω, ‖U' ω‖ₑ ^ r ∂P :=
      lintegral_congr_ae (hU_ae.mono fun ω hω ↦ by simp [hω])
    rw [hcongr, ← lintegral_congr hsup_enorm, lintegral_iSup hm_enorm hmono_enorm]
    refine iSup_le fun M ↦ ?_
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.ofReal_ne_top (htrunc_mem M).aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hr0.le] at h1
    have hl : ∫⁻ ω, ‖trunc M ω‖ₑ ^ r ∂P = eLpNorm (trunc M) (ENNReal.ofReal r) P ^ r := by
      rw [h1, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    rw [hl, ← ENNReal.ofReal_toReal (htrunc_mem M).eLpNorm_ne_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
      ENNReal.ofReal_rpow_of_nonneg hK hr0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ENNReal.toReal_nonneg (htrunc_le_K M) hr0.le)
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top hU.aestronglyMeasurable
  rw [h1, ENNReal.toReal_ofReal hr0.le]
  calc
    (∫⁻ ω, ‖U ω‖ₑ ^ r ∂P) ^ (1 / r)
      ≤ (ENNReal.ofReal K ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = ENNReal.ofReal K := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

private lemma rieszPotentialPartial_sub_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (_hℱ : IsAtomicFiltration ℱ) {α : ℝ} (_hα : 0 ≤ α)
    {M N : ℕ} (_hMN : M ≤ N) {F : Ω → ℝ} (hF : Integrable F P) :
    rieszPotentialPartial ℱ P α N F - rieszPotentialPartial ℱ P α M F =ᵐ[P]
      rieszPotentialPartial ℱ P α N (F - condExpOp P ℱ M F) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, rieszPotentialTerm ℱ P α n (F - condExpOp P ℱ M F) ω =
        if M < n then rieszPotentialTerm ℱ P α n F ω else 0 := by
    intro n _
    have hEM_int : Integrable (condExpOp P ℱ M F) P := integrable_condExpOp M F
    have h1 : condExpOp P ℱ n (F - condExpOp P ℱ M F) =ᵐ[P]
        condExpOp P ℱ n F - condExpOp P ℱ (min n M) F := by
      filter_upwards [condExp_sub hF hEM_int (ℱ n),
        condExpOp_comp (P := P) (ℱ := ℱ) n M F] with ω ha hb
      dsimp only [condExpOp_def] at ha hb ⊢
      simp only [Pi.sub_apply] at ha ⊢
      rw [ha, hb]
    have h2 : condExpOp P ℱ (n - 1) (F - condExpOp P ℱ M F) =ᵐ[P]
        condExpOp P ℱ (n - 1) F - condExpOp P ℱ (min (n - 1) M) F := by
      filter_upwards [condExp_sub hF hEM_int (ℱ (n - 1)),
        condExpOp_comp (P := P) (ℱ := ℱ) (n - 1) M F] with ω ha hb
      dsimp only [condExpOp_def] at ha hb ⊢
      simp only [Pi.sub_apply] at ha ⊢
      rw [ha, hb]
    by_cases hMn : M < n
    · have hmin1 : min n M = M := min_eq_right hMn.le
      have hmin2 : min (n - 1) M = M := min_eq_right (Nat.le_pred_of_lt hMn)
      filter_upwards [h1, h2] with ω ha hb
      simp only [hMn, ↓reduceIte, rieszPotentialTerm_def, atomMulOp_def, Pi.sub_apply]
      rw [ha, hb, hmin1, hmin2]
      simp only [Pi.sub_apply]
      ring
    · have hnM : n ≤ M := not_lt.mp hMn
      have hmin1 : min n M = n := min_eq_left hnM
      have hmin2 : min (n - 1) M = n - 1 := min_eq_left ((Nat.sub_le n 1).trans hnM)
      filter_upwards [h1, h2] with ω ha hb
      simp only [hMn, ↓reduceIte, rieszPotentialTerm_def, atomMulOp_def, Pi.sub_apply]
      rw [ha, hb, hmin1, hmin2]
      simp only [Pi.sub_apply]
      ring
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm] with ω hω
  simp only [Pi.sub_apply, rieszPotentialPartial_def]
  rw [Finset.sum_congr rfl hω, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilter : (Finset.Icc 1 N).filter (fun n ↦ M < n) = Finset.Icc (M + 1) N := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilter]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma rieszPotentialPartial_eLpNorm_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ) {r : ℝ} (hr : 1 < r)
    {K : ℝ} (hK : 0 ≤ K)
    (hconj : ∀ g : Ω → ℝ, MemLp g (ENNReal.ofReal (r / (r - 1))) P → ∀ N : ℕ,
      eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g)
        (ENNReal.ofReal (r / (r - 1))) P ≤
        ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal (r / (r - 1))) P)
    (N : ℕ) {F : Ω → ℝ} (hF : MemLp F (ENNReal.ofReal r) P) :
    eLpNorm (rieszPotentialPartial ℱ P (1 / r) N F) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal K * eLpNorm F (ENNReal.ofReal r) P := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  set q : ℝ := r / (r - 1)
  have hq : 1 < q := by dsimp [q]; rw [one_lt_div hr1]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hconj_exp : Real.HolderConjugate r q := by
    rw [Real.holderConjugate_iff]; refine ⟨hr, ?_⟩
    dsimp [q]; field_simp [hr1.ne', hr0.ne']; ring
  have hconj_enn : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal q) :=
    hconj_exp.ennrealOfReal
  have hr_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  have hI_mem : MemLp (rieszPotentialPartial ℱ P (1 / r) N F) (ENNReal.ofReal r) P :=
    rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 N hF
  set C_F : ℝ := K * (eLpNorm F (ENNReal.ofReal r) P).toReal
  have hCF_nn : 0 ≤ C_F := mul_nonneg hK ENNReal.toReal_nonneg
  have hdual := eLpNorm_le_of_dual_pairing hr hI_mem hCF_nn fun g hg_meas ⟨M, hg_bdd⟩ ↦ ?_
  · have hCF_eq : ENNReal.ofReal C_F = ENNReal.ofReal K * eLpNorm F (ENNReal.ofReal r) P := by
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hF.eLpNorm_ne_top]
    rwa [hCF_eq] at hdual
  · have hg_q : MemLp g (ENNReal.ofReal q) P := MemLp.of_bound hg_meas.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
    have hIg_q : MemLp (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P :=
      conjRieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hq_ge1 N hg_q
    have hpair_eq := integral_rieszPotentialPartial_mul_eq (P := P) hℱ (α := 1 / r) (by positivity)
      hr_ge1 hq_ge1 N hF hg_q
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj_exp
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hF.norm hIg_q.norm
    have hnF : (∫ ω, |F ω| ^ r ∂P) ^ (1 / r) = (eLpNorm F (ENNReal.ofReal r) P).toReal := by
      have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
        ENNReal.ofReal_ne_top hF.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hr0.le] at h1
      have hF_int_r : Integrable (fun ω ↦ |F ω| ^ r) P :=
        (hF.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).congr
          (Eventually.of_forall fun ω ↦ by
            simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le])
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
        hF_int_r.aestronglyMeasurable]
      have hc : ∫⁻ ω, ENNReal.ofReal (|F ω| ^ r) ∂P = ∫⁻ ω, ‖F ω‖ₑ ^ r ∂P :=
        lintegral_congr fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
      rw [hc, h1, ENNReal.toReal_rpow]
    have hnIg : (∫ ω, |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q ∂P) ^ (1 / q) =
        (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P).toReal := by
      have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hIg_q.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hq0.le] at h1
      have hIg_int_q : Integrable (fun ω ↦ |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q) P :=
        (hIg_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).congr
          (Eventually.of_forall fun ω ↦ by
            simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le])
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
        hIg_int_q.aestronglyMeasurable]
      have hc : ∫⁻ ω, ENNReal.ofReal (|conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q) ∂P =
          ∫⁻ ω, ‖conjRieszPotentialPartial ℱ P (1 / r) N g ω‖ₑ ^ q ∂P :=
        lintegral_congr fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      rw [hc, h1, ENNReal.toReal_rpow]
    have hIg_real :
        (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P).toReal ≤
          K * (eLpNorm g (ENNReal.ofReal q) P).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_q.eLpNorm_ne_top) (hconj g hg_q N)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at h1
    calc
      |∫ ω, rieszPotentialPartial ℱ P (1 / r) N F ω * g ω ∂P|
        = |∫ ω, F ω * conjRieszPotentialPartial ℱ P (1 / r) N g ω ∂P| := by rw [hpair_eq]
      _ ≤ ∫ ω, |F ω * conjRieszPotentialPartial ℱ P (1 / r) N g ω| ∂P :=
          abs_integral_le_integral_abs
      _ = ∫ ω, |F ω| * |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ∂P := by
          simp_rw [abs_mul]
      _ ≤ (∫ ω, |F ω| ^ r ∂P) ^ (1 / r) *
            (∫ ω, |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q ∂P) ^ (1 / q) := hholder
      _ = (eLpNorm F (ENNReal.ofReal r) P).toReal *
            (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P).toReal := by
          rw [hnF, hnIg]
      _ ≤ (eLpNorm F (ENNReal.ofReal r) P).toReal *
            (K * (eLpNorm g (ENNReal.ofReal q) P).toReal) :=
          mul_le_mul_of_nonneg_left hIg_real ENNReal.toReal_nonneg
      _ = C_F * (eLpNorm g (ENNReal.ofReal q) P).toReal := by dsimp [C_F]; ring

private lemma tendsto_eLpNorm_condExp_iSup {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {r : ℝ} (hr : 1 < r) {F : Ω → ℝ} (hF : MemLp F (ENNReal.ofReal r) P) :
    Tendsto (fun M ↦ eLpNorm (P[F | ⨆ n, ℱ n] - condExpOp P ℱ M F) (ENNReal.ofReal r) P)
      atTop (𝓝 0) := by
  have hr_enn : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hr
  have hr_top : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  set F_inf : Ω → ℝ := P[F | ⨆ n, ℱ n]
  have hFinf_mem : MemLp F_inf (ENNReal.ofReal r) P := hF.condExp hr_enn.le
  set X : ℕ → Ω → ℝ := fun M ω ↦ condExpOp P ℱ M F ω
  have hX_mart : Martingale X ℱ P := martingale_condExp F ℱ P
  have hX_bdd : ∀ M : ℕ, eLpNorm (X M) (ENNReal.ofReal r) P ≤
      (eLpNorm F (ENNReal.ofReal r) P).toNNReal := fun M ↦ by
    rw [ENNReal.coe_toNNReal hF.eLpNorm_ne_top]
    exact eLpNorm_condExp_le_eLpNorm (p := ENNReal.ofReal r) (m := ℱ M) F hr_enn.le
  have hconv := hX_mart.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd hr_enn hr_top hX_bdd
  have hae_lim := hX_mart.ae_tendsto_limitProcess_of_eLpNorm_bdd hr_enn.le hX_bdd
  have hae_inf : ∀ᵐ ω ∂P, Tendsto (fun M ↦ X M ω) atTop (𝓝 (F_inf ω)) := tendsto_ae_condExp F
  have hlim_eq : F_inf =ᵐ[P] ℱ.limitProcess X P := by
    filter_upwards [hae_inf, hae_lim] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  refine hconv.congr fun M ↦ ?_
  rw [eLpNorm_sub_comm]
  exact eLpNorm_congr_ae (hlim_eq.symm.sub (EventuallyEq.refl (ae P) (X M)))

private lemma rieszPotentialPartial_condExp_iSup_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {α : ℝ} (N : ℕ) (F : Ω → ℝ) :
    rieszPotentialPartial ℱ P α N F =ᵐ[P]
      rieszPotentialPartial ℱ P α N (P[F | ⨆ k, ℱ k]) := by
  have hm_sup : (⨆ k, ℱ k) ≤ mΩ := iSup_le fun k ↦ ℱ.le k
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ∀ᵐ ω ∂P, rieszPotentialTerm ℱ P α n F ω =
        rieszPotentialTerm ℱ P α n (P[F | ⨆ k, ℱ k]) ω := by
    intro n _
    have h1 : condExpOp P ℱ n (P[F | ⨆ k, ℱ k]) =ᵐ[P] condExpOp P ℱ n F :=
      condExp_condExp_of_le (le_iSup ℱ n) hm_sup
    have h2 : condExpOp P ℱ (n - 1) (P[F | ⨆ k, ℱ k]) =ᵐ[P] condExpOp P ℱ (n - 1) F :=
      condExp_condExp_of_le (le_iSup ℱ (n - 1)) hm_sup
    filter_upwards [h1, h2] with ω ha hb
    simp only [rieszPotentialTerm_def, atomMulOp_def, Pi.sub_apply]
    rw [ha, hb]
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm] with ω hω
  simp only [rieszPotentialPartial_def]
  exact Finset.sum_congr rfl hω

private lemma exists_rieszPotential_eLpNorm_limit {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} (hℱ : IsAtomicFiltration ℱ) {r : ℝ} (hr : 1 < r)
    {K : ℝ} (hK : 0 ≤ K)
    (hconj : ∀ g : Ω → ℝ, MemLp g (ENNReal.ofReal (r / (r - 1))) P → ∀ N : ℕ,
      eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g)
        (ENNReal.ofReal (r / (r - 1))) P ≤
        ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal (r / (r - 1))) P)
    {F : Ω → ℝ} (hF : MemLp F (ENNReal.ofReal r) P) :
    MemLp (rieszPotentialLimit ℱ P (1 / r) F) (ENNReal.ofReal r) P ∧
    Tendsto (fun N ↦ eLpNorm (rieszPotentialPartial ℱ P (1 / r) N F -
      rieszPotentialLimit ℱ P (1 / r) F) (ENNReal.ofReal r) P) atTop (𝓝 0) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1_div : 1 / (1 / r) = r := one_div_one_div r
  have hr_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le
  have hF1 : Integrable F P := memLp_one_iff_integrable.mp (hF.mono_exponent hr_ge1)
  set F_inf : Ω → ℝ := P[F | ⨆ n, ℱ n]
  have hFinf_mem : MemLp F_inf (ENNReal.ofReal r) P := hF.condExp hr_ge1
  have hFinf1 : Integrable F_inf P := integrable_condExp
  have hI_inf_eq : ∀ N : ℕ,
      rieszPotentialPartial ℱ P (1 / r) N F =ᵐ[P]
        rieszPotentialPartial ℱ P (1 / r) N F_inf := fun N ↦
    rieszPotentialPartial_condExp_iSup_ae_eq N F
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨hr_ge1⟩
  let seq : ℕ → Lp ℝ (ENNReal.ofReal r) P := fun N ↦
    (rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 N hF).toLp
      (rieszPotentialPartial ℱ P (1 / r) N F)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht := tendsto_eLpNorm_condExp_iSup ℱ hr hF
    rw [ENNReal.tendsto_atTop_zero] at ht
    by_cases hK0 : K = 0
    · have hbound : ∀ M N : ℕ, M ≤ N → dist (seq M) (seq N) < ε := by
        intro M N hMN
        rw [Lp.dist_edist]
        refine ENNReal.toReal_lt_of_lt_ofReal ?_
        rw [Lp.edist_toLp_toLp]
        have hsub_eq : rieszPotentialPartial ℱ P (1 / r) N F -
            rieszPotentialPartial ℱ P (1 / r) M F =ᵐ[P]
            rieszPotentialPartial ℱ P (1 / r) N (F_inf - condExpOp P ℱ M F) := by
          have hce_eq : condExpOp P ℱ M F_inf =ᵐ[P] condExpOp P ℱ M F :=
            condExp_condExp_of_le (le_iSup ℱ M) (iSup_le fun k ↦ ℱ.le k)
          have hstep :=
            rieszPotentialPartial_sub_ae_eq hℱ (α := 1 / r) (by positivity) hMN hFinf1
          have hcongr : rieszPotentialPartial ℱ P (1 / r) N (F_inf - condExpOp P ℱ M F_inf) =ᵐ[P]
              rieszPotentialPartial ℱ P (1 / r) N (F_inf - condExpOp P ℱ M F) := by
            have hterm : ∀ n ∈ Finset.Icc 1 N,
                ∀ᵐ ω ∂P, rieszPotentialTerm ℱ P (1 / r) n (F_inf - condExpOp P ℱ M F_inf) ω =
                  rieszPotentialTerm ℱ P (1 / r) n (F_inf - condExpOp P ℱ M F) ω := by
              intro n _
              have hsub_ae : F_inf - condExpOp P ℱ M F_inf =ᵐ[P] F_inf - condExpOp P ℱ M F :=
                hce_eq.mono fun ω hω ↦ by simp [hω]
              have h1 := condExp_congr_ae (m := ℱ n) hsub_ae
              have h2 := condExp_congr_ae (m := ℱ (n - 1)) hsub_ae
              filter_upwards [h1, h2] with ω ha hb
              simp only [rieszPotentialTerm_def, atomMulOp_def, condExpOp_def,
                Pi.sub_apply] at ha hb ⊢
              rw [ha, hb]
            filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm] with ω hω
            simp only [rieszPotentialPartial_def]
            exact Finset.sum_congr rfl hω
          filter_upwards [hI_inf_eq N, hI_inf_eq M, hstep, hcongr] with ω h1 h2 h3 h4
          simp only [Pi.sub_apply] at h3 ⊢
          rw [h1, h2, h3, h4]
        rw [eLpNorm_sub_comm, eLpNorm_congr_ae hsub_eq]
        have hb := rieszPotentialPartial_eLpNorm_le hℱ hr hK hconj N
          (hFinf_mem.sub (hF.condExp (m := ℱ M) hr_ge1))
        simp only [hK0, ENNReal.ofReal_zero, zero_mul] at hb
        exact hb.trans_lt (ENNReal.ofReal_pos.mpr hε)
      refine ⟨0, fun M _ N _ ↦ ?_⟩
      rcases le_total M N with hMN | hNM
      · exact hbound M N hMN
      · rw [dist_comm]; exact hbound N M hNM
    · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      obtain ⟨M₀, hM₀⟩ := ht (ENNReal.ofReal (ε / (2 * K)))
        (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity)))
      have hbound : ∀ M ≥ M₀, ∀ N ≥ M₀, M ≤ N → dist (seq M) (seq N) < ε := by
        intro M hM N _ hMN
        rw [Lp.dist_edist]
        refine ENNReal.toReal_lt_of_lt_ofReal ?_
        rw [Lp.edist_toLp_toLp]
        have hsub_eq : rieszPotentialPartial ℱ P (1 / r) N F -
            rieszPotentialPartial ℱ P (1 / r) M F =ᵐ[P]
            rieszPotentialPartial ℱ P (1 / r) N (F_inf - condExpOp P ℱ M F) := by
          have hce_eq : condExpOp P ℱ M F_inf =ᵐ[P] condExpOp P ℱ M F :=
            condExp_condExp_of_le (le_iSup ℱ M) (iSup_le fun k ↦ ℱ.le k)
          have hstep :=
            rieszPotentialPartial_sub_ae_eq hℱ (α := 1 / r) (by positivity) hMN hFinf1
          have hcongr : rieszPotentialPartial ℱ P (1 / r) N (F_inf - condExpOp P ℱ M F_inf) =ᵐ[P]
              rieszPotentialPartial ℱ P (1 / r) N (F_inf - condExpOp P ℱ M F) := by
            have hterm : ∀ n ∈ Finset.Icc 1 N,
                ∀ᵐ ω ∂P, rieszPotentialTerm ℱ P (1 / r) n (F_inf - condExpOp P ℱ M F_inf) ω =
                  rieszPotentialTerm ℱ P (1 / r) n (F_inf - condExpOp P ℱ M F) ω := by
              intro n _
              have hsub_ae : F_inf - condExpOp P ℱ M F_inf =ᵐ[P] F_inf - condExpOp P ℱ M F :=
                hce_eq.mono fun ω hω ↦ by simp [hω]
              have h1 := condExp_congr_ae (m := ℱ n) hsub_ae
              have h2 := condExp_congr_ae (m := ℱ (n - 1)) hsub_ae
              filter_upwards [h1, h2] with ω ha hb
              simp only [rieszPotentialTerm_def, atomMulOp_def, condExpOp_def,
                Pi.sub_apply] at ha hb ⊢
              rw [ha, hb]
            filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).mpr hterm] with ω hω
            simp only [rieszPotentialPartial_def]
            exact Finset.sum_congr rfl hω
          filter_upwards [hI_inf_eq N, hI_inf_eq M, hstep, hcongr] with ω h1 h2 h3 h4
          simp only [Pi.sub_apply] at h3 ⊢
          rw [h1, h2, h3, h4]
        rw [eLpNorm_sub_comm, eLpNorm_congr_ae hsub_eq]
        calc
          eLpNorm (rieszPotentialPartial ℱ P (1 / r) N (F_inf - condExpOp P ℱ M F))
              (ENNReal.ofReal r) P
            ≤ ENNReal.ofReal K * eLpNorm (F_inf - condExpOp P ℱ M F) (ENNReal.ofReal r) P :=
                rieszPotentialPartial_eLpNorm_le hℱ hr hK hconj N
                  (hFinf_mem.sub (hF.condExp (m := ℱ M) hr_ge1))
          _ ≤ ENNReal.ofReal K * ENNReal.ofReal (ε / (2 * K)) :=
                mul_le_mul_of_nonneg_left (hM₀ M hM) zero_le
          _ = ENNReal.ofReal (ε / 2) := by
                rw [← ENNReal.ofReal_mul hK]
                congr 1; field_simp [hK_pos.ne']
          _ < ENNReal.ofReal ε :=
                (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith)
      refine ⟨M₀, fun M hM N hN ↦ ?_⟩
      rcases le_total M N with hMN | hNM
      · exact hbound M hM N hN hMN
      · rw [dist_comm]; exact hbound N hN M hM hNM
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_tendsto : Tendsto (fun N ↦ eLpNorm (rieszPotentialPartial ℱ P (1 / r) N F -
      (u_lim : Ω → ℝ)) (ENNReal.ofReal r) P) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨ε_r, hε_pos, hε_le⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (pos_iff_ne_zero.mpr (by
        intro h0; exact (pos_iff_ne_zero.mp hδ) h0))
    have hε_gt0 : 0 < ε_r := ENNReal.ofReal_pos.mp hε_le.1
    rw [Metric.tendsto_atTop] at hu_lim
    obtain ⟨N₀, hN₀⟩ := hu_lim ε_r hε_gt0
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hdist := hN₀ N hN
    rw [Lp.dist_edist] at hdist
    have hed : edist (seq N) u_lim < ENNReal.ofReal ε_r := by
      rw [← ENNReal.ofReal_toReal (edist_ne_top _ _)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε_gt0).mpr hdist
    have hu_eq : u_lim = (Lp.memLp u_lim).toLp (u_lim : Ω → ℝ) :=
      (Lp.toLp_coeFn u_lim (Lp.memLp u_lim)).symm
    rw [hu_eq, Lp.edist_toLp_toLp] at hed
    exact hed.le.trans hε_le.2.le
  have hex_lim : ∃ u : Lp ℝ (ENNReal.ofReal (1 / (1 / r))) P,
      Tendsto (fun N ↦ eLpNorm (rieszPotentialPartial ℱ P (1 / r) N F - (u : Ω → ℝ))
        (ENNReal.ofReal (1 / (1 / r))) P) atTop (𝓝 0) := by
    rw [h1_div]; exact ⟨u_lim, hlim_tendsto⟩
  have hdef_eq : rieszPotentialLimit ℱ P (1 / r) F =
      ((Classical.choose hex_lim : Lp ℝ (ENNReal.ofReal (1 / (1 / r))) P) : Ω → ℝ) := by
    dsimp only [rieszPotentialLimit]
    split_ifs with h
    · rfl
    · exact absurd hex_lim h
  have hspec : Tendsto (fun N ↦ eLpNorm (rieszPotentialPartial ℱ P (1 / r) N F -
      ((Classical.choose hex_lim : Lp ℝ (ENNReal.ofReal (1 / (1 / r))) P) : Ω → ℝ))
      (ENNReal.ofReal r) P) atTop (𝓝 0) := by
    simpa only [h1_div] using Classical.choose_spec hex_lim
  refine ⟨?_, ?_⟩
  · have hmem : MemLp ((Classical.choose hex_lim : Lp ℝ (ENNReal.ofReal (1 / (1 / r))) P) : Ω → ℝ)
        (ENNReal.ofReal r) P := by
      simpa only [h1_div] using Lp.memLp (Classical.choose hex_lim)
    rwa [hdef_eq]
  · simpa only [← hdef_eq] using hspec

/-- Theorem 2.2 (`\label{main}`, `main.tex:81-85`):
for every `1 < r < ∞`, there exists a constant `C > 0` depending only on `r` such that on every
probability space `(Ω, P)` with an atomic filtration `ℱ` and every `F ∈ L^r(P)`, with `α = 1 / r`,
the `L^r` limit `I_α[F] = rieszPotentialLimit ℱ P (1 / r) F` belongs to `BMO(P, ℱ)`, the partial
sums `I_{α,N}[F]` converge to `I_α[F]` in `BMO`, and `‖I_α[F]‖_{BMO} ≤ C ‖F‖_{L^r}`. -/
theorem rieszPotential_continuous_Lp_to_BMO {r : ℝ} (hr : 1 < r) :
    ∃ C > 0, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} (_ : IsAtomicFiltration ℱ) {F : Ω → ℝ}
      (_ : MemLp F (ENNReal.ofReal r) P),
      MemBMO P ℱ (rieszPotentialLimit ℱ P (1 / r) F) ∧
      Tendsto (fun N ↦
        bmoSeminorm P ℱ (rieszPotentialPartial ℱ P (1 / r) N F -
          rieszPotentialLimit ℱ P (1 / r) F)) atTop (𝓝 0) ∧
      bmoSeminorm P ℱ (rieszPotentialLimit ℱ P (1 / r) F) ≤
        ENNReal.ofReal C * eLpNorm F (ENNReal.ofReal r) P := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  set q : ℝ := r / (r - 1)
  have hq : 1 < q := by dsimp [q]; rw [one_lt_div hr1]; linarith
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_exp : (q - 1) / q = 1 / r := by dsimp [q]; field_simp [hr1.ne', hr0.ne']; ring
  have hconj_exp : Real.HolderConjugate r q := by
    rw [Real.holderConjugate_iff]; refine ⟨hr, ?_⟩
    dsimp [q]; field_simp [hr1.ne', hr0.ne']; ring
  have hconj_enn : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal q) :=
    hconj_exp.ennrealOfReal
  have hr_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.le
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le
  obtain ⟨K_q, hKq_pos, hconj_lp⟩ := conjRieszPotential_eLpNorm_le_of_memLp hq
  obtain ⟨C_H1, hCH1_pos, hconj_h1⟩ := conjRieszPotential_continuous_H1_to_Lp hq
  refine ⟨2 * C_H1, by positivity, ?_⟩
  intro Ω mΩ P _ ℱ hℱ F hF
  have hconj_r : ∀ g : Ω → ℝ, MemLp g (ENNReal.ofReal q) P → ∀ N : ℕ,
      eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal K_q * eLpNorm g (ENNReal.ofReal q) P := by
    intro g hg N
    simpa only [hq_exp] using (hconj_lp hℱ hg).1 N
  obtain ⟨hI_mem, hI_conv⟩ := exists_rieszPotential_eLpNorm_limit hℱ hr hKq_pos.le hconj_r hF
  have hI_int : Integrable (rieszPotentialLimit ℱ P (1 / r) F) P :=
    memLp_one_iff_integrable.mp (hI_mem.mono_exponent hr_ge1)
  have h_bmo_bound : ∀ {G : Ω → ℝ} (hG : MemLp G (ENNReal.ofReal r) P),
      bmoSeminorm P ℱ (rieszPotentialLimit ℱ P (1 / r) G) ≤
        ENNReal.ofReal (2 * C_H1) * eLpNorm G (ENNReal.ofReal r) P := by
    intro G hG
    obtain ⟨hIG_mem, hIG_conv⟩ := exists_rieszPotential_eLpNorm_limit hℱ hr hKq_pos.le hconj_r hG
    have hIG_int : Integrable (rieszPotentialLimit ℱ P (1 / r) G) P :=
      memLp_one_iff_integrable.mp (hIG_mem.mono_exponent hr_ge1)
    set K_G : ℝ := C_H1 * (eLpNorm G (ENNReal.ofReal r) P).toReal
    have hKG_nn : 0 ≤ K_G := mul_nonneg hCH1_pos.le ENNReal.toReal_nonneg
    have hdual := bmoSeminorm_le_of_h1_pairing hℱ hIG_int hKG_nn fun g hg_meas ⟨M, hg_bdd⟩ ↦ ?_
    · have hKG_eq : ENNReal.ofReal (2 * K_G) =
          ENNReal.ofReal (2 * C_H1) * eLpNorm G (ENNReal.ofReal r) P := by
        rw [show 2 * K_G = (2 * C_H1) * (eLpNorm G (ENNReal.ofReal r) P).toReal by
            dsimp [K_G]; ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hG.eLpNorm_ne_top]
      rwa [hKG_eq] at hdual
    · have hg_q : MemLp g (ENNReal.ofReal q) P := MemLp.of_bound hg_meas.aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
      obtain ⟨hgH1, _⟩ := memH1_of_memLp ℱ hq hg_q
      obtain ⟨_, _, _, hpart_g, _⟩ := hconj_h1 hℱ hgH1
      have hpart_g' : ∀ N : ℕ,
          eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal C_H1 * h1Norm P ℱ g := fun N ↦ by
        simpa only [hq_exp] using hpart_g N
      have h_N_bound : ∀ N : ℕ,
          |∫ ω, rieszPotentialPartial ℱ P (1 / r) N G ω * g ω ∂P| ≤
            K_G * (h1Norm P ℱ g).toReal := by
        intro N
        have hIg_q : MemLp (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P :=
          conjRieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hq_ge1 N hg_q
        have hpair_eq := integral_rieszPotentialPartial_mul_eq (P := P) hℱ (α := 1 / r)
          (by positivity) hr_ge1 hq_ge1 N hG hg_q
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj_exp
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hG.norm hIg_q.norm
        have hnG : (∫ ω, |G ω| ^ r ∂P) ^ (1 / r) = (eLpNorm G (ENNReal.ofReal r) P).toReal := by
          have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
            ENNReal.ofReal_ne_top hG.aestronglyMeasurable
          rw [ENNReal.toReal_ofReal hr0.le] at h1
          have hG_int_r : Integrable (fun ω ↦ |G ω| ^ r) P :=
            (hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).congr
              (Eventually.of_forall fun ω ↦ by
                simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le])
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
            hG_int_r.aestronglyMeasurable]
          have hc : ∫⁻ ω, ENNReal.ofReal (|G ω| ^ r) ∂P = ∫⁻ ω, ‖G ω‖ₑ ^ r ∂P :=
            lintegral_congr fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
          rw [hc, h1, ENNReal.toReal_rpow]
        have hnIg : (∫ ω, |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q ∂P) ^ (1 / q) =
            (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P).toReal := by
          have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
            ENNReal.ofReal_ne_top hIg_q.aestronglyMeasurable
          rw [ENNReal.toReal_ofReal hq0.le] at h1
          have hIg_int_q :
              Integrable (fun ω ↦ |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q) P :=
            (hIg_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
              ENNReal.ofReal_ne_top).congr
              (Eventually.of_forall fun ω ↦ by
                simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le])
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            hIg_int_q.aestronglyMeasurable]
          have hc : ∫⁻ ω, ENNReal.ofReal (|conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q) ∂P =
              ∫⁻ ω, ‖conjRieszPotentialPartial ℱ P (1 / r) N g ω‖ₑ ^ q ∂P :=
            lintegral_congr fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
          rw [hc, h1, ENNReal.toReal_rpow]
        have hIg_real :
            (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g) (ENNReal.ofReal q) P).toReal ≤
              C_H1 * (h1Norm P ℱ g).toReal := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgH1.2.ne) (hpart_g' N)
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCH1_pos.le] at h1
        calc
          |∫ ω, rieszPotentialPartial ℱ P (1 / r) N G ω * g ω ∂P|
            = |∫ ω, G ω * conjRieszPotentialPartial ℱ P (1 / r) N g ω ∂P| := by rw [hpair_eq]
          _ ≤ ∫ ω, |G ω * conjRieszPotentialPartial ℱ P (1 / r) N g ω| ∂P :=
              abs_integral_le_integral_abs
          _ = ∫ ω, |G ω| * |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ∂P := by
              simp_rw [abs_mul]
          _ ≤ (∫ ω, |G ω| ^ r ∂P) ^ (1 / r) *
                (∫ ω, |conjRieszPotentialPartial ℱ P (1 / r) N g ω| ^ q ∂P) ^ (1 / q) := hholder
          _ = (eLpNorm G (ENNReal.ofReal r) P).toReal *
                (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) N g)
                  (ENNReal.ofReal q) P).toReal := by
              rw [hnG, hnIg]
          _ ≤ (eLpNorm G (ENNReal.ofReal r) P).toReal *
                (C_H1 * (h1Norm P ℱ g).toReal) :=
              mul_le_mul_of_nonneg_left hIg_real ENNReal.toReal_nonneg
          _ = K_G * (h1Norm P ℱ g).toReal := by dsimp [K_G]; ring
      have hg_top : MemLp g ∞ P := MemLp.of_bound hg_meas.aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
      have h_pair_lim : Tendsto (fun N ↦ ∫ ω, rieszPotentialPartial ℱ P (1 / r) N G ω * g ω ∂P)
          atTop (𝓝 (∫ ω, rieszPotentialLimit ℱ P (1 / r) G ω * g ω ∂P)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h1_conv : Tendsto (fun N ↦ eLpNorm (rieszPotentialPartial ℱ P (1 / r) N G -
            rieszPotentialLimit ℱ P (1 / r) G) 1 P) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hIG_conv
            (fun _ ↦ zero_le) (fun N ↦ ?_)
          have hmem_diff :=
            (rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 N hG).sub hIG_mem
          simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr_ge1
            hmem_diff.aestronglyMeasurable
        by_cases hM0 : M ≤ 0
        · refine ⟨0, fun N _ ↦ ?_⟩
          have hg0 : ∀ ω, g ω = 0 := fun ω ↦
            abs_nonpos_iff.mp ((hg_bdd ω).trans hM0)
          simp [hg0, hε]
        · push Not at hM0
          rw [ENNReal.tendsto_atTop_zero] at h1_conv
          obtain ⟨N₀, hN₀⟩ := h1_conv (ENNReal.ofReal (ε / (2 * M)))
            (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity)))
          refine ⟨N₀, fun N hN ↦ ?_⟩
          rw [Real.dist_eq]
          have hIN_mem := rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 N hG
          have hIN_int : Integrable (rieszPotentialPartial ℱ P (1 / r) N G) P :=
            memLp_one_iff_integrable.mp (hIN_mem.mono_exponent hr_ge1)
          have hsub_int : ∫ ω, rieszPotentialPartial ℱ P (1 / r) N G ω * g ω ∂P -
              ∫ ω, rieszPotentialLimit ℱ P (1 / r) G ω * g ω ∂P =
              ∫ ω, (rieszPotentialPartial ℱ P (1 / r) N G ω -
                rieszPotentialLimit ℱ P (1 / r) G ω) * g ω ∂P := by
            rw [← integral_sub
              (f := fun ω ↦ rieszPotentialPartial ℱ P (1 / r) N G ω * g ω)
              (g := fun ω ↦ rieszPotentialLimit ℱ P (1 / r) G ω * g ω)
              ((memLp_one_iff_integrable.mpr hIN_int).integrable_mul hg_top)
              ((memLp_one_iff_integrable.mpr hIG_int).integrable_mul hg_top)]
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            ring
          rw [hsub_int]
          have h_est : |∫ ω, (rieszPotentialPartial ℱ P (1 / r) N G ω -
              rieszPotentialLimit ℱ P (1 / r) G ω) * g ω ∂P| ≤
              M * (eLpNorm (rieszPotentialPartial ℱ P (1 / r) N G -
                rieszPotentialLimit ℱ P (1 / r) G) 1 P).toReal := by
            have hdiff1 := hIN_int.sub hIG_int
            have h1_eq : (eLpNorm (rieszPotentialPartial ℱ P (1 / r) N G -
                rieszPotentialLimit ℱ P (1 / r) G) 1 P).toReal =
                ∫ ω, |rieszPotentialPartial ℱ P (1 / r) N G ω -
                  rieszPotentialLimit ℱ P (1 / r) G ω| ∂P := by
              have h_int_abs : ∫ ω, |rieszPotentialPartial ℱ P (1 / r) N G ω -
                  rieszPotentialLimit ℱ P (1 / r) G ω| ∂P =
                  (∫⁻ ω, ENNReal.ofReal |rieszPotentialPartial ℱ P (1 / r) N G ω -
                    rieszPotentialLimit ℱ P (1 / r) G ω| ∂P).toReal :=
                integral_eq_lintegral_of_nonneg_ae
                  (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (continuous_abs.comp_aestronglyMeasurable hdiff1.aestronglyMeasurable)
              rw [eLpNorm_one_eq_lintegral_eNorm hdiff1.aestronglyMeasurable, h_int_abs]
              congr 1; refine lintegral_congr fun ω ↦ ?_
              simp only [Real.eNorm_eq_ofReal_abs, Pi.sub_apply]
            rw [h1_eq, ← integral_const_mul]
            refine (abs_integral_le_integral_abs).trans
              (integral_mono ((memLp_one_iff_integrable.mpr hdiff1).integrable_mul hg_top).abs
                (hdiff1.norm.const_mul M) fun ω ↦ ?_)
            rw [abs_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hg_bdd ω) (abs_nonneg _)
          have hnorm_real : (eLpNorm (rieszPotentialPartial ℱ P (1 / r) N G -
              rieszPotentialLimit ℱ P (1 / r) G) 1 P).toReal ≤ ε / (2 * M) := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN₀ N hN)
            rwa [ENNReal.toReal_ofReal (by positivity)] at h1
          calc
            |∫ ω, (rieszPotentialPartial ℱ P (1 / r) N G ω -
                rieszPotentialLimit ℱ P (1 / r) G ω) * g ω ∂P|
              ≤ M * (eLpNorm (rieszPotentialPartial ℱ P (1 / r) N G -
                  rieszPotentialLimit ℱ P (1 / r) G) 1 P).toReal := h_est
            _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hnorm_real hM0.le
            _ = ε / 2 := by field_simp [hM0.ne']
            _ < ε := by linarith
      exact le_of_tendsto_of_tendsto' (continuous_abs.continuousAt.tendsto.comp h_pair_lim)
        tendsto_const_nhds h_N_bound
  have hmain_bound := h_bmo_bound hF
  have hmain_mem : MemBMO P ℱ (rieszPotentialLimit ℱ P (1 / r) F) :=
    ⟨hI_int, hmain_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top)⟩
  refine ⟨hmain_mem, ?_, hmain_bound⟩
  have h_bmo_diff : ∀ N : ℕ,
      bmoSeminorm P ℱ (rieszPotentialPartial ℱ P (1 / r) N F -
        rieszPotentialLimit ℱ P (1 / r) F) ≤
        ENNReal.ofReal (2 * C_H1) *
          eLpNorm (P[F | ⨆ k, ℱ k] - condExpOp P ℱ N F) (ENNReal.ofReal r) P := by
    intro N
    have hF1 : Integrable F P := memLp_one_iff_integrable.mp (hF.mono_exponent hr_ge1)
    set F_inf : Ω → ℝ := P[F | ⨆ k, ℱ k]
    have hFinf_mem : MemLp F_inf (ENNReal.ofReal r) P := hF.condExp hr_ge1
    have hFinf1 : Integrable F_inf P := integrable_condExp
    have hI_inf_eq : ∀ K : ℕ,
        rieszPotentialPartial ℱ P (1 / r) K F =ᵐ[P]
          rieszPotentialPartial ℱ P (1 / r) K F_inf := fun K ↦
      rieszPotentialPartial_condExp_iSup_ae_eq K F
    have hIN_mem := rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 N hF
    have hdiff_mem := hIN_mem.sub hI_mem
    have hdiff_int := memLp_one_iff_integrable.mp (hdiff_mem.mono_exponent hr_ge1)
    set G_N : Ω → ℝ := F_inf - condExpOp P ℱ N F
    have hGN_mem : MemLp G_N (ENNReal.ofReal r) P := hFinf_mem.sub (hF.condExp hr_ge1)
    set K_N : ℝ := C_H1 * (eLpNorm G_N (ENNReal.ofReal r) P).toReal
    have hKN_nn : 0 ≤ K_N := mul_nonneg hCH1_pos.le ENNReal.toReal_nonneg
    have hdual := bmoSeminorm_le_of_h1_pairing hℱ hdiff_int hKN_nn fun g hg_meas ⟨M, hg_bdd⟩ ↦ ?_
    · have hKN_eq : ENNReal.ofReal (2 * K_N) =
          ENNReal.ofReal (2 * C_H1) * eLpNorm G_N (ENNReal.ofReal r) P := by
        rw [show 2 * K_N = (2 * C_H1) * (eLpNorm G_N (ENNReal.ofReal r) P).toReal by
            dsimp [K_N]; ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hGN_mem.eLpNorm_ne_top]
      rwa [hKN_eq] at hdual
    · have hg_q : MemLp g (ENNReal.ofReal q) P := MemLp.of_bound hg_meas.aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
      obtain ⟨hgH1, _⟩ := memH1_of_memLp ℱ hq hg_q
      obtain ⟨_, _, _, hpart_g, _⟩ := hconj_h1 hℱ hgH1
      have hpart_g' : ∀ K : ℕ,
          eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) K g) (ENNReal.ofReal q) P ≤
            ENNReal.ofReal C_H1 * h1Norm P ℱ g := fun K ↦ by
        simpa only [hq_exp] using hpart_g K
      have hg_top : MemLp g ∞ P := MemLp.of_bound hg_meas.aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd ω)
      have h_K_bound : ∀ K : ℕ, N ≤ K →
          |∫ ω, (rieszPotentialPartial ℱ P (1 / r) N F ω -
            rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω ∂P| ≤
            K_N * (h1Norm P ℱ g).toReal := by
        intro K hNK
        have hsub_eq : rieszPotentialPartial ℱ P (1 / r) K F -
            rieszPotentialPartial ℱ P (1 / r) N F =ᵐ[P]
            rieszPotentialPartial ℱ P (1 / r) K G_N := by
          have hce_eq : condExpOp P ℱ N F_inf =ᵐ[P] condExpOp P ℱ N F :=
            condExp_condExp_of_le (le_iSup ℱ N) (iSup_le fun k ↦ ℱ.le k)
          have hstep :=
            rieszPotentialPartial_sub_ae_eq hℱ (α := 1 / r) (by positivity) hNK hFinf1
          have hcongr : rieszPotentialPartial ℱ P (1 / r) K (F_inf - condExpOp P ℱ N F_inf) =ᵐ[P]
              rieszPotentialPartial ℱ P (1 / r) K G_N := by
            have hterm : ∀ n ∈ Finset.Icc 1 K,
                ∀ᵐ ω ∂P, rieszPotentialTerm ℱ P (1 / r) n (F_inf - condExpOp P ℱ N F_inf) ω =
                  rieszPotentialTerm ℱ P (1 / r) n G_N ω := by
              intro n _
              have hsub_ae : F_inf - condExpOp P ℱ N F_inf =ᵐ[P] G_N :=
                hce_eq.mono fun ω hω ↦ by simp [G_N, hω]
              have h1 := condExp_congr_ae (m := ℱ n) hsub_ae
              have h2 := condExp_congr_ae (m := ℱ (n - 1)) hsub_ae
              filter_upwards [h1, h2] with ω ha hb
              simp only [rieszPotentialTerm_def, atomMulOp_def, condExpOp_def,
                Pi.sub_apply] at ha hb ⊢
              rw [ha, hb]
            filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 K)).mpr hterm] with ω hω
            simp only [rieszPotentialPartial_def]
            exact Finset.sum_congr rfl hω
          filter_upwards [hI_inf_eq K, hI_inf_eq N, hstep, hcongr] with ω h1 h2 h3 h4
          simp only [Pi.sub_apply] at h3 ⊢
          rw [h1, h2, h3, h4]
        have hIK_mem := rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 K hF
        have hIK_GN_mem :=
          rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 K hGN_mem
        have hsub_int_eq :
            ∫ ω, (rieszPotentialPartial ℱ P (1 / r) N F ω -
              rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω ∂P =
            -∫ ω, rieszPotentialPartial ℱ P (1 / r) K G_N ω * g ω ∂P := by
          have h1 : (fun ω ↦ (rieszPotentialPartial ℱ P (1 / r) N F ω -
              rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω) =ᵐ[P]
              fun ω ↦ -(rieszPotentialPartial ℱ P (1 / r) K G_N ω * g ω) := by
            filter_upwards [hsub_eq] with ω hω
            have hneg : rieszPotentialPartial ℱ P (1 / r) N F ω -
                rieszPotentialPartial ℱ P (1 / r) K F ω =
                -(rieszPotentialPartial ℱ P (1 / r) K G_N ω) := by
              have h := congrArg Neg.neg hω
              simpa [Pi.sub_apply] using h
            rw [hneg, neg_mul]
          rw [integral_congr_ae h1, integral_neg]
        rw [hsub_int_eq, abs_neg]
        have hIg_q : MemLp (conjRieszPotentialPartial ℱ P (1 / r) K g) (ENNReal.ofReal q) P :=
          conjRieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hq_ge1 K hg_q
        have hpair_eq := integral_rieszPotentialPartial_mul_eq (P := P) hℱ (α := 1 / r)
          (by positivity) hr_ge1 hq_ge1 K hGN_mem hg_q
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj_exp
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
          hGN_mem.norm hIg_q.norm
        have hnGN :
            (∫ ω, |G_N ω| ^ r ∂P) ^ (1 / r) = (eLpNorm G_N (ENNReal.ofReal r) P).toReal := by
          have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
            ENNReal.ofReal_ne_top hGN_mem.aestronglyMeasurable
          rw [ENNReal.toReal_ofReal hr0.le] at h1
          have hG_int_r : Integrable (fun ω ↦ |G_N ω| ^ r) P :=
            (hGN_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr0).ne'
              ENNReal.ofReal_ne_top).congr
              (Eventually.of_forall fun ω ↦ by
                simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le])
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)
            hG_int_r.aestronglyMeasurable]
          have hc : ∫⁻ ω, ENNReal.ofReal (|G_N ω| ^ r) ∂P = ∫⁻ ω, ‖G_N ω‖ₑ ^ r ∂P :=
            lintegral_congr fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
          rw [hc, h1, ENNReal.toReal_rpow]
        have hnIg : (∫ ω, |conjRieszPotentialPartial ℱ P (1 / r) K g ω| ^ q ∂P) ^ (1 / q) =
            (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) K g) (ENNReal.ofReal q) P).toReal := by
          have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
            ENNReal.ofReal_ne_top hIg_q.aestronglyMeasurable
          rw [ENNReal.toReal_ofReal hq0.le] at h1
          have hIg_int_q :
              Integrable (fun ω ↦ |conjRieszPotentialPartial ℱ P (1 / r) K g ω| ^ q) P :=
            (hIg_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
              ENNReal.ofReal_ne_top).congr
              (Eventually.of_forall fun ω ↦ by
                simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le])
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            hIg_int_q.aestronglyMeasurable]
          have hc : ∫⁻ ω, ENNReal.ofReal (|conjRieszPotentialPartial ℱ P (1 / r) K g ω| ^ q) ∂P =
              ∫⁻ ω, ‖conjRieszPotentialPartial ℱ P (1 / r) K g ω‖ₑ ^ q ∂P :=
            lintegral_congr fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
          rw [hc, h1, ENNReal.toReal_rpow]
        have hIg_real :
            (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) K g) (ENNReal.ofReal q) P).toReal ≤
              C_H1 * (h1Norm P ℱ g).toReal := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgH1.2.ne) (hpart_g' K)
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCH1_pos.le] at h1
        calc
          |∫ ω, rieszPotentialPartial ℱ P (1 / r) K G_N ω * g ω ∂P|
            = |∫ ω, G_N ω * conjRieszPotentialPartial ℱ P (1 / r) K g ω ∂P| := by rw [hpair_eq]
          _ ≤ ∫ ω, |G_N ω * conjRieszPotentialPartial ℱ P (1 / r) K g ω| ∂P :=
              abs_integral_le_integral_abs
          _ = ∫ ω, |G_N ω| * |conjRieszPotentialPartial ℱ P (1 / r) K g ω| ∂P := by
              simp_rw [abs_mul]
          _ ≤ (∫ ω, |G_N ω| ^ r ∂P) ^ (1 / r) *
                (∫ ω, |conjRieszPotentialPartial ℱ P (1 / r) K g ω| ^ q ∂P) ^ (1 / q) := hholder
          _ = (eLpNorm G_N (ENNReal.ofReal r) P).toReal *
                (eLpNorm (conjRieszPotentialPartial ℱ P (1 / r) K g)
                  (ENNReal.ofReal q) P).toReal := by
              rw [hnGN, hnIg]
          _ ≤ (eLpNorm G_N (ENNReal.ofReal r) P).toReal *
                (C_H1 * (h1Norm P ℱ g).toReal) :=
              mul_le_mul_of_nonneg_left hIg_real ENNReal.toReal_nonneg
          _ = K_N * (h1Norm P ℱ g).toReal := by dsimp [K_N]; ring
      have h_lim_K : Tendsto (fun K ↦ ∫ ω, (rieszPotentialPartial ℱ P (1 / r) N F ω -
          rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω ∂P)
          atTop (𝓝 (∫ ω, (rieszPotentialPartial ℱ P (1 / r) N F ω -
            rieszPotentialLimit ℱ P (1 / r) F ω) * g ω ∂P)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h1_conv : Tendsto (fun K ↦ eLpNorm (rieszPotentialPartial ℱ P (1 / r) K F -
            rieszPotentialLimit ℱ P (1 / r) F) 1 P) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hI_conv
            (fun _ ↦ zero_le) (fun K ↦ ?_)
          have hmem_d :=
            (rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 K hF).sub hI_mem
          simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr_ge1
            hmem_d.aestronglyMeasurable
        by_cases hM0 : M ≤ 0
        · refine ⟨0, fun K _ ↦ ?_⟩
          have hg0 : ∀ ω, g ω = 0 := fun ω ↦ abs_nonpos_iff.mp ((hg_bdd ω).trans hM0)
          simp [hg0, hε]
        · push Not at hM0
          rw [ENNReal.tendsto_atTop_zero] at h1_conv
          obtain ⟨K₀, hK₀⟩ := h1_conv (ENNReal.ofReal (ε / (2 * M)))
            (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity)))
          refine ⟨K₀, fun K hK ↦ ?_⟩
          rw [Real.dist_eq]
          have hIK_mem := rieszPotentialPartial_memLp hℱ (α := 1 / r) (by positivity) hr_ge1 K hF
          have hIK_int : Integrable (rieszPotentialPartial ℱ P (1 / r) K F) P :=
            memLp_one_iff_integrable.mp (hIK_mem.mono_exponent hr_ge1)
          have hIN_int : Integrable (rieszPotentialPartial ℱ P (1 / r) N F) P :=
            memLp_one_iff_integrable.mp (hIN_mem.mono_exponent hr_ge1)
          have hsub_int :
              ∫ ω, (rieszPotentialPartial ℱ P (1 / r) N F ω -
                rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω ∂P -
              ∫ ω, (rieszPotentialPartial ℱ P (1 / r) N F ω -
                rieszPotentialLimit ℱ P (1 / r) F ω) * g ω ∂P =
              ∫ ω, (rieszPotentialLimit ℱ P (1 / r) F ω -
                rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω ∂P := by
            rw [← integral_sub
              (f := fun ω ↦ (rieszPotentialPartial ℱ P (1 / r) N F ω -
                rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω)
              (g := fun ω ↦ (rieszPotentialPartial ℱ P (1 / r) N F ω -
                rieszPotentialLimit ℱ P (1 / r) F ω) * g ω)
              ((memLp_one_iff_integrable.mpr (hIN_int.sub hIK_int)).integrable_mul hg_top)
              ((memLp_one_iff_integrable.mpr (hIN_int.sub hI_int)).integrable_mul hg_top)]
            refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
            ring
          rw [hsub_int]
          have hdiff1 := hI_int.sub hIK_int
          have h1_eq : (eLpNorm (rieszPotentialPartial ℱ P (1 / r) K F -
              rieszPotentialLimit ℱ P (1 / r) F) 1 P).toReal =
              ∫ ω, |rieszPotentialLimit ℱ P (1 / r) F ω -
                rieszPotentialPartial ℱ P (1 / r) K F ω| ∂P := by
            have h_int_abs : ∫ ω, |rieszPotentialLimit ℱ P (1 / r) F ω -
                rieszPotentialPartial ℱ P (1 / r) K F ω| ∂P =
                (∫⁻ ω, ENNReal.ofReal |rieszPotentialLimit ℱ P (1 / r) F ω -
                  rieszPotentialPartial ℱ P (1 / r) K F ω| ∂P).toReal :=
              integral_eq_lintegral_of_nonneg_ae
                (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (continuous_abs.comp_aestronglyMeasurable hdiff1.aestronglyMeasurable)
            rw [eLpNorm_one_eq_lintegral_eNorm (hIK_int.sub hI_int).aestronglyMeasurable,
              h_int_abs]
            congr 1; refine lintegral_congr fun ω ↦ ?_
            simp only [Real.eNorm_eq_ofReal_abs, Pi.sub_apply, abs_sub_comm]
          have h_est : |∫ ω, (rieszPotentialLimit ℱ P (1 / r) F ω -
              rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω ∂P| ≤
              M * (eLpNorm (rieszPotentialPartial ℱ P (1 / r) K F -
                rieszPotentialLimit ℱ P (1 / r) F) 1 P).toReal := by
            rw [h1_eq, ← integral_const_mul]
            refine (abs_integral_le_integral_abs).trans
              (integral_mono ((memLp_one_iff_integrable.mpr hdiff1).integrable_mul hg_top).abs
                (hdiff1.norm.const_mul M) fun ω ↦ ?_)
            rw [abs_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hg_bdd ω) (abs_nonneg _)
          have hnorm_real : (eLpNorm (rieszPotentialPartial ℱ P (1 / r) K F -
              rieszPotentialLimit ℱ P (1 / r) F) 1 P).toReal ≤ ε / (2 * M) := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK₀ K hK)
            rwa [ENNReal.toReal_ofReal (by positivity)] at h1
          calc
            |∫ ω, (rieszPotentialLimit ℱ P (1 / r) F ω -
                rieszPotentialPartial ℱ P (1 / r) K F ω) * g ω ∂P|
              ≤ M * (eLpNorm (rieszPotentialPartial ℱ P (1 / r) K F -
                  rieszPotentialLimit ℱ P (1 / r) F) 1 P).toReal := h_est
            _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hnorm_real hM0.le
            _ = ε / 2 := by field_simp [hM0.ne']
            _ < ε := by linarith
      exact le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp h_lim_K)
        tendsto_const_nhds (Filter.eventually_atTop.mpr ⟨N, h_K_bound⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ?_ (fun _ ↦ zero_le) h_bmo_diff
  have hmul_tendsto := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * C_H1))
    (tendsto_eLpNorm_condExp_iSup ℱ hr hF) (Or.inr ENNReal.ofReal_ne_top)
  simpa only [mul_zero, condExpOp_def] using hmul_tendsto

end MainTheorem

end Papers.arxiv_2212_12080


