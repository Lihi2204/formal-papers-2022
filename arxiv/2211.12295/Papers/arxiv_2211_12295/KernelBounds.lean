module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.Apriori

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward Characteristic Kernel Integrals (`I_+` and `I_-`)

This module introduces the forward and backward characteristic kernel integrals `Iplus` and
`Iminus` from Section 4 of Kitamura (`arXiv:2211.12295`), proves their reflection symmetry
(`Iplus_neg_left`, `Iminus_neg_left`) and nonnegativity, and establishes the forward weighted
`L^∞` bound `charNormWeight_mul_Iplus_le` (`w(x, t) * I_+(x, t) ≤ C * E_{a,b}(T)`).

## Main declarations

* `Papers.arxiv_2211_12295.Iplus`, `Papers.arxiv_2211_12295.Iminus`,
  `Papers.arxiv_2211_12295.Iplus_def`, `Papers.arxiv_2211_12295.Iminus_def`,
  `Papers.arxiv_2211_12295.Iplus_neg_left`, `Papers.arxiv_2211_12295.Iminus_neg_left`,
  `Papers.arxiv_2211_12295.Iplus_nonneg`, `Papers.arxiv_2211_12295.Iminus_nonneg`
* `Papers.arxiv_2211_12295.charNormWeight_mul_Iplus_le`: weighted forward characteristic kernel
  integral bound `w(x, t) * I_+(x, t) ≤ C * E_{a,b}(T)` for `0 ≤ x ≤ t + R` and `0 ≤ t ≤ T`.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 4 (estimates for `I_+`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral

/-! ### 1. Pointwise kernel integrals and `I_+` / `I_-` bounds -/

section KernelIntegrals

/-- Forward characteristic kernel integral `I_+` with inverse-weight power `-p`. -/
def Iplus (R a b p x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
      charKernel a b (x + t - s) s

/-- Backward characteristic kernel integral `I_-` with inverse-weight power `-p`. -/
def Iminus (R a b p x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
      charKernel a b (x - t + s) s

theorem Iplus_def (R a b p x t : ℝ) :
    Iplus R a b p x t =
      ∫ s in (0 : ℝ)..t,
        (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
          charKernel a b (x + t - s) s :=
  rfl

theorem Iminus_def (R a b p x t : ℝ) :
    Iminus R a b p x t =
      ∫ s in (0 : ℝ)..t,
        (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
          charKernel a b (x - t + s) s :=
  rfl

/-- Reflection symmetry `I_+(-x, t) = I_-(x, t)`. -/
theorem Iplus_neg_left (R a b p x t : ℝ) :
    Iplus R a b p (-x) t = Iminus R a b p x t := by
  simp only [Iplus_def, Iminus_def]
  congr 1
  ext s
  have heq : -x + t - s = -(x - t + s) := by ring
  rw [heq, abs_neg, charNormWeight_neg_left, charKernel_neg_left]

/-- Reflection symmetry `I_-(-x, t) = I_+(x, t)`. -/
theorem Iminus_neg_left (R a b p x t : ℝ) :
    Iminus R a b p (-x) t = Iplus R a b p x t := by
  simpa using (Iplus_neg_left R a b p (-x) t).symm

/-- Nonnegativity of `I_+` for `0 ≤ t`. -/
theorem Iplus_nonneg {R a b p x t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    0 ≤ Iplus R a b p x t := by
  rw [Iplus_def]
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg ?_ (charKernel_nonneg a b _ s)
  split_ifs
  · exact Real.rpow_nonneg (charNormWeight_pos hR a _ hs.1).le _
  · exact le_rfl

/-- Nonnegativity of `I_-` for `0 ≤ t`. -/
theorem Iminus_nonneg {R a b p x t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    0 ≤ Iminus R a b p x t := by
  rw [← Iplus_neg_left]
  exact Iplus_nonneg hR ht

private lemma intervalIntegrable_of_measurable_of_bdd {A B : ℝ} {f : ℝ → ℝ}
    (hAB : A ≤ B) (hf : Measurable f) (hbdd : ∃ M : ℝ, ∀ s ∈ Set.Icc A B, |f s| ≤ M) :
    IntervalIntegrable f volume A B := by
  rcases hbdd with ⟨M, hM⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hAB]
  refine MeasureTheory.IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable M ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
    (ae_of_all volume fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s hs)

private lemma measurable_charNormWeight (R a : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ charNormWeight R a q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × ℝ ↦ (1 + q.2 + |q.1|) ^ (1 + a) :=
    ((continuous_const.add continuous_snd).add continuous_fst.abs).measurable.pow_const _
  have h2 : Measurable fun q : ℝ × ℝ ↦ (1 + q.2 - |q.1|) ^ (1 + a) :=
    ((continuous_const.add continuous_snd).sub continuous_fst.abs).measurable.pow_const _
  have h3 : Measurable fun q : ℝ × ℝ ↦ (Real.log (q.2 + |q.1| + 2 * R))⁻¹ :=
    (((continuous_snd.add continuous_fst.abs).add continuous_const).measurable.log).inv
  have h4 : Measurable fun q : ℝ × ℝ ↦ (q.2 + |q.1| + R) ^ a :=
    ((continuous_snd.add continuous_fst.abs).add continuous_const).measurable.pow_const _
  have hset : MeasurableSet {q : ℝ × ℝ | R < q.2 - |q.1|} :=
    measurableSet_lt measurable_const (continuous_snd.sub continuous_fst.abs).measurable
  change Measurable fun q : ℝ × ℝ ↦
      if R < q.2 - |q.1| then
        if a < -1 then (1 + q.2 + |q.1|) ^ (1 + a)
        else (1 + q.2 - |q.1|) ^ (1 + a)
      else
        if 0 < a then 1
        else if a = 0 then (Real.log (q.2 + |q.1| + 2 * R))⁻¹
        else (q.2 + |q.1| + R) ^ a
  refine Measurable.ite hset ?_ ?_
  · split_ifs
    · exact h1
    · exact h2
  · split_ifs
    · exact measurable_const
    · exact h3
    · exact h4

private lemma intervalIntegrable_Iplus {R a b p x t : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
        charKernel a b (x + t - s) s) volume 0 t := by
  have hmeas_w : Measurable fun s : ℝ ↦ charNormWeight R a (x + t - s) s :=
    (measurable_charNormWeight R a).comp
      ((continuous_const.sub continuous_id).prodMk continuous_id).measurable
  have hmeas_cond : MeasurableSet {s : ℝ | |x + t - s| ≤ s + R} :=
    measurableSet_le
      (continuous_const.sub continuous_id).abs.measurable
      (continuous_id.add continuous_const).measurable
  have hcont_k : Continuous fun s : ℝ ↦ charKernel a b (x + t - s) s :=
    (contDiff_charKernel a b (n := 0)).continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hmeas : Measurable fun s : ℝ ↦
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
        charKernel a b (x + t - s) s :=
    (Measurable.ite hmeas_cond (hmeas_w.pow_const (-p)) measurable_const).mul
      hcont_k.measurable
  rcases charNormWeight_bounds_on_cone (R := R) (a := a) (T := t) hR ht with
    ⟨c, _, hc, _, hbounds⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_k.continuousOn with ⟨MK, hMK⟩
  refine intervalIntegrable_of_measurable_of_bdd ht hmeas ⟨c ^ (-p) * MK, fun s hs ↦ ?_⟩
  have hK_nonneg : 0 ≤ charKernel a b (x + t - s) s := charKernel_nonneg a b _ s
  have hK_le : charKernel a b (x + t - s) s ≤ MK := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hK_nonneg] using hMK s hs
  have hw_nonneg : 0 ≤
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (charNormWeight_pos hR a _ hs.1).le _
    · exact le_rfl
  have hw_le :
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) ≤
        c ^ (-p) := by
    split_ifs with hcone
    · exact Real.rpow_le_rpow_of_nonpos hc (hbounds (x + t - s, s) ⟨hs, hcone⟩).1 (by linarith)
    · exact Real.rpow_nonneg hc.le _
  rw [abs_of_nonneg (mul_nonneg hw_nonneg hK_nonneg)]
  exact mul_le_mul hw_le hK_le hK_nonneg (Real.rpow_nonneg hc.le _)

private lemma intervalIntegrable_Iminus {R a b p x t : ℝ} (hp : 0 < p) (hR : 1 ≤ R)
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ ↦
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s) volume 0 t := by
  have heq : (fun s : ℝ ↦
      (if |x - t + s| ≤ s + R then (charNormWeight R a (x - t + s) s) ^ (-p) else 0) *
        charKernel a b (x - t + s) s) =
      fun s : ℝ ↦
        (if |-x + t - s| ≤ s + R then (charNormWeight R a (-x + t - s) s) ^ (-p) else 0) *
          charKernel a b (-x + t - s) s := by
    ext s
    have h1 : -x + t - s = -(x - t + s) := by ring
    rw [h1, abs_neg, charNormWeight_neg_left, charKernel_neg_left]
  rw [heq]
  exact intervalIntegrable_Iplus hp hR ht

private lemma charNormWeight_rpow_neg_of_cone {R a p y s : ℝ}
    (hR : 1 ≤ R) (hcone : R < s - |y|) :
    (charNormWeight R a y s) ^ (-p) =
      if a < -1 then (1 + s + |y|) ^ (-p * (1 + a))
      else (1 + s - |y|) ^ (-p * (1 + a)) := by
  rw [charNormWeight_def, ite_eq_left hcone]
  split_ifs with ha1
  · rw [← Real.rpow_mul (by linarith [abs_nonneg y])]
    ring_nf
  · rw [← Real.rpow_mul (by linarith)]
    ring_nf

private lemma charNormWeight_rpow_neg_of_strip {R a p y s : ℝ}
    (hR : 1 ≤ R) (hs : 0 ≤ s) (hstrip : s - |y| ≤ R) :
    (charNormWeight R a y s) ^ (-p) =
      if 0 < a then 1
      else if a = 0 then (Real.log (s + |y| + 2 * R)) ^ p
      else (s + |y| + R) ^ (-a * p) := by
  have hnot : ¬ (R < s - |y|) := not_lt.mpr hstrip
  rw [charNormWeight_def, ite_eq_right hnot]
  split_ifs with ha_pos ha0
  · exact Real.one_rpow _
  · have hlog_pos : 0 < Real.log (s + |y| + 2 * R) :=
      Real.log_pos (by linarith [abs_nonneg y])
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hlog_pos.le]
    ring_nf
  · rw [← Real.rpow_mul (by linarith [abs_nonneg y])]
    ring_nf

private lemma cone_weight_mul_strip_rpow_le {p a b R T x t z : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hx : 0 ≤ x) (hxR : x ≤ t + R)
    (hzR : R ≤ z) (htxz : t - x ≤ z) (hz_le : z ≤ t + x) :
    charNormWeight R a x t * (1 + z) ^ (-(1 + a)) *
        (if 0 < a then 1
         else if a = 0 then (Real.log (z + 2 * R)) ^ p
         else (z + R) ^ (-a * p)) ≤
      max (max 1 (Real.log 2)⁻¹)
        (max (max 1 (Real.log 2)⁻¹ *
            (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)))
          (max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p))) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have h1z : 1 ≤ 1 + z := by linarith
  have h1tx : 1 ≤ 1 + t + x := by linarith
  have hE : 1 ≤ lifespanWeightE p a b R T := one_le_lifespanWeightE hp hR hT
  have hw_xt0 : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht).le
  have hw_le : charNormWeight R a x t * (1 + z) ^ (-(1 + a)) ≤ max 1 (Real.log 2)⁻¹ := by
    rcases le_or_gt (1 + a) 0 with h1a | h1a
    · have hpow : (1 + z) ^ (-(1 + a)) ≤ (1 + t + x) ^ (-(1 + a)) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left hpow hw_xt0).trans
        (charNormWeight_mul_inv_add_le hR ht hx)
    · have hpow : (1 + z) ^ (-(1 + a)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1z (by linarith)
      rcases le_or_gt (t - x) R with hstrip | hcone
      · exact (mul_le_mul (charNormWeight_le_of_strip hR ht hx hstrip) hpow
          (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq (mul_one _)
      · have hwc := charNormWeight_le_of_cone (a := a) hR hx hcone.le
        have hnot1 : ¬ (a < -1) := by linarith
        rw [ite_eq_right hnot1] at hwc
        have hpow2 : (1 + t - x) ^ (1 + a) ≤ (1 + z) ^ (1 + a) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hca : (if a = 0 then max 1 (Real.log 2)⁻¹ else 1) ≤ max 1 (Real.log 2)⁻¹ := by
          split_ifs <;> simp
        have hw2 : charNormWeight R a x t ≤ max 1 (Real.log 2)⁻¹ * (1 + z) ^ (1 + a) :=
          hwc.trans (mul_le_mul hca hpow2 (Real.rpow_nonneg (by linarith) _) (by positivity))
        calc
          charNormWeight R a x t * (1 + z) ^ (-(1 + a))
            ≤ (max 1 (Real.log 2)⁻¹ * (1 + z) ^ (1 + a)) * (1 + z) ^ (-(1 + a)) :=
              mul_le_mul_of_nonneg_right hw2 (Real.rpow_nonneg (by linarith) _)
          _ = max 1 (Real.log 2)⁻¹ * ((1 + z) ^ (1 + a) * (1 + z) ^ (-(1 + a))) := by ring
          _ = max 1 (Real.log 2)⁻¹ := by
              rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, mul_one]
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rw [ite_eq_right (not_lt.mpr ha_neg.le), ite_eq_right ha_neg.ne]
    have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
    have hzR_le : (z + R) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hap.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hzR_le
    have hE_a := rpow_neg_mul_le_lifespanWeightE (b := b) ha_neg hp hR hT
    calc
      charNormWeight R a x t * (1 + z) ^ (-(1 + a)) * (z + R) ^ (-a * p)
        ≤ max 1 (Real.log 2)⁻¹ * (2 ^ (-a * p) * lifespanWeightE p a b R T) :=
          mul_le_mul hw_le (hzR_le.trans (mul_le_mul_of_nonneg_left hE_a (by positivity)))
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p) * lifespanWeightE p a b R T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  · simp only [lt_irrefl, ↓reduceIte, add_zero] at hw_le ⊢
    have hw_le0 : charNormWeight R 0 x t * (1 + z) ^ (-1 : ℝ) ≤ max 1 (Real.log 2)⁻¹ := by
      simpa using hw_le
    have hlog_z : Real.log (z + 2 * R) ≤ Real.log (t + x + 2 * R) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_pow : (Real.log (z + 2 * R)) ^ p ≤ (Real.log (t + x + 2 * R)) ^ p :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_z hp0.le
    have hE0 := log_rpow_le_lifespanWeightE (b := b) hp hR hT ht htT hx hxR
    calc
      charNormWeight R 0 x t * (1 + z) ^ (-(1 : ℝ)) * (Real.log (z + 2 * R)) ^ p
        ≤ max 1 (Real.log 2)⁻¹ *
            ((if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)) *
              lifespanWeightE p 0 b R T) :=
          mul_le_mul hw_le0 (hlog_pow.trans hE0)
            (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
      _ = max 1 (Real.log 2)⁻¹ *
            (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)) *
            lifespanWeightE p 0 b R T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · rw [ite_eq_left ha_pos, mul_one]
    calc
      charNormWeight R a x t * (1 + z) ^ (-(1 + a))
        ≤ max 1 (Real.log 2)⁻¹ * 1 := by simpa using hw_le
      _ ≤ max 1 (Real.log 2)⁻¹ * lifespanWeightE p a b R T :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma strip_weight_mul_strip_rpow_le {p a b R T x t : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (ht : 0 ≤ t) (htT : t ≤ T) (hx : 0 ≤ x) (hxR : x ≤ t + R)
    (hRtx : R ≤ t + x) (htxR : t - x ≤ R) :
    charNormWeight R a x t * (1 + t + x) ^ (-(1 + a)) *
        (if 0 < a then 1
         else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
         else (t + x + R) ^ (-a * p)) ≤
      max (max 1 (Real.log 2)⁻¹)
        (max (max (2 ^ p) (3 * (p - 1) ^ (p - 1))) (2 ^ (-a * p))) *
        lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have hE : 1 ≤ lifespanWeightE p a b R T := one_le_lifespanWeightE hp hR hT
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rw [ite_eq_right (not_lt.mpr ha_neg.le), ite_eq_right ha_neg.ne]
    have hnot : ¬ (R < t - x) := not_lt.mpr htxR
    have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
    have hw : charNormWeight R a x t = (t + x + R) ^ a := by
      rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_right hnot, ite_eq_right hnot0,
        ite_eq_right ha_neg.ne]
    rw [hw]
    have h1tx : 0 < 1 + t + x := by linarith
    have htxR_pos : 0 < t + x + R := by linarith
    have htxR_ge1 : 1 ≤ t + x + R := by linarith
    have hinv_le : (1 + t + x) ^ (-(1 + a)) ≤ (t + x + R) ^ (-a) := by
      rcases le_or_gt (-1) a with ha1 | ha1
      · have hle1 : (1 + t + x) ^ (-(1 + a)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hge1 : 1 ≤ (t + x + R) ^ (-a) := Real.one_le_rpow htxR_ge1 (by linarith)
        exact hle1.trans hge1
      · have h1 : (1 + t + x) ^ (-(1 + a)) ≤ (t + x + R) ^ (-(1 + a)) :=
          Real.rpow_le_rpow h1tx.le (by linarith) (by linarith)
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le htxR_ge1 (by linarith))
    have hcomb : (t + x + R) ^ a * (t + x + R) ^ (-a) * (t + x + R) ^ (-a * p) =
        (t + x + R) ^ (-a * p) := by
      rw [← Real.rpow_add htxR_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hap : 0 < -a * p := mul_pos (neg_pos.mpr ha_neg) hp0
    have hpow_T : (t + x + R) ^ (-a * p) ≤ (2 * (T + 2 * R)) ^ (-a * p) :=
      Real.rpow_le_rpow htxR_pos.le (by linarith) hap.le
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hpow_T
    have hEa := rpow_neg_mul_le_lifespanWeightE (b := b) ha_neg hp hR hT
    calc
      (t + x + R) ^ a * (1 + t + x) ^ (-(1 + a)) * (t + x + R) ^ (-a * p)
        ≤ (t + x + R) ^ a * (t + x + R) ^ (-a) * (t + x + R) ^ (-a * p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg htxR_pos.le _))
            (Real.rpow_nonneg htxR_pos.le _)
      _ = (t + x + R) ^ (-a * p) := hcomb
      _ ≤ 2 ^ (-a * p) * lifespanWeightE p a b R T :=
          hpow_T.trans (mul_le_mul_of_nonneg_left hEa (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  · simp only [lt_irrefl, ↓reduceIte, add_zero]
    have hnot : ¬ (R < t - x) := not_lt.mpr htxR
    have hw : charNormWeight R 0 x t = (Real.log (t + x + 2 * R))⁻¹ := by
      rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_right hnot]
      simp only [lt_irrefl, ↓reduceIte]
    rw [hw]
    have hlog_pos : 0 < Real.log (t + x + 2 * R) := Real.log_pos (by linarith)
    have hcomb : (Real.log (t + x + 2 * R))⁻¹ * (1 + t + x) ^ (-(1 : ℝ)) *
        (Real.log (t + x + 2 * R)) ^ p =
        (Real.log (t + x + 2 * R)) ^ (p - 1) * (1 + t + x)⁻¹ := by
      have h1 : (Real.log (t + x + 2 * R))⁻¹ * (Real.log (t + x + 2 * R)) ^ p =
          (Real.log (t + x + 2 * R)) ^ (p - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hlog_pos, neg_add_eq_sub]
      rw [Real.rpow_neg_one]
      calc
        (Real.log (t + x + 2 * R))⁻¹ * (1 + t + x)⁻¹ * (Real.log (t + x + 2 * R)) ^ p
          = ((Real.log (t + x + 2 * R))⁻¹ * (Real.log (t + x + 2 * R)) ^ p) * (1 + t + x)⁻¹ :=
            by ring
        _ = (Real.log (t + x + 2 * R)) ^ (p - 1) * (1 + t + x)⁻¹ := by rw [h1]
    rw [hcomb]
    rcases le_or_gt (-p) b with hb | hb
    · have hexp_ge : Real.exp 1 ≤ t + x + 2 * R := Real.exp_one_lt_d9.le.trans (by linarith)
      have hlog_ge1 : 1 ≤ Real.log (t + x + 2 * R) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hexp_ge
      have hpow_le : (Real.log (t + x + 2 * R)) ^ (p - 1) ≤ (Real.log (t + x + 2 * R)) ^ p :=
        Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
      have hinv_le1 : (1 + t + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hlog_T := log_add_two_mul_le hR hT ht htT hx hxR
      rw [lifespanWeightE_of_zero hb]
      have hpow_T : (Real.log (t + x + 2 * R)) ^ p ≤ 2 ^ p * (Real.log (T + 3 * R)) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))]
        exact Real.rpow_le_rpow hlog_pos.le hlog_T hp0.le
      calc
        (Real.log (t + x + 2 * R)) ^ (p - 1) * (1 + t + x)⁻¹
          ≤ (Real.log (t + x + 2 * R)) ^ p * 1 :=
            mul_le_mul hpow_le hinv_le1 (inv_nonneg.mpr (by linarith))
              (Real.rpow_nonneg hlog_pos.le _)
        _ ≤ 2 ^ p * (Real.log (T + 3 * R)) ^ p := by simpa using hpow_T
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
            (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    · have hp1 : 0 < p - 1 := by linarith
      have hrl := rpow_log_le_mul_rpow (u := t + x + 2 * R) (by linarith) hp1 zero_lt_one
      rw [div_one, Real.rpow_one] at hrl
      have hu_le : t + x + 2 * R ≤ 3 * (1 + t + x) := by linarith
      have h1tx_pos : 0 < 1 + t + x := by linarith
      have hprod : (Real.log (t + x + 2 * R)) ^ (p - 1) * (1 + t + x)⁻¹ ≤
          3 * (p - 1) ^ (p - 1) := by
        calc
          (Real.log (t + x + 2 * R)) ^ (p - 1) * (1 + t + x)⁻¹
            ≤ ((p - 1) ^ (p - 1) * (3 * (1 + t + x))) * (1 + t + x)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (hrl.trans (mul_le_mul_of_nonneg_left hu_le (Real.rpow_nonneg hp1.le _)))
                (inv_nonneg.mpr h1tx_pos.le)
          _ = 3 * (p - 1) ^ (p - 1) * ((1 + t + x) * (1 + t + x)⁻¹) := by ring
          _ = 3 * (p - 1) ^ (p - 1) := by rw [mul_inv_cancel₀ h1tx_pos.ne', mul_one]
      calc
        (Real.log (t + x + 2 * R)) ^ (p - 1) * (1 + t + x)⁻¹
          ≤ 3 * (p - 1) ^ (p - 1) * 1 := by simpa using hprod
        _ ≤ 3 * (p - 1) ^ (p - 1) * lifespanWeightE p 0 b R T :=
            mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) (by positivity)
  · rw [ite_eq_left ha_pos, mul_one]
    exact (charNormWeight_mul_inv_add_le hR ht hx).trans
      (le_mul_of_one_le_right (by positivity) hE |>.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))

private lemma continuous_abs_two_mul_sub_rpow (u q : ℝ) :
    Continuous fun s : ℝ ↦ (1 + |2 * s - u|) ^ q := by
  refine Continuous.rpow_const ?_ fun s ↦ Or.inl ?_
  · exact continuous_const.add ((continuous_const.mul continuous_id).sub continuous_const).abs
  · linarith [abs_nonneg (2 * s - u)]

private lemma Iplus_strip_integral_le {p a b R x t A B : ℝ}
    (hR : 1 ≤ R) (hx : 0 ≤ x)
    (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBt : B ≤ t)
    (hc1A : (t + x - R) / 2 ≤ A) (hBc2 : B ≤ (t + x + R) / 2)
    (hint : IntervalIntegrable (fun s : ℝ ↦
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
        charKernel a b (x + t - s) s) volume A B) :
    (∫ s in A..B,
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
        charKernel a b (x + t - s) s) ≤
      (if 0 < a then 1
       else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
       else (t + x + R) ^ (-a * p)) *
      (2 ^ |1 + a| * 3 ^ |1 + b|) * (1 + t + x) ^ (-(1 + a)) *
      (R * max 1 ((1 + R) ^ (-(1 + b)))) := by
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let Cb : ℝ := R * max 1 ((1 + R) ^ (-(1 + b)))
  let W : ℝ :=
    if 0 < a then 1
    else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
    else (t + x + R) ^ (-a * p)
  have ht0 : 0 ≤ t := hA0.trans (hAB.trans hBt)
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    · exact Real.rpow_nonneg (by linarith) _
  have hKab_nonneg : 0 ≤ Kab := by positivity
  let M : ℝ := W * Kab * (1 + t + x) ^ (-(1 + a))
  have hM_nonneg : 0 ≤ M := mul_nonneg (mul_nonneg hW_nonneg hKab_nonneg)
    (Real.rpow_nonneg (by linarith) _)
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ M * (1 + |2 * s - (t + x)|) ^ (-(1 + b))) volume A B :=
    ((continuous_abs_two_mul_sub_rpow (t + x) (-(1 + b))).const_mul M).intervalIntegrable A B
  have hmono :
      (∫ s in A..B,
        (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
          charKernel a b (x + t - s) s) ≤
        ∫ s in A..B, M * (1 + |2 * s - (t + x)|) ^ (-(1 + b)) := by
    refine integral_mono_on_Ioc hAB hint hint_rhs fun s hs ↦ ?_
    rw [Set.mem_Ioc] at hs
    have hs0 : 0 ≤ s := hA0.trans hs.1.le
    have hy_nonneg : 0 ≤ x + t - s := by linarith [hs.2]
    have hstrip_y : s - |x + t - s| ≤ R := by
      rw [abs_of_nonneg hy_nonneg]
      linarith [hs.2]
    have hw_s : (charNormWeight R a (x + t - s) s) ^ (-p) = W := by
      rw [charNormWeight_rpow_neg_of_strip hR hs0 hstrip_y, abs_of_nonneg hy_nonneg]
      have heq : s + (x + t - s) = t + x := by ring
      rw [heq]
    have hw_if :
        (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) ≤ W := by
      split_ifs
      · exact hw_s.le
      · exact hW_nonneg
    have hK := charKernel_upper a b (x + t - s) s hs0
    rw [abs_of_nonneg hy_nonneg] at hK
    have heq1 : 1 + s + (x + t - s) = 1 + t + x := by ring
    have heq2 : s - (x + t - s) = 2 * s - (t + x) := by ring
    rw [heq1, heq2, show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl] at hK
    have hK' : charKernel a b (x + t - s) s ≤
        Kab * (1 + t + x) ^ (-(1 + a)) * (1 + |2 * s - (t + x)|) ^ (-(1 + b)) := by
      linarith [show Kab * ((1 + t + x) ^ (-(1 + a)) * (1 + |2 * s - (t + x)|) ^ (-(1 + b))) =
        Kab * (1 + t + x) ^ (-(1 + a)) * (1 + |2 * s - (t + x)|) ^ (-(1 + b)) from by ring]
    calc
      (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
          charKernel a b (x + t - s) s
        ≤ W * (Kab * (1 + t + x) ^ (-(1 + a)) * (1 + |2 * s - (t + x)|) ^ (-(1 + b))) :=
          mul_le_mul hw_if hK' (charKernel_nonneg a b _ s) hW_nonneg
      _ = M * (1 + |2 * s - (t + x)|) ^ (-(1 + b)) := by dsimp [M]; ring
  rw [intervalIntegral.integral_const_mul] at hmono
  have hint_b : ∫ s in A..B, (1 + |2 * s - (t + x)|) ^ (-(1 + b)) ≤ Cb := by
    refine integral_one_add_abs_two_mul_sub_le (by linarith) hAB fun s hs ↦ ?_
    rw [Set.mem_Icc] at hs
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  exact hmono.trans (mul_le_mul_of_nonneg_left hint_b hM_nonneg)

/-- Weighted cone bound `charNormWeight R a x t * Iplus R a b p x t ≤ C * lifespanWeightE p a b R T`
for `0 ≤ x`, `0 ≤ t ≤ T`, and `x ≤ t + R`. -/
theorem charNormWeight_mul_Iplus_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C > 0, ∀ (T x t : ℝ), 0 ≤ T → 0 ≤ x → 0 ≤ t → t ≤ T → x ≤ t + R →
      charNormWeight R a x t * Iplus R a b p x t ≤ C * lifespanWeightE p a b R T := by
  let Kab : ℝ := 2 ^ |1 + a| * 3 ^ |1 + b|
  let Cb : ℝ := R * max 1 ((1 + R) ^ (-(1 + b)))
  let Csmall : ℝ :=
    max 1 (Real.log 2)⁻¹ *
      max 1 (max ((Real.log (3 * R)) ^ p) ((2 * R) ^ (-a * p))) *
      max 1 ((1 + R) ^ (-(1 + a))) * (Kab * Cb)
  let Cstrip : ℝ :=
    max (max 1 (Real.log 2)⁻¹)
      (max (max (2 ^ p) (3 * (p - 1) ^ (p - 1))) (2 ^ (-a * p))) * (Kab * Cb)
  let CconeStrip : ℝ :=
    max (max 1 (Real.log 2)⁻¹)
      (max (max 1 (Real.log 2)⁻¹ *
          (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)))
        (max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p))) * (Kab * Cb)
  let CconeTail : ℝ :=
    Kab *
      (if -1 ≤ a then
        max 1 (Real.log 2)⁻¹ *
          (if 0 < p * (1 + a) + b then (2 * (p * (1 + a) + b))⁻¹
           else if p * (1 + a) + b = 0 then 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1)
           else (2 * (-p * (1 + a) - b))⁻¹)
       else
        (if 0 < b then (2 * b)⁻¹ * 2 ^ (-p * (1 + a))
         else if b = 0 then 2⁻¹ * p⁻¹ * 2 ^ (-a * p)
         else (2 * (-b))⁻¹ * 2 ^ (-p * (1 + a) - b)))
  refine ⟨max Csmall (max Cstrip (CconeStrip + CconeTail)), ?_, ?_⟩
  · have hKab : 0 < Kab := by positivity
    have hCb : 0 < Cb := mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    have hCs : 0 < Csmall := by positivity
    exact lt_of_lt_of_le hCs (le_max_left _ _)
  · intro T x t hT hx ht htT hxR
    have hKab : 0 < Kab := by positivity
    have hCb_nonneg : 0 ≤ Cb := mul_nonneg (by linarith) (le_trans zero_le_one (le_max_left 1 _))
    have hp0 : 0 < p := by linarith
    have hE : 1 ≤ lifespanWeightE p a b R T := one_le_lifespanWeightE hp hR hT
    have hw_nonneg : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht).le
    have hint_full := intervalIntegrable_Iplus (R := R) (a := a) (b := b) (p := p) (x := x)
      (t := t) hp0 hR ht
    rw [Iplus_def]
    rcases lt_or_ge (t + x) R with htx_lt | hRtx
    · -- Case 1: t + x < R
      let M : ℝ :=
        max 1 (max ((Real.log (3 * R)) ^ p) ((2 * R) ^ (-a * p))) *
          max 1 ((1 + R) ^ (-(1 + a))) * Kab
      have hM_nonneg : 0 ≤ M := by positivity
      have hint_rhs : IntervalIntegrable
          (fun s : ℝ ↦ M * (1 + |2 * s - (t + x)|) ^ (-(1 + b))) volume 0 t :=
        ((continuous_abs_two_mul_sub_rpow (t + x) (-(1 + b))).const_mul M).intervalIntegrable 0 t
      have hmono :
          ∫ s in (0 : ℝ)..t,
            (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
              charKernel a b (x + t - s) s ≤
            ∫ s in (0 : ℝ)..t, M * (1 + |2 * s - (t + x)|) ^ (-(1 + b)) := by
        refine integral_mono_on_Ioc ht hint_full hint_rhs fun s hs ↦ ?_
        rw [Set.mem_Ioc] at hs
        have hs0 : 0 ≤ s := hs.1.le
        have hst : s ≤ t := hs.2
        have hy_nonneg : 0 ≤ x + t - s := by linarith
        have hstrip_y : s - |x + t - s| ≤ R := by
          rw [abs_of_nonneg hy_nonneg]
          linarith
        have hw_s : (charNormWeight R a (x + t - s) s) ^ (-p) ≤
            max 1 (max ((Real.log (3 * R)) ^ p) ((2 * R) ^ (-a * p))) := by
          rw [charNormWeight_rpow_neg_of_strip hR hs0 hstrip_y, abs_of_nonneg hy_nonneg]
          split_ifs with ha_pos ha0
          · exact le_max_left _ _
          · have hlog_le : Real.log (s + (x + t - s) + 2 * R) ≤ Real.log (3 * R) :=
              Real.log_le_log (by linarith) (by linarith)
            have hpow : (Real.log (s + (x + t - s) + 2 * R)) ^ p ≤ (Real.log (3 * R)) ^ p :=
              Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog_le hp0.le
            exact (hpow.trans (le_max_left _ _)).trans (le_max_right _ _)
          · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha0
            have hap : 0 ≤ -a * p := (mul_pos (neg_pos.mpr ha_neg) hp0).le
            have hpow : (s + (x + t - s) + R) ^ (-a * p) ≤ (2 * R) ^ (-a * p) :=
              Real.rpow_le_rpow (by linarith) (by linarith) hap
            exact (hpow.trans (le_max_right _ _)).trans (le_max_right _ _)
        have hw_if :
            (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) ≤
              max 1 (max ((Real.log (3 * R)) ^ p) ((2 * R) ^ (-a * p))) := by
          split_ifs
          · exact hw_s
          · exact le_trans zero_le_one (le_max_left _ _)
        have hK := charKernel_upper a b (x + t - s) s hs0
        rw [abs_of_nonneg hy_nonneg] at hK
        have h1tx_le : (1 + s + (x + t - s)) ^ (-(1 + a)) ≤ max 1 ((1 + R) ^ (-(1 + a))) := by
          have heq1 : 1 + s + (x + t - s) = 1 + t + x := by ring
          rw [heq1]
          rcases le_total (-(1 + a)) 0 with hexp | hexp
          · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hexp).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow (by linarith) (by linarith) hexp).trans (le_max_right _ _)
        have hK_le : charKernel a b (x + t - s) s ≤
            max 1 ((1 + R) ^ (-(1 + a))) * Kab *
              (1 + |2 * s - (t + x)|) ^ (-(1 + b)) := by
          have heq2 : s - (x + t - s) = 2 * s - (t + x) := by ring
          rw [heq2, show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl] at hK
          calc
            charKernel a b (x + t - s) s
              ≤ Kab * ((1 + s + (x + t - s)) ^ (-(1 + a)) *
                  (1 + |2 * s - (t + x)|) ^ (-(1 + b))) := hK
            _ ≤ Kab * (max 1 ((1 + R) ^ (-(1 + a))) *
                  (1 + |2 * s - (t + x)|) ^ (-(1 + b))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h1tx_le (by positivity)) hKab.le
            _ = max 1 ((1 + R) ^ (-(1 + a))) * Kab *
                  (1 + |2 * s - (t + x)|) ^ (-(1 + b)) := by ring
        calc
          (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
              charKernel a b (x + t - s) s
            ≤ max 1 (max ((Real.log (3 * R)) ^ p) ((2 * R) ^ (-a * p))) *
                (max 1 ((1 + R) ^ (-(1 + a))) * Kab *
                  (1 + |2 * s - (t + x)|) ^ (-(1 + b))) :=
              mul_le_mul hw_if hK_le (charKernel_nonneg a b _ s) (by positivity)
          _ = M * (1 + |2 * s - (t + x)|) ^ (-(1 + b)) := by dsimp [M]; ring
      rw [intervalIntegral.integral_const_mul] at hmono
      have hint_b : ∫ s in (0 : ℝ)..t, (1 + |2 * s - (t + x)|) ^ (-(1 + b)) ≤ Cb := by
        refine integral_one_add_abs_two_mul_sub_le (by linarith) ht fun s hs ↦ ?_
        rw [Set.mem_Icc] at hs
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      have hw_xt : charNormWeight R a x t ≤ max 1 (Real.log 2)⁻¹ :=
        charNormWeight_le_of_strip hR ht hx (by linarith)
      have hCsmall_nonneg : 0 ≤ Csmall := by positivity
      calc
        charNormWeight R a x t *
            ∫ s in (0 : ℝ)..t,
              (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                charKernel a b (x + t - s) s
          ≤ max 1 (Real.log 2)⁻¹ * (M * Cb) :=
            mul_le_mul hw_xt (hmono.trans (mul_le_mul_of_nonneg_left hint_b hM_nonneg))
              (Iplus_nonneg hR ht) (by positivity)
        _ = Csmall * 1 := by dsimp [Csmall, M, Cb, Kab]; ring
        _ ≤ Csmall * lifespanWeightE p a b R T :=
            mul_le_mul_of_nonneg_left hE hCsmall_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · -- R ≤ t + x
      set c₁ : ℝ := (t + x - R) / 2
      have hc₁0 : 0 ≤ c₁ := by dsimp [c₁]; linarith
      have hc₁t : c₁ ≤ t := by dsimp [c₁]; linarith
      have hint1 := intervalIntegrable_split_left hint_full hc₁0 hc₁t
      have hint2 := intervalIntegrable_split_right hint_full hc₁0 hc₁t
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hzero1 :
          ∫ s in (0 : ℝ)..c₁,
            (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
              charKernel a b (x + t - s) s = 0 := by
        refine integral_eq_zero_of_eq_zero_on_Ico hc₁0 fun s hs ↦ ?_
        rw [Set.mem_Ico] at hs
        have hc₁_eq : c₁ = (t + x - R) / 2 := rfl
        have hnot : ¬ (|x + t - s| ≤ s + R) := by
          rw [abs_of_nonneg (by linarith [hs.2])]
          linarith [hs.2, hc₁_eq]
        rw [ite_eq_right hnot, zero_mul]
      rw [hzero1, zero_add]
      rcases le_or_gt (t - x) R with htxR | hcone
      · -- Case 2: R ≤ t + x and t - x ≤ R
        have hc₁_eq : c₁ = (t + x - R) / 2 := rfl
        have hstrip_int := Iplus_strip_integral_le (p := p) (b := b) hR hx hc₁0 hc₁t le_rfl
          hc₁_eq.ge (by linarith) hint2
        have hstrip_prod := strip_weight_mul_strip_rpow_le (a := a) (b := b) hp hR hT ht htT hx
          hxR hRtx htxR
        calc
          charNormWeight R a x t *
              ∫ s in c₁..t,
                (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                  charKernel a b (x + t - s) s
            ≤ charNormWeight R a x t *
                ((if 0 < a then 1
                  else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
                  else (t + x + R) ^ (-a * p)) *
                  Kab * (1 + t + x) ^ (-(1 + a)) * Cb) :=
              mul_le_mul_of_nonneg_left hstrip_int hw_nonneg
          _ = (charNormWeight R a x t * (1 + t + x) ^ (-(1 + a)) *
                (if 0 < a then 1
                 else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
                 else (t + x + R) ^ (-a * p))) * (Kab * Cb) := by ring
          _ ≤ (max (max 1 (Real.log 2)⁻¹)
                  (max (max (2 ^ p) (3 * (p - 1) ^ (p - 1))) (2 ^ (-a * p))) *
                lifespanWeightE p a b R T) * (Kab * Cb) :=
              mul_le_mul_of_nonneg_right hstrip_prod (mul_nonneg hKab.le hCb_nonneg)
          _ = Cstrip * lifespanWeightE p a b R T := by dsimp [Cstrip]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (by linarith)
      · -- Case 3: R < t - x
        set c₂ : ℝ := (t + x + R) / 2
        have hc₁₂ : c₁ ≤ c₂ := by dsimp [c₁, c₂]; linarith
        have hc₂t : c₂ ≤ t := by dsimp [c₂]; linarith
        have hint2a := intervalIntegrable_split_left hint2 hc₁₂ hc₂t
        have hint2b := intervalIntegrable_split_right hint2 hc₁₂ hc₂t
        rw [← intervalIntegral.integral_add_adjacent_intervals hint2a hint2b, mul_add]
        -- Piece 3a: [c₁, c₂]
        have hstrip1 := Iplus_strip_integral_le (p := p) (b := b) hR hx hc₁0 hc₁₂ hc₂t
          le_rfl le_rfl hint2a
        have hcs1 := cone_weight_mul_strip_rpow_le (a := a) (b := b) hp hR hT ht htT hx hxR
          hRtx (by linarith) le_rfl
        rw [← add_assoc] at hcs1
        have hpiece1 :
            charNormWeight R a x t *
              ∫ s in c₁..c₂,
                (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                  charKernel a b (x + t - s) s ≤
              CconeStrip * lifespanWeightE p a b R T := by
          calc
            charNormWeight R a x t *
                ∫ s in c₁..c₂,
                  (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                    charKernel a b (x + t - s) s
              ≤ charNormWeight R a x t *
                  ((if 0 < a then 1
                    else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
                    else (t + x + R) ^ (-a * p)) *
                    Kab * (1 + t + x) ^ (-(1 + a)) * Cb) :=
                mul_le_mul_of_nonneg_left hstrip1 hw_nonneg
            _ = (charNormWeight R a x t * (1 + t + x) ^ (-(1 + a)) *
                  (if 0 < a then 1
                   else if a = 0 then (Real.log (t + x + 2 * R)) ^ p
                   else (t + x + R) ^ (-a * p))) * (Kab * Cb) := by ring
            _ ≤ (max (max 1 (Real.log 2)⁻¹)
                    (max (max 1 (Real.log 2)⁻¹ *
                        (if -p ≤ b then 2 ^ p else (p / (-p - b)) ^ p * 2 ^ (-p - b)))
                      (max 1 (Real.log 2)⁻¹ * 2 ^ (-a * p))) *
                  lifespanWeightE p a b R T) * (Kab * Cb) :=
                mul_le_mul_of_nonneg_right hcs1 (mul_nonneg hKab.le hCb_nonneg)
            _ = CconeStrip * lifespanWeightE p a b R T := by dsimp [CconeStrip]; ring
        -- Piece 3b: [c₂, t]
        have hc₂_eq : c₂ = (t + x + R) / 2 := rfl
        have hc₂_two : 2 * c₂ = t + x + R := by rw [hc₂_eq]; ring
        have huA : 1 ≤ 1 + 2 * c₂ - (t + x) := by
          have heq : 1 + 2 * c₂ - (t + x) = 1 + R := by rw [hc₂_eq]; ring
          linarith
        have huB : 1 + 2 * t - (t + x) = 1 + t - x := by ring
        have hpiece2 :
            charNormWeight R a x t *
              ∫ s in c₂..t,
                (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                  charKernel a b (x + t - s) s ≤
              CconeTail * lifespanWeightE p a b R T := by
          by_cases ha1 : -1 ≤ a
          · have hint_rhs2 : IntervalIntegrable
                (fun s : ℝ ↦ Kab * (1 + t + x) ^ (-(1 + a)) *
                  (1 + 2 * s - (t + x)) ^ (-(p * (1 + a) + 1 + b))) volume c₂ t :=
              ((continuousOn_one_add_two_mul_sub (t + x) (Set.Icc c₂ t)).rpow_const
                (fun s hs ↦ Or.inl (by rw [Set.mem_Icc] at hs; linarith [hs.1, hc₂_two]))).const_mul
                (Kab * (1 + t + x) ^ (-(1 + a))) |>.intervalIntegrable_of_Icc hc₂t
            have hmono2 :
                ∫ s in c₂..t,
                  (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                    charKernel a b (x + t - s) s ≤
                  ∫ s in c₂..t, Kab * (1 + t + x) ^ (-(1 + a)) *
                    (1 + 2 * s - (t + x)) ^ (-(p * (1 + a) + 1 + b)) := by
              refine integral_mono_on_Ioc hc₂t hint2b hint_rhs2 fun s hs ↦ ?_
              rcases hs with ⟨hs1, hst⟩
              have hs0 : 0 ≤ s := hc₁0.trans (hc₁₂.trans hs1.le)
              have hy_nonneg : 0 ≤ x + t - s := by linarith
              have hcone_y : R < s - |x + t - s| := by
                rw [abs_of_nonneg hy_nonneg]
                linarith [hs1, hc₂_two]
              have hw_s : (charNormWeight R a (x + t - s) s) ^ (-p) =
                  (1 + 2 * s - (t + x)) ^ (-p * (1 + a)) := by
                rw [charNormWeight_rpow_neg_of_cone hR hcone_y,
                  ite_eq_right (not_lt.mpr ha1), abs_of_nonneg hy_nonneg]
                congr 1
                ring
              have hcond : |x + t - s| ≤ s + R := by
                rw [abs_of_nonneg hy_nonneg]
                linarith [hs1, hc₂_two]
              rw [ite_eq_left hcond, hw_s]
              have hK := charKernel_upper a b (x + t - s) s hs0
              rw [abs_of_nonneg hy_nonneg] at hK
              have heq1 : 1 + s + (x + t - s) = 1 + t + x := by ring
              have hs_diff : s - (x + t - s) = 2 * s - (t + x) := by ring
              have h2s_pos : 0 < 1 + 2 * s - (t + x) := by linarith [hs1, hc₂_two]
              have heq2 : |s - (x + t - s)| = 2 * s - (t + x) := by
                rw [hs_diff, abs_of_nonneg (by linarith [hs1, hc₂_two, hR])]
              rw [heq1, heq2, show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl,
                ← add_sub_assoc] at hK
              calc
                (1 + 2 * s - (t + x)) ^ (-p * (1 + a)) * charKernel a b (x + t - s) s
                  ≤ (1 + 2 * s - (t + x)) ^ (-p * (1 + a)) *
                      (Kab * ((1 + t + x) ^ (-(1 + a)) *
                        (1 + 2 * s - (t + x)) ^ (-(1 + b)))) :=
                    mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg h2s_pos.le _)
                _ = Kab * (1 + t + x) ^ (-(1 + a)) *
                      ((1 + 2 * s - (t + x)) ^ (-p * (1 + a)) *
                        (1 + 2 * s - (t + x)) ^ (-(1 + b))) := by ring
                _ = Kab * (1 + t + x) ^ (-(1 + a)) *
                      (1 + 2 * s - (t + x)) ^ (-(p * (1 + a) + 1 + b)) := by
                    rw [← Real.rpow_add h2s_pos]
                    congr 2
                    ring
            rw [intervalIntegral.integral_const_mul] at hmono2
            have hint_tail := integral_rpow_le_lifespanWeightE (b := b) ha1 hp hR hT htT hx
              hcone.le hc₂t huA huB
            have hw_xt := charNormWeight_mul_inv_add_le (a := a) hR ht hx
            have hC_eq : CconeTail =
                Kab * (max 1 (Real.log 2)⁻¹ *
                  (if 0 < p * (1 + a) + b then (2 * (p * (1 + a) + b))⁻¹
                   else if p * (1 + a) + b = 0 then 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1)
                   else (2 * (-p * (1 + a) - b))⁻¹)) := by
              simp only [CconeTail, ha1, ↓reduceIte]
            rw [hC_eq]
            have htail_nonneg : 0 ≤ ∫ s in c₂..t,
                (1 + 2 * s - (t + x)) ^ (-(p * (1 + a) + 1 + b)) :=
              intervalIntegral.integral_nonneg hc₂t fun s hs ↦ by
                rw [Set.mem_Icc] at hs
                exact Real.rpow_nonneg (by linarith [hs.1, hc₂_two]) _
            calc
              charNormWeight R a x t *
                  ∫ s in c₂..t,
                    (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                      charKernel a b (x + t - s) s
                ≤ charNormWeight R a x t *
                    (Kab * (1 + t + x) ^ (-(1 + a)) *
                      ∫ s in c₂..t, (1 + 2 * s - (t + x)) ^ (-(p * (1 + a) + 1 + b))) :=
                  mul_le_mul_of_nonneg_left hmono2 hw_nonneg
              _ = Kab * (charNormWeight R a x t * (1 + t + x) ^ (-(1 + a))) *
                    ∫ s in c₂..t, (1 + 2 * s - (t + x)) ^ (-(p * (1 + a) + 1 + b)) := by ring
              _ ≤ Kab * max 1 (Real.log 2)⁻¹ *
                    ((if 0 < p * (1 + a) + b then (2 * (p * (1 + a) + b))⁻¹
                      else if p * (1 + a) + b = 0 then 2⁻¹ * (if a < 0 then (-a * p)⁻¹ else 1)
                      else (2 * (-p * (1 + a) - b))⁻¹) * lifespanWeightE p a b R T) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hw_xt hKab.le) hint_tail htail_nonneg
                    (mul_nonneg hKab.le (le_trans zero_le_one (le_max_left _ _)))
              _ = _ := by ring
          · push Not at ha1
            have hint_rhs2 : IntervalIntegrable
                (fun s : ℝ ↦ Kab * (1 + t + x) ^ (-(1 + a)) * (1 + t + x) ^ (-p * (1 + a)) *
                  (1 + 2 * s - (t + x)) ^ (-(1 + b))) volume c₂ t :=
              ((continuousOn_one_add_two_mul_sub (t + x) (Set.Icc c₂ t)).rpow_const
                (fun s hs ↦ Or.inl (by rw [Set.mem_Icc] at hs; linarith [hs.1, hc₂_two]))).const_mul
                (Kab * (1 + t + x) ^ (-(1 + a)) * (1 + t + x) ^ (-p * (1 + a)))
                |>.intervalIntegrable_of_Icc hc₂t
            have hmono2 :
                ∫ s in c₂..t,
                  (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                    charKernel a b (x + t - s) s ≤
                  ∫ s in c₂..t, Kab * (1 + t + x) ^ (-(1 + a)) * (1 + t + x) ^ (-p * (1 + a)) *
                    (1 + 2 * s - (t + x)) ^ (-(1 + b)) := by
              refine integral_mono_on_Ioc hc₂t hint2b hint_rhs2 fun s hs ↦ ?_
              rcases hs with ⟨hs1, hst⟩
              have hs0 : 0 ≤ s := hc₁0.trans (hc₁₂.trans hs1.le)
              have hy_nonneg : 0 ≤ x + t - s := by linarith
              have hcone_y : R < s - |x + t - s| := by
                rw [abs_of_nonneg hy_nonneg]
                linarith [hs1, hc₂_two]
              have hw_s : (charNormWeight R a (x + t - s) s) ^ (-p) =
                  (1 + t + x) ^ (-p * (1 + a)) := by
                rw [charNormWeight_rpow_neg_of_cone hR hcone_y,
                  ite_eq_left ha1, abs_of_nonneg hy_nonneg]
                congr 1
                ring
              have hcond : |x + t - s| ≤ s + R := by
                rw [abs_of_nonneg hy_nonneg]
                linarith [hs1, hc₂_two]
              rw [ite_eq_left hcond, hw_s]
              have hK := charKernel_upper a b (x + t - s) s hs0
              rw [abs_of_nonneg hy_nonneg] at hK
              have heq1 : 1 + s + (x + t - s) = 1 + t + x := by ring
              have hs_diff : s - (x + t - s) = 2 * s - (t + x) := by ring
              have heq2 : |s - (x + t - s)| = 2 * s - (t + x) := by
                rw [hs_diff, abs_of_nonneg (by linarith [hs1, hc₂_two, hR])]
              rw [heq1, heq2, show (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| = Kab from rfl,
                ← add_sub_assoc] at hK
              calc
                (1 + t + x) ^ (-p * (1 + a)) * charKernel a b (x + t - s) s
                  ≤ (1 + t + x) ^ (-p * (1 + a)) *
                      (Kab * ((1 + t + x) ^ (-(1 + a)) *
                        (1 + 2 * s - (t + x)) ^ (-(1 + b)))) :=
                    mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg (by linarith) _)
                _ = Kab * (1 + t + x) ^ (-(1 + a)) * (1 + t + x) ^ (-p * (1 + a)) *
                      (1 + 2 * s - (t + x)) ^ (-(1 + b)) := by ring
            rw [intervalIntegral.integral_const_mul] at hmono2
            have hint_tail := rpow_mul_integral_rpow_le_lifespanWeightE (b := b) (Z := 1 + t + x)
              ha1 hp hR hT hc₂t huA (by linarith) (by linarith)
            have hC_eq : CconeTail =
                Kab *
                  (if 0 < b then (2 * b)⁻¹ * 2 ^ (-p * (1 + a))
                   else if b = 0 then 2⁻¹ * p⁻¹ * 2 ^ (-a * p)
                   else (2 * (-b))⁻¹ * 2 ^ (-p * (1 + a) - b)) := by
              simp only [CconeTail, not_le.mpr ha1, ↓reduceIte]
            rw [hC_eq]
            have hw_exact : charNormWeight R a x t * (1 + t + x) ^ (-(1 + a)) = 1 := by
              have hw_c : charNormWeight R a x t = (1 + t + x) ^ (1 + a) := by
                rw [charNormWeight_def, abs_of_nonneg hx, ite_eq_left hcone, ite_eq_left ha1]
              rw [hw_c, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
            calc
              charNormWeight R a x t *
                  ∫ s in c₂..t,
                    (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                      charKernel a b (x + t - s) s
                ≤ charNormWeight R a x t *
                    (Kab * (1 + t + x) ^ (-(1 + a)) * (1 + t + x) ^ (-p * (1 + a)) *
                      ∫ s in c₂..t, (1 + 2 * s - (t + x)) ^ (-(1 + b))) :=
                  mul_le_mul_of_nonneg_left hmono2 hw_nonneg
              _ = Kab * (charNormWeight R a x t * (1 + t + x) ^ (-(1 + a))) *
                    ((1 + t + x) ^ (-p * (1 + a)) *
                      ∫ s in c₂..t, (1 + 2 * s - (t + x)) ^ (-(1 + b))) := by ring
              _ = Kab * ((1 + t + x) ^ (-p * (1 + a)) *
                    ∫ s in c₂..t, (1 + 2 * s - (t + x)) ^ (-(1 + b))) := by rw [hw_exact, mul_one]
              _ ≤ Kab *
                    ((if 0 < b then (2 * b)⁻¹ * 2 ^ (-p * (1 + a))
                      else if b = 0 then 2⁻¹ * p⁻¹ * 2 ^ (-a * p)
                      else (2 * (-b))⁻¹ * 2 ^ (-p * (1 + a) - b)) *
                      lifespanWeightE p a b R T) :=
                  mul_le_mul_of_nonneg_left hint_tail hKab.le
              _ = _ := by ring
        calc
          (charNormWeight R a x t *
              ∫ s in c₁..c₂,
                (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                  charKernel a b (x + t - s) s) +
            charNormWeight R a x t *
              ∫ s in c₂..t,
                (if |x + t - s| ≤ s + R then (charNormWeight R a (x + t - s) s) ^ (-p) else 0) *
                  charKernel a b (x + t - s) s
            ≤ CconeStrip * lifespanWeightE p a b R T + CconeTail * lifespanWeightE p a b R T :=
              add_le_add hpiece1 hpiece2
          _ = (CconeStrip + CconeTail) * lifespanWeightE p a b R T := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
              ((le_max_right _ _).trans (le_max_right _ _)) (by linarith)

end KernelIntegrals

end Papers.arxiv_2211_12295

end
