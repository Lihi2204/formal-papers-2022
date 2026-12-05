module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2206_10004.ErrorReduction
import Papers.arxiv_2206_10004.ErrorSpatialBound
import Papers.arxiv_2206_10004.HeatTelescoping
import Papers.arxiv_2206_10004.MultilinearConfig
import Papers.arxiv_2206_10004.MultilinearConvolution
import Papers.arxiv_2206_10004.MultilinearForms

/-!
# The Error Part: Proof of Lemma 2

This module establishes the multiscale error estimate `error_lemma` bounding
`∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A|`
by `C * J ^ (1 - 2 ^ (-n)) * eps ^ (-1 - varrhoSum k)` across dyadic dilate intervals
`(2 ^ (-(j + 1)), 2 ^ (-j)]`.

## Main declarations

- `error_lemma`

## Source correspondence

Formalizes Lemma 2 (`\label{errlemma}`, `\eqref{lemma2}`, `main.tex:201-206`) and the completion
of Section 4 (`\eqref{Nform}`–`\eqref{mainbound}`, lines 303–363 and 417–445) in
`main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004v1),
proved under standard Lean axioms.

## Formalization Notes

- Display `main.tex:333` omits the inner difference sign convention when bounding
  `\sum_j |\mathcal{N}^\varepsilon_{\lambda_j}(A) - \mathcal{N}^1_{\lambda_j}(A)|` via
  `|(2\pi)^{-1} \sum_v N(v, \lambda_j, \varepsilon, 1, A)|`.
- Formulas `main.tex:323, 356` contain minor subscript typos (`k_v`/`\lambda` for
  `k_1`/`\lambda_j`).
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set
open scoped BigOperators ENNReal

section ErrorLemma

private lemma measurable_betaProd_inv_sq {n : ℕ} {k : Fin n → ℕ} :
    Measurable (fun β : (i : Fin n) → Fin (k i) → ℝ ↦
      ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) :=
  Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun u _ ↦
    ((measurable_pi_apply u).comp (measurable_pi_apply i)).pow_const (-2 : ℝ)

private noncomputable def spatialTildeSlice {n : ℕ} {k : Fin n → ℕ} (v : Fin n) (w : Fin (k v))
    (m : Fin (k v + 1)) (A : Set (TargetSpace k)) (s : ℝ) : ENNReal :=
  ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
    ENNReal.ofReal s⁻¹ *
      (∫⁻ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
          |innerOscInt m (s * betaTilde v w β v w.succ) A qp.1 qp.2.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) qp.1 qp.2)) *
      ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
  ∂betaMeasure k

private lemma measurable_spatialTildeSlice {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1))
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    Measurable (spatialTildeSlice v w m A) := by
  have : SigmaFinite (betaMeasure k) := sigmaFinite_betaMeasure k
  have hm_joint : Measurable (fun sb : ℝ × ((i : Fin n) → Fin (k i) → ℝ) ↦
      ENNReal.ofReal sb.1⁻¹ *
        (∫⁻ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
          ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
            |innerOscInt m (sb.1 * betaTilde v w sb.2 v w.succ) A qp.1 qp.2.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) sb.1
              (betaTilde v w sb.2) qp.1 qp.2)) *
        ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (sb.2 i u) ^ (-2 : ℝ))) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst.inv).mul
      (measurable_thetaTildeSpatial_joint v w m hAm)).mul
      ((ENNReal.measurable_ofReal.comp measurable_betaProd_inv_sq).comp measurable_snd)
  exact Measurable.lintegral_prod_right' hm_joint

private lemma measurable_inv_mul_lintegral_Ioc {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    {f : ℝ → ENNReal} (hf : Measurable f) :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * ∫⁻ s in Set.Ioc (a t) (b t), f s) := by
  let S : Set (ℝ × ℝ) := {ts | a ts.1 < ts.2 ∧ ts.2 ≤ b ts.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hm_ind : Measurable (fun ts : ℝ × ℝ ↦ S.indicator (fun p ↦ f p.2) ts) :=
    (hf.comp measurable_snd).indicator hS
  have heq : (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * ∫⁻ s in Set.Ioc (a t) (b t), f s) =
      fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * ∫⁻ s : ℝ, S.indicator (fun p ↦ f p.2) (t, s) := by
    refine funext fun t ↦ congrArg (ENNReal.ofReal t⁻¹ * ·) ?_
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : a t < s ∧ s ≤ b t <;> simp [S, hs]
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp measurable_inv).mul
    (Measurable.lintegral_prod_right' hm_ind)

private lemma lintegral_finset_sum_meas {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ENNReal} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi : Measurable (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Measurable (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [lintegral_add_left hfi, ih hfs]

private lemma lintegral_inv_Ioc_eq_ofReal_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ s in Set.Ioc a b, ENNReal.ofReal s⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hb : 0 < b := ha.trans_le hab
  have hcont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.Icc a b) :=
    continuousOn_inv₀.mono fun s hs ↦ (ha.trans_le hs.1).ne'
  have hint : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Set.Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun s : ℝ ↦ s⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ (inv_pos.2 (ha.trans hs.1)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]

private lemma errorSpatialForm_Ioc_t_bound {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (v : Fin n) {C_sup : ℝ} (hC_sup : 0 < C_sup)
    (hsup : ∀ {eps s r t lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s → 0 < r → 0 < t →
      r ^ 2 + s ^ 2 = (t * lam) ^ 2 →
      15 * s ≤ r → r ≤ 64 * s →
      15 * s ≤ t * lam → t * lam ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        ENNReal.ofReal |errorSpatialForm V v lam t A| ≤
          ENNReal.ofReal (C_sup * eps ^ (-((varrhoSum k : ℕ) : ℝ)) * ((t * lam) ^ 2 / (r * s))) *
            ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
              ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
                ENNReal.ofReal (thetaTildeSpatial v w m s (betaTilde v w β) A *
                  ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
                ∂betaMeasure k)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {J : ℕ} (j : Fin J) {lam_j : ℝ}
    (hlam_lo : (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) < lam_j) (hlam_hi : lam_j ≤ (2 : ℝ) ^ (-(j.1 : ℤ)))
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A)
    {t : ℝ} (ht : t ∈ Set.Ioc eps 1) :
    ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v lam_j t A|) ≤
      ENNReal.ofReal (C_sup * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
        (ENNReal.ofReal t⁻¹ * ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
          ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t) ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
            spatialTildeSlice v w m A s) := by
  have ht_pos : 0 < t := heps0.trans ht.1
  have hlam0 : 0 < lam_j := lt_trans (by positivity) hlam_lo
  let a_j : ℝ := (2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t
  let b_j : ℝ := (2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t
  have ha_pos : 0 < a_j := by dsimp [a_j]; positivity
  have hb_eq : b_j = 2 * a_j := by
    dsimp [a_j, b_j]
    have hpow : (2 : ℝ) ^ (-(j.1 + 5 : ℤ)) = 2 * (2 : ℝ) ^ (-(j.1 + 6 : ℤ)) := by
      rw [show -(j.1 + 5 : ℤ) = 1 + (-(j.1 + 6 : ℤ)) by omega,
        zpow_add₀ two_ne_zero, zpow_one]
    rw [hpow]; ring
  have hab : a_j ≤ b_j := by rw [hb_eq]; linarith
  have hlog_eq : ENNReal.ofReal (Real.log 2) = ∫⁻ s in Set.Ioc a_j b_j, ENNReal.ofReal s⁻¹ := by
    rw [lintegral_inv_Ioc_eq_ofReal_log ha_pos hab, hb_eq, mul_div_cancel_right₀ _ ha_pos.ne']
  have hmul_lhs :
      ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v lam_j t A|) =
        ∫⁻ s in Set.Ioc a_j b_j,
          ENNReal.ofReal s⁻¹ * ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v lam_j t A|) := by
    rw [hlog_eq]
    exact (lintegral_mul_const _ (f := fun s : ℝ ↦ ENNReal.ofReal s⁻¹)
      (ENNReal.measurable_ofReal.comp measurable_inv)).symm
  rw [hmul_lhs]
  have hpt : ∀ s ∈ Set.Ioc a_j b_j,
      ENNReal.ofReal s⁻¹ * ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v lam_j t A|) ≤
        ENNReal.ofReal (C_sup * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
          (ENNReal.ofReal t⁻¹ * ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
            spatialTildeSlice v w m A s) := by
    intro s hs
    have hs_pos : 0 < s := ha_pos.trans hs.1
    have h64_lo : 64 * a_j = (2 : ℝ) ^ (-(j.1 : ℤ)) * t := by
      dsimp [a_j]
      have hpow : (2 : ℝ) ^ (-(j.1 : ℤ)) = 64 * (2 : ℝ) ^ (-(j.1 + 6 : ℤ)) := by
        rw [show -(j.1 : ℤ) = 6 + (-(j.1 + 6 : ℤ)) by omega, zpow_add₀ two_ne_zero]
        norm_num
      rw [hpow]; ring
    have h16_hi : 16 * b_j = (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) * t := by
      dsimp [b_j]
      have hpow : (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) = 16 * (2 : ℝ) ^ (-(j.1 + 5 : ℤ)) := by
        rw [show -(j.1 + 1 : ℤ) = 4 + (-(j.1 + 5 : ℤ)) by omega, zpow_add₀ two_ne_zero]
        norm_num
      rw [hpow]; ring
    have h16s_lt_tl : 16 * s < t * lam_j := by
      have h1 : 16 * s ≤ 16 * b_j := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
      have h2 : (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) * t < t * lam_j := by
        rw [mul_comm t]; exact mul_lt_mul_of_pos_right hlam_lo ht_pos
      linarith [h16_hi]
    have htl1 : 15 * s ≤ t * lam_j := by linarith
    have htl2 : t * lam_j ≤ 64 * s := by
      have h1 : t * lam_j ≤ (2 : ℝ) ^ (-(j.1 : ℤ)) * t := by
        rw [mul_comm t]; exact mul_le_mul_of_nonneg_right hlam_hi ht_pos.le
      linarith [hs.1, h64_lo]
    have hlam1 : lam_j ≤ 64 * eps⁻¹ * s := by
      have h1 : (2 : ℝ) ^ (-(j.1 : ℤ)) = 64 * t⁻¹ * a_j := by
        calc (2 : ℝ) ^ (-(j.1 : ℤ))
            = t⁻¹ * ((2 : ℝ) ^ (-(j.1 : ℤ)) * t) := by field_simp [ht_pos.ne']
          _ = t⁻¹ * (64 * a_j) := by rw [h64_lo]
          _ = 64 * t⁻¹ * a_j := by ring
      have h2 : t⁻¹ ≤ eps⁻¹ := inv_anti₀ heps0 ht.1.le
      calc lam_j ≤ (2 : ℝ) ^ (-(j.1 : ℤ)) := hlam_hi
        _ = 64 * t⁻¹ * a_j := h1
        _ ≤ 64 * eps⁻¹ * a_j := by gcongr
        _ ≤ 64 * eps⁻¹ * s := by gcongr; exact hs.1.le
    let r : ℝ := Real.sqrt ((t * lam_j) ^ 2 - s ^ 2)
    have hr_sq_ge : (15 * s) ^ 2 ≤ (t * lam_j) ^ 2 - s ^ 2 := by nlinarith
    have hr_pos : 0 < r := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hr_sq_ge)
    have hr_sq : r ^ 2 + s ^ 2 = (t * lam_j) ^ 2 := by
      have hnonneg : 0 ≤ (t * lam_j) ^ 2 - s ^ 2 := by linarith [sq_nonneg (15 * s)]
      rw [Real.sq_sqrt hnonneg]; ring
    have hr1 : 15 * s ≤ r := Real.le_sqrt_of_sq_le hr_sq_ge
    have hr2 : r ≤ 64 * s := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg s]⟩
    have hratio_le : (t * lam_j) ^ 2 / (r * s) ≤ 4096 / 15 := by
      rw [div_le_iff₀ (mul_pos hr_pos hs_pos)]
      have hnum : (t * lam_j) ^ 2 ≤ 4096 * s ^ 2 := by nlinarith
      have hden : 15 * s ^ 2 ≤ r * s := by nlinarith
      nlinarith
    have hbase := hsup heps0 heps1 hs_pos hr_pos ht_pos hr_sq hr1 hr2 htl1 htl2 hlam0 hlam1 hA hAm
    have hc_le : ENNReal.ofReal
        (C_sup * eps ^ (-((varrhoSum k : ℕ) : ℝ)) * ((t * lam_j) ^ 2 / (r * s))) ≤
        ENNReal.ofReal (C_sup * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      calc C_sup * eps ^ (-((varrhoSum k : ℕ) : ℝ)) * ((t * lam_j) ^ 2 / (r * s))
          ≤ C_sup * eps ^ (-((varrhoSum k : ℕ) : ℝ)) * (4096 / 15) :=
            mul_le_mul_of_nonneg_left hratio_le (mul_nonneg hC_sup.le (Real.rpow_nonneg heps0.le _))
        _ = C_sup * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ)) := by ring
    have hslice_eq : ∀ (w : Fin (k v)) (m : Fin (k v + 1)),
        ENNReal.ofReal s⁻¹ * ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
            ENNReal.ofReal (thetaTildeSpatial v w m s (betaTilde v w β) A *
              ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
            ∂betaMeasure k =
          spatialTildeSlice v w m A s := fun w m ↦ by
      rw [← lintegral_const_mul' (ENNReal.ofReal s⁻¹) _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_gt_one_betaMeasure k] with β hβ
      have hβ_pos : ∀ i u, 0 < β i u := fun i u ↦ zero_lt_one.trans (hβ i u)
      have hbt_pos := betaTilde_pos v w hβ_pos
      have hprod_nn : 0 ≤ ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ) :=
        Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun u _ ↦
          Real.rpow_nonneg (hβ_pos i u).le _
      rw [ENNReal.ofReal_mul (thetaTildeSpatial_nonneg v w m hs_pos hbt_pos A),
        ofReal_thetaTildeSpatial_eq_lintegral v w m hs_pos hbt_pos hAm, mul_assoc]
    have h_mul :
        ENNReal.ofReal s⁻¹ * ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v lam_j t A|) =
          ENNReal.ofReal t⁻¹ * ENNReal.ofReal s⁻¹ *
            ENNReal.ofReal |errorSpatialForm V v lam_j t A| := by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 ht_pos.le)]; ring
    rw [h_mul]
    calc ENNReal.ofReal t⁻¹ * ENNReal.ofReal s⁻¹ *
          ENNReal.ofReal |errorSpatialForm V v lam_j t A|
        ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal s⁻¹ *
            (ENNReal.ofReal (C_sup * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
              ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
                  ENNReal.ofReal (thetaTildeSpatial v w m s (betaTilde v w β) A *
                    ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
                  ∂betaMeasure k) := by
          gcongr; exact hbase.trans (by gcongr)
      _ = ENNReal.ofReal (C_sup * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
            (ENNReal.ofReal t⁻¹ * ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
              (ENNReal.ofReal s⁻¹ * ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
                ENNReal.ofReal (thetaTildeSpatial v w m s (betaTilde v w β) A *
                  ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
                ∂betaMeasure k)) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ = ENNReal.ofReal (C_sup * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
            (ENNReal.ofReal t⁻¹ * ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
              spatialTildeSlice v w m A s) := by
          simp_rw [hslice_eq]
  refine (setLIntegral_mono' measurableSet_Ioc hpt).trans_eq ?_
  have hm_sum_w : ∀ w : Fin (k v), Measurable (fun s : ℝ ↦
      ∑ m : Fin (k v + 1), spatialTildeSlice v w m A s) := fun w ↦
    Finset.measurable_sum _ fun m _ ↦ measurable_spatialTildeSlice v w m hAm
  have hm_all : Measurable (fun s : ℝ ↦
      ∑ w : Fin (k v), ∑ m : Fin (k v + 1), spatialTildeSlice v w m A s) :=
    Finset.measurable_sum _ fun w _ ↦ hm_sum_w w
  rw [lintegral_const_mul _ (hm_all.const_mul _), lintegral_const_mul _ hm_all,
    lintegral_finset_sum_meas Finset.univ (fun w _ ↦ hm_sum_w w)]
  congr 2
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact lintegral_finset_sum_meas Finset.univ (fun m _ ↦ measurable_spatialTildeSlice v w m hAm)

private lemma sum_lintegral_Ioc_spatialTildeSlice_le {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1)) (A : Set (TargetSpace k))
    {J : ℕ} {t : ℝ} (ht : 0 < t) :
    ∑ j : Fin J,
        ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t) ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
          spatialTildeSlice v w m A s ≤
      ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(J + 5 : ℤ)) * t) ((2 : ℝ) ^ (-5 : ℤ) * t),
        spatialTildeSlice v w m A s := by
  let I : Fin J → Set ℝ := fun j ↦
    Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t) ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin J)) I := by
    intro j₁ _ j₂ _ hne
    change Disjoint (I j₁) (I j₂)
    rw [Set.disjoint_left]
    intro s hs1 hs2
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hexp : -(j₂.1 + 5 : ℤ) ≤ -(j₁.1 + 6 : ℤ) := by omega
      have hbd : (2 : ℝ) ^ (-(j₂.1 + 5 : ℤ)) * t ≤ (2 : ℝ) ^ (-(j₁.1 + 6 : ℤ)) * t :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hexp) ht.le
      linarith [hs1.1, hs2.2]
    · have hexp : -(j₁.1 + 5 : ℤ) ≤ -(j₂.1 + 6 : ℤ) := by omega
      have hbd : (2 : ℝ) ^ (-(j₁.1 + 5 : ℤ)) * t ≤ (2 : ℝ) ^ (-(j₂.1 + 6 : ℤ)) * t :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hexp) ht.le
      linarith [hs2.1, hs1.2]
  have hm : ∀ j ∈ (Finset.univ : Finset (Fin J)), MeasurableSet (I j) :=
    fun _ _ ↦ measurableSet_Ioc
  rw [← lintegral_biUnion_finset hdisj hm]
  refine lintegral_mono_set ?_
  refine Set.iUnion₂_subset fun j _ ↦ Set.Ioc_subset_Ioc ?_ ?_
  · have hexp : -(J + 5 : ℤ) ≤ -(j.1 + 6 : ℤ) := by omega
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hexp) ht.le
  · have hexp : -(j.1 + 5 : ℤ) ≤ (-5 : ℤ) := by omega
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two hexp) ht.le

private lemma lintegral_Ioc_spatialTildeSlice_le {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 1 ≤ k i) {C_ind : ℝ}
    (h_ind : ∀ (l : Fin n → ℕ), (∀ i, 1 ≤ l i ∧ l i ≤ k i) →
      ∀ (α : (i : Fin n) → Fin (l i + 1) → ℝ), (∀ i r, 0 < α i r) →
      ∀ {a b : ℝ}, 0 < a → 2 * a ≤ b →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
      (∀ v : Fin n,
        |thetaForm l v a b α A| ≤ C_ind * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) ∧
      (∀ (v : Fin n) (w : Fin (l v)) (m : Fin (k v + 1))
        (φ : EuclideanSpace ℝ (Fin (k v + 1)) → ℝ), Integrable φ →
        |thetaTildeForm l v w m φ a b α A| ≤
          C_ind * (∫ y, |φ y|) * Real.log (b / a) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))))
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1))
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A)
    {J : ℕ} (hJ : 0 < J) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(J + 5 : ℤ)) * t) ((2 : ℝ) ^ (-5 : ℤ) * t),
        spatialTildeSlice v w m A s ≤
      ENNReal.ofReal (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) := by
  let a_t : ℝ := (2 : ℝ) ^ (-(J + 5 : ℤ)) * t
  let b_t : ℝ := (2 : ℝ) ^ (-5 : ℤ) * t
  have ha_pos : 0 < a_t := by dsimp [a_t]; positivity
  have hb_div_a : b_t / a_t = (2 : ℝ) ^ (J : ℤ) := by
    dsimp [a_t, b_t]
    rw [mul_div_mul_right _ _ ht.ne', ← zpow_sub₀ two_ne_zero]
    congr 1; omega
  have h2ab : 2 * a_t ≤ b_t := by
    rw [← le_div_iff₀ ha_pos, hb_div_a, zpow_natCast]
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ one_le_two hJ
  have hab : a_t ≤ b_t := by linarith
  let I_qp : ℝ → ((i : Fin n) → Fin (k i) → ℝ) → ENNReal := fun s β ↦
    ∫⁻ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
      ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
        |innerOscInt m (s * betaTilde v w β v w.succ) A qp.1 qp.2.2| *
        muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) qp.1 qp.2)
  have hm_Iqp : Measurable (Function.uncurry I_qp) := measurable_thetaTildeSpatial_joint v w m hAm
  have hm_joint : Measurable (Function.uncurry fun s (β : (i : Fin n) → Fin (k i) → ℝ) ↦
      ENNReal.ofReal s⁻¹ * I_qp s β *
        ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))) :=
    ((ENNReal.measurable_ofReal.comp measurable_fst.inv).mul hm_Iqp).mul
      ((ENNReal.measurable_ofReal.comp measurable_betaProd_inv_sq).comp measurable_snd)
  have : SigmaFinite (betaMeasure k) := sigmaFinite_betaMeasure k
  have h_eq_slice : (∫⁻ s in Set.Ioc a_t b_t, spatialTildeSlice v w m A s) =
      ∫⁻ s in Set.Ioc a_t b_t, (∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
        ENNReal.ofReal s⁻¹ * I_qp s β *
          ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
        ∂betaMeasure k) := rfl
  have hswap :
      (∫⁻ s in Set.Ioc a_t b_t, spatialTildeSlice v w m A s) =
        ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
          (∫⁻ s in Set.Ioc a_t b_t,
            ENNReal.ofReal s⁻¹ * I_qp s β *
              ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)))
          ∂betaMeasure k := by
    rw [h_eq_slice]
    exact lintegral_lintegral_swap (μ := volume.restrict (Set.Ioc a_t b_t))
      (ν := betaMeasure k) hm_joint.aemeasurable
  rw [hswap]
  have h_ae :
      (fun β : (i : Fin n) → Fin (k i) → ℝ ↦
        ∫⁻ s in Set.Ioc a_t b_t,
          ENNReal.ofReal s⁻¹ * I_qp s β *
            ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))) =ᵐ[betaMeasure k]
      fun β ↦ ENNReal.ofReal (thetaTildeForm k v w m (unitGaussian (k v + 1)) a_t b_t
          (betaTilde v w β) A) *
        ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) := by
    filter_upwards [ae_gt_one_betaMeasure k] with β hβ
    have hβ_pos : ∀ i u, 0 < β i u := fun i u ↦ zero_lt_one.trans (hβ i u)
    have hbt_pos := betaTilde_pos v w hβ_pos
    have hm_s : Measurable (fun s : ℝ ↦ ENNReal.ofReal s⁻¹ * I_qp s β) :=
      (ENNReal.measurable_ofReal.comp measurable_inv).mul
        (hm_Iqp.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_mul_const _ hm_s]
    congr 1
    have hs_ae : (fun s : ℝ ↦ ENNReal.ofReal s⁻¹ * I_qp s β) =ᵐ[volume.restrict (Set.Ioc a_t b_t)]
        fun s ↦ ENNReal.ofReal (s⁻¹ * thetaTildeSpatial v w m s (betaTilde v w β) A) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_pos : 0 < s := ha_pos.trans hs.1
      dsimp only [I_qp]
      rw [← ofReal_thetaTildeSpatial_eq_lintegral v w m hs_pos hbt_pos hAm,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hs_pos.le)]
    rw [lintegral_congr_ae hs_ae]
    let M : ℝ := ∫ y : EuclideanSpace ℝ (Fin (k v + 1)), |unitGaussianPartial (k v + 1) m y|
    have hm_real : Measurable (fun s : ℝ ↦ s⁻¹ * (I_qp s β).toReal) :=
      measurable_inv.mul
        (ENNReal.measurable_toReal.comp (hm_Iqp.comp (measurable_id.prodMk measurable_const)))
    have haesm_f : AEStronglyMeasurable
        (fun s : ℝ ↦ s⁻¹ * thetaTildeSpatial v w m s (betaTilde v w β) A)
        (volume.restrict (Set.Ioc a_t b_t)) := by
      refine hm_real.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_pos : 0 < s := ha_pos.trans hs.1
      dsimp only [I_qp]
      rw [← ofReal_thetaTildeSpatial_eq_lintegral v w m hs_pos hbt_pos hAm,
        ENNReal.toReal_ofReal (thetaTildeSpatial_nonneg v w m hs_pos hbt_pos A)]
    have hint_f : IntegrableOn (fun s : ℝ ↦ s⁻¹ * thetaTildeSpatial v w m s (betaTilde v w β) A)
        (Set.Ioc a_t b_t) volume := by
      refine (integrableOn_const (C := a_t⁻¹ * M) measure_Ioc_lt_top.ne).mono' haesm_f ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_pos : 0 < s := ha_pos.trans hs.1
      have hnn := thetaTildeSpatial_nonneg v w m hs_pos hbt_pos A
      have hbd := thetaTildeSpatial_le v w m hs_pos hbt_pos hAm
      have hinv : s⁻¹ ≤ a_t⁻¹ := inv_anti₀ ha_pos hs.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hs_pos.le) hnn)]
      exact mul_le_mul hinv hbd hnn (inv_nonneg.2 ha_pos.le)
    have hnn_f : 0 ≤ᵐ[volume.restrict (Set.Ioc a_t b_t)]
        fun s : ℝ ↦ s⁻¹ * thetaTildeSpatial v w m s (betaTilde v w β) A :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        mul_nonneg (inv_nonneg.2 (ha_pos.trans hs.1).le)
          (thetaTildeSpatial_nonneg v w m (ha_pos.trans hs.1) hbt_pos A)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f hnn_f,
      ← intervalIntegral.integral_of_le hab,
      ← thetaTildeForm_eq_integral_thetaTildeSpatial v w m a_t b_t (betaTilde v w β) A]
  have hlog_eq : Real.log (b_t / a_t) = (J : ℝ) * Real.log 2 := by
    rw [hb_div_a, zpow_natCast, Real.log_pow]
  have hpow_le : Real.log (b_t / a_t) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) ≤
      (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) := by
    have hγ_nn : 0 ≤ 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
      have hle1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      linarith
    have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    rw [hlog_eq, Real.mul_rpow (Nat.cast_nonneg J) hlog2_pos]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg J) _)
      (Real.rpow_le_one hlog2_pos hlog2_le1 hγ_nn)
  have h_le_ae :
      (fun β : (i : Fin n) → Fin (k i) → ℝ ↦
        ENNReal.ofReal (thetaTildeForm k v w m (unitGaussian (k v + 1)) a_t b_t
            (betaTilde v w β) A) *
          ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))) ≤ᵐ[betaMeasure k]
      fun β ↦ ENNReal.ofReal (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) *
        ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) := by
    filter_upwards [ae_gt_one_betaMeasure k] with β hβ
    have hβ_pos : ∀ i u, 0 < β i u := fun i u ↦ zero_lt_one.trans (hβ i u)
    have hbt_pos := betaTilde_pos v w hβ_pos
    have hbd := (h_ind k (fun i ↦ ⟨hk i, le_rfl⟩) (betaTilde v w β) hbt_pos ha_pos h2ab hA hAm).2
      v w m (unitGaussian (k v + 1)) (integrable_unitGaussian (k v + 1))
    have hnorm_g : ∫ y : EuclideanSpace ℝ (Fin (k v + 1)), |unitGaussian (k v + 1) y| = 1 := by
      simp_rw [abs_of_pos (unitGaussian_pos _), integral_unitGaussian]
    rw [hnorm_g, mul_one] at hbd
    have hC_nn : 0 ≤ C_ind := by
      have hlog_pos : 0 < Real.log (b_t / a_t) := by
        rw [hlog_eq]; exact mul_pos (Nat.cast_pos.2 hJ) (Real.log_pos one_lt_two)
      have hJ_pos : 0 < Real.log (b_t / a_t) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) :=
        Real.rpow_pos_of_pos hlog_pos _
      have h0 := (abs_nonneg _).trans hbd
      exact nonneg_of_mul_nonneg_left h0 hJ_pos
    have h_theta_le : thetaTildeForm k v w m (unitGaussian (k v + 1)) a_t b_t
        (betaTilde v w β) A ≤ C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) :=
      (le_abs_self _).trans (hbd.trans (mul_le_mul_of_nonneg_left hpow_le hC_nn))
    gcongr
  calc ∫⁻ β, (∫⁻ s in Set.Ioc a_t b_t,
          ENNReal.ofReal s⁻¹ * I_qp s β *
            ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))) ∂betaMeasure k
      = ∫⁻ β, ENNReal.ofReal (thetaTildeForm k v w m (unitGaussian (k v + 1)) a_t b_t
            (betaTilde v w β) A) *
          ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) ∂betaMeasure k :=
        lintegral_congr_ae h_ae
    _ ≤ ∫⁻ β, ENNReal.ofReal (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) *
          ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) ∂betaMeasure k :=
        lintegral_mono_ae h_le_ae
    _ = ENNReal.ofReal (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) *
          ∫⁻ β, ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
            ∂betaMeasure k :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp measurable_betaProd_inv_sq)
    _ = ENNReal.ofReal (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) := by
        rw [lintegral_betaMeasure_inv_sq k, mul_one]

/-- **Multiscale error-part estimate (`\label{errlemma}`, `\eqref{lemma2}`).**
For `0 < n`, `1 ≤ k i`, and linearly independent `V i`, there exists `C > 0` such that for all
`eps ∈ (0, 1]`, `0 < J`, `lam j ∈ (2 ^ (-(j + 1)), 2 ^ (-j)]`, and measurable
`A ⊆ unitCubeProd k`,
`∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A| ≤`
`C * J ^ (1 - 2 ^ (-n)) * eps ^ (-1 - varrhoSum k)`. -/
theorem error_lemma {n : ℕ} (hn : 0 < n) {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (hv : ∀ i, LinearIndependent ℝ (V i)) :
    ∃ C > 0, ∀ {eps : ℝ}, 0 < eps → eps ≤ 1 →
      ∀ {J : ℕ}, 0 < J →
      ∀ (lam : Fin J → ℝ),
        (∀ j : Fin J, (2 : ℝ) ^ (-(j.1 + 1 : ℤ)) < lam j ∧ lam j ≤ (2 : ℝ) ^ (-(j.1 : ℤ))) →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        ∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A| ≤
          C * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ)) := by
  choose C_sup hC_sup_pos hsup using fun v : Fin n ↦
    errorSpatialForm_superposition_le hk V hv v
  obtain ⟨C_ind, hC_ind_pos, h_ind⟩ := inductive_cancellation_bound hn k
  let C_v : Fin n → ℝ := fun v ↦
    (2 * Real.pi)⁻¹ * (Real.log 2)⁻¹ * (C_sup v * (4096 / 15)) *
      ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) * C_ind)
  have hC_v_pos : ∀ v : Fin n, 0 < C_v v := fun v ↦ by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hkv : (0 : ℝ) < k v := Nat.cast_pos.2 (hk v)
    have hCv := hC_sup_pos v
    dsimp [C_v]; positivity
  let C : ℝ := ∑ v : Fin n, C_v v
  have hC_pos : 0 < C :=
    Finset.sum_pos (fun v _ ↦ hC_v_pos v) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨C, hC_pos, fun {eps} heps0 heps1 {J} hJ lam hlam {A} hA hAm ↦ ?_⟩
  rcases eq_or_lt_of_le heps1 with rfl | heps_lt
  · simp only [sub_self, abs_zero, Finset.sum_const_zero]
    positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hv_bound : ∀ v : Fin n,
      ∑ j : Fin J, |errorIntegralForm V v (lam j) eps 1 A| ≤
        (Real.log 2)⁻¹ * (C_sup v * (4096 / 15)) *
          ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) * C_ind) *
          (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ)) := by
    intro v
    have hj_step : ∀ j : Fin J,
        ENNReal.ofReal (Real.log 2) * ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A| ≤
          ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
            ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ *
              ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t) ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
                  spatialTildeSlice v w m A s := by
      intro j
      have hlam_pos : 0 < lam j := lt_trans (by positivity) (hlam j).1
      have h_int_eq : ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A| ≤
          ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v (lam j) t A|) := by
        rw [errorIntegralForm_eq_integral_errorSpatialForm, intervalIntegral.integral_of_le heps1]
        have h1 : ENNReal.ofReal |∫ t in Set.Ioc eps 1, t⁻¹ * errorSpatialForm V v (lam j) t A| ≤
            ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal |t⁻¹ * errorSpatialForm V v (lam j) t A| := by
          simp_rw [← Real.eNorm_eq_ofReal_abs]
          exact eNorm_integral_le_lintegral_eNorm _
        refine h1.trans_eq (lintegral_congr_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [abs_mul, abs_of_pos (inv_pos.2 (heps0.trans ht.1))]
      have h_mul : ENNReal.ofReal (Real.log 2) *
            ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A| ≤
          ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal (Real.log 2) *
            ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v (lam j) t A|) := by
        calc _ ≤ ENNReal.ofReal (Real.log 2) *
              ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v (lam j) t A|) :=
              mul_le_mul_right h_int_eq _
          _ = _ := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      have h_t_le :
          (∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal (Real.log 2) *
              ENNReal.ofReal (t⁻¹ * |errorSpatialForm V v (lam j) t A|)) ≤
            ∫⁻ t in Set.Ioc eps 1,
              ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
                (ENNReal.ofReal t⁻¹ * ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                  ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t)
                      ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
                    spatialTildeSlice v w m A s) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        exact errorSpatialForm_Ioc_t_bound V v (hC_sup_pos v) (hsup v) heps0 heps1 j
          (hlam j).1 (hlam j).2 hA hAm ht
      have hm_rhs : Measurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ *
          ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
            ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t) ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
              spatialTildeSlice v w m A s) := by
        simp_rw [Finset.mul_sum]
        refine Finset.measurable_sum _ fun w _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
        exact measurable_inv_mul_lintegral_Ioc (measurable_const.mul measurable_id)
          (measurable_const.mul measurable_id) (measurable_spatialTildeSlice v w m hAm)
      refine (h_mul.trans h_t_le).trans_eq ?_
      exact lintegral_const_mul _ hm_rhs
    have hm_j : ∀ j : Fin J, Measurable (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ *
        ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
          ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t) ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
            spatialTildeSlice v w m A s) := fun j ↦ by
      simp_rw [Finset.mul_sum]
      exact Finset.measurable_sum _ fun w _ ↦ Finset.measurable_sum _ fun m _ ↦
        measurable_inv_mul_lintegral_Ioc (measurable_const.mul measurable_id)
          (measurable_const.mul measurable_id) (measurable_spatialTildeSlice v w m hAm)
    have hsum_enn :
        ENNReal.ofReal (Real.log 2) *
            ∑ j : Fin J, ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A| ≤
          ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
            ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ *
              ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(J + 5 : ℤ)) * t) ((2 : ℝ) ^ (-5 : ℤ) * t),
                  spatialTildeSlice v w m A s := by
      calc ENNReal.ofReal (Real.log 2) *
            ∑ j : Fin J, ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A|
          = ∑ j : Fin J, ENNReal.ofReal (Real.log 2) *
              ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A| := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin J,
              ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
                ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ *
                  ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                    ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t)
                        ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
                      spatialTildeSlice v w m A s := Finset.sum_le_sum fun j _ ↦ hj_step j
        _ = ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
              ∑ j : Fin J, ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ *
                ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                  ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t)
                      ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
                    spatialTildeSlice v w m A s := (Finset.mul_sum _ _ _).symm
        _ = ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
              ∫⁻ t in Set.Ioc eps 1, ∑ j : Fin J, ENNReal.ofReal t⁻¹ *
                ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                  ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t)
                      ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
                    spatialTildeSlice v w m A s := by
            rw [← lintegral_finset_sum_meas Finset.univ (fun j _ ↦ hm_j j)]
        _ ≤ ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
              ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ *
                ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                  ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(J + 5 : ℤ)) * t) ((2 : ℝ) ^ (-5 : ℤ) * t),
                    spatialTildeSlice v w m A s := by
            refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_) _
            have ht_pos : 0 < t := heps0.trans ht.1
            have hswap_sum :
                (∑ j : Fin J, ENNReal.ofReal t⁻¹ *
                  ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                    ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t)
                        ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
                      spatialTildeSlice v w m A s) =
                ENNReal.ofReal t⁻¹ * ∑ w : Fin (k v), ∑ m : Fin (k v + 1), ∑ j : Fin J,
                  ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(j.1 + 6 : ℤ)) * t)
                      ((2 : ℝ) ^ (-(j.1 + 5 : ℤ)) * t),
                    spatialTildeSlice v w m A s := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
            rw [hswap_sum]
            refine mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun m _ ↦ ?_) _
            exact sum_lintegral_Ioc_spatialTildeSlice_le v w m A ht_pos
    have h_inner_bd :
        (∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ *
            ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
              ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(J + 5 : ℤ)) * t) ((2 : ℝ) ^ (-5 : ℤ) * t),
                spatialTildeSlice v w m A s) ≤
          ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
            (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) *
            ENNReal.ofReal eps⁻¹ := by
      have h_t_pt : ∀ t ∈ Set.Ioc eps 1,
          ENNReal.ofReal t⁻¹ *
              ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
                ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(J + 5 : ℤ)) * t) ((2 : ℝ) ^ (-5 : ℤ) * t),
                  spatialTildeSlice v w m A s ≤
            ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
              (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) *
              ENNReal.ofReal t⁻¹ := by
        intro t ht
        have ht_pos : 0 < t := heps0.trans ht.1
        have hsum_le :
            (∑ w : Fin (k v), ∑ m : Fin (k v + 1),
              ∫⁻ s in Set.Ioc ((2 : ℝ) ^ (-(J + 5 : ℤ)) * t) ((2 : ℝ) ^ (-5 : ℤ) * t),
                spatialTildeSlice v w m A s) ≤
              ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
                (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) := by
          calc _ ≤ ∑ _w : Fin (k v), ∑ _m : Fin (k v + 1),
                  ENNReal.ofReal (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) :=
                Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun m _ ↦
                  lintegral_Ioc_spatialTildeSlice_le hk h_ind v w m hA hAm hJ ht_pos
            _ = ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
                  (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
                have hnn : 0 ≤ C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) :=
                  mul_nonneg hC_ind_pos.le (Real.rpow_nonneg (Nat.cast_nonneg J) _)
                rw [← ENNReal.ofReal_natCast (k v + 1), ← ENNReal.ofReal_natCast (k v),
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
                congr 1; ring
        rw [mul_comm (ENNReal.ofReal t⁻¹)]
        gcongr
      have h_int_inv : ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ ≤ ENNReal.ofReal eps⁻¹ := by
        rw [lintegral_inv_Ioc_eq_ofReal_log heps0 heps_lt.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.log (1 / eps) ≤ 1 / eps - 1 :=
          Real.log_le_sub_one_of_pos (one_div_pos.2 heps0)
        rw [one_div] at h1 ⊢
        linarith
      calc _ ≤ ∫⁻ t in Set.Ioc eps 1,
              ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
                (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) *
                ENNReal.ofReal t⁻¹ := setLIntegral_mono' measurableSet_Ioc h_t_pt
        _ = ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
              (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) *
              ∫⁻ t in Set.Ioc eps 1, ENNReal.ofReal t⁻¹ :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp measurable_inv)
        _ ≤ ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
              (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) * ENNReal.ofReal eps⁻¹ := by
            gcongr
    have hcomb :
        ENNReal.ofReal (Real.log 2) *
            ∑ j : Fin J, ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A| ≤
          ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
            (ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
              (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) * ENNReal.ofReal eps⁻¹) :=
      hsum_enn.trans (by gcongr)
    have hlhs_real : ENNReal.ofReal (Real.log 2) *
          ∑ j : Fin J, ENNReal.ofReal |errorIntegralForm V v (lam j) eps 1 A| =
        ENNReal.ofReal (Real.log 2 * ∑ j : Fin J, |errorIntegralForm V v (lam j) eps 1 A|) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
        ← ENNReal.ofReal_mul hlog2_pos.le]
    have hCv_pos : 0 < C_sup v := hC_sup_pos v
    have hrhs_real :
        ENNReal.ofReal (C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ))) *
            (ENNReal.ofReal ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
              (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))))) * ENNReal.ofReal eps⁻¹) =
          ENNReal.ofReal (C_sup v * (4096 / 15) *
            ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) * C_ind) *
            (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ))) := by
      have h1 : 0 ≤ C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg heps0.le _)
      have h2 : 0 ≤ (k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
          (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) :=
        mul_nonneg (by positivity)
          (mul_nonneg hC_ind_pos.le (Real.rpow_nonneg (Nat.cast_nonneg J) _))
      rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h1]
      congr 1
      have heps_pow : eps ^ (-((varrhoSum k : ℕ) : ℝ)) * eps⁻¹ =
          eps ^ (-1 - (varrhoSum k : ℝ)) := by
        rw [← Real.rpow_neg_one eps, ← Real.rpow_add heps0]
        congr 1; ring
      calc C_sup v * (4096 / 15) * eps ^ (-((varrhoSum k : ℕ) : ℝ)) *
            ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) *
              (C_ind * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ)))) * eps⁻¹)
          = C_sup v * (4096 / 15) * ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) * C_ind) *
              (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) *
              (eps ^ (-((varrhoSum k : ℕ) : ℝ)) * eps⁻¹) := by ring
        _ = _ := by rw [heps_pow]
    rw [hlhs_real, hrhs_real] at hcomb
    have hrhs_nn : 0 ≤ C_sup v * (4096 / 15) *
        ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) * C_ind) *
        (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg J) _))
        (Real.rpow_nonneg heps0.le _)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hcomb
    calc ∑ j : Fin J, |errorIntegralForm V v (lam j) eps 1 A|
        ≤ (Real.log 2)⁻¹ * (C_sup v * (4096 / 15) * ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) * C_ind) *
            (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ))) := by
          rwa [le_inv_mul_iff₀ hlog2_pos]
      _ = _ := by ring
  have hpi_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.2 Real.two_pi_pos.le
  calc ∑ j : Fin J, |countingFormSmooth V eps (lam j) A - countingFormSmooth V 1 (lam j) A|
      = ∑ j : Fin J, |countingFormSmooth V 1 (lam j) A - countingFormSmooth V eps (lam j) A| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
    _ = ∑ j : Fin J, (2 * Real.pi)⁻¹ * |∑ v : Fin n, errorIntegralForm V v (lam j) eps 1 A| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlam_pos : 0 < lam j := lt_trans (by positivity) (hlam j).1
        rw [countingFormSmooth_sub_eq_sum_errorIntegralForm V hlam_pos heps0 heps1 hA hAm,
          abs_mul, abs_of_pos (inv_pos.2 Real.two_pi_pos)]
    _ ≤ ∑ j : Fin J, (2 * Real.pi)⁻¹ * ∑ v : Fin n, |errorIntegralForm V v (lam j) eps 1 A| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpi_nn
    _ = (2 * Real.pi)⁻¹ * ∑ v : Fin n, ∑ j : Fin J, |errorIntegralForm V v (lam j) eps 1 A| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (2 * Real.pi)⁻¹ * ∑ v : Fin n,
          (Real.log 2)⁻¹ * (C_sup v * (4096 / 15)) *
            ((k v : ℝ) * ((k v + 1 : ℕ) : ℝ) * C_ind) *
            (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hv_bound v) hpi_nn
    _ = C * (J : ℝ) ^ (1 - (2 : ℝ) ^ (-(n : ℤ))) * eps ^ (-1 - (varrhoSum k : ℝ)) := by
        dsimp [C, C_v]
        simp_rw [Finset.sum_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        ring

end ErrorLemma

end Papers.arxiv_2206_10004

end
end
