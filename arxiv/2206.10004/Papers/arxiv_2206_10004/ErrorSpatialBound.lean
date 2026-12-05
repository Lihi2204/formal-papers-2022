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
public import Papers.arxiv_2206_10004.ErrorReduction

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2206_10004.ErrorSpatialOsc
import Papers.arxiv_2206_10004.ErrorSpatialSplit
import Papers.arxiv_2206_10004.ErrorSuperposition
import Papers.arxiv_2206_10004.MultilinearConfig
import Papers.arxiv_2206_10004.MultilinearConvolution
import Papers.arxiv_2206_10004.SimplexMeasure
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Spatial Superposition Bound for `errorSpatialForm`

This module combines the config-split decomposition (`errorSpatialForm_eq_sum_configSplit`), the
Laplacian-to-oscillatory inner integral identity (`inner_z_integral_eq_sum_osc`), and the Gaussian
superposition estimates (`simplexMeasure_perm_lastPartial_le_superposition` and
`simplexMeasureConvGaussian_le_superposition`) to bound `|errorSpatialForm V v lam t A|` by a
weighted `betaMeasure` integral of `thetaTildeSpatial`.

## Main declarations

- `errorSpatialForm_superposition_le`

## Source correspondence

Formalizes the reduction from `\eqref{Nform-2}` to `\eqref{form:tobound}` in Section 4 (lines
318–410) of `main.tex` (Polona Durcik and Mario Stipčić,
*Quantitative bounds for products of simplices in subsets of the unit cube*, arXiv:2206.10004v1),
proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

section SpatialBound

private lemma measurable_muWeight_betaTilde {n : ℕ} {k : Fin n → ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (v : Fin n) (w : Fin (k v)) (s : ℝ)
    {β_fn : Ω → (i : Fin n) → Fin (k i) → ℝ} (hβ : Measurable β_fn)
    {q_fn : Ω → EuclideanSpace ℝ (Fin (k v + 1))} (hq : Measurable q_fn)
    {r_fn : Ω → ConfigRest k k v w} (hr : Measurable r_fn) :
    Measurable (fun x : Ω ↦
      muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w (β_fn x))
        (q_fn x) (r_fn x)) := by
  have hbt : ∀ i r, Measurable (fun x ↦ betaTilde v w (β_fn x) i r) :=
    measurable_betaTilde_apply v w hβ
  have hrk : ∀ {d : ℕ} (t_fn : Ω → ℝ) (x_fn : Ω → EuclideanSpace ℝ (Fin d)),
      Measurable t_fn → Measurable x_fn →
      Measurable (fun x ↦ rescaledKernel d (t_fn x) (unitGaussian d) (x_fn x)) := by
    intro d t_fn x_fn ht hx
    simp only [rescaledKernel_apply]
    exact (ht.pow_const _).mul ((continuous_unitGaussian d).measurable.comp (ht.inv.smul hx))
  have hp_orig : Measurable (fun x ↦ (r_fn x).1.1) :=
    measurable_fst.comp (measurable_fst.comp hr)
  have hp_v : ∀ r' : {r' // r' ≠ w}, Measurable (fun x ↦ (r_fn x).1.2 r') := fun r' ↦
    (measurable_pi_apply r').comp (measurable_snd.comp (measurable_fst.comp hr))
  have hp_o : ∀ (i : {i // i ≠ v}) (r' : Fin (k i.1 + 1)),
      Measurable (fun x ↦ (r_fn x).2 i r') := fun i r' ↦
    (measurable_pi_apply r').comp ((measurable_pi_apply i).comp (measurable_snd.comp hr))
  have heq : (fun x : Ω ↦
        muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w (β_fn x))
          (q_fn x) (r_fn x)) = fun x ↦
      (rescaledKernel (k v + 1) (s * betaTilde v w (β_fn x) v 0) (unitGaussian (k v + 1))
          ((r_fn x).1.1 - q_fn x) *
        ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1)
          (s * betaTilde v w (β_fn x) v r'.1.succ) (unitGaussian (k v + 1))
          ((r_fn x).1.2 r' - (r_fn x).1.1)) *
      ∏ i : {i // i ≠ v}, ∏ r' : Fin (k i.1), rescaledKernel (k i.1 + 1)
        (s * betaTilde v w (β_fn x) i.1 r'.succ) (unitGaussian (k i.1 + 1))
        ((r_fn x).2 i r'.succ - (r_fn x).2 i 0) := by
    ext x
    simp only [muWeightDensity_apply, prodRescaledGaussian_apply]
  rw [heq]
  refine ((hrk _ _ (measurable_const.mul (hbt v 0)) (hp_orig.sub hq)).mul
    (Finset.measurable_prod _ fun r' _ ↦
      hrk _ _ (measurable_const.mul (hbt v r'.1.succ)) ((hp_v r').sub hp_orig))).mul ?_
  refine Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun r' _ ↦ ?_
  exact hrk _ _ (measurable_const.mul (hbt i.1 r'.succ)) ((hp_o i r'.succ).sub (hp_o i 0))

private lemma measurable_betaProd_inv_sq {n : ℕ} {k : Fin n → ℕ} :
    Measurable (fun β : (i : Fin n) → Fin (k i) → ℝ ↦
      ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) :=
  Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun u _ ↦
    ((measurable_pi_apply u).comp (measurable_pi_apply i)).pow_const (-2 : ℝ)

private lemma measurable_slice_betaTilde {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1)) (s : ℝ)
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) :
    Measurable (fun p : (ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1))) ×
        ((i : Fin n) → Fin (k i) → ℝ) ↦
      ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin p.1.1) *
        |innerOscInt m (s * betaTilde v w p.2 v w.succ) A p.1.2 p.1.1.2| *
        muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w p.2) p.1.2 p.1.1 *
        ∏ i : Fin n, ∏ u : Fin (k i), (p.2 i u) ^ (-2 : ℝ))) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hm1 : Measurable (fun p : (ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1))) ×
      ((i : Fin n) → Fin (k i) → ℝ) ↦
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin p.1.1)) :=
    (measurable_one.indicator (measurableSet_unitCubeProd k)).comp
      (measurable_restOrigin.comp (measurable_fst.comp measurable_fst))
  have hm2 : Measurable (fun p : (ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1))) ×
      ((i : Fin n) → Fin (k i) → ℝ) ↦
      |innerOscInt m (s * betaTilde v w p.2 v w.succ) A p.1.2 p.1.1.2|) := by
    have heq : (fun p : (ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1))) ×
          ((i : Fin n) → Fin (k i) → ℝ) ↦
          |innerOscInt m (s * betaTilde v w p.2 v w.succ) A p.1.2 p.1.1.2|) =
        fun p ↦ |innerOscInt m (s * 1) A p.1.2 p.1.1.2| := by
      ext p; rw [betaTilde_self_succ_self]
    rw [heq]
    exact continuous_abs.measurable.comp ((measurable_innerOscInt m (s * 1) hAm).comp
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have hm3 := measurable_muWeight_betaTilde v w s measurable_snd
    (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)
  have hm4 : Measurable (fun p : (ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1))) ×
      ((i : Fin n) → Fin (k i) → ℝ) ↦
      ∏ i : Fin n, ∏ u : Fin (k i), (p.2 i u) ^ (-2 : ℝ)) :=
    (measurable_betaProd_inv_sq (k := k)).comp measurable_snd
  exact ((hm1.mul hm2).mul hm3).mul hm4

private lemma superposition_prod_betaMeasure {n : ℕ} {k : Fin n → ℕ}
    (v : Fin n) (w : Fin (k v)) (m : Fin (k v + 1))
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    {Cv : ℝ} {Ci : Fin n → ℝ}
    (hsup_v : ∀ (w' : Fin (k v)) (m_coord : Fin (k v + 1)) {eps s r_pref r_last lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s →
      15 * s ≤ r_pref → r_pref ≤ 64 * s →
      15 * s ≤ r_last → r_last ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ y : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
        ENNReal.ofReal (∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            |rescaledKernel (k v + 1) r_last (unitGaussianPartial (k v + 1) m_coord)
                (y w' - p w')| *
              ∏ r ∈ Finset.univ.erase w',
                rescaledKernel (k v + 1) r_pref (unitGaussian (k v + 1)) (y r - p r)
            ∂simplexMeasure (V v) lam) ≤
          ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin (k v) → ℝ, ENNReal.ofReal (∏ r : Fin (k v),
              rescaledKernel (k v + 1) (β r * s) (unitGaussian (k v + 1)) (y r) *
                (β r) ^ (-2 : ℝ))
              ∂betaSliceMeasure (k v))
    (hsup_i : ∀ (i : Fin n) {eps s r lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s → 15 * s ≤ r → r ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ z : Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)),
        ENNReal.ofReal (simplexMeasureConvGaussian (V i) lam r z) ≤
          ENNReal.ofReal (Ci i * eps ^ (-((k i * (k i + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin (k i) → ℝ, ENNReal.ofReal (∏ r : Fin (k i),
              rescaledKernel (k i + 1) (β r * s) (unitGaussian (k i + 1)) (z r) *
                (β r) ^ (-2 : ℝ))
              ∂betaSliceMeasure (k i))
    {eps s r t lam : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hs : 0 < s)
    (hr1 : 15 * s ≤ r) (hr2 : r ≤ 64 * s) (htl1 : 15 * s ≤ t * lam) (htl2 : t * lam ≤ 64 * s)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 64 * eps⁻¹ * s)
    (qp_rest : ConfigRest k k v w) (q : EuclideanSpace ℝ (Fin (k v + 1))) :
    ENNReal.ofReal (∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
        |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m) ((q - qp_rest.1.1) - p w)| *
          ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
            (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
        ∂simplexMeasure (V v) lam) *
      ∏ i : {i // i ≠ v}, ENNReal.ofReal (simplexMeasureConvGaussian (V i.1) lam (t * lam)
        (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) ≤
    (ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
      ∏ i : {i // i ≠ v},
        ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ)))) *
      ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
        ENNReal.ofReal (muWeightDensity k v w (unitGaussian (k v + 1)) s
            (betaTilde v w β) q qp_rest *
          ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
        ∂betaMeasure k := by
  let yv : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)) := fun u ↦
    if hu : u = w then q - qp_rest.1.1 else qp_rest.1.2 ⟨u, hu⟩ - qp_rest.1.1
  have hv_eq : (∫ p, |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
        ((q - qp_rest.1.1) - p w)| *
      ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
        (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
      ∂simplexMeasure (V v) lam) =
      ∫ p, |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m) (yv w - p w)| *
        ∏ u ∈ Finset.univ.erase w, rescaledKernel (k v + 1) (t * lam)
          (unitGaussian (k v + 1)) (yv u - p u)
      ∂simplexMeasure (V v) lam := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    have hyw : yv w = q - qp_rest.1.1 := dite_eq_left rfl
    refine congrArg₂ (· * ·) (by rw [hyw]) ?_
    rw [prod_erase_eq_subtype w]
    refine Finset.prod_congr rfl fun r' _ ↦ ?_
    have hyr : yv r'.1 = qp_rest.1.2 r' - qp_rest.1.1 := dite_eq_right r'.2
    rw [hyr]
  rw [hv_eq]
  have h_v_sup := hsup_v w m heps0 heps1 hs htl1 htl2 hr1 hr2 hlam0 hlam1 yv
  have h_i_sup : ∀ i : {i // i ≠ v},
      ENNReal.ofReal (simplexMeasureConvGaussian (V i.1) lam (t * lam)
        (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) ≤
      ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ))) *
        ∫⁻ βi : Fin (k i.1) → ℝ, ENNReal.ofReal (∏ r' : Fin (k i.1),
          rescaledKernel (k i.1 + 1) (βi r' * s) (unitGaussian (k i.1 + 1))
            (qp_rest.2 i r'.succ - qp_rest.2 i 0) * (βi r') ^ (-2 : ℝ))
          ∂betaSliceMeasure (k i.1) := fun i ↦
    hsup_i i.1 heps0 heps1 hs htl1 htl2 hlam0 hlam1 _
  have hprod_sup := Finset.prod_le_prod (s := Finset.univ) fun (i : {i // i ≠ v}) _ ↦ h_i_sup i
  rw [Finset.prod_mul_distrib] at hprod_sup
  refine (mul_le_mul' h_v_sup hprod_sup).trans_eq ?_
  have : ∀ i : Fin n, SigmaFinite (betaSliceMeasure (k i)) :=
    fun i ↦ sigmaFinite_betaSliceMeasure (k i)
  let G : (i : Fin n) → (Fin (k i) → ℝ) → ENNReal := fun i βi ↦
    if hi : i = v then
      ENNReal.ofReal (∏ u : Fin (k v),
        rescaledKernel (k v + 1) (βi (hi ▸ u) * s) (unitGaussian (k v + 1)) (yv u) *
          (βi (hi ▸ u)) ^ (-2 : ℝ))
    else
      ENNReal.ofReal (∏ r' : Fin (k i),
        rescaledKernel (k i + 1) (βi r' * s) (unitGaussian (k i + 1))
          (qp_rest.2 ⟨i, hi⟩ r'.succ - qp_rest.2 ⟨i, hi⟩ 0) * (βi r') ^ (-2 : ℝ))
  have hm_G : ∀ i, Measurable (G i) := fun i ↦ by
    have hrk_slice : ∀ {d : ℕ} {t_fn : (Fin d → ℝ) → ℝ}
        (ht : Measurable t_fn) (y : EuclideanSpace ℝ (Fin (d + 1))),
        Measurable (fun βi : Fin d → ℝ ↦
          rescaledKernel (d + 1) (t_fn βi) (unitGaussian (d + 1)) y) := by
      intro d t_fn ht y
      simp only [rescaledKernel_apply]
      exact (ht.pow_const _).mul
        ((continuous_unitGaussian (d + 1)).measurable.comp (ht.inv.smul measurable_const))
    rcases eq_or_ne i v with rfl | hi
    · simp only [G]
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun u _ ↦ ?_)
      have hm_u : Measurable (fun βi : Fin (k i) → ℝ ↦ βi u) := measurable_pi_apply u
      exact (hrk_slice (hm_u.mul_const s) (yv u)).mul (hm_u.pow_const (-2 : ℝ))
    · simp_rw [G, dite_eq_right hi]
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun r' _ ↦ ?_)
      have hm_r : Measurable (fun βi : Fin (k i) → ℝ ↦ βi r') := measurable_pi_apply r'
      exact (hrk_slice (hm_r.mul_const s) _).mul (hm_r.pow_const (-2 : ℝ))
  have hprod_G :
      ((∫⁻ βv, ENNReal.ofReal (∏ u : Fin (k v),
          rescaledKernel (k v + 1) (βv u * s) (unitGaussian (k v + 1)) (yv u) *
            (βv u) ^ (-2 : ℝ)) ∂betaSliceMeasure (k v)) *
        ∏ i : {i // i ≠ v},
          ∫⁻ βi, ENNReal.ofReal (∏ r' : Fin (k i.1),
            rescaledKernel (k i.1 + 1) (βi r' * s) (unitGaussian (k i.1 + 1))
              (qp_rest.2 i r'.succ - qp_rest.2 i 0) * (βi r') ^ (-2 : ℝ))
            ∂betaSliceMeasure (k i.1)) =
      ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ, ∏ i : Fin n, G i (β i) ∂betaMeasure k := by
    rw [betaMeasure_def, TauCeti.lintegral_fintype_prod_eq_prod _ hm_G,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∫⁻ βi, G i βi ∂betaSliceMeasure (k i))
        (Finset.mem_univ v),
      prod_erase_eq_subtype v]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine lintegral_congr_ae (ae_of_all _ fun βv ↦ ?_)
      dsimp only [G]; rw [dite_eq_left rfl]
    · refine Finset.prod_congr rfl fun i _ ↦ lintegral_congr_ae (ae_of_all _ fun βi ↦ ?_)
      dsimp only [G]; rw [dite_eq_right i.2]
  have h_ae_G : (fun β : (i : Fin n) → Fin (k i) → ℝ ↦ ∏ i : Fin n, G i (β i))
      =ᵐ[betaMeasure k]
      fun β ↦ ENNReal.ofReal (muWeightDensity k v w (unitGaussian (k v + 1)) s
          (betaTilde v w β) q qp_rest *
        ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) := by
    filter_upwards [ae_gt_one_betaMeasure k] with β hβ
    have hG_nn : ∀ i, 0 ≤ (if hi : i = v then
        ∏ u : Fin (k v),
          rescaledKernel (k v + 1) (β i (hi ▸ u) * s) (unitGaussian (k v + 1)) (yv u) *
            (β i (hi ▸ u)) ^ (-2 : ℝ)
      else
        ∏ r' : Fin (k i),
          rescaledKernel (k i + 1) (β i r' * s) (unitGaussian (k i + 1))
            (qp_rest.2 ⟨i, hi⟩ r'.succ - qp_rest.2 ⟨i, hi⟩ 0) *
            (β i r') ^ (-2 : ℝ)) := fun i ↦ by
      split_ifs with hi
      · exact Finset.prod_nonneg fun u _ ↦ mul_nonneg (rescaledKernel_nonneg
          (mul_pos (zero_lt_one.trans (hβ i _)) hs).le unitGaussian_nonneg _)
          (Real.rpow_nonneg (zero_lt_one.trans (hβ i _)).le _)
      · exact Finset.prod_nonneg fun r' _ ↦ mul_nonneg (rescaledKernel_nonneg
          (mul_pos (zero_lt_one.trans (hβ i _)) hs).le unitGaussian_nonneg _)
          (Real.rpow_nonneg (zero_lt_one.trans (hβ i _)).le _)
    have hG_eq : (∏ i : Fin n, G i (β i)) = ENNReal.ofReal (∏ i : Fin n,
        (if hi : i = v then
          ∏ u : Fin (k v),
            rescaledKernel (k v + 1) (β i (hi ▸ u) * s) (unitGaussian (k v + 1)) (yv u) *
              (β i (hi ▸ u)) ^ (-2 : ℝ)
        else
          ∏ r' : Fin (k i),
            rescaledKernel (k i + 1) (β i r' * s) (unitGaussian (k i + 1))
              (qp_rest.2 ⟨i, hi⟩ r'.succ - qp_rest.2 ⟨i, hi⟩ 0) *
              (β i r') ^ (-2 : ℝ))) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hG_nn i)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [G]; split_ifs <;> rfl
    rw [hG_eq]
    refine congrArg ENNReal.ofReal ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), dite_eq_left rfl,
      prod_erase_eq_subtype v]
    have h_oth_g : (∏ i : {i // i ≠ v}, ∏ r' : Fin (k i.1),
          rescaledKernel (k i.1 + 1) (β i.1 r' * s) (unitGaussian (k i.1 + 1))
            (qp_rest.2 i r'.succ - qp_rest.2 i 0) * (β i.1 r') ^ (-2 : ℝ)) =
        (∏ i : {i // i ≠ v}, ∏ r' : Fin (k i.1),
          rescaledKernel (k i.1 + 1) (s * betaTilde v w β i.1 r'.succ)
            (unitGaussian (k i.1 + 1)) (qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
        (∏ i : {i // i ≠ v}, ∏ r' : Fin (k i.1), (β i.1 r') ^ (-2 : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r' _ ↦ ?_) rfl
      rw [betaTilde_ne_succ v w β i.2, mul_comm s]
    have h_v_g : (∏ u : Fin (k v),
          rescaledKernel (k v + 1) (β v u * s) (unitGaussian (k v + 1)) (yv u) *
            (β v u) ^ (-2 : ℝ)) =
        (rescaledKernel (k v + 1) (s * betaTilde v w β v 0) (unitGaussian (k v + 1))
            (qp_rest.1.1 - q) *
          ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (s * betaTilde v w β v r'.1.succ)
            (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1)) *
        ∏ u : Fin (k v), (β v u) ^ (-2 : ℝ) := by
      rw [Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·) ?_ rfl
      rw [← Finset.mul_prod_erase Finset.univ
        (fun u ↦ rescaledKernel (k v + 1) (β v u * s) (unitGaussian (k v + 1)) (yv u))
        (Finset.mem_univ w), prod_erase_eq_subtype w]
      refine congrArg₂ (· * ·) ?_ ?_
      · dsimp only [yv]
        rw [dite_eq_left rfl, betaTilde_self_zero, mul_comm s]
        have hneg : qp_rest.1.1 - q = -(q - qp_rest.1.1) := by abel
        rw [hneg, rescaledKernel_apply, rescaledKernel_apply, smul_neg, unitGaussian_neg]
      · refine Finset.prod_congr rfl fun r' _ ↦ ?_
        dsimp only [yv]
        rw [dite_eq_right r'.2, betaTilde_self_succ_ne v w β r'.2, mul_comm s]
    trans ((∏ u : Fin (k v),
          rescaledKernel (k v + 1) (β v u * s) (unitGaussian (k v + 1)) (yv u) *
            (β v u) ^ (-2 : ℝ)) *
        ∏ i : {i // i ≠ v}, ∏ r' : Fin (k i.1),
          rescaledKernel (k i.1 + 1) (β i.1 r' * s) (unitGaussian (k i.1 + 1))
            (qp_rest.2 i r'.succ - qp_rest.2 i 0) * (β i.1 r') ^ (-2 : ℝ))
    · exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ dite_eq_right i.2)
    rw [h_v_g, h_oth_g, muWeightDensity_apply]
    simp_rw [prodRescaledGaussian_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
      (Finset.mem_univ v), prod_erase_eq_subtype v]
    ring
  rw [mul_mul_mul_comm, hprod_G, lintegral_congr_ae h_ae_G]

private lemma errorSpatialForm_pointwise_qp {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (v : Fin n) (w : Fin (k v))
    {Cv : ℝ} {Ci : Fin n → ℝ} (hCv : 0 < Cv) (hCi : ∀ i, 0 < Ci i)
    (hsup_v : ∀ (w' : Fin (k v)) (m_coord : Fin (k v + 1)) {eps s r_pref r_last lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s →
      15 * s ≤ r_pref → r_pref ≤ 64 * s →
      15 * s ≤ r_last → r_last ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ y : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
        ENNReal.ofReal (∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            |rescaledKernel (k v + 1) r_last (unitGaussianPartial (k v + 1) m_coord)
                (y w' - p w')| *
              ∏ r ∈ Finset.univ.erase w',
                rescaledKernel (k v + 1) r_pref (unitGaussian (k v + 1)) (y r - p r)
            ∂simplexMeasure (V v) lam) ≤
          ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin (k v) → ℝ, ENNReal.ofReal (∏ r : Fin (k v),
              rescaledKernel (k v + 1) (β r * s) (unitGaussian (k v + 1)) (y r) *
                (β r) ^ (-2 : ℝ))
              ∂betaSliceMeasure (k v))
    (hsup_i : ∀ (i : Fin n) {eps s r lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s → 15 * s ≤ r → r ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ z : Fin (k i) → EuclideanSpace ℝ (Fin (k i + 1)),
        ENNReal.ofReal (simplexMeasureConvGaussian (V i) lam r z) ≤
          ENNReal.ofReal (Ci i * eps ^ (-((k i * (k i + 2) : ℕ) : ℝ))) *
            ∫⁻ β : Fin (k i) → ℝ, ENNReal.ofReal (∏ r : Fin (k i),
              rescaledKernel (k i + 1) (β r * s) (unitGaussian (k i + 1)) (z r) *
                (β r) ^ (-2 : ℝ))
              ∂betaSliceMeasure (k i))
    {eps s r t lam : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hs : 0 < s) (hr : 0 < r)
    (ht : 0 < t) (hr_sq : r ^ 2 + s ^ 2 = (t * lam) ^ 2)
    (hr1 : 15 * s ≤ r) (hr2 : r ≤ 64 * s) (htl1 : 15 * s ≤ t * lam) (htl2 : t * lam ≤ 64 * s)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 64 * eps⁻¹ * s)
    {A : Set (TargetSpace k)} (hA : A ⊆ unitCubeProd k) (hAm : MeasurableSet A)
    (qp_rest : ConfigRest k k v w) :
    ENNReal.ofReal |(sliceInd A qp_rest.1.1 qp_rest.2 *
          ∏ r', sliceInd A (qp_rest.1.2 r') qp_rest.2) *
        (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
          (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
        ∫ z : EuclideanSpace ℝ (Fin (k v + 1)), sliceInd A z qp_rest.2 *
          ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                ((z - qp_rest.1.1) - p w) *
              ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam| ≤
      ENNReal.ofReal ((Cv * ∏ i ∈ Finset.univ.erase v, Ci i) *
          eps ^ (-((varrhoSum k : ℕ) : ℝ)) * ((t * lam) ^ 2 / (r * s))) *
        ∑ m : Fin (k v + 1), ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)),
          ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
            ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
              |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
              muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
              ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
          ∂betaMeasure k := by
  let C : ℝ := Cv * ∏ i ∈ Finset.univ.erase v, Ci i
  have htl : 0 < t * lam := mul_pos ht hlam0
  have hratio_nn : 0 ≤ (t * lam) ^ 2 / (r * s) := div_nonneg (sq_nonneg _) (mul_pos hr hs).le
  rw [inner_z_integral_eq_sum_osc V v w hlam0 ht hs hr hr_sq hAm qp_rest]
  have hind_le : sliceInd A qp_rest.1.1 qp_rest.2 *
      ∏ r' : {r' // r' ≠ w}, sliceInd A (qp_rest.1.2 r') qp_rest.2 ≤
      (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp_rest) := by
    have h1 : ∏ r' : {r' // r' ≠ w}, sliceInd A (qp_rest.1.2 r') qp_rest.2 ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ sliceInd_nonneg _ _ _) fun _ _ ↦ sliceInd_le_one _ _ _
    calc sliceInd A qp_rest.1.1 qp_rest.2 *
          ∏ r' : {r' // r' ≠ w}, sliceInd A (qp_rest.1.2 r') qp_rest.2
        ≤ sliceInd A qp_rest.1.1 qp_rest.2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (sliceInd_nonneg _ _ _)
      _ = sliceInd A qp_rest.1.1 qp_rest.2 := mul_one _
      _ ≤ (EuclideanSpace.unitCube (k v + 1)).indicator (fun _ ↦ (1 : ℝ)) qp_rest.1.1 *
            ∏ i : {i // i ≠ v}, (EuclideanSpace.unitCube (k i.1 + 1)).indicator (fun _ ↦ 1)
              (qp_rest.2 i 0) := sliceInd_le_cube hA qp_rest.1.1 qp_rest.2
      _ = (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp_rest) :=
          (indicator_restOrigin_eq_mul qp_rest).symm
  have hind_nn : 0 ≤ sliceInd A qp_rest.1.1 qp_rest.2 *
      ∏ r' : {r' // r' ≠ w}, sliceInd A (qp_rest.1.2 r') qp_rest.2 :=
    mul_nonneg (sliceInd_nonneg _ _ _) (Finset.prod_nonneg fun _ _ ↦ sliceInd_nonneg _ _ _)
  have hother_nn : 0 ≤ ∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
      (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0) :=
    Finset.prod_nonneg fun i _ ↦ simplexMeasureConvGaussian_nonneg (V i.1) lam htl.le _
  have h_abs_split :
      |(sliceInd A qp_rest.1.1 qp_rest.2 * ∏ r', sliceInd A (qp_rest.1.2 r') qp_rest.2) *
        (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
          (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
        (((t * lam) ^ 2 / (r * s)) * ∑ m : Fin (k v + 1),
          ∫ q : EuclideanSpace ℝ (Fin (k v + 1)), innerOscInt m s A q qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  ((q - qp_rest.1.1) - p w) *
                ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                  (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
              ∂simplexMeasure (V v) lam)| ≤
      ((t * lam) ^ 2 / (r * s)) *
        ∑ m : Fin (k v + 1),
          ((unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp_rest) *
            (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
              (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
            |∫ q : EuclideanSpace ℝ (Fin (k v + 1)), innerOscInt m s A q qp_rest.2 *
              ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
                rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                    ((q - qp_rest.1.1) - p w) *
                  ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                    (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
                ∂simplexMeasure (V v) lam|) := by
    rw [abs_mul (_ * _) _, abs_mul (sliceInd A qp_rest.1.1 qp_rest.2 * _) _,
      abs_mul ((t * lam) ^ 2 / (r * s)), abs_of_nonneg hind_nn, abs_of_nonneg hother_nn,
      abs_of_nonneg hratio_nn]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hind_le hother_nn)
      (mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs (fun m : Fin (k v + 1) ↦
          ∫ q : EuclideanSpace ℝ (Fin (k v + 1)), innerOscInt m s A q qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  ((q - qp_rest.1.1) - p w) *
                ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                  (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
              ∂simplexMeasure (V v) lam) Finset.univ) hratio_nn)
      (mul_nonneg hratio_nn (abs_nonneg _))
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hother_nn)).trans_eq ?_
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  refine (ENNReal.ofReal_le_ofReal h_abs_split).trans ?_
  rw [ENNReal.ofReal_mul hratio_nn,
    ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ mul_nonneg (mul_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hother_nn) (abs_nonneg _)),
    Finset.mul_sum]
  have hconst_prod :
      ENNReal.ofReal (C * eps ^ (-((varrhoSum k : ℕ) : ℝ)) * ((t * lam) ^ 2 / (r * s))) =
      ENNReal.ofReal ((t * lam) ^ 2 / (r * s)) *
        (ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
          ∏ i : {i // i ≠ v},
            ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ)))) := by
    have hexp_sum : (∑ i : Fin n, -((k i * (k i + 2) : ℕ) : ℝ)) =
        -((varrhoSum k : ℕ) : ℝ) := by
      rw [varrhoSum_def, Nat.cast_sum, Finset.sum_neg_distrib]
    have hprod_i : (∏ i : {i // i ≠ v},
          ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ)))) =
        ENNReal.ofReal (∏ i ∈ Finset.univ.erase v,
          Ci i * eps ^ (-((k i * (k i + 2) : ℕ) : ℝ))) := by
      rw [← prod_erase_eq_subtype v (fun i ↦
        ENNReal.ofReal (Ci i * eps ^ (-((k i * (k i + 2) : ℕ) : ℝ))))]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg (hCi i).le
        (Real.rpow_nonneg heps0.le _)).symm
    rw [hprod_i, ← ENNReal.ofReal_mul (mul_nonneg hCv.le (Real.rpow_nonneg heps0.le _)),
      ← ENNReal.ofReal_mul hratio_nn]
    congr 1
    have hrpow_prod :
        eps ^ (-((k v * (k v + 2) : ℕ) : ℝ)) *
          ∏ i ∈ Finset.univ.erase v, eps ^ (-((k i * (k i + 2) : ℕ) : ℝ)) =
        eps ^ (-((varrhoSum k : ℕ) : ℝ)) := by
      have h1 : ∏ i : Fin n, eps ^ (-((k i * (k i + 2) : ℕ) : ℝ)) =
          eps ^ (∑ i : Fin n, -((k i * (k i + 2) : ℕ) : ℝ)) := by
        clear * - heps0
        induction Finset.univ (α := Fin n) using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.rpow_add heps0]
      rw [Finset.mul_prod_erase Finset.univ
        (fun i ↦ eps ^ (-((k i * (k i + 2) : ℕ) : ℝ))) (Finset.mem_univ v), h1, hexp_sum]
    rw [Finset.prod_mul_distrib]
    calc C * eps ^ (-((varrhoSum k : ℕ) : ℝ)) * ((t * lam) ^ 2 / (r * s))
        = Cv * (∏ i ∈ Finset.univ.erase v, Ci i) *
            (eps ^ (-((k v * (k v + 2) : ℕ) : ℝ)) *
              ∏ i ∈ Finset.univ.erase v, eps ^ (-((k i * (k i + 2) : ℕ) : ℝ))) *
            ((t * lam) ^ 2 / (r * s)) := by rw [hrpow_prod]
      _ = (t * lam) ^ 2 / (r * s) *
            (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ)) *
              ((∏ i ∈ Finset.univ.erase v, Ci i) *
                ∏ i ∈ Finset.univ.erase v, eps ^ (-((k i * (k i + 2) : ℕ) : ℝ)))) := by ring
  rw [hconst_prod, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [mul_assoc (ENNReal.ofReal ((t * lam) ^ 2 / (r * s)))]
  refine mul_le_mul_right ?_ _
  rw [ENNReal.ofReal_mul
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hother_nn),
    ENNReal.ofReal_mul (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  have hq_enn : ENNReal.ofReal |∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
        innerOscInt m s A q qp_rest.2 *
          ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                ((q - qp_rest.1.1) - p w) *
              ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam| ≤
      ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)),
        ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
          ENNReal.ofReal (∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                ((q - qp_rest.1.1) - p w)| *
              ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam) := by
    have h1 : ENNReal.ofReal |∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
        innerOscInt m s A q qp_rest.2 *
          ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                ((q - qp_rest.1.1) - p w) *
              ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam| ≤
      ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)), ENNReal.ofReal |innerOscInt m s A q qp_rest.2 *
        ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
          rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w) *
            ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
              (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
          ∂simplexMeasure (V v) lam| := by
      simp_rw [← Real.eNorm_eq_ofReal_abs]
      exact eNorm_integral_le_lintegral_eNorm _
    refine h1.trans (lintegral_mono fun q ↦ ?_)
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun r' _ ↦
      rescaledKernel_nonneg htl.le unitGaussian_nonneg _)]
  have hprod_other_enn :
      ENNReal.ofReal (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
          (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) =
      ∏ i : {i // i ≠ v}, ENNReal.ofReal (simplexMeasureConvGaussian (V i.1) lam (t * lam)
          (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) :=
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      simplexMeasureConvGaussian_nonneg (V i.1) lam htl.le _
  have hm_pq : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) ×
      (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ↦
      |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
          ((qp.1 - qp_rest.1.1) - qp.2 w)| *
        ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
          (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - qp.2 r'.1)) := by
    have hm_a : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ↦
        |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            ((qp.1 - qp_rest.1.1) - qp.2 w)|) := by
      simp_rw [rescaledKernel_apply]
      exact continuous_abs.measurable.comp (measurable_const.mul
        ((continuous_unitGaussianPartial (k v + 1) m).measurable.comp
          (((measurable_fst.sub (measurable_const (a := qp_rest.1.1))).sub
            ((measurable_pi_apply w).comp measurable_snd)).const_smul r⁻¹)))
    have hm_b : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) ×
        (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ↦
        ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
          (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - qp.2 r'.1)) :=
      Finset.measurable_prod _ fun r' _ ↦ by
        simp_rw [rescaledKernel_apply]
        exact measurable_const.mul ((continuous_unitGaussian (k v + 1)).measurable.comp
          (((measurable_const (a := qp_rest.1.2 r' - qp_rest.1.1)).sub
            ((measurable_pi_apply r'.1).comp measurable_snd)).const_smul (t * lam)⁻¹))
    exact hm_a.mul hm_b
  have h_pull_q :
      ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest)) *
        (∏ i : {i // i ≠ v}, ENNReal.ofReal (simplexMeasureConvGaussian (V i.1) lam (t * lam)
          (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0))) *
        ∫⁻ q, ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
          ENNReal.ofReal (∫ p, |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w)| *
            ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
              (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam) ≤
      (ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
        ∏ i : {i // i ≠ v},
          ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ)))) *
      ∫⁻ q, ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
          |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
          ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
        ∂betaMeasure k := by
    have h_step1 :
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest)) *
          (∏ i : {i // i ≠ v}, ENNReal.ofReal (simplexMeasureConvGaussian (V i.1) lam (t * lam)
            (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0))) *
          ∫⁻ q, ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
            ENNReal.ofReal (∫ p, |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                ((q - qp_rest.1.1) - p w)| *
              ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
              ∂simplexMeasure (V v) lam) =
        ∫⁻ q, ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest)) *
          ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
          (ENNReal.ofReal (∫ p, |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w)| *
            ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
              (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam) *
            ∏ i : {i // i ≠ v}, ENNReal.ofReal (simplexMeasureConvGaussian (V i.1) lam (t * lam)
              (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0))) := by
      rw [← lintegral_const_mul]
      · refine lintegral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
      · exact ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
            ((measurable_innerOscInt m s hAm).comp (measurable_id.prodMk measurable_const)))).mul
            (ENNReal.measurable_ofReal.comp
              hm_pq.stronglyMeasurable.integral_prod_right'.measurable))
    have h_step2 :
        (∫⁻ q, ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest)) *
          ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
          (ENNReal.ofReal (∫ p, |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w)| *
            ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
              (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam) *
            ∏ i : {i // i ≠ v}, ENNReal.ofReal (simplexMeasureConvGaussian (V i.1) lam (t * lam)
              (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)))) ≤
        ∫⁻ q, ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest)) *
          ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
          ((ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
            ∏ i : {i // i ≠ v},
              ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ)))) *
            ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
              ENNReal.ofReal (muWeightDensity k v w (unitGaussian (k v + 1)) s
                  (betaTilde v w β) q qp_rest *
                ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
              ∂betaMeasure k) := by
      refine lintegral_mono fun q ↦ mul_le_mul_right ?_ _
      exact superposition_prod_betaMeasure v w m V hsup_v hsup_i heps0 heps1 hs hr1 hr2 htl1 htl2
        hlam0 hlam1 qp_rest q
    have h_step3 :
        (∫⁻ q, ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest)) *
          ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
          ((ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
            ∏ i : {i // i ≠ v},
              ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ)))) *
            ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
              ENNReal.ofReal (muWeightDensity k v w (unitGaussian (k v + 1)) s
                  (betaTilde v w β) q qp_rest *
                ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
              ∂betaMeasure k)) =
        (ENNReal.ofReal (Cv * eps ^ (-((k v * (k v + 2) : ℕ) : ℝ))) *
          ∏ i : {i // i ≠ v},
            ENNReal.ofReal (Ci i.1 * eps ^ (-((k i.1 * (k i.1 + 2) : ℕ) : ℝ)))) *
        ∫⁻ q, ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
          ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
          ∂betaMeasure k := by
      have : SigmaFinite (betaMeasure k) := sigmaFinite_betaMeasure k
      have hm_qβ : Measurable (fun qβ : EuclideanSpace ℝ (Fin (k v + 1)) ×
          ((i : Fin n) → Fin (k i) → ℝ) ↦
          ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w qβ.2 v w.succ) A qβ.1 qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w qβ.2)
              qβ.1 qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (qβ.2 i u) ^ (-2 : ℝ))) :=
        (measurable_slice_betaTilde v w m s hAm).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      rw [← lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_qβ)]
      refine lintegral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      have hm_β : Measurable (fun β : (i : Fin n) → Fin (k i) → ℝ ↦
          ENNReal.ofReal (muWeightDensity k v w (unitGaussian (k v + 1)) s
              (betaTilde v w β) q qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_muWeight_betaTilde v w s measurable_id measurable_const measurable_const).mul
            measurable_betaProd_inv_sq)
      have h_pull_β :
          ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest)) *
            ENNReal.ofReal |innerOscInt m s A q qp_rest.2| *
            ∫⁻ β, ENNReal.ofReal (muWeightDensity k v w (unitGaussian (k v + 1)) s
                (betaTilde v w β) q qp_rest *
              ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) ∂betaMeasure k =
          ∫⁻ β, ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) ∂betaMeasure k := by
        rw [mul_assoc, ← lintegral_const_mul _ hm_β, ← lintegral_const_mul _ (hm_β.const_mul _)]
        refine lintegral_congr_ae (ae_of_all _ fun β ↦ ?_)
        dsimp only
        rw [betaTilde_self_succ_self, mul_one,
          ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
        refine congrArg ENNReal.ofReal ?_; ring
      rw [← h_pull_β]; ring
    exact h_step1.symm ▸ (h_step2.trans_eq h_step3)
  rw [hprod_other_enn]
  exact (mul_le_mul_right hq_enn _).trans h_pull_q

/-- **Superposition bound reducing `|errorSpatialForm|` to a `betaMeasure` integral of
`thetaTildeSpatial`.** -/
theorem errorSpatialForm_superposition_le {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 1 ≤ k i)
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i)))
    (hv : ∀ i, LinearIndependent ℝ (V i)) (v : Fin n) :
    ∃ C > 0, ∀ {eps s r t lam : ℝ},
      0 < eps → eps ≤ 1 → 0 < s → 0 < r → 0 < t →
      r ^ 2 + s ^ 2 = (t * lam) ^ 2 →
      15 * s ≤ r → r ≤ 64 * s →
      15 * s ≤ t * lam → t * lam ≤ 64 * s →
      0 < lam → lam ≤ 64 * eps⁻¹ * s →
      ∀ {A : Set (TargetSpace k)}, A ⊆ unitCubeProd k → MeasurableSet A →
        ENNReal.ofReal |errorSpatialForm V v lam t A| ≤
          ENNReal.ofReal (C * eps ^ (-((varrhoSum k : ℕ) : ℝ)) * ((t * lam) ^ 2 / (r * s))) *
            ∑ w : Fin (k v), ∑ m : Fin (k v + 1),
              ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
                ENNReal.ofReal (thetaTildeSpatial v w m s (betaTilde v w β) A *
                  ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
                ∂betaMeasure k := by
  obtain ⟨Cv, hCv, hsup_v⟩ :=
    simplexMeasure_perm_lastPartial_le_superposition (hk v) (V v) (hv v)
  choose Ci hCi hsup_i using fun i : Fin n ↦
    simplexMeasureConvGaussian_le_superposition (V i)
  simp_rw [← betaSliceMeasure_def] at hsup_i
  let C : ℝ := Cv * ∏ i ∈ Finset.univ.erase v, Ci i
  have hC : 0 < C := mul_pos hCv (Finset.prod_pos fun i _ ↦ hCi i)
  refine ⟨C, hC, fun {eps s r t lam} heps0 heps1 hs hr ht hr_sq hr1 hr2 htl1 htl2 hlam0 hlam1
      {A} hA hAm ↦ ?_⟩
  rw [errorSpatialForm_eq_sum_configSplit V v hlam0 ht hA hAm]
  have hsum_abs : ENNReal.ofReal |∑ w : Fin (k v),
      ∫ qp_rest : ConfigRest k k v w,
        (sliceInd A qp_rest.1.1 qp_rest.2 * ∏ r', sliceInd A (qp_rest.1.2 r') qp_rest.2) *
          (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
            (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
          ∫ z : EuclideanSpace ℝ (Fin (k v + 1)), sliceInd A z qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                  ((z - qp_rest.1.1) - p w) *
                ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                  (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
              ∂simplexMeasure (V v) lam| ≤
      ∑ w : Fin (k v), ENNReal.ofReal |∫ qp_rest : ConfigRest k k v w,
        (sliceInd A qp_rest.1.1 qp_rest.2 * ∏ r', sliceInd A (qp_rest.1.2 r') qp_rest.2) *
          (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
            (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
          ∫ z : EuclideanSpace ℝ (Fin (k v + 1)), sliceInd A z qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                  ((z - qp_rest.1.1) - p w) *
                ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                  (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
              ∂simplexMeasure (V v) lam| :=
    (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)).le
  refine hsum_abs.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hpref_enn : ENNReal.ofReal |∫ qp_rest : ConfigRest k k v w,
        (sliceInd A qp_rest.1.1 qp_rest.2 * ∏ r', sliceInd A (qp_rest.1.2 r') qp_rest.2) *
          (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
            (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
          ∫ z : EuclideanSpace ℝ (Fin (k v + 1)), sliceInd A z qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                  ((z - qp_rest.1.1) - p w) *
                ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                  (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
              ∂simplexMeasure (V v) lam| ≤
      ∫⁻ qp_rest : ConfigRest k k v w, ENNReal.ofReal
        |(sliceInd A qp_rest.1.1 qp_rest.2 * ∏ r', sliceInd A (qp_rest.1.2 r') qp_rest.2) *
          (∏ i : {i // i ≠ v}, simplexMeasureConvGaussian (V i.1) lam (t * lam)
            (fun r' ↦ qp_rest.2 i r'.succ - qp_rest.2 i 0)) *
          ∫ z : EuclideanSpace ℝ (Fin (k v + 1)), sliceInd A z qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                  ((z - qp_rest.1.1) - p w) *
                ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam)
                  (unitGaussian (k v + 1)) (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
              ∂simplexMeasure (V v) lam| := by
    simp_rw [← Real.eNorm_eq_ofReal_abs]
    exact eNorm_integral_le_lintegral_eNorm _
  have hpoint_qp : ∀ qp_rest : ConfigRest k k v w, _ := fun qp_rest ↦
    errorSpatialForm_pointwise_qp V v w hCv hCi hsup_v hsup_i heps0 heps1 hs hr ht hr_sq hr1 hr2
      htl1 htl2 hlam0 hlam1 hA hAm qp_rest
  refine hpref_enn.trans ((lintegral_mono hpoint_qp).trans ?_)
  have : SigmaFinite (volume : Measure (ConfigRest k k v w)) := sigmaFinite_configRest k k v w
  have : SigmaFinite (betaMeasure k) := sigmaFinite_betaMeasure k
  have hm_all : ∀ m : Fin (k v + 1),
      Measurable (fun p : (ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1))) ×
          ((i : Fin n) → Fin (k i) → ℝ) ↦
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin p.1.1) *
          |innerOscInt m (s * betaTilde v w p.2 v w.succ) A p.1.2 p.1.1.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w p.2) p.1.2 p.1.1 *
          ∏ i : Fin n, ∏ u : Fin (k i), (p.2 i u) ^ (-2 : ℝ))) :=
    fun m ↦ measurable_slice_betaTilde v w m s hAm
  have hm_sum : ∀ m : Fin (k v + 1), Measurable (fun qp_rest : ConfigRest k k v w ↦
      ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)),
        ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
          ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
        ∂betaMeasure k) := fun m ↦
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' (hm_all m))
  have hsum_lint : (∫⁻ qp_rest : ConfigRest k k v w, ∑ m : Fin (k v + 1),
        ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)),
          ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
            ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
              |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
              muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
              ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
          ∂betaMeasure k) =
      ∑ m : Fin (k v + 1), ∫⁻ qp_rest : ConfigRest k k v w,
        ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)),
          ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
            ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
              |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
              muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
              ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
          ∂betaMeasure k := by
    let F_m : Fin (k v + 1) → ConfigRest k k v w → ENNReal := fun m qp_rest ↦
      ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)),
        ∫⁻ β : (i : Fin n) → Fin (k i) → ℝ,
          ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
        ∂betaMeasure k
    change (∫⁻ qp_rest, ∑ m ∈ Finset.univ, F_m m qp_rest) =
      ∑ m ∈ Finset.univ, ∫⁻ qp_rest, F_m m qp_rest
    induction Finset.univ (α := Fin (k v + 1)) using Finset.induction_on with
    | empty => simp
    | @insert m S hm ih =>
      simp only [Finset.sum_insert hm]
      rw [lintegral_add_left (hm_sum m), ih]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun m _ ↦ hm_sum m), hsum_lint]
  refine mul_le_mul_right (Finset.sum_le_sum fun m _ ↦ le_of_eq ?_) _
  have hm_3 := hm_all m
  have h_swap1 :
      (∫⁻ qp_rest, ∫⁻ q, ∫⁻ β, ENNReal.ofReal
          ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) ∂betaMeasure k) =
      ∫⁻ β, ∫⁻ qp_rest, ∫⁻ q, ENNReal.ofReal
          ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
            ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))
        ∂volume ∂volume ∂betaMeasure k := by
    rw [← lintegral_prod _ (Measurable.lintegral_prod_right' hm_3).aemeasurable,
      lintegral_lintegral_swap hm_3.aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun β ↦ ?_)
    exact lintegral_prod _ (hm_3.comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [h_swap1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_gt_one_betaMeasure k] with β hβ
  have hβ_pos : ∀ i u, 0 < β i u := fun i u ↦ zero_lt_one.trans (hβ i u)
  have hbt_pos := betaTilde_pos v w hβ_pos
  have h_base_nn : ∀ (qp_rest : ConfigRest k k v w) (q : EuclideanSpace ℝ (Fin (k v + 1))),
      0 ≤ (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp_rest) *
        |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
        muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest :=
    fun qp_rest q ↦ mul_nonneg
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (abs_nonneg _))
      (muWeightDensity_nonneg (fun _ ↦ unitGaussian_nonneg _) hs hbt_pos _ _)
  have hm_qp : Measurable (fun qp : ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1)) ↦
      ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.1) *
        |innerOscInt m (s * betaTilde v w β v w.succ) A qp.2 qp.1.2| *
        muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) qp.2 qp.1)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hm1 : Measurable (fun qp : ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1)) ↦
        (unitCubeProd k).indicator (fun _ ↦ (1 : ℝ)) (restOrigin qp.1)) :=
      (measurable_one.indicator (measurableSet_unitCubeProd k)).comp
        (measurable_restOrigin.comp measurable_fst)
    have hm2 : Measurable (fun qp : ConfigRest k k v w × EuclideanSpace ℝ (Fin (k v + 1)) ↦
        |innerOscInt m (s * betaTilde v w β v w.succ) A qp.2 qp.1.2|) :=
      continuous_abs.measurable.comp
        ((measurable_innerOscInt m (s * betaTilde v w β v w.succ) hAm).comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hm3 := measurable_muWeight_betaTilde v w s (measurable_const (a := β))
      measurable_snd measurable_fst
    exact (hm1.mul hm2).mul hm3
  have hsplit_qp : (fun qp_rest : ConfigRest k k v w ↦
      ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)), ENNReal.ofReal
        ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
          |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest *
          ∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ))) =
      fun qp_rest ↦
        (∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)), ENNReal.ofReal
          ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
            |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
            muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest)) *
        ENNReal.ofReal (∏ i : Fin n, ∏ u : Fin (k i), (β i u) ^ (-2 : ℝ)) := by
    ext qp_rest
    simp_rw [ENNReal.ofReal_mul (h_base_nn _ _)]
    exact lintegral_mul_const _ (hm_qp.comp (measurable_const.prodMk measurable_id))
  rw [hsplit_qp, lintegral_mul_const _ (Measurable.lintegral_prod_right' hm_qp)]
  have hm_qp' : Measurable (fun qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w ↦
      ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
        |innerOscInt m (s * betaTilde v w β v w.succ) A qp.1 qp.2.2| *
        muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) qp.1 qp.2)) :=
    hm_qp.comp (measurable_snd.prodMk measurable_fst)
  have h_swap_qp : (∫⁻ qp_rest : ConfigRest k k v w, ∫⁻ q : EuclideanSpace ℝ (Fin (k v + 1)),
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp_rest) *
          |innerOscInt m (s * betaTilde v w β v w.succ) A q qp_rest.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) q qp_rest)) =
      ∫⁻ qp : EuclideanSpace ℝ (Fin (k v + 1)) × ConfigRest k k v w,
        ENNReal.ofReal ((unitCubeProd k).indicator (fun _ ↦ 1) (restOrigin qp.2) *
          |innerOscInt m (s * betaTilde v w β v w.succ) A qp.1 qp.2.2| *
          muWeightDensity k v w (unitGaussian (k v + 1)) s (betaTilde v w β) qp.1 qp.2) := by
    rw [lintegral_lintegral_swap hm_qp.aemeasurable]
    exact (lintegral_prod _ hm_qp'.aemeasurable).symm
  rw [h_swap_qp, ← ofReal_thetaTildeSpatial_eq_lintegral v w m hs hbt_pos hAm,
    ← ENNReal.ofReal_mul (thetaTildeSpatial_nonneg v w m hs hbt_pos A)]

end SpatialBound

end Papers.arxiv_2206_10004

end
end
