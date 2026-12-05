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
public import Papers.arxiv_2206_10004.MultilinearConfig
public import Papers.arxiv_2206_10004.MultilinearConvolution
public import Papers.arxiv_2206_10004.SimplexMeasure

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Laplacian-to-Oscillatory Inner Integral Identity

This module establishes the Fubini interchange identity `inner_z_integral_eq_sum_osc`, converting
the `z`-integral against `unitGaussianLaplacian` in `errorSpatialForm` into a sum over coordinate
directions `m` of integrals of `innerOscInt` against `unitGaussianPartial`.

## Main declarations

- `prod_erase_eq_subtype`
- `inner_z_integral_eq_sum_osc`

## Source correspondence

Formalizes the Laplacian decomposition `\eqref{gkh}` inside the spatial inner integral of
`\eqref{gausstail}` in Section 4 (lines 336–363) of `main.tex`
(Polona Durcik and Mario Stipčić, *Quantitative bounds for products of simplices in subsets of
the unit cube*, arXiv:2206.10004v1).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

section SpatialOsc

/-- Reindexing a product over `Finset.univ.erase v` to `{i // i ≠ v}`. -/
lemma prod_erase_eq_subtype {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (v : ι) (f : ι → M) :
    ∏ i ∈ Finset.univ.erase v, f i = ∏ i : {i // i ≠ v}, f i.1 := by
  rw [← Finset.prod_coe_sort (Finset.univ.erase v)]
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun i ↦ by simp)) _ _ (fun _ ↦ rfl)

/-- Rewriting the spatial `z`-integral against `(Δ g)_{tλ}` as a sum over `m` of `q`-integrals
of `innerOscInt m s` paired with `(∂_m g)_r`. -/
lemma inner_z_integral_eq_sum_osc {n : ℕ} {k : Fin n → ℕ}
    (V : (i : Fin n) → Fin (k i) → EuclideanSpace ℝ (Fin (k i))) (v : Fin n) (w : Fin (k v))
    {lam t s r : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hs : 0 < s) (hr : 0 < r)
    (hr_sq : r ^ 2 + s ^ 2 = (t * lam) ^ 2)
    {A : Set (TargetSpace k)} (hAm : MeasurableSet A) (qp_rest : ConfigRest k k v w) :
    (∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
        sliceInd A z qp_rest.2 *
          ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                ((z - qp_rest.1.1) - p w) *
              ∏ r' : {r' // r' ≠ w},
                rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                  (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
            ∂simplexMeasure (V v) lam) =
      ((t * lam) ^ 2 / (r * s)) *
        ∑ m : Fin (k v + 1),
          ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
            innerOscInt m s A q qp_rest.2 *
              ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
                rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                    ((q - qp_rest.1.1) - p w) *
                  ∏ r' : {r' // r' ≠ w},
                    rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
                      (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
                ∂simplexMeasure (V v) lam := by
  have htl : 0 < t * lam := mul_pos ht hlam
  let pref : (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) → ℝ := fun p ↦
    ∏ r' : {r' // r' ≠ w}, rescaledKernel (k v + 1) (t * lam) (unitGaussian (k v + 1))
      (qp_rest.1.2 r' - qp_rest.1.1 - p r'.1)
  have hpref_cont : Continuous pref :=
    continuous_finsetProd _ fun r' _ ↦ (continuous_const.mul
      ((continuous_unitGaussian (k v + 1)).comp (continuous_const_smul (t * lam)⁻¹))).comp
      (continuous_const.sub (continuous_apply r'.1))
  let M_pref : ℝ := ∏ _r' : {r' // r' ≠ w}, (t * lam) ^ (-((k v + 1 : ℕ) : ℝ))
  have hpref_bd : ∀ p, |pref p| ≤ M_pref := fun p ↦ by
    have hnn : 0 ≤ pref p := Finset.prod_nonneg fun r' _ ↦
      rescaledKernel_nonneg htl.le unitGaussian_nonneg _
    rw [abs_of_nonneg hnn]
    exact Finset.prod_le_prod₀
      (fun r' _ ↦ rescaledKernel_nonneg htl.le unitGaussian_nonneg _)
      fun r' _ ↦ by
        rw [rescaledKernel_apply]
        exact mul_le_of_le_one_right (Real.rpow_pos_of_pos htl _).le (unitGaussian_le_one _)
  let T : Fin (k v + 1) → EuclideanSpace ℝ (Fin (k v + 1)) ×
      ((Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) × EuclideanSpace ℝ (Fin (k v + 1))) → ℝ :=
    fun m zpq ↦ sliceInd A zpq.1 qp_rest.2 *
      (rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
          ((zpq.2.2 - qp_rest.1.1) - zpq.2.1 w) * pref zpq.2.1 *
        rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (zpq.1 - zpq.2.2))
  have hmeas_slice : Measurable (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
      sliceInd A z qp_rest.2) :=
    (measurable_sliceInd hAm).comp (measurable_id.prodMk measurable_const)
  have hT_int : ∀ m : Fin (k v + 1),
      Integrable (T m) (volume.prod ((simplexMeasure (V v) lam).prod volume)) := by
    intro m
    have hcont_kern : Continuous (fun zpq : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ((Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) × EuclideanSpace ℝ (Fin (k v + 1))) ↦
        rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            ((zpq.2.2 - qp_rest.1.1) - zpq.2.1 w) * pref zpq.2.1 *
          rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (zpq.1 - zpq.2.2)) := by
      refine (((continuous_const.mul ((continuous_unitGaussianPartial (k v + 1) m).comp
        (continuous_const_smul r⁻¹))).comp (((continuous_snd.comp continuous_snd).sub
        continuous_const).sub ((continuous_apply w).comp
        (continuous_fst.comp continuous_snd)))).mul (hpref_cont.comp
        (continuous_fst.comp continuous_snd))).mul ?_
      exact (continuous_const.mul ((continuous_unitGaussianPartial (k v + 1) m).comp
        (continuous_const_smul s⁻¹))).comp (continuous_fst.sub (continuous_snd.comp continuous_snd))
    have hmeas_T : Measurable (T m) := (hmeas_slice.comp measurable_fst).mul hcont_kern.measurable
    refine ⟨hmeas_T.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    let B : EuclideanSpace ℝ (Fin (k v + 1)) ×
        ((Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) × EuclideanSpace ℝ (Fin (k v + 1))) →
        ENNReal := fun zpq ↦
      ENNReal.ofReal (M_pref *
        (|rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            (zpq.2.2 - (qp_rest.1.1 + zpq.2.1 w))| *
          |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m)
            (zpq.1 - zpq.2.2)|))
    have hle_B : ∀ zpq, ENNReal.ofReal |T m zpq| ≤ B zpq := fun zpq ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hslice_abs : |sliceInd A zpq.1 qp_rest.2| ≤ 1 := by
        have hnn : 0 ≤ sliceInd A zpq.1 qp_rest.2 := by
          simp only [sliceInd_def]
          exact Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        rw [abs_of_nonneg hnn]
        exact sliceInd_le_one A zpq.1 qp_rest.2
      have hsub : (zpq.2.2 - qp_rest.1.1) - zpq.2.1 w = zpq.2.2 - (qp_rest.1.1 + zpq.2.1 w) := by
        abel
      calc
        |T m zpq|
          = |sliceInd A zpq.1 qp_rest.2| *
              (|rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  (zpq.2.2 - (qp_rest.1.1 + zpq.2.1 w))| * |pref zpq.2.1| *
                |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m)
                  (zpq.1 - zpq.2.2)|) := by
            dsimp only [T]; rw [hsub, abs_mul, abs_mul, abs_mul]
        _ ≤ 1 * (|rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              (zpq.2.2 - (qp_rest.1.1 + zpq.2.1 w))| * M_pref *
            |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m)
              (zpq.1 - zpq.2.2)|) := by
            gcongr; exact hpref_bd zpq.2.1
        _ = M_pref * (|rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              (zpq.2.2 - (qp_rest.1.1 + zpq.2.1 w))| *
            |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m)
              (zpq.1 - zpq.2.2)|) := by ring
    have hm_B : Measurable B := by
      refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
      have h1 : Continuous (fun zpq : EuclideanSpace ℝ (Fin (k v + 1)) ×
          ((Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) × EuclideanSpace ℝ (Fin (k v + 1))) ↦
          |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              (zpq.2.2 - (qp_rest.1.1 + zpq.2.1 w))|) :=
        continuous_abs.comp ((continuous_const.mul
          ((continuous_unitGaussianPartial (k v + 1) m).comp (continuous_const_smul r⁻¹))).comp
          ((continuous_snd.comp continuous_snd).sub
            (continuous_const.add ((continuous_apply w).comp
              (continuous_fst.comp continuous_snd)))))
      have h2 : Continuous (fun zpq : EuclideanSpace ℝ (Fin (k v + 1)) ×
          ((Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) × EuclideanSpace ℝ (Fin (k v + 1))) ↦
          |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (zpq.1 - zpq.2.2)|) :=
        continuous_abs.comp ((continuous_const.mul
          ((continuous_unitGaussianPartial (k v + 1) m).comp (continuous_const_smul s⁻¹))).comp
          (continuous_fst.sub (continuous_snd.comp continuous_snd)))
      exact (h1.mul h2).measurable
    let Ms : ℝ := ∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
      |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) z|
    let Mr : ℝ := ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
      |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m) q|
    have hMs : ∫⁻ z, ENNReal.ofReal
        |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) z| = ENNReal.ofReal Ms :=
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_rescaledKernel s (integrable_unitGaussianPartial _ m)).norm
        (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    have hMr : ∫⁻ q, ENNReal.ofReal
        |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m) q| = ENNReal.ofReal Mr :=
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_rescaledKernel r (integrable_unitGaussianPartial _ m)).norm
        (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    have hB_swap : ∫⁻ zpq, B zpq ∂(volume.prod ((simplexMeasure (V v) lam).prod volume)) =
        ENNReal.ofReal (M_pref * (Mr * Ms)) := by
      rw [lintegral_prod_symm _ hm_B.aemeasurable]
      have hinner_z : ∀ pq : (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ×
          EuclideanSpace ℝ (Fin (k v + 1)),
          ∫⁻ z, B (z, pq) = ENNReal.ofReal (M_pref * Ms) * ENNReal.ofReal
            |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              (pq.2 - (qp_rest.1.1 + pq.1 w))| := fun pq ↦ by
        have hfac_z : (fun z ↦ B (z, pq)) = fun z ↦
            ENNReal.ofReal (M_pref * |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              (pq.2 - (qp_rest.1.1 + pq.1 w))|) *
            ENNReal.ofReal |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m)
              (z - pq.2)| := by
          ext z
          simp only [B]
          rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (by positivity) (abs_nonneg _))]
        have hcont_s : Continuous (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
            rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - pq.2)) := by
          simp_rw [rescaledKernel_apply]
          exact (continuous_const.mul ((continuous_unitGaussianPartial (k v + 1) m).comp
            (continuous_const_smul s⁻¹))).comp (continuous_id.sub continuous_const)
        have hmeas_s : Measurable (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
            ENNReal.ofReal |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m)
              (z - pq.2)|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.comp hcont_s).measurable
        rw [hfac_z, lintegral_const_mul _ hmeas_s,
          lintegral_sub_right_eq_self (μ := volume)
            (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
              ENNReal.ofReal |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) z|)
            pq.2,
          hMs, ← ENNReal.ofReal_mul (by positivity)]
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      simp_rw [hinner_z]
      have hcont_r : Continuous (fun pq : (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ×
          EuclideanSpace ℝ (Fin (k v + 1)) ↦
          rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            (pq.2 - (qp_rest.1.1 + pq.1 w))) := by
        simp_rw [rescaledKernel_apply]
        exact (continuous_const.mul ((continuous_unitGaussianPartial (k v + 1) m).comp
          (continuous_const_smul r⁻¹))).comp
          (continuous_snd.sub (continuous_const.add ((continuous_apply w).comp continuous_fst)))
      have hm_r : Measurable (fun pq : (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ×
          EuclideanSpace ℝ (Fin (k v + 1)) ↦ ENNReal.ofReal
            |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              (pq.2 - (qp_rest.1.1 + pq.1 w))|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.comp hcont_r).measurable
      rw [lintegral_const_mul _ hm_r, lintegral_prod _ hm_r.aemeasurable]
      have hinner_q : ∀ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
          ∫⁻ q, ENNReal.ofReal |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            (q - (qp_rest.1.1 + p w))| = ENNReal.ofReal Mr := fun p ↦ by
        rw [lintegral_sub_right_eq_self (μ := volume)
          (fun q : EuclideanSpace ℝ (Fin (k v + 1)) ↦
            ENNReal.ofReal |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m) q|)
          (qp_rest.1.1 + p w), hMr]
      simp_rw [hinner_q, lintegral_const, measure_univ, mul_one]
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _))]
      congr 1; ring
    exact (lintegral_mono hle_B).trans_lt (hB_swap ▸ ENNReal.ofReal_lt_top)
  have hT_swap : ∀ m : Fin (k v + 1),
      (∫ z : EuclideanSpace ℝ (Fin (k v + 1)),
          ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            ∫ q : EuclideanSpace ℝ (Fin (k v + 1)), T m (z, (p, q)) ∂volume
          ∂simplexMeasure (V v) lam) =
        ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
          innerOscInt m s A q qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  ((q - qp_rest.1.1) - p w) * pref p
              ∂simplexMeasure (V v) lam := by
    intro m
    have hm_int := hT_int m
    have h_ae_pq : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)))),
        Integrable (fun pq : (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ×
          EuclideanSpace ℝ (Fin (k v + 1)) ↦ T m (z, pq))
          ((simplexMeasure (V v) lam).prod volume) :=
      (integrable_prod_iff hm_int.aestronglyMeasurable).1 hm_int |>.1
    have h_lhs : (∫ z, ∫ p, ∫ q, T m (z, (p, q)) ∂volume ∂simplexMeasure (V v) lam) =
        ∫ zpq, T m zpq ∂(volume.prod ((simplexMeasure (V v) lam).prod volume)) := by
      rw [integral_prod _ hm_int]
      refine integral_congr_ae ?_
      filter_upwards [h_ae_pq] with z hz
      exact (integral_prod _ hz).symm
    have h_rhs : (∫ q, innerOscInt m s A q qp_rest.2 *
          ∫ p, rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w) * pref p ∂simplexMeasure (V v) lam) =
        ∫ zpq, T m zpq ∂(volume.prod ((simplexMeasure (V v) lam).prod volume)) := by
      rw [integral_prod_symm _ hm_int, integral_prod_symm _ hm_int.integral_prod_right]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [innerOscInt_def, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [T]; ring
    rw [h_lhs, h_rhs]
  have hstep_inner : ∀ (z : EuclideanSpace ℝ (Fin (k v + 1)))
      (p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))),
      rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
          ((z - qp_rest.1.1) - p w) * pref p =
        ((t * lam) ^ 2 / (r * s)) * ∑ m : Fin (k v + 1),
          ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
            rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                ((q - qp_rest.1.1) - p w) * pref p *
              rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q) := by
    intro z p
    rw [rescaledKernel_unitGaussianLaplacian_eq_sum_conv hr hs htl hr_sq ((z - qp_rest.1.1) - p w)]
    rw [mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← integral_mul_const]
    have hsub_int : (∫ q' : EuclideanSpace ℝ (Fin (k v + 1)),
        rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            ((z - qp_rest.1.1) - p w - q') *
          rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) q' * pref p) =
        ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
          rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w) * pref p *
            rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q) := by
      rw [← integral_sub_left_eq_self _ volume z]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      have harg : (z - qp_rest.1.1) - p w - (z - q) = (q - qp_rest.1.1) - p w := by abel
      rw [harg]
      ring
    exact hsub_int
  have hint_m_p : ∀ (z : EuclideanSpace ℝ (Fin (k v + 1))) (m : Fin (k v + 1)),
      Integrable (fun p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)) ↦
        ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
          rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w) * pref p *
            rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q))
        (simplexMeasure (V v) lam) := by
    intro z m
    have hq_cont : Continuous (fun pq : (Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1))) ×
        EuclideanSpace ℝ (Fin (k v + 1)) ↦
        rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            ((pq.2 - qp_rest.1.1) - pq.1 w) * pref pq.1 *
          rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - pq.2)) :=
      (((continuous_const.mul ((continuous_unitGaussianPartial (k v + 1) m).comp
        (continuous_const_smul r⁻¹))).comp ((continuous_snd.sub continuous_const).sub
        ((continuous_apply w).comp continuous_fst))).mul (hpref_cont.comp continuous_fst)).mul
        ((continuous_const.mul ((continuous_unitGaussianPartial (k v + 1) m).comp
          (continuous_const_smul s⁻¹))).comp (continuous_const.sub continuous_snd))
    have haesm : AEStronglyMeasurable (fun p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)) ↦
        ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
          rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w) * pref p *
            rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q))
        (simplexMeasure (V v) lam) :=
      AEStronglyMeasurable.integral_prod_right' (μ := simplexMeasure (V v) lam)
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin (k v + 1)))))
        hq_cont.measurable.aestronglyMeasurable
    let Bq : ℝ := ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
      |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m) q|
    let Bs : ℝ := s ^ (-((k v + 1 : ℕ) : ℝ)) * (⨆ y, |unitGaussianPartial (k v + 1) m y|)
    have h_bdd_s : BddAbove (Set.range fun y ↦ |unitGaussianPartial (k v + 1) m y|) := by
      have h1 : BddAbove (Set.range fun y ↦ ‖unitGaussianPartial (k v + 1) m y‖) := by
        obtain ⟨C, -, hC⟩ := exists_bound_abs_unitGaussianPartial_mul_rpow (k v + 1) m
        refine ⟨C, ?_⟩; rintro _ ⟨y, rfl⟩
        dsimp only
        rw [Real.norm_eq_abs]
        refine (hC y).trans ?_
        have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
        have hrp : (1 + ‖y‖) ^ (-(((k v + 1 : ℕ) : ℝ) + 1)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1y
            (by linarith [Nat.cast_nonneg (α := ℝ) (k v + 1)])
        exact mul_le_of_le_one_right (by
          have : 0 ≤ |unitGaussianPartial (k v + 1) m y| := abs_nonneg _
          nlinarith [hC y, Real.rpow_pos_of_pos (by linarith : 0 < 1 + ‖y‖)
            (-(((k v + 1 : ℕ) : ℝ) + 1))]) hrp
      simpa only [Real.norm_eq_abs] using h1
    refine Integrable.of_bound haesm (M_pref * (Bq * Bs)) (ae_of_all _ fun p ↦ ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_q : Integrable (fun q : EuclideanSpace ℝ (Fin (k v + 1)) ↦
        (M_pref * Bs) * |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
          ((q - qp_rest.1.1) - p w)|) := by
      have h0 : Integrable (fun q : EuclideanSpace ℝ (Fin (k v + 1)) ↦
          |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            (q - (qp_rest.1.1 + p w))|) := by
        simpa only [Real.norm_eq_abs] using
          (integrable_rescaledKernel r (integrable_unitGaussianPartial _ m)).norm.comp_sub_right
            (qp_rest.1.1 + p w)
      refine (h0.congr (ae_of_all _ fun q ↦ ?_)).const_mul (M_pref * Bs)
      rw [sub_sub]
    calc ∫ q, ‖rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            ((q - qp_rest.1.1) - p w) * pref p *
          rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q)‖
        ≤ ∫ q, (M_pref * Bs) * |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
            ((q - qp_rest.1.1) - p w)| := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_q
            (ae_of_all _ fun q ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hs_bd : |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q)| ≤
              Bs := by
            rw [rescaledKernel_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
            exact mul_le_mul_of_nonneg_left (le_ciSup h_bdd_s _)
              (Real.rpow_pos_of_pos hs _).le
          calc |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  ((q - qp_rest.1.1) - p w)| * |pref p| *
                |rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q)|
              ≤ |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  ((q - qp_rest.1.1) - p w)| * M_pref * Bs :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hpref_bd p) (abs_nonneg _)) hs_bd
                  (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))
            _ = (M_pref * Bs) * |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  ((q - qp_rest.1.1) - p w)| := by ring
      _ = M_pref * (Bq * Bs) := by
          rw [integral_const_mul]
          have heq : (∫ q, |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
              ((q - qp_rest.1.1) - p w)|) = Bq := by
            have : (fun q ↦ |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                ((q - qp_rest.1.1) - p w)|) =
                fun q ↦ |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                  (q - (qp_rest.1.1 + p w))| := by
              ext q; rw [sub_sub]
            rw [this, integral_sub_right_eq_self (μ := volume)
              (fun q : EuclideanSpace ℝ (Fin (k v + 1)) ↦
                |rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m) q|)
              (qp_rest.1.1 + p w)]
          rw [heq]; ring
  have hint_m_z : ∀ m : Fin (k v + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin (k v + 1)) ↦
        ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
          ∫ q : EuclideanSpace ℝ (Fin (k v + 1)), T m (z, (p, q)) ∂volume
        ∂simplexMeasure (V v) lam) volume := by
    intro m
    have hm_int := hT_int m
    refine hm_int.integral_prod_left.congr ?_
    filter_upwards [(integrable_prod_iff hm_int.aestronglyMeasurable).1 hm_int |>.1] with z hz
    exact integral_prod _ hz
  have hstep_z : ∀ z : EuclideanSpace ℝ (Fin (k v + 1)),
      sliceInd A z qp_rest.2 *
        (∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
          rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
              ((z - qp_rest.1.1) - p w) * pref p ∂simplexMeasure (V v) lam) =
      ((t * lam) ^ 2 / (r * s)) * ∑ m : Fin (k v + 1),
        ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
          ∫ q : EuclideanSpace ℝ (Fin (k v + 1)), T m (z, (p, q)) ∂volume
        ∂simplexMeasure (V v) lam := by
    intro z
    calc sliceInd A z qp_rest.2 *
          ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
            rescaledKernel (k v + 1) (t * lam) (unitGaussianLaplacian (k v + 1))
                ((z - qp_rest.1.1) - p w) * pref p ∂simplexMeasure (V v) lam
        = sliceInd A z qp_rest.2 *
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              ((t * lam) ^ 2 / (r * s)) * ∑ m : Fin (k v + 1),
                ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
                  rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                      ((q - qp_rest.1.1) - p w) * pref p *
                    rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q) ∂volume
              ∂simplexMeasure (V v) lam := by
            congr 1; exact integral_congr_ae (ae_of_all _ fun p ↦ hstep_inner z p)
      _ = sliceInd A z qp_rest.2 * (((t * lam) ^ 2 / (r * s)) * ∑ m : Fin (k v + 1),
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
                rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                    ((q - qp_rest.1.1) - p w) * pref p *
                  rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q) ∂volume
              ∂simplexMeasure (V v) lam) := by
            rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hint_m_p z m]
      _ = ((t * lam) ^ 2 / (r * s)) * ∑ m : Fin (k v + 1),
            sliceInd A z qp_rest.2 *
              ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
                ∫ q : EuclideanSpace ℝ (Fin (k v + 1)),
                  rescaledKernel (k v + 1) r (unitGaussianPartial (k v + 1) m)
                      ((q - qp_rest.1.1) - p w) * pref p *
                    rescaledKernel (k v + 1) s (unitGaussianPartial (k v + 1) m) (z - q) ∂volume
                ∂simplexMeasure (V v) lam := by
            rw [mul_left_comm, Finset.mul_sum]
      _ = ((t * lam) ^ 2 / (r * s)) * ∑ m : Fin (k v + 1),
            ∫ p : Fin (k v) → EuclideanSpace ℝ (Fin (k v + 1)),
              ∫ q : EuclideanSpace ℝ (Fin (k v + 1)), T m (z, (p, q)) ∂volume
            ∂simplexMeasure (V v) lam := by
            congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
            dsimp only
            rw [← integral_const_mul]
  rw [integral_congr_ae (ae_of_all _ hstep_z), integral_const_mul,
    integral_finsetSum _ fun m _ ↦ hint_m_z m]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ hT_swap m

end SpatialOsc

end Papers.arxiv_2206_10004

end
end
