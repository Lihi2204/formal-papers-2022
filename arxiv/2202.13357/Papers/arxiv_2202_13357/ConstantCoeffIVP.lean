module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13357.ConstantCoeffKernel

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Section 2.3 (Part II): Constant-Coefficient $C^1$ Differential Solution and Uniqueness

Formalizes the differential solution representation (`\eqref{w1}` and `\ref{rem:IVPconstsoln}`) for
the constant-coefficient multiterm fractional initial-value problem with $C^1[0, T]$ forcing:
`constCoeffIVPSoln_contDiff` and `constCoeffIVPSoln_unique`.

## Main declarations

- `Papers.«arxiv-2202.13357».constCoeffIVPSoln_contDiff`,
  `Papers.«arxiv-2202.13357».constCoeffIVPSoln_unique`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L361–380`):
  Eq. (2.7) and Remark 2.10 (`constCoeffIVPSoln_contDiff`,
  `constCoeffIVPSoln_unique`).
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section ConstantCoeffIVPSoln

private lemma integrableOn_prod_volterra_triangle {T α₀ : ℝ} (hα₀ : 0 < α₀) :
    IntegrableOn (fun p : ℝ × ℝ ↦ if p.2 < p.1 then (p.1 - p.2) ^ (α₀ - 1) else 0)
      (Ioo 0 T ×ˢ Ioo 0 T) (volume.prod volume) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 T); let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let H : ℝ × ℝ → ℝ := S.indicator fun p ↦ (p.1 - p.2) ^ (α₀ - 1)
  have hH_meas : AEStronglyMeasurable H (ν.prod ν) :=
    AEStronglyMeasurable.indicator ((measurable_fst.sub measurable_snd).pow_const
      _).aestronglyMeasurable (isOpen_lt continuous_snd continuous_fst).measurableSet
  have h_int : IntegrableOn H (Ioo 0 T ×ˢ Ioo 0 T) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hH_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hint : Integrable ((Ioo 0 r).indicator fun u : ℝ ↦ (r - u) ^ (α₀ - 1)) ν := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le)]
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp
          (by simpa [sub_self, sub_zero] using ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < α₀ - 1) (a := 0) (b := r)).comp_sub_left r).symm)
      refine hint.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      dsimp only [H, S]; by_cases hur : u < r
      · rw [indicator_of_mem (s := Ioo 0 r) ⟨hu.1, hur⟩,
          indicator_of_mem (s := S) (show (r, u) ∈ S from hur)]
      · rw [indicator_of_notMem (s := Ioo 0 r) (fun h ↦ hur h.2),
          indicator_of_notMem (s := S) (show (r, u) ∉ S from hur)]
    · refine (integrableOn_const (C := T ^ α₀ / α₀) measure_Ioo_lt_top.ne).mono'
        hH_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_norm : ∫ u, ‖H (r, u)‖ ∂ν = ∫ u in Ioo 0 r, (r - u) ^ (α₀ - 1) := by
        have h1 : (fun u ↦ ‖H (r, u)‖) =ᵐ[ν]
            (Ioo 0 r).indicator fun u : ℝ ↦ (r - u) ^ (α₀ - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          dsimp only [H, S]; by_cases hur : u < r
          · rw [indicator_of_mem (s := S) (show (r, u) ∈ S from hur),
              indicator_of_mem (s := Ioo 0 r) ⟨hu.1, hur⟩,
              Real.norm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hur).le _)]
          · rw [indicator_of_notMem (s := S) (show (r, u) ∉ S from hur),
              indicator_of_notMem (s := Ioo 0 r) (fun h ↦ hur h.2), norm_zero]
        rw [integral_congr_ae h1, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le)]
      rw [heq_norm, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α₀ - 1)) r, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, sub_zero, Real.zero_rpow hα₀.ne',
        sub_zero]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.1.le hr.2.le hα₀.le) hα₀.le
  exact h_int.congr_fun (fun p _ ↦ by by_cases hp : p.2 < p.1 <;> simp [H, S, hp])
    (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma integral_Ioo_Ioo_swap_of_integrableOn {t : ℝ} {F : ℝ → ℝ → ℝ}
    (hΦ : IntegrableOn ({p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦ F p.1 p.2)
      (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume)) :
    (∫ r in Ioo 0 t, ∫ u in Ioo 0 r, F r u) = ∫ u in Ioo 0 t, ∫ r in Ioo u t, F r u := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let Φ : ℝ × ℝ → ℝ := S.indicator fun p ↦ F p.1 p.2
  have hlhs : (∫ r in Ioo 0 t, ∫ u in Ioo 0 r, F r u) =
      ∫ r in Ioo 0 t, ∫ u in Ioo 0 t, Φ (r, u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hslice : (fun u ↦ Φ (r, u)) =ᵐ[volume.restrict (Ioo 0 t)]
        (Ioo 0 r).indicator fun u ↦ F r u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      dsimp only [Φ, S]; by_cases hur : u < r
      · rw [indicator_of_mem (s := S) (show (r, u) ∈ S from hur),
          indicator_of_mem (s := Ioo 0 r) ⟨hu.1, hur⟩]
      · rw [indicator_of_notMem (s := S) (show (r, u) ∉ S from hur),
          indicator_of_notMem (s := Ioo 0 r) (fun h ↦ hur h.2)]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hr.2.le)]
  have hrhs : (∫ u in Ioo 0 t, ∫ r in Ioo 0 t, Φ (r, u)) =
      ∫ u in Ioo 0 t, ∫ r in Ioo u t, F r u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hslice : (fun r ↦ Φ (r, u)) =ᵐ[volume.restrict (Ioo 0 t)]
        (Ioo u t).indicator fun r ↦ F r u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      dsimp only [Φ, S]; by_cases hur : u < r
      · rw [indicator_of_mem (s := S) (show (r, u) ∈ S from hur),
          indicator_of_mem (s := Ioo u t) ⟨hur, hr.2⟩]
      · rw [indicator_of_notMem (s := S) (show (r, u) ∉ S from hur),
          indicator_of_notMem (s := Ioo u t) (fun h ↦ hur h.1)]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)]
  rw [hlhs, ← setIntegral_prod Φ hΦ, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ Φ p.swap) hΦ.swap]
  exact hrhs

private lemma continuousOn_sum_fin {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : ContinuousOn (fun x ↦ f a x + ∑ i ∈ s, f i x) A :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1

private lemma contDiff_add_integral_projIcc {T : ℝ} (hT : 0 ≤ T) (c₀ : ℝ) (f : C(Icc 0 T, ℝ)) :
    ContDiff ℝ 1 (fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, f (Set.projIcc 0 T hT s)) ∧
      ∀ t, HasDerivAt (fun r ↦ c₀ + ∫ s in (0 : ℝ)..r, f (Set.projIcc 0 T hT s))
        (f (Set.projIcc 0 T hT t)) t := by
  have hf_cont : Continuous (fun s : ℝ ↦ f (Set.projIcc 0 T hT s)) :=
    f.continuous.comp continuous_projIcc
  have hd : ∀ t, HasDerivAt (fun r ↦ c₀ + ∫ s in (0 : ℝ)..r, f (Set.projIcc 0 T hT s))
      (f (Set.projIcc 0 T hT t)) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).const_add c₀
  exact ⟨contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hd t).differentiableAt, hf_cont.congr fun t ↦ (hd t).deriv.symm⟩, hd⟩

private lemma contDiffOn_Icc_eq_integral {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) {r : ℝ} (hr : r ∈ Icc 0 T) :
    f r - f 0 = ∫ u in (0 : ℝ)..r, derivWithin f (Icc 0 T) u := by
  have hd_cont : ContinuousOn (derivWithin f (Icc 0 T)) (Icc 0 T) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  symm; refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hf.continuousOn.mono (Icc_subset_Icc_right hr.2)) (fun u hu ↦ ?_)
    ((hd_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
  have hnhds : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 (hu.2.trans_le hr.2)
  rw [derivWithin_of_mem_nhds hnhds]
  exact (((hf u ⟨hu.1.le, hu.2.le.trans hr.2⟩).contDiffAt hnhds).differentiableAt
    one_ne_zero).hasDerivAt

private lemma rl_int_sum_fin {α a t : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable α a (f i) t) :
    RiemannLiouvilleIntegrable α a (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact riemannLiouvilleIntegrable_zero (E := ℝ) α a t
  | @insert b s hb ih =>
    have h1 := (hf b (Finset.mem_insert_self b s)).add
      (ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))
    simpa [Finset.sum_insert hb] using h1

private lemma rl_sum_fin {α a t : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, RiemannLiouvilleIntegrable α a (f i) t) :
    riemannLiouvilleIntegral α a (fun x ↦ ∑ i ∈ s, f i x) t =
      ∑ i ∈ s, riemannLiouvilleIntegral α a (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact riemannLiouvilleIntegral_zero (E := ℝ) α a t
  | @insert b s hb ih =>
    have hsum := rl_int_sum_fin s fun d hd ↦ hf d (Finset.mem_insert_of_mem hd)
    have h1 := riemannLiouvilleIntegral_add (hf b (Finset.mem_insert_self b s)) hsum
    simp only [Finset.sum_insert hb]
    rw [show (fun x ↦ f b x + ∑ i ∈ s, f i x) = f b + fun x ↦ ∑ i ∈ s, f i x from rfl,
      h1, ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd)]

private lemma rl_one_minus_alpha_identity {n : ℕ} {T : ℝ} {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1) (hq0 : q 0 = 1)
    (lam : ℝ) {g g' W Z : ℝ → ℝ}
    (hg'_cont : ContinuousOn g' (Icc 0 T))
    (hg_ftc : ∀ r ∈ Icc 0 T, g r - g 0 = ∫ u in Ioo 0 r, g' u)
    (hW_vol : ContinuousOn W (Icc 0 T) ∧ W 0 = 0 ∧ ∀ t ∈ Icc 0 T,
      W t + ∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (α 0 - α i.succ) 0 W t +
        lam * riemannLiouvilleIntegral (α 0) 0 W t = riemannLiouvilleIntegral (α 0) 0 g' t)
    (hZ_eq_intW : ∀ t ∈ Icc 0 T, Z t = ∫ r in Ioo 0 t, W r)
    (hZ_i : ∀ t ∈ Ioc 0 T, ∀ i : Fin (n + 1), timeFracDeriv (α i) Z t =
      if α i = 1 then W t else riemannLiouvilleIntegral (1 - α i) 0 W t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    multitermCaputoDeriv α (fun i _ ↦ q i) Z t + lam * Z t = g t - g 0 := by
  have hvol_t := hW_vol.2.2 t (Ioc_subset_Icc_self ht)
  by_cases hα0_one : α 0 = 1
  · rw [multitermCaputoDeriv_apply, Fin.sum_univ_succ]; simp_rw [hZ_i t ht]
    simp only [hα0_one, ↓reduceIte, hq0, smul_eq_mul, one_mul,
      hZ_eq_intW t (Ioc_subset_Icc_self ht)]
    have hsum_eq : (∑ i : Fin n, q i.succ * (if α i.succ = 1 then W t
          else riemannLiouvilleIntegral (1 - α i.succ) 0 W t)) =
        ∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (1 - α i.succ) 0 W t :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [(hα0_one ▸ hα_anti (Fin.succ_pos i)).ne, ite_false]
    rw [hα0_one, riemannLiouvilleIntegral_one, riemannLiouvilleIntegral_one] at hvol_t
    rw [hsum_eq, hg_ftc t (Ioc_subset_Icc_self ht)]; exact hvol_t
  · have hα0_lt : α 0 < 1 := lt_of_le_of_ne hα_le hα0_one
    have h1α0 : 0 < 1 - α 0 := sub_pos.mpr hα0_lt
    have hW_sub : ContinuousOn W (Icc 0 t) := hW_vol.1.mono (Icc_subset_Icc_right ht.2)
    have hW_int : RiemannLiouvilleIntegrable (1 - α 0) 0 W t :=
      ContinuousOn.riemannLiouvilleIntegrable h1α0 hW_sub
    have hs_ind : ∀ i ∈ (Finset.univ : Finset (Fin n)), RiemannLiouvilleIntegrable (1 - α 0) 0
        (fun r ↦ q i.succ * riemannLiouvilleIntegral (α 0 - α i.succ) 0 W r) t := fun i _ ↦
      ContinuousOn.riemannLiouvilleIntegrable h1α0 (continuousOn_const.mul
        (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr (hα_anti (Fin.succ_pos i)))
          ht.1.le hW_sub))
    have hsum_int : RiemannLiouvilleIntegrable (1 - α 0) 0
        (fun s ↦ ∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (α 0 - α i.succ) 0 W s) t :=
      ContinuousOn.riemannLiouvilleIntegrable h1α0 (continuousOn_sum_fin Finset.univ fun i _ ↦
        continuousOn_const.mul (continuousOn_riemannLiouvilleIntegral
          (sub_pos.mpr (hα_anti (Fin.succ_pos i))) ht.1.le hW_sub))
    have hlam_int : RiemannLiouvilleIntegrable (1 - α 0) 0
        (fun s ↦ lam * riemannLiouvilleIntegral (α 0) 0 W s) t :=
      ContinuousOn.riemannLiouvilleIntegrable h1α0 (continuousOn_const.mul
        (continuousOn_riemannLiouvilleIntegral (hα_pos 0) ht.1.le hW_sub))
    have hrl_eq : riemannLiouvilleIntegral (1 - α 0) 0
        ((W + fun s ↦ ∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (α 0 - α i.succ) 0 W s) +
          fun s ↦ lam * riemannLiouvilleIntegral (α 0) 0 W s) t =
        riemannLiouvilleIntegral (1 - α 0) 0 (riemannLiouvilleIntegral (α 0) 0 g') t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ hW_vol.2.2 s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have ht_cc_t : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
    rw [riemannLiouvilleIntegral_add (hW_int.add hsum_int) hlam_int,
      riemannLiouvilleIntegral_add hW_int hsum_int,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α0 (hα_pos 0)
        (hg'_cont.mono (Icc_subset_Icc_right ht.2)) ht_cc_t,
      sub_add_cancel, riemannLiouvilleIntegral_one] at hrl_eq
    have hrl_lam : riemannLiouvilleIntegral (1 - α 0) 0
        (fun s ↦ lam * riemannLiouvilleIntegral (α 0) 0 W s) t = lam * Z t := by
      rw [show (fun s ↦ lam * riemannLiouvilleIntegral (α 0) 0 W s) =
          lam • riemannLiouvilleIntegral (α 0) 0 W from rfl,
        riemannLiouvilleIntegral_const_smul,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α0 (hα_pos 0) hW_sub ht_cc_t,
        sub_add_cancel, riemannLiouvilleIntegral_one,
        hZ_eq_intW t (Ioc_subset_Icc_self ht), smul_eq_mul]
    have hrl_sum : riemannLiouvilleIntegral (1 - α 0) 0
        (fun s ↦ ∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (α 0 - α i.succ) 0 W s) t =
        ∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (1 - α i.succ) 0 W t := by
      rw [rl_sum_fin Finset.univ hs_ind]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun s ↦ q i.succ * riemannLiouvilleIntegral (α 0 - α i.succ) 0 W s) =
          q i.succ • riemannLiouvilleIntegral (α 0 - α i.succ) 0 W from rfl,
        riemannLiouvilleIntegral_const_smul,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral h1α0
          (sub_pos.mpr (hα_anti (Fin.succ_pos i))) hW_sub ht_cc_t,
        show 1 - α 0 + (α 0 - α i.succ) = 1 - α i.succ by ring, smul_eq_mul]
    rw [multitermCaputoDeriv_apply, Fin.sum_univ_succ]; simp_rw [hZ_i t ht]
    simp only [hα0_one, ite_false, hq0, smul_eq_mul, one_mul]
    have hsum2 : (∑ i : Fin n, q i.succ * (if α i.succ = 1 then W t
          else riemannLiouvilleIntegral (1 - α i.succ) 0 W t)) =
        ∑ i : Fin n, q i.succ * riemannLiouvilleIntegral (1 - α i.succ) 0 W t :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [((hα_anti (Fin.succ_pos i)).trans_le hα_le).ne, ite_false]
    rw [hsum2, hg_ftc t (Ioc_subset_Icc_self ht)]; linarith [hrl_eq, hrl_lam, hrl_sum]

/-- **Constant-coefficient $C^1$ differential solution theorem**: for $0 < \alpha_\ell < \dots <
\alpha_1 \le 1$, constant $q_1 = 1$, and $v \in C^1[0, T]$, $w = w_0 + (D_t^{\bar\alpha} +
\lambda)^{-1}[v - \lambda w_0]$ satisfies `TimeContLipOn T (α 0) w`, `w 0 = w₀`, and
$(D_t^{\bar\alpha} + \lambda) w(t) = v(t)$ for all $t \in (0, T]$. -/
theorem constCoeffIVPSoln_contDiff {n : ℕ} {T : ℝ} (hT : 0 < T) {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1) (hq0 : q 0 = 1)
    (lam w₀ : ℝ) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc 0 T)) :
    TimeContLipOn T (α 0) (constCoeffIVPSoln α q lam w₀ v) ∧
      constCoeffIVPSoln α q lam w₀ v 0 = w₀ ∧
      ∀ t ∈ Ioc 0 T,
        multitermCaputoDeriv α (fun i _ ↦ q i) (constCoeffIVPSoln α q lam w₀ v) t +
          lam * constCoeffIVPSoln α q lam w₀ v t = v t := by
  let g : ℝ → ℝ := fun s ↦ v s - lam * w₀
  have hg_cd : ContDiffOn ℝ 1 g (Icc 0 T) := hv.sub contDiffOn_const
  let g' : ℝ → ℝ := derivWithin g (Icc 0 T)
  have hg'_cont : ContinuousOn g' (Icc 0 T) :=
    hg_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hg_ftc : ∀ r ∈ Icc 0 T, g r - g 0 = ∫ u in Ioo 0 r, g' u := fun r hr ↦ by
    rw [contDiffOn_Icc_eq_integral hT hg_cd hr, intervalIntegral.integral_of_le hr.1,
      integral_Ioc_eq_integral_Ioo]
  let K := constCoeffKernel α q lam; let J := constCoeffKernelIntegral α q lam
  let W : ℝ → ℝ := constCoeffZeroInitSoln α q lam g'
  let Z : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, J (t - u) * g' u
  have hW_vol := constCoeffZeroInitSoln_volterra (q := q) hα_anti hα_pos lam hg'_cont
  obtain ⟨⟨MK, hMK_nn, hMK⟩, hK_int⟩ := integrableOn_constCoeffKernel hα_anti hα_pos lam hT.le
  obtain ⟨Mg', hMg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  have hK_meas : Measurable K := by
    change Measurable fun s ↦ constCoeffKernel α q lam s
    simp_rw [constCoeffKernel_apply, Real.multinomialMittagLefflerKernel_def]
    exact (measurable_id.pow_const _).mul ((Real.continuous_multinomialMittagLeffler
      (constCoeff_mu_pos hα_anti hα_pos) (α 0)).comp (continuous_pi fun _ ↦
        continuous_const.mul (Real.continuous_rpow_const
          (constCoeff_mu_pos hα_anti hα_pos _).le))).measurable
  have hZ_eq_intW : ∀ t ∈ Icc 0 T, Z t = ∫ r in Ioo 0 t, W r := by
    intro t ht; rcases ht.1.eq_or_lt with rfl | ht0
    · dsimp only [Z]; rw [Ioo_self, Measure.restrict_empty, integral_zero_measure,
        integral_zero_measure]
    · let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
      have hΦ_base : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * g' p.2)
          (volume.restrict (Ioo 0 t ×ˢ Ioo 0 t)) := by
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict]
        exact (hK_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
          (((hg'_cont.mono (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
              measurableSet_Ioo).comp_snd (μ := volume.restrict (Ioo 0 t)))
      have hΦ_meas : AEStronglyMeasurable
          (S.indicator fun p : ℝ × ℝ ↦ K (p.1 - p.2) * g' p.2)
          (volume.restrict (Ioo 0 t ×ˢ Ioo 0 t)) :=
        hΦ_base.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
      have hΦ_int : IntegrableOn (S.indicator fun p : ℝ × ℝ ↦ K (p.1 - p.2) * g' p.2)
          (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
        refine (((integrableOn_prod_volterra_triangle (hα_pos 0)).const_mul
          (MK * max Mg' 0)).mono' hΦ_meas ?_)
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p ⟨hr, hu⟩
        by_cases hpr : p.2 < p.1
        · have hru : p.1 - p.2 ∈ Ioo 0 T := ⟨sub_pos.mpr hpr, by linarith [hr.2, hu.1, ht.2]⟩
          simp only [S, hpr, indicator_of_mem, Set.mem_ofPred_eq, norm_mul]
          calc ‖K (p.1 - p.2)‖ * ‖g' p.2‖
              ≤ (MK * (p.1 - p.2) ^ (α 0 - 1)) * max Mg' 0 :=
                mul_le_mul (hMK _ hru) ((hMg' p.2 ⟨hu.1.le, hu.2.le.trans ht.2⟩).trans
                  (le_max_left _ _)) (norm_nonneg _)
                  (mul_nonneg hMK_nn (Real.rpow_nonneg hru.1.le _))
            _ = MK * max Mg' 0 * (p.1 - p.2) ^ (α 0 - 1) := by ring
        · simp [S, hpr]
      have hswap := integral_Ioo_Ioo_swap_of_integrableOn (F := fun r u ↦ K (r - u) * g' u) hΦ_int
      have h1 : (∫ r in Ioo 0 t, ∫ u in Ioo 0 r, K (r - u) * g' u) = ∫ r in Ioo 0 t, W r :=
        setIntegral_congr_fun measurableSet_Ioo fun r _ ↦
          (constCoeffZeroInitSoln_eq_conv α q lam g' r).symm
      have h2 : (∫ u in Ioo 0 t, ∫ r in Ioo u t, K (r - u) * g' u) = Z t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [integral_mul_const]; congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le]
        have hc := intervalIntegral.integral_comp_sub_right (fun s ↦ K s) u (a := u) (b := t)
        simp only [sub_self] at hc
        rw [hc, intervalIntegral.integral_of_le (sub_pos.mpr hu.2).le, integral_Ioc_eq_integral_Ioo,
          ← constCoeffKernelIntegral_eq_integral hα_anti hα_pos lam (sub_pos.mpr hu.2).le]
      linarith
  have hw_decomp : ∀ t ∈ Icc 0 T,
      constCoeffIVPSoln α q lam w₀ v t = w₀ + g 0 * J t + Z t := by
    intro t ht; rcases ht.1.eq_or_lt with rfl | ht0
    · have hJ0 : J 0 = 0 := constCoeffKernelIntegral_zero α q lam (hα_pos 0)
      have hZ0 : Z 0 = 0 := by
        dsimp only [Z]; rw [Ioo_self, Measure.restrict_empty, integral_zero_measure]
      rw [constCoeffIVPSoln_zero, hJ0, hZ0]; ring
    · obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cd.continuousOn
      have hK_int_t : IntegrableOn (fun s ↦ K s * g (t - s)) (Ioo 0 t) := by
        have hg_sub : ContinuousOn (fun s ↦ g (t - s)) (Ioo 0 t) :=
          hg_cd.continuousOn.comp (continuousOn_const.sub continuousOn_id)
            fun s (hs : s ∈ Ioo 0 t) ↦
              show t - s ∈ Icc 0 T from ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        have hdom : IntegrableOn (fun s ↦ max Mg 0 * ‖K s‖) (Ioo 0 t) :=
          (hK_int.mono_set (Ioo_subset_Ioo_right ht.2)).norm.const_mul (max Mg 0)
        refine hdom.mono' (hK_meas.aestronglyMeasurable.mul
          (hg_sub.aestronglyMeasurable measurableSet_Ioo)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMg (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩).trans (le_max_left _ _))
          (norm_nonneg _)
      have hK_const : IntegrableOn (fun s ↦ K s * g 0) (Ioo 0 t) :=
        (hK_int.mono_set (Ioo_subset_Ioo_right ht.2)).mul_const _
      have hsplit : constCoeffZeroInitSoln α q lam g t =
          g 0 * J t + ∫ s in Ioo 0 t, K s * (g (t - s) - g 0) := by
        dsimp only [J]
        rw [constCoeffZeroInitSoln_apply,
          constCoeffKernelIntegral_eq_integral hα_anti hα_pos lam ht0.le,
          mul_comm (g 0), ← integral_mul_const]
        have hsub_int : Integrable (fun s ↦ K s * (g (t - s) - g 0)) (volume.restrict (Ioo 0 t)) :=
          (hK_int_t.sub hK_const).congr_fun (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring)
            measurableSet_Ioo
        rw [← integral_add (f := fun s ↦ K s * g 0)
          (g := fun s ↦ K s * (g (t - s) - g 0)) hK_const hsub_int]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      have hconv_ftc : (∫ s in Ioo 0 t, K s * (g (t - s) - g 0)) = Z t := by
        have h1 : (∫ s in Ioo 0 t, K s * (g (t - s) - g 0)) =
            ∫ s in Ioo 0 t, K (t - s) * (g s - g 0) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le ht0.le, ← intervalIntegral.integral_of_le ht0.le]
          have hc := intervalIntegral.integral_comp_sub_left
            (fun s ↦ K s * (g (t - s) - g 0)) t (a := 0) (b := t)
          simp only [sub_self, sub_zero, sub_sub_cancel] at hc; exact hc.symm
        let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
        have hΨ_base : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K (t - p.1) * g' p.2)
            (volume.restrict (Ioo 0 t ×ˢ Ioo 0 t)) := by
          rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
            ← Measure.prod_restrict]
          exact (hK_meas.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable.mul
            (((hg'_cont.mono (Ioo_subset_Icc_self.trans
              (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
                measurableSet_Ioo).comp_snd (μ := volume.restrict (Ioo 0 t)))
        have hΨ_meas : AEStronglyMeasurable
            (S.indicator fun p : ℝ × ℝ ↦ K (t - p.1) * g' p.2)
            (volume.restrict (Ioo 0 t ×ˢ Ioo 0 t)) :=
          hΨ_base.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
        have hΨ_int : IntegrableOn (S.indicator fun p : ℝ × ℝ ↦ K (t - p.1) * g' p.2)
            (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
          have htri : IntegrableOn (fun p : ℝ × ℝ ↦ (t - p.1) ^ (α 0 - 1))
              (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
            have h1d : IntegrableOn (fun r : ℝ ↦ (t - r) ^ (α 0 - 1)) (Ioo 0 t) :=
              (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp
                (by simpa [sub_self, sub_zero] using ((intervalIntegral.intervalIntegrable_rpow'
                  (by linarith [hα_pos 0] : -1 < α 0 - 1) (a := 0) (b := t)).comp_sub_left t).symm)
            rw [IntegrableOn, ← Measure.prod_restrict]
            exact h1d.comp_fst (μ := volume.restrict (Ioo 0 t)) (ν := volume.restrict (Ioo 0 t))
          refine (htri.const_mul (MK * max Mg' 0)).mono' hΨ_meas ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
            with p ⟨hr, hu⟩
          by_cases hpr : p.2 < p.1
          · simp only [S, hpr, indicator_of_mem, Set.mem_ofPred_eq, norm_mul]
            calc ‖K (t - p.1)‖ * ‖g' p.2‖
                ≤ (MK * (t - p.1) ^ (α 0 - 1)) * max Mg' 0 :=
                  mul_le_mul (hMK (t - p.1) ⟨sub_pos.mpr hr.2, by linarith [hr.1, ht.2]⟩)
                    ((hMg' p.2 ⟨hu.1.le, hu.2.le.trans ht.2⟩).trans (le_max_left _ _))
                    (norm_nonneg _) (mul_nonneg hMK_nn (Real.rpow_nonneg (sub_pos.mpr hr.2).le _))
              _ = MK * max Mg' 0 * (t - p.1) ^ (α 0 - 1) := by ring
          · rw [indicator_of_notMem (s := S) (show p ∉ S from hpr), norm_zero]
            exact mul_nonneg (mul_nonneg hMK_nn (le_max_right _ _))
              (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
        have hswap := integral_Ioo_Ioo_swap_of_integrableOn (F := fun r u ↦ K (t - r) * g' u) hΨ_int
        have hl1 : (∫ r in Ioo 0 t, ∫ u in Ioo 0 r, K (t - r) * g' u) =
            ∫ s in Ioo 0 t, K (t - s) * (g s - g 0) :=
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
            rw [integral_const_mul, ← hg_ftc r ⟨hr.1.le, hr.2.le.trans ht.2⟩]
        have hr1 : (∫ u in Ioo 0 t, ∫ r in Ioo u t, K (t - r) * g' u) = Z t :=
          setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
            rw [integral_mul_const]; congr 1
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le]
            have hc := intervalIntegral.integral_comp_sub_left (fun s ↦ K s) t (a := u) (b := t)
            simp only [sub_self] at hc
            rw [hc, intervalIntegral.integral_of_le (sub_pos.mpr hu.2).le,
              integral_Ioc_eq_integral_Ioo,
              ← constCoeffKernelIntegral_eq_integral hα_anti hα_pos lam (sub_pos.mpr hu.2).le]
        linarith
      rw [constCoeffIVPSoln_apply, hsplit, hconv_ftc]; ring
  let Wmap : C(Icc 0 T, ℝ) :=
    ⟨fun s ↦ W s.1, hW_vol.1.comp_continuous continuous_subtype_val (fun s ↦ s.2)⟩
  obtain ⟨hZext_cd, hZext_d⟩ := contDiff_add_integral_projIcc hT.le 0 Wmap
  have hZ_eq_ext : ∀ r ∈ Icc 0 T, Z r = 0 + ∫ s in (0 : ℝ)..r, Wmap (Set.projIcc 0 T hT.le s) :=
    fun r hr ↦ by
      rw [hZ_eq_intW r hr, zero_add, intervalIntegral.integral_of_le hr.1,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        simp [Wmap, Set.projIcc_of_mem hT.le ⟨hu.1.le, hu.2.le.trans hr.2⟩]
  have hZ_cd : ContDiffOn ℝ 1 Z (Icc 0 T) := hZext_cd.contDiffOn.congr hZ_eq_ext
  have hZ_deriv_within : ∀ t ∈ Ioc 0 T, HasDerivWithinAt Z (W t) (Iic t) t := fun t ht ↦ by
    have hd := (hZext_d t).hasDerivWithinAt (s := Iic t)
    simp only [Wmap, Set.projIcc_of_mem hT.le (Ioc_subset_Icc_self ht), ContinuousMap.coe_mk] at hd
    refine hd.congr_of_eventuallyEq ?_ (hZ_eq_ext t (Ioc_subset_Icc_self ht))
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1))
      self_mem_nhdsWithin] with r ⟨hr0, hrt⟩
    exact hZ_eq_ext r ⟨hr0.le, hrt.trans ht.2⟩
  have hJ_prop :=
    constCoeffKernelIntegral_timeContLipOn_and_ode (T := T) hα_anti hα_pos hα_le hq0 lam
  have hZ_reg : TimeContLipOn T (α 0) Z :=
    timeContLipOn_of_continuousOn_of_contDiffOn hZ_cd.continuousOn (hZ_cd.mono Ioc_subset_Icc_self)
  have hSum_reg : TimeContLipOn T (α 0) ((fun _ ↦ w₀) + g 0 • J + Z) :=
    ((timeContLipOn_const T (α 0) w₀).add (hJ_prop.1.smul (g 0))).add hZ_reg
  have hw_congr : TimeContLipOn T (α 0) (constCoeffIVPSoln α q lam w₀ v) := by
    rw [timeContLipOn_iff] at hSum_reg ⊢
    refine ⟨hSum_reg.1.congr hw_decomp, fun ε t hε hεt htT ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨K₀, hK₀⟩ := hSum_reg.2.1 ε t hε hεt htT
      exact ⟨K₀, fun x hx y hy ↦ by
        rw [hw_decomp x ⟨hε.le.trans hx.1, hx.2.trans htT⟩,
          hw_decomp y ⟨hε.le.trans hy.1, hy.2.trans htT⟩]
        exact hK₀ hx hy⟩
    · obtain ⟨y', hw'⟩ := hSum_reg.2.2 h1
      refine ⟨y', ?_⟩
      rw [hasLeftContWeakDerivOn_iff] at hw' ⊢
      exact ⟨fun ε t hε hεt htT ↦ (hw'.1 ε t hε hεt htT).congr_ae
        ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun s hs ↦
          (hw_decomp s ⟨hε.le.trans hs.1.le, hs.2.le.trans htT⟩).symm)),
        hw'.2⟩
  refine ⟨hw_congr, constCoeffIVPSoln_zero α q lam w₀ v, fun t ht ↦ ?_⟩
  have hZ_i : ∀ r ∈ Ioc 0 T, ∀ i : Fin (n + 1), timeFracDeriv (α i) Z r =
      if α i = 1 then W r else riemannLiouvilleIntegral (1 - α i) 0 W r := fun r hr i ↦ by
    by_cases h1 : α i = 1
    · simp only [h1, ↓reduceIte, timeFracDeriv_one]
      exact (hZ_deriv_within r hr).derivWithin (uniqueDiffWithinAt_Iic r)
    · simp only [h1, ite_false]; rw [timeFracDeriv_of_ne_one h1]
      have hlt : α i < 1 := lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) h1
      rw [marchaudCaputoZeroDeriv_eq_caputoDeriv_of_contDiffOn (hα_pos i) hlt hr.1
        (hZ_cd.mono (Icc_subset_Icc_right hr.2)), caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hd0 := hZext_d s
      simp only [Wmap, Set.projIcc_of_mem hT.le ⟨hs.1.le, hs.2.le.trans hr.2⟩,
        ContinuousMap.coe_mk] at hd0
      exact (hd0.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds hs.1 (hs.2.trans_le hr.2)) fun x hx ↦
          hZ_eq_ext x (Ioo_subset_Icc_self hx))).deriv
  have hode_sum : multitermCaputoDeriv α (fun i _ ↦ q i) ((fun _ ↦ w₀) + g 0 • J + Z) t +
      lam * (w₀ + g 0 * J t + Z t) = v t := by
    have hadd1 := (((timeContLipOn_const T (α 0) w₀).add (hJ_prop.1.smul (g 0))).toTimeBoundedLipOn
      hT).multitermCaputoDeriv_add hα_anti hα_pos hα_le (fun i _ ↦ q i)
      (hZ_reg.toTimeBoundedLipOn hT) ht
    have hadd2 := ((timeContLipOn_const T (α 0) w₀).toTimeBoundedLipOn hT).multitermCaputoDeriv_add
      hα_anti hα_pos hα_le (fun i _ ↦ q i) ((hJ_prop.1.smul (g 0)).toTimeBoundedLipOn hT) ht
    rw [hadd1, hadd2, multitermCaputoDeriv_const, multitermCaputoDeriv_smul]
    have hZ_ode := rl_one_minus_alpha_identity hα_anti hα_pos hα_le hq0 lam
      hg'_cont hg_ftc hW_vol hZ_eq_intW hZ_i ht
    have hJ_t : multitermCaputoDeriv α (fun i _ ↦ q i) J t + lam * J t = 1 := hJ_prop.2 t ht.1
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g, J] at hZ_ode hJ_t ⊢
    linear_combination (v 0 - lam * w₀) * hJ_t + hZ_ode
  have hcongr_t : multitermCaputoDeriv α (fun i _ ↦ q i) (constCoeffIVPSoln α q lam w₀ v) t =
      multitermCaputoDeriv α (fun i _ ↦ q i) ((fun _ ↦ w₀) + g 0 • J + Z) t := by
    rw [multitermCaputoDeriv_apply, multitermCaputoDeriv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [timeFracDeriv_congr (y := constCoeffIVPSoln α q lam w₀ v)
      (y' := (fun _ ↦ w₀) + g 0 • J + Z) ht.1 (hw_decomp 0 ⟨le_rfl, hT.le⟩)
      (hw_decomp t (Ioc_subset_Icc_self ht)) fun s hs ↦
        hw_decomp s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
  rw [hcongr_t, hw_decomp t (Ioc_subset_Icc_self ht)]; exact hode_sum

/-- **Uniqueness of the constant-coefficient $C^1$ IVP solution** when $q_i \ge 0$ and
$\lambda \ge 0$. -/
theorem constCoeffIVPSoln_unique {n : ℕ} {T : ℝ} (hT : 0 < T) {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    (hq0 : q 0 = 1) (hq_nn : ∀ i, 0 ≤ q i) {lam : ℝ} (hlam : 0 ≤ lam) (w₀ : ℝ)
    {v w' : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc 0 T))
    (hw' : TimeContLipOn T (α 0) w') (hw'_init : w' 0 = w₀)
    (hw'_ivp : ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α (fun i _ ↦ q i) w' t + lam * w' t = v t) :
    EqOn w' (constCoeffIVPSoln α q lam w₀ v) (Icc 0 T) := by
  obtain ⟨hreg, hinit, hivp⟩ := constCoeffIVPSoln_contDiff hT hα_anti hα_pos hα_le hq0 lam w₀ hv
  exact ivp_unique hα_anti hα_pos hα_le (fun i _ _ ↦ hq_nn i)
    (fun (_ : ℝ) (_ : _ ∈ Ioc 0 T) ↦ by
      rw [Fin.sum_univ_succ, hq0]; exact add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun (i : Fin n) _ ↦ hq_nn i.succ))
    hlam hw' hreg (hw'_init.trans hinit.symm) fun t ht ↦ (hw'_ivp t ht).trans (hivp t ht).symm

end ConstantCoeffIVPSoln

end Papers.arxiv_2202_13357
