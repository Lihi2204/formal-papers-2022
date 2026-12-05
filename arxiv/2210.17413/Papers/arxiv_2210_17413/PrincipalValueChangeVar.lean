module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.PrincipalValue

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Cauchy Principal Value Change of Variable

Formalizes the 1D Cauchy principal value change-of-variable formula
from Section 3 of M. N. Demchenko, *Asymptotic properties of solutions to a certain
ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `pvIntegral1D_comp_monotone`: $\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{x} F(x)\,dx =
  \mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} E(z)\,dz$ under a strictly increasing $C^2$
  diffeomorphism $z$ with $z(0) = 0$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 369–408.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped SchwartzMap

section ChangeOfVariable1D

private lemma setIntegral_abs_gt_eq_add_intervalIntegral {a b a' b' ε : ℝ}
    (haa' : a < a') (ha'ε : a' < -ε) (hε0 : 0 < ε) (hεb' : ε < b') (hb'b : b' < b)
    (G : ℝ → ℂ) (hG_int : Integrable G volume)
    (hG_supp : ∀ x ∉ Icc a' b', G x = 0) :
    (∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * G y) =
      (∫ y in a..(-ε), ((y : ℂ))⁻¹ * G y) + (∫ y in ε..b, ((y : ℂ))⁻¹ * G y) := by
  let f : ℝ → ℂ := fun y ↦ if ε < |y| then ((y : ℂ))⁻¹ * G y else 0
  have hf_int : Integrable f volume := by
    have hmeas : MeasurableSet {y : ℝ | ε < |y|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    rw [← integrableOn_univ]
    have huniv : (univ : Set ℝ) = {y : ℝ | ε < |y|} ∪ {y : ℝ | ε < |y|}ᶜ :=
      (union_compl_self _).symm
    rw [huniv]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.congr_fun ((hG_int.integrableOn).bdd_mul (c := ε⁻¹)
        Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable ?_)
        (fun y (hy : ε < |y|) ↦ by simp [f, hy]) hmeas
      filter_upwards [ae_restrict_mem hmeas] with y (hy : ε < |y|)
      simp only [Pi.inv_apply]
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact inv_anti₀ hε0 hy.le
    · refine IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := {y : ℝ | ε < |y|}ᶜ))
        (fun y (hy : ¬(ε < |y|)) ↦ by simp [f, hy]) hmeas.compl
  have h1 : (∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * G y) = ∫ y : ℝ, f y := by
    rw [← integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : ε < |y| <;> simp [f, hy]
  have h2 : (∫ y : ℝ, f y) = ∫ y in a..b, f y := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_univ, ← integral_indicator MeasurableSet.univ,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Ioc a b
    · simp [hy]
    · have hy_not : y ∉ Ioc a b := hy
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
      have hnot : y ∉ Icc a' b' := by
        rcases hy with hle | hgt
        · intro hcc; linarith [hcc.1]
        · intro hcc; linarith [hcc.2]
      rw [Set.indicator_univ, Set.indicator_of_notMem hy_not]
      simp [f, hG_supp y hnot]
  have h3 : (∫ y in a..b, f y) =
      ((∫ y in a..(-ε), f y) + (∫ y in (-ε)..ε, f y)) + (∫ y in ε..b, f y) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hf_int.intervalIntegrable) (hf_int.intervalIntegrable),
      intervalIntegral.integral_add_adjacent_intervals
        (hf_int.intervalIntegrable) (hf_int.intervalIntegrable)]
  have h_mid : (∫ y in (-ε)..ε, f y) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have habs : |y| ≤ ε := abs_le.mpr ⟨hy.1.le, hy.2⟩
    simp [f, not_lt.mpr habs]
  have h_left : (∫ y in a..(-ε), f y) = ∫ y in a..(-ε), ((y : ℂ))⁻¹ * G y := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have habs : ε < |y| := by
      have hy_neg : y < 0 := lt_trans hy.2 (by linarith)
      rw [abs_of_neg hy_neg]; linarith [hy.2]
    simp [f, habs]
  have h_right : (∫ y in ε..b, f y) = ∫ y in ε..b, ((y : ℂ))⁻¹ * G y := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have habs : ε < |y| := by
      have hy_pos : 0 < y := lt_trans hε0 hy.1
      rw [abs_of_pos hy_pos]; exact hy.1
    simp [f, habs]
  rw [h1, h2, h3, h_mid, add_zero, h_left, h_right]

/-- One-dimensional Cauchy principal value change of variable: for a
strictly increasing $C^2$ diffeomorphism $z$ on $[a, b]$ ($a < 0 < b$) with $z(0) = 0$ and
$z' > 0$, inverse $x_{\mathrm{inv}}$ continuous on $[z(a), z(b)]$, and
$F \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ supported strictly inside $(a, b)$,
$\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{x} F(x)\,dx =
\mathrm{v.p.}\int_{\mathbb{R}} \frac{1}{z} E(z)\,dz$
where $E(u) = \frac{u}{x(u)} x'(u) F(x(u))$ on $(z(a), z(b)) \setminus \{0\}$ and $0$ outside
$(z(a), z(b))$. -/
theorem pvIntegral1D_comp_monotone {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {z x_inv : ℝ → ℝ} (hz_diff : ContDiff ℝ 2 z)
    (hz0 : z 0 = 0) (hz_pos : ∀ x ∈ Icc a b, 0 < deriv z x)
    (hx_cont : ContinuousOn x_inv (Icc (z a) (z b)))
    (hx_left : ∀ x ∈ Icc a b, x_inv (z x) = x)
    (hx_right : ∀ u ∈ Icc (z a) (z b), z (x_inv u) = u)
    {F E : 𝓢(ℝ, ℂ)}
    (hF_supp : ∃ a' b', a < a' ∧ a' < 0 ∧ 0 < b' ∧ b' < b ∧ ∀ x ∉ Icc a' b', F x = 0)
    (hE_supp : ∀ u ∉ Ioo (z a) (z b), E u = 0)
    (hE_eq : ∀ u ∈ Ioo (z a) (z b) \ {0},
      E u = ((u / x_inv u : ℝ) : ℂ) * ((deriv x_inv u : ℝ) : ℂ) * F (x_inv u)) :
    pvIntegral1D F = pvIntegral1D E := by
  obtain ⟨a', b', haa', ha'0, h0b', hb'b, hF0⟩ := hF_supp
  have hab : a ≤ b := (ha.trans hb).le
  have hz_cont : ContinuousOn z (Icc a b) := hz_diff.continuous.continuousOn
  have hz_mono : StrictMonoOn z (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hz_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    exact hz_pos x (Ioo_subset_Icc_self hx)
  have hza_neg : z a < 0 := by rw [← hz0]; exact hz_mono ⟨le_rfl, hab⟩ ⟨ha.le, hb.le⟩ ha
  have hzb_pos : 0 < z b := by rw [← hz0]; exact hz_mono ⟨ha.le, hb.le⟩ ⟨hab, le_rfl⟩ hb
  have hz_deriv_at : ∀ x : ℝ, HasDerivAt z (deriv z x) x := fun x ↦
    (hz_diff.differentiable (by norm_cast) x).hasDerivAt
  have hcont_dz : Continuous (deriv z) := hz_diff.continuous_deriv (by norm_cast)
  have hx_mem_oo : ∀ u ∈ Ioo (z a) (z b), x_inv u ∈ Ioo a b := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo hab hz_cont hu
    rw [hx_left y (Ioo_subset_Icc_self hy)]
    exact hy
  have hx_deriv_at : ∀ u ∈ Ioo (z a) (z b), HasDerivAt x_inv (deriv z (x_inv u))⁻¹ u := by
    intro u hu
    have hx_oo := hx_mem_oo u hu
    refine HasDerivAt.of_local_left_inverse
      (hx_cont.continuousAt (Icc_mem_nhds hu.1 hu.2))
      (hz_deriv_at (x_inv u))
      (hz_pos (x_inv u) (Ioo_subset_Icc_self hx_oo)).ne' ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
    exact hx_right w (Ioo_subset_Icc_self hw)
  set h := deriv z 0
  have hh_pos : 0 < h := hz_pos 0 ⟨ha.le, hb.le⟩
  set M := schwartzFunctional 0 0 E
  have hM_nn : 0 ≤ M := schwartzFunctional_nonneg 0 0 E
  have hE_bdd : ∀ u : ℝ, ‖E u‖ ≤ M := fun u ↦ by
    simpa [M] using norm_apply_le_schwartzFunctional E 0 0 u
  have hcov_interval : ∀ {p q : ℝ}, a < p → p ≤ q → q < b → (0 < p ∨ q < 0) →
      (∫ y in p..q, ((y : ℂ))⁻¹ * F y) = ∫ u in (z p)..(z q), ((u : ℂ))⁻¹ * E u := by
    intro p q hap hpq hqb hsign
    have hsub_ab : uIcc p q ⊆ Icc a b := by
      rw [uIcc_of_le hpq]
      exact fun y hy ↦ ⟨(hap.trans_le hy.1).le, (hy.2.trans_lt hqb).le⟩
    have himg_sub : z '' uIcc p q ⊆ Ioo (z a) (z b) \ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      rw [uIcc_of_le hpq] at hy
      have hy_cc : y ∈ Icc a b := ⟨(hap.trans_le hy.1).le, (hy.2.trans_lt hqb).le⟩
      rcases hsign with hp0 | hq0
      · have hy_pos : 0 < y := lt_of_lt_of_le hp0 hy.1
        have hzy_pos : 0 < z y := by
          rw [← hz0]; exact hz_mono ⟨ha.le, hb.le⟩ hy_cc hy_pos
        refine ⟨⟨hz_mono ⟨le_rfl, hab⟩ hy_cc (hap.trans_le hy.1),
          hz_mono hy_cc ⟨hab, le_rfl⟩ (hy.2.trans_lt hqb)⟩, hzy_pos.ne'⟩
      · have hy_neg : y < 0 := lt_of_le_of_lt hy.2 hq0
        have hzy_neg : z y < 0 := by
          rw [← hz0]; exact hz_mono hy_cc ⟨ha.le, hb.le⟩ hy_neg
        refine ⟨⟨hz_mono ⟨le_rfl, hab⟩ hy_cc (hap.trans_le hy.1),
          hz_mono hy_cc ⟨hab, le_rfl⟩ (hy.2.trans_lt hqb)⟩, hzy_neg.ne⟩
    have hcont_g : ContinuousOn (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) (z '' uIcc p q) := by
      refine (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦ ?_).mul
        E.continuous.continuousOn
      exact Complex.ofReal_ne_zero.mpr (himg_sub hu).2
    have hre := intervalIntegral.integral_comp_mul_deriv' (a := p) (b := q)
      (f := z) (f' := deriv z) (g := fun u ↦ (((u : ℂ))⁻¹ * E u).re)
      (fun y _ ↦ hz_deriv_at y) hcont_dz.continuousOn
      (Complex.continuous_re.comp_continuousOn hcont_g)
    have him := intervalIntegral.integral_comp_mul_deriv' (a := p) (b := q)
      (f := z) (f' := deriv z) (g := fun u ↦ (((u : ℂ))⁻¹ * E u).im)
      (fun y _ ↦ hz_deriv_at y) hcont_dz.continuousOn
      (Complex.continuous_im.comp_continuousOn hcont_g)
    have hIcc_sub : Icc (z p) (z q) ⊆ z '' uIcc p q := by
      rw [uIcc_of_le hpq]
      exact intermediate_value_Icc hpq (hz_cont.mono (by rwa [uIcc_of_le hpq] at hsub_ab))
    have hintE_pq : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (z p) (z q) :=
      (hcont_g.mono hIcc_sub).intervalIntegrable_of_Icc
        (hz_mono.monotoneOn ⟨hap.le, (hpq.trans_lt hqb).le⟩ ⟨(hap.trans_le hpq).le, hqb.le⟩ hpq)
    have hintF_pq : IntervalIntegrable (fun y : ℝ ↦ ((y : ℂ))⁻¹ * F y) volume p q :=
      ((Complex.continuous_ofReal.continuousOn.inv₀ fun y hy ↦ Complex.ofReal_ne_zero.mpr (by
        rcases hsign with hp0 | hq0
        · linarith [hy.1]
        · linarith [hy.2])).mul
        F.continuous.continuousOn).intervalIntegrable_of_Icc hpq
    apply Complex.ext
    · have hc1 := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hintF_pq
      have hc2 := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hintE_pq
      simp only [Complex.reCLM_apply] at hc1 hc2 hre
      rw [← hc1, ← hc2, ← hre]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy_cc : y ∈ Icc a b := hsub_ab hy
      have hzy_mem : z y ∈ Ioo (z a) (z b) \ {0} := himg_sub ⟨y, hy, rfl⟩
      dsimp only [Function.comp_apply]
      rw [hE_eq (z y) hzy_mem, hx_left y hy_cc]
      have hderiv_inv : deriv x_inv (z y) = (deriv z y)⁻¹ := by
        have hd_inv := hx_deriv_at (z y) hzy_mem.1
        rw [hx_left y hy_cc] at hd_inv
        exact hd_inv.deriv
      rw [hderiv_inv]
      have hy_r : y ≠ 0 := by
        rw [uIcc_of_le hpq] at hy
        rcases hsign with hp0 | hq0
        · linarith [hy.1]
        · linarith [hy.2]
      have hdz_r : deriv z y ≠ 0 := (hz_pos y hy_cc).ne'
      let dzy : ℝ := deriv z y
      have hval_r : (z y)⁻¹ * ((z y / y) * dzy⁻¹) * dzy = y⁻¹ := by
        field_simp [hzy_mem.2, hy_r, hdz_r]
        exact div_self (mul_ne_zero hzy_mem.2 hdz_r)
      have hval : ((z y : ℂ))⁻¹ * (((z y / y : ℝ) : ℂ) * ((dzy⁻¹ : ℝ) : ℂ) * F y) *
          (dzy : ℂ) = ((y : ℂ))⁻¹ * F y := by
        calc ((z y : ℂ))⁻¹ * (((z y / y : ℝ) : ℂ) * ((dzy⁻¹ : ℝ) : ℂ) * F y) *
              (dzy : ℂ)
            = (((z y)⁻¹ * ((z y / y) * dzy⁻¹) * dzy : ℝ) : ℂ) * F y := by
              simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]; ring
          _ = ((y : ℂ))⁻¹ * F y := by rw [hval_r, Complex.ofReal_inv]
      have hre_val : (((z y : ℂ))⁻¹ * (((z y / y : ℝ) : ℂ) * ((dzy⁻¹ : ℝ) : ℂ) * F y)).re *
          dzy = (((y : ℂ))⁻¹ * F y).re := by
        have := congrArg Complex.re hval
        simpa [Complex.mul_re] using this
      exact hre_val.symm
    · have hc1 := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hintF_pq
      have hc2 := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hintE_pq
      simp only [Complex.imCLM_apply] at hc1 hc2 him
      rw [← hc1, ← hc2, ← him]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hy_cc : y ∈ Icc a b := hsub_ab hy
      have hzy_mem : z y ∈ Ioo (z a) (z b) \ {0} := himg_sub ⟨y, hy, rfl⟩
      dsimp only [Function.comp_apply]
      rw [hE_eq (z y) hzy_mem, hx_left y hy_cc]
      have hderiv_inv : deriv x_inv (z y) = (deriv z y)⁻¹ := by
        have hd_inv := hx_deriv_at (z y) hzy_mem.1
        rw [hx_left y hy_cc] at hd_inv
        exact hd_inv.deriv
      rw [hderiv_inv]
      have hy_r : y ≠ 0 := by
        rw [uIcc_of_le hpq] at hy
        rcases hsign with hp0 | hq0
        · linarith [hy.1]
        · linarith [hy.2]
      have hdz_r : deriv z y ≠ 0 := (hz_pos y hy_cc).ne'
      let dzy : ℝ := deriv z y
      have hval_r : (z y)⁻¹ * ((z y / y) * dzy⁻¹) * dzy = y⁻¹ := by
        field_simp [hzy_mem.2, hy_r, hdz_r]
        exact div_self (mul_ne_zero hzy_mem.2 hdz_r)
      have hval : ((z y : ℂ))⁻¹ * (((z y / y : ℝ) : ℂ) * ((dzy⁻¹ : ℝ) : ℂ) * F y) *
          (dzy : ℂ) = ((y : ℂ))⁻¹ * F y := by
        calc ((z y : ℂ))⁻¹ * (((z y / y : ℝ) : ℂ) * ((dzy⁻¹ : ℝ) : ℂ) * F y) *
              (dzy : ℂ)
            = (((z y)⁻¹ * ((z y / y) * dzy⁻¹) * dzy : ℝ) : ℂ) * F y := by
              simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]; ring
          _ = ((y : ℂ))⁻¹ * F y := by rw [hval_r, Complex.ofReal_inv]
      have him_val : (((z y : ℂ))⁻¹ * (((z y / y : ℝ) : ℂ) * ((dzy⁻¹ : ℝ) : ℂ) * F y)).im *
          dzy = (((y : ℂ))⁻¹ * F y).im := by
        have := congrArg Complex.im hval
        simpa [Complex.mul_im] using this
      exact him_val.symm
  have hdiff_tendsto : Tendsto
      (fun ε : ℝ ↦ (∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F y) -
        ∫ u in {u : ℝ | h * ε < |u|}, ((u : ℂ))⁻¹ * E u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hz_d0 : HasDerivAt z h 0 := hz_deriv_at 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at hz_d0
    have hslope := Metric.tendsto_nhdsWithin_nhds.mp hz_d0
    set η_val := (δ * h) / (8 * (M + 1))
    have hη_pos : 0 < η_val := by positivity
    obtain ⟨r₁, hr₁, hr₁_bound⟩ := hslope (min (h / 2) η_val) (lt_min (by positivity) hη_pos)
    have hza_div_pos : 0 < -z a / h := div_pos (neg_pos.mpr hza_neg) hh_pos
    have hzb_div_pos : 0 < z b / h := div_pos hzb_pos hh_pos
    refine ⟨min (min (-a') b') (min (min (-z a / h) (z b / h)) r₁),
      lt_min (lt_min (by linarith) h0b') (lt_min (lt_min hza_div_pos hzb_div_pos) hr₁),
      fun ε hε0 hε_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_lt
    have hε_a' : ε < -a' := hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_b' : ε < b' := hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_za : ε < -z a / h :=
      hε_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hε_zb : ε < z b / h :=
      hε_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hε_r₁ : ε < r₁ :=
      hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    set a_mid := (a + a') / 2
    set b_mid := (b' + b) / 2
    have ha_amid : a < a_mid := by dsimp [a_mid]; linarith
    have hamid_a' : a_mid < a' := by dsimp [a_mid]; linarith
    have hb'_bmid : b' < b_mid := by dsimp [b_mid]; linarith
    have hbmid_b : b_mid < b := by dsimp [b_mid]; linarith
    have hF_split : ∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F y =
        (∫ y in a_mid..(-ε), ((y : ℂ))⁻¹ * F y) + (∫ y in ε..b_mid, ((y : ℂ))⁻¹ * F y) :=
      setIntegral_abs_gt_eq_add_intervalIntegral hamid_a' (by linarith) hε0 hε_b' hb'_bmid
        F (schwartz_integrable_real F) hF0
    have hhε0 : 0 < h * ε := mul_pos hh_pos hε0
    have hhε_za : z a < -(h * ε) := by
      have := (lt_div_iff₀' hh_pos).mp hε_za; linarith
    have hhε_zb : h * ε < z b := (lt_div_iff₀' hh_pos).mp hε_zb
    have hE_split : ∫ u in {u : ℝ | h * ε < |u|}, ((u : ℂ))⁻¹ * E u =
        (∫ u in (z a)..(-(h * ε)), ((u : ℂ))⁻¹ * E u) +
          (∫ u in (h * ε)..(z b), ((u : ℂ))⁻¹ * E u) := by
      have hraw := setIntegral_abs_gt_eq_add_intervalIntegral
        (a := z a - 1) (a' := z a) (ε := h * ε) (b' := z b) (b := z b + 1)
        (by linarith) hhε_za hhε0 hhε_zb (by linarith)
        E (schwartz_integrable_real E) fun u hu ↦
          hE_supp u (fun hoo ↦ hu (Ioo_subset_Icc_self hoo))
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (z a - 1) (z a) :=
        ((Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦
          Complex.ofReal_ne_zero.mpr (by linarith [hu.2])).mul
          E.continuous.continuousOn).intervalIntegrable_of_Icc (by linarith)
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (z a) (-(h * ε)) :=
        ((Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦
          Complex.ofReal_ne_zero.mpr (by linarith [hu.2])).mul
          E.continuous.continuousOn).intervalIntegrable_of_Icc hhε_za.le
      have hi3 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (h * ε) (z b) :=
        ((Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦
          Complex.ofReal_ne_zero.mpr (by linarith [hu.1])).mul
          E.continuous.continuousOn).intervalIntegrable_of_Icc hhε_zb.le
      have hi4 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (z b) (z b + 1) :=
        ((Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦
          Complex.ofReal_ne_zero.mpr (by linarith [hu.1])).mul
          E.continuous.continuousOn).intervalIntegrable_of_Icc (by linarith)
      have hz1 : (∫ u in (z a - 1)..(z a), ((u : ℂ))⁻¹ * E u) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun u hu ↦ by
          rw [uIcc_of_le (by linarith)] at hu
          simp [hE_supp u (fun hoo ↦ by linarith [hu.2, hoo.1])]), intervalIntegral.integral_zero]
      have hz4 : (∫ u in (z b)..(z b + 1), ((u : ℂ))⁻¹ * E u) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℂ)) (fun u hu ↦ by
          rw [uIcc_of_le (by linarith)] at hu
          simp [hE_supp u (fun hoo ↦ by linarith [hu.1, hoo.2])]), intervalIntegral.integral_zero]
      rw [hraw, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hz1, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals hi3 hi4, hz4, add_zero]
    have hsl_pos : |z ε - h * ε| ≤ min (h / 2) η_val * ε := by
      have h1 := hr₁_bound (mem_compl_singleton_iff.mpr hε0.ne')
        (by simpa [abs_of_pos hε0] using hε_r₁)
      rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, hz0, sub_zero, zero_add, div_sub',
        abs_div, abs_of_pos hε0, div_lt_iff₀ hε0] at h1
      · have heq : z ε - ε * h = z ε - h * ε := by ring
        rw [heq] at h1
        exact h1.le
      · exact hε0.ne'
    have hsl_neg : |z (-ε) - (-(h * ε))| ≤ min (h / 2) η_val * ε := by
      have h1 := hr₁_bound (mem_compl_singleton_iff.mpr (neg_ne_zero.mpr hε0.ne'))
        (by simpa [abs_neg, abs_of_pos hε0] using hε_r₁)
      rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, hz0, sub_zero, zero_add, div_sub',
        abs_div, abs_neg, abs_of_pos hε0, div_lt_iff₀ hε0] at h1
      · have heq : z (-ε) - -ε * h = z (-ε) - -(h * ε) := by ring
        rw [heq] at h1
        exact h1.le
      · exact neg_ne_zero.mpr hε0.ne'
    have hzε_ge : (h / 2) * ε ≤ z ε := by
      have hle : |z ε - h * ε| ≤ (h / 2) * ε :=
        hsl_pos.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hε0.le)
      linarith [(abs_le.mp hle).1]
    have hzne_le : z (-ε) ≤ -((h / 2) * ε) := by
      have hle : |z (-ε) - (-(h * ε))| ≤ (h / 2) * ε :=
        hsl_neg.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hε0.le)
      linarith [(abs_le.mp hle).2]
    have hε_pos : 0 < ε := hε0
    have hhalf_eps : 0 < (h / 2) * ε := mul_pos (half_pos hh_pos) hε_pos
    have hza_amid_lt : z a < z a_mid :=
      hz_mono ⟨le_rfl, hab⟩ ⟨ha_amid.le, by linarith [hb, hamid_a', ha'0]⟩ ha_amid
    have hzamid_neg : z a_mid < 0 := by
      rw [← hz0]
      exact hz_mono ⟨ha_amid.le, by linarith [hb, hamid_a', ha'0]⟩ ⟨ha.le, hb.le⟩
        (by linarith [hamid_a', ha'0])
    have hzbmid_pos : 0 < z b_mid := by
      rw [← hz0]
      exact hz_mono ⟨ha.le, hb.le⟩ ⟨by linarith [ha, h0b', hb'_bmid], hbmid_b.le⟩
        (by linarith [h0b', hb'_bmid])
    have hzbmid_zb_lt : z b_mid < z b :=
      hz_mono ⟨by linarith [ha, h0b', hb'_bmid], hbmid_b.le⟩ ⟨hab, le_rfl⟩ hbmid_b
    have htail_pos : ‖(∫ u in (z ε)..(z b_mid), ((u : ℂ))⁻¹ * E u) -
        ∫ u in (h * ε)..(z b), ((u : ℂ))⁻¹ * E u‖ ≤
          (min (h / 2) η_val * ε) * (((h / 2) * ε)⁻¹ * M) := by
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (z ε) (h * ε) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦ ?_).mul
          E.continuous.continuousOn
        rw [uIcc] at hu
        have hu_pos : 0 < u :=
          lt_of_lt_of_le (lt_min (lt_of_lt_of_le hhalf_eps hzε_ge) hhε0) hu.1
        exact Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hint2 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (h * ε) (z b_mid) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦ ?_).mul
          E.continuous.continuousOn
        rw [uIcc] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le (lt_min hhε0 hzbmid_pos) hu.1
        exact Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hint3 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (z b_mid) (z b) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦ ?_).mul
          E.continuous.continuousOn
        rw [uIcc_of_le hzbmid_zb_lt.le] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hzbmid_pos hu.1
        exact Complex.ofReal_ne_zero.mpr hu_pos.ne'
      have hzero3 : (∫ u in (z b_mid)..(z b), ((u : ℂ))⁻¹ * E u) = 0 := by
        have hcongr : EqOn (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) (fun _ ↦ 0)
            (uIcc (z b_mid) (z b)) := by
          intro u hu
          rw [uIcc_of_le hzbmid_zb_lt.le] at hu
          by_cases huzb : u = z b
          · subst huzb; simp [hE_supp (z b) (by simp)]
          · have hoo : u ∈ Ioo (z a) (z b) :=
              ⟨lt_of_lt_of_le (lt_trans hza_neg hzbmid_pos) hu.1, lt_of_le_of_ne hu.2 huzb⟩
            have hne0 : u ≠ 0 := (lt_of_lt_of_le hzbmid_pos hu.1).ne'
            have hx_ge : b_mid ≤ x_inv u := by
              by_contra hlt
              push Not at hlt
              have hx_mem := hx_mem_oo u hoo
              have hzlt : z (x_inv u) < z b_mid :=
                hz_mono ⟨hx_mem.1.le, hx_mem.2.le⟩
                  ⟨by linarith [ha, h0b', hb'_bmid], hbmid_b.le⟩ hlt
              rw [hx_right u (Ioo_subset_Icc_self hoo)] at hzlt
              linarith [hu.1]
            have hF_zero : F (x_inv u) = 0 := hF0 (x_inv u) (fun hmem ↦ by linarith [hmem.2])
            simp [hE_eq u ⟨hoo, hne0⟩, hF_zero]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint2 hint3, hzero3, add_zero,
        ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        add_sub_cancel_right]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((h / 2) * ε)⁻¹ * M)
        fun u hu ↦ ?_).trans ?_
      · rw [uIoc_eq_union] at hu
        have hu_ge : (h / 2) * ε ≤ |u| := by
          rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hu_pos : 0 < u := lt_of_lt_of_le (lt_of_lt_of_le hhalf_eps hzε_ge) h1.le
            rw [abs_of_pos hu_pos]; linarith
          · have hu_pos : 0 < u := lt_of_lt_of_le hhε0 h1.le
            rw [abs_of_pos hu_pos]; linarith
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (inv_anti₀ hhalf_eps hu_ge) (hE_bdd u) (norm_nonneg _)
          (inv_nonneg.mpr hhalf_eps.le)
      · rw [mul_comm, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hsl_pos (mul_nonneg (inv_nonneg.mpr hhalf_eps.le) hM_nn)
    have htail_neg : ‖(∫ u in (z a_mid)..(z (-ε)), ((u : ℂ))⁻¹ * E u) -
        ∫ u in (z a)..(-(h * ε)), ((u : ℂ))⁻¹ * E u‖ ≤
          (min (h / 2) η_val * ε) * (((h / 2) * ε)⁻¹ * M) := by
      have hint0 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume (z a) (z a_mid) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦ ?_).mul
          E.continuous.continuousOn
        rw [uIcc_of_le hza_amid_lt.le] at hu
        have hu_neg : u < 0 := lt_of_le_of_lt hu.2 hzamid_neg
        exact Complex.ofReal_ne_zero.mpr hu_neg.ne
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume
          (z a_mid) (z (-ε)) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦ ?_).mul
          E.continuous.continuousOn
        rw [uIcc] at hu
        have hu_neg : u < 0 := lt_of_le_of_lt hu.2 (max_lt hzamid_neg (by linarith))
        exact Complex.ofReal_ne_zero.mpr hu_neg.ne
      have hint2 : IntervalIntegrable (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) volume
          (z (-ε)) (-(h * ε)) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine (Complex.continuous_ofReal.continuousOn.inv₀ fun u hu ↦ ?_).mul
          E.continuous.continuousOn
        rw [uIcc] at hu
        have hu_neg : u < 0 := lt_of_le_of_lt hu.2 (max_lt (by linarith) (by linarith))
        exact Complex.ofReal_ne_zero.mpr hu_neg.ne
      have hzero0 : (∫ u in (z a)..(z a_mid), ((u : ℂ))⁻¹ * E u) = 0 := by
        have hcongr : EqOn (fun u : ℝ ↦ ((u : ℂ))⁻¹ * E u) (fun _ ↦ 0)
            (uIcc (z a) (z a_mid)) := by
          intro u hu
          rw [uIcc_of_le hza_amid_lt.le] at hu
          by_cases huza : u = z a
          · subst huza; simp [hE_supp (z a) (by simp)]
          · have hoo : u ∈ Ioo (z a) (z b) :=
              ⟨lt_of_le_of_ne hu.1 (Ne.symm huza),
                lt_trans (lt_of_le_of_lt hu.2 hzamid_neg) hzb_pos⟩
            have hne0 : u ≠ 0 := (lt_of_le_of_lt hu.2 hzamid_neg).ne
            have hx_le : x_inv u ≤ a_mid := by
              by_contra hgt
              push Not at hgt
              have hx_mem := hx_mem_oo u hoo
              have hzgt : z a_mid < z (x_inv u) :=
                hz_mono ⟨ha_amid.le, by linarith [hb, hamid_a', ha'0]⟩
                  ⟨hx_mem.1.le, hx_mem.2.le⟩ hgt
              rw [hx_right u (Ioo_subset_Icc_self hoo)] at hzgt
              linarith [hu.2]
            have hF_zero : F (x_inv u) = 0 := hF0 (x_inv u) (fun hmem ↦ by linarith [hmem.1])
            simp [hE_eq u ⟨hoo, hne0⟩, hF_zero]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint0.trans hint1) hint2,
        ← intervalIntegral.integral_add_adjacent_intervals hint0 hint1, hzero0, zero_add,
        sub_add_cancel_left, norm_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ((h / 2) * ε)⁻¹ * M)
        fun u hu ↦ ?_).trans ?_
      · rw [uIoc_eq_union] at hu
        have hu_ge : (h / 2) * ε ≤ |u| := by
          rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩
          · have hu_neg : u < 0 := lt_of_le_of_lt h2 (by linarith)
            rw [abs_of_neg hu_neg]; linarith
          · have hu_neg : u < 0 := lt_of_le_of_lt h2 (by linarith)
            rw [abs_of_neg hu_neg]; linarith
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (inv_anti₀ hhalf_eps hu_ge) (hE_bdd u) (norm_nonneg _)
          (inv_nonneg.mpr hhalf_eps.le)
      · rw [mul_comm, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hsl_neg (mul_nonneg (inv_nonneg.mpr hhalf_eps.le) hM_nn)
    rw [hF_split, hE_split,
      hcov_interval (p := a_mid) (q := -ε) ha_amid (by linarith)
        (by linarith) (Or.inr (by linarith)),
      hcov_interval (p := ε) (q := b_mid) (by linarith)
        (by linarith) hbmid_b (Or.inl hε_pos)]
    have hrearr : ((∫ u in (z a_mid)..(z (-ε)), ((u : ℂ))⁻¹ * E u) +
        ∫ u in (z ε)..(z b_mid), ((u : ℂ))⁻¹ * E u) -
        ((∫ u in (z a)..(-(h * ε)), ((u : ℂ))⁻¹ * E u) +
          ∫ u in (h * ε)..(z b), ((u : ℂ))⁻¹ * E u) =
        ((∫ u in (z a_mid)..(z (-ε)), ((u : ℂ))⁻¹ * E u) -
          ∫ u in (z a)..(-(h * ε)), ((u : ℂ))⁻¹ * E u) +
        ((∫ u in (z ε)..(z b_mid), ((u : ℂ))⁻¹ * E u) -
          ∫ u in (h * ε)..(z b), ((u : ℂ))⁻¹ * E u) := by ring
    rw [dist_zero_right, hrearr]
    calc ‖((∫ u in (z a_mid)..(z (-ε)), ((u : ℂ))⁻¹ * E u) -
            ∫ u in (z a)..(-(h * ε)), ((u : ℂ))⁻¹ * E u) +
          ((∫ u in (z ε)..(z b_mid), ((u : ℂ))⁻¹ * E u) -
            ∫ u in (h * ε)..(z b), ((u : ℂ))⁻¹ * E u)‖
        ≤ ‖(∫ u in (z a_mid)..(z (-ε)), ((u : ℂ))⁻¹ * E u) -
            ∫ u in (z a)..(-(h * ε)), ((u : ℂ))⁻¹ * E u‖ +
          ‖(∫ u in (z ε)..(z b_mid), ((u : ℂ))⁻¹ * E u) -
            ∫ u in (h * ε)..(z b), ((u : ℂ))⁻¹ * E u‖ := norm_add_le _ _
      _ ≤ (min (h / 2) η_val * ε) * (((h / 2) * ε)⁻¹ * M) +
            (min (h / 2) η_val * ε) * (((h / 2) * ε)⁻¹ * M) := add_le_add htail_neg htail_pos
      _ = 4 * min (h / 2) η_val * M / h := by
          field_simp [hh_pos.ne', hε0.ne']
          ring
      _ ≤ 4 * η_val * (M + 1) / h := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = δ / 2 := by
          dsimp only [η_val]
          field_simp [hh_pos.ne']
          ring
      _ < δ := by linarith
  have hlim_E : Tendsto (fun ε : ℝ ↦ ∫ u in {u : ℝ | h * ε < |u|}, ((u : ℂ))⁻¹ * E u)
      (𝓝[>] (0 : ℝ)) (𝓝 (pvIntegral1D E)) := by
    have hmap : Tendsto (fun ε : ℝ ↦ h * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun ε : ℝ ↦ h * ε) := continuous_const.mul continuous_id
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact mul_pos hh_pos hε
    exact (tendsto_pvTruncated1D E).comp hmap
  have hlim_F : Tendsto (fun ε : ℝ ↦ ∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ * F y)
      (𝓝[>] (0 : ℝ)) (𝓝 (pvIntegral1D E)) := by
    simpa using hdiff_tendsto.add hlim_E
  exact tendsto_nhds_unique (tendsto_pvTruncated1D F) hlim_F

end ChangeOfVariable1D

end Papers.arxiv_2210_17413
