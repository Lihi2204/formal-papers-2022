module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14534.EigenfunctionPlusContour
public import Papers.arxiv_2208_14534.ModularPhi

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laplace Representation and Cauchy Contour Deformation for $a(r)$

This module formalizes the Laplace integral representation $a_{\mathrm{Laplace}}(r)$ for
$r > \sqrt{2}$ and its equivalence with the four-arc contour representation `aContour r` via
Cauchy contour deformation, from Section 2 of Daniel Lautzenheiser's *A Note on Fourier
Eigenfunctions in Four Dimensions* (`arXiv:2208.14534`), under standard Lean axioms.

## Main declarations

- `aLaplace`, `aLaplace_def`: Laplace integral representation for $r > \sqrt{2}$.
- `aLaplace_integrableOn`: integrability of the Laplace integrand on $(0, \infty)$ for
  $r > \sqrt{2}$.
- `aLaplace_eq_aContour`: equality `aLaplace r = aContour r` for $r > \sqrt{2}$ by unbounded
  rectangle deformation, triangle contour deformation, and homotopy to the unit-circle arcs.

## Source correspondence

- `modularv4.tex`, Section 2 (Laplace integral representation of
  $a(r)$ for $r > \sqrt{2}$ and Cauchy deformation to the four contour pieces).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_2208_14534

/-! ### Laplace Representation and Contour Deformation (`r > √2`) -/

/-- Laplace integral representation of $a(r)$ for $r > \sqrt{2}$:
$a(r) = -4 i \sin^2(\pi r^2 / 2) \int_0^\infty \varphi(i t) e^{-\pi r^2 t}\,dt$. -/
noncomputable def aLaplace (r : ℝ) : ℂ :=
  -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
    ∫ t in Set.Ioi (0 : ℝ), phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))

/-- Definitional unfolding of `aLaplace`. -/
lemma aLaplace_def (r : ℝ) :
    aLaplace r =
      -4 * Complex.I * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)) := by
  rfl

private lemma norm_cexp_neg_pi_r_sq_t (r t : ℝ) :
    ‖Complex.exp (-(Real.pi * (r : ℂ) ^ 2 * (t : ℂ)))‖ = Real.exp (-(Real.pi * r ^ 2 * t)) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal]

private lemma norm_cexp_pi_I_mul_r_sq (r : ℝ) (z : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * z)‖ =
      Real.exp (-Real.pi * r ^ 2 * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]

private lemma neg_four_sin_sq_eq (r : ℝ) :
    -4 * (Real.sin (Real.pi * r ^ 2 / 2) ^ 2 : ℂ) =
      Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ)) +
        Complex.exp (-(Real.pi * Complex.I * (r ^ 2 : ℝ))) - 2 := by
  have hcos : Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ)) +
      Complex.exp (-(Real.pi * Complex.I * (r ^ 2 : ℝ))) =
      2 * Complex.cos (Real.pi * (r ^ 2 : ℝ)) := by
    rw [Complex.cos]
    have h1 : Real.pi * (r ^ 2 : ℝ) * Complex.I = Real.pi * Complex.I * (r ^ 2 : ℝ) := by ring
    have h2 : -(Real.pi * (r ^ 2 : ℝ)) * Complex.I = -(Real.pi * Complex.I * (r ^ 2 : ℝ)) := by
      ring
    rw [h1, h2]; ring
  rw [hcos, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
  have hr : -4 * Real.sin (Real.pi * r ^ 2 / 2) ^ 2 = 2 * Real.cos (Real.pi * r ^ 2) - 2 := by
    conv_rhs => rw [show Real.pi * r ^ 2 = 2 * (Real.pi * r ^ 2 / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * r ^ 2 / 2)]
  exact_mod_cast hr

private lemma aLaplace_integrableOn_Ioo (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)))
      (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_I_mul_le_of_le_one
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (by fun_prop)) measurableSet_Ioo
    exact differentiableOn_phi.continuousOn.comp (by fun_prop) fun t (ht : t ∈ Set.Ioo 0 1) ↦ by
      simpa using ht.1
  refine (integrableOn_const (C := C) (by simp)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.le
  rw [norm_mul, norm_cexp_neg_pi_r_sq_t]
  have hexp1 : Real.exp (-Real.pi / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ht0.le)
  have hexp2 : Real.exp (-(Real.pi * r ^ 2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc ‖phi (Complex.I * t)‖ * Real.exp (-(Real.pi * r ^ 2 * t))
      ≤ (C * Real.exp (-Real.pi / t)) * 1 :=
        mul_le_mul (hbd t ht0 ht1) hexp2 (Real.exp_pos _).le (by positivity)
    _ ≤ C * 1 * 1 := by gcongr
    _ = C := by ring

private lemma aLaplace_integrableOn_Ioi_one {r : ℝ} (hr : Real.sqrt 2 < r) :
    IntegrableOn (fun t : ℝ ↦ phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)))
      (Set.Ioi (1 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_le_exp_of_one_le_im
  have hr2 : 2 < r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (by fun_prop)) measurableSet_Ioi
    exact differentiableOn_phi.continuousOn.comp (by fun_prop) fun t (ht : 1 < t) ↦ by
      simp; linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(Real.pi * (r ^ 2 - 2)) * t))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by nlinarith [Real.pi_pos]) 1).const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  rw [norm_mul, norm_cexp_neg_pi_r_sq_t]
  have him : 1 ≤ (Complex.I * (t : ℂ)).im := by simpa using ht.le
  have hphi := hbd (Complex.I * t) him
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul,
    zero_add, Complex.ofReal_im, mul_zero] at hphi
  calc ‖phi (Complex.I * t)‖ * Real.exp (-(Real.pi * r ^ 2 * t))
      ≤ (C * Real.exp (2 * Real.pi * t)) * Real.exp (-(Real.pi * r ^ 2 * t)) := by gcongr
    _ = C * (Real.exp (2 * Real.pi * t) * Real.exp (-(Real.pi * r ^ 2 * t))) := by ring
    _ = C * Real.exp (-(Real.pi * (r ^ 2 - 2)) * t) := by rw [← Real.exp_add]; congr 2; ring

private lemma Ioi_zero_ae_eq_Ioo_union_Ioi :
    Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
  have hset : Set.Ioi (0 : ℝ) \ {1} = Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨ht0, ht1⟩
      rcases lt_or_gt_of_ne ht1 with h | h
      · exact Or.inl ⟨ht0, h⟩
      · exact Or.inr h
    · rintro (⟨ht0, ht1⟩ | ht1)
      · exact ⟨ht0, ht1.ne⟩
      · exact ⟨lt_trans zero_lt_one ht1, ht1.ne'⟩
  rw [← hset]
  exact (MeasureTheory.sdiff_ae_eq_self.mpr (by simp)).symm

/-- Integrability of the Laplace integrand $t \mapsto \varphi(i t) e^{-\pi r^2 t}$ on $(0, \infty)$
for $r > \sqrt{2}$. -/
theorem aLaplace_integrableOn {r : ℝ} (hr : Real.sqrt 2 < r) :
    IntegrableOn (fun t : ℝ ↦ phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)))
      (Set.Ioi (0 : ℝ)) := by
  rw [integrableOn_congr_set_ae Ioi_zero_ae_eq_Ioo_union_Ioi]
  exact (aLaplace_integrableOn_Ioo r).union (aLaplace_integrableOn_Ioi_one hr)

private lemma integrableOn_phi_add_one_Ioi {r : ℝ} (hr : Real.sqrt 2 < r) :
    IntegrableOn (fun t : ℝ ↦
      phi (Complex.I * t + 1) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) (Set.Ioi (1 : ℝ)) := by
  have hdiff : IntegrableOn (fun t : ℝ ↦
      (phi (Complex.I * t + 1) - phi (Complex.I * t)) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) (Set.Ioi (1 : ℝ)) := by
    obtain ⟨C1, hC1, hbd1⟩ := norm_phi_add_one_sub_phi_le
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        (phi (Complex.I * t + 1) - phi (Complex.I * t)) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t)))
        (volume.restrict (Set.Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (ContinuousOn.sub ?_ ?_)
        (by fun_prop)) measurableSet_Ioi
      · exact differentiableOn_phi.continuousOn.comp (by fun_prop) fun t (ht : 1 < t) ↦ by
          simp; linarith
      · exact differentiableOn_phi.continuousOn.comp (by fun_prop) fun t (ht : 1 < t) ↦ by
          simp; linarith
    refine ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -Real.pi < 0) 1).const_mul
      C1).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, norm_cexp_pi_I_mul_r_sq]
    have h1 := hbd1 (Complex.I * t) (by simpa using ht.le)
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul,
      zero_add, Complex.ofReal_im, mul_zero] at h1 ⊢
    have hexp : Real.exp (-Real.pi * r ^ 2 * t) ≤ 1 := by
      rw [show -Real.pi * r ^ 2 * t = -(Real.pi * r ^ 2 * t) by ring]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc ‖phi (Complex.I * t + 1) - phi (Complex.I * t)‖ * Real.exp (-Real.pi * r ^ 2 * t)
        ≤ (C1 * Real.exp (-Real.pi * t)) * 1 :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
      _ = C1 * Real.exp (-Real.pi * t) := mul_one _
  have h0 : IntegrableOn (fun t : ℝ ↦
      phi (Complex.I * t) * Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t)))
      (Set.Ioi (1 : ℝ)) := by
    refine (aLaplace_integrableOn_Ioi_one hr).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    congr 2
    calc -(Real.pi * (r : ℂ) ^ 2 * (t : ℂ))
        = Real.pi * (Complex.I * Complex.I) * (r : ℂ) ^ 2 * (t : ℂ) := by
            rw [Complex.I_mul_I]; ring
      _ = Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I * (t : ℂ)) := by push_cast; ring
  exact (hdiff.add h0).congr_fun (fun t _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- Shifted integrand $H_{p_0, r}(z) = \varphi(z - p_0) e^{\pi i r^2 z}$ extended by $0$ at
$z = p_0$. -/
private noncomputable def phiShiftExt (p₀ : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  if z = p₀ then 0 else phi (z - p₀) * Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * z)

private lemma continuousOn_phiShiftExt (p₀ : ℂ) (hp₀ : p₀.im = 0) (r : ℝ) (S : Set ℂ)
    (hS : ∀ z ∈ S, z ≠ p₀ → 0 < z.im ∧ ‖z - p₀‖ ≤ 2 * z.im) :
    ContinuousOn (phiShiftExt p₀ r) S := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_neg_one_div_le
  intro z hz
  by_cases hzp : z = p₀
  · subst z
    rw [ContinuousWithinAt, phiShiftExt, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ : ℝ := min (1 / 2) (Real.pi / (2 * (Real.log (C / ε + 1) + 1)))
    have hlog_nn : 0 ≤ Real.log (C / ε + 1) :=
      Real.log_nonneg (by linarith [div_pos hC hε])
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ_pos, fun w hwS hdist ↦ ?_⟩
    rw [dist_zero_right]
    by_cases hwp : w = p₀
    · rw [phiShiftExt, ite_eq_left_iff.mpr (fun h ↦ (h hwp).elim), norm_zero]; exact hε
    · obtain ⟨hw_im, hw_cone⟩ := hS w hwS hwp
      have hw_norm_pos : 0 < ‖w - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwp)
      have hw_lt : ‖w - p₀‖ < δ := by simpa [dist_eq_norm] using hdist
      have hw_le_half : ‖w - p₀‖ ≤ 1 / 2 := hw_lt.le.trans (min_le_left _ _)
      have hzeta_im : (-1 / (w - p₀)).im = w.im / ‖w - p₀‖ ^ 2 := by
        rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, Complex.sub_im, hp₀, sub_zero,
          Complex.sq_norm]
        ring
      have hzeta_ge : 1 / (2 * ‖w - p₀‖) ≤ (-1 / (w - p₀)).im := by
        rw [hzeta_im, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hw_cone]
      have hzeta_ge1 : 1 ≤ (-1 / (w - p₀)).im := by
        have h1 : (1 : ℝ) ≤ 1 / (2 * ‖w - p₀‖) := by
          rw [one_le_div (by positivity)]; linarith
        exact h1.trans hzeta_ge
      have hinv : -1 / (-1 / (w - p₀)) = w - p₀ := by
        have hne : w - p₀ ≠ 0 := sub_ne_zero.mpr hwp
        field_simp [hne]
      have hphi_le : ‖phi (w - p₀)‖ ≤ C * Real.exp (-Real.pi / (2 * ‖w - p₀‖)) := by
        have h1 := hbd (-1 / (w - p₀)) hzeta_ge1
        rw [hinv] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
        have h2 : Real.pi * (1 / (2 * ‖w - p₀‖)) ≤ Real.pi * (-1 / (w - p₀)).im :=
          mul_le_mul_of_nonneg_left hzeta_ge Real.pi_pos.le
        have h3 : -Real.pi / (2 * ‖w - p₀‖) = -(Real.pi * (1 / (2 * ‖w - p₀‖))) := by ring
        linarith
      have hexp_le : Real.exp (-Real.pi * r ^ 2 * w.im) ≤ 1 := by
        rw [show -Real.pi * r ^ 2 * w.im = -(Real.pi * r ^ 2 * w.im) by ring]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hlog_lt : Real.log (C / ε + 1) < Real.pi / (2 * ‖w - p₀‖) := by
        have hlt2 : ‖w - p₀‖ < Real.pi / (2 * (Real.log (C / ε + 1) + 1)) :=
          lt_of_lt_of_le hw_lt (min_le_right _ _)
        have hmul : 2 * ‖w - p₀‖ * (Real.log (C / ε + 1) + 1) < Real.pi := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (C / ε + 1) + 1))).mp hlt2
          linarith
        have hdiv : Real.log (C / ε + 1) + 1 < Real.pi / (2 * ‖w - p₀‖) :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ‖w - p₀‖)).mpr (by linarith)
        linarith
      have hexp_lt : Real.exp (-Real.pi / (2 * ‖w - p₀‖)) < ε / C := by
        rw [show -Real.pi / (2 * ‖w - p₀‖) = -(Real.pi / (2 * ‖w - p₀‖)) by ring, Real.exp_neg]
        have h1 : C / ε + 1 < Real.exp (Real.pi / (2 * ‖w - p₀‖)) := by
          calc C / ε + 1 = Real.exp (Real.log (C / ε + 1)) :=
                (Real.exp_log (by positivity)).symm
            _ < Real.exp (Real.pi / (2 * ‖w - p₀‖)) := Real.exp_lt_exp.mpr hlog_lt
        have h2 : C / ε < Real.exp (Real.pi / (2 * ‖w - p₀‖)) := by linarith
        rw [inv_lt_comm₀ (Real.exp_pos _) (div_pos hε hC), inv_div]
        exact h2
      rw [phiShiftExt, ite_eq_right_iff.mpr (fun h ↦ (hwp h).elim), norm_mul,
        norm_cexp_pi_I_mul_r_sq]
      calc ‖phi (w - p₀)‖ * Real.exp (-Real.pi * r ^ 2 * w.im)
          ≤ (C * Real.exp (-Real.pi / (2 * ‖w - p₀‖))) * 1 :=
            mul_le_mul hphi_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (-Real.pi / (2 * ‖w - p₀‖)) := mul_one _
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hexp_lt hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
  · have hzim : 0 < (z - p₀).im := by
      rw [Complex.sub_im, hp₀, sub_zero]; exact (hS z hz hzp).1
    have hcont_at : ContinuousAt
        (fun w : ℂ ↦ phi (w - p₀) * Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * w)) z := by
      have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ phi (w - p₀)) z :=
        (differentiableAt_phi hzim).comp z (differentiableAt_id.sub (differentiableAt_const p₀))
      have hd2 : DifferentiableAt ℂ
          (fun w : ℂ ↦ Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * w)) z := by fun_prop
      exact (hd1.mul hd2).continuousAt
    refine (hcont_at.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds hzp] with w hw
    simp [phiShiftExt, hw]

private lemma differentiableAt_phiShiftExt {p₀ z : ℂ} (hp₀ : p₀.im = 0) (r : ℝ) (hz : 0 < z.im) :
    DifferentiableAt ℂ (phiShiftExt p₀ r) z := by
  have hzp : z ≠ p₀ := fun h ↦ by rw [h, hp₀] at hz; exact lt_irrefl 0 hz
  have hzim : 0 < (z - p₀).im := by rw [Complex.sub_im, hp₀, sub_zero]; exact hz
  have hd : DifferentiableAt ℂ
      (fun w : ℂ ↦ phi (w - p₀) * Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * w)) z :=
    ((differentiableAt_phi hzim).comp z (differentiableAt_id.sub (differentiableAt_const p₀))).mul
      (by fun_prop)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hzp] with w hw
  simp [phiShiftExt, hw]

private lemma integral_Ioo_zero_one_eq_integral_Ioi_half_inv (f : ℝ → ℂ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, f s =
      ∫ u in Set.Ioi (1 / 2 : ℝ), (((2 * u ^ 2)⁻¹ : ℝ) : ℂ) * f (2 * u)⁻¹ := by
  rw [integral_Ioo_zero_one_eq_integral_Ioi_one_inv]
  have h := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ ((v ^ (-2 : ℝ) : ℝ) : ℂ) * f v⁻¹) (1 / 2 : ℝ) (b := 2) zero_lt_two
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at h
  have h2 : (∫ v in Set.Ioi (1 : ℝ), ((v ^ (-2 : ℝ) : ℝ) : ℂ) * f v⁻¹) =
      (2 : ℝ) • ∫ u in Set.Ioi (1 / 2 : ℝ),
        (((2 * u) ^ (-2 : ℝ) : ℝ) : ℂ) * f (2 * u)⁻¹ := by
    rw [h, smul_smul]; norm_num
  rw [h2, Complex.real_smul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 / 2 < u) ↦ ?_
  have hu_pos : 0 < u := by linarith
  have hrpow : (2 * u) ^ (-2 : ℝ) = ((2 * u) ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow, ← mul_assoc]
  congr 1
  push_cast
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  field_simp [hu0]

private lemma unbounded_rect_phi_right {r : ℝ} (hr : Real.sqrt 2 < r) :
    Complex.I * (∫ t in Set.Ioi (1 : ℝ),
      phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1))) =
    Complex.I * (∫ t in Set.Ioi (1 : ℝ),
      phi (Complex.I * t + 1) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) -
    ∫ x in (0 : ℝ)..1,
      phi ((x : ℂ) + Complex.I - 1) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I)) := by
  have hr2 : 2 < r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  let F : ℂ → ℂ := fun z ↦ phi (z - 1) * Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * z)
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact differentiableOn_phi.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      fun z hz ↦ by
        have hz2 : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
        simp; linarith
  have hF_diff : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (1 : ℝ), DifferentiableAt ℂ F z := by
    intro z hz
    have hz2 : 1 < z.im := (Complex.mem_reProdIm.mp hz).2
    have him : 0 < (z - 1).im := by simp; linarith
    exact ((differentiableAt_phi him).comp z
      (differentiableAt_id.sub (differentiableAt_const 1))).mul (by fun_prop)
  obtain ⟨C, hC, hbd⟩ := norm_phi_le_exp_of_one_le_im
  let α : ℝ := Real.pi * (r ^ 2 - 2)
  have hα : 0 < α := by positivity
  have hF_bd : ∃ C' : ℝ, ∀ z ∈ Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ),
      ‖F z - 0 / z‖ ≤ C' / z.im ^ 2 := by
    refine ⟨C * (2 / α ^ 2), fun z hz ↦ ?_⟩
    have him : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
    have hphi := hbd (z - 1) (by simpa using him)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at hphi
    have hpow := Real.pow_div_factorial_le_exp (α * z.im) (by positivity) 2
    have hexp_le : Real.exp (-(α * z.im)) ≤ 2 / (α * z.im) ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      norm_num [Nat.factorial] at hpow
      linarith
    simp only [zero_div, sub_zero, F, norm_mul, norm_cexp_pi_I_mul_r_sq]
    calc ‖phi (z - 1)‖ * Real.exp (-Real.pi * r ^ 2 * z.im)
        ≤ (C * Real.exp (2 * Real.pi * z.im)) * Real.exp (-Real.pi * r ^ 2 * z.im) := by gcongr
      _ = C * Real.exp (-(α * z.im)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [α]; ring
      _ ≤ C * (2 / (α * z.im) ^ 2) := by gcongr
      _ = C * (2 / α ^ 2) / z.im ^ 2 := by rw [mul_pow]; field_simp
  obtain ⟨_, hrect⟩ := unbounded_rect_of_sub_const_div F 0 hF_cont hF_diff hF_bd
  have hint_orig := aLaplace_integrableOn_Ioi_one hr
  have hint1 : IntegrableOn (fun t : ℝ ↦
      phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1))) (Set.Ioi 1) := by
    have hmul : IntegrableOn (fun t : ℝ ↦
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ)) *
          (phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)))) (Set.Ioi 1) :=
      hint_orig.const_mul _
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]; congr 2
    calc Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) + -(Real.pi * (r : ℂ) ^ 2 * (t : ℂ))
        = Real.pi * (Complex.I * Complex.I) * (r : ℂ) ^ 2 * (t : ℂ) +
            Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I * (t : ℂ) + 1) := by
            push_cast; ring
  have hint2 := integrableOn_phi_add_one_Ioi hr
  have hcongr : (∫ t in Set.Ioi (1 : ℝ), F (1 + (t : ℂ) * Complex.I) - F ((t : ℂ) * Complex.I)) =
      (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1))) -
      (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t + 1) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have him : 0 < (Complex.I * (t : ℂ) + 1).im := by simp; linarith
    have hper : phi (Complex.I * (t : ℂ) - 1) = phi (Complex.I * t + 1) := by
      rw [show Complex.I * (t : ℂ) - 1 = (Complex.I * t + 1) - 2 by ring]
      exact phi_sub_two him
    dsimp only [F]
    rw [show 1 + (t : ℂ) * Complex.I - 1 = Complex.I * t by ring,
      show 1 + (t : ℂ) * Complex.I = Complex.I * t + 1 by ring,
      show (t : ℂ) * Complex.I = Complex.I * t by ring, hper]
  rw [hcongr, mul_sub] at hrect
  linear_combination hrect

private lemma unbounded_rect_phi_left {r : ℝ} (hr : Real.sqrt 2 < r) :
    Complex.I * (∫ t in Set.Ioi (1 : ℝ),
      phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1))) =
    Complex.I * (∫ t in Set.Ioi (1 : ℝ),
      phi (Complex.I * t + 1) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) +
    ∫ x in (0 : ℝ)..1,
      phi ((x : ℂ) + Complex.I) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I - 1)) := by
  have hr2 : 2 < r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  let F : ℂ → ℂ := fun z ↦ phi z * Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (z - 1))
  have hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ)) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact differentiableOn_phi.continuousOn.mono fun z hz ↦ by
      have hz2 : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
      change 0 < z.im; linarith
  have hF_diff : ∀ z ∈ Set.Ioo (0 : ℝ) 1 ×ℂ Set.Ioi (1 : ℝ), DifferentiableAt ℂ F z := by
    intro z hz
    have hz2 : 1 < z.im := (Complex.mem_reProdIm.mp hz).2
    have him : 0 < z.im := by linarith
    exact (differentiableAt_phi him).mul (by fun_prop)
  obtain ⟨C, hC, hbd⟩ := norm_phi_le_exp_of_one_le_im
  let α : ℝ := Real.pi * (r ^ 2 - 2)
  have hα : 0 < α := by positivity
  have hF_bd : ∃ C' : ℝ, ∀ z ∈ Set.uIcc (0 : ℝ) 1 ×ℂ Set.Ici (1 : ℝ),
      ‖F z - 0 / z‖ ≤ C' / z.im ^ 2 := by
    refine ⟨C * (2 / α ^ 2), fun z hz ↦ ?_⟩
    have him : 1 ≤ z.im := (Complex.mem_reProdIm.mp hz).2
    have hphi := hbd z him
    have hpow := Real.pow_div_factorial_le_exp (α * z.im) (by positivity) 2
    have hexp_le : Real.exp (-(α * z.im)) ≤ 2 / (α * z.im) ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      norm_num [Nat.factorial] at hpow
      linarith
    simp only [zero_div, sub_zero, F, norm_mul, norm_cexp_pi_I_mul_r_sq, Complex.sub_im,
      Complex.one_im]
    calc ‖phi z‖ * Real.exp (-Real.pi * r ^ 2 * z.im)
        ≤ (C * Real.exp (2 * Real.pi * z.im)) * Real.exp (-Real.pi * r ^ 2 * z.im) := by gcongr
      _ = C * Real.exp (-(α * z.im)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [α]; ring
      _ ≤ C * (2 / (α * z.im) ^ 2) := by gcongr
      _ = C * (2 / α ^ 2) / z.im ^ 2 := by rw [mul_pow]; field_simp
  obtain ⟨_, hrect⟩ := unbounded_rect_of_sub_const_div F 0 hF_cont hF_diff hF_bd
  have hint_orig := aLaplace_integrableOn_Ioi_one hr
  have hint1 : IntegrableOn (fun t : ℝ ↦
      phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1))) (Set.Ioi 1) := by
    have hmul : IntegrableOn (fun t : ℝ ↦
        Complex.exp (-(Real.pi * Complex.I * (r ^ 2 : ℝ))) *
          (phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t)))) (Set.Ioi 1) :=
      hint_orig.const_mul _
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]; congr 2
    calc -(Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ)) + -(Real.pi * (r : ℂ) ^ 2 * (t : ℂ))
        = Real.pi * (Complex.I * Complex.I) * (r : ℂ) ^ 2 * (t : ℂ) -
            Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I * (t : ℂ) - 1) := by
            push_cast; ring
  have hint2 := integrableOn_phi_add_one_Ioi hr
  have hcongr : (∫ t in Set.Ioi (1 : ℝ), F (1 + (t : ℂ) * Complex.I) - F ((t : ℂ) * Complex.I)) =
      (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t + 1) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) -
      (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1))) := by
    rw [← integral_sub hint2 hint1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F]
    rw [show 1 + (t : ℂ) * Complex.I - 1 = Complex.I * t by ring,
      show 1 + (t : ℂ) * Complex.I = Complex.I * t + 1 by ring,
      show (t : ℂ) * Complex.I = Complex.I * t by ring]
  rw [hcongr, mul_sub] at hrect
  linear_combination -hrect

private lemma right_arc_deformation (r : ℝ) :
    Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
      phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1))) -
    (∫ x in (0 : ℝ)..1,
      phi ((x : ℂ) + Complex.I - 1) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I))) =
    gaussSuperpositionSC (1 / 2) weightPlus gammaPlus ((r ^ 2 : ℝ) : ℂ) := by
  let H : ℂ → ℂ := phiShiftExt 1 r
  -- Step 1: Triangle `(1, 1 + I, I)`
  have htri_cont : ContinuousOn H ((fun p : ℝ × ℝ ↦
      (1 : ℂ) + (p.2 : ℂ) * ((1 - (p.1 : ℂ)) * ((1 + Complex.I) - 1) +
        (p.1 : ℂ) * (Complex.I - 1))) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
    refine continuousOn_phiShiftExt 1 Complex.one_im r _ ?_
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hne
    have hsub : ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
        (s : ℂ) * (Complex.I - 1))) - 1 = (-(s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    have him : ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
        (s : ℂ) * (Complex.I - 1))).im = t := by
      simp [Complex.sub_im]
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht.1
      apply hne; simp [ht0]
    refine ⟨?_, ?_⟩
    · dsimp only; rw [him]; exact ht_pos
    · dsimp only; rw [hsub, him]
      have htri := Complex.norm_le_abs_re_add_abs_im ((-(s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.neg_im, Complex.mul_im, neg_zero, zero_add, abs_neg,
        abs_of_nonneg (mul_nonneg hs.1 ht.1), abs_of_nonneg ht.1] at htri
      nlinarith [hs.2, ht.1]
  have htri_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ H ((1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
        (s : ℂ) * (Complex.I - 1))) := by
    intro s _ t ht
    refine differentiableAt_phiShiftExt Complex.one_im r ?_
    rw [show (1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((1 + Complex.I) - 1) +
      (s : ℂ) * (Complex.I - 1)) = ((1 - s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I by
      push_cast; ring]
    simpa using ht.1
  have htri := triangle_contour_eq 1 (1 + Complex.I) Complex.I H htri_cont htri_diff
  have hA : (∫ t in (0 : ℝ)..1, H (1 + (t : ℂ) * ((1 + Complex.I) - 1))) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hne : 1 + (t : ℂ) * ((1 + Complex.I) - 1) ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [ht.1]
    simp only [H, phiShiftExt, hne, ↓reduceIte]
    congr 2 <;> ring
  have hB : (Complex.I - (1 + Complex.I)) *
      (∫ s in (0 : ℝ)..1, H (1 + Complex.I + (s : ℂ) * (Complex.I - (1 + Complex.I)))) =
      -(∫ x in (0 : ℝ)..1,
        phi ((x : ℂ) + Complex.I - 1) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I))) := by
    rw [show Complex.I - (1 + Complex.I) = (-1 : ℂ) by ring, neg_one_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ H ((x : ℂ) + Complex.I)) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hsub
    rw [show (fun s : ℝ ↦ H (1 + Complex.I + (s : ℂ) * (-1))) =
      fun s : ℝ ↦ H (((1 - s : ℝ) : ℂ) + Complex.I) by ext s; push_cast; congr 1; ring, hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hne : (x : ℂ) + Complex.I ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him
    simp [H, phiShiftExt, hne]
  have hchord : Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1))) -
      (∫ x in (0 : ℝ)..1,
        phi ((x : ℂ) + Complex.I - 1) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I))) =
      (Complex.I - 1) * (∫ t in (0 : ℝ)..1, H (1 + (t : ℂ) * (Complex.I - 1))) := by
    rw [hA, hB, show (1 + Complex.I) - 1 = Complex.I by ring] at htri
    linear_combination -htri
  -- Step 2: Homotopy from chord `γ₀(s) = 1 + s (I - 1)` to circular arc `γ₁(s) = 1 - 2s/(s + I)`
  let γ₀ : ℝ → ℂ := fun s ↦ 1 + (s : ℂ) * (Complex.I - 1)
  let γ₁ : ℝ → ℂ := fun s ↦ 1 - 2 * (s : ℂ) / ((s : ℂ) + Complex.I)
  let γ₀' : ℝ → ℂ := fun _ ↦ Complex.I - 1
  let γ₁' : ℝ → ℂ := fun s ↦ -2 * Complex.I / ((s : ℂ) + Complex.I) ^ 2
  have hden_ne : ∀ s : ℝ, (s : ℂ) + Complex.I ≠ 0 := fun s h ↦ by
    have him := congrArg Complex.im h; simp at him
  have hγ₀_deriv : ∀ s : ℝ, HasDerivAt γ₀ (γ₀' s) s := fun s ↦ by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (Complex.I - 1)).const_add 1
    simpa [γ₀, γ₀'] using h1
  have hγ₁_deriv : ∀ s : ℝ, HasDerivAt γ₁ (γ₁' s) s := fun s ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ)) 2 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 : ℂ)
    have hden : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I) 1 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const Complex.I
    have hq := (hnum.div hden (hden_ne s)).const_sub 1
    convert hq using 1
    dsimp only [γ₁']
    field_simp [hden_ne s]; ring
  have hγ₀'_diff : Differentiable ℝ γ₀' := differentiable_const _
  have hγ₁'_diff : Differentiable ℝ γ₁' := by
    refine Differentiable.div (differentiable_const _) ?_ (fun s ↦ pow_ne_zero 2 (hden_ne s))
    exact ((Complex.ofRealCLM.differentiable).add (differentiable_const _)).pow 2
  have hend₀ : γ₀ 0 = γ₁ 0 := by simp [γ₀, γ₁]
  have hend₁ : γ₀ 1 = γ₁ 1 := by
    simp only [γ₀, γ₁, Complex.ofReal_one, one_mul, mul_one]
    have h1 : (1 : ℂ) + Complex.I ≠ 0 := hden_ne 1
    field_simp [h1]; ring_nf; rw [Complex.I_sq]; ring
  have hcone_hom : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let z := (1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s
      z ≠ 1 → 0 < z.im ∧ ‖z - 1‖ ≤ 2 * z.im := by
    intro τ hτ s hs z hne
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs.1
      apply hne; simp [z, γ₀, γ₁, hs0]
    let w : ℂ := (1 - (τ : ℂ)) * (Complex.I - 1) + (τ : ℂ) * (-2 / ((s : ℂ) + Complex.I))
    have hz_sub : z - 1 = (s : ℂ) * w := by
      dsimp only [z, w, γ₀, γ₁]; ring
    have hnormSq : Complex.normSq ((s : ℂ) + Complex.I) = s ^ 2 + 1 := by
      rw [Complex.normSq_apply]; simp; ring
    have hinv_im : (-2 / ((s : ℂ) + Complex.I)).im = 2 / (s ^ 2 + 1) := by
      rw [show -2 / ((s : ℂ) + Complex.I) = (-2 : ℂ) * ((s : ℂ) + Complex.I)⁻¹ by ring,
        Complex.mul_im, Complex.inv_im, hnormSq]
      simp; ring
    have hw_im : 1 ≤ w.im := by
      have him_eq : w.im = (1 - τ) + τ * (2 / (s ^ 2 + 1)) := by
        dsimp only [w]
        rw [Complex.add_im, Complex.mul_im, Complex.mul_im, hinv_im]
        simp
      have hge1 : 1 ≤ 2 / (s ^ 2 + 1) := by
        rw [one_le_div (by positivity)]; nlinarith [hs.2]
      rw [him_eq]; nlinarith [hτ.1]
    have hw_norm : ‖w‖ ≤ 2 := by
      have h1 : ‖Complex.I - 1‖ ≤ 2 := by
        have hsq : ‖Complex.I - 1‖ ^ 2 = 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
        nlinarith [norm_nonneg (Complex.I - 1)]
      have h2 : ‖-2 / ((s : ℂ) + Complex.I)‖ ≤ 2 := by
        rw [norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_def, hnormSq]
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (s ^ 2 + 1) := Real.one_le_sqrt.mpr (by nlinarith)
        linarith
      calc ‖w‖ ≤ ‖(1 - (τ : ℂ)) * (Complex.I - 1)‖ + ‖(τ : ℂ) * (-2 / ((s : ℂ) + Complex.I))‖ :=
            norm_add_le _ _
        _ = (1 - τ) * ‖Complex.I - 1‖ + τ * ‖-2 / ((s : ℂ) + Complex.I)‖ := by
            rw [norm_mul, norm_mul, show (1 - (τ : ℂ)) = ((1 - τ : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [hτ.2]),
              Real.norm_of_nonneg hτ.1]
        _ ≤ (1 - τ) * 2 + τ * 2 := by
            have ha : (1 - τ) * ‖Complex.I - 1‖ ≤ (1 - τ) * 2 :=
              mul_le_mul_of_nonneg_left h1 (by linarith [hτ.2])
            have hb : τ * ‖-2 / ((s : ℂ) + Complex.I)‖ ≤ τ * 2 :=
              mul_le_mul_of_nonneg_left h2 hτ.1
            linarith
        _ = 2 := by ring
    have hz_im : z.im = s * w.im := by
      have := congrArg Complex.im hz_sub
      simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at this
      exact this
    refine ⟨by rw [hz_im]; positivity, ?_⟩
    rw [hz_sub, hz_im, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith
  have hhom_cont : ContinuousOn H ((fun p : ℝ × ℝ ↦
      (1 - (p.1 : ℂ)) * γ₀ p.2 + (p.1 : ℂ) * γ₁ p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
    refine continuousOn_phiShiftExt 1 Complex.one_im r _ ?_
    rintro _ ⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩ hne
    exact hcone_hom τ hτ s hs hne
  have hhom_diff : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ H ((1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s) := by
    intro τ hτ s hs
    refine differentiableAt_phiShiftExt Complex.one_im r ?_
    have hne : (1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s ≠ 1 := by
      intro h0
      have him_eq : ((1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s).im =
          s * ((1 - τ) + τ * (2 / (s ^ 2 + 1))) := by
        have hnormSq : Complex.normSq ((s : ℂ) + Complex.I) = s ^ 2 + 1 := by
          rw [Complex.normSq_apply]; simp; ring
        have hinv_im : (-2 / ((s : ℂ) + Complex.I)).im = 2 / (s ^ 2 + 1) := by
          rw [show -2 / ((s : ℂ) + Complex.I) = (-2 : ℂ) * ((s : ℂ) + Complex.I)⁻¹ by ring,
            Complex.mul_im, Complex.inv_im, hnormSq]; simp; ring
        have hsub : (1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s - 1 =
            (s : ℂ) * ((1 - (τ : ℂ)) * (Complex.I - 1) +
              (τ : ℂ) * (-2 / ((s : ℂ) + Complex.I))) := by
          dsimp only [γ₀, γ₁]; ring
        have := congrArg Complex.im hsub
        simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, hinv_im] at this
        simpa using this
      have him0 : ((1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s).im = 0 := by rw [h0]; simp
      have hpos : 0 < s * ((1 - τ) + τ * (2 / (s ^ 2 + 1))) := by
        have hτ0 : 0 < τ := hτ.1
        have hpos1 : 0 < 1 - τ := sub_pos.mpr hτ.2
        have hpos2 : 0 ≤ τ * (2 / (s ^ 2 + 1)) := by positivity
        exact mul_pos hs.1 (by linarith)
      linarith
    exact (hcone_hom τ ⟨hτ.1.le, hτ.2.le⟩ s ⟨hs.1.le, hs.2.le⟩ hne).1
  have hhom := homotopy_contour_eq γ₀ γ₁ γ₀' γ₁' H hγ₀_deriv hγ₁_deriv hγ₀'_diff hγ₁'_diff
    hend₀ hend₁ hhom_cont hhom_diff
  rw [hchord]
  have hγ₀_int : (Complex.I - 1) * (∫ t in (0 : ℝ)..1, H (1 + (t : ℂ) * (Complex.I - 1))) =
      ∫ t in (0 : ℝ)..1, H (γ₀ t) * γ₀' t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [γ₀, γ₀']; ring
  rw [hγ₀_int, ← hhom, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_zero_one_eq_integral_Ioi_half_inv, gaussSuperpositionSC_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 / 2 < u) ↦ ?_
  have hu_pos : 0 < u := by linarith
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hhalf_ne : (1 / 2 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have harg : γ₁ (2 * u)⁻¹ = gammaPlus u := by
    dsimp only [γ₁]
    rw [gammaPlus_def, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hne : ((2 : ℂ) * (u : ℂ))⁻¹ + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
      have hre0 : (((2 : ℂ) * (u : ℂ))⁻¹).im = 0 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
          Complex.ofReal_im]
      linarith
    field_simp [hu0, hhalf_ne, hne]
  have hne1 : γ₁ (2 * u)⁻¹ ≠ 1 := by
    rw [harg, gammaPlus_def]
    intro h
    have : (1 : ℂ) / (1 / 2 + Complex.I * u) = 0 := by linear_combination -h
    exact (div_ne_zero one_ne_zero hhalf_ne) this
  have hjac : (((2 * u ^ 2)⁻¹ : ℝ) : ℂ) * γ₁' (2 * u)⁻¹ =
      -(Complex.I / (1 / 2 + Complex.I * u) ^ 2) := by
    dsimp only [γ₁']
    push_cast
    have hne : ((2 : ℂ) * (u : ℂ))⁻¹ + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp at him
    field_simp [hu0, hhalf_ne, hne]
  dsimp only [H]
  rw [phiShiftExt, ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim), harg, weightPlus_def,
    show gammaPlus u - 1 = -1 / (1 / 2 + Complex.I * u) by rw [gammaPlus_def]; ring]
  calc (((2 * u ^ 2)⁻¹ : ℝ) : ℂ) *
        (phi (-1 / (1 / 2 + Complex.I * u)) *
          Complex.exp (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaPlus u) * γ₁' (2 * u)⁻¹)
      = phi (-1 / (1 / 2 + Complex.I * u)) *
          ((((2 * u ^ 2)⁻¹ : ℝ) : ℂ) * γ₁' (2 * u)⁻¹) *
          Complex.exp (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaPlus u) := by ring
    _ = -phi (-1 / (1 / 2 + Complex.I * u)) * (Complex.I / (1 / 2 + Complex.I * u) ^ 2) *
          Complex.exp (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaPlus u) := by
        rw [hjac]; ring

private lemma left_arc_deformation (r : ℝ) :
    Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
      phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1))) +
    (∫ x in (0 : ℝ)..1,
      phi ((x : ℂ) + Complex.I) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I - 1))) =
    gaussSuperpositionSC (1 / 2) weightMinus gammaMinus ((r ^ 2 : ℝ) : ℂ) := by
  let H : ℂ → ℂ := phiShiftExt (-1) r
  -- Step 1: Triangle `(-1, -1 + I, I)`
  have htri_cont : ContinuousOn H ((fun p : ℝ × ℝ ↦
      (-1 : ℂ) + (p.2 : ℂ) * ((1 - (p.1 : ℂ)) * ((-1 + Complex.I) - (-1)) +
        (p.1 : ℂ) * (Complex.I - (-1)))) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
    refine continuousOn_phiShiftExt (-1) (by simp) r _ ?_
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hne
    have hsub : ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
        (s : ℂ) * (Complex.I - (-1)))) - (-1) = ((s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; ring
    have him : ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
        (s : ℂ) * (Complex.I - (-1)))).im = t := by
      simp [Complex.sub_im]
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht.1
      apply hne; simp [ht0]
    refine ⟨?_, ?_⟩
    · dsimp only; rw [him]; exact ht_pos
    · dsimp only; rw [hsub, him]
      have htri := Complex.norm_le_abs_re_add_abs_im (((s * t : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, abs_of_nonneg (mul_nonneg hs.1 ht.1),
        abs_of_nonneg ht.1] at htri
      nlinarith [hs.2, ht.1]
  have htri_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ H ((-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
        (s : ℂ) * (Complex.I - (-1)))) := by
    intro s _ t ht
    refine differentiableAt_phiShiftExt (by simp) r ?_
    rw [show (-1 : ℂ) + (t : ℂ) * ((1 - (s : ℂ)) * ((-1 + Complex.I) - (-1)) +
      (s : ℂ) * (Complex.I - (-1))) = ((s * t - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I by
      push_cast; ring]
    simpa using ht.1
  have htri := triangle_contour_eq (-1) (-1 + Complex.I) Complex.I H htri_cont htri_diff
  have hA : (∫ t in (0 : ℝ)..1, H (-1 + (t : ℂ) * ((-1 + Complex.I) - (-1)))) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hne : -1 + (t : ℂ) * ((-1 + Complex.I) - (-1)) ≠ -1 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [ht.1]
    simp only [H, phiShiftExt, hne, ↓reduceIte]
    congr 2 <;> ring
  have hB : (Complex.I - (-1 + Complex.I)) *
      (∫ s in (0 : ℝ)..1, H (-1 + Complex.I + (s : ℂ) * (Complex.I - (-1 + Complex.I)))) =
      ∫ x in (0 : ℝ)..1,
        phi ((x : ℂ) + Complex.I) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I - 1)) := by
    rw [show Complex.I - (-1 + Complex.I) = (1 : ℂ) by ring, one_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hne : -1 + Complex.I + (x : ℂ) * 1 ≠ -1 := fun h ↦ by
      have him := congrArg Complex.im h; simp at him
    simp only [H, phiShiftExt, hne, ↓reduceIte]
    congr 2 <;> ring
  have hchord : Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1))) +
      (∫ x in (0 : ℝ)..1,
        phi ((x : ℂ) + Complex.I) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * ((x : ℂ) + Complex.I - 1))) =
      (Complex.I + 1) * (∫ t in (0 : ℝ)..1, H (-1 + (t : ℂ) * (Complex.I + 1))) := by
    rw [hA, hB, show (-1 + Complex.I) - (-1) = Complex.I by ring,
      show Complex.I - (-1) = Complex.I + 1 by ring] at htri
    linear_combination -htri
  -- Step 2: Homotopy from chord `γ₀(s) = -1 + s (I + 1)` to arc `γ₁(s) = -1 - 2s/(-s + I)`
  let γ₀ : ℝ → ℂ := fun s ↦ -1 + (s : ℂ) * (Complex.I + 1)
  let γ₁ : ℝ → ℂ := fun s ↦ -1 - 2 * (s : ℂ) / (-(s : ℂ) + Complex.I)
  let γ₀' : ℝ → ℂ := fun _ ↦ Complex.I + 1
  let γ₁' : ℝ → ℂ := fun s ↦ -2 * Complex.I / (-(s : ℂ) + Complex.I) ^ 2
  have hden_ne : ∀ s : ℝ, -(s : ℂ) + Complex.I ≠ 0 := fun s h ↦ by
    have him := congrArg Complex.im h; simp at him
  have hγ₀_deriv : ∀ s : ℝ, HasDerivAt γ₀ (γ₀' s) s := fun s ↦ by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (Complex.I + 1)).const_add (-1)
    simpa [γ₀, γ₀'] using h1
  have hγ₁_deriv : ∀ s : ℝ, HasDerivAt γ₁ (γ₁' s) s := fun s ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ)) 2 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 : ℂ)
    have hden : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) + Complex.I) (-1) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).neg.add_const Complex.I
    have hq := (hnum.div hden (hden_ne s)).const_sub (-1)
    convert hq using 1
    dsimp only [γ₁']
    field_simp [hden_ne s]; ring
  have hγ₀'_diff : Differentiable ℝ γ₀' := differentiable_const _
  have hγ₁'_diff : Differentiable ℝ γ₁' := by
    refine Differentiable.div (differentiable_const _) ?_ (fun s ↦ pow_ne_zero 2 (hden_ne s))
    exact ((Complex.ofRealCLM.differentiable).neg.add (differentiable_const _)).pow 2
  have hend₀ : γ₀ 0 = γ₁ 0 := by simp [γ₀, γ₁]
  have hend₁ : γ₀ 1 = γ₁ 1 := by
    simp only [γ₀, γ₁, Complex.ofReal_one, one_mul, mul_one]
    have h1 : -(1 : ℂ) + Complex.I ≠ 0 := hden_ne 1
    field_simp [h1]; ring_nf; rw [Complex.I_sq]; ring
  have hcone_hom : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let z := (1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s
      z ≠ -1 → 0 < z.im ∧ ‖z - (-1)‖ ≤ 2 * z.im := by
    intro τ hτ s hs z hne
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs.1
      apply hne; simp [z, γ₀, γ₁, hs0]; ring
    let w : ℂ := (1 - (τ : ℂ)) * (Complex.I + 1) + (τ : ℂ) * (-2 / (-(s : ℂ) + Complex.I))
    have hz_sub : z - (-1) = (s : ℂ) * w := by
      dsimp only [z, w, γ₀, γ₁]; ring
    have hnormSq : Complex.normSq (-(s : ℂ) + Complex.I) = s ^ 2 + 1 := by
      rw [Complex.normSq_apply]; simp; ring
    have hinv_im : (-2 / (-(s : ℂ) + Complex.I)).im = 2 / (s ^ 2 + 1) := by
      rw [show -2 / (-(s : ℂ) + Complex.I) = (-2 : ℂ) * (-(s : ℂ) + Complex.I)⁻¹ by ring,
        Complex.mul_im, Complex.inv_im, hnormSq]
      simp; ring
    have hw_im : 1 ≤ w.im := by
      have him_eq : w.im = (1 - τ) + τ * (2 / (s ^ 2 + 1)) := by
        dsimp only [w]
        rw [Complex.add_im, Complex.mul_im, Complex.mul_im, hinv_im]
        simp
      have hge1 : 1 ≤ 2 / (s ^ 2 + 1) := by
        rw [one_le_div (by positivity)]; nlinarith [hs.2]
      rw [him_eq]; nlinarith [hτ.1]
    have hw_norm : ‖w‖ ≤ 2 := by
      have h1 : ‖Complex.I + 1‖ ≤ 2 := by
        have hsq : ‖Complex.I + 1‖ ^ 2 = 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
        nlinarith [norm_nonneg (Complex.I + 1)]
      have h2 : ‖-2 / (-(s : ℂ) + Complex.I)‖ ≤ 2 := by
        rw [norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_def, hnormSq]
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (s ^ 2 + 1) := Real.one_le_sqrt.mpr (by nlinarith)
        linarith
      calc ‖w‖ ≤ ‖(1 - (τ : ℂ)) * (Complex.I + 1)‖ + ‖(τ : ℂ) * (-2 / (-(s : ℂ) + Complex.I))‖ :=
            norm_add_le _ _
        _ = (1 - τ) * ‖Complex.I + 1‖ + τ * ‖-2 / (-(s : ℂ) + Complex.I)‖ := by
            rw [norm_mul, norm_mul, show (1 - (τ : ℂ)) = ((1 - τ : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [hτ.2]),
              Real.norm_of_nonneg hτ.1]
        _ ≤ (1 - τ) * 2 + τ * 2 := by
            have ha : (1 - τ) * ‖Complex.I + 1‖ ≤ (1 - τ) * 2 :=
              mul_le_mul_of_nonneg_left h1 (by linarith [hτ.2])
            have hb : τ * ‖-2 / (-(s : ℂ) + Complex.I)‖ ≤ τ * 2 :=
              mul_le_mul_of_nonneg_left h2 hτ.1
            linarith
        _ = 2 := by ring
    have hz_im : z.im = s * w.im := by
      have := congrArg Complex.im hz_sub
      simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, sub_zero,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
      exact this
    refine ⟨by rw [hz_im]; positivity, ?_⟩
    rw [hz_sub, hz_im, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith
  have hhom_cont : ContinuousOn H ((fun p : ℝ × ℝ ↦
      (1 - (p.1 : ℂ)) * γ₀ p.2 + (p.1 : ℂ) * γ₁ p.2) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
    refine continuousOn_phiShiftExt (-1) (by simp) r _ ?_
    rintro _ ⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩ hne
    exact hcone_hom τ hτ s hs hne
  have hhom_diff : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ H ((1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s) := by
    intro τ hτ s hs
    refine differentiableAt_phiShiftExt (by simp) r ?_
    have hne : (1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s ≠ -1 := by
      intro h0
      have him_eq : ((1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s).im =
          s * ((1 - τ) + τ * (2 / (s ^ 2 + 1))) := by
        have hnormSq : Complex.normSq (-(s : ℂ) + Complex.I) = s ^ 2 + 1 := by
          rw [Complex.normSq_apply]; simp; ring
        have hinv_im : (-2 / (-(s : ℂ) + Complex.I)).im = 2 / (s ^ 2 + 1) := by
          rw [show -2 / (-(s : ℂ) + Complex.I) = (-2 : ℂ) * (-(s : ℂ) + Complex.I)⁻¹ by ring,
            Complex.mul_im, Complex.inv_im, hnormSq]; simp; ring
        have hsub : (1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s - (-1) =
            (s : ℂ) * ((1 - (τ : ℂ)) * (Complex.I + 1) +
              (τ : ℂ) * (-2 / (-(s : ℂ) + Complex.I))) := by
          dsimp only [γ₀, γ₁]; ring
        have := congrArg Complex.im hsub
        simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, sub_zero,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, hinv_im] at this
        simpa using this
      have him0 : ((1 - (τ : ℂ)) * γ₀ s + (τ : ℂ) * γ₁ s).im = 0 := by rw [h0]; simp
      have hpos : 0 < s * ((1 - τ) + τ * (2 / (s ^ 2 + 1))) := by
        have hτ0 : 0 < τ := hτ.1
        have hpos1 : 0 < 1 - τ := sub_pos.mpr hτ.2
        have hpos2 : 0 ≤ τ * (2 / (s ^ 2 + 1)) := by positivity
        exact mul_pos hs.1 (by linarith)
      linarith
    exact (hcone_hom τ ⟨hτ.1.le, hτ.2.le⟩ s ⟨hs.1.le, hs.2.le⟩ hne).1
  have hhom := homotopy_contour_eq γ₀ γ₁ γ₀' γ₁' H hγ₀_deriv hγ₁_deriv hγ₀'_diff hγ₁'_diff
    hend₀ hend₁ hhom_cont hhom_diff
  rw [hchord]
  have hγ₀_int : (Complex.I + 1) * (∫ t in (0 : ℝ)..1, H (-1 + (t : ℂ) * (Complex.I + 1))) =
      ∫ t in (0 : ℝ)..1, H (γ₀ t) * γ₀' t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [γ₀, γ₀']; ring
  rw [hγ₀_int, ← hhom, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_zero_one_eq_integral_Ioi_half_inv, gaussSuperpositionSC_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 / 2 < u) ↦ ?_
  have hu_pos : 0 < u := by linarith
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hhalf_ne : (-(1 / 2) : ℂ) + Complex.I * (u : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have harg : γ₁ (2 * u)⁻¹ = gammaMinus u := by
    dsimp only [γ₁]
    rw [gammaMinus_def, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hne : -((2 : ℂ) * (u : ℂ))⁻¹ + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp at him
    field_simp [hu0, hhalf_ne, hne]
  have hne1 : γ₁ (2 * u)⁻¹ ≠ -1 := by
    rw [harg, gammaMinus_def]
    intro h
    have : (1 : ℂ) / (-(1 / 2) + Complex.I * u) = 0 := by linear_combination -h
    exact (div_ne_zero one_ne_zero hhalf_ne) this
  have hjac : (((2 * u ^ 2)⁻¹ : ℝ) : ℂ) * γ₁' (2 * u)⁻¹ =
      -(Complex.I / (-(1 / 2) + Complex.I * u) ^ 2) := by
    dsimp only [γ₁']
    push_cast
    have hne : -((2 : ℂ) * (u : ℂ))⁻¹ + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp at him
    field_simp [hu0, hhalf_ne, hne]
  dsimp only [H]
  rw [phiShiftExt, ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim), harg, weightMinus_def,
    show gammaMinus u - (-1) = -1 / (-(1 / 2) + Complex.I * u) by rw [gammaMinus_def]; ring]
  calc (((2 * u ^ 2)⁻¹ : ℝ) : ℂ) *
        (phi (-1 / (-(1 / 2) + Complex.I * u)) *
          Complex.exp (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaMinus u) * γ₁' (2 * u)⁻¹)
      = phi (-1 / (-(1 / 2) + Complex.I * u)) *
          ((((2 * u ^ 2)⁻¹ : ℝ) : ℂ) * γ₁' (2 * u)⁻¹) *
          Complex.exp (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaMinus u) := by ring
    _ = -phi (-1 / (-(1 / 2) + Complex.I * u)) * (Complex.I / (-(1 / 2) + Complex.I * u) ^ 2) *
          Complex.exp (Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * gammaMinus u) := by
        rw [hjac]; ring

/-- For $r > \sqrt{2}$, the Laplace representation `aLaplace r` equals the four-arc contour
integral representation `aContour r`, proved via Cauchy contour deformation. -/
theorem aLaplace_eq_aContour {r : ℝ} (hr : Real.sqrt 2 < r) : aLaplace r = aContour r := by
  have hint_Ioo := aLaplace_integrableOn_Ioo r
  have hint_Ioi := aLaplace_integrableOn_Ioi_one hr
  have hsplit_main : (∫ t in Set.Ioi (0 : ℝ),
      phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
      (∫ t in Set.Ioo (0 : ℝ) 1, phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) +
      (∫ t in Set.Ioi (1 : ℝ), phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) := by
    rw [setIntegral_congr_set Ioi_zero_ae_eq_Ioo_union_Ioi]
    exact setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2.le ht2)
      measurableSet_Ioi hint_Ioo hint_Ioi
  have hexp_shift : ∀ (w : ℂ) (t : ℝ),
      Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * w) *
        (phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
      phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + w)) := by
    intro w t
    rw [mul_left_comm, ← Complex.exp_add]; congr 2
    calc Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * w + -(Real.pi * (r : ℂ) ^ 2 * (t : ℂ))
        = Real.pi * (Complex.I * Complex.I) * (r : ℂ) ^ 2 * (t : ℂ) +
            Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * w := by rw [Complex.I_mul_I]; ring
      _ = Real.pi * Complex.I * ((r ^ 2 : ℝ) : ℂ) * (Complex.I * (t : ℂ) + w) := by
            push_cast; ring
  have hpull : ∀ (S : Set ℝ) (w : ℂ),
      Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * w) *
        (∫ t in S, phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) =
      ∫ t in S, phi (Complex.I * t) *
        Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + w)) := by
    intro S w
    rw [← integral_const_mul]
    congr 1; ext t; exact hexp_shift w t
  have haL_expand : aLaplace r =
      Complex.I * (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1))) +
      Complex.I * (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1))) -
      2 * Complex.I * (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) +
      Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t + 1))) +
      Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t - 1))) -
      2 * Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) := by
    rw [aLaplace_def]
    have hsin := neg_four_sin_sq_eq r
    have h1 := hpull (Set.Ioi 1) 1
    have h2 := hpull (Set.Ioi 1) (-1)
    have h3 := hpull (Set.Ioi 1) 0
    have h4 := hpull (Set.Ioo 0 1) 1
    have h5 := hpull (Set.Ioo 0 1) (-1)
    have h6 := hpull (Set.Ioo 0 1) 0
    simp only [mul_one, mul_neg, mul_zero, Complex.exp_zero, one_mul, add_zero,
      ← sub_eq_add_neg] at h1 h2 h3 h4 h5 h6
    rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, hsplit_main]
    linear_combination Complex.I *
      ((∫ t in Set.Ioo (0 : ℝ) 1, phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) +
        ∫ t in Set.Ioi (1 : ℝ), phi (Complex.I * t) * Complex.exp (-(Real.pi * r ^ 2 * t))) * hsin
  have hpiece1 :
      2 * Complex.I * (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t + 1) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) -
      2 * Complex.I * (∫ t in Set.Ioi (1 : ℝ),
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t))) =
      gaussSuperpositionSC 1 weight1 gamma1 ((r ^ 2 : ℝ) : ℂ) := by
    have h0 : IntegrableOn (fun t : ℝ ↦
        phi (Complex.I * t) * Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t)))
        (Set.Ioi 1) := by
      refine hint_Ioi.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      simpa using hexp_shift 0 t
    have h1 := integrableOn_phi_add_one_Ioi hr
    rw [← mul_sub, ← integral_sub h1 h0, ← integral_const_mul, gaussSuperpositionSC_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [weight1_def, gamma1_def]; ring
  have hpiece0 :
      -(2 * Complex.I * (∫ t in Set.Ioo (0 : ℝ) 1,
        phi (Complex.I * t) *
          Complex.exp (Real.pi * Complex.I * (r ^ 2 : ℝ) * (Complex.I * t)))) =
      gaussSuperpositionSC 1 weight0 gamma0 ((r ^ 2 : ℝ) : ℂ) := by
    rw [integral_Ioo_zero_one_eq_integral_Ioi_one_inv, ← neg_mul, ← integral_const_mul,
      gaussSuperpositionSC_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    have hrpow : ((u ^ (-2 : ℝ) : ℝ) : ℂ) = 1 / (u : ℂ) ^ 2 := by
      rw [Real.rpow_neg hu_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      push_cast; rw [one_div]
    rw [weight0_def, gamma0_def, hrpow, Complex.ofReal_inv,
      show Complex.I * (u : ℂ)⁻¹ = Complex.I / (u : ℂ) by rw [div_eq_mul_inv]]
    ring
  rw [aContour_def, aContourSC_def, haL_expand, unbounded_rect_phi_right hr,
    unbounded_rect_phi_left hr]
  linear_combination hpiece1 + hpiece0 + right_arc_deformation r + left_arc_deformation r

end Papers.arxiv_2208_14534
