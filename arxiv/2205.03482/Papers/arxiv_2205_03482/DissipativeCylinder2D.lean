module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v1), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import Papers.arxiv_2205_03482.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2205_03482.Cylinder2D
import Papers.arxiv_2205_03482.StreamlinesAnd3D

/-!
# Dissipative 2D Cylinder Poynting Streamlines, Bendixson Exclusion, and Center Perturbation

This module formalizes the dissipative-cylinder analysis in Section 3.2 (line 325) of
`arXiv:2205.03482v1` (M. I. Tribelsky and B. Y. Rubinstein, *Nature of the Poynting Vector Field
Singularities in Resonant Light Scattering by Nanoparticles*, *Nanomaterials* 2022, 12(11), 1878)
under standard Lean axioms:

1. **Bendixson–Green exclusion of closed streamlines**: for any $C^1$ TE or TM cylinder Maxwell
   field on a planar open domain $U \subseteq \mathbb{C}$ with $k > 0$, $\mu = 1$, and
   $\mathrm{Im}\,\varepsilon \neq 0$, no simple closed absolutely continuous curve $\gamma$ with
   filled hull in $U$ whose interior contains at least one point with $\mathbf{E} \neq 0$ can be
   tangent almost everywhere to the planar Poynting field (in particular permitting $\mathbf{E}$ to
   vanish at isolated TM E-field-induced singularities inside the loop).
2. **Linearized center-to-focus perturbation (non-vanishing $\mathbf{E}$)**: at any singularity
   $p_0$ with negative planar discriminant and $\mathbf{E}(\mathrm{embedXY}\,p_0) \neq 0$ (such as
   TE H-field-induced centers), dissipation forces $\mathrm{tr}(J) = -k\,\mathrm{Im}\,\varepsilon\,
   \|\mathbf{E}\|^2 \neq 0$, turning the singularity into a linear planar focus.
3. **Dissipative TM E-field-induced linear center sharpness**: when $\mathbf{E}(\mathrm{embedXY}\,
   p_0) = 0$ in a dissipative 2D TM field, the linearized Poynting Jacobian can remain a traceless
   planar center (`IsPlanarCenter` and `¬ IsPlanarFocus`), while
   `no_closed_streamline_of_dissipative_cylinder` still forbids every simple closed streamline
   loop globally in $\mathbb{R}^2$.

## Source correspondence

- `nanomaterials.tex`:
  - Section 3.2, dissipative cylinder discussion (line 325):
    `no_closed_streamline_of_dissipative_cylinder`,
    `dissipative_perturbation_center_to_focus`,
    `dissipative_tm_eFieldInduced_linear_center`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped Topology

/-! ### 1. Local Calculus Helpers -/

private def coordCLM3 (j : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private lemma coordCLM3_apply (j : Fin 3) (r : Euclid3) : coordCLM3 j r = r j := rfl

private lemma coordCLM3_single (j i : Fin 3) :
    coordCLM3 j (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> simp [coordCLM3]

private def embedXYCLM : Euclid2 →L[ℝ] Euclid3 :=
  (EuclideanSpace.proj 0 : Euclid2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1 : Euclid2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

private lemma embedXYCLM_eq (p : Euclid2) : embedXYCLM p = embedXY p := by
  ext i; fin_cases i <;> simp [embedXYCLM]

private def complexToEuclid2CLM : ℂ →L[ℝ] Euclid2 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

private lemma complexToEuclid2CLM_apply (z : ℂ) :
    complexToEuclid2CLM z = WithLp.toLp 2 ![z.re, z.im] := by
  ext i; fin_cases i <;> simp [complexToEuclid2CLM]

private lemma complexToEuclid2CLM_one :
    complexToEuclid2CLM 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [complexToEuclid2CLM]

private lemma complexToEuclid2CLM_I :
    complexToEuclid2CLM Complex.I = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [complexToEuclid2CLM]

private lemma partialDerivComplex_const (j : Fin 3) (c : ℂ) (r : Euclid3) :
    partialDerivComplex j (fun _ ↦ c) r = 0 := by
  simp [partialDerivComplex_apply]

private lemma partialDerivComplex_add_at {f g : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ f q + g q) r =
      partialDerivComplex j f r + partialDerivComplex j g r := by
  rw [partialDerivComplex_apply, fderiv_fun_add hf hg]
  rfl

private lemma partialDerivComplex_const_mul_at (c : ℂ) {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ c * f q) r = c * partialDerivComplex j f r := by
  rw [partialDerivComplex_apply, fderiv_const_mul hf]
  rfl

private lemma div3D_poyntingField_of_maxwell {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C}
    {U : Set Euclid3} (hU : IsOpen U) (hMax : IsMonochromaticMaxwell k ε μ E H U)
    {r : Euclid3} (hr : r ∈ U) :
    div3D (poyntingField E H) r =
      -k * μ.im * ‖H r‖ ^ 2 - k * ε.im * ‖E r‖ ^ 2 := by
  rw [div3D_poyntingField_eq hU hMax hr]; ring

/-! ### 2. Dissipative Closed-Loop Ban and Linearized Center Perturbation -/

/-- **No closed streamlines in a dissipative cylinder**: for any TE or TM monochromatic Maxwell
field on the cylinder over an open planar region $U \subseteq \mathbb{C}$ with $0 < k$, $\mu = 1$,
and $\mathrm{Im}\,\varepsilon \neq 0$, no simple closed absolutely continuous planar curve $\gamma$
whose filled hull lies in $U$ and whose interior contains at least one point with
$\mathbf{E} \neq 0$ is tangent almost everywhere to the planar Poynting field (allowing
$\mathbf{E}$ to vanish at isolated TM singularities inside the loop). -/
theorem no_closed_streamline_of_dissipative_cylinder
    {U : Set ℂ} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hk : 0 < k) (hε : ε.im ≠ 0)
    (hPol : IsCylinderTEField E H ∨ IsCylinderTMField E H)
    (hMax : IsMonochromaticMaxwell k ε 1 E H {r : Euclid3 | (⟨r 0, r 1⟩ : ℂ) ∈ U})
    (hE_ne : ∃ z ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
      E (WithLp.toLp 2 ![z.re, z.im, 0]) ≠ 0)
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hregion : filledHull (γ '' uIcc a b) ⊆ U) :
    let X : ℂ → ℝ := fun z ↦
      planarSliceField (poyntingField E H) (WithLp.toLp 2 ![z.re, z.im]) 0
    let Y : ℂ → ℝ := fun z ↦
      planarSliceField (poyntingField E H) (WithLp.toLp 2 ![z.re, z.im]) 1
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) := by
  intro X Y
  let cylU : Set Euclid3 := {r : Euclid3 | (⟨r 0, r 1⟩ : ℂ) ∈ U}
  have hcyl_open : IsOpen cylU := by
    have hcont : Continuous (fun r : Euclid3 ↦ (⟨r 0, r 1⟩ : ℂ)) := by
      rw [show (fun r : Euclid3 ↦ (⟨r 0, r 1⟩ : ℂ)) =
          fun r ↦ (r 0 : ℂ) + (r 1 : ℂ) * Complex.I by
            funext r; apply Complex.ext <;> simp]
      exact (Complex.continuous_ofReal.comp (coordCLM3 0).continuous).add
        ((Complex.continuous_ofReal.comp (coordCLM3 1).continuous).mul continuous_const)
    exact hU.preimage hcont
  let embC : ℂ →L[ℝ] Euclid3 := embedXYCLM.comp complexToEuclid2CLM
  have hembC_apply : ∀ z : ℂ, embC z = WithLp.toLp 2 ![z.re, z.im, 0] := by
    intro z; ext i; fin_cases i <;> simp [embC, embedXYCLM_eq, complexToEuclid2CLM_apply]
  have hembC_maps : MapsTo embC U cylU := by
    intro z hz; simpa [cylU, hembC_apply] using hz
  obtain ⟨hE_cd, hH_cd, _, _⟩ := isMonochromaticMaxwell_iff.mp hMax
  have hS_cd : ContDiffOn ℝ 1 (poyntingField E H) cylU := by
    have hEc : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun r ↦ E r i) cylU := fun i ↦
      (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp_contDiffOn hE_cd
    have hHc : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun r ↦ starRingEnd ℂ (H r i)) cylU := fun i ↦
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
        ((((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp_contDiffOn
          hH_cd)
    have hrc : ∀ i j : Fin 3, ContDiffOn ℝ 1 (fun r ↦ (E r i * starRingEnd ℂ (H r j)).re) cylU :=
      fun i j ↦ Complex.reCLM.contDiff.comp_contDiffOn ((hEc i).mul (hHc j))
    refine contDiffOn_piLp' 2 fun i ↦ ?_
    fin_cases i
    · change ContDiffOn ℝ 1 (fun r ↦ poyntingField E H r 0) cylU
      rw [show (fun r ↦ poyntingField E H r 0) =
          fun r ↦ (E r 1 * starRingEnd ℂ (H r 2)).re - (E r 2 * starRingEnd ℂ (H r 1)).re by
            funext r; simp]
      exact (hrc 1 2).sub (hrc 2 1)
    · change ContDiffOn ℝ 1 (fun r ↦ poyntingField E H r 1) cylU
      rw [show (fun r ↦ poyntingField E H r 1) =
          fun r ↦ (E r 2 * starRingEnd ℂ (H r 0)).re - (E r 0 * starRingEnd ℂ (H r 2)).re by
            funext r; simp]
      exact (hrc 2 0).sub (hrc 0 2)
    · change ContDiffOn ℝ 1 (fun r ↦ poyntingField E H r 2) cylU
      rw [show (fun r ↦ poyntingField E H r 2) =
          fun r ↦ (E r 0 * starRingEnd ℂ (H r 1)).re - (E r 1 * starRingEnd ℂ (H r 0)).re by
            funext r; simp]
      exact (hrc 0 1).sub (hrc 1 0)
  have hX_eq : X = (coordCLM3 0 ∘ poyntingField E H) ∘ embC := by
    funext z; simp [X, embC, embedXYCLM_eq, complexToEuclid2CLM_apply, coordCLM3_apply]
  have hY_eq : Y = (coordCLM3 1 ∘ poyntingField E H) ∘ embC := by
    funext z; simp [Y, embC, embedXYCLM_eq, complexToEuclid2CLM_apply, coordCLM3_apply]
  have hX_cd : ContDiffOn ℝ 1 X U := by
    rw [hX_eq]
    exact ((coordCLM3 0).contDiff.comp_contDiffOn hS_cd).comp embC.contDiff.contDiffOn hembC_maps
  have hY_cd : ContDiffOn ℝ 1 Y U := by
    rw [hY_eq]
    exact ((coordCLM3 1).contDiff.comp_contDiffOn hS_cd).comp embC.contDiff.contDiffOn hembC_maps
  have hdiv_eq : ∀ z ∈ U,
      fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I =
        -k * ε.im * ‖E (WithLp.toLp 2 ![z.re, z.im, 0])‖ ^ 2 := by
    intro z hz
    have hmem : embC z ∈ cylU := hembC_maps hz
    have hS_diff : DifferentiableAt ℝ (poyntingField E H) (embC z) :=
      (hS_cd.contDiffAt (hcyl_open.mem_nhds hmem)).differentiableAt (by simp)
    have hfx : fderiv ℝ X z 1 =
        partialDeriv2D 0 (fun p ↦ planarSliceField (poyntingField E H) p 0)
          (complexToEuclid2CLM z) := by
      have hX2 : X = (fun p ↦ planarSliceField (poyntingField E H) p 0) ∘ complexToEuclid2CLM := by
        funext w; simp [X, complexToEuclid2CLM_apply]
      have hd2 : DifferentiableAt ℝ (fun p ↦ planarSliceField (poyntingField E H) p 0)
          (complexToEuclid2CLM z) := by
        rw [show (fun p ↦ planarSliceField (poyntingField E H) p 0) =
            (coordCLM3 0 ∘ poyntingField E H) ∘ embedXYCLM by
              funext p; simp [embedXYCLM_eq, coordCLM3_apply]]
        exact ((coordCLM3 0).differentiableAt.comp _ (by simpa [embC] using hS_diff)).comp _
          embedXYCLM.differentiableAt
      rw [hX2, fderiv_comp z hd2 complexToEuclid2CLM.differentiableAt,
        ContinuousLinearMap.comp_apply, complexToEuclid2CLM.fderiv,
        complexToEuclid2CLM_one, partialDeriv2D_apply]
    have hfy : fderiv ℝ Y z Complex.I =
        partialDeriv2D 1 (fun p ↦ planarSliceField (poyntingField E H) p 1)
          (complexToEuclid2CLM z) := by
      have hY2 : Y = (fun p ↦ planarSliceField (poyntingField E H) p 1) ∘ complexToEuclid2CLM := by
        funext w; simp [Y, complexToEuclid2CLM_apply]
      have hd2 : DifferentiableAt ℝ (fun p ↦ planarSliceField (poyntingField E H) p 1)
          (complexToEuclid2CLM z) := by
        rw [show (fun p ↦ planarSliceField (poyntingField E H) p 1) =
            (coordCLM3 1 ∘ poyntingField E H) ∘ embedXYCLM by
              funext p; simp [embedXYCLM_eq, coordCLM3_apply]]
        exact ((coordCLM3 1).differentiableAt.comp _ (by simpa [embC] using hS_diff)).comp _
          embedXYCLM.differentiableAt
      rw [hY2, fderiv_comp z hd2 complexToEuclid2CLM.differentiableAt,
        ContinuousLinearMap.comp_apply, complexToEuclid2CLM.fderiv,
        complexToEuclid2CLM_I, partialDeriv2D_apply]
    have hslice := (poyntingField_cylinder_slice hPol).2.2 (complexToEuclid2CLM z)
      (by simpa [embC, embedXYCLM_eq] using hS_diff)
    rw [hfx, hfy, ← div2D_apply, hslice]
    have hemb_eq : embedXY (complexToEuclid2CLM z) = embC z := by simp [embC, embedXYCLM_eq]
    rw [hemb_eq, div3D_poyntingField_of_maxwell hcyl_open hMax hmem, hembC_apply]
    simp
  intro htang
  let D : Set ℂ := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let divF : ℂ → ℝ := fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I
  obtain ⟨_, hint_div, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hab hγ hclosed hinj hU hregion hX_cd hY_cd
  have hflux_zero :
      (∫ t in a..b, X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) = 0 := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_eq_zero_of_ae htang
  have hσ_ne : (TauCeti.Contour.jordanSign γ a b : ℝ) ≠ 0 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h | h <;> simp [h]
  have hint_zero : ∫ z in D, divF z = 0 :=
    (mul_eq_zero.mp (by simpa [D, divF, hflux_zero] using hgreen.symm)).resolve_left hσ_ne
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hD_open : IsOpen D :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  obtain ⟨z₀, hz₀_D, hz₀_ne⟩ := hE_ne
  have hz₀_cont : ContinuousAt (fun z : ℂ ↦ E (embC z)) z₀ :=
    (hE_cd.continuousOn.comp embC.continuous.continuousOn hembC_maps).continuousAt
      (hU.mem_nhds (hDU hz₀_D))
  have hnhds_ne : {z : ℂ | E (embC z) ≠ 0} ∈ 𝓝 z₀ :=
    hz₀_cont.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (by simpa [hembC_apply] using hz₀_ne))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hD_open.mem_nhds hz₀_D) hnhds_ne)
  have hvol_pos : 0 < volume (D ∩ {z : ℂ | E (embC z) ≠ 0}) :=
    (Metric.measure_ball_pos volume z₀ hδ_pos).trans_le (measure_mono hδ_sub)
  rcases lt_or_gt_of_ne hε with hε_neg | hε_pos
  · have hnonneg : 0 ≤ᵐ[volume.restrict D] divF := by
      change ∀ᵐ z ∂volume.restrict D, 0 ≤ divF z
      rw [ae_restrict_iff' hD_meas]
      refine Eventually.of_forall fun z hz ↦ ?_
      change 0 ≤ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I
      rw [hdiv_eq z (hDU hz)]
      exact mul_nonneg (by nlinarith) (sq_nonneg _)
    have hpos_int : 0 < ∫ z in D, divF z := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hint_div,
        Measure.restrict_apply' hD_meas]
      refine hvol_pos.trans_le (measure_mono fun z ⟨hzD, hzne⟩ ↦ ⟨?_, hzD⟩)
      rw [Function.mem_support]
      change fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I ≠ 0
      rw [hdiv_eq z (hDU hzD)]
      simp only [Set.mem_ofPred_eq, hembC_apply] at hzne
      exact mul_ne_zero (by nlinarith) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne))
    linarith
  · have hnonneg : 0 ≤ᵐ[volume.restrict D] (-divF) := by
      change ∀ᵐ z ∂volume.restrict D, 0 ≤ (-divF) z
      rw [ae_restrict_iff' hD_meas]
      refine Eventually.of_forall fun z hz ↦ ?_
      change 0 ≤ -(fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I)
      rw [hdiv_eq z (hDU hz)]
      have hle : -k * ε.im * ‖E (WithLp.toLp 2 ![z.re, z.im, 0])‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
      linarith
    have hpos_int : 0 < ∫ z in D, (-divF) z := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hint_div.neg,
        Measure.restrict_apply' hD_meas]
      refine hvol_pos.trans_le (measure_mono fun z ⟨hzD, hzne⟩ ↦ ⟨?_, hzD⟩)
      rw [Function.mem_support]
      change -(fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) ≠ 0
      rw [hdiv_eq z (hDU hzD)]
      simp only [Set.mem_ofPred_eq, hembC_apply] at hzne
      exact neg_ne_zero.mpr (mul_ne_zero (by nlinarith) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne)))
    have hint_neg_eq : (∫ z in D, (-divF) z) = -∫ z in D, divF z := integral_neg divF
    linarith

/-- **Dissipative perturbation transforms centers into foci (non-vanishing $\mathbf{E}$)**: at
any singular point $p_0$ of a TE or TM cylinder Maxwell field in an open region
$U \subseteq \mathbb{R}^3$ with $0 < k$, $\mu = 1$, $\mathrm{Im}\,\varepsilon \neq 0$,
$\mathbf{E}(\mathrm{embedXY}\,p_0) \neq 0$ (covering, in particular, TE H-field-induced centers),
and negative planar discriminant, the linearized 2D Poynting Jacobian is a planar focus and cannot
be a center. (In TM polarization at an E-field-induced zero $\mathbf{E}(\mathrm{embedXY}\,p_0) =
0$, the linearized Jacobian can remain traceless; see
`dissipative_tm_eFieldInduced_linear_center`.) -/
theorem dissipative_perturbation_center_to_focus
    {U : Set Euclid3} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hU : IsOpen U) (hp₀ : embedXY p₀ ∈ U) (hk : 0 < k) (hε : ε.im ≠ 0)
    (hPol : IsCylinderTEField E H ∨ IsCylinderTMField E H)
    (hMax : IsMonochromaticMaxwell k ε 1 E H U)
    (hE_ne : E (embedXY p₀) ≠ 0)
    (hdisc : planarDiscriminant (jacobian2D (planarSliceField (poyntingField E H)) p₀) < 0) :
    IsPlanarFocus (jacobian2D (planarSliceField (poyntingField E H)) p₀) ∧
    ¬ IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) p₀) := by
  obtain ⟨hE_cd, hH_cd, _, _⟩ := isMonochromaticMaxwell_iff.mp hMax
  have hS_diff : DifferentiableAt ℝ (poyntingField E H) (embedXY p₀) := by
    have hEd : ∀ i : Fin 3, DifferentiableAt ℝ (fun r ↦ E r i) (embedXY p₀) := fun i ↦
      (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp _
        ((hE_cd.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp))
    have hHd : ∀ i : Fin 3, DifferentiableAt ℝ (fun r ↦ starRingEnd ℂ (H r i)) (embedXY p₀) :=
      fun i ↦ Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp _
        ((((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp _
          ((hH_cd.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp)))
    have hrd : ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun r ↦ (E r i * starRingEnd ℂ (H r j)).re) (embedXY p₀) :=
      fun i j ↦ Complex.reCLM.differentiableAt.comp _ ((hEd i).mul (hHd j))
    rw [differentiableAt_piLp 2]
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun r ↦ poyntingField E H r 0) (embedXY p₀)
      rw [show (fun r ↦ poyntingField E H r 0) =
          fun r ↦ (E r 1 * starRingEnd ℂ (H r 2)).re - (E r 2 * starRingEnd ℂ (H r 1)).re by
            funext r; simp]
      exact (hrd 1 2).sub (hrd 2 1)
    · change DifferentiableAt ℝ (fun r ↦ poyntingField E H r 1) (embedXY p₀)
      rw [show (fun r ↦ poyntingField E H r 1) =
          fun r ↦ (E r 2 * starRingEnd ℂ (H r 0)).re - (E r 0 * starRingEnd ℂ (H r 2)).re by
            funext r; simp]
      exact (hrd 2 0).sub (hrd 0 2)
    · change DifferentiableAt ℝ (fun r ↦ poyntingField E H r 2) (embedXY p₀)
      rw [show (fun r ↦ poyntingField E H r 2) =
          fun r ↦ (E r 0 * starRingEnd ℂ (H r 1)).re - (E r 1 * starRingEnd ℂ (H r 0)).re by
            funext r; simp]
      exact (hrd 0 1).sub (hrd 1 0)
  have htr : (jacobian2D (planarSliceField (poyntingField E H)) p₀).trace =
      -k * ε.im * ‖E (embedXY p₀)‖ ^ 2 := by
    rw [trace_jacobian2D, (poyntingField_cylinder_slice hPol).2.2 p₀ hS_diff,
      div3D_poyntingField_of_maxwell hU hMax hp₀]
    simp
  have htr_ne : (jacobian2D (planarSliceField (poyntingField E H)) p₀).trace ≠ 0 := by
    rw [htr]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hk.ne') hε)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hE_ne))
  exact ⟨isPlanarFocus_iff.mpr ⟨htr_ne, hdisc⟩,
    fun hc ↦ htr_ne (isPlanarCenter_iff.mp hc).1⟩

/-- **Dissipative TM E-field-induced linear center with global non-existence of closed loops**:
for $\mathbf{E}(\mathrm{embedXY}\,p_0) = 0$ in a dissipative 2D TM cylinder medium ($k = 1$,
$\mu = 1$, $\varepsilon = 2i$, $\mathrm{Im}\,\varepsilon \neq 0$), the Poynting divergence vanishes
at the singular point $0$ so the linearized Jacobian remains a non-degenerate planar center (not a
focus), witnessing sharpness of `hE_ne` in `dissipative_perturbation_center_to_focus`, while
`no_closed_streamline_of_dissipative_cylinder` still forbids every simple closed streamline loop in
$\mathbb{R}^2$. -/
theorem dissipative_tm_eFieldInduced_linear_center :
    ∃ (ε : ℂ) (E H : Euclid3 → Vec3C),
      ε.im ≠ 0 ∧
      IsCylinderTMField E H ∧
      IsMonochromaticMaxwell 1 ε 1 E H univ ∧
      IsEFieldInduced E H (embedXY 0) ∧
      (jacobian2D (planarSliceField (poyntingField E H)) 0).det ≠ 0 ∧
      IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) 0) ∧
      ¬ IsPlanarFocus (jacobian2D (planarSliceField (poyntingField E H)) 0) ∧
      ∀ {γ : ℝ → ℂ} {a b : ℝ},
        a < b → AbsolutelyContinuousOnInterval γ a b → γ a = γ b → InjOn γ (Ico a b) →
        let X : ℂ → ℝ := fun z ↦
          planarSliceField (poyntingField E H) (WithLp.toLp 2 ![z.re, z.im]) 0
        let Y : ℂ → ℝ := fun z ↦
          planarSliceField (poyntingField E H) (WithLp.toLp 2 ![z.re, z.im]) 1
        ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
            X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0) := by
  let c : ℂ := 1 + Complex.I
  let ε : ℂ := 2 * Complex.I
  let E : Euclid3 → Vec3C := fun r ↦
    WithLp.toLp 2 ![0, 0, Complex.sin (c * (r 0 : ℂ)) + Complex.I * Complex.sin (c * (r 1 : ℂ))]
  let H : Euclid3 → Vec3C := fun r ↦
    WithLp.toLp 2 ![c * Complex.cos (c * (r 1 : ℂ)), Complex.I * c * Complex.cos (c * (r 0 : ℂ)), 0]
  have hc_sq : c ^ 2 = ε := by dsimp [c, ε]; rw [sq]; ring_nf; rw [Complex.I_sq]; ring
  have hc_ne : c ≠ 0 := by intro h; have := congrArg Complex.re h; simp [c] at this
  have hlin (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euclid3 ↦ c * (q i : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.comp (coordCLM3 i)).contDiff
  have hsin_cd (i : Fin 3) :
      ContDiff ℝ (⊤ : ℕ∞) (fun q : Euclid3 ↦ Complex.sin (c * (q i : ℂ))) :=
    (Complex.contDiff_sin.restrict_scalars ℝ).comp (hlin i)
  have hcos_cd (i : Fin 3) :
      ContDiff ℝ (⊤ : ℕ∞) (fun q : Euclid3 ↦ Complex.cos (c * (q i : ℂ))) :=
    (Complex.contDiff_cos.restrict_scalars ℝ).comp (hlin i)
  have hpd_sin (i j : Fin 3) (r : Euclid3) :
      partialDerivComplex j (fun q : Euclid3 ↦ Complex.sin (c * (q i : ℂ))) r =
        if j = i then c * Complex.cos (c * (r i : ℂ)) else 0 := by
    have hl : HasFDerivAt (fun q : Euclid3 ↦ c * (q i : ℂ))
        (c • (Complex.ofRealCLM.comp (coordCLM3 i))) r :=
      (Complex.ofRealCLM.comp (coordCLM3 i)).hasFDerivAt.const_mul c
    have hf := ((Complex.hasDerivAt_sin (c * (r i : ℂ))).comp_hasFDerivAt r hl).fderiv
    simp only [Function.comp_def] at hf
    rw [partialDerivComplex_apply, hf]
    fin_cases j <;> fin_cases i <;> simp [coordCLM3_single] <;> ring
  have hpd_cos (i j : Fin 3) (r : Euclid3) :
      partialDerivComplex j (fun q : Euclid3 ↦ Complex.cos (c * (q i : ℂ))) r =
        if j = i then -c * Complex.sin (c * (r i : ℂ)) else 0 := by
    have hl : HasFDerivAt (fun q : Euclid3 ↦ c * (q i : ℂ))
        (c • (Complex.ofRealCLM.comp (coordCLM3 i))) r :=
      (Complex.ofRealCLM.comp (coordCLM3 i)).hasFDerivAt.const_mul c
    have hf := ((Complex.hasDerivAt_cos (c * (r i : ℂ))).comp_hasFDerivAt r hl).fderiv
    simp only [Function.comp_def] at hf
    rw [partialDerivComplex_apply, hf]
    fin_cases j <;> fin_cases i <;> simp [coordCLM3_single] <;> ring
  have hTM : IsCylinderTMField E H := by
    refine isCylinderTMField_iff.mpr ⟨fun r ↦ ⟨?_, ?_⟩, fun r ↦ by simp [E, H]⟩
    · ext i; fin_cases i <;> simp [E]
    · ext i; fin_cases i <;> simp [H]
  have hE_sm : ContDiff ℝ (⊤ : ℕ∞) E := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact (hsin_cd 0).add (contDiff_const.mul (hsin_cd 1))
  have hH_sm : ContDiff ℝ (⊤ : ℕ∞) H := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.mul (hcos_cd 1)
    · exact contDiff_const.mul (hcos_cd 0)
    · exact contDiff_const
  have hMax : IsMonochromaticMaxwell 1 ε 1 E H univ := by
    refine isMonochromaticMaxwell_iff.mpr
      ⟨(hE_sm.of_le (by simp)).contDiffOn, (hH_sm.of_le (by simp)).contDiffOn,
        fun r _ ↦ ?_, fun r _ ↦ ?_⟩
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, E, H, PiLp.smul_apply,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
          Matrix.cons_val_zero, partialDerivComplex_const, sub_zero, smul_eq_mul]
        rw [partialDerivComplex_add_at ((hsin_cd 0).differentiable (by simp) r)
            ((contDiff_const.mul (hsin_cd 1)).differentiable (by simp) r) 1,
          partialDerivComplex_const_mul_at Complex.I ((hsin_cd 1).differentiable (by simp) r) 1,
          hpd_sin 0 1 r, hpd_sin 1 1 r]
        simp
      · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, E, H, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_one, partialDerivComplex_const, zero_sub, smul_eq_mul]
        rw [partialDerivComplex_add_at ((hsin_cd 0).differentiable (by simp) r)
            ((contDiff_const.mul (hsin_cd 1)).differentiable (by simp) r) 0,
          partialDerivComplex_const_mul_at Complex.I ((hsin_cd 1).differentiable (by simp) r) 0,
          hpd_sin 0 0 r, hpd_sin 1 0 r]
        simp only [↓reduceIte, Fin.reduceEq, mul_zero, add_zero, Complex.ofReal_one, mul_one]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [E, H]
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, E, H, PiLp.smul_apply,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
          Matrix.cons_val_zero, partialDerivComplex_const, zero_sub, smul_eq_mul, mul_zero,
          neg_eq_zero]
        rw [partialDerivComplex_const_mul_at (Complex.I * c)
            ((hcos_cd 0).differentiable (by simp) r) 2, hpd_cos 0 2 r]
        simp
      · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, E, H, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_one, partialDerivComplex_const, sub_zero, smul_eq_mul, mul_zero]
        rw [partialDerivComplex_const_mul_at c ((hcos_cd 1).differentiable (by simp) r) 2,
          hpd_cos 1 2 r]
        simp
      · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, E, H, PiLp.smul_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, smul_eq_mul]
        rw [partialDerivComplex_const_mul_at (Complex.I * c)
            ((hcos_cd 0).differentiable (by simp) r) 0,
          partialDerivComplex_const_mul_at c ((hcos_cd 1).differentiable (by simp) r) 1,
          hpd_cos 0 0 r, hpd_cos 1 1 r]
        simp only [↓reduceIte, Complex.ofReal_one, mul_one]
        rw [← hc_sq]; ring_nf; rw [Complex.I_sq]; ring
  have hE0 : E (embedXY 0) = 0 := by ext i; fin_cases i <;> simp [E]
  have hEFI : IsEFieldInduced E H (embedXY 0) :=
    isEFieldInduced_iff.mpr ⟨by simp [poyntingField_apply, hE0], hE0⟩
  let c2 : Fin 2 → Euclid2 →L[ℝ] ℝ := fun j ↦ EuclideanSpace.proj j
  let e₂ : Euclid2 → ℂ := fun p ↦
    Complex.sin (c * (p 0 : ℂ)) + Complex.I * Complex.sin (c * (p 1 : ℂ))
  let L₂ : Euclid2 →L[ℝ] ℂ :=
    c • (Complex.ofRealCLM.comp (c2 0)) + (Complex.I * c) • (Complex.ofRealCLM.comp (c2 1))
  have he₂_0 : e₂ 0 = 0 := by simp [e₂]
  have he₂_fd : HasFDerivAt e₂ L₂ 0 := by
    have h0 : HasFDerivAt (fun p : Euclid2 ↦ Complex.sin (c * (p 0 : ℂ)))
        (c • (Complex.ofRealCLM.comp (c2 0))) 0 := by
      have hl : HasFDerivAt (fun p : Euclid2 ↦ c * (p 0 : ℂ))
          (c • (Complex.ofRealCLM.comp (c2 0))) 0 :=
        (Complex.ofRealCLM.comp (c2 0)).hasFDerivAt.const_mul c
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_sin (c * ((0 : Euclid2) 0 : ℂ))).comp_hasFDerivAt
          (f := fun p : Euclid2 ↦ c * (p 0 : ℂ)) 0 hl
    have h1 : HasFDerivAt (fun p : Euclid2 ↦ Complex.I * Complex.sin (c * (p 1 : ℂ)))
        ((Complex.I * c) • (Complex.ofRealCLM.comp (c2 1))) 0 := by
      have hl : HasFDerivAt (fun p : Euclid2 ↦ c * (p 1 : ℂ))
          (c • (Complex.ofRealCLM.comp (c2 1))) 0 :=
        (Complex.ofRealCLM.comp (c2 1)).hasFDerivAt.const_mul c
      have hs := ((Complex.hasDerivAt_sin (c * ((0 : Euclid2) 1 : ℂ))).comp_hasFDerivAt
        (f := fun p : Euclid2 ↦ c * (p 1 : ℂ)) 0 hl).const_mul Complex.I
      simpa [smul_smul] using hs
    exact h0.add h1
  have hH_conj_diff (i : Fin 3) :
      DifferentiableAt ℝ (fun p : Euclid2 ↦ starRingEnd ℂ (H (embedXY p) i)) 0 := by
    have hHi : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euclid2 ↦ starRingEnd ℂ (H (embedXYCLM p) i)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp
        ((((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
          hH_sm).comp embedXYCLM.contDiff)
    have heq : (fun p : Euclid2 ↦ starRingEnd ℂ (H (embedXY p) i)) =
        fun p : Euclid2 ↦ starRingEnd ℂ (H (embedXYCLM p) i) := by
      funext p; simp [embedXYCLM_eq]
    rw [heq]
    exact (hHi.differentiable (by simp)) 0
  have hS0_eq : (fun p : Euclid2 ↦ planarSliceField (poyntingField E H) p 0) =
      fun p ↦ -(e₂ p * starRingEnd ℂ (H (embedXY p) 1)).re := by
    funext p
    simp [planarSliceField_apply_zero, poyntingField_apply, poyntingVecAt_apply_zero, E, H, e₂]
  have hS1_eq : (fun p : Euclid2 ↦ planarSliceField (poyntingField E H) p 1) =
      fun p ↦ (e₂ p * starRingEnd ℂ (H (embedXY p) 0)).re := by
    funext p
    simp [planarSliceField_apply_one, poyntingField_apply, poyntingVecAt_apply_one, E, H, e₂]
  have hS0_fd : HasFDerivAt (fun p : Euclid2 ↦ planarSliceField (poyntingField E H) p 0)
      ((-2 : ℝ) • c2 1) 0 := by
    rw [hS0_eq]
    have hm := (he₂_fd.mul (hH_conj_diff 1).hasFDerivAt).neg
    have hre := Complex.reCLM.hasFDerivAt.comp 0 hm
    refine hre.congr_fderiv ?_
    ext v
    have hH10 : starRingEnd ℂ (H (embedXY 0) 1) = -Complex.I * (1 - Complex.I) := by
      simp [H, c, map_mul, Complex.conj_I]; ring
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, neg_apply,
      add_apply, smul_apply, he₂_0, zero_smul, zero_add, smul_eq_mul, hH10, L₂, c2]
    simp only [Complex.ofRealCLM_apply, c, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  have hS1_fd : HasFDerivAt (fun p : Euclid2 ↦ planarSliceField (poyntingField E H) p 1)
      ((2 : ℝ) • c2 0) 0 := by
    rw [hS1_eq]
    have hm := he₂_fd.mul (hH_conj_diff 0).hasFDerivAt
    have hre := Complex.reCLM.hasFDerivAt.comp 0 hm
    refine hre.congr_fderiv ?_
    ext v
    have hH00 : starRingEnd ℂ (H (embedXY 0) 0) = 1 - Complex.I := by simp [H, c]; ring
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, add_apply,
      smul_apply, he₂_0, zero_smul, zero_add, smul_eq_mul, hH00, L₂, c2]
    simp only [Complex.ofRealCLM_apply, c, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hJ00 : jacobian2D (planarSliceField (poyntingField E H)) 0 0 0 = 0 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS0_fd.fderiv]; simp [c2]
  have hJ01 : jacobian2D (planarSliceField (poyntingField E H)) 0 0 1 = -2 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS0_fd.fderiv]; simp [c2]
  have hJ10 : jacobian2D (planarSliceField (poyntingField E H)) 0 1 0 = 2 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS1_fd.fderiv]; simp [c2]
  have hJ11 : jacobian2D (planarSliceField (poyntingField E H)) 0 1 1 = 0 := by
    rw [jacobian2D_apply, partialDeriv2D_apply, hS1_fd.fderiv]; simp [c2]
  have hJ : jacobian2D (planarSliceField (poyntingField E H)) 0 =
      Matrix.of ![![(0 : ℝ), -2], ![2, 0]] := by
    ext n m
    fin_cases n <;> fin_cases m
    · exact hJ00
    · exact hJ01
    · exact hJ10
    · exact hJ11
  refine ⟨ε, E, H, by simp [ε], hTM, hMax, hEFI, ?_, ?_, ?_, ?_⟩
  · rw [hJ, Matrix.det_fin_two]; norm_num
  · rw [hJ, isPlanarCenter_iff, planarDiscriminant_apply]
    simp [Matrix.trace, Fin.sum_univ_two]
  · rw [hJ, isPlanarFocus_iff]; simp [Matrix.trace, Fin.sum_univ_two]
  · intro γ a b hab hγ hclosed hinj X Y
    refine no_closed_streamline_of_dissipative_cylinder (ε := ε) isOpen_univ one_pos
      (by simp [ε]) (Or.inr hTM) (by simpa using hMax) ?_ hab hγ hclosed hinj (subset_univ _)
    let D : Set ℂ := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
    have hD_open : IsOpen D :=
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
    have hD_ne : D.Nonempty := by
      rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with h1 | hneg
      · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
      · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp hneg).1
    obtain ⟨z₀, hz₀⟩ := hD_ne
    by_contra hall
    push Not at hall
    let g : ℂ → ℂ := fun z ↦
      Complex.sin (c * (z.re : ℂ)) + Complex.I * Complex.sin (c * (z.im : ℂ))
    have hg_zero : ∀ z ∈ D, g z = 0 := fun z hz ↦ by
      have h2 := congrArg (fun v : Vec3C ↦ v 2) (hall z hz)
      simpa [E, g] using h2
    have hshift_zero : (fun x : ℝ ↦ g (z₀ + (x : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
      have hcont : ContinuousAt (fun x : ℝ ↦ z₀ + (x : ℂ)) 0 :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (by simpa using hD_open.mem_nhds hz₀)] with x hx
      exact hg_zero _ hx
    have hd_zero : HasDerivAt (fun x : ℝ ↦ g (z₀ + (x : ℂ))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hshift_zero
    have hd_sin : HasDerivAt (fun x : ℝ ↦ g (z₀ + (x : ℂ)))
        (c * Complex.cos (c * (z₀.re : ℂ))) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * ((z₀.re : ℂ) + (x : ℂ))) c 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (z₀.re : ℂ)).add
          Complex.ofRealCLM.hasDerivAt).const_mul c
      have hcomp : HasDerivAt
          (fun x : ℝ ↦ Complex.sin (c * ((z₀.re : ℂ) + (x : ℂ))) +
            Complex.I * Complex.sin (c * (z₀.im : ℂ)))
          (Complex.cos (c * ((z₀.re : ℂ) + ((0 : ℝ) : ℂ))) * c) 0 :=
        ((Complex.hasDerivAt_sin (c * ((z₀.re : ℂ) + ((0 : ℝ) : ℂ)))).comp 0 hlin).add_const _
      convert hcomp using 1
      · funext x; simp [g, Complex.add_re, Complex.add_im]
      · simp; ring
    have hcos0 : Complex.cos ((1 + Complex.I) * (z₀.re : ℂ)) = 0 :=
      mul_left_cancel₀ hc_ne (by simpa [c] using hd_sin.unique hd_zero)
    let x : ℝ := z₀.re
    have hexp : Complex.cos ((1 + Complex.I) * (x : ℂ)) =
        ((Real.cos x * Real.cosh x : ℝ) : ℂ) -
          Complex.I * ((Real.sin x * Real.sinh x : ℝ) : ℂ) := by
      rw [add_mul, one_mul, mul_comm Complex.I (x : ℂ), Complex.cos_add, Complex.cos_mul_I,
        Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_sinh]
      push_cast; ring
    rw [hexp] at hcos0
    have hre : Real.cos x * Real.cosh x = 0 := by
      have h := congrArg Complex.re hcos0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero] at h
      exact h
    have him : Real.sin x * Real.sinh x = 0 := by
      have h := congrArg Complex.im hcos0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_sub, zero_add, Complex.zero_im,
        neg_eq_zero] at h
      exact h
    have hcosx : Real.cos x = 0 := (mul_eq_zero.mp hre).resolve_right (Real.cosh_pos x).ne'
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hcosx
    have hsinx : Real.sin x ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq x
      rw [hs, hcosx] at this
      norm_num at this
    exact (mul_eq_zero.mp him).elim hsinx fun hsh ↦ by
      have hexp_eq : Real.exp x = Real.exp (-x) := by
        have hs := Real.sinh_eq x
        rw [hsh] at hs
        linarith
      exact hx_ne (by linarith [Real.exp_injective hexp_eq])

end Papers.arxiv_2205_03482
