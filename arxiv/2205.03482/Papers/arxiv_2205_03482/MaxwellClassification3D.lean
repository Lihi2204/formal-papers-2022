module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v2), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03482.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2205_03482.CylinderFlux3D
import Papers.arxiv_2205_03482.StreamlinesAnd3D
import Papers.arxiv_2205_03482.UniversalFluxLimit

/-!
# Three-Dimensional Maxwell Singularity Criteria, Counterexamples, and Non-Vacuity

This module formalizes the three-dimensional electromagnetic classification criteria, closed-form
lossless Maxwell counterexamples, and joint intended-domain non-vacuity witnesses for
`arXiv:2205.03482v2` (M. I. Tribelsky and B. Y. Rubinstein, *Nature of the Poynting Vector Field
Singularities in Resonant Light Scattering by Nanoparticles*, *Nanomaterials* 2022, 12(11), 1878)
under standard Lean axioms:

1. **Three-dimensional Maxwell sufficient criteria on open domains**: localized electromagnetic
   criteria on an arbitrary open domain $U \subseteq \mathbb{R}^3$ establishing when a lossless
   mirror-symmetric 3D H-field-induced (or E-field-induced) singularity on $y = 0$ is a 3D
   focus-saddle (`focusSaddle3D_of_hFieldInduced_transversal_small`,
   `focusSaddle3D_of_eFieldInduced_transversal_small`) and when a lossless mirror-symmetric 3D
   polarization-induced singularity on $y = 0$ has trace-zero planar-saddle $(x, z)$ Jacobian
   (`planarSaddle_of_polarizationInduced_transversal_zero`,
   `planarSaddle_of_polarizationInduced_hOscillation_transversal_zero`).
2. **Closed-form lossless Maxwell counterexamples to unrestricted converses**: explicit smooth
   lossless vacuum Maxwell solutions showing that without transversal-derivative bounds a 3D
   polarization-induced mirror-plane singularity can be a focus-saddle
   (`counterexample_3D_polarizationInduced_focusSaddle`), a 3D H-field-induced mirror-plane
   singularity can have an in-plane saddle (`counterexample_3D_hFieldInduced_saddle`), and a 2D TE
   E-field-induced singularity can be a planar saddle (`counterexample_2D_TE_eFieldInduced_saddle`).
3. **Joint intended-domain non-vacuity**: simultaneous realization of smooth lossless
   mirror-symmetric 3D focus-saddle and saddle Maxwell fields satisfying the exact cylinder flux
   identity and the universal asymptotic $1/2$ radial-to-transversal ratio limit
   (`exists_lossless_3D_focusSaddle_and_saddle_examples`), together with explicit witnesses
   satisfying all hypotheses of the 3D transversal sufficient criteria
   (`exists_witnesses_3D_sufficient_criteria`).

## Main declarations

* `Papers.arxiv_2205_03482.focusSaddle3D_of_hFieldInduced_transversal_small`,
  `Papers.arxiv_2205_03482.focusSaddle3D_of_eFieldInduced_transversal_small`: 3D focus-saddle
  criteria for H-field-induced and E-field-induced singularities on $y = 0$.
* `Papers.arxiv_2205_03482.planarSaddle_of_polarizationInduced_transversal_zero`,
  `Papers.arxiv_2205_03482.planarSaddle_of_polarizationInduced_hOscillation_transversal_zero`:
  in-plane saddle criteria for polarization-induced singularities on $y = 0$.
* `Papers.arxiv_2205_03482.counterexample_3D_polarizationInduced_focusSaddle`,
  `Papers.arxiv_2205_03482.counterexample_3D_hFieldInduced_saddle`,
  `Papers.arxiv_2205_03482.counterexample_2D_TE_eFieldInduced_saddle`: closed-form vacuum Maxwell
  counterexamples.
* `Papers.arxiv_2205_03482.exists_lossless_3D_focusSaddle_and_saddle_examples`,
  `Papers.arxiv_2205_03482.exists_witnesses_3D_sufficient_criteria`: joint intended-domain
  non-vacuity witnesses.

## Source correspondence

- `nanomaterials.tex`:
  - Section 3.1 (lines 259–280), Section 3.2 (line 329), and Section 4 Conclusions Bullets 2–4, 6
    (lines 348–352): `focusSaddle3D_of_hFieldInduced_transversal_small`,
    `focusSaddle3D_of_eFieldInduced_transversal_small`,
    `planarSaddle_of_polarizationInduced_transversal_zero`,
    `planarSaddle_of_polarizationInduced_hOscillation_transversal_zero`,
    `exists_lossless_3D_focusSaddle_and_saddle_examples`,
    `exists_witnesses_3D_sufficient_criteria`.

## Formalization Notes

- Section 4, Conclusions Bullet 2 (line 348 of `arXiv:2205.03482v2`) states without qualification
  that in 3D problems optical vortices are field-induced singularities while saddles are
  polarization-induced, and Section 3.2 (line 329) states generally in 2D that centers are
  field-induced while saddles are polarization-induced. Without control of transversal normal
  derivatives in 3D (supplied in `focusSaddle3D_of_hFieldInduced_transversal_small` and
  `planarSaddle_of_polarizationInduced_transversal_zero`) or matching polarization in 2D, these
  unqualified statements admit smooth lossless vacuum Maxwell counterexamples:
  `counterexample_3D_polarizationInduced_focusSaddle`, `counterexample_3D_hFieldInduced_saddle`,
  and `counterexample_2D_TE_eFieldInduced_saddle`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### 1. Private Calculus, Plane-Wave, and Duality Helpers -/

private def c3 (j : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private def c2 (j : Fin 2) : Euclid2 →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private def embXYCLM : Euclid2 →L[ℝ] Euclid3 :=
  (c2 0).smulRight (EuclideanSpace.single 0 1) + (c2 1).smulRight (EuclideanSpace.single 1 1)

private lemma embXYCLM_eq (p : Euclid2) : embXYCLM p = embedXY p := by
  ext i; fin_cases i <;> simp [embXYCLM, c2]

private lemma embXYCLM_single (j : Fin 2) :
    embXYCLM (EuclideanSpace.single j 1) =
      EuclideanSpace.single (if j = 0 then (0 : Fin 3) else 1) 1 := by
  fin_cases j <;> ext i <;> fin_cases i <;> simp [embXYCLM, c2]

private lemma c3_single (j i : Fin 3) :
    c3 j (EuclideanSpace.single i 1) = if i = j then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> simp [c3]

private lemma pdC_add {f g : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ f q + g q) r =
      partialDerivComplex j f r + partialDerivComplex j g r := by
  rw [partialDerivComplex_apply, fderiv_fun_add hf hg]; rfl

private lemma pdC_sub {f g : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ f q - g q) r =
      partialDerivComplex j f r - partialDerivComplex j g r := by
  rw [partialDerivComplex_apply, fderiv_fun_sub hf hg]; rfl

private lemma pdC_neg (f : Euclid3 → ℂ) (j : Fin 3) (r : Euclid3) :
    partialDerivComplex j (fun q ↦ -f q) r = -partialDerivComplex j f r := by
  simp [partialDerivComplex_apply]

private lemma pdC_cmul (a : ℂ) {f : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (j : Fin 3) :
    partialDerivComplex j (fun q ↦ a * f q) r = a * partialDerivComplex j f r := by
  rw [partialDerivComplex_apply, fderiv_const_mul hf]; rfl

private lemma pdC_linExp (c : ℂ) (v : Euclid3) (j : Fin 3) (r : Euclid3) :
    partialDerivComplex j
        (fun q : Euclid3 ↦ Complex.exp (c * ((v 0 * q 0 + v 1 * q 1 + v 2 * q 2 : ℝ) : ℂ))) r =
      c * (v j : ℂ) *
        Complex.exp (c * ((v 0 * r 0 + v 1 * r 1 + v 2 * r 2 : ℝ) : ℂ)) := by
  let L : Euclid3 →L[ℝ] ℝ := v 0 • c3 0 + v 1 • c3 1 + v 2 • c3 2
  have hL : ∀ q : Euclid3, L q = v 0 * q 0 + v 1 * q 1 + v 2 * q 2 := fun q ↦ by
    simp [L, c3]
  have hLj : L (EuclideanSpace.single j 1) = v j := by
    fin_cases j <;> simp [L, c3_single]
  have harg : (fun q : Euclid3 ↦ c * ((v 0 * q 0 + v 1 * q 1 + v 2 * q 2 : ℝ) : ℂ)) =
      fun q ↦ c * Complex.ofRealCLM (L q) := by
    funext q; simp [hL]
  have hl : HasFDerivAt (fun q : Euclid3 ↦ c * ((v 0 * q 0 + v 1 * q 1 + v 2 * q 2 : ℝ) : ℂ))
      (c • (Complex.ofRealCLM.comp L)) r := by
    rw [harg]
    exact (Complex.ofRealCLM.comp L).hasFDerivAt.const_mul c
  have hexp : HasFDerivAt
      (fun q : Euclid3 ↦ Complex.exp (c * ((v 0 * q 0 + v 1 * q 1 + v 2 * q 2 : ℝ) : ℂ)))
      ((Complex.exp (c * ((v 0 * r 0 + v 1 * r 1 + v 2 * r 2 : ℝ) : ℂ))) •
        (c • (Complex.ofRealCLM.comp L))) r :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt r hl
  rw [partialDerivComplex_apply, hexp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, hLj, smul_eq_mul]
  ring

private lemma cd_linExp (c : ℂ) (v : Euclid3) {n : ℕ∞ω} :
    ContDiff ℝ n
      (fun q : Euclid3 ↦ Complex.exp (c * ((v 0 * q 0 + v 1 * q 1 + v 2 * q 2 : ℝ) : ℂ))) := by
  let L : Euclid3 →L[ℝ] ℝ := v 0 • c3 0 + v 1 • c3 1 + v 2 • c3 2
  have harg : (fun q : Euclid3 ↦ c * ((v 0 * q 0 + v 1 * q 1 + v 2 * q 2 : ℝ) : ℂ)) =
      fun q ↦ c * Complex.ofRealCLM (L q) := by
    funext q; simp [L, c3]
  exact Complex.contDiff_exp.comp
    (harg.symm ▸ contDiff_const.mul (Complex.ofRealCLM.comp L).contDiff)

private lemma planeWave_maxwell {κ : Euclid3} {e0 h0 : Vec3C}
    (hE : crossVec3C (realToVec3C κ) e0 = h0)
    (hH : crossVec3C (realToVec3C κ) h0 = -e0) :
    let φ : Euclid3 → ℂ := fun q ↦
      Complex.exp (Complex.I * ((κ 0 * q 0 + κ 1 * q 1 + κ 2 * q 2 : ℝ) : ℂ))
    IsMonochromaticMaxwell 1 1 1 (fun q ↦ φ q • e0) (fun q ↦ φ q • h0) univ := by
  intro φ
  have hφ_sm : ContDiff ℝ 1 φ := cd_linExp Complex.I κ
  have hE_sm : ContDiff ℝ 1 (fun q ↦ φ q • e0) := hφ_sm.smul contDiff_const
  have hH_sm : ContDiff ℝ 1 (fun q ↦ φ q • h0) := hφ_sm.smul contDiff_const
  have hpd_vec (v : Vec3C) (j i : Fin 3) (r : Euclid3) :
      partialDerivComplex j (fun q ↦ φ q * v i) r =
        Complex.I * (κ j : ℂ) * φ r * v i := by
    have heq : (fun q ↦ φ q * v i) = fun q ↦ v i * φ q := by
      funext q; ring
    rw [heq, pdC_cmul (v i) ((hφ_sm.differentiable one_ne_zero) r) j, pdC_linExp Complex.I κ j r]
    ring
  refine isMonochromaticMaxwell_iff.mpr
    ⟨hE_sm.contDiffOn, hH_sm.contDiffOn, fun r _ ↦ ?_, fun r _ ↦ ?_⟩
  · ext i; fin_cases i
    · have hi := congrArg (fun u : Vec3C ↦ u 0) hE
      simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, PiLp.smul_apply, smul_eq_mul,
        hpd_vec, Complex.ofReal_one, mul_one]
      simp only [crossVec3C_apply_zero, realToVec3C_apply] at hi
      linear_combination Complex.I * φ r * hi
    · have hi := congrArg (fun u : Vec3C ↦ u 1) hE
      simp only [Fin.mk_one, classicalCurlVec3C_apply_one, PiLp.smul_apply, smul_eq_mul,
        hpd_vec, Complex.ofReal_one, mul_one]
      simp only [crossVec3C_apply_one, realToVec3C_apply] at hi
      linear_combination Complex.I * φ r * hi
    · have hi := congrArg (fun u : Vec3C ↦ u 2) hE
      simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, PiLp.smul_apply, smul_eq_mul,
        hpd_vec, Complex.ofReal_one, mul_one]
      simp only [crossVec3C_apply_two, realToVec3C_apply] at hi
      linear_combination Complex.I * φ r * hi
  · ext i; fin_cases i
    · have hi := congrArg (fun u : Vec3C ↦ u 0) hH
      simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, PiLp.smul_apply, smul_eq_mul,
        hpd_vec, Complex.ofReal_one, mul_one]
      simp only [crossVec3C_apply_zero, realToVec3C_apply, PiLp.neg_apply] at hi
      linear_combination Complex.I * φ r * hi
    · have hi := congrArg (fun u : Vec3C ↦ u 1) hH
      simp only [Fin.mk_one, classicalCurlVec3C_apply_one, PiLp.smul_apply, smul_eq_mul,
        hpd_vec, Complex.ofReal_one, mul_one]
      simp only [crossVec3C_apply_one, realToVec3C_apply, PiLp.neg_apply] at hi
      linear_combination Complex.I * φ r * hi
    · have hi := congrArg (fun u : Vec3C ↦ u 2) hH
      simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, PiLp.smul_apply, smul_eq_mul,
        hpd_vec, Complex.ofReal_one, mul_one]
      simp only [crossVec3C_apply_two, realToVec3C_apply, PiLp.neg_apply] at hi
      linear_combination Complex.I * φ r * hi

private lemma maxwell_add {k : ℝ} {ε μ : ℂ} {E₁ H₁ E₂ H₂ : Euclid3 → Vec3C} {U : Set Euclid3}
    (hU : IsOpen U) (h₁ : IsMonochromaticMaxwell k ε μ E₁ H₁ U)
    (h₂ : IsMonochromaticMaxwell k ε μ E₂ H₂ U) :
    IsMonochromaticMaxwell k ε μ (fun q ↦ E₁ q + E₂ q) (fun q ↦ H₁ q + H₂ q) U := by
  obtain ⟨hE₁, hH₁, hcE₁, hcH₁⟩ := isMonochromaticMaxwell_iff.mp h₁
  obtain ⟨hE₂, hH₂, hcE₂, hcH₂⟩ := isMonochromaticMaxwell_iff.mp h₂
  have hcurl_add (F₁ F₂ : Euclid3 → Vec3C) (hF₁ : ContDiffOn ℝ 1 F₁ U)
      (hF₂ : ContDiffOn ℝ 1 F₂ U) {r : Euclid3} (hr : r ∈ U) :
      classicalCurlVec3C (fun q ↦ F₁ q + F₂ q) r =
        classicalCurlVec3C F₁ r + classicalCurlVec3C F₂ r := by
    have hd1 (i : Fin 3) : DifferentiableAt ℝ (fun q ↦ F₁ q i) r :=
      (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp r
        ((hF₁.contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero)
    have hd2 (i : Fin 3) : DifferentiableAt ℝ (fun q ↦ F₂ q i) r :=
      (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp r
        ((hF₂.contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero)
    ext i; fin_cases i
    · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, PiLp.add_apply,
        pdC_add (hd1 _) (hd2 _)]; ring
    · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, PiLp.add_apply,
        pdC_add (hd1 _) (hd2 _)]; ring
    · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, PiLp.add_apply,
        pdC_add (hd1 _) (hd2 _)]; ring
  refine isMonochromaticMaxwell_iff.mpr ⟨hE₁.add hE₂, hH₁.add hH₂, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hcurl_add E₁ E₂ hE₁ hE₂ hr, hcE₁ r hr, hcE₂ r hr, smul_add]
  · rw [hcurl_add H₁ H₂ hH₁ hH₂ hr, hcH₁ r hr, hcH₂ r hr, smul_add]

private lemma pdR_re_mul_conj {f g : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivReal j (fun q ↦ (f q * starRingEnd ℂ (g q)).re) r =
      (partialDerivComplex j f r * starRingEnd ℂ (g r) +
        f r * starRingEnd ℂ (partialDerivComplex j g r)).re := by
  have hcg : DifferentiableAt ℝ (fun q ↦ starRingEnd ℂ (g q)) r :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp r hg
  have hre : fderiv ℝ (fun q ↦ (f q * starRingEnd ℂ (g q)).re) r =
      Complex.reCLM.comp (fderiv ℝ (fun q ↦ f q * starRingEnd ℂ (g q)) r) :=
    (Complex.reCLM.hasFDerivAt.comp r (hf.mul hcg).hasFDerivAt).fderiv
  have hcg_fd : fderiv ℝ (fun q ↦ starRingEnd ℂ (g q)) r =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g r) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp r hg.hasFDerivAt).fderiv
  rw [partialDerivReal_apply, hre, ContinuousLinearMap.comp_apply, fderiv_fun_mul hf hcg]
  simp [hcg_fd, partialDerivComplex_apply]; ring

private lemma pdR_sub {f g : Euclid3 → ℝ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivReal j (fun q ↦ f q - g q) r =
      partialDerivReal j f r - partialDerivReal j g r := by
  rw [partialDerivReal_apply, fderiv_fun_sub hf hg]; rfl

private lemma pdR_poynting_at {E H : Euclid3 → Vec3C} {r : Euclid3}
    (hE : DifferentiableAt ℝ E r) (hH : DifferentiableAt ℝ H r) (m : Fin 3) :
    partialDerivReal m (fun q ↦ poyntingField E H q 0) r =
      (partialDerivComplex m (fun q ↦ E q 1) r * starRingEnd ℂ (H r 2) +
        E r 1 * starRingEnd ℂ (partialDerivComplex m (fun q ↦ H q 2) r) -
        partialDerivComplex m (fun q ↦ E q 2) r * starRingEnd ℂ (H r 1) -
        E r 2 * starRingEnd ℂ (partialDerivComplex m (fun q ↦ H q 1) r)).re ∧
    partialDerivReal m (fun q ↦ poyntingField E H q 1) r =
      (partialDerivComplex m (fun q ↦ E q 2) r * starRingEnd ℂ (H r 0) +
        E r 2 * starRingEnd ℂ (partialDerivComplex m (fun q ↦ H q 0) r) -
        partialDerivComplex m (fun q ↦ E q 0) r * starRingEnd ℂ (H r 2) -
        E r 0 * starRingEnd ℂ (partialDerivComplex m (fun q ↦ H q 2) r)).re ∧
    partialDerivReal m (fun q ↦ poyntingField E H q 2) r =
      (partialDerivComplex m (fun q ↦ E q 0) r * starRingEnd ℂ (H r 1) +
        E r 0 * starRingEnd ℂ (partialDerivComplex m (fun q ↦ H q 1) r) -
        partialDerivComplex m (fun q ↦ E q 1) r * starRingEnd ℂ (H r 0) -
        E r 1 * starRingEnd ℂ (partialDerivComplex m (fun q ↦ H q 0) r)).re := by
  have hEd (i : Fin 3) : DifferentiableAt ℝ (fun q ↦ E q i) r :=
    (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp r hE
  have hHd (i : Fin 3) : DifferentiableAt ℝ (fun q ↦ H q i) r :=
    (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp r hH
  have hrc (i j : Fin 3) : DifferentiableAt ℝ (fun q ↦ (E q i * starRingEnd ℂ (H q j)).re) r :=
    Complex.reCLM.differentiableAt.comp r
      ((hEd i).mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp r (hHd j)))
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun q ↦ poyntingField E H q 0) =
        fun q ↦ (E q 1 * starRingEnd ℂ (H q 2)).re - (E q 2 * starRingEnd ℂ (H q 1)).re by
          funext q; simp,
      pdR_sub (hrc 1 2) (hrc 2 1) m, pdR_re_mul_conj (hEd 1) (hHd 2) m,
      pdR_re_mul_conj (hEd 2) (hHd 1) m]
    simp only [Complex.add_re, Complex.sub_re]; ring
  · rw [show (fun q ↦ poyntingField E H q 1) =
        fun q ↦ (E q 2 * starRingEnd ℂ (H q 0)).re - (E q 0 * starRingEnd ℂ (H q 2)).re by
          funext q; simp,
      pdR_sub (hrc 2 0) (hrc 0 2) m, pdR_re_mul_conj (hEd 2) (hHd 0) m,
      pdR_re_mul_conj (hEd 0) (hHd 2) m]
    simp only [Complex.add_re, Complex.sub_re]; ring
  · rw [show (fun q ↦ poyntingField E H q 2) =
        fun q ↦ (E q 0 * starRingEnd ℂ (H q 1)).re - (E q 1 * starRingEnd ℂ (H q 0)).re by
          funext q; simp,
      pdR_sub (hrc 0 1) (hrc 1 0) m, pdR_re_mul_conj (hEd 0) (hHd 1) m,
      pdR_re_mul_conj (hEd 1) (hHd 0) m]
    simp only [Complex.add_re, Complex.sub_re]; ring

private lemma differentiableAt_poyntingField {E H : Euclid3 → Vec3C} {r : Euclid3}
    (hE : DifferentiableAt ℝ E r) (hH : DifferentiableAt ℝ H r) :
    DifferentiableAt ℝ (poyntingField E H) r := by
  have hEd (i : Fin 3) : DifferentiableAt ℝ (fun q ↦ E q i) r :=
    (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp r hE
  have hHd (i : Fin 3) : DifferentiableAt ℝ (fun q ↦ H q i) r :=
    (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp r hH
  have hrc (i j : Fin 3) : DifferentiableAt ℝ (fun q ↦ (E q i * starRingEnd ℂ (H q j)).re) r :=
    Complex.reCLM.differentiableAt.comp r
      ((hEd i).mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp r (hHd j)))
  have h0 : DifferentiableAt ℝ (fun q ↦ poyntingField E H q 0) r := by
    rw [show (fun q ↦ poyntingField E H q 0) =
        fun q ↦ (E q 1 * starRingEnd ℂ (H q 2)).re - (E q 2 * starRingEnd ℂ (H q 1)).re by
          funext q; simp]
    exact (hrc 1 2).sub (hrc 2 1)
  have h1 : DifferentiableAt ℝ (fun q ↦ poyntingField E H q 1) r := by
    rw [show (fun q ↦ poyntingField E H q 1) =
        fun q ↦ (E q 2 * starRingEnd ℂ (H q 0)).re - (E q 0 * starRingEnd ℂ (H q 2)).re by
          funext q; simp]
    exact (hrc 2 0).sub (hrc 0 2)
  have h2 : DifferentiableAt ℝ (fun q ↦ poyntingField E H q 2) r := by
    rw [show (fun q ↦ poyntingField E H q 2) =
        fun q ↦ (E q 0 * starRingEnd ℂ (H q 1)).re - (E q 1 * starRingEnd ℂ (H q 0)).re by
          funext q; simp]
    exact (hrc 0 1).sub (hrc 1 0)
  have hbasis : poyntingField E H = fun q ↦
      poyntingField E H q 0 • EuclideanSpace.single 0 1 +
      poyntingField E H q 1 • EuclideanSpace.single 1 1 +
      poyntingField E H q 2 • EuclideanSpace.single 2 1 := by
    funext q; ext i; fin_cases i <;> simp
  rw [hbasis]
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

private lemma contDiffOn_poyntingField {n : ℕ∞ω} {E H : Euclid3 → Vec3C} {U : Set Euclid3}
    (hE : ContDiffOn ℝ n E U) (hH : ContDiffOn ℝ n H U) :
    ContDiffOn ℝ n (poyntingField E H) U := by
  have hEc (i : Fin 3) : ContDiffOn ℝ n (fun q ↦ E q i) U :=
    (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp_contDiffOn hE
  have hHc (i : Fin 3) : ContDiffOn ℝ n (fun q ↦ H q i) U :=
    (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp_contDiffOn hH
  have hrc (i j : Fin 3) : ContDiffOn ℝ n (fun q ↦ (E q i * starRingEnd ℂ (H q j)).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn
      ((hEc i).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hHc j)))
  have h0 : ContDiffOn ℝ n (fun q ↦ poyntingField E H q 0) U := by
    rw [show (fun q ↦ poyntingField E H q 0) =
        fun q ↦ (E q 1 * starRingEnd ℂ (H q 2)).re - (E q 2 * starRingEnd ℂ (H q 1)).re by
          funext q; simp]
    exact (hrc 1 2).sub (hrc 2 1)
  have h1 : ContDiffOn ℝ n (fun q ↦ poyntingField E H q 1) U := by
    rw [show (fun q ↦ poyntingField E H q 1) =
        fun q ↦ (E q 2 * starRingEnd ℂ (H q 0)).re - (E q 0 * starRingEnd ℂ (H q 2)).re by
          funext q; simp]
    exact (hrc 2 0).sub (hrc 0 2)
  have h2 : ContDiffOn ℝ n (fun q ↦ poyntingField E H q 2) U := by
    rw [show (fun q ↦ poyntingField E H q 2) =
        fun q ↦ (E q 0 * starRingEnd ℂ (H q 1)).re - (E q 1 * starRingEnd ℂ (H q 0)).re by
          funext q; simp]
    exact (hrc 0 1).sub (hrc 1 0)
  have hbasis : poyntingField E H = fun q ↦
      poyntingField E H q 0 • EuclideanSpace.single 0 1 +
      poyntingField E H q 1 • EuclideanSpace.single 1 1 +
      poyntingField E H q 2 • EuclideanSpace.single 2 1 := by
    funext q; ext i; fin_cases i <;> simp
  rw [hbasis]
  exact ((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add (h2.smul contDiffOn_const)

private lemma isInvariantPlaneYZero_of_eOscillation {E H : Euclid3 → Vec3C}
    (hSym : IsEOscillationMirrorField E H) :
    IsInvariantPlaneYZero (poyntingField E H) := by
  rw [isInvariantPlaneYZero_iff]
  intro x z
  have hfix : reflectY (WithLp.toLp 2 ![x, 0, z]) = WithLp.toLp 2 ![x, 0, z] := by
    ext i; fin_cases i <;> simp
  have hodd := poyntingField_reflectY_one_of_eOscillation hSym (WithLp.toLp 2 ![x, 0, z])
  rw [hfix] at hodd
  linarith

private lemma eOscillationMirror_yZero_props {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hEd : DifferentiableAt ℝ E r₀) (hHd : DifferentiableAt ℝ H r₀)
    (hSym : IsEOscillationMirrorField E H) (hy0 : r₀ 1 = 0) :
    E r₀ 1 = 0 ∧ H r₀ 0 = 0 ∧ H r₀ 2 = 0 ∧
      jacobian3D (poyntingField E H) r₀ 1 0 = 0 ∧
      jacobian3D (poyntingField E H) r₀ 1 2 = 0 := by
  have hfix : reflectY r₀ = r₀ := by ext i; fin_cases i <;> simp [hy0]
  obtain ⟨_, hE1, _, hH0, _, hH2⟩ := isEOscillationMirrorField_iff.mp hSym r₀
  rw [hfix] at hE1 hH0 hH2
  have hz (z : ℂ) (h : z = -z) : z = 0 := by
    have h2 : (2 : ℂ) * z = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  obtain ⟨hJ10, hJ12⟩ := jacobian3D_invariantPlane_entries
    (differentiableAt_poyntingField hEd hHd) (isInvariantPlaneYZero_of_eOscillation hSym) hy0
  exact ⟨hz _ hE1, hz _ hH0, hz _ hH2, hJ10, hJ12⟩

private lemma poyntingField_dual_eq (E H : Euclid3 → Vec3C) :
    poyntingField H (fun q ↦ -E q) = poyntingField E H := by
  funext r; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, poyntingField_apply,
      poyntingVecAt_apply_zero, poyntingVecAt_apply_one, poyntingVecAt_apply_two,
      PiLp.neg_apply, map_neg, mul_neg, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] <;> ring

private lemma maxwell_dual_of_hOscillation {U : Set Euclid3} {k : ℝ} {ε μ : ℂ}
    {E H : Euclid3 → Vec3C}
    (hMax : IsMonochromaticMaxwell k ε μ E H U)
    (hSym : IsHOscillationMirrorField E H) :
    IsMonochromaticMaxwell k μ ε H (fun q ↦ -E q) U ∧
      IsEOscillationMirrorField H (fun q ↦ -E q) := by
  obtain ⟨hE_cd, hH_cd, hcE, hcH⟩ := isMonochromaticMaxwell_iff.mp hMax
  have hcurl_neg (r : Euclid3) :
      classicalCurlVec3C (fun q ↦ -E q) r = -classicalCurlVec3C E r := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, PiLp.neg_apply, pdC_neg]
      ring
    · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, PiLp.neg_apply, pdC_neg]
      ring
    · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, PiLp.neg_apply, pdC_neg]
      ring
  refine ⟨isMonochromaticMaxwell_iff.mpr ⟨hH_cd, hE_cd.neg, fun r hr ↦ ?_, fun r hr ↦ ?_⟩, ?_⟩
  · rw [hcH r hr, smul_neg, neg_smul]
  · rw [hcurl_neg r, hcE r hr, neg_smul]
  · rw [isEOscillationMirrorField_iff]
    intro r
    obtain ⟨hE0, hE1, hE2, hH0, hH1, hH2⟩ := isHOscillationMirrorField_iff.mp hSym r
    simp only [PiLp.neg_apply, hE0, hE1, hE2, hH0, hH1, hH2, neg_neg, true_and]

private lemma jacobian2D_slice_poynting {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hEd : DifferentiableAt ℝ E (embedXY p₀)) (hHd : DifferentiableAt ℝ H (embedXY p₀))
    (n m : Fin 2) :
    jacobian2D (planarSliceField (poyntingField E H)) p₀ n m =
      jacobian3D (poyntingField E H) (embedXY p₀)
        (if n = 0 then (0 : Fin 3) else 1) (if m = 0 then (0 : Fin 3) else 1) := by
  have hcomp : (fun p ↦ planarSliceField (poyntingField E H) p n) =
      (fun r ↦ poyntingField E H r (if n = 0 then (0 : Fin 3) else 1)) ∘ embXYCLM := by
    funext p; fin_cases n <;> simp [embXYCLM_eq]
  have hSd : DifferentiableAt ℝ
      (fun r ↦ poyntingField E H r (if n = 0 then (0 : Fin 3) else 1)) (embedXY p₀) :=
    ((EuclideanSpace.proj (if n = 0 then (0 : Fin 3) else 1) :
      Euclid3 →L[ℝ] ℝ).differentiableAt).comp (embedXY p₀)
      (differentiableAt_poyntingField hEd hHd)
  rw [jacobian2D_apply, partialDeriv2D_apply, hcomp,
    fderiv_comp p₀ (by simpa [embXYCLM_eq] using hSd) embXYCLM.differentiableAt,
    ContinuousLinearMap.comp_apply, embXYCLM.fderiv, embXYCLM_single m, embXYCLM_eq,
    jacobian3D_apply, partialDerivReal_apply]

private lemma hField_inPlane_entries (k εr : ℝ) (e0 e2 q0 q2 : ℂ) :
    (-(e2 * starRingEnd ℂ (q0 - Complex.I * (k : ℂ) * (εr : ℂ) * e2))).re =
      -(e2 * starRingEnd ℂ q0).re ∧
    (e0 * starRingEnd ℂ (q2 + Complex.I * (k : ℂ) * (εr : ℂ) * e0)).re =
      (e0 * starRingEnd ℂ q2).re ∧
    (-(e2 * starRingEnd ℂ (q2 + Complex.I * (k : ℂ) * (εr : ℂ) * e0))).re =
      -(e2 * starRingEnd ℂ q2).re + k * εr * (e0 * starRingEnd ℂ e2).im ∧
    (e0 * starRingEnd ℂ (q0 - Complex.I * (k : ℂ) * (εr : ℂ) * e2)).re =
      (e0 * starRingEnd ℂ q0).re - k * εr * (e0 * starRingEnd ℂ e2).im := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : -(e2 * starRingEnd ℂ (q0 - Complex.I * (k : ℂ) * (εr : ℂ) * e2)) =
        -(e2 * starRingEnd ℂ q0) -
          ((k * εr : ℝ) : ℂ) * (Complex.I * (e2 * starRingEnd ℂ e2)) := by
      rw [map_sub, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hc, Complex.mul_conj, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul,
      Complex.I_mul_re, Complex.ofReal_im]
    ring
  · have hc : e0 * starRingEnd ℂ (q2 + Complex.I * (k : ℂ) * (εr : ℂ) * e0) =
        e0 * starRingEnd ℂ q2 -
          ((k * εr : ℝ) : ℂ) * (Complex.I * (e0 * starRingEnd ℂ e0)) := by
      rw [map_add, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hc, Complex.mul_conj, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.I_mul_re, Complex.ofReal_im]
    ring
  · have hc : -(e2 * starRingEnd ℂ (q2 + Complex.I * (k : ℂ) * (εr : ℂ) * e0)) =
        -(e2 * starRingEnd ℂ q2) +
          ((k * εr : ℝ) : ℂ) * (Complex.I * starRingEnd ℂ (e0 * starRingEnd ℂ e2)) := by
      rw [map_add, map_mul, map_mul, map_mul, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.ofReal_mul]
      ring
    rw [hc, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.conj_im]
    ring
  · have hc : e0 * starRingEnd ℂ (q0 - Complex.I * (k : ℂ) * (εr : ℂ) * e2) =
        e0 * starRingEnd ℂ q0 +
          ((k * εr : ℝ) : ℂ) * (Complex.I * (e0 * starRingEnd ℂ e2)) := by
      rw [map_sub, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hc, Complex.add_re, Complex.re_ofReal_mul, Complex.I_mul_re]
    ring

/-! ### 2. 3D Maxwell Sufficient Criteria on Open Domains -/

/-- **3D Maxwell sufficient criterion for an H-field-induced focus-saddle**: at an H-field-induced
singularity on the invariant plane $y = 0$ inside an open domain $U \subseteq \mathbb{R}^3$ of a
lossless E-oscillation mirror-symmetric monochromatic Maxwell field with non-zero transversal
eigenvalue $J_{11} \neq 0$, if the transversal magnetic derivatives $\partial_y H_x$ and
$\partial_y H_z$ are sufficiently small relative to the in-plane electric polarization spin
$|k\,\mathrm{Re}(\varepsilon)\,\mathrm{Im}(E_x \overline{E_z})|$, then the singularity is a 3D
focus-saddle. -/
theorem focusSaddle3D_of_hFieldInduced_transversal_small
    {U : Set Euclid3} {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀ : r₀ ∈ U) (hy0 : r₀ 1 = 0)
    (hε_im : ε.im = 0) (hμ_im : μ.im = 0)
    (hMax : IsMonochromaticMaxwell k ε μ E H U)
    (hSym : IsEOscillationMirrorField E H)
    (hHI : IsHFieldInduced E H r₀)
    (h11 : jacobian3D (poyntingField E H) r₀ 1 1 ≠ 0)
    (hsmall :
      5 * ((‖E r₀ 0‖ + ‖E r₀ 2‖) *
          (‖partialDerivComplex 1 (fun q ↦ H q 0) r₀‖ +
            ‖partialDerivComplex 1 (fun q ↦ H q 2) r₀‖)) <
        2 * |k * ε.re * (E r₀ 0 * starRingEnd ℂ (E r₀ 2)).im|) :
    IsFocusSaddle3D (jacobian3D (poyntingField E H) r₀) := by
  obtain ⟨hE_cd, hH_cd, _, hcH⟩ := isMonochromaticMaxwell_iff.mp hMax
  have hEd : DifferentiableAt ℝ E r₀ :=
    (hE_cd.contDiffAt (hU.mem_nhds hr₀)).differentiableAt one_ne_zero
  have hHd : DifferentiableAt ℝ H r₀ :=
    (hH_cd.contDiffAt (hU.mem_nhds hr₀)).differentiableAt one_ne_zero
  obtain ⟨hE1_0, _, _, hJ10, hJ12⟩ := eOscillationMirror_yZero_props hEd hHd hSym hy0
  have hH_0 : H r₀ = 0 := (isHFieldInduced_iff.mp hHI).2
  have htr : (jacobian3D (poyntingField E H) r₀).trace = 0 := by
    rw [trace_jacobian3D]
    exact div3D_poyntingField_eq_zero_of_lossless hU hMax hε_im hμ_im hr₀
  let J := jacobian3D (poyntingField E H) r₀
  have htr' : J 0 0 + J 1 1 + J 2 2 = 0 := by
    simpa [J, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  let q0 := partialDerivComplex 1 (fun q ↦ H q 0) r₀
  let q2 := partialDerivComplex 1 (fun q ↦ H q 2) r₀
  let Ω := k * ε.re * (E r₀ 0 * starRingEnd ℂ (E r₀ 2)).im
  have hε_eq : ε = (ε.re : ℂ) := Complex.ext rfl (by simpa using hε_im)
  have hdH1_0 : partialDerivComplex 0 (fun q ↦ H q 1) r₀ =
      q0 - Complex.I * (k : ℂ) * (ε.re : ℂ) * E r₀ 2 := by
    have h2 := congrArg (fun v : Vec3C ↦ v 2) (hcH r₀ hr₀)
    simp only [classicalCurlVec3C_apply_two, PiLp.smul_apply, smul_eq_mul] at h2
    rw [hε_eq] at h2
    linear_combination h2
  have hdH1_2 : partialDerivComplex 2 (fun q ↦ H q 1) r₀ =
      q2 + Complex.I * (k : ℂ) * (ε.re : ℂ) * E r₀ 0 := by
    have h0 := congrArg (fun v : Vec3C ↦ v 0) (hcH r₀ hr₀)
    simp only [classicalCurlVec3C_apply_zero, PiLp.smul_apply, smul_eq_mul] at h0
    rw [hε_eq] at h0
    linear_combination -h0
  obtain ⟨hId00, hId22, hId02, hId20⟩ := hField_inPlane_entries k ε.re (E r₀ 0) (E r₀ 2) q0 q2
  have hJ00 : J 0 0 = -(E r₀ 2 * starRingEnd ℂ q0).re := by
    dsimp only [J]
    rw [jacobian3D_apply, (pdR_poynting_at hEd hHd 0).1, hH_0, hE1_0, hdH1_0]
    simp only [PiLp.zero_apply, map_zero, zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
    exact hId00
  have hJ22 : J 2 2 = (E r₀ 0 * starRingEnd ℂ q2).re := by
    dsimp only [J]
    rw [jacobian3D_apply, (pdR_poynting_at hEd hHd 2).2.2, hH_0, hE1_0, hdH1_2]
    simp only [PiLp.zero_apply, map_zero, mul_zero, zero_mul, zero_add, sub_zero]
    exact hId22
  have hJ02 : J 0 2 = -(E r₀ 2 * starRingEnd ℂ q2).re + Ω := by
    dsimp only [J, Ω]
    rw [jacobian3D_apply, (pdR_poynting_at hEd hHd 2).1, hH_0, hE1_0, hdH1_2]
    simp only [PiLp.zero_apply, map_zero, zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
    exact hId02
  have hJ20 : J 2 0 = (E r₀ 0 * starRingEnd ℂ q0).re - Ω := by
    dsimp only [J, Ω]
    rw [jacobian3D_apply, (pdR_poynting_at hEd hHd 0).2.2, hH_0, hE1_0, hdH1_0]
    simp only [PiLp.zero_apply, map_zero, mul_zero, zero_mul, zero_add, sub_zero]
    exact hId20
  let t := (‖E r₀ 0‖ + ‖E r₀ 2‖) * (‖q0‖ + ‖q2‖)
  have hbnd (z w : ℂ) : |(z * starRingEnd ℂ w).re| ≤ ‖z‖ * ‖w‖ :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have hb0 := abs_le.mp (((abs_neg _).trans_le (hbnd (E r₀ 2) q2)).trans
    (by nlinarith [norm_nonneg (E r₀ 0), norm_nonneg (E r₀ 2), norm_nonneg q0, norm_nonneg q2] :
      ‖E r₀ 2‖ * ‖q2‖ ≤ t))
  have hc0 := abs_le.mp ((hbnd (E r₀ 0) q0).trans
    (by nlinarith [norm_nonneg (E r₀ 0), norm_nonneg (E r₀ 2), norm_nonneg q0, norm_nonneg q2] :
      ‖E r₀ 0‖ * ‖q0‖ ≤ t))
  have had : |J 0 0 - J 2 2| ≤ t := by
    have h1 : |J 0 0 - J 2 2| ≤ |J 0 0| + |J 2 2| := abs_sub _ _
    have h2 : |J 0 0| ≤ ‖E r₀ 2‖ * ‖q0‖ := by rw [hJ00, abs_neg]; exact hbnd _ _
    have h3 : |J 2 2| ≤ ‖E r₀ 0‖ * ‖q2‖ := by rw [hJ22]; exact hbnd _ _
    nlinarith [norm_nonneg (E r₀ 0), norm_nonneg (E r₀ 2), norm_nonneg q0, norm_nonneg q2]
  have had_lu := abs_le.mp had
  have ht0 : 0 ≤ t := mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hdisc : planarDiscriminant (inPlaneSubmatrix J) < 0 := by
    simp only [planarDiscriminant_apply, inPlaneSubmatrix_zero_zero, inPlaneSubmatrix_zero_one,
      inPlaneSubmatrix_one_zero, inPlaneSubmatrix_one_one, hJ02, hJ20]
    rcases le_total 0 Ω with hΩ | hΩ
    · have habs : |Ω| = Ω := abs_of_nonneg hΩ
      rw [habs] at hsmall
      nlinarith
    · have habs : |Ω| = -Ω := abs_of_nonpos hΩ
      rw [habs] at hsmall
      nlinarith
  change IsFocusSaddle3D J
  rw [isFocusSaddle3D_iff]
  refine ⟨hJ10, hJ12, isPlanarFocus_iff.mpr ⟨?_, hdisc⟩, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, inPlaneSubmatrix_zero_zero,
      inPlaneSubmatrix_one_one]
    intro h0; apply h11; change J 1 1 = 0; linarith
  · rw [gamma3D_apply, show J 0 0 + J 2 2 = -J 1 1 by linarith,
      show J 1 1 * (-J 1 1 / 2) = -(J 1 1 ^ 2) / 2 by ring]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero h11)) zero_lt_two

/-- **3D Maxwell sufficient criterion for an E-field-induced focus-saddle**: electromagnetic dual
of `focusSaddle3D_of_hFieldInduced_transversal_small` for an E-field-induced singularity on the
H-oscillation mirror plane $y = 0$. -/
theorem focusSaddle3D_of_eFieldInduced_transversal_small
    {U : Set Euclid3} {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀ : r₀ ∈ U) (hy0 : r₀ 1 = 0)
    (hε_im : ε.im = 0) (hμ_im : μ.im = 0)
    (hMax : IsMonochromaticMaxwell k ε μ E H U)
    (hSym : IsHOscillationMirrorField E H)
    (hEI : IsEFieldInduced E H r₀)
    (h11 : jacobian3D (poyntingField E H) r₀ 1 1 ≠ 0)
    (hsmall :
      5 * ((‖H r₀ 0‖ + ‖H r₀ 2‖) *
          (‖partialDerivComplex 1 (fun q ↦ E q 0) r₀‖ +
            ‖partialDerivComplex 1 (fun q ↦ E q 2) r₀‖)) <
        2 * |k * μ.re * (H r₀ 0 * starRingEnd ℂ (H r₀ 2)).im|) :
    IsFocusSaddle3D (jacobian3D (poyntingField E H) r₀) := by
  obtain ⟨hMax', hSym'⟩ := maxwell_dual_of_hOscillation hMax hSym
  have hHI' : IsHFieldInduced H (fun q ↦ -E q) r₀ := by
    obtain ⟨hS0, hE0⟩ := isEFieldInduced_iff.mp hEI
    exact isHFieldInduced_iff.mpr ⟨by rwa [poyntingField_dual_eq], by simp [hE0]⟩
  rw [← poyntingField_dual_eq E H] at h11 ⊢
  refine focusSaddle3D_of_hFieldInduced_transversal_small hU hr₀ hy0 hμ_im hε_im hMax' hSym'
    hHI' h11 ?_
  rw [show (fun q ↦ (-E q) 0) = fun q ↦ -E q 0 from rfl,
    show (fun q ↦ (-E q) 2) = fun q ↦ -E q 2 from rfl,
    pdC_neg, pdC_neg, norm_neg, norm_neg]
  exact hsmall

/-- **3D Maxwell sufficient criterion for a polarization-induced in-plane saddle**: at a
non-degenerate polarization-induced singularity on the invariant plane $y = 0$ inside an open
domain $U \subseteq \mathbb{R}^3$ of a lossless E-oscillation mirror-symmetric monochromatic
Maxwell field with $C^2$ magnetic field on $U$, if the transversal normal derivatives
$\partial_y E_y$, $\partial_y H_x$, and $\partial_y H_z$ vanish at $\mathbf{r}_0$, then the
in-plane $(x, z)$ Jacobian submatrix has zero trace and is a planar saddle. -/
theorem planarSaddle_of_polarizationInduced_transversal_zero
    {U : Set Euclid3} {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀ : r₀ ∈ U) (hy0 : r₀ 1 = 0)
    (hk : 0 < k) (hε_im : ε.im = 0) (hε_re : ε.re ≠ 0) (hμ_im : μ.im = 0)
    (hH2 : ContDiffOn ℝ 2 H U)
    (hMax : IsMonochromaticMaxwell k ε μ E H U)
    (hSym : IsEOscillationMirrorField E H)
    (hPI : IsPolarizationInduced E H r₀)
    (hdE1 : partialDerivComplex 1 (fun q ↦ E q 1) r₀ = 0)
    (hdH0 : partialDerivComplex 1 (fun q ↦ H q 0) r₀ = 0)
    (hdH2 : partialDerivComplex 1 (fun q ↦ H q 2) r₀ = 0)
    (hdet : (inPlaneSubmatrix (jacobian3D (poyntingField E H) r₀)).det ≠ 0) :
    (inPlaneSubmatrix (jacobian3D (poyntingField E H) r₀)).trace = 0 ∧
      IsPlanarSaddle (inPlaneSubmatrix (jacobian3D (poyntingField E H) r₀)) := by
  have hnhds : U ∈ 𝓝 r₀ := hU.mem_nhds hr₀
  obtain ⟨hE_cd, _, _, hcH⟩ := isMonochromaticMaxwell_iff.mp hMax
  have hEd : DifferentiableAt ℝ E r₀ := (hE_cd.contDiffAt hnhds).differentiableAt one_ne_zero
  have hH2_at : ContDiffAt ℝ 2 H r₀ := hH2.contDiffAt hnhds
  have hHd : DifferentiableAt ℝ H r₀ := hH2_at.differentiableAt two_ne_zero
  obtain ⟨hE1_0, hH0_0, hH2_0, _, _⟩ := eOscillationMirror_yZero_props hEd hHd hSym hy0
  obtain ⟨hS0, _, hHne⟩ := isPolarizationInduced_iff.mp hPI
  have hH1_ne : H r₀ 1 ≠ 0 := by
    intro h1; apply hHne; ext i; fin_cases i
    · exact hH0_0
    · exact h1
    · exact hH2_0
  have hε_eq : ε = (ε.re : ℂ) := Complex.ext rfl (by simpa using hε_im)
  have hdivE : partialDerivComplex 0 (fun q ↦ E q 0) r₀ +
      partialDerivComplex 1 (fun q ↦ E q 1) r₀ +
      partialDerivComplex 2 (fun q ↦ E q 2) r₀ = 0 := by
    have hH2c (c : Fin 3) : ContDiffAt ℝ 2 (fun q ↦ H q c) r₀ :=
      (((EuclideanSpace.proj c : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffAt).comp
        r₀ hH2_at
    have hdf (c : Fin 3) : DifferentiableAt ℝ (fderiv ℝ (fun q ↦ H q c)) r₀ :=
      ((hH2c c).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hpdHd (a c : Fin 3) : DifferentiableAt ℝ (partialDerivComplex a (fun q ↦ H q c)) r₀ := by
      rw [funext (partialDerivComplex_apply a (fun q ↦ H q c))]
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single a 1)).differentiableAt.comp
        r₀ (hdf c)
    have hsymH (a b c : Fin 3) :
        partialDerivComplex a (partialDerivComplex b (fun q ↦ H q c)) r₀ =
          partialDerivComplex b (partialDerivComplex a (fun q ↦ H q c)) r₀ := by
      rw [partialDerivComplex_apply, partialDerivComplex_apply,
        funext (partialDerivComplex_apply b (fun q ↦ H q c)),
        funext (partialDerivComplex_apply a (fun q ↦ H q c))]
      simp only [fderiv_clm_apply (hdf c) (differentiableAt_const _),
        fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact ((hH2c c).isSymmSndFDerivAt (by norm_num)).eq _ _
    have hEdc (j : Fin 3) : DifferentiableAt ℝ (fun q ↦ E q j) r₀ :=
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp r₀ hEd
    have hcj (j : Fin 3) :
        partialDerivComplex j (fun q ↦ classicalCurlVec3C H q j) r₀ =
          -(Complex.I * (k : ℂ) * ε) * partialDerivComplex j (fun q ↦ E q j) r₀ := by
      have hev : (fun q ↦ classicalCurlVec3C H q j) =ᶠ[𝓝 r₀]
          fun q ↦ -(Complex.I * (k : ℂ) * ε) * E q j := by
        filter_upwards [hnhds] with q hq
        simpa using congrArg (fun v : Vec3C ↦ v j) (hcH q hq)
      rw [partialDerivComplex_apply, hev.fderiv_eq, ← partialDerivComplex_apply,
        pdC_cmul _ (hEdc j) j]
    have hc0 := hcj 0; have hc1 := hcj 1; have hc2 := hcj 2
    simp only [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two] at hc0 hc1 hc2
    rw [pdC_sub (hpdHd 1 2) (hpdHd 2 1) 0] at hc0
    rw [pdC_sub (hpdHd 2 0) (hpdHd 0 2) 1] at hc1
    rw [pdC_sub (hpdHd 0 1) (hpdHd 1 0) 2] at hc2
    have hsum : -(Complex.I * (k : ℂ) * ε) *
        (partialDerivComplex 0 (fun q ↦ E q 0) r₀ + partialDerivComplex 1 (fun q ↦ E q 1) r₀ +
          partialDerivComplex 2 (fun q ↦ E q 2) r₀) = 0 := by
      have s01 := hsymH 0 1 2; have s02 := hsymH 0 2 1; have s12 := hsymH 1 2 0
      linear_combination -hc0 - hc1 - hc2 + s01 - s02 + s12
    have hne : -(Complex.I * (k : ℂ) * ε) ≠ 0 := by
      rw [hε_eq, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne'))
        (Complex.ofReal_ne_zero.mpr hε_re)
    exact (mul_eq_zero.mp hsum).resolve_left hne
  have him_zero : (E r₀ 0 * starRingEnd ℂ (E r₀ 2)).im = 0 := by
    have hre0 : (E r₀ 0 * starRingEnd ℂ (H r₀ 1)).re = 0 := by
      have h := congrArg (fun v : Euclid3 ↦ v 2) hS0
      simpa [hE1_0, hH0_0] using h
    have hre2 : (E r₀ 2 * starRingEnd ℂ (H r₀ 1)).re = 0 := by
      have h := congrArg (fun v : Euclid3 ↦ v 0) hS0
      simp only [poyntingField_apply, poyntingVecAt_apply_zero, hE1_0, hH2_0, map_zero, mul_zero,
        zero_sub, Complex.neg_re, PiLp.zero_apply] at h
      linarith
    have hprod : ((E r₀ 0 * starRingEnd ℂ (H r₀ 1)) *
        starRingEnd ℂ (E r₀ 2 * starRingEnd ℂ (H r₀ 1))).im = 0 := by
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, hre0, hre2]; ring
    have heq : (E r₀ 0 * starRingEnd ℂ (H r₀ 1)) *
        starRingEnd ℂ (E r₀ 2 * starRingEnd ℂ (H r₀ 1)) =
        (Complex.normSq (H r₀ 1) : ℂ) * (E r₀ 0 * starRingEnd ℂ (E r₀ 2)) := by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.mul_conj]
      ring
    rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left (Complex.normSq_pos.mpr hH1_ne).ne'
  let J := jacobian3D (poyntingField E H) r₀
  have hJ11 : J 1 1 = 0 := by
    dsimp only [J]
    rw [jacobian3D_apply, (pdR_poynting_at hEd hHd 1).2.1, hH0_0, hH2_0, hdH0, hdH2]
    simp
  have htr_sub : (inPlaneSubmatrix J).trace = 0 := by
    have htr : J.trace = 0 := by
      rw [trace_jacobian3D]
      exact div3D_poyntingField_eq_zero_of_lossless hU hMax hε_im hμ_im hr₀
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at htr
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, inPlaneSubmatrix_zero_zero,
      inPlaneSubmatrix_one_one]
    linarith [hJ11]
  have hdH1_0 : partialDerivComplex 0 (fun q ↦ H q 1) r₀ =
      -Complex.I * (k : ℂ) * (ε.re : ℂ) * E r₀ 2 := by
    have h2 := congrArg (fun v : Vec3C ↦ v 2) (hcH r₀ hr₀)
    simp only [classicalCurlVec3C_apply_two, PiLp.smul_apply, smul_eq_mul,
      hdH0, sub_zero] at h2
    rw [hε_eq] at h2
    linear_combination h2
  have hdH1_2 : partialDerivComplex 2 (fun q ↦ H q 1) r₀ =
      Complex.I * (k : ℂ) * (ε.re : ℂ) * E r₀ 0 := by
    have h0 := congrArg (fun v : Vec3C ↦ v 0) (hcH r₀ hr₀)
    simp only [classicalCurlVec3C_apply_zero, PiLp.smul_apply, smul_eq_mul,
      hdH2, zero_sub] at h0
    rw [hε_eq] at h0
    linear_combination -h0
  have hdE2 : partialDerivComplex 2 (fun q ↦ E q 2) r₀ =
      -partialDerivComplex 0 (fun q ↦ E q 0) r₀ := by
    rw [hdE1, add_zero] at hdivE; linear_combination hdivE
  have hsymJ : J 0 2 = J 2 0 := by
    have h02 : J 0 2 = -(partialDerivComplex 2 (fun q ↦ E q 2) r₀ * starRingEnd ℂ (H r₀ 1) +
        E r₀ 2 * starRingEnd ℂ (partialDerivComplex 2 (fun q ↦ H q 1) r₀)).re := by
      simp only [J, jacobian3D_apply, (pdR_poynting_at hEd hHd 2).1, hE1_0, hH2_0,
        map_zero, mul_zero, zero_mul, add_zero, zero_sub]
      rw [← Complex.neg_re]; congr 1; ring
    have h20 : J 2 0 = (partialDerivComplex 0 (fun q ↦ E q 0) r₀ * starRingEnd ℂ (H r₀ 1) +
        E r₀ 0 * starRingEnd ℂ (partialDerivComplex 0 (fun q ↦ H q 1) r₀)).re := by
      simp only [J, jacobian3D_apply, (pdR_poynting_at hEd hHd 0).2.2, hE1_0, hH0_0,
        map_zero, mul_zero, zero_mul, sub_zero]
    have hdiff : J 0 2 - J 2 0 = 2 * k * ε.re * (E r₀ 0 * starRingEnd ℂ (E r₀ 2)).im := by
      rw [h02, h20, hdE2, hdH1_0, hdH1_2]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.neg_re,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith [show J 0 2 - J 2 0 = 0 by rw [hdiff, him_zero, mul_zero]]
  refine ⟨htr_sub, isPlanarSaddle_iff.mpr ?_⟩
  have h22 : J 2 2 = -J 0 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using
      eq_neg_of_add_eq_zero_right htr_sub
  have hdet_eq : (inPlaneSubmatrix J).det = -(J 0 0 ^ 2 + J 0 2 ^ 2) := by
    rw [Matrix.det_fin_two]; simp only [inPlaneSubmatrix_zero_zero, inPlaneSubmatrix_zero_one,
      inPlaneSubmatrix_one_zero, inPlaneSubmatrix_one_one, hsymJ, h22]; ring
  by_contra hge; push Not at hge; apply hdet
  nlinarith [sq_nonneg (J 0 0), sq_nonneg (J 0 2)]

/-- **3D Maxwell sufficient criterion for a polarization-induced saddle on an H-oscillation
mirror plane**: electromagnetic dual of `planarSaddle_of_polarizationInduced_transversal_zero`
under H-oscillation mirror symmetry across $y = 0$. -/
theorem planarSaddle_of_polarizationInduced_hOscillation_transversal_zero
    {U : Set Euclid3} {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hU : IsOpen U) (hr₀ : r₀ ∈ U) (hy0 : r₀ 1 = 0)
    (hk : 0 < k) (hε_im : ε.im = 0) (hμ_im : μ.im = 0) (hμ_re : μ.re ≠ 0)
    (hE2 : ContDiffOn ℝ 2 E U)
    (hMax : IsMonochromaticMaxwell k ε μ E H U)
    (hSym : IsHOscillationMirrorField E H)
    (hPI : IsPolarizationInduced E H r₀)
    (hdH1 : partialDerivComplex 1 (fun q ↦ H q 1) r₀ = 0)
    (hdE0 : partialDerivComplex 1 (fun q ↦ E q 0) r₀ = 0)
    (hdE2 : partialDerivComplex 1 (fun q ↦ E q 2) r₀ = 0)
    (hdet : (inPlaneSubmatrix (jacobian3D (poyntingField E H) r₀)).det ≠ 0) :
    (inPlaneSubmatrix (jacobian3D (poyntingField E H) r₀)).trace = 0 ∧
      IsPlanarSaddle (inPlaneSubmatrix (jacobian3D (poyntingField E H) r₀)) := by
  obtain ⟨hMax', hSym'⟩ := maxwell_dual_of_hOscillation hMax hSym
  have hPI' : IsPolarizationInduced H (fun q ↦ -E q) r₀ := by
    obtain ⟨hS0, hEne, hHne⟩ := isPolarizationInduced_iff.mp hPI
    exact isPolarizationInduced_iff.mpr ⟨by rwa [poyntingField_dual_eq], hHne, neg_ne_zero.mpr hEne⟩
  rw [← poyntingField_dual_eq E H] at hdet ⊢
  exact planarSaddle_of_polarizationInduced_transversal_zero hU hr₀ hy0 hk hμ_im hμ_re hε_im
    hE2.neg hMax' hSym' hPI' hdH1
    (by rw [show (fun q ↦ (-E q) 0) = fun q ↦ -E q 0 from rfl, pdC_neg, hdE0, neg_zero])
    (by rw [show (fun q ↦ (-E q) 2) = fun q ↦ -E q 2 from rfl, pdC_neg, hdE2, neg_zero]) hdet

/-! ### 3. Closed-Form Lossless Maxwell Counterexamples -/

private def modeE (κ : Euclid3) (e0 : Vec3C) (r : Euclid3) : Vec3C :=
  Complex.exp (Complex.I * ((κ 0 * r 0 + κ 1 * r 1 + κ 2 * r 2 : ℝ) : ℂ)) • e0

private lemma modeE_pdC (κ : Euclid3) (e0 : Vec3C) (m i : Fin 3) (r : Euclid3) :
    partialDerivComplex m (fun q ↦ modeE κ e0 q i) r =
      Complex.I * (κ m : ℂ) * modeE κ e0 r i := by
  have heq : (fun q ↦ modeE κ e0 q i) = fun q ↦
      e0 i * Complex.exp (Complex.I * ((κ 0 * q 0 + κ 1 * q 1 + κ 2 * q 2 : ℝ) : ℂ)) := by
    funext q; simp [modeE, mul_comm]
  rw [heq, pdC_cmul (e0 i) (((cd_linExp Complex.I κ (n := 1)).differentiable one_ne_zero) r) m,
    pdC_linExp Complex.I κ m r]
  simp only [modeE, PiLp.smul_apply, smul_eq_mul]; ring

private lemma modeE_cd (κ : Euclid3) (e0 : Vec3C) {n : ℕ∞ω} : ContDiff ℝ n (modeE κ e0) :=
  (cd_linExp Complex.I κ).smul contDiff_const

private lemma modeE_at_zero (κ : Euclid3) (e0 : Vec3C) : modeE κ e0 0 = e0 := by
  simp [modeE]

private lemma modeE_reflectY (κ : Euclid3) (e0 : Vec3C) (r : Euclid3) :
    modeE κ e0 (reflectY r) = modeE (reflectY κ) e0 r := by
  simp only [modeE, reflectY_apply_zero, reflectY_apply_one, reflectY_apply_two]
  congr 2; push_cast; ring

/-- Six-mode E-oscillation mirror-symmetric vacuum Maxwell family parameterized by
$(a_1, a_2, b_1, b_2, p_1, p_2) \in \mathbb{C}^6$ along the coordinate axes $(x, y, z)$. -/
private def sixMirrorE (a1 a2 b1 b2 p1 p2 : ℂ) (r : Euclid3) : Vec3C :=
  modeE (WithLp.toLp 2 ![0, 0, 1]) (WithLp.toLp 2 ![a1, 0, 0]) r +
  modeE (WithLp.toLp 2 ![0, 0, -1]) (WithLp.toLp 2 ![a2, 0, 0]) r +
  modeE (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 0, b1]) r +
  modeE (WithLp.toLp 2 ![-1, 0, 0]) (WithLp.toLp 2 ![0, 0, b2]) r +
  modeE (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![p1, 0, p2]) r +
  modeE (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![p1, 0, p2]) r

private def sixMirrorH (a1 a2 b1 b2 p1 p2 : ℂ) (r : Euclid3) : Vec3C :=
  modeE (WithLp.toLp 2 ![0, 0, 1]) (WithLp.toLp 2 ![0, a1, 0]) r +
  modeE (WithLp.toLp 2 ![0, 0, -1]) (WithLp.toLp 2 ![0, -a2, 0]) r +
  modeE (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, -b1, 0]) r +
  modeE (WithLp.toLp 2 ![-1, 0, 0]) (WithLp.toLp 2 ![0, b2, 0]) r +
  modeE (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![p2, 0, -p1]) r +
  modeE (WithLp.toLp 2 ![0, -1, 0]) (WithLp.toLp 2 ![-p2, 0, p1]) r

private lemma sixMirrorH_contDiff (a1 a2 b1 b2 p1 p2 : ℂ) {n : ℕ∞ω} :
    ContDiff ℝ n (sixMirrorH a1 a2 b1 b2 p1 p2) := by
  unfold sixMirrorH
  exact (((((modeE_cd _ _).add (modeE_cd _ _)).add (modeE_cd _ _)).add
    (modeE_cd _ _)).add (modeE_cd _ _)).add (modeE_cd _ _)

private lemma sixMirror_spec (a1 a2 b1 b2 p1 p2 : ℂ) :
    let E := sixMirrorE a1 a2 b1 b2 p1 p2
    let H := sixMirrorH a1 a2 b1 b2 p1 p2
    let Ex := a1 + a2 + 2 * p1
    let Ez := b1 + b2 + 2 * p2
    let Hy := a1 - a2 - b1 + b2
    IsMonochromaticMaxwell 1 1 1 E H univ ∧
    IsEOscillationMirrorField E H ∧
    E 0 = WithLp.toLp 2 ![Ex, 0, Ez] ∧
    H 0 = WithLp.toLp 2 ![0, Hy, 0] ∧
    partialDerivComplex 1 (fun q ↦ E q 1) 0 = 0 ∧
    partialDerivComplex 1 (fun q ↦ H q 0) 0 = 2 * Complex.I * p2 ∧
    partialDerivComplex 1 (fun q ↦ H q 2) 0 = -2 * Complex.I * p1 ∧
    jacobian3D (poyntingField E H) 0 0 0 =
      (-(Complex.I * (b1 - b2) * starRingEnd ℂ Hy +
          Ez * starRingEnd ℂ (-Complex.I * (b1 + b2)))).re ∧
    jacobian3D (poyntingField E H) 0 0 1 = 0 ∧
    jacobian3D (poyntingField E H) 0 0 2 =
      (-(Ez * starRingEnd ℂ (Complex.I * (a1 + a2)))).re ∧
    jacobian3D (poyntingField E H) 0 1 0 = 0 ∧
    jacobian3D (poyntingField E H) 0 1 1 =
      (Ez * starRingEnd ℂ (2 * Complex.I * p2) -
        Ex * starRingEnd ℂ (-2 * Complex.I * p1)).re ∧
    jacobian3D (poyntingField E H) 0 1 2 = 0 ∧
    jacobian3D (poyntingField E H) 0 2 0 =
      (Ex * starRingEnd ℂ (-Complex.I * (b1 + b2))).re ∧
    jacobian3D (poyntingField E H) 0 2 1 = 0 ∧
    jacobian3D (poyntingField E H) 0 2 2 =
      (Complex.I * (a1 - a2) * starRingEnd ℂ Hy +
        Ex * starRingEnd ℂ (Complex.I * (a1 + a2))).re := by
  intro E H Ex Ez Hy
  let κ1 : Euclid3 := WithLp.toLp 2 ![0, 0, 1]
  let κ2 : Euclid3 := WithLp.toLp 2 ![0, 0, -1]
  let κ3 : Euclid3 := WithLp.toLp 2 ![1, 0, 0]
  let κ4 : Euclid3 := WithLp.toLp 2 ![-1, 0, 0]
  let κ5 : Euclid3 := WithLp.toLp 2 ![0, 1, 0]
  let κ6 : Euclid3 := WithLp.toLp 2 ![0, -1, 0]
  have hMax : IsMonochromaticMaxwell 1 1 1 E H univ :=
    maxwell_add isOpen_univ (maxwell_add isOpen_univ (maxwell_add isOpen_univ
      (maxwell_add isOpen_univ (maxwell_add isOpen_univ
        (planeWave_maxwell (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp))
        (planeWave_maxwell (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)))
        (planeWave_maxwell (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)))
        (planeWave_maxwell (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)))
        (planeWave_maxwell (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)))
        (planeWave_maxwell (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp))
  have hSym : IsEOscillationMirrorField E H := by
    rw [isEOscillationMirrorField_iff]
    intro r
    have hr1 : reflectY κ1 = κ1 := by ext i; fin_cases i <;> simp [κ1]
    have hr2 : reflectY κ2 = κ2 := by ext i; fin_cases i <;> simp [κ2]
    have hr3 : reflectY κ3 = κ3 := by ext i; fin_cases i <;> simp [κ3]
    have hr4 : reflectY κ4 = κ4 := by ext i; fin_cases i <;> simp [κ4]
    have hr5 : reflectY κ5 = κ6 := by ext i; fin_cases i <;> simp [κ5, κ6]
    have hr6 : reflectY κ6 = κ5 := by ext i; fin_cases i <;> simp [κ5, κ6]
    dsimp only [E, H, sixMirrorE, sixMirrorH]
    simp only [PiLp.add_apply, modeE_reflectY]
    rw [show reflectY (WithLp.toLp 2 ![0, 0, 1]) = κ1 from hr1,
      show reflectY (WithLp.toLp 2 ![0, 0, -1]) = κ2 from hr2,
      show reflectY (WithLp.toLp 2 ![1, 0, 0]) = κ3 from hr3,
      show reflectY (WithLp.toLp 2 ![-1, 0, 0]) = κ4 from hr4,
      show reflectY (WithLp.toLp 2 ![0, 1, 0]) = κ6 from hr5,
      show reflectY (WithLp.toLp 2 ![0, -1, 0]) = κ5 from hr6]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [modeE, κ1, κ2, κ3, κ4, κ5, κ6] <;> ring
  have hE0 : E 0 = WithLp.toLp 2 ![Ex, 0, Ez] := by
    ext i; fin_cases i <;> simp [E, sixMirrorE, modeE_at_zero, Ex, Ez] <;> ring
  have hH0 : H 0 = WithLp.toLp 2 ![0, Hy, 0] := by
    ext i; fin_cases i <;> simp [H, sixMirrorH, modeE_at_zero, Hy]; ring
  have hEd : DifferentiableAt ℝ E 0 :=
    ((isMonochromaticMaxwell_iff.mp hMax).1.contDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  have hHd : DifferentiableAt ℝ H 0 :=
    ((isMonochromaticMaxwell_iff.mp hMax).2.1.contDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  have hpd_sum (m i : Fin 3) (v1 v2 v3 v4 v5 v6 : Vec3C) :
      partialDerivComplex m
        (fun q ↦ (modeE κ1 v1 q + modeE κ2 v2 q + modeE κ3 v3 q +
          modeE κ4 v4 q + modeE κ5 v5 q + modeE κ6 v6 q) i) 0 =
        Complex.I * ((κ1 m : ℂ) * v1 i + (κ2 m : ℂ) * v2 i + (κ3 m : ℂ) * v3 i +
          (κ4 m : ℂ) * v4 i + (κ5 m : ℂ) * v5 i + (κ6 m : ℂ) * v6 i) := by
    have hd (κ : Euclid3) (v : Vec3C) : DifferentiableAt ℝ (fun q ↦ modeE κ v q i) 0 :=
      (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp 0
        (((modeE_cd κ v (n := 1)).differentiable one_ne_zero) 0)
    simp only [PiLp.add_apply]
    rw [pdC_add (((((hd _ _).fun_add (hd _ _)).fun_add (hd _ _)).fun_add
        (hd _ _)).fun_add (hd _ _)) (hd _ _) m,
      pdC_add ((((hd _ _).fun_add (hd _ _)).fun_add (hd _ _)).fun_add (hd _ _)) (hd _ _) m,
      pdC_add (((hd _ _).fun_add (hd _ _)).fun_add (hd _ _)) (hd _ _) m,
      pdC_add ((hd _ _).fun_add (hd _ _)) (hd _ _) m,
      pdC_add (hd _ _) (hd _ _) m]
    simp only [modeE_pdC, modeE_at_zero]; ring
  have hpdE (m i : Fin 3) :
      partialDerivComplex m (fun q ↦ E q i) 0 =
        Complex.I * ((κ1 m : ℂ) * (WithLp.toLp 2 ![a1, 0, 0] : Vec3C) i +
          (κ2 m : ℂ) * (WithLp.toLp 2 ![a2, 0, 0] : Vec3C) i +
          (κ3 m : ℂ) * (WithLp.toLp 2 ![0, 0, b1] : Vec3C) i +
          (κ4 m : ℂ) * (WithLp.toLp 2 ![0, 0, b2] : Vec3C) i +
          (κ5 m : ℂ) * (WithLp.toLp 2 ![p1, 0, p2] : Vec3C) i +
          (κ6 m : ℂ) * (WithLp.toLp 2 ![p1, 0, p2] : Vec3C) i) := hpd_sum m i _ _ _ _ _ _
  have hpdH (m i : Fin 3) :
      partialDerivComplex m (fun q ↦ H q i) 0 =
        Complex.I * ((κ1 m : ℂ) * (WithLp.toLp 2 ![0, a1, 0] : Vec3C) i +
          (κ2 m : ℂ) * (WithLp.toLp 2 ![0, -a2, 0] : Vec3C) i +
          (κ3 m : ℂ) * (WithLp.toLp 2 ![0, -b1, 0] : Vec3C) i +
          (κ4 m : ℂ) * (WithLp.toLp 2 ![0, b2, 0] : Vec3C) i +
          (κ5 m : ℂ) * (WithLp.toLp 2 ![p2, 0, -p1] : Vec3C) i +
          (κ6 m : ℂ) * (WithLp.toLp 2 ![-p2, 0, p1] : Vec3C) i) := hpd_sum m i _ _ _ _ _ _
  have hpdE1 : partialDerivComplex 1 (fun q ↦ E q 1) 0 = 0 := by
    rw [hpdE 1 1]; simp [κ1, κ2, κ3, κ4, κ5, κ6]
  have hpdH0 : partialDerivComplex 1 (fun q ↦ H q 0) 0 = 2 * Complex.I * p2 := by
    rw [hpdH 1 0]; simp [κ1, κ2, κ3, κ4, κ5, κ6]; ring
  have hpdH2 : partialDerivComplex 1 (fun q ↦ H q 2) 0 = -2 * Complex.I * p1 := by
    rw [hpdH 1 2]; simp [κ1, κ2, κ3, κ4, κ5, κ6]; ring
  refine ⟨hMax, hSym, hE0, hH0, hpdE1, hpdH0, hpdH2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [jacobian3D_apply]
  all_goals
    first
    | rw [(pdR_poynting_at hEd hHd _).1]
    | rw [(pdR_poynting_at hEd hHd _).2.1]
    | rw [(pdR_poynting_at hEd hHd _).2.2]
  all_goals
    simp only [hE0, hH0, hpdE, hpdH, κ1, κ2, κ3, κ4, κ5, κ6, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
  all_goals
    ring

/-- **Polarization-induced 3D focus-saddle counterexample**: there exists a smooth lossless
E-oscillation mirror-symmetric vacuum monochromatic Maxwell field on $\mathbb{R}^3$ whose origin
is a non-degenerate polarization-induced 3D focus-saddle singularity. -/
theorem counterexample_3D_polarizationInduced_focusSaddle :
    ∃ E H : Euclid3 → Vec3C,
      IsMonochromaticMaxwell 1 1 1 E H univ ∧
      IsEOscillationMirrorField E H ∧
      IsPolarizationInduced E H 0 ∧
      (jacobian3D (poyntingField E H) 0).det ≠ 0 ∧
      IsFocusSaddle3D (jacobian3D (poyntingField E H) 0) := by
  obtain ⟨hMax, hSym, hE0, hH0, _, _, _, h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    sixMirror_spec (2 + Complex.I / 2) (1 - Complex.I / 2)
      (-1 + Complex.I / 2) (-Complex.I / 2) ((-3 + Complex.I) / 2) ((1 + Complex.I) / 2)
  have hJ : jacobian3D (poyntingField
      (sixMirrorE (2 + Complex.I / 2) (1 - Complex.I / 2) (-1 + Complex.I / 2)
        (-Complex.I / 2) ((-3 + Complex.I) / 2) ((1 + Complex.I) / 2))
      (sixMirrorH (2 + Complex.I / 2) (1 - Complex.I / 2) (-1 + Complex.I / 2)
        (-Complex.I / 2) ((-3 + Complex.I) / 2) ((1 + Complex.I) / 2))) 0 =
      Matrix.of ![![(1 : ℝ), 0, -3], ![0, -2, 0], ![1, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h01, h02, h10,
        h11, h12, h20, h21, h22, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] <;> norm_num [Complex.ext_iff, map_ofNat]
  refine ⟨_, _, hMax, hSym, isPolarizationInduced_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [hE0, hH0] <;> norm_num [Complex.ext_iff, map_ofNat]
  · intro hz
    have h := congrArg (fun v : Vec3C ↦ v 0) hz
    simp [hE0] at h; norm_num [Complex.ext_iff] at h
  · intro hz
    have h := congrArg (fun v : Vec3C ↦ v 1) hz
    simp [hH0] at h; norm_num [Complex.ext_iff] at h
  · rw [hJ, Matrix.det_fin_three]; simp; norm_num
  · rw [hJ, isFocusSaddle3D_iff, isPlanarFocus_iff, planarDiscriminant_apply, gamma3D_apply]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

/-- **H-field-induced 3D in-plane saddle counterexample**: there exists a smooth lossless
E-oscillation mirror-symmetric vacuum monochromatic Maxwell field on $\mathbb{R}^3$ whose origin
is a non-degenerate H-field-induced singularity whose in-plane $(x, z)$ Jacobian submatrix is a
planar saddle. -/
theorem counterexample_3D_hFieldInduced_saddle :
    ∃ E H : Euclid3 → Vec3C,
      IsMonochromaticMaxwell 1 1 1 E H univ ∧
      IsEOscillationMirrorField E H ∧
      IsHFieldInduced E H 0 ∧
      (jacobian3D (poyntingField E H) 0).det ≠ 0 ∧
      IsPlanarSaddle (inPlaneSubmatrix (jacobian3D (poyntingField E H) 0)) := by
  obtain ⟨hMax, hSym, _, hH0, _, _, _, h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    sixMirror_spec 1 1 (Complex.I / 2) (Complex.I / 2)
      ((-2 + Complex.I) / 2) ((1 - Complex.I) / 2)
  have hHzero : sixMirrorH 1 1 (Complex.I / 2) (Complex.I / 2)
      ((-2 + Complex.I) / 2) ((1 - Complex.I) / 2) 0 = 0 := by
    ext i; fin_cases i <;> simp [hH0]
  have hJ : jacobian3D (poyntingField
      (sixMirrorE 1 1 (Complex.I / 2) (Complex.I / 2)
        ((-2 + Complex.I) / 2) ((1 - Complex.I) / 2))
      (sixMirrorH 1 1 (Complex.I / 2) (Complex.I / 2)
        ((-2 + Complex.I) / 2) ((1 - Complex.I) / 2))) 0 =
      Matrix.of ![![(-1 : ℝ), 0, 0], ![0, -1, 0], ![0, 0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h01, h02, h10,
        h11, h12, h20, h21, h22, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] <;> norm_num [Complex.ext_iff, map_ofNat]
  refine ⟨_, _, hMax, hSym, isHFieldInduced_iff.mpr ⟨by simp [hHzero], hHzero⟩, ?_, ?_⟩
  · rw [hJ, Matrix.det_fin_three]; simp
  · rw [hJ, isPlanarSaddle_iff, Matrix.det_fin_two]; simp

/-- **2D TE E-field-induced planar saddle counterexample**: there exists a smooth lossless 2D TE
vacuum monochromatic Maxwell field on $\mathbb{R}^3$ whose origin is a non-degenerate
E-field-induced singularity that is a planar saddle (and not a center). -/
theorem counterexample_2D_TE_eFieldInduced_saddle :
    ∃ E H : Euclid3 → Vec3C,
      IsCylinderTEField E H ∧
      IsMonochromaticMaxwell 1 1 1 E H univ ∧
      IsEFieldInduced E H 0 ∧
      (jacobian2D (planarSliceField (poyntingField E H)) 0).det ≠ 0 ∧
      IsPlanarSaddle (jacobian2D (planarSliceField (poyntingField E H)) 0) := by
  let c₁ : ℂ := (1 + Complex.I) / 4
  let c₂ : ℂ := (1 - Complex.I) / 4
  let κ1 : Euclid3 := WithLp.toLp 2 ![1, 0, 0]
  let κ2 : Euclid3 := WithLp.toLp 2 ![-1, 0, 0]
  let κ3 : Euclid3 := WithLp.toLp 2 ![0, 1, 0]
  let κ4 : Euclid3 := WithLp.toLp 2 ![0, -1, 0]
  let e1 : Vec3C := WithLp.toLp 2 ![0, c₁, 0]
  let h1 : Vec3C := WithLp.toLp 2 ![0, 0, c₁]
  let e2 : Vec3C := WithLp.toLp 2 ![0, -c₁, 0]
  let h2 : Vec3C := WithLp.toLp 2 ![0, 0, c₁]
  let e3 : Vec3C := WithLp.toLp 2 ![-c₂, 0, 0]
  let h3 : Vec3C := WithLp.toLp 2 ![0, 0, c₂]
  let e4 : Vec3C := WithLp.toLp 2 ![c₂, 0, 0]
  let h4 : Vec3C := WithLp.toLp 2 ![0, 0, c₂]
  let E : Euclid3 → Vec3C := fun r ↦ modeE κ1 e1 r + modeE κ2 e2 r + modeE κ3 e3 r + modeE κ4 e4 r
  let H : Euclid3 → Vec3C := fun r ↦ modeE κ1 h1 r + modeE κ2 h2 r + modeE κ3 h3 r + modeE κ4 h4 r
  have hMax : IsMonochromaticMaxwell 1 1 1 E H univ :=
    maxwell_add isOpen_univ (maxwell_add isOpen_univ (maxwell_add isOpen_univ
      (planeWave_maxwell (by ext i; fin_cases i <;> simp [κ1, e1, h1])
        (by ext i; fin_cases i <;> simp [κ1, e1, h1]))
      (planeWave_maxwell (by ext i; fin_cases i <;> simp [κ2, e2, h2])
        (by ext i; fin_cases i <;> simp [κ2, e2, h2])))
      (planeWave_maxwell (by ext i; fin_cases i <;> simp [κ3, e3, h3])
        (by ext i; fin_cases i <;> simp [κ3, e3, h3])))
      (planeWave_maxwell (by ext i; fin_cases i <;> simp [κ4, e4, h4])
        (by ext i; fin_cases i <;> simp [κ4, e4, h4]))
  have hTE : IsCylinderTEField E H := isCylinderTEField_iff.mpr
    ⟨fun r ↦ ⟨by ext i; fin_cases i <;> simp [E, modeE, κ1, κ2, κ3, κ4],
      by ext i; fin_cases i <;> simp [H, modeE, κ1, κ2, κ3, κ4]⟩,
      fun r ↦ by simp [E, H, modeE, e1, e2, e3, e4, h1, h2, h3, h4]⟩
  have hE0 : E 0 = 0 := by ext i; fin_cases i <;> simp [E, modeE_at_zero, e1, e2, e3, e4]
  have hH0 : H 0 = WithLp.toLp 2 ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [H, modeE_at_zero, h1, h2, h3, h4, c₁, c₂]; ring
  have hEd : DifferentiableAt ℝ E 0 :=
    ((isMonochromaticMaxwell_iff.mp hMax).1.contDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  have hHd : DifferentiableAt ℝ H 0 :=
    ((isMonochromaticMaxwell_iff.mp hMax).2.1.contDiffAt
      (isOpen_univ.mem_nhds (mem_univ _))).differentiableAt one_ne_zero
  have hpd_sum (m i : Fin 3) (v1 v2 v3 v4 : Vec3C) :
      partialDerivComplex m
        (fun q ↦ (modeE κ1 v1 q + modeE κ2 v2 q + modeE κ3 v3 q + modeE κ4 v4 q) i) 0 =
        Complex.I * ((κ1 m : ℂ) * v1 i + (κ2 m : ℂ) * v2 i +
          (κ3 m : ℂ) * v3 i + (κ4 m : ℂ) * v4 i) := by
    have hd (κ : Euclid3) (v : Vec3C) : DifferentiableAt ℝ (fun q ↦ modeE κ v q i) 0 :=
      (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp 0
        (((modeE_cd κ v (n := 1)).differentiable one_ne_zero) 0)
    simp only [PiLp.add_apply]
    rw [pdC_add (((hd _ _).fun_add (hd _ _)).fun_add (hd _ _)) (hd _ _) m,
      pdC_add ((hd _ _).fun_add (hd _ _)) (hd _ _) m, pdC_add (hd _ _) (hd _ _) m]
    simp only [modeE_pdC, modeE_at_zero]; ring
  have hpdE (m i : Fin 3) : partialDerivComplex m (fun q ↦ E q i) 0 =
      Complex.I * ((κ1 m : ℂ) * e1 i + (κ2 m : ℂ) * e2 i +
        (κ3 m : ℂ) * e3 i + (κ4 m : ℂ) * e4 i) := hpd_sum m i e1 e2 e3 e4
  have hemb0 : embedXY 0 = 0 := by ext i; fin_cases i <;> simp
  have hM_val : jacobian2D (planarSliceField (poyntingField E H)) 0 =
      Matrix.of ![![(-1 / 2 : ℝ), 0], ![0, 1 / 2]] := by
    ext n m
    fin_cases n <;> fin_cases m <;>
      dsimp only <;>
      simp only [Matrix.of_apply]
    · change jacobian2D (planarSliceField (poyntingField E H)) 0 0 0 =
        ![![(-1 / 2 : ℝ), 0], ![0, 1 / 2]] 0 0
      rw [jacobian2D_slice_poynting (by rwa [hemb0]) (by rwa [hemb0]) 0 0, hemb0, jacobian3D_apply]
      change partialDerivReal 0 (fun p ↦ poyntingField E H p 0) 0 = _
      rw [(pdR_poynting_at hEd hHd 0).1, hE0, hH0, hpdE 0 1, hpdE 0 2]
      simp [κ1, κ2, κ3, κ4, e1, e2, e3, e4, c₁, c₂]; norm_num
    · change jacobian2D (planarSliceField (poyntingField E H)) 0 0 1 =
        ![![(-1 / 2 : ℝ), 0], ![0, 1 / 2]] 0 1
      rw [jacobian2D_slice_poynting (by rwa [hemb0]) (by rwa [hemb0]) 0 1, hemb0, jacobian3D_apply]
      change partialDerivReal 1 (fun p ↦ poyntingField E H p 0) 0 = _
      rw [(pdR_poynting_at hEd hHd 1).1, hE0, hH0, hpdE 1 1, hpdE 1 2]
      simp [κ1, κ2, κ3, κ4, e1, e2, e3, e4, c₁, c₂]
    · change jacobian2D (planarSliceField (poyntingField E H)) 0 1 0 =
        ![![(-1 / 2 : ℝ), 0], ![0, 1 / 2]] 1 0
      rw [jacobian2D_slice_poynting (by rwa [hemb0]) (by rwa [hemb0]) 1 0, hemb0, jacobian3D_apply]
      change partialDerivReal 0 (fun p ↦ poyntingField E H p 1) 0 = _
      rw [(pdR_poynting_at hEd hHd 0).2.1, hE0, hH0, hpdE 0 2, hpdE 0 0]
      simp [κ1, κ2, κ3, κ4, e1, e2, e3, e4, c₁, c₂]
    · change jacobian2D (planarSliceField (poyntingField E H)) 0 1 1 =
        ![![(-1 / 2 : ℝ), 0], ![0, 1 / 2]] 1 1
      rw [jacobian2D_slice_poynting (by rwa [hemb0]) (by rwa [hemb0]) 1 1, hemb0, jacobian3D_apply]
      change partialDerivReal 1 (fun p ↦ poyntingField E H p 1) 0 = _
      rw [(pdR_poynting_at hEd hHd 1).2.1, hE0, hH0, hpdE 1 2, hpdE 1 0]
      simp [κ1, κ2, κ3, κ4, e1, e2, e3, e4, c₁, c₂]; norm_num
  refine ⟨E, H, hTE, hMax, isEFieldInduced_iff.mpr ⟨by simp [hE0], hE0⟩, ?_, ?_⟩
  · rw [hM_val, Matrix.det_fin_two]; simp
  · rw [hM_val, isPlanarSaddle_iff, Matrix.det_fin_two]; simp; norm_num

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- **Joint intended-domain non-vacuity**: there exist two smooth lossless E-oscillation
mirror-symmetric vacuum monochromatic Maxwell fields on $\mathbb{R}^3$ whose Poynting fields are
globally divergence-free with invariant plane $y = 0$ and non-zero transversal derivative
$s_{yy} \neq 0$, both satisfying the symmetric cylinder flux identity and the universal asymptotic
$1 / 2$ radial-to-transversal ratio limit, such that the origin is a non-degenerate
H-field-induced 3D focus-saddle for the first field and a non-degenerate polarization-induced 3D
in-plane saddle for the second field. -/
theorem exists_lossless_3D_focusSaddle_and_saddle_examples :
    ∃ (Ev Hv Es Hs : Euclid3 → Vec3C),
      IsMonochromaticMaxwell 1 1 1 Ev Hv univ ∧
      IsEOscillationMirrorField Ev Hv ∧
      IsInvariantPlaneYZero (poyntingField Ev Hv) ∧
      div3D (poyntingField Ev Hv) 0 = 0 ∧
      IsHFieldInduced Ev Hv 0 ∧
      jacobian3D (poyntingField Ev Hv) 0 1 1 ≠ 0 ∧
      (jacobian3D (poyntingField Ev Hv) 0).det ≠ 0 ∧
      IsFocusSaddle3D (jacobian3D (poyntingField Ev Hv) 0) ∧
      (∀ r y : ℝ, 0 < r → y ≠ 0 →
        2 * Real.pi * r ^ 2 * |meanBaseSy (poyntingField Ev Hv) 0 r y| =
          4 * Real.pi * r * |y * meanSideSr (poyntingField Ev Hv) 0 r (|y|)|) ∧
      Tendsto
        (fun p : ℝ × ℝ ↦
          |meanSideSr (poyntingField Ev Hv) 0 p.1 p.2 /
              jacobian3D (poyntingField Ev Hv) 0 1 1| / p.1)
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (1 / 2)) ∧
      IsMonochromaticMaxwell 1 1 1 Es Hs univ ∧
      IsEOscillationMirrorField Es Hs ∧
      IsInvariantPlaneYZero (poyntingField Es Hs) ∧
      div3D (poyntingField Es Hs) 0 = 0 ∧
      IsPolarizationInduced Es Hs 0 ∧
      jacobian3D (poyntingField Es Hs) 0 1 1 ≠ 0 ∧
      (jacobian3D (poyntingField Es Hs) 0).det ≠ 0 ∧
      IsPlanarSaddle (inPlaneSubmatrix (jacobian3D (poyntingField Es Hs) 0)) ∧
      (∀ r y : ℝ, 0 < r → y ≠ 0 →
        2 * Real.pi * r ^ 2 * |meanBaseSy (poyntingField Es Hs) 0 r y| =
          4 * Real.pi * r * |y * meanSideSr (poyntingField Es Hs) 0 r (|y|)|) ∧
      Tendsto
        (fun p : ℝ × ℝ ↦
          |meanSideSr (poyntingField Es Hs) 0 p.1 p.2 /
              jacobian3D (poyntingField Es Hs) 0 1 1| / p.1)
        (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨hMaxv, hSymv, _, hHv0, _, _, _, hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22⟩ :=
    sixMirror_spec 1 1 Complex.I Complex.I (Complex.I / 2) 0
  let Ev := sixMirrorE 1 1 Complex.I Complex.I (Complex.I / 2) 0
  let Hv := sixMirrorH 1 1 Complex.I Complex.I (Complex.I / 2) 0
  have hHv_zero : Hv 0 = 0 := by ext i; fin_cases i <;> simp [Hv, hHv0]
  have hJv : jacobian3D (poyntingField Ev Hv) 0 =
      Matrix.of ![![(0 : ℝ), 0, -4], ![0, -2, 0], ![4, 0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Ev, Hv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hv00, hv01,
        hv02, hv10, hv11, hv12, hv20, hv21, hv22, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
      norm_num [Complex.ext_iff, map_ofNat]
  have hSv_cd : ContDiffOn ℝ 1 (poyntingField Ev Hv) univ :=
    contDiffOn_poyntingField (isMonochromaticMaxwell_iff.mp hMaxv).1
      (isMonochromaticMaxwell_iff.mp hMaxv).2.1
  have hdiv_v : ∀ p ∈ (univ : Set Euclid3), div3D (poyntingField Ev Hv) p = 0 := fun _ hp ↦
    div3D_poyntingField_eq_zero_of_lossless isOpen_univ hMaxv Complex.one_im Complex.one_im hp
  have hsyy_v : jacobian3D (poyntingField Ev Hv) 0 1 1 ≠ 0 := by rw [hJv]; simp
  obtain ⟨hMaxs, hSyms, hEs0, hHs0, _, _, _, hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21,
      hs22⟩ :=
    sixMirror_spec (Complex.I / 2) (-1 - Complex.I / 2)
      ((-1 + Complex.I) / 2) ((1 - Complex.I) / 2) ((1 + Complex.I) / 2) 0
  let Es := sixMirrorE (Complex.I / 2) (-1 - Complex.I / 2)
    ((-1 + Complex.I) / 2) ((1 - Complex.I) / 2) ((1 + Complex.I) / 2) 0
  let Hs := sixMirrorH (Complex.I / 2) (-1 - Complex.I / 2)
    ((-1 + Complex.I) / 2) ((1 - Complex.I) / 2) ((1 + Complex.I) / 2) 0
  have hJs : jacobian3D (poyntingField Es Hs) 0 =
      Matrix.of ![![(2 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, -3]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Es, Hs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs00, hs01,
        hs02, hs10, hs11, hs12, hs20, hs21, hs22, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
      norm_num [Complex.ext_iff, map_ofNat]
  have hSs_cd : ContDiffOn ℝ 1 (poyntingField Es Hs) univ :=
    contDiffOn_poyntingField (isMonochromaticMaxwell_iff.mp hMaxs).1
      (isMonochromaticMaxwell_iff.mp hMaxs).2.1
  have hdiv_s : ∀ p ∈ (univ : Set Euclid3), div3D (poyntingField Es Hs) p = 0 := fun _ hp ↦
    div3D_poyntingField_eq_zero_of_lossless isOpen_univ hMaxs Complex.one_im Complex.one_im hp
  have hsyy_s : jacobian3D (poyntingField Es Hs) 0 1 1 ≠ 0 := by rw [hJs]; simp
  refine ⟨Ev, Hv, Es, Hs, hMaxv, hSymv, isInvariantPlaneYZero_of_eOscillation hSymv,
    hdiv_v 0 (mem_univ 0), isHFieldInduced_iff.mpr ⟨by simp [hHv_zero], hHv_zero⟩, hsyy_v, ?_, ?_,
    fun r y hr hy ↦ cylinder_flux_abs_eq_of_eOscillation isOpen_univ hr hy (by simp)
      (subset_univ _) hSv_cd hdiv_v hSymv,
    tendsto_abs_meanSideSr_div_syy_div_r isOpen_univ (mem_univ 0) hSv_cd hdiv_v hsyy_v,
    hMaxs, hSyms, isInvariantPlaneYZero_of_eOscillation hSyms,
    hdiv_s 0 (mem_univ 0), isPolarizationInduced_iff.mpr ⟨?_, ?_, ?_⟩, hsyy_s, ?_, ?_,
    fun r y hr hy ↦ cylinder_flux_abs_eq_of_eOscillation isOpen_univ hr hy (by simp)
      (subset_univ _) hSs_cd hdiv_s hSyms,
    tendsto_abs_meanSideSr_div_syy_div_r isOpen_univ (mem_univ 0) hSs_cd hdiv_s hsyy_s⟩
  · rw [hJv, Matrix.det_fin_three]; simp
  · rw [hJv, isFocusSaddle3D_iff, isPlanarFocus_iff, planarDiscriminant_apply, gamma3D_apply]
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  · ext i; fin_cases i <;> simp [Es, Hs, hEs0, hHs0] <;> norm_num [Complex.ext_iff, map_ofNat]
  · intro hz
    have h := congrArg (fun v : Vec3C ↦ v 0) hz
    simp [Es, hEs0] at h; norm_num [Complex.ext_iff] at h
  · intro hz
    have h := congrArg (fun v : Vec3C ↦ v 1) hz
    simp [Hs, hHs0] at h; norm_num [Complex.ext_iff] at h
  · rw [hJs, Matrix.det_fin_three]; simp
  · rw [hJs, isPlanarSaddle_iff, Matrix.det_fin_two]; simp

/-- **Joint hypothesis non-vacuity for the 3D transversal sufficient criteria**: there exist
explicit smooth lossless E-oscillation mirror-symmetric vacuum monochromatic Maxwell fields on
$\mathbb{R}^3$ jointly satisfying all hypotheses of
`focusSaddle3D_of_hFieldInduced_transversal_small` and
`planarSaddle_of_polarizationInduced_transversal_zero` at the origin. -/
theorem exists_witnesses_3D_sufficient_criteria :
    (∃ E H : Euclid3 → Vec3C,
      IsMonochromaticMaxwell 1 1 1 E H univ ∧
      IsEOscillationMirrorField E H ∧
      IsHFieldInduced E H 0 ∧
      jacobian3D (poyntingField E H) 0 1 1 ≠ 0 ∧
      5 * ((‖E 0 0‖ + ‖E 0 2‖) *
          (‖partialDerivComplex 1 (fun q ↦ H q 0) 0‖ +
            ‖partialDerivComplex 1 (fun q ↦ H q 2) 0‖)) <
        2 * |1 * (1 : ℂ).re * (E 0 0 * starRingEnd ℂ (E 0 2)).im| ∧
      IsFocusSaddle3D (jacobian3D (poyntingField E H) 0)) ∧
    (∃ E H : Euclid3 → Vec3C,
      ContDiffOn ℝ 2 H univ ∧
      IsMonochromaticMaxwell 1 1 1 E H univ ∧
      IsEOscillationMirrorField E H ∧
      IsPolarizationInduced E H 0 ∧
      partialDerivComplex 1 (fun q ↦ E q 1) 0 = 0 ∧
      partialDerivComplex 1 (fun q ↦ H q 0) 0 = 0 ∧
      partialDerivComplex 1 (fun q ↦ H q 2) 0 = 0 ∧
      (inPlaneSubmatrix (jacobian3D (poyntingField E H) 0)).det ≠ 0 ∧
      IsPlanarSaddle (inPlaneSubmatrix (jacobian3D (poyntingField E H) 0))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hMax, hSym, hE0, hH0, _, hdH0, hdH2, _, _, _, _, h11, _, _, _, _⟩ :=
      sixMirror_spec 1 1 Complex.I Complex.I (Complex.I / 20) 0
    let E := sixMirrorE 1 1 Complex.I Complex.I (Complex.I / 20) 0
    let H := sixMirrorH 1 1 Complex.I Complex.I (Complex.I / 20) 0
    have hHz : H 0 = 0 := by ext i; fin_cases i <;> simp [H, hH0]
    have hHI : IsHFieldInduced E H 0 := isHFieldInduced_iff.mpr ⟨by simp [hHz], hHz⟩
    have hJ11 : jacobian3D (poyntingField E H) 0 1 1 ≠ 0 := by
      change jacobian3D (poyntingField (sixMirrorE 1 1 Complex.I Complex.I (Complex.I / 20) 0)
        (sixMirrorH 1 1 Complex.I Complex.I (Complex.I / 20) 0)) 0 1 1 ≠ 0
      rw [h11]; norm_num [Complex.ext_iff, map_ofNat]
    have hsm : 5 * ((‖E 0 0‖ + ‖E 0 2‖) *
          (‖partialDerivComplex 1 (fun q ↦ H q 0) 0‖ +
            ‖partialDerivComplex 1 (fun q ↦ H q 2) 0‖)) <
        2 * |1 * (1 : ℂ).re * (E 0 0 * starRingEnd ℂ (E 0 2)).im| := by
      have hE00 : E 0 0 = 2 + Complex.I / 10 := by simp [E, hE0]; ring
      have hE02 : E 0 2 = 2 * Complex.I := by simp [E, hE0]; ring
      have hq0 : partialDerivComplex 1 (fun q ↦ H q 0) 0 = 0 := by
        simpa [H] using hdH0
      have hq2 : partialDerivComplex 1 (fun q ↦ H q 2) 0 = 1 / 10 := by
        have h := hdH2; change partialDerivComplex 1 (fun q ↦ H q 2) 0 = _ at h
        rw [h]; norm_num [Complex.ext_iff, map_ofNat]
      have hn0 : ‖(2 : ℂ) + Complex.I / 10‖ ≤ 3 := by
        calc ‖(2 : ℂ) + Complex.I / 10‖
            ≤ ‖(2 : ℂ)‖ + ‖Complex.I / 10‖ := norm_add_le _ _
          _ ≤ 3 := by norm_num
      have hn2 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
      have him : ((2 + Complex.I / 10) * starRingEnd ℂ (2 * Complex.I)).im = -4 := by
        norm_num
      rw [hE00, hE02, hq0, hq2, hn2, him]
      norm_num
      linarith
    exact ⟨E, H, hMax, hSym, hHI, hJ11, hsm,
      focusSaddle3D_of_hFieldInduced_transversal_small isOpen_univ (mem_univ 0) (by simp)
        Complex.one_im Complex.one_im hMax hSym hHI hJ11 hsm⟩
  · obtain ⟨hMax, hSym, hE0, hH0, hdE1, hdH0, hdH2, h00, _, h02, _, _, _, h20, _, h22⟩ :=
      sixMirror_spec (1 + Complex.I / 2) (-Complex.I / 2) 1 0 0 0
    let E := sixMirrorE (1 + Complex.I / 2) (-Complex.I / 2) 1 0 0 0
    let H := sixMirrorH (1 + Complex.I / 2) (-Complex.I / 2) 1 0 0 0
    have hH2 : ContDiffOn ℝ 2 H univ := (sixMirrorH_contDiff _ _ _ _ _ _).contDiffOn
    have hPI : IsPolarizationInduced E H 0 := by
      refine isPolarizationInduced_iff.mpr ⟨?_, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [E, H, hE0, hH0] <;> norm_num [Complex.ext_iff, map_ofNat]
      · intro hz
        have h := congrArg (fun v : Vec3C ↦ v 0) hz
        simp [E, hE0] at h; norm_num [Complex.ext_iff] at h
      · intro hz
        have h := congrArg (fun v : Vec3C ↦ v 1) hz
        simp [H, hH0] at h; norm_num [Complex.ext_iff] at h
    have hdet : (inPlaneSubmatrix (jacobian3D (poyntingField E H) 0)).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [inPlaneSubmatrix_zero_zero, inPlaneSubmatrix_zero_one,
        inPlaneSubmatrix_one_zero, inPlaneSubmatrix_one_one, E, H, h00, h02, h20, h22]
      norm_num [Complex.ext_iff, map_ofNat]
    have hdH0' : partialDerivComplex 1 (fun q ↦ H q 0) 0 = 0 := by simpa [H] using hdH0
    have hdH2' : partialDerivComplex 1 (fun q ↦ H q 2) 0 = 0 := by simpa [H] using hdH2
    exact ⟨E, H, hH2, hMax, hSym, hPI, hdE1, hdH0', hdH2', hdet,
      (planarSaddle_of_polarizationInduced_transversal_zero isOpen_univ (mem_univ 0) (by simp)
        zero_lt_one Complex.one_im (by norm_num) Complex.one_im hH2 hMax hSym hPI
        hdE1 hdH0' hdH2' hdet).2⟩

end Papers.arxiv_2205_03482
