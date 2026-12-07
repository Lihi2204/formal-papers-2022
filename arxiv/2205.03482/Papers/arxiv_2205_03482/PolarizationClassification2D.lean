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

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2205_03482.CylinderFlux3D

/-!
# Standing Waves, Mirror-Plane Selection Rules, and 2D TE/TM Polarization Classification

This module formalizes the standing-wave mechanism, invariant-plane mirror-symmetry selection
rules, and two-dimensional TE and TM field-induced vs. polarization-induced singularity
classification theorems of `arXiv:2205.03482v2` (M. I. Tribelsky and B. Y. Rubinstein, *Nature of
the Poynting Vector Field Singularities in Resonant Light Scattering by Nanoparticles*,
*Nanomaterials* 2022, 12(11), 1878) under standard Lean axioms:

1. **Counter-propagating standing waves**: superposition of two equal-amplitude monochromatic plane
   waves along $\pm z$ yields a smooth vacuum Maxwell field whose Poynting vector vanishes
   identically everywhere and whose points away from electric and magnetic nodal planes are
   polarization-induced singularities.
2. **Invariant-plane mirror symmetry and 3D field-induced selection rules**: under electric-
   (resp. magnetic-) oscillation mirror symmetry across $y = 0$, the plane $y = 0$ is Poynting
   invariant, $S_y$ is odd in $y$, and every non-degenerate field-induced singularity on $y = 0$
   is strictly H-field-induced with $\mathbf{E} \neq 0$ (resp. E-field-induced with
   $\mathbf{H} \neq 0$).
3. **Localized 2D TE and TM classification**: on any open three-dimensional region $U$ (covering
   both the exterior vacuum domain and the interior of a lossless dielectric or metallic cylinder),
   for any $C^2$ lossless 2D TE (resp. TM) cylinder Maxwell field, a non-degenerate planar
   Poynting singularity is a planar center if and only if it is H-field-induced (resp.
   E-field-induced), and every non-degenerate polarization-induced singularity is a planar saddle.
   We also prove sharpness of the TE nonzero-permittivity guard $\mathrm{Re}\,\varepsilon \neq 0$
   at the epsilon-near-zero point $\varepsilon = 0$.

## Main declarations

* `Papers.arxiv_2205_03482.counterPropagatingStandingWave_polarizationInduced`: equal-amplitude
  counter-propagating vacuum Maxwell standing wave with identically zero Poynting field and
  polarization-induced singularities away from nodal planes.
* `Papers.arxiv_2205_03482.eOscillationMirror_invariantPlane_and_odd`,
  `Papers.arxiv_2205_03482.hOscillationMirror_invariantPlane_and_odd`: Poynting invariance of
  $y = 0$ and oddness of $S_y$ under electric- and magnetic-oscillation mirror symmetry.
* `Papers.arxiv_2205_03482.hFieldInduced_of_fieldInduced_eOscillationMirror_3D`,
  `Papers.arxiv_2205_03482.eFieldInduced_of_fieldInduced_hOscillationMirror_3D`: 3D selection
  rules forcing non-degenerate field-induced singularities on $y = 0$ to be H-field-induced under
  E-oscillation symmetry and E-field-induced under H-oscillation symmetry.
* `Papers.arxiv_2205_03482.cylinderTE_center_iff_hFieldInduced`,
  `Papers.arxiv_2205_03482.cylinderTE_polarizationInduced_is_saddle`,
  `Papers.arxiv_2205_03482.cylinderTM_center_iff_eFieldInduced`,
  `Papers.arxiv_2205_03482.cylinderTM_polarizationInduced_is_saddle`: localized 2D TE and TM
  center characterizations and polarization-induced saddle theorems on arbitrary open domains $U$.
* `Papers.arxiv_2205_03482.cylinderTE_epsZero_counterexample`: sharpness of the TE hypothesis
  $\mathrm{Re}\,\varepsilon \neq 0$ at $\varepsilon = 0$.

## Source correspondence

- `nanomaterials.tex`:
  - Section 3.1, standing-wave mechanism for polarization-induced singularities (lines 259–265):
    `counterPropagatingStandingWave_polarizationInduced`.
  - Section 3.1, Section 3.2, and Conclusion Bullet 4, mirror-plane invariance and field-induced
    selection rules (lines 259–265, 327–329, 350): `eOscillationMirror_invariantPlane_and_odd`,
    `hOscillationMirror_invariantPlane_and_odd`,
    `hFieldInduced_of_fieldInduced_eOscillationMirror_3D`,
    `eFieldInduced_of_fieldInduced_hOscillationMirror_3D`.
  - Section 3.2, 2D TE/TM field-induced centers and polarization-induced saddles (lines 327–329,
    350): `cylinderTE_center_iff_hFieldInduced`, `cylinderTE_polarizationInduced_is_saddle`,
    `cylinderTM_center_iff_eFieldInduced`, `cylinderTM_polarizationInduced_is_saddle`,
    `cylinderTE_epsZero_counterexample`.

## Formalization Notes

None in this module (for closed-form Maxwell counterexamples to the unrestricted 3D converse and
2D TE E-field-induced saddle existence, see
`Papers/arxiv_2205_03482/MaxwellClassification3D.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Set
open scoped Topology

/-! ### 1. Private Calculus Helpers -/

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

private lemma pdC_const (j : Fin 3) (a : ℂ) (r : Euclid3) :
    partialDerivComplex j (fun _ ↦ a) r = 0 := by
  simp [partialDerivComplex_apply]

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

private lemma pdC_expZ (c a : ℂ) (j : Fin 3) (r : Euclid3) :
    partialDerivComplex j (fun q ↦ a * Complex.exp (c * (q 2 : ℂ))) r =
      if j = 2 then a * (c * Complex.exp (c * (r 2 : ℂ))) else 0 := by
  have hl : HasFDerivAt (fun q : Euclid3 ↦ c * (q 2 : ℂ))
      (c • (Complex.ofRealCLM.comp (c3 2))) r :=
    (Complex.ofRealCLM.comp (c3 2)).hasFDerivAt.const_mul c
  have hexp := ((Complex.hasDerivAt_exp (c * (r 2 : ℂ))).comp_hasFDerivAt r hl).const_mul a
  have hf : fderiv ℝ (fun q : Euclid3 ↦ a * Complex.exp (c * (q 2 : ℂ))) r =
      a • (Complex.exp (c * (r 2 : ℂ)) • (c • (Complex.ofRealCLM.comp (c3 2)))) :=
    hexp.fderiv
  rw [partialDerivComplex_apply, hf]
  fin_cases j
  · simp [c3_single]
  · simp [c3_single]
  · simp only [Fin.reduceFinMk, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, c3_single, Complex.ofReal_one,
      smul_eq_mul]
    ring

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

/-! ### 2. Counter-Propagating Standing Waves (Polarization-Induced Singularities) -/

/-- Superposition of two equal-amplitude counter-propagating monochromatic plane waves along
$\pm z$ in vacuum yields a smooth lossless Maxwell solution whose Poynting vector vanishes
identically everywhere, and every point away from the electric and magnetic nodal planes is a
polarization-induced singularity. -/
theorem counterPropagatingStandingWave_polarizationInduced
    {k : ℝ} {A_pos A_neg : ℂ} (hamp : ‖A_pos‖ = ‖A_neg‖) :
    ∃ E H : Euclid3 → Vec3C,
      IsMonochromaticMaxwell k 1 1 E H univ ∧
      (∀ r : Euclid3, poyntingField E H r = 0) ∧
      ∀ r : Euclid3,
        A_pos * Complex.exp (Complex.I * (k : ℂ) * (r 2 : ℂ)) +
          A_neg * Complex.exp (-Complex.I * (k : ℂ) * (r 2 : ℂ)) ≠ 0 →
        A_pos * Complex.exp (Complex.I * (k : ℂ) * (r 2 : ℂ)) -
          A_neg * Complex.exp (-Complex.I * (k : ℂ) * (r 2 : ℂ)) ≠ 0 →
        IsPolarizationInduced E H r := by
  let f_pos : Euclid3 → ℂ := fun r ↦ A_pos * Complex.exp (Complex.I * (k : ℂ) * (r 2 : ℂ))
  let f_neg : Euclid3 → ℂ := fun r ↦ A_neg * Complex.exp (-Complex.I * (k : ℂ) * (r 2 : ℂ))
  let E : Euclid3 → Vec3C := fun r ↦ WithLp.toLp 2 ![f_pos r + f_neg r, 0, 0]
  let H : Euclid3 → Vec3C := fun r ↦ WithLp.toLp 2 ![0, f_pos r - f_neg r, 0]
  have hf_pos_sm : ContDiff ℝ (⊤ : ℕ∞) f_pos :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.comp (c3 2)).contDiff))
  have hf_neg_sm : ContDiff ℝ (⊤ : ℕ∞) f_neg :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.comp (c3 2)).contDiff))
  have hE_sm : ContDiff ℝ (⊤ : ℕ∞) E := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact hf_pos_sm.add hf_neg_sm
    · exact contDiff_const
    · exact contDiff_const
  have hH_sm : ContDiff ℝ (⊤ : ℕ∞) H := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · exact hf_pos_sm.sub hf_neg_sm
    · exact contDiff_const
  have hMax : IsMonochromaticMaxwell k 1 1 E H univ := by
    refine isMonochromaticMaxwell_iff.mpr
      ⟨(hE_sm.of_le (by simp)).contDiffOn, (hH_sm.of_le (by simp)).contDiffOn,
        fun r _ ↦ ?_, fun r _ ↦ ?_⟩
    · ext i; fin_cases i
      · simp [E, H]
      · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, E, H, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.cons_val_one, pdC_const, sub_zero, smul_eq_mul, mul_one]
        rw [pdC_add (hf_pos_sm.differentiable (by simp) r)
            (hf_neg_sm.differentiable (by simp) r) 2,
          pdC_expZ (Complex.I * (k : ℂ)) A_pos 2 r,
          pdC_expZ (-Complex.I * (k : ℂ)) A_neg 2 r]
        simp only [↓reduceIte, f_pos, f_neg]; ring
      · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, E, H, PiLp.smul_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, pdC_const, zero_sub, smul_eq_mul, mul_zero]
        rw [pdC_add (hf_pos_sm.differentiable (by simp) r)
            (hf_neg_sm.differentiable (by simp) r) 1,
          pdC_expZ (Complex.I * (k : ℂ)) A_pos 1 r,
          pdC_expZ (-Complex.I * (k : ℂ)) A_neg 1 r]
        simp
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, E, H, PiLp.smul_apply,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
          Matrix.cons_val_zero, pdC_const, zero_sub, smul_eq_mul, mul_one]
        rw [pdC_sub (hf_pos_sm.differentiable (by simp) r)
            (hf_neg_sm.differentiable (by simp) r) 2,
          pdC_expZ (Complex.I * (k : ℂ)) A_pos 2 r,
          pdC_expZ (-Complex.I * (k : ℂ)) A_neg 2 r]
        simp only [↓reduceIte, f_pos, f_neg]; ring
      · simp [E, H]
      · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, E, H, PiLp.smul_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, pdC_const, sub_zero, smul_eq_mul, mul_zero]
        rw [pdC_sub (hf_pos_sm.differentiable (by simp) r)
            (hf_neg_sm.differentiable (by simp) r) 0,
          pdC_expZ (Complex.I * (k : ℂ)) A_pos 0 r,
          pdC_expZ (-Complex.I * (k : ℂ)) A_neg 0 r]
        simp
  have hS0 : ∀ r : Euclid3, poyntingField E H r = 0 := by
    intro r
    have hnorm : ‖f_pos r‖ = ‖f_neg r‖ := by
      have hexp1 : ‖Complex.exp (Complex.I * (k : ℂ) * (r 2 : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      have hexp2 : ‖Complex.exp (-Complex.I * (k : ℂ) * (r 2 : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      dsimp only [f_pos, f_neg]
      rw [norm_mul, norm_mul, hexp1, hexp2, mul_one, mul_one, hamp]
    ext i; fin_cases i
    · simp [E, H]
    · simp [E, H]
    · simp only [Fin.reduceFinMk, poyntingField_apply, poyntingVecAt_apply_two, E, H,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero, PiLp.zero_apply]
      have hre : ((f_pos r + f_neg r) * starRingEnd ℂ (f_pos r - f_neg r)).re =
          ‖f_pos r‖ ^ 2 - ‖f_neg r‖ ^ 2 := by
        rw [map_sub, mul_sub, add_mul, add_mul, Complex.mul_conj, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have hcross : (f_neg r * starRingEnd ℂ (f_pos r)).re =
            (f_pos r * starRingEnd ℂ (f_neg r)).re := by
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        linarith
      rw [hre, hnorm, sub_self]
  refine ⟨E, H, hMax, hS0, fun r hEne hHne ↦ isPolarizationInduced_iff.mpr ⟨hS0 r, ?_, ?_⟩⟩
  · intro h0
    have hv := congrArg (fun v : Vec3C ↦ v 0) h0
    change f_pos r + f_neg r = 0 at hv
    exact hEne hv
  · intro h0
    have hv := congrArg (fun v : Vec3C ↦ v 1) h0
    change f_pos r - f_neg r = 0 at hv
    exact hHne hv

/-! ### 3. Mirror-Plane Invariance and 3D Field-Induced Selection Rules -/

/-- Under electric-oscillation mirror symmetry across $y = 0$, the plane $y = 0$ is Poynting
invariant and the transversal Poynting component $S_y$ is odd under $y \mapsto -y$. -/
theorem eOscillationMirror_invariantPlane_and_odd {E H : Euclid3 → Vec3C}
    (hSym : IsEOscillationMirrorField E H) :
    IsInvariantPlaneYZero (poyntingField E H) ∧
      ∀ r : Euclid3, poyntingField E H (reflectY r) 1 = -poyntingField E H r 1 := by
  refine ⟨isInvariantPlaneYZero_iff.mpr fun x z ↦ ?_,
    poyntingField_reflectY_one_of_eOscillation hSym⟩
  have h := poyntingField_reflectY_one_of_eOscillation hSym (WithLp.toLp 2 ![x, 0, z])
  have hfix : reflectY (WithLp.toLp 2 ![x, 0, z]) = WithLp.toLp 2 ![x, 0, z] := by
    ext i; fin_cases i <;> simp
  rw [hfix] at h
  linarith

/-- Under magnetic-oscillation mirror symmetry across $y = 0$, the plane $y = 0$ is Poynting
invariant and the transversal Poynting component $S_y$ is odd under $y \mapsto -y$. -/
theorem hOscillationMirror_invariantPlane_and_odd {E H : Euclid3 → Vec3C}
    (hSym : IsHOscillationMirrorField E H) :
    IsInvariantPlaneYZero (poyntingField E H) ∧
      ∀ r : Euclid3, poyntingField E H (reflectY r) 1 = -poyntingField E H r 1 := by
  refine ⟨isInvariantPlaneYZero_iff.mpr fun x z ↦ ?_,
    poyntingField_reflectY_one_of_hOscillation hSym⟩
  have h := poyntingField_reflectY_one_of_hOscillation hSym (WithLp.toLp 2 ![x, 0, z])
  have hfix : reflectY (WithLp.toLp 2 ![x, 0, z]) = WithLp.toLp 2 ![x, 0, z] := by
    ext i; fin_cases i <;> simp
  rw [hfix] at h
  linarith

/-- **3D E-oscillation mirror selection rule**: any non-degenerate field-induced Poynting
singularity lying in the invariant plane $y = 0$ of a differentiable E-oscillation
mirror-symmetric electromagnetic field (in particular, any $C^1$ monochromatic Maxwell solution on
an open neighborhood of $\mathbf{r}_0$) must be H-field-induced with non-vanishing electric field
($\mathbf{H}(\mathbf{r}_0) = 0$ and $\mathbf{E}(\mathbf{r}_0) \neq 0$). -/
theorem hFieldInduced_of_fieldInduced_eOscillationMirror_3D
    {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hy0 : r₀ 1 = 0)
    (hEd : DifferentiableAt ℝ E r₀) (hHd : DifferentiableAt ℝ H r₀)
    (hSym : IsEOscillationMirrorField E H)
    (hdet : (jacobian3D (poyntingField E H) r₀).det ≠ 0)
    (hFI : IsFieldInduced E H r₀) :
    IsHFieldInduced E H r₀ ∧ E r₀ ≠ 0 := by
  have hfix : reflectY r₀ = r₀ := by ext i; fin_cases i <;> simp [hy0]
  obtain ⟨_, _, _, hH0, _, hH2⟩ := isEOscillationMirrorField_iff.mp hSym r₀
  rw [hfix] at hH0 hH2
  have hH0_zero : H r₀ 0 = 0 := by
    have h2 : (2 : ℂ) * H r₀ 0 = 0 := by linear_combination hH0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hH2_zero : H r₀ 2 = 0 := by
    have h2 : (2 : ℂ) * H r₀ 2 = 0 := by linear_combination hH2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hE_ne : E r₀ ≠ 0 := by
    intro hE0
    have hrow1 : ∀ m : Fin 3, jacobian3D (poyntingField E H) r₀ 1 m = 0 := fun m ↦ by
      rw [jacobian3D_apply, (pdR_poynting_at hEd hHd m).2.1, hE0, hH0_zero, hH2_zero]
      simp
    apply hdet
    rw [Matrix.det_fin_three, hrow1 0, hrow1 1, hrow1 2]
    ring
  obtain ⟨hS0, hEorH⟩ := isFieldInduced_iff.mp hFI
  exact ⟨isHFieldInduced_iff.mpr ⟨hS0, hEorH.resolve_left hE_ne⟩, hE_ne⟩

/-- **3D H-oscillation mirror selection rule**: any non-degenerate field-induced Poynting
singularity lying in the invariant plane $y = 0$ of a differentiable H-oscillation
mirror-symmetric electromagnetic field (in particular, any $C^1$ monochromatic Maxwell solution on
an open neighborhood of $\mathbf{r}_0$) must be E-field-induced with non-vanishing magnetic field
($\mathbf{E}(\mathbf{r}_0) = 0$ and $\mathbf{H}(\mathbf{r}_0) \neq 0$). -/
theorem eFieldInduced_of_fieldInduced_hOscillationMirror_3D
    {E H : Euclid3 → Vec3C} {r₀ : Euclid3}
    (hy0 : r₀ 1 = 0)
    (hEd : DifferentiableAt ℝ E r₀) (hHd : DifferentiableAt ℝ H r₀)
    (hSym : IsHOscillationMirrorField E H)
    (hdet : (jacobian3D (poyntingField E H) r₀).det ≠ 0)
    (hFI : IsFieldInduced E H r₀) :
    IsEFieldInduced E H r₀ ∧ H r₀ ≠ 0 := by
  have hfix : reflectY r₀ = r₀ := by ext i; fin_cases i <;> simp [hy0]
  obtain ⟨hE0, _, hE2, _, _, _⟩ := isHOscillationMirrorField_iff.mp hSym r₀
  rw [hfix] at hE0 hE2
  have hE0_zero : E r₀ 0 = 0 := by
    have h2 : (2 : ℂ) * E r₀ 0 = 0 := by linear_combination hE0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hE2_zero : E r₀ 2 = 0 := by
    have h2 : (2 : ℂ) * E r₀ 2 = 0 := by linear_combination hE2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hH_ne : H r₀ ≠ 0 := by
    intro hH0
    have hrow1 : ∀ m : Fin 3, jacobian3D (poyntingField E H) r₀ 1 m = 0 := fun m ↦ by
      rw [jacobian3D_apply, (pdR_poynting_at hEd hHd m).2.1, hH0, hE0_zero, hE2_zero]
      simp
    apply hdet
    rw [Matrix.det_fin_three, hrow1 0, hrow1 1, hrow1 2]
    ring
  obtain ⟨hS0, hEorH⟩ := isFieldInduced_iff.mp hFI
  exact ⟨isEFieldInduced_iff.mpr ⟨hS0, hEorH.resolve_right hH_ne⟩, hH_ne⟩

/-! ### 4. Localized 2D TE and TM Field-Induced vs. Polarization-Induced Classification -/

private lemma planarSliceField_eq_zero_of_eq_zero {S : Euclid3 → Euclid3} {p₀ : Euclid2}
    (h : S (embedXY p₀) = 0) :
    planarSliceField S p₀ = 0 := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, planarSliceField_apply_zero, h, PiLp.zero_apply]
  · simp only [Fin.mk_one, planarSliceField_apply_one, h, PiLp.zero_apply]

private lemma planar_potential_center_saddle_dichotomy
    {V : Set Euclid2} {u v : Euclid2 → ℝ} {S : Euclid2 → Euclid2} {c lam : ℝ} {p₀ : Euclid2}
    (hV : IsOpen V) (hp₀ : p₀ ∈ V)
    (hu : ContDiffOn ℝ 2 u V) (hv : ContDiffOn ℝ 2 v V)
    (hS0 : ∀ p ∈ V, S p 0 = c * (u p * partialDeriv2D 0 v p - v p * partialDeriv2D 0 u p))
    (hS1 : ∀ p ∈ V, S p 1 = c * (u p * partialDeriv2D 1 v p - v p * partialDeriv2D 1 u p))
    (hHu : partialDeriv2D 0 (partialDeriv2D 0 u) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 u) p₀ + lam * u p₀ = 0)
    (hHv : partialDeriv2D 0 (partialDeriv2D 0 v) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 v) p₀ + lam * v p₀ = 0)
    (hSp₀ : S p₀ = 0) (hdet : (jacobian2D S p₀).det ≠ 0) :
    (u p₀ = 0 ∧ v p₀ = 0 → IsPlanarCenter (jacobian2D S p₀)) ∧
    (¬ (u p₀ = 0 ∧ v p₀ = 0) → IsPlanarSaddle (jacobian2D S p₀)) := by
  have huAt : ContDiffAt ℝ 2 u p₀ := hu.contDiffAt (hV.mem_nhds hp₀)
  have hvAt : ContDiffAt ℝ 2 v p₀ := hv.contDiffAt (hV.mem_nhds hp₀)
  have hu1 : DifferentiableAt ℝ u p₀ := huAt.differentiableAt (by simp)
  have hv1 : DifferentiableAt ℝ v p₀ := hvAt.differentiableAt (by simp)
  have hdu_fd : DifferentiableAt ℝ (fderiv ℝ u) p₀ :=
    (huAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdv_fd : DifferentiableAt ℝ (fderiv ℝ v) p₀ :=
    (hvAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdu (i : Fin 2) : DifferentiableAt ℝ (partialDeriv2D i u) p₀ := by
    rw [funext (partialDeriv2D_apply i u)]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp
      p₀ hdu_fd
  have hdv (i : Fin 2) : DifferentiableAt ℝ (partialDeriv2D i v) p₀ := by
    rw [funext (partialDeriv2D_apply i v)]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp
      p₀ hdv_fd
  have hsym (f : Euclid2 → ℝ) (hfAt : ContDiffAt ℝ 2 f p₀) :
      partialDeriv2D 0 (partialDeriv2D 1 f) p₀ = partialDeriv2D 1 (partialDeriv2D 0 f) p₀ := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) p₀ :=
      (hfAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    rw [partialDeriv2D_apply, funext (partialDeriv2D_apply 1 f),
      partialDeriv2D_apply, funext (partialDeriv2D_apply 0 f),
      fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    exact (hfAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hM (n m : Fin 2) :
      jacobian2D S p₀ n m =
        c * (partialDeriv2D m u p₀ * partialDeriv2D n v p₀ -
          partialDeriv2D m v p₀ * partialDeriv2D n u p₀ +
          u p₀ * partialDeriv2D m (partialDeriv2D n v) p₀ -
          v p₀ * partialDeriv2D m (partialDeriv2D n u) p₀) := by
    have hev : (fun p ↦ S p n) =ᶠ[𝓝 p₀]
        fun p ↦ c * (u p * partialDeriv2D n v p - v p * partialDeriv2D n u p) :=
      Filter.eventually_of_mem (hV.mem_nhds hp₀) fun p hp ↦ by
        fin_cases n
        · exact hS0 p hp
        · exact hS1 p hp
    have hfd : fderiv ℝ
        (fun p ↦ c * (u p * partialDeriv2D n v p - v p * partialDeriv2D n u p)) p₀ =
        c • ((u p₀ • fderiv ℝ (partialDeriv2D n v) p₀ +
            partialDeriv2D n v p₀ • fderiv ℝ u p₀) -
          (v p₀ • fderiv ℝ (partialDeriv2D n u) p₀ +
            partialDeriv2D n u p₀ • fderiv ℝ v p₀)) :=
      (((hu1.hasFDerivAt.mul (hdv n).hasFDerivAt).sub
        (hv1.hasFDerivAt.mul (hdu n).hasFDerivAt)).const_mul c).fderiv
    rw [jacobian2D_apply, partialDeriv2D_apply, hev.fderiv_eq, hfd]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, partialDeriv2D_apply]
    ring
  have htr : (jacobian2D S p₀).trace = 0 := by
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    rw [hM 0 0, hM 1 1]
    linear_combination c * u p₀ * hHv - c * v p₀ * hHu
  have htr' : jacobian2D S p₀ 0 0 + jacobian2D S p₀ 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  refine ⟨fun ⟨hu0, hv0⟩ ↦ ?_, fun hne ↦ ?_⟩
  · have h00 : jacobian2D S p₀ 0 0 = 0 := by rw [hM 0 0, hu0, hv0]; ring
    have h11 : jacobian2D S p₀ 1 1 = 0 := by rw [hM 1 1, hu0, hv0]; ring
    have hskew : jacobian2D S p₀ 0 1 = -jacobian2D S p₀ 1 0 := by
      rw [hM 0 1, hM 1 0, hu0, hv0]; ring
    have h10_ne : jacobian2D S p₀ 1 0 ≠ 0 := by
      intro h0; apply hdet; rw [Matrix.det_fin_two, h00, h11, hskew, h0]; ring
    rw [isPlanarCenter_iff, planarDiscriminant_apply, h00, h11, hskew]
    exact ⟨htr, by nlinarith [sq_pos_of_ne_zero h10_ne]⟩
  · have hc_ne : c ≠ 0 := by
      intro hc0; apply hdet
      rw [Matrix.det_fin_two, hM 0 0, hM 0 1, hM 1 0, hM 1 1, hc0]; ring
    have hw0 : u p₀ * partialDeriv2D 0 v p₀ - v p₀ * partialDeriv2D 0 u p₀ = 0 := by
      have h0 := congrArg (fun q : Euclid2 ↦ q 0) hSp₀
      rw [hS0 p₀ hp₀, PiLp.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc_ne
    have hw1 : u p₀ * partialDeriv2D 1 v p₀ - v p₀ * partialDeriv2D 1 u p₀ = 0 := by
      have h1 := congrArg (fun q : Euclid2 ↦ q 1) hSp₀
      rw [hS1 p₀ hp₀, PiLp.zero_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left hc_ne
    have hjac_zero : partialDeriv2D 0 u p₀ * partialDeriv2D 1 v p₀ -
        partialDeriv2D 0 v p₀ * partialDeriv2D 1 u p₀ = 0 := by
      have hpos : 0 < u p₀ ^ 2 + v p₀ ^ 2 := by
        by_cases hu0 : u p₀ = 0
        · have hv0 : v p₀ ≠ 0 := fun h ↦ hne ⟨hu0, h⟩
          nlinarith [sq_pos_of_ne_zero hv0]
        · nlinarith [sq_pos_of_ne_zero hu0, sq_nonneg (v p₀)]
      have hmul : (u p₀ ^ 2 + v p₀ ^ 2) *
          (partialDeriv2D 0 u p₀ * partialDeriv2D 1 v p₀ -
            partialDeriv2D 0 v p₀ * partialDeriv2D 1 u p₀) = 0 := by
        linear_combination
          (u p₀ * partialDeriv2D 0 u p₀ + v p₀ * partialDeriv2D 0 v p₀) * hw1 -
          (u p₀ * partialDeriv2D 1 u p₀ + v p₀ * partialDeriv2D 1 v p₀) * hw0
      exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    have hsymM : jacobian2D S p₀ 0 1 = jacobian2D S p₀ 1 0 := by
      rw [hM 0 1, hM 1 0, hsym u huAt, hsym v hvAt]
      linear_combination -2 * c * hjac_zero
    have hdet_eq : (jacobian2D S p₀).det =
        -(jacobian2D S p₀ 0 0 ^ 2 + jacobian2D S p₀ 0 1 ^ 2) := by
      rw [Matrix.det_fin_two, show jacobian2D S p₀ 1 1 = -jacobian2D S p₀ 0 0 by linarith, hsymM]
      ring
    rw [isPlanarSaddle_iff]
    by_contra hge
    push Not at hge
    apply hdet
    nlinarith [sq_nonneg (jacobian2D S p₀ 0 0), sq_nonneg (jacobian2D S p₀ 0 1)]

private lemma pd_slice_re_im_on {U : Set Euclid3} {F : Euclid3 → Vec3C}
    (hU : IsOpen U) (hF2 : ContDiffOn ℝ 2 F U) :
    let V : Set Euclid2 := {q | embedXY q ∈ U}
    let u : Euclid2 → ℝ := fun q ↦ (F (embedXY q) 2).re
    let v : Euclid2 → ℝ := fun q ↦ (F (embedXY q) 2).im
    IsOpen V ∧ ContDiffOn ℝ 2 u V ∧ ContDiffOn ℝ 2 v V ∧
      ∀ p ∈ V, ∀ j : Fin 2,
        partialDerivComplex (if j = 0 then (0 : Fin 3) else 1) (fun r ↦ F r 2) (embedXY p) =
          (partialDeriv2D j u p : ℂ) + Complex.I * (partialDeriv2D j v p : ℂ) := by
  intro V u v
  have hV : IsOpen V := by
    have heq : V = embXYCLM ⁻¹' U := by ext q; simp [V, embXYCLM_eq]
    rw [heq]
    exact hU.preimage embXYCLM.continuous
  have hF2c : ContDiffOn ℝ 2 (fun r ↦ F r 2) U :=
    (((EuclideanSpace.proj (2 : Fin 3) : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff).comp_contDiffOn
      hF2
  have hxy : ContDiffOn ℝ 2 (fun q ↦ F (embedXY q) 2) V := by
    rw [show (fun q ↦ F (embedXY q) 2) = (fun r ↦ F r 2) ∘ embXYCLM by
      funext q; simp [embXYCLM_eq]]
    exact hF2c.comp embXYCLM.contDiff.contDiffOn fun q hq ↦ by simpa [V, embXYCLM_eq] using hq
  refine ⟨hV, Complex.reCLM.contDiff.comp_contDiffOn hxy,
    Complex.imCLM.contDiff.comp_contDiffOn hxy, fun p hp j ↦ ?_⟩
  have hd : DifferentiableAt ℝ (fun r ↦ F r 2) (embXYCLM p) := by
    rw [embXYCLM_eq]
    exact (hF2c.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hu_eq : u = (Complex.reCLM ∘ fun r ↦ F r 2) ∘ embXYCLM := by
    funext q; simp [u, embXYCLM_eq]
  have hv_eq : v = (Complex.imCLM ∘ fun r ↦ F r 2) ∘ embXYCLM := by
    funext q; simp [v, embXYCLM_eq]
  have hre_p : partialDeriv2D j u p =
      (partialDerivComplex (if j = 0 then 0 else 1) (fun r ↦ F r 2) (embedXY p)).re := by
    rw [partialDeriv2D_apply, hu_eq,
      fderiv_comp p (Complex.reCLM.differentiableAt.comp _ hd) embXYCLM.differentiableAt,
      (Complex.reCLM.hasFDerivAt.comp (embXYCLM p) hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      embXYCLM.fderiv, embXYCLM_single j, embXYCLM_eq, partialDerivComplex_apply]
    rfl
  have him_p : partialDeriv2D j v p =
      (partialDerivComplex (if j = 0 then 0 else 1) (fun r ↦ F r 2) (embedXY p)).im := by
    rw [partialDeriv2D_apply, hv_eq,
      fderiv_comp p (Complex.imCLM.differentiableAt.comp _ hd) embXYCLM.differentiableAt,
      (Complex.imCLM.hasFDerivAt.comp (embXYCLM p) hd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      embXYCLM.fderiv, embXYCLM_single j, embXYCLM_eq, partialDerivComplex_apply]
    rfl
  rw [hre_p, him_p]
  linear_combination (Complex.re_add_im
    (partialDerivComplex (if j = 0 then 0 else 1) (fun r ↦ F r 2) (embedXY p))).symm

private lemma pd_from_slice_formula_on {U : Set Euclid3} {V : Set Euclid2}
    {G : Euclid3 → Vec3C} {u v : Euclid2 → ℝ} {p₀ : Euclid2}
    (hU : IsOpen U) (hV : IsOpen V) (hp₀ : p₀ ∈ V) (hUp₀ : embedXY p₀ ∈ U)
    (hG2 : ContDiffOn ℝ 2 G U) (hu : ContDiffOn ℝ 2 u V) (hv : ContDiffOn ℝ 2 v V)
    (i : Fin 3) (j : Fin 2) (c : ℂ)
    (hform : ∀ q ∈ V, G (embedXY q) i =
      c * ((partialDeriv2D j u q : ℂ) + Complex.I * (partialDeriv2D j v q : ℂ))) :
    partialDerivComplex (if j = 0 then (0 : Fin 3) else 1) (fun r ↦ G r i) (embedXY p₀) =
      c * ((partialDeriv2D j (partialDeriv2D j u) p₀ : ℂ) +
        Complex.I * (partialDeriv2D j (partialDeriv2D j v) p₀ : ℂ)) := by
  have hGd : DifferentiableAt ℝ (fun r ↦ G r i) (embedXY p₀) :=
    (((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp _
      ((hG2.contDiffAt (hU.mem_nhds hUp₀)).differentiableAt (by simp))
  have hdu : DifferentiableAt ℝ (partialDeriv2D j u) p₀ := by
    rw [funext (partialDeriv2D_apply j u)]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp p₀
      (((hu.contDiffAt (hV.mem_nhds hp₀)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by simp))
  have hdv : DifferentiableAt ℝ (partialDeriv2D j v) p₀ := by
    rw [funext (partialDeriv2D_apply j v)]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp p₀
      (((hv.contDiffAt (hV.mem_nhds hp₀)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by simp))
  have hLHS : fderiv ℝ (fun q ↦ G (embedXY q) i) p₀ (EuclideanSpace.single j 1) =
      partialDerivComplex (if j = 0 then (0 : Fin 3) else 1) (fun r ↦ G r i) (embedXY p₀) := by
    rw [show (fun q ↦ G (embedXY q) i) = (fun r ↦ G r i) ∘ embXYCLM by
      funext q; simp [embXYCLM_eq],
      fderiv_comp p₀ (by simpa [embXYCLM_eq] using hGd) embXYCLM.differentiableAt,
      ContinuousLinearMap.comp_apply, embXYCLM.fderiv, embXYCLM_single j, embXYCLM_eq]
    rfl
  have hev : (fun q ↦ G (embedXY q) i) =ᶠ[𝓝 p₀]
      fun q ↦ c * ((partialDeriv2D j u q : ℂ) + Complex.I * (partialDeriv2D j v q : ℂ)) :=
    Filter.eventually_of_mem (hV.mem_nhds hp₀) hform
  have hduC : HasFDerivAt (fun q ↦ (partialDeriv2D j u q : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (partialDeriv2D j u) p₀)) p₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp p₀ hdu.hasFDerivAt
  have hdvC : HasFDerivAt (fun q ↦ (partialDeriv2D j v q : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (partialDeriv2D j v) p₀)) p₀ :=
    Complex.ofRealCLM.hasFDerivAt.comp p₀ hdv.hasFDerivAt
  have hsum_fd : fderiv ℝ
      (fun q ↦ c * ((partialDeriv2D j u q : ℂ) + Complex.I * (partialDeriv2D j v q : ℂ))) p₀ =
      c • (Complex.ofRealCLM.comp (fderiv ℝ (partialDeriv2D j u) p₀) +
        Complex.I • Complex.ofRealCLM.comp (fderiv ℝ (partialDeriv2D j v) p₀)) :=
    ((hduC.add (hdvC.const_mul Complex.I)).const_mul c).fderiv
  rw [← hLHS, hev.fderiv_eq, hsum_fd]
  simp [partialDeriv2D_apply]
  ring

private lemma jacobian2D_slice_poynting {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hEd : DifferentiableAt ℝ E (embedXY p₀)) (hHd : DifferentiableAt ℝ H (embedXY p₀))
    (n m : Fin 2) :
    jacobian2D (planarSliceField (poyntingField E H)) p₀ n m =
      jacobian3D (poyntingField E H) (embedXY p₀)
        (if n = 0 then (0 : Fin 3) else 1) (if m = 0 then (0 : Fin 3) else 1) := by
  have hcomp : (fun p ↦ planarSliceField (poyntingField E H) p n) =
      (fun r ↦ poyntingField E H r (if n = 0 then (0 : Fin 3) else 1)) ∘ embXYCLM := by
    funext p; fin_cases n <;> simp [embXYCLM_eq]
  have hrc (i j : Fin 3) :
      DifferentiableAt ℝ (fun r ↦ (E r i * starRingEnd ℂ (H r j)).re) (embedXY p₀) :=
    Complex.reCLM.differentiableAt.comp _
      (((((EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp _
        hEd).mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp _
        ((((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt).comp _
          hHd)))
  have hSd : DifferentiableAt ℝ
      (fun r ↦ poyntingField E H r (if n = 0 then (0 : Fin 3) else 1)) (embedXY p₀) := by
    fin_cases n
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [show (fun r ↦ poyntingField E H r 0) =
          fun r ↦ (E r 1 * starRingEnd ℂ (H r 2)).re - (E r 2 * starRingEnd ℂ (H r 1)).re by
            funext r; simp]
      exact (hrc 1 2).sub (hrc 2 1)
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [show (fun r ↦ poyntingField E H r 1) =
          fun r ↦ (E r 2 * starRingEnd ℂ (H r 0)).re - (E r 0 * starRingEnd ℂ (H r 2)).re by
            funext r; simp]
      exact (hrc 2 0).sub (hrc 0 2)
  rw [jacobian2D_apply, partialDeriv2D_apply, hcomp,
    fderiv_comp p₀ (by simpa [embXYCLM_eq] using hSd) embXYCLM.differentiableAt,
    ContinuousLinearMap.comp_apply, embXYCLM.fderiv, embXYCLM_single m, embXYCLM_eq,
    jacobian3D_apply, partialDerivReal_apply]

private lemma jacobian2D_slice_eq_zero_of_both_zero {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hEd : DifferentiableAt ℝ E (embedXY p₀)) (hHd : DifferentiableAt ℝ H (embedXY p₀))
    (hE0 : E (embedXY p₀) = 0) (hH0 : H (embedXY p₀) = 0) :
    (jacobian2D (planarSliceField (poyntingField E H)) p₀).det = 0 := by
  have hM0 (n m : Fin 2) : jacobian2D (planarSliceField (poyntingField E H)) p₀ n m = 0 := by
    rw [jacobian2D_slice_poynting hEd hHd n m, jacobian3D_apply]
    fin_cases n
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [(pdR_poynting_at hEd hHd _).1, hE0, hH0]; simp
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [(pdR_poynting_at hEd hHd _).2.1, hE0, hH0]; simp
  rw [Matrix.det_fin_two, hM0 0 0, hM0 0 1, hM0 1 0, hM0 1 1]; ring

private lemma not_planarCenter_and_saddle {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : IsPlanarCenter M) (hS : IsPlanarSaddle M) : False := by
  have htr : M 0 0 + M 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using (isPlanarCenter_iff.mp hC).1
  have hdisc := (isPlanarCenter_iff.mp hC).2
  have hdet := isPlanarSaddle_iff.mp hS
  rw [Matrix.det_fin_two] at hdet
  rw [planarDiscriminant_apply] at hdisc
  nlinarith

private lemma te_potential_data_on {U : Set Euclid3} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C}
    {p₀ : Euclid2} (hU : IsOpen U) (hp₀ : embedXY p₀ ∈ U)
    (hk : 0 < k) (hε_im : ε.im = 0) (hε_re : ε.re ≠ 0)
    (hE2 : ContDiffOn ℝ 2 E U) (hH2 : ContDiffOn ℝ 2 H U)
    (hTE : IsCylinderTEField E H) (hMax : IsMonochromaticMaxwell k ε 1 E H U) :
    let V : Set Euclid2 := {p | embedXY p ∈ U}
    let u : Euclid2 → ℝ := fun p ↦ (H (embedXY p) 2).re
    let v : Euclid2 → ℝ := fun p ↦ (H (embedXY p) 2).im
    IsOpen V ∧ p₀ ∈ V ∧ ContDiffOn ℝ 2 u V ∧ ContDiffOn ℝ 2 v V ∧
    (∀ p ∈ V, planarSliceField (poyntingField E H) p 0 =
      (1 / (k * ε.re)) * (u p * partialDeriv2D 0 v p - v p * partialDeriv2D 0 u p)) ∧
    (∀ p ∈ V, planarSliceField (poyntingField E H) p 1 =
      (1 / (k * ε.re)) * (u p * partialDeriv2D 1 v p - v p * partialDeriv2D 1 u p)) ∧
    (partialDeriv2D 0 (partialDeriv2D 0 u) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 u) p₀ + (k ^ 2 * ε.re) * u p₀ = 0) ∧
    (partialDeriv2D 0 (partialDeriv2D 0 v) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 v) p₀ + (k ^ 2 * ε.re) * v p₀ = 0) := by
  intro V u v
  obtain ⟨_, _, hcurlE, hcurlH⟩ := isMonochromaticMaxwell_iff.mp hMax
  obtain ⟨_, hcomp⟩ := isCylinderTEField_iff.mp hTE
  have hε_eq : ε = (ε.re : ℂ) := Complex.ext rfl (by simpa using hε_im)
  obtain ⟨hV, hu_cd, hv_cd, hpdH2⟩ :
      IsOpen V ∧ ContDiffOn ℝ 2 u V ∧ ContDiffOn ℝ 2 v V ∧
        ∀ p ∈ V, ∀ j : Fin 2,
          partialDerivComplex (if j = 0 then (0 : Fin 3) else 1) (fun r ↦ H r 2) (embedXY p) =
            (partialDeriv2D j u p : ℂ) + Complex.I * (partialDeriv2D j v p : ℂ) :=
    pd_slice_re_im_on hU hH2
  have hpd_zero (f : Euclid3 → ℂ) (hf : ∀ r, f r = 0) (j : Fin 3) (r : Euclid3) :
      partialDerivComplex j f r = 0 := by rw [funext hf]; simp
  have hkε_re : k * ε.re ≠ 0 := mul_ne_zero hk.ne' hε_re
  have hkε : ((k * ε.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkε_re
  have hIkε : -(Complex.I * (k : ℂ) * (ε.re : ℂ)) ≠ 0 := by
    intro hz; apply hkε
    have h0 : Complex.I * ((k * ε.re : ℝ) : ℂ) = 0 := by push_cast; linear_combination -hz
    exact (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
  have hHz (p : Euclid2) : H (embedXY p) 2 = (u p : ℂ) + Complex.I * (v p : ℂ) := by
    dsimp only [u, v]
    linear_combination (Complex.re_add_im (H (embedXY p) 2)).symm
  have hE0_eq : ∀ p ∈ V,
      E (embedXY p) 0 = Complex.I / ((k * ε.re : ℝ) : ℂ) *
        ((partialDeriv2D 1 u p : ℂ) + Complex.I * (partialDeriv2D 1 v p : ℂ)) := by
    intro p hp
    have h0 := congrArg (fun w : Vec3C ↦ w 0) (hcurlH (embedXY p) hp)
    simp only [classicalCurlVec3C_apply_zero, PiLp.smul_apply, smul_eq_mul,
      hpd_zero (fun r ↦ H r 1) (fun r ↦ (hcomp r).2.2), sub_zero] at h0
    have h1 := hpdH2 p hp 1
    simp only [one_ne_zero, ↓reduceIte] at h1
    rw [h1, hε_eq] at h0; apply mul_left_cancel₀ hIkε
    rw [← h0, Complex.ext_iff]
    simp [div_eq_mul_inv]
    constructor <;> field_simp [hk.ne', hε_re]
  have hE1_eq : ∀ p ∈ V,
      E (embedXY p) 1 = -Complex.I / ((k * ε.re : ℝ) : ℂ) *
        ((partialDeriv2D 0 u p : ℂ) + Complex.I * (partialDeriv2D 0 v p : ℂ)) := by
    intro p hp
    have h1 := congrArg (fun w : Vec3C ↦ w 1) (hcurlH (embedXY p) hp)
    simp only [classicalCurlVec3C_apply_one, PiLp.smul_apply, smul_eq_mul,
      hpd_zero (fun r ↦ H r 0) (fun r ↦ (hcomp r).2.1), zero_sub] at h1
    have h0 := hpdH2 p hp 0; simp only [↓reduceIte] at h0
    rw [h0, hε_eq] at h1; apply mul_left_cancel₀ hIkε
    rw [← h1, Complex.ext_iff]
    simp [div_eq_mul_inv]
    constructor <;> field_simp [hk.ne', hε_re]
  have hS0 : ∀ p ∈ V, planarSliceField (poyntingField E H) p 0 =
      (1 / (k * ε.re)) * (u p * partialDeriv2D 0 v p - v p * partialDeriv2D 0 u p) := by
    intro p hp
    rw [planarSliceField_apply_zero, poyntingField_apply, poyntingVecAt_apply_zero,
      (hcomp (embedXY p)).1, (hcomp (embedXY p)).2.2, hE1_eq p hp, hHz p]
    simp [div_eq_mul_inv]
    field_simp [hk.ne', hε_re]; ring
  have hS1 : ∀ p ∈ V, planarSliceField (poyntingField E H) p 1 =
      (1 / (k * ε.re)) * (u p * partialDeriv2D 1 v p - v p * partialDeriv2D 1 u p) := by
    intro p hp
    rw [planarSliceField_apply_one, poyntingField_apply, poyntingVecAt_apply_one,
      (hcomp (embedXY p)).1, (hcomp (embedXY p)).2.1, hE0_eq p hp, hHz p]
    simp [div_eq_mul_inv]
    field_simp [hk.ne', hε_re]; ring
  have hE_curl := congrArg (fun w : Vec3C ↦ w 2) (hcurlE (embedXY p₀) hp₀)
  simp only [classicalCurlVec3C_apply_two, PiLp.smul_apply, smul_eq_mul, mul_one] at hE_curl
  have hpdE1 := pd_from_slice_formula_on hU hV hp₀ hp₀ hE2 hu_cd hv_cd 1 0
    (-Complex.I / ((k * ε.re : ℝ) : ℂ)) hE1_eq
  have hpdE0 := pd_from_slice_formula_on hU hV hp₀ hp₀ hE2 hu_cd hv_cd 0 1
    (Complex.I / ((k * ε.re : ℝ) : ℂ)) hE0_eq
  simp only [↓reduceIte, one_ne_zero] at hpdE1 hpdE0
  rw [hpdE1, hpdE0, hHz p₀] at hE_curl
  have hHu : partialDeriv2D 0 (partialDeriv2D 0 u) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 u) p₀ + (k ^ 2 * ε.re) * u p₀ = 0 := by
    have him := congrArg Complex.im hE_curl
    simp [div_eq_mul_inv] at him
    field_simp [hk.ne', hε_re] at him
    simp only [partialDeriv2D_apply]
    linarith
  have hHv : partialDeriv2D 0 (partialDeriv2D 0 v) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 v) p₀ + (k ^ 2 * ε.re) * v p₀ = 0 := by
    have hre := congrArg Complex.re hE_curl
    simp [div_eq_mul_inv] at hre
    field_simp [hk.ne', hε_re] at hre
    simp only [partialDeriv2D_apply]
    linarith
  exact ⟨hV, hp₀, hu_cd, hv_cd, hS0, hS1, hHu, hHv⟩

/-- **2D TE cylinder center characterization**: on any open region $U \subseteq \mathbb{R}^3$, for
any $C^2$ lossless ($\mathrm{Im}\,\varepsilon = 0$, $\mathrm{Re}\,\varepsilon \neq 0$, $\mu = 1$)
2D TE cylinder Maxwell field, a non-degenerate planar Poynting singularity at $p_0 \in \mathbb{R}^2$
with $\mathrm{embedXY}(p_0) \in U$ is a planar center if and only if it is H-field-induced, and
every planar center has non-vanishing electric field.

The guard $\mathrm{Re}\,\varepsilon \neq 0$ is sharp: at $\varepsilon = 0$, the fields
$\mathbf{E}(x, y, z) = (x - i k y / 2,\, y + i k x / 2,\, 0)$ and $\mathbf{H}(x, y, z) = (0, 0, 1)$
satisfy the 2D TE Maxwell equations and produce a non-degenerate planar center at the origin even
though $\mathbf{H}(0) \neq 0$ (`cylinderTE_epsZero_counterexample`). -/
theorem cylinderTE_center_iff_hFieldInduced
    {U : Set Euclid3} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hU : IsOpen U) (hp₀ : embedXY p₀ ∈ U)
    (hk : 0 < k) (hε_im : ε.im = 0) (hε_re : ε.re ≠ 0)
    (hE2 : ContDiffOn ℝ 2 E U) (hH2 : ContDiffOn ℝ 2 H U)
    (hTE : IsCylinderTEField E H) (hMax : IsMonochromaticMaxwell k ε 1 E H U)
    (hS0 : poyntingField E H (embedXY p₀) = 0)
    (hdet : (jacobian2D (planarSliceField (poyntingField E H)) p₀).det ≠ 0) :
    (IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) p₀) ↔
      IsHFieldInduced E H (embedXY p₀)) ∧
    (IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) p₀) →
      E (embedXY p₀) ≠ 0) := by
  obtain ⟨hV, hpV, hu, hv, hS_0, hS_1, hHu, hHv⟩ :=
    te_potential_data_on hU hp₀ hk hε_im hε_re hE2 hH2 hTE hMax
  have hslice0 := planarSliceField_eq_zero_of_eq_zero hS0
  obtain ⟨hZ_center, hNZ_saddle⟩ :=
    planar_potential_center_saddle_dichotomy hV hpV hu hv hS_0 hS_1 hHu hHv hslice0 hdet
  have hH_iff : H (embedXY p₀) = 0 ↔
      (H (embedXY p₀) 2).re = 0 ∧ (H (embedXY p₀) 2).im = 0 := by
    obtain ⟨_, hH0, hH1⟩ := (isCylinderTEField_iff.mp hTE).2 (embedXY p₀)
    refine ⟨fun h0 ↦ by simp [h0], fun ⟨hre, him⟩ ↦ ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.zero_apply]; exact hH0
    · simp only [Fin.mk_one, PiLp.zero_apply]; exact hH1
    · simp only [Fin.reduceFinMk, PiLp.zero_apply]; exact Complex.ext hre him
  have hiff : IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) p₀) ↔
      IsHFieldInduced E H (embedXY p₀) := by
    rw [isHFieldInduced_iff]
    exact ⟨fun hC ↦ ⟨hS0, hH_iff.mpr (by
        by_contra hne
        exact not_planarCenter_and_saddle hC (hNZ_saddle hne))⟩,
      fun ⟨_, hH0⟩ ↦ hZ_center (hH_iff.mp hH0)⟩
  have hEd : DifferentiableAt ℝ E (embedXY p₀) :=
    (hE2.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp)
  have hHd : DifferentiableAt ℝ H (embedXY p₀) :=
    (hH2.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp)
  exact ⟨hiff, fun hC hE0 ↦
    hdet (jacobian2D_slice_eq_zero_of_both_zero hEd hHd hE0
      (isHFieldInduced_iff.mp (hiff.mp hC)).2)⟩

/-- **2D TE polarization-induced singularities are saddles**: on any open region
$U \subseteq \mathbb{R}^3$, for any $C^2$ lossless ($\mathrm{Im}\,\varepsilon = 0$,
$\mathrm{Re}\,\varepsilon \neq 0$, $\mu = 1$) 2D TE cylinder Maxwell field, every non-degenerate
polarization-induced singularity in $U$ is a planar saddle.

As shown in `cylinderTE_epsZero_counterexample`, the guard $\mathrm{Re}\,\varepsilon \neq 0$ cannot
be dropped: at $\varepsilon = 0$, $\mathbf{E}(x, y, z) = (x - i(1 + k y / 2),\, y + i(1 + k x / 2),
0)$ and $\mathbf{H}(x, y, z) = (0, 0, 1)$ exhibit a non-degenerate polarization-induced planar
center. -/
theorem cylinderTE_polarizationInduced_is_saddle
    {U : Set Euclid3} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hU : IsOpen U) (hp₀ : embedXY p₀ ∈ U)
    (hk : 0 < k) (hε_im : ε.im = 0) (hε_re : ε.re ≠ 0)
    (hE2 : ContDiffOn ℝ 2 E U) (hH2 : ContDiffOn ℝ 2 H U)
    (hTE : IsCylinderTEField E H) (hMax : IsMonochromaticMaxwell k ε 1 E H U)
    (hPI : IsPolarizationInduced E H (embedXY p₀))
    (hdet : (jacobian2D (planarSliceField (poyntingField E H)) p₀).det ≠ 0) :
    IsPlanarSaddle (jacobian2D (planarSliceField (poyntingField E H)) p₀) := by
  obtain ⟨hV, hpV, hu, hv, hS_0, hS_1, hHu, hHv⟩ :=
    te_potential_data_on hU hp₀ hk hε_im hε_re hE2 hH2 hTE hMax
  obtain ⟨hS0, _, hHne⟩ := isPolarizationInduced_iff.mp hPI
  have hslice0 := planarSliceField_eq_zero_of_eq_zero hS0
  apply (planar_potential_center_saddle_dichotomy hV hpV hu hv hS_0 hS_1 hHu hHv hslice0 hdet).2
  rintro ⟨hre, him⟩; apply hHne
  obtain ⟨_, hH0, hH1⟩ := (isCylinderTEField_iff.mp hTE).2 (embedXY p₀)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.zero_apply]; exact hH0
  · simp only [Fin.mk_one, PiLp.zero_apply]; exact hH1
  · simp only [Fin.reduceFinMk, PiLp.zero_apply]; exact Complex.ext hre him

private lemma tm_potential_data_on {U : Set Euclid3} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C}
    {p₀ : Euclid2} (hU : IsOpen U) (hp₀ : embedXY p₀ ∈ U)
    (hk : 0 < k) (hε_im : ε.im = 0)
    (hE2 : ContDiffOn ℝ 2 E U) (hH2 : ContDiffOn ℝ 2 H U)
    (hTM : IsCylinderTMField E H) (hMax : IsMonochromaticMaxwell k ε 1 E H U) :
    let V : Set Euclid2 := {p | embedXY p ∈ U}
    let u : Euclid2 → ℝ := fun p ↦ (E (embedXY p) 2).re
    let v : Euclid2 → ℝ := fun p ↦ (E (embedXY p) 2).im
    IsOpen V ∧ p₀ ∈ V ∧ ContDiffOn ℝ 2 u V ∧ ContDiffOn ℝ 2 v V ∧
    (∀ p ∈ V, planarSliceField (poyntingField E H) p 0 =
      (1 / k) * (u p * partialDeriv2D 0 v p - v p * partialDeriv2D 0 u p)) ∧
    (∀ p ∈ V, planarSliceField (poyntingField E H) p 1 =
      (1 / k) * (u p * partialDeriv2D 1 v p - v p * partialDeriv2D 1 u p)) ∧
    (partialDeriv2D 0 (partialDeriv2D 0 u) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 u) p₀ + (k ^ 2 * ε.re) * u p₀ = 0) ∧
    (partialDeriv2D 0 (partialDeriv2D 0 v) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 v) p₀ + (k ^ 2 * ε.re) * v p₀ = 0) := by
  intro V u v
  obtain ⟨_, _, hcurlE, hcurlH⟩ := isMonochromaticMaxwell_iff.mp hMax
  obtain ⟨_, hcomp⟩ := isCylinderTMField_iff.mp hTM
  have hε_eq : ε = (ε.re : ℂ) := Complex.ext rfl (by simpa using hε_im)
  obtain ⟨hV, hu_cd, hv_cd, hpdE2⟩ :
      IsOpen V ∧ ContDiffOn ℝ 2 u V ∧ ContDiffOn ℝ 2 v V ∧
        ∀ p ∈ V, ∀ j : Fin 2,
          partialDerivComplex (if j = 0 then (0 : Fin 3) else 1) (fun r ↦ E r 2) (embedXY p) =
            (partialDeriv2D j u p : ℂ) + Complex.I * (partialDeriv2D j v p : ℂ) :=
    pd_slice_re_im_on hU hE2
  have hpd_zero (f : Euclid3 → ℂ) (hf : ∀ r, f r = 0) (j : Fin 3) (r : Euclid3) :
      partialDerivComplex j f r = 0 := by rw [funext hf]; simp
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hIk : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hkC
  have hEz (p : Euclid2) : E (embedXY p) 2 = (u p : ℂ) + Complex.I * (v p : ℂ) := by
    dsimp only [u, v]
    linear_combination (Complex.re_add_im (E (embedXY p) 2)).symm
  have hH0_eq : ∀ p ∈ V,
      H (embedXY p) 0 = -Complex.I / (k : ℂ) *
        ((partialDeriv2D 1 u p : ℂ) + Complex.I * (partialDeriv2D 1 v p : ℂ)) := by
    intro p hp
    have h0 := congrArg (fun w : Vec3C ↦ w 0) (hcurlE (embedXY p) hp)
    simp only [classicalCurlVec3C_apply_zero, PiLp.smul_apply, smul_eq_mul, mul_one,
      hpd_zero (fun r ↦ E r 1) (fun r ↦ (hcomp r).2.1), sub_zero] at h0
    have h1 := hpdE2 p hp 1
    simp only [one_ne_zero, ↓reduceIte] at h1
    rw [h1] at h0; apply mul_left_cancel₀ hIk
    rw [← h0, Complex.ext_iff]
    simp [div_eq_mul_inv]
    constructor <;> field_simp [hk.ne']
  have hH1_eq : ∀ p ∈ V,
      H (embedXY p) 1 = Complex.I / (k : ℂ) *
        ((partialDeriv2D 0 u p : ℂ) + Complex.I * (partialDeriv2D 0 v p : ℂ)) := by
    intro p hp
    have h1 := congrArg (fun w : Vec3C ↦ w 1) (hcurlE (embedXY p) hp)
    simp only [classicalCurlVec3C_apply_one, PiLp.smul_apply, smul_eq_mul, mul_one,
      hpd_zero (fun r ↦ E r 0) (fun r ↦ (hcomp r).1), zero_sub] at h1
    have h0 := hpdE2 p hp 0; simp only [↓reduceIte] at h0
    rw [h0] at h1; apply mul_left_cancel₀ hIk
    rw [← h1, Complex.ext_iff]
    simp [div_eq_mul_inv]
    constructor <;> field_simp [hk.ne']
  have hS0 : ∀ p ∈ V, planarSliceField (poyntingField E H) p 0 =
      (1 / k) * (u p * partialDeriv2D 0 v p - v p * partialDeriv2D 0 u p) := by
    intro p hp
    rw [planarSliceField_apply_zero, poyntingField_apply, poyntingVecAt_apply_zero,
      (hcomp (embedXY p)).2.1, (hcomp (embedXY p)).2.2, hH1_eq p hp, hEz p]
    simp [div_eq_mul_inv]
    field_simp [hk.ne']
  have hS1 : ∀ p ∈ V, planarSliceField (poyntingField E H) p 1 =
      (1 / k) * (u p * partialDeriv2D 1 v p - v p * partialDeriv2D 1 u p) := by
    intro p hp
    rw [planarSliceField_apply_one, poyntingField_apply, poyntingVecAt_apply_one,
      (hcomp (embedXY p)).1, (hcomp (embedXY p)).2.2, hH0_eq p hp, hEz p]
    simp [div_eq_mul_inv]
    field_simp [hk.ne']
  have hH_curl := congrArg (fun w : Vec3C ↦ w 2) (hcurlH (embedXY p₀) hp₀)
  simp only [classicalCurlVec3C_apply_two, PiLp.smul_apply, smul_eq_mul] at hH_curl
  have hpdH1 := pd_from_slice_formula_on hU hV hp₀ hp₀ hH2 hu_cd hv_cd 1 0
    (Complex.I / (k : ℂ)) hH1_eq
  have hpdH0 := pd_from_slice_formula_on hU hV hp₀ hp₀ hH2 hu_cd hv_cd 0 1
    (-Complex.I / (k : ℂ)) hH0_eq
  simp only [↓reduceIte, one_ne_zero] at hpdH1 hpdH0
  rw [hpdH1, hpdH0, hε_eq, hEz p₀] at hH_curl
  have hHu : partialDeriv2D 0 (partialDeriv2D 0 u) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 u) p₀ + (k ^ 2 * ε.re) * u p₀ = 0 := by
    have him := congrArg Complex.im hH_curl
    simp [div_eq_mul_inv] at him
    field_simp [hk.ne'] at him
    simp only [partialDeriv2D_apply]
    linarith
  have hHv : partialDeriv2D 0 (partialDeriv2D 0 v) p₀ +
      partialDeriv2D 1 (partialDeriv2D 1 v) p₀ + (k ^ 2 * ε.re) * v p₀ = 0 := by
    have hre := congrArg Complex.re hH_curl
    simp [div_eq_mul_inv] at hre
    field_simp [hk.ne'] at hre
    simp only [partialDeriv2D_apply]
    linarith
  exact ⟨hV, hp₀, hu_cd, hv_cd, hS0, hS1, hHu, hHv⟩

/-- **2D TM cylinder center characterization**: on any open region $U \subseteq \mathbb{R}^3$, for
any $C^2$ lossless ($\mathrm{Im}\,\varepsilon = 0$, $\mu = 1$) 2D TM cylinder Maxwell field, a
non-degenerate planar Poynting singularity at $p_0 \in \mathbb{R}^2$ with
$\mathrm{embedXY}(p_0) \in U$ is a planar center if and only if it is E-field-induced, and every
planar center has non-vanishing magnetic field. -/
theorem cylinderTM_center_iff_eFieldInduced
    {U : Set Euclid3} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hU : IsOpen U) (hp₀ : embedXY p₀ ∈ U)
    (hk : 0 < k) (hε_im : ε.im = 0)
    (hE2 : ContDiffOn ℝ 2 E U) (hH2 : ContDiffOn ℝ 2 H U)
    (hTM : IsCylinderTMField E H) (hMax : IsMonochromaticMaxwell k ε 1 E H U)
    (hS0 : poyntingField E H (embedXY p₀) = 0)
    (hdet : (jacobian2D (planarSliceField (poyntingField E H)) p₀).det ≠ 0) :
    (IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) p₀) ↔
      IsEFieldInduced E H (embedXY p₀)) ∧
    (IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) p₀) →
      H (embedXY p₀) ≠ 0) := by
  obtain ⟨hV, hpV, hu, hv, hS_0, hS_1, hHu, hHv⟩ :=
    tm_potential_data_on hU hp₀ hk hε_im hE2 hH2 hTM hMax
  have hslice0 := planarSliceField_eq_zero_of_eq_zero hS0
  obtain ⟨hZ_center, hNZ_saddle⟩ :=
    planar_potential_center_saddle_dichotomy hV hpV hu hv hS_0 hS_1 hHu hHv hslice0 hdet
  have hE_iff : E (embedXY p₀) = 0 ↔
      (E (embedXY p₀) 2).re = 0 ∧ (E (embedXY p₀) 2).im = 0 := by
    obtain ⟨hE0, hE1, _⟩ := (isCylinderTMField_iff.mp hTM).2 (embedXY p₀)
    refine ⟨fun h0 ↦ by simp [h0], fun ⟨hre, him⟩ ↦ ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.zero_apply]; exact hE0
    · simp only [Fin.mk_one, PiLp.zero_apply]; exact hE1
    · simp only [Fin.reduceFinMk, PiLp.zero_apply]; exact Complex.ext hre him
  have hiff : IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E H)) p₀) ↔
      IsEFieldInduced E H (embedXY p₀) := by
    rw [isEFieldInduced_iff]
    exact ⟨fun hC ↦ ⟨hS0, hE_iff.mpr (by
        by_contra hne
        exact not_planarCenter_and_saddle hC (hNZ_saddle hne))⟩,
      fun ⟨_, hE0⟩ ↦ hZ_center (hE_iff.mp hE0)⟩
  have hEd : DifferentiableAt ℝ E (embedXY p₀) :=
    (hE2.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp)
  have hHd : DifferentiableAt ℝ H (embedXY p₀) :=
    (hH2.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp)
  exact ⟨hiff, fun hC hH0 ↦
    hdet (jacobian2D_slice_eq_zero_of_both_zero hEd hHd
      (isEFieldInduced_iff.mp (hiff.mp hC)).2 hH0)⟩

/-- **2D TM polarization-induced singularities are saddles**: on any open region
$U \subseteq \mathbb{R}^3$, for any $C^2$ lossless ($\mathrm{Im}\,\varepsilon = 0$, $\mu = 1$)
2D TM cylinder Maxwell field, every non-degenerate polarization-induced singularity in $U$ is a
planar saddle. -/
theorem cylinderTM_polarizationInduced_is_saddle
    {U : Set Euclid3} {k : ℝ} {ε : ℂ} {E H : Euclid3 → Vec3C} {p₀ : Euclid2}
    (hU : IsOpen U) (hp₀ : embedXY p₀ ∈ U)
    (hk : 0 < k) (hε_im : ε.im = 0)
    (hE2 : ContDiffOn ℝ 2 E U) (hH2 : ContDiffOn ℝ 2 H U)
    (hTM : IsCylinderTMField E H) (hMax : IsMonochromaticMaxwell k ε 1 E H U)
    (hPI : IsPolarizationInduced E H (embedXY p₀))
    (hdet : (jacobian2D (planarSliceField (poyntingField E H)) p₀).det ≠ 0) :
    IsPlanarSaddle (jacobian2D (planarSliceField (poyntingField E H)) p₀) := by
  obtain ⟨hV, hpV, hu, hv, hS_0, hS_1, hHu, hHv⟩ :=
    tm_potential_data_on hU hp₀ hk hε_im hE2 hH2 hTM hMax
  obtain ⟨hS0, hEne, _⟩ := isPolarizationInduced_iff.mp hPI
  have hslice0 := planarSliceField_eq_zero_of_eq_zero hS0
  apply (planar_potential_center_saddle_dichotomy hV hpV hu hv hS_0 hS_1 hHu hHv hslice0 hdet).2
  rintro ⟨hre, him⟩; apply hEne
  obtain ⟨hE0, hE1, _⟩ := (isCylinderTMField_iff.mp hTM).2 (embedXY p₀)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.zero_apply]; exact hE0
  · simp only [Fin.mk_one, PiLp.zero_apply]; exact hE1
  · simp only [Fin.reduceFinMk, PiLp.zero_apply]; exact Complex.ext hre him

/-! ### 5. Sharpness of Non-Zero Permittivity in the 2D TE Classification -/

private def linXY (a b c : ℂ) (q : Euclid3) : ℂ :=
  a * (q 0 : ℂ) + b * (q 1 : ℂ) + c

private lemma contDiff_linXY (a b c : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (linXY a b c) :=
  ((contDiff_const.mul (Complex.ofRealCLM.comp (c3 0)).contDiff).add
    (contDiff_const.mul (Complex.ofRealCLM.comp (c3 1)).contDiff)).add contDiff_const

private lemma fderiv_linXY (a b c : ℂ) (r : Euclid3) :
    fderiv ℝ (linXY a b c) r =
      a • (Complex.ofRealCLM.comp (c3 0)) + b • (Complex.ofRealCLM.comp (c3 1)) := by
  let L : Euclid3 →L[ℝ] ℂ :=
    a • (Complex.ofRealCLM.comp (c3 0)) + b • (Complex.ofRealCLM.comp (c3 1))
  have hfun : linXY a b c = fun q ↦ L q + c := by
    funext q; simp [linXY, L, c3]
  rw [hfun]
  exact (L.hasFDerivAt.add_const c).fderiv

/-- **Sharpness of $\mathrm{Re}\,\varepsilon \neq 0$ in 2D TE classification**: at the
epsilon-near-zero point $\varepsilon = 0$, for every wavenumber $k \in \mathbb{R}$ (in particular
for every $k > 0$), there exist smooth 2D TE monochromatic Maxwell fields $(\mathbf{E}_1,
\mathbf{H})$ and $(\mathbf{E}_2, \mathbf{H})$ on $\mathbb{R}^3$ whose planar Poynting slice
$(y, -x)$ has a non-degenerate planar center at the origin, while $(\mathbf{E}_1, \mathbf{H})$ is
E-field-induced (not H-field-induced) at the origin and $(\mathbf{E}_2, \mathbf{H})$ is
polarization-induced at the origin. -/
theorem cylinderTE_epsZero_counterexample (k : ℝ) :
    ∃ E₁ E₂ H : Euclid3 → Vec3C,
      ContDiffOn ℝ 2 E₁ univ ∧ ContDiffOn ℝ 2 E₂ univ ∧ ContDiffOn ℝ 2 H univ ∧
      IsCylinderTEField E₁ H ∧ IsCylinderTEField E₂ H ∧
      IsMonochromaticMaxwell k 0 1 E₁ H univ ∧ IsMonochromaticMaxwell k 0 1 E₂ H univ ∧
      IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E₁ H)) 0) ∧
      (jacobian2D (planarSliceField (poyntingField E₁ H)) 0).det ≠ 0 ∧
      IsEFieldInduced E₁ H (embedXY 0) ∧ ¬ IsHFieldInduced E₁ H (embedXY 0) ∧
      IsPlanarCenter (jacobian2D (planarSliceField (poyntingField E₂ H)) 0) ∧
      (jacobian2D (planarSliceField (poyntingField E₂ H)) 0).det ≠ 0 ∧
      IsPolarizationInduced E₂ H (embedXY 0) := by
  let E_shift (s : ℂ) : Euclid3 → Vec3C := fun r ↦
    WithLp.toLp 2 ![linXY 1 (-Complex.I * (k : ℂ) / 2) s r,
      linXY (Complex.I * (k : ℂ) / 2) 1 s r, 0]
  let H : Euclid3 → Vec3C := fun _ ↦ WithLp.toLp 2 ![0, 0, 1]
  have hE_sm (s : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (E_shift s) := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_linXY _ _ s
    · exact contDiff_linXY _ _ s
    · exact contDiff_const
  have hH_sm : ContDiff ℝ (⊤ : ℕ∞) H := contDiff_const
  have hTE (s : ℂ) : IsCylinderTEField (E_shift s) H := by
    rw [isCylinderTEField_iff]
    exact ⟨fun r ↦ ⟨by ext i; fin_cases i <;> simp [E_shift, linXY],
      by ext i; fin_cases i <;> simp [H]⟩, fun r ↦ by simp [E_shift, H]⟩
  have hMax (s : ℂ) : IsMonochromaticMaxwell k 0 1 (E_shift s) H univ := by
    refine isMonochromaticMaxwell_iff.mpr
      ⟨(hE_sm s |>.of_le (by simp)).contDiffOn, (hH_sm.of_le (by simp)).contDiffOn,
        fun r _ ↦ ?_, fun r _ ↦ ?_⟩
    · ext i; fin_cases i
      · simp [E_shift, H, fderiv_linXY, c3_single]
      · simp [E_shift, H, fderiv_linXY, c3_single]
      · simp [E_shift, H, fderiv_linXY, c3_single]; ring
    · ext i; fin_cases i <;> simp [H, partialDerivComplex_apply]
  have hslice_im (b : ℝ) : planarSliceField (poyntingField (E_shift (Complex.I * b)) H) =
      fun p : Euclid2 ↦ WithLp.toLp 2 ![p 1, -p 0] := by
    funext p; ext i; fin_cases i <;> simp [E_shift, H, linXY]
  have hJ (b : ℝ) (n m : Fin 2) :
      jacobian2D (planarSliceField (poyntingField (E_shift (Complex.I * b)) H)) 0 n m =
        (![![(0 : ℝ), 1], ![-1, 0]] : Fin 2 → Fin 2 → ℝ) n m := by
    rw [jacobian2D_apply, hslice_im b]
    fin_cases n <;> fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      change partialDeriv2D 0 (c2 1) 0 = 0
      rw [partialDeriv2D_apply, (c2 1).fderiv]; simp [c2]
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      change partialDeriv2D 1 (c2 1) 0 = 1
      rw [partialDeriv2D_apply, (c2 1).fderiv]; simp [c2]
    · simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero]
      change partialDeriv2D 0 (⇑(-c2 0)) 0 = -1
      rw [partialDeriv2D_apply, (-c2 0).fderiv]; simp [c2]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      change partialDeriv2D 1 (⇑(-c2 0)) 0 = 0
      rw [partialDeriv2D_apply, (-c2 0).fderiv]; simp [c2]
  have hcenter (b : ℝ) :
      IsPlanarCenter
        (jacobian2D (planarSliceField (poyntingField (E_shift (Complex.I * b)) H)) 0) ∧
      (jacobian2D (planarSliceField (poyntingField (E_shift (Complex.I * b)) H)) 0).det ≠ 0 := by
    rw [isPlanarCenter_iff, planarDiscriminant_apply, Matrix.det_fin_two]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    rw [hJ b 0 0, hJ b 0 1, hJ b 1 0, hJ b 1 1]
    norm_num
  have hemb0 : embedXY 0 = 0 := by ext i; fin_cases i <;> simp
  have hE1_0 : E_shift (Complex.I * (0 : ℝ)) 0 = 0 := by
    ext i; fin_cases i <;> simp [E_shift, linXY]
  have hH_ne : H 0 ≠ 0 := by
    intro hz; have h2 := congrArg (fun v : Vec3C ↦ v 2) hz; simp [H] at h2
  have hE2_ne : E_shift (Complex.I * (1 : ℝ)) 0 ≠ 0 := by
    intro hz; have h0 := congrArg (fun v : Vec3C ↦ v 0) hz
    simp [E_shift, linXY, Complex.I_ne_zero] at h0
  have hS1_0 : poyntingField (E_shift (Complex.I * (0 : ℝ))) H 0 = 0 := by
    ext i; fin_cases i <;> simp [E_shift, H, linXY]
  have hS2_0 : poyntingField (E_shift (Complex.I * (1 : ℝ))) H 0 = 0 := by
    ext i; fin_cases i <;> simp [E_shift, H, linXY]
  refine ⟨E_shift (Complex.I * (0 : ℝ)), E_shift (Complex.I * (1 : ℝ)), H,
    (hE_sm _ |>.of_le (by simp)).contDiffOn, (hE_sm _ |>.of_le (by simp)).contDiffOn,
    (hH_sm.of_le (by simp)).contDiffOn, hTE _, hTE _, hMax _, hMax _,
    (hcenter 0).1, (hcenter 0).2, ?_, ?_, (hcenter 1).1, (hcenter 1).2, ?_⟩
  · rw [hemb0, isEFieldInduced_iff]
    exact ⟨hS1_0, hE1_0⟩
  · rw [hemb0, isHFieldInduced_iff]
    rintro ⟨_, hH0⟩
    exact hH_ne hH0
  · rw [hemb0, isPolarizationInduced_iff]
    exact ⟨hS2_0, hE2_ne, hH_ne⟩

end Papers.arxiv_2205_03482
