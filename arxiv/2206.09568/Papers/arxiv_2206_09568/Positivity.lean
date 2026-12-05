module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Anh Dao, Murtazo Nazarov, "Monolithic
   parabolic regularization of the MHD equations and entropy principles", arXiv:2206.09568,
   https://arxiv.org/abs/2206.09568, DOI: https://doi.org/10.1016/j.cma.2022.115269. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.LiaoSemicontinuity
public import Papers.arxiv_2206_09568.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.NonDivergence
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Positivity of Density for Monolithic Parabolic Regularization of MHD (`arXiv:2206.09568`)

This module formalizes the density-positivity analysis for the monolithic parabolic regularization
of the MHD equations from Tuan Anh Dao and Murtazo Nazarov (*Monolithic parabolic regularization
of the MHD equations and entropy principles*, `arXiv:2206.09568`, `manuscript.tex`), establishing
both a counterexample to the unguarded statement of `\label{theorem:positivity_density}` and the
repaired theorem under an explicit initial nonnegativity assumption.

## Main declarations

- **Counterexample to the unguarded statement**:
  `positivityCounterexampleDensity`, `positivityCounterexampleDensity_def`,
  `positivityCounterexample_isMassConserving`,
  `positivityCounterexample_hyp_i`, `positivityCounterexample_hyp_ii`,
  `positivityCounterexample_hyp_iii`, `positivityCounterexample_neg_essInf`.
- **Repaired positivity of density**:
  `nonneg_density_of_nonneg_initial`, `positivity_density_of_nonneg_initial`,
  `essInfOnReal_pos_of_nonneg_initial`, `positivity_density_global`.
- **Concrete non-vacuity witness**:
  `positivityWitnessDensity`, `positivityWitnessDensity_def`,
  `positivityWitnessVelocity`, `positivityWitnessVelocity_def`,
  `positivityWitness_satisfies_pde`, `positivityWitness_essInf_pos`.

## Source correspondence

- Section 3.1: `positivityCounterexampleDensity` and
  `positivityCounterexample_*` refute the unguarded statement lacking initial nonnegativity;
  `nonneg_density_of_nonneg_initial`, `positivity_density_of_nonneg_initial`,
  `essInfOnReal_pos_of_nonneg_initial`, and `positivity_density_global` formalize the repaired
  result with `ρ(·, 0) ≥ 0` and classical regularity on `[0, \widehat t\,] × \mathbb{R}^d`.

## Formalization Notes

- In `\label{theorem:positivity_density}` (`manuscript.tex`, lines 237–248), the initial
  nonnegativity assumption `\rho(\mathbf{x}, 0) \ge 0` is omitted, without which a classical
  solution of `\partial_t \rho = \Delta \rho` with `u = 0` (`positivityCounterexampleDensity`)
  satisfies assumptions (i)–(iii) yet has `\mathrm{ess\,inf} \, \rho(\cdot, 1/4) < 0`.
- In assumption (iii) of `\label{theorem:positivity_density}` (`manuscript.tex`, line 242),
  `(\nabla \cdot u(\mathbf{x}, \widehat t\,))^+` appears in place of
  `(\nabla \cdot u(\mathbf{x}, t))^+`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09568

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology

/-! ### Private calculus and measure-transport helpers -/

private lemma vec1_norm_eq_abs (x : Vec 1) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma norm_basisVec {d : ℕ} (i : Fin d) : ‖basisVec i‖ = 1 := by
  have hsq : ‖basisVec i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [basisVec_apply]
  have hnonneg : 0 ≤ ‖basisVec i‖ := norm_nonneg _
  nlinarith

private lemma integrable_comp_coord0 {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : Integrable g volume) : Integrable (fun x : Vec 1 ↦ g (x 0)) volume := by
  let p0 : Vec 1 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hmp : MeasurePreserving p0 volume volume :=
    TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)
  have hemb : MeasurableEmbedding p0 :=
    TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)
  exact (hmp.integrable_comp_emb hemb).mpr hg

private lemma tendsto_one_add_four_mul_atTop :
    Tendsto (fun t : ℝ ↦ 1 + 4 * t) atTop atTop :=
  tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop (by norm_num) tendsto_id)

private lemma tendsto_one_add_four_mul_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ (1 + 4 * t) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_one_add_four_mul_atTop

private lemma tendsto_exp_neg_sq_div_one_add_four_mul (y : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-y ^ 2 / (1 + 4 * t))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ ↦ (1 + 4 * t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_one_add_four_mul_atTop
  have harg : Tendsto (fun t : ℝ ↦ -y ^ 2 / (1 + 4 * t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul (-y ^ 2)
  have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (-y ^ 2 / (1 + 4 * t))) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp harg
  simpa only [Real.exp_zero] using hcomp

private lemma hasDerivAt_one_add_four_mul_rpow (p : ℝ) {t : ℝ} (ht : 0 < 1 + 4 * t) :
    HasDerivAt (fun s : ℝ ↦ (1 + 4 * s) ^ p) (4 * p * (1 + 4 * t) ^ (p - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 4 * s) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul 4).const_add 1
  have hrpow := (Real.hasDerivAt_rpow_const (x := 1 + 4 * t) (p := p) (Or.inl ht.ne')).comp t hlin
  exact hrpow.congr_deriv (by ring)

private lemma hasDerivAt_one_add_four_mul_inv {t : ℝ} (ht : 0 < 1 + 4 * t) :
    HasDerivAt (fun s : ℝ ↦ (1 + 4 * s)⁻¹) (-4 * (1 + 4 * t)⁻¹ ^ 2) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 4 * s) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul 4).const_add 1
  refine (hlin.inv ht.ne').congr_deriv ?_
  field_simp [ht.ne']

private lemma hasDerivAt_exp_neg_sq_mul (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-(z - b) ^ 2 * a))
      (-2 * (x - b) * a * Real.exp (-(x - b) ^ 2 * a)) x := by
  have hl : HasDerivAt (fun z : ℝ ↦ z - b) 1 x :=
    ((hasDerivAt_id x).sub_const b).congr_deriv (by simp)
  have hsq : HasDerivAt (fun z : ℝ ↦ (z - b) ^ 2) (2 * (x - b)) x :=
    (hl.pow 2).congr_deriv (by ring)
  have harg : HasDerivAt (fun z : ℝ ↦ -(z - b) ^ 2 * a) (-2 * (x - b) * a) x := by
    have h : HasDerivAt (fun z : ℝ ↦ -a * (z - b) ^ 2) (-2 * (x - b) * a) x :=
      (hsq.const_mul (-a)).congr_deriv (by ring)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
  exact harg.exp.congr_deriv (by ring)

private lemma hasFDerivAt_coord0 (x : Vec 1) :
    HasFDerivAt (fun y : Vec 1 ↦ y 0) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt

private lemma spaceGrad_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {x : Vec 1}
    (hf : HasDerivAt f f' (x 0)) :
    spaceGrad (fun y : Vec 1 ↦ f (y 0)) x = f' • basisVec 0 := by
  let P : Vec 1 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hF : HasFDerivAt (fun y : Vec 1 ↦ f (y 0)) (f' • P) x :=
    hf.comp_hasFDerivAt x (hasFDerivAt_coord0 x)
  ext i; fin_cases i; rw [spaceGrad_apply, hF.fderiv]; simp [P, basisVec_apply]

private lemma laplacian_comp_coord0 {f f' : ℝ → ℝ} {f'' : ℝ} {x : Vec 1}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' (x 0)) :
    Δ (fun y : Vec 1 ↦ f (y 0)) x = f'' := by
  let P : Vec 1 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hD : fderiv ℝ (fun y : Vec 1 ↦ f (y 0)) = fun y ↦ f' (y 0) • P := funext fun y ↦
    ((hf (y 0)).comp_hasFDerivAt y (hasFDerivAt_coord0 y) :
      HasFDerivAt (fun z : Vec 1 ↦ f (z 0)) (f' (y 0) • P) y).fderiv
  have hf'_comp : HasFDerivAt (fun y : Vec 1 ↦ f' (y 0)) (f'' • P) x :=
    hf'.comp_hasFDerivAt x (hasFDerivAt_coord0 x)
  have hD2 : HasFDerivAt (fun y : Vec 1 ↦ f' (y 0) • P) ((f'' • P).smulRight P) x :=
    hf'_comp.smul_const P
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y : Vec 1 ↦ f (y 0))) x := by
    rw [hD]; exact hD2.differentiableAt
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ) hdiff,
    Fin.sum_univ_one]
  have hbasis : EuclideanSpace.basisFun (Fin 1) ℝ 0 = basisVec 0 := by
    ext i; fin_cases i; simp [basisVec_apply]
  have heval : (fun y : Vec 1 ↦ fderiv ℝ (fun z : Vec 1 ↦ f (z 0)) y (basisVec 0)) =
      fun y ↦ f' (y 0) := funext fun y ↦ by rw [hD]; simp [P, basisVec_apply]
  rw [hbasis, heval, hf'_comp.fderiv]; simp [P, basisVec_apply]

private lemma integrableOn_one_add_four_mul_rpow_neg_five_halves :
    IntegrableOn (fun t : ℝ ↦ (1 + 4 * t) ^ (-(5 / 2 : ℝ))) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ -(1 / 6 : ℝ) * (1 + 4 * t) ^ (-(3 / 2 : ℝ))
  have hgderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g ((1 + 4 * t) ^ (-(5 / 2 : ℝ))) t := fun t ht ↦ by
    have hd := (hasDerivAt_one_add_four_mul_rpow (-(3 / 2 : ℝ))
      (by linarith [Set.mem_Ici.mp ht])).const_mul (-(1 / 6 : ℝ))
    refine hd.congr_deriv ?_; ring_nf
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + 4 * t) ^ (-(5 / 2 : ℝ)) := fun t ht ↦
    Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_one_add_four_mul_rpow_neg (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
      (-(1 / 6 : ℝ))
  exact integrableOn_Ioi_deriv_of_nonneg' hgderiv hnonneg hlim

/-! ### Part A: Counterexample to the unguarded density positivity statement -/

/-- Counterexample density profile in 1D:
`ρ(t, x) = 1 + 50 (1 + 4 t)^(-3/2) (4 x₀² / (1 + 4 t) - 2) exp(-x₀² / (1 + 4 t))`,
a classical solution to `∂_t ρ = Δ ρ` on `(0, ∞) × ℝ` with zero velocity `u = 0` that satisfies
all stated assumptions of the unguarded positivity theorem while taking negative values at `t = 1/4`
since initial nonnegativity `ρ(·, 0) ≥ 0` is omitted. -/
def positivityCounterexampleDensity (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + 50 * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / (1 + 4 * t) - 2) *
    Real.exp (-(x 0) ^ 2 / (1 + 4 * t))

/-- Definitional unfolding of `positivityCounterexampleDensity`. -/
theorem positivityCounterexampleDensity_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    positivityCounterexampleDensity t x =
      1 + 50 * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / (1 + 4 * t) - 2) *
        Real.exp (-(x 0) ^ 2 / (1 + 4 * t)) := rfl

private def ceTimeDeriv1D (t y : ℝ) : ℝ :=
  (1 + 4 * t) ^ (-(5 / 2 : ℝ)) *
    (12 - 48 * y ^ 2 * (1 + 4 * t)⁻¹ + 16 * y ^ 4 * (1 + 4 * t)⁻¹ ^ 2) *
    Real.exp (-y ^ 2 / (1 + 4 * t))

private def ceSpaceDeriv1D (t y : ℝ) : ℝ :=
  (1 + 4 * t) ^ (-(5 / 2 : ℝ)) * (12 * y - 8 * y ^ 3 * (1 + 4 * t)⁻¹) *
    Real.exp (-y ^ 2 / (1 + 4 * t))

private def ceSpaceAntiderivT1D (t y : ℝ) : ℝ :=
  -100 * y * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-y ^ 2 / (1 + 4 * t))

private lemma rpow_neg_five_halves_eq {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (-(5 / 2 : ℝ)) = τ ^ (-(3 / 2 : ℝ)) * τ⁻¹ := by
  rw [← Real.rpow_neg_one τ, ← Real.rpow_add hτ]
  norm_num

private lemma hasDerivAt_ceH_t (y : ℝ) {t : ℝ} (ht : 0 < 1 + 4 * t) :
    HasDerivAt (fun s ↦ (1 + 4 * s) ^ (-(3 / 2 : ℝ)) * (4 * y ^ 2 / (1 + 4 * s) - 2) *
      Real.exp (-y ^ 2 / (1 + 4 * s))) (ceTimeDeriv1D t y) t := by
  have hs : HasDerivAt (fun s ↦ (1 + 4 * s) ^ (-(3 / 2 : ℝ)))
      (-6 * (1 + 4 * t) ^ (-(5 / 2 : ℝ))) t := by
    refine (hasDerivAt_one_add_four_mul_rpow (-(3 / 2 : ℝ)) ht).congr_deriv ?_; ring_nf
  have hq := hasDerivAt_one_add_four_mul_inv ht
  have hpoly : HasDerivAt (fun s ↦ 4 * y ^ 2 * (1 + 4 * s)⁻¹ - 2)
      (-16 * y ^ 2 * (1 + 4 * t)⁻¹ ^ 2) t :=
    ((hq.const_mul (4 * y ^ 2)).sub_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-y ^ 2 * (1 + 4 * s)⁻¹))
      (4 * y ^ 2 * (1 + 4 * t)⁻¹ ^ 2 * Real.exp (-y ^ 2 * (1 + 4 * t)⁻¹)) t :=
    ((hq.const_mul (-y ^ 2)).exp).congr_deriv (by ring)
  refine (((hs.mul hpoly).mul hexp).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])).congr_deriv ?_
  simp only [ceTimeDeriv1D, Pi.mul_apply]
  rw [rpow_neg_five_halves_eq ht]; simp only [div_eq_mul_inv]; ring

private lemma hasDerivAt_ceH_y {t : ℝ} (ht : 0 < 1 + 4 * t) (y : ℝ) :
    HasDerivAt (fun z ↦ 1 + 50 * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) *
      (4 * z ^ 2 / (1 + 4 * t) - 2) * Real.exp (-z ^ 2 / (1 + 4 * t)))
      (50 * ceSpaceDeriv1D t y) y := by
  have hpoly : HasDerivAt (fun z ↦ 4 * z ^ 2 * (1 + 4 * t)⁻¹ - 2) (8 * y * (1 + 4 * t)⁻¹) y :=
    ((((hasDerivAt_pow 2 y).const_mul 4).mul_const (1 + 4 * t)⁻¹).sub_const 2).congr_deriv (by ring)
  have hexp : HasDerivAt (fun z ↦ Real.exp (-z ^ 2 * (1 + 4 * t)⁻¹))
      (-2 * y * (1 + 4 * t)⁻¹ * Real.exp (-y ^ 2 * (1 + 4 * t)⁻¹)) y := by
    simpa only [sub_zero] using hasDerivAt_exp_neg_sq_mul (1 + 4 * t)⁻¹ 0 y
  refine ((((hpoly.const_mul (50 * (1 + 4 * t) ^ (-(3 / 2 : ℝ)))).mul hexp).const_add 1
    ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [Pi.mul_apply, div_eq_mul_inv])).congr_deriv ?_
  simp only [ceSpaceDeriv1D]; rw [rpow_neg_five_halves_eq ht]; simp only [div_eq_mul_inv]; ring

private lemma hasDerivAt_ceSpaceDeriv1D_y {t : ℝ} (y : ℝ) :
    HasDerivAt (fun z ↦ 50 * ceSpaceDeriv1D t z) (50 * ceTimeDeriv1D t y) y := by
  have hpoly : HasDerivAt (fun z ↦ 12 * z - 8 * z ^ 3 * (1 + 4 * t)⁻¹)
      (12 - 24 * y ^ 2 * (1 + 4 * t)⁻¹) y :=
    (((hasDerivAt_id y).const_mul 12).congr_deriv (by ring)).sub
      ((((hasDerivAt_pow 3 y).const_mul 8).mul_const (1 + 4 * t)⁻¹).congr_deriv (by ring))
  have hexp : HasDerivAt (fun z ↦ Real.exp (-z ^ 2 * (1 + 4 * t)⁻¹))
      (-2 * y * (1 + 4 * t)⁻¹ * Real.exp (-y ^ 2 * (1 + 4 * t)⁻¹)) y := by
    simpa only [sub_zero] using hasDerivAt_exp_neg_sq_mul (1 + 4 * t)⁻¹ 0 y
  refine (((hpoly.const_mul (50 * (1 + 4 * t) ^ (-(5 / 2 : ℝ)))).mul hexp
    ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp only [ceSpaceDeriv1D, Pi.mul_apply, div_eq_mul_inv]; ring)).congr_deriv ?_
  simp only [ceTimeDeriv1D, div_eq_mul_inv]; ring

private lemma hasDerivAt_ceSpaceAntiderivT1D (y : ℝ) {t : ℝ} (ht : 0 < 1 + 4 * t) :
    HasDerivAt (fun s ↦ ceSpaceAntiderivT1D s y) (50 * ceSpaceDeriv1D t y) t := by
  have hs : HasDerivAt (fun s ↦ (1 + 4 * s) ^ (-(3 / 2 : ℝ)))
      (-6 * (1 + 4 * t) ^ (-(5 / 2 : ℝ))) t := by
    refine (hasDerivAt_one_add_four_mul_rpow (-(3 / 2 : ℝ)) ht).congr_deriv ?_; ring_nf
  have hexp : HasDerivAt (fun s ↦ Real.exp (-y ^ 2 * (1 + 4 * s)⁻¹))
      (4 * y ^ 2 * (1 + 4 * t)⁻¹ ^ 2 * Real.exp (-y ^ 2 * (1 + 4 * t)⁻¹)) t :=
    (((hasDerivAt_one_add_four_mul_inv ht).const_mul (-y ^ 2)).exp).congr_deriv (by ring)
  refine (((hs.const_mul (-100 * y)).mul hexp).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by
      simp only [ceSpaceAntiderivT1D, Pi.mul_apply, div_eq_mul_inv])).congr_deriv ?_
  simp only [ceSpaceDeriv1D]; rw [rpow_neg_five_halves_eq ht]; simp only [div_eq_mul_inv]; ring

private lemma ce_dt_eq (x : Vec 1) {t : ℝ} (ht : 0 < 1 + 4 * t) :
    deriv (fun s ↦ positivityCounterexampleDensity s x) t = 50 * ceTimeDeriv1D t (x 0) := by
  have hfun : (fun s ↦ positivityCounterexampleDensity s x) = fun s ↦ 1 + 50 *
      ((1 + 4 * s) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / (1 + 4 * s) - 2) *
        Real.exp (-(x 0) ^ 2 / (1 + 4 * s))) := by
    funext s; simp [positivityCounterexampleDensity_def, mul_assoc]
  rw [hfun]
  exact (((hasDerivAt_ceH_t (x 0) ht).const_mul 50).const_add 1).deriv

private lemma ce_grad_eq (x : Vec 1) {t : ℝ} (ht : 0 < 1 + 4 * t) :
    spaceGrad (positivityCounterexampleDensity t) x =
      (50 * ceSpaceDeriv1D t (x 0)) • basisVec 0 := by
  let f : ℝ → ℝ := fun z ↦ 1 + 50 * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) *
    (4 * z ^ 2 / (1 + 4 * t) - 2) * Real.exp (-z ^ 2 / (1 + 4 * t))
  have hfun : positivityCounterexampleDensity t = fun y : Vec 1 ↦ f (y 0) := by
    funext y; exact positivityCounterexampleDensity_def t y
  rw [hfun]
  exact spaceGrad_comp_coord0 (hasDerivAt_ceH_y ht (x 0))

/-- The counterexample density `positivityCounterexampleDensity` solves the scalar mass
conservation equation `∂_t ρ + ∇ ⋅ (0) = 1 * Δ ρ` pointwise everywhere on `(0, ∞) × ℝ`. -/
theorem positivityCounterexample_isMassConserving :
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)), (t, x) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      deriv (fun s ↦ positivityCounterexampleDensity s x) t +
        spaceDiv (fun _ ↦ (0 : Vec 1)) x =
        1 * Δ (positivityCounterexampleDensity t) x := by
  intro t x ⟨ht, _⟩
  have hτ : 0 < 1 + 4 * t := by linarith [Set.mem_Ioi.mp ht]
  let f : ℝ → ℝ := fun z ↦ 1 + 50 * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) *
    (4 * z ^ 2 / (1 + 4 * t) - 2) * Real.exp (-z ^ 2 / (1 + 4 * t))
  have hLap : Δ (positivityCounterexampleDensity t) x = 50 * ceTimeDeriv1D t (x 0) := by
    have hfun : positivityCounterexampleDensity t = fun y : Vec 1 ↦ f (y 0) := by
      funext y; exact positivityCounterexampleDensity_def t y
    rw [hfun]
    exact laplacian_comp_coord0 (f := f) (f' := fun z ↦ 50 * ceSpaceDeriv1D t z)
      (hasDerivAt_ceH_y hτ) (hasDerivAt_ceSpaceDeriv1D_y (t := t) (x 0))
  rw [ce_dt_eq x hτ, hLap, spaceDiv_const, add_zero, one_mul]

/-- The counterexample velocity `u = 0` and its divergence `∇ ⋅ u = 0` are integrable on
`(0, ∞) × ℝ` under the product measure `(volume.restrict (Ioi 0)).prod volume`. -/
theorem positivityCounterexample_hyp_i :
    Integrable (Function.uncurry fun (_ : ℝ) (_ : Vec 1) ↦ (0 : Vec 1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
    Integrable (Function.uncurry fun (_ : ℝ) (x : Vec 1) ↦ spaceDiv (fun _ ↦ (0 : Vec 1)) x)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  have hzero : (Function.uncurry fun (_ : ℝ) (x : Vec 1) ↦ spaceDiv (fun _ ↦ (0 : Vec 1)) x) =
      fun _ ↦ (0 : ℝ) := by
    funext p; simp [Function.uncurry_def, spaceDiv_const]
  rw [hzero]
  exact integrable_zero _ _ _

private lemma ce_dt_integrableOn (x : Vec 1) :
    IntegrableOn (fun t ↦ deriv (fun s ↦ positivityCounterexampleDensity s x) t)
      (Set.Ioi (0 : ℝ)) := by
  let C : ℝ := 50 * (12 + 48 * (x 0) ^ 2 + 16 * (x 0) ^ 4)
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (1 + 4 * t) ^ (-(5 / 2 : ℝ))) (Set.Ioi 0) :=
    integrableOn_one_add_four_mul_rpow_neg_five_halves.const_mul C
  refine hdom.mono' ?_ ?_
  · have hmeas : Measurable (fun t : ℝ ↦ 50 * ceTimeDeriv1D t (x 0)) := by
      unfold ceTimeDeriv1D; fun_prop
    refine hmeas.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ce_dt_eq x (by linarith [Set.mem_Ioi.mp ht])).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hτ : 1 ≤ 1 + 4 * t := by linarith [Set.mem_Ioi.mp ht]
    have hτ0 : 0 < 1 + 4 * t := by positivity
    have hinv : 0 < (1 + 4 * t)⁻¹ ∧ (1 + 4 * t)⁻¹ ≤ 1 :=
      ⟨inv_pos.mpr hτ0, inv_le_one_of_one_le₀ hτ⟩
    have hexp : Real.exp (-(x 0) ^ 2 / (1 + 4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        hτ0.le)
    rw [ce_dt_eq x hτ0, Real.norm_eq_abs, ceTimeDeriv1D, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 50), abs_of_nonneg (Real.rpow_nonneg hτ0.le _),
      abs_of_pos (Real.exp_pos _)]
    have hpoly : |12 - 48 * (x 0) ^ 2 * (1 + 4 * t)⁻¹ +
        16 * (x 0) ^ 4 * (1 + 4 * t)⁻¹ ^ 2| ≤ 12 + 48 * (x 0) ^ 2 + 16 * (x 0) ^ 4 := by
      have hsq : (1 + 4 * t)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hinv.1.le hinv.2
      refine (abs_add_le _ _).trans ?_
      have h1 : |12 - 48 * (x 0) ^ 2 * (1 + 4 * t)⁻¹| ≤ 12 + 48 * (x 0) ^ 2 := by
        refine (abs_sub _ _).trans (by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 12),
            abs_of_nonneg (by positivity : 0 ≤ 48 * (x 0) ^ 2 * (1 + 4 * t)⁻¹)]
          nlinarith [sq_nonneg (x 0), hinv.2])
      have h2 : |16 * (x 0) ^ 4 * (1 + 4 * t)⁻¹ ^ 2| ≤ 16 * (x 0) ^ 4 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (x 0) ^ 4 by positivity]
      linarith
    calc 50 * ((1 + 4 * t) ^ (-(5 / 2 : ℝ)) *
            |12 - 48 * (x 0) ^ 2 * (1 + 4 * t)⁻¹ + 16 * (x 0) ^ 4 * (1 + 4 * t)⁻¹ ^ 2| *
            Real.exp (-(x 0) ^ 2 / (1 + 4 * t)))
        ≤ 50 * ((1 + 4 * t) ^ (-(5 / 2 : ℝ)) * (12 + 48 * (x 0) ^ 2 + 16 * (x 0) ^ 4) * 1) := by
          gcongr
      _ = C * (1 + 4 * t) ^ (-(5 / 2 : ℝ)) := by simp only [C]; ring

private lemma ce_dt_integral (x : Vec 1) :
    ∫ t in Set.Ioi (0 : ℝ), deriv (fun s ↦ positivityCounterexampleDensity s x) t =
      -50 * (4 * (x 0) ^ 2 - 2) * Real.exp (-(x 0) ^ 2) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ positivityCounterexampleDensity s x)
        (deriv (fun s ↦ positivityCounterexampleDensity s x) t) t := fun t ht ↦ by
    have hτ : 0 < 1 + 4 * t := by linarith [Set.mem_Ici.mp ht]
    have hfun : (fun s ↦ positivityCounterexampleDensity s x) = fun s ↦ 1 + 50 *
        ((1 + 4 * s) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / (1 + 4 * s) - 2) *
          Real.exp (-(x 0) ^ 2 / (1 + 4 * s))) := by
      funext s; simp [positivityCounterexampleDensity_def, mul_assoc]
    have hd := ((hasDerivAt_ceH_t (x 0) hτ).const_mul 50).const_add 1
    rw [← hfun] at hd
    simpa [hd.deriv] using hd
  have hlim : Tendsto (fun t ↦ positivityCounterexampleDensity t x) atTop (𝓝 1) := by
    have hrpow := tendsto_one_add_four_mul_rpow_neg (by norm_num : (0 : ℝ) < 3 / 2)
    have hinv : Tendsto (fun t : ℝ ↦ (1 + 4 * t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_one_add_four_mul_atTop
    have hpoly : Tendsto (fun t : ℝ ↦ 4 * (x 0) ^ 2 / (1 + 4 * t) - 2) atTop (𝓝 (-2)) := by
      simpa [div_eq_mul_inv] using (hinv.const_mul (4 * (x 0) ^ 2)).sub_const 2
    have hprod := ((hrpow.const_mul 50).mul hpoly).mul
      (tendsto_exp_neg_sq_div_one_add_four_mul (x 0))
    simpa [positivityCounterexampleDensity_def, mul_assoc] using tendsto_const_nhds.add hprod
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (ce_dt_integrableOn x) hlim]
  simp [positivityCounterexampleDensity_def]

private lemma ce_grad_integrableOn (x : Vec 1) :
    IntegrableOn (fun t ↦ spaceGrad (positivityCounterexampleDensity t) x) (Set.Ioi (0 : ℝ)) := by
  let C : ℝ := 50 * (12 * |x 0| + 8 * |x 0| ^ 3)
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (1 + 4 * t) ^ (-(5 / 2 : ℝ))) (Set.Ioi 0) :=
    integrableOn_one_add_four_mul_rpow_neg_five_halves.const_mul C
  refine hdom.mono' ?_ ?_
  · have hmeas : Measurable (fun t : ℝ ↦ (50 * ceSpaceDeriv1D t (x 0)) • (basisVec 0 : Vec 1)) := by
      unfold ceSpaceDeriv1D; fun_prop
    refine hmeas.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ce_grad_eq x (by linarith [Set.mem_Ioi.mp ht])).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hτ : 1 ≤ 1 + 4 * t := by linarith [Set.mem_Ioi.mp ht]
    have hτ0 : 0 < 1 + 4 * t := by positivity
    have hinv : 0 < (1 + 4 * t)⁻¹ ∧ (1 + 4 * t)⁻¹ ≤ 1 :=
      ⟨inv_pos.mpr hτ0, inv_le_one_of_one_le₀ hτ⟩
    have hexp : Real.exp (-(x 0) ^ 2 / (1 + 4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        hτ0.le)
    rw [ce_grad_eq x hτ0, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, ceSpaceDeriv1D,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 50),
      abs_of_nonneg (Real.rpow_nonneg hτ0.le _), abs_of_pos (Real.exp_pos _)]
    have hpoly : |12 * x 0 - 8 * x 0 ^ 3 * (1 + 4 * t)⁻¹| ≤ 12 * |x 0| + 8 * |x 0| ^ 3 :=
      (abs_sub _ _).trans (by
        simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12),
          abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hinv.1]
        nlinarith [abs_nonneg (x 0), pow_nonneg (abs_nonneg (x 0)) 3, hinv.2])
    calc 50 * ((1 + 4 * t) ^ (-(5 / 2 : ℝ)) * |12 * x 0 - 8 * x 0 ^ 3 * (1 + 4 * t)⁻¹| *
            Real.exp (-(x 0) ^ 2 / (1 + 4 * t)))
        ≤ 50 * ((1 + 4 * t) ^ (-(5 / 2 : ℝ)) * (12 * |x 0| + 8 * |x 0| ^ 3) * 1) := by gcongr
      _ = C * (1 + 4 * t) ^ (-(5 / 2 : ℝ)) := by simp only [C]; ring

private lemma ce_grad_integral (x : Vec 1) :
    ∫ t in Set.Ioi (0 : ℝ), spaceGrad (positivityCounterexampleDensity t) x =
      (100 * (x 0) * Real.exp (-(x 0) ^ 2)) • basisVec 0 := by
  have hcongr : EqOn (fun t ↦ spaceGrad (positivityCounterexampleDensity t) x)
      (fun t ↦ (50 * ceSpaceDeriv1D t (x 0)) • (basisVec 0 : Vec 1)) (Set.Ioi 0) :=
    fun t ht ↦ ce_grad_eq x (by linarith [Set.mem_Ioi.mp ht])
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_smul_const]
  have hscalar_int : IntegrableOn (fun t ↦ 50 * ceSpaceDeriv1D t (x 0)) (Set.Ioi 0) := by
    have hnorm : IntegrableOn (fun t ↦ ‖spaceGrad (positivityCounterexampleDensity t) x‖)
        (Set.Ioi 0) := (ce_grad_integrableOn x).norm
    have hcongr' : EqOn (fun t ↦ ‖spaceGrad (positivityCounterexampleDensity t) x‖)
        (fun t ↦ ‖50 * ceSpaceDeriv1D t (x 0)‖) (Set.Ioi 0) := fun t ht ↦ by
      dsimp only
      rw [ce_grad_eq x (by linarith [Set.mem_Ioi.mp ht]), norm_smul, norm_basisVec, mul_one]
    have hm : Measurable (fun t ↦ 50 * ceSpaceDeriv1D t (x 0)) := by unfold ceSpaceDeriv1D; fun_prop
    exact (integrable_norm_iff hm.aestronglyMeasurable).mp
      (hnorm.congr_fun hcongr' measurableSet_Ioi)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ceSpaceAntiderivT1D s (x 0)) (50 * ceSpaceDeriv1D t (x 0)) t :=
    fun t ht ↦ hasDerivAt_ceSpaceAntiderivT1D (x 0) (by linarith [Set.mem_Ici.mp ht])
  have hlim : Tendsto (fun t ↦ ceSpaceAntiderivT1D t (x 0)) atTop (𝓝 0) := by
    have hrpow := tendsto_one_add_four_mul_rpow_neg (by norm_num : (0 : ℝ) < 3 / 2)
    simpa [ceSpaceAntiderivT1D] using
      (hrpow.const_mul (-100 * (x 0))).mul (tendsto_exp_neg_sq_div_one_add_four_mul (x 0))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hscalar_int hlim]
  simp [ceSpaceAntiderivT1D]

/-- The time-integrated residual `∫₀^∞ ∂_t ρ dt` and diffusive flux `∫₀^∞ ∇ρ dt` of
`positivityCounterexampleDensity` converge for every `x` and lie in `L^1(ℝ)`. -/
theorem positivityCounterexample_hyp_ii :
    (∀ x : Vec 1,
      IntegrableOn (fun t ↦ deriv (fun s ↦ positivityCounterexampleDensity s x) t)
        (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), deriv (fun s ↦ positivityCounterexampleDensity s x) t =
        -50 * (4 * (x 0) ^ 2 - 2) * Real.exp (-(x 0) ^ 2)) ∧
    Integrable (fun x : Vec 1 ↦ ∫ t in Set.Ioi (0 : ℝ),
      deriv (fun s ↦ positivityCounterexampleDensity s x) t) ∧
    (∀ x : Vec 1,
      IntegrableOn (fun t ↦ spaceGrad (positivityCounterexampleDensity t) x) (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), spaceGrad (positivityCounterexampleDensity t) x =
        (100 * (x 0) * Real.exp (-(x 0) ^ 2)) • basisVec 0) ∧
    Integrable (fun x : Vec 1 ↦ ∫ t in Set.Ioi (0 : ℝ),
      spaceGrad (positivityCounterexampleDensity t) x) := by
  have hint_L1_dt : Integrable (fun x : Vec 1 ↦ ∫ t in Set.Ioi (0 : ℝ),
      deriv (fun s ↦ positivityCounterexampleDensity s x) t) := by
    simp_rw [ce_dt_integral]
    have h2 : Integrable (fun y : ℝ ↦ -200 * (y ^ 2 * Real.exp (-y ^ 2))) := by
      have hg := integrable_rpow_mul_exp_neg_mul_sq one_pos (by norm_num : (-1 : ℝ) < 2)
      have hg' : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-y ^ 2)) := by
        refine hg.congr (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.rpow_two, neg_one_mul]
      exact hg'.const_mul (-200)
    have h0 : Integrable (fun y : ℝ ↦ 100 * Real.exp (-y ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq one_pos).const_mul 100
    have hR : Integrable (fun y : ℝ ↦ -50 * (4 * y ^ 2 - 2) * Real.exp (-y ^ 2)) := by
      refine (h2.add h0).congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.add_apply]; ring
    exact integrable_comp_coord0 hR
  have hint_L1_grad : Integrable (fun x : Vec 1 ↦ ∫ t in Set.Ioi (0 : ℝ),
      spaceGrad (positivityCounterexampleDensity t) x) := by
    simp_rw [ce_grad_integral]
    have hR : Integrable (fun y : ℝ ↦ 100 * y * Real.exp (-y ^ 2)) := by
      simpa [mul_assoc] using (integrable_mul_exp_neg_mul_sq one_pos).const_mul 100
    exact (integrable_comp_coord0 hR).smul_const (basisVec 0)
  exact ⟨fun x ↦ ⟨ce_dt_integrableOn x, ce_dt_integral x⟩, hint_L1_dt,
    fun x ↦ ⟨ce_grad_integrableOn x, ce_grad_integral x⟩, hint_L1_grad⟩

/-- For every `t̂ > 0`, `positivityCounterexampleDensity` stays bounded below by `1 / 2` outside
the ball of radius `10 * √(1 + 4 * t̂)` on `(0, t̂)`, and the zero-velocity divergence integral
is zero and bounded. -/
theorem positivityCounterexample_hyp_iii (tHat : ℝ) (htHat : 0 < tHat) :
    (∀ t ∈ Set.Ioo (0 : ℝ) tHat, ∀ x : Vec 1,
      10 * Real.sqrt (1 + 4 * tHat) < ‖x‖ →
        (1 / 2 : ℝ) ≤ positivityCounterexampleDensity t x) ∧
    (∀ x : Vec 1,
      ∫ _ in Set.Ioo (0 : ℝ) tHat,
        max (spaceDiv (fun _ : Vec 1 ↦ (0 : Vec 1)) x) 0 = (0 : ℝ)) ∧
    MemLp
      (fun x : Vec 1 ↦ ∫ _ in Set.Ioo (0 : ℝ) tHat,
        max (spaceDiv (fun _ : Vec 1 ↦ (0 : Vec 1)) x) 0)
      ⊤ volume := by
  refine ⟨fun t ht x hx ↦ ?_, fun x ↦ by simp [spaceDiv_const], ?_⟩
  · have hτ : 0 < 1 + 4 * t := by linarith [ht.1]
    have hτ_le : 1 + 4 * t ≤ 1 + 4 * tHat := by linarith [ht.2]
    rw [vec1_norm_eq_abs] at hx
    have hsqrt : 0 ≤ Real.sqrt (1 + 4 * tHat) := Real.sqrt_nonneg _
    have hx_sq : 100 * (1 + 4 * tHat) < (x 0) ^ 2 := by
      have hsq : (10 * Real.sqrt (1 + 4 * tHat)) ^ 2 < |x 0| ^ 2 :=
        sq_lt_sq' (by linarith) hx
      rw [sq_abs, mul_pow, Real.sq_sqrt (by linarith)] at hsq
      linarith
    have hterm : 0 ≤ 4 * (x 0) ^ 2 / (1 + 4 * t) - 2 := by
      have h1 : 100 * (1 + 4 * t) < (x 0) ^ 2 :=
        (mul_le_mul_of_nonneg_left hτ_le (by norm_num)).trans_lt hx_sq
      have h2 : 400 < 4 * (x 0) ^ 2 / (1 + 4 * t) := by
        rw [lt_div_iff₀ hτ]; linarith
      linarith
    have hnonneg : 0 ≤ 50 * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) *
        (4 * (x 0) ^ 2 / (1 + 4 * t) - 2) * Real.exp (-(x 0) ^ 2 / (1 + 4 * t)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hτ.le _)) hterm)
        (Real.exp_pos _).le
    rw [positivityCounterexampleDensity_def]
    linarith
  · have hzero : (fun x : Vec 1 ↦ ∫ _ in Set.Ioo (0 : ℝ) tHat,
        max (spaceDiv (fun _ : Vec 1 ↦ (0 : Vec 1)) x) 0) = fun _ ↦ (0 : ℝ) := by
      ext x; simp [spaceDiv_const]
    rw [hzero]
    exact MemLp.zero

/-- At `t = 1 / 4`, the essential infimum of `positivityCounterexampleDensity (1 / 4)` over `ℝ`
is strictly negative, refuting the unguarded positivity statement without initial nonnegativity. -/
theorem positivityCounterexample_neg_essInf :
    TauCeti.PDE.essInfOnReal Set.univ (positivityCounterexampleDensity (1 / 4)) < 0 := by
  have hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict Set.univ,
      m ≤ positivityCounterexampleDensity (1 / 4) x := by
    refine ⟨-99, Eventually.of_forall fun x ↦ ?_⟩
    rw [positivityCounterexampleDensity_def, show (1 + 4 * (1 / 4 : ℝ)) = 2 by norm_num]
    have hpoly : -2 ≤ 4 * (x 0) ^ 2 / 2 - 2 := by linarith [sq_nonneg (x 0)]
    have hexp : Real.exp (-(x 0) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (x 0)])
    have hrpow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hrpow0 : 0 ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    by_cases hsign : 0 ≤ 4 * (x 0) ^ 2 / 2 - 2
    · have : 0 ≤ 50 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / 2 - 2) *
          Real.exp (-(x 0) ^ 2 / 2) := by positivity
      linarith
    · have h1 : -100 ≤ 50 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / 2 - 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hpoly (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50) hrpow0)]
      have hneg : 50 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / 2 - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hrpow0) (not_le.mp hsign).le
      nlinarith [Real.exp_pos (-(x 0) ^ 2 / 2)]
  have hae : ∀ᵐ x ∂volume,
      TauCeti.PDE.essInfOnReal Set.univ (positivityCounterexampleDensity (1 / 4)) ≤
        positivityCounterexampleDensity (1 / 4) x := by
    simpa [Measure.restrict_univ] using TauCeti.PDE.essInfOnReal_ae_le hlo
  have hBpos : volume (Metric.ball (0 : Vec 1) (1 / 2)) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : Vec 1) (by norm_num)).ne'
  have hne : (ae (volume.restrict (Metric.ball (0 : Vec 1) (1 / 2)))).NeBot :=
    ae_restrict_neBot.mpr hBpos
  have hae' : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Vec 1) (1 / 2)),
      TauCeti.PDE.essInfOnReal Set.univ (positivityCounterexampleDensity (1 / 4)) ≤
        positivityCounterexampleDensity (1 / 4) x := ae_restrict_of_ae hae
  obtain ⟨x, hx_le, hx_ball⟩ := (hae'.and (ae_restrict_mem measurableSet_ball)).exists
  have hx0 : |x 0| < 1 / 2 := by
    rw [← vec1_norm_eq_abs]; simpa [Metric.mem_ball, dist_zero_right] using hx_ball
  have hx_sq : (x 0) ^ 2 < 1 / 4 := by nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
  have hpoly : 4 * (x 0) ^ 2 / 2 - 2 ≤ -(3 / 2 : ℝ) := by linarith
  have hexp : (7 / 8 : ℝ) ≤ Real.exp (-(x 0) ^ 2 / 2) :=
    (by linarith : (7 / 8 : ℝ) ≤ -(x 0) ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
  have hrpow : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hlt3 : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 :=
      (sq_lt_sq₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)).mp (by linarith)
    have hinv : (1 / 3 : ℝ) < ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) hlt3
    rw [← Real.rpow_neg (by norm_num)] at hinv; exact hinv.le
  have hx_neg : positivityCounterexampleDensity (1 / 4) x < 0 := by
    rw [positivityCounterexampleDensity_def, show (1 + 4 * (1 / 4 : ℝ)) = 2 by norm_num]
    have hprod1 : 50 * (1 / 3 : ℝ) ≤ 50 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by linarith
    have hprod2 : 50 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / 2 - 2) ≤
        50 * (1 / 3 : ℝ) * (-(3 / 2 : ℝ)) := by nlinarith
    have hprod3 : 50 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * (x 0) ^ 2 / 2 - 2) *
        Real.exp (-(x 0) ^ 2 / 2) ≤ 50 * (1 / 3 : ℝ) * (-(3 / 2 : ℝ)) * (7 / 8 : ℝ) := by
      nlinarith
    linarith
  exact hx_le.trans_lt hx_neg

/-! ### Part B: Repaired positivity of density -/

private lemma quadraticForm_smul_one_nonneg {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ξ : Vec d) :
    0 ≤ (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ ↦ by nlinarith [mul_self_nonneg (ξ i)]

private lemma sum_smul_one_mul_fderiv_fderiv_eq {d : ℕ} (ε : ℝ) (f : Vec d → ℝ) (x : Vec d) :
    ∑ i : Fin d, ∑ j : Fin d, (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ε * Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [iteratedFDeriv_two_apply]
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exterior_ge_on_Ioc {d : ℕ} {ρ : ℝ → Vec d → ℝ} {tHat ρmin R : ℝ}
    (htHat : 0 < tHat)
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Set.Icc 0 tHat ×ˢ Set.univ))
    (hext : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, R < ‖x‖ → ρmin ≤ ρ t x)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 tHat) {x : Vec d} (hx : R < ‖x‖) :
    ρmin ≤ ρ t x := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact hext t ⟨ht.1, hlt⟩ x hx
  · have hslice : ContinuousOn (fun s ↦ ρ s x) (Set.Icc 0 t) :=
      hρ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ x⟩
    have hcw : ContinuousWithinAt (fun s ↦ ρ s x) (Set.Ioo 0 t) t :=
      (hslice t ⟨htHat.le, le_rfl⟩).mono Ioo_subset_Icc_self
    have hmem : t ∈ closure (Set.Ioo (0 : ℝ) t) := by
      rw [closure_Ioo htHat.ne]; exact ⟨htHat.le, le_rfl⟩
    have hne : (𝓝[Set.Ioo (0 : ℝ) t] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs ↦ hext s hs x hx)

private lemma exists_upper_bound_neg_div {d : ℕ} {u : ℝ → Vec d → Vec d} {tHat R' : ℝ}
    (htHat : 0 < tHat) (hR' : 0 ≤ R')
    (hdiv_cont : ContinuousOn (fun p : ℝ × Vec d ↦ spaceDiv (u p.1) p.2)
      (Set.Icc 0 tHat ×ˢ Set.univ)) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ t ∈ Set.Ioo 0 tHat,
      ∀ x ∈ interior (Metric.closedBall (0 : Vec d) R'), -spaceDiv (u t) x ≤ γ := by
  have hKc : IsCompact (Set.Icc 0 tHat ×ˢ Metric.closedBall (0 : Vec d) R') :=
    isCompact_Icc.prod (isCompact_closedBall 0 R')
  have hne : (Set.Icc 0 tHat ×ˢ Metric.closedBall (0 : Vec d) R').Nonempty :=
    ⟨(0, 0), ⟨le_rfl, htHat.le⟩, Metric.mem_closedBall_self hR'⟩
  have hcont : ContinuousOn (fun p : ℝ × Vec d ↦ -spaceDiv (u p.1) p.2)
      (Set.Icc 0 tHat ×ˢ Metric.closedBall 0 R') :=
    (hdiv_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _))).neg
  obtain ⟨p₀, _, hp₀⟩ := hKc.exists_isMaxOn hne hcont
  refine ⟨max (-spaceDiv (u p₀.1) p₀.2) 0, le_max_right _ _, fun t ht x hx ↦ ?_⟩
  have hmax : -spaceDiv (u t) x ≤ -spaceDiv (u p₀.1) p₀.2 :=
    isMaxOn_iff.mp hp₀ (t, x) ⟨⟨ht.1.le, ht.2.le⟩, interior_subset hx⟩
  exact hmax.trans (le_max_left _ _)

private lemma exists_bounds_vel_and_div {d : ℕ} {u : ℝ → Vec d → Vec d} {tHat R' : ℝ}
    (htHat : 0 < tHat) (hR' : 0 ≤ R')
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 tHat ×ˢ Set.univ))
    (hdiv_cont : ContinuousOn (fun p : ℝ × Vec d ↦ spaceDiv (u p.1) p.2)
      (Set.Icc 0 tHat ×ˢ Set.univ)) :
    (∃ Mu : ℝ, 0 ≤ Mu ∧ ∀ t ∈ Set.Icc 0 tHat, ∀ x ∈ Metric.closedBall (0 : Vec d) R',
        ‖u t x‖ ≤ Mu) ∧
    (∃ Mdiv : ℝ, 0 ≤ Mdiv ∧ ∀ t ∈ Set.Icc 0 tHat, ∀ x ∈ Metric.closedBall (0 : Vec d) R',
        spaceDiv (u t) x ≤ Mdiv) := by
  have hKc : IsCompact (Set.Icc 0 tHat ×ˢ Metric.closedBall (0 : Vec d) R') :=
    isCompact_Icc.prod (isCompact_closedBall 0 R')
  have hne : (Set.Icc 0 tHat ×ˢ Metric.closedBall (0 : Vec d) R').Nonempty :=
    ⟨(0, 0), ⟨le_rfl, htHat.le⟩, Metric.mem_closedBall_self hR'⟩
  obtain ⟨p₁, _, hp₁⟩ := hKc.exists_isMaxOn hne
    ((hu_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _))).norm)
  obtain ⟨p₂, _, hp₂⟩ := hKc.exists_isMaxOn hne
    (hdiv_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
  refine ⟨⟨max ‖u p₁.1 p₁.2‖ 0, le_max_right _ _, fun t ht x hx ↦ ?_⟩,
    ⟨max (spaceDiv (u p₂.1) p₂.2) 0, le_max_right _ _, fun t ht x hx ↦ ?_⟩⟩
  · have hmax : ‖u t x‖ ≤ ‖u p₁.1 p₁.2‖ := isMaxOn_iff.mp hp₁ (t, x) ⟨ht, hx⟩
    exact hmax.trans (le_max_left _ _)
  · have hmax : spaceDiv (u t) x ≤ spaceDiv (u p₂.1) p₂.2 := isMaxOn_iff.mp hp₂ (t, x) ⟨ht, hx⟩
    exact hmax.trans (le_max_left _ _)

private lemma rho_pde_nondivergence {d : ℕ} {ε : ℝ} {ρ : ℝ → Vec d → ℝ}
    {u : ℝ → Vec d → Vec d} {t : ℝ} {x : Vec d}
    (hρ_cd : ContDiffAt ℝ 2 (ρ t) x) (hu_diff : DifferentiableAt ℝ (u t) x)
    (hpde : deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u t y) x = ε * Δ (ρ t) x) :
    deriv (fun s ↦ ρ s x) t =
      ε * Δ (ρ t) x + fderiv ℝ (ρ t) x (-(u t x)) + (-spaceDiv (u t) x) * ρ t x := by
  have hdiv := spaceDiv_smul_vec (hρ_cd.differentiableAt (by norm_num)) hu_diff
  rw [hdiv] at hpde
  have hneg : fderiv ℝ (ρ t) x (-(u t x)) = -fderiv ℝ (ρ t) x (u t x) := map_neg _ _
  linarith

/-- **Part B1: Nonnegativity of density from initial nonnegativity.**
If `ρ` and `u` satisfy the classical regularity hypotheses and the monolithic mass conservation
equation `∂_t ρ + ∇ ⋅ (ρ u) = ε Δ ρ` (`0 < ε`) on `(0, t̂) × ℝ^d`, `0 ≤ ρ(·, 0)` initially,
and `ρ_min ≤ ρ` outside a ball on `(0, t̂)`, then `0 ≤ ρ` everywhere on `[0, t̂] × ℝ^d`. -/
theorem nonneg_density_of_nonneg_initial {d : ℕ} {ε tHat : ℝ} (hε : 0 < ε) (htHat : 0 < tHat)
    {ρ : ℝ → Vec d → ℝ} {u : ℝ → Vec d → Vec d}
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Set.Icc 0 tHat ×ˢ Set.univ))
    (hdiv_cont : ContinuousOn (fun p : ℝ × Vec d ↦ spaceDiv (u p.1) p.2)
      (Set.Icc 0 tHat ×ˢ Set.univ))
    (hρ_cd : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, ContDiffAt ℝ 2 (ρ t) x)
    (hρ_diff : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_diff : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, DifferentiableAt ℝ (u t) x)
    (hpde : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d,
      deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u t y) x = ε * Δ (ρ t) x)
    (hinit : ∀ x : Vec d, 0 ≤ ρ 0 x)
    (hext : ∃ ρmin > 0, ∃ R ≥ 0, ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, R < ‖x‖ → ρmin ≤ ρ t x) :
    ∀ t ∈ Set.Icc 0 tHat, ∀ x : Vec d, 0 ≤ ρ t x := by
  obtain ⟨ρmin, hρmin, R, hR, hext_bound⟩ := hext
  let R' : ℝ := R + 1
  have hR' : 0 ≤ R' := by linarith
  let K : Set (Vec d) := Metric.closedBall 0 R'
  obtain ⟨γ, hγ, hcγ⟩ := exists_upper_bound_neg_div htHat hR' hdiv_cont
  have hneg_le : ∀ t ∈ Set.Icc 0 tHat, ∀ x ∈ K, (-ρ) t x ≤ 0 := by
    have hbound := TauCeti.PDE.le_exp_mul_mul_add_mul_of_le_parabolicBoundary
      (K := K) (T := tHat) (a := fun _ _ ↦ ε • (1 : Matrix (Fin d) (Fin d) ℝ))
      (b := fun t x ↦ -(u t x)) (c := fun t x ↦ -spaceDiv (u t) x) (u := -ρ)
      (isCompact_closedBall 0 R')
      (fun _ _ _ _ ξ ↦ quadraticForm_smul_one_nonneg hε.le ξ)
      (fun t ht x hx ↦ hcγ t ht x hx) hγ le_rfl le_rfl
      ((hρ_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _))).neg)
      (fun t ht x _ ↦ (hρ_cd t ht x).neg)
      (fun t ht x _ ↦ (hρ_diff t ht x).neg)
      (fun t ht x _ ↦ by
        simp only [Pi.neg_apply, deriv.fun_neg, sum_smul_one_mul_fderiv_fderiv_eq,
          congrFun laplacian_neg x, fderiv_neg, neg_apply, add_zero]
        have hp := rho_pde_nondivergence (hρ_cd t ht x) (hu_diff t ht x) (hpde t ht x)
        linarith)
      (fun x _ ↦ by simp only [Pi.neg_apply, neg_nonpos]; exact hinit x)
      (fun t ht x hx ↦ by
        have hnorm : ‖x‖ = R' := by
          simpa [Metric.mem_sphere, dist_zero_right] using frontier_closedBall_subset_sphere hx
        have hgt : R < ‖x‖ := by dsimp only [R'] at hnorm; linarith
        simp only [Pi.neg_apply, neg_nonpos]
        rcases ht.1.eq_or_lt with h0 | hpos
        · exact h0 ▸ hinit x
        · exact hρmin.le.trans (exterior_ge_on_Ioc htHat hρ_cont hext_bound ⟨hpos, ht.2⟩ hgt))
    intro t ht x hx
    have hb := hbound ht hx
    simpa only [mul_zero, add_zero] using hb
  intro t ht x
  by_cases hxK : x ∈ K
  · have hle := hneg_le t ht x hxK
    simpa only [Pi.neg_apply, neg_nonpos] using hle
  · have hgt : R < ‖x‖ := by
      have hn : R' < ‖x‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
      dsimp only [R'] at hn
      linarith
    rcases ht.1.eq_or_lt with h0 | hpos
    · exact h0 ▸ hinit x
    · exact hρmin.le.trans (exterior_ge_on_Ioc htHat hρ_cont hext_bound ⟨hpos, ht.2⟩ hgt)

private lemma barrier_contOn {d : ℕ} {A β tHat R' : ℝ} (hA : 0 < A) (hβ : 0 ≤ β) {x₀ : Vec d}
    (hdist : ∀ y ∈ Metric.closedBall (0 : Vec d) R', (1 / 2 : ℝ) ≤ ‖y - x₀‖) :
    ContinuousOn (Function.uncurry fun t (x : Vec d) ↦
      if t ≤ 0 then (0 : ℝ) else Real.exp (-A * ‖x - x₀‖ ^ 2 / t - β * t))
      (Set.Icc 0 tHat ×ˢ Metric.closedBall 0 R') := by
  let φ : ℝ → Vec d → ℝ := fun t x ↦
    if t ≤ 0 then 0 else Real.exp (-A * ‖x - x₀‖ ^ 2 / t - β * t)
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    rw [Metric.continuousWithinAt_iff]
    intro ε' hε'
    let M : ℝ := max (-Real.log ε' + 1) 1
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    let δ : ℝ := (A / 4) / M
    have hδ : 0 < δ := div_pos (by positivity) hM
    refine ⟨δ, hδ, fun ⟨s, y⟩ ⟨hs, hy⟩ hdist_p ↦ ?_⟩
    have hs_lt : s < δ := by
      have hd := (le_max_left (dist s 0) (dist y x)).trans_lt hdist_p
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hd
      exact hd
    simp only [Function.uncurry_apply_pair, le_refl, ↓reduceIte, dist_zero_right,
      Real.norm_eq_abs]
    rcases hs.1.eq_or_lt with rfl | hspos
    · simpa using hε'
    · have hsnot : ¬ s ≤ 0 := not_le.mpr hspos
      simp only [hsnot, ↓reduceIte]
      have hmin : (1 / 4 : ℝ) ≤ ‖y - x₀‖ ^ 2 := by
        have h1 := hdist y hy
        nlinarith
      have hM_lt : M < (A / 4) / s := by
        rw [lt_div_iff₀ hspos]
        have hmul : s * M < δ * M := mul_lt_mul_of_pos_right hs_lt hM
        rwa [mul_comm, div_mul_cancel₀ _ hM.ne'] at hmul
      have hlog : -(A / 4 / s) < Real.log ε' := by
        have h1 : -Real.log ε' + 1 ≤ M := le_max_left _ _
        linarith
      have hβs : 0 ≤ β * s := mul_nonneg hβ hspos.le
      have hexp_lt : -A * ‖y - x₀‖ ^ 2 / s - β * s < Real.log ε' := by
        have h1 : A * (1 / 4 : ℝ) ≤ A * ‖y - x₀‖ ^ 2 := mul_le_mul_of_nonneg_left hmin hA.le
        have h2 : A * (1 / 4 : ℝ) / s ≤ A * ‖y - x₀‖ ^ 2 / s :=
          div_le_div_of_nonneg_right h1 hspos.le
        have h3 : -A * ‖y - x₀‖ ^ 2 / s = -(A * ‖y - x₀‖ ^ 2 / s) := by ring
        have h4 : A * (1 / 4 : ℝ) / s = A / 4 / s := by ring
        linarith
      rw [abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-A * ‖y - x₀‖ ^ 2 / s - β * s)
          < Real.exp (Real.log ε') := Real.exp_lt_exp.mpr hexp_lt
        _ = ε' := Real.exp_log hε'
  · have hopen : IsOpen {p : ℝ × Vec d | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have hcontAt : ContinuousAt (fun p : ℝ × Vec d ↦
        Real.exp (-A * ‖p.2 - x₀‖ ^ 2 / p.1 - β * p.1)) (t, x) := by
      refine Real.continuous_exp.continuousAt.comp (ContinuousAt.sub ?_
        (continuousAt_const.mul continuousAt_fst))
      exact ContinuousAt.div
        (continuousAt_const.mul ((continuousAt_snd.sub continuousAt_const).norm.pow 2))
        continuousAt_fst hpos.ne'
    have hev : Function.uncurry φ =ᶠ[𝓝 (t, x)]
        fun p : ℝ × Vec d ↦ Real.exp (-A * ‖p.2 - x₀‖ ^ 2 / p.1 - β * p.1) := by
      filter_upwards [hopen.mem_nhds hpos] with p hp
      dsimp only [Function.uncurry, φ]
      simp [not_le.mpr hp]
    exact (hcontAt.congr hev.symm).continuousWithinAt

private lemma barrier_laplacian_eq {d : ℕ} {A β t : ℝ} (ht : 0 < t) (x₀ x : Vec d) :
    let φt : Vec d → ℝ := fun y ↦
      if t ≤ 0 then 0 else Real.exp (-A * ‖y - x₀‖ ^ 2 / t - β * t)
    ContDiffAt ℝ 2 φt x ∧
    (∀ v : Vec d, fderiv ℝ φt x v = -2 * (A / t) * ⟪x - x₀, v⟫_ℝ * φt x) ∧
    Δ φt x = (4 * (A / t) ^ 2 * ‖x - x₀‖ ^ 2 - 2 * (d : ℝ) * (A / t)) * φt x := by
  intro φt
  let c : ℝ := Real.exp (-β * t)
  let g : Vec d → ℝ := fun y ↦ Real.exp (-(A / t) * ‖y - x₀‖ ^ 2)
  have hφ_eq : φt = fun y ↦ c * g y := funext fun y ↦ by
    have htnot : ¬ t ≤ 0 := not_le.mpr ht
    simp only [φt, htnot, ↓reduceIte, c, g, ← Real.exp_add]
    congr 1; ring
  have hcd_g : ContDiffAt ℝ 2 g x := by
    have hq : ContDiff ℝ 2 (fun y : Vec d ↦ -(A / t) * ‖y - x₀‖ ^ 2) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    exact hq.exp.contDiffAt
  have hcd_φ : ContDiffAt ℝ 2 φt x := by
    rw [hφ_eq]; exact contDiffAt_const.mul hcd_g
  have hfd_g : ∀ v : Vec d, fderiv ℝ g x v = -2 * (A / t) * ⟪x - x₀, v⟫_ℝ * g x := fun v ↦ by
    rw [(TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq (A / t) x₀ x).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hfd_φ : ∀ v : Vec d, fderiv ℝ φt x v = -2 * (A / t) * ⟪x - x₀, v⟫_ℝ * φt x := fun v ↦ by
    rw [hφ_eq]
    have hsmul : (fun y ↦ c * g y) = c • g := rfl
    rw [hsmul, fderiv_const_smul (hcd_g.differentiableAt (by norm_num)),
      smul_apply, smul_eq_mul, hfd_g v]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hlap_g : Δ g x = (4 * (A / t) ^ 2 * ‖x - x₀‖ ^ 2 - 2 * (d : ℝ) * (A / t)) * g x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    have hterm : ∀ i : Fin d, iteratedFDeriv ℝ 2 g x ![b i, b i] =
        (4 * (A / t) ^ 2 * ⟪x - x₀, b i⟫_ℝ ^ 2 - 2 * (A / t)) * g x := fun i ↦ by
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [TauCeti.fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply (A / t) x₀ x (b i) (b i)]
      have hbi : ⟪b i, b i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
      rw [hbi]
      simp only [g]; ring
    simp_rw [hterm, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      b.sum_sq_inner_left (x - x₀)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hlap_φ : Δ φt x = (4 * (A / t) ^ 2 * ‖x - x₀‖ ^ 2 - 2 * (d : ℝ) * (A / t)) * φt x := by
    rw [hφ_eq]
    have hsmul : (fun y ↦ c * g y) = c • g := rfl
    rw [hsmul, laplacian_smul c hcd_g, smul_eq_mul, hlap_g]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨hcd_φ, hfd_φ, hlap_φ⟩

private lemma barrier_hasDerivAt_t {d : ℕ} {A β t : ℝ} (ht : 0 < t) (x₀ x : Vec d) :
    let φ : ℝ → Vec d → ℝ := fun s y ↦
      if s ≤ 0 then 0 else Real.exp (-A * ‖y - x₀‖ ^ 2 / s - β * s)
    HasDerivAt (fun s ↦ φ s x) ((A * ‖x - x₀‖ ^ 2 / t ^ 2 - β) * φ t x) t := by
  intro φ
  have harg : HasDerivAt (fun s : ℝ ↦ -A * ‖x - x₀‖ ^ 2 * s⁻¹ - β * s)
      (A * ‖x - x₀‖ ^ 2 * t⁻¹ ^ 2 - β) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -A * ‖x - x₀‖ ^ 2 * s⁻¹)
        (A * ‖x - x₀‖ ^ 2 * t⁻¹ ^ 2) t :=
      ((hasDerivAt_inv ht.ne').const_mul (-A * ‖x - x₀‖ ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ β * s) β t :=
      ((hasDerivAt_id t).const_mul β).congr_deriv (by ring)
    exact h1.sub h2
  have hev : (fun s ↦ φ s x) =ᶠ[𝓝 t]
      fun s ↦ Real.exp (-A * ‖x - x₀‖ ^ 2 * s⁻¹ - β * s) :=
    Filter.eventually_of_mem
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht : t ∈ Set.Ioi (0 : ℝ))) fun s hs ↦ by
      have hsnot : ¬ s ≤ 0 := not_le.mpr (Set.mem_Ioi.mp hs)
      simp only [φ, hsnot, ↓reduceIte, div_eq_mul_inv]
  have hexp0 := (Real.hasDerivAt_exp (-A * ‖x - x₀‖ ^ 2 * t⁻¹ - β * t)).comp t harg
  refine (hexp0.congr_of_eventuallyEq hev).congr_deriv ?_
  have htnot : ¬ t ≤ 0 := not_le.mpr ht
  simp only [φ, htnot, ↓reduceIte, div_eq_mul_inv]; ring

private lemma barrier_subsolution {d : ℕ} {ε Mu Mdiv t div_val : ℝ} (hε : 0 < ε) (ht : 0 < t)
    {x₀ x v : Vec d} (hdist : (1 / 2 : ℝ) ≤ ‖x - x₀‖)
    (hv : ‖v‖ ≤ Mu) (hdiv : div_val ≤ Mdiv) :
    let A : ℝ := 1 / (2 * ε)
    let C : ℝ := 2 * (d : ℝ) + Mu / ε
    let β : ℝ := (ε / 2) * C ^ 2 + Mdiv
    let φ : ℝ → Vec d → ℝ := fun s y ↦
      if s ≤ 0 then 0 else Real.exp (-A * ‖y - x₀‖ ^ 2 / s - β * s)
    deriv (fun s ↦ φ s x) t ≤
      ε * Δ (φ t) x + fderiv ℝ (φ t) x (-v) + (-div_val) * φ t x := by
  intro A C β φ
  have hφ_deriv := barrier_hasDerivAt_t (A := A) (β := β) ht x₀ x
  obtain ⟨_, hφ_fd, hφ_lap⟩ := barrier_laplacian_eq (A := A) (β := β) ht x₀ x
  rw [hφ_deriv.deriv]
  change (A * ‖x - x₀‖ ^ 2 / t ^ 2 - β) * φ t x ≤
    ε * Δ (φ t) x + fderiv ℝ (φ t) x (-v) + (-div_val) * φ t x
  rw [hφ_lap, hφ_fd (-v)]
  dsimp only [φ]
  have hφpos : 0 < if t ≤ 0 then 0 else Real.exp (-A * ‖x - x₀‖ ^ 2 / t - β * t) := by
    have htnot : ¬ t ≤ 0 := not_le.mpr ht
    simp only [htnot, ↓reduceIte]
    exact Real.exp_pos _
  let r : ℝ := ‖x - x₀‖
  have hinner : -2 * (A / t) * ⟪x - x₀, -v⟫_ℝ = 2 * (A / t) * ⟪x - x₀, v⟫_ℝ := by
    rw [inner_neg_right]; ring
  have hinner_ge : -((Mu / ε) * (r / t)) ≤ 2 * (A / t) * ⟪x - x₀, v⟫_ℝ := by
    have hcs : -r * Mu ≤ ⟪x - x₀, v⟫_ℝ := by
      have habs := (abs_le.mp (abs_real_inner_le_norm (x - x₀) v)).1
      have hmul : ‖x - x₀‖ * ‖v‖ ≤ r * Mu := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      linarith
    have h2A : 2 * (A / t) = 1 / (ε * t) := by simp only [A]; field_simp [hε.ne', ht.ne']
    rw [h2A]
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 / (ε * t))
    calc -((Mu / ε) * (r / t)) = 1 / (ε * t) * (-r * Mu) := by ring
      _ ≤ 1 / (ε * t) * ⟪x - x₀, v⟫_ℝ := hmul
  have hdim_ge : -(2 * (d : ℝ) * (r / t)) ≤ -(2 * (d : ℝ) * (ε * (A / t))) := by
    have h2εA : 2 * (d : ℝ) * (ε * (A / t)) = (d : ℝ) / t := by
      simp only [A]; field_simp [hε.ne', ht.ne']
    rw [h2εA]
    have h1 : (d : ℝ) / t ≤ 2 * (d : ℝ) * (r / t) := by
      have hle : (1 : ℝ) ≤ 2 * r := by dsimp only [r]; linarith
      calc (d : ℝ) / t = 1 * ((d : ℝ) / t) := (one_mul _).symm
        _ ≤ (2 * r) * ((d : ℝ) / t) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 2 * (d : ℝ) * (r / t) := by ring
    linarith
  have hquad : 0 ≤ (1 / (2 * ε * t ^ 2)) * (r - ε * C * t) ^ 2 := by positivity
  have hquad_exp : (1 / (2 * ε)) * (r / t) ^ 2 - C * (r / t) + (ε / 2) * C ^ 2 =
      (1 / (2 * ε * t ^ 2)) * (r - ε * C * t) ^ 2 := by
    field_simp [hε.ne', ht.ne']; ring
  have hcoeff : A * r ^ 2 / t ^ 2 - β ≤
      ε * (4 * (A / t) ^ 2 * r ^ 2 - 2 * (d : ℝ) * (A / t)) +
        -2 * (A / t) * ⟪x - x₀, -v⟫_ℝ + -div_val := by
    have hA_diff : ε * (4 * (A / t) ^ 2 * r ^ 2) - A * r ^ 2 / t ^ 2 =
        (1 / (2 * ε)) * (r / t) ^ 2 := by
      simp only [A]; field_simp [hε.ne', ht.ne']; ring
    rw [hinner]
    have hβdef : β = (ε / 2) * C ^ 2 + Mdiv := rfl
    have hCdef : C = 2 * (d : ℝ) + Mu / ε := rfl
    nlinarith [hquad, hquad_exp, hA_diff, hinner_ge, hdim_ge, hdiv, hβdef, hCdef]
  dsimp only [r] at hcoeff
  have hmul := mul_le_mul_of_nonneg_right hcoeff hφpos.le
  linarith

private lemma barrier_subsolution_diff {d : ℕ} {ε Mu Mdiv ρmin t : ℝ} {ρ : ℝ → Vec d → ℝ}
    {u : ℝ → Vec d → Vec d} {x₀ x : Vec d} (hε : 0 < ε) (ht : 0 < t) (hρmin : 0 < ρmin)
    (hdist : (1 / 2 : ℝ) ≤ ‖x - x₀‖) (hv : ‖u t x‖ ≤ Mu) (hdiv : spaceDiv (u t) x ≤ Mdiv)
    (hρ_cd : ContDiffAt ℝ 2 (ρ t) x) (hρ_diff : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_diff : DifferentiableAt ℝ (u t) x)
    (hpde : deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u t y) x = ε * Δ (ρ t) x) :
    let A : ℝ := 1 / (2 * ε)
    let C : ℝ := 2 * (d : ℝ) + Mu / ε
    let β : ℝ := (ε / 2) * C ^ 2 + Mdiv
    let φ : ℝ → Vec d → ℝ := fun s y ↦
      if s ≤ 0 then 0 else Real.exp (-A * ‖y - x₀‖ ^ 2 / s - β * s)
    let w : ℝ → Vec d → ℝ := fun s y ↦ ρmin * φ s y - ρ s y
    deriv (fun s ↦ w s x) t ≤
      ∑ i : Fin d, ∑ j : Fin d, (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
        fderiv ℝ (fderiv ℝ (w t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (w t) x (-(u t x)) + (-spaceDiv (u t) x) * w t x + 0 := by
  intro A C β φ w
  rw [sum_smul_one_mul_fderiv_fderiv_eq, add_zero]
  have hφ_deriv := barrier_hasDerivAt_t (A := A) (β := β) ht x₀ x
  have hφ_cd := (barrier_laplacian_eq (A := A) (β := β) ht x₀ x).1
  have hφ_ineq := barrier_subsolution hε ht hdist hv hdiv
  have hρ_eq := rho_pde_nondivergence hρ_cd hu_diff hpde
  have hφ_smul_cd : ContDiffAt ℝ 2 (fun y ↦ ρmin * φ t y) x := contDiffAt_const.mul hφ_cd
  have hw_deriv : deriv (fun s ↦ w s x) t =
      ρmin * deriv (fun s ↦ φ s x) t - deriv (fun s ↦ ρ s x) t := by
    have hsub : (fun s ↦ w s x) = fun s ↦ ρmin * φ s x - ρ s x := rfl
    rw [hsub, deriv_fun_sub (hφ_deriv.differentiableAt.const_mul ρmin) hρ_diff,
      deriv_const_mul ρmin hφ_deriv.differentiableAt]
  have hw_lap : Δ (w t) x = ρmin * Δ (φ t) x - Δ (ρ t) x := by
    have hsub : w t = (fun y ↦ ρmin * φ t y) - ρ t := rfl
    have hsmul : (fun y ↦ ρmin * φ t y) = ρmin • φ t := rfl
    rw [hsub, hφ_smul_cd.laplacian_sub hρ_cd, hsmul, laplacian_smul ρmin hφ_cd, smul_eq_mul]
  have hw_fd : fderiv ℝ (w t) x (-(u t x)) =
      ρmin * fderiv ℝ (φ t) x (-(u t x)) - fderiv ℝ (ρ t) x (-(u t x)) := by
    have hsub : w t = (fun y ↦ ρmin * φ t y) - ρ t := rfl
    have hsmul : (fun y ↦ ρmin * φ t y) = ρmin • φ t := rfl
    rw [hsub, fderiv_sub (hφ_smul_cd.differentiableAt (by norm_num))
        (hρ_cd.differentiableAt (by norm_num)),
      sub_apply, hsmul, fderiv_const_smul (hφ_cd.differentiableAt (by norm_num)),
      smul_apply, smul_eq_mul]
  rw [hw_deriv, hw_lap, hw_fd]
  have hmul := mul_le_mul_of_nonneg_left hφ_ineq hρmin.le
  dsimp only [w]
  linarith

/-- **Part B2: Uniform strict positivity of density on `(0, t̂] × ℝ^d`.**
Under `1 ≤ d`, `0 < ε`, `0 < t̂`, classical regularity on `[0, t̂] × ℝ^d`, the monolithic mass
conservation PDE `∂_t ρ + ∇ ⋅ (ρ u) = ε Δ ρ` on `(0, t̂) × ℝ^d`, initial nonnegativity
`0 ≤ ρ(·, 0)`, and an exterior lower bound `ρ_min > 0` for `R < ‖x‖`, for every `t ∈ (0, t̂]`
there exists `c > 0` such that `c ≤ ρ t x` for all `x : Vec d`. -/
theorem positivity_density_of_nonneg_initial {d : ℕ} (hd : 1 ≤ d) {ε tHat : ℝ} (hε : 0 < ε)
    (htHat : 0 < tHat) {ρ : ℝ → Vec d → ℝ} {u : ℝ → Vec d → Vec d}
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Set.Icc 0 tHat ×ˢ Set.univ))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 tHat ×ˢ Set.univ))
    (hdiv_cont : ContinuousOn (fun p : ℝ × Vec d ↦ spaceDiv (u p.1) p.2)
      (Set.Icc 0 tHat ×ˢ Set.univ))
    (hρ_cd : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, ContDiffAt ℝ 2 (ρ t) x)
    (hρ_diff : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_diff : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, DifferentiableAt ℝ (u t) x)
    (hpde : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d,
      deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u t y) x = ε * Δ (ρ t) x)
    (hinit : ∀ x : Vec d, 0 ≤ ρ 0 x)
    (hext : ∃ ρmin > 0, ∃ R ≥ 0, ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, R < ‖x‖ → ρmin ≤ ρ t x) :
    ∀ t ∈ Set.Ioc 0 tHat, ∃ c > 0, ∀ x : Vec d, c ≤ ρ t x := by
  obtain ⟨ρmin, hρmin, R, hR, hext_bound⟩ := hext
  let R' : ℝ := R + 1 / 2
  have hR' : 0 ≤ R' := by dsimp only [R']; linarith
  let K : Set (Vec d) := Metric.closedBall 0 R'
  let x₀ : Vec d := (R + 1) • basisVec ⟨0, hd⟩
  have hx₀_norm : ‖x₀‖ = R + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_basisVec, mul_one]
  have hdist_lower : ∀ y ∈ K, (1 / 2 : ℝ) ≤ ‖y - x₀‖ := fun y hy ↦ by
    have hy_le : ‖y‖ ≤ R' := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
    have htri : ‖x₀‖ ≤ ‖y‖ + ‖y - x₀‖ := by
      simpa [sub_sub_cancel] using norm_sub_le y (y - x₀)
    dsimp only [R'] at hy_le; linarith
  have hdist_upper : ∀ y ∈ K, ‖y - x₀‖ ≤ 2 * R + 3 / 2 := fun y hy ↦ by
    have hy_le : ‖y‖ ≤ R' := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy
    have htri := (norm_sub_le y x₀).trans (add_le_add hy_le hx₀_norm.le)
    dsimp only [R'] at htri; linarith
  obtain ⟨⟨Mu, _, hMu_le⟩, ⟨Mdiv, _, hMdiv_le⟩⟩ :=
    exists_bounds_vel_and_div htHat hR' hu_cont hdiv_cont
  obtain ⟨γ, hγ, hcγ⟩ := exists_upper_bound_neg_div htHat hR' hdiv_cont
  let A : ℝ := 1 / (2 * ε)
  have hA : 0 < A := by positivity
  let C : ℝ := 2 * (d : ℝ) + Mu / ε
  let β : ℝ := (ε / 2) * C ^ 2 + Mdiv
  have hβ : 0 ≤ β := by positivity
  let φ : ℝ → Vec d → ℝ := fun t x ↦
    if t ≤ 0 then 0 else Real.exp (-A * ‖x - x₀‖ ^ 2 / t - β * t)
  have hφ_le_one : ∀ t x, φ t x ≤ 1 := fun t x ↦ by
    by_cases ht0 : t ≤ 0
    · simp [φ, ht0]
    · have htpos : 0 < t := not_le.mp ht0
      simp only [φ, ht0, ↓reduceIte, Real.exp_le_one_iff]
      have h1 : 0 ≤ A * ‖x - x₀‖ ^ 2 / t := by positivity
      have h2 : 0 ≤ β * t := mul_nonneg hβ htpos.le
      have hneg : -A * ‖x - x₀‖ ^ 2 / t = -(A * ‖x - x₀‖ ^ 2 / t) := by ring
      linarith
  let w : ℝ → Vec d → ℝ := fun t x ↦ ρmin * φ t x - ρ t x
  have hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 tHat ×ˢ K) :=
    (continuousOn_const.mul (barrier_contOn hA hβ hdist_lower)).sub
      (hρ_cont.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
  have hw_cd : ∀ t ∈ Set.Ioo 0 tHat, ∀ x ∈ interior K, ContDiffAt ℝ 2 (w t) x :=
    fun t ht x _ ↦ ((contDiffAt_const.mul (barrier_laplacian_eq (A := A) (β := β) ht.1 x₀ x).1).sub
      (hρ_cd t ht x))
  have hw_diff : ∀ t ∈ Set.Ioo 0 tHat, ∀ x ∈ interior K,
      DifferentiableAt ℝ (fun s ↦ w s x) t := fun t ht x _ ↦
    (((barrier_hasDerivAt_t (A := A) (β := β) ht.1 x₀ x).differentiableAt.const_mul ρmin).sub
      (hρ_diff t ht x))
  have hbound := TauCeti.PDE.le_exp_mul_mul_add_mul_of_le_parabolicBoundary
    (K := K) (T := tHat) (a := fun _ _ ↦ ε • (1 : Matrix (Fin d) (Fin d) ℝ))
    (b := fun t x ↦ -(u t x)) (c := fun t x ↦ -spaceDiv (u t) x) (u := w)
    (isCompact_closedBall 0 R') (fun _ _ _ _ ξ ↦ quadraticForm_smul_one_nonneg hε.le ξ)
    (fun t ht x hx ↦ hcγ t ht x hx) hγ le_rfl le_rfl hw_cont hw_cd hw_diff
    (fun t ht x hx ↦ barrier_subsolution_diff hε ht.1 hρmin (hdist_lower x (interior_subset hx))
      (hMu_le t ⟨ht.1.le, ht.2.le⟩ x (interior_subset hx))
      (hMdiv_le t ⟨ht.1.le, ht.2.le⟩ x (interior_subset hx))
      (hρ_cd t ht x) (hρ_diff t ht x) (hu_diff t ht x) (hpde t ht x))
    (fun x _ ↦ by
      simp only [w, φ, le_refl, ↓reduceIte, mul_zero, zero_sub, neg_nonpos]; exact hinit x)
    (fun t ht x hx ↦ by
      have hnorm : ‖x‖ = R' := by
        simpa [Metric.mem_sphere, dist_zero_right] using frontier_closedBall_subset_sphere hx
      have hgt : R < ‖x‖ := by dsimp only [R'] at hnorm; linarith
      simp only [w]
      rcases ht.1.eq_or_lt with h0 | hpos
      · subst h0; simp only [φ, le_refl, ↓reduceIte, mul_zero, zero_sub, neg_nonpos]; exact hinit x
      · nlinarith [exterior_ge_on_Ioc htHat hρ_cont hext_bound ⟨hpos, ht.2⟩ hgt, hφ_le_one t x])
  intro t ht
  let c : ℝ := ρmin * Real.exp (-A * (2 * R + 3 / 2) ^ 2 / t - β * t)
  have hc_pos : 0 < c := mul_pos hρmin (Real.exp_pos _)
  have hc_le_min : c ≤ ρmin := by
    have hexp_le : Real.exp (-A * (2 * R + 3 / 2) ^ 2 / t - β * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ A * (2 * R + 3 / 2) ^ 2 / t := by have ht0 := ht.1; positivity
      have h2 : 0 ≤ β * t := mul_nonneg hβ ht.1.le
      have hneg : -A * (2 * R + 3 / 2) ^ 2 / t = -(A * (2 * R + 3 / 2) ^ 2 / t) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hexp_le hρmin.le).trans_eq (mul_one _)
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  by_cases hxK : x ∈ K
  · have hw_le : w t x ≤ 0 := by simpa only [mul_zero, add_zero] using hbound ⟨ht.1.le, ht.2⟩ hxK
    have hφ_ge : Real.exp (-A * (2 * R + 3 / 2) ^ 2 / t - β * t) ≤ φ t x := by
      have htnot : ¬ t ≤ 0 := not_le.mpr ht.1
      simp only [φ, htnot, ↓reduceIte, Real.exp_le_exp]
      have hsq : ‖x - x₀‖ ^ 2 ≤ (2 * R + 3 / 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdist_upper x hxK) 2
      have hdiv : A * ‖x - x₀‖ ^ 2 / t ≤ A * (2 * R + 3 / 2) ^ 2 / t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hA.le) ht.1.le
      have hneg1 : -A * ‖x - x₀‖ ^ 2 / t = -(A * ‖x - x₀‖ ^ 2 / t) := by ring
      have hneg2 : -A * (2 * R + 3 / 2) ^ 2 / t = -(A * (2 * R + 3 / 2) ^ 2 / t) := by ring
      linarith
    dsimp only [c, w] at hw_le ⊢
    nlinarith [mul_le_mul_of_nonneg_left hφ_ge hρmin.le]
  · have hgt : R < ‖x‖ := by
      have hn : R' < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
      dsimp only [R'] at hn; linarith
    exact hc_le_min.trans (exterior_ge_on_Ioc htHat hρ_cont hext_bound ht hgt)

/-- **Part B3: Strictly positive essential infimum on `(0, t̂]`.**
Under the hypotheses of `positivity_density_of_nonneg_initial`, the real-valued essential infimum
`TauCeti.PDE.essInfOnReal Set.univ (ρ t)` is strictly positive for every `t ∈ (0, t̂]`. -/
theorem essInfOnReal_pos_of_nonneg_initial {d : ℕ} (hd : 1 ≤ d) {ε tHat : ℝ} (hε : 0 < ε)
    (htHat : 0 < tHat) {ρ : ℝ → Vec d → ℝ} {u : ℝ → Vec d → Vec d}
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Set.Icc 0 tHat ×ˢ Set.univ))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 tHat ×ˢ Set.univ))
    (hdiv_cont : ContinuousOn (fun p : ℝ × Vec d ↦ spaceDiv (u p.1) p.2)
      (Set.Icc 0 tHat ×ˢ Set.univ))
    (hρ_cd : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, ContDiffAt ℝ 2 (ρ t) x)
    (hρ_diff : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_diff : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, DifferentiableAt ℝ (u t) x)
    (hpde : ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d,
      deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u t y) x = ε * Δ (ρ t) x)
    (hinit : ∀ x : Vec d, 0 ≤ ρ 0 x)
    (hext : ∃ ρmin > 0, ∃ R ≥ 0, ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, R < ‖x‖ → ρmin ≤ ρ t x) :
    ∀ t ∈ Set.Ioc 0 tHat, 0 < TauCeti.PDE.essInfOnReal Set.univ (ρ t) := by
  intro t ht
  obtain ⟨c, hc_pos, hc_le⟩ := positivity_density_of_nonneg_initial hd hε htHat hρ_cont hu_cont
    hdiv_cont hρ_cd hρ_diff hu_diff hpde hinit hext t ht
  have hvol : (volume (Set.univ : Set (Vec d))) ≠ 0 := by
    have hball := Metric.measure_ball_pos volume (0 : Vec d) one_pos
    exact (hball.trans_le (measure_mono (Set.subset_univ _))).ne'
  exact hc_pos.trans_le (TauCeti.PDE.le_essInfOnReal_of_ae_le hvol (Eventually.of_forall hc_le))

/-- **Part B4: Repaired global positivity of density.**
If `1 ≤ d`, `0 < ε`, `ρ` and `u` satisfy the classical regularity hypotheses and the monolithic
mass conservation PDE on `(0, ∞) × ℝ^d`, `0 ≤ ρ(·, 0)` initially, and exterior positivity holds on
`(0, t̂)` for every `t̂ > 0`, then `0 < TauCeti.PDE.essInfOnReal Set.univ (ρ t)` for all `t > 0`. -/
theorem positivity_density_global {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {ρ : ℝ → Vec d → ℝ} {u : ℝ → Vec d → Vec d}
    (hρ_cont : ContinuousOn (Function.uncurry ρ) (Set.Ici 0 ×ˢ Set.univ))
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ))
    (hdiv_cont : ContinuousOn (fun p : ℝ × Vec d ↦ spaceDiv (u p.1) p.2)
      (Set.Ici 0 ×ˢ Set.univ))
    (hρ_cd : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : Vec d, ContDiffAt ℝ 2 (ρ t) x)
    (hρ_diff : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : Vec d, DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_diff : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : Vec d, DifferentiableAt ℝ (u t) x)
    (hpde : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : Vec d,
      deriv (fun s ↦ ρ s x) t + spaceDiv (fun y ↦ ρ t y • u t y) x = ε * Δ (ρ t) x)
    (hinit : ∀ x : Vec d, 0 ≤ ρ 0 x)
    (hext : ∀ tHat > 0, ∃ ρmin > 0, ∃ R ≥ 0,
      ∀ t ∈ Set.Ioo 0 tHat, ∀ x : Vec d, R < ‖x‖ → ρmin ≤ ρ t x) :
    ∀ t > 0, 0 < TauCeti.PDE.essInfOnReal Set.univ (ρ t) := by
  intro t ht
  have hsub_cc : Set.Icc 0 t ×ˢ (Set.univ : Set (Vec d)) ⊆ Set.Ici 0 ×ˢ Set.univ :=
    Set.prod_mono Icc_subset_Ici_self le_rfl
  exact essInfOnReal_pos_of_nonneg_initial hd hε ht
    (hρ_cont.mono hsub_cc) (hu_cont.mono hsub_cc) (hdiv_cont.mono hsub_cc)
    (fun s hs x ↦ hρ_cd s hs.1 x) (fun s hs x ↦ hρ_diff s hs.1 x) (fun s hs x ↦ hu_diff s hs.1 x)
    (fun s hs x ↦ hpde s hs.1 x) hinit (hext t ht) t ⟨ht, le_rfl⟩

/-! ### Non-vacuity witness for the repaired positivity theorem -/

/-- Non-vacuity witness density in 1D:
`ρ(t, x) = 1 - (1 + 4 t)^(-1/2) exp(-(x₀ - t)² / (1 + 4 t))`, which vanishes at `(0, 0)`,
is nonnegative at `t = 0`, and satisfies the advected heat equation with unit velocity. -/
def positivityWitnessDensity (t : ℝ) (x : Vec 1) : ℝ :=
  1 - (1 + 4 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x 0 - t) ^ 2 / (1 + 4 * t))

/-- Definitional unfolding of `positivityWitnessDensity`. -/
theorem positivityWitnessDensity_def (t : ℝ) (x : Vec 1) :
    positivityWitnessDensity t x =
      1 - (1 + 4 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x 0 - t) ^ 2 / (1 + 4 * t)) := rfl

/-- Non-vacuity witness velocity field `u(t, x) = e₀` in 1D. -/
def positivityWitnessVelocity (_ : ℝ) (_ : Vec 1) : Vec 1 := basisVec 0

/-- Definitional unfolding of `positivityWitnessVelocity`. -/
theorem positivityWitnessVelocity_def (t : ℝ) (x : Vec 1) :
    positivityWitnessVelocity t x = basisVec 0 := rfl

/-- The witness `(positivityWitnessDensity, positivityWitnessVelocity)` vanishes at `(0, 0)`,
is nonnegative at `t = 0`, and solves the mass conservation PDE `∂_t ρ + ∇ ⋅ (ρ u) = Δ ρ`
globally on `(0, ∞) × ℝ`. -/
theorem positivityWitness_satisfies_pde :
    positivityWitnessDensity 0 0 = 0 ∧
    (∀ x : Vec 1, 0 ≤ positivityWitnessDensity 0 x) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x : Vec 1,
      deriv (fun s ↦ positivityWitnessDensity s x) t +
        spaceDiv (fun y ↦ positivityWitnessDensity t y • positivityWitnessVelocity t y) x =
        1 * Δ (positivityWitnessDensity t) x) := by
  have h00 : positivityWitnessDensity 0 0 = 0 := by simp [positivityWitnessDensity_def]
  have hinit : ∀ x : Vec 1, 0 ≤ positivityWitnessDensity 0 x := fun x ↦ by
    simp only [positivityWitnessDensity_def, mul_zero, add_zero, Real.one_rpow, one_mul,
      sub_zero, div_one, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  refine ⟨h00, hinit, fun t ht x ↦ ?_⟩
  have hτ : 0 < 1 + 4 * t := by linarith [Set.mem_Ioi.mp ht]
  let wDerivT := (1 + 4 * t) ^ (-(3 / 2 : ℝ)) *
    (2 - 2 * (x 0 - t) - 4 * (x 0 - t) ^ 2 * (1 + 4 * t)⁻¹) *
    Real.exp (-(x 0 - t) ^ 2 / (1 + 4 * t))
  have hrpow_eq : (1 + 4 * t) ^ (-(3 / 2 : ℝ)) = (1 + 4 * t) ^ (-(1 / 2 : ℝ)) * (1 + 4 * t)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hτ]; norm_num
  have hdt : HasDerivAt (fun s ↦ positivityWitnessDensity s x) wDerivT t := by
    have hr : HasDerivAt (fun s ↦ (1 + 4 * s) ^ (-(1 / 2 : ℝ)))
        (-2 * (1 + 4 * t) ^ (-(3 / 2 : ℝ))) t := by
      refine (hasDerivAt_one_add_four_mul_rpow (-(1 / 2 : ℝ)) hτ).congr_deriv ?_; ring_nf
    have hsq : HasDerivAt (fun s : ℝ ↦ -(x 0 - s) ^ 2) (2 * (x 0 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ x 0 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (x 0)
      exact ((hlin.pow 2).neg.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply, Pi.pow_apply])
    have harg : HasDerivAt (fun s : ℝ ↦ -(x 0 - s) ^ 2 * (1 + 4 * s)⁻¹)
        (2 * (x 0 - t) * (1 + 4 * t)⁻¹ + 4 * (x 0 - t) ^ 2 * (1 + 4 * t)⁻¹ ^ 2) t :=
      ((hsq.mul (hasDerivAt_one_add_four_mul_inv hτ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(x 0 - s) ^ 2 * (1 + 4 * s)⁻¹))
        ((2 * (x 0 - t) * (1 + 4 * t)⁻¹ + 4 * (x 0 - t) ^ 2 * (1 + 4 * t)⁻¹ ^ 2) *
          Real.exp (-(x 0 - t) ^ 2 * (1 + 4 * t)⁻¹)) t := by
      refine harg.exp.congr_deriv ?_; ring
    refine (((hr.mul hexp).const_sub 1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [positivityWitnessDensity_def, Pi.mul_apply, div_eq_mul_inv])).congr_deriv ?_
    simp only [wDerivT]; rw [hrpow_eq]; simp only [div_eq_mul_inv]; ring
  let f : ℝ → ℝ := fun z ↦ 1 - (1 + 4 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z - t) ^ 2 / (1 + 4 * t))
  let f' : ℝ → ℝ := fun z ↦
    2 * (z - t) * (1 + 4 * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-(z - t) ^ 2 / (1 + 4 * t))
  have hf_deriv : ∀ z : ℝ, HasDerivAt f (f' z) z := fun z ↦ by
    refine (((hasDerivAt_exp_neg_sq_mul (1 + 4 * t)⁻¹ t z).const_mul
      ((1 + 4 * t) ^ (-(1 / 2 : ℝ)))).const_sub 1 |>.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp only [f, div_eq_mul_inv])).congr_deriv ?_
    simp only [f']; rw [hrpow_eq]; simp only [div_eq_mul_inv]; ring
  have hf'_deriv : HasDerivAt f'
      ((1 + 4 * t) ^ (-(3 / 2 : ℝ)) * (2 - 4 * (x 0 - t) ^ 2 * (1 + 4 * t)⁻¹) *
        Real.exp (-(x 0 - t) ^ 2 / (1 + 4 * t))) (x 0) := by
    have hlin : HasDerivAt (fun w ↦ 2 * (w - t) * (1 + 4 * t) ^ (-(3 / 2 : ℝ)))
        (2 * (1 + 4 * t) ^ (-(3 / 2 : ℝ))) (x 0) := by
      have hl : HasDerivAt (fun w ↦ w - t) 1 (x 0) := by
        simpa using (hasDerivAt_id (x 0)).sub_const t
      exact ((hl.const_mul 2).mul_const ((1 + 4 * t) ^ (-(3 / 2 : ℝ)))).congr_deriv (by ring)
    refine ((hlin.mul (hasDerivAt_exp_neg_sq_mul (1 + 4 * t)⁻¹ t (x 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by
        simp only [f', Pi.mul_apply, div_eq_mul_inv])).congr_deriv ?_
    simp only [div_eq_mul_inv]; ring
  have hrho_eq : positivityWitnessDensity t = fun y : Vec 1 ↦ f (y 0) := by
    funext y; simp [positivityWitnessDensity_def, f]
  have hlap : Δ (positivityWitnessDensity t) x =
      (1 + 4 * t) ^ (-(3 / 2 : ℝ)) * (2 - 4 * (x 0 - t) ^ 2 * (1 + 4 * t)⁻¹) *
        Real.exp (-(x 0 - t) ^ 2 / (1 + 4 * t)) := by
    rw [hrho_eq]; exact laplacian_comp_coord0 hf_deriv hf'_deriv
  have hdiv_smul : spaceDiv (fun y ↦ positivityWitnessDensity t y •
      positivityWitnessVelocity t y) x = f' (x 0) := by
    have hdiff_rho : DifferentiableAt ℝ (positivityWitnessDensity t) x := by
      rw [hrho_eq]
      exact ((hf_deriv (x 0)).comp_hasFDerivAt x (hasFDerivAt_coord0 x)).differentiableAt
    have hu : positivityWitnessVelocity t = fun _ ↦ basisVec 0 :=
      funext fun y ↦ positivityWitnessVelocity_def t y
    rw [spaceDiv_smul_vec hdiff_rho (hu ▸ differentiableAt_const _), hu, spaceDiv_const, mul_zero,
      add_zero, ← hu, positivityWitnessVelocity_def, hrho_eq, ← spaceGrad_inner_eq_fderiv,
      spaceGrad_comp_coord0 (hf_deriv (x 0)), real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_basisVec, one_pow, mul_one]
  rw [hdt.deriv, hdiv_smul, hlap, one_mul]; simp only [wDerivT, f', div_eq_mul_inv]; ring

/-- Applying `positivity_density_global` to the non-vacuity witness `positivityWitnessDensity`
yields `0 < TauCeti.PDE.essInfOnReal Set.univ (positivityWitnessDensity t)` for all `t > 0`. -/
theorem positivityWitness_essInf_pos :
    ∀ t > 0, 0 < TauCeti.PDE.essInfOnReal Set.univ (positivityWitnessDensity t) := by
  obtain ⟨_, hinit, hpde⟩ := positivityWitness_satisfies_pde
  refine positivity_density_global (d := 1) le_rfl one_pos ?_ ?_ ?_ ?_ ?_ ?_ hpde hinit ?_
  · rw [show Function.uncurry positivityWitnessDensity = fun p : ℝ × Vec 1 ↦
        1 - (1 + 4 * p.1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.2 0 - p.1) ^ 2 / (1 + 4 * p.1)) from
      funext fun p ↦ positivityWitnessDensity_def p.1 p.2]
    intro p hp
    have hτ : 1 + 4 * p.1 ≠ 0 := by linarith [Set.mem_Ici.mp hp.1]
    have hp0 : Continuous (fun q : ℝ × Vec 1 ↦ q.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
    exact ContinuousAt.continuousWithinAt <| continuousAt_const.sub <| ContinuousAt.mul
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_fst)).rpow_const (Or.inl hτ))
      (Real.continuous_exp.continuousAt.comp <| ContinuousAt.div
        ((hp0.sub continuous_fst).pow 2).neg.continuousAt
        (continuousAt_const.add (continuousAt_const.mul continuousAt_fst)) hτ)
  · rw [show Function.uncurry positivityWitnessVelocity = fun _ : ℝ × Vec 1 ↦ basisVec 0 from
      funext fun p ↦ positivityWitnessVelocity_def p.1 p.2]
    exact continuousOn_const
  · rw [show (fun p : ℝ × Vec 1 ↦ spaceDiv (positivityWitnessVelocity p.1) p.2) = fun _ ↦ 0 from
      funext fun p ↦ by
        rw [show positivityWitnessVelocity p.1 = fun _ ↦ basisVec 0 from
          funext fun y ↦ positivityWitnessVelocity_def p.1 y, spaceDiv_const]]
    exact continuousOn_const
  · intro t _ x
    rw [show positivityWitnessDensity t = fun y : Vec 1 ↦ 1 - (1 + 4 * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(y 0 - t) ^ 2 / (1 + 4 * t)) from
      funext fun y ↦ positivityWitnessDensity_def t y]
    have hP0 : ContDiff ℝ 2 (fun y : Vec 1 ↦ y 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff
    exact (contDiff_const.sub (contDiff_const.mul
      ((((hP0.sub contDiff_const).pow 2).neg).div_const _).exp)).contDiffAt
  · intro t ht x
    have hτ : 0 < 1 + 4 * t := by linarith [Set.mem_Ioi.mp ht]
    rw [show (fun s ↦ positivityWitnessDensity s x) = fun s ↦ 1 - (1 + 4 * s) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x 0 - s) ^ 2 / (1 + 4 * s)) from
      funext fun s ↦ positivityWitnessDensity_def s x]
    exact (differentiableAt_const _).sub <|
      (hasDerivAt_one_add_four_mul_rpow (-(1 / 2 : ℝ)) hτ).differentiableAt.mul <|
        DifferentiableAt.exp (DifferentiableAt.div
          (((differentiableAt_const _).sub differentiableAt_id).pow 2 |>.neg)
          ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
          hτ.ne')
  · intro t _ x
    rw [show positivityWitnessVelocity t = fun _ ↦ basisVec 0 from
      funext fun y ↦ positivityWitnessVelocity_def t y]
    exact differentiableAt_const _
  · intro tHat htHat
    refine ⟨1 - Real.exp (-1 / (1 + 4 * tHat)), ?_, tHat + 1, by linarith, fun t ht x hx ↦ ?_⟩
    · have hlt : -1 / (1 + 4 * tHat) < 0 := by rw [neg_div, neg_lt_zero]; positivity
      linarith [Real.exp_lt_one_iff.mpr hlt]
    · rw [vec1_norm_eq_abs] at hx
      have hdiff : 1 < |x 0 - t| := by
        have htri := abs_sub_abs_le_abs_sub (x 0) t; rw [abs_of_pos ht.1] at htri; linarith [ht.2]
      have hsq : 1 < (x 0 - t) ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith) hdiff
      have hexp_le : Real.exp (-(x 0 - t) ^ 2 / (1 + 4 * t)) ≤ Real.exp (-1 / (1 + 4 * tHat)) := by
        rw [Real.exp_le_exp]
        have h1 : -(x 0 - t) ^ 2 / (1 + 4 * t) ≤ -1 / (1 + 4 * t) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith [ht.1])
        have h2 : -1 / (1 + 4 * t) ≤ -1 / (1 + 4 * tHat) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le (by linarith [ht.1]) (by linarith [ht.2])
        exact h1.trans h2
      have hrpow_le : (1 + 4 * t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by norm_num)
      have hprod : (1 + 4 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x 0 - t) ^ 2 / (1 + 4 * t)) ≤
          Real.exp (-1 / (1 + 4 * tHat)) :=
        (mul_le_of_le_one_left (Real.exp_pos _).le hrpow_le).trans hexp_le
      rw [positivityWitnessDensity_def]; linarith

end Papers.arxiv_2206_09568

end
