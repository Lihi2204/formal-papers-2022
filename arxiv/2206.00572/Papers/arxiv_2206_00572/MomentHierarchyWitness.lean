module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.GaussianMomentClosure
public import PaperLib.Analysis.KineticTransport.GaussianMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DvdmCore
public import Papers.arxiv_2206_00572.MomentHierarchy
public import Papers.arxiv_2206_00572.Transport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Spatially Inhomogeneous Joint Witness for Moment Evolution and Closed-EQMOM PDE

This module proves `dvdmEqmom_moment_pde_witness`, jointly instantiating
`dvdmBgk_moment_evolution` and `dvdmEqmom_closed_pde` on spatially inhomogeneous `D = 2`,
`Dx = 1`, `N = 3` DVDM-BGK solutions with strictly nonzero temporal and spatial flux
derivatives at `(t, x) = (0, 0)`.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

private lemma integrable_abs_pow_mul_exp_neg_half_mom (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * Real.exp (-(ξ ^ 2 / 2))) := by
  have heq : (fun ξ : ℝ ↦ |ξ| ^ k * Real.exp (-(ξ ^ 2 / 2))) =
      fun ξ ↦ √(2 * Real.pi) * (|ξ| ^ k * gaussianPDFReal 0 1 ξ) := by
    ext ξ; rw [gaussianPDFReal_def]
    have hsq : √(2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    push_cast; field_simp [hsq]; simp
  have hint : Integrable (fun ξ : ℝ ↦ |ξ| ^ k * gaussianPDFReal 0 1 ξ) := by
    refine (KineticTransport.integrable_pow_mul_gaussianPDFReal 0 one_ne_zero k).norm.congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (gaussianPDFReal_pos 0 1 ξ one_ne_zero)]
  rw [heq]; exact hint.const_mul _

private lemma integrable_smul_elemMoment_mom {D N : ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) {g : Fin N → ℝ → ℝ}
    (hg0 : ∀ m, Integrable (g m)) (hg1 : ∀ m, Integrable (fun ξ ↦ ξ * g m ξ))
    (hg2 : ∀ m, Integrable (fun ξ ↦ ξ ^ 2 * g m ξ)) (m : Fin N) :
    Integrable (fun ξ : ℝ ↦ g m ξ • dvdmElemMoment l m ξ) := by
  have h2 : Integrable (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * g m ξ) :=
    ((hg2 m).div_const 2).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
  refine ((dvdmSplitCLE D).symm.toContinuousLinearMap.integrable_comp
    ((hg0 m).prodMk (((hg1 m).smul_const (l m)).prodMk h2))).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  apply dvdm_ext <;> simp [dvdmElemMoment_def, smul_smul, mul_comm]

private noncomputable def momDir : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, -(EuclideanSpace.single 0 1), EuclideanSpace.single 1 1]

private lemma isDvdmDirectionSet_momDir : IsDvdmDirectionSet momDir := by
  refine ⟨fun m ↦ ?_, fun η hη ↦ ?_⟩
  · fin_cases m <;> simp [momDir]
  · ext i; fin_cases i
    · simpa [momDir, EuclideanSpace.inner_single_left] using hη 0
    · simpa [momDir, EuclideanSpace.inner_single_left] using hη 2

private noncomputable def momE0 (ξ : ℝ) : ℝ := Real.exp (-(ξ ^ 2 / 2))

private lemma momE0_pos (ξ : ℝ) : 0 < momE0 ξ := Real.exp_pos _

private noncomputable def momG0 (ξ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-((ξ - 1) ^ 2 + ξ ^ 2 / 2))

private lemma momG0_pos (ξ : ℝ) : 0 < momG0 ξ := by
  dsimp only [momG0]; positivity

private lemma momG0_le_E0 (ξ : ℝ) : momG0 ξ ≤ momE0 ξ := by
  have he : Real.exp (-((ξ - 1) ^ 2 + ξ ^ 2 / 2)) ≤ Real.exp (-(ξ ^ 2 / 2)) :=
    Real.exp_le_exp.mpr (by linarith [sq_nonneg (ξ - 1)])
  dsimp only [momG0, momE0]; linarith [Real.exp_pos (-(ξ ^ 2 / 2))]

private lemma momE0_as_gauss (ξ : ℝ) :
    momE0 ξ = Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 ξ := by
  rw [gaussianPDFReal_def]
  have hsq : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  push_cast; dsimp [momE0]; field_simp [hsq]; simp

private noncomputable def momF1 (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => momE0 ξ + Real.exp (-t) * Real.sin (x 0 - t * ξ) * momG0 ξ
  | ⟨1, _⟩ => momE0 ξ - Real.exp (-t) * Real.sin (x 0 + t * ξ) * momG0 (-ξ)
  | ⟨2, _⟩ => momE0 ξ

private noncomputable def momDt1 (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ =>
      (-Real.exp (-t) * Real.sin (x 0 - t * ξ) -
        Real.exp (-t) * (ξ * Real.cos (x 0 - t * ξ))) * momG0 ξ
  | ⟨1, _⟩ =>
      (Real.exp (-t) * Real.sin (x 0 + t * ξ) -
        Real.exp (-t) * (ξ * Real.cos (x 0 + t * ξ))) * momG0 (-ξ)
  | ⟨2, _⟩ => 0

private noncomputable def momDx1 (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => Real.exp (-t) * Real.cos (x 0 - t * ξ) * momG0 ξ
  | ⟨1, _⟩ => -(Real.exp (-t) * Real.cos (x 0 + t * ξ) * momG0 (-ξ))
  | ⟨2, _⟩ => 0

private noncomputable def momF2 (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => (1 + (1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 - t * ξ)) * momE0 ξ
  | ⟨1, _⟩ => (1 - (1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 + t * ξ)) * momE0 ξ
  | ⟨2, _⟩ => momE0 ξ

private noncomputable def momDt2 (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => (-(1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 - t * ξ) -
      (1 / 2 : ℝ) * Real.exp (-t) * (ξ * Real.cos (y 0 + Real.pi / 4 - t * ξ))) * momE0 ξ
  | ⟨1, _⟩ => ((1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 + t * ξ) -
      (1 / 2 : ℝ) * Real.exp (-t) * (ξ * Real.cos (y 0 + Real.pi / 4 + t * ξ))) * momE0 ξ
  | ⟨2, _⟩ => 0

private noncomputable def momDx2 (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (ξ : ℝ) : ℝ :=
  match m with
  | ⟨0, _⟩ => ((1 / 2 : ℝ) * Real.exp (-t) * Real.cos (y 0 + Real.pi / 4 - t * ξ)) * momE0 ξ
  | ⟨1, _⟩ => (-((1 / 2 : ℝ) * Real.exp (-t) * Real.cos (y 0 + Real.pi / 4 + t * ξ))) * momE0 ξ
  | ⟨2, _⟩ => 0

/-- **Joint moment-evolution and closed-EQMOM PDE witness (`dvdmEqmom_moment_pde_witness`)**:
simultaneously instantiates both:
1. `dvdmBgk_moment_evolution` on a spatially inhomogeneous `D = 2, Dx = 1, N = 3` DVDM-BGK
   solution `f` whose first directional moment `M_{0,1}(t, x)` has strictly nonzero temporal
   derivative and strictly nonzero spatial flux derivative at `(t, x) = (0, 0)`; and
2. `dvdmEqmom_closed_pde` on a spatially inhomogeneous `D = 2, Dx = 1, N = 3` `n = 1` Gaussian-EQMOM
   solution `f2` whose moments at `t = 0` satisfy `M_{0, 3} = Reconstruct(M_{0, 0}, M_{0, 1},
   M_{0, 2})` identically on `𝓝 0` with strictly nonzero temporal and spatial derivatives. -/
theorem dvdmEqmom_moment_pde_witness :
    (∃ (l : Fin 3 → EuclideanSpace ℝ (Fin 2))
       (f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
       (α : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 + 2))),
       IsDvdmDirectionSet l ∧
       IsDvdmBgkSolution (by decide : 1 ≤ 2) l 1 f α ∧
       (deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ f m' s 0 ξ') 0 1) 0 ≠ 0) ∧
       (fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' 0 y ξ') 0 2) 0
         (dvdmSpatialProj (by decide : 1 ≤ 2) (l 0)) ≠ 0) ∧
       (deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ f m' s 0 ξ') 0 1) 0 +
           fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' 0 y ξ') 0 2) 0
             (dvdmSpatialProj (by decide : 1 ≤ 2) (l 0)) =
         (1 / (1 : ℝ)) *
           (dvdmDirDensity l (α 0 0) 0 *
               KineticTransport.gaussianMoment 1 (dvdmDirVel l (α 0 0) 0)
                 (dvdmSigmaSq (α 0 0)) -
             dvdmDirMoment (fun m' ξ' ↦ f m' 0 0 ξ') 0 1))) ∧
    (∃ (l : Fin 3 → EuclideanSpace ℝ (Fin 2))
       (f : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
       (α : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 + 2)))
       (w0 v0 : Fin 1 → ℝ) (ϑ0 : ℝ),
       IsDvdmDirectionSet l ∧
       IsDvdmBgkSolution (by decide : 1 ≤ 2) l 1 f α ∧
       KineticTransport.IsGaussianEqmomParam w0 v0 ϑ0 ∧
       (deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ f m' s 0 ξ') 0 2) 0 ≠ 0) ∧
       (fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' 0 y ξ') 0 2) 0
         (dvdmSpatialProj (by decide : 1 ≤ 2) (l 0)) ≠ 0) ∧
       (deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ f m' s 0 ξ') 0 2) 0 +
           ∑ j : Fin 3,
             KineticTransport.gaussianEqmomClosureCoeff w0 v0 ϑ0 j *
               fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ f m' 0 y ξ') 0 j.1) 0
                 (dvdmSpatialProj (by decide : 1 ≤ 2) (l 0)) =
         (1 / (1 : ℝ)) *
           (dvdmDirDensity l (α 0 0) 0 *
               KineticTransport.gaussianMoment 2 (dvdmDirVel l (α 0 0) 0)
                 (dvdmSigmaSq (α 0 0)) -
             dvdmDirMoment (fun m' ξ' ↦ f m' 0 0 ξ') 0 2))) := by
  let l := momDir
  have hDx : 1 ≤ 2 := by decide
  have hl : IsDvdmDirectionSet l := isDvdmDirectionSet_momDir
  let α₀ : EuclideanSpace ℝ (Fin (2 + 2)) := dvdmPack 0 0 (-1)
  have hα₀ : α₀ ∈ dvdmDomain := by rw [mem_dvdmDomain_iff]; simp [α₀]
  let α : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (2 + 2)) := fun _ _ ↦ α₀
  have hE₀_eq : ∀ m ξ, dvdmExpEquil l α₀ m ξ = momE0 ξ := fun m ξ ↦ by
    simp [dvdmExpEquil_apply, inner_dvdmElemMoment, α₀, momE0]
  have hf_cont : ∀ m t x, Continuous (fun ξ ↦ momF1 m t x ξ) := fun m t x ↦ by
    fin_cases m <;> dsimp only [momF1, momE0, momG0] <;> fun_prop
  have hdt_cont : ∀ m t x, Continuous (fun ξ ↦ momDt1 m t x ξ) := fun m t x ↦ by
    fin_cases m <;> dsimp only [momDt1, momG0] <;> fun_prop
  have hdx_cont : ∀ m t x, Continuous (fun ξ ↦ momDx1 m t x ξ) := fun m t x ↦ by
    fin_cases m <;> dsimp only [momDx1, momG0] <;> fun_prop
  have hf_deriv_t : ∀ m t x ξ, HasDerivAt (fun s ↦ momF1 m s x ξ) (momDt1 m t x ξ) t := by
    intro m t x ξ; fin_cases m
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have ha : HasDerivAt (fun s : ℝ ↦ x 0 - s * ξ) (-ξ) t :=
        ((hasDerivAt_const t (x 0)).sub ((hasDerivAt_id t).mul_const ξ)).congr_deriv (by ring)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (x 0 - s * ξ))
          (Real.cos (x 0 - t * ξ) * (-ξ)) t := (Real.hasDerivAt_sin _).comp t ha
      refine ((hasDerivAt_const t (momE0 ξ)).add
        ((hexp.mul hsin).mul_const (momG0 ξ))).congr_deriv ?_
      dsimp only [momDt1]; ring
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have ha : HasDerivAt (fun s : ℝ ↦ x 0 + s * ξ) ξ t :=
        ((hasDerivAt_const t (x 0)).add ((hasDerivAt_id t).mul_const ξ)).congr_deriv (by ring)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (x 0 + s * ξ))
          (Real.cos (x 0 + t * ξ) * ξ) t := (Real.hasDerivAt_sin _).comp t ha
      refine ((hasDerivAt_const t (momE0 ξ)).sub
        ((hexp.mul hsin).mul_const (momG0 (-ξ)))).congr_deriv ?_
      dsimp only [momDt1]; ring
    · simpa [momF1, momDt1] using hasDerivAt_const t (momE0 ξ)
  have hf_fderiv_x : ∀ m t x ξ,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ momF1 m t y ξ)
        (momDx1 m t x ξ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
    intro m t x ξ
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) p0 x := p0.hasFDerivAt
    fin_cases m
    · have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0 - t * ξ))
          (Real.cos (x 0 - t * ξ) • p0) x := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (x 0 - t * ξ)).comp_hasFDerivAt x (hp0.sub_const (t * ξ))
      refine ((hasFDerivAt_const (momE0 ξ) x).add
        ((hsin.const_mul (Real.exp (-t))).mul_const (momG0 ξ))).congr_fderiv ?_
      ext v; simp [p0, momDx1]; ring
    · have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (y 0 + t * ξ))
          (Real.cos (x 0 + t * ξ) • p0) x := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (x 0 + t * ξ)).comp_hasFDerivAt x (hp0.add_const (t * ξ))
      refine ((hasFDerivAt_const (momE0 ξ) x).sub
        ((hsin.const_mul (Real.exp (-t))).mul_const (momG0 (-ξ)))).congr_fderiv ?_
      ext v; simp [p0, momDx1]; ring
    · rw [show (fun y ↦ momF1 ((fun i ↦ i) ⟨2, by omega⟩) t y ξ) = fun _ ↦ momE0 ξ from rfl,
        show momDx1 ((fun i ↦ i) ⟨2, by omega⟩) t x ξ = 0 from rfl, zero_smul]
      exact hasFDerivAt_const (momE0 ξ) x
  have hf_pow_int : ∀ (m : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      Integrable (fun ξ : ℝ ↦ ξ ^ k * momF1 m t x ξ) := fun m t x k ↦ by
    have hm : AEStronglyMeasurable (fun ξ ↦ ξ ^ k * momF1 m t x ξ) volume :=
      ((continuous_pow k).mul (hf_cont m t x)).aestronglyMeasurable
    have hbd : ∀ ξ, |momF1 m t x ξ| ≤ (1 + Real.exp (-t)) * momE0 ξ := fun ξ ↦ by
      fin_cases m
      · dsimp only [momF1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by dsimp [momE0]; positivity), abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (momG0_pos ξ)]
        have h1 : Real.exp (-t) * |Real.sin (x 0 - t * ξ)| * momG0 ξ ≤
            Real.exp (-t) * momE0 ξ :=
          calc Real.exp (-t) * |Real.sin (x 0 - t * ξ)| * momG0 ξ
              ≤ (Real.exp (-t) * 1) * momE0 ξ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
                  (momG0_le_E0 ξ) (momG0_pos ξ).le (by positivity)
            _ = Real.exp (-t) * momE0 ξ := by ring
        linarith
      · dsimp only [momF1]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (by dsimp [momE0]; positivity), abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (momG0_pos (-ξ))]
        have hge : momG0 (-ξ) ≤ momE0 ξ := by simpa [momE0] using momG0_le_E0 (-ξ)
        have h1 : Real.exp (-t) * |Real.sin (x 0 + t * ξ)| * momG0 (-ξ) ≤
            Real.exp (-t) * momE0 ξ :=
          calc Real.exp (-t) * |Real.sin (x 0 + t * ξ)| * momG0 (-ξ)
              ≤ (Real.exp (-t) * 1) * momE0 ξ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
                  hge (momG0_pos (-ξ)).le (by positivity)
            _ = Real.exp (-t) * momE0 ξ := by ring
        linarith
      · dsimp only [momF1]
        rw [abs_of_pos (by dsimp [momE0]; positivity)]
        nlinarith [Real.exp_pos (-t), show 0 < momE0 ξ by dsimp [momE0]; positivity]
    refine ((integrable_abs_pow_mul_exp_neg_half_mom k).const_mul (1 + Real.exp (-t))).mono' hm
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |ξ| ^ k * |momF1 m t x ξ| ≤ |ξ| ^ k * ((1 + Real.exp (-t)) * momE0 ξ) :=
          mul_le_mul_of_nonneg_left (hbd ξ) (by positivity)
      _ = (1 + Real.exp (-t)) * (|ξ| ^ k * Real.exp (-(ξ ^ 2 / 2))) := by dsimp [momE0]; ring
  have hf_mom : ∀ t x m, Integrable (fun ξ : ℝ ↦ momF1 m t x ξ • dvdmElemMoment l m ξ) :=
    fun t x m ↦ integrable_smul_elemMoment_mom l
      (fun m' ↦ by simpa using hf_pow_int m' t x 0)
      (fun m' ↦ by simpa [pow_one] using hf_pow_int m' t x 1)
      (fun m' ↦ hf_pow_int m' t x 2) m
  have hmacro_eq : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      dvdmMacroVec l (fun m ξ ↦ dvdmExpEquil l (α t x) m ξ) =
        dvdmMacroVec l (fun m ξ ↦ momF1 m t x ξ) := fun t x ↦ by
    have hsymm : ∀ ξ, momF1 0 t x ξ + momF1 1 t x (-ξ) = 2 * momE0 ξ := fun ξ ↦ by
      simp only [momF1, momE0, momG0]
      rw [show (- -ξ - 1) ^ 2 = (ξ - 1) ^ 2 by ring, show (-ξ) ^ 2 / 2 = ξ ^ 2 / 2 by ring,
        show (- -ξ) ^ 2 / 2 = ξ ^ 2 / 2 by ring, show x 0 + t * (-ξ) = x 0 - t * ξ by ring]
      ring
    have h_pair : ∀ k : ℕ,
        (∫ ξ : ℝ, ξ ^ k * momF1 0 t x ξ) + (-1 : ℝ) ^ k * (∫ ξ : ℝ, ξ ^ k * momF1 1 t x ξ) =
          2 * (∫ ξ : ℝ, ξ ^ k * momE0 ξ) := fun k ↦ by
      have hneg_sub : (∫ ξ : ℝ, ξ ^ k * momF1 1 t x ξ) =
          (-1 : ℝ) ^ k * ∫ ξ : ℝ, ξ ^ k * momF1 1 t x (-ξ) := by
        rw [← integral_neg_eq_self (fun ξ ↦ ξ ^ k * momF1 1 t x ξ),
          show (fun ξ : ℝ ↦ (-ξ) ^ k * momF1 1 t x (-ξ)) =
            fun ξ ↦ (-1 : ℝ) ^ k * (ξ ^ k * momF1 1 t x (-ξ)) from funext fun ξ ↦ by
              rw [neg_pow]; ring, integral_const_mul]
      have hneg1_int : Integrable (fun ξ ↦ ξ ^ k * momF1 1 t x (-ξ)) := by
        refine (((hf_pow_int 1 t x k).comp_neg).const_mul ((-1 : ℝ) ^ k)).congr
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [Function.comp_def]
        calc (-1 : ℝ) ^ k * ((-ξ) ^ k * momF1 1 t x (-ξ))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (ξ ^ k * momF1 1 t x (-ξ)) := by
              rw [neg_pow]; ring
          _ = ξ ^ k * momF1 1 t x (-ξ) := by
              rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
      rw [hneg_sub, ← mul_assoc, ← mul_pow, show ((-1 : ℝ) * -1) = 1 by norm_num, one_pow,
        one_mul, ← integral_add (hf_pow_int 0 t x k) hneg1_int]
      have hpt : (fun ξ : ℝ ↦ ξ ^ k * momF1 0 t x ξ + ξ ^ k * momF1 1 t x (-ξ)) =
          fun ξ ↦ 2 * (ξ ^ k * momE0 ξ) := by
        ext ξ; calc ξ ^ k * momF1 0 t x ξ + ξ ^ k * momF1 1 t x (-ξ)
            = ξ ^ k * (momF1 0 t x ξ + momF1 1 t x (-ξ)) := by ring
          _ = 2 * (ξ ^ k * momE0 ξ) := by rw [hsymm ξ]; ring
      rw [hpt, integral_const_mul]
    have hE_mom : ∀ m, Integrable (fun ξ ↦ dvdmExpEquil l α₀ m ξ • dvdmElemMoment l m ξ) :=
      fun m ↦ integrable_dvdmExpEquil_smul_moment l hα₀ m
    refine dvdm_ext ?_ ?_ ?_
    · rw [dvdmHead_dvdmMacroVec l hE_mom, dvdmHead_dvdmMacroVec l (hf_mom t x),
        dvdmBracket_apply, dvdmBracket_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      have hp0 := h_pair 0; simp only [pow_zero, one_mul, Fin.isValue] at hp0
      simp only [Fin.isValue, hE₀_eq, show (fun ξ ↦ momF1 2 t x ξ) = momE0 from rfl]; linarith
    · rw [dvdmMid_dvdmMacroVec l hE_mom, dvdmMid_dvdmMacroVec l (hf_mom t x),
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hp1 := h_pair 1; simp only [pow_one, Fin.isValue] at hp1
      have hl1 : l 1 = -(l 0) := by ext i; fin_cases i <;> simp [l, momDir]
      have hm_eq : ∀ m : Fin 3, (∫ ξ : ℝ, ξ * dvdmExpEquil l α₀ m ξ) = 0 := fun m ↦ by
        rw [integral_mul_dvdmExpEquil l hα₀ m, dvdmDirVel_def]; simp [α₀]
      have h_odd_E0 : (∫ ξ : ℝ, ξ * momE0 ξ) = 0 := by
        have hm2 := hm_eq 2
        rw [show (fun ξ : ℝ ↦ ξ * dvdmExpEquil l α₀ 2 ξ) = fun ξ ↦ ξ * momE0 ξ from
          funext fun ξ ↦ by rw [hE₀_eq 2 ξ]] at hm2
        exact hm2
      have h2_zero : (∫ ξ : ℝ, ξ * momF1 2 t x ξ) • l 2 = 0 := by
        rw [show (fun ξ : ℝ ↦ ξ * momF1 2 t x ξ) = fun ξ ↦ ξ * momE0 ξ from rfl, h_odd_E0,
          zero_smul]
      have hcomb : (∫ ξ : ℝ, ξ * momF1 0 t x ξ) • l 0 + (∫ ξ : ℝ, ξ * momF1 1 t x ξ) • l 1 =
          ((∫ ξ : ℝ, ξ * momF1 0 t x ξ) + (-1 : ℝ) * (∫ ξ : ℝ, ξ * momF1 1 t x ξ)) • l 0 := by
        rw [hl1, smul_neg]; module
      simp only [Fin.isValue, hm_eq 0, hm_eq 1, hm_eq 2, zero_smul, add_zero]
      rw [h2_zero, add_zero, hcomb, hp1, h_odd_E0, mul_zero, zero_smul]
    · rw [dvdmLast_dvdmMacroVec l hE_mom, dvdmLast_dvdmMacroVec l (hf_mom t x),
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hp2 := h_pair 2; simp only [neg_one_sq, one_mul, Fin.isValue] at hp2
      have hdiv : ∀ g : ℝ → ℝ, (∫ ξ : ℝ, (ξ ^ 2 / 2) * g ξ) = (∫ ξ : ℝ, ξ ^ 2 * g ξ) / 2 :=
        fun g ↦ by
          rw [show (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * g ξ) = fun ξ ↦ (ξ ^ 2 * g ξ) / 2 from
            funext fun _ ↦ by ring, integral_div]
      simp only [Fin.isValue, hdiv, hE₀_eq, show (fun ξ ↦ momF1 2 t x ξ) = momE0 from rfl]; linarith
  have hsol : IsDvdmBgkSolution hDx l 1 momF1 α :=
    { pos_tau := one_pos
      mem_domain := fun _ _ _ ↦ hα₀
      integrable_moment := fun t _ x m ↦ hf_mom t x m
      macroVec_eq := fun t _ x ↦ hmacro_eq t x
      differentiableAt := fun t _ x ξ m ↦ by
        have hp2 : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable.comp differentiable_snd
        fin_cases m
        · exact ((((differentiable_fst.neg).exp).mul
            ((hp2.sub (differentiable_fst.mul_const ξ)).sin)).mul_const _).const_add _ (t, x)
        · exact (((((differentiable_fst.neg).exp).mul
            ((hp2.add (differentiable_fst.mul_const ξ)).sin)).mul_const _).const_sub _) (t, x)
        · exact differentiableAt_const _
      pde := fun t _ x ξ m ↦ by
        rw [(hf_deriv_t m t x ξ).deriv, (hf_fderiv_x m t x ξ).fderiv, smul_apply, smul_eq_mul]
        fin_cases m
        · have hsp : dvdmSpatialProj hDx (l 0) = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
            ext i; fin_cases i; simp [dvdmSpatialProj_apply, l, momDir]
          have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
              (ξ • dvdmSpatialProj hDx (l 0)) = ξ := by
            rw [hsp, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]; simp
          change momDt1 0 t x ξ + momDx1 0 t x ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 0)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l (α t x) 0 ξ - momF1 0 t x ξ)
          rw [hproj, show α t x = α₀ from rfl, hE₀_eq 0 ξ]; simp only [momF1, momDt1, momDx1]; ring
        · have hsp : dvdmSpatialProj hDx (l 1) = -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
            ext i; fin_cases i; simp [dvdmSpatialProj_apply, l, momDir]
          have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
              (ξ • dvdmSpatialProj hDx (l 1)) = -ξ := by
            rw [hsp, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
              PiLp.single_apply]; simp
          change momDt1 1 t x ξ + momDx1 1 t x ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 1)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l (α t x) 1 ξ - momF1 1 t x ξ)
          rw [hproj, show α t x = α₀ from rfl, hE₀_eq 1 ξ]; simp only [momF1, momDt1, momDx1]; ring
        · change momDt1 2 t x ξ + momDx1 2 t x ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 2)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l (α t x) 2 ξ - momF1 2 t x ξ)
          rw [show α t x = α₀ from rfl, hE₀_eq 2 ξ]; simp [momF1, momDt1, momDx1] }
  have hB : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
  have ht_bound : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
        ‖ξ ^ 1 * deriv (fun r ↦ momF1 0 r 0 ξ) s‖ ≤ bound ξ := by
    let bound : ℝ → ℝ := fun ξ ↦ Real.exp 1 * ((|ξ| ^ 1 + |ξ| ^ 2) * momE0 ξ)
    refine ⟨bound, (((integrable_abs_pow_mul_exp_neg_half_mom 1).add
      (integrable_abs_pow_mul_exp_neg_half_mom 2)).const_mul (Real.exp 1)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by dsimp [bound, momE0]; simp; ring),
      Filter.Eventually.of_forall fun ξ s hs ↦ ?_⟩
    have hdist : |s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hexp : Real.exp (-s) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hdist).1])
    rw [(hf_deriv_t 0 s 0 ξ).deriv, Real.norm_eq_abs, abs_mul, pow_one]
    dsimp only [momDt1]
    rw [PiLp.zero_apply, zero_sub]
    have hsin_cos : |-Real.exp (-s) * Real.sin (-(s * ξ)) -
        Real.exp (-s) * (ξ * Real.cos (-(s * ξ)))| ≤ Real.exp 1 * (1 + |ξ|) := by
      rw [show -Real.exp (-s) * Real.sin (-(s * ξ)) -
          Real.exp (-s) * (ξ * Real.cos (-(s * ξ))) =
          Real.exp (-s) * (-(Real.sin (-(s * ξ)) + ξ * Real.cos (-(s * ξ)))) by ring,
        abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hsc : |Real.sin (-(s * ξ)) + ξ * Real.cos (-(s * ξ))| ≤ 1 + |ξ| := by
        calc |Real.sin (-(s * ξ)) + ξ * Real.cos (-(s * ξ))|
            ≤ |Real.sin (-(s * ξ))| + |ξ * Real.cos (-(s * ξ))| := abs_add_le _ _
          _ = |Real.sin (-(s * ξ))| + |ξ| * |Real.cos (-(s * ξ))| := by rw [abs_mul]
          _ ≤ 1 + |ξ| * 1 := add_le_add (Real.abs_sin_le_one _)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          _ = 1 + |ξ| := by ring
      exact mul_le_mul hexp hsc (abs_nonneg _) (Real.exp_pos 1).le
    have hdt_bd : |(-Real.exp (-s) * Real.sin (-(s * ξ)) -
        Real.exp (-s) * (ξ * Real.cos (-(s * ξ)))) * momG0 ξ| ≤
        Real.exp 1 * (1 + |ξ|) * momE0 ξ := by
      rw [abs_mul, abs_of_pos (momG0_pos ξ)]
      exact mul_le_mul hsin_cos (momG0_le_E0 ξ) (momG0_pos ξ).le (by positivity)
    calc |ξ| * |(-Real.exp (-s) * Real.sin (-(s * ξ)) -
            Real.exp (-s) * (ξ * Real.cos (-(s * ξ)))) * momG0 ξ|
        ≤ |ξ| * (Real.exp 1 * (1 + |ξ|) * momE0 ξ) :=
          mul_le_mul_of_nonneg_left hdt_bd (abs_nonneg _)
      _ = bound ξ := by
          dsimp only [bound]; rw [pow_one]; ring
  have hp0_norm :
      ‖(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using PiLp.norm_apply_le v 0
  have hx_bound : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        ‖ξ ^ 2 • fderiv ℝ (fun z ↦ momF1 0 0 z ξ) y‖ ≤ bound ξ := by
    refine ⟨fun ξ ↦ |ξ| ^ 2 * momE0 ξ, integrable_abs_pow_mul_exp_neg_half_mom 2,
      Filter.Eventually.of_forall fun ξ y _ ↦ ?_⟩
    rw [(hf_fderiv_x 0 0 y ξ).fderiv, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    dsimp only [momDx1]
    have hdx_bd : |Real.exp (-0) * Real.cos (y 0 - 0 * ξ) * momG0 ξ| ≤ momE0 ξ := by
      rw [abs_mul, abs_mul, neg_zero, Real.exp_zero, abs_one, one_mul, abs_of_pos (momG0_pos ξ)]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (momG0_pos ξ).le).trans
        (by simpa using momG0_le_E0 ξ)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdx_bd (by positivity)) hp0_norm (norm_nonneg _)
      (by dsimp [momE0]; positivity) |>.trans_eq (mul_one _)
  have hev := dvdmBgk_moment_evolution hsol le_rfl (0 : EuclideanSpace ℝ (Fin 1)) 0 1
    (by simpa [pow_one] using hf_pow_int 0 0 0 1) (hf_pow_int 0 0 0 2) hB
    (Filter.Eventually.of_forall fun s ↦
      ((continuous_pow 1).mul (hf_cont 0 s 0)).aestronglyMeasurable)
    (by
      have heq : (fun ξ ↦ ξ ^ 1 * deriv (fun s ↦ momF1 0 s 0 ξ) 0) =
          fun ξ ↦ ξ * momDt1 0 0 0 ξ := funext fun ξ ↦ by rw [pow_one, (hf_deriv_t 0 0 0 ξ).deriv]
      rw [heq]; exact (continuous_id.mul (hdt_cont 0 0 0)).aestronglyMeasurable)
    ht_bound (Filter.Eventually.of_forall fun ξ s _ ↦ (hf_deriv_t 0 s 0 ξ).differentiableAt)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦
      ((continuous_pow 2).mul (hf_cont 0 0 y)).aestronglyMeasurable)
    (by
      have heq : (fun ξ ↦ ξ ^ 2 • fderiv ℝ (fun y ↦ momF1 0 0 y ξ) 0) =
          fun ξ ↦ (ξ ^ 2 * momDx1 0 0 0 ξ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext ξ; rw [(hf_fderiv_x 0 0 0 ξ).fderiv, smul_smul]
      rw [heq]
      exact (((continuous_pow 2).mul (hdx_cont 0 0 0)).smul continuous_const).aestronglyMeasurable)
    hx_bound (Filter.Eventually.of_forall fun ξ y _ ↦ (hf_fderiv_x 0 0 y ξ).differentiableAt)
  have hdt_nz : deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ momF1 m' s 0 ξ') 0 1) 0 ≠ 0 := by
    have ht_comm := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) hB
      (Filter.Eventually.of_forall fun s ↦
        ((continuous_pow 1).mul (hf_cont 0 s 0)).aestronglyMeasurable)
      (hf_pow_int 0 0 0 1)
      (by
        have heq : (fun ξ ↦ ξ ^ 1 * deriv (fun s ↦ momF1 0 s 0 ξ) 0) =
            fun ξ ↦ ξ * momDt1 0 0 0 ξ :=
          funext fun ξ ↦ by rw [pow_one, (hf_deriv_t 0 0 0 ξ).deriv]
        rw [heq]; exact (continuous_id.mul (hdt_cont 0 0 0)).aestronglyMeasurable)
      ht_bound.choose_spec.2 ht_bound.choose_spec.1
      (Filter.Eventually.of_forall fun ξ s _ ↦
        ((hf_deriv_t 0 s 0 ξ).differentiableAt).hasDerivAt.const_mul (ξ ^ 1))
    have hderiv_val : deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ momF1 m' s 0 ξ') 0 1) 0 =
        -(∫ ξ : ℝ, ξ ^ 2 * momG0 ξ) := by
      have hpt : (fun ξ : ℝ ↦ ξ ^ 1 * deriv (fun s ↦ momF1 0 s 0 ξ) 0) =
          fun ξ ↦ -(ξ ^ 2 * momG0 ξ) := by
        ext ξ; rw [(hf_deriv_t 0 0 0 ξ).deriv]; simp [momDt1]; ring
      have ht_d : deriv (fun s ↦ ∫ ξ : ℝ, ξ ^ 1 * momF1 0 s 0 ξ) 0 =
          ∫ ξ : ℝ, ξ ^ 1 * deriv (fun r ↦ momF1 0 r 0 ξ) 0 := by
        simpa [Pi.mul_apply] using ht_comm.2.deriv
      have hfn_eq : (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ momF1 m' s 0 ξ') 0 1) =
          fun s ↦ ∫ ξ : ℝ, ξ ^ 1 * momF1 0 s 0 ξ := by
        ext s; exact dvdmDirMoment_apply _ 0 1
      rw [hfn_eq, ht_d, hpt, integral_neg]
    have hint_g0 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * momG0 ξ) :=
      (integrable_abs_pow_mul_exp_neg_half_mom 2).mono' (by dsimp [momG0]; fun_prop)
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (momG0_pos ξ)]
          exact mul_le_mul_of_nonneg_left (momG0_le_E0 ξ) (by positivity))
    have hg0_pos_int : 0 < ∫ ξ : ℝ, ξ ^ 2 * momG0 ξ := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg ξ) (momG0_pos ξ).le)
        hint_g0).mpr ?_
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun ξ ↦ ξ ^ 2 * momG0 ξ) := fun ξ hξ ↦
        (mul_pos (pow_pos hξ 2) (momG0_pos ξ)).ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    rw [hderiv_val]; exact neg_ne_zero.mpr hg0_pos_int.ne'
  have hdx_nz : fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF1 m' 0 y ξ') 0 2) 0
      (dvdmSpatialProj hDx (l 0)) ≠ 0 := by
    let G' : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      fun y ξ ↦ ξ ^ 2 • fderiv ℝ (fun z ↦ momF1 0 0 z ξ) y
    have hx_meas' : AEStronglyMeasurable (G' 0) volume := by
      have heq : G' 0 = fun ξ ↦ (ξ ^ 2 * momDx1 0 0 0 ξ) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext ξ; dsimp only [G']; rw [(hf_fderiv_x 0 0 0 ξ).fderiv, smul_smul]
      rw [heq]
      exact (((continuous_pow 2).mul (hdx_cont 0 0 0)).smul continuous_const).aestronglyMeasurable
    have hx_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦
        ((continuous_pow 2).mul (hf_cont 0 0 y)).aestronglyMeasurable)
      (hf_pow_int 0 0 0 2) hx_meas' hx_bound.choose_spec.2 hx_bound.choose_spec.1
      (Filter.Eventually.of_forall fun ξ y _ ↦
        ((hf_fderiv_x 0 0 y ξ).differentiableAt).hasFDerivAt.const_mul (ξ ^ 2))
    have hG'_int : Integrable (G' 0) :=
      hx_bound.choose_spec.1.mono' hx_meas' (hx_bound.choose_spec.2.mono fun ξ hξ ↦
        hξ 0 (Set.mem_univ 0))
    let v0 := dvdmSpatialProj hDx (l 0)
    let e_v : (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v0
    have hv0 : v0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i; fin_cases i; simp [v0, dvdmSpatialProj_apply, l, momDir]
    have hdx_val : fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF1 m' 0 y ξ') 0 2) 0 v0 =
        ∫ ξ : ℝ, ξ ^ 2 * momG0 ξ := by
      have hfd_eq : fderiv ℝ (fun y ↦ ∫ ξ : ℝ, ξ ^ 2 * momF1 0 0 y ξ) 0 = ∫ ξ : ℝ, G' 0 ξ := by
        simpa [Pi.mul_apply] using hx_fderiv.fderiv
      have hfn_eq : (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF1 m' 0 y ξ') 0 2) =
          fun y ↦ ∫ ξ : ℝ, ξ ^ 2 * momF1 0 0 y ξ := by
        ext y; exact dvdmDirMoment_apply _ 0 2
      rw [hfn_eq]
      change e_v (fderiv ℝ (fun y ↦ ∫ ξ : ℝ, ξ ^ 2 * momF1 0 0 y ξ) 0) = _
      rw [hfd_eq, ← e_v.integral_comp_comm hG'_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      change (ξ ^ 2 • fderiv ℝ (fun z ↦ momF1 0 0 z ξ) 0) v0 = _
      rw [(hf_fderiv_x 0 0 0 ξ).fderiv, hv0, smul_smul, smul_apply, smul_eq_mul, PiLp.proj_apply,
        PiLp.single_apply]
      simp [momDx1]
    have hint_g0 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * momG0 ξ) :=
      (integrable_abs_pow_mul_exp_neg_half_mom 2).mono' (by dsimp [momG0]; fun_prop)
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (momG0_pos ξ)]
          exact mul_le_mul_of_nonneg_left (momG0_le_E0 ξ) (by positivity))
    have hg0_pos_int : 0 < ∫ ξ : ℝ, ξ ^ 2 * momG0 ξ := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg ξ) (momG0_pos ξ).le)
        hint_g0).mpr ?_
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun ξ ↦ ξ ^ 2 * momG0 ξ) := fun ξ hξ ↦
        (mul_pos (pow_pos hξ 2) (momG0_pos ξ)).ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    rw [hdx_val]; exact hg0_pos_int.ne'
  refine ⟨⟨l, momF1, α, hl, hsol, hdt_nz, hdx_nz, hev⟩, ?_⟩
  let n : Fin 3 → ℕ := fun _ ↦ 1
  have hf2_cont : ∀ m t y, Continuous (fun ξ ↦ momF2 m t y ξ) := fun m t y ↦ by
    fin_cases m <;> dsimp only [momF2, momE0] <;> fun_prop
  have hdt2_cont : ∀ m t y, Continuous (fun ξ ↦ momDt2 m t y ξ) := fun m t y ↦ by
    fin_cases m <;> dsimp only [momDt2, momE0] <;> fun_prop
  have hdx2_cont : ∀ m t y, Continuous (fun ξ ↦ momDx2 m t y ξ) := fun m t y ↦ by
    fin_cases m <;> dsimp only [momDx2, momE0] <;> fun_prop
  have hf2_deriv_t : ∀ m t y ξ, HasDerivAt (fun s ↦ momF2 m s y ξ) (momDt2 m t y ξ) t := by
    intro m t y ξ; fin_cases m
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have ha : HasDerivAt (fun s : ℝ ↦ y 0 + Real.pi / 4 - s * ξ) (-ξ) t :=
        ((hasDerivAt_const t (y 0 + Real.pi / 4)).sub
          ((hasDerivAt_id t).mul_const ξ)).congr_deriv (by ring)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (y 0 + Real.pi / 4 - s * ξ))
          (Real.cos (y 0 + Real.pi / 4 - t * ξ) * (-ξ)) t := (Real.hasDerivAt_sin _).comp t ha
      refine (((hasDerivAt_const t (1 : ℝ)).add
        ((hexp.const_mul (1 / 2 : ℝ)).mul hsin)).mul_const (momE0 ξ)).congr_deriv ?_
      dsimp only [momDt2]; ring
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have ha : HasDerivAt (fun s : ℝ ↦ y 0 + Real.pi / 4 + s * ξ) ξ t :=
        ((hasDerivAt_const t (y 0 + Real.pi / 4)).add
          ((hasDerivAt_id t).mul_const ξ)).congr_deriv (by ring)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (y 0 + Real.pi / 4 + s * ξ))
          (Real.cos (y 0 + Real.pi / 4 + t * ξ) * ξ) t := (Real.hasDerivAt_sin _).comp t ha
      refine (((hasDerivAt_const t (1 : ℝ)).sub
        ((hexp.const_mul (1 / 2 : ℝ)).mul hsin)).mul_const (momE0 ξ)).congr_deriv ?_
      dsimp only [momDt2]; ring
    · simpa [momF2, momDt2] using hasDerivAt_const t (momE0 ξ)
  have hf2_fderiv_x : ∀ m t y ξ,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ momF2 m t z ξ)
        (momDx2 m t y ξ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) y := by
    intro m t y ξ
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) p0 y := p0.hasFDerivAt
    fin_cases m
    · have hsin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
          Real.sin (z 0 + Real.pi / 4 - t * ξ))
          (Real.cos (y 0 + Real.pi / 4 - t * ξ) • p0) y := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (y 0 + Real.pi / 4 - t * ξ)).comp_hasFDerivAt y
            ((hp0.add_const (Real.pi / 4)).sub_const (t * ξ))
      refine (((hasFDerivAt_const (1 : ℝ) y).add
        (hsin.const_mul ((1 / 2 : ℝ) * Real.exp (-t)))).mul_const (momE0 ξ)).congr_fderiv ?_
      ext v; simp [p0, momDx2]; ring
    · have hsin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦
          Real.sin (z 0 + Real.pi / 4 + t * ξ))
          (Real.cos (y 0 + Real.pi / 4 + t * ξ) • p0) y := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_sin (y 0 + Real.pi / 4 + t * ξ)).comp_hasFDerivAt y
            ((hp0.add_const (Real.pi / 4)).add_const (t * ξ))
      refine (((hasFDerivAt_const (1 : ℝ) y).sub
        (hsin.const_mul ((1 / 2 : ℝ) * Real.exp (-t)))).mul_const (momE0 ξ)).congr_fderiv ?_
      ext v; simp [p0, momDx2]; ring
    · rw [show (fun z ↦ momF2 ((fun i ↦ i) ⟨2, by omega⟩) t z ξ) = fun _ ↦ momE0 ξ from rfl,
        show momDx2 ((fun i ↦ i) ⟨2, by omega⟩) t y ξ = 0 from rfl, zero_smul]
      exact hasFDerivAt_const (momE0 ξ) y
  have hf2_pow_int : ∀ (m : Fin 3) (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      Integrable (fun ξ : ℝ ↦ ξ ^ k * momF2 m t y ξ) := fun m t y k ↦ by
    have hm : AEStronglyMeasurable (fun ξ ↦ ξ ^ k * momF2 m t y ξ) volume :=
      ((continuous_pow k).mul (hf2_cont m t y)).aestronglyMeasurable
    have hbd : ∀ ξ, |momF2 m t y ξ| ≤ (1 + (1 / 2 : ℝ) * Real.exp (-t)) * momE0 ξ := fun ξ ↦ by
      fin_cases m
      · dsimp only
        dsimp only [momF2]
        rw [abs_mul, abs_of_pos (momE0_pos ξ)]
        have ha : |1 + (1 / 2 : ℝ) * Real.exp (-t) *
            Real.sin (y 0 + Real.pi / 4 - t * ξ)| ≤ 1 + (1 / 2 : ℝ) * Real.exp (-t) := by
          calc |1 + (1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 - t * ξ)|
              ≤ |1| + |(1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 - t * ξ)| :=
                abs_add_le _ _
            _ = 1 + (1 / 2 : ℝ) * Real.exp (-t) * |Real.sin (y 0 + Real.pi / 4 - t * ξ)| := by
                rw [abs_one, abs_mul, abs_of_pos (by positivity)]
            _ ≤ 1 + (1 / 2 : ℝ) * Real.exp (-t) * 1 :=
                add_le_add_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                  (by positivity)) _
            _ = 1 + (1 / 2 : ℝ) * Real.exp (-t) := by ring
        exact mul_le_mul_of_nonneg_right ha (momE0_pos ξ).le
      · dsimp only
        dsimp only [momF2]
        rw [abs_mul, abs_of_pos (momE0_pos ξ)]
        have ha : |1 - (1 / 2 : ℝ) * Real.exp (-t) *
            Real.sin (y 0 + Real.pi / 4 + t * ξ)| ≤ 1 + (1 / 2 : ℝ) * Real.exp (-t) := by
          calc |1 - (1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 + t * ξ)|
              ≤ |1| + |(1 / 2 : ℝ) * Real.exp (-t) * Real.sin (y 0 + Real.pi / 4 + t * ξ)| :=
                abs_sub _ _
            _ = 1 + (1 / 2 : ℝ) * Real.exp (-t) * |Real.sin (y 0 + Real.pi / 4 + t * ξ)| := by
                rw [abs_one, abs_mul, abs_of_pos (by positivity)]
            _ ≤ 1 + (1 / 2 : ℝ) * Real.exp (-t) * 1 :=
                add_le_add_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                  (by positivity)) _
            _ = 1 + (1 / 2 : ℝ) * Real.exp (-t) := by ring
        exact mul_le_mul_of_nonneg_right ha (momE0_pos ξ).le
      · dsimp only [momF2]
        rw [abs_of_pos (momE0_pos ξ)]
        nlinarith [Real.exp_pos (-t), momE0_pos ξ]
    refine ((integrable_abs_pow_mul_exp_neg_half_mom k).const_mul
      (1 + (1 / 2 : ℝ) * Real.exp (-t))).mono' hm (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |ξ| ^ k * |momF2 m t y ξ| ≤ |ξ| ^ k * ((1 + (1 / 2 : ℝ) * Real.exp (-t)) * momE0 ξ) :=
          mul_le_mul_of_nonneg_left (hbd ξ) (by positivity)
      _ = (1 + (1 / 2 : ℝ) * Real.exp (-t)) * (|ξ| ^ k * Real.exp (-(ξ ^ 2 / 2))) := by
          dsimp [momE0]; ring
  have hf2_mom : ∀ t y m, Integrable (fun ξ : ℝ ↦ momF2 m t y ξ • dvdmElemMoment l m ξ) :=
    fun t y m ↦ integrable_smul_elemMoment_mom l
      (fun m' ↦ by simpa using hf2_pow_int m' t y 0)
      (fun m' ↦ by simpa [pow_one] using hf2_pow_int m' t y 1)
      (fun m' ↦ hf2_pow_int m' t y 2) m
  have hmacro2_eq : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      dvdmMacroVec l (fun m ξ ↦ dvdmExpEquil l (α t y) m ξ) =
        dvdmMacroVec l (fun m ξ ↦ momF2 m t y ξ) := fun t y ↦ by
    have hsymm : ∀ ξ, momF2 0 t y ξ + momF2 1 t y (-ξ) = 2 * momE0 ξ := fun ξ ↦ by
      simp only [momF2, momE0]
      rw [show (-ξ) ^ 2 / 2 = ξ ^ 2 / 2 by ring,
        show y 0 + Real.pi / 4 + t * (-ξ) = y 0 + Real.pi / 4 - t * ξ by ring]
      ring
    have h_pair : ∀ k : ℕ,
        (∫ ξ : ℝ, ξ ^ k * momF2 0 t y ξ) + (-1 : ℝ) ^ k * (∫ ξ : ℝ, ξ ^ k * momF2 1 t y ξ) =
          2 * (∫ ξ : ℝ, ξ ^ k * momE0 ξ) := fun k ↦ by
      have hneg_sub : (∫ ξ : ℝ, ξ ^ k * momF2 1 t y ξ) =
          (-1 : ℝ) ^ k * ∫ ξ : ℝ, ξ ^ k * momF2 1 t y (-ξ) := by
        rw [← integral_neg_eq_self (fun ξ ↦ ξ ^ k * momF2 1 t y ξ),
          show (fun ξ : ℝ ↦ (-ξ) ^ k * momF2 1 t y (-ξ)) =
            fun ξ ↦ (-1 : ℝ) ^ k * (ξ ^ k * momF2 1 t y (-ξ)) from funext fun ξ ↦ by
              rw [neg_pow]; ring, integral_const_mul]
      have hneg1_int : Integrable (fun ξ ↦ ξ ^ k * momF2 1 t y (-ξ)) := by
        refine (((hf2_pow_int 1 t y k).comp_neg).const_mul ((-1 : ℝ) ^ k)).congr
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [Function.comp_def]
        calc (-1 : ℝ) ^ k * ((-ξ) ^ k * momF2 1 t y (-ξ))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (ξ ^ k * momF2 1 t y (-ξ)) := by
              rw [neg_pow]; ring
          _ = ξ ^ k * momF2 1 t y (-ξ) := by
              rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul]
      rw [hneg_sub, ← mul_assoc, ← mul_pow, show ((-1 : ℝ) * -1) = 1 by norm_num, one_pow,
        one_mul, ← integral_add (hf2_pow_int 0 t y k) hneg1_int]
      have hpt : (fun ξ : ℝ ↦ ξ ^ k * momF2 0 t y ξ + ξ ^ k * momF2 1 t y (-ξ)) =
          fun ξ ↦ 2 * (ξ ^ k * momE0 ξ) := by
        ext ξ; calc ξ ^ k * momF2 0 t y ξ + ξ ^ k * momF2 1 t y (-ξ)
            = ξ ^ k * (momF2 0 t y ξ + momF2 1 t y (-ξ)) := by ring
          _ = 2 * (ξ ^ k * momE0 ξ) := by rw [hsymm ξ]; ring
      rw [hpt, integral_const_mul]
    have hE_mom : ∀ m, Integrable (fun ξ ↦ dvdmExpEquil l α₀ m ξ • dvdmElemMoment l m ξ) :=
      fun m ↦ integrable_dvdmExpEquil_smul_moment l hα₀ m
    refine dvdm_ext ?_ ?_ ?_
    · rw [dvdmHead_dvdmMacroVec l hE_mom, dvdmHead_dvdmMacroVec l (hf2_mom t y),
        dvdmBracket_apply, dvdmBracket_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      have hp0 := h_pair 0; simp only [pow_zero, one_mul, Fin.isValue] at hp0
      simp only [Fin.isValue, hE₀_eq, show (fun ξ ↦ momF2 2 t y ξ) = momE0 from rfl]; linarith
    · rw [dvdmMid_dvdmMacroVec l hE_mom, dvdmMid_dvdmMacroVec l (hf2_mom t y),
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hp1 := h_pair 1; simp only [pow_one, Fin.isValue] at hp1
      have hl1 : l 1 = -(l 0) := by ext i; fin_cases i <;> simp [l, momDir]
      have hm_eq : ∀ m : Fin 3, (∫ ξ : ℝ, ξ * dvdmExpEquil l α₀ m ξ) = 0 := fun m ↦ by
        rw [integral_mul_dvdmExpEquil l hα₀ m, dvdmDirVel_def]; simp [α₀]
      have h_odd_E0 : (∫ ξ : ℝ, ξ * momE0 ξ) = 0 := by
        have hm2 := hm_eq 2
        rw [show (fun ξ : ℝ ↦ ξ * dvdmExpEquil l α₀ 2 ξ) = fun ξ ↦ ξ * momE0 ξ from
          funext fun ξ ↦ by rw [hE₀_eq 2 ξ]] at hm2
        exact hm2
      have h2_zero : (∫ ξ : ℝ, ξ * momF2 2 t y ξ) • l 2 = 0 := by
        rw [show (fun ξ : ℝ ↦ ξ * momF2 2 t y ξ) = fun ξ ↦ ξ * momE0 ξ from rfl, h_odd_E0,
          zero_smul]
      have hcomb : (∫ ξ : ℝ, ξ * momF2 0 t y ξ) • l 0 + (∫ ξ : ℝ, ξ * momF2 1 t y ξ) • l 1 =
          ((∫ ξ : ℝ, ξ * momF2 0 t y ξ) + (-1 : ℝ) * (∫ ξ : ℝ, ξ * momF2 1 t y ξ)) • l 0 := by
        rw [hl1, smul_neg]; module
      simp only [Fin.isValue, hm_eq 0, hm_eq 1, hm_eq 2, zero_smul, add_zero]
      rw [h2_zero, add_zero, hcomb, hp1, h_odd_E0, mul_zero, zero_smul]
    · rw [dvdmLast_dvdmMacroVec l hE_mom, dvdmLast_dvdmMacroVec l (hf2_mom t y),
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hp2 := h_pair 2; simp only [neg_one_sq, one_mul, Fin.isValue] at hp2
      have hdiv : ∀ g : ℝ → ℝ, (∫ ξ : ℝ, (ξ ^ 2 / 2) * g ξ) = (∫ ξ : ℝ, ξ ^ 2 * g ξ) / 2 :=
        fun g ↦ by
          rw [show (fun ξ : ℝ ↦ (ξ ^ 2 / 2) * g ξ) = fun ξ ↦ (ξ ^ 2 * g ξ) / 2 from
            funext fun _ ↦ by ring, integral_div]
      simp only [Fin.isValue, hdiv, hE₀_eq, show (fun ξ ↦ momF2 2 t y ξ) = momE0 from rfl]; linarith
  have hsol2 : IsDvdmBgkSolution hDx l 1 momF2 α :=
    { pos_tau := one_pos
      mem_domain := fun _ _ _ ↦ hα₀
      integrable_moment := fun t _ y m ↦ hf2_mom t y m
      macroVec_eq := fun t _ y ↦ hmacro2_eq t y
      differentiableAt := fun t _ y ξ m ↦ by
        have hp2 : Differentiable ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable.comp differentiable_snd
        fin_cases m
        · exact (((differentiable_const 1).add ((((differentiable_const (1 / 2 : ℝ)).mul
            (differentiable_fst.neg.exp)).mul
              (((hp2.add_const (Real.pi / 4)).sub
                (differentiable_fst.mul_const ξ)).sin)))).mul_const (momE0 ξ)) (t, y)
        · exact (((differentiable_const 1).sub ((((differentiable_const (1 / 2 : ℝ)).mul
            (differentiable_fst.neg.exp)).mul
              (((hp2.add_const (Real.pi / 4)).add
                (differentiable_fst.mul_const ξ)).sin)))).mul_const (momE0 ξ)) (t, y)
        · exact differentiableAt_const _
      pde := fun t _ y ξ m ↦ by
        rw [(hf2_deriv_t m t y ξ).deriv, (hf2_fderiv_x m t y ξ).fderiv, smul_apply, smul_eq_mul]
        fin_cases m
        · have hsp : dvdmSpatialProj hDx (l 0) = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
            ext i; fin_cases i; simp [dvdmSpatialProj_apply, l, momDir]
          have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
              (ξ • dvdmSpatialProj hDx (l 0)) = ξ := by
            rw [hsp, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]; simp
          change momDt2 0 t y ξ + momDx2 0 t y ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 0)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l (α t y) 0 ξ - momF2 0 t y ξ)
          rw [hproj, show α t y = α₀ from rfl, hE₀_eq 0 ξ]; simp only [momF2, momDt2, momDx2]; ring
        · have hsp : dvdmSpatialProj hDx (l 1) = -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
            ext i; fin_cases i; simp [dvdmSpatialProj_apply, l, momDir]
          have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
              (ξ • dvdmSpatialProj hDx (l 1)) = -ξ := by
            rw [hsp, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
              PiLp.single_apply]; simp
          change momDt2 1 t y ξ + momDx2 1 t y ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 1)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l (α t y) 1 ξ - momF2 1 t y ξ)
          rw [hproj, show α t y = α₀ from rfl, hE₀_eq 1 ξ]; simp only [momF2, momDt2, momDx2]; ring
        · change momDt2 2 t y ξ + momDx2 2 t y ξ *
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (ξ • dvdmSpatialProj hDx (l 2)) =
            (1 / 1 : ℝ) * (dvdmExpEquil l (α t y) 2 ξ - momF2 2 t y ξ)
          rw [show α t y = α₀ from rfl, hE₀_eq 2 ξ]; simp [momF2, momDt2, momDx2] }
  let w0 : Fin 1 → ℝ := ![Real.sqrt (2 * Real.pi) * (1 + Real.sqrt 2 / 4)]
  let v0 : Fin 1 → ℝ := ![0]
  let ϑ0 : ℝ := 1
  have hparam : KineticTransport.IsGaussianEqmomParam w0 v0 ϑ0 := by
    rw [KineticTransport.isGaussianEqmomParam_iff]
    refine ⟨Nat.one_pos, fun i ↦ ?_, fun i j _ ↦ Subsingleton.elim i j, one_pos⟩
    rw [Fin.eq_zero i]; dsimp only [w0]; rw [Matrix.cons_val_zero]; positivity
  let wy : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
    fun y ↦ ![Real.sqrt (2 * Real.pi) * (1 + (1 / 2 : ℝ) * Real.sin (y 0 + Real.pi / 4))]
  have hwy0 : wy 0 = w0 := by
    ext i; rw [Fin.eq_zero i]
    simp only [wy, w0, Matrix.cons_val_zero, PiLp.zero_apply, zero_add, Real.sin_pi_div_four]
    ring
  have hf2_eq_ansatz : ∀ (y : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 k =
        dvdmDirMoment (dvdmEqmomDirAnsatz (n := n) (fun _ ↦ wy y) (fun _ ↦ v0) (fun _ ↦ ϑ0))
          0 k := fun y k ↦ by
    rw [dvdmDirMoment_apply, dvdmDirMoment_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [dvdmEqmomDirAnsatz_apply, KineticTransport.gaussianEqmomDensity_def]
    dsimp only
    rw [Fin.sum_univ_one]
    simp only [momF2, neg_zero, Real.exp_zero, mul_one, zero_mul, sub_zero, wy,
      Matrix.cons_val_zero, v0, ϑ0, Real.toNNReal_one, momE0_as_gauss ξ]
    ring
  have hM_eq_map : ∀ y : EuclideanSpace ℝ (Fin 1),
      (fun j : Fin 3 ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 j.1) =
        KineticTransport.gaussianEqmomMap 1 (wy y, v0, ϑ0) := fun y ↦ by
    ext j
    rw [hf2_eq_ansatz y j.1, dvdmDirMoment_dvdmEqmomDirAnsatz _ _ one_pos j.1,
      KineticTransport.gaussianEqmomMap_apply]
  have hcont_param : ContinuousAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (wy y, v0, ϑ0)) 0 := by
    refine (Continuous.prodMk ?_ continuous_const).continuousAt
    rw [continuous_pi_iff]
    intro i; rw [Fin.eq_zero i]
    dsimp only [wy, Matrix.cons_val_zero]
    exact continuous_const.mul (continuous_const.add
      (continuous_const.mul (Real.continuous_sin.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.add continuous_const))))
  have hparam_at : (wy 0, v0, ϑ0) = (w0, v0, ϑ0) := by rw [hwy0]
  have hM_next : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
      dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 (2 * n 0 + 1) =
        KineticTransport.gaussianEqmomNextMoment (n 0) (wy y) v0 ϑ0 :=
    Filter.Eventually.of_forall fun y ↦ by
      dsimp only [n]
      rw [hf2_eq_ansatz y 3, dvdmDirMoment_dvdmEqmomDirAnsatz _ _ one_pos 3,
        KineticTransport.gaussianEqmomNextMoment_def]
  have ht2_bound : ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
        ‖ξ ^ 2 * deriv (fun r ↦ momF2 0 r 0 ξ) s‖ ≤ bound ξ := by
    let bound : ℝ → ℝ := fun ξ ↦ ((1 / 2 : ℝ) * Real.exp 1) * ((|ξ| ^ 2 + |ξ| ^ 3) * momE0 ξ)
    refine ⟨bound, (((integrable_abs_pow_mul_exp_neg_half_mom 2).add
      (integrable_abs_pow_mul_exp_neg_half_mom 3)).const_mul ((1 / 2 : ℝ) * Real.exp 1)).congr
        (Filter.Eventually.of_forall fun ξ ↦ by dsimp [bound, momE0]; simp; ring),
      Filter.Eventually.of_forall fun ξ s hs ↦ ?_⟩
    have hdist : |s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hexp : Real.exp (-s) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hdist).1])
    rw [(hf2_deriv_t 0 s 0 ξ).deriv, Real.norm_eq_abs, abs_mul, abs_pow]
    dsimp only [momDt2]
    rw [PiLp.zero_apply, zero_add]
    have ha : |-(1 / 2 : ℝ) * Real.exp (-s) * Real.sin (Real.pi / 4 - s * ξ) -
        (1 / 2 : ℝ) * Real.exp (-s) * (ξ * Real.cos (Real.pi / 4 - s * ξ))| ≤
        ((1 / 2 : ℝ) * Real.exp 1) * (1 + |ξ|) := by
      rw [show -(1 / 2 : ℝ) * Real.exp (-s) * Real.sin (Real.pi / 4 - s * ξ) -
          (1 / 2 : ℝ) * Real.exp (-s) * (ξ * Real.cos (Real.pi / 4 - s * ξ)) =
          ((1 / 2 : ℝ) * Real.exp (-s)) * (-(Real.sin (Real.pi / 4 - s * ξ) +
            ξ * Real.cos (Real.pi / 4 - s * ξ))) by ring,
        abs_mul, abs_neg, abs_of_pos (by positivity)]
      have hsc : |Real.sin (Real.pi / 4 - s * ξ) + ξ * Real.cos (Real.pi / 4 - s * ξ)| ≤
          1 + |ξ| := by
        calc |Real.sin (Real.pi / 4 - s * ξ) + ξ * Real.cos (Real.pi / 4 - s * ξ)|
            ≤ |Real.sin (Real.pi / 4 - s * ξ)| + |ξ * Real.cos (Real.pi / 4 - s * ξ)| :=
              abs_add_le _ _
          _ = |Real.sin (Real.pi / 4 - s * ξ)| + |ξ| * |Real.cos (Real.pi / 4 - s * ξ)| := by
              rw [abs_mul]
          _ ≤ 1 + |ξ| * 1 := add_le_add (Real.abs_sin_le_one _)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
          _ = 1 + |ξ| := by ring
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hsc (abs_nonneg _)
        (by positivity)
    rw [abs_mul, abs_of_pos (momE0_pos ξ)]
    calc |ξ| ^ 2 * (|-(1 / 2 : ℝ) * Real.exp (-s) * Real.sin (Real.pi / 4 - s * ξ) -
            (1 / 2 : ℝ) * Real.exp (-s) * (ξ * Real.cos (Real.pi / 4 - s * ξ))| * momE0 ξ)
        ≤ |ξ| ^ 2 * ((((1 / 2 : ℝ) * Real.exp 1) * (1 + |ξ|)) * momE0 ξ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha
            (momE0_pos ξ).le) (by positivity)
      _ = bound ξ := by
          dsimp only [bound]
          rw [show (|ξ| ^ 2 + |ξ| ^ 3) * momE0 ξ = |ξ| ^ 2 * ((1 + |ξ|) * momE0 ξ) by
            rw [pow_succ |ξ| 2]; ring]
          ring
  have hx_bound_k : ∀ k : ℕ, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ ξ ∂volume, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))),
        ‖ξ ^ k • fderiv ℝ (fun z ↦ momF2 0 0 z ξ) y‖ ≤ bound ξ := fun k ↦ by
    refine ⟨fun ξ ↦ |ξ| ^ k * momE0 ξ, integrable_abs_pow_mul_exp_neg_half_mom k,
      Filter.Eventually.of_forall fun ξ y _ ↦ ?_⟩
    rw [(hf2_fderiv_x 0 0 y ξ).fderiv, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    dsimp only [momDx2]
    have hdx_bd : |(1 / 2 : ℝ) * Real.exp (-0) * Real.cos (y 0 + Real.pi / 4 - 0 * ξ) * momE0 ξ| ≤
        momE0 ξ := by
      have hm_pos : 0 < momE0 ξ := by dsimp [momE0]; positivity
      rw [abs_mul, abs_mul, abs_mul, neg_zero, Real.exp_zero, abs_of_pos (by norm_num),
        abs_one, abs_of_pos hm_pos]
      nlinarith [Real.abs_cos_le_one (y 0 + Real.pi / 4 - 0 * ξ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdx_bd (by positivity)) hp0_norm (norm_nonneg _)
      (by dsimp [momE0]; positivity) |>.trans_eq (mul_one _)
  have hM_diff : ∀ j : Fin (2 * n 0 + 1),
      DifferentiableAt ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 j.1) 0 := by
    intro j
    have heq_meas : AEStronglyMeasurable
        (fun ξ ↦ ξ ^ j.1 • fderiv ℝ (fun z ↦ momF2 0 0 z ξ) 0) volume := by
      have heq : (fun ξ ↦ ξ ^ j.1 • fderiv ℝ (fun z ↦ momF2 0 0 z ξ) 0) =
          fun ξ ↦ (ξ ^ j.1 * momDx2 0 0 0 ξ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext ξ; rw [(hf2_fderiv_x 0 0 0 ξ).fderiv, smul_smul]
      rw [heq]
      exact (((continuous_pow j.1).mul (hdx2_cont 0 0 0)).smul continuous_const)
        |>.aestronglyMeasurable
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦
        ((continuous_pow j.1).mul (hf2_cont 0 0 y)).aestronglyMeasurable)
      (hf2_pow_int 0 0 0 j.1) heq_meas (hx_bound_k j.1).choose_spec.2
      (hx_bound_k j.1).choose_spec.1
      (Filter.Eventually.of_forall fun ξ y _ ↦
        ((hf2_fderiv_x 0 0 y ξ).differentiableAt).hasFDerivAt.const_mul (ξ ^ j.1))
    have hfn_eq : (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 j.1) =
        fun y ↦ ∫ ξ : ℝ, ξ ^ j.1 * momF2 0 0 y ξ := by
      ext y; exact dvdmDirMoment_apply _ 0 j.1
    rw [hfn_eq]; exact hfd.differentiableAt
  have hev2 := dvdmEqmom_closed_pde hsol2 le_rfl (0 : EuclideanSpace ℝ (Fin 1)) (n := n) 0 hparam
    (hf2_pow_int 0 0 0 2) (hf2_pow_int 0 0 0 3) hB
    (Filter.Eventually.of_forall fun s ↦
      ((continuous_pow 2).mul (hf2_cont 0 s 0)).aestronglyMeasurable)
    (by
      have heq : (fun ξ ↦ ξ ^ (2 * n 0) * deriv (fun s ↦ momF2 0 s 0 ξ) 0) =
          fun ξ ↦ ξ ^ 2 * momDt2 0 0 0 ξ := funext fun ξ ↦ by
        dsimp only [n]; rw [(hf2_deriv_t 0 0 0 ξ).deriv]
      rw [heq]; exact ((continuous_pow 2).mul (hdt2_cont 0 0 0)).aestronglyMeasurable)
    ht2_bound (Filter.Eventually.of_forall fun ξ s _ ↦ (hf2_deriv_t 0 s 0 ξ).differentiableAt)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦
      ((continuous_pow 3).mul (hf2_cont 0 0 y)).aestronglyMeasurable)
    (by
      have heq : (fun ξ ↦ ξ ^ (2 * n 0 + 1) • fderiv ℝ (fun y ↦ momF2 0 0 y ξ) 0) =
          fun ξ ↦ (ξ ^ 3 * momDx2 0 0 0 ξ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext ξ; dsimp only [n]; rw [(hf2_fderiv_x 0 0 0 ξ).fderiv, smul_smul]
      rw [heq]
      exact (((continuous_pow 3).mul (hdx2_cont 0 0 0)).smul continuous_const).aestronglyMeasurable)
    (hx_bound_k 3) (Filter.Eventually.of_forall fun ξ y _ ↦ (hf2_fderiv_x 0 0 y ξ).differentiableAt)
    hM_diff hcont_param hparam_at (Filter.Eventually.of_forall hM_eq_map) hM_next
  have hdt2_nz : deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' s 0 ξ') 0 2) 0 ≠ 0 := by
    have ht_comm := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) hB
      (Filter.Eventually.of_forall fun s ↦
        ((continuous_pow 2).mul (hf2_cont 0 s 0)).aestronglyMeasurable)
      (hf2_pow_int 0 0 0 2)
      (by
        have heq : (fun ξ ↦ ξ ^ 2 * deriv (fun s ↦ momF2 0 s 0 ξ) 0) =
            fun ξ ↦ ξ ^ 2 * momDt2 0 0 0 ξ :=
          funext fun ξ ↦ by rw [(hf2_deriv_t 0 0 0 ξ).deriv]
        rw [heq]; exact ((continuous_pow 2).mul (hdt2_cont 0 0 0)).aestronglyMeasurable)
      ht2_bound.choose_spec.2 ht2_bound.choose_spec.1
      (Filter.Eventually.of_forall fun ξ s _ ↦
        ((hf2_deriv_t 0 s 0 ξ).differentiableAt).hasDerivAt.const_mul (ξ ^ 2))
    have hpt : (fun ξ : ℝ ↦ ξ ^ 2 * deriv (fun s ↦ momF2 0 s 0 ξ) 0) =
        fun ξ ↦ (-(Real.sqrt 2 / 4) * (ξ ^ 2 * momE0 ξ)) +
          (-(1 / 2 : ℝ) * Real.cos (Real.pi / 4)) * (ξ ^ 3 * momE0 ξ) := by
      ext ξ; rw [(hf2_deriv_t 0 0 0 ξ).deriv]
      simp [momDt2, Real.sin_pi_div_four]; ring
    have hodd3 : (∫ ξ : ℝ, ξ ^ 3 * momE0 ξ) = 0 := by
      have hodd : (fun ξ : ℝ ↦ (-ξ) ^ 3 * momE0 (-ξ)) = fun ξ ↦ -(ξ ^ 3 * momE0 ξ) := by
        ext ξ; simp [momE0]; ring
      have hi : (∫ ξ : ℝ, ξ ^ 3 * momE0 ξ) = -(∫ ξ : ℝ, ξ ^ 3 * momE0 ξ) := by
        calc (∫ ξ : ℝ, ξ ^ 3 * momE0 ξ) = ∫ ξ : ℝ, (-ξ) ^ 3 * momE0 (-ξ) :=
              Eq.symm (integral_neg_eq_self (fun ξ ↦ ξ ^ 3 * momE0 ξ) volume)
          _ = ∫ ξ : ℝ, -(ξ ^ 3 * momE0 ξ) := by rw [hodd]
          _ = -(∫ ξ : ℝ, ξ ^ 3 * momE0 ξ) := integral_neg _
      linarith
    have hint2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * momE0 ξ) :=
      (integrable_abs_pow_mul_exp_neg_half_mom 2).congr (Filter.Eventually.of_forall fun ξ ↦ by
        simp [momE0])
    have hint3 : Integrable (fun ξ : ℝ ↦ ξ ^ 3 * momE0 ξ) :=
      (integrable_abs_pow_mul_exp_neg_half_mom 3).mono' (by dsimp [momE0]; fun_prop)
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (momE0_pos ξ)]
          dsimp only [momE0]; exact le_rfl)
    have hderiv_val : deriv (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' s 0 ξ') 0 2) 0 =
        -(Real.sqrt 2 / 4) * (∫ ξ : ℝ, ξ ^ 2 * momE0 ξ) := by
      have ht_d : deriv (fun s ↦ ∫ ξ : ℝ, ξ ^ 2 * momF2 0 s 0 ξ) 0 =
          ∫ ξ : ℝ, ξ ^ 2 * deriv (fun r ↦ momF2 0 r 0 ξ) 0 := by
        simpa [Pi.mul_apply] using ht_comm.2.deriv
      have hfn_eq : (fun s ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' s 0 ξ') 0 2) =
          fun s ↦ ∫ ξ : ℝ, ξ ^ 2 * momF2 0 s 0 ξ := by
        ext s; exact dvdmDirMoment_apply _ 0 2
      rw [hfn_eq, ht_d, hpt,
        integral_add (hint2.const_mul _) (hint3.const_mul _), integral_const_mul,
        integral_const_mul, hodd3, mul_zero, add_zero]
    have hpos_int : 0 < ∫ ξ : ℝ, ξ ^ 2 * momE0 ξ := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun ξ ↦
          mul_nonneg (sq_nonneg ξ) (by dsimp [momE0]; positivity))
        hint2).mpr ?_
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun ξ ↦ ξ ^ 2 * momE0 ξ) := fun ξ hξ ↦
        (mul_pos (pow_pos hξ 2) (by dsimp [momE0]; positivity)).ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    rw [hderiv_val]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hpos_int.ne'
  have hdx2_nz : fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 2) 0
      (dvdmSpatialProj hDx (l 0)) ≠ 0 := by
    let G' : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      fun y ξ ↦ ξ ^ 2 • fderiv ℝ (fun z ↦ momF2 0 0 z ξ) y
    have hx_meas' : AEStronglyMeasurable (G' 0) volume := by
      have heq : G' 0 = fun ξ ↦ (ξ ^ 2 * momDx2 0 0 0 ξ) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext ξ; dsimp only [G']; rw [(hf2_fderiv_x 0 0 0 ξ).fderiv, smul_smul]
      rw [heq]
      exact (((continuous_pow 2).mul (hdx2_cont 0 0 0)).smul continuous_const).aestronglyMeasurable
    have hx_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) Filter.univ_mem
      (Filter.Eventually.of_forall fun y ↦
        ((continuous_pow 2).mul (hf2_cont 0 0 y)).aestronglyMeasurable)
      (hf2_pow_int 0 0 0 2) hx_meas' (hx_bound_k 2).choose_spec.2
      (hx_bound_k 2).choose_spec.1
      (Filter.Eventually.of_forall fun ξ y _ ↦
        ((hf2_fderiv_x 0 0 y ξ).differentiableAt).hasFDerivAt.const_mul (ξ ^ 2))
    have hG'_int : Integrable (G' 0) :=
      (hx_bound_k 2).choose_spec.1.mono' hx_meas' ((hx_bound_k 2).choose_spec.2.mono fun ξ hξ ↦
        hξ 0 (Set.mem_univ 0))
    let v0_dir := dvdmSpatialProj hDx (l 0)
    let e_v : (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v0_dir
    have hv0_dir : v0_dir = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i; fin_cases i; simp [v0_dir, dvdmSpatialProj_apply, l, momDir]
    have hdx_val : fderiv ℝ (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 2) 0 v0_dir =
        (Real.sqrt 2 / 4) * (∫ ξ : ℝ, ξ ^ 2 * momE0 ξ) := by
      have hfd_eq : fderiv ℝ (fun y ↦ ∫ ξ : ℝ, ξ ^ 2 * momF2 0 0 y ξ) 0 = ∫ ξ : ℝ, G' 0 ξ := by
        simpa [Pi.mul_apply] using hx_fderiv.fderiv
      have hfn_eq : (fun y ↦ dvdmDirMoment (fun m' ξ' ↦ momF2 m' 0 y ξ') 0 2) =
          fun y ↦ ∫ ξ : ℝ, ξ ^ 2 * momF2 0 0 y ξ := by
        ext y; exact dvdmDirMoment_apply _ 0 2
      rw [hfn_eq]
      change e_v (fderiv ℝ (fun y ↦ ∫ ξ : ℝ, ξ ^ 2 * momF2 0 0 y ξ) 0) = _
      rw [hfd_eq, ← e_v.integral_comp_comm hG'_int, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      change (ξ ^ 2 • fderiv ℝ (fun z ↦ momF2 0 0 z ξ) 0) v0_dir = _
      rw [(hf2_fderiv_x 0 0 0 ξ).fderiv, hv0_dir, smul_smul, smul_apply, smul_eq_mul,
        PiLp.proj_apply, PiLp.single_apply]
      simp [momDx2, Real.cos_pi_div_four]; ring
    have hint2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * momE0 ξ) :=
      (integrable_abs_pow_mul_exp_neg_half_mom 2).congr (Filter.Eventually.of_forall fun ξ ↦ by
        simp [momE0])
    have hpos_int : 0 < ∫ ξ : ℝ, ξ ^ 2 * momE0 ξ := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun ξ ↦
          mul_nonneg (sq_nonneg ξ) (by dsimp [momE0]; positivity))
        hint2).mpr ?_
      have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun ξ ↦ ξ ^ 2 * momE0 ξ) := fun ξ hξ ↦
        (mul_pos (pow_pos hξ 2) (by dsimp [momE0]; positivity)).ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    rw [hdx_val]; exact mul_ne_zero (by positivity) hpos_int.ne'
  exact ⟨l, momF2, α, w0, v0, ϑ0, hl, hsol2, hparam, hdt2_nz, hdx2_nz, hev2⟩

end Papers.arxiv_2206_00572
