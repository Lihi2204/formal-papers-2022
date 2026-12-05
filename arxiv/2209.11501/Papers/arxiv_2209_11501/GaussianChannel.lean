module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang,
   Yaru Fu, Guanghua Yang, Shaodan Ma, "Outage Performance Analysis of HARQ-Aided Multi-RIS
   Systems", arXiv:2209.11501 (v1), https://arxiv.org/abs/2209.11501. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2209_11501.SystemModel
public import PaperLib.Probability.Distributions.MonotonePushforward
public import PaperLib.Probability.Distributions.GaussianSum
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution

/-!
# Complex Gaussian Composite Channel Law and Canonical Product Probability Spaces

This module derives from first principles the circularly symmetric complex Gaussian distribution of
the composite multi-RIS channel $h_l \sim \mathcal{CN}(\mu(\boldsymbol{\theta}), \Psi_{gNLoS})$
and the resulting noncentral $\chi^2$ channel-gain laws from mutually independent standard complex
Gaussian NLoS link fading variables $\widetilde{h}^{s,d}, \widetilde{h}_{k,n}^{(r,d)} \sim
\mathcal{CN}(0, 1)$, together with canonical single-round and $L$-round product probability
spaces.

## Main declarations

* `Papers.arxiv_2209_11501.stdComplexGaussianMeasure_map_unit_mul`,
  `Papers.arxiv_2209_11501.map_toLp_re_im_stdComplexGaussianMeasure`,
  `Papers.arxiv_2209_11501.hasLaw_toLp_re_im_mul_of_stdComplexGaussian`: Circular symmetry and
  2D real Euclidean Gaussian pushforward of `ProbabilityTheory.stdComplexGaussianMeasure`.
* `Papers.arxiv_2209_11501.iIndepFun_block_comp`: General block-independence theorem showing
  that measurable functions of disjoint blocks of a mutually independent doubly indexed random
  family `Z : (ι × κ) → Ω → β` remain mutually independent.
* `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasEquivChannelLaw_iff`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw.hasLaw_re`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw.hasLaw_im`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw.indepFun_re_im`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasEquivChannelLaw_iff_indepFun_re_im`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasEquivChannelLaw_equivChannel`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.iIndepFun_equivChannel_of_fading`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasEquivChannelLaw_equivChannel_of_fading`: Complex
  Gaussian composite channel law $\mathcal{CN}(\mu(\boldsymbol{\theta}), \Psi_{gNLoS})$ and its
  joint derivation across $L$ HARQ rounds from independent $\mathcal{CN}(0, 1)$ fading links.
* `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw.hasLaw_norm_sq_div_psiGNLoS`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasLaw_sum_norm_sq_div_psiGNLoS`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasLaw_sum_norm_sq_div_psiGNLoS_of_fading`: Noncentral
  chi-squared laws of normalized single-round and $L$-round accumulated channel gains.
* `Papers.arxiv_2209_11501.MultiRISNetwork.RoundFadingSample`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.roundFadingMeasure`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.canonicalRoundChannel`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasEquivChannelLaw_canonicalRoundChannel`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.MultiRoundFadingSample`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.multiRoundFadingMeasure`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.canonicalMultiRoundChannel`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.iIndepFun_canonicalMultiRoundChannel`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasEquivChannelLaw_canonicalMultiRoundChannel`:
  Canonical single-round and $L$-round product probability spaces for multi-RIS NLoS fading.

## Source correspondence

* `HARQ_RIS.tex`, Section II, lines
  124–140 (Eqs. (2)–(4)):
  `MultiRISNetwork.hasEquivChannelLaw_equivChannel`,
  `MultiRISNetwork.iIndepFun_equivChannel_of_fading`,
  `MultiRISNetwork.hasEquivChannelLaw_equivChannel_of_fading`.
* `HARQ_RIS.tex`, Section III and Appendix A
  (`\label{app:proof_Theorem_II}`, line 439):
  `MultiRISNetwork.HasEquivChannelLaw.hasLaw_norm_sq_div_psiGNLoS`,
  `MultiRISNetwork.hasLaw_sum_norm_sq_div_psiGNLoS`,
  `MultiRISNetwork.hasLaw_sum_norm_sq_div_psiGNLoS_of_fading`, and canonical fading spaces.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ComplexOrder

namespace Papers.arxiv_2209_11501

/-! ### Circular Symmetry and 2D Euclidean Gaussian Pushforwards -/

/-- Circular symmetry of `stdComplexGaussianMeasure`: multiplication by any unit-modulus complex
number $u \in \mathbb{C}$ preserves $\mathcal{CN}(0, 1)$. -/
theorem stdComplexGaussianMeasure_map_unit_mul {u : ℂ} (hu : ‖u‖ = 1) :
    stdComplexGaussianMeasure.map (fun z : ℂ ↦ u * z) = stdComplexGaussianMeasure := by
  have hrot :=
    TauCeti.Probability.properComplexGaussianMeasure_centered_rotation
      (1 : Matrix (Fin 1) (Fin 1) ℂ) hu
  have hmap := congrArg (fun μ : Measure (Fin 1 → ℂ) ↦ μ.map (fun w ↦ w 0)) hrot
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  rw [stdComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), ← hmap]
  rfl

/-- Viewing `stdComplexGaussianMeasure` in 2D real Euclidean coordinates
`z ↦ WithLp.toLp 2 ![z.re, z.im]` yields `multivariateGaussian 0 ((2⁻¹ : ℝ) • 1)`. -/
theorem map_toLp_re_im_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map (fun z : ℂ ↦ WithLp.toLp 2 ![z.re, z.im]) =
      multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [stdComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have h :=
    TauCeti.Probability.map_finTwo_re_im_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one 0
  have hzero : WithLp.toLp 2 ![((0 : Fin 1 → ℂ) 0).re, ((0 : Fin 1 → ℂ) 0).im] = 0 := by
    ext i
    fin_cases i <;> simp
  have hcov : (((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re / 2) = (2⁻¹ : ℝ) := by
    simp [div_eq_mul_inv]
  simpa only [Function.comp_def, hzero, hcov] using h

/-- If $Z \sim \mathcal{CN}(0, 1)$, $a \in \mathbb{R}$, and $\|u\| = 1$, then the 2D Euclidean
coordinate vector of $a u Z$ has centered isotropic multivariate Gaussian law with covariance
$(a^2 / 2) I_2$. -/
theorem hasLaw_toLp_re_im_mul_of_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} (hZ : HasLaw Z stdComplexGaussianMeasure P)
    (a : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![((a : ℂ) * u * Z ω).re, ((a : ℂ) * u * Z ω).im])
      (multivariateGaussian 0 ((a ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P := by
  have hrot : HasLaw (fun ω ↦ u * Z ω) stdComplexGaussianMeasure P :=
    (HasLaw.mk (by fun_prop) (stdComplexGaussianMeasure_map_unit_mul hu)).fun_comp hZ
  have hplanar :
      HasLaw (fun ω ↦ WithLp.toLp 2 ![(u * Z ω).re, (u * Z ω).im])
        (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P :=
    (HasLaw.mk (by fun_prop) map_toLp_re_im_stdComplexGaussianMeasure).fun_comp hrot
  have hpsd : (((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hscale :=
    TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hpsd 0 a
  simp only [smul_zero, add_zero, zero_add, smul_smul] at hscale
  have hscale_law :
      HasLaw (fun ω ↦ a • WithLp.toLp 2 ![(u * Z ω).re, (u * Z ω).im])
        (multivariateGaussian 0 ((a ^ 2 * 2⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P :=
    (HasLaw.mk (by fun_prop) hscale).fun_comp hplanar
  have hfun :
      (fun ω ↦ WithLp.toLp 2 ![((a : ℂ) * u * Z ω).re, ((a : ℂ) * u * Z ω).im]) =
        fun ω ↦ a • WithLp.toLp 2 ![(u * Z ω).re, (u * Z ω).im] := by
    funext ω
    ext i
    fin_cases i <;> simp [mul_assoc]
  simpa only [hfun, div_eq_mul_inv] using hscale_law

/-- An isotropic multivariate Gaussian `multivariateGaussian m (v • 1)` with `v ≥ 0` is the
`WithLp.toLp 2` pushforward of the product of independent `gaussianReal (m i) v.toNNReal`
coordinate laws. -/
theorem multivariateGaussian_smul_one_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 ≤ v) :
    multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun i : ι ↦ gaussianReal (m i) (Real.toNNReal v)).map (WithLp.toLp 2) := by
  have h1 :=
    TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one m (Real.sqrt v)
  simp only [smul_zero, add_zero, Real.sq_sqrt hv] at h1
  rw [← h1, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcoord (i : ι) :
      (gaussianReal 0 1).map (fun x : ℝ ↦ m i + Real.sqrt v * x) =
        gaussianReal (m i) (Real.toNNReal v) := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hv, Real.coe_toNNReal v hv]
  have hpi :
      (Measure.pi fun i : ι ↦ gaussianReal (m i) (Real.toNNReal v)) =
        (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
          (fun (x : ι → ℝ) (i : ι) ↦ m i + Real.sqrt v * x i) := by
    have : ∀ i : ι,
        SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ m i + Real.sqrt v * x)) :=
      fun i ↦ by
        rw [hcoord i]
        infer_instance
    conv_lhs => simp only [← hcoord]
    exact (Measure.pi_map_pi fun _ ↦ by fun_prop).symm
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-! ### Block Independence Helper -/

/-- Given a mutually independent doubly indexed family `Z : (ι × κ) → Ω → β` on finite index
types `ι` and `κ` and measurable functions `g : ∀ i : ι, (κ → β) → γ i`, the block-level random
variables `i ↦ (ω ↦ g i (fun k ↦ Z (i, k) ω))` are mutually independent. -/
theorem iIndepFun_block_comp {ι κ Ω β : Type*} [Finite ι] [Finite κ]
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {Z : (ι × κ) → Ω → β} (hindep : iIndepFun Z P) (hZ : ∀ p, AEMeasurable (Z p) P)
    {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    (g : ∀ i : ι, (κ → β) → γ i) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i ω ↦ g i (fun k ↦ Z (i, k) ω)) P := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have (p : ι × κ) : IsProbabilityMeasure (P.map (Z p)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ p) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hmap_pair :
      P.map (fun ω (p : ι × κ) ↦ Z p ω) = Measure.pi (fun p : ι × κ ↦ P.map (Z p)) :=
    hindep.map_fun_eq_pi_map hZ
  let μblock : ι → Measure (κ → β) := fun i ↦ Measure.pi (fun k : κ ↦ P.map (Z (i, k)))
  have hmeas_uncurry : Measurable (Function.uncurry : (ι → κ → β) → (ι × κ → β)) :=
    measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hmeas_curry : Measurable (Function.curry : (ι × κ → β) → (ι → κ → β)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun k ↦ measurable_pi_apply (i, k)
  have huncurry :
      (Measure.pi μblock).map Function.uncurry = Measure.pi (fun p : ι × κ ↦ P.map (Z p)) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hmeas_uncurry (MeasurableSet.univ_pi hs)]
    have hpre :
        (Function.uncurry : (ι → κ → β) → (ι × κ → β)) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i : ι ↦ Set.univ.pi (fun k : κ ↦ s (i, k))) := by
      ext f
      simp [Function.uncurry]
    rw [hpre, Measure.pi_pi]
    have hprod_in : ∀ i : ι,
        μblock i (Set.univ.pi (fun k : κ ↦ s (i, k))) = ∏ k : κ, P.map (Z (i, k)) (s (i, k)) :=
      fun i ↦ Measure.pi_pi (fun k : κ ↦ P.map (Z (i, k))) (fun k ↦ s (i, k))
    simp_rw [hprod_in]
    exact (Fintype.prod_prod_type (fun p : ι × κ ↦ P.map (Z p) (s p))).symm
  have hblock_eq : P.map (fun ω (i : ι) (k : κ) ↦ Z (i, k) ω) = Measure.pi μblock := by
    have hcomp_fun :
        (fun ω (i : ι) (k : κ) ↦ Z (i, k) ω) =
          Function.curry ∘ (fun ω (p : ι × κ) ↦ Z p ω) := rfl
    have hae_pair : AEMeasurable (fun ω (p : ι × κ) ↦ Z p ω) P := by
      refine aemeasurable_pi_iff.2 fun p ↦ hZ p
    rw [hcomp_fun, ← AEMeasurable.map_map_of_aemeasurable hmeas_curry.aemeasurable hae_pair,
      hmap_pair, ← huncurry, Measure.map_map hmeas_curry hmeas_uncurry]
    have hcu : (Function.curry : (ι × κ → β) → (ι → κ → β)) ∘ Function.uncurry = id := by
      funext f
      rfl
    rw [hcu, Measure.map_id]
  have hmarg : ∀ i : ι, P.map (fun ω (k : κ) ↦ Z (i, k) ω) = μblock i := by
    intro i
    have hev :
        (fun ω (k : κ) ↦ Z (i, k) ω) =
          Function.eval i ∘ (fun ω (j : ι) (k : κ) ↦ Z (j, k) ω) := rfl
    have hae_mat : AEMeasurable (fun ω (j : ι) (k : κ) ↦ Z (j, k) ω) P :=
      aemeasurable_pi_iff.2 fun j ↦ aemeasurable_pi_iff.2 fun k ↦ hZ (j, k)
    rw [hev, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hae_mat,
      hblock_eq, (measurePreserving_eval μblock i).map_eq]
  have hindep_rows : iIndepFun (fun i : ι ↦ fun ω (k : κ) ↦ Z (i, k) ω) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ aemeasurable_pi_iff.2 fun k ↦ hZ (i, k))).2 ?_
    simpa only [hmarg] using hblock_eq
  exact hindep_rows.comp g hg

/-! ### Complex Gaussian Composite Channel Law and Noncentral Chi-Squared Gains -/

namespace MultiRISNetwork

variable {K : ℕ}

/-- A complex random variable $h : \Omega \to \mathbb{C}$ obeys the composite multi-RIS channel
law $\mathcal{CN}(\mu(\boldsymbol{\theta}), \Psi_{gNLoS})$ under phase shift $\boldsymbol{\theta}$
if its 2D real Euclidean coordinate vector `ω ↦ WithLp.toLp 2 ![(h ω).re, (h ω).im]` has the
isotropic planar Gaussian law with mean `![(net.losMean θ).re, (net.losMean θ).im]` and covariance
$(\Psi_{gNLoS} / 2) I_2$. -/
def HasEquivChannelLaw (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {Ω : Type*} [MeasurableSpace Ω] (h : Ω → ℂ) (P : Measure Ω) : Prop :=
  HasLaw (fun ω ↦ WithLp.toLp 2 ![(h ω).re, (h ω).im])
    (multivariateGaussian (WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im])
      ((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P

/-- Unfolding characterization of `HasEquivChannelLaw`. -/
@[simp, grind =]
theorem hasEquivChannelLaw_iff (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {Ω : Type*} [MeasurableSpace Ω] (h : Ω → ℂ) (P : Measure Ω) :
    net.HasEquivChannelLaw θ h P ↔
      HasLaw (fun ω ↦ WithLp.toLp 2 ![(h ω).re, (h ω).im])
        (multivariateGaussian (WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im])
          ((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P :=
  Iff.rfl

/-- If `h` satisfies `net.HasEquivChannelLaw θ h P`, its real part `(h ω).re` has Gaussian law
$\mathcal{N}(\mathrm{Re}(\mu(\boldsymbol{\theta})), \Psi_{gNLoS} / 2)$. -/
theorem HasEquivChannelLaw.hasLaw_re {net : MultiRISNetwork K} {θ : net.PhaseShift}
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω}
    (hh : net.HasEquivChannelLaw θ h P) :
    HasLaw (fun ω ↦ (h ω).re)
      (gaussianReal (net.losMean θ).re (Real.toNNReal (net.psiGNLoS / 2))) P := by
  have hv : 0 ≤ net.psiGNLoS / 2 := (half_pos net.psiGNLoS_pos).le
  have hmap :
      (multivariateGaussian (WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im])
        ((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
        gaussianReal (net.losMean θ).re (Real.toNNReal (net.psiGNLoS / 2)) := by
    rw [multivariateGaussian_smul_one_eq_map_pi _ hv,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, WithLp.ofLp_toLp, Matrix.cons_val_zero] using
      (measurePreserving_eval
        (fun i : Fin 2 ↦
          gaussianReal
            ((WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im] :
              EuclideanSpace ℝ (Fin 2)) i)
            (Real.toNNReal (net.psiGNLoS / 2))) 0).map_eq
  exact (HasLaw.mk (by fun_prop) hmap).fun_comp ((hasEquivChannelLaw_iff _ _ _ _).mp hh)

/-- If `h` satisfies `net.HasEquivChannelLaw θ h P`, its imaginary part `(h ω).im` has Gaussian law
$\mathcal{N}(\mathrm{Im}(\mu(\boldsymbol{\theta})), \Psi_{gNLoS} / 2)$. -/
theorem HasEquivChannelLaw.hasLaw_im {net : MultiRISNetwork K} {θ : net.PhaseShift}
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω}
    (hh : net.HasEquivChannelLaw θ h P) :
    HasLaw (fun ω ↦ (h ω).im)
      (gaussianReal (net.losMean θ).im (Real.toNNReal (net.psiGNLoS / 2))) P := by
  have hv : 0 ≤ net.psiGNLoS / 2 := (half_pos net.psiGNLoS_pos).le
  have hmap :
      (multivariateGaussian (WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im])
        ((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) =
        gaussianReal (net.losMean θ).im (Real.toNNReal (net.psiGNLoS / 2)) := by
    rw [multivariateGaussian_smul_one_eq_map_pi _ hv,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using
      (measurePreserving_eval
        (fun i : Fin 2 ↦
          gaussianReal
            ((WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im] :
              EuclideanSpace ℝ (Fin 2)) i)
            (Real.toNNReal (net.psiGNLoS / 2))) 1).map_eq
  exact (HasLaw.mk (by fun_prop) hmap).fun_comp ((hasEquivChannelLaw_iff _ _ _ _).mp hh)

/-- If `h` satisfies `net.HasEquivChannelLaw θ h P`, then `h` is `P`-a.e. measurable. -/
theorem HasEquivChannelLaw.aemeasurable {net : MultiRISNetwork K} {θ : net.PhaseShift}
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω}
    (hh : net.HasEquivChannelLaw θ h P) :
    AEMeasurable h P := by
  have hfun : h = (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I) ∘
      (fun ω ↦ WithLp.toLp 2 ![(h ω).re, (h ω).im]) := by
    funext ω
    simp [Complex.re_add_im]
  rw [hfun]
  exact (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
    (x 0 : ℂ) + (x 1 : ℂ) * Complex.I).comp_aemeasurable
      (HasLaw.aemeasurable ((hasEquivChannelLaw_iff _ _ _ _).mp hh))

/-- If `h` satisfies `net.HasEquivChannelLaw θ h P`, its real and imaginary parts are independent
under `P`. -/
theorem HasEquivChannelLaw.indepFun_re_im {net : MultiRISNetwork K} {θ : net.PhaseShift}
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω} [IsFiniteMeasure P]
    (hh : net.HasEquivChannelLaw θ h P) :
    IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P := by
  have hv : 0 ≤ net.psiGNLoS / 2 := (half_pos net.psiGNLoS_pos).le
  let m₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im]
  let μ : Fin 2 → Measure ℝ := fun i ↦
    gaussianReal (m₀ i) (Real.toNNReal (net.psiGNLoS / 2))
  have hpi_indep :
      IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1) (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun
      (by decide : (0 : Fin 2) ≠ 1)
  have hpi_prod :
      (Measure.pi μ).map (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) = (μ 0).prod (μ 1) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map (μ := Measure.pi μ)
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable).mp hpi_indep
    rwa [(measurePreserving_eval μ 0).map_eq, (measurePreserving_eval μ 1).map_eq] at h1
  have hre : AEMeasurable (fun ω ↦ (h ω).re) P := hh.hasLaw_re.aemeasurable
  have him : AEMeasurable (fun ω ↦ (h ω).im) P := hh.hasLaw_im.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hre him, hh.hasLaw_re.map_eq, hh.hasLaw_im.map_eq]
  have hcomp :
      (fun ω ↦ ((h ω).re, (h ω).im)) =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) ∘
          (fun ω ↦ WithLp.toLp 2 ![(h ω).re, (h ω).im]) := by
    funext ω
    simp
  have hh' := (hasEquivChannelLaw_iff _ _ _ _).mp hh
  rw [hcomp,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (HasLaw.aemeasurable hh'),
    hh'.map_eq, multivariateGaussian_smul_one_eq_map_pi m₀ hv,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, WithLp.ofLp_toLp, μ, m₀, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] using hpi_prod

/-- Equivalence between `net.HasEquivChannelLaw θ h P` and independent real and imaginary parts with
1D Gaussian laws $\mathcal{N}(\mathrm{Re}(\mu(\boldsymbol{\theta})), \Psi_{gNLoS} / 2)$ and
$\mathcal{N}(\mathrm{Im}(\mu(\boldsymbol{\theta})), \Psi_{gNLoS} / 2)$. -/
theorem hasEquivChannelLaw_iff_indepFun_re_im (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω} [IsFiniteMeasure P] :
    net.HasEquivChannelLaw θ h P ↔
      IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P ∧
        HasLaw (fun ω ↦ (h ω).re)
          (gaussianReal (net.losMean θ).re (Real.toNNReal (net.psiGNLoS / 2))) P ∧
        HasLaw (fun ω ↦ (h ω).im)
          (gaussianReal (net.losMean θ).im (Real.toNNReal (net.psiGNLoS / 2))) P := by
  refine ⟨fun hh ↦ ⟨hh.indepFun_re_im, hh.hasLaw_re, hh.hasLaw_im⟩, ?_⟩
  rintro ⟨hind, hre, him⟩
  have hv : 0 ≤ net.psiGNLoS / 2 := (half_pos net.psiGNLoS_pos).le
  let m₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im]
  let μ : Fin 2 → Measure ℝ := fun i ↦
    gaussianReal (m₀ i) (Real.toNNReal (net.psiGNLoS / 2))
  have hpi_indep :
      IndepFun (fun x : Fin 2 → ℝ ↦ x 0) (fun x : Fin 2 → ℝ ↦ x 1) (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).indepFun
      (by decide : (0 : Fin 2) ≠ 1)
  have hpi_prod :
      (Measure.pi μ).map (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) = (μ 0).prod (μ 1) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map (μ := Measure.pi μ)
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable).mp hpi_indep
    rwa [(measurePreserving_eval μ 0).map_eq, (measurePreserving_eval μ 1).map_eq] at h1
  have hprod_law : HasLaw (fun ω ↦ ((h ω).re, (h ω).im)) ((μ 0).prod (μ 1)) P := by
    refine ⟨hre.aemeasurable.prodMk him.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hre.aemeasurable him.aemeasurable).mp hind,
      hre.map_eq, him.map_eq]
    rfl
  have hmap_toLp :
      ((μ 0).prod (μ 1)).map (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) =
        multivariateGaussian m₀ ((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [← hpi_prod, Measure.map_map (by fun_prop) (by fun_prop),
      multivariateGaussian_smul_one_eq_map_pi m₀ hv]
    congr 1
    funext x
    ext i
    fin_cases i <;> simp
  rw [hasEquivChannelLaw_iff]
  exact (HasLaw.mk (by fun_prop) hmap_toLp).fun_comp hprod_law

/-- First-principles derivation of the composite channel law: when the normalized NLoS fading
components $\widetilde{h}^{s,d}$ and $\widetilde{h}_{k,n}^{(r,d)}$ are mutually independent
$\mathcal{CN}(0, 1)$ random variables, the equivalent S–D channel
`ω ↦ net.equivChannel θ (hTildeSD ω) (fun k n ↦ hTildeRD k n ω)` satisfies
`net.HasEquivChannelLaw θ`. -/
theorem hasEquivChannelLaw_equivChannel (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {hTildeSD : Ω → ℂ} {hTildeRD : ∀ k : Fin K, Fin (net.N k) → Ω → ℂ}
    (hindep :
      iIndepFun
        (fun idx : Option (Σ k : Fin K, Fin (net.N k)) ↦
          Option.elim idx hTildeSD (fun p ↦ hTildeRD p.1 p.2)) P)
    (hSD : HasLaw hTildeSD stdComplexGaussianMeasure P)
    (hRD : ∀ (k : Fin K) (n : Fin (net.N k)), HasLaw (hTildeRD k n) stdComplexGaussianMeasure P) :
    net.HasEquivChannelLaw θ
      (fun ω ↦ net.equivChannel θ (hTildeSD ω) (fun k n ↦ hTildeRD k n ω)) P := by
  let ι := Option (Σ k : Fin K, Fin (net.N k))
  let a : ι → ℝ := fun idx ↦
    Option.elim idx
      (Real.sqrt (net.betaSD / (net.kappaSD + 1)))
      (fun p ↦ Real.sqrt (net.betaRD p.1 * net.betaSR p.1 / (net.kappaRD p.1 + 1)))
  let u : ι → ℂ := fun idx ↦
    Option.elim idx 1
      (fun p ↦ Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) * net.losSR p.1 p.2)
  let Z : ι → Ω → ℂ := fun idx ↦
    Option.elim idx hTildeSD (fun p ↦ hTildeRD p.1 p.2)
  let X : ι → Ω → EuclideanSpace ℝ (Fin 2) := fun idx ω ↦
    WithLp.toLp 2 ![((a idx : ℂ) * u idx * Z idx ω).re, ((a idx : ℂ) * u idx * Z idx ω).im]
  let S : ι → Matrix (Fin 2) (Fin 2) ℝ := fun idx ↦
    (a idx ^ 2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hu (idx : ι) : ‖u idx‖ = 1 := by
    cases idx with
    | none => simp [u]
    | some p =>
      dsimp [u]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        net.norm_losSR p.1 p.2, mul_one]
  have hZ (idx : ι) : HasLaw (Z idx) stdComplexGaussianMeasure P := by
    cases idx with
    | none => exact hSD
    | some p => exact hRD p.1 p.2
  have hX (idx : ι) : HasLaw (X idx) (multivariateGaussian 0 (S idx)) P :=
    hasLaw_toLp_re_im_mul_of_stdComplexGaussian (hZ idx) (a idx) (hu idx)
  have hS (idx : ι) : (S idx).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg (sq_nonneg _) zero_le_two)
  have hindepX : iIndepFun X P :=
    hindep.comp
      (fun idx z ↦ WithLp.toLp 2 ![((a idx : ℂ) * u idx * z).re, ((a idx : ℂ) * u idx * z).im])
      (fun _ ↦ by fun_prop)
  have hsumX : HasLaw (∑ idx : ι, X idx) (multivariateGaussian 0 (∑ idx : ι, S idx)) P :=
    hindepX.hasLaw_sum_multivariateGaussian_zero hX hS
  have hsum_a_sq : ∑ idx : ι, a idx ^ 2 = net.psiGNLoS := by
    rw [Fintype.sum_option, net.psiGNLoS_eq_double_sum]
    congr 1
    · dsimp [a]
      exact Real.sq_sqrt (div_nonneg net.betaSD_pos.le net.kappaSD_add_one_pos.le)
    · rw [← (Finset.sum_sigma' Finset.univ (fun k ↦ (Finset.univ : Finset (Fin (net.N k))))
        (fun k _ ↦ net.betaRD k * net.betaSR k / (net.kappaRD k + 1))).symm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [a]
      exact Real.sq_sqrt
        (div_nonneg (mul_nonneg (net.betaRD_pos p.1).le (net.betaSR_pos p.1).le)
          (net.kappaRD_add_one_pos p.1).le)
  have hsumS :
      ∑ idx : ι, S idx = (net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp [S]
    rw [← Finset.sum_smul, ← Finset.sum_div, hsum_a_sq]
  rw [hsumS] at hsumX
  let m₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im]
  have hpsd_tot : (((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef :=
    Matrix.PosSemidef.one.smul (half_pos net.psiGNLoS_pos).le
  have hshift :=
    TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hpsd_tot m₀ 1
  simp only [smul_zero, add_zero, one_pow, one_smul] at hshift
  have hshift_law :
      HasLaw (fun ω ↦ m₀ + (∑ idx : ι, X idx) ω)
        (multivariateGaussian m₀ ((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P :=
    (HasLaw.mk (by fun_prop) hshift).fun_comp hsumX
  have hsum_complex (ω : Ω) :
      net.nlosComponent θ (hTildeSD ω) (fun k n ↦ hTildeRD k n ω) =
        ∑ idx : ι, (a idx : ℂ) * u idx * Z idx ω := by
    rw [Fintype.sum_option, nlosComponent_def]
    congr 1
    · dsimp [a, u, Z]
      ring
    · rw [← (Finset.sum_sigma' Finset.univ (fun k ↦ (Finset.univ : Finset (Fin (net.N k))))
        (fun k n ↦
          (Real.sqrt (net.betaRD k * net.betaSR k / (net.kappaRD k + 1)) : ℂ) *
            hTildeRD k n ω * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n)).symm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [a, u, Z]
      ring
  have hfun :
      (fun ω ↦
        WithLp.toLp 2
          ![(net.equivChannel θ (hTildeSD ω) (fun k n ↦ hTildeRD k n ω)).re,
            (net.equivChannel θ (hTildeSD ω) (fun k n ↦ hTildeRD k n ω)).im]) =
        fun ω ↦ m₀ + (∑ idx : ι, X idx) ω := by
    funext ω
    rw [net.equivChannel_eq_losMean_add_nlosComponent, hsum_complex]
    ext i
    fin_cases i <;> simp [m₀, X, Complex.re_sum, Complex.im_sum]
  rw [hasEquivChannelLaw_iff, hfun]
  exact hshift_law

/-- Given a jointly independent multi-round NLoS fading family
`Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ`, the resulting equivalent S–D channels
`fun l ω ↦ net.equivChannel θ (Z (l, none) ω) (fun k n ↦ Z (l, some ⟨k, n⟩) ω)` across the $L$
HARQ rounds are mutually independent. -/
theorem iIndepFun_equivChannel_of_fading (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ}
    (hindep : iIndepFun Z P) (hZ : ∀ p, AEMeasurable (Z p) P) :
    iIndepFun
      (fun l ω ↦ net.equivChannel θ (Z (l, none) ω) (fun k n ↦ Z (l, some ⟨k, n⟩) ω)) P := by
  let g : Fin L → (Option (Σ k : Fin K, Fin (net.N k)) → ℂ) → ℂ :=
    fun _ z ↦ net.equivChannel θ (z none) (fun k n ↦ z (some ⟨k, n⟩))
  have hg : ∀ l : Fin L, Measurable (g l) := fun _ ↦ by
    have hfun :
        (fun z : Option (Σ k : Fin K, Fin (net.N k)) → ℂ ↦
          net.equivChannel θ (z none) (fun k n ↦ z (some ⟨k, n⟩))) =
        fun z ↦ net.losMean θ + net.nlosComponent θ (z none) (fun k n ↦ z (some ⟨k, n⟩)) := by
      funext z
      exact net.equivChannel_eq_losMean_add_nlosComponent θ (z none) (fun k n ↦ z (some ⟨k, n⟩))
    dsimp [g]
    rw [hfun]
    simp only [nlosComponent_def]
    fun_prop
  exact iIndepFun_block_comp hindep hZ g hg

/-- Given a jointly independent multi-round NLoS fading family
`Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ` of $\mathcal{CN}(0, 1)$ random
variables, every HARQ round `l : Fin L` obeys `net.HasEquivChannelLaw θ`. -/
theorem hasEquivChannelLaw_equivChannel_of_fading (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ}
    (hindep : iIndepFun Z P) (hZ : ∀ p, HasLaw (Z p) stdComplexGaussianMeasure P)
    (l : Fin L) :
    net.HasEquivChannelLaw θ
      (fun ω ↦ net.equivChannel θ (Z (l, none) ω) (fun k n ↦ Z (l, some ⟨k, n⟩) ω)) P := by
  have hindep_l :
      iIndepFun
        (fun idx : Option (Σ k : Fin K, Fin (net.N k)) ↦
          Option.elim idx (Z (l, none)) (fun p ↦ Z (l, some p))) P := by
    refine (hindep.precomp (g := fun idx ↦ (l, idx)) (fun a b h ↦ by cases h; rfl)).congr
      fun idx ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    cases idx <;> rfl
  exact net.hasEquivChannelLaw_equivChannel θ hindep_l (hZ (l, none))
    (fun k n ↦ hZ (l, some ⟨k, n⟩))

/-- Single-round noncentral $\chi^2$ channel-gain theorem: if $h$ satisfies
`net.HasEquivChannelLaw θ h P`, then $|h|^2 / (\Psi_{gNLoS} / 2)$ follows
`TauCeti.Probability.noncentralChiSquaredMeasure` with $2$ degrees of freedom and noncentrality
parameter $2 \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}$. -/
theorem HasEquivChannelLaw.hasLaw_norm_sq_div_psiGNLoS {net : MultiRISNetwork K}
    {θ : net.PhaseShift} {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω}
    (hh : net.HasEquivChannelLaw θ h P) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2 / (net.psiGNLoS / 2))
      (TauCeti.Probability.noncentralChiSquaredMeasure 2
        (Real.toNNReal (2 * net.psiGLoS θ / net.psiGNLoS))) P := by
  let c : ℝ := (Real.sqrt (net.psiGNLoS / 2))⁻¹
  let m₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(net.losMean θ).re, (net.losMean θ).im]
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  have hc_sq : c ^ 2 * (net.psiGNLoS / 2) = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hpsd : (((net.psiGNLoS / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosSemidef :=
    Matrix.PosSemidef.one.smul hv_pos.le
  have hscale :=
    TauCeti.Probability.map_add_smul_multivariateGaussian m₀ hpsd 0 c
  simp only [zero_add, smul_smul, hc_sq, one_smul] at hscale
  have hscaled_law :
      HasLaw (fun ω ↦ c • WithLp.toLp 2 ![(h ω).re, (h ω).im])
        (multivariateGaussian (c • m₀) (1 : Matrix (Fin 2) (Fin 2) ℝ)) P :=
    (HasLaw.mk (by fun_prop) hscale).fun_comp ((hasEquivChannelLaw_iff _ _ _ _).mp hh)
  have hchi := hscaled_law.norm_sq_multivariateGaussian
  have hnorm_vec (z : ℂ) :
      ‖(WithLp.toLp 2 ![z.re, z.im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hmean_norm :
      (‖c • m₀‖₊ ^ 2 : ℝ≥0) = Real.toNNReal (2 * net.psiGLoS θ / net.psiGNLoS) := by
    apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnNorm, Real.coe_toNNReal _
      (div_nonneg (mul_nonneg zero_le_two (net.psiGLoS_nonneg θ)) net.psiGNLoS_pos.le),
      norm_smul, mul_pow, hnorm_vec (net.losMean θ), ← net.psiGLoS_def]
    dsimp [c]
    rw [sq_abs, inv_pow, Real.sq_sqrt hv_pos.le]
    ring
  have hfun :
      (fun ω ↦ ‖c • (WithLp.toLp 2 ![(h ω).re, (h ω).im] : EuclideanSpace ℝ (Fin 2))‖ ^ 2) =
        fun ω ↦ ‖h ω‖ ^ 2 / (net.psiGNLoS / 2) := by
    funext ω
    rw [norm_smul, mul_pow, hnorm_vec (h ω)]
    dsimp [c]
    rw [sq_abs, inv_pow, Real.sq_sqrt hv_pos.le]
    ring
  have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  simpa only [hcard2, hmean_norm, hfun] using hchi

/-- Multi-round noncentral $\chi^2$ accumulated channel-gain theorem: for $L$ mutually independent
HARQ rounds $h : \mathrm{Fin}\ L \to \Omega \to \mathbb{C}$ each satisfying
`net.HasEquivChannelLaw θ (h l) P`, the normalized accumulated channel gain
$Z = (\sum_{l=1}^L |h_l|^2) / (\Psi_{gNLoS} / 2)$ follows
`TauCeti.Probability.noncentralChiSquaredMeasure` with $2L$ degrees of freedom and noncentrality
parameter $2\xi = 2 L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}$. -/
theorem hasLaw_sum_norm_sq_div_psiGNLoS (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) :
    HasLaw (fun ω ↦ (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2))
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (L : ℝ))
        (Real.toNNReal (2 * net.xiParam θ L))) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : Fin L → Ω → ℝ := fun l ω ↦ ‖h l ω‖ ^ 2 / (net.psiGNLoS / 2)
  let l₀ : ℝ≥0 := Real.toNNReal (2 * net.psiGLoS θ / net.psiGNLoS)
  have hY (l : Fin L) : HasLaw (Y l) (TauCeti.Probability.noncentralChiSquaredMeasure 2 l₀) P :=
    (hlaw l).hasLaw_norm_sq_div_psiGNLoS
  have hindepY : iIndepFun Y P :=
    hindep.comp (fun _ z ↦ ‖z‖ ^ 2 / (net.psiGNLoS / 2)) (fun _ ↦ by fun_prop)
  have hfinset : ∀ s : Finset (Fin L),
      HasLaw (∑ l ∈ s, Y l)
        (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (s.card : ℝ)) (s.card • l₀)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_smul,
        TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
        TauCeti.Probability.chiSquaredMeasure_zero]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i t hi ih =>
      have hind_it : IndepFun (∑ j ∈ t, Y j) (Y i) P :=
        hindepY.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hY j).aemeasurable) hi
      have hadd :=
        ProbabilityTheory.IndepFun.hasLaw_add_noncentralChiSquaredMeasure
          hind_it.symm (hY i) ih zero_le_two (by positivity)
      have hdeg : (2 : ℝ) + 2 * (t.card : ℝ) = 2 * ((insert i t).card : ℝ) := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        ring
      have hnonc : l₀ + t.card • l₀ = (insert i t).card • l₀ := by
        rw [Finset.card_insert_of_notMem hi, add_nsmul, one_nsmul, add_comm]
      simpa only [Finset.sum_insert hi, hdeg, hnonc] using hadd
  have htot := hfinset Finset.univ
  have hcard : (Finset.univ : Finset (Fin L)).card = L := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hnonc_tot : L • l₀ = Real.toNNReal (2 * net.xiParam θ L) := by
    apply NNReal.eq
    have h1 : 0 ≤ 2 * net.psiGLoS θ / net.psiGNLoS :=
      div_nonneg (mul_nonneg zero_le_two (net.psiGLoS_nonneg θ)) net.psiGNLoS_pos.le
    have h2 : 0 ≤ 2 * net.xiParam θ L :=
      mul_nonneg zero_le_two (net.xiParam_nonneg θ L)
    rw [NNReal.coe_nsmul, Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2, net.xiParam_def]
    ring
  have hfun :
      (∑ l ∈ (Finset.univ : Finset (Fin L)), Y l) =
        fun ω ↦ (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2) := by
    funext ω
    simp [Y, Finset.sum_div]
  simpa only [hcard, hnonc_tot, hfun] using htot

/-- Noncentral $\chi^2$ accumulated channel-gain law derived directly from a jointly independent
$L$-round NLoS fading family `Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ` of
$\mathcal{CN}(0, 1)$ random variables. -/
theorem hasLaw_sum_norm_sq_div_psiGNLoS_of_fading (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ}
    (hindep : iIndepFun Z P) (hZ : ∀ p, HasLaw (Z p) stdComplexGaussianMeasure P) :
    HasLaw
      (fun ω ↦
        (∑ l : Fin L,
          ‖net.equivChannel θ (Z (l, none) ω) (fun k n ↦ Z (l, some ⟨k, n⟩) ω)‖ ^ 2) /
          (net.psiGNLoS / 2))
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (L : ℝ))
        (Real.toNNReal (2 * net.xiParam θ L))) P :=
  net.hasLaw_sum_norm_sq_div_psiGNLoS θ
    (net.iIndepFun_equivChannel_of_fading θ hindep fun p ↦ (hZ p).aemeasurable)
    (net.hasEquivChannelLaw_equivChannel_of_fading θ hindep hZ)

/-! ### Canonical Single-Round and Multi-Round Product Probability Spaces -/

/-- Sample space of normalized NLoS fading realizations
$(\widetilde{h}^{s,d}, (\widetilde{h}_{k,n}^{(r,d)})_{k,n})$ in a single HARQ round, indexed by
`Option (Σ k : Fin K, Fin (net.N k))`. -/
abbrev RoundFadingSample (net : MultiRISNetwork K) : Type :=
  Option (Σ k : Fin K, Fin (net.N k)) → ℂ

/-- Canonical product probability measure on `net.RoundFadingSample` under which all NLoS fading
components are independent $\mathcal{CN}(0, 1)$ random variables. -/
def roundFadingMeasure (net : MultiRISNetwork K) : Measure net.RoundFadingSample :=
  Measure.pi fun _ ↦ stdComplexGaussianMeasure

/-- Defining formula for `roundFadingMeasure`. -/
theorem roundFadingMeasure_def (net : MultiRISNetwork K) :
    net.roundFadingMeasure = Measure.pi fun _ ↦ stdComplexGaussianMeasure :=
  (rfl)

/-- `net.roundFadingMeasure` is a probability measure. -/
instance isProbabilityMeasure_roundFadingMeasure (net : MultiRISNetwork K) :
    IsProbabilityMeasure net.roundFadingMeasure := by
  rw [roundFadingMeasure_def]
  infer_instance

/-- Canonical composite S–D channel random variable $h_l$ on `net.RoundFadingSample`. -/
def canonicalRoundChannel (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (ω : net.RoundFadingSample) : ℂ :=
  net.equivChannel θ (ω none) (fun k n ↦ ω (some ⟨k, n⟩))

/-- Defining formula for `canonicalRoundChannel`. -/
@[simp, grind =]
theorem canonicalRoundChannel_def (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (ω : net.RoundFadingSample) :
    net.canonicalRoundChannel θ ω =
      net.equivChannel θ (ω none) (fun k n ↦ ω (some ⟨k, n⟩)) :=
  (rfl)

/-- The canonical composite S–D channel `net.canonicalRoundChannel θ` is measurable. -/
@[fun_prop]
theorem measurable_canonicalRoundChannel (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    Measurable (net.canonicalRoundChannel θ) := by
  have h :
      net.canonicalRoundChannel θ =
        fun ω : net.RoundFadingSample ↦
          net.losMean θ + net.nlosComponent θ (ω none) (fun k n ↦ ω (some ⟨k, n⟩)) := by
    funext ω
    rw [canonicalRoundChannel_def, equivChannel_eq_losMean_add_nlosComponent]
  rw [h]
  simp only [nlosComponent_def]
  fun_prop

/-- Under `net.roundFadingMeasure`, `net.canonicalRoundChannel θ` satisfies
`net.HasEquivChannelLaw θ`. -/
theorem hasEquivChannelLaw_canonicalRoundChannel (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    net.HasEquivChannelLaw θ (net.canonicalRoundChannel θ) net.roundFadingMeasure := by
  have hindep :
      iIndepFun
        (fun idx : Option (Σ k : Fin K, Fin (net.N k)) ↦
          Option.elim idx (fun ω : net.RoundFadingSample ↦ ω none)
            (fun p (ω : net.RoundFadingSample) ↦ ω (some ⟨p.1, p.2⟩)))
        net.roundFadingMeasure := by
    have hpi :
        iIndepFun (fun (idx : Option (Σ k : Fin K, Fin (net.N k)))
          (ω : net.RoundFadingSample) ↦ ω idx) net.roundFadingMeasure := by
      rw [roundFadingMeasure_def]
      exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    refine hpi.congr fun idx ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    cases idx <;> rfl
  have hSD : HasLaw (fun ω : net.RoundFadingSample ↦ ω none)
      stdComplexGaussianMeasure net.roundFadingMeasure := by
    rw [roundFadingMeasure_def]
    exact (measurePreserving_eval (fun _ ↦ stdComplexGaussianMeasure) none).hasLaw
  have hRD (k : Fin K) (n : Fin (net.N k)) :
      HasLaw (fun ω : net.RoundFadingSample ↦ ω (some (⟨k, n⟩ : Σ k : Fin K, Fin (net.N k))))
        stdComplexGaussianMeasure net.roundFadingMeasure := by
    rw [roundFadingMeasure_def]
    exact
      (measurePreserving_eval (fun _ ↦ stdComplexGaussianMeasure)
        (some (⟨k, n⟩ : Σ k : Fin K, Fin (net.N k)))).hasLaw
  exact net.hasEquivChannelLaw_equivChannel θ hindep hSD hRD

/-- Sample space of $L$ independent HARQ transmission rounds of multi-RIS NLoS fading. -/
abbrev MultiRoundFadingSample (net : MultiRISNetwork K) (L : ℕ) : Type :=
  Fin L → net.RoundFadingSample

/-- Canonical product probability measure across $L$ independent HARQ rounds. -/
def multiRoundFadingMeasure (net : MultiRISNetwork K) (L : ℕ) :
    Measure (net.MultiRoundFadingSample L) :=
  Measure.pi fun _ : Fin L ↦ net.roundFadingMeasure

/-- Defining formula for `multiRoundFadingMeasure`. -/
theorem multiRoundFadingMeasure_def (net : MultiRISNetwork K) (L : ℕ) :
    net.multiRoundFadingMeasure L = Measure.pi fun _ : Fin L ↦ net.roundFadingMeasure :=
  (rfl)

/-- `net.multiRoundFadingMeasure L` is a probability measure. -/
instance isProbabilityMeasure_multiRoundFadingMeasure (net : MultiRISNetwork K) (L : ℕ) :
    IsProbabilityMeasure (net.multiRoundFadingMeasure L) := by
  rw [multiRoundFadingMeasure_def]
  infer_instance

/-- Canonical composite S–D channel $h_l$ in the $l$-th HARQ round on
`net.MultiRoundFadingSample L`. -/
def canonicalMultiRoundChannel (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (l : Fin L) (ω : net.MultiRoundFadingSample L) : ℂ :=
  net.canonicalRoundChannel θ (ω l)

/-- Defining formula for `canonicalMultiRoundChannel`. -/
@[simp, grind =]
theorem canonicalMultiRoundChannel_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (l : Fin L) (ω : net.MultiRoundFadingSample L) :
    net.canonicalMultiRoundChannel θ L l ω = net.canonicalRoundChannel θ (ω l) :=
  (rfl)

/-- The canonical $L$-round composite channels `(net.canonicalMultiRoundChannel θ L l)_{l : Fin L}`
are mutually independent under `net.multiRoundFadingMeasure L`. -/
theorem iIndepFun_canonicalMultiRoundChannel (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) :
    iIndepFun (net.canonicalMultiRoundChannel θ L) (net.multiRoundFadingMeasure L) := by
  rw [multiRoundFadingMeasure_def]
  exact iIndepFun_pi (X := fun _ : Fin L ↦ net.canonicalRoundChannel θ)
    (fun _ ↦ (net.measurable_canonicalRoundChannel θ).aemeasurable)

/-- Each round $l \in \{1, \dots, L\}$ of `net.canonicalMultiRoundChannel θ L` satisfies
`net.HasEquivChannelLaw θ` under `net.multiRoundFadingMeasure L`. -/
theorem hasEquivChannelLaw_canonicalMultiRoundChannel (net : MultiRISNetwork K)
    (θ : net.PhaseShift) (L : ℕ) (l : Fin L) :
    net.HasEquivChannelLaw θ (net.canonicalMultiRoundChannel θ L l)
      (net.multiRoundFadingMeasure L) := by
  have heval :
      HasLaw (fun ω : net.MultiRoundFadingSample L ↦ ω l)
        net.roundFadingMeasure (net.multiRoundFadingMeasure L) := by
    rw [multiRoundFadingMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin L ↦ net.roundFadingMeasure) l).hasLaw
  exact (net.hasEquivChannelLaw_canonicalRoundChannel θ).fun_comp heval

end MultiRISNetwork

end Papers.arxiv_2209_11501
