module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2205_15710.ChannelAndSNR

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# UatF Mutual-Information Capacity Lower Bound

This module formalizes the Use-and-then-Forget (UatF) mutual-information capacity lower bound for
Anastasios Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis
Krikidis, *"Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and
Phase Errors"* (`arXiv:2205.15710v1`):

* `Papers.arxiv_2205_15710.uatf_mutualInfo_lower_bound`: for any cascaded channel `h_bar` with
  law `μ_h = P.map h_bar`, precoder `f`, independent data symbol `q ~ CN(0, 1)`, and independent
  receiver noise `z_n ~ CN(0, N₀)` (`N₀ > 0`, `ρ_dl > 0`), the received signal
  `y = √(ρ_dl) (h_barᴴ f(h_bar)) q + z_n` satisfies
  `log₂(1 + uatfSNR μ_h f (N₀ / ρ_dl)) ≤ I(q; y) / log 2` (Section III.A, Eqs. (5)--(7)).

## Main declarations

* `Papers.arxiv_2205_15710.uatf_mutualInfo_lower_bound`

## Source correspondence

* Section III.A (Eqs. (5)--(7) `\label{received}`):
  `uatf_mutualInfo_lower_bound`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2205_15710

/-! ### Private Complex-Gaussian Exponential Tilt and KL Finiteness Helpers -/

private lemma posDef_ofReal_smul_one_unit {εSq : ℝ} (hε : 0 < εSq) :
    ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ)).PosDef := by
  have heq : (εSq : ℂ) • (1 : Matrix Unit Unit ℂ) = Matrix.diagonal (fun _ ↦ (εSq : ℂ)) := by
    ext i j
    simp
  rw [heq]
  exact Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨hε, rfl⟩

private lemma properComplexGaussianPDFReal_unit (c s : ℂ) {εSq : ℝ} (hε : 0 < εSq) :
    properComplexGaussianPDFReal (fun _ : Unit ↦ c) ((εSq : ℂ) • 1) (fun _ : Unit ↦ s) =
      Real.exp (-(‖s - c‖ ^ 2 / εSq)) / (Real.pi * εSq) := by
  have hC := posDef_ofReal_smul_one_unit hε
  rw [properComplexGaussianPDFReal_of_posDef _ _ hC]
  have hεc : (εSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hinv : ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ))⁻¹ =
      (εSq⁻¹ : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    simp [hεc]
  have hdet : ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ)).det = (εSq : ℂ) := by
    rw [Matrix.det_smul, Fintype.card_unit, pow_one, Matrix.det_one, mul_one]
  have hquad :
      (star (fun _ : Unit ↦ s - c) ⬝ᵥ ((εSq : ℂ) • (1 : Matrix Unit Unit ℂ))⁻¹ *ᵥ
        (fun _ : Unit ↦ s - c)).re = ‖s - c‖ ^ 2 / εSq := by
    have hconj : star (s - c) * ((εSq⁻¹ : ℂ) * (s - c)) =
        (((‖s - c‖ ^ 2 / εSq : ℝ)) : ℂ) := by
      calc star (s - c) * ((εSq⁻¹ : ℂ) * (s - c))
          = (εSq⁻¹ : ℂ) * (star (s - c) * (s - c)) := by ring
        _ = (εSq⁻¹ : ℂ) * ((‖s - c‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        _ = ((‖s - c‖ ^ 2 / εSq : ℝ) : ℂ) := by push_cast; ring
    have hsum_dot : (star (fun _ : Unit ↦ s - c) ⬝ᵥ
        ((εSq⁻¹ : ℂ) • (1 : Matrix Unit Unit ℂ)) *ᵥ (fun _ : Unit ↦ s - c)) =
        star (s - c) * ((εSq⁻¹ : ℂ) * (s - c)) := by
      simp [dotProduct, Matrix.mulVec]
    rw [hinv, hsum_dot, hconj, Complex.ofReal_re]
  rw [hdet, Complex.ofReal_re, Fintype.card_unit, pow_one]
  congr 1; congr 1
  change -((star (fun _ : Unit ↦ s - c) ⬝ᵥ ((εSq : ℂ) • 1)⁻¹ *ᵥ (fun _ : Unit ↦ s - c)).re) =
    -(‖s - c‖ ^ 2 / εSq)
  rw [hquad]

private lemma lintegral_exp_sub_properComplexGaussianScalar (c : ℂ) {εSq : ℝ} (hε : 0 < εSq) :
    ∫⁻ s : ℂ, ENNReal.ofReal (Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq))
        ∂properComplexGaussianScalar =
      ENNReal.ofReal εSq := by
  rw [properComplexGaussianScalar_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hmul : (fun s : ℂ ↦ ENNReal.ofReal (Real.exp (-(‖s‖ ^ 2)) / Real.pi) *
      ENNReal.ofReal (Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq))) =
      fun s : ℂ ↦ ENNReal.ofReal εSq * properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
        (fun _ : Unit ↦ s) := by
    funext s
    rw [← ENNReal.ofReal_mul (by positivity), properComplexGaussianPDF_eq_ofReal,
      ← ENNReal.ofReal_mul hε.le, properComplexGaussianPDFReal_unit c s hε]
    congr 1
    have he : Real.exp (-(‖s‖ ^ 2)) * Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq) =
        Real.exp (-(‖s - c‖ ^ 2 / εSq)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (Real.exp (-(‖s‖ ^ 2)) / Real.pi) * Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)
        = (Real.exp (-(‖s‖ ^ 2)) * Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)) / Real.pi := by ring
      _ = Real.exp (-(‖s - c‖ ^ 2 / εSq)) / Real.pi := by rw [he]
      _ = εSq * (Real.exp (-(‖s - c‖ ^ 2 / εSq)) / (Real.pi * εSq)) := by
          field_simp [hε.ne', Real.pi_ne_zero]
  change ∫⁻ s : ℂ, ENNReal.ofReal (Real.exp (-(‖s‖ ^ 2)) / Real.pi) *
      ENNReal.ofReal (Real.exp (‖s‖ ^ 2 - ‖s - c‖ ^ 2 / εSq)) ∂volume = ENNReal.ofReal εSq
  rw [hmul, lintegral_const_mul _ (by fun_prop)]
  have hvol : ∫⁻ s : ℂ, properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
      (fun _ : Unit ↦ s) ∂volume =
      ∫⁻ z : Unit → ℂ, properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1) z ∂volume := by
    have hv := (volume_preserving_funUnique Unit ℂ).symm
    have hl := hv.lintegral_comp
      (measurable_properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1))
    have hpt : (fun s : ℂ ↦ properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
        (fun _ : Unit ↦ s)) =
        fun s : ℂ ↦ properComplexGaussianPDF (fun _ ↦ c) ((εSq : ℂ) • 1)
          (Equiv.funUnique Unit ℂ |>.symm s) := by
      funext s
      congr 1
    rw [hpt]
    exact hl
  rw [hvol, lintegral_properComplexGaussianPDF_eq_one _ (posDef_ofReal_smul_one_unit hε), mul_one]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private def complexToEuclid2 : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := by simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)) ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simpa using Complex.continuous_re
    · simpa using Complex.continuous_im
  continuous_invFun := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp
        ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))).mul
          continuous_const
    refine (h0.add h1).congr fun x ↦ ?_
    apply Complex.ext <;> simp

@[simp]
private lemma complexToEuclid2_apply (z : ℂ) :
    complexToEuclid2 z = WithLp.toLp 2 ![z.re, z.im] := rfl

private lemma inner_complexToEuclid2_self (z : ℂ) :
    ⟪complexToEuclid2 z, complexToEuclid2 z⟫ = ‖z‖ ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [complexToEuclid2_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

private lemma posDef_half_smul_one_fin2 {σSq : ℝ} (hσ : 0 < σSq) :
    ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (half_pos hσ)

private lemma toEuclideanLin_smul_one {n : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (r • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v = r • v := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma inv_smul_one_fin2 {r : ℝ} (hr : r ≠ 0) :
    ((r / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 / r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have h1 : (r / 2) * (2 / r) = 1 := by field_simp [hr]
  rw [h1, one_smul]

private lemma map_complexToEuclid2_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P) :
    (P.map Z).map complexToEuclid2 =
      multivariateGaussian 0 ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hC : ((σSq : ℂ) • (1 : Matrix Unit Unit ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 hσ.le)
  have hm := map_finTwo_re_im_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()
  have h0 : (!₂[((0 : Unit → ℂ) ()).re, ((0 : Unit → ℂ) ()).im] : EuclideanSpace ℝ (Fin 2)) =
      0 := by
    ext i
    fin_cases i <;> simp
  rw [h0] at hm
  have heq : (fun ω ↦ complexToEuclid2 (Z ω)) =
      (fun z : Unit → ℂ ↦ WithLp.toLp 2 ![(z ()).re, (z ()).im]) ∘ (fun ω (_ : Unit) ↦ Z ω) := rfl
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable complexToEuclid2.continuous.measurable.aemeasurable
    hZ_aem]
  change Measure.map (fun ω ↦ complexToEuclid2 (Z ω)) P = _
  rw [heq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_law.aemeasurable, hZ_law.map_eq]
  simpa using hm

private lemma map_complexToEuclid2_translate_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℂ} {σSq : ℝ} (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (g : ℂ) :
    ((P.map Z).map (fun z ↦ g + z)).map complexToEuclid2 =
      multivariateGaussian (complexToEuclid2 g)
        ((σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hS := posDef_half_smul_one_fin2 hσ
  have hcomp : complexToEuclid2 ∘ (fun z : ℂ ↦ g + z) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x +
        complexToEuclid2 g) ∘ complexToEuclid2 := by
    funext z
    simp [map_add, add_comm]
  rw [Measure.map_map complexToEuclid2.continuous.measurable (measurable_const_add g), hcomp,
    ← Measure.map_map (by fun_prop) complexToEuclid2.continuous.measurable,
    map_complexToEuclid2_of_properComplexGaussian hσ hZ_law]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hS.posSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (complexToEuclid2 g)
  simpa using haff

private lemma add_kernel_apply (νZ : Measure ℂ) [IsProbabilityMeasure νZ] (z : ℂ) :
    ((Kernel.id ×ₖ Kernel.const ℂ νZ).map (fun q : ℂ × ℂ ↦ q.1 + q.2)) z =
      νZ.map (fun w ↦ z + w) := by
  ext s hs
  rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_apply measurable_add hs,
    Measure.map_apply measurable_prodMk_left (measurable_add hs),
    Measure.map_apply (measurable_const_add z) hs]
  rfl

private lemma prod_map_shift_eq_compProd {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {G Z : Ω → ℂ}
    (hX : AEMeasurable X P) (hG : AEMeasurable G P)
    (hZ : AEMeasurable Z P) (hind : (fun ω ↦ (X ω, G ω)) ⟂ᵢ[P] Z) :
    P.map (fun ω ↦ ((X ω, G ω), G ω + Z ω)) =
      (P.map fun ω ↦ (X ω, G ω)) ⊗ₘ
        (((Kernel.id ×ₖ Kernel.const ℂ (P.map Z)).map
          (fun q : ℂ × ℂ ↦ q.1 + q.2)).prodMkLeft α) := by
  let μXG := P.map fun ω ↦ (X ω, G ω)
  let νZ := P.map Z
  let κ : Kernel (α × ℂ) ℂ :=
    ((Kernel.id ×ₖ Kernel.const ℂ νZ).map (fun q : ℂ × ℂ ↦ q.1 + q.2)).prodMkLeft α
  have hμXG_prob : IsProbabilityMeasure μXG := inferInstance
  have hνZ_prob : IsProbabilityMeasure νZ := inferInstance
  have hκ_apply : ∀ p : α × ℂ, κ p = νZ.map (fun z ↦ p.2 + z) := fun p ↦ by
    rw [Kernel.prodMkLeft_apply, add_kernel_apply]
  have hprod : P.map (fun ω ↦ ((X ω, G ω), Z ω)) = μXG.prod νZ :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hG) hZ).mp hind
  have hf : Measurable (fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_fst).add measurable_snd)
  have hcomp : P.map (fun ω ↦ ((X ω, G ω), G ω + Z ω)) = (μXG.prod νZ).map
      (fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable ((hX.prodMk hG).prodMk hZ)]
    rfl
  rw [hcomp]
  ext s hs
  rw [Measure.map_apply hf hs, Measure.compProd_apply hs, ← lintegral_indicator_one (hf hs)]
  have hind_hm : Measurable (fun q : (α × ℂ) × ℂ ↦
      ((fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) q) :=
    measurable_const.indicator (hf hs)
  change ∫⁻ q : (α × ℂ) × ℂ,
      (((fun q : (α × ℂ) × ℂ ↦ (q.1, q.1.2 + q.2)) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ≥0∞))) q ∂(μXG.prod νZ) =
      ∫⁻ p : α × ℂ, κ p (Prod.mk p ⁻¹' s) ∂μXG
  rw [lintegral_prod _ hind_hm.aemeasurable]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [hκ_apply p, ← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
  symm
  rw [show ∫⁻ a : ℂ, (Prod.mk p ⁻¹' s).indicator 1 a ∂(νZ.map fun z ↦ p.2 + z) =
      ∫⁻ a : ℂ, (Prod.mk p ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) a
        ∂(νZ.map fun z ↦ p.2 + z) from rfl,
    lintegral_map (measurable_const.indicator (hs.preimage measurable_prodMk_left))
      (measurable_const_add p.2)]
  rfl

private lemma mutualInfoRV_ne_top_of_add_complexGaussian {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {G Z : Ω → ℂ} {σSq : ℝ}
    (hX : AEMeasurable X P) (hG : MemLp G 2 P) (hσ : 0 < σSq)
    (hZ_law : HasLaw (fun ω (_ : Unit) ↦ Z ω) (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hind : (fun ω ↦ (X ω, G ω)) ⟂ᵢ[P] Z) :
    mutualInfoRV X (fun ω ↦ G ω + Z ω) P ≠ ∞ := by
  have hG_aem : AEMeasurable G P := hG.aestronglyMeasurable.aemeasurable
  have hZ_aem : AEMeasurable Z P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hZ_law.aemeasurable
  let μXG := P.map fun ω ↦ (X ω, G ω)
  let νZ := P.map Z
  let κ : Kernel (α × ℂ) ℂ :=
    ((Kernel.id ×ₖ Kernel.const ℂ νZ).map (fun q : ℂ × ℂ ↦ q.1 + q.2)).prodMkLeft α
  let η : Kernel (α × ℂ) ℂ := Kernel.const (α × ℂ) νZ
  have hμXG_prob : IsProbabilityMeasure μXG := inferInstance
  have hνZ_prob : IsProbabilityMeasure νZ := inferInstance
  have hρ_prob : IsProbabilityMeasure (P.map fun ω ↦ (X ω, G ω + Z ω)) := inferInstance
  have hle_kl : mutualInfoRV X (fun ω ↦ G ω + Z ω) P ≤
      klDiv (P.map fun ω ↦ (X ω, G ω + Z ω)) ((P.map X).prod νZ) := by
    rw [mutualInfoRV_def]
    have hfst : (P.map fun ω ↦ (X ω, G ω + Z ω)).fst = P.map X :=
      Measure.fst_map_prodMk₀ hX (hG_aem.add hZ_aem)
    simpa [hfst] using mutualInfo_le_klDiv_fst_prod (P.map fun ω ↦ (X ω, G ω + Z ω)) νZ
  let projMap : (α × ℂ) × ℂ → α × ℂ := fun q ↦ (q.1.1, q.2)
  have hπ : Measurable projMap := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hmap_num : (μXG ⊗ₘ κ).map projMap = P.map fun ω ↦ (X ω, G ω + Z ω) := by
    have hsh : P.map (fun ω ↦ ((X ω, G ω), G ω + Z ω)) = μXG ⊗ₘ κ :=
      prod_map_shift_eq_compProd hX hG_aem hZ_aem hind
    have hm1 := hπ.aemeasurable.map_map_of_aemeasurable
      ((hX.prodMk hG_aem).prodMk (hG_aem.add hZ_aem))
    exact (congrArg (Measure.map projMap) hsh.symm).trans hm1
  have hmap_den : (μXG ⊗ₘ η).map projMap = (P.map X).prod νZ := by
    rw [Measure.compProd_const]
    have h1 : (μXG.prod νZ).map projMap = μXG.fst.prod νZ := by
      have hπ_eq : projMap = Prod.map Prod.fst id := rfl
      rw [hπ_eq, ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
        Measure.fst]
    rw [h1, Measure.fst_map_prodMk₀ hX hG_aem]
  have hdpi : klDiv (P.map fun ω ↦ (X ω, G ω + Z ω)) ((P.map X).prod νZ) ≤
      klDiv (μXG ⊗ₘ κ) (μXG ⊗ₘ η) := by
    rw [← hmap_num, ← hmap_den]
    exact klDiv_map_le _ _ hπ
  have hchain : klDiv (μXG ⊗ₘ κ) (μXG ⊗ₘ η) = ∫⁻ p : α × ℂ, klDiv (κ p) νZ ∂μXG := by
    rw [TauCeti.klDiv_compProd_right]
    rfl
  have hkl_val : ∀ p : α × ℂ, klDiv (κ p) νZ = ENNReal.ofReal (‖p.2‖ ^ 2 / σSq) := fun p ↦ by
    have hκp : κ p = νZ.map (fun z ↦ p.2 + z) := by
      rw [Kernel.prodMkLeft_apply, add_kernel_apply]
    let e : ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2) := complexToEuclid2.toHomeomorph.toMeasurableEquiv
    let S := (σSq / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hS : S.PosDef := posDef_half_smul_one_fin2 hσ
    have hmap₁ : (κ p).map e = multivariateGaussian (complexToEuclid2 p.2) S := by
      rw [hκp]
      exact map_complexToEuclid2_translate_properComplexGaussian hσ hZ_law p.2
    have hmap₂ : νZ.map e = multivariateGaussian 0 S :=
      map_complexToEuclid2_of_properComplexGaussian hσ hZ_law
    have hinv : S⁻¹ = (2 / σSq) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := inv_smul_one_fin2 hσ.ne'
    have hprob_κp : IsProbabilityMeasure (κ p) := by rw [hκp]; infer_instance
    rw [← klDiv_map_measurableEquiv _ _ e, hmap₁, hmap₂,
      klDiv_multivariateGaussian_same_cov _ _ hS, zero_sub, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, hinv, toEuclideanLin_smul_one, real_inner_smul_right,
      inner_complexToEuclid2_self]
    congr 1; ring
  have hlint_eq : ∫⁻ p : α × ℂ, klDiv (κ p) νZ ∂μXG =
      ∫⁻ ω, ENNReal.ofReal (‖G ω‖ ^ 2 / σSq) ∂P := by
    simp_rw [hkl_val]
    let fn : α × ℂ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖p.2‖ ^ 2 / σSq)
    have hfn : Measurable fn := ((measurable_norm.comp measurable_snd).pow_const 2 |>.div_const
      σSq).ennreal_ofReal
    exact lintegral_map' hfn.aemeasurable (hX.prodMk hG_aem)
  have hint_top : ∫⁻ ω, ENNReal.ofReal (‖G ω‖ ^ 2 / σSq) ∂P < ∞ := by
    have hint : Integrable (fun ω ↦ ‖G ω‖ ^ 2 / σSq) P := hG.norm.integrable_sq.div_const σSq
    exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint.hasFiniteIntegral
  exact ne_top_of_le_ne_top hint_top.ne (hle_kl.trans (hdpi.trans (hchain.trans hlint_eq).le))

private lemma mutualInfoRV_complexGaussian_add_uncorrelated_ge_of_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {S W : Ω → ℂ} (a : ℂ) {σSq : ℝ}
    (hS_law : HasLaw S properComplexGaussianScalar P)
    (hW_meas : AEMeasurable W P) (hW_mem : MemLp W 2 P) (hσ : 0 < σSq)
    (hW_var : ∫ ω, ‖W ω‖ ^ 2 ∂P ≤ σSq)
    (hSW : ∫ ω, S ω * star (W ω) ∂P = 0) :
    ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 / σSq)) ≤
      mutualInfoRV S (fun ω ↦ a * S ω + W ω) P := by
  let Y : Ω → ℂ := fun ω ↦ a * S ω + W ω
  let d : ℝ := ‖a‖ ^ 2 + σSq
  have hd : 0 < d := by positivity
  let εSq : ℝ := σSq / d
  have hε : 0 < εSq := div_pos hσ hd
  let c : ℂ := star a / (d : ℂ)
  let f : ℂ × ℂ → ℝ := fun p ↦ ‖p.1‖ ^ 2 - ‖p.1 - c * p.2‖ ^ 2 / εSq
  have hf_meas : Measurable f :=
    (measurable_norm.comp measurable_fst |>.pow_const 2).sub
      (((measurable_norm.comp (measurable_fst.sub (measurable_const.mul measurable_snd))).pow_const
        2).div_const εSq)
  let ρ : Measure (ℂ × ℂ) := P.map fun ω ↦ (S ω, Y ω)
  have hY_aem : AEMeasurable Y P := (hS_law.aemeasurable.const_mul a).add hW_meas
  have hid_mem : MemLp (id : ℂ → ℂ) 2 properComplexGaussianScalar :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
      integrable_norm_sq_properComplexGaussianScalar
  have hS_mem : MemLp S 2 P := hS_law.memLp_comp hid_mem
  have hY_mem : MemLp Y 2 P := (hS_mem.const_mul a).add hW_mem
  have hρ_prob : IsProbabilityMeasure ρ := inferInstance
  have hS_marg : ρ.fst = properComplexGaussianScalar := by
    rw [Measure.fst_map_prodMk₀ hS_law.aemeasurable hY_aem, hS_law.map_eq]
  have hY_marg_prob : IsProbabilityMeasure ρ.snd := inferInstance
  have hf_int_ρ : Integrable f ρ := by
    rw [integrable_map_measure hf_meas.aestronglyMeasurable
      (hS_law.aemeasurable.prodMk hY_aem)]
    exact hS_mem.norm.integrable_sq.sub
      ((hS_mem.sub (hY_mem.const_mul c)).norm.integrable_sq.div_const εSq)
  have hexp_lint : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (Real.exp (f p)) ∂(ρ.fst.prod ρ.snd) =
      ENNReal.ofReal εSq := by
    rw [hS_marg, lintegral_prod_symm _ hf_meas.exp.ennreal_ofReal.aemeasurable]
    have hinner : ∀ y : ℂ,
        ∫⁻ s : ℂ, ENNReal.ofReal (Real.exp (f (s, y))) ∂properComplexGaussianScalar =
          ENNReal.ofReal εSq := fun y ↦ by
      simpa [f] using lintegral_exp_sub_properComplexGaussianScalar (c * y) hε
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have hexp_int : Integrable (fun p : ℂ × ℂ ↦ Real.exp (f p)) (ρ.fst.prod ρ.snd) := by
    refine ⟨hf_meas.exp.aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ p : ℂ × ℂ, ‖Real.exp (f p)‖ₑ ∂(ρ.fst.prod ρ.snd) = ENNReal.ofReal εSq := by
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hexp_lint
    rw [HasFiniteIntegral, hfin]
    exact ENNReal.ofReal_lt_top
  have hexp_val : ∫ p : ℂ × ℂ, Real.exp (f p) ∂(ρ.fst.prod ρ.snd) = εSq := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hf_meas.exp.aestronglyMeasurable, hexp_lint, ENNReal.toReal_ofReal hε.le]
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := ρ) (ν := ρ.fst.prod ρ.snd) hf_int_ρ hexp_int
  rw [hexp_val, ← mutualInfo_def, ← mutualInfoRV_def] at hdv
  have hS_sq : ∫ ω, ‖S ω‖ ^ 2 ∂P = 1 := by
    have hcomp := hS_law.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)
    simpa [Function.comp_def] using hcomp.trans integral_norm_sq_properComplexGaussianScalar
  have hnorm_sub : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re :=
    fun u v ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have hca : (1 : ℂ) - c * a = (εSq : ℂ) := by
    have hstar_a : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc (1 : ℂ) - (star a / (d : ℂ)) * a
        = 1 - (star a * a) / (d : ℂ) := by ring
      _ = 1 - ((‖a‖ ^ 2 : ℝ) : ℂ) / (d : ℂ) := by rw [hstar_a]
      _ = (((d - ‖a‖ ^ 2 : ℝ) / d : ℝ) : ℂ) := by
          have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
          push_cast; field_simp [hd0]
      _ = (εSq : ℂ) := by simp [d, εSq]
  have hdiff_eq : ∀ ω, S ω - c * Y ω = (εSq : ℂ) * S ω - c * W ω := fun ω ↦ by
    calc S ω - c * (a * S ω + W ω) = (1 - c * a) * S ω - c * W ω := by ring
      _ = (εSq : ℂ) * S ω - c * W ω := by rw [hca]
  have hcross_int : Integrable (fun ω ↦ ((εSq : ℂ) * star c) * (S ω * star (W ω))) P :=
    (hS_mem.integrable_mul hW_mem.star).const_mul _
  have hcross : ∫ ω, 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re ∂P = 0 := by
    have hpt : (fun ω ↦ 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re) =
        fun ω ↦ 2 * (((εSq : ℂ) * star c) * (S ω * star (W ω))).re := by
      funext ω; congr 2; rw [star_mul']; ring
    rw [hpt, integral_const_mul]
    have hre := Complex.reCLM.integral_comp_comm hcross_int
    have hre' : ∫ ω, (((εSq : ℂ) * star c) * (S ω * star (W ω))).re ∂P =
        (((εSq : ℂ) * star c) * ∫ ω, S ω * star (W ω) ∂P).re := by
      change ∫ ω, Complex.reCLM (((εSq : ℂ) * star c) * (S ω * star (W ω))) ∂P = _
      rw [hre, Complex.reCLM_apply,
        integral_const_mul ((εSq : ℂ) * star c) (fun ω ↦ S ω * star (W ω))]
    rw [hre', hSW, mul_zero, Complex.zero_re, mul_zero]
  have hS_term_int : Integrable (fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2) P :=
    (hS_mem.const_mul (εSq : ℂ)).norm.integrable_sq
  have hW_term_int : Integrable (fun ω ↦ ‖c * W ω‖ ^ 2) P :=
    (hW_mem.const_mul c).norm.integrable_sq
  have hcross_real_int : Integrable (fun ω ↦ 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re) P := by
    have hpt : (fun ω ↦ 2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re) =
        fun ω ↦ 2 * (((εSq : ℂ) * star c) * (S ω * star (W ω))).re := by
      funext ω; congr 2; rw [star_mul']; ring
    rw [hpt]
    exact (Complex.reCLM.integrable_comp hcross_int).const_mul 2
  have herr_var : ∫ ω, ‖S ω - c * Y ω‖ ^ 2 ∂P ≤ εSq ^ 2 + ‖c‖ ^ 2 * σSq := by
    have hpt : (fun ω ↦ ‖S ω - c * Y ω‖ ^ 2) =
        fun ω ↦ (‖(εSq : ℂ) * S ω‖ ^ 2 + ‖c * W ω‖ ^ 2) -
          2 * (((εSq : ℂ) * S ω) * star (c * W ω)).re := by
      funext ω; rw [hdiff_eq, hnorm_sub]
    rw [hpt, integral_sub (f := fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2 + ‖c * W ω‖ ^ 2)
        (hS_term_int.add hW_term_int) hcross_real_int,
      integral_add (f := fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2) hS_term_int hW_term_int,
      hcross, sub_zero]
    have h1 : ∫ ω, ‖(εSq : ℂ) * S ω‖ ^ 2 ∂P = εSq ^ 2 := by
      have hpt1 : (fun ω ↦ ‖(εSq : ℂ) * S ω‖ ^ 2) = fun ω ↦ εSq ^ 2 * ‖S ω‖ ^ 2 := by
        funext ω; rw [norm_mul, Complex.norm_of_nonneg hε.le, mul_pow]
      rw [hpt1, integral_const_mul, hS_sq, mul_one]
    have h2 : ∫ ω, ‖c * W ω‖ ^ 2 ∂P = ‖c‖ ^ 2 * ∫ ω, ‖W ω‖ ^ 2 ∂P := by
      have hpt2 : (fun ω ↦ ‖c * W ω‖ ^ 2) = fun ω ↦ ‖c‖ ^ 2 * ‖W ω‖ ^ 2 := by
        funext ω; rw [norm_mul, mul_pow]
      rw [hpt2, integral_const_mul]
    rw [h1, h2]
    gcongr
  have hnorm_c : ‖c‖ ^ 2 = ‖a‖ ^ 2 / d ^ 2 := by
    simp only [c, norm_div, norm_star, Complex.norm_of_nonneg hd.le, div_pow]
  have hquad_le : (∫ ω, ‖S ω - c * Y ω‖ ^ 2 ∂P) / εSq ≤ 1 := by
    rw [div_le_one hε]
    calc ∫ ω, ‖S ω - c * Y ω‖ ^ 2 ∂P
        ≤ εSq ^ 2 + ‖c‖ ^ 2 * σSq := herr_var
      _ = εSq := by rw [hnorm_c]; simp only [εSq, d]; field_simp [hd.ne']; ring
  have hf_int_val : 0 ≤ ∫ p : ℂ × ℂ, f p ∂ρ := by
    rw [integral_map (hS_law.aemeasurable.prodMk hY_aem) hf_meas.aestronglyMeasurable]
    change 0 ≤ ∫ ω, ‖S ω‖ ^ 2 - ‖S ω - c * Y ω‖ ^ 2 / εSq ∂P
    have hdiff_int : Integrable (fun ω ↦ ‖S ω - c * Y ω‖ ^ 2 / εSq) P :=
      (hS_mem.sub (hY_mem.const_mul c)).norm.integrable_sq.div_const εSq
    rw [integral_sub hS_mem.norm.integrable_sq hdiff_int, hS_sq, integral_div]
    linarith
  have hlog_eq : Real.log (1 + ‖a‖ ^ 2 / σSq) = -Real.log εSq := by
    have h1 : 1 + ‖a‖ ^ 2 / σSq = εSq⁻¹ := by
      simp only [εSq, d, inv_div]; field_simp [hσ.ne']; ring
    rw [h1, Real.log_inv]
  have hdv_le : Real.log (1 + ‖a‖ ^ 2 / σSq) ≤ ∫ p : ℂ × ℂ, f p ∂ρ - Real.log εSq := by
    rw [hlog_eq]; linarith
  exact (ENNReal.ofReal_le_ofReal hdv_le).trans hdv

private lemma integral_norm_sq_add_of_indep_zero_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U V : Ω → ℂ} (hU : MemLp U 2 P)
    (hV : MemLp V 2 P) (hUV : U ⟂ᵢ[P] V) (hU0 : ∫ ω, U ω ∂P = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, ‖V ω‖ ^ 2 ∂P := by
  have hpt : (fun ω ↦ ‖U ω + V ω‖ ^ 2) =
      fun ω ↦ (‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) + 2 * (U ω * star (V ω)).re := by
    funext ω
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : Integrable (fun ω ↦ U ω * star (V ω)) P := hU.integrable_mul hV.star
  have h0 : ∫ ω, U ω * star (V ω) ∂P = 0 := by
    have hmul : ∫ ω, U ω * star (V ω) ∂P = (∫ ω, U ω ∂P) * ∫ ω, star (V ω) ∂P :=
      (hUV.comp measurable_id continuous_star.measurable).integral_fun_mul_eq_mul_integral
        hU.aestronglyMeasurable hV.star.aestronglyMeasurable
    rw [hmul, hU0, zero_mul]
  have hre0 : ∫ ω, 2 * (U ω * star (V ω)).re ∂P = 0 := by
    rw [integral_const_mul]
    change 2 * (∫ ω, Complex.reCLM (U ω * star (V ω)) ∂P) = 0
    rw [Complex.reCLM.integral_comp_comm hcross, Complex.reCLM_apply, h0, Complex.zero_re, mul_zero]
  have hadd1 :
      ∫ ω, (‖U ω‖ ^ 2 + ‖V ω‖ ^ 2) + 2 * (U ω * star (V ω)).re ∂P =
        (∫ ω, ‖U ω‖ ^ 2 + ‖V ω‖ ^ 2 ∂P) + ∫ ω, 2 * (U ω * star (V ω)).re ∂P :=
    integral_add (hU.norm.integrable_sq.add hV.norm.integrable_sq)
      ((Complex.reCLM.integrable_comp hcross).const_mul 2)
  have hadd2 :
      ∫ ω, ‖U ω‖ ^ 2 + ‖V ω‖ ^ 2 ∂P = (∫ ω, ‖U ω‖ ^ 2 ∂P) + ∫ ω, ‖V ω‖ ^ 2 ∂P :=
    integral_add hU.norm.integrable_sq hV.norm.integrable_sq
  rw [hpt, hadd1, hadd2, hre0, add_zero]

private lemma indepFun_prod_map_left {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) (hXY : X ⟂ᵢ[P] Y)
    (hXYZ : (fun ω ↦ (X ω, Y ω)) ⟂ᵢ[P] Z) {φ : α × β → δ}
    (hφ : AEMeasurable φ ((P.map X).prod (P.map Y))) :
    (fun ω ↦ φ (X ω, Y ω)) ⟂ᵢ[P] Z := by
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY
  exact hXYZ.comp₀ (hX.prodMk hY) hZ (hmap ▸ hφ) measurable_id.aemeasurable

private lemma uatf_centered_noise_stats {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {h_bar : Ω → α} (hh_meas : AEMeasurable h_bar P)
    {g : α → ℂ} (hg_aem : AEMeasurable g (P.map h_bar))
    (hg_mem : MemLp (fun ω ↦ g (h_bar ω)) 2 P) {q : Ω → ℂ}
    (hq : HasLaw q properComplexGaussianScalar P) (hq_h : q ⟂ᵢ[P] h_bar)
    {r : ℝ} (hr : 0 ≤ r) :
    let m_g := ∫ h, g h ∂(P.map h_bar)
    let W₀ : Ω → ℂ := fun ω ↦ (Real.sqrt r : ℂ) * (g (h_bar ω) - m_g) * q ω
    MemLp W₀ 2 P ∧ (∫ ω, W₀ ω ∂P = 0) ∧ (∫ ω, q ω * star (W₀ ω) ∂P = 0) ∧
      (∫ ω, ‖W₀ ω‖ ^ 2 ∂P = r * ((∫ h, ‖g h‖ ^ 2 ∂(P.map h_bar)) - ‖m_g‖ ^ 2)) := by
  intro m_g W₀
  let d : Ω → ℂ := fun ω ↦ g (h_bar ω) - m_g
  have hid_mem : MemLp (id : ℂ → ℂ) 2 properComplexGaussianScalar :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
      integrable_norm_sq_properComplexGaussianScalar
  have hq_mem : MemLp q 2 P := hq.memLp_comp hid_mem
  have hid_int0 : ∫ z : ℂ, z ∂properComplexGaussianScalar = 0 := by
    simpa using integral_pow_mul_conj_pow_properComplexGaussianScalar 1 0
  have hq_int0 : ∫ ω, q ω ∂P = 0 := by
    simpa [Function.comp_def] using (hq.integral_comp (f := id) (by fun_prop)).trans hid_int0
  have hq_sq : ∫ ω, ‖q ω‖ ^ 2 ∂P = 1 := by
    simpa [Function.comp_def] using (hq.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop)).trans integral_norm_sq_properComplexGaussianScalar
  have hm_eq : ∫ ω, g (h_bar ω) ∂P = m_g := (integral_map hh_meas hg_aem.aestronglyMeasurable).symm
  have hm2_eq : ∫ ω, ‖g (h_bar ω)‖ ^ 2 ∂P = ∫ h, ‖g h‖ ^ 2 ∂(P.map h_bar) :=
    (integral_map hh_meas (hg_aem.norm.pow_const 2).aestronglyMeasurable).symm
  have hd_mem : MemLp d 2 P := hg_mem.sub (memLp_const m_g)
  have hd_int0 : ∫ ω, d ω ∂P = 0 := by
    simp only [d]; rw [integral_sub (hg_mem.integrable (by norm_num)) (integrable_const _),
      hm_eq, integral_const, probReal_univ, one_smul, sub_self]
  have hq_indep_d : q ⟂ᵢ[P] d := hq_h.comp₀ hq.aemeasurable hh_meas measurable_id.aemeasurable
    (hg_aem.sub measurable_const.aemeasurable)
  have hW₀_sq_pt : (fun ω ↦ ‖W₀ ω‖ ^ 2) = fun ω ↦ r * (‖q ω‖ ^ 2 * ‖d ω‖ ^ 2) := by
    funext ω; simp only [W₀, d, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hr]; ring
  have hW₀_mem : MemLp W₀ 2 P := by
    have hW₀_aem : AEStronglyMeasurable W₀ P :=
      (hd_mem.aestronglyMeasurable.const_mul _).mul hq_mem.aestronglyMeasurable
    have hmul_int : Integrable (fun ω ↦ ‖q ω‖ ^ 2 * ‖d ω‖ ^ 2) P :=
      (hq_indep_d.comp (continuous_norm.pow 2).measurable
        (continuous_norm.pow 2).measurable).integrable_mul
        hq_mem.norm.integrable_sq hd_mem.norm.integrable_sq
    rw [memLp_two_iff_integrable_sq_norm hW₀_aem, hW₀_sq_pt]
    exact hmul_int.const_mul r
  have hW₀_int0 : ∫ ω, W₀ ω ∂P = 0 := by
    have hpt : W₀ = fun ω ↦ q ω * ((Real.sqrt r : ℂ) * d ω) := by
      funext ω; simp only [W₀, d]; ring
    have hmul :
        ∫ ω, q ω * ((Real.sqrt r : ℂ) * d ω) ∂P =
          (∫ ω, q ω ∂P) * ∫ ω, (Real.sqrt r : ℂ) * d ω ∂P :=
      (hq_indep_d.comp measurable_id
        (measurable_const.mul measurable_id)).integral_fun_mul_eq_mul_integral
        hq_mem.aestronglyMeasurable (hd_mem.aestronglyMeasurable.const_mul _)
    rw [hpt, hmul, hq_int0, zero_mul]
  have hqW₀ : ∫ ω, q ω * star (W₀ ω) ∂P = 0 := by
    have hpt0 : (fun ω ↦ q ω * star (W₀ ω)) =
        fun ω ↦ (q ω * star (q ω)) * ((Real.sqrt r : ℂ) * star (d ω)) := by
      funext ω; simp only [W₀, d, star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    have hsd_int0 : ∫ ω, (Real.sqrt r : ℂ) * star (d ω) ∂P = 0 := by
      have hconj : ∫ ω, star (d ω) ∂P = star (∫ ω, d ω ∂P) := integral_conj
      rw [integral_const_mul, hconj, hd_int0, star_zero, mul_zero]
    have hmul :
        ∫ ω, (q ω * star (q ω)) * ((Real.sqrt r : ℂ) * star (d ω)) ∂P =
          (∫ ω, q ω * star (q ω) ∂P) * ∫ ω, (Real.sqrt r : ℂ) * star (d ω) ∂P :=
      (hq_indep_d.comp (measurable_id.mul continuous_star.measurable)
        (measurable_const.mul continuous_star.measurable)).integral_fun_mul_eq_mul_integral
        (hq_mem.integrable_mul hq_mem.star).aestronglyMeasurable
        (hd_mem.star.aestronglyMeasurable.const_mul _)
    rw [hpt0, hmul, hsd_int0, mul_zero]
  have hd_var : ∫ ω, ‖d ω‖ ^ 2 ∂P = (∫ h, ‖g h‖ ^ 2 ∂(P.map h_bar)) - ‖m_g‖ ^ 2 := by
    have hadd := integral_norm_sq_add_of_indep_zero_left hd_mem (memLp_const m_g)
      (ProbabilityTheory.indepFun_const_right d m_g) hd_int0
    have hdm (ω : Ω) : d ω + m_g = g (h_bar ω) := sub_add_cancel _ _
    simp_rw [hdm] at hadd
    rw [hm2_eq, integral_const, probReal_univ, one_smul] at hadd
    linarith
  have hW₀_var : ∫ ω, ‖W₀ ω‖ ^ 2 ∂P = r * ((∫ h, ‖g h‖ ^ 2 ∂(P.map h_bar)) - ‖m_g‖ ^ 2) := by
    have hmul :
        ∫ ω, ‖q ω‖ ^ 2 * ‖d ω‖ ^ 2 ∂P = (∫ ω, ‖q ω‖ ^ 2 ∂P) * ∫ ω, ‖d ω‖ ^ 2 ∂P :=
      (hq_indep_d.comp (continuous_norm.pow 2).measurable
        (continuous_norm.pow 2).measurable).integral_fun_mul_eq_mul_integral
        hq_mem.norm.integrable_sq.aestronglyMeasurable
        hd_mem.norm.integrable_sq.aestronglyMeasurable
    rw [hW₀_sq_pt, integral_const_mul, hmul, hq_sq, one_mul, hd_var]
  exact ⟨hW₀_mem, hW₀_int0, hqW₀, hW₀_var⟩

/-! ### Public UatF Mutual Information Capacity Lower Bound -/

/-- **UatF mutual information lower bound (Eqs. (5)--(7))**: for any cascaded channel `h_bar`
with law `μ_h = P.map h_bar`, precoder `f`, independent symbol `q ~ CN(0, 1)`, and independent
receiver noise `z_n ~ CN(0, N₀)` (`N₀ > 0`, `ρ_dl > 0`), the received signal
`y = √(ρ_dl) (h_barᴴ f(h_bar)) q + z_n` satisfies
`log₂(1 + uatfSNR μ_h f (N₀ / ρ_dl)) ≤ I(q; y) / log 2`. -/
theorem uatf_mutualInfo_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    {h_bar : Ω → Fin M → ℂ} (hh_meas : AEMeasurable h_bar P)
    {f : (Fin M → ℂ) → (Fin M → ℂ)}
    (hf_aem : AEMeasurable (fun h ↦ cvecInner h (f h)) (P.map h_bar))
    (hf_mem : MemLp (fun ω ↦ cvecInner (h_bar ω) (f (h_bar ω))) 2 P)
    {q z_n : Ω → ℂ}
    (hq : HasLaw (fun ω (_ : Unit) ↦ q ω) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    {ρ_dl N₀ : ℝ} (hρ : 0 < ρ_dl) (hN₀ : 0 < N₀)
    (hz_law : HasLaw (fun ω (_ : Unit) ↦ z_n ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((N₀ : ℂ) • 1)) P)
    (hq_h : q ⟂ᵢ[P] h_bar) (hz_indep : (fun ω ↦ (q ω, h_bar ω)) ⟂ᵢ[P] z_n) :
    let μ_h := P.map h_bar
    let y : Ω → ℂ :=
      fun ω ↦ (Real.sqrt ρ_dl : ℂ) * cvecInner (h_bar ω) (f (h_bar ω)) * q ω + z_n ω
    Real.logb 2 (1 + uatfSNR μ_h f (N₀ / ρ_dl)) ≤
      (InformationTheory.mutualInfoRV q y P).toReal / Real.log 2 := by
  dsimp only
  let μ_h := P.map h_bar
  let g : (Fin M → ℂ) → ℂ := fun h ↦ cvecInner h (f h)
  let m_g : ℂ := ∫ h, g h ∂μ_h
  let a : ℂ := (Real.sqrt ρ_dl : ℂ) * m_g
  let W₀ : Ω → ℂ := fun ω ↦ (Real.sqrt ρ_dl : ℂ) * (g (h_bar ω) - m_g) * q ω
  let W : Ω → ℂ := fun ω ↦ W₀ ω + z_n ω
  have hq_aem : AEMeasurable q P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hq.aemeasurable
  have hq_scalar : HasLaw q properComplexGaussianScalar P := by
    refine ⟨hq_aem, ?_⟩
    rw [properComplexGaussianScalar_def, show (fun _ : Unit ↦ (0 : ℂ)) = 0 from rfl,
      ← hq.map_eq,
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply ()).aemeasurable hq.aemeasurable]
    rfl
  obtain ⟨hW₀_mem, hW₀_int0, hqW₀, hW₀_var⟩ :=
    uatf_centered_noise_stats hh_meas hf_aem hf_mem hq_scalar hq_h hρ.le
  have hq_mem : MemLp q 2 P := by
    simpa [Function.comp_def] using hq.memLp_comp
      (memLp_apply_properComplexGaussianMeasure (0 : Unit → ℂ) 1 () 2 (by simp))
  have hq_int0 : ∫ ω, q ω ∂P = 0 := by
    have hid_int0 : ∫ z : ℂ, z ∂properComplexGaussianScalar = 0 := by
      simpa using integral_pow_mul_conj_pow_properComplexGaussianScalar 1 0
    simpa [Function.comp_def] using (hq_scalar.integral_comp (f := id) (by fun_prop)).trans hid_int0
  have hz_aem : AEMeasurable z_n P :=
    (measurable_pi_apply ()).aemeasurable.comp_aemeasurable hz_law.aemeasurable
  have hz_mem : MemLp z_n 2 P := by
    simpa [Function.comp_def] using hz_law.memLp_comp
      (memLp_apply_properComplexGaussianMeasure (0 : Unit → ℂ) ((N₀ : ℂ) • 1) () 2 (by simp))
  have hz_var : ∫ ω, ‖z_n ω‖ ^ 2 ∂P = N₀ := by
    have hC : ((N₀ : ℂ) • (1 : Matrix Unit Unit ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul ((RCLike.ofReal_nonneg (K := ℂ)).2 hN₀.le)
    have hcomp := hz_law.integral_comp (f := fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2)
      ((continuous_apply ()).norm.pow 2).aestronglyMeasurable
    have hval := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ) hC ()
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.ofReal_re] at hval
    exact hcomp.trans hval
  have : IsProbabilityMeasure (P.map q) :=
    (Measure.isProbabilityMeasure_map_iff hq_aem).mpr inferInstance
  have hg_prod_aem : AEMeasurable (fun p : ℂ × (Fin M → ℂ) ↦ g p.2) ((P.map q).prod μ_h) :=
    (hf_aem.aestronglyMeasurable.comp_measurePreserving measurePreserving_snd).aemeasurable
  have hind_qG_z : (fun ω ↦ (q ω, (Real.sqrt ρ_dl : ℂ) * g (h_bar ω) * q ω)) ⟂ᵢ[P] z_n :=
    indepFun_prod_map_left hq_aem hh_meas hz_aem hq_h hz_indep
      (measurable_fst.aemeasurable.prodMk
        ((hg_prod_aem.const_mul _).mul measurable_fst.aemeasurable))
  have hW₀_indep_z : W₀ ⟂ᵢ[P] z_n :=
    indepFun_prod_map_left hq_aem hh_meas hz_aem hq_h hz_indep
      (((hg_prod_aem.sub measurable_const.aemeasurable).const_mul _).mul
        measurable_fst.aemeasurable)
  have hW_mem : MemLp W 2 P := hW₀_mem.add hz_mem
  have hW_var : ∫ ω, ‖W ω‖ ^ 2 ∂P = ρ_dl * ((∫ h, ‖g h‖ ^ 2 ∂μ_h) - ‖m_g‖ ^ 2) + N₀ := by
    rw [integral_norm_sq_add_of_indep_zero_left hW₀_mem hz_mem hW₀_indep_z hW₀_int0,
      hW₀_var, hz_var]
  have hqW : ∫ ω, q ω * star (W ω) ∂P = 0 := by
    have hqz : ∫ ω, q ω * star (z_n ω) ∂P = 0 := by
      have hmul : ∫ ω, q ω * star (z_n ω) ∂P = (∫ ω, q ω ∂P) * ∫ ω, star (z_n ω) ∂P :=
        ((hz_indep.comp measurable_fst measurable_id).comp measurable_id
          continuous_star.measurable).integral_fun_mul_eq_mul_integral
          hq_mem.aestronglyMeasurable hz_mem.star.aestronglyMeasurable
      rw [hmul, hq_int0, zero_mul]
    have hpt : (fun ω ↦ q ω * star (W ω)) =
        fun ω ↦ q ω * star (W₀ ω) + q ω * star (z_n ω) := by
      funext ω; simp only [W, star_add, mul_add]
    have hadd :
        ∫ ω, q ω * star (W₀ ω) + q ω * star (z_n ω) ∂P =
          (∫ ω, q ω * star (W₀ ω) ∂P) + ∫ ω, q ω * star (z_n ω) ∂P :=
      integral_add (hq_mem.integrable_mul hW₀_mem.star) (hq_mem.integrable_mul hz_mem.star)
    rw [hpt, hadd, hqW₀, hqz, add_zero]
  let σ_eff : ℝ := ρ_dl * ((∫ h, ‖g h‖ ^ 2 ∂μ_h) - ‖m_g‖ ^ 2) + N₀
  have hσ_eff : 0 < σ_eff :=
    add_pos_of_nonneg_of_pos (hW₀_var ▸ integral_nonneg fun _ ↦ sq_nonneg _) hN₀
  have hy_eq : (fun ω ↦ (Real.sqrt ρ_dl : ℂ) * g (h_bar ω) * q ω + z_n ω) =
      fun ω ↦ a * q ω + W ω := by funext ω; simp only [a, W, W₀]; ring
  have hG_mem : MemLp (fun ω ↦ (Real.sqrt ρ_dl : ℂ) * g (h_bar ω) * q ω) 2 P := by
    have hpt : (fun ω ↦ (Real.sqrt ρ_dl : ℂ) * g (h_bar ω) * q ω) =
        fun ω ↦ a * q ω + W₀ ω := by funext ω; simp only [a, W₀]; ring
    rw [hpt]; exact (hq_mem.const_mul a).add hW₀_mem
  have hfin : mutualInfoRV q (fun ω ↦ a * q ω + W ω) P ≠ ∞ := by
    rw [← hy_eq]
    exact mutualInfoRV_ne_top_of_add_complexGaussian hq_aem hG_mem hN₀ hz_law hind_qG_z
  have hbound : Real.log (1 + ‖a‖ ^ 2 / σ_eff) ≤
      (mutualInfoRV q (fun ω ↦ a * q ω + W ω) P).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp
      (mutualInfoRV_complexGaussian_add_uncorrelated_ge_of_le a hq_scalar
        hW_mem.aestronglyMeasurable.aemeasurable hW_mem hσ_eff hW_var.le hqW)
  have hsnr : ‖a‖ ^ 2 / σ_eff = uatfSNR μ_h f (N₀ / ρ_dl) := by
    have ha_sq : ‖a‖ ^ 2 = ρ_dl * ‖m_g‖ ^ 2 := by
      simp only [a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt hρ.le]
    have hden_eq : σ_eff = ρ_dl * ((∫ h, ‖g h‖ ^ 2 ∂μ_h) - ‖m_g‖ ^ 2 + N₀ / ρ_dl) := by
      simp only [σ_eff]; field_simp [hρ.ne']
    rw [ha_sq, hden_eq, uatfSNR_def]
    change ρ_dl * ‖m_g‖ ^ 2 / (ρ_dl * ((∫ h, ‖g h‖ ^ 2 ∂μ_h) - ‖m_g‖ ^ 2 + N₀ / ρ_dl)) =
      ‖m_g‖ ^ 2 / ((∫ h, ‖g h‖ ^ 2 ∂μ_h) - ‖m_g‖ ^ 2 + N₀ / ρ_dl)
    rw [mul_div_mul_left _ _ hρ.ne']
  have hbits : Real.logb 2 (1 + ‖a‖ ^ 2 / σ_eff) ≤
      (mutualInfoRV q (fun ω ↦ a * q ω + W ω) P).toReal / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right hbound (Real.log_pos one_lt_two).le
  rw [← hy_eq, hsnr] at hbits
  exact hbits

end Papers.arxiv_2205_15710
