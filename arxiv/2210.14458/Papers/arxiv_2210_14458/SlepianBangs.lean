module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, and Mojtaba Soltanalian, "Joint Waveform and
Passive Beamformer Design in Multi-IRS-Aided Radar", arXiv:2210.14458 (v3),
https://arxiv.org/abs/2210.14458. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Slepian–Bangs Fisher Information and Cramér–Rao Bound

This module formalizes the measure-theoretic Slepian–Bangs Fisher information identity and
Cramér–Rao lower bounds used in Section III of `arXiv:2210.14458v3` (*Joint Waveform and Passive
Beamformer Design in Multi-IRS-Aided Radar*, `ICASSP_2023.tex`):

- Vectorized i.i.d. column stacking of proper complex circularly symmetric Gaussian vectors
  (`pi_properComplexGaussianMeasure_eq`, Eq. 4 `eq:vec_y`).
- Quadratic-mean $L^2$ score existence (`slepianBangs_hasScoreAt`) and Fisher information formula
  (`slepianBangs_fisherInfo_eq`, `slepianBangs_trace_add_quad_eq`) for
  $t \mapsto \mathcal{CN}(\boldsymbol{\mu}(t), \sigma^2 \mathbf{I})$.
- Cramér–Rao variance and mean-squared error lower bounds (`slepianBangs_cramerRao`,
  `slepianBangs_cramerRao_of_hasDerivAt`, `slepianBangs_cramerRao_mse`) and explicit attainment
  by an affine locally unbiased estimator (`slepianBangs_exists_locally_unbiased_attaining`).

## Main declarations

- `Papers.arxiv_2210_14458.pi_properComplexGaussianMeasure_eq`: column-stacking law of
  independent proper complex Gaussian vectors $\mathcal{CN}(\mathbf{m}_i, \sigma^2 \mathbf{I})$.
- `Papers.arxiv_2210_14458.slepianBangs_hasScoreAt`: $L^2$ score existence for proper complex
  Gaussian mean families.
- `Papers.arxiv_2210_14458.slepianBangs_fisherInfo_eq`: Slepian–Bangs Fisher information formula.
- `Papers.arxiv_2210_14458.slepianBangs_trace_add_quad_eq`: equivalence with the Slepian–Bangs
  trace and inverse-covariance quadratic form.
- `Papers.arxiv_2210_14458.slepianBangs_cramerRao`: Cramér–Rao lower bound for estimators
  unbiased on a neighborhood of $\theta$.
- `Papers.arxiv_2210_14458.slepianBangs_cramerRao_of_hasDerivAt`: first-order locally unbiased
  Cramér–Rao variance lower bound and automatic positivity of the Fisher information.
- `Papers.arxiv_2210_14458.slepianBangs_cramerRao_mse`: mean-squared error Cramér–Rao lower
  bound for point-unbiased estimators with unit mean derivative at $\theta$.
- `Papers.arxiv_2210_14458.slepianBangs_exists_locally_unbiased_attaining`: explicit measurable
  $L^2$ locally unbiased estimator attaining the Slepian–Bangs bound when
  $\dot{\boldsymbol{\mu}}(\theta) \ne \mathbf{0}$.

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2210.14458v3`):
  - Section II (Eq. 4 `eq:vec_y`), vectorized i.i.d. AWGN stacking:
    `pi_properComplexGaussianMeasure_eq`.
  - Section III, Cramér–Rao inequality: `slepianBangs_cramerRao`,
    `slepianBangs_cramerRao_of_hasDerivAt`, `slepianBangs_cramerRao_mse`,
    `slepianBangs_exists_locally_unbiased_attaining`.
  - Section III, Eq. (6) (`\label{eq:Slepian}`), Slepian–Bangs formula:
    `slepianBangs_hasScoreAt`, `slepianBangs_fisherInfo_eq`, `slepianBangs_trace_add_quad_eq`.
-/

public section

open Complex Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Real
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology ComplexOrder MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2210_14458

section SlepianBangs

private lemma hasScoreAt_map_measurableEquiv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : ℝ → Measure Ω₁} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (e : Ω₁ ≃ᵐ Ω₂) :
    (∃ w : Lp ℝ 2 ((P θ).map e), HasScoreAt (fun t ↦ (P t).map e) θ w) ∧
      InformationTheory.fisherInfo (fun t ↦ (P t).map e) θ =
        InformationTheory.fisherInfo P θ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hmp_symm : MeasurePreserving e.symm ((P θ).map e) (P θ) :=
    ⟨e.symm.measurable, by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩
  let w : Lp ℝ 2 ((P θ).map e) := Lp.compMeasurePreserving e.symm hmp_symm u
  have hw_ae : (w : Ω₂ → ℝ) =ᵐ[(P θ).map e] fun y ↦ u (e.symm y) :=
    Lp.coeFn_compMeasurePreserving u hmp_symm
  have hw_score : HasScoreAt (fun t ↦ (P t).map e) θ w := by
    refine hasScoreAt_iff.mpr ⟨inferInstance, ?_, ?_⟩
    · filter_upwards [hP.eventually_isProbabilityMeasure] with t ht
      have : IsProbabilityMeasure (P (θ + t)) := ht
      exact inferInstance
    · refine hP.tendsto_dqmRemainderSq.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure] with t ht
      have : IsProbabilityMeasure (P (θ + t)) := ht
      let Q := P (θ + t)
      let μ := P θ + Q
      have hmap_add : (P θ).map e + Q.map e = μ.map e :=
        (Measure.map_add (P θ) Q e.measurable).symm
      have hf_meas : AEStronglyMeasurable
          (fun y ↦ (√(((Q.map e).rnDeriv (μ.map e) y).toReal) -
            √((((P θ).map e).rnDeriv (μ.map e) y).toReal) -
              (t / 2) * w y * √((((P θ).map e).rnDeriv (μ.map e) y).toReal)) ^ 2)
          (μ.map e) :=
        (hmap_add ▸ MeasureTheory.integrable_dqmIntegrand
          ((P θ).map e) (Q.map e) t w).aestronglyMeasurable
      congr 1
      rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
      change (∫ x, (√((Q.rnDeriv μ x).toReal) - √(((P θ).rnDeriv μ x).toReal) -
          (t / 2) * u x * √(((P θ).rnDeriv μ x).toReal)) ^ 2 ∂μ) =
        ∫ y, (√(((Q.map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
          √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
            (t / 2) * w y * √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal)) ^ 2
              ∂((P θ).map e + Q.map e)
      rw [hmap_add, integral_map e.measurable.aemeasurable hf_meas]
      have hw_comp_P : (fun x ↦ w (e x)) =ᵐ[P θ] u := by
        filter_upwards [(ae_map_iff e.measurable.aemeasurable
          (measurableSet_eq_fun w.1.measurable
            (u.1.measurable.comp e.symm.measurable))).mp hw_ae] with x hx
        simpa using hx
      refine integral_congr_ae ?_
      filter_upwards [e.measurableEmbedding.rnDeriv_map (P θ) μ,
        e.measurableEmbedding.rnDeriv_map Q μ,
        Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp_P] with x hPx hQx hwx
      rw [hPx, hQx]
      by_cases h0 : (P θ).rnDeriv μ x = 0
      · simp [h0]
      · rw [hwx h0]
  exact ⟨⟨w, hw_score⟩, by
    rw [hw_score.fisherInfo_eq, hP.fisherInfo_eq, Lp.norm_compMeasurePreserving u hmp_symm]⟩

private lemma hasScoreAt_eq_right {Ω : Type*} [MeasurableSpace Ω] {P Q : ℝ → Measure Ω}
    {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hu : HasScoreAt P θ u) (hPQ : P = Q) :
    (∃ w : Lp ℝ 2 (Q θ), HasScoreAt Q θ w) ∧
      InformationTheory.fisherInfo Q θ = InformationTheory.fisherInfo P θ := by
  subst hPQ
  exact ⟨⟨u, hu⟩, rfl⟩

private lemma re_dotProduct_star_self {κ : Type*} [Fintype κ] (z : κ → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : κ, ‖z i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma gaussianReal_tilted_eq {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (gaussianReal 0 v).tilted (fun x ↦ a * x) = gaussianReal (a * (v : ℝ)) v := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv.bot_lt
  have hmgf : ∫ y : ℝ, Real.exp (a * y) ∂(volume.withDensity (gaussianPDF 0 v)) =
      Real.exp (a ^ 2 * (v : ℝ) / 2) := by
    have h1 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) a
    rw [gaussianReal_of_var_ne_zero 0 hv] at h1
    simpa [mgf, mul_comm, mul_assoc, mul_left_comm] using h1
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero (a * (v : ℝ)) hv,
    Measure.tilted, ← withDensity_mul _ (measurable_gaussianPDF 0 v) (by fun_prop), hmgf]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [gaussianPDF_def, gaussianPDF_def]
  have hpos1 : 0 ≤ gaussianPDFReal 0 v x := (gaussianPDFReal_pos 0 v x hv).le
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul hpos1]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero]
  rw [mul_assoc ((√(2 * Real.pi * (v : ℝ)))⁻¹), mul_div_assoc, ← Real.exp_sub, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma hasScoreAt_gaussianReal_mean {v : ℝ≥0} (hv : v ≠ 0) {μ : ℝ → ℝ}
    {μ' : ℝ} {θ : ℝ} (hμ : HasDerivAt μ μ' θ) :
    (∃ u : Lp ℝ 2 (gaussianReal (μ θ) v),
        HasScoreAt (fun t ↦ gaussianReal (μ t) v) θ u) ∧
      InformationTheory.fisherInfo (fun t ↦ gaussianReal (μ t) v) θ =
        ENNReal.ofReal (μ' ^ 2 / (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv.bot_lt
  let γ : Measure ℝ := gaussianReal 0 v
  let m0 : ℝ := μ θ / (v : ℝ)
  have hX_int : interior (integrableExpSet (fun x : ℝ ↦ x) γ) = Set.univ := by
    rw [integrableExpSet_fun_id_gaussianReal, interior_univ]
  have hm0 : m0 ∈ interior (integrableExpSet (fun x : ℝ ↦ x) γ) :=
    hX_int ▸ Set.mem_univ m0
  have hfam : (fun a : ℝ ↦ γ.tilted (fun x ↦ a * x)) =
      fun a : ℝ ↦ gaussianReal (a * (v : ℝ)) v := by
    ext1 a
    exact gaussianReal_tilted_eq hv a
  obtain ⟨⟨w0, hsc0⟩, hfi0_eq⟩ := hasScoreAt_eq_right (hasScoreAt_tilted_mul hm0) hfam
  have hfi0 : InformationTheory.fisherInfo (fun a : ℝ ↦ gaussianReal (a * (v : ℝ)) v) m0 =
      ENNReal.ofReal (v : ℝ) := by
    rw [hfi0_eq, fisherInfo_tilted_mul_eq_ofReal_variance hm0, congrFun hfam m0,
      variance_fun_id_gaussianReal]
  have hcomp_eq : (fun t ↦ gaussianReal ((μ t / (v : ℝ)) * (v : ℝ)) v) =
      fun t ↦ gaussianReal (μ t) v := by
    ext1 t
    rw [div_mul_cancel₀ _ hv_pos.ne']
  have hsc := hsc0.comp_hasDerivAt (φ := fun t ↦ μ t / (v : ℝ)) (hμ.div_const (v : ℝ))
  have hfi := hsc0.fisherInfo_comp_hasDerivAt (φ := fun t ↦ μ t / (v : ℝ)) (hμ.div_const (v : ℝ))
  obtain ⟨⟨w, hw⟩, hfi_eq⟩ := hasScoreAt_eq_right hsc hcomp_eq
  refine ⟨⟨w, hw⟩, ?_⟩
  rw [hfi_eq, hfi, hfi0, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

private lemma hasScoreAt_pi_hetero :
    ∀ {n : ℕ} (P : Fin n → ℝ → Measure ℝ) (θ : ℝ),
      (∀ i t, IsProbabilityMeasure (P i t)) →
      (∀ i, ∃ u : Lp ℝ 2 (P i θ), HasScoreAt (P i) θ u) →
      (∃ w : Lp ℝ 2 (Measure.pi fun i ↦ P i θ),
          HasScoreAt (fun t ↦ Measure.pi fun i ↦ P i t) θ w) ∧
        InformationTheory.fisherInfo (fun t ↦ Measure.pi fun i ↦ P i t) θ =
          ∑ i : Fin n, InformationTheory.fisherInfo (P i) θ
  | 0, P, θ, hprob, _ => by
      have : ∀ i t, IsProbabilityMeasure (P i t) := hprob
      have hconst : (fun _ : ℝ ↦ Measure.pi fun i : Fin 0 ↦ P i θ) =
          fun t : ℝ ↦ Measure.pi fun i : Fin 0 ↦ P i t := by
        ext1 t
        ext s _
        induction s using Subsingleton.set_cases <;> simp
      obtain ⟨⟨w, hsc'⟩, hfi_eq⟩ :=
        hasScoreAt_eq_right (HasScoreAt.const (Measure.pi fun i : Fin 0 ↦ P i θ) θ) hconst
      refine ⟨⟨w, hsc'⟩, ?_⟩
      rw [hfi_eq, fisherInfo_const]
      simp
  | n + 1, P, θ, hprob, hP => by
      have : ∀ i t, IsProbabilityMeasure (P i t) := hprob
      obtain ⟨u0, hu0⟩ := hP 0
      obtain ⟨⟨urest, hurest⟩, hfirest⟩ :=
        hasScoreAt_pi_hetero (fun i : Fin n ↦ P i.succ) θ (fun i t ↦ hprob i.succ t)
          (fun i ↦ hP i.succ)
      have hprod_score := hu0.prod hurest
      have hprod_fi := hu0.fisherInfo_prod hurest
      let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      have hmap : (fun t ↦ ((P 0 t).prod (Measure.pi fun i : Fin n ↦ P (Fin.succ i) t)).map e) =
          fun t ↦ Measure.pi fun i : Fin (n + 1) ↦ P i t := by
        ext1 t
        have hmp := (measurePreserving_piFinSuccAbove
          (fun i : Fin (n + 1) ↦ P i t) 0).symm.map_eq
        simpa only [Fin.succAbove_zero] using hmp
      obtain ⟨⟨w0, hw0⟩, hm2⟩ := hasScoreAt_map_measurableEquiv hprod_score e
      obtain ⟨⟨w, hw⟩, hfi_eq⟩ := hasScoreAt_eq_right hw0 hmap
      refine ⟨⟨w, hw⟩, ?_⟩
      rw [hfi_eq, hm2, hprod_fi, hfirest, Fin.sum_univ_succ]

private lemma pi_gaussianReal_map_toLp_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : κ → ℝ) (v : ℝ≥0) :
    (Measure.pi fun i : κ ↦ gaussianReal (m i) v).map
        (WithLp.equiv 2 (κ → ℝ)).symm =
      multivariateGaussian (WithLp.toLp 2 m) ((v : ℝ) • (1 : Matrix κ κ ℝ)) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ κ)
  ext y
  have hcov : ((v : ℝ) • (1 : Matrix κ κ ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul v.coe_nonneg
  rw [charFun_multivariateGaussian hcov]
  let e : (κ → ℝ) ≃ᵐ EuclideanSpace ℝ κ :=
    (EuclideanSpace.equiv κ ℝ).symm.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : (κ → ℝ) → EuclideanSpace ℝ κ) = (WithLp.equiv 2 (κ → ℝ)).symm := rfl
  rw [← he_coe, charFun_eq_integral_innerProbChar]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he_apply : ∀ x : κ → ℝ, e x = (WithLp.equiv 2 (κ → ℝ)).symm x := fun _ ↦ rfl
  have hexp : ∀ x : κ → ℝ,
      BoundedContinuousFunction.innerProbChar y ((WithLp.equiv 2 (κ → ℝ)).symm x) =
        ∏ i : κ, Complex.exp (Complex.I * (x i : ℂ) * (y.ofLp i : ℂ)) := fun x ↦ by
    simp only [BoundedContinuousFunction.innerProbChar_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul, ← Complex.exp_sum]
    refine congrArg Complex.exp (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hx : ((WithLp.equiv 2 (κ → ℝ)).symm x).ofLp i = x i := rfl
    rw [hx]
    ring
  simp_rw [he_apply, hexp]
  rw [integral_fintype_prod_eq_prod
    (fun i (xi : ℝ) ↦ Complex.exp (Complex.I * (xi : ℂ) * (y.ofLp i : ℂ)))]
  have hfac (i : κ) : ∫ xi : ℝ, Complex.exp (Complex.I * (xi : ℂ) * (y.ofLp i : ℂ))
      ∂(gaussianReal (m i) v) =
      Complex.exp (Complex.I * (m i : ℂ) * (y.ofLp i : ℂ) -
        (v : ℂ) * (y.ofLp i : ℂ) ^ 2 / 2) := by
    have hcf := charFun_gaussianReal (μ := m i) (v := v) (y.ofLp i)
    rw [charFun_apply_real] at hcf
    simpa [mul_comm, mul_assoc, mul_left_comm] using hcf
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

private noncomputable def finToSumEquiv (ι : Type*) [Fintype ι] :
    Fin (2 * Fintype.card ι) ≃ ι ⊕ ι :=
  (finCongr (two_mul (Fintype.card ι))).trans
    (finSumFinEquiv.symm.trans ((Fintype.equivFin ι).symm.sumCongr (Fintype.equivFin ι).symm))

private noncomputable def realFinToComplexMeasEquiv (ι : Type*) [Fintype ι] :
    (Fin (2 * Fintype.card ι) → ℝ) ≃ᵐ (ι → ℂ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι ↦ ℝ) (finToSumEquiv ι)).trans
    ((EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm.toHomeomorph.toMeasurableEquiv.trans
      (complexToRealEuclidean ι).symm.toHomeomorph.toMeasurableEquiv)

private lemma pi_fin_gaussianReal_eq_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (σ : ℝ) (hσ : 0 < σ) :
    let v0 : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
    let f : ι ⊕ ι → ℝ := Sum.elim (fun i ↦ (m i).re) (fun i ↦ (m i).im)
    (Measure.pi fun k : Fin (2 * Fintype.card ι) ↦
        gaussianReal (f (finToSumEquiv ι k)) v0).map
      (realFinToComplexMeasEquiv ι) =
      properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
  intro v0 f
  have h1 : (Measure.pi fun k : Fin (2 * Fintype.card ι) ↦
        gaussianReal (f (finToSumEquiv ι k)) v0).map
      (MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι ↦ ℝ) (finToSumEquiv ι)) =
      Measure.pi fun s : ι ⊕ ι ↦ gaussianReal (f s) v0 :=
    Measure.pi_map_piCongrLeft (finToSumEquiv ι) (fun s : ι ⊕ ι ↦ gaussianReal (f s) v0)
  have hm_eq : complexToRealEuclidean ι m = WithLp.toLp 2 f := by
    ext s
    rcases s with i | i <;> simp [f]
  have hC_eq : complexGaussianRealCovariance ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (v0 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    have hre : ((σ : ℂ) ^ 2).re = σ ^ 2 := by norm_cast
    have him : ((σ : ℂ) ^ 2).im = 0 := by norm_cast
    have hv0_coe : (v0 : ℝ) = σ ^ 2 / 2 := rfl
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      by_cases hab : a = b <;> simp [hab, hv0_coe, hre, him]
  have h2 : (Measure.pi fun s : ι ⊕ ι ↦ gaussianReal (f s) v0).map
      ((EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm.toHomeomorph.toMeasurableEquiv) =
      multivariateGaussian (complexToRealEuclidean ι m)
        (complexGaussianRealCovariance ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) := by
    rw [hm_eq, hC_eq]
    exact pi_gaussianReal_map_toLp_eq f v0
  rw [properComplexGaussianMeasure_def]
  have hcomp : ((realFinToComplexMeasEquiv ι : (Fin (2 * Fintype.card ι) → ℝ) → (ι → ℂ))) =
      (complexToRealEuclidean ι).symm ∘
        ((EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm.toHomeomorph.toMeasurableEquiv ∘
          MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ι ↦ ℝ) (finToSumEquiv ι)) := by
    ext x
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2]

private lemma hasScoreAt_gaussianReal_sumElim {ι : Type*}
    {v0 : ℝ≥0} (hv0 : v0 ≠ 0) (mu : ℝ → ι → ℂ) (muDeriv : ι → ℂ) (θ : ℝ)
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ) (s : ι ⊕ ι) :
    (∃ u, HasScoreAt
        (fun t ↦ gaussianReal
          (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) s) v0)
        θ u) ∧
      InformationTheory.fisherInfo
        (fun t ↦ gaussianReal
          (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) s) v0)
        θ =
      ENNReal.ofReal
        ((Sum.elim (fun i ↦ (muDeriv i).re) (fun i ↦ (muDeriv i).im) s) ^ 2 / (v0 : ℝ)) := by
  rcases s with i | i
  · obtain ⟨⟨u, hu⟩, hfi⟩ := hasScoreAt_gaussianReal_mean hv0
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hmu i))
    obtain ⟨⟨w, hw⟩, hfi'⟩ := hasScoreAt_eq_right hu
      (rfl : (fun t ↦ gaussianReal ((mu t i).re) v0) =
        fun t ↦ gaussianReal (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (Sum.inl i)) v0)
    exact ⟨⟨w, hw⟩, hfi'.trans hfi⟩
  · obtain ⟨⟨u, hu⟩, hfi⟩ := hasScoreAt_gaussianReal_mean hv0
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hmu i))
    obtain ⟨⟨w, hw⟩, hfi'⟩ := hasScoreAt_eq_right hu
      (rfl : (fun t ↦ gaussianReal ((mu t i).im) v0) =
        fun t ↦ gaussianReal (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (Sum.inr i)) v0)
    exact ⟨⟨w, hw⟩, hfi'.trans hfi⟩

private lemma hasScoreAt_complexSplit_coord {ι : Type*} [Fintype ι]
    {v0 : ℝ≥0} (hv0 : v0 ≠ 0) (mu : ℝ → ι → ℂ) (muDeriv : ι → ℂ) (θ : ℝ)
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ) (k : Fin (2 * Fintype.card ι)) :
    (∃ u, HasScoreAt
        (fun t ↦ gaussianReal
          (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0)
        θ u) ∧
      InformationTheory.fisherInfo
        (fun t ↦ gaussianReal
          (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0)
        θ =
      ENNReal.ofReal
        ((Sum.elim (fun i ↦ (muDeriv i).re) (fun i ↦ (muDeriv i).im)
          (finToSumEquiv ι k)) ^ 2 / (v0 : ℝ)) :=
  hasScoreAt_gaussianReal_sumElim hv0 mu muDeriv θ hmu (finToSumEquiv ι k)

/-- **Slepian–Bangs Quadratic-Mean Score Existence**: for any smooth mean curve
$\boldsymbol{\mu} : \mathbb{R} \to \mathbb{C}^{\iota}$ and positive noise variance
$\sigma^2 > 0$, the proper complex circularly symmetric Gaussian family
$t \mapsto \mathcal{CN}(\boldsymbol{\mu}(t), \sigma^2 \mathbf{I})$ admits an $L^2$ parametric
score `InformationTheory.HasScoreAt` at $\theta$. -/
theorem slepianBangs_hasScoreAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {mu : ℝ → ι → ℂ} {muDeriv : ι → ℂ} {θ : ℝ}
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ) :
    ∃ u : Lp ℝ 2 (properComplexGaussianMeasure (mu θ) ((σ ^ 2 : ℂ) • 1)),
      HasScoreAt (fun t ↦ properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)) θ u := by
  let v0 : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
  have hv0 : v0 ≠ 0 := NNReal.coe_ne_zero.mp (show (0 : ℝ) < σ ^ 2 / 2 by positivity).ne'
  have hcomp : ∀ k : Fin (2 * Fintype.card ι), ∃ u, HasScoreAt
      (fun t ↦ gaussianReal
        (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0) θ u :=
    fun k ↦ (hasScoreAt_complexSplit_coord hv0 mu muDeriv θ hmu k).1
  obtain ⟨⟨wpi, hwpi⟩, _⟩ := hasScoreAt_pi_hetero
    (fun (k : Fin (2 * Fintype.card ι)) t ↦ gaussianReal
      (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0)
    θ (fun _ _ ↦ inferInstance) hcomp
  obtain ⟨w0, hw0⟩ := (hasScoreAt_map_measurableEquiv hwpi (realFinToComplexMeasEquiv ι)).1
  have hfam : (fun t ↦ (Measure.pi fun k : Fin (2 * Fintype.card ι) ↦
        gaussianReal
          (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0).map
        (realFinToComplexMeasEquiv ι)) =
      fun t ↦ properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1) := by
    ext1 t
    exact pi_fin_gaussianReal_eq_properComplexGaussian (mu t) σ hσ
  exact (hasScoreAt_eq_right hw0 hfam).1

/-- **Slepian–Bangs Fisher Information Formula**: for
$t \mapsto \mathcal{CN}(\boldsymbol{\mu}(t), \sigma^2 \mathbf{I})$ ($\sigma > 0$), the
measure-theoretic parametric Fisher information equals
$F_{\theta} = \frac{2}{\sigma^2}
\mathrm{Re}\!\left(\dot{\boldsymbol{\mu}}(\theta)^{\mathrm{H}}
\dot{\boldsymbol{\mu}}(\theta)\right)$. -/
theorem slepianBangs_fisherInfo_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {mu : ℝ → ι → ℂ} {muDeriv : ι → ℂ} {θ : ℝ}
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ) :
    (InformationTheory.fisherInfo
        (fun t ↦ properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)) θ).toReal =
      (2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv) := by
  let v0 : ℝ≥0 := ⟨σ ^ 2 / 2, by positivity⟩
  have hv0 : v0 ≠ 0 := NNReal.coe_ne_zero.mp (show (0 : ℝ) < σ ^ 2 / 2 by positivity).ne'
  have hcomp : ∀ k : Fin (2 * Fintype.card ι), ∃ u, HasScoreAt
      (fun t ↦ gaussianReal
        (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0) θ u :=
    fun k ↦ (hasScoreAt_complexSplit_coord hv0 mu muDeriv θ hmu k).1
  obtain ⟨⟨wpi, hwpi⟩, hfi_pi⟩ := hasScoreAt_pi_hetero
    (fun (k : Fin (2 * Fintype.card ι)) t ↦ gaussianReal
      (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0)
    θ (fun _ _ ↦ inferInstance) hcomp
  have hm := (hasScoreAt_map_measurableEquiv hwpi (realFinToComplexMeasEquiv ι)).2
  have hfam : (fun t ↦ (Measure.pi fun k : Fin (2 * Fintype.card ι) ↦
        gaussianReal
          (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0).map
        (realFinToComplexMeasEquiv ι)) =
      fun t ↦ properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1) := by
    ext1 t
    exact pi_fin_gaussianReal_eq_properComplexGaussian (mu t) σ hσ
  have hm' : InformationTheory.fisherInfo
        (fun t ↦ properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)) θ =
      InformationTheory.fisherInfo (fun t ↦ Measure.pi fun k : Fin (2 * Fintype.card ι) ↦
        gaussianReal
          (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0) θ := by
    rw [← fisherInfo_congr_nhds (Eventually.of_forall (congrFun hfam)), hm]
  rw [hm', hfi_pi]
  have hterm : ∀ k : Fin (2 * Fintype.card ι), InformationTheory.fisherInfo
      (fun t ↦ gaussianReal
        (Sum.elim (fun i ↦ (mu t i).re) (fun i ↦ (mu t i).im) (finToSumEquiv ι k)) v0) θ =
      ENNReal.ofReal
        ((Sum.elim (fun i ↦ (muDeriv i).re) (fun i ↦ (muDeriv i).im)
          (finToSumEquiv ι k)) ^ 2 / (v0 : ℝ)) :=
    fun k ↦ (hasScoreAt_complexSplit_coord hv0 mu muDeriv θ hmu k).2
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ by positivity)]
  rw [Fintype.sum_equiv (finToSumEquiv ι)
    (fun k ↦ (Sum.elim (fun i ↦ (muDeriv i).re) (fun i ↦ (muDeriv i).im)
      (finToSumEquiv ι k)) ^ 2 / (v0 : ℝ))
    (fun s ↦ (Sum.elim (fun i ↦ (muDeriv i).re) (fun i ↦ (muDeriv i).im) s) ^ 2 / (v0 : ℝ))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hv0_coe : (v0 : ℝ) = σ ^ 2 / 2 := rfl
  have hterm2 : ∀ x : ι,
      (Sum.elim (fun i ↦ (muDeriv i).re) (fun i ↦ (muDeriv i).im) (Sum.inl x) ^ 2 / (v0 : ℝ) +
        Sum.elim (fun i ↦ (muDeriv i).re) (fun i ↦ (muDeriv i).im) (Sum.inr x) ^ 2 / (v0 : ℝ)) =
        (2 / σ ^ 2) * ‖muDeriv x‖ ^ 2 := fun x ↦ by
    simp only [Sum.elim_inl, Sum.elim_inr, hv0_coe, Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [hterm2, ← Finset.mul_sum, re_dotProduct_star_self]

/-- Equivalence between the Slepian–Bangs trace-plus-quadratic form
$\mathrm{Tr}(\mathbf{R}^{-1}\frac{\partial\mathbf{R}}{\partial\theta}\mathbf{R}^{-1}
\frac{\partial\mathbf{R}}{\partial\theta}) + 2\mathrm{Re}(\dot{\boldsymbol{\mu}}^{\mathrm{H}}
\mathbf{R}^{-1}\dot{\boldsymbol{\mu}})$ (with $\mathbf{R} = \sigma^2 \mathbf{I}$ and
$\frac{\partial\mathbf{R}}{\partial\theta} = \mathbf{0}$) and the scalar Fisher information
`slepianBangs_fisherInfo_eq`. -/
theorem slepianBangs_trace_add_quad_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {mu : ℝ → ι → ℂ} {muDeriv : ι → ℂ} {θ : ℝ}
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ) :
    let Rinv : Matrix ι ι ℂ := ((σ ^ 2 : ℝ)⁻¹ : ℂ) • (1 : Matrix ι ι ℂ)
    let Rderiv : Matrix ι ι ℂ := 0
    Complex.re (Matrix.trace (Rinv * Rderiv * Rinv * Rderiv)) +
        2 * Complex.re (star muDeriv ⬝ᵥ (Rinv *ᵥ muDeriv)) =
      (InformationTheory.fisherInfo
        (fun t ↦ properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)) θ).toReal := by
  intro Rinv Rderiv
  have htr : Matrix.trace (Rinv * Rderiv * Rinv * Rderiv) = 0 := by
    simp [Rderiv]
  have hquad : star muDeriv ⬝ᵥ (Rinv *ᵥ muDeriv) =
      ((σ ^ 2 : ℝ)⁻¹ : ℂ) * (star muDeriv ⬝ᵥ muDeriv) := by
    simp [Rinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [htr, Complex.zero_re, zero_add, hquad, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, slepianBangs_fisherInfo_eq hσ hmu]
  ring

/-- **Cramér–Rao Lower Bound for Proper Complex Gaussian Models**: for any measurable locally
unbiased estimator $T$ of $\theta$ with finite second moment near $\theta$,
$\mathrm{Var}(T) \ge F_{\theta}^{-1}$. -/
theorem slepianBangs_cramerRao {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {mu : ℝ → ι → ℂ} {muDeriv : ι → ℂ} {θ : ℝ}
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ z, T z ^ 2 ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) θ)
    (hunb : ∀ᶠ t in 𝓝 θ,
      ∫ z, T z ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)) = t) :
    ((2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv))⁻¹ ≤
      ProbabilityTheory.variance T (properComplexGaussianMeasure (mu θ) ((σ ^ 2 : ℂ) • 1)) := by
  obtain ⟨u, hu⟩ := slepianBangs_hasScoreAt hσ hmu
  have hcr := hu.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  rwa [slepianBangs_fisherInfo_eq hσ hmu, one_div] at hcr

/-- **First-Order Locally Unbiased Slepian–Bangs Cramér–Rao Bound**: for any measurable estimator
$T$ with finite second moment near $\theta$, continuous second moment at $\theta$, and unit mean
derivative $\left.\frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}_t[T]\right|_{t=\theta} = 1$, the
Slepian–Bangs Fisher information is strictly positive and
$\mathrm{Var}_\theta(T) \ge F_\theta^{-1}$. -/
theorem slepianBangs_cramerRao_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {mu : ℝ → ι → ℂ} {muDeriv : ι → ℂ} {θ : ℝ}
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ z, T z ^ 2 ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) θ)
    (hderiv : HasDerivAt
      (fun t ↦ ∫ z, T z ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) 1 θ) :
    0 < (2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv) ∧
      ((2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv))⁻¹ ≤
        ProbabilityTheory.variance T (properComplexGaussianMeasure (mu θ) ((σ ^ 2 : ℂ) • 1)) := by
  obtain ⟨u, hu⟩ := slepianBangs_hasScoreAt hσ hmu
  have hsq := hu.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont EventuallyEq.rfl
  rw [hderiv.deriv, one_pow, slepianBangs_fisherInfo_eq hσ hmu] at hsq
  have hpos : 0 < (2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv) := by
    rcases eq_or_lt_of_le (slepianBangs_fisherInfo_eq hσ hmu ▸ ENNReal.toReal_nonneg) with h0 | h
    · rw [← h0, mul_zero] at hsq; linarith
    · exact h
  exact ⟨hpos, one_div ((2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv)) ▸
    (div_le_iff₀ hpos).mpr hsq⟩

/-- **Mean-Squared Error Slepian–Bangs Cramér–Rao Bound**: if $T$ is point-unbiased at $\theta$
($\mathbb{E}_\theta[T] = \theta$) with unit mean derivative
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\mathbb{E}_t[T]\right|_{t=\theta} = 1$, then
$\mathbb{E}_\theta[(T - \theta)^2] \ge F_\theta^{-1}$. -/
theorem slepianBangs_cramerRao_mse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {mu : ℝ → ι → ℂ} {muDeriv : ι → ℂ} {θ : ℝ}
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1)))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ z, T z ^ 2 ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) θ)
    (hderiv : HasDerivAt
      (fun t ↦ ∫ z, T z ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) 1 θ)
    (hunb : ∫ z, T z ∂(properComplexGaussianMeasure (mu θ) ((σ ^ 2 : ℂ) • 1)) = θ) :
    ((2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv))⁻¹ ≤
      ∫ z, (T z - θ) ^ 2 ∂(properComplexGaussianMeasure (mu θ) ((σ ^ 2 : ℂ) • 1)) := by
  have hcr := (slepianBangs_cramerRao_of_hasDerivAt hσ hmu hT_meas hT_lp hT_cont hderiv).2
  rwa [ProbabilityTheory.variance_eq_integral hT_lp.self_of_nhds.aemeasurable, hunb] at hcr

private lemma posSemidef_sq_smul_one {ι : Type*} [DecidableEq ι] (σ : ℝ) :
    ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by rw [← Complex.ofReal_pow]; positivity)

private lemma map_add_const_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (m : ι → ℂ) :
    (properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))).map (fun w ↦ w + m) =
      properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
  simpa [Matrix.one_mulVec, Matrix.conjTranspose_one] using
    map_affine_properComplexGaussianMeasure (0 : ι → ℂ) (posSemidef_sq_smul_one σ) 1 m

private lemma re_dotProduct_star_self_pos {κ : Type*} [Fintype κ] {v : κ → ℂ} (hv : v ≠ 0) :
    0 < Complex.re (star v ⬝ᵥ v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  rw [re_dotProduct_star_self]
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖v j‖)
    ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩

private lemma continuous_re_star_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    Continuous (fun z : ι → ℂ ↦ Complex.re (star v ⬝ᵥ z)) := by
  have heq : (fun z : ι → ℂ ↦ Complex.re (star v ⬝ᵥ z)) =
      fun z ↦ ∑ i : ι, (star (v i) * z i).re := by ext z; simp [dotProduct, Complex.re_sum]
  rw [heq]; fun_prop

private lemma memLp_re_star_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v m : ι → ℂ) (σ : ℝ) :
    MemLp (fun z : ι → ℂ ↦ Complex.re (star v ⬝ᵥ z)) 2
      (properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) := by
  let L : Matrix Unit ι ℂ := fun _ j ↦ star (v j)
  have hf : Measurable (fun z : ι → ℂ ↦ L *ᵥ z + 0) := by simp only [add_zero]; fun_prop
  have hg : Measurable (fun y : Unit → ℂ ↦ (y ()).re) :=
    (Complex.continuous_re.comp (continuous_apply ())).measurable
  have hlp1 : MemLp (fun y : Unit → ℂ ↦ (y ()).re) 2
      ((properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1)).map (fun z ↦ L *ᵥ z + 0)) := by
    rw [map_affine_properComplexGaussianMeasure m (posSemidef_sq_smul_one σ) L 0]
    exact (memLp_apply_properComplexGaussianMeasure _ _ () 2 (by simp)).continuousLinearMap_comp
      Complex.reCLM
  simpa [Function.comp_def, L, mulVec, dotProduct] using
    (memLp_map_measure_iff hg.aestronglyMeasurable hf.aemeasurable).mp hlp1

private lemma integral_re_star_dotProduct_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (C : Matrix ι ι ℂ) :
    ∫ w, Complex.re (star v ⬝ᵥ w) ∂(properComplexGaussianMeasure 0 C) = 0 := by
  have hrot := properComplexGaussianMeasure_centered_rotation C (u := -1) (by simp)
  have hneg : ∫ w, Complex.re (star v ⬝ᵥ w) ∂(properComplexGaussianMeasure 0 C) =
      -∫ w, Complex.re (star v ⬝ᵥ w) ∂(properComplexGaussianMeasure 0 C) := by
    conv_lhs => rw [← hrot]
    rw [integral_map (by fun_prop) (continuous_re_star_dotProduct v).aestronglyMeasurable]
    simp only [neg_one_smul, dotProduct_neg, Complex.neg_re, integral_neg]
  linarith

private lemma integral_sq_re_star_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (σ : ℝ) :
    ∫ w, Complex.re (star v ⬝ᵥ w) ^ 2
        ∂(properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) =
      (σ ^ 2 / 2) * Complex.re (star v ⬝ᵥ v) := by
  let C : Matrix ι ι ℂ := (σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)
  let L : Matrix Unit ι ℂ := fun _ j ↦ star (v j)
  let C₁ : Matrix Unit Unit ℂ := L * C * Lᴴ
  have hC₁ : C₁.PosSemidef := (posSemidef_sq_smul_one σ).mul_mul_conjTranspose_same L
  have hf : Measurable (fun w : ι → ℂ ↦ L *ᵥ w + 0) := by simp only [add_zero]; fun_prop
  have hg_sq : AEStronglyMeasurable (fun y : Unit → ℂ ↦ (y ()).re ^ 2)
      ((properComplexGaussianMeasure 0 C).map (fun w ↦ L *ᵥ w + 0)) :=
    ((Complex.continuous_re.comp (continuous_apply ())).pow 2).aestronglyMeasurable
  have hmap : (properComplexGaussianMeasure 0 C).map (fun w ↦ L *ᵥ w + 0) =
      properComplexGaussianMeasure 0 C₁ := by
    have h := map_affine_properComplexGaussianMeasure (0 : ι → ℂ) (posSemidef_sq_smul_one σ) L 0
    rwa [mulVec_zero, add_zero] at h
  have hpush : ∫ w, Complex.re (star v ⬝ᵥ w) ^ 2 ∂(properComplexGaussianMeasure 0 C) =
      ∫ y : Unit → ℂ, (y ()).re ^ 2 ∂(properComplexGaussianMeasure 0 C₁) := by
    rw [← hmap, integral_map hf.aemeasurable hg_sq]; simp [L, mulVec, dotProduct]
  rw [hpush]
  have hint_norm := integrable_mul_conj_sub_properComplexGaussianMeasure 0 C₁ () ()
  have hint_sq := integrable_mul_sub_properComplexGaussianMeasure 0 C₁ () ()
  have hint1 : Integrable (fun y : Unit → ℂ ↦
      ((y () - (0 : Unit → ℂ) ()) * star (y () - (0 : Unit → ℂ) ())).re) _ :=
    Complex.reCLM.integrable_comp hint_norm
  have hint2 : Integrable (fun y : Unit → ℂ ↦
      ((y () - (0 : Unit → ℂ) ()) * (y () - (0 : Unit → ℂ) ())).re) _ :=
    Complex.reCLM.integrable_comp hint_sq
  have hre_id : ∀ y : Unit → ℂ, (y ()).re ^ 2 =
      (((y () - (0 : Unit → ℂ) ()) * star (y () - (0 : Unit → ℂ) ())).re +
        ((y () - (0 : Unit → ℂ) ()) * (y () - (0 : Unit → ℂ) ())).re) / 2 :=
    fun y ↦ by simp [Complex.mul_re]; ring
  simp_rw [hre_id]; rw [integral_div, integral_add hint1 hint2]
  have h1 : ∫ y, ((y () - (0 : Unit → ℂ) ()) * star (y () - (0 : Unit → ℂ) ())).re
      ∂(properComplexGaussianMeasure 0 C₁) = (C₁ () ()).re :=
    (Complex.reCLM.integral_comp_comm hint_norm).trans
      (congrArg Complex.re (integral_mul_conj_sub_properComplexGaussianMeasure 0 hC₁ () ()))
  have h2 : ∫ y, ((y () - (0 : Unit → ℂ) ()) * (y () - (0 : Unit → ℂ) ())).re
      ∂(properComplexGaussianMeasure 0 C₁) = 0 :=
    (Complex.reCLM.integral_comp_comm hint_sq).trans
      (by rw [integral_mul_sub_properComplexGaussianMeasure 0 hC₁ () (), map_zero])
  have hC₁_val : C₁ () () = (σ ^ 2 : ℂ) * (star v ⬝ᵥ v) := by
    change ((L * ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) * Lᴴ) () () = (σ ^ 2 : ℂ) * (star v ⬝ᵥ v)
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]; simp [L, dotProduct]
  rw [h1, h2, add_zero, hC₁_val, ← Complex.ofReal_pow, Complex.re_ofReal_mul]; ring

/-- **Existence of an Affine Locally Unbiased Estimator Attaining the Slepian–Bangs Bound**:
whenever $\dot{\boldsymbol{\mu}}(\theta) \ne \mathbf{0}$ and $\sigma > 0$, the explicit affine
estimator $T(\mathbf{z}) = \theta + \mathrm{Re}(\dot{\boldsymbol{\mu}}(\theta)^{\mathrm{H}}
(\mathbf{z} - \boldsymbol{\mu}(\theta))) / \mathrm{Re}(\dot{\boldsymbol{\mu}}(\theta)^{\mathrm{H}}
\dot{\boldsymbol{\mu}}(\theta))$ is measurable, belongs to $L^2(\mathcal{CN}(\boldsymbol{\mu}(t),
\sigma^2 \mathbf{I}))$ for all $t$, has continuous second moment at $\theta$, is first-order
locally unbiased at $\theta$, and attains the Slepian–Bangs variance bound with equality. -/
theorem slepianBangs_exists_locally_unbiased_attaining {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {mu : ℝ → ι → ℂ} {muDeriv : ι → ℂ} {θ : ℝ}
    (hmu : ∀ i, HasDerivAt (fun t ↦ mu t i) (muDeriv i) θ) (hderiv_ne : muDeriv ≠ 0) :
    ∃ T : (ι → ℂ) → ℝ, Measurable T ∧
      (∀ t, MemLp T 2 (properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) ∧
      ContinuousAt
        (fun t ↦ ∫ z, T z ^ 2 ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) θ ∧
      ∫ z, T z ∂(properComplexGaussianMeasure (mu θ) ((σ ^ 2 : ℂ) • 1)) = θ ∧
      HasDerivAt
        (fun t ↦ ∫ z, T z ∂(properComplexGaussianMeasure (mu t) ((σ ^ 2 : ℂ) • 1))) 1 θ ∧
      ProbabilityTheory.variance T (properComplexGaussianMeasure (mu θ) ((σ ^ 2 : ℂ) • 1)) =
        ((2 / σ ^ 2) * Complex.re (star muDeriv ⬝ᵥ muDeriv))⁻¹ := by
  let d : ℝ := Complex.re (star muDeriv ⬝ᵥ muDeriv)
  have hd_pos : 0 < d := re_dotProduct_star_self_pos hderiv_ne
  let C : Matrix ι ι ℂ := (σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)
  let P₀ : Measure (ι → ℂ) := properComplexGaussianMeasure 0 C
  let T : (ι → ℂ) → ℝ := fun z ↦ θ + Complex.re (star muDeriv ⬝ᵥ (z - mu θ)) / d
  let a : ℝ → ℝ := fun t ↦ θ + Complex.re (star muDeriv ⬝ᵥ (mu t - mu θ)) / d
  let X : (ι → ℂ) → ℝ := fun w ↦ d⁻¹ * Complex.re (star muDeriv ⬝ᵥ w)
  have hmap (t : ℝ) : P₀.map (fun w ↦ w + mu t) = properComplexGaussianMeasure (mu t) C :=
    map_add_const_properComplexGaussian σ (mu t)
  have hT_meas : Measurable T :=
    (continuous_const.add (((continuous_re_star_dotProduct muDeriv).comp
      (continuous_id.sub continuous_const)).div_const d)).measurable
  have hT_lp (t : ℝ) : MemLp T 2 (properComplexGaussianMeasure (mu t) C) := by
    have heq : T = fun z ↦ θ + d⁻¹ * (Complex.re (star muDeriv ⬝ᵥ z) -
        Complex.re (star muDeriv ⬝ᵥ mu θ)) := by ext z; simp [T, dotProduct_sub, div_eq_inv_mul]
    rw [heq]
    exact (memLp_const θ).add
      (((memLp_re_star_dotProduct muDeriv (mu t) σ).sub (memLp_const _)).const_mul d⁻¹)
  have hX_lp : MemLp X 2 P₀ := (memLp_re_star_dotProduct muDeriv 0 σ).const_mul d⁻¹
  have hX_int : Integrable X P₀ := hX_lp.integrable one_le_two
  have hX_mean : ∫ w, X w ∂P₀ = 0 := by
    change ∫ w, d⁻¹ * Complex.re (star muDeriv ⬝ᵥ w) ∂P₀ = 0
    rw [integral_const_mul, integral_re_star_dotProduct_zero muDeriv C, mul_zero]
  have hT_shift (t : ℝ) (w : ι → ℂ) : T (w + mu t) = a t + X w := by
    have hw : w + mu t - mu θ = (mu t - mu θ) + w := by abel
    simp only [T, a, X, hw, dotProduct_add, Complex.add_re]; ring
  have hmean_eq (t : ℝ) : ∫ z, T z ∂(properComplexGaussianMeasure (mu t) C) = a t := by
    rw [← hmap t, integral_map (by fun_prop) hT_meas.aestronglyMeasurable]
    simp_rw [hT_shift t]
    rw [integral_add (integrable_const (a t)) hX_int, integral_const, probReal_univ, one_smul,
      hX_mean, add_zero]
  have hsq_eq (t : ℝ) : ∫ z, T z ^ 2 ∂(properComplexGaussianMeasure (mu t) C) =
      a t ^ 2 + ∫ w, X w ^ 2 ∂P₀ := by
    rw [← hmap t, integral_map (by fun_prop) (hT_meas.pow_const 2).aestronglyMeasurable]
    have h1 : Integrable (fun w ↦ a t ^ 2 + 2 * a t * X w) P₀ :=
      (integrable_const (a t ^ 2)).add (hX_int.const_mul (2 * a t))
    have hexp (w : ι → ℂ) : T (w + mu t) ^ 2 = (a t ^ 2 + 2 * a t * X w) + X w ^ 2 := by
      rw [hT_shift t]; ring
    simp_rw [hexp]
    rw [integral_add h1 hX_lp.integrable_sq,
      integral_add (integrable_const (a t ^ 2)) (hX_int.const_mul (2 * a t)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hX_mean, mul_zero, add_zero]
  have ha_deriv : HasDerivAt a 1 θ := by
    have hcoord (i : ι) : HasDerivAt (fun t ↦ (star (muDeriv i) * (mu t i - mu θ i)).re)
        (star (muDeriv i) * muDeriv i).re θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (((hmu i).sub_const (mu θ i)).const_mul (star (muDeriv i)))
    have hdiv := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i).div_const d
    have hval : (∑ i ∈ Finset.univ, (star (muDeriv i) * muDeriv i).re) / d = 1 := by
      rw [show (∑ i ∈ Finset.univ, (star (muDeriv i) * muDeriv i).re) = d by
        simp [d, dotProduct, Complex.re_sum], div_self hd_pos.ne']
    rw [hval] at hdiv
    simpa [a, dotProduct, Complex.re_sum, Finset.sum_apply] using hdiv.const_add θ
  have hunb_θ : ∫ z, T z ∂(properComplexGaussianMeasure (mu θ) C) = θ := by
    rw [hmean_eq θ]; simp [a, zero_div]
  have hcont : ContinuousAt (fun t ↦ ∫ z, T z ^ 2 ∂(properComplexGaussianMeasure (mu t) C)) θ := by
    simp_rw [hsq_eq]; exact (ha_deriv.continuousAt.pow 2).add continuousAt_const
  have hvar_T : ProbabilityTheory.variance T (properComplexGaussianMeasure (mu θ) C) =
      ((2 / σ ^ 2) * d)⁻¹ := by
    rw [ProbabilityTheory.variance_eq_integral (hT_lp θ).aemeasurable, hunb_θ, ← hmap θ,
      integral_map (by fun_prop) ((hT_meas.sub_const θ).pow_const 2).aestronglyMeasurable]
    have hshift_θ : (fun w ↦ (T (w + mu θ) - θ) ^ 2) =
        fun w ↦ Complex.re (star muDeriv ⬝ᵥ w) ^ 2 / d ^ 2 := by
      ext w; rw [hT_shift θ]; simp [a, X, div_eq_inv_mul]; ring
    rw [hshift_θ, integral_div, integral_sq_re_star_dotProduct muDeriv σ]
    have := hσ.ne'; have := hd_pos.ne'; field_simp; rfl
  exact ⟨T, hT_meas, hT_lp, hcont, hunb_θ,
    (congrArg (fun f ↦ HasDerivAt f 1 θ) (funext hmean_eq)).mpr ha_deriv, hvar_T⟩

private lemma complexGaussianRealCovariance_sq_smul_one {ι : Type*} [DecidableEq ι] (σ : ℝ) :
    complexGaussianRealCovariance ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      (σ ^ 2 / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  have hre : ((σ : ℂ) ^ 2).re = σ ^ 2 := by norm_cast
  have him : ((σ : ℂ) ^ 2).im = 0 := by norm_cast
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    by_cases hab : a = b <;> simp [hab, hre, him]

private lemma dotProduct_complexToRealEuclidean_sq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (v : ι → ℂ) :
    (complexToRealEuclidean ι v).ofLp ⬝ᵥ
        ((σ ^ 2 / 2 : ℝ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) *ᵥ
      (complexToRealEuclidean ι v).ofLp =
      (σ ^ 2 / 2) * (star v ⬝ᵥ v).re := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : (complexToRealEuclidean ι v).ofLp ⬝ᵥ (complexToRealEuclidean ι v).ofLp =
      inner ℝ (complexToRealEuclidean ι v) (complexToRealEuclidean ι v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot, inner_complexToRealEuclidean]

/-- Stacking independent proper complex circularly symmetric Gaussian vectors
$\mathbf{w}_i \sim \mathcal{CN}(\mathbf{m}_i, \sigma^2 \mathbf{I})$ along index `κ₁` produces
$\mathcal{CN}(\mathrm{vec}(\mathbf{m}), \sigma^2 \mathbf{I})$ on `κ₁ × κ₂ → ℂ` (Eq. 6). -/
theorem pi_properComplexGaussianMeasure_eq {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] (m : κ₁ → κ₂ → ℂ) (σ : ℝ) :
    (Measure.pi fun i : κ₁ ↦
        properComplexGaussianMeasure (m i) ((σ ^ 2 : ℂ) • (1 : Matrix κ₂ κ₂ ℂ))).map
      Function.uncurry =
      properComplexGaussianMeasure (Function.uncurry m)
        ((σ ^ 2 : ℂ) • (1 : Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ)) := by
  let P₀ : κ₁ → Measure (κ₂ → ℂ) := fun i ↦
    properComplexGaussianMeasure (m i) ((σ ^ 2 : ℂ) • (1 : Matrix κ₂ κ₂ ℂ))
  let e : (κ₁ × κ₂ → ℂ) ≃ᵐ EuclideanSpace ℝ ((κ₁ × κ₂) ⊕ (κ₁ × κ₂)) :=
    (complexToRealEuclidean (κ₁ × κ₂)).toHomeomorph.toMeasurableEquiv
  let e₂ : (κ₂ → ℂ) ≃ᵐ EuclideanSpace ℝ (κ₂ ⊕ κ₂) :=
    (complexToRealEuclidean κ₂).toHomeomorph.toMeasurableEquiv
  have hunc : Measurable (Function.uncurry : (κ₁ → κ₂ → ℂ) → (κ₁ × κ₂ → ℂ)) :=
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)).measurable
  have hmap : ((Measure.pi P₀).map Function.uncurry).map e =
      (properComplexGaussianMeasure (Function.uncurry m)
        ((σ ^ 2 : ℂ) • (1 : Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ))).map e := by
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ((κ₁ × κ₂) ⊕ (κ₁ × κ₂)))
    ext y
    let z : κ₁ × κ₂ → ℂ := (complexToRealEuclidean (κ₁ × κ₂)).symm y
    have hy : y = complexToRealEuclidean (κ₁ × κ₂) z :=
      ((complexToRealEuclidean (κ₁ × κ₂)).apply_symm_apply y).symm
    let yᵢ : κ₁ → EuclideanSpace ℝ (κ₂ ⊕ κ₂) :=
      fun i ↦ complexToRealEuclidean κ₂ (fun j ↦ z (i, j))
    have hS₁ : ((σ ^ 2 / 2 : ℝ) • (1 : Matrix ((κ₁ × κ₂) ⊕ (κ₁ × κ₂))
        ((κ₁ × κ₂) ⊕ (κ₁ × κ₂)) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
    have hS₂ : ((σ ^ 2 / 2 : ℝ) • (1 : Matrix (κ₂ ⊕ κ₂) (κ₂ ⊕ κ₂) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by positivity)
    have hrhs_meas : (properComplexGaussianMeasure (Function.uncurry m)
          ((σ ^ 2 : ℂ) • (1 : Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ))).map e =
        multivariateGaussian (complexToRealEuclidean (κ₁ × κ₂) (Function.uncurry m))
          ((σ ^ 2 / 2 : ℝ) • 1) := by
      change (properComplexGaussianMeasure (Function.uncurry m) _).map
          (complexToRealEuclidean (κ₁ × κ₂)) = _
      rw [map_complexToRealEuclidean_properComplexGaussianMeasure,
        complexGaussianRealCovariance_sq_smul_one]
    have hinner_x : ∀ x : κ₁ → κ₂ → ℂ,
        inner ℝ (complexToRealEuclidean (κ₁ × κ₂) (Function.uncurry x)) y =
          ∑ i : κ₁, inner ℝ (complexToRealEuclidean κ₂ (x i)) (yᵢ i) := fun x ↦ by
      rw [hy, inner_complexToRealEuclidean]
      simp only [yᵢ, inner_complexToRealEuclidean, dotProduct, Pi.star_apply, Complex.re_sum,
        Fintype.sum_prod_type, Function.uncurry_apply_pair]
    have hchar_fac (i : κ₁) :
        ∫ w : κ₂ → ℂ, BoundedContinuousFunction.innerProbChar (yᵢ i)
            (complexToRealEuclidean κ₂ w) ∂(P₀ i) =
          Complex.exp ((inner ℝ (yᵢ i) (complexToRealEuclidean κ₂ (m i)) : ℂ) * Complex.I -
            (((yᵢ i).ofLp ⬝ᵥ ((σ ^ 2 / 2 : ℝ) • 1) *ᵥ (yᵢ i).ofLp : ℝ) : ℂ) / 2) := by
      have hmeas_i : (P₀ i).map e₂ =
          multivariateGaussian (complexToRealEuclidean κ₂ (m i)) ((σ ^ 2 / 2 : ℝ) • 1) := by
        change (properComplexGaussianMeasure (m i) _).map (complexToRealEuclidean κ₂) = _
        rw [map_complexToRealEuclidean_properComplexGaussianMeasure,
          complexGaussianRealCovariance_sq_smul_one]
      rw [← charFun_multivariateGaussian hS₂ (yᵢ i), ← hmeas_i, charFun_eq_integral_innerProbChar,
        integral_map (by fun_prop) (by fun_prop)]
      rfl
    have hlhs : charFun (((Measure.pi P₀).map Function.uncurry).map e) y =
        ∏ i : κ₁, Complex.exp ((inner ℝ (yᵢ i) (complexToRealEuclidean κ₂ (m i)) : ℂ) * Complex.I -
          (((yᵢ i).ofLp ⬝ᵥ ((σ ^ 2 / 2 : ℝ) • 1) *ᵥ (yᵢ i).ofLp : ℝ) : ℂ) / 2) := by
      rw [charFun_eq_integral_innerProbChar,
        integral_map (by fun_prop) (by fun_prop),
        integral_map hunc.aemeasurable (by fun_prop)]
      have hprod : (fun x : κ₁ → κ₂ → ℂ ↦
            BoundedContinuousFunction.innerProbChar y
              (e (Function.uncurry x))) =
          fun x ↦ ∏ i : κ₁,
            BoundedContinuousFunction.innerProbChar (yᵢ i) (complexToRealEuclidean κ₂ (x i)) := by
        ext x
        simp only [BoundedContinuousFunction.innerProbChar_apply, e]
        change Complex.exp ((inner ℝ (complexToRealEuclidean (κ₁ × κ₂) (Function.uncurry x)) y :
            ℂ) * Complex.I) =
          ∏ i : κ₁, Complex.exp ((inner ℝ (complexToRealEuclidean κ₂ (x i)) (yᵢ i) : ℂ) *
            Complex.I)
        rw [hinner_x x, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [hprod, integral_fintype_prod_eq_prod
        (fun i (w : κ₂ → ℂ) ↦
          BoundedContinuousFunction.innerProbChar (yᵢ i) (complexToRealEuclidean κ₂ w))]
      exact Finset.prod_congr rfl fun i _ ↦ hchar_fac i
    have hmean_sum : ∑ i : κ₁, inner ℝ (yᵢ i) (complexToRealEuclidean κ₂ (m i)) =
        inner ℝ y (complexToRealEuclidean (κ₁ × κ₂) (Function.uncurry m)) := by
      rw [hy, inner_complexToRealEuclidean]
      simp only [yᵢ, inner_complexToRealEuclidean, dotProduct, Pi.star_apply, Complex.re_sum,
        Fintype.sum_prod_type, Function.uncurry_apply_pair]
    have hquad_sum :
        ∑ i : κ₁, (yᵢ i).ofLp ⬝ᵥ ((σ ^ 2 / 2 : ℝ) • 1) *ᵥ (yᵢ i).ofLp =
          y.ofLp ⬝ᵥ ((σ ^ 2 / 2 : ℝ) • 1) *ᵥ y.ofLp := by
      rw [hy, dotProduct_complexToRealEuclidean_sq_smul_one σ z]
      simp_rw [yᵢ, dotProduct_complexToRealEuclidean_sq_smul_one σ, ← Finset.mul_sum, dotProduct,
        Pi.star_apply, Complex.re_sum, Fintype.sum_prod_type]
    rw [hlhs, hrhs_meas, charFun_multivariateGaussian hS₁, ← Complex.exp_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hmean_sum,
      ← Finset.sum_div, ← Complex.ofReal_sum, hquad_sum]
  have hsymm := congrArg (Measure.map e.symm) hmap
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_id] at hsymm

end SlepianBangs

end Papers.arxiv_2210_14458
