module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2209_04664.LinearSolutions
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Optimal Decomposition in Pseudo-Euclidean Spaces (Section 4, Theorem 10)

Formalization of Theorem 10 (`\label{th:10}`) from Section 4 (`\label{sec:linear}`) of Kramkov
and Sîrbu, *Backward martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces*
(`arXiv:2209.04664v3`), under standard Lean axioms:

- **Theorem 10 (`\label{th:10}`, `gaussian_optimal_decomposition`)**: If $Y$ is a centered
  $d$-dimensional Gaussian random variable with covariance matrix $\Sigma > 0$, then
  $X = PY$ and $Z = (I - P)Y$ are the unique independent centered $d$-dimensional Gaussian
  random variables such that $Y = X + Z$, $S(X, X) \ge 0$, $S(Z, Z) \le 0$, and $S(X, Z) = 0$.
  Moreover, $\mathrm{law}(X, Y)$ is the unique optimal plan for `\eqref{eq:4}` and
  $\mathrm{range}(P)$ is the unique optimal set for `\eqref{eq:6}`.

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664v3`), Section 4
(`\label{sec:linear}`): Theorem 10 (`\label{th:10}`, `\eqref{eq:23}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### Gaussian Support and Theorem 10 (`\label{th:10}`) -/

section Theorem10

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma gaussianReal_std_support :
    (gaussianReal 0 1).support = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  by_contra hnot
  have hopen : IsOpen (gaussianReal 0 1).supportᶜ :=
    (gaussianReal 0 1).isClosed_support.isOpen_compl
  have hnull : (volume.withDensity (gaussianPDF 0 1))
      (gaussianReal 0 1).supportᶜ = 0 := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact MeasureTheory.Measure.measure_compl_support (μ := gaussianReal 0 1)
  rw [withDensity_apply _ hopen.measurableSet,
    lintegral_eq_zero_iff (measurable_gaussianPDF 0 1), Filter.EventuallyEq, ae_iff] at hnull
  have hall_ne : {a : ℝ | ¬gaussianPDF 0 1 a = (0 : ℝ → ℝ≥0∞) a} = Set.univ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, iff_true, Pi.zero_apply, gaussianPDF_def]
    rw [ENNReal.ofReal_eq_zero, not_le]
    exact gaussianPDFReal_pos 0 (v := 1) y one_ne_zero
  rw [hall_ne, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hnull
  exact (hopen.measure_pos volume ⟨x, hnot⟩).ne' hnull

private lemma stdGaussian_euclidean_support :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).support = Set.univ := by
  ext y
  simp only [mem_univ, iff_true]
  by_contra hnot
  let U := (stdGaussian (EuclideanSpace ℝ (Fin d))).supportᶜ
  have hU_open : IsOpen U := (stdGaussian (EuclideanSpace ℝ (Fin d))).isClosed_support.isOpen_compl
  have hU_null : (stdGaussian (EuclideanSpace ℝ (Fin d))) U = 0 :=
    MeasureTheory.Measure.measure_compl_support (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hU_open.measurableSet] at hU_null
  have hpre_open : IsOpen ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' U) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.isOpen_preimage
      U hU_open
  have hy_pre : y.ofLp ∈ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' U := hnot
  obtain ⟨I, f, hI, hI_sub⟩ := isOpen_pi_iff.mp hpre_open y.ofLp hy_pre
  have hpi_null : (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (Set.pi (I : Set (Fin d)) f) = 0 :=
    measure_mono_null hI_sub hU_null
  let f' : Fin d → Set ℝ := fun i ↦ if i ∈ I then f i else Set.univ
  have hpi_eq : Set.pi (I : Set (Fin d)) f = Set.univ.pi f' := by
    ext x
    simp [f', Set.mem_pi]
  rw [hpi_eq, Measure.pi_pi, Finset.prod_eq_zero_iff] at hpi_null
  obtain ⟨i, _, hi0⟩ := hpi_null
  have hiI : i ∈ I := by
    by_contra hni
    simp [f', hni] at hi0
  have hfi0 : gaussianReal 0 1 (f i) = 0 := by
    simpa [f', hiI] using hi0
  have hyi : y.ofLp i ∈ (gaussianReal 0 1).support := by
    rw [gaussianReal_std_support]; exact mem_univ _
  exact Measure.subset_compl_support_of_isOpen (hI i hiI).1 hfi0 (hI i hiI).2 hyi

private lemma multivariateGaussian_zero_support
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    (multivariateGaussian 0 Q).support =
      (LinearMap.range Q.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)
  have hmap_eq : multivariateGaussian 0 Q = (stdGaussian (EuclideanSpace ℝ (Fin d))).map L := by
    simp [multivariateGaussian, L]
  have hLL : ∀ v : EuclideanSpace ℝ (Fin d), L (L v) = Q.toEuclideanLin v := by
    intro v
    dsimp [L]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    rfl
  ext z
  simp only [SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · intro hz
    have hrange_closed : IsClosed
        (LinearMap.range Q.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) :=
      Submodule.isClosed_of_finiteDimensional _
    by_contra hnot
    have hnull_range : (multivariateGaussian 0 Q)
        (LinearMap.range Q.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
      rw [hmap_eq, Measure.map_apply L.continuous.measurable
        hrange_closed.measurableSet.compl]
      have hempty : L ⁻¹' (LinearMap.range Q.toEuclideanLin :
          Set (EuclideanSpace ℝ (Fin d)))ᶜ = ∅ := by
        ext w
        simp only [mem_preimage, mem_compl_iff, SetLike.mem_coe, LinearMap.mem_range,
          mem_empty_iff_false, iff_false, not_not]
        have hL_sa : IsSelfAdjoint L := (CFC.sqrt_nonneg Q).isSelfAdjoint.map _
        have hadj_L : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := fun x y ↦
          calc ⟪L x, y⟫_ℝ = ⟪(ContinuousLinearMap.adjoint L) x, y⟫_ℝ := by rw [hL_sa.adjoint_eq]
            _ = ⟪x, L y⟫_ℝ := ContinuousLinearMap.adjoint_inner_left L y x
        have hker_eq : LinearMap.ker Q.toEuclideanLin = LinearMap.ker L.toLinearMap := by
          ext u
          simp only [LinearMap.mem_ker]
          refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
          · have h1 : ⟪L u, L u⟫_ℝ = 0 := by
              rw [hadj_L, hLL u, h0, inner_zero_right]
            exact inner_self_eq_zero.mp h1
          · rw [← hLL u]
            change L (L.toLinearMap u) = 0
            rw [h0, map_zero]
        have horth_Q : (LinearMap.range Q.toEuclideanLin)ᗮ = LinearMap.ker Q.toEuclideanLin := by
          ext u
          simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
            forall_exists_index, forall_apply_eq_imp_iff]
          refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
          · have h1 : ⟪L u, L u⟫_ℝ = 0 := by
              rw [hadj_L, hLL u, real_inner_comm]
              exact h u
            have h0 : L.toLinearMap u = 0 := inner_self_eq_zero.mp h1
            change u ∈ LinearMap.ker Q.toEuclideanLin
            rw [hker_eq]
            exact h0
          · calc ⟪Q.toEuclideanLin v, u⟫_ℝ = ⟪L (L v), u⟫_ℝ := by rw [hLL v]
              _ = ⟪L v, L u⟫_ℝ := hadj_L (L v) u
              _ = ⟪v, L (L u)⟫_ℝ := hadj_L v (L u)
              _ = ⟪v, Q.toEuclideanLin u⟫_ℝ := by rw [hLL u]
              _ = 0 := by rw [h, inner_zero_right]
        have horth_L : (LinearMap.range L.toLinearMap)ᗮ = LinearMap.ker L.toLinearMap := by
          ext u
          simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
            forall_exists_index, forall_apply_eq_imp_iff]
          refine ⟨fun h ↦ inner_self_eq_zero.mp (by
              change ⟪L u, L u⟫_ℝ = 0
              exact (hadj_L (L u) u).symm.trans (h (L u))),
            fun h v ↦ by
              change L u = 0 at h
              change ⟪L v, u⟫_ℝ = 0
              rw [hadj_L, h, inner_zero_right]⟩
        have hrange_eq : LinearMap.range L.toLinearMap = LinearMap.range Q.toEuclideanLin := by
          rw [← (LinearMap.range L.toLinearMap).orthogonal_orthogonal,
            ← (LinearMap.range Q.toEuclideanLin).orthogonal_orthogonal,
            horth_L, horth_Q, hker_eq]
        have hLw_mem : L w ∈ LinearMap.range Q.toEuclideanLin := by
          rw [← hrange_eq]
          exact ⟨w, rfl⟩
        exact hLw_mem
      rw [hempty, measure_empty]
    exact Measure.subset_compl_support_of_isOpen hrange_closed.isOpen_compl hnull_range hnot hz
  · rintro ⟨v, rfl⟩
    rw [← hLL v]
    by_contra hnot
    let U := (multivariateGaussian 0 Q).supportᶜ
    have hU_open : IsOpen U := (multivariateGaussian 0 Q).isClosed_support.isOpen_compl
    have hU_null : (multivariateGaussian 0 Q) U = 0 :=
      MeasureTheory.Measure.measure_compl_support (μ := multivariateGaussian 0 Q)
    rw [hmap_eq, Measure.map_apply L.continuous.measurable hU_open.measurableSet] at hU_null
    have hpre_open : IsOpen (L ⁻¹' U) := L.continuous.isOpen_preimage U hU_open
    have hsupp_std : L v ∈ (stdGaussian (EuclideanSpace ℝ (Fin d))).support := by
      rw [stdGaussian_euclidean_support]; exact mem_univ _
    exact Measure.subset_compl_support_of_isOpen hpre_open hU_null hnot hsupp_std

private lemma law_eq_multivariateGaussian_zero
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_gauss : HasGaussianLaw X Pmeas)
    (hX_mean : rvMean Pmeas X = 0) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hX_cov : rvCovMatrix Pmeas X = Q) :
    Pmeas.map X = multivariateGaussian 0 Q := by
  have : IsGaussian (Pmeas.map X) := hX_gauss.isGaussian_map
  have hX_memLp : MemLp X 2 Pmeas := hX_gauss.memLp_two
  apply IsGaussian.ext
  · change ∫ x, id x ∂Pmeas.map X = ∫ x, x ∂multivariateGaussian 0 Q
    rw [integral_id_multivariateGaussian,
      integral_map hX_gauss.aemeasurable aestronglyMeasurable_id]
    exact hX_mean
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    ext u v
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hQ, covarianceBilin_apply_eq_cov,
      covariance_map]
    · dsimp [ProbabilityTheory.covariance]
      have hsub_u : ∀ ω, ⟪u, X ω⟫_ℝ - ∫ ω', ⟪u, X ω'⟫_ℝ ∂Pmeas =
          ⟪u, X ω - rvMean Pmeas X⟫_ℝ := by
        intro ω
        change ⟪u, X ω⟫_ℝ - ∫ ω', (innerSL ℝ u) (X ω') ∂Pmeas = _
        rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hX_gauss.integrable]
        change ⟪u, X ω⟫_ℝ - ⟪u, rvMean Pmeas X⟫_ℝ = _
        rw [hX_mean, inner_zero_right, sub_zero, sub_zero]
      have hsub_v : ∀ ω, ⟪v, X ω⟫_ℝ - ∫ ω', ⟪v, X ω'⟫_ℝ ∂Pmeas =
          ⟪v, X ω - rvMean Pmeas X⟫_ℝ := by
        intro ω
        change ⟪v, X ω⟫_ℝ - ∫ ω', (innerSL ℝ v) (X ω') ∂Pmeas = _
        rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hX_gauss.integrable]
        change ⟪v, X ω⟫_ℝ - ⟪v, rvMean Pmeas X⟫_ℝ = _
        rw [hX_mean, inner_zero_right, sub_zero, sub_zero]
      simp_rw [hsub_u, hsub_v]
      rw [← rvCovMatrix_quadForm hX_memLp u v, hX_cov]
    · exact (innerSL ℝ u).continuous.aestronglyMeasurable
    · exact (innerSL ℝ v).continuous.aestronglyMeasurable
    · exact hX_gauss.aemeasurable
    · exact (memLp_map_measure_iff aestronglyMeasurable_id hX_gauss.aemeasurable).mpr hX_memLp

private lemma joint_gaussian_eq_of_zero_mean_zero_cov
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {X₁ Z₁ X₂ Z₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₁ : HasGaussianLaw X₁ Pmeas) (hZ₁ : HasGaussianLaw Z₁ Pmeas) (hind₁ : IndepFun X₁ Z₁ Pmeas)
    (hX₂ : HasGaussianLaw X₂ Pmeas) (hZ₂ : HasGaussianLaw Z₂ Pmeas) (hind₂ : IndepFun X₂ Z₂ Pmeas)
    (hmapX : Pmeas.map X₁ = Pmeas.map X₂) (hmapZ : Pmeas.map Z₁ = Pmeas.map Z₂) :
    Pmeas.map (fun ω ↦ (X₁ ω, Z₁ ω)) = Pmeas.map (fun ω ↦ (X₂ ω, Z₂ ω)) := by
  have : IsGaussian (Pmeas.map (fun ω ↦ (X₁ ω, Z₁ ω))) :=
    (hind₁.hasGaussianLaw hX₁ hZ₁).isGaussian_map
  have : IsGaussian (Pmeas.map (fun ω ↦ (X₂ ω, Z₂ ω))) :=
    (hind₂.hasGaussianLaw hX₂ hZ₂).isGaussian_map
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hZ₁.aemeasurable).mp hind₁,
    (indepFun_iff_map_prod_eq_prod_map_map hX₂.aemeasurable hZ₂.aemeasurable).mp hind₂,
    hmapX, hmapZ]

/-- **Theorem 10 (`\label{th:10}`, `\eqref{eq:23}`)**: Let $S \in \mathcal{S}^d_m$ and $Y$ be a
centered $d$-dimensional Gaussian random variable on $(\Omega, \mathcal{F}, \mathbb{P})$ with
positive-definite covariance matrix $\Sigma > 0$. Let $P$ be the unique idempotent matrix
satisfying Theorem 7 (`existsUnique_idempotent_proj`). Then
$$X := P Y, \qquad Z := (I - P) Y$$
are the unique independent centered $d$-dimensional Gaussian random variables such that
$$Y = X + Z, \qquad S(X, X) \ge 0, \qquad S(Z, Z) \le 0, \qquad S(X, Z) = 0.$$
Moreover, $\mathrm{law}(X, Y)$ is the unique optimal plan for `\eqref{eq:4}` and
$$\mathrm{range}(P) := \{P x \mid x \in \mathbb{R}^d\}$$
is the unique optimal set for `\eqref{eq:6}`, where $\nu := \mathrm{law}(Y)$. -/
theorem gaussian_optimal_decomposition
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {Pmeas : Measure Ω} [IsProbabilityMeasure Pmeas]
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_gauss : HasGaussianLaw Y Pmeas) (hY_mean : rvMean Pmeas Y = 0)
    (hSigma : (rvCovMatrix Pmeas Y).PosDef) :
    let ν := Pmeas.map Y
    let P := Classical.choose (existsUnique_idempotent_proj hS hSigma)
    let X : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ P.toEuclideanLin (Y ω)
    let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 - P).toEuclideanLin (Y ω)
    let G := (LinearMap.range P.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d)))
    (HasGaussianLaw X Pmeas ∧ HasGaussianLaw Z Pmeas ∧
      rvMean Pmeas X = 0 ∧ rvMean Pmeas Z = 0 ∧ IndepFun X Z Pmeas) ∧
    ((∀ ω, Y ω = X ω + Z ω) ∧ (∀ ω, 0 ≤ pseudoSq S (X ω)) ∧
      (∀ ω, pseudoSq S (Z ω) ≤ 0) ∧ (∀ ω, pseudoInner S (X ω) (Z ω) = 0)) ∧
    (∀ X' Z' : Ω → EuclideanSpace ℝ (Fin d),
      Measurable X' → Measurable Z' →
      HasGaussianLaw X' Pmeas → HasGaussianLaw Z' Pmeas →
      rvMean Pmeas X' = 0 → rvMean Pmeas Z' = 0 → IndepFun X' Z' Pmeas →
      (∀ᵐ ω ∂Pmeas, Y ω = X' ω + Z' ω) →
      (∀ᵐ ω ∂Pmeas, 0 ≤ pseudoSq S (X' ω)) →
      (∀ᵐ ω ∂Pmeas, pseudoSq S (Z' ω) ≤ 0) →
      (∀ᵐ ω ∂Pmeas, pseudoInner S (X' ω) (Z' ω) = 0) →
      X' =ᵐ[Pmeas] X ∧ Z' =ᵐ[Pmeas] Z) ∧
    (IsBackwardMartingalePlan ν (Pmeas.map (fun ω ↦ (X ω, Y ω))) ∧
      (∀ γ', IsBackwardMartingalePlan ν γ' →
        primalValue S γ' ≤ primalValue S (Pmeas.map (fun ω ↦ (X ω, Y ω)))) ∧
      (∀ γ', IsBackwardMartingalePlan ν γ' →
        primalValue S (Pmeas.map (fun ω ↦ (X ω, Y ω))) ≤ primalValue S γ' →
        γ' = Pmeas.map (fun ω ↦ (X ω, Y ω))) ∧
      IsMaximalSMonotone S G ∧
      (∀ G', IsMaximalSMonotone S G' → dualValue S ν G ≤ dualValue S ν G') ∧
      (∀ G', IsMaximalSMonotone S G' →
        dualValue S ν G' ≤ dualValue S ν G → G' = G)) := by
  intro ν P X Z G
  have hP_spec := Classical.choose_spec (existsUnique_idempotent_proj hS hSigma)
  obtain ⟨⟨hP_idem, hPSigma_symm, hSP_symm, hPSigma_psd, hIPSigma_psd, hSP_psd, hSIP_nsd⟩, _⟩ :=
    hP_spec
  obtain ⟨⟨Q, R⟩, ⟨hQ, hR, hsum, hQSQ, hRSR, hQSR⟩, huniq_QR⟩ :=
    existsUnique_riccati_decomp hS hSigma
  have hP_props := idempotent_proj_properties hS hSigma hP_idem hPSigma_symm hSP_symm hPSigma_psd
    hIPSigma_psd
    hSP_psd hSIP_nsd hQ hR hsum hQSQ hRSR hQSR
  obtain ⟨_, hPSigma_eq_Q, hIPSigma_eq_R, _, _⟩ := hP_props
  let LP : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    P.toEuclideanLin.toContinuousLinearMap
  let LIP : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (1 - P).toEuclideanLin.toContinuousLinearMap
  have hX_gauss : HasGaussianLaw X Pmeas := hY_gauss.map LP
  have hZ_gauss : HasGaussianLaw Z Pmeas := hY_gauss.map LIP
  have hXZ_gauss : HasGaussianLaw (fun ω ↦ (X ω, Z ω)) Pmeas := hY_gauss.map (LP.prod LIP)
  have hX_mean : rvMean Pmeas X = 0 := by
    change ∫ ω, LP (Y ω) ∂Pmeas = 0
    rw [ContinuousLinearMap.integral_comp_comm LP hY_gauss.integrable]
    change LP (rvMean Pmeas Y) = 0
    rw [hY_mean, map_zero]
  have hZ_mean : rvMean Pmeas Z = 0 := by
    change ∫ ω, LIP (Y ω) ∂Pmeas = 0
    rw [ContinuousLinearMap.integral_comp_comm LIP hY_gauss.integrable]
    change LIP (rvMean Pmeas Y) = 0
    rw [hY_mean, map_zero]
  have hY_memLp : MemLp Y 2 Pmeas := hY_gauss.memLp_two
  have hPSigmaIP : P * rvCovMatrix Pmeas Y * (1 - P)ᵀ = 0 := by
    have hSigma_symm : (rvCovMatrix Pmeas Y).IsSymm := rvCovMatrix_isSymm Pmeas Y
    have hPT : Pᵀ = (rvCovMatrix Pmeas Y)⁻¹ * Q := by
      have ht := congrArg Matrix.transpose hPSigma_eq_Q
      rw [Matrix.transpose_mul, hSigma_symm.eq, hQ.isHermitian.isSymm.eq] at ht
      have hSigma_det : IsUnit (rvCovMatrix Pmeas Y).det := IsUnit.mk0 _ hSigma.det_pos.ne'
      calc Pᵀ = (rvCovMatrix Pmeas Y)⁻¹ * ((rvCovMatrix Pmeas Y) * Pᵀ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSigma_det, Matrix.one_mul]
        _ = (rvCovMatrix Pmeas Y)⁻¹ * Q := by rw [ht]
    have hQSigmaQ : Q * (rvCovMatrix Pmeas Y)⁻¹ * Q = Q :=
      (riccati_decomp_properties hS hSigma hQ hR hsum hQSQ hRSR hQSR).2.2.2.1
    calc P * rvCovMatrix Pmeas Y * (1 - P)ᵀ = Q * (1 - P)ᵀ := by rw [hPSigma_eq_Q]
      _ = Q - Q * Pᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub,
          Matrix.mul_one]
      _ = Q - Q * (rvCovMatrix Pmeas Y)⁻¹ * Q := by rw [hPT, Matrix.mul_assoc]
      _ = 0 := by rw [hQSigmaQ, sub_self]
  have hind_XZ : IndepFun X Z Pmeas := by
    refine hXZ_gauss.indepFun_of_covariance_inner fun u v ↦ ?_
    dsimp [ProbabilityTheory.covariance]
    have hsub_u : ∀ ω, ⟪u, X ω⟫_ℝ - ∫ ω', ⟪u, X ω'⟫_ℝ ∂Pmeas =
        ⟪u, P.toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ := by
      intro ω
      change ⟪u, X ω⟫_ℝ - ∫ ω', (innerSL ℝ u) (X ω') ∂Pmeas = _
      rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hX_gauss.integrable]
      change ⟪u, X ω⟫_ℝ - ⟪u, rvMean Pmeas X⟫_ℝ = _
      rw [hX_mean, hY_mean, inner_zero_right, sub_zero, sub_zero]
    have hsub_v : ∀ ω, ⟪v, Z ω⟫_ℝ - ∫ ω', ⟪v, Z ω'⟫_ℝ ∂Pmeas =
        ⟪v, (1 - P).toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ := by
      intro ω
      change ⟪v, Z ω⟫_ℝ - ∫ ω', (innerSL ℝ v) (Z ω') ∂Pmeas = _
      rw [ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hZ_gauss.integrable]
      change ⟪v, Z ω⟫_ℝ - ⟪v, rvMean Pmeas Z⟫_ℝ = _
      rw [hZ_mean, hY_mean, inner_zero_right, sub_zero, sub_zero]
    simp_rw [hsub_u, hsub_v]
    rw [rvCovMatrix_bilinear_lin hY_memLp P (1 - P) u v, hPSigmaIP, Matrix.zero_mulVec,
      dotProduct_zero]
  have hY_eq_XZ : ∀ ω, Y ω = X ω + Z ω := by
    intro ω
    ext k
    simp [X, Z]
  have hPTS_eq : Pᵀ * S = S * P := by
    calc Pᵀ * S = Pᵀ * Sᵀ := by rw [hS.isSymm.eq]
      _ = (S * P)ᵀ := (Matrix.transpose_mul S P).symm
      _ = S * P := hSP_symm.eq
  have hbilin_mul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
      (A *ᵥ v) ⬝ᵥ (S *ᵥ (B *ᵥ v)) = v ⬝ᵥ ((Aᵀ * S * B) *ᵥ v) := by
    intro A B v
    calc (A *ᵥ v) ⬝ᵥ (S *ᵥ (B *ᵥ v))
        = (Aᵀᵀ *ᵥ v) ⬝ᵥ (S *ᵥ (B *ᵥ v)) := by rw [Matrix.transpose_transpose]
      _ = (v ᵥ* Aᵀ) ⬝ᵥ (S *ᵥ (B *ᵥ v)) :=
            congrArg (· ⬝ᵥ (S *ᵥ (B *ᵥ v))) (Matrix.mulVec_transpose Aᵀ v)
      _ = ((v ᵥ* Aᵀ) ᵥ* S) ⬝ᵥ (B *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
      _ = (((v ᵥ* Aᵀ) ᵥ* S) ᵥ* B) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = (v ᵥ* (Aᵀ * S * B)) ⬝ᵥ v := by rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
      _ = v ⬝ᵥ ((Aᵀ * S * B) *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
  have hX_nonneg : ∀ ω, 0 ≤ pseudoSq S (X ω) := by
    intro ω
    rw [pseudoSq_def, pseudoInner_eq_dotProduct]
    have hX_lp : (X ω).ofLp = P *ᵥ (Y ω).ofLp := rfl
    have hquad : (X ω).ofLp ⬝ᵥ (S *ᵥ (X ω).ofLp) =
        (Y ω).ofLp ⬝ᵥ ((S * P) *ᵥ (Y ω).ofLp) := by
      rw [hX_lp, hbilin_mul P P (Y ω).ofLp, hPTS_eq, Matrix.mul_assoc, hP_idem]
    rw [hquad]
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSP_psd).2 (Y ω).ofLp
    exact hpos
  have hZ_nonpos : ∀ ω, pseudoSq S (Z ω) ≤ 0 := by
    intro ω
    rw [pseudoSq_def, pseudoInner_eq_dotProduct]
    have hZ_lp : (Z ω).ofLp = (1 - P) *ᵥ (Y ω).ofLp := rfl
    have hIP_idem : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [hP_idem]
      abel
    have hIPT_S : (1 - P)ᵀ * S = S * (1 - P) := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, hPTS_eq,
        Matrix.mul_sub, Matrix.mul_one]
    have hquad : (Z ω).ofLp ⬝ᵥ (S *ᵥ (Z ω).ofLp) =
        -((Y ω).ofLp ⬝ᵥ ((-(S * (1 - P))) *ᵥ (Y ω).ofLp)) := by
      rw [hZ_lp, hbilin_mul (1 - P) (1 - P) (Y ω).ofLp, hIPT_S, Matrix.mul_assoc, hIP_idem,
        Matrix.neg_mulVec, dotProduct_neg, neg_neg]
    rw [hquad]
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSIP_nsd).2 (Y ω).ofLp
    simp only [star_trivial] at hpos
    linarith
  have hXZ_ortho : ∀ ω, pseudoInner S (X ω) (Z ω) = 0 := by
    intro ω
    rw [pseudoInner_eq_dotProduct]
    have hX_lp : (X ω).ofLp = P *ᵥ (Y ω).ofLp := rfl
    have hZ_lp : (Z ω).ofLp = (1 - P) *ᵥ (Y ω).ofLp := rfl
    have hPTSIP : Pᵀ * S * (1 - P) = 0 := by
      rw [hPTS_eq, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self,
        Matrix.mul_zero]
    rw [hX_lp, hZ_lp, hbilin_mul P (1 - P) (Y ω).ofLp, hPTSIP, Matrix.zero_mulVec,
      dotProduct_zero]
  have hX_cov_eq_Q : rvCovMatrix Pmeas X = Q := by
    ext i j
    let u := EuclideanSpace.basisFun (Fin d) ℝ i
    let v := EuclideanSpace.basisFun (Fin d) ℝ j
    have h1 := rvCovMatrix_quadForm hX_gauss.memLp_two u v
    have h2 : ∫ ω, ⟪u, X ω - rvMean Pmeas X⟫_ℝ * ⟪v, X ω - rvMean Pmeas X⟫_ℝ ∂Pmeas =
        ∫ ω, ⟪u, P.toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ *
          ⟪v, P.toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ ∂Pmeas := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hX_mean, hY_mean, sub_zero, sub_zero]
    rw [h2, rvCovMatrix_bilinear_lin hY_memLp P P u v, hPSigma_eq_Q] at h1
    have hPT : Pᵀ = (rvCovMatrix Pmeas Y)⁻¹ * Q := by
      have ht := congrArg Matrix.transpose hPSigma_eq_Q
      rw [Matrix.transpose_mul, (rvCovMatrix_isSymm Pmeas Y).eq,
        hQ.isHermitian.isSymm.eq] at ht
      have hSigma_det : IsUnit (rvCovMatrix Pmeas Y).det := IsUnit.mk0 _ hSigma.det_pos.ne'
      calc Pᵀ = (rvCovMatrix Pmeas Y)⁻¹ * ((rvCovMatrix Pmeas Y) * Pᵀ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSigma_det, Matrix.one_mul]
        _ = (rvCovMatrix Pmeas Y)⁻¹ * Q := by rw [ht]
    have hQSigmaQ : Q * (rvCovMatrix Pmeas Y)⁻¹ * Q = Q :=
      (riccati_decomp_properties hS hSigma hQ hR hsum hQSQ hRSR hQSR).2.2.2.1
    rw [hPT] at h1
    change u.ofLp ⬝ᵥ rvCovMatrix Pmeas X *ᵥ v.ofLp =
      u.ofLp ⬝ᵥ (Q * ((rvCovMatrix Pmeas Y)⁻¹ * Q)) *ᵥ v.ofLp at h1
    rw [← Matrix.mul_assoc, hQSigmaQ] at h1
    simpa [u, v, dotProduct, Matrix.mulVec] using h1
  have hZ_cov_eq_R : rvCovMatrix Pmeas Z = R := by
    ext i j
    let u := EuclideanSpace.basisFun (Fin d) ℝ i
    let v := EuclideanSpace.basisFun (Fin d) ℝ j
    have h1 := rvCovMatrix_quadForm hZ_gauss.memLp_two u v
    have h2 : ∫ ω, ⟪u, Z ω - rvMean Pmeas Z⟫_ℝ * ⟪v, Z ω - rvMean Pmeas Z⟫_ℝ ∂Pmeas =
        ∫ ω, ⟪u, (1 - P).toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ *
          ⟪v, (1 - P).toEuclideanLin (Y ω - rvMean Pmeas Y)⟫_ℝ ∂Pmeas := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hZ_mean, hY_mean, sub_zero, sub_zero]
    rw [h2, rvCovMatrix_bilinear_lin hY_memLp (1 - P) (1 - P) u v, hIPSigma_eq_R] at h1
    have hIPT : (1 - P)ᵀ = (rvCovMatrix Pmeas Y)⁻¹ * R := by
      have ht := congrArg Matrix.transpose hIPSigma_eq_R
      rw [Matrix.transpose_mul, (rvCovMatrix_isSymm Pmeas Y).eq,
        hR.isHermitian.isSymm.eq] at ht
      have hSigma_det : IsUnit (rvCovMatrix Pmeas Y).det := IsUnit.mk0 _ hSigma.det_pos.ne'
      calc (1 - P)ᵀ = (rvCovMatrix Pmeas Y)⁻¹ * ((rvCovMatrix Pmeas Y) * (1 - P)ᵀ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSigma_det, Matrix.one_mul]
        _ = (rvCovMatrix Pmeas Y)⁻¹ * R := by rw [ht]
    have hRSigmaR : R * (rvCovMatrix Pmeas Y)⁻¹ * R = R :=
      (riccati_decomp_properties hS hSigma hQ hR hsum hQSQ hRSR hQSR).2.2.2.2.1
    rw [hIPT] at h1
    change u.ofLp ⬝ᵥ rvCovMatrix Pmeas Z *ᵥ v.ofLp =
      u.ofLp ⬝ᵥ (R * ((rvCovMatrix Pmeas Y)⁻¹ * R)) *ᵥ v.ofLp at h1
    rw [← Matrix.mul_assoc, hRSigmaR] at h1
    simpa [u, v, dotProduct, Matrix.mulVec] using h1
  have h_uniq :
      ∀ X' Z' : Ω → EuclideanSpace ℝ (Fin d),
        Measurable X' → Measurable Z' →
        HasGaussianLaw X' Pmeas → HasGaussianLaw Z' Pmeas →
        rvMean Pmeas X' = 0 → rvMean Pmeas Z' = 0 → IndepFun X' Z' Pmeas →
        (∀ᵐ ω ∂Pmeas, Y ω = X' ω + Z' ω) →
        (∀ᵐ ω ∂Pmeas, 0 ≤ pseudoSq S (X' ω)) →
        (∀ᵐ ω ∂Pmeas, pseudoSq S (Z' ω) ≤ 0) →
        (∀ᵐ ω ∂Pmeas, pseudoInner S (X' ω) (Z' ω) = 0) →
        X' =ᵐ[Pmeas] X ∧ Z' =ᵐ[Pmeas] Z := by
    intro X' Z' hX'_meas hZ'_meas hX'_gauss hZ'_gauss hX'_mean hZ'_mean hind'
      hae_sum hae_pos hae_neg hae_ortho
    let Q' := rvCovMatrix Pmeas X'
    let R' := rvCovMatrix Pmeas Z'
    have hQ'_psd : Q'.PosSemidef := rvCovMatrix_posSemidef hX'_gauss.memLp_two
    have hR'_psd : R'.PosSemidef := rvCovMatrix_posSemidef hZ'_gauss.memLp_two
    have hsum' : rvCovMatrix Pmeas Y = Q' + R' := by
      ext i j
      let pi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
      let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
      simp only [rvCovMatrix_def, Q', R', Matrix.add_apply, Matrix.of_apply, hY_mean, hX'_mean,
        hZ'_mean, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
      have hcoord_X'_i : Integrable (fun ω ↦ (X' ω).ofLp i) Pmeas :=
        pi.integrable_comp hX'_gauss.integrable
      have hcoord_Z'_j : Integrable (fun ω ↦ (Z' ω).ofLp j) Pmeas :=
        pj.integrable_comp hZ'_gauss.integrable
      have hind_ij : IndepFun (fun ω ↦ (X' ω).ofLp i) (fun ω ↦ (Z' ω).ofLp j) Pmeas :=
        hind'.comp pi.measurable pj.measurable
      have hcross1 : ∫ ω, (X' ω).ofLp i * (Z' ω).ofLp j ∂Pmeas = 0 := by
        change ∫ ω, ((fun ω ↦ (X' ω).ofLp i) * (fun ω ↦ (Z' ω).ofLp j)) ω ∂Pmeas = 0
        rw [ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_ij
          hcoord_X'_i.aestronglyMeasurable hcoord_Z'_j.aestronglyMeasurable]
        have hXi0 : ∫ ω, (X' ω).ofLp i ∂Pmeas = 0 := by
          change ∫ ω, pi (X' ω) ∂Pmeas = 0
          rw [ContinuousLinearMap.integral_comp_comm pi hX'_gauss.integrable]
          change (rvMean Pmeas X').ofLp i = 0
          rw [hX'_mean]; rfl
        rw [hXi0, zero_mul]
      have hind_ji : IndepFun (fun ω ↦ (Z' ω).ofLp i) (fun ω ↦ (X' ω).ofLp j) Pmeas :=
        hind'.symm.comp pi.measurable pj.measurable
      have hcross2 : ∫ ω, (Z' ω).ofLp i * (X' ω).ofLp j ∂Pmeas = 0 := by
        change ∫ ω, ((fun ω ↦ (Z' ω).ofLp i) * (fun ω ↦ (X' ω).ofLp j)) ω ∂Pmeas = 0
        rw [ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_ji
          (pi.integrable_comp hZ'_gauss.integrable).aestronglyMeasurable
          (pj.integrable_comp hX'_gauss.integrable).aestronglyMeasurable]
        have hZi0 : ∫ ω, (Z' ω).ofLp i ∂Pmeas = 0 := by
          change ∫ ω, pi (Z' ω) ∂Pmeas = 0
          rw [ContinuousLinearMap.integral_comp_comm pi hZ'_gauss.integrable]
          change (rvMean Pmeas Z').ofLp i = 0
          rw [hZ'_mean]; rfl
        rw [hZi0, zero_mul]
      have hae_expand : (fun ω ↦ (Y ω).ofLp i * (Y ω).ofLp j) =ᵐ[Pmeas]
          fun ω ↦ ((X' ω).ofLp i * (X' ω).ofLp j + (X' ω).ofLp i * (Z' ω).ofLp j) +
            (Z' ω).ofLp i * (X' ω).ofLp j + (Z' ω).ofLp i * (Z' ω).ofLp j := by
        refine hae_sum.mono fun ω hω ↦ ?_
        dsimp only
        rw [hω]
        simp only [WithLp.ofLp_add, Pi.add_apply]
        ring
      have hint_XX := integrable_coord_sub_mean_mul hX'_gauss.memLp_two i j
      have hint_ZZ := integrable_coord_sub_mean_mul hZ'_gauss.memLp_two i j
      have hint_XZ : Integrable (fun ω ↦ (X' ω).ofLp i * (Z' ω).ofLp j) Pmeas :=
        (pi.lipschitzWith.comp_memLp (map_zero _) hX'_gauss.memLp_two).integrable_mul
          (pj.lipschitzWith.comp_memLp (map_zero _) hZ'_gauss.memLp_two)
      have hint_ZX : Integrable (fun ω ↦ (Z' ω).ofLp i * (X' ω).ofLp j) Pmeas :=
        (pi.lipschitzWith.comp_memLp (map_zero _) hZ'_gauss.memLp_two).integrable_mul
          (pj.lipschitzWith.comp_memLp (map_zero _) hX'_gauss.memLp_two)
      simp only [hX'_mean, hZ'_mean, WithLp.ofLp_zero, Pi.zero_apply, sub_zero] at hint_XX hint_ZZ
      have h_int_sum :
          ∫ ω, (((X' ω).ofLp i * (X' ω).ofLp j + (X' ω).ofLp i * (Z' ω).ofLp j) +
              (Z' ω).ofLp i * (X' ω).ofLp j + (Z' ω).ofLp i * (Z' ω).ofLp j) ∂Pmeas =
            (∫ ω, (X' ω).ofLp i * (X' ω).ofLp j ∂Pmeas) +
            (∫ ω, (X' ω).ofLp i * (Z' ω).ofLp j ∂Pmeas) +
            (∫ ω, (Z' ω).ofLp i * (X' ω).ofLp j ∂Pmeas) +
            (∫ ω, (Z' ω).ofLp i * (Z' ω).ofLp j ∂Pmeas) := by
        rw [integral_add
          (f := fun ω ↦ ((X' ω).ofLp i * (X' ω).ofLp j + (X' ω).ofLp i * (Z' ω).ofLp j) +
            (Z' ω).ofLp i * (X' ω).ofLp j)
          (g := fun ω ↦ (Z' ω).ofLp i * (Z' ω).ofLp j)
          ((hint_XX.add hint_XZ).add hint_ZX) hint_ZZ]
        congr 1
        rw [integral_add
          (f := fun ω ↦ (X' ω).ofLp i * (X' ω).ofLp j + (X' ω).ofLp i * (Z' ω).ofLp j)
          (g := fun ω ↦ (Z' ω).ofLp i * (X' ω).ofLp j)
          (hint_XX.add hint_XZ) hint_ZX]
        congr 1
        exact integral_add
          (f := fun ω ↦ (X' ω).ofLp i * (X' ω).ofLp j)
          (g := fun ω ↦ (X' ω).ofLp i * (Z' ω).ofLp j)
          hint_XX hint_XZ
      rw [integral_congr_ae hae_expand, h_int_sum, hcross1, hcross2]
      ring
    have hmapX' : Pmeas.map X' = multivariateGaussian 0 Q' :=
      law_eq_multivariateGaussian_zero hX'_gauss hX'_mean hQ'_psd rfl
    have hmapZ' : Pmeas.map Z' = multivariateGaussian 0 R' :=
      law_eq_multivariateGaussian_zero hZ'_gauss hZ'_mean hR'_psd rfl
    have hquad_conj : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (_ : A.IsSymm) (v : Fin d → ℝ),
        v ⬝ᵥ ((A * S * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (S *ᵥ (A *ᵥ v)) := by
      intro A hA v
      calc v ⬝ᵥ ((A * S * A) *ᵥ v)
          = (v ᵥ* (A * S * A)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
        _ = ((v ᵥ* A) ᵥ* S) ᵥ* A ⬝ᵥ v := by rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
        _ = ((v ᵥ* A) ᵥ* S) ⬝ᵥ (A *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (v ᵥ* A) ⬝ᵥ (S *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (Aᵀ *ᵥ v) ⬝ᵥ (S *ᵥ (A *ᵥ v)) :=
            (congrArg (· ⬝ᵥ (S *ᵥ (A *ᵥ v))) (Matrix.mulVec_transpose A v)).symm
        _ = (A *ᵥ v) ⬝ᵥ (S *ᵥ (A *ᵥ v)) := by rw [hA.eq]
    have hQ'SQ' : (Q' * S * Q').PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          hQ'_psd.isHermitian.isSymm.eq, hS.isSymm.eq, Matrix.mul_assoc]), fun v ↦ ?_⟩
      simp only [star_trivial]
      let u := WithLp.toLp 2 v
      have hmem_supp : Q'.toEuclideanLin u ∈ (multivariateGaussian 0 Q').support := by
        rw [multivariateGaussian_zero_support hQ'_psd]
        exact ⟨u, rfl⟩
      have hcl : IsClosed {x : EuclideanSpace ℝ (Fin d) | 0 ≤ pseudoSq S x} :=
        isClosed_le continuous_const (continuous_pseudoSq S)
      have hnull : (multivariateGaussian 0 Q')
          {x : EuclideanSpace ℝ (Fin d) | 0 ≤ pseudoSq S x}ᶜ = 0 := by
        rw [← hmapX', Measure.map_apply hX'_meas hcl.measurableSet.compl]
        exact ae_iff.mp hae_pos
      have hnonneg : 0 ≤ pseudoSq S (Q'.toEuclideanLin u) := by
        by_contra hnot
        exact Measure.subset_compl_support_of_isOpen hcl.isOpen_compl hnull hnot hmem_supp
      have hquad : v ⬝ᵥ ((Q' * S * Q') *ᵥ v) = pseudoSq S (Q'.toEuclideanLin u) := by
        rw [pseudoSq_def, pseudoInner_eq_dotProduct]
        exact hquad_conj Q' hQ'_psd.isHermitian.isSymm v
      rw [hquad]
      exact hnonneg
    have hR'SR' : (-(R' * S * R')).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
        rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
          hR'_psd.isHermitian.isSymm.eq, hS.isSymm.eq, Matrix.mul_assoc]), fun v ↦ ?_⟩
      simp only [star_trivial]
      let u := WithLp.toLp 2 v
      have hmem_supp : R'.toEuclideanLin u ∈ (multivariateGaussian 0 R').support := by
        rw [multivariateGaussian_zero_support hR'_psd]
        exact ⟨u, rfl⟩
      have hcl : IsClosed {x : EuclideanSpace ℝ (Fin d) | pseudoSq S x ≤ 0} :=
        isClosed_le (continuous_pseudoSq S) continuous_const
      have hnull : (multivariateGaussian 0 R')
          {x : EuclideanSpace ℝ (Fin d) | pseudoSq S x ≤ 0}ᶜ = 0 := by
        rw [← hmapZ', Measure.map_apply hZ'_meas hcl.measurableSet.compl]
        exact ae_iff.mp hae_neg
      have hnonpos : pseudoSq S (R'.toEuclideanLin u) ≤ 0 := by
        by_contra hnot
        exact Measure.subset_compl_support_of_isOpen hcl.isOpen_compl hnull hnot hmem_supp
      have hquad : v ⬝ᵥ ((-(R' * S * R')) *ᵥ v) = -pseudoSq S (R'.toEuclideanLin u) := by
        rw [pseudoSq_def, pseudoInner_eq_dotProduct, Matrix.neg_mulVec, dotProduct_neg]
        exact congrArg Neg.neg (hquad_conj R' hR'_psd.isHermitian.isSymm v)
      rw [hquad]
      linarith
    have hQ'SR' : Q' * S * R' = 0 := by
      ext i j
      let u := EuclideanSpace.basisFun (Fin d) ℝ i
      let v := EuclideanSpace.basisFun (Fin d) ℝ j
      have hu_supp : Q'.toEuclideanLin u ∈ (multivariateGaussian 0 Q').support := by
        rw [multivariateGaussian_zero_support hQ'_psd]; exact ⟨u, rfl⟩
      have hv_supp : R'.toEuclideanLin v ∈ (multivariateGaussian 0 R').support := by
        rw [multivariateGaussian_zero_support hR'_psd]; exact ⟨v, rfl⟩
      have hcl : IsClosed {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          pseudoInner S p.1 p.2 = 0} :=
        isClosed_eq ((continuous_pseudoInner S).comp (continuous_fst.prodMk continuous_snd))
          continuous_const
      have hnull_prod : ((multivariateGaussian 0 Q').prod (multivariateGaussian 0 R'))
          {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            pseudoInner S p.1 p.2 = 0}ᶜ = 0 := by
        rw [← hmapX', ← hmapZ',
          ← (indepFun_iff_map_prod_eq_prod_map_map hX'_gauss.aemeasurable
            hZ'_gauss.aemeasurable).mp hind',
          Measure.map_apply (hX'_meas.prodMk hZ'_meas) hcl.measurableSet.compl]
        exact ae_iff.mp hae_ortho
      have hortho0 : pseudoInner S (Q'.toEuclideanLin u) (R'.toEuclideanLin v) = 0 := by
        by_contra hnot
        have hopen_prod : IsOpen (({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            pseudoInner S p.1 p.2 = 0}ᶜ) :
            Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := hcl.isOpen_compl
        obtain ⟨U₁, U₂, hU₁_open, hU₂_open, huU₁, hvU₂, hsub_prod⟩ :=
          isOpen_prod_iff.mp hopen_prod (Q'.toEuclideanLin u) (R'.toEuclideanLin v) hnot
        have hprod_zero : ((multivariateGaussian 0 Q').prod (multivariateGaussian 0 R'))
            (U₁ ×ˢ U₂) = 0 := measure_mono_null hsub_prod hnull_prod
        rw [Measure.prod_prod, mul_eq_zero] at hprod_zero
        rcases hprod_zero with h1 | h2
        · exact Measure.subset_compl_support_of_isOpen hU₁_open h1 huU₁ hu_supp
        · exact Measure.subset_compl_support_of_isOpen hU₂_open h2 hvU₂ hv_supp
      rw [pseudoInner_eq_dotProduct] at hortho0
      have hu_lp : (Q'.toEuclideanLin u).ofLp = Q' *ᵥ u.ofLp := rfl
      have hv_lp : (R'.toEuclideanLin v).ofLp = R' *ᵥ v.ofLp := rfl
      rw [hu_lp, hv_lp, ← Matrix.vecMul_transpose, hQ'_psd.isHermitian.isSymm.eq,
        Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at hortho0
      simp only [u, v, dotProduct, Matrix.vecMul, EuclideanSpace.basisFun_apply] at hortho0
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at hortho0
      · have hi1 : (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1 := Pi.single_eq_same i 1
        have hj1 : (EuclideanSpace.single j (1 : ℝ)).ofLp j = 1 := Pi.single_eq_same j 1
        rw [hi1, hj1, one_mul, mul_one, ← Matrix.mul_assoc] at hortho0
        exact hortho0
      · intro k _ hki
        have hk0 : (EuclideanSpace.single i (1 : ℝ)).ofLp k = 0 := Pi.single_eq_of_ne hki 1
        rw [hk0, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hkj
        have hk0 : (EuclideanSpace.single j (1 : ℝ)).ofLp k = 0 := Pi.single_eq_of_ne hkj 1
        rw [hk0, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hQR'_eq : (Q', R') = (Q, R) :=
      (huniq_QR (Q', R') ⟨hQ'_psd, hR'_psd, hsum', hQ'SQ', hR'SR', hQ'SR'⟩).trans
        (huniq_QR (Q, R) ⟨hQ, hR, hsum, hQSQ, hRSR, hQSR⟩).symm
    have hQ'_eq : Q' = Q := congrArg Prod.fst hQR'_eq
    have hR'_eq : R' = R := congrArg Prod.snd hQR'_eq
    have hmapX : Pmeas.map X = multivariateGaussian 0 Q :=
      law_eq_multivariateGaussian_zero hX_gauss hX_mean hQ hX_cov_eq_Q
    have hmapZ : Pmeas.map Z = multivariateGaussian 0 R :=
      law_eq_multivariateGaussian_zero hZ_gauss hZ_mean hR hZ_cov_eq_R
    have hjoint_XZ : Pmeas.map (fun ω ↦ (X' ω, Z' ω)) = Pmeas.map (fun ω ↦ (X ω, Z ω)) :=
      joint_gaussian_eq_of_zero_mean_zero_cov hX'_gauss hZ'_gauss hind' hX_gauss hZ_gauss hind_XZ
        (by rw [hmapX', hQ'_eq, hmapX]) (by rw [hmapZ', hR'_eq, hmapZ])
    have hjoint_XY : Pmeas.map (fun ω ↦ (X' ω, Y ω)) = Pmeas.map (fun ω ↦ (X ω, Y ω)) := by
      have hae1 : (fun ω ↦ (X' ω, Y ω)) =ᵐ[Pmeas] fun ω ↦ (X' ω, X' ω + Z' ω) :=
        hae_sum.mono fun ω hω ↦ Prod.ext rfl hω
      let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, p.1 + p.2)
      have hφ_meas : Measurable φ := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      rw [Measure.map_congr hae1]
      have h1 : Pmeas.map (fun ω ↦ (X' ω, X' ω + Z' ω)) =
          (Pmeas.map (fun ω ↦ (X' ω, Z' ω))).map φ := by
        rw [Measure.map_map hφ_meas (hX'_meas.prodMk hZ'_meas)]
        rfl
      have h2 : Pmeas.map (fun ω ↦ (X ω, Y ω)) = (Pmeas.map (fun ω ↦ (X ω, Z ω))).map φ := by
        have hX_meas : Measurable X := LP.continuous.measurable.comp hY_meas
        have hZ_meas : Measurable Z := LIP.continuous.measurable.comp hY_meas
        rw [Measure.map_map hφ_meas (hX_meas.prodMk hZ_meas)]
        congr 1
        funext ω
        exact Prod.ext rfl (hY_eq_XZ ω)
      rw [h1, hjoint_XZ, ← h2]
    let D : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {p | p.1 = P.toEuclideanLin p.2}
    have hD_cl : IsClosed D :=
      isClosed_eq continuous_fst (LP.continuous.comp continuous_snd)
    have hnull_D : (Pmeas.map (fun ω ↦ (X' ω, Y ω))) Dᶜ = 0 := by
      have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) :=
        (LP.continuous.measurable.comp hY_meas).prodMk hY_meas
      rw [hjoint_XY, Measure.map_apply hXY_meas hD_cl.measurableSet.compl]
      have hempty : (fun ω ↦ (X ω, Y ω)) ⁻¹' Dᶜ = ∅ := by ext ω; simp [D, X]
      rw [hempty, measure_empty]
    rw [Measure.map_apply (hX'_meas.prodMk hY_meas) hD_cl.measurableSet.compl] at hnull_D
    have hX'_ae_X : X' =ᵐ[Pmeas] X := by
      rw [Filter.EventuallyEq, ae_iff]
      exact hnull_D
    have hZ'_ae_Z : Z' =ᵐ[Pmeas] Z := by
      filter_upwards [hae_sum, hX'_ae_X] with ω hsum_ω hX_ω
      have h1 : Z' ω = Y ω - X' ω := eq_sub_of_add_eq' hsum_ω.symm
      have h2 : Z ω = Y ω - X ω := eq_sub_of_add_eq' (hY_eq_XZ ω).symm
      rw [h1, h2, hX_ω]
    exact ⟨hX'_ae_X, hZ'_ae_Z⟩
  have hX_eq_th9 : X = fun ω ↦ rvMean Pmeas Y + P.toEuclideanLin (Y ω - rvMean Pmeas Y) := by
    ext ω k
    simp [X, hY_mean]
  have hG_eq_th9 : G = {z | ∃ x : EuclideanSpace ℝ (Fin d),
      z = rvMean Pmeas Y + P.toEuclideanLin (x - rvMean Pmeas Y)} := by
    ext z
    simp only [G, SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq, hY_mean, zero_add,
      sub_zero, eq_comm]
  have hcond_X : Pmeas[Y | MeasurableSpace.comap X inferInstance] =ᵐ[Pmeas] X := by
    have hX_meas : Measurable X := LP.continuous.measurable.comp hY_meas
    rw [← isMartingaleCoupling_map_iff_condExp_ae_eq hX_meas
      hY_meas hX_gauss.integrable hY_gauss.integrable]
    have hfst_int : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) (Pmeas.map (fun ω ↦ (X ω, Y ω))) :=
      (integrable_map_measure continuous_fst.aestronglyMeasurable
        ((LP.continuous.measurable.comp hY_meas).prodMk hY_meas).aemeasurable).mpr
        hX_gauss.integrable
    have hsnd_int : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) (Pmeas.map (fun ω ↦ (X ω, Y ω))) :=
      (integrable_map_measure continuous_snd.aestronglyMeasurable
        ((LP.continuous.measurable.comp hY_meas).prodMk hY_meas).aemeasurable).mpr
        hY_gauss.integrable
    rw [isMartingaleCoupling_iff_forall_setIntegral_eq]
    refine ⟨inferInstance, measurable_fst, hfst_int, hsnd_int, fun B hB ↦ ?_⟩
    have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) :=
      (LP.continuous.measurable.comp hY_meas).prodMk hY_meas
    rw [setIntegral_map (measurable_fst hB) continuous_fst.aestronglyMeasurable
        hXY_meas.aemeasurable,
      setIntegral_map (measurable_fst hB) continuous_snd.aestronglyMeasurable
        hXY_meas.aemeasurable]
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Prod.fst ⁻¹' B) = X ⁻¹' B := rfl
    rw [hpre]
    have hsub_int : ∫ ω in X ⁻¹' B, (Y ω - X ω) ∂Pmeas = 0 := by
      have heq_Z : ∫ ω in X ⁻¹' B, (Y ω - X ω) ∂Pmeas = ∫ ω in X ⁻¹' B, Z ω ∂Pmeas := by
        refine setIntegral_congr_fun ((LP.continuous.measurable.comp hY_meas) hB) fun ω _ ↦ ?_
        exact (eq_sub_of_add_eq' (hY_eq_XZ ω).symm).symm
      rw [heq_Z]
      ext k
      have hk_zero : (∫ ω in X ⁻¹' B, Z ω ∂Pmeas).ofLp k = 0 := by
        let pk : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj k
        change pk (∫ ω in X ⁻¹' B, Z ω ∂Pmeas) = 0
        rw [← ContinuousLinearMap.integral_comp_comm pk hZ_gauss.integrable.integrableOn]
        change ∫ ω in X ⁻¹' B, (Z ω).ofLp k ∂Pmeas = 0
        rw [← integral_indicator (hX_meas hB)]
        have hind_k : IndepFun (Set.indicator (X ⁻¹' B) (fun _ : Ω ↦ (1 : ℝ)))
            (fun ω ↦ (Z ω).ofLp k) Pmeas := by
          have hind_X :
            IndepFun ((Set.indicator B (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) ∘ X)
              (fun ω ↦ (Z ω).ofLp k) Pmeas :=
            hind_XZ.comp (measurable_const.indicator hB) pk.measurable
          convert hind_X using 1
          ext ω; rfl
        have hmul_eq : (Set.indicator (X ⁻¹' B) (fun ω ↦ (Z ω).ofLp k)) =
            (Set.indicator (X ⁻¹' B) (fun _ : Ω ↦ (1 : ℝ))) * (fun ω ↦ (Z ω).ofLp k) := by
          ext ω; dsimp [Pi.mul_apply]; by_cases hω : ω ∈ X ⁻¹' B <;> simp [hω]
        rw [hmul_eq, ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_k
          ((measurable_const.indicator (hX_meas hB)).aestronglyMeasurable)
          (pk.integrable_comp hZ_gauss.integrable).aestronglyMeasurable]
        have hZk0 : ∫ ω, (Z ω).ofLp k ∂Pmeas = 0 := by
          change ∫ ω, pk (Z ω) ∂Pmeas = 0
          rw [ContinuousLinearMap.integral_comp_comm pk hZ_gauss.integrable]
          change (rvMean Pmeas Z).ofLp k = 0
          rw [hZ_mean]; rfl
        rw [hZk0, mul_zero]
      exact hk_zero
    rw [integral_sub (hY_gauss.integrable.integrableOn) (hX_gauss.integrable.integrableOn),
      sub_eq_zero] at hsub_int
    exact hsub_int.symm
  have hth9 := (affine_optimal_set_iff_linear_martingale hS hY_meas hY_gauss.memLp_two hSigma).2
  rw [← hX_eq_th9, ← hG_eq_th9] at hth9
  obtain ⟨hplan, hγ_opt, hγ_uniq, hG_max, hG_opt, _, hG_uniq_of_supp⟩ := hth9 hcond_X
  have hsupp_X_eq_G : G = (Pmeas.map X).support := by
    have hmapX : Pmeas.map X = multivariateGaussian 0 Q :=
      law_eq_multivariateGaussian_zero hX_gauss hX_mean hQ hX_cov_eq_Q
    rw [hmapX, multivariateGaussian_zero_support hQ]
    dsimp [G]
    ext z
    simp only [SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      have hSigma_det : IsUnit (rvCovMatrix Pmeas Y).det := IsUnit.mk0 _ hSigma.det_pos.ne'
      have hP_eq : P = Q * (rvCovMatrix Pmeas Y)⁻¹ := by
        calc P = (P * rvCovMatrix Pmeas Y) * (rvCovMatrix Pmeas Y)⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSigma_det, Matrix.mul_one]
          _ = Q * (rvCovMatrix Pmeas Y)⁻¹ :=
              congrArg (· * (rvCovMatrix Pmeas Y)⁻¹) hPSigma_eq_Q
      refine ⟨(rvCovMatrix Pmeas Y)⁻¹.toEuclideanLin w, ?_⟩
      ext k
      dsimp [Matrix.toEuclideanLin]
      rw [Matrix.mulVec_mulVec]
      exact congrFun (congrArg (fun M ↦ M *ᵥ w.ofLp) hP_eq.symm) k
    · rintro ⟨w, rfl⟩
      refine ⟨(rvCovMatrix Pmeas Y).toEuclideanLin w, ?_⟩
      ext k
      dsimp [Matrix.toEuclideanLin]
      rw [Matrix.mulVec_mulVec]
      exact congrFun (congrArg (fun M ↦ M *ᵥ w.ofLp) hPSigma_eq_Q) k
  refine ⟨⟨hX_gauss, hZ_gauss, hX_mean, hZ_mean, hind_XZ⟩,
    ⟨hY_eq_XZ, hX_nonneg, hZ_nonpos, hXZ_ortho⟩,
    h_uniq,
    ⟨hplan, hγ_opt, hγ_uniq, hG_max, hG_opt,
      fun G' hG'_max hG'_le ↦ hG_uniq_of_supp hsupp_X_eq_G G' hG'_max
        fun H hH ↦ hG'_le.trans (hG_opt H hH)⟩⟩

end Theorem10

end Papers.arxiv_2209_04664
