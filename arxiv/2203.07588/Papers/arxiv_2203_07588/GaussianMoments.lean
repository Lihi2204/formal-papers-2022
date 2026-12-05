module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Hien Quoc Ngo, and
Michail Matthaiou, "When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case",
arXiv:2203.07588 (v1), https://arxiv.org/abs/2203.07588. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07588.PathMatrices
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

/-!
# Complex and Real Gaussian Moments, $L^2$ Orthogonality, and Eq. (22) Signal Decomposition

This module provides probabilistic foundations for the downlink spectral efficiency analysis of
cell-free massive MIMO OTFS systems in Section III of arXiv:2203.07588v1, built on canonical
`TauCeti.Probability.properComplexGaussianMeasure` and `ProbabilityTheory.gaussianReal` carriers
under standard Lean axioms.

## Main declarations

* `complexNormalMeasure`, `complexNormalMeasure_def`,
  `isProbabilityMeasure_complexNormalMeasure`: scalar circularly symmetric complex normal law
  $\mathcal{CN}(0, v)$ defined as the one-dimensional marginal of
  `TauCeti.Probability.properComplexGaussianMeasure`.
* `memLp_of_hasLaw_complexNormal`, `integrable_of_hasLaw_complexNormal`,
  `integral_eq_zero_of_hasLaw_complexNormal`, `integral_sq_eq_zero_of_hasLaw_complexNormal`,
  `integral_norm_sq_of_hasLaw_complexNormal`, `integral_mul_conj_of_hasLaw_complexNormal`,
  `integral_norm_pow_four_of_hasLaw_complexNormal`: $L^p$ integrability and exact first, second,
  circular-symmetry, and fourth moments for $\mathcal{CN}(0, v)$ random variables.
* `memLp_ofReal_of_hasLaw_stdGaussianReal`, `integral_ofReal_eq_zero_of_hasLaw_stdGaussianReal`,
  `integral_norm_sq_ofReal_of_hasLaw_stdGaussianReal`,
  `integral_mul_conj_ofReal_of_hasLaw_stdGaussianReal`: complex-cast moments for standard real
  Gaussian $\mathcal{N}(0, 1)$ data symbols.
* `integral_mul_conj_eq_mul_integral_of_indepFun`, `integral_mul_conj_eq_zero_of_indepFun`,
  `integral_norm_sq_add_of_orthog`, `integral_norm_sq_sum_eq_sum_norm_sq_of_orthog`,
  `integral_norm_sq_sub_const_eq`: generic $L^2$ orthogonality and variance-of-sum identities.
* `DlRvIndex`, `dlRvFamily`: joint indexing of channel estimates, estimation errors, downlink
  symbols, and receiver AWGN for mutual-independence hypotheses.
* `effectiveBeamformingGain`, `buGain`, `desiredSignalTerm`, `beamformingUncertaintyTerm`,
  `isiNormalized`, `isiTerm`, `iuiNormalized`, `iuiTerm`,
  `downlinkReceivedVec_apply_eq_five_terms`: deterministic five-term decomposition of the
  downlink received delay-Doppler sample $z_{d,qr}$.

## Source correspondence

* `ICC-2022_CameraReady.tex` (arXiv:2203.07588v1):
  - Section II-A, Section II-B, Section III (Gaussian channel, estimation error, data symbol, and
    AWGN distributions): `complexNormalMeasure`, moment lemmas, `DlRvIndex`, `dlRvFamily`.
  - Eq. (22): `effectiveBeamformingGain`, `buGain`, `desiredSignalTerm`,
    `beamformingUncertaintyTerm`, `isiNormalized`, `isiTerm`, `iuiNormalized`, `iuiTerm`,
    `downlinkReceivedVec_apply_eq_five_terms`.

## Formalization notes

None in this module (see `Papers/arxiv_2203_07588/README.md` under `## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal ComplexOrder

namespace Papers.arxiv_2203_07588

/-! ### 1. Scalar Circularly Symmetric Complex Normal Measure and Moments -/

/-- Scalar circularly symmetric complex normal measure $\mathcal{CN}(0, v)$ on $\mathbb{C}$,
defined as the coordinate pushforward of the $1 \times 1$ proper complex Gaussian measure
`TauCeti.Probability.properComplexGaussianMeasure` with mean $0$ and variance matrix $(v)$. -/
noncomputable def complexNormalMeasure (v : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (Matrix.of fun _ _ ↦ (v : ℂ))).map (fun z ↦ z 0)

/-- Definitional formula for `complexNormalMeasure`. -/
theorem complexNormalMeasure_def (v : ℝ) :
    complexNormalMeasure v =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.of fun _ _ ↦ (v : ℂ))).map (fun z ↦ z 0) := by rfl

private lemma aemeasurable_eval_zero (v : ℝ) :
    AEMeasurable (fun z : Fin 1 → ℂ ↦ z 0)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.of fun _ _ ↦ (v : ℂ))) :=
  (measurable_pi_apply (0 : Fin 1)).aemeasurable

/-- The scalar complex normal measure `complexNormalMeasure v` is a probability measure. -/
instance isProbabilityMeasure_complexNormalMeasure (v : ℝ) :
    IsProbabilityMeasure (complexNormalMeasure v) := by
  rw [complexNormalMeasure_def, Measure.isProbabilityMeasure_map_iff (aemeasurable_eval_zero v)]
  infer_instance

private lemma posSemidef_oneByOne_of_nonneg {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun (_ _ : Fin 1) ↦ (v : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply]
  · intro x
    have hcalc : star x ⬝ᵥ (Matrix.of fun (_ _ : Fin 1) ↦ (v : ℂ)) *ᵥ x =
        ((v * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Matrix.of_apply]
      have hnorm : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        star (x 0) * ((v : ℂ) * x 0) = (v : ℂ) * (star (x 0) * x 0) := by ring
        _ = (v : ℂ) * ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
        _ = ((v * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcalc, Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
      Complex.ofReal_im]
    exact ⟨mul_nonneg hv (sq_nonneg _), rfl⟩

private lemma memLp_id_complexNormalMeasure (v : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (id : ℂ → ℂ) p (complexNormalMeasure v) := by
  rw [complexNormalMeasure_def,
    memLp_map_measure_iff aestronglyMeasurable_id (aemeasurable_eval_zero v)]
  exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (Matrix.of fun _ _ ↦ (v : ℂ)) 0 p hp

/-- Any random variable with law `complexNormalMeasure v` belongs to $L^p(P)$ for every
$p \neq \infty$. -/
theorem memLp_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp X p P :=
  hX.memLp (memLp_id_complexNormalMeasure v p hp)

/-- Any random variable with law `complexNormalMeasure v` is Bochner integrable. -/
theorem integrable_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P) : Integrable X P :=
  memLp_one_iff_integrable.mp (memLp_of_hasLaw_complexNormal hX 1 ENNReal.one_ne_top)

/-- Mean-zero property of a scalar circularly symmetric complex normal random variable:
$\mathbb{E}[X] = 0$. -/
theorem integral_eq_zero_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P) :
    ∫ ω, X ω ∂P = 0 := by
  rw [hX.integral_eq, complexNormalMeasure_def]
  change ∫ y : ℂ, id y ∂((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (Matrix.of fun _ _ ↦ (v : ℂ))).map (fun z ↦ z 0)) = 0
  rw [integral_map (aemeasurable_eval_zero v) aestronglyMeasurable_id]
  have hint : Integrable (fun z : Fin 1 → ℂ ↦ z)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.of fun _ _ ↦ (v : ℂ))) := by
    rw [integrable_pi_iff]
    intro i
    exact memLp_one_iff_integrable.mp
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (Matrix.of fun _ _ ↦ (v : ℂ)) i 1 ENNReal.one_ne_top)
  have heval := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).integral_comp_comm hint
  simpa [TauCeti.Probability.integral_id_properComplexGaussianMeasure] using heval

/-- Circular symmetry (vanishing pseudo-variance) of a $\mathcal{CN}(0, v)$ random variable for
$v \ge 0$: $\mathbb{E}[X^2] = 0$. -/
theorem integral_sq_eq_zero_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P) (hv : 0 ≤ v) :
    ∫ ω, X ω * X ω ∂P = 0 := by
  have hcont : Continuous (fun x : ℂ ↦ x * x) := continuous_id.mul continuous_id
  change ∫ ω, ((fun x : ℂ ↦ x * x) ∘ X) ω ∂P = 0
  rw [hX.integral_comp hcont.aestronglyMeasurable, complexNormalMeasure_def,
    integral_map (aemeasurable_eval_zero v) hcont.aestronglyMeasurable]
  have h := TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (posSemidef_oneByOne_of_nonneg hv) 0 0
  simpa using h

/-- Second moment of a $\mathcal{CN}(0, v)$ random variable for $v \ge 0$:
$\mathbb{E}[\|X\|^2] = v$. -/
theorem integral_norm_sq_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P) (hv : 0 ≤ v) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P = v := by
  have hcont : Continuous (fun x : ℂ ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
  change ∫ ω, ((fun x : ℂ ↦ ‖x‖ ^ 2) ∘ X) ω ∂P = v
  rw [hX.integral_comp hcont.aestronglyMeasurable, complexNormalMeasure_def,
    integral_map (aemeasurable_eval_zero v) hcont.aestronglyMeasurable]
  have h := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (posSemidef_oneByOne_of_nonneg hv) 0
  simpa using h

/-- Hermitian second moment of a $\mathcal{CN}(0, v)$ random variable for $v \ge 0$:
$\mathbb{E}[X X^*] = v$. -/
theorem integral_mul_conj_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P) (hv : 0 ≤ v) :
    ∫ ω, X ω * star (X ω) ∂P = (v : ℂ) := by
  have hcont : Continuous (fun x : ℂ ↦ x * star x) := continuous_id.mul continuous_star
  change ∫ ω, ((fun x : ℂ ↦ x * star x) ∘ X) ω ∂P = (v : ℂ)
  rw [hX.integral_comp hcont.aestronglyMeasurable, complexNormalMeasure_def,
    integral_map (aemeasurable_eval_zero v) hcont.aestronglyMeasurable]
  have h := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (posSemidef_oneByOne_of_nonneg hv) 0 0
  simpa using h

private lemma integral_ofReal_complex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : Ω → ℝ) : ∫ ω, (f ω : ℂ) ∂P = ((∫ ω, f ω ∂P : ℝ) : ℂ) := by
  simpa [RCLike.ofReal_eq_complex_ofReal] using (integral_ofReal (μ := P) (𝕜 := ℂ) (f := f))

/-- Fourth moment of a $\mathcal{CN}(0, v)$ random variable for $v \ge 0$:
$\mathbb{E}[\|X\|^4] = 2 v^2$. -/
theorem integral_norm_pow_four_of_hasLaw_complexNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℂ} {v : ℝ} (hX : HasLaw X (complexNormalMeasure v) P)
    (hv : 0 ≤ v) :
    ∫ ω, ‖X ω‖ ^ 4 ∂P = 2 * v ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_ofReal_complex]
  have hcont : Continuous (fun x : ℂ ↦ ((‖x‖ ^ 4 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_norm.pow 4)
  change ∫ ω, ((fun x : ℂ ↦ ((‖x‖ ^ 4 : ℝ) : ℂ)) ∘ X) ω ∂P = ((2 * v ^ 2 : ℝ) : ℂ)
  rw [hX.integral_comp hcont.aestronglyMeasurable, complexNormalMeasure_def,
    integral_map (aemeasurable_eval_zero v) hcont.aestronglyMeasurable]
  have h := TauCeti.Probability.integral_prod_norm_sq_sub_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) (posSemidef_oneByOne_of_nonneg hv) (fun _ : Fin 2 ↦ (0 : Fin 1))
  have h_eq :
      (fun z : Fin 1 → ℂ ↦ ((‖z 0‖ ^ 4 : ℝ) : ℂ)) =
        (fun z : Fin 1 → ℂ ↦ ∏ _i : Fin 2, ((‖z 0 - (0 : Fin 1 → ℂ) 0‖ : ℂ) ^ 2)) := by
    funext z
    simp only [Pi.zero_apply, sub_zero, Fin.prod_univ_two]
    push_cast
    ring
  rw [h_eq, h, Matrix.permanent]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, Fintype.card_perm, Nat.factorial, nsmul_eq_mul]
  push_cast
  ring

/-! ### 2. Standard Real Gaussian Cast to $\mathbb{C}$ -/

/-- A standard real Gaussian random variable $s \sim \mathcal{N}(0, 1)$ cast to $\mathbb{C}$
belongs to $L^p(P)$ for every $p \neq \infty$. -/
theorem memLp_ofReal_of_hasLaw_stdGaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (s ω : ℂ)) p P := by
  have hmem : MemLp s p P := hs.memLp (memLp_id_gaussianReal' p hp)
  exact Complex.ofRealCLM.comp_memLp' hmem

/-- Mean-zero property of a standard real Gaussian cast to $\mathbb{C}$:
$\mathbb{E}[(s : \mathbb{C})] = 0$. -/
theorem integral_ofReal_eq_zero_of_hasLaw_stdGaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) :
    ∫ ω, (s ω : ℂ) ∂P = 0 := by
  rw [integral_ofReal_complex, hs.integral_eq, integral_id_gaussianReal, Complex.ofReal_zero]

/-- Unit second moment of a standard real Gaussian cast to $\mathbb{C}$:
$\mathbb{E}[\|(s : \mathbb{C})\|^2] = 1$. -/
theorem integral_norm_sq_ofReal_of_hasLaw_stdGaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) :
    ∫ ω, ‖(s ω : ℂ)‖ ^ 2 ∂P = 1 := by
  have hpt : ∀ ω, ‖(s ω : ℂ)‖ ^ 2 = (s ω) ^ 2 := fun ω ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hpt]
  have hcont : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
  change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ s) ω ∂P = 1
  rw [hs.integral_comp hcont.aestronglyMeasurable]
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
  linarith

/-- Hermitian second moment of a standard real Gaussian cast to $\mathbb{C}$:
$\mathbb{E}[(s : \mathbb{C}) (s : \mathbb{C})^*] = 1$. -/
theorem integral_mul_conj_ofReal_of_hasLaw_stdGaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Ω → ℝ} (hs : HasLaw s (gaussianReal 0 1) P) :
    ∫ ω, (s ω : ℂ) * star (s ω : ℂ) ∂P = 1 := by
  have hpt : ∀ ω, (s ω : ℂ) * star (s ω : ℂ) = ((‖(s ω : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun ω ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpt]
  rw [integral_ofReal_complex, integral_norm_sq_ofReal_of_hasLaw_stdGaussianReal hs,
    Complex.ofReal_one]

/-! ### 3. Generic $L^2$ Orthogonality and Variance-of-Sum Identities -/

/-- Factoring the Hermitian cross-expectation of two independent complex random variables:
$\mathbb{E}[X Y^*] = \mathbb{E}[X] \mathbb{E}[Y]^*$. -/
theorem integral_mul_conj_eq_mul_integral_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℂ} (hXY : X ⟂ᵢ[P] Y)
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    ∫ ω, X ω * star (Y ω) ∂P = (∫ ω, X ω ∂P) * star (∫ ω, Y ω ∂P) := by
  have hXstar : X ⟂ᵢ[P] (fun ω ↦ star (Y ω)) :=
    hXY.comp measurable_id continuous_star.measurable
  have hYstar : AEStronglyMeasurable (fun ω ↦ star (Y ω)) P :=
    continuous_star.comp_aestronglyMeasurable hY
  rw [hXstar.integral_fun_mul_eq_mul_integral hX hYstar]
  congr 1
  exact integral_conj

/-- Two independent complex random variables with at least one having mean zero are $L^2$
orthogonal: $\mathbb{E}[X Y^*] = 0$. -/
theorem integral_mul_conj_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℂ} (hXY : X ⟂ᵢ[P] Y)
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P)
    (hmean : ∫ ω, X ω ∂P = 0 ∨ ∫ ω, Y ω ∂P = 0) :
    ∫ ω, X ω * star (Y ω) ∂P = 0 := by
  rw [integral_mul_conj_eq_mul_integral_of_indepFun hXY hX hY]
  rcases hmean with h | h <;> simp [h]

private lemma integrable_mul_conj_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * star (g ω)) P := by
  have hgstar : MemLp (fun ω ↦ star (g ω)) 2 P :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg
  exact hf.integrable_mul hgstar

private lemma memLp_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℂ) (hmem : ∀ i ∈ S, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ S, f i ω) 2 P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : MemLp (f a) 2 P := hmem a (Finset.mem_insert_self a s)
    have hms : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hms

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℂ) (hint : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) P := hint a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℂ) (hint : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ S, f i ω ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) P := hint a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_aux s f (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hfs, ih (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

/-- Pythagorean identity for two $L^2$-orthogonal complex random variables:
$\mathbb{E}[\|f + g\|^2] = \mathbb{E}[\|f\|^2] + \mathbb{E}[\|g\|^2]$. -/
theorem integral_norm_sq_add_of_orthog {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (horth : ∫ ω, f ω * star (g ω) ∂P = 0) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂P = (∫ ω, ‖f ω‖ ^ 2 ∂P) + ∫ ω, ‖g ω‖ ^ 2 ∂P := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← integral_ofReal_complex]
  have hsq : ∀ (x : ℂ), ((‖x‖ ^ 2 : ℝ) : ℂ) = x * star x := fun x ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hsq]
  have hexp : ∀ ω, (f ω + g ω) * star (f ω + g ω) =
      (f ω * star (f ω) + f ω * star (g ω)) + (g ω * star (f ω) + g ω * star (g ω)) := by
    intro ω
    rw [star_add]
    ring
  simp_rw [hexp]
  have hff : Integrable (fun ω ↦ f ω * star (f ω)) P := integrable_mul_conj_of_memLp_two hf hf
  have hfg : Integrable (fun ω ↦ f ω * star (g ω)) P := integrable_mul_conj_of_memLp_two hf hg
  have hgf : Integrable (fun ω ↦ g ω * star (f ω)) P := integrable_mul_conj_of_memLp_two hg hf
  have hgg : Integrable (fun ω ↦ g ω * star (g ω)) P := integrable_mul_conj_of_memLp_two hg hg
  have h1 : Integrable (fun ω ↦ f ω * star (f ω) + f ω * star (g ω)) P := hff.add hfg
  have h2 : Integrable (fun ω ↦ g ω * star (f ω) + g ω * star (g ω)) P := hgf.add hgg
  rw [integral_add h1 h2, integral_add hff hfg, integral_add hgf hgg]
  have horth' : ∫ ω, g ω * star (f ω) ∂P = 0 := by
    have hpt : ∀ ω, g ω * star (f ω) = star (f ω * star (g ω)) := fun ω ↦ by
      rw [star_mul', star_star, mul_comm]
    simp_rw [hpt]
    have hconj : ∫ ω, star (f ω * star (g ω)) ∂P = star (∫ ω, f ω * star (g ω) ∂P) := integral_conj
    rw [hconj, horth, star_zero]
  rw [horth, horth', add_zero, zero_add]

/-- Finite-sum Pythagorean identity for pairwise $L^2$-orthogonal complex random variables:
$\mathbb{E}[\|\sum_{i \in S} f_i\|^2] = \sum_{i \in S} \mathbb{E}[\|f_i\|^2]$. -/
theorem integral_norm_sq_sum_eq_sum_norm_sq_of_orthog {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Finset ι) (f : ι → Ω → ℂ)
    (hmem : ∀ i ∈ S, MemLp (f i) 2 P)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∫ ω, f i ω * star (f j ω) ∂P = 0) :
    ∫ ω, ‖∑ i ∈ S, f i ω‖ ^ 2 ∂P = ∑ i ∈ S, ∫ ω, ‖f i ω‖ ^ 2 ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : MemLp (f a) 2 P := hmem a (Finset.mem_insert_self a s)
    have hms : ∀ i ∈ s, MemLp (f i) 2 P := fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi)
    have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := memLp_finset_sum_aux s f hms
    have hcross : ∫ ω, f a ω * star (∑ i ∈ s, f i ω) ∂P = 0 := by
      have hpt : ∀ ω, f a ω * star (∑ i ∈ s, f i ω) = ∑ i ∈ s, f a ω * star (f i ω) :=
        fun ω ↦ by rw [star_sum, Finset.mul_sum]
      simp_rw [hpt]
      rw [integral_finset_sum_aux s (fun i ω ↦ f a ω * star (f i ω))
        (fun i hi ↦ integrable_mul_conj_of_memLp_two hfa (hms i hi))]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne
    have hsplit : ∀ ω, ‖∑ i ∈ insert a s, f i ω‖ ^ 2 = ‖f a ω + ∑ i ∈ s, f i ω‖ ^ 2 :=
      fun ω ↦ by rw [Finset.sum_insert ha]
    simp_rw [hsplit]
    rw [integral_norm_sq_add_of_orthog hfa hsum_mem hcross,
      ih hms (fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij),
      Finset.sum_insert ha]

/-- Variance identity for a square-integrable complex random variable with mean $c$:
$\mathbb{E}[\|X - c\|^2] = \mathbb{E}[\|X\|^2] - \|c\|^2$. -/
theorem integral_norm_sq_sub_const_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℂ} {c : ℂ} (hX : MemLp X 2 P)
    (hmean : ∫ ω, X ω ∂P = c) :
    ∫ ω, ‖X ω - c‖ ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) - ‖c‖ ^ 2 := by
  have hc : MemLp (fun _ : Ω ↦ c) 2 P := memLp_const c
  have hsub : MemLp (fun ω ↦ X ω - c) 2 P := hX.sub hc
  have horth : ∫ ω, (X ω - c) * star c ∂P = 0 := by
    rw [integral_mul_const, integral_sub (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two))
      (integrable_const c), hmean, integral_const, probReal_univ, one_smul, sub_self, zero_mul]
  have hadd := integral_norm_sq_add_of_orthog hsub hc horth
  have hcancel : ∀ ω, (X ω - c) + c = X ω := fun ω ↦ sub_add_cancel (X ω) c
  simp_rw [hcancel] at hadd
  rw [integral_const, probReal_univ, one_smul] at hadd
  linarith

/-! ### 4. Joint Downlink Random-Variable Indexing -/

/-- Index type for the jointly independent random variables in the downlink OTFS model:
channel estimates $\hat{h}_{pq,i}$, MMSE estimation errors $\varepsilon_{pq,i}$, real downlink
data symbols $s_{qr}$, and receiver AWGN entries $w_{d,qr}$. -/
abbrev DlRvIndex (N M M_a K_u : ℕ) (L : Fin M_a → Fin K_u → ℕ) :=
  ((Σ p : Fin M_a, Σ q : Fin K_u, Fin (L p q)) ⊕
    (Σ p : Fin M_a, Σ q : Fin K_u, Fin (L p q))) ⊕
  ((Fin K_u × Fin (N * M)) ⊕ Fin (N * M))

/-- Joint family of complex-valued random variables indexed by `DlRvIndex`, combining channel
estimates $\hat{h}_{pq,i}$, estimation errors $\varepsilon_{pq,i}$, complex-cast real symbols
$(s_{qr} : \mathbb{C})$, and receiver AWGN $w_{d,qr}$. -/
def dlRvFamily {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ) :
    DlRvIndex N M M_a K_u L → Ω → ℂ
  | Sum.inl (Sum.inl ⟨p, q, i⟩) => h_hat p q i
  | Sum.inl (Sum.inr ⟨p, q, i⟩) => ε p q i
  | Sum.inr (Sum.inl (q, r)) => fun ω ↦ (s_real q r ω : ℂ)
  | Sum.inr (Sum.inr r) => w r

/-- Evaluation of `dlRvFamily` at a channel-estimate index. -/
@[simp]
theorem dlRvFamily_hHat {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    dlRvFamily h_hat ε s_real w (Sum.inl (Sum.inl ⟨p, q, i⟩)) = h_hat p q i := by rfl

/-- Evaluation of `dlRvFamily` at a channel-estimation-error index. -/
@[simp]
theorem dlRvFamily_err {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (p : Fin M_a) (q : Fin K_u) (i : Fin (L p q)) :
    dlRvFamily h_hat ε s_real w (Sum.inl (Sum.inr ⟨p, q, i⟩)) = ε p q i := by rfl

/-- Evaluation of `dlRvFamily` at a downlink data-symbol index. -/
@[simp]
theorem dlRvFamily_symbol {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (q : Fin K_u) (r : Fin (N * M)) :
    dlRvFamily h_hat ε s_real w (Sum.inr (Sum.inl (q, r))) = fun ω ↦ (s_real q r ω : ℂ) := by rfl

/-- Evaluation of `dlRvFamily` at a receiver AWGN index. -/
@[simp]
theorem dlRvFamily_noise {N M M_a K_u : ℕ} {L : Fin M_a → Fin K_u → ℕ} {Ω : Type*}
    (h_hat ε : ∀ p q, Fin (L p q) → Ω → ℂ)
    (s_real : Fin K_u → Fin (N * M) → Ω → ℝ) (w : Fin (N * M) → Ω → ℂ)
    (r : Fin (N * M)) :
    dlRvFamily h_hat ε s_real w (Sum.inr (Sum.inr r)) = w r := by rfl

/-! ### 5. Entrywise Downlink Signal Decomposition (Equation (22)) -/

/-- Effective diagonal conjugate-beamforming gain random variable
$G_{q,r} = \sum_{p=1}^{M_a} \eta_{pq}^{1/2}
[\mathbf{H}_{pq} \hat{\mathbf{H}}_{pq}^\dagger]_{(r,r)}$ at user $q$ and delay-Doppler grid
index $r$. -/
noncomputable def effectiveBeamformingGain {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  ∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) * ((H p q) * (H_hat p q)ᴴ) r r

/-- Definitional formula for `effectiveBeamformingGain`. -/
theorem effectiveBeamformingGain_def {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (q : Fin K_u) (r : Fin (N * M)) :
    effectiveBeamformingGain η H H_hat q r =
      ∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) * ((H p q) * (H_hat p q)ᴴ) r r := by rfl

/-- Precoding (beamforming) gain uncertainty
$\mathbb{BU}_q = \sum_{p=1}^{M_a} \eta_{pq}^{1/2}
[\mathbf{H}_{pq} \hat{\mathbf{H}}_{pq}^\dagger]_{(r,r)} - \mathbb{DS}_q$. -/
noncomputable def buGain {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  effectiveBeamformingGain η H H_hat q r - ds_q

/-- Definitional formula for `buGain`. -/
theorem buGain_def {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (q : Fin K_u) (r : Fin (N * M)) :
    buGain η H H_hat ds_q q r = effectiveBeamformingGain η H H_hat q r - ds_q := by rfl

/-- Desired signal term $\sqrt{\rho_d}\,\mathbb{DS}_q s_{qr}$ in the downlink signal
decomposition. -/
noncomputable def desiredSignalTerm {N M K_u : ℕ} (ρ_d : ℝ) (ds_q : ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  (Real.sqrt ρ_d : ℂ) * ds_q * s q r

/-- Definitional formula for `desiredSignalTerm`. -/
theorem desiredSignalTerm_def {N M K_u : ℕ} (ρ_d : ℝ) (ds_q : ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) :
    desiredSignalTerm ρ_d ds_q s q r = (Real.sqrt ρ_d : ℂ) * ds_q * s q r := by rfl

/-- Precoding gain uncertainty term $\sqrt{\rho_d}\,\mathbb{BU}_q s_{qr}$ in the downlink signal
decomposition. -/
noncomputable def beamformingUncertaintyTerm {N M M_a K_u : ℕ} (ρ_d : ℝ)
    (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  (Real.sqrt ρ_d : ℂ) * buGain η H H_hat ds_q q r * s q r

/-- Definitional formula for `beamformingUncertaintyTerm`. -/
theorem beamformingUncertaintyTerm_def {N M M_a K_u : ℕ} (ρ_d : ℝ)
    (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) :
    beamformingUncertaintyTerm ρ_d η H H_hat ds_q s q r =
      (Real.sqrt ρ_d : ℂ) * buGain η H H_hat ds_q q r * s q r := by rfl

/-- Normalized inter-symbol interference (ISI) random variable (without $\sqrt{\rho_d}$):
$\sum_{p=1}^{M_a} \sum_{r' \neq r} \eta_{pq}^{1/2}
[\mathbf{H}_{pq} \hat{\mathbf{H}}_{pq}^\dagger]_{(r,r')} s_{qr'}$. -/
noncomputable def isiNormalized {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  ∑ p : Fin M_a, ∑ r' ∈ Finset.univ.erase r,
    (Real.sqrt (η p q) : ℂ) * ((H p q) * (H_hat p q)ᴴ) r r' * s q r'

/-- Definitional formula for `isiNormalized`. -/
theorem isiNormalized_def {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) :
    isiNormalized η H H_hat s q r =
      ∑ p : Fin M_a, ∑ r' ∈ Finset.univ.erase r,
        (Real.sqrt (η p q) : ℂ) * ((H p q) * (H_hat p q)ᴴ) r r' * s q r' := by rfl

/-- Inter-symbol interference term $\mathbb{I}_{q,1}$ in the downlink signal decomposition. -/
noncomputable def isiTerm {N M M_a K_u : ℕ} (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  (Real.sqrt ρ_d : ℂ) * isiNormalized η H H_hat s q r

/-- Definitional formula for `isiTerm`. -/
theorem isiTerm_def {N M M_a K_u : ℕ} (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) :
    isiTerm ρ_d η H H_hat s q r = (Real.sqrt ρ_d : ℂ) * isiNormalized η H H_hat s q r := by rfl

/-- Normalized inter-user interference (IUI) random variable (without $\sqrt{\rho_d}$):
$\sum_{p=1}^{M_a} \sum_{q' \neq q} \sum_{r'} \eta_{pq'}^{1/2}
[\mathbf{H}_{pq} \hat{\mathbf{H}}_{pq'}^\dagger]_{(r,r')} s_{q'r'}$. -/
noncomputable def iuiNormalized {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  ∑ p : Fin M_a, ∑ q' ∈ Finset.univ.erase q, ∑ r' : Fin (N * M),
    (Real.sqrt (η p q') : ℂ) * ((H p q) * (H_hat p q')ᴴ) r r' * s q' r'

/-- Definitional formula for `iuiNormalized`. -/
theorem iuiNormalized_def {N M M_a K_u : ℕ} (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) :
    iuiNormalized η H H_hat s q r =
      ∑ p : Fin M_a, ∑ q' ∈ Finset.univ.erase q, ∑ r' : Fin (N * M),
        (Real.sqrt (η p q') : ℂ) * ((H p q) * (H_hat p q')ᴴ) r r' * s q' r' := by rfl

/-- Inter-user interference term $\mathbb{I}_{q,2}$ in the downlink signal decomposition. -/
noncomputable def iuiTerm {N M M_a K_u : ℕ} (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) : ℂ :=
  (Real.sqrt ρ_d : ℂ) * iuiNormalized η H H_hat s q r

/-- Definitional formula for `iuiTerm`. -/
theorem iuiTerm_def {N M M_a K_u : ℕ} (ρ_d : ℝ) (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (s : Fin K_u → (Fin (N * M) → ℂ)) (q : Fin K_u) (r : Fin (N * M)) :
    iuiTerm ρ_d η H H_hat s q r = (Real.sqrt ρ_d : ℂ) * iuiNormalized η H H_hat s q r := by rfl

/-- The $r$-th delay-Doppler entry $z_{d,qr}$ of `downlinkReceivedVec` decomposes into the
desired signal, precoding gain uncertainty, inter-symbol interference, inter-user interference,
and AWGN terms. -/
theorem downlinkReceivedVec_apply_eq_five_terms {N M M_a K_u : ℕ} (ρ_d : ℝ)
    (η : Fin M_a → Fin K_u → ℝ)
    (H H_hat : Fin M_a → Fin K_u → Matrix (Fin (N * M)) (Fin (N * M)) ℂ)
    (ds_q : ℂ) (s : Fin K_u → (Fin (N * M) → ℂ)) (w_dq : Fin (N * M) → ℂ)
    (q : Fin K_u) (r : Fin (N * M)) :
    downlinkReceivedVec ρ_d η H H_hat s w_dq q r =
      desiredSignalTerm ρ_d ds_q s q r +
      beamformingUncertaintyTerm ρ_d η H H_hat ds_q s q r +
      isiTerm ρ_d η H H_hat s q r +
      iuiTerm ρ_d η H H_hat s q r + w_dq r := by
  rw [downlinkReceivedVec_eq_desired_add_interUser]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, desiredSignalTerm_def, beamformingUncertaintyTerm_def, buGain_def,
    effectiveBeamformingGain_def, isiTerm_def, isiNormalized_def, iuiTerm_def, iuiNormalized_def]
  have hdes : (∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) *
        ∑ r' : Fin (N * M), ((H p q) * (H_hat p q)ᴴ) r r' * s q r') =
      (∑ p : Fin M_a, (Real.sqrt (η p q) : ℂ) * ((H p q) * (H_hat p q)ᴴ) r r) * s q r +
        ∑ p : Fin M_a, ∑ r' ∈ Finset.univ.erase r,
          (Real.sqrt (η p q) : ℂ) * ((H p q) * (H_hat p q)ᴴ) r r' * s q r' := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun r' ↦ ((H p q) * (H_hat p q)ᴴ) r r' * s q r') (Finset.mem_univ r),
      mul_add, Finset.mul_sum]
    ring_nf
  have hiui : (∑ p : Fin M_a, ∑ q' ∈ Finset.univ.erase q, (Real.sqrt (η p q') : ℂ) *
        ∑ r' : Fin (N * M), ((H p q) * (H_hat p q')ᴴ) r r' * s q' r') =
      ∑ p : Fin M_a, ∑ q' ∈ Finset.univ.erase q, ∑ r' : Fin (N * M),
        (Real.sqrt (η p q') : ℂ) * ((H p q) * (H_hat p q')ᴴ) r r' * s q' r' := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ ↦ by ring
  rw [hdes, hiui]
  ring

end Papers.arxiv_2203_07588
