module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Papers.arxiv_2209_12784.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Canonical Complex Gaussian Fading Space and Second Moments (Section II, Eqs. (1)–(4))

This module constructs the canonical probability space for independent circularly symmetric
standard complex Gaussian variates `(h₀, w₁, ..., w_K) ~ CN(0, 1)` (`stdComplexGaussianMeasure`)
and proves the proper complex Gaussian law and unconditional second moment `E[‖h_k‖^2] = σ_k^2`
of the time-correlated Rayleigh fading channel vector in Section II of `arXiv:2209.12784v1`.

## Main declarations

* `Papers.«arxiv-2209.12784».canonicalFadingMeasure`: canonical probability measure on
  `ℂ × (Fin K → ℂ)` for `(h₀, w₁, ..., w_K) ~ i.i.d. CN(0, 1)`.
* `Papers.«arxiv-2209.12784».iIndepFun_canonicalFadingMeasure`: joint independence of
  `(h₀, w₁, ..., w_K)` on the canonical space.
* `Papers.«arxiv-2209.12784».hasLaw_prodMk_of_iIndepFun`: transport of any `iIndepFun` family of
  `CN(0, 1)` variates `(h₀, w)` on a probability space `P` to `canonicalFadingMeasure K`.
* `Papers.«arxiv-2209.12784».fadingCoeffMatrix`, `Papers.«arxiv-2209.12784».fadingCovMatrix`,
  `Papers.«arxiv-2209.12784».hasLaw_fadingChannelCoeff`: affine proper complex Gaussian
  representation `CN(0, L * Lᴴ)` of `(h₁, ..., h_K)`.
* `Papers.«arxiv-2209.12784».integral_norm_sq_fadingChannelCoeff_of_hasLaw`: unconditional
  verification of `E[‖h_k‖^2] = σ_k^2` (Section II, Eq. (2), line 59) for `0 ≤ ρ ≤ 1`, `δ > 0`.
* `Papers.«arxiv-2209.12784».integral_norm_sq_signal_div_noise`: connection between the received
  signal model (Eq. (1)) with unit-power symbol `E[‖x‖^2] = 1` and `CN(0, 1)` noise and the
  received SNR `γ_k = P_k ‖h_k‖^2` (Eq. (4)).

## Source correspondence

* Section II, Eqs. (1)–(2), (4) (`\label{eqn:rec_sig_des}`, `\label{eqn:mod_mul_ray_exp_corr}`,
  `\label{eqn:SNR_k}`) ↔ `Papers.«arxiv-2209.12784».canonicalFadingMeasure`,
  `Papers.«arxiv-2209.12784».hasLaw_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».integral_norm_sq_fadingChannelCoeff_of_hasLaw`,
  `Papers.«arxiv-2209.12784».integral_norm_sq_signal_div_noise`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-! ### 1. Canonical Probability Space and Joint Independence of `(h₀, w)` -/

/-- Canonical joint probability measure on `(h₀, w) : ℂ × (Fin K → ℂ)` for `K + 1` i.i.d.
standard circularly symmetric complex Gaussian variates `h₀, w₁, ..., w_K ~ CN(0, 1)`. -/
def canonicalFadingMeasure (K : ℕ) : Measure (ℂ × (Fin K → ℂ)) :=
  stdComplexGaussianMeasure.prod (Measure.pi fun _ ↦ stdComplexGaussianMeasure)

/-- Definitional expansion of `canonicalFadingMeasure`. -/
theorem canonicalFadingMeasure_def (K : ℕ) :
    canonicalFadingMeasure K =
      stdComplexGaussianMeasure.prod (Measure.pi fun _ ↦ stdComplexGaussianMeasure) :=
  (rfl)

instance isProbabilityMeasure_canonicalFadingMeasure (K : ℕ) :
    IsProbabilityMeasure (canonicalFadingMeasure K) := by
  rw [canonicalFadingMeasure_def]
  infer_instance

/-- On the canonical fading space, the reference variable `Prod.fst` has standard complex Gaussian
law `CN(0, 1)`. -/
theorem hasLaw_fst_canonicalFadingMeasure (K : ℕ) :
    HasLaw (Prod.fst : ℂ × (Fin K → ℂ) → ℂ) stdComplexGaussianMeasure
      (canonicalFadingMeasure K) where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    rw [canonicalFadingMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- On the canonical fading space, the innovation vector `Prod.snd` has `K`-fold product law of
`CN(0, 1)`. -/
theorem hasLaw_snd_canonicalFadingMeasure (K : ℕ) :
    HasLaw (Prod.snd : ℂ × (Fin K → ℂ) → (Fin K → ℂ))
      (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure) (canonicalFadingMeasure K) where
  aemeasurable := measurable_snd.aemeasurable
  map_eq := by
    rw [canonicalFadingMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- On the canonical fading space, each innovation coordinate `ω ↦ ω.2 k` has law `CN(0, 1)`. -/
theorem hasLaw_eval_snd_canonicalFadingMeasure (K : ℕ) (k : Fin K) :
    HasLaw (fun ω : ℂ × (Fin K → ℂ) ↦ ω.2 k) stdComplexGaussianMeasure
      (canonicalFadingMeasure K) := by
  have heval : HasLaw (Function.eval k : (Fin K → ℂ) → ℂ) stdComplexGaussianMeasure
      (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure) :=
    (measurePreserving_eval (fun _ : Fin K ↦ stdComplexGaussianMeasure) k).hasLaw
  exact heval.comp (hasLaw_snd_canonicalFadingMeasure K)

/-- On the canonical fading space, `(h₀, w₁, ..., w_K)` indexed by `Option (Fin K)` has the
product law `(Measure.pi fun _ ↦ stdComplexGaussianMeasure)`. -/
theorem hasLaw_optionElim_canonicalFadingMeasure (K : ℕ) :
    HasLaw (fun (ω : ℂ × (Fin K → ℂ)) (i : Option (Fin K)) ↦ i.elim ω.1 ω.2)
      (Measure.pi fun _ : Option (Fin K) ↦ stdComplexGaussianMeasure)
      (canonicalFadingMeasure K) where
  aemeasurable := by
    refine Measurable.aemeasurable ?_
    refine Measurable.of_eval fun i ↦ ?_
    cases i with
    | none => exact measurable_fst
    | some k => exact (measurable_pi_apply k).comp measurable_snd
  map_eq := by
    let e : (Fin K → ℂ) × ℂ ≃ᵐ (Option (Fin K) → ℂ) :=
      (MeasurableEquiv.piOptionEquivProd fun _ : Option (Fin K) ↦ ℂ).symm
    have hfun : (fun (ω : ℂ × (Fin K → ℂ)) (i : Option (Fin K)) ↦ i.elim ω.1 ω.2) =
        e ∘ Prod.swap := by
      ext ω i
      cases i <;> rfl
    have hswap : (canonicalFadingMeasure K).map Prod.swap =
        (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure).prod
          stdComplexGaussianMeasure := by
      rw [canonicalFadingMeasure_def, Measure.prod_swap]
    rw [hfun, ← Measure.map_map e.measurable measurable_swap, hswap]
    exact Measure.pi_map_piOptionEquivProd fun _ : Option (Fin K) ↦ stdComplexGaussianMeasure

/-- The coordinates `(h₀, w₁, ..., w_K)` on the canonical space are jointly independent. -/
theorem iIndepFun_canonicalFadingMeasure (K : ℕ) :
    iIndepFun (fun (i : Option (Fin K)) (ω : ℂ × (Fin K → ℂ)) ↦ i.elim ω.1 ω.2)
      (canonicalFadingMeasure K) := by
  refine (iIndepFun_iff_hasLaw_pi_pi (fun i ↦ ?_)).mpr
    (hasLaw_optionElim_canonicalFadingMeasure K)
  cases i with
  | none => exact hasLaw_fst_canonicalFadingMeasure K
  | some k => exact hasLaw_eval_snd_canonicalFadingMeasure K k

/-- Any jointly independent `CN(0, 1)` family `(h₀, w₁, ..., w_K)` induces the product law
`Measure.pi fun _ : Option (Fin K) ↦ stdComplexGaussianMeasure`. -/
theorem hasLaw_optionElim_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P) :
    HasLaw (fun ω (i : Option (Fin K)) ↦ i.elim (h₀ ω) (w ω))
      (Measure.pi fun _ : Option (Fin K) ↦ stdComplexGaussianMeasure) P := by
  refine hind.hasLaw_pi fun i ↦ ?_
  cases i with
  | none => exact hh₀
  | some k => exact hw k

/-- Any jointly independent `CN(0, 1)` family `(h₀, w₁, ..., w_K)` has joint law
`canonicalFadingMeasure K` for the pair `(h₀, w)`. -/
theorem hasLaw_prodMk_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P) :
    HasLaw (fun ω ↦ (h₀ ω, w ω)) (canonicalFadingMeasure K) P := by
  let e : (Option (Fin K) → ℂ) ≃ᵐ ℂ × (Fin K → ℂ) :=
    (MeasurableEquiv.piOptionEquivProd fun _ : Option (Fin K) ↦ ℂ).trans
      (MeasurableEquiv.prodComm (α := Fin K → ℂ) (β := ℂ))
  have hZ := hasLaw_optionElim_of_iIndepFun hh₀ hw hind
  have hcomp :
      (fun ω ↦ (h₀ ω, w ω)) = e ∘ (fun ω (i : Option (Fin K)) ↦ i.elim (h₀ ω) (w ω)) := by
    ext ω <;> rfl
  have hmap : (Measure.pi fun _ : Option (Fin K) ↦ stdComplexGaussianMeasure).map e =
      canonicalFadingMeasure K := by
    have hinv : (canonicalFadingMeasure K).map
        (fun (p : ℂ × (Fin K → ℂ)) (i : Option (Fin K)) ↦ i.elim p.1 p.2) =
        Measure.pi fun _ : Option (Fin K) ↦ stdComplexGaussianMeasure :=
      (hasLaw_optionElim_canonicalFadingMeasure K).map_eq
    have hcomp_id :
        (e ∘ fun (p : ℂ × (Fin K → ℂ)) (i : Option (Fin K)) ↦ i.elim p.1 p.2) = id := by
      ext p <;> rfl
    rw [← hinv, Measure.map_map e.measurable, hcomp_id, Measure.map_id]
    refine Measurable.of_eval fun i ↦ ?_
    cases i with
    | none => exact measurable_fst
    | some k => exact (measurable_pi_apply k).comp measurable_snd
  rw [hcomp]
  exact (HasLaw.mk e.measurable.aemeasurable hmap).comp hZ

/-! ### 2. Proper Complex Gaussian Law and Unconditional `E[‖h_k‖^2] = σ_k^2` (Eq. (2)) -/

/-- Linear transformation matrix mapping `(h₀, w₁, ..., w_K)` to the correlated channel vector
`(h₁, ..., h_K)` of Eq. (2). -/
def fadingCoeffMatrix (ρ δ : ℝ) (σ : Fin K → ℝ) : Matrix (Fin K) (Option (Fin K)) ℂ :=
  Matrix.of fun k i ↦ match i with
    | none => ((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ)
    | some j => if j = k then
        ((Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k : ℝ) : ℂ) else 0

/-- Definitional expansion of `fadingCoeffMatrix`. -/
theorem fadingCoeffMatrix_def (ρ δ : ℝ) (σ : Fin K → ℝ) :
    fadingCoeffMatrix ρ δ σ = Matrix.of fun k i ↦ match i with
      | none => ((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ)
      | some j => if j = k then
          ((Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k : ℝ) : ℂ) else 0 :=
  (rfl)

/-- Covariance matrix `L * Lᴴ` of the correlated channel vector `(h₁, ..., h_K)`. -/
def fadingCovMatrix (ρ δ : ℝ) (σ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  fadingCoeffMatrix ρ δ σ * (fadingCoeffMatrix ρ δ σ)ᴴ

/-- Definitional expansion of `fadingCovMatrix`. -/
theorem fadingCovMatrix_def (ρ δ : ℝ) (σ : Fin K → ℝ) :
    fadingCovMatrix ρ δ σ = fadingCoeffMatrix ρ δ σ * (fadingCoeffMatrix ρ δ σ)ᴴ :=
  (rfl)

/-- Matrix action of `fadingCoeffMatrix ρ δ σ` on `(h₀, w)` equals `fadingChannelCoeff`. -/
theorem fadingCoeffMatrix_mulVec_optionElim (ρ δ : ℝ) (σ : Fin K → ℝ) (h₀ : ℂ)
    (w : Fin K → ℂ) :
    fadingCoeffMatrix ρ δ σ *ᵥ (fun i : Option (Fin K) ↦ i.elim h₀ w) =
      fadingChannelCoeff ρ δ σ h₀ w := by
  ext k
  rw [Matrix.mulVec, fadingChannelCoeff_def, fadingCoeffMatrix_def]
  simp only [dotProduct, Matrix.of_apply]
  rw [Fintype.sum_option]
  simp [Finset.sum_ite_eq']

/-- The channel covariance matrix `fadingCovMatrix ρ δ σ` is positive semidefinite. -/
theorem fadingCovMatrix_posSemidef (ρ δ : ℝ) (σ : Fin K → ℝ) :
    (fadingCovMatrix ρ δ σ).PosSemidef := by
  rw [fadingCovMatrix_def]
  simpa using (Matrix.PosSemidef.one (R := ℂ) (n := Option (Fin K))).mul_mul_conjTranspose_same
    (fadingCoeffMatrix ρ δ σ)

/-- Diagonal entries of the channel covariance matrix equal `σ_k^2` for all `0 ≤ ρ ≤ 1` and
`δ > 0` (including the fully correlated boundary `ρ = 1`). -/
theorem fadingCovMatrix_diag {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (k : Fin K) :
    fadingCovMatrix ρ δ σ k k = (((σ k) ^ 2 : ℝ) : ℂ) := by
  have hexp : 0 ≤ 2 * roundDelayExp δ k := by
    have := roundDelayExp_pos hδ k
    positivity
  have hle1 : ρ ^ (2 * roundDelayExp δ k) ≤ 1 := Real.rpow_le_one hρ0 hρ1 hexp
  have h1 : 0 ≤ 1 - ρ ^ (2 * roundDelayExp δ k) := sub_nonneg.mpr hle1
  have hrpow_sq : ρ ^ roundDelayExp δ k * ρ ^ roundDelayExp δ k = ρ ^ (2 * roundDelayExp δ k) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hρ0]
    push_cast
    ring_nf
  have hsqrt_sq :
      Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) *
        Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) =
        1 - ρ ^ (2 * roundDelayExp δ k) :=
    Real.mul_self_sqrt h1
  rw [fadingCovMatrix_def, Matrix.mul_apply, fadingCoeffMatrix_def]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Fintype.sum_option]
  simp only [Complex.star_def, Complex.conj_ofReal, apply_ite (starRingEnd ℂ),
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_cast
  calc
    ρ ^ roundDelayExp δ k * σ k * (ρ ^ roundDelayExp δ k * σ k) +
        Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k *
          (Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k)
      = (σ k) ^ 2 * (ρ ^ roundDelayExp δ k * ρ ^ roundDelayExp δ k +
          Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) *
            Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k))) := by ring
    _ = (σ k) ^ 2 := by rw [hrpow_sq, hsqrt_sq]; ring

/-- The time-correlated channel vector `k ↦ fadingChannelCoeff ρ δ σ (h₀ ω) (w ω) k` has proper
complex Gaussian law `properComplexGaussianMeasure 0 (fadingCovMatrix ρ δ σ)`. -/
theorem hasLaw_fadingChannelCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ δ : ℝ) (σ : Fin K → ℝ) {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P) :
    HasLaw (fun ω ↦ fadingChannelCoeff ρ δ σ (h₀ ω) (w ω))
      (properComplexGaussianMeasure 0 (fadingCovMatrix ρ δ σ)) P := by
  have hZ : HasLaw (fun ω (i : Option (Fin K)) ↦ i.elim (h₀ ω) (w ω))
      (properComplexGaussianMeasure (0 : Option (Fin K) → ℂ) (1 : Matrix _ _ ℂ)) P := by
    rw [properComplexGaussianMeasure_zero_one_eq_pi]
    exact hasLaw_optionElim_of_iIndepFun hh₀ hw hind
  have haff := hZ.affine_properComplexGaussianMeasure Matrix.PosSemidef.one
    (fadingCoeffMatrix ρ δ σ) 0
  have hfun : (fun ω ↦ fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) =
      fun ω ↦ fadingCoeffMatrix ρ δ σ *ᵥ (fun i ↦ i.elim (h₀ ω) (w ω)) + 0 := by
    ext ω k
    rw [Pi.add_apply, Pi.zero_apply, add_zero, fadingCoeffMatrix_mulVec_optionElim]
  have hcov : fadingCoeffMatrix ρ δ σ * (1 : Matrix (Option (Fin K)) (Option (Fin K)) ℂ) *
      (fadingCoeffMatrix ρ δ σ)ᴴ = fadingCovMatrix ρ δ σ := by
    rw [Matrix.mul_one, fadingCovMatrix_def]
  have hm : fadingCoeffMatrix ρ δ σ *ᵥ (0 : Option (Fin K) → ℂ) + 0 = 0 := by
    simp [Matrix.mulVec_zero]
  rw [hcov, hm] at haff
  rw [hfun]
  exact haff

/-- Integrability of `‖h_k‖^2` from joint independence of `CN(0, 1)` variates. -/
theorem integrable_norm_sq_fadingChannelCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ δ : ℝ) (σ : Fin K → ℝ) {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P)
    (k : Fin K) :
    Integrable (fun ω ↦ ‖fadingChannelCoeff ρ δ σ (h₀ ω) (w ω) k‖ ^ 2) P := by
  have hlaw := hasLaw_fadingChannelCoeff ρ δ σ hh₀ hw hind
  have hint := integrable_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin K → ℂ) (fadingCovMatrix ρ δ σ) k
  simp only [Pi.zero_apply, sub_zero] at hint
  exact hlaw.integrable_fun_comp hint

/-- Unconditional verification of `E[‖h_k‖^2] = σ_k^2` (Section II, Eq. (2), line 59) derived
purely from `(h₀, w₁, ..., w_K) ~ i.i.d. CN(0, 1)` without external moment assumptions. -/
theorem integral_norm_sq_fadingChannelCoeff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P)
    (k : Fin K) :
    ∫ ω, ‖fadingChannelCoeff ρ δ σ (h₀ ω) (w ω) k‖ ^ 2 ∂P = (σ k) ^ 2 := by
  have hlaw := hasLaw_fadingChannelCoeff ρ δ σ hh₀ hw hind
  have hint := integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin K → ℂ) (fadingCovMatrix_posSemidef ρ δ σ) k
  simp only [Pi.zero_apply, sub_zero, fadingCovMatrix_diag hρ0 hρ1 hδ σ k,
    Complex.ofReal_re] at hint
  rw [← hint]
  exact hlaw.integral_comp (f := fun z : Fin K → ℂ ↦ ‖z k‖ ^ 2)
    (by fun_prop : Continuous fun z : Fin K → ℂ ↦ ‖z k‖ ^ 2).aestronglyMeasurable

/-- Connection between Eq. (1) received signal model and Eq. (4) received SNR: for deterministic
`h`, unit-mean-power symbol `E[‖x‖^2] = 1`, and `n_k ~ CN(0, 1)` noise (`E[‖n_k‖^2] = 1`), the
signal-to-noise power ratio in round `k` equals `receivedSnr P h k = P_k ‖h_k‖^2`. -/
theorem integral_norm_sq_signal_div_noise {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {P : Fin K → ℝ} (hP : ∀ k, 0 ≤ P k) (h : Fin K → ℂ)
    {x : Ω → ℂ} {n : Ω → Fin K → ℂ}
    (hx : ∫ ω, ‖x ω‖ ^ 2 ∂P_meas = 1)
    (hn : ∀ k, HasLaw (fun ω ↦ n ω k) stdComplexGaussianMeasure P_meas) (k : Fin K) :
    (∫ ω, ‖(Real.sqrt (P k) : ℂ) * h k * x ω‖ ^ 2 ∂P_meas) /
      (∫ ω, ‖n ω k‖ ^ 2 ∂P_meas) = receivedSnr P h k := by
  have hden : ∫ ω, ‖n ω k‖ ^ 2 ∂P_meas = 1 := by
    have hcomp := (hn k).integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable
    simpa [integral_norm_sq_stdComplexGaussianMeasure] using hcomp
  have hnum : (fun ω ↦ ‖(Real.sqrt (P k) : ℂ) * h k * x ω‖ ^ 2) =
      fun ω ↦ receivedSnr P h k * ‖x ω‖ ^ 2 := by
    ext ω
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (hP k), receivedSnr_def]
  rw [hden, div_one, hnum, integral_const_mul, hx, mul_one]

end Papers.arxiv_2209_12784

end
