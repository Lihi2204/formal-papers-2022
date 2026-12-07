module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). AI Lean 4 translation/formalization; no
   author endorsement implied. See README.md. -/
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic
public import Papers.arxiv_2205_07061.MonteCarlo
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.PiWithDensity
/-!
# Middleton Channels & Separations (`arXiv:2205.07061v2`)

Scalar and vector Middleton Class A / Bernoulli–Gaussian impulsive-noise channel models, vector
BPSK transmission, genie-aided decoding, and strict decoding-error separation theorems.

## Main declarations

- `bernoulliGaussianSample`, `middletonChannelPDFReal`, `vectorMiddletonChannelPDFReal`:
  scalar and vector Bernoulli–Gaussian / Middleton impulsive-noise channel densities and measures.
- `vectorBpskMiddletonOutputMeasure`, `vectorBpskMiddletonPosterior`: vector BPSK Middleton
  output measure and posterior probability distribution.
- `vectorBpskMaxLMiddletonDecoder`, `vectorBpskNaiveAwgnDecoder`, `vectorBpskGenieDecoder`:
  maximum-likelihood, naive AWGN, and genie-aided impulsive-state MAP decoders.
- `vectorBpskMiddleton_maxL_errorProb_lt_of_witness`,
  `vectorBpskMiddleton_genie_errorProb_lt_of_witness`: strict error-probability separation
  theorems comparing MaxL vs. naive AWGN and genie-aided vs. blind decoders.

## Source correspondence

- Section V (, `MIND.tex:430-436`): Middleton impulsive noise channel model
  and coded-communication benchmarks.

## Formalization notes

- None.
-/
@[expose] public section
namespace Papers.arxiv_2205_07061
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology
local notation "oR" => ENNReal.ofReal
local notation "mll" => mul_le_mul_of_nonneg_left
local notation "fS" => Finset.measurable_sum
local notation "mP" => measurable_from_prod_countable_right
local notation "lM" => isLogMAPDecoder_iff
local notation "gP" => gaussianPDFReal
local notation "wD" => volume.withDensity
local notation "Fu" => Finset.univ
/-- BG sample `(1 - ε) * n₁ + ε * n₂`. -/ def bernoulliGaussianSample (ε n₁ n₂ : ℝ) : ℝ :=
  (1 - ε) * n₁ + ε * n₂
/-- BG sample unfolding. -/ @[simp, grind =] theorem bernoulliGaussianSample_apply (ε n₁ n₂ : ℝ) :
  bernoulliGaussianSample ε n₁ n₂ = (1 - ε) * n₁ + ε * n₂ := rfl
/-- BG sample at `ε = 0`. -/ theorem bernoulliGaussianSample_zero (n₁ n₂ : ℝ) :
  bernoulliGaussianSample 0 n₁ n₂ = n₁ := by simp
/-- BG sample at `ε = 1`. -/ theorem bernoulliGaussianSample_one (n₁ n₂ : ℝ) :
  bernoulliGaussianSample 1 n₁ n₂ = n₂ := by simp
/-- Middleton noise PDF `(1 - P) * N(0, v) + P * N(0, B * v)`. -/ noncomputable def
  middletonNoisePDFReal (P : ℝ) (v B : ℝ≥0) (n : ℝ) : ℝ := (1 - P) * gP 0 v n + P * gP 0 (B * v) n
/-- Middleton noise PDF formula. -/ @[simp, grind =] theorem middletonNoisePDFReal_apply (P : ℝ) (v
  B : ℝ≥0) (n : ℝ) : middletonNoisePDFReal P v B n = (1 - P) * gP 0 v n + P * gP 0 (B * v) n := rfl
/-- Middleton noise PDF at `P = 0`. -/ theorem middletonNoisePDFReal_zero_prob (v B : ℝ≥0) (n : ℝ) :
  middletonNoisePDFReal 0 v B n = gaussianPDFReal 0 v n := by simp
/-- Middleton noise PDF at `B = 1`. -/ theorem middletonNoisePDFReal_unit_scale (P : ℝ) (v : ℝ≥0)
  (n : ℝ) : middletonNoisePDFReal P v 1 n = gaussianPDFReal 0 v n := by simp; ring
/-- Positivity of `middletonNoisePDFReal`. -/ theorem middletonNoisePDFReal_pos {P : ℝ} (hP : P ∈
  Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) (n : ℝ) : 0 < middletonNoisePDFReal P v B n := by
  rcases eq_or_lt_of_le hP.1 with rfl | hp <;> [simpa using gaussianPDFReal_pos 0 v n hv; exact
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hP.2) (gaussianPDFReal_pos 0 v n hv).le)
    (mul_pos hp (gaussianPDFReal_pos 0 _ n (mul_ne_zero hB hv)))]
/-- Measurability of `middletonNoisePDFReal`. -/ theorem measurable_middletonNoisePDFReal (P : ℝ)
  (v B : ℝ≥0) : Measurable (middletonNoisePDFReal P v B) := by
  unfold middletonNoisePDFReal; fun_prop
/-- Normalization of `middletonNoisePDFReal`. -/ theorem integral_middletonNoisePDFReal_eq_one (P
  : ℝ) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) : ∫ n : ℝ, middletonNoisePDFReal P v B n = 1 := by
  simp_rw [middletonNoisePDFReal_apply]; rw [integral_add ((integrable_gaussianPDFReal 0
    v).const_mul _) ((integrable_gaussianPDFReal 0 _).const_mul _), integral_const_mul,
    integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, integral_gaussianPDFReal_eq_one 0
    (mul_ne_zero hB hv)]; ring
/-- Scalar Middleton channel PDF `p(y | x)`. -/ noncomputable def middletonChannelPDFReal (P : ℝ)
  (v B : ℝ≥0) (x y : ℝ) : ℝ := middletonNoisePDFReal P v B (y - x)
local notation "mcP" => middletonChannelPDFReal
/-- Channel PDF formula. -/ @[simp, grind =] theorem middletonChannelPDFReal_apply (P : ℝ) (v B :
  ℝ≥0) (x y : ℝ) : middletonChannelPDFReal P v B x y = middletonNoisePDFReal P v B (y - x) := rfl
/-- Channel PDF 2-Gaussian mixture form. -/ theorem middletonChannelPDFReal_eq_mixture (P : ℝ) (v B
  : ℝ≥0) (x y : ℝ) : middletonChannelPDFReal P v B x y = (1 - P) * gaussianPDFReal x v y + P *
  gaussianPDFReal x (B * v) y := by simp [gaussianPDFReal_sub]
/-- Positivity of `middletonChannelPDFReal`. -/ theorem middletonChannelPDFReal_pos {P : ℝ} (hP : P
  ∈ Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) (x y : ℝ) : 0 < middletonChannelPDFReal P v B x
  y := middletonNoisePDFReal_pos hP hv hB (y - x)
/-- Measurability of `middletonChannelPDFReal P v B x`. -/ theorem
  measurable_middletonChannelPDFReal (P : ℝ) (v B : ℝ≥0) (x : ℝ) : Measurable
  (middletonChannelPDFReal P v B x) := (measurable_middletonNoisePDFReal P v B).comp
  (measurable_id.sub_const x)
/-- Simplex weights `(1 - P, P)` on `Bool` for the Middleton mixture. -/ noncomputable def
  middletonMixtureWeights (P : ℝ) (hP : P ∈ Icc (0 : ℝ) 1) : Convexity.StdSimplex ℝ≥0 Bool :=
  ⟨Finsupp.equivFunOnFinite.symm fun b ↦ if b then ⟨P, hP.1⟩ else ⟨1 - P, sub_nonneg.mpr hP.2⟩,
  fun _ ↦ bot_le, (by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; exact Subtype.ext (add_sub_cancel P 1))⟩
/-- Weight `1 - P` assigned to `false` in `middletonMixtureWeights`. -/ @[simp] theorem
  middletonMixtureWeights_weights_false (P : ℝ) (hP : P ∈ Icc (0 : ℝ) 1) :
  (middletonMixtureWeights P hP).weights false = ⟨1 - P, sub_nonneg.mpr hP.2⟩ := rfl
/-- Weight `P` assigned to `true` in `middletonMixtureWeights`. -/ @[simp] theorem
  middletonMixtureWeights_weights_true (P : ℝ) (hP : P ∈ Icc (0 : ℝ) 1) :
  (middletonMixtureWeights P hP).weights true = ⟨P, hP.1⟩ := rfl
/-- Identification of `middletonNoisePDFReal` with `gaussianMixturePDFReal`. -/ theorem
  middletonNoisePDFReal_eq_gaussianMixturePDFReal {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) (v B : ℝ≥0) (n :
  ℝ) : middletonNoisePDFReal P v B n = gaussianMixturePDFReal (middletonMixtureWeights P hP) (fun _
  ↦ 0) (fun b ↦ if b then B * v else v) n := by
  rw [gaussianMixturePDFReal_def, Fintype.sum_bool]; simp only [middletonNoisePDFReal_apply,
    middletonMixtureWeights_weights_true, middletonMixtureWeights_weights_false, ↓reduceIte,
    Bool.false_eq_true]; change _ = P * gP 0 (B * v) n + (1 - P) * gP 0 v n; ring
/-- Scalar Middleton channel transition probability measure at input `x`. -/ noncomputable def
  middletonChannelMeasure (P : ℝ) (v B : ℝ≥0) (x : ℝ) : Measure ℝ := volume.withDensity (fun y ↦
  ENNReal.ofReal (middletonChannelPDFReal P v B x y))
/-- Scalar Middleton noise measure. -/ noncomputable def middletonNoiseMeasure (P : ℝ) (v B : ℝ≥0)
  : Measure ℝ := volume.withDensity (fun n ↦ ENNReal.ofReal (middletonNoisePDFReal P v B n))
section
variable {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0)
include hP hv hB
/-- `middletonChannelMeasure` as a `gaussianMixtureMeasure`. -/ theorem
  middletonChannelMeasure_eq_gaussianMixtureMeasure (x : ℝ) : middletonChannelMeasure P v B x =
  gaussianMixtureMeasure (middletonMixtureWeights P hP) (fun _ ↦ x) (fun b ↦ if b then B * v else v)
  := by
  rw [gaussianMixtureMeasure_eq_withDensity fun b _ ↦ by cases b <;> simp [hv, mul_ne_zero hB hv],
    middletonChannelMeasure]; congr 1; ext y; rw [gaussianMixturePDF_eq_ofReal,
    gaussianMixturePDFReal_def, Fintype.sum_bool]; simp only [middletonChannelPDFReal_eq_mixture,
    middletonMixtureWeights_weights_true, middletonMixtureWeights_weights_false, ↓reduceIte,
    Bool.false_eq_true]; congr 1; change _ = P * gP x (B * v) y + (1 - P) * gP x v y; ring
/-- `middletonChannelMeasure` is a prob. -/ theorem isProbabilityMeasure_middletonChannelMeasure
  (x : ℝ) : IsProbabilityMeasure (middletonChannelMeasure P v B x) :=
  middletonChannelMeasure_eq_gaussianMixtureMeasure hP hv hB x ▸ inferInstance
/-- `middletonNoiseMeasure` as a `gaussianMixtureMeasure`. -/ theorem
  middletonNoiseMeasure_eq_gaussianMixtureMeasure : middletonNoiseMeasure P v B =
  gaussianMixtureMeasure (middletonMixtureWeights P hP) (fun _ ↦ 0) (fun b ↦ if b then B * v else v)
  := by simpa [middletonNoiseMeasure, middletonChannelMeasure] using
    middletonChannelMeasure_eq_gaussianMixtureMeasure hP hv hB 0
/-- `middletonNoiseMeasure` is a prob. law. -/ theorem isProbabilityMeasure_middletonNoiseMeasure :
  IsProbabilityMeasure (middletonNoiseMeasure P v B) :=
  middletonNoiseMeasure_eq_gaussianMixtureMeasure hP hv hB ▸ inferInstance
end
/-- `middletonNoiseMeasure` at `P = 0`. -/ theorem middletonNoiseMeasure_zero_prob {v : ℝ≥0} (hv :
  v ≠ 0) (B : ℝ≥0) : middletonNoiseMeasure 0 v B = gaussianReal 0 v := by
  rw [middletonNoiseMeasure, gaussianReal_of_var_ne_zero 0 hv]; congr 1; ext n; rw
    [middletonNoisePDFReal_zero_prob]; exact (congrFun (gaussianPDF_def 0 v) n).symm
private lemma bg_meas : Measurable (fun z : Bool × ℝ × ℝ ↦ bernoulliGaussianSample (if z.1 then 1
  else 0) z.2.1 z.2.2) := mP fun b ↦ by cases b <;> simp [measurable_fst, measurable_snd]
/-- BG pushforward to `gaussianMixtureMeasure`. -/ theorem
  map_bernoulliGaussianSample_prod_eq_gaussianMixtureMeasure {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) (v B
  : ℝ≥0) : Measure.map (fun z : Bool × ℝ × ℝ ↦ bernoulliGaussianSample (if z.1 then 1 else 0) z.2.1
  z.2.2) ((bernoulliMeasure true false ⟨P, hP⟩).prod ((gaussianReal 0 v).prod (gaussianReal 0 (B *
  v)))) = gaussianMixtureMeasure (middletonMixtureWeights P hP) (fun _ ↦ 0) (fun b ↦ if b then B *
  v else v) := by
  ext s hs; let f : Bool × ℝ × ℝ → ℝ := fun z ↦ bernoulliGaussianSample (if z.1 then 1 else 0) z.2.1
    z.2.2; rw [Measure.map_apply bg_meas hs, Measure.prod_apply (bg_meas hs)]; simp only
    [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _
    Measurable.of_discrete, gaussianMixtureMeasure_def, Fintype.sum_bool, _root_.add_apply]; rw
    [show Prod.mk true ⁻¹' (f ⁻¹' s) = univ ×ˢ s from (by ext ⟨_, _⟩; simp [f]), show Prod.mk false
    ⁻¹' (f ⁻¹' s) = s ×ˢ univ from (by ext ⟨_, _⟩; simp [f])]; simp; rfl
/-- BG pushforward to `middletonNoiseMeasure`. -/ theorem
  map_bernoulliGaussianSample_prod_eq_middletonNoiseMeasure {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) {v B :
  ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) : Measure.map (fun z : Bool × ℝ × ℝ ↦ bernoulliGaussianSample (if
  z.1 then 1 else 0) z.2.1 z.2.2) ((bernoulliMeasure true false ⟨P, hP⟩).prod ((gaussianReal 0
  v).prod (gaussianReal 0 (B * v)))) = middletonNoiseMeasure P v B :=
  (map_bernoulliGaussianSample_prod_eq_gaussianMixtureMeasure hP v B).trans
  (middletonNoiseMeasure_eq_gaussianMixtureMeasure hP hv hB).symm
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) {v B :
  ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) {ε : Ω → Bool} {N₁ N₂ : Ω → ℝ}
include hv hB
/-- Law of a Bernoulli--Gaussian combination. -/ theorem
  hasLaw_bernoulliGaussianSample_middletonNoiseMeasure (hjoint : HasLaw (fun ω ↦ (ε ω, (N₁ ω, N₂
  ω))) ((bernoulliMeasure true false ⟨P, hP⟩).prod ((gaussianReal 0 v).prod (gaussianReal 0 (B *
  v)))) μ) : HasLaw (fun ω ↦ bernoulliGaussianSample (if ε ω then 1 else 0) (N₁ ω) (N₂ ω))
  (middletonNoiseMeasure P v B) μ := HasLaw.comp ⟨bg_meas.aemeasurable,
  map_bernoulliGaussianSample_prod_eq_middletonNoiseMeasure hP hv hB⟩ hjoint
/-- Map law of a Bernoulli--Gaussian combination. -/ theorem
  map_bernoulliGaussianSample_eq_middletonNoiseMeasure (hmeas : AEMeasurable (fun ω ↦ (ε ω, (N₁ ω,
  N₂ ω))) μ) (hmap : μ.map (fun ω ↦ (ε ω, (N₁ ω, N₂ ω))) = (bernoulliMeasure true false ⟨P,
  hP⟩).prod ((gaussianReal 0 v).prod (gaussianReal 0 (B * v)))) : μ.map (fun ω ↦
  bernoulliGaussianSample (if ε ω then 1 else 0) (N₁ ω) (N₂ ω)) = middletonNoiseMeasure P v B :=
  (hasLaw_bernoulliGaussianSample_middletonNoiseMeasure hP hv hB ⟨hmeas, hmap⟩).map_eq
/-- `HasPDF` and PDF of a Bernoulli--Gaussian combination. -/ theorem
  hasPDF_bernoulliGaussianSample_middletonNoisePDF (hjoint : HasLaw (fun ω ↦ (ε ω, (N₁ ω, N₂ ω)))
  ((bernoulliMeasure true false ⟨P, hP⟩).prod ((gaussianReal 0 v).prod (gaussianReal 0 (B * v)))) μ)
  : HasPDF (fun ω ↦ bernoulliGaussianSample (if ε ω then 1 else 0) (N₁ ω) (N₂ ω)) μ volume ∧ pdf
  (fun ω ↦ bernoulliGaussianSample (if ε ω then 1 else 0) (N₁ ω) (N₂ ω)) μ volume =ᵐ[volume] fun n
  ↦ ENNReal.ofReal (middletonNoisePDFReal P v B n) :=
  let hv0 : ∀ b : Bool, 0 < (middletonMixtureWeights P hP).weights b → (if b then B * v else v) ≠ 0
    := fun b _ ↦ by cases b <;> simp [hv, mul_ne_zero hB hv]
  let hl := middletonNoiseMeasure_eq_gaussianMixtureMeasure hP hv hB ▸
    hasLaw_bernoulliGaussianSample_middletonNoiseMeasure hP hv hB hjoint
  ⟨hasPDF_of_hasLaw_gaussianMixtureMeasure hv0 hl,
    (pdf_eq_gaussianMixturePDF_of_hasLaw_gaussianMixtureMeasure hv0 hl).trans (ae_of_all _ fun n
    ↦ by rw [gaussianMixturePDF_eq_ofReal, ← middletonNoisePDFReal_eq_gaussianMixturePDFReal hP])⟩
end
/-- `n`-D i.i.d. Middleton noise. -/ noncomputable def vectorMiddletonNoiseMeasure (n : ℕ) (P : ℝ)
  (v B : ℝ≥0) : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ middletonNoiseMeasure P v B
/-- `vectorMiddletonNoiseMeasure` is a prob. measure. -/ theorem
  isProbabilityMeasure_vectorMiddletonNoiseMeasure (n : ℕ) {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) {v B :
  ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) : IsProbabilityMeasure (vectorMiddletonNoiseMeasure n P v B) := by
  let _ := fun _ : Fin n ↦ isProbabilityMeasure_middletonNoiseMeasure hP hv hB; rw
    [vectorMiddletonNoiseMeasure]; infer_instance
/-- `n`-D product Middleton channel PDF `p(y | x)`. -/ noncomputable def
  vectorMiddletonChannelPDFReal {n : ℕ} (P : ℝ) (v B : ℝ≥0) (x y : Fin n → ℝ) : ℝ := ∏ k : Fin n,
  middletonChannelPDFReal P v B (x k) (y k)
local notation "vP" => vectorMiddletonChannelPDFReal
/-- Vector channel PDF formula. -/ @[simp, grind =] theorem vectorMiddletonChannelPDFReal_apply {n
  : ℕ} (P : ℝ) (v B : ℝ≥0) (x y : Fin n → ℝ) : vectorMiddletonChannelPDFReal P v B x y = ∏ k : Fin
  n, middletonChannelPDFReal P v B (x k) (y k) := rfl
/-- Vector channel PDF positivity. -/ theorem vectorMiddletonChannelPDFReal_pos {n : ℕ} {P : ℝ}
  (hP : P ∈ Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) (x y : Fin n → ℝ) : 0 <
  vectorMiddletonChannelPDFReal P v B x y := Finset.prod_pos fun k _ ↦ middletonChannelPDFReal_pos
  hP hv hB (x k) (y k)
/-- Vector channel PDF measurability. -/ theorem measurable_vectorMiddletonChannelPDFReal {n : ℕ} (P
  : ℝ) (v B : ℝ≥0) (x : Fin n → ℝ) : Measurable (vectorMiddletonChannelPDFReal P v B x) :=
  Finset.measurable_prod Fu fun k _ ↦ (measurable_middletonChannelPDFReal P v B (x k)).comp
  (measurable_pi_apply k)
/-- `n`-D product Middleton channel law at `x`. -/ noncomputable def vectorMiddletonChannelMeasure
  {n : ℕ} (P : ℝ) (v B : ℝ≥0) (x : Fin n → ℝ) : Measure (Fin n → ℝ) := volume.withDensity (fun y ↦
  ENNReal.ofReal (vectorMiddletonChannelPDFReal P v B x y))
/-- Vector channel measure as `Measure.pi`. -/ theorem vectorMiddletonChannelMeasure_eq_pi {n : ℕ}
  {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) (x : Fin n → ℝ) :
  vectorMiddletonChannelMeasure P v B x = Measure.pi fun k : Fin n ↦ middletonChannelMeasure P v B
  (x k) := by
  let _ := fun k : Fin n ↦ isProbabilityMeasure_middletonChannelMeasure hP hv hB (x k); unfold
    middletonChannelMeasure; rw [TauCeti.pi_withDensity _ fun k ↦
    (measurable_middletonChannelPDFReal P v B (x k)).ennreal_ofReal, vectorMiddletonChannelMeasure,
    volume_pi]; congr 1; ext y; rw [vectorMiddletonChannelPDFReal_apply,
    ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (middletonChannelPDFReal_pos hP hv hB (x k) (y k)).le]
/-- Vector channel measure is a prob. measure. -/ theorem
  isProbabilityMeasure_vectorMiddletonChannelMeasure {n : ℕ} {P : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) {v B
  : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) (x : Fin n → ℝ) : IsProbabilityMeasure
  (vectorMiddletonChannelMeasure P v B x) := let _ := fun k : Fin n ↦
  isProbabilityMeasure_middletonChannelMeasure hP hv hB (x k); (vectorMiddletonChannelMeasure_eq_pi
  hP hv hB x).symm ▸ inferInstance
private abbrev Unif {β : Type*} [MeasureSpace β] {M : ℕ} [NeZero M] (k : Fin M → β → ℝ) (f : β → ℝ)
    : Prop :=
  let P_Y := wD fun y ↦ oR (f y); let C m := wD fun y ↦ oR (k m y)
  let u := PMF.uniformFintype (Fin M); let p m y := (M : ℝ)⁻¹ * k m y / f y
  let D := optimalSupervisedDiscriminator f (fun _ : Fin M ↦ (M : ℝ)⁻¹) k
  let μ := Measure.infinitePi fun _ ↦ P_Y; let q := discriminatorPosterior D
  let V := supervisedVectorValue u P_Y C; (∀ y, 0 < f y) ∧ IsProbabilityMeasure P_Y ∧ (∀ G,
    (∀ m y, G m y ∈ Ioo 0 1) → (∀ m, Integrable (fun y ↦ log (G m y)) P_Y) → (∀ m, Integrable
    (fun y ↦ log (1 - G m y)) (C m)) → V G ≤ V D ∧ (V G = V D → ∀ᵐ y ∂volume, G 0 y = D 0 y)) ∧
    (∀ g, List.TFAE [IsSupervisedMINDDecoder D g, IsMinPosteriorInfoDecoder (posteriorInfo p) id g,
    IsMaxLogPosteriorDecoder p id g, IsLogMAPDecoder p id g]) ∧ (∀ᵐ ys ∂μ, Tendsto (fun N ↦
    mcCondEntropyEst q N ys) atTop (𝓝 (conditionalEntropyBits P_Y p))) ∧ (∀ g, (∀ y m, p m y ≤ p
    (g y) y) → ∀ᵐ ys ∂μ, Tendsto (fun N ↦ mcErrorProbEst q N ys) atTop (𝓝
    (posteriorDecodingErrorProb P_Y p g))) ∧ (∀ᵐ ys ∂μ, Tendsto (fun N ↦ mcSourceEntropyEst q N ys)
    atTop (𝓝 (sourceEntropyBits fun _ : Fin M ↦ (M : ℝ)⁻¹))) ∧ ∀ g, Measurable g → Integrable (fun y
    ↦ p (g y) y) P_Y
private lemma unif_ok {β : Type*} [MeasureSpace β] {M : ℕ} [NeZero M] (k : Fin M → β → ℝ) (f : β →
    ℝ) (hkp : ∀ m y, 0 < k m y) (hkm : ∀ m, Measurable (k m)) (hC : ∀ m, IsProbabilityMeasure (wD
    fun y ↦ oR (k m y))) (hf : f = fun y ↦ ∑ m, (M : ℝ)⁻¹ * k m y) : Unif k f := by
  subst hf; let u := PMF.uniformFintype (Fin M); let r m y := (M : ℝ)⁻¹ * k m y; let p m y := r m
    y / ∑ m, r m y; have hinv : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr
    (NeZero.pos M)); have hp y : 0 < ∑ m, r m y := Finset.sum_pos (fun m _ ↦ mul_pos hinv (hkp m
    y)) Finset.univ_nonempty; have hkn m y : 0 ≤ r m y := mul_nonneg hinv.le (hkp m y).le
  have hpdf : (fun y ↦ ∑ m, r m y) = supervisedMarginalDensity u k := funext fun y ↦ by simp [r, u]
  have hmrg : (wD fun y ↦ oR (∑ m, r m y)) = supervisedMarginalMeasure volume u k := by
    rw [supervisedMarginalMeasure_def, ← hpdf]
  have hb m y : p m y * ∑ m, r m y = r m y := div_mul_cancel₀ _ (hp y).ne'; have hmOut := fS Fu fun
    m (_ : m ∈ Fu) ↦ (hkm m).const_mul (M : ℝ)⁻¹; have hm m := ((hkm m).const_mul (M : ℝ)⁻¹).div
    hmOut; have hnn m y := div_nonneg (hkn m y) (hp y).le; have hsum y : ∑ m, p m y = 1 := by
    simp_rw [p, ← Finset.sum_div, div_self (hp y).ne']
  have hprob : IsProbabilityMeasure (wD fun y ↦ oR (∑ m, r m y)) := hmrg ▸
    isProbabilityMeasure_supervisedMarginalMeasure _ hkm (fun m y ↦ (hkp m y).le) hC
  have hI m : (M : ℝ)⁻¹ = ∫ y, p m y ∂(wD fun y ↦ oR (∑ m, r m y)) := by
    have h1 : ∫ y, k m y = 1 := by have := hC m; simpa using (integral_withDensity_ofReal (μ :=
      volume) (hkm m).aemeasurable (ae_of_all _ fun y ↦ (hkp m y).le) fun _ ↦ (1 : ℝ)).symm
    rw [integral_withDensity_ofReal hmOut.aemeasurable (ae_of_all _ fun y ↦ (hp y).le)]; simp only
      [smul_eq_mul, mul_comm (∑ m, r m _), hb, r, integral_const_mul, h1, mul_one]
  refine ⟨hp, hprob, fun G hG h1 h2 ↦ ?_, fun g ↦ isSupervisedMINDDecoder_optimal_tfae _ _ _ _ g hp
    (fun _ _ ↦ mul_pos hinv (hkp _ _)) hb, tendsto_mcCondEntropyEst_optimalDiscriminator_ae _ _ _ _
    _ hp hkn hb (integrable_condEntropyIntegrand _ _ hm hnn hsum), fun g hg ↦
    tendsto_mcErrorProbEst_optimalDiscriminator_ae _ _ _ _ _ g hp hkn hb hg (integrable_supPosterior
    _ _ hm hnn hsum), tendsto_mcSourceEntropyEst_optimalDiscriminator_ae _ _ _ _ _ hI hp hkn hb
    (integrable_condPosterior _ _ hm hnn hsum), fun g hg ↦ integrable_condPosterior_eval _ _ hm hnn
    hsum hg⟩
  dsimp only at h1 ⊢; rw [hmrg] at h1 ⊢; rw [hpdf, show (fun _ : Fin M ↦ (M : ℝ)⁻¹) = fun m ↦
    (u m).toReal from funext fun _ ↦ by simp [u]]; refine
    ⟨supervisedVectorValue_le_optimal_of_marginal _ _ hkm (fun m y ↦ (hkp m y).le) hC
    (fun m y _ ↦ hG m y) h1 h2, fun heq ↦ ?_⟩
  have hae := ((supervisedVectorValue_eq_optimal_iff_of_marginal _ _ hkm (fun m y ↦ (hkp m y).le)
    hC (fun m y _ ↦ hG m y) h1 h2).mp heq) 0; rwa [show {y : β | 0 < supervisedMarginalDensity u
    k y} = univ from eq_univ_of_forall fun y ↦ hpdf ▸ hp y, Measure.restrict_univ] at hae
/-- Antipodal scalar BPSK constellation `![1, -1]`. -/ def bpskCodeword : Fin 2 → ℝ := ![1, -1]
/-- `bpskCodeword 0 = 1`. -/ @[simp, grind =] theorem bpskCodeword_zero : bpskCodeword 0 = 1 := rfl
/-- `bpskCodeword 1 = -1`. -/ @[simp, grind =] theorem bpskCodeword_one : bpskCodeword 1 = -1 := rfl
/-- Output marginal PDF for equiprobable BPSK over the Middleton channel. -/ noncomputable def
  bpskMiddletonOutputPDF (P : ℝ) (v B : ℝ≥0) (y : ℝ) : ℝ := (2 : ℝ)⁻¹ * middletonChannelPDFReal P v
  B 1 y + (2 : ℝ)⁻¹ * middletonChannelPDFReal P v B (-1) y
/-- Pointwise formula for `bpskMiddletonOutputPDF`. -/ @[simp, grind =] theorem
  bpskMiddletonOutputPDF_apply (P : ℝ) (v B : ℝ≥0) (y : ℝ) : bpskMiddletonOutputPDF P v B y = (2 :
  ℝ)⁻¹ * middletonChannelPDFReal P v B 1 y + (2 : ℝ)⁻¹ * middletonChannelPDFReal P v B (-1) y := rfl
/-- Output marginal measure for equiprobable BPSK over the Middleton channel. -/ noncomputable def
  bpskMiddletonOutputMeasure (P : ℝ) (v B : ℝ≥0) : Measure ℝ := volume.withDensity (fun y ↦
  ENNReal.ofReal (bpskMiddletonOutputPDF P v B y))
/-- Exact posterior `P(X = x_i | Y = y)` for BPSK over the Middleton channel. -/ noncomputable def
  bpskMiddletonPosterior (P : ℝ) (v B : ℝ≥0) (i : Fin 2) (y : ℝ) : ℝ := (2 : ℝ)⁻¹ *
  middletonChannelPDFReal P v B (bpskCodeword i) y / bpskMiddletonOutputPDF P v B y
/-- Pointwise formula for `bpskMiddletonPosterior`. -/ @[simp, grind =] theorem
  bpskMiddletonPosterior_apply (P : ℝ) (v B : ℝ≥0) (i : Fin 2) (y : ℝ) : bpskMiddletonPosterior P v
  B i y = (2 : ℝ)⁻¹ * middletonChannelPDFReal P v B (bpskCodeword i) y / bpskMiddletonOutputPDF P v
  B y := rfl
/-- Optimal supervised MIND discriminator for scalar BPSK Middleton. -/ noncomputable def
  bpskMiddletonOptimalDiscriminator (P : ℝ) (v B : ℝ≥0) : Fin 2 → ℝ → ℝ :=
  optimalSupervisedDiscriminator (bpskMiddletonOutputPDF P v B) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) (fun i
  ↦ middletonChannelPDFReal P v B (bpskCodeword i))
/-- Pointwise formula for `bpskMiddletonOptimalDiscriminator`. -/ @[simp, grind =] theorem
  bpskMiddletonOptimalDiscriminator_apply (P : ℝ) (v B : ℝ≥0) (i : Fin 2) (y : ℝ) :
  bpskMiddletonOptimalDiscriminator P v B i y = optimalSupervisedDiscriminator
  (bpskMiddletonOutputPDF P v B) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) (fun j ↦ middletonChannelPDFReal P v B
  (bpskCodeword j)) i y := rfl
/-- Sign-threshold BPSK decoder (`0` if `0 ≤ y`, else `1`). -/ noncomputable def bpskSignDecoder
  (y : ℝ) : Fin 2 := if 0 ≤ y then 0 else 1
/-- Pointwise evaluation of `bpskSignDecoder`. -/ @[simp, grind =] theorem bpskSignDecoder_apply
  (y : ℝ) : bpskSignDecoder y = if 0 ≤ y then 0 else 1 := rfl
section
variable {P : ℝ} (hP : P ∈ Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0)
include hP hv hB
private lemma bpsk_ok : Unif (fun i ↦ mcP P v B (bpskCodeword i)) (bpskMiddletonOutputPDF P v B) :=
  unif_ok _ _ (fun _ y ↦ middletonChannelPDFReal_pos hP hv hB _ y) (fun _ ↦
  measurable_middletonChannelPDFReal P v B _) (fun _ ↦ isProbabilityMeasure_middletonChannelMeasure
  hP hv hB _) (by ext y; simp [Fin.sum_univ_two])
/-- `bpskMiddletonOutputMeasure` is a probability measure. -/ theorem
  isProbabilityMeasure_bpskMiddletonOutputMeasure : IsProbabilityMeasure
  (bpskMiddletonOutputMeasure P v B) := (bpsk_ok hP hv hB).2.1
/-- Optimality of `bpskMiddletonOptimalDiscriminator` for `supervisedVectorValue`. -/ theorem
  bpskMiddleton_supervisedVectorValue_le_optimal {D : Fin 2 → ℝ → ℝ} (hD_Ioo : ∀ (i : Fin 2) (y :
  ℝ), D i y ∈ Ioo (0 : ℝ) 1) (hint1 : ∀ i, Integrable (fun y ↦ log (D i y))
  (bpskMiddletonOutputMeasure P v B)) (hint2 : ∀ i, Integrable (fun y ↦ log (1 - D i y))
  (middletonChannelMeasure P v B (bpskCodeword i))) : supervisedVectorValue (PMF.uniformFintype (Fin
  2)) (bpskMiddletonOutputMeasure P v B) (fun i ↦ middletonChannelMeasure P v B (bpskCodeword i)) D
  ≤ supervisedVectorValue (PMF.uniformFintype (Fin 2)) (bpskMiddletonOutputMeasure P v B) (fun i ↦
  middletonChannelMeasure P v B (bpskCodeword i)) (bpskMiddletonOptimalDiscriminator P v B) :=
  ((bpsk_ok hP hv hB).2.2.1 _ hD_Ioo hint1 hint2).1
/-- TFAE characterization of MIND and log-MAP decoders for scalar BPSK Middleton. -/ theorem
  bpskMiddleton_isSupervisedMINDDecoder_tfae (g : ℝ → Fin 2) : List.TFAE [IsSupervisedMINDDecoder
  (bpskMiddletonOptimalDiscriminator P v B) g, IsMinPosteriorInfoDecoder (posteriorInfo
  (bpskMiddletonPosterior P v B)) id g, IsMaxLogPosteriorDecoder (bpskMiddletonPosterior P v B) id
  g, IsLogMAPDecoder (bpskMiddletonPosterior P v B) id g] := (bpsk_ok hP hv hB).2.2.2.1 g
/-- `bpskSignDecoder` is a log-MAP decoder for scalar BPSK Middleton. -/ theorem
  isLogMAPDecoder_bpskSignDecoder : IsLogMAPDecoder (bpskMiddletonPosterior P v B) id
  bpskSignDecoder := by
  have hc (w : ℝ≥0) {a b y : ℝ} (h : (y - b) ^ 2 ≤ (y - a) ^ 2) : gP a w y ≤ gP b w y := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    exact mll (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)))
      (by positivity)
  rw [lM]; intro y m; simp only [id_eq, bpskMiddletonPosterior_apply, div_le_div_iff_of_pos_right
    ((bpsk_ok hP hv hB).1 y)]; refine mll ?_ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  by_cases hy : 0 ≤ y <;> rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp only
    [bpskSignDecoder, hy, ↓reduceIte, bpskCodeword_zero, bpskCodeword_one,
    middletonChannelPDFReal_eq_mixture, le_rfl] <;> exact add_le_add (mll (hc v (by nlinarith))
    (sub_nonneg.mpr hP.2)) (mll (hc _ (by nlinarith)) hP.1)
/-- `bpskSignDecoder` is a supervised MIND decoder for scalar BPSK Middleton. -/ theorem
  isSupervisedMINDDecoder_bpskSignDecoder : IsSupervisedMINDDecoder
  (bpskMiddletonOptimalDiscriminator P v B) bpskSignDecoder :=
  ((bpskMiddleton_isSupervisedMINDDecoder_tfae hP hv hB bpskSignDecoder).out 1 4).mpr
  (isLogMAPDecoder_bpskSignDecoder hP hv hB)
/-- Almost-sure convergence of `mcCondEntropyEst` for scalar BPSK Middleton. -/ theorem
  bpskMiddleton_tendsto_mcCondEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
  bpskMiddletonOutputMeasure P v B), Tendsto (fun N : ℕ ↦ mcCondEntropyEst (discriminatorPosterior
  (bpskMiddletonOptimalDiscriminator P v B)) N ys) atTop (𝓝 (conditionalEntropyBits
  (bpskMiddletonOutputMeasure P v B) (bpskMiddletonPosterior P v B))) := (bpsk_ok hP hv
  hB).2.2.2.2.1
/-- Almost-sure convergence of `mcErrorProbEst` for scalar BPSK Middleton. -/ theorem
  bpskMiddleton_tendsto_mcErrorProbEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
  bpskMiddletonOutputMeasure P v B), Tendsto (fun N : ℕ ↦ mcErrorProbEst (discriminatorPosterior
  (bpskMiddletonOptimalDiscriminator P v B)) N ys) atTop (𝓝 (posteriorDecodingErrorProb
  (bpskMiddletonOutputMeasure P v B) (bpskMiddletonPosterior P v B) bpskSignDecoder)) := (bpsk_ok hP
  hv hB).2.2.2.2.2.1 _ ((lM _ id bpskSignDecoder).mp (isLogMAPDecoder_bpskSignDecoder hP hv hB))
end
private lemma m15_ok : (1 / 20 : ℝ) ∈ Icc 0 1 ∧ (1 : ℝ≥0) ≠ 0 ∧ (5 : ℝ≥0) ≠ 0 := ⟨⟨by
  norm_num, by norm_num⟩, one_ne_zero, by norm_num⟩
/-- Joint benchmark summary for scalar BPSK Middleton (`P = 1/20, B = 5`). -/ theorem
  bpskMiddleton_benchmark_joint_summary {v : ℝ≥0} (hv : v ≠ 0) : IsProbabilityMeasure
  (middletonNoiseMeasure (1 / 20) v 5) ∧ IsProbabilityMeasure (bpskMiddletonOutputMeasure (1 / 20)
  v 5) ∧ supervisedVectorValue (PMF.uniformFintype (Fin 2)) (bpskMiddletonOutputMeasure (1 / 20) v
  5) (fun i ↦ middletonChannelMeasure (1 / 20) v 5 (bpskCodeword i)) (fun _ _ ↦ (1 / 2 : ℝ)) <
  supervisedVectorValue (PMF.uniformFintype (Fin 2)) (bpskMiddletonOutputMeasure (1 / 20) v 5) (fun
  i ↦ middletonChannelMeasure (1 / 20) v 5 (bpskCodeword i)) (bpskMiddletonOptimalDiscriminator (1 /
  20) v 5) ∧ IsSupervisedMINDDecoder (bpskMiddletonOptimalDiscriminator (1 / 20) v 5)
  bpskSignDecoder ∧ IsLogMAPDecoder (bpskMiddletonPosterior (1 / 20) v 5) id bpskSignDecoder ∧ (∀ᵐ
  ys ∂(Measure.infinitePi fun _ : ℕ ↦ bpskMiddletonOutputMeasure (1 / 20) v 5), Tendsto (fun N : ℕ
  ↦ mcCondEntropyEst (discriminatorPosterior (bpskMiddletonOptimalDiscriminator (1 / 20) v 5)) N
  ys) atTop (𝓝 (conditionalEntropyBits (bpskMiddletonOutputMeasure (1 / 20) v 5)
  (bpskMiddletonPosterior (1 / 20) v 5)))) ∧ (∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
  bpskMiddletonOutputMeasure (1 / 20) v 5), Tendsto (fun N : ℕ ↦ mcErrorProbEst
  (discriminatorPosterior (bpskMiddletonOptimalDiscriminator (1 / 20) v 5)) N ys) atTop (𝓝
  (posteriorDecodingErrorProb (bpskMiddletonOutputMeasure (1 / 20) v 5) (bpskMiddletonPosterior (1 /
  20) v 5) bpskSignDecoder))) := by
  obtain ⟨hP, _, hB⟩ := m15_ok; have hbo := bpsk_ok hP hv hB
  have : IsProbabilityMeasure (wD fun y ↦ oR (bpskMiddletonOutputPDF (1 / 20) v 5 y)) := hbo.2.1
  have (i : Fin 2) : IsFiniteMeasure (wD fun y ↦ oR (mcP (1 / 20) v 5 (bpskCodeword i) y)) :=
    let _ := isProbabilityMeasure_middletonChannelMeasure hP hv hB (bpskCodeword i)
    inferInstanceAs (IsFiniteMeasure (middletonChannelMeasure (1 / 20) v 5 (bpskCodeword i)))
  obtain ⟨hle, hiff⟩ := hbo.2.2.1 (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (by norm_num)) (fun _ ↦
    integrable_const _) (fun _ ↦ integrable_const _)
  refine ⟨isProbabilityMeasure_middletonNoiseMeasure hP hv hB, hbo.2.1, lt_of_le_of_ne hle
    fun heq ↦ ?_, isSupervisedMINDDecoder_bpskSignDecoder hP hv hB,
    isLogMAPDecoder_bpskSignDecoder hP hv hB, bpskMiddleton_tendsto_mcCondEntropyEst_ae hP hv hB,
    bpskMiddleton_tendsto_mcErrorProbEst_ae hP hv hB⟩
  suffices (volume : Measure ℝ) (Ioo 0 1) = 0 from one_ne_zero (by
    rwa [volume_Ioo, sub_zero, ENNReal.ofReal_one] at this)
  refine measure_mono_null (fun y _ ↦ ?_) (ae_iff.mp (hiff heq)); intro hy; simp only
    [optimalSupervisedDiscriminator_apply, bpskMiddletonOutputPDF_apply, bpskCodeword_zero] at hy
  have := middletonChannelPDFReal_pos hP hv hB 1 y; have := middletonChannelPDFReal_pos hP hv hB
    (-1) y; linarith [(div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) (by positivity)).mp hy]
/-- Deterministic argmax on `Fin M` returning the least maximizer of `f`. -/
noncomputable def argMaxFin {M : ℕ} [NeZero M] (f : Fin M → ℝ) : Fin M :=
  (@Finset.filter _ (fun m : Fin M ↦ ∀ j : Fin M, f j ≤ f m) (Classical.decPred _) Finset.univ).min'
    (let ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
     ⟨m, (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ m).mpr
       ⟨Finset.mem_univ m, fun j ↦ hm j (Finset.mem_univ j)⟩⟩)
/-- Maximality property `f j ≤ f (argMaxFin f)`. -/ theorem argMaxFin_le {M : ℕ} [NeZero M] (f :
  Fin M → ℝ) (j : Fin M) : f j ≤ f (argMaxFin f) := ((@Finset.mem_filter _ _ (Classical.decPred _)
  Fu (argMaxFin f)).mp (Finset.min'_mem _ _)).2 j
/-- Uniqueness of `argMaxFin` under a strict maximum at `m`. -/ theorem argMaxFin_eq_of_strict
  {M : ℕ} [NeZero M] {f : Fin M → ℝ} {m : Fin M} (hm : ∀ j : Fin M, j ≠ m → f j < f m) : argMaxFin
  f = m := by by_contra hne; exact (hm _ hne).not_ge (argMaxFin_le f m)
/-- Measurability of `y ↦ argMaxFin (fun m ↦ score m y)`. -/ theorem measurable_argMaxFin {M : ℕ}
  [NeZero M] {β : Type*} [MeasurableSpace β] {score : Fin M → β → ℝ} (hs : ∀ m, Measurable (score
  m)) : Measurable (fun y ↦ argMaxFin (fun m ↦ score m y)) := by
  refine measurable_to_countable' fun m ↦ ?_; convert (MeasurableSet.iInter fun j ↦ measurableSet_le
    (hs j) (hs m)).inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun (_ : k < m) ↦
    measurableSet_lt (hs k) (hs m)); ext y; simp only [mem_preimage, mem_singleton_iff,
    mem_inter_iff, mem_iInter, mem_ofPred_eq]; let f := fun j ↦ score j y; have hle := argMaxFin_le
    f; let mem (k : Fin M) (h : ∀ j, f j ≤ f k) : argMaxFin f ≤ k := Finset.min'_le _ k
    ((@Finset.mem_filter _ (fun m ↦ ∀ j, f j ≤ f m) (Classical.decPred _) Fu k).mpr
    ⟨Finset.mem_univ k, h⟩); exact ⟨fun h ↦ ⟨fun j ↦ h ▸ hle j, fun k hk ↦ lt_of_not_ge fun hk' ↦
    hk.not_ge (h ▸ mem k fun j ↦ (hle j).trans (h ▸ hk'))⟩, fun ⟨hl, ht⟩ ↦ le_antisymm (mem m hl)
    (le_of_not_gt fun hm ↦ (ht _ hm).not_ge (hle m))⟩
/-- Output marginal PDF for `M`-ary length-`n` codebook `c` over Middleton. -/ noncomputable def
  vectorBpskMiddletonOutputPDF {n M : ℕ} (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) (y : Fin n
  → ℝ) : ℝ := ∑ m : Fin M, (M : ℝ)⁻¹ * vectorMiddletonChannelPDFReal P v B (c m) y
/-- Pointwise formula for `vectorBpskMiddletonOutputPDF`. -/ @[simp, grind =] theorem
  vectorBpskMiddletonOutputPDF_apply {n M : ℕ} (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) (y :
  Fin n → ℝ) : vectorBpskMiddletonOutputPDF P v B c y = ∑ m : Fin M, (M : ℝ)⁻¹ *
  vectorMiddletonChannelPDFReal P v B (c m) y := rfl
/-- Output marginal measure for `M`-ary length-`n` codebook `c` over Middleton. -/ noncomputable
  def vectorBpskMiddletonOutputMeasure (n M : ℕ) (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) :
  Measure (Fin n → ℝ) := wD fun y ↦ oR (vectorBpskMiddletonOutputPDF P v B c y)
/-- Exact codeword posterior `P(X = c_m | Y = y)` for vector Middleton. -/ noncomputable def
  vectorBpskMiddletonPosterior {n M : ℕ} (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) (m : Fin M)
  (y : Fin n → ℝ) : ℝ := (M : ℝ)⁻¹ * vectorMiddletonChannelPDFReal P v B (c m) y /
  vectorBpskMiddletonOutputPDF P v B c y
/-- Pointwise formula for `vectorBpskMiddletonPosterior`. -/ @[simp, grind =] theorem
  vectorBpskMiddletonPosterior_apply {n M : ℕ} (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) (m :
  Fin M) (y : Fin n → ℝ) : vectorBpskMiddletonPosterior P v B c m y = (M : ℝ)⁻¹ *
  vectorMiddletonChannelPDFReal P v B (c m) y / vectorBpskMiddletonOutputPDF P v B c y := rfl
/-- Optimal supervised MIND discriminator for vector BPSK Middleton. -/ noncomputable def
  vectorBpskMiddletonOptimalDiscriminator {n M : ℕ} (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) :
  Fin M → (Fin n → ℝ) → ℝ := optimalSupervisedDiscriminator (vectorBpskMiddletonOutputPDF P v B c)
  (fun _ : Fin M ↦ (M : ℝ)⁻¹) (fun m ↦ vectorMiddletonChannelPDFReal P v B (c m))
/-- Pointwise formula for `vectorBpskMiddletonOptimalDiscriminator`. -/ @[simp, grind =] theorem
  vectorBpskMiddletonOptimalDiscriminator_apply {n M : ℕ} (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n
  → ℝ)) (m : Fin M) (y : Fin n → ℝ) : vectorBpskMiddletonOptimalDiscriminator P v B c m y =
  optimalSupervisedDiscriminator (vectorBpskMiddletonOutputPDF P v B c) (fun _ : Fin M ↦ (M : ℝ)⁻¹)
  (fun j ↦ vectorMiddletonChannelPDFReal P v B (c j)) m y := rfl
/-- Maximum-likelihood decoder for vector BPSK over the Middleton channel. -/ noncomputable def
  vectorBpskMaxLMiddletonDecoder {n M : ℕ} [NeZero M] (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ))
  (y : Fin n → ℝ) : Fin M := argMaxFin (fun m ↦ vectorMiddletonChannelPDFReal P v B (c m) y)
section
variable {n M : ℕ} [hM : NeZero M] {P : ℝ} (hP : P ∈ Icc 0 1) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0)
  (c : Fin M → (Fin n → ℝ))
include hM hP hv hB c
private lemma vec_ok : Unif (fun m ↦ vP P v B (c m)) (vectorBpskMiddletonOutputPDF P v B c) :=
  unif_ok _ _ (fun _ _ ↦ vectorMiddletonChannelPDFReal_pos hP hv hB _ _) (fun _ ↦
  measurable_vectorMiddletonChannelPDFReal P v B _) (fun _ ↦
  isProbabilityMeasure_vectorMiddletonChannelMeasure hP hv hB _) rfl
/-- `vectorBpskMiddletonOutputMeasure` is a probability measure. -/ theorem
  isProbabilityMeasure_vectorBpskMiddletonOutputMeasure : IsProbabilityMeasure
  (vectorBpskMiddletonOutputMeasure n M P v B c) := (vec_ok hP hv hB c).2.1
/-- Optimality of `vectorBpskMiddletonOptimalDiscriminator` for `supervisedVectorValue`. -/ theorem
  vectorBpskMiddleton_supervisedVectorValue_le_optimal {D : Fin M → (Fin n → ℝ) → ℝ} (hD_Ioo : ∀
  (m : Fin M) (y : Fin n → ℝ), D m y ∈ Ioo 0 1) (hint1 : ∀ m, Integrable (fun y ↦ log (D m y))
  (vectorBpskMiddletonOutputMeasure n M P v B c)) (hint2 : ∀ m, Integrable (fun y ↦ log (1 - D m y))
  (vectorMiddletonChannelMeasure P v B (c m))) : supervisedVectorValue (PMF.uniformFintype (Fin M))
  (vectorBpskMiddletonOutputMeasure n M P v B c) (fun m ↦ vectorMiddletonChannelMeasure P v B (c m))
  D ≤ supervisedVectorValue (PMF.uniformFintype (Fin M)) (vectorBpskMiddletonOutputMeasure n M P v B
  c) (fun m ↦ vectorMiddletonChannelMeasure P v B (c m)) (vectorBpskMiddletonOptimalDiscriminator P
  v B c) := ((vec_ok hP hv hB c).2.2.1 _ hD_Ioo hint1 hint2).1
/-- TFAE equivalence of MIND and log-MAP decoders for vector Middleton. -/ theorem
  vectorBpskMiddleton_isSupervisedMINDDecoder_tfae (g : (Fin n → ℝ) → Fin M) : List.TFAE
  [IsSupervisedMINDDecoder (vectorBpskMiddletonOptimalDiscriminator P v B c) g,
  IsMinPosteriorInfoDecoder (posteriorInfo (vectorBpskMiddletonPosterior P v B c)) id g,
  IsMaxLogPosteriorDecoder (vectorBpskMiddletonPosterior P v B c) id g, IsLogMAPDecoder
  (vectorBpskMiddletonPosterior P v B c) id g] := (vec_ok hP hv hB c).2.2.2.1 g
/-- `vectorBpskMaxLMiddletonDecoder` is a log-MAP decoder. -/ theorem
  isLogMAPDecoder_vectorBpskMaxLMiddletonDecoder : IsLogMAPDecoder (vectorBpskMiddletonPosterior P v
  B c) id (vectorBpskMaxLMiddletonDecoder P v B c) := by
  rw [lM]; intro y m; simp only [id_eq, vectorBpskMiddletonPosterior_apply]; rw
    [div_le_div_iff_of_pos_right ((vec_ok hP hv hB c).1 y)]; exact mll (argMaxFin_le (fun m ↦ vP P v
    B (c m) y) m) (inv_nonneg.mpr (Nat.cast_nonneg M))
/-- `vectorBpskMaxLMiddletonDecoder` is a supervised MIND decoder. -/ theorem
  isSupervisedMINDDecoder_vectorBpskMaxLMiddletonDecoder : IsSupervisedMINDDecoder
  (vectorBpskMiddletonOptimalDiscriminator P v B c) (vectorBpskMaxLMiddletonDecoder P v B c) :=
  ((vectorBpskMiddleton_isSupervisedMINDDecoder_tfae hP hv hB c _).out 1 4).mpr
  (isLogMAPDecoder_vectorBpskMaxLMiddletonDecoder hP hv hB c)
/-- Almost-sure convergence of `mcCondEntropyEst` for vector Middleton. -/ theorem
  vectorBpskMiddleton_tendsto_mcCondEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
  vectorBpskMiddletonOutputMeasure n M P v B c), Tendsto (fun N : ℕ ↦ mcCondEntropyEst
  (discriminatorPosterior (vectorBpskMiddletonOptimalDiscriminator P v B c)) N ys) atTop (𝓝
  (conditionalEntropyBits (vectorBpskMiddletonOutputMeasure n M P v B c)
  (vectorBpskMiddletonPosterior P v B c))) := (vec_ok hP hv hB c).2.2.2.2.1
/-- Almost-sure convergence of `mcErrorProbEst` for vector Middleton. -/ theorem
  vectorBpskMiddleton_tendsto_mcErrorProbEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
  vectorBpskMiddletonOutputMeasure n M P v B c), Tendsto (fun N : ℕ ↦ mcErrorProbEst
  (discriminatorPosterior (vectorBpskMiddletonOptimalDiscriminator P v B c)) N ys) atTop (𝓝
  (posteriorDecodingErrorProb (vectorBpskMiddletonOutputMeasure n M P v B c)
  (vectorBpskMiddletonPosterior P v B c) (vectorBpskMaxLMiddletonDecoder P v B c))) := (vec_ok hP hv
  hB c).2.2.2.2.2.1 _ ((lM _ id _).mp (isLogMAPDecoder_vectorBpskMaxLMiddletonDecoder hP hv hB c))
/-- Almost-sure convergence of `mcSourceEntropyEst` for vector Middleton. -/ theorem
  vectorBpskMiddleton_tendsto_mcSourceEntropyEst_ae : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦
  vectorBpskMiddletonOutputMeasure n M P v B c), Tendsto (fun N : ℕ ↦ mcSourceEntropyEst
  (discriminatorPosterior (vectorBpskMiddletonOptimalDiscriminator P v B c)) N ys) atTop (𝓝
  (sourceEntropyBits (fun _ : Fin M ↦ (M : ℝ)⁻¹))) := (vec_ok hP hv hB c).2.2.2.2.2.2.1
end
/-- Unweighted nearest-Euclidean-distance (naive AWGN) decoder. -/ noncomputable def
  vectorBpskNaiveAwgnDecoder {n M : ℕ} [NeZero M] (c : Fin M → (Fin n → ℝ)) (y : Fin n → ℝ) : Fin M
  := argMaxFin (fun m ↦ -∑ k : Fin n, (y k - c m k) ^ 2)
/-- Bernoulli weight `∏_k P^{ε_k} (1-P)^{1-ε_k}`. -/ noncomputable def bernoulliPatternWeight
  {n : ℕ} (P : ℝ) (ε : Fin n → Bool) : ℝ := ∏ k : Fin n, if ε k then P else 1 - P
/-- Conditional Gaussian PDF given codeword `x` and impulse state pattern `ε`. -/ noncomputable def
  vectorBpskGenieCondPDF {n : ℕ} (v B : ℝ≥0) (x : Fin n → ℝ) (ε : Fin n → Bool) (y : Fin n → ℝ) : ℝ
  := ∏ k : Fin n, gaussianPDFReal (x k) (if ε k then B * v else v) (y k)
local notation "vgC" => vectorBpskGenieCondPDF
/-- Genie-aided joint PDF on `(ε, y)` for equiprobable codebook `c`. -/ noncomputable def
  vectorBpskGenieJointPDF {n M : ℕ} (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) (z : (Fin n →
  Bool) × (Fin n → ℝ)) : ℝ := bernoulliPatternWeight P z.1 * ∑ m : Fin M, (M : ℝ)⁻¹ *
  vectorBpskGenieCondPDF v B (c m) z.1 z.2
/-- Genie-aided joint measure on `(Fin n → Bool) × (Fin n → ℝ)`. -/ noncomputable def
  vectorBpskGenieJointMeasure (n M : ℕ) (P : ℝ) (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) : Measure
  ((Fin n → Bool) × (Fin n → ℝ)) := (Measure.count.prod volume).withDensity fun z ↦ ENNReal.ofReal
  (vectorBpskGenieJointPDF P v B c z)
/-- Genie posterior `P(X = c_m | ε, y)`. -/ noncomputable def vectorBpskGeniePosterior
  {n M : ℕ} (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) (m : Fin M) (z : (Fin n → Bool) × (Fin n → ℝ)) :
  ℝ := ((M : ℝ)⁻¹ * vgC v B (c m) z.1 z.2) / ∑ m' : Fin M, (M : ℝ)⁻¹ * vgC v B (c m') z.1 z.2
/-- Genie-aided MAP decoder observing both impulse states `ε` and `y`. -/ noncomputable def
  vectorBpskGenieDecoder {n M : ℕ} [NeZero M] (v B : ℝ≥0) (c : Fin M → (Fin n → ℝ)) (z : (Fin n →
  Bool) × (Fin n → ℝ)) : Fin M := argMaxFin (fun m ↦ -∑ k : Fin n, (z.2 k - c m k) ^ 2 / ((if z.1
  k then B * v else v : ℝ≥0) : ℝ))
private lemma genie_ok {n M : ℕ} [NeZero M] (P : ℝ) {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) (c : Fin M
  → (Fin n → ℝ)) : (∀ (x : Fin n → ℝ) ε y, 0 < vgC v B x ε y) ∧ (∀ (x : Fin n → ℝ) ε, Measurable
  (vgC v B x ε)) ∧ (∀ m, Measurable (vectorBpskGeniePosterior v B c m)) ∧ (∀ m z, 0 ≤
  vectorBpskGeniePosterior v B c m z) ∧ (∀ z, ∑ m, vectorBpskGeniePosterior v B c m z = 1) ∧
  Measurable (vectorBpskGenieJointPDF P v B c) ∧ Measurable (vectorBpskGenieDecoder v B c) ∧ (∀ ε y,
  0 < ∑ m, (M : ℝ)⁻¹ * vgC v B (c m) ε y) := by
  have hp (x : Fin n → ℝ) ε y : 0 < vgC v B x ε y := Finset.prod_pos fun k _ ↦ by
    cases ε k <;> simp [gaussianPDFReal_pos, hv, mul_ne_zero hB hv]
  have hm (x : Fin n → ℝ) ε : Measurable (vgC v B x ε) := Finset.measurable_prod Fu fun k _ ↦
    (measurable_gaussianPDFReal (x k) _).comp (measurable_pi_apply k)
  have hden ε y : 0 < ∑ m' : Fin M, (M : ℝ)⁻¹ * vgC v B (c m') ε y := Finset.sum_pos (fun m' _ ↦
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))) (hp _ _ _)) Finset.univ_nonempty
  refine ⟨hp, hm, fun m ↦ mP fun ε ↦ ((hm (c m) ε).const_mul _).div (fS Fu fun m' _ ↦ (hm (c m')
    ε).const_mul _), fun m z ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (hp _ _
    _).le) (hden z.1 z.2).le, fun z ↦ (by
      simp_rw [vectorBpskGeniePosterior, ← Finset.sum_div]; exact div_self (hden z.1 z.2).ne'),
    mP fun ε ↦ (fS Fu fun m _ ↦ (hm (c m) ε).const_mul _).const_mul (bernoulliPatternWeight P ε),
    measurable_argMaxFin fun m ↦ mP fun ε ↦ show Measurable fun y : Fin n → ℝ ↦ -∑ k : Fin n,
      (y k - c m k) ^ 2 / ((if ε k then B * v else v : ℝ≥0) : ℝ) from (fS Fu fun k _ ↦
      (((measurable_pi_apply k).sub_const _).pow_const 2).div_const _).neg, hden⟩
private lemma gCond_eq {n : ℕ} {v B : ℝ≥0} (x : Fin n → ℝ) (ε : Fin n → Bool) (y : Fin n → ℝ) : vgC
  v B x ε y = (∏ k : Fin n, (√(2 * π * ((if ε k then B * v else v : ℝ≥0) : ℝ)))⁻¹) * rexp (-(2 :
  ℝ)⁻¹ * ∑ k : Fin n, (y k - x k) ^ 2 / ((if ε k then B * v else v : ℝ≥0) : ℝ)) := by
  simp_rw [vectorBpskGenieCondPDF, gaussianPDFReal_def, Finset.prod_mul_distrib, ← exp_sum]
  congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by cases ε k <;> simp <;> ring
/-- `vectorBpskGenieJointMeasure` is a probability measure. -/ theorem
  isProbabilityMeasure_vectorBpskGenieJointMeasure {n M : ℕ} [NeZero M] {P : ℝ} (hP : P ∈ Icc 0 1)
  {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0) (c : Fin M → (Fin n → ℝ)) : IsProbabilityMeasure
  (vectorBpskGenieJointMeasure n M P v B c) := ⟨by
  obtain ⟨hgp, hgm, _, _, _, hmj, _, _⟩ := genie_ok P hv hB c; have hM : (0 : ℝ) ≤ (M : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg M); have hbw (ε : Fin n → Bool) : 0 ≤ bernoulliPatternWeight P ε
    := Finset.prod_nonneg fun k _ ↦ by cases ε k <;> simp [hP.1, sub_nonneg.mpr hP.2]
  have hc ε m : ∫⁻ y, oR (vgC v B (c m) ε y) ∂volume = 1 := by
    rw [volume_pi]; simp_rw [vectorBpskGenieCondPDF, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _, TauCeti.lintegral_fintype_prod_eq_prod _ fun k ↦
      (measurable_gaussianPDFReal _ _).ennreal_ofReal]; exact Finset.prod_eq_one fun k _ ↦
      lintegral_gaussianPDFReal_eq_one _ (by cases ε k <;> simp [hv, mul_ne_zero hB hv])
  have hinner ε : ∫⁻ y, oR (vectorBpskGenieJointPDF P v B c (ε, y)) ∂volume = oR
    (bernoulliPatternWeight P ε) := by
    let g m := (hgm (c m) ε).ennreal_ofReal.const_mul (oR (M : ℝ)⁻¹); simp_rw
      [vectorBpskGenieJointPDF, ENNReal.ofReal_mul (hbw ε), ENNReal.ofReal_sum_of_nonneg fun m _ ↦
      mul_nonneg hM (hgp _ _ _).le, ENNReal.ofReal_mul hM]; rw [lintegral_const_mul _ (fS Fu fun m _
      ↦ g m), lintegral_finsetSum _ fun m _ ↦ g m]; simp_rw [lintegral_const_mul _ (hgm _
      ε).ennreal_ofReal, hc, mul_one]; rw [← ENNReal.ofReal_sum_of_nonneg fun (_ : Fin M) _ ↦ hM,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr (NeZero.ne M)), ENNReal.ofReal_one, mul_one]
  rw [vectorBpskGenieJointMeasure, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_prod
    _ hmj.ennreal_ofReal.aemeasurable]; simp_rw [hinner]; rw [lintegral_count, tsum_fintype, ←
    ENNReal.ofReal_sum_of_nonneg fun ε _ ↦ hbw ε, show ∑ ε : Fin n → Bool, bernoulliPatternWeight P
    ε = 1 by simpa [bernoulliPatternWeight] using (Fintype.prod_sum fun (_ : Fin n) (b : Bool) ↦ if
    b then P else 1 - P).symm, ENNReal.ofReal_one]⟩
/-- `vectorBpskGenieDecoder` is a log-MAP decoder for the genie posterior. -/ theorem
  isLogMAPDecoder_vectorBpskGenieDecoder {n M : ℕ} [NeZero M] {v B : ℝ≥0} (hv : v ≠ 0) (hB : B ≠ 0)
  (c : Fin M → (Fin n → ℝ)) : IsLogMAPDecoder (vectorBpskGeniePosterior v B c) id
  (vectorBpskGenieDecoder v B c) := by
  rw [lM]; intro z m; simp only [id_eq, vectorBpskGeniePosterior, div_le_div_iff_of_pos_right
    ((genie_ok 0 hv hB c).2.2.2.2.2.2.2 z.1 z.2)]; refine mll ?_ (inv_nonneg.mpr (Nat.cast_nonneg
    M)); rw [gCond_eq, gCond_eq]; exact mll (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (neg_le_neg_iff.mp (argMaxFin_le (fun m ↦ -∑ k : Fin n, (z.2 k - c m k) ^ 2 / ((if z.1 k then
    B * v else v : ℝ≥0) : ℝ)) m)) (by norm_num))) (Finset.prod_nonneg fun k _ ↦ by positivity)
/-- Any two log-MAP decoders achieve equal posterior decoding error probability. -/ theorem
  posteriorDecodingErrorProb_eq_of_isLogMAPDecoder {M : ℕ} [NeZero M] {β : Type*} [MeasurableSpace
  β] (P_Y : Measure β) (p : Fin M → β → ℝ) (g₁ g₂ : β → Fin M) (hg₁ : IsLogMAPDecoder p id g₁)
  (hg₂ : IsLogMAPDecoder p id g₂) : posteriorDecodingErrorProb P_Y p g₁ = posteriorDecodingErrorProb
  P_Y p g₂ := (posteriorDecodingErrorProb_optimal_eq P_Y p g₁ ((lM p id g₁).mp hg₁)).trans
  (posteriorDecodingErrorProb_optimal_eq P_Y p g₂ ((lM p id g₂).mp hg₂)).symm
private def boxG (n : ℕ) (a₀ b₀ a₁ b₁ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  univ.pi fun k : Fin (n + 1) ↦ Ioo (if k = 0 then a₀ else a₁) (if k = 0 then b₀ else b₁)
private lemma boxG_ok {n : ℕ} (a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) : 0 < volume
  (boxG n a₀ b₀ a₁ b₁) ∧ ∀ y ∈ boxG n a₀ b₀ a₁ b₁, y 0 ∈ Ioo a₀ b₀ ∧ ∀ k : Fin n, y k.succ ∈
  Ioo a₁ b₁ := ⟨by rw [boxG, volume_pi_Ioo, pos_iff_ne_zero, Finset.prod_ne_zero_iff]; exact fun k
  _ ↦ (ENNReal.ofReal_pos.mpr (by by_cases hk : k = 0 <;> simp [hk, h₀, h₁])).ne', fun y hy ↦ ⟨by
  simpa [boxG] using mem_univ_pi.mp hy 0, fun k ↦ by
  simpa [boxG, Fin.succ_ne_zero k] using mem_univ_pi.mp hy k.succ⟩⟩
private lemma sq_diff {n : ℕ} (y x : Fin n → ℝ) (hx : ∀ k, x k = 1 ∨ x k = -1) : ∑ k, ((y k - x k) ^
  2 - (y k - 1) ^ 2) = ∑ k ∈ Finset.filter (fun k ↦ x k = -1) Fu, 4 * y k := by
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
    rcases hx k with h | h <;> simp [h] <;> [norm_num; ring]
private lemma sq_lt {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx0 : x 0 = -1) (hx : ∀ k : Fin n, x k.succ = 1
  ∨ x k.succ = -1) (hxs : (Finset.filter (fun k : Fin n ↦ x k.succ = -1) Fu).card ≤ 4) (hy0 : y 0 <
  -4.4) (hyk : ∀ k : Fin n, y k.succ < 1.05) : ∑ k, (y k - x k) ^ 2 < ∑ k, (y k - 1) ^ 2 := by
  rw [← sub_neg, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, show (y 0 - x 0) ^ 2 - (y 0 - 1) ^ 2 =
    4 * y 0 by rw [hx0]; ring, sq_diff _ _ hx]; set T := Finset.filter (fun k : Fin n ↦ x k.succ =
    -1) Fu; have : (T.card : ℝ) ≤ 4 := by exact_mod_cast hxs
  have := (Finset.sum_le_card_nsmul T (fun k ↦ 4 * y k.succ) (4.2 : ℝ) fun k _ ↦ by
    linarith [hyk k]).trans_eq (nsmul_eq_mul _ _); linarith
private lemma m15_box : (∀ {u}, u ∈ Ioo (-5) (-4.9) → mcP (1 / 20) 1 5 (-1) u ≤ 15 * mcP (1 / 20) 1
  5 1 u) ∧ (∀ {u}, u ∈ Ioo 1 1.05 → 4 * mcP (1 / 20) 1 5 (-1) u < mcP (1 / 20) 1 5 1 u) := by
  have er (a b : ℝ) (k : ℕ) (h : a - b ≤ -k) : rexp a ≤ (2.7 : ℝ)⁻¹ ^ k * rexp b := (div_le_iff₀
    (exp_pos _)).mp (exp_sub a b ▸ (exp_le_exp.mpr h).trans (exp_neg k ▸ exp_one_pow k ▸ inv_pow
    (rexp 1) k ▸ pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by norm_num) (by linarith [exp_one_gt_d9])) k))
  have m15 x u : mcP (1 / 20) 1 5 x u = (√(2 * π))⁻¹ * (0.95 * rexp (-((u - x) ^ 2 / 2)) + 0.05 *
    ((√5)⁻¹ * rexp (-((u - x) ^ 2 / 10)))) := by
    rw [middletonChannelPDFReal_eq_mixture]; simp only [gaussianPDFReal_def, NNReal.coe_ofNat,
      NNReal.coe_one, mul_one, neg_div]; rw [sqrt_mul (by positivity : (0 : ℝ) ≤
        2 * π), mul_inv]; ring
  refine ⟨fun {u} hu ↦ ?_, fun {u} hu ↦ ?_⟩
  · have h1 := (er (-((u - -1) ^ 2 / 2)) (-((u - -1) ^ 2 / 10)) 6 (by nlinarith only [hu.2])).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2.7 : ℝ)⁻¹ ^ 6 ≤ 1 / 380) (exp_pos _).le)
    have h2 : rexp (-((u - -1) ^ 2 / 10)) ≤ 10 * rexp (-((u - 1) ^ 2 / 10)) := by
      rw [← div_le_iff₀ (exp_pos _), ← exp_sub]; refine (exp_le_exp.mpr (by linarith [hu.1] : _ ≤
        (2 : ℝ))).trans ?_; rw [show (2 : ℝ) =
          1 + 1 by norm_num, exp_add]; nlinarith [exp_one_lt_d9,
        exp_pos 1]
    have hs5 : (3⁻¹ : ℝ) ≤ (√5)⁻¹ :=
      inv_anti₀ (by positivity) (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    rw [m15, m15, mul_left_comm 15]; refine mll ?_ (by positivity); nlinarith [hs5, h1, h2,
      exp_pos (-((u
      - 1) ^ 2 / 10)), exp_pos (-((u - 1) ^ 2 / 2)), inv_nonneg.mpr (sqrt_nonneg 5)]
  · have hlo : (0.998 : ℝ) ≤ rexp (-((u - 1) ^ 2 / 2)) := (by
      nlinarith only [hu.1, hu.2] : (0.998 : ℝ) ≤ -((u - 1) ^ 2 / 2) + 1).trans (add_one_le_exp _)
    have hhi : rexp (-((u - -1) ^ 2 / 2)) ≤ 1 / 6 := (er _ 0 2 (by nlinarith only [hu.1])).trans
      (by rw [exp_zero]; norm_num); have hp : (√5)⁻¹ * rexp (-((u - -1) ^ 2 / 10)) ≤ 1 :=
      (mul_le_of_le_one_left (exp_pos _).le
        (inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by norm_num)))).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    rw [m15, m15,
      mul_left_comm 4]; refine mul_lt_mul_of_pos_left ?_ (by positivity); linarith [mul_nonneg
      (inv_nonneg.mpr (sqrt_nonneg 5)) (exp_pos (-((u - 1) ^ 2 / 10))).le]
private lemma maxL_strict_box {n M : ℕ} [NeZero M] (c : Fin M → (Fin (n + 1) → ℝ)) (hc0 : c 0 = fun
    _ ↦ 1) (hc_pm : ∀ m k, c m k = 1 ∨ c m k = -1) (hwt : ∀ m : Fin M, m ≠ 0 → 2 ≤ (Finset.filter
    (fun k : Fin n ↦ c m k.succ = -1) Fu).card) {y : Fin (n + 1) → ℝ} (hy0 : y 0 ∈ Ioo (-5 : ℝ)
    (-4.9)) (hyk : ∀ k : Fin n, y k.succ ∈ Ioo (1 : ℝ) 1.05) {m : Fin M} (hm_ne : m ≠ 0) : vP (1 /
    20) 1 5 (c m) y < vP (1 / 20) 1 5 (c 0) y := by
  obtain ⟨hP, hv, hB⟩ := m15_ok; let q := mcP (1 / 20) 1 5; let rhs := ∏ k : Fin n, q 1 (y k.succ)
  have hp a b : 0 < q a b := middletonChannelPDFReal_pos hP hv hB a b; have hr : 0 < rhs :=
    Finset.prod_pos fun k _ ↦ hp _ _; have hp1 : 0 < q 1 (y 0) := hp 1 (y 0); have hpos : 0 < q 1 (y
    0) * rhs := mul_pos hp1 hr
  have hprod : ∏ k : Fin n, q (c m k.succ) (y k.succ) ≤ (1 / 4 : ℝ) ^ 2 * rhs := by
    have h1 : ∏ k : Fin n, q (c m k.succ) (y k.succ) ≤ ∏ k : Fin n, (if c m k.succ = -1 then (1 / 4
      : ℝ) else 1) * q 1 (y k.succ) := Finset.prod_le_prod₀ (fun _ _ ↦ (hp _ _).le) fun k _ ↦ by
      rcases hc_pm m k.succ with h | h
      · simp only [h, show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte, one_mul, le_rfl]
      · simp only [h, ↓reduceIte]; linarith [m15_box.2 (hyk k)]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hwt m hm_ne)) hr.le)
  simp only [vectorMiddletonChannelPDFReal, Fin.prod_univ_succ, hc0]
  change q (c m 0) (y 0) * ∏ k : Fin n, q (c m k.succ) (y k.succ) < q 1 (y 0) * rhs
  rcases hc_pm m 0 with hm0 | hm0 <;> rw [hm0]
  · have := mll hprod hp1.le; linarith
  · have := mul_le_mul (m15_box.1 hy0) hprod (Finset.prod_nonneg fun k _ ↦ (hp _ _).le) (by
      linarith [hp1]); linarith
/-- MaxL beats naive AWGN on Middleton (`P=1/20, v=1, B=5`) given a weight witness. -/ theorem
  vectorBpskMiddleton_maxL_errorProb_lt_of_witness {n M : ℕ} [NeZero M] (c : Fin M → (Fin (n + 1) →
  ℝ)) (hc0 : c 0 = fun _ ↦ 1) (hc_pm : ∀ m k, c m k = 1 ∨ c m k = -1) (m₁ : Fin M)
  (hm₁0 : c m₁ 0 = -1) (hm₁_succ : (Finset.univ.filter fun k : Fin n ↦ c m₁ k.succ = -1).card ≤ 4)
  (hwt : ∀ m : Fin M, m ≠ 0 → 2 ≤ (Finset.univ.filter fun k : Fin n ↦ c m k.succ = -1).card) :
  posteriorDecodingErrorProb (vectorBpskMiddletonOutputMeasure (n + 1) M (1 / 20) 1 5 c)
  (vectorBpskMiddletonPosterior (1 / 20) 1 5 c) (vectorBpskMaxLMiddletonDecoder (1 / 20) 1 5 c) <
  posteriorDecodingErrorProb (vectorBpskMiddletonOutputMeasure (n + 1) M (1 / 20) 1 5 c)
  (vectorBpskMiddletonPosterior (1 / 20) 1 5 c) (vectorBpskNaiveAwgnDecoder c) := by
  obtain ⟨hP, hv, hB⟩ := m15_ok; have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr
    (NeZero.pos M); have uf := vec_ok hP hv hB c; have : IsProbabilityMeasure
    (vectorBpskMiddletonOutputMeasure (n + 1) M (1 / 20) 1 5 c) := uf.2.1; have hMAP := (lM _ id
    _).mp (isLogMAPDecoder_vectorBpskMaxLMiddletonDecoder hP hv hB c); obtain ⟨hBpos, hBmem⟩ :=
    boxG_ok (-5) (-4.9) 1 1.05 (by norm_num) (by norm_num)
  have hS : 0 < vectorBpskMiddletonOutputMeasure (n + 1) M (1 / 20) 1 5 c (boxG n (-5) (-4.9) 1
    1.05) := by by_contra! h; exact hBpos.ne' (withDensity_absolutelyContinuous' (fS Fu fun m _ ↦
    (measurable_vectorMiddletonChannelPDFReal _ _ _ _).const_mul _).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (uf.1 y)).ne') (nonpos_iff_eq_zero.mp h))
  refine posteriorDecodingErrorProb_lt_of_strict_on_pos_measure _ _ _ _ hMAP (uf.2.2.2.2.2.2.2 _
    (measurable_argMaxFin fun m ↦ measurable_vectorMiddletonChannelPDFReal _ _ _ _))
    (uf.2.2.2.2.2.2.2 _ (measurable_argMaxFin fun m ↦ by fun_prop)) (MeasurableSet.univ_pi fun _ ↦
    measurableSet_Ioo) hS fun y hy ↦ ?_
  obtain ⟨hy0, hyk⟩ := hBmem y hy; have hstrict m (hm : m ≠ 0) : vP (1 / 20) 1 5 (c m) y < vP (1 /
    20) 1 5 (c 0) y := maxL_strict_box c hc0 hc_pm hwt hy0 hyk hm
  have hne : vectorBpskNaiveAwgnDecoder c y ≠ 0 := fun h0 ↦ by
    have := sq_lt hm₁0 (fun k ↦ hc_pm m₁ k.succ) hm₁_succ (by linarith [hy0.2]) fun k ↦ (hyk k).2
    have hle : -∑ k, (y k - c m₁ k) ^ 2 ≤ -∑ k, (y k - c 0 k) ^ 2 := h0 ▸ argMaxFin_le (fun m ↦ -∑
      k : Fin (n + 1), (y k - c m k) ^ 2) m₁; simp only [hc0] at hle; linarith
  rw [vectorBpskMaxLMiddletonDecoder, argMaxFin_eq_of_strict hstrict]; simp only
    [vectorBpskMiddletonPosterior_apply]; exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (hstrict _ hne) (inv_pos.mpr hMpos)) (uf.1 y)
/-- Genie-aided MAP strictly beats any blind decoder `g y` on Middleton (`P=1/20, v=1, B=5`). -/
theorem vectorBpskMiddleton_genie_errorProb_lt_of_witness {n M : ℕ} [NeZero M] (c : Fin M → (Fin
  (n + 1) → ℝ)) (hc0 : c 0 = fun _ ↦ 1) (hc_pm : ∀ m k, c m k = 1 ∨ c m k = -1) (m₁ : Fin M)
  (hm₁0 : c m₁ 0 = -1) (hm₁_succ : (Finset.univ.filter fun k : Fin n ↦ c m₁
  k.succ = -1).card ≤ 4) (hwt : ∀ m : Fin M, m ≠ 0 → 2 ≤ (Finset.univ.filter fun k : Fin n ↦ c m
  k.succ = -1).card) (g : (Fin (n + 1) → ℝ) → Fin M) : posteriorDecodingErrorProb
  (vectorBpskGenieJointMeasure (n + 1) M (1 / 20) 1 5 c) (vectorBpskGeniePosterior 1 5 c)
  (vectorBpskGenieDecoder 1 5 c) < posteriorDecodingErrorProb (vectorBpskGenieJointMeasure (n + 1) M
  (1 / 20) 1 5 c) (vectorBpskGeniePosterior 1 5 c) (fun z ↦ g z.2) := by
  obtain ⟨hP, hv, hB⟩ := m15_ok; have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr
    (NeZero.pos M); let P_J := vectorBpskGenieJointMeasure (n + 1) M (1 / 20) 1 5 c; have :=
    isProbabilityMeasure_vectorBpskGenieJointMeasure hP hv hB c; let p := vectorBpskGeniePosterior 1
    5 c; let d := vectorBpskGenieDecoder 1 5 c; obtain ⟨_, _, hm, hnn, hsum, hmj, hgStar, hden⟩ :=
    genie_ok (1 / 20) hv hB c; have hintStar := integrable_condPosterior_eval P_J _ hm hnn hsum
    hgStar; have hMAP : ∀ z m, p m z ≤ p (d z) z := (lM _ id d).mp
    (isLogMAPDecoder_vectorBpskGenieDecoder hv hB c); by_cases hintG : ¬Integrable (fun z ↦ p (g
    z.2) z) P_J
  · rw [posteriorDecodingErrorProb_def, posteriorDecodingErrorProb_def, integral_undef hintG,
      sub_zero, sub_lt_self_iff]; have h := integral_mono (integrable_const ((M : ℝ)⁻¹)) hintStar
      fun z ↦ by rw [← one_div, div_le_iff₀' hMpos]; simpa [nsmul_eq_mul] using
      (hsum z).symm.trans_le (Finset.sum_le_sum fun m _ ↦ hMAP z m)
    rw [integral_const, probReal_univ, one_smul] at h; exact lt_of_lt_of_le (inv_pos.mpr hMpos) h
  rw [not_not] at hintG; refine lt_of_le_of_ne (sub_le_sub_left (integral_mono hintG hintStar fun z
    ↦ hMAP z (g z.2)) 1) fun heq ↦ ?_; have hz0 : ∀ᵐ z ∂P_J, p (d z) z - p (g z.2) z = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ sub_nonneg.mpr (hMAP z (g z.2))) (hintStar.sub
    hintG)).mp (by rw [integral_sub hintStar hintG, posteriorDecodingErrorProb_def,
    posteriorDecodingErrorProb_def] at *; linarith)
  have hae : ∀ ε, ∀ᵐ y ∂volume, p (d (ε, y)) (ε, y) = p (g y) (ε, y) := Measure.ae_count_iff.mp
    (Measure.ae_ae_of_ae_prod (((ae_withDensity_iff hmj.ennreal_ofReal).mp hz0).mono fun z hz ↦
    sub_eq_zero.mp (hz (ENNReal.ofReal_pos.mpr (mul_pos (Finset.prod_pos fun k _ ↦ by
    cases z.1 k <;> norm_num) (hden z.1 z.2))).ne'))); let ε₀ : Fin (n + 1) → Bool := fun _ ↦ false
  let ε₁ : Fin (n + 1) → Bool := fun k ↦ decide (k = 0); let vε (b : Bool) : ℝ≥0 := if b then 5 * 1
    else 1; have hcmp {ε y a b} (hlt : ∑ k, (y k - c b k) ^ 2 / (vε (ε k) : ℝ) < ∑ k, (y k - c a k)
    ^ 2 / (vε (ε k) : ℝ)) : p a (ε, y) < p b (ε, y) := by
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hMpos)) (hden ε y); rw
      [gCond_eq, gCond_eq]; exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_neg_left hlt
      (by norm_num))) (Finset.prod_pos fun k _ ↦ by cases ε k <;> positivity)
  obtain ⟨hBpos, hBmem⟩ :=
    boxG_ok (-4.6) (-4.4) 0.85 0.95 (by norm_num) (by norm_num); refine hBpos.ne'
    (measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp ((hae ε₀).and (hae ε₁)))); obtain ⟨hy0, hyk⟩ :=
    hBmem y hy; by_cases hgy : g y = 0
  · exact fun h ↦ (lt_of_lt_of_le (hcmp (a := 0) (b := m₁) (by
      simpa [ε₀, vε, hc0] using sq_lt hm₁0 (fun k ↦ hc_pm m₁ k.succ) hm₁_succ hy0.2 fun k ↦ by
        linarith [(hyk k).2])) (hMAP (ε₀, y) m₁)).ne' (h.1.trans (by rw [hgy]))
  refine fun h ↦ (lt_of_lt_of_le (hcmp (a := g y) (b := 0) ?_) (hMAP (ε₁, y) 0)).ne' h.2; rw [←
    sub_pos, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]; simp only [ε₁, decide_true,
    Fin.succ_ne_zero, decide_false, vε, ↓reduceIte, Bool.false_eq_true, NNReal.coe_one, div_one,
    NNReal.coe_ofNat, mul_one, ← sub_div, hc0, sq_diff _ _ fun k ↦ hc_pm (g y) k.succ]; set T :=
    Finset.filter (fun k : Fin n ↦ c (g y) k.succ = -1) Fu; have h2 : (2 : ℝ) ≤ T.card :=
    Nat.ofNat_le_cast.mpr (hwt (g y) hgy); have hT : (T.card : ℝ) * 3.4 ≤ ∑ k ∈ T, 4 * y k.succ :=
    (Finset.card_nsmul_le_sum _ _ (3.4 : ℝ) fun k _ ↦ by linarith [(hyk k).1]).trans_eq'
    (nsmul_eq_mul _ _); rcases hc_pm (g y) 0 with h0 | h0 <;> rw [h0] <;> nlinarith [hy0.1]
end Papers.arxiv_2205_07061
