module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TwistedKernelOps
public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Distributional Integration by Parts for Twisted Quadratic Kernels (Appendix B)

Formalizes Proposition B.11 (`prop:integrationbyparts`) from Appendix B of Daniil Klyuev and
Sanjay Raman, *Multiplication Kernels for the Analytic Langlands Program in Genus Zero*
(`arXiv:2212.06932`): directional and Wirtinger distributional derivatives of tempered
distributions whose complex-bilinear Fourier transform is represented by a function continuous
at `0` have vanishing distributional integral, justifying integration by parts without boundary
terms in Section 3.3.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open Function (HasTemperateGrowth)
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff LineDeriv

private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev SSp (n : ℕ) := 𝓢(EuclideanSpace ℂ (Fin n), ℂ)
private abbrev TDist (n : ℕ) := 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)
private noncomputable abbrev mulS {n : ℕ} (P : Vec n → ℂ) := SchwartzMap.smulLeftCLM ℂ P
private noncomputable abbrev eVec {n : ℕ} (i : Fin n) (c : ℂ) : Vec n := EuclideanSpace.single i c

private lemma mulS_apply {n : ℕ} {P : Vec n → ℂ} (hP : P.HasTemperateGrowth) (f : SSp n)
    (x : Vec n) : mulS P f x = P x * f x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul]

private lemma htg_proj {n : ℕ} (i : Fin n) : (fun x : Vec n => x i).HasTemperateGrowth :=
  ((EuclideanSpace.proj i : Vec n →L[ℂ] ℂ).restrictScalars ℝ).hasTemperateGrowth

private lemma htg_c {n : ℕ} (c : ℂ) : (fun _ : Vec n => c).HasTemperateGrowth :=
  HasTemperateGrowth.const c

private lemma htg_conj {n : ℕ} {f : Vec n → ℂ} (hf : f.HasTemperateGrowth) :
    (fun x => starRingEnd ℂ (f x)).HasTemperateGrowth :=
  Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp hf

private lemma htg_mul {n : ℕ} {f g : Vec n → ℂ} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : (fun x => f x * g x).HasTemperateGrowth := hf.mul hg

private lemma htg_neg {n : ℕ} {f : Vec n → ℂ} (hf : f.HasTemperateGrowth) :
    (fun x => -f x).HasTemperateGrowth := hf.neg

/-! ### Proposition B.11 (`prop:integrationbyparts`) -/

section PropIntegrationByParts

/-- Distributional directional derivative `⟨∂_v T, h⟩ = -⟨T, ∂_v h⟩`. -/
noncomputable def lineDerivDist {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    𝓢'(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  -(PointwiseConvergenceCLM.precomp ℂ (LineDeriv.lineDerivOpCLM ℂ (SSp n) v))

@[simp]
theorem lineDerivDist_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    lineDerivDist v T h = -T (∂_{v} h) := by rfl

/-- Holomorphic Wirtinger distributional derivative `∂/∂x_i`. -/
noncomputable def holoDerivDist {n : ℕ} (i : Fin n) :
    𝓢'(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  (2 : ℂ)⁻¹ • (lineDerivDist (eVec i 1) - Complex.I • lineDerivDist (eVec i Complex.I))

@[simp]
theorem holoDerivDist_apply {n : ℕ} (i : Fin n)
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    holoDerivDist i T h = (2 : ℂ)⁻¹ * (-T (∂_{EuclideanSpace.single i (1 : ℂ)} h) -
      Complex.I * (-T (∂_{EuclideanSpace.single i Complex.I} h))) := by rfl

/-- Antiholomorphic Wirtinger distributional derivative `∂/∂\bar{x}_i`. -/
noncomputable def antiHoloDerivDist {n : ℕ} (i : Fin n) :
    𝓢'(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℂ (Fin n), ℂ) :=
  (2 : ℂ)⁻¹ • (lineDerivDist (eVec i 1) + Complex.I • lineDerivDist (eVec i Complex.I))

@[simp]
theorem antiHoloDerivDist_apply {n : ℕ} (i : Fin n)
    (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)) (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ)) :
    antiHoloDerivDist i T h = (2 : ℂ)⁻¹ * (-T (∂_{EuclideanSpace.single i (1 : ℂ)} h) +
      Complex.I * (-T (∂_{EuclideanSpace.single i Complex.I} h))) := by rfl

private noncomputable def fourSwapVecCLE (n : ℕ) : Vec n ≃L[ℝ] Vec n :=
  { toFun := fun w => (4 : ℝ) • swapReImVec n w, invFun := fun w => swapReImVec n ((4 : ℝ)⁻¹ • w)
    map_add' := fun _ _ => by simp [smul_add]
    map_smul' := fun _ _ => by rw [map_smul, smul_comm]; rfl
    left_inv := fun _ => by simp [smul_smul], right_inv := fun _ => by simp [smul_smul]
    continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }

private lemma hasTemperateGrowth_fourI_im {n : ℕ} (v : Vec n) :
    (fun y : Vec n =>
      Complex.I * (4 * ((∑ k : Fin n, v k * y k).im : ℝ) : ℂ)).HasTemperateGrowth := by
  rw [show (fun y : Vec n => Complex.I * (4 * ((∑ k : Fin n, v k * y k).im : ℝ) : ℂ)) =
      fun y => Complex.I * (4 * (⟪y, swapReImVec n v⟫_ℝ : ℂ)) from funext fun y => by
    rw [inner_swapReImVec]; congr 3
    exact congrArg Complex.im (Finset.sum_congr rfl fun k _ => mul_comm (v k) (y k))]; fun_prop

/-- Directional derivative of `complexBilinFourierSchwartz n h` in direction `v`. -/
theorem lineDerivOp_complexBilinFourierSchwartz {n : ℕ} (h : 𝓢(EuclideanSpace ℂ (Fin n), ℂ))
    (v : EuclideanSpace ℂ (Fin n)) :
    ∂_{v} (complexBilinFourierSchwartz n h) = complexBilinFourierSchwartz n
      (SchwartzMap.smulLeftCLM ℂ
        (fun y => Complex.I * (4 * ((∑ k : Fin n, v k * y k).im : ℝ) : ℂ)) h) := by
  rw [show complexBilinFourierSchwartz n h = compCLMOfContinuousLinearEquiv ℂ
      (fourSwapVecCLE n) (paperFourierSchwartz h) by
      ext w; rw [complexBilinFourierSchwartz_eq_paperFourierSchwartz]; rfl,
    lineDerivOp_compCLMOfContinuousLinearEquiv, lineDerivOp_paperFourierSchwartz]
  ext w; simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    complexBilinFourierSchwartz_eq_paperFourierSchwartz]
  change paperFourierSchwartz _ ((4 : ℝ) • swapReImVec n w) = paperFourierSchwartz _ _; congr 2
  ext y; rw [smul_apply, mulS_apply (by fun_prop : HasTemperateGrowth fun y : Vec n =>
      (⟪y, fourSwapVecCLE n v⟫_ℝ : ℂ)), mulS_apply (hasTemperateGrowth_fourI_im v), smul_eq_mul,
    show ⟪y, fourSwapVecCLE n v⟫_ℝ = 4 * (∑ k : Fin n, v k * y k).im by
      change ⟪y, (4 : ℝ) • swapReImVec n v⟫_ℝ = _; rw [inner_smul_right, inner_swapReImVec]
      exact congrArg (4 * ·) (congrArg Complex.im (Finset.sum_congr rfl fun k _ => mul_comm _ _))]
  push_cast; ring

/-- Complex-bilinear Fourier transform of a distributional directional derivative. -/
theorem complexBilinFourierDist_lineDerivDist {n : ℕ} (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ))
    (v : EuclideanSpace ℂ (Fin n)) :
    complexBilinFourierDist n (lineDerivDist v T) =
      polyMulDist (fun y => -(Complex.I * (4 * ((∑ k : Fin n, v k * y k).im : ℝ) : ℂ)))
        (complexBilinFourierDist n T) := by
  ext h; simp only [complexBilinFourierDist_apply, lineDerivDist_apply, polyMulDist_apply,
    lineDerivOp_complexBilinFourierSchwartz]
  rw [← map_neg T, ← map_neg (complexBilinFourierSchwartz n)]; congr 2; ext y
  rw [neg_apply, mulS_apply (hasTemperateGrowth_fourI_im v),
    mulS_apply (htg_neg (hasTemperateGrowth_fourI_im v)), neg_mul]

private lemma complexBilinFourierDist_wirtinger_aux {n : ℕ} (T : TDist n) (i : Fin n) (sg : ℂ)
    (Q : Vec n → ℂ) (hQ : Q.HasTemperateGrowth)
    (halg : ∀ y : Vec n, (2 : ℂ)⁻¹ * (-(Complex.I * (4 * ((y i).im : ℂ))) +
      sg * -(Complex.I * (4 * (((Complex.I * y i).im : ℝ) : ℂ)))) = Q y) :
    complexBilinFourierDist n ((2 : ℂ)⁻¹ • (lineDerivDist (eVec i 1) T +
        sg • lineDerivDist (eVec i Complex.I) T)) =
      polyMulDist Q (complexBilinFourierDist n T) := by
  ext h; simp only [map_smul, map_add, smul_apply, add_apply, complexBilinFourierDist_lineDerivDist,
    polyMulDist_apply]
  rw [← map_smul (complexBilinFourierDist n T), ← map_add (complexBilinFourierDist n T),
    ← map_smul (complexBilinFourierDist n T)]; congr 1; ext y
  simp only [smul_apply, add_apply, mulS_apply (htg_neg (hasTemperateGrowth_fourI_im _)),
    mulS_apply hQ, smul_eq_mul]
  have hs (c : ℂ) : ∑ k, eVec i c k * y k = c * y i := by
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [eVec, EuclideanSpace.single, hki])
      (by simp)]; simp [eVec, EuclideanSpace.single]
  rw [hs 1, one_mul, hs Complex.I]; linear_combination h y * halg y

/-- Complex-bilinear Fourier transform of `holoDerivDist i T`: multiplication by `-2 y_i`. -/
theorem complexBilinFourierDist_holoDerivDist {n : ℕ} (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ))
    (i : Fin n) :
    complexBilinFourierDist n (holoDerivDist i T) =
      polyMulDist (fun y => (-2 : ℂ) * y i) (complexBilinFourierDist n T) := by
  simpa [holoDerivDist, sub_eq_add_neg, neg_smul] using
    complexBilinFourierDist_wirtinger_aux T i (-Complex.I) (fun y => (-2 : ℂ) * y i)
      (htg_mul (htg_c (-2 : ℂ)) (htg_proj i)) (fun y => by apply Complex.ext <;> simp <;> ring)

/-- Complex-bilinear Fourier transform of `antiHoloDerivDist i T`: `2 conj(y_i)`. -/
theorem complexBilinFourierDist_antiHoloDerivDist {n : ℕ} (T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ))
    (i : Fin n) :
    complexBilinFourierDist n (antiHoloDerivDist i T) =
      polyMulDist (fun y => (2 : ℂ) * starRingEnd ℂ (y i)) (complexBilinFourierDist n T) :=
  complexBilinFourierDist_wirtinger_aux T i Complex.I (fun y => (2 : ℂ) * starRingEnd ℂ (y i))
    (htg_mul (htg_c (2 : ℂ)) (htg_conj (htg_proj i)))
    (fun y => by apply Complex.ext <;> simp <;> ring)

private lemma isRepresentedBy_polyMulDist {n : ℕ} {S : TDist n} {P g : Vec n → ℂ}
    (hP : P.HasTemperateGrowth) (hS : IsRepresentedBy S g) :
    IsRepresentedBy (polyMulDist P S) (fun y => P y * g y) := by
  rw [isRepresentedBy_iff]; refine ⟨locallyIntegrable_iff.mpr fun K hK => ?_, fun h => ?_⟩
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hP.1.continuous.continuousOn
    exact (hS.locallyIntegrable.integrableOn_isCompact hK).bdd_mul
      hP.1.continuous.aestronglyMeasurable.restrict
      (eventually_of_mem (ae_restrict_mem hK.measurableSet) hC)
  · have heq (y : Vec n) : P y * g y * h y = g y * (mulS P h) y := by rw [mulS_apply hP]; ring
    exact ⟨(hS.integrable_mul (mulS P h)).congr (Eventually.of_forall fun y => (heq y).symm), by
      rw [polyMulDist_apply, hS.apply_eq (mulS P h)]
      exact integral_congr_ae (Eventually.of_forall fun y => (heq y).symm)⟩

private lemma hasDistIntegral_zero_of_complexBilin_polyMul {n : ℕ} {S T : TDist n} {P g : Vec n → ℂ}
    (hFT : complexBilinFourierDist n S = polyMulDist P (complexBilinFourierDist n T))
    (hP : P.HasTemperateGrowth) (hP0 : P 0 = 0)
    (hrep : IsRepresentedBy (complexBilinFourierDist n T) g) (hcont0 : ContinuousAt g 0) :
    HasDistIntegral S 0 ∧ distIntegral S = 0 :=
  let hdi := (hasDistIntegral_iff_complexBilin S 0).mpr ⟨fun y => P y * g y,
    hFT ▸ isRepresentedBy_polyMulDist hP hrep,
    hP.1.continuous.continuousAt.mul hcont0, by simp [hP0]⟩
  ⟨hdi, hdi.distIntegral_eq⟩

section IBPStatements
variable {n : ℕ} {T : 𝓢'(EuclideanSpace ℂ (Fin n), ℂ)} {g : EuclideanSpace ℂ (Fin n) → ℂ}
  (hrep : IsRepresentedBy (complexBilinFourierDist n T) g) (hcont0 : ContinuousAt g 0)
include hrep hcont0

/-- Proposition B.11 (`prop:integrationbyparts`) for directional derivatives. -/
theorem prop_integrationByParts_lineDeriv (v : EuclideanSpace ℂ (Fin n)) :
    HasDistIntegral (lineDerivDist v T) 0 ∧ distIntegral (lineDerivDist v T) = 0 :=
  hasDistIntegral_zero_of_complexBilin_polyMul (complexBilinFourierDist_lineDerivDist T v)
    (htg_neg (hasTemperateGrowth_fourI_im v)) (by simp) hrep hcont0

/-- Proposition B.11 (`prop:integrationbyparts`) for holomorphic Wirtinger derivatives `∂/∂x_i`. -/
theorem prop_integrationByParts_holo (i : Fin n) :
    HasDistIntegral (holoDerivDist i T) 0 ∧ distIntegral (holoDerivDist i T) = 0 :=
  hasDistIntegral_zero_of_complexBilin_polyMul (complexBilinFourierDist_holoDerivDist T i)
    (htg_mul (htg_c (-2 : ℂ)) (htg_proj i)) (by simp) hrep hcont0

/-- Proposition B.11 (`prop:integrationbyparts`) for antiholomorphic derivatives `∂/∂\bar{x}_i`. -/
theorem prop_integrationByParts_antiHolo (i : Fin n) :
    HasDistIntegral (antiHoloDerivDist i T) 0 ∧ distIntegral (antiHoloDerivDist i T) = 0 :=
  hasDistIntegral_zero_of_complexBilin_polyMul (complexBilinFourierDist_antiHoloDerivDist T i)
    (htg_mul (htg_c (2 : ℂ)) (htg_conj (htg_proj i))) (by simp) hrep hcont0

end IBPStatements

section IBPTwisted
variable {n : ℕ} (i : Fin n) (P : EuclideanSpace ℂ (Fin n) → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
  (s : Fin n → ℂ) {g : EuclideanSpace ℂ (Fin n) → ℂ}
  (hrep : IsRepresentedBy (complexBilinFourierDist n (polyMulDist P (twistedQuadDist A s))) g)
  (hcont0 : ContinuousAt g 0)
include hrep hcont0

/-- Specialization of Proposition B.11 (`holoDerivDist`) to twisted quadratic distributions. -/
theorem prop_integrationByParts_twisted_holo :
    HasDistIntegral (holoDerivDist i (polyMulDist P (twistedQuadDist A s))) 0 ∧
      distIntegral (holoDerivDist i (polyMulDist P (twistedQuadDist A s))) = 0 :=
  prop_integrationByParts_holo hrep hcont0 i

/-- Specialization of Proposition B.11 (`antiHoloDerivDist`) to twisted quadratic distributions. -/
theorem prop_integrationByParts_twisted_antiHolo :
    HasDistIntegral (antiHoloDerivDist i (polyMulDist P (twistedQuadDist A s))) 0 ∧
      distIntegral (antiHoloDerivDist i (polyMulDist P (twistedQuadDist A s))) = 0 :=
  prop_integrationByParts_antiHolo hrep hcont0 i

end IBPTwisted

private lemma hasDistIntegral_zero_add {n : ℕ} {T₁ T₂ : TDist n}
    (h₁ : HasDistIntegral T₁ 0) (h₂ : HasDistIntegral T₂ 0) : HasDistIntegral (T₁ + T₂) 0 := by
  obtain ⟨g₁, hr₁, hc₁, h0₁⟩ := (hasDistIntegral_iff_complexBilin T₁ 0).mp h₁
  obtain ⟨g₂, hr₂, hc₂, h0₂⟩ := (hasDistIntegral_iff_complexBilin T₂ 0).mp h₂
  refine (hasDistIntegral_iff_complexBilin (T₁ + T₂) 0).mpr ⟨fun y => g₁ y + g₂ y,
    (isRepresentedBy_iff _ _).mpr ⟨hr₁.locallyIntegrable.add hr₂.locallyIntegrable, fun h => ?_⟩,
    hc₁.add hc₂, by simp [h0₁, h0₂]⟩
  have heq : (fun y : Vec n => (g₁ y + g₂ y) * h y) = fun y => g₁ y * h y + g₂ y * h y :=
    funext fun y => add_mul _ _ _
  refine ⟨heq ▸ (hr₁.integrable_mul h).add (hr₂.integrable_mul h), ?_⟩
  rw [map_add, add_apply, hr₁.apply_eq h, hr₂.apply_eq h,
    ← integral_add (hr₁.integrable_mul h) (hr₂.integrable_mul h)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [add_mul])

/-- Any finite sum of holomorphic and antiholomorphic distributional derivatives has vanishing
distributional integral whenever each summand's Fourier transform is continuous at `0`. -/
theorem distIntegral_zero_of_holoDerivDist_sum {n : ℕ} {ι : Type*} (S : Finset ι)
    (idxH idxA : ι → Fin n) (TH TA : ι → 𝓢'(EuclideanSpace ℂ (Fin n), ℂ))
    (gH gA : ι → EuclideanSpace ℂ (Fin n) → ℂ)
    (hrepH : ∀ k ∈ S, IsRepresentedBy (complexBilinFourierDist n (TH k)) (gH k))
    (hcontH : ∀ k ∈ S, ContinuousAt (gH k) 0)
    (hrepA : ∀ k ∈ S, IsRepresentedBy (complexBilinFourierDist n (TA k)) (gA k))
    (hcontA : ∀ k ∈ S, ContinuousAt (gA k) 0) :
    HasDistIntegral (∑ k ∈ S, (holoDerivDist (idxH k) (TH k) +
        antiHoloDerivDist (idxA k) (TA k))) 0 ∧
      distIntegral (∑ k ∈ S, (holoDerivDist (idxH k) (TH k) +
        antiHoloDerivDist (idxA k) (TA k))) = 0 := by
  classical
  have hdi : HasDistIntegral (∑ k ∈ S,
      (holoDerivDist (idxH k) (TH k) + antiHoloDerivDist (idxA k) (TA k))) 0 := by
    induction S using Finset.induction_on with
    | empty => exact (hasDistIntegral_iff_complexBilin 0 0).mpr ⟨fun _ => 0,
        (isRepresentedBy_iff _ _).mpr ⟨locallyIntegrable_const 0, fun _ => ⟨by simp, by simp⟩⟩,
        continuousAt_const, rfl⟩
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]; have h0 := Finset.mem_insert_self a t
      exact hasDistIntegral_zero_add (hasDistIntegral_zero_add
          (prop_integrationByParts_holo (hrepH a h0) (hcontH a h0) (idxH a)).1
          (prop_integrationByParts_antiHolo (hrepA a h0) (hcontA a h0) (idxA a)).1)
        (ih (fun k hk => hrepH k (Finset.mem_insert_of_mem hk))
          (fun k hk => hcontH k (Finset.mem_insert_of_mem hk))
          (fun k hk => hrepA k (Finset.mem_insert_of_mem hk))
          (fun k hk => hcontA k (Finset.mem_insert_of_mem hk)))
  exact ⟨hdi, hdi.distIntegral_eq⟩

end PropIntegrationByParts

end Papers.arxiv_2212_06932
