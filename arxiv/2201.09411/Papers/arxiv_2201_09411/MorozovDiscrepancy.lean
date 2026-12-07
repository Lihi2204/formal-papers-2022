module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.GreenBenchmark
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.ModalSarFlow
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining

/-!
# Stochastic Morozov Discrepancy Principles and A Posteriori Convergence Rates

Formalizes Section 2.3 (Proposition 4, Eqs. (30)–(32), and Theorem 3, Eq. (33))
of Ye Zhang and Chuchu Chen, *Stochastic asymptotical regularization for linear inverse problems*
(`arXiv:2201.09411v1`, `ChenZhang.tex`),
under standard Lean axioms:

1. **Definitions**: `discrepancyMean` (`χ₁`),
   `discrepancyMSE` (`χ₂`), and stopping times `stoppingTimeMean` (`t*₁`) and
   `stoppingTimeMSE` (`t*₂`).
2. **Proposition 4**: proves existence and uniqueness of `t*₁` for `χ₁`;
   gives counterexamples to existence under `f ∈ I` and to uniqueness under
   `IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0)` for `χ₂`; and proves existence of `t*₂` under
   `IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0)` (plus uniqueness when `f = 0`).
3. **Theorem 3**: proves the deterministic Hölder qualification bound
   (`stoppingTimeMean_le_holder`, Eq. (45)) and deterministic Showalter Morozov
   rate `O(δ^(4p/(2p+1)))`; the logarithmic rate, literal stochastic disproofs, and repaired
   stochastic rates live in `MorozovStochasticRefutations` and `MorozovStochasticRates`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Morozov Discrepancy Functionals and Stopping Times -/

section DiscrepancyDefinitions

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Deterministic mean Morozov discrepancy functional:
`χ₁(t) = ‖A (showalterMean A x₀ yδ t) - yδ‖ - τ * δ`. -/
noncomputable def discrepancyMean (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ t : ℝ) : ℝ :=
  ‖A (showalterMean A x₀ yδ t) - yδ‖ - τ * δ

theorem discrepancyMean_def (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ t : ℝ) :
    discrepancyMean A x₀ yδ τ δ t = ‖A (showalterMean A x₀ yδ t) - yδ‖ - τ * δ := by rfl

@[simp]
theorem discrepancyMean_apply (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ t : ℝ) :
    discrepancyMean A x₀ yδ τ δ t = ‖A (showalterMean A x₀ yδ t) - yδ‖ - τ * δ := by rfl

theorem discrepancyMean_zero (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ : ℝ) :
    discrepancyMean A x₀ yδ τ δ 0 = ‖A x₀ - yδ‖ - τ * δ := by
  rw [discrepancyMean_def, showalterMean_zero]

/-- Morozov stopping time `t*₁ = inf {t > 0 | χ₁(t) < 0}`. -/
noncomputable def stoppingTimeMean (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ discrepancyMean A x₀ yδ τ δ t < 0}

theorem stoppingTimeMean_def (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ : ℝ) :
    stoppingTimeMean A x₀ yδ τ δ =
      sInf {t : ℝ | 0 < t ∧ discrepancyMean A x₀ yδ τ δ t < 0} := by rfl

@[simp]
theorem stoppingTimeMean_apply (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ : ℝ) :
    stoppingTimeMean A x₀ yδ τ δ =
      sInf {t : ℝ | 0 < t ∧ discrepancyMean A x₀ yδ τ δ t < 0} := by rfl

section MSEDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}

/-- Mean-square Morozov discrepancy functional:
`χ₂(t) = 𝔼‖A x^δ(t) - yδ‖² - τ * δ²`. -/
noncomputable def discrepancyMSE (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (τ δ : ℝ) (t : ℝ≥0) : ℝ :=
  (∫ ω, ‖A ((sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω) - yδ‖ ^ 2 ∂P) - τ * δ ^ 2

theorem discrepancyMSE_def (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (τ δ : ℝ) (t : ℝ≥0) :
    discrepancyMSE A x₀ yδ hβ u lam q f τ δ t =
      (∫ ω, ‖A ((sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω) - yδ‖ ^ 2 ∂P) - τ * δ ^ 2 := by rfl

@[simp]
theorem discrepancyMSE_apply (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (τ δ : ℝ) (t : ℝ≥0) :
    discrepancyMSE A x₀ yδ hβ u lam q f τ δ t =
      (∫ ω, ‖A ((sarMildSolutionL2 A x₀ yδ hβ u lam q f t) ω) - yδ‖ ^ 2 ∂P) - τ * δ ^ 2 := by rfl

theorem discrepancyMSE_zero (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (τ δ : ℝ) :
    discrepancyMSE A x₀ yδ hβ u lam q f τ δ 0 = ‖A x₀ - yδ‖ ^ 2 - τ * δ ^ 2 := by
  have := hβ.isProbabilityMeasure
  rw [discrepancyMSE_def, sarMildSolutionL2_zero]
  have hae : (fun ω ↦ ‖A ((Lp.const 2 P x₀) ω) - yδ‖ ^ 2) =ᵐ[P] fun _ ↦ ‖A x₀ - yδ‖ ^ 2 :=
    (Lp.coeFn_const 2 P x₀).mono fun _ hω ↦ by dsimp only; rw [hω]; rfl
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Mean-square Morozov stopping time `t*₂ = inf {t > 0 | χ₂(t) < 0}`. -/
noncomputable def stoppingTimeMSE (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (τ δ : ℝ) : ℝ≥0 :=
  sInf {t : ℝ≥0 | 0 < t ∧ discrepancyMSE A x₀ yδ hβ u lam q f τ δ t < 0}

theorem stoppingTimeMSE_def (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (τ δ : ℝ) :
    stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ =
      sInf {t : ℝ≥0 | 0 < t ∧ discrepancyMSE A x₀ yδ hβ u lam q f τ δ t < 0} := by rfl

@[simp]
theorem stoppingTimeMSE_apply (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (τ δ : ℝ) :
    stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ =
      sInf {t : ℝ≥0 | 0 < t ∧ discrepancyMSE A x₀ yδ hβ u lam q f τ δ t < 0} := by rfl

end MSEDefinitions
end DiscrepancyDefinitions

/-! ### 2. Proposition 4: Deterministic & Stochastic Analysis -/

section SharedHelpers

private lemma isSelfAdjoint_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) (c : ℝ) : IsSelfAdjoint (c • T) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, hT.star_eq]

private lemma cfc_apply_eigenvector_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T)
    {w : E} {μ : ℝ} (hw : T w = μ • w) {g : ℝ → ℝ} (hg : Continuous g) :
    cfc g T w = g μ • w := by
  let L : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight w
  let a : ℝ →L[ℝ] ℝ := algebraMap ℝ (ℝ →L[ℝ] ℝ) μ
  have ha : IsSelfAdjoint a := by
    dsimp [a]; rw [Algebra.algebraMap_eq_smul_one]
    exact isSelfAdjoint_smul_real (IsSelfAdjoint.one _) μ
  have hinter : L ∘L a = T ∘L L := by ext1; simp [L, a, Algebra.algebraMap_eq_smul_one, hw]
  have hstar : L ∘L star a = star T ∘L L := by rwa [ha.star_eq, hT.star_eq]
  have hev := DFunLike.congr_fun (L.comp_cfc_eq_cfc_comp hinter hstar g
    hg.continuousOn hg.continuousOn ha hT) (1 : ℝ)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cfc_algebraMap μ g] at hev
  simpa [L] using hev.symm

/-- Self-adjointness of `NormedSpace.exp (c • T)` for self-adjoint `T`. -/
theorem isSelfAdjoint_exp_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) (c : ℝ) :
    IsSelfAdjoint (NormedSpace.exp (c • T)) := by
  have hsa := isSelfAdjoint_smul_real hT c
  rw [← CFC.real_exp_eq_normedSpace_exp hsa]; exact cfc_predicate Real.exp (c • T)

/-- Fixed-point identity `NormedSpace.exp (c • B) w₀ = w₀` when `B w₀ = 0`. -/
theorem exp_smul_ker_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {B : E →L[ℝ] E} (hB : IsSelfAdjoint B) {w₀ : E} (hw₀ : B w₀ = 0)
    (c : ℝ) : NormedSpace.exp (c • B) w₀ = w₀ := by
  have hsa := isSelfAdjoint_smul_real hB c
  have heig : (c • B) w₀ = (0 : ℝ) • w₀ := by rw [smul_apply, hw₀, smul_zero, zero_smul]
  rw [← CFC.real_exp_eq_normedSpace_exp hsa,
    cfc_apply_eigenvector_local hsa heig Real.continuous_exp, Real.exp_zero, one_smul]

private lemma integrableOn_modalSarIntegrand_sq {lam_j q_j : ℝ} (hq : 0 ≤ q_j) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
      (Set.Ioc 0 (t : ℝ)) volume := by
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
    ((isBoundedAuxFun_iff f).mp hf).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le) le_rfl)
  have hdom : IntegrableOn (fun s ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (auxSupNorm f) ^ 2)
      (Set.Ioc 0 (t : ℝ)) volume :=
    ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) *
      (auxSupNorm f) ^ 2).continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine hdom.mono' (((by fun_prop : Continuous fun s ↦
      q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s))).aestronglyMeasurable).mul
      (hmeas_f.pow 2)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le)
    (ae_abs_le_auxSupNorm_Ici hf)] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (sq_abs (f s) ▸ pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (mul_nonneg hq (Real.exp_pos _).le)

private lemma intervalIntegrable_modalSar_sub {lam_j q_j : ℝ} (hq : 0 ≤ q_j) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) {t : ℝ≥0} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvt : v ≤ (t : ℝ)) :
    IntervalIntegrable (fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
      volume u v :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
    (integrableOn_modalSarIntegrand_sq (lam_j := lam_j) hq hf t)).mono_set (by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le t.coe_nonneg]; exact Set.Icc_subset_Icc hu hvt)

/-- Lower bound on `modalSarVariance` from a constant bound `c_sq ≤ (f s)^2` on `[a, b]`. -/
theorem modalSarVariance_ge_const_interval {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) {t : ℝ≥0} {a b c_sq : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbt : b ≤ (t : ℝ)) (hf_lb : ∀ s ∈ Set.Icc a b, c_sq ≤ (f s) ^ 2) :
    (q_j * c_sq / (2 * lam_j ^ 2)) *
      (Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - b)) -
        Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - a))) ≤
      modalSarVariance lam_j q_j f t := by
  let g : ℝ → ℝ := fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2
  have hg_int := integrableOn_modalSarIntegrand_sq (lam_j := lam_j) hq hf t
  have hmono : (∫ s in a..b, g s) ≤ modalSarVariance lam_j q_j f t := by
    rw [modalSarVariance_def, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le t.coe_nonneg]
    exact setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦
        mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))
      (Eventually.of_forall (Set.Ioc_subset_Ioc ha hbt))
  let h : ℝ → ℝ := fun s ↦ (q_j * c_sq) * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s))
  have hh_int : IntervalIntegrable h volume a b :=
    (by fun_prop : Continuous h).intervalIntegrable _ _
  have hlb : (∫ s in a..b, h s) ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_mono_on hab hh_int (intervalIntegrable_modalSar_sub hq hf ha hab hbt)
      fun s hs ↦ (show h s = q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * c_sq by
        dsimp [h]; ring).trans_le
        (mul_le_mul_of_nonneg_left (hf_lb s hs) (mul_nonneg hq (Real.exp_pos _).le))
  let c : ℝ := 2 * lam_j ^ 2
  have hc_pos : 0 < c := by positivity
  let G : ℝ → ℝ := fun s ↦ (q_j * c_sq) * (Real.exp (-c * ((t : ℝ) - s)) / c)
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt G (h s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -c * ((t : ℝ) - u)) c s := by
      simpa using ((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul (-c)
    refine (((Real.hasDerivAt_exp _).comp s hlin |>.div_const c).const_mul
      (q_j * c_sq)).congr_deriv ?_
    dsimp only [h, c]; field_simp [hc_pos.ne']
  have heval : (∫ s in a..b, h s) =
      (q_j * c_sq / (2 * lam_j ^ 2)) *
        (Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - b)) -
          Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - a))) := by
    have hexp : ∀ x : ℝ, -c * ((t : ℝ) - x) = -2 * lam_j ^ 2 * ((t : ℝ) - x) :=
      fun x ↦ by dsimp only [c]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh_int]
    dsimp only [G]; rw [hexp b, hexp a]; dsimp only [c]; ring
  exact heval ▸ hlb.trans hmono

/-- Exponential-to-power decay bound `Real.exp (-u) ≤ r ^ r * u ^ (-r)` for `r, u > 0`. -/
theorem exp_neg_le_rpow_neg_local {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Real.exp (-u) ≤ r ^ r * u ^ (-r) := by
  have h1 : u / r ≤ Real.exp (u / r) := by linarith [Real.add_one_le_exp (u / r)]
  have h2 : (u / r) ^ r ≤ Real.exp u :=
    (Real.rpow_le_rpow (div_pos hu hr).le h1 hr.le).trans_eq
      (by rw [← Real.exp_mul, div_mul_cancel₀ u hr.ne'])
  rw [Real.div_rpow hu.le hr.le, Real.exp_neg, Real.rpow_neg hu.le] at *
  exact (inv_anti₀ (div_pos (Real.rpow_pos_of_pos hu r) (Real.rpow_pos_of_pos hr r)) h2).trans_eq
    (by rw [inv_div, div_eq_mul_inv])

end SharedHelpers

section PropositionFour

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Self-adjointness of `A ∘L A.adjoint`. -/
theorem isSelfAdjoint_comp_adjoint (A : X →L[ℝ] Y) : IsSelfAdjoint (A ∘L A.adjoint) := by
  rw [show A ∘L A.adjoint = A.adjoint.gramOp by
    rw [ContinuousLinearMap.gramOp_def, ContinuousLinearMap.adjoint_adjoint]]
  exact A.adjoint.isSelfAdjoint_gramOp

private lemma exp_smul_adjGram_mem_ker_perp (A : X →L[ℝ] Y) (c : ℝ) {w₁ : Y}
    (hw₁ : w₁ ∈ (LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X))ᗮ) :
    NormedSpace.exp (c • (A ∘L A.adjoint)) w₁ ∈ (LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro z hz
  have hBz : (A ∘L A.adjoint) z = 0 := by
    change A (A.adjoint z) = 0; rw [show A.adjoint z = 0 from LinearMap.mem_ker.mp hz, map_zero]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    (isSelfAdjoint_exp_smul (isSelfAdjoint_comp_adjoint A) c).star_eq,
    exp_smul_ker_eq_self (isSelfAdjoint_comp_adjoint A) hBz c]
  exact (Submodule.mem_orthogonal _ _).mp hw₁ z hz

private lemma exp_smul_adjGram_decomp (A : X →L[ℝ] Y) (w : Y) :
    let K := LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X)
    w = K.starProjection w + Kᗮ.starProjection w ∧
      K.starProjection w ∈ K ∧ Kᗮ.starProjection w ∈ Kᗮ ∧
      ∀ t : ℝ, ‖NormedSpace.exp (-t • (A ∘L A.adjoint)) w‖ ^ 2 =
        ‖K.starProjection w‖ ^ 2 + ‖NormedSpace.exp (-t • (A ∘L A.adjoint))
          (Kᗮ.starProjection w)‖ ^ 2 := by
  intro K
  have hw_eq := (K.starProjection_add_starProjection_orthogonal w).symm
  have hw₀ := K.starProjection_apply_mem w
  have hw₁ := Kᗮ.starProjection_apply_mem w
  refine ⟨hw_eq, hw₀, hw₁, fun t ↦ ?_⟩
  have hBw₀ : (A ∘L A.adjoint) (K.starProjection w) = 0 := by
    change A (A.adjoint (K.starProjection w)) = 0
    rw [show A.adjoint (K.starProjection w) = 0 from LinearMap.mem_ker.mp hw₀, map_zero]
  have hexp_w₀ := exp_smul_ker_eq_self (isSelfAdjoint_comp_adjoint A) hBw₀ (-t)
  have hperp : ⟪K.starProjection w,
      NormedSpace.exp (-t • (A ∘L A.adjoint)) (Kᗮ.starProjection w)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (exp_smul_adjGram_mem_ker_perp A (-t) hw₁) _ hw₀
  conv_lhs => rw [hw_eq, map_add, hexp_w₀]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp

private lemma strictAnti_norm_exp_sq_adjGram (A : X →L[ℝ] Y) {w₁ : Y}
    (hw₁ : w₁ ∈ (LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X))ᗮ) (hne : w₁ ≠ 0) :
    StrictAnti (fun t : ℝ ↦ ‖NormedSpace.exp (-t • (A ∘L A.adjoint)) w₁‖ ^ 2) := by
  let B : Y →L[ℝ] Y := A ∘L A.adjoint
  let φ : ℝ → Y := fun t ↦ NormedSpace.exp (-t • B) w₁
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-B (φ t)) t := fun t ↦ by
    have hE := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-B) t).clm_apply (hasDerivAt_const t w₁)
    have hfn : (fun u : ℝ ↦ NormedSpace.exp (u • (-B)) w₁) = φ := by
      ext u; simp only [φ, smul_neg, neg_smul]
    rw [hfn, map_zero, add_zero, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hE
    exact hE.congr_deriv (by simp only [φ, neg_apply, smul_neg, neg_smul])
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ ‖φ s‖ ^ 2) (-2 * ‖A.adjoint (φ t)‖ ^ 2) t :=
    fun t ↦ (hφ_deriv t).norm_sq.congr_deriv <| by
      rw [inner_neg_right, show B (φ t) = A (A.adjoint (φ t)) by rfl,
        ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; ring
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  rw [(hg_deriv t).deriv]
  have hφ_ne : φ t ≠ 0 := fun h0 ↦ by
    have hcomm : Commute (t • B) (-t • B) := ((Commute.refl B).smul_left t).smul_right (-t)
    have hexp_add := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℝ (Y →L[ℝ] Y)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (Y →L[ℝ] Y)).symm ▸ edist_lt_top _ _)
    have hid : w₁ = NormedSpace.exp (t • B) (φ t) := by
      dsimp only [φ]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← hexp_add,
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    rw [h0, map_zero] at hid; exact hne hid
  have hadj_ne : A.adjoint (φ t) ≠ 0 := fun h0 ↦ by
    have hmem : φ t ∈ LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X) ⊓
        (LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X))ᗮ := ⟨h0, exp_smul_adjGram_mem_ker_perp A (-t) hw₁⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem; exact hφ_ne hmem
  exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hadj_ne))

private lemma decomp_data_ker_adj_perp {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y}
    (hy : A x_dag = y) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hinit : τ * δ < ‖A x₀ - yδ‖) :
    let K := LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X)
    ‖K.starProjection (A x₀ - yδ)‖ ≤ δ ∧ Kᗮ.starProjection (A x₀ - yδ) ≠ 0 := by
  intro K
  have hw_eq : A x₀ - yδ = A (x₀ - x_dag) + (y - yδ) := by rw [map_sub, hy]; abel
  have hAx_perp : A (x₀ - x_dag) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    rw [← ContinuousLinearMap.adjoint_inner_left,
      show A.adjoint z = 0 from LinearMap.mem_ker.mp hz, inner_zero_left]
  have hproj_Ax : K.starProjection (A (x₀ - x_dag)) = 0 := by
    have hdecomp := (K.starProjection_add_starProjection_orthogonal (A (x₀ - x_dag))).symm
    have hmem : K.starProjection (A (x₀ - x_dag)) ∈ K ⊓ Kᗮ := ⟨K.starProjection_apply_mem _, by
      rw [eq_sub_of_add_eq hdecomp.symm]
      exact Kᗮ.sub_mem hAx_perp (Kᗮ.starProjection_apply_mem _)⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  have hw₀_le : ‖K.starProjection (A x₀ - yδ)‖ ≤ δ := by
    rw [hw_eq, map_add, hproj_Ax, zero_add]
    exact (K.norm_starProjection_apply_le (y - yδ)).trans ((norm_sub_rev y yδ).symm ▸ hyδ)
  have hperp : ⟪K.starProjection (A x₀ - yδ), Kᗮ.starProjection (A x₀ - yδ)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Kᗮ.starProjection_apply_mem _) _
      (K.starProjection_apply_mem _)
  have hpyth : ‖A x₀ - yδ‖ ^ 2 =
      ‖K.starProjection (A x₀ - yδ)‖ ^ 2 + ‖Kᗮ.starProjection (A x₀ - yδ)‖ ^ 2 := by
    conv_lhs => rw [(K.starProjection_add_starProjection_orthogonal (A x₀ - yδ)).symm]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp
  refine ⟨hw₀_le, fun h0 ↦ ?_⟩
  rw [h0, norm_zero, zero_pow two_ne_zero, add_zero] at hpyth
  linarith [(sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr
    ((hw₀_le.trans_lt (lt_mul_of_one_lt_left hδ hτ)).trans hinit)]

private lemma sInf_pos_root_of_continuous_nnreal {χ : ℝ≥0 → ℝ} (hcont : Continuous χ)
    (h0 : 0 < χ 0) (hne : {t : ℝ≥0 | 0 < t ∧ χ t < 0}.Nonempty) :
    0 < sInf {t : ℝ≥0 | 0 < t ∧ χ t < 0} ∧ χ (sInf {t : ℝ≥0 | 0 < t ∧ χ t < 0}) = 0 := by
  let S : Set ℝ≥0 := {t | 0 < t ∧ χ t < 0}
  set tStar : ℝ≥0 := sInf S
  obtain ⟨ε, hε, hball0⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (χ 0) h0
  have ht_pos : 0 < tStar :=
    (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε).trans_le <| le_csInf hne fun t ht ↦ by
      by_contra hle
      have hball : dist t 0 < ε := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
        exact NNReal.coe_lt_coe.mp (lt_of_not_ge hle)
      linarith [abs_lt.mp (Real.dist_eq _ _ ▸ hball0 hball), ht.2]
  have hle0 : χ tStar ≤ 0 := by
    by_contra! hpos
    obtain ⟨δ', hδ', hball⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := tStar)) (χ tStar) hpos
    obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right tStar (show (0 : ℝ≥0) < ⟨δ', hδ'.le⟩ from hδ'))
    have hdist : dist t tStar < δ' := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (NNReal.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) htS)))]
      linarith [show (t : ℝ) < (tStar : ℝ) + δ' from NNReal.coe_lt_coe.mpr ht_lt]
    linarith [abs_lt.mp (Real.dist_eq _ _ ▸ hball hdist), htS.2]
  refine ⟨ht_pos, le_antisymm hle0 ?_⟩
  by_contra! hneg
  obtain ⟨δ', hδ', hball⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := tStar)) (-χ tStar) (by linarith)
  let r : ℝ := (tStar : ℝ) - min ((tStar : ℝ) / 2) (δ' / 2)
  have hr_pos : 0 < r := by
    have := min_le_left ((tStar : ℝ) / 2) (δ' / 2); linarith [NNReal.coe_pos.mpr ht_pos]
  have hr_lt : r < (tStar : ℝ) := by
    have : 0 < min ((tStar : ℝ) / 2) (δ' / 2) := by positivity [NNReal.coe_pos.mpr ht_pos]
    linarith
  let t' : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hdist : dist t' tStar < δ' := by
    rw [NNReal.dist_eq, show (t' : ℝ) = r from rfl, abs_sub_comm, abs_of_pos (sub_pos.mpr hr_lt)]
    have := min_le_right ((tStar : ℝ) / 2) (δ' / 2); linarith
  exact (NNReal.coe_lt_coe.mp (show (t' : ℝ) < (tStar : ℝ) from hr_lt)).not_ge <|
    csInf_le (OrderBot.bddBelow S)
      ⟨NNReal.coe_pos.mp (show (0 : ℝ) < (t' : ℝ) from hr_pos),
        by linarith [abs_lt.mp (Real.dist_eq _ _ ▸ hball hdist)]⟩

/-- Continuity of `discrepancyMean A x₀ yδ τ δ` on `ℝ`. -/
theorem continuous_discrepancyMean (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) (τ δ : ℝ) :
    Continuous (discrepancyMean A x₀ yδ τ δ) := by
  have hfn : discrepancyMean A x₀ yδ τ δ =
      fun t ↦ ‖NormedSpace.exp (-t • (A ∘L A.adjoint)) (A x₀ - yδ)‖ - τ * δ := by
    ext t; rw [discrepancyMean_def, apply_showalterMean_sub]
  have hcont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • (-(A ∘L A.adjoint))) (A x₀ - yδ)) :=
    ((differentiable_exp_smul_const (𝕂 := ℝ) (-(A ∘L A.adjoint))).continuous).clm_apply
      continuous_const
  exact hfn ▸ (hcont.norm.congr fun t ↦ by simp only [smul_neg, neg_smul]).sub continuous_const

/-- Strict antitone monotonicity of `discrepancyMean`. -/
theorem strictAnti_discrepancyMean {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y} (hy : A x_dag = y)
    {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ) (hinit : τ * δ < ‖A x₀ - yδ‖) :
    StrictAnti (discrepancyMean A x₀ yδ τ δ) := by
  obtain ⟨_, _, hw₁_mem, hnorm_sq⟩ := exp_smul_adjGram_decomp A (A x₀ - yδ)
  obtain ⟨_, hw₁_ne⟩ := decomp_data_ker_adj_perp hy hτ hδ hyδ hinit
  have hsa := strictAnti_norm_exp_sq_adjGram A hw₁_mem hw₁_ne
  intro a b hab
  have hsq : ‖NormedSpace.exp (-b • (A ∘L A.adjoint)) (A x₀ - yδ)‖ ^ 2 <
      ‖NormedSpace.exp (-a • (A ∘L A.adjoint)) (A x₀ - yδ)‖ ^ 2 := by
    rw [hnorm_sq b, hnorm_sq a]; linarith [hsa hab]
  have hnorm := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [discrepancyMean_def, discrepancyMean_def, apply_showalterMean_sub, apply_showalterMean_sub]
  linarith

private lemma tendsto_norm_exp_adjGram_sub_atTop (A : X →L[ℝ] Y) (x₀ : X) (yδ : Y) :
    let K := LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X)
    Tendsto (fun t : ℝ ↦ ‖A (showalterMean A x₀ yδ t) - yδ‖) atTop
      (𝓝 ‖K.starProjection (A x₀ - yδ)‖) := by
  intro K
  obtain ⟨_, _, hw₁_mem, hnorm_sq⟩ := exp_smul_adjGram_decomp A (A x₀ - yδ)
  have hsm := tendsto_showalterMean_exact A.adjoint (x₀ := Kᗮ.starProjection (A x₀ - yδ))
    (x_dag := 0) (y := 0) (map_zero _) (by simpa only [sub_zero] using hw₁_mem)
  have hexp0 : Tendsto (fun t : ℝ ↦ ‖NormedSpace.exp (-t • (A ∘L A.adjoint))
      (Kᗮ.starProjection (A x₀ - yδ))‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ ‖showalterMean A.adjoint
        (Kᗮ.starProjection (A x₀ - yδ)) 0 t - 0‖ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hsm).pow 2
    exact h0.congr fun t ↦ by
      rw [showalterMean_exact_sub A.adjoint _ 0 (map_zero _) t, sub_zero,
        ContinuousLinearMap.gramOp_def, ContinuousLinearMap.adjoint_adjoint]
  have hlim := ((tendsto_const_nhds (x := ‖K.starProjection (A x₀ - yδ)‖ ^ 2)).add hexp0).sqrt
  have hlim' : Tendsto (fun t : ℝ ↦ ‖A (showalterMean A x₀ yδ t) - yδ‖) atTop
      (𝓝 √(‖K.starProjection (A x₀ - yδ)‖ ^ 2 + 0)) := hlim.congr fun t ↦ by
    rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _), ← apply_showalterMean_sub]
  simpa only [add_zero, Real.sqrt_sq (norm_nonneg _)] using hlim'

/-- Asymptotic limit `discrepancyMean A x₀ yδ τ δ t → ‖w₀‖ - τ * δ ≤ (1 - τ) * δ < 0`. -/
theorem tendsto_discrepancyMean_atTop {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y} (hy : A x_dag = y)
    {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ) (hinit : τ * δ < ‖A x₀ - yδ‖) :
    ∃ L ≤ (1 - τ) * δ, Tendsto (discrepancyMean A x₀ yδ τ δ) atTop (𝓝 L) := by
  let w₀ := (LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X)).starProjection (A x₀ - yδ)
  obtain ⟨hw₀_le, _⟩ := decomp_data_ker_adj_perp hy hτ hδ hyδ hinit
  have hfn : discrepancyMean A x₀ yδ τ δ =
      fun t ↦ ‖A (showalterMean A x₀ yδ t) - yδ‖ - τ * δ := by ext t; rw [discrepancyMean_def]
  exact ⟨‖w₀‖ - τ * δ, by linarith,
    hfn ▸ (tendsto_norm_exp_adjGram_sub_atTop A x₀ yδ).sub_const (τ * δ)⟩

/-- **Proposition 4(i)** for `χ₁`: positive existence and uniqueness of the
deterministic Morozov stopping time `stoppingTimeMean A x₀ yδ τ δ`. -/
theorem exists_unique_root_discrepancyMean {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y}
    (hy : A x_dag = y) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hinit : τ * δ < ‖A x₀ - yδ‖) :
    0 < stoppingTimeMean A x₀ yδ τ δ ∧
      discrepancyMean A x₀ yδ τ δ (stoppingTimeMean A x₀ yδ τ δ) = 0 ∧
      ∀ t ≥ 0, discrepancyMean A x₀ yδ τ δ t = 0 → t = stoppingTimeMean A x₀ yδ τ δ := by
  let χ := discrepancyMean A x₀ yδ τ δ
  let χ_nn : ℝ≥0 → ℝ := fun t ↦ χ (t : ℝ)
  have hanti : StrictAnti χ := strictAnti_discrepancyMean hy hτ hδ hyδ hinit
  obtain ⟨L, hL_le, hlim⟩ := tendsto_discrepancyMean_atTop hy hτ hδ hyδ hinit
  obtain ⟨t_hi, ht_hi_neg, ht_hi_pos⟩ := ((hlim.eventually (gt_mem_nhds
    (hL_le.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hτ) hδ)))).and
      (eventually_gt_atTop (0 : ℝ))).exists
  have h0_pos : 0 < χ_nn 0 := by
    change 0 < discrepancyMean A x₀ yδ τ δ ((0 : ℝ≥0) : ℝ)
    rw [NNReal.coe_zero, discrepancyMean_zero]; linarith
  have hnn := sInf_pos_root_of_continuous_nnreal
    ((continuous_discrepancyMean A x₀ yδ τ δ).comp NNReal.continuous_coe) h0_pos
    ⟨⟨t_hi, ht_hi_pos.le⟩, NNReal.coe_pos.mp ht_hi_pos, ht_hi_neg⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ χ t < 0}
  let Snn : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ χ_nn t < 0}
  have hst_eq : stoppingTimeMean A x₀ yδ τ δ = ((sInf Snn : ℝ≥0) : ℝ) := by
    rw [stoppingTimeMean_def]
    refine le_antisymm ?_ ?_
    · have h1 : Real.toNNReal (sInf S) ≤ sInf Snn :=
        le_csInf (α := ℝ≥0) ⟨⟨t_hi, ht_hi_pos.le⟩, NNReal.coe_pos.mp ht_hi_pos, ht_hi_neg⟩
          fun u hu ↦ Real.toNNReal_le_iff_le_coe.mpr
            (csInf_le ⟨0, fun _ (ht : _ ∈ S) ↦ ht.1.le⟩ ⟨NNReal.coe_pos.mpr hu.1, hu.2⟩)
      exact (Real.coe_toNNReal _ (Real.sInf_nonneg fun _ (ht : _ ∈ S) ↦ ht.1.le)).symm.trans_le
        (NNReal.coe_le_coe.mpr h1)
    · exact le_csInf ⟨t_hi, ht_hi_pos, ht_hi_neg⟩ fun t ht ↦ NNReal.coe_le_coe.mpr
        (csInf_le (OrderBot.bddBelow Snn)
          (show (⟨t, ht.1.le⟩ : ℝ≥0) ∈ Snn from ⟨NNReal.coe_pos.mp ht.1, ht.2⟩))
  rw [hst_eq]
  exact ⟨hnn.1, hnn.2, fun t _ ht0 ↦ hanti.injective (ht0.trans hnn.2.symm)⟩

private lemma continuous_modalSarVariance (lam_j : ℝ) {q_j : ℝ} (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) : Continuous (modalSarVariance lam_j q_j f) := by
  let c : ℝ := 2 * lam_j ^ 2
  have hfn : modalSarVariance lam_j q_j f = fun t : ℝ≥0 ↦
      Real.exp (-c * (t : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), q_j * Real.exp (c * s) * (f s) ^ 2 := by
    ext t; rw [modalSarVariance_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-c * (t : ℝ)) * Real.exp (c * s) =
        Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
    rw [← hexp]; ring
  rw [hfn]
  refine (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul ?_
  rw [continuous_iff_continuousAt]; intro t₀
  let T : ℝ := (t₀ : ℝ) + 1
  have hT_nn : 0 ≤ T := by positivity [t₀.coe_nonneg]
  let g : ℝ → ℝ := fun s ↦ q_j * Real.exp (c * s) * (f s) ^ 2
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 T)) :=
    ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (c * s)).aestronglyMeasurable).mul
      ((((isBoundedAuxFun_iff f).mp hf).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le) le_rfl)).pow 2)
  have hg_int : IntegrableOn g (Set.Ioc 0 T) volume := by
    refine (integrableOn_const (C := q_j * Real.exp (c * T) * (auxSupNorm f) ^ 2)
      (hs := measure_Ioc_lt_top.ne)).mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (fun _ hx ↦ (Set.mem_Ioc.mp hx).1.le)
        (ae_abs_le_auxSupNorm_Ici hf)] with s hs hfs
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Set.mem_Ioc.mp hs).2 (by positivity))) hq)
      (sq_abs (f s) ▸ pow_le_pow_left₀ (abs_nonneg _) hfs 2) (sq_nonneg _)
      (mul_nonneg hq (Real.exp_pos _).le)
  have hprim : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (Set.Icc 0 T) := by
    rw [← Set.uIcc_of_le hT_nn]; exact intervalIntegral.continuousOn_primitive_interval
      (by rwa [Set.uIcc_of_le hT_nn, integrableOn_Icc_iff_integrableOn_Ioc])
  exact (hprim.comp NNReal.continuous_coe.continuousOn (s := Set.Iio (t₀ + 1)) fun t ht ↦
    ⟨t.coe_nonneg, (NNReal.coe_lt_coe.mpr ht).le⟩).continuousAt
      (isOpen_Iio.mem_nhds (lt_add_of_pos_right t₀ zero_lt_one))

/-- Uniform norm bound
`‖lam_j ^ 2 * modalSarVariance lam_j q_j f t‖ ≤ (auxSupNorm f)^2 / 2 * q_j`. -/
theorem norm_sq_mul_modalSarVariance_le {lam_j q_j : ℝ} (hlam : 0 < lam_j) (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    ‖lam_j ^ 2 * modalSarVariance lam_j q_j f t‖ ≤ ((auxSupNorm f) ^ 2 / 2) * q_j := by
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (modalSarVariance_nonneg hq _ _ _))]
  exact (mul_le_mul_of_nonneg_left (modalSarVariance_le_div hlam hq hf t) (sq_nonneg _)).trans_eq
    (by field_simp [pow_ne_zero 2 hlam.ne'])

section PropositionFourMSE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}

/-- Modal variance expansion of `discrepancyMSE`. -/
theorem discrepancyMSE_eq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (τ δ : ℝ) :
    discrepancyMSE A x₀ yδ hβ u lam q f τ δ = fun t : ℝ≥0 ↦
      ‖A (showalterMean A x₀ yδ t) - yδ‖ ^ 2 +
        (∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t) - τ * δ ^ 2 := by
  ext t
  rw [discrepancyMSE_def, integral_norm_apply_sarMildSolutionL2_sub_sq hA hq htr x₀ yδ hβ hf]

/-- Continuity of `discrepancyMSE` on `ℝ≥0` when `IsBoundedAuxFun f`. -/
theorem continuous_discrepancyMSE {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ : X) (yδ : Y) (hβ : IsIndepBrownianFamily β P)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (τ δ : ℝ) :
    Continuous (discrepancyMSE A x₀ yδ hβ u lam q f τ δ) := by
  rw [discrepancyMSE_eq hA hq htr x₀ yδ hβ hf τ δ]
  have hdet : Continuous (fun t : ℝ≥0 ↦ ‖A (showalterMean A x₀ yδ (t : ℝ)) - yδ‖ ^ 2) :=
    (((continuous_discrepancyMean A x₀ yδ 0 0).comp NNReal.continuous_coe).congr fun t ↦ by
      change discrepancyMean A x₀ yδ 0 0 (t : ℝ) = _
      rw [discrepancyMean_def, zero_mul, sub_zero]).pow 2
  have htsum : Continuous
      (fun t : ℝ≥0 ↦ ∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t) :=
    continuous_tsum (fun j ↦ continuous_const.mul (continuous_modalSarVariance (lam j) (hq j) hf))
      ((summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr).mul_left
        ((auxSupNorm f) ^ 2 / 2))
      fun j t ↦ norm_sq_mul_modalSarVariance_le (hA.lam_pos j) (hq j) hf t
  exact (hdet.add htsum).sub continuous_const

/-- Asymptotic limit `discrepancyMSE ... t → ‖w₀‖² - τ * δ² ≤ (1 - τ) * δ² < 0`. -/
theorem tendsto_discrepancyMSE_atTop {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y yδ : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf0 : Tendsto f atTop (𝓝 0)) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hinit : τ * δ < ‖A x₀ - yδ‖) :
    ∃ L ≤ (1 - τ) * δ ^ 2, Tendsto (discrepancyMSE A x₀ yδ hβ u lam q f τ δ) atTop (𝓝 L) := by
  let w₀ := (LinearMap.ker (A.adjoint : Y →ₗ[ℝ] X)).starProjection (A x₀ - yδ)
  obtain ⟨hw₀_le, _⟩ := decomp_data_ker_adj_perp hy hτ hδ hyδ hinit
  have hdet : Tendsto (fun t : ℝ≥0 ↦ ‖A (showalterMean A x₀ yδ t) - yδ‖ ^ 2) atTop
      (𝓝 (‖w₀‖ ^ 2)) :=
    ((tendsto_norm_exp_adjGram_sub_atTop A x₀ yδ).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)).pow 2
  have hvar : Tendsto (fun t : ℝ≥0 ↦ ∑' j : ℕ, (lam j) ^ 2 * modalSarVariance (lam j) (q j) f t)
      atTop (𝓝 0) := by
    rw [← tsum_zero (α := ℝ)]
    exact tendsto_tsum_of_dominated_convergence
      ((summable_q_of_summableInvGramTrace hA.lam_pos hA.lam_antitone hq htr).mul_left
        ((auxSupNorm f) ^ 2 / 2))
      (fun j ↦ by simpa only [mul_zero] using
        (tendsto_modalSarVariance_atTop (hA.lam_pos j) (hq j) hf hf0).const_mul ((lam j) ^ 2))
      (Eventually.of_forall fun t j ↦ norm_sq_mul_modalSarVariance_le (hA.lam_pos j) (hq j) hf t)
  have hsq_le : ‖w₀‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₀_le 2
  refine ⟨‖w₀‖ ^ 2 - τ * δ ^ 2, by linarith, ?_⟩
  rw [discrepancyMSE_eq hA hq htr x₀ yδ hβ hf τ δ]
  simpa only [add_zero] using (hdet.add hvar).sub_const (τ * δ ^ 2)

/-- **Repaired Proposition 4(ii)** for `χ₂`: positive existence of
`stoppingTimeMSE` when `IsBoundedAuxFun f` and `Tendsto f atTop (𝓝 0)`. -/
theorem exists_root_discrepancyMSE {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y yδ : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hf0 : Tendsto f atTop (𝓝 0)) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hinit : τ * δ < ‖A x₀ - yδ‖) :
    0 < stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ ∧
      discrepancyMSE A x₀ yδ hβ u lam q f τ δ (stoppingTimeMSE A x₀ yδ hβ u lam q f τ δ) = 0 := by
  obtain ⟨L, hL_le, hlim⟩ := tendsto_discrepancyMSE_atTop hA hq htr hy hβ hf hf0 hτ hδ hyδ hinit
  obtain ⟨t_hi, ht_hi_neg, ht_hi_pos⟩ := ((hlim.eventually (gt_mem_nhds
    (hL_le.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hτ) (sq_pos_of_pos hδ))))).and
      (eventually_gt_atTop (0 : ℝ≥0))).exists
  have hχ0 : 0 < discrepancyMSE A x₀ yδ hβ u lam q f τ δ 0 := by
    rw [discrepancyMSE_zero]
    have hsq : (τ * δ) ^ 2 < ‖A x₀ - yδ‖ ^ 2 :=
      (sq_lt_sq₀ (mul_nonneg (by linarith) hδ.le) (norm_nonneg _)).mpr hinit
    nlinarith [sq_pos_of_pos hδ]
  exact sInf_pos_root_of_continuous_nnreal
    (continuous_discrepancyMSE hA hq htr x₀ yδ hβ hf τ δ) hχ0 ⟨t_hi, ht_hi_pos, ht_hi_neg⟩

/-- Uniqueness of the `stoppingTimeMSE` root when `f = 0`. -/
theorem unique_root_discrepancyMSE_zero {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam q : ℕ → ℝ} (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y yδ : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {τ δ : ℝ} (hτ : 1 < τ) (hδ : 0 < δ) (hyδ : ‖yδ - y‖ ≤ δ)
    (hinit : τ * δ < ‖A x₀ - yδ‖) :
    ∀ t : ℝ≥0, discrepancyMSE A x₀ yδ hβ u lam q (fun _ ↦ 0) τ δ t = 0 →
      t = stoppingTimeMSE A x₀ yδ hβ u lam q (fun _ ↦ 0) τ δ := by
  have hf0 : IsBoundedAuxFun (fun _ : ℝ ↦ 0) :=
    IsBoundedAuxFun.of_bound aestronglyMeasurable_const (M := 0) fun _ _ ↦ by simp
  have hχ_eq : ∀ t : ℝ≥0, discrepancyMSE A x₀ yδ hβ u lam q (fun _ ↦ 0) τ δ t =
      ‖NormedSpace.exp (-(t : ℝ) • (A ∘L A.adjoint)) (A x₀ - yδ)‖ ^ 2 - τ * δ ^ 2 := fun t ↦ by
    rw [discrepancyMSE_eq hA hq htr x₀ yδ hβ hf0 τ δ]
    dsimp only
    rw [apply_showalterMean_sub]
    have hv0 : ∀ j, modalSarVariance (lam j) (q j) (fun _ ↦ 0) t = 0 :=
      fun j ↦ by rw [modalSarVariance_def]; simp
    simp_rw [hv0, mul_zero, tsum_zero, add_zero]
  obtain ⟨_, _, hw₁_mem, hnorm_sq⟩ := exp_smul_adjGram_decomp A (A x₀ - yδ)
  obtain ⟨_, hw₁_ne⟩ := decomp_data_ker_adj_perp hy hτ hδ hyδ hinit
  have hsa := strictAnti_norm_exp_sq_adjGram A hw₁_mem hw₁_ne
  have hstrict : StrictAnti (discrepancyMSE A x₀ yδ hβ u lam q (fun _ ↦ 0) τ δ) := fun a b hab ↦ by
    rw [hχ_eq a, hχ_eq b, hnorm_sq (a : ℝ), hnorm_sq (b : ℝ)]
    linarith [hsa (NNReal.coe_lt_coe.mpr hab)]
  have hroot :=
    (exists_root_discrepancyMSE hA hq htr hy hβ hf0 tendsto_const_nhds hτ hδ hyδ hinit).2
  exact fun t ht ↦ hstrict.injective (ht.trans hroot.symm)

end PropositionFourMSE

end PropositionFour

section GreenDiscrepancyCounterexamples

/-- Residual norm of `greenOp` applied to a scalar multiple of mode `0`. -/
theorem greenOp_mode0_norm (c : ℝ) :
    ‖greenOp (c • greenSineLp 0) - 0‖ = |c| / Real.pi ^ 2 := by
  rw [sub_zero, map_smul, greenOp_greenSineLp 0, greenSingularVal_apply, smul_smul, norm_smul,
    orthonormal_greenSineLp.1 0, mul_one, norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)]
  push_cast; ring

/-- Action of `greenOp` on the deterministic Showalter flow starting at `c • greenSineLp 0`. -/
theorem greenOp_apply_showalterMean_mode0 (c t : ℝ) :
    greenOp (showalterMean greenOp (c • greenSineLp 0) 0 t) =
      (c * greenSingularVal 0 * Real.exp (-(greenSingularVal 0) ^ 2 * t)) • greenSineLp 0 := by
  have h1 := apply_showalterMean_sub greenOp (c • greenSineLp 0) 0 t
  have hgram : greenOp ∘L greenOp.adjoint = greenOp.gramOp := by
    rw [ContinuousLinearMap.gramOp_def, ← ContinuousLinearMap.star_eq_adjoint,
      isSelfAdjoint_greenOp.star_eq]
  rw [sub_zero, sub_zero, hgram] at h1
  rw [h1, map_smul, greenOp_greenSineLp 0, map_smul, map_smul,
    ← coe_greenKerPerpBasis_apply 0, exp_neg_smul_gramOp_apply_u isSingularBasis_greenOp t 0,
    coe_greenKerPerpBasis_apply 0, smul_smul, smul_smul]

/-- Squared residual norm of the Showalter mean starting at `c • greenSineLp 0`. -/
theorem norm_greenOp_showalterMean_mode0_sq (c t : ℝ) :
    ‖greenOp (showalterMean greenOp (c • greenSineLp 0) 0 t) - 0‖ ^ 2 =
      (c / Real.pi ^ 2) ^ 2 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * t) := by
  rw [sub_zero, greenOp_apply_showalterMean_mode0, norm_smul, orthonormal_greenSineLp.1 0,
    mul_one, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, ← Real.exp_nat_mul]
  have hc : c ^ 2 * (greenSingularVal 0) ^ 2 = (c / Real.pi ^ 2) ^ 2 := by
    rw [greenSingularVal_apply]; norm_num; ring
  rw [hc, show ((2 : ℕ) : ℝ) * (-(greenSingularVal 0) ^ 2 * t) =
    -2 * (greenSingularVal 0) ^ 2 * t by push_cast; ring]

/-- Lower bound on the Green residual stochastic variance series via mode `0`. -/
theorem greenOp_var_term0_le {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) {M : ℝ}
    (h0 : M ≤ (greenSingularVal 0) ^ 2 *
      modalSarVariance (greenSingularVal 0) (greenCovEigenval 0) f t) :
    M ≤ ∑' j : ℕ, (greenSingularVal j) ^ 2 *
      modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
  have hsum : Summable (fun j : ℕ ↦ (greenSingularVal j) ^ 2 *
      modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _)
      (modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ _ _))
      (fun j ↦ (norm_sq_mul_modalSarVariance_le (greenSingularVal_pos j)
        (greenCovEigenval_nonneg j) hf t).trans_eq'
        (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ _ _))))
      (summable_greenCovEigenval.mul_left ((auxSupNorm f) ^ 2 / 2))
  exact h0.trans (hsum.le_tsum 0 fun k _ ↦ mul_nonneg (sq_nonneg _)
    (modalSarVariance_nonneg (greenCovEigenval_nonneg k) _ _ _))

/-- **Literal disproof of Proposition 4(ii) for `χ₂`**: with `f ∈ I`
(`f(s) = 10 π² s / (1 + s)`), `discrepancyMSE` stays strictly positive for all `t ≥ 0` so the
root set is empty. -/
theorem exists_isIndexFunction_empty_discrepancyMSE :
    let _P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    ∃ (x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure) (f : ℝ → ℝ) (τ δ : ℝ),
      1 < τ ∧ 0 < δ ∧ τ * δ < ‖greenOp x₀ - 0‖ ∧
        IsIndexFunction f ∧ IsBoundedAuxFun f ∧
        (∀ t : ℝ≥0, 0 < discrepancyMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f τ δ t) ∧
        {t : ℝ≥0 | 0 < t ∧ discrepancyMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f τ δ t < 0} = ∅ := by
  intro _ hβ
  set c : ℝ := 10 * Real.pi ^ 2
  have hc_pos : 0 < c := by positivity [Real.pi_pos]
  let x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure := c • greenSineLp 0
  let f : ℝ → ℝ := fun s ↦ c * (s / (1 + s))
  have hf_idx : IsIndexFunction f := by
    rw [isIndexFunction_iff]
    refine ⟨fun s hs ↦ mul_pos hc_pos (div_pos hs (by linarith)),
      continuousOn_const.mul (continuousOn_id.div (continuousOn_const.add continuousOn_id)
        fun s hs ↦ by change 1 + s ≠ 0; linarith [Set.mem_Ioi.mp hs]),
      fun x hx y hy hxy ↦ mul_lt_mul_of_pos_left
        ((div_lt_div_iff₀ (by linarith [Set.mem_Ioi.mp hx])
          (by linarith [Set.mem_Ioi.mp hy])).mpr (by nlinarith)) hc_pos, ?_⟩
    have hf0 : ContinuousAt f 0 :=
      continuousAt_const.mul
        (continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num))
    simpa [f] using hf0.tendsto.mono_left nhdsWithin_le_nhds
  have hf_bd : IsBoundedAuxFun f :=
    IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi hf_idx.continuousOn)
      (M := c) fun s hs ↦ by
        rw [abs_mul, abs_of_pos hc_pos, abs_of_nonneg (div_nonneg hs (by linarith))]
        exact mul_le_of_le_one_right hc_pos.le ((div_le_one (by linarith)).mpr (by linarith))
  have hAx₀ : ‖greenOp x₀ - 0‖ = 10 := by
    rw [greenOp_mode0_norm, abs_of_pos hc_pos]; dsimp only [c]; field_simp [Real.pi_ne_zero]
  have hpos : ∀ t : ℝ≥0, 0 < discrepancyMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
      greenCovEigenval f 2 1 t := fun t ↦ by
    rw [discrepancyMSE_eq isSingularBasis_greenOp greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval x₀ 0 hβ hf_bd]
    rcases le_or_gt (t : ℝ) (1 + 1 / (greenSingularVal 0) ^ 2) with ht_le | ht_gt
    · have hdet : 100 * Real.exp (-3) ≤ ‖greenOp (showalterMean greenOp x₀ 0 t) - 0‖ ^ 2 := by
        rw [norm_greenOp_showalterMean_mode0_sq c (t : ℝ),
          show (c / Real.pi ^ 2) ^ 2 = 100 by dsimp [c]; field_simp [Real.pi_ne_zero]; norm_num]
        have hlam_sq : (greenSingularVal 0) ^ 2 = 1 / Real.pi ^ 4 := by
          rw [greenSingularVal_apply]; push_cast; ring
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hpi4 : (2 : ℝ) ≤ Real.pi ^ 4 := by nlinarith
        rw [hlam_sq, one_div_div] at ht_le
        rw [hlam_sq, show -2 * (1 / Real.pi ^ 4) * (t : ℝ) = -(2 * (t : ℝ) / Real.pi ^ 4) by ring]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have h2 : 2 * (t : ℝ) / Real.pi ^ 4 ≤ 3 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have hexp_inv : 1 / 27 < Real.exp (-3) := by
        have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have hexp3 : Real.exp 3 < 27 := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
          nlinarith [Real.exp_pos 1]
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 3) hexp3
      have hvar_nn : 0 ≤ ∑' j : ℕ, (greenSingularVal j) ^ 2 *
          modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t :=
        tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _)
          (modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ _ _)
      linarith
    · have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
        linarith
          [show (0 : ℝ) < 1 / (greenSingularVal 0) ^ 2 by positivity [greenSingularVal_pos 0]]
      have h0 := modalSarVariance_ge_const_interval (greenSingularVal_pos 0)
        (greenCovEigenval_nonneg 0) hf_bd (a := 1) (b := (t : ℝ)) (t := t) zero_le_one ht1 le_rfl
        (c_sq := (c / 2) ^ 2) fun s hs ↦ by
          have hs1 : (1 : ℝ) ≤ s := (Set.mem_Icc.mp hs).1
          have hs_le : c / 2 ≤ f s := by
            dsimp only [f]
            have hdiv : (1 : ℝ) / 2 ≤ s / (1 + s) :=
              (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
            exact (mul_le_mul_of_nonneg_left hdiv hc_pos.le).trans_eq' (by ring)
          nlinarith [sq_nonneg (f s - c / 2)]
      rw [sub_self, mul_zero, Real.exp_zero] at h0
      have hexp_le : Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - 1)) ≤ 1 / 2 := by
        have hmul : 1 ≤ (greenSingularVal 0) ^ 2 * ((t : ℝ) - 1) := by
          simpa [div_eq_mul_inv] using
            (div_le_iff₀' (sq_pos_of_pos (greenSingularVal_pos 0))).mp (by linarith)
        calc Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - 1))
            ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
          _ ≤ 3⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
          _ ≤ 1 / 2 := by norm_num
      have hterm0 : 25 / 4 ≤ (greenSingularVal 0) ^ 2 *
          modalSarVariance (greenSingularVal 0) (greenCovEigenval 0) f t := by
        have h1 : (greenSingularVal 0) ^ 2 * ((greenCovEigenval 0 * (c / 2) ^ 2 /
            (2 * (greenSingularVal 0) ^ 2)) * (1 - 1 / 2)) = 25 / 4 := by
          rw [greenCovEigenval_apply, greenSingularVal_apply]; dsimp only [c]
          push_cast; field_simp [Real.pi_ne_zero]; ring
        have h2 : (greenCovEigenval 0 * (c / 2) ^ 2 / (2 * (greenSingularVal 0) ^ 2)) *
            (1 - 1 / 2) ≤ (greenCovEigenval 0 * (c / 2) ^ 2 / (2 * (greenSingularVal 0) ^ 2)) *
            (1 - Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity [greenCovEigenval_pos 0])
        exact h1.symm.trans_le (mul_le_mul_of_nonneg_left (h2.trans h0) (sq_nonneg _))
      linarith [greenOp_var_term0_le hf_bd t hterm0,
        sq_nonneg ‖greenOp (showalterMean greenOp x₀ 0 t) - 0‖]
  refine ⟨x₀, f, 2, 1, by norm_num, by norm_num, by rw [hAx₀]; norm_num, hf_idx, hf_bd, hpos, ?_⟩
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _; exact (hpos t).not_gt

/-- **Disproof of uniqueness in Proposition 4(ii) for `χ₂`**: even under
`IsBoundedAuxFun f` and `Tendsto f atTop (𝓝 0)`, `discrepancyMSE` can have at least three
distinct positive roots `0 < r₁ < r₂ < r₃`. -/
theorem exists_not_unique_root_discrepancyMSE :
    let _P := Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    ∃ (x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure) (f : ℝ → ℝ) (τ δ : ℝ) (r₁ r₂ r₃ : ℝ≥0),
      1 < τ ∧ 0 < δ ∧ τ * δ < ‖greenOp x₀ - 0‖ ∧
        IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
        0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
        discrepancyMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f τ δ r₁ = 0 ∧
        discrepancyMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f τ δ r₂ = 0 ∧
        discrepancyMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
          greenCovEigenval f τ δ r₃ = 0 := by
  intro _ hβ
  let x₀ : MeasureTheory.Lp ℝ 2 unitIccMeasure := (Real.sqrt 5 * Real.pi ^ 2) • greenSineLp 0
  let t₁ : ℝ≥0 := ⟨Real.pi ^ 4, by positivity⟩
  let t₂ : ℝ≥0 := t₁ + 1
  have ht2_coe : (t₂ : ℝ) = (t₁ : ℝ) + 1 := by simp [t₂]
  let Δe : ℝ := Real.exp (-2 * (greenSingularVal 0) ^ 2 * (1 / 4)) -
    Real.exp (-2 * (greenSingularVal 0) ^ 2 * (3 / 4))
  have hΔe_pos : 0 < Δe := sub_pos.mpr (Real.exp_lt_exp.mpr
    (by nlinarith [sq_pos_of_pos (greenSingularVal_pos 0)]))
  let c₀ : ℝ := (greenSingularVal 0) ^ 2 * ((greenCovEigenval 0 * (1 / 4 * Real.exp (-1)) ^ 2 /
    (2 * (greenSingularVal 0) ^ 2)) * Δe)
  have hc₀_pos : 0 < c₀ := by positivity [greenSingularVal_pos 0, greenCovEigenval_pos 0]
  let M : ℝ := Real.sqrt (3 / c₀)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  let f : ℝ → ℝ := fun s ↦ M * max (s - (t₁ : ℝ)) 0 * Real.exp (-(s - (t₁ : ℝ)))
  have hf_cont : Continuous f :=
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)
  have hf_bd : IsBoundedAuxFun f :=
    IsBoundedAuxFun.of_bound (aestronglyMeasurable_Ici_of_continuousOn_Ioi hf_cont.continuousOn)
      (M := M) fun s _ ↦ by
        have hmul : max (s - (t₁ : ℝ)) 0 * Real.exp (-(s - (t₁ : ℝ))) ≤ 1 := by
          rcases le_or_gt (s - (t₁ : ℝ)) 0 with hs | hs
          · rw [max_eq_right hs, zero_mul]; norm_num
          · rw [max_eq_left hs.le, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            linarith [Real.add_one_le_exp (s - (t₁ : ℝ))]
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hM_nn (le_max_right _ _)) (Real.exp_pos _).le),
          mul_assoc]
        exact (mul_le_mul_of_nonneg_left hmul hM_nn).trans_eq (mul_one M)
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have hshift : Tendsto (fun s : ℝ ↦ s - (t₁ : ℝ)) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -(t₁ : ℝ)))).congr fun s ↦ by
        simp [sub_eq_add_neg]
    have hpow := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hshift).const_mul M
    rw [mul_zero] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (t₁ : ℝ)] with s hs
    dsimp only [f, Function.comp_apply]
    rw [pow_one, max_eq_left (sub_nonneg.mpr hs), mul_assoc]
  have hAx₀ : ‖greenOp x₀ - 0‖ = Real.sqrt 5 := by
    rw [greenOp_mode0_norm, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 5 * Real.pi ^ 2)]
    field_simp [Real.pi_ne_zero]
  have hAx₀_gt : 2 * 1 < ‖greenOp x₀ - 0‖ := by
    rw [hAx₀, mul_one]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  let χ : ℝ≥0 → ℝ := discrepancyMSE greenOp x₀ 0 hβ greenKerPerpBasis greenSingularVal
    greenCovEigenval f 2 1
  have hχ0 : 0 < χ 0 := by
    dsimp only [χ]; rw [discrepancyMSE_zero, hAx₀, Real.sq_sqrt (by norm_num)]; norm_num
  have hχ_t₁ : χ t₁ < 0 := by
    dsimp only [χ]
    rw [discrepancyMSE_eq isSingularBasis_greenOp greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval x₀ 0 hβ hf_bd]
    have hvar0 : ∀ j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t₁ = 0 :=
      fun j ↦ by
        rw [modalSarVariance_def]
        refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le t₁.coe_nonneg] at hs
        dsimp only [f]
        rw [max_eq_right (by linarith [hs.2] : s - (t₁ : ℝ) ≤ 0), mul_zero, zero_mul,
          zero_pow two_ne_zero, mul_zero]
    simp_rw [hvar0, mul_zero, tsum_zero, add_zero]
    rw [norm_greenOp_showalterMean_mode0_sq]
    have hdet : (Real.sqrt 5 * Real.pi ^ 2 / Real.pi ^ 2) ^ 2 *
        Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₁ : ℝ)) = 5 * Real.exp (-2) := by
      rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 Real.pi_ne_zero), Real.sq_sqrt (by norm_num),
        greenSingularVal_apply, show (t₁ : ℝ) = Real.pi ^ 4 by rfl]
      push_cast; field_simp [Real.pi_ne_zero]; ring
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h4).trans_eq (by norm_num)
    rw [hdet]; linarith
  have hχ_t₂ : 0 < χ t₂ := by
    dsimp only [χ]
    rw [discrepancyMSE_eq isSingularBasis_greenOp greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval x₀ 0 hβ hf_bd]
    have hle_var := modalSarVariance_ge_const_interval (greenSingularVal_pos 0)
      (greenCovEigenval_nonneg 0) hf_bd (a := (t₁ : ℝ) + 1 / 4) (b := (t₁ : ℝ) + 3 / 4)
      (t := t₂) (by linarith [t₁.coe_nonneg]) (by linarith) (by rw [ht2_coe]; linarith)
      (c_sq := (M * (1 / 4 * Real.exp (-1))) ^ 2) fun s hs ↦ by
        have hf_ge : M * (1 / 4 * Real.exp (-1)) ≤ f s := by
          dsimp only [f]; rw [max_eq_left (by linarith [hs.1]), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hs.1])
            (Real.exp_le_exp.mpr (by linarith [hs.2])) (Real.exp_pos _).le (by linarith [hs.1]))
            hM_nn
        exact pow_le_pow_left₀ (by positivity) hf_ge 2
    rw [show (t₂ : ℝ) - ((t₁ : ℝ) + 3 / 4) = 1 / 4 by rw [ht2_coe]; ring,
      show (t₂ : ℝ) - ((t₁ : ℝ) + 1 / 4) = 3 / 4 by rw [ht2_coe]; ring] at hle_var
    have hM2 : M ^ 2 * c₀ = 3 := by
      dsimp only [M]; rw [Real.sq_sqrt (div_nonneg (by norm_num) hc₀_pos.le)]
      field_simp [hc₀_pos.ne']
    have hterm0 : 3 ≤ (greenSingularVal 0) ^ 2 *
        modalSarVariance (greenSingularVal 0) (greenCovEigenval 0) f t₂ :=
      hM2.symm.trans_le ((show M ^ 2 * c₀ = (greenSingularVal 0) ^ 2 *
          ((greenCovEigenval 0 * (M * (1 / 4 * Real.exp (-1))) ^ 2 /
            (2 * (greenSingularVal 0) ^ 2)) * Δe) by dsimp [c₀, Δe]; ring).trans_le
        (mul_le_mul_of_nonneg_left hle_var (sq_nonneg _)))
    linarith [greenOp_var_term0_le hf_bd t₂ hterm0,
      sq_nonneg ‖greenOp (showalterMean greenOp x₀ 0 t₂) - 0‖]
  obtain ⟨L_lim, hL_le, hlim⟩ := tendsto_discrepancyMSE_atTop isSingularBasis_greenOp
    greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval (x_dag := 0) (y := 0)
    (map_zero _) hβ hf_bd hf_tend (by norm_num : (1 : ℝ) < 2) one_pos (by simp) hAx₀_gt
  obtain ⟨t₃, ht₃_neg, ht₃_gt⟩ :=
    ((hlim.eventually (gt_mem_nhds (by linarith : L_lim < -1 / 2))).and
      (eventually_gt_atTop t₂)).exists
  have hcont_r : Continuous (fun u : ℝ ↦ χ u.toNNReal) :=
    (continuous_discrepancyMSE isSingularBasis_greenOp greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval x₀ 0 hβ hf_bd 2 1).comp continuous_real_toNNReal
  have ht1_pos : 0 < (t₁ : ℝ) := by
    rw [show (t₁ : ℝ) = Real.pi ^ 4 by rfl]; exact pow_pos Real.pi_pos 4
  have ht12 : (t₁ : ℝ) < (t₂ : ℝ) := by rw [ht2_coe]; linarith
  obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := intermediate_value_Ioo' ht1_pos.le hcont_r.continuousOn
    ⟨by simpa only [Real.toNNReal_coe] using hχ_t₁, by simpa only [Real.toNNReal_zero] using hχ0⟩
  obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := intermediate_value_Ioo ht12.le hcont_r.continuousOn
    ⟨by simpa only [Real.toNNReal_coe] using hχ_t₁, by simpa only [Real.toNNReal_coe] using hχ_t₂⟩
  obtain ⟨u₃, hu₃_mem, hu₃_eq⟩ := intermediate_value_Ioo' (NNReal.coe_lt_coe.mpr ht₃_gt).le
    hcont_r.continuousOn ⟨by simpa only [Real.toNNReal_coe] using (by linarith : χ t₃ < 0),
      by simpa only [Real.toNNReal_coe] using hχ_t₂⟩
  refine ⟨x₀, f, 2, 1, u₁.toNNReal, u₂.toNNReal, u₃.toNNReal, by norm_num, one_pos, hAx₀_gt,
    hf_bd, hf_tend, Real.toNNReal_pos.mpr hu₁_mem.1, ?_, ?_, hu₁_eq, hu₂_eq, hu₃_eq⟩
  · exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hu₁_mem.1.le,
      Real.coe_toNNReal _ (t₁.coe_nonneg.trans hu₂_mem.1.le)]; exact hu₁_mem.2.trans hu₂_mem.1)
  · exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ (t₁.coe_nonneg.trans hu₂_mem.1.le),
      Real.coe_toNNReal _ (t₂.coe_nonneg.trans hu₃_mem.1.le)]; exact hu₂_mem.2.trans hu₃_mem.1)

end GreenDiscrepancyCounterexamples

/-! ### 3. Theorem 3: Sound Deterministic Rate & Refutations -/

section TheoremThreePosteriori

/-- Contraction bound `‖exp (-t • (A ∘L A.adjoint))‖ ≤ 1` for `t ≥ 0`. -/
theorem opNorm_exp_neg_smul_adjGram_le_one {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (-t • (A ∘L A.adjoint))‖ ≤ 1 := by
  have hB : A ∘L A.adjoint = A.adjoint.gramOp := by
    rw [ContinuousLinearMap.gramOp_def, ContinuousLinearMap.adjoint_adjoint]
  have hsa : IsSelfAdjoint (-t • A.adjoint.gramOp) :=
    isSelfAdjoint_smul_real A.adjoint.isSelfAdjoint_gramOp (-t)
  rw [hB, ← CFC.real_exp_eq_normedSpace_exp hsa, ← cfc_comp_smul (-t) Real.exp A.adjoint.gramOp
    Real.continuous_exp.continuousOn A.adjoint.isSelfAdjoint_gramOp]
  refine norm_cfc_le zero_le_one fun s hs ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (spectrum_nonneg_of_nonneg A.adjoint.nonneg_gramOp hs)

/-- Intertwining identity `A (exp (c • A* A) x) = exp (c • A A*) (A x)`. -/
theorem apply_exp_smul_gramOp_local {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (c : ℝ) (x : X) :
    A (NormedSpace.exp (c • A.gramOp) x) = NormedSpace.exp (c • (A ∘L A.adjoint)) (A x) := by
  let a : X →L[ℝ] X := c • A.gramOp
  let b : Y →L[ℝ] Y := c • (A ∘L A.adjoint)
  have ha : IsSelfAdjoint a := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp c
  have hb : IsSelfAdjoint b := by
    dsimp [b]; rw [show A ∘L A.adjoint = A.adjoint.gramOp by
      rw [ContinuousLinearMap.gramOp_def, ContinuousLinearMap.adjoint_adjoint]]
    exact isSelfAdjoint_smul_real A.adjoint.isSelfAdjoint_gramOp c
  have hinter : A ∘L a = b ∘L A := by ext z; simp [a, b, ContinuousLinearMap.gramOp_apply]
  have hcfc := A.comp_cfc_eq_cfc_comp hinter (by rwa [ha.star_eq, hb.star_eq]) Real.exp
    Real.continuous_exp.continuousOn Real.continuous_exp.continuousOn ha hb
  rw [CFC.real_exp_eq_normedSpace_exp ha, CFC.real_exp_eq_normedSpace_exp hb] at hcfc
  exact DFunLike.congr_fun hcfc x

/-- Two-sided residual norm bounds `(τ - 1) δ ≤ ‖A exp(-t A* A)(x₀ - x†)‖ ≤ (τ + 1) δ`. -/
theorem showalterMean_residual_bounds {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {x₀ x_dag : X} {y yδ : Y} (hy : A x_dag = y) {τ δ t : ℝ}
    (ht : 0 ≤ t) (hyδ : ‖yδ - y‖ ≤ δ) (hres : ‖A (showalterMean A x₀ yδ t) - yδ‖ = τ * δ) :
    (τ - 1) * δ ≤ ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ ∧
      ‖A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag))‖ ≤ (τ + 1) * δ := by
  have hsplit : A (showalterMean A x₀ yδ t) - yδ =
      A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)) +
        NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ) := by
    rw [apply_showalterMean_sub,
      show A x₀ - yδ = A (x₀ - x_dag) + (y - yδ) by rw [map_sub, hy]; abel,
      map_add, apply_exp_smul_gramOp_local]
  have hnoise_le : ‖NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ)‖ ≤ δ :=
    ((NormedSpace.exp (-t • (A ∘L A.adjoint))).le_opNorm (y - yδ)).trans
      ((mul_le_of_le_one_left (norm_nonneg _)
        (opNorm_exp_neg_smul_adjGram_le_one A ht)).trans ((norm_sub_rev y yδ).symm ▸ hyδ))
  have h1 := norm_add_le (A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)))
    (NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ))
  have h2 := norm_add_le (A (showalterMean A x₀ yδ t) - yδ)
    (-NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ))
  have hAz_eq : A (NormedSpace.exp (-t • A.gramOp) (x₀ - x_dag)) =
      (A (showalterMean A x₀ yδ t) - yδ) +
        (-NormedSpace.exp (-t • (A ∘L A.adjoint)) (y - yδ)) := by rw [hsplit]; abel
  rw [← hsplit, hres] at h1
  rw [← hAz_eq, hres, norm_neg] at h2
  exact ⟨by linarith, by linarith⟩

/-- Range vectors `cfc (indexZeroExt φ) A.gramOp v` lie in `(ker A)ᗮ`. -/
theorem cfc_indexZeroExt_mem_ker_perp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] Y) {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) (v : X) :
    cfc (indexZeroExt φ) A.gramOp v ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro z hz
  have hgz : A.gramOp z = (0 : ℝ) • z := by
    rw [zero_smul]; exact LinearMap.mem_ker.mp (A.ker_gramOp.symm ▸ hz)
  have hcz : cfc (indexZeroExt φ) A.gramOp z = 0 := by
    rw [cfc_apply_eigenvector_local A.isSelfAdjoint_gramOp hgz (continuous_indexZeroExt hφ),
      indexZeroExt_zero, zero_smul]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    (cfc_predicate (indexZeroExt φ) A.gramOp).star_eq, hcz, inner_zero_left]

/-- Singular modal inner product of `exp (-t • A* A) (φ(A* A) w)` against `u j`. -/
theorem exp_smul_gramOp_cfc_inner_u {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {φ : ℝ → ℝ} (hφ : IsIndexFunction φ)
    (t : ℝ) (w : X) (j : ℕ) :
    ⟪NormedSpace.exp (-t • A.gramOp) (cfc (indexZeroExt φ) A.gramOp w), (u j : X)⟫_ℝ =
      Real.exp (-(lam j) ^ 2 * t) * φ ((lam j) ^ 2) * ⟪w, (u j : X)⟫_ℝ := by
  have hsa1 := isSelfAdjoint_smul_real A.isSelfAdjoint_gramOp (-t)
  have hadj1 : (NormedSpace.exp (-t • A.gramOp)).adjoint = NormedSpace.exp (-t • A.gramOp) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← CFC.real_exp_eq_normedSpace_exp hsa1]
    exact (cfc_predicate Real.exp (-t • A.gramOp)).star_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj1, exp_neg_smul_gramOp_apply_u hA t j,
    real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, (cfc_predicate (indexZeroExt φ) A.gramOp).star_eq,
    cfc_gramOp_apply_u hA (continuous_indexZeroExt hφ) j,
    indexZeroExt_of_pos φ (sq_pos_of_pos (hA.lam_pos j)), real_inner_smul_right]
  ring

/-- Bessel's inequality `∑' j, ⟪w, u j⟫^2 ≤ ‖w‖^2` along `(ker A)ᗮ`. -/
theorem summable_tsum_inner_u_sq_le {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X →L[ℝ] Y) (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (w : X) :
    Summable (fun j ↦ ⟪w, (u j : X)⟫_ℝ ^ 2) ∧ (∑' j, ⟪w, (u j : X)⟫_ℝ ^ 2) ≤ ‖w‖ ^ 2 := by
  let K := LinearMap.ker (A : X →ₗ[ℝ] Y)
  have hinner : ∀ j, ⟪w, (u j : X)⟫_ℝ ^ 2 = ⟪Kᗮ.starProjection w, (u j : X)⟫_ℝ ^ 2 := fun j ↦ by
    have h0 : ⟪K.starProjection w, (u j : X)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (u j).2 _ (K.starProjection_apply_mem w)
    conv_lhs =>
      rw [← K.starProjection_add_starProjection_orthogonal w, inner_add_left, h0, zero_add]
  refine ⟨(hasSum_inner_u_sq_of_mem_ker_perp u (Kᗮ.starProjection_apply_mem w)).summable.congr
      fun j ↦ (hinner j).symm, ?_⟩
  rw [tsum_congr hinner, tsum_inner_u_sq_of_mem_ker_perp u (Kᗮ.starProjection_apply_mem w)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Kᗮ.norm_starProjection_apply_le w) 2

/-- Sound deterministic qualification inequality (Eq. (45), lines 501–505):
under `HasSourceCondition A x₀ x_dag (holderIndex p) ρ` (`p > 0`), the deterministic Morozov
stopping time satisfies `stoppingTimeMean A x₀ yδ τ δ ≤ C * δ ^ (-2 / (2 * p + 1))`. -/
theorem stoppingTimeMean_le_holder {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {p ρ : ℝ} (hp : 0 < p) (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ)
    {τ : ℝ} (hτ : 1 < τ) :
    ∃ C > 0, ∀ {yδ : Y} {δ : ℝ}, 0 < δ → ‖yδ - y‖ ≤ δ → τ * δ < ‖A x₀ - yδ‖ →
      stoppingTimeMean A x₀ yδ τ δ ≤ C * δ ^ (-2 / (2 * p + 1)) := by
  obtain ⟨w, hw_norm, hxw⟩ := (hasSourceCondition_def _ _ _ _ _).mp hsrc
  have hρ_nn : 0 ≤ ρ := (norm_nonneg w).trans hw_norm
  let C₁ : ℝ := ((p + 1 / 2) / (Real.exp 1 * 1)) ^ (p + 1 / 2)
  have hconst :=
    inSourceClassConst_holderIndex (p := p + 1 / 2) (by linarith) zero_lt_one (‖A‖ ^ 2)
  have hC₁_pos : 0 < C₁ := hconst.const_pos
  have h2p1_pos : 0 < 2 * p + 1 := by linarith
  refine ⟨((C₁ * ρ + 1) / (τ - 1)) ^ (2 / (2 * p + 1)), by positivity,
    fun {yδ δ} hδ hyδ hinit ↦ ?_⟩
  obtain ⟨ht_pos, hroot, _⟩ := exists_unique_root_discrepancyMean hy hτ hδ hyδ hinit
  set tStar := stoppingTimeMean A x₀ yδ τ δ
  obtain ⟨hAw_lb, -⟩ := showalterMean_residual_bounds (x₀ := x₀) (τ := τ) hy ht_pos.le hyδ
    (by rw [discrepancyMean_def] at hroot; exact eq_of_sub_eq_zero hroot)
  obtain ⟨hw_sum, hw_tsum'⟩ := summable_tsum_inner_u_sq_le A u w
  have hw_tsum : (∑' j, ⟪w, (u j : X)⟫_ℝ ^ 2) ≤ ρ ^ 2 :=
    hw_tsum'.trans (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2)
  have hA_sq : ‖A (NormedSpace.exp (-tStar • A.gramOp) (x₀ - x_dag))‖ ^ 2 ≤
      (C₁ * ρ * tStar ^ (-(p + 1 / 2))) ^ 2 := by
    rw [← tsum_norm_apply_sq hA]
    have hterm : ∀ j, (lam j) ^ 2 * ⟪NormedSpace.exp (-tStar • A.gramOp) (x₀ - x_dag),
        (u j : X)⟫_ℝ ^ 2 ≤ (C₁ * tStar ^ (-(p + 1 / 2))) ^ 2 * ⟪w, (u j : X)⟫_ℝ ^ 2 := fun j ↦ by
      rw [hxw, exp_smul_gramOp_cfc_inner_u hA (isIndexFunction_holderIndex hp) tStar w j]
      have hlam_pos := hA.lam_pos j
      have hlam_le : (lam j) ^ 2 ≤ ‖A‖ ^ 2 := by
        rw [← lam_zero_eq_opNorm hA]
        exact pow_le_pow_left₀ hlam_pos.le (hA.lam_antitone (Nat.zero_le j)) 2
      have hxp := hconst.exp_neg_mul_indexZeroExt_le_of_sigma_le_one le_rfl
        ⟨sq_nonneg _, hlam_le⟩ ht_pos
      rw [indexZeroExt_of_pos _ (sq_pos_of_pos hlam_pos),
        holderIndex_of_pos _ (sq_pos_of_pos hlam_pos),
        holderIndex_of_pos _ (inv_pos.mpr ht_pos), Real.inv_rpow ht_pos.le,
        ← Real.rpow_neg ht_pos.le] at hxp
      rw [show (lam j) ^ 2 * (Real.exp (-(lam j) ^ 2 * tStar) *
          holderIndex p ((lam j) ^ 2) * ⟪w, (u j : X)⟫_ℝ) ^ 2 =
          (Real.exp (-(lam j) ^ 2 * tStar) * ((lam j) ^ 2) ^ (p + 1 / 2)) ^ 2 *
            ⟪w, (u j : X)⟫_ℝ ^ 2 by
        rw [holderIndex_of_pos p (sq_pos_of_pos hlam_pos), Real.rpow_add (sq_pos_of_pos hlam_pos),
          show ((lam j) ^ 2) ^ (1 / 2 : ℝ) = lam j by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hlam_pos.le]]; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxp 2) (sq_nonneg _)
    exact (Summable.tsum_le_tsum hterm (summable_norm_apply_sq hA _)
      (hw_sum.mul_left _)).trans (by
        rw [tsum_mul_left]
        exact (mul_le_mul_of_nonneg_left hw_tsum (sq_nonneg _)).trans_eq (by ring))
  have hAw_ub := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hA_sq
  have hδ_le : (τ - 1) * δ ≤ (C₁ * ρ + 1) * tStar ^ (-(p + 1 / 2)) :=
    hAw_lb.trans (hAw_ub.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht_pos.le _)))
  have ht_rpow_le : tStar ^ ((2 * p + 1) / 2) ≤ (C₁ * ρ + 1) / ((τ - 1) * δ) := by
    rw [show ((2 * p + 1) / 2 : ℝ) = p + 1 / 2 by ring, le_div_iff₀ (by positivity [hτ, hδ])]
    have hmul := mul_le_mul_of_nonneg_right hδ_le (Real.rpow_pos_of_pos ht_pos (p + 1 / 2)).le
    conv_rhs at hmul =>
      rw [mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith
  calc tStar = (tStar ^ ((2 * p + 1) / 2)) ^ (2 / (2 * p + 1)) := by
        rw [← Real.rpow_mul ht_pos.le,
          show ((2 * p + 1) / 2) * (2 / (2 * p + 1)) = 1 by field_simp [h2p1_pos.ne'],
          Real.rpow_one]
    _ ≤ ((C₁ * ρ + 1) / ((τ - 1) * δ)) ^ (2 / (2 * p + 1)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) ht_rpow_le (by positivity)
    _ = ((C₁ * ρ + 1) / (τ - 1)) ^ (2 / (2 * p + 1)) * δ ^ (-2 / (2 * p + 1)) := by
        rw [show (C₁ * ρ + 1) / ((τ - 1) * δ) = ((C₁ * ρ + 1) / (τ - 1)) * δ⁻¹ by field_simp,
          Real.mul_rpow (by positivity) (inv_nonneg.mpr hδ.le), Real.inv_rpow hδ.le,
          ← Real.rpow_neg hδ.le, show -(2 / (2 * p + 1)) = -2 / (2 * p + 1) by ring]

/-- Unconditional deterministic Showalter Morozov convergence rate (Theorem 3(i),
Eqs. (33), (35)–(45)): `O(δ ^ (4p / (2p + 1)))`. -/
theorem norm_showalterMean_stoppingTimeMean_sub_sq_le_holder {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : X →L[ℝ] Y} {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y}
    {lam : ℕ → ℝ} (hA : IsSingularBasis A u v lam) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    {p ρ : ℝ} (hp : 0 < p) (hsrc : HasSourceCondition A x₀ x_dag (holderIndex p) ρ)
    {τ : ℝ} (hτ : 1 < τ) :
    ∃ C > 0, ∀ {yδ : Y} {δ : ℝ}, 0 < δ → ‖yδ - y‖ ≤ δ → τ * δ < ‖A x₀ - yδ‖ →
      ‖showalterMean A x₀ yδ (stoppingTimeMean A x₀ yδ τ δ) - x_dag‖ ^ 2 ≤
        C * δ ^ (4 * p / (2 * p + 1)) := by
  obtain ⟨w, hw_norm, hxw⟩ := (hasSourceCondition_def _ _ _ _ _).mp hsrc
  have hρ_nn : 0 ≤ ρ := (norm_nonneg w).trans hw_norm
  obtain ⟨C_t, hCt_pos, ht_le⟩ := stoppingTimeMean_le_holder hA hy hp hsrc hτ
  have h2p1_pos : 0 < 2 * p + 1 := by linarith
  refine ⟨2 * ((τ + 1) ^ (4 * p / (2 * p + 1)) * ρ ^ (2 / (2 * p + 1)) +
      vainikkoConst ^ 2 * C_t) + 1, by positivity, fun {yδ δ} hδ hyδ hinit ↦ ?_⟩
  set tStar := stoppingTimeMean A x₀ yδ τ δ
  obtain ⟨ht_pos, hroot, _⟩ := exists_unique_root_discrepancyMean hy hτ hδ hyδ hinit
  let z : X := NormedSpace.exp (-tStar • A.gramOp) (x₀ - x_dag)
  obtain ⟨-, hAz_le⟩ := showalterMean_residual_bounds (x₀ := x₀) (τ := τ) hy ht_pos.le hyδ
    (by rw [discrepancyMean_def] at hroot; exact eq_of_sub_eq_zero hroot)
  have hz_mem : z ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u₀ hu₀
    have h_perp : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ :=
      hxw ▸ cfc_indexZeroExt_mem_ker_perp A (isIndexFunction_holderIndex hp) w
    dsimp only [z]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_exp_smul A.isSelfAdjoint_gramOp (-tStar)).star_eq,
      exp_smul_ker_eq_self A.isSelfAdjoint_gramOp
        (LinearMap.mem_ker.mp (A.ker_gramOp.symm ▸ hu₀)) (-tStar)]
    exact (Submodule.mem_orthogonal _ _).mp h_perp u₀ hu₀
  let a : ℕ → ℝ := fun j ↦ Real.exp (-(lam j) ^ 2 * tStar) * ⟪w, (u j : X)⟫_ℝ
  have hz_terms : ∀ j, ⟪z, (u j : X)⟫_ℝ ^ 2 = ((lam j) ^ 2) ^ (2 * p) * (a j) ^ 2 := fun j ↦ by
    dsimp only [z, a]
    rw [hxw, exp_smul_gramOp_cfc_inner_u hA (isIndexFunction_holderIndex hp) tStar w j,
      holderIndex_of_pos p (sq_pos_of_pos (hA.lam_pos j)), mul_pow, mul_pow,
      ← Real.rpow_natCast (((lam j) ^ 2) ^ p) 2, ← Real.rpow_mul (sq_nonneg _),
      show p * ((2 : ℕ) : ℝ) = 2 * p by ring]
    ring
  have hAz_terms : ∀ j, (lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 =
      ((lam j) ^ 2) ^ (2 * p + 1) * (a j) ^ 2 := fun j ↦ by
    rw [hz_terms j, Real.rpow_add (sq_pos_of_pos (hA.lam_pos j)), Real.rpow_one]; ring
  obtain ⟨hw_sum, hw_tsum'⟩ := summable_tsum_inner_u_sq_le A u w
  have ha_le_w : ∀ j, (a j) ^ 2 ≤ ⟪w, (u j : X)⟫_ℝ ^ 2 := fun j ↦
    (mul_pow _ _ 2).trans_le (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [ht_pos.le]))))
  have ha_sum : Summable (fun j ↦ (a j) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) ha_le_w hw_sum
  have ha_tsum : (∑' j, (a j) ^ 2) ≤ ρ ^ 2 :=
    (Summable.tsum_le_tsum ha_le_w ha_sum hw_sum).trans
      (hw_tsum'.trans (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2))
  set S₁ : ℝ := ‖A z‖ ^ 2
  set S₂ : ℝ := ∑' j, (a j) ^ 2
  have hz_sq_le : ‖z‖ ^ 2 ≤ S₁ ^ (2 * p / (2 * p + 1)) * S₂ ^ (1 / (2 * p + 1)) := by
    rw [← tsum_inner_u_sq_of_mem_ker_perp u hz_mem]
    have hsum_z := summable_inner_u_sq_of_mem_ker_perp u hz_mem
    have hsum_Az := summable_norm_apply_sq hA z
    have hzero_case : (∀ j, a j = 0) → (∑' j, ⟪z, (u j : X)⟫_ℝ ^ 2) ≤
        S₁ ^ (2 * p / (2 * p + 1)) * S₂ ^ (1 / (2 * p + 1)) := fun ha0 ↦ by
      simp_rw [hz_terms, ha0, zero_pow two_ne_zero, mul_zero, tsum_zero]
      exact mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _)
    rcases (sq_nonneg ‖A z‖).eq_or_lt with hS1 | hS1_pos
    · refine hzero_case fun j ↦ ?_
      have hterm0 : (lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 = 0 :=
        le_antisymm (by
          have hle := hsum_Az.le_tsum j fun _ _ ↦ by positivity
          rwa [tsum_norm_apply_sq hA z, ← hS1] at hle) (by positivity)
      rw [hAz_terms j, mul_eq_zero] at hterm0
      exact sq_eq_zero_iff.mp (hterm0.resolve_left
        (Real.rpow_pos_of_pos (sq_pos_of_pos (hA.lam_pos j)) _).ne')
    rcases (tsum_nonneg (fun j ↦ sq_nonneg (a j))).eq_or_lt with hS2 | hS2_pos
    · exact hzero_case fun j ↦ sq_eq_zero_iff.mp (le_antisymm
        ((ha_sum.le_tsum j fun _ _ ↦ sq_nonneg _).trans_eq hS2.symm) (sq_nonneg _))
    have hsum1 : 2 * p / (2 * p + 1) + 1 / (2 * p + 1) = 1 := by field_simp [h2p1_pos.ne']
    set D : ℝ := S₁ ^ (2 * p / (2 * p + 1)) * S₂ ^ (1 / (2 * p + 1))
    have hD_pos : 0 < D :=
      mul_pos (Real.rpow_pos_of_pos hS1_pos _) (Real.rpow_pos_of_pos hS2_pos _)
    have hpt : ∀ j : ℕ, ⟪z, (u j : X)⟫_ℝ ^ 2 / D ≤
        (2 * p / (2 * p + 1)) * ((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 / S₁) +
          (1 / (2 * p + 1)) * ((a j) ^ 2 / S₂) := fun j ↦ by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
        (p₁ := ((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2) / S₁) (p₂ := (a j) ^ 2 / S₂)
        (div_nonneg (by positivity) hS1_pos.le) (div_nonneg (sq_nonneg _) hS2_pos.le) hsum1
      have hlam_pos := sq_pos_of_pos (hA.lam_pos j)
      have ha_eq : (((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2) / S₁) ^ (2 * p / (2 * p + 1)) *
          ((a j) ^ 2 / S₂) ^ (1 / (2 * p + 1)) = ⟪z, (u j : X)⟫_ℝ ^ 2 / D := by
        rw [hAz_terms j, Real.div_rpow (by positivity) hS1_pos.le,
          Real.div_rpow (sq_nonneg _) hS2_pos.le,
          Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _) (sq_nonneg _),
          ← Real.rpow_mul hlam_pos.le,
          show (2 * p + 1) * (2 * p / (2 * p + 1)) = 2 * p by field_simp [h2p1_pos.ne'],
          hz_terms j]
        have heq_a : ((a j) ^ 2) ^ (2 * p / (2 * p + 1)) * ((a j) ^ 2) ^ (1 / (2 * p + 1)) =
            (a j) ^ 2 := by
          rw [← Real.rpow_add' (sq_nonneg _) (by positivity), hsum1, Real.rpow_one]
        conv_rhs => dsimp only [D]; rw [← heq_a]
        ring
      exact ha_eq ▸ hgm
    have h1 : Summable fun j ↦
        (2 * p / (2 * p + 1)) * ((lam j) ^ 2 * ⟪z, (u j : X)⟫_ℝ ^ 2 / S₁) :=
      (hsum_Az.div_const S₁).mul_left _
    have h2 : Summable fun j ↦ (1 / (2 * p + 1)) * ((a j) ^ 2 / S₂) :=
      (ha_sum.div_const S₂).mul_left _
    refine (div_le_one hD_pos).mp ?_
    rw [← tsum_div_const]
    refine (Summable.tsum_le_tsum hpt (hsum_z.div_const D) (h1.add h2)).trans_eq ?_
    rw [Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const,
      tsum_norm_apply_sq hA z, div_self hS1_pos.ne', div_self hS2_pos.ne', mul_one, mul_one, hsum1]
  have hS1_le : S₁ ^ (2 * p / (2 * p + 1)) ≤
      (τ + 1) ^ (4 * p / (2 * p + 1)) * δ ^ (4 * p / (2 * p + 1)) := by
    refine (Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hAz_le 2)
      (by positivity : 0 ≤ 2 * p / (2 * p + 1))).trans_eq ?_
    rw [← Real.rpow_natCast ((τ + 1) * δ) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (2 * p / (2 * p + 1)) = 4 * p / (2 * p + 1) by ring,
      Real.mul_rpow (by positivity) hδ.le]
  have hS2_le : S₂ ^ (1 / (2 * p + 1)) ≤ ρ ^ (2 / (2 * p + 1)) := by
    refine (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ sq_nonneg _) ha_tsum
      (by positivity : 0 ≤ 1 / (2 * p + 1))).trans_eq ?_
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ_nn]; congr 1; push_cast; ring
  have hz_bound : ‖z‖ ^ 2 ≤
      (τ + 1) ^ (4 * p / (2 * p + 1)) * ρ ^ (2 / (2 * p + 1)) * δ ^ (4 * p / (2 * p + 1)) :=
    hz_sq_le.trans ((mul_le_mul hS1_le hS2_le (Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _)
      (by positivity)).trans_eq (by ring))
  have hnoise_sq : (vainikkoConst * Real.sqrt tStar * ‖yδ - y‖) ^ 2 ≤
      vainikkoConst ^ 2 * C_t * δ ^ (4 * p / (2 * p + 1)) := by
    have h1 : (vainikkoConst * Real.sqrt tStar * ‖yδ - y‖) ^ 2 ≤
        vainikkoConst ^ 2 * tStar * δ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyδ 2) (by positivity)
    have h2 : tStar * δ ^ 2 ≤ C_t * δ ^ (4 * p / (2 * p + 1)) := by
      refine (mul_le_mul_of_nonneg_right (ht_le hδ hyδ hinit) (sq_nonneg δ)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
      congr 2; push_cast; field_simp [h2p1_pos.ne']; ring
    exact h1.trans (by rw [mul_assoc, mul_assoc (vainikkoConst ^ 2)]
                       exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have hmaster := norm_showalterMean_sub_le hA x₀ x_dag hy ht_pos.le (yδ := yδ)
  have hsq_sum : ‖showalterMean A x₀ yδ tStar - x_dag‖ ^ 2 ≤
      2 * (‖z‖ ^ 2 + (vainikkoConst * Real.sqrt tStar * ‖yδ - y‖) ^ 2) := by
    have hp2 := pow_le_pow_left₀ (norm_nonneg _) hmaster 2
    nlinarith [sq_nonneg (‖z‖ - vainikkoConst * Real.sqrt tStar * ‖yδ - y‖)]
  have hnonneg : 0 ≤ δ ^ (4 * p / (2 * p + 1)) := Real.rpow_nonneg hδ.le _
  linarith [(hsq_sum.trans (mul_le_mul_of_nonneg_left (add_le_add hz_bound hnoise_sq)
    (by norm_num)))]

end TheoremThreePosteriori

end Papers.arxiv_2201_09411
