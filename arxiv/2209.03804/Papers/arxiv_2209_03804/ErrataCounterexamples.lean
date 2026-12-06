module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Powell, Jia Guo, Sai Tej Parachuri,
   John Burns, Boone Estes, Andrew Kurdila, "Kernel Methods for Regression in Continuous Time
   over Subsets and Manifolds", arXiv:2209.03804, https://arxiv.org/abs/2209.03804. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order
public import Papers.arxiv_2209_03804.ApproximationMethods
public import Papers.arxiv_2209_03804.LorenzSystem
public import Papers.arxiv_2209_03804.PersistencyAndConvergence
public import Papers.arxiv_2209_03804.SpectralSpaces
public import Papers.arxiv_2209_03804.SubsetRKHS
public import Papers.arxiv_2209_03804.TrajectoryOperator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Formalization Notes Counterexamples and Intended-Domain Witnesses

Counterexamples, universal disproofs, and non-vacuity witnesses for `arXiv:2209.03804` under
standard Lean axioms: `TwoPtRKHS` (`phiTrue`, `φ_true_def`) over `Bool` with kernel
`[[1, 3], [3, 10]]`; Erratum 1 (`erratum_cea_printed_bound_false`); Erratum 2
(`erratum_ambient_resolvent_bound_false`, `erratum_ambient_HSbound_false`,
`erratum_ambient_tendsto_zero_false`); Erratum 4 (`erratum_powerFunction_printed_bound_false`);
Errata 5–7 (`erratum_lorenz_printed_field_deriv_ne`, `not_posSemidef_maternPrintedKernel_five`,
`erratum_discrete_erm_printed_not_minimizer`); and non-vacuity witnesses (`TwoPtRKHS`, Lorenz
ODE, Matérn-3/2 `β = 5`, `ℓ²(ℕ)`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2209_03804

/-! ### Section 1: Genuine 2-Point `Bool` RKHS Carrier `TwoPtRKHS` -/

section TwoPtRKHSDef

/-- A finite 2-point real RKHS over `Bool` wrapping `EuclideanSpace ℝ (Fin 2)` with evaluation
`f false = f₀` and `f true = 3 f₀ + f₁`. -/
@[ext] structure TwoPtRKHS where
  /-- The underlying coordinate vector in `ℝ²`. -/
  toVec : EuclideanSpace ℝ (Fin 2)

namespace TwoPtRKHS
/-- Construct a `TwoPtRKHS` element from its two Cartesian coordinates `(x, y)`. -/
def ofVec (x y : ℝ) : TwoPtRKHS := ⟨WithLp.toLp 2 ![x, y]⟩
theorem ofVec_def (x y : ℝ) : ofVec x y = ⟨WithLp.toLp 2 ![x, y]⟩ := by rfl
@[simp] theorem ofVec_toVec (x y : ℝ) : (ofVec x y).toVec = WithLp.toLp 2 ![x, y] := by rfl
instance : Zero TwoPtRKHS := ⟨⟨0⟩⟩
instance : Add TwoPtRKHS := ⟨fun f g ↦ ⟨f.toVec + g.toVec⟩⟩
instance : Neg TwoPtRKHS := ⟨fun f ↦ ⟨-f.toVec⟩⟩
instance : Sub TwoPtRKHS := ⟨fun f g ↦ ⟨f.toVec - g.toVec⟩⟩
instance : SMul ℕ TwoPtRKHS := ⟨fun n f ↦ ⟨n • f.toVec⟩⟩
instance : SMul ℤ TwoPtRKHS := ⟨fun z f ↦ ⟨z • f.toVec⟩⟩
instance : SMul ℝ TwoPtRKHS := ⟨fun c f ↦ ⟨c • f.toVec⟩⟩
@[simp] theorem zero_toVec : (0 : TwoPtRKHS).toVec = 0 := by rfl
@[simp] theorem add_toVec (f g : TwoPtRKHS) : (f + g).toVec = f.toVec + g.toVec := by rfl
@[simp] theorem neg_toVec (f : TwoPtRKHS) : (-f).toVec = -f.toVec := by rfl
@[simp] theorem sub_toVec (f g : TwoPtRKHS) : (f - g).toVec = f.toVec - g.toVec := by rfl
@[simp] theorem smul_toVec (c : ℝ) (f : TwoPtRKHS) : (c • f).toVec = c • f.toVec := by rfl
theorem toVec_injective : Function.Injective TwoPtRKHS.toVec := fun _ _ h ↦ TwoPtRKHS.ext h
end TwoPtRKHS

instance instAddCommGroupTwoPtRKHS : AddCommGroup TwoPtRKHS :=
  fast_instance% TwoPtRKHS.toVec_injective.addCommGroup _ TwoPtRKHS.zero_toVec
    TwoPtRKHS.add_toVec TwoPtRKHS.neg_toVec TwoPtRKHS.sub_toVec (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleTwoPtRKHS : Module ℝ TwoPtRKHS :=
  fast_instance% TwoPtRKHS.toVec_injective.module ℝ
    { toFun := TwoPtRKHS.toVec, map_zero' := TwoPtRKHS.zero_toVec,
      map_add' := TwoPtRKHS.add_toVec } TwoPtRKHS.smul_toVec

/-- `InnerProductSpace.Core` inducing the Euclidean inner product on `TwoPtRKHS`. -/
abbrev twoPtRKHSCore : InnerProductSpace.Core ℝ TwoPtRKHS where
  inner f g := ⟪f.toVec, g.toVec⟫_ℝ
  conj_inner_symm f g := by simpa only [RCLike.conj_to_real] using real_inner_comm f.toVec g.toVec
  re_inner_nonneg x := by
    simpa only [RCLike.re_to_real] using real_inner_self_nonneg (x := x.toVec)
  add_left _ _ _ := by rw [TwoPtRKHS.add_toVec, inner_add_left]
  smul_left _ _ _ := by rw [TwoPtRKHS.smul_toVec, inner_smul_left, RCLike.conj_to_real]
  definite _ hf := TwoPtRKHS.ext (inner_self_eq_zero.mp hf)

instance instNormedAddCommGroupTwoPtRKHS : NormedAddCommGroup TwoPtRKHS :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := twoPtRKHSCore)
instance instInnerProductSpaceTwoPtRKHS : InnerProductSpace ℝ TwoPtRKHS :=
  fast_instance% InnerProductSpace.ofCore twoPtRKHSCore.toCore

theorem twoPtRKHS_inner_eq (f g : TwoPtRKHS) :
    ⟪f, g⟫_ℝ = f.toVec 0 * g.toVec 0 + f.toVec 1 * g.toVec 1 := by
  change ⟪f.toVec, g.toVec⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
theorem twoPtRKHS_norm_sq (f : TwoPtRKHS) : ‖f‖ ^ 2 = (f.toVec 0) ^ 2 + (f.toVec 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, twoPtRKHS_inner_eq]; ring
theorem twoPtRKHS_norm_eq (f : TwoPtRKHS) : ‖f‖ = ‖f.toVec‖ := by
  have hsq : ‖f‖ ^ 2 = ‖f.toVec‖ ^ 2 := by
    rw [twoPtRKHS_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  nlinarith [norm_nonneg f, norm_nonneg f.toVec]

/-- Canonical linear isometry equivalence `TwoPtRKHS ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def twoPtRKHSEquiv : TwoPtRKHS ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := TwoPtRKHS.toVec, invFun := TwoPtRKHS.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    norm_map' := fun f ↦ (twoPtRKHS_norm_eq f).symm }
theorem twoPtRKHSEquiv_def : twoPtRKHSEquiv.toLinearEquiv =
    { toFun := TwoPtRKHS.toVec, invFun := TwoPtRKHS.mk, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by
  rfl
@[simp] theorem twoPtRKHSEquiv_apply (f : TwoPtRKHS) : twoPtRKHSEquiv f = f.toVec := by rfl
instance instCompleteSpaceTwoPtRKHS : CompleteSpace TwoPtRKHS :=
  (twoPtRKHSEquiv.toIsometryEquiv.completeSpace_iff).mpr inferInstance
instance instFiniteDimensionalTwoPtRKHS : FiniteDimensional ℝ TwoPtRKHS :=
  FiniteDimensional.of_injective twoPtRKHSEquiv.toLinearMap twoPtRKHSEquiv.injective

/-- Coordinate projection on `TwoPtRKHS`. -/
abbrev twoPtProj (i : Fin 2) : TwoPtRKHS →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).comp
    twoPtRKHSEquiv.toContinuousLinearEquiv.toContinuousLinearMap
/-- Continuous evaluation functional at `b : Bool` on `TwoPtRKHS`. -/
def twoPtEvalCLM (b : Bool) : TwoPtRKHS →L[ℝ] ℝ :=
  if b then (3 : ℝ) • twoPtProj 0 + twoPtProj 1 else twoPtProj 0
theorem twoPtEvalCLM_def (b : Bool) :
    twoPtEvalCLM b = if b then (3 : ℝ) • twoPtProj 0 + twoPtProj 1 else twoPtProj 0 := by rfl
@[simp] theorem twoPtEvalCLM_apply (b : Bool) (f : TwoPtRKHS) :
    twoPtEvalCLM b f = if b then 3 * f.toVec 0 + f.toVec 1 else f.toVec 0 := by cases b <;> rfl

/-- Reproducing kernel Hilbert space structure `RKHS ℝ TwoPtRKHS Bool ℝ`. -/
instance instRKHSTwoPtRKHS : RKHS ℝ TwoPtRKHS Bool ℝ where
  coeCLM := ContinuousLinearMap.pi twoPtEvalCLM
  coeCLM_injective := fun f g hfg ↦ by
    have h0 : f.toVec 0 = g.toVec 0 := by simpa using congrFun hfg false
    have h1 : f.toVec 1 = g.toVec 1 := by
      have ht := congrFun hfg true; simp only [ContinuousLinearMap.pi_apply,
        twoPtEvalCLM_apply, ↓reduceIte] at ht; linarith
    exact TwoPtRKHS.ext (PiLp.ext fun i ↦ by fin_cases i <;> assumption)

@[simp] theorem twoPtRKHS_apply (f : TwoPtRKHS) (b : Bool) :
    f b = if b then 3 * f.toVec 0 + f.toVec 1 else f.toVec 0 := by
  change (RKHS.coeCLM ℝ f) b = _; simp [RKHS.coeCLM]
@[simp] theorem kerFun_twoPtRKHS_false : RKHS.kerFun TwoPtRKHS false 1 = TwoPtRKHS.ofVec 1 0 :=
  ext_inner_right ℝ fun f ↦ by
    rw [RKHS.kerFun_inner, Real.inner_apply, one_mul, twoPtRKHS_apply, twoPtRKHS_inner_eq]; simp
@[simp] theorem kerFun_twoPtRKHS_true : RKHS.kerFun TwoPtRKHS true 1 = TwoPtRKHS.ofVec 3 1 :=
  ext_inner_right ℝ fun f ↦ by
    rw [RKHS.kerFun_inner, Real.inner_apply, one_mul, twoPtRKHS_apply, twoPtRKHS_inner_eq]; simp
@[simp] theorem kernel_twoPtRKHS_false_false : RKHS.kernel TwoPtRKHS false false 1 = 1 := by
  rw [← inner_kerFun_one, kerFun_twoPtRKHS_false, twoPtRKHS_inner_eq]; simp
@[simp] theorem kernel_twoPtRKHS_false_true : RKHS.kernel TwoPtRKHS false true 1 = 3 := by
  rw [← inner_kerFun_one, kerFun_twoPtRKHS_false, kerFun_twoPtRKHS_true, twoPtRKHS_inner_eq]; simp
@[simp] theorem kernel_twoPtRKHS_true_false : RKHS.kernel TwoPtRKHS true false 1 = 3 := by
  rw [← inner_kerFun_one, kerFun_twoPtRKHS_true, kerFun_twoPtRKHS_false, twoPtRKHS_inner_eq]; simp
@[simp] theorem kernel_twoPtRKHS_true_true : RKHS.kernel TwoPtRKHS true true 1 = 10 := by
  rw [← inner_kerFun_one, kerFun_twoPtRKHS_true, twoPtRKHS_inner_eq]; norm_num

theorem sqrt_kernel_twoPtRKHS_le (b : Bool) :
    Real.sqrt (RKHS.kernel TwoPtRKHS b b 1) ≤ Real.sqrt 10 := by
  cases b <;> refine Real.sqrt_le_sqrt ?_ <;> norm_num

@[simp] theorem mem_subsetNativeSpace_twoPtRKHS_false_iff (f : TwoPtRKHS) :
    f ∈ subsetNativeSpace TwoPtRKHS {false} ↔ f.toVec 1 = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · let c1 : TwoPtRKHS →L[ℝ] ℝ := twoPtEvalCLM true - (3 : ℝ) • twoPtEvalCLM false
    have hle : subsetNativeSpace TwoPtRKHS {false} ≤ c1.ker := by
      rw [subsetNativeSpace_def]
      refine Submodule.topologicalClosure_minimal _ ?_ c1.isClosed_ker
      rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
      simp [c1, Set.mem_singleton_iff.mp hx, LinearMap.mem_ker]
    simpa [c1, LinearMap.mem_ker] using hle hf
  · have heq : f = f.toVec 0 • RKHS.kerFun TwoPtRKHS false 1 :=
      TwoPtRKHS.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp [hf])
    exact heq ▸ Submodule.smul_mem _ _ (kerFun_mem_subsetNativeSpace TwoPtRKHS (by simp))

@[simp] theorem subsetProj_twoPtRKHS_false (f : TwoPtRKHS) :
    subsetProj TwoPtRKHS {false} f = TwoPtRKHS.ofVec (f.toVec 0) 0 := by
  rw [subsetProj_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_subsetNativeSpace_twoPtRKHS_false_iff _).mpr (by simp)) fun w hw ↦ ?_
  rw [twoPtRKHS_inner_eq]; simp [(mem_subsetNativeSpace_twoPtRKHS_false_iff w).mp hw]

private lemma norm_ofVec_one_zero : ‖TwoPtRKHS.ofVec 1 0‖ = 1 := by
  have : ‖TwoPtRKHS.ofVec 1 0‖ ^ 2 = 1 := by rw [twoPtRKHS_norm_sq]; simp
  nlinarith [norm_nonneg (TwoPtRKHS.ofVec 1 0)]
private lemma subsetProj_ofVec_one_zero :
    subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0) = TwoPtRKHS.ofVec 1 0 := by
  rw [subsetProj_twoPtRKHS_false]; simp [TwoPtRKHS.ofVec]

/-- Constant trajectory `phiTrue(τ) = true` on `Bool`. -/
def phiTrue : ℝ → Bool := Function.const ℝ true
theorem φ_true_def : phiTrue = fun _ ↦ true := by rfl
@[simp] theorem φ_true_apply (τ : ℝ) : phiTrue τ = true := by rfl
theorem integrableOn_evalRankOne_twoPtRKHS (a b : ℝ) :
    IntegrableOn (fun τ ↦ evalRankOne TwoPtRKHS (phiTrue τ)) (Set.Icc a b) volume :=
  show IntegrableOn (fun _ ↦ evalRankOne TwoPtRKHS true) (Set.Icc a b) volume from
    integrableOn_const (C := evalRankOne TwoPtRKHS true) (hs := measure_Icc_lt_top.ne)
theorem trajOp_twoPtRKHS_eq {s t : ℝ} (hst : s ≤ t) :
    trajOp TwoPtRKHS phiTrue volume s t = (t - s) • evalRankOne TwoPtRKHS true := by
  rw [trajOp_def, show (fun τ ↦ evalRankOne TwoPtRKHS (phiTrue τ)) =
      fun _ ↦ evalRankOne TwoPtRKHS true from rfl, setIntegral_const,
    Real.volume_real_Icc_of_le hst]
theorem trajOp_twoPtRKHS_apply {s t : ℝ} (hst : s ≤ t) (f : TwoPtRKHS) :
    trajOp TwoPtRKHS phiTrue volume s t f =
      TwoPtRKHS.ofVec ((t - s) * (3 * (3 * f.toVec 0 + f.toVec 1)))
        ((t - s) * (3 * f.toVec 0 + f.toVec 1)) := by
  rw [trajOp_twoPtRKHS_eq hst, smul_apply, evalRankOne_apply, kerFun_twoPtRKHS_true,
    twoPtRKHS_apply]
  exact TwoPtRKHS.ext (PiLp.ext fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, TwoPtRKHS.smul_toVec,
      PiLp.smul_apply, smul_eq_mul, TwoPtRKHS.ofVec_toVec, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring)

end TwoPtRKHSDef

/-! ### Section 2: Erratum 1 Disproof (Section 2.2 Printed Céa Bound, L379–381) -/

section Erratum1Cea

/-- Exact Galerkin regressor `g_V(1) = (9/10, 0)` for `V = H_{false}`, `G = (1, 0)`, `γ = 1`. -/
theorem twoPtRKHS_galerkinRegressor_one :
    (galerkinRegressor TwoPtRKHS phiTrue volume 1 1 (integrableOn_evalRankOne_twoPtRKHS 0 1)
      one_pos (subsetNativeSpace TwoPtRKHS {false}) (TwoPtRKHS.ofVec 1 0) : TwoPtRKHS) =
      TwoPtRKHS.ofVec (9 / 10) 0 := by
  refine congrArg Subtype.val (galerkinRegressor_unique_weak_eq TwoPtRKHS
    (integrableOn_evalRankOne_twoPtRKHS 0 1) one_pos (subsetNativeSpace TwoPtRKHS {false})
    (TwoPtRKHS.ofVec 1 0) (u := ⟨TwoPtRKHS.ofVec (9 / 10) 0,
      (mem_subsetNativeSpace_twoPtRKHS_false_iff _).mpr (by simp)⟩) fun hV ↦ ?_).symm
  rw [inner_trajRegOp, trajOp_twoPtRKHS_apply zero_le_one, trajOp_twoPtRKHS_apply zero_le_one,
    twoPtRKHS_inner_eq, twoPtRKHS_inner_eq, twoPtRKHS_inner_eq]
  have h1 := (mem_subsetNativeSpace_twoPtRKHS_false_iff (hV : TwoPtRKHS)).mp hV.2
  simp only [TwoPtRKHS.ofVec_toVec, Matrix.cons_val_zero, Matrix.cons_val_one, h1]; ring

/-- Exact ambient optimal regressor `g_hat(1) = (9/11, 3/11)` for `G = (1, 0)`, `γ = 1`. -/
theorem twoPtRKHS_optRegressor_one :
    optRegressor TwoPtRKHS phiTrue volume 1 1 (integrableOn_evalRankOne_twoPtRKHS 0 1)
      one_pos (TwoPtRKHS.ofVec 1 0) = TwoPtRKHS.ofVec (9 / 11) (3 / 11) := by
  refine (optRegressor_unique_weak_eq TwoPtRKHS (integrableOn_evalRankOne_twoPtRKHS 0 1) one_pos
    (TwoPtRKHS.ofVec 1 0) (TwoPtRKHS.ofVec (9 / 11) (3 / 11)) fun h ↦ ?_).symm
  rw [inner_trajRegOp, trajOp_twoPtRKHS_apply zero_le_one, trajOp_twoPtRKHS_apply zero_le_one,
    twoPtRKHS_inner_eq, twoPtRKHS_inner_eq, twoPtRKHS_inner_eq]
  simp only [TwoPtRKHS.ofVec_toVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Erratum 1 counterexample (Sec 2.2, L379–381)**: on `TwoPtRKHS` with `V = H_{false}` and
`G = (1, 0) ∈ V`, the printed Céa RHS is `0` while `0 < ‖g_hat - g_V‖`. -/
theorem erratum_cea_printed_bound_false :
    ¬ (‖optRegressor TwoPtRKHS phiTrue volume 1 1 (integrableOn_evalRankOne_twoPtRKHS 0 1)
        one_pos (TwoPtRKHS.ofVec 1 0) -
        (galerkinRegressor TwoPtRKHS phiTrue volume 1 1 (integrableOn_evalRankOne_twoPtRKHS 0 1)
          one_pos (subsetNativeSpace TwoPtRKHS {false}) (TwoPtRKHS.ofVec 1 0) : TwoPtRKHS)‖ ≤
      ((Real.sqrt 10 ^ 2 * (volume : Measure ℝ).real (Set.Icc 0 1) + 1) / 1) *
        ‖TwoPtRKHS.ofVec 1 0 -
          (subsetNativeSpace TwoPtRKHS {false}).starProjection (TwoPtRKHS.ofVec 1 0)‖) := by
  have hrhs := (subsetNativeSpace TwoPtRKHS {false}).starProjection_eq_self_iff.mpr
    ((mem_subsetNativeSpace_twoPtRKHS_false_iff (TwoPtRKHS.ofVec 1 0)).mpr (by simp))
  rw [twoPtRKHS_optRegressor_one, twoPtRKHS_galerkinRegressor_one, hrhs, sub_self, norm_zero,
    mul_zero, not_le]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (by rw [zero_pow two_ne_zero, twoPtRKHS_norm_sq]; simp; norm_num)

/-- Universal negation of the printed Céa bound (Sec 2.2, L379–381). -/
theorem not_forall_cea_printed_bound :
    ¬ ∀ (X H : Type) [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [RKHS ℝ H X ℝ] (φ : ℝ → X) (ν : Measure ℝ) (γ t kbar : ℝ)
        (_ : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
        (_ : ∀ x, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar) (_ : ContinuousOn φ (Set.Icc 0 t))
        (_ : ν (Set.Icc 0 t) ≠ ⊤)
        (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 t) ν) (hγ : 0 < γ)
        (V : Submodule ℝ H) [CompleteSpace V] [FiniteDimensional ℝ V] (G : H),
        ‖optRegressor H φ ν γ t hInt hγ G - (galerkinRegressor H φ ν γ t hInt hγ V G : H)‖ ≤
          ((kbar ^ 2 * ν.real (Set.Icc 0 t) + γ) / γ) * ‖G - V.starProjection G‖ := fun h ↦
  erratum_cea_printed_bound_false (h Bool TwoPtRKHS phiTrue volume 1 1 (Real.sqrt 10)
    continuous_of_discreteTopology sqrt_kernel_twoPtRKHS_le continuousOn_const
    measure_Icc_lt_top.ne (integrableOn_evalRankOne_twoPtRKHS 0 1) one_pos
    (subsetNativeSpace TwoPtRKHS {false}) (TwoPtRKHS.ofVec 1 0))

end Erratum1Cea

/-! ### Section 3: Erratum 2 Disproof (Section 3.2.1 Resolvent, `eq:HSbound`, Convergence) -/

section Erratum2Ambient

/-- Subset PE witness on `TwoPtRKHS` for `S = {false}`, `φ = phiTrue`, `Δ = 1`, `γ₁ = γ₂ = 9`. -/
theorem twoPtRKHS_hasSubsetPE : HasSubsetPE TwoPtRKHS phiTrue volume {false} 1 9 9 := by
  rw [hasSubsetPE_iff, hasSubspacePE_iff]
  refine ⟨one_pos, by norm_num, le_rfl, fun t _ g hg ↦ ?_⟩
  rw [trajOp_twoPtRKHS_apply (by linarith : t ≤ t + 1), twoPtRKHS_inner_eq, twoPtRKHS_norm_sq]
  simp [(mem_subsetNativeSpace_twoPtRKHS_false_iff g).mp hg]; constructor <;> linarith

/-- Exact inverse resolvent action `(T_φ(0, 1) + I)⁻¹ (1, 0) = (2/11, -3/11)`. -/
theorem twoPtRKHS_resolvent_symm_one :
    (trajResolvent TwoPtRKHS phiTrue volume 1 1 (integrableOn_evalRankOne_twoPtRKHS 0 1)
      one_pos).symm (TwoPtRKHS.ofVec 1 0) = TwoPtRKHS.ofVec (2 / 11) (-3 / 11) := by
  apply (trajResolvent TwoPtRKHS phiTrue volume 1 1 (integrableOn_evalRankOne_twoPtRKHS 0 1)
    one_pos).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, trajResolvent_apply, trajRegOp_apply,
    trajOp_twoPtRKHS_apply zero_le_one]
  exact TwoPtRKHS.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp <;> norm_num)

/-- **Erratum 2A (Sec 3.2.1, L431)**: for `G = (1, 0) ∈ H_{false}` (`‖G‖ = 1`),
`‖(T_φ(0, 1) + I)⁻¹ G‖ > (1 / (9 * 1 + 1)) ‖G‖` (`13/121 > 1/100`). -/
theorem erratum_ambient_resolvent_bound_false :
    ((1 : ℝ) / (9 * 1 + 1)) * ‖TwoPtRKHS.ofVec 1 0‖ <
      ‖(trajResolvent TwoPtRKHS phiTrue volume 1 1 (integrableOn_evalRankOne_twoPtRKHS 0 1)
          one_pos).symm (TwoPtRKHS.ofVec 1 0)‖ := by
  rw [norm_ofVec_one_zero, mul_one, twoPtRKHS_resolvent_symm_one]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [twoPtRKHS_norm_sq]; simp; norm_num)

/-- Universal negation of the printed L430–432 ambient resolvent bound without invariance. -/
theorem not_forall_ambient_resolvent_bound :
    ¬ ∀ (X H : Type) [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [RKHS ℝ H X ℝ] (φ : ℝ → X) (ν : Measure ℝ) (S : Set X)
        (Δ γ₁ γ₂ γ : ℝ) (m : ℕ) (_ : HasSubsetPE H φ ν S Δ γ₁ γ₂)
        (_ : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
        (_ : ContinuousOn φ (Set.Icc 0 ((m : ℝ) * Δ))) (_ : ν (Set.Icc 0 ((m : ℝ) * Δ)) ≠ ⊤)
        (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) ν)
        (hγ : 0 < γ) {g : H} (_ : g ∈ subsetNativeSpace H S),
        ‖(trajResolvent H φ ν γ ((m : ℝ) * Δ) hInt hγ).symm g‖ ≤
          (1 / (γ₁ * (m : ℝ) + γ)) * ‖g‖ := fun hfor ↦ by
  have hle := hfor Bool TwoPtRKHS phiTrue volume {false} 1 9 9 1 1 twoPtRKHS_hasSubsetPE
    continuous_of_discreteTopology continuousOn_const measure_Icc_lt_top.ne
    (integrableOn_evalRankOne_twoPtRKHS 0 ((1 : ℕ) * 1)) one_pos (g := TwoPtRKHS.ofVec 1 0)
    ((mem_subsetNativeSpace_twoPtRKHS_false_iff _).mpr (by simp))
  simp only [Nat.cast_one, mul_one] at hle; linarith [erratum_ambient_resolvent_bound_false]

/-- Exact time-dependent offline optimal regressor `g_hat(t)` for `G = (1, 0)` and `γ = 1`. -/
theorem twoPtRKHS_optRegressor_apply {t : ℝ} (ht : 0 ≤ t) :
    optRegressor TwoPtRKHS phiTrue volume 1 t (integrableOn_evalRankOne_twoPtRKHS 0 t)
      one_pos (TwoPtRKHS.ofVec 1 0) =
      TwoPtRKHS.ofVec ((9 * t) / (10 * t + 1)) ((3 * t) / (10 * t + 1)) := by
  refine (optRegressor_unique_weak_eq TwoPtRKHS (integrableOn_evalRankOne_twoPtRKHS 0 t) one_pos
    (TwoPtRKHS.ofVec 1 0) (TwoPtRKHS.ofVec ((9 * t) / (10 * t + 1)) ((3 * t) / (10 * t + 1)))
    fun h ↦ ?_).symm
  rw [inner_trajRegOp, trajOp_twoPtRKHS_apply ht, trajOp_twoPtRKHS_apply ht,
    twoPtRKHS_inner_eq, twoPtRKHS_inner_eq, twoPtRKHS_inner_eq]
  simp only [TwoPtRKHS.ofVec_toVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [show 10 * t + 1 ≠ 0 by linarith]; ring

/-- Uniform lower bound `1 / √10 < ‖g_hat(t) - Π_S G‖` for every `t ≥ 0`. -/
theorem one_div_sqrt_ten_lt_norm_optRegressor_sub_subsetProj {t : ℝ} (ht : 0 ≤ t) :
    1 / Real.sqrt 10 <
      ‖optRegressor TwoPtRKHS phiTrue volume 1 t (integrableOn_evalRankOne_twoPtRKHS 0 t)
        one_pos (TwoPtRKHS.ofVec 1 0) -
        subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ := by
  have hsq : (1 / 10 : ℝ) < ‖optRegressor TwoPtRKHS phiTrue volume 1 t
      (integrableOn_evalRankOne_twoPtRKHS 0 t) one_pos (TwoPtRKHS.ofVec 1 0) -
      subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ ^ 2 := by
    rw [twoPtRKHS_optRegressor_apply ht, subsetProj_ofVec_one_zero, twoPtRKHS_norm_sq]
    simp only [TwoPtRKHS.sub_toVec, PiLp.sub_apply, TwoPtRKHS.ofVec_toVec, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hid : ((9 * t) / (10 * t + 1) - 1) ^ 2 + ((3 * t) / (10 * t + 1) - 0) ^ 2 =
        (10 * t ^ 2 + 2 * t + 1) / (10 * t + 1) ^ 2 := by
      field_simp [show 10 * t + 1 ≠ 0 by linarith]; ring
    rw [hid, div_lt_div_iff₀ (by norm_num) (pow_pos (by linarith) 2)]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (by rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)])

/-- **Erratum 2B (`eq:HSbound`, L467–470)**: for every `m ≥ 1` at `t = m * 1`, the printed
`eq:HSbound` equals `1 / (9 m + 1) ≤ 1 / 10 < 1 / √10 < ‖g_hat(m) - Π_S G‖`. -/
theorem erratum_ambient_HSbound_false {m : ℕ} (hm : 1 ≤ m) :
    (Real.sqrt 10 ^ 2 * ((m : ℝ) * 1) / (9 * (m : ℝ) + 1)) *
        ‖TwoPtRKHS.ofVec 1 0 - subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ +
      (1 / (9 * (m : ℝ) + 1)) * ‖subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ +
      (1 / 1) * (Real.sqrt 10 ^ 2 * ((m : ℝ) * 1)) *
        ‖TwoPtRKHS.ofVec 1 0 - subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ <
      ‖optRegressor TwoPtRKHS phiTrue volume 1 ((m : ℝ) * 1)
          (integrableOn_evalRankOne_twoPtRKHS 0 ((m : ℝ) * 1)) one_pos (TwoPtRKHS.ofVec 1 0) -
        subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ := by
  have hbound := one_div_sqrt_ten_lt_norm_optRegressor_sub_subsetProj
    (by positivity : (0 : ℝ) ≤ (m : ℝ) * 1)
  rw [subsetProj_ofVec_one_zero] at hbound
  rw [subsetProj_ofVec_one_zero, sub_self, norm_zero, norm_ofVec_one_zero, mul_zero, mul_zero,
    zero_add, add_zero, mul_one]
  have hle : (1 : ℝ) / (9 * (m : ℝ) + 1) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)])
  have hsqrt : (1 : ℝ) / 10 < 1 / Real.sqrt 10 := one_div_lt_one_div_of_lt
    (Real.sqrt_pos.mpr (by norm_num)) ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  exact (hle.trans_lt hsqrt).trans hbound

/-- **Erratum 2C (L471–474)**: even when `G ∈ H_S` and `HasSubsetPE` holds, `‖g_hat(t) - Π_S G‖`
stays above `1 / √10` for all `t ≥ 0` and fails to converge to `0`. -/
theorem erratum_ambient_tendsto_zero_false :
    ¬ Tendsto (fun t : ℝ ↦
        ‖optRegressor TwoPtRKHS phiTrue volume 1 t (integrableOn_evalRankOne_twoPtRKHS 0 t)
            one_pos (TwoPtRKHS.ofVec 1 0) -
          subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖) atTop (𝓝 0) := fun htend ↦ by
  have hge := ge_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
    (one_div_sqrt_ten_lt_norm_optRegressor_sub_subsetProj ht).le)
  linarith [show (0 : ℝ) < 1 / Real.sqrt 10 by positivity]

/-- Universal negation of the printed `eq:HSbound` (Sec 3.2.1, L467–470) without invariance. -/
theorem not_forall_ambient_HSbound :
    ¬ ∀ (X H : Type) [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [RKHS ℝ H X ℝ] (φ : ℝ → X) (S : Set X) (Δ γ₁ γ₂ γ kbar : ℝ)
        (m : ℕ) (_ : HasSubsetPE H φ volume S Δ γ₁ γ₂)
        (_ : Continuous fun p : X × X ↦ RKHS.kernel H p.1 p.2 1)
        (_ : ∀ x, Real.sqrt (RKHS.kernel H x x 1) ≤ kbar)
        (_ : ContinuousOn φ (Set.Icc 0 ((m : ℝ) * Δ)))
        (hInt : IntegrableOn (fun τ ↦ evalRankOne H (φ τ)) (Set.Icc 0 ((m : ℝ) * Δ)) volume)
        (hγ : 0 < γ) (G : H),
        ‖optRegressor H φ volume γ ((m : ℝ) * Δ) hInt hγ G - subsetProj H S G‖ ≤
          (kbar ^ 2 * ((m : ℝ) * Δ) / (γ₁ * (m : ℝ) + γ)) * ‖G - subsetProj H S G‖ +
            (γ / (γ₁ * (m : ℝ) + γ)) * ‖subsetProj H S G‖ +
            (1 / γ) * (kbar ^ 2 * ((m : ℝ) * Δ)) * ‖G - subsetProj H S G‖ := fun hfor ↦ by
  have hle := hfor Bool TwoPtRKHS phiTrue {false} 1 9 9 1 (Real.sqrt 10) 1
    twoPtRKHS_hasSubsetPE continuous_of_discreteTopology sqrt_kernel_twoPtRKHS_le
    continuousOn_const (integrableOn_evalRankOne_twoPtRKHS 0 ((1 : ℕ) * 1)) one_pos
    (TwoPtRKHS.ofVec 1 0)
  simp only [Nat.cast_one] at hle; linarith [erratum_ambient_HSbound_false le_rfl]

end Erratum2Ambient

/-! ### Section 4: Erratum 4 Disproof (Missing Square Root in `eq:powerFunction`) -/

section Erratum4PowerFunction

/-- The as-printed power function `|k(z, z) - k_N(z, z)|` from Intro (L209) and
`eq:powerFunction` (Section 4, L823), omitting the required square root. -/
def printedPowerFunction {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {N : ℕ}
    (ξ : Fin N → X) (z : X) : ℝ :=
  |RKHS.kernel H z z 1 - RKHS.kernel (RKHS.nodalSubspace H ξ) z z 1|
theorem printedPowerFunction_def {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {N : ℕ}
    (ξ : Fin N → X) (z : X) :
    printedPowerFunction H ξ z =
      |RKHS.kernel H z z 1 - RKHS.kernel (RKHS.nodalSubspace H ξ) z z 1| := by rfl

private lemma matern_kernel_diag {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin 2)) :
    RKHS.kernel (maternThreeHalvesRKHS hβ) x x 1 = 1 := by
  rw [kernel_maternThreeHalvesRKHS_one, maternThreeHalvesKernel_def, Real.maternKernel_self]
private lemma maternUnit_kernel_single_zero :
    RKHS.kernel (maternThreeHalvesRKHS (by positivity : (0 : ℝ) < Real.sqrt 3))
      (EuclideanSpace.single 0 1) 0 1 = 2 * Real.exp (-1) := by
  have hdiv : Real.sqrt 3 / Real.sqrt 3 = 1 := div_self (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - 0‖ = 1 := by simp
  rw [kernel_maternThreeHalvesRKHS_one,
    maternThreeHalvesKernel_eq (by positivity : (0 : ℝ) < Real.sqrt 3), hdiv, hnorm]; norm_num
private lemma maternUnit_starProjection :
    let H := maternThreeHalvesRKHS (by positivity : (0 : ℝ) < Real.sqrt 3)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (RKHS.nodalSubspace H ξ).starProjection (RKHS.kerFun H z 1) =
      (2 * Real.exp (-1)) • RKHS.kerFun H 0 1 := by
  intro H ξ z
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (RKHS.kerFun_mem_nodalSubspace ξ 0)) fun w hw ↦ ?_
  rw [RKHS.nodalSubspace_def] at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu; dsimp only; have hj : ξ j = 0 := by fin_cases j; rfl
    rw [hj, inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_kerFun_one H z 0,
      inner_kerFun_one H 0 0, matern_kernel_diag _, maternUnit_kernel_single_zero]; ring
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ ha => rw [real_inner_smul_right, ha, mul_zero]
private lemma exp_neg_two_lt_quarter : 4 * Real.exp (-2) < 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hexp : Real.exp (-2) ≤ 1 / 5 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  linarith

/-- Exact subspace kernel `k_N(z, z) = 4 e⁻²` on `maternThreeHalvesRKHS √3`. -/
theorem maternThreeHalves_unit_nodalSubspace_kernel :
    let H := maternThreeHalvesRKHS (by positivity : (0 : ℝ) < Real.sqrt 3)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    RKHS.kernel (RKHS.nodalSubspace H ξ) z z 1 = 4 * Real.exp (-2) := by
  intro H ξ z
  have hker := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1)
    (RKHS.kernel_submodule (H := H) (RKHS.nodalSubspace H ξ) z z)
  simp only [ContinuousLinearMap.comp_apply, RKHS.adjoint_kerFun] at hker
  rw [hker, maternUnit_starProjection, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    RKHS.kerFun_apply, maternUnit_kernel_single_zero, ← sq, mul_pow, ← Real.exp_nat_mul]; norm_num

/-- **Erratum 4 counterexample (Intro L209 & Sec 4 L823–828)**: `printedPowerFunction` is
strictly smaller than `powerFunction` and violates the printed pointwise error bound. -/
theorem erratum_powerFunction_printed_bound_false :
    let H := maternThreeHalvesRKHS (by positivity : (0 : ℝ) < Real.sqrt 3)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let h : H := RKHS.kerFun H z 1 - (RKHS.nodalSubspace H ξ).starProjection (RKHS.kerFun H z 1)
    0 < ‖h‖ ∧ printedPowerFunction H ξ z < RKHS.powerFunction H ξ z ∧
      printedPowerFunction H ξ z * ‖h‖ < |(h - (RKHS.nodalSubspace H ξ).starProjection h) z| := by
  intro H ξ z h; set V := RKHS.nodalSubspace H ξ
  have hk_diag : RKHS.kernel H z z 1 = 1 := matern_kernel_diag _ z
  have hk_sub : RKHS.kernel V z z 1 = 4 * Real.exp (-2) :=
    maternThreeHalves_unit_nodalSubspace_kernel
  have hpos_diff : 0 < 1 - 4 * Real.exp (-2) := sub_pos.mpr exp_neg_two_lt_quarter
  have hprint : printedPowerFunction H ξ z = 1 - 4 * Real.exp (-2) := by
    rw [printedPowerFunction_def, hk_diag, hk_sub, abs_of_pos hpos_diff]
  have hp_lt : printedPowerFunction H ξ z < RKHS.powerFunction H ξ z := by
    rw [hprint, powerFunction_eq_sqrt H ξ z, hk_diag, hk_sub]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt hpos_diff.le]; nlinarith [Real.exp_pos (-2)])
  have hproj_h : V.starProjection h = 0 := by
    change V.starProjection (RKHS.kerFun H z 1 - V.starProjection (RKHS.kerFun H z 1)) = 0
    rw [map_sub, V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem _), sub_self]
  have hsub_eval : (h - V.starProjection h) z = 1 - 4 * Real.exp (-2) := by
    have hker := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (RKHS.kernel_submodule (H := H) V z z)
    simp only [ContinuousLinearMap.comp_apply, RKHS.adjoint_kerFun] at hker
    rw [hproj_h, sub_zero]
    change (RKHS.kerFun H z 1 - V.starProjection (RKHS.kerFun H z 1)) z = _
    rw [RKHS.coe_sub, Pi.sub_apply, RKHS.kerFun_apply, hk_diag, ← hker, hk_sub]
  have hnorm_sq : ‖h‖ ^ 2 = 1 - 4 * Real.exp (-2) := by
    rw [← real_inner_self_eq_norm_sq, show ⟪h, h⟫_ℝ = ⟪h, RKHS.kerFun H z 1⟫_ℝ by
      nth_rw 2 [show h = RKHS.kerFun H z 1 - V.starProjection (RKHS.kerFun H z 1) from rfl]
      rw [inner_sub_right, V.starProjection_inner_eq_zero _ _ (V.starProjection_apply_mem _),
        sub_zero], RKHS.inner_kerFun, Real.inner_apply, mul_one]; simpa [hproj_h] using hsub_eval
  have hnorm_pos : 0 < ‖h‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (by rw [zero_pow two_ne_zero, hnorm_sq]; exact hpos_diff)
  have hnorm_lt : ‖h‖ < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one
    (by rw [hnorm_sq, one_pow]; linarith [Real.exp_pos (-2)])
  refine ⟨hnorm_pos, hp_lt, ?_⟩
  rw [hprint, hsub_eval, abs_of_pos hpos_diff]; nlinarith

/-- Universal negation of the printed pointwise bound with `printedPowerFunction`. -/
theorem not_forall_powerFunction_printed_bound :
    ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H (EuclideanSpace ℝ (Fin 2)) ℝ] (N : ℕ)
        (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) [CompleteSpace (RKHS.nodalSubspace H ξ)]
        (h : H) (z : EuclideanSpace ℝ (Fin 2)),
        |(h - (RKHS.nodalSubspace H ξ).starProjection h) z| ≤
          printedPowerFunction H ξ z * ‖h‖ := fun hfor ↦ by
  obtain ⟨_, _, hviol⟩ := erratum_powerFunction_printed_bound_false
  exact hviol.not_ge (hfor _ 1 ![0] _ _)

end Erratum4PowerFunction

/-! ### Section 5: Errata 5, 6, and 7 Disproofs (Lorenz ODE, Printed Matérn, Discrete ERM) -/

section Errata567

/-- **Erratum 5 (Sec 4, L765–767 vs L794)**: at `p = (1, 1, 1)`, `(σ, r, b) = (10, 28, 8 / 3)`,
`∇V(p) · lorenzFieldPrinted(p) = 3820 / 3 ≠ 7060 / 3 = V̇(p)`. -/
theorem erratum_lorenz_printed_field_deriv_ne :
    lorenzLyapunovGrad 10 28 (WithLp.toLp 2 ![1, 1, 1])
        (lorenzFieldPrinted 10 28 (8 / 3) (WithLp.toLp 2 ![1, 1, 1])) ≠
      lorenzLyapunovDeriv 10 28 (8 / 3) (WithLp.toLp 2 ![1, 1, 1]) := by
  rw [lorenzLyapunovGrad_apply_lorenzFieldPrinted, lorenzLyapunovDeriv_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- **Erratum 6 (Sec 4, L845–848)**: at `β = 5`, `maternPrintedKernel 5` is not PSD. -/
theorem not_posSemidef_maternPrintedKernel_five :
    ¬ Matrix.PosSemidef
        (maternPrintedKernel 5 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :=
  not_posSemidef_maternPrintedKernel (by norm_num : (0 : ℝ) < 5)

/-- **Erratum 7 (Sec 3.3, L666)**: on `maternThreeHalvesRKHS 5` with `ξ = ![0]`, `x = ![0, 0]`,
`y = ![1, 1]`, `γ = 1`, `α = ![2 / 3]` solves the printed `eq:standardApprox`. -/
theorem erratum_discrete_erm_printed_solves_eq :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
    let y : Fin 2 → ℝ := ![1, 1]
    ermGramMatrix H ξ x 1 *ᵥ ![2 / 3] = ermRhs H ξ x y := by
  intro H ξ x y; have hk00 : RKHS.kernel H 0 0 1 = 1 := matern_kernel_diag _ 0
  ext i; fin_cases i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, ermGramMatrix_apply,
    ermRhs_apply, Fin.sum_univ_two, Fin.zero_eta, ξ, x, y, Matrix.cons_val_zero,
    Matrix.cons_val_one]; rw [hk00]; norm_num

/-- `E_M(k_0 / 2) = 1 / 2 < 5 / 9 = E_M((2 / 3) k_0)` at `M = 2`, `γ = 1`. -/
theorem erratum_discrete_erm_printed_lt :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
    let y : Fin 2 → ℝ := ![1, 1]
    discreteEmpiricalRisk H x y (fun g ↦ ‖g‖ ^ 2) 1 (RKHS.kernelLinComb H ξ ![1 / 2]) <
      discreteEmpiricalRisk H x y (fun g ↦ ‖g‖ ^ 2) 1 (RKHS.kernelLinComb H ξ ![2 / 3]) := by
  intro H ξ x y; have hk00 : RKHS.kernel H 0 0 1 = 1 := matern_kernel_diag _ 0
  have heval (c : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
      RKHS.kernelLinComb H ξ ![c] z = c * RKHS.kernel H z 0 1 := by
    rw [RKHS.kernelLinComb_apply, Fin.sum_univ_one]; simp [ξ]
  have hnorm (c : ℝ) : ‖RKHS.kernelLinComb H ξ ![c]‖ ^ 2 = c ^ 2 := by
    rw [RKHS.norm_sq_kernelLinComb]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one,
      RKHS.sampleGramMatrix_apply, ξ, Matrix.cons_val_zero]; rw [hk00]; ring
  simp only [discreteEmpiricalRisk_apply, Nat.cast_ofNat, Fin.sum_univ_two, heval, hnorm, x, y,
    Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hk00]; norm_num

/-- **Erratum 7 disproof (Sec 3.3, L657 vs L666)**: `![2 / 3]` does NOT minimize `E_M`. -/
theorem erratum_discrete_erm_printed_not_minimizer :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
    let y : Fin 2 → ℝ := ![1, 1]
    ¬ IsMinOn (fun β ↦ discreteEmpiricalRisk H x y (fun g ↦ ‖g‖ ^ 2) 1
        (RKHS.kernelLinComb H ξ β)) Set.univ ![2 / 3] := fun hmin ↦
  erratum_discrete_erm_printed_lt.not_ge (hmin (Set.mem_univ ![1 / 2]))

end Errata567

/-! ### Section 6: Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Non-vacuity witness for repaired continuous-time regression** on `TwoPtRKHS`. -/
theorem twoPtRKHS_galerkin_convergence_witness :
    HasSubsetPE TwoPtRKHS phiTrue volume {false} 1 9 9 ∧
    (∀ m : ℕ, ‖(galerkinRegressor TwoPtRKHS phiTrue volume 1 ((m : ℝ) * 1)
            (integrableOn_evalRankOne_twoPtRKHS 0 ((m : ℝ) * 1)) one_pos
            (subsetNativeSpace TwoPtRKHS {false}) (TwoPtRKHS.ofVec 1 0) : TwoPtRKHS) -
          subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ ≤
        (Real.sqrt 10 ^ 2 * ((m : ℝ) * 1) / (9 * (m : ℝ) + 1)) *
            ‖TwoPtRKHS.ofVec 1 0 - subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖ +
          (1 / (9 * (m : ℝ) + 1)) * ‖subsetProj TwoPtRKHS {false} (TwoPtRKHS.ofVec 1 0)‖) ∧
    Tendsto (fun t : ℝ ↦ ‖(galerkinRegressor TwoPtRKHS phiTrue volume 1 t
          (integrableOn_evalRankOne_twoPtRKHS 0 t) one_pos
          (subsetNativeSpace TwoPtRKHS {false}) (TwoPtRKHS.ofVec 1 0) : TwoPtRKHS) -
        TwoPtRKHS.ofVec 1 0‖) atTop (𝓝 0) :=
  ⟨twoPtRKHS_hasSubsetPE, fun m ↦ norm_galerkinRegressor_sub_subsetProj_volume_le_of_hasSubsetPE
      twoPtRKHS_hasSubsetPE m sqrt_kernel_twoPtRKHS_le
      (integrableOn_evalRankOne_twoPtRKHS 0 ((m : ℝ) * 1)) one_pos (TwoPtRKHS.ofVec 1 0),
    tendsto_norm_galerkinRegressor_sub
      ((hasSubsetPE_iff phiTrue volume {false} 1 9 9).mp twoPtRKHS_hasSubsetPE) one_pos
      (integrableOn_evalRankOne_twoPtRKHS 0)
      ((mem_subsetNativeSpace_twoPtRKHS_false_iff _).mpr (by simp))⟩

/-- **Non-vacuity witness for Lorenz global dynamics** at `(10, 28, 8 / 3)`, `φ₀ = (1, 1, 1)`. -/
theorem lorenz_global_dynamics_witness :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (lorenzField 10 28 (8 / 3)) Set.univ
        (WithLp.toLp 2 ![1, 1, 1]) φ ∧
      (lorenzOmegaLimit φ).Nonempty ∧ IsCompact (lorenzOmegaLimit φ) ∧
      lorenzOmegaLimit φ ⊆ lorenzOmegaDilated 10 28 (8 / 3) 1 ∧
      Tendsto (fun t ↦ Metric.infDist (φ t) (lorenzOmegaLimit φ)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, _⟩ := existsUnique_lorenz_globalForwardODESol
    (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 28)
    (by norm_num : (0 : ℝ) < 8 / 3) (WithLp.toLp 2 ![1, 1, 1])
  exact ⟨φ, hφ, nonempty_lorenzOmegaLimit (by norm_num) (by norm_num) (by norm_num) hφ,
    isCompact_lorenzOmegaLimit (by norm_num) (by norm_num) (by norm_num) hφ,
    lorenzOmegaLimit_subset_lorenzOmegaDilated (by norm_num) (by norm_num) (by norm_num)
      zero_lt_one hφ,
    tendsto_infDist_lorenzOmegaLimit (by norm_num) (by norm_num) (by norm_num) hφ⟩

/-- **Non-vacuity witness for repaired Matérn-3/2 (`β = 5`) and discrete ERM**. -/
theorem maternThreeHalves_five_erm_witness :
    let H := maternThreeHalvesRKHS (by norm_num : (0 : ℝ) < 5)
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![0]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
    let y : Fin 2 → ℝ := ![1, 1]
    Matrix.PosSemidef
        (maternThreeHalvesKernel 5 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      (RKHS.sampleGramMatrix H ξ).PosDef ∧
      IsMinOn (fun β ↦ discreteEmpiricalRisk H x y (fun g ↦ ‖g‖ ^ 2) 1
        (RKHS.kernelLinComb H ξ β)) Set.univ ![1 / 2] := by
  intro H ξ x y; have hk00 : RKHS.kernel H 0 0 1 = 1 := matern_kernel_diag _ 0
  refine ⟨posSemidef_maternThreeHalvesKernel (by norm_num : (0 : ℝ) < 5),
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (RKHS.sampleGramMatrix_isSymm H ξ)) fun α hα ↦ by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
          RKHS.sampleGramMatrix_apply, ξ, Matrix.cons_val_zero]; rw [hk00, one_mul]
        exact mul_self_pos.mpr fun h0 ↦ hα (funext fun i ↦ by fin_cases i; exact h0), ?_⟩
  rw [isMinOn_discreteEmpiricalRisk_nodal_iff H (by decide : 0 < 2) zero_le_one]
  ext i; fin_cases i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, ermGramMatrix_apply,
    ermRhs_apply, Fin.sum_univ_two, Fin.zero_eta, ξ, x, y, Matrix.cons_val_zero,
    Matrix.cons_val_one]; rw [hk00]; norm_num

/-- **Erratum 3 concrete infinite-dimensional witness on `ℓ²(ℕ)`**. -/
theorem ell2_spectralSpace_obstruction_witness
    (S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
    let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
    let ev : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    let hev_pos : ∀ n, 0 < ev n := fun _ ↦ by positivity
    (∃ h : lp (fun _ : ℕ ↦ ℝ) 2, h ∉ spectralSpaceSubmodule b ev hev_pos 1) ∧
    ¬ IsClosed (spectralSpaceSubmodule b ev hev_pos 1 : Set (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    ¬ (∀ h ∈ spectralSpaceSubmodule b ev hev_pos 1,
        1 * (spectralSpaceNorm b ev 1 h) ^ 2 ≤ ⟪S h, h⟫_ℝ) ∧
    (∃ h ∈ spectralSpaceSubmodule b ev hev_pos 1, ‖h‖ < spectralSpaceNorm b ev 1 h) := by
  intro b ev hev_pos
  have hev_zero : Tendsto ev cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]; simpa [ev, Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  exact ⟨exists_notMem_spectralSpaceSubmodule b ev hev_pos hev_zero one_pos,
    not_isClosed_spectralSpaceSubmodule b ev hev_pos hev_zero one_pos,
    not_spectral_pe_of_bounded b ev hev_pos hev_zero S one_pos one_pos,
    exists_norm_lt_spectralSpaceNorm b ev hev_pos hev_zero one_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2209_03804
