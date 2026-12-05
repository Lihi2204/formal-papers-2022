/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2212_05308.ControlSet
public import Papers.arxiv_2212_05308.PoincareControl
public import Papers.arxiv_2212_05308.PoincareFlow
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real
/-!
# Section 6 Planar Examples: Examples 6.2 and 6.3
Formalizes `Example 6.2` (`main.tex:1900-1951`) and `Example 6.3` (`main.tex:1967-1992`) from
Colonius, Santana, and Setti (`arXiv:2212.05308v1`) under standard Lean axioms:
1. **Shared planar diagonal infrastructure** on `EuclideanSpace ℝ (Fin 2)` (`euc2`, `exDiagA`,
   `exPlanarB`, `exPlanarU`, controllability for `lam₁ ≠ lam₂`, explicit propagator and Floquet
   data).
2. **Example 6.2** (`ex62A := exDiagA 1 (-1)`): Poincaré sphere vector field `\eqref{Ex6.2}`,
   upper-hemisphere equilibria, unique bounded control sets `D^a` and `D_P^a`, equator reduction,
   `HasFDerivAt` sphere linearizations at `e¹` and `e²`, and formal disproof of the `(2, 2)` entry
   `-1` error at `e²` (`main.tex:1936-1944`).
3. **Example 6.3** (`ex63A := exDiagA 1 2`): equilibrium `(-u, -u/2)`, bounded `D^a`, full
   reachable set `R(0) = E⁺ = ℝ²`, equator intersection `S^{2,0}`, Floquet subspaces `L(1)`,
   `L(2)`, and two-sided `S¹` asymptotics. -/
public section
namespace Papers.arxiv_2212_05308
open Filter Function MeasureTheory Module Module.End Polynomial Set Topology
open scoped ENNReal InnerProductSpace Topology
/-! ### 1. Shared planar diagonal infrastructure -/
section PlanarDiagInfra
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
/-- Embedding `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euc2 (x y : ℝ) : Euc 2 := WithLp.toLp 2 ![x, y]
theorem euc2_def (x y : ℝ) : euc2 x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp] theorem euc2_zero (x y : ℝ) : euc2 x y 0 = x := by simp [euc2_def]
@[simp] theorem euc2_one (x y : ℝ) : euc2 x y 1 = y := by simp [euc2_def]
private lemma euc2_eq_iff {u v : Euc 2} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩
/-- Constant diagonal planar operator `diag(lam₁, lam₂)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exDiagA (lam₁ lam₂ : ℝ) (_ : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![lam₁, lam₂])
theorem exDiagA_def (lam₁ lam₂ t : ℝ) :
    exDiagA lam₁ lam₂ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![lam₁, lam₂]) := by rfl
@[simp] theorem exDiagA_apply_zero (lam₁ lam₂ t : ℝ) (x : Euc 2) :
    exDiagA lam₁ lam₂ t x 0 = lam₁ * x 0 := by
  rw [exDiagA_def, Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two]
@[simp] theorem exDiagA_apply_one (lam₁ lam₂ t : ℝ) (x : Euc 2) :
    exDiagA lam₁ lam₂ t x 1 = lam₂ * x 1 := by
  rw [exDiagA_def, Matrix.toEuclideanCLM_apply_apply]; simp [Fin.sum_univ_two]
/-- Constant scalar-to-planar input operator `u ↦ (u, u)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def exPlanarB (_ : ℝ) : Euc 1 →L[ℝ] Euc 2 :=
  (Matrix.toEuclideanLin (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))).toContinuousLinearMap
theorem exPlanarB_def (t : ℝ) : exPlanarB t = (Matrix.toEuclideanLin
    (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))).toContinuousLinearMap := by rfl
@[simp] theorem exPlanarB_apply_zero (t : ℝ) (u : Euc 1) : exPlanarB t u 0 = u 0 := by
  simp [exPlanarB_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
@[simp] theorem exPlanarB_apply_one (t : ℝ) (u : Euc 1) : exPlanarB t u 1 = u 0 := by
  simp [exPlanarB_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Admissible control set `U = [-1, 1]` (`Metric.closedBall 0 1`) in `Euc 1`. -/
noncomputable def exPlanarU : Set (Euc 1) := Metric.closedBall 0 1
theorem exPlanarU_def : exPlanarU = Metric.closedBall (0 : Euc 1) 1 := by rfl
@[simp] theorem mem_exPlanarU_iff {u : Euc 1} : u ∈ exPlanarU ↔ |u 0| ≤ 1 := by
  simp [exPlanarU_def, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_sq_eq_abs]
theorem exDiagA_locallyIntegrable (lam₁ lam₂ : ℝ) : LocallyIntegrable (exDiagA lam₁ lam₂)
    volume := locallyIntegrable_const _
theorem exDiagA_periodic (lam₁ lam₂ T : ℝ) :
    Function.Periodic (exDiagA lam₁ lam₂) T := fun _ ↦ rfl
theorem exPlanarB_memLp : MemLp exPlanarB ⊤ volume := memLp_top_const _
theorem exPlanarB_periodic (T : ℝ) : Function.Periodic exPlanarB T := fun _ ↦ rfl
theorem exPlanarU_props :
    Bornology.IsBounded exPlanarU ∧ Convex ℝ exPlanarU ∧ (0 : Euc 1) ∈ interior exPlanarU :=
  ⟨Metric.isBounded_closedBall, convex_closedBall 0 1, interior_maximal
    Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
private lemma exDiagA_propagator_apply (lam₁ lam₂ t t₀ : ℝ) (x : Euc 2) :
    ODE.l1LinearPropagator (exDiagA lam₁ lam₂) t t₀ x =
      euc2 (Real.exp (lam₁ * (t - t₀)) * x 0) (Real.exp (lam₂ * (t - t₀)) * x 1) := by
  let y : ℝ → Euc 2 := fun r ↦
    (Real.exp (lam₁ * (r - t₀)) * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
    (Real.exp (lam₂ * (r - t₀)) * x 1) • EuclideanSpace.single 1 (1 : ℝ)
  have hy_eq (r : ℝ) : y r =
      euc2 (Real.exp (lam₁ * (r - t₀)) * x 0) (Real.exp (lam₂ * (r - t₀)) * x 1) :=
    euc2_eq_iff.mpr ⟨by simp [y], by simp [y]⟩
  have hy_cont : Continuous y :=
    ((show Continuous fun r ↦ Real.exp (lam₁ * (r - t₀)) * x 0 by fun_prop).smul
      continuous_const).add ((show Continuous fun r ↦ Real.exp (lam₂ * (r - t₀)) * x 1 by
      fun_prop).smul continuous_const)
  have hy_deriv (r : ℝ) : HasDerivAt y (exDiagA lam₁ lam₂ r (y r) + 0) r := by
    have hd (l c : ℝ) := ((((hasDerivAt_id r).sub_const t₀).const_mul l).exp.mul_const c)
    exact (((hd lam₁ (x 0)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      ((hd lam₂ (x 1)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_deriv
      (euc2_eq_iff.mpr ⟨by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y]; ring,
        by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y]; ring⟩)
  have hvoc := (ODE.l1VariationOfConstants_eq_iff_eq_add_intervalIntegral (a := min t₀ t)
    (b := max t₀ t) min_le_max ⟨min_le_left _ _, le_max_left _ _⟩ (exDiagA_locallyIntegrable
    lam₁ lam₂) (locallyIntegrable_const 0) hy_cont.continuousOn x).mp (fun r _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hy_deriv s)
        ((((exDiagA lam₁ lam₂ 0).continuous.comp hy_cont).add continuous_const).intervalIntegrable
          t₀ r), show y t₀ = x from (hy_eq t₀).trans (euc2_eq_iff.mpr (by simp)), add_sub_cancel])
    t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [ODE.l1VariationOfConstants_def] at hvoc
  simpa only [map_zero, intervalIntegral.integral_zero, add_zero, hy_eq t] using hvoc.symm
private lemma continuous_eq_zero_Icc02_of_ae {f : ℝ → ℝ} (hf : Continuous f)
    (hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), f t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 2) : f t₀ = 0 := by
  by_contra hne
  obtain ⟨δ, _, hball⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := t₀)) (|f t₀| / 2)
    (half_pos (abs_pos.mpr hne))
  have hvol := measure_mono_null (s := Icc (max 0 (t₀ - δ / 2)) (min 2 (t₀ + δ / 2)))
    (t := {t : ℝ | f t ≠ 0} ∩ Icc (0 : ℝ) 2) (fun t ht ↦ ⟨fun h0 ↦ by
      have hlt := hball (x := t) (by rw [Real.dist_eq, abs_lt]; exact
        ⟨by linarith [(le_max_right 0 (t₀ - δ / 2)).trans ht.1],
         by linarith [ht.2.trans (min_le_right 2 (t₀ + δ / 2))]⟩)
      rw [Real.dist_eq, h0, zero_sub, abs_neg] at hlt; linarith [abs_nonneg (f t₀)],
      (le_max_left 0 _).trans ht.1, ht.2.trans (min_le_left 2 _)⟩) (by
    rw [← Measure.restrict_apply' (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 2))]
    exact ae_iff.mp hae)
  rw [Real.volume_Icc] at hvol; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt_iff.mpr
    ⟨lt_min_iff.mpr ⟨by norm_num, by linarith [ht₀.1]⟩, lt_min_iff.mpr ⟨by linarith [ht₀.2],
      by linarith⟩⟩))).ne' hvol
private lemma exDiag_isUnconstrainedControllable {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) :
    IsUnconstrainedControllable (exDiagA lam₁ lam₂) exPlanarB := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [isUnconstrainedControllable_iff_linearIndependent_brunovskyRowLp
    (exDiagA_locallyIntegrable lam₁ lam₂) exPlanarB_memLp (exDiagA_periodic lam₁ lam₂ 1)
    (exPlanarB_periodic 1) zero_lt_one, linearIndependent_brunovskyRowLp_iff]; intro c hc
  have hc' : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      c 0 * Real.exp (-lam₁ * t) + c 1 * Real.exp (-lam₂ * t) = 0 := by
    rw [show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at hc; refine hc.mono fun t ht ↦ ?_
    have hw := (sum_smul_brunovskyRow_eq_zero_iff (exDiagA lam₁ lam₂) exPlanarB c t).mp
      ht (EuclideanSpace.single 0 1)
    change ⟪c, ODE.l1LinearPropagator (exDiagA lam₁ lam₂) 0 t
      (exPlanarB t (EuclideanSpace.single 0 1))⟫_ℝ = 0 at hw
    rw [show exPlanarB t (EuclideanSpace.single 0 1) = euc2 1 1 from euc2_eq_iff.mpr (by simp),
      exDiagA_propagator_apply, show euc2 (Real.exp (lam₁ * (0 - t)) * (euc2 1 1) 0)
        (Real.exp (lam₂ * (0 - t)) * (euc2 1 1) 1) = Real.exp (-lam₁ * t) •
        EuclideanSpace.single 0 (1 : ℝ) + Real.exp (-lam₂ * t) • EuclideanSpace.single 1 (1 : ℝ)
        from euc2_eq_iff.mpr
          (by constructor <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]),
      inner_add_right, inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right] at hw
    simp only [starRingEnd_apply, star_trivial, one_mul] at hw; linarith
  have h0 := continuous_eq_zero_Icc02_of_ae (by fun_prop) hc' (t₀ := 0) ⟨le_rfl, by norm_num⟩
  have h1 := continuous_eq_zero_Icc02_of_ae (by fun_prop) hc' (t₀ := 1) ⟨zero_le_one, by norm_num⟩
  simp only [mul_zero, Real.exp_zero, mul_one] at h0 h1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (show c 0 * (Real.exp (-lam₁) - Real.exp (-lam₂)) = 0 by
    have hc1 : c 1 = -c 0 := by linarith
    rw [hc1] at h1; linarith)).resolve_right
    (sub_ne_zero.mpr fun h ↦ hne (by linarith [Real.exp_injective h]))
  exact euc2_eq_iff.mpr ⟨hc0, by simp only [hc0, zero_add] at h0; exact h0⟩
private lemma exDiag_monodromy_charpoly (lam₁ lam₂ : ℝ) :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    (monodromyAt (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
      (exDiagA_periodic lam₁ lam₂ 1) 0 : Module.End ℝ (Euc 2)).charpoly =
      (X - C (Real.exp lam₁)) * (X - C (Real.exp lam₂)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩; let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hact (x : Euc 2) : monodromyAt (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
      (exDiagA_periodic lam₁ lam₂ 1) 0 x = euc2 (Real.exp lam₁ * x 0) (Real.exp lam₂ * x 1) := by
    rw [monodromyAt_zero, ODE.l1LinearPropagatorEquiv_apply, exDiagA_propagator_apply]; simp
  rw [← LinearMap.charpoly_toMatrix _ b, show LinearMap.toMatrix b b
      (monodromyAt (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
        (exDiagA_periodic lam₁ lam₂ 1) 0 : Module.End ℝ (Euc 2)) =
      Matrix.diagonal ![Real.exp lam₁, Real.exp lam₂] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply, hact],
    Matrix.charpoly_diagonal, Fin.prod_univ_two]; rfl
private lemma exDiag_floquetExponents_eq (lam₁ lam₂ : ℝ) :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    floquetExponents (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
      (exDiagA_periodic lam₁ lam₂ 1) = {lam₁, lam₂} := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hmult : floquetMultipliers (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
      (exDiagA_periodic lam₁ lam₂ 1) = {Real.exp lam₁, Real.exp lam₂} := by
    ext r; rw [mem_floquetMultipliers_iff, exDiag_monodromy_charpoly, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨z, hz, hr⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
        [exact ⟨(Real.exp lam₁ : ℂ), by simp, by simp⟩;
         exact ⟨(Real.exp lam₂ : ℂ), by simp, by simp⟩]⟩
    simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl | rfl <;> [left; right] <;>
      rw [← hr, Complex.coe_algebraMap, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [floquetExponents_def, hmult, Finset.image_insert, Finset.image_singleton, Real.log_exp,
    Real.log_exp, div_one, div_one]
private lemma exDiag_centerFiber_bot {lam₁ lam₂ : ℝ} (h1 : lam₁ ≠ 0) (h2 : lam₂ ≠ 0) :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    centerFiber (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
      (exDiagA_periodic lam₁ lam₂ 1) 0 = ⊥ := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩; dsimp only; by_contra hne
  have h0 := (zero_mem_floquetExponents_iff (A := exDiagA lam₁ lam₂)
    (hA := exDiagA_locallyIntegrable lam₁ lam₂) (T := 1)
    (hper := exDiagA_periodic lam₁ lam₂ 1)).mpr
    ((centerBundle_nontrivial_iff_exists_charpoly_root_norm_one _ _ 1 _).mp
      ((centerBundle_nontrivial_iff _ _ 1 _).mpr hne))
  rw [exDiag_floquetExponents_eq] at h0
  rcases Finset.mem_insert.mp h0 with h | h <;> [exact h1 h.symm;
    exact h2 (Finset.mem_singleton.mp h).symm]
private lemma poincareLift2_coords (x : Euc 2) (r : ℝ) :
    poincareLift 2 x r 0 = x 0 ∧ poincareLift 2 x r 1 = x 1 ∧ poincareLift 2 x r 2 = r :=
  ⟨poincareLift_castSucc 2 x r 0, poincareLift_castSucc 2 x r 1, poincareLift_last 2 x r⟩
private lemma exDiag_floquetSpace_eq {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    (τ : AddCircle (1 : ℝ)) :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    (floquetSpace (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
        (exDiagA_periodic lam₁ lam₂ 1) lam₁ τ : Set (Euc 2)) = {x : Euc 2 | x 1 = 0} ∧
    (floquetSpace (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
        (exDiagA_periodic lam₁ lam₂ 1) lam₂ τ : Set (Euc 2)) = {x : Euc 2 | x 0 = 0} := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let M : Module.End ℝ (Euc 2) := monodromyAt (exDiagA lam₁ lam₂)
    (exDiagA_locallyIntegrable lam₁ lam₂) 1 (exDiagA_periodic lam₁ lam₂ 1) τ
  have hact (x : Euc 2) : M x = euc2 (Real.exp lam₁ * x 0) (Real.exp lam₂ * x 1) := by
    induction τ using QuotientAddGroup.induction_on with | H s =>
      have hm := congrArg (fun f : Euc 2 ≃L[ℝ] Euc 2 ↦ f x) (monodromyAt_coe (exDiagA lam₁ lam₂)
        (exDiagA_locallyIntegrable lam₁ lam₂) 1 (exDiagA_periodic lam₁ lam₂ 1) s)
      change M x = _ at *; dsimp only [M]; rw [hm, ODE.l1LinearPropagatorEquiv_apply,
        exDiagA_propagator_apply]; simp [add_sub_cancel_right]
  have hcp : M.charpoly = (X - C (Real.exp lam₁)) * (X - C (Real.exp lam₂)) := by
    dsimp only [M]; rw [charpoly_monodromyAt_eq]; exact exDiag_monodromy_charpoly lam₁ lam₂
  have hpow (m : ℕ) (a : ℝ) (v : Euc 2) : ((M - a • 1) ^ m) v =
      euc2 ((Real.exp lam₁ - a) ^ m * v 0) ((Real.exp lam₂ - a) ^ m * v 1) := by
    induction m with
    | zero => exact euc2_eq_iff.mpr (by simp)
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih]
                   exact euc2_eq_iff.mpr ⟨by simp [hact]; ring, by simp [hact]; ring⟩
  have hmain : ∀ {γ a : ℝ} {idx : Fin 2},
      (γ = lam₁ ∧ a = Real.exp lam₁ ∧ idx = 1) ∨ (γ = lam₂ ∧ a = Real.exp lam₂ ∧ idx = 0) →
      (floquetSpace (exDiagA lam₁ lam₂) (exDiagA_locallyIntegrable lam₁ lam₂) 1
        (exDiagA_periodic lam₁ lam₂ 1) γ τ : Set (Euc 2)) = {x : Euc 2 | x idx = 0} := by
    intro γ a idx hcase; refine Set.ext fun x ↦ ?_
    rw [SetLike.mem_coe, Set.mem_ofPred_eq, floquetSpace_eq_biSup_charpoly_realGenEigenspace]
    refine ⟨fun hx ↦ ?_, fun hidx ↦ ?_⟩
    · induction hx using Submodule.iSup_induction' with
      | mem μ y hy =>
        by_cases hcond : aeval μ M.charpoly = 0 ∧ Real.log ‖μ‖ / 1 = γ
        · have hy' : y ∈ realGenEigenspace M μ ⊤ := by simpa [M, hcond] using hy
          have hcond1 := hcond.1; rw [hcp, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C,
            mul_eq_zero, sub_eq_zero, sub_eq_zero] at hcond1
          have hμ_eq : μ = (a : ℂ) := by
            rcases hcond1 with rfl | rfl <;> rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · rfl
            · exact absurd (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hcond.2) hne
            · exact absurd (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hcond.2)
                hne.symm
            · rfl
          rw [hμ_eq, realGenEigenspace_ofReal, Module.End.mem_genEigenspace] at hy'
          obtain ⟨k, _, hker⟩ := hy'; have hk := congrArg (fun v : Euc 2 ↦ v idx)
            (LinearMap.mem_ker.mp hker); rw [hpow] at hk
          change (euc2 _ _ idx : ℝ) = (0 : Euc 2) idx at hk; simp only [PiLp.zero_apply] at hk
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rw [euc2_one] at hk; exact (mul_eq_zero.mp hk).resolve_left
              (pow_ne_zero k (sub_ne_zero.mpr fun h ↦ hne (Real.exp_injective h).symm))
          · rw [euc2_zero] at hk; exact (mul_eq_zero.mp hk).resolve_left
              (pow_ne_zero k (sub_ne_zero.mpr fun h ↦ hne (Real.exp_injective h)))
        · simp only [M, hcond, iSup_false, Submodule.mem_bot] at hy; simp [hy]
      | zero => simp
      | add _ _ _ _ hx hy => simp [hx, hy]
    · have hexp : aeval (a : ℂ) M.charpoly = 0 ∧ Real.log ‖(a : ℂ)‖ / 1 = γ := by
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by rw [hcp]; simp, by simp⟩
      refine Submodule.mem_iSup_of_mem (a : ℂ) (Submodule.mem_iSup_of_mem hexp ?_)
      rw [realGenEigenspace_ofReal, Module.End.mem_genEigenspace]
      refine ⟨1, le_top, LinearMap.mem_ker.mpr (pow_one (M - a • 1) ▸ PiLp.ext fun i ↦ ?_)⟩
      fin_cases i <;> [change (M x) 0 - a * x 0 = 0; change (M x) 1 - a * x 1 = 0] <;>
        [rw [hact, euc2_zero]; rw [hact, euc2_one]] <;>
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp_all
  exact ⟨hmain (Or.inl ⟨rfl, rfl, rfl⟩), hmain (Or.inr ⟨rfl, rfl, rfl⟩)⟩
end PlanarDiagInfra
/-! ### 2. Example 6.2: planar saddle on the Poincaré sphere -/
section Example62
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
/-- Homogeneous state operator `A = diag(1, -1)` of Example 6.2 (`main.tex:1903`). -/
noncomputable def ex62A : ℝ → Euc 2 →L[ℝ] Euc 2 := exDiagA 1 (-1)
theorem ex62A_def : ex62A = exDiagA 1 (-1) := by rfl
@[simp] theorem ex62A_apply_zero (t : ℝ) (x : Euc 2) : ex62A t x 0 = x 0 := by
  rw [ex62A_def, exDiagA_apply_zero, one_mul]
@[simp] theorem ex62A_apply_one (t : ℝ) (x : Euc 2) : ex62A t x 1 = -x 1 := by
  rw [ex62A_def, exDiagA_apply_one, neg_one_mul]
theorem ex62A_locallyIntegrable : LocallyIntegrable ex62A volume :=
  ex62A_def ▸ exDiagA_locallyIntegrable 1 (-1)
theorem ex62A_periodic (T : ℝ) : Function.Periodic ex62A T := fun _ ↦ rfl
/-- Exact componentwise Poincaré sphere vector field `\eqref{Ex6.2}` (`main.tex:1908-1915`). -/
theorem ex62_poincareVectorField_coords (u : ℝ → Euc 1) (t : ℝ) (w : Euc 3) :
    let s₁ := w 0; let s₂ := w 1; let s₃ := w 2; let uv := (u t) 0
    let vf := poincareVectorField ex62A exPlanarB u t w
    vf 0 = (1 - s₁ ^ 2 + s₂ ^ 2 - uv * (s₁ * s₃ + s₂ * s₃)) * s₁ + uv * s₃ ∧
    vf 1 = (-1 - s₁ ^ 2 + s₂ ^ 2 - uv * (s₁ * s₃ + s₂ * s₃)) * s₂ + uv * s₃ ∧
    vf 2 = (-s₁ ^ 2 + s₂ ^ 2 - uv * (s₁ * s₃ + s₂ * s₃)) * s₃ := by
  dsimp only
  have hpi : ∀ z : Euc 2, ⟪poincareProj 2 w, z⟫_ℝ = w 0 * z 0 + w 1 * z 1 := fun z ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hB0 : exPlanarB t (EuclideanSpace.single 0 1) = euc2 1 1 := euc2_eq_iff.mpr (by simp)
  have heq : poincareVectorField ex62A exPlanarB u t w = poincareLift 2
      ((ex62A t (poincareProj 2 w) - ⟪poincareProj 2 w, ex62A t (poincareProj 2 w)⟫_ℝ •
          poincareProj 2 w) + ((u t) 0) • (-(⟪poincareProj 2 w, exPlanarB t
            (EuclideanSpace.single 0 1)⟫_ℝ * w 2) • poincareProj 2 w +
            w 2 • exPlanarB t (EuclideanSpace.single 0 1)))
      (-(⟪poincareProj 2 w, ex62A t (poincareProj 2 w)⟫_ℝ * w 2) + ((u t) 0) *
        (-(⟪poincareProj 2 w, exPlanarB t (EuclideanSpace.single 0 1)⟫_ℝ * w 2 ^ 2))) := by
    conv_lhs => rw [(poincareLift_poincareProj_last 2 w).symm, poincareVectorField_poincareLift]
    simp [Finset.univ_unique]
  rw [heq]; refine ⟨?_, ?_, ?_⟩
  · change (poincareLift 2 _ _) (0 : Fin 2).castSucc = _; rw [poincareLift_castSucc]
    simp [hpi, hB0]; ring
  · change (poincareLift 2 _ _) (1 : Fin 2).castSucc = _; rw [poincareLift_castSucc]
    simp [hpi, hB0]; ring
  · change (poincareLift 2 _ _) (Fin.last 2) = _; rw [poincareLift_last]; simp [hpi, hB0]; ring
/-- Equilibria of `\eqref{Ex6.2}` in `poincareUpperHemisphere 2`: unique north pole for `u = 0`,
and unique `poincarePointHomeomorph 2 (euc2 (-u) u)` for `u ≠ 0` (`main.tex:1916-1917`). -/
theorem ex62_upperHemisphere_equilibria (u0 : ℝ) (s : poincareUpperHemisphere 2) :
    (poincareVectorField ex62A exPlanarB
        (fun _ ↦ EuclideanSpace.single 0 u0) 0 (s.1 : Euc 3) = 0 ↔
      s = poincarePointHomeomorph 2 (euc2 (-u0) u0)) ∧
    (u0 = 0 → (poincareVectorField ex62A exPlanarB (fun _ ↦ EuclideanSpace.single 0 u0) 0
        (s.1 : Euc 3) = 0 ↔ s = poincareNorthPole 2)) ∧
    (u0 ≠ 0 → poincareVectorField ex62A exPlanarB (fun _ ↦ EuclideanSpace.single 0 u0) 0
        ((poincareNorthPole 2 : PoincareSphere 2) : Euc 3) ≠ 0) := by
  let x := (poincarePointHomeomorph 2).symm s; set c := (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹
  have hs_eq : (s.1 : Euc 3) = c • poincareLift 2 x 1 := by
    conv_lhs => rw [← (poincarePointHomeomorph 2).apply_symm_apply s]
    exact coe_coe_poincarePointHomeomorph_apply 2 x
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hu_val : (EuclideanSpace.single (0 : Fin 1) u0) 0 = u0 := by simp
  have hvf_iff : poincareVectorField ex62A exPlanarB (fun _ ↦ EuclideanSpace.single 0 u0) 0
      (s.1 : Euc 3) = 0 ↔ x 0 = -u0 ∧ x 1 = u0 := by
    obtain ⟨h0, h1, h2⟩ := ex62_poincareVectorField_coords
      (fun _ ↦ EuclideanSpace.single 0 u0) 0 (s.1 : Euc 3)
    obtain ⟨hpl0, hpl1, hpl2⟩ := poincareLift2_coords x 1
    have hproj : (s.1 : Euc 3) 0 = c * x 0 ∧ (s.1 : Euc 3) 1 = c * x 1 ∧
        (s.1 : Euc 3) 2 = c := by
      rw [hs_eq]; refine ⟨?_, ?_, ?_⟩ <;> simp [PiLp.smul_apply, smul_eq_mul, hpl0, hpl1, hpl2]
    refine ⟨fun hvf ↦ ?_, fun ⟨hx0, hx1⟩ ↦ PiLp.ext fun i ↦ ?_⟩
    · have hvf0 := congrArg (fun v : Euc 3 ↦ v 0) hvf; change _ = 0 at hvf0
      have hvf1 := congrArg (fun v : Euc 3 ↦ v 1) hvf; change _ = 0 at hvf1
      have hvf2 := congrArg (fun v : Euc 3 ↦ v 2) hvf; change _ = 0 at hvf2
      rw [h0, hu_val] at hvf0; rw [h1, hu_val] at hvf1; rw [h2, hu_val] at hvf2
      have hq : -((s.1 : Euc 3) 0) ^ 2 + ((s.1 : Euc 3) 1) ^ 2 -
          u0 * ((s.1 : Euc 3) 0 * (s.1 : Euc 3) 2 + (s.1 : Euc 3) 1 * (s.1 : Euc 3) 2) = 0 :=
        (mul_eq_zero.mp hvf2).resolve_right (by rw [hproj.2.2]; exact hc_pos.ne')
      have hs0' : (s.1 : Euc 3) 0 + u0 * (s.1 : Euc 3) 2 = 0 := by
        linear_combination hvf0 - (s.1 : Euc 3) 0 * hq
      have hs1' : -(s.1 : Euc 3) 1 + u0 * (s.1 : Euc 3) 2 = 0 := by
        linear_combination hvf1 - (s.1 : Euc 3) 1 * hq
      rw [hproj.1, hproj.2.2] at hs0'; rw [hproj.2.1, hproj.2.2] at hs1'
      have hx0' : c * (x 0 + u0) = 0 := by linarith
      have hx1' : c * (-x 1 + u0) = 0 := by linarith
      exact ⟨by linarith [(mul_eq_zero.mp hx0').resolve_left hc_pos.ne'],
        by linarith [(mul_eq_zero.mp hx1').resolve_left hc_pos.ne']⟩
    · fin_cases i <;> [change (poincareVectorField _ _ _ 0 (s.1 : Euc 3)) 0 = 0;
        change (poincareVectorField _ _ _ 0 (s.1 : Euc 3)) 1 = 0;
        change (poincareVectorField _ _ _ 0 (s.1 : Euc 3)) 2 = 0] <;>
        [rw [h0]; rw [h1]; rw [h2]] <;>
        (rw [hu_val, show (s.1 : Euc 3) 0 = -u0 * c by rw [hproj.1, hx0]; ring,
          show (s.1 : Euc 3) 1 = u0 * c by rw [hproj.2.1, hx1]; ring, hproj.2.2]; ring)
  have hs_eq_iff : s = poincarePointHomeomorph 2 (euc2 (-u0) u0) ↔ x 0 = -u0 ∧ x 1 = u0 := by
    rw [← (poincarePointHomeomorph 2).symm.injective.eq_iff, Homeomorph.symm_apply_apply]
    exact euc2_eq_iff
  refine ⟨hvf_iff.trans hs_eq_iff.symm, fun hu0 ↦ ?_, fun hu0 hnp ↦ ?_⟩
  · subst hu0; rw [hvf_iff, hs_eq_iff.symm, show euc2 (-0 : ℝ) 0 = 0 from euc2_eq_iff.mpr
      (by simp), poincarePointHomeomorph_zero]
  · obtain ⟨h0, -, -⟩ := ex62_poincareVectorField_coords
      (fun _ ↦ EuclideanSpace.single 0 u0) 0 ((poincareNorthPole 2 : PoincareSphere 2) : Euc 3)
    have hnp0 := congrArg (fun v : Euc 3 ↦ v 0) hnp; change _ = 0 at hnp0
    rw [coe_coe_poincareNorthPole] at h0 hnp0
    obtain ⟨h0_pl, h1_pl, h2_pl⟩ := poincareLift2_coords (0 : Euc 2) 1
    simp only [PiLp.zero_apply] at h0_pl h1_pl
    rw [h0, h0_pl, h1_pl, h2_pl, hu_val] at hnp0; exact hu0 (by linarith)
/-- Controllability, Floquet exponents `{-1, 1}`, and unique bounded control sets `D^a` and
`D_P^a = e_P(D^a)` for Example 6.2 (`main.tex:1917-1922`). -/
theorem ex62_controlSet_characterization :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    IsUnconstrainedControllable ex62A exPlanarB ∧
    floquetExponents ex62A ex62A_locallyIntegrable 1 (ex62A_periodic 1) = {-1, 1} ∧
    (0 : ℝ) ∉ floquetExponents ex62A ex62A_locallyIntegrable 1 (ex62A_periodic 1) ∧
    (∃! D : Set (AddCircle (1 : ℝ) × Euc 2),
      IsAutonomizedControlSet ex62A exPlanarB exPlanarU 1 D ∧ (interior D).Nonempty) ∧
    IsAutonomizedControlSet ex62A exPlanarB exPlanarU 1
      (autonomizedControlSet ex62A exPlanarB exPlanarU 1) ∧
    (interior (autonomizedControlSet ex62A exPlanarB exPlanarU 1)).Nonempty ∧
    Bornology.IsBounded (autonomizedControlSet ex62A exPlanarB exPlanarU 1) ∧
    (∃! D_P : Set (AddCircle (1 : ℝ) × poincareUpperHemisphere 2),
      IsControlSet (poincareUpperAutonomizedTrajectory ex62A exPlanarB
        ex62A_locallyIntegrable exPlanarB_memLp 1)
        (admissibleControls exPlanarU) D_P ∧ (interior D_P).Nonempty) ∧
    IsControlSet (poincareUpperAutonomizedTrajectory ex62A exPlanarB
      ex62A_locallyIntegrable exPlanarB_memLp 1)
      (admissibleControls exPlanarU) (poincareControlSet ex62A exPlanarB exPlanarU 1) ∧
    (interior (poincareControlSet ex62A exPlanarB exPlanarU 1)).Nonempty ∧
    poincareControlSet ex62A exPlanarB exPlanarU 1 =
      poincareHomeomorph 1 2 '' autonomizedControlSet ex62A exPlanarB exPlanarU 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hA := ex62A_locallyIntegrable; have hAper := ex62A_periodic 1
  have hB := exPlanarB_memLp; have hBper := exPlanarB_periodic 1
  obtain ⟨hU_bdd, hU_conv, hU_0⟩ := exPlanarU_props
  have hctrl := exDiag_isUnconstrainedControllable (show (1 : ℝ) ≠ -1 by norm_num)
  have hfl : floquetExponents ex62A hA 1 hAper = {-1, 1} := by
    rw [show floquetExponents ex62A hA 1 hAper = {1, -1} from exDiag_floquetExponents_eq 1 (-1),
      Finset.pair_comm]
  have hDuniq := existsUnique_isAutonomizedControlSet_interior_nonempty
    hA hB hAper hBper hU_conv hU_0 hctrl
  have hD := isAutonomizedControlSet_autonomizedControlSet hA hB hAper hBper hU_0 hctrl
  have hDint := nonempty_interior_autonomizedControlSet hA hB hAper hBper hU_0 hctrl
  have hDbdd := (isBounded_autonomizedControlSet_iff_centerFiber_eq_bot
    hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl).mpr
    (exDiag_centerFiber_bot (lam₁ := 1) (lam₂ := -1) one_ne_zero (by norm_num))
  have hPuniq := existsUnique_isControlSet_poincareUpper_interior_nonempty
    hA hB hAper hBper hU_conv hU_0 hctrl
  obtain ⟨-, -, hP, -, -, -⟩ :=
    poincareControlSet_characterization hA hB hAper hBper hU_bdd hU_conv hU_0 hctrl
  have hPint : (interior (poincareControlSet ex62A exPlanarB exPlanarU 1)).Nonempty := by
    rw [interior_poincareControlSet_eq]
    exact hDint.image _
  exact ⟨hctrl, hfl, by rw [hfl]; simp, hDuniq, hD, hDint, hDbdd, hPuniq, hP, hPint,
    poincareControlSet_def _ _ _ _⟩
/-- Equator reduction of `\eqref{Ex6.2}` at `s₃ = 0`, its four equilibria `(±1, 0, 0)` and
`(0, ±1, 0)`, and the equator linearizations `ẋ₂ = -2 x₂` at `e¹` and `ẋ₁ = 2 x₁` at `e²`
(`main.tex:1922-1933`). -/
theorem ex62_equator_reduction_and_linearization (u : ℝ → Euc 1) (t : ℝ) :
    (∀ s : PoincareSphere 2, s ∈ poincareEquator 2 →
      let s₁ := (s : Euc 3) 0; let s₂ := (s : Euc 3) 1
      let vf := poincareVectorField ex62A exPlanarB u t (s : Euc 3)
      vf 0 = 2 * s₂ ^ 2 * s₁ ∧ vf 1 = -2 * s₁ ^ 2 * s₂ ∧ vf 2 = 0) ∧
    (∀ s : PoincareSphere 2, s ∈ poincareEquator 2 →
      (poincareVectorField ex62A exPlanarB u t (s : Euc 3) = 0 ↔
        (s : Euc 3) = WithLp.toLp 2 ![1, 0, 0] ∨ (s : Euc 3) = WithLp.toLp 2 ![-1, 0, 0] ∨
        (s : Euc 3) = WithLp.toLp 2 ![0, 1, 0] ∨ (s : Euc 3) = WithLp.toLp 2 ![0, -1, 0])) ∧
    HasDerivAt (fun x₂ : ℝ ↦ 2 * (x₂ ^ 2 - 1) * x₂) (-2) 0 ∧
    HasDerivAt (fun x₁ : ℝ ↦ 2 * (1 - x₁ ^ 2) * x₁) 2 0 := by
  have hsphere (s : PoincareSphere 2) (hs : s ∈ poincareEquator 2) :
      ((s : Euc 3) 0) ^ 2 + ((s : Euc 3) 1) ^ 2 = 1 ∧ (s : Euc 3) 2 = 0 := by
    have hsq : ‖(s : Euc 3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere s]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have h2 : (s : Euc 3) 2 = 0 := mem_poincareEquator_iff.mp hs
    exact ⟨by rw [h2] at hsq; linarith, h2⟩
  have hred (s : PoincareSphere 2) (hs : s ∈ poincareEquator 2) :
      (poincareVectorField ex62A exPlanarB u t (s : Euc 3)) 0 =
        2 * ((s : Euc 3) 1) ^ 2 * (s : Euc 3) 0 ∧
      (poincareVectorField ex62A exPlanarB u t (s : Euc 3)) 1 =
        -2 * ((s : Euc 3) 0) ^ 2 * (s : Euc 3) 1 ∧
      (poincareVectorField ex62A exPlanarB u t (s : Euc 3)) 2 = 0 := by
    obtain ⟨hnorm, h2⟩ := hsphere s hs
    obtain ⟨h0, h1, h2'⟩ := ex62_poincareVectorField_coords u t (s : Euc 3)
    refine ⟨?_, ?_, by rw [h2', h2]; ring⟩ <;> [rw [h0, h2]; rw [h1, h2]] <;>
      simp only [mul_zero, add_zero, sub_zero] <;>
      [rw [show (1 : ℝ) - ((s : Euc 3) 0) ^ 2 + ((s : Euc 3) 1) ^ 2 =
          2 * ((s : Euc 3) 1) ^ 2 by linarith];
       rw [show (-1 : ℝ) - ((s : Euc 3) 0) ^ 2 + ((s : Euc 3) 1) ^ 2 =
          -2 * ((s : Euc 3) 0) ^ 2 by linarith]]
  refine ⟨hred, fun s hs ↦ ?_,
    ((((hasDerivAt_id (0 : ℝ)).pow 2).sub_const 1).const_mul (2 : ℝ) |>.mul
      (hasDerivAt_id (0 : ℝ))).congr_deriv (by norm_num),
    ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).const_mul
      (2 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by norm_num)⟩
  obtain ⟨hnorm, h2⟩ := hsphere s hs; obtain ⟨r0, r1, r2⟩ := hred s hs
  have hvf : poincareVectorField ex62A exPlanarB u t (s : Euc 3) = 0 ↔
      (s : Euc 3) 0 * (s : Euc 3) 1 = 0 := by
    refine ⟨fun h0_eq' ↦ ?_, fun hprod ↦ PiLp.ext fun i ↦ ?_⟩
    · have hv0 := congrArg (fun v : Euc 3 ↦ v 0) h0_eq'; change _ = 0 at hv0; rw [r0] at hv0
      rcases mul_eq_zero.mp (show ((s : Euc 3) 1) ^ 2 * (s : Euc 3) 0 = 0 by linarith) with
        hs1sq | hs0 <;> [rw [sq_eq_zero_iff.mp hs1sq, mul_zero]; rw [hs0, zero_mul]]
    · fin_cases i <;> [change (poincareVectorField ex62A exPlanarB u t (s : Euc 3)) 0 = 0;
        change (poincareVectorField ex62A exPlanarB u t (s : Euc 3)) 1 = 0;
        change (poincareVectorField ex62A exPlanarB u t (s : Euc 3)) 2 = 0]
      · rw [r0]; linear_combination 2 * (s : Euc 3) 1 * hprod
      · rw [r1]; linear_combination -2 * (s : Euc 3) 0 * hprod
      · exact r2
  rw [hvf]; refine ⟨fun hprod ↦ ?_, fun h ↦ by rcases h with h | h | h | h <;> rw [h] <;> simp⟩
  rcases mul_eq_zero.mp hprod with hs0 | hs1
  · rcases sq_eq_one_iff.mp (by nlinarith : ((s : Euc 3) 1) ^ 2 = 1) with hs1 | hs1 <;>
      [right; right] <;> [right; right] <;> [left; right] <;>
      (ext i; fin_cases i <;> simp [hs0, hs1, h2])
  · rcases sq_eq_one_iff.mp (by nlinarith : ((s : Euc 3) 0) ^ 2 = 1) with hs0 | hs0 <;>
      [left; right] <;> [skip; left] <;> (ext i; fin_cases i <;> simp [hs0, hs1, h2])
private lemma hasFDerivAt_sqrt_one_sub_sq :
    HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2))
      (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
  have harg : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 - p.1 ^ 2 - p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) :=
    (((hasFDerivAt_const (1 : ℝ) (0, 0)).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).pow 2)).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).pow 2)).congr_fderiv (by simp)
  exact ((Real.hasDerivAt_sqrt
    (by norm_num : (1 - (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2) ≠ 0)).comp_hasFDerivAt
    (0, 0) harg).congr_fderiv (by simp)
/-- Coordinate linearization continuous linear map `((a, b), (c, d))` on `ℝ × ℝ`. -/
def lin2CLM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem lin2CLM_def (a b c d : ℝ) : lin2CLM a b c d =
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl
@[simp] theorem lin2CLM_apply (a b c d x y : ℝ) :
    lin2CLM a b c d (x, y) = (a * x + b * y, c * x + d * y) := by simp [lin2CLM_def]
private lemma ex62_fderiv_chart (u0 a sgn : ℝ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
      let s := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
      ((a + sgn * (-s ^ 2 + p.1 ^ 2) - u0 * (s * p.2 + p.1 * p.2)) * p.1 + u0 * p.2,
       (sgn * (-s ^ 2 + p.1 ^ 2) - u0 * (s * p.2 + p.1 * p.2)) * p.2)
    HasFDerivAt F (lin2CLM (a + sgn * (-1)) u0 0 (sgn * (-1))) (0, 0) := by
  intro F; let sfn : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
  have hs : HasFDerivAt sfn (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := hasFDerivAt_sqrt_one_sub_sq
  have hs0 : sfn (0, 0) = 1 := by simp [sfn]
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
  have hsn := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))
  have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ sgn * (-(sfn p) ^ 2 + p.1 ^ 2))
      (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := ((((hs.pow 2).neg.congr_fderiv (by simp) :
        HasFDerivAt (fun p ↦ -(sfn p) ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0)).add
        (((hf.pow 2).congr_fderiv (by simp) :
          HasFDerivAt (fun p ↦ p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0)))).const_smul
        sgn).congr_fderiv (by simp)
  have hmix : HasFDerivAt (fun p : ℝ × ℝ ↦ u0 * (sfn p * p.2 + p.1 * p.2))
      ((u0 • ContinuousLinearMap.snd ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℝ) (0, 0) :=
    ((((hs.mul hsn).congr_fderiv (by simp [hs0]) : HasFDerivAt (fun p ↦ sfn p * p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0)).add (((hf.mul hsn).congr_fderiv (by simp) :
        HasFDerivAt (fun p ↦ p.1 * p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0)))).const_mul u0).congr_fderiv
      (by simp)
  have hcoeff2 := (hsq.sub hmix).congr_fderiv (by simp : (0 : ℝ × ℝ →L[ℝ] ℝ) -
    (u0 • ContinuousLinearMap.snd ℝ ℝ ℝ) = -(u0 • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hcoeff1 := (((hasFDerivAt_const a (0, 0)).add hsq).sub hmix).congr_fderiv (by simp :
    (0 : ℝ × ℝ →L[ℝ] ℝ) + 0 - (u0 • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      -(u0 • ContinuousLinearMap.snd ℝ ℝ ℝ))
  exact (((hcoeff1.mul hf).add (hsn.const_mul u0)).prodMk (hcoeff2.mul hsn)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by simp [lin2CLM_def, hs0])
/-- Exact `HasFDerivAt` sphere linearizations of `\eqref{Ex6.2}` at `e¹ = (1, 0, 0)` and
`e² = (0, 1, 0)`, together with eigenvalues and eigenvectors (`main.tex:1934-1945`). -/
theorem ex62_sphere_linearizations (u0 : ℝ) :
    let J₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, u0], ![0, -1]]
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, u0], ![0, 1]]
    HasFDerivAt (fun p : ℝ × ℝ ↦
      let s := WithLp.toLp 2 ![Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2), p.1, p.2]
      let vf := poincareVectorField ex62A exPlanarB (fun _ ↦ EuclideanSpace.single 0 u0) 0 s
      (vf 1, vf 2)) (lin2CLM (-2) u0 0 (-1)) (0, 0) ∧
    HasFDerivAt (fun p : ℝ × ℝ ↦
      let s := WithLp.toLp 2 ![p.1, Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2), p.2]
      let vf := poincareVectorField ex62A exPlanarB (fun _ ↦ EuclideanSpace.single 0 u0) 0 s
      (vf 0, vf 2)) (lin2CLM 2 u0 0 1) (0, 0) ∧
    (∀ p : ℝ × ℝ, lin2CLM (-2) u0 0 (-1) p = (J₁.mulVec ![p.1, p.2] 0, J₁.mulVec ![p.1, p.2] 1)) ∧
    (∀ p : ℝ × ℝ, lin2CLM 2 u0 0 1 p = (J₂.mulVec ![p.1, p.2] 0, J₂.mulVec ![p.1, p.2] 1)) ∧
    (∀ x : ℝ, J₁.mulVec ![x, 0] = (-2 : ℝ) • ![x, 0] ∧
      J₁.mulVec ![u0 * x, x] = (-1 : ℝ) • ![u0 * x, x]) ∧
    (∀ x : ℝ, J₂.mulVec ![x, 0] = (2 : ℝ) • ![x, 0] ∧
      J₂.mulVec ![-u0 * x, x] = (1 : ℝ) • ![-u0 * x, x]) := by
  intro J₁ J₂; have hu0 : (EuclideanSpace.single (0 : Fin 1) u0) 0 = u0 := by simp
  have hv3 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : Euc 3) 0 = a ∧
      (WithLp.toLp 2 ![a, b, c] : Euc 3) 1 = b ∧ (WithLp.toLp 2 ![a, b, c] : Euc 3) 2 = c :=
    ⟨rfl, rfl, rfl⟩
  have heq₁ : (fun p : ℝ × ℝ ↦
      let s := WithLp.toLp 2 ![Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2), p.1, p.2]
      let vf := poincareVectorField ex62A exPlanarB (fun _ ↦ EuclideanSpace.single 0 u0) 0 s
      (vf 1, vf 2)) = fun p : ℝ × ℝ ↦ let s := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
      ((-1 + 1 * (-s ^ 2 + p.1 ^ 2) - u0 * (s * p.2 + p.1 * p.2)) * p.1 + u0 * p.2,
       (1 * (-s ^ 2 + p.1 ^ 2) - u0 * (s * p.2 + p.1 * p.2)) * p.2) := funext fun p ↦ by
    obtain ⟨_, h1, h2⟩ := ex62_poincareVectorField_coords (fun _ ↦ EuclideanSpace.single 0 u0) 0
      (WithLp.toLp 2 ![Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2), p.1, p.2])
    obtain ⟨c0, c1, c2⟩ := hv3 (Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) p.1 p.2
    exact Prod.ext (by dsimp only; rw [h1, hu0, c0, c1, c2]; ring)
      (by dsimp only; rw [h2, hu0, c0, c1, c2]; ring)
  have heq₂ : (fun p : ℝ × ℝ ↦
      let s := WithLp.toLp 2 ![p.1, Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2), p.2]
      let vf := poincareVectorField ex62A exPlanarB (fun _ ↦ EuclideanSpace.single 0 u0) 0 s
      (vf 0, vf 2)) = fun p : ℝ × ℝ ↦ let s := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
      ((1 + (-1) * (-s ^ 2 + p.1 ^ 2) - u0 * (s * p.2 + p.1 * p.2)) * p.1 + u0 * p.2,
       ((-1) * (-s ^ 2 + p.1 ^ 2) - u0 * (s * p.2 + p.1 * p.2)) * p.2) := funext fun p ↦ by
    obtain ⟨h0, _, h2⟩ := ex62_poincareVectorField_coords (fun _ ↦ EuclideanSpace.single 0 u0) 0
      (WithLp.toLp 2 ![p.1, Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2), p.2])
    obtain ⟨c0, c1, c2⟩ := hv3 p.1 (Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)) p.2
    exact Prod.ext (by dsimp only; rw [h0, hu0, c0, c1, c2]; ring)
      (by dsimp only; rw [h2, hu0, c0, c1, c2]; ring)
  refine ⟨heq₁ ▸ (ex62_fderiv_chart u0 (-1) 1).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp; norm_num),
    heq₂ ▸ (ex62_fderiv_chart u0 1 (-1)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp; norm_num),
    fun p ↦ by ext <;> simp [lin2CLM_def, J₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun p ↦ by ext <;> simp [lin2CLM_def, J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    fun x ↦ ⟨by ext j; fin_cases j <;> simp [J₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      by ext j; fin_cases j <;> simp [J₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩,
    fun x ↦ ⟨by ext j; fin_cases j <;> simp [J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      by ext j; fin_cases j <;> simp [J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩⟩
/-- Formal disproof of the compiled erratum at `main.tex:1936-1944`: the paper writes `Matrix.of
![![2, u], ![0, -1]]` at `e² = (0, 1, 0)`, whereas the true `(2, 2)` entry is `+1 ≠ -1`, `-1` is
not an eigenvalue, and `(-u * x, x)ᵀ` is an eigenvector with eigenvalue `+1` (not `-1`). -/
theorem ex62_linearization_e2_erratum (u0 : ℝ) :
    let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, u0], ![0, 1]]
    J₂ 1 1 ≠ (-1 : ℝ) ∧ Matrix.charpoly J₂ ≠ (X - C 2) * (X - C (-1)) ∧
    ¬ Module.End.HasEigenvalue (Matrix.toLin' J₂) (-1 : ℝ) ∧
    ∀ x : ℝ, x ≠ 0 → J₂.mulVec ![-u0 * x, x] ≠ (-1 : ℝ) • ![-u0 * x, x] := by
  intro J₂; refine ⟨by simp [J₂]; norm_num, fun h ↦ ?_, fun h ↦ ?_, fun x hx heq ↦ ?_⟩
  · have hcp : Matrix.charpoly J₂ = (X - C 2) * (X - C 1) := by
      rw [Matrix.charpoly_fin_two]; simp [J₂, Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    rw [hcp] at h; have hev := congrArg (Polynomial.eval (-1 : ℝ)) h; simp at hev; norm_num at hev
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hv' : J₂.mulVec v = (-1 : ℝ) • v := hv.apply_eq_smul
    have h1 := congrFun hv' 1; simp [J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    have h1z : v 1 = 0 := by linarith
    have h0 := congrFun hv' 0
    simp [J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1z] at h0
    have h0z : v 0 = 0 := by linarith
    exact hv.2 (by ext i; fin_cases i <;> assumption)
  · have h1 := congrFun heq 1; simp [J₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    exact hx (by linarith)
end Example62
/-! ### 3. Example 6.3: planar unstable node and equator limit behavior -/
section Example63
local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
/-- Homogeneous state operator `A = diag(1, 2)` of Example 6.3 (`main.tex:1970`). -/
noncomputable def ex63A : ℝ → Euc 2 →L[ℝ] Euc 2 := exDiagA 1 2
theorem ex63A_def : ex63A = exDiagA 1 2 := by rfl
@[simp] theorem ex63A_apply_zero (t : ℝ) (x : Euc 2) : ex63A t x 0 = x 0 := by
  rw [ex63A_def, exDiagA_apply_zero, one_mul]
@[simp] theorem ex63A_apply_one (t : ℝ) (x : Euc 2) : ex63A t x 1 = 2 * x 1 := by
  rw [ex63A_def, exDiagA_apply_one]
theorem ex63A_locallyIntegrable : LocallyIntegrable ex63A volume :=
  ex63A_def ▸ exDiagA_locallyIntegrable 1 2
theorem ex63A_periodic (T : ℝ) : Function.Periodic ex63A T := fun _ ↦ rfl
/-- Constant-control equilibrium `(-u, -u / 2)` and invariant axis propagators for Example 6.3
(`main.tex:1972-1973`). -/
theorem ex63_constant_equilibrium (u0 : ℝ) (x : Euc 2) :
    (ex63A 0 x + exPlanarB 0 (EuclideanSpace.single 0 u0) = 0 ↔ x = euc2 (-u0) (-u0 / 2)) ∧
    ODE.l1LinearPropagator ex63A 1 0 (euc2 1 0) = Real.exp 1 • euc2 1 0 ∧
    ODE.l1LinearPropagator ex63A 1 0 (euc2 0 1) = Real.exp 2 • euc2 0 1 := by
  refine ⟨⟨fun h ↦ euc2_eq_iff.mpr ⟨?_, ?_⟩, fun h ↦ PiLp.ext fun i ↦ ?_⟩, ?_, ?_⟩
  · have h0 := congrArg (fun v : Euc 2 ↦ v 0) h; simp at h0; simp only [euc2_zero]; linarith
  · have h1 := congrArg (fun v : Euc 2 ↦ v 1) h; simp at h1; simp only [euc2_one]; linarith
  · rw [h]; fin_cases i <;>
      [change (ex63A 0 (euc2 (-u0) (-u0 / 2)) + exPlanarB 0 (EuclideanSpace.single 0 u0)) 0 = 0;
       change (ex63A 0 (euc2 (-u0) (-u0 / 2)) + exPlanarB 0 (EuclideanSpace.single 0 u0)) 1 = 0]
    · simp
    · simp; ring
  · rw [ex63A_def, exDiagA_propagator_apply]; exact euc2_eq_iff.mpr ⟨by simp, by simp⟩
  · rw [ex63A_def, exDiagA_propagator_apply]; exact euc2_eq_iff.mpr ⟨by simp, by simp⟩
/-- Spectral classification, full reachable set `R(0) = E⁺ = ℝ²`, bounded `D^a`, and nontrivial
equator intersection `S^{2,0}` for Example 6.3 (`main.tex:1973-1981`). -/
theorem ex63_controlSet_and_reachable_equator :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    IsUnconstrainedControllable ex63A exPlanarB ∧
    floquetExponents ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) = {1, 2} ∧
    (0 : ℝ) ∉ floquetExponents ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) ∧
    (∀ τ : AddCircle (1 : ℝ),
      unstableFiber ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) τ = ⊤ ∧
      stableFiber ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) τ = ⊥) ∧
    Bornology.IsBounded (autonomizedControlSet ex63A exPlanarB exPlanarU 1) ∧
    (∀ τ : ℝ, reachablePeriodUnion ex63A exPlanarB exPlanarU 1 τ 0 = Set.univ) ∧
    autonomizedReachableFrom ex63A exPlanarB exPlanarU 1 (0, 0) = Set.univ ∧
    closure (poincareEmbed 1 2 '' autonomizedReachableFrom ex63A exPlanarB exPlanarU 1 (0, 0)) ∩
        (Set.univ ×ˢ poincareEquator 2) = Set.univ ×ˢ poincareEquator 2 ∧
    closure ((Subtype.val : poincareUpperHemisphere 2 → PoincareSphere 2) ''
        (poincarePointHomeomorph 2 '' (Set.univ : Set (Euc 2)))) ∩ poincareEquator 2 =
      poincareEquator 2 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hA := ex63A_locallyIntegrable; have hAper := ex63A_periodic 1
  have hB := exPlanarB_memLp; have hBper := exPlanarB_periodic 1
  obtain ⟨hU_bdd, hU_conv, hU_0⟩ := exPlanarU_props
  have hctrl := exDiag_isUnconstrainedControllable (show (1 : ℝ) ≠ 2 by norm_num)
  have hfl : floquetExponents ex63A hA 1 hAper = {1, 2} := exDiag_floquetExponents_eq 1 2
  have hun : ∀ τ : AddCircle (1 : ℝ), unstableFiber ex63A hA 1 hAper τ = ⊤ := fun τ ↦ by
    rw [eq_top_iff, unstableFiber_eq_iSup_floquetSpace]; intro x _
    have hfl12 := exDiag_floquetSpace_eq (lam₁ := 1) (lam₂ := 2) (by norm_num) τ
    have hle (γ : ℝ) (hγ : γ ∈ floquetExponents ex63A hA 1 hAper) (hpos : 0 < γ) :
        floquetSpace ex63A hA 1 hAper γ τ ≤ ⨆ γ ∈ floquetExponents ex63A hA 1 hAper,
          ⨆ (_ : 0 < γ), floquetSpace ex63A hA 1 hAper γ τ :=
      le_iSup₂_of_le γ hγ (le_iSup_of_le hpos le_rfl)
    rw [show x = euc2 (x 0) 0 + euc2 0 (x 1) from euc2_eq_iff.mpr ⟨by simp, by simp⟩]
    exact Submodule.add_mem _ (hle 1 (by rw [hfl]; simp) zero_lt_one (by
      change euc2 (x 0) 0 ∈ (floquetSpace (exDiagA 1 2) (exDiagA_locallyIntegrable 1 2) 1
        (exDiagA_periodic 1 2 1) 1 τ : Set (Euc 2)); rw [hfl12.1]; simp))
      (hle 2 (by rw [hfl]; simp) (by norm_num) (by
        change euc2 0 (x 1) ∈ (floquetSpace (exDiagA 1 2) (exDiagA_locallyIntegrable 1 2) 1
          (exDiagA_periodic 1 2 1) 2 τ : Set (Euc 2)); rw [hfl12.2]; simp))
  have hst : ∀ τ : AddCircle (1 : ℝ), stableFiber ex63A hA 1 hAper τ = ⊥ := fun τ ↦ by
    have hcs := (isCompl_centerStable_unstable_fiber ex63A hA 1 hAper τ).disjoint
    rw [hun τ, disjoint_top, ← stableFiber_sup_centerFiber, sup_eq_bot_iff] at hcs; exact hcs.1
  have hreach_pu (τ : ℝ) : reachablePeriodUnion ex63A exPlanarB exPlanarU 1 τ 0 = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_; let n : ℤ := ⌊τ⌋
    have hσ : τ - (n : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le τ),
      sub_lt_iff_lt_add'.mpr (by linarith [Int.lt_floor_add_one τ])⟩
    obtain ⟨h1, h2⟩ :=
      centerUnstableFiber_subset_reachablePeriodUnion hA hB hAper hBper hσ hU_conv hU_0 hctrl
    rcases mem_reachablePeriodUnion_iff.mp (interior_subset (h2 (h1 (by
      rw [← centerFiber_sup_unstableFiber, hun (↑(τ - (n : ℝ))), sup_top_eq]
      exact Submodule.mem_top))) : x ∈ reachablePeriodUnion _ _ _ 1 (τ - (n : ℝ)) 0) with ⟨k, hk⟩
    obtain ⟨m, _⟩ := exists_nat_ge (max (n : ℝ) 0)
    have hmn : (0 : ℤ) ≤ (m : ℤ) - n := by
      exact_mod_cast show (0 : ℝ) ≤ (m : ℝ) - (n : ℝ) by linarith [le_max_left (n : ℝ) 0]
    lift (m : ℤ) - n to ℕ using hmn with m' hm'
    have hshift : ∀ r : ℕ, x ∈ reachableSet ex63A exPlanarB exPlanarU
        ((k : ℝ) * 1 + (τ - (n : ℝ)) + (r : ℝ)) 0 0 := fun r ↦ by
      induction r with
      | zero => simpa using hk
      | succ j ih =>
        rw [show (k : ℝ) * 1 + (τ - (n : ℝ)) + ((j + 1 : ℕ) : ℝ) =
            ((k : ℝ) * 1 + (τ - (n : ℝ)) + (j : ℝ)) + 1 by push_cast; ring]
        exact reachableSet_subset_add_period_zero hA hB hAper hBper zero_le_one (interior_subset
          hU_0) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) zero_le_one, hσ.1,
            Nat.cast_nonneg (α := ℝ) j]) ih
    have hm'R : (m' : ℝ) = (m : ℝ) - (n : ℝ) := by exact_mod_cast hm'
    exact mem_reachablePeriodUnion_iff.mpr ⟨k + m', by
      simpa only [show (k : ℝ) * 1 + (τ - (n : ℝ)) + (m : ℝ) =
        ((k + m' : ℕ) : ℝ) * 1 + τ by push_cast; linarith] using hshift m⟩
  have hauto_univ : autonomizedReachableFrom ex63A exPlanarB exPlanarU 1 (0, 0) = Set.univ := by
    rw [autonomizedReachableFrom_zero_eq]; ext ⟨τ, x⟩; simp only [Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]; exact (Set.eq_univ_iff_forall.mp (hreach_pu (phaseRep 1 τ))) x
  have hcl_eq_bundle :
      closure (poincareEmbed 1 2 '' autonomizedReachableFrom ex63A exPlanarB exPlanarU 1 (0, 0)) ∩
        (Set.univ ×ˢ poincareEquator 2) = Set.univ ×ˢ poincareEquator 2 := by
    refine Set.Subset.antisymm Set.inter_subset_right fun ⟨τ, s⟩ ⟨_, hs⟩ ↦ ⟨?_, ⟨trivial, hs⟩⟩
    let v : Metric.sphere (0 : Euc 2) 1 := (equatorPointHomeomorph 2).symm ⟨s, hs⟩
    have hsnd : Tendsto (fun k : ℕ ↦ (poincareEmbed 1 2 (τ, ((k : ℝ) • v.1))).2) atTop (𝓝 s) := by
      rw [tendsto_subtype_rng]; have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      have hsq : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
        simpa [sub_zero] using (tendsto_const_nhds.sub hinv).congr fun k ↦ by
          field_simp [(by positivity : (0 : ℝ) < 1 + (k : ℝ) ^ 2).ne']; ring
      have hc1 : Tendsto (fun k : ℕ ↦ (Real.sqrt (1 + (k : ℝ) ^ 2))⁻¹ * (k : ℝ)) atTop (𝓝 1) := by
        simpa using ((Real.continuous_sqrt.tendsto 1).comp hsq).congr fun k ↦ by
          change Real.sqrt (((k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2)) = _
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k), div_eq_inv_mul]
      have hc2 : Tendsto (fun k : ℕ ↦ (Real.sqrt (1 + (k : ℝ) ^ 2))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono (fun k : ℕ ↦ by
          calc (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg k)).symm
            _ ≤ Real.sqrt (1 + (k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith))
          tendsto_natCast_atTop_atTop)
      have hlin :=
        (hc1.smul_const (poincareLift 2 v.1 0)).add (hc2.smul_const (poincareLift 2 0 1))
      simp only [one_smul, zero_smul, add_zero] at hlin
      rw [show s = (equatorPointHomeomorph 2 v).1 from (congrArg Subtype.val
        ((equatorPointHomeomorph 2).apply_symm_apply ⟨s, hs⟩)).symm,
        coe_coe_equatorPointHomeomorph_apply]
      refine hlin.congr fun k ↦ ?_
      have hpl : poincareLift 2 ((k : ℝ) • v.1) 1 =
          (k : ℝ) • poincareLift 2 v.1 0 + poincareLift 2 0 1 := by
        refine PiLp.ext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
        · change poincareLift 2 _ 1 (Fin.last 2) =
            (k : ℝ) * poincareLift 2 v.1 0 (Fin.last 2) + poincareLift 2 0 1 (Fin.last 2)
          rw [poincareLift_last, poincareLift_last, poincareLift_last]; ring
        · change poincareLift 2 _ 1 j.castSucc = _; simp [poincareLift_castSucc]
      rw [poincareEmbed_snd, coe_coe_poincarePointHomeomorph_apply, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg k), hv_norm, mul_one, hpl, smul_add, smul_smul]
    exact mem_closure_of_tendsto ((((tendsto_const_nhds (x := τ)).congr
        (fun k : ℕ ↦ (poincareEmbed_fst 1 2 (τ, (k : ℝ) • v.1)).symm)).prodMk_nhds hsnd).congr
        fun k ↦ by ext <;> rfl)
      (Filter.Eventually.of_forall fun k ↦ ⟨(τ, (k : ℝ) • v.1), by rw [hauto_univ]; trivial, rfl⟩)
  refine ⟨hctrl, hfl, by rw [hfl]; simp, fun τ ↦ ⟨hun τ, hst τ⟩,
    (isBounded_autonomizedControlSet_iff_centerFiber_eq_bot hA hB hAper hBper hU_bdd hU_conv hU_0
      hctrl).mpr (exDiag_centerFiber_bot (lam₁ := 1) (lam₂ := 2) one_ne_zero two_ne_zero),
    hreach_pu, hauto_univ, hcl_eq_bundle,
    Set.Subset.antisymm Set.inter_subset_right fun s hs ↦ ?_⟩
  have hmem : ((0 : AddCircle (1 : ℝ)), s) ∈ closure (poincareEmbed 1 2 ''
      autonomizedReachableFrom ex63A exPlanarB exPlanarU 1 (0, 0)) ∩
      (Set.univ ×ˢ poincareEquator 2) := by rw [hcl_eq_bundle]; exact ⟨trivial, hs⟩
  have himg : Prod.snd '' (poincareEmbed 1 2 '' (Set.univ : Set (AddCircle (1 : ℝ) × Euc 2))) =
      (Subtype.val : poincareUpperHemisphere 2 → PoincareSphere 2) ''
        (poincarePointHomeomorph 2 '' (Set.univ : Set (Euc 2))) := by
    ext y; exact ⟨by rintro ⟨_, ⟨⟨τ, x⟩, -, rfl⟩, rfl⟩; exact ⟨poincarePointHomeomorph 2 x,
        ⟨x, trivial, rfl⟩, (poincareEmbed_snd 1 2 (τ, x)).symm⟩,
      by rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact ⟨poincareEmbed 1 2 (0, x), ⟨(0, x), trivial, rfl⟩,
        poincareEmbed_snd 1 2 (0, x)⟩⟩
  refine ⟨?_, hs⟩; rw [← himg]
  refine closure_mono ?_ (mem_closure_image continuous_snd.continuousAt (hauto_univ ▸ hmem.1))
  rintro y ⟨q, ⟨p, _, rfl⟩, rfl⟩; exact ⟨poincareEmbed 1 2 p, ⟨p, trivial, rfl⟩, rfl⟩
private lemma ex63_axis_asymp {l : Filter ℝ} {f : ℝ → ℝ} {a b : ℝ} {e₀ e₁ : Euc 2}
    (ha : a ≠ 0) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun t ↦ (Real.sqrt (a ^ 2 + (f t) ^ 2 * b ^ 2))⁻¹ • (a • e₀ + (f t * b) • e₁))
      l (𝓝 ((Real.sign a) • e₀)) := by
  have hsq : Tendsto (fun t ↦ Real.sqrt (a ^ 2 + (f t) ^ 2 * b ^ 2)) l (𝓝 |a|) := by
    have hc := (Real.continuous_sqrt.tendsto (a ^ 2)).comp
      (by simpa using (tendsto_const_nhds (x := a ^ 2)).add ((hf.pow 2).mul_const (b ^ 2)))
    rwa [Real.sqrt_sq_eq_abs] at hc
  have hsign : |a|⁻¹ • (a • e₀) = Real.sign a • e₀ := by
    rw [smul_smul]; congr 1; rcases lt_trichotomy a 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; field_simp [hlt.ne]
    · exact absurd heq ha
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; field_simp [hgt.ne']
  have hvec : Tendsto (fun t ↦ a • e₀ + (f t * b) • e₁) l (𝓝 (a • e₀)) := by
    simpa using (tendsto_const_nhds (x := a • e₀)).add ((hf.mul_const b).smul_const e₁)
  simpa only [hsign] using (hsq.inv₀ (abs_ne_zero.mpr ha)).smul hvec
private lemma ex63_sphere_normalize {c : ℝ} (hc : 0 < c) {v w e₀ e₁ : Euc 2} (hprop : v = c • w)
    {a b f : ℝ} (hw : w = a • e₀ + (f * b) • e₁)
    (hnorm : ‖w‖ = Real.sqrt (a ^ 2 + f ^ 2 * b ^ 2)) :
    ‖v‖⁻¹ • v = (Real.sqrt (a ^ 2 + f ^ 2 * b ^ 2))⁻¹ • (a • e₀ + (f * b) • e₁) := by
  rw [hprop, norm_smul, Real.norm_of_nonneg hc.le, hnorm, mul_inv, mul_comm c⁻¹, smul_smul,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, ← hw]
/-- Equator reduction of Example 6.3, invariant Floquet intersections `L(1) ∩ S¹ = {(±1, 0)}` and
`L(2) ∩ S¹ = {(0, ±1)}`, and two-sided `S¹` asymptotics on open quadrants (`main.tex:1982-1989`).
-/
theorem ex63_equator_floquet_and_asymptotics :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    (∀ (u : ℝ → Euc 1), MemLp u ⊤ volume → ∀ (t₀ t : ℝ) (s₀ : Metric.sphere (0 : Euc 2) 1),
      poincareTrajectory ex63A exPlanarB t₀ (equatorPointHomeomorph 2 s₀).1 u t =
        (equatorPointHomeomorph 2
          (sphereHomTrajectory ex63A ex63A_locallyIntegrable t₀ s₀ t)).1) ∧
    (∀ s : Metric.sphere (0 : Euc 2) 1,
      (s.1 ∈ floquetSpace ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) 1 0 ↔
        s.1 = euc2 1 0 ∨ s.1 = euc2 (-1) 0) ∧
      (s.1 ∈ floquetSpace ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) 2 0 ↔
        s.1 = euc2 0 1 ∨ s.1 = euc2 0 (-1))) ∧
    (∀ s₀ : Metric.sphere (0 : Euc 2) 1,
      (s₀.1 ∈ floquetSpace ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) 1 0 ∨
        s₀.1 ∈ floquetSpace ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) 2 0) →
      ∀ t : ℝ, sphereHomTrajectory ex63A ex63A_locallyIntegrable 0 s₀ t = s₀) ∧
    (∀ s₀ : Metric.sphere (0 : Euc 2) 1, s₀.1 0 ≠ 0 → s₀.1 1 ≠ 0 →
      Tendsto (fun t : ℝ ↦ (sphereHomTrajectory ex63A ex63A_locallyIntegrable 0 s₀ t : Euc 2))
        atBot (𝓝 (Real.sign (s₀.1 0) • euc2 1 0)) ∧
      Tendsto (fun t : ℝ ↦ (sphereHomTrajectory ex63A ex63A_locallyIntegrable 0 s₀ t : Euc 2))
        atTop (𝓝 (Real.sign (s₀.1 1) • euc2 0 1))) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfl12 := exDiag_floquetSpace_eq (lam₁ := 1) (lam₂ := 2) (by norm_num) 0
  have hs_sphere (s : Metric.sphere (0 : Euc 2) 1) : (s.1 0) ^ 2 + (s.1 1) ^ 2 = 1 := by
    have hsq : ‖s.1‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp s.2]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hm1 (s : Euc 2) : s ∈ floquetSpace ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) 1 0 ↔
      s 1 = 0 := by change s ∈ (floquetSpace (exDiagA 1 2) (exDiagA_locallyIntegrable 1 2) 1
    (exDiagA_periodic 1 2 1) 1 0 : Set (Euc 2)) ↔ _; rw [hfl12.1]; rfl
  have hm2 (s : Euc 2) : s ∈ floquetSpace ex63A ex63A_locallyIntegrable 1 (ex63A_periodic 1) 2 0 ↔
      s 0 = 0 := by change s ∈ (floquetSpace (exDiagA 1 2) (exDiagA_locallyIntegrable 1 2) 1
    (exDiagA_periodic 1 2 1) 2 0 : Set (Euc 2)) ↔ _; rw [hfl12.2]; rfl
  refine ⟨fun u hu t₀ t s₀ ↦ poincareTrajectory_equatorPointHomeomorph ex63A_locallyIntegrable
      exPlanarB_memLp hu t₀ s₀ t, fun s ↦ ⟨?_, ?_⟩, fun s₀ hmem t ↦ ?_, fun s₀ h0 h1 ↦ ⟨?_, ?_⟩⟩
  · rw [hm1]; refine ⟨fun hs1 ↦ ?_, fun h ↦ by rcases h with h | h <;> rw [h] <;> simp⟩
    rcases sq_eq_one_iff.mp (by linarith [hs_sphere s, show (s.1 1) ^ 2 = 0 by simp [hs1]] :
        (s.1 0) ^ 2 = 1) with hs0 | hs0 <;> [left; right] <;>
      exact euc2_eq_iff.mpr ⟨by simpa using hs0, by simpa using hs1⟩
  · rw [hm2]; refine ⟨fun hs0 ↦ ?_, fun h ↦ by rcases h with h | h <;> rw [h] <;> simp⟩
    rcases sq_eq_one_iff.mp (by linarith [hs_sphere s, show (s.1 0) ^ 2 = 0 by simp [hs0]] :
        (s.1 1) ^ 2 = 1) with hs1 | hs1 <;> [left; right] <;>
      exact euc2_eq_iff.mpr ⟨by simpa using hs0, by simpa using hs1⟩
  · have hprop : ODE.l1LinearPropagator ex63A t 0 s₀.1 =
        euc2 (Real.exp t * s₀.1 0) (Real.exp (2 * t) * s₀.1 1) := by
      rw [ex63A_def, exDiagA_propagator_apply]; simp [sub_zero]
    have hfix (c : ℝ) (hc : 0 < c) (heq : ODE.l1LinearPropagator ex63A t 0 s₀.1 = c • s₀.1) :
        sphereHomTrajectory ex63A ex63A_locallyIntegrable 0 s₀ t = s₀ := by
      apply Subtype.ext; rw [coe_sphereHomTrajectory, heq, norm_smul, Real.norm_of_nonneg hc.le,
        mem_sphere_zero_iff_norm.mp s₀.2, mul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rcases hmem with h1 | h2
    · exact hfix (Real.exp t) (Real.exp_pos _)
        (hprop.trans (euc2_eq_iff.mpr ⟨by simp, by simp [(hm1 s₀.1).mp h1]⟩))
    · exact hfix (Real.exp (2 * t)) (Real.exp_pos _)
        (hprop.trans (euc2_eq_iff.mpr ⟨by simp [(hm2 s₀.1).mp h2], by simp⟩))
  · refine (ex63_axis_asymp (b := s₀.1 1) (e₀ := euc2 1 0) (e₁ := euc2 0 1) h0
        Real.tendsto_exp_atBot).congr fun t ↦ ?_; rw [coe_sphereHomTrajectory]
    refine (ex63_sphere_normalize (Real.exp_pos t) (w := euc2 (s₀.1 0) (Real.exp t * s₀.1 1))
      (e₀ := euc2 1 0) (e₁ := euc2 0 1) (a := s₀.1 0) (b := s₀.1 1) (f := Real.exp t) (by
        rw [ex63A_def, exDiagA_propagator_apply]; exact euc2_eq_iff.mpr ⟨by simp, by
          simp only [sub_zero, one_mul, PiLp.smul_apply, smul_eq_mul, euc2_one]
          rw [← mul_assoc, ← Real.exp_add]; ring_nf⟩) (euc2_eq_iff.mpr ⟨by simp, by simp⟩) (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, mul_pow])).symm
  · refine (ex63_axis_asymp (f := fun t : ℝ ↦ Real.exp (-t)) (b := s₀.1 0) (e₀ := euc2 0 1)
        (e₁ := euc2 1 0) h1 (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).congr
        fun t ↦ ?_; rw [coe_sphereHomTrajectory]
    refine (ex63_sphere_normalize (Real.exp_pos (2 * t))
      (w := euc2 (Real.exp (-t) * s₀.1 0) (s₀.1 1)) (e₀ := euc2 0 1) (e₁ := euc2 1 0)
      (a := s₀.1 1) (b := s₀.1 0) (f := Real.exp (-t)) (by
        rw [ex63A_def, exDiagA_propagator_apply]; exact euc2_eq_iff.mpr ⟨by
          simp only [sub_zero, one_mul, PiLp.smul_apply, smul_eq_mul, euc2_zero]
          rw [← mul_assoc, ← Real.exp_add]; ring_nf, by simp⟩)
      (euc2_eq_iff.mpr ⟨by simp, by simp⟩) (by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; congr 1
        simp only [euc2_zero, euc2_one, Real.norm_eq_abs, sq_abs, mul_pow]; ring)).symm
end Example63
end Papers.arxiv_2212_05308
