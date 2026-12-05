module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2206_00572.Defs
public import Papers.arxiv_2206_00572.DvdmCore
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Spatial-Time Discretized-Speed Models (DVD-DVM-I and DVD-DVM-II)

This module formalizes Section 4.1 (`subsec:dvddvm`, L563–625) of Qian Huang, Yihong Chen, and
Wen-An Yong, *Discrete-velocity-direction models of BGK-type with minimum entropy: I. Basic idea*
(`arXiv:2206.00572v1`), under standard Lean axioms:

* **DVD-DVM Grid & Macroscopic Operators (`L565–584`)**: uniform speed grids
  `uniformSpeedGrid`, discrete macroscopic vector `dvddvmMacroVec` (`eq:dvdm_dvd_macdef`),
  discrete entropy `dvddvmEntropy` (`eq:dvddvm_discH`), dual objective `dvddvmDualObj`
  (`eq:dvddvm_J`), and strict realizability `IsStrictlyRealizableDvddvm`.
* **DVD-DVM-I Equilibrium Theorem 4.1 (`thm:dvddvm_equil`, L585–595)**:
  `dvddvmEntropy_exp_le`, `hasGradientAt_dvddvmDualObj`, `convexOn_dvddvmDualObj`,
  `exists_dvddvmDualObj_minimizer`, `dvddvm_eq_of_macroVec_eq`, `dvddvmAlpha_eq_of_span`, and
  `dvd_dvm_I_equil_exists_unique`.
* **DVD-DVM-II Per-Direction Equilibrium (`eq:dvddvm_discH_dir`, `eq:dvddvm_eq_dir`, L598–625)**:
  `dvddvmDirElemMoment`, `dvddvmDirState`, `dvddvmDirMacroVec`, `dvddvmDirEntropy`,
  `dvddvmDirDualObj`, `IsStrictlyRealizableDvddvmDir`, and `dvd_dvm_II_dir_equil_exists_unique`.
* **Non-Minimality Witness (`L618–619`)**: `exists_dvdDvmII_not_min_total_entropy`, an explicit
  `D = 2`, `N = 2` three-node example where the DVD-DVM-II per-direction equilibrium preserves the
  global macroscopic vector `ρVec` yet has strictly larger total discrete entropy than DVD-DVM-I.
-/

public section

namespace Papers.arxiv_2206_00572

open scoped InnerProductSpace

/-! ## DVD-DVM Grid and Macroscopic Operators -/

/-- Uniform 1-D discrete speed grid `ξ_k = k * Δξ + ξ₀` (`k : Fin n`). -/
def uniformSpeedGrid (n : ℕ) (dxi ξ₀ : ℝ) (k : Fin n) : ℝ :=
  (k : ℝ) * dxi + ξ₀

theorem uniformSpeedGrid_def (n : ℕ) (dxi ξ₀ : ℝ) :
    uniformSpeedGrid n dxi ξ₀ = fun k : Fin n ↦ (k : ℝ) * dxi + ξ₀ := by rfl

@[simp]
theorem uniformSpeedGrid_apply (n : ℕ) (dxi ξ₀ : ℝ) (k : Fin n) :
    uniformSpeedGrid n dxi ξ₀ k = (k : ℝ) * dxi + ξ₀ := by rfl

/-- Discrete macroscopic moment vector
`∑ m k, (g m k * dxi m k) • dvdmElemMoment l m (nodes m k)` (Eq. `eq:dvdm_dvd_macdef`). -/
noncomputable def dvddvmMacroVec {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (g : ∀ m : Fin N, Fin (N' m) → ℝ) : EuclideanSpace ℝ (Fin (D + 2)) :=
  ∑ m : Fin N, ∑ k : Fin (N' m), (g m k * dxi m k) • dvdmElemMoment l m (nodes m k)

theorem dvddvmMacroVec_def {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvddvmMacroVec l nodes dxi g =
      ∑ m : Fin N, ∑ k : Fin (N' m), (g m k * dxi m k) • dvdmElemMoment l m (nodes m k) := by
  rfl

@[simp]
theorem dvddvmMacroVec_apply {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvddvmMacroVec l nodes dxi g =
      ∑ m : Fin N, ∑ k : Fin (N' m), (g m k * dxi m k) • dvdmElemMoment l m (nodes m k) := by
  rfl

/-- Mass density component `ρ = ∑ m k, g m k * dxi m k` of `dvddvmMacroVec`. -/
theorem dvdmHead_dvddvmMacroVec {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvdmHead (dvddvmMacroVec l nodes dxi g) = ∑ m : Fin N, ∑ k : Fin (N' m), g m k * dxi m k := by
  simp

/-- Momentum density component `ρ U = ∑ m k, (nodes m k * g m k * dxi m k) • l m`
of `dvddvmMacroVec`. -/
theorem dvdmMid_dvddvmMacroVec {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvdmMid (dvddvmMacroVec l nodes dxi g) =
      ∑ m : Fin N, ∑ k : Fin (N' m), (nodes m k * (g m k * dxi m k)) • l m := by
  simp only [dvddvmMacroVec_apply, dvdmMid_sum, dvdmMid_smul, dvdmMid_dvdmElemMoment, smul_smul]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (g m k * dxi m k) (nodes m k)]

/-- Total energy component `ρ E = ∑ m k, (nodes m k ^ 2 / 2) * (g m k * dxi m k)`
of `dvddvmMacroVec`. -/
theorem dvdmLast_dvddvmMacroVec {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvdmLast (dvddvmMacroVec l nodes dxi g) =
      ∑ m : Fin N, ∑ k : Fin (N' m), (g m k * dxi m k) * (nodes m k ^ 2 / 2) := by
  simp

/-- Inner product with `dvddvmMacroVec`. -/
theorem inner_dvddvmMacroVec {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi g : ∀ m : Fin N, Fin (N' m) → ℝ)
    (α : EuclideanSpace ℝ (Fin (D + 2))) :
    ⟪α, dvddvmMacroVec l nodes dxi g⟫_ℝ =
      ∑ m : Fin N, ∑ k : Fin (N' m),
        (g m k * dxi m k) * ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ := by
  simp only [dvddvmMacroVec_apply, inner_sum, real_inner_smul_right]

/-- Discrete kinetic entropy `H[{g_{mk}}] = ∑ m k, (g m k * log (g m k) - g m k) * dxi m k`
(Eq. `eq:dvddvm_discH`). -/
noncomputable def dvddvmEntropy {N : ℕ} {N' : Fin N → ℕ}
    (dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (g : ∀ m : Fin N, Fin (N' m) → ℝ) : ℝ :=
  ∑ m : Fin N, ∑ k : Fin (N' m), (g m k * Real.log (g m k) - g m k) * dxi m k

theorem dvddvmEntropy_def {N : ℕ} {N' : Fin N → ℕ}
    (dxi g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvddvmEntropy dxi g =
      ∑ m : Fin N, ∑ k : Fin (N' m), (g m k * Real.log (g m k) - g m k) * dxi m k := by rfl

theorem dvddvmEntropy_apply {N : ℕ} {N' : Fin N → ℕ}
    (dxi g : ∀ m : Fin N, Fin (N' m) → ℝ) :
    dvddvmEntropy dxi g =
      ∑ m : Fin N, ∑ k : Fin (N' m), (g m k * Real.log (g m k) - g m k) * dxi m k := by rfl

/-- Unconstrained dual objective
`J(α) = ∑ m k, exp ⟪α, m_{mk}⟫ * dxi m k - ⟪ρVec, α⟫` (Eq. `eq:dvddvm_J`). -/
noncomputable def dvddvmDualObj {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) : ℝ :=
  (∑ m : Fin N, ∑ k : Fin (N' m),
    Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) - ⟪ρVec, α⟫_ℝ

theorem dvddvmDualObj_def {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvddvmDualObj l nodes dxi ρVec α =
      (∑ m : Fin N, ∑ k : Fin (N' m),
        Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) - ⟪ρVec, α⟫_ℝ := by rfl

theorem dvddvmDualObj_apply {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    dvddvmDualObj l nodes dxi ρVec α =
      (∑ m : Fin N, ∑ k : Fin (N' m),
        Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) - ⟪ρVec, α⟫_ℝ := by rfl

/-- Strict realizability of a macroscopic state `ρVec` on the DVD-DVM velocity grid:
there exists strictly positive `g m k > 0` reproducing `ρVec`. -/
def IsStrictlyRealizableDvddvm {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) : Prop :=
  ∃ g : ∀ m : Fin N, Fin (N' m) → ℝ,
    (∀ m k, 0 < g m k) ∧ dvddvmMacroVec l nodes dxi g = ρVec

@[simp]
theorem isStrictlyRealizableDvddvm_iff {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) :
    IsStrictlyRealizableDvddvm l nodes dxi ρVec ↔
      ∃ g : ∀ m : Fin N, Fin (N' m) → ℝ,
        (∀ m k, 0 < g m k) ∧ dvddvmMacroVec l nodes dxi g = ρVec := Iff.rfl

/-! ## DVD-DVM-I Equilibrium Existence and Uniqueness (Theorem 4.1) -/

/-- Bregman optimality of exponential equilibria for the DVD-DVM discrete entropy:
if `g ≥ 0` shares the same macroscopic moment vector as `E m k = exp ⟪α, m_{mk}⟫`, then
`H[E] ≤ H[g]`, with equality iff `g = E` everywhere. -/
theorem dvddvmEntropy_exp_le {D N : ℕ} {N' : Fin N → ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ}
    (hdxi : ∀ m k, 0 < dxi m k) (α : EuclideanSpace ℝ (Fin (D + 2)))
    {g : ∀ m : Fin N, Fin (N' m) → ℝ} (hg_nn : ∀ m k, 0 ≤ g m k)
    (h_eq : dvddvmMacroVec l nodes dxi g =
      dvddvmMacroVec l nodes dxi (fun m k ↦ Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ)) :
    dvddvmEntropy dxi (fun m k ↦ Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) ≤
        dvddvmEntropy dxi g ∧
      (dvddvmEntropy dxi (fun m k ↦ Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) =
          dvddvmEntropy dxi g ↔
        ∀ m k, g m k = Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) := by
  let E : ∀ m : Fin N, Fin (N' m) → ℝ :=
    fun m k ↦ Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ
  have hlin_zero :
      (∑ m : Fin N, ∑ k : Fin (N' m), Real.log (E m k) * (g m k - E m k) * dxi m k) = 0 := by
    have hinner : ⟪α, dvddvmMacroVec l nodes dxi g⟫_ℝ = ⟪α, dvddvmMacroVec l nodes dxi E⟫_ℝ :=
      congrArg (fun v ↦ ⟪α, v⟫_ℝ) h_eq
    rw [inner_dvddvmMacroVec, inner_dvddvmMacroVec] at hinner
    have hsub := sub_eq_zero.mpr hinner
    rw [← Finset.sum_sub_distrib] at hsub
    have hrewrite :
        (∑ m : Fin N, ∑ k : Fin (N' m), Real.log (E m k) * (g m k - E m k) * dxi m k) =
          ∑ m : Fin N,
            ((∑ k : Fin (N' m), g m k * dxi m k * ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) -
              ∑ k : Fin (N' m), E m k * dxi m k * ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [E, Real.log_exp]
      ring
    rw [hrewrite, hsub]
  have hbreg_eq :
      (∑ m : Fin N, ∑ k : Fin (N' m), dvdmBregmanTerm (g m k) (E m k) * dxi m k) =
        dvddvmEntropy dxi g - dvddvmEntropy dxi E := by
    simp only [dvddvmEntropy_apply, dvdmBregmanTerm_apply, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin_zero]
    ring
  have hbreg_nn : ∀ m k, 0 ≤ dvdmBregmanTerm (g m k) (E m k) * dxi m k := fun m k ↦
    mul_nonneg (dvdmBregmanTerm_nonneg (hg_nn m k) (Real.exp_pos _)) (hdxi m k).le
  have hsum_nn : 0 ≤ ∑ m : Fin N, ∑ k : Fin (N' m), dvdmBregmanTerm (g m k) (E m k) * dxi m k :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦ hbreg_nn m k
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq m k
    have h0 :
        (∑ m' : Fin N, ∑ k' : Fin (N' m'), dvdmBregmanTerm (g m' k') (E m' k') * dxi m' k') = 0 :=
      by linarith
    have hm0 : (∑ k' : Fin (N' m), dvdmBregmanTerm (g m k') (E m k') * dxi m k') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦
        Finset.sum_nonneg fun k' _ ↦ hbreg_nn m' k').mp h0 m (Finset.mem_univ m)
    have hmk0 : dvdmBregmanTerm (g m k) (E m k) * dxi m k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hbreg_nn m k').mp hm0 k (Finset.mem_univ k)
    have hb0 : dvdmBregmanTerm (g m k) (E m k) = 0 :=
      (mul_eq_zero.mp hmk0).resolve_right (hdxi m k).ne'
    exact (dvdmBregmanTerm_eq_zero_iff (hg_nn m k) (Real.exp_pos _)).mp hb0
  · intro hfg
    simp only [dvddvmEntropy_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfg m k]

/-- Gradient of the DVD-DVM dual objective:
`∇ J(α) = dvddvmMacroVec l nodes dxi (exp ⟪α, m_{mk}⟫) - ρVec`. -/
theorem hasGradientAt_dvddvmDualObj {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ)
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    HasGradientAt (dvddvmDualObj l nodes dxi ρVec)
      (dvddvmMacroVec l nodes dxi (fun m k ↦ Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) -
        ρVec) α := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ (m : Fin N) (k : Fin (N' m)),
      HasFDerivAt (fun β ↦ Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))
          ((Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) •
            dvdmElemMoment l m (nodes m k))) α := fun m k ↦ by
    let v := dvdmElemMoment l m (nodes m k)
    have hinner : HasFDerivAt (fun β ↦ ⟪β, v⟫_ℝ) (innerSL ℝ v) α := by
      have heq : (fun β ↦ ⟪β, v⟫_ℝ) = fun β ↦ innerSL ℝ v β := funext fun β ↦ by
        rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ v).hasFDerivAt
    refine ((hinner.exp).mul_const (dxi m k)).congr_fderiv ?_
    ext η
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, v]
    ring
  have hsum : HasFDerivAt
      (fun β ↦ ∑ m : Fin N, ∑ k : Fin (N' m),
        Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k)
      (∑ m : Fin N, ∑ k : Fin (N' m),
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))
          ((Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) •
            dvdmElemMoment l m (nodes m k))) α :=
    HasFDerivAt.fun_sum fun m _ ↦ HasFDerivAt.fun_sum fun k _ ↦ hterm m k
  have hlin : HasFDerivAt (fun β ↦ ⟪ρVec, β⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2))) ρVec) α := by
    have heq : (fun β ↦ ⟪ρVec, β⟫_ℝ) = fun β ↦ innerSL ℝ ρVec β := funext fun β ↦ by
      rw [innerSL_apply_apply]
    rw [heq]
    convert (innerSL ℝ ρVec).hasFDerivAt using 1
    ext η
    simp
  refine (hsum.sub hlin).congr_fderiv ?_
  ext η
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum,
    Finset.sum_apply, InnerProductSpace.toDual_apply_apply, dvddvmMacroVec_apply,
    inner_sub_left, sum_inner, real_inner_smul_left]

/-- Convexity of the DVD-DVM dual objective `dvddvmDualObj` on all of `ℝ^{D+2}` whenever
`0 ≤ dxi m k`. -/
theorem convexOn_dvddvmDualObj {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (nodes : ∀ m : Fin N, Fin (N' m) → ℝ)
    {dxi : ∀ m : Fin N, Fin (N' m) → ℝ} (hdxi : ∀ m k, 0 ≤ dxi m k)
    (ρVec : EuclideanSpace ℝ (Fin (D + 2))) :
    ConvexOn ℝ Set.univ (dvddvmDualObj l nodes dxi ρVec) := by
  refine ⟨convex_univ, fun α _ β _ a b ha hb hab ↦ ?_⟩
  simp only [dvddvmDualObj_apply, smul_eq_mul]
  have hexp_le : ∀ m k,
      Real.exp ⟪a • α + b • β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k ≤
        a * (Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) +
          b * (Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) := fun m k ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hc := convexOn_exp.2
      (Set.mem_univ ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ)
      (Set.mem_univ ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ) ha hb hab
    simp only [smul_eq_mul] at hc
    have hmul := mul_le_mul_of_nonneg_right hc (hdxi m k)
    nlinarith
  have hsum :
      (∑ m : Fin N, ∑ k : Fin (N' m),
          Real.exp ⟪a • α + b • β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) ≤
        a * (∑ m : Fin N, ∑ k : Fin (N' m),
            Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) +
          b * (∑ m : Fin N, ∑ k : Fin (N' m),
            Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) := by
    have h1 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hexp_le m k
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h1
  have hlin :
      ⟪ρVec, a • α + b • β⟫_ℝ = a * ⟪ρVec, α⟫_ℝ + b * ⟪ρVec, β⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

/-- First-order characterization of global minimizers of `dvddvmDualObj`:
when `0 ≤ dxi m k`, `α` minimizes `dvddvmDualObj l nodes dxi ρVec` on `Set.univ` iff
`dvddvmMacroVec l nodes dxi (exp ⟪α, m_{mk}⟫) = ρVec`. -/
theorem dvddvmDualObj_isMinOn_iff {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D)) (nodes : ∀ m : Fin N, Fin (N' m) → ℝ)
    {dxi : ∀ m : Fin N, Fin (N' m) → ℝ} (hdxi : ∀ m k, 0 ≤ dxi m k)
    (ρVec α : EuclideanSpace ℝ (Fin (D + 2))) :
    IsMinOn (dvddvmDualObj l nodes dxi ρVec) Set.univ α ↔
      dvddvmMacroVec l nodes dxi (fun m k ↦ Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) =
        ρVec := by
  constructor
  · intro hmin
    have h0 := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hasGradientAt_dvddvmDualObj l nodes dxi ρVec α).hasFDerivAt
    have heq := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (D + 2)))).symm h0
    simp only [LinearIsometryEquiv.symm_apply_apply, map_zero] at heq
    exact sub_eq_zero.mp heq
  · intro hsol β _
    have hterm : ∀ m k,
        Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k *
            (⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ - ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ) ≤
          Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k -
            Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k := fun m k ↦ by
      have hexp := Real.add_one_le_exp
        (⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ - ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ)
      have hexp' :
          Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ *
              (⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ -
                ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ + 1) ≤
            Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ := by
        have hmul := mul_le_mul_of_nonneg_left hexp
          (Real.exp_pos ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ).le
        rw [← Real.exp_add] at hmul
        simpa [add_sub_cancel] using hmul
      have hmul2 := mul_le_mul_of_nonneg_right hexp' (hdxi m k)
      linarith
    have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm m k
    have hlhs :
        (∑ m : Fin N, ∑ k : Fin (N' m),
            Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k *
              (⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ - ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ)) =
          ⟪β - α, ρVec⟫_ℝ := by
      rw [← hsol, inner_dvddvmMacroVec]
      simp_rw [inner_sub_left]
    have hrhs :
        (∑ m : Fin N, ∑ k : Fin (N' m),
            (Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k -
              Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k)) =
          (∑ m : Fin N, ∑ k : Fin (N' m),
              Real.exp ⟪β, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) -
            (∑ m : Fin N, ∑ k : Fin (N' m),
              Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hlhs, hrhs] at hsum
    change dvddvmDualObj l nodes dxi ρVec α ≤ dvddvmDualObj l nodes dxi ρVec β
    rw [dvddvmDualObj_apply, dvddvmDualObj_apply]
    have hlin : ⟪β - α, ρVec⟫_ℝ = ⟪ρVec, β⟫_ℝ - ⟪ρVec, α⟫_ℝ := by
      rw [real_inner_comm, inner_sub_right]
    linarith

private lemma exp_ge_sq_div_four {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h0 : 0 ≤ 1 + x / 2 := by positivity
  have hsq : (1 + x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := by nlinarith
  have hexp : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  nlinarith

/-- **Existence of a global minimizer of `dvddvmDualObj` (Theorem 4.1)**:
whenever `0 < dxi m k` and `ρVec` is strictly realizable, `dvddvmDualObj l nodes dxi ρVec` attains
its global minimum on `ℝ^{D+2}` at some `α'`, which solves
`dvddvmMacroVec l nodes dxi (exp ⟪α', m_{mk}⟫) = ρVec`. -/
theorem exists_dvddvmDualObj_minimizer {D N : ℕ} {N' : Fin N → ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ}
    (hdxi : ∀ m k, 0 < dxi m k) {ρVec : EuclideanSpace ℝ (Fin (D + 2))}
    (hreal : IsStrictlyRealizableDvddvm l nodes dxi ρVec) :
    ∃ α' : EuclideanSpace ℝ (Fin (D + 2)),
      IsMinOn (dvddvmDualObj l nodes dxi ρVec) Set.univ α' ∧
      dvddvmMacroVec l nodes dxi
        (fun m k ↦ Real.exp ⟪α', dvdmElemMoment l m (nodes m k)⟫_ℝ) = ρVec := by
  obtain ⟨g, hg_pos, hg_eq⟩ := hreal
  let M_pt : (Σ m : Fin N, Fin (N' m)) → EuclideanSpace ℝ (Fin (D + 2)) :=
    fun p ↦ dvdmElemMoment l p.1 (nodes p.1 p.2)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin (D + 2))) :=
    Submodule.span ℝ (Set.range M_pt)
  have hV_proj : V.HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_isClosed.mpr (Submodule.isClosed_of_finiteDimensional V)
  have hM_mem : ∀ m k, dvdmElemMoment l m (nodes m k) ∈ V := fun m k ↦
    Submodule.subset_span ⟨⟨m, k⟩, rfl⟩
  have hρ_mem : ρVec ∈ V := by
    rw [← hg_eq, dvddvmMacroVec_apply]
    exact Submodule.sum_mem V fun m _ ↦ Submodule.sum_mem V fun k _ ↦
      Submodule.smul_mem V _ (hM_mem m k)
  have hJ_proj : ∀ α : EuclideanSpace ℝ (Fin (D + 2)),
      dvddvmDualObj l nodes dxi ρVec α = dvddvmDualObj l nodes dxi ρVec (V.starProjection α) :=
    fun α ↦ by
      have hinner_eq : ∀ v ∈ V, ⟪α, v⟫_ℝ = ⟪V.starProjection α, v⟫_ℝ := fun v hv ↦ by
        have h0 := V.starProjection_inner_eq_zero α v hv
        rw [inner_sub_left] at h0
        linarith
      simp only [dvddvmDualObj_apply]
      have hsum :
          (∑ m : Fin N, ∑ k : Fin (N' m),
              Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k) =
            ∑ m : Fin N, ∑ k : Fin (N' m),
              Real.exp ⟪V.starProjection α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [hinner_eq _ (hM_mem m k)]
      have hlin : ⟪ρVec, α⟫_ℝ = ⟪ρVec, V.starProjection α⟫_ℝ := by
        rw [real_inner_comm, hinner_eq ρVec hρ_mem, real_inner_comm]
      rw [hsum, hlin]
  by_cases hV_bot : V = ⊥
  · have hmin0 : IsMinOn (dvddvmDualObj l nodes dxi ρVec) Set.univ 0 := by
      intro α _
      have hproj0 : V.starProjection α = 0 := by
        have hmem : V.starProjection α ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (D + 2)))) :=
          hV_bot ▸ V.starProjection_apply_mem α
        exact (Submodule.mem_bot ℝ).mp hmem
      change dvddvmDualObj l nodes dxi ρVec 0 ≤ dvddvmDualObj l nodes dxi ρVec α
      rw [hJ_proj α, hproj0]
    exact ⟨0, hmin0,
      (dvddvmDualObj_isMinOn_iff l nodes (fun m k ↦ (hdxi m k).le) ρVec 0).mp hmin0⟩
  · have hI_ne : Nonempty (Σ m : Fin N, Fin (N' m)) := by
      by_contra hI_empty
      rw [not_nonempty_iff] at hI_empty
      have hrange : Set.range M_pt = ∅ := Set.range_eq_empty M_pt
      apply hV_bot
      simp [V, hrange]
    have hV_unit : ∀ w ∈ V, ‖w‖ = 1 →
        (∃ p : Σ m : Fin N, Fin (N' m), 0 < ⟪w, M_pt p⟫_ℝ) ∨ 0 < -⟪ρVec, w⟫_ℝ := by
      intro w hwV hw_norm
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
      have hnot_all0 : ¬ ∀ p, ⟪w, M_pt p⟫_ℝ = 0 := by
        intro hall
        have hw_orth : ∀ v ∈ V, ⟪w, v⟫_ℝ = 0 := by
          intro v hv
          induction hv using Submodule.span_induction with
          | mem x hx => rcases hx with ⟨p, rfl⟩; exact hall p
          | zero => exact inner_zero_right w
          | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
          | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
        exact hw_ne (inner_self_eq_zero.mp (hw_orth w hwV))
      by_cases hex : ∃ p : Σ m : Fin N, Fin (N' m), 0 < ⟪w, M_pt p⟫_ℝ
      · exact Or.inl hex
      · right
        push Not at hex
        have hex_neg : ∃ p₀ : Σ m : Fin N, Fin (N' m), ⟪w, M_pt p₀⟫_ℝ < 0 := by
          by_contra hall_ge
          push Not at hall_ge
          exact hnot_all0 fun p ↦ le_antisymm (hex p) (hall_ge p)
        obtain ⟨p₀, hp₀⟩ := hex_neg
        have hdot : ⟪ρVec, w⟫_ℝ = ∑ p : Σ m : Fin N, Fin (N' m),
            (g p.1 p.2 * dxi p.1 p.2) * ⟪M_pt p, w⟫_ℝ := by
          rw [← hg_eq, real_inner_comm, inner_dvddvmMacroVec, ← Fintype.sum_sigma']
          exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_comm]
        have hle0 : ∀ p : Σ m : Fin N, Fin (N' m),
            (g p.1 p.2 * dxi p.1 p.2) * ⟪M_pt p, w⟫_ℝ ≤ 0 := fun p ↦
          mul_nonpos_of_nonneg_of_nonpos
            (mul_pos (hg_pos p.1 p.2) (hdxi p.1 p.2)).le
            (by rw [real_inner_comm]; exact hex p)
        have hlt0 : (g p₀.1 p₀.2 * dxi p₀.1 p₀.2) * ⟪M_pt p₀, w⟫_ℝ < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (hg_pos p₀.1 p₀.2) (hdxi p₀.1 p₀.2))
            (by rw [real_inner_comm]; exact hp₀)
        have hsum_lt : ⟪ρVec, w⟫_ℝ < 0 := by
          rw [hdot, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
          have hrest :
              ∑ p ∈ Finset.univ.erase p₀, (g p.1 p.2 * dxi p.1 p.2) * ⟪M_pt p, w⟫_ℝ ≤ 0 :=
            Finset.sum_nonpos fun p _ ↦ hle0 p
          linarith
        linarith
    let S : Set (EuclideanSpace ℝ (Fin (D + 2))) :=
      (V : Set (EuclideanSpace ℝ (Fin (D + 2)))) ∩
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 2))) 1
    have hS_compact : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (D + 2))) 1).inter_left
        (Submodule.isClosed_of_finiteDimensional V)
    have hS_ne : S.Nonempty := by
      obtain ⟨w₀, hw₀V, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_bot
      refine ⟨‖w₀‖⁻¹ • w₀, Submodule.smul_mem V _ hw₀V, ?_⟩
      simp [norm_smul, norm_ne_zero_iff.mpr hw₀_ne]
    let ψ : EuclideanSpace ℝ (Fin (D + 2)) → ℝ := fun w ↦
      (∑ p : Σ m : Fin N, Fin (N' m), max ⟪w, M_pt p⟫_ℝ 0) + max (-⟪ρVec, w⟫_ℝ) 0
    have hψ_cont : Continuous ψ := by fun_prop
    obtain ⟨w_min, hw_min_S, hw_min⟩ := hS_compact.exists_isMinOn hS_ne hψ_cont.continuousOn
    have hψ_pos : 0 < ψ w_min := by
      have hw_norm : ‖w_min‖ = 1 := by simpa using hw_min_S.2
      have hterm_nn : ∀ p : Σ m : Fin N, Fin (N' m), 0 ≤ max ⟪w_min, M_pt p⟫_ℝ 0 :=
        fun _ ↦ le_max_right _ _
      rcases hV_unit w_min hw_min_S.1 hw_norm with ⟨p₀, hp₀⟩ | hρ₀
      · have hsum_pos : 0 < ∑ p : Σ m : Fin N, Fin (N' m), max ⟪w_min, M_pt p⟫_ℝ 0 :=
          Finset.sum_pos' (fun p _ ↦ hterm_nn p)
            ⟨p₀, Finset.mem_univ p₀, lt_max_of_lt_left hp₀⟩
        exact add_pos_of_pos_of_nonneg hsum_pos (le_max_right _ _)
      · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun p _ ↦ hterm_nn p)
          (lt_max_of_lt_left hρ₀)
    let K_card : ℝ := (Fintype.card (Σ m : Fin N, Fin (N' m)) : ℝ) + 1
    have hK_pos : 0 < K_card := by positivity
    let c₁ : ℝ := ψ w_min / K_card
    have hc₁_pos : 0 < c₁ := div_pos hψ_pos hK_pos
    have hcoercive_dir : ∀ w ∈ S,
        (∃ p : Σ m : Fin N, Fin (N' m), c₁ ≤ ⟪w, M_pt p⟫_ℝ) ∨ c₁ ≤ -⟪ρVec, w⟫_ℝ := by
      intro w hwS
      by_contra hlt
      push Not at hlt
      have h1 : ∀ p : Σ m : Fin N, Fin (N' m), max ⟪w, M_pt p⟫_ℝ 0 < c₁ := fun p ↦
        max_lt (hlt.1 p) hc₁_pos
      have h2 : max (-⟪ρVec, w⟫_ℝ) 0 < c₁ := max_lt hlt.2 hc₁_pos
      have hsum_lt : (∑ p : Σ m : Fin N, Fin (N' m), max ⟪w, M_pt p⟫_ℝ 0) ≤
          (Fintype.card (Σ m : Fin N, Fin (N' m)) : ℝ) * c₁ := by
        calc (∑ p : Σ m : Fin N, Fin (N' m), max ⟪w, M_pt p⟫_ℝ 0)
            ≤ ∑ _p : Σ m : Fin N, Fin (N' m), c₁ := Finset.sum_le_sum fun p _ ↦ (h1 p).le
          _ = (Fintype.card (Σ m : Fin N, Fin (N' m)) : ℝ) * c₁ := by simp
      have hψ_lt : ψ w < K_card * c₁ := by dsimp only [ψ, K_card]; linarith
      have hψ_ge : K_card * c₁ ≤ ψ w := by
        have heq : K_card * c₁ = ψ w_min := by dsimp only [c₁]; field_simp [hK_pos.ne']
        rw [heq]; exact hw_min hwS
      linarith
    let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Σ m : Fin N, Fin (N' m) ↦
      dxi p.1 p.2)
    have hd_min_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hdxi p.1 p.2
    have hd_min_le : ∀ p : Σ m : Fin N, Fin (N' m), d_min ≤ dxi p.1 p.2 := fun p ↦
      Finset.inf'_le _ (Finset.mem_univ p)
    let J0 : ℝ := dvddvmDualObj l nodes dxi ρVec 0
    let M0 : ℝ := max J0 0
    let R : ℝ := max (4 * (‖ρVec‖ + 1) / (d_min * c₁ ^ 2) + M0) (M0 / c₁)
    let K : Set (EuclideanSpace ℝ (Fin (D + 2))) :=
      (V : Set (EuclideanSpace ℝ (Fin (D + 2)))) ∩
        {α : EuclideanSpace ℝ (Fin (D + 2)) | dvddvmDualObj l nodes dxi ρVec α ≤ J0}
    have hJ_cont : Continuous (dvddvmDualObj l nodes dxi ρVec) :=
      continuous_iff_continuousAt.mpr fun α ↦
        (hasGradientAt_dvddvmDualObj l nodes dxi ρVec α).continuousAt
    have hK_closed : IsClosed K :=
      (Submodule.isClosed_of_finiteDimensional V).inter (isClosed_Iic.preimage hJ_cont)
    have hK_bounded : Bornology.IsBounded K := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (D + 2))))
        (r := R)).subset fun α ⟨hαV, hαJ⟩ ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hα0 : α = 0
      · rw [hα0, norm_zero]
        exact le_trans (div_nonneg (le_max_right _ _) hc₁_pos.le) (le_max_right _ _)
      · have hr_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
        let w : EuclideanSpace ℝ (Fin (D + 2)) := ‖α‖⁻¹ • α
        have hwS : w ∈ S := ⟨Submodule.smul_mem V _ hαV, by
          simp [w, norm_smul, hr_pos.ne']⟩
        have hα_rw : α = ‖α‖ • w := by
          simp [w, smul_smul, mul_inv_cancel₀ hr_pos.ne']
        rcases hcoercive_dir w hwS with ⟨p, hp⟩ | hlin
        · have hterm_ge :
              d_min * (‖α‖ * c₁) ^ 2 / 4 ≤
                Real.exp ⟪α, M_pt p⟫_ℝ * dxi p.1 p.2 := by
            have harg_ge : ‖α‖ * c₁ ≤ ⟪α, M_pt p⟫_ℝ := by
              nth_rw 2 [hα_rw]
              rw [real_inner_smul_left]
              exact mul_le_mul_of_nonneg_left hp hr_pos.le
            have hexp_ge := le_trans (exp_ge_sq_div_four (by positivity : 0 ≤ ‖α‖ * c₁))
              (Real.exp_le_exp.mpr harg_ge)
            have hmul := mul_le_mul hexp_ge (hd_min_le p) hd_min_pos.le (Real.exp_pos _).le
            linarith
          have hsum_ge :
              d_min * (‖α‖ * c₁) ^ 2 / 4 ≤
                ∑ m : Fin N, ∑ k : Fin (N' m),
                  Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k := by
            rw [← Fintype.sum_sigma']
            refine le_trans hterm_ge (Finset.single_le_sum
              (f := fun q : Σ m : Fin N, Fin (N' m) ↦
                Real.exp ⟪α, dvdmElemMoment l q.1 (nodes q.1 q.2)⟫_ℝ * dxi q.1 q.2)
              (fun q _ ↦ mul_nonneg (Real.exp_pos _).le (hdxi q.1 q.2).le) (Finset.mem_univ p))
          have hlin_le : ⟪ρVec, α⟫_ℝ ≤ ‖ρVec‖ * ‖α‖ := by
            calc ⟪ρVec, α⟫_ℝ ≤ |⟪ρVec, α⟫_ℝ| := le_abs_self _
              _ ≤ ‖ρVec‖ * ‖α‖ := abs_real_inner_le_norm ρVec α
          have hquad_le : d_min * (‖α‖ * c₁) ^ 2 / 4 - ‖ρVec‖ * ‖α‖ ≤ M0 := by
            have hJ_ge : d_min * (‖α‖ * c₁) ^ 2 / 4 - ‖ρVec‖ * ‖α‖ ≤
                dvddvmDualObj l nodes dxi ρVec α := by
              rw [dvddvmDualObj_apply]; linarith
            exact le_trans hJ_ge (le_trans hαJ (le_max_left _ _))
          by_contra hr_gt
          push Not at hr_gt
          have hR1 : 4 * (‖ρVec‖ + 1) / (d_min * c₁ ^ 2) + M0 < ‖α‖ :=
            lt_of_le_of_lt (le_max_left _ _) hr_gt
          have hM0_nn : 0 ≤ M0 := le_max_right _ _
          have hd_c_pos : 0 < d_min * c₁ ^ 2 := mul_pos hd_min_pos (sq_pos_of_pos hc₁_pos)
          have hr1 : 4 * (‖ρVec‖ + 1) / (d_min * c₁ ^ 2) < ‖α‖ := by linarith
          have hcoef : ‖ρVec‖ + 1 < d_min * c₁ ^ 2 * ‖α‖ / 4 := by
            rw [div_lt_iff₀ hd_c_pos] at hr1; linarith
          have hr2 : M0 < ‖α‖ := by
            have : 0 < 4 * (‖ρVec‖ + 1) / (d_min * c₁ ^ 2) := by positivity
            linarith
          have hprod : ‖α‖ * 1 < ‖α‖ * (d_min * c₁ ^ 2 * ‖α‖ / 4 - ‖ρVec‖) :=
            mul_lt_mul_of_pos_left (by linarith) hr_pos
          nlinarith
        · have hsum_nn :
              0 ≤ ∑ m : Fin N, ∑ k : Fin (N' m),
                Real.exp ⟪α, dvdmElemMoment l m (nodes m k)⟫_ℝ * dxi m k :=
            Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
              mul_nonneg (Real.exp_pos _).le (hdxi m k).le
          have hlin_ge : c₁ * ‖α‖ ≤ -⟪ρVec, α⟫_ℝ := by
            nth_rw 2 [hα_rw]
            rw [real_inner_smul_right]
            have hmul := mul_le_mul_of_nonneg_left hlin hr_pos.le
            linarith
          have hJ_ge : c₁ * ‖α‖ ≤ M0 := by
            have : c₁ * ‖α‖ ≤ dvddvmDualObj l nodes dxi ρVec α := by
              rw [dvddvmDualObj_apply]; linarith
            exact le_trans this (le_trans hαJ (le_max_left _ _))
          exact (le_div_iff₀ hc₁_pos).mpr (by linarith) |>.trans (le_max_right _ _)
    have hK_compact : IsCompact K :=
      Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bounded⟩
    have hK_ne : K.Nonempty :=
      ⟨0, ⟨Submodule.zero_mem V, show dvddvmDualObj l nodes dxi ρVec 0 ≤ J0 from le_rfl⟩⟩
    obtain ⟨α', hα'K, hα'_minK⟩ := hK_compact.exists_isMinOn hK_ne hJ_cont.continuousOn
    have hα'_min : IsMinOn (dvddvmDualObj l nodes dxi ρVec) Set.univ α' := by
      intro α _
      change dvddvmDualObj l nodes dxi ρVec α' ≤ dvddvmDualObj l nodes dxi ρVec α
      rw [hJ_proj α]
      let αV := V.starProjection α
      have hαV_mem : αV ∈ V := V.starProjection_apply_mem α
      by_cases hle : dvddvmDualObj l nodes dxi ρVec αV ≤ J0
      · exact hα'_minK ⟨hαV_mem, hle⟩
      · exact le_trans hα'K.2 (le_of_not_ge hle)
    exact ⟨α', hα'_min,
      (dvddvmDualObj_isMinOn_iff l nodes (fun m k ↦ (hdxi m k).le) ρVec α').mp hα'_min⟩

/-- Uniqueness of exponential equilibrium values `exp ⟪α, m_{mk}⟫` when two dual parameters
produce the same discrete macroscopic vector `dvddvmMacroVec`. -/
theorem dvddvm_eq_of_macroVec_eq {D N : ℕ} {N' : Fin N → ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ}
    (hdxi : ∀ m k, 0 < dxi m k) {α₁ α₂ : EuclideanSpace ℝ (Fin (D + 2))}
    (h_eq :
      dvddvmMacroVec l nodes dxi (fun m k ↦ Real.exp ⟪α₁, dvdmElemMoment l m (nodes m k)⟫_ℝ) =
        dvddvmMacroVec l nodes dxi
          (fun m k ↦ Real.exp ⟪α₂, dvdmElemMoment l m (nodes m k)⟫_ℝ)) :
    ∀ m k, Real.exp ⟪α₁, dvdmElemMoment l m (nodes m k)⟫_ℝ =
      Real.exp ⟪α₂, dvdmElemMoment l m (nodes m k)⟫_ℝ := by
  have h1 := dvddvmEntropy_exp_le hdxi α₁ (fun _ _ ↦ (Real.exp_pos _).le) h_eq.symm
  have h2 := dvddvmEntropy_exp_le hdxi α₂ (fun _ _ ↦ (Real.exp_pos _).le) h_eq
  exact (h2.2.mp (le_antisymm h2.1 h1.1))

/-- Uniqueness of the dual multiplier `α` when the elementary collision invariants span
`ℝ^{D+2}`. -/
theorem dvddvmAlpha_eq_of_span {D N : ℕ} {N' : Fin N → ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ}
    (hdxi : ∀ m k, 0 < dxi m k)
    (hspan : Submodule.span ℝ (Set.range fun p : Σ m : Fin N, Fin (N' m) ↦
      dvdmElemMoment l p.1 (nodes p.1 p.2)) = ⊤)
    {α₁ α₂ : EuclideanSpace ℝ (Fin (D + 2))}
    (h_eq :
      dvddvmMacroVec l nodes dxi (fun m k ↦ Real.exp ⟪α₁, dvdmElemMoment l m (nodes m k)⟫_ℝ) =
        dvddvmMacroVec l nodes dxi
          (fun m k ↦ Real.exp ⟪α₂, dvdmElemMoment l m (nodes m k)⟫_ℝ)) :
    α₁ = α₂ := by
  have hE := dvddvm_eq_of_macroVec_eq hdxi h_eq
  have hpt : ∀ p : Σ m : Fin N, Fin (N' m),
      ⟪α₁ - α₂, dvdmElemMoment l p.1 (nodes p.1 p.2)⟫_ℝ = 0 := fun p ↦ by
    have hlog := congrArg Real.log (hE p.1 p.2)
    simp only [Real.log_exp] at hlog
    rw [inner_sub_left, hlog, sub_self]
  have horth : ∀ v ∈ Submodule.span ℝ (Set.range fun p : Σ m : Fin N, Fin (N' m) ↦
      dvdmElemMoment l p.1 (nodes p.1 p.2)), ⟪α₁ - α₂, v⟫_ℝ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨p, rfl⟩; exact hpt p
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  have hself : ⟪α₁ - α₂, α₁ - α₂⟫_ℝ = 0 :=
    horth (α₁ - α₂) (hspan.symm ▸ Submodule.mem_top)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- **Theorem 4.1 (`thm:dvddvm_equil`, L585–595)**:
if `ρVec` is strictly realizable with positive weights `dxi m k > 0`, there exists a unique
nonnegative discrete equilibrium `E` minimizing `dvddvmEntropy dxi` subject to
`dvddvmMacroVec l nodes dxi E = ρVec`. Moreover, `E` is strictly positive and admits the
exponential representation `E m k = exp ⟪α', dvdmElemMoment l m (nodes m k)⟫` for a global
minimizer `α'` of `dvddvmDualObj l nodes dxi ρVec`. -/
theorem dvd_dvm_I_equil_exists_unique {D N : ℕ} {N' : Fin N → ℕ}
    {l : Fin N → EuclideanSpace ℝ (Fin D)} {nodes dxi : ∀ m : Fin N, Fin (N' m) → ℝ}
    (hdxi : ∀ m k, 0 < dxi m k) {ρVec : EuclideanSpace ℝ (Fin (D + 2))}
    (hreal : IsStrictlyRealizableDvddvm l nodes dxi ρVec) :
    ∃ (E : ∀ m : Fin N, Fin (N' m) → ℝ) (α' : EuclideanSpace ℝ (Fin (D + 2))),
      (∀ m k, 0 < E m k) ∧
      dvddvmMacroVec l nodes dxi E = ρVec ∧
      (∀ m k, E m k = Real.exp ⟪α', dvdmElemMoment l m (nodes m k)⟫_ℝ) ∧
      IsMinOn (dvddvmDualObj l nodes dxi ρVec) Set.univ α' ∧
      (∀ g : ∀ m : Fin N, Fin (N' m) → ℝ,
        (∀ m k, 0 ≤ g m k) → dvddvmMacroVec l nodes dxi g = ρVec →
          dvddvmEntropy dxi E ≤ dvddvmEntropy dxi g ∧
            (dvddvmEntropy dxi E = dvddvmEntropy dxi g ↔ g = E)) ∧
      (∀ E' : ∀ m : Fin N, Fin (N' m) → ℝ,
        (∀ m k, 0 ≤ E' m k) → dvddvmMacroVec l nodes dxi E' = ρVec →
        (∀ g : ∀ m : Fin N, Fin (N' m) → ℝ,
          (∀ m k, 0 ≤ g m k) → dvddvmMacroVec l nodes dxi g = ρVec →
            dvddvmEntropy dxi E' ≤ dvddvmEntropy dxi g) →
        E' = E) := by
  obtain ⟨α', hα'_min, hα'_sol⟩ := exists_dvddvmDualObj_minimizer hdxi hreal
  let E : ∀ m : Fin N, Fin (N' m) → ℝ :=
    fun m k ↦ Real.exp ⟪α', dvdmElemMoment l m (nodes m k)⟫_ℝ
  have hopt : ∀ g : ∀ m : Fin N, Fin (N' m) → ℝ,
      (∀ m k, 0 ≤ g m k) → dvddvmMacroVec l nodes dxi g = ρVec →
        dvddvmEntropy dxi E ≤ dvddvmEntropy dxi g ∧
          (dvddvmEntropy dxi E = dvddvmEntropy dxi g ↔ g = E) := by
    intro g hg_nn hg_mac
    have h := dvddvmEntropy_exp_le hdxi α' hg_nn (hg_mac.trans hα'_sol.symm)
    refine ⟨h.1, ?_⟩
    rw [h.2]
    exact ⟨fun hfg ↦ funext fun m ↦ funext fun k ↦ hfg m k, fun hfg m k ↦ by rw [hfg]⟩
  refine ⟨E, α', fun _ _ ↦ Real.exp_pos _, hα'_sol, fun _ _ ↦ rfl, hα'_min, hopt, ?_⟩
  intro E' hE'_nn hE'_mac hE'_min
  have h1 := (hopt E' hE'_nn hE'_mac).1
  have h2 := hE'_min E (fun _ _ ↦ (Real.exp_pos _).le) hα'_sol
  exact (hopt E' hE'_nn hE'_mac).2.mp (le_antisymm h1 h2)

/-! ## DVD-DVM-II Per-Direction Equilibrium (`eq:dvddvm_discH_dir`, `eq:dvddvm_eq_dir`) -/

/-- Directional elementary collision invariant `m'_{mk} = (1, ξ, ξ² / 2) ∈ ℝ³` (`L614`). -/
noncomputable def dvddvmDirElemMoment (ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  dvdmPack 1 (WithLp.toLp 2 ![ξ]) (ξ ^ 2 / 2)

theorem dvddvmDirElemMoment_def (ξ : ℝ) :
    dvddvmDirElemMoment ξ = dvdmPack 1 (WithLp.toLp 2 ![ξ]) (ξ ^ 2 / 2) := by rfl

@[simp]
theorem dvdmHead_dvddvmDirElemMoment (ξ : ℝ) :
    dvdmHead (dvddvmDirElemMoment ξ) = 1 := by
  rw [dvddvmDirElemMoment_def, dvdmHead_dvdmPack]

@[simp]
theorem dvdmMid_dvddvmDirElemMoment (ξ : ℝ) :
    dvdmMid (dvddvmDirElemMoment ξ) = WithLp.toLp 2 ![ξ] := by
  rw [dvddvmDirElemMoment_def, dvdmMid_dvdmPack]

@[simp]
theorem dvdmLast_dvddvmDirElemMoment (ξ : ℝ) :
    dvdmLast (dvddvmDirElemMoment ξ) = ξ ^ 2 / 2 := by
  rw [dvddvmDirElemMoment_def, dvdmLast_dvdmPack]

/-- Identification of `dvddvmDirElemMoment` with `dvdmElemMoment` in `D = 1, N = 1`. -/
theorem dvddvmDirElemMoment_eq_dvdmElemMoment (ξ : ℝ) :
    dvddvmDirElemMoment ξ =
      dvdmElemMoment (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ)) 0 ξ := by
  refine dvdm_ext ?_ ?_ ?_
  · simp
  · ext i; fin_cases i; simp [dvdmMid_dvdmElemMoment]
  · simp

/-- Per-direction target moment vector `ρ_m' = ρ_m (1, u_m, (u_m² + σ²) / 2) ∈ ℝ³` (`L618`). -/
noncomputable def dvddvmDirState (ρDir uDir σSq : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  dvdmPack ρDir (WithLp.toLp 2 ![ρDir * uDir]) (ρDir * (uDir ^ 2 + σSq) / 2)

theorem dvddvmDirState_def (ρDir uDir σSq : ℝ) :
    dvddvmDirState ρDir uDir σSq =
      dvdmPack ρDir (WithLp.toLp 2 ![ρDir * uDir]) (ρDir * (uDir ^ 2 + σSq) / 2) := by rfl

@[simp]
theorem dvdmHead_dvddvmDirState (ρDir uDir σSq : ℝ) :
    dvdmHead (dvddvmDirState ρDir uDir σSq) = ρDir := by
  rw [dvddvmDirState_def, dvdmHead_dvdmPack]

@[simp]
theorem dvdmMid_dvddvmDirState (ρDir uDir σSq : ℝ) :
    dvdmMid (dvddvmDirState ρDir uDir σSq) = WithLp.toLp 2 ![ρDir * uDir] := by
  rw [dvddvmDirState_def, dvdmMid_dvdmPack]

@[simp]
theorem dvdmLast_dvddvmDirState (ρDir uDir σSq : ℝ) :
    dvdmLast (dvddvmDirState ρDir uDir σSq) = ρDir * (uDir ^ 2 + σSq) / 2 := by
  rw [dvddvmDirState_def, dvdmLast_dvdmPack]

/-- Per-direction discrete macroscopic moment vector `∑ k, (g k * dxi k) • m'_{mk} ∈ ℝ³`. -/
noncomputable def dvddvmDirMacroVec {n : ℕ} (nodes dxi g : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ k : Fin n, (g k * dxi k) • dvddvmDirElemMoment (nodes k)

theorem dvddvmDirMacroVec_def {n : ℕ} (nodes dxi g : Fin n → ℝ) :
    dvddvmDirMacroVec nodes dxi g =
      ∑ k : Fin n, (g k * dxi k) • dvddvmDirElemMoment (nodes k) := by rfl

@[simp]
theorem dvddvmDirMacroVec_apply {n : ℕ} (nodes dxi g : Fin n → ℝ) :
    dvddvmDirMacroVec nodes dxi g =
      ∑ k : Fin n, (g k * dxi k) • dvddvmDirElemMoment (nodes k) := by rfl

theorem dvddvmDirMacroVec_eq_dvddvmMacroVec {n : ℕ} (nodes dxi g : Fin n → ℝ) :
    dvddvmDirMacroVec nodes dxi g =
      dvddvmMacroVec (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ))
        (fun _ ↦ nodes) (fun _ ↦ dxi) (fun _ ↦ g) := by
  simp only [dvddvmDirMacroVec_apply, dvddvmMacroVec_apply, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dvddvmDirElemMoment_eq_dvdmElemMoment]

theorem dvdmHead_dvddvmDirMacroVec {n : ℕ} (nodes dxi g : Fin n → ℝ) :
    dvdmHead (dvddvmDirMacroVec nodes dxi g) = ∑ k : Fin n, g k * dxi k := by
  simp

theorem dvdmMid_zero_dvddvmDirMacroVec {n : ℕ} (nodes dxi g : Fin n → ℝ) :
    dvdmMid (dvddvmDirMacroVec nodes dxi g) 0 = ∑ k : Fin n, g k * dxi k * nodes k := by
  have h0 : dvdmMid (dvddvmDirMacroVec nodes dxi g) 0 =
      ⟪EuclideanSpace.single 0 (1 : ℝ), dvdmMid (dvddvmDirMacroVec nodes dxi g)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h0, dvddvmDirMacroVec_apply, dvdmMid_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [EuclideanSpace.inner_single_left, mul_assoc]

theorem dvdmLast_dvddvmDirMacroVec {n : ℕ} (nodes dxi g : Fin n → ℝ) :
    dvdmLast (dvddvmDirMacroVec nodes dxi g) = ∑ k : Fin n, g k * dxi k * (nodes k ^ 2 / 2) := by
  simp

/-- Per-direction discrete kinetic entropy `H_m[{g_{mk}}] = ∑ k, (g k * log (g k) - g k) * dxi k`
(Eq. `eq:dvddvm_discH_dir`). -/
noncomputable def dvddvmDirEntropy {n : ℕ} (dxi g : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (g k * Real.log (g k) - g k) * dxi k

theorem dvddvmDirEntropy_def {n : ℕ} (dxi g : Fin n → ℝ) :
    dvddvmDirEntropy dxi g = ∑ k : Fin n, (g k * Real.log (g k) - g k) * dxi k := by rfl

theorem dvddvmDirEntropy_apply {n : ℕ} (dxi g : Fin n → ℝ) :
    dvddvmDirEntropy dxi g = ∑ k : Fin n, (g k * Real.log (g k) - g k) * dxi k := by rfl

theorem dvddvmDirEntropy_eq_dvddvmEntropy {n : ℕ} (dxi g : Fin n → ℝ) :
    dvddvmDirEntropy dxi g =
      dvddvmEntropy (N' := fun _ : Fin 1 ↦ n) (fun _ ↦ dxi) (fun _ ↦ g) := by
  simp [dvddvmDirEntropy_apply, dvddvmEntropy_apply]

/-- Per-direction dual objective `J_m(α) = ∑ k, exp ⟪α, m'_{mk}⟫ * dxi k - ⟪ρDirVec, α⟫`
(`L616`). -/
noncomputable def dvddvmDirDualObj {n : ℕ} (nodes dxi : Fin n → ℝ)
    (ρDirVec α : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ k : Fin n, Real.exp ⟪α, dvddvmDirElemMoment (nodes k)⟫_ℝ * dxi k) - ⟪ρDirVec, α⟫_ℝ

theorem dvddvmDirDualObj_def {n : ℕ} (nodes dxi : Fin n → ℝ)
    (ρDirVec α : EuclideanSpace ℝ (Fin 3)) :
    dvddvmDirDualObj nodes dxi ρDirVec α =
      (∑ k : Fin n, Real.exp ⟪α, dvddvmDirElemMoment (nodes k)⟫_ℝ * dxi k) - ⟪ρDirVec, α⟫_ℝ := by
  rfl

theorem dvddvmDirDualObj_apply {n : ℕ} (nodes dxi : Fin n → ℝ)
    (ρDirVec α : EuclideanSpace ℝ (Fin 3)) :
    dvddvmDirDualObj nodes dxi ρDirVec α =
      (∑ k : Fin n, Real.exp ⟪α, dvddvmDirElemMoment (nodes k)⟫_ℝ * dxi k) - ⟪ρDirVec, α⟫_ℝ := by
  rfl

theorem dvddvmDirDualObj_eq_dvddvmDualObj {n : ℕ} (nodes dxi : Fin n → ℝ)
    (ρDirVec α : EuclideanSpace ℝ (Fin 3)) :
    dvddvmDirDualObj nodes dxi ρDirVec α =
      dvddvmDualObj (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ))
        (fun _ ↦ nodes) (fun _ ↦ dxi) ρDirVec α := by
  simp only [dvddvmDirDualObj_apply, dvddvmDualObj_apply, Fin.sum_univ_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dvddvmDirElemMoment_eq_dvdmElemMoment]

/-- Strict realizability of a 3-moment target `ρDirVec ∈ ℝ³` on a single-direction discrete
grid. -/
def IsStrictlyRealizableDvddvmDir {n : ℕ} (nodes dxi : Fin n → ℝ)
    (ρDirVec : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ g : Fin n → ℝ, (∀ k, 0 < g k) ∧ dvddvmDirMacroVec nodes dxi g = ρDirVec

@[simp]
theorem isStrictlyRealizableDvddvmDir_iff {n : ℕ} (nodes dxi : Fin n → ℝ)
    (ρDirVec : EuclideanSpace ℝ (Fin 3)) :
    IsStrictlyRealizableDvddvmDir nodes dxi ρDirVec ↔
      ∃ g : Fin n → ℝ, (∀ k, 0 < g k) ∧ dvddvmDirMacroVec nodes dxi g = ρDirVec := Iff.rfl

/-- **DVD-DVM-II per-direction equilibrium existence and uniqueness
(`eq:dvddvm_eq_dir`, L610–618)**: for each direction, strict realizability of `ρDirVec` yields a
unique nonnegative entropy minimizer `E k = exp ⟪α', (1, ξ_k, ξ_k² / 2)⟫`, where `α' ∈ ℝ³`
minimizes `J_m`. -/
theorem dvd_dvm_II_dir_equil_exists_unique {n : ℕ} {nodes dxi : Fin n → ℝ}
    (hdxi : ∀ k, 0 < dxi k) {ρDirVec : EuclideanSpace ℝ (Fin 3)}
    (hreal : IsStrictlyRealizableDvddvmDir nodes dxi ρDirVec) :
    ∃ (E : Fin n → ℝ) (α' : EuclideanSpace ℝ (Fin 3)),
      (∀ k, 0 < E k) ∧
      dvddvmDirMacroVec nodes dxi E = ρDirVec ∧
      (∀ k, E k = Real.exp ⟪α', dvddvmDirElemMoment (nodes k)⟫_ℝ) ∧
      IsMinOn (dvddvmDirDualObj nodes dxi ρDirVec) Set.univ α' ∧
      (∀ g : Fin n → ℝ, (∀ k, 0 ≤ g k) → dvddvmDirMacroVec nodes dxi g = ρDirVec →
        dvddvmDirEntropy dxi E ≤ dvddvmDirEntropy dxi g ∧
          (dvddvmDirEntropy dxi E = dvddvmDirEntropy dxi g ↔ g = E)) ∧
      (∀ E' : Fin n → ℝ, (∀ k, 0 ≤ E' k) → dvddvmDirMacroVec nodes dxi E' = ρDirVec →
        (∀ g : Fin n → ℝ, (∀ k, 0 ≤ g k) → dvddvmDirMacroVec nodes dxi g = ρDirVec →
          dvddvmDirEntropy dxi E' ≤ dvddvmDirEntropy dxi g) →
        E' = E) := by
  let l₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  have hdxi₁ : ∀ (m : Fin 1) (k : Fin n), 0 < (fun _ ↦ dxi) m k := fun _ k ↦ hdxi k
  have hreal₁ : IsStrictlyRealizableDvddvm l₁ (fun _ ↦ nodes) (fun _ ↦ dxi) ρDirVec := by
    obtain ⟨g, hg_pos, hg_eq⟩ := hreal
    refine ⟨fun _ ↦ g, fun _ k ↦ hg_pos k, ?_⟩
    rw [← dvddvmDirMacroVec_eq_dvddvmMacroVec]
    exact hg_eq
  obtain ⟨E₁, α', hE_pos, hE_mac, hE_exp, hα'_min, hE_opt, hE_uniq⟩ :=
    dvd_dvm_I_equil_exists_unique hdxi₁ hreal₁
  refine ⟨E₁ 0, α', fun k ↦ hE_pos 0 k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dvddvmDirMacroVec_eq_dvddvmMacroVec]
    convert hE_mac using 2
    ext m k
    fin_cases m; rfl
  · intro k
    rw [hE_exp 0 k, dvddvmDirElemMoment_eq_dvdmElemMoment]
  · intro β _
    change dvddvmDirDualObj nodes dxi ρDirVec α' ≤ dvddvmDirDualObj nodes dxi ρDirVec β
    rw [dvddvmDirDualObj_eq_dvddvmDualObj, dvddvmDirDualObj_eq_dvddvmDualObj]
    exact hα'_min (Set.mem_univ β)
  · intro g hg_nn hg_mac
    have h1 := hE_opt (fun (_ : Fin 1) ↦ g) (fun _ k ↦ hg_nn k) (by
      rw [← dvddvmDirMacroVec_eq_dvddvmMacroVec]; exact hg_mac)
    have hE_eq : dvddvmDirEntropy dxi (E₁ 0) = dvddvmEntropy (fun (_ : Fin 1) ↦ dxi) E₁ := by
      rw [dvddvmDirEntropy_eq_dvddvmEntropy]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      fin_cases m; rfl
    have hg_eq : dvddvmDirEntropy dxi g =
        dvddvmEntropy (fun (_ : Fin 1) ↦ dxi) (fun (_ : Fin 1) ↦ g) :=
      dvddvmDirEntropy_eq_dvddvmEntropy dxi g
    rw [hE_eq, hg_eq]
    refine ⟨h1.1, ?_⟩
    rw [h1.2]
    constructor
    · intro hfun; ext k; exact congrFun (congrFun hfun 0) k
    · intro hfun; ext m k; fin_cases m; exact congrFun hfun k
  · intro E' hE'_nn hE'_mac hE'_min
    have huniq := hE_uniq (fun (_ : Fin 1) ↦ E') (fun _ k ↦ hE'_nn k)
      (by rw [← dvddvmDirMacroVec_eq_dvddvmMacroVec]; exact hE'_mac)
      (fun g hg_nn hg_mac ↦ by
        have h := hE'_min (g 0) (fun k ↦ hg_nn 0 k) (by
          rw [dvddvmDirMacroVec_eq_dvddvmMacroVec]
          convert hg_mac using 2
          ext m k; fin_cases m; rfl)
        rw [dvddvmDirEntropy_eq_dvddvmEntropy, dvddvmDirEntropy_eq_dvddvmEntropy] at h
        convert h using 1
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        fin_cases m; rfl)
    exact congrFun huniq 0

/-- Aggregating per-direction macroscopic vectors `(ρ_m, ρ_m u_m, ρ_m (u_m² + σ²) / 2)` recovers
the total DVD-DVM macroscopic vector `dvddvmMacroVec`. -/
theorem dvddvmMacroVec_of_dirMacroVec {D N : ℕ} {N' : Fin N → ℕ}
    (l : Fin N → EuclideanSpace ℝ (Fin D))
    (nodes dxi g : ∀ m : Fin N, Fin (N' m) → ℝ)
    {ρm um : Fin N → ℝ} {σSq : ℝ}
    (hdir : ∀ m : Fin N, dvddvmDirMacroVec (nodes m) (dxi m) (g m) =
      dvddvmDirState (ρm m) (um m) σSq) :
    dvddvmMacroVec l nodes dxi g =
      dvdmPack (∑ m : Fin N, ρm m) (∑ m : Fin N, (ρm m * um m) • l m)
        (∑ m : Fin N, ρm m * (um m ^ 2 + σSq) / 2) := by
  refine dvdm_ext ?_ ?_ ?_
  · rw [dvdmHead_dvddvmMacroVec, dvdmHead_dvdmPack]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h0 := congrArg dvdmHead (hdir m)
    rwa [dvdmHead_dvddvmDirMacroVec, dvdmHead_dvddvmDirState] at h0
  · rw [dvdmMid_dvddvmMacroVec, dvdmMid_dvdmPack]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 := congrArg (fun v ↦ dvdmMid v 0) (hdir m)
    rw [dvdmMid_zero_dvddvmDirMacroVec, dvdmMid_dvddvmDirState] at h1
    simp only [Matrix.cons_val_zero] at h1
    rw [← Finset.sum_smul]
    congr 1
    calc (∑ k : Fin (N' m), nodes m k * (g m k * dxi m k))
        = ∑ k : Fin (N' m), g m k * dxi m k * nodes m k :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ρm m * um m := h1
  · rw [dvdmLast_dvddvmMacroVec, dvdmLast_dvdmPack]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h2 := congrArg dvdmLast (hdir m)
    rwa [dvdmLast_dvddvmDirMacroVec, dvdmLast_dvddvmDirState] at h2

/-! ## Non-Minimality Witness for DVD-DVM-II (`L618–619`) -/

/-- **Non-minimality of DVD-DVM-II for the total discrete entropy (`L618–619`)**:
in `D = 2` with `N = 2` coordinate directions, uniform 3-node speed grid `{-1, 0, 1}`, and
unit spacing `Δξ = 1`, the DVD-DVM-II per-direction equilibrium `{E^{II}_{mk}}` matching
directional moments `(ρ_m, u_m, σ²)` from `α = (0, (1/2, 0), -4)` preserves the exact total
macroscopic vector `ρVec`, yet has strictly larger total discrete entropy `dvddvmEntropy` than
the DVD-DVM-I equilibrium `{E^I_{mk}}`. -/
theorem exists_dvdDvmII_not_min_total_entropy :
    ∃ (l : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (nodes dxi : ∀ _ : Fin 2, Fin 3 → ℝ)
      (α : EuclideanSpace ℝ (Fin 4))
      (E_I E_II : ∀ _ : Fin 2, Fin 3 → ℝ)
      (α_I : EuclideanSpace ℝ (Fin 4))
      (α_II : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      IsDvdmDirectionSet l ∧
      (∀ m k, 0 < dxi m k) ∧
      α ∈ dvdmDomain ∧
      (∀ m k, 0 < E_I m k) ∧
      (∀ m k, 0 < E_II m k) ∧
      (∀ m k, E_I m k = Real.exp ⟪α_I, dvdmElemMoment l m (nodes m k)⟫_ℝ) ∧
      dvddvmMacroVec l nodes dxi E_I = dvdmMacroVec l (dvdmExpEquil l α) ∧
      IsMinOn (dvddvmDualObj l nodes dxi (dvdmMacroVec l (dvdmExpEquil l α))) Set.univ α_I ∧
      (∀ m k, E_II m k = Real.exp ⟪α_II m, dvddvmDirElemMoment (nodes m k)⟫_ℝ) ∧
      (∀ m, dvddvmDirMacroVec (nodes m) (dxi m) (E_II m) =
        dvddvmDirState (dvdmDirDensity l α m) (dvdmDirVel l α m) (dvdmSigmaSq α)) ∧
      (∀ m, IsMinOn (dvddvmDirDualObj (nodes m) (dxi m)
        (dvddvmDirState (dvdmDirDensity l α m) (dvdmDirVel l α m) (dvdmSigmaSq α)))
        Set.univ (α_II m)) ∧
      dvddvmMacroVec l nodes dxi E_II = dvdmMacroVec l (dvdmExpEquil l α) ∧
      dvddvmEntropy dxi E_I < dvddvmEntropy dxi E_II := by
  let l : Fin 2 → EuclideanSpace ℝ (Fin 2) := coordDir 2
  let nodes : ∀ _ : Fin 2, Fin 3 → ℝ := fun _ ↦ uniformSpeedGrid 3 1 (-1)
  let dxi : ∀ _ : Fin 2, Fin 3 → ℝ := fun _ _ ↦ 1
  let α : EuclideanSpace ℝ (Fin 4) := dvdmPack 0 (WithLp.toLp 2 ![1 / 2, 0]) (-4)
  have hl : IsDvdmDirectionSet l := isDvdmDirectionSet_coordDir 2
  have hdxi : ∀ m k, 0 < dxi m k := fun _ _ ↦ one_pos
  have hα : α ∈ dvdmDomain := by rw [mem_dvdmDomain_iff]; simp [α]
  have hσ : dvdmSigmaSq α = 1 / 4 := by
    rw [dvdmSigmaSq_def]; simp [α]
  have hu0 : dvdmDirVel l α 0 = 1 / 8 := by
    rw [dvdmDirVel_def, hσ]
    simp [l, α, coordDir_apply, EuclideanSpace.inner_single_left]
    norm_num
  have hu1 : dvdmDirVel l α 1 = 0 := by
    rw [dvdmDirVel_def, hσ]
    simp [l, α, coordDir_apply, EuclideanSpace.inner_single_left]
  let ρm : Fin 2 → ℝ := dvdmDirDensity l α
  let um : Fin 2 → ℝ := dvdmDirVel l α
  let σSq : ℝ := dvdmSigmaSq α
  have hρ_pos : ∀ m, 0 < ρm m := fun m ↦ dvdmDirDensity_pos l hα m
  have hnodes0 : ∀ m, nodes m 0 = -1 := fun m ↦ by simp [nodes]
  have hnodes1 : ∀ m, nodes m 1 = 0 := fun m ↦ by simp [nodes]
  have hnodes2 : ∀ m, nodes m 2 = 1 := fun m ↦ by simp [nodes]; norm_num
  let g_wit : ∀ _ : Fin 2, Fin 3 → ℝ := fun m ↦
    ![ρm m * (um m ^ 2 + σSq - um m) / 2,
      ρm m * (1 - (um m ^ 2 + σSq)),
      ρm m * (um m ^ 2 + σSq + um m) / 2]
  have hg_pos : ∀ m k, 0 < g_wit m k := fun m k ↦ by
    have hrm0 : 0 < ρm 0 := hρ_pos 0
    have hrm1 : 0 < ρm 1 := hρ_pos 1
    fin_cases m <;> fin_cases k <;> dsimp [g_wit, um, σSq]
    · rw [hu0, hσ]; nlinarith
    · rw [hu0, hσ]; nlinarith
    · rw [hu0, hσ]; nlinarith
    · rw [hu1, hσ]; nlinarith
    · rw [hu1, hσ]; nlinarith
    · rw [hu1, hσ]; nlinarith
  have hg_mac : ∀ m, dvddvmDirMacroVec (nodes m) (dxi m) (g_wit m) =
      dvddvmDirState (ρm m) (um m) σSq := fun m ↦ by
    refine dvdm_ext ?_ ?_ ?_
    · rw [dvdmHead_dvddvmDirMacroVec, dvdmHead_dvddvmDirState, Fin.sum_univ_three]
      simp [dxi, g_wit]; ring
    · ext i; fin_cases i
      have hmid := dvdmMid_zero_dvddvmDirMacroVec (nodes m) (dxi m) (g_wit m)
      change dvdmMid (dvddvmDirMacroVec (nodes m) (dxi m) (g_wit m)) 0 =
        dvdmMid (dvddvmDirState (ρm m) (um m) σSq) 0
      rw [hmid, dvdmMid_dvddvmDirState]
      simp [Fin.sum_univ_three, dxi, hnodes0 m, hnodes1 m, hnodes2 m, g_wit]; ring
    · rw [dvdmLast_dvddvmDirMacroVec, dvdmLast_dvddvmDirState, Fin.sum_univ_three]
      simp [dxi, hnodes0 m, hnodes1 m, hnodes2 m, g_wit]; ring
  have hreal_dir : ∀ m, IsStrictlyRealizableDvddvmDir (nodes m) (dxi m)
      (dvddvmDirState (ρm m) (um m) σSq) := fun m ↦ ⟨g_wit m, hg_pos m, hg_mac m⟩
  have hdir_sol := fun m ↦ dvd_dvm_II_dir_equil_exists_unique (hdxi m) (hreal_dir m)
  choose E_II α_II hEII_pos hEII_mac hEII_exp hαII_min _ _ using hdir_sol
  have hEII_total : dvddvmMacroVec l nodes dxi E_II = dvdmMacroVec l (dvdmExpEquil l α) := by
    rw [dvddvmMacroVec_of_dirMacroVec l nodes dxi E_II hEII_mac, dvdmMacroVec_dvdmExpEquil l hα]
  have hreal_I : IsStrictlyRealizableDvddvm l nodes dxi (dvdmMacroVec l (dvdmExpEquil l α)) :=
    ⟨E_II, hEII_pos, hEII_total⟩
  obtain ⟨E_I, α_I, hEI_pos, hEI_mac, hEI_exp, hαI_min, hEI_opt, _⟩ :=
    dvd_dvm_I_equil_exists_unique hdxi hreal_I
  have hEII_vals : ∀ m,
      E_II m 0 = ρm m * (um m ^ 2 + σSq - um m) / 2 ∧
      E_II m 1 = ρm m * (1 - (um m ^ 2 + σSq)) ∧
      E_II m 2 = ρm m * (um m ^ 2 + σSq + um m) / 2 := fun m ↦ by
    have h0 := congrArg dvdmHead (hEII_mac m)
    have h1 := congrArg (fun v ↦ dvdmMid v 0) (hEII_mac m)
    have h2 := congrArg dvdmLast (hEII_mac m)
    rw [dvdmHead_dvddvmDirMacroVec, dvdmHead_dvddvmDirState, Fin.sum_univ_three] at h0
    rw [dvdmMid_zero_dvddvmDirMacroVec, dvdmMid_dvddvmDirState, Fin.sum_univ_three] at h1
    rw [dvdmLast_dvddvmDirMacroVec, dvdmLast_dvddvmDirState, Fin.sum_univ_three] at h2
    simp only [dxi, mul_one, hnodes0 m, hnodes1 m, hnodes2 m, Matrix.cons_val_zero] at h0 h1 h2
    refine ⟨by linarith, by linarith, by linarith⟩
  have hE_ne : E_II ≠ E_I := by
    intro h_eq
    have hI_rel : ∀ m : Fin 2,
        E_I m 2 * E_I m 0 = Real.exp (dvdmLast α_I) * (E_I m 1) ^ 2 := fun m ↦ by
      rw [hEI_exp m 2, hEI_exp m 0, hEI_exp m 1, ← Real.exp_add,
        ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hmom :
          dvdmElemMoment l m (nodes m 2) + dvdmElemMoment l m (nodes m 0) =
            (2 : ℝ) • dvdmElemMoment l m (nodes m 1) + dvdmPack 0 0 1 := by
        refine dvdm_ext ?_ ?_ ?_
        · simp; norm_num
        · simp [hnodes0 m, hnodes1 m, hnodes2 m]
        · simp [hnodes0 m, hnodes1 m, hnodes2 m]; norm_num
      have hdot := congrArg (fun v ↦ ⟪α_I, v⟫_ℝ) hmom
      simp only [inner_add_right, real_inner_smul_right] at hdot
      have hlast : ⟪α_I, dvdmPack (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) 1⟫_ℝ = dvdmLast α_I := by
        rw [inner_eq_dvdmHead_mid_last, dvdmHead_dvdmPack, dvdmMid_dvdmPack, dvdmLast_dvdmPack]
        simp
      rw [hlast] at hdot
      push_cast
      linarith
    have hratio0 : 8836 * (E_II 0 2 * E_II 0 0) = 225 * (E_II 0 1) ^ 2 := by
      rcases hEII_vals 0 with ⟨h00, h01, h02⟩
      dsimp only [um, σSq] at h00 h01 h02
      rw [h00, h01, h02, hu0, hσ]
      ring
    have hratio1 : 36 * (E_II 1 2 * E_II 1 0) = (E_II 1 1) ^ 2 := by
      rcases hEII_vals 1 with ⟨h10, h11, h12⟩
      dsimp only [um, σSq] at h10 h11 h12
      rw [h10, h11, h12, hu1, hσ]
      ring
    rw [h_eq] at hratio0 hratio1
    rw [hI_rel 0] at hratio0
    rw [hI_rel 1] at hratio1
    have hc0 : 8836 * Real.exp (dvdmLast α_I) = 225 := by
      have hp : 0 < (E_I 0 1) ^ 2 := sq_pos_of_pos (hEI_pos 0 1)
      nlinarith
    have hc1 : 36 * Real.exp (dvdmLast α_I) = 1 := by
      have hp : 0 < (E_I 1 1) ^ 2 := sq_pos_of_pos (hEI_pos 1 1)
      nlinarith
    linarith
  have hopt_II := hEI_opt E_II (fun m k ↦ (hEII_pos m k).le) hEII_total
  have hlt : dvddvmEntropy dxi E_I < dvddvmEntropy dxi E_II :=
    lt_of_le_of_ne hopt_II.1 fun heq ↦ hE_ne (hopt_II.2.mp heq)
  exact ⟨l, nodes, dxi, α, E_I, E_II, α_I, α_II, hl, hdxi, hα, hEI_pos, hEII_pos,
    hEI_exp, hEI_mac, hαI_min, hEII_exp, hEII_mac, hαII_min, hEII_total, hlt⟩

end Papers.arxiv_2206_00572
