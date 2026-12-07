module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Lucas A. Santos, "An
   extended version of the Cayley-Hamilton-Ziebur Theorem", arXiv:2210.01976,
   https://arxiv.org/abs/2210.01976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Papers.arxiv_2210_01976.FractionalPowers
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Papers.arxiv_2210_01976.ExtendedZiebur
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.RingTheory.Nilpotent.Log

/-!
# General Principal Matrix Logarithm and Fractional Powers for Nonsingular Matrices

This module formalizes the general Section 3 definition $A^\alpha = e^{\alpha \log A}$ for
arbitrary nonsingular complex matrices $A \in M_k(\mathbb{C})$ ($\det A \ne 0$) from Flank D. M.
Bezerra and Lucas A. Santos, *"An extended version of the Cayley-Hamilton-Ziebur Theorem"*
(`arXiv:2210.01976v2`), proved under standard Lean axioms by reusing the canonical Jordan–Chevalley
principal matrix logarithm `PaperLib.LieAlgebra.principalMatrixLog`.

## Main declarations

* `Papers.arxiv_2210_01976.principalMatrixLog`: principal matrix logarithm $\log A$ for any
  nonsingular $A \in M_k(\mathbb{C})$ (recalled from `PaperLib.LieAlgebra.principalMatrixLog`).
* `Papers.arxiv_2210_01976.matrixRpow`: fractional power $A^\alpha = \exp(\alpha \log A)$.
* `Papers.arxiv_2210_01976.exp_principalMatrixLog`: $\exp(\log A) = A$ whenever $\det A \ne 0$.
* `Papers.arxiv_2210_01976.im_mem_Ioc_pi_of_isRoot_charpoly_principalMatrixLog`: every eigenvalue
  of $\log A$ lies in $\{z \in \mathbb{C} \mid -\pi < \mathrm{Im}\, z \le \pi\}$.
* `Papers.arxiv_2210_01976.principalMatrixLog_eq_posDefLog`,
  `Papers.arxiv_2210_01976.matrixRpow_eq_posDefRpow`,
  `Papers.arxiv_2210_01976.principalMatrixLog_eq_skewSymmTwoLog`,
  `Papers.arxiv_2210_01976.matrixRpow_skewSymmTwo_eq`: agreement with `posDefLog`, `posDefRpow`,
  and `skewSymmTwoLog`.

## Source correspondence

`main.tex` (`arXiv:2210.01976v2`, Section 3, lines 377–381):
`principalMatrixLog`, `matrixRpow`, `exp_principalMatrixLog`,
`im_mem_Ioc_pi_of_isRoot_charpoly_principalMatrixLog`.
-/

public section
noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2210_01976

/-! ### 1. Principal Matrix Logarithm and Fractional Powers -/

/-- **General principal matrix logarithm** for an arbitrary nonsingular matrix
$A \in M_k(\mathbb{C})$ ($\det A \ne 0$), recalled from the Jordan–Chevalley principal matrix
logarithm `PaperLib.LieAlgebra.principalMatrixLog`. -/
abbrev principalMatrixLog {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  PaperLib.LieAlgebra.principalMatrixLog A

/-- **General fractional matrix power** $A^\alpha = \exp(\alpha \log A)$ using the principal
matrix logarithm `principalMatrixLog A`. -/
def matrixRpow {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (α : ℝ) :
    Matrix (Fin k) (Fin k) ℂ :=
  NormedSpace.exp ((α : ℂ) • principalMatrixLog A)

/-- Unfolding identity for `matrixRpow`. -/
theorem matrixRpow_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (α : ℝ) :
    matrixRpow A α = NormedSpace.exp ((α : ℂ) • principalMatrixLog A) := by rfl

@[simp, grind =]
theorem matrixRpow_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    matrixRpow A 0 = 1 := by
  simp [matrixRpow]

/-- **Exponential recovers nonsingular matrix**: for any $A \in M_k(\mathbb{C})$ with
$\det A \ne 0$, $\exp(\mathrm{principalMatrixLog}\, A) = A$. -/
theorem exp_principalMatrixLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.det ≠ 0) :
    NormedSpace.exp (principalMatrixLog A) = A :=
  PaperLib.LieAlgebra.exp_principalMatrixLog_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit)

/-- `matrixRpow A 1 = A` for any nonsingular matrix $A \in M_k(\mathbb{C})$. -/
theorem matrixRpow_one {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.det ≠ 0) :
    matrixRpow A 1 = A := by
  rw [matrixRpow, Complex.ofReal_one, one_smul, exp_principalMatrixLog hA]

/-- Additive exponent law $A^{\alpha + \gamma} = A^\alpha A^\gamma$ for `matrixRpow`. -/
theorem matrixRpow_add {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (α γ : ℝ) :
    matrixRpow A (α + γ) = matrixRpow A α * matrixRpow A γ := by
  rw [matrixRpow, Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (principalMatrixLog A)).smul_left _).smul_right _)

/-! ### 2. Spectral Strip Localization -/

/-- **Principal strip eigenvalue localization**: for any nonsingular $A \in M_k(\mathbb{C})$
($\det A \ne 0$), every root $z$ of the characteristic polynomial of `principalMatrixLog A` lies in
$\{z \in \mathbb{C} \mid -\pi < \mathrm{Im}\, z \le \pi\}$. -/
theorem im_mem_Ioc_pi_of_isRoot_charpoly_principalMatrixLog {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.det ≠ 0) {z : ℂ}
    (hz : (principalMatrixLog A).charpoly.IsRoot z) :
    -Real.pi < z.im ∧ z.im ≤ Real.pi := by
  set L := principalMatrixLog A
  have hdet0 : (L - z • (1 : Matrix (Fin k) (Fin k) ℂ)).det = 0 :=
    (det_sub_smul_one_eq_zero_iff_isRoot_charpoly L z).mpr hz
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hLv : L *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq
  set f : Module.End ℂ (Fin k → ℂ) := Matrix.toLinAlgEquiv' A
  have hf_unit : IsUnit f :=
    Matrix.isUnit_toLin'_iff.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit)
  have hS_unit : IsUnit (PaperLib.LieAlgebra.jcSemisimple f) :=
    (PaperLib.LieAlgebra.isUnit_iff_isUnit_jcSemisimple f).mp hf_unit
  set S_end : Module.End ℂ (Fin k → ℂ) := PaperLib.LieAlgebra.jcSemisimple f
  set N_end : Module.End ℂ (Fin k → ℂ) := PaperLib.LieAlgebra.jcNilpotent f
  set L_S : Module.End ℂ (Fin k → ℂ) :=
    PaperLib.LieAlgebra.semisimpleFunctionalCalc S_end Complex.log
  set U_end : Module.End ℂ (Fin k → ℂ) := Ring.inverse S_end * N_end
  set L_N : Module.End ℂ (Fin k → ℂ) := IsNilpotent.log (1 + U_end)
  have hU_nil : IsNilpotent U_end := by
    obtain ⟨u, hu⟩ := hS_unit
    rw [show U_end = (u⁻¹ : (Module.End ℂ (Fin k → ℂ))ˣ).val * N_end by
      simp only [U_end, ← hu, Ring.inverse_unit]]
    have hSu : Commute (u : Module.End ℂ (Fin k → ℂ)) N_end := by
      rw [hu]
      exact (PaperLib.LieAlgebra.jcNilpotent_commute_jcSemisimple f).symm
    exact hSu.units_inv_left.isNilpotent_mul_left (PaperLib.LieAlgebra.jcNilpotent_isNilpotent f)
  have hU_comm_S : Commute S_end U_end := by
    obtain ⟨u, hu⟩ := hS_unit
    have h1 : Commute (u : Module.End ℂ (Fin k → ℂ)) (u⁻¹ : (Module.End ℂ (Fin k → ℂ))ˣ).val := by
      simp [Commute, SemiconjBy]
    have h2 : Commute (u : Module.End ℂ (Fin k → ℂ)) N_end := by
      rw [hu]
      exact (PaperLib.LieAlgebra.jcNilpotent_commute_jcSemisimple f).symm
    simpa only [U_end, ← hu, Ring.inverse_unit] using h1.mul_right h2
  have hLN_nil : IsNilpotent L_N :=
    IsNilpotent.isNilpotent_log (by simpa using hU_nil)
  have hS_comm_LN : Commute S_end L_N := by
    rw [show L_N = IsNilpotent.log (1 + U_end) from rfl, IsNilpotent.log_def]
    refine Commute.sum_right _ _ _ fun i _ ↦ ?_
    have hsub : (1 + U_end) - 1 = U_end := add_sub_cancel_left 1 U_end
    rw [hsub]
    exact (hU_comm_S.pow_right i).smul_right _
  have hLv_end : (L_S + L_N) v = z • v := by
    have hL_end : Matrix.toLinAlgEquiv' L = L_S + L_N := by
      rw [show L = PaperLib.LieAlgebra.principalMatrixLog A from rfl,
        PaperLib.LieAlgebra.principalMatrixLog_def, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
        PaperLib.LieAlgebra.principalEndLog_of_isUnit hf_unit]
    have h1 : (Matrix.toLinAlgEquiv' L : Module.End ℂ (Fin k → ℂ)) v = z • v := by
      simpa only [Matrix.toLinAlgEquiv'_apply] using hLv
    rwa [hL_end] at h1
  have hS_ss := PaperLib.LieAlgebra.jcSemisimple_isSemisimple f
  have hex_eig : ∃ μ : ℂ, S_end.HasEigenvalue μ ∧ z = Complex.log μ := by
    by_contra h_none
    push Not at h_none
    let ψ : ℂ → ℂ := fun μ ↦ (Complex.log μ - z)⁻¹
    let T : Module.End ℂ (Fin k → ℂ) := PaperLib.LieAlgebra.semisimpleFunctionalCalc S_end ψ
    have hTL : T * (L_S - z • (1 : Module.End ℂ (Fin k → ℂ))) = 1 := by
      have hle : (⨆ μ : ℂ, S_end.eigenspace μ) ≤
          LinearMap.eqLocus (T * (L_S - z • (1 : Module.End ℂ (Fin k → ℂ)))) 1 := by
        refine iSup_le fun μ w hw ↦ ?_
        rw [LinearMap.mem_eqLocus]
        by_cases hw0 : w = 0
        · simp [hw0]
        have hμ : S_end.HasEigenvalue μ :=
          Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨w, hw, hw0⟩)
        have hne : Complex.log μ - z ≠ 0 := sub_ne_zero.mpr (h_none μ hμ).symm
        have hLS_w : L_S w = Complex.log μ • w :=
          PaperLib.LieAlgebra.semisimpleFunctionalCalc_apply_of_mem_eigenspace S_end Complex.log hw
        have hdiff_w : (L_S - z • (1 : Module.End ℂ (Fin k → ℂ))) w =
            (Complex.log μ - z) • w := by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hLS_w,
            sub_smul]
        change T ((L_S - z • (1 : Module.End ℂ (Fin k → ℂ))) w) = w
        rw [hdiff_w, map_smul,
          PaperLib.LieAlgebra.semisimpleFunctionalCalc_apply_of_mem_eigenspace S_end ψ hw,
          smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [hS_ss.iSup_eigenspace_eq_top, top_le_iff] at hle
      exact LinearMap.ext fun w ↦
        LinearMap.mem_eqLocus.mp (by rw [hle]; exact Submodule.mem_top)
    have hcomm_TLN : Commute T L_N :=
      PaperLib.LieAlgebra.semisimpleFunctionalCalc_commute_of_commute ψ hS_comm_LN
    have hstep : v = (-(T * L_N)) v := by
      have hsub_v : (L_S - z • (1 : Module.End ℂ (Fin k → ℂ))) v = -L_N v := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
        have hadd : L_S v + L_N v = z • v := hLv_end
        exact eq_neg_of_add_eq_zero_left (by linear_combination hadd)
      have hv1 : (T * (L_S - z • (1 : Module.End ℂ (Fin k → ℂ)))) v = v := by rw [hTL]; rfl
      calc
        v = T ((L_S - z • (1 : Module.End ℂ (Fin k → ℂ))) v) := hv1.symm
        _ = T (-L_N v) := by rw [hsub_v]
        _ = (-(T * L_N)) v := by simp [map_neg]
    have hiter : ∀ m : ℕ, v = ((-(T * L_N)) ^ m) v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ← ih]
        exact hstep
    obtain ⟨m, hm⟩ := hLN_nil
    have hpow_nil : (-(T * L_N)) ^ m = 0 := by
      rw [neg_pow, hcomm_TLN.mul_pow m, hm, mul_zero, mul_zero]
    have hv0 : v = 0 := by
      simpa [hpow_nil] using hiter m
    exact hv_ne hv0
  obtain ⟨μ, _, hz_eq⟩ := hex_eig
  rw [hz_eq]
  exact ⟨Complex.neg_pi_lt_log_im μ, Complex.log_im_le_pi μ⟩

/-! ### 3. Agreement with Positive-Definite and $2 \times 2$ Special Cases -/

private lemma isRoot_charpoly_of_hasEigenvalue {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLinAlgEquiv' M : Module.End ℂ (Fin k → ℂ)) μ) :
    M.charpoly.IsRoot μ := by
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  have hMv : M *ᵥ v = μ • v := by
    have h := Module.End.mem_eigenspace_iff.mp hv_mem
    simpa only [Matrix.toLinAlgEquiv'_apply] using h
  have hsub : (M - μ • (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, sub_self]
  exact (det_sub_smul_one_eq_zero_iff_isRoot_charpoly M μ).mp
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hsub⟩)

/-- On positive-definite complex matrices, `principalMatrixLog A` agrees with `posDefLog hA`. -/
theorem principalMatrixLog_eq_posDefLog {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef) :
    principalMatrixLog A = posDefLog hA := by
  rw [principalMatrixLog]
  nth_rw 1 [← exp_posDefLog hA]
  exact PaperLib.LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im fun μ hμ ↦
    im_mem_Ioc_pi_of_isRoot_charpoly_posDefLog hA (isRoot_charpoly_of_hasEigenvalue hμ)

/-- On positive-definite complex matrices, `matrixRpow A α` agrees with `posDefRpow hA α`. -/
theorem matrixRpow_eq_posDefRpow {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.PosDef)
    (α : ℝ) :
    matrixRpow A α = posDefRpow hA α := by
  rw [matrixRpow, posDefRpow_def, principalMatrixLog_eq_posDefLog hA]

private lemma exp_map_ofReal {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (NormedSpace.exp M).map Complex.ofReal = NormedSpace.exp (M.map Complex.ofReal) := by
  open scoped Matrix.Norms.Operator in
  let f : Matrix (Fin k) (Fin k) ℝ →+* Matrix (Fin k) (Fin k) ℂ :=
    RingHom.mapMatrix Complex.ofRealHom
  let fL : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r X ↦ by ext i j; simp [f] }
  have hf_cont : Continuous f := fL.continuous_of_finiteDimensional
  exact NormedSpace.map_exp f hf_cont M

/-- For $2 \times 2$ real matrices of the form `skewSymmTwoMatrix a b c` with $b c < 0$,
`principalMatrixLog` of the complexification agrees with
`(skewSymmTwoLog a b c).map Complex.ofReal`. -/
theorem principalMatrixLog_eq_skewSymmTwoLog (a : ℝ) {b c : ℝ} (hbc : b * c < 0) :
    principalMatrixLog ((skewSymmTwoMatrix a b c).map Complex.ofReal) =
      (skewSymmTwoLog a b c).map Complex.ofReal := by
  rw [principalMatrixLog, ← exp_skewSymmTwoLog a hbc, exp_map_ofReal]
  exact PaperLib.LieAlgebra.principalMatrixLog_exp_of_eigenvalue_im fun μ hμ ↦
    im_mem_Ioc_pi_of_isRoot_charpoly_skewSymmTwoLog a hbc
      (isRoot_charpoly_of_hasEigenvalue hμ)

/-- For `skewSymmTwoMatrix a b c` with $b c < 0$, `matrixRpow` of its complexification agrees
with the complexified exponential of `α • skewSymmTwoLog a b c`. -/
theorem matrixRpow_skewSymmTwo_eq (a : ℝ) {b c : ℝ} (hbc : b * c < 0) (α : ℝ) :
    matrixRpow ((skewSymmTwoMatrix a b c).map Complex.ofReal) α =
      (NormedSpace.exp (α • skewSymmTwoLog a b c)).map Complex.ofReal := by
  rw [matrixRpow, principalMatrixLog_eq_skewSymmTwoLog a hbc, exp_map_ofReal]
  congr 1
  ext i j
  simp

end Papers.arxiv_2210_01976
