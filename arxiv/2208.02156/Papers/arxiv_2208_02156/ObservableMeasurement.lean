module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Defining and Measuring Non-Position Observables (`arXiv:2208.02156`, Section 4 Opening)

This module formalizes Section 4 (opening) of Ariel Caticha, *Entropic Dynamics and Quantum
"Measurement"* (`arXiv:2208.02156v1`), showing how non-position "observables" (or *inferables*)
and Born's general measurement rule emerge from unitary evolution followed by position detection:

1. **Discrete polar wave function and position Born rule (`Eqs. (9)–(11)`, )**:
   `discretePolarWavefn` ($\psi_k = p_k^{1/2} e^{i\phi_k/\hbar}$), `norm_sq_discretePolarWavefn`,
   `bornProb` ($p_k = |\langle x_k \mid \psi \rangle|^2$), `bornProb_eq_norm_sq` ($p_k = |c_k|^2$),
   and Parseval normalization `tsum_bornProb_eq_one`.
2. **Unitary measurement device and completeness (`Eqs. (12)–(13)`, ,
   )**: for a unitary operator `U_M : H ≃ₗᵢ[ℂ] H` and position basis
   `xBasis : HilbertBasis κ ℂ H`, the pre-measurement orthonormal basis `preMeasBasis U_M xBasis`
   ($|s_k\rangle = \hat{U}_M^{-1}|x_k\rangle$) satisfies $\hat{U}_M|s_k\rangle = |x_k\rangle$,
   orthonormality, and resolution of the identity (`completeness_preMeasBasis`).
3. **General Born rule from unitary dynamics + position detection (`Eqs. (14)–(16)`,
   )**: evolving $|\psi\rangle$ through $\hat{U}_M$ yields
   $\hat{U}_M|\psi\rangle = \sum_k c_k |x_k\rangle$ (`unitary_evol_hasSum`) and outcome
   probability $|\langle x_k \mid \hat{U}_M\psi \rangle|^2 = |\langle s_k \mid \psi \rangle|^2$
   (`bornProb_unitary_eq`).
4. **Inferable spectral operators (`Eq. (17)`, )**: bounded self-adjoint
   operators $\hat{M} = \sum_k \alpha_k |s_k\rangle\langle s_k|$ (`inferableOp`), eigenvector–
   eigenvalue equations (`inferableOp_apply_basis`), symmetry (`isSymmetric_inferableOp`),
   Born-weighted expectation series (`expectationValue_inferableOp_hasSum`), and sharp zero
   variance on eigenstates (`variance_inferableOp_basis_eq_zero`).

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 311–447):
- Equations (9)–(11) (, lines 322–334): `discretePolarWavefn`,
  `norm_sq_discretePolarWavefn`, `bornProb`, `bornProb_eq_norm_sq`, `tsum_bornProb_eq_one`.
- Equations (12)–(13) (, , lines 348–356):
  `preMeasBasis`, `unitary_preMeasBasis_eq`, `orthonormal_preMeasBasis`,
  `completeness_preMeasBasis`, `inner_eq_tsum_preMeasBasis`.
- Equations (14)–(16) (, lines 360–374): `unitary_evol_hasSum`,
  `inner_detector_unitary_eq`, `bornProb_unitary_eq`, `tsum_bornProb_unitary_eq_one`.
- Equation (17) (, lines 408–423): `inferableOp`, `inferableOp_apply_basis`,
  `inferableOp_hasSum`, `isSymmetric_inferableOp`, `expectationValue_inferableOp_hasSum`,
  `variance_inferableOp_basis_eq_zero`.

## Formalization notes

None in lines 311–447.
-/

@[expose] public section

open Complex Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2208_02156

section DiscretePolarAndBornPosition

/-- Discrete lattice polar wave function $\psi_k = p_k^{1/2} e^{i \phi_k / \hbar}$
(`Eq. (9)`, `main.tex:322–323`). -/
noncomputable def discretePolarWavefn {κ : Type*} (hbar : ℝ) (p φ : κ → ℝ) (k : κ) : ℂ :=
  (Real.sqrt (p k) : ℂ) * Complex.exp (Complex.I * ((φ k / hbar : ℝ) : ℂ))

/-- Definitional expansion of `discretePolarWavefn`. -/
lemma discretePolarWavefn_def {κ : Type*} (hbar : ℝ) (p φ : κ → ℝ) (k : κ) :
    discretePolarWavefn hbar p φ k =
      (Real.sqrt (p k) : ℂ) * Complex.exp (Complex.I * ((φ k / hbar : ℝ) : ℂ)) :=
  rfl

/-- Squared modulus of `discretePolarWavefn` recovers $p_k$ whenever $p_k \ge 0$ (`Eq. (9)`). -/
@[simp]
lemma norm_sq_discretePolarWavefn {κ : Type*} (hbar : ℝ) {p φ : κ → ℝ} (k : κ) (hp : 0 ≤ p k) :
    ‖discretePolarWavefn hbar p φ k‖ ^ 2 = p k := by
  rw [discretePolarWavefn_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt hp]

/-- Born position detection probability $p_k = |\langle x_k \mid \psi \rangle|^2$ with respect to
an orthonormal position basis `xBasis` (`Eq. (10)`, `main.tex:327–328`). -/
noncomputable def bornProb {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xBasis : HilbertBasis κ ℂ H) (ψ : H) (k : κ) : ℝ :=
  ‖⟪xBasis k, ψ⟫_ℂ‖ ^ 2

/-- Definitional expansion of `bornProb`. -/
lemma bornProb_def {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xBasis : HilbertBasis κ ℂ H) (ψ : H) (k : κ) :
    bornProb xBasis ψ k = ‖⟪xBasis k, ψ⟫_ℂ‖ ^ 2 :=
  rfl

/-- `bornProb` is always nonnegative. -/
lemma bornProb_nonneg {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xBasis : HilbertBasis κ ℂ H) (ψ : H) (k : κ) :
    0 ≤ bornProb xBasis ψ k :=
  sq_nonneg _

/-- Position Born rule for basis expansions (`Eq. (11)`, , `main.tex:332–333`):
if $|\psi\rangle = \sum_k c_k |x_k\rangle$ unconditionally in $H$, then $p_k = |c_k|^2$. -/
theorem bornProb_eq_norm_sq {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xBasis : HilbertBasis κ ℂ H) {ψ : H} {c : κ → ℂ}
    (hψ : HasSum (fun k ↦ c k • xBasis k) ψ) (k : κ) :
    bornProb xBasis ψ k = ‖c k‖ ^ 2 := by
  classical
  rw [bornProb_def]
  have hinner : HasSum (fun j ↦ ⟪xBasis k, c j • xBasis j⟫_ℂ) ⟪xBasis k, ψ⟫_ℂ :=
    hψ.mapL (innerSL ℂ (xBasis k))
  have hsingle : HasSum (fun j ↦ if j = k then c k else 0) (c k) :=
    hasSum_ite_eq k (c k)
  have hfun : (fun j ↦ ⟪xBasis k, c j • xBasis j⟫_ℂ) = (fun j ↦ if j = k then c k else 0) := by
    ext j
    rw [inner_smul_right, orthonormal_iff_ite.mp xBasis.orthonormal k j]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk, Ne.symm hjk]
  rw [hfun] at hinner
  rw [hinner.unique hsingle]

/-- Total Born probability normalization (`Eq. (11)`): for any normalized state
`QuantumInformation.IsNormalizedState ψ`, $\sum_k p_k = 1$. -/
theorem tsum_bornProb_eq_one {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xBasis : HilbertBasis κ ℂ H) {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑' k, bornProb xBasis ψ k = 1 := by
  have hparseval : HasSum (fun k ↦ ⟪ψ, xBasis k⟫_ℂ * ⟪xBasis k, ψ⟫_ℂ) ⟪ψ, ψ⟫_ℂ :=
    xBasis.hasSum_inner_mul_inner ψ ψ
  have hreal : (fun k ↦ ⟪ψ, xBasis k⟫_ℂ * ⟪xBasis k, ψ⟫_ℂ) =
      (fun k ↦ ((bornProb xBasis ψ k : ℝ) : ℂ)) := by
    ext k
    rw [bornProb_def, ← inner_conj_symm ψ (xBasis k), mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hreal] at hparseval
  rw [hψ.inner_self_eq_one] at hparseval
  have hsum_r : HasSum (fun k ↦ bornProb xBasis ψ k) 1 := by
    simpa [Complex.reCLM_apply] using hparseval.mapL Complex.reCLM
  exact hsum_r.tsum_eq

end DiscretePolarAndBornPosition

section UnitaryMeasurementAndInferables

variable {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pre-measurement orthonormal basis $\{|s_k\rangle\}$ defined by
$|s_k\rangle = \hat{U}_M^{-1}|x_k\rangle$ for a unitary measurement evolution
$\hat{U}_M : H \simeq_{\mathbb{C}} H$ and detector position basis `xBasis`
(`Eq. (12)`, `main.tex:344–349`). -/
noncomputable def preMeasBasis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) :
    HilbertBasis κ ℂ H :=
  HilbertBasis.ofRepr (U_M.trans xBasis.repr)

/-- Evaluation of `preMeasBasis U_M xBasis k = U_M.symm (xBasis k)`. -/
@[simp]
lemma preMeasBasis_apply (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (k : κ) :
    preMeasBasis U_M xBasis k = U_M.symm (xBasis k) :=
  rfl

/-- Unitary evolution equation (`Eq. (12)`, , `main.tex:348`):
$\hat{U}_M |s_k\rangle = |x_k\rangle$. -/
theorem unitary_preMeasBasis_eq (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (k : κ) :
    U_M (preMeasBasis U_M xBasis k) = xBasis k := by
  rw [preMeasBasis_apply, U_M.apply_symm_apply]

/-- Orthonormality of $\{|s_k\rangle\}$ (`Eq. (13)`, , `main.tex:353`). -/
theorem orthonormal_preMeasBasis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) :
    Orthonormal ℂ (preMeasBasis U_M xBasis) :=
  (preMeasBasis U_M xBasis).orthonormal

/-- Completeness / resolution of the identity (`Eq. (13)`, ,
`main.tex:354`): $|\psi\rangle = \sum_k \langle s_k \mid \psi \rangle |s_k\rangle$. -/
theorem completeness_preMeasBasis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (ψ : H) :
    HasSum (fun k ↦ ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ • preMeasBasis U_M xBasis k) ψ := by
  simpa only [(preMeasBasis U_M xBasis).repr_apply_apply] using
    (preMeasBasis U_M xBasis).hasSum_repr ψ

/-- Inner product completeness identity (`Eq. (13)`, `main.tex:354`):
$\langle \varphi \mid \psi \rangle =
\sum_k \langle \varphi \mid s_k \rangle \langle s_k \mid \psi \rangle$. -/
theorem inner_eq_tsum_preMeasBasis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (φ ψ : H) :
    ∑' k, ⟪φ, preMeasBasis U_M xBasis k⟫_ℂ * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  (preMeasBasis U_M xBasis).tsum_inner_mul_inner φ ψ

/-- Unitary device evolution of a generic initial state (`Eq. (15)`, `main.tex:367`):
$\hat{U}_M |\psi\rangle = \sum_k \langle s_k \mid \psi \rangle |x_k\rangle$. -/
theorem unitary_evol_hasSum (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (ψ : H) :
    HasSum (fun k ↦ ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ • xBasis k) (U_M ψ) := by
  have h := (completeness_preMeasBasis U_M xBasis ψ).mapL
    (U_M.toContinuousLinearEquiv : H →L[ℂ] H)
  change HasSum (fun k ↦ U_M (⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ • preMeasBasis U_M xBasis k))
    (U_M ψ) at h
  simpa only [map_smul, unitary_preMeasBasis_eq] using h

/-- Detector amplitude equals initial pre-measurement amplitude:
$\langle x_k \mid \hat{U}_M \psi \rangle = \langle s_k \mid \psi \rangle$. -/
@[simp]
lemma inner_detector_unitary_eq (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (ψ : H) (k : κ) :
    ⟪xBasis k, U_M ψ⟫_ℂ = ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ := by
  rw [preMeasBasis_apply, ← U_M.inner_map_map (U_M.symm (xBasis k)) ψ, U_M.apply_symm_apply]

/-- **General Born rule** (`Eq. (16)`, , `main.tex:373`):
the probability of detecting the particle at position $x_k$ after passing through measurement
device $\mathcal{M}$ is
$p_k = |\langle x_k \mid \hat{U}_M \psi \rangle|^2 = |\langle s_k \mid \psi \rangle|^2$. -/
theorem bornProb_unitary_eq (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (ψ : H) (k : κ) :
    bornProb xBasis (U_M ψ) k = ‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖ ^ 2 := by
  rw [bornProb_def, inner_detector_unitary_eq]

/-- Total probability conservation across a unitary measurement device (`Eq. (16)`):
$\sum_k |\langle s_k \mid \psi \rangle|^2 = 1$ for any normalized initial state $\psi$. -/
theorem tsum_bornProb_unitary_eq_one (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑' k, bornProb xBasis (U_M ψ) k = 1 :=
  tsum_bornProb_eq_one xBasis (hψ.map_linearIsometryEquiv U_M)

/-- Bounded self-adjoint spectral operator (*inferable*)
$\hat{M} = \sum_k \alpha_k |s_k\rangle\langle s_k|$ associated to a unitary measurement device
`U_M`, detector position basis `xBasis`, and bounded real eigenvalues `α`
(`Eq. (17)`, , `main.tex:408–410`). -/
noncomputable def inferableOp (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) : H →L[ℂ] H :=
  let memℓp_mul : ∀ {C : ℝ}, (∀ k, |α k| ≤ C) →
      ∀ f : lp (fun _ : κ ↦ ℂ) 2, Memℓp (fun k ↦ (α k : ℂ) * f k) 2 := fun {C} hC f ↦ by
    refine memℓp_gen ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((lp.memℓp f).summable (by norm_num)).mul_left (C ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real]
    calc (|α k| * ‖f k‖) ^ 2
        = |α k| ^ 2 * ‖f k‖ ^ 2 := by ring
      _ ≤ C ^ 2 * ‖f k‖ ^ 2 := by
        gcongr
        exact hC k
  let diagOp : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : κ ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          ⟨fun k ↦ (α k : ℂ) * f k, memℓp_mul (fun k ↦
            (Classical.choose_spec hα k).trans (le_max_left _ 0)) f⟩
        map_add' := fun f g ↦ by
          ext k
          exact mul_add (α k : ℂ) (f k) (g k)
        map_smul' := fun c f ↦ by
          ext k
          exact mul_left_comm (α k : ℂ) c (f k) }
      (max (Classical.choose hα) 0) fun f ↦ by
        set C : ℝ := max (Classical.choose hα) 0
        have hC_nonneg : 0 ≤ C := le_max_right _ 0
        have hC : ∀ k, |α k| ≤ C := fun k ↦ (Classical.choose_spec hα k).trans (le_max_left _ 0)
        have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        rw [← Real.rpow_le_rpow_iff (lp.norm_nonneg' _)
          (mul_nonneg hC_nonneg (lp.norm_nonneg' _)) hp2]
        have h1 := lp.hasSum_norm hp2
          (⟨fun k ↦ (α k : ℂ) * f k, memℓp_mul hC f⟩ : lp (fun _ : κ ↦ ℂ) 2)
        have h2 := (lp.hasSum_norm hp2 f).mul_left (C ^ 2)
        have h2' : HasSum (fun k ↦ C ^ 2 * ‖f k‖ ^ (2 : ENNReal).toReal)
            ((C * ‖f‖) ^ (2 : ENNReal).toReal) := by
          convert h2 using 1
          simp only [ENNReal.toReal_ofNat, Real.rpow_two]
          ring
        refine hasSum_le (fun k ↦ ?_) h1 h2'
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real]
        calc (|α k| * ‖f k‖) ^ 2
            = |α k| ^ 2 * ‖f k‖ ^ 2 := by ring
          _ ≤ C ^ 2 * ‖f k‖ ^ 2 := by
            gcongr
            exact hC k
  (preMeasBasis U_M xBasis).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (diagOp.comp
      (preMeasBasis U_M xBasis).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Spectral expansion of `inferableOp` (`Eq. (17)`, `main.tex:408`):
$\hat{M} |\psi\rangle = \sum_k \alpha_k \langle s_k \mid \psi \rangle |s_k\rangle$. -/
theorem inferableOp_hasSum (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) (ψ : H) :
    HasSum (fun k ↦ ((α k : ℂ) * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) • preMeasBasis U_M xBasis k)
      (inferableOp U_M xBasis α hα ψ) := by
  have h := (preMeasBasis U_M xBasis).hasSum_repr (inferableOp U_M xBasis α hα ψ)
  convert h using 2 with k
  congr 1
  rw [inferableOp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
  change (α k : ℂ) * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ =
    (α k : ℂ) * ((preMeasBasis U_M xBasis).repr ψ) k
  rw [(preMeasBasis U_M xBasis).repr_apply_apply]

/-- Eigenvector–eigenvalue relation (`Eq. (17)`, `main.tex:411–412`):
$\hat{M} |s_k\rangle = \alpha_k |s_k\rangle$. -/
theorem inferableOp_apply_basis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) (k : κ) :
    inferableOp U_M xBasis α hα (preMeasBasis U_M xBasis k) =
      (α k : ℂ) • preMeasBasis U_M xBasis k := by
  classical
  have h1 := inferableOp_hasSum U_M xBasis α hα (preMeasBasis U_M xBasis k)
  have h2 : HasSum (fun j ↦ if j = k then (α k : ℂ) • preMeasBasis U_M xBasis k else 0)
      ((α k : ℂ) • preMeasBasis U_M xBasis k) :=
    hasSum_ite_eq k ((α k : ℂ) • preMeasBasis U_M xBasis k)
  have heq : (fun j ↦ ((α j : ℂ) *
      ⟪preMeasBasis U_M xBasis j, preMeasBasis U_M xBasis k⟫_ℂ) • preMeasBasis U_M xBasis j) =
      (fun j ↦ if j = k then (α k : ℂ) • preMeasBasis U_M xBasis k else 0) := by
    ext j
    rw [orthonormal_iff_ite.mp (orthonormal_preMeasBasis U_M xBasis) j k]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]
  rw [heq] at h1
  exact h1.unique h2

/-- Self-adjointness (Hermiticity) of the inferable operator $\hat{M}$ (`Eq. (17)`). -/
theorem isSymmetric_inferableOp (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) :
    (inferableOp U_M xBasis α hα : H →ₗ[ℂ] H).IsSymmetric := by
  intro φ ψ
  have hR := (inferableOp_hasSum U_M xBasis α hα ψ).mapL (innerSL ℂ φ)
  have hsymm_R : HasSum (fun k ↦ (α k : ℂ) * (⟪φ, preMeasBasis U_M xBasis k⟫_ℂ *
      ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ)) ⟪φ, inferableOp U_M xBasis α hα ψ⟫_ℂ := by
    change HasSum (fun k ↦ ⟪φ, ((α k : ℂ) * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) •
        preMeasBasis U_M xBasis k⟫_ℂ) ⟪φ, inferableOp U_M xBasis α hα ψ⟫_ℂ at hR
    convert hR using 2 with k
    rw [inner_smul_right]
    ring
  have hsymm_L : HasSum (fun k ↦ (α k : ℂ) * (⟪φ, preMeasBasis U_M xBasis k⟫_ℂ *
      ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ)) ⟪inferableOp U_M xBasis α hα φ, ψ⟫_ℂ := by
    have h1 := ((inferableOp_hasSum U_M xBasis α hα φ).mapL (innerSL ℂ ψ)).mapL
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    change HasSum (fun k ↦ starRingEnd ℂ ⟪ψ, ((α k : ℂ) * ⟪preMeasBasis U_M xBasis k, φ⟫_ℂ) •
        preMeasBasis U_M xBasis k⟫_ℂ)
      (starRingEnd ℂ ⟪ψ, inferableOp U_M xBasis α hα φ⟫_ℂ) at h1
    rw [inner_conj_symm] at h1
    convert h1 using 2 with k
    simp only [inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  exact hsymm_L.unique hsymm_R

/-- Born-weighted expectation value series (`Eqs. (16)–(17)`):
$\langle \hat{M} \rangle_\psi = \sum_k \alpha_k p_k$ where
$p_k = |\langle x_k \mid \hat{U}_M\psi \rangle|^2$. -/
theorem expectationValue_inferableOp_hasSum (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) (ψ : H) :
    HasSum (fun k ↦ α k * bornProb xBasis (U_M ψ) k)
      (QuantumInformation.expectationValue (inferableOp U_M xBasis α hα : H →ₗ[ℂ] H) ψ) := by
  have hR := (inferableOp_hasSum U_M xBasis α hα ψ).mapL (innerSL ℂ ψ)
  have hre : HasSum (fun k ↦ (Complex.reCLM ⟪ψ, ((α k : ℂ) *
      ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) • preMeasBasis U_M xBasis k⟫_ℂ))
      (QuantumInformation.expectationValue (inferableOp U_M xBasis α hα : H →ₗ[ℂ] H) ψ) := by
    rw [QuantumInformation.expectationValue_apply]
    exact hR.mapL Complex.reCLM
  convert hre using 2 with k
  simp only [Complex.reCLM_apply, inner_smul_right]
  have hprod : ((α k : ℂ) * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) *
      ⟪ψ, preMeasBasis U_M xBasis k⟫_ℂ =
      (((α k * bornProb xBasis (U_M ψ) k : ℝ) : ℂ)) := by
    rw [bornProb_unitary_eq, ← inner_conj_symm ψ (preMeasBasis U_M xBasis k)]
    have hmul : ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ *
        starRingEnd ℂ ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ =
        (((‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc ((α k : ℂ) * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) *
          starRingEnd ℂ ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ
        = (α k : ℂ) * (⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ *
            starRingEnd ℂ ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) := by ring
      _ = (α k : ℂ) * (((‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by rw [hmul]
      _ = (((α k * ‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hprod, Complex.ofReal_re]

/-- Eigenstate expectation value: $\langle \hat{M} \rangle_{s_k} = \alpha_k$
(`main.tex:411–419`). -/
theorem expectationValue_inferableOp_basis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) (k : κ) :
    QuantumInformation.expectationValue (inferableOp U_M xBasis α hα : H →ₗ[ℂ] H)
      (preMeasBasis U_M xBasis k) = α k := by
  classical
  rw [QuantumInformation.expectationValue_apply, ContinuousLinearMap.coe_coe,
    inferableOp_apply_basis, inner_smul_right]
  have h1 : ⟪preMeasBasis U_M xBasis k, preMeasBasis U_M xBasis k⟫_ℂ = 1 := by
    simpa using orthonormal_iff_ite.mp (orthonormal_preMeasBasis U_M xBasis) k k
  rw [h1, mul_one, Complex.ofReal_re]

/-- Zero variance in any pre-measurement eigenstate $|s_k\rangle$ (`main.tex:411–419`):
$\mathrm{Var}_{s_k}(\hat{M}) = 0$. -/
theorem variance_inferableOp_basis_eq_zero (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) (k : κ) :
    QuantumInformation.variance (inferableOp U_M xBasis α hα : H →ₗ[ℂ] H)
      (preMeasBasis U_M xBasis k) = 0 := by
  rw [QuantumInformation.variance_apply, QuantumInformation.deviationOp_apply,
    ContinuousLinearMap.coe_coe, inferableOp_apply_basis,
    expectationValue_inferableOp_basis, sub_self, norm_zero, sq, mul_zero]

end UnitaryMeasurementAndInferables

end Papers.arxiv_2208_02156
