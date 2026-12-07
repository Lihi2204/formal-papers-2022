module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Defining and Measuring Non-Position Observables (`arXiv:2208.02156`, Section 4 Opening)

This module formalizes Section 4 (opening) of Ariel Caticha, *Entropic Dynamics and Quantum
"Measurement"* (`arXiv:2208.02156v1`), showing how non-position "observables" (or *inferables*)
and Born's general measurement rule emerge from unitary evolution followed by position detection:

1. **Discrete polar wave function and position Born rule (`Eqs. (9)–(11)`)**:
   `discretePolarWavefn` ($\psi_k = p_k^{1/2} e^{i\phi_k/\hbar}$), `norm_sq_discretePolarWavefn`,
   `bornProb` ($p_k = |\langle x_k \mid \psi \rangle|^2$), `bornProb_eq_norm_sq` ($p_k = |c_k|^2$),
   and Parseval normalization `tsum_bornProb_eq_one`.
2. **Unitary measurement device and completeness (`Eqs. (12)–(13)`)**:
   for a unitary operator `U_M : H ≃ₗᵢ[ℂ] H` and position basis
   `xBasis : HilbertBasis κ ℂ H`, the pre-measurement orthonormal basis `preMeasBasis U_M xBasis`
   ($|s_k\rangle = \hat{U}_M^{-1}|x_k\rangle$) satisfies $\hat{U}_M|s_k\rangle = |x_k\rangle$,
   orthonormality, and resolution of the identity (`completeness_preMeasBasis`).
3. **General Born rule from unitary dynamics + position detection (`Eqs. (14)–(16)`)**:
   evolving $|\psi\rangle$ through $\hat{U}_M$ yields
   $\hat{U}_M|\psi\rangle = \sum_k c_k |x_k\rangle$ (`unitary_evol_hasSum`) and outcome
   probability $|\langle x_k \mid \hat{U}_M\psi \rangle|^2 = |\langle s_k \mid \psi \rangle|^2$
   (`bornProb_unitary_eq`).
4. **Inferable spectral operators (`Eq. (17)`)**: densely defined unbounded operators
   $\hat{M} = \sum_k \alpha_k |s_k\rangle\langle s_k|$ (`inferableOp : H →ₗ.[ℂ] H`) for arbitrary
   scalars $\alpha : \kappa \to \mathbb{C}$ on the maximal domain
   $\{\psi \in H \mid \sum_k |\alpha_k \langle s_k \mid \psi \rangle|^2 < \infty\}$,
   eigenvector–eigenvalue equations (`inferableOp_apply_basis`), formal self-adjointness and
   self-adjointness for real eigenvalues (`isFormalAdjoint_inferableOp`,
   `adjoint_inferableOp_eq_self`), Born-weighted expectation series
   (`expectationValue_inferableOp_hasSum`), sharp zero variance on eigenstates
   (`variance_inferableOp_basis_eq_zero`), and the bounded-spectrum specialization
   (`inferableOpCLM`).

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 311–447):
- Equations (9)–(11) (lines 322–334): `discretePolarWavefn`,
  `norm_sq_discretePolarWavefn`, `bornProb`, `bornProb_eq_norm_sq`, `tsum_bornProb_eq_one`.
- Equations (12)–(13) (lines 348–356):
  `preMeasBasis`, `unitary_preMeasBasis_eq`, `orthonormal_preMeasBasis`,
  `completeness_preMeasBasis`, `inner_eq_tsum_preMeasBasis`.
- Equations (14)–(16) (lines 360–374): `unitary_evol_hasSum`,
  `inner_detector_unitary_eq`, `bornProb_unitary_eq`, `tsum_bornProb_unitary_eq_one`.
- Equation (17) (lines 408–423): `inferableDomain`, `inferableOp`, `dense_inferableOp_domain`,
  `inferableOp_hasSum`, `inferableOp_apply_basis`, `isFormalAdjoint_inferableOp`,
  `adjoint_inferableOp_eq_self`, `complexExpectation_inferableOp_hasSum`,
  `expectationValue_inferableOp_hasSum`, `variance_inferableOp_basis_eq_zero`,
  `inferableOpCLM`, `isSymmetric_inferableOp`, `expectationValue_inferableOpCLM_hasSum`.

## Formalization notes

None in lines 311–447.
-/

public section

open Complex Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2208_02156

section DiscretePolarAndBornPosition

/-- Discrete lattice polar wave function $\psi_k = p_k^{1/2} e^{i \phi_k / \hbar}$
(`Eq. (9)`, `main.tex:322–323`). -/
@[expose]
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
@[expose]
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

/-- Position Born rule for basis expansions (`Eq. (11)`, `main.tex:332–333`):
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
@[expose]
noncomputable def preMeasBasis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) :
    HilbertBasis κ ℂ H :=
  HilbertBasis.ofRepr (U_M.trans xBasis.repr)

/-- Evaluation of `preMeasBasis U_M xBasis k = U_M.symm (xBasis k)`. -/
@[simp]
lemma preMeasBasis_apply (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (k : κ) :
    preMeasBasis U_M xBasis k = U_M.symm (xBasis k) :=
  rfl

/-- Unitary evolution equation (`Eq. (12)`, `main.tex:348`):
$\hat{U}_M |s_k\rangle = |x_k\rangle$. -/
theorem unitary_preMeasBasis_eq (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) (k : κ) :
    U_M (preMeasBasis U_M xBasis k) = xBasis k := by
  rw [preMeasBasis_apply, U_M.apply_symm_apply]

/-- Orthonormality of $\{|s_k\rangle\}$ (`Eq. (13)`, `main.tex:353`). -/
theorem orthonormal_preMeasBasis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H) :
    Orthonormal ℂ (preMeasBasis U_M xBasis) :=
  (preMeasBasis U_M xBasis).orthonormal

/-- Completeness / resolution of the identity (`Eq. (13)`,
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

/-- **General Born rule** (`Eq. (16)`, `main.tex:373`):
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

/-- Maximal spectral domain
$\mathcal{D}(\hat{M}) = \{\psi \in H \mid \sum_k |\alpha_k \langle s_k \mid \psi \rangle|^2 <
\infty\}$ of the inferable operator $\hat{M} = \sum_k \alpha_k |s_k\rangle\langle s_k|$ for
arbitrary scalars `α : κ → ℂ` (`Eq. (17)`, `main.tex:408–411`). -/
@[expose]
noncomputable def inferableDomain (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) : Submodule ℂ H where
  carrier := {ψ : H | Memℓp (fun k ↦ α k * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) 2}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, inner_zero_right, mul_zero]
    exact lp.memℓp (0 : lp (fun _ : κ ↦ ℂ) 2)
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, inner_add_right, mul_add]
    exact Memℓp.add h₁ h₂
  smul_mem' c {ψ} h := by
    simp only [Set.mem_ofPred_eq, inner_smul_right]
    have hsmul : (fun k ↦ α k * (c * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ)) =
        c • (fun k ↦ α k * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul]
    exact Memℓp.const_smul h c

/-- Membership characterization for `inferableDomain` (`Eq. (17)`). -/
lemma mem_inferableDomain_iff (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (ψ : H) :
    ψ ∈ inferableDomain U_M xBasis α ↔
      Memℓp (fun k ↦ α k * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) 2 :=
  Iff.rfl

/-- Unbounded spectral operator (*inferable*)
$\hat{M} = \sum_k \alpha_k |s_k\rangle\langle s_k|$ associated to a unitary measurement device
`U_M`, detector position basis `xBasis`, and arbitrary scalar eigenvalues `α : κ → ℂ`
(`Eq. (17)`, `main.tex:408–411`), defined as a `LinearPMap` `H →ₗ.[ℂ] H` on
`inferableDomain U_M xBasis α`. -/
@[expose]
noncomputable def inferableOp (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) : H →ₗ.[ℂ] H where
  domain := inferableDomain U_M xBasis α
  toFun :=
    { toFun := fun ψ ↦
        (preMeasBasis U_M xBasis).repr.symm
          ⟨fun k ↦ α k * ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ,
            (mem_inferableDomain_iff U_M xBasis α ψ).mp ψ.2⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← map_add]
        congr 1
        ext k
        change α k * ⟪preMeasBasis U_M xBasis k, (ψ₁ : H) + (ψ₂ : H)⟫_ℂ =
          α k * ⟪preMeasBasis U_M xBasis k, (ψ₁ : H)⟫_ℂ +
          α k * ⟪preMeasBasis U_M xBasis k, (ψ₂ : H)⟫_ℂ
        rw [inner_add_right, mul_add]
      map_smul' := fun c ψ ↦ by
        rw [← map_smul]
        congr 1
        ext k
        change α k * ⟪preMeasBasis U_M xBasis k, c • (ψ : H)⟫_ℂ =
          c * (α k * ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ)
        rw [inner_smul_right]
        ring }

/-- Membership characterization for `(inferableOp U_M xBasis α).domain`. -/
lemma mem_inferableOp_domain_iff (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (ψ : H) :
    ψ ∈ (inferableOp U_M xBasis α).domain ↔
      Memℓp (fun k ↦ α k * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ) 2 :=
  Iff.rfl

/-- Every pre-measurement eigenstate $|s_k\rangle$ lies in the domain of `inferableOp`
(`Eq. (17)`, `main.tex:408–412`). -/
lemma mem_inferableOp_domain_basis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (k : κ) :
    preMeasBasis U_M xBasis k ∈ (inferableOp U_M xBasis α).domain := by
  classical
  rw [mem_inferableOp_domain_iff]
  refine memℓp_gen ?_
  have heq : (fun j ↦ ‖α j * ⟪preMeasBasis U_M xBasis j, preMeasBasis U_M xBasis k⟫_ℂ‖ ^
      (2 : ENNReal).toReal) =
      fun j ↦ if j = k then ‖α k‖ ^ 2 else 0 := by
    ext j
    rw [orthonormal_iff_ite.mp (orthonormal_preMeasBasis U_M xBasis) j k]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]
  rw [heq]
  exact summable_of_ne_finset_zero (s := {k}) (fun j hj ↦ by
    simp only [Finset.mem_singleton] at hj
    simp [hj])

/-- The span of `{|s_k⟩}` is contained in `(inferableOp U_M xBasis α).domain`, so `inferableOp`
is densely defined on `H` (`Eq. (17)`). -/
theorem dense_inferableOp_domain (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) :
    Dense ((inferableOp U_M xBasis α).domain : Set H) := by
  rw [Metric.dense_iff]
  intro ψ ε hε
  have hev : ∀ᶠ s : Finset κ in Filter.atTop,
      (∑ k ∈ s, ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ • preMeasBasis U_M xBasis k) ∈
        Metric.ball ψ ε :=
    (completeness_preMeasBasis U_M xBasis ψ).eventually (Metric.ball_mem_nhds ψ hε)
  rcases hev.exists with ⟨s, hs⟩
  refine ⟨∑ k ∈ s, ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ • preMeasBasis U_M xBasis k, ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_comm] using hs
  · exact (inferableOp U_M xBasis α).domain.sum_mem fun k _ ↦
      (inferableOp U_M xBasis α).domain.smul_mem _ (mem_inferableOp_domain_basis U_M xBasis α k)

/-- Spectral expansion of `inferableOp` (`Eq. (17)`, `main.tex:408`):
for every $\psi \in \mathcal{D}(\hat{M})$,
$\hat{M} |\psi\rangle = \sum_k \alpha_k \langle s_k \mid \psi \rangle |s_k\rangle$. -/
theorem inferableOp_hasSum (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (ψ : (inferableOp U_M xBasis α).domain) :
    HasSum (fun k ↦ (α k * ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ) •
        preMeasBasis U_M xBasis k)
      (inferableOp U_M xBasis α ψ) := by
  have h := (preMeasBasis U_M xBasis).hasSum_repr (inferableOp U_M xBasis α ψ)
  convert h using 2 with k
  congr 1
  have hval : inferableOp U_M xBasis α ψ =
      (preMeasBasis U_M xBasis).repr.symm
        ⟨fun j ↦ α j * ⟪preMeasBasis U_M xBasis j, (ψ : H)⟫_ℂ,
          (mem_inferableOp_domain_iff U_M xBasis α ψ).mp ψ.2⟩ := rfl
  rw [hval, LinearIsometryEquiv.apply_symm_apply]

/-- Eigenvector–eigenvalue relation (`Eq. (17)`, `main.tex:411–412`):
$\hat{M} |s_k\rangle = \alpha_k |s_k\rangle$ for arbitrary eigenvalues `α : κ → ℂ`. -/
theorem inferableOp_apply_basis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (k : κ) :
    inferableOp U_M xBasis α
        ⟨preMeasBasis U_M xBasis k, mem_inferableOp_domain_basis U_M xBasis α k⟩ =
      α k • preMeasBasis U_M xBasis k := by
  classical
  have h1 := inferableOp_hasSum U_M xBasis α
    ⟨preMeasBasis U_M xBasis k, mem_inferableOp_domain_basis U_M xBasis α k⟩
  have h2 : HasSum (fun j ↦ if j = k then α k • preMeasBasis U_M xBasis k else 0)
      (α k • preMeasBasis U_M xBasis k) :=
    hasSum_ite_eq k (α k • preMeasBasis U_M xBasis k)
  have heq : (fun j ↦ (α j *
      ⟪preMeasBasis U_M xBasis j, preMeasBasis U_M xBasis k⟫_ℂ) • preMeasBasis U_M xBasis j) =
      (fun j ↦ if j = k then α k • preMeasBasis U_M xBasis k else 0) := by
    ext j
    rw [orthonormal_iff_ite.mp (orthonormal_preMeasBasis U_M xBasis) j k]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]
  rw [heq] at h1
  exact h1.unique h2

/-- Formal self-adjointness (symmetry) of the unbounded inferable operator $\hat{M}$
for arbitrary real eigenvalues `α : κ → ℝ` (`Eq. (17)`). -/
theorem isFormalAdjoint_inferableOp (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) :
    (inferableOp U_M xBasis (fun k ↦ (α k : ℂ))).IsFormalAdjoint
      (inferableOp U_M xBasis (fun k ↦ (α k : ℂ))) := by
  intro φ ψ
  have hR := (inferableOp_hasSum U_M xBasis (fun k ↦ (α k : ℂ)) ψ).mapL (innerSL ℂ (φ : H))
  have hsymm_R : HasSum (fun k ↦ (α k : ℂ) * (⟪(φ : H), preMeasBasis U_M xBasis k⟫_ℂ *
      ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ))
      ⟪(φ : H), inferableOp U_M xBasis (fun k ↦ (α k : ℂ)) ψ⟫_ℂ := by
    change HasSum (fun k ↦ ⟪(φ : H), ((α k : ℂ) * ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ) •
        preMeasBasis U_M xBasis k⟫_ℂ)
      ⟪(φ : H), inferableOp U_M xBasis (fun k ↦ (α k : ℂ)) ψ⟫_ℂ at hR
    convert hR using 2 with k
    rw [inner_smul_right]
    ring
  have hsymm_L : HasSum (fun k ↦ (α k : ℂ) * (⟪(φ : H), preMeasBasis U_M xBasis k⟫_ℂ *
      ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ))
      ⟪inferableOp U_M xBasis (fun k ↦ (α k : ℂ)) φ, (ψ : H)⟫_ℂ := by
    have h1 := ((inferableOp_hasSum U_M xBasis (fun k ↦ (α k : ℂ)) φ).mapL
      (innerSL ℂ (ψ : H))).mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    change HasSum (fun k ↦ starRingEnd ℂ ⟪(ψ : H), ((α k : ℂ) *
        ⟪preMeasBasis U_M xBasis k, (φ : H)⟫_ℂ) • preMeasBasis U_M xBasis k⟫_ℂ)
      (starRingEnd ℂ ⟪(ψ : H), inferableOp U_M xBasis (fun k ↦ (α k : ℂ)) φ⟫_ℂ) at h1
    rw [inner_conj_symm] at h1
    convert h1 using 2 with k
    simp only [inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring
  exact hsymm_L.unique hsymm_R

/-- Self-adjointness (`M† = M`) of the unbounded inferable operator $\hat{M}$ on a complete
Hilbert space $H$ for arbitrary real eigenvalues `α : κ → ℝ` (`Eq. (17)`). -/
theorem adjoint_inferableOp_eq_self [CompleteSpace H] (U_M : H ≃ₗᵢ[ℂ] H)
    (xBasis : HilbertBasis κ ℂ H) (α : κ → ℝ) :
    (inferableOp U_M xBasis (fun k ↦ (α k : ℂ))).adjoint =
      inferableOp U_M xBasis (fun k ↦ (α k : ℂ)) := by
  set M := inferableOp U_M xBasis (fun k ↦ (α k : ℂ))
  have hdense : Dense (M.domain : Set H) := dense_inferableOp_domain U_M xBasis _
  have hle : M ≤ M.adjoint :=
    (isFormalAdjoint_inferableOp U_M xBasis α).le_adjoint hdense
  refine le_antisymm ?_ hle
  have hdom : M.adjoint.domain ≤ M.domain := by
    intro y hy
    rw [mem_inferableOp_domain_iff]
    let w : H := M.adjoint ⟨y, hy⟩
    have hcoord : ∀ k, (α k : ℂ) * ⟪preMeasBasis U_M xBasis k, y⟫_ℂ =
        ⟪preMeasBasis U_M xBasis k, w⟫_ℂ := by
      intro k
      let sk : M.domain :=
        ⟨preMeasBasis U_M xBasis k, mem_inferableOp_domain_basis U_M xBasis _ k⟩
      have hadj : ⟪w, (sk : H)⟫_ℂ = ⟪y, M sk⟫_ℂ :=
        LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩ sk
      have hMsk : M sk = (α k : ℂ) • (sk : H) :=
        inferableOp_apply_basis U_M xBasis (fun j ↦ (α j : ℂ)) k
      rw [hMsk, inner_smul_right] at hadj
      have hadj' := congrArg (starRingEnd ℂ) hadj
      simp only [inner_conj_symm, map_mul, Complex.conj_ofReal] at hadj'
      exact hadj'.symm
    simp_rw [hcoord]
    convert lp.memℓp ((preMeasBasis U_M xBasis).repr w) using 1
    ext k
    exact ((preMeasBasis U_M xBasis).repr_apply_apply w k).symm
  refine ⟨hdom, fun y₁ y₂ hy ↦ ?_⟩
  have hformal : M.adjoint.IsFormalAdjoint M := LinearPMap.adjoint_isFormalAdjoint hdense
  have hself : M.IsFormalAdjoint M := isFormalAdjoint_inferableOp U_M xBasis α
  refine hdense.eq_of_inner_left ℂ fun x hx ↦ ?_
  calc ⟪M.adjoint y₁, x⟫_ℂ
      = ⟪(y₁ : H), M ⟨x, hx⟩⟫_ℂ := hformal y₁ ⟨x, hx⟩
    _ = ⟪(y₂ : H), M ⟨x, hx⟩⟫_ℂ := by rw [hy]
    _ = ⟪M y₂, x⟫_ℂ := (hself y₂ ⟨x, hx⟩).symm

/-- Born-weighted complex expectation value series (`Eqs. (16)–(17)`):
for arbitrary eigenvalues `α : κ → ℂ` and every $\psi \in \mathcal{D}(\hat{M})$,
$\langle \psi \mid \hat{M} \psi \rangle = \sum_k \alpha_k p_k$ where
$p_k = |\langle x_k \mid \hat{U}_M\psi \rangle|^2$. -/
theorem complexExpectation_inferableOp_hasSum (U_M : H ≃ₗᵢ[ℂ] H)
    (xBasis : HilbertBasis κ ℂ H) (α : κ → ℂ) (ψ : (inferableOp U_M xBasis α).domain) :
    HasSum (fun k ↦ α k * (bornProb xBasis (U_M (ψ : H)) k : ℂ))
      ⟪(ψ : H), inferableOp U_M xBasis α ψ⟫_ℂ := by
  have hR := (inferableOp_hasSum U_M xBasis α ψ).mapL (innerSL ℂ (ψ : H))
  change HasSum (fun k ↦ ⟪(ψ : H), (α k * ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ) •
      preMeasBasis U_M xBasis k⟫_ℂ)
    ⟪(ψ : H), inferableOp U_M xBasis α ψ⟫_ℂ at hR
  convert hR using 2 with k
  rw [inner_smul_right, bornProb_unitary_eq, ← inner_conj_symm (ψ : H) (preMeasBasis U_M xBasis k)]
  have hmul : ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ *
      starRingEnd ℂ ⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ =
      (((‖⟪preMeasBasis U_M xBasis k, (ψ : H)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hmul]
  ring

/-- Born-weighted real expectation value series (`Eqs. (16)–(17)`) for real eigenvalues
`α : κ → ℝ` and every $\psi \in \mathcal{D}(\hat{M})$:
$\mathrm{Re}\langle \psi \mid \hat{M} \psi \rangle = \sum_k \alpha_k p_k$. -/
theorem expectationValue_inferableOp_hasSum (U_M : H ≃ₗᵢ[ℂ] H)
    (xBasis : HilbertBasis κ ℂ H) (α : κ → ℝ)
    (ψ : (inferableOp U_M xBasis (fun k ↦ (α k : ℂ))).domain) :
    HasSum (fun k ↦ α k * bornProb xBasis (U_M (ψ : H)) k)
      (⟪(ψ : H), inferableOp U_M xBasis (fun k ↦ (α k : ℂ)) ψ⟫_ℂ).re := by
  have hC := (complexExpectation_inferableOp_hasSum U_M xBasis (fun k ↦ (α k : ℂ)) ψ).mapL
    Complex.reCLM
  change HasSum (fun k ↦ Complex.reCLM ((α k : ℂ) * (bornProb xBasis (U_M (ψ : H)) k : ℂ)))
    (⟪(ψ : H), inferableOp U_M xBasis (fun k ↦ (α k : ℂ)) ψ⟫_ℂ).re at hC
  convert hC using 2 with k
  simp [Complex.reCLM_apply]

/-- Eigenstate expectation value: $\langle s_k \mid \hat{M} s_k \rangle = \alpha_k$
(`main.tex:411–419`). -/
theorem expectationValue_inferableOp_basis (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (k : κ) :
    ⟪preMeasBasis U_M xBasis k,
      inferableOp U_M xBasis α
        ⟨preMeasBasis U_M xBasis k, mem_inferableOp_domain_basis U_M xBasis α k⟩⟫_ℂ = α k := by
  classical
  rw [inferableOp_apply_basis, inner_smul_right]
  have h1 : ⟪preMeasBasis U_M xBasis k, preMeasBasis U_M xBasis k⟫_ℂ = 1 := by
    simpa using orthonormal_iff_ite.mp (orthonormal_preMeasBasis U_M xBasis) k k
  rw [h1, mul_one]

/-- Zero variance in any pre-measurement eigenstate $|s_k\rangle$ (`main.tex:411–419`):
$\|\hat{M}|s_k\rangle - \langle s_k \mid \hat{M} s_k \rangle |s_k\rangle\|^2 = 0$. -/
theorem variance_inferableOp_basis_eq_zero (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (k : κ) :
    ‖inferableOp U_M xBasis α
        ⟨preMeasBasis U_M xBasis k, mem_inferableOp_domain_basis U_M xBasis α k⟩ -
      ⟪preMeasBasis U_M xBasis k,
        inferableOp U_M xBasis α
          ⟨preMeasBasis U_M xBasis k, mem_inferableOp_domain_basis U_M xBasis α k⟩⟫_ℂ •
        preMeasBasis U_M xBasis k‖ ^ 2 = 0 := by
  rw [expectationValue_inferableOp_basis, inferableOp_apply_basis, sub_self, norm_zero, sq,
    mul_zero]

/-- Bounded-spectrum specialization: whenever `‖α k‖ ≤ C` uniformly (automatic when `κ` is
finite), `(inferableOp U_M xBasis α).domain = ⊤`. -/
theorem inferableOp_domain_eq_top_of_bdd (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (hα : ∃ C : ℝ, ∀ k, ‖α k‖ ≤ C) :
    (inferableOp U_M xBasis α).domain = ⊤ := by
  rw [eq_top_iff]
  intro ψ _
  rw [mem_inferableOp_domain_iff]
  rcases hα with ⟨C, hC⟩
  have hC' : ∀ k, ‖α k‖ ≤ max C 0 := fun k ↦ (hC k).trans (le_max_left _ 0)
  refine memℓp_gen ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((lp.memℓp ((preMeasBasis U_M xBasis).repr ψ)).summable (by norm_num)).mul_left
      ((max C 0) ^ 2))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul]
  calc (‖α k‖ * ‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖) ^ 2
      = ‖α k‖ ^ 2 * ‖((preMeasBasis U_M xBasis).repr ψ) k‖ ^ 2 := by
        rw [(preMeasBasis U_M xBasis).repr_apply_apply]; ring
    _ ≤ (max C 0) ^ 2 * ‖((preMeasBasis U_M xBasis).repr ψ) k‖ ^ 2 := by
        gcongr
        exact hC' k

/-- Bounded continuous linear map specialization `inferableOpCLM : H →L[ℂ] H` when `α` is
uniformly bounded (`hα : ∃ C : ℝ, ∀ k, ‖α k‖ ≤ C`), extending `inferableOp` to all of `H`. -/
@[expose]
noncomputable def inferableOpCLM (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (hα : ∃ C : ℝ, ∀ k, ‖α k‖ ≤ C) : H →L[ℂ] H :=
  let hmem : ∀ ψ : H, ψ ∈ (inferableOp U_M xBasis α).domain := fun ψ ↦ by
    rw [inferableOp_domain_eq_top_of_bdd U_M xBasis α hα]
    trivial
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ inferableOp U_M xBasis α ⟨ψ, hmem ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦
        (inferableOp U_M xBasis α).map_add ⟨ψ₁, hmem ψ₁⟩ ⟨ψ₂, hmem ψ₂⟩
      map_smul' := fun c ψ ↦
        (inferableOp U_M xBasis α).map_smul c ⟨ψ, hmem ψ⟩ }
    (max (Classical.choose hα) 0) fun ψ ↦ by
      set C : ℝ := max (Classical.choose hα) 0
      have hC_nonneg : 0 ≤ C := le_max_right _ 0
      have hC : ∀ k, ‖α k‖ ≤ C := fun k ↦ (Classical.choose_spec hα k).trans (le_max_left _ 0)
      have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      let f := (preMeasBasis U_M xBasis).repr ψ
      let g : lp (fun _ : κ ↦ ℂ) 2 :=
        ⟨fun k ↦ α k * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ,
          (mem_inferableOp_domain_iff U_M xBasis α ψ).mp (hmem ψ)⟩
      have hnorm : ‖inferableOp U_M xBasis α ⟨ψ, hmem ψ⟩‖ = ‖g‖ := by
        dsimp only [inferableOp]
        exact (preMeasBasis U_M xBasis).repr.symm.norm_map _
      have hfnorm : ‖f‖ = ‖ψ‖ := (preMeasBasis U_M xBasis).repr.norm_map ψ
      change ‖inferableOp U_M xBasis α ⟨ψ, hmem ψ⟩‖ ≤ C * ‖ψ‖
      rw [hnorm, ← hfnorm, ← Real.rpow_le_rpow_iff (lp.norm_nonneg' _)
        (mul_nonneg hC_nonneg (lp.norm_nonneg' _)) hp2]
      have h1 := lp.hasSum_norm hp2 g
      have h2 := (lp.hasSum_norm hp2 f).mul_left (C ^ 2)
      have h2' : HasSum (fun k ↦ C ^ 2 * ‖f k‖ ^ (2 : ENNReal).toReal)
          ((C * ‖f‖) ^ (2 : ENNReal).toReal) := by
        convert h2 using 1
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        ring
      refine hasSum_le (fun k ↦ ?_) h1 h2'
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, g, f]
      change ‖α k * ⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖ ^ 2 ≤
        C ^ 2 * ‖((preMeasBasis U_M xBasis).repr ψ) k‖ ^ 2
      rw [(preMeasBasis U_M xBasis).repr_apply_apply, norm_mul]
      calc (‖α k‖ * ‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖) ^ 2
          = ‖α k‖ ^ 2 * ‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖ ^ 2 := by ring
        _ ≤ C ^ 2 * ‖⟪preMeasBasis U_M xBasis k, ψ⟫_ℂ‖ ^ 2 := by
          gcongr
          exact hC k

/-- Agreement of `inferableOpCLM` with `inferableOp` on every vector in `H`. -/
lemma inferableOpCLM_apply (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℂ) (hα : ∃ C : ℝ, ∀ k, ‖α k‖ ≤ C) (ψ : H)
    (hψ : ψ ∈ (inferableOp U_M xBasis α).domain) :
    inferableOpCLM U_M xBasis α hα ψ = inferableOp U_M xBasis α ⟨ψ, hψ⟩ :=
  rfl

/-- Symmetry (self-adjointness) of the bounded inferable operator `inferableOpCLM`
for bounded real eigenvalues `α : κ → ℝ` (`Eq. (17)`). -/
theorem isSymmetric_inferableOp (U_M : H ≃ₗᵢ[ℂ] H) (xBasis : HilbertBasis κ ℂ H)
    (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) :
    (inferableOpCLM U_M xBasis (fun k ↦ (α k : ℂ))
      (by simpa [Complex.norm_real] using hα) : H →ₗ[ℂ] H).IsSymmetric := by
  intro φ ψ
  have hφ : φ ∈ (inferableOp U_M xBasis (fun k ↦ (α k : ℂ))).domain := by
    rw [inferableOp_domain_eq_top_of_bdd]
    · trivial
    · simpa [Complex.norm_real] using hα
  have hψ : ψ ∈ (inferableOp U_M xBasis (fun k ↦ (α k : ℂ))).domain := by
    rw [inferableOp_domain_eq_top_of_bdd]
    · trivial
    · simpa [Complex.norm_real] using hα
  simpa [ContinuousLinearMap.coe_coe, inferableOpCLM_apply _ _ _ _ _ hφ,
    inferableOpCLM_apply _ _ _ _ _ hψ] using
    isFormalAdjoint_inferableOp U_M xBasis α ⟨φ, hφ⟩ ⟨ψ, hψ⟩

/-- Real expectation value of `inferableOpCLM` for bounded real eigenvalues `α : κ → ℝ` agrees
with `QuantumInformation.expectationValue`. -/
theorem expectationValue_inferableOpCLM_hasSum (U_M : H ≃ₗᵢ[ℂ] H)
    (xBasis : HilbertBasis κ ℂ H) (α : κ → ℝ) (hα : ∃ C : ℝ, ∀ k, |α k| ≤ C) (ψ : H) :
    HasSum (fun k ↦ α k * bornProb xBasis (U_M ψ) k)
      (QuantumInformation.expectationValue
        (inferableOpCLM U_M xBasis (fun k ↦ (α k : ℂ))
          (by simpa [Complex.norm_real] using hα) : H →ₗ[ℂ] H) ψ) := by
  have hmem : ψ ∈ (inferableOp U_M xBasis (fun k ↦ (α k : ℂ))).domain := by
    rw [inferableOp_domain_eq_top_of_bdd]
    · trivial
    · simpa [Complex.norm_real] using hα
  rw [QuantumInformation.expectationValue_apply, ContinuousLinearMap.coe_coe,
    inferableOpCLM_apply _ _ _ _ _ hmem]
  exact expectationValue_inferableOp_hasSum U_M xBasis α ⟨ψ, hmem⟩

end UnitaryMeasurementAndInferables

end Papers.arxiv_2208_02156
