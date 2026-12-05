module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Ceroni, Alain Delgado, Soran
   Jahangiri, Juan Miguel Arrazola, "Tailgating quantum circuits for high-order energy
   derivatives", arXiv:2207.11274, https://arxiv.org/abs/2207.11274. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Tailgating Quantum Circuits (`arXiv:2207.11274`)

This module defines the mathematical objects of Ceroni, Delgado, Jahangiri, and Arrazola,
*Tailgating quantum circuits for high-order energy derivatives* (`arXiv:2207.11274`,
Section II, Section III, and Appendices A–B):

* `energyExpectation`: the real-valued expectation value `Re ⟪φ R, H R (φ R)⟫_ℂ` of a
  parameterized Hamiltonian `H(R)` in a parameterized state `|φ(R)⟩` (Eqs. 1–2).
* `coordPartialDeriv`: the `p`-th order coordinate partial derivative
  `∂^p f / (∂R_{j_1} ⋯ ∂R_{j_p})` on `EuclideanSpace ℝ (Fin N)`.
* `taylorHamiltonian`: the `n`-th order Taylor approximation `H_n(R)` of `H` centered at `R₀`
  (Section II.A, Eq. 10 / `eqn:taylor`).
* `IsEigenstateAt`, `IsSimpleEigenvalueAt`, `IsGroundStateAt`: normalized eigenstates,
  non-degenerate (simple) eigenvalues, and variational ground states of a Hermitian operator.
* `rankOneProj`: the gauge-invariant rank-one eigenprojector `|v⟩⟨v|`.
* `tailgatedCircuit`: the tailgated parameterized circuit `U_tailgated(θ, θ') = Q(θ) U(θ')`
  (Section III, Eq. 15).
-/

public section

namespace Papers.arxiv_2207_11274

open scoped ComplexInnerProductSpace InnerProductSpace ContDiff

private noncomputable def innerBilin {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : ℋ →L[ℝ] ℋ →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ inner ℂ u v
          map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
          map_smul' := fun r v ↦ by
            simp only [RingHom.id_apply, ← Complex.coe_smul, inner_smul_right, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        exact inner_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_eq_mul] }
    1 (fun u v ↦ by rw [one_mul]; exact norm_inner_le_norm u v)

private noncomputable def clmApplyBilin {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] : (ℋ →L[ℂ] ℋ) →L[ℝ] ℋ →L[ℝ] ℋ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun v ↦ A v
          map_add' := fun v₁ v₂ ↦ A.map_add v₁ v₂
          map_smul' := fun r v ↦ A.map_smul_of_tower r v }
      map_add' := fun A₁ A₂ ↦ by ext v; rfl
      map_smul' := fun r A ↦ by ext v; rfl }
    1 (fun A v ↦ by rw [one_mul]; exact A.le_opNorm v)

section ExpectationsAndEigenstates

variable {E ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- The real expectation value `Re ⟪φ R, H R (φ R)⟫_ℂ` of a parameterized Hamiltonian `H` in a
parameterized state `φ` at parameter point `R` (Eqs. 1–2, `main.tex:159,164`). When `H R` is
self-adjoint, `⟪φ R, H R (φ R)⟫_ℂ` is already real, so this coincides with the complex inner
product. -/
noncomputable def energyExpectation (H : E → ℋ →L[ℂ] ℋ) (φ : E → ℋ) (R : E) : ℝ :=
  RCLike.re (inner ℂ (φ R) (H R (φ R)))

/-- Real-part inner-product characterization of `energyExpectation`. -/
theorem energyExpectation_eq_re_inner (H : E → ℋ →L[ℂ] ℋ) (φ : E → ℋ) (R : E) :
    energyExpectation H φ R = RCLike.re (inner ℂ (φ R) (H R (φ R))) := by
  rfl

/-- When `H R` is self-adjoint, the complex expectation value `⟪φ R, H R (φ R)⟫_ℂ` equals the
real cast of `energyExpectation H φ R`. -/
theorem ofReal_energyExpectation [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {R : E}
    (hH : IsSelfAdjoint (H R)) :
    (energyExpectation H φ R : ℂ) = inner ℂ (φ R) (H R (φ R)) := by
  have hsymm : (H R : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hH.isSymmetric
  have hreal : IsSelfAdjoint (inner ℂ (φ R) (H R (φ R))) := by
    change (starRingEnd ℂ) (inner ℂ (φ R) (H R (φ R))) = inner ℂ (φ R) (H R (φ R))
    rw [inner_conj_symm]
    exact hsymm (φ R) (φ R)
  exact ((Complex.re_eq_ofReal_of_isSelfAdjoint hreal).mp rfl).symm

/-- The imaginary part of `⟪v, A v⟫_ℂ` vanishes for any self-adjoint operator `A`. -/
theorem im_inner_selfAdjoint_apply_self [CompleteSpace ℋ] {A : ℋ →L[ℂ] ℋ}
    (hA : IsSelfAdjoint A) (v : ℋ) :
    Complex.im (inner ℂ v (A v)) = 0 := by
  have hsymm : (A : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hA.isSymmetric
  have hreal : IsSelfAdjoint (inner ℂ v (A v)) := by
    change (starRingEnd ℂ) (inner ℂ v (A v)) = inner ℂ v (A v)
    rw [inner_conj_symm]
    exact hsymm v v
  exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr hreal

/-- Multiplying a state by a unit-modulus global phase leaves `energyExpectation` unchanged. -/
theorem energyExpectation_smul_phase (H : E → ℋ →L[ℂ] ℋ) (φ : E → ℋ) (c : E → ℂ) (R : E)
    (hc : ‖c R‖ = 1) :
    energyExpectation H (fun r ↦ c r • φ r) R = energyExpectation H φ R := by
  simp only [energyExpectation, map_smul, inner_smul_left, inner_smul_right]
  have hmul : c R * (starRingEnd ℂ) (c R) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [← mul_assoc, hmul, one_mul]

/-- The real expectation value `energyExpectation H φ` is `C^n` at `R₀` whenever `H` and `φ` are
`C^n` at `R₀`. -/
@[fun_prop]
theorem contDiffAt_energyExpectation [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {n : WithTop ℕ∞} {R₀ : E}
    (hH : ContDiffAt ℝ n H R₀) (hφ : ContDiffAt ℝ n φ R₀) :
    ContDiffAt ℝ n (energyExpectation H φ) R₀ := by
  have hHφ : ContDiffAt ℝ n (fun R ↦ H R (φ R)) R₀ :=
    (clmApplyBilin (ℋ := ℋ)).isBoundedBilinearMap.contDiff.contDiffAt.comp R₀ (hH.prodMk hφ)
  have hinner : ContDiffAt ℝ n (fun R ↦ inner ℂ (φ R) (H R (φ R))) R₀ :=
    (innerBilin (ℋ := ℋ)).isBoundedBilinearMap.contDiff.contDiffAt.comp R₀ (hφ.prodMk hHφ)
  exact Complex.reCLM.contDiff.contDiffAt.comp R₀ hinner

/-- A normalized eigenstate `v` of a linear operator `A` with real eigenvalue `lam`. -/
def IsEigenstateAt (A : ℋ →L[ℂ] ℋ) (v : ℋ) (lam : ℝ) : Prop :=
  ‖v‖ = 1 ∧ A v = (lam : ℂ) • v

/-- Characterization of `IsEigenstateAt`. -/
theorem isEigenstateAt_iff {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ} :
    IsEigenstateAt A v lam ↔ ‖v‖ = 1 ∧ A v = (lam : ℂ) • v := by
  rfl

/-- Normalization of an eigenstate. -/
theorem IsEigenstateAt.norm_eq_one {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ}
    (h : IsEigenstateAt A v lam) : ‖v‖ = 1 :=
  h.1

/-- Eigenvalue equation for an eigenstate. -/
theorem IsEigenstateAt.apply_eq {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ}
    (h : IsEigenstateAt A v lam) : A v = (lam : ℂ) • v :=
  h.2

/-- Inner product `⟪v, v⟫_ℂ = 1` for a normalized eigenstate. -/
theorem IsEigenstateAt.inner_self_eq_one {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ}
    (h : IsEigenstateAt A v lam) : inner ℂ v v = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h.1]
  norm_num

/-- Expectation value of `H` in an eigenstate equals its eigenvalue. -/
theorem IsEigenstateAt.energyExpectation_eq {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {R : E} {lam : ℝ}
    (h : IsEigenstateAt (H R) (φ R) lam) : energyExpectation H φ R = lam := by
  simp only [energyExpectation, h.2, inner_smul_right, h.inner_self_eq_one, mul_one,
    RCLike.re_to_complex, Complex.ofReal_re]

/-- Scaling an eigenstate by a unit-modulus global phase yields an eigenstate with the same
eigenvalue. -/
theorem IsEigenstateAt.smul_phase {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ} {c : ℂ}
    (h : IsEigenstateAt A v lam) (hc : ‖c‖ = 1) :
    IsEigenstateAt A (c • v) lam := by
  refine ⟨by rw [norm_smul, hc, h.1, mul_one], ?_⟩
  rw [map_smul, h.2, smul_comm]

/-- A normalized eigenstate `v` whose eigenvalue `lam` is simple (non-degenerate): the eigenspace
`ker (A - lam • I)` is spanned by `v`, i.e., every eigenvector orthogonal to `v` is zero. -/
def IsSimpleEigenvalueAt (A : ℋ →L[ℂ] ℋ) (v : ℋ) (lam : ℝ) : Prop :=
  IsEigenstateAt A v lam ∧ ∀ w : ℋ, A w = (lam : ℂ) • w → inner ℂ v w = 0 → w = 0

/-- Characterization of `IsSimpleEigenvalueAt`. -/
theorem isSimpleEigenvalueAt_iff {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ} :
    IsSimpleEigenvalueAt A v lam ↔
      IsEigenstateAt A v lam ∧ ∀ w : ℋ, A w = (lam : ℂ) • w → inner ℂ v w = 0 → w = 0 := by
  rfl

/-- Extract the underlying `IsEigenstateAt` from `IsSimpleEigenvalueAt`. -/
theorem IsSimpleEigenvalueAt.isEigenstateAt {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ}
    (h : IsSimpleEigenvalueAt A v lam) : IsEigenstateAt A v lam :=
  h.1

/-- An eigenvector with the same simple eigenvalue that is orthogonal to `v` must be `0`. -/
theorem IsSimpleEigenvalueAt.eq_zero_of_eigen_of_inner_zero {A : ℋ →L[ℂ] ℋ} {v w : ℋ} {lam : ℝ}
    (h : IsSimpleEigenvalueAt A v lam) (hw : A w = (lam : ℂ) • w) (horth : inner ℂ v w = 0) :
    w = 0 :=
  h.2 w hw horth

/-- A ground state `v` of `A` with ground-state energy `lam`: a normalized eigenstate minimizing
the Rayleigh quotient `Re ⟪u, A u⟫_ℂ` over all unit vectors `u`. -/
def IsGroundStateAt (A : ℋ →L[ℂ] ℋ) (v : ℋ) (lam : ℝ) : Prop :=
  IsEigenstateAt A v lam ∧ ∀ u : ℋ, ‖u‖ = 1 → lam ≤ RCLike.re (inner ℂ u (A u))

/-- Characterization of `IsGroundStateAt`. -/
theorem isGroundStateAt_iff {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ} :
    IsGroundStateAt A v lam ↔
      IsEigenstateAt A v lam ∧ ∀ u : ℋ, ‖u‖ = 1 → lam ≤ RCLike.re (inner ℂ u (A u)) := by
  rfl

/-- Extract `IsEigenstateAt` from `IsGroundStateAt`. -/
theorem IsGroundStateAt.isEigenstateAt {A : ℋ →L[ℂ] ℋ} {v : ℋ} {lam : ℝ}
    (h : IsGroundStateAt A v lam) : IsEigenstateAt A v lam :=
  h.1

/-- Variational principle: any unit vector has energy expectation at least the ground-state
energy. -/
theorem IsGroundStateAt.le_energyExpectation {H : E → ℋ →L[ℂ] ℋ} {φ : E → ℋ} {R : E} {v : ℋ}
    {lam : ℝ} (h : IsGroundStateAt (H R) v lam) (hφ : ‖φ R‖ = 1) :
    lam ≤ energyExpectation H φ R :=
  h.2 (φ R) hφ

/-- Two ground states of the same Hamiltonian have the same ground-state energy. -/
theorem IsGroundStateAt.energy_eq {A : ℋ →L[ℂ] ℋ} {v₁ v₂ : ℋ} {lam₁ lam₂ : ℝ}
    (h₁ : IsGroundStateAt A v₁ lam₁) (h₂ : IsGroundStateAt A v₂ lam₂) :
    lam₁ = lam₂ := by
  have h12 : lam₁ ≤ lam₂ := by
    have := h₁.2 v₂ h₂.1.1
    rw [h₂.1.2, inner_smul_right, h₂.1.inner_self_eq_one, mul_one,
      RCLike.re_to_complex, Complex.ofReal_re] at this
    exact this
  have h21 : lam₂ ≤ lam₁ := by
    have := h₂.2 v₁ h₁.1.1
    rw [h₁.1.2, inner_smul_right, h₁.1.inner_self_eq_one, mul_one,
      RCLike.re_to_complex, Complex.ofReal_re] at this
    exact this
  exact le_antisymm h12 h21

/-- **Quadratic Rayleigh-Ritz error identity**: if `H R` is self-adjoint and `ψ₀ R` is a normalized
eigenstate of `H R` with eigenvalue `E_val`, then for any normalized vector `ψ R`,
`energyExpectation H ψ R - E_val = Re ⟪ψ R - ψ₀ R, (H R - E_val • I)(ψ R - ψ₀ R)⟫_ℂ`. -/
theorem energyExpectation_sub_eigenvalue_eq_quadratic [CompleteSpace ℋ] {H : E → ℋ →L[ℂ] ℋ}
    {ψ₀ ψ : E → ℋ} {E_val : ℝ} {R : E} (hH : IsSelfAdjoint (H R))
    (heig : IsEigenstateAt (H R) (ψ₀ R) E_val) (hψ : ‖ψ R‖ = 1) :
    energyExpectation H ψ R - E_val =
      RCLike.re (inner ℂ (ψ R - ψ₀ R)
        (H R (ψ R - ψ₀ R) - (E_val : ℂ) • (ψ R - ψ₀ R))) := by
  set d := ψ R - ψ₀ R
  have hψ_eq : ψ R = ψ₀ R + d := by simp [d]
  have hnorm_sq : inner ℂ (ψ R) (ψ R) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hnorm0 : inner ℂ (ψ₀ R) (ψ₀ R) = 1 := heig.inner_self_eq_one
  have hcross : inner ℂ (ψ₀ R) d + inner ℂ d (ψ₀ R) = -inner ℂ d d := by
    have h1 : inner ℂ (ψ₀ R + d) (ψ₀ R + d) = 1 := by rw [← hψ_eq]; exact hnorm_sq
    rw [inner_add_left, inner_add_right, inner_add_right, hnorm0] at h1
    linear_combination h1
  have hsymm : (H R : ℋ →ₗ[ℂ] ℋ).IsSymmetric := hH.isSymmetric
  have hHd_l : inner ℂ d (H R (ψ₀ R)) = (E_val : ℂ) * inner ℂ d (ψ₀ R) := by
    rw [heig.2, inner_smul_right]
  have hHd_r : inner ℂ (ψ₀ R) (H R d) = (E_val : ℂ) * inner ℂ (ψ₀ R) d := by
    have hmove : inner ℂ (H R (ψ₀ R)) d = inner ℂ (ψ₀ R) (H R d) := hsymm (ψ₀ R) d
    rw [← hmove, heig.2, inner_smul_left]
    simp
  have hinner_exp : inner ℂ (ψ R) (H R (ψ R)) - (E_val : ℂ) =
      inner ℂ d (H R d - (E_val : ℂ) • d) := by
    have hexp : inner ℂ (ψ R) (H R (ψ R)) =
        (E_val : ℂ) + (E_val : ℂ) * inner ℂ (ψ₀ R) d +
        (E_val : ℂ) * inner ℂ d (ψ₀ R) + inner ℂ d (H R d) := by
      conv_lhs => rw [hψ_eq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        hHd_r, hHd_l, heig.2, inner_smul_right, hnorm0, mul_one]
      ring
    rw [hexp]
    conv_rhs => rw [inner_sub_right, inner_smul_right]
    linear_combination (E_val : ℂ) * hcross
  have hre := congrArg Complex.re hinner_exp
  simpa only [energyExpectation, RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re] using hre

/-- The gauge-invariant rank-one projector `|v⟩⟨v| : w ↦ ⟪v, w⟫_ℂ • v`. -/
noncomputable def rankOneProj (v : ℋ) : ℋ →L[ℂ] ℋ :=
  (innerSL ℂ v).smulRight v

/-- Evaluation of `rankOneProj v` on a vector `w`. -/
@[simp]
theorem rankOneProj_apply (v w : ℋ) : rankOneProj v w = inner ℂ v w • v := by
  rfl

/-- `rankOneProj` is invariant under unit-modulus global phases. -/
theorem rankOneProj_smul_phase (v : ℋ) {c : ℂ} (hc : ‖c‖ = 1) :
    rankOneProj (c • v) = rankOneProj v := by
  ext w
  simp only [rankOneProj_apply, inner_smul_left, smul_smul]
  have hmul : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [mul_comm ((starRingEnd ℂ) c * inner ℂ v w) c, ← mul_assoc, mul_comm c ((starRingEnd ℂ) c),
    hmul, one_mul]

/-- `rankOneProj ∘ φ` is `C^n` at `R₀` whenever `φ` is `C^n` at `R₀`. -/
@[fun_prop]
theorem contDiffAt_rankOneProj [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℋ} {n : WithTop ℕ∞} {R₀ : E}
    (hφ : ContDiffAt ℝ n φ R₀) :
    ContDiffAt ℝ n (fun R ↦ rankOneProj (φ R)) R₀ := by
  let B : ℋ →L[ℝ] ℋ →L[ℝ] (ℋ →L[ℂ] ℋ) :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ (innerSL ℂ u).smulRight v
            map_add' := fun v₁ v₂ ↦ by ext w; simp [smul_add]
            map_smul' := fun r v ↦ by
              ext w
              change ⟪u, w⟫_ℂ • (r • v) = r • (⟪u, w⟫_ℂ • v)
              rw [smul_comm] }
        map_add' := fun u₁ u₂ ↦ by
          ext v w
          simp [add_smul]
        map_smul' := fun r u ↦ by
          ext v w
          change ⟪r • u, w⟫_ℂ • v = r • (⟪u, w⟫_ℂ • v)
          rw [← Complex.coe_smul r u, inner_smul_left, Complex.conj_ofReal, mul_smul,
            Complex.coe_smul] }
      1 (fun u v ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, norm_smul]
        calc ‖inner ℂ u w‖ * ‖v‖ ≤ (‖u‖ * ‖w‖) * ‖v‖ := by
              gcongr; exact norm_inner_le_norm u w
          _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring)
  exact B.isBoundedBilinearMap.contDiff.contDiffAt.comp R₀ (hφ.prodMk hφ)

end ExpectationsAndEigenstates

section TaylorAndCoordinates

variable {E F ℋ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Coordinate partial derivative `∂^p f(R) / (∂R_{j_0} ⋯ ∂R_{j_{p-1}})` on
`EuclideanSpace ℝ (Fin N)` along the coordinate multi-index `j : Fin p → Fin N`
(Eqs. 3, 5, 10, `main.tex:172,185,237`). -/
noncomputable def coordPartialDeriv {N p : ℕ} (f : EuclideanSpace ℝ (Fin N) → F)
    (j : Fin p → Fin N) (R : EuclideanSpace ℝ (Fin N)) : F :=
  TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i ↦ EuclideanSpace.single (j i) (1 : ℝ)) f R

/-- Expression of `coordPartialDeriv` as `TauCeti.iteratedFDerivAlong` along standard basis
vectors. -/
theorem coordPartialDeriv_eq_iteratedFDerivAlong {N p : ℕ} (f : EuclideanSpace ℝ (Fin N) → F)
    (j : Fin p → Fin N) (R : EuclideanSpace ℝ (Fin N)) :
    coordPartialDeriv f j R =
      TauCeti.iteratedFDerivAlong ℝ
        (List.ofFn fun i ↦ EuclideanSpace.single (j i) (1 : ℝ)) f R := by
  rfl

/-- The `0`-th order coordinate partial derivative is function evaluation. -/
@[simp]
theorem coordPartialDeriv_zero {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → F)
    (j : Fin 0 → Fin N) (R : EuclideanSpace ℝ (Fin N)) :
    coordPartialDeriv f j R = f R := by
  simp [coordPartialDeriv, List.ofFn_zero]

/-- The `1`-st order coordinate partial derivative along coordinate `k` is the Fréchet derivative
evaluated on the `k`-th standard basis vector. -/
theorem coordPartialDeriv_one {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → F) (k : Fin N)
    (R : EuclideanSpace ℝ (Fin N)) :
    coordPartialDeriv f ![k] R = fderiv ℝ f R (EuclideanSpace.single k (1 : ℝ)) := by
  simp [coordPartialDeriv, List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply]

/-- The `n`-th order Taylor approximation `H_n(R)` of a parameterized Hamiltonian `H` centered at
`R₀` (Section II.A, Eq. 10 / `eqn:taylor`, `main.tex:234-238`). -/
noncomputable def taylorHamiltonian (H : E → ℋ →L[ℂ] ℋ) (R₀ : E) (n : ℕ) (R : E) :
    ℋ →L[ℂ] ℋ :=
  ∑ k ∈ Finset.range (n + 1),
    ((k.factorial : ℝ)⁻¹ : ℝ) • iteratedFDeriv ℝ k H R₀ (fun _ ↦ R - R₀)

/-- Sum representation of `taylorHamiltonian`. -/
theorem taylorHamiltonian_eq_sum (H : E → ℋ →L[ℂ] ℋ) (R₀ : E) (n : ℕ) (R : E) :
    taylorHamiltonian H R₀ n R =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ : ℝ) • iteratedFDeriv ℝ k H R₀ (fun _ ↦ R - R₀) := by
  rfl

/-- Evaluating `taylorHamiltonian H R₀ n` at the center `R₀` recovers `H R₀`. -/
@[simp]
theorem taylorHamiltonian_self (H : E → ℋ →L[ℂ] ℋ) (R₀ : E) (n : ℕ) :
    taylorHamiltonian H R₀ n R₀ = H R₀ := by
  unfold taylorHamiltonian
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hzero : iteratedFDeriv ℝ k H R₀ (fun _ ↦ R₀ - R₀) = 0 := by
      rw [sub_self]
      exact (iteratedFDeriv ℝ k H R₀).map_coord_zero ⟨0, Nat.pos_of_ne_zero hk0⟩ rfl
    rw [hzero, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

/-- The `0`-th order Taylor approximation `H_0(R)` is the constant Hamiltonian `H(R₀)`. -/
@[simp]
theorem taylorHamiltonian_zero (H : E → ℋ →L[ℂ] ℋ) (R₀ R : E) :
    taylorHamiltonian H R₀ 0 R = H R₀ := by
  simp [taylorHamiltonian]

end TaylorAndCoordinates

section CircuitsAndTailgating

variable {Θ Θ' ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- State vector `|ψ(θ)⟩ = U(θ)|0⟩` prepared by a parameterized quantum circuit `U` from an initial
reference state `ket0` (Section II, `main.tex:157`). -/
def circuitState (U : Θ → ℋ →L[ℂ] ℋ) (ket0 : ℋ) (θ : Θ) : ℋ :=
  U θ ket0

/-- Evaluation of `circuitState`. -/
theorem circuitState_eq (U : Θ → ℋ →L[ℂ] ℋ) (ket0 : ℋ) (θ : Θ) :
    circuitState U ket0 θ = U θ ket0 := by
  rfl

/-- If `U θ` is unitary (norm-preserving) and `‖ket0‖ = 1`, then `circuitState U ket0 θ` is
normalized. -/
theorem norm_circuitState_eq_one [CompleteSpace ℋ] {U : Θ → ℋ →L[ℂ] ℋ} {ket0 : ℋ} {θ : Θ}
    (hU : U θ ∈ unitary (ℋ →L[ℂ] ℋ)) (h0 : ‖ket0‖ = 1) :
    ‖circuitState U ket0 θ‖ = 1 := by
  have hstar : (ContinuousLinearMap.adjoint (U θ)) ∘L U θ = 1 := (Unitary.mem_iff.mp hU).1
  have hsq : ‖U θ ket0‖ ^ 2 = ‖ket0‖ ^ 2 := by
    have hinner : inner ℂ (U θ ket0) (U θ ket0) = inner ℂ ket0 ket0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have happ := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ket0) hstar
      simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at happ
      rw [happ]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  have hnorm : ‖U θ ket0‖ = ‖ket0‖ := by nlinarith [norm_nonneg (U θ ket0), norm_nonneg ket0]
  rw [circuitState, hnorm, h0]

/-- Tailgated quantum circuit `U_tailgated(θ, θ') = Q(θ) U(θ')` obtained by appending a sequence
of parameterized gates `Q(θ)` to the end of a variational circuit `U(θ')`
(Section III, step 3 and Eq. 15, `main.tex:291-295`). -/
def tailgatedCircuit (Q : Θ → ℋ →L[ℂ] ℋ) (U : Θ' → ℋ →L[ℂ] ℋ) (p : Θ × Θ') : ℋ →L[ℂ] ℋ :=
  Q p.1 ∘L U p.2

/-- Evaluating a tailgated circuit at appended parameters `θ = 0` when `Q 0 = 1` recovers the
original circuit state `U(θ')|0⟩` (Eq. 15, `main.tex:295`). -/
theorem tailgatedCircuit_zero_state [Zero Θ] {Q : Θ → ℋ →L[ℂ] ℋ} {U : Θ' → ℋ →L[ℂ] ℋ}
    (hQ0 : Q 0 = 1) (ket0 : ℋ) (θ' : Θ') :
    circuitState (tailgatedCircuit Q U) ket0 (0, θ') = circuitState U ket0 θ' := by
  simp [circuitState, tailgatedCircuit, hQ0]

/-- A tailgated circuit preserves unitarity when both `Q` and `U` are unitary. -/
theorem tailgatedCircuit_mem_unitary [CompleteSpace ℋ] {Q : Θ → ℋ →L[ℂ] ℋ} {U : Θ' → ℋ →L[ℂ] ℋ}
    {p : Θ × Θ'} (hQ : Q p.1 ∈ unitary (ℋ →L[ℂ] ℋ)) (hU : U p.2 ∈ unitary (ℋ →L[ℂ] ℋ)) :
    tailgatedCircuit Q U p ∈ unitary (ℋ →L[ℂ] ℋ) :=
  Submonoid.mul_mem (unitary (ℋ →L[ℂ] ℋ)) hQ hU

/-- The energy expectation value of a tailgated circuit at appended parameters `θ = 0` (with
`Q 0 = 1`) agrees with that of the original circuit `U` (Section III, `main.tex:295-297`). -/
theorem tailgatedCircuit_zero_energy [Zero Θ] {E : Type*}
    {Q : Θ → ℋ →L[ℂ] ℋ} {U : Θ' → ℋ →L[ℂ] ℋ} (hQ0 : Q 0 = 1) (ket0 : ℋ) (H : E → ℋ →L[ℂ] ℋ)
    (θ' : E → Θ') (R : E) :
    energyExpectation H (fun r ↦ circuitState (tailgatedCircuit Q U) ket0 (0, θ' r)) R =
      energyExpectation H (fun r ↦ circuitState U ket0 (θ' r)) R := by
  simp [energyExpectation, tailgatedCircuit_zero_state hQ0]

end CircuitsAndTailgating

end Papers.arxiv_2207_11274
