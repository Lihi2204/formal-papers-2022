module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao, Michele Ducceschi, Fabiana
   Zama, "Explicit Exactly Energy-conserving Methods for Hamiltonian Systems", arXiv:2206.12391v2,
   https://arxiv.org/abs/2206.12391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Bornology.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous-Time Hamiltonian Systems, Quadratisation, Potential Splitting, and Gauge Shift

This module formalizes under standard Lean axioms the continuous-time analytical foundations of
Stefan Bilbao, Michele Ducceschi, and Fabiana Zama, *Explicit Exactly Energy-conserving Methods
for Hamiltonian Systems* (`arXiv:2206.12391v2`), over finite-dimensional real Euclidean state
spaces `EuclideanSpace ℝ ι` and constant real matrices `Matrix ι ι ℝ`:

1. **Separable Hamiltonian systems with constant mass matrix**: kinetic energy
   `T(p) = (1 / 2) ⟪p, M⁻¹ p⟫`, separable Hamiltonian `H(p, q) = T(p) + V(q)`, partial Fréchet
   gradients with respect to momentum and coordinates, equivalence between first-order Hamilton
   equations and second-order Newton equations when `IsUnit M` (in particular when `M.PosDef`),
   exact continuous-time energy conservation, non-negativity of `H`, spectral momentum bounds
   `‖p(t)‖ ≤ √(2 λ_max(M) H(0))`, and global coordinate boundedness under radial unboundedness
   of `V`.
2. **Invariant energy quadratisation (IEQ / SAV)**: auxiliary scalar field `ψ(q) = √(2 V(q))`,
   auxiliary gradient `g(q) = (2 V(q))⁻¹/² ∇V(q)`, quadratised pseudo-energy
   `H_quad(p, ψ) = T(p) + (1 / 2) ψ²`, conservation of `H_quad` along trajectories of the
   linearly coupled three-equation system for arbitrary auxiliary direction fields `g`, momentum
   bounds, and bidirectional equivalence with Hamilton's equations when `V(q(t)) > 0`.
3. **Split potential forms**: quadratic stiffness energy `(1 / 2) ⟪q, K q⟫`, split potential
   `V(q) = (1 / 2) ⟪q, K q⟫ + V'(q)`, split quadratised energy conservation, and bidirectional
   equivalence with Hamilton's equations when `V'(q(t)) > 0`.
4. **Potential energy gauge shift and regularisation**: constant shift `V_ε(q) = V(q) + ε`, gauge
   invariance of Hamilton's equations for arbitrary `ε : ℝ`, global differentiability of
   `quadPsi (shiftedPotential V ε)` when `V ≥ 0` and `ε > 0`, and global trajectory equivalence
   without requiring strict positivity of the unshifted potential `V`.
5. **Non-positive potential quadratisation**: negative-sign quadratisation `V = -(1 / 2) ψ²` with
   `ψ(q) = √(-2 V(q))` for non-positive potentials, pseudo-energy conservation, and equivalence
   with Hamilton's equations when `V(q(t)) < 0`.
6. **Simulation error metrics and concrete witness**: relative energy deviation error, discrete
   time-weighted and normalized `L²` trajectory errors, and a coupled harmonic oscillator on
   `EuclideanSpace ℝ (Fin 2)` jointly inhabiting the Hamiltonian, second-order, regularized
   quadratised, and split quadratised trajectory predicates with radially unbounded potential.

## Main declarations

* `kineticEnergy`, `hamiltonian`, `IsHamiltonianTrajectory`, `IsSecondOrderTrajectory`,
  `isHamiltonianTrajectory_iff_isSecondOrderTrajectory`, `hamiltonian_conserved`,
  `norm_sq_le_two_mul_maxEigenvalue_mul_kineticEnergy`,
  `norm_le_sqrt_two_mul_maxEigenvalue_mul_kineticEnergy`,
  `norm_momentum_le_along_trajectory`, `exists_norm_coord_bound_of_cobounded`.
* `quadPsi`, `quadGrad`, `quadHamiltonian`, `IsQuadTrajectory`, `quadHamiltonian_conserved`,
  `isQuadTrajectory_iff_isHamiltonianTrajectory`.
* `stiffnessEnergy`, `splitPotential`, `splitQuadHamiltonian`, `IsSplitQuadTrajectory`,
  `splitQuadHamiltonian_conserved`, `isSplitQuadTrajectory_iff_isHamiltonianTrajectory`.
* `shiftedPotential`, `isHamiltonianTrajectory_shiftedPotential_iff`,
  `differentiable_quadPsi_shiftedPotential`,
  `isQuadTrajectory_shiftedPotential_iff_isHamiltonianTrajectory`.
* `negQuadPsi`, `negQuadGrad`, `negQuadHamiltonian`, `IsNegQuadTrajectory`,
  `negQuadHamiltonian_conserved`, `isNegQuadTrajectory_iff_isHamiltonianTrajectory`.
* `relativeEnergyError`, `discreteTimeL2Error`, `discreteL2Error`,
  `exists_coupledOscillator_fin_two_witness`.

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2206_12391`:

* Section 2:
  * eq. (1): `kineticEnergy`, `hamiltonian`, `hasGradientAt_hamiltonian_left`,
    `hasGradientAt_hamiltonian_right`.
  * eqs. (3)–(4): `IsHamiltonianTrajectory`, `IsSecondOrderTrajectory`,
    `isHamiltonianTrajectory_iff_isSecondOrderTrajectory`,
    `PosDef.isHamiltonianTrajectory_iff_isSecondOrderTrajectory`.
  * eq. (5): `hasDerivAt_hamiltonian_zero`, `hamiltonian_conserved`.
  * eqs. (6), (8): `hamiltonian_nonneg`,
    `norm_sq_le_two_mul_maxEigenvalue_mul_kineticEnergy`,
    `norm_le_sqrt_two_mul_maxEigenvalue_mul_kineticEnergy`,
    `norm_momentum_le_along_trajectory`, `exists_norm_coord_bound_of_cobounded`.
  * eqs. (9), (10), (12), (13):
    `quadPsi`, `quadGrad`, `hasGradientAt_quadPsi`, `quadHamiltonian`, `IsQuadTrajectory`,
    `quadHamiltonian_conserved`, `isQuadTrajectory_iff_isHamiltonianTrajectory`.
* Section 2.4 (eqs. (14)–(16)):
  `stiffnessEnergy`, `splitPotential`, `splitQuadHamiltonian`, `IsSplitQuadTrajectory`,
  `splitQuadHamiltonian_conserved`, `isSplitQuadTrajectory_iff_isHamiltonianTrajectory`.
* Section 2.5 (eq. (17)): `shiftedPotential`,
  `isHamiltonianTrajectory_shiftedPotential_iff`, `differentiable_quadPsi_shiftedPotential`,
  `isQuadTrajectory_shiftedPotential_iff_isHamiltonianTrajectory`.
* Section 4 (eqs. (45), (49)):
  `relativeEnergyError`, `discreteTimeL2Error`, `discreteL2Error`.
* Section 5 (`V = -(1/2) ψ²`): `negQuadPsi`, `negQuadGrad`, `negQuadHamiltonian`,
  `IsNegQuadTrajectory`, `negQuadHamiltonian_conserved`,
  `isNegQuadTrajectory_iff_isHamiltonianTrajectory`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2206_12391

section Helpers

private lemma eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f 0 t)
    (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

private lemma hasDerivAt_comp_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E} {u : ℝ → E} {u' : E} {t : ℝ}
    (hf : HasGradientAt f g (u t)) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ f (u s)) ⟪g, u'⟫_ℝ t := by
  have h := HasFDerivAt.comp_hasDerivAt t hf.hasFDerivAt hu
  rwa [InnerProductSpace.toDual_apply_apply] at h

private lemma psi_eq_comp_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ} {g q q' : ℝ → E} {ψ : ℝ → ℝ}
    (hq : ∀ s : ℝ, HasDerivAt q (q' s) s) (hΦ : ∀ s : ℝ, HasGradientAt Φ (g s) (q s))
    (hψ : ∀ s : ℝ, HasDerivAt ψ ⟪g s, q' s⟫_ℝ s) (hψ0 : ψ 0 = Φ (q 0)) (t : ℝ) :
    ψ t = Φ (q t) := by
  have h0 : ∀ s : ℝ, HasDerivAt (fun τ ↦ ψ τ - Φ (q τ)) 0 s := fun s ↦ by
    have hd := (hψ s).sub (hasDerivAt_comp_hasGradientAt (hΦ s) (hq s))
    rwa [sub_self] at hd
  linarith [eq_at_zero_of_hasDerivAt_zero h0 t, hψ0]

private lemma hasDerivAt_half_sq {ψ : ℝ → ℝ} {ψ' t : ℝ} (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ψ s ^ 2) (ψ t * ψ') t :=
  ((hψ.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

section MatrixQuadHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dot (A : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = dotProduct u.ofLp (A *ᵥ v.ofLp) := by
  change ⟪WithLp.toLp 2 u.ofLp, A.toEuclideanLin (WithLp.toLp 2 v.ofLp)⟫_ℝ = _
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_toLp, Matrix.toLin'_apply,
    RCLike.inner_apply', RCLike.conj_to_real, dotProduct]

private lemma isSymm_inv {M : Matrix ι ι ℝ} (hM : M.IsSymm) : M⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dot, real_inner_comm, inner_toEuclideanLin_eq_dot,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

private lemma hasGradientAt_half_inner_toEuclideanLin {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y, A.toEuclideanLin y⟫_ℝ)
      (A.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  refine (((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w
  simp only [L, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, LinearMap.coe_toContinuousLinearMap',
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [inner_toEuclideanLin_symm hA x w, real_inner_comm w (A.toEuclideanLin x)]
  ring

private lemma toEuclideanLin_inv_apply {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ext i; change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

private lemma inv_toEuclideanLin_apply {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ ι) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ext i; change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

end MatrixQuadHelpers

end Helpers

/-! ### 1. Separable Hamiltonian Systems with Constant Mass Matrix -/

section StandardHamiltonian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Kinetic energy `T(p) = (1 / 2) ⟪p, M⁻¹ p⟫_ℝ` associated with a constant mass matrix
`M : Matrix ι ι ℝ` and momentum vector `p : EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kineticEnergy (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪p, M⁻¹.toEuclideanLin p⟫_ℝ

theorem kineticEnergy_def (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    kineticEnergy M p = (1 / 2 : ℝ) * ⟪p, M⁻¹.toEuclideanLin p⟫_ℝ := rfl

@[simp] theorem kineticEnergy_zero (M : Matrix ι ι ℝ) :
    kineticEnergy M (0 : EuclideanSpace ℝ ι) = 0 := by simp [kineticEnergy_def]

@[simp] theorem kineticEnergy_neg (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    kineticEnergy M (-p) = kineticEnergy M p := by simp [kineticEnergy_def]

@[simp] theorem kineticEnergy_smul (M : Matrix ι ι ℝ) (c : ℝ) (p : EuclideanSpace ℝ ι) :
    kineticEnergy M (c • p) = c ^ 2 * kineticEnergy M p := by
  simp only [kineticEnergy_def, map_smul, real_inner_smul_left, real_inner_smul_right]; ring

/-- Coordinate dot-product representation `(1 / 2) * (p ⬝ᵥ (M⁻¹ *ᵥ p))` of `kineticEnergy M p`. -/
theorem kineticEnergy_eq_dotProduct (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    kineticEnergy M p = (1 / 2 : ℝ) * dotProduct p.ofLp (M⁻¹ *ᵥ p.ofLp) := by
  rw [kineticEnergy_def, inner_toEuclideanLin_eq_dot]

/-- For symmetric positive definite `M`, `kineticEnergy M p` is non-negative for every `p`. -/
theorem kineticEnergy_nonneg {M : Matrix ι ι ℝ} (hM : M.PosDef) (p : EuclideanSpace ℝ ι) :
    0 ≤ kineticEnergy M p := by
  rw [kineticEnergy_eq_dotProduct]
  exact mul_nonneg (by norm_num)
    (by simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg p.ofLp)

/-- Separable Hamiltonian `H(p, q) = T(p) + V(q)` with mass matrix `M` and potential `V`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hamiltonian (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p q : EuclideanSpace ℝ ι) : ℝ :=
  kineticEnergy M p + V q

theorem hamiltonian_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p q : EuclideanSpace ℝ ι) : hamiltonian M V p q = kineticEnergy M p + V q := rfl

@[simp] theorem hamiltonian_zero_left (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (q : EuclideanSpace ℝ ι) : hamiltonian M V 0 q = V q := by simp [hamiltonian_def]

@[simp] theorem hamiltonian_neg_left (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p q : EuclideanSpace ℝ ι) : hamiltonian M V (-p) q = hamiltonian M V p q := by
  simp [hamiltonian_def]

/-- For symmetric `M`, `kineticEnergy M` has Fréchet gradient `M⁻¹.toEuclideanLin p` at `p`. -/
theorem hasGradientAt_kineticEnergy {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (p : EuclideanSpace ℝ ι) : HasGradientAt (kineticEnergy M) (M⁻¹.toEuclideanLin p) p :=
  hasGradientAt_half_inner_toEuclideanLin (isSymm_inv hM) p

/-- For symmetric `M`, `gradient (kineticEnergy M) p = M⁻¹.toEuclideanLin p`. -/
theorem gradient_kineticEnergy {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (p : EuclideanSpace ℝ ι) : gradient (kineticEnergy M) p = M⁻¹.toEuclideanLin p :=
  (hasGradientAt_kineticEnergy hM p).gradient

/-- Partial gradient of `hamiltonian M V` with respect to momentum `p` when `M` is symmetric. -/
theorem hasGradientAt_hamiltonian_left {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (V : EuclideanSpace ℝ ι → ℝ) (p q : EuclideanSpace ℝ ι) :
    HasGradientAt (fun p' ↦ hamiltonian M V p' q) (M⁻¹.toEuclideanLin p) p :=
  (hasGradientAt_kineticEnergy hM p).hasFDerivAt.add_const (V q)

/-- Partial `gradient` of `hamiltonian M V` with respect to momentum `p` when `M` is symmetric. -/
theorem gradient_hamiltonian_left {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (V : EuclideanSpace ℝ ι → ℝ) (p q : EuclideanSpace ℝ ι) :
    gradient (fun p' ↦ hamiltonian M V p' q) p = M⁻¹.toEuclideanLin p :=
  (hasGradientAt_hamiltonian_left hM V p q).gradient

/-- Partial gradient of `hamiltonian M V` with respect to `q` when `V` is differentiable at `q`. -/
theorem hasGradientAt_hamiltonian_right (M : Matrix ι ι ℝ) {V : EuclideanSpace ℝ ι → ℝ}
    (p : EuclideanSpace ℝ ι) {q : EuclideanSpace ℝ ι} (hV : DifferentiableAt ℝ V q) :
    HasGradientAt (fun q' ↦ hamiltonian M V p q') (gradient V q) q :=
  hV.hasGradientAt.hasFDerivAt.const_add (kineticEnergy M p)

/-- Partial `gradient` of `hamiltonian M V` in `q` when `V` is differentiable at `q`. -/
theorem gradient_hamiltonian_right (M : Matrix ι ι ℝ) {V : EuclideanSpace ℝ ι → ℝ}
    (p : EuclideanSpace ℝ ι) {q : EuclideanSpace ℝ ι} (hV : DifferentiableAt ℝ V q) :
    gradient (fun q' ↦ hamiltonian M V p q') q = gradient V q :=
  (hasGradientAt_hamiltonian_right M p hV).gradient

/-- First-order Hamilton dynamical system `q̇(t) = M⁻¹ p(t)` and `ṗ(t) = -∇V(q(t))` on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsHamiltonianTrajectory (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p q : ℝ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧ HasDerivAt p (-gradient V (q t)) t

theorem isHamiltonianTrajectory_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p q : ℝ → EuclideanSpace ℝ ι) :
    IsHamiltonianTrajectory M V p q =
      (∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (-gradient V (q t)) t) := rfl

@[simp] theorem isHamiltonianTrajectory_iff (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p q : ℝ → EuclideanSpace ℝ ι) :
    IsHamiltonianTrajectory M V p q ↔
      ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (-gradient V (q t)) t := Iff.rfl

/-- Second-order Newton dynamical system `M q̈(t) = -∇V(q(t))` with `q̇(0) = M⁻¹ p₀`. -/
@[expose, nolint defsWithUnderscore]
def IsSecondOrderTrajectory (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p₀ : EuclideanSpace ℝ ι) (q : ℝ → EuclideanSpace ℝ ι) : Prop :=
  Differentiable ℝ q ∧ Differentiable ℝ (deriv q) ∧
    deriv q 0 = M⁻¹.toEuclideanLin p₀ ∧
    ∀ t : ℝ, M.toEuclideanLin (deriv (deriv q) t) = -gradient V (q t)

theorem isSecondOrderTrajectory_def (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p₀ : EuclideanSpace ℝ ι) (q : ℝ → EuclideanSpace ℝ ι) :
    IsSecondOrderTrajectory M V p₀ q =
      (Differentiable ℝ q ∧ Differentiable ℝ (deriv q) ∧
        deriv q 0 = M⁻¹.toEuclideanLin p₀ ∧
        ∀ t : ℝ, M.toEuclideanLin (deriv (deriv q) t) = -gradient V (q t)) := rfl

@[simp] theorem isSecondOrderTrajectory_iff (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (p₀ : EuclideanSpace ℝ ι) (q : ℝ → EuclideanSpace ℝ ι) :
    IsSecondOrderTrajectory M V p₀ q ↔
      Differentiable ℝ q ∧ Differentiable ℝ (deriv q) ∧
        deriv q 0 = M⁻¹.toEuclideanLin p₀ ∧
        ∀ t : ℝ, M.toEuclideanLin (deriv (deriv q) t) = -gradient V (q t) := Iff.rfl

/-- Equivalence between the first-order Hamilton system with initial momentum `p 0 = p₀` and the
second-order system `M q̈ = -∇V(q)` with `p(t) = M q̇(t)` when `M` is nonsingular (`IsUnit M`). -/
theorem isHamiltonianTrajectory_iff_isSecondOrderTrajectory {M : Matrix ι ι ℝ} (hM : IsUnit M)
    (V : EuclideanSpace ℝ ι → ℝ) (p₀ : EuclideanSpace ℝ ι) (p q : ℝ → EuclideanSpace ℝ ι) :
    (IsHamiltonianTrajectory M V p q ∧ p 0 = p₀) ↔
      (IsSecondOrderTrajectory M V p₀ q ∧ ∀ t : ℝ, p t = M.toEuclideanLin (deriv q t)) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := M.toEuclideanLin.toContinuousLinearMap
  let Linv : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    M⁻¹.toEuclideanLin.toContinuousLinearMap
  constructor
  · rintro ⟨hHam, hp0⟩
    have hdq_eq : deriv q = fun t ↦ Linv (p t) := funext fun t ↦ (hHam t).1.deriv
    have hddq_at : ∀ t : ℝ, HasDerivAt (deriv q) (M⁻¹.toEuclideanLin (-gradient V (q t))) t := by
      intro t; rw [hdq_eq]; exact Linv.hasFDerivAt.comp_hasDerivAt t (hHam t).2
    refine ⟨⟨fun t ↦ (hHam t).1.differentiableAt, fun t ↦ (hddq_at t).differentiableAt, ?_, ?_⟩, ?_⟩
    · rw [(hHam 0).1.deriv, hp0]
    · intro t; rw [(hddq_at t).deriv, toEuclideanLin_inv_apply hM]
    · intro t; rw [(hHam t).1.deriv, toEuclideanLin_inv_apply hM]
  · rintro ⟨⟨hq, hdq, hdq0, hddq⟩, hp_eq⟩
    have hp_fun : p = fun t ↦ L (deriv q t) := funext hp_eq
    refine ⟨fun t ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [hp_eq t, inv_toEuclideanLin_apply hM]; exact (hq t).hasDerivAt
    · rw [hp_fun, ← hddq t]; exact L.hasFDerivAt.comp_hasDerivAt t (hdq t).hasDerivAt
    · rw [hp_eq 0, hdq0, toEuclideanLin_inv_apply hM]

/-- Specialization of `isHamiltonianTrajectory_iff_isSecondOrderTrajectory` to `M.PosDef`. -/
theorem PosDef.isHamiltonianTrajectory_iff_isSecondOrderTrajectory {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (V : EuclideanSpace ℝ ι → ℝ) (p₀ : EuclideanSpace ℝ ι)
    (p q : ℝ → EuclideanSpace ℝ ι) :
    (IsHamiltonianTrajectory M V p q ∧ p 0 = p₀) ↔
      (IsSecondOrderTrajectory M V p₀ q ∧ ∀ t : ℝ, p t = M.toEuclideanLin (deriv q t)) :=
  Papers.arxiv_2206_12391.isHamiltonianTrajectory_iff_isSecondOrderTrajectory hM.isUnit V p₀ p q

/-- Along any solution `(p, q)` of Hamilton's equations with symmetric `M` and differentiable `V`,
the time derivative of `s ↦ H(p(s), q(s))` vanishes everywhere. -/
theorem hasDerivAt_hamiltonian_zero {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {V : EuclideanSpace ℝ ι → ℝ} {p q : ℝ → EuclideanSpace ℝ ι}
    (hV : ∀ t : ℝ, DifferentiableAt ℝ V (q t)) (hTraj : IsHamiltonianTrajectory M V p q)
    (t : ℝ) : HasDerivAt (fun s ↦ hamiltonian M V (p s) (q s)) 0 t := by
  have hT := hasDerivAt_comp_hasGradientAt (hasGradientAt_kineticEnergy hM (p t)) (hTraj t).2
  have hVt := hasDerivAt_comp_hasGradientAt (hV t).hasGradientAt (hTraj t).1
  refine (hT.add hVt).congr_deriv ?_
  rw [inner_neg_right, real_inner_comm (gradient V (q t))]; ring

/-- Exact continuous-time conservation `H(p(t), q(t)) = H(p(0), q(0))` along any Hamiltonian
trajectory with symmetric mass matrix `M`. -/
theorem hamiltonian_conserved {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {V : EuclideanSpace ℝ ι → ℝ} {p q : ℝ → EuclideanSpace ℝ ι}
    (hV : ∀ t : ℝ, DifferentiableAt ℝ V (q t)) (hTraj : IsHamiltonianTrajectory M V p q)
    (t : ℝ) : hamiltonian M V (p t) (q t) = hamiltonian M V (p 0) (q 0) :=
  eq_at_zero_of_hasDerivAt_zero (hasDerivAt_hamiltonian_zero hM hV hTraj) t

/-- Under `M.PosDef` and global non-negativity `V ≥ 0`, `hamiltonian M V p q` is non-negative. -/
theorem hamiltonian_nonneg {M : Matrix ι ι ℝ} (hM : M.PosDef) {V : EuclideanSpace ℝ ι → ℝ}
    (hV : ∀ q, 0 ≤ V q) (p q : EuclideanSpace ℝ ι) : 0 ≤ hamiltonian M V p q :=
  add_nonneg (kineticEnergy_nonneg hM p) (hV q)

/-- Algebraic Rayleigh–kinetic bound `‖p‖² ≤ 2 λ_max(M) T(p)` for symmetric positive definite `M`
on a nonempty finite index type `ι`. -/
theorem norm_sq_le_two_mul_maxEigenvalue_mul_kineticEnergy [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (p : EuclideanSpace ℝ ι) :
    ‖p‖ ^ 2 ≤ 2 * hM.isHermitian.isSymm.maxEigenvalue * kineticEnergy M p := by
  let x : ι → ℝ := p.ofLp
  let lam : ℝ := hM.isHermitian.isSymm.maxEigenvalue
  have hlam_pos : 0 < lam := hM.maxEigenvalue_pos
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinv : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  let z : ι → ℝ := M⁻¹ *ᵥ x - lam⁻¹ • x
  have hz_nonneg : 0 ≤ dotProduct z (M *ᵥ z) := by
    simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg z
  have hMz : M *ᵥ z = x - lam⁻¹ • (M *ᵥ x) := by rw [Matrix.mulVec_sub, hMinv, Matrix.mulVec_smul]
  have hcross : dotProduct (M⁻¹ *ᵥ x) (M *ᵥ x) = dotProduct x x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose M (M⁻¹ *ᵥ x),
      hM.isHermitian.isSymm.eq, hMinv]
  have hexp : dotProduct z (M *ᵥ z) =
      dotProduct x (M⁻¹ *ᵥ x) - 2 * lam⁻¹ * dotProduct x x +
        (lam⁻¹) ^ 2 * dotProduct x (M *ᵥ x) := by
    rw [hMz]
    simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hcross, dotProduct_comm (M⁻¹ *ᵥ x) x]
    ring
  have hray := hM.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
  have hquad_le : (lam⁻¹) ^ 2 * dotProduct x (M *ᵥ x) ≤ lam⁻¹ * dotProduct x x := by
    calc (lam⁻¹) ^ 2 * dotProduct x (M *ᵥ x)
        ≤ (lam⁻¹) ^ 2 * (lam * dotProduct x x) := mul_le_mul_of_nonneg_left hray (sq_nonneg _)
      _ = lam⁻¹ * (lam * (lam⁻¹ * dotProduct x x)) := by ring
      _ = lam⁻¹ * dotProduct x x := by rw [← mul_assoc lam, mul_inv_cancel₀ hlam_pos.ne', one_mul]
  have hlin : lam⁻¹ * dotProduct x x ≤ dotProduct x (M⁻¹ *ᵥ x) := by
    linarith [hz_nonneg, hexp, hquad_le]
  have hnorm : ‖p‖ ^ 2 = dotProduct x x := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [x, dotProduct, sq]
  rw [hnorm, kineticEnergy_eq_dotProduct]
  have hmul : lam * (lam⁻¹ * dotProduct x x) ≤ lam * dotProduct x (M⁻¹ *ᵥ x) :=
    mul_le_mul_of_nonneg_left hlin hlam_pos.le
  have hcancel : lam * (lam⁻¹ * dotProduct x x) = dotProduct x x := by
    rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
  linarith [hmul, hcancel]

/-- Norm–kinetic bound `‖p‖ ≤ √(2 λ_max(M) T(p))` for symmetric positive definite `M` on a
nonempty finite index type `ι`. -/
theorem norm_le_sqrt_two_mul_maxEigenvalue_mul_kineticEnergy [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (p : EuclideanSpace ℝ ι) :
    ‖p‖ ≤ Real.sqrt (2 * hM.isHermitian.isSymm.maxEigenvalue * kineticEnergy M p) := by
  rw [← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt (norm_sq_le_two_mul_maxEigenvalue_mul_kineticEnergy hM p)

/-- Global momentum bound `‖p(t)‖ ≤ √(2 λ_max(M) H(p(0), q(0)))` along any Hamiltonian trajectory
with symmetric positive definite `M` and `V ≥ 0`. -/
theorem norm_momentum_le_along_trajectory [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {V : EuclideanSpace ℝ ι → ℝ} (hV_nonneg : ∀ q, 0 ≤ V q)
    {p q : ℝ → EuclideanSpace ℝ ι} (hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V (q t))
    (hTraj : IsHamiltonianTrajectory M V p q) (t : ℝ) :
    ‖p t‖ ≤ Real.sqrt (2 * hM.isHermitian.isSymm.maxEigenvalue * hamiltonian M V (p 0) (q 0)) := by
  refine (norm_le_sqrt_two_mul_maxEigenvalue_mul_kineticEnergy hM (p t)).trans
    (Real.sqrt_le_sqrt ?_)
  have hle : kineticEnergy M (p t) ≤ hamiltonian M V (p 0) (q 0) := by
    rw [← hamiltonian_conserved hM.isHermitian.isSymm hV_diff hTraj t, hamiltonian_def]
    linarith [hV_nonneg (q t)]
  exact mul_le_mul_of_nonneg_left hle (by positivity [hM.maxEigenvalue_pos])

/-- Coordinate boundedness along any Hamiltonian trajectory when `M.PosDef` and `V` is radially
unbounded (`V(q) → +∞` as `‖q‖ → +∞`). -/
theorem exists_norm_coord_bound_of_cobounded {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {V : EuclideanSpace ℝ ι → ℝ} {p q : ℝ → EuclideanSpace ℝ ι}
    (hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V (q t)) (hTraj : IsHamiltonianTrajectory M V p q)
    (hV_rad : Filter.Tendsto V (Bornology.cobounded (EuclideanSpace ℝ ι)) Filter.atTop) :
    ∃ C ≥ 0, ∀ t : ℝ, ‖q t‖ ≤ C := by
  let E₀ : ℝ := hamiltonian M V (p 0) (q 0)
  have hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ ι | E₀ + 1 ≤ V x}ᶜ :=
    Bornology.isBounded_compl_iff.mpr
      (Bornology.isCobounded_def.mpr (hV_rad (Filter.mem_atTop (E₀ + 1))))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨max R 0, le_max_right R 0, fun t ↦ ?_⟩
  have hcons := hamiltonian_conserved hM.isHermitian.isSymm hV_diff hTraj t
  have hT := kineticEnergy_nonneg hM (p t)
  rw [hamiltonian_def] at hcons
  have hmem : q t ∈ {x : EuclideanSpace ℝ ι | E₀ + 1 ≤ V x}ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; linarith
  exact (hR (q t) hmem).trans (le_max_left R 0)

end StandardHamiltonian

/-! ### 2. Potential Energy Quadratisation (Section 2.3) -/

section Quadratisation

section QuadScalar

variable {ι : Type*}

/-- Auxiliary quadratised scalar field `ψ(q) = √(2 V(q))` for a non-negative potential `V`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadPsi (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (2 * V q)

theorem quadPsi_def (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) :
    quadPsi V q = Real.sqrt (2 * V q) := rfl

@[simp] theorem quadPsi_nonneg (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) :
    0 ≤ quadPsi V q := Real.sqrt_nonneg _

/-- Strict positivity of `quadPsi V q` when `0 < V q`. -/
theorem quadPsi_pos {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι} (hV : 0 < V q) :
    0 < quadPsi V q := Real.sqrt_pos.mpr (by linarith)

/-- Squared quadratisation identity `(quadPsi V q)² = 2 V(q)` when `0 ≤ V q`. -/
theorem sq_quadPsi {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι} (hV : 0 ≤ V q) :
    quadPsi V q ^ 2 = 2 * V q := Real.sq_sqrt (by linarith)

/-- Quadratised potential recovery `(1 / 2) ψ(q)² = V(q)` whenever `0 ≤ V q`. -/
theorem half_sq_quadPsi {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι} (hV : 0 ≤ V q) :
    (1 / 2 : ℝ) * quadPsi V q ^ 2 = V q := by rw [sq_quadPsi hV]; ring

end QuadScalar

section QuadGrad

variable {ι : Type*} [Fintype ι]

/-- Auxiliary gradient direction field `g(q) = (1 / √(2 V(q))) • ∇V(q)` of `quadPsi V`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadGrad (V : EuclideanSpace ℝ ι → ℝ)
    (q : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / Real.sqrt (2 * V q)) • gradient V q

theorem quadGrad_def (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) :
    quadGrad V q = (1 / Real.sqrt (2 * V q)) • gradient V q := rfl

/-- Factorization identity `ψ(q) • g(q) = ∇V(q)` at any state `q` with `0 < V q`. -/
theorem quadPsi_smul_quadGrad {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι}
    (hV : 0 < V q) : quadPsi V q • quadGrad V q = gradient V q := by
  rw [quadPsi_def, quadGrad_def, smul_smul]
  have hne : Real.sqrt (2 * V q) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmul : Real.sqrt (2 * V q) * (1 / Real.sqrt (2 * V q)) = 1 := by field_simp [hne]
  rw [hmul, one_smul]

/-- Chain-rule Fréchet gradient of `quadPsi V` when `V` is differentiable at `q` and `0 < V q`. -/
theorem hasGradientAt_quadPsi {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι}
    (hV_diff : DifferentiableAt ℝ V q) (hV_pos : 0 < V q) :
    HasGradientAt (quadPsi V) (quadGrad V q) q := by
  have hne : 2 * V q ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 (V q) := by
    simpa using (hasDerivAt_id (V q)).const_mul (2 : ℝ)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (2 * x)) (1 / Real.sqrt (2 * V q)) (V q) := by
    refine (hlin.sqrt hne).congr_deriv ?_
    have hsq_ne : Real.sqrt (2 * V q) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hsq_ne]
  exact hsqrt.comp_hasGradientAt hV_diff.hasGradientAt

/-- `gradient (quadPsi V) q = quadGrad V q` when `V` is differentiable at `q` and `0 < V q`. -/
theorem gradient_quadPsi {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι}
    (hV_diff : DifferentiableAt ℝ V q) (hV_pos : 0 < V q) :
    gradient (quadPsi V) q = quadGrad V q :=
  (hasGradientAt_quadPsi hV_diff hV_pos).gradient

end QuadGrad

section QuadDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratised Hamiltonian pseudo-energy `H_quad(p, ψ) = T(p) + (1 / 2) ψ²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadHamiltonian (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) (ψ : ℝ) : ℝ :=
  kineticEnergy M p + (1 / 2 : ℝ) * ψ ^ 2

theorem quadHamiltonian_def (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) (ψ : ℝ) :
    quadHamiltonian M p ψ = kineticEnergy M p + (1 / 2 : ℝ) * ψ ^ 2 := rfl

@[simp] theorem quadHamiltonian_zero_right (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    quadHamiltonian M p 0 = kineticEnergy M p := by simp [quadHamiltonian_def]

@[simp] theorem quadHamiltonian_neg_right (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) (ψ : ℝ) :
    quadHamiltonian M p (-ψ) = quadHamiltonian M p ψ := by simp [quadHamiltonian_def]

/-- Non-negativity of `quadHamiltonian M p ψ` for every `(p, ψ)` when `M.PosDef`. -/
theorem quadHamiltonian_nonneg {M : Matrix ι ι ℝ} (hM : M.PosDef) (p : EuclideanSpace ℝ ι)
    (ψ : ℝ) : 0 ≤ quadHamiltonian M p ψ :=
  add_nonneg (kineticEnergy_nonneg hM p) (by positivity)

/-- Compatibility `H_quad(p, ψ(q)) = H(p, q)` when `0 ≤ V q`. -/
theorem quadHamiltonian_quadPsi (M : Matrix ι ι ℝ) {V : EuclideanSpace ℝ ι → ℝ}
    (p : EuclideanSpace ℝ ι) {q : EuclideanSpace ℝ ι} (hV : 0 ≤ V q) :
    quadHamiltonian M p (quadPsi V q) = hamiltonian M V p q := by
  rw [quadHamiltonian_def, hamiltonian_def, half_sq_quadPsi hV]

/-- Quadratised three-equation trajectory `q̇ = M⁻¹ p`, `ṗ = -ψ g`, and `ψ̇ = ⟪g, M⁻¹ p⟫_ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsQuadTrajectory (M : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
    HasDerivAt p (-ψ t • g t) t ∧ HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t

theorem isQuadTrajectory_def (M : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) :
    IsQuadTrajectory M g p q ψ =
      (∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (-ψ t • g t) t ∧ HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t) := rfl

@[simp] theorem isQuadTrajectory_iff (M : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι)
    (ψ : ℝ → ℝ) :
    IsQuadTrajectory M g p q ψ ↔
      ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (-ψ t • g t) t ∧ HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t := Iff.rfl

/-- For any direction field `g` and symmetric `M`, the derivative of `quadHamiltonian` vanishes
along any `IsQuadTrajectory M g p q ψ`. -/
theorem hasDerivAt_quadHamiltonian_zero {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {g p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ} (hTraj : IsQuadTrajectory M g p q ψ)
    (t : ℝ) : HasDerivAt (fun s ↦ quadHamiltonian M (p s) (ψ s)) 0 t := by
  have hT := hasDerivAt_comp_hasGradientAt (hasGradientAt_kineticEnergy hM (p t)) (hTraj t).2.1
  have hΨ := hasDerivAt_half_sq (hTraj t).2.2
  refine (hT.add hΨ).congr_deriv ?_
  rw [neg_smul, inner_neg_right, real_inner_smul_right, real_inner_comm (g t)]; ring

/-- Exact conservation of `quadHamiltonian` along any `IsQuadTrajectory` when `M` is symmetric. -/
theorem quadHamiltonian_conserved {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {g p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ} (hTraj : IsQuadTrajectory M g p q ψ)
    (t : ℝ) : quadHamiltonian M (p t) (ψ t) = quadHamiltonian M (p 0) (ψ 0) :=
  eq_at_zero_of_hasDerivAt_zero (hasDerivAt_quadHamiltonian_zero hM hTraj) t

/-- Unconditional momentum bound `‖p(t)‖ ≤ √(2 λ_max(M) H_quad(p(0), ψ(0)))` along any
`IsQuadTrajectory` when `M` is symmetric positive definite. -/
theorem norm_momentum_le_along_quadTrajectory [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {g p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ} (hTraj : IsQuadTrajectory M g p q ψ) (t : ℝ) :
    ‖p t‖ ≤
      Real.sqrt (2 * hM.isHermitian.isSymm.maxEigenvalue * quadHamiltonian M (p 0) (ψ 0)) := by
  refine (norm_le_sqrt_two_mul_maxEigenvalue_mul_kineticEnergy hM (p t)).trans
    (Real.sqrt_le_sqrt ?_)
  have hle : kineticEnergy M (p t) ≤ quadHamiltonian M (p 0) (ψ 0) := by
    rw [← quadHamiltonian_conserved hM.isHermitian.isSymm hTraj t, quadHamiltonian_def]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ψ t ^ 2 := by positivity
    linarith
  exact mul_le_mul_of_nonneg_left hle (by positivity [hM.maxEigenvalue_pos])

/-- Bidirectional equivalence between `IsQuadTrajectory` with `ψ 0 = quadPsi V (q 0)` and
`IsHamiltonianTrajectory M V p q` when `V` is differentiable and strictly positive along `q`. -/
theorem isQuadTrajectory_iff_isHamiltonianTrajectory (M : Matrix ι ι ℝ)
    {V : EuclideanSpace ℝ ι → ℝ} {p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ}
    (hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V (q t)) (hV_pos : ∀ t : ℝ, 0 < V (q t)) :
    (IsQuadTrajectory M (fun t ↦ quadGrad V (q t)) p q ψ ∧ ψ 0 = quadPsi V (q 0)) ↔
      (IsHamiltonianTrajectory M V p q ∧ ∀ t : ℝ, ψ t = quadPsi V (q t)) := by
  constructor
  · rintro ⟨hQuad, hψ0⟩
    have hψ_eq : ∀ t : ℝ, ψ t = quadPsi V (q t) :=
      psi_eq_comp_of_hasDerivAt (fun s ↦ (hQuad s).1)
        (fun s ↦ hasGradientAt_quadPsi (hV_diff s) (hV_pos s)) (fun s ↦ (hQuad s).2.2) hψ0
    refine ⟨fun t ↦ ⟨(hQuad t).1, ?_⟩, hψ_eq⟩
    have hp := (hQuad t).2.1
    rwa [hψ_eq t, neg_smul, quadPsi_smul_quadGrad (hV_pos t)] at hp
  · rintro ⟨hHam, hψ_eq⟩
    have hψ_fun : ψ = fun s ↦ quadPsi V (q s) := funext hψ_eq
    refine ⟨fun t ↦ ⟨(hHam t).1, ?_, ?_⟩, hψ_eq 0⟩
    · rw [hψ_eq t, neg_smul, quadPsi_smul_quadGrad (hV_pos t)]; exact (hHam t).2
    · rw [hψ_fun]
      exact hasDerivAt_comp_hasGradientAt (hasGradientAt_quadPsi (hV_diff t) (hV_pos t))
        (hHam t).1

end QuadDynamics

end Quadratisation

/-! ### 3. Split Potential Forms (Section 2.4) -/

section SplitPotential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic stiffness energy `(1 / 2) ⟪q, K q⟫_ℝ` for a stiffness matrix `K : Matrix ι ι ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stiffnessEnergy (K : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪q, K.toEuclideanLin q⟫_ℝ

theorem stiffnessEnergy_def (K : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    stiffnessEnergy K q = (1 / 2 : ℝ) * ⟪q, K.toEuclideanLin q⟫_ℝ := rfl

@[simp] theorem stiffnessEnergy_zero (K : Matrix ι ι ℝ) :
    stiffnessEnergy K (0 : EuclideanSpace ℝ ι) = 0 := by simp [stiffnessEnergy_def]

@[simp] theorem stiffnessEnergy_neg (K : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    stiffnessEnergy K (-q) = stiffnessEnergy K q := by simp [stiffnessEnergy_def]

@[simp] theorem stiffnessEnergy_smul (K : Matrix ι ι ℝ) (c : ℝ) (q : EuclideanSpace ℝ ι) :
    stiffnessEnergy K (c • q) = c ^ 2 * stiffnessEnergy K q := by
  simp only [stiffnessEnergy_def, map_smul, real_inner_smul_left, real_inner_smul_right]; ring

/-- Coordinate dot-product representation `(1 / 2) * (q ⬝ᵥ (K *ᵥ q))` of `stiffnessEnergy K q`. -/
theorem stiffnessEnergy_eq_dotProduct (K : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    stiffnessEnergy K q = (1 / 2 : ℝ) * dotProduct q.ofLp (K *ᵥ q.ofLp) := by
  rw [stiffnessEnergy_def, inner_toEuclideanLin_eq_dot]

/-- For positive semi-definite `K`, `stiffnessEnergy K q` is everywhere non-negative. -/
theorem stiffnessEnergy_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (q : EuclideanSpace ℝ ι) : 0 ≤ stiffnessEnergy K q := by
  rw [stiffnessEnergy_eq_dotProduct]
  exact mul_nonneg (by norm_num)
    (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg q.ofLp)

/-- For symmetric `K`, `stiffnessEnergy K` has Fréchet gradient `K.toEuclideanLin q` at `q`. -/
theorem hasGradientAt_stiffnessEnergy {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    (q : EuclideanSpace ℝ ι) : HasGradientAt (stiffnessEnergy K) (K.toEuclideanLin q) q :=
  hasGradientAt_half_inner_toEuclideanLin hK q

/-- For symmetric `K`, `gradient (stiffnessEnergy K) q = K.toEuclideanLin q`. -/
theorem gradient_stiffnessEnergy {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    (q : EuclideanSpace ℝ ι) : gradient (stiffnessEnergy K) q = K.toEuclideanLin q :=
  (hasGradientAt_stiffnessEnergy hK q).gradient

/-- Split potential energy `V(q) = (1 / 2) ⟪q, K q⟫_ℝ + V'(q)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitPotential (K : Matrix ι ι ℝ) (V' : EuclideanSpace ℝ ι → ℝ)
    (q : EuclideanSpace ℝ ι) : ℝ :=
  stiffnessEnergy K q + V' q

theorem splitPotential_def (K : Matrix ι ι ℝ) (V' : EuclideanSpace ℝ ι → ℝ)
    (q : EuclideanSpace ℝ ι) : splitPotential K V' q = stiffnessEnergy K q + V' q := rfl

/-- Non-negativity of `splitPotential K V'` when `K` is positive semi-definite and `V' ≥ 0`. -/
theorem splitPotential_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {V' : EuclideanSpace ℝ ι → ℝ} (hV' : ∀ q, 0 ≤ V' q) (q : EuclideanSpace ℝ ι) :
    0 ≤ splitPotential K V' q :=
  add_nonneg (stiffnessEnergy_nonneg hK q) (hV' q)

/-- Fréchet gradient of `splitPotential K V'` at `q` when `K.IsSymm` and `V'` is differentiable. -/
theorem hasGradientAt_splitPotential {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    {V' : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι} (hV' : DifferentiableAt ℝ V' q) :
    HasGradientAt (splitPotential K V') (K.toEuclideanLin q + gradient V' q) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((hasGradientAt_stiffnessEnergy hK q).hasFDerivAt.add
    hV'.hasGradientAt.hasFDerivAt).congr_fderiv (map_add _ _ _).symm

/-- `gradient (splitPotential K V') q = K.toEuclideanLin q + gradient V' q` when `K.IsSymm` and
`V'` is differentiable at `q`. -/
theorem gradient_splitPotential {K : Matrix ι ι ℝ} (hK : K.IsSymm)
    {V' : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι} (hV' : DifferentiableAt ℝ V' q) :
    gradient (splitPotential K V') q = K.toEuclideanLin q + gradient V' q :=
  (hasGradientAt_splitPotential hK hV').gradient

/-- Split quadratised Hamiltonian `H_split(p, q, ψ) = T(p) + (1 / 2) ⟪q, K q⟫_ℝ + (1 / 2) ψ²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def splitQuadHamiltonian (M K : Matrix ι ι ℝ) (p q : EuclideanSpace ℝ ι)
    (ψ : ℝ) : ℝ :=
  kineticEnergy M p + stiffnessEnergy K q + (1 / 2 : ℝ) * ψ ^ 2

theorem splitQuadHamiltonian_def (M K : Matrix ι ι ℝ) (p q : EuclideanSpace ℝ ι) (ψ : ℝ) :
    splitQuadHamiltonian M K p q ψ =
      kineticEnergy M p + stiffnessEnergy K q + (1 / 2 : ℝ) * ψ ^ 2 := rfl

@[simp] theorem splitQuadHamiltonian_neg_psi (M K : Matrix ι ι ℝ) (p q : EuclideanSpace ℝ ι)
    (ψ : ℝ) : splitQuadHamiltonian M K p q (-ψ) = splitQuadHamiltonian M K p q ψ := by
  simp [splitQuadHamiltonian_def]

/-- Non-negativity of `splitQuadHamiltonian M K p q ψ` when `M.PosDef` and `K.PosSemidef`. -/
theorem splitQuadHamiltonian_nonneg {M K : Matrix ι ι ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    (p q : EuclideanSpace ℝ ι) (ψ : ℝ) : 0 ≤ splitQuadHamiltonian M K p q ψ :=
  add_nonneg (add_nonneg (kineticEnergy_nonneg hM p) (stiffnessEnergy_nonneg hK q)) (by positivity)

/-- Compatibility `H_split(p, q, ψ(q)) = H(p, q)` for `V = splitPotential K V'` when `0 ≤ V' q`. -/
theorem splitQuadHamiltonian_quadPsi (M K : Matrix ι ι ℝ) {V' : EuclideanSpace ℝ ι → ℝ}
    (p : EuclideanSpace ℝ ι) {q : EuclideanSpace ℝ ι} (hV' : 0 ≤ V' q) :
    splitQuadHamiltonian M K p q (quadPsi V' q) = hamiltonian M (splitPotential K V') p q := by
  rw [splitQuadHamiltonian_def, hamiltonian_def, splitPotential_def, half_sq_quadPsi hV',
    add_assoc]

/-- Split quadratised trajectory system `q̇ = M⁻¹ p`, `ṗ = -K q - ψ g`, and `ψ̇ = ⟪g, M⁻¹ p⟫_ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsSplitQuadTrajectory (M K : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι)
    (ψ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
    HasDerivAt p (-K.toEuclideanLin (q t) - ψ t • g t) t ∧
    HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t

theorem isSplitQuadTrajectory_def (M K : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι)
    (ψ : ℝ → ℝ) :
    IsSplitQuadTrajectory M K g p q ψ =
      (∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (-K.toEuclideanLin (q t) - ψ t • g t) t ∧
        HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t) := rfl

@[simp] theorem isSplitQuadTrajectory_iff (M K : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι)
    (ψ : ℝ → ℝ) :
    IsSplitQuadTrajectory M K g p q ψ ↔
      ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (-K.toEuclideanLin (q t) - ψ t • g t) t ∧
        HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t := Iff.rfl

/-- Time derivative of `splitQuadHamiltonian` vanishes along any `IsSplitQuadTrajectory` for
symmetric `M` and `K` and arbitrary direction field `g`. -/
theorem hasDerivAt_splitQuadHamiltonian_zero {M K : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hK : K.IsSymm) {g p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ}
    (hTraj : IsSplitQuadTrajectory M K g p q ψ) (t : ℝ) :
    HasDerivAt (fun s ↦ splitQuadHamiltonian M K (p s) (q s) (ψ s)) 0 t := by
  have hT := hasDerivAt_comp_hasGradientAt (hasGradientAt_kineticEnergy hM (p t)) (hTraj t).2.1
  have hS := hasDerivAt_comp_hasGradientAt (hasGradientAt_stiffnessEnergy hK (q t)) (hTraj t).1
  have hΨ := hasDerivAt_half_sq (hTraj t).2.2
  refine ((hT.add hS).add hΨ).congr_deriv ?_
  rw [inner_sub_right, inner_neg_right, real_inner_smul_right,
    real_inner_comm (K.toEuclideanLin (q t)), real_inner_comm (g t)]; ring

/-- Exact conservation of `splitQuadHamiltonian` along any `IsSplitQuadTrajectory` when `M` and
`K` are symmetric. -/
theorem splitQuadHamiltonian_conserved {M K : Matrix ι ι ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    {g p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ} (hTraj : IsSplitQuadTrajectory M K g p q ψ)
    (t : ℝ) :
    splitQuadHamiltonian M K (p t) (q t) (ψ t) =
      splitQuadHamiltonian M K (p 0) (q 0) (ψ 0) :=
  eq_at_zero_of_hasDerivAt_zero (hasDerivAt_splitQuadHamiltonian_zero hM hK hTraj) t

/-- Bidirectional equivalence between `IsSplitQuadTrajectory` with `ψ 0 = quadPsi V' (q 0)` and
`IsHamiltonianTrajectory M (splitPotential K V') p q` when `K.IsSymm` and `V'` is differentiable
and strictly positive along `q`. -/
theorem isSplitQuadTrajectory_iff_isHamiltonianTrajectory (M : Matrix ι ι ℝ)
    {K : Matrix ι ι ℝ} (hK : K.IsSymm) {V' : EuclideanSpace ℝ ι → ℝ}
    {p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ}
    (hV'_diff : ∀ t : ℝ, DifferentiableAt ℝ V' (q t)) (hV'_pos : ∀ t : ℝ, 0 < V' (q t)) :
    (IsSplitQuadTrajectory M K (fun t ↦ quadGrad V' (q t)) p q ψ ∧ ψ 0 = quadPsi V' (q 0)) ↔
      (IsHamiltonianTrajectory M (splitPotential K V') p q ∧
        ∀ t : ℝ, ψ t = quadPsi V' (q t)) := by
  constructor
  · rintro ⟨hSplit, hψ0⟩
    have hψ_eq : ∀ t : ℝ, ψ t = quadPsi V' (q t) :=
      psi_eq_comp_of_hasDerivAt (fun s ↦ (hSplit s).1)
        (fun s ↦ hasGradientAt_quadPsi (hV'_diff s) (hV'_pos s)) (fun s ↦ (hSplit s).2.2) hψ0
    refine ⟨fun t ↦ ⟨(hSplit t).1, ?_⟩, hψ_eq⟩
    rw [gradient_splitPotential hK (hV'_diff t), neg_add_rev, add_comm,
      ← sub_eq_add_neg, ← quadPsi_smul_quadGrad (hV'_pos t), ← hψ_eq t]
    exact (hSplit t).2.1
  · rintro ⟨hHam, hψ_eq⟩
    have hψ_fun : ψ = fun s ↦ quadPsi V' (q s) := funext hψ_eq
    refine ⟨fun t ↦ ⟨(hHam t).1, ?_, ?_⟩, hψ_eq 0⟩
    · rw [hψ_eq t, quadPsi_smul_quadGrad (hV'_pos t), sub_eq_add_neg, ← neg_add_rev, add_comm,
        ← gradient_splitPotential hK (hV'_diff t)]
      exact (hHam t).2
    · rw [hψ_fun]
      exact hasDerivAt_comp_hasGradientAt (hasGradientAt_quadPsi (hV'_diff t) (hV'_pos t))
        (hHam t).1

end SplitPotential

/-! ### 4. Potential Energy Gauge Shift and Regularisation (Section 2.5) -/

section PotentialShift

section ShiftScalar

variable {ι : Type*}

/-- Constant gauge-shifted potential `V_ε(q) = V(q) + ε`. -/
@[expose, nolint defsWithUnderscore]
def shiftedPotential (V : EuclideanSpace ℝ ι → ℝ) (ε : ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  V q + ε

theorem shiftedPotential_def (V : EuclideanSpace ℝ ι → ℝ) (ε : ℝ) (q : EuclideanSpace ℝ ι) :
    shiftedPotential V ε q = V q + ε := rfl

@[simp] theorem shiftedPotential_zero (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) :
    shiftedPotential V 0 q = V q := add_zero (V q)

/-- Strict positivity `0 < shiftedPotential V ε q` for every state `q` when `V ≥ 0` and `0 < ε`. -/
theorem shiftedPotential_pos {V : EuclideanSpace ℝ ι → ℝ} (hV : ∀ q, 0 ≤ V q) {ε : ℝ}
    (hε : 0 < ε) (q : EuclideanSpace ℝ ι) : 0 < shiftedPotential V ε q :=
  add_pos_of_nonneg_of_pos (hV q) hε

end ShiftScalar

section ShiftGrad

variable {ι : Type*} [Fintype ι]

/-- Shifting a potential by a constant `ε` preserves `HasGradientAt`. -/
theorem hasGradientAt_shiftedPotential {V : EuclideanSpace ℝ ι → ℝ}
    {g q : EuclideanSpace ℝ ι} (hV : HasGradientAt V g q) (ε : ℝ) :
    HasGradientAt (shiftedPotential V ε) g q :=
  hV.hasFDerivAt.add_const ε

/-- Gauge invariance of the spatial gradient under a constant potential shift `V ↦ V + ε`. -/
@[simp] theorem gradient_shiftedPotential (V : EuclideanSpace ℝ ι → ℝ) (ε : ℝ)
    (q : EuclideanSpace ℝ ι) : gradient (shiftedPotential V ε) q = gradient V q := by
  unfold shiftedPotential gradient
  rw [fderiv_add_const]

end ShiftGrad

/-- Global differentiability of `quadPsi (shiftedPotential V ε)` when `V` is differentiable,
`V ≥ 0`, and `0 < ε`. -/
theorem differentiable_quadPsi_shiftedPotential {ι : Type*} [Finite ι]
    {V : EuclideanSpace ℝ ι → ℝ} (hV_diff : Differentiable ℝ V) (hV_nonneg : ∀ q, 0 ≤ V q)
    {ε : ℝ} (hε : 0 < ε) : Differentiable ℝ (quadPsi (shiftedPotential V ε)) := by
  cases nonempty_fintype ι
  exact fun q ↦ (hasGradientAt_quadPsi ((hV_diff q).add_const ε)
    (shiftedPotential_pos hV_nonneg hε q)).differentiableAt

section ShiftDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shifting the potential by `ε` shifts the Hamiltonian by `+ ε`. -/
@[simp] theorem hamiltonian_shiftedPotential (M : Matrix ι ι ℝ) (V : EuclideanSpace ℝ ι → ℝ)
    (ε : ℝ) (p q : EuclideanSpace ℝ ι) :
    hamiltonian M (shiftedPotential V ε) p q = hamiltonian M V p q + ε := by
  simp only [hamiltonian_def, shiftedPotential_def, add_assoc]

/-- Gauge invariance of Hamilton's equations under any constant potential shift `ε : ℝ`. -/
theorem isHamiltonianTrajectory_shiftedPotential_iff (M : Matrix ι ι ℝ)
    (V : EuclideanSpace ℝ ι → ℝ) (ε : ℝ) (p q : ℝ → EuclideanSpace ℝ ι) :
    IsHamiltonianTrajectory M (shiftedPotential V ε) p q ↔ IsHamiltonianTrajectory M V p q := by
  simp only [isHamiltonianTrajectory_iff, gradient_shiftedPotential]

/-- Global equivalence between Hamilton's equations for a non-negative potential `V ≥ 0` and the
regularized quadratised trajectory system for `shiftedPotential V ε` (`ε > 0`), without requiring
strict positivity `0 < V(q(t))` of the unshifted potential. -/
theorem isQuadTrajectory_shiftedPotential_iff_isHamiltonianTrajectory (M : Matrix ι ι ℝ)
    {V : EuclideanSpace ℝ ι → ℝ} {ε : ℝ} {p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ}
    (hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V (q t)) (hV_nonneg : ∀ q, 0 ≤ V q) (hε : 0 < ε) :
    (IsQuadTrajectory M (fun t ↦ quadGrad (shiftedPotential V ε) (q t)) p q ψ ∧
        ψ 0 = quadPsi (shiftedPotential V ε) (q 0)) ↔
      (IsHamiltonianTrajectory M V p q ∧
        ∀ t : ℝ, ψ t = quadPsi (shiftedPotential V ε) (q t)) := by
  rw [← isHamiltonianTrajectory_shiftedPotential_iff M V ε p q]
  exact isQuadTrajectory_iff_isHamiltonianTrajectory M
    (fun t ↦ (hV_diff t).add_const ε) (fun t ↦ shiftedPotential_pos hV_nonneg hε (q t))

end ShiftDynamics

end PotentialShift

/-! ### 5. Non-positive Potential Quadratisation (Section 5 Remark) -/

section NonPositiveQuadratisation

section NegQuadScalar

variable {ι : Type*}

/-- Auxiliary quadratised scalar field `ψ(q) = √(-2 V(q))` for a non-positive potential `V ≤ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def negQuadPsi (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (-2 * V q)

theorem negQuadPsi_def (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) :
    negQuadPsi V q = Real.sqrt (-2 * V q) := rfl

@[simp] theorem negQuadPsi_nonneg (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) :
    0 ≤ negQuadPsi V q := Real.sqrt_nonneg _

/-- Negative-sign potential recovery `-(1 / 2) ψ(q)² = V(q)` whenever `V q ≤ 0`. -/
theorem neg_half_sq_negQuadPsi {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι}
    (hV : V q ≤ 0) : -(1 / 2 : ℝ) * negQuadPsi V q ^ 2 = V q := by
  rw [negQuadPsi_def, Real.sq_sqrt (by linarith)]; ring

end NegQuadScalar

section NegQuadGrad

variable {ι : Type*} [Fintype ι]

/-- Auxiliary gradient direction field `g(q) = -(1 / √(-2 V(q))) • ∇V(q)` of `negQuadPsi V`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def negQuadGrad (V : EuclideanSpace ℝ ι → ℝ)
    (q : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -(1 / Real.sqrt (-2 * V q)) • gradient V q

theorem negQuadGrad_def (V : EuclideanSpace ℝ ι → ℝ) (q : EuclideanSpace ℝ ι) :
    negQuadGrad V q = -(1 / Real.sqrt (-2 * V q)) • gradient V q := rfl

/-- Factorization identity `ψ(q) • g(q) = -∇V(q)` at any state `q` with `V q < 0`. -/
theorem negQuadPsi_smul_negQuadGrad {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι}
    (hV : V q < 0) : negQuadPsi V q • negQuadGrad V q = -gradient V q := by
  rw [negQuadPsi_def, negQuadGrad_def, smul_smul]
  have hne : Real.sqrt (-2 * V q) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmul : Real.sqrt (-2 * V q) * -(1 / Real.sqrt (-2 * V q)) = -1 := by
    rw [mul_neg, mul_one_div, div_self hne]
  rw [hmul, neg_one_smul]

/-- Chain-rule Fréchet gradient of `negQuadPsi V` when `V` is differentiable at `q` and
`V q < 0`. -/
theorem hasGradientAt_negQuadPsi {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι}
    (hV_diff : DifferentiableAt ℝ V q) (hV_neg : V q < 0) :
    HasGradientAt (negQuadPsi V) (negQuadGrad V q) q := by
  have hne : -2 * V q ≠ 0 := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) (V q) := by
    simpa using (hasDerivAt_id (V q)).const_mul (-2 : ℝ)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (-2 * x))
      (-(1 / Real.sqrt (-2 * V q))) (V q) := by
    refine (hlin.sqrt hne).congr_deriv ?_
    have hsq_ne : Real.sqrt (-2 * V q) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hsq_ne]
  exact hsqrt.comp_hasGradientAt hV_diff.hasGradientAt

/-- `gradient (negQuadPsi V) q = negQuadGrad V q` when `V` is differentiable at `q` and
`V q < 0`. -/
theorem gradient_negQuadPsi {V : EuclideanSpace ℝ ι → ℝ} {q : EuclideanSpace ℝ ι}
    (hV_diff : DifferentiableAt ℝ V q) (hV_neg : V q < 0) :
    gradient (negQuadPsi V) q = negQuadGrad V q :=
  (hasGradientAt_negQuadPsi hV_diff hV_neg).gradient

end NegQuadGrad

section NegQuadDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negative-sign quadratised Hamiltonian `H_neg(p, ψ) = T(p) - (1 / 2) ψ²`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def negQuadHamiltonian (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) (ψ : ℝ) : ℝ :=
  kineticEnergy M p - (1 / 2 : ℝ) * ψ ^ 2

theorem negQuadHamiltonian_def (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) (ψ : ℝ) :
    negQuadHamiltonian M p ψ = kineticEnergy M p - (1 / 2 : ℝ) * ψ ^ 2 := rfl

@[simp] theorem negQuadHamiltonian_neg_right (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) (ψ : ℝ) :
    negQuadHamiltonian M p (-ψ) = negQuadHamiltonian M p ψ := by simp [negQuadHamiltonian_def]

/-- Compatibility `H_neg(p, ψ(q)) = H(p, q)` when `V q ≤ 0`. -/
theorem negQuadHamiltonian_negQuadPsi (M : Matrix ι ι ℝ) {V : EuclideanSpace ℝ ι → ℝ}
    (p : EuclideanSpace ℝ ι) {q : EuclideanSpace ℝ ι} (hV : V q ≤ 0) :
    negQuadHamiltonian M p (negQuadPsi V q) = hamiltonian M V p q := by
  have hrec := neg_half_sq_negQuadPsi hV
  rw [negQuadHamiltonian_def, hamiltonian_def]; linarith

/-- Quadratised trajectory system `q̇ = M⁻¹ p`, `ṗ = ψ g`, and `ψ̇ = ⟪g, M⁻¹ p⟫_ℝ` for
non-positive potentials `V = -(1 / 2) ψ²`. -/
@[expose, nolint defsWithUnderscore]
def IsNegQuadTrajectory (M : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι) (ψ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
    HasDerivAt p (ψ t • g t) t ∧ HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t

theorem isNegQuadTrajectory_def (M : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι)
    (ψ : ℝ → ℝ) :
    IsNegQuadTrajectory M g p q ψ =
      (∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (ψ t • g t) t ∧ HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t) := rfl

@[simp] theorem isNegQuadTrajectory_iff (M : Matrix ι ι ℝ) (g p q : ℝ → EuclideanSpace ℝ ι)
    (ψ : ℝ → ℝ) :
    IsNegQuadTrajectory M g p q ψ ↔
      ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t ∧
        HasDerivAt p (ψ t • g t) t ∧ HasDerivAt ψ ⟪g t, M⁻¹.toEuclideanLin (p t)⟫_ℝ t := Iff.rfl

/-- Time derivative of `negQuadHamiltonian` vanishes along any `IsNegQuadTrajectory` for
symmetric `M` and arbitrary direction field `g`. -/
theorem hasDerivAt_negQuadHamiltonian_zero {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {g p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ} (hTraj : IsNegQuadTrajectory M g p q ψ)
    (t : ℝ) : HasDerivAt (fun s ↦ negQuadHamiltonian M (p s) (ψ s)) 0 t := by
  have hT := hasDerivAt_comp_hasGradientAt (hasGradientAt_kineticEnergy hM (p t)) (hTraj t).2.1
  have hΨ := hasDerivAt_half_sq (hTraj t).2.2
  refine (hT.sub hΨ).congr_deriv ?_
  rw [real_inner_smul_right, real_inner_comm (g t)]; ring

/-- Exact conservation of `negQuadHamiltonian` along any `IsNegQuadTrajectory` when `M.IsSymm`. -/
theorem negQuadHamiltonian_conserved {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    {g p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ} (hTraj : IsNegQuadTrajectory M g p q ψ)
    (t : ℝ) : negQuadHamiltonian M (p t) (ψ t) = negQuadHamiltonian M (p 0) (ψ 0) :=
  eq_at_zero_of_hasDerivAt_zero (hasDerivAt_negQuadHamiltonian_zero hM hTraj) t

/-- Bidirectional equivalence between `IsNegQuadTrajectory` with `ψ 0 = negQuadPsi V (q 0)` and
`IsHamiltonianTrajectory M V p q` when `V` is differentiable and strictly negative along `q`. -/
theorem isNegQuadTrajectory_iff_isHamiltonianTrajectory (M : Matrix ι ι ℝ)
    {V : EuclideanSpace ℝ ι → ℝ} {p q : ℝ → EuclideanSpace ℝ ι} {ψ : ℝ → ℝ}
    (hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V (q t)) (hV_neg : ∀ t : ℝ, V (q t) < 0) :
    (IsNegQuadTrajectory M (fun t ↦ negQuadGrad V (q t)) p q ψ ∧ ψ 0 = negQuadPsi V (q 0)) ↔
      (IsHamiltonianTrajectory M V p q ∧ ∀ t : ℝ, ψ t = negQuadPsi V (q t)) := by
  constructor
  · rintro ⟨hNeg, hψ0⟩
    have hψ_eq : ∀ t : ℝ, ψ t = negQuadPsi V (q t) :=
      psi_eq_comp_of_hasDerivAt (fun s ↦ (hNeg s).1)
        (fun s ↦ hasGradientAt_negQuadPsi (hV_diff s) (hV_neg s)) (fun s ↦ (hNeg s).2.2) hψ0
    refine ⟨fun t ↦ ⟨(hNeg t).1, ?_⟩, hψ_eq⟩
    have hp := (hNeg t).2.1
    rwa [hψ_eq t, negQuadPsi_smul_negQuadGrad (hV_neg t)] at hp
  · rintro ⟨hHam, hψ_eq⟩
    have hψ_fun : ψ = fun s ↦ negQuadPsi V (q s) := funext hψ_eq
    refine ⟨fun t ↦ ⟨(hHam t).1, ?_, ?_⟩, hψ_eq 0⟩
    · rw [hψ_eq t, negQuadPsi_smul_negQuadGrad (hV_neg t)]; exact (hHam t).2
    · rw [hψ_fun]
      exact hasDerivAt_comp_hasGradientAt (hasGradientAt_negQuadPsi (hV_diff t) (hV_neg t))
        (hHam t).1

end NegQuadDynamics

end NonPositiveQuadratisation

/-! ### 6. Simulation Error Metrics (Section 4) -/

section ErrorMetrics

/-- Relative energy deviation error `(HCur - HInit) / HInit` measuring numerical conservation of
the initial energy `HInit`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def relativeEnergyError (HInit HCur : ℝ) : ℝ := (HCur - HInit) / HInit

theorem relativeEnergyError_def (HInit HCur : ℝ) :
    relativeEnergyError HInit HCur = (HCur - HInit) / HInit := rfl

@[simp] theorem relativeEnergyError_self (HInit : ℝ) :
    relativeEnergyError HInit HInit = 0 := by simp [relativeEnergyError_def]

/-- When `HCur = HInit`, the relative energy error vanishes. -/
theorem relativeEnergyError_eq_zero_of_eq {HInit HCur : ℝ} (h : HCur = HInit) :
    relativeEnergyError HInit HCur = 0 := by simp [h]

/-- For `HInit ≠ 0`, `relativeEnergyError HInit HCur = 0` holds iff `HCur = HInit`. -/
theorem relativeEnergyError_eq_zero_iff {HInit HCur : ℝ} (hH : HInit ≠ 0) :
    relativeEnergyError HInit HCur = 0 ↔ HCur = HInit := by
  rw [relativeEnergyError_def, div_eq_zero_iff, sub_eq_zero]; exact or_iff_left hH

section TrajectoryErrors

variable {ι : Type*} [Fintype ι]

/-- Time-step-weighted discrete `L²` trajectory error `√(∑ n, k * ‖q n - qRef n‖²)` over `T`
sampled instants with step size `k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteTimeL2Error (k : ℝ) {T : ℕ}
    (q qRef : Fin T → EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (∑ n : Fin T, k * ‖q n - qRef n‖ ^ 2)

theorem discreteTimeL2Error_def (k : ℝ) {T : ℕ} (q qRef : Fin T → EuclideanSpace ℝ ι) :
    discreteTimeL2Error k q qRef = Real.sqrt (∑ n : Fin T, k * ‖q n - qRef n‖ ^ 2) := rfl

@[simp] theorem discreteTimeL2Error_self (k : ℝ) {T : ℕ} (q : Fin T → EuclideanSpace ℝ ι) :
    discreteTimeL2Error k q q = 0 := by simp [discreteTimeL2Error_def]

@[simp] theorem discreteTimeL2Error_nonneg (k : ℝ) {T : ℕ}
    (q qRef : Fin T → EuclideanSpace ℝ ι) : 0 ≤ discreteTimeL2Error k q qRef :=
  Real.sqrt_nonneg _

/-- Normalized relative discrete `ℓ²` trajectory error
`√(∑ n, ‖q n - qRef n‖²) / √(∑ n, ‖qRef n‖²)` over `T` sampled instants. -/
@[expose, nolint defsWithUnderscore]
noncomputable def discreteL2Error {T : ℕ} (q qRef : Fin T → EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (∑ n : Fin T, ‖q n - qRef n‖ ^ 2) / Real.sqrt (∑ n : Fin T, ‖qRef n‖ ^ 2)

theorem discreteL2Error_def {T : ℕ} (q qRef : Fin T → EuclideanSpace ℝ ι) :
    discreteL2Error q qRef =
      Real.sqrt (∑ n : Fin T, ‖q n - qRef n‖ ^ 2) / Real.sqrt (∑ n : Fin T, ‖qRef n‖ ^ 2) := rfl

@[simp] theorem discreteL2Error_self {T : ℕ} (q : Fin T → EuclideanSpace ℝ ι) :
    discreteL2Error q q = 0 := by simp [discreteL2Error_def]

@[simp] theorem discreteL2Error_nonneg {T : ℕ} (q qRef : Fin T → EuclideanSpace ℝ ι) :
    0 ≤ discreteL2Error q qRef := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end TrajectoryErrors

end ErrorMetrics

/-! ### 7. Concrete Coupled Oscillator Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private def coupledStiffness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

private lemma coupledStiffness_quad (c : Fin 2 → ℝ) :
    dotProduct c (coupledStiffness *ᵥ c) = c 0 ^ 2 + c 1 ^ 2 + (c 0 - c 1) ^ 2 := by
  simp [coupledStiffness, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private lemma isSymm_coupledStiffness : coupledStiffness.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [coupledStiffness, eq_comm]

private lemma posDef_coupledStiffness : coupledStiffness.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_coupledStiffness) fun c hc ↦ ?_
  rw [star_trivial, coupledStiffness_quad]
  have hne : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hc (funext fun i ↦ by fin_cases i; exacts [h.1, h.2])
  rcases hne with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (c 1), sq_nonneg (c 0 - c 1)]
  · linarith [sq_pos_of_ne_zero h1, sq_nonneg (c 0), sq_nonneg (c 0 - c 1)]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: a genuinely coupled two-mass harmonic
oscillator (`K 0 1 = -1 ≠ 0`) whose in-phase normal-mode trajectory `q(t) = (cos t, cos t)`,
`p(t) = (-sin t, -sin t)` crosses `q(π / 2) = 0` and simultaneously satisfies
`IsHamiltonianTrajectory`, `IsSecondOrderTrajectory`, regularized `IsQuadTrajectory`,
`IsSplitQuadTrajectory`, and radial unboundedness of `V`. -/
theorem exists_coupledOscillator_fin_two_witness :
    ∃ (M K K₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (V V' : EuclideanSpace ℝ (Fin 2) → ℝ)
      (p q : ℝ → EuclideanSpace ℝ (Fin 2))
      (ψReg ψSplit : ℝ → ℝ),
      M.PosDef ∧ K.PosDef ∧ K₀.PosDef ∧ K 0 1 ≠ 0 ∧
      (∀ x, 0 ≤ V x) ∧
      Filter.Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
      q 0 ≠ 0 ∧ V (q (Real.pi / 2)) = 0 ∧
      IsHamiltonianTrajectory M V p q ∧
      IsSecondOrderTrajectory M V (p 0) q ∧
      IsQuadTrajectory M (fun t ↦ quadGrad (shiftedPotential V 1) (q t)) p q ψReg ∧
      (splitPotential K₀ V' = shiftedPotential V 1) ∧
      IsSplitQuadTrajectory M K₀ (fun t ↦ quadGrad V' (q t)) p q ψSplit := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := coupledStiffness
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := stiffnessEnergy K
  let V' : EuclideanSpace ℝ (Fin 2) → ℝ := shiftedPotential (stiffnessEnergy K') 1
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • v₁
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-Real.sin t) • v₁
  let ψReg : ℝ → ℝ := fun t ↦ quadPsi (shiftedPotential V 1) (q t)
  let ψSplit : ℝ → ℝ := fun t ↦ quadPsi V' (q t)
  have hM : M.PosDef := Matrix.PosDef.one
  have hK : K.PosDef := posDef_coupledStiffness
  have hK0 : K₀.PosDef := Matrix.PosDef.one
  have hK'_symm : K'.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [K', eq_comm]
  have hK'_psd : K'.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hK'_symm) fun c ↦ ?_
    rw [star_trivial]
    have hq : dotProduct c (K' *ᵥ c) = (c 0 - c 1) ^ 2 := by
      simp [K', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]; exact sq_nonneg _
  have hV_nonneg : ∀ x, 0 ≤ V x := stiffnessEnergy_nonneg hK.posSemidef
  have hV_lower : ∀ x : EuclideanSpace ℝ (Fin 2), (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ V x := by
    intro x
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ stiffnessEnergy coupledStiffness x
    rw [stiffnessEnergy_eq_dotProduct, coupledStiffness_quad, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    have hdiff : 0 ≤ (x.ofLp 0 - x.ofLp 1) ^ 2 := sq_nonneg _
    change (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤
      (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + (x.ofLp 0 - x.ofLp 1) ^ 2)
    linarith
  have hV_rad : Filter.Tendsto V
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) Filter.atTop :=
    Filter.tendsto_atTop_mono hV_lower
      (Filter.Tendsto.const_mul_atTop (by norm_num)
        ((Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cobounded_atTop))
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (M⁻¹.toEuclideanLin (p t)) t := by
    intro t
    have hInv : M⁻¹.toEuclideanLin (p t) = (-Real.sin t) • v₁ := by ext i; simp [M, p, v₁]
    rw [hInv]
    exact (Real.hasDerivAt_cos t).smul_const v₁
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (-gradient V (q t)) t := by
    intro t
    have hgrad : -gradient V (q t) = (-Real.cos t) • v₁ := by
      change -gradient (stiffnessEnergy coupledStiffness) (q t) = _
      rw [gradient_stiffnessEnergy isSymm_coupledStiffness]; ext i
      fin_cases i <;>
        simp [coupledStiffness, q, v₁, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] <;> ring
    rw [hgrad]
    exact ((Real.hasDerivAt_sin t).neg).smul_const v₁
  have hHam : IsHamiltonianTrajectory M V p q := fun t ↦ ⟨hq_deriv t, hp_deriv t⟩
  have hSec : IsSecondOrderTrajectory M V (p 0) q :=
    ((PosDef.isHamiltonianTrajectory_iff_isSecondOrderTrajectory hM V (p 0) p q).mp ⟨hHam, rfl⟩).1
  have hV_diff : ∀ t : ℝ, DifferentiableAt ℝ V (q t) := fun t ↦
    (hasGradientAt_stiffnessEnergy isSymm_coupledStiffness (q t)).differentiableAt
  have hQuad : IsQuadTrajectory M (fun t ↦ quadGrad (shiftedPotential V 1) (q t)) p q ψReg :=
    ((isQuadTrajectory_shiftedPotential_iff_isHamiltonianTrajectory M hV_diff hV_nonneg
      zero_lt_one).mpr ⟨hHam, fun _ ↦ rfl⟩).1
  have hK_split : K₀ + K' = K := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₀, K', K, coupledStiffness] <;> norm_num
  have hSplit_eq : splitPotential K₀ V' = shiftedPotential V 1 := by
    funext x
    rw [splitPotential_def, shiftedPotential_def]
    change stiffnessEnergy K₀ x + (stiffnessEnergy K' x + 1) = stiffnessEnergy K x + 1
    rw [← hK_split, stiffnessEnergy_eq_dotProduct, stiffnessEnergy_eq_dotProduct,
      stiffnessEnergy_eq_dotProduct, Matrix.add_mulVec, dotProduct_add]
    ring
  have hHam_split : IsHamiltonianTrajectory M (splitPotential K₀ V') p q := by
    rw [hSplit_eq]; exact (isHamiltonianTrajectory_shiftedPotential_iff M V 1 p q).mpr hHam
  have hV'_diff : ∀ t : ℝ, DifferentiableAt ℝ V' (q t) := fun t ↦
    (hasGradientAt_stiffnessEnergy hK'_symm (q t)).differentiableAt.add_const 1
  have hV'_pos : ∀ t : ℝ, 0 < V' (q t) :=
    fun t ↦ shiftedPotential_pos (stiffnessEnergy_nonneg hK'_psd) zero_lt_one (q t)
  have hSplitQuad : IsSplitQuadTrajectory M K₀ (fun t ↦ quadGrad V' (q t)) p q ψSplit :=
    ((isSplitQuadTrajectory_iff_isHamiltonianTrajectory M hK0.isHermitian.isSymm hV'_diff
      hV'_pos).mpr ⟨hHam_split, fun _ ↦ rfl⟩).1
  have hq0_ne : q 0 ≠ 0 := by
    intro h0; have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [q, v₁] at hcoord
  have hVq_pi2 : V (q (Real.pi / 2)) = 0 := by
    have hq_zero : q (Real.pi / 2) = 0 := by simp [q, Real.cos_pi_div_two]
    rw [hq_zero]; exact stiffnessEnergy_zero K
  refine ⟨M, K, K₀, V, V', p, q, ψReg, ψSplit, hM, hK, hK0, ?_, hV_nonneg, hV_rad, hq0_ne,
    hVq_pi2, hHam, hSec, hQuad, hSplit_eq, hSplitQuad⟩
  simp [K, coupledStiffness]

end Witness

end Papers.arxiv_2206_12391
