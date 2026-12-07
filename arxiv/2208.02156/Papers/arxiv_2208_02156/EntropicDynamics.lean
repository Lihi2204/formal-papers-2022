module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Ariel Caticha, "Entropic Dynamics and Quantum \"Measurement\"", arXiv:2208.02156 (v1),
   https://arxiv.org/abs/2208.02156. Original paper copyright (c) 2022 Ariel Caticha, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2208_02156.ConfigSpaceCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropic Dynamics on Configuration Space (`arXiv:2208.02156`, Section 2)

This module formalizes the dynamical equations, symplectic structure, and variational Hamiltonian
formulation of Section 2 of Ariel Caticha, *Entropic Dynamics and Quantum "Measurement"*
(`arXiv:2208.02156v1`); the Madelung transformation, Schrödinger equations, and Hilbert-space Dirac
bridge (`Eqs. (4)–(7)`) are formalized in `Papers.arxiv_2208_02156.MadelungSchrodinger`:

1. **Inverse mass tensor, drift velocity, and continuity equation (`Eq. (1)`)**:
   `invMassVec`, `driftVelocity` ($v^A = m^{AB}\partial_B\phi$), `probCurrent` ($\rho v^A$),
   `IsContinuitySolution`, and `isContinuitySolution_iff_expand`.
2. **Symplectic structure and epistemic Hamilton equations (`Eqs. (2)–(3)`)**:
   `HasFunctionalDeriv`, `IsEpistemicHamiltonSolution`,
   `epistemicHamiltonian`, `quantumPotential`, `hasFunctionalDeriv_epistemicHamiltonian_phi`,
   and `hasFunctionalDeriv_epistemicHamiltonian_rho`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 167–237):
- Equation (1) (lines 203–204): `invMassVec`, `driftVelocity`, `probCurrent`,
  `IsContinuitySolution`, `isContinuitySolution_iff_expand`.
- Equation (2) (line 214): `HasFunctionalDeriv`, `hasFunctionalDeriv_epistemicHamiltonian_phi`.
- Equation (3) (lines 234–235): `epistemicHamiltonian`,
  `quantumPotential`, `IsEpistemicHamiltonSolution`,
  `hasFunctionalDeriv_epistemicHamiltonian_rho`.

## Formalization notes

None in Section 2.
-/

public section

open MeasureTheory Complex Filter Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2208_02156

section ContinuityAndHamilton

/-- Inverse mass tensor action $v \mapsto m^{AB} v_B$, dividing each particle's spatial coordinates
by its mass $m_n$ (`main.tex:204–208`). -/
@[expose]
noncomputable def invMassVec {N : ℕ} (m : Fin N → ℝ) (v : ConfigSpace N) : ConfigSpace N :=
  WithLp.toLp 2 (fun n ↦ (m n)⁻¹ • v n)

/-- Definitional expansion of `invMassVec`. -/
lemma invMassVec_def {N : ℕ} (m : Fin N → ℝ) (v : ConfigSpace N) :
    invMassVec m v = WithLp.toLp 2 (fun n ↦ (m n)⁻¹ • v n) :=
  rfl

/-- Coordinate evaluation of `invMassVec`. -/
@[simp, grind =]
lemma invMassVec_apply {N : ℕ} (m : Fin N → ℝ) (v : ConfigSpace N) (n : Fin N) (a : Fin 3) :
    (invMassVec m v) n a = (m n)⁻¹ * v n a :=
  rfl

/-- The Entropic Dynamics drift velocity field $v^A(x) = m^{AB} \partial_B \phi(x)$
(`Eq. (1)`, `main.tex:204`). -/
@[expose]
noncomputable def driftVelocity {N : ℕ} (m : Fin N → ℝ) (φ : ConfigSpace N → ℝ)
    (x : ConfigSpace N) : ConfigSpace N :=
  WithLp.toLp 2 (fun n ↦ (m n)⁻¹ • particleGrad φ n x)

/-- Definitional expansion of `driftVelocity`. -/
lemma driftVelocity_def {N : ℕ} (m : Fin N → ℝ) (φ : ConfigSpace N → ℝ) (x : ConfigSpace N) :
    driftVelocity m φ x = WithLp.toLp 2 (fun n ↦ (m n)⁻¹ • particleGrad φ n x) :=
  rfl

/-- Coordinate evaluation of `driftVelocity`: $v^{(n,a)}(x) = m_n^{-1} \partial_{(n,a)} \phi(x)$. -/
@[simp, grind =]
lemma driftVelocity_apply {N : ℕ} (m : Fin N → ℝ) (φ : ConfigSpace N → ℝ)
    (x : ConfigSpace N) (n : Fin N) (a : Fin 3) :
    driftVelocity m φ x n a = (m n)⁻¹ * partialDeriv φ n a x :=
  rfl

/-- The configuration-space probability current $J^A(x) = \rho(x) v^A(x)$ (`Eq. (1)`,
`main.tex:203–204`). -/
@[expose]
noncomputable def probCurrent {N : ℕ} (m : Fin N → ℝ) (ρ φ : ConfigSpace N → ℝ)
    (x : ConfigSpace N) : ConfigSpace N :=
  ρ x • driftVelocity m φ x

/-- Definitional expansion of `probCurrent`. -/
lemma probCurrent_def {N : ℕ} (m : Fin N → ℝ) (ρ φ : ConfigSpace N → ℝ) (x : ConfigSpace N) :
    probCurrent m ρ φ x = ρ x • driftVelocity m φ x :=
  rfl

/-- Coordinate evaluation of `probCurrent`:
$J^{(n,a)}(x) = \rho(x) m_n^{-1} \partial_{(n,a)}\phi(x)$. -/
@[simp, grind =]
lemma probCurrent_apply {N : ℕ} (m : Fin N → ℝ) (ρ φ : ConfigSpace N → ℝ)
    (x : ConfigSpace N) (n : Fin N) (a : Fin 3) :
    probCurrent m ρ φ x n a = ρ x * ((m n)⁻¹ * partialDeriv φ n a x) :=
  rfl

/-- **Continuity equation** (`Eq. (1)`, `main.tex:203–204`):
$\partial_t \rho_t(x) = -\partial_A (\rho_t v^A)$ where $v^A = m^{AB}\partial_B\phi$. -/
@[expose]
def IsContinuitySolution {N : ℕ} (m : Fin N → ℝ) (ρ φ : ℝ → ConfigSpace N → ℝ)
    (t : ℝ) (x : ConfigSpace N) : Prop :=
  deriv (fun s ↦ ρ s x) t = - configDiv (probCurrent m (ρ t) (φ t)) x

/-- Unfolding characterization of `IsContinuitySolution`. -/
@[simp, grind =]
lemma isContinuitySolution_iff {N : ℕ} (m : Fin N → ℝ) (ρ φ : ℝ → ConfigSpace N → ℝ)
    (t : ℝ) (x : ConfigSpace N) :
    IsContinuitySolution m ρ φ t x ↔
      deriv (fun s ↦ ρ s x) t = - configDiv (probCurrent m (ρ t) (φ t)) x :=
  Iff.rfl

private lemma partialDeriv_coord_eval {N : ℕ} {J : ConfigSpace N → ConfigSpace N}
    {x : ConfigSpace N} (hJ : DifferentiableAt ℝ J x) (n : Fin N) (a : Fin 3) :
    (partialDeriv J n a x) n a = partialDeriv (fun y ↦ J y n a) n a x := by
  let proj : ConfigSpace N →L[ℝ] ℝ :=
    { toFun := fun v ↦ v n a
      map_add' := fun u v ↦ rfl
      map_smul' := fun c u ↦ rfl
      cont := by fun_prop }
  have hcomp := (proj.hasFDerivAt.comp x hJ.hasFDerivAt).fderiv
  simp only [partialDeriv_def]
  change proj (fderiv ℝ J x (coordVec N n a)) = fderiv ℝ (proj ∘ J) x (coordVec N n a)
  rw [hcomp, ContinuousLinearMap.comp_apply]

/-- Expanded Madelung form of the continuity equation (`Eq. (1)`): when $\rho_t$ is differentiable
at $x$ and $\phi_t$ is twice differentiable at $x$, the divergence $-\partial_A(\rho_t v^A)$ expands
as $-\sum_{n=1}^N m_n^{-1}\bigl(\langle \nabla_n\rho_t, \nabla_n\phi_t\rangle +
\rho_t\nabla_n^2\phi_t\bigr)$. -/
theorem isContinuitySolution_iff_expand {N : ℕ} (m : Fin N → ℝ) (ρ φ : ℝ → ConfigSpace N → ℝ)
    {t : ℝ} {x : ConfigSpace N}
    (hρ : DifferentiableAt ℝ (ρ t) x)
    (hφ : ∀ n a, DifferentiableAt ℝ (fun y ↦ partialDeriv (φ t) n a y) x)
    (hJ : DifferentiableAt ℝ (probCurrent m (ρ t) (φ t)) x) :
    IsContinuitySolution m ρ φ t x ↔
      deriv (fun s ↦ ρ s x) t =
        - ∑ n : Fin N, (m n)⁻¹ *
          (⟪particleGrad (ρ t) n x, particleGrad (φ t) n x⟫_ℝ +
            ρ t x * particleLaplacian (φ t) n x) := by
  rw [isContinuitySolution_iff, configDiv_def]
  refine iff_of_eq (congrArg (Eq _) ?_)
  rw [neg_inj]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_particleGrad, particleLaplacian_def, mul_add]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partialDeriv_coord_eval hJ n a]
  have hprod : partialDeriv (fun y ↦ ρ t y * ((m n)⁻¹ * partialDeriv (φ t) n a y)) n a x =
      partialDeriv (ρ t) n a x * ((m n)⁻¹ * partialDeriv (φ t) n a x) +
        ρ t x * ((m n)⁻¹ * partialDeriv (fun y ↦ partialDeriv (φ t) n a y) n a x) := by
    have hsm : (fun y ↦ (m n)⁻¹ * partialDeriv (φ t) n a y) =
        fun y ↦ (m n)⁻¹ • partialDeriv (φ t) n a y := rfl
    rw [partialDeriv_mul hρ ((hφ n a).const_mul (m n)⁻¹) n a, hsm,
      partialDeriv_const_smul (m n)⁻¹ (hφ n a) n a, smul_eq_mul]
  simpa [probCurrent_apply] using hprod.trans (by ring)

/-- Gateaux variational functional derivative $g = \delta F / \delta u$ of a functional
$F : (\mathrm{ConfigSpace}(N) \to \mathbb{R}) \to \mathbb{R}$ at $u$, tested against all
compactly supported $C^2$ variations $\eta \in C_c^2(\mathrm{ConfigSpace}(N), \mathbb{R})$
with $g \eta \in L^1$. -/
@[expose]
def HasFunctionalDeriv {N : ℕ} (F : (ConfigSpace N → ℝ) → ℝ)
    (u g : ConfigSpace N → ℝ) : Prop :=
  ∀ η : ConfigSpace N → ℝ, HasCompactSupport η → ContDiff ℝ 2 η →
    Integrable (fun x ↦ g x * η x) ∧
      HasDerivAt (fun ε : ℝ ↦ F (fun x ↦ u x + ε * η x)) (∫ x, g x * η x) 0

/-- Unfolding characterization of `HasFunctionalDeriv`. -/
@[simp, grind =]
lemma hasFunctionalDeriv_iff {N : ℕ} (F : (ConfigSpace N → ℝ) → ℝ)
    (u g : ConfigSpace N → ℝ) :
    HasFunctionalDeriv F u g ↔
      ∀ η : ConfigSpace N → ℝ, HasCompactSupport η → ContDiff ℝ 2 η →
        Integrable (fun x ↦ g x * η x) ∧
          HasDerivAt (fun ε : ℝ ↦ F (fun x ↦ u x + ε * η x)) (∫ x, g x * η x) 0 :=
  Iff.rfl

/-- **Epistemic Hamilton equations** (`Eq. (3)`, `main.tex:234–235`):
$\partial_t \rho(x) = \delta \tilde{H} / \delta \phi(x)$ and
$\partial_t \phi(x) = -\delta \tilde{H} / \delta \rho(x)$. -/
@[expose]
def IsEpistemicHamiltonSolution {N : ℕ}
    (H : (ConfigSpace N → ℝ) → (ConfigSpace N → ℝ) → ℝ)
    (ρ φ : ℝ → ConfigSpace N → ℝ) (t : ℝ) : Prop :=
  HasFunctionalDeriv (H (ρ t)) (φ t) (fun x ↦ deriv (fun s ↦ ρ s x) t) ∧
    HasFunctionalDeriv (fun r ↦ H r (φ t)) (ρ t) (fun x ↦ - deriv (fun s ↦ φ s x) t)

/-- Unfolding characterization of `IsEpistemicHamiltonSolution`. -/
@[simp, grind =]
lemma isEpistemicHamiltonSolution_iff {N : ℕ}
    (H : (ConfigSpace N → ℝ) → (ConfigSpace N → ℝ) → ℝ)
    (ρ φ : ℝ → ConfigSpace N → ℝ) (t : ℝ) :
    IsEpistemicHamiltonSolution H ρ φ t ↔
      HasFunctionalDeriv (H (ρ t)) (φ t) (fun x ↦ deriv (fun s ↦ ρ s x) t) ∧
        HasFunctionalDeriv (fun r ↦ H r (φ t)) (ρ t) (fun x ↦ - deriv (fun s ↦ φ s x) t) :=
  Iff.rfl

/-- The epistemic ensemble Hamiltonian functional
$$\tilde{H}[\rho, \phi] = \int_{\mathcal{X}} \left(
  \sum_{n=1}^N \frac{\rho(x)}{2 m_n} \|\nabla_n \phi(x)\|^2
  + \sum_{n=1}^N \frac{\hbar^2}{8 m_n \rho(x)} \|\nabla_n \rho(x)\|^2
  + V(x)\rho(x) \right) d^{3N}x$$
generating the continuity and quantum Hamilton–Jacobi equations (`Eqs. (2)–(3)`). -/
@[expose]
noncomputable def epistemicHamiltonian {N : ℕ} (hbar : ℝ) (m : Fin N → ℝ)
    (V ρ φ : ConfigSpace N → ℝ) : ℝ :=
  ∫ x, (∑ n : Fin N, (2 * m n)⁻¹ * (ρ x * ‖particleGrad φ n x‖ ^ 2 +
    (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) + V x * ρ x)

/-- Definitional expansion of `epistemicHamiltonian`. -/
lemma epistemicHamiltonian_def {N : ℕ} (hbar : ℝ) (m : Fin N → ℝ) (V ρ φ : ConfigSpace N → ℝ) :
    epistemicHamiltonian hbar m V ρ φ =
      ∫ x, (∑ n : Fin N, (2 * m n)⁻¹ * (ρ x * ‖particleGrad φ n x‖ ^ 2 +
        (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) + V x * ρ x) :=
  rfl

/-- The Bohmian / Entropic Dynamics quantum potential
$$Q[\rho](x) = -\sum_{n=1}^N \frac{\hbar^2}{2 m_n}
  \frac{\nabla_n^2 \sqrt{\rho(x)}}{\sqrt{\rho(x)}}.$$ -/
@[expose]
noncomputable def quantumPotential {N : ℕ} (hbar : ℝ) (m : Fin N → ℝ)
    (ρ : ConfigSpace N → ℝ) (x : ConfigSpace N) : ℝ :=
  - ∑ n : Fin N, (hbar ^ 2 / (2 * m n)) *
    (particleLaplacian (fun y ↦ Real.sqrt (ρ y)) n x / Real.sqrt (ρ x))

/-- Definitional expansion of `quantumPotential`. -/
lemma quantumPotential_def {N : ℕ} (hbar : ℝ) (m : Fin N → ℝ)
    (ρ : ConfigSpace N → ℝ) (x : ConfigSpace N) :
    quantumPotential hbar m ρ x =
      - ∑ n : Fin N, (hbar ^ 2 / (2 * m n)) *
        (particleLaplacian (fun y ↦ Real.sqrt (ρ y)) n x / Real.sqrt (ρ x)) :=
  rfl

private lemma partialDeriv_eq_zero_of_notMem_tsupport {N : ℕ} {η : ConfigSpace N → ℝ}
    (hsupp : HasCompactSupport η) {x : ConfigSpace N} (hx : x ∉ tsupport η)
    (n : Fin N) (a : Fin 3) :
    partialDeriv η n a x = 0 := by
  have h0 : ∀ᶠ y in 𝓝 x, η y = 0 := by
    filter_upwards [(isOpen_compl_iff.mpr hsupp.isClosed).mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd0 : fderiv ℝ η x = 0 := (EventuallyEq.fderiv_eq h0).trans (by simp)
  simp [partialDeriv_def, hd0]

private lemma integrable_probCurrent_partial_mul {N : ℕ} (m : Fin N → ℝ)
    {ρ φ η : ConfigSpace N → ℝ} (hρ : ContDiff ℝ 1 ρ) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport η) (hη : Continuous η) (n : Fin N) (a : Fin 3) :
    Integrable
      (fun x ↦ - (partialDeriv (fun y ↦ probCurrent m ρ φ y n a) n a x * η x)) := by
  have hc : Continuous
      (fun x ↦ - (partialDeriv (fun y ↦ probCurrent m ρ φ y n a) n a x * η x)) := by
    refine Continuous.neg (Continuous.mul ?_ hη)
    have hpd_eq : partialDeriv (fun y ↦ probCurrent m ρ φ y n a) n a =
        fun x ↦ fderiv ℝ (fun y ↦ probCurrent m ρ φ y n a) x (coordVec N n a) := rfl
    rw [hpd_eq]
    have hu_cd : ContDiff ℝ 1 (fun y ↦ probCurrent m ρ φ y n a) := by
      simp only [probCurrent_apply, partialDeriv_def]
      have hφ_fd : ContDiff ℝ 1 (fderiv ℝ φ) :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp hφ).2.2
      exact hρ.mul (contDiff_const.mul (hφ_fd.clm_apply contDiff_const))
    exact (hu_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact hc.integrable_of_hasCompactSupport hsupp.mul_left.neg

/-- Variational derivative of `epistemicHamiltonian` with respect to the phase $\phi$ (`Eq. (2)`,
`main.tex:214`):
$$\frac{\delta \tilde{H}}{\delta \phi(x)} = -\partial_A(\rho v^A).$$ -/
theorem hasFunctionalDeriv_epistemicHamiltonian_phi {N : ℕ} (hbar : ℝ) (m : Fin N → ℝ)
    (V ρ φ : ConfigSpace N → ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hφ : ContDiff ℝ 2 φ)
    (hint_H : Integrable (fun x ↦ ∑ n : Fin N, (2 * m n)⁻¹ * (ρ x * ‖particleGrad φ n x‖ ^ 2 +
      (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) + V x * ρ x)) :
    HasFunctionalDeriv (epistemicHamiltonian hbar m V ρ) φ
      (fun x ↦ - configDiv (probCurrent m ρ φ) x) := by
  intro η hsupp hη
  have hη1 : ContDiff ℝ 1 η := hη.of_le one_le_two
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  let baseIntegrand : ConfigSpace N → ℝ := fun x ↦
    ∑ n : Fin N, (2 * m n)⁻¹ * (ρ x * ‖particleGrad φ n x‖ ^ 2 +
      (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) + V x * ρ x
  let linTerm : ConfigSpace N → ℝ := fun x ↦
    ∑ n : Fin N, (m n)⁻¹ * ρ x * ⟪particleGrad φ n x, particleGrad η n x⟫_ℝ
  let quadTerm : ConfigSpace N → ℝ := fun x ↦
    ∑ n : Fin N, (2 * m n)⁻¹ * ρ x * ‖particleGrad η n x‖ ^ 2
  have hexpand : ∀ ε : ℝ, (fun x ↦
      ∑ n : Fin N, (2 * m n)⁻¹ * (ρ x * ‖particleGrad (fun y ↦ φ y + ε * η y) n x‖ ^ 2 +
        (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) + V x * ρ x) =
      (fun x ↦ baseIntegrand x + ε * linTerm x + ε ^ 2 * quadTerm x) := by
    intro ε
    ext x
    have hgrad : ∀ n : Fin N, ‖particleGrad (fun y ↦ φ y + ε * η y) n x‖ ^ 2 =
        ‖particleGrad φ n x‖ ^ 2 + 2 * ε * ⟪particleGrad φ n x, particleGrad η n x⟫_ℝ +
          ε ^ 2 * ‖particleGrad η n x‖ ^ 2 := by
      intro n
      simp only [norm_sq_particleGrad, inner_particleGrad]
      have hpd : ∀ a : Fin 3, partialDeriv (fun y ↦ φ y + ε * η y) n a x =
          partialDeriv φ n a x + ε * partialDeriv η n a x := by
        intro a
        have hsm : (fun y ↦ ε * η y) = fun y ↦ ε • η y := rfl
        rw [partialDeriv_add (hφ1.differentiable one_ne_zero x)
          ((hη1.differentiable one_ne_zero x).const_mul ε) n a, hsm,
          partialDeriv_const_smul ε (hη1.differentiable one_ne_zero x) n a, smul_eq_mul]
      simp_rw [hpd]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    simp_rw [hgrad]
    calc ∑ n : Fin N, (2 * m n)⁻¹ * (ρ x * (‖particleGrad φ n x‖ ^ 2 +
            2 * ε * ⟪particleGrad φ n x, particleGrad η n x⟫_ℝ +
            ε ^ 2 * ‖particleGrad η n x‖ ^ 2) +
          (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) + V x * ρ x
        = ∑ n : Fin N, ((2 * m n)⁻¹ * (ρ x * ‖particleGrad φ n x‖ ^ 2 +
            (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) +
            ε * ((m n)⁻¹ * ρ x * ⟪particleGrad φ n x, particleGrad η n x⟫_ℝ) +
            ε ^ 2 * ((2 * m n)⁻¹ * ρ x * ‖particleGrad η n x‖ ^ 2)) + V x * ρ x := by
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          ring
      _ = baseIntegrand x + ε * linTerm x + ε ^ 2 * quadTerm x := by
          simp only [baseIntegrand, linTerm, quadTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have hsupp_lin : HasCompactSupport linTerm := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
    by_contra hx'
    rw [Function.mem_support] at hx
    have hg0 : ∀ n, particleGrad η n x = 0 := fun n ↦ by
      ext a; simp [partialDeriv_eq_zero_of_notMem_tsupport hsupp hx' n a]
    exact hx (by simp [linTerm, hg0])
  have hsupp_quad : HasCompactSupport quadTerm := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
    by_contra hx'
    rw [Function.mem_support] at hx
    have hg0 : ∀ n, particleGrad η n x = 0 := fun n ↦ by
      ext a; simp [partialDeriv_eq_zero_of_notMem_tsupport hsupp hx' n a]
    exact hx (by simp [quadTerm, hg0])
  have hint_lin : Integrable linTerm := by
    have hc : Continuous linTerm := by
      refine continuous_finsetSum Finset.univ fun n _ ↦ (continuous_const.mul hρ.continuous).mul ?_
      simp_rw [inner_particleGrad]
      refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
      simp only [partialDeriv_def]
      exact ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hc.integrable_of_hasCompactSupport hsupp_lin
  have hint_quad : Integrable quadTerm := by
    have hc : Continuous quadTerm := by
      refine continuous_finsetSum Finset.univ fun n _ ↦ (continuous_const.mul hρ.continuous).mul ?_
      simp_rw [norm_sq_particleGrad]
      refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
      simp only [partialDeriv_def]
      exact ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    exact hc.integrable_of_hasCompactSupport hsupp_quad
  have hpoly : ∀ ε : ℝ, epistemicHamiltonian hbar m V ρ (fun y ↦ φ y + ε * η y) =
      (∫ x, baseIntegrand x) + ε * (∫ x, linTerm x) + ε ^ 2 * (∫ x, quadTerm x) := by
    intro ε
    have hbase : Integrable baseIntegrand := hint_H
    rw [epistemicHamiltonian_def, hexpand ε]
    erw [integral_add (hbase.add (hint_lin.const_mul ε)) (hint_quad.const_mul (ε ^ 2)),
      integral_add hbase (hint_lin.const_mul ε)]
    rw [integral_const_mul, integral_const_mul]
  simp_rw [hpoly]
  have hJ_diff : ∀ x, DifferentiableAt ℝ (probCurrent m ρ φ) x := by
    have hJ_sum : probCurrent m ρ φ = fun x ↦ ∑ k : Fin N, ∑ b : Fin 3,
        (ρ x * ((m k)⁻¹ * partialDeriv φ k b x)) • coordVec N k b := by
      ext x
      rw [eq_sum_coordVec (probCurrent m ρ φ x)]
      simp only [probCurrent_apply]
    rw [hJ_sum]
    have hφ_fd : ContDiff ℝ 1 (fderiv ℝ φ) :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp hφ).2.2
    intro x
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun b _ ↦ ?_
    have hd_pd : DifferentiableAt ℝ (fun y ↦ partialDeriv φ k b y) x := by
      simp only [partialDeriv_def]
      exact (hφ_fd.clm_apply contDiff_const).differentiable one_ne_zero x
    exact ((hρ.differentiable one_ne_zero x).mul
      (hd_pd.const_mul (m k)⁻¹)).smul_const (coordVec N k b)
  have hdiv_eq : (fun x ↦ (- configDiv (probCurrent m ρ φ) x) * η x) =
      (fun x ↦ ∑ n : Fin N, ∑ a : Fin 3,
        - (partialDeriv (fun y ↦ probCurrent m ρ φ y n a) n a x * η x)) := by
    ext x
    simp only [configDiv_def, Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [partialDeriv_coord_eval (hJ_diff x) n a]
  have hint_g : Integrable (fun x ↦ (- configDiv (probCurrent m ρ φ) x) * η x) := by
    rw [hdiv_eq]
    exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun a _ ↦
      integrable_probCurrent_partial_mul m hρ hφ hsupp hη.continuous n a
  have hibp : ∫ x, linTerm x = ∫ x, (- configDiv (probCurrent m ρ φ) x) * η x := by
    simp only [linTerm, inner_particleGrad, Finset.mul_sum]
    have hint_term : ∀ n : Fin N, ∀ a : Fin 3,
        Integrable (fun x ↦ (m n)⁻¹ * ρ x * (partialDeriv φ n a x * partialDeriv η n a x)) := by
      intro n a
      have hc : Continuous
          (fun x ↦ (m n)⁻¹ * ρ x * (partialDeriv φ n a x * partialDeriv η n a x)) := by
        simp only [partialDeriv_def]
        exact (continuous_const.mul hρ.continuous).mul
          (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      have hs : HasCompactSupport (fun x ↦ (m n)⁻¹ * ρ x *
          (partialDeriv φ n a x * partialDeriv η n a x)) := by
        refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
        by_contra hx'
        rw [Function.mem_support] at hx
        exact hx (by simp [partialDeriv_eq_zero_of_notMem_tsupport hsupp hx' n a])
      exact hc.integrable_of_hasCompactSupport hs
    rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun a _ ↦ hint_term n a,
      Finset.sum_congr rfl fun n _ ↦ integral_finsetSum _ fun a _ ↦ hint_term n a]
    have hstep : ∀ n : Fin N, ∀ a : Fin 3,
        ∫ x, (m n)⁻¹ * ρ x * (partialDeriv φ n a x * partialDeriv η n a x) =
          - ∫ x, partialDeriv (fun y ↦ probCurrent m ρ φ y n a) n a x * η x := by
      intro n a
      have hu_cd : ContDiff ℝ 1 (fun y ↦ probCurrent m ρ φ y n a) := by
        simp only [probCurrent_apply, partialDeriv_def]
        have hφ_fd : ContDiff ℝ 1 (fderiv ℝ φ) :=
          ((contDiff_succ_iff_fderiv (n := 1)).mp hφ).2.2
        exact hρ.mul (contDiff_const.mul (hφ_fd.clm_apply contDiff_const))
      have heq : (fun x ↦ (m n)⁻¹ * ρ x * (partialDeriv φ n a x * partialDeriv η n a x)) =
          (fun x ↦ probCurrent m ρ φ x n a * partialDeriv η n a x) := by
        ext x
        simp only [probCurrent_apply]
        ring
      rw [heq]
      exact integral_mul_partialDeriv_eq_neg hu_cd hsupp hη1 n a
    have hsum_step : (∑ n : Fin N, ∑ a : Fin 3,
        ∫ x, (m n)⁻¹ * ρ x * (partialDeriv φ n a x * partialDeriv η n a x)) =
        ∑ n : Fin N, ∑ a : Fin 3,
          - ∫ x, partialDeriv (fun y ↦ probCurrent m ρ φ y n a) n a x * η x :=
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun a _ ↦ hstep n a
    rw [hsum_step]
    rw [hdiv_eq, integral_finsetSum _ fun n _ ↦
      integrable_finsetSum _ fun a _ ↦
        integrable_probCurrent_partial_mul m hρ hφ hsupp hη.continuous n a]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum _ fun a _ ↦
      integrable_probCurrent_partial_mul m hρ hφ hsupp hη.continuous n a]
    exact Finset.sum_congr rfl fun a _ ↦ (integral_neg _).symm
  refine ⟨hint_g, ?_⟩
  rw [← hibp]
  have h0 : HasDerivAt (fun ε : ℝ ↦ (∫ x, baseIntegrand x) + ε * (∫ x, linTerm x))
      (∫ x, linTerm x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, linTerm x)).const_add
      (∫ x, baseIntegrand x)
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * (∫ x, quadTerm x)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, quadTerm x))
  exact (h0.add h2).congr_deriv (add_zero _)

private lemma quotient_partialDeriv {N : ℕ} {f ρ : ConfigSpace N → ℝ} {x : ConfigSpace N}
    (hf : DifferentiableAt ℝ f x) (hρd : DifferentiableAt ℝ ρ x) (hρ0 : ρ x ≠ 0)
    (n : Fin N) (a : Fin 3) :
    partialDeriv (fun y ↦ f y / ρ y) n a x =
      partialDeriv f n a x / ρ x - f x * partialDeriv ρ n a x / ρ x ^ 2 := by
  have hinv : HasFDerivAt (fun y ↦ (ρ y)⁻¹) (-(ρ x ^ 2)⁻¹ • fderiv ℝ ρ x) x :=
    (hasDerivAt_inv hρ0).comp_hasFDerivAt x hρd.hasFDerivAt
  have hdiv : (fun y ↦ f y / ρ y) = (fun y ↦ f y * (ρ y)⁻¹) := by
    ext y; rw [div_eq_mul_inv]
  rw [hdiv, partialDeriv_mul hf hinv.differentiableAt n a]
  simp only [partialDeriv_def, hinv.fderiv, smul_apply, smul_eq_mul]
  field_simp [hρ0]
  ring

private lemma quantumPotential_term_eq {N : ℕ} {ρ : ConfigSpace N → ℝ} {x : ConfigSpace N}
    (hρ_cont : ContinuousAt ρ x) (hρ_pos : 0 < ρ x)
    (hρ1 : ∀ y, DifferentiableAt ℝ ρ y) (n : Fin N)
    (hρ2 : ∀ a, DifferentiableAt ℝ (fun y ↦ partialDeriv ρ n a y) x) :
    particleLaplacian (fun y ↦ Real.sqrt (ρ y)) n x / Real.sqrt (ρ x) =
      particleLaplacian ρ n x / (2 * ρ x) - ‖particleGrad ρ n x‖ ^ 2 / (4 * ρ x ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (ρ x) := Real.sqrt_pos.mpr hρ_pos
  have hsqrt_ne : Real.sqrt (ρ x) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_nhds : ∀ᶠ y in 𝓝 x, 0 < ρ y := hρ_cont.eventually (Ioi_mem_nhds hρ_pos)
  have hsqrt_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ y)) x :=
    ((Real.hasDerivAt_sqrt hρ_pos.ne').comp_hasFDerivAt x (hρ1 x).hasFDerivAt).differentiableAt
  simp only [particleLaplacian_def, norm_sq_particleGrad, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have heq : (fun z ↦ partialDeriv (fun w ↦ Real.sqrt (ρ w)) n a z) =ᶠ[𝓝 x]
      (fun z ↦ partialDeriv ρ n a z / (2 * Real.sqrt (ρ z))) := by
    filter_upwards [hsqrt_nhds] with y hy
    have h1 : HasFDerivAt (fun w ↦ Real.sqrt (ρ w))
        ((1 / (2 * Real.sqrt (ρ y))) • fderiv ℝ ρ y) y :=
      (Real.hasDerivAt_sqrt hy.ne').comp_hasFDerivAt y (hρ1 y).hasFDerivAt
    rw [partialDeriv_def, h1.fderiv, smul_apply, smul_eq_mul, ← partialDeriv_def]
    ring
  rw [partialDeriv_def, heq.fderiv_eq, ← partialDeriv_def,
    quotient_partialDeriv (hρ2 a) (hsqrt_diff.const_mul 2) (by positivity) n a]
  have hp_sqrt : partialDeriv (fun y ↦ 2 * Real.sqrt (ρ y)) n a x =
      partialDeriv ρ n a x / Real.sqrt (ρ x) := by
    have h1 : HasFDerivAt (fun y ↦ 2 * Real.sqrt (ρ y))
        ((2 * (1 / (2 * Real.sqrt (ρ x)))) • fderiv ℝ ρ x) x :=
      ((Real.hasDerivAt_sqrt hρ_pos.ne').const_mul 2).comp_hasFDerivAt x
        (hρ1 x).hasFDerivAt
    rw [partialDeriv_def, h1.fderiv, smul_apply, smul_eq_mul, ← partialDeriv_def]
    field_simp [hsqrt_ne]
  rw [hp_sqrt]
  have hsq : Real.sqrt (ρ x) * Real.sqrt (ρ x) = ρ x := Real.mul_self_sqrt hρ_pos.le
  calc (partialDeriv (fun y ↦ partialDeriv ρ n a y) n a x / (2 * Real.sqrt (ρ x)) -
        partialDeriv ρ n a x * (partialDeriv ρ n a x / Real.sqrt (ρ x)) /
          (2 * Real.sqrt (ρ x)) ^ 2) / Real.sqrt (ρ x)
      = partialDeriv (fun y ↦ partialDeriv ρ n a y) n a x /
          (2 * (Real.sqrt (ρ x) * Real.sqrt (ρ x))) -
        partialDeriv ρ n a x ^ 2 /
          (4 * (Real.sqrt (ρ x) * Real.sqrt (ρ x)) * (Real.sqrt (ρ x) * Real.sqrt (ρ x))) := by
        field_simp [hsqrt_ne]
        ring
    _ = partialDeriv (fun y ↦ partialDeriv ρ n a y) n a x / (2 * ρ x) -
          partialDeriv ρ n a x ^ 2 / (4 * ρ x ^ 2) := by
        rw [hsq]
        ring

/-- Variational derivative of `epistemicHamiltonian` with respect to the density $\rho$ (`Eq. (3)`,
`main.tex:234–235`):
$$\frac{\delta \tilde{H}}{\delta \rho(x)} =
  \sum_{n=1}^N \frac{1}{2m_n} \|\nabla_n\phi(x)\|^2 + V(x) + Q[\rho](x).$$ -/
theorem hasFunctionalDeriv_epistemicHamiltonian_rho {N : ℕ} (hbar : ℝ) {m : Fin N → ℝ}
    (hm : ∀ n, m n ≠ 0) (V ρ φ : ConfigSpace N → ℝ)
    (hV : Continuous V) (hρ_pos : ∀ x, 0 < ρ x) (hρ : ContDiff ℝ 2 ρ) (hφ : ContDiff ℝ 1 φ)
    (hint_H : Integrable (fun x ↦ ∑ n : Fin N, (2 * m n)⁻¹ * (ρ x * ‖particleGrad φ n x‖ ^ 2 +
      (hbar ^ 2 / 4) * (ρ x)⁻¹ * ‖particleGrad ρ n x‖ ^ 2) + V x * ρ x)) :
    HasFunctionalDeriv (fun r ↦ epistemicHamiltonian hbar m V r φ) ρ
      (fun x ↦ (∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad φ n x‖ ^ 2) +
        V x + quantumPotential hbar m ρ x) := by
  intro η hsupp hη
  have hη1 : ContDiff ℝ 1 η := hη.of_le one_le_two
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le one_le_two
  let g : ConfigSpace N → ℝ := fun x ↦
    (∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad φ n x‖ ^ 2) + V x + quantumPotential hbar m ρ x
  change Integrable (fun x ↦ g x * η x) ∧
    HasDerivAt (fun ε : ℝ ↦ epistemicHamiltonian hbar m V (fun x ↦ ρ x + ε * η x) φ)
      (∫ x, g x * η x) 0
  by_cases hsupp_empty : tsupport η = ∅
  · have hη0 : ∀ x, η x = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (by rw [hsupp_empty]; exact Set.notMem_empty x)
    have hfun : (fun ε : ℝ ↦ epistemicHamiltonian hbar m V (fun x ↦ ρ x + ε * η x) φ) =
        fun _ ↦ epistemicHamiltonian hbar m V ρ φ := by
      ext ε
      simp [hη0]
    have hint0 : ∫ x, g x * η x = 0 := by simp [hη0]
    exact ⟨by simp [hη0], by rw [hfun, hint0]; exact hasDerivAt_const 0 _⟩
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hsupp_empty
    obtain ⟨xmin, _, hxmin⟩ := hsupp.isCompact.exists_isMinOn ⟨x₀, hx₀⟩ hρ.continuous.continuousOn
    obtain ⟨xmax, _, hxmax⟩ :=
      hsupp.isCompact.exists_isMaxOn ⟨x₀, hx₀⟩ (continuous_abs.comp hη.continuous).continuousOn
    set c : ℝ := ρ xmin
    have hc_pos : 0 < c := hρ_pos xmin
    set M : ℝ := |η xmax| + 1
    have hM_pos : 0 < M := by positivity
    have hη_le : ∀ x, |η x| ≤ M := by
      intro x
      by_cases hx : x ∈ tsupport η
      · exact (hxmax hx).trans (le_add_of_nonneg_right zero_le_one)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
        exact hM_pos.le
    set δ : ℝ := c / (2 * M)
    have hδ_pos : 0 < δ := by positivity
    have hpert_pos : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, ∀ x, 0 < ρ x + ε * η x := by
      intro ε hε x
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hε
      by_cases hx : x ∈ tsupport η
      · have h1 : -(ε * η x) ≤ |ε| * |η x| := (neg_le_abs _).trans (abs_mul ε (η x)).le
        have h2 : |ε| * |η x| ≤ δ * M := mul_le_mul hε (hη_le x) (abs_nonneg _) hδ_pos.le
        have h3 : δ * M = ρ xmin / 2 := by simp only [δ, c]; field_simp
        have h4 : -(ε * η x) ≤ ρ xmin / 2 := h1.trans (h2.trans_eq h3)
        have h5 : -(ρ xmin / 2) ≤ ε * η x := neg_le.mp h4
        have h6 : 0 < ρ xmin + -(ρ xmin / 2) := by
          rw [← sub_eq_add_neg, sub_half]
          exact half_pos (hρ_pos xmin)
        exact lt_of_lt_of_le h6 (add_le_add (hxmin hx) h5)
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, add_zero]
        exact hρ_pos x
    have hgrad_pert : ∀ ε x (n : Fin N),
        particleGrad (fun y ↦ ρ y + ε * η y) n x = particleGrad ρ n x + ε • particleGrad η n x := by
      intro ε x n
      ext a
      simp only [particleGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsm : (fun y ↦ ε * η y) = fun y ↦ ε • η y := rfl
      rw [partialDeriv_add (hρ1.differentiable one_ne_zero x)
        ((hη1.differentiable one_ne_zero x).const_mul ε) n a, hsm,
        partialDeriv_const_smul ε (hη1.differentiable one_ne_zero x) n a, smul_eq_mul]
    let F : ℝ → ConfigSpace N → ℝ := fun ε x ↦
      ∑ n : Fin N, (2 * m n)⁻¹ * ((ρ x + ε * η x) * ‖particleGrad φ n x‖ ^ 2 +
        (hbar ^ 2 / 4) * (ρ x + ε * η x)⁻¹ * ‖particleGrad ρ n x + ε • particleGrad η n x‖ ^ 2) +
      V x * (ρ x + ε * η x)
    let D : ℝ → ConfigSpace N → ℝ := fun ε x ↦ F ε x - F 0 x
    have hD_out : ∀ ε x, x ∉ tsupport η → D ε x = 0 := by
      intro ε x hx
      have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hgη : ∀ n, particleGrad η n x = 0 := fun n ↦ by
        ext a; simp [partialDeriv_eq_zero_of_notMem_tsupport hsupp hx n a]
      simp [D, F, hηx, hgη]
    have hF_cont : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, Continuous (F ε) := by
      intro ε hε
      refine Continuous.add (continuous_finsetSum Finset.univ fun n _ ↦
        continuous_const.mul (Continuous.add ?_ ?_))
        (hV.mul (hρ.continuous.add (continuous_const.mul hη.continuous)))
      · refine (hρ.continuous.add (continuous_const.mul hη.continuous)).mul ?_
        simp_rw [norm_sq_particleGrad]
        exact continuous_finsetSum Finset.univ fun a _ ↦
          ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
      · refine (continuous_const.mul ((hρ.continuous.add (continuous_const.mul hη.continuous)).inv₀
          fun x ↦ (hpert_pos ε hε x).ne')).mul ?_
        have hsq_eq : (fun x ↦ ‖particleGrad ρ n x + ε • particleGrad η n x‖ ^ 2) =
            fun x ↦ ∑ a : Fin 3, (partialDeriv ρ n a x + ε * partialDeriv η n a x) ^ 2 := by
          ext x
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Real.norm_eq_abs, sq_abs]
        rw [hsq_eq]
        exact continuous_finsetSum Finset.univ fun a _ ↦
          (((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
            (continuous_const.mul
              ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const))).pow 2
    have hD_int : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, Integrable (D ε) := by
      intro ε hε
      refine ((hF_cont ε hε).sub
        (hF_cont 0 (Metric.mem_closedBall_self hδ_pos.le))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
      by_contra hx'
      rw [Function.mem_support] at hx
      exact hx (hD_out ε x hx')
    have hH_eq : ∀ ε ∈ Metric.ball (0 : ℝ) δ,
        epistemicHamiltonian hbar m V (fun x ↦ ρ x + ε * η x) φ =
          (∫ x, F 0 x) + (∫ x, D ε x) := by
      intro ε hε
      rw [epistemicHamiltonian_def]
      have hF_eq : (fun x ↦ ∑ n : Fin N, (2 * m n)⁻¹ * ((ρ x + ε * η x) * ‖particleGrad φ n x‖ ^ 2 +
          (hbar ^ 2 / 4) * (ρ x + ε * η x)⁻¹ *
            ‖particleGrad (fun y ↦ ρ y + ε * η y) n x‖ ^ 2) +
          V x * (ρ x + ε * η x)) = fun x ↦ F 0 x + D ε x := by
        ext x
        simp only [D, F, hgrad_pert]
        ring
      have hF0_int : Integrable (F 0) := by
        simpa [F] using hint_H
      rw [hF_eq, integral_add hF0_int (hD_int ε (Metric.ball_subset_closedBall hε))]
    let D' : ℝ → ConfigSpace N → ℝ := fun ε x ↦
      ∑ n : Fin N, (2 * m n)⁻¹ * (η x * ‖particleGrad φ n x‖ ^ 2 +
        (hbar ^ 2 / 4) * (-(η x / (ρ x + ε * η x) ^ 2) *
          ‖particleGrad ρ n x + ε • particleGrad η n x‖ ^ 2 +
          (ρ x + ε * η x)⁻¹ *
            (2 * ⟪particleGrad ρ n x + ε • particleGrad η n x, particleGrad η n x⟫_ℝ))) +
      V x * η x
    have hD'_out : ∀ ε x, x ∉ tsupport η → D' ε x = 0 := by
      intro ε x hx
      have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hgη : ∀ n, particleGrad η n x = 0 := fun n ↦ by
        ext a; simp [partialDeriv_eq_zero_of_notMem_tsupport hsupp hx n a]
      simp [D', hηx, hgη]
    have hD_deriv : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) (δ / 2),
        HasDerivAt (fun e ↦ D e x) (D' ε x) ε := by
      intro x ε hε
      have hε_cb : ε ∈ Metric.closedBall (0 : ℝ) δ := by
        rw [mem_ball_zero_iff] at hε
        rw [mem_closedBall_zero_iff]
        linarith
      have hpos : ρ x + ε * η x ≠ 0 := (hpert_pos ε hε_cb x).ne'
      have hd_base : HasDerivAt (fun e : ℝ ↦ ρ x + e * η x) (η x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (η x)).const_add (ρ x)
      have hd_inv : HasDerivAt (fun e : ℝ ↦ (ρ x + e * η x)⁻¹)
          (-(η x / (ρ x + ε * η x) ^ 2)) ε := by
        convert (hasDerivAt_inv hpos).comp ε hd_base using 1
        · ext e; simp
        · ring
      have hd_sum : HasDerivAt (fun e : ℝ ↦ ∑ n : Fin N, (2 * m n)⁻¹ *
          ((ρ x + e * η x) * ‖particleGrad φ n x‖ ^ 2 + (hbar ^ 2 / 4) * (ρ x + e * η x)⁻¹ *
            ‖particleGrad ρ n x + e • particleGrad η n x‖ ^ 2))
          (∑ n : Fin N, (2 * m n)⁻¹ * (η x * ‖particleGrad φ n x‖ ^ 2 +
            (hbar ^ 2 / 4) * (-(η x / (ρ x + ε * η x) ^ 2) *
              ‖particleGrad ρ n x + ε • particleGrad η n x‖ ^ 2 +
              (ρ x + ε * η x)⁻¹ *
                (2 * ⟪particleGrad ρ n x + ε • particleGrad η n x, particleGrad η n x⟫_ℝ)))) ε := by
        refine HasDerivAt.fun_sum fun n _ ↦ ?_
        have hd_n : HasDerivAt (fun e : ℝ ↦ ‖particleGrad ρ n x + e • particleGrad η n x‖ ^ 2)
            (2 * ⟪particleGrad ρ n x + ε • particleGrad η n x, particleGrad η n x⟫_ℝ) ε := by
          have hpoly_n : (fun e : ℝ ↦ ‖particleGrad ρ n x + e • particleGrad η n x‖ ^ 2) =
              fun e : ℝ ↦ ‖particleGrad ρ n x‖ ^ 2 +
                e * (2 * ⟪particleGrad ρ n x, particleGrad η n x⟫_ℝ) +
                e ^ 2 * ‖particleGrad η n x‖ ^ 2 := by
            ext e
            rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
              real_inner_smul_right]
            ring
          rw [hpoly_n]
          have h1 : HasDerivAt (fun e : ℝ ↦ ‖particleGrad ρ n x‖ ^ 2 +
              e * (2 * ⟪particleGrad ρ n x, particleGrad η n x⟫_ℝ))
              (2 * ⟪particleGrad ρ n x, particleGrad η n x⟫_ℝ) ε := by
            simpa using ((hasDerivAt_id ε).mul_const
              (2 * ⟪particleGrad ρ n x, particleGrad η n x⟫_ℝ)).const_add
              (‖particleGrad ρ n x‖ ^ 2)
          have h2 : HasDerivAt (fun e : ℝ ↦ e ^ 2 * ‖particleGrad η n x‖ ^ 2)
              (2 * ε * ‖particleGrad η n x‖ ^ 2) ε := by
            simpa using (hasDerivAt_pow 2 ε).mul_const (‖particleGrad η n x‖ ^ 2)
          convert h1.add h2 using 1
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
        have hterm1 : HasDerivAt (fun e : ℝ ↦ (ρ x + e * η x) * ‖particleGrad φ n x‖ ^ 2)
            (η x * ‖particleGrad φ n x‖ ^ 2) ε :=
          hd_base.mul_const _
        have hterm2 : HasDerivAt (fun e : ℝ ↦ (hbar ^ 2 / 4) * (ρ x + e * η x)⁻¹ *
            ‖particleGrad ρ n x + e • particleGrad η n x‖ ^ 2)
            ((hbar ^ 2 / 4) * (-(η x / (ρ x + ε * η x) ^ 2) *
              ‖particleGrad ρ n x + ε • particleGrad η n x‖ ^ 2 +
              (ρ x + ε * η x)⁻¹ *
                (2 * ⟪particleGrad ρ n x + ε • particleGrad η n x, particleGrad η n x⟫_ℝ))) ε := by
          convert (hd_inv.const_mul (hbar ^ 2 / 4)).mul hd_n using 1
          ring
        exact (hterm1.add hterm2).const_mul (2 * m n)⁻¹
      have hd_V : HasDerivAt (fun e : ℝ ↦ V x * (ρ x + e * η x)) (V x * η x) ε :=
        hd_base.const_mul (V x)
      exact (hd_sum.add hd_V).sub_const (F 0 x)
    have hD'_cont_prod : ContinuousOn (fun p : ℝ × ConfigSpace N ↦ ‖D' p.1 p.2‖)
        (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ tsupport η) := by
      refine ContinuousOn.norm ?_
      refine ContinuousOn.add (continuousOn_finsetSum Finset.univ fun n _ ↦
        continuousOn_const.mul (ContinuousOn.add ?_ ?_)) ?_
      · exact ((hη.continuous.comp continuous_snd).mul (by
          simp_rw [norm_sq_particleGrad]
          exact continuous_finsetSum Finset.univ fun a _ ↦
            ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
              continuous_snd |>.pow 2)).continuousOn
      · refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
        · refine ContinuousOn.mul (ContinuousOn.neg ?_) ?_
          · refine ContinuousOn.div
              (hη.continuous.comp continuous_snd).continuousOn ?_ fun p hp ↦ ?_
            · exact ((hρ.continuous.comp continuous_snd).add
                (continuous_fst.mul (hη.continuous.comp continuous_snd))).pow 2 |>.continuousOn
            · rw [Set.mem_prod] at hp
              have hp1 : p.1 ∈ Metric.closedBall (0 : ℝ) δ := by
                have hle : |p.1| ≤ δ / 2 := by simpa [mem_closedBall_zero_iff] using hp.1
                rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
                linarith
              exact pow_ne_zero 2 (hpert_pos p.1 hp1 p.2).ne'
          · have hgp : Continuous (fun p : ℝ × ConfigSpace N ↦
                ‖particleGrad ρ n p.2 + p.1 • particleGrad η n p.2‖ ^ 2) := by
              have hsq_eq : (fun p : ℝ × ConfigSpace N ↦
                  ‖particleGrad ρ n p.2 + p.1 • particleGrad η n p.2‖ ^ 2) =
                  fun p : ℝ × ConfigSpace N ↦
                    ∑ a : Fin 3, (partialDeriv ρ n a p.2 + p.1 * partialDeriv η n a p.2) ^ 2 := by
                ext p
                rw [PiLp.norm_sq_eq_of_L2]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp [Real.norm_eq_abs, sq_abs]
              rw [hsq_eq]
              exact continuous_finsetSum Finset.univ fun a _ ↦
                (((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
                  continuous_snd |>.add (continuous_fst.mul
                  (((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
                    continuous_snd))).pow 2
            exact hgp.continuousOn
        · refine ContinuousOn.mul ?_ ?_
          · refine ContinuousOn.inv₀ ((hρ.continuous.comp continuous_snd).add
                (continuous_fst.mul (hη.continuous.comp continuous_snd))).continuousOn fun p hp ↦ ?_
            rw [Set.mem_prod] at hp
            have hp1 : p.1 ∈ Metric.closedBall (0 : ℝ) δ := by
              have hle : |p.1| ≤ δ / 2 := by simpa [mem_closedBall_zero_iff] using hp.1
              rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
              linarith
            exact (hpert_pos p.1 hp1 p.2).ne'
          · have hinn : Continuous (fun p : ℝ × ConfigSpace N ↦
                2 * ⟪particleGrad ρ n p.2 + p.1 • particleGrad η n p.2,
                  particleGrad η n p.2⟫_ℝ) := by
              have hin_eq : (fun p : ℝ × ConfigSpace N ↦
                  2 * ⟪particleGrad ρ n p.2 + p.1 • particleGrad η n p.2,
                    particleGrad η n p.2⟫_ℝ) =
                  fun p : ℝ × ConfigSpace N ↦ 2 * ∑ a : Fin 3,
                    (partialDeriv ρ n a p.2 + p.1 * partialDeriv η n a p.2) *
                      partialDeriv η n a p.2 := by
                ext p
                rw [PiLp.inner_apply]
                congr 1
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp [mul_comm]
              rw [hin_eq]
              exact continuous_const.mul (continuous_finsetSum Finset.univ fun a _ ↦
                (((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
                  continuous_snd |>.add (continuous_fst.mul
                  (((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
                    continuous_snd))).mul
                  (((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
                    continuous_snd))
            exact hinn.continuousOn
      · exact ((hV.comp continuous_snd).mul (hη.continuous.comp continuous_snd)).continuousOn
    have hK_ne : (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ tsupport η).Nonempty :=
      ⟨(0, x₀), Metric.mem_closedBall_self (by positivity), hx₀⟩
    have hK_comp : IsCompact (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ tsupport η) :=
      (isCompact_closedBall (0 : ℝ) (δ / 2)).prod hsupp.isCompact
    obtain ⟨pmax, _, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne hD'_cont_prod
    set B : ℝ := ‖D' pmax.1 pmax.2‖
    have hB_bound : ∀ x, ∀ ε ∈ Metric.ball (0 : ℝ) (δ / 2),
        ‖D' ε x‖ ≤ (tsupport η).indicator (fun _ ↦ B) x := by
      intro x ε hε
      by_cases hx : x ∈ tsupport η
      · rw [Set.indicator_of_mem hx]
        exact hpmax (Set.mk_mem_prod (Metric.ball_subset_closedBall hε) hx)
      · rw [Set.indicator_of_notMem hx, hD'_out ε x hx, norm_zero]
    have hB_int : Integrable ((tsupport η).indicator (fun _ ↦ B)) :=
      (integrableOn_const hsupp.isCompact.measure_lt_top.ne).integrable_indicator
        hsupp.isClosed.measurableSet
    have hD_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (D ε) volume := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
      exact (hD_int ε (Metric.ball_subset_closedBall hε)).aestronglyMeasurable
    have hD'_meas : AEStronglyMeasurable (D' 0) volume := by
      have hc : Continuous (D' 0) := by
        refine Continuous.add (continuous_finsetSum Finset.univ fun n _ ↦
          continuous_const.mul (Continuous.add ?_ ?_)) (hV.mul hη.continuous)
        · refine hη.continuous.mul ?_
          simp_rw [norm_sq_particleGrad]
          exact continuous_finsetSum Finset.univ fun a _ ↦
            ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
        · refine continuous_const.mul (Continuous.add ?_ ?_)
          · refine (Continuous.neg (hη.continuous.div ((hρ.continuous.add
              (continuous_const.mul hη.continuous)).pow 2) fun x ↦ by
                simp [(hρ_pos x).ne'])).mul ?_
            simp_rw [zero_smul, add_zero, norm_sq_particleGrad]
            exact continuous_finsetSum Finset.univ fun a _ ↦
              ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
          · refine ((hρ.continuous.add (continuous_const.mul hη.continuous)).inv₀ fun x ↦ by
              simp [(hρ_pos x).ne']).mul (continuous_const.mul ?_)
            simp_rw [zero_smul, add_zero, inner_particleGrad]
            exact continuous_finsetSum Finset.univ fun a _ ↦
              ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      exact hc.aestronglyMeasurable
    obtain ⟨_, hD_deriv0⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ_pos)) hD_meas
      (hD_int 0 (Metric.mem_closedBall_self hδ_pos.le)) hD'_meas
      (Filter.Eventually.of_forall hB_bound) hB_int (Filter.Eventually.of_forall hD_deriv)
    have hH_deriv : HasDerivAt
        (fun ε : ℝ ↦ epistemicHamiltonian hbar m V (fun x ↦ ρ x + ε * η x) φ)
        (∫ x, D' 0 x) 0 := by
      refine (hD_deriv0.const_add (∫ x, F 0 x)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
      exact hH_eq ε hε
    have ⟨hint_g, hibp_rho⟩ :
        Integrable (fun x ↦ g x * η x) ∧ ∫ x, D' 0 x = ∫ x, g x * η x := by
      have hrewrite_D0 : ∀ x, D' 0 x =
          ((∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad φ n x‖ ^ 2 + V x -
            ∑ n : Fin N, (hbar ^ 2 / (8 * m n)) * (‖particleGrad ρ n x‖ ^ 2 / ρ x ^ 2)) * η x) +
          ∑ n : Fin N, ∑ a : Fin 3,
            ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) * partialDeriv η n a x := by
        intro x
        calc D' 0 x
            = (∑ n : Fin N, (((2 * m n)⁻¹ * ‖particleGrad φ n x‖ ^ 2 * η x -
                (hbar ^ 2 / (8 * m n)) * (‖particleGrad ρ n x‖ ^ 2 / ρ x ^ 2) * η x) +
                ∑ a : Fin 3, ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) *
                  partialDeriv η n a x)) + V x * η x := by
              simp only [D', zero_mul, add_zero, zero_smul, inner_particleGrad]
              congr 1
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [mul_add, mul_add, mul_add, ← add_assoc]
              refine congrArg₂ (· + ·) (by ring) ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ = ((∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad φ n x‖ ^ 2 + V x -
                ∑ n : Fin N, (hbar ^ 2 / (8 * m n)) * (‖particleGrad ρ n x‖ ^ 2 / ρ x ^ 2)) *
                η x) +
              ∑ n : Fin N, ∑ a : Fin 3,
                ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) * partialDeriv η n a x := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul,
                Finset.sum_mul]
              ring
      let baseTerm : ConfigSpace N → ℝ := fun x ↦
        (∑ n : Fin N, (2 * m n)⁻¹ * ‖particleGrad φ n x‖ ^ 2 + V x -
          ∑ n : Fin N, (hbar ^ 2 / (8 * m n)) * (‖particleGrad ρ n x‖ ^ 2 / ρ x ^ 2)) * η x
      have hint_base : Integrable baseTerm := by
        have hc : Continuous baseTerm := by
          refine Continuous.mul (Continuous.sub (Continuous.add ?_ hV) ?_) hη.continuous
          · refine continuous_finsetSum Finset.univ fun n _ ↦ continuous_const.mul ?_
            simp_rw [norm_sq_particleGrad]
            exact continuous_finsetSum Finset.univ fun a _ ↦
              ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
          · refine continuous_finsetSum Finset.univ fun n _ ↦ continuous_const.mul ?_
            refine Continuous.div ?_ (hρ.continuous.pow 2) fun x ↦ pow_ne_zero 2 (hρ_pos x).ne'
            simp_rw [norm_sq_particleGrad]
            exact continuous_finsetSum Finset.univ fun a _ ↦
              ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
        exact hc.integrable_of_hasCompactSupport hsupp.mul_left
      have hρ_fd : ContDiff ℝ 1 (fderiv ℝ ρ) :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp hρ).2.2
      have hu_cd : ∀ n : Fin N, ∀ a : Fin 3,
          ContDiff ℝ 1 (fun y ↦ (hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a y / ρ y)) := by
        intro n a
        simp only [partialDeriv_def]
        exact contDiff_const.mul
          ((hρ_fd.clm_apply contDiff_const).div hρ1 fun y ↦ (hρ_pos y).ne')
      have hint_grad : ∀ n : Fin N, ∀ a : Fin 3,
          Integrable (fun x ↦
            ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) * partialDeriv η n a x) := by
        intro n a
        have hc : Continuous (fun x ↦
            ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) * partialDeriv η n a x) := by
          simp only [partialDeriv_def]
          exact (hu_cd n a).continuous.mul
            ((hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        have hs : HasCompactSupport (fun x ↦
            ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) * partialDeriv η n a x) := by
          refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
          by_contra hx'
          rw [Function.mem_support] at hx
          exact hx (by simp [partialDeriv_eq_zero_of_notMem_tsupport hsupp hx' n a])
        exact hc.integrable_of_hasCompactSupport hs
      let term₂ : Fin N → Fin 3 → ConfigSpace N → ℝ := fun n a x ↦
        (-(hbar ^ 2 / (4 * m n)) *
          (partialDeriv (fun y ↦ partialDeriv ρ n a y) n a x / ρ x -
            partialDeriv ρ n a x ^ 2 / ρ x ^ 2)) * η x
      have hρ_pd_cd : ∀ n : Fin N, ∀ a : Fin 3,
          ContDiff ℝ 1 (fun y ↦ partialDeriv ρ n a y) := by
        intro n a
        simp only [partialDeriv_def]
        exact hρ_fd.clm_apply contDiff_const
      have hibp_na : ∀ n : Fin N, ∀ a : Fin 3,
          ∫ x, ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) * partialDeriv η n a x =
            ∫ x, term₂ n a x := by
        intro n a
        rw [integral_mul_partialDeriv_eq_neg (hu_cd n a) hsupp hη1 n a, ← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hd_q : DifferentiableAt ℝ (fun y ↦ partialDeriv ρ n a y / ρ y) x :=
          ((hρ_pd_cd n a).div hρ1 fun y ↦ (hρ_pos y).ne').differentiable one_ne_zero x
        have hd_u : partialDeriv (fun y ↦ (hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a y / ρ y))
            n a x = (hbar ^ 2 / (4 * m n)) *
              (partialDeriv (fun y ↦ partialDeriv ρ n a y) n a x / ρ x -
                partialDeriv ρ n a x ^ 2 / ρ x ^ 2) := by
          have hsm : (fun y ↦ (hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a y / ρ y)) =
              fun y ↦ (hbar ^ 2 / (4 * m n)) • (partialDeriv ρ n a y / ρ y) := rfl
          rw [hsm, partialDeriv_const_smul (hbar ^ 2 / (4 * m n)) hd_q n a, smul_eq_mul,
            quotient_partialDeriv ((hρ_pd_cd n a).differentiable one_ne_zero x)
              (hρ1.differentiable one_ne_zero x) (hρ_pos x).ne' n a, ← sq]
        simp only [term₂]
        rw [hd_u]
        ring
      have hint_term₂ : ∀ n : Fin N, ∀ a : Fin 3, Integrable (term₂ n a) := by
        intro n a
        have hc : Continuous (term₂ n a) := by
          refine (continuous_const.mul (Continuous.sub ?_ ?_)).mul hη.continuous
          · exact Continuous.div
              (by simp only [partialDeriv_def]
                  exact ((hρ_pd_cd n a).continuous_fderiv one_ne_zero).clm_apply continuous_const)
              hρ.continuous fun x ↦ (hρ_pos x).ne'
          · exact Continuous.div
              (by simp only [partialDeriv_def]
                  exact ((hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2)
              (hρ.continuous.pow 2) fun x ↦ pow_ne_zero 2 (hρ_pos x).ne'
        exact hc.integrable_of_hasCompactSupport hsupp.mul_left
      have hsum_int : (∫ x, ∑ n : Fin N, ∑ a : Fin 3,
          ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) *
            partialDeriv η n a x) =
          ∫ x, ∑ n : Fin N, ∑ a : Fin 3, term₂ n a x := by
        rw [integral_finsetSum Finset.univ fun n _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hint_grad n a,
          Finset.sum_congr rfl fun n _ ↦
            integral_finsetSum Finset.univ fun a _ ↦ hint_grad n a]
        have h_in : ∀ n : Fin N, (∑ a : Fin 3,
            ∫ x, ((hbar ^ 2 / (4 * m n)) * (partialDeriv ρ n a x / ρ x)) *
              partialDeriv η n a x) =
            ∫ x, ∑ a : Fin 3, term₂ n a x := fun n ↦
          (Finset.sum_congr rfl fun a _ ↦ hibp_na n a).trans
            (integral_finsetSum Finset.univ fun a _ ↦ hint_term₂ n a).symm
        rw [Finset.sum_congr rfl fun n _ ↦ h_in n]
        exact (integral_finsetSum Finset.univ fun n _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hint_term₂ n a).symm
      have hpoint : ∀ x, baseTerm x + ∑ n : Fin N, ∑ a : Fin 3, term₂ n a x = g x * η x := by
        intro x
        simp only [baseTerm, term₂, g, quantumPotential_def]
        simp_rw [fun n ↦ quantumPotential_term_eq hρ.continuous.continuousAt (hρ_pos x)
          (fun y ↦ hρ1.differentiable one_ne_zero y) n
          (fun a ↦ (hρ_pd_cd n a).differentiable one_ne_zero x)]
        simp_rw [← Finset.sum_mul]
        rw [← add_mul]
        refine congrArg (· * η x) ?_
        simp only [sub_eq_add_neg, add_assoc]
        refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [particleLaplacian_def, norm_sq_particleGrad]
        simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by field_simp [hm n, (hρ_pos x).ne']; ring
      have hint_sum :
          Integrable (fun x ↦ baseTerm x + ∑ n : Fin N, ∑ a : Fin 3, term₂ n a x) :=
        hint_base.add (integrable_finsetSum Finset.univ fun n _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hint_term₂ n a)
      refine ⟨hint_sum.congr (Filter.Eventually.of_forall hpoint), ?_⟩
      simp_rw [hrewrite_D0]
      rw [integral_add hint_base (integrable_finsetSum _ fun n _ ↦
        integrable_finsetSum _ fun a _ ↦ hint_grad n a)]
      rw [hsum_int, ← integral_add hint_base
        (integrable_finsetSum Finset.univ fun n _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hint_term₂ n a)]
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    exact ⟨hint_g, by rwa [hibp_rho] at hH_deriv⟩

end ContinuityAndHamilton

end Papers.arxiv_2208_02156
