module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Beard, A. Stefan, R. Viator, A. Welters,
   "Effective operators and their variational principles for discrete electrical network
   problems", arXiv:2210.05761, https://arxiv.org/abs/2210.05761, DOI:
   https://doi.org/10.1063/5.0130429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05761.PeriodicLatticeHodge
public import Papers.arxiv_2210_05761.RelaxedZProblem

import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Periodic Lattice Z-Problem, Effective Conductivity, and Existence Criteria

Formalization of the lattice `Z`-problem, periodic Ohm's law, effective conductivity vs. effective
operator equivalence and kernel existence criterion, and the $2 \times 2$ lattice counterexamples in
Section VI.D of Beard, Stefan, Viator Jr., and Welters (2023), *Effective operators and their
variational principles for discrete electrical network problems* (`arXiv:2210.05761`), under
standard Lean axioms.

## Main declarations

* `isOrthogonalTriple_lattice`, `perEdgeAvgToU`, `IsLatticeZSolution`, `IsLatticeEffectiveOp`,
  `latticeEffectiveOp`: lattice orthogonal triple $\mathcal{U} \oplus^\perp \mathcal{E}
  \oplus^\perp \mathcal{J}$, lattice `Z`-problem, and generalized Schur effective operator.
* `isLatticeZSolution_iff_relaxed`, `exists_latticeZSolution`,
  `isLatticeEffectiveOp_latticeEffectiveOp`, `existsUnique_latticeEffectiveOp`,
  `latticeEffectiveOp_nonneg_and_le`: solution formulas, existence/uniqueness, and Loewner bounds
  $0 \le \sigma_* \le \sigma_{00}$ under $0 \le \sigma$.
* `periodicDivFreeSubmodule`, `periodicGradRangeSubmodule`, `IsPeriodicOhmsLaw`,
  `IsLatticeEffectiveConductivity`, `periodicDivFreeSubmodule_eq_latU_sup_latJ`,
  `latU_sup_latE_le_periodicGradRangeSubmodule`, `isPeriodicOhmsLaw_of_isLatticeZSolution`:
  periodic divergence-free/gradient spaces and periodic Ohm's law.
* `lattice_effectiveConductivity_eq_effectiveOp`,
  `lattice_effectiveConductivity_eq_latticeEffectiveOp_of_nonneg`: automatic bounded linearity and
  identity $\sigma_{\mathrm{eff}} = \sigma_*$ when $\sigma^* = \sigma$.
* `latV`, `latW`, `isOrthogonalTriple_latticeGradSplit`,
  `exists_isLatticeEffectiveConductivity_iff_ker_starProjection_le`: necessary and sufficient kernel
  condition for existence of $\sigma_{\mathrm{eff}}$.
* `exZProbNoOhm_twoByTwo`, `exZProbNoOhmContinued_twoByTwo`,
  `exists_no_effectiveConductivity_of_latJ_inf_grad_ne_bot`,
  `exEffCondLatticeZProbIsContrived_twoByTwo`: strictness
  $\mathcal{U} \oplus^\perp \mathcal{E} \subsetneq \mathrm{ran}\,D \cap \mathcal{F}_\#$ and a
  positive semidefinite conductivity with unique $\sigma_*$ yet no $\sigma_{\mathrm{eff}}$.

## Source correspondence

* `aipsamp.tex` (`arXiv:2210.05761`), Section VI.D
  (lines 2737--2922):
  * `\label{def:latzprob}`:
    `isOrthogonalTriple_lattice`, `IsLatticeZSolution`, `IsLatticeEffectiveOp`.
  * `\label{ThmEffCondEffOp}` (`\label{ThmLatticeZProbSolpPart1}` through
    `\label{ThmLatticeZProbSolpPart4}`):
    `latticeEffectiveOp`, `isLatticeZSolution_iff_relaxed`, `exists_latticeZSolution`,
    `existsUnique_latticeEffectiveOp`, `latticeEffectiveOp_nonneg_and_le`.
  * `\label{def:perohmlaw}`:
    `periodicDivFreeSubmodule`, `periodicGradRangeSubmodule`, `IsPeriodicOhmsLaw`,
    `IsLatticeEffectiveConductivity`.
  * `\label{prop:PeriodicVoltCurrentSpBreakdown}`: `periodicDivFreeSubmodule_eq_latU_sup_latJ`,
    `latU_sup_latE_le_periodicGradRangeSubmodule`.
  * `\label{lem:PeriodicVoltCurrentSpBreakdown2}`: `isPeriodicOhmsLaw_of_isLatticeZSolution`.
  * `\label{ThmMainResultEffCondEqsEffOpLatticeZProb}`:
    `lattice_effectiveConductivity_eq_effectiveOp`.
  * `\label{thm:NecSuffCondEffCondExistLattice}`: `latV`, `latW`,
    `isOrthogonalTriple_latticeGradSplit`,
    `exists_isLatticeEffectiveConductivity_iff_ker_starProjection_le`.
  * `\label{ExZProbNoOhm}`,
    `\label{ExEffCondLatticeZProbIsContrived}`: `exZProbNoOhm_twoByTwo`,
    `exZProbNoOhmContinued_twoByTwo`, `exists_no_effectiveConductivity_of_latJ_inf_grad_ne_bot`,
    `exEffCondLatticeZProbIsContrived_twoByTwo`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_05761

open ContinuousLinearMap Submodule
open scoped BigOperators ComplexOrder ContinuousLinearMap ENNReal InnerProduct InnerProductSpace

/-! ### 1. Lattice Orthogonal Triple, Lattice Z-Problem, and Effective Operator -/

section LatticeZProblem

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} [NeZero d] {τ : Fin d → ℕ+}

variable (𝕜 τ) in
/-- Orthogonal triple decomposition $\mathcal{F}_\#(E, \mathbb{K}) = \mathcal{U} \oplus^\perp
\mathcal{E} \oplus^\perp \mathcal{J}$ on a periodic Cartesian lattice network. -/
theorem isOrthogonalTriple_lattice : IsOrthogonalTriple (latU 𝕜 τ) (latE 𝕜 τ) (latJ 𝕜 τ) :=
  ⟨Submodule.isClosed_of_finiteDimensional _, Submodule.isClosed_of_finiteDimensional _,
    Submodule.isClosed_of_finiteDimensional _, isOrtho_latU_latE 𝕜 τ, isOrtho_latU_latJ 𝕜 τ,
    isOrtho_latE_latJ 𝕜 τ, latU_sup_latE_sup_latJ_eq_top 𝕜 τ⟩

variable (𝕜 τ) in
/-- Orthogonal projection `PeriodicEdgeSpace 𝕜 τ →L[𝕜] ↥(latU 𝕜 τ)` realizing the edge cell
average $\Gamma_0$. -/
def perEdgeAvgToU : PeriodicEdgeSpace 𝕜 τ →L[𝕜] ↥(latU 𝕜 τ) :=
  (isOrthogonalTriple_lattice 𝕜 τ).orthoTo₀

theorem perEdgeAvgToU_def :
    perEdgeAvgToU 𝕜 τ = (isOrthogonalTriple_lattice 𝕜 τ).orthoTo₀ := by rw [perEdgeAvgToU]

@[simp, grind =]
theorem coe_perEdgeAvgToU_apply (f : PeriodicEdgeSpace 𝕜 τ) :
    (perEdgeAvgToU 𝕜 τ f : PeriodicEdgeSpace 𝕜 τ) = perEdgeAvg 𝕜 τ f := by
  rw [perEdgeAvgToU_def, IsOrthogonalTriple.coe_orthoTo₀_apply, IsOrthogonalTriple.orthoProj₀_def,
    starProjection_latU]

@[simp, grind =]
theorem perEdgeAvgToU_apply_coe (U : ↥(latU 𝕜 τ)) :
    perEdgeAvgToU 𝕜 τ (U : PeriodicEdgeSpace 𝕜 τ) = U :=
  (isOrthogonalTriple_lattice 𝕜 τ).orthoTo₀_apply_coe₀ U

@[simp, grind =]
theorem perEdgeAvgToU_apply_coe_latE (V : ↥(latE 𝕜 τ)) :
    perEdgeAvgToU 𝕜 τ (V : PeriodicEdgeSpace 𝕜 τ) = 0 :=
  (isOrthogonalTriple_lattice 𝕜 τ).orthoTo₀_apply_coe₁ V

@[simp, grind =]
theorem perEdgeAvgToU_apply_coe_latJ (J : ↥(latJ 𝕜 τ)) :
    perEdgeAvgToU 𝕜 τ (J : PeriodicEdgeSpace 𝕜 τ) = 0 :=
  (isOrthogonalTriple_lattice 𝕜 τ).orthoTo₀_apply_coe₂ J

theorem perEdgeAvgToU_eq_zero_of_mem_orthogonal {f : PeriodicEdgeSpace 𝕜 τ}
    (hf : f ∈ (latU 𝕜 τ)ᗮ) : perEdgeAvgToU 𝕜 τ f = 0 := by
  apply Subtype.ext
  rw [coe_perEdgeAvgToU_apply, ← starProjection_latU, Submodule.coe_zero]
  have horth : (latU 𝕜 τ).starProjection f ∈ (latU 𝕜 τ)ᗮ := by
    have hsub := (latU 𝕜 τ)ᗮ.sub_mem hf ((latU 𝕜 τ).sub_starProjection_mem_orthogonal f)
    rwa [sub_sub_cancel] at hsub
  exact inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal ((latU 𝕜 τ).starProjection_apply_mem f) horth)

/-- Solution predicate for the lattice `Z`-problem at $V_0 \in \mathcal{U}$:
$I_0 + I = \sigma(V_0 + V)$ with $(I_0, V, I) \in \mathcal{U} \times \mathcal{E} \times
\mathcal{J}$. -/
def IsLatticeZSolution (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ : ↥(latU 𝕜 τ)) (sol : ↥(latU 𝕜 τ) × ↥(latE 𝕜 τ) × ↥(latJ 𝕜 τ)) : Prop :=
  IsZSolution (isOrthogonalTriple_lattice 𝕜 τ) σ V₀ sol

theorem isLatticeZSolution_def (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ : ↥(latU 𝕜 τ)) (sol : ↥(latU 𝕜 τ) × ↥(latE 𝕜 τ) × ↥(latJ 𝕜 τ)) :
    IsLatticeZSolution σ V₀ sol = IsZSolution (isOrthogonalTriple_lattice 𝕜 τ) σ V₀ sol := by
  rw [IsLatticeZSolution]

@[grind =]
theorem isLatticeZSolution_iff (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ : ↥(latU 𝕜 τ)) (sol : ↥(latU 𝕜 τ) × ↥(latE 𝕜 τ) × ↥(latJ 𝕜 τ)) :
    IsLatticeZSolution σ V₀ sol ↔
      (sol.1 : PeriodicEdgeSpace 𝕜 τ) + (sol.2.2 : PeriodicEdgeSpace 𝕜 τ) =
        σ ((V₀ : PeriodicEdgeSpace 𝕜 τ) + (sol.2.1 : PeriodicEdgeSpace 𝕜 τ)) :=
  isZSolution_iff (isOrthogonalTriple_lattice 𝕜 τ) σ V₀ sol

/-- Effective operator predicate $\sigma_* \in \mathcal{L}(\mathcal{U})$ for the lattice
`Z`-problem: $I_0 = \sigma_* V_0$ for every solution $(I_0, V, I)$ at $V_0$. -/
def IsLatticeEffectiveOp (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ)) : Prop :=
  IsEffectiveOp (isOrthogonalTriple_lattice 𝕜 τ) σ σ_star

theorem isLatticeEffectiveOp_def (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ)) :
    IsLatticeEffectiveOp σ σ_star =
      IsEffectiveOp (isOrthogonalTriple_lattice 𝕜 τ) σ σ_star := by
  rw [IsLatticeEffectiveOp]

@[grind =]
theorem isLatticeEffectiveOp_iff (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ)) :
    IsLatticeEffectiveOp σ σ_star ↔
      ∀ (V₀ I₀ : ↥(latU 𝕜 τ)) (V : ↥(latE 𝕜 τ)) (I : ↥(latJ 𝕜 τ)),
        IsLatticeZSolution σ V₀ (I₀, V, I) → I₀ = σ_star V₀ := Iff.rfl

/-- Generalized Schur-complement effective operator $\sigma_* = \sigma_{00} - \sigma_{01}
\sigma_{11}^+ \sigma_{10}$ of the lattice `Z`-problem. -/
def latticeEffectiveOp (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ) :
    ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ) :=
  relaxedEffectiveOp (isOrthogonalTriple_lattice 𝕜 τ) σ

theorem latticeEffectiveOp_def (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ) :
    latticeEffectiveOp σ = relaxedEffectiveOp (isOrthogonalTriple_lattice 𝕜 τ) σ := by
  rw [latticeEffectiveOp]

theorem latticeEffectiveOp_eq_sub (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ) :
    latticeEffectiveOp σ =
      zBlock00 (isOrthogonalTriple_lattice 𝕜 τ) σ -
        zBlock01 (isOrthogonalTriple_lattice 𝕜 τ) σ ∘L
          pinv (zBlock11 (isOrthogonalTriple_lattice 𝕜 τ) σ) ∘L
          zBlock10 (isOrthogonalTriple_lattice 𝕜 τ) σ := by
  rw [latticeEffectiveOp_def, relaxedEffectiveOp_eq_sub]

@[simp, grind =]
theorem latticeEffectiveOp_apply (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ : ↥(latU 𝕜 τ)) :
    latticeEffectiveOp σ V₀ =
      zBlock00 (isOrthogonalTriple_lattice 𝕜 τ) σ V₀ -
        zBlock01 (isOrthogonalTriple_lattice 𝕜 τ) σ
          (pinv (zBlock11 (isOrthogonalTriple_lattice 𝕜 τ) σ)
            (zBlock10 (isOrthogonalTriple_lattice 𝕜 τ) σ V₀)) := by
  rw [latticeEffectiveOp_def, relaxedEffectiveOp_apply]

/-- Complete parametrization of solutions $(I_0, V, I)$ to the lattice `Z`-problem at $V_0$ under
$\sigma \ge 0$. -/
theorem isLatticeZSolution_iff_relaxed
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ)
    (V₀ I₀ : ↥(latU 𝕜 τ)) (V : ↥(latE 𝕜 τ)) (I : ↥(latJ 𝕜 τ)) :
    IsLatticeZSolution σ V₀ (I₀, V, I) ↔
      I₀ = latticeEffectiveOp σ V₀ ∧
      (∃ K ∈ LinearMap.ker (zBlock11 (isOrthogonalTriple_lattice 𝕜 τ) σ).toLinearMap,
        V = -pinv (zBlock11 (isOrthogonalTriple_lattice 𝕜 τ) σ)
          (zBlock10 (isOrthogonalTriple_lattice 𝕜 τ) σ V₀) + K) ∧
      I = zBlock20 (isOrthogonalTriple_lattice 𝕜 τ) σ V₀ +
        zBlock21 (isOrthogonalTriple_lattice 𝕜 τ) σ V := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_lattice 𝕜 τ) hσ
  rw [isLatticeZSolution_def, latticeEffectiveOp_def]
  exact isZSolution_iff_relaxed (isOrthogonalTriple_lattice 𝕜 τ)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) V₀ I₀ V I

/-- Existence of a lattice `Z`-problem solution at every $V_0 \in \mathcal{U}$ under $0 \le \sigma$.
-/
theorem exists_latticeZSolution
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ)
    (V₀ : ↥(latU 𝕜 τ)) :
    ∃ sol : ↥(latU 𝕜 τ) × ↥(latE 𝕜 τ) × ↥(latJ 𝕜 τ), IsLatticeZSolution σ V₀ sol := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_lattice 𝕜 τ) hσ
  exact exists_zSolution_of_ker_le_ker (isOrthogonalTriple_lattice 𝕜 τ)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL) V₀

theorem isLatticeEffectiveOp_latticeEffectiveOp
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ) :
    IsLatticeEffectiveOp σ (latticeEffectiveOp σ) := by
  rw [isLatticeEffectiveOp_def, latticeEffectiveOp_def]
  exact (relaxedEffectiveOp_nonneg_and_le_of_nonneg (isOrthogonalTriple_lattice 𝕜 τ) hσ).1

/-- Existence and uniqueness of the lattice effective operator $\sigma_*$ under $0 \le \sigma$. -/
theorem existsUnique_latticeEffectiveOp
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ) :
    ∃! σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ), IsLatticeEffectiveOp σ σ_star := by
  have hUL := zBlockUpperLeft_nonneg (isOrthogonalTriple_lattice 𝕜 τ) hσ
  exact existsUnique_effectiveOp_relaxed (isOrthogonalTriple_lattice 𝕜 τ)
    (isSelfAdjoint_zBlockUpperLeft_of_nonneg _ hUL)
    (ker_zBlock11_le_ker_zBlock01_of_zBlockUpperLeft_nonneg _ hUL)

/-- Variational characterization, self-adjointness, and two-sided Loewner bounds
$0 \le \sigma_* \le \sigma_{00}$ for `latticeEffectiveOp σ` under $0 \le \sigma$. -/
theorem latticeEffectiveOp_nonneg_and_le
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} (hσ : 0 ≤ σ) :
    IsLatticeEffectiveOp σ (latticeEffectiveOp σ) ∧
      IsSelfAdjoint (latticeEffectiveOp σ) ∧
      (∀ V₀ : ↥(latU 𝕜 τ),
        IsLeast (Set.range fun V : ↥(latE 𝕜 τ) ↦
          ⟪(V₀ : PeriodicEdgeSpace 𝕜 τ) + (V : PeriodicEdgeSpace 𝕜 τ),
            σ ((V₀ : PeriodicEdgeSpace 𝕜 τ) + (V : PeriodicEdgeSpace 𝕜 τ))⟫_𝕜)
          ⟪V₀, latticeEffectiveOp σ V₀⟫_𝕜) ∧
      0 ≤ latticeEffectiveOp σ ∧
      latticeEffectiveOp σ ≤ zBlock00 (isOrthogonalTriple_lattice 𝕜 τ) σ := by
  rw [isLatticeEffectiveOp_def, latticeEffectiveOp_def]
  exact relaxedEffectiveOp_nonneg_and_le_of_nonneg (isOrthogonalTriple_lattice 𝕜 τ) hσ

end LatticeZProblem

/-! ### 2. Periodic Ohm's Law, Effective Conductivity, and Main Equivalence Theorem -/

section PeriodicOhmsLaw

section RingSubmodules
variable (𝕜 : Type*) [Ring 𝕜] {d : ℕ} (τ : Fin d → ℕ+)

/-- Submodule $\ker D^\bullet \cap \mathcal{F}_\#(E, \mathbb{K})$ of periodic divergence-free edge
currents. -/
def periodicDivFreeSubmodule : Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) where
  carrier := {I | latticeDiv 𝕜 d ⇑I = 0}
  zero_mem' := map_zero (latticeDiv 𝕜 d)
  add_mem' {I₁ I₂} h₁ h₂ := by
    change latticeDiv 𝕜 d ⇑(I₁ + I₂) = 0
    change latticeDiv 𝕜 d ⇑I₁ = 0 at h₁; change latticeDiv 𝕜 d ⇑I₂ = 0 at h₂
    rw [show (⇑(I₁ + I₂) : LatticeEdge d → 𝕜) = ⇑I₁ + ⇑I₂ from rfl, map_add, h₁, h₂, add_zero]
  smul_mem' c {I} h := by
    change latticeDiv 𝕜 d ⇑(c • I) = 0; change latticeDiv 𝕜 d ⇑I = 0 at h
    rw [show (⇑(c • I) : LatticeEdge d → 𝕜) = c • ⇑I from rfl, map_smul, h, smul_zero]

/-- Submodule $\mathrm{ran}\, D \cap \mathcal{F}_\#(E, \mathbb{K})$ of periodic edge functions
arising as full-lattice gradients $Du$ for $u : \mathbb{Z}^d \to \mathbb{K}$. -/
def periodicGradRangeSubmodule : Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) where
  carrier := {V | ∃ u : (Fin d → ℤ) → 𝕜, latticeGrad 𝕜 d u = ⇑V}
  zero_mem' := ⟨0, map_zero (latticeGrad 𝕜 d)⟩
  add_mem' := by
    rintro V₁ V₂ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
    exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂]; rfl⟩
  smul_mem' := by
    rintro c V ⟨u, hu⟩
    exact ⟨c • u, by rw [map_smul, hu]; rfl⟩

/-- Linear potential $u_{\mathrm{pos}}(x_1, \ldots, x_d) = \sum_{j=1}^d x_j$ on $\mathbb{Z}^d$ whose
full-lattice gradient equals `PeriodicEdgeSpace.constOne`. -/
def posCoordPotential (d : ℕ) : (Fin d → ℤ) → 𝕜 := fun p ↦ ∑ j : Fin d, (p j : 𝕜)

end RingSubmodules

section RingSubmodulesAPI
variable {𝕜 : Type*} [Ring 𝕜] {d : ℕ} {τ : Fin d → ℕ+}

@[simp, grind =]
theorem mem_periodicDivFreeSubmodule {I : PeriodicEdgeSpace 𝕜 τ} :
    I ∈ periodicDivFreeSubmodule 𝕜 τ ↔ latticeDiv 𝕜 d ⇑I = 0 := Iff.rfl

@[simp, grind =]
theorem mem_periodicGradRangeSubmodule {V : PeriodicEdgeSpace 𝕜 τ} :
    V ∈ periodicGradRangeSubmodule 𝕜 τ ↔ ∃ u : (Fin d → ℤ) → 𝕜, latticeGrad 𝕜 d u = ⇑V := Iff.rfl

@[simp, grind =]
theorem posCoordPotential_apply (p : Fin d → ℤ) :
    posCoordPotential 𝕜 d p = ∑ j : Fin d, (p j : 𝕜) := by
  rw [posCoordPotential]

theorem latticeGrad_posCoordPotential :
    latticeGrad 𝕜 d (posCoordPotential 𝕜 d) = ⇑(PeriodicEdgeSpace.constOne 𝕜 τ) := by
  ext e
  rw [latticeGrad_apply, posCoordPotential_apply, posCoordPotential_apply,
    PeriodicEdgeSpace.constOne_apply, ← Finset.sum_sub_distrib]
  have hcoord : ∀ j : Fin d,
      (e.head j : 𝕜) - (e.tail j : 𝕜) = if j = e.2 then (1 : 𝕜) else 0 := fun j ↦ by
    have he := congrFun (LatticeEdge.head_sub_tail e) j
    rw [Pi.sub_apply] at he
    have hj : (e.head j : ℤ) - (e.tail j : ℤ) = (Pi.single e.2 (1 : ℤ) : Fin d → ℤ) j := he
    have hjc : ((e.head j : ℤ) : 𝕜) - ((e.tail j : ℤ) : 𝕜) =
        (((Pi.single e.2 (1 : ℤ) : Fin d → ℤ) j : ℤ) : 𝕜) := by
      rw [← Int.cast_sub, hj]
    rw [hjc, Pi.single_apply]
    by_cases hje : j = e.2 <;> simp [hje]
  simp only [hcoord, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem constOne_mem_periodicGradRangeSubmodule :
    PeriodicEdgeSpace.constOne 𝕜 τ ∈ periodicGradRangeSubmodule 𝕜 τ :=
  ⟨posCoordPotential 𝕜 d, latticeGrad_posCoordPotential⟩

end RingSubmodulesAPI

section PeriodicOhmsLawHilbert
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {τ : Fin d → ℕ+}

variable (𝕜 τ) in
/-- Identification $\ker D^\bullet \cap \mathcal{F}_\#(E, \mathbb{K}) = \ker (D^\bullet)_\#$. -/
theorem periodicDivFreeSubmodule_eq_ker_perDiv :
    periodicDivFreeSubmodule 𝕜 τ = LinearMap.ker (perDiv 𝕜 τ).toLinearMap := by
  ext I
  rw [mem_periodicDivFreeSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ← coe_perDiv]
  exact ⟨fun h ↦ PeriodicNodeSpace.ext (congrFun h), fun h ↦ congrArg DFunLike.coe h⟩

variable [NeZero d]

variable (𝕜 τ) in
/-- Lemma `\label{prop:PeriodicVoltCurrentSpBreakdown}`(1):
$\ker D^\bullet \cap \mathcal{F}_\#(E, \mathbb{K}) = \ker (D^\bullet)_\# =
\mathcal{U} \oplus^\perp \mathcal{J}$. -/
theorem periodicDivFreeSubmodule_eq_latU_sup_latJ :
    periodicDivFreeSubmodule 𝕜 τ = latU 𝕜 τ ⊔ latJ 𝕜 τ :=
  (periodicDivFreeSubmodule_eq_ker_perDiv 𝕜 τ).trans (latU_sup_latJ_eq_ker_perDiv 𝕜 τ).symm

variable (𝕜 τ) in
/-- Lemma `\label{prop:PeriodicVoltCurrentSpBreakdown}`(2):
$\mathcal{U} \oplus^\perp \mathcal{E} \le \mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K})$. -/
theorem latU_sup_latE_le_periodicGradRangeSubmodule :
    latU 𝕜 τ ⊔ latE 𝕜 τ ≤ periodicGradRangeSubmodule 𝕜 τ := by
  refine sup_le ?_ ?_
  · rw [latU_eq_span_constOne, Submodule.span_le, Set.singleton_subset_iff]
    exact constOne_mem_periodicGradRangeSubmodule
  · intro V hV; obtain ⟨u, -, rfl⟩ := hV; exact ⟨⇑u, rfl⟩

/-- Periodic Ohm's law for `(V, I) : PeriodicEdgeSpace 𝕜 τ`: $I = \sigma V$ with
$I \in \ker D^\bullet \cap \mathcal{F}_\#(E, \mathbb{K})$ and
$V \in \mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K})$. -/
def IsPeriodicOhmsLaw (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V I : PeriodicEdgeSpace 𝕜 τ) : Prop :=
  I = σ V ∧ I ∈ periodicDivFreeSubmodule 𝕜 τ ∧ V ∈ periodicGradRangeSubmodule 𝕜 τ

omit [NeZero d] in
theorem isPeriodicOhmsLaw_def (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V I : PeriodicEdgeSpace 𝕜 τ) :
    IsPeriodicOhmsLaw σ V I =
      (I = σ V ∧ I ∈ periodicDivFreeSubmodule 𝕜 τ ∧ V ∈ periodicGradRangeSubmodule 𝕜 τ) := by
  rw [IsPeriodicOhmsLaw]

omit [NeZero d] in
@[simp, grind =]
theorem isPeriodicOhmsLaw_iff (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V I : PeriodicEdgeSpace 𝕜 τ) :
    IsPeriodicOhmsLaw σ V I ↔
      I = σ V ∧ I ∈ periodicDivFreeSubmodule 𝕜 τ ∧ V ∈ periodicGradRangeSubmodule 𝕜 τ := by
  rw [IsPeriodicOhmsLaw]

/-- Effective conductivity function $\sigma_{\mathrm{eff}} : \mathcal{U} \to \mathcal{U}$
for the periodic lattice electrical network. -/
def IsLatticeEffectiveConductivity (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ)) : Prop :=
  ∀ V I : PeriodicEdgeSpace 𝕜 τ,
    IsPeriodicOhmsLaw σ V I → perEdgeAvgToU 𝕜 τ I = σ_eff (perEdgeAvgToU 𝕜 τ V)

theorem isLatticeEffectiveConductivity_def
    (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ)) :
    IsLatticeEffectiveConductivity σ σ_eff =
      (∀ V I : PeriodicEdgeSpace 𝕜 τ,
        IsPeriodicOhmsLaw σ V I → perEdgeAvgToU 𝕜 τ I = σ_eff (perEdgeAvgToU 𝕜 τ V)) := by
  rw [IsLatticeEffectiveConductivity]

@[simp, grind =]
theorem isLatticeEffectiveConductivity_iff
    (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ)) :
    IsLatticeEffectiveConductivity σ σ_eff ↔
      ∀ V I : PeriodicEdgeSpace 𝕜 τ,
        IsPeriodicOhmsLaw σ V I → perEdgeAvgToU 𝕜 τ I = σ_eff (perEdgeAvgToU 𝕜 τ V) := by
  rw [IsLatticeEffectiveConductivity]

/-- Lemma `\label{lem:PeriodicVoltCurrentSpBreakdown2}`: every solution $(I_0, V, I)$ of the
lattice `Z`-problem at $V_0 \in \mathcal{U}$ produces a voltage-current pair
$(V_0 + V, I_0 + I)$ satisfying the periodic Ohm's law. -/
theorem isPeriodicOhmsLaw_of_isLatticeZSolution
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ} {V₀ I₀ : ↥(latU 𝕜 τ)}
    {V : ↥(latE 𝕜 τ)} {I : ↥(latJ 𝕜 τ)}
    (hsol : IsLatticeZSolution σ V₀ (I₀, V, I)) :
    ((V₀ : PeriodicEdgeSpace 𝕜 τ) + (V : PeriodicEdgeSpace 𝕜 τ) ∈
        periodicGradRangeSubmodule 𝕜 τ) ∧
      ((I₀ : PeriodicEdgeSpace 𝕜 τ) + (I : PeriodicEdgeSpace 𝕜 τ) ∈
        periodicDivFreeSubmodule 𝕜 τ) ∧
      IsPeriodicOhmsLaw σ ((V₀ : PeriodicEdgeSpace 𝕜 τ) + (V : PeriodicEdgeSpace 𝕜 τ))
        ((I₀ : PeriodicEdgeSpace 𝕜 τ) + (I : PeriodicEdgeSpace 𝕜 τ)) := by
  have hV : (V₀ : PeriodicEdgeSpace 𝕜 τ) + (V : PeriodicEdgeSpace 𝕜 τ) ∈
      periodicGradRangeSubmodule 𝕜 τ :=
    latU_sup_latE_le_periodicGradRangeSubmodule 𝕜 τ (Submodule.add_mem_sup V₀.2 V.2)
  have hI : (I₀ : PeriodicEdgeSpace 𝕜 τ) + (I : PeriodicEdgeSpace 𝕜 τ) ∈
      periodicDivFreeSubmodule 𝕜 τ := by
    rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]
    exact Submodule.add_mem_sup I₀.2 I.2
  exact ⟨hV, hI, (isLatticeZSolution_iff σ V₀ (I₀, V, I)).mp hsol, hI, hV⟩

/-- Sharper upper-left symmetric version of `\label{ThmMainResultEffCondEqsEffOpLatticeZProb}`:
if an effective conductivity function $\sigma_{\mathrm{eff}}$ exists and the upper-left
$2 \times 2$ block of $\sigma$ is self-adjoint, then the lattice effective operator $\sigma_*$
exists, is unique, and satisfies $\sigma_{\mathrm{eff}} = \sigma_*$ (in particular,
$\sigma_{\mathrm{eff}}$ is automatically bounded linear). -/
theorem lattice_effectiveConductivity_eq_effectiveOp_of_isSymmetric_upperLeft
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ}
    {σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ)}
    (heff : IsLatticeEffectiveConductivity σ σ_eff)
    (hsa : (zBlockUpperLeft (isOrthogonalTriple_lattice 𝕜 τ) σ :
      WithLp 2 (↥(latU 𝕜 τ) × ↥(latE 𝕜 τ)) →ₗ[𝕜]
        WithLp 2 (↥(latU 𝕜 τ) × ↥(latE 𝕜 τ))).IsSymmetric) :
    (∃! σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ), IsLatticeEffectiveOp σ σ_star) ∧
      ∀ σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ),
        IsLatticeEffectiveOp σ σ_star → σ_eff = ⇑σ_star := by
  have hH := isOrthogonalTriple_lattice 𝕜 τ
  have hzero : ∀ sol : ↥(latU 𝕜 τ) × ↥(latE 𝕜 τ) × ↥(latJ 𝕜 τ),
      IsZSolution hH σ 0 sol → sol.1 = 0 := by
    rintro ⟨I₀, V, I⟩ hsol
    have hohm := (isPeriodicOhmsLaw_of_isLatticeZSolution hsol).2.2
    have h0ohm : IsPeriodicOhmsLaw σ 0 0 := ⟨(map_zero σ).symm, zero_mem _, zero_mem _⟩
    have h_I0 : I₀ = σ_eff 0 := by
      simpa only [Submodule.coe_zero, zero_add, map_add, perEdgeAvgToU_apply_coe,
        perEdgeAvgToU_apply_coe_latE, perEdgeAvgToU_apply_coe_latJ, add_zero] using
        heff _ _ hohm
    have h_0 : (0 : ↥(latU 𝕜 τ)) = σ_eff 0 := by
      simpa only [map_zero] using heff 0 0 h0ohm
    exact h_I0.trans h_0.symm
  have htfae := effectiveOp_finiteDimensional_tfae hH σ hsa
  have hker : LinearMap.ker (zBlock11 hH σ : ↥(latE 𝕜 τ) →ₗ[𝕜] ↥(latE 𝕜 τ)) ≤
      LinearMap.ker (zBlock01 hH σ : ↥(latE 𝕜 τ) →ₗ[𝕜] ↥(latU 𝕜 τ)) :=
    (htfae _ (by simp) _ (by simp)).mp hzero
  have huniq : ∃! σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ), IsLatticeEffectiveOp σ σ_star :=
    existsUnique_effectiveOp_of_ker_le_ker hH σ hsa hker
  refine ⟨huniq, fun σ_star hstar ↦ ?_⟩
  funext V₀
  have hV₀ : V₀ ∈ vecZDomain hH.isTernaryDirectSum hH.isTernaryDirectSum (σ : _ →ₗ[𝕜] _) :=
    (vecZDomain_eq_top_of_ker_le_ker hH σ hsa hker).symm ▸ trivial
  obtain ⟨⟨I₀, V, I⟩, hsol⟩ := mem_vecZDomain_iff.mp hV₀
  have hohm := (isPeriodicOhmsLaw_of_isLatticeZSolution hsol).2.2
  have heff_val : σ_eff V₀ = I₀ := by
    have h1 := heff _ _ hohm
    simp only [map_add, perEdgeAvgToU_apply_coe, perEdgeAvgToU_apply_coe_latE,
      perEdgeAvgToU_apply_coe_latJ, add_zero] at h1
    exact h1.symm
  have hstar_val : I₀ = σ_star V₀ := hstar V₀ I₀ V I hsol
  exact heff_val.trans hstar_val

/-- Theorem `\label{ThmMainResultEffCondEqsEffOpLatticeZProb}`: if an effective conductivity
$\sigma_{\mathrm{eff}} : \mathcal{U} \to \mathcal{U}$ exists and $\sigma^* = \sigma$, then an
effective operator $\sigma_*$ of the lattice `Z`-problem exists, is unique, and equals
$\sigma_{\mathrm{eff}}$. -/
theorem lattice_effectiveConductivity_eq_effectiveOp
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ}
    {σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ)}
    (heff : IsLatticeEffectiveConductivity σ σ_eff) (hσ : IsSelfAdjoint σ) :
    (∃! σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ), IsLatticeEffectiveOp σ σ_star) ∧
      ∀ σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ),
        IsLatticeEffectiveOp σ σ_star → σ_eff = ⇑σ_star :=
  lattice_effectiveConductivity_eq_effectiveOp_of_isSymmetric_upperLeft heff
    (isSymmetric_zBlockUpperLeft_of_isSelfAdjoint (isOrthogonalTriple_lattice 𝕜 τ) hσ)

/-- Under $0 \le \sigma$, any lattice effective conductivity $\sigma_{\mathrm{eff}}$ equals
`latticeEffectiveOp σ`. -/
theorem lattice_effectiveConductivity_eq_latticeEffectiveOp_of_nonneg
    {σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ}
    {σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ)}
    (heff : IsLatticeEffectiveConductivity σ σ_eff) (hσ : 0 ≤ σ) :
    σ_eff = ⇑(latticeEffectiveOp σ) :=
  (lattice_effectiveConductivity_eq_effectiveOp heff
    (nonneg_iff_isPositive.mp hσ).isSelfAdjoint).2 (latticeEffectiveOp σ)
    (isLatticeEffectiveOp_latticeEffectiveOp hσ)

end PeriodicOhmsLawHilbert

end PeriodicOhmsLaw

/-! ### 3. Necessary and Sufficient Kernel Condition for Effective Conductivity Existence -/

section ExistenceCriterion

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} [NeZero d] {τ : Fin d → ℕ+}

variable (𝕜 τ) in
/-- The complementary periodic gradient space $\mathcal{V} = (\mathrm{ran}\,D \cap
\mathcal{F}_\#(E, \mathbb{K})) \overset{\perp}{\ominus} \mathcal{U} =
(\mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K})) \cap \mathcal{U}^\perp$. -/
def latV : Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) :=
  periodicGradRangeSubmodule 𝕜 τ ⊓ (latU 𝕜 τ)ᗮ

variable (𝕜 τ) in
/-- Orthogonal complement $\mathcal{W} = (\mathrm{ran}\,D \cap \mathcal{F}_\#(E,
\mathbb{K}))^\perp$ inside $\mathcal{F}_\#(E, \mathbb{K})$. -/
def latW : Submodule 𝕜 (PeriodicEdgeSpace 𝕜 τ) :=
  (periodicGradRangeSubmodule 𝕜 τ)ᗮ

theorem latV_def : latV 𝕜 τ = periodicGradRangeSubmodule 𝕜 τ ⊓ (latU 𝕜 τ)ᗮ := by rw [latV]

omit [NeZero d] in
theorem latW_def : latW 𝕜 τ = (periodicGradRangeSubmodule 𝕜 τ)ᗮ := by rw [latW]

@[simp, grind =]
theorem mem_latV {V : PeriodicEdgeSpace 𝕜 τ} :
    V ∈ latV 𝕜 τ ↔ V ∈ periodicGradRangeSubmodule 𝕜 τ ∧ V ∈ (latU 𝕜 τ)ᗮ := Iff.rfl

omit [NeZero d] in
@[simp, grind =]
theorem mem_latW {W : PeriodicEdgeSpace 𝕜 τ} :
    W ∈ latW 𝕜 τ ↔ W ∈ (periodicGradRangeSubmodule 𝕜 τ)ᗮ := Iff.rfl

variable (𝕜 τ) in
/-- Inclusion $\mathcal{U} \le \mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K})$. -/
theorem latU_le_periodicGradRangeSubmodule : latU 𝕜 τ ≤ periodicGradRangeSubmodule 𝕜 τ :=
  le_sup_left.trans (latU_sup_latE_le_periodicGradRangeSubmodule 𝕜 τ)

variable (𝕜 τ) in
/-- Decomposition $\mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K}) =
\mathcal{U} \oplus^\perp \mathcal{V}$. -/
theorem latU_sup_latV_eq_periodicGradRangeSubmodule :
    latU 𝕜 τ ⊔ latV 𝕜 τ = periodicGradRangeSubmodule 𝕜 τ := by
  refine le_antisymm (sup_le (latU_le_periodicGradRangeSubmodule 𝕜 τ) inf_le_left) ?_
  intro V hV
  let U₀ : PeriodicEdgeSpace 𝕜 τ := (latU 𝕜 τ).starProjection V
  have hU₀ : U₀ ∈ latU 𝕜 τ := (latU 𝕜 τ).starProjection_apply_mem V
  have hV₁ : V - U₀ ∈ latV 𝕜 τ :=
    ⟨(periodicGradRangeSubmodule 𝕜 τ).sub_mem hV (latU_le_periodicGradRangeSubmodule 𝕜 τ hU₀),
      (latU 𝕜 τ).sub_starProjection_mem_orthogonal V⟩
  exact add_sub_cancel U₀ V ▸ Submodule.add_mem_sup hU₀ hV₁

variable (𝕜 τ) in
/-- Orthogonal triple decomposition $\mathcal{F}_\#(E, \mathbb{K}) =
\mathcal{U} \oplus^\perp \mathcal{V} \oplus^\perp \mathcal{W}$. -/
theorem isOrthogonalTriple_latticeGradSplit :
    IsOrthogonalTriple (latU 𝕜 τ) (latV 𝕜 τ) (latW 𝕜 τ) := by
  have hUV : latU 𝕜 τ ⟂ latV 𝕜 τ :=
    (Submodule.isOrtho_iff_le.mpr (show latV 𝕜 τ ≤ (latU 𝕜 τ)ᗮ from inf_le_right)).symm
  have hUW : latU 𝕜 τ ⟂ latW 𝕜 τ := Submodule.isOrtho_iff_le.mpr
    ((latU_le_periodicGradRangeSubmodule 𝕜 τ).trans
      (periodicGradRangeSubmodule 𝕜 τ).le_orthogonal_orthogonal)
  have hVW : latV 𝕜 τ ⟂ latW 𝕜 τ := Submodule.isOrtho_iff_le.mpr
    (inf_le_left.trans (periodicGradRangeSubmodule 𝕜 τ).le_orthogonal_orthogonal)
  have htop : latU 𝕜 τ ⊔ latV 𝕜 τ ⊔ latW 𝕜 τ = ⊤ := by
    rw [latU_sup_latV_eq_periodicGradRangeSubmodule, latW_def]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  exact ⟨Submodule.isClosed_of_finiteDimensional _, Submodule.isClosed_of_finiteDimensional _,
    Submodule.isClosed_of_finiteDimensional _, hUV, hUW, hVW, htop⟩

/-- Bridge between periodic Ohm's law `(V, I)` and vector-space `Z`-problem solutions on
$(\mathcal{U}, \mathcal{V}, \mathcal{W}) \to (\mathcal{U}, \mathcal{E}, \mathcal{J})$. -/
private lemma isVecZSolution_gradSplit_iff_isPeriodicOhmsLaw
    (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ)
    (V₀ I₀ : ↥(latU 𝕜 τ)) (V₁ : ↥(latV 𝕜 τ)) (I₂ : ↥(latJ 𝕜 τ)) :
    IsVecZSolution (isOrthogonalTriple_latticeGradSplit 𝕜 τ).isTernaryDirectSum
        (isOrthogonalTriple_lattice 𝕜 τ).isTernaryDirectSum
        (σ : PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] PeriodicEdgeSpace 𝕜 τ) V₀ (I₀, V₁, I₂) ↔
      IsPeriodicOhmsLaw σ ((V₀ : PeriodicEdgeSpace 𝕜 τ) + (V₁ : PeriodicEdgeSpace 𝕜 τ))
        ((I₀ : PeriodicEdgeSpace 𝕜 τ) + (I₂ : PeriodicEdgeSpace 𝕜 τ)) := by
  rw [isVecZSolution_iff, isPeriodicOhmsLaw_iff]
  refine ⟨fun h ↦ ⟨h, ?_, ?_⟩, fun ⟨h, _, _⟩ ↦ h⟩
  · rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]; exact Submodule.add_mem_sup I₀.2 I₂.2
  · rw [← latU_sup_latV_eq_periodicGradRangeSubmodule]; exact Submodule.add_mem_sup V₀.2 V₁.2

private lemma ker_starProjection_le_iff_ker_vecZBlock_le
    (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ) :
    LinearMap.ker ((latE 𝕜 τ).starProjection ∘L σ ∘L (latV 𝕜 τ).starProjection).toLinearMap ≤
      LinearMap.ker ((latU 𝕜 τ).starProjection ∘L σ ∘L (latV 𝕜 τ).starProjection).toLinearMap ↔
    LinearMap.ker (vecZBlock11 (isOrthogonalTriple_latticeGradSplit 𝕜 τ).isTernaryDirectSum
      (isOrthogonalTriple_lattice 𝕜 τ).isTernaryDirectSum
      (σ : PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] PeriodicEdgeSpace 𝕜 τ)) ≤
    LinearMap.ker (vecZBlock01 (isOrthogonalTriple_latticeGradSplit 𝕜 τ).isTernaryDirectSum
      (isOrthogonalTriple_lattice 𝕜 τ).isTernaryDirectSum
      (σ : PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] PeriodicEdgeSpace 𝕜 τ)) := by
  set hV := (isOrthogonalTriple_latticeGradSplit 𝕜 τ).isTernaryDirectSum
  set hW := (isOrthogonalTriple_lattice 𝕜 τ).isTernaryDirectSum
  set hL := isOrthogonalTriple_lattice 𝕜 τ
  have h01 (v₁ : ↥(latV 𝕜 τ)) :
      (vecZBlock01 hV hW σ.toLinearMap v₁ : PeriodicEdgeSpace 𝕜 τ) =
        (latU 𝕜 τ).starProjection (σ (v₁ : PeriodicEdgeSpace 𝕜 τ)) := by
    have h0 : ternaryTo₀ hW (σ (v₁ : PeriodicEdgeSpace 𝕜 τ)) =
        hL.orthoTo₀ (σ (v₁ : PeriodicEdgeSpace 𝕜 τ)) :=
      (congrArg (fun f : PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] ↥(latU 𝕜 τ) ↦
        f (σ (v₁ : PeriodicEdgeSpace 𝕜 τ))) hL.toLinearMap_orthoTo₀).symm
    rw [vecZBlock01_apply, coe_coe, h0, IsOrthogonalTriple.coe_orthoTo₀_apply,
      IsOrthogonalTriple.orthoProj₀_def]
  have h11 (v₁ : ↥(latV 𝕜 τ)) :
      (vecZBlock11 hV hW σ.toLinearMap v₁ : PeriodicEdgeSpace 𝕜 τ) =
        (latE 𝕜 τ).starProjection (σ (v₁ : PeriodicEdgeSpace 𝕜 τ)) := by
    have h1 : ternaryTo₁ hW (σ (v₁ : PeriodicEdgeSpace 𝕜 τ)) =
        hL.orthoTo₁ (σ (v₁ : PeriodicEdgeSpace 𝕜 τ)) :=
      (congrArg (fun f : PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] ↥(latE 𝕜 τ) ↦
        f (σ (v₁ : PeriodicEdgeSpace 𝕜 τ))) hL.toLinearMap_orthoTo₁).symm
    rw [vecZBlock11_apply, coe_coe, h1, IsOrthogonalTriple.coe_orthoTo₁_apply,
      IsOrthogonalTriple.orthoProj₁_def]
  constructor
  · intro hker v₁ hv₁
    rw [LinearMap.mem_ker] at hv₁ ⊢
    have hv_ker : (v₁ : PeriodicEdgeSpace 𝕜 τ) ∈ LinearMap.ker
        ((latE 𝕜 τ).starProjection ∘L σ ∘L (latV 𝕜 τ).starProjection).toLinearMap := by
      rw [LinearMap.mem_ker, coe_coe, comp_apply, comp_apply,
        Submodule.starProjection_eq_self_iff.mpr v₁.2, ← h11 v₁, hv₁, Submodule.coe_zero]
    have hu_ker := hker hv_ker
    rw [LinearMap.mem_ker, coe_coe, comp_apply, comp_apply,
      Submodule.starProjection_eq_self_iff.mpr v₁.2, ← h01 v₁] at hu_ker
    exact Subtype.ext hu_ker
  · intro hker x hx
    rw [LinearMap.mem_ker, coe_coe, comp_apply, comp_apply] at hx ⊢
    let v₁ : ↥(latV 𝕜 τ) := ⟨(latV 𝕜 τ).starProjection x, (latV 𝕜 τ).starProjection_apply_mem x⟩
    have hv₁ : v₁ ∈ LinearMap.ker (vecZBlock11 hV hW σ.toLinearMap) := by
      rw [LinearMap.mem_ker]; apply Subtype.ext; rw [h11 v₁, Submodule.coe_zero]; exact hx
    have hu₁ := hker hv₁
    rw [LinearMap.mem_ker] at hu₁
    rw [← h01 v₁, hu₁, Submodule.coe_zero]

/-- Theorem `\label{thm:NecSuffCondEffCondExistLattice}`: an effective conductivity function
$\sigma_{\mathrm{eff}} : \mathcal{U} \to \mathcal{U}$ exists if and only if
$\ker(\Gamma_{\mathcal{E}} \sigma \Gamma_{\mathcal{V}}) \subseteq
\ker(\Gamma_{\mathcal{U}} \sigma \Gamma_{\mathcal{V}})$. -/
theorem exists_isLatticeEffectiveConductivity_iff_ker_starProjection_le
    (σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ) :
    (∃ σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ), IsLatticeEffectiveConductivity σ σ_eff) ↔
      LinearMap.ker ((latE 𝕜 τ).starProjection ∘L σ ∘L (latV 𝕜 τ).starProjection).toLinearMap ≤
        LinearMap.ker
          ((latU 𝕜 τ).starProjection ∘L σ ∘L (latV 𝕜 τ).starProjection).toLinearMap := by
  rw [ker_starProjection_le_iff_ker_vecZBlock_le]
  set hV := (isOrthogonalTriple_latticeGradSplit 𝕜 τ).isTernaryDirectSum
  set hW := (isOrthogonalTriple_lattice 𝕜 τ).isTernaryDirectSum
  set σL : PeriodicEdgeSpace 𝕜 τ →ₗ[𝕜] PeriodicEdgeSpace 𝕜 τ := σ.toLinearMap
  have htfae := vecEffectiveOp_tfae hV hW σL
  have hiff : LinearMap.ker (vecZBlock11 hV hW σL) ≤ LinearMap.ker (vecZBlock01 hV hW σL) ↔
      ∃ f : ↥(vecZDomain hV hW σL) → ↥(latU 𝕜 τ), IsVecEffectiveOp hV hW σL f :=
    htfae _ (List.Mem.head _) _ (List.Mem.tail _ (List.Mem.head _))
  rw [hiff]
  constructor
  · rintro ⟨σ_eff, heff⟩
    refine ⟨fun v₀ ↦ σ_eff v₀.1, fun v₀ ⟨I₀, V₁, I₂⟩ hsol ↦ ?_⟩
    have hohm := (isVecZSolution_gradSplit_iff_isPeriodicOhmsLaw σ v₀.1 I₀ V₁ I₂).mp hsol
    have hV_avg : perEdgeAvgToU 𝕜 τ
        ((v₀.1 : PeriodicEdgeSpace 𝕜 τ) + (V₁ : PeriodicEdgeSpace 𝕜 τ)) = v₀.1 := by
      rw [map_add, perEdgeAvgToU_apply_coe, perEdgeAvgToU_eq_zero_of_mem_orthogonal V₁.2.2,
        add_zero]
    have hI_avg : perEdgeAvgToU 𝕜 τ
        ((I₀ : PeriodicEdgeSpace 𝕜 τ) + (I₂ : PeriodicEdgeSpace 𝕜 τ)) = I₀ := by
      rw [map_add, perEdgeAvgToU_apply_coe, perEdgeAvgToU_apply_coe_latJ, add_zero]
    have h1 := heff _ _ hohm
    rwa [hV_avg, hI_avg] at h1
  · rintro ⟨f, hf⟩
    classical
    refine ⟨fun V₀ ↦ if h : V₀ ∈ vecZDomain hV hW σL then f ⟨V₀, h⟩ else 0,
      fun V I ⟨hσV, hI, hVmem⟩ ↦ ?_⟩
    rw [periodicDivFreeSubmodule_eq_latU_sup_latJ] at hI
    rw [← latU_sup_latV_eq_periodicGradRangeSubmodule] at hVmem
    obtain ⟨u₁, hu₁, v₁, hv₁, hV_eq⟩ := Submodule.mem_sup.mp hVmem
    obtain ⟨i₀, hi₀, i₂, hi₂, hI_eq⟩ := Submodule.mem_sup.mp hI
    let V₀ : ↥(latU 𝕜 τ) := ⟨u₁, hu₁⟩
    let V₁ : ↥(latV 𝕜 τ) := ⟨v₁, hv₁⟩
    let I₀ : ↥(latU 𝕜 τ) := ⟨i₀, hi₀⟩
    let I₂ : ↥(latJ 𝕜 τ) := ⟨i₂, hi₂⟩
    have hV_avg : perEdgeAvgToU 𝕜 τ V = V₀ := by
      rw [← hV_eq, map_add, perEdgeAvgToU_apply_coe V₀,
        perEdgeAvgToU_eq_zero_of_mem_orthogonal hv₁.2, add_zero]
    have hI_avg : perEdgeAvgToU 𝕜 τ I = I₀ := by
      rw [← hI_eq, map_add, perEdgeAvgToU_apply_coe I₀, perEdgeAvgToU_apply_coe_latJ I₂, add_zero]
    have hsol : IsVecZSolution hV hW σL V₀ (I₀, V₁, I₂) :=
      (isVecZSolution_gradSplit_iff_isPeriodicOhmsLaw σ V₀ I₀ V₁ I₂).mpr
        ⟨by rw [hI_eq, hV_eq]; exact hσV,
          by rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]; exact Submodule.add_mem_sup I₀.2 I₂.2,
          by rw [← latU_sup_latV_eq_periodicGradRangeSubmodule]
             exact Submodule.add_mem_sup V₀.2 V₁.2⟩
    have hV₀_dom : V₀ ∈ vecZDomain hV hW σL := ⟨(I₀, V₁, I₂), hsol⟩
    simp only [hI_avg, hV_avg, hV₀_dom, ↓reduceDIte]
    exact hf ⟨V₀, hV₀_dom⟩ (I₀, V₁, I₂) hsol

end ExistenceCriterion

/-! ### 4. Examples on the $2 \times 2$ Periodic Square Lattice
(`ExZProbNoOhm`--`ExEffCondLatticeZProbIsContrived`) -/

section TwoByTwoExamples

/-- Linear ramp node potential $u(i, j) = i - j$ on $\mathbb{Z}^2$ from `\label{ExZProbNoOhm}`. -/
def diagLinearPotential (𝕜 : Type*) [Ring 𝕜] : (Fin 2 → ℤ) → 𝕜 :=
  fun p ↦ (p 0 : 𝕜) - (p 1 : 𝕜)

/-- Periodic edge vector $V(e) = +1$ on horizontal edges and $-1$ on vertical edges on
$\mathbb{Z}^2$. -/
def diagGradEdge (𝕜 : Type*) [Ring 𝕜] (τ : Fin 2 → ℕ+) : PeriodicEdgeSpace 𝕜 τ :=
  ⟨fun e ↦ if e.2 = 0 then (1 : 𝕜) else -1, fun _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem diagLinearPotential_apply (𝕜 : Type*) [Ring 𝕜] (p : Fin 2 → ℤ) :
    diagLinearPotential 𝕜 p = (p 0 : 𝕜) - (p 1 : 𝕜) := by
  rw [diagLinearPotential]

@[simp, grind =]
theorem diagGradEdge_apply (𝕜 : Type*) [Ring 𝕜] (τ : Fin 2 → ℕ+) (e : LatticeEdge 2) :
    diagGradEdge 𝕜 τ e = if e.2 = 0 then (1 : 𝕜) else -1 := by
  rw [diagGradEdge]; rfl

theorem diagGradEdge_ne_zero (𝕜 : Type*) [RCLike 𝕜] (τ : Fin 2 → ℕ+) :
    diagGradEdge 𝕜 τ ≠ 0 := by
  intro h0
  have he := DFunLike.congr_fun h0 (0, 0)
  simp only [diagGradEdge_apply, ↓reduceIte, PeriodicEdgeSpace.zero_apply] at he
  exact one_ne_zero he

/-- Identity $D(u) = V$ for $u(i, j) = i - j$ and `diagGradEdge 𝕜 τ`. -/
theorem latticeGrad_diagLinearPotential (𝕜 : Type*) [Ring 𝕜] (τ : Fin 2 → ℕ+) :
    latticeGrad 𝕜 2 (diagLinearPotential 𝕜) = ⇑(diagGradEdge 𝕜 τ) := by
  ext ⟨p, i⟩
  fin_cases i
  · simp [latticeGrad_apply, diagLinearPotential_apply, LatticeEdge.head_mk,
      LatticeEdge.tail_mk]
  · simp [latticeGrad_apply, diagLinearPotential_apply, LatticeEdge.head_mk,
      LatticeEdge.tail_mk]

/-- `diagGradEdge 𝕜 τ` lies in $\mathcal{J} \cap (\mathrm{ran}\,D \cap \mathcal{F}_\#(E,
\mathbb{K}))$ for every $\tau : \mathrm{Fin}\,2 \to \mathbb{N}_+$. -/
theorem diagGradEdge_mem_latJ_inf_periodicGradRangeSubmodule
    (𝕜 : Type*) [RCLike 𝕜] (τ : Fin 2 → ℕ+) :
    diagGradEdge 𝕜 τ ∈ latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ := by
  refine ⟨⟨?_, ?_⟩, ⟨diagLinearPotential 𝕜, latticeGrad_diagLinearPotential 𝕜 τ⟩⟩
  · ext p; simp [perDiv_apply, Fin.sum_univ_two]
  · ext e
    rw [perEdgeAvg_apply, edgeUnitCell_def, Finset.sum_product]
    simp [Fin.sum_univ_two]

/-- Example `\label{ExZProbNoOhm}` on $d = 2$, $\tau = (2, 2)$, $\sigma = 1$: the vector
$V = I = \text{diagGradEdge}$ satisfies the periodic Ohm's law yet $V \notin \mathcal{U}
\oplus^\perp \mathcal{E}$, establishing strictness
$\mathcal{U} \oplus^\perp \mathcal{E} \subsetneq \mathrm{ran}\,D \cap \mathcal{F}_\#$. -/
theorem exZProbNoOhm_twoByTwo (𝕜 : Type*) [RCLike 𝕜] :
    let V := diagGradEdge 𝕜 twoByTwoPeriod
    IsPeriodicOhmsLaw (1 : PeriodicEdgeSpace 𝕜 twoByTwoPeriod →L[𝕜] _) V V ∧
      V ∈ latJ 𝕜 twoByTwoPeriod ∧
      V ∉ latU 𝕜 twoByTwoPeriod ⊔ latE 𝕜 twoByTwoPeriod ∧
      latU 𝕜 twoByTwoPeriod ⊔ latE 𝕜 twoByTwoPeriod <
        periodicGradRangeSubmodule 𝕜 twoByTwoPeriod := by
  let V := diagGradEdge 𝕜 twoByTwoPeriod
  obtain ⟨hVJ, hVgrad⟩ := diagGradEdge_mem_latJ_inf_periodicGradRangeSubmodule 𝕜 twoByTwoPeriod
  have hVIdiv : V ∈ periodicDivFreeSubmodule 𝕜 twoByTwoPeriod := by
    rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]; exact Submodule.mem_sup_right hVJ
  have hV_notMem : V ∉ latU 𝕜 twoByTwoPeriod ⊔ latE 𝕜 twoByTwoPeriod := by
    intro hmem
    have horth : (latU 𝕜 twoByTwoPeriod ⊔ latE 𝕜 twoByTwoPeriod) ⟂ latJ 𝕜 twoByTwoPeriod :=
      (isOrthogonalTriple_lattice 𝕜 twoByTwoPeriod).isOrtho_sup₀₁_two
    exact diagGradEdge_ne_zero 𝕜 twoByTwoPeriod
      (inner_self_eq_zero.mp (horth.inner_eq hmem hVJ))
  have hstrict : latU 𝕜 twoByTwoPeriod ⊔ latE 𝕜 twoByTwoPeriod <
      periodicGradRangeSubmodule 𝕜 twoByTwoPeriod :=
    lt_of_le_of_ne (latU_sup_latE_le_periodicGradRangeSubmodule 𝕜 twoByTwoPeriod)
      fun heq ↦ hV_notMem (heq ▸ hVgrad)
  exact ⟨⟨rfl, hVIdiv, hVgrad⟩, hVJ, hV_notMem, hstrict⟩

/-- Example `\label{ExZProbNoOhmContinued}`: for $d = 2, \tau = (2, 2), \sigma = 1$, the identity
map is the unique effective conductivity and coincides with `latticeEffectiveOp 1`. -/
theorem exZProbNoOhmContinued_twoByTwo (𝕜 : Type*) [RCLike 𝕜] :
    let oneOp : PeriodicEdgeSpace 𝕜 twoByTwoPeriod →L[𝕜] PeriodicEdgeSpace 𝕜 twoByTwoPeriod := 1
    IsLatticeEffectiveConductivity oneOp id ∧
      (1 : ↥(latU 𝕜 twoByTwoPeriod) →L[𝕜] ↥(latU 𝕜 twoByTwoPeriod)) = latticeEffectiveOp oneOp ∧
      ∃! σ_eff : ↥(latU 𝕜 twoByTwoPeriod) → ↥(latU 𝕜 twoByTwoPeriod),
        IsLatticeEffectiveConductivity oneOp σ_eff := by
  let oneOp : PeriodicEdgeSpace 𝕜 twoByTwoPeriod →L[𝕜] PeriodicEdgeSpace 𝕜 twoByTwoPeriod := 1
  have hid : IsLatticeEffectiveConductivity oneOp id := fun V I ⟨hσ, _, _⟩ ↦ by
    rw [hσ, one_apply_eq_self]; rfl
  have hpos : 0 ≤ oneOp :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have heq : (id : ↥(latU 𝕜 twoByTwoPeriod) → ↥(latU 𝕜 twoByTwoPeriod)) =
      ⇑(latticeEffectiveOp oneOp) :=
    lattice_effectiveConductivity_eq_latticeEffectiveOp_of_nonneg hid hpos
  have hop : (1 : ↥(latU 𝕜 twoByTwoPeriod) →L[𝕜] ↥(latU 𝕜 twoByTwoPeriod)) =
      latticeEffectiveOp oneOp := DFunLike.coe_injective heq
  refine ⟨hid, hop, id, hid, fun σ' hσ' ↦ ?_⟩
  funext V₀
  have h0 := hσ' (V₀ : PeriodicEdgeSpace 𝕜 twoByTwoPeriod) (V₀ : PeriodicEdgeSpace 𝕜 twoByTwoPeriod)
    ⟨(one_apply_eq_self _).symm,
      by rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]; exact Submodule.mem_sup_left V₀.2,
      latU_le_periodicGradRangeSubmodule 𝕜 twoByTwoPeriod V₀.2⟩
  simp only [perEdgeAvgToU_apply_coe] at h0
  exact h0.symm

/-- General mechanism of `\label{ExEffCondLatticeZProbIsContrived}`: whenever
$\mathcal{J} \cap (\mathrm{ran}\,D \cap \mathcal{F}_\#(E, \mathbb{K})) \neq \bot$, there
exists a positive semidefinite conductivity $\sigma \ge 0$ having a unique effective operator
$\sigma_*$ (with $\sigma_* \neq 0$) yet admitting no effective conductivity function
$\sigma_{\mathrm{eff}} : \mathcal{U} \to \mathcal{U}$. -/
theorem exists_no_effectiveConductivity_of_latJ_inf_grad_ne_bot
    (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} [NeZero d] (τ : Fin d → ℕ+)
    (hne : latJ 𝕜 τ ⊓ periodicGradRangeSubmodule 𝕜 τ ≠ ⊥) :
    ∃ σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ,
      0 ≤ σ ∧ IsSelfAdjoint σ ∧
      (¬ ∃ σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ), IsLatticeEffectiveConductivity σ σ_eff) ∧
      (∃! σ_star : ↥(latU 𝕜 τ) →L[𝕜] ↥(latU 𝕜 τ), IsLatticeEffectiveOp σ σ_star) ∧
      latticeEffectiveOp σ ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hc0 : PeriodicEdgeSpace.constOne 𝕜 τ ≠ 0 := PeriodicEdgeSpace.constOne_ne_zero
  let I₀ : PeriodicEdgeSpace 𝕜 τ :=
    ((‖PeriodicEdgeSpace.constOne 𝕜 τ‖⁻¹ : ℝ) : 𝕜) • PeriodicEdgeSpace.constOne 𝕜 τ
  let I : PeriodicEdgeSpace 𝕜 τ := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
  have hI₀_mem : I₀ ∈ latU 𝕜 τ := Submodule.smul_mem _ _ constOne_mem_latU
  have hI_memJ : I ∈ latJ 𝕜 τ := Submodule.smul_mem _ _ hw.1
  have hI_memG : I ∈ periodicGradRangeSubmodule 𝕜 τ := Submodule.smul_mem _ _ hw.2
  have hI₀_norm : ‖I₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]
  have hI_norm : ‖I‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hI₀_ne : I₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hI₀_norm]; norm_num)
  have hI₀_I_orth : ⟪I₀, I⟫_𝕜 = 0 := (isOrtho_latU_latJ 𝕜 τ).inner_eq hI₀_mem hI_memJ
  have hI_I₀_orth : ⟪I, I₀⟫_𝕜 = 0 := (isOrtho_latU_latJ 𝕜 τ).symm.inner_eq hI_memJ hI₀_mem
  let σ : PeriodicEdgeSpace 𝕜 τ →L[𝕜] PeriodicEdgeSpace 𝕜 τ :=
    InnerProductSpace.rankOne 𝕜 (I₀ + I) (I₀ + I)
  have hσ_pos : 0 ≤ σ :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)
  have hσ_sa : IsSelfAdjoint σ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hσ_pos).isSelfAdjoint
  have hσ_I₀ : σ I₀ = I₀ + I := by
    rw [show σ I₀ = ⟪I₀ + I, I₀⟫_𝕜 • (I₀ + I) from InnerProductSpace.rankOne_apply _ _ _,
      inner_add_left, hI_I₀_orth, add_zero, inner_self_eq_norm_sq_to_K, hI₀_norm,
      RCLike.ofReal_one, one_pow, one_smul]
  have hσ_I : σ I = I₀ + I := by
    rw [show σ I = ⟪I₀ + I, I⟫_𝕜 • (I₀ + I) from InnerProductSpace.rankOne_apply _ _ _,
      inner_add_left, hI₀_I_orth, zero_add, inner_self_eq_norm_sq_to_K, hI_norm,
      RCLike.ofReal_one, one_pow, one_smul]
  have hno_eff : ¬ ∃ σ_eff : ↥(latU 𝕜 τ) → ↥(latU 𝕜 τ), IsLatticeEffectiveConductivity σ σ_eff := by
    rintro ⟨σ_eff, heff⟩
    have h0 := heff 0 0 ⟨(map_zero σ).symm, zero_mem _, zero_mem _⟩
    have h1 := heff I (I₀ + I)
      ⟨hσ_I.symm, by
        rw [periodicDivFreeSubmodule_eq_latU_sup_latJ]
        exact Submodule.add_mem_sup hI₀_mem hI_memJ, hI_memG⟩
    have hI_avg : perEdgeAvgToU 𝕜 τ I = 0 := perEdgeAvgToU_apply_coe_latJ ⟨I, hI_memJ⟩
    have hsum_avg : perEdgeAvgToU 𝕜 τ (I₀ + I) = ⟨I₀, hI₀_mem⟩ := by
      rw [map_add, perEdgeAvgToU_apply_coe ⟨I₀, hI₀_mem⟩, perEdgeAvgToU_apply_coe_latJ ⟨I, hI_memJ⟩,
        add_zero]
    rw [map_zero] at h0
    rw [hI_avg, hsum_avg, ← h0] at h1
    exact hI₀_ne (congrArg Subtype.val h1)
  have hne_effOp : latticeEffectiveOp σ ≠ 0 := by
    intro h0
    have hsol : IsLatticeZSolution σ ⟨I₀, hI₀_mem⟩ (⟨I₀, hI₀_mem⟩, 0, ⟨I, hI_memJ⟩) := by
      rw [isLatticeZSolution_iff]; simpa only [Submodule.coe_zero, add_zero] using hσ_I₀.symm
    have hval := isLatticeEffectiveOp_latticeEffectiveOp hσ_pos ⟨I₀, hI₀_mem⟩
      ⟨I₀, hI₀_mem⟩ 0 ⟨I, hI_memJ⟩ hsol
    rw [h0, zero_apply] at hval
    exact hI₀_ne (congrArg Subtype.val hval)
  exact ⟨σ, hσ_pos, hσ_sa, hno_eff, existsUnique_latticeEffectiveOp hσ_pos, hne_effOp⟩

/-- Concrete $d = 2, \tau = (2, 2)$ realization of `\label{ExEffCondLatticeZProbIsContrived}`:
exhibits $\sigma \ge 0$ with unique nonzero `latticeEffectiveOp σ` and no effective conductivity. -/
theorem exEffCondLatticeZProbIsContrived_twoByTwo (𝕜 : Type*) [RCLike 𝕜] :
    ∃ σ : PeriodicEdgeSpace 𝕜 twoByTwoPeriod →L[𝕜] PeriodicEdgeSpace 𝕜 twoByTwoPeriod,
      0 ≤ σ ∧ IsSelfAdjoint σ ∧
      (¬ ∃ σ_eff : ↥(latU 𝕜 twoByTwoPeriod) → ↥(latU 𝕜 twoByTwoPeriod),
        IsLatticeEffectiveConductivity σ σ_eff) ∧
      (∃! σ_star : ↥(latU 𝕜 twoByTwoPeriod) →L[𝕜] ↥(latU 𝕜 twoByTwoPeriod),
        IsLatticeEffectiveOp σ σ_star) ∧
      latticeEffectiveOp σ ≠ 0 := by
  refine exists_no_effectiveConductivity_of_latJ_inf_grad_ne_bot 𝕜 twoByTwoPeriod ?_
  intro hbot
  have hmem : diagGradEdge 𝕜 twoByTwoPeriod ∈
      latJ 𝕜 twoByTwoPeriod ⊓ periodicGradRangeSubmodule 𝕜 twoByTwoPeriod :=
    diagGradEdge_mem_latJ_inf_periodicGradRangeSubmodule 𝕜 twoByTwoPeriod
  rw [hbot, Submodule.mem_bot] at hmem
  exact diagGradEdge_ne_zero 𝕜 twoByTwoPeriod hmem

end TwoByTwoExamples

end Papers.arxiv_2210_05761
