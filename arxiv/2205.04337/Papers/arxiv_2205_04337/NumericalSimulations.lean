module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ErrorIdentities
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6 Second-Order Reformulation and FEM Matrix System (`arXiv:2205.04337v1`)

Formalizes the three-level second-order reformulation of scheme `(NP)` and the assembled FEM
mass/advection/stiffness matrix system (`main.tex:946-1006`), together with an explicit `s = 3`
counterexample refuting the printed `φ` second-difference typo in Eq. 2 at `main.tex:957-958`.

## Main declarations

- `Papers.«arxiv-2205.04337».isDiscreteStepNP_secondOrder_iff`: equivalence between `(NP)` and the
  repaired three-level second-order weak system (`main.tex:946-967`).
- `Papers.«arxiv-2205.04337».femMassMatrix`, `Papers.«arxiv-2205.04337».femAdvectionMatrix`,
  `Papers.«arxiv-2205.04337».femAdvectionTranspose`,
  `Papers.«arxiv-2205.04337».femStiffnessMatrix`, `Papers.«arxiv-2205.04337».femCoords`,
  `Papers.«arxiv-2205.04337».isDiscreteStepNP_matrix_iff`: assembled FEM matrix system
  (`main.tex:978-1004`).
- `Papers.«arxiv-2205.04337».sec6TypoCoeffs`,
  `Papers.«arxiv-2205.04337».counterexample_sec6_eq2_phi_typo`: `s = 3` counterexample to the
  printed `φ` second-difference typo in Eq. 2 (`main.tex:957-958`).
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open scoped InnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace
section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Matrix
private local instance instAddCommGroupFemSubspace (P : PorousCoefficients) {s : ℕ}
    (hs : 2 ≤ s) : AddCommGroup ↥(femSubspace P hs) := Submodule.addCommGroup (femSubspace P hs)
private local instance instModuleFemSubspace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Module ℝ ↥(femSubspace P hs) := Submodule.module (femSubspace P hs)

/-! ### Section 4: Section 6 (`main.tex:946-1006`) second-order scheme & FEM matrix system -/

private lemma backwardDiff_second_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (u₂ u₁ u₀ : E) :
    backwardDiff Δt (backwardDiff Δt u₂ u₁) (backwardDiff Δt u₁ u₀) =
      (Δt ^ 2)⁻¹ • (u₂ - (2 : ℝ) • u₁ + u₀) := by
  rw [backwardDiff_def, backwardDiff_def, backwardDiff_def, ← smul_sub, smul_smul, ← mul_inv,
    ← sq, two_smul]; congr 1; abel

private lemma mul_inner_bd_second {l : ℝ} (L : BeamH10 l →L[ℝ] BeamL2 l) (c Δt : ℝ)
    (u₂ u₁ u₀ : BeamH10 l) (y : BeamL2 l) :
    c * ⟪L (backwardDiff Δt (backwardDiff Δt u₂ u₁) (backwardDiff Δt u₁ u₀)), y⟫_ℝ =
      (c / Δt ^ 2) * ⟪L (u₂ - (2 : ℝ) • u₁ + u₀), y⟫_ℝ := by
  rw [backwardDiff_second_eq, map_smul, inner_smul_left, conj_trivial, ← mul_assoc, div_eq_mul_inv]

private lemma mul_inner_bd_first {l : ℝ} (L : BeamH10 l →L[ℝ] BeamL2 l) (c Δt : ℝ)
    (u₁ u₀ : BeamH10 l) (y : BeamL2 l) :
    c * ⟪L (backwardDiff Δt u₁ u₀), y⟫_ℝ = (c / Δt) * ⟪L (u₁ - u₀), y⟫_ℝ := by
  rw [backwardDiff_def, map_smul, inner_smul_left, conj_trivial, ← mul_assoc, div_eq_mul_inv]

private lemma inner_bd_second_term {l : ℝ} (L : BeamH10 l →L[ℝ] BeamL2 l) (c Δt : ℝ)
    {u₂ u₁ u₀ v₂ v₁ : BeamH10 l}
    (hv₂ : v₂ = backwardDiff Δt u₂ u₁) (hv₁ : v₁ = backwardDiff Δt u₁ u₀) (y : BeamL2 l) :
    c * ⟪L (backwardDiff Δt v₂ v₁), y⟫_ℝ =
      (c / Δt ^ 2) * ⟪L (u₂ - (2 : ℝ) • u₁ + u₀), y⟫_ℝ := by
  rw [hv₂, hv₁, mul_inner_bd_second]

private lemma secondOrder_eq1_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (Δt : ℝ) (prev2 prev curr : DiscreteState P hs)
    (hprev : IsDiscreteStepNP P hs Δt prev2 prev)
    (hk : curr.2.1 = backwardDiff Δt curr.1 prev.1) :
    (∀ u_bar ∈ femSubspace P hs,
      P.ρ * ⟪h10ValL P.l (backwardDiff Δt (curr.2.1 : BeamH10 P.l) (prev.2.1 : BeamH10 P.l)),
          h10ValL P.l u_bar⟫_ℝ +
        P.μ * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
        P.b * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0) ↔
    (∀ u_bar ∈ femSubspace P hs,
      (P.ρ / Δt ^ 2) * ⟪h10ValL P.l ((curr.1 : BeamH10 P.l) -
          (2 : ℝ) • (prev.1 : BeamH10 P.l) + (prev2.1 : BeamH10 P.l)), h10ValL P.l u_bar⟫_ℝ +
        P.μ * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
        P.b * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0) := by
  have hp : (prev.2.1 : BeamH10 P.l) =
      backwardDiff Δt (prev.1 : BeamH10 P.l) (prev2.1 : BeamH10 P.l) := by
    have h := congrArg Subtype.val hprev.kinematic_u; rwa [coe_backwardDiff_submodule] at h
  have hc : (curr.2.1 : BeamH10 P.l) =
      backwardDiff Δt (curr.1 : BeamH10 P.l) (prev.1 : BeamH10 P.l) := by
    have h := congrArg Subtype.val hk; rwa [coe_backwardDiff_submodule] at h
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  exact Iff.of_eq (congrArg (fun t ↦ (t +
    P.μ * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10GradL P.l u⟫_ℝ +
    P.b * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l u⟫_ℝ = 0))
    (inner_bd_second_term (h10ValL P.l) P.ρ Δt hc hp (h10ValL P.l u)))

private lemma secondOrder_eq2_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (Δt : ℝ) (prev2 prev curr : DiscreteState P hs)
    (hprev : IsDiscreteStepNP P hs Δt prev2 prev)
    (hk : curr.2.1 = backwardDiff Δt curr.1 prev.1) :
    (∀ φ_bar ∈ femSubspace P hs,
      P.J * ⟪h10ValL P.l (backwardDiff Δt (curr.2.1 : BeamH10 P.l) (prev.2.1 : BeamH10 P.l)),
          h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0) ↔
    (∀ φ_bar ∈ femSubspace P hs,
      (P.J / Δt ^ 2) * ⟪h10ValL P.l ((curr.1 : BeamH10 P.l) -
          (2 : ℝ) • (prev.1 : BeamH10 P.l) + (prev2.1 : BeamH10 P.l)), h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0) := by
  have hp : (prev.2.1 : BeamH10 P.l) =
      backwardDiff Δt (prev.1 : BeamH10 P.l) (prev2.1 : BeamH10 P.l) := by
    have h := congrArg Subtype.val hprev.kinematic_u; rwa [coe_backwardDiff_submodule] at h
  have hc : (curr.2.1 : BeamH10 P.l) =
      backwardDiff Δt (curr.1 : BeamH10 P.l) (prev.1 : BeamH10 P.l) := by
    have h := congrArg Subtype.val hk; rwa [coe_backwardDiff_submodule] at h
  refine forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  exact Iff.of_eq (congrArg (fun t ↦ (t +
    P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ⟫_ℝ +
    P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ⟫_ℝ +
    P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ⟫_ℝ +
    P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ⟫_ℝ = 0))
    (inner_bd_second_term (h10ValL P.l) P.J Δt hc hp (h10GradL P.l φ)))

private lemma secondOrder_eq3_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (Δt : ℝ) (prev curr : DiscreteState P hs) :
    (∀ w_bar ∈ femSubspace P hs,
      P.α * ⟪h10ValL P.l (backwardDiff Δt (curr.2.2.2.2 : BeamH10 P.l)
          (prev.2.2.2.2 : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
        P.κ * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10GradL P.l w_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (backwardDiff Δt (curr.2.2.2.1 : BeamH10 P.l)
          (prev.2.2.2.1 : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
        P.k * ⟪h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ = 0) ↔
    (∀ w_bar ∈ femSubspace P hs,
      (P.α / Δt) * ⟪h10ValL P.l ((curr.2.2.2.2 : BeamH10 P.l) -
          (prev.2.2.2.2 : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
        P.κ * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10GradL P.l w_bar⟫_ℝ +
        (P.d / Δt) * ⟪h10GradL P.l ((curr.2.2.2.1 : BeamH10 P.l) -
          (prev.2.2.2.1 : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
        P.k * ⟪h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ = 0) := by
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ ?_
  have hd1 := mul_inner_bd_first (h10ValL P.l) P.α Δt
    (curr.2.2.2.2 : BeamH10 P.l) (prev.2.2.2.2 : BeamH10 P.l) (h10ValL P.l w)
  have hd2 := mul_inner_bd_first (h10GradL P.l) P.d Δt
    (curr.2.2.2.1 : BeamH10 P.l) (prev.2.2.2.1 : BeamH10 P.l) (h10ValL P.l w)
  exact Iff.of_eq (congrArg₂ (fun a b : ℝ ↦ (a +
    P.κ * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10GradL P.l w⟫_ℝ +
    b +
    P.k * ⟪h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l w⟫_ℝ = 0)) hd1 hd2)

/-- **Section 6 three-level second-order equivalence (`main.tex:946-967`, repaired Eq. 2)**:
given a prior step `prev2 → prev` of `(NP)`, `prev → curr` solves `(NP)` iff it satisfies the
kinematics and the three-level second-order system using `u_h^n - 2 u_h^{n-1} + u_h^{n-2}` in
both Eq. 1 and Eq. 2. -/
theorem isDiscreteStepNP_secondOrder_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt : ℝ} {prev2 prev curr : DiscreteState P hs}
    (hprev : IsDiscreteStepNP P hs Δt prev2 prev) :
    IsDiscreteStepNP P hs Δt prev curr ↔
      curr.2.1 = backwardDiff Δt curr.1 prev.1 ∧
      curr.2.2.1 = backwardDiff Δt curr.2.1 prev.2.1 ∧
      (∀ u_bar ∈ femSubspace P hs,
        (P.ρ / Δt ^ 2) * ⟪h10ValL P.l ((curr.1 : BeamH10 P.l) -
            (2 : ℝ) • (prev.1 : BeamH10 P.l) + (prev2.1 : BeamH10 P.l)), h10ValL P.l u_bar⟫_ℝ +
          P.μ * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
          P.b * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0) ∧
      (∀ φ_bar ∈ femSubspace P hs,
        (P.J / Δt ^ 2) * ⟪h10ValL P.l ((curr.1 : BeamH10 P.l) -
            (2 : ℝ) • (prev.1 : BeamH10 P.l) + (prev2.1 : BeamH10 P.l)), h10GradL P.l φ_bar⟫_ℝ +
          P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
          P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0) ∧
      (∀ w_bar ∈ femSubspace P hs,
        (P.α / Δt) * ⟪h10ValL P.l ((curr.2.2.2.2 : BeamH10 P.l) -
            (prev.2.2.2.2 : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
          P.κ * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10GradL P.l w_bar⟫_ℝ +
          (P.d / Δt) * ⟪h10GradL P.l ((curr.2.2.2.1 : BeamH10 P.l) -
            (prev.2.2.2.1 : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
          P.k * ⟪h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ = 0) := by
  constructor
  · intro h
    exact ⟨h.kinematic_u, h.kinematic_uHat,
      (secondOrder_eq1_iff P hs Δt prev2 prev curr hprev h.kinematic_u).mp h.eq1,
      (secondOrder_eq2_iff P hs Δt prev2 prev curr hprev h.kinematic_u).mp h.eq2,
      (secondOrder_eq3_iff P hs Δt prev curr).mp h.eq3⟩
  · rintro ⟨hk1, hk2, he1, he2, he3⟩
    exact ⟨hk1, hk2,
      (secondOrder_eq1_iff P hs Δt prev2 prev curr hprev hk1).mpr he1,
      (secondOrder_eq2_iff P hs Δt prev2 prev curr hprev hk1).mpr he2,
      (secondOrder_eq3_iff P hs Δt prev curr).mpr he3⟩

/-- FEM mass matrix `Z_{i,j} = (ψ_i, ψ_j)` (`main.tex:1002`). -/
@[expose] def femMassMatrix (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Matrix (Fin (s - 1)) (Fin (s - 1)) ℝ :=
  Matrix.of fun i j ↦ ⟪h10ValL P.l (hatBasisH10 P hs i), h10ValL P.l (hatBasisH10 P hs j)⟫_ℝ
/-- FEM advection matrix `X_{i,j} = (ψ_{ix}, ψ_j)` (`main.tex:1000`). -/
@[expose] def femAdvectionMatrix (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Matrix (Fin (s - 1)) (Fin (s - 1)) ℝ :=
  Matrix.of fun i j ↦ ⟪h10GradL P.l (hatBasisH10 P hs i), h10ValL P.l (hatBasisH10 P hs j)⟫_ℝ
/-- FEM transpose advection matrix `Y_{i,j} = (ψ_i, ψ_{jx})` (`main.tex:1001`). -/
@[expose] def femAdvectionTranspose (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Matrix (Fin (s - 1)) (Fin (s - 1)) ℝ :=
  Matrix.of fun i j ↦ ⟪h10ValL P.l (hatBasisH10 P hs i), h10GradL P.l (hatBasisH10 P hs j)⟫_ℝ
/-- FEM stiffness matrix `T_{i,j} = (ψ_{ix}, ψ_{jx})` (`main.tex:1003`). -/
@[expose] def femStiffnessMatrix (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Matrix (Fin (s - 1)) (Fin (s - 1)) ℝ :=
  Matrix.of fun i j ↦ ⟪h10GradL P.l (hatBasisH10 P hs i), h10GradL P.l (hatBasisH10 P hs j)⟫_ℝ
/-- Nodal coordinate row vector of `v ∈ femSubspace P hs` in the hat basis `femBasis P hs`. -/
@[expose] def femCoords (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (v : ↥(femSubspace P hs)) : Fin (s - 1) → ℝ := (femBasis P hs).repr v

private lemma vecMul_gram_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (L₁ L₂ : BeamH10 P.l →L[ℝ] BeamL2 P.l) (v : ↥(femSubspace P hs)) (j : Fin (s - 1)) :
    (femCoords P hs v ᵥ* Matrix.of fun a b ↦
        ⟪L₁ (hatBasisH10 P hs a), L₂ (hatBasisH10 P hs b)⟫_ℝ) j =
      ⟪L₁ (v : BeamH10 P.l), L₂ (hatBasisH10 P hs j)⟫_ℝ := by
  have hsum : (v : BeamH10 P.l) = ∑ i : Fin (s - 1), femCoords P hs v i • hatBasisH10 P hs i := by
    have hr := (congrArg Subtype.val ((femBasis P hs).sum_repr v)).symm
    rw [Submodule.coe_sum] at hr
    exact hr.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [SetLike.val_smul, coe_femBasis_apply]; rfl)
  rw [hsum, map_sum, sum_inner, Matrix.vecMul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, inner_smul_left, conj_trivial]; rfl

private lemma forall_femSubspace_iff_hat (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (f : BeamH10 P.l → ℝ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x) (hzero : f 0 = 0) :
    (∀ u ∈ femSubspace P hs, f u = 0) ↔ ∀ j : Fin (s - 1), f (hatBasisH10 P hs j) = 0 := by
  refine ⟨fun h j ↦ h _ (hatBasisH10_mem_femSubspace P hs j), fun h u hu ↦ ?_⟩
  rw [femSubspace_def] at hu
  exact Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact h i) hzero
    (fun x y _ _ hx hy ↦ by rw [hadd, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [hsmul, hx, mul_zero]) hu

private lemma matrix_eq1_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₂ u₁ u₀ φ₂ : ↥(femSubspace P hs)) :
    (∀ u_bar ∈ femSubspace P hs,
      (P.ρ / Δt ^ 2) * ⟪h10ValL P.l ((u₂ : BeamH10 P.l) - (2 : ℝ) • (u₁ : BeamH10 P.l) +
          (u₀ : BeamH10 P.l)), h10ValL P.l u_bar⟫_ℝ +
        P.μ * ⟪h10GradL P.l (u₂ : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
        P.b * ⟪h10ValL P.l (φ₂ : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0) ↔
    (P.ρ / Δt ^ 2) • (femCoords P hs u₂ ᵥ* femMassMatrix P hs) +
        P.μ • (femCoords P hs u₂ ᵥ* femStiffnessMatrix P hs) +
        P.b • (femCoords P hs φ₂ ᵥ* femAdvectionTranspose P hs) =
      (2 * P.ρ / Δt ^ 2) • (femCoords P hs u₁ ᵥ* femMassMatrix P hs) -
        (P.ρ / Δt ^ 2) • (femCoords P hs u₀ ᵥ* femMassMatrix P hs) := by
  rw [forall_femSubspace_iff_hat P hs _ (fun _ _ ↦ by simp only [map_add, inner_add_right]; ring)
      (fun _ _ ↦ by simp only [map_smul, inner_smul_right]; ring)
      (by simp only [map_zero, inner_zero_right, mul_zero, add_zero]), funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_smul_left,
    conj_trivial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, femMassMatrix,
    femStiffnessMatrix, femAdvectionTranspose, vecMul_gram_eq]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

private lemma matrix_eq2_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₂ u₁ u₀ φ₂ w₂ : ↥(femSubspace P hs)) :
    (∀ φ_bar ∈ femSubspace P hs,
      (P.J / Δt ^ 2) * ⟪h10ValL P.l ((u₂ : BeamH10 P.l) - (2 : ℝ) • (u₁ : BeamH10 P.l) +
          (u₀ : BeamH10 P.l)), h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (φ₂ : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (u₂ : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (φ₂ : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (w₂ : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0) ↔
    (P.J / Δt ^ 2) • (femCoords P hs u₂ ᵥ* femAdvectionTranspose P hs) +
        P.δ • (femCoords P hs φ₂ ᵥ* femStiffnessMatrix P hs) +
        P.b • (femCoords P hs u₂ ᵥ* femAdvectionMatrix P hs) +
        P.ξ • (femCoords P hs φ₂ ᵥ* femMassMatrix P hs) +
        P.d • (femCoords P hs w₂ ᵥ* femAdvectionMatrix P hs) =
      (2 * P.J / Δt ^ 2) • (femCoords P hs u₁ ᵥ* femAdvectionTranspose P hs) -
        (P.J / Δt ^ 2) • (femCoords P hs u₀ ᵥ* femAdvectionTranspose P hs) := by
  rw [forall_femSubspace_iff_hat P hs _ (fun _ _ ↦ by simp only [map_add, inner_add_right]; ring)
      (fun _ _ ↦ by simp only [map_smul, inner_smul_right]; ring)
      (by simp only [map_zero, inner_zero_right, mul_zero, add_zero]), funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_smul_left,
    conj_trivial, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, femMassMatrix,
    femAdvectionMatrix, femAdvectionTranspose, femStiffnessMatrix, vecMul_gram_eq]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

private lemma matrix_eq3_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (φ₂ φ₁ w₂ w₁ : ↥(femSubspace P hs)) :
    (∀ w_bar ∈ femSubspace P hs,
      (P.α / Δt) * ⟪h10ValL P.l ((w₂ : BeamH10 P.l) - (w₁ : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
        P.κ * ⟪h10GradL P.l (w₂ : BeamH10 P.l), h10GradL P.l w_bar⟫_ℝ +
        (P.d / Δt) * ⟪h10GradL P.l ((φ₂ : BeamH10 P.l) - (φ₁ : BeamH10 P.l)), h10ValL P.l w_bar⟫_ℝ +
        P.k * ⟪h10ValL P.l (w₂ : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ = 0) ↔
    (P.α / Δt) • (femCoords P hs w₂ ᵥ* femMassMatrix P hs) +
        P.κ • (femCoords P hs w₂ ᵥ* femStiffnessMatrix P hs) +
        (P.d / Δt) • (femCoords P hs φ₂ ᵥ* femAdvectionMatrix P hs) +
        P.k • (femCoords P hs w₂ ᵥ* femMassMatrix P hs) =
      (P.α / Δt) • (femCoords P hs w₁ ᵥ* femMassMatrix P hs) +
        (P.d / Δt) • (femCoords P hs φ₁ ᵥ* femAdvectionMatrix P hs) := by
  rw [forall_femSubspace_iff_hat P hs _ (fun _ _ ↦ by simp only [map_add, inner_add_right]; ring)
      (fun _ _ ↦ by simp only [map_smul, inner_smul_right]; ring)
      (by simp only [map_zero, inner_zero_right, mul_zero, add_zero]), funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [map_sub, inner_sub_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, femMassMatrix,
    femAdvectionMatrix, femStiffnessMatrix, vecMul_gram_eq]
  constructor <;> intro h <;> linarith

/-- **Section 6 FEM matrix system equivalence (`main.tex:978-1004`)**: for `n ≥ 2` (two consecutive
steps `prev2 → prev → curr`), `(NP)` is equivalent to the row-vector matrix equations in `Z`, `X`,
`Y`, `T`. -/
theorem isDiscreteStepNP_matrix_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt : ℝ} {prev2 prev curr : DiscreteState P hs}
    (hprev : IsDiscreteStepNP P hs Δt prev2 prev) :
    let A₂ := femCoords P hs curr.1; let A₁ := femCoords P hs prev.1
    let A₀ := femCoords P hs prev2.1
    let B₂ := femCoords P hs curr.2.2.2.1; let B₁ := femCoords P hs prev.2.2.2.1
    let C₂ := femCoords P hs curr.2.2.2.2; let C₁ := femCoords P hs prev.2.2.2.2
    let Z := femMassMatrix P hs; let X := femAdvectionMatrix P hs
    let Y := femAdvectionTranspose P hs; let T := femStiffnessMatrix P hs
    IsDiscreteStepNP P hs Δt prev curr ↔
      curr.2.1 = backwardDiff Δt curr.1 prev.1 ∧
      curr.2.2.1 = backwardDiff Δt curr.2.1 prev.2.1 ∧
      (P.ρ / Δt ^ 2) • (A₂ ᵥ* Z) + P.μ • (A₂ ᵥ* T) + P.b • (B₂ ᵥ* Y) =
        (2 * P.ρ / Δt ^ 2) • (A₁ ᵥ* Z) - (P.ρ / Δt ^ 2) • (A₀ ᵥ* Z) ∧
      (P.J / Δt ^ 2) • (A₂ ᵥ* Y) + P.δ • (B₂ ᵥ* T) + P.b • (A₂ ᵥ* X) + P.ξ • (B₂ ᵥ* Z) +
        P.d • (C₂ ᵥ* X) = (2 * P.J / Δt ^ 2) • (A₁ ᵥ* Y) - (P.J / Δt ^ 2) • (A₀ ᵥ* Y) ∧
      (P.α / Δt) • (C₂ ᵥ* Z) + P.κ • (C₂ ᵥ* T) + (P.d / Δt) • (B₂ ᵥ* X) + P.k • (C₂ ᵥ* Z) =
        (P.α / Δt) • (C₁ ᵥ* Z) + (P.d / Δt) • (B₁ ᵥ* X) := by
  intro A₂ A₁ A₀ B₂ B₁ C₂ C₁ Z X Y T
  refine (isDiscreteStepNP_secondOrder_iff P hs hprev).trans ?_
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (matrix_eq1_iff P hs Δt curr.1 prev.1 prev2.1 curr.2.2.2.1)
      (and_congr (matrix_eq2_iff P hs Δt curr.1 prev.1 prev2.1 curr.2.2.2.1 curr.2.2.2.2)
        (matrix_eq3_iff P hs Δt curr.2.2.2.1 prev.2.2.2.1 curr.2.2.2.2 prev.2.2.2.2))

/-- Admissible porous-elastic parameters (`l = 1`, `μ = 2`, `δ = 100`, all other constants `1`)
refuting the printed `φ` second-difference typo in Section 6 (`main.tex:957-958`) on `s = 3`. -/
@[expose] def sec6TypoCoeffs : PorousCoefficients :=
  ⟨1, 1, 1, 2, 100, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   by norm_num⟩

private lemma inner_hat0_hat1Grad_three (P : PorousCoefficients) :
    let hs3 : 2 ≤ 3 := by omega
    ⟪h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩),
      h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩)⟫_ℝ = 1 / 2 := by
  intro hs3
  let h := meshStep P 3
  have hh : 0 < h := meshStep_pos P (by omega)
  have h1 : meshNode P 3 1 = h := by rw [meshNode_eq]; simp [h]
  have h2 : meshNode P 3 2 = 2 * h := by rw [meshNode_eq]; norm_num; rfl
  have h3h : 3 * h = P.l := by
    rw [show h = meshStep P 3 from rfl, ← meshNode_self P (by omega : (3 : ℕ) ≠ 0), meshNode_eq]
    norm_num
  have hint_prod : IntervalIntegrable (fun x ↦ h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩) x *
      h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩) x) volume 0 P.l := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le]
    have hint0 : IntegrableOn (fun x ↦ ⟪h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩) x,
        h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩) x⟫_ℝ) (Ioo 0 P.l) volume :=
      L2.integrable_inner (𝕜 := ℝ) _ _
    exact (integrable_congr (Filter.Eventually.of_forall fun x ↦ by
      rw [RCLike.inner_apply, conj_trivial, mul_comm])).mp hint0
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo 0 P.l →
      h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩) x *
        h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩) x =
      Real.hatBasisFun 0 P.l 3 1 x * hatSlopeFun P 3 ⟨1, by omega⟩ x := by
    filter_upwards
      [(ae_restrict_iff' measurableSet_Ioo).mp (h10ValL_hatBasisH10_ae P hs3 ⟨0, by omega⟩),
       (ae_restrict_iff' measurableSet_Ioo).mp (h10GradL_hatBasisH10_ae P hs3 ⟨1, by omega⟩)]
      with x hv hg hx; rw [hv hx, hg hx]
  have hi (a b : ℝ) (ha : a ∈ Icc 0 P.l) (hb : b ∈ Icc 0 P.l) :=
    hint_prod.mono_set (uIcc_subset_uIcc (uIcc_of_le P.l_pos.le ▸ ha) (uIcc_of_le P.l_pos.le ▸ hb))
  have hL2 : ⟪h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩),
      h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩)⟫_ℝ =
      ∫ x in (0 : ℝ)..P.l, h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩) x *
        h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩) x := by
    rw [L2.inner_def]
    change ∫ x in Ioo 0 P.l, _ = _
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le P.l_pos.le]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hL2, ← intervalIntegral.integral_add_adjacent_intervals (b := h)
      (hi 0 h ⟨le_rfl, P.l_pos.le⟩ ⟨hh.le, by linarith⟩)
      (hi h P.l ⟨hh.le, by linarith⟩ ⟨P.l_pos.le, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals (a := h) (b := 2 * h)
      (hi h (2 * h) ⟨hh.le, by linarith⟩ ⟨by linarith, by linarith⟩)
      (hi (2 * h) P.l ⟨by linarith, by linarith⟩ ⟨P.l_pos.le, le_rfl⟩)]
  have z1 : ∫ x in (0 : ℝ)..h, h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩) x *
      h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩) x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ 0) (by
      filter_upwards [hae, volume.ae_ne h] with x hx hne hxI
      rw [uIoc_of_le hh.le] at hxI
      rw [hx ⟨hxI.1, by linarith [hxI.2, h3h, hh]⟩, hatSlopeFun_def]
      dsimp only
      split_ifs with h'1 h'2
      · rw [h1] at h'1; linarith [hxI.2, h'1.1]
      · rw [h2] at h'2; linarith [hxI.2, h'2.1, hh]
      · exact mul_zero _),
      intervalIntegral.integral_zero]
  have z3 : ∫ x in (2 * h)..P.l, h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩) x *
      h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩) x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ 0) (by
      filter_upwards [hae, volume.ae_ne P.l] with x hx hne hxI
      rw [uIoc_of_le (by linarith)] at hxI
      rw [hx ⟨by linarith [hxI.1], lt_of_le_of_ne hxI.2 hne⟩,
        Real.hatBasisFun_eq_zero_of_succ_le P.l_pos (by omega) 1
          (by rw [← meshNode_def, h2]; exact hxI.1.le), zero_mul]),
      intervalIntegral.integral_zero]
  have mid : ∫ x in h..(2 * h), h10ValL P.l (hatBasisH10 P hs3 ⟨0, by omega⟩) x *
      h10GradL P.l (hatBasisH10 P hs3 ⟨1, by omega⟩) x =
      ∫ x in h..(2 * h), ((2 * h - x) / h) * h⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae, volume.ae_ne (2 * h)] with x hx hne hxI
    rw [uIoc_of_le (by linarith)] at hxI
    have hxo : x ∈ Ioo (meshNode P 3 1) (meshNode P 3 2) := by
      rw [h1, h2]; exact ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩
    rw [hx ⟨by linarith [hxI.1], by linarith [hxI.2]⟩, Real.hatBasisFun_def, ← meshNode_def, h1,
      show Real.uniformMeshStep 0 P.l 3 = h from rfl, abs_of_nonneg (by linarith [hxI.1]),
      show 1 - (x - h) / h = (2 * h - x) / h by field_simp [hh.ne']; ring,
      max_eq_right (div_nonneg (by linarith [hxI.2]) hh.le)]
    rw [hatSlopeFun_def]; dsimp only
    split_ifs with h'1
    · rfl
    · exact absurd hxo h'1
  rw [z1, z3, mid, zero_add, add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -((2 * h - t) ^ 2) / (2 * h ^ 2))
      (fun x _ ↦ by
        convert ((((hasDerivAt_id' x).const_sub (2 * h)).pow 2).neg).div_const (2 * h ^ 2) using 1
        field_simp [hh.ne']; ring)
      ((by fun_prop : Continuous fun x ↦ ((2 * h - x) / h) * h⁻¹).intervalIntegrable _ _)]
  field_simp [hh.ne']; ring

private lemma eq_zero_of_inner_val_grad_three (P : PorousCoefficients)
    {v : ↥(femSubspace P (by omega : 2 ≤ 3))}
    (hv : ∀ φ_bar ∈ femSubspace P (by omega : 2 ≤ 3),
      ⟪h10ValL P.l (v : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ = 0) : v = 0 := by
  let hs3 : 2 ≤ 3 := by omega
  change ↥(femSubspace P hs3) at v
  change ∀ φ_bar ∈ femSubspace P hs3, _ at hv
  have hsum : (v : BeamH10 P.l) =
      femCoords P hs3 v 0 • hatBasisH10 P hs3 0 +
      femCoords P hs3 v 1 • hatBasisH10 P hs3 1 := by
    have hr := (congrArg Subtype.val ((femBasis P hs3).sum_repr v)).symm
    rw [Submodule.coe_sum, Fin.sum_univ_two] at hr
    refine hr.trans (congrArg₂ (· + ·) ?_ ?_) <;>
      · rw [SetLike.val_smul, coe_femBasis_apply]; rfl
  have h01 : ⟪h10ValL P.l (hatBasisH10 P hs3 0),
      h10GradL P.l (hatBasisH10 P hs3 1)⟫_ℝ = 1 / 2 := inner_hat0_hat1Grad_three P
  have h10 : ⟪h10ValL P.l (hatBasisH10 P hs3 1),
      h10GradL P.l (hatBasisH10 P hs3 0)⟫_ℝ = -(1 / 2 : ℝ) := by
    rw [inner_h10Val_h10Grad_eq_neg P.l_pos, real_inner_comm]; linarith
  have hc0 : femCoords P hs3 v 0 = 0 := by
    have h := hv _ (hatBasisH10_mem_femSubspace P hs3 1)
    rw [hsum, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_h10Val_h10Grad_self P.l_pos, h01] at h; linarith
  have hc1 : femCoords P hs3 v 1 = 0 := by
    have h := hv _ (hatBasisH10_mem_femSubspace P hs3 0)
    rw [hsum, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_h10Val_h10Grad_self P.l_pos, h10] at h; linarith
  apply Subtype.ext; rw [hsum, hc0, hc1]; simp
end

private lemma sec6_typo_phi_bound
    {vφ gφ vw gw ip_wφ ip_φw ip_ψφ ip_φψ : ℝ}
    (he2 : 1 * 0 + 100 * gφ ^ 2 + 1 * (0 + ip_φψ) + 1 * vφ ^ 2 + 1 * ip_wφ = 0)
    (he3 : 1 * vw ^ 2 + 1 * gw ^ 2 + 1 * ip_φw + 1 * vw ^ 2 = 0)
    (hibp_w : ip_wφ + ip_φw = 0) (hibp_ψ : ip_φψ = -ip_ψφ) :
    100 * gφ ^ 2 ≤ ip_ψφ := by
  nlinarith [sq_nonneg vφ, sq_nonneg vw, sq_nonneg gw]

private lemma sec6_typo_contra
    {vφ gφ vψ gψ ip_vφvψ ip_gφgψ ip_vφgψ : ℝ}
    (hvφ : vφ ≤ 1 / 100) (hgφ : gφ ≤ 1 / 100) (hvψ : vψ ≤ 1) (hgψ : gψ ≤ 3)
    (hvψ0 : 0 ≤ vψ) (hgψ0 : 0 ≤ gψ)
    (he1 : 1 * ip_vφvψ + 2 * (ip_gφgψ + 6) + 1 * ip_vφgψ = 0)
    (c1 : -(vφ * vψ) ≤ ip_vφvψ) (c2 : -(gφ * gψ) ≤ ip_gφgψ) (c3 : -(vφ * gψ) ≤ ip_vφgψ) :
    False := by
  nlinarith [mul_le_mul hvφ hvψ hvψ0 (by norm_num),
    mul_le_mul hgφ hgψ hgψ0 (by norm_num),
    mul_le_mul hvφ hgψ hgψ0 (by norm_num)]

private lemma sec6_typo_eq2_bound {l : ℝ} (hl : 0 < l) (φ₂ w₂ ψ₀ : BeamH10 l)
    {J δ b ξ d α κ k : ℝ} (hJ : J = 1) (hδ : δ = 100) (hb : b = 1) (hξ : ξ = 1) (hd : d = 1)
    (hα : α = 1) (hκ : κ = 1) (hk : k = 1)
    (he2 : J * ⟪h10ValL l φ₂, h10GradL l φ₂⟫_ℝ +
        δ * ⟪h10GradL l φ₂, h10GradL l φ₂⟫_ℝ +
        b * ⟪h10GradL l (φ₂ + ψ₀), h10ValL l φ₂⟫_ℝ +
        ξ * ⟪h10ValL l φ₂, h10ValL l φ₂⟫_ℝ +
        d * ⟪h10GradL l w₂, h10ValL l φ₂⟫_ℝ = 0)
    (he3 : α * ⟪h10ValL l w₂, h10ValL l w₂⟫_ℝ +
        κ * ⟪h10GradL l w₂, h10GradL l w₂⟫_ℝ +
        d * ⟪h10GradL l φ₂, h10ValL l w₂⟫_ℝ +
        k * ⟪h10ValL l w₂, h10ValL l w₂⟫_ℝ = 0) :
    100 * ‖h10GradL l φ₂‖ ^ 2 ≤ ⟪h10ValL l ψ₀, h10GradL l φ₂⟫_ℝ := by
  subst hJ hδ hb hξ hd hα hκ hk
  have h1 : ⟪h10ValL l φ₂, h10GradL l φ₂⟫_ℝ = 0 := inner_h10Val_h10Grad_self hl φ₂
  have h2 : ⟪h10GradL l φ₂, h10ValL l φ₂⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact h1
  have h3 : ⟪h10GradL l (φ₂ + ψ₀), h10ValL l φ₂⟫_ℝ = 0 + ⟪h10GradL l ψ₀, h10ValL l φ₂⟫_ℝ := by
    rw [map_add, inner_add_left, h2]
  rw [h1, h3, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he2
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he3
  have hibp_w : ⟪h10GradL l w₂, h10ValL l φ₂⟫_ℝ + ⟪h10GradL l φ₂, h10ValL l w₂⟫_ℝ = 0 := by
    have h := inner_h10Val_h10Grad_eq_neg hl φ₂ w₂
    rw [real_inner_comm] at h
    linarith
  have hibp_ψ : ⟪h10GradL l ψ₀, h10ValL l φ₂⟫_ℝ = -⟪h10ValL l ψ₀, h10GradL l φ₂⟫_ℝ := by
    rw [inner_h10Val_h10Grad_eq_neg hl, neg_neg]
  exact sec6_typo_phi_bound he2 he3 hibp_w hibp_ψ

private lemma sec6_typo_eq1_contra {l : ℝ} (φ₂ ψ₀ : BeamH10 l)
    {ρ μ b : ℝ} (hρ : ρ = 1) (hμ : μ = 2) (hb : b = 1)
    (hφv_le : ‖h10ValL l φ₂‖ ≤ 1 / 100) (hφg_le : ‖h10GradL l φ₂‖ ≤ 1 / 100)
    (hψ_v : ‖h10ValL l ψ₀‖ ≤ 1) (hψ_g : ‖h10GradL l ψ₀‖ ≤ 3)
    (hψ_g2 : ‖h10GradL l ψ₀‖ ^ 2 = 6)
    (he1 : ρ * ⟪h10ValL l φ₂, h10ValL l ψ₀⟫_ℝ +
        μ * ⟪h10GradL l (φ₂ + ψ₀), h10GradL l ψ₀⟫_ℝ +
        b * ⟪h10ValL l φ₂, h10GradL l ψ₀⟫_ℝ = 0) : False := by
  subst hρ hμ hb
  rw [map_add, inner_add_left, real_inner_self_eq_norm_sq, hψ_g2] at he1
  have c1 := (abs_le.mp (abs_real_inner_le_norm (h10ValL l φ₂) (h10ValL l ψ₀))).1
  have c2 := (abs_le.mp (abs_real_inner_le_norm (h10GradL l φ₂) (h10GradL l ψ₀))).1
  have c3 := (abs_le.mp (abs_real_inner_le_norm (h10ValL l φ₂) (h10GradL l ψ₀))).1
  exact sec6_typo_contra hφv_le hφg_le hψ_v hψ_g (norm_nonneg _) (norm_nonneg _) he1 c1 c2 c3

private def sec6TypoPsi0 (P : PorousCoefficients) (hs3 : 2 ≤ 3) : ↥(femSubspace P hs3) :=
  ⟨hatBasisH10 P hs3 ⟨0, by omega⟩, hatBasisH10_mem_femSubspace P hs3 ⟨0, by omega⟩⟩

private def sec6TypoInit0 (P : PorousCoefficients) (hs3 : 2 ≤ 3) : DiscreteState P hs3 :=
  (-sec6TypoPsi0 P hs3, sec6TypoPsi0 P hs3, 0, 0, 0)

private def sec6TypoInit1 (P : PorousCoefficients) (hs3 : 2 ≤ 3) : DiscreteState P hs3 :=
  (0, sec6TypoPsi0 P hs3, 0, 0, 0)

private lemma sec6TypoInit0_phi (P : PorousCoefficients) (hs3 : 2 ≤ 3) :
    ((sec6TypoInit0 P hs3).2.2.2.1 : BeamH10 P.l) = 0 := rfl

private lemma sec6TypoInit1_phi (P : PorousCoefficients) (hs3 : 2 ≤ 3) :
    ((sec6TypoInit1 P hs3).2.2.2.1 : BeamH10 P.l) = 0 := rfl

private lemma sec6TypoInit1_w (P : PorousCoefficients) (hs3 : 2 ≤ 3) :
    ((sec6TypoInit1 P hs3).2.2.2.2 : BeamH10 P.l) = 0 := rfl

private lemma sec6TypoInit1_u (P : PorousCoefficients) (hs3 : 2 ≤ 3) :
    ((sec6TypoInit1 P hs3).1 : BeamH10 P.l) = 0 := rfl

private lemma sec6TypoInit1_uHat (P : PorousCoefficients) (hs3 : 2 ≤ 3) :
    ((sec6TypoInit1 P hs3).2.1 : BeamH10 P.l) = (sec6TypoPsi0 P hs3 : BeamH10 P.l) := rfl

private lemma sec6TypoPsi0_val (P : PorousCoefficients) (hs3 : 2 ≤ 3) :
    (sec6TypoPsi0 P hs3 : BeamH10 P.l) = hatBasisH10 P hs3 ⟨0, by omega⟩ := rfl

private def sec6TypoSeq (P : PorousCoefficients) (hs3 : 2 ≤ 3)
    (curr : DiscreteState P hs3) : ℕ → DiscreteState P hs3
  | 0 => sec6TypoInit0 P hs3
  | 1 => sec6TypoInit1 P hs3
  | _ => curr

private lemma sec6TypoSeq_zero (P : PorousCoefficients) (hs3 : 2 ≤ 3)
    (curr : DiscreteState P hs3) :
    sec6TypoSeq P hs3 curr 0 = sec6TypoInit0 P hs3 := rfl

private lemma sec6TypoSeq_one (P : PorousCoefficients) (hs3 : 2 ≤ 3)
    (curr : DiscreteState P hs3) :
    sec6TypoSeq P hs3 curr 1 = sec6TypoInit1 P hs3 := rfl

private lemma sec6TypoSeq_two (P : PorousCoefficients) (hs3 : 2 ≤ 3)
    (curr : DiscreteState P hs3) :
    sec6TypoSeq P hs3 curr 2 = curr := rfl

private lemma sec6_typo_step1 (P : PorousCoefficients) (hs3 : 2 ≤ 3) :
    IsDiscreteStepNP P hs3 1 (sec6TypoInit0 P hs3) (sec6TypoInit1 P hs3) := by
  refine ⟨by simp [sec6TypoInit0, sec6TypoInit1, backwardDiff_def],
    by simp [sec6TypoInit0, sec6TypoInit1], ?_, ?_, ?_⟩ <;> intro _ _ <;>
    simp only [sec6TypoInit0, sec6TypoInit1, backwardDiff_def, ZeroMemClass.coe_zero, sub_self,
      smul_zero, map_zero, inner_zero_left, mul_zero, add_zero]

attribute [local irreducible] sec6TypoPsi0 sec6TypoInit0 sec6TypoInit1 sec6TypoSeq

private lemma backwardDiff_one_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    backwardDiff 1 x 0 = x := by
  rw [backwardDiff_def, inv_one, one_smul, sub_zero]

private lemma sec6_typo_bd_v (P : PorousCoefficients) (hs3 : 2 ≤ 3)
    (curr : DiscreteState P hs3)
    (hstep2 : IsDiscreteStepNP P hs3 1 (sec6TypoInit1 P hs3) curr) :
    backwardDiff 1 (curr.2.1 : BeamH10 P.l) ((sec6TypoInit1 P hs3).2.1 : BeamH10 P.l) =
      (curr.1 : BeamH10 P.l) - (sec6TypoPsi0 P hs3 : BeamH10 P.l) := by
  have hku := congrArg Subtype.val hstep2.kinematic_u
  rw [coe_backwardDiff_submodule] at hku
  rw [hku, sec6TypoInit1_uHat, sec6TypoInit1_u, backwardDiff_one_zero, backwardDiff_def, inv_one,
    one_smul]

private lemma inner_h10Val_congr {l : ℝ} {x y : BeamH10 l} (h : x = y) (z : BeamL2 l) :
    ⟪h10ValL l x, z⟫_ℝ = ⟪h10ValL l y, z⟫_ℝ := by
  rw [h]

private lemma inner_h10Grad_congr {l : ℝ} {x y : BeamH10 l} (h : x = y) (z : BeamL2 l) :
    ⟪h10GradL l x, z⟫_ℝ = ⟪h10GradL l y, z⟫_ℝ := by
  rw [h]

private lemma eq_zero_of_five_eq {c₁ c₂ c₃ c₄ c₅ x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ y₅ : ℝ}
    (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (h₃ : x₃ = y₃) (h₄ : x₄ = y₄) (h₅ : x₅ = y₅)
    (heq : c₁ * y₁ + c₂ * y₂ + c₃ * y₃ + c₄ * y₄ + c₅ * y₅ = 0) :
    c₁ * x₁ + c₂ * x₂ + c₃ * x₃ + c₄ * x₄ + c₅ * x₅ = 0 := by
  subst h₁ h₂ h₃ h₄ h₅; exact heq

private lemma sec6_typo_phi_eq (P : PorousCoefficients) (hs3 : 2 ≤ 3) (hJ : P.J = 1)
    (curr : DiscreteState P hs3)
    (hstep2 : IsDiscreteStepNP P hs3 1 (sec6TypoInit1 P hs3) curr)
    (htypo : ∀ φ_bar ∈ femSubspace P hs3,
      (P.J / (1 : ℝ) ^ 2) * ⟪h10ValL P.l (((sec6TypoSeq P hs3 curr 2).2.2.2.1 : BeamH10 P.l) -
          (2 : ℝ) • ((sec6TypoSeq P hs3 curr 1).2.2.2.1 : BeamH10 P.l) +
          ((sec6TypoSeq P hs3 curr 0).2.2.2.1 : BeamH10 P.l)), h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l ((sec6TypoSeq P hs3 curr 2).2.2.2.1 : BeamH10 P.l),
          h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l ((sec6TypoSeq P hs3 curr 2).1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l ((sec6TypoSeq P hs3 curr 2).2.2.2.1 : BeamH10 P.l),
          h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l ((sec6TypoSeq P hs3 curr 2).2.2.2.2 : BeamH10 P.l),
          h10ValL P.l φ_bar⟫_ℝ = 0) :
    (curr.2.2.2.1 : BeamH10 P.l) =
      (curr.1 : BeamH10 P.l) - (sec6TypoPsi0 P hs3 : BeamH10 P.l) := by
  have hbd_v := sec6_typo_bd_v P hs3 curr hstep2
  have hdiff : ∀ φ_bar ∈ femSubspace P hs3,
      ⟪h10ValL P.l ((curr.2.2.2.1 - (curr.1 - sec6TypoPsi0 P hs3) :
        ↥(femSubspace P hs3)) : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ = 0 := by
    intro φ_bar hφ
    have harg_ip : ⟪h10ValL P.l (((sec6TypoSeq P hs3 curr 2).2.2.2.1 : BeamH10 P.l) -
          (2 : ℝ) • ((sec6TypoSeq P hs3 curr 1).2.2.2.1 : BeamH10 P.l) +
          ((sec6TypoSeq P hs3 curr 0).2.2.2.1 : BeamH10 P.l)), h10GradL P.l φ_bar⟫_ℝ =
        ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ := by
      congr 2
      rw [sec6TypoSeq_two, sec6TypoSeq_one, sec6TypoSeq_zero, sec6TypoInit1_phi, sec6TypoInit0_phi,
        smul_zero, sub_zero, add_zero]
    have h1' : (P.J / (1 : ℝ) ^ 2) *
          ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0 :=
      eq_zero_of_five_eq harg_ip.symm
        (congrArg (fun s ↦ ⟪h10GradL P.l (s.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ)
          (sec6TypoSeq_two P hs3 curr).symm)
        (congrArg (fun s ↦ ⟪h10GradL P.l (s.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ)
          (sec6TypoSeq_two P hs3 curr).symm)
        (congrArg (fun s ↦ ⟪h10ValL P.l (s.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ)
          (sec6TypoSeq_two P hs3 curr).symm)
        (congrArg (fun s ↦ ⟪h10GradL P.l (s.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ)
          (sec6TypoSeq_two P hs3 curr).symm)
        (htypo φ_bar hφ)
    have h2' : P.J * ⟪h10ValL P.l ((curr.1 : BeamH10 P.l) - (sec6TypoPsi0 P hs3 : BeamH10 P.l)),
          h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0 :=
      eq_zero_of_five_eq (inner_h10Val_congr hbd_v.symm (h10GradL P.l φ_bar))
        rfl rfl rfl rfl (hstep2.eq2 φ_bar hφ)
    have h1'' : 1 * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0 := by
      have hJ1 : P.J / (1 : ℝ) ^ 2 = 1 := by rw [hJ]; norm_num
      linarith only [h1', congrArg (· * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10GradL P.l φ_bar⟫_ℝ) hJ1]
    have h2'' : 1 * ⟪h10ValL P.l ((curr.1 : BeamH10 P.l) - (sec6TypoPsi0 P hs3 : BeamH10 P.l)),
          h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (curr.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0 := by
      linarith only [h2', congrArg (· * ⟪h10ValL P.l ((curr.1 : BeamH10 P.l) -
        (sec6TypoPsi0 P hs3 : BeamH10 P.l)), h10GradL P.l φ_bar⟫_ℝ) hJ]
    rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, inner_sub_left]
    linarith only [h1'', h2'']
  exact sub_eq_zero.mp (congrArg Subtype.val (eq_zero_of_inner_val_grad_three P hdiff))

private lemma sec6_typo_he2 (P : PorousCoefficients) (hs3 : 2 ≤ 3) (curr : DiscreteState P hs3)
    (hstep2 : IsDiscreteStepNP P hs3 1 (sec6TypoInit1 P hs3) curr)
    (hbd_v_phi : backwardDiff 1 (curr.2.1 : BeamH10 P.l) ((sec6TypoInit1 P hs3).2.1 : BeamH10 P.l) =
      (curr.2.2.2.1 : BeamH10 P.l))
    (hu_eq : (curr.1 : BeamH10 P.l) =
      (curr.2.2.2.1 : BeamH10 P.l) + (sec6TypoPsi0 P hs3 : BeamH10 P.l)) :
    P.J * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      P.δ * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      P.b * ⟪h10GradL P.l ((curr.2.2.2.1 : BeamH10 P.l) + (sec6TypoPsi0 P hs3 : BeamH10 P.l)),
        h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      P.d * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l),
        h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l)⟫_ℝ = 0 :=
  eq_zero_of_five_eq
    (inner_h10Val_congr hbd_v_phi.symm (h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)))
    rfl
    (inner_h10Grad_congr hu_eq.symm (h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l)))
    rfl rfl
    (hstep2.eq2 (curr.2.2.2.1 : BeamH10 P.l) curr.2.2.2.1.2)

private lemma sec6_typo_he3 (P : PorousCoefficients) (hs3 : 2 ≤ 3) (curr : DiscreteState P hs3)
    (hstep2 : IsDiscreteStepNP P hs3 1 (sec6TypoInit1 P hs3) curr) :
    P.α * ⟪h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l),
        h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      P.κ * ⟪h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l),
        h10GradL P.l (curr.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      P.d * ⟪h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      P.k * ⟪h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l),
        h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l)⟫_ℝ = 0 := by
  have hbd_w : backwardDiff 1 (curr.2.2.2.2 : BeamH10 P.l)
      ((sec6TypoInit1 P hs3).2.2.2.2 : BeamH10 P.l) = (curr.2.2.2.2 : BeamH10 P.l) := by
    rw [sec6TypoInit1_w, backwardDiff_one_zero]
  have hbd_p : backwardDiff 1 (curr.2.2.2.1 : BeamH10 P.l)
      ((sec6TypoInit1 P hs3).2.2.2.1 : BeamH10 P.l) = (curr.2.2.2.1 : BeamH10 P.l) := by
    rw [sec6TypoInit1_phi, backwardDiff_one_zero]
  have he3_1 := inner_h10Val_congr hbd_w.symm (h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l))
  have he3_2 := inner_h10Grad_congr hbd_p.symm (h10ValL P.l (curr.2.2.2.2 : BeamH10 P.l))
  linarith only [hstep2.eq3 (curr.2.2.2.2 : BeamH10 P.l) curr.2.2.2.2.2,
    congrArg (P.α * ·) he3_1, congrArg (P.d * ·) he3_2]

private lemma sec6_typo_he1 (P : PorousCoefficients) (hs3 : 2 ≤ 3) (curr : DiscreteState P hs3)
    (hstep2 : IsDiscreteStepNP P hs3 1 (sec6TypoInit1 P hs3) curr)
    (hbd_v_phi : backwardDiff 1 (curr.2.1 : BeamH10 P.l) ((sec6TypoInit1 P hs3).2.1 : BeamH10 P.l) =
      (curr.2.2.2.1 : BeamH10 P.l))
    (hu_eq : (curr.1 : BeamH10 P.l) =
      (curr.2.2.2.1 : BeamH10 P.l) + (sec6TypoPsi0 P hs3 : BeamH10 P.l)) :
    P.ρ * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ +
      P.μ * ⟪h10GradL P.l ((curr.2.2.2.1 : BeamH10 P.l) + (sec6TypoPsi0 P hs3 : BeamH10 P.l)),
        h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ +
      P.b * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ = 0 := by
  have he1_1 : ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l),
        h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ =
      ⟪h10ValL P.l (backwardDiff 1 (curr.2.1 : BeamH10 P.l)
        ((sec6TypoInit1 P hs3).2.1 : BeamH10 P.l)),
        h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ :=
    congrArg (fun x ↦ ⟪h10ValL P.l x, h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ)
      hbd_v_phi.symm
  have he1_2 : ⟪h10GradL P.l ((curr.2.2.2.1 : BeamH10 P.l) + (sec6TypoPsi0 P hs3 : BeamH10 P.l)),
        h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ =
      ⟪h10GradL P.l (curr.1 : BeamH10 P.l),
        h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ :=
    congrArg (fun x ↦ ⟪h10GradL P.l x, h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ)
      hu_eq.symm
  calc _ = P.ρ * ⟪h10ValL P.l (backwardDiff 1 (curr.2.1 : BeamH10 P.l)
            ((sec6TypoInit1 P hs3).2.1 : BeamH10 P.l)),
          h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ +
        P.μ * ⟪h10GradL P.l (curr.1 : BeamH10 P.l),
          h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l),
          h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)⟫_ℝ := by
          rw [he1_1, he1_2]
    _ = 0 := hstep2.eq1 (sec6TypoPsi0 P hs3 : BeamH10 P.l) (sec6TypoPsi0 P hs3).2

private lemma sec6_typo_aux (P : PorousCoefficients) (hs3 : 2 ≤ 3)
    (hρ : P.ρ = 1) (hJ : P.J = 1) (hb : P.b = 1) (hμ : P.μ = 2) (hδ : P.δ = 100)
    (hξ : P.ξ = 1) (hd : P.d = 1) (hα : P.α = 1) (hκ : P.κ = 1) (hk : P.k = 1) (hl : P.l = 1) :
    ∃ (init : DiscreteState P hs3) (seq : ℕ → DiscreteState P hs3),
      DiscreteTrajectoryNP P hs3 1 2 init seq ∧
      ¬ (∀ φ_bar ∈ femSubspace P hs3,
        (P.J / (1 : ℝ) ^ 2) * ⟪h10ValL P.l (((seq 2).2.2.2.1 : BeamH10 P.l) -
            (2 : ℝ) • ((seq 1).2.2.2.1 : BeamH10 P.l) + ((seq 0).2.2.2.1 : BeamH10 P.l)),
            h10GradL P.l φ_bar⟫_ℝ +
          P.δ * ⟪h10GradL P.l ((seq 2).2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
          P.b * ⟪h10GradL P.l ((seq 2).1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.ξ * ⟪h10ValL P.l ((seq 2).2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.d * ⟪h10GradL P.l ((seq 2).2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0) := by
  have hstep1 := sec6_typo_step1 P hs3
  obtain ⟨curr, hstep2, -⟩ :=
    exists_unique_discreteStepNP P hs3 zero_lt_one (sec6TypoInit1 P hs3)
  refine ⟨sec6TypoInit0 P hs3, sec6TypoSeq P hs3 curr,
    ⟨sec6TypoSeq_zero P hs3 curr, fun n hn ↦ by
      match n with
      | 0 =>
        rw [sec6TypoSeq_zero, show (0 : ℕ) + 1 = 1 from rfl, sec6TypoSeq_one]; exact hstep1
      | 1 =>
        rw [sec6TypoSeq_one, show (1 : ℕ) + 1 = 2 from rfl, sec6TypoSeq_two]; exact hstep2⟩,
    fun htypo ↦ ?_⟩
  have hbd_v := sec6_typo_bd_v P hs3 curr hstep2
  have hφ_eq := sec6_typo_phi_eq P hs3 hJ curr hstep2 htypo
  have hu_eq : (curr.1 : BeamH10 P.l) =
      (curr.2.2.2.1 : BeamH10 P.l) + (sec6TypoPsi0 P hs3 : BeamH10 P.l) := by
    rw [hφ_eq]; abel
  have hbd_v_phi : backwardDiff 1 (curr.2.1 : BeamH10 P.l)
      ((sec6TypoInit1 P hs3).2.1 : BeamH10 P.l) = (curr.2.2.2.1 : BeamH10 P.l) :=
    hbd_v.trans hφ_eq.symm
  have hsum := sec6_typo_eq2_bound P.l_pos (curr.2.2.2.1 : BeamH10 P.l)
    (curr.2.2.2.2 : BeamH10 P.l) (sec6TypoPsi0 P hs3 : BeamH10 P.l)
    hJ hδ hb hξ hd hα hκ hk
    (sec6_typo_he2 P hs3 curr hstep2 hbd_v_phi hu_eq)
    (sec6_typo_he3 P hs3 curr hstep2)
  have hψ_v : ‖h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)‖ ≤ 1 := by
    have hs := norm_h10Val_hatBasisH10_sq P hs3 ⟨0, by omega⟩
    rw [meshStep_eq, ← sec6TypoPsi0_val, show (2 / 3 : ℝ) * (P.l / (3 : ℕ)) = 2 / 9 by
      rw [hl]; norm_num] at hs
    nlinarith only [hs, norm_nonneg (h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l))]
  have hψ_g2 : ‖h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)‖ ^ 2 = 6 := by
    have hs := norm_h10Grad_hatBasisH10_sq P hs3 ⟨0, by omega⟩
    rw [meshStep_eq, ← sec6TypoPsi0_val, show (2 : ℝ) / (P.l / (3 : ℕ)) = 6 by
      rw [hl]; norm_num] at hs
    exact hs
  have hψ_g : ‖h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l)‖ ≤ 3 := by
    nlinarith only [hψ_g2, norm_nonneg (h10GradL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l))]
  have hφg_le : ‖h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)‖ ≤ 1 / 100 := by
    have hcs : ⟪h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l),
          h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)⟫_ℝ ≤
        1 * ‖h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)‖ :=
      (real_inner_le_norm (h10ValL P.l (sec6TypoPsi0 P hs3 : BeamH10 P.l))
        (h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l))).trans
        (mul_le_mul_of_nonneg_right hψ_v
          (norm_nonneg (h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l))))
    nlinarith only [hsum, hcs, norm_nonneg (h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l))]
  have hφv_le : ‖h10ValL P.l (curr.2.2.2.1 : BeamH10 P.l)‖ ≤ 1 / 100 := by
    have hp := norm_h10Val_le_mul_grad P (curr.2.2.2.1 : BeamH10 P.l)
    have hpl : P.l * ‖h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)‖ =
        1 * ‖h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)‖ :=
      congrArg (· * ‖h10GradL P.l (curr.2.2.2.1 : BeamH10 P.l)‖) hl
    linarith only [hp, hpl, hφg_le]
  exact sec6_typo_eq1_contra (curr.2.2.2.1 : BeamH10 P.l) (sec6TypoPsi0 P hs3 : BeamH10 P.l)
    hρ hμ hb hφv_le hφg_le hψ_v hψ_g hψ_g2
    (sec6_typo_he1 P hs3 curr hstep2 hbd_v_phi hu_eq)

/-- **Section 6 `s = 3` counterexample to the printed `φ` second-difference typo (`main.tex:957`)**:
there exists a genuine two-step `(NP)` trajectory on `sec6TypoCoeffs`, `s = 3`, `Δt = 1` for which
the printed Eq. 2 with `(J / Δt²)(φ_h^2 - 2 φ_h^1 + φ_h^0, φ̄_{hx})` fails. -/
theorem counterexample_sec6_eq2_phi_typo :
    let P := sec6TypoCoeffs; let hs3 : 2 ≤ 3 := by omega
    ∃ (init : DiscreteState P hs3) (seq : ℕ → DiscreteState P hs3),
      DiscreteTrajectoryNP P hs3 1 2 init seq ∧
      ¬ (∀ φ_bar ∈ femSubspace P hs3,
        (P.J / (1 : ℝ) ^ 2) * ⟪h10ValL P.l (((seq 2).2.2.2.1 : BeamH10 P.l) -
            (2 : ℝ) • ((seq 1).2.2.2.1 : BeamH10 P.l) + ((seq 0).2.2.2.1 : BeamH10 P.l)),
            h10GradL P.l φ_bar⟫_ℝ +
          P.δ * ⟪h10GradL P.l ((seq 2).2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
          P.b * ⟪h10GradL P.l ((seq 2).1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.ξ * ⟪h10ValL P.l ((seq 2).2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.d * ⟪h10GradL P.l ((seq 2).2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0) :=
  sec6_typo_aux sec6TypoCoeffs (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl


end Papers.arxiv_2205_04337
