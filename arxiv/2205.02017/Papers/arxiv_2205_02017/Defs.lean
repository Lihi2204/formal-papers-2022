module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Christiane
   Quesne, "So (2, 1) algebra, local Fermi velocity, and position-dependent mass Dirac
   equation", arXiv:2205.02017 (v2), https://arxiv.org/abs/2205.02017, DOI:
   https://doi.org/10.1088/1751-8121/ac8588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-! # Core Definitions for $\mathrm{so}(2, 1)$ Potential Algebra and PDM–LFV Dirac Equations

Shared structures, differential and matrix operators, and definitional equations for the
formalization of Bagchi, Ghosh, and Quesne (`arXiv:2205.02017v2`,
`main-bis.tex`).
-/

public section

namespace Papers.arxiv_2205_02017

noncomputable section

/-! ### Abstract $\mathrm{so}(2, 1)$ Lie-algebra structures and Casimir operators -/

/-- A triple `(J0, Jp, Jm)` in a Lie ring satisfying the $\mathrm{so}(2, 1)$ commutation
relations `⁅Jp, Jm⁆ = -(2 • J0)`, `⁅J0, Jp⁆ = Jp`, and `⁅J0, Jm⁆ = -Jm`. -/
structure IsSo21Triple {L : Type*} [LieRing L] (J0 Jp Jm : L) : Prop where
  /-- Commutator of the raising and lowering generators. -/
  lie_jp_jm : ⁅Jp, Jm⁆ = -(2 • J0)
  /-- Commutator of the Cartan generator with the raising generator. -/
  lie_j0_jp : ⁅J0, Jp⁆ = Jp
  /-- Commutator of the Cartan generator with the lowering generator. -/
  lie_j0_jm : ⁅J0, Jm⁆ = -Jm

/-- The positive-ordered $\mathrm{so}(2, 1)$ Casimir `J0 ^ 2 - J0 - Jp * Jm`. -/
def casimirPlus {A : Type*} [Ring A] (J0 Jp Jm : A) : A := J0 ^ 2 - J0 - Jp * Jm

/-- Unapplied definitional equation for `casimirPlus`. -/
theorem casimirPlus_def {A : Type*} [Ring A] :
    (casimirPlus : A → A → A → A) = fun J0 Jp Jm ↦ J0 ^ 2 - J0 - Jp * Jm := by rfl

/-- Applied definitional equation for `casimirPlus`. -/
@[simp]
theorem casimirPlus_apply {A : Type*} [Ring A] (J0 Jp Jm : A) :
    casimirPlus J0 Jp Jm = J0 ^ 2 - J0 - Jp * Jm := by rfl

/-- The negative-ordered $\mathrm{so}(2, 1)$ Casimir `J0 ^ 2 + J0 - Jm * Jp`. -/
def casimirMinus {A : Type*} [Ring A] (J0 Jp Jm : A) : A := J0 ^ 2 + J0 - Jm * Jp

/-- Unapplied definitional equation for `casimirMinus`. -/
theorem casimirMinus_def {A : Type*} [Ring A] :
    (casimirMinus : A → A → A → A) = fun J0 Jp Jm ↦ J0 ^ 2 + J0 - Jm * Jp := by rfl

/-- Applied definitional equation for `casimirMinus`. -/
@[simp]
theorem casimirMinus_apply {A : Type*} [Ring A] (J0 Jp Jm : A) :
    casimirMinus J0 Jp Jm = J0 ^ 2 + J0 - Jm * Jp := by rfl

/-! ### Von Roos PDM kinetic operator and effective potential -/

/-- The von Roos PDM kinetic energy operator with $\mu(x) = \frac{1}{2} M(x)$, $\hbar = 1$,
and $\hat{p} = -i \partial_x$. -/
def vonRoosKinetic (η β γ : ℝ) (M : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / 4 : ℂ) *
    ((((1 / 2 * M x) ^ η : ℝ) : ℂ) *
        deriv (fun t ↦ (((1 / 2 * M t) ^ β : ℝ) : ℂ) *
          deriv (fun u ↦ (((1 / 2 * M u) ^ γ : ℝ) : ℂ) * ψ u) t) x +
      (((1 / 2 * M x) ^ γ : ℝ) : ℂ) *
        deriv (fun t ↦ (((1 / 2 * M t) ^ β : ℝ) : ℂ) *
          deriv (fun u ↦ (((1 / 2 * M u) ^ η : ℝ) : ℂ) * ψ u) t) x)

/-- Unapplied definitional equation for `vonRoosKinetic`. -/
theorem vonRoosKinetic_def :
    vonRoosKinetic = fun (η β γ : ℝ) (M : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) ↦
      -(1 / 4 : ℂ) *
        ((((1 / 2 * M x) ^ η : ℝ) : ℂ) *
            deriv (fun t ↦ (((1 / 2 * M t) ^ β : ℝ) : ℂ) *
              deriv (fun u ↦ (((1 / 2 * M u) ^ γ : ℝ) : ℂ) * ψ u) t) x +
          (((1 / 2 * M x) ^ γ : ℝ) : ℂ) *
            deriv (fun t ↦ (((1 / 2 * M t) ^ β : ℝ) : ℂ) *
              deriv (fun u ↦ (((1 / 2 * M u) ^ η : ℝ) : ℂ) * ψ u) t) x) := by rfl

/-- Applied definitional equation for `vonRoosKinetic`. -/
@[simp]
theorem vonRoosKinetic_apply (η β γ : ℝ) (M : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    vonRoosKinetic η β γ M ψ x =
      -(1 / 4 : ℂ) *
        ((((1 / 2 * M x) ^ η : ℝ) : ℂ) *
            deriv (fun t ↦ (((1 / 2 * M t) ^ β : ℝ) : ℂ) *
              deriv (fun u ↦ (((1 / 2 * M u) ^ γ : ℝ) : ℂ) * ψ u) t) x +
          (((1 / 2 * M x) ^ γ : ℝ) : ℂ) *
            deriv (fun t ↦ (((1 / 2 * M t) ^ β : ℝ) : ℂ) *
              deriv (fun u ↦ (((1 / 2 * M u) ^ η : ℝ) : ℂ) * ψ u) t) x) := by rfl

/-- The effective potential arising from the von Roos ambiguity reduction. -/
def vonRoosVeff (η β : ℝ) (M V : ℝ → ℝ) (x : ℝ) : ℝ :=
  V x + (1 / 2) * (β + 1) * deriv (deriv M) x / M x ^ 2 -
    (η * (η + β + 1) + β + 1) * deriv M x ^ 2 / M x ^ 3

/-- Unapplied definitional equation for `vonRoosVeff`. -/
theorem vonRoosVeff_def :
    vonRoosVeff = fun (η β : ℝ) (M V : ℝ → ℝ) (x : ℝ) ↦
      V x + (1 / 2) * (β + 1) * deriv (deriv M) x / M x ^ 2 -
        (η * (η + β + 1) + β + 1) * deriv M x ^ 2 / M x ^ 3 := by rfl

/-- Applied definitional equation for `vonRoosVeff`. -/
@[simp]
theorem vonRoosVeff_apply (η β : ℝ) (M V : ℝ → ℝ) (x : ℝ) :
    vonRoosVeff η β M V x =
      V x + (1 / 2) * (β + 1) * deriv (deriv M) x / M x ^ 2 -
        (η * (η + β + 1) + β + 1) * deriv M x ^ 2 / M x ^ 3 := by rfl

/-- The position-dependent mass Schr\"odinger operator `-d/dx (M(x)⁻¹ dψ/dx) + V_eff(x) ψ(x)`. -/
def pdmSchrodingerOp (M V_eff : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψ t) x + (V_eff x : ℂ) * ψ x

/-- Unapplied definitional equation for `pdmSchrodingerOp`. -/
theorem pdmSchrodingerOp_def :
    pdmSchrodingerOp = fun (M V_eff : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) ↦
      -deriv (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψ t) x + (V_eff x : ℂ) * ψ x := by rfl

/-- Applied definitional equation for `pdmSchrodingerOp`. -/
@[simp]
theorem pdmSchrodingerOp_apply (M V_eff : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    pdmSchrodingerOp M V_eff ψ x =
      -deriv (fun t ↦ ((M t)⁻¹ : ℂ) * deriv ψ t) x + (V_eff x : ℂ) * ψ x := by rfl

/-! ### PDM $\mathrm{so}(2, 1)$ differential operators and coupled ODE predicate -/

/-- The Cartan generator `J0 = -i ∂_φ` on two-variable complex functions. -/
def soGenJ0 (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) : ℂ := -Complex.I * deriv (fun θ ↦ Ψ x θ) φ

/-- Unapplied definitional equation for `soGenJ0`. -/
theorem soGenJ0_def :
    soGenJ0 = fun (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) ↦ -Complex.I * deriv (fun θ ↦ Ψ x θ) φ := by rfl

/-- Applied definitional equation for `soGenJ0`. -/
@[simp]
theorem soGenJ0_apply (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) :
    soGenJ0 Ψ x φ = -Complex.I * deriv (fun θ ↦ Ψ x θ) φ := by rfl

/-- The raising generator `J_+` in the PDM differential realization. -/
def soGenJPlus (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ : ℂ)) *
    ((√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
      (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ - (1 / 2 : ℂ) * Ψ x φ) +
      (G x : ℂ) * Ψ x φ)

/-- Unapplied definitional equation for `soGenJPlus`. -/
theorem soGenJPlus_def :
    soGenJPlus = fun (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) ↦
      Complex.exp (Complex.I * (φ : ℂ)) *
        ((√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
          (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ - (1 / 2 : ℂ) * Ψ x φ) +
          (G x : ℂ) * Ψ x φ) := by rfl

/-- Applied definitional equation for `soGenJPlus`. -/
@[simp]
theorem soGenJPlus_apply (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) :
    soGenJPlus M F G Ψ x φ =
      Complex.exp (Complex.I * (φ : ℂ)) *
        ((√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
          (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ - (1 / 2 : ℂ) * Ψ x φ) +
          (G x : ℂ) * Ψ x φ) := by rfl

/-- The lowering generator `J_-` in the PDM differential realization. -/
def soGenJMinus (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (φ : ℂ)) *
    (-(√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
      (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ + (1 / 2 : ℂ) * Ψ x φ) +
      (G x : ℂ) * Ψ x φ)

/-- Unapplied definitional equation for `soGenJMinus`. -/
theorem soGenJMinus_def :
    soGenJMinus = fun (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) ↦
      Complex.exp (-Complex.I * (φ : ℂ)) *
        (-(√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
          (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ + (1 / 2 : ℂ) * Ψ x φ) +
          (G x : ℂ) * Ψ x φ) := by rfl

/-- Applied definitional equation for `soGenJMinus`. -/
@[simp]
theorem soGenJMinus_apply (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) :
    soGenJMinus M F G Ψ x φ =
      Complex.exp (-Complex.I * (φ : ℂ)) *
        (-(√(M x) : ℂ)⁻¹ * deriv (fun u ↦ Ψ u φ) x +
          (F x : ℂ) * (Complex.I * deriv (fun θ ↦ Ψ x θ) φ + (1 / 2 : ℂ) * Ψ x φ) +
          (G x : ℂ) * Ψ x φ) := by rfl

/-- The $\mathrm{so}(2, 1)$ differential Casimir operator `J0^2 - J0 - J_+ J_-`. -/
def soCasimirOp (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) : ℂ :=
  soGenJ0 (soGenJ0 Ψ) x φ - soGenJ0 Ψ x φ - soGenJPlus M F G (soGenJMinus M F G Ψ) x φ

/-- Unapplied definitional equation for `soCasimirOp`. -/
theorem soCasimirOp_def :
    soCasimirOp = fun (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) ↦
      soGenJ0 (soGenJ0 Ψ) x φ - soGenJ0 Ψ x φ - soGenJPlus M F G (soGenJMinus M F G Ψ) x φ := by
  rfl

/-- Applied definitional equation for `soCasimirOp`. -/
@[simp]
theorem soCasimirOp_apply (M F G : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (x φ : ℝ) :
    soCasimirOp M F G Ψ x φ =
      soGenJ0 (soGenJ0 Ψ) x φ - soGenJ0 Ψ x φ - soGenJPlus M F G (soGenJMinus M F G Ψ) x φ := by
  rfl

/-- Coupled ODE conditions on `(M, F, G)` over `U` ensuring the PDM differential generators
satisfy the $\mathrm{so}(2, 1)$ commutation relations. -/
structure IsSo21CoupledODE (M F G : ℝ → ℝ) (U : Set ℝ) : Prop where
  /-- Positivity of the mass function on `U`. -/
  pos : ∀ x ∈ U, 0 < M x
  /-- First-order Riccati-type ODE for `F`. -/
  hasDerivAt_F : ∀ x ∈ U, HasDerivAt F (√(M x) * (1 - F x ^ 2)) x
  /-- First-order linear ODE for `G`. -/
  hasDerivAt_G : ∀ x ∈ U, HasDerivAt G (-√(M x) * F x * G x) x

/-- Predicate equivalence for `IsSo21CoupledODE`. -/
theorem isSo21CoupledODE_iff {M F G : ℝ → ℝ} {U : Set ℝ} :
    IsSo21CoupledODE M F G U ↔
      ∀ x ∈ U, 0 < M x ∧ HasDerivAt F (√(M x) * (1 - F x ^ 2)) x ∧
        HasDerivAt G (-√(M x) * F x * G x) x :=
  ⟨fun h x hx ↦ ⟨h.pos x hx, h.hasDerivAt_F x hx, h.hasDerivAt_G x hx⟩,
    fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2.1, fun x hx ↦ (h x hx).2.2⟩⟩

/-- Restriction of `IsSo21CoupledODE` to a subset. -/
theorem IsSo21CoupledODE.mono {M F G : ℝ → ℝ} {U V : Set ℝ}
    (h : IsSo21CoupledODE M F G U) (hVU : V ⊆ U) : IsSo21CoupledODE M F G V where
  pos x hx := h.pos x (hVU hx)
  hasDerivAt_F x hx := h.hasDerivAt_F x (hVU hx)
  hasDerivAt_G x hx := h.hasDerivAt_G x (hVU hx)

/-- Derivative formula for `F` from `IsSo21CoupledODE`. -/
theorem IsSo21CoupledODE.deriv_F {M F G : ℝ → ℝ} {U : Set ℝ}
    (h : IsSo21CoupledODE M F G U) {x : ℝ} (hx : x ∈ U) :
    deriv F x = √(M x) * (1 - F x ^ 2) := (h.hasDerivAt_F x hx).deriv

/-- Derivative formula for `G` from `IsSo21CoupledODE`. -/
theorem IsSo21CoupledODE.deriv_G {M F G : ℝ → ℝ} {U : Set ℝ}
    (h : IsSo21CoupledODE M F G U) {x : ℝ} (hx : x ∈ U) :
    deriv G x = -√(M x) * F x * G x := (h.hasDerivAt_G x hx).deriv

/-- The one-parameter $\mathrm{so}(2, 1)$ potential family `V_s(x)`. -/
def soPotential (M F G : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (√(M x))⁻¹ * ((1 / 4 - s ^ 2) * deriv F x + 2 * s * deriv G x) + G x ^ 2

/-- Unapplied definitional equation for `soPotential`. -/
theorem soPotential_def :
    soPotential = fun (M F G : ℝ → ℝ) (s x : ℝ) ↦
      (√(M x))⁻¹ * ((1 / 4 - s ^ 2) * deriv F x + 2 * s * deriv G x) + G x ^ 2 := by rfl

/-- Applied definitional equation for `soPotential`. -/
@[simp]
theorem soPotential_apply (M F G : ℝ → ℝ) (s x : ℝ) :
    soPotential M F G s x =
      (√(M x))⁻¹ * ((1 / 4 - s ^ 2) * deriv F x + 2 * s * deriv G x) + G x ^ 2 := by rfl

/-- The $\mathrm{so}(2, 1)$ energy level `E_k = -(k - 1 / 2) ^ 2`. -/
def soEnergy (k : ℝ) : ℝ := -(k - 1 / 2) ^ 2

/-- Unapplied definitional equation for `soEnergy`. -/
theorem soEnergy_def : soEnergy = fun (k : ℝ) ↦ -(k - 1 / 2) ^ 2 := by rfl

/-- Applied definitional equation for `soEnergy`. -/
@[simp]
theorem soEnergy_apply (k : ℝ) : soEnergy k = -(k - 1 / 2) ^ 2 := by rfl

/-- The inverse-square-root PDM Schr\"odinger operator
`-(M(x))⁻¹/² d/dx ((M(x))⁻¹/² dχ/dx) + V_s(x) χ(x)`. -/
def soInvSqrtSchrodingerOp (M Vs : ℝ → ℝ) (χ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(√(M x) : ℂ)⁻¹ * deriv (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv χ t) x + (Vs x : ℂ) * χ x

/-- Unapplied definitional equation for `soInvSqrtSchrodingerOp`. -/
theorem soInvSqrtSchrodingerOp_def :
    soInvSqrtSchrodingerOp = fun (M Vs : ℝ → ℝ) (χ : ℝ → ℂ) (x : ℝ) ↦
      -(√(M x) : ℂ)⁻¹ * deriv (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv χ t) x + (Vs x : ℂ) * χ x := by
  rfl

/-- Applied definitional equation for `soInvSqrtSchrodingerOp`. -/
@[simp]
theorem soInvSqrtSchrodingerOp_apply (M Vs : ℝ → ℝ) (χ : ℝ → ℂ) (x : ℝ) :
    soInvSqrtSchrodingerOp M Vs χ x =
      -(√(M x) : ℂ)⁻¹ * deriv (fun t ↦ (√(M t) : ℂ)⁻¹ * deriv χ t) x + (Vs x : ℂ) * χ x := by
  rfl

/-- Separated basis state `|ks⟩ = χ(x) exp(i s φ)`. -/
def sepBasisState (χ : ℝ → ℂ) (s : ℝ) (x φ : ℝ) : ℂ :=
  χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ))

/-- Unapplied definitional equation for `sepBasisState`. -/
theorem sepBasisState_def :
    sepBasisState = fun (χ : ℝ → ℂ) (s : ℝ) (x φ : ℝ) ↦
      χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by rfl

/-- Applied definitional equation for `sepBasisState`. -/
@[simp]
theorem sepBasisState_apply (χ : ℝ → ℂ) (s x φ : ℝ) :
    sepBasisState χ s x φ = χ x * Complex.exp (Complex.I * (s : ℂ) * (φ : ℂ)) := by rfl

/-! ### Pauli matrices and PDM–LFV Dirac operators -/

/-- The Pauli matrix $\sigma_x$ realized via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Definitional equation for `pauliX`. -/
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl

/-- The Pauli matrix $\sigma_y$ realized via `TauCeti.pauli`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Definitional equation for `pauliY`. -/
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by rfl

/-- The Pauli matrix $\sigma_z$ realized via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Definitional equation for `pauliZ`. -/
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl

/-- One-dimensional Dirac Hamiltonian with constant Fermi velocity `vf`, constant mass `m0`,
pseudoscalar potential `W`, and electrostatic potential `V`. -/
def diracHamConst (vf m0 : ℝ) (W V : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  (vf : ℂ) • pauliX.mulVec (-Complex.I • deriv ψ x) +
    (W x : ℂ) • pauliY.mulVec (ψ x) +
    ((m0 * vf ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x) +
    (V x : ℂ) • ψ x

/-- Unapplied definitional equation for `diracHamConst`. -/
theorem diracHamConst_def :
    diracHamConst = fun (vf m0 : ℝ) (W V : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) ↦
      (vf : ℂ) • pauliX.mulVec (-Complex.I • deriv ψ x) +
        (W x : ℂ) • pauliY.mulVec (ψ x) +
        ((m0 * vf ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x) +
        (V x : ℂ) • ψ x := by rfl

/-- Applied definitional equation for `diracHamConst`. -/
@[simp]
theorem diracHamConst_apply (vf m0 : ℝ) (W V : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    diracHamConst vf m0 W V ψ x =
      (vf : ℂ) • pauliX.mulVec (-Complex.I • deriv ψ x) +
        (W x : ℂ) • pauliY.mulVec (ψ x) +
        ((m0 * vf ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x) +
        (V x : ℂ) • ψ x := by rfl

/-- One-dimensional Dirac Hamiltonian with local Fermi velocity `vf`, position-dependent mass
`m`, pseudoscalar potential `W`, and symmetric kinetic ordering
$\sqrt{v_f(x)} \sigma_x \hat{p}_x \sqrt{v_f(x)}$. -/
def diracHamPDM (vf m W : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) : Fin 2 → ℂ :=
  (√(vf x) : ℂ) • pauliX.mulVec (-Complex.I • deriv (fun t ↦ (√(vf t) : ℂ) • ψ t) x) +
    (W x : ℂ) • pauliY.mulVec (ψ x) +
    ((m x * vf x ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x)

/-- Unapplied definitional equation for `diracHamPDM`. -/
theorem diracHamPDM_def :
    diracHamPDM = fun (vf m W : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) ↦
      (√(vf x) : ℂ) • pauliX.mulVec (-Complex.I • deriv (fun t ↦ (√(vf t) : ℂ) • ψ t) x) +
        (W x : ℂ) • pauliY.mulVec (ψ x) +
        ((m x * vf x ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x) := by rfl

/-- Applied definitional equation for `diracHamPDM`. -/
@[simp]
theorem diracHamPDM_apply (vf m W : ℝ → ℝ) (ψ : ℝ → Fin 2 → ℂ) (x : ℝ) :
    diracHamPDM vf m W ψ x =
      (√(vf x) : ℂ) • pauliX.mulVec (-Complex.I • deriv (fun t ↦ (√(vf t) : ℂ) • ψ t) x) +
        (W x : ℂ) • pauliY.mulVec (ψ x) +
        ((m x * vf x ^ 2 : ℝ) : ℂ) • pauliZ.mulVec (ψ x) := by rfl

/-- The shifted upper mass-velocity combination `D_+(x) = E + m(x) v_f(x)^2`. -/
def diracDPlus (E : ℝ) (m vf : ℝ → ℝ) (x : ℝ) : ℝ := E + m x * vf x ^ 2

/-- Unapplied definitional equation for `diracDPlus`. -/
theorem diracDPlus_def :
    diracDPlus = fun (E : ℝ) (m vf : ℝ → ℝ) (x : ℝ) ↦ E + m x * vf x ^ 2 := by rfl

/-- Applied definitional equation for `diracDPlus`. -/
@[simp]
theorem diracDPlus_apply (E : ℝ) (m vf : ℝ → ℝ) (x : ℝ) :
    diracDPlus E m vf x = E + m x * vf x ^ 2 := by rfl

/-- The shifted lower mass-velocity combination `D_-(x) = E - m(x) v_f(x)^2`. -/
def diracDMinus (E : ℝ) (m vf : ℝ → ℝ) (x : ℝ) : ℝ := E - m x * vf x ^ 2

/-- Unapplied definitional equation for `diracDMinus`. -/
theorem diracDMinus_def :
    diracDMinus = fun (E : ℝ) (m vf : ℝ → ℝ) (x : ℝ) ↦ E - m x * vf x ^ 2 := by rfl

/-- Applied definitional equation for `diracDMinus`. -/
@[simp]
theorem diracDMinus_apply (E : ℝ) (m vf : ℝ → ℝ) (x : ℝ) :
    diracDMinus E m vf x = E - m x * vf x ^ 2 := by rfl

/-- The second-order disentangled differential operator acting on the upper spinor component
`ψp` obtained by eliminating the lower component `ψm`. -/
def disentangledUpperOp (E : ℝ) (vf m W : ℝ → ℝ) (ψp : ℝ → ℂ) (x : ℝ) : ℂ :=
  let Dp := diracDPlus E m vf;
  -((vf x ^ 2 / Dp x : ℝ) : ℂ) * deriv (deriv ψp) x -
    (deriv (fun t ↦ vf t ^ 2 / Dp t) x : ℂ) * deriv ψp x +
    (((Dp x)⁻¹ * (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) +
        vf x * deriv (fun t ↦ W t / Dp t) x -
        (1 / 2) * vf x * deriv vf x * deriv (fun t ↦ (Dp t)⁻¹) x : ℝ) : ℂ) * ψp x

/-- Unapplied definitional equation for `disentangledUpperOp`. -/
theorem disentangledUpperOp_def :
    disentangledUpperOp = fun (E : ℝ) (vf m W : ℝ → ℝ) (ψp : ℝ → ℂ) (x : ℝ) ↦
      let Dp := diracDPlus E m vf;
      -((vf x ^ 2 / Dp x : ℝ) : ℂ) * deriv (deriv ψp) x -
        (deriv (fun t ↦ vf t ^ 2 / Dp t) x : ℂ) * deriv ψp x +
        (((Dp x)⁻¹ *
            (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) +
            vf x * deriv (fun t ↦ W t / Dp t) x -
            (1 / 2) * vf x * deriv vf x * deriv (fun t ↦ (Dp t)⁻¹) x : ℝ) : ℂ) * ψp x := by
  rfl

/-- Applied definitional equation for `disentangledUpperOp`. -/
@[simp]
theorem disentangledUpperOp_apply (E : ℝ) (vf m W : ℝ → ℝ) (ψp : ℝ → ℂ) (x : ℝ) :
    disentangledUpperOp E vf m W ψp x =
      -((vf x ^ 2 / diracDPlus E m vf x : ℝ) : ℂ) * deriv (deriv ψp) x -
        (deriv (fun t ↦ vf t ^ 2 / diracDPlus E m vf t) x : ℂ) * deriv ψp x +
        (((diracDPlus E m vf x)⁻¹ *
            (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) +
            vf x * deriv (fun t ↦ W t / diracDPlus E m vf t) x -
            (1 / 2) * vf x * deriv vf x *
              deriv (fun t ↦ (diracDPlus E m vf t)⁻¹) x : ℝ) : ℂ) * ψp x := by
  rfl

/-- Lower spinor component determined algebraically from the upper component `ψp` when
`diracDPlus E m vf` is nonvanishing. -/
def diracLowerOfUpper (E : ℝ) (vf m W : ℝ → ℝ) (ψp : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((diracDPlus E m vf x)⁻¹ : ℂ) *
    (-Complex.I * (√(vf x) : ℂ) * deriv (fun s ↦ (√(vf s) : ℂ) * ψp s) x +
      Complex.I * (W x : ℂ) * ψp x)

/-- Unapplied definitional equation for `diracLowerOfUpper`. -/
theorem diracLowerOfUpper_def :
    diracLowerOfUpper = fun (E : ℝ) (vf m W : ℝ → ℝ) (ψp : ℝ → ℂ) (x : ℝ) ↦
      ((diracDPlus E m vf x)⁻¹ : ℂ) *
        (-Complex.I * (√(vf x) : ℂ) * deriv (fun s ↦ (√(vf s) : ℂ) * ψp s) x +
          Complex.I * (W x : ℂ) * ψp x) := by rfl

/-- Applied definitional equation for `diracLowerOfUpper`. -/
@[simp]
theorem diracLowerOfUpper_apply (E : ℝ) (vf m W : ℝ → ℝ) (ψp : ℝ → ℂ) (x : ℝ) :
    diracLowerOfUpper E vf m W ψp x =
      ((diracDPlus E m vf x)⁻¹ : ℂ) *
        (-Complex.I * (√(vf x) : ℂ) * deriv (fun s ↦ (√(vf s) : ℂ) * ψp s) x +
          Complex.I * (W x : ℂ) * ψp x) := by rfl

/-- The second-order disentangled differential operator acting on the lower spinor component
`ψm` obtained by eliminating the upper component `ψp` when `diracDMinus E m vf` is nonvanishing. -/
def disentangledLowerOp (E : ℝ) (vf m W : ℝ → ℝ) (ψm : ℝ → ℂ) (x : ℝ) : ℂ :=
  let Dm := diracDMinus E m vf;
  -((vf x ^ 2 / Dm x : ℝ) : ℂ) * deriv (deriv ψm) x -
    (deriv (fun t ↦ vf t ^ 2 / Dm t) x : ℂ) * deriv ψm x +
    (((Dm x)⁻¹ * (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) -
        vf x * deriv (fun t ↦ W t / Dm t) x -
        (1 / 2) * vf x * deriv vf x * deriv (fun t ↦ (Dm t)⁻¹) x : ℝ) : ℂ) * ψm x

/-- Unapplied definitional equation for `disentangledLowerOp`. -/
theorem disentangledLowerOp_def :
    disentangledLowerOp = fun (E : ℝ) (vf m W : ℝ → ℝ) (ψm : ℝ → ℂ) (x : ℝ) ↦
      let Dm := diracDMinus E m vf;
      -((vf x ^ 2 / Dm x : ℝ) : ℂ) * deriv (deriv ψm) x -
        (deriv (fun t ↦ vf t ^ 2 / Dm t) x : ℂ) * deriv ψm x +
        (((Dm x)⁻¹ *
            (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) -
            vf x * deriv (fun t ↦ W t / Dm t) x -
            (1 / 2) * vf x * deriv vf x * deriv (fun t ↦ (Dm t)⁻¹) x : ℝ) : ℂ) * ψm x := by
  rfl

/-- Applied definitional equation for `disentangledLowerOp`. -/
@[simp]
theorem disentangledLowerOp_apply (E : ℝ) (vf m W : ℝ → ℝ) (ψm : ℝ → ℂ) (x : ℝ) :
    disentangledLowerOp E vf m W ψm x =
      -((vf x ^ 2 / diracDMinus E m vf x : ℝ) : ℂ) * deriv (deriv ψm) x -
        (deriv (fun t ↦ vf t ^ 2 / diracDMinus E m vf t) x : ℂ) * deriv ψm x +
        (((diracDMinus E m vf x)⁻¹ *
            (W x ^ 2 - (1 / 4) * deriv vf x ^ 2 - (1 / 2) * vf x * deriv (deriv vf) x) -
            vf x * deriv (fun t ↦ W t / diracDMinus E m vf t) x -
            (1 / 2) * vf x * deriv vf x *
              deriv (fun t ↦ (diracDMinus E m vf t)⁻¹) x : ℝ) : ℂ) * ψm x := by
  rfl

/-- Upper spinor component determined algebraically from the lower component `ψm` when
`diracDMinus E m vf` is nonvanishing. -/
def diracUpperOfLower (E : ℝ) (vf m W : ℝ → ℝ) (ψm : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((diracDMinus E m vf x)⁻¹ : ℂ) *
    (-Complex.I * (√(vf x) : ℂ) * deriv (fun s ↦ (√(vf s) : ℂ) * ψm s) x -
      Complex.I * (W x : ℂ) * ψm x)

/-- Unapplied definitional equation for `diracUpperOfLower`. -/
theorem diracUpperOfLower_def :
    diracUpperOfLower = fun (E : ℝ) (vf m W : ℝ → ℝ) (ψm : ℝ → ℂ) (x : ℝ) ↦
      ((diracDMinus E m vf x)⁻¹ : ℂ) *
        (-Complex.I * (√(vf x) : ℂ) * deriv (fun s ↦ (√(vf s) : ℂ) * ψm s) x -
          Complex.I * (W x : ℂ) * ψm x) := by rfl

/-- Applied definitional equation for `diracUpperOfLower`. -/
@[simp]
theorem diracUpperOfLower_apply (E : ℝ) (vf m W : ℝ → ℝ) (ψm : ℝ → ℂ) (x : ℝ) :
    diracUpperOfLower E vf m W ψm x =
      ((diracDMinus E m vf x)⁻¹ : ℂ) *
        (-Complex.I * (√(vf x) : ℂ) * deriv (fun s ↦ (√(vf s) : ℂ) * ψm s) x -
          Complex.I * (W x : ℂ) * ψm x) := by rfl

/-- The Riccati equation `W(x)^2 + v_f(x) W'(x) = V_s(x)` on a set `U` relating the pseudoscalar
potential `W` to the $\mathrm{so}(2, 1)$ partner potential `V_s`. -/
def riccatiPotentialEq (vf W Vs : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ x ∈ U, W x ^ 2 + vf x * deriv W x = Vs x

/-- Unapplied definitional equation for `riccatiPotentialEq`. -/
theorem riccatiPotentialEq_def :
    riccatiPotentialEq = fun (vf W Vs : ℝ → ℝ) (U : Set ℝ) ↦
      ∀ x ∈ U, W x ^ 2 + vf x * deriv W x = Vs x := by rfl

/-- Applied characterization of `riccatiPotentialEq`. -/
@[simp]
theorem riccatiPotentialEq_apply (vf W Vs : ℝ → ℝ) (U : Set ℝ) :
    riccatiPotentialEq vf W Vs U ↔ ∀ x ∈ U, W x ^ 2 + vf x * deriv W x = Vs x := Iff.rfl

/-- Characterization of `riccatiPotentialEq` for explicit rewriting. -/
theorem riccatiPotentialEq_iff (vf W Vs : ℝ → ℝ) (U : Set ℝ) :
    riccatiPotentialEq vf W Vs U ↔ ∀ x ∈ U, W x ^ 2 + vf x * deriv W x = Vs x := Iff.rfl

end

end Papers.arxiv_2205_02017
