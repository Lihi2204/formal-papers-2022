module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.MultiSpeciesBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-Particle Boundary Matching and Yang Scattering Operators

Formalization of the two-particle Schrödinger difference equations, boundary subtraction, left
regular representation, Yang scattering operators $Y_{12}^{ab}(\Delta)$ and
$S_{12}^{ab}(\Delta)$, reflection and transmission coefficients $R_{12}^{ab}(\Delta)$ and
$T_{12}^{ab}(\Delta)$, sector-antisymmetry of trial wave functions, and the sector-wave contact
matching theorems from Section IV and Appendix C of Zhang and Mussardo (`arXiv:2205.03425v1`)
under standard Lean axioms.

## Main declarations

- **Two-particle difference equations and contact condition**: `addUnitCoord`, `addUnitCoord_def`,
  `subUnitCoord`, `subUnitCoord_def`, `NonAdjacentDiffEq`, `NonAdjacentDiffEq_def`,
  `AdjacentDiffEq`, `AdjacentDiffEq_def`, `TwoBodyBoundaryCond`, `TwoBodyBoundaryCond_def`,
  `adjacentDiffEq_iff_twoBodyBoundaryCond`.
- **Left regular representation and Yang $Y$/$S$ operators**: `leftRegRep`, `leftRegRep_apply`,
  `leftRegRep_swap_mul_self`, `yangReflCoeff`, `yangReflCoeff_def`, `yangTransCoeff`,
  `yangTransCoeff_def`, `yangYOp`, `yangYOp_def`, `yangSOp`, `yangSOp_def`, `yangSOp_eq`,
  `yangMatchingEq_iff`, `betheSectorWave`, `betheSectorWave_def`,
  `betheSectorWave_comp_perm`, `isSectorAntisymmetric_betheSectorWave`,
  `betheSectorWave_boundary_of_matching`, `betheSectorWave_boundary_of_matching_one`,
  `betheSectorWave_adj_boundary_of_rightMatching`, `betheSectorWave_adj_boundary_of_yangYOp`,
  `betheSectorWave_adj_boundary_of_rightYang`, `betheSectorWave_boundary_of_yangYOp`,
  `betheSectorWave_boundary_of_yangYOp_one`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`).
- Section IV (`\label{sec:multi}`, `\eqref{eq:multiwf}`, `\eqref{eq:Ydef}`, lines 392–415) and
  Appendix C (`\label{sec:Smat}`, lines 618–680).

## Formalization notes

In Appendix C (`AFMXXZPRB2nd.tex:625-667`, `arXiv:2205.03425v1`), the boundary derivation writes
shifted slots $a, a + 1$ and left-multiplied sector $\tau_{a(a+1)} Q$, agreeing with
`leftRegRep n (Equiv.swap a b)` when $Q$ fixes $a$ and $b$ (in particular in the fundamental
sector $Q = 1$; see `betheSectorWave_boundary_of_matching`,
`betheSectorWave_boundary_of_matching_one`, `betheSectorWave_boundary_of_yangYOp`, and
`betheSectorWave_boundary_of_yangYOp_one`). For general $Q \ne 1$ with adjacent coordinates
$q_{Q b} = q_{Q a} + 1$ (line 625), `TwoBodyBoundaryCond` acts at slots $(Q a, Q b)$ and couples
sector $Q$ to $\tau_{Q(a), Q(b)} Q = Q \tau_{ab}$ by right multiplication on $Q$, matching Section
IV (line 403), as formalized in `betheSectorWave_adj_boundary_of_rightMatching`,
`betheSectorWave_adj_boundary_of_yangYOp`, and `betheSectorWave_adj_boundary_of_rightYang` (and
line 657 prints $(\mu_i \mu_j)^a$ for $(\mu_i \mu_j)^{q_{Q a}}$). See
`Papers/arxiv_2205_03425/README.md`.
-/

public section

namespace Papers.arxiv_2205_03425

/-! ### 1. Two-particle difference equations and boundary matching -/

/-- Shifts the lattice coordinate of slot $i$ by $+1$, leaving its species index unchanged. -/
def addUnitCoord {n : ℕ} {Coord Color : Type*} [Add Coord] [One Coord] [DecidableEq (Fin n)]
    (i : Fin n) (x : Fin n → Coord × Color) : Fin n → Coord × Color :=
  Function.update x i ((x i).1 + 1, (x i).2)

/-- Unfolded formula for `addUnitCoord`. -/
theorem addUnitCoord_def {n : ℕ} {Coord Color : Type*} [Add Coord] [One Coord]
    [DecidableEq (Fin n)] (i : Fin n) (x : Fin n → Coord × Color) :
    addUnitCoord i x = Function.update x i ((x i).1 + 1, (x i).2) := by
  rfl

/-- Shifts the lattice coordinate of slot $i$ by $-1$, leaving its species index unchanged. -/
def subUnitCoord {n : ℕ} {Coord Color : Type*} [Sub Coord] [One Coord] [DecidableEq (Fin n)]
    (i : Fin n) (x : Fin n → Coord × Color) : Fin n → Coord × Color :=
  Function.update x i ((x i).1 - 1, (x i).2)

/-- Unfolded formula for `subUnitCoord`. -/
theorem subUnitCoord_def {n : ℕ} {Coord Color : Type*} [Sub Coord] [One Coord]
    [DecidableEq (Fin n)] (i : Fin n) (x : Fin n → Coord × Color) :
    subUnitCoord i x = Function.update x i ((x i).1 - 1, (x i).2) := by
  rfl

/-- Non-adjacent multi-species Schrödinger difference equation
$-\sum_{i=1}^n [\psi_Q(\mathbf{x} - \mathbf{e}_i) + \psi_Q(\mathbf{x} + \mathbf{e}_i)] -
(L - 2n)\psi_Q(\mathbf{x}) = E \psi_Q(\mathbf{x})$. -/
def NonAdjacentDiffEq {n : ℕ} {Coord Color : Type*} [AddGroup Coord] [One Coord]
    (L : ℕ) (E : ℂ) (ψ : Equiv.Perm (Fin n) → (Fin n → Coord × Color) → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → Coord × Color) : Prop :=
  -(∑ i : Fin n, (ψ Q (subUnitCoord i x) + ψ Q (addUnitCoord i x))) -
    ((L : ℂ) - 2 * (n : ℂ)) * ψ Q x = E * ψ Q x

/-- Unfolded characterization of `NonAdjacentDiffEq`. -/
theorem NonAdjacentDiffEq_def {n : ℕ} {Coord Color : Type*} [AddGroup Coord] [One Coord]
    (L : ℕ) (E : ℂ) (ψ : Equiv.Perm (Fin n) → (Fin n → Coord × Color) → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → Coord × Color) :
    NonAdjacentDiffEq L E ψ Q x ↔
      -(∑ i : Fin n, (ψ Q (subUnitCoord i x) + ψ Q (addUnitCoord i x))) -
        ((L : ℂ) - 2 * (n : ℂ)) * ψ Q x = E * ψ Q x := by
  rfl

/-- Single-adjacent-pair Schrödinger difference equation with anisotropy parameter $\Delta$ and
same-species indicator `sameColor`. -/
def AdjacentDiffEq {n : ℕ} {Coord Color : Type*} [AddGroup Coord] [One Coord]
    (L : ℕ) (Δ E : ℂ) (sameColor : Bool) (a b : Fin n)
    (ψ : Equiv.Perm (Fin n) → (Fin n → Coord × Color) → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → Coord × Color) : Prop :=
  -(∑ i : Fin n, (ψ Q (subUnitCoord i x) + ψ Q (addUnitCoord i x))) +
    ψ Q (addUnitCoord a x) + ψ Q (subUnitCoord b x) -
    ((L : ℂ) - 2 * (n : ℂ) + 1) * ψ Q x -
    ψ (Equiv.swap a b * Q) (x ∘ Equiv.swap a b) +
    2 * Δ * (if sameColor then 1 else 0) * ψ Q x = E * ψ Q x

/-- Unfolded characterization of `AdjacentDiffEq`. -/
theorem AdjacentDiffEq_def {n : ℕ} {Coord Color : Type*} [AddGroup Coord] [One Coord]
    (L : ℕ) (Δ E : ℂ) (sameColor : Bool) (a b : Fin n)
    (ψ : Equiv.Perm (Fin n) → (Fin n → Coord × Color) → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → Coord × Color) :
    AdjacentDiffEq L Δ E sameColor a b ψ Q x ↔
      -(∑ i : Fin n, (ψ Q (subUnitCoord i x) + ψ Q (addUnitCoord i x))) +
        ψ Q (addUnitCoord a x) + ψ Q (subUnitCoord b x) -
        ((L : ℂ) - 2 * (n : ℂ) + 1) * ψ Q x -
        ψ (Equiv.swap a b * Q) (x ∘ Equiv.swap a b) +
        2 * Δ * (if sameColor then 1 else 0) * ψ Q x = E * ψ Q x := by
  rfl

/-- Two-particle contact boundary condition obtained by subtracting the non-adjacent difference
equation from the adjacent difference equation. -/
def TwoBodyBoundaryCond {n : ℕ} {Coord Color : Type*} [AddGroup Coord] [One Coord]
    (Δ : ℂ) (sameColor : Bool) (a b : Fin n)
    (ψ : Equiv.Perm (Fin n) → (Fin n → Coord × Color) → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → Coord × Color) : Prop :=
  ψ Q (addUnitCoord a x) + ψ Q (subUnitCoord b x) - ψ Q x -
    ψ (Equiv.swap a b * Q) (x ∘ Equiv.swap a b) +
    2 * Δ * (if sameColor then 1 else 0) * ψ Q x = 0

/-- Unfolded characterization of `TwoBodyBoundaryCond`. -/
theorem TwoBodyBoundaryCond_def {n : ℕ} {Coord Color : Type*} [AddGroup Coord] [One Coord]
    (Δ : ℂ) (sameColor : Bool) (a b : Fin n)
    (ψ : Equiv.Perm (Fin n) → (Fin n → Coord × Color) → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → Coord × Color) :
    TwoBodyBoundaryCond Δ sameColor a b ψ Q x ↔
      ψ Q (addUnitCoord a x) + ψ Q (subUnitCoord b x) - ψ Q x -
        ψ (Equiv.swap a b * Q) (x ∘ Equiv.swap a b) +
        2 * Δ * (if sameColor then 1 else 0) * ψ Q x = 0 := by
  rfl

/-- Given `NonAdjacentDiffEq`, `AdjacentDiffEq` is equivalent to `TwoBodyBoundaryCond`. -/
theorem adjacentDiffEq_iff_twoBodyBoundaryCond {n : ℕ} {Coord Color : Type*}
    [AddGroup Coord] [One Coord] {L : ℕ} {Δ E : ℂ} {sameColor : Bool} {a b : Fin n}
    {ψ : Equiv.Perm (Fin n) → (Fin n → Coord × Color) → ℂ}
    {Q : Equiv.Perm (Fin n)} {x : Fin n → Coord × Color}
    (hnonadj : NonAdjacentDiffEq L E ψ Q x) :
    AdjacentDiffEq L Δ E sameColor a b ψ Q x ↔
      TwoBodyBoundaryCond Δ sameColor a b ψ Q x := by
  unfold NonAdjacentDiffEq at hnonadj
  unfold AdjacentDiffEq TwoBodyBoundaryCond
  constructor <;> intro h
  · linear_combination h - hnonadj
  · linear_combination h + hnonadj

/-! ### 2. Left regular representation, Yang $Y$/$S$ operators, and matching -/

/-- Left regular representation $\pi : \mathfrak{S}_n \to \mathrm{End}_{\mathbb{C}}(\mathbb{C}
[\mathfrak{S}_n])$ acting on column vectors $\xi : \mathfrak{S}_n \to \mathbb{C}$ by
$(\pi(\tau)\xi)_Q = \xi_{\tau^{-1} Q}$. -/
def leftRegRep (n : ℕ) :
    Equiv.Perm (Fin n) →* ((Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) where
  toFun τ :=
    { toFun := fun ξ Q ↦ ξ (τ⁻¹ * Q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext ξ Q; simp
  map_mul' σ τ := by ext ξ Q; simp [mul_assoc]

@[simp]
theorem leftRegRep_apply {n : ℕ} (τ : Equiv.Perm (Fin n))
    (ξ : Equiv.Perm (Fin n) → ℂ) (Q : Equiv.Perm (Fin n)) :
    leftRegRep n τ ξ Q = ξ (τ⁻¹ * Q) := by rfl

/-- Every transposition acts as an involution in `leftRegRep n`. -/
theorem leftRegRep_swap_mul_self (n : ℕ) (a b : Fin n) :
    leftRegRep n (Equiv.swap a b) * leftRegRep n (Equiv.swap a b) = 1 := by
  rw [← map_mul, Equiv.swap_mul_self, map_one]

/-- Closed-form reflection coefficient $R_{12}^{ab}(\Delta)$ derived from two-particle matching. -/
noncomputable def yangReflCoeff (Δ : ℂ) (sameColor : Bool) (μ₁ μ₂ : ℂ) : ℂ :=
  -(((μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then 1 else 0) * μ₂) *
      (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then 1 else 0) - 1) * μ₁) +
      (μ₁ * μ₂ + 1) * (μ₁ - μ₂)) /
    ((μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then 1 else 0) * μ₁) *
      (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then 1 else 0) - 1) * μ₁)))

/-- Unfolded formula for `yangReflCoeff`. -/
theorem yangReflCoeff_def (Δ : ℂ) (sameColor : Bool) (μ₁ μ₂ : ℂ) :
    yangReflCoeff Δ sameColor μ₁ μ₂ =
      -(((μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then 1 else 0) * μ₂) *
          (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then 1 else 0) - 1) * μ₁) +
          (μ₁ * μ₂ + 1) * (μ₁ - μ₂)) /
        ((μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then 1 else 0) * μ₁) *
          (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then 1 else 0) - 1) * μ₁))) := by
  rfl

/-- Closed-form transmission coefficient $T_{12}^{ab}(\Delta)$ derived from two-particle
matching. -/
noncomputable def yangTransCoeff (Δ : ℂ) (sameColor : Bool) (μ₁ μ₂ : ℂ) : ℂ :=
  -((μ₁ * μ₂ + 1) * (μ₁ - μ₂)) /
    ((μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then 1 else 0) * μ₁) *
      (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then 1 else 0) - 1) * μ₁))

/-- Unfolded formula for `yangTransCoeff`. -/
theorem yangTransCoeff_def (Δ : ℂ) (sameColor : Bool) (μ₁ μ₂ : ℂ) :
    yangTransCoeff Δ sameColor μ₁ μ₂ =
      -((μ₁ * μ₂ + 1) * (μ₁ - μ₂)) /
        ((μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then 1 else 0) * μ₁) *
          (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then 1 else 0) - 1) * μ₁)) := by
  rfl

/-- Yang's reflection-representation scattering operator $Y_{12}^{ab}(\Delta) =
R_{12}^{ab}(\Delta)\mathbf{1} + T_{12}^{ab}(\Delta)\pi(\tau_{ab})$. -/
noncomputable def yangYOp (n : ℕ) (Δ : ℂ) (sameColor : Bool) (a b : Fin n) (μ₁ μ₂ : ℂ) :
    (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
  yangReflCoeff Δ sameColor μ₁ μ₂ • 1 +
    yangTransCoeff Δ sameColor μ₁ μ₂ • leftRegRep n (Equiv.swap a b)

/-- Unfolded formula for `yangYOp`. -/
theorem yangYOp_def (n : ℕ) (Δ : ℂ) (sameColor : Bool) (a b : Fin n) (μ₁ μ₂ : ℂ) :
    yangYOp n Δ sameColor a b μ₁ μ₂ =
      yangReflCoeff Δ sameColor μ₁ μ₂ • 1 +
        yangTransCoeff Δ sameColor μ₁ μ₂ • leftRegRep n (Equiv.swap a b) := by
  rfl

/-- Transmission-representation scattering operator $S_{12}^{ab}(\Delta) = \pi(\tau_{ab})
Y_{12}^{ab}(\Delta)$. -/
noncomputable def yangSOp (n : ℕ) (Δ : ℂ) (sameColor : Bool) (a b : Fin n) (μ₁ μ₂ : ℂ) :
    (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
  leftRegRep n (Equiv.swap a b) * yangYOp n Δ sameColor a b μ₁ μ₂

/-- Unfolded formula for `yangSOp`. -/
theorem yangSOp_def (n : ℕ) (Δ : ℂ) (sameColor : Bool) (a b : Fin n) (μ₁ μ₂ : ℂ) :
    yangSOp n Δ sameColor a b μ₁ μ₂ =
      leftRegRep n (Equiv.swap a b) * yangYOp n Δ sameColor a b μ₁ μ₂ := by
  rfl

/-- Decomposition $S_{12}^{ab}(\Delta) = T_{12}^{ab}(\Delta)\mathbf{1} + R_{12}^{ab}(\Delta)
\pi(\tau_{ab})$ exchanging diagonal and off-diagonal roles of transmission and reflection. -/
theorem yangSOp_eq (n : ℕ) (Δ : ℂ) (sameColor : Bool) (a b : Fin n) (μ₁ μ₂ : ℂ) :
    yangSOp n Δ sameColor a b μ₁ μ₂ =
      yangTransCoeff Δ sameColor μ₁ μ₂ • 1 +
        yangReflCoeff Δ sameColor μ₁ μ₂ • leftRegRep n (Equiv.swap a b) := by
  unfold yangSOp yangYOp
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, leftRegRep_swap_mul_self, add_comm]

/-- Algebraic matching theorem: when the two-body denominator is nonzero, $\xi' = Y_{12}^{ab}
(\Delta)\xi$ is the unique solution of the left-regular-representation boundary system. -/
theorem yangMatchingEq_iff {n : ℕ} {Δ : ℂ} {sameColor : Bool} {a b : Fin n} {μ₁ μ₂ : ℂ}
    (hden :
      (μ₁ * μ₂ + 1 + 2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ₁) *
        (μ₁ * μ₂ + 1 + 2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₁) ≠ 0)
    (ξ ξ' : Equiv.Perm (Fin n) → ℂ) :
    (((μ₁ * μ₂ + 1 + (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₂) • (1 :
          (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
        μ₂ • leftRegRep n (Equiv.swap a b)) ξ +
      ((μ₁ * μ₂ + 1 + (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₁) • (1 :
          (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
        μ₁ • leftRegRep n (Equiv.swap a b)) ξ' = 0) ↔
      ξ' = yangYOp n Δ sameColor a b μ₁ μ₂ ξ := by
  let δ : ℂ := if sameColor then 1 else 0
  let τ := leftRegRep n (Equiv.swap a b)
  let c₁ := μ₁ * μ₂ + 1 + (2 * Δ * δ - 1) * μ₁
  let c₂ := μ₁ * μ₂ + 1 + (2 * Δ * δ - 1) * μ₂
  let M₁ := c₁ • (1 : (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] _) - μ₁ • τ
  let M₂ := c₂ • (1 : (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] _) - μ₂ • τ
  have hM1_inv : (c₁ • (1 : (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] _) + μ₁ • τ) * M₁ =
      ((μ₁ * μ₂ + 1 + 2 * Δ * δ * μ₁) * (μ₁ * μ₂ + 1 + 2 * (Δ * δ - 1) * μ₁)) • 1 := by
    have hsq : c₁ * c₁ - μ₁ * μ₁ =
        (μ₁ * μ₂ + 1 + 2 * Δ * δ * μ₁) * (μ₁ * μ₂ + 1 + 2 * (Δ * δ - 1) * μ₁) := by
      dsimp [c₁]; ring
    rw [← hsq, sub_smul]
    simp only [M₁, τ, add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one,
      leftRegRep_swap_mul_self]
    rw [mul_comm μ₁ c₁]
    abel
  have hMY : M₁ * yangYOp n Δ sameColor a b μ₁ μ₂ = -M₂ := by
    let D := (μ₁ * μ₂ + 1 + 2 * Δ * δ * μ₁) * (μ₁ * μ₂ + 1 + 2 * (Δ * δ - 1) * μ₁)
    have hD : D ≠ 0 := hden
    have hr : c₁ * yangReflCoeff Δ sameColor μ₁ μ₂ - μ₁ * yangTransCoeff Δ sameColor μ₁ μ₂ =
        -c₂ := by
      apply mul_right_cancel₀ hD
      rw [yangReflCoeff_def, yangTransCoeff_def]
      change (c₁ * -(((μ₁ * μ₂ + 1 + 2 * Δ * δ * μ₂) *
        (μ₁ * μ₂ + 1 + 2 * (Δ * δ - 1) * μ₁) + (μ₁ * μ₂ + 1) * (μ₁ - μ₂)) / D) -
        μ₁ * (-((μ₁ * μ₂ + 1) * (μ₁ - μ₂)) / D)) * D = -c₂ * D
      simp only [sub_mul, neg_mul, mul_neg, neg_div, mul_assoc, div_mul_cancel₀ _ hD]
      dsimp [c₁, c₂, D]; ring
    have ht : c₁ * yangTransCoeff Δ sameColor μ₁ μ₂ - μ₁ * yangReflCoeff Δ sameColor μ₁ μ₂ =
        μ₂ := by
      apply mul_right_cancel₀ hD
      rw [yangReflCoeff_def, yangTransCoeff_def]
      change (c₁ * (-((μ₁ * μ₂ + 1) * (μ₁ - μ₂)) / D) -
        μ₁ * -(((μ₁ * μ₂ + 1 + 2 * Δ * δ * μ₂) *
        (μ₁ * μ₂ + 1 + 2 * (Δ * δ - 1) * μ₁) + (μ₁ * μ₂ + 1) * (μ₁ - μ₂)) / D)) * D = μ₂ * D
      simp only [sub_mul, neg_mul, mul_neg, neg_div, mul_assoc, div_mul_cancel₀ _ hD]
      dsimp [c₁, D]; ring
    unfold yangYOp
    have hexp : M₁ * (yangReflCoeff Δ sameColor μ₁ μ₂ • 1 +
        yangTransCoeff Δ sameColor μ₁ μ₂ • τ) =
        (c₁ * yangReflCoeff Δ sameColor μ₁ μ₂ - μ₁ * yangTransCoeff Δ sameColor μ₁ μ₂) • 1 +
        (c₁ * yangTransCoeff Δ sameColor μ₁ μ₂ - μ₁ * yangReflCoeff Δ sameColor μ₁ μ₂) • τ := by
      simp only [M₁, τ, mul_add, sub_mul, smul_mul_smul_comm, one_mul, mul_one,
        leftRegRep_swap_mul_self, sub_smul]
      abel
    rw [hexp, hr, ht]; simp only [M₂, neg_sub, neg_smul]; abel
  change M₂ ξ + M₁ ξ' = 0 ↔ ξ' = yangYOp n Δ sameColor a b μ₁ μ₂ ξ
  constructor
  · intro h
    have h1 : M₁ ξ' = (M₁ * yangYOp n Δ sameColor a b μ₁ μ₂) ξ := by
      rw [hMY, LinearMap.neg_apply]; exact eq_neg_of_add_eq_zero_right h
    have h2 := congrArg
      (c₁ • (1 : (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) + μ₁ • τ) h1
    change ((c₁ • 1 + μ₁ • τ) * M₁) ξ' =
      ((c₁ • 1 + μ₁ • τ) * M₁) (yangYOp n Δ sameColor a b μ₁ μ₂ ξ) at h2
    rw [hM1_inv, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
      one_apply_eq_self] at h2
    exact smul_right_injective _ hden h2
  · rintro rfl
    have h1 : M₁ (yangYOp n Δ sameColor a b μ₁ μ₂ ξ) = -M₂ ξ := by
      change (M₁ * yangYOp n Δ sameColor a b μ₁ μ₂) ξ = -M₂ ξ; rw [hMY]; rfl
    rw [h1, add_neg_cancel]

/-- Coordinate Bethe ansatz trial wave function $\psi_Q(\mathbf{x}) = \sum_{P \in \mathfrak{S}_n}
A_{Q,P} \prod_{k \in \mathrm{Fin}\, n} \mu_{P(k)}^{q_{Q(k)}}$ on integer-coordinate
configurations $x : \mathrm{Fin}\, n \to \mathbb{Z} \times \mathrm{Fin}\, m$ with
$q_i = (x\, i)_1 \in \mathbb{Z}$. -/
noncomputable def betheSectorWave {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → ℤ × Fin m) : ℂ :=
  ∑ P : Equiv.Perm (Fin n), A Q P * ∏ k : Fin n, (μ (P k)) ^ ((x (Q k)).1)

/-- Unfolded sum formula for `betheSectorWave`. -/
theorem betheSectorWave_def {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → ℤ × Fin m) :
    betheSectorWave A μ Q x =
      ∑ P : Equiv.Perm (Fin n), A Q P * ∏ k : Fin n, (μ (P k)) ^ ((x (Q k)).1) := by
  rfl

/-- If every column $Q \mapsto A_{Q,P}$ transforms by the sign character under `leftRegRep n τ`,
then `betheSectorWave A μ` satisfies the coordinate-sector exchange law
$\psi_{\tau^{-1} Q}(\mathbf{x}\tau) = \mathrm{sgn}(\tau)\psi_Q(\mathbf{x})$. -/
theorem betheSectorWave_comp_perm {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    {τ : Equiv.Perm (Fin n)}
    (hA : ∀ P : Equiv.Perm (Fin n),
      leftRegRep n τ (fun Q' ↦ A Q' P) = (Equiv.Perm.sign τ : ℂ) • (fun Q' ↦ A Q' P))
    (Q : Equiv.Perm (Fin n)) (x : Fin n → ℤ × Fin m) :
    betheSectorWave A μ (τ⁻¹ * Q) (x ∘ τ) =
      (Equiv.Perm.sign τ : ℂ) * betheSectorWave A μ Q x := by
  rw [betheSectorWave_def, betheSectorWave_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hAP : A (τ⁻¹ * Q) P = (Equiv.Perm.sign τ : ℂ) * A Q P := by
    have h0 := congrFun (hA P) Q
    rw [leftRegRep_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact h0
  have hprod : (∏ k : Fin n, (μ (P k)) ^ (((x ∘ τ) ((τ⁻¹ * Q) k)).1)) =
      ∏ k : Fin n, (μ (P k)) ^ ((x (Q k)).1) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Function.comp_apply, ← Equiv.Perm.mul_apply τ (τ⁻¹ * Q) k, ← mul_assoc,
      mul_inv_cancel, one_mul]
  rw [hAP, hprod, mul_assoc]

/-- If all columns $Q \mapsto A_{Q,P}$ transform by `Equiv.Perm.sign` under `leftRegRep n`, then
restricting `betheSectorWave A μ` to finite-lattice configurations
$x : \mathrm{Fin}\, n \to \mathrm{Fin}\, L \times \mathrm{Fin}\, m$ (via `(x k).1 : ℤ`)
satisfies `IsSectorAntisymmetric`. -/
theorem isSectorAntisymmetric_betheSectorWave {L m n : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hA : ∀ (τ P : Equiv.Perm (Fin n)),
      leftRegRep n τ (fun Q ↦ A Q P) = (Equiv.Perm.sign τ : ℂ) • (fun Q ↦ A Q P)) :
    IsSectorAntisymmetric (L := L) (m := m)
      fun Q x ↦ betheSectorWave A μ Q (fun k ↦ (((x k).1 : ℤ), (x k).2)) := by
  rw [IsSectorAntisymmetric_def]
  exact fun Q τ x ↦ betheSectorWave_comp_perm A μ (hA τ) Q (fun k ↦ (((x k).1 : ℤ), (x k).2))

private lemma perm_mul_swap_eq_swap_mul {n : ℕ} (Q : Equiv.Perm (Fin n)) (a b : Fin n) :
    Equiv.swap (Q a) (Q b) * Q = Q * Equiv.swap a b := by
  ext k
  rcases eq_or_ne k a with rfl | hka
  · simp
  · rcases eq_or_ne k b with rfl | hkb
    · simp
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hka hkb,
        Equiv.swap_apply_of_ne_of_ne (Q.injective.ne hka) (Q.injective.ne hkb)]

/-- For any sector $Q \in \mathfrak{S}_n$, if $\mu_k \ne 0$ for all $k$, $a \ne b$, and the
coefficients satisfy the right-sector matching relation across $Q$ and $Q \tau_{ab}$ paired
under $P \leftrightarrow P \tau_{ab}$, then `betheSectorWave A μ` satisfies
`TwoBodyBoundaryCond` at slots $(Q a, Q b)$ whenever $q_{Q b} = q_{Q a} + 1$. -/
theorem betheSectorWave_adj_boundary_of_rightMatching {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hμ : ∀ k, μ k ≠ 0) {Δ : ℂ} {sameColor : Bool} {a b : Fin n} (hab : a ≠ b)
    (Q : Equiv.Perm (Fin n))
    (hmatch : ∀ P : Equiv.Perm (Fin n),
      ((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P b)) * A Q P -
          μ (P b) * A (Q * Equiv.swap a b) P) +
        ((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) *
            A Q (P * Equiv.swap a b) -
          μ (P a) * A (Q * Equiv.swap a b) (P * Equiv.swap a b)) = 0)
    (x : Fin n → ℤ × Fin m) (hadj : (x (Q b)).1 = (x (Q a)).1 + 1) :
    TwoBodyBoundaryCond Δ sameColor (Q a) (Q b) (betheSectorWave A μ) Q x := by
  rw [TwoBodyBoundaryCond_def]
  let δ : ℂ := if sameColor then 1 else 0
  let s : ℤ := (x (Q a)).1
  have hconj : Equiv.swap (Q a) (Q b) * Q = Q * Equiv.swap a b :=
    perm_mul_swap_eq_swap_mul Q a b
  have hswap_coord : ∀ k : Fin n,
      ((x ∘ Equiv.swap (Q a) (Q b)) ((Equiv.swap (Q a) (Q b) * Q) k)).1 = (x (Q k)).1 := by
    intro k
    rw [Function.comp_apply, ← Equiv.Perm.mul_apply (Equiv.swap (Q a) (Q b)), ← mul_assoc,
      Equiv.swap_mul_self, one_mul]
  let rest (P : Equiv.Perm (Fin n)) : ℂ :=
    (μ (P a) * μ (P b)) ^ s * ∏ k ∈ (Finset.univ.erase a).erase b, (μ (P k)) ^ ((x (Q k)).1)
  have hrest_swap : ∀ P, rest (P * Equiv.swap a b) = rest P := by
    intro P
    simp only [rest, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [mul_comm (μ (P b)) (μ (P a))]; congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Equiv.swap_apply_of_ne_of_ne
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)]
  have hprod_split : ∀ (P : Equiv.Perm (Fin n)) (y : Fin n → ℤ × Fin m),
      (∀ k, k ≠ a → k ≠ b → (y (Q k)).1 = (x (Q k)).1) →
      ∏ k : Fin n, (μ (P k)) ^ ((y (Q k)).1) =
        (μ (P a)) ^ ((y (Q a)).1) * (μ (P b)) ^ ((y (Q b)).1) *
          ∏ k ∈ (Finset.univ.erase a).erase b, (μ (P k)) ^ ((x (Q k)).1) := by
    intro P y hy
    have hmem_b : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hmem_b,
      mul_assoc]
    congr 2; refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [hy k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)]
  let coeff (P : Equiv.Perm (Fin n)) : ℂ :=
    ((μ (P a) * μ (P b) + 1 + (2 * Δ * δ - 1) * μ (P b)) * A Q P -
      μ (P b) * A (Q * Equiv.swap a b) P) * rest P
  have hsum_eq : betheSectorWave A μ Q (addUnitCoord (Q a) x) +
      betheSectorWave A μ Q (subUnitCoord (Q b) x) - betheSectorWave A μ Q x -
      betheSectorWave A μ (Equiv.swap (Q a) (Q b) * Q) (x ∘ Equiv.swap (Q a) (Q b)) +
      2 * Δ * δ * betheSectorWave A μ Q x = ∑ P : Equiv.Perm (Fin n), coeff P := by
    unfold betheSectorWave
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hne_Qab : Q a ≠ Q b := Q.injective.ne hab
    have hp_add := hprod_split P (addUnitCoord (Q a) x) fun k hka _ ↦ by
      unfold addUnitCoord; rw [Function.update_of_ne (Q.injective.ne hka)]
    have hp_sub := hprod_split P (subUnitCoord (Q b) x) fun k _ hkb ↦ by
      unfold subUnitCoord; rw [Function.update_of_ne (Q.injective.ne hkb)]
    have hp_sw : ∏ k : Fin n,
        (μ (P k)) ^ (((x ∘ Equiv.swap (Q a) (Q b)) ((Equiv.swap (Q a) (Q b) * Q) k)).1) =
        ∏ k : Fin n, (μ (P k)) ^ ((x (Q k)).1) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [hswap_coord k]
    rw [hp_add, hp_sub, hp_sw, hprod_split P x fun _ _ _ ↦ rfl, hconj]
    have ha1 : (addUnitCoord (Q a) x (Q a)).1 = s + 1 := by unfold addUnitCoord; simp [s]
    have ha2 : (addUnitCoord (Q a) x (Q b)).1 = s + 1 := by
      unfold addUnitCoord; rw [Function.update_of_ne hne_Qab.symm, hadj]
    have hb1 : (subUnitCoord (Q b) x (Q a)).1 = s := by
      unfold subUnitCoord; rw [Function.update_of_ne hne_Qab]
    have hb2 : (subUnitCoord (Q b) x (Q b)).1 = s := by
      unfold subUnitCoord; simp only [Function.update_self]; rw [hadj]; dsimp [s]; ring
    rw [ha1, ha2, hb1, hb2, hadj]
    dsimp only [coeff, rest]
    rw [mul_zpow, zpow_add_one₀ (hμ (P a)), zpow_add_one₀ (hμ (P b))]
    ring
  rw [hsum_eq]
  have hpair : ∀ P : Equiv.Perm (Fin n), coeff P + coeff (P * Equiv.swap a b) = 0 := by
    intro P
    have hm := hmatch P
    dsimp only [coeff]
    rw [hrest_swap P, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm (μ (P b)) (μ (P a))]
    linear_combination rest P * hm
  have hbij : (∑ P : Equiv.Perm (Fin n), coeff P) =
      ∑ P : Equiv.Perm (Fin n), coeff (P * Equiv.swap a b) :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b)) _ _ fun P ↦ by simp
  have hdouble : (2 : ℂ) * ∑ P : Equiv.Perm (Fin n), coeff P = 0 := by
    rw [two_mul]; nth_rw 2 [hbij]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun P _ ↦ hpair P
  exact (mul_eq_zero.mp hdouble).resolve_left two_ne_zero

/-- Whenever $\mu_k \ne 0$ for all $k$, $a \ne b$, the columns $\xi_P(Q') = A_{Q',P}$ satisfy the
`leftRegRep`-based matching relation across $P \leftrightarrow P \tau_{ab}$, and
$Q \in \mathfrak{S}_n$ fixes $a$ and $b$, `betheSectorWave A μ` satisfies
`TwoBodyBoundaryCond` at slots $(a, b)$ whenever $q_b = q_a + 1$. -/
theorem betheSectorWave_boundary_of_matching {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hμ : ∀ k, μ k ≠ 0) {Δ : ℂ} {sameColor : Bool} {a b : Fin n} (hab : a ≠ b)
    (hmatch : ∀ P : Equiv.Perm (Fin n),
      (((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P b)) • (1 :
            (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
          μ (P b) • leftRegRep n (Equiv.swap a b)) (fun Q' ↦ A Q' P) +
        ((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) • (1 :
            (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
          μ (P a) • leftRegRep n (Equiv.swap a b))
            (fun Q' ↦ A Q' (P * Equiv.swap a b))) = 0)
    (Q : Equiv.Perm (Fin n)) (hQa : Q a = a) (hQb : Q b = b)
    (x : Fin n → ℤ × Fin m) (hadj : (x b).1 = (x a).1 + 1) :
    TwoBodyBoundaryCond Δ sameColor a b (betheSectorWave A μ) Q x := by
  have hQswap : Equiv.swap a b * Q = Q * Equiv.swap a b := by
    have h := perm_mul_swap_eq_swap_mul Q a b
    rw [hQa, hQb] at h
    exact h
  have hright : ∀ P : Equiv.Perm (Fin n),
      ((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P b)) * A Q P -
          μ (P b) * A (Q * Equiv.swap a b) P) +
        ((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) *
            A Q (P * Equiv.swap a b) -
          μ (P a) * A (Q * Equiv.swap a b) (P * Equiv.swap a b)) = 0 := fun P ↦ by
    simpa [hQswap] using congrFun (hmatch P) Q
  have hadj' : (x (Q b)).1 = (x (Q a)).1 + 1 := by
    rw [hQa, hQb]
    exact hadj
  have hbc := betheSectorWave_adj_boundary_of_rightMatching A μ hμ hab Q hright x hadj'
  rw [hQa, hQb] at hbc
  exact hbc

/-- Specialization of `betheSectorWave_boundary_of_matching` to the fundamental sector
$Q = 1$. -/
theorem betheSectorWave_boundary_of_matching_one {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hμ : ∀ k, μ k ≠ 0) {Δ : ℂ} {sameColor : Bool} {a b : Fin n} (hab : a ≠ b)
    (hmatch : ∀ P : Equiv.Perm (Fin n),
      (((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P b)) • (1 :
            (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
          μ (P b) • leftRegRep n (Equiv.swap a b)) (fun Q' ↦ A Q' P) +
        ((μ (P a) * μ (P b) + 1 +
          (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) • (1 :
            (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
          μ (P a) • leftRegRep n (Equiv.swap a b))
            (fun Q' ↦ A Q' (P * Equiv.swap a b))) = 0)
    (x : Fin n → ℤ × Fin m) (hadj : (x b).1 = (x a).1 + 1) :
    TwoBodyBoundaryCond Δ sameColor a b (betheSectorWave A μ) 1 x :=
  betheSectorWave_boundary_of_matching A μ hμ hab hmatch 1 rfl rfl x hadj

/-- For any sector $Q \in \mathfrak{S}_n$, if $\mu_k \ne 0$ for all $k$, $a \ne b$, the
two-body scattering denominators are nonzero for every $P \in \mathfrak{S}_n$, and the columns
$\xi_P(Q') = A_{Q',P}$ satisfy Yang's reflection relation
$\xi_{P \tau_{ab}} = Y_{12}^{Q(a),Q(b)}(\Delta) \xi_P$, then `betheSectorWave A μ` satisfies
`TwoBodyBoundaryCond` at slots $(Q a, Q b)$ whenever $q_{Q b} = q_{Q a} + 1$. -/
theorem betheSectorWave_adj_boundary_of_yangYOp {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hμ : ∀ k, μ k ≠ 0) {Δ : ℂ} {sameColor : Bool} {a b : Fin n} (hab : a ≠ b)
    (hden : ∀ P : Equiv.Perm (Fin n),
      (μ (P a) * μ (P b) + 1 +
          2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ (P a)) *
        (μ (P a) * μ (P b) + 1 +
          2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) ≠ 0)
    (Q : Equiv.Perm (Fin n))
    (hY : ∀ P : Equiv.Perm (Fin n),
      (fun Q' ↦ A Q' (P * Equiv.swap a b)) =
        yangYOp n Δ sameColor (Q a) (Q b) (μ (P a)) (μ (P b)) (fun Q' ↦ A Q' P))
    (x : Fin n → ℤ × Fin m) (hadj : (x (Q b)).1 = (x (Q a)).1 + 1) :
    TwoBodyBoundaryCond Δ sameColor (Q a) (Q b) (betheSectorWave A μ) Q x := by
  refine betheSectorWave_adj_boundary_of_rightMatching A μ hμ hab Q (fun P ↦ ?_) x hadj
  have hm := (yangMatchingEq_iff (a := Q a) (b := Q b) (hden P)
    (fun Q' ↦ A Q' P) (fun Q' ↦ A Q' (P * Equiv.swap a b))).mpr (hY P)
  simpa [perm_mul_swap_eq_swap_mul Q a b] using congrFun hm Q

/-- For any sector $Q \in \mathfrak{S}_n$, if $\mu_k \ne 0$ for all $k$, $a \ne b$, the
two-body scattering denominators are nonzero for every $P \in \mathfrak{S}_n$, and the
coefficients satisfy the right-sector Yang scattering relation
$A_{Q', P\tau_{ab}} = R_{12}^{ab}(\Delta) A_{Q',P} + T_{12}^{ab}(\Delta)
A_{Q'\tau_{ab}, P}$ across all $Q', P \in \mathfrak{S}_n$, then `betheSectorWave A μ`
satisfies `TwoBodyBoundaryCond` at slots $(Q a, Q b)$ whenever $q_{Q b} = q_{Q a} + 1$. -/
theorem betheSectorWave_adj_boundary_of_rightYang {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hμ : ∀ k, μ k ≠ 0) {Δ : ℂ} {sameColor : Bool} {a b : Fin n} (hab : a ≠ b)
    (hden : ∀ P : Equiv.Perm (Fin n),
      (μ (P a) * μ (P b) + 1 +
          2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ (P a)) *
        (μ (P a) * μ (P b) + 1 +
          2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) ≠ 0)
    (hY : ∀ (Q' P : Equiv.Perm (Fin n)),
      A Q' (P * Equiv.swap a b) =
        yangReflCoeff Δ sameColor (μ (P a)) (μ (P b)) * A Q' P +
          yangTransCoeff Δ sameColor (μ (P a)) (μ (P b)) * A (Q' * Equiv.swap a b) P)
    (Q : Equiv.Perm (Fin n)) (x : Fin n → ℤ × Fin m) (hadj : (x (Q b)).1 = (x (Q a)).1 + 1) :
    TwoBodyBoundaryCond Δ sameColor (Q a) (Q b) (betheSectorWave A μ) Q x := by
  refine betheSectorWave_adj_boundary_of_rightMatching A μ hμ hab Q (fun P ↦ ?_) x hadj
  have hY' : (fun R ↦ A R⁻¹ (P * Equiv.swap a b)) =
      yangYOp n Δ sameColor a b (μ (P a)) (μ (P b)) (fun R ↦ A R⁻¹ P) := by
    funext R
    rw [yangYOp_def, LinearMap.add_apply]
    simpa using hY R⁻¹ P
  have hm := (yangMatchingEq_iff (a := a) (b := b) (hden P)
    (fun R ↦ A R⁻¹ P) (fun R ↦ A R⁻¹ (P * Equiv.swap a b))).mpr hY'
  simpa using congrFun hm Q⁻¹

/-- Whenever $\mu_k \ne 0$ for all $k$, $a \ne b$, the two-body scattering denominators are
nonzero for every $P \in \mathfrak{S}_n$, the columns $\xi_P(Q') = A_{Q',P}$ satisfy Yang's
reflection relation $\xi_{P \tau_{ab}} = Y_{12}^{ab}(\Delta) \xi_P$, and
$Q \in \mathfrak{S}_n$ fixes $a$ and $b$, `betheSectorWave A μ` satisfies
`TwoBodyBoundaryCond` at slots $(a, b)$ whenever $q_b = q_a + 1$. -/
theorem betheSectorWave_boundary_of_yangYOp {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hμ : ∀ k, μ k ≠ 0) {Δ : ℂ} {sameColor : Bool} {a b : Fin n} (hab : a ≠ b)
    (hden : ∀ P : Equiv.Perm (Fin n),
      (μ (P a) * μ (P b) + 1 +
          2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ (P a)) *
        (μ (P a) * μ (P b) + 1 +
          2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) ≠ 0)
    (hY : ∀ P : Equiv.Perm (Fin n),
      (fun Q' ↦ A Q' (P * Equiv.swap a b)) =
        yangYOp n Δ sameColor a b (μ (P a)) (μ (P b)) (fun Q' ↦ A Q' P))
    (Q : Equiv.Perm (Fin n)) (hQa : Q a = a) (hQb : Q b = b)
    (x : Fin n → ℤ × Fin m) (hadj : (x b).1 = (x a).1 + 1) :
    TwoBodyBoundaryCond Δ sameColor a b (betheSectorWave A μ) Q x :=
  betheSectorWave_boundary_of_matching A μ hμ hab
    (fun P ↦ (yangMatchingEq_iff (a := a) (b := b) (hden P)
      (fun Q' ↦ A Q' P) (fun Q' ↦ A Q' (P * Equiv.swap a b))).mpr (hY P))
    Q hQa hQb x hadj

/-- Specialization of `betheSectorWave_boundary_of_yangYOp` to the fundamental sector
$Q = 1$. -/
theorem betheSectorWave_boundary_of_yangYOp_one {n m : ℕ}
    (A : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℂ) (μ : Fin n → ℂ)
    (hμ : ∀ k, μ k ≠ 0) {Δ : ℂ} {sameColor : Bool} {a b : Fin n} (hab : a ≠ b)
    (hden : ∀ P : Equiv.Perm (Fin n),
      (μ (P a) * μ (P b) + 1 +
          2 * Δ * (if sameColor then (1 : ℂ) else 0) * μ (P a)) *
        (μ (P a) * μ (P b) + 1 +
          2 * (Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ (P a)) ≠ 0)
    (hY : ∀ P : Equiv.Perm (Fin n),
      (fun Q' ↦ A Q' (P * Equiv.swap a b)) =
        yangYOp n Δ sameColor a b (μ (P a)) (μ (P b)) (fun Q' ↦ A Q' P))
    (x : Fin n → ℤ × Fin m) (hadj : (x b).1 = (x a).1 + 1) :
    TwoBodyBoundaryCond Δ sameColor a b (betheSectorWave A μ) 1 x :=
  betheSectorWave_boundary_of_yangYOp A μ hμ hab hden hY 1 rfl rfl x hadj

end Papers.arxiv_2205_03425

end
