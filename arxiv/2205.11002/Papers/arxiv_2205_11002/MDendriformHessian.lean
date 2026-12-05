module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Dendrification of Hom-Malcev algebras", arXiv:2205.11002,
   https://arxiv.org/abs/2205.11002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2205_11002.MDendriformOOp

/-!
# Examples of Hom-M-Dendriform Algebras and Hessian Structures on Hom-Pre-Malcev Algebras

Formalization of the 4-dimensional and 5-dimensional Hom-M-dendriform algebra families, their
explicit Rota-Baxter realizations from Sagle's 4-dimensional Malcev algebra and a 5-dimensional
nilpotent Malcev algebra, Hessian structures on regular Hom-pre-Malcev algebras, and the
$\mathcal{O}$-operator / compatible Hom-M-dendriform characterization from Section 4.2 (Examples
4.1–4.2, Definition 4.4, and Proposition 4.5) of Harrathi, Mabrouk, Ncib, and Silvestrov,
*Dendrification of Hom-Malcev algebras* (`arXiv:2205.11002v1`), under standard Lean axioms.

## Main declarations

- `ex41Twist`, `ex41Rt`, `ex41Lt`, `ex41RegularHomMDendriform`, `sagle4Bracket`, `ex41RB`:
  4-dimensional multiplicative `RegularHomMDendriformAlgebra R (Fin 4 → R)` matching the printed
  multiplication tables of Example 4.1, together with Sagle's 4-dimensional non-Lie Malcev
  bracket and commuting weight-zero Rota-Baxter operator realization.
- `ex42Rt`, `ex42Lt`, `ex42RegularHomMDendriformOfTwist`, `ex42RegularHomMDendriformOfDiag`,
  `ex42Twist`, `ex42MalcevBracket`, `ex42HomMalcev`, `ex42RBOperator`,
  `ex42RegularHomMDendriform`: 5-dimensional multiplicative `RegularHomMDendriformAlgebra R
  (Fin 5 → R)` matching the printed multiplication tables of Example 4.2, proved for general
  twists preserving `span(e₁, e₂)` and realized via `HomMalcevRotaBaxter.selfToHomMDendriform`.
- `HomPreMalcevHessian`, `HomPreMalcevHessian.ofSeparatingLeft`, `HomPreMalcevHessian.dualEquiv`,
  `HomPreMalcevHessian.invDualEquiv`: Hessian structures `(A, B)` on regular Hom-pre-Malcev
  algebras (Definition 4.4).
- `HomPreMalcevHessian.isOOperator_invDualEquiv`,
  `HomPreMalcevHessian.toHomMDendriformAlgebra`,
  `HomPreMalcevHessian.toRegularHomMDendriformAlgebra`, `HomPreMalcevHessian.form_rt_twist`,
  `HomPreMalcevHessian.form_lt_twist`, `HomPreMalcevHessian.eq_rt_of_form_eq`,
  `HomPreMalcevHessian.eq_lt_of_form_eq`: Proposition 4.5 showing `B⁻¹ : A* ≃ₗ[R] A` is an
  invertible $\mathcal{O}$-operator for `P.coadjointRep hm`, inducing the unique compatible
  multiplicative Hom-M-dendriform algebra satisfying `(4.13)`.
- `ex41_rat_nontrivial`, `ex42_rat_nontrivial`, `hessianWitnessPreMalcev`, `hessianWitness`,
  `hessianWitness_dendriform_nontrivial`: concrete non-trivial witnesses over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 4.2, lines 995–1081):
  - Example 4.1 (lines 995–1020) — `ex41Twist`, `ex41Rt`, `ex41Lt`,
    `ex41RegularHomMDendriform`, `sagle4Bracket`, `ex41RB`,
    `ex41Rt_eq_twist_sagle4Bracket_rb`, `ex41Lt_eq_twist_sagle4Bracket_rb`
  - Example 4.2 (lines 1021–1048) — `ex42Rt`, `ex42Lt`, `ex42RegularHomMDendriformOfTwist`,
    `ex42HomMalcev`, `ex42RBOperator`, `ex42RegularHomMDendriform`
  - Definition 4.4 (`\label{eq:2-cocycle}`, lines 1050–1059) — `HomPreMalcevHessian`,
    `HomPreMalcevHessian.ofSeparatingLeft`
  - Proposition 4.5 (lines 1060–1081) — `HomPreMalcevHessian.isOOperator_invDualEquiv`,
    `HomPreMalcevHessian.toRegularHomMDendriformAlgebra`, `HomPreMalcevHessian.form_rt_twist`,
    `HomPreMalcevHessian.form_lt_twist`, `HomPreMalcevHessian.eq_rt_of_form_eq`,
    `HomPreMalcevHessian.eq_lt_of_form_eq`

## Formalization Notes

None for the statements in lines 995–1081; note that the proof of Proposition 4.5 relies on
multiplicativity of `P` so that `P.coadjointRep hm` is a representation (cf.
`nonMultRegularPreMalcev_fails_coadjoint_comm_twist`), and combines `B(α(u), α(v)) = B(u, v)`
directly with the `α⁻¹`-shifted coadjoint formulas `coadjointRep_r_apply_twist` and
`coadjointRep_ℓ_apply_twist` without assuming `α² = id`.
-/

public section

namespace Papers.arxiv_2205_11002

universe u v

/-! ### 1. Example 4.1: 4-Dimensional Hom-M-Dendriform Family and Sagle Realization -/

section Example41

variable {R : Type u} [CommRing R]

/-- Twisting linear equivalence `α : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R)` of Example 4.1, sending
`e₀ ↦ e₀ + a₄ e₃`, `e₁ ↦ -e₁ + a₃ e₂`, `e₂ ↦ -e₂`, `e₃ ↦ -e₃`. -/
def ex41Twist (a₃ a₄ : R) : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R) where
  toFun x := ![x 0, -x 1, a₃ * x 1 - x 2, a₄ * x 0 - x 3]
  invFun x := ![x 0, -x 1, -a₃ * x 1 - x 2, a₄ * x 0 - x 3]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem ex41Twist_apply_zero (a₃ a₄ : R) (x : Fin 4 → R) :
    ex41Twist a₃ a₄ x 0 = x 0 := by rfl

@[simp, grind =] theorem ex41Twist_apply_one (a₃ a₄ : R) (x : Fin 4 → R) :
    ex41Twist a₃ a₄ x 1 = -x 1 := by rfl

@[simp, grind =] theorem ex41Twist_apply_two (a₃ a₄ : R) (x : Fin 4 → R) :
    ex41Twist a₃ a₄ x 2 = a₃ * x 1 - x 2 := by rfl

@[simp, grind =] theorem ex41Twist_apply_three (a₃ a₄ : R) (x : Fin 4 → R) :
    ex41Twist a₃ a₄ x 3 = a₄ * x 0 - x 3 := by rfl

/-- Basis evaluation `α(e₀) = e₀ + a₄ • e₃` for Example 4.1. -/
theorem ex41Twist_e0 (a₃ a₄ : R) :
    ex41Twist a₃ a₄ (Pi.single 0 1) = Pi.single 0 1 + a₄ • Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Basis evaluation `α(e₁) = -e₁ + a₃ • e₂` for Example 4.1. -/
theorem ex41Twist_e1 (a₃ a₄ : R) :
    ex41Twist a₃ a₄ (Pi.single 1 1) = -Pi.single 1 1 + a₃ • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis evaluation `α(e₂) = -e₂` for Example 4.1. -/
theorem ex41Twist_e2 (a₃ a₄ : R) :
    ex41Twist a₃ a₄ (Pi.single 2 1) = -Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis evaluation `α(e₃) = -e₃` for Example 4.1. -/
theorem ex41Twist_e3 (a₃ a₄ : R) :
    ex41Twist a₃ a₄ (Pi.single 3 1) = -Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Right-pointing product `▶_α` of Example 4.1 on `Fin 4 → R`:
`e₀ ▶_α e₁ = lam₁ • e₂`, `e₁ ▶_α e₀ = -lam₁ • e₂`, and all other basis products vanish. -/
def ex41Rt (lam₁ : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun y := ![0, 0, lam₁ * (x 0 * y 1 - x 1 * y 0), 0]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> simp; ring
      map_smul' c y := by ext i; fin_cases i <;> simp; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring
  map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring

@[simp, grind =] theorem ex41Rt_apply_zero (lam₁ : R) (x y : Fin 4 → R) :
    ex41Rt lam₁ x y 0 = 0 := by rfl

@[simp, grind =] theorem ex41Rt_apply_one (lam₁ : R) (x y : Fin 4 → R) :
    ex41Rt lam₁ x y 1 = 0 := by rfl

@[simp, grind =] theorem ex41Rt_apply_two (lam₁ : R) (x y : Fin 4 → R) :
    ex41Rt lam₁ x y 2 = lam₁ * (x 0 * y 1 - x 1 * y 0) := by rfl

@[simp, grind =] theorem ex41Rt_apply_three (lam₁ : R) (x y : Fin 4 → R) :
    ex41Rt lam₁ x y 3 = 0 := by rfl

/-- Basis table entry `e₀ ▶_α e₁ = lam₁ • e₂` of Example 4.1. -/
theorem ex41Rt_e0_e1 (lam₁ : R) :
    ex41Rt lam₁ (Pi.single 0 1) (Pi.single 1 1) = lam₁ • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₁ ▶_α e₀ = -lam₁ • e₂` of Example 4.1. -/
theorem ex41Rt_e1_e0 (lam₁ : R) :
    ex41Rt lam₁ (Pi.single 1 1) (Pi.single 0 1) = (-lam₁) • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Remaining basis table entries `eᵢ ▶_α eⱼ = 0` (`(i, j) ≠ (0, 1), (1, 0)`) of Example 4.1. -/
theorem ex41Rt_basis_eq_zero (lam₁ : R) {i j : Fin 4} (h01 : ¬(i = 0 ∧ j = 1))
    (h10 : ¬(i = 1 ∧ j = 0)) : ex41Rt lam₁ (Pi.single i 1) (Pi.single j 1) = 0 := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Left-pointing product `◀_α` of Example 4.1 on `Fin 4 → R`:
`e₀ ◀_α e₀ = (⅟2 * a₄) • e₃`, `e₀ ◀_α e₁ = -α(e₁)`, `e₀ ◀_α e₂ = e₂`, `e₀ ◀_α e₃ = -e₃`, and
`eᵢ ◀_α eⱼ = 0` for `i ≠ 0`. -/
def ex41Lt [Invertible (2 : R)] (a₃ a₄ : R) :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun y := ![0, x 0 * y 1, x 0 * (y 2 - a₃ * y 1), x 0 * (⅟(2 : R) * a₄ * y 0 - y 3)]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c y := by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem ex41Lt_apply_zero [Invertible (2 : R)] (a₃ a₄ : R) (x y : Fin 4 → R) :
    ex41Lt a₃ a₄ x y 0 = 0 := by rfl

@[simp, grind =] theorem ex41Lt_apply_one [Invertible (2 : R)] (a₃ a₄ : R) (x y : Fin 4 → R) :
    ex41Lt a₃ a₄ x y 1 = x 0 * y 1 := by rfl

@[simp, grind =] theorem ex41Lt_apply_two [Invertible (2 : R)] (a₃ a₄ : R) (x y : Fin 4 → R) :
    ex41Lt a₃ a₄ x y 2 = x 0 * (y 2 - a₃ * y 1) := by rfl

@[simp, grind =] theorem ex41Lt_apply_three [Invertible (2 : R)] (a₃ a₄ : R) (x y : Fin 4 → R) :
    ex41Lt a₃ a₄ x y 3 = x 0 * (⅟(2 : R) * a₄ * y 0 - y 3) := by rfl

/-- Basis table entry `e₀ ◀_α e₀ = (⅟2 * a₄) • e₃` of Example 4.1. -/
theorem ex41Lt_e0_e0 [Invertible (2 : R)] (a₃ a₄ : R) :
    ex41Lt a₃ a₄ (Pi.single 0 1) (Pi.single 0 1) = (⅟(2 : R) * a₄) • Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₀ ◀_α e₁ = -α(e₁) = e₁ - a₃ • e₂` of Example 4.1. -/
theorem ex41Lt_e0_e1 [Invertible (2 : R)] (a₃ a₄ : R) :
    ex41Lt a₃ a₄ (Pi.single 0 1) (Pi.single 1 1) = -ex41Twist a₃ a₄ (Pi.single 1 1) := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₀ ◀_α e₂ = e₂` of Example 4.1. -/
theorem ex41Lt_e0_e2 [Invertible (2 : R)] (a₃ a₄ : R) :
    ex41Lt a₃ a₄ (Pi.single 0 1) (Pi.single 2 1) = Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₀ ◀_α e₃ = -e₃` of Example 4.1. -/
theorem ex41Lt_e0_e3 [Invertible (2 : R)] (a₃ a₄ : R) :
    ex41Lt a₃ a₄ (Pi.single 0 1) (Pi.single 3 1) = -Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entries `eᵢ ◀_α y = 0` for `i ≠ 0` of Example 4.1. -/
theorem ex41Lt_basis_left_ne_zero [Invertible (2 : R)] (a₃ a₄ : R) {i : Fin 4} (hi : i ≠ 0)
    (y : Fin 4 → R) : ex41Lt a₃ a₄ (Pi.single i 1) y = 0 := by
  ext k; fin_cases i <;> fin_cases k <;> simp_all

private lemma dend1Expr_eq (lt rt : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R))
    (α : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) (x y z t : Fin 4 → R) :
    dend1Expr lt rt α x y z t =
      let dot := dendDotMul lt rt
      let dia := dendDiaMul lt rt
      let brk := dendCommutator lt rt
      rt (dia (α z) (dia y x)) (α (α t)) - rt (α (α x)) (dot (α y) (dot z t)) +
        lt (α (α z)) (rt (α x) (dot y t)) + lt (α (brk y z)) (α (rt x t)) -
        lt (α (α y)) (rt (dia z x) (α t)) := rfl

private lemma dend2Expr_eq (lt rt : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R))
    (α : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) (x y z t : Fin 4 → R) :
    dend2Expr lt rt α x y z t =
      let dot := dendDotMul lt rt
      let dia := dendDiaMul lt rt
      let brk := dendCommutator lt rt
      lt (α (α z)) (lt (α x) (rt y t)) - rt (dia (α z) (dia x y)) (α (α t)) -
        lt (α (α x)) (rt (α y) (dot z t)) - rt (α (dia z y)) (α (dot x t)) +
        rt (α (α y)) (dot (brk x z) (α t)) := rfl

private lemma dend3Expr_eq (lt rt : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R))
    (α : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) (x y z t : Fin 4 → R) :
    dend3Expr lt rt α x y z t =
      let dot := dendDotMul lt rt
      let dia := dendDiaMul lt rt
      let brk := dendCommutator lt rt
      rt (α (α z)) (dot (α x) (dot y t)) + rt (dia (brk x y) (α z)) (α (α t)) -
        lt (α (α x)) (lt (α y) (rt z t)) + rt (α (dia y z)) (α (dot x t)) +
        lt (α (α y)) (rt (dia x z) (α t)) := rfl

private lemma dend4Expr_eq (lt rt : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R))
    (α : (Fin 4 → R) →ₗ[R] (Fin 4 → R)) (x y z t : Fin 4 → R) :
    dend4Expr lt rt α x y z t =
      let brk := dendCommutator lt rt
      lt (brk (brk x y) (α z)) (α (α t)) - lt (α (α x)) (lt (α y) (lt z t)) +
        lt (α (α z)) (lt (α x) (lt y t)) + lt (α (brk y z)) (α (lt x t)) +
        lt (α (α y)) (lt (brk x z) (α t)) := rfl

/-- **Example 4.1 (`RegularHomMDendriformAlgebra`)**: for all parameters `lam₁ a₃ a₄ : R` over
any commutative ring `R` with `Invertible (2 : R)`, `(Fin 4 → R, ex41Lt a₃ a₄, ex41Rt lam₁,
ex41Twist a₃ a₄)` is a regular Hom-M-dendriform algebra. -/
def ex41RegularHomMDendriform [Invertible (2 : R)] (lam₁ a₃ a₄ : R) :
    RegularHomMDendriformAlgebra R (Fin 4 → R) where
  lt := ex41Lt a₃ a₄
  rt := ex41Rt lam₁
  twistEquiv := ex41Twist a₃ a₄
  dend1 x y z t := by
    rw [dend1Expr_eq]
    ext i; fin_cases i <;>
      simp [dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply]; ring
  dend2 x y z t := by
    rw [dend2Expr_eq]
    ext i; fin_cases i <;>
      simp [dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply]; ring
  dend3 x y z t := by
    rw [dend3Expr_eq]
    ext i; fin_cases i <;>
      simp [dendDotMul_apply, dendDiaMul_apply, dendCommutator_apply]; ring
  dend4 x y z t := by
    rw [dend4Expr_eq]
    ext i; fin_cases i <;>
      simp [dendCommutator_apply] <;> ring

@[simp, grind =] theorem ex41RegularHomMDendriform_lt [Invertible (2 : R)] (lam₁ a₃ a₄ : R) :
    (ex41RegularHomMDendriform lam₁ a₃ a₄).lt = ex41Lt a₃ a₄ := by rfl

@[simp, grind =] theorem ex41RegularHomMDendriform_rt [Invertible (2 : R)] (lam₁ a₃ a₄ : R) :
    (ex41RegularHomMDendriform lam₁ a₃ a₄).rt = ex41Rt lam₁ := by rfl

@[simp, grind =] theorem ex41RegularHomMDendriform_twistEquiv [Invertible (2 : R)]
    (lam₁ a₃ a₄ : R) :
    (ex41RegularHomMDendriform lam₁ a₃ a₄).twistEquiv = ex41Twist a₃ a₄ := by rfl

/-- Example 4.1 is multiplicative (`α(x ◀ y) = α(x) ◀ α(y)` and `α(x ▶ y) = α(x) ▶ α(y)`). -/
theorem ex41RegularHomMDendriform_isMultiplicative [Invertible (2 : R)] (lam₁ a₃ a₄ : R) :
    (ex41RegularHomMDendriform lam₁ a₃ a₄).toHomMDendriformAlgebra.IsMultiplicative := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext i; fin_cases i
    · simp
    · simp
    · simp; ring
    · suffices -(x 0 * (⅟(2 : R) * a₄ * y 0 - y 3)) =
          x 0 * (⅟(2 : R) * a₄ * y 0 - (a₄ * y 0 - y 3)) by simpa using this
      apply sub_eq_zero.mp
      calc -(x 0 * (⅟(2 : R) * a₄ * y 0 - y 3)) -
            x 0 * (⅟(2 : R) * a₄ * y 0 - (a₄ * y 0 - y 3))
          = -(x 0 * a₄ * y 0) * ((2 : R) * ⅟(2 : R) - 1) := by ring
        _ = 0 := by rw [h2, sub_self, mul_zero]
  · ext i; fin_cases i <;> simp; ring

/-- Sagle's 4-dimensional non-Lie Malcev bracket on `Fin 4 → R`:
`[e₀, e₁] = -e₁`, `[e₀, e₂] = -e₂`, `[e₀, e₃] = e₃`, and `[e₁, e₂] = 2 • e₃`. -/
def sagle4Bracket : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x :=
    { toFun y := ![0, -(x 0 * y 1 - x 1 * y 0), -(x 0 * y 2 - x 2 * y 0),
        (x 0 * y 3 - x 3 * y 0) + 2 * (x 1 * y 2 - x 2 * y 1)]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c y := by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem sagle4Bracket_apply_zero (x y : Fin 4 → R) :
    sagle4Bracket x y 0 = 0 := by rfl

@[simp, grind =] theorem sagle4Bracket_apply_one (x y : Fin 4 → R) :
    sagle4Bracket x y 1 = -(x 0 * y 1 - x 1 * y 0) := by rfl

@[simp, grind =] theorem sagle4Bracket_apply_two (x y : Fin 4 → R) :
    sagle4Bracket x y 2 = -(x 0 * y 2 - x 2 * y 0) := by rfl

@[simp, grind =] theorem sagle4Bracket_apply_three (x y : Fin 4 → R) :
    sagle4Bracket x y 3 = (x 0 * y 3 - x 3 * y 0) + 2 * (x 1 * y 2 - x 2 * y 1) := by rfl

/-- Skew-symmetry `[x, x] = 0` for `sagle4Bracket`. -/
theorem sagle4Bracket_self (x : Fin 4 → R) : sagle4Bracket x x = 0 := by
  ext i; fin_cases i <;> simp <;> ring

/-- Antisymmetry `[x, y] = -[y, x]` for `sagle4Bracket`. -/
theorem sagle4Bracket_skew (x y : Fin 4 → R) : sagle4Bracket x y = -sagle4Bracket y x := by
  ext i; fin_cases i <;> simp <;> ring

/-- Sagle's 4-variable Malcev identity for `sagle4Bracket`. -/
theorem sagle4Bracket_satisfiesSagle (x y z t : Fin 4 → R) :
    sagle4Bracket (sagle4Bracket x z) (sagle4Bracket y t) =
      sagle4Bracket (sagle4Bracket (sagle4Bracket x y) z) t +
        sagle4Bracket (sagle4Bracket (sagle4Bracket y z) t) x +
        sagle4Bracket (sagle4Bracket (sagle4Bracket z t) x) y +
        sagle4Bracket (sagle4Bracket (sagle4Bracket t x) y) z := by
  ext i; fin_cases i <;> simp <;> ring

/-- Basis bracket `[e₀, e₁] = -e₁` in `sagle4Bracket`. -/
theorem sagle4Bracket_e0_e1 :
    sagle4Bracket (Pi.single 0 (1 : R)) (Pi.single 1 1) = -Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- Basis bracket `[e₀, e₂] = -e₂` in `sagle4Bracket`. -/
theorem sagle4Bracket_e0_e2 :
    sagle4Bracket (Pi.single 0 (1 : R)) (Pi.single 2 1) = -Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis bracket `[e₀, e₃] = e₃` in `sagle4Bracket`. -/
theorem sagle4Bracket_e0_e3 :
    sagle4Bracket (Pi.single 0 (1 : R)) (Pi.single 3 1) = Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Basis bracket `[e₁, e₂] = (2 : R) • e₃` in `sagle4Bracket`. -/
theorem sagle4Bracket_e1_e2 :
    sagle4Bracket (Pi.single 1 (1 : R)) (Pi.single 2 1) = (2 : R) • Pi.single 3 1 := by
  ext i; fin_cases i <;> simp

/-- Weight-zero Rota-Baxter operator `R` on `sagle4Bracket` realizing Example 4.1:
`R(e₀) = -e₀ - (⅟2 * a₄) • e₃`, `R(e₁) = -lam₁ • e₂`, `R(e₂) = 0`, `R(e₃) = 0`. -/
def ex41RB [Invertible (2 : R)] (lam₁ a₄ : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun x := ![-x 0, 0, -lam₁ * x 1, -(⅟(2 : R) * a₄) * x 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem ex41RB_apply_zero [Invertible (2 : R)] (lam₁ a₄ : R) (x : Fin 4 → R) :
    ex41RB lam₁ a₄ x 0 = -x 0 := by rfl

@[simp, grind =] theorem ex41RB_apply_one [Invertible (2 : R)] (lam₁ a₄ : R) (x : Fin 4 → R) :
    ex41RB lam₁ a₄ x 1 = 0 := by rfl

@[simp, grind =] theorem ex41RB_apply_two [Invertible (2 : R)] (lam₁ a₄ : R) (x : Fin 4 → R) :
    ex41RB lam₁ a₄ x 2 = -lam₁ * x 1 := by rfl

@[simp, grind =] theorem ex41RB_apply_three [Invertible (2 : R)] (lam₁ a₄ : R) (x : Fin 4 → R) :
    ex41RB lam₁ a₄ x 3 = -(⅟(2 : R) * a₄) * x 0 := by rfl

/-- `ex41RB` commutes with `ex41Twist` (`R ∘ α = α ∘ R`). -/
theorem ex41RB_comm_twist [Invertible (2 : R)] (lam₁ a₃ a₄ : R) :
    (ex41RB lam₁ a₄).comp (ex41Twist a₃ a₄).toLinearMap =
      (ex41Twist a₃ a₄).toLinearMap.comp (ex41RB lam₁ a₄) := by
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self (2 : R)
  refine LinearMap.ext fun x ↦ ?_
  ext i; fin_cases i
  · simp
  · simp
  · simp
  · suffices -(⅟(2 : R) * a₄) * x 0 = a₄ * -x 0 - -(⅟(2 : R) * a₄) * x 0 by simpa using this
    apply sub_eq_zero.mp
    calc -(⅟(2 : R) * a₄) * x 0 - (a₄ * -x 0 - -(⅟(2 : R) * a₄) * x 0)
        = -(a₄ * x 0) * ((2 : R) * ⅟(2 : R) - 1) := by ring
      _ = 0 := by rw [h2, sub_self, mul_zero]

/-- `ex41RB` is a weight-zero Rota-Baxter operator on Sagle's 4-dimensional Malcev bracket. -/
theorem ex41RB_rota_baxter [Invertible (2 : R)] (lam₁ a₄ : R) (x y : Fin 4 → R) :
    sagle4Bracket (ex41RB lam₁ a₄ x) (ex41RB lam₁ a₄ y) =
      ex41RB lam₁ a₄
        (sagle4Bracket (ex41RB lam₁ a₄ x) y + sagle4Bracket x (ex41RB lam₁ a₄ y)) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Exact Rota-Baxter formula `x ▶_α y = α([R(x), R(y)])` for Example 4.1. -/
theorem ex41Rt_eq_twist_sagle4Bracket_rb [Invertible (2 : R)] (lam₁ a₃ a₄ : R)
    (x y : Fin 4 → R) :
    ex41Rt lam₁ x y =
      ex41Twist a₃ a₄ (sagle4Bracket (ex41RB lam₁ a₄ x) (ex41RB lam₁ a₄ y)) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Exact Rota-Baxter formula `x ◀_α y = α([R²(x), y])` for Example 4.1. -/
theorem ex41Lt_eq_twist_sagle4Bracket_rb [Invertible (2 : R)] (lam₁ a₃ a₄ : R)
    (x y : Fin 4 → R) :
    ex41Lt a₃ a₄ x y =
      ex41Twist a₃ a₄ (sagle4Bracket (ex41RB lam₁ a₄ (ex41RB lam₁ a₄ x)) y) := by
  ext i; fin_cases i <;> simp <;> ring

/-- Non-triviality check over `ℚ` for Example 4.1 (`lam₁ = 1`, `a₃ = 1`, `a₄ = 2`) and
non-Lieness of `sagle4Bracket`. -/
theorem ex41_rat_nontrivial :
    let D := ex41RegularHomMDendriform (1 : ℚ) 1 2
    let e0 : Fin 4 → ℚ := Pi.single 0 1
    let e1 : Fin 4 → ℚ := Pi.single 1 1
    let e2 : Fin 4 → ℚ := Pi.single 2 1
    D.lt ≠ 0 ∧ D.rt ≠ 0 ∧ D.toHomMDendriformAlgebra.IsMultiplicative ∧
      D.toHomMDendriformAlgebra.subAdjacent.bracket e0 e1 ≠ 0 ∧
      sagle4Bracket (sagle4Bracket e0 e1) e2 + sagle4Bracket (sagle4Bracket e1 e2) e0 +
        sagle4Bracket (sagle4Bracket e2 e0) e1 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ex41RegularHomMDendriform_isMultiplicative _ _ _, fun h ↦ ?_,
    fun h ↦ ?_⟩
  · have h3 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1))
      (Pi.single 0 1)) 3
    simp only [ex41RegularHomMDendriform_lt, ex41Lt_apply_three, LinearMap.zero_apply,
      Pi.zero_apply] at h3
    norm_num at h3
  · have h2 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1))
      (Pi.single 1 1)) 2
    simp only [ex41RegularHomMDendriform_rt, ex41Rt_apply_two, LinearMap.zero_apply,
      Pi.zero_apply] at h2
    norm_num at h2
  · have h1 := congrFun h 1
    simp only [HomMDendriformAlgebra.subAdjacent_bracket, HomMDendriformAlgebra.commutator_apply,
      HomMDendriformAlgebra.dotMul_apply, RegularHomMDendriformAlgebra.toHomMDendriformAlgebra_lt,
      RegularHomMDendriformAlgebra.toHomMDendriformAlgebra_rt, ex41RegularHomMDendriform_lt,
      ex41RegularHomMDendriform_rt, Pi.sub_apply, Pi.add_apply, ex41Lt_apply_one,
      ex41Rt_apply_one, Pi.zero_apply] at h1
    norm_num at h1
  · have h3 := congrFun h 3
    simp only [Pi.add_apply, sagle4Bracket_apply_three, sagle4Bracket_apply_zero,
      sagle4Bracket_apply_one, sagle4Bracket_apply_two, Pi.zero_apply] at h3
    norm_num at h3

end Example41

/-! ### 2. Example 4.2: 5-Dimensional Hom-M-Dendriform Family -/

section Example42

variable {R : Type u} [CommRing R]

/-- Right-pointing product `▶_α` of Example 4.2 on `Fin 5 → R`:
`e₀ ▶_α e₃ = b • e₂`, `e₃ ▶_α e₀ = -b • e₂`, and all other basis products vanish. -/
def ex42Rt (b : R) : (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R) where
  toFun x :=
    { toFun y := ![0, 0, b * (x 0 * y 3 - x 3 * y 0), 0, 0]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> simp; ring
      map_smul' c y := by ext i; fin_cases i <;> simp; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring
  map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp; ring

@[simp, grind =] theorem ex42Rt_apply_zero (b : R) (x y : Fin 5 → R) :
    ex42Rt b x y 0 = 0 := by rfl

@[simp, grind =] theorem ex42Rt_apply_one (b : R) (x y : Fin 5 → R) :
    ex42Rt b x y 1 = 0 := by rfl

@[simp, grind =] theorem ex42Rt_apply_two (b : R) (x y : Fin 5 → R) :
    ex42Rt b x y 2 = b * (x 0 * y 3 - x 3 * y 0) := by rfl

@[simp, grind =] theorem ex42Rt_apply_three (b : R) (x y : Fin 5 → R) :
    ex42Rt b x y 3 = 0 := by rfl

@[simp, grind =] theorem ex42Rt_apply_four (b : R) (x y : Fin 5 → R) :
    ex42Rt b x y 4 = 0 := by rfl

/-- Basis table entry `e₀ ▶_α e₃ = b • e₂` of Example 4.2. -/
theorem ex42Rt_e0_e3 (b : R) :
    ex42Rt b (Pi.single 0 1) (Pi.single 3 1) = b • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₃ ▶_α e₀ = -b • e₂` of Example 4.2. -/
theorem ex42Rt_e3_e0 (b : R) :
    ex42Rt b (Pi.single 3 1) (Pi.single 0 1) = (-b) • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Remaining basis table entries `eᵢ ▶_α eⱼ = 0` (`(i, j) ≠ (0, 3), (3, 0)`) of Example 4.2. -/
theorem ex42Rt_basis_eq_zero (b : R) {i j : Fin 5} (h03 : ¬(i = 0 ∧ j = 3))
    (h30 : ¬(i = 3 ∧ j = 0)) : ex42Rt b (Pi.single i 1) (Pi.single j 1) = 0 := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Left-pointing product `◀_α` of Example 4.2 on `Fin 5 → R`:
`e₀ ◀_α e₀ = -a₄ • e₁`, `e₀ ◀_α e₁ = -a₅ • e₂`, `e₀ ◀_α e₂ = 0`, `e₀ ◀_α e₃ = e₁`,
`e₀ ◀_α e₄ = (-b * a₄ * ⅟a₅) • e₂`, and `eᵢ ◀_α y = 0` for `i ≠ 0`. -/
def ex42Lt (b a₄ a₅ : R) [Invertible a₅] :
    (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R) where
  toFun x :=
    { toFun y := ![0, x 0 * (-a₄ * y 0 + y 3),
        x 0 * (-a₅ * y 1 + (-b * a₄ * ⅟a₅) * y 4), 0, 0]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c y := by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem ex42Lt_apply_zero (b a₄ a₅ : R) [Invertible a₅] (x y : Fin 5 → R) :
    ex42Lt b a₄ a₅ x y 0 = 0 := by rfl

@[simp, grind =] theorem ex42Lt_apply_one (b a₄ a₅ : R) [Invertible a₅] (x y : Fin 5 → R) :
    ex42Lt b a₄ a₅ x y 1 = x 0 * (-a₄ * y 0 + y 3) := by rfl

@[simp, grind =] theorem ex42Lt_apply_two (b a₄ a₅ : R) [Invertible a₅] (x y : Fin 5 → R) :
    ex42Lt b a₄ a₅ x y 2 = x 0 * (-a₅ * y 1 + (-b * a₄ * ⅟a₅) * y 4) := by rfl

@[simp, grind =] theorem ex42Lt_apply_three (b a₄ a₅ : R) [Invertible a₅] (x y : Fin 5 → R) :
    ex42Lt b a₄ a₅ x y 3 = 0 := by rfl

@[simp, grind =] theorem ex42Lt_apply_four (b a₄ a₅ : R) [Invertible a₅] (x y : Fin 5 → R) :
    ex42Lt b a₄ a₅ x y 4 = 0 := by rfl

/-- Basis table entry `e₀ ◀_α e₀ = -a₄ • e₁` of Example 4.2. -/
theorem ex42Lt_e0_e0 (b a₄ a₅ : R) [Invertible a₅] :
    ex42Lt b a₄ a₅ (Pi.single 0 1) (Pi.single 0 1) = (-a₄) • Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₀ ◀_α e₁ = -a₅ • e₂` of Example 4.2. -/
theorem ex42Lt_e0_e1 (b a₄ a₅ : R) [Invertible a₅] :
    ex42Lt b a₄ a₅ (Pi.single 0 1) (Pi.single 1 1) = (-a₅) • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₀ ◀_α e₂ = 0` of Example 4.2. -/
theorem ex42Lt_e0_e2 (b a₄ a₅ : R) [Invertible a₅] :
    ex42Lt b a₄ a₅ (Pi.single 0 1) (Pi.single 2 1) = 0 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₀ ◀_α e₃ = e₁` of Example 4.2. -/
theorem ex42Lt_e0_e3 (b a₄ a₅ : R) [Invertible a₅] :
    ex42Lt b a₄ a₅ (Pi.single 0 1) (Pi.single 3 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entry `e₀ ◀_α e₄ = (-b * a₄ * ⅟a₅) • e₂` of Example 4.2. -/
theorem ex42Lt_e0_e4 (b a₄ a₅ : R) [Invertible a₅] :
    ex42Lt b a₄ a₅ (Pi.single 0 1) (Pi.single 4 1) = (-b * a₄ * ⅟a₅) • Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

/-- Basis table entries `eᵢ ◀_α y = 0` for `i ≠ 0` of Example 4.2. -/
theorem ex42Lt_basis_left_ne_zero (b a₄ a₅ : R) [Invertible a₅] {i : Fin 5} (hi : i ≠ 0)
    (y : Fin 5 → R) : ex42Lt b a₄ a₅ (Pi.single i 1) y = 0 := by
  ext k; fin_cases i <;> fin_cases k <;> simp_all

private lemma ex42_lt_left_zero (b a₄ a₅ : R) [Invertible a₅] {u : Fin 5 → R}
    (hu0 : u 0 = 0) (v : Fin 5 → R) : ex42Lt b a₄ a₅ u v = 0 := by
  ext i; fin_cases i <;> simp [hu0]

private lemma ex42_rt_zero_of (b : R) {u : Fin 5 → R} (hu0 : u 0 = 0) (hu3 : u 3 = 0)
    (v : Fin 5 → R) : ex42Rt b u v = 0 ∧ ex42Rt b v u = 0 := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [hu0, hu3]

private lemma ex42_lt_right_e2 (b a₄ a₅ : R) [Invertible a₅] (u : Fin 5 → R) {v : Fin 5 → R}
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv3 : v 3 = 0) (hv4 : v 4 = 0) :
    ex42Lt b a₄ a₅ u v = 0 := by
  ext i; fin_cases i <;> simp [hv0, hv1, hv3, hv4]

private lemma ex42_dot_span12 (b a₄ a₅ : R) [Invertible a₅] (u v : Fin 5 → R) :
    dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) u v 0 = 0 ∧
      dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) u v 3 = 0 ∧
      dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) u v 4 = 0 := by
  simp [dendDotMul_apply]

private lemma ex42_dia_span12 (b a₄ a₅ : R) [Invertible a₅] (u v : Fin 5 → R) :
    dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) u v 0 = 0 ∧
      dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) u v 3 = 0 ∧
      dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) u v 4 = 0 := by
  simp [dendDiaMul_apply]

private lemma ex42_brk_span12 (b a₄ a₅ : R) [Invertible a₅] (u v : Fin 5 → R) :
    dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) u v 0 = 0 ∧
      dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) u v 3 = 0 ∧
      dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) u v 4 = 0 := by
  simp [dendCommutator_apply]

/-- **General Example 4.2 theorem**: for *any* invertible linear twist `tw` preserving the
subspace `span(e₁, e₂)` (characterized by vanishing coordinates `0, 3, 4`), `(Fin 5 → R,
ex42Lt b a₄ a₅, ex42Rt b, tw)` is a `RegularHomMDendriformAlgebra R (Fin 5 → R)`. -/
def ex42RegularHomMDendriformOfTwist (b a₄ a₅ : R) [Invertible a₅]
    (tw : (Fin 5 → R) ≃ₗ[R] (Fin 5 → R))
    (htw : ∀ u : Fin 5 → R, u 0 = 0 → u 3 = 0 → u 4 = 0 →
      tw u 0 = 0 ∧ tw u 3 = 0 ∧ tw u 4 = 0) :
    RegularHomMDendriformAlgebra R (Fin 5 → R) where
  lt := ex42Lt b a₄ a₅
  rt := ex42Rt b
  twistEquiv := tw
  dend1 x y z t := by
    have h2 := ex42_dia_span12 b a₄ a₅ (tw z) (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) y x)
    have h4 := ex42_dot_span12 b a₄ a₅ (tw y) (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) z t)
    have h5 := ex42_dot_span12 b a₄ a₅ y t
    have h6 := htw _ (ex42_brk_span12 b a₄ a₅ y z).1 (ex42_brk_span12 b a₄ a₅ y z).2.1
      (ex42_brk_span12 b a₄ a₅ y z).2.2
    have h7 := ex42_dia_span12 b a₄ a₅ z x
    change ex42Rt b (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) (tw z)
          (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) y x)) (tw (tw t)) -
        ex42Rt b (tw (tw x)) (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) (tw y)
          (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) z t)) +
        ex42Lt b a₄ a₅ (tw (tw z))
          (ex42Rt b (tw x) (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) y t)) +
        ex42Lt b a₄ a₅ (tw (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) y z))
          (tw (ex42Rt b x t)) -
        ex42Lt b a₄ a₅ (tw (tw y)) (ex42Rt b (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) z x)
          (tw t)) = 0
    rw [(ex42_rt_zero_of b h2.1 h2.2.1 _).1, (ex42_rt_zero_of b h4.1 h4.2.1 _).2,
      (ex42_rt_zero_of b h5.1 h5.2.1 _).2, (ex42_rt_zero_of b h7.1 h7.2.1 _).1,
      ex42_lt_left_zero b a₄ a₅ h6.1, map_zero, map_zero]
    simp
  dend2 x y z t := by
    have h2 := ex42_dia_span12 b a₄ a₅ (tw z) (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) x y)
    have h3 := ex42_dot_span12 b a₄ a₅ z t
    have h4 := htw _ (ex42_dia_span12 b a₄ a₅ z y).1 (ex42_dia_span12 b a₄ a₅ z y).2.1
      (ex42_dia_span12 b a₄ a₅ z y).2.2
    have h6 := ex42_dot_span12 b a₄ a₅ (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) x z) (tw t)
    change ex42Lt b a₄ a₅ (tw (tw z)) (ex42Lt b a₄ a₅ (tw x) (ex42Rt b y t)) -
        ex42Rt b (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) (tw z)
          (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) x y)) (tw (tw t)) -
        ex42Lt b a₄ a₅ (tw (tw x)) (ex42Rt b (tw y)
          (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) z t)) -
        ex42Rt b (tw (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) z y))
          (tw (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) x t)) +
        ex42Rt b (tw (tw y)) (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b)
          (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) x z) (tw t)) = 0
    rw [ex42_lt_right_e2 b a₄ a₅ (tw x) (ex42Rt_apply_zero b y t) (ex42Rt_apply_one b y t)
        (ex42Rt_apply_three b y t) (ex42Rt_apply_four b y t),
      map_zero, (ex42_rt_zero_of b h2.1 h2.2.1 _).1, (ex42_rt_zero_of b h3.1 h3.2.1 _).2,
      map_zero, (ex42_rt_zero_of b h4.1 h4.2.1 _).1,
      (ex42_rt_zero_of b h6.1 h6.2.1 _).2]
    simp
  dend3 x y z t := by
    have h2 := ex42_dot_span12 b a₄ a₅ (tw x) (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) y t)
    have h3 := ex42_dia_span12 b a₄ a₅ (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) x y) (tw z)
    have h4 := htw _ (ex42_dia_span12 b a₄ a₅ y z).1 (ex42_dia_span12 b a₄ a₅ y z).2.1
      (ex42_dia_span12 b a₄ a₅ y z).2.2
    have h5 := ex42_dia_span12 b a₄ a₅ x z
    change ex42Rt b (tw (tw z)) (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) (tw x)
          (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) y t)) +
        ex42Rt b (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b)
          (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) x y) (tw z)) (tw (tw t)) -
        ex42Lt b a₄ a₅ (tw (tw x)) (ex42Lt b a₄ a₅ (tw y) (ex42Rt b z t)) +
        ex42Rt b (tw (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) y z))
          (tw (dendDotMul (ex42Lt b a₄ a₅) (ex42Rt b) x t)) +
        ex42Lt b a₄ a₅ (tw (tw y)) (ex42Rt b (dendDiaMul (ex42Lt b a₄ a₅) (ex42Rt b) x z)
          (tw t)) = 0
    rw [(ex42_rt_zero_of b h2.1 h2.2.1 _).2, (ex42_rt_zero_of b h3.1 h3.2.1 _).1,
      ex42_lt_right_e2 b a₄ a₅ (tw y) (ex42Rt_apply_zero b z t) (ex42Rt_apply_one b z t)
        (ex42Rt_apply_three b z t) (ex42Rt_apply_four b z t),
      map_zero, (ex42_rt_zero_of b h4.1 h4.2.1 _).1, (ex42_rt_zero_of b h5.1 h5.2.1 _).1,
      map_zero]
    simp
  dend4 x y z t := by
    have h2 := ex42_brk_span12 b a₄ a₅ (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) x y) (tw z)
    have h3 := htw _ (ex42_brk_span12 b a₄ a₅ y z).1 (ex42_brk_span12 b a₄ a₅ y z).2.1
      (ex42_brk_span12 b a₄ a₅ y z).2.2
    have h4 := ex42_brk_span12 b a₄ a₅ x z
    have h7 : ∀ u : Fin 5 → R, ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ z t) 0 = 0 ∧
        ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ z t) 1 = 0 ∧
        ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ z t) 3 = 0 ∧
        ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ z t) 4 = 0 := fun u ↦ by simp
    have h8 : ∀ u : Fin 5 → R, ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ y t) 0 = 0 ∧
        ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ y t) 1 = 0 ∧
        ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ y t) 3 = 0 ∧
        ex42Lt b a₄ a₅ u (ex42Lt b a₄ a₅ y t) 4 = 0 := fun u ↦ by simp
    change ex42Lt b a₄ a₅ (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b)
          (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) x y) (tw z)) (tw (tw t)) -
        ex42Lt b a₄ a₅ (tw (tw x)) (ex42Lt b a₄ a₅ (tw y) (ex42Lt b a₄ a₅ z t)) +
        ex42Lt b a₄ a₅ (tw (tw z)) (ex42Lt b a₄ a₅ (tw x) (ex42Lt b a₄ a₅ y t)) +
        ex42Lt b a₄ a₅ (tw (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) y z))
          (tw (ex42Lt b a₄ a₅ x t)) +
        ex42Lt b a₄ a₅ (tw (tw y)) (ex42Lt b a₄ a₅
          (dendCommutator (ex42Lt b a₄ a₅) (ex42Rt b) x z) (tw t)) = 0
    rw [ex42_lt_left_zero b a₄ a₅ h2.1,
      ex42_lt_right_e2 b a₄ a₅ (tw (tw x)) (h7 _).1 (h7 _).2.1 (h7 _).2.2.1 (h7 _).2.2.2,
      ex42_lt_right_e2 b a₄ a₅ (tw (tw z)) (h8 _).1 (h8 _).2.1 (h8 _).2.2.1 (h8 _).2.2.2,
      ex42_lt_left_zero b a₄ a₅ h3.1, ex42_lt_left_zero b a₄ a₅ h4.1, map_zero]
    simp

/-- Diagonal invertible twist specialization of Example 4.2 for any units `d : Fin 5 → Rˣ`. -/
def ex42RegularHomMDendriformOfDiag (b a₄ a₅ : R) [Invertible a₅] (d : Fin 5 → Rˣ) :
    RegularHomMDendriformAlgebra R (Fin 5 → R) :=
  let tw : (Fin 5 → R) ≃ₗ[R] (Fin 5 → R) :=
    { toFun x i := (d i : R) * x i
      invFun x i := ((d i)⁻¹ : Rˣ) * x i
      left_inv x := by ext i; simp [← mul_assoc]
      right_inv x := by ext i; simp [← mul_assoc]
      map_add' _ _ := by ext i; simp [mul_add]
      map_smul' c _ := by ext i; simp; ring }
  ex42RegularHomMDendriformOfTwist b a₄ a₅ tw fun u hu0 hu3 hu4 ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [tw, hu0, hu3, hu4]

/-- Explicit 5-dimensional unipotent twist `α` for Example 4.2:
`α(e₀) = e₀ - (a₄ * u) • e₂`, `α(e₁) = e₁`, `α(e₂) = e₂`, `α(e₃) = e₃ + u • e₂`,
`α(e₄) = e₄ + v • e₂`. -/
def ex42Twist (a₄ u v : R) : (Fin 5 → R) ≃ₗ[R] (Fin 5 → R) where
  toFun x := ![x 0, x 1, -(a₄ * u) * x 0 + x 2 + u * x 3 + v * x 4, x 3, x 4]
  invFun x := ![x 0, x 1, (a₄ * u) * x 0 + x 2 - u * x 3 - v * x 4, x 3, x 4]
  left_inv x := by ext i; fin_cases i <;> simp; ring
  right_inv x := by ext i; fin_cases i <;> simp; ring
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp; ring

@[simp, grind =] theorem ex42Twist_apply_zero (a₄ u v : R) (x : Fin 5 → R) :
    ex42Twist a₄ u v x 0 = x 0 := by rfl

@[simp, grind =] theorem ex42Twist_apply_one (a₄ u v : R) (x : Fin 5 → R) :
    ex42Twist a₄ u v x 1 = x 1 := by rfl

@[simp, grind =] theorem ex42Twist_apply_two (a₄ u v : R) (x : Fin 5 → R) :
    ex42Twist a₄ u v x 2 = -(a₄ * u) * x 0 + x 2 + u * x 3 + v * x 4 := by rfl

@[simp, grind =] theorem ex42Twist_apply_three (a₄ u v : R) (x : Fin 5 → R) :
    ex42Twist a₄ u v x 3 = x 3 := by rfl

@[simp, grind =] theorem ex42Twist_apply_four (a₄ u v : R) (x : Fin 5 → R) :
    ex42Twist a₄ u v x 4 = x 4 := by rfl

/-- 5-dimensional nilpotent Malcev (Lie) bracket on `Fin 5 → R` underlying Example 4.2:
`[e₀, e₃] = e₁`, `[e₀, e₁] = -a₅ • e₂`, `[e₀, e₄] = (-b * a₄ * ⅟a₅) • e₂`. -/
def ex42MalcevBracket (b a₄ a₅ : R) [Invertible a₅] :
    (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R) where
  toFun x :=
    { toFun y := ![0, x 0 * y 3 - y 0 * x 3,
        -a₅ * (x 0 * y 1 - y 0 * x 1) + (-b * a₄ * ⅟a₅) * (x 0 * y 4 - y 0 * x 4), 0, 0]
      map_add' y₁ y₂ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c y := by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem ex42MalcevBracket_apply_zero (b a₄ a₅ : R) [Invertible a₅]
    (x y : Fin 5 → R) : ex42MalcevBracket b a₄ a₅ x y 0 = 0 := by rfl

@[simp, grind =] theorem ex42MalcevBracket_apply_one (b a₄ a₅ : R) [Invertible a₅]
    (x y : Fin 5 → R) : ex42MalcevBracket b a₄ a₅ x y 1 = x 0 * y 3 - y 0 * x 3 := by rfl

@[simp, grind =] theorem ex42MalcevBracket_apply_two (b a₄ a₅ : R) [Invertible a₅]
    (x y : Fin 5 → R) :
    ex42MalcevBracket b a₄ a₅ x y 2 =
      -a₅ * (x 0 * y 1 - y 0 * x 1) + (-b * a₄ * ⅟a₅) * (x 0 * y 4 - y 0 * x 4) := by rfl

@[simp, grind =] theorem ex42MalcevBracket_apply_three (b a₄ a₅ : R) [Invertible a₅]
    (x y : Fin 5 → R) : ex42MalcevBracket b a₄ a₅ x y 3 = 0 := by rfl

@[simp, grind =] theorem ex42MalcevBracket_apply_four (b a₄ a₅ : R) [Invertible a₅]
    (x y : Fin 5 → R) : ex42MalcevBracket b a₄ a₅ x y 4 = 0 := by rfl

/-- Multiplicative 5-dimensional Hom-Malcev algebra `(Fin 5 → R, α([-,-]), α)` realizing
Example 4.2. -/
def ex42HomMalcev (b a₄ a₅ u v : R) [Invertible a₅] : HomMalcevAlgebra R (Fin 5 → R) where
  bracket := LinearMap.compr₂ (ex42MalcevBracket b a₄ a₅) (ex42Twist a₄ u v).toLinearMap
  twist := (ex42Twist a₄ u v).toLinearMap
  bracket_self x := by ext i; fin_cases i <;> simp
  hom_malcev x y z t := by
    ext i; fin_cases i <;> simp

/-- Multiplicativity of `ex42HomMalcev b a₄ a₅ u v`. -/
theorem ex42HomMalcev_isMultiplicative (b a₄ a₅ u v : R) [Invertible a₅] :
    (ex42HomMalcev b a₄ a₅ u v).IsMultiplicative := by
  intro x y; ext i; fin_cases i <;> simp [ex42HomMalcev]

/-- Weight-zero Rota-Baxter operator on `ex42HomMalcev b a₄ a₅ u v` realizing Example 4.2:
`R(e₀) = -e₀ - (b * a₄ * ⅟a₅) • e₁ - a₄ • e₃`, `R(e₁) = -b • e₂`, `R(e₃) = (b * ⅟a₅) • e₁`. -/
def ex42RBOperator (b a₄ a₅ u v : R) [Invertible a₅] :
    HomMalcevRotaBaxter (ex42HomMalcev b a₄ a₅ u v) where
  toLinearMap :=
    { toFun x := ![-x 0, (-b * a₄ * ⅟a₅) * x 0 + (b * ⅟a₅) * x 3, -b * x 1, -a₄ * x 0, 0]
      map_add' x y := by ext i; fin_cases i <;> simp <;> ring
      map_smul' c x := by ext i; fin_cases i <;> simp <;> ring }
  comm_twist := by
    refine LinearMap.ext fun x ↦ ?_
    ext i; fin_cases i <;> simp [ex42HomMalcev]; ring
  rota_baxter x y := by
    have ha5 : a₅ * ⅟a₅ = 1 := mul_invOf_self a₅
    ext i; fin_cases i
    · simp [ex42HomMalcev]
    · simp [ex42HomMalcev]; ring
    · suffices -a₅ * (-x 0 * (-b * a₄ * ⅟a₅ * y 0 + b * ⅟a₅ * y 3) -
            -y 0 * (-b * a₄ * ⅟a₅ * x 0 + b * ⅟a₅ * x 3)) =
          -b * ((-x 0 * y 3 - y 0 * (-a₄ * x 0)) + (x 0 * (-a₄ * y 0) - -y 0 * x 3)) by
        simpa [ex42HomMalcev] using this
      apply sub_eq_zero.mp
      calc -a₅ * (-x 0 * (-b * a₄ * ⅟a₅ * y 0 + b * ⅟a₅ * y 3) -
              -y 0 * (-b * a₄ * ⅟a₅ * x 0 + b * ⅟a₅ * x 3)) -
            -b * ((-x 0 * y 3 - y 0 * (-a₄ * x 0)) + (x 0 * (-a₄ * y 0) - -y 0 * x 3))
          = b * (x 0 * y 3 - y 0 * x 3) * (a₅ * ⅟a₅ - 1) := by ring
        _ = 0 := by rw [ha5, sub_self, mul_zero]
    · simp [ex42HomMalcev]
    · simp [ex42HomMalcev]

/-- **Example 4.2 (`RegularHomMDendriformAlgebra`)**: `(Fin 5 → R, ex42Lt b a₄ a₅, ex42Rt b,
ex42Twist a₄ u v)` is a multiplicative regular Hom-M-dendriform algebra realized via
`HomMalcevRotaBaxter.selfToHomMDendriform`. -/
def ex42RegularHomMDendriform (b a₄ a₅ u v : R) [Invertible a₅] :
    RegularHomMDendriformAlgebra R (Fin 5 → R) :=
  ex42RegularHomMDendriformOfTwist b a₄ a₅ (ex42Twist a₄ u v) fun x hx0 hx3 hx4 ↦ by
    simp [hx0, hx3, hx4]

@[simp, grind =] theorem ex42RegularHomMDendriform_lt (b a₄ a₅ u v : R) [Invertible a₅] :
    (ex42RegularHomMDendriform b a₄ a₅ u v).lt = ex42Lt b a₄ a₅ := by rfl

@[simp, grind =] theorem ex42RegularHomMDendriform_rt (b a₄ a₅ u v : R) [Invertible a₅] :
    (ex42RegularHomMDendriform b a₄ a₅ u v).rt = ex42Rt b := by rfl

@[simp, grind =] theorem ex42RegularHomMDendriform_twistEquiv (b a₄ a₅ u v : R) [Invertible a₅] :
    (ex42RegularHomMDendriform b a₄ a₅ u v).twistEquiv = ex42Twist a₄ u v := by rfl

/-- Multiplicativity of `ex42RegularHomMDendriform b a₄ a₅ u v`. -/
theorem ex42RegularHomMDendriform_isMultiplicative (b a₄ a₅ u v : R) [Invertible a₅] :
    (ex42RegularHomMDendriform b a₄ a₅ u v).toHomMDendriformAlgebra.IsMultiplicative := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `ex42RegularHomMDendriform` coincides identically with
`(ex42RBOperator b a₄ a₅ u v).selfToHomMDendriform`. -/
theorem ex42RBOperator_selfToHomMDendriform_eq (b a₄ a₅ u v : R) [Invertible a₅] :
    (ex42RBOperator b a₄ a₅ u v).selfToHomMDendriform =
      (ex42RegularHomMDendriform b a₄ a₅ u v).toHomMDendriformAlgebra := by
  have ha5 : a₅ * ⅟a₅ = 1 := mul_invOf_self a₅
  apply HomMDendriformAlgebra.ext
  · refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    ext i; fin_cases i <;> simp [ex42RBOperator, ex42HomMalcev] <;> ring
  · refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    ext i; fin_cases i
    · simp [ex42RBOperator, ex42HomMalcev]
    · simp [ex42RBOperator, ex42HomMalcev]; ring
    · suffices -a₅ * (-x 0 * (-b * a₄ * ⅟a₅ * y 0 + b * ⅟a₅ * y 3) -
            -y 0 * (-b * a₄ * ⅟a₅ * x 0 + b * ⅟a₅ * x 3)) =
          b * (x 0 * y 3 - x 3 * y 0) by
        simpa [ex42RBOperator, ex42HomMalcev] using this
      apply sub_eq_zero.mp
      calc -a₅ * (-x 0 * (-b * a₄ * ⅟a₅ * y 0 + b * ⅟a₅ * y 3) -
              -y 0 * (-b * a₄ * ⅟a₅ * x 0 + b * ⅟a₅ * x 3)) -
            b * (x 0 * y 3 - x 3 * y 0)
          = b * (x 0 * y 3 - y 0 * x 3) * (a₅ * ⅟a₅ - 1) := by ring
        _ = 0 := by rw [ha5, sub_self, mul_zero]
    · simp [ex42RBOperator, ex42HomMalcev]
    · simp [ex42RBOperator, ex42HomMalcev]
  · rw [HomMalcevRotaBaxter.selfToHomMDendriform_twist]; rfl

/-- Non-triviality check over `ℚ` for Example 4.2 (`b = 1`, `a₄ = 2`, `a₅ = 3`, `u = 1`, `v = 1`).
-/
theorem ex42_rat_nontrivial :
    let D := ex42RegularHomMDendriform (1 : ℚ) 2 3 1 1
    D.lt ≠ 0 ∧ D.rt ≠ 0 ∧ D.twistEquiv ≠ LinearEquiv.refl ℚ (Fin 5 → ℚ) ∧
      D.toHomMDendriformAlgebra.IsMultiplicative := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    ex42RegularHomMDendriform_isMultiplicative _ _ _ _ _⟩
  · have h1 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1))
      (Pi.single 0 1)) 1
    simp only [ex42RegularHomMDendriform_lt, ex42Lt_apply_one, LinearMap.zero_apply,
      Pi.zero_apply] at h1
    norm_num at h1
  · have h2 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (Pi.single 0 1))
      (Pi.single 3 1)) 2
    simp only [ex42RegularHomMDendriform_rt, ex42Rt_apply_two, LinearMap.zero_apply,
      Pi.zero_apply] at h2
    norm_num at h2
  · have h2 := congrFun (LinearEquiv.congr_fun h (Pi.single 3 1)) 2
    simp only [ex42RegularHomMDendriform_twistEquiv, ex42Twist_apply_two,
      LinearEquiv.refl_apply] at h2
    norm_num at h2

end Example42

/-! ### 3. Definition 4.4 & Proposition 4.5: Hessian Structures -/

section HessianStructures

/-- **Hessian structure** (Definition 4.4) on a regular Hom-pre-Malcev algebra
`P : RegularHomPreMalcevAlgebra R A`: a symmetric bilinear form `B : A →ₗ[R] A →ₗ[R] R` inducing
a linear isomorphism `A ≃ₗ[R] Module.Dual R A` (`bijective`), invariant under the twist `α`, and
satisfying the 2-cocycle identity `\label{eq:2-cocycle}` (`(4.12)`). -/
@[ext]
structure HomPreMalcevHessian {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A]
    [Module R A] (P : RegularHomPreMalcevAlgebra R A) where
  /-- Underlying symmetric nondegenerate bilinear form `B`. -/
  form : A →ₗ[R] A →ₗ[R] R
  /-- Symmetry `B(x, y) = B(y, x)`. -/
  symm : ∀ x y : A, form x y = form y x
  /-- Nondegeneracy as bijectivity `Function.Bijective form` (`A ≃ₗ[R] Module.Dual R A`). -/
  bijective : Function.Bijective form
  /-- Twist invariance `B(α(x), α(y)) = B(x, y)`. -/
  twist_invariant : ∀ x y : A, form (P.twistEquiv x) (P.twistEquiv y) = form x y
  /-- Hessian 2-cocycle condition `(4.12)`:
  `B(x · y, α(z)) - B(α(x), y · z) = B(y · x, α(z)) - B(α(y), x · z)`. -/
  two_cocycle : ∀ x y z : A,
    form (P.mul x y) (P.twistEquiv z) - form (P.twistEquiv x) (P.mul y z) =
      form (P.mul y x) (P.twistEquiv z) - form (P.twistEquiv y) (P.mul x z)

namespace HomPreMalcevHessian

/-- Over a field `K` and finite-dimensional `A`, any symmetric left-separating (`SeparatingLeft`)
twist-invariant 2-cocycle bilinear form defines a `HomPreMalcevHessian P`. -/
noncomputable def ofSeparatingLeft {K : Type u} {A : Type v} [Field K] [AddCommGroup A]
    [Module K A] [FiniteDimensional K A] (P : RegularHomPreMalcevAlgebra K A)
    (form : A →ₗ[K] A →ₗ[K] K) (hsymm : ∀ x y : A, form x y = form y x)
    (hsep : form.SeparatingLeft)
    (htw : ∀ x y : A, form (P.twistEquiv x) (P.twistEquiv y) = form x y)
    (hcoc : ∀ x y z : A,
      form (P.mul x y) (P.twistEquiv z) - form (P.twistEquiv x) (P.mul y z) =
        form (P.mul y x) (P.twistEquiv z) - form (P.twistEquiv y) (P.mul x z)) :
    HomPreMalcevHessian P where
  form := form
  symm := hsymm
  bijective := by
    have hrefl : form.IsRefl := fun x y h ↦ hsymm x y ▸ h
    have hnd : form.Nondegenerate := hrefl.nondegenerate_iff_separatingLeft.mpr hsep
    exact (LinearMap.BilinForm.toDual form hnd).bijective
  twist_invariant := htw
  two_cocycle := hcoc

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
variable {P : RegularHomPreMalcevAlgebra R A}

/-- Canonical isomorphism `T⁻¹ : A ≃ₗ[R] Module.Dual R A` induced by `B.form`. -/
noncomputable def dualEquiv (B : HomPreMalcevHessian P) : A ≃ₗ[R] Module.Dual R A :=
  LinearEquiv.ofBijective B.form B.bijective

@[simp, grind =] theorem dualEquiv_apply (B : HomPreMalcevHessian P) (x y : A) :
    B.dualEquiv x y = B.form x y := by rfl

/-- Inverse isomorphism `T : Module.Dual R A ≃ₗ[R] A` defined by `⟨T⁻¹(x), y⟩ = B(x, y)`. -/
noncomputable def invDualEquiv (B : HomPreMalcevHessian P) : Module.Dual R A ≃ₗ[R] A :=
  B.dualEquiv.symm

@[simp, grind =] theorem form_invDualEquiv (B : HomPreMalcevHessian P) (ξ : Module.Dual R A)
    (y : A) : B.form (B.invDualEquiv ξ) y = ξ y := by
  change B.dualEquiv (B.dualEquiv.symm ξ) y = ξ y
  rw [B.dualEquiv.apply_symm_apply]

@[simp, grind =] theorem invDualEquiv_dualEquiv (B : HomPreMalcevHessian P) (x : A) :
    B.invDualEquiv (B.dualEquiv x) = x :=
  B.dualEquiv.symm_apply_apply x

@[simp, grind =] theorem dualEquiv_invDualEquiv (B : HomPreMalcevHessian P)
    (ξ : Module.Dual R A) : B.dualEquiv (B.invDualEquiv ξ) = ξ :=
  B.dualEquiv.apply_symm_apply ξ

/-- Left twist shift `B(α(x), y) = B(x, α⁻¹(y))`. -/
theorem form_twist_left (B : HomPreMalcevHessian P) (x y : A) :
    B.form (P.twistEquiv x) y = B.form x (P.twistEquiv.symm y) := by
  simpa only [P.twistEquiv.apply_symm_apply] using B.twist_invariant x (P.twistEquiv.symm y)

/-- Right twist shift `B(x, α(y)) = B(α⁻¹(x), y)`. -/
theorem form_twist_right (B : HomPreMalcevHessian P) (x y : A) :
    B.form x (P.twistEquiv y) = B.form (P.twistEquiv.symm x) y := by
  simpa only [P.twistEquiv.apply_symm_apply] using B.twist_invariant (P.twistEquiv.symm x) y

/-- Separating property on twisted second arguments: if `B(u, α(z)) = B(v, α(z))` for all `z`,
then `u = v`. -/
theorem eq_of_forall_form_twist_eq (B : HomPreMalcevHessian P) {u v : A}
    (h : ∀ z : A, B.form u (P.twistEquiv z) = B.form v (P.twistEquiv z)) : u = v := by
  apply B.dualEquiv.injective
  ext w
  obtain ⟨z, rfl⟩ := P.twistEquiv.surjective w
  exact h z

/-- **Proposition 4.5 (invertible $\mathcal{O}$-operator)**: for any multiplicative regular
Hom-pre-Malcev algebra `P` with Hessian structure `B`, `B.invDualEquiv : Module.Dual R A ≃ₗ[R] A`
is an invertible $\mathcal{O}$-operator associated to the coadjoint representation
`P.coadjointRep hm`. -/
theorem isOOperator_invDualEquiv (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) :
    IsHomPreMalcevOOperator (P.coadjointRep hm) B.invDualEquiv.toLinearMap := by
  refine ⟨LinearMap.ext fun ξ ↦ ?_, fun ξ η ↦ ?_⟩
  · apply B.dualEquiv.injective
    ext y
    change B.form (B.invDualEquiv ((P.coadjointRep hm).β ξ)) y =
      B.form (P.twistEquiv (B.invDualEquiv ξ)) y
    rw [B.form_invDualEquiv, P.coadjointRep_β_apply hm, B.form_twist_left, B.form_invDualEquiv]
  · obtain ⟨x, rfl⟩ := B.dualEquiv.surjective ξ
    obtain ⟨y, rfl⟩ := B.dualEquiv.surjective η
    apply B.eq_of_forall_form_twist_eq
    intro z
    simp only [LinearEquiv.coe_coe, B.invDualEquiv_dualEquiv, map_add, B.form_invDualEquiv,
      LinearMap.add_apply]
    change B.form (P.mul x y) (P.twistEquiv z) =
      (P.coadjointRep hm).ℓ x (B.dualEquiv y) (P.twistEquiv z) +
        (P.coadjointRep hm).r y (B.dualEquiv x) (P.twistEquiv z)
    rw [P.coadjointRep_ℓ_apply_twist hm, P.coadjointRep_r_apply_twist hm, B.dualEquiv_apply,
      B.dualEquiv_apply, ← B.form_twist_left, ← B.form_twist_left]
    change B.form (P.mul x y) (P.twistEquiv z) =
      -B.form (P.twistEquiv y) (P.mul x z - P.mul z x) +
        B.form (P.twistEquiv x) (P.mul z y)
    rw [map_sub]
    have hcoc :
        B.form (P.twistEquiv y) (P.mul z x) - B.form (P.mul x y) (P.twistEquiv z) -
          (B.form (P.twistEquiv y) (P.mul x z) - B.form (P.twistEquiv x) (P.mul z y)) = 0 := by
      have h0 := sub_eq_zero.mpr (B.two_cocycle z x y)
      rw [B.symm (P.mul z x) (P.twistEquiv y), B.symm (P.twistEquiv z) (P.mul x y),
        B.symm (P.mul x z) (P.twistEquiv y)] at h0
      exact h0
    apply eq_of_sub_eq_zero
    calc B.form (P.mul x y) (P.twistEquiv z) -
          (-(B.form (P.twistEquiv y) (P.mul x z) - B.form (P.twistEquiv y) (P.mul z x)) +
            B.form (P.twistEquiv x) (P.mul z y))
        = (B.form (P.mul x y) (P.twistEquiv z) -
            (-(B.form (P.twistEquiv y) (P.mul x z) - B.form (P.twistEquiv y) (P.mul z x)) +
              B.form (P.twistEquiv x) (P.mul z y))) +
          (B.form (P.twistEquiv y) (P.mul z x) - B.form (P.mul x y) (P.twistEquiv z) -
            (B.form (P.twistEquiv y) (P.mul x z) - B.form (P.twistEquiv x) (P.mul z y))) := by
          rw [hcoc, add_zero]
      _ = 0 := by abel

/-- Bundled invertible $\mathcal{O}$-operator `T : Module.Dual R A → A` associated to
`P.coadjointRep hm`. -/
noncomputable def oOperator_invDualEquiv (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) : HomPreMalcevOOperator (P.coadjointRep hm) :=
  HomPreMalcevOOperator.ofEquiv (P.coadjointRep hm) B.invDualEquiv
    (B.isOOperator_invDualEquiv hm)

/-- Compatible multiplicative `HomMDendriformAlgebra` induced by a Hessian structure `B` on `P`.
-/
noncomputable def toHomMDendriformAlgebra (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) : HomMDendriformAlgebra R A :=
  HomPreMalcevOOperator.compatibleOfEquiv (P.coadjointRep hm) B.invDualEquiv
    (B.isOOperator_invDualEquiv hm)

/-- **Proposition 4.5 (compatible `RegularHomMDendriformAlgebra`)**: `B` induces a compatible
multiplicative `RegularHomMDendriformAlgebra R A` on `P`. -/
noncomputable def toRegularHomMDendriformAlgebra (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) : RegularHomMDendriformAlgebra R A :=
  have htw : (B.toHomMDendriformAlgebra hm).twist = P.twistEquiv.toLinearMap :=
    HomPreMalcevOOperator.compatibleOfEquiv_twist (P.coadjointRep hm) B.invDualEquiv
      (B.isOOperator_invDualEquiv hm)
  { lt := (B.toHomMDendriformAlgebra hm).lt
    rt := (B.toHomMDendriformAlgebra hm).rt
    twistEquiv := P.twistEquiv
    dend1 := fun x y z t ↦ by rw [← htw]; exact (B.toHomMDendriformAlgebra hm).dend1 x y z t
    dend2 := fun x y z t ↦ by rw [← htw]; exact (B.toHomMDendriformAlgebra hm).dend2 x y z t
    dend3 := fun x y z t ↦ by rw [← htw]; exact (B.toHomMDendriformAlgebra hm).dend3 x y z t
    dend4 := fun x y z t ↦ by rw [← htw]; exact (B.toHomMDendriformAlgebra hm).dend4 x y z t }

@[simp, grind =] theorem toRegularHomMDendriformAlgebra_toHomMDendriformAlgebra
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (B : HomPreMalcevHessian P) :
    (B.toRegularHomMDendriformAlgebra hm).toHomMDendriformAlgebra =
      B.toHomMDendriformAlgebra hm := by
  apply HomMDendriformAlgebra.ext
  · rfl
  · rfl
  · exact (HomPreMalcevOOperator.compatibleOfEquiv_twist (P.coadjointRep hm) B.invDualEquiv
      (B.isOOperator_invDualEquiv hm)).symm

@[simp, grind =] theorem toRegularHomMDendriformAlgebra_lt_apply
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (B : HomPreMalcevHessian P) (x y : A) :
    (B.toRegularHomMDendriformAlgebra hm).lt x y =
      B.invDualEquiv ((P.coadjointRep hm).ℓ x (B.dualEquiv y)) := by
  change (HomPreMalcevOOperator.compatibleOfEquiv (P.coadjointRep hm) B.invDualEquiv
    (B.isOOperator_invDualEquiv hm)).lt x y = _
  rw [HomPreMalcevOOperator.compatibleOfEquiv_lt_apply]
  rfl

@[simp, grind =] theorem toRegularHomMDendriformAlgebra_rt_apply
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (B : HomPreMalcevHessian P) (x y : A) :
    (B.toRegularHomMDendriformAlgebra hm).rt x y =
      B.invDualEquiv ((P.coadjointRep hm).r y (B.dualEquiv x)) := by
  change (HomPreMalcevOOperator.compatibleOfEquiv (P.coadjointRep hm) B.invDualEquiv
    (B.isOOperator_invDualEquiv hm)).rt x y = _
  rw [HomPreMalcevOOperator.compatibleOfEquiv_rt_apply]
  rfl

@[simp, grind =] theorem toRegularHomMDendriformAlgebra_twistEquiv
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (B : HomPreMalcevHessian P) :
    (B.toRegularHomMDendriformAlgebra hm).twistEquiv = P.twistEquiv := by rfl

/-- Compatibility of `B.toHomMDendriformAlgebra hm` with `P.toHomPreMalcevAlgebra`. -/
theorem toHomMDendriformAlgebra_isCompatible (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) :
    (B.toHomMDendriformAlgebra hm).IsCompatible P.toHomPreMalcevAlgebra :=
  HomPreMalcevOOperator.compatibleOfEquiv_isCompatible (P.coadjointRep hm) B.invDualEquiv
    (B.isOOperator_invDualEquiv hm)

/-- Multiplicativity of `B.toHomMDendriformAlgebra hm`. -/
theorem toHomMDendriformAlgebra_isMultiplicative
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (B : HomPreMalcevHessian P) :
    (B.toHomMDendriformAlgebra hm).IsMultiplicative :=
  HomPreMalcevOOperator.compatibleOfEquiv_isMultiplicative (P.coadjointRep hm) B.invDualEquiv
    (B.isOOperator_invDualEquiv hm)

/-- Compatibility of `B.toRegularHomMDendriformAlgebra hm` with `P.toHomPreMalcevAlgebra`. -/
theorem toRegularHomMDendriformAlgebra_isCompatible
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (B : HomPreMalcevHessian P) :
    (B.toRegularHomMDendriformAlgebra hm).toHomMDendriformAlgebra.IsCompatible
      P.toHomPreMalcevAlgebra := by
  rw [B.toRegularHomMDendriformAlgebra_toHomMDendriformAlgebra]
  exact B.toHomMDendriformAlgebra_isCompatible hm

/-- Multiplicativity of `B.toRegularHomMDendriformAlgebra hm`. -/
theorem toRegularHomMDendriformAlgebra_isMultiplicative
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (B : HomPreMalcevHessian P) :
    (B.toRegularHomMDendriformAlgebra hm).toHomMDendriformAlgebra.IsMultiplicative := by
  rw [B.toRegularHomMDendriformAlgebra_toHomMDendriformAlgebra]
  exact B.toHomMDendriformAlgebra_isMultiplicative hm

/-- **Equation `(4.13)` (right product)**: `B(x ▶ y, α(z)) = B(α(x), z · y)` for all `x, y, z :
A`. -/
theorem form_rt_twist (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) (x y z : A) :
    B.form ((B.toRegularHomMDendriformAlgebra hm).rt x y) (P.twistEquiv z) =
      B.form (P.twistEquiv x) (P.mul z y) := by
  rw [toRegularHomMDendriformAlgebra_rt_apply, B.form_invDualEquiv,
    P.coadjointRep_r_apply_twist hm, B.dualEquiv_apply, ← B.form_twist_left]

/-- **Equation `(4.13)` (left product)**: `B(x ◀ y, α(z)) = -B(α(y), [x, z])` for all `x, y, z :
A`. -/
theorem form_lt_twist (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) (x y z : A) :
    B.form ((B.toRegularHomMDendriformAlgebra hm).lt x y) (P.twistEquiv z) =
      -B.form (P.twistEquiv y) (P.toHomPreMalcevAlgebra.commutator x z) := by
  rw [toRegularHomMDendriformAlgebra_lt_apply, B.form_invDualEquiv,
    P.coadjointRep_ℓ_apply_twist hm, B.dualEquiv_apply, ← B.form_twist_left]

/-- **Uniqueness of `(4.13)` (`rt`)**: any bilinear operation `rt'` satisfying
`B(rt' x y, α(z)) = B(α(x), z · y)` equals `(B.toRegularHomMDendriformAlgebra hm).rt`. -/
theorem eq_rt_of_form_eq (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) (rt' : A →ₗ[R] A →ₗ[R] A)
    (h : ∀ x y z : A, B.form (rt' x y) (P.twistEquiv z) = B.form (P.twistEquiv x) (P.mul z y)) :
    rt' = (B.toRegularHomMDendriformAlgebra hm).rt := by
  ext x y
  apply B.eq_of_forall_form_twist_eq
  intro z
  rw [h x y z, B.form_rt_twist hm x y z]

/-- **Uniqueness of `(4.13)` (`lt`)**: any bilinear operation `lt'` satisfying
`B(lt' x y, α(z)) = -B(α(y), [x, z])` equals `(B.toRegularHomMDendriformAlgebra hm).lt`. -/
theorem eq_lt_of_form_eq (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) (lt' : A →ₗ[R] A →ₗ[R] A)
    (h : ∀ x y z : A,
      B.form (lt' x y) (P.twistEquiv z) = -B.form (P.twistEquiv y)
        (P.toHomPreMalcevAlgebra.commutator x z)) :
    lt' = (B.toRegularHomMDendriformAlgebra hm).lt := by
  ext x y
  apply B.eq_of_forall_form_twist_eq
  intro z
  rw [h x y z, B.form_lt_twist hm x y z]

/-- **Uniqueness of the Hessian-induced Hom-M-dendriform algebra**: any `HomMDendriformAlgebra`
`D` with `D.twist = P.twistEquiv.toLinearMap` satisfying both equations `(4.13)` equals
`B.toHomMDendriformAlgebra hm`. -/
theorem unique_of_form_eq (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)
    (B : HomPreMalcevHessian P) (D : HomMDendriformAlgebra R A)
    (htw : D.twist = P.twistEquiv.toLinearMap)
    (hrt : ∀ x y z : A,
      B.form (D.rt x y) (P.twistEquiv z) = B.form (P.twistEquiv x) (P.mul z y))
    (hlt : ∀ x y z : A,
      B.form (D.lt x y) (P.twistEquiv z) =
        -B.form (P.twistEquiv y) (P.toHomPreMalcevAlgebra.commutator x z)) :
    D = B.toHomMDendriformAlgebra hm := by
  have hlt_eq : D.lt = (B.toRegularHomMDendriformAlgebra hm).lt := B.eq_lt_of_form_eq hm D.lt hlt
  have hrt_eq : D.rt = (B.toRegularHomMDendriformAlgebra hm).rt := B.eq_rt_of_form_eq hm D.rt hrt
  have htw_eq : (B.toHomMDendriformAlgebra hm).twist = P.twistEquiv.toLinearMap :=
    HomPreMalcevOOperator.compatibleOfEquiv_twist (P.coadjointRep hm) B.invDualEquiv
      (B.isOOperator_invDualEquiv hm)
  ext x y
  · exact LinearMap.congr_fun (LinearMap.congr_fun hlt_eq x) y
  · exact LinearMap.congr_fun (LinearMap.congr_fun hrt_eq x) y
  · rw [htw, htw_eq]

end HomPreMalcevHessian

end HessianStructures

/-! ### 4. Concrete Finite-Dimensional Witness Over `ℚ` for Proposition 4.5 -/

section HessianWitness

/-- Concrete 2-dimensional non-abelian multiplicative `RegularHomPreMalcevAlgebra` over `ℚ` with
`x · y = (-2 * x₀ * y₀, x₀ * y₁ + 2 * x₁ * y₀)` and involution `α(x₀, x₁) = (x₀, -x₁)`. -/
def hessianWitnessPreMalcev : RegularHomPreMalcevAlgebra ℚ (Fin 2 → ℚ) where
  mul :=
    { toFun x :=
        { toFun y := ![-2 * x 0 * y 0, x 0 * y 1 + 2 * x 1 * y 0]
          map_add' y₁ y₂ := by ext i; fin_cases i <;> simp <;> ring
          map_smul' c y := by ext i; fin_cases i <;> simp <;> ring }
      map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' c x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  twistEquiv :=
    { toFun x := ![x 0, -x 1]
      invFun x := ![x 0, -x 1]
      left_inv x := by ext i; fin_cases i <;> simp
      right_inv x := by ext i; fin_cases i <;> simp
      map_add' x y := by ext i; fin_cases i <;> simp; ring
      map_smul' c x := by ext i; fin_cases i <;> simp }
  hom_pre_malcev x y z t := by
    ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem hessianWitnessPreMalcev_mul_zero (x y : Fin 2 → ℚ) :
    hessianWitnessPreMalcev.mul x y 0 = -2 * x 0 * y 0 := by rfl

@[simp, grind =] theorem hessianWitnessPreMalcev_mul_one (x y : Fin 2 → ℚ) :
    hessianWitnessPreMalcev.mul x y 1 = x 0 * y 1 + 2 * x 1 * y 0 := by rfl

@[simp, grind =] theorem hessianWitnessPreMalcev_twist_zero (x : Fin 2 → ℚ) :
    hessianWitnessPreMalcev.twistEquiv x 0 = x 0 := by rfl

@[simp, grind =] theorem hessianWitnessPreMalcev_twist_one (x : Fin 2 → ℚ) :
    hessianWitnessPreMalcev.twistEquiv x 1 = -x 1 := by rfl

/-- Multiplicativity of `hessianWitnessPreMalcev` (`α(x · y) = α(x) · α(y)`). -/
theorem hessianWitnessPreMalcev_isMultiplicative :
    hessianWitnessPreMalcev.toHomPreMalcevAlgebra.IsMultiplicative := by
  intro x y
  change hessianWitnessPreMalcev.twistEquiv (hessianWitnessPreMalcev.mul x y) =
    hessianWitnessPreMalcev.mul (hessianWitnessPreMalcev.twistEquiv x)
      (hessianWitnessPreMalcev.twistEquiv y)
  ext i; fin_cases i <;> simp
  ring

/-- `hessianWitnessPreMalcev` is non-abelian (`[e₀, e₁] = -e₁ ≠ 0`). -/
theorem hessianWitnessPreMalcev_nonabelian :
    hessianWitnessPreMalcev.toHomPreMalcevAlgebra.commutator (Pi.single 0 1) (Pi.single 1 1) ≠
      0 := by
  intro h
  have h1 : (hessianWitnessPreMalcev.mul (Pi.single 0 1) (Pi.single 1 1) -
      hessianWitnessPreMalcev.mul (Pi.single 1 1) (Pi.single 0 1)) 1 = 0 := congrFun h 1
  simp at h1
  norm_num at h1

/-- Standard Euclidean bilinear form `B(x, y) = x₀ * y₀ + x₁ * y₁` on `Fin 2 → ℚ`. -/
def hessianWitnessForm : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ where
  toFun x :=
    { toFun y := x 0 * y 0 + x 1 * y 1
      map_add' y₁ y₂ := by simp; ring
      map_smul' c y := by simp; ring }
  map_add' x₁ x₂ := by ext y; simp; ring
  map_smul' c x := by ext y; simp; ring

@[simp, grind =] theorem hessianWitnessForm_apply (x y : Fin 2 → ℚ) :
    hessianWitnessForm x y = x 0 * y 0 + x 1 * y 1 := by rfl

/-- Bundled `HomPreMalcevHessian` on `hessianWitnessPreMalcev` constructed via
`HomPreMalcevHessian.ofSeparatingLeft`. -/
noncomputable def hessianWitness : HomPreMalcevHessian hessianWitnessPreMalcev :=
  HomPreMalcevHessian.ofSeparatingLeft hessianWitnessPreMalcev hessianWitnessForm
    (fun x y ↦ by simp; ring)
    (fun x hx ↦ by
      ext i; fin_cases i
      · simpa using hx (Pi.single 0 1)
      · simpa using hx (Pi.single 1 1))
    (fun x y ↦ by simp)
    (fun x y z ↦ by simp; ring)

@[simp, grind =] theorem hessianWitness_form :
    hessianWitness.form = hessianWitnessForm := by rfl

/-- Explicit non-triviality of Proposition 4.5 on `hessianWitness`: the induced regular
Hom-M-dendriform algebra `D` over `ℚ` satisfies `D.lt ≠ 0`, `D.rt ≠ 0`, compatibility,
multiplicativity, and `(4.13)` (while `nonMultRegularPreMalcev_fails_coadjoint_comm_twist` shows
why multiplicativity is required for `coadjointRep`). -/
theorem hessianWitness_dendriform_nontrivial :
    let D := hessianWitness.toRegularHomMDendriformAlgebra
      hessianWitnessPreMalcev_isMultiplicative
    D.lt ≠ 0 ∧ D.rt ≠ 0 ∧
      D.toHomMDendriformAlgebra.IsCompatible hessianWitnessPreMalcev.toHomPreMalcevAlgebra ∧
      D.toHomMDendriformAlgebra.IsMultiplicative ∧
      (∀ x y z : Fin 2 → ℚ,
        hessianWitness.form (D.rt x y) (hessianWitnessPreMalcev.twistEquiv z) =
          hessianWitness.form (hessianWitnessPreMalcev.twistEquiv x)
            (hessianWitnessPreMalcev.mul z y)) ∧
      (∀ x y z : Fin 2 → ℚ,
        hessianWitness.form (D.lt x y) (hessianWitnessPreMalcev.twistEquiv z) =
          -hessianWitness.form (hessianWitnessPreMalcev.twistEquiv y)
            (hessianWitnessPreMalcev.toHomPreMalcevAlgebra.commutator x z)) := by
  intro D
  refine ⟨fun h ↦ ?_, fun h ↦ ?_,
    hessianWitness.toRegularHomMDendriformAlgebra_isCompatible
      hessianWitnessPreMalcev_isMultiplicative,
    hessianWitness.toRegularHomMDendriformAlgebra_isMultiplicative
      hessianWitnessPreMalcev_isMultiplicative,
    hessianWitness.form_rt_twist hessianWitnessPreMalcev_isMultiplicative,
    hessianWitness.form_lt_twist hessianWitnessPreMalcev_isMultiplicative⟩
  · have hlt := hessianWitness.form_lt_twist hessianWitnessPreMalcev_isMultiplicative
      (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1)
    have hz : D.lt (Pi.single 0 1) (Pi.single 1 1) = 0 := by rw [h]; rfl
    rw [hz, map_zero, LinearMap.zero_apply] at hlt
    have hcomm : hessianWitnessPreMalcev.toHomPreMalcevAlgebra.commutator
        (Pi.single 0 1) (Pi.single 1 1) =
        hessianWitnessPreMalcev.mul (Pi.single 0 1) (Pi.single 1 1) -
          hessianWitnessPreMalcev.mul (Pi.single 1 1) (Pi.single 0 1) := rfl
    rw [hcomm] at hlt
    simp at hlt
    norm_num at hlt
  · have hrt := hessianWitness.form_rt_twist hessianWitnessPreMalcev_isMultiplicative
      (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)
    have hz : D.rt (Pi.single 0 1) (Pi.single 0 1) = 0 := by rw [h]; rfl
    rw [hz, map_zero, LinearMap.zero_apply] at hrt
    simp at hrt

end HessianWitness

end Papers.arxiv_2205_11002
