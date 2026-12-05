module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo and N. Martins-Ferreira,
"A refinement of ternary Boolean algebras", arXiv:2203.08012 (v1, 2022-03-15),
https://arxiv.org/abs/2203.08012. Original paper copyright (c) 2022 J. P. Fatelo and
N. Martins-Ferreira, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import PaperLib.Algebra.Nearring.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Concrete Characteristic-2 Rings and Unitary Right Near-Rings

Concrete finite non-Boolean algebraic structures illustrating the subvariety hierarchy of
ternary operations in J. P. Fatelo and N. Martins-Ferreira, *A refinement of ternary Boolean
algebras* (`arXiv:2203.08012v1`):

1. **Upper-triangular `2 × 2` binary matrix ring of order `8`**
   (`Papers.arxiv_2203_08012.upperTriBinMatSubring`): the subring
   `{M : Matrix (Fin 2) (Fin 2) (ZMod 2) | M 1 0 = 0}` of `2 × 2` matrices over `ZMod 2`, shown to
   have cardinality `8` (`Papers.arxiv_2203_08012.card_upperTriBinMatSubring`,
   `Papers.arxiv_2203_08012.natCard_upperTriBinMatSubring`), characteristic `2`
   (`Papers.arxiv_2203_08012.charP_upperTriBinMatSubring`,
   `Papers.arxiv_2203_08012.upperTriBinMat_add_self`),
   componentwise Boolean symmetric-difference addition
   (`Papers.arxiv_2203_08012.upperTriBinMatAddEquiv`),
   and non-commutative, non-idempotent multiplication
   (`Papers.arxiv_2203_08012.upperTriBinMat_mul_not_comm`,
   `Papers.arxiv_2203_08012.upperTriBinMat_mul_not_idem`).
2. **Four-element unitary Abelian zero-symmetric right near-ring of characteristic `2`**
   (`Papers.arxiv_2203_08012.FourElemNearring`): the explicit four-element carrier `{0, u, v, 1}`
   equipped with the Cayley tables from the paper, forming an Abelian characteristic-`2`
   zero-symmetric unitary right near-ring whose addition is isomorphic to componentwise Boolean
   symmetric difference on `Bool × Bool`
   (`Papers.arxiv_2203_08012.fourElemAddEquivBoolProd`), whose multiplication is
   neither commutative (`Papers.arxiv_2203_08012.fourElem_mul_not_comm`), idempotent
   (`Papers.arxiv_2203_08012.fourElem_mul_not_idem`), nor left-distributive
   (`Papers.arxiv_2203_08012.fourElem_not_left_distrib`,
   `Papers.arxiv_2203_08012.not_leftDistribClass_fourElemNearring`), and on which the ring ternary
   formula `q(x, y, z) = (1 + y) * x + y * z` (`Papers.arxiv_2203_08012.fourElemAltTernary`)
   violates middle ternary distributivity
   (`Papers.arxiv_2203_08012.fourElemAltTernary_not_distrib_mid`).
3. **Non-zero-symmetric unitary Abelian characteristic-`2` right near-ring of Boolean
   transformations** (`Papers.arxiv_2203_08012.BoolEndNearring`): the four-element transformation
   near-ring `Bool → Bool` under pointwise exclusive-or addition and function composition,
   establishing sharpness of the right zero-annihilation hypothesis `a * 0 = 0` via the
   constant-true map (`Papers.arxiv_2203_08012.boolEndConstOne`,
   `Papers.arxiv_2203_08012.boolEndConstOne_mul_zero_ne_zero`).

## Main declarations

- `Papers.arxiv_2203_08012.upperTriBinMatSubring`,
  `Papers.arxiv_2203_08012.upperTriBinMatSubring_def`,
  `Papers.arxiv_2203_08012.mem_upperTriBinMatSubring_iff`: subring of `2 × 2` upper-triangular
  matrices over `ZMod 2`.
- `Papers.arxiv_2203_08012.upperTriBinMatEquiv`,
  `Papers.arxiv_2203_08012.card_upperTriBinMatSubring`,
  `Papers.arxiv_2203_08012.natCard_upperTriBinMatSubring`: coordinate bijection with
  `ZMod 2 × ZMod 2 × ZMod 2` and order-`8` cardinality theorems.
- `Papers.arxiv_2203_08012.charP_upperTriBinMatSubring`,
  `Papers.arxiv_2203_08012.upperTriBinMat_add_self`,
  `Papers.arxiv_2203_08012.upperTriBinMatAddEquiv`: characteristic-`2` structure and additive
  isomorphism with `Bool × Bool × Bool`.
- `Papers.arxiv_2203_08012.upperTriE00`, `Papers.arxiv_2203_08012.upperTriE01`,
  `Papers.arxiv_2203_08012.upperTriE11`,
  `Papers.arxiv_2203_08012.upperTriE00_add_upperTriE11`,
  `Papers.arxiv_2203_08012.upperTriBinMat_mul_not_comm`,
  `Papers.arxiv_2203_08012.exists_mul_ne_comm_upperTriBinMat`,
  `Papers.arxiv_2203_08012.upperTriBinMat_mul_not_idem`,
  `Papers.arxiv_2203_08012.exists_mul_self_ne_upperTriBinMat`:
  matrix units and witnesses that multiplication is neither commutative nor idempotent.
- `Papers.arxiv_2203_08012.FourElemNearring`,
  `Papers.arxiv_2203_08012.fourElemEquivBoolProd`,
  `Papers.arxiv_2203_08012.card_fourElemNearring`,
  `Papers.arxiv_2203_08012.natCard_fourElemNearring`,
  `Papers.arxiv_2203_08012.fourElem_add_self`, `Papers.arxiv_2203_08012.fourElem_mul_zero`,
  `Papers.arxiv_2203_08012.fourElem_zero_mul`,
  `Papers.arxiv_2203_08012.fourElemAddEquivBoolProd`: four-element
  unitary Abelian zero-symmetric right near-ring of characteristic `2` and its Boolean
  symmetric-difference additive structure.
- `Papers.arxiv_2203_08012.fourElem_mul_not_comm`,
  `Papers.arxiv_2203_08012.exists_mul_ne_comm_fourElemNearring`,
  `Papers.arxiv_2203_08012.fourElem_mul_not_idem`,
  `Papers.arxiv_2203_08012.exists_mul_self_ne_fourElemNearring`,
  `Papers.arxiv_2203_08012.fourElem_not_left_distrib`,
  `Papers.arxiv_2203_08012.not_leftDistribClass_fourElemNearring`,
  `Papers.arxiv_2203_08012.exists_not_left_distrib_fourElemNearring`,
  `Papers.arxiv_2203_08012.fourElemAltTernary`,
  `Papers.arxiv_2203_08012.fourElemAltTernary_def`,
  `Papers.arxiv_2203_08012.fourElemAltTernary_not_distrib_mid`: non-commutativity,
  non-idempotence, failure of left distributivity, and failure of middle ternary distributivity
  for `q(x, y, z) = (1 + y) * x + y * z` on `FourElemNearring`.
- `Papers.arxiv_2203_08012.BoolEndNearring`, `Papers.arxiv_2203_08012.boolEndEquiv`,
  `Papers.arxiv_2203_08012.boolEndAddEquiv`, `Papers.arxiv_2203_08012.card_boolEndNearring`,
  `Papers.arxiv_2203_08012.natCard_boolEndNearring`,
  `Papers.arxiv_2203_08012.boolEnd_add_self`,
  `Papers.arxiv_2203_08012.boolEndConstOne`,
  `Papers.arxiv_2203_08012.boolEndConstOne_mul_zero_ne_zero`,
  `Papers.arxiv_2203_08012.exists_mul_zero_ne_zero_boolEndNearring`: non-zero-symmetric unitary
  Abelian characteristic-`2` right near-ring on `Bool → Bool` witnessing `f * 0 ≠ 0`.

## Source correspondence

- `main.tex` (`arXiv:2203.08012v1`):
  - Example following  (line 182, upper-triangular `2 × 2` binary matrices of
    order `8` with Boolean symmetric-difference addition):
    `Papers.arxiv_2203_08012.upperTriBinMatSubring`,
    `Papers.arxiv_2203_08012.upperTriBinMatEquiv`,
    `Papers.arxiv_2203_08012.card_upperTriBinMatSubring`,
    `Papers.arxiv_2203_08012.natCard_upperTriBinMatSubring`,
    `Papers.arxiv_2203_08012.charP_upperTriBinMatSubring`,
    `Papers.arxiv_2203_08012.upperTriBinMat_add_self`,
    `Papers.arxiv_2203_08012.upperTriBinMatAddEquiv`, `Papers.arxiv_2203_08012.upperTriE00`,
    `Papers.arxiv_2203_08012.upperTriE01`, `Papers.arxiv_2203_08012.upperTriE11`,
    `Papers.arxiv_2203_08012.upperTriBinMat_mul_not_comm`,
    `Papers.arxiv_2203_08012.exists_mul_ne_comm_upperTriBinMat`,
    `Papers.arxiv_2203_08012.upperTriBinMat_mul_not_idem`,
    `Papers.arxiv_2203_08012.exists_mul_self_ne_upperTriBinMat`.
  - Example and Cayley tables following  (lines 201–229, four-element unitary
    right near-ring of characteristic `2`, Boolean symmetric-difference addition, non-commutative
    and non-idempotent multiplication, and failure of middle distributivity for `(1 + y)x + yz`):
    `Papers.arxiv_2203_08012.FourElemNearring`,
    `Papers.arxiv_2203_08012.card_fourElemNearring`,
    `Papers.arxiv_2203_08012.natCard_fourElemNearring`,
    `Papers.arxiv_2203_08012.fourElem_add_self`,
    `Papers.arxiv_2203_08012.fourElem_mul_zero`, `Papers.arxiv_2203_08012.fourElem_zero_mul`,
    `Papers.arxiv_2203_08012.fourElemAddEquivBoolProd`,
    `Papers.arxiv_2203_08012.fourElem_mul_not_comm`,
    `Papers.arxiv_2203_08012.exists_mul_ne_comm_fourElemNearring`,
    `Papers.arxiv_2203_08012.fourElem_mul_not_idem`,
    `Papers.arxiv_2203_08012.exists_mul_self_ne_fourElemNearring`,
    `Papers.arxiv_2203_08012.fourElem_not_left_distrib`,
    `Papers.arxiv_2203_08012.not_leftDistribClass_fourElemNearring`,
    `Papers.arxiv_2203_08012.exists_not_left_distrib_fourElemNearring`,
    `Papers.arxiv_2203_08012.fourElemAltTernary`,
    `Papers.arxiv_2203_08012.fourElemAltTernary_not_distrib_mid`.
  - Hypothesis sharpness for `a · 0 = 0` in  (line 156):
    `Papers.arxiv_2203_08012.BoolEndNearring`, `Papers.arxiv_2203_08012.boolEndEquiv`,
    `Papers.arxiv_2203_08012.card_boolEndNearring`,
    `Papers.arxiv_2203_08012.natCard_boolEndNearring`,
    `Papers.arxiv_2203_08012.boolEnd_add_self`, `Papers.arxiv_2203_08012.boolEndConstOne`,
    `Papers.arxiv_2203_08012.boolEndConstOne_mul_zero_ne_zero`,
    `Papers.arxiv_2203_08012.exists_mul_zero_ne_zero_boolEndNearring`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08012

/-! ### Upper-triangular `2 × 2` binary matrix ring of order `8` -/

section UpperTriangularBinaryMatrices

/-- The subring of `2 × 2` upper-triangular matrices over `ZMod 2`, consisting of all matrices `M`
whose lower-left entry `M 1 0` vanishes. -/
def upperTriBinMatSubring : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases j with ⟨_ | _ | j, hj⟩
    · exact (congrArg (· * B 0 0) hA).trans (zero_mul _)
    · exact (congrArg (A 1 1 * ·) hB).trans (mul_zero _)
    · omega
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0
    decide
  add_mem' {A B} hA hB := by
    change (A + B) 1 0 = 0
    change A 1 0 = 0 at hA
    change B 1 0 = 0 at hB
    rw [Matrix.add_apply, hA, hB, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by
    change (-A) 1 0 = 0
    change A 1 0 = 0 at hA
    rw [Matrix.neg_apply, hA, neg_zero]

/-- Explicit carrier formula for `upperTriBinMatSubring`. -/
theorem upperTriBinMatSubring_def :
    upperTriBinMatSubring.carrier = {M : Matrix (Fin 2) (Fin 2) (ZMod 2) | M 1 0 = 0} :=
  rfl

/-- A `2 × 2` matrix over `ZMod 2` belongs to `upperTriBinMatSubring` if and only if its `(1, 0)`
entry is `0`. -/
@[simp, grind =]
theorem mem_upperTriBinMatSubring_iff {M : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    M ∈ upperTriBinMatSubring ↔ M 1 0 = 0 :=
  Iff.rfl

/-- The `(1, 0)` entry of every matrix in `upperTriBinMatSubring` is `0`. -/
@[simp, grind =]
theorem upperTriBinMatSubring_coe_one_zero (M : upperTriBinMatSubring) :
    (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 :=
  M.2

/-- Explicit coordinate bijection between `upperTriBinMatSubring` and
`ZMod 2 × ZMod 2 × ZMod 2`, extracting the upper-triangular entries `(M 0 0, M 0 1, M 1 1)`. -/
def upperTriBinMatEquiv : upperTriBinMatSubring ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun M := (M.1 0 0, M.1 0 1, M.1 1 1)
  invFun t :=
    ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then t.1 else t.2.1)
      else (if j = 0 then 0 else t.2.2), rfl⟩
  left_inv M := by
    ext i j
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
    · rfl
    · rfl
    · omega
    · exact M.2.symm
    · rfl
    · omega
    · omega
    · omega
    · omega
  right_inv _ := rfl

/-- Explicit formula for the forward map of `upperTriBinMatEquiv`. -/
theorem upperTriBinMatEquiv_def (M : upperTriBinMatSubring) :
    upperTriBinMatEquiv M = (M.1 0 0, M.1 0 1, M.1 1 1) :=
  rfl

/-- Applying `upperTriBinMatEquiv` extracts `(M.1 0 0, M.1 0 1, M.1 1 1)`. -/
@[simp, grind =]
theorem upperTriBinMatEquiv_apply (M : upperTriBinMatSubring) :
    upperTriBinMatEquiv M = (M.1 0 0, M.1 0 1, M.1 1 1) :=
  rfl

/-- The `(0, 0)` entry of `upperTriBinMatEquiv.symm t` is `t.1`. -/
@[simp, grind =]
theorem upperTriBinMatEquiv_symm_coe_zero_zero (t : ZMod 2 × ZMod 2 × ZMod 2) :
    (upperTriBinMatEquiv.symm t : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = t.1 :=
  rfl

/-- The `(0, 1)` entry of `upperTriBinMatEquiv.symm t` is `t.2.1`. -/
@[simp, grind =]
theorem upperTriBinMatEquiv_symm_coe_zero_one (t : ZMod 2 × ZMod 2 × ZMod 2) :
    (upperTriBinMatEquiv.symm t : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = t.2.1 :=
  rfl

/-- The `(1, 1)` entry of `upperTriBinMatEquiv.symm t` is `t.2.2`. -/
@[simp, grind =]
theorem upperTriBinMatEquiv_symm_coe_one_one (t : ZMod 2 × ZMod 2 × ZMod 2) :
    (upperTriBinMatEquiv.symm t : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = t.2.2 :=
  rfl

/-- Finite-type structure on `upperTriBinMatSubring` induced by `upperTriBinMatEquiv`. -/
instance instFintypeUpperTriBinMatSubring : Fintype upperTriBinMatSubring :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) upperTriBinMatEquiv.symm

/-- The subring `upperTriBinMatSubring` of upper-triangular `2 × 2` binary matrices has
cardinality `8`. -/
theorem card_upperTriBinMatSubring : Fintype.card upperTriBinMatSubring = 8 := by
  rw [Fintype.card_congr upperTriBinMatEquiv]
  decide

/-- The natural cardinality `Nat.card upperTriBinMatSubring` equals `8`. -/
theorem natCard_upperTriBinMatSubring : Nat.card upperTriBinMatSubring = 8 := by
  rw [Nat.card_eq_fintype_card, card_upperTriBinMatSubring]

/-- Every element of `upperTriBinMatSubring` satisfies `M + M = 0`. -/
@[simp, grind =]
theorem upperTriBinMat_add_self (M : upperTriBinMatSubring) : M + M = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (M.1 i j)

/-- The upper-triangular `2 × 2` binary matrix ring `upperTriBinMatSubring` has characteristic
`2`. -/
theorem charP_upperTriBinMatSubring : CharP upperTriBinMatSubring 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero ?_ ?_
  · intro h
    have h00 : ((1 : upperTriBinMatSubring) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 =
        ((0 : upperTriBinMatSubring) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 := by
      rw [h]
    exact absurd h00 (by decide)
  · exact (one_add_one_eq_two (R := upperTriBinMatSubring)).symm.trans (upperTriBinMat_add_self 1)

/-- Characteristic-`2` instance on `upperTriBinMatSubring`. -/
instance instCharPUpperTriBinMatSubring : CharP upperTriBinMatSubring 2 :=
  charP_upperTriBinMatSubring

/-- Additive isomorphism between `upperTriBinMatSubring` and `Bool × Bool × Bool` equipped with
componentwise Boolean symmetric difference (`xor`). -/
def upperTriBinMatAddEquiv : upperTriBinMatSubring ≃+ Bool × Bool × Bool where
  toFun M := (decide (M.1 0 0 = 1), decide (M.1 0 1 = 1), decide (M.1 1 1 = 1))
  invFun b :=
    upperTriBinMatEquiv.symm
      (if b.1 then 1 else 0, if b.2.1 then 1 else 0, if b.2.2 then 1 else 0)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

/-- Explicit coordinate formula for `upperTriBinMatAddEquiv`. -/
theorem upperTriBinMatAddEquiv_def (M : upperTriBinMatSubring) :
    upperTriBinMatAddEquiv M =
      (decide (M.1 0 0 = 1), decide (M.1 0 1 = 1), decide (M.1 1 1 = 1)) :=
  rfl

/-- Applying `upperTriBinMatAddEquiv` tests whether each upper-triangular entry equals `1`. -/
@[simp, grind =]
theorem upperTriBinMatAddEquiv_apply (M : upperTriBinMatSubring) :
    upperTriBinMatAddEquiv M =
      (decide (M.1 0 0 = 1), decide (M.1 0 1 = 1), decide (M.1 1 1 = 1)) :=
  rfl

/-- Applying `upperTriBinMatAddEquiv.symm` reconstructs an upper-triangular binary matrix from its
three Boolean entries. -/
@[simp, grind =]
theorem upperTriBinMatAddEquiv_symm_apply (b : Bool × Bool × Bool) :
    upperTriBinMatAddEquiv.symm b =
      upperTriBinMatEquiv.symm
        (if b.1 then 1 else 0, if b.2.1 then 1 else 0, if b.2.2 then 1 else 0) :=
  rfl

/-- The upper-left matrix unit `E₀₀` in `upperTriBinMatSubring`. -/
def upperTriE00 : upperTriBinMatSubring :=
  upperTriBinMatEquiv.symm (1, 0, 0)

/-- Explicit definition of `upperTriE00` via `upperTriBinMatEquiv.symm`. -/
theorem upperTriE00_def : upperTriE00 = upperTriBinMatEquiv.symm (1, 0, 0) :=
  rfl

/-- The strictly upper-triangular matrix unit `E₀₁` in `upperTriBinMatSubring`. -/
def upperTriE01 : upperTriBinMatSubring :=
  upperTriBinMatEquiv.symm (0, 1, 0)

/-- Explicit definition of `upperTriE01` via `upperTriBinMatEquiv.symm`. -/
theorem upperTriE01_def : upperTriE01 = upperTriBinMatEquiv.symm (0, 1, 0) :=
  rfl

/-- The lower-right matrix unit `E₁₁` in `upperTriBinMatSubring`. -/
def upperTriE11 : upperTriBinMatSubring :=
  upperTriBinMatEquiv.symm (0, 0, 1)

/-- Explicit definition of `upperTriE11` via `upperTriBinMatEquiv.symm`. -/
theorem upperTriE11_def : upperTriE11 = upperTriBinMatEquiv.symm (0, 0, 1) :=
  rfl

/-- The diagonal matrix units `upperTriE00` and `upperTriE11` sum to `1` in
`upperTriBinMatSubring`. -/
theorem upperTriE00_add_upperTriE11 : upperTriE00 + upperTriE11 = 1 := by
  decide

/-- Multiplication in `upperTriBinMatSubring` is non-commutative:
`upperTriE00 * upperTriE01 ≠ upperTriE01 * upperTriE00`. -/
theorem upperTriBinMat_mul_not_comm :
    upperTriE00 * upperTriE01 ≠ upperTriE01 * upperTriE00 := by
  decide

/-- There exist two elements of `upperTriBinMatSubring` that do not commute under
multiplication. -/
theorem exists_mul_ne_comm_upperTriBinMat :
    ∃ A B : upperTriBinMatSubring, A * B ≠ B * A :=
  ⟨upperTriE00, upperTriE01, upperTriBinMat_mul_not_comm⟩

/-- Multiplication in `upperTriBinMatSubring` is not idempotent:
`upperTriE01 * upperTriE01 ≠ upperTriE01`. -/
theorem upperTriBinMat_mul_not_idem :
    upperTriE01 * upperTriE01 ≠ upperTriE01 := by
  decide

/-- There exists an element of `upperTriBinMatSubring` that is not multiplicatively idempotent. -/
theorem exists_mul_self_ne_upperTriBinMat :
    ∃ A : upperTriBinMatSubring, A * A ≠ A :=
  ⟨upperTriE01, upperTriBinMat_mul_not_idem⟩

end UpperTriangularBinaryMatrices

/-! ### Four-element unitary Abelian zero-symmetric right near-ring of characteristic `2` -/

section FourElementNearring

/-- Carrier of the four-element unitary Abelian zero-symmetric right near-ring `{0, u, v, 1}` of
characteristic `2`. -/
inductive FourElemNearring where
  /-- Additive identity and multiplicative absorbing element `0`. -/
  | zero
  /-- Non-idempotent nilpotent-square element `u` satisfying `u * u = 0` and `u * 1 = u`. -/
  | elU
  /-- Right-projecting element `v` satisfying `v * u = u`, `v * v = v`, and `v * 1 = v`. -/
  | elV
  /-- Multiplicative identity `1`. -/
  | one
  deriving DecidableEq, Repr

/-- Explicit bijection between `FourElemNearring` and `Bool × Bool`. -/
def fourElemEquivBoolProd : FourElemNearring ≃ Bool × Bool where
  toFun
    | .zero => (false, false)
    | .elU => (false, true)
    | .elV => (true, false)
    | .one => (true, true)
  invFun
    | (false, false) => .zero
    | (false, true) => .elU
    | (true, false) => .elV
    | (true, true) => .one
  left_inv a := by cases a <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- Finite-type structure on `FourElemNearring` induced by `fourElemEquivBoolProd`. -/
instance instFintypeFourElemNearring : Fintype FourElemNearring :=
  Fintype.ofEquiv (Bool × Bool) fourElemEquivBoolProd.symm

/-- The carrier `FourElemNearring` has exactly `4` elements. -/
theorem card_fourElemNearring : Fintype.card FourElemNearring = 4 := by
  rw [Fintype.card_congr fourElemEquivBoolProd]
  decide

/-- The natural cardinality `Nat.card FourElemNearring` equals `4`. -/
theorem natCard_fourElemNearring : Nat.card FourElemNearring = 4 := by
  rw [Nat.card_eq_fintype_card, card_fourElemNearring]

/-- `FourElemNearring` has at least two distinct elements. -/
instance instNontrivialFourElemNearring : Nontrivial FourElemNearring :=
  ⟨⟨.zero, .one, by decide⟩⟩

/-- Additive zero `0` on `FourElemNearring` given by `FourElemNearring.zero`. -/
instance instZeroFourElemNearring : Zero FourElemNearring where
  zero := .zero

/-- Multiplicative identity `1` on `FourElemNearring` given by `FourElemNearring.one`. -/
instance instOneFourElemNearring : One FourElemNearring where
  one := .one

/-- Negation on `FourElemNearring` is the identity map in characteristic `2`. -/
instance instNegFourElemNearring : Neg FourElemNearring where
  neg a := a

/-- Addition on `FourElemNearring` defined by the Klein four-group Cayley table on
`{0, u, v, 1}`. -/
instance instAddFourElemNearring : Add FourElemNearring where
  add
    | .zero, .zero => .zero
    | .zero, .elU => .elU
    | .zero, .elV => .elV
    | .zero, .one => .one
    | .elU, .zero => .elU
    | .elU, .elU => .zero
    | .elU, .elV => .one
    | .elU, .one => .elV
    | .elV, .zero => .elV
    | .elV, .elU => .one
    | .elV, .elV => .zero
    | .elV, .one => .elU
    | .one, .zero => .one
    | .one, .elU => .elV
    | .one, .elV => .elU
    | .one, .one => .zero

/-- Subtraction on `FourElemNearring` coincides with addition in characteristic `2`. -/
instance instSubFourElemNearring : Sub FourElemNearring where
  sub a b := a + b

/-- Multiplication on `FourElemNearring` defined by the explicit four-element right near-ring
Cayley table on `{0, u, v, 1}`. -/
instance instMulFourElemNearring : Mul FourElemNearring where
  mul
    | .zero, _ => .zero
    | .elU, .zero => .zero
    | .elU, .elU => .zero
    | .elU, .elV => .zero
    | .elU, .one => .elU
    | .elV, .zero => .zero
    | .elV, .elU => .elU
    | .elV, .elV => .elV
    | .elV, .one => .elV
    | .one, .zero => .zero
    | .one, .elU => .elU
    | .one, .elV => .elV
    | .one, .one => .one

/-- Commutative additive group structure on `FourElemNearring`. -/
instance instAddCommGroupFourElemNearring : AddCommGroup FourElemNearring where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg _ _ := rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Multiplicative monoid structure on `FourElemNearring` with identity `1`. -/
instance instMonoidFourElemNearring : Monoid FourElemNearring where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  npow := npowRec

/-- Right distributivity `(a + b) * c = a * c + b * c` on `FourElemNearring`. -/
instance instRightDistribClassFourElemNearring : RightDistribClass FourElemNearring where
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Right near-ring structure on `FourElemNearring`. -/
instance instNearringFourElemNearring : Nearring FourElemNearring where
  right_distrib := RightDistribClass.right_distrib

/-- Every element of `FourElemNearring` satisfies `a + a = 0`. -/
@[simp, grind =]
theorem fourElem_add_self (a : FourElemNearring) : a + a = 0 := by
  cases a <;> rfl

/-- Right multiplication by `0` annihilates every element of `FourElemNearring`: `a * 0 = 0`. -/
@[simp, grind =]
theorem fourElem_mul_zero (a : FourElemNearring) : a * 0 = 0 := by
  cases a <;> rfl

/-- Left multiplication by `0` annihilates every element of `FourElemNearring`: `0 * a = 0`. -/
@[simp, grind =]
theorem fourElem_zero_mul (a : FourElemNearring) : 0 * a = 0 :=
  rfl

/-- Additive isomorphism between `FourElemNearring` and `Bool × Bool`, witnessing that addition on
`FourElemNearring` is componentwise Boolean symmetric difference (`xor`). -/
def fourElemAddEquivBoolProd : FourElemNearring ≃+ Bool × Bool where
  toEquiv := fourElemEquivBoolProd
  map_add' a b := by cases a <;> cases b <;> rfl

/-- Explicit underlying equivalence of `fourElemAddEquivBoolProd`. -/
theorem fourElemAddEquivBoolProd_def :
    fourElemAddEquivBoolProd.toEquiv = fourElemEquivBoolProd :=
  rfl

/-- Applying `fourElemAddEquivBoolProd` agrees with `fourElemEquivBoolProd`. -/
@[simp, grind =]
theorem fourElemAddEquivBoolProd_apply (a : FourElemNearring) :
    fourElemAddEquivBoolProd a = fourElemEquivBoolProd a :=
  rfl

/-- Applying `fourElemAddEquivBoolProd.symm` agrees with `fourElemEquivBoolProd.symm`. -/
@[simp, grind =]
theorem fourElemAddEquivBoolProd_symm_apply (p : Bool × Bool) :
    fourElemAddEquivBoolProd.symm p = fourElemEquivBoolProd.symm p :=
  rfl

/-- Multiplication on `FourElemNearring` is non-commutative: `v * u ≠ u * v`. -/
theorem fourElem_mul_not_comm :
    (FourElemNearring.elV : FourElemNearring) * .elU ≠ .elU * .elV := by
  decide

/-- There exist two elements of `FourElemNearring` that do not commute under multiplication. -/
theorem exists_mul_ne_comm_fourElemNearring :
    ∃ a b : FourElemNearring, a * b ≠ b * a :=
  ⟨.elV, .elU, fourElem_mul_not_comm⟩

/-- Multiplication on `FourElemNearring` is not idempotent: `u * u ≠ u`. -/
theorem fourElem_mul_not_idem :
    (FourElemNearring.elU : FourElemNearring) * .elU ≠ .elU := by
  decide

/-- There exists an element of `FourElemNearring` that is not multiplicatively idempotent. -/
theorem exists_mul_self_ne_fourElemNearring :
    ∃ a : FourElemNearring, a * a ≠ a :=
  ⟨.elU, fourElem_mul_not_idem⟩

/-- Left distributivity fails on `FourElemNearring` at `(v, u, 1)`:
`v * (u + 1) ≠ v * u + v * 1`. -/
theorem fourElem_not_left_distrib :
    (FourElemNearring.elV : FourElemNearring) * (.elU + 1) ≠ .elV * .elU + .elV * 1 := by
  decide

/-- `FourElemNearring` does not satisfy `LeftDistribClass`. -/
theorem not_leftDistribClass_fourElemNearring : ¬ LeftDistribClass FourElemNearring :=
  fun h ↦ fourElem_not_left_distrib (h.left_distrib .elV .elU 1)

/-- There exist elements `a, b, c : FourElemNearring` such that `a * (b + c) ≠ a * b + a * c`. -/
theorem exists_not_left_distrib_fourElemNearring :
    ∃ a b c : FourElemNearring, a * (b + c) ≠ a * b + a * c :=
  ⟨.elV, .elU, 1, fourElem_not_left_distrib⟩

/-- The ring-style ternary operation `q(x, y, z) = (1 + y) * x + y * z` evaluated on
`FourElemNearring`. -/
def fourElemAltTernary (x y z : FourElemNearring) : FourElemNearring :=
  (1 + y) * x + y * z

/-- Explicit formula for `fourElemAltTernary`. -/
theorem fourElemAltTernary_def (x y z : FourElemNearring) :
    fourElemAltTernary x y z = (1 + y) * x + y * z :=
  rfl

/-- On `FourElemNearring`, the ternary formula `fourElemAltTernary x y z = (1 + y) * x + y * z`
fails middle ternary distributivity at `a = v`, `(b₁, b₂, b₃) = (0, u, u)`, and `c = 1`. -/
theorem fourElemAltTernary_not_distrib_mid :
    fourElemAltTernary .elV (fourElemAltTernary 0 .elU .elU) 1 ≠
      fourElemAltTernary (fourElemAltTernary .elV 0 1) .elU
        (fourElemAltTernary .elV .elU 1) := by
  decide

end FourElementNearring

/-! ### Non-zero-symmetric unitary Abelian characteristic-`2` right near-ring on `Bool → Bool` -/

section BoolEndomorphismNearring

/-- Carrier of all Boolean transformations `Bool → Bool`, forming a unitary Abelian
characteristic-`2` right near-ring under pointwise exclusive-or addition and function composition
that is not zero-symmetric (`f * 0 ≠ 0` for non-zero-preserving maps). -/
@[ext]
structure BoolEndNearring where
  /-- The underlying transformation `Bool → Bool`. -/
  toFun : Bool → Bool

/-- Explicit bijection between `BoolEndNearring` and `Bool → Bool`. -/
def boolEndEquiv : BoolEndNearring ≃ (Bool → Bool) where
  toFun := BoolEndNearring.toFun
  invFun := BoolEndNearring.mk
  left_inv f := by cases f; rfl
  right_inv _ := rfl

/-- Explicit formula for `boolEndEquiv`. -/
theorem boolEndEquiv_def :
    boolEndEquiv = ⟨BoolEndNearring.toFun, BoolEndNearring.mk,
      fun f ↦ by cases f; rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Applying `boolEndEquiv` extracts the underlying map `Bool → Bool`. -/
@[simp, grind =]
theorem boolEndEquiv_apply (f : BoolEndNearring) : boolEndEquiv f = f.toFun :=
  rfl

/-- Applying `boolEndEquiv.symm` wraps a function `Bool → Bool` into `BoolEndNearring`. -/
@[simp, grind =]
theorem boolEndEquiv_symm_apply (g : Bool → Bool) : boolEndEquiv.symm g = ⟨g⟩ :=
  rfl

/-- Decidable equality on `BoolEndNearring` induced via `boolEndEquiv`. -/
instance instDecidableEqBoolEndNearring : DecidableEq BoolEndNearring :=
  boolEndEquiv.decidableEq

/-- Finite-type structure on `BoolEndNearring` induced via `boolEndEquiv`. -/
instance instFintypeBoolEndNearring : Fintype BoolEndNearring :=
  Fintype.ofEquiv (Bool → Bool) boolEndEquiv.symm

/-- The transformation near-ring `BoolEndNearring` has cardinality `4`. -/
theorem card_boolEndNearring : Fintype.card BoolEndNearring = 4 := by
  rw [Fintype.card_congr boolEndEquiv]
  decide

/-- The natural cardinality `Nat.card BoolEndNearring` equals `4`. -/
theorem natCard_boolEndNearring : Nat.card BoolEndNearring = 4 := by
  rw [Nat.card_eq_fintype_card, card_boolEndNearring]

/-- Additive zero on `BoolEndNearring`: the constant `false` (`0 : Bool`) map. -/
instance instZeroBoolEndNearring : Zero BoolEndNearring where
  zero := ⟨fun _ ↦ 0⟩

/-- Multiplicative identity on `BoolEndNearring`: the identity map `id : Bool → Bool`. -/
instance instOneBoolEndNearring : One BoolEndNearring where
  one := ⟨id⟩

/-- Pointwise Boolean exclusive-or addition on `BoolEndNearring`. -/
instance instAddBoolEndNearring : Add BoolEndNearring where
  add f g := ⟨fun x ↦ f.toFun x + g.toFun x⟩

/-- Negation on `BoolEndNearring` is the identity map in characteristic `2`. -/
instance instNegBoolEndNearring : Neg BoolEndNearring where
  neg f := ⟨fun x ↦ -f.toFun x⟩

/-- Pointwise subtraction on `BoolEndNearring` coincides with pointwise addition. -/
instance instSubBoolEndNearring : Sub BoolEndNearring where
  sub f g := ⟨fun x ↦ f.toFun x - g.toFun x⟩

/-- Multiplication on `BoolEndNearring` given by function composition `(f * g)(x) = f(g(x))`. -/
instance instMulBoolEndNearring : Mul BoolEndNearring where
  mul f g := ⟨fun x ↦ f.toFun (g.toFun x)⟩

/-- Evaluating `0 : BoolEndNearring` at any `x : Bool` yields `0`. -/
@[simp, grind =]
theorem boolEnd_zero_toFun (x : Bool) : (0 : BoolEndNearring).toFun x = 0 :=
  rfl

/-- Evaluating `1 : BoolEndNearring` at any `x : Bool` yields `x`. -/
@[simp, grind =]
theorem boolEnd_one_toFun (x : Bool) : (1 : BoolEndNearring).toFun x = x :=
  rfl

/-- Evaluating `f + g` in `BoolEndNearring` at `x : Bool` yields `f.toFun x + g.toFun x`. -/
@[simp, grind =]
theorem boolEnd_add_toFun (f g : BoolEndNearring) (x : Bool) :
    (f + g).toFun x = f.toFun x + g.toFun x :=
  rfl

/-- Evaluating `-f` in `BoolEndNearring` at `x : Bool` yields `-f.toFun x`. -/
@[simp, grind =]
theorem boolEnd_neg_toFun (f : BoolEndNearring) (x : Bool) :
    (-f).toFun x = -f.toFun x :=
  rfl

/-- Evaluating `f - g` in `BoolEndNearring` at `x : Bool` yields `f.toFun x - g.toFun x`. -/
@[simp, grind =]
theorem boolEnd_sub_toFun (f g : BoolEndNearring) (x : Bool) :
    (f - g).toFun x = f.toFun x - g.toFun x :=
  rfl

/-- Evaluating `f * g` in `BoolEndNearring` at `x : Bool` yields `f.toFun (g.toFun x)`. -/
@[simp, grind =]
theorem boolEnd_mul_toFun (f g : BoolEndNearring) (x : Bool) :
    (f * g).toFun x = f.toFun (g.toFun x) :=
  rfl

/-- `BoolEndNearring` has at least two distinct elements. -/
instance instNontrivialBoolEndNearring : Nontrivial BoolEndNearring :=
  ⟨⟨0, 1, fun h ↦ by
    have h1 : (0 : BoolEndNearring).toFun true = (1 : BoolEndNearring).toFun true := by
      rw [h]
    exact Bool.false_ne_true h1⟩⟩

/-- Commutative additive group structure on `BoolEndNearring` under pointwise Boolean exclusive-or
addition. -/
instance instAddCommGroupBoolEndNearring : AddCommGroup BoolEndNearring where
  add_assoc f g h :=
    BoolEndNearring.ext <| funext fun x ↦ add_assoc (f.toFun x) (g.toFun x) (h.toFun x)
  zero_add f := BoolEndNearring.ext <| funext fun x ↦ zero_add (f.toFun x)
  add_zero f := BoolEndNearring.ext <| funext fun x ↦ add_zero (f.toFun x)
  neg_add_cancel f := BoolEndNearring.ext <| funext fun x ↦ neg_add_cancel (f.toFun x)
  sub_eq_add_neg f g :=
    BoolEndNearring.ext <| funext fun x ↦ sub_eq_add_neg (f.toFun x) (g.toFun x)
  add_comm f g := BoolEndNearring.ext <| funext fun x ↦ add_comm (f.toFun x) (g.toFun x)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Additive isomorphism between `BoolEndNearring` and `Bool → Bool` under pointwise Boolean
symmetric difference. -/
def boolEndAddEquiv : BoolEndNearring ≃+ (Bool → Bool) where
  toEquiv := boolEndEquiv
  map_add' _ _ := rfl

/-- Explicit underlying equivalence of `boolEndAddEquiv`. -/
theorem boolEndAddEquiv_def : boolEndAddEquiv.toEquiv = boolEndEquiv :=
  rfl

/-- Applying `boolEndAddEquiv` extracts the underlying map `Bool → Bool`. -/
@[simp, grind =]
theorem boolEndAddEquiv_apply (f : BoolEndNearring) : boolEndAddEquiv f = f.toFun :=
  rfl

/-- Applying `boolEndAddEquiv.symm` wraps `g : Bool → Bool` into `BoolEndNearring`. -/
@[simp, grind =]
theorem boolEndAddEquiv_symm_apply (g : Bool → Bool) : boolEndAddEquiv.symm g = ⟨g⟩ :=
  rfl

/-- Multiplicative monoid structure on `BoolEndNearring` under function composition with identity
`⟨id⟩`. -/
instance instMonoidBoolEndNearring : Monoid BoolEndNearring where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  npow := npowRec

/-- Right distributivity `(f + g) * h = f * h + g * h` on `BoolEndNearring`. -/
instance instRightDistribClassBoolEndNearring : RightDistribClass BoolEndNearring where
  right_distrib _ _ _ := rfl

/-- Right near-ring structure on `BoolEndNearring`. -/
instance instNearringBoolEndNearring : Nearring BoolEndNearring where
  right_distrib := RightDistribClass.right_distrib

/-- Every element of `BoolEndNearring` has additive order dividing `2`: `f + f = 0`. -/
@[simp, grind =]
theorem boolEnd_add_self (f : BoolEndNearring) : f + f = 0 :=
  BoolEndNearring.ext <| funext fun x ↦ BooleanRing.add_self (f.toFun x)

/-- The constant-true Boolean transformation `fun _ ↦ true` in `BoolEndNearring`. -/
def boolEndConstOne : BoolEndNearring :=
  ⟨fun _ ↦ true⟩

/-- Explicit definition of `boolEndConstOne`. -/
theorem boolEndConstOne_def : boolEndConstOne = ⟨fun _ ↦ true⟩ :=
  rfl

/-- Evaluating `boolEndConstOne` at any `x : Bool` yields `true`. -/
@[simp, grind =]
theorem boolEndConstOne_toFun (x : Bool) : boolEndConstOne.toFun x = true :=
  rfl

/-- Right multiplication by `0` does not annihilate `boolEndConstOne`:
`boolEndConstOne * 0 ≠ 0`. -/
theorem boolEndConstOne_mul_zero_ne_zero : boolEndConstOne * 0 ≠ 0 := by
  intro h
  have hf : (boolEndConstOne * 0).toFun false = (0 : BoolEndNearring).toFun false := by
    rw [h]
  exact Bool.noConfusion hf

/-- There exists an element `f : BoolEndNearring` satisfying `f * 0 ≠ 0`, witnessing that a
unitary Abelian characteristic-`2` right near-ring need not satisfy right zero-annihilation. -/
theorem exists_mul_zero_ne_zero_boolEndNearring : ∃ f : BoolEndNearring, f * 0 ≠ 0 :=
  ⟨boolEndConstOne, boolEndConstOne_mul_zero_ne_zero⟩

end BoolEndomorphismNearring

end Papers.arxiv_2203_08012
