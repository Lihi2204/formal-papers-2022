module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert

/-!
# Symmetric Circuits and Symmetric Functions (Sections 2.4 & 3)

This module formalizes:

* **Definition 1** (`Circuit`, and its multiset-wire generalization `MultiCircuit`): DAG circuits
  over a basis `B` with variables `X` and values `K`, together with evaluation semantics for any
  symmetric basis interpretation `B → Multiset K → K`, specialized to arithmetic circuits over a
  commutative semiring/field (`ArithBasis`, `arithInterp`).
* **Definition 2** (`IsSymmetricFun`): `G`-symmetric functions `F : (X → K) → L`.
* **Example 3**: symmetry of elementary symmetric polynomials (`elemSymmVal_isSymmetricFun`), and
  of matrix trace, determinant, and permanent under simultaneous `Sym_n` actions as well as
  `Alt_n × Alt_n`, `detSubgroup n`, and `Sym_n × Sym_n` actions.
* **Definition 4** (`Circuit.IsAut`, `MultiCircuit.IsAut`, `Circuit.IsRigid`,
  `MultiCircuit.IsRigid`): circuit automorphisms extending a permutation of variables, rigidity,
  and the **Rigidification Lemma** (`Circuit.exists_rigid_equiv`,
  `MultiCircuit.exists_rigid_equiv`), which transforms any `G`-symmetric circuit into an
  equivalent rigid `G`-symmetric `MultiCircuit` of size at most the original circuit size.
* **Definition 5** (`Circuit.IsSymmetric`, `MultiCircuit.IsSymmetric`) and **Proposition 6**
  (`Circuit.isSymmetricFun_eval`, `MultiCircuit.isSymmetricFun_eval`): every `G`-symmetric circuit
  computes a `G`-symmetric function.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset MulAction

public section

/-! ### Definition 2 and Example 3: Symmetric Functions -/

/-- The natural left action of a group `G` on functions `M : X → K` induced by a left action on
`X`: `(σ • M) x = M (σ⁻¹ • x)`. -/
@[expose] def funAct {G X K : Type*} [Group G] [MulAction G X] (σ : G) (M : X → K) : X → K :=
  fun x => M (σ⁻¹ • x)

/-- **Definition 2 (`G`-symmetric function)**: a function `F : (X → K) → L` is `G`-symmetric if
it is invariant under the natural action of `G` on `X → K`. -/
@[expose] def IsSymmetricFun {G X K L : Type*} [Group G] [MulAction G X]
    (F : (X → K) → L) : Prop :=
  ∀ (σ : G) (M : X → K), F (funAct σ M) = F M

/-- Equivalent formulation of `IsSymmetricFun` using direct composition `M ∘ (σ • ·)`. -/
theorem isSymmetricFun_iff_direct {G X K L : Type*} [Group G] [MulAction G X]
    {F : (X → K) → L} :
    IsSymmetricFun (G := G) F ↔ ∀ (σ : G) (M : X → K), F (fun x => M (σ • x)) = F M := by
  constructor
  · intro h σ M
    have h1 := h σ⁻¹ M
    unfold funAct at h1
    simp only [inv_inv] at h1
    exact h1
  · intro h σ M
    exact h σ⁻¹ M

/-- If `H ≤ G`, then any `G`-symmetric function is `H`-symmetric. -/
theorem IsSymmetricFun.of_subgroup {G X K L : Type*} [Group G] [MulAction G X]
    {H : Subgroup G} {F : (X → K) → L} (hF : IsSymmetricFun (G := G) F) :
    IsSymmetricFun (G := H) F :=
  fun σ M => hF σ.1 M

/-- The elementary symmetric polynomial `e_k` evaluated on `M : X → R`. -/
@[expose] def elemSymmVal {X R : Type*} [Fintype X] [CommSemiring R]
    (k : ℕ) (M : X → R) : R :=
  ∑ S ∈ (Finset.univ : Finset X).powersetCard k, ∏ x ∈ S, M x

/-- **Example 3(1)**: The elementary symmetric polynomial `e_k` is `Sym_X`-symmetric. -/
theorem elemSymmVal_isSymmetricFun {X R : Type*} [Fintype X] [CommSemiring R]
    (k : ℕ) : IsSymmetricFun (G := Perm X) (elemSymmVal (X := X) (R := R) k) := by
  classical
  intro σ M
  unfold elemSymmVal funAct
  refine Finset.sum_bij (fun S _ => S.image (σ⁻¹ : Perm X)) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ⁻¹.injective, hS.2]⟩
  · intro S₁ _ S₂ _ h
    ext x
    have := Finset.ext_iff.mp h ((σ⁻¹ : Perm X) x)
    simp only [Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at this
    exact this
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨T.image σ, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.injective, hT.2]⟩, ?_⟩
    ext x
    simp only [Finset.mem_image]
    exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hx => ⟨σ x, ⟨x, hx, rfl⟩, by simp⟩⟩
  · intro S _
    rw [Finset.prod_image (fun _ _ _ _ h => σ⁻¹.injective h)]
    rfl

/-- Convert a function on `Fin n × Fin n` to an `n × n` matrix. -/
@[expose] def funToMatrix {n : ℕ} {R : Type*} (M : Fin n × Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => M (i, j)

/-- Simultaneous row-and-column action of `Sym_n` on `Fin n × Fin n`. -/
@[instance_reducible, expose] def squareAct (n : ℕ) :
    MulAction (Perm (Fin n)) (Fin n × Fin n) where
  smul σ p := (σ p.1, σ p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Independent row-and-column action of `Sym_n × Sym_n` on `Fin n × Fin n`. -/
@[instance_reducible, expose] def matrixAct (n : ℕ) :
    MulAction (Perm (Fin n) × Perm (Fin n)) (Fin n × Fin n) where
  smul σ p := (σ.1 p.1, σ.2 p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Restriction of `matrixAct n` to any subgroup `H ≤ Sym_n × Sym_n`. -/
@[instance_reducible, expose] def subgroupMatrixAct {n : ℕ}
    (H : Subgroup (Perm (Fin n) × Perm (Fin n))) :
    MulAction H (Fin n × Fin n) where
  smul σ p := (σ.1.1 p.1, σ.1.2 p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The index-2 subgroup `D_n ≤ Sym_n × Sym_n` of pairs `(σ, τ)` with `sgn(σ) = sgn(τ)`. -/
@[expose] def detSubgroup (n : ℕ) : Subgroup (Perm (Fin n) × Perm (Fin n)) where
  carrier := {p | Perm.sign p.1 = Perm.sign p.2}
  mul_mem' := by
    intro a b ha hb
    change Perm.sign (a.1 * b.1) = Perm.sign (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    change Perm.sign a.1⁻¹ = Perm.sign a.2⁻¹
    rw [map_inv, map_inv, ha]

/-- The subgroup `Alt_n × Alt_n ≤ Sym_n × Sym_n`. -/
@[expose] def altProdSubgroup (n : ℕ) : Subgroup (Perm (Fin n) × Perm (Fin n)) :=
  (alternatingGroup (Fin n)).prod (alternatingGroup (Fin n))

/-- `Alt_n × Alt_n` is a subgroup of `D_n`. -/
theorem altProdSubgroup_le_detSubgroup (n : ℕ) : altProdSubgroup n ≤ detSubgroup n := by
  rintro ⟨σ, τ⟩ ⟨hσ, hτ⟩
  change Perm.sign σ = Perm.sign τ
  rw [Perm.mem_alternatingGroup.mp hσ, Perm.mem_alternatingGroup.mp hτ]

/-- **Example 3(2a)**: Trace is `Sym_n`-symmetric under the simultaneous action. -/
theorem trace_isSymmetricFun {R : Type*} [CommRing R] (n : ℕ) :
    @IsSymmetricFun (Perm (Fin n)) (Fin n × Fin n) R R _ (squareAct n)
      (fun M : Fin n × Fin n → R => (funToMatrix M).trace) := by
  intro σ M
  simp only [Matrix.trace, Matrix.diag, funToMatrix, Matrix.of_apply, funAct]
  exact Equiv.sum_comp (σ⁻¹ : Perm (Fin n)) (fun i => M (i, i))

/-- **Example 3(2b)**: Determinant is `Sym_n`-symmetric under the simultaneous action. -/
theorem det_isSymmetricFun_square {R : Type*} [CommRing R] (n : ℕ) :
    @IsSymmetricFun (Perm (Fin n)) (Fin n × Fin n) R R _ (squareAct n)
      (fun M : Fin n × Fin n → R => (funToMatrix M).det) := by
  intro σ M
  dsimp only
  have hsub : funToMatrix (@funAct _ _ _ _ (squareAct n) σ M) =
      ((funToMatrix M).submatrix (σ⁻¹ : Perm (Fin n)) id).submatrix id (σ⁻¹ : Perm (Fin n)) := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute', Matrix.det_permute]
  have hsq : ((Perm.sign (σ⁻¹ : Perm (Fin n)) : ℤ) : R) *
      ((Perm.sign (σ⁻¹ : Perm (Fin n)) : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (σ⁻¹ : Perm (Fin n))) with h | h <;> simp [h]
  calc ((Perm.sign (σ⁻¹ : Perm (Fin n)) : ℤ) : R) *
        (((Perm.sign (σ⁻¹ : Perm (Fin n)) : ℤ) : R) * (funToMatrix M).det)
      = (((Perm.sign (σ⁻¹ : Perm (Fin n)) : ℤ) : R) *
          ((Perm.sign (σ⁻¹ : Perm (Fin n)) : ℤ) : R)) * (funToMatrix M).det := by ring
    _ = (funToMatrix M).det := by rw [hsq, one_mul]

/-- Determinant is `D_n`-symmetric under the matrix action. -/
theorem det_isSymmetricFun_detSubgroup {R : Type*} [CommRing R] (n : ℕ) :
    @IsSymmetricFun (detSubgroup n) (Fin n × Fin n) R R _ (subgroupMatrixAct (detSubgroup n))
      (fun M : Fin n × Fin n → R => (funToMatrix M).det) := by
  rintro ⟨⟨σ, τ⟩, hst⟩ M
  dsimp only
  have hsub : funToMatrix (@funAct _ _ _ _ (subgroupMatrixAct (detSubgroup n))
        ⟨(σ, τ), hst⟩ M) =
      ((funToMatrix M).submatrix (σ⁻¹ : Perm (Fin n)) id).submatrix id (τ⁻¹ : Perm (Fin n)) := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute', Matrix.det_permute]
  have hsign : Perm.sign (σ⁻¹ : Perm (Fin n)) = Perm.sign (τ⁻¹ : Perm (Fin n)) := by
    have hst' : Perm.sign σ = Perm.sign τ := hst
    rw [map_inv, map_inv, hst']
  rw [hsign]
  have hsq : ((Perm.sign (τ⁻¹ : Perm (Fin n)) : ℤ) : R) *
      ((Perm.sign (τ⁻¹ : Perm (Fin n)) : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (τ⁻¹ : Perm (Fin n))) with h | h <;> simp [h]
  calc ((Perm.sign (τ⁻¹ : Perm (Fin n)) : ℤ) : R) *
        (((Perm.sign (τ⁻¹ : Perm (Fin n)) : ℤ) : R) * (funToMatrix M).det)
      = (((Perm.sign (τ⁻¹ : Perm (Fin n)) : ℤ) : R) *
          ((Perm.sign (τ⁻¹ : Perm (Fin n)) : ℤ) : R)) * (funToMatrix M).det := by ring
    _ = (funToMatrix M).det := by rw [hsq, one_mul]

/-- Determinant is `Alt_n × Alt_n`-symmetric under the matrix action. -/
theorem det_isSymmetricFun_altProd {R : Type*} [CommRing R] (n : ℕ) :
    @IsSymmetricFun (altProdSubgroup n) (Fin n × Fin n) R R _
      (subgroupMatrixAct (altProdSubgroup n))
      (fun M : Fin n × Fin n → R => (funToMatrix M).det) := by
  rintro ⟨p, hp⟩ M
  exact det_isSymmetricFun_detSubgroup (R := R) n ⟨p, altProdSubgroup_le_detSubgroup n hp⟩ M

/-- **Example 3(2c)**: Permanent is `Sym_n × Sym_n`-symmetric under the matrix action. -/
theorem perm_isSymmetricFun_matrix {R : Type*} [CommSemiring R] (n : ℕ) :
    @IsSymmetricFun (Perm (Fin n) × Perm (Fin n)) (Fin n × Fin n) R R _ (matrixAct n)
      (fun M : Fin n × Fin n → R => (funToMatrix M).permanent) := by
  rintro ⟨σ, τ⟩ M
  dsimp only
  have hsub : funToMatrix (@funAct _ _ _ _ (matrixAct n) (σ, τ) M) =
      (funToMatrix M).submatrix (σ⁻¹ : Perm (Fin n)) (τ⁻¹ : Perm (Fin n)) := by
    ext i j; rfl
  rw [hsub]
  have h1 : (funToMatrix M).submatrix (σ⁻¹ : Perm (Fin n)) (τ⁻¹ : Perm (Fin n)) =
      ((funToMatrix M).submatrix (σ⁻¹ : Perm (Fin n)) id).submatrix id (τ⁻¹ : Perm (Fin n)) := by
    ext i j; rfl
  rw [h1, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

/-- Permanent is `Sym_n`-symmetric under the simultaneous action. -/
theorem perm_isSymmetricFun_square {R : Type*} [CommSemiring R] (n : ℕ) :
    @IsSymmetricFun (Perm (Fin n)) (Fin n × Fin n) R R _ (squareAct n)
      (fun M : Fin n × Fin n → R => (funToMatrix M).permanent) := by
  intro σ M
  exact perm_isSymmetricFun_matrix (R := R) n (σ, σ) M

/-- Permanent is `Alt_n × Alt_n`-symmetric under the matrix action. -/
theorem perm_isSymmetricFun_altProd {R : Type*} [CommSemiring R] (n : ℕ) :
    @IsSymmetricFun (altProdSubgroup n) (Fin n × Fin n) R R _
      (subgroupMatrixAct (altProdSubgroup n))
      (fun M : Fin n × Fin n → R => (funToMatrix M).permanent) := by
  rintro ⟨p, _⟩ M
  exact perm_isSymmetricFun_matrix (R := R) n p M

/-! ### Definition 1: Circuits and Multiset-Wire Circuits -/

/-- Labels of gates in a circuit over basis `B`, variables `X`, and constants `K`. -/
inductive GateLabel (B X K : Type*) where
  /-- A variable input gate. -/
  | var (x : X)
  /-- A constant input gate. -/
  | const (k : K)
  /-- An internal gate labelled by a basis element. -/
  | op (b : B)
  deriving DecidableEq

/-- Predicate checking whether a gate label is an internal operation. -/
@[expose] def GateLabel.isOp {B X K : Type*} : GateLabel B X K → Prop
  | .op _ => True
  | .var _ => False
  | .const _ => False

@[simp] theorem GateLabel.isOp_op {B X K : Type*} (b : B) :
    (GateLabel.op b : GateLabel B X K).isOp ↔ True := Iff.rfl

@[simp] theorem GateLabel.isOp_var {B X K : Type*} (x : X) :
    (GateLabel.var x : GateLabel B X K).isOp ↔ False := Iff.rfl

@[simp] theorem GateLabel.isOp_const {B X K : Type*} (k : K) :
    (GateLabel.const k : GateLabel B X K).isOp ↔ False := Iff.rfl

/-- The standard arithmetic basis `{+, *}`. -/
inductive ArithBasis where
  /-- Unbounded fan-in addition. -/
  | add
  /-- Unbounded fan-in multiplication. -/
  | mul
  deriving DecidableEq

/-- Standard evaluation of the arithmetic basis over a commutative semiring `R`. -/
@[expose] def arithInterp {R : Type*} [CommSemiring R] : ArithBasis → Multiset R → R
  | .add, s => s.sum
  | .mul, s => s.prod

/-- **Definition 1 (Circuit)**: a finite directed acyclic graph `(Gate, wire)` where vertices
of in-degree `0` are labelled by variables `X` or constants `K` and vertices of in-degree `> 0`
are labelled by basis elements `B`, with a distinguished output gate. -/
structure Circuit (B X K : Type*) where
  /-- The finite type of gates `D`. -/
  Gate : Type
  /-- Finiteness of gates. -/
  [fintypeGate : Fintype Gate]
  /-- Decidable equality on gates. -/
  [decEqGate : DecidableEq Gate]
  /-- Directed wire relation `wire h g` means `(h, g) ∈ W` (`h` is a child of `g`). -/
  wire : Gate → Gate → Prop
  /-- Decidability of wires. -/
  [decWire : DecidableRel wire]
  /-- Acyclicity: the child relation is well-founded. -/
  acyclic : WellFounded wire
  /-- Gate labelling. -/
  label : Gate → GateLabel B X K
  /-- Input gates (in-degree `0`) are labelled by `X ∪ K`; internal gates by `B`. -/
  label_input : ∀ g, (∀ h, ¬ wire h g) ↔ ¬ (label g).isOp
  /-- Distinguished output gate. -/
  output : Gate

instance Circuit.instFintypeGate {B X K : Type*} (C : Circuit B X K) : Fintype C.Gate :=
  C.fintypeGate

instance Circuit.instDecEqGate {B X K : Type*} (C : Circuit B X K) : DecidableEq C.Gate :=
  C.decEqGate

instance Circuit.instDecWire {B X K : Type*} (C : Circuit B X K) : DecidableRel C.wire :=
  C.decWire

/-- Size of a circuit: the number of gates `|D|`. -/
@[expose] def Circuit.size {B X K : Type*} (C : Circuit B X K) : ℕ :=
  Fintype.card C.Gate

/-- A multiset-wire generalization of `Circuit`, where `mult h g : ℕ` records the number of wires
from `h` to `g`. Simple circuits embed faithfully as `0/1`-multiplicity `MultiCircuit`s, and
bisimulation quotients of simple circuits are rigid `MultiCircuit`s of at most the same size. -/
structure MultiCircuit (B X K : Type*) where
  /-- The finite type of gates. -/
  Gate : Type
  /-- Finiteness of gates. -/
  [fintypeGate : Fintype Gate]
  /-- Decidable equality on gates. -/
  [decEqGate : DecidableEq Gate]
  /-- Wire multiplicity `mult h g` from child `h` to parent `g`. -/
  mult : Gate → Gate → ℕ
  /-- Acyclicity: the positive-multiplicity child relation is well-founded. -/
  acyclic : WellFounded (fun h g => 0 < mult h g)
  /-- Gate labelling. -/
  label : Gate → GateLabel B X K
  /-- Input gates have in-degree `0` and are labelled by `X ∪ K`; internal gates by `B`. -/
  label_input : ∀ g, (∀ h, mult h g = 0) ↔ ¬ (label g).isOp
  /-- Distinguished output gate. -/
  output : Gate

instance MultiCircuit.instFintypeGate {B X K : Type*} (C : MultiCircuit B X K) : Fintype C.Gate :=
  C.fintypeGate

instance MultiCircuit.instDecEqGate {B X K : Type*} (C : MultiCircuit B X K) : DecidableEq C.Gate :=
  C.decEqGate

/-- Size of a `MultiCircuit`: the number of gates. -/
@[expose] def MultiCircuit.size {B X K : Type*} (C : MultiCircuit B X K) : ℕ :=
  Fintype.card C.Gate

/-- Faithful embedding of a simple `Circuit` into `MultiCircuit` with `0/1` wire multiplicities. -/
@[expose] def Circuit.toMultiCircuit {B X K : Type*} (C : Circuit B X K) :
    MultiCircuit B X K where
  Gate := C.Gate
  fintypeGate := C.fintypeGate
  decEqGate := C.decEqGate
  mult h g := if C.wire h g then 1 else 0
  acyclic := by
    have hrel : (fun h g : C.Gate => 0 < (if C.wire h g then 1 else 0)) = C.wire := by
      funext h g
      exact propext (by by_cases hw : C.wire h g <;> simp [hw])
    rw [hrel]
    exact C.acyclic
  label := C.label
  label_input g := by
    simpa using C.label_input g
  output := C.output

/-- Size is preserved by `Circuit.toMultiCircuit`. -/
@[simp]
theorem Circuit.toMultiCircuit_size {B X K : Type*} (C : Circuit B X K) :
    C.toMultiCircuit.size = C.size :=
  rfl

/-- Evaluate every gate of a `MultiCircuit` on an assignment `M : X → K`. -/
noncomputable def MultiCircuit.evalGate {B X K : Type*} (C : MultiCircuit B X K)
    (interp : B → Multiset K → K) (M : X → K) : C.Gate → K :=
  C.acyclic.fix fun g rec =>
    match C.label g with
    | .var x => M x
    | .const k => k
    | .op b =>
        let vals : Multiset K :=
          Finset.univ.sum fun h =>
            if hh : 0 < C.mult h g then
              Multiset.replicate (C.mult h g) (rec h hh)
            else 0
        interp b vals

/-- Unfolding equation for `MultiCircuit.evalGate`. -/
theorem MultiCircuit.evalGate_eq {B X K : Type*} (C : MultiCircuit B X K)
    (interp : B → Multiset K → K) (M : X → K) (g : C.Gate) :
    C.evalGate interp M g =
      match C.label g with
      | .var x => M x
      | .const k => k
      | .op b =>
          interp b (Finset.univ.sum fun h =>
            Multiset.replicate (C.mult h g) (C.evalGate interp M h)) := by
  unfold MultiCircuit.evalGate
  rw [WellFounded.fix_eq]
  cases C.label g with
  | var x => rfl
  | const k => rfl
  | op b =>
    dsimp only
    congr 1
    refine Finset.sum_congr (s₁ := (Finset.univ : Finset C.Gate))
      (s₂ := Finset.univ) (M := Multiset K) rfl fun h _ => ?_
    by_cases hh : 0 < C.mult h g
    · simp [hh]
    · have h0 : C.mult h g = 0 := Nat.eq_zero_of_not_pos hh
      simp [h0]

/-- Evaluation of a `MultiCircuit` at its output gate. -/
@[expose] noncomputable def MultiCircuit.eval {B X K : Type*} (C : MultiCircuit B X K)
    (interp : B → Multiset K → K) (M : X → K) : K :=
  C.evalGate interp M C.output

/-- Semantic unfolding lemma for `MultiCircuit.eval`. -/
theorem MultiCircuit.eval_eq {B X K : Type*} (C : MultiCircuit B X K)
    (interp : B → Multiset K → K) (M : X → K) :
    C.eval interp M = C.evalGate interp M C.output :=
  rfl

/-- Evaluation of a simple `Circuit` at a gate `g` (via `toMultiCircuit`). -/
@[expose] noncomputable def Circuit.evalGate {B X K : Type*} (C : Circuit B X K)
    (interp : B → Multiset K → K) (M : X → K) (g : C.Gate) : K :=
  C.toMultiCircuit.evalGate interp M g

/-- Evaluation of a simple `Circuit` at its output gate. -/
@[expose] noncomputable def Circuit.eval {B X K : Type*} (C : Circuit B X K)
    (interp : B → Multiset K → K) (M : X → K) : K :=
  C.toMultiCircuit.eval interp M

/-- `C` computes a function `F : (X → K) → K` under `interp`. -/
@[expose] def Circuit.Computes {B X K : Type*} (C : Circuit B X K)
    (interp : B → Multiset K → K) (F : (X → K) → K) : Prop :=
  ∀ M : X → K, C.eval interp M = F M

/-- `MultiCircuit` computes a function `F : (X → K) → K` under `interp`. -/
@[expose] def MultiCircuit.Computes {B X K : Type*} (C : MultiCircuit B X K)
    (interp : B → Multiset K → K) (F : (X → K) → K) : Prop :=
  ∀ M : X → K, C.eval interp M = F M

/-! ### Definitions 4 & 5: Automorphisms, Rigidity, Symmetry, and Proposition 6 -/

/-- **Definition 4 (Circuit Automorphism)** for a `MultiCircuit`: `π : Perm C.Gate` extends
`σ : Perm X` if it fixes constant gates, maps variable gates via `σ`, preserves wire
multiplicities, preserves internal gate labels, and fixes the output gate. -/
@[expose] def MultiCircuit.IsAut {B X K : Type*} (C : MultiCircuit B X K)
    (σ : Perm X) (π : Perm C.Gate) : Prop :=
  (∀ g k, C.label g = .const k → π g = g) ∧
  (∀ g x, C.label g = .var x → C.label (π g) = .var (σ x)) ∧
  (∀ h g, C.mult (π h) (π g) = C.mult h g) ∧
  (∀ g b, C.label g = .op b → C.label (π g) = .op b) ∧
  π C.output = C.output

/-- **Definition 4 (Circuit Automorphism)** for a simple `Circuit`. -/
@[expose] def Circuit.IsAut {B X K : Type*} (C : Circuit B X K)
    (σ : Perm X) (π : Perm C.Gate) : Prop :=
  (∀ g k, C.label g = .const k → π g = g) ∧
  (∀ g x, C.label g = .var x → C.label (π g) = .var (σ x)) ∧
  (∀ h g, C.wire (π h) (π g) ↔ C.wire h g) ∧
  (∀ g b, C.label g = .op b → C.label (π g) = .op b) ∧
  π C.output = C.output

/-- Automorphisms of `C` correspond identically to automorphisms of `C.toMultiCircuit`. -/
theorem Circuit.isAut_iff_toMultiCircuit {B X K : Type*} (C : Circuit B X K)
    (σ : Perm X) (π : Perm C.Gate) :
    C.IsAut σ π ↔ C.toMultiCircuit.IsAut σ π := by
  dsimp only [Circuit.IsAut, MultiCircuit.IsAut, Circuit.toMultiCircuit]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h h' g
    by_cases hw : C.wire h' g
    · simp [hw, (h h' g).mpr hw]
    · simp [hw, mt (h h' g).mp hw]
  · intro h h' g
    have h1 := h h' g
    by_cases hw : C.wire h' g
    · by_cases hw2 : C.wire (π h') (π g)
      · exact ⟨fun _ => hw, fun _ => hw2⟩
      · simp [hw, hw2] at h1
    · by_cases hw2 : C.wire (π h') (π g)
      · simp [hw, hw2] at h1
      · exact ⟨fun h' => absurd h' hw2, fun h' => absurd h' hw⟩

/-- The identity permutation on gates extends `1 : Perm X`. -/
theorem MultiCircuit.isAut_one {B X K : Type*} (C : MultiCircuit B X K) :
    C.IsAut 1 1 :=
  ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩

/-- Composition of automorphisms extends composition of permutations. -/
theorem MultiCircuit.isAut_mul {B X K : Type*} {C : MultiCircuit B X K}
    {σ₁ σ₂ : Perm X} {π₁ π₂ : Perm C.Gate}
    (h₁ : C.IsAut σ₁ π₁) (h₂ : C.IsAut σ₂ π₂) :
    C.IsAut (σ₁ * σ₂) (π₁ * π₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g k hk
    simp only [Perm.mul_apply, h₂.1 g k hk, h₁.1 g k hk]
  · intro g x hx
    simp only [Perm.mul_apply]
    exact h₁.2.1 (π₂ g) (σ₂ x) (h₂.2.1 g x hx)
  · intro h g
    simp only [Perm.mul_apply, h₁.2.2.1, h₂.2.2.1]
  · intro g b hb
    simp only [Perm.mul_apply]
    exact h₁.2.2.2.1 (π₂ g) b (h₂.2.2.2.1 g b hb)
  · simp only [Perm.mul_apply, h₂.2.2.2.2, h₁.2.2.2.2]

/-- Inverse of an automorphism extends the inverse permutation. -/
theorem MultiCircuit.isAut_inv {B X K : Type*} {C : MultiCircuit B X K}
    {σ : Perm X} {π : Perm C.Gate} (h : C.IsAut σ π) :
    C.IsAut σ⁻¹ π⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g k hk
    exact π.injective (by simp [h.1 g k hk])
  · intro g x hx
    cases hlab : C.label (π⁻¹ g) with
    | const k =>
      have h1 := h.1 (π⁻¹ g) k hlab
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [h1] at hx
      change C.label (π⁻¹ g) = GateLabel.var x at hx
      rw [hlab] at hx
      exact absurd hx (by simp)
    | op b =>
      have h1 := h.2.2.2.1 (π⁻¹ g) b hlab
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [hx] at h1
      exact absurd h1 (by simp)
    | var y =>
      have h1 := h.2.1 (π⁻¹ g) y hlab
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [hx] at h1
      have hy : σ y = x := by injection h1 with h2; exact h2.symm
      congr 1
      exact σ.injective (by simp [hy])
  · intro h' g
    have h1 := h.2.2.1 (π⁻¹ h') (π⁻¹ g)
    simpa [Perm.inv_def] using h1.symm
  · intro g b hb
    cases hlab : C.label (π⁻¹ g) with
    | const k =>
      have h1 := h.1 (π⁻¹ g) k hlab
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [h1] at hb
      change C.label (π⁻¹ g) = GateLabel.op b at hb
      rw [hlab] at hb
      exact absurd hb (by simp)
    | var x =>
      have h1 := h.2.1 (π⁻¹ g) x hlab
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [hb] at h1
      exact absurd h1 (by simp)
    | op b' =>
      have h1 := h.2.2.2.1 (π⁻¹ g) b' hlab
      simp only [Perm.inv_def, Equiv.apply_symm_apply] at h1
      rw [hb] at h1
      have hb' : b' = b := by injection h1 with h2; exact h2.symm
      rw [hb']
  · exact π.injective (by simp [h.2.2.2.2])

/-- **Definition 4 (Rigid circuit)**: for every permutation `σ : Perm X`, there is at most one
automorphism of `C` extending `σ`. -/
@[expose] def MultiCircuit.IsRigid {B X K : Type*} (C : MultiCircuit B X K) : Prop :=
  ∀ σ : Perm X, ∀ π₁ π₂ : Perm C.Gate, C.IsAut σ π₁ → C.IsAut σ π₂ → π₁ = π₂

/-- Rigidity for simple circuits. -/
@[expose] def Circuit.IsRigid {B X K : Type*} (C : Circuit B X K) : Prop :=
  ∀ σ : Perm X, ∀ π₁ π₂ : Perm C.Gate, C.IsAut σ π₁ → C.IsAut σ π₂ → π₁ = π₂

/-- **Definition 5 (`G`-symmetric circuit)** for `MultiCircuit`. -/
@[expose] def MultiCircuit.IsSymmetric {G B X K : Type*} [Group G] [MulAction G X]
    (C : MultiCircuit B X K) : Prop :=
  ∀ σ : G, ∃ π : Perm C.Gate, C.IsAut (MulAction.toPerm σ) π

/-- **Definition 5 (`G`-symmetric circuit)** for simple `Circuit`. -/
@[expose] def Circuit.IsSymmetric {G B X K : Type*} [Group G] [MulAction G X]
    (C : Circuit B X K) : Prop :=
  ∀ σ : G, ∃ π : Perm C.Gate, C.IsAut (MulAction.toPerm σ) π

/-- A simple `Circuit` is `G`-symmetric iff `C.toMultiCircuit` is `G`-symmetric. -/
theorem Circuit.isSymmetric_iff_toMultiCircuit {G B X K : Type*} [Group G] [MulAction G X]
    (C : Circuit B X K) :
    C.IsSymmetric (G := G) ↔ C.toMultiCircuit.IsSymmetric (G := G) :=
  forall_congr' fun _ => exists_congr fun π => C.isAut_iff_toMultiCircuit _ π

/-- Key equivariance lemma for circuit automorphisms: evaluating gate `g` on `M ∘ σ` equals
evaluating `π g` on `M`. -/
theorem MultiCircuit.evalGate_aut {B X K : Type*} (C : MultiCircuit B X K)
    (interp : B → Multiset K → K) (M : X → K) {σ : Perm X} {π : Perm C.Gate}
    (hπ : C.IsAut σ π) (g : C.Gate) :
    C.evalGate interp M (π g) = C.evalGate interp (fun x => M (σ x)) g := by
  refine C.acyclic.induction (C := fun g =>
      C.evalGate interp M (π g) = C.evalGate interp (fun x => M (σ x)) g) g fun g ih => ?_
  rw [C.evalGate_eq, C.evalGate_eq]
  cases hlab : C.label g with
  | const k =>
    have hfix : π g = g := hπ.1 g k hlab
    rw [hfix, hlab]
  | var x =>
    rw [hπ.2.1 g x hlab]
  | op b =>
    rw [hπ.2.2.2.1 g b hlab]
    dsimp only
    congr 1
    rw [← Equiv.sum_comp π (fun h => Multiset.replicate (C.mult h (π g)) (C.evalGate interp M h))]
    refine Finset.sum_congr (s₁ := (Finset.univ : Finset C.Gate))
      (s₂ := Finset.univ) (M := Multiset K) rfl fun h _ => ?_
    rw [hπ.2.2.1 h g]
    by_cases hh : 0 < C.mult h g
    · rw [ih h hh]
    · have h0 : C.mult h g = 0 := Nat.eq_zero_of_not_pos hh
      simp [h0]

/-- **Proposition 6** (for `MultiCircuit`): every `G`-symmetric circuit defines a `G`-symmetric
function. -/
theorem MultiCircuit.isSymmetricFun_eval {G B X K : Type*} [Group G] [MulAction G X]
    {C : MultiCircuit B X K} (hC : C.IsSymmetric (G := G)) (interp : B → Multiset K → K) :
    IsSymmetricFun (G := G) (C.eval interp) := by
  rw [isSymmetricFun_iff_direct]
  intro σ M
  obtain ⟨π, hπ⟩ := hC σ
  unfold MultiCircuit.eval
  have := C.evalGate_aut interp M hπ C.output
  rw [hπ.2.2.2.2] at this
  exact this.symm

/-- **Proposition 6** (for simple `Circuit`): every `G`-symmetric circuit defines a `G`-symmetric
function. -/
theorem Circuit.isSymmetricFun_eval {G B X K : Type*} [Group G] [MulAction G X]
    {C : Circuit B X K} (hC : C.IsSymmetric (G := G)) (interp : B → Multiset K → K) :
    IsSymmetricFun (G := G) (C.eval interp) :=
  MultiCircuit.isSymmetricFun_eval ((C.isSymmetric_iff_toMultiCircuit (G := G)).mp hC) interp

/-! ### Action of `G` on the gates of a rigid `G`-symmetric `MultiCircuit` -/

/-- The unique automorphism of a rigid `G`-symmetric `MultiCircuit` extending `σ : G`. -/
@[expose] noncomputable def MultiCircuit.autOf {G B X K : Type*} [Group G] [MulAction G X]
    {C : MultiCircuit B X K} (hsym : C.IsSymmetric (G := G)) (σ : G) : Perm C.Gate :=
  (hsym σ).choose

/-- `C.autOf hsym σ` is indeed an automorphism extending `toPerm σ`. -/
theorem MultiCircuit.autOf_spec {G B X K : Type*} [Group G] [MulAction G X]
    {C : MultiCircuit B X K} (hsym : C.IsSymmetric (G := G)) (σ : G) :
    C.IsAut (MulAction.toPerm σ) (C.autOf hsym σ) :=
  (hsym σ).choose_spec

/-- For a rigid `G`-symmetric `MultiCircuit`, `σ ↦ C.autOf hsym σ` is a group homomorphism
`G →* Perm C.Gate`. -/
@[expose] noncomputable def MultiCircuit.autHom {G B X K : Type*} [Group G] [MulAction G X]
    {C : MultiCircuit B X K} (hsym : C.IsSymmetric (G := G)) (hrig : C.IsRigid) :
    G →* Perm C.Gate where
  toFun := C.autOf hsym
  map_one' := by
    apply hrig 1 _ 1
    · have h1 : MulAction.toPerm (β := X) (1 : G) = (1 : Perm X) := by
        ext x; exact one_smul G x
      rw [← h1]
      exact C.autOf_spec hsym 1
    · exact C.isAut_one
  map_mul' σ τ := by
    apply hrig (MulAction.toPerm (β := X) (σ * τ)) _ (C.autOf hsym σ * C.autOf hsym τ)
    · exact C.autOf_spec hsym (σ * τ)
    · have hmul : MulAction.toPerm (β := X) (σ * τ) =
          MulAction.toPerm (β := X) σ * MulAction.toPerm (β := X) τ := by
        ext x; exact mul_smul σ τ x
      rw [hmul]
      exact C.isAut_mul (C.autOf_spec hsym σ) (C.autOf_spec hsym τ)

/-- The canonical left action of `G` on the gates of a rigid `G`-symmetric `MultiCircuit`. -/
@[expose, instance_reducible] noncomputable def MultiCircuit.gateAction {G B X K : Type*}
    [Group G] [MulAction G X] {C : MultiCircuit B X K}
    (hsym : C.IsSymmetric (G := G)) (hrig : C.IsRigid) :
    MulAction G C.Gate :=
  MulAction.compHom C.Gate (C.autHom hsym hrig)

/-! ### Rigidification Lemma ([10, Lemma 5.5]) via Depth-Indexed Signature Quotient -/

/-- Topological height of a gate in a `MultiCircuit`. -/
noncomputable def MultiCircuit.depth {B X K : Type*} (C : MultiCircuit B X K) : C.Gate → ℕ :=
  C.acyclic.fix fun g rec =>
    Finset.univ.sup fun h => if hh : 0 < C.mult h g then rec h hh + 1 else 0

/-- Unfolding equation for `MultiCircuit.depth`. -/
theorem MultiCircuit.depth_eq {B X K : Type*} (C : MultiCircuit B X K) (g : C.Gate) :
    C.depth g = Finset.univ.sup fun h => if 0 < C.mult h g then C.depth h + 1 else 0 := by
  conv_lhs => unfold MultiCircuit.depth; rw [WellFounded.fix_eq]
  congr 1

/-- Every child of `g` has strictly smaller `depth`. -/
theorem MultiCircuit.depth_lt_of_mult_pos {B X K : Type*} (C : MultiCircuit B X K)
    {h g : C.Gate} (hh : 0 < C.mult h g) : C.depth h < C.depth g := by
  rw [C.depth_eq g]
  have hle : (if 0 < C.mult h g then C.depth h + 1 else 0) ≤
      Finset.univ.sup (fun h' => if 0 < C.mult h' g then C.depth h' + 1 else 0) :=
    Finset.le_sup (f := fun h' => if 0 < C.mult h' g then C.depth h' + 1 else 0)
      (Finset.mem_univ h)
  simp only [hh, ite_true] at hle
  omega

/-- Depth-indexed finite signature tree (plain recursion on `ℕ`, avoiding nested inductives). -/
private def GateSigAt.{u, v, w} (B : Type u) (X : Type v) (K : Type w) :
    ℕ → Type (max u v w)
  | 0 => PUnit.{max u v w + 1}
  | d + 1 => GateLabel B X K × Multiset (GateSigAt B X K d)

/-- Signature of a gate truncated at depth `d`. -/
private def MultiCircuit.sigAt {B X K : Type*} (C : MultiCircuit B X K) :
    (d : ℕ) → C.Gate → GateSigAt B X K d
  | 0, _ => PUnit.unit
  | d + 1, g =>
      (C.label g, Finset.univ.sum fun h => Multiset.replicate (C.mult h g) (C.sigAt d h))

/-- Action of a variable permutation `σ : Perm X` on depth-`d` signatures. -/
private def GateSigAt.mapVar {B X K : Type*} (σ : Perm X) :
    (d : ℕ) → GateSigAt B X K d → GateSigAt B X K d
  | 0, _ => PUnit.unit
  | d + 1, (lab, cs) =>
      let lab' := match lab with
        | .var x => .var (σ x)
        | .const k => .const k
        | .op b => .op b
      (lab', cs.map (GateSigAt.mapVar σ d))

private theorem MultiCircuit.sigAt_aut {B X K : Type*} (C : MultiCircuit B X K)
    {σ : Perm X} {π : Perm C.Gate} (hπ : C.IsAut σ π) :
    ∀ d (g : C.Gate), C.sigAt d (π g) = GateSigAt.mapVar σ d (C.sigAt d g)
  | 0, _ => rfl
  | d + 1, g => by
    simp only [MultiCircuit.sigAt, GateSigAt.mapVar]
    refine Prod.ext ?_ ?_
    · dsimp only
      cases hlab : C.label g with
      | const k => rw [hπ.1 g k hlab, hlab]
      | var x => exact hπ.2.1 g x hlab
      | op b => exact hπ.2.2.2.1 g b hlab
    · dsimp only
      rw [← Equiv.sum_comp π (fun h => Multiset.replicate (C.mult h (π g)) (C.sigAt d h))]
      change (∑ h : C.Gate, Multiset.replicate (C.mult (π h) (π g)) (C.sigAt d (π h))) =
        (Multiset.mapAddMonoidHom (GateSigAt.mapVar σ d))
          (∑ h : C.Gate, Multiset.replicate (C.mult h g) (C.sigAt d h))
      rw [map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      change Multiset.replicate (C.mult (π h) (π g)) (C.sigAt d (π h)) =
        Multiset.map (GateSigAt.mapVar σ d) (Multiset.replicate (C.mult h g) (C.sigAt d h))
      rw [hπ.2.2.1 h g, Multiset.map_replicate, C.sigAt_aut hπ d h]

/-- If `C.depth g₁ ≤ d` and `C.depth g₂ ≤ d`, equality of signatures at depth `d + 1` implies
equality at all deeper levels `d + 1 + t`. -/
private theorem MultiCircuit.sigAt_eq_of_le {B X K : Type*} (C : MultiCircuit B X K) :
    ∀ d (g₁ g₂ : C.Gate), C.depth g₁ ≤ d → C.depth g₂ ≤ d →
      C.sigAt (d + 1) g₁ = C.sigAt (d + 1) g₂ →
      ∀ t, C.sigAt (d + 1 + t) g₁ = C.sigAt (d + 1 + t) g₂ := by
  intro d
  induction d with
  | zero =>
    intro g₁ g₂ h₁ h₂ heq t
    have hlab : C.label g₁ = C.label g₂ := congrArg Prod.fst heq
    have hm1 : ∀ h, C.mult h g₁ = 0 := fun h => by
      by_contra hne
      have := C.depth_lt_of_mult_pos (Nat.pos_of_ne_zero hne)
      omega
    have hm2 : ∀ h, C.mult h g₂ = 0 := fun h => by
      by_contra hne
      have := C.depth_lt_of_mult_pos (Nat.pos_of_ne_zero hne)
      omega
    have hsig : ∀ k, C.sigAt (k + 1) g₁ = (C.label g₁, 0) := fun k => by
      simp only [MultiCircuit.sigAt, hm1, Multiset.replicate_zero, Finset.sum_const_zero]
      rfl
    have hsig2 : ∀ k, C.sigAt (k + 1) g₂ = (C.label g₂, 0) := fun k => by
      simp only [MultiCircuit.sigAt, hm2, Multiset.replicate_zero, Finset.sum_const_zero]
      rfl
    have hadd : 0 + 1 + t = t + 1 := by omega
    rw [hadd, hsig t, hsig2 t, hlab]
  | succ d ih =>
    intro g₁ g₂ h₁ h₂ heq t
    have hlab : C.label g₁ = C.label g₂ := congrArg Prod.fst heq
    have hms : (Finset.univ.sum fun h => Multiset.replicate (C.mult h g₁) (C.sigAt (d + 1) h)) =
        (Finset.univ.sum fun h => Multiset.replicate (C.mult h g₂) (C.sigAt (d + 1) h)) :=
      congrArg Prod.snd heq
    have hadd : d + 1 + 1 + t = (d + 1 + t) + 1 := by omega
    rw [hadd]
    change (C.label g₁, _) = (C.label g₂, _)
    refine Prod.ext hlab ?_
    classical
    ext s
    rw [Multiset.count_sum', Multiset.count_sum']
    by_cases hex : ∃ h₀ : C.Gate, (0 < C.mult h₀ g₁ ∨ 0 < C.mult h₀ g₂) ∧ C.sigAt (d + 1 + t) h₀ = s
    · obtain ⟨h₀, hh₀_pos, hh₀_eq⟩ := hex
      have hh₀_depth : C.depth h₀ ≤ d := by
        rcases hh₀_pos with hp | hp
        · have := C.depth_lt_of_mult_pos hp; omega
        · have := C.depth_lt_of_mult_pos hp; omega
      have hcnt_eq := congrArg (Multiset.count (C.sigAt (d + 1) h₀)) hms
      rw [Multiset.count_sum', Multiset.count_sum'] at hcnt_eq
      -- Both sides match term-by-term with `hcnt_eq`!
      have hside : ∀ g : C.Gate, C.depth g ≤ d + 1 →
          (∑ h : C.Gate, Multiset.count s
            (Multiset.replicate (C.mult h g) (C.sigAt (d + 1 + t) h))) =
          (∑ h : C.Gate, Multiset.count (C.sigAt (d + 1) h₀)
            (Multiset.replicate (C.mult h g) (C.sigAt (d + 1) h))) := by
        intro g hg
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hpos : 0 < C.mult h g
        · have hh_depth : C.depth h ≤ d := by
            have := C.depth_lt_of_mult_pos hpos; omega
          simp only [Multiset.count_replicate]
          congr 1
          refine propext ⟨fun h1 => ?_, fun h1 => ?_⟩
          · exact by
              have htrunc : ∀ (k r : ℕ) (a b : C.Gate),
                  C.sigAt (k + r) a = C.sigAt (k + r) b → C.sigAt k a = C.sigAt k b := by
                intro k r
                induction r generalizing k with
                | zero => intro a b h; exact h
                | succ r ihr =>
                  intro a b hab
                  have hstep : ∀ m (x y : C.Gate),
                      C.sigAt (m + 1) x = C.sigAt (m + 1) y → C.sigAt m x = C.sigAt m y := by
                    intro m
                    induction m with
                    | zero => intro _ _ _; rfl
                    | succ m ihm =>
                      intro x y hxy
                      change (C.label x, _) = (C.label y, _) at hxy ⊢
                      have hfst : C.label x = C.label y := congrArg Prod.fst hxy
                      refine Prod.ext hfst ?_
                      have htr : ∃ f : GateSigAt B X K (m + 1) → GateSigAt B X K m,
                          ∀ z, f (C.sigAt (m + 1) z) = C.sigAt m z := by
                        refine ⟨fun u => if hu : ∃ z, C.sigAt (m + 1) z = u then
                            C.sigAt m hu.choose else (C.sigAt m g₁), fun z => ?_⟩
                        dsimp only
                        split_ifs with hexz
                        · exact ihm hexz.choose z hexz.choose_spec
                        · exact absurd ⟨z, rfl⟩ hexz
                      obtain ⟨f, hf⟩ := htr
                      have h2 := congrArg (Multiset.mapAddMonoidHom f) (congrArg Prod.snd hxy)
                      simp only [map_sum, Multiset.mapAddMonoidHom_apply,
                        Multiset.map_replicate, hf] at h2
                      exact h2
                  rw [← Nat.add_assoc] at hab
                  exact ihr k a b (hstep (k + r) a b hab)
              exact (htrunc (d + 1) t h₀ h (hh₀_eq.trans h1.symm)).symm
          · exact (ih h₀ h hh₀_depth hh_depth h1.symm t).symm.trans hh₀_eq
        · have h0 : C.mult h g = 0 := Nat.eq_zero_of_not_pos hpos
          simp [h0]
      rw [hside g₁ h₁, hside g₂ h₂, hcnt_eq]
    · push Not at hex
      have h0 : ∀ g : C.Gate, (∀ h, 0 < C.mult h g → C.sigAt (d + 1 + t) h ≠ s) →
          ∑ h : C.Gate, Multiset.count s
            (Multiset.replicate (C.mult h g) (C.sigAt (d + 1 + t) h)) = 0 := by
        intro g hg
        refine Finset.sum_eq_zero fun h _ => ?_
        by_cases hpos : 0 < C.mult h g
        · simp [Multiset.count_replicate, hg h hpos]
        · simp [Nat.eq_zero_of_not_pos hpos]
      rw [h0 g₁ (fun h hp => hex h (Or.inl hp)), h0 g₂ (fun h hp => hex h (Or.inr hp))]

/-- Equal depth-`D+1` signatures imply equal gate evaluations under every interpretation. -/
private theorem MultiCircuit.evalGate_eq_of_sigAt_eq {B X K : Type*} (C : MultiCircuit B X K)
    (interp : B → Multiset K → K) (M : X → K) :
    ∀ d (g₁ g₂ : C.Gate), C.depth g₁ ≤ d → C.depth g₂ ≤ d →
      C.sigAt (d + 1) g₁ = C.sigAt (d + 1) g₂ →
      C.evalGate interp M g₁ = C.evalGate interp M g₂ := by
  intro d
  induction d with
  | zero =>
    intro g₁ g₂ h₁ h₂ heq
    have hlab : C.label g₁ = C.label g₂ := congrArg Prod.fst heq
    have hm1 : ∀ h, C.mult h g₁ = 0 := fun h => by
      by_contra hne; have := C.depth_lt_of_mult_pos (Nat.pos_of_ne_zero hne); omega
    have hm2 : ∀ h, C.mult h g₂ = 0 := fun h => by
      by_contra hne; have := C.depth_lt_of_mult_pos (Nat.pos_of_ne_zero hne); omega
    rw [C.evalGate_eq, C.evalGate_eq, hlab]
    cases C.label g₂ with
    | var _ => rfl
    | const _ => rfl
    | op b => simp [hm1, hm2]
  | succ d ih =>
    intro g₁ g₂ h₁ h₂ heq
    have hlab : C.label g₁ = C.label g₂ := congrArg Prod.fst heq
    have hms : (Finset.univ.sum fun h => Multiset.replicate (C.mult h g₁) (C.sigAt (d + 1) h)) =
        (Finset.univ.sum fun h => Multiset.replicate (C.mult h g₂) (C.sigAt (d + 1) h)) :=
      congrArg Prod.snd heq
    rw [C.evalGate_eq, C.evalGate_eq, hlab]
    cases C.label g₂ with
    | var _ => rfl
    | const _ => rfl
    | op b =>
      classical
      -- Map `GateSigAt B X K (d + 1) → K` agreeing with `C.evalGate interp M` on depth `≤ d`.
      let evalSig : GateSigAt B X K (d + 1) → K := fun u =>
        if hu : ∃ h : C.Gate, C.depth h ≤ d ∧ C.sigAt (d + 1) h = u then
          C.evalGate interp M hu.choose
        else C.evalGate interp M g₁
      have hevalSig : ∀ h : C.Gate, C.depth h ≤ d →
          evalSig (C.sigAt (d + 1) h) = C.evalGate interp M h := by
        intro h hh
        dsimp only [evalSig]
        split_ifs with hu
        · exact ih hu.choose h hu.choose_spec.1 hh hu.choose_spec.2
        · exact absurd ⟨h, hh, rfl⟩ hu
      have hmap := congrArg (Multiset.mapAddMonoidHom evalSig) hms
      simp only [map_sum] at hmap
      have hmap' : (∑ h : C.Gate, Multiset.replicate (C.mult h g₁) (evalSig (C.sigAt (d + 1) h))) =
          (∑ h : C.Gate, Multiset.replicate (C.mult h g₂) (evalSig (C.sigAt (d + 1) h))) := by
        simpa only [Multiset.mapAddMonoidHom_apply, Multiset.map_replicate] using hmap
      have hside : ∀ g : C.Gate, C.depth g ≤ d + 1 →
          (Finset.univ.sum fun h => Multiset.replicate (C.mult h g) (evalSig (C.sigAt (d + 1) h))) =
          (Finset.univ.sum fun h => Multiset.replicate (C.mult h g) (C.evalGate interp M h)) := by
        intro g hg
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hpos : 0 < C.mult h g
        · have hh : C.depth h ≤ d := by have := C.depth_lt_of_mult_pos hpos; omega
          rw [hevalSig h hh]
        · simp [Nat.eq_zero_of_not_pos hpos]
      rw [← hside g₁ h₁, ← hside g₂ h₂, hmap']

/-- **Rigidification Lemma ([10, Lemma 5.5])**: Every `G`-symmetric `MultiCircuit` `C` admits
a rigid `G`-symmetric `MultiCircuit` `C'` of size `≤ C.size` computing the exact same function
under every symmetric basis interpretation `interp`. -/
theorem MultiCircuit.exists_rigid_equiv {G B X K : Type*} [Group G] [MulAction G X]
    (C : MultiCircuit B X K) (hsym : C.IsSymmetric (G := G)) :
    ∃ C' : MultiCircuit B X K,
      C'.IsRigid ∧
      C'.IsSymmetric (G := G) ∧
      C'.size ≤ C.size ∧
      ∀ (interp : B → Multiset K → K) (M : X → K), C'.eval interp M = C.eval interp M := by
  classical
  let D := Finset.univ.sup C.depth
  have hdepth_le : ∀ g : C.Gate, C.depth g ≤ D := fun g => Finset.le_sup (Finset.mem_univ g)
  -- Two gates are bisimilar iff they share the same depth-`(D+1)` signature.
  let bisim : Setoid C.Gate :=
    { r := fun g₁ g₂ => C.sigAt (D + 1) g₁ = C.sigAt (D + 1) g₂
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  let Q := Quotient bisim
  have : Fintype Q := inferInstance
  have : DecidableEq Q := inferInstance
  have hQcard : Fintype.card Q ≤ C.size := by
    change Fintype.card (Quotient bisim) ≤ Fintype.card C.Gate
    exact Fintype.card_le_of_surjective Quotient.mk' Quotient.mk'_surjective
  -- Key property: `g₁ ≈ g₂` implies equality of `sigAt (D + 2)` as well!
  have hbisim_succ : ∀ g₁ g₂ : C.Gate, C.sigAt (D + 1) g₁ = C.sigAt (D + 1) g₂ →
      C.sigAt (D + 2) g₁ = C.sigAt (D + 2) g₂ := fun g₁ g₂ h =>
    C.sigAt_eq_of_le D g₁ g₂ (hdepth_le g₁) (hdepth_le g₂) h 1
  -- Quotient wire multiplicity: sum of `C.mult h g` over all `h` in equivalence class `q₁`.
  let multQ : Q → Q → ℕ := fun q₁ q₂ =>
    Quotient.liftOn₂' q₁ q₂
      (fun h₀ g => ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
        C.mult h g)
      (fun h₁ g₁ h₂ g₂ hh hg => by
        change C.sigAt (D + 1) h₁ = C.sigAt (D + 1) h₂ at hh
        change C.sigAt (D + 1) g₁ = C.sigAt (D + 1) g₂ at hg
        have hg2 : (∑ h : C.Gate, Multiset.replicate (C.mult h g₁) (C.sigAt (D + 1) h)) =
            (∑ h : C.Gate, Multiset.replicate (C.mult h g₂) (C.sigAt (D + 1) h)) :=
          congrArg Prod.snd (hbisim_succ g₁ g₂ hg)
        have hcnt := congrArg (Multiset.count (C.sigAt (D + 1) h₁)) hg2
        rw [Multiset.count_sum', Multiset.count_sum'] at hcnt
        have hfilt : ∀ g : C.Gate,
            (∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₁),
              C.mult h g) =
            ∑ h : C.Gate, Multiset.count (C.sigAt (D + 1) h₁)
              (Multiset.replicate (C.mult h g) (C.sigAt (D + 1) h)) := by
          intro g
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Multiset.count_replicate]
        rw [hfilt g₁, hcnt, ← hfilt g₂, hh])
  let minDepth : Q → ℕ := fun q =>
    (Finset.univ.filter (fun g : C.Gate => Quotient.mk bisim g = q)).inf'
      (by
        obtain ⟨g, rfl⟩ := Quotient.exists_rep q
        exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      C.depth
  have hacycQ : WellFounded (fun q₁ q₂ : Q => 0 < multQ q₁ q₂) := by
    refine Subrelation.wf (r := InvImage (· < ·) minDepth) ?_ (InvImage.wf _ wellFounded_lt)
    intro q₁ q₂ hpos
    have hne : (Finset.univ.filter (fun g : C.Gate => Quotient.mk bisim g = q₂)).Nonempty := by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q₂
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨g₀, hg₀mem, hg₀min⟩ := Finset.exists_mem_eq_inf' hne C.depth
    have hg₀q : Quotient.mk bisim g₀ = q₂ := (Finset.mem_filter.mp hg₀mem).2
    obtain ⟨h₀, rfl⟩ := Quotient.exists_rep q₁
    rw [← hg₀q] at hpos
    change 0 < ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
      C.mult h g₀ at hpos
    obtain ⟨h, hhmem, hhpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hhq : Quotient.mk bisim h = Quotient.mk bisim h₀ :=
      Quotient.sound (Finset.mem_filter.mp hhmem).2
    have hle : minDepth (Quotient.mk bisim h₀) ≤ C.depth h :=
      Finset.inf'_le C.depth (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhq⟩)
    have hlt : C.depth h < C.depth g₀ := C.depth_lt_of_mult_pos (Nat.pos_of_ne_zero hhpos)
    have hmin2 : minDepth q₂ = C.depth g₀ := hg₀min
    change minDepth (Quotient.mk bisim h₀) < minDepth q₂
    rw [hmin2]
    omega
  let labelQ : Q → GateLabel B X K := fun q =>
    Quotient.liftOn' q C.label (fun _ _ h => congrArg Prod.fst h)
  have hlabel_inQ : ∀ q : Q, (∀ q' : Q, multQ q' q = 0) ↔ ¬ (labelQ q).isOp := by
    intro q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    change (∀ q' : Q, multQ q' (Quotient.mk bisim g) = 0) ↔ ¬ (C.label g).isOp
    rw [← C.label_input g]
    constructor
    · intro hall h
      have h0 := hall (Quotient.mk bisim h)
      change ∑ h' ∈ Finset.univ.filter (fun h' => C.sigAt (D + 1) h' = C.sigAt (D + 1) h),
        C.mult h' g = 0 at h0
      rw [Finset.sum_eq_zero_iff] at h0
      exact h0 h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    · intro hall q'
      obtain ⟨h₀, rfl⟩ := Quotient.exists_rep q'
      change ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
        C.mult h g = 0
      exact Finset.sum_eq_zero fun h _ => hall h
  let C' : MultiCircuit B X K :=
    { Gate := Q
      fintypeGate := inferInstance
      decEqGate := inferInstance
      mult := multQ
      acyclic := hacycQ
      label := labelQ
      label_input := hlabel_inQ
      output := Quotient.mk bisim C.output }
  -- Helper: two gates of `C'` with the same label and same incoming `multQ` are equal.
  have hQ_ext : ∀ q₁ q₂ : Q, labelQ q₁ = labelQ q₂ →
      (∀ q : Q, multQ q q₁ = multQ q q₂) → q₁ = q₂ := by
    intro q₁ q₂ hlab hmult
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    -- Show `C.sigAt (D + 2) g₁ = C.sigAt (D + 2) g₂`, then truncate to `D + 1`!
    have hsig2 : C.sigAt (D + 2) g₁ = C.sigAt (D + 2) g₂ := by
      change (C.label g₁, ∑ h : C.Gate, Multiset.replicate (C.mult h g₁) (C.sigAt (D + 1) h)) =
        (C.label g₂, ∑ h : C.Gate, Multiset.replicate (C.mult h g₂) (C.sigAt (D + 1) h))
      refine Prod.ext hlab ?_
      ext s
      rw [Multiset.count_sum', Multiset.count_sum']
      by_cases hex : ∃ h₀ : C.Gate, C.sigAt (D + 1) h₀ = s
      · obtain ⟨h₀, rfl⟩ := hex
        have hm := hmult (Quotient.mk bisim h₀)
        change (∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
            C.mult h g₁) =
          (∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
            C.mult h g₂) at hm
        have hrew : ∀ g : C.Gate,
            (∑ h : C.Gate, Multiset.count (C.sigAt (D + 1) h₀)
              (Multiset.replicate (C.mult h g) (C.sigAt (D + 1) h))) =
            ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
              C.mult h g := by
          intro g
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Multiset.count_replicate]
        rw [hrew g₁, hrew g₂, hm]
      · push Not at hex
        have hz : ∀ g : C.Gate,
            ∑ h : C.Gate, Multiset.count s
              (Multiset.replicate (C.mult h g) (C.sigAt (D + 1) h)) = 0 := fun g =>
          Finset.sum_eq_zero fun h _ => by
            rw [Multiset.count_replicate]
            split_ifs with heq
            · exact absurd heq (hex h)
            · rfl
        rw [hz g₁, hz g₂]
    -- Truncate `sigAt (D + 2)` to `sigAt (D + 1)` by induction!
    have hstep : ∀ m (x y : C.Gate),
        C.sigAt (m + 1) x = C.sigAt (m + 1) y → C.sigAt m x = C.sigAt m y := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro x y hxy
        have hxy1 : C.label x = C.label y := congrArg Prod.fst hxy
        have hxy2 : (∑ h : C.Gate, Multiset.replicate (C.mult h x) (C.sigAt (m + 1) h)) =
            (∑ h : C.Gate, Multiset.replicate (C.mult h y) (C.sigAt (m + 1) h)) :=
          congrArg Prod.snd hxy
        change (C.label x, ∑ h : C.Gate, Multiset.replicate (C.mult h x) (C.sigAt m h)) =
          (C.label y, ∑ h : C.Gate, Multiset.replicate (C.mult h y) (C.sigAt m h))
        refine Prod.ext hxy1 ?_
        let f : GateSigAt B X K (m + 1) → GateSigAt B X K m := fun u =>
          if hu : ∃ z, C.sigAt (m + 1) z = u then C.sigAt m hu.choose else C.sigAt m g₁
        have hf : ∀ z, f (C.sigAt (m + 1) z) = C.sigAt m z := fun z => by
          dsimp only [f]
          split_ifs with hu
          · exact ihm hu.choose z hu.choose_spec
          · exact absurd ⟨z, rfl⟩ hu
        have hmap := congrArg (Multiset.mapAddMonoidHom f) hxy2
        simp only [map_sum] at hmap
        simpa only [Multiset.mapAddMonoidHom_apply, Multiset.map_replicate, hf] using hmap
    exact hstep (D + 1) g₁ g₂ hsig2
  refine ⟨C', ?_, ?_, hQcard, ?_⟩
  · -- Rigidity of `C'`: any automorphism `π` extending `1` is `1` (by well-founded induction).
    intro σ π₁ π₂ h₁ h₂
    have hcomp : C'.IsAut 1 (π₁⁻¹ * π₂) := by
      simpa using C'.isAut_mul (C'.isAut_inv h₁) h₂
    have hid : ∀ q : Q, (π₁⁻¹ * π₂) q = q := by
      intro q
      refine C'.acyclic.induction (C := fun q => (π₁⁻¹ * π₂) q = q) q fun q ih => ?_
      apply hQ_ext
      · cases hlab : labelQ q with
        | const k => rw [hcomp.1 q k hlab]; exact hlab
        | var x => exact hcomp.2.1 q x hlab
        | op b => exact hcomp.2.2.2.1 q b hlab
      · intro q'
        by_cases hpos : 0 < multQ q' q
        · have hfix : (π₁⁻¹ * π₂) q' = q' := ih q' hpos
          have := hcomp.2.2.1 q' q
          rwa [hfix] at this
        · have h0 : multQ q' q = 0 := Nat.eq_zero_of_not_pos hpos
          rw [h0]
          by_contra hne
          have hpos' : 0 < multQ q' ((π₁⁻¹ * π₂) q) := Nat.pos_of_ne_zero hne
          have hpre : 0 < multQ ((π₁⁻¹ * π₂)⁻¹ q') q := by
            have h1 := hcomp.2.2.1 ((π₁⁻¹ * π₂)⁻¹ q') q
            have h2 : (π₁⁻¹ * π₂) ((π₁⁻¹ * π₂)⁻¹ q') = q' := by simp
            rw [h2] at h1
            change multQ q' ((π₁⁻¹ * π₂) q) = multQ ((π₁⁻¹ * π₂)⁻¹ q') q at h1
            omega
          have hfix := ih ((π₁⁻¹ * π₂)⁻¹ q') hpre
          have h2 : (π₁⁻¹ * π₂) ((π₁⁻¹ * π₂)⁻¹ q') = q' := by simp
          rw [h2] at hfix
          rw [← hfix] at hpre
          omega
    ext q
    have h1 := congrArg π₁ (hid q)
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact h1.symm
  · -- `G`-symmetry of `C'`: each `π` of `C` descends to `Q`.
    intro σ
    obtain ⟨π, hπ⟩ := hsym σ
    have hπinv := C.isAut_inv hπ
    let πQ : Perm Q :=
      { toFun := Quotient.map' π fun g₁ g₂ h => by
          change C.sigAt (D + 1) (π g₁) = C.sigAt (D + 1) (π g₂)
          rw [C.sigAt_aut hπ, C.sigAt_aut hπ, h]
        invFun := Quotient.map' (π⁻¹ : Perm C.Gate) fun g₁ g₂ h => by
          change C.sigAt (D + 1) (π⁻¹ g₁) = C.sigAt (D + 1) (π⁻¹ g₂)
          rw [C.sigAt_aut hπinv, C.sigAt_aut hπinv, h]
        left_inv := fun q => Quotient.inductionOn' q fun g =>
          Quotient.sound (by simp)
        right_inv := fun q => Quotient.inductionOn' q fun g =>
          Quotient.sound (by simp) }
    refine ⟨πQ, ?_, ?_, ?_, ?_, ?_⟩
    · intro q k hk
      refine Quotient.inductionOn' q (fun g hk => ?_) hk
      exact Quotient.sound (by rw [hπ.1 g k hk])
    · intro q x hx
      refine Quotient.inductionOn' q (fun g hx => ?_) hx
      exact hπ.2.1 g x hx
    · intro q₁ q₂
      refine Quotient.inductionOn₂' q₁ q₂ fun h₀ g => ?_
      change (∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) (π h₀)),
          C.mult h (π g)) =
        ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀), C.mult h g
      refine Finset.sum_bij (fun h _ => π⁻¹ h) ?_ ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : C.sigAt (D + 1) (π⁻¹ h) = C.sigAt (D + 1) (π⁻¹ (π h₀)) := by
          rw [C.sigAt_aut hπinv, C.sigAt_aut hπinv, hh.2]
        simpa using h1
      · intro h₁ _ h₂ _ heq; exact π⁻¹.injective heq
      · intro h hh
        rw [Finset.mem_filter] at hh
        refine ⟨π h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [C.sigAt_aut hπ, C.sigAt_aut hπ, hh.2]
      · intro h _
        have h1 := hπ.2.2.1 (π⁻¹ h) g
        have h2 : π (π⁻¹ h) = h := by simp
        rw [h2] at h1
        exact h1
    · intro q b hb
      refine Quotient.inductionOn' q (fun g hb => ?_) hb
      exact hπ.2.2.2.1 g b hb
    · exact Quotient.sound (by rw [hπ.2.2.2.2])
  · -- Evaluation agreement: `C'.evalGate interp M ⟦g⟧ = C.evalGate interp M g`.
    intro interp M
    have hevalQ : ∀ q : Q, ∀ g : C.Gate, Quotient.mk bisim g = q →
        C'.evalGate interp M q = C.evalGate interp M g := by
      intro q
      refine C'.acyclic.induction (C := fun q => ∀ g : C.Gate, Quotient.mk bisim g = q →
          C'.evalGate interp M q = C.evalGate interp M g) q fun q ih g hgq => ?_
      subst hgq
      rw [C'.evalGate_eq, C.evalGate_eq]
      change (match C.label g with
        | .var x => M x
        | .const k => k
        | .op b => interp b (Finset.univ.sum fun q' : Q =>
            Multiset.replicate (multQ q' (Quotient.mk bisim g)) (C'.evalGate interp M q'))) = _
      cases hlab : C.label g with
      | var _ => rfl
      | const _ => rfl
      | op b =>
        dsimp only
        congr 1
        -- Partition `Finset.univ : Finset C.Gate` by fibers of `Quotient.mk bisim`.
        rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk bisim) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun q' _ => ?_
        obtain ⟨h₀, rfl⟩ := Quotient.exists_rep q'
        have hfilt_eq : Finset.univ.filter
            (fun h : C.Gate => Quotient.mk bisim h = Quotient.mk bisim h₀) =
            Finset.univ.filter (fun h : C.Gate => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀) := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
          rfl
        rw [hfilt_eq]
        change Multiset.replicate (∑ h ∈ Finset.univ.filter
              (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀), C.mult h g)
            (C'.evalGate interp M (Quotient.mk bisim h₀)) =
          ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
            Multiset.replicate (C.mult h g) (C.evalGate interp M h)
        by_cases hpos : 0 < multQ (Quotient.mk bisim h₀) (Quotient.mk bisim g)
        · have hval : ∀ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
              C.evalGate interp M h = C'.evalGate interp M (Quotient.mk bisim h₀) := by
            intro h hh
            exact (ih (Quotient.mk bisim h₀) hpos h
              (Quotient.sound (Finset.mem_filter.mp hh).2)).symm
          have hsum_eq :
              (∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
                Multiset.replicate (C.mult h g) (C.evalGate interp M h)) =
              ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
                Multiset.replicate (C.mult h g) (C'.evalGate interp M (Quotient.mk bisim h₀)) :=
            Finset.sum_congr rfl fun h hh => by rw [hval h hh]
          rw [hsum_eq]
          clear hsum_eq hval hpos hfilt_eq
          generalize (Finset.univ.filter fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀) = s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihs, Multiset.replicate_add]
        · have h0 : ∑ h ∈ Finset.univ.filter (fun h => C.sigAt (D + 1) h = C.sigAt (D + 1) h₀),
              C.mult h g = 0 := Nat.eq_zero_of_not_pos hpos
          rw [h0, Multiset.replicate_zero]
          symm
          rw [Finset.sum_eq_zero_iff] at h0
          exact Finset.sum_eq_zero fun h hh => by simp [h0 h hh]
    exact hevalQ (Quotient.mk bisim C.output) C.output rfl

/-- **Rigidification Lemma for simple `Circuit`s**: every `G`-symmetric simple `Circuit` `C`
admits a rigid `G`-symmetric `MultiCircuit` `C'` of size `≤ C.size` computing the exact same
function under every symmetric basis interpretation `interp`. -/
theorem Circuit.exists_rigid_equiv {G B X K : Type*} [Group G] [MulAction G X]
    (C : Circuit B X K) (hsym : C.IsSymmetric (G := G)) :
    ∃ C' : MultiCircuit B X K,
      C'.IsRigid ∧
      C'.IsSymmetric (G := G) ∧
      C'.size ≤ C.size ∧
      ∀ (interp : B → Multiset K → K) (M : X → K), C'.eval interp M = C.eval interp M := by
  exact C.toMultiCircuit.exists_rigid_equiv ((C.isSymmetric_iff_toMultiCircuit (G := G)).mp hsym)

end

end Papers.lipics_itcs_2022_52
