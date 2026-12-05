module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paskal Piperkov, Iliya Bouyukliev, Stefka
   Bouyuklieva, "An Algorithm for Computing the Covering Radius of a Linear Code Based on
   Vilenkin-Chrestenson Transform", arXiv:2202.12111 (v1), https://arxiv.org/abs/2202.12111.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2202_12111.Preliminaries
public import Papers.arxiv_2202_12111.PrimeCovering
public import Papers.arxiv_2202_12111.SimplexAndReduced
public import Papers.arxiv_2202_12111.VilenkinTransform

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Covering Radius of Linear Codes over Composite Finite Fields via Trace Transform

Formalizes Section 5 of Piperkov, Bouyukliev, and Bouyuklieva (`arXiv:2202.12111v1`) in Lean with
standard axioms: the trace kernel and Trace transform over a finite extension of a prime field, the
recursive Kronecker-product trace matrix `T_s` and truth-table relation, trace surjectivity and
kernel orthogonality, the double Trace-transform characterization of covering radius in both odd and
even characteristic, proportionality invariance and integrality of the transform, the
reduced-distribution block-matrix representation, and projective reduction to simplex columns.

## Main declarations

* `Papers.arxiv_2202_12111.traceKernel`,
  `Papers.arxiv_2202_12111.traceTransform`,
  `Papers.arxiv_2202_12111.lexFieldIndex`,
  `Papers.arxiv_2202_12111.traceBaseMatrix`,
  `Papers.arxiv_2202_12111.traceMatrixRec`,
  `Papers.arxiv_2202_12111.truthTableField`,
  `Papers.arxiv_2202_12111.truthTableField_traceTransform`:
  trace kernel `τ_ω(x) = ζ^(Tr(ω · x))`, Trace transform, recursive Kronecker matrices `T_s`,
  truth-table identity, and specialization to `ZMod p`.
* `Papers.arxiv_2202_12111.trace_to_zmod_surjective`,
  `Papers.arxiv_2202_12111.card_filter_trace_eq`,
  `Papers.arxiv_2202_12111.card_filter_erase_zero_trace_eq`,
  `Papers.arxiv_2202_12111.sum_traceKernel_base`,
  `Papers.arxiv_2202_12111.sum_traceKernel_succ`,
  `Papers.arxiv_2202_12111.sum_traceKernel_eq`,
  `Papers.arxiv_2202_12111.traceTransform_traceTransform_pow`:
  surjectivity and fiber sizes of the field trace, character orthogonality, and double-transform
  power formula.
* `Papers.arxiv_2202_12111.traceTransform_pow_charFunParityCheck_eq_mul_card`,
  `Papers.arxiv_2202_12111.traceTransform_pow_charFunParityCheck_ne_zero_iff`,
  `Papers.arxiv_2202_12111.traceTransform_pow_charFunParityCheck_ne_zero_succ`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_traceTransform_odd`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_traceTransform_odd_of_linearIndependent`:
  odd-characteristic covering-radius characterization via iterated Trace transforms.
* `Papers.arxiv_2202_12111.traceEvenPartialSum`,
  `Papers.arxiv_2202_12111.traceTransform_traceEvenPartialSum_eq`,
  `Papers.arxiv_2202_12111.traceTransform_traceEvenPartialSum_ne_zero_iff`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_traceTransform_even`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_traceTransform_even_of_linearIndependent`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_traceTransform_even_Icc`:
  even-characteristic covering-radius characterization via cumulative transform powers.
* `Papers.arxiv_2202_12111.traceTransform_zero_of_smul_invariant`,
  `Papers.arxiv_2202_12111.sum_units_field_pow_trace`,
  `Papers.arxiv_2202_12111.traceTransform_simplexCol_of_smul_invariant`,
  `Papers.arxiv_2202_12111.traceTransform_smul_invariant`,
  `Papers.arxiv_2202_12111.traceTransformInt`,
  `Papers.arxiv_2202_12111.traceTransform_eq_int_of_smul_invariant`,
  `Papers.arxiv_2202_12111.traceTransform_simplexCol_eq_reducedDist`,
  `Papers.arxiv_2202_12111.reducedBlockMatrix_mulVec_eq_traceTransform`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_traceTransform_odd_simplexCols`,
  `Papers.arxiv_2202_12111.coveringRadius_eq_sInf_traceTransform_even_simplexCols`:
  nonzero-scalar invariance, integrality, unit-orbit trace sums, reduced-distribution block
  representation, and projective covering-radius corollaries.

## Source correspondence

* `main.tex`, Section 5 (lines 568--706):
  * Trace kernel, transform, and recursive matrix `T_s`: `traceKernel`, `traceTransform`,
    `lexFieldIndex`, `traceBaseMatrix`, `traceMatrixRec`, `truthTableField`,
    `truthTableField_traceTransform`.
  * Trace fiber counting and orthogonality lemma: `trace_to_zmod_surjective`,
    `card_filter_trace_eq`, `card_filter_erase_zero_trace_eq`, `sum_traceKernel_base`,
    `sum_traceKernel_succ`, `sum_traceKernel_eq`, `traceTransform_traceTransform_pow`.
  * Odd-characteristic covering radius: `traceTransform_pow_charFunParityCheck_eq_mul_card`,
    `traceTransform_pow_charFunParityCheck_ne_zero_iff`,
    `traceTransform_pow_charFunParityCheck_ne_zero_succ`,
    `coveringRadius_eq_sInf_traceTransform_odd`.
  * Even-characteristic covering radius: `traceEvenPartialSum`,
    `traceTransform_traceEvenPartialSum_eq`, `traceTransform_traceEvenPartialSum_ne_zero_iff`,
    `coveringRadius_eq_sInf_traceTransform_even`, `coveringRadius_eq_sInf_traceTransform_even_Icc`.
  * Symmetry, integrality, unit-orbit sums, and reduced distribution:
    `traceTransform_zero_of_smul_invariant`, `sum_units_field_pow_trace`,
    `traceTransform_simplexCol_of_smul_invariant`, `traceTransform_smul_invariant`,
    `traceTransformInt`, `traceTransform_eq_int_of_smul_invariant`,
    `traceTransform_simplexCol_eq_reducedDist`, `reducedBlockMatrix_mulVec_eq_traceTransform`,
    `coveringRadius_eq_sInf_traceTransform_odd_simplexCols`,
    `coveringRadius_eq_sInf_traceTransform_even_simplexCols`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12111

open scoped Kronecker Matrix
open Finset Matrix TauCeti

/-! ### 1. Trace Kernel, Transform, and Recursive Matrix `T_s` -/

section TraceKernelAndTransform

/-- The trace kernel `τ_ω(x) = ζ ^ (Tr_{F / F_p}(ω · x)).val` on `Fin s → F`, where `F` is a
finite field extension of `ZMod p`. -/
noncomputable def traceKernel (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (ω x : Fin s → F) : ℂ :=
  ζ ^ (Algebra.trace (ZMod p) F (ω ⬝ᵥ x)).val

/-- Definitional expansion of `traceKernel`. -/
theorem traceKernel_def (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (ω x : Fin s → F) :
    traceKernel ζ p ω x = ζ ^ (Algebra.trace (ZMod p) F (ω ⬝ᵥ x)).val := rfl

/-- When `ζ ^ p = 1` (`p ≠ 0`), `traceKernel ζ p ω x` agrees with the additive character
`AddChar.zmodChar p hζ` evaluated on `Algebra.trace (ZMod p) F (ω ⬝ᵥ x)`. -/
theorem traceKernel_eq_zmodChar (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {s : ℕ} (ω x : Fin s → F) :
    traceKernel ζ p ω x = AddChar.zmodChar p hζ (Algebra.trace (ZMod p) F (ω ⬝ᵥ x)) := by
  rw [traceKernel_def, AddChar.zmodChar_apply]

/-- Symmetry of the trace kernel: `τ_ω(x) = τ_x(ω)`. -/
theorem traceKernel_comm (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (ω x : Fin s → F) :
    traceKernel ζ p ω x = traceKernel ζ p x ω := by
  simp only [traceKernel_def, dotProduct_comm]

/-- Right additivity of the trace kernel when `ζ ^ p = 1`. -/
theorem traceKernel_add_right (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {s : ℕ} (ω x y : Fin s → F) :
    traceKernel ζ p ω x * traceKernel ζ p ω y = traceKernel ζ p ω (x + y) := by
  simp only [traceKernel_eq_zmodChar ζ p hζ, dotProduct_add, map_add, AddChar.map_add_eq_mul]

/-- Left additivity of the trace kernel when `ζ ^ p = 1`. -/
theorem traceKernel_add_left (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {s : ℕ} (ω η x : Fin s → F) :
    traceKernel ζ p ω x * traceKernel ζ p η x = traceKernel ζ p (ω + η) x := by
  simp only [traceKernel_eq_zmodChar ζ p hζ, add_dotProduct, map_add, AddChar.map_add_eq_mul]

/-- Scalar symmetry `τ_{u • ω}(x) = τ_ω(u • x)`. -/
theorem traceKernel_smul_left (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (u : F) (ω x : Fin s → F) :
    traceKernel ζ p (u • ω) x = traceKernel ζ p ω (u • x) := by
  simp only [traceKernel_def, smul_dotProduct, dotProduct_smul]

/-- Value of the trace kernel at `0` on the right. -/
@[simp]
theorem traceKernel_zero_right (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (ω : Fin s → F) : traceKernel ζ p ω 0 = 1 := by
  simp [traceKernel_def]

/-- Value of the trace kernel at `0` on the left. -/
@[simp]
theorem traceKernel_zero_left (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (x : Fin s → F) : traceKernel ζ p 0 x = 1 := by
  simp [traceKernel_def]

/-- Value of the trace kernel on length-`1` vectors. -/
@[simp]
theorem traceKernel_singleton (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] (u v : F) :
    traceKernel ζ p ![u] ![v] = ζ ^ (Algebra.trace (ZMod p) F (u * v)).val := by
  simp [traceKernel_def]

/-- Splitting `traceKernel` under `Fin.cons` when `ζ ^ p = 1`. -/
theorem traceKernel_cons (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {s : ℕ} (u v : F)
    (ω x : Fin s → F) :
    traceKernel ζ p (Fin.cons u ω) (Fin.cons v x) =
      ζ ^ (Algebra.trace (ZMod p) F (u * v)).val * traceKernel ζ p ω x := by
  have hdot : Fin.cons u ω ⬝ᵥ Fin.cons v x = u * v + ω ⬝ᵥ x := by
    simp [dotProduct, Fin.sum_univ_succ]
  rw [traceKernel_eq_zmodChar ζ p hζ, hdot, map_add, AddChar.map_add_eq_mul,
    AddChar.zmodChar_apply, ← traceKernel_eq_zmodChar ζ p hζ]

/-- Splitting `traceKernel` under `Fin.cons` into length-`1` and length-`s` kernels. -/
theorem traceKernel_cons_eq_mul (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {s : ℕ} (u v : F)
    (ω x : Fin s → F) :
    traceKernel ζ p (Fin.cons u ω) (Fin.cons v x) =
      traceKernel ζ p ![u] ![v] * traceKernel ζ p ω x := by
  rw [traceKernel_cons ζ p hζ, traceKernel_singleton]

/-- Product of `traceKernel` values over a finite index set equals the kernel at the sum. -/
theorem traceKernel_prod (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {s : ℕ} {ι : Type*}
    (ω : Fin s → F) (t : Finset ι) (xs : ι → Fin s → F) :
    ∏ i ∈ t, traceKernel ζ p ω (xs i) = traceKernel ζ p ω (∑ i ∈ t, xs i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, traceKernel_add_right ζ p hζ]

/-- On the prime field `ZMod p` with `ζ ^ p = 1`, `traceKernel` coincides with
`vilenkinKernel`. -/
theorem traceKernel_zmod_eq_vilenkinKernel (ζ : ℂ) (p : ℕ) [Fact (Nat.Prime p)]
    (hζ : ζ ^ p = 1) {s : ℕ} (ω x : Fin s → ZMod p) :
    traceKernel ζ p ω x = vilenkinKernel ζ p ω x := by
  rw [traceKernel_eq_zmodChar ζ p hζ, Algebra.trace_self_apply,
    ← vilenkinKernel_eq_zmodChar ζ p hζ]

/-- The Trace transform `ĥ(ω) = ∑ x, h(x) τ_ω(x)` of a function `h : (Fin s → F) → ℂ`. -/
noncomputable def traceTransform (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (h : (Fin s → F) → ℂ) (ω : Fin s → F) : ℂ :=
  ∑ x : Fin s → F, h x * traceKernel ζ p ω x

/-- Definitional expansion of `traceTransform`. -/
theorem traceTransform_def (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (h : (Fin s → F) → ℂ) (ω : Fin s → F) :
    traceTransform ζ p h ω = ∑ x : Fin s → F, h x * traceKernel ζ p ω x := rfl

/-- The Trace transform of `0` is `0`. -/
@[simp]
theorem traceTransform_zero (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} : traceTransform ζ p (0 : (Fin s → F) → ℂ) = 0 := by
  ext ω; simp [traceTransform_def]

/-- Additivity of the Trace transform. -/
theorem traceTransform_add (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (h₁ h₂ : (Fin s → F) → ℂ) :
    traceTransform ζ p (h₁ + h₂) = traceTransform ζ p h₁ + traceTransform ζ p h₂ := by
  ext ω; simp [traceTransform_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of the Trace transform. -/
theorem traceTransform_smul (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} (c : ℂ) (h : (Fin s → F) → ℂ) :
    traceTransform ζ p (c • h) = c • traceTransform ζ p h := by
  ext ω; simp [traceTransform_def, mul_assoc, Finset.mul_sum]

/-- Compatibility of `traceTransform` with finite sums of functions. -/
theorem traceTransform_sum (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [Algebra (ZMod p) F] {s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → (Fin s → F) → ℂ) :
    traceTransform ζ p (∑ i ∈ t, f i) = ∑ i ∈ t, traceTransform ζ p (f i) := by
  ext ω
  simp only [traceTransform_def, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- On the prime field `ZMod p` with `ζ ^ p = 1`, `traceTransform` coincides with
`vilenkinTransform`. -/
theorem traceTransform_zmod_eq_vilenkinTransform (ζ : ℂ) (p : ℕ) [Fact (Nat.Prime p)]
    (hζ : ζ ^ p = 1) {s : ℕ} (h : (Fin s → ZMod p) → ℂ) (ω : Fin s → ZMod p) :
    traceTransform ζ p h ω = vilenkinTransform ζ p h ω := by
  simp only [traceTransform_def, vilenkinTransform_def,
    traceKernel_zmod_eq_vilenkinKernel ζ p hζ]

/-- Nonzero-scalar invariance of the Trace transform: if `h(u • x) = h(x)` for all `u ≠ 0` in
`F`, then `ĥ(u • ω) = ĥ(ω)` for all `u ≠ 0`. -/
theorem traceTransform_smul_invariant
    {F : Type*} [Field F] [Fintype F] {p s : ℕ} [Algebra (ZMod p) F]
    {ζ : ℂ} (h : (Fin s → F) → ℂ)
    (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x)
    (u : F) (hu : u ≠ 0) (ω : Fin s → F) :
    traceTransform ζ p h (u • ω) = traceTransform ζ p h ω := by
  let e : (Fin s → F) ≃ (Fin s → F) :=
    { toFun := fun x ↦ u • x
      invFun := fun x ↦ u⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ hu x
      right_inv := fun x ↦ smul_inv_smul₀ hu x }
  rw [traceTransform_def, traceTransform_def]
  calc
    ∑ x : Fin s → F, h x * traceKernel ζ p (u • ω) x
      = ∑ x : Fin s → F, h (u • x) * traceKernel ζ p ω (u • x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [h_inv u x hu, traceKernel_smul_left]
    _ = ∑ y : Fin s → F, h y * traceKernel ζ p ω y :=
          Fintype.sum_equiv e (fun x ↦ h (u • x) * traceKernel ζ p ω (u • x))
            (fun y ↦ h y * traceKernel ζ p ω y) (fun _ ↦ rfl)

/-- Lexicographical enumeration `(Fin s → F) ≃ Fin (q ^ s)` induced by a field enumeration
`α : Fin q ≃ F`. -/
def lexFieldIndex {F : Type*} {q : ℕ} (α : Fin q ≃ F) :
    (s : ℕ) → (Fin s → F) ≃ Fin (q ^ s)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun _ ↦ (finCongr (pow_zero q)).injective (Subsingleton.elim _ _) }
  | s + 1 =>
    (Fin.consEquiv fun _ : Fin (s + 1) ↦ F).symm.trans
      ((Equiv.prodCongr α.symm (lexFieldIndex α s)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)))

/-- In dimension `0`, `lexFieldIndex α 0` maps the unique vector to `0`. -/
theorem lexFieldIndex_zero {F : Type*} {q : ℕ} (α : Fin q ≃ F) (ω : Fin 0 → F) :
    lexFieldIndex α 0 ω = 0 := rfl

/-- Recursive unfolding of `lexFieldIndex α` at `s + 1`. -/
theorem lexFieldIndex_succ {F : Type*} {q : ℕ} (α : Fin q ≃ F) (s : ℕ)
    (ω : Fin (s + 1) → F) :
    lexFieldIndex α (s + 1) ω =
      (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (α.symm (ω 0), lexFieldIndex α s (Fin.tail ω)) := rfl

/-- `lexFieldIndex α` applied to `Fin.cons u ω`. -/
@[simp]
theorem lexFieldIndex_cons {F : Type*} {q : ℕ} (α : Fin q ≃ F) (s : ℕ) (u : F)
    (ω : Fin s → F) :
    lexFieldIndex α (s + 1) (Fin.cons u ω) =
      (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (α.symm u, lexFieldIndex α s ω) := by
  simp [lexFieldIndex_succ]

/-- The base `q × q` trace transform matrix `T_1` with `(i, j)`-entry
`ζ ^ (Tr(α i * α j)).val`. -/
noncomputable def traceBaseMatrix (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ ζ ^ (Algebra.trace (ZMod p) F (α i * α j)).val

/-- Entry formula for `traceBaseMatrix`. -/
@[simp, grind =]
theorem traceBaseMatrix_apply (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) (i j : Fin q) :
    traceBaseMatrix ζ p α i j = ζ ^ (Algebra.trace (ZMod p) F (α i * α j)).val := rfl

/-- Symmetry of the base matrix `T_1`. -/
theorem traceBaseMatrix_transpose (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) :
    (traceBaseMatrix ζ p α)ᵀ = traceBaseMatrix ζ p α := by
  ext i j; simp [mul_comm]

/-- Recursive `q ^ s × q ^ s` trace transform matrix `T_s`, defined by `T_0 = (1)` and
`T_{s+1} = T_1 ⊗ T_s` via `finProdFinEquiv`. -/
noncomputable def traceMatrixRec (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) :
    (s : ℕ) → Matrix (Fin (q ^ s)) (Fin (q ^ s)) ℂ
  | 0 => Matrix.of fun _ _ ↦ 1
  | s + 1 =>
    let e := finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)
    Matrix.reindex e e (traceBaseMatrix ζ p α ⊗ₖ traceMatrixRec ζ p α s)

/-- Base case `s = 0` of `traceMatrixRec`. -/
@[simp]
theorem traceMatrixRec_zero (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) (i j : Fin (q ^ 0)) :
    traceMatrixRec ζ p α 0 i j = 1 := rfl

/-- Recursive step `s + 1` of `traceMatrixRec`. -/
theorem traceMatrixRec_succ (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) (s : ℕ) :
    traceMatrixRec ζ p α (s + 1) =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (finProdFinEquiv.trans (finCongr (pow_succ' q s).symm))
        (traceBaseMatrix ζ p α ⊗ₖ traceMatrixRec ζ p α s) := rfl

/-- The `(lexFieldIndex α s ω, lexFieldIndex α s x)`-entry of `traceMatrixRec ζ p α s` equals
`traceKernel ζ p ω x` when `ζ ^ p = 1`. -/
theorem traceMatrixRec_lexFieldIndex (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {q : ℕ} (α : Fin q ≃ F) (s : ℕ)
    (ω x : Fin s → F) :
    traceMatrixRec ζ p α s (lexFieldIndex α s ω) (lexFieldIndex α s x) =
      traceKernel ζ p ω x := by
  induction s with
  | zero =>
    simp only [traceMatrixRec, Matrix.of_apply]
    rw [Subsingleton.elim x 0, traceKernel_zero_right]
  | succ s ih =>
    rw [traceMatrixRec_succ, lexFieldIndex_succ, lexFieldIndex_succ]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, traceBaseMatrix_apply, Equiv.apply_symm_apply, ih]
    conv_rhs => rw [← Fin.cons_self_tail ω, ← Fin.cons_self_tail x, traceKernel_cons ζ p hζ]

/-- Symmetry of every recursive trace matrix `T_s`. -/
theorem traceMatrixRec_transpose (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) (s : ℕ) :
    (traceMatrixRec ζ p α s)ᵀ = traceMatrixRec ζ p α s := by
  induction s with
  | zero => ext i j; rfl
  | succ s ih =>
    ext i j
    simp only [Matrix.transpose_apply, traceMatrixRec_succ, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have hbase := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ ↦
      M ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm j).1
        ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm i).1)
      (traceBaseMatrix_transpose ζ p α)
    have hrec := congrArg (fun M : Matrix (Fin (q ^ s)) (Fin (q ^ s)) ℂ ↦
      M ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm j).2
        ((finProdFinEquiv.trans (finCongr (pow_succ' q s).symm)).symm i).2) ih
    dsimp only [Matrix.transpose_apply] at hbase hrec
    rw [hbase, hrec]

/-- Under `finCongr (pow_one q)`, `traceMatrixRec ζ p α 1` equals `traceBaseMatrix ζ p α`. -/
theorem traceMatrixRec_one (ζ : ℂ) {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] {q : ℕ} (α : Fin q ≃ F) :
    Matrix.reindex (finCongr (pow_one q)) (finCongr (pow_one q))
      (traceMatrixRec ζ p α 1) = traceBaseMatrix ζ p α := by
  ext i j
  have hcoord : ∀ k : Fin q,
      finProdFinEquiv.symm
        (finCongr (pow_succ' q 0) (finCongr (pow_one q).symm k)) = (k, 0) := fun k ↦ by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, Fin.val_zero,
      pow_zero, one_mul, zero_add]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, traceMatrixRec_succ,
    Equiv.symm_trans_apply, finCongr_symm, hcoord, Matrix.kroneckerMap_apply,
    traceMatrixRec_zero, mul_one]

/-- The lexicographical truth table `TT(h) : Fin (q ^ s) → ℂ` of `h : (Fin s → F) → ℂ`
with respect to `α : Fin q ≃ F`. -/
def truthTableField {F : Type*} {q : ℕ} (α : Fin q ≃ F) {s : ℕ} (h : (Fin s → F) → ℂ) :
    Fin (q ^ s) → ℂ :=
  fun i ↦ h ((lexFieldIndex α s).symm i)

/-- Definitional expansion of `truthTableField`. -/
theorem truthTableField_def {F : Type*} {q : ℕ} (α : Fin q ≃ F) {s : ℕ}
    (h : (Fin s → F) → ℂ) (i : Fin (q ^ s)) :
    truthTableField α h i = h ((lexFieldIndex α s).symm i) := rfl

/-- Evaluating `truthTableField α h` at `lexFieldIndex α s x` recovers `h x`. -/
@[simp, grind =]
theorem truthTableField_lexFieldIndex {F : Type*} {q : ℕ} (α : Fin q ≃ F) {s : ℕ}
    (h : (Fin s → F) → ℂ) (x : Fin s → F) :
    truthTableField α h (lexFieldIndex α s x) = h x := by
  simp [truthTableField_def]

/-- Matrix-vector identity `TT(ĥ) = T_s · TT(h)` for the Trace transform when `ζ ^ p = 1`. -/
theorem truthTableField_traceTransform (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) {q : ℕ} (α : Fin q ≃ F)
    {s : ℕ} (h : (Fin s → F) → ℂ) :
    truthTableField α (traceTransform ζ p h) =
      traceMatrixRec ζ p α s *ᵥ truthTableField α h := by
  ext i
  rw [truthTableField_def, traceTransform_def, Matrix.mulVec_apply_eq_sum]
  rw [Fintype.sum_equiv (lexFieldIndex α s).symm
    (fun j ↦ traceMatrixRec ζ p α s i j * truthTableField α h j)
    (fun x ↦ h x * traceKernel ζ p ((lexFieldIndex α s).symm i) x)]
  intro j
  conv_lhs =>
    rw [← (lexFieldIndex α s).apply_symm_apply i, ← (lexFieldIndex α s).apply_symm_apply j,
      traceMatrixRec_lexFieldIndex ζ p hζ, truthTableField_lexFieldIndex, mul_comm]

end TraceKernelAndTransform

/-! ### 2. Trace Surjectivity, Fiber Sizes, and Orthogonality Lemma -/

section TraceOrthogonality

private lemma charP_of_algebra_zmod (F : Type*) [Field F] (p : ℕ) [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] : CharP F p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p

private lemma ringChar_eq_of_algebra_zmod (F : Type*) [Field F] (p : ℕ) [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] : ringChar F = p :=
  ringChar.eq_iff.mpr (charP_of_algebra_zmod F p)

private lemma trace_ne_zero_aux (F : Type*) [Field F] [Finite F] (q : ℕ)
    (hq : q = ringChar F) [Algebra (ZMod q) F] :
    ∃ b : F, Algebra.trace (ZMod q) F (1 * b) ≠ 0 := by
  subst hq
  exact FiniteField.trace_to_zmod_nondegenerate F one_ne_zero

/-- The trace map `Algebra.trace (ZMod p) F : F → ZMod p` is surjective for any finite field
`F` extending `ZMod p` (`p` prime). -/
theorem trace_to_zmod_surjective (F : Type*) [Field F] [Finite F] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) F] :
    Function.Surjective (Algebra.trace (ZMod p) F) := by
  obtain ⟨b, hb⟩ := trace_ne_zero_aux F p (ringChar_eq_of_algebra_zmod F p).symm
  rw [one_mul] at hb
  intro a
  refine ⟨(a * (Algebra.trace (ZMod p) F b)⁻¹) • b, ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one]

private lemma finrank_ker_trace_eq (F : Type*) [Field F] [Finite F] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) F] :
    Module.finrank (ZMod p) (LinearMap.ker (Algebra.trace (ZMod p) F)) =
      Module.finrank (ZMod p) F - 1 := by
  have hdim := (Algebra.trace (ZMod p) F).finrank_range_add_finrank_ker
  have hrange : LinearMap.range (Algebra.trace (ZMod p) F) = ⊤ :=
    LinearMap.range_eq_top.mpr (trace_to_zmod_surjective F p)
  rw [hrange, finrank_top, Module.finrank_self] at hdim
  omega

/-- Every fiber of `Algebra.trace (ZMod p) F` has size `p ^ (Module.finrank (ZMod p) F - 1)`. -/
theorem card_filter_trace_eq (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] (a : ZMod p) :
    (Finset.univ.filter fun w : F ↦ Algebra.trace (ZMod p) F w = a).card =
      p ^ (Module.finrank (ZMod p) F - 1) := by
  classical
  obtain ⟨w₀, hw₀⟩ := trace_to_zmod_surjective F p a
  let e : {w : F // Algebra.trace (ZMod p) F w = a} ≃
      LinearMap.ker (Algebra.trace (ZMod p) F) :=
    { toFun := fun w ↦ ⟨w.1 - w₀, by
        rw [LinearMap.mem_ker, map_sub, w.2, hw₀, sub_self]⟩
      invFun := fun k ↦ ⟨k.1 + w₀, by
        rw [map_add, (LinearMap.mem_ker.mp k.2), zero_add, hw₀]⟩
      left_inv := fun w ↦ Subtype.ext (sub_add_cancel w.1 w₀)
      right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 w₀) }
  have hcard_ker : Nat.card (LinearMap.ker (Algebra.trace (ZMod p) F)) =
      p ^ (Module.finrank (ZMod p) F - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), finrank_ker_trace_eq F p,
      Nat.card_eq_fintype_card, ZMod.card]
  have hcard_sub : (Finset.univ.filter fun w : F ↦ Algebra.trace (ZMod p) F w = a).card =
      Nat.card {w : F // Algebra.trace (ZMod p) F w = a} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_sub, Nat.card_congr e, hcard_ker]

/-- Nonzero-field fiber counts of `Algebra.trace (ZMod p) F`: `p ^ (l - 1) - 1` at `0` and
`p ^ (l - 1)` at each nonzero `a : ZMod p`, where `l = Module.finrank (ZMod p) F`. -/
theorem card_filter_erase_zero_trace_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) F] (a : ZMod p) :
    ((Finset.univ.erase (0 : F)).filter fun w : F ↦ Algebra.trace (ZMod p) F w = a).card =
      if a = 0 then p ^ (Module.finrank (ZMod p) F - 1) - 1
      else p ^ (Module.finrank (ZMod p) F - 1) := by
  have hfilt : (Finset.univ.erase (0 : F)).filter (fun w : F ↦ Algebra.trace (ZMod p) F w = a) =
      (Finset.univ.filter (fun w : F ↦ Algebra.trace (ZMod p) F w = a)).erase 0 := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
  rw [hfilt]
  by_cases ha : a = 0
  · subst ha
    have hmem : (0 : F) ∈ Finset.univ.filter fun w : F ↦ Algebra.trace (ZMod p) F w = 0 := by
      simp
    simp [Finset.card_erase_of_mem hmem, card_filter_trace_eq F p 0]
  · have hnot : (0 : F) ∉ Finset.univ.filter fun w : F ↦ Algebra.trace (ZMod p) F w = a := by
      simp [Ne.symm ha]
    rw [Finset.erase_eq_of_notMem hnot, card_filter_trace_eq F p a]
    simp [ha]

/-- One-dimensional trace character orthogonality over `F` for a primitive `p`-th root of unity
`ζ`. -/
theorem sum_field_pow_trace (ζ : ℂ) {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) F] (hζ : IsPrimitiveRoot ζ p) (u : F) :
    ∑ i : F, ζ ^ (Algebra.trace (ZMod p) F (i * u)).val =
      if u = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    have hbij : ∑ i : F, ζ ^ (Algebra.trace (ZMod p) F (i * u)).val =
        ∑ w : F, ζ ^ (Algebra.trace (ZMod p) F w).val :=
      Fintype.sum_equiv (Equiv.mulRight₀ u hu)
        (fun i ↦ ζ ^ (Algebra.trace (ZMod p) F (i * u)).val)
        (fun w ↦ ζ ^ (Algebra.trace (ZMod p) F w).val) (fun _ ↦ rfl)
    rw [hbij]
    have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset F))
      (t := (Finset.univ : Finset (ZMod p))) (g := fun w : F ↦ Algebra.trace (ZMod p) F w)
      (fun _ _ ↦ Finset.mem_univ _) (fun w ↦ ζ ^ (Algebra.trace (ZMod p) F w).val)
    rw [← hpart]
    have hsum :
        ∑ a : ZMod p, ∑ w ∈ Finset.univ.filter (fun w : F ↦ Algebra.trace (ZMod p) F w = a),
            ζ ^ (Algebra.trace (ZMod p) F w).val =
          (p ^ (Module.finrank (ZMod p) F - 1) : ℂ) * ∑ a : ZMod p, ζ ^ a.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hconst :
          ∑ w ∈ Finset.univ.filter (fun w : F ↦ Algebra.trace (ZMod p) F w = a),
              ζ ^ (Algebra.trace (ZMod p) F w).val =
            ∑ _w ∈ Finset.univ.filter (fun w : F ↦ Algebra.trace (ZMod p) F w = a),
              ζ ^ a.val :=
        Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
      rw [hconst, Finset.sum_const, card_filter_trace_eq F p a, nsmul_eq_mul]
      push_cast
      rfl
    have hprim : ∑ a : ZMod p, ζ ^ a.val = 0 := by
      have h1 := sum_zmod_pow_mul ζ p hζ 1
      have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
      simp only [h1ne, ↓reduceIte] at h1
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans h1
      rw [ZMod.val_one'' (Fact.out : Nat.Prime p).ne_one, mul_one]
    rw [hsum, hprim, mul_zero]

/-- Base case `s = 1` of the trace kernel orthogonality sum. -/
theorem sum_traceKernel_base (ζ : ℂ) {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) F] (hζ : IsPrimitiveRoot ζ p) (x : Fin 1 → F) :
    ∑ ω : Fin 1 → F, traceKernel ζ p ω x = if x = 0 then (Fintype.card F : ℂ) else 0 := by
  have heq : x = 0 ↔ x 0 = 0 := by simp [funext_iff, Fin.forall_fin_one]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) F)
    (fun ω ↦ traceKernel ζ p ω x)
    (fun i : F ↦ ζ ^ (Algebra.trace (ZMod p) F (i * x 0)).val)
    (fun ω ↦ by simp [traceKernel_def, dotProduct]),
    sum_field_pow_trace ζ p hζ]
  simp [heq]

/-- Inductive factorization of the trace kernel sum over `Fin (s + 1) → F`. -/
theorem sum_traceKernel_succ (ζ : ℂ) {F : Type*} [Field F] [Fintype F] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] (hζ : ζ ^ p = 1) (s : ℕ) (x : Fin (s + 1) → F) :
    ∑ ω : Fin (s + 1) → F, traceKernel ζ p ω x =
      (∑ i : F, ζ ^ (Algebra.trace (ZMod p) F (i * x 0)).val) *
        ∑ ω' : Fin s → F, traceKernel ζ p ω' (Fin.tail x) := by
  rw [Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (s + 1) ↦ F).symm
    (fun ω ↦ traceKernel ζ p ω x)
    (fun p₀ : F × (Fin s → F) ↦
      ζ ^ (Algebra.trace (ZMod p) F (p₀.1 * x 0)).val * traceKernel ζ p p₀.2 (Fin.tail x))]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  · intro ω
    simp only [Fin.consEquiv_symm_apply]
    conv_lhs => rw [← Fin.cons_self_tail ω, ← Fin.cons_self_tail x, traceKernel_cons ζ p hζ]

/-- Orthogonality of trace characters over a finite field `F` extending `ZMod p`: for any
primitive `p`-th root of unity `ζ`, `∑ ω, τ_ω(x)` equals `|F| ^ s` if `x = 0` and `0`
otherwise. -/
theorem sum_traceKernel_eq (ζ : ℂ) {F : Type*} [Field F] [Fintype F] [DecidableEq F] (p : ℕ)
    [Fact (Nat.Prime p)] [Algebra (ZMod p) F] (hζ : IsPrimitiveRoot ζ p) (s : ℕ)
    (x : Fin s → F) :
    ∑ ω : Fin s → F, traceKernel ζ p ω x = if x = 0 then (Fintype.card F : ℂ) ^ s else 0 := by
  induction s with
  | zero =>
    have hx : x = 0 := funext fun i ↦ i.elim0
    simp [traceKernel_def, hx]
  | succ s ih =>
    rw [sum_traceKernel_succ ζ p hζ.pow_eq_one, sum_field_pow_trace ζ p hζ, ih]
    have hx : x = 0 ↔ x 0 = 0 ∧ Fin.tail x = 0 := by
      rw [funext_iff, Fin.forall_fin_succ, funext_iff]
      rfl
    by_cases h0 : x 0 = 0 <;> by_cases htail : Fin.tail x = 0
    · have hxeq : x = 0 := hx.mpr ⟨h0, htail⟩
      simp only [h0, ↓reduceIte, htail]
      simp [hxeq, pow_succ']
    · have hxne : x ≠ 0 := fun h ↦ htail (hx.mp h).2
      simp [htail, hxne]
    · have hxne : x ≠ 0 := fun h ↦ h0 (hx.mp h).1
      simp [h0, hxne]
    · have hxne : x ≠ 0 := fun h ↦ h0 (hx.mp h).1
      simp [h0, hxne]

/-- Double Trace-transform power identity: for any `j : ℕ`, the Trace transform of
`ω ↦ (ĥ(ω)) ^ j` at `y` counts `j`-tuples `(x_1, ..., x_j)` summing to `-y`, weighted by
`|F| ^ s * ∏ i, h(x_i)`. -/
theorem traceTransform_traceTransform_pow (ζ : ℂ) {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (p : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) F]
    (hζ : IsPrimitiveRoot ζ p) {s : ℕ} (h : (Fin s → F) → ℂ) (j : ℕ) (y : Fin s → F) :
    traceTransform ζ p (fun ω ↦ (traceTransform ζ p h ω) ^ j) y =
      (Fintype.card F : ℂ) ^ s * ∑ xs : Fin j → (Fin s → F),
        if (∑ i : Fin j, xs i) + y = 0 then ∏ i : Fin j, h (xs i) else 0 := by
  have hpow (ω : Fin s → F) :
      (traceTransform ζ p h ω) ^ j =
        ∑ xs : Fin j → (Fin s → F),
          (∏ i : Fin j, h (xs i)) * traceKernel ζ p ω (∑ i : Fin j, xs i) := by
    rw [traceTransform_def, Finset.sum_pow', Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    rw [Finset.prod_mul_distrib, traceKernel_prod ζ p hζ.pow_eq_one]
  simp_rw [hpow]
  rw [traceTransform_def]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  calc
    ∑ xs : Fin j → (Fin s → F), ∑ ω : Fin s → F,
        (∏ i : Fin j, h (xs i)) *
          (traceKernel ζ p ω (∑ i : Fin j, xs i) * traceKernel ζ p y ω)
      = ∑ xs : Fin j → (Fin s → F), (∏ i : Fin j, h (xs i)) *
          ∑ ω : Fin s → F, traceKernel ζ p ω ((∑ i : Fin j, xs i) + y) := by
        refine Finset.sum_congr rfl fun xs _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [traceKernel_comm ζ p y ω, traceKernel_add_right ζ p hζ.pow_eq_one]
    _ = ∑ xs : Fin j → (Fin s → F), (∏ i : Fin j, h (xs i)) *
          (if (∑ i : Fin j, xs i) + y = 0 then (Fintype.card F : ℂ) ^ s else 0) := by
        refine Finset.sum_congr rfl fun xs _ ↦ ?_
        rw [sum_traceKernel_eq ζ p hζ]
    _ = (Fintype.card F : ℂ) ^ s * ∑ xs : Fin j → (Fin s → F),
          if (∑ i : Fin j, xs i) + y = 0 then ∏ i : Fin j, h (xs i) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xs _ ↦ ?_
        split_ifs <;> ring

end TraceOrthogonality

/-! ### 3. Odd-Characteristic Covering Radius via Trace Transform -/

section OddCharacteristicCovering

private lemma field_two_ne_zero_of_prime_ne_two {F : Type*} [Field F] {p : ℕ}
    [Fact (Nat.Prime p)] [Algebra (ZMod p) F] (hp_odd : p ≠ 2) : (2 : F) ≠ 0 := by
  have hchar : CharP F p := charP_of_algebra_zmod F p
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have h2le : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  exact hp_odd (by omega)

/-- Double Trace-transform counting formula: at `y : Fin s → F`, the second Trace transform of
`ω ↦ (ĥ_H(ω))^j` equals `|F| ^ s` times the number of `j`-tuples of columns of the extended
parity-check matrix summing to `-y`. -/
theorem traceTransform_pow_charFunParityCheck_eq_mul_card
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p s : ℕ} [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {ι : Type*}
    (H : Matrix (Fin s) ι F) (j : ℕ) (y : Fin s → F) :
    traceTransform ζ p (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j) y =
      (Fintype.card F : ℂ) ^ s * ((Finset.univ.filter fun xs : Fin j → (Fin s → F) ↦
        (∀ i : Fin j, charFunParityCheckInt H (xs i) = 1) ∧
          (∑ i : Fin j, xs i) + y = 0).card : ℂ) := by
  rw [traceTransform_traceTransform_pow ζ p hζ (charFunParityCheck H) j y]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  have hprod : ∏ i : Fin j, charFunParityCheck H (xs i) =
      if ∀ i : Fin j, charFunParityCheckInt H (xs i) = 1 then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [charFunParityCheck_def, h i, Int.cast_one]
    · push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have h0 : charFunParityCheckInt H (xs i₀) = 0 := by
        have hnn := charFunParityCheckInt_nonneg H (xs i₀)
        have hle := charFunParityCheckInt_le_one H (xs i₀)
        omega
      rw [charFunParityCheck_def, h0, Int.cast_zero]
  by_cases hsum : (∑ i : Fin j, xs i) + y = 0
  · by_cases h1 : ∀ i : Fin j, charFunParityCheckInt H (xs i) = 1
    · rw [ite_eq_left hsum, hprod, ite_eq_left h1, ite_eq_left ⟨h1, hsum⟩, Nat.cast_one]
    · rw [ite_eq_left hsum, hprod, ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1), Nat.cast_zero]
  · rw [ite_eq_right hsum, ite_eq_right (fun h ↦ hsum h.2), Nat.cast_zero]

/-- In odd prime characteristic `p ≠ 2`, for any primitive `p`-th root of unity `ζ`, any `j : ℕ`,
and any nonzero syndrome `y : Fin s → F`, the double Trace transform of `(ĥ_H)^j` is nonzero at
`y` if and only if `y` is a linear combination of at most `j` columns of `H`. -/
theorem traceTransform_pow_charFunParityCheck_ne_zero_iff
    {F : Type*} [Field F] [Fintype F] {p s : ℕ} [Fact (Nat.Prime p)] (hp_odd : p ≠ 2)
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {ι : Type*}
    (H : Matrix (Fin s) ι F) (j : ℕ) {y : Fin s → F} (hy : y ≠ 0) :
    traceTransform ζ p (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j) y ≠ 0 ↔
      isLinearCombCols H j y := by
  classical
  rw [traceTransform_pow_charFunParityCheck_eq_mul_card hζ H j y]
  have hqs0 : (Fintype.card F : ℂ) ^ s ≠ 0 :=
    pow_ne_zero s (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_ne_zero_iff, and_iff_right hqs0, Nat.cast_ne_zero, Finset.card_ne_zero,
    Finset.filter_nonempty_iff, isLinearCombCols_iff_exists_sum_charFunParityCheck
      (field_two_ne_zero_of_prime_ne_two hp_odd) H j hy]
  constructor
  · rintro ⟨xs, _, hxs, hsum⟩
    refine ⟨xs, fun i ↦ ?_, hsum⟩
    rw [charFunParityCheck_def, hxs i, Int.cast_one]
    exact one_ne_zero
  · rintro ⟨xs, hxs, hsum⟩
    refine ⟨xs, Finset.mem_univ xs, fun i ↦ ?_, hsum⟩
    exact (charFunParityCheckInt_eq_one_iff H (xs i)).mpr
      ((charFunParityCheck_ne_zero_iff H (xs i)).mp (hxs i))

/-- Monotonicity of nonvanishing of the double Trace transform from `j` to `j + 1` in odd
characteristic for `y ≠ 0`. -/
theorem traceTransform_pow_charFunParityCheck_ne_zero_succ
    {F : Type*} [Field F] [Fintype F] {p s : ℕ} [Fact (Nat.Prime p)] (hp_odd : p ≠ 2)
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {ι : Type*}
    (H : Matrix (Fin s) ι F) {j : ℕ} {y : Fin s → F} (hy : y ≠ 0)
    (hj : traceTransform ζ p
      (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j) y ≠ 0) :
    traceTransform ζ p
      (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ (j + 1)) y ≠ 0 := by
  rw [traceTransform_pow_charFunParityCheck_ne_zero_iff hp_odd hζ H (j + 1) hy]
  rw [traceTransform_pow_charFunParityCheck_ne_zero_iff hp_odd hζ H j hy] at hj
  exact isLinearCombCols_mono (Nat.le_succ j) hj

private theorem coveringRadius_eq_sInf_traceTransform_odd_of_surjective
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p s : ℕ} [Fact (Nat.Prime p)]
    (hp_odd : p ≠ 2) [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ p
          (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j) y ≠ 0} := by
  rw [IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols hH hsurj]
  congr 1
  ext j
  exact forall₂_congr fun y hy ↦
    (traceTransform_pow_charFunParityCheck_ne_zero_iff hp_odd hζ H j hy).symm

/-- Covering radius of a linear code over a finite field of odd characteristic `p ≠ 2` via the
double Trace transform of `charFunParityCheck H`, for a parity-check matrix `H` with
`s = |ι| - dim C`. -/
theorem coveringRadius_eq_sInf_traceTransform_odd
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p s : ℕ} [Fact (Nat.Prime p)]
    (hp_odd : p ≠ 2) [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hs : s = Fintype.card ι - Module.finrank F C) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ p
          (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j) y ≠ 0} :=
  coveringRadius_eq_sInf_traceTransform_odd_of_surjective hp_odd hζ hH
    (surjective_mulVecLin_of_isParityCheckMatrix_card_eq hH (by simpa using hs))

/-- Covering radius of a linear code over a finite field of odd characteristic `p ≠ 2` via the
double Trace transform of `charFunParityCheck H`, assuming linearly independent rows of `H`. -/
theorem coveringRadius_eq_sInf_traceTransform_odd_of_linearIndependent
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p s : ℕ} [Fact (Nat.Prime p)]
    (hp_odd : p ≠ 2) [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ p
          (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j) y ≠ 0} :=
  coveringRadius_eq_sInf_traceTransform_odd_of_surjective hp_odd hζ hH
    (surjective_mulVecLin_of_linearIndependent_row hli)

end OddCharacteristicCovering

/-! ### 4. Even-Characteristic Covering Radius via Cumulative Trace Transform -/

section EvenCharacteristicCovering

/-- The cumulative power sum `g_j(ω) = ∑_{i=1}^j (ĥ(ω))^i` used in characteristic `2`. -/
noncomputable def traceEvenPartialSum (ζ : ℂ) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {s : ℕ} (h : (Fin s → F) → ℂ) (j : ℕ) (ω : Fin s → F) : ℂ :=
  ∑ i ∈ Finset.Icc 1 j, (traceTransform ζ 2 h ω) ^ i

/-- Definitional expansion of `traceEvenPartialSum`. -/
theorem traceEvenPartialSum_def (ζ : ℂ) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {s : ℕ} (h : (Fin s → F) → ℂ) (j : ℕ) (ω : Fin s → F) :
    traceEvenPartialSum ζ h j ω = ∑ i ∈ Finset.Icc 1 j, (traceTransform ζ 2 h ω) ^ i := rfl

/-- At `j = 0`, `traceEvenPartialSum` vanishes identically. -/
@[simp]
theorem traceEvenPartialSum_zero (ζ : ℂ) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {s : ℕ} (h : (Fin s → F) → ℂ) (ω : Fin s → F) :
    traceEvenPartialSum ζ h 0 ω = 0 := by
  simp [traceEvenPartialSum_def]

/-- Nonzero-scalar invariance of `traceEvenPartialSum` when `h` is nonzero-scalar invariant. -/
theorem traceEvenPartialSum_smul (ζ : ℂ) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {s : ℕ} (h : (Fin s → F) → ℂ)
    (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x)
    (j : ℕ) {u : F} (hu : u ≠ 0) (ω : Fin s → F) :
    traceEvenPartialSum ζ h j (u • ω) = traceEvenPartialSum ζ h j ω := by
  rw [traceEvenPartialSum_def, traceEvenPartialSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [traceTransform_smul_invariant h h_inv u hu ω]

/-- Linearity of `traceTransform` on `traceEvenPartialSum`: the Trace transform of `g_j` is the
sum over `i ∈ Icc 1 j` of the double transforms of `(ĥ)^i`. -/
theorem traceTransform_traceEvenPartialSum_eq_sum (ζ : ℂ) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {s : ℕ} (h : (Fin s → F) → ℂ) (j : ℕ) (y : Fin s → F) :
    traceTransform ζ 2 (traceEvenPartialSum ζ h j) y =
      ∑ i ∈ Finset.Icc 1 j, traceTransform ζ 2 (fun ω ↦ (traceTransform ζ 2 h ω) ^ i) y := by
  have hg : traceEvenPartialSum ζ h j =
      ∑ i ∈ Finset.Icc 1 j, (fun ω ↦ (traceTransform ζ 2 h ω) ^ i) := by
    ext ω; simp [traceEvenPartialSum_def]
  rw [hg, traceTransform_sum, Finset.sum_apply]

/-- Counting formula for the Trace transform of `traceEvenPartialSum ζ (charFunParityCheck H) j`:
each summand `i ∈ Icc 1 j` contributes `|F| ^ s` times the natural-number count of `i`-tuples
of extended parity-check columns summing to `-y`. -/
theorem traceTransform_traceEvenPartialSum_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ} [Algebra (ZMod 2) F]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) {ι : Type*} (H : Matrix (Fin s) ι F)
    (j : ℕ) (y : Fin s → F) :
    traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y =
      (Fintype.card F : ℂ) ^ s * ∑ i ∈ Finset.Icc 1 j,
        ((Finset.univ.filter fun xs : Fin i → (Fin s → F) ↦
          (∀ r : Fin i, charFunParityCheckInt H (xs r) = 1) ∧
            (∑ r : Fin i, xs r) + y = 0).card : ℂ) := by
  rw [traceTransform_traceEvenPartialSum_eq_sum]
  simp_rw [traceTransform_pow_charFunParityCheck_eq_mul_card hζ H]
  rw [Finset.mul_sum]

/-- In characteristic `2`, for a primitive `2`-nd root of unity `ζ`, any `j : ℕ`, and any nonzero
syndrome `y : Fin s → F`, the Trace transform of `traceEvenPartialSum ζ (charFunParityCheck H) j`
is nonzero at `y` if and only if `y` is a linear combination of at most `j` columns of `H`. -/
theorem traceTransform_traceEvenPartialSum_ne_zero_iff
    {F : Type*} [Field F] [Fintype F] {s : ℕ} [Algebra (ZMod 2) F]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) {ι : Type*} (H : Matrix (Fin s) ι F)
    (j : ℕ) {y : Fin s → F} (hy : y ≠ 0) :
    traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0 ↔
      isLinearCombCols H j y := by
  classical
  rw [traceTransform_traceEvenPartialSum_eq hζ H j y]
  have hqs0 : (Fintype.card F : ℂ) ^ s ≠ 0 :=
    pow_ne_zero s (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_ne_zero_iff, and_iff_right hqs0, ← Nat.cast_sum, Nat.cast_ne_zero, ne_eq,
    Finset.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨i, hi, hcard⟩
    rw [Finset.card_ne_zero, Finset.filter_nonempty_iff] at hcard
    obtain ⟨xs, _, hxs, hsum⟩ := hcard
    have hcol : ∀ r : Fin i, ∃ (u : Fˣ) (k : ι), (u : F) • H.col k = xs r := fun r ↦
      (charFunParityCheckInt_eq_one_iff H (xs r)).mp (hxs r)
    choose u k huk using hcol
    let S : Finset ι := Finset.univ.image k
    have hS : S.card ≤ j :=
      (Finset.card_image_le (s := Finset.univ)).trans
        ((by simp : (Finset.univ : Finset (Fin i)).card ≤ i).trans (Finset.mem_Icc.mp hi).2)
    let a : ι → F := fun c ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ k r = c), -(u r : F)
    rw [isLinearCombCols_def]
    refine ⟨S, hS, a, ?_⟩
    have hy_eq : y = - ∑ r : Fin i, xs r := eq_neg_of_add_eq_zero_right hsum
    rw [hy_eq]
    calc
      ∑ c ∈ S, a c • H.col c
        = ∑ c ∈ S, ∑ r ∈ Finset.univ.filter (fun r ↦ k r = c), (-(u r : F)) • H.col c := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp [a, Finset.sum_smul]
      _ = ∑ c ∈ S, ∑ r ∈ Finset.univ.filter (fun r ↦ k r = c), -(xs r) := by
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
            rw [← (Finset.mem_filter.mp hr).2, neg_smul, huk r]
      _ = ∑ r : Fin i, -(xs r) :=
            Finset.sum_fiberwise_of_maps_to
              (fun r _ ↦ Finset.mem_image_of_mem k (Finset.mem_univ r)) (fun r ↦ -(xs r))
      _ = - ∑ r : Fin i, xs r := by rw [Finset.sum_neg_distrib]
  · rintro hcomb
    rw [isLinearCombCols_def] at hcomb
    obtain ⟨S, hS, a, ha⟩ := hcomb
    let T : Finset ι := S.filter fun c ↦ a c ≠ 0
    have hT_le : T.card ≤ j := (Finset.card_filter_le S _).trans hS
    have hT_sum : ∑ c ∈ T, a c • H.col c = y := by
      rw [← ha]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun c hcS hcT ↦ ?_
      have hac : a c = 0 := by
        by_contra hne
        exact hcT (Finset.mem_filter.mpr ⟨hcS, hne⟩)
      simp [hac]
    have hT_ne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty.mp hTe, Finset.sum_empty] at hT_sum
      exact hy hT_sum.symm
    refine ⟨T.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hT_ne, hT_le⟩, ?_⟩
    rw [Finset.card_ne_zero, Finset.filter_nonempty_iff]
    let e : Fin T.card ≃ T := T.equivFin.symm
    let xs : Fin T.card → (Fin s → F) := fun p ↦ -(a (e p).1) • H.col (e p).1
    refine ⟨xs, Finset.mem_univ xs, fun p ↦ ?_, ?_⟩
    · have hap : a (e p).1 ≠ 0 := (Finset.mem_filter.mp (e p).2).2
      rw [charFunParityCheckInt_eq_one_iff]
      exact ⟨Units.mk0 (-(a (e p).1)) (neg_ne_zero.mpr hap), (e p).1, rfl⟩
    · have hsum_xs : ∑ p : Fin T.card, xs p = -y := by
        calc
          ∑ p : Fin T.card, xs p
            = ∑ p : Fin T.card, -(a (e p).1 • H.col (e p).1) :=
                Finset.sum_congr rfl fun p _ ↦ by simp [xs, neg_smul]
          _ = - ∑ p : Fin T.card, a (e p).1 • H.col (e p).1 := by rw [Finset.sum_neg_distrib]
          _ = - ∑ c : T, a c.1 • H.col c.1 := by
                rw [Fintype.sum_equiv e (fun p ↦ a (e p).1 • H.col (e p).1)
                  (fun c : T ↦ a c.1 • H.col c.1) (fun _ ↦ rfl)]
          _ = - ∑ c ∈ T, a c • H.col c := by
                congr 1; exact Finset.sum_coe_sort T (fun c ↦ a c • H.col c)
          _ = -y := by rw [hT_sum]
      rw [hsum_xs, neg_add_cancel]

private theorem coveringRadius_eq_sInf_traceTransform_even_of_surjective
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0} := by
  rw [IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols hH hsurj]
  congr 1
  ext j
  exact forall₂_congr fun y hy ↦
    (traceTransform_traceEvenPartialSum_ne_zero_iff hζ H j hy).symm

/-- Covering radius of a linear code over a finite field of characteristic `2` via the Trace
transform of `traceEvenPartialSum`, for a parity-check matrix `H` with `s = |ι| - dim C`. -/
theorem coveringRadius_eq_sInf_traceTransform_even
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hs : s = Fintype.card ι - Module.finrank F C) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0} :=
  coveringRadius_eq_sInf_traceTransform_even_of_surjective hζ hH
    (surjective_mulVecLin_of_isParityCheckMatrix_card_eq hH (by simpa using hs))

/-- Covering radius of a linear code over a finite field of characteristic `2` via the Trace
transform of `traceEvenPartialSum`, assuming linearly independent rows of `H`. -/
theorem coveringRadius_eq_sInf_traceTransform_even_of_linearIndependent
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0} :=
  coveringRadius_eq_sInf_traceTransform_even_of_surjective hζ hH
    (surjective_mulVecLin_of_linearIndependent_row hli)

private theorem coveringRadius_eq_sInf_Icc_of_surjective
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ} (hs : 1 ≤ s)
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | j ∈ Finset.Icc 1 (Fintype.card ι) ∧ ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0} := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hpos : 0 < TauCeti.coveringRadius (C : Set (ι → F)) :=
    IsParityCheckMatrix.coveringRadius_pos_of_nonempty hH hsurj
  have hle : TauCeti.coveringRadius (C : Set (ι → F)) ≤ Fintype.card ι :=
    coveringRadius_le_card (C : Set (ι → F))
  have hmem_Icc : TauCeti.coveringRadius (C : Set (ι → F)) ∈ Finset.Icc 1 (Fintype.card ι) :=
    Finset.mem_Icc.mpr ⟨hpos, hle⟩
  have hcov_in : ∀ y : Fin s → F, y ≠ 0 →
      traceTransform ζ 2
        (traceEvenPartialSum ζ (charFunParityCheck H) (TauCeti.coveringRadius (C : Set (ι → F))))
        y ≠ 0 := fun y hy ↦ by
    rw [traceTransform_traceEvenPartialSum_ne_zero_iff hζ H _ hy]
    exact (IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols hH hsurj).mp le_rfl y
  refine le_antisymm ?_ (Nat.sInf_le ⟨hmem_Icc, hcov_in⟩)
  refine le_csInf ⟨TauCeti.coveringRadius (C : Set (ι → F)), hmem_Icc, hcov_in⟩ ?_
  rintro j ⟨_, hj⟩
  rw [IsParityCheckMatrix.coveringRadius_le_iff_forall_isLinearCombCols hH hsurj]
  intro y
  by_cases hy : y = 0
  · subst hy; exact isLinearCombCols_zero_right H j
  · exact (traceTransform_traceEvenPartialSum_ne_zero_iff hζ H j hy).mp (hj y hy)

/-- Bounded `j ∈ Finset.Icc 1 |ι|` covering-radius characterization in characteristic `2` when
`1 ≤ s` and `s = |ι| - dim C`. -/
theorem coveringRadius_eq_sInf_traceTransform_even_Icc
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ} (hs_pos : 1 ≤ s)
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hs : s = Fintype.card ι - Module.finrank F C) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | j ∈ Finset.Icc 1 (Fintype.card ι) ∧ ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0} :=
  coveringRadius_eq_sInf_Icc_of_surjective hs_pos hζ hH
    (surjective_mulVecLin_of_isParityCheckMatrix_card_eq hH (by simpa using hs))

/-- Bounded `j ∈ Finset.Icc 1 |ι|` covering-radius characterization in characteristic `2` when
`1 ≤ s` and `H` has linearly independent rows. -/
theorem coveringRadius_eq_sInf_traceTransform_even_Icc_of_linearIndependent
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ} (hs_pos : 1 ≤ s)
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | j ∈ Finset.Icc 1 (Fintype.card ι) ∧ ∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0} :=
  coveringRadius_eq_sInf_Icc_of_surjective hs_pos hζ hH
    (surjective_mulVecLin_of_linearIndependent_row hli)

end EvenCharacteristicCovering

/-! ### 5. Symmetry, Integrality, Unit-Orbit Trace Sums, and Reduced Distribution -/

section CompositeProjectiveReduction

private lemma sum_field_eq_zero_add_mul_sum_simplexCols
    {F : Type*} [Field F] [Fintype F] {q s : ℕ} (α : Fin q ≃ F) (h : (Fin s → F) → ℤ)
    (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x) :
    ∑ x : Fin s → F, h x =
      h 0 + (q - 1 : ℤ) *
        ∑ i : Fin (TauCeti.qarySimplexLength q s), h ((simplexGenMatrix α s).col i) := by
  classical
  rw [sum_fin_field_eq_zero_add_sum_simplexCols α s h]
  congr 1
  have hcard : (Fintype.card Fˣ : ℤ) = (q : ℤ) - 1 := by
    rw [Fintype.card_units, (Fintype.card_congr α.symm).trans (Fintype.card_fin q)]
    have hq1 : 1 ≤ q := Nat.le_trans (by decide) (two_le_of_equiv_field α)
    omega
  calc
    ∑ j : Fin (TauCeti.qarySimplexLength q s), ∑ u : Fˣ,
        h ((u : F) • (simplexGenMatrix α s).col j)
      = ∑ j : Fin (TauCeti.qarySimplexLength q s), ∑ _u : Fˣ,
          h ((simplexGenMatrix α s).col j) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        exact h_inv (u : F) ((simplexGenMatrix α s).col j) u.ne_zero
    _ = ∑ j : Fin (TauCeti.qarySimplexLength q s),
          (Fintype.card Fˣ : ℤ) * h ((simplexGenMatrix α s).col j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (q - 1 : ℤ) *
          ∑ i : Fin (TauCeti.qarySimplexLength q s), h ((simplexGenMatrix α s).col i) := by
        rw [hcard, ← Finset.mul_sum]

/-- Evaluation at `0` of the Trace transform of a nonzero-scalar-invariant integer function:
`ĥ(0) = h(0) + (q - 1) ∑ i, h(e_i)`. -/
theorem traceTransform_zero_of_smul_invariant
    {F : Type*} [Field F] [Fintype F] {p s q : ℕ} {ζ : ℂ} [Algebra (ZMod p) F]
    (α : Fin q ≃ F) (h : (Fin s → F) → ℤ)
    (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x) :
    traceTransform ζ p (fun x ↦ (h x : ℂ)) 0 =
      ((h 0 + (q - 1 : ℤ) *
        ∑ i : Fin (TauCeti.qarySimplexLength q s), h ((simplexGenMatrix α s).col i) : ℤ) : ℂ) := by
  rw [traceTransform_def]
  simp only [traceKernel_zero_left, mul_one, ← Int.cast_sum]
  rw [sum_field_eq_zero_add_mul_sum_simplexCols α h h_inv]

/-- Sum of `ζ ^ (Tr((u : F) * a)).val` over `u : Fˣ` equals `|F| - 1` if `a = 0` and `-1`
otherwise. -/
theorem sum_units_field_zeta_pow_trace
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : F) :
    ∑ u : Fˣ, ζ ^ (Algebra.trace (ZMod p) F ((u : F) * a)).val =
      if a = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  let e : Unit ⊕ Fˣ ≃ F :=
    { toFun := Sum.elim (fun _ ↦ (0 : F)) (fun u ↦ (u : F))
      invFun := fun i ↦ if hi : i = 0 then Sum.inl () else Sum.inr (Units.mk0 i hi)
      left_inv := fun r ↦ by
        rcases r with ⟨⟩ | u
        · simp
        · simp [u.ne_zero]
      right_inv := fun i ↦ by by_cases hi : i = 0 <;> simp [hi] }
  have hsum_all := sum_field_pow_trace ζ p hζ a
  rw [← Fintype.sum_equiv e (fun r ↦ ζ ^ (Algebra.trace (ZMod p) F (e r * a)).val)
    (fun i ↦ ζ ^ (Algebra.trace (ZMod p) F (i * a)).val) (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_unique] at hsum_all
  have h0 : ζ ^ (Algebra.trace (ZMod p) F (e (Sum.inl ()) * a)).val = 1 := by simp [e]
  have hu : ∑ u : Fˣ, ζ ^ (Algebra.trace (ZMod p) F (e (Sum.inr u) * a)).val =
      ∑ u : Fˣ, ζ ^ (Algebra.trace (ZMod p) F ((u : F) * a)).val := rfl
  rw [h0, hu] at hsum_all
  rw [eq_sub_of_add_eq' hsum_all]
  split_ifs <;> ring

/-- Unit-orbit trace kernel sum over `u : Fˣ`: `∑ u : Fˣ, τ_{![1]}(![u * a])` equals
`|F| - 1` if `a = 0` and `-1` otherwise. -/
theorem sum_units_field_pow_trace
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : F) :
    ∑ u : Fˣ, traceKernel ζ p ![1] ![(u : F) * a] =
      if a = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  simpa [traceKernel_singleton] using sum_units_field_zeta_pow_trace hζ a

/-- Sum of `ζ ^ (Tr(u * a)).val` over `u ∈ Finset.univ.erase (0 : F)` equals `|F| - 1` if
`a = 0` and `-1` otherwise. -/
theorem sum_erase_zero_field_zeta_pow_trace
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : F) :
    ∑ u ∈ Finset.univ.erase (0 : F), ζ ^ (Algebra.trace (ZMod p) F (u * a)).val =
      if a = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  have hbij : ∑ u ∈ Finset.univ.erase (0 : F), ζ ^ (Algebra.trace (ZMod p) F (u * a)).val =
      ∑ u : Fˣ, ζ ^ (Algebra.trace (ZMod p) F ((u : F) * a)).val := by
    refine Finset.sum_bij (fun u hu ↦ Units.mk0 u (Finset.ne_of_mem_erase hu))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ _ u₂ _ heq; exact congrArg Units.val heq
    · intro v _; exact ⟨(v : F), Finset.mem_erase.mpr ⟨v.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
    · intro _ _; rfl
  rw [hbij, sum_units_field_zeta_pow_trace hζ a]

private lemma traceKernel_smul_eq_singleton {F : Type*} [Field F] (p : ℕ)
    [Algebra (ZMod p) F] (ζ : ℂ) {s : ℕ} (u : F) (x y : Fin s → F) :
    traceKernel ζ p x (u • y) = traceKernel ζ p ![1] ![u * (x ⬝ᵥ y)] := by
  simp [traceKernel_def, dotProduct_smul, smul_eq_mul]

/-- Evaluation of the Trace transform at column `e_i` of `simplexGenMatrix α s` for a
nonzero-scalar-invariant integer function `h`. -/
theorem traceTransform_simplexCol_of_smul_invariant
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p s q : ℕ} [Fact (Nat.Prime p)]
    [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (α : Fin q ≃ F)
    (h : (Fin s → F) → ℤ) (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x)
    (i : Fin (TauCeti.qarySimplexLength q s)) :
    traceTransform ζ p (fun x ↦ (h x : ℂ)) ((simplexGenMatrix α s).col i) =
      ((h 0 + ∑ j : Fin (TauCeti.qarySimplexLength q s),
        h ((simplexGenMatrix α s).col j) *
          (if simplexGramMatrix α s i j = 0 then (q : ℤ) - 1 else -1) : ℤ) : ℂ) := by
  rw [traceTransform_def, sum_fin_field_eq_zero_add_sum_simplexCols α s
    (fun x ↦ (h x : ℂ) * traceKernel ζ p ((simplexGenMatrix α s).col i) x)]
  simp only [traceKernel_zero_right, mul_one]
  have hcardF : (Fintype.card F : ℂ) = (q : ℂ) := by
    rw [(Fintype.card_congr α.symm).trans (Fintype.card_fin q)]
  have hsum :
      ∑ j : Fin (TauCeti.qarySimplexLength q s), ∑ u : Fˣ,
          (h ((u : F) • (simplexGenMatrix α s).col j) : ℂ) *
            traceKernel ζ p ((simplexGenMatrix α s).col i)
              ((u : F) • (simplexGenMatrix α s).col j) =
        ∑ j : Fin (TauCeti.qarySimplexLength q s),
          (h ((simplexGenMatrix α s).col j) : ℂ) *
            ((if simplexGramMatrix α s i j = 0 then (q : ℤ) - 1 else -1 : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner :
        ∑ u : Fˣ,
            (h ((u : F) • (simplexGenMatrix α s).col j) : ℂ) *
              traceKernel ζ p ((simplexGenMatrix α s).col i)
                ((u : F) • (simplexGenMatrix α s).col j) =
          (h ((simplexGenMatrix α s).col j) : ℂ) *
            ∑ u : Fˣ, traceKernel ζ p ![1] ![(u : F) * simplexGramMatrix α s i j] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [h_inv (u : F) ((simplexGenMatrix α s).col j) u.ne_zero,
        traceKernel_smul_eq_singleton, simplexGramMatrix_apply]
    rw [hinner, sum_units_field_pow_trace hζ, hcardF]
    congr 1
    split_ifs <;> simp
  rw [hsum]
  push_cast
  rfl

/-- Integer-valued Trace transform of a nonzero-scalar-invariant function `h : (Fin s → F) → ℤ`,
defined by `(q * ∑_{ω · x = 0} h(x) - ∑_x h(x)) / (q - 1)` where `q = |F|`. -/
noncomputable def traceTransformInt {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (h : (Fin s → F) → ℤ) (ω : Fin s → F) : ℤ :=
  ((Fintype.card F : ℤ) *
      (∑ x : Fin s → F, @ite ℤ (ω ⬝ᵥ x = 0) (Classical.propDecidable _) (h x) 0) -
    ∑ x : Fin s → F, h x) / ((Fintype.card F : ℤ) - 1)

/-- Definitional expansion of `traceTransformInt`. -/
theorem traceTransformInt_def {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (h : (Fin s → F) → ℤ) (ω : Fin s → F) :
    traceTransformInt h ω =
      ((Fintype.card F : ℤ) *
          (∑ x : Fin s → F, @ite ℤ (ω ⬝ᵥ x = 0) (Classical.propDecidable _) (h x) 0) -
        ∑ x : Fin s → F, h x) / ((Fintype.card F : ℤ) - 1) := rfl

/-- Evaluates `traceTransformInt h ω` using an ambient `[DecidableEq F]` instance. -/
@[simp]
theorem traceTransformInt_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}
    (h : (Fin s → F) → ℤ) (ω : Fin s → F) :
    traceTransformInt h ω =
      ((Fintype.card F : ℤ) * (∑ x : Fin s → F, if ω ⬝ᵥ x = 0 then h x else 0) -
        ∑ x : Fin s → F, h x) / ((Fintype.card F : ℤ) - 1) := by
  have hsum : (∑ x : Fin s → F, @ite ℤ (ω ⬝ᵥ x = 0) (Classical.propDecidable _) (h x) 0) =
      ∑ x : Fin s → F, if ω ⬝ᵥ x = 0 then h x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  rw [traceTransformInt_def, hsum]

/-- Nonzero-scalar invariance of `traceTransformInt`. -/
theorem traceTransformInt_smul {F : Type*} [Field F] [Fintype F] {s : ℕ}
    (h : (Fin s → F) → ℤ) (u : F) (hu : u ≠ 0) (ω : Fin s → F) :
    traceTransformInt h (u • ω) = traceTransformInt h ω := by
  classical
  simp only [traceTransformInt_apply, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hu]

/-- Integrality of the Trace transform of a nonzero-scalar-invariant integer function:
`ĥ(ω) = (traceTransformInt h ω : ℂ)`. -/
theorem traceTransform_eq_int_of_smul_invariant
    {F : Type*} [Field F] [Fintype F] {p s : ℕ} [Fact (Nat.Prime p)] [Algebra (ZMod p) F]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (h : (Fin s → F) → ℤ)
    (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x) (ω : Fin s → F) :
    traceTransform ζ p (fun x ↦ (h x : ℂ)) ω = (traceTransformInt h ω : ℂ) := by
  classical
  let q := Fintype.card F
  let α : Fin q ≃ F := (Fintype.equivFin F).symm
  let e := fun j : Fin (TauCeti.qarySimplexLength q s) ↦ (simplexGenMatrix α s).col j
  let g : (Fin s → F) → ℤ := fun x ↦ if ω ⬝ᵥ x = 0 then h x else 0
  have hg_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → g (u • x) = g x := fun u x hu ↦ by
    simp only [g, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hu, h_inv u x hu]
  have hsum_g : ∑ x : Fin s → F, g x =
      h 0 + (q - 1 : ℤ) * ∑ j : Fin (TauCeti.qarySimplexLength q s), g (e j) := by
    simpa [g, dotProduct_zero ω] using sum_field_eq_zero_add_mul_sum_simplexCols α g hg_inv
  have hsum_h : ∑ x : Fin s → F, h x =
      h 0 + (q - 1 : ℤ) * ∑ j : Fin (TauCeti.qarySimplexLength q s), h (e j) :=
    sum_field_eq_zero_add_mul_sum_simplexCols α h h_inv
  have hnum : (q : ℤ) * (∑ x : Fin s → F, g x) - ∑ x : Fin s → F, h x =
      ((q : ℤ) - 1) * (h 0 + (q : ℤ) * ∑ j, g (e j) - ∑ j, h (e j)) := by
    rw [hsum_g, hsum_h]; ring
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqm1 : ((q : ℤ) - 1) ≠ 0 := by omega
  have hint : traceTransformInt h ω = h 0 + (q : ℤ) * ∑ j, g (e j) - ∑ j, h (e j) := by
    rw [traceTransformInt_apply]
    change ((q : ℤ) * (∑ x : Fin s → F, g x) - ∑ x : Fin s → F, h x) / ((q : ℤ) - 1) = _
    rw [hnum, Int.mul_ediv_cancel_left _ hqm1]
  have hqm1_c : ((q : ℂ) - 1) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : q ≠ 1)
  have hmul_c : ((q : ℂ) - 1) * traceTransform ζ p (fun x ↦ (h x : ℂ)) ω =
      ((q : ℂ) - 1) * (traceTransformInt h ω : ℂ) := by
    have hcard : (Fintype.card Fˣ : ℂ) = (q : ℂ) - 1 := by
      rw [Fintype.card_units, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have h_inv_c : ∀ (u : F) (x : Fin s → F), u ≠ 0 →
        ((h (u • x) : ℤ) : ℂ) = ((h x : ℤ) : ℂ) := fun u x hu ↦ by rw [h_inv u x hu]
    calc
      ((q : ℂ) - 1) * traceTransform ζ p (fun x ↦ (h x : ℂ)) ω
        = ∑ _u : Fˣ, traceTransform ζ p (fun x ↦ (h x : ℂ)) ω := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = ∑ u : Fˣ, traceTransform ζ p (fun x ↦ (h x : ℂ)) ((u : F) • ω) :=
            Finset.sum_congr rfl fun u _ ↦
              (traceTransform_smul_invariant _ h_inv_c (u : F) u.ne_zero ω).symm
      _ = ∑ x : Fin s → F, (h x : ℂ) * ∑ u : Fˣ, traceKernel ζ p ((u : F) • ω) x := by
            simp_rw [traceTransform_def, Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ x : Fin s → F, (h x : ℂ) * (if ω ⬝ᵥ x = 0 then (q : ℂ) - 1 else -1) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            congr 1
            have hk : ∑ u : Fˣ, traceKernel ζ p ((u : F) • ω) x =
                ∑ u : Fˣ, traceKernel ζ p ![1] ![(u : F) * (ω ⬝ᵥ x)] :=
              Finset.sum_congr rfl fun u _ ↦ by
                rw [traceKernel_comm, traceKernel_smul_eq_singleton, dotProduct_comm]
            rw [hk, sum_units_field_pow_trace hζ]
      _ = (((q : ℤ) * (∑ x : Fin s → F, g x) - ∑ x : Fin s → F, h x : ℤ) : ℂ) := by
            push_cast
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : ω ⬝ᵥ x = 0
            · simp [g, hx]; ring
            · simp [g, hx]
      _ = (((((q : ℤ) - 1) * traceTransformInt h ω : ℤ)) : ℂ) := by rw [hint, hnum]
      _ = ((q : ℂ) - 1) * (traceTransformInt h ω : ℂ) := by push_cast; ring
  exact mul_left_cancel₀ hqm1_c hmul_c

/-- Reduced-distribution formula for the Trace transform at `e_i`: when `α ⟨0, _⟩ = 0`,
`ĥ(e_i) = h(0) + r(v_h)_i` where `v_h j = h(e_j)`. -/
theorem traceTransform_simplexCol_eq_reducedDist
    {F : Type*} [Field F] [Fintype F] {p s q : ℕ} [Fact (Nat.Prime p)] [Algebra (ZMod p) F]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (α : Fin q ≃ F)
    (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0)
    (h : (Fin s → F) → ℤ)
    (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x)
    (i : Fin (TauCeti.qarySimplexLength q s)) :
    traceTransform ζ p (fun x ↦ (h x : ℂ)) ((simplexGenMatrix α s).col i) =
      ((h 0 + reducedDist α s (fun j ↦ h ((simplexGenMatrix α s).col j)) i : ℤ) : ℂ) := by
  classical
  rw [traceTransform_simplexCol_of_smul_invariant hζ α h h_inv i]
  congr 2
  rw [reducedDist_eq α h0 s (fun j ↦ h ((simplexGenMatrix α s).col j))]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, supportIndicator_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Block-matrix representation of the Trace transform on `{0} ∪ {e_1, ..., e_θ}` for a
nonzero-scalar-invariant integer function `h`. -/
theorem reducedBlockMatrix_mulVec_eq_traceTransform
    {F : Type*} [Field F] [Fintype F] {p s q : ℕ} [Fact (Nat.Prime p)] [Algebra (ZMod p) F]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (α : Fin q ≃ F)
    (h0 : α ⟨0, Nat.zero_lt_of_lt (two_le_of_equiv_field α)⟩ = 0)
    (h : (Fin s → F) → ℤ)
    (h_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 → h (u • x) = h x) :
    (fun r : Fin 1 ⊕ Fin (TauCeti.qarySimplexLength q s) ↦
        ((reducedBlockMatrix α s *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ h 0) (fun j ↦ h ((simplexGenMatrix α s).col j))) r : ℂ)) =
      Sum.elim (fun _ : Fin 1 ↦ traceTransform ζ p (fun x ↦ (h x : ℂ)) 0)
        (fun i ↦ traceTransform ζ p (fun x ↦ (h x : ℂ)) ((simplexGenMatrix α s).col i)) := by
  rw [reducedBlockMatrix_mulVec_eq_reducedDist α h0 s h]
  ext r
  rcases r with _ | i
  · simp [traceTransform_zero_of_smul_invariant α h h_inv]
  · simp [traceTransform_simplexCol_eq_reducedDist hζ α h0 h h_inv i]

private theorem traceTransform_pow_charFunParityCheck_forall_iff_simplexCols
    {F : Type*} [Field F] [Fintype F] {p s q : ℕ} [Algebra (ZMod p) F] (ζ : ℂ)
    (α : Fin q ≃ F) {ι : Type*} (H : Matrix (Fin s) ι F) (j : ℕ) :
    (∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ p (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j) y ≠ 0) ↔
      (∀ i : Fin (TauCeti.qarySimplexLength q s),
        traceTransform ζ p (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j)
          ((simplexGenMatrix α s).col i) ≠ 0) := by
  have h1_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 →
      charFunParityCheck H (u • x) = charFunParityCheck H x :=
    fun u x hu ↦ charFunParityCheck_smul H hu x
  have h2_inv : ∀ (u : F) (ω : Fin s → F), u ≠ 0 →
      (traceTransform ζ p (charFunParityCheck H) (u • ω)) ^ j =
        (traceTransform ζ p (charFunParityCheck H) ω) ^ j := fun u ω hu ↦ by
    rw [traceTransform_smul_invariant _ h1_inv u hu ω]
  constructor
  · intro hall i
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact absurd i.isLt (by simp)
    · exact hall _ (simplexGenMatrix_col_ne_zero α hs i)
  · intro hall y hy
    have hs : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      exact hy (Subsingleton.elim y 0)
    obtain ⟨⟨i, u⟩, ⟨hu0, hyi⟩, _⟩ := existsUnique_simplexGenMatrix_col_smul α hs hy
    rw [hyi, traceTransform_smul_invariant _ h2_inv u hu0]
    exact hall i

private theorem traceTransform_traceEvenPartialSum_forall_iff_simplexCols
    {F : Type*} [Field F] [Fintype F] {s q : ℕ} [Algebra (ZMod 2) F] (ζ : ℂ)
    (α : Fin q ≃ F) {ι : Type*} (H : Matrix (Fin s) ι F) (j : ℕ) :
    (∀ y : Fin s → F, y ≠ 0 →
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j) y ≠ 0) ↔
      (∀ i : Fin (TauCeti.qarySimplexLength q s),
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j)
          ((simplexGenMatrix α s).col i) ≠ 0) := by
  have h1_inv : ∀ (u : F) (x : Fin s → F), u ≠ 0 →
      charFunParityCheck H (u • x) = charFunParityCheck H x :=
    fun u x hu ↦ charFunParityCheck_smul H hu x
  have h2_inv : ∀ (u : F) (ω : Fin s → F), u ≠ 0 →
      traceEvenPartialSum ζ (charFunParityCheck H) j (u • ω) =
        traceEvenPartialSum ζ (charFunParityCheck H) j ω := fun u ω hu ↦
    traceEvenPartialSum_smul ζ _ h1_inv j hu ω
  constructor
  · intro hall i
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact absurd i.isLt (by simp)
    · exact hall _ (simplexGenMatrix_col_ne_zero α hs i)
  · intro hall y hy
    have hs : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      exact hy (Subsingleton.elim y 0)
    obtain ⟨⟨i, u⟩, ⟨hu0, hyi⟩, _⟩ := existsUnique_simplexGenMatrix_col_smul α hs hy
    rw [hyi, traceTransform_smul_invariant _ h2_inv u hu0]
    exact hall i

/-- Projective covering-radius characterization over a finite field of odd characteristic
`p ≠ 2`: it suffices to test nonvanishing of the double Trace transform of `(ĥ_H)^j` on the
columns of `simplexGenMatrix α s`. -/
theorem coveringRadius_eq_sInf_traceTransform_odd_simplexCols
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p s q : ℕ} [Fact (Nat.Prime p)]
    (hp_odd : p ≠ 2) [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (α : Fin q ≃ F)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hs : s = Fintype.card ι - Module.finrank F C) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q s),
        traceTransform ζ p (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j)
          ((simplexGenMatrix α s).col i) ≠ 0} := by
  rw [coveringRadius_eq_sInf_traceTransform_odd hp_odd hζ hH hs]
  congr 1; ext j
  exact traceTransform_pow_charFunParityCheck_forall_iff_simplexCols ζ α H j

/-- Projective covering-radius characterization over a finite field of odd characteristic
`p ≠ 2` assuming linearly independent rows of `H`. -/
theorem coveringRadius_eq_sInf_traceTransform_odd_simplexCols_of_linearIndependent
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p s q : ℕ} [Fact (Nat.Prime p)]
    (hp_odd : p ≠ 2) [Algebra (ZMod p) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (α : Fin q ≃ F)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q s),
        traceTransform ζ p (fun ω ↦ (traceTransform ζ p (charFunParityCheck H) ω) ^ j)
          ((simplexGenMatrix α s).col i) ≠ 0} := by
  rw [coveringRadius_eq_sInf_traceTransform_odd_of_linearIndependent hp_odd hζ hH hli]
  congr 1; ext j
  exact traceTransform_pow_charFunParityCheck_forall_iff_simplexCols ζ α H j

/-- Projective covering-radius characterization over a finite field of characteristic `2`: it
suffices to test nonvanishing of the Trace transform of `traceEvenPartialSum` on the columns of
`simplexGenMatrix α s`. -/
theorem coveringRadius_eq_sInf_traceTransform_even_simplexCols
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s q : ℕ}
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) (α : Fin q ≃ F)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hs : s = Fintype.card ι - Module.finrank F C) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q s),
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j)
          ((simplexGenMatrix α s).col i) ≠ 0} := by
  rw [coveringRadius_eq_sInf_traceTransform_even hζ hH hs]
  congr 1; ext j
  exact traceTransform_traceEvenPartialSum_forall_iff_simplexCols ζ α H j

/-- Projective covering-radius characterization over a finite field of characteristic `2` assuming
linearly independent rows of `H`. -/
theorem coveringRadius_eq_sInf_traceTransform_even_simplexCols_of_linearIndependent
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {s q : ℕ}
    [Algebra (ZMod 2) F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 2) (α : Fin q ≃ F)
    {ι : Type*} [Fintype ι] {C : TauCeti.LinearCode F ι} {H : Matrix (Fin s) ι F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    TauCeti.coveringRadius (C : Set (ι → F)) =
      sInf {j : ℕ | ∀ i : Fin (TauCeti.qarySimplexLength q s),
        traceTransform ζ 2 (traceEvenPartialSum ζ (charFunParityCheck H) j)
          ((simplexGenMatrix α s).col i) ≠ 0} := by
  rw [coveringRadius_eq_sInf_traceTransform_even_of_linearIndependent hζ hH hli]
  congr 1; ext j
  exact traceTransform_traceEvenPartialSum_forall_iff_simplexCols ζ α H j

end CompositeProjectiveReduction

end Papers.arxiv_2202_12111
