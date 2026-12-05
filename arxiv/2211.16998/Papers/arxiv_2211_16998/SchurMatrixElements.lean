module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16998.SchurBasis
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Schur-Basis Matrix Elements and Summation-Domain Complexity (Appendix C & Remark 1)

This module formalizes Appendix C (`main.tex:447-573`, Eqs. (455)–(474)) and Remark 1
(`main.tex:254-256`) of `arXiv:2211.16998` unconditionally under standard Lean axioms:

* **Appendix C Lemma (`lemma_sn_f_formula`, Eqs. (455)–(474))**:
  Defines the 12-variable constrained table `SchurElemTable t l1 q q'` and closed-form expression
  `schurMatrixElement t l1 q q'`, proving that
  `(qubitSchurBasis n).block (symPauliBasis n t) l1 q q' = schurMatrixElement t l1 q q'`.
* **Remark 1 / Appendix C L573 summation-domain complexity**:
  Proves that the 8 constraints of Eq. (463)–(474) satisfy the linear dependence
  `eq1 + eq3 = eq2 + eq4` (leaving 5 independent variables rather than 4), proves the sharp upper
  bound `Fintype.card (SchurElemTable t l1 q q') ≤ (n + 1) ^ 5`, and constructs an explicit
  witness family at `n = 32 * m` with `Fintype.card (SchurElemTable ...) ≥ (m + 1) ^ 5`,
  refuting the `O(n^4)`-per-entry claim (`not_isBigO_schurElemTable_pow_four`).
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators InnerProductSpace Kronecker Nat
open Matrix Cslib.Quantum

section AppendixCMatrixElements

/-- The 8 nonzero single-qubit matrix entries `(i, σ_a, j)` (`main.tex:551-569`). -/
inductive SingleQubitCell : Type
  | c010 | c111 | c0x1 | c1x0 | c0y1 | c1y0 | c0z0 | c1z1
  deriving DecidableEq

/-- Bra bit `i ∈ {0, 1}` of a `SingleQubitCell`. -/
def SingleQubitCell.bra : SingleQubitCell → Bool
  | .c010 | .c0x1 | .c0y1 | .c0z0 => false
  | .c111 | .c1x0 | .c1y0 | .c1z1 => true

/-- Pauli operator `σ_a` of a `SingleQubitCell`. -/
def SingleQubitCell.pauli : SingleQubitCell → PauliLabel
  | .c010 | .c111 => .id
  | .c0x1 | .c1x0 => .x
  | .c0y1 | .c1y0 => .y
  | .c0z0 | .c1z1 => .z

/-- Ket bit `j ∈ {0, 1}` of a `SingleQubitCell`. -/
def SingleQubitCell.ket : SingleQubitCell → Bool
  | .c010 | .c1x0 | .c1y0 | .c0z0 => false
  | .c111 | .c0x1 | .c0y1 | .c1z1 => true

/-- Equivalence `SingleQubitCell ≃ Fin 8`. -/
def SingleQubitCell.equivFin8 : SingleQubitCell ≃ Fin 8 where
  toFun
    | .c010 => 0
    | .c111 => 1
    | .c0x1 => 2
    | .c1x0 => 3
    | .c0y1 => 4
    | .c1y0 => 5
    | .c0z0 => 6
    | .c1z1 => 7
  invFun i :=
    match i.1 with
    | 0 => .c010
    | 1 => .c111
    | 2 => .c0x1
    | 3 => .c1x0
    | 4 => .c0y1
    | 5 => .c1y0
    | 6 => .c0z0
    | _ => .c1z1
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SingleQubitCell :=
  Fintype.ofEquiv (Fin 8) SingleQubitCell.equivFin8.symm

private theorem prod_singleQubitCell {M : Type*} [CommMonoid M] (f : SingleQubitCell → M) :
    ∏ c : SingleQubitCell, f c =
      f .c010 * f .c111 * f .c0x1 * f .c1x0 * f .c0y1 * f .c1y0 * f .c0z0 * f .c1z1 := by
  have huniv : (Finset.univ : Finset SingleQubitCell) =
      {.c010, .c111, .c0x1, .c1x0, .c0y1, .c1y0, .c0z0, .c1z1} := by
    ext c; cases c <;> simp
  rw [huniv]
  simp [mul_assoc]

private theorem sum_singleQubitCell {M : Type*} [AddCommMonoid M] (f : SingleQubitCell → M) :
    ∑ c : SingleQubitCell, f c =
      f .c010 + f .c111 + f .c0x1 + f .c1x0 + f .c0y1 + f .c1y0 + f .c0z0 + f .c1z1 := by
  have huniv : (Finset.univ : Finset SingleQubitCell) =
      {.c010, .c111, .c0x1, .c1x0, .c0y1, .c1y0, .c0z0, .c1z1} := by
    ext c; cases c <;> simp
  rw [huniv]
  simp [add_assoc]

private def SingleQubitCell.ofTriple? (b : Bool) (a : PauliLabel) (b' : Bool) :
    Option SingleQubitCell :=
  match b, a, b' with
  | false, .id, false => some .c010
  | true, .id, true => some .c111
  | false, .x, true => some .c0x1
  | true, .x, false => some .c1x0
  | false, .y, true => some .c0y1
  | true, .y, false => some .c1y0
  | false, .z, false => some .c0z0
  | true, .z, true => some .c1z1
  | _, _, _ => none

private theorem pauliMat_eq_zero_of_ofTriple_none {b : Bool} {a : PauliLabel} {b' : Bool}
    (h : SingleQubitCell.ofTriple? b a b' = none) : pauliMat a b b' = 0 := by
  cases b <;> cases a <;> cases b' <;>
    simp_all [SingleQubitCell.ofTriple?, pauliMat_id, pauliMat_x, pauliMat_y, pauliMat_z,
      pauliX_apply, pauliY_apply, pauliZ_apply]

private theorem ofTriple_some_iff (b : Bool) (a : PauliLabel) (b' : Bool) (c : SingleQubitCell) :
    SingleQubitCell.ofTriple? b a b' = some c ↔ c.bra = b ∧ c.pauli = a ∧ c.ket = b' := by
  cases b <;> cases a <;> cases b' <;> cases c <;>
    simp [SingleQubitCell.ofTriple?, SingleQubitCell.bra, SingleQubitCell.pauli,
      SingleQubitCell.ket]

private theorem pauliMat_cell (c : SingleQubitCell) :
    pauliMat c.pauli c.bra c.ket =
      match c with
      | .c1z1 => -1
      | .c0y1 => -Complex.I
      | .c1y0 => Complex.I
      | _ => 1 := by
  cases c <;>
    simp [SingleQubitCell.bra, SingleQubitCell.pauli, SingleQubitCell.ket,
      pauliMat_id, pauliMat_x, pauliMat_y, pauliMat_z, pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Equation (537) / (544): Two-qubit singlet overlap `⟨Ψ | σ_a ⊗ σ_b | Ψ⟩`. -/
theorem singlet_pauli_overlap (a b : PauliLabel) :
    ⟪singletState, (pauliMat a ⊗ₖ pauliMat b).toEuclideanLin singletState⟫_ℂ =
      if a = b then (if a = .id then 1 else -1) else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hstar : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by simp
  have hact : ∀ x : Bool × Bool,
      ((pauliMat a ⊗ₖ pauliMat b).toEuclideanLin singletState).ofLp x =
        ((Real.sqrt 2 : ℂ))⁻¹ *
          (pauliMat a x.1 false * pauliMat b x.2 true -
            pauliMat a x.1 true * pauliMat b x.2 false) := by
    intro x
    change ((pauliMat a ⊗ₖ pauliMat b) *ᵥ singletState.ofLp) x = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, singletState_apply, Matrix.kroneckerMap_apply]
    ring
  simp_rw [Fintype.sum_bool, hact, RCLike.inner_apply, singletState_apply, map_neg, hstar]
  cases a <;> cases b <;>
    simp [pauliMat_id, pauliMat_x, pauliMat_y, pauliMat_z, pauliX_apply, pauliY_apply,
      pauliZ_apply] <;>
    ring_nf <;>
    rw [hsq] <;>
    norm_num

/-- The 12-variable nonnegative integer count table satisfying the 8 constraints of Eq. (463)–(474)
of `main.tex` for computing `F^{i, λ}_{q_λ, q_λ'}`. -/
@[ext]
structure SchurElemTable {n : ℕ} (t : PauliCount n) (l1 : Fin (n / 2 + 1))
    (q q' : Fin (n - 2 * l1.1 + 1)) where
  /-- Count of `(I, I)` singlet pairs. -/
  f11 : ℕ
  /-- Count of `(X, X)` singlet pairs. -/
  fxx : ℕ
  /-- Count of `(Y, Y)` singlet pairs. -/
  fyy : ℕ
  /-- Count of `(Z, Z)` singlet pairs. -/
  fzz : ℕ
  /-- Count of `⟨0|I|0⟩` single-qubit overlaps. -/
  g010 : ℕ
  /-- Count of `⟨1|I|1⟩` single-qubit overlaps. -/
  g111 : ℕ
  /-- Count of `⟨0|X|1⟩` single-qubit overlaps. -/
  g0x1 : ℕ
  /-- Count of `⟨1|X|0⟩` single-qubit overlaps. -/
  g1x0 : ℕ
  /-- Count of `⟨0|Y|1⟩` single-qubit overlaps. -/
  g0y1 : ℕ
  /-- Count of `⟨1|Y|0⟩` single-qubit overlaps. -/
  g1y0 : ℕ
  /-- Count of `⟨0|Z|0⟩` single-qubit overlaps. -/
  g0z0 : ℕ
  /-- Count of `⟨1|Z|1⟩` single-qubit overlaps. -/
  g1z1 : ℕ
  /-- Eq. (465): count of zeros in bra bitstring `s`. -/
  eq1 : g010 + g0z0 + g0x1 + g0y1 = n - 2 * l1.1 - q.1
  /-- Eq. (466): count of zeros in ket bitstring `s'`. -/
  eq2 : g010 + g0z0 + g1x0 + g1y0 = n - 2 * l1.1 - q'.1
  /-- Eq. (467): count of ones in bra bitstring `s`. -/
  eq3 : g111 + g1z1 + g1x0 + g1y0 = q.1
  /-- Eq. (468): count of ones in ket bitstring `s'`. -/
  eq4 : g111 + g1z1 + g0x1 + g0y1 = q'.1
  /-- Eq. (469): total count of `σ_1 = I`. -/
  eq5 : 2 * f11 + g010 + g111 = t.1 .id
  /-- Eq. (470): total count of `σ_x`. -/
  eq6 : 2 * fxx + g0x1 + g1x0 = t.1 .x
  /-- Eq. (471): total count of `σ_y`. -/
  eq7 : 2 * fyy + g0y1 + g1y0 = t.1 .y
  /-- Eq. (472): total count of `σ_z`. -/
  eq8 : 2 * fzz + g0z0 + g1z1 = t.1 .z

/-- The 8 single-qubit counts of any `SchurElemTable` sum to `n - 2 * l1`. -/
theorem SchurElemTable.sum_g {n : ℕ} {t : PauliCount n} {l1 : Fin (n / 2 + 1)}
    {q q' : Fin (n - 2 * l1.1 + 1)} (c : SchurElemTable t l1 q q') :
    c.g010 + c.g111 + c.g0x1 + c.g1x0 + c.g0y1 + c.g1y0 + c.g0z0 + c.g1z1 = n - 2 * l1.1 := by
  have h1 := c.eq1; have h3 := c.eq3; have hq := q.2; omega

/-- The 4 singlet-pair counts of any `SchurElemTable` sum to `l1`. -/
theorem SchurElemTable.sum_f {n : ℕ} {t : PauliCount n} {l1 : Fin (n / 2 + 1)}
    {q q' : Fin (n - 2 * l1.1 + 1)} (c : SchurElemTable t l1 q q') :
    c.f11 + c.fxx + c.fyy + c.fzz = l1.1 := by
  have ht : t.1 .id + t.1 .x + t.1 .y + t.1 .z = n := by
    have h := t.2
    rw [sum_pauliLabel] at h
    exact h
  have h5 := c.eq5; have h6 := c.eq6; have h7 := c.eq7; have h8 := c.eq8
  have hg := c.sum_g; have hl := l1.2
  omega

/-- **Linear dependence among Eq. (465)–(468)**: `(eq1) + (eq3) = (eq2) + (eq4)`, showing that the
first four constraints have rank at most 3 and the 8 constraints of Eq. (463)–(474) leave 5 free
variables rather than 4 (see Remark 1 / `main.tex:573`). -/
theorem schurElemTable_constraint_dependent {n : ℕ} {t : PauliCount n} {l1 : Fin (n / 2 + 1)}
    {q q' : Fin (n - 2 * l1.1 + 1)} (c : SchurElemTable t l1 q q') :
    (c.g010 + c.g0z0 + c.g0x1 + c.g0y1) + (c.g111 + c.g1z1 + c.g1x0 + c.g1y0) =
      (c.g010 + c.g0z0 + c.g1x0 + c.g1y0) + (c.g111 + c.g1z1 + c.g0x1 + c.g0y1) := by
  omega

/-- Encoding of a `SchurElemTable` into the 5 independent coordinates
`(f11, fxx, fyy, g010, g0x1) ∈ (Fin (n + 1))^5`. -/
def schurElemTableToFive {n : ℕ} {t : PauliCount n} {l1 : Fin (n / 2 + 1)}
    {q q' : Fin (n - 2 * l1.1 + 1)} (c : SchurElemTable t l1 q q') :
    Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
  have hf := c.sum_f
  have hg := c.sum_g
  (⟨c.f11, by omega⟩, ⟨c.fxx, by omega⟩, ⟨c.fyy, by omega⟩, ⟨c.g010, by omega⟩, ⟨c.g0x1, by omega⟩)

/-- The 5-coordinate projection `schurElemTableToFive` is injective. -/
theorem schurElemTableToFive_injective {n : ℕ} {t : PauliCount n} {l1 : Fin (n / 2 + 1)}
    {q q' : Fin (n - 2 * l1.1 + 1)} :
    Function.Injective (schurElemTableToFive (t := t) (l1 := l1) (q := q) (q' := q')) := by
  intro c₁ c₂ h
  have hf11 : c₁.f11 = c₂.f11 := congrArg (fun p => p.1.1) h
  have hfxx : c₁.fxx = c₂.fxx := congrArg (fun p => p.2.1.1) h
  have hfyy : c₁.fyy = c₂.fyy := congrArg (fun p => p.2.2.1.1) h
  have hg010 : c₁.g010 = c₂.g010 := congrArg (fun p => p.2.2.2.1.1) h
  have hg0x1 : c₁.g0x1 = c₂.g0x1 := congrArg (fun p => p.2.2.2.2.1) h
  have hg111 : c₁.g111 = c₂.g111 := by have := c₁.eq5; have := c₂.eq5; omega
  have hg1x0 : c₁.g1x0 = c₂.g1x0 := by have := c₁.eq6; have := c₂.eq6; omega
  have hysum : c₁.g0y1 + c₁.g1y0 = c₂.g0y1 + c₂.g1y0 := by
    have := c₁.eq7; have := c₂.eq7; omega
  have hydiff : (c₁.g0y1 : ℤ) - c₁.g1y0 = (c₂.g0y1 : ℤ) - c₂.g1y0 := by
    have h3₁ : (c₁.g111 : ℤ) + c₁.g1z1 + c₁.g1x0 + c₁.g1y0 = q.1 := by exact_mod_cast c₁.eq3
    have h4₁ : (c₁.g111 : ℤ) + c₁.g1z1 + c₁.g0x1 + c₁.g0y1 = q'.1 := by exact_mod_cast c₁.eq4
    have h3₂ : (c₂.g111 : ℤ) + c₂.g1z1 + c₂.g1x0 + c₂.g1y0 = q.1 := by exact_mod_cast c₂.eq3
    have h4₂ : (c₂.g111 : ℤ) + c₂.g1z1 + c₂.g0x1 + c₂.g0y1 = q'.1 := by exact_mod_cast c₂.eq4
    have hx0 : (c₁.g0x1 : ℤ) = c₂.g0x1 := by exact_mod_cast hg0x1
    have hx1 : (c₁.g1x0 : ℤ) = c₂.g1x0 := by exact_mod_cast hg1x0
    linarith
  have hg0y1 : c₁.g0y1 = c₂.g0y1 := by omega
  have hg1y0 : c₁.g1y0 = c₂.g1y0 := by omega
  have hg0z0 : c₁.g0z0 = c₂.g0z0 := by have := c₁.eq1; have := c₂.eq1; omega
  have hg1z1 : c₁.g1z1 = c₂.g1z1 := by have := c₁.eq3; have := c₂.eq3; omega
  have hfzz : c₁.fzz = c₂.fzz := by have := c₁.eq8; have := c₂.eq8; omega
  exact SchurElemTable.ext hf11 hfxx hfyy hfzz hg010 hg111 hg0x1 hg1x0 hg0y1 hg1y0 hg0z0 hg1z1

instance instDecidableEqSchurElemTable {n : ℕ} (t : PauliCount n)
    (l1 : Fin (n / 2 + 1)) (q q' : Fin (n - 2 * l1.1 + 1)) :
    DecidableEq (SchurElemTable t l1 q q') := fun c₁ c₂ =>
  decidable_of_iff (schurElemTableToFive c₁ = schurElemTableToFive c₂)
    schurElemTableToFive_injective.eq_iff

noncomputable instance instFintypeSchurElemTable {n : ℕ} (t : PauliCount n)
    (l1 : Fin (n / 2 + 1)) (q q' : Fin (n - 2 * l1.1 + 1)) :
    Fintype (SchurElemTable t l1 q q') :=
  Fintype.ofInjective (schurElemTableToFive (t := t) (l1 := l1) (q := q) (q' := q'))
    schurElemTableToFive_injective

/-- **Sharp upper bound on the Appendix C summation domain**: each `SchurElemTable` has at most
`(n + 1) ^ 5` valid tuples (giving `O(n^5)` naive evaluation per component and `O(n^{11})` across
all `O(n^6)` components). -/
theorem card_schurElemTable_le {n : ℕ} (t : PauliCount n) (l1 : Fin (n / 2 + 1))
    (q q' : Fin (n - 2 * l1.1 + 1)) :
    Fintype.card (SchurElemTable t l1 q q') ≤ (n + 1) ^ 5 := by
  have hle := Fintype.card_le_of_injective
    (schurElemTableToFive (t := t) (l1 := l1) (q := q) (q' := q')) schurElemTableToFive_injective
  simpa [Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc] using hle

/-- **Equation (455) of `main.tex`**: Analytical closed-form expression for the Schur-basis matrix
element `F^{i, λ}_{q_λ, q_λ'}` of the symmetrized Pauli operator `A_i`. -/
noncomputable def schurMatrixElement {n : ℕ} (t : PauliCount n) (l1 : Fin (n / 2 + 1))
    (q q' : Fin (n - 2 * l1.1 + 1)) : ℂ :=
  ∑ c : SchurElemTable t l1 q q',
    ((Real.sqrt ((Nat.choose (n - 2 * l1.1) q.1 * Nat.choose (n - 2 * l1.1) q'.1 : ℕ)) : ℂ))⁻¹ *
      (Complex.I : ℂ) ^
        ((2 * (c.fxx + c.fyy + c.fzz + c.g1z1 : ℕ) + c.g1y0 : ℤ) - (c.g0y1 : ℤ)) *
      (((l1.1 ! * (n - 2 * l1.1)! : ℕ) : ℂ) /
        ((c.f11 ! * c.fxx ! * c.fyy ! * c.fzz ! *
          c.g010 ! * c.g111 ! * c.g0x1 ! * c.g1x0 ! *
          c.g0y1 ! * c.g1y0 ! * c.g0z0 ! * c.g1z1 ! : ℕ) : ℂ))

private theorem sum_sum_prod_eq_prod_sum_sum {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] (F : ι → α → β → ℂ) :
    (∑ a : ι → α, ∑ b : ι → β, ∏ k : ι, F k (a k) (b k)) =
      ∏ k : ι, ∑ x : α, ∑ y : β, F k x y := by
  let ep : ((ι → α) × (ι → β)) ≃ (ι → α × β) :=
    { toFun := fun p k => (p.1 k, p.2 k)
      invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv ep (fun x => ∏ k, F k (x.1 k) (x.2 k))
    (fun f => ∏ k, F k (f k).1 (f k).2) (fun _ => rfl)]
  rw [← Fintype.prod_sum (fun k (p : α × β) => F k p.1 p.2)]
  refine Finset.prod_congr rfl fun k _ => Fintype.sum_prod_type _

/-- Factorization of a Pauli word matrix element between canonical Schur states into `l1` singlet
overlaps and a single Dicke-state matrix element (Eq. (527)). -/
private theorem pauliWord_canonicalSchurState_inner {n : ℕ} (w : Fin n → PauliLabel)
    (l1 : Fin (n / 2 + 1)) (q q' : Fin (n - 2 * l1.1 + 1)) :
    ⟪canonicalSchurState n l1 q, (pauliWord w).toEuclideanLin (canonicalSchurState n l1 q')⟫_ℂ =
      (∏ k : Fin l1.1,
          ⟪singletState,
            (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ
              pauliMat (w ⟨2 * k.1 + 1, by omega⟩)).toEuclideanLin singletState⟫_ℂ) *
        ⟪dickeState (n - 2 * l1.1) q,
          (pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩)).toEuclideanLin
            (dickeState (n - 2 * l1.1) q')⟫_ℂ := by
  let e : (Fin n → Bool) ≃ (Fin l1.1 → Bool × Bool) × (Fin (n - 2 * l1.1) → Bool) :=
    { toFun := fun x =>
        (fun k => (x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩),
         fun j => x ⟨2 * l1.1 + j.1, by omega⟩)
      invFun := fun p i =>
        if h : i.1 < 2 * l1.1 then
          if i.1 % 2 = 0 then (p.1 ⟨i.1 / 2, by omega⟩).1 else (p.1 ⟨i.1 / 2, by omega⟩).2
        else p.2 ⟨i.1 - 2 * l1.1, by omega⟩
      left_inv := fun x => by
        ext i
        by_cases h : i.1 < 2 * l1.1
        · by_cases hm : i.1 % 2 = 0
          · simp only [h, hm, ↓reduceDIte, ↓reduceIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · simp only [h, hm, ↓reduceDIte, ↓reduceIte]
            congr 1; exact Fin.ext (by dsimp only; omega)
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext ?_ ?_
        · ext k
          · have h0 : 2 * k.1 < 2 * l1.1 := by omega
            have hm0 : (2 * k.1) % 2 = 0 := by omega
            simp [h0, hm0]
          · have h1 : 2 * k.1 + 1 < 2 * l1.1 := by omega
            have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
            simp [h1, hd]
        · ext j
          have hge : ¬(2 * l1.1 + j.1 < 2 * l1.1) := by omega
          simp [hge] }
  have hprod_w : ∀ x y : Fin n → Bool,
      pauliWord w x y =
        (∏ k : Fin l1.1,
          (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩))
            ((e x).1 k) ((e y).1 k)) *
        pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩) (e x).2 (e y).2 := by
    intro x y
    rw [pauliWord_apply, pauliWord_apply]
    let eIdx : Fin n ≃ (Fin l1.1 × Bool) ⊕ Fin (n - 2 * l1.1) :=
      { toFun := fun i =>
          if h : i.1 < 2 * l1.1 then
            Sum.inl (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
          else Sum.inr ⟨i.1 - 2 * l1.1, by omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl (k, false) => ⟨2 * k.1, by omega⟩
          | Sum.inl (k, true) => ⟨2 * k.1 + 1, by omega⟩
          | Sum.inr j => ⟨2 * l1.1 + j.1, by omega⟩
        left_inv := fun i => by
          apply Fin.ext
          by_cases h : i.1 < 2 * l1.1
          · by_cases hm : i.1 % 2 = 1 <;> simp [h, hm] <;> omega
          · simp [h]; omega
        right_inv := fun s => by
          rcases s with ⟨k, b⟩ | j
          · cases b
            · have h0 : 2 * k.1 < 2 * l1.1 := by omega
              simp [h0]
            · have h1 : 2 * k.1 + 1 < 2 * l1.1 := by omega
              have hm1 : (2 * k.1 + 1) % 2 = 1 := by omega
              have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
              simp [h1, hm1, hd]
          · have hge : ¬(2 * l1.1 + j.1 < 2 * l1.1) := by omega
            simp [hge] }
    rw [← Fintype.prod_equiv eIdx.symm
      (fun s => pauliMat (w (eIdx.symm s)) (x (eIdx.symm s)) (y (eIdx.symm s))) _ (fun _ => rfl)]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.prod_bool, Matrix.kroneckerMap_apply, mul_comm]
    rfl
  -- Expand inner product as double sum over `x, y : Fin n → Bool` and factor via `e`:
  rw [PiLp.inner_apply]
  have hLHS_exp :
      (∑ x : Fin n → Bool,
          ⟪(canonicalSchurState n l1 q).ofLp x,
            ((pauliWord w).toEuclideanLin (canonicalSchurState n l1 q')).ofLp x⟫_ℂ) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (starRingEnd ℂ) ((canonicalSchurState n l1 q).ofLp x) *
            pauliWord w x y * (canonicalSchurState n l1 q').ofLp y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((pauliWord w *ᵥ (canonicalSchurState n l1 q').ofLp) x) *
      (starRingEnd ℂ) ((canonicalSchurState n l1 q).ofLp x) = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hLHS_exp]
  have hsum_e :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (starRingEnd ℂ) ((canonicalSchurState n l1 q).ofLp x) *
            pauliWord w x y * (canonicalSchurState n l1 q').ofLp y) =
        (∑ a : Fin l1.1 → Bool × Bool, ∑ b : Fin l1.1 → Bool × Bool,
          ∏ k : Fin l1.1,
            (starRingEnd ℂ) (singletState.ofLp (a k)) *
              (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩))
                (a k) (b k) *
              singletState.ofLp (b k)) *
        (∑ s : Fin (n - 2 * l1.1) → Bool, ∑ s' : Fin (n - 2 * l1.1) → Bool,
          (starRingEnd ℂ) ((dickeState (n - 2 * l1.1) q).ofLp s) *
            pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩) s s' *
            (dickeState (n - 2 * l1.1) q').ofLp s') := by
    rw [Fintype.sum_equiv e _ (fun p => ∑ y : Fin n → Bool,
      (starRingEnd ℂ) ((∏ k : Fin l1.1, singletState.ofLp (p.1 k)) *
        (dickeState (n - 2 * l1.1) q).ofLp p.2) *
      ((∏ k : Fin l1.1,
          (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩))
            (p.1 k) ((e y).1 k)) *
        pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩) p.2 (e y).2) *
      ((∏ k : Fin l1.1, singletState.ofLp ((e y).1 k)) *
        (dickeState (n - 2 * l1.1) q').ofLp (e y).2))
      (fun x => Finset.sum_congr rfl fun y _ => by
        rw [canonicalSchurState_apply, canonicalSchurState_apply, hprod_w]; rfl)]
    have hinner : ∀ p : (Fin l1.1 → Bool × Bool) × (Fin (n - 2 * l1.1) → Bool),
        (∑ y : Fin n → Bool,
          (starRingEnd ℂ) ((∏ k : Fin l1.1, singletState.ofLp (p.1 k)) *
            (dickeState (n - 2 * l1.1) q).ofLp p.2) *
          ((∏ k : Fin l1.1,
              (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩))
                (p.1 k) ((e y).1 k)) *
            pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩) p.2 (e y).2) *
          ((∏ k : Fin l1.1, singletState.ofLp ((e y).1 k)) *
            (dickeState (n - 2 * l1.1) q').ofLp (e y).2)) =
          (∑ b : Fin l1.1 → Bool × Bool, ∏ k : Fin l1.1,
            (starRingEnd ℂ) (singletState.ofLp (p.1 k)) *
              (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩))
                (p.1 k) (b k) *
              singletState.ofLp (b k)) *
          (∑ s' : Fin (n - 2 * l1.1) → Bool,
            (starRingEnd ℂ) ((dickeState (n - 2 * l1.1) q).ofLp p.2) *
              pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩) p.2 s' *
              (dickeState (n - 2 * l1.1) q').ofLp s') := by
      intro p
      rw [Fintype.sum_equiv e _ (fun r =>
        (∏ k : Fin l1.1,
          (starRingEnd ℂ) (singletState.ofLp (p.1 k)) *
            (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩))
              (p.1 k) (r.1 k) *
            singletState.ofLp (r.1 k)) *
        ((starRingEnd ℂ) ((dickeState (n - 2 * l1.1) q).ofLp p.2) *
          pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩) p.2 r.2 *
          (dickeState (n - 2 * l1.1) q').ofLp r.2)) (fun y => by
            rw [map_mul, map_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring)]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsum_e]
  congr 1
  · -- Factor `∑ a, ∑ b, ∏ k, ...` as `∏ k, ⟨Ψ | σ ⊗ σ | Ψ⟩`:
    trans (∏ k : Fin l1.1, ∑ ab : Bool × Bool, ∑ cd : Bool × Bool,
      (starRingEnd ℂ) (singletState.ofLp ab) *
        (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩)) ab cd *
        singletState.ofLp cd)
    · exact sum_sum_prod_eq_prod_sum_sum (fun (k : Fin l1.1) (ab cd : Bool × Bool) =>
        (starRingEnd ℂ) (singletState.ofLp ab) *
          (pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ pauliMat (w ⟨2 * k.1 + 1, by omega⟩)) ab cd *
          singletState.ofLp cd)
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun ab _ => ?_
      change _ = (((pauliMat (w ⟨2 * k.1, by omega⟩) ⊗ₖ
        pauliMat (w ⟨2 * k.1 + 1, by omega⟩)) *ᵥ
        singletState.ofLp) ab) * (starRingEnd ℂ) (singletState.ofLp ab)
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun cd _ => by ring
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    change _ = ((pauliWord (fun j : Fin (n - 2 * l1.1) => w ⟨2 * l1.1 + j.1, by omega⟩) *ᵥ
      (dickeState (n - 2 * l1.1) q').ofLp) s) *
      (starRingEnd ℂ) ((dickeState (n - 2 * l1.1) q).ofLp s)
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => by ring

/-- **Appendix C Lemma (`main.tex:450-476`, Eq. (455))**: The Schur-basis block matrix element
`F^{i, λ}_{q_λ, q_λ'}` of the completely symmetrized Pauli operator `A_i = symPauliBasis n t`
equals the exact closed-form combinatorial sum `schurMatrixElement t l1 q q'`. -/
theorem lemma_sn_f_formula {n : ℕ} (t : PauliCount n) (l1 : Fin (n / 2 + 1))
    (q q' : Fin (n - 2 * l1.1 + 1)) :
    (qubitSchurBasis n).block (symPauliBasis n t) l1 q q' =
      schurMatrixElement t l1 q q' := by
  rw [qubitSchurBasis_block_apply, symPauliBasis_apply, symPauliOp_eq_sum, map_sum,
    LinearMap.sum_apply, inner_sum]
  simp_rw [pauliWord_canonicalSchurState_inner, singlet_pauli_overlap]
  let m := n - 2 * l1.1
  let normInv : ℂ := ((Real.sqrt ((Nat.choose m q.1 * Nat.choose m q'.1 : ℕ)) : ℂ))⁻¹
  have hnorm_eq :
      ((Real.sqrt (Nat.choose m q.1) : ℂ))⁻¹ * ((Real.sqrt (Nat.choose m q'.1) : ℂ))⁻¹ =
        normInv := by
    dsimp only [normInv]
    rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast; rfl
  -- Expand the Dicke matrix element on the tail `m` qubits:
  have hdicke_mat : ∀ (w_tail : Fin (n - 2 * l1.1) → PauliLabel),
      ⟪dickeState (n - 2 * l1.1) q, (pauliWord w_tail).toEuclideanLin
          (dickeState (n - 2 * l1.1) q')⟫_ℂ =
        normInv * ∑ s : Fin m → Bool, ∑ s' : Fin m → Bool,
          if hammingWeight s = q.1 ∧ hammingWeight s' = q'.1 then
            ∏ j : Fin m, pauliMat (w_tail j) (s j) (s' j)
          else 0 := by
    intro w_tail
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change ((pauliWord w_tail *ᵥ (dickeState m q').ofLp) s) *
      (starRingEnd ℂ) ((dickeState m q).ofLp s) = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [pauliWord_apply, dickeState_apply, dickeState_apply]
    by_cases hs : hammingWeight s = q.1 <;> by_cases hs' : hammingWeight s' = q'.1
    · simp only [hs, hs', and_self, ↓reduceIte]
      have hstar : (starRingEnd ℂ) ((Real.sqrt (Nat.choose m q.1) : ℂ))⁻¹ =
          ((Real.sqrt (Nat.choose m q.1) : ℂ))⁻¹ := by simp
      rw [hstar, ← hnorm_eq]; ring
    · simp [hs, hs']
    · simp [hs, hs']
    · simp [hs, hs']
  simp_rw [hdicke_mat]
  -- Define the set of valid `(u : Fin l1 → PauliLabel, g : Fin m → SingleQubitCell)` assignments:
  let pairCount (u : Fin l1.1 → PauliLabel) (a : PauliLabel) : ℕ :=
    (Finset.univ.filter fun k : Fin l1.1 => u k = a).card
  let cellCount (g : Fin m → SingleQubitCell) (c : SingleQubitCell) : ℕ :=
    (Finset.univ.filter fun j : Fin m => g j = c).card
  let validPairs : Finset ((Fin l1.1 → PauliLabel) × (Fin m → SingleQubitCell)) :=
    Finset.univ.filter fun ug =>
      (cellCount ug.2 .c010 + cellCount ug.2 .c0z0 + cellCount ug.2 .c0x1 + cellCount ug.2 .c0y1 =
        m - q.1) ∧
      (cellCount ug.2 .c010 + cellCount ug.2 .c0z0 + cellCount ug.2 .c1x0 + cellCount ug.2 .c1y0 =
        m - q'.1) ∧
      (cellCount ug.2 .c111 + cellCount ug.2 .c1z1 + cellCount ug.2 .c1x0 + cellCount ug.2 .c1y0 =
        q.1) ∧
      (cellCount ug.2 .c111 + cellCount ug.2 .c1z1 + cellCount ug.2 .c0x1 + cellCount ug.2 .c0y1 =
        q'.1) ∧
      (2 * pairCount ug.1 .id + cellCount ug.2 .c010 + cellCount ug.2 .c111 = t.1 .id) ∧
      (2 * pairCount ug.1 .x + cellCount ug.2 .c0x1 + cellCount ug.2 .c1x0 = t.1 .x) ∧
      (2 * pairCount ug.1 .y + cellCount ug.2 .c0y1 + cellCount ug.2 .c1y0 = t.1 .y) ∧
      (2 * pairCount ug.1 .z + cellCount ug.2 .c0z0 + cellCount ug.2 .c1z1 = t.1 .z)
  -- Helper: build `w : Fin n → PauliLabel` from `(u, g)`:
  let mkWord (u : Fin l1.1 → PauliLabel) (g : Fin m → SingleQubitCell) : Fin n → PauliLabel :=
    fun i =>
      if h : i.1 < 2 * l1.1 then u ⟨i.1 / 2, by omega⟩
      else (g ⟨i.1 - 2 * l1.1, by omega⟩).pauli
  -- Helper: wordCount of `mkWord u g`:
  have hwordCount_mkWord : ∀ (u : Fin l1.1 → PauliLabel) (g : Fin m → SingleQubitCell)
      (a : PauliLabel),
      (wordCount (mkWord u g)).1 a =
        2 * pairCount u a + (Finset.univ.filter fun j : Fin m => (g j).pauli = a).card := by
    intro u g a
    rw [wordCount_apply, ← Fintype.card_subtype]
    have heq : {i : Fin n // mkWord u g i = a} ≃
        ({kb : Fin l1.1 × Bool // u kb.1 = a} ⊕ {j : Fin m // (g j).pauli = a}) :=
      { toFun := fun ⟨i, hi⟩ =>
          if hlt : i.1 < 2 * l1.1 then
            Sum.inl ⟨(⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1)), by
              simpa [mkWord, hlt] using hi⟩
          else
            Sum.inr ⟨⟨i.1 - 2 * l1.1, by omega⟩, by
              simpa [mkWord, hlt] using hi⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨⟨k, false⟩, hk⟩ => ⟨⟨2 * k.1, by omega⟩, by
              have h0 : 2 * k.1 < 2 * l1.1 := by omega
              have hd : 2 * k.1 / 2 = k.1 := by omega
              simpa [mkWord, h0, hd] using hk⟩
          | Sum.inl ⟨⟨k, true⟩, hk⟩ => ⟨⟨2 * k.1 + 1, by omega⟩, by
              have h1 : 2 * k.1 + 1 < 2 * l1.1 := by omega
              have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
              simpa [mkWord, h1, hd] using hk⟩
          | Sum.inr ⟨j, hj⟩ => ⟨⟨2 * l1.1 + j.1, by omega⟩, by
              have hge : ¬(2 * l1.1 + j.1 < 2 * l1.1) := by omega
              have hs : 2 * l1.1 + j.1 - 2 * l1.1 = j.1 := by omega
              simpa [mkWord, hge, hs] using hj⟩
        left_inv := fun ⟨i, _⟩ => by
          apply Subtype.ext
          apply Fin.ext
          by_cases hlt : i.1 < 2 * l1.1
          · by_cases hm : i.1 % 2 = 1 <;> simp [hlt, hm] <;> omega
          · simp [hlt]; omega
        right_inv := fun s => by
          rcases s with ⟨⟨k, b⟩, _⟩ | ⟨j, _⟩
          · cases b
            · have h0 : 2 * k.1 < 2 * l1.1 := by omega
              have hd : 2 * k.1 / 2 = k.1 := by omega
              simp [h0, hd]
            · have h1 : 2 * k.1 + 1 < 2 * l1.1 := by omega
              have hm1 : (2 * k.1 + 1) % 2 = 1 := by omega
              have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
              simp [h1, hm1, hd]
          · have hge : ¬(2 * l1.1 + j.1 < 2 * l1.1) := by omega
            simp [hge] }
    rw [Fintype.card_congr heq, Fintype.card_sum]
    congr 1
    · have heq2 : {kb : Fin l1.1 × Bool // u kb.1 = a} ≃ ({k : Fin l1.1 // u k = a} × Bool) :=
        { toFun := fun ⟨kb, h⟩ => (⟨kb.1, h⟩, kb.2)
          invFun := fun ⟨⟨k, h⟩, b⟩ => ⟨(k, b), h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq2, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype,
        mul_comm]
    · rw [Fintype.card_subtype]
  -- Cell counts by Pauli / bra / ket:
  have hcell_pauli : ∀ (g : Fin m → SingleQubitCell),
      ((Finset.univ.filter fun j : Fin m => (g j).pauli = .id).card =
          cellCount g .c010 + cellCount g .c111) ∧
      ((Finset.univ.filter fun j : Fin m => (g j).pauli = .x).card =
          cellCount g .c0x1 + cellCount g .c1x0) ∧
      ((Finset.univ.filter fun j : Fin m => (g j).pauli = .y).card =
          cellCount g .c0y1 + cellCount g .c1y0) ∧
      ((Finset.univ.filter fun j : Fin m => (g j).pauli = .z).card =
          cellCount g .c0z0 + cellCount g .c1z1) := by
    intro g
    have hsplit : ∀ (p : SingleQubitCell → Bool) (c₁ c₂ : SingleQubitCell),
        c₁ ≠ c₂ → (∀ c, p c = true ↔ c = c₁ ∨ c = c₂) →
        (Finset.univ.filter fun j : Fin m => p (g j) = true).card =
          cellCount g c₁ + cellCount g c₂ := by
      intro p c₁ c₂ hne hp
      have hunion : (Finset.univ.filter fun j : Fin m => p (g j) = true) =
          (Finset.univ.filter fun j : Fin m => g j = c₁) ∪
          (Finset.univ.filter fun j : Fin m => g j = c₂) := by
        ext j; simp [hp]
      rw [hunion, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact hne (h1.symm.trans h2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hsplit (fun c => decide (c.pauli = .id)) .c010 .c111 (by decide)
        (fun c => by cases c <;> simp [SingleQubitCell.pauli])
    · exact hsplit (fun c => decide (c.pauli = .x)) .c0x1 .c1x0 (by decide)
        (fun c => by cases c <;> simp [SingleQubitCell.pauli])
    · exact hsplit (fun c => decide (c.pauli = .y)) .c0y1 .c1y0 (by decide)
        (fun c => by cases c <;> simp [SingleQubitCell.pauli])
    · exact hsplit (fun c => decide (c.pauli = .z)) .c0z0 .c1z1 (by decide)
        (fun c => by cases c <;> simp [SingleQubitCell.pauli])
  have hcell_bits : ∀ (g : Fin m → SingleQubitCell),
      (hammingWeight (fun j => (g j).bra) =
          cellCount g .c111 + cellCount g .c1z1 + cellCount g .c1x0 + cellCount g .c1y0) ∧
      (m - hammingWeight (fun j => (g j).bra) =
          cellCount g .c010 + cellCount g .c0z0 + cellCount g .c0x1 + cellCount g .c0y1) ∧
      (hammingWeight (fun j => (g j).ket) =
          cellCount g .c111 + cellCount g .c1z1 + cellCount g .c0x1 + cellCount g .c0y1) ∧
      (m - hammingWeight (fun j => (g j).ket) =
          cellCount g .c010 + cellCount g .c0z0 + cellCount g .c1x0 + cellCount g .c1y0) := by
    intro g
    have hsum_all : ∑ c : SingleQubitCell, cellCount g c = m := by
      have h := Finset.card_eq_sum_card_fiberwise (f := g)
        (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset SingleQubitCell))
        (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    rw [sum_singleQubitCell] at hsum_all
    have h4 : ∀ (p : SingleQubitCell → Bool) (c₁ c₂ c₃ c₄ : SingleQubitCell),
        (∀ c, p c = true ↔ c = c₁ ∨ c = c₂ ∨ c = c₃ ∨ c = c₄) →
        c₁ ≠ c₂ → c₁ ≠ c₃ → c₁ ≠ c₄ → c₂ ≠ c₃ → c₂ ≠ c₄ → c₃ ≠ c₄ →
        (Finset.univ.filter fun j : Fin m => p (g j) = true).card =
          cellCount g c₁ + cellCount g c₂ + cellCount g c₃ + cellCount g c₄ := by
      intro p c₁ c₂ c₃ c₄ hp h12 h13 h14 h23 h24 h34
      have hcard_sum : (Finset.univ.filter fun j : Fin m => p (g j) = true).card =
          ∑ c ∈ ({c₁, c₂, c₃, c₄} : Finset SingleQubitCell), cellCount g c := by
        exact (Finset.card_eq_sum_card_fiberwise (f := g)
          (s := Finset.univ.filter fun j : Fin m => p (g j) = true)
          (t := {c₁, c₂, c₃, c₄}) (fun j hj => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simpa [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using
              (hp (g j)).mp hj)).trans (Finset.sum_congr rfl fun c hc => by
                congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro h; exact h.2
                · intro h; refine ⟨(hp (g j)).mpr ?_, h⟩
                  rw [h]; simpa using hc)
      rw [hcard_sum]
      simp [Finset.sum_insert, h12, h13, h14, h23, h24, h34]
      ring
    have hbra := h4 SingleQubitCell.bra .c111 .c1z1 .c1x0 .c1y0
      (fun c => by cases c <;> simp [SingleQubitCell.bra])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hket := h4 SingleQubitCell.ket .c111 .c1z1 .c0x1 .c0y1
      (fun c => by cases c <;> simp [SingleQubitCell.ket])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hammingWeight_eq, hammingWeight_eq]
    refine ⟨hbra, by omega, hket, by omega⟩
  -- Rewrite the full sum over `(w, s, s')` to the sum over `validPairs`:
  have hsum_valid :
      (∑ w ∈ pauliWordsOfCount t,
          (∏ k : Fin l1.1,
              if w ⟨2 * k.1, by omega⟩ = w ⟨2 * k.1 + 1, by omega⟩ then
                if w ⟨2 * k.1, by omega⟩ = .id then (1 : ℂ) else -1
              else 0) *
          (normInv * ∑ s : Fin m → Bool, ∑ s' : Fin m → Bool,
            if hammingWeight s = q.1 ∧ hammingWeight s' = q'.1 then
              ∏ j : Fin m, pauliMat (w ⟨2 * l1.1 + j.1, by omega⟩) (s j) (s' j)
            else 0)) =
        ∑ ug ∈ validPairs,
          normInv *
            ((∏ k : Fin l1.1, if ug.1 k = .id then (1 : ℂ) else -1) *
              (∏ j : Fin m, pauliMat (ug.2 j).pauli (ug.2 j).bra (ug.2 j).ket)) := by
    -- Push products inside sums so we have a single triple sum over `(w, s, s')`:
    have hLHS_flat :
        (∑ w ∈ pauliWordsOfCount t,
            (∏ k : Fin l1.1,
                if w ⟨2 * k.1, by omega⟩ = w ⟨2 * k.1 + 1, by omega⟩ then
                  if w ⟨2 * k.1, by omega⟩ = .id then (1 : ℂ) else -1
                else 0) *
            (normInv * ∑ s : Fin m → Bool, ∑ s' : Fin m → Bool,
              if hammingWeight s = q.1 ∧ hammingWeight s' = q'.1 then
                ∏ j : Fin m, pauliMat (w ⟨2 * l1.1 + j.1, by omega⟩) (s j) (s' j)
              else 0)) =
          ∑ x ∈ (pauliWordsOfCount t ×ˢ ((Finset.univ : Finset (Fin m → Bool)) ×ˢ
              (Finset.univ : Finset (Fin m → Bool)))),
            if hammingWeight x.2.1 = q.1 ∧ hammingWeight x.2.2 = q'.1 ∧
                (∀ k : Fin l1.1, x.1 ⟨2 * k.1, by omega⟩ = x.1 ⟨2 * k.1 + 1, by omega⟩) ∧
                (∀ j : Fin m,
                  (SingleQubitCell.ofTriple? (x.2.1 j) (x.1 ⟨2 * l1.1 + j.1, by omega⟩)
                    (x.2.2 j)).isSome) then
              normInv *
                ((∏ k : Fin l1.1, if x.1 ⟨2 * k.1, by omega⟩ = .id then (1 : ℂ) else -1) *
                  (∏ j : Fin m, pauliMat (x.1 ⟨2 * l1.1 + j.1, by omega⟩) (x.2.1 j) (x.2.2 j)))
            else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_product, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases hwt : hammingWeight s = q.1 ∧ hammingWeight s' = q'.1
      · simp only [hwt, ↓reduceIte, true_and]
        by_cases hpair : ∀ k : Fin l1.1, w ⟨2 * k.1, by omega⟩ = w ⟨2 * k.1 + 1, by omega⟩
        · simp only [hpair, implies_true, ↓reduceIte, true_and]
          by_cases hcell : ∀ j : Fin m,
              (SingleQubitCell.ofTriple? (s j) (w ⟨2 * l1.1 + j.1, by omega⟩) (s' j)).isSome
          · simp only [hcell, implies_true, ↓reduceIte]
          · simp only [hcell, ↓reduceIte]
            push Not at hcell
            rcases hcell with ⟨j₀, hj₀⟩
            have hnone : SingleQubitCell.ofTriple? (s j₀) (w ⟨2 * l1.1 + j₀.1, by omega⟩)
                (s' j₀) = none := Option.not_isSome_iff_eq_none.mp hj₀
            have hp0 : (∏ j : Fin m, pauliMat (w ⟨2 * l1.1 + j.1, by omega⟩) (s j) (s' j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j₀) (pauliMat_eq_zero_of_ofTriple_none hnone)
            rw [hp0, mul_zero, mul_zero]
        · simp only [hpair, ↓reduceIte, false_and]
          push Not at hpair
          rcases hpair with ⟨k₀, hk₀⟩
          have hp0 : (∏ k : Fin l1.1, if w ⟨2 * k.1, by omega⟩ = w ⟨2 * k.1 + 1, by omega⟩ then
              if w ⟨2 * k.1, by omega⟩ = .id then (1 : ℂ) else -1 else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
          rw [hp0, zero_mul, mul_zero]
      · have hnot : ¬(hammingWeight s = q.1 ∧ hammingWeight s' = q'.1 ∧
            (∀ k : Fin l1.1, w ⟨2 * k.1, by omega⟩ = w ⟨2 * k.1 + 1, by omega⟩) ∧
            (∀ j : Fin m,
              (SingleQubitCell.ofTriple? (s j) (w ⟨2 * l1.1 + j.1, by omega⟩)
                (s' j)).isSome)) := fun h => hwt ⟨h.1, h.2.1⟩
        simp [hwt, hnot]
    rw [hLHS_flat, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun ug _ => (mkWord ug.1 ug.2, (fun j => (ug.2 j).bra,
        fun j => (ug.2 j).ket))) ?_ ?_ ?_ ?_
    · intro ug hug
      simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hug
      rcases hug with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        mem_pauliWordsOfCount]
      have hcp := hcell_pauli ug.2
      have hcb := hcell_bits ug.2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply Subtype.ext; ext a
        rw [hwordCount_mkWord]
        cases a <;> omega
      · omega
      · omega
      · intro k
        have h0 : 2 * k.1 < 2 * l1.1 := by omega
        have h1 : 2 * k.1 + 1 < 2 * l1.1 := by omega
        have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
        simp [mkWord, h0, h1, hd]
      · intro j
        have hge : ¬(2 * l1.1 + j.1 < 2 * l1.1) := by omega
        have hsub : 2 * l1.1 + j.1 - 2 * l1.1 = j.1 := by omega
        have hsome : SingleQubitCell.ofTriple? (ug.2 j).bra
            (mkWord ug.1 ug.2 ⟨2 * l1.1 + j.1, by omega⟩) (ug.2 j).ket = some (ug.2 j) := by
          rw [ofTriple_some_iff]
          simp [mkWord, hge, hsub]
        simp [hsome]
    · intro ug₁ _ ug₂ _ heq
      have hw : mkWord ug₁.1 ug₁.2 = mkWord ug₂.1 ug₂.2 := congrArg Prod.fst heq
      have hs : (fun j => (ug₁.2 j).bra) = (fun j => (ug₂.2 j).bra) :=
        congrArg (fun x => x.2.1) heq
      have hs' : (fun j => (ug₁.2 j).ket) = (fun j => (ug₂.2 j).ket) :=
        congrArg (fun x => x.2.2) heq
      refine Prod.ext ?_ ?_
      · ext k
        have h0 := congrFun hw ⟨2 * k.1, by omega⟩
        have hlt : 2 * k.1 < 2 * l1.1 := by omega
        have hd : 2 * k.1 / 2 = k.1 := by omega
        simpa [mkWord, hlt, hd] using h0
      · ext j
        have hge : ¬(2 * l1.1 + j.1 < 2 * l1.1) := by omega
        have hsub : 2 * l1.1 + j.1 - 2 * l1.1 = j.1 := by omega
        have hp : (ug₁.2 j).pauli = (ug₂.2 j).pauli := by
          have := congrFun hw ⟨2 * l1.1 + j.1, by omega⟩
          simpa [mkWord, hge, hsub] using this
        have hb : (ug₁.2 j).bra = (ug₂.2 j).bra := congrFun hs j
        have hk : (ug₁.2 j).ket = (ug₂.2 j).ket := congrFun hs' j
        have h1 := (ofTriple_some_iff _ _ _ (ug₁.2 j)).mpr ⟨rfl, rfl, rfl⟩
        have h2 := (ofTriple_some_iff _ _ _ (ug₂.2 j)).mpr ⟨hb.symm, hp.symm, hk.symm⟩
        exact Option.some.inj (h1.symm.trans h2)
    · rintro ⟨w, s, s'⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        mem_pauliWordsOfCount] at hmem
      rcases hmem with ⟨hw_cnt, hs_wt, hs'_wt, hpair, hcell⟩
      let u : Fin l1.1 → PauliLabel := fun k => w ⟨2 * k.1, by omega⟩
      let g : Fin m → SingleQubitCell := fun j =>
        (SingleQubitCell.ofTriple? (s j) (w ⟨2 * l1.1 + j.1, by omega⟩) (s' j)).get (hcell j)
      have hg_spec : ∀ j : Fin m,
          (g j).bra = s j ∧ (g j).pauli = w ⟨2 * l1.1 + j.1, by omega⟩ ∧ (g j).ket = s' j := by
        intro j
        exact (ofTriple_some_iff _ _ _ (g j)).mp (Option.some_get (hcell j)).symm
      have hmk_eq : mkWord u g = w := by
        ext i
        by_cases hlt : i.1 < 2 * l1.1
        · simp only [mkWord, hlt, ↓reduceDIte, u]
          by_cases hm : i.1 % 2 = 0
          · congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [hpair ⟨i.1 / 2, by omega⟩]
            congr 1; exact Fin.ext (by dsimp only; omega)
        · simp only [mkWord, hlt, ↓reduceDIte]
          rw [(hg_spec ⟨i.1 - 2 * l1.1, by omega⟩).2.1]
          congr 1; exact Fin.ext (by dsimp only; omega)
      have hbra_eq : (fun j => (g j).bra) = s := funext fun j => (hg_spec j).1
      have hket_eq : (fun j => (g j).ket) = s' := funext fun j => (hg_spec j).2.2
      refine ⟨(u, g), ?_, Prod.ext hmk_eq (Prod.ext hbra_eq hket_eq)⟩
      simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcp := hcell_pauli g
      have hcb := hcell_bits g
      rw [hbra_eq, hket_eq] at hcb
      have hwc : ∀ a : PauliLabel, (wordCount (mkWord u g)).1 a = t.1 a := fun a => by
        rw [hmk_eq, hw_cnt]
      have h0 := hwc .id; rw [hwordCount_mkWord] at h0
      have hx := hwc .x; rw [hwordCount_mkWord] at hx
      have hy := hwc .y; rw [hwordCount_mkWord] at hy
      have hz := hwc .z; rw [hwordCount_mkWord] at hz
      have hq := q.2; have hq' := q'.2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro ug _
      congr 1
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        have h0 : 2 * k.1 < 2 * l1.1 := by omega
        have hd : 2 * k.1 / 2 = k.1 := by omega
        simp [mkWord, h0, hd]
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hge : ¬(2 * l1.1 + j.1 < 2 * l1.1) := by omega
        have hsub : 2 * l1.1 + j.1 - 2 * l1.1 = j.1 := by omega
        simp [mkWord, hge, hsub]
  rw [hsum_valid]
  -- Phase calculation for any `(u, g) ∈ validPairs`:
  have hphase : ∀ (u : Fin l1.1 → PauliLabel) (g : Fin m → SingleQubitCell),
      (∏ k : Fin l1.1, if u k = .id then (1 : ℂ) else -1) *
        (∏ j : Fin m, pauliMat (g j).pauli (g j).bra (g j).ket) =
      (Complex.I : ℂ) ^
        ((2 * (pairCount u .x + pairCount u .y + pairCount u .z + cellCount g .c1z1 : ℕ) +
          cellCount g .c1y0 : ℤ) - (cellCount g .c0y1 : ℤ)) := by
    intro u g
    have h1 : (∏ k : Fin l1.1, if u k = .id then (1 : ℂ) else -1) =
        (-1 : ℂ) ^ (pairCount u .x + pairCount u .y + pairCount u .z) := by
      have hnon : (Finset.univ.filter fun k : Fin l1.1 => ¬u k = .id).card =
          pairCount u .x + pairCount u .y + pairCount u .z := by
        have hall : pairCount u .id + pairCount u .x + pairCount u .y + pairCount u .z = l1.1 := by
          have h := Finset.card_eq_sum_card_fiberwise (f := u)
            (s := (Finset.univ : Finset (Fin l1.1))) (t := (Finset.univ : Finset PauliLabel))
            (fun _ _ => Finset.mem_univ _)
          rw [Finset.card_univ, Fintype.card_fin] at h
          rw [← sum_pauliLabel]; exact h.symm
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin l1.1))) (p := fun k : Fin l1.1 => u k = .id)
        rw [Finset.card_univ, Fintype.card_fin] at hcomp
        change pairCount u .id + _ = l1.1 at hcomp
        omega
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hnon]
    have h2 : (∏ j : Fin m, pauliMat (g j).pauli (g j).bra (g j).ket) =
        (-1 : ℂ) ^ cellCount g .c1z1 * (-Complex.I) ^ cellCount g .c0y1 *
          Complex.I ^ cellCount g .c1y0 := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := g)
        (t := (Finset.univ : Finset SingleQubitCell)) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ c : SingleQubitCell,
          (∏ j ∈ Finset.univ.filter (fun j : Fin m => g j = c),
            pauliMat (g j).pauli (g j).bra (g j).ket) =
            (pauliMat c.pauli c.bra c.ket) ^ cellCount g c := by
        intro c
        rw [Finset.prod_congr rfl fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [hj]]
        rw [Finset.prod_const]
      simp_rw [hfib, pauliMat_cell]
      rw [prod_singleQubitCell]
      simp [one_pow]; ring
    rw [h1, h2]
    have hneg1 : ∀ k : ℕ, (-1 : ℂ) ^ k = (Complex.I : ℂ) ^ (2 * (k : ℤ)) := fun k => by
      rw [_root_.zpow_mul, zpow_two, Complex.I_mul_I, zpow_natCast]
    have hnegI : ∀ k : ℕ, (-Complex.I : ℂ) ^ k = (Complex.I : ℂ) ^ (-(k : ℤ)) := fun k => by
      have hinv : (-Complex.I : ℂ) = (Complex.I : ℂ)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; simp
      rw [hinv, _root_.zpow_neg, zpow_natCast, inv_pow]
    rw [hneg1, hneg1, hnegI, ← zpow_natCast (Complex.I : ℂ) (cellCount g .c1y0)]
    have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    rw [mul_assoc, ← zpow_add₀ hI0, ← zpow_add₀ hI0, ← zpow_add₀ hI0]
    congr 1; push_cast; ring
  -- Partition `validPairs` by the `SchurElemTable` of counts:
  let toTable (ug : (Fin l1.1 → PauliLabel) × (Fin m → SingleQubitCell))
      (h : ug ∈ validPairs) : SchurElemTable t l1 q q' :=
    let h' := (Finset.mem_filter.mp h).2
    { f11 := pairCount ug.1 .id
      fxx := pairCount ug.1 .x
      fyy := pairCount ug.1 .y
      fzz := pairCount ug.1 .z
      g010 := cellCount ug.2 .c010
      g111 := cellCount ug.2 .c111
      g0x1 := cellCount ug.2 .c0x1
      g1x0 := cellCount ug.2 .c1x0
      g0y1 := cellCount ug.2 .c0y1
      g1y0 := cellCount ug.2 .c1y0
      g0z0 := cellCount ug.2 .c0z0
      g1z1 := cellCount ug.2 .c1z1
      eq1 := h'.1
      eq2 := h'.2.1
      eq3 := h'.2.2.1
      eq4 := h'.2.2.2.1
      eq5 := h'.2.2.2.2.1
      eq6 := h'.2.2.2.2.2.1
      eq7 := h'.2.2.2.2.2.2.1
      eq8 := h'.2.2.2.2.2.2.2 }
  -- Use `Finset.sum_fiberwise_of_maps_to` on `validPairs.attach`:
  rw [← Finset.sum_attach validPairs]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (SchurElemTable t l1 q q')))
    (g := fun x => toTable x.1 x.2) (fun _ _ => Finset.mem_univ _)]
  rw [schurMatrixElement]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∀ x ∈ validPairs.attach.filter (fun x => toTable x.1 x.2 = c),
      normInv * ((∏ k : Fin l1.1, if x.1.1 k = .id then (1 : ℂ) else -1) *
        (∏ j : Fin m, pauliMat (x.1.2 j).pauli (x.1.2 j).bra (x.1.2 j).ket)) =
      normInv * (Complex.I : ℂ) ^
        ((2 * (c.fxx + c.fyy + c.fzz + c.g1z1 : ℕ) + c.g1y0 : ℤ) - (c.g0y1 : ℤ)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
    rw [hphase]
    have hfxx : pairCount x.1.1 .x = c.fxx := congrArg SchurElemTable.fxx hx
    have hfyy : pairCount x.1.1 .y = c.fyy := congrArg SchurElemTable.fyy hx
    have hfzz : pairCount x.1.1 .z = c.fzz := congrArg SchurElemTable.fzz hx
    have hg1z1 : cellCount x.1.2 .c1z1 = c.g1z1 := congrArg SchurElemTable.g1z1 hx
    have hg1y0 : cellCount x.1.2 .c1y0 = c.g1y0 := congrArg SchurElemTable.g1y0 hx
    have hg0y1 : cellCount x.1.2 .c0y1 = c.g0y1 := congrArg SchurElemTable.g0y1 hx
    rw [hfxx, hfyy, hfzz, hg1z1, hg1y0, hg0y1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Count the fiber cardinality via `card_fun_with_counts_mul_prod_factorial`:
  let mF : PauliLabel → ℕ
    | .id => c.f11
    | .x => c.fxx
    | .y => c.fyy
    | .z => c.fzz
  let mG : SingleQubitCell → ℕ
    | .c010 => c.g010
    | .c111 => c.g111
    | .c0x1 => c.g0x1
    | .c1x0 => c.g1x0
    | .c0y1 => c.g0y1
    | .c1y0 => c.g1y0
    | .c0z0 => c.g0z0
    | .c1z1 => c.g1z1
  have hsumF : ∑ a : PauliLabel, mF a = Fintype.card (Fin l1.1) := by
    rw [Fintype.card_fin, sum_pauliLabel]
    exact c.sum_f
  have hsumG : ∑ cell : SingleQubitCell, mG cell = Fintype.card (Fin m) := by
    rw [Fintype.card_fin, sum_singleQubitCell]
    exact c.sum_g
  have hcardF := card_fun_with_counts_mul_prod_factorial mF hsumF
  have hcardG := card_fun_with_counts_mul_prod_factorial mG hsumG
  rw [Fintype.card_fin] at hcardF hcardG
  have hfib_card :
      (validPairs.attach.filter fun x => toTable x.1 x.2 = c).card =
        (Finset.univ.filter fun u : Fin l1.1 → PauliLabel => ∀ a, pairCount u a = mF a).card *
        (Finset.univ.filter fun g : Fin m → SingleQubitCell =>
          ∀ cell, cellCount g cell = mG cell).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun x _ => x.1) ?_ (fun x₁ _ x₂ _ h => Subtype.ext h) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hx
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun a => ?_⟩, ⟨Finset.mem_univ _, fun cell => ?_⟩⟩
      · cases a
        · exact congrArg SchurElemTable.f11 hx
        · exact congrArg SchurElemTable.fxx hx
        · exact congrArg SchurElemTable.fyy hx
        · exact congrArg SchurElemTable.fzz hx
      · cases cell
        · exact congrArg SchurElemTable.g010 hx
        · exact congrArg SchurElemTable.g111 hx
        · exact congrArg SchurElemTable.g0x1 hx
        · exact congrArg SchurElemTable.g1x0 hx
        · exact congrArg SchurElemTable.g0y1 hx
        · exact congrArg SchurElemTable.g1y0 hx
        · exact congrArg SchurElemTable.g0z0 hx
        · exact congrArg SchurElemTable.g1z1 hx
    · intro ug hug
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hug
      have h1 := hug.1.2
      have h2 := hug.2.2
      have hmem : ug ∈ validPairs := by
        simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h1 .id, h1 .x, h1 .y, h1 .z, h2 .c010, h2 .c111, h2 .c0x1, h2 .c1x0,
          h2 .c0y1, h2 .c1y0, h2 .c0z0, h2 .c1z1]
        exact ⟨c.eq1, c.eq2, c.eq3, c.eq4, c.eq5, c.eq6, c.eq7, c.eq8⟩
      refine ⟨⟨ug, hmem⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      exact SchurElemTable.ext (h1 .id) (h1 .x) (h1 .y) (h1 .z) (h2 .c010) (h2 .c111)
        (h2 .c0x1) (h2 .c1x0) (h2 .c0y1) (h2 .c1y0) (h2 .c0z0) (h2 .c1z1)
  have hprodF : ∏ a : PauliLabel, (mF a)! = c.f11 ! * c.fxx ! * c.fyy ! * c.fzz ! := by
    rw [prod_pauliLabel]
  have hprodG : ∏ cell : SingleQubitCell, (mG cell)! =
      c.g010 ! * c.g111 ! * c.g0x1 ! * c.g1x0 ! * c.g0y1 ! * c.g1y0 ! * c.g0z0 ! * c.g1z1 ! := by
    rw [prod_singleQubitCell]
  have hdenom_ne :
      ((c.f11 ! * c.fxx ! * c.fyy ! * c.fzz ! *
        c.g010 ! * c.g111 ! * c.g0x1 ! * c.g1x0 ! *
        c.g0y1 ! * c.g1y0 ! * c.g0z0 ! * c.g1z1 ! : ℕ) : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr ?_
    positivity
  have hcard_mul :
      ((validPairs.attach.filter fun x => toTable x.1 x.2 = c).card : ℂ) =
        ((l1.1 ! * m ! : ℕ) : ℂ) /
          ((c.f11 ! * c.fxx ! * c.fyy ! * c.fzz ! *
            c.g010 ! * c.g111 ! * c.g0x1 ! * c.g1x0 ! *
            c.g0y1 ! * c.g1y0 ! * c.g0z0 ! * c.g1z1 ! : ℕ) : ℂ) := by
    rw [eq_div_iff hdenom_ne, ← Nat.cast_mul]
    congr 1
    rw [hfib_card]
    calc
      (Finset.univ.filter fun u : Fin l1.1 → PauliLabel => ∀ a, pairCount u a = mF a).card *
          (Finset.univ.filter fun g : Fin m → SingleQubitCell =>
            ∀ cell, cellCount g cell = mG cell).card *
          (c.f11 ! * c.fxx ! * c.fyy ! * c.fzz ! *
            c.g010 ! * c.g111 ! * c.g0x1 ! * c.g1x0 ! *
            c.g0y1 ! * c.g1y0 ! * c.g0z0 ! * c.g1z1 !)
          = ((Finset.univ.filter fun u : Fin l1.1 → PauliLabel => ∀ a, pairCount u a = mF a).card *
              (∏ a : PauliLabel, (mF a)!)) *
            ((Finset.univ.filter fun g : Fin m → SingleQubitCell =>
              ∀ cell, cellCount g cell = mG cell).card *
              (∏ cell : SingleQubitCell, (mG cell)!)) := by
            rw [hprodF, hprodG]; ring
      _ = l1.1 ! * m ! := by rw [hcardF, hcardG]
  rw [hcard_mul]

end AppendixCMatrixElements

section Remark1LowerBound

/-- Balanced Pauli-count witness `t = (8m, 8m, 8m, 8m)` on `n = 32 * m` qubits. -/
def witnessPauliCount (m : ℕ) : PauliCount (32 * m) :=
  ⟨fun _ => 8 * m, by
    rw [sum_pauliLabel]
    omega⟩

/-- Explicit 5-parameter family of valid `SchurElemTable` entries for `n = 32 * m`,
`t = (8m, 8m, 8m, 8m)`, `λ₁ = 8m`, `q = q' = 8m`, indexed by
`(a, b, c, d, e) ∈ (Fin (m + 1))^5`. -/
def witnessSchurElemTable (m : ℕ)
    (p : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :
    SchurElemTable (witnessPauliCount m) ⟨8 * m, by omega⟩
      ⟨8 * m, by dsimp only; omega⟩ ⟨8 * m, by dsimp only; omega⟩ :=
  let a := p.1.1
  let b := p.2.1.1
  let c := p.2.2.1.1
  let d := p.2.2.2.1.1
  let e := p.2.2.2.2.1
  have ha : a ≤ m := Nat.lt_succ_iff.mp p.1.2
  have hb : b ≤ m := Nat.lt_succ_iff.mp p.2.1.2
  have hc : c ≤ m := Nat.lt_succ_iff.mp p.2.2.1.2
  have hd : d ≤ m := Nat.lt_succ_iff.mp p.2.2.2.1.2
  have he : e ≤ m := Nat.lt_succ_iff.mp p.2.2.2.2.2
  { f11 := 2 * m - a - b
    fxx := 3 * m - c
    fyy := 3 * m - e
    fzz := c + e + a + b
    g010 := 2 * m + 2 * a
    g111 := 2 * m + 2 * b
    g0x1 := m + c + d
    g1x0 := m + c - d
    g0y1 := m + e - d
    g1y0 := m + e + d
    g0z0 := 4 * m - c - e - 2 * a
    g1z1 := 4 * m - c - e - 2 * b
    eq1 := by dsimp only; omega
    eq2 := by dsimp only; omega
    eq3 := by dsimp only; omega
    eq4 := by dsimp only; omega
    eq5 := by dsimp [witnessPauliCount]; omega
    eq6 := by dsimp [witnessPauliCount]; omega
    eq7 := by dsimp [witnessPauliCount]; omega
    eq8 := by dsimp [witnessPauliCount]; omega }

/-- Injectivity of `witnessSchurElemTable m`. -/
theorem witnessSchurElemTable_injective (m : ℕ) :
    Function.Injective (witnessSchurElemTable m) := by
  rintro ⟨a₁, b₁, c₁, d₁, e₁⟩ ⟨a₂, b₂, c₂, d₂, e₂⟩ h
  have hg010 := congrArg SchurElemTable.g010 h
  have hg111 := congrArg SchurElemTable.g111 h
  have hfxx := congrArg SchurElemTable.fxx h
  have hfyy := congrArg SchurElemTable.fyy h
  have hg0x1 := congrArg SchurElemTable.g0x1 h
  simp [witnessSchurElemTable] at hg010 hg111 hfxx hfyy hg0x1
  have ha₁ : a₁.1 ≤ m := Nat.lt_succ_iff.mp a₁.2
  have ha₂ : a₂.1 ≤ m := Nat.lt_succ_iff.mp a₂.2
  have hb₁ : b₁.1 ≤ m := Nat.lt_succ_iff.mp b₁.2
  have hb₂ : b₂.1 ≤ m := Nat.lt_succ_iff.mp b₂.2
  have hc₁ : c₁.1 ≤ m := Nat.lt_succ_iff.mp c₁.2
  have hc₂ : c₂.1 ≤ m := Nat.lt_succ_iff.mp c₂.2
  have he₁ : e₁.1 ≤ m := Nat.lt_succ_iff.mp e₁.2
  have he₂ : e₂.1 ≤ m := Nat.lt_succ_iff.mp e₂.2
  have ha : a₁ = a₂ := Fin.ext (by omega)
  have hb : b₁ = b₂ := Fin.ext (by omega)
  have hc : c₁ = c₂ := Fin.ext (by omega)
  have hd : d₁ = d₂ := Fin.ext (by omega)
  have he : e₁ = e₂ := Fin.ext (by omega)
  subst ha hb hc hd he
  rfl

/-- **Explicit lower bound refuting the `O(n^4)` summation-size claim of Remark 1 / Appendix C
L573**: For `n = 32 * m`, `t = (8m, 8m, 8m, 8m)`, `λ₁ = q = q' = 8m`, the constrained sum in
Eq. (455) contains at least `(m + 1) ^ 5` distinct valid 12-tuples. -/
theorem card_schurElemTable_witness_ge (m : ℕ) :
    (m + 1) ^ 5 ≤ Fintype.card (SchurElemTable (witnessPauliCount m)
      ⟨8 * m, by omega⟩ ⟨8 * m, by dsimp only; omega⟩ ⟨8 * m, by dsimp only; omega⟩) := by
  have hle := Fintype.card_le_of_injective (witnessSchurElemTable m)
    (witnessSchurElemTable_injective m)
  simpa [Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc] using hle

/-- **Formal refutation of the `O(n^4)` per-component evaluation bound (Remark 1, `main.tex:255`,
and Appendix C, `main.tex:573`)**: For every constant `C : ℝ`, there exists `m : ℕ` (`n = 32 * m`)
whose constrained summation domain in Eq. (455) strictly exceeds `C * n ^ 4`. -/
theorem not_isBigO_schurElemTable_pow_four :
    ¬ (fun m : ℕ =>
        (Fintype.card (SchurElemTable (witnessPauliCount m)
          ⟨8 * m, by omega⟩ ⟨8 * m, by dsimp only; omega⟩
          ⟨8 * m, by dsimp only; omega⟩) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => ((32 * m : ℝ) ^ 4)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨M, hM⟩
  let m : ℕ := max M (max 1 (Nat.ceil (|C| * (32 : ℝ) ^ 4) + 1))
  have hmM : M ≤ m := le_max_left _ _
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmC : |C| * (32 : ℝ) ^ 4 + 1 ≤ (m : ℝ) := by
    have h1 : Nat.ceil (|C| * (32 : ℝ) ^ 4) + 1 ≤ m :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : |C| * (32 : ℝ) ^ 4 ≤ Nat.ceil (|C| * (32 : ℝ) ^ 4) := Nat.le_ceil _
    have h3 : (Nat.ceil (|C| * (32 : ℝ) ^ 4) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hbound := hM m hmM
  have hge_nat := card_schurElemTable_witness_ge m
  have hge : ((m : ℝ) + 1) ^ 5 ≤
      (Fintype.card (SchurElemTable (witnessPauliCount m)
        ⟨8 * m, by omega⟩ ⟨8 * m, by dsimp only; omega⟩
        ⟨8 * m, by dsimp only; omega⟩) : ℝ) := by
    exact_mod_cast hge_nat
  have hcard_nn : 0 ≤ (Fintype.card (SchurElemTable (witnessPauliCount m)
      ⟨8 * m, by omega⟩ ⟨8 * m, by dsimp only; omega⟩
      ⟨8 * m, by dsimp only; omega⟩) : ℝ) := Nat.cast_nonneg _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hpow_nn : (0 : ℝ) ≤ (32 * (m : ℝ)) ^ 4 := by positivity
  rw [Real.norm_of_nonneg hcard_nn, Real.norm_of_nonneg hpow_nn] at hbound
  have hle_abs : C * (32 * (m : ℝ)) ^ 4 ≤ |C| * (32 : ℝ) ^ 4 * (m : ℝ) ^ 4 := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)
  have hlt1 : |C| * (32 : ℝ) ^ 4 * (m : ℝ) ^ 4 < (m : ℝ) ^ 5 := by
    have hlt0 : |C| * (32 : ℝ) ^ 4 < (m : ℝ) := by linarith
    have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
    calc
      |C| * (32 : ℝ) ^ 4 * (m : ℝ) ^ 4 < (m : ℝ) * (m : ℝ) ^ 4 :=
        mul_lt_mul_of_pos_right hlt0 hm4_pos
      _ = (m : ℝ) ^ 5 := by ring
  have hlt2 : (m : ℝ) ^ 5 < ((m : ℝ) + 1) ^ 5 :=
    pow_lt_pow_left₀ (by linarith) (le_of_lt hm_pos) (by norm_num)
  linarith

end Remark1LowerBound

end Papers.arxiv_2211_16998
