module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimpy Chauhan, Indivar Gupta, Rashmi Verma,
   "Characteristic properties of $\sigma$-A-nuclei of a quasigroup", arXiv:2205.00234,
   https://arxiv.org/abs/2205.00234. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.TQuasigroup.Basic
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Permutations, Quasigroup Translations, and Garrison Nuclei

Foundational permutation conventions ($S_3$ and $\mathrm{Sym}(Q)$ under left-to-right
composition), nucleus coordinate positions, quasigroup multiplication/relation helpers,
left/right/middle translations, and Garrison nuclei from Section 2 of *Characteristic properties
of $\sigma$-A-nuclei of a quasigroup* (`arXiv:2205.00234`).

## Main declarations
- `Perm3`, `RPerm`, `permId`, `perm12`, `perm13`, `perm23`, `perm123`, `perm132`: elements of $S_3$
  and $\mathrm{Sym}(Q)$ under left-to-right composition `(f * g).unop x = g.unop (f.unop x)`.
- `NucleusKind`, `NucleusKind.fixedIdx`, `NucleusKind.ofFixedIdx`, `NucleusKind.equivFin3`:
  the three nucleus positions (left, right, middle) and their trivial coordinate indices.
- `qmul`, `mulRel`, `quasigroup_ext_mul`, `quasigroup_ext_mulRel`: unbundled quasigroup accessors.
- `leftTrans`, `rightTrans`, `midTrans`, `quasigroup_iff_bijective_trans`: quasigroup translations.
- `IsLeftNuclearGroupoid`, `IsRightNuclearGroupoid`, `IsMidNuclearGroupoid`, `IsLeftNuclear`,
  `IsRightNuclear`, `IsMidNuclear`, `leftNucleus`, `rightNucleus`, `midNucleus`, `nucleus`,
  `exists_left_id_of_leftNucleus_nonempty`, `exists_right_id_of_rightNucleus_nonempty`,
  `exists_id_of_midNucleus_nonempty`, `exists_group_of_leftNucleus_nonempty`,
  `exists_group_of_rightNucleus_nonempty`, `exists_group_of_midNucleus_nonempty`:
  Garrison nuclei and Pflugfelder's identity and subgroup theorems.

## Source correspondence
`main.tex` (`arXiv:2205.00234`, Section 2):
-  (Definition 1, lines 81–115): `Quasigroup` (`PaperLib.Algebra.Loop.Basic`),
  `leftTrans`, `rightTrans`, `midTrans`, `quasigroup_iff_bijective_trans`.
- Definitions 4–5 (lines 210–224): `IsLeftNuclearGroupoid`, `IsRightNuclearGroupoid`,
  `IsMidNuclearGroupoid`, `IsLeftNuclear`, `IsRightNuclear`, `IsMidNuclear`, `leftNucleus`,
  `rightNucleus`, `midNucleus`, `nucleus`, `exists_left_id_of_leftNucleus_nonempty`,
  `exists_right_id_of_rightNucleus_nonempty`, `exists_id_of_midNucleus_nonempty`,
  `exists_group_of_leftNucleus_nonempty`, `exists_group_of_rightNucleus_nonempty`,
  `exists_group_of_midNucleus_nonempty`.

## Formalization Notes
None in the definitions covered by this module.
-/

public section

namespace Papers.arxiv_2205_00234

/-! ### The Symmetric Group $S_3$ Under Left-to-Right Composition -/

/-- Type alias for permutations of `Fin 3` under left-to-right composition
`(σ * τ).unop i = τ.unop (σ.unop i)`. Indices `0, 1, 2 : Fin 3` represent `1, 2, 3`. -/
abbrev Perm3 : Type := (Equiv.Perm (Fin 3))ᵐᵒᵖ

/-- Type alias for permutations of `Q` under left-to-right composition
`(f * g).unop x = g.unop (f.unop x)`. -/
abbrev RPerm (Q : Type*) : Type _ := (Equiv.Perm Q)ᵐᵒᵖ

/-- The identity permutation $\varepsilon \in S_3$. -/
def permId : Perm3 := 1

/-- The transposition $(1\,2) \in S_3$. -/
def perm12 : Perm3 := MulOpposite.op (Equiv.swap 0 1)

/-- The transposition $(1\,3) \in S_3$. -/
def perm13 : Perm3 := MulOpposite.op (Equiv.swap 0 2)

/-- The transposition $(2\,3) \in S_3$. -/
def perm23 : Perm3 := MulOpposite.op (Equiv.swap 1 2)

/-- The 3-cycle $(1\,2\,3) \in S_3$ sending $0 \mapsto 1 \mapsto 2 \mapsto 0$. -/
def perm123 : Perm3 := perm12 * perm13

/-- The 3-cycle $(1\,3\,2) \in S_3$ sending $0 \mapsto 2 \mapsto 1 \mapsto 0$. -/
def perm132 : Perm3 := perm12 * perm23

@[simp] theorem permId_eq_one : permId = 1 := (rfl)

theorem permId_unop (i : Fin 3) : permId.unop i = i := (rfl)

@[simp] theorem perm12_unop_0 : perm12.unop 0 = 1 := (rfl)
@[simp] theorem perm12_unop_1 : perm12.unop 1 = 0 := (rfl)
@[simp] theorem perm12_unop_2 : perm12.unop 2 = 2 := (rfl)

@[simp] theorem perm13_unop_0 : perm13.unop 0 = 2 := (rfl)
@[simp] theorem perm13_unop_1 : perm13.unop 1 = 1 := (rfl)
@[simp] theorem perm13_unop_2 : perm13.unop 2 = 0 := (rfl)

@[simp] theorem perm23_unop_0 : perm23.unop 0 = 0 := (rfl)
@[simp] theorem perm23_unop_1 : perm23.unop 1 = 2 := (rfl)
@[simp] theorem perm23_unop_2 : perm23.unop 2 = 1 := (rfl)

@[simp] theorem perm123_unop_0 : perm123.unop 0 = 1 := (rfl)
@[simp] theorem perm123_unop_1 : perm123.unop 1 = 2 := (rfl)
@[simp] theorem perm123_unop_2 : perm123.unop 2 = 0 := (rfl)

@[simp] theorem perm132_unop_0 : perm132.unop 0 = 2 := (rfl)
@[simp] theorem perm132_unop_1 : perm132.unop 1 = 0 := (rfl)
@[simp] theorem perm132_unop_2 : perm132.unop 2 = 1 := (rfl)

/-- Helper extensionality for `Perm3` by checking all three values of `Fin 3`. -/
theorem perm3_ext {σ τ : Perm3} (h0 : σ.unop 0 = τ.unop 0)
    (h1 : σ.unop 1 = τ.unop 1) (h2 : σ.unop 2 = τ.unop 2) : σ = τ := by
  apply MulOpposite.unop_injective
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Exhaustive classification of all six elements of $S_3$. -/
theorem perm3_eq_cases (σ : Perm3) :
    σ = 1 ∨ σ = perm12 ∨ σ = perm13 ∨ σ = perm23 ∨ σ = perm123 ∨ σ = perm132 := by
  have h01 : σ.unop 0 ≠ σ.unop 1 := σ.unop.injective.ne (by decide)
  have h02 : σ.unop 0 ≠ σ.unop 2 := σ.unop.injective.ne (by decide)
  have h12 : σ.unop 1 ≠ σ.unop 2 := σ.unop.injective.ne (by decide)
  generalize ha : σ.unop 0 = a at h01 h02
  generalize hb : σ.unop 1 = b at h01 h12
  generalize hc : σ.unop 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  · left; exact perm3_ext ha hb hc
  · right; right; right; left; exact perm3_ext ha hb hc
  · right; left; exact perm3_ext ha hb hc
  · right; right; right; right; left; exact perm3_ext ha hb hc
  · right; right; right; right; right; exact perm3_ext ha hb hc
  · right; right; left; exact perm3_ext ha hb hc

@[simp] theorem perm12_inv : perm12⁻¹ = perm12 := by
  apply perm3_ext <;> decide

@[simp] theorem perm13_inv : perm13⁻¹ = perm13 := by
  apply perm3_ext <;> decide

@[simp] theorem perm23_inv : perm23⁻¹ = perm23 := by
  apply perm3_ext <;> decide

@[simp] theorem perm123_inv : perm123⁻¹ = perm132 := by
  apply perm3_ext <;> decide

@[simp] theorem perm132_inv : perm132⁻¹ = perm123 := by
  apply perm3_ext <;> decide

@[simp] theorem perm12_mul_self : perm12 * perm12 = 1 := by
  apply perm3_ext <;> decide

@[simp] theorem perm13_mul_self : perm13 * perm13 = 1 := by
  apply perm3_ext <;> decide

@[simp] theorem perm23_mul_self : perm23 * perm23 = 1 := by
  apply perm3_ext <;> decide

@[simp] theorem perm12_mul_perm13 : perm12 * perm13 = perm123 := (rfl)
@[simp] theorem perm12_mul_perm23 : perm12 * perm23 = perm132 := (rfl)
@[simp] theorem perm13_mul_perm12 : perm13 * perm12 = perm132 := by apply perm3_ext <;> decide
@[simp] theorem perm13_mul_perm23 : perm13 * perm23 = perm123 := by apply perm3_ext <;> decide
@[simp] theorem perm23_mul_perm12 : perm23 * perm12 = perm123 := by apply perm3_ext <;> decide
@[simp] theorem perm23_mul_perm13 : perm23 * perm13 = perm132 := by apply perm3_ext <;> decide
@[simp] theorem perm123_mul_perm123 : perm123 * perm123 = perm132 := by apply perm3_ext <;> decide
@[simp] theorem perm132_mul_perm132 : perm132 * perm132 = perm123 := by apply perm3_ext <;> decide
@[simp] theorem perm123_mul_perm132 : perm123 * perm132 = 1 := by apply perm3_ext <;> decide
@[simp] theorem perm132_mul_perm123 : perm132 * perm123 = 1 := by apply perm3_ext <;> decide

theorem perm12_ne_one : perm12 ≠ 1 := by decide
theorem perm13_ne_one : perm13 ≠ 1 := by decide
theorem perm23_ne_one : perm23 ≠ 1 := by decide
theorem perm123_ne_one : perm123 ≠ 1 := by decide
theorem perm132_ne_one : perm132 ≠ 1 := by decide
theorem perm13_ne_perm12 : perm13 ≠ perm12 := by decide
theorem perm23_ne_perm12 : perm23 ≠ perm12 := by decide
theorem perm123_ne_perm12 : perm123 ≠ perm12 := by decide
theorem perm132_ne_perm12 : perm132 ≠ perm12 := by decide
theorem perm23_ne_perm13 : perm23 ≠ perm13 := by decide
theorem perm123_ne_perm13 : perm123 ≠ perm13 := by decide
theorem perm132_ne_perm13 : perm132 ≠ perm13 := by decide
theorem perm123_ne_perm23 : perm123 ≠ perm23 := by decide
theorem perm132_ne_perm23 : perm132 ≠ perm23 := by decide
theorem perm132_ne_perm123 : perm132 ≠ perm123 := by decide

/-- A permutation in $S_3$ fixes `1` (`2` in 1-based indexing) iff it is $\varepsilon$ or $(1\,3)$.
-/
theorem perm3_fix_1_iff (σ : Perm3) :
    σ.unop 1 = 1 ↔ σ = 1 ∨ σ = perm13 := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A permutation in $S_3$ fixes `0` (`1` in 1-based indexing) iff it is $\varepsilon$ or $(2\,3)$.
-/
theorem perm3_fix_0_iff (σ : Perm3) :
    σ.unop 0 = 0 ↔ σ = 1 ∨ σ = perm23 := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A permutation in $S_3$ fixes `2` (`3` in 1-based indexing) iff it is $\varepsilon$ or $(1\,2)$.
-/
theorem perm3_fix_2_iff (σ : Perm3) :
    σ.unop 2 = 2 ↔ σ = 1 ∨ σ = perm12 := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

@[scoped simp] theorem perm3_mul_unop_apply (σ τ : Perm3) (i : Fin 3) :
    (σ * τ).unop i = τ.unop (σ.unop i) := (rfl)

theorem perm3_unop_inv_apply (σ : Perm3) (i : Fin 3) :
    σ.unop (σ⁻¹.unop i) = i :=
  Equiv.apply_symm_apply σ.unop i

theorem perm3_inv_unop_apply (σ : Perm3) (i : Fin 3) :
    σ⁻¹.unop (σ.unop i) = i :=
  Equiv.symm_apply_apply σ.unop i

/-- Equivalently, `σ⁻¹` fixes `i` iff `σ` fixes `i`. -/
theorem perm3_inv_fix_iff (σ : Perm3) (i : Fin 3) :
    σ⁻¹.unop i = i ↔ σ.unop i = i := by
  constructor
  · intro h
    have := congrArg σ.unop h
    simpa only [perm3_unop_inv_apply] using this.symm
  · intro h
    have := congrArg σ⁻¹.unop h
    simpa only [perm3_inv_unop_apply] using this.symm

@[scoped simp] theorem rperm_mul_unop_apply {Q : Type*} (f g : RPerm Q) (x : Q) :
    (f * g).unop x = g.unop (f.unop x) := (rfl)

@[scoped simp] theorem rperm_inv_unop_apply {Q : Type*} (f : RPerm Q) (x : Q) :
    f⁻¹.unop x = f.unop.symm x := (rfl)

@[scoped simp] theorem rperm_one_unop_apply {Q : Type*} (x : Q) :
    (1 : RPerm Q).unop x = x := (rfl)

theorem rperm_one_unop_symm_apply {Q : Type*} (x : Q) :
    (1 : RPerm Q).unop.symm x = x := (rfl)

theorem rperm_unop_symm_apply_mul {Q : Type*} (f g : RPerm Q) (x : Q) :
    (f * g).unop.symm x = f.unop.symm (g.unop.symm x) := by
  rw [← rperm_inv_unop_apply, mul_inv_rev, rperm_mul_unop_apply,
    rperm_inv_unop_apply, rperm_inv_unop_apply]

/-! ### Nucleus Positions -/

/-- The three nucleus positions of a quasigroup: left (`left`), right (`right`), and middle (`mid`).
In a $\sigma$-A-nucleus, the trivial (identity) coordinate is `1` for `left`, `0` for `right`,
and `2` for `mid` (corresponding to 1-based positions 2, 1, 3 respectively). -/
inductive NucleusKind : Type
  | left
  | right
  | mid
  deriving DecidableEq, Repr

namespace NucleusKind

/-- The coordinate index in `Fin 3` forced to be the identity permutation for a given nucleus kind.
`right ↦ 0` (1st), `left ↦ 1` (2nd), `mid ↦ 2` (3rd). -/
def fixedIdx : NucleusKind → Fin 3
  | .right => 0
  | .left => 1
  | .mid => 2

/-- The nucleus kind corresponding to a trivial coordinate index in `Fin 3`.
`0 ↦ right`, `1 ↦ left`, `2 ↦ mid`. -/
def ofFixedIdx : Fin 3 → NucleusKind
  | ⟨0, _⟩ => .right
  | ⟨1, _⟩ => .left
  | ⟨2, _⟩ => .mid

@[simp] theorem fixedIdx_right : fixedIdx .right = 0 := (rfl)
@[simp] theorem fixedIdx_left : fixedIdx .left = 1 := (rfl)
@[simp] theorem fixedIdx_mid : fixedIdx .mid = 2 := (rfl)

@[simp] theorem ofFixedIdx_0 : ofFixedIdx 0 = .right := (rfl)
@[simp] theorem ofFixedIdx_1 : ofFixedIdx 1 = .left := (rfl)
@[simp] theorem ofFixedIdx_2 : ofFixedIdx 2 = .mid := (rfl)

@[simp] theorem fixedIdx_ofFixedIdx (i : Fin 3) : (ofFixedIdx i).fixedIdx = i := by
  fin_cases i <;> rfl

@[simp] theorem ofFixedIdx_fixedIdx (u : NucleusKind) : ofFixedIdx u.fixedIdx = u := by
  cases u <;> rfl

/-- The bijection `NucleusKind ≃ Fin 3` matching each nucleus kind with its trivial index. -/
def equivFin3 : NucleusKind ≃ Fin 3 where
  toFun := fixedIdx
  invFun := ofFixedIdx
  left_inv := ofFixedIdx_fixedIdx
  right_inv := fixedIdx_ofFixedIdx

@[simp] theorem equivFin3_apply (u : NucleusKind) : equivFin3 u = u.fixedIdx := (rfl)
@[simp] theorem equivFin3_symm_apply (i : Fin 3) : equivFin3.symm i = ofFixedIdx i := (rfl)

end NucleusKind

/-! ### Quasigroup Helpers, Translations, and Garrison Nuclei -/

section QuasigroupBasic

variable {Q : Type*}

/-- Explicit multiplication accessor for a `Quasigroup Q` structure (avoids typeclass clashes
when multiple quasigroup operations inhabit the same carrier `Q`). -/
def qmul (q : Quasigroup Q) (x y : Q) : Q :=
  @Mul.mul Q q.toMul x y

theorem qmul_def (q : Quasigroup Q) (x y : Q) :
    qmul q x y = @Mul.mul Q q.toMul x y := (rfl)

@[simp] theorem qmul_eq_mul [q : Quasigroup Q] (x y : Q) : qmul q x y = x * y := (rfl)

theorem qmul_mul_ldiv_cancel (q : Quasigroup Q) (x y : Q) :
    qmul q x (q.ldiv x y) = y :=
  q.mul_ldiv_cancel x y

theorem qmul_ldiv_mul_cancel (q : Quasigroup Q) (x y : Q) :
    q.ldiv x (qmul q x y) = y :=
  q.ldiv_mul_cancel x y

theorem qmul_rdiv_mul_cancel (q : Quasigroup Q) (x y : Q) :
    qmul q (q.rdiv x y) y = x :=
  q.rdiv_mul_cancel x y

theorem qmul_mul_rdiv_cancel (q : Quasigroup Q) (x y : Q) :
    q.rdiv (qmul q x y) y = x :=
  q.mul_rdiv_cancel x y

theorem qmul_left_cancel (q : Quasigroup Q) {x y z : Q} (h : qmul q x y = qmul q x z) :
    y = z :=
  @Quasigroup.mul_left_cancel Q q x y z h

theorem qmul_right_cancel (q : Quasigroup Q) {x y z : Q} (h : qmul q y x = qmul q z x) :
    y = z :=
  @Quasigroup.mul_right_cancel Q q x y z h

theorem qmul_ldiv_eq_iff (q : Quasigroup Q) {x y z : Q} : q.ldiv x y = z ↔ qmul q x z = y :=
  @Quasigroup.ldiv_eq_iff Q q x y z

theorem qmul_rdiv_eq_iff (q : Quasigroup Q) {x y z : Q} : q.rdiv x y = z ↔ qmul q z y = x :=
  @Quasigroup.rdiv_eq_iff Q q x y z

/-- Two `Quasigroup Q` structures with the same multiplication are equal, since left and right
divisions are uniquely determined by multiplication. -/
theorem quasigroup_ext_mul {q₁ q₂ : Quasigroup Q}
    (h : ∀ x y : Q, qmul q₁ x y = qmul q₂ x y) : q₁ = q₂ := by
  have hm : q₁.toMul = q₂.toMul := by
    exact congrArg Mul.mk (funext fun x ↦ funext fun y ↦ h x y)
  have hl : q₁.ldiv = q₂.ldiv := by
    funext x y
    apply qmul_left_cancel q₁ (x := x)
    rw [qmul_mul_ldiv_cancel, h, qmul_mul_ldiv_cancel]
  have hr : q₁.rdiv = q₂.rdiv := by
    funext x y
    apply qmul_right_cancel q₁ (x := y)
    rw [qmul_rdiv_mul_cancel, h, qmul_rdiv_mul_cancel]
  cases q₁
  cases q₂
  simp only at hm hl hr
  subst hm hl hr
  rfl

/-- The ternary multiplication relation of a quasigroup: `mulRel q x` holds iff
`x 0 * x 1 = x 2`. -/
def mulRel (q : Quasigroup Q) (x : Fin 3 → Q) : Prop :=
  qmul q (x 0) (x 1) = x 2

theorem mulRel_def (q : Quasigroup Q) (x : Fin 3 → Q) :
    mulRel q x = (qmul q (x 0) (x 1) = x 2) := (rfl)

@[simp] theorem mulRel_iff (q : Quasigroup Q) (x : Fin 3 → Q) :
    mulRel q x ↔ qmul q (x 0) (x 1) = x 2 := Iff.rfl

/-- Two quasigroups on `Q` are equal iff they have the same ternary multiplication relation. -/
theorem quasigroup_ext_mulRel {q₁ q₂ : Quasigroup Q}
    (h : ∀ x : Fin 3 → Q, mulRel q₁ x ↔ mulRel q₂ x) : q₁ = q₂ := by
  apply quasigroup_ext_mul
  intro a b
  have h1 : mulRel q₁ ![a, b, qmul q₁ a b] := by
    simp only [mulRel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 := (h ![a, b, qmul q₁ a b]).mp h1
  simpa only [mulRel_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h2.symm

/-- Left translation $L_c : x \mapsto c * x$ as a right-acting permutation in `RPerm Q`. -/
def leftTrans (q : Quasigroup Q) (c : Q) : RPerm Q :=
  MulOpposite.op (@Quasigroup.leftMulPerm Q q c)

/-- Right translation $R_c : x \mapsto x * c$ as a right-acting permutation in `RPerm Q`. -/
def rightTrans (q : Quasigroup Q) (c : Q) : RPerm Q :=
  MulOpposite.op (@Quasigroup.rightMulPerm Q q c)

/-- Middle translation $P_c : Q \to Q$, defined by $x * P_c(x) = c$, as a permutation in
`RPerm Q`. Its inverse is $y \mapsto \mathrm{rdiv}\; c\; y$. -/
def midTrans (q : Quasigroup Q) (c : Q) : RPerm Q :=
  MulOpposite.op
    { toFun := fun x ↦ q.ldiv x c
      invFun := fun y ↦ q.rdiv c y
      left_inv := fun x ↦ (qmul_rdiv_eq_iff q).mpr (qmul_mul_ldiv_cancel q x c)
      right_inv := fun y ↦ (qmul_ldiv_eq_iff q).mpr (qmul_rdiv_mul_cancel q c y) }

@[simp] theorem leftTrans_apply (q : Quasigroup Q) (c x : Q) :
    (leftTrans q c).unop x = qmul q c x := (rfl)

@[simp] theorem rightTrans_apply (q : Quasigroup Q) (c x : Q) :
    (rightTrans q c).unop x = qmul q x c := (rfl)

@[simp] theorem midTrans_apply (q : Quasigroup Q) (c x : Q) :
    (midTrans q c).unop x = q.ldiv x c := (rfl)

theorem mul_midTrans (q : Quasigroup Q) (c x : Q) :
    qmul q x ((midTrans q c).unop x) = c :=
  qmul_mul_ldiv_cancel q x c

/-- Equivalence of Definition 1 (, lines 81–115): a magma `(Q, *)` satisfies the
unique solvability conditions `IsLeftQuasigroup Q ∧ IsRightQuasigroup Q` iff every left
translation `fun x ↦ c * x` and every right translation `fun x ↦ x * c` is bijective. -/
theorem quasigroup_iff_bijective_trans [Mul Q] :
    (Quasigroup.IsLeftQuasigroup Q ∧ Quasigroup.IsRightQuasigroup Q) ↔
      (∀ c : Q, Function.Bijective (fun x : Q ↦ c * x)) ∧
        (∀ c : Q, Function.Bijective (fun x : Q ↦ x * c)) := by
  rw [Quasigroup.isLeftQuasigroup_iff, Quasigroup.isRightQuasigroup_iff]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun c ↦ ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩, fun c ↦ ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩⟩
    · obtain ⟨z, _, hz⟩ := hL c (c * x)
      exact (hz x rfl).trans (hz y hxy.symm).symm
    · obtain ⟨y, hy, _⟩ := hL c b
      exact ⟨y, hy⟩
    · obtain ⟨z, _, hz⟩ := hR c (x * c)
      exact (hz x rfl).trans (hz y hxy.symm).symm
    · obtain ⟨x, hx, _⟩ := hR c b
      exact ⟨x, hx⟩
  · rintro ⟨hL, hR⟩
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (hL a).2 b
      exact ⟨y, hy, fun z hz ↦ (hL a).1 (hz.trans hy.symm)⟩
    · obtain ⟨x, hx⟩ := (hR a).2 b
      exact ⟨x, hx, fun z hz ↦ (hR a).1 (hz.trans hx.symm)⟩

/-- Left nuclear element in an arbitrary groupoid `(Q, *)` via left translation maps
`L_{c * x} = L_c ∘ L_x` (i.e. `L_x L_c` in left-to-right composition, Definition 4, line 211). -/
def IsLeftNuclearGroupoid [Mul Q] (c : Q) : Prop :=
  ∀ x : Q, (fun y ↦ (c * x) * y) = (fun y ↦ c * y) ∘ (fun y ↦ x * y)

/-- Right nuclear element in an arbitrary groupoid `(Q, *)` via right translation maps
`R_{x * c} = R_c ∘ R_x` (i.e. `R_x R_c` in left-to-right composition, Definition 4, line 211). -/
def IsRightNuclearGroupoid [Mul Q] (c : Q) : Prop :=
  ∀ x : Q, (fun y ↦ y * (x * c)) = (fun y ↦ y * c) ∘ (fun y ↦ y * x)

/-- Middle nuclear element in an arbitrary groupoid `(Q, *)` via left translation maps
`L_{x * c} = L_x ∘ L_c` (i.e. `L_c L_x` in left-to-right composition, Definition 4, line 211). -/
def IsMidNuclearGroupoid [Mul Q] (c : Q) : Prop :=
  ∀ x : Q, (fun y ↦ (x * c) * y) = (fun y ↦ x * y) ∘ (fun y ↦ c * y)

/-- Left nuclear element in a quasigroup `(Q, *)` via translations: $L_{c * x} = L_x L_c$
under left-to-right composition (Definition 4, line 211). -/
def IsLeftNuclear (q : Quasigroup Q) (c : Q) : Prop :=
  ∀ x : Q, leftTrans q (qmul q c x) = leftTrans q x * leftTrans q c

/-- Right nuclear element in a quasigroup `(Q, *)` via translations: $R_{x * c} = R_x R_c$
under left-to-right composition (Definition 4, line 211). -/
def IsRightNuclear (q : Quasigroup Q) (c : Q) : Prop :=
  ∀ x : Q, rightTrans q (qmul q x c) = rightTrans q x * rightTrans q c

/-- Middle nuclear element in a quasigroup `(Q, *)` via translations: $L_{x * c} = L_c L_x$
under left-to-right composition (Definition 4, line 211). -/
def IsMidNuclear (q : Quasigroup Q) (c : Q) : Prop :=
  ∀ x : Q, leftTrans q (qmul q x c) = leftTrans q c * leftTrans q x

/-- Equivalence of translation and associativity characterizations of left nuclear elements. -/
theorem isLeftNuclear_iff (q : Quasigroup Q) (c : Q) :
    IsLeftNuclear q c ↔ ∀ x y : Q, qmul q c (qmul q x y) = qmul q (qmul q c x) y := by
  constructor
  · intro h x y
    have := congrArg (fun f : RPerm Q ↦ f.unop y) (h x)
    exact this.symm
  · intro h x
    apply MulOpposite.unop_injective
    ext y
    exact (h x y).symm

/-- Equivalence of translation and associativity characterizations of right nuclear elements. -/
theorem isRightNuclear_iff (q : Quasigroup Q) (c : Q) :
    IsRightNuclear q c ↔ ∀ x y : Q, qmul q (qmul q x y) c = qmul q x (qmul q y c) := by
  constructor
  · intro h x y
    have := congrArg (fun f : RPerm Q ↦ f.unop x) (h y)
    exact this.symm
  · intro h y
    apply MulOpposite.unop_injective
    ext x
    exact (h x y).symm

/-- Equivalence of translation and associativity characterizations of middle nuclear elements. -/
theorem isMidNuclear_iff (q : Quasigroup Q) (c : Q) :
    IsMidNuclear q c ↔ ∀ x y : Q, qmul q (qmul q x c) y = qmul q x (qmul q c y) := by
  constructor
  · intro h x y
    exact congrArg (fun f : RPerm Q ↦ f.unop y) (h x)
  · intro h x
    apply MulOpposite.unop_injective
    ext y
    exact h x y

theorem isLeftNuclear_iff_groupoid (q : Quasigroup Q) (c : Q) :
    IsLeftNuclear q c ↔ @IsLeftNuclearGroupoid Q q.toMul c := by
  rw [isLeftNuclear_iff]
  constructor
  · intro h x; funext y; exact (h x y).symm
  · intro h x y; exact (congrFun (h x) y).symm

theorem isRightNuclear_iff_groupoid (q : Quasigroup Q) (c : Q) :
    IsRightNuclear q c ↔ @IsRightNuclearGroupoid Q q.toMul c := by
  rw [isRightNuclear_iff]
  constructor
  · intro h y; funext x; exact (h x y).symm
  · intro h x y; exact (congrFun (h y) x).symm

theorem isMidNuclear_iff_groupoid (q : Quasigroup Q) (c : Q) :
    IsMidNuclear q c ↔ @IsMidNuclearGroupoid Q q.toMul c := by
  rw [isMidNuclear_iff]
  constructor
  · intro h x; funext y; exact h x y
  · intro h x y; exact congrFun (h x) y

/-- Left Garrison nucleus $N_l$ of a quasigroup (Definition 5, line 216). -/
def leftNucleus (q : Quasigroup Q) : Set Q := {a | IsLeftNuclear q a}

/-- Right Garrison nucleus $N_r$ of a quasigroup (Definition 5, line 217). -/
def rightNucleus (q : Quasigroup Q) : Set Q := {a | IsRightNuclear q a}

/-- Middle Garrison nucleus $N_m$ of a quasigroup (Definition 5, line 218). -/
def midNucleus (q : Quasigroup Q) : Set Q := {a | IsMidNuclear q a}

/-- The Garrison nucleus $N = N_l \cap N_r \cap N_m$ of a quasigroup (line 221). -/
def nucleus (q : Quasigroup Q) : Set Q := leftNucleus q ∩ rightNucleus q ∩ midNucleus q

@[simp] theorem mem_leftNucleus_iff (q : Quasigroup Q) (a : Q) :
    a ∈ leftNucleus q ↔ ∀ x y : Q, qmul q a (qmul q x y) = qmul q (qmul q a x) y :=
  isLeftNuclear_iff q a

@[simp] theorem mem_rightNucleus_iff (q : Quasigroup Q) (a : Q) :
    a ∈ rightNucleus q ↔ ∀ x y : Q, qmul q (qmul q x y) a = qmul q x (qmul q y a) :=
  isRightNuclear_iff q a

@[simp] theorem mem_midNucleus_iff (q : Quasigroup Q) (a : Q) :
    a ∈ midNucleus q ↔ ∀ x y : Q, qmul q (qmul q x a) y = qmul q x (qmul q a y) :=
  isMidNuclear_iff q a

/-- Coincidence with `Loop.leftNucleus` when the quasigroup is a loop. -/
theorem leftNucleus_eq_loop {L : Type*} [l : Loop L] :
    leftNucleus l.toQuasigroup = Loop.leftNucleus L := by
  ext a
  simp only [mem_leftNucleus_iff, qmul_eq_mul, Loop.mem_leftNucleus_iff, eq_comm]

/-- Coincidence with `Loop.rightNucleus` when the quasigroup is a loop. -/
theorem rightNucleus_eq_loop {L : Type*} [l : Loop L] :
    rightNucleus l.toQuasigroup = Loop.rightNucleus L := by
  ext a
  simp only [mem_rightNucleus_iff, qmul_eq_mul, Loop.mem_rightNucleus_iff]

/-- Coincidence with `Loop.midNucleus` when the quasigroup is a loop. -/
theorem midNucleus_eq_loop {L : Type*} [l : Loop L] :
    midNucleus l.toQuasigroup = Loop.midNucleus L := by
  ext a
  simp only [mem_midNucleus_iff, qmul_eq_mul, Loop.mem_midNucleus_iff]

/-- Garrison–Pflugfelder (line 223): if $N_l$ is nonempty then `(Q, *)` has a left identity. -/
theorem exists_left_id_of_leftNucleus_nonempty (q : Quasigroup Q) (h : (leftNucleus q).Nonempty) :
    ∃ e : Q, ∀ y : Q, qmul q e y = y := by
  obtain ⟨a, ha⟩ := h
  rw [mem_leftNucleus_iff] at ha
  refine ⟨q.ldiv a a, fun y ↦ ?_⟩
  have h1 : qmul q a (qmul q (q.ldiv a a) y) = qmul q a y := by
    rw [ha (q.ldiv a a) y, qmul_mul_ldiv_cancel]
  exact qmul_left_cancel q h1

/-- Garrison–Pflugfelder (line 223): if $N_r$ is nonempty then `(Q, *)` has a right identity. -/
theorem exists_right_id_of_rightNucleus_nonempty (q : Quasigroup Q)
    (h : (rightNucleus q).Nonempty) :
    ∃ e : Q, ∀ x : Q, qmul q x e = x := by
  obtain ⟨a, ha⟩ := h
  rw [mem_rightNucleus_iff] at ha
  refine ⟨q.rdiv a a, fun x ↦ ?_⟩
  have h1 : qmul q (qmul q x (q.rdiv a a)) a = qmul q x a := by
    rw [ha x (q.rdiv a a), qmul_rdiv_mul_cancel]
  exact qmul_right_cancel q h1

/-- Garrison–Pflugfelder (line 223): if $N_m$ is nonempty then `(Q, *)` has a two-sided identity
(so it is a loop). -/
theorem exists_id_of_midNucleus_nonempty (q : Quasigroup Q) (h : (midNucleus q).Nonempty) :
    ∃ e : Q, (∀ x : Q, qmul q e x = x) ∧ (∀ x : Q, qmul q x e = x) := by
  obtain ⟨a, ha⟩ := h
  rw [mem_midNucleus_iff] at ha
  let eL := q.rdiv a a
  let eR := q.ldiv a a
  have hR : ∀ x : Q, qmul q x eR = x := fun x ↦ by
    calc qmul q x eR = qmul q (qmul q (q.rdiv x a) a) eR := by rw [qmul_rdiv_mul_cancel]
      _ = qmul q (q.rdiv x a) (qmul q a eR) := ha (q.rdiv x a) eR
      _ = qmul q (q.rdiv x a) a := by rw [qmul_mul_ldiv_cancel]
      _ = x := qmul_rdiv_mul_cancel q x a
  have hL : ∀ y : Q, qmul q eL y = y := fun y ↦ by
    calc qmul q eL y = qmul q eL (qmul q a (q.ldiv a y)) := by rw [qmul_mul_ldiv_cancel]
      _ = qmul q (qmul q eL a) (q.ldiv a y) := (ha eL (q.ldiv a y)).symm
      _ = qmul q a (q.ldiv a y) := by rw [qmul_rdiv_mul_cancel]
      _ = y := qmul_mul_ldiv_cancel q a y
  have heq : eL = eR := by
    calc eL = qmul q eL eR := (hR eL).symm
      _ = eR := hL eR
  exact ⟨eL, hL, fun x ↦ heq ▸ hR x⟩

/-- Garrison–Pflugfelder (line 223): `leftNucleus q` is closed under multiplication. -/
theorem leftNucleus_mul_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ leftNucleus q) (hb : b ∈ leftNucleus q) : qmul q a b ∈ leftNucleus q := by
  rw [mem_leftNucleus_iff] at ha hb ⊢
  intro x y
  calc qmul q (qmul q a b) (qmul q x y)
      = qmul q a (qmul q b (qmul q x y)) := (ha b (qmul q x y)).symm
    _ = qmul q a (qmul q (qmul q b x) y) := by rw [hb x y]
    _ = qmul q (qmul q a (qmul q b x)) y := ha (qmul q b x) y
    _ = qmul q (qmul q (qmul q a b) x) y := by rw [ha b x]

/-- Garrison–Pflugfelder (line 223): `leftNucleus q` is closed under left division. -/
theorem leftNucleus_ldiv_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ leftNucleus q) (hb : b ∈ leftNucleus q) : q.ldiv a b ∈ leftNucleus q := by
  rw [mem_leftNucleus_iff] at ha hb ⊢
  intro x y
  apply qmul_left_cancel q (x := a)
  calc qmul q a (qmul q (q.ldiv a b) (qmul q x y))
      = qmul q (qmul q a (q.ldiv a b)) (qmul q x y) := ha _ _
    _ = qmul q b (qmul q x y) := by rw [qmul_mul_ldiv_cancel]
    _ = qmul q (qmul q b x) y := hb x y
    _ = qmul q (qmul q (qmul q a (q.ldiv a b)) x) y := by rw [qmul_mul_ldiv_cancel]
    _ = qmul q (qmul q a (qmul q (q.ldiv a b) x)) y := by rw [← ha]
    _ = qmul q a (qmul q (qmul q (q.ldiv a b) x) y) := (ha _ _).symm

/-- Garrison–Pflugfelder (line 223): if $N_l$ is nonempty, it is closed under left and right
division. -/
theorem leftNucleus_div_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ leftNucleus q) (hb : b ∈ leftNucleus q) :
    q.ldiv a b ∈ leftNucleus q ∧ q.rdiv a b ∈ leftNucleus q := by
  have hldiv : q.ldiv a b ∈ leftNucleus q := leftNucleus_ldiv_mem q ha hb
  have hrdiv : q.rdiv a b ∈ leftNucleus q := by
    obtain ⟨e, he⟩ := exists_left_id_of_leftNucleus_nonempty q ⟨b, hb⟩
    have he_mem : e ∈ leftNucleus q := by
      rw [mem_leftNucleus_iff]; intro x y; rw [he, he]
    have hbinv : q.ldiv b e ∈ leftNucleus q := leftNucleus_ldiv_mem q hb he_mem
    have ha' := (mem_leftNucleus_iff q a).mp ha
    have hb' := (mem_leftNucleus_iff q b).mp hb
    have hbe : qmul q b e = b := qmul_right_cancel q <| by rw [← hb' e b, he b]
    have hae : qmul q a e = a := qmul_right_cancel q <| by rw [← ha' e b, he b]
    have hinv_r : qmul q (q.ldiv b e) b = e := qmul_left_cancel q <| by
      rw [hb' (q.ldiv b e) b, qmul_mul_ldiv_cancel, he b, hbe]
    have hrdiv_eq : q.rdiv a b = qmul q a (q.ldiv b e) := (qmul_rdiv_eq_iff q).mpr <| by
      rw [← ha' (q.ldiv b e) b, hinv_r, hae]
    rw [hrdiv_eq]
    exact leftNucleus_mul_mem q ha hbinv
  exact ⟨hldiv, hrdiv⟩

/-- Garrison–Pflugfelder (line 223): `rightNucleus q` is closed under multiplication. -/
theorem rightNucleus_mul_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ rightNucleus q) (hb : b ∈ rightNucleus q) : qmul q a b ∈ rightNucleus q := by
  rw [mem_rightNucleus_iff] at ha hb ⊢
  intro x y
  calc qmul q (qmul q x y) (qmul q a b)
      = qmul q (qmul q (qmul q x y) a) b := (hb (qmul q x y) a).symm
    _ = qmul q (qmul q x (qmul q y a)) b := by rw [ha x y]
    _ = qmul q x (qmul q (qmul q y a) b) := hb x (qmul q y a)
    _ = qmul q x (qmul q y (qmul q a b)) := by rw [hb y a]

/-- Garrison–Pflugfelder (line 223): `rightNucleus q` is closed under right division. -/
theorem rightNucleus_rdiv_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ rightNucleus q) (hb : b ∈ rightNucleus q) : q.rdiv a b ∈ rightNucleus q := by
  rw [mem_rightNucleus_iff] at ha hb ⊢
  intro x y
  apply qmul_right_cancel q (x := b)
  calc qmul q (qmul q (qmul q x y) (q.rdiv a b)) b
      = qmul q (qmul q x y) (qmul q (q.rdiv a b) b) := hb _ _
    _ = qmul q (qmul q x y) a := by rw [qmul_rdiv_mul_cancel]
    _ = qmul q x (qmul q y a) := ha x y
    _ = qmul q x (qmul q y (qmul q (q.rdiv a b) b)) := by rw [qmul_rdiv_mul_cancel]
    _ = qmul q x (qmul q (qmul q y (q.rdiv a b)) b) := by rw [← hb]
    _ = qmul q (qmul q x (qmul q y (q.rdiv a b))) b := (hb _ _).symm

/-- Garrison–Pflugfelder (line 223): if $N_r$ is nonempty, it is closed under left and right
division. -/
theorem rightNucleus_div_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ rightNucleus q) (hb : b ∈ rightNucleus q) :
    q.ldiv a b ∈ rightNucleus q ∧ q.rdiv a b ∈ rightNucleus q := by
  have hrdiv : q.rdiv a b ∈ rightNucleus q := rightNucleus_rdiv_mem q ha hb
  have hldiv : q.ldiv a b ∈ rightNucleus q := by
    obtain ⟨e, he⟩ := exists_right_id_of_rightNucleus_nonempty q ⟨a, ha⟩
    have he_mem : e ∈ rightNucleus q := by
      rw [mem_rightNucleus_iff]; intro x y; rw [he, he]
    have hainv : q.rdiv e a ∈ rightNucleus q := rightNucleus_rdiv_mem q he_mem ha
    have ha' := (mem_rightNucleus_iff q a).mp ha
    have hb' := (mem_rightNucleus_iff q b).mp hb
    have hea : qmul q e a = a := qmul_left_cancel q <| by rw [← ha' a e, he a]
    have heb : qmul q e b = b := qmul_left_cancel q <| by rw [← hb' a e, he a]
    have hinv_l : qmul q a (q.rdiv e a) = e := qmul_right_cancel q <| by
      rw [ha' a (q.rdiv e a), qmul_rdiv_mul_cancel, he a, hea]
    have hldiv_eq : q.ldiv a b = qmul q (q.rdiv e a) b := (qmul_ldiv_eq_iff q).mpr <| by
      rw [← hb' a (q.rdiv e a), hinv_l, heb]
    rw [hldiv_eq]
    exact rightNucleus_mul_mem q hainv hb
  exact ⟨hldiv, hrdiv⟩

/-- Garrison–Pflugfelder (line 223): `midNucleus q` is closed under multiplication. -/
theorem midNucleus_mul_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ midNucleus q) (hb : b ∈ midNucleus q) : qmul q a b ∈ midNucleus q := by
  rw [mem_midNucleus_iff] at ha hb ⊢
  intro x y
  calc qmul q (qmul q x (qmul q a b)) y
      = qmul q (qmul q (qmul q x a) b) y := by rw [← ha x b]
    _ = qmul q (qmul q x a) (qmul q b y) := hb (qmul q x a) y
    _ = qmul q x (qmul q a (qmul q b y)) := ha x (qmul q b y)
    _ = qmul q x (qmul q (qmul q a b) y) := by rw [← hb a y]

/-- Garrison–Pflugfelder (line 223): if $N_m$ is nonempty, it is closed under left and right
division. -/
theorem midNucleus_div_mem (q : Quasigroup Q) {a b : Q}
    (ha : a ∈ midNucleus q) (hb : b ∈ midNucleus q) :
    q.ldiv a b ∈ midNucleus q ∧ q.rdiv a b ∈ midNucleus q := by
  obtain ⟨e, heL, heR⟩ := exists_id_of_midNucleus_nonempty q ⟨a, ha⟩
  let l : Loop Q := { toQuasigroup := q, one := e, one_mul := heL, mul_one := heR }
  have hlq : l.toQuasigroup = q := by cases q; rfl
  have hsub := @Loop.isSubloop_midNucleus Q l
  have haL : a ∈ @Loop.midNucleus Q l := by rw [← midNucleus_eq_loop, hlq]; exact ha
  have hbL : b ∈ @Loop.midNucleus Q l := by rw [← midNucleus_eq_loop, hlq]; exact hb
  have hld : @Quasigroup.ldiv Q l.toQuasigroup a b ∈ midNucleus l.toQuasigroup := by
    rw [midNucleus_eq_loop]; exact hsub.ldiv_mem haL hbL
  have hrd : @Quasigroup.rdiv Q l.toQuasigroup a b ∈ midNucleus l.toQuasigroup := by
    rw [midNucleus_eq_loop]; exact hsub.rdiv_mem haL hbL
  exact ⟨hlq ▸ hld, hlq ▸ hrd⟩

/-- Garrison–Pflugfelder (line 223): when $N_l$ is nonempty, it forms a group under `qmul q`. -/
theorem exists_group_of_leftNucleus_nonempty (q : Quasigroup Q) (h : (leftNucleus q).Nonempty) :
    ∃ (grp : Group {a : Q // a ∈ leftNucleus q}),
      ∀ x y, (grp.mul x y).1 = qmul q x.1 y.1 := by
  obtain ⟨e, he⟩ := exists_left_id_of_leftNucleus_nonempty q h
  have he_mem : e ∈ leftNucleus q := (mem_leftNucleus_iff q e).mpr fun x y ↦ by rw [he, he]
  have hm1 : ∀ x : {a : Q // a ∈ leftNucleus q}, qmul q x.1 e = x.1 := fun x ↦
    qmul_right_cancel q (x := x.1) <| by rw [← (mem_leftNucleus_iff q x.1).mp x.2 e x.1, he x.1]
  have hinv : ∀ x : {a : Q // a ∈ leftNucleus q}, qmul q (q.ldiv x.1 e) x.1 = e := fun x ↦
    qmul_left_cancel q (x := x.1) <| by
      rw [(mem_leftNucleus_iff q x.1).mp x.2 (q.ldiv x.1 e) x.1, qmul_mul_ldiv_cancel, he x.1,
        hm1 x]
  refine ⟨{
    mul := fun x y ↦ ⟨qmul q x.1 y.1, leftNucleus_mul_mem q x.2 y.2⟩
    mul_assoc := fun x y z ↦ Subtype.ext (((mem_leftNucleus_iff q x.1).mp x.2 y.1 z.1).symm)
    one := ⟨e, he_mem⟩
    one_mul := fun x ↦ Subtype.ext (he x.1)
    mul_one := fun x ↦ Subtype.ext (hm1 x)
    inv := fun x ↦ ⟨q.ldiv x.1 e, leftNucleus_ldiv_mem q x.2 he_mem⟩
    inv_mul_cancel := fun x ↦ Subtype.ext (hinv x) }, fun _ _ ↦ rfl⟩

/-- Garrison–Pflugfelder (line 223): when $N_r$ is nonempty, it forms a group under `qmul q`. -/
theorem exists_group_of_rightNucleus_nonempty (q : Quasigroup Q)
    (h : (rightNucleus q).Nonempty) :
    ∃ (grp : Group {a : Q // a ∈ rightNucleus q}),
      ∀ x y, (grp.mul x y).1 = qmul q x.1 y.1 := by
  obtain ⟨e, he⟩ := exists_right_id_of_rightNucleus_nonempty q h
  have he_mem : e ∈ rightNucleus q := (mem_rightNucleus_iff q e).mpr fun x y ↦ by rw [he, he]
  have hm1 : ∀ x : {a : Q // a ∈ rightNucleus q}, qmul q e x.1 = x.1 := fun x ↦
    qmul_left_cancel q (x := x.1) <| by rw [← (mem_rightNucleus_iff q x.1).mp x.2 x.1 e, he x.1]
  refine ⟨{
    mul := fun x y ↦ ⟨qmul q x.1 y.1, rightNucleus_mul_mem q x.2 y.2⟩
    mul_assoc := fun x y z ↦ Subtype.ext ((mem_rightNucleus_iff q z.1).mp z.2 x.1 y.1)
    one := ⟨e, he_mem⟩
    one_mul := fun x ↦ Subtype.ext (hm1 x)
    mul_one := fun x ↦ Subtype.ext (he x.1)
    inv := fun x ↦ ⟨q.rdiv e x.1, rightNucleus_rdiv_mem q he_mem x.2⟩
    inv_mul_cancel := fun x ↦ Subtype.ext (qmul_rdiv_mul_cancel q e x.1) }, fun _ _ ↦ rfl⟩

/-- Garrison–Pflugfelder (line 223): when $N_m$ is nonempty, it forms a group under `qmul q`. -/
theorem exists_group_of_midNucleus_nonempty (q : Quasigroup Q) (h : (midNucleus q).Nonempty) :
    ∃ (grp : Group {a : Q // a ∈ midNucleus q}),
      ∀ x y, (grp.mul x y).1 = qmul q x.1 y.1 := by
  obtain ⟨e, heL, heR⟩ := exists_id_of_midNucleus_nonempty q h
  have he_mem : e ∈ midNucleus q := (mem_midNucleus_iff q e).mpr fun x y ↦ by rw [heR, heL]
  refine ⟨{
    mul := fun x y ↦ ⟨qmul q x.1 y.1, midNucleus_mul_mem q x.2 y.2⟩
    mul_assoc := fun x y z ↦ Subtype.ext ((mem_midNucleus_iff q y.1).mp y.2 x.1 z.1)
    one := ⟨e, he_mem⟩
    one_mul := fun x ↦ Subtype.ext (heL x.1)
    mul_one := fun x ↦ Subtype.ext (heR x.1)
    inv := fun x ↦ ⟨q.rdiv e x.1, (midNucleus_div_mem q he_mem x.2).2⟩
    inv_mul_cancel := fun x ↦ Subtype.ext (qmul_rdiv_mul_cancel q e x.1) }, fun _ _ ↦ rfl⟩

end QuasigroupBasic

end Papers.arxiv_2205_00234

end
