module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2206_12844.FinTable

import Mathlib.Tactic.Ring

/-!
# Order Spectrum, Self-Orthogonality, and Obstruction for Stein's Third Identity

Formalization of Subsection 1.4 and Examples 7--9 (`\label{example7}`, `\label{example8}`,
`\label{example9}`) of V. A. Shcherbacov's preprint *"Schröder T-quasigroups"* (`arXiv:2206.12844`,
CC0 1.0) on standard Lean axioms:

- Valid Cayley tables of orders `4, 5` (`stein4Tbl`, `stein5Tbl`) and refutation of `IsSteinThird`
  for the five printed tables of orders `6, 7, 8, 9, 10` (`stein6InvalidTbl`--`stein10InvalidTbl`).
- Self-orthogonality of `toLatinSquare Q` for every `IsSteinThird` and `IsSchroder` quasigroup
  (`IsSteinThird.toLatinSquare_orthogonal_transpose`,
  `IsSchroder.toLatinSquare_orthogonal_transpose`).
- Order obstruction `Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 1`
  (`IsSteinThird.card_mod_four`), refuting orders `6, 7, 10` and the literal 10-generator paper
  spectrum (`not_forall_exists_isSteinThird_paper_spectrum`).
- Valid order-`8` Cayley table (`stein8ValidTbl`), valid non-medial order-`9` T-quasigroup on
  `ZMod 3 × ZMod 3`, medial T-quasigroups of orders `13, 17, 29`, and the repaired spectrum over
  `{4, 5, 8, 9, 13, 17, 29}` (`exists_isSteinThird_card_eq_pow_prod`).

## Source correspondence

`main.tex` (`arXiv:2206.12844`, CC0 1.0):
- Subsection 1.4 tables (lines 417--501): `stein4Tbl`--`stein10InvalidTbl`, `isSteinThird_stein4`,
  `isSteinThird_stein5`, `not_isSteinThird_stein6Invalid`--`not_isSteinThird_stein10Invalid`.
- Subsection 1.4 Lemma (lines 504--513): refuted by `IsSteinThird.card_mod_four`,
  `not_exists_isSteinThird_card_mod_four_ne`, `not_exists_isSteinThird_card_eq_{six,seven,ten}`,
  `not_forall_exists_isSteinThird_paper_spectrum`; repaired by `stein8ValidTbl`, `stein9Phi`/`Psi`,
  and `exists_isSteinThird_card_eq_pow_prod`.
- `\label{example7}`--`\label{example9}` (lines 808--827): `stein13Phi`/`Psi`, `stein17Phi`/`Psi`,
  `stein29Phi`/`Psi` and their `IsMedial`/`IsTQuasigroup`/`IsSteinThird`/`card` theorems.
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

/-! ### Private Algebraic and Table Helpers -/

private theorem isSteinThird_tQuasigroup_zmodMul {n : ℕ} (u v : (ZMod n)ˣ)
    (h1 : (u : ZMod n) ^ 2 + (v : ZMod n) ^ 2 = 0)
    (h2 : 2 * (u : ZMod n) * (v : ZMod n) = 1) :
    IsSteinThird (TQuasigroup (zmodMulAddEquiv u) (zmodMulAddEquiv v) 0) := by
  rw [isSteinThird_iff]
  intro x y
  apply TQuasigroup.ext
  simp only [TQuasigroup.val_mul, zmodMulAddEquiv_apply, add_zero]
  have hval : (u : ZMod n) * ((u : ZMod n) * x.val + (v : ZMod n) * y.val) +
      (v : ZMod n) * ((u : ZMod n) * y.val + (v : ZMod n) * x.val) =
      ((u : ZMod n) ^ 2 + (v : ZMod n) ^ 2) * x.val +
        (2 * (u : ZMod n) * (v : ZMod n)) * y.val := by ring
  rw [hval, h1, h2, zero_mul, one_mul, zero_add]

private theorem not_isSteinThird_of_zero_zero {n : ℕ} [NeZero n]
    {tbl : Fin n → Fin n → Fin n} (h : tbl (tbl 0 0) (tbl 0 0) ≠ 0) :
    ¬ IsSteinThird (FinTableQuasigroup tbl) := by
  intro hst
  rw [isSteinThird_iff] at hst
  exact h (congrArg FinTableQuasigroup.val
    (hst (FinTableQuasigroup.of 0) (FinTableQuasigroup.of 0)))

/-! ### Small Cayley Tables for Stein's Third Identity -/

section SteinTables

/-- Printed order-`4` Cayley table satisfying Stein's third identity `(x * y) * (y * x) = y`. -/
@[expose] def stein4Tbl : Fin 4 → Fin 4 → Fin 4
  | 0 => ![0, 1, 3, 2]
  | 1 => ![2, 3, 1, 0]
  | 2 => ![1, 0, 2, 3]
  | 3 => ![3, 2, 0, 1]

/-- Printed order-`5` Cayley table satisfying Stein's third identity `(x * y) * (y * x) = y`. -/
@[expose] def stein5Tbl : Fin 5 → Fin 5 → Fin 5
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![2, 3, 1, 4, 0]
  | 2 => ![3, 0, 4, 2, 1]
  | 3 => ![4, 2, 0, 1, 3]
  | 4 => ![1, 4, 3, 0, 2]

/-- Printed order-`6` Cayley table, which is a quasigroup but fails `IsSteinThird`. -/
@[expose] def stein6InvalidTbl : Fin 6 → Fin 6 → Fin 6
  | 0 => ![1, 0, 2, 3, 4, 5]
  | 1 => ![0, 1, 3, 2, 5, 4]
  | 2 => ![2, 3, 4, 5, 0, 1]
  | 3 => ![3, 2, 5, 4, 1, 0]
  | 4 => ![4, 5, 0, 1, 2, 3]
  | 5 => ![5, 4, 1, 0, 3, 2]

/-- Printed order-`7` Cayley table, which is a quasigroup but fails `IsSteinThird`. -/
@[expose] def stein7InvalidTbl : Fin 7 → Fin 7 → Fin 7
  | 0 => ![1, 0, 2, 3, 4, 6, 5]
  | 1 => ![0, 1, 3, 2, 5, 4, 6]
  | 2 => ![2, 3, 0, 6, 1, 5, 4]
  | 3 => ![3, 2, 4, 5, 6, 0, 1]
  | 4 => ![5, 6, 1, 4, 0, 2, 3]
  | 5 => ![4, 5, 6, 1, 2, 3, 0]
  | 6 => ![6, 4, 5, 0, 3, 1, 2]

/-- Printed order-`8` Cayley table, which is a quasigroup but fails `IsSteinThird`. -/
@[expose] def stein8InvalidTbl : Fin 8 → Fin 8 → Fin 8
  | 0 => ![1, 0, 2, 3, 4, 7, 6, 5]
  | 1 => ![0, 1, 3, 2, 5, 4, 7, 6]
  | 2 => ![2, 3, 0, 1, 6, 5, 4, 7]
  | 3 => ![3, 2, 1, 0, 7, 6, 5, 4]
  | 4 => ![4, 5, 6, 7, 0, 1, 2, 3]
  | 5 => ![7, 4, 5, 6, 1, 2, 3, 0]
  | 6 => ![6, 7, 4, 5, 2, 3, 0, 1]
  | 7 => ![5, 6, 7, 4, 3, 0, 1, 2]

/-- Printed order-`9` Cayley table, which is a quasigroup but fails `IsSteinThird`. -/
@[expose] def stein9InvalidTbl : Fin 9 → Fin 9 → Fin 9
  | 0 => ![1, 0, 2, 3, 4, 8, 7, 6, 5]
  | 1 => ![0, 1, 3, 2, 5, 4, 8, 7, 6]
  | 2 => ![2, 3, 0, 1, 6, 5, 4, 8, 7]
  | 3 => ![3, 2, 1, 0, 7, 6, 5, 4, 8]
  | 4 => ![4, 5, 6, 7, 8, 1, 0, 3, 2]
  | 5 => ![8, 4, 5, 6, 0, 7, 3, 2, 1]
  | 6 => ![7, 8, 4, 5, 1, 2, 6, 0, 3]
  | 7 => ![6, 7, 8, 4, 2, 3, 1, 5, 0]
  | 8 => ![5, 6, 7, 8, 3, 0, 2, 1, 4]

/-- Printed order-`10` Cayley table, which is a quasigroup but fails `IsSteinThird`. -/
@[expose] def stein10InvalidTbl : Fin 10 → Fin 10 → Fin 10
  | 0 => ![1, 0, 2, 3, 4, 7, 8, 5, 6, 9]
  | 1 => ![0, 1, 3, 2, 5, 4, 9, 8, 7, 6]
  | 2 => ![2, 3, 0, 1, 6, 5, 4, 9, 8, 7]
  | 3 => ![3, 2, 1, 0, 7, 6, 5, 4, 9, 8]
  | 4 => ![4, 5, 6, 7, 8, 9, 0, 1, 2, 3]
  | 5 => ![8, 7, 9, 6, 0, 1, 2, 3, 4, 5]
  | 6 => ![9, 8, 7, 5, 1, 2, 3, 6, 0, 4]
  | 7 => ![5, 4, 8, 9, 2, 3, 6, 7, 1, 0]
  | 8 => ![6, 9, 4, 8, 3, 0, 7, 2, 5, 1]
  | 9 => ![7, 6, 5, 4, 9, 8, 1, 0, 3, 2]

/-- `Quasigroup` instance on `FinTableQuasigroup stein4Tbl`. -/
instance instQuasigroupStein4 : Quasigroup (FinTableQuasigroup stein4Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup stein5Tbl`. -/
instance instQuasigroupStein5 : Quasigroup (FinTableQuasigroup stein5Tbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup stein6InvalidTbl`. -/
instance instQuasigroupStein6Invalid : Quasigroup (FinTableQuasigroup stein6InvalidTbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup stein7InvalidTbl`. -/
instance instQuasigroupStein7Invalid : Quasigroup (FinTableQuasigroup stein7InvalidTbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup stein8InvalidTbl`. -/
instance instQuasigroupStein8Invalid : Quasigroup (FinTableQuasigroup stein8InvalidTbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup stein9InvalidTbl`. -/
instance instQuasigroupStein9Invalid : Quasigroup (FinTableQuasigroup stein9InvalidTbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- `Quasigroup` instance on `FinTableQuasigroup stein10InvalidTbl`. -/
instance instQuasigroupStein10Invalid : Quasigroup (FinTableQuasigroup stein10InvalidTbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- The order-`4` Cayley table `stein4Tbl` satisfies `IsSteinThird`. -/
theorem isSteinThird_stein4 : IsSteinThird (FinTableQuasigroup stein4Tbl) :=
  FinTableQuasigroup.isSteinThird_finTableQuasigroup_iff.mpr (by decide)

/-- The order-`5` Cayley table `stein5Tbl` satisfies `IsSteinThird`. -/
theorem isSteinThird_stein5 : IsSteinThird (FinTableQuasigroup stein5Tbl) :=
  FinTableQuasigroup.isSteinThird_finTableQuasigroup_iff.mpr (by decide)

/-- The printed order-`6` table `stein6InvalidTbl` fails `IsSteinThird` at `(0, 0)`. -/
theorem not_isSteinThird_stein6Invalid : ¬ IsSteinThird (FinTableQuasigroup stein6InvalidTbl) :=
  not_isSteinThird_of_zero_zero (by decide)

/-- The printed order-`7` table `stein7InvalidTbl` fails `IsSteinThird` at `(0, 0)`. -/
theorem not_isSteinThird_stein7Invalid : ¬ IsSteinThird (FinTableQuasigroup stein7InvalidTbl) :=
  not_isSteinThird_of_zero_zero (by decide)

/-- The printed order-`8` table `stein8InvalidTbl` fails `IsSteinThird` at `(0, 0)`. -/
theorem not_isSteinThird_stein8Invalid : ¬ IsSteinThird (FinTableQuasigroup stein8InvalidTbl) :=
  not_isSteinThird_of_zero_zero (by decide)

/-- The printed order-`9` table `stein9InvalidTbl` fails `IsSteinThird` at `(0, 0)`. -/
theorem not_isSteinThird_stein9Invalid : ¬ IsSteinThird (FinTableQuasigroup stein9InvalidTbl) :=
  not_isSteinThird_of_zero_zero (by decide)

/-- The printed order-`10` table `stein10InvalidTbl` fails `IsSteinThird` at `(0, 0)`. -/
theorem not_isSteinThird_stein10Invalid : ¬ IsSteinThird (FinTableQuasigroup stein10InvalidTbl) :=
  not_isSteinThird_of_zero_zero (by decide)

end SteinTables

/-! ### Self-Orthogonality and Order-Modulo-4 Obstruction -/

section SteinObstruction

/-- The Cayley multiplication table `(x, y) ↦ x * y` of a quasigroup `Q` as a `LatinSquare Q`. -/
@[expose] def toLatinSquare (Q : Type*) [Quasigroup Q] : LatinSquare Q where
  toFun := (· * ·)
  row_bijective x := (leftMulPerm x).bijective
  col_bijective y := (rightMulPerm y).bijective

/-- Definitional unfolding of `toLatinSquare`. -/
theorem toLatinSquare_def (Q : Type*) [Quasigroup Q] :
    toLatinSquare Q =
      ⟨(· * ·), fun x ↦ (leftMulPerm x).bijective, fun y ↦ (rightMulPerm y).bijective⟩ := rfl

@[simp, grind =] theorem toLatinSquare_apply {Q : Type*} [Quasigroup Q] (x y : Q) :
    toLatinSquare Q x y = x * y := rfl

/-- Every quasigroup satisfying Stein's third identity `(x * y) * (y * x) = y` has a Cayley Latin
square orthogonal to its transpose. -/
theorem IsSteinThird.toLatinSquare_orthogonal_transpose {Q : Type*} [Quasigroup Q]
    (h : IsSteinThird Q) : (toLatinSquare Q).Orthogonal (toLatinSquare Q).transpose := by
  rw [isSteinThird_iff] at h
  rw [LatinSquare.orthogonal_iff, Function.bijective_iff_has_inverse]
  refine ⟨fun q ↦ (rdiv q.1 (q.1 * q.2), q.1 * q.2), fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · dsimp only [toLatinSquare_apply, LatinSquare.transpose_apply]
    rw [h x y, mul_rdiv_cancel]
  · dsimp only [toLatinSquare_apply, LatinSquare.transpose_apply]
    have h1 : rdiv u (u * v) * (u * v) = u := rdiv_mul_cancel u (u * v)
    have h2 : (u * v) * rdiv u (u * v) = v := by
      apply Quasigroup.mul_left_cancel (x := u)
      calc
        u * ((u * v) * rdiv u (u * v)) =
            (rdiv u (u * v) * (u * v)) * ((u * v) * rdiv u (u * v)) := by rw [h1]
        _ = u * v := h (rdiv u (u * v)) (u * v)
    exact Prod.ext h1 h2

/-- Every Schröder quasigroup `(x * y) * (y * x) = x` has a Cayley Latin square orthogonal to its
transpose. -/
theorem IsSchroder.toLatinSquare_orthogonal_transpose {Q : Type*} [Quasigroup Q]
    (h : IsSchroder Q) : (toLatinSquare Q).Orthogonal (toLatinSquare Q).transpose := by
  rw [isSchroder_iff] at h
  rw [LatinSquare.orthogonal_iff, Function.bijective_iff_has_inverse]
  refine ⟨fun q ↦ (q.1 * q.2, Quasigroup.ldiv (q.1 * q.2) q.1),
    fun ⟨x, y⟩ ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
  · dsimp only [toLatinSquare_apply, LatinSquare.transpose_apply]
    rw [h x y, ldiv_mul_cancel]
  · dsimp only [toLatinSquare_apply, LatinSquare.transpose_apply]
    have h1 : (u * v) * Quasigroup.ldiv (u * v) u = u := mul_ldiv_cancel (u * v) u
    have h2 : Quasigroup.ldiv (u * v) u * (u * v) = v := by
      apply Quasigroup.mul_left_cancel (x := u)
      calc
        u * (Quasigroup.ldiv (u * v) u * (u * v)) =
            ((u * v) * Quasigroup.ldiv (u * v) u) * (Quasigroup.ldiv (u * v) u * (u * v)) := by
          rw [h1]
        _ = u * v := h (u * v) (Quasigroup.ldiv (u * v) u)
    exact Prod.ext h1 h2

/-- Every finite magma `(Q, *)` satisfying Stein's third identity `(x * y) * (y * x) = y` has
cardinality `≡ 0` or `1 (mod 4)`. -/
theorem IsSteinThird.card_mod_four {Q : Type*} [Mul Q] [Fintype Q] (h : IsSteinThird Q) :
    Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 1 := by
  classical
  rw [isSteinThird_iff] at h
  let S := {p : Q × Q // p.1 ≠ p.2}
  let split : (Q × Q) ≃ Q ⊕ S :=
    { toFun := fun p ↦ if hp : p.1 = p.2 then Sum.inl p.1 else Sum.inr ⟨p, hp⟩
      invFun := Sum.elim (fun x ↦ (x, x)) Subtype.val
      left_inv := fun ⟨x, y⟩ ↦ by dsimp only; split_ifs with hxy <;> [exact Prod.ext rfl hxy; rfl]
      right_inv := fun s ↦ by rcases s with x | ⟨⟨x, y⟩, hxy⟩ <;> simp [*] }
  have hcard_sq : Fintype.card Q * Fintype.card Q = Fintype.card Q + Fintype.card S := by
    rw [← Fintype.card_prod, Fintype.card_congr split, Fintype.card_sum]
  have hmul_ne : ∀ {x y : Q}, x ≠ y → x * y ≠ y * x := fun {x y} hne heq ↦
    hne ((h y x).symm.trans ((congrArg₂ (· * ·) heq.symm heq).trans (h x y)))
  let step : S → S := fun p ↦ ⟨(p.1.1 * p.1.2, p.1.2 * p.1.1), hmul_ne p.2⟩
  have hstep2 : ∀ p : S, step (step p) = ⟨(p.1.2, p.1.1), p.2.symm⟩ := fun p ↦
    Subtype.ext (Prod.ext (h p.1.1 p.1.2) (h p.1.2 p.1.1))
  have hstep4 : ∀ p : S, step^[4] p = p := fun p ↦ by
    change step (step (step (step p))) = p; rw [hstep2, hstep2]
  have hiter_mul4 : ∀ m p, step^[4 * m] p = p := fun m p ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hstep4, ih]
  have hiter_mod : ∀ k p, step^[k] p = step^[k % 4] p := fun k p ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 4, add_comm, Function.iterate_add_apply, hiter_mul4]
  have hfix1 : ∀ p : S, step p ≠ p := fun p hp ↦ by
    have h1 : p.1.1 * p.1.2 = p.1.1 := congrArg (fun q : S ↦ q.1.1) hp
    have h2 : p.1.2 * p.1.1 = p.1.2 := congrArg (fun q : S ↦ q.1.2) hp
    exact p.2 (h1.symm.trans ((congrArg₂ (· * ·) h1.symm h2.symm).trans (h p.1.1 p.1.2)))
  have hfix2 : ∀ p : S, step^[2] p ≠ p := fun p hp ↦
    p.2 (congrArg (fun q : S ↦ q.1.1) ((hstep2 p).symm.trans hp)).symm
  have hfix3 : ∀ p : S, step^[3] p ≠ p := fun p hp ↦
    hfix1 p ((hstep4 p).symm.trans (congrArg step hp)).symm
  have hfree : ∀ (p : S) {i j : Fin 4}, step^[i.val] p = step^[j.val] p → i = j := by
    intro p i j hij
    have h4 : step^[(4 - i.val) + j.val] p = p := by
      rw [Function.iterate_add_apply, ← hij, ← Function.iterate_add_apply,
        Nat.sub_add_cancel i.isLt.le, hstep4]
    rw [hiter_mod] at h4
    have hzero : ((4 - i.val) + j.val) % 4 = 0 := by
      rcases (by omega : ((4 - i.val) + j.val) % 4 = 0 ∨ ((4 - i.val) + j.val) % 4 = 1 ∨
        ((4 - i.val) + j.val) % 4 = 2 ∨ ((4 - i.val) + j.val) % 4 = 3) with hm | hm | hm | hm
      · exact hm
      · rw [hm] at h4; exact absurd h4 (hfix1 p)
      · rw [hm] at h4; exact absurd h4 (hfix2 p)
      · rw [hm] at h4; exact absurd h4 (hfix3 p)
    exact Fin.ext (by omega)
  let orbitRel : S → S → Prop := fun p q ↦ ∃ k : Fin 4, q = step^[k.val] p
  have hsymm : ∀ {p q : S}, orbitRel p q → orbitRel q p := by
    rintro p q ⟨k, rfl⟩
    refine ⟨⟨(4 - k.val) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [← hiter_mod, ← Function.iterate_add_apply, Nat.sub_add_cancel k.isLt.le, hstep4]
  let setoid : Setoid S :=
    ⟨orbitRel,
      { refl := fun p ↦ ⟨0, rfl⟩
        symm := hsymm
        trans := by
          rintro p q u ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
          refine ⟨⟨(k₂.val + k₁.val) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
          rw [← hiter_mod, Function.iterate_add_apply] }⟩
  have hfib : ∀ c : Quotient setoid, Fintype.card {p : S // Quotient.mk setoid p = c} = 4 := by
    intro c
    refine Quotient.inductionOn c fun p₀ ↦ ?_
    let φ : Fin 4 → {p : S // Quotient.mk setoid p = Quotient.mk setoid p₀} :=
      fun k ↦ ⟨step^[k.val] p₀, (@Quotient.sound S setoid p₀ (step^[k.val] p₀) ⟨k, rfl⟩).symm⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun i j hij ↦ hfree p₀ (congrArg Subtype.val hij), fun ⟨q, hq⟩ ↦ ?_⟩
      obtain ⟨k, hk⟩ := hsymm (Quotient.exact hq)
      exact ⟨k, Subtype.ext hk.symm⟩
    exact (Fintype.card_congr (Equiv.ofBijective φ hbij)).symm.trans (Fintype.card_fin 4)
  have hcardS : Fintype.card S = Fintype.card (Quotient setoid) * 4 := by
    calc
      Fintype.card S = Fintype.card (Σ c : Quotient setoid, {p : S // Quotient.mk setoid p = c}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk setoid))).symm
      _ = ∑ c : Quotient setoid, Fintype.card {p : S // Quotient.mk setoid p = c} :=
        Fintype.card_sigma
      _ = Fintype.card (Quotient setoid) * 4 := by
        simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmod : (Fintype.card Q * Fintype.card Q) % 4 = Fintype.card Q % 4 := by
    rw [hcard_sq, hcardS]; omega
  rw [Nat.mul_mod] at hmod
  rcases (by omega : Fintype.card Q % 4 = 0 ∨ Fintype.card Q % 4 = 1 ∨
    Fintype.card Q % 4 = 2 ∨ Fintype.card Q % 4 = 3) with h0 | h1 | h2 | h3
  · exact Or.inl h0
  · exact Or.inr h1
  · rw [h2] at hmod; exact absurd hmod (by decide)
  · rw [h3] at hmod; exact absurd hmod (by decide)

/-- No finite magma (and hence no finite quasigroup) of order `n ≡ 2` or `3 (mod 4)` satisfies
Stein's third identity `(x * y) * (y * x) = y`. -/
theorem not_exists_isSteinThird_card_mod_four_ne.{u} (n : ℕ) (hn : n % 4 = 2 ∨ n % 4 = 3) :
    ¬ ∃ (Q : Type u) (_ : Fintype Q) (_ : Mul Q), IsSteinThird Q ∧ Fintype.card Q = n := by
  rintro ⟨Q, _, _, hst, hcard⟩
  have hmod := hst.card_mod_four
  rw [hcard] at hmod
  omega

/-- No finite magma or quasigroup of order `6` satisfies `IsSteinThird`. -/
theorem not_exists_isSteinThird_card_eq_six.{u} :
    ¬ ∃ (Q : Type u) (_ : Fintype Q) (_ : Mul Q), IsSteinThird Q ∧ Fintype.card Q = 6 :=
  not_exists_isSteinThird_card_mod_four_ne 6 (Or.inl rfl)

/-- No finite magma or quasigroup of order `7` satisfies `IsSteinThird`. -/
theorem not_exists_isSteinThird_card_eq_seven.{u} :
    ¬ ∃ (Q : Type u) (_ : Fintype Q) (_ : Mul Q), IsSteinThird Q ∧ Fintype.card Q = 7 :=
  not_exists_isSteinThird_card_mod_four_ne 7 (Or.inr rfl)

/-- No finite magma or quasigroup of order `10` satisfies `IsSteinThird`. -/
theorem not_exists_isSteinThird_card_eq_ten.{u} :
    ¬ ∃ (Q : Type u) (_ : Fintype Q) (_ : Mul Q), IsSteinThird Q ∧ Fintype.card Q = 10 :=
  not_exists_isSteinThird_card_mod_four_ne 10 (Or.inl rfl)

/-- Direct refutation of the literal 10-generator `IsSteinThird` order-spectrum claim over
`{4, 5, 6, 7, 8, 9, 10, 13, 17, 29}`: instantiating at order `6` violates
`IsSteinThird.card_mod_four`. -/
theorem not_forall_exists_isSteinThird_paper_spectrum.{u} :
    ¬ ∀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ : ℕ,
      ∃ (Q : Type u) (_ : Fintype Q) (_ : Quasigroup Q),
        IsSteinThird Q ∧
          Fintype.card Q =
            4 ^ n₁ * 5 ^ n₂ * 6 ^ n₃ * 7 ^ n₄ * 8 ^ n₅ * 9 ^ n₆ *
              10 ^ n₇ * 13 ^ n₈ * 17 ^ n₉ * 29 ^ n₁₀ := by
  intro h
  obtain ⟨Q, hfin, hq, hst, hcard⟩ := h 0 0 1 0 0 0 0 0 0 0
  exact not_exists_isSteinThird_card_eq_six ⟨Q, hfin, hq.toMul, hst, by simpa using hcard⟩

end SteinObstruction

/-! ### Repaired Existence Spectrum for `IsSteinThird` -/

section SteinSpectrum

/-- Valid order-`8` Cayley table satisfying Stein's third identity `(x * y) * (y * x) = y`,
repairing the invalid printed order-`8` table `stein8InvalidTbl`. -/
@[expose] def stein8ValidTbl : Fin 8 → Fin 8 → Fin 8
  | 0 => ![2, 1, 3, 4, 7, 5, 0, 6]
  | 1 => ![4, 7, 6, 2, 1, 0, 5, 3]
  | 2 => ![6, 4, 0, 1, 5, 7, 3, 2]
  | 3 => ![3, 6, 7, 5, 0, 1, 2, 4]
  | 4 => ![5, 0, 4, 3, 6, 2, 1, 7]
  | 5 => ![1, 5, 2, 6, 4, 3, 7, 0]
  | 6 => ![7, 3, 1, 0, 2, 6, 4, 5]
  | 7 => ![0, 2, 5, 7, 3, 4, 6, 1]

/-- `Quasigroup` instance on `FinTableQuasigroup stein8ValidTbl`. -/
instance instQuasigroupStein8Valid : Quasigroup (FinTableQuasigroup stein8ValidTbl) :=
  FinTableQuasigroup.ofFinTableAuto (by decide) (by decide)

/-- The valid order-`8` Cayley table `stein8ValidTbl` satisfies `IsSteinThird`. -/
theorem isSteinThird_stein8Valid : IsSteinThird (FinTableQuasigroup stein8ValidTbl) :=
  FinTableQuasigroup.isSteinThird_finTableQuasigroup_iff.mpr (by decide)

/-- `FinTableQuasigroup stein8ValidTbl` has cardinality `8`. -/
theorem card_stein8Valid : Fintype.card (FinTableQuasigroup stein8ValidTbl) = 8 :=
  FinTableQuasigroup.card_finTableQuasigroup

/-- Left automorphism `φ(a, b) = (b, a)` on `ZMod 3 × ZMod 3` for the order-`9` T-quasigroup. -/
@[expose] def stein9Phi : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `stein9Phi`. -/
theorem stein9Phi_def :
    stein9Phi = ⟨⟨fun p : ZMod 3 × ZMod 3 ↦ (p.2, p.1), fun p ↦ (p.2, p.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem stein9Phi_apply (p : ZMod 3 × ZMod 3) : stein9Phi p = (p.2, p.1) := rfl

@[simp, grind =] theorem stein9Phi_symm_apply (p : ZMod 3 × ZMod 3) :
    stein9Phi.symm p = (p.2, p.1) := rfl

/-- Right automorphism `ψ(a, b) = (a + 2 * b, 2 * a + 2 * b)` on `ZMod 3 × ZMod 3` for the
order-`9` T-quasigroup, with inverse `ψ⁻¹(x, y) = (2 * x + y, x + y)`. -/
@[expose] def stein9Psi : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) where
  toFun p := (p.1 + 2 * p.2, 2 * p.1 + 2 * p.2)
  invFun p := (2 * p.1 + p.2, p.1 + p.2)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

/-- Definitional unfolding of `stein9Psi`. -/
theorem stein9Psi_def :
    stein9Psi = ⟨⟨fun p : ZMod 3 × ZMod 3 ↦ (p.1 + 2 * p.2, 2 * p.1 + 2 * p.2),
      fun p ↦ (2 * p.1 + p.2, p.1 + p.2), stein9Psi.left_inv, stein9Psi.right_inv⟩,
      stein9Psi.map_add'⟩ := rfl

@[simp, grind =] theorem stein9Psi_apply (p : ZMod 3 × ZMod 3) :
    stein9Psi p = (p.1 + 2 * p.2, 2 * p.1 + 2 * p.2) := rfl

@[simp, grind =] theorem stein9Psi_symm_apply (p : ZMod 3 × ZMod 3) :
    stein9Psi.symm p = (2 * p.1 + p.2, p.1 + p.2) := rfl

/-- The order-`9` T-quasigroup `TQuasigroup stein9Phi stein9Psi 0` satisfies `IsTQuasigroup`. -/
theorem isTQuasigroup_tQuasigroup_stein9 : IsTQuasigroup (TQuasigroup stein9Phi stein9Psi 0) :=
  TQuasigroup.isTQuasigroup_tQuasigroup

/-- The order-`9` T-quasigroup `TQuasigroup stein9Phi stein9Psi 0` satisfies `IsSteinThird`. -/
theorem isSteinThird_tQuasigroup_stein9 : IsSteinThird (TQuasigroup stein9Phi stein9Psi 0) := by
  have hdec : ∀ a b : ZMod 3 × ZMod 3,
      stein9Phi (stein9Phi a + stein9Psi b) + stein9Psi (stein9Phi b + stein9Psi a) = b := by
    decide
  rw [isSteinThird_iff]
  intro x y
  apply TQuasigroup.ext
  simp only [TQuasigroup.val_mul, add_zero]
  exact hdec x.val y.val

/-- The order-`9` T-quasigroup `TQuasigroup stein9Phi stein9Psi 0` has cardinality `9`. -/
theorem card_tQuasigroup_stein9 : Fintype.card (TQuasigroup stein9Phi stein9Psi 0) = 9 := by
  rw [TQuasigroup.card_tQuasigroup, Fintype.card_prod, ZMod.card]

/-- The order-`9` `IsSteinThird` T-quasigroup `TQuasigroup stein9Phi stein9Psi 0` is non-medial. -/
theorem not_isMedial_tQuasigroup_stein9 : ¬ IsMedial (TQuasigroup stein9Phi stein9Psi 0) := by
  rw [TQuasigroup.isMedial_tQuasigroup_iff]
  intro h
  have hsnd := congrArg Prod.snd (h (1, 0))
  change (1 : ZMod 3) = 2 at hsnd
  exact absurd hsnd (by decide)

/-- Left automorphism `φ(x) = 2 * x` on `ZMod 13` for the order-`13` `IsSteinThird` T-quasigroup. -/
@[expose] def stein13Phi : ZMod 13 ≃+ ZMod 13 := zmodMulAddEquiv ⟨2, 7, by decide, by decide⟩

/-- Definitional unfolding of `stein13Phi`. -/
theorem stein13Phi_def : stein13Phi = zmodMulAddEquiv ⟨2, 7, by decide, by decide⟩ := rfl

@[simp, grind =] theorem stein13Phi_apply (x : ZMod 13) : stein13Phi x = 2 * x := rfl

@[simp, grind =] theorem stein13Phi_symm_apply (x : ZMod 13) : stein13Phi.symm x = 7 * x := rfl

/-- Right automorphism `ψ(y) = 10 * y` on `ZMod 13` for the order-`13` T-quasigroup. -/
@[expose] def stein13Psi : ZMod 13 ≃+ ZMod 13 := zmodMulAddEquiv ⟨10, 4, by decide, by decide⟩

/-- Definitional unfolding of `stein13Psi`. -/
theorem stein13Psi_def : stein13Psi = zmodMulAddEquiv ⟨10, 4, by decide, by decide⟩ := rfl

@[simp, grind =] theorem stein13Psi_apply (x : ZMod 13) : stein13Psi x = 10 * x := rfl

@[simp, grind =] theorem stein13Psi_symm_apply (x : ZMod 13) : stein13Psi.symm x = 4 * x := rfl

/-- The order-`13` T-quasigroup `x * y = 2 * x + 10 * y` on `ZMod 13` is medial. -/
theorem isMedial_tQuasigroup_stein13 : IsMedial (TQuasigroup stein13Phi stein13Psi 0) :=
  isMedial_tQuasigroup_zmodMul _ _

/-- The order-`13` T-quasigroup `x * y = 2 * x + 10 * y` on `ZMod 13` satisfies `IsTQuasigroup`. -/
theorem isTQuasigroup_tQuasigroup_stein13 : IsTQuasigroup (TQuasigroup stein13Phi stein13Psi 0) :=
  TQuasigroup.isTQuasigroup_tQuasigroup

/-- The order-`13` T-quasigroup `x * y = 2 * x + 10 * y` on `ZMod 13` satisfies `IsSteinThird`. -/
theorem isSteinThird_tQuasigroup_stein13 : IsSteinThird (TQuasigroup stein13Phi stein13Psi 0) :=
  isSteinThird_tQuasigroup_zmodMul _ _ (by decide) (by decide)

/-- The order-`13` T-quasigroup `TQuasigroup stein13Phi stein13Psi 0` has cardinality `13`. -/
theorem card_tQuasigroup_stein13 : Fintype.card (TQuasigroup stein13Phi stein13Psi 0) = 13 :=
  TQuasigroup.card_tQuasigroup.trans (ZMod.card 13)

/-- Left automorphism `φ(x) = 6 * x` on `ZMod 17` for the order-`17` `IsSteinThird` T-quasigroup. -/
@[expose] def stein17Phi : ZMod 17 ≃+ ZMod 17 := zmodMulAddEquiv ⟨6, 3, by decide, by decide⟩

/-- Definitional unfolding of `stein17Phi`. -/
theorem stein17Phi_def : stein17Phi = zmodMulAddEquiv ⟨6, 3, by decide, by decide⟩ := rfl

@[simp, grind =] theorem stein17Phi_apply (x : ZMod 17) : stein17Phi x = 6 * x := rfl

@[simp, grind =] theorem stein17Phi_symm_apply (x : ZMod 17) : stein17Phi.symm x = 3 * x := rfl

/-- Right automorphism `ψ(y) = 10 * y` on `ZMod 17` for the order-`17` T-quasigroup. -/
@[expose] def stein17Psi : ZMod 17 ≃+ ZMod 17 := zmodMulAddEquiv ⟨10, 12, by decide, by decide⟩

/-- Definitional unfolding of `stein17Psi`. -/
theorem stein17Psi_def : stein17Psi = zmodMulAddEquiv ⟨10, 12, by decide, by decide⟩ := rfl

@[simp, grind =] theorem stein17Psi_apply (x : ZMod 17) : stein17Psi x = 10 * x := rfl

@[simp, grind =] theorem stein17Psi_symm_apply (x : ZMod 17) : stein17Psi.symm x = 12 * x := rfl

/-- The order-`17` T-quasigroup `x * y = 6 * x + 10 * y` on `ZMod 17` is medial. -/
theorem isMedial_tQuasigroup_stein17 : IsMedial (TQuasigroup stein17Phi stein17Psi 0) :=
  isMedial_tQuasigroup_zmodMul _ _

/-- The order-`17` T-quasigroup `x * y = 6 * x + 10 * y` on `ZMod 17` satisfies `IsTQuasigroup`. -/
theorem isTQuasigroup_tQuasigroup_stein17 : IsTQuasigroup (TQuasigroup stein17Phi stein17Psi 0) :=
  TQuasigroup.isTQuasigroup_tQuasigroup

/-- The order-`17` T-quasigroup `x * y = 6 * x + 10 * y` on `ZMod 17` satisfies `IsSteinThird`. -/
theorem isSteinThird_tQuasigroup_stein17 : IsSteinThird (TQuasigroup stein17Phi stein17Psi 0) :=
  isSteinThird_tQuasigroup_zmodMul _ _ (by decide) (by decide)

/-- The order-`17` T-quasigroup `TQuasigroup stein17Phi stein17Psi 0` has cardinality `17`. -/
theorem card_tQuasigroup_stein17 : Fintype.card (TQuasigroup stein17Phi stein17Psi 0) = 17 :=
  TQuasigroup.card_tQuasigroup.trans (ZMod.card 17)

/-- Left automorphism `φ(x) = 8 * x` on `ZMod 29` for the order-`29` `IsSteinThird` T-quasigroup. -/
@[expose] def stein29Phi : ZMod 29 ≃+ ZMod 29 := zmodMulAddEquiv ⟨8, 11, by decide, by decide⟩

/-- Definitional unfolding of `stein29Phi`. -/
theorem stein29Phi_def : stein29Phi = zmodMulAddEquiv ⟨8, 11, by decide, by decide⟩ := rfl

@[simp, grind =] theorem stein29Phi_apply (x : ZMod 29) : stein29Phi x = 8 * x := rfl

@[simp, grind =] theorem stein29Phi_symm_apply (x : ZMod 29) : stein29Phi.symm x = 11 * x := rfl

/-- Right automorphism `ψ(y) = 20 * y` on `ZMod 29` for the order-`29` T-quasigroup. -/
@[expose] def stein29Psi : ZMod 29 ≃+ ZMod 29 := zmodMulAddEquiv ⟨20, 16, by decide, by decide⟩

/-- Definitional unfolding of `stein29Psi`. -/
theorem stein29Psi_def : stein29Psi = zmodMulAddEquiv ⟨20, 16, by decide, by decide⟩ := rfl

@[simp, grind =] theorem stein29Psi_apply (x : ZMod 29) : stein29Psi x = 20 * x := rfl

@[simp, grind =] theorem stein29Psi_symm_apply (x : ZMod 29) : stein29Psi.symm x = 16 * x := rfl

/-- The order-`29` T-quasigroup `x * y = 8 * x + 20 * y` on `ZMod 29` is medial. -/
theorem isMedial_tQuasigroup_stein29 : IsMedial (TQuasigroup stein29Phi stein29Psi 0) :=
  isMedial_tQuasigroup_zmodMul _ _

/-- The order-`29` T-quasigroup `x * y = 8 * x + 20 * y` on `ZMod 29` satisfies `IsTQuasigroup`. -/
theorem isTQuasigroup_tQuasigroup_stein29 : IsTQuasigroup (TQuasigroup stein29Phi stein29Psi 0) :=
  TQuasigroup.isTQuasigroup_tQuasigroup

/-- The order-`29` T-quasigroup `x * y = 8 * x + 20 * y` on `ZMod 29` satisfies `IsSteinThird`. -/
theorem isSteinThird_tQuasigroup_stein29 : IsSteinThird (TQuasigroup stein29Phi stein29Psi 0) :=
  isSteinThird_tQuasigroup_zmodMul _ _ (by decide) (by decide)

/-- The order-`29` T-quasigroup `TQuasigroup stein29Phi stein29Psi 0` has cardinality `29`. -/
theorem card_tQuasigroup_stein29 : Fintype.card (TQuasigroup stein29Phi stein29Psi 0) = 29 :=
  TQuasigroup.card_tQuasigroup.trans (ZMod.card 29)

/-- Repaired multiplicative order spectrum for Stein's third identity: for all natural numbers
`n₁, ..., n₇`, there exists a finite quasigroup `Q` satisfying `(x * y) * (y * x) = y` of
cardinality `4^n₁ * 5^n₂ * 8^n₃ * 9^n₄ * 13^n₅ * 17^n₆ * 29^n₇`. -/
theorem exists_isSteinThird_card_eq_pow_prod (n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Quasigroup Q),
      IsSteinThird Q ∧
        Fintype.card Q =
          4 ^ n₁ * 5 ^ n₂ * 8 ^ n₃ * 9 ^ n₄ * 13 ^ n₅ * 17 ^ n₆ * 29 ^ n₇ := by
  let Q :=
    (Fin n₁ → FinTableQuasigroup stein4Tbl) ×
    (Fin n₂ → FinTableQuasigroup stein5Tbl) ×
    (Fin n₃ → FinTableQuasigroup stein8ValidTbl) ×
    (Fin n₄ → TQuasigroup stein9Phi stein9Psi 0) ×
    (Fin n₅ → TQuasigroup stein13Phi stein13Psi 0) ×
    (Fin n₆ → TQuasigroup stein17Phi stein17Psi 0) ×
    (Fin n₇ → TQuasigroup stein29Phi stein29Psi 0)
  refine ⟨Q, inferInstance, inferInstance, ?_, ?_⟩
  · refine isSteinThird_prod (isSteinThird_pi fun _ ↦ isSteinThird_stein4) ?_
    refine isSteinThird_prod (isSteinThird_pi fun _ ↦ isSteinThird_stein5) ?_
    refine isSteinThird_prod (isSteinThird_pi fun _ ↦ isSteinThird_stein8Valid) ?_
    refine isSteinThird_prod (isSteinThird_pi fun _ ↦ isSteinThird_tQuasigroup_stein9) ?_
    refine isSteinThird_prod (isSteinThird_pi fun _ ↦ isSteinThird_tQuasigroup_stein13) ?_
    exact isSteinThird_prod (isSteinThird_pi fun _ ↦ isSteinThird_tQuasigroup_stein17)
      (isSteinThird_pi fun _ ↦ isSteinThird_tQuasigroup_stein29)
  · simp only [Q, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      FinTableQuasigroup.card_finTableQuasigroup, card_tQuasigroup_stein9,
      card_tQuasigroup_stein13, card_tQuasigroup_stein17, card_tQuasigroup_stein29, mul_assoc]

end SteinSpectrum

end Papers.arxiv_2206_12844
