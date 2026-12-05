module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pál Dömösi, Adama Diene, "A
   Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher", arXiv:2208.14727v1,
   https://arxiv.org/abs/2208.14727v1, DOI: https://doi.org/10.4204/EPTCS.367.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic

/-!
# Quasigroups, Inverse Quasigroups, and Latin Squares

This module formalizes the algebraic foundations of `arXiv:2208.14727v1`
("A Finite-Automaton Based Stream Cipher As a Quasigroup Based Cipher", Sections 3, 4, and 5):

## Main definitions

* `Papers.arxiv_2208_14727.Quasigroup`: a binary operation `mul : α → α → α` with unique
  left and right division (`main.tex:98-100`).
* `Papers.arxiv_2208_14727.Quasigroup.ldiv`, `Papers.arxiv_2208_14727.Quasigroup.rdiv`,
  `Papers.arxiv_2208_14727.Quasigroup.leftInv`, `Papers.arxiv_2208_14727.Quasigroup.rightInv`:
  the left and right inverse operations and quasigroups $Q_{LI} = (A, \setminus)$ and
  $Q_{RI} = (A, /)$ (`main.tex:104-108`).
* `Papers.arxiv_2208_14727.Quasigroup.foldLeft`, `Papers.arxiv_2208_14727.Quasigroup.foldRight`:
  iterated left-prefix multiplication $a_n * (\cdots * (a_1 * a)\cdots)$ and right-nested
  multiplication $a_1 * (\cdots * (a_n * b)\cdots)$.
* `Papers.arxiv_2208_14727.IsLatinSquare`, `Papers.arxiv_2208_14727.LatinSquare`:
  square matrices whose rows and columns are bijections (`main.tex:111-112`).

## Main results

* `Papers.arxiv_2208_14727.Quasigroup.mul_left_cancel`,
  `Papers.arxiv_2208_14727.Quasigroup.mul_right_cancel`: left and right cancellation
  (`main.tex:100-103`).
* `Papers.arxiv_2208_14727.Quasigroup.leftInv`,
  `Papers.arxiv_2208_14727.Quasigroup.rightInv`: $Q_{LI}$ and $Q_{RI}$ are quasigroups
  (`main.tex:106-108`, Footnote 1).
* `Papers.arxiv_2208_14727.prop6_iterated_leftInverse_iff`: Proposition 6 (`main.tex:204-208`).
* `Papers.arxiv_2208_14727.prop7_leftInverse_identities`: Proposition 7 (`main.tex:232-237`).
* `Papers.arxiv_2208_14727.quasigroupEquivLatinSquare`: canonical bijection between quasigroups
  and Latin squares on any carrier `α`.
-/

public section

namespace Papers.arxiv_2208_14727

universe u

/-- A quasigroup $Q = (\alpha, *)$: a binary operation such that for every $a, b \in \alpha$,
there exist unique $x, y \in \alpha$ with $a * x = b$ and $y * a = b$ (`main.tex:98-100`). -/
@[ext]
structure Quasigroup (α : Type u) where
  /-- The binary quasigroup operation `*`. -/
  mul : α → α → α
  /-- Unique solvability of `mul a x = b`. -/
  existsUnique_right : ∀ a b : α, ∃! x : α, mul a x = b
  /-- Unique solvability of `mul y a = b`. -/
  existsUnique_left : ∀ a b : α, ∃! y : α, mul y a = b

namespace Quasigroup

variable {α : Type u}

/-- Left cancellation in a quasigroup: `a * b = a * c → b = c` (`main.tex:102`). -/
theorem mul_left_cancel (Q : Quasigroup α) {a b c : α} (h : Q.mul a b = Q.mul a c) : b = c :=
  (Q.existsUnique_right a (Q.mul a b)).unique rfl h.symm

/-- Right cancellation in a quasigroup: `a * b = c * b → a = c` (`main.tex:103`). -/
theorem mul_right_cancel (Q : Quasigroup α) {a b c : α} (h : Q.mul a b = Q.mul c b) : a = c :=
  (Q.existsUnique_left b (Q.mul a b)).unique rfl h.symm

/-- Left translation `x ↦ a * x` is a bijection on `α`. -/
theorem mul_left_bijective (Q : Quasigroup α) (a : α) : Function.Bijective (Q.mul a) :=
  ⟨fun _ _ h ↦ Q.mul_left_cancel h, fun b ↦ (Q.existsUnique_right a b).exists⟩

/-- Right translation `x ↦ x * a` is a bijection on `α`. -/
theorem mul_right_bijective (Q : Quasigroup α) (a : α) :
    Function.Bijective (fun x ↦ Q.mul x a) :=
  ⟨fun _ _ h ↦ Q.mul_right_cancel h, fun b ↦ (Q.existsUnique_left a b).exists⟩

/-- Predicate expressing that `op` is the left inverse operation `\setminus` of `Q`:
`a * b = c ↔ b = op a c` for all `a, b, c` (`main.tex:104-105`). -/
def IsLeftInverseOp (Q : Quasigroup α) (op : α → α → α) : Prop :=
  ∀ a b c : α, Q.mul a b = c ↔ b = op a c

/-- Characterization of `IsLeftInverseOp`. -/
theorem isLeftInverseOp_iff (Q : Quasigroup α) {op : α → α → α} :
    Q.IsLeftInverseOp op ↔ ∀ a b c : α, Q.mul a b = c ↔ b = op a c := Iff.rfl

/-- Predicate expressing that `op` is the right inverse operation `/` of `Q`:
`b * a = c ↔ b = op c a` for all `a, b, c` (`main.tex:105-106`). -/
def IsRightInverseOp (Q : Quasigroup α) (op : α → α → α) : Prop :=
  ∀ a b c : α, Q.mul b a = c ↔ b = op c a

/-- Characterization of `IsRightInverseOp`. -/
theorem isRightInverseOp_iff (Q : Quasigroup α) {op : α → α → α} :
    Q.IsRightInverseOp op ↔ ∀ a b c : α, Q.mul b a = c ↔ b = op c a := Iff.rfl

/-- The left inverse operation `a \ c`, defined as the unique `b` such that `a * b = c`
(`main.tex:104-105`). -/
noncomputable def ldiv (Q : Quasigroup α) (a c : α) : α :=
  Classical.choose (Q.existsUnique_right a c).exists

/-- The right inverse operation `c / a`, defined as the unique `b` such that `b * a = c`
(`main.tex:105-106`). -/
noncomputable def rdiv (Q : Quasigroup α) (c a : α) : α :=
  Classical.choose (Q.existsUnique_left a c).exists

/-- Defining right cancellation law for `ldiv`: `a * (a \ c) = c`. -/
@[simp]
theorem mul_ldiv_cancel (Q : Quasigroup α) (a c : α) : Q.mul a (Q.ldiv a c) = c :=
  Classical.choose_spec (Q.existsUnique_right a c).exists

/-- Defining left cancellation law for `ldiv`: `a \ (a * b) = b`. -/
@[simp]
theorem ldiv_mul_cancel (Q : Quasigroup α) (a b : α) : Q.ldiv a (Q.mul a b) = b :=
  Q.mul_left_cancel (Q.mul_ldiv_cancel a (Q.mul a b))

/-- Defining characterization of `ldiv`: `a * b = c ↔ b = a \ c` (`main.tex:104-105`). -/
theorem mul_eq_iff_eq_ldiv (Q : Quasigroup α) {a b c : α} :
    Q.mul a b = c ↔ b = Q.ldiv a c := by
  constructor
  · intro h
    rw [← h, Q.ldiv_mul_cancel]
  · intro h
    rw [h, Q.mul_ldiv_cancel]

/-- Defining cancellation law for `rdiv`: `(c / a) * a = c`. -/
@[simp]
theorem rdiv_mul_cancel (Q : Quasigroup α) (c a : α) : Q.mul (Q.rdiv c a) a = c :=
  Classical.choose_spec (Q.existsUnique_left a c).exists

/-- Defining cancellation law for `rdiv`: `(b * a) / a = b`. -/
@[simp]
theorem mul_rdiv_cancel (Q : Quasigroup α) (b a : α) : Q.rdiv (Q.mul b a) a = b :=
  Q.mul_right_cancel (Q.rdiv_mul_cancel (Q.mul b a) a)

/-- Defining characterization of `rdiv`: `b * a = c ↔ b = c / a` (`main.tex:105-106`). -/
theorem mul_eq_iff_eq_rdiv (Q : Quasigroup α) {a b c : α} :
    Q.mul b a = c ↔ b = Q.rdiv c a := by
  constructor
  · intro h
    rw [← h, Q.mul_rdiv_cancel]
  · intro h
    rw [h, Q.rdiv_mul_cancel]

/-- `Q.ldiv` satisfies the left inverse operation specification `IsLeftInverseOp`. -/
theorem isLeftInverseOp_ldiv (Q : Quasigroup α) : Q.IsLeftInverseOp Q.ldiv :=
  fun _ _ _ ↦ Q.mul_eq_iff_eq_ldiv

/-- The left inverse operation of a quasigroup is uniquely determined. -/
theorem isLeftInverseOp_unique (Q : Quasigroup α) {op : α → α → α}
    (hop : Q.IsLeftInverseOp op) : op = Q.ldiv := by
  funext a c
  exact ((hop a (Q.ldiv a c) c).mp (Q.mul_ldiv_cancel a c)).symm

/-- `Q.rdiv` satisfies the right inverse operation specification `IsRightInverseOp`. -/
theorem isRightInverseOp_rdiv (Q : Quasigroup α) : Q.IsRightInverseOp Q.rdiv :=
  fun _ _ _ ↦ Q.mul_eq_iff_eq_rdiv

/-- The right inverse operation of a quasigroup is uniquely determined. -/
theorem isRightInverseOp_unique (Q : Quasigroup α) {op : α → α → α}
    (hop : Q.IsRightInverseOp op) : op = Q.rdiv := by
  funext c a
  exact ((hop a (Q.rdiv c a) c).mp (Q.rdiv_mul_cancel c a)).symm

/-- The left inverse quasigroup $Q_{LI} = (\alpha, \setminus)$ (`main.tex:106-108`, Footnote 1). -/
noncomputable def leftInv (Q : Quasigroup α) : Quasigroup α where
  mul := Q.ldiv
  existsUnique_right a b := by
    refine ⟨Q.mul a b, Q.ldiv_mul_cancel a b, ?_⟩
    intro x hx
    exact ((Q.mul_eq_iff_eq_ldiv).mpr hx.symm).symm
  existsUnique_left a b := by
    refine ⟨Q.rdiv a b, ?_, ?_⟩
    · exact (Q.mul_eq_iff_eq_ldiv.mp (Q.rdiv_mul_cancel a b)).symm
    · intro y hy
      exact Q.mul_eq_iff_eq_rdiv.mp (Q.mul_eq_iff_eq_ldiv.mpr hy.symm)

/-- The multiplication of `Q.leftInv` is `Q.ldiv`. -/
@[simp]
theorem leftInv_mul (Q : Quasigroup α) (a b : α) : Q.leftInv.mul a b = Q.ldiv a b := by rfl

/-- The right inverse quasigroup $Q_{RI} = (\alpha, /)$ (`main.tex:106-108`, Footnote 1). -/
noncomputable def rightInv (Q : Quasigroup α) : Quasigroup α where
  mul := Q.rdiv
  existsUnique_right a b := by
    refine ⟨Q.ldiv b a, ?_, ?_⟩
    · exact (Q.mul_eq_iff_eq_rdiv.mp (Q.mul_ldiv_cancel b a)).symm
    · intro x hx
      exact Q.mul_eq_iff_eq_ldiv.mp (Q.mul_eq_iff_eq_rdiv.mpr hx.symm)
  existsUnique_left a b := by
    refine ⟨Q.mul b a, Q.mul_rdiv_cancel b a, ?_⟩
    intro y hy
    exact (Q.mul_eq_iff_eq_rdiv.mpr hy.symm).symm

/-- The multiplication of `Q.rightInv` is `Q.rdiv`. -/
@[simp]
theorem rightInv_mul (Q : Quasigroup α) (a b : α) : Q.rightInv.mul a b = Q.rdiv a b := by rfl

/-- Taking the left inverse quasigroup is an involution: $(Q_{LI})_{LI} = Q$. -/
@[simp]
theorem leftInv_leftInv (Q : Quasigroup α) : Q.leftInv.leftInv = Q := by
  ext a b
  have h : Q.leftInv.IsLeftInverseOp Q.mul := by
    intro x y z
    simpa [leftInv_mul, eq_comm] using (Q.mul_eq_iff_eq_ldiv (a := x) (b := z) (c := y)).symm
  exact congrFun (congrFun (Q.leftInv.isLeftInverseOp_unique h).symm a) b

/-- Taking the right inverse quasigroup is an involution: $(Q_{RI})_{RI} = Q$. -/
@[simp]
theorem rightInv_rightInv (Q : Quasigroup α) : Q.rightInv.rightInv = Q := by
  ext a b
  have h : Q.rightInv.IsRightInverseOp Q.mul := by
    intro x y z
    simpa [rightInv_mul, eq_comm] using (Q.mul_eq_iff_eq_rdiv (a := x) (b := z) (c := y)).symm
  exact congrFun (congrFun (Q.rightInv.isRightInverseOp_unique h).symm a) b

/-- Iterated left-prefix product in `Q`: for `w = [a₁, ..., aₙ]`,
`Q.foldLeft a [a₁, ..., aₙ] = aₙ * (⋯ * (a₂ * (a₁ * a)) ⋯)`. -/
def foldLeft (Q : Quasigroup α) (a : α) (w : List α) : α :=
  w.foldl (fun acc x ↦ Q.mul x acc) a

/-- Iterated right-nested product in `Q`: for `w = [a₁, ..., aₙ]`,
`Q.foldRight b [a₁, ..., aₙ] = a₁ * (⋯ * (aₙ₋₁ * (aₙ * b)) ⋯)`. -/
def foldRight (Q : Quasigroup α) (b : α) (w : List α) : α :=
  w.foldr Q.mul b

/-- `foldLeft` on the empty word returns the initial element. -/
@[simp]
theorem foldLeft_nil (Q : Quasigroup α) (a : α) : Q.foldLeft a [] = a := by rfl

/-- `foldLeft` on a cons word applies the head letter first. -/
@[simp]
theorem foldLeft_cons (Q : Quasigroup α) (a x : α) (xs : List α) :
    Q.foldLeft a (x :: xs) = Q.foldLeft (Q.mul x a) xs := by rfl

/-- `foldLeft` on a singleton word `[x]` is `Q.mul x a`. -/
theorem foldLeft_singleton (Q : Quasigroup α) (a x : α) :
    Q.foldLeft a [x] = Q.mul x a := by rfl

/-- `foldLeft` distributes over list append. -/
theorem foldLeft_append (Q : Quasigroup α) (a : α) (u v : List α) :
    Q.foldLeft a (u ++ v) = Q.foldLeft (Q.foldLeft a u) v :=
  List.foldl_append

/-- `foldLeft` on `u ++ [x]` applies `x` on the outside. -/
@[simp]
theorem foldLeft_concat (Q : Quasigroup α) (a : α) (u : List α) (x : α) :
    Q.foldLeft a (u ++ [x]) = Q.mul x (Q.foldLeft a u) := by
  rw [foldLeft_append, foldLeft_singleton]

/-- `foldRight` on the empty word returns the initial element. -/
@[simp]
theorem foldRight_nil (Q : Quasigroup α) (b : α) : Q.foldRight b [] = b := by rfl

/-- `foldRight` on a cons word multiplies by the head on the outside. -/
@[simp]
theorem foldRight_cons (Q : Quasigroup α) (b x : α) (xs : List α) :
    Q.foldRight b (x :: xs) = Q.mul x (Q.foldRight b xs) := by rfl

/-- `foldRight` on a singleton word `[x]` is `Q.mul x b`. -/
theorem foldRight_singleton (Q : Quasigroup α) (b x : α) :
    Q.foldRight b [x] = Q.mul x b := by rfl

/-- `foldRight` equals `foldLeft` on the reversed word. -/
theorem foldRight_eq_foldLeft_reverse (Q : Quasigroup α) (b : α) (w : List α) :
    Q.foldRight b w = Q.foldLeft b w.reverse := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [foldRight_cons, List.reverse_cons, foldLeft_concat, ih]

/-- Cayley multiplication table of a quasigroup `Q` (`main.tex:111-116`). -/
def cayleyTable (Q : Quasigroup α) : Matrix α α α :=
  Matrix.of fun r c ↦ Q.mul r c

/-- Entry `(r, c)` of the Cayley table is `Q.mul r c`. -/
theorem cayleyTable_apply (Q : Quasigroup α) (r c : α) : Q.cayleyTable r c = Q.mul r c := by rfl

end Quasigroup

/-- **Proposition 6** (`main.tex:204-208`):
Given a quasigroup $Q = (A, *)$, its left inverse quasigroup $Q_{LI} = (A, \setminus)$, and
$a_1, \ldots, a_n, a, b \in A$, we have
$a_n * (\cdots * (a_2 * (a_1 * a))\cdots) = b$ if and only if
$a_1 \setminus (\cdots \setminus (a_{n-1} \setminus (a_n \setminus b))\cdots) = a$. -/
theorem prop6_iterated_leftInverse_iff {α : Type u} (Q : Quasigroup α)
    (w : List α) (a b : α) :
    Q.foldLeft a w = b ↔ Q.leftInv.foldRight b w = a := by
  induction w generalizing a with
  | nil =>
    simp [eq_comm]
  | cons x xs ih =>
    rw [Quasigroup.foldLeft_cons, Quasigroup.foldRight_cons, Quasigroup.leftInv_mul, ih]
    constructor
    · intro h
      rw [h, Q.ldiv_mul_cancel]
    · intro h
      rw [← h, Q.mul_ldiv_cancel]

/-- Mirror-image form of Proposition 6:
$a_n * (\cdots * (a_1 * a)\cdots) = b$ iff `Q.leftInv.foldLeft b w.reverse = a`. -/
theorem prop6_iterated_leftInverse_reverse_iff {α : Type u} (Q : Quasigroup α)
    (w : List α) (a b : α) :
    Q.foldLeft a w = b ↔ Q.leftInv.foldLeft b w.reverse = a := by
  rw [← Quasigroup.foldRight_eq_foldLeft_reverse]
  exact prop6_iterated_leftInverse_iff Q w a b

/-- **Proposition 7** (`main.tex:232-237`):
Given a quasigroup $Q = (A, *)$ and its left inverse quasigroup $Q_{LI} = (A, \setminus)$,
for every $x, y \in A$ we have $x \setminus (x * y) = y$ and $x * (x \setminus y) = y$. -/
theorem prop7_leftInverse_identities {α : Type u} (Q : Quasigroup α) (x y : α) :
    Q.leftInv.mul x (Q.mul x y) = y ∧ Q.mul x (Q.leftInv.mul x y) = y :=
  ⟨Q.ldiv_mul_cancel x y, Q.mul_ldiv_cancel x y⟩

/-- A matrix `M : Matrix α α α` is a Latin square if every row and every column is a bijection
(each element of `α` occurs exactly once in every fixed row and in every fixed column;
`main.tex:111-112`). -/
def IsLatinSquare {α : Type u} (M : Matrix α α α) : Prop :=
  (∀ r : α, Function.Bijective fun c ↦ M r c) ∧ (∀ c : α, Function.Bijective fun r ↦ M r c)

/-- Characterization of `IsLatinSquare` via row and column bijectivity. -/
theorem isLatinSquare_iff {α : Type u} {M : Matrix α α α} :
    IsLatinSquare M ↔
      (∀ r : α, Function.Bijective fun c ↦ M r c) ∧
        (∀ c : α, Function.Bijective fun r ↦ M r c) := Iff.rfl

/-- Every row of a Latin square is a bijection. -/
theorem IsLatinSquare.row_bijective {α : Type u} {M : Matrix α α α}
    (hM : IsLatinSquare M) (r : α) : Function.Bijective fun c ↦ M r c :=
  hM.1 r

/-- Every column of a Latin square is a bijection. -/
theorem IsLatinSquare.col_bijective {α : Type u} {M : Matrix α α α}
    (hM : IsLatinSquare M) (c : α) : Function.Bijective fun r ↦ M r c :=
  hM.2 c

/-- Characterization of `IsLatinSquare` via unique occurrence in every row and column. -/
theorem isLatinSquare_iff_existsUnique {α : Type u} {M : Matrix α α α} :
    IsLatinSquare M ↔
      (∀ r y : α, ∃! c : α, M r c = y) ∧ (∀ c y : α, ∃! r : α, M r c = y) := by
  simp only [IsLatinSquare, Function.bijective_iff_existsUnique]

/-- A bundled Latin square on carrier `α` (`main.tex:111-112`). -/
@[ext]
structure LatinSquare (α : Type u) where
  /-- The underlying `α × α` matrix. -/
  table : Matrix α α α
  /-- Each element appears exactly once in each row and each column. -/
  isLatinSquare : IsLatinSquare table

/-- The Cayley table of every quasigroup is a Latin square. -/
theorem Quasigroup.isLatinSquare_cayleyTable {α : Type u} (Q : Quasigroup α) :
    IsLatinSquare Q.cayleyTable :=
  ⟨fun r ↦ Q.mul_left_bijective r, fun c ↦ Q.mul_right_bijective c⟩

/-- Construct a `LatinSquare` from a `Quasigroup` via its Cayley table. -/
def Quasigroup.toLatinSquare {α : Type u} (Q : Quasigroup α) : LatinSquare α where
  table := Q.cayleyTable
  isLatinSquare := Q.isLatinSquare_cayleyTable

/-- Construct a `Quasigroup` from a `LatinSquare`. -/
def LatinSquare.toQuasigroup {α : Type u} (L : LatinSquare α) : Quasigroup α where
  mul r c := L.table r c
  existsUnique_right r y := (isLatinSquare_iff_existsUnique.mp L.isLatinSquare).1 r y
  existsUnique_left c y := (isLatinSquare_iff_existsUnique.mp L.isLatinSquare).2 c y

/-- Canonical bijection between quasigroups on `α` and Latin squares on `α` (`main.tex:111-116`). -/
def quasigroupEquivLatinSquare (α : Type u) : Quasigroup α ≃ LatinSquare α where
  toFun := Quasigroup.toLatinSquare
  invFun := LatinSquare.toQuasigroup
  left_inv Q := by ext r c; rfl
  right_inv L := by ext r c; rfl

end Papers.arxiv_2208_14727
