module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Satisfiability degrees
   for BCK-algebras", arXiv:2209.13704, https://arxiv.org/abs/2209.13704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.SubtractiveBCK
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Satisfiability Degrees and Equational Classes for BCK-Algebras

This module formalizes the foundational definitions and equational characterizations from Sections
1 and 2 of C. Matthew Evans, *Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704`), built
on the canonical `SubtractiveBCKAlgebra` carrier from
`PaperLib.Logic.QuantumAlgebra.SubtractiveBCK`:

- Degree of satisfiability `satDeg` ($\mathrm{ds}(\varphi, M)$) and finite satisfiability gap
  `HasFiniteSatGap` / `HasNoFiniteSatGap` (Definitions 1.1 and 1.2).
- Subclasses and term operations on BCK-algebras: `IsLinearBCK`, `BoundedSubtractiveBCKAlgebra`,
  `bckNeg` ($\neg x = 1 \cdot x$), `bckJoin` ($x \vee y = \neg(\neg x \wedge \neg y)$),
  `IsPositiveImplicative` (equation $(\mathrm{E}_1)$), `IsImplicative` (equation $(\mathrm{I})$),
  the characterization `isImplicative_iff_isCommutative_and_isPositiveImplicative`, and the
  excluded-middle characterization `forall_bckJoin_bckNeg_eq_one_iff_isPositiveImplicative`.
- The five satisfiability degrees studied in the paper: excluded middle degree `emd`
  ($\mathrm{emd}$), double negation degree `dnd` ($\mathrm{dnd}$), commuting degree `cd`
  ($\mathrm{cd}$), positive implicative degree `pid` ($\mathrm{pid}$), and implicative degree
  `idDeg` ($\mathrm{id}$).

## Main declarations

- `Papers.arxiv_2209_13704.satDeg`, `Papers.arxiv_2209_13704.satSet`: degree of satisfiability
  and satisfying tuple set.
- `Papers.arxiv_2209_13704.HasFiniteSatGap`, `Papers.arxiv_2209_13704.HasNoFiniteSatGap`:
  finite satisfiability gap predicates.
- `Papers.arxiv_2209_13704.BoundedSubtractiveBCKAlgebra`, `Papers.arxiv_2209_13704.bckNeg`,
  `Papers.arxiv_2209_13704.bckJoin`: bounded subtractive BCK-algebras and derived negation/join.
- `Papers.arxiv_2209_13704.IsLinearBCK`, `Papers.arxiv_2209_13704.IsPositiveImplicative`,
  `Papers.arxiv_2209_13704.IsImplicative`: linear, positive implicative, and implicative
  BCK-algebras.
- `Papers.arxiv_2209_13704.emd`, `Papers.arxiv_2209_13704.dnd`, `Papers.arxiv_2209_13704.cd`,
  `Papers.arxiv_2209_13704.pid`, `Papers.arxiv_2209_13704.idDeg`: specific satisfiability
  degrees.

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:111-113`: `satSet`, `satDeg`.
- `Sat_deg_for_BCK_algs.tex:115-116`: `HasFiniteSatGap`, `HasNoFiniteSatGap`.
- `Sat_deg_for_BCK_algs.tex:138-163`: `IsLinearBCK`, `BoundedSubtractiveBCKAlgebra`, `bckNeg`,
  `bckJoin`, `IsPositiveImplicative`, `IsImplicative`,
  `isImplicative_iff_isCommutative_and_isPositiveImplicative`.
- `Sat_deg_for_BCK_algs.tex:263-266, 313-314, 390, 516-517, 703-704`: `emdSet`, `emd`, `dndSet`,
  `dnd`, `cdSet`, `cd`, `pidSet`, `pid`, `idSet`, `idDeg`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### Section 1: Degree of Satisfiability and Finite Satisfiability Gap -/

/-- The finite set of $k$-tuples in $M^k$ satisfying a $k$-ary predicate $\varphi$. -/
def satSet {k : ℕ} (M : Type*) [Fintype M] (φ : (Fin k → M) → Prop) [DecidablePred φ] :
    Finset (Fin k → M) :=
  Finset.univ.filter φ

@[simp]
theorem mem_satSet {k : ℕ} {M : Type*} [Fintype M] (φ : (Fin k → M) → Prop) [DecidablePred φ]
    (v : Fin k → M) : v ∈ satSet M φ ↔ φ v := by
  simp [satSet]

/-- The *degree of satisfiability*
$\mathrm{ds}(\varphi, M) = |\{a \in M^k \mid \varphi(a)\}| / |M|^k$ of a $k$-ary
predicate $\varphi$ in a finite structure $M$. -/
def satDeg {k : ℕ} (M : Type*) [Fintype M] (φ : (Fin k → M) → Prop) [DecidablePred φ] : ℚ :=
  ((satSet M φ).card : ℚ) / ((Fintype.card M : ℚ) ^ k)

/-- Unfolding lemma for `satDeg`. -/
theorem satDeg_def {k : ℕ} (M : Type*) [Fintype M] (φ : (Fin k → M) → Prop) [DecidablePred φ] :
    satDeg M φ = ((satSet M φ).card : ℚ) / ((Fintype.card M : ℚ) ^ k) := by
  rfl

/-- The degree of satisfiability of any $k$-ary predicate in a finite structure is nonnegative. -/
theorem satDeg_nonneg {k : ℕ} (M : Type*) [Fintype M] (φ : (Fin k → M) → Prop)
    [DecidablePred φ] : 0 ≤ satDeg M φ := by
  rw [satDeg_def]
  positivity

/-- The degree of satisfiability of any $k$-ary predicate in a nonempty finite structure is at
most $1$. -/
theorem satDeg_le_one {k : ℕ} (M : Type*) [Fintype M] [Nonempty M] (φ : (Fin k → M) → Prop)
    [DecidablePred φ] : satDeg M φ ≤ 1 := by
  rw [satDeg_def]
  have hpos : (0 : ℚ) < (Fintype.card M : ℚ) ^ k := by positivity
  rw [div_le_one hpos]
  have hcard : (satSet M φ).card ≤ Fintype.card (Fin k → M) := Finset.card_le_univ _
  have hpow : Fintype.card (Fin k → M) = Fintype.card M ^ k := by simp
  rw [hpow] at hcard
  exact_mod_cast hcard

/-- The degree of satisfiability of a $k$-ary predicate in a nonempty finite structure $M$ equals
$1$ if and only if $\varphi$ holds for all $k$-tuples in $M^k$. -/
theorem satDeg_eq_one_iff {k : ℕ} (M : Type*) [Fintype M] [Nonempty M] (φ : (Fin k → M) → Prop)
    [DecidablePred φ] : satDeg M φ = 1 ↔ ∀ v : Fin k → M, φ v := by
  rw [satDeg_def]
  have hpos : ((Fintype.card M : ℚ) ^ k) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hpos]
  have hpow : (Fintype.card (Fin k → M) : ℚ) = (Fintype.card M : ℚ) ^ k := by simp
  rw [← hpow, Nat.cast_inj]
  change (Finset.univ.filter φ).card = Finset.univ.card ↔ ∀ v : Fin k → M, φ v
  rw [Finset.card_filter_eq_iff]
  simp

/-- A family of finite models indexed by `ι` with degrees `d : ι → ℚ` has *finite satisfiability
gap* $\varepsilon$ if $\varepsilon > 0$ and for every model $i$, either $d(i) = 1$ or
$d(i) \le 1 - \varepsilon$. -/
def HasFiniteSatGap {ι : Type*} (d : ι → ℚ) (ε : ℚ) : Prop :=
  0 < ε ∧ ∀ i : ι, d i = 1 ∨ d i ≤ 1 - ε

@[simp]
theorem hasFiniteSatGap_iff {ι : Type*} {d : ι → ℚ} {ε : ℚ} :
    HasFiniteSatGap d ε ↔ 0 < ε ∧ ∀ i : ι, d i = 1 ∨ d i ≤ 1 - ε := by
  rfl

/-- A family of finite models with degrees `d : ι → ℚ` has *no finite satisfiability gap* if
there is no $\varepsilon > 0$ for which `HasFiniteSatGap d ε` holds. -/
def HasNoFiniteSatGap {ι : Type*} (d : ι → ℚ) : Prop :=
  ∀ ε : ℚ, ¬ HasFiniteSatGap d ε

@[simp]
theorem hasNoFiniteSatGap_iff {ι : Type*} {d : ι → ℚ} :
    HasNoFiniteSatGap d ↔ ∀ ε : ℚ, ¬ HasFiniteSatGap d ε := by
  rfl

/-! ### Section 2: Linear, Bounded, Positive Implicative, and Implicative BCK-Algebras -/

/-- A BCK-algebra $X$ is *linear* (a BCK-chain) if its BCK partial order is total: for all
$x, y \in X$, $x \le y$ or $y \le x$. -/
def IsLinearBCK (X : Type*) [SubtractiveBCKAlgebra X] : Prop :=
  ∀ x y : X, x ≤ y ∨ y ≤ x

/-- Unfolding lemma for `IsLinearBCK`. -/
theorem isLinearBCK_def (X : Type*) [SubtractiveBCKAlgebra X] :
    IsLinearBCK X = ∀ x y : X, x ≤ y ∨ y ≤ x := by
  rfl

@[simp]
theorem isLinearBCK_iff (X : Type*) [SubtractiveBCKAlgebra X] :
    IsLinearBCK X ↔ ∀ x y : X, x ≤ y ∨ y ≤ x := by
  rfl

/-- Characterization of `IsLinearBCK` in terms of BCK subtraction: for all $x, y \in X$,
$x \cdot y = 0$ or $y \cdot x = 0$. -/
theorem isLinearBCK_iff_bckSub_eq_zero (X : Type*) [SubtractiveBCKAlgebra X] :
    IsLinearBCK X ↔ ∀ x y : X, bckSub x y = 0 ∨ bckSub y x = 0 := by
  simp only [IsLinearBCK, le_iff_bckSub_eq_zero]

/-- A *bounded subtractive BCK-algebra* is a subtractive BCK-algebra $(X, \cdot, 0, 1)$ equipped
with a greatest element $1$ satisfying $x \cdot 1 = 0$ for all $x \in X$. -/
class BoundedSubtractiveBCKAlgebra (X : Type*) extends SubtractiveBCKAlgebra X, One X where
  /-- Top element axiom: $x \cdot 1 = 0$ for all $x \in X$. -/
  bckSub_one (x : X) : bckSub x 1 = 0

attribute [local simp, local grind =] BoundedSubtractiveBCKAlgebra.bckSub_one

section BoundedCalculus

variable {X : Type*} [BoundedSubtractiveBCKAlgebra X]

/-- In a bounded BCK-algebra, $x \le 1$ for every $x \in X$. -/
theorem le_one (x : X) : x ≤ (1 : X) :=
  (le_iff_bckSub_eq_zero x 1).2 (BoundedSubtractiveBCKAlgebra.bckSub_one x)

@[simp]
theorem one_le_iff {x : X} : (1 : X) ≤ x ↔ x = 1 :=
  ⟨fun h ↦ SubtractiveBCKAlgebra.le_antisymm (le_one x) h,
   fun h ↦ h ▸ SubtractiveBCKAlgebra.le_refl (1 : X)⟩

@[simp]
theorem one_bckSub_eq_zero_iff {x : X} : bckSub (1 : X) x = 0 ↔ x = 1 := by
  rw [← le_iff_bckSub_eq_zero, one_le_iff]

/-- Derived negation operation $\neg x := 1 \cdot x$ in a bounded BCK-algebra. -/
def bckNeg (x : X) : X :=
  bckSub 1 x

/-- Unfolding lemma for `bckNeg`. -/
theorem bckNeg_def (x : X) : bckNeg x = bckSub 1 x := by
  rfl

@[simp]
theorem bckNeg_zero : bckNeg (0 : X) = 1 := by
  simp [bckNeg]

@[simp]
theorem bckNeg_one : bckNeg (1 : X) = 0 := by
  simp [bckNeg]

/-- In any bounded BCK-algebra, $\neg \neg x \le x$. -/
theorem bckNeg_bckNeg_le (x : X) : bckNeg (bckNeg x) ≤ x :=
  bckSub_bckSub_le 1 x

/-- In any bounded BCK-algebra, $\neg \neg \neg x = \neg x$. -/
@[simp]
theorem bckNeg_bckNeg_bckNeg (x : X) : bckNeg (bckNeg (bckNeg x)) = bckNeg x :=
  bckSub_bckSub_bckSub 1 x

/-- Negation reverses the BCK partial order: $x \le y \implies \neg y \le \neg x$. -/
theorem bckNeg_anti {x y : X} (h : x ≤ y) : bckNeg y ≤ bckNeg x :=
  bckSub_anti_left h 1

@[simp]
theorem bckMeet_one (x : X) : bckMeet 1 x = x := by
  simp [bckMeet_def]

@[simp]
theorem one_bckMeet (x : X) : bckMeet x 1 = bckNeg (bckNeg x) := by
  rfl

/-- In a bounded commutative BCK-algebra, double negation $\neg \neg x = x$ holds for all $x$. -/
theorem bckNeg_bckNeg_of_isCommutative (hcomm : IsCommutative X) (x : X) :
    bckNeg (bckNeg x) = x := by
  rw [← one_bckMeet, hcomm x 1, bckMeet_one]

/-- In a bounded commutative BCK-algebra, $\neg x \cdot \neg y = y \cdot x$. -/
theorem bckNeg_bckSub_bckNeg_of_isCommutative (hcomm : IsCommutative X) (x y : X) :
    bckSub (bckNeg x) (bckNeg y) = bckSub y x := by
  rw [bckNeg, bckNeg, bckSub_left_comm, ← bckNeg_def, ← bckNeg_def,
    bckNeg_bckNeg_of_isCommutative hcomm]

@[simp]
theorem bckNeg_eq_one_iff_of_isCommutative (hcomm : IsCommutative X) {x : X} :
    bckNeg x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h2 := congrArg bckNeg h
    rw [bckNeg_bckNeg_of_isCommutative hcomm, bckNeg_one] at h2
    exact h2
  · rintro rfl
    exact bckNeg_zero

@[simp]
theorem bckNeg_eq_zero_iff {x : X} : bckNeg x = 0 ↔ x = 1 :=
  one_bckSub_eq_zero_iff

/-- Derived join operation $x \vee y := \neg(\neg x \wedge \neg y)$ in a bounded BCK-algebra. -/
def bckJoin (x y : X) : X :=
  bckNeg (bckMeet (bckNeg x) (bckNeg y))

/-- Unfolding lemma for `bckJoin`. -/
theorem bckJoin_def (x y : X) : bckJoin x y = bckNeg (bckMeet (bckNeg x) (bckNeg y)) := by
  rfl

@[simp]
theorem zero_bckJoin (x : X) : bckJoin 0 x = bckNeg (bckNeg x) := by
  simp [bckJoin]

@[simp]
theorem bckJoin_zero (x : X) : bckJoin x 0 = bckNeg (bckNeg x) := by
  simp [bckJoin]

@[simp]
theorem one_bckJoin (x : X) : bckJoin 1 x = 1 := by
  simp [bckJoin]

@[simp]
theorem bckJoin_one (x : X) : bckJoin x 1 = 1 := by
  simp [bckJoin]

/-- In a bounded commutative BCK-algebra, $0 \vee x = x$. -/
theorem zero_bckJoin_of_isCommutative (hcomm : IsCommutative X) (x : X) :
    bckJoin 0 x = x := by
  rw [zero_bckJoin, bckNeg_bckNeg_of_isCommutative hcomm]

/-- In a bounded commutative BCK-algebra, $x \vee 0 = x$. -/
theorem bckJoin_zero_of_isCommutative (hcomm : IsCommutative X) (x : X) :
    bckJoin x 0 = x := by
  rw [bckJoin_zero, bckNeg_bckNeg_of_isCommutative hcomm]

/-- In any bounded BCK-algebra, $0 \vee \neg 0 = 1$. -/
theorem zero_bckJoin_bckNeg_zero : bckJoin (0 : X) (bckNeg 0) = 1 := by
  simp [bckJoin]

/-- In any bounded BCK-algebra, $1 \vee \neg 1 = 1$. -/
theorem one_bckJoin_bckNeg_one : bckJoin (1 : X) (bckNeg 1) = 1 := by
  simp [bckJoin]

/-- Left upper-bound property of `bckJoin` in a bounded commutative BCK-algebra:
$x \le x \vee y$. -/
theorem le_bckJoin_left_of_isCommutative (hcomm : IsCommutative X) (x y : X) :
    x ≤ bckJoin x y := by
  have h1 : bckMeet (bckNeg x) (bckNeg y) ≤ bckNeg x := bckMeet_le_left _ _
  have h2 : bckNeg (bckNeg x) ≤ bckJoin x y := bckNeg_anti h1
  rwa [bckNeg_bckNeg_of_isCommutative hcomm] at h2

/-- Right upper-bound property of `bckJoin` in a bounded commutative BCK-algebra:
$y \le x \vee y$. -/
theorem le_bckJoin_right_of_isCommutative (hcomm : IsCommutative X) (x y : X) :
    y ≤ bckJoin x y := by
  have h1 : bckMeet (bckNeg x) (bckNeg y) ≤ bckNeg y := bckMeet_le_right _ _
  have h2 : bckNeg (bckNeg y) ≤ bckJoin x y := bckNeg_anti h1
  rwa [bckNeg_bckNeg_of_isCommutative hcomm] at h2

/-- Least upper-bound property of `bckJoin` in a bounded commutative BCK-algebra:
if $x \le z$ and $y \le z$, then $x \vee y \le z$. -/
theorem bckJoin_le_of_isCommutative (hcomm : IsCommutative X) {x y z : X}
    (hx : x ≤ z) (hy : y ≤ z) : bckJoin x y ≤ z := by
  have hnx : bckNeg z ≤ bckNeg x := bckNeg_anti hx
  have hny : bckNeg z ≤ bckNeg y := bckNeg_anti hy
  have hglb := (isCommutative_iff_forall_isGLB X).mp hcomm (bckNeg x) (bckNeg y)
  have hz : bckNeg z ≤ bckMeet (bckNeg x) (bckNeg y) := by
    apply hglb.2
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hnx
    · exact hny
  have h2 : bckJoin x y ≤ bckNeg (bckNeg z) := bckNeg_anti hz
  rwa [bckNeg_bckNeg_of_isCommutative hcomm] at h2

end BoundedCalculus

/-- A BCK-algebra $X$ is *positive implicative* if it satisfies equation $(\mathrm{E}_1)$:
$(x \cdot y) \cdot y = x \cdot y$ for all $x, y \in X$. -/
def IsPositiveImplicative (X : Type*) [SubtractiveBCKAlgebra X] : Prop :=
  ∀ x y : X, bckSub (bckSub x y) y = bckSub x y

/-- Unfolding lemma for `IsPositiveImplicative`. -/
theorem isPositiveImplicative_def (X : Type*) [SubtractiveBCKAlgebra X] :
    IsPositiveImplicative X = ∀ x y : X, bckSub (bckSub x y) y = bckSub x y := by
  rfl

@[simp]
theorem isPositiveImplicative_iff (X : Type*) [SubtractiveBCKAlgebra X] :
    IsPositiveImplicative X ↔ ∀ x y : X, bckSub (bckSub x y) y = bckSub x y := by
  rfl

/-- A BCK-algebra $X$ is *implicative* if it satisfies equation $(\mathrm{I})$:
$x \cdot (y \cdot x) = x$ for all $x, y \in X$. -/
def IsImplicative (X : Type*) [SubtractiveBCKAlgebra X] : Prop :=
  ∀ x y : X, bckSub x (bckSub y x) = x

/-- Unfolding lemma for `IsImplicative`. -/
theorem isImplicative_def (X : Type*) [SubtractiveBCKAlgebra X] :
    IsImplicative X = ∀ x y : X, bckSub x (bckSub y x) = x := by
  rfl

@[simp]
theorem isImplicative_iff (X : Type*) [SubtractiveBCKAlgebra X] :
    IsImplicative X ↔ ∀ x y : X, bckSub x (bckSub y x) = x := by
  rfl

/-- A BCK-algebra is implicative if and only if it is both commutative and positive implicative. -/
theorem isImplicative_iff_isCommutative_and_isPositiveImplicative
    (X : Type*) [SubtractiveBCKAlgebra X] :
    IsImplicative X ↔ IsCommutative X ∧ IsPositiveImplicative X := by
  constructor
  · intro himp
    have hpi : IsPositiveImplicative X := by
      intro x y
      apply SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _)
      rw [le_iff_bckSub_eq_zero]
      set w := bckSub (bckSub x y) (bckSub (bckSub x y) y)
      have hw_le_y : w ≤ y := bckSub_bckSub_le (bckSub x y) y
      have hw_le_xy : w ≤ bckSub x y := bckSub_le_self _ _
      have hxy_le_xw : bckSub x y ≤ bckSub x w := bckSub_anti_left hw_le_y x
      have hw_le_xw : w ≤ bckSub x w := SubtractiveBCKAlgebra.le_trans hw_le_xy hxy_le_xw
      have hw0 : bckSub w (bckSub x w) = 0 := (le_iff_bckSub_eq_zero _ _).1 hw_le_xw
      rwa [himp w x] at hw0
    refine ⟨?_, hpi⟩
    intro x y
    suffices hle : ∀ a b : X, bckMeet a b ≤ bckMeet b a from
      SubtractiveBCKAlgebra.le_antisymm (hle x y) (hle y x)
    intro a b
    set u := bckMeet a b
    have hu_le_a : u ≤ a := bckMeet_le_left a b
    have hu_le_b : u ≤ b := bckMeet_le_right a b
    have h1 : u = bckSub u (bckSub (bckSub a u) u) := (himp u (bckSub a u)).symm
    rw [hpi a u] at h1
    have h2 : bckSub u (bckSub a u) ≤ bckSub a (bckSub a u) :=
      bckSub_mono_right hu_le_a (bckSub a u)
    rw [← h1] at h2
    have h3 : bckSub a (bckSub a u) ≤ bckSub a (bckSub a b) :=
      bckSub_anti_left (bckSub_anti_left hu_le_b a) a
    exact SubtractiveBCKAlgebra.le_trans h2 h3
  · rintro ⟨hcomm, hpi⟩ x y
    apply SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _)
    rw [le_iff_bckSub_eq_zero]
    change bckMeet (bckSub y x) x = 0
    rw [hcomm (bckSub y x) x, bckMeet_def, hpi y x, bckSub_self]

/-- In a bounded commutative BCK-algebra, every element satisfies the law of the excluded middle
$x \vee \neg x = 1$ if and only if the algebra is positive implicative. -/
theorem forall_bckJoin_bckNeg_eq_one_iff_isPositiveImplicative
    (X : Type*) [BoundedSubtractiveBCKAlgebra X] (hcomm : IsCommutative X) :
    (∀ x : X, bckJoin x (bckNeg x) = 1) ↔ IsPositiveImplicative X := by
  have hjoin_eq : ∀ x : X,
      (bckJoin x (bckNeg x) = 1) ↔ bckSub (bckSub 1 x) x = bckSub 1 x := by
    intro x
    rw [bckJoin_def, bckNeg_bckNeg_of_isCommutative hcomm,
      bckNeg_eq_one_iff_of_isCommutative hcomm, hcomm (bckNeg x) x, bckMeet_def, bckNeg_def]
    constructor
    · intro h
      apply SubtractiveBCKAlgebra.le_antisymm (bckSub_le_self _ _)
      rwa [le_iff_bckSub_eq_zero]
    · intro h
      rw [h, bckSub_self]
  constructor
  · intro hem x y
    have hsub : bckSub x y = bckSub (bckNeg y) (bckNeg x) :=
      (bckNeg_bckSub_bckNeg_of_isCommutative hcomm y x).symm
    have hsub2 : bckSub (bckSub x y) y = bckSub (bckSub (bckNeg y) y) (bckNeg x) := by
      rw [hsub, bckSub_left_comm]
    rw [hsub2, bckNeg_def y, (hjoin_eq y).mp (hem y), ← bckNeg_def y, ← hsub]
  · intro hpi x
    exact (hjoin_eq x).mpr (hpi 1 x)

/-! ### Specific Satisfiability Degrees -/

/-- The subset $E(A) = \{x \in A \mid x \vee \neg x = 1\}$ of elements satisfying the law of the
excluded middle. -/
def emdSet (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : Finset A :=
  Finset.univ.filter fun x : A ↦ bckJoin x (bckNeg x) = 1

@[simp]
theorem mem_emdSet {A : Type*} [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : x ∈ emdSet A ↔ bckJoin x (bckNeg x) = 1 := by
  simp [emdSet]

/-- The *excluded middle degree* $\mathrm{emd}(A) = |E(A)| / |A|$ of a finite bounded
BCK-algebra. -/
def emd (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : ℚ :=
  ((emdSet A).card : ℚ) / (Fintype.card A : ℚ)

/-- Unfolding lemma for `emd`. -/
theorem emd_def (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    emd A = ((emdSet A).card : ℚ) / (Fintype.card A : ℚ) := by
  rfl

/-- The subset $D(A) = \{x \in A \mid \neg \neg x = x\}$ of elements fixed by double negation. -/
def dndSet (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : Finset A :=
  Finset.univ.filter fun x : A ↦ bckNeg (bckNeg x) = x

@[simp]
theorem mem_dndSet {A : Type*} [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (x : A) : x ∈ dndSet A ↔ bckNeg (bckNeg x) = x := by
  simp [dndSet]

/-- The *double negation degree* $\mathrm{dnd}(A) = |D(A)| / |A|$ of a finite bounded
BCK-algebra. -/
def dnd (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : ℚ :=
  ((dndSet A).card : ℚ) / (Fintype.card A : ℚ)

/-- Unfolding lemma for `dnd`. -/
theorem dnd_def (A : Type*) [BoundedSubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    dnd A = ((dndSet A).card : ℚ) / (Fintype.card A : ℚ) := by
  rfl

/-- The subset $C(A) = \{(x, y) \in A^2 \mid x \wedge y = y \wedge x\}$ of commuting pairs in a
finite BCK-algebra. -/
def cdSet (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : Finset (A × A) :=
  Finset.univ.filter fun p : A × A ↦ bckMeet p.1 p.2 = bckMeet p.2 p.1

@[simp]
theorem mem_cdSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (p : A × A) : p ∈ cdSet A ↔ bckMeet p.1 p.2 = bckMeet p.2 p.1 := by
  simp [cdSet]

/-- The *commuting degree* $\mathrm{cd}(A) = |C(A)| / |A|^2$ of a finite BCK-algebra. -/
def cd (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : ℚ :=
  ((cdSet A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2)

/-- Unfolding lemma for `cd`. -/
theorem cd_def (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    cd A = ((cdSet A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2) := by
  rfl

/-- The subset $P(A) = \{(x, y) \in A^2 \mid (x \cdot y) \cdot y = x \cdot y\}$ of positive
implicative pairs in a finite BCK-algebra. -/
def pidSet (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    Finset (A × A) :=
  Finset.univ.filter fun p : A × A ↦ bckSub (bckSub p.1 p.2) p.2 = bckSub p.1 p.2

@[simp]
theorem mem_pidSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (p : A × A) : p ∈ pidSet A ↔ bckSub (bckSub p.1 p.2) p.2 = bckSub p.1 p.2 := by
  simp [pidSet]

/-- The *positive implicative degree* $\mathrm{pid}(A) = |P(A)| / |A|^2$ of a finite
BCK-algebra. -/
def pid (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : ℚ :=
  ((pidSet A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2)

/-- Unfolding lemma for `pid`. -/
theorem pid_def (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    pid A = ((pidSet A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2) := by
  rfl

/-- The subset $I(A) = \{(x, y) \in A^2 \mid x \cdot (y \cdot x) = x\}$ of implicative pairs in a
finite BCK-algebra. -/
def idSet (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : Finset (A × A) :=
  Finset.univ.filter fun p : A × A ↦ bckSub p.1 (bckSub p.2 p.1) = p.1

@[simp]
theorem mem_idSet {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    (p : A × A) : p ∈ idSet A ↔ bckSub p.1 (bckSub p.2 p.1) = p.1 := by
  simp [idSet]

/-- The *implicative degree* $\mathrm{id}(A) = |I(A)| / |A|^2$ of a finite BCK-algebra. -/
def idDeg (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : ℚ :=
  ((idSet A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2)

/-- Unfolding lemma for `idDeg`. -/
theorem idDeg_def (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    idDeg A = ((idSet A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2) := by
  rfl

end Papers.arxiv_2209_13704
