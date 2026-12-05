module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Pach, Gábor Tardos, "Where have all
   the grasshoppers gone?", arXiv:2211.03870, https://arxiv.org/abs/2211.03870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Relation
public import Papers.arxiv_2211_03870.ElementaryInvolutions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reachable Configurations, Linear-Algebraic Characterization, and Similarity

This file formalizes the configuration-matrix bridge, the linear-algebraic characterization of
all reachable grasshopper configurations, the similarity reduction, and the discrete-lattice
minimum-distance obstruction under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03870.configOfMatrix`, `matrixOfConfig`, `originShiftedMatrix`,
  `translateConfig`, `intColSpanVec`: bridge between $(n + 1)$-piece configurations in
  $\mathbb{R}^d$, $d \times n$ matrices, translations, and integer column-span vectors.
* `Papers.arxiv_2211_03870.jumpMove`, `execMoves`, `IsLegalMoveList`, `IsLegalStep`,
  `Reachable`, `ReachableWithin`, `IsStationaryStep`, `ReachableStationary`: jump moves, move
  lists, and stationary vs. general reachability.
* `Papers.arxiv_2211_03870.reachableStationary_iff_exists_elementaryInvolutionMonoid`,
  `specialTranslateMoves`, `reachable_exists_translateConfig_reachableStationary`,
  `reachable_translateConfig_iff_exists_intColSpanVec`, `reachable_configOfMatrix_iff`:
  characterization of stationary and unrestricted reachable configurations.
* `Papers.arxiv_2211_03870.orthogonalMulVec`, `IsSimilar`, `IsLargerLabeledSimilar`,
  `IsLargerSimilar`, `exists_reachable_isLargerLabeledSimilar_iff`,
  `exists_reachable_isLargerSimilar_iff`,
  `exists_reachable_isLargerSimilar_iff_exists_unimodular_smul_orthogonal`,
  `exists_reachable_isLargerSimilar_config_iff`: similarity and unimodular criteria.
* `Papers.arxiv_2211_03870.not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm`:
  discrete-lattice minimum-distance obstruction.

## Source correspondence

* Section 1 (, lines 64–81): setup of $N = n + 1$ points in $\mathbb{R}^d$ and
  Theorem 1.2.
* Section 3 (, lines 148–175): Lemma 3.1, Part 1 and Part 2
  via the $2n$-jump sequence $S_A$ (`specialTranslateMoves`) and lattice $2L$.
* Section 4 (, lines 177–192): matrix similarity $\lambda S P$ and proof of
  Theorem 1.2 via finite-order reduction in $\mathrm{GL}(n, 2)$.
* Section 1 & Section 5E (lines 46–51, 315–319): discrete-lattice minimum-distance obstruction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_03870

/-! ### Configuration-matrix bridge on `EuclideanSpace ℝ (Fin d)` -/

/-- The `(n + 1)`-piece configuration in `EuclideanSpace ℝ (Fin d)` corresponding to a $d \times n$
real matrix `P`: piece `0` sits at the origin and ordinary piece `i.succ` sits at column `i`. -/
noncomputable def configOfMatrix {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases 0 (fun i ↦ WithLp.toLp 2 (fun r ↦ P r i))

theorem configOfMatrix_def {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    configOfMatrix P = Fin.cases 0 (fun i ↦ WithLp.toLp 2 (fun r ↦ P r i)) := by rfl
@[simp, grind =] theorem configOfMatrix_zero {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    configOfMatrix P 0 = 0 := by simp [configOfMatrix]
theorem configOfMatrix_succ {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    configOfMatrix P i.succ = WithLp.toLp 2 (fun r ↦ P r i) := by simp [configOfMatrix]
@[simp, grind =] theorem configOfMatrix_succ_apply {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (i : Fin n) (r : Fin d) : configOfMatrix P i.succ r = P r i := by
  simp [configOfMatrix, PiLp.toLp_apply]

/-- The $d \times n$ matrix whose `i`-th column consists of the coordinates of piece `i.succ`. -/
def matrixOfConfig {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦ X i.succ r

theorem matrixOfConfig_def {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    matrixOfConfig X = Matrix.of fun r i ↦ X i.succ r := by rfl
@[simp, grind =] theorem matrixOfConfig_apply {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin d) (i : Fin n) :
    matrixOfConfig X r i = X i.succ r := by rfl
@[simp, grind =] theorem matrixOfConfig_configOfMatrix {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    matrixOfConfig (configOfMatrix P) = P := by ext r i; simp
theorem configOfMatrix_matrixOfConfig_of_zero {d n : ℕ}
    {X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hX : X 0 = 0) :
    configOfMatrix (matrixOfConfig X) = X := by
  ext k r; exact Fin.cases (by simp [hX]) (fun i ↦ by simp) k

/-- The $d \times n$ origin-shifted matrix of `X`, whose `i`-th column is `X i.succ - X 0`. -/
noncomputable def originShiftedMatrix {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦ (X i.succ - X 0) r

theorem originShiftedMatrix_def {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    originShiftedMatrix X = Matrix.of fun r i ↦ (X i.succ - X 0) r := by rfl
@[simp, grind =] theorem originShiftedMatrix_apply {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin d) (i : Fin n) :
    originShiftedMatrix X r i = (X i.succ - X 0) r := by rfl
@[simp, grind =] theorem originShiftedMatrix_configOfMatrix {d n : ℕ}
    (P : Matrix (Fin d) (Fin n) ℝ) : originShiftedMatrix (configOfMatrix P) = P := by
  ext r i; simp

/-- Translate every piece of a configuration `X` by a vector `v`. -/
noncomputable def translateConfig {d N : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ X k + v

theorem translateConfig_def {d N : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : translateConfig v X = fun k ↦ X k + v := by rfl
@[simp, grind =] theorem translateConfig_apply {d N : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin N) : translateConfig v X k = X k + v := by rfl
@[simp, grind =] theorem translateConfig_zero {d N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : translateConfig 0 X = X := by ext k r; simp
@[simp, grind =] theorem translateConfig_translateConfig {d N : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    translateConfig u (translateConfig v X) = translateConfig (v + u) X := by
  ext k r; simp [add_assoc]
@[simp, grind =] theorem originShiftedMatrix_translateConfig {d n : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    originShiftedMatrix (translateConfig v X) = originShiftedMatrix X := by
  ext r i; simp [PiLp.sub_apply]
@[simp, grind =] theorem translateConfig_originShiftedMatrix {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    translateConfig (X 0) (configOfMatrix (originShiftedMatrix X)) = X := by
  ext k r; exact Fin.cases (by simp) (fun i ↦ by simp [PiLp.add_apply, PiLp.sub_apply]) k

/-- The integer linear combination `P *ᵥ w` of the columns of `P`, viewed in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intColSpanVec {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Matrix.mulVec P (fun i ↦ (w i : ℝ)))

theorem intColSpanVec_def {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℤ) :
    intColSpanVec P w = WithLp.toLp 2 (Matrix.mulVec P (fun i ↦ (w i : ℝ))) := by rfl
@[simp, grind =] theorem intColSpanVec_apply {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (w : Fin n → ℤ) (r : Fin d) : intColSpanVec P w r = ∑ i : Fin n, P r i * (w i : ℝ) := by
  simp [intColSpanVec, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
theorem intColSpanVec_zero {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    intColSpanVec P 0 = 0 := by ext r; simp
theorem intColSpanVec_add {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (w₁ w₂ : Fin n → ℤ) :
    intColSpanVec P (w₁ + w₂) = intColSpanVec P w₁ + intColSpanVec P w₂ := by
  ext r; simp only [intColSpanVec_apply, PiLp.add_apply, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib]
theorem intColSpanVec_neg {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℤ) :
    intColSpanVec P (-w) = -intColSpanVec P w := by ext r; simp [Finset.sum_neg_distrib]
theorem intColSpanVec_sub {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (w₁ w₂ : Fin n → ℤ) :
    intColSpanVec P (w₁ - w₂) = intColSpanVec P w₁ - intColSpanVec P w₂ := by
  rw [sub_eq_add_neg, intColSpanVec_add, intColSpanVec_neg, ← sub_eq_add_neg]

private lemma piLp_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => simp [Finset.sum_insert ha, ih]

theorem intColSpanVec_single {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) (c : ℤ) :
    intColSpanVec P (Pi.single i c) = c • configOfMatrix P i.succ := by
  ext r; rw [intColSpanVec_apply, Finset.sum_eq_single i]
  · rw [PiLp.smul_apply, configOfMatrix_succ_apply, zsmul_eq_mul, mul_comm]; simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

theorem intColSpanVec_eq_sum {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℤ) :
    intColSpanVec P w = ∑ i : Fin n, w i • configOfMatrix P i.succ := by
  ext r; rw [intColSpanVec_apply, piLp_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, configOfMatrix_succ_apply, zsmul_eq_mul, mul_comm]

/-! ### Legal jumps, move lists, and stationary vs. general reachability -/

/-- Perform the jump of piece `i` over piece `j`, moving `X i` to `2 • X j - X i` while keeping
all other pieces fixed. -/
noncomputable def jumpMove {d N : ℕ} (i j : Fin N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin N → EuclideanSpace ℝ (Fin d) :=
  Function.update X i (2 • X j - X i)

theorem jumpMove_def {d N : ℕ} (i j : Fin N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    jumpMove i j X = Function.update X i (2 • X j - X i) := by rfl
@[simp, grind =] theorem jumpMove_self {d N : ℕ} (i j : Fin N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : jumpMove i j X i = 2 • X j - X i := by
  simp [jumpMove]
theorem jumpMove_of_ne {d N : ℕ} {i j k : Fin N} (hk : k ≠ i)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : jumpMove i j X k = X k := by simp [jumpMove, hk]
@[simp] theorem jumpMove_diag {d N : ℕ} (i : Fin N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    jumpMove i i X = X := by
  ext k r; by_cases hk : k = i
  · subst hk; simp [two_smul]
  · simp [jumpMove_of_ne hk]
@[simp] theorem jumpMove_jumpMove_self {d N : ℕ} (i j : Fin N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : jumpMove i j (jumpMove i j X) = X := by
  ext k r; by_cases hk : k = i
  · subst hk; by_cases hij : j = k
    · subst hij; simp [two_smul]
    · simp only [jumpMove_self, jumpMove_of_ne hij, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul]
      ring
  · simp [jumpMove_of_ne hk]
theorem jumpMove_translateConfig {d N : ℕ} (i j : Fin N) (v : EuclideanSpace ℝ (Fin d))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    jumpMove i j (translateConfig v X) = translateConfig v (jumpMove i j X) := by
  ext k r; by_cases hk : k = i
  · subst hk; simp only [jumpMove_self, translateConfig_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, nsmul_eq_mul]; ring
  · simp [jumpMove_of_ne hk]
theorem jumpMove_comp_linearMap {d d' N : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d'))
    (i j : Fin N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    jumpMove i j (T ∘ X) = T ∘ jumpMove i j X := by
  funext k; by_cases hk : k = i
  · subst hk; simp only [jumpMove_self, Function.comp_apply, map_sub, two_smul, map_add]
  · simp [jumpMove_of_ne hk]
theorem jumpMove_perm {d N : ℕ} (π : Equiv.Perm (Fin N)) (i j : Fin N)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    jumpMove i j (X ∘ π) = jumpMove (π i) (π j) X ∘ π := by
  funext k; by_cases hk : k = i
  · subst hk; simp
  · simp [jumpMove_of_ne hk, jumpMove_of_ne (π.injective.ne hk)]

/-- Execute a finite list of jumps sequentially from left to right starting at `X`. -/
noncomputable def execMoves {d N : ℕ} (moves : List (Fin N × Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → EuclideanSpace ℝ (Fin d) :=
  moves.foldl (fun Y m ↦ jumpMove m.1 m.2 Y) X

theorem execMoves_def {d N : ℕ} (moves : List (Fin N × Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves moves X = moves.foldl (fun Y m ↦ jumpMove m.1 m.2 Y) X := by rfl
@[simp] theorem execMoves_nil {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves [] X = X := by rfl
@[simp] theorem execMoves_cons {d N : ℕ} (m : Fin N × Fin N) (moves : List (Fin N × Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves (m :: moves) X = execMoves moves (jumpMove m.1 m.2 X) := by rfl
theorem execMoves_append {d N : ℕ} (moves₁ moves₂ : List (Fin N × Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves (moves₁ ++ moves₂) X = execMoves moves₂ (execMoves moves₁ X) := by
  simp [execMoves, List.foldl_append]
theorem execMoves_reverse_cancel {d N : ℕ} (moves : List (Fin N × Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves moves.reverse (execMoves moves X) = X := by
  induction moves generalizing X with
  | nil => simp
  | cons m rest ih =>
    rw [List.reverse_cons, execMoves_append,
      show execMoves (m :: rest) X = execMoves rest (jumpMove m.1 m.2 X) from rfl,
      ih, execMoves_cons, execMoves_nil, jumpMove_jumpMove_self]
theorem execMoves_translateConfig {d N : ℕ} (moves : List (Fin N × Fin N))
    (v : EuclideanSpace ℝ (Fin d)) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves moves (translateConfig v X) = translateConfig v (execMoves moves X) := by
  induction moves generalizing X with
  | nil => simp
  | cons m rest ih => simp [jumpMove_translateConfig, ih]
theorem execMoves_comp_linearMap {d d' N : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d'))
    (moves : List (Fin N × Fin N)) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves moves (T ∘ X) = T ∘ execMoves moves X := by
  induction moves generalizing X with
  | nil => simp
  | cons m rest ih => simp [jumpMove_comp_linearMap, ih]
theorem execMoves_perm {d N : ℕ} (π : Equiv.Perm (Fin N)) (moves : List (Fin N × Fin N))
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    execMoves moves (X ∘ π) = execMoves (moves.map (Prod.map π π)) X ∘ π := by
  induction moves generalizing X with
  | nil => simp
  | cons m rest ih => simp only [execMoves_cons, List.map_cons, jumpMove_perm, ih]; rfl

/-- Predicate asserting that every jump `(i, j)` in a move list satisfies `i ≠ j`. -/
def IsLegalMoveList {N : ℕ} (moves : List (Fin N × Fin N)) : Prop := ∀ m ∈ moves, m.1 ≠ m.2

theorem isLegalMoveList_def {N : ℕ} (moves : List (Fin N × Fin N)) :
    IsLegalMoveList moves = ∀ m ∈ moves, m.1 ≠ m.2 := by rfl
@[simp, grind =] theorem isLegalMoveList_iff {N : ℕ} {moves : List (Fin N × Fin N)} :
    IsLegalMoveList moves ↔ ∀ m ∈ moves, m.1 ≠ m.2 := by rfl
theorem isLegalMoveList_nil {N : ℕ} : IsLegalMoveList ([] : List (Fin N × Fin N)) := by simp
theorem isLegalMoveList_cons {N : ℕ} {m : Fin N × Fin N} {moves : List (Fin N × Fin N)} :
    IsLegalMoveList (m :: moves) ↔ m.1 ≠ m.2 ∧ IsLegalMoveList moves := by simp
theorem isLegalMoveList_append {N : ℕ} {moves₁ moves₂ : List (Fin N × Fin N)} :
    IsLegalMoveList (moves₁ ++ moves₂) ↔ IsLegalMoveList moves₁ ∧ IsLegalMoveList moves₂ := by
  simp only [isLegalMoveList_iff, List.mem_append]
  exact ⟨fun h ↦ ⟨fun m hm ↦ h m (Or.inl hm), fun m hm ↦ h m (Or.inr hm)⟩,
    fun ⟨h₁, h₂⟩ m hm ↦ hm.elim (h₁ m) (h₂ m)⟩
theorem isLegalMoveList_reverse {N : ℕ} {moves : List (Fin N × Fin N)} :
    IsLegalMoveList moves.reverse ↔ IsLegalMoveList moves := by simp [isLegalMoveList_iff]

/-- Single legal jump relation on configurations of `N` pieces in `EuclideanSpace ℝ (Fin d)`. -/
def IsLegalStep {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ i j : Fin N, i ≠ j ∧ Y = jumpMove i j X

theorem isLegalStep_def {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLegalStep X Y = ∃ i j : Fin N, i ≠ j ∧ Y = jumpMove i j X := by rfl
@[simp, grind =] theorem isLegalStep_iff {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsLegalStep X Y ↔ ∃ i j : Fin N, i ≠ j ∧ Y = jumpMove i j X := by rfl
theorem IsLegalStep.symm {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsLegalStep X Y) : IsLegalStep Y X := by
  rcases h with ⟨i, j, hij, rfl⟩; exact ⟨i, j, hij, (jumpMove_jumpMove_self i j X).symm⟩

/-- Reachability of configuration `Y` from `X` via a finite sequence of legal jumps. -/
def Reachable {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  Relation.ReflTransGen IsLegalStep X Y

theorem reachable_def {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    Reachable X Y = Relation.ReflTransGen IsLegalStep X Y := by rfl

/-- Bounded-length reachability in at most `k` legal jumps. -/
def ReachableWithin {d N : ℕ} (k : ℕ) (X Y : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ moves : List (Fin N × Fin N), IsLegalMoveList moves ∧ moves.length ≤ k ∧ execMoves moves X = Y

theorem reachableWithin_def {d N : ℕ} (k : ℕ) (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    ReachableWithin k X Y = ∃ moves : List (Fin N × Fin N),
      IsLegalMoveList moves ∧ moves.length ≤ k ∧ execMoves moves X = Y := by rfl
@[simp, grind =] theorem reachableWithin_iff {d N : ℕ} {k : ℕ}
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} : ReachableWithin k X Y ↔
      ∃ moves : List (Fin N × Fin N),
        IsLegalMoveList moves ∧ moves.length ≤ k ∧ execMoves moves X = Y := by rfl

theorem Reachable.refl {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) : Reachable X X :=
  Relation.ReflTransGen.refl
theorem Reachable.trans {d N : ℕ} {X Y Z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hXY : Reachable X Y) (hYZ : Reachable Y Z) : Reachable X Z :=
  Relation.ReflTransGen.trans hXY hYZ
theorem Reachable.symm {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)}
    (hXY : Reachable X Y) : Reachable Y X := by
  induction hXY using Relation.ReflTransGen.head_induction_on with
  | refl => exact Reachable.refl _
  | head h _ ih => exact ih.trans (Relation.ReflTransGen.single h.symm)

theorem reachable_iff_exists_execMoves {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)} :
    Reachable X Y ↔
      ∃ moves : List (Fin N × Fin N), IsLegalMoveList moves ∧ execMoves moves X = Y := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨[], isLegalMoveList_nil, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨moves, hmoves, rfl⟩; rcases hstep with ⟨i, j, hij, rfl⟩
      exact ⟨moves ++ [(i, j)], isLegalMoveList_append.mpr
        ⟨hmoves, by simp [isLegalMoveList_iff, hij]⟩, by simp [execMoves_append]⟩
  · rintro ⟨moves, hmoves, rfl⟩; induction moves generalizing X with
    | nil => exact Reachable.refl _
    | cons m rest ih =>
      rcases isLegalMoveList_cons.mp hmoves with ⟨hm, hrest⟩
      exact Relation.ReflTransGen.head ⟨m.1, m.2, hm, rfl⟩ (ih hrest)

theorem reachable_iff_exists_reachableWithin {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)} :
    Reachable X Y ↔ ∃ k : ℕ, ReachableWithin k X Y := by
  rw [reachable_iff_exists_execMoves]
  exact ⟨fun ⟨m, hm, hY⟩ ↦ ⟨m.length, m, hm, le_rfl, hY⟩, fun ⟨_, m, hm, _, hY⟩ ↦ ⟨m, hm, hY⟩⟩

theorem Reachable.translateConfig {d N : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} (h : Reachable X Y) :
    Reachable (translateConfig v X) (translateConfig v Y) := by
  rcases reachable_iff_exists_execMoves.mp h with ⟨moves, hmoves, rfl⟩
  exact reachable_iff_exists_execMoves.mpr ⟨moves, hmoves, execMoves_translateConfig moves v X⟩

theorem Reachable.comp_linearMap {d d' N : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d'))
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} (h : Reachable X Y) :
    Reachable (T ∘ X) (T ∘ Y) := by
  rcases reachable_iff_exists_execMoves.mp h with ⟨moves, hmoves, rfl⟩
  exact reachable_iff_exists_execMoves.mpr ⟨moves, hmoves, execMoves_comp_linearMap T moves X⟩

theorem Reachable.perm {d N : ℕ} (π : Equiv.Perm (Fin N))
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} (h : Reachable X Y) :
    Reachable (X ∘ π) (Y ∘ π) := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨i, j, hij, rfl⟩
    refine ih.trans (Relation.ReflTransGen.single
      ⟨π.symm i, π.symm j, π.symm.injective.ne hij, ?_⟩)
    rw [jumpMove_perm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Single legal jump keeping piece `0` stationary: only ordinary pieces `i.succ` may jump. -/
def IsStationaryStep {d n : ℕ} (X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (i : Fin n) (j : Fin (n + 1)), i.succ ≠ j ∧ Y = jumpMove i.succ j X

theorem isStationaryStep_def {d n : ℕ} (X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    IsStationaryStep X Y =
      ∃ (i : Fin n) (j : Fin (n + 1)), i.succ ≠ j ∧ Y = jumpMove i.succ j X := by rfl
@[simp, grind =] theorem isStationaryStep_iff {d n : ℕ}
    {X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} : IsStationaryStep X Y ↔
      ∃ (i : Fin n) (j : Fin (n + 1)), i.succ ≠ j ∧ Y = jumpMove i.succ j X := by rfl
theorem IsStationaryStep.isLegalStep {d n : ℕ} {X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (h : IsStationaryStep X Y) : IsLegalStep X Y := by
  rcases h with ⟨i, j, hij, rfl⟩; exact ⟨i.succ, j, hij, rfl⟩
theorem IsStationaryStep.symm {d n : ℕ} {X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (h : IsStationaryStep X Y) : IsStationaryStep Y X := by
  rcases h with ⟨i, j, hij, rfl⟩; exact ⟨i, j, hij, (jumpMove_jumpMove_self i.succ j X).symm⟩

/-- Reachability from `X` to `Y` using only legal jumps that leave piece `0` stationary. -/
def ReachableStationary {d n : ℕ} (X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Relation.ReflTransGen IsStationaryStep X Y

theorem reachableStationary_def {d n : ℕ} (X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ReachableStationary X Y = Relation.ReflTransGen IsStationaryStep X Y := by rfl
theorem ReachableStationary.refl {d n : ℕ} (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ReachableStationary X X := Relation.ReflTransGen.refl
theorem ReachableStationary.trans {d n : ℕ} {X Y Z : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hXY : ReachableStationary X Y) (hYZ : ReachableStationary Y Z) : ReachableStationary X Z :=
  Relation.ReflTransGen.trans hXY hYZ
theorem ReachableStationary.symm {d n : ℕ} {X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hXY : ReachableStationary X Y) : ReachableStationary Y X := by
  induction hXY using Relation.ReflTransGen.head_induction_on with
  | refl => exact ReachableStationary.refl _
  | head h _ ih => exact ih.trans (Relation.ReflTransGen.single h.symm)
theorem ReachableStationary.reachable {d n : ℕ} {X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (h : ReachableStationary X Y) : Reachable X Y := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hs ih => exact ih.trans (Relation.ReflTransGen.single hs.isLegalStep)
theorem ReachableStationary.zero_eq {d n : ℕ} {X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (h : ReachableStationary X Y) : Y 0 = X 0 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨i, _, _, rfl⟩; rwa [jumpMove_of_ne (Fin.succ_ne_zero i).symm]
theorem ReachableStationary.translateConfig {d n : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {X Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (h : ReachableStationary X Y) :
    ReachableStationary (translateConfig v X) (translateConfig v Y) := by
  induction h with
  | refl => exact ReachableStationary.refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨i, j, hij, rfl⟩
    exact ih.trans (Relation.ReflTransGen.single
      ⟨i, j, hij, (jumpMove_translateConfig i.succ j v _).symm⟩)

/-- A stationary jump of ordinary piece `i.succ` over piece `j` corresponds on configuration
matrices to right multiplication by `(elementaryInvolution i j).map (Int.castRingHom ℝ)`. -/
theorem jumpMove_succ_configOfMatrix {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    {i : Fin n} {j : Fin (n + 1)} (h : i.succ ≠ j) :
    jumpMove i.succ j (configOfMatrix P) =
      configOfMatrix (P * (elementaryInvolution i j).map (Int.castRingHom ℝ)) := by
  ext k r; refine Fin.cases (by simp [jumpMove_of_ne (Fin.succ_ne_zero i).symm]) (fun l ↦ ?_) k
  rw [configOfMatrix_succ_apply]; by_cases hli : l = i
  · subst hli; rw [jumpMove_self, mul_map_elementaryInvolution_apply_self P h r]
    simp only [PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul, configOfMatrix_succ_apply]
    exact Fin.cases (by simp) (fun m ↦ by simp) j
  · rw [jumpMove_of_ne (Fin.succ_injective n |>.ne hli),
      mul_map_elementaryInvolution_apply_of_ne P i j r hli, configOfMatrix_succ_apply]

/-- Configurations reachable from `configOfMatrix P` while keeping piece `0` stationary are
precisely `configOfMatrix (P * A.map (Int.castRingHom ℝ))` for
`A ∈ elementaryInvolutionMonoid n`. -/
theorem reachableStationary_iff_exists_elementaryInvolutionMonoid {d n : ℕ}
    (P : Matrix (Fin d) (Fin n) ℝ) (Q : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ReachableStationary (configOfMatrix P) Q ↔
      ∃ A ∈ elementaryInvolutionMonoid n,
        Q = configOfMatrix (P * A.map (Int.castRingHom ℝ)) := by
  constructor
  · intro h; induction h with
    | refl =>
      refine ⟨1, (elementaryInvolutionMonoid n).one_mem, ?_⟩
      have hmap : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)) = 1 := by
        ext r c; simp [Matrix.one_apply]
      rw [hmap, Matrix.mul_one]
    | tail _ hstep ih =>
      rcases ih with ⟨A, hA, rfl⟩; rcases hstep with ⟨i, j, hij, rfl⟩
      refine ⟨A * elementaryInvolution i j, (elementaryInvolutionMonoid n).mul_mem hA
        (elementaryInvolution_mem_elementaryInvolutionMonoid hij), ?_⟩
      rw [jumpMove_succ_configOfMatrix _ hij, Matrix.mul_assoc]; congr 1
      change P * (RingHom.mapMatrix (Int.castRingHom ℝ) A *
          RingHom.mapMatrix (Int.castRingHom ℝ) (elementaryInvolution i j)) =
        P * RingHom.mapMatrix (Int.castRingHom ℝ) (A * elementaryInvolution i j)
      rw [map_mul]
  · rintro ⟨A, hA, rfl⟩
    rcases mem_elementaryInvolutionMonoid_iff_exists_list.mp hA with ⟨L, hL, rfl⟩; clear hA
    induction L generalizing P with
    | nil => simp [ReachableStationary.refl]
    | cons E L' ih =>
      rcases mem_elementaryInvolutions_iff.mp (hL E List.mem_cons_self) with ⟨i, j, hij, rfl⟩
      have hstep : IsStationaryStep (configOfMatrix P)
          (configOfMatrix (P * (elementaryInvolution i j).map (Int.castRingHom ℝ))) :=
        ⟨i, j, hij, (jumpMove_succ_configOfMatrix P hij).symm⟩
      have hrest := ih (P * (elementaryInvolution i j).map (Int.castRingHom ℝ))
        (fun F hF ↦ hL F (List.mem_cons_of_mem _ hF))
      have heq : configOfMatrix (P * (elementaryInvolution i j * L'.prod).map
          (Int.castRingHom ℝ)) =
          configOfMatrix ((P * (elementaryInvolution i j).map (Int.castRingHom ℝ)) *
            L'.prod.map (Int.castRingHom ℝ)) := by
        congr 1
        change P * RingHom.mapMatrix (Int.castRingHom ℝ)
          (elementaryInvolution i j * L'.prod) = _
        rw [map_mul, Matrix.mul_assoc]; rfl
      rw [List.prod_cons, heq]; exact Relation.ReflTransGen.head hstep hrest

/-! ### Explicit $2n$-jump translation sequence and unrestricted reachability -/

private def stationaryTranslatePart (n : ℕ) (a : Fin n) : List (Fin (n + 1) × Fin (n + 1)) :=
  ((List.finRange n).filter fun b ↦ decide (b ≠ a)).map (fun b ↦ (b.succ, a.succ)) ++
    (List.finRange n).map (fun b ↦ (b.succ, 0))

/-- Explicit $2n$-jump move sequence associated to ordinary piece `a : Fin n`: first piece `0`
jumps over `a.succ`, then each ordinary piece `b.succ` (`b ≠ a`) jumps over `a.succ`, and finally
every ordinary piece `b.succ` jumps over `0`. Executing it translates the entire configuration by
`2 • (X a.succ - X 0)`. -/
def specialTranslateMoves (n : ℕ) (a : Fin n) : List (Fin (n + 1) × Fin (n + 1)) :=
  (0, a.succ) :: stationaryTranslatePart n a

theorem specialTranslateMoves_def (n : ℕ) (a : Fin n) :
    specialTranslateMoves n a =
      ((0, a.succ) ::
        ((List.finRange n).filter fun b ↦ decide (b ≠ a)).map (fun b ↦ (b.succ, a.succ))) ++
        (List.finRange n).map (fun b ↦ (b.succ, 0)) := by rfl

private lemma length_filter_ne_of_nodup_mem {α : Type*} [DecidableEq α]
    {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    (l.filter fun x ↦ decide (x ≠ a)).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons x l' ih =>
    rw [List.nodup_cons] at hl; rcases hl with ⟨hx, hl'⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hfilt : l'.filter (fun y ↦ decide (y ≠ a)) = l' :=
        List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (fun h ↦ hx (h ▸ hy))
      rw [List.filter_cons, decide_eq_false (not_not.mpr rfl), ite_eq_right Bool.false_ne_true,
        hfilt, List.length_cons]
    · have hne : x ≠ a := fun h ↦ hx (h ▸ ha')
      rw [List.filter_cons, decide_eq_true hne, ite_eq_left rfl, List.length_cons,
        List.length_cons, ih hl' ha']

theorem length_specialTranslateMoves (n : ℕ) (a : Fin n) :
    (specialTranslateMoves n a).length = 2 * n := by
  have hn : 0 < n := Fin.pos a
  have hfilt : ((List.finRange n).filter fun b ↦ decide (b ≠ a)).length + 1 = n := by
    simpa [List.length_finRange] using
      length_filter_ne_of_nodup_mem (List.nodup_finRange n) (List.mem_finRange a)
  simp only [specialTranslateMoves, stationaryTranslatePart, List.length_cons, List.length_append,
    List.length_map, List.length_finRange]; omega

private lemma isLegalMoveList_stationaryTranslatePart (n : ℕ) (a : Fin n) :
    IsLegalMoveList (stationaryTranslatePart n a) := by
  rw [isLegalMoveList_iff]; intro m hm
  simp only [stationaryTranslatePart, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq] at hm
  rcases hm with ⟨b, hba, rfl⟩ | ⟨b, rfl⟩
  · exact Fin.succ_injective n |>.ne hba
  · exact Fin.succ_ne_zero b

theorem isLegalMoveList_specialTranslateMoves (n : ℕ) (a : Fin n) :
    IsLegalMoveList (specialTranslateMoves n a) := by
  rw [specialTranslateMoves, isLegalMoveList_cons]
  exact ⟨(Fin.succ_ne_zero a).symm, isLegalMoveList_stationaryTranslatePart n a⟩

private lemma execMoves_map_jumpMove_const {d n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (q : Fin (n + 1)) (hq : ∀ b ∈ l, b.succ ≠ q)
    (Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (n + 1)) :
    execMoves (l.map fun b ↦ (b.succ, q)) Y k =
      if ∃ b ∈ l, b.succ = k then 2 • Y q - Y k else Y k := by
  classical
  induction l generalizing Y with
  | nil => simp
  | cons b l' ih =>
    rw [List.nodup_cons] at hl; rcases hl with ⟨hb, hl'⟩
    have hbq : b.succ ≠ q := hq b List.mem_cons_self
    have hq' : ∀ c ∈ l', c.succ ≠ q := fun c hc ↦ hq c (List.mem_cons_of_mem b hc)
    rw [List.map_cons, execMoves_cons, ih hl' hq' (jumpMove b.succ q Y), jumpMove_of_ne hbq.symm]
    by_cases hk : k = b.succ
    · subst hk
      have hnot : ¬∃ c ∈ l', c.succ = b.succ := fun ⟨c, hc, heq⟩ ↦
        hb (Fin.succ_injective n heq ▸ hc)
      rw [ite_eq_right hnot, jumpMove_self, ite_eq_left ⟨b, List.mem_cons_self, rfl⟩]
    · rw [jumpMove_of_ne hk]; by_cases hex : ∃ c ∈ l', c.succ = k
      · rcases hex with ⟨c, hc, rfl⟩
        rw [ite_eq_left ⟨c, hc, rfl⟩, ite_eq_left ⟨c, List.mem_cons_of_mem b hc, rfl⟩]
      · have hex' : ¬∃ c ∈ b :: l', c.succ = k := fun ⟨c, hc, hce⟩ ↦
          (List.mem_cons.mp hc).elim (fun hcb ↦ hk (hcb ▸ hce.symm)) fun hc' ↦ hex ⟨c, hc', hce⟩
        rw [ite_eq_right hex, ite_eq_right hex']

theorem execMoves_specialTranslateMoves {d n : ℕ} (a : Fin n)
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    execMoves (specialTranslateMoves n a) X = translateConfig (2 • (X a.succ - X 0)) X := by
  classical
  let Y₀ := jumpMove (0 : Fin (n + 1)) a.succ X
  let l₁ : List (Fin n) := (List.finRange n).filter fun b ↦ decide (b ≠ a)
  let Y₁ := execMoves (l₁.map fun b ↦ (b.succ, a.succ)) Y₀
  let l₂ : List (Fin n) := List.finRange n
  have hl₁_nodup : l₁.Nodup := (List.nodup_finRange n).filter _
  have hl₁_ne : ∀ b ∈ l₁, b.succ ≠ a.succ := fun b hb ↦ by
    simp only [l₁, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hb
    exact Fin.succ_injective n |>.ne hb
  have hY₀_zero : Y₀ 0 = 2 • X a.succ - X 0 := jumpMove_self 0 a.succ X
  have hY₀_succ : ∀ b : Fin n, Y₀ b.succ = X b.succ :=
    fun b ↦ jumpMove_of_ne (Fin.succ_ne_zero b) X
  have hY₁_zero : Y₁ 0 = 2 • X a.succ - X 0 := by
    have he := execMoves_map_jumpMove_const l₁ hl₁_nodup a.succ hl₁_ne Y₀ 0
    rw [ite_eq_right (fun ⟨b, _, heq⟩ ↦ Fin.succ_ne_zero b heq), hY₀_zero] at he; exact he
  have hY₁_succ : ∀ b : Fin n, Y₁ b.succ = 2 • X a.succ - X b.succ := fun b ↦ by
    have he := execMoves_map_jumpMove_const l₁ hl₁_nodup a.succ hl₁_ne Y₀ b.succ
    by_cases hba : b = a
    · subst hba
      have hnot : ¬∃ c ∈ l₁, c.succ = b.succ := fun ⟨c, hc, heq⟩ ↦ by
        simp only [l₁, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc
        exact hc (Fin.succ_injective n heq)
      rw [ite_eq_right hnot, hY₀_succ] at he; dsimp [Y₁]; rw [he]; ext r
      simp only [PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul]; ring
    · rw [ite_eq_left ⟨b, by simp [l₁, hba], rfl⟩, hY₀_succ, hY₀_succ] at he; exact he
  rw [specialTranslateMoves, execMoves_cons, stationaryTranslatePart, execMoves_append]
  ext k r; refine Fin.cases ?_ (fun b ↦ ?_) k
  · have he := execMoves_map_jumpMove_const l₂ (List.nodup_finRange n) 0
      (fun b _ ↦ Fin.succ_ne_zero b) Y₁ 0
    rw [ite_eq_right (fun ⟨c, _, heq⟩ ↦ Fin.succ_ne_zero c heq), hY₁_zero] at he; rw [he]
    simp only [translateConfig_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul]
    ring
  · have he := execMoves_map_jumpMove_const l₂ (List.nodup_finRange n) 0
      (fun b _ ↦ Fin.succ_ne_zero b) Y₁ b.succ
    rw [ite_eq_left ⟨b, List.mem_finRange b, rfl⟩, hY₁_zero, hY₁_succ b] at he; rw [he]
    simp only [translateConfig_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul]
    ring

private lemma reachableStationary_stationaryTranslatePart {d n : ℕ} (a : Fin n)
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ReachableStationary X (execMoves (stationaryTranslatePart n a) X) := by
  have hgen : ∀ (moves : List (Fin (n + 1) × Fin (n + 1)))
      (hm : ∀ m ∈ moves, (∃ b : Fin n, m.1 = b.succ) ∧ m.1 ≠ m.2)
      (Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)), ReachableStationary Y (execMoves moves Y) := by
    intro moves; induction moves with
    | nil => intro _ Y; exact ReachableStationary.refl Y
    | cons m rest ih =>
      intro hm Y; rcases hm m List.mem_cons_self with ⟨⟨b, hb⟩, hne⟩
      exact Relation.ReflTransGen.head ⟨b, m.2, hb ▸ hne, by rw [hb]⟩
        (ih (fun m' hm' ↦ hm m' (List.mem_cons_of_mem m hm')) (jumpMove m.1 m.2 Y))
  refine hgen (stationaryTranslatePart n a) (fun m hm ↦ ⟨?_,
    isLegalMoveList_iff.mp (isLegalMoveList_stationaryTranslatePart n a) m hm⟩) X
  simp only [stationaryTranslatePart, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨b, _, rfl⟩ | ⟨b, _, rfl⟩ <;> exact ⟨b, rfl⟩

private lemma reachable_exists_translateConfig_reachableStationary_aux {d n : ℕ}
    (moves : List (Fin (n + 1) × Fin (n + 1))) (hmoves : IsLegalMoveList moves)
    (X₀ : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ X v, ReachableStationary X₀ X ∧ execMoves moves X₀ = translateConfig v X := by
  induction moves generalizing X₀ with
  | nil => exact ⟨X₀, 0, ReachableStationary.refl X₀, by simp⟩
  | cons m rest ih =>
    rcases m with ⟨i, j⟩
    rcases isLegalMoveList_cons.mp hmoves with ⟨hm, hrest⟩
    dsimp at hm
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨a, rfl⟩
      · exact absurd rfl hm
      · let Z₀ := execMoves (stationaryTranslatePart n a) X₀
        let v₀ := 2 • ((jumpMove 0 a.succ X₀) a.succ - (jumpMove 0 a.succ X₀) 0)
        have hZ₀ : Z₀ = translateConfig v₀ (jumpMove 0 a.succ X₀) := by
          have h1 := execMoves_specialTranslateMoves a (jumpMove 0 a.succ X₀)
          have h2 : execMoves (specialTranslateMoves n a) (jumpMove 0 a.succ X₀) = Z₀ := by
            rw [specialTranslateMoves, execMoves_cons, jumpMove_jumpMove_self]
          exact h2.symm.trans h1
        have hjump : jumpMove 0 a.succ X₀ = translateConfig (-v₀) Z₀ := by
          rw [hZ₀, translateConfig_translateConfig, add_neg_cancel, translateConfig_zero]
        rcases ih hrest Z₀ with ⟨X, v₁, hstat₁, hrec⟩
        refine ⟨X, v₁ - v₀, (reachableStationary_stationaryTranslatePart a X₀).trans hstat₁, ?_⟩
        rw [execMoves_cons, hjump, execMoves_translateConfig, hrec, translateConfig_translateConfig,
          sub_eq_add_neg]
    · rcases ih hrest (jumpMove a.succ j X₀) with ⟨X, v, hstat, hrec⟩
      exact ⟨X, v, Relation.ReflTransGen.head ⟨a, j, hm, rfl⟩ hstat, hrec⟩

/-- Every configuration reachable from `configOfMatrix P` is a translate of a configuration
reachable while keeping piece `0` stationary. -/
theorem reachable_exists_translateConfig_reachableStationary {d n : ℕ}
    {P : Matrix (Fin d) (Fin n) ℝ} {Q : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (h : Reachable (configOfMatrix P) Q) :
    ∃ X v, ReachableStationary (configOfMatrix P) X ∧ Q = translateConfig v X := by
  rcases reachable_iff_exists_execMoves.mp h with ⟨moves, hmoves, rfl⟩
  exact reachable_exists_translateConfig_reachableStationary_aux moves hmoves (configOfMatrix P)

private lemma reachable_translateConfig_intColSpanVec_single {d n : ℕ}
    (P : Matrix (Fin d) (Fin n) ℝ) (a : Fin n) (z : ℤ) :
    Reachable (configOfMatrix P)
      (translateConfig (2 • (z • configOfMatrix P a.succ)) (configOfMatrix P)) := by
  have hunit : Reachable (configOfMatrix P)
      (translateConfig (2 • configOfMatrix P a.succ) (configOfMatrix P)) := by
    refine reachable_iff_exists_execMoves.mpr ⟨specialTranslateMoves n a,
      isLegalMoveList_specialTranslateMoves n a, ?_⟩
    rw [execMoves_specialTranslateMoves]; simp
  have hneg : Reachable (configOfMatrix P)
      (translateConfig (-(2 • configOfMatrix P a.succ)) (configOfMatrix P)) := by
    have hsym := hunit.symm.translateConfig (-(2 • configOfMatrix P a.succ))
    rwa [translateConfig_translateConfig, add_neg_cancel, translateConfig_zero] at hsym
  have hnat : ∀ (k : ℕ) (u : EuclideanSpace ℝ (Fin d)),
      Reachable (configOfMatrix P) (translateConfig u (configOfMatrix P)) →
      Reachable (configOfMatrix P) (translateConfig ((k : ℤ) • u) (configOfMatrix P)) := by
    intro k u hu; induction k with
    | zero => simpa using Reachable.refl (configOfMatrix P)
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, ← translateConfig_translateConfig]
      exact hu.trans (ih.translateConfig u)
  have htwo : 2 • (z • configOfMatrix P a.succ) = z • (2 • configOfMatrix P a.succ) := by
    rw [two_smul, two_smul, zsmul_add]
  rw [htwo]; rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · exact hnat k _ hunit
  · rw [neg_zsmul, ← zsmul_neg]; exact hnat k _ hneg

private lemma reachable_translateConfig_intColSpanVec {d n : ℕ}
    (P : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℤ) :
    Reachable (configOfMatrix P)
      (translateConfig (2 • intColSpanVec P w) (configOfMatrix P)) := by
  rw [intColSpanVec_eq_sum]
  suffices ∀ s : Finset (Fin n), Reachable (configOfMatrix P)
      (translateConfig (2 • ∑ i ∈ s, w i • configOfMatrix P i.succ) (configOfMatrix P)) from
    this Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, smul_zero, translateConfig_zero]; exact Reachable.refl _
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, smul_add, add_comm (2 • (w a • configOfMatrix P a.succ)),
      ← translateConfig_translateConfig]
    exact (reachable_translateConfig_intColSpanVec_single P a (w a)).trans (ih.translateConfig _)

private lemma mem_intColSpan_and_zero_even_of_reachable {d n : ℕ}
    {P : Matrix (Fin d) (Fin n) ℝ} {Y : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (h : Reachable (configOfMatrix P) Y) :
    (∀ k : Fin (n + 1), ∃ w : Fin n → ℤ, Y k = intColSpanVec P w) ∧
      ∃ w₀ : Fin n → ℤ, Y 0 = 2 • intColSpanVec P w₀ := by
  induction h with
  | refl =>
    exact ⟨fun k ↦ Fin.cases ⟨0, by simp [intColSpanVec_zero]⟩
      (fun i ↦ ⟨Pi.single i 1, by rw [intColSpanVec_single, one_zsmul]⟩) k,
      0, by simp [intColSpanVec_zero]⟩
  | tail _ hstep ih =>
    rcases ih with ⟨hcols, ⟨w₀, hzero⟩⟩; rcases hstep with ⟨i, j, _, rfl⟩
    rcases hcols j with ⟨wj, hj⟩; rcases hcols i with ⟨wi, hi⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk; exact ⟨wj + wj - wi, by rw [jumpMove_self, hj, hi, intColSpanVec_sub,
          intColSpanVec_add, two_smul]⟩
      · rw [jumpMove_of_ne hk]; exact hcols k
    · by_cases h0 : (0 : Fin (n + 1)) = i
      · rw [← h0, jumpMove_self, hj, hzero, ← smul_sub, ← intColSpanVec_sub]
        exact ⟨wj - w₀, rfl⟩
      · rw [jumpMove_of_ne h0, hzero]; exact ⟨w₀, rfl⟩

/-- Given a configuration `X` reachable from `configOfMatrix P` with piece `0` stationary,
`translateConfig v X` is reachable from `configOfMatrix P` iff `v = 2 • intColSpanVec P w`
for some integer vector `w : Fin n → ℤ`. -/
theorem reachable_translateConfig_iff_exists_intColSpanVec {d n : ℕ}
    {P : Matrix (Fin d) (Fin n) ℝ} {X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (hX : ReachableStationary (configOfMatrix P) X) (v : EuclideanSpace ℝ (Fin d)) :
    Reachable (configOfMatrix P) (translateConfig v X) ↔
      ∃ w : Fin n → ℤ, v = 2 • intColSpanVec P w := by
  constructor
  · intro h; rcases (mem_intColSpan_and_zero_even_of_reachable h).2 with ⟨w, hw⟩
    have hX0 : X 0 = 0 := by rw [hX.zero_eq, configOfMatrix_zero]
    rw [translateConfig_apply, hX0, zero_add] at hw; exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact (reachable_translateConfig_intColSpanVec P w).trans
      (hX.reachable.translateConfig (2 • intColSpanVec P w))

/-- Complete linear-algebraic characterization of all configurations reachable from
`configOfMatrix P` by arbitrary sequences of legal jumps. -/
theorem reachable_configOfMatrix_iff {d n : ℕ}
    (P : Matrix (Fin d) (Fin n) ℝ) (Q : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Reachable (configOfMatrix P) Q ↔
      ∃ A ∈ elementaryInvolutionMonoid n, ∃ w : Fin n → ℤ,
        Q = translateConfig (2 • intColSpanVec P w)
          (configOfMatrix (P * A.map (Int.castRingHom ℝ))) := by
  constructor
  · intro h
    rcases reachable_exists_translateConfig_reachableStationary h with ⟨X, v, hX, rfl⟩
    rcases (reachable_translateConfig_iff_exists_intColSpanVec hX v).mp h with ⟨w, rfl⟩
    rcases (reachableStationary_iff_exists_elementaryInvolutionMonoid P X).mp hX with ⟨A, hA, rfl⟩
    exact ⟨A, hA, w, rfl⟩
  · rintro ⟨A, hA, w, rfl⟩
    exact (reachable_translateConfig_iff_exists_intColSpanVec
      ((reachableStationary_iff_exists_elementaryInvolutionMonoid P _).mpr
        ⟨A, hA, rfl⟩) _).mpr ⟨w, rfl⟩

/-! ### Orthogonal action, similarity, and unimodular criterion -/

/-- Left multiplication of a vector `x : EuclideanSpace ℝ (Fin d)` by a matrix
`S : Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def orthogonalMulVec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Matrix.mulVec S (WithLp.ofLp x))

theorem orthogonalMulVec_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVec S x = WithLp.toLp 2 (Matrix.mulVec S (WithLp.ofLp x)) := by rfl
@[simp, grind =] theorem orthogonalMulVec_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    orthogonalMulVec S x r = ∑ j : Fin d, S r j * x j := by rfl
theorem orthogonalMulVec_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    orthogonalMulVec S 0 = 0 := by ext r; simp
theorem orthogonalMulVec_add {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVec S (x + y) = orthogonalMulVec S x + orthogonalMulVec S y := by
  ext r; simp only [orthogonalMulVec_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
theorem orthogonalMulVec_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVec S (-x) = -orthogonalMulVec S x := by ext r; simp [Finset.sum_neg_distrib]
theorem orthogonalMulVec_sub {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVec S (x - y) = orthogonalMulVec S x - orthogonalMulVec S y := by
  rw [sub_eq_add_neg, orthogonalMulVec_add, orthogonalMulVec_neg, ← sub_eq_add_neg]
theorem orthogonalMulVec_smul {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVec S (c • x) = c • orthogonalMulVec S x := by
  ext r; simp only [orthogonalMulVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- `orthogonalMulVec S` bundled as an `ℝ`-linear map on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def orthogonalMulVecLinearMap {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := orthogonalMulVec S; map_add' := orthogonalMulVec_add S
  map_smul' := orthogonalMulVec_smul S

@[simp] theorem orthogonalMulVecLinearMap_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVecLinearMap S x = orthogonalMulVec S x := by rfl
@[simp] theorem orthogonalMulVec_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVec 1 x = x := by
  ext r; rw [orthogonalMulVec_apply, Finset.sum_eq_single r]
  · simp
  · intro j _ hj; simp [hj.symm]
  · exact fun h ↦ absurd (Finset.mem_univ r) h
theorem orthogonalMulVec_mul {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthogonalMulVec (S₁ * S₂) x = orthogonalMulVec S₁ (orthogonalMulVec S₂ x) := by
  ext r; change (Matrix.mulVec (S₁ * S₂) (WithLp.ofLp x)) r =
    (Matrix.mulVec S₁ (Matrix.mulVec S₂ (WithLp.ofLp x))) r
  rw [Matrix.mulVec_mulVec]

theorem norm_orthogonalMulVec_of_mem_orthogonalGroup {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖orthogonalMulVec S x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hTT : S.transpose * S = 1 := (Matrix.mem_orthogonalGroup_iff' (A := S)).mp hS
  have hdot : dotProduct (Matrix.mulVec S (WithLp.ofLp x)) (Matrix.mulVec S (WithLp.ofLp x)) =
      dotProduct (WithLp.ofLp x) (WithLp.ofLp x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hTT, Matrix.vecMul_one]
  simpa [orthogonalMulVec, dotProduct, sq] using hdot

theorem dist_orthogonalMulVec_of_mem_orthogonalGroup {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (orthogonalMulVec S x) (orthogonalMulVec S y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← orthogonalMulVec_sub,
    norm_orthogonalMulVec_of_mem_orthogonalGroup hS]

private lemma mem_orthogonalGroup_neg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ) : -S ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hS ⊢; simpa [Matrix.transpose_neg] using hS
private lemma mem_orthogonalGroup_transpose {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    S.transpose ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; simpa using (Matrix.mem_orthogonalGroup_iff' (A := S)).mp hS
private lemma neg_smul_orthogonalMulVec_neg {d : ℕ} (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (-r) • orthogonalMulVec (-S) x = r • orthogonalMulVec S x := by
  ext row; simp [orthogonalMulVec_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Similarity of two `N`-piece configurations in `EuclideanSpace ℝ (Fin d)` up to piece
permutation, positive scaling, orthogonal transformation, and translation. -/
def IsSimilar {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (π : Equiv.Perm (Fin N)) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
      (u : EuclideanSpace ℝ (Fin d)),
    0 < r ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      ∀ k : Fin N, Y (π k) = r • orthogonalMulVec S (X k) + u

theorem isSimilar_def {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSimilar X Y =
      (∃ (π : Equiv.Perm (Fin N)) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d)),
        0 < r ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
          ∀ k : Fin N, Y (π k) = r • orthogonalMulVec S (X k) + u) := by rfl
@[simp, grind =] theorem isSimilar_iff {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsSimilar X Y ↔
      ∃ (π : Equiv.Perm (Fin N)) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d)),
        0 < r ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
          ∀ k : Fin N, Y (π k) = r • orthogonalMulVec S (X k) + u := by rfl

theorem IsSimilar.refl {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) : IsSimilar X X :=
  ⟨1, 1, 1, 0, one_pos, (Matrix.orthogonalGroup (Fin d) ℝ).one_mem, fun k ↦ by simp⟩

theorem IsSimilar.symm {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsSimilar X Y) : IsSimilar Y X := by
  rcases h with ⟨π, r, S, u, hr, hS, hY⟩
  refine ⟨π.symm, r⁻¹, S.transpose, -(r⁻¹ • orthogonalMulVec S.transpose u), inv_pos.mpr hr,
    mem_orthogonalGroup_transpose hS, fun m ↦ ?_⟩
  have hm := hY (π.symm m); rw [Equiv.apply_symm_apply] at hm
  have hTT : S.transpose * S = 1 := (Matrix.mem_orthogonalGroup_iff' (A := S)).mp hS
  have hdiff : orthogonalMulVec S.transpose (Y m - u) = r • X (π.symm m) := by
    rw [hm, add_sub_cancel_right, orthogonalMulVec_smul, ← orthogonalMulVec_mul, hTT,
      orthogonalMulVec_one]
  calc X (π.symm m) = r⁻¹ • (r • X (π.symm m)) := by
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    _ = r⁻¹ • orthogonalMulVec S.transpose (Y m - u) := by rw [hdiff]
    _ = r⁻¹ • orthogonalMulVec S.transpose (Y m) + -(r⁻¹ • orthogonalMulVec S.transpose u) := by
          rw [orthogonalMulVec_sub, smul_sub, sub_eq_add_neg]

theorem IsSimilar.trans {d N : ℕ} {X Y Z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hXY : IsSimilar X Y) (hYZ : IsSimilar Y Z) : IsSimilar X Z := by
  rcases hXY with ⟨π₁, r₁, S₁, u₁, hr₁, hS₁, hY⟩
  rcases hYZ with ⟨π₂, r₂, S₂, u₂, hr₂, hS₂, hZ⟩
  refine ⟨π₂ * π₁, r₂ * r₁, S₂ * S₁, r₂ • orthogonalMulVec S₂ u₁ + u₂, mul_pos hr₂ hr₁,
    (Matrix.orthogonalGroup (Fin d) ℝ).mul_mem hS₂ hS₁, fun k ↦ ?_⟩
  simp only [Equiv.Perm.mul_apply, hZ (π₁ k), hY k, orthogonalMulVec_add, orthogonalMulVec_smul,
    smul_add, orthogonalMulVec_mul, smul_smul]; abel

/-- Labeled strictly larger similarity from `X` to `Y`: `X` has two distinct points and `Y`
is obtained from `X` by a similarity of scale `1 < |r|` preserving piece indices. -/
def IsLargerLabeledSimilar {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ a b : Fin N, X a ≠ X b) ∧
    ∃ (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
      1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ∀ k : Fin N, Y k = r • orthogonalMulVec S (X k) + u

theorem isLargerLabeledSimilar_def {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLargerLabeledSimilar X Y = ((∃ a b : Fin N, X a ≠ X b) ∧
      ∃ (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
        1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
          ∀ k : Fin N, Y k = r • orthogonalMulVec S (X k) + u) := by rfl
@[simp, grind =] theorem isLargerLabeledSimilar_iff {d N : ℕ}
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} : IsLargerLabeledSimilar X Y ↔
      (∃ a b : Fin N, X a ≠ X b) ∧
        ∃ (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
          1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
            ∀ k : Fin N, Y k = r • orthogonalMulVec S (X k) + u := by rfl

/-- Unlabeled (permuted) strictly larger similarity from `X` to `Y`: `X` has two distinct points
and some permutation of `Y` is obtained from `X` by a similarity of scale `1 < |r|`. -/
def IsLargerSimilar {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ a b : Fin N, X a ≠ X b) ∧
    ∃ (π : Equiv.Perm (Fin N)) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d)),
      1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ∀ k : Fin N, Y (π k) = r • orthogonalMulVec S (X k) + u

theorem isLargerSimilar_def {d N : ℕ} (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLargerSimilar X Y = ((∃ a b : Fin N, X a ≠ X b) ∧
      ∃ (π : Equiv.Perm (Fin N)) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d)),
        1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
          ∀ k : Fin N, Y (π k) = r • orthogonalMulVec S (X k) + u) := by rfl
@[simp, grind =] theorem isLargerSimilar_iff {d N : ℕ}
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} : IsLargerSimilar X Y ↔
      (∃ a b : Fin N, X a ≠ X b) ∧
        ∃ (π : Equiv.Perm (Fin N)) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
            (u : EuclideanSpace ℝ (Fin d)),
          1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
            ∀ k : Fin N, Y (π k) = r • orthogonalMulVec S (X k) + u := by rfl

theorem IsLargerLabeledSimilar.isLargerSimilar {d N : ℕ}
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} (h : IsLargerLabeledSimilar X Y) :
    IsLargerSimilar X Y := by
  rcases h with ⟨hnd, r, S, u, hr, hS, hY⟩; exact ⟨hnd, 1, r, S, u, hr, hS, hY⟩

theorem isLargerLabeledSimilar_iff_pos_scale {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsLargerLabeledSimilar X Y ↔
      (∃ a b : Fin N, X a ≠ X b) ∧
        ∃ (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
          1 < r ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
            ∀ k : Fin N, Y k = r • orthogonalMulVec S (X k) + u := by
  rw [isLargerLabeledSimilar_iff]; constructor
  · rintro ⟨hnd, r, S, u, hr, hS, hY⟩; rcases le_or_gt 0 r with hr0 | hr0
    · exact ⟨hnd, r, S, u, by simpa [abs_of_nonneg hr0] using hr, hS, hY⟩
    · exact ⟨hnd, -r, -S, u, by simpa [abs_of_neg hr0] using hr, mem_orthogonalGroup_neg hS,
        fun k ↦ by rw [hY k, neg_smul_orthogonalMulVec_neg]⟩
  · rintro ⟨hnd, r, S, u, hr, hS, hY⟩
    exact ⟨hnd, r, S, u, by rwa [abs_of_pos (zero_lt_one.trans hr)], hS, hY⟩

theorem isLargerSimilar_iff_pos_scale {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsLargerSimilar X Y ↔
      (∃ a b : Fin N, X a ≠ X b) ∧
        ∃ (π : Equiv.Perm (Fin N)) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
            (u : EuclideanSpace ℝ (Fin d)),
          1 < r ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
            ∀ k : Fin N, Y (π k) = r • orthogonalMulVec S (X k) + u := by
  rw [isLargerSimilar_iff]; constructor
  · rintro ⟨hnd, π, r, S, u, hr, hS, hY⟩; rcases le_or_gt 0 r with hr0 | hr0
    · exact ⟨hnd, π, r, S, u, by simpa [abs_of_nonneg hr0] using hr, hS, hY⟩
    · exact ⟨hnd, π, -r, -S, u, by simpa [abs_of_neg hr0] using hr, mem_orthogonalGroup_neg hS,
        fun k ↦ by rw [hY k, neg_smul_orthogonalMulVec_neg]⟩
  · rintro ⟨hnd, π, r, S, u, hr, hS, hY⟩
    exact ⟨hnd, π, r, S, u, by rwa [abs_of_pos (zero_lt_one.trans hr)], hS, hY⟩

theorem IsLargerSimilar.isSimilar {d N : ℕ} {X Y : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : IsLargerSimilar X Y) : IsSimilar X Y := by
  rcases isLargerSimilar_iff_pos_scale.mp h with ⟨_, π, r, S, u, hr, hS, hY⟩
  exact ⟨π, r, S, u, zero_lt_one.trans hr, hS, hY⟩

theorem isLargerSimilar_iff_pointSet_of_injective {d N : ℕ}
    {X Y : Fin N → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X) :
    IsLargerSimilar X Y ↔
      1 < N ∧ ∃ (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)),
        1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
          Set.range Y = (fun x ↦ r • orthogonalMulVec S x + u) '' Set.range X := by
  constructor
  · rintro ⟨⟨a, b, hab⟩, π, r, S, u, hr, hS, hY⟩
    have hne : a ≠ b := fun h ↦ hab (congrArg X h)
    have ha := a.isLt; have hb := b.isLt
    have hN : 1 < N := by
      rcases eq_or_ne a.val 0 with h0 | h0 <;> rcases eq_or_ne b.val 0 with h1 | h1 <;>
        first | exact absurd (Fin.ext (h0.trans h1.symm)) hne | omega
    refine ⟨hN, r, S, u, hr, hS, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨k, rfl⟩
      exact ⟨X (π.symm k), ⟨π.symm k, rfl⟩, by simpa using (hY (π.symm k)).symm⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨π k, hY k⟩
  · rintro ⟨hN, r, S, u, hr, hS, hrange⟩
    let a : Fin N := ⟨0, by omega⟩; let b : Fin N := ⟨1, hN⟩
    have hab : a ≠ b := fun h ↦ by simp [a, b, Fin.ext_iff] at h
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ r • orthogonalMulVec S x + u
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      have hsub : f x - f y = r • orthogonalMulVec S (x - y) := by
        dsimp [f]; rw [orthogonalMulVec_sub, smul_sub]; abel
      have hnorm : ‖r • orthogonalMulVec S (x - y)‖ = 0 := by rw [← hsub, hxy, sub_self, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, norm_orthogonalMulVec_of_mem_orthogonalGroup hS,
        mul_eq_zero] at hnorm
      exact hnorm.elim (fun hr0 ↦ by linarith) fun hxy0 ↦ sub_eq_zero.mp (norm_eq_zero.mp hxy0)
    let g : Fin N → EuclideanSpace ℝ (Fin d) := f ∘ X
    have hg_inj : Function.Injective g := hf_inj.comp hX
    have hrange' : Set.range Y = Set.range g := hrange.trans (Set.range_comp f X).symm
    have hex : ∀ j : Fin N, ∃ k : Fin N, g k = Y j := fun j ↦ by
      have hj : Y j ∈ Set.range g := by rw [← hrange']; exact Set.mem_range_self j
      exact hj
    choose φ hφ using hex
    have hφ_surj : Function.Surjective φ := fun k ↦ by
      have hk : g k ∈ Set.range Y := by rw [hrange']; exact Set.mem_range_self k
      rcases hk with ⟨j, hj⟩; exact ⟨j, hg_inj (by rw [hφ j, hj])⟩
    let e : Equiv.Perm (Fin N) :=
      Equiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, rfl⟩)
    refine ⟨⟨a, b, fun h ↦ hab (hX h)⟩, e.symm, r, S, u, hr, hS, fun k ↦ ?_⟩
    have hke : φ (e.symm k) = k := e.apply_symm_apply k
    rw [← hφ (e.symm k), hke]; rfl

private lemma orthogonalMulVec_configOfMatrix {d n : ℕ} (r : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin d) (Fin n) ℝ) (k : Fin (n + 1)) :
    r • orthogonalMulVec S (configOfMatrix P k) = configOfMatrix (r • (S * P)) k := by
  refine Fin.cases (by simp [orthogonalMulVec_zero]) (fun i ↦ ?_) k
  ext row; simp [orthogonalMulVec_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum]

theorem isLargerLabeledSimilar_configOfMatrix_iff {d n : ℕ}
    {P Q : Matrix (Fin d) (Fin n) ℝ} (hP : P ≠ 0) :
    IsLargerLabeledSimilar (configOfMatrix P) (configOfMatrix Q) ↔
      ∃ (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ),
        1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ Q = r • (S * P) := by
  constructor
  · rintro ⟨_, r, S, u, hr, hS, hQ⟩
    have hu : u = 0 := by simpa [orthogonalMulVec_zero] using (hQ 0).symm
    subst hu; refine ⟨r, S, hr, hS, ?_⟩; ext row i
    simpa [orthogonalMulVec_configOfMatrix, configOfMatrix_succ_apply] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v row) (hQ i.succ)
  · rintro ⟨r, S, hr, hS, rfl⟩
    have hne_pt : ∃ a b : Fin (n + 1), configOfMatrix P a ≠ configOfMatrix P b := by
      by_contra hcon; apply hP; ext row i
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v row)
        (not_exists_not.mp (not_exists.mp hcon i.succ) 0)
    exact ⟨hne_pt, r, S, 0, hr, hS, fun k ↦ by rw [add_zero, orthogonalMulVec_configOfMatrix]⟩

private lemma exists_nonzero_diff_imp_matrix_ne_zero {d n : ℕ} {P : Matrix (Fin d) (Fin n) ℝ}
    (h : ∃ a b : Fin (n + 1), configOfMatrix P a ≠ configOfMatrix P b) : P ≠ 0 := by
  intro hP; subst hP; rcases h with ⟨a, b, hab⟩; apply hab; ext r
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b <;> simp

private lemma matrix_mul_pow_eq_smul_pow_mul {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℤ) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (hPA : P * A.map (Int.castRingHom ℝ) = r • (S * P)) (t : ℕ) :
    P * (A ^ t).map (Int.castRingHom ℝ) = r ^ t • (S ^ t * P) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmap : (A ^ (t + 1)).map (Int.castRingHom ℝ) =
        (A ^ t).map (Int.castRingHom ℝ) * A.map (Int.castRingHom ℝ) := by
      change RingHom.mapMatrix (Int.castRingHom ℝ) (A ^ t * A) = _; rw [map_mul]; rfl
    rw [hmap, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, hPA,
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ S t, ← pow_succ r t]

private lemma perm_succ_of_map_zero {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (m₀ : Fin (n + 1))
    (hm₀ : π m₀ = 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, π (m₀.succAbove i) = (σ i).succ := by
  have hne : ∀ i : Fin n, π (m₀.succAbove i) ≠ 0 := fun i heq ↦
    Fin.succAbove_ne m₀ i (π.injective (heq.trans hm₀.symm))
  let f : Fin n → Fin n := fun i ↦ (π (m₀.succAbove i)).pred (hne i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.succAbove_right_injective (π.injective (Fin.pred_inj.mp hij))
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, fun i ↦ ?_⟩; change π (m₀.succAbove i) = (f i).succ; exact (Fin.succ_pred _ _).symm

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j i ↦ if j = σ i then 1 else 0

private lemma abs_det_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : |(permMatrix σ).det| = 1 := by
  have horth : (permMatrix σ).transpose * permMatrix σ = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, permMatrix, Matrix.of_apply, mul_boole]
    rw [Finset.sum_ite_eq']; simp [σ.injective.eq_iff, eq_comm]
  have hdet := congr_arg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h1 | h1 <;> simp [h1]

private def vecOfFin {n : ℕ} (k : Fin (n + 1)) : Fin n → ℤ :=
  Fin.cases 0 (fun j ↦ Pi.single j 1) k
private def baseChangeMatrix {n : ℕ} (m₀ : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j i ↦ vecOfFin (m₀.succAbove i) j - vecOfFin m₀ j
private def invBaseChangeMatrix {n : ℕ} (m₀ : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ Fin.cases (-1) (fun l ↦ if j = l then 1 else 0) (m₀.succAbove i)

private lemma invBaseChangeMatrix_mul_baseChangeMatrix {n : ℕ} (m₀ : Fin (n + 1)) :
    invBaseChangeMatrix m₀ * baseChangeMatrix m₀ = 1 := by
  ext i i'; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_vec : ∀ k : Fin (n + 1), (∑ r : Fin n, vecOfFin k r) = if k = 0 then 0 else 1 :=
    fun k ↦ Fin.cases (by simp [vecOfFin]) (fun a ↦ by simp [vecOfFin, Fin.succ_ne_zero]) k
  cases hcase : m₀.succAbove i using Fin.cases with
  | zero =>
    have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Fin.succAbove_zero] at hcase; exact Fin.succ_ne_zero i hcase
    have hrow : ∀ r : Fin n, invBaseChangeMatrix m₀ i r = -1 := fun r ↦ by
      simp [invBaseChangeMatrix, hcase]
    simp_rw [hrow, baseChangeMatrix, Matrix.of_apply, neg_one_mul, neg_sub, Finset.sum_sub_distrib,
      hsum_vec, ite_eq_right hm₀_ne]
    by_cases hii' : i = i'
    · subst hii'; simp [hcase]
    · have hne0 : m₀.succAbove i' ≠ 0 := fun h0 ↦
        hii' (Fin.succAbove_right_injective (hcase.trans h0.symm))
      simp [hii', hne0]
  | succ j =>
    have hrow : ∀ r : Fin n, invBaseChangeMatrix m₀ i r = if r = j then 1 else 0 := fun r ↦ by
      simp [invBaseChangeMatrix, hcase]
    have hne_mj : m₀ ≠ j.succ := fun h ↦ Fin.succAbove_ne m₀ i (hcase.trans h.symm)
    have hm₀_j : vecOfFin m₀ j = 0 := by
      rcases Fin.eq_zero_or_eq_succ m₀ with rfl | ⟨a, rfl⟩
      · simp [vecOfFin]
      · simp [vecOfFin, Pi.single_eq_of_ne (fun h : j = a ↦ hne_mj (congrArg Fin.succ h.symm))]
    rw [Finset.sum_eq_single j]
    · simp only [hrow j, ↓reduceIte, one_mul, baseChangeMatrix, Matrix.of_apply, hm₀_j, sub_zero]
      by_cases hii' : i = i'
      · subst hii'; simp [hcase, vecOfFin]
      · have hne_j : m₀.succAbove i' ≠ j.succ := fun h ↦
          hii' (Fin.succAbove_right_injective (hcase.trans h.symm))
        rcases Fin.eq_zero_or_eq_succ (m₀.succAbove i') with h0 | ⟨a, ha⟩
        · simp [h0, vecOfFin, hii']
        · have haj : a ≠ j := fun h ↦ hne_j (ha.trans (congrArg Fin.succ h))
          simp [ha, vecOfFin, Pi.single_eq_of_ne haj.symm, hii']
    · intro r _ hr; simp [hrow r, hr]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma abs_det_invBaseChangeMatrix {n : ℕ} (m₀ : Fin (n + 1)) :
    |(invBaseChangeMatrix m₀).det| = 1 := by
  have hdet := congr_arg Matrix.det (invBaseChangeMatrix_mul_baseChangeMatrix m₀)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h1 | h1 <;> simp [h1]

private lemma baseChangeMatrix_mul_invBaseChangeMatrix {n : ℕ} (m₀ : Fin (n + 1)) :
    baseChangeMatrix m₀ * invBaseChangeMatrix m₀ = 1 :=
  mul_eq_one_comm.mp (invBaseChangeMatrix_mul_baseChangeMatrix m₀)

private lemma mul_map_vecOfFin {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (k : Fin (n + 1)) (row : Fin d) :
    (∑ j : Fin n, P row j * (vecOfFin k j : ℝ)) = configOfMatrix P k row := by
  refine Fin.cases (by simp [vecOfFin]) (fun a ↦ ?_) k
  simp only [vecOfFin, Fin.cases_succ, configOfMatrix_succ_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja; simp [Pi.single_eq_of_ne hja]
  · exact fun ha ↦ absurd (Finset.mem_univ a) ha

private lemma exists_unimodular_smul_orthogonal_of_isLargerSimilar {d n : ℕ}
    {P : Matrix (Fin d) (Fin n) ℝ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hsim : IsLargerSimilar (configOfMatrix P)
      (configOfMatrix (P * A.map (Int.castRingHom ℝ)))) :
    P ≠ 0 ∧ ∃ (B : Matrix (Fin n) (Fin n) ℤ) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ),
      |B.det| = 1 ∧ 1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        P * B.map (Int.castRingHom ℝ) = r • (S * P) := by
  rcases hsim with ⟨hnd, π, r, S, u, hr, hS, hY⟩
  refine ⟨exists_nonzero_diff_imp_matrix_ne_zero hnd, ?_⟩
  let m₀ : Fin (n + 1) := π.symm 0
  have hm₀ : π m₀ = 0 := Equiv.apply_symm_apply π 0
  rcases perm_succ_of_map_zero π m₀ hm₀ with ⟨σ, hσ⟩
  let B : Matrix (Fin n) (Fin n) ℤ := A * permMatrix σ * invBaseChangeMatrix m₀
  refine ⟨B, r, S, ?_, hr, hS, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, hA, abs_det_permMatrix σ,
      abs_det_invBaseChangeMatrix m₀, mul_one, mul_one]
  · have hstep : P * (A * permMatrix σ).map (Int.castRingHom ℝ) =
        r • ((S * P) * (baseChangeMatrix m₀).map (Int.castRingHom ℝ)) := by
      ext row i
      have hY_sub : (configOfMatrix (P * A.map (Int.castRingHom ℝ)) (σ i).succ -
          configOfMatrix (P * A.map (Int.castRingHom ℝ)) 0) row =
          (r • orthogonalMulVec S (configOfMatrix P (m₀.succAbove i) -
            configOfMatrix P m₀)) row := by
        have h1 := hY (m₀.succAbove i); have h2 := hY m₀
        rw [hσ i] at h1; rw [hm₀] at h2
        rw [h1, h2, add_sub_add_right_eq_sub, orthogonalMulVec_sub, smul_sub]
      have hlhs : (P * (A * permMatrix σ).map (Int.castRingHom ℝ)) row i =
          (configOfMatrix (P * A.map (Int.castRingHom ℝ)) (σ i).succ -
            configOfMatrix (P * A.map (Int.castRingHom ℝ)) 0) row := by
        have hmap : (A * permMatrix σ).map (Int.castRingHom ℝ) =
            A.map (Int.castRingHom ℝ) * (permMatrix σ).map (Int.castRingHom ℝ) := by
          change RingHom.mapMatrix (Int.castRingHom ℝ) (A * permMatrix σ) = _; rw [map_mul]; rfl
        rw [hmap, ← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (σ i)]
        · simp [permMatrix, configOfMatrix_succ_apply]
        · intro j _ hj; simp [permMatrix, hj]
        · exact fun hi' ↦ absurd (Finset.mem_univ _) hi'
      have hrhs : (r • ((S * P) * (baseChangeMatrix m₀).map (Int.castRingHom ℝ))) row i =
          (r • orthogonalMulVec S (configOfMatrix P (m₀.succAbove i) -
            configOfMatrix P m₀)) row := by
        rw [Matrix.smul_apply, Matrix.mul_assoc, Matrix.mul_apply, PiLp.smul_apply, smul_eq_mul,
          orthogonalMulVec_apply]
        congr 1; refine Finset.sum_congr rfl fun col _ ↦ ?_; congr 1
        simp only [Matrix.mul_apply, Matrix.map_apply, baseChangeMatrix, Matrix.of_apply,
          Int.coe_castRingHom, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, mul_map_vecOfFin,
          PiLp.sub_apply]
      rw [hlhs, hrhs, hY_sub]
    have hmul := congr_arg (fun M ↦ M * (invBaseChangeMatrix m₀).map (Int.castRingHom ℝ)) hstep
    have hBmap : B.map (Int.castRingHom ℝ) = (A * permMatrix σ).map (Int.castRingHom ℝ) *
        (invBaseChangeMatrix m₀).map (Int.castRingHom ℝ) := by
      change RingHom.mapMatrix (Int.castRingHom ℝ) (A * permMatrix σ * invBaseChangeMatrix m₀) = _
      rw [map_mul]; rfl
    have hCmap : (baseChangeMatrix m₀).map (Int.castRingHom ℝ) *
        (invBaseChangeMatrix m₀).map (Int.castRingHom ℝ) = 1 := by
      change RingHom.mapMatrix (Int.castRingHom ℝ) (baseChangeMatrix m₀) *
        RingHom.mapMatrix (Int.castRingHom ℝ) (invBaseChangeMatrix m₀) = 1
      rw [← map_mul, baseChangeMatrix_mul_invBaseChangeMatrix m₀, map_one]
    rw [hBmap, ← Matrix.mul_assoc, hmul, Matrix.smul_mul, Matrix.mul_assoc, hCmap, Matrix.mul_one]

private lemma isLargerSimilar_translateConfig_iff {d N : ℕ}
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) (X Y : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsLargerSimilar (translateConfig v₁ X) (translateConfig v₂ Y) ↔ IsLargerSimilar X Y := by
  constructor
  · rintro ⟨⟨a, b, hab⟩, π, r, S, u, hr, hS, hY⟩
    refine ⟨⟨a, b, fun h ↦ hab (by simp [h])⟩, π, r, S,
      u + r • orthogonalMulVec S v₁ - v₂, hr, hS, fun k ↦ ?_⟩
    have hk := hY k; simp only [translateConfig_apply, orthogonalMulVec_add, smul_add] at hk
    rw [eq_sub_of_add_eq hk]; abel
  · rintro ⟨⟨a, b, hab⟩, π, r, S, u, hr, hS, hY⟩
    refine ⟨⟨a, b, fun h ↦ hab (by simpa using h)⟩, π, r, S,
      u + v₂ - r • orthogonalMulVec S v₁, hr, hS, fun k ↦ ?_⟩
    simp only [translateConfig_apply, hY k, orthogonalMulVec_add, smul_add]; abel

/-- Unimodular matrix criterion for reaching a strictly larger labeled similar configuration from
`configOfMatrix P`. -/
theorem exists_reachable_isLargerLabeledSimilar_iff {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    (∃ Q, Reachable (configOfMatrix P) Q ∧
        IsLargerLabeledSimilar (configOfMatrix P) Q) ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ, |A.det| = 1 ∧
        IsLargerLabeledSimilar (configOfMatrix P)
          (configOfMatrix (P * A.map (Int.castRingHom ℝ))) := by
  constructor
  · rintro ⟨Q, hQ, hsim⟩
    rcases (reachable_configOfMatrix_iff P Q).mp hQ with ⟨A, hA, w, rfl⟩
    rcases hsim with ⟨hnd, r, S, u, hr, hS, hQ⟩
    refine ⟨A, (mem_elementaryInvolutionMonoid_iff.mp hA).1, hnd, r, S,
      u - 2 • intColSpanVec P w, hr, hS, fun k ↦ ?_⟩
    have hk := hQ k; rw [translateConfig_apply] at hk
    rw [sub_eq_add_neg, ← add_assoc, ← hk, add_neg_cancel_right]
  · rintro ⟨A, hA, hsim⟩
    have hP : P ≠ 0 := exists_nonzero_diff_imp_matrix_ne_zero hsim.1
    rcases (isLargerLabeledSimilar_configOfMatrix_iff hP).mp hsim with ⟨r, S, hr, hS, hPA⟩
    rcases exists_pow_pos_mem_elementaryInvolutionMonoid hA with ⟨t, ht, hAt⟩
    refine ⟨configOfMatrix (P * (A ^ t).map (Int.castRingHom ℝ)),
      ((reachableStationary_iff_exists_elementaryInvolutionMonoid P _).mpr
        ⟨A ^ t, hAt, rfl⟩).reachable,
      (isLargerLabeledSimilar_configOfMatrix_iff hP).mpr ⟨r ^ t, S ^ t, ?_,
        (Matrix.orthogonalGroup (Fin d) ℝ).pow_mem hS t,
        matrix_mul_pow_eq_smul_pow_mul P A r S hPA t⟩⟩
    rw [abs_pow]; exact one_lt_pow₀ hr (by omega)

/-- Equivalence between reaching an unlabeled strictly larger similar configuration from
`configOfMatrix P` and the existence of a unimodular integer matrix `A` satisfying
`P * A = r • (S * P)` with `1 < |r|` and `S ∈ Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem exists_reachable_isLargerSimilar_iff_exists_unimodular_smul_orthogonal {d n : ℕ}
    (P : Matrix (Fin d) (Fin n) ℝ) :
    (∃ Q, Reachable (configOfMatrix P) Q ∧ IsLargerSimilar (configOfMatrix P) Q) ↔
      P ≠ 0 ∧ ∃ (A : Matrix (Fin n) (Fin n) ℤ) (r : ℝ) (S : Matrix (Fin d) (Fin d) ℝ),
        |A.det| = 1 ∧ 1 < |r| ∧ S ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
          P * A.map (Int.castRingHom ℝ) = r • (S * P) := by
  constructor
  · rintro ⟨Q, hQ, hsim⟩
    rcases (reachable_configOfMatrix_iff P Q).mp hQ with ⟨A, hA, w, rfl⟩
    have hsim' : IsLargerSimilar (configOfMatrix P)
        (configOfMatrix (P * A.map (Int.castRingHom ℝ))) :=
      (isLargerSimilar_translateConfig_iff 0 (2 • intColSpanVec P w) _ _).mp
        (by simpa [translateConfig_zero] using hsim)
    exact exists_unimodular_smul_orthogonal_of_isLargerSimilar
      (mem_elementaryInvolutionMonoid_iff.mp hA).1 hsim'
  · rintro ⟨hP, A, r, S, hA, hr, hS, hPA⟩
    rcases (exists_reachable_isLargerLabeledSimilar_iff P).mpr
      ⟨A, hA, (isLargerLabeledSimilar_configOfMatrix_iff hP).mpr ⟨r, S, hr, hS, hPA⟩⟩ with
      ⟨Q, hQ, hsim⟩
    exact ⟨Q, hQ, hsim.isLargerSimilar⟩

/-- Unimodular matrix criterion for reaching an unlabeled strictly larger similar configuration from
`configOfMatrix P`. -/
theorem exists_reachable_isLargerSimilar_iff {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    (∃ Q, Reachable (configOfMatrix P) Q ∧ IsLargerSimilar (configOfMatrix P) Q) ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ, |A.det| = 1 ∧
        IsLargerSimilar (configOfMatrix P)
          (configOfMatrix (P * A.map (Int.castRingHom ℝ))) := by
  constructor
  · rintro ⟨Q, hQ, hsim⟩
    rcases (reachable_configOfMatrix_iff P Q).mp hQ with ⟨A, hA, w, rfl⟩
    exact ⟨A, (mem_elementaryInvolutionMonoid_iff.mp hA).1,
      (isLargerSimilar_translateConfig_iff 0 (2 • intColSpanVec P w) _ _).mp
        (by simpa [translateConfig_zero] using hsim)⟩
  · rintro ⟨A, hA, hsim⟩
    exact (exists_reachable_isLargerSimilar_iff_exists_unimodular_smul_orthogonal P).mpr
      (exists_unimodular_smul_orthogonal_of_isLargerSimilar hA hsim)

/-- Origin-free unimodular matrix criterion for reaching a strictly larger similar configuration
from an arbitrary configuration `X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem exists_reachable_isLargerSimilar_config_iff {d n : ℕ}
    (X : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    (∃ Q, Reachable X Q ∧ IsLargerSimilar X Q) ↔
      ∃ A : Matrix (Fin n) (Fin n) ℤ, |A.det| = 1 ∧
        IsLargerSimilar (configOfMatrix (originShiftedMatrix X))
          (configOfMatrix (originShiftedMatrix X * A.map (Int.castRingHom ℝ))) := by
  rw [← exists_reachable_isLargerSimilar_iff (originShiftedMatrix X)]; constructor
  · rintro ⟨Q, hQ, hsim⟩
    refine ⟨translateConfig (-X 0) Q, ?_, ?_⟩
    · have hsrc : translateConfig (-X 0) X = configOfMatrix (originShiftedMatrix X) := by
        ext k r; exact Fin.cases (by simp) (fun i ↦ by simp [sub_eq_add_neg]) k
      rw [← hsrc]; exact hQ.translateConfig (-X 0)
    · have hsim' : IsLargerSimilar
          (translateConfig (X 0) (configOfMatrix (originShiftedMatrix X)))
          (translateConfig (X 0) (translateConfig (-X 0) Q)) := by
        simpa [translateConfig_originShiftedMatrix, translateConfig_translateConfig] using hsim
      exact (isLargerSimilar_translateConfig_iff _ _ _ _).mp hsim'
  · rintro ⟨Q', hQ', hsim'⟩
    refine ⟨translateConfig (X 0) Q', ?_, ?_⟩
    · have hX := hQ'.translateConfig (X 0)
      simpa [translateConfig_originShiftedMatrix] using hX
    · have hsim : IsLargerSimilar
          (translateConfig (X 0) (configOfMatrix (originShiftedMatrix X)))
          (translateConfig (X 0) Q') :=
        (isLargerSimilar_translateConfig_iff _ _ _ _).mpr hsim'
      simpa [translateConfig_originShiftedMatrix] using hsim

/-! ### Discrete-lattice minimum-distance obstruction -/

private lemma mem_addSubgroup_of_reachable {d N : ℕ}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d))} {X Z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ k, X k ∈ L) (hXZ : Reachable X Z) : ∀ k, Z k ∈ L := by
  induction hXZ with
  | refl => exact hX
  | tail _ hstep ih =>
    rcases hstep with ⟨i, j, _, rfl⟩; intro k; by_cases hk : k = i
    · subst hk; rw [jumpMove_self, two_smul]; exact L.sub_mem (L.add_mem (ih j) (ih j)) (ih k)
    · rw [jumpMove_of_ne hk]; exact ih k

/-- Discrete-lattice minimum-distance obstruction: if `X₀` lies in an additive subgroup `L` whose
nonzero vectors have norm at least `m > 0`, and `X₀` achieves minimum pairwise distance `m`, then
no configuration `X` similar to `X₀` can reach a strictly larger similar configuration. -/
theorem not_exists_reachable_isLargerSimilar_of_mem_addSubgroup_min_norm {d N : ℕ}
    {L : AddSubgroup (EuclideanSpace ℝ (Fin d))} {m : ℝ} (hm : 0 < m)
    (hmin : ∀ v ∈ L, v ≠ 0 → m ≤ ‖v‖)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hX₀ : ∀ k, X₀ k ∈ L)
    (hdist : ∃ a b : Fin N, X₀ a ≠ X₀ b ∧ dist (X₀ a) (X₀ b) = m)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} (hsim : IsSimilar X₀ X) :
    ¬∃ Q, Reachable X Q ∧ IsLargerSimilar X Q := by
  rintro ⟨Q, hXQ, hlarger⟩
  rcases hsim with ⟨π₀, r₀, S₀, u₀, hr₀, hS₀, hX⟩
  rcases hlarger with ⟨_, π₁, r₁, S₁, u₁, hr₁, hS₁, hQ⟩
  rcases hdist with ⟨a, b, _, hdist_ab⟩
  let S : Matrix (Fin d) (Fin d) ℝ := S₀.transpose * S₁.transpose
  have hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    (Matrix.orthogonalGroup (Fin d) ℝ).mul_mem
      (mem_orthogonalGroup_transpose hS₀) (mem_orthogonalGroup_transpose hS₁)
  let c : ℝ := r₀⁻¹ * r₁⁻¹
  let T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    c • orthogonalMulVecLinearMap S
  let π : Equiv.Perm (Fin N) := π₁ * π₀
  let w : EuclideanSpace ℝ (Fin d) :=
    -(r₀⁻¹ • orthogonalMulVec S₀.transpose u₀) - c • orthogonalMulVec S u₁
  have hS₀_inv : ∀ y : EuclideanSpace ℝ (Fin d),
      orthogonalMulVec S₀.transpose (orthogonalMulVec S₀ y) = y := fun y ↦ by
    rw [← orthogonalMulVec_mul, (Matrix.mem_orthogonalGroup_iff' (A := S₀)).mp hS₀,
      orthogonalMulVec_one]
  have hS₁_inv : ∀ y : EuclideanSpace ℝ (Fin d),
      orthogonalMulVec S₁.transpose (orthogonalMulVec S₁ y) = y := fun y ↦ by
    rw [← orthogonalMulVec_mul, (Matrix.mem_orthogonalGroup_iff' (A := S₁)).mp hS₁,
      orthogonalMulVec_one]
  have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ by simp [h0] at hr₁; linarith
  have hXQ_inv : ∀ k : Fin N, translateConfig w (T ∘ Q) (π k) = X₀ k := fun k ↦ by
    have hkQ : Q (π k) = r₁ • orthogonalMulVec S₁ (X (π₀ k)) + u₁ := hQ (π₀ k)
    have hkX : X (π₀ k) = r₀ • orthogonalMulVec S₀ (X₀ k) + u₀ := hX k
    have hTQ : T (Q (π k)) =
        X₀ k + r₀⁻¹ • orthogonalMulVec S₀.transpose u₀ + c • orthogonalMulVec S u₁ := by
      dsimp [T, c, S]
      rw [hkQ, orthogonalMulVecLinearMap_apply, orthogonalMulVec_add, orthogonalMulVec_smul,
        orthogonalMulVec_mul, hS₁_inv, smul_add, smul_smul, mul_assoc, inv_mul_cancel₀ hr₁_ne,
        mul_one, hkX, orthogonalMulVec_add, orthogonalMulVec_smul, hS₀_inv, smul_add, smul_smul,
        inv_mul_cancel₀ hr₀.ne', one_smul]
    rw [translateConfig_apply, Function.comp_apply, hTQ]; dsimp [w]; abel
  let Z : Fin N → EuclideanSpace ℝ (Fin d) := (translateConfig w (T ∘ X)) ∘ π
  have hReach_Z : Reachable X₀ Z := by
    have h3 := ((hXQ.symm.comp_linearMap T).translateConfig w).perm π
    have hX₀_eq : (translateConfig w (T ∘ Q)) ∘ π = X₀ := funext hXQ_inv
    rw [hX₀_eq] at h3; exact h3
  have hZ_mem : ∀ k, Z k ∈ L := mem_addSubgroup_of_reachable hX₀ hReach_Z
  let a' : Fin N := π.symm (π₀ a); let b' : Fin N := π.symm (π₀ b)
  let v : EuclideanSpace ℝ (Fin d) := Z a' - Z b'
  have hv_mem : v ∈ L := L.sub_mem (hZ_mem a') (hZ_mem b')
  have hv_eq : v = r₁⁻¹ • orthogonalMulVec (S₀.transpose * S₁.transpose * S₀) (X₀ a - X₀ b) := by
    have hdiff : Z a' - Z b' = T (X (π₀ a) - X (π₀ b)) := by
      simp only [Z, Function.comp_apply, translateConfig_apply, a', b', Equiv.apply_symm_apply,
        add_sub_add_right_eq_sub, map_sub]
    dsimp [v]; rw [hdiff, hX a, hX b, add_sub_add_right_eq_sub, ← smul_sub, ← orthogonalMulVec_sub]
    dsimp [T, c, S]
    rw [orthogonalMulVecLinearMap_apply, orthogonalMulVec_smul, smul_smul,
      mul_right_comm, inv_mul_cancel₀ hr₀.ne', one_mul]
    simp only [orthogonalMulVec_mul]
  have hnorm_v : ‖v‖ = |r₁|⁻¹ * m := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_inv,
      norm_orthogonalMulVec_of_mem_orthogonalGroup
        ((Matrix.orthogonalGroup (Fin d) ℝ).mul_mem hS hS₀), ← dist_eq_norm, hdist_ab]
  have hv_pos : 0 < ‖v‖ := by rw [hnorm_v]; exact mul_pos (inv_pos.mpr (zero_lt_one.trans hr₁)) hm
  have hv_lt : ‖v‖ < m := by rw [hnorm_v, inv_mul_lt_iff₀ (zero_lt_one.trans hr₁)]; nlinarith
  have hv_le : m ≤ ‖v‖ := hmin v hv_mem (norm_ne_zero_iff.mp hv_pos.ne')
  linarith

end Papers.arxiv_2211_03870
