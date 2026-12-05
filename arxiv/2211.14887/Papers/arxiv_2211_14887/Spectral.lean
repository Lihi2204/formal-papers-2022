module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Noah Kravitz, "Cats in cubes",
   arXiv:2211.14887, https://arxiv.org/abs/2211.14887. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14887.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral theory and Fourier analysis on discrete tori

Characters, Fourier inversion, Parseval's identity, the King's-graph adjacency operator
`stepMatrix` and its iterated Kronecker product decomposition, explicit eigenvalues with the
level-set binomial identity, and the spectral lower bound and quadratic form rigidity lemma.

## Main declarations

- `Papers.arxiv_2211_14887.torusChar`, `Papers.arxiv_2211_14887.fourierCoeff`,
  `Papers.arxiv_2211_14887.fourier_inversion`, `Papers.arxiv_2211_14887.parseval_sq`:
  additive characters, Fourier inversion, and Parseval's identity.
- `Papers.arxiv_2211_14887.stepMatrix`, `Papers.arxiv_2211_14887.torusKingGraph`,
  `Papers.arxiv_2211_14887.cycleAdjZMod`, `Papers.arxiv_2211_14887.iterKronecker`,
  `Papers.arxiv_2211_14887.stepMatrix_symm_eq_iterKronecker_cycle`: King's-graph step matrix
  and Kronecker decomposition.
- `Papers.arxiv_2211_14887.torusEig`, `Papers.arxiv_2211_14887.stepMatrix_mulVec_torusChar`,
  `Papers.arxiv_2211_14887.levelCount`, `Papers.arxiv_2211_14887.trinomial_sum_zpow`,
  `Papers.arxiv_2211_14887.torusEig_symm_eq_prod_pow`: eigenvalues and level-set formula.
- `Papers.arxiv_2211_14887.torusEig_ge`, `Papers.arxiv_2211_14887.torusEig_eq_iff`,
  `Papers.arxiv_2211_14887.quadForm_eq_fourier`, `Papers.arxiv_2211_14887.quadForm_ge`,
  `Papers.arxiv_2211_14887.quadForm_eq_iff`: spectral lower bound and quadratic-form rigidity.

## Source correspondence

Formalizes Section 2 (`main.tex`, lines 133--190) of `arXiv:2211.14887`, proved under standard
Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the minor factor-of-2 proof-step discrepancy at
`main.tex:163` (unaffected here).
-/

public section

namespace Papers.arxiv_2211_14887

open scoped Matrix

/-! ### Characters and Fourier analysis on `(i : Fin d) → ZMod (n i)` -/

section Fourier

variable {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]

/-- Additive character on `(i : Fin d) → ZMod (n i)` indexed by frequency `y`. -/
noncomputable def torusChar (y x : (i : Fin d) → ZMod (n i)) : ℂ :=
  ∏ i : Fin d, ZMod.stdAddChar (y i * x i)

theorem torusChar_def (y : (i : Fin d) → ZMod (n i)) :
    torusChar n y = fun x ↦ ∏ i : Fin d, ZMod.stdAddChar (y i * x i) :=
  funext fun _ ↦ by rw [torusChar]

@[simp] theorem torusChar_apply (y x : (i : Fin d) → ZMod (n i)) :
    torusChar n y x = ∏ i : Fin d, ZMod.stdAddChar (y i * x i) := by rw [torusChar]

/-- Symmetry of `torusChar n y x` under swapping frequency `y` and argument `x`. -/
theorem torusChar_comm (y x : (i : Fin d) → ZMod (n i)) : torusChar n y x = torusChar n x y := by
  simp only [torusChar_apply]; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Evaluation of `torusChar n y` at `0`. -/
theorem torusChar_zero (y : (i : Fin d) → ZMod (n i)) : torusChar n y 0 = 1 := by simp

/-- The zero-frequency character `torusChar n 0` is identically `1`. -/
theorem torusChar_zero_left (x : (i : Fin d) → ZMod (n i)) : torusChar n 0 x = 1 := by simp

/-- Multiplicativity of `torusChar n y` in the spatial argument. -/
theorem torusChar_add (y x z : (i : Fin d) → ZMod (n i)) :
    torusChar n y (x + z) = torusChar n y x * torusChar n y z := by
  simp [mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- Multiplicativity of `torusChar n y x` in the frequency `y`. -/
theorem torusChar_add_left (y z x : (i : Fin d) → ZMod (n i)) :
    torusChar n (y + z) x = torusChar n y x * torusChar n z x := by
  rw [torusChar_comm, torusChar_add, torusChar_comm n x y, torusChar_comm n x z]

private lemma star_stdAddChar {m : ℕ} [NeZero m] (a : ZMod m) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Complex.star_def, Circle.coe_inv_eq_conj]

/-- Conjugation of `torusChar n y x` negates the spatial argument `x`. -/
theorem star_torusChar (y x : (i : Fin d) → ZMod (n i)) :
    star (torusChar n y x) = torusChar n y (-x) := by
  simp only [torusChar_apply, star_prod, star_stdAddChar, Pi.neg_apply, mul_neg]

/-- Conjugation of `torusChar n y x` negates the frequency `y`. -/
theorem star_torusChar_left (y x : (i : Fin d) → ZMod (n i)) :
    star (torusChar n y x) = torusChar n (-y) x := by
  rw [star_torusChar]; simp only [torusChar_apply, Pi.neg_apply, neg_mul, mul_neg]

/-- Orthogonality relation of characters `torusChar n y` summed over the discrete torus. -/
theorem sum_torusChar_mul_conj (y z : (i : Fin d) → ZMod (n i)) :
    ∑ x : (i : Fin d) → ZMod (n i), torusChar n y x * star (torusChar n z x) =
      if y = z then ∏ i : Fin d, (n i : ℂ) else 0 := by
  simp_rw [fun x ↦ show torusChar n y x * star (torusChar n z x) =
      ∏ i : Fin d, (ZMod.stdAddChar (x i * (y i - z i)) : ℂ) by
    rw [star_torusChar_left, ← torusChar_add_left, torusChar_apply]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Pi.add_apply, Pi.neg_apply, mul_comm, sub_eq_add_neg]]
  rw [← Fintype.prod_sum fun i (xi : ZMod (n i)) ↦ (ZMod.stdAddChar (xi * (y i - z i)) : ℂ)]
  simp_rw [fun i : Fin d ↦ show ∑ xi : ZMod (n i), (ZMod.stdAddChar (xi * (y i - z i)) : ℂ) =
      if y i = z i then (n i : ℂ) else 0 by
    rw [AddChar.sum_mulShift (y i - z i) (ZMod.isPrimitive_stdAddChar (n i)), ZMod.card]
    by_cases h : y i = z i <;> simp [h, sub_eq_zero]]
  by_cases hyz : y = z
  · subst hyz; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hyz
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hyz]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.2 fun h ↦ absurd h hi)

/-- Dual orthogonality relation of `torusChar n y x` summed over frequencies `y`. -/
theorem sum_torusChar_eval_mul_conj (x z : (i : Fin d) → ZMod (n i)) :
    ∑ y : (i : Fin d) → ZMod (n i), torusChar n y x * star (torusChar n y z) =
      if x = z then ∏ i : Fin d, (n i : ℂ) else 0 := by
  simp_rw [torusChar_comm n _ x, torusChar_comm n _ z]; exact sum_torusChar_mul_conj n x z

/-- Normalized Fourier coefficient of `f` at frequency `y`. -/
noncomputable def fourierCoeff (f : ((i : Fin d) → ZMod (n i)) → ℂ)
    (y : (i : Fin d) → ZMod (n i)) : ℂ :=
  (∏ i : Fin d, (n i : ℂ))⁻¹ * ∑ x, f x * star (torusChar n y x)

theorem fourierCoeff_def (f : ((i : Fin d) → ZMod (n i)) → ℂ) :
    fourierCoeff n f = fun y ↦ (∏ i : Fin d, (n i : ℂ))⁻¹ * ∑ x, f x * star (torusChar n y x) :=
  funext fun _ ↦ by rw [fourierCoeff]

theorem fourierCoeff_apply (f : ((i : Fin d) → ZMod (n i)) → ℂ) (y : (i : Fin d) → ZMod (n i)) :
    fourierCoeff n f y = (∏ i : Fin d, (n i : ℂ))⁻¹ * ∑ x, f x * star (torusChar n y x) := by
  rw [fourierCoeff]

private lemma prod_natCast_ne_zero : (∏ i : Fin d, (n i : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (NeZero.ne (n i))

private lemma prod_natCast_pos_real : (0 : ℝ) < ∏ i : Fin d, (n i : ℝ) :=
  Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 (NeZero.pos (n i))

/-- Discrete Fourier inversion formula reconstructing `f` from `fourierCoeff n f`. -/
theorem fourier_inversion (f : ((i : Fin d) → ZMod (n i)) → ℂ)
    (x : (i : Fin d) → ZMod (n i)) : ∑ y, fourierCoeff n f y * torusChar n y x = f x := by
  rw [show ∑ y, fourierCoeff n f y * torusChar n y x = (∏ i : Fin d, (n i : ℂ))⁻¹ *
      ∑ z, f z * ∑ y, torusChar n y x * star (torusChar n y z) by
    simp_rw [fourierCoeff_apply, mul_assoc, ← Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp_rw [sum_torusChar_eval_mul_conj, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [mul_comm (f x), ← mul_assoc, inv_mul_cancel₀ (prod_natCast_ne_zero n), one_mul]

/-- Parseval's inner-product identity on `(i : Fin d) → ZMod (n i)`. -/
theorem parseval_inner (f g : ((i : Fin d) → ZMod (n i)) → ℂ) :
    ∑ x, f x * star (g x) =
      (∏ i : Fin d, (n i : ℂ)) * ∑ y, fourierCoeff n f y * star (fourierCoeff n g y) := by
  have hstar (x) : star (g x) = ∑ z, star (fourierCoeff n g z) * star (torusChar n z x) := by
    conv_lhs => rw [← fourier_inversion n g x]
    simp_rw [star_sum, star_mul, mul_comm (star (torusChar n _ x))]
  rw [show ∑ x, f x * star (g x) = ∑ y, ∑ z, fourierCoeff n f y * star (fourierCoeff n g z) *
      ∑ x, torusChar n y x * star (torusChar n z x) by
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [← fourier_inversion n f x, hstar x]]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp_rw [sum_torusChar_mul_conj, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul]; ring

/-- Parseval's squared-norm identity on `(i : Fin d) → ZMod (n i)`. -/
theorem parseval_sq (f : ((i : Fin d) → ZMod (n i)) → ℂ) :
    ∑ x, ‖f x‖ ^ 2 = (∏ i : Fin d, (n i : ℝ)) * ∑ y, ‖fourierCoeff n f y‖ ^ 2 := by
  have h := congrArg Complex.re (parseval_inner n f f)
  have hnorm : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    simpa [Complex.star_def] using Complex.mul_conj' z
  rw [show (∏ i : Fin d, (n i : ℂ)) = ((∏ i : Fin d, (n i : ℝ) : ℝ) : ℂ) by push_cast; rfl] at h
  simpa only [hnorm, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] using h

end Fourier

/-! ### Adjacency matrix `stepMatrix`, King's graph, and Kronecker product decomposition -/

/-- Adjacency-step operator on `(i : Fin d) → ZMod (n i)` over `{-1, 0, 1}^d \ {0}`. -/
def stepMatrix {d : ℕ} (n : Fin d → ℕ) :
    Matrix ((i : Fin d) → ZMod (n i)) ((i : Fin d) → ZMod (n i)) ℂ :=
  Matrix.of fun x z ↦ ∑ v ∈ stepVectors d, if z = x + castStep n v then (1 : ℂ) else 0

theorem stepMatrix_def {d : ℕ} (n : Fin d → ℕ) :
    stepMatrix n =
      Matrix.of fun x z ↦ ∑ v ∈ stepVectors d, if z = x + castStep n v then (1 : ℂ) else 0 := by
  rw [stepMatrix]

@[simp] theorem stepMatrix_apply {d : ℕ} (n : Fin d → ℕ) (x z : (i : Fin d) → ZMod (n i)) :
    stepMatrix n x z = ∑ v ∈ stepVectors d, if z = x + castStep n v then (1 : ℂ) else 0 := by
  rw [stepMatrix_def, Matrix.of_apply]

/-- Reality of every entry of `stepMatrix n`. -/
theorem stepMatrix_re_ofReal {d : ℕ} (n : Fin d → ℕ) (x z : (i : Fin d) → ZMod (n i)) :
    ((stepMatrix n x z).re : ℂ) = stepMatrix n x z := by
  rw [stepMatrix_apply, Complex.re_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- Symmetry of `stepMatrix n` under matrix transpose. -/
theorem stepMatrix_transpose {d : ℕ} (n : Fin d → ℕ) : (stepMatrix n)ᵀ = stepMatrix n := by
  ext x z; simp only [Matrix.transpose_apply, stepMatrix_apply]
  refine Finset.sum_bij (fun v _ ↦ -v) (fun _ hv ↦ neg_mem_stepVectors.2 hv)
    (fun _ _ _ _ h ↦ neg_inj.1 h) (fun w hw ↦ ⟨-w, neg_mem_stepVectors.2 hw, neg_neg w⟩)
    fun v _ ↦ by simp only [castStep_neg, show x = z + castStep n v ↔ z = x + -castStep n v from
      ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩]

/-- Self-adjointness of `stepMatrix n` under conjugate transpose. -/
theorem stepMatrix_conjTranspose {d : ℕ} (n : Fin d → ℕ) : (stepMatrix n)ᴴ = stepMatrix n := by
  ext x z; rw [Matrix.conjTranspose_apply, ← stepMatrix_re_ofReal n z x, Complex.star_def,
    Complex.conj_ofReal, stepMatrix_re_ofReal]
  simpa [Matrix.transpose_apply] using congrFun (congrFun (stepMatrix_transpose n) x) z

/-- `stepMatrix n` is Hermitian. -/
theorem stepMatrix_isHermitian {d : ℕ} (n : Fin d → ℕ) : (stepMatrix n).IsHermitian :=
  stepMatrix_conjTranspose n

/-- The King's graph on the discrete torus `(i : Fin d) → ZMod (n i)`. -/
def torusKingGraph {d : ℕ} (n : Fin d → ℕ) : SimpleGraph ((i : Fin d) → ZMod (n i)) where
  Adj x z := x ≠ z ∧ ∃ v ∈ stepVectors d, z = x + castStep n v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨v, hv, heq⟩ := h.2
    ⟨-v, neg_mem_stepVectors.2 hv, by rw [heq, castStep_neg]; abel⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem torusKingGraph_adj {d : ℕ} (n : Fin d → ℕ) (x z : (i : Fin d) → ZMod (n i)) :
    (torusKingGraph n).Adj x z ↔ x ≠ z ∧ ∃ v ∈ stepVectors d, z = x + castStep n v := Iff.rfl

/-- Decidability of adjacency in `torusKingGraph n`. -/
instance instDecidableRelTorusKingGraphAdj {d : ℕ} (n : Fin d → ℕ) :
    DecidableRel (torusKingGraph n).Adj := fun x z ↦ by
  rw [torusKingGraph_adj]; exact inferInstance

/-- Identification of `stepMatrix n` with `(torusKingGraph n).adjMatrix ℂ` whenever every side
length `n i` is at least `3`. -/
theorem stepMatrix_eq_adjMatrix_of_three_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 3 ≤ n i) :
    stepMatrix n = (torusKingGraph n).adjMatrix ℂ := by
  ext x z; rw [stepMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases hadj : (torusKingGraph n).Adj x z
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hadj h]
    rcases (torusKingGraph_adj n x z).1 hadj with ⟨_, v₀, hv₀, rfl⟩
    rw [Finset.sum_eq_single v₀
      (fun v hv hvne ↦ ite_eq_right_iff.2 fun heq ↦
        absurd (castStep_injOn_stepVectors hn hv hv₀ (add_left_cancel heq.symm)) hvne)
      fun h ↦ absurd hv₀ h]; simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hadj]
    refine Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.2 fun heq ↦ ?_
    refine absurd ((torusKingGraph_adj n x z).2 ⟨?_, v, hv, heq⟩) hadj
    rintro rfl
    exact castStep_ne_zero_of_mem_stepVectors (n := n) (fun i ↦ by have := hn i; omega) hv
      (by simpa using congrArg (fun w : (i : Fin d) → ZMod (n i) ↦ w - x) heq.symm)

/-- Adjacency matrix of `SimpleGraph.cycleGraph m` reindexed to `ZMod m`. -/
def cycleAdjZMod (m : ℕ) [NeZero m] : Matrix (ZMod m) (ZMod m) ℂ :=
  ((SimpleGraph.cycleGraph m).adjMatrix ℂ).reindex
    (ZMod.finEquiv m).toEquiv (ZMod.finEquiv m).toEquiv

theorem cycleAdjZMod_def (m : ℕ) [NeZero m] :
    cycleAdjZMod m = ((SimpleGraph.cycleGraph m).adjMatrix ℂ).reindex
      (ZMod.finEquiv m).toEquiv (ZMod.finEquiv m).toEquiv := by rw [cycleAdjZMod]

theorem cycleAdjZMod_apply (m : ℕ) [NeZero m] (a b : ZMod m) :
    cycleAdjZMod m a b = if (SimpleGraph.cycleGraph m).Adj
      ((ZMod.finEquiv m).symm a) ((ZMod.finEquiv m).symm b) then (1 : ℂ) else 0 := by
  rw [cycleAdjZMod_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    SimpleGraph.adjMatrix_apply]; rfl

/-- Iterated `d`-fold Kronecker power of a square matrix `A`. -/
def iterKronecker {α R : Type*} [Mul R] [One R] :
    (d : ℕ) → Matrix α α R → Matrix (Fin d → α) (Fin d → α) R
  | 0, _ => Matrix.of fun _ _ ↦ 1
  | d + 1, A => Matrix.reindex (Fin.consEquiv fun _ : Fin (d + 1) ↦ α)
      (Fin.consEquiv fun _ : Fin (d + 1) ↦ α) (Matrix.kronecker A (iterKronecker d A))

theorem iterKronecker_zero {α R : Type*} [Mul R] [One R] (A : Matrix α α R) :
    iterKronecker 0 A = Matrix.of fun _ _ ↦ 1 := by rw [iterKronecker]

theorem iterKronecker_succ {α R : Type*} [Mul R] [One R] (d : ℕ) (A : Matrix α α R) :
    iterKronecker (d + 1) A =
      Matrix.reindex (Fin.consEquiv fun _ : Fin (d + 1) ↦ α)
        (Fin.consEquiv fun _ : Fin (d + 1) ↦ α) (Matrix.kronecker A (iterKronecker d A)) := by
  rw [iterKronecker]

@[simp] theorem iterKronecker_apply {α R : Type*} [CommMonoid R] (d : ℕ) (A : Matrix α α R)
    (x z : Fin d → α) : iterKronecker d A x z = ∏ i : Fin d, A (x i) (z i) := by
  induction d with
  | zero => rw [iterKronecker_zero, Matrix.of_apply, Finset.prod_eq_one]; intro i; exact i.elim0
  | succ d ih => rw [iterKronecker_succ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kronecker, Matrix.kroneckerMap_apply, ih, Fin.prod_univ_succ]; rfl

private lemma zmod_pm1_distinct {m : ℕ} (hm : 3 ≤ m) :
    (-1 : ZMod m) ≠ 0 ∧ (0 : ZMod m) ≠ 1 ∧ (-1 : ZMod m) ≠ 1 := by
  have : NeZero m := ⟨by omega⟩; have : Fact (1 < m) := ⟨by omega⟩
  refine ⟨by simp [neg_eq_zero], by simp [zero_ne_one], fun h ↦ ?_⟩
  have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod m) = 0 by
    rw [Nat.cast_ofNat]; linear_combination -h)
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega

private lemma cycleAdjZMod_add_one_apply {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a b : ZMod m) :
    (cycleAdjZMod m + 1) a b =
      ∑ t ∈ ({-1, 0, 1} : Finset ℤ), if b = a + (t : ZMod m) then (1 : ℂ) else 0 := by
  have hdist := zmod_pm1_distinct hm
  have h12 : a + (-1 : ZMod m) ≠ a := fun h ↦ hdist.1 (by linear_combination h)
  have h13 : a + (-1 : ZMod m) ≠ a + 1 := fun h ↦ hdist.2.2 (by linear_combination h)
  have h23 : (a : ZMod m) ≠ a + 1 := fun h ↦ hdist.2.1 (by linear_combination h)
  rw [Matrix.add_apply, cycleAdjZMod_apply, Matrix.one_apply,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hval1 (x : ZMod m) : ((ZMod.finEquiv m).symm x).val = 1 ↔ x = 1 := by
    rw [← (ZMod.finEquiv m).symm.injective.eq_iff, map_one, Fin.ext_iff, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hadj : (SimpleGraph.cycleGraph m).Adj ((ZMod.finEquiv m).symm a)
      ((ZMod.finEquiv m).symm b) ↔ b = a + (-1 : ZMod m) ∨ b = a + 1 := by
    rw [SimpleGraph.cycleGraph_adj', ← map_sub, ← map_sub, hval1, hval1]
    constructor <;> exact Or.imp (fun h' ↦ by linear_combination -h')
      (fun h' ↦ by linear_combination h')
  simp only [hadj, Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero]
  by_cases hm1 : b = a + (-1 : ZMod m)
  · simp [hm1, h12, h12.symm, h13]
  · by_cases hp1 : b = a + 1
    · simp [hp1, h13.symm, h23, h23.symm]
    · by_cases h0 : a = b
      · subst h0; simp [h12.symm, h23]
      · simp [hm1, hp1, h0, Ne.symm h0]

/-- Decomposition of the symmetric torus `stepMatrix` as an iterated Kronecker product
`iterKronecker d (cycleAdjZMod m + 1) - 1` when `3 ≤ m`. -/
theorem stepMatrix_symm_eq_iterKronecker_cycle {d m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    stepMatrix (fun _ : Fin d ↦ m) = iterKronecker d (cycleAdjZMod m + 1) - 1 := by
  refine eq_sub_iff_add_eq.2 ?_; ext x z
  rw [Matrix.add_apply, stepMatrix_apply, Matrix.one_apply, iterKronecker_apply]
  simp_rw [cycleAdjZMod_add_one_apply hm, Finset.prod_univ_sum]
  simp_rw [fun v : Fin d → ℤ ↦ show
      (∏ i : Fin d, if z i = x i + (v i : ZMod m) then (1 : ℂ) else 0) =
        if z = x + castStep (fun _ : Fin d ↦ m) v then (1 : ℂ) else 0 by
    by_cases hv : z = x + castStep (fun _ : Fin d ↦ m) v
    · simp [hv]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hv]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.2 fun h ↦ absurd (by simpa [castStep_apply] using h) hi)]
  rw [stepVectors_def, add_comm, show (if x = z then (1 : ℂ) else 0) =
      if z = x + castStep (fun _ : Fin d ↦ m) 0 then 1 else 0 by
    rw [castStep_zero, add_zero]; exact if_congr eq_comm rfl rfl]
  exact Finset.add_sum_erase (Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ))
    (fun v ↦ if z = x + castStep (fun _ : Fin d ↦ m) v then (1 : ℂ) else 0)
    (by simp [Fintype.mem_piFinset])

/-! ### Eigenvalues and level-set binomial identity -/

/-- Explicit eigenvalue of `stepMatrix n` on the character `torusChar n y`. -/
noncomputable def torusEig {d : ℕ} (n : Fin d → ℕ) (y : (i : Fin d) → ZMod (n i)) : ℝ :=
  -1 + ∏ i : Fin d, (1 + 2 * Real.cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ)))

theorem torusEig_def {d : ℕ} (n : Fin d → ℕ) (y : (i : Fin d) → ZMod (n i)) :
    torusEig n y =
      -1 + ∏ i : Fin d, (1 + 2 * Real.cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))) := by
  rw [torusEig]

private lemma sum_pm1_stdAddChar {m : ℕ} [NeZero m] (a : ZMod m) :
    ∑ t ∈ ({-1, 0, 1} : Finset ℤ), ZMod.stdAddChar (a * (t : ZMod m)) =
      ((1 + 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hexp : ∀ s : ℤ, ZMod.stdAddChar (a * (s : ZMod m)) =
      Complex.exp ((s : ℂ) * ((2 * Real.pi * (a.val : ℝ) / (m : ℝ) : ℝ) * Complex.I)) :=
    fun s ↦ by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast a.val, ← Int.cast_mul]
      rw [ZMod.stdAddChar_coe]; push_cast; congr 1; ring
  have hcos := Complex.two_cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ) : ℝ)
  rw [← Complex.ofReal_cos] at hcos; rw [hexp (-1), hexp 0, hexp 1]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul,
    neg_one_mul, ← neg_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  linear_combination -hcos

/-- Each character `torusChar n y` is an eigenvector of `stepMatrix n` with eigenvalue
`torusEig n y`. -/
theorem stepMatrix_mulVec_torusChar {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (y : (i : Fin d) → ZMod (n i)) :
    stepMatrix n *ᵥ torusChar n y = (torusEig n y : ℂ) • torusChar n y := by
  ext x; rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ z, stepMatrix n x z * torusChar n y z =
      (∑ v ∈ stepVectors d, torusChar n y (castStep n v)) * torusChar n y x by
    simp_rw [stepMatrix_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, torusChar_add, mul_comm]]
  congr 1
  have hbox : ∑ v ∈ Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ),
        torusChar n y (castStep n v) = 1 + ∑ v ∈ stepVectors d, torusChar n y (castStep n v) := by
    rw [← torusChar_zero n y, ← castStep_zero n, stepVectors_def]
    exact (Finset.add_sum_erase _ _ (by simp [Fintype.mem_piFinset])).symm
  have hprod : ∑ v ∈ Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ),
        torusChar n y (castStep n v) = (torusEig n y : ℂ) + 1 := by
    rw [torusEig_def, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_prod, neg_add_cancel_comm]
    simp_rw [← sum_pm1_stdAddChar, Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [torusChar_apply]
  linear_combination hprod - hbox

/-- Multiplicity of residue `k : Fin m` among the coordinates of `y : Fin d → ZMod m`. -/
def levelCount {d m : ℕ} (y : Fin d → ZMod m) (k : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ y i = (k : ZMod m)).card

theorem levelCount_def {d m : ℕ} (y : Fin d → ZMod m) (k : Fin m) :
    levelCount y k = (Finset.univ.filter fun i : Fin d ↦ y i = (k : ZMod m)).card := by
  rw [levelCount]

/-- Double-binomial trinomial identity used in the level-set eigenvalue computation. -/
theorem trinomial_sum_zpow (b k : ℕ) {ω : ℂ} (hω : ω ≠ 0) :
    ∑ i ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (b - i + 1),
      ((b.choose i : ℂ) * ((b - i).choose j : ℂ)) *
        ω ^ ((k : ℤ) * ((i : ℤ) - (j : ℤ))) =
      (1 + ω ^ k + ω ^ (-(k : ℤ))) ^ b := by
  have hinner : ∀ i ∈ Finset.range (b + 1),
      ∑ j ∈ Finset.range (b - i + 1), ((b.choose i : ℂ) * ((b - i).choose j : ℂ)) *
          ω ^ ((k : ℤ) * ((i : ℤ) - (j : ℤ))) =
        (ω ^ k) ^ i * (1 + ω ^ (-(k : ℤ))) ^ (b - i) * (b.choose i : ℂ) := fun i _ ↦ by
    simp_rw [fun j : ℕ ↦ show ω ^ ((k : ℤ) * ((i : ℤ) - (j : ℤ))) =
        (ω ^ k) ^ i * (ω ^ (-(k : ℤ))) ^ j by
      rw [show (k : ℤ) * ((i : ℤ) - (j : ℤ)) = (k : ℤ) * (i : ℤ) + -(k : ℤ) * (j : ℤ) by ring,
        zpow_add₀ hω, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast]]
    rw [← show ∑ j ∈ Finset.range (b - i + 1), (ω ^ (-(k : ℤ))) ^ j * (1 : ℂ) ^ (b - i - j) *
        ((b - i).choose j : ℂ) = (1 + ω ^ (-(k : ℤ))) ^ (b - i) by rw [add_comm (1 : ℂ), add_pow],
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hinner, ← add_pow (ω ^ k) (1 + ω ^ (-(k : ℤ))) b]; ring_nf

/-- Level-set product formula expressing the symmetric torus eigenvalue `torusEig` in terms of
coordinate residue multiplicities `levelCount y k`. -/
theorem torusEig_symm_eq_prod_pow {d m : ℕ} [NeZero m] (y : Fin d → ZMod m) :
    torusEig (fun _ : Fin d ↦ m) y = -1 + ∏ k : Fin m,
      (1 + 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ))) ^ levelCount y k := by
  rw [torusEig_def]; congr 1
  let g : Fin d → Fin m := fun i ↦ ⟨(y i).val, ZMod.val_lt (y i)⟩
  rw [← Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin d)))
    (t := (Finset.univ : Finset (Fin m))) (g := g) (fun _ _ ↦ Finset.mem_univ _)
    fun k ↦ 1 + 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (m : ℝ))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_const, levelCount_def, show (Finset.univ.filter fun i : Fin d ↦ g i = k) =
      Finset.univ.filter fun i : Fin d ↦ y i = (k : ZMod m) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff]
    exact ⟨fun h ↦ by simpa [ZMod.natCast_zmod_val] using congrArg (fun t : ℕ ↦ (t : ZMod m)) h,
      fun h ↦ by rw [h, ZMod.val_natCast_of_lt k.isLt]⟩]

/-! ### Spectral lower bound and quadratic form rigidity -/

/-- Evaluation of `torusEig n 0` at the zero frequency as `(3 : ℝ) ^ d - 1`. -/
theorem torusEig_zero {d : ℕ} (n : Fin d → ℕ) : torusEig n 0 = (3 : ℝ) ^ d - 1 := by
  rw [torusEig_def]; simp [Real.cos_zero]; norm_num; ring

private lemma zpow_sub_one_eq_nat {d : ℕ} (hd : 1 ≤ d) :
    (3 : ℝ) ^ ((d : ℤ) - 1) = (3 : ℝ) ^ (d - 1) := by
  rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast]

private lemma prod_abs_le_three_pow {d : ℕ} {c : Fin d → ℝ}
    (hc_lo : ∀ i, -1 ≤ c i) (hc_hi : ∀ i, c i ≤ 3) (s : Finset (Fin d)) :
    ∏ i ∈ s, |c i| ≤ (3 : ℝ) ^ s.card := by
  simpa [Finset.prod_const] using Finset.prod_le_prod₀ (s := s) (fun _ _ ↦ abs_nonneg _)
    (fun j _ ↦ abs_le.2 ⟨by linarith [hc_lo j], hc_hi j⟩)

private lemma prod_ge_neg_three_pow {d : ℕ} {c : Fin d → ℝ}
    (hc_lo : ∀ i, -1 ≤ c i) (hc_hi : ∀ i, c i ≤ 3) :
    -((3 : ℝ) ^ ((d : ℤ) - 1)) ≤ ∏ i : Fin d, c i := by
  by_cases hneg : ∃ r : Fin d, c r < 0
  · obtain ⟨r, hr⟩ := hneg; rw [zpow_sub_one_eq_nat r.pos]
    exact (abs_le.1 (by
      have hcr : |c r| ≤ 1 := abs_le.2 ⟨hc_lo r, by linarith⟩
      have hrest : ∏ j ∈ Finset.univ.erase r, |c j| ≤ (3 : ℝ) ^ (d - 1) := by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ r)] using
          prod_abs_le_three_pow hc_lo hc_hi (Finset.univ.erase r)
      rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ r), abs_mul, Finset.abs_prod]
      nlinarith [Finset.prod_nonneg (s := Finset.univ.erase r) (f := fun j ↦ |c j|)
        fun _ _ ↦ abs_nonneg _])).1
  · push Not at hneg
    linarith [Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ hneg i,
      show (0 : ℝ) ≤ (3 : ℝ) ^ ((d : ℤ) - 1) by positivity]

private lemma prod_eq_neg_three_pow_iff {d : ℕ} {c : Fin d → ℝ}
    (hc_lo : ∀ i, -1 ≤ c i) (hc_hi : ∀ i, c i ≤ 3) :
    ∏ i : Fin d, c i = -((3 : ℝ) ^ ((d : ℤ) - 1)) ↔
      ∃ r : Fin d, c r = -1 ∧ ∀ j ≠ r, c j = 3 := by
  constructor
  · intro hprod
    obtain ⟨r, hr⟩ : ∃ r : Fin d, c r < 0 := by
      by_contra h; push Not at h
      linarith [Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ h i,
        show (0 : ℝ) < (3 : ℝ) ^ ((d : ℤ) - 1) by positivity]
    rw [zpow_sub_one_eq_nat r.pos] at hprod
    let P : ℝ := ∏ j ∈ Finset.univ.erase r, |c j|
    have hP_le : P ≤ (3 : ℝ) ^ (d - 1) := by
      simpa [P, Finset.card_erase_of_mem (Finset.mem_univ r)] using
        prod_abs_le_three_pow hc_lo hc_hi (Finset.univ.erase r)
    have hmul : |c r| * P = (3 : ℝ) ^ (d - 1) := by
      simpa [P, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ (d - 1)),
        ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ r), abs_mul,
        Finset.abs_prod] using congrArg abs hprod
    have hP_eq : P = (3 : ℝ) ^ (d - 1) := le_antisymm hP_le (by
      have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [abs_le.2 ⟨hc_lo r, by linarith⟩])
    have hcr_eq : |c r| = 1 := mul_right_cancel₀ (by positivity : (3 : ℝ) ^ (d - 1) ≠ 0)
      (by rw [← hP_eq, hmul, one_mul, hP_eq])
    refine ⟨r, by rw [abs_of_neg hr] at hcr_eq; linarith, fun j hj ↦ ?_⟩
    have hj_mem : j ∈ Finset.univ.erase r := Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
    have hd2 : 1 < d := by simpa using Fintype.one_lt_card_iff.2 ⟨r, j, hj.symm⟩
    have hQ_le : ∏ k ∈ (Finset.univ.erase r).erase j, |c k| ≤ (3 : ℝ) ^ (d - 2) := by
      simpa [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ r),
        show d - 1 - 1 = d - 2 by omega] using
        prod_abs_le_three_pow hc_lo hc_hi ((Finset.univ.erase r).erase j)
    have hPQ : |c j| * ∏ k ∈ (Finset.univ.erase r).erase j, |c k| = (3 : ℝ) * 3 ^ (d - 2) := by
      rw [Finset.mul_prod_erase (Finset.univ.erase r) (fun k ↦ |c k|) hj_mem]
      change P = _; rw [hP_eq, ← pow_succ']; congr 1; omega
    have hcj_eq : |c j| = 3 := le_antisymm (abs_le.2 ⟨by linarith [hc_lo j], hc_hi j⟩)
      (le_of_mul_le_mul_right
        (hPQ ▸ mul_le_mul_of_nonneg_left hQ_le (abs_nonneg _)) (by positivity))
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 hcj_eq with h | h <;> linarith [hc_lo j]
  · rintro ⟨r, hr, hj⟩
    rw [zpow_sub_one_eq_nat r.pos, ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ r), hr,
      Finset.prod_congr rfl fun j hjm ↦ hj j (Finset.mem_erase.1 hjm).1, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; ring

/-- Universal spectral lower bound `-(1 : ℝ) - (3 : ℝ) ^ ((d : ℤ) - 1) ≤ torusEig n y`. -/
theorem torusEig_ge {d : ℕ} (n : Fin d → ℕ) (y : (i : Fin d) → ZMod (n i)) :
    -(1 : ℝ) - (3 : ℝ) ^ ((d : ℤ) - 1) ≤ torusEig n y := by
  rw [torusEig_def]
  linarith [prod_ge_neg_three_pow
    (c := fun i ↦ 1 + 2 * Real.cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ)))
    (fun i ↦ by linarith [Real.neg_one_le_cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))])
    (fun i ↦ by linarith [Real.cos_le_one (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))])]

private lemma one_add_two_cos_eq_neg_one_iff {m : ℕ} [NeZero m] (a : ZMod m) :
    1 + 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) = -1 ↔
      Even m ∧ a.val * 2 = m := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 (by linarith : Real.cos _ = -1)
    have hk' : 1 + 2 * (k : ℝ) = 2 * (a.val : ℝ) / (m : ℝ) :=
      mul_left_cancel₀ Real.pi_pos.ne' (by ring_nf at hk ⊢; linarith)
    have hlo : (0 : ℝ) ≤ 2 * (a.val : ℝ) / (m : ℝ) := by positivity
    have hhi : 2 * (a.val : ℝ) / (m : ℝ) < 2 :=
      (div_lt_iff₀ hm).2 (by linarith [show (a.val : ℝ) < m from Nat.cast_lt.2 (ZMod.val_lt a)])
    have hk0 : k = 0 := by
      have : (-1 : ℤ) < 2 * k + 1 := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * k + 1)
      have : (2 * k : ℤ) < 1 := by exact_mod_cast (by linarith : 2 * (k : ℝ) < 1)
      omega
    subst hk0; simp only [Int.cast_zero, mul_zero, add_zero] at hk'
    have heqN : a.val * 2 = m := by
      exact_mod_cast (by linarith [(div_eq_iff hm.ne').1 hk'.symm] : (a.val : ℝ) * 2 = m)
    exact ⟨⟨a.val, by omega⟩, heqN⟩
  · rintro ⟨_, hmul⟩
    have hR : (a.val : ℝ) * 2 = (m : ℝ) := by exact_mod_cast hmul
    rw [show 2 * Real.pi * (a.val : ℝ) / (m : ℝ) = Real.pi by field_simp [hm.ne']; linarith,
      Real.cos_pi]; norm_num

private lemma one_add_two_cos_eq_three_iff {m : ℕ} [NeZero m] (a : ZMod m) :
    1 + 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) = 3 ↔ a = 0 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hpi := Real.pi_pos; have ha_lt : (a.val : ℝ) < m := Nat.cast_lt.2 (ZMod.val_lt a)
  rw [show 1 + 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) = 3 ↔
      Real.cos (2 * Real.pi * (a.val : ℝ) / (m : ℝ)) = 1 from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [show 0 ≤ 2 * Real.pi * (a.val : ℝ) / (m : ℝ) by positivity])
      (by rw [div_lt_iff₀ hm]; nlinarith)]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : 2 * Real.pi * (a.val : ℝ) = 0 := (div_eq_zero_iff.1 h).resolve_right hm.ne'
  exact (ZMod.val_eq_zero a).1 (by exact_mod_cast (mul_eq_zero.1 h0).resolve_left (by positivity))

/-- Characterization of equality in `torusEig_ge`: `torusEig n y` equals `-1 - 3^((d : ℤ) - 1)`
iff some `n r` is even with `(y r).val * 2 = n r` and all other coordinates of `y` vanish. -/
theorem torusEig_eq_iff {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (y : (i : Fin d) → ZMod (n i)) :
    torusEig n y = -(1 : ℝ) - (3 : ℝ) ^ ((d : ℤ) - 1) ↔
      ∃ r : Fin d, Even (n r) ∧ (y r).val * 2 = n r ∧ ∀ j ≠ r, y j = 0 := by
  rw [torusEig_def,
    show -1 + ∏ i : Fin d, (1 + 2 * Real.cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))) =
          -(1 : ℝ) - (3 : ℝ) ^ ((d : ℤ) - 1) ↔
        ∏ i : Fin d, (1 + 2 * Real.cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))) =
          -((3 : ℝ) ^ ((d : ℤ) - 1)) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    prod_eq_neg_three_pow_iff
      (fun i ↦ by linarith [Real.neg_one_le_cos (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))])
      (fun i ↦ by linarith [Real.cos_le_one (2 * Real.pi * ((y i).val : ℝ) / (n i : ℝ))])]
  refine exists_congr fun r ↦ ?_
  rw [one_add_two_cos_eq_neg_one_iff]; simp only [one_add_two_cos_eq_three_iff, and_assoc]

/-- Expansion of the real quadratic form of `stepMatrix n` as a double sum over torus points `x`
and step vectors `v ∈ stepVectors d`. -/
theorem quadForm_eq_sum_stepVectors {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (f : ((i : Fin d) → ZMod (n i)) → ℝ) :
    (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) =
      ∑ x, ∑ v ∈ stepVectors d, f x * f (x + castStep n v) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [fun z ↦ show (stepMatrix n x z).re =
      ∑ v ∈ stepVectors d, if z = x + castStep n v then (1 : ℝ) else 0 by
    rw [stepMatrix_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by simp [Finset.sum_ite_eq']

private lemma fourierCoeff_stepMatrix_mulVec {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (f : ((i : Fin d) → ZMod (n i)) → ℂ) (y : (i : Fin d) → ZMod (n i)) :
    fourierCoeff n (stepMatrix n *ᵥ f) y = (torusEig n y : ℂ) * fourierCoeff n f y := by
  have hconj : ∀ z, ∑ x, stepMatrix n z x * star (torusChar n y x) =
      (torusEig n y : ℂ) * star (torusChar n y z) := fun z ↦ by
    have h0 := congrArg star (congrFun (stepMatrix_mulVec_torusChar n y) z)
    rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, star_sum] at h0
    simp_rw [fun x ↦ show star (stepMatrix n z x * torusChar n y x) =
        stepMatrix n z x * star (torusChar n y x) by
      rw [star_mul, mul_comm, ← stepMatrix_re_ofReal n z x, Complex.star_def,
        Complex.conj_ofReal]] at h0
    exact h0.trans (by rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm])
  have htr (x z) : stepMatrix n x z = stepMatrix n z x := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (stepMatrix_transpose n) z) x
  simp only [fourierCoeff_apply, Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [fun x z ↦ show stepMatrix n x z * f z * star (torusChar n y x) =
      f z * (stepMatrix n z x * star (torusChar n y x)) by rw [htr]; ring,
    ← Finset.mul_sum, hconj, mul_left_comm (f _), ← Finset.mul_sum]; ring

/-- Spectral representation of the real quadratic form of `stepMatrix n` in terms of Fourier
coefficients and eigenvalues `torusEig n y`. -/
theorem quadForm_eq_fourier {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (f : ((i : Fin d) → ZMod (n i)) → ℝ) :
    (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) =
      (∏ i : Fin d, (n i : ℝ)) *
        ∑ y, ‖fourierCoeff n (fun x ↦ (f x : ℂ)) y‖ ^ 2 * torusEig n y := by
  let fc : ((i : Fin d) → ZMod (n i)) → ℂ := fun x ↦ (f x : ℂ)
  have hlhs : ((∑ x, ∑ z, f x * (stepMatrix n x z).re * f z : ℝ) : ℂ) =
      ∑ x, (stepMatrix n *ᵥ fc) x * star (fc x) := by
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, stepMatrix_re_ofReal,
      Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [fc, mul_comm, mul_left_comm]
  refine Complex.ofReal_inj.1 ?_; rw [hlhs, parseval_inner]
  simp_rw [fourierCoeff_stepMatrix_mulVec, mul_assoc, fun y ↦ show
    fourierCoeff n fc y * star (fourierCoeff n fc y) = ((‖fourierCoeff n fc y‖ ^ 2 : ℝ) : ℂ) by
    simpa [Complex.star_def] using Complex.mul_conj' (fourierCoeff n fc y)]
  push_cast; exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private lemma sum_norm_sq_fourierCoeff_eq_one {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (f : ((i : Fin d) → ZMod (n i)) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ y, ‖fourierCoeff n (fun x ↦ (f x : ℂ)) y‖ ^ 2 = 1 := by
  have hpars := parseval_sq n (fun x ↦ (f x : ℂ))
  have hlhs : ∑ x : (i : Fin d) → ZMod (n i), ‖(f x : ℂ)‖ ^ 2 = ∏ i : Fin d, (n i : ℝ) := by
    simp_rw [fun x ↦ show ‖(f x : ℂ)‖ ^ 2 = 1 by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; rcases hf x with h | h <;> simp [h],
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, nsmul_eq_mul, mul_one,
      Nat.cast_prod]
  rw [hlhs] at hpars; exact mul_left_cancel₀ (prod_natCast_pos_real n).ne' (by linarith)

/-- Spectral lower bound on the quadratic form of `stepMatrix n` for `{1, -1}`-valued functions
`f`. -/
theorem quadForm_ge {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (f : ((i : Fin d) → ZMod (n i)) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    -((1 + (3 : ℝ) ^ ((d : ℤ) - 1)) * ∏ i : Fin d, (n i : ℝ)) ≤
      ∑ x, ∑ z, f x * (stepMatrix n x z).re * f z := by
  rw [quadForm_eq_fourier]
  have hsum1 := sum_norm_sq_fourierCoeff_eq_one n f hf
  have hsum : -(1 + (3 : ℝ) ^ ((d : ℤ) - 1)) ≤
      ∑ y, ‖fourierCoeff n (fun x ↦ (f x : ℂ)) y‖ ^ 2 * torusEig n y := by
    rw [← mul_one (-(1 + (3 : ℝ) ^ ((d : ℤ) - 1))), ← hsum1, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ ↦ by
      nlinarith [torusEig_ge n y, sq_nonneg ‖fourierCoeff n (fun x ↦ (f x : ℂ)) y‖]
  nlinarith [prod_natCast_pos_real n]

private noncomputable def halfMode {d : ℕ} (n : Fin d → ℕ) (r : Fin d) :
    (i : Fin d) → ZMod (n i) := Function.update 0 r ((n r / 2 : ℕ) : ZMod (n r))

private lemma torusChar_halfMode {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    {r : Fin d} (hr : Even (n r)) (x : (i : Fin d) → ZMod (n i)) :
    torusChar n (halfMode n r) x = (((-1 : ℝ) ^ (x r).val : ℝ) : ℂ) := by
  rw [torusChar_apply, Finset.prod_eq_single r (fun i _ hi ↦ by simp [halfMode, hi])
    fun h ↦ absurd (Finset.mem_univ r) h]
  simp only [halfMode, Function.update_self]
  conv_lhs => rw [← ZMod.natCast_zmod_val (x r)]
  rw [← Nat.cast_mul, ← Int.cast_natCast ((n r / 2) * (x r).val), ZMod.stdAddChar_coe]
  obtain ⟨m, hm⟩ := hr; have hn := NeZero.pos (n r)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show n r / 2 = m by omega]; push_cast
  rw [show (n r : ℂ) = (m : ℂ) + (m : ℂ) by exact_mod_cast hm,
    show 2 * Real.pi * Complex.I * ((m : ℂ) * ((x r).val : ℂ)) / ((m : ℂ) + (m : ℂ)) =
      ((x r).val : ℂ) * (Real.pi * Complex.I) by field_simp [hm_ne]; ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma halfMode_spec {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    {r : Fin d} (hr : Even (n r)) :
    (halfMode n r r).val * 2 = n r ∧ ∀ j ≠ r, halfMode n r j = 0 := by
  have hlt := Nat.div_lt_self (NeZero.pos (n r)) (by decide : 1 < 2); obtain ⟨m, hm⟩ := hr
  refine ⟨?_, fun j hj ↦ by simp [halfMode, hj]⟩
  simp only [halfMode, Function.update_self, ZMod.val_natCast_of_lt hlt]; omega

private lemma eq_halfMode_of_eig {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    {y : (i : Fin d) → ZMod (n i)} {r : Fin d}
    (hval : (y r).val * 2 = n r) (hj : ∀ j ≠ r, y j = 0) : y = halfMode n r := by
  ext i; by_cases hir : i = r
  · subst hir
    rw [← ZMod.natCast_zmod_val (y i), show (y i).val = n i / 2 by omega]; simp [halfMode]
  · simp [halfMode, hir, hj i hir]

private lemma halfMode_injOn {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)] :
    Set.InjOn (halfMode n) {r : Fin d | Even (n r)} := fun r₁ hr₁ r₂ _ h ↦ by
  by_contra hne
  have h1 := congrArg ZMod.val (congrFun h r₁)
  simp only [halfMode, Function.update_self, Function.update_of_ne hne, Pi.zero_apply,
    ZMod.val_zero, ZMod.val_natCast_of_lt
      (Nat.div_lt_self (NeZero.pos (n r₁)) (by decide : 1 < 2))] at h1
  obtain ⟨m, hm⟩ := hr₁; have := NeZero.pos (n r₁); omega

/-- Rigidity characterization for equality in `quadForm_ge`: equality holds iff some side
length `n r` is even and `{x | f x = 1}` is a single parity coset `(x r).val % 2 = ε.val`. -/
theorem quadForm_eq_iff {d : ℕ} (n : Fin d → ℕ) [∀ i, NeZero (n i)]
    (f : ((i : Fin d) → ZMod (n i)) → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∑ x, ∑ z, f x * (stepMatrix n x z).re * f z) =
        -((1 + (3 : ℝ) ^ ((d : ℤ) - 1)) * ∏ i : Fin d, (n i : ℝ)) ↔
      ∃ (r : Fin d) (ε : ZMod 2), Even (n r) ∧ ∀ x, f x = 1 ↔ (x r).val % 2 = ε.val := by
  let fc : ((i : Fin d) → ZMod (n i)) → ℂ := fun x ↦ (f x : ℂ)
  let a := fourierCoeff n fc
  have hsum1 : ∑ y, ‖a y‖ ^ 2 = 1 := sum_norm_sq_fourierCoeff_eq_one n f hf
  constructor
  · intro hquad; rw [quadForm_eq_fourier] at hquad
    have hmul : ∑ y, ‖a y‖ ^ 2 * torusEig n y = -(1 + (3 : ℝ) ^ ((d : ℤ) - 1)) :=
      mul_left_cancel₀ (prod_natCast_pos_real n).ne' (by linarith)
    have hzero : ∑ y, ‖a y‖ ^ 2 * (torusEig n y + (1 + (3 : ℝ) ^ ((d : ℤ) - 1))) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rw [hmul, hsum1]; ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (sq_nonneg _) (by linarith [torusEig_ge n y])).1 hzero
    have hsupp : ∀ y, a y ≠ 0 → ∃ r : Fin d, Even (n r) ∧ y = halfMode n r := fun y hy ↦ by
      rcases mul_eq_zero.1 (hall y (Finset.mem_univ y)) with hsq | heig
      · exact absurd (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)) hy
      · obtain ⟨r, hr, hval, hj⟩ := (torusEig_eq_iff n y).1 (by linarith)
        exact ⟨r, hr, eq_halfMode_of_eig n hval hj⟩
    let S : Finset (Fin d) := Finset.univ.filter fun r ↦ Even (n r) ∧ a (halfMode n r) ≠ 0
    let c : Fin d → ℝ := fun r ↦ (a (halfMode n r)).re
    have hreal : ∀ r, Even (n r) → a (halfMode n r) = (c r : ℂ) := fun r hr ↦ by
      have ha_eq : a (halfMode n r) =
          (((∏ i : Fin d, (n i : ℝ))⁻¹ * ∑ x, f x * (-1 : ℝ) ^ (x r).val : ℝ) : ℂ) := by
        simp only [a, fourierCoeff_apply, fc]
        simp_rw [torusChar_halfMode n hr, Complex.star_def, Complex.conj_ofReal]; push_cast; rfl
      dsimp [c]; rw [ha_eq, Complex.ofReal_re]
    have hc_ne : ∀ r ∈ S, c r ≠ 0 := fun r hr hcr ↦ (Finset.mem_filter.1 hr).2.2 (by
      rw [hreal r (Finset.mem_filter.1 hr).2.1, hcr, Complex.ofReal_zero])
    have hsum_S : ∀ {M : Type} [AddCommMonoid M] (g : ((i : Fin d) → ZMod (n i)) → M),
        (∀ y, a y = 0 → g y = 0) → ∑ y, g y = ∑ r ∈ S, g (halfMode n r) := fun g hg ↦ by
      rw [← (Finset.sum_subset (Finset.subset_univ (S.image (halfMode n))) fun y _ hy ↦ by
        by_contra hne; have hgy0 : a y ≠ 0 := fun h0 ↦ hne (hg y h0)
        obtain ⟨r, hr, rfl⟩ := hsupp y hgy0
        exact hy (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, hgy0⟩)))]
      exact Finset.sum_image fun r₁ hr₁ r₂ hr₂ heq ↦
        halfMode_injOn n (Finset.mem_filter.1 hr₁).2.1 (Finset.mem_filter.1 hr₂).2.1 heq
    have hf_exp : ∀ x, f x = ∑ r ∈ S, c r * (-1 : ℝ) ^ (x r).val := fun x ↦ by
      have hinv := congrArg Complex.re (fourier_inversion n fc x)
      rw [hsum_S (fun y ↦ a y * torusChar n y x) (fun y hy ↦ by simp [hy]),
        Complex.re_sum] at hinv
      refine hinv.symm.trans (Finset.sum_congr rfl fun r hr ↦ ?_)
      have hr_e := (Finset.mem_filter.1 hr).2.1
      rw [hreal r hr_e, torusChar_halfMode n hr_e x, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq_S : ∑ r ∈ S, (c r) ^ 2 = 1 := by
      rw [← hsum1, hsum_S (fun y ↦ ‖a y‖ ^ 2) (fun y hy ↦ by rw [hy, norm_zero, sq, mul_zero])]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hreal r (Finset.mem_filter.1 hr).2.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    let xmax : (i : Fin d) → ZMod (n i) := fun r ↦ if 0 ≤ c r then 0 else 1
    have hsum_abs : ∑ r ∈ S, |c r| = 1 := by
      have hfx : f xmax = ∑ r ∈ S, |c r| := by
        rw [hf_exp xmax]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have : Fact (1 < n r) := ⟨by
          obtain ⟨m, hm⟩ := (Finset.mem_filter.1 hr).2.1; have := NeZero.pos (n r); omega⟩
        by_cases hcr : 0 ≤ c r
        · simp [xmax, hcr, abs_of_nonneg hcr]
        · simp [xmax, hcr, ZMod.val_one, abs_of_neg (lt_of_not_ge hcr)]
      rcases hf xmax with h | h <;>
        linarith [Finset.sum_nonneg (s := S) (f := fun r ↦ |c r|) fun _ _ ↦ abs_nonneg _]
    have hcr_one : ∀ r ∈ S, |c r| = 1 := fun r hr ↦ by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦ by
        have hle : |c s| ≤ 1 :=
          hsum_abs ▸ Finset.single_le_sum (f := fun r ↦ |c r|) (fun _ _ ↦ abs_nonneg _) hs
        rw [← sq_abs (c s)]; nlinarith [abs_nonneg (c s)]).1
        (by rw [Finset.sum_sub_distrib, hsum_abs, hsq_S, sub_self] :
          ∑ s ∈ S, (|c s| - (c s) ^ 2) = 0) r hr
      linarith [(mul_eq_zero.1 (show |c r| * (1 - |c r|) = 0 by
        rw [← sq_abs (c r)] at hall0; linarith)).resolve_left (abs_ne_zero.2 (hc_ne r hr))]
    obtain ⟨r, hrS⟩ := Finset.card_eq_one.1 (by
      exact_mod_cast (show (S.card : ℝ) = 1 by
        rw [← hsum_abs, Finset.sum_congr rfl fun r hr ↦ hcr_one r hr]; simp))
    have hr_even : Even (n r) := (Finset.mem_filter.1 (hrS ▸ Finset.mem_singleton_self r)).2.1
    have hfx_r : ∀ x, f x = c r * (-1 : ℝ) ^ (x r).val := fun x ↦ by simpa [hrS] using hf_exp x
    rcases sq_eq_one_iff.1 (by simpa [hrS] using hsq_S : c r ^ 2 = 1) with hcr1 | hcr1
    · refine ⟨r, 0, hr_even, fun x ↦ ?_⟩
      rw [hfx_r x, hcr1, one_mul, ZMod.val_zero, neg_one_pow_eq_one_iff_even (by norm_num),
        Nat.even_iff]
    · refine ⟨r, 1, hr_even, fun x ↦ ?_⟩
      rw [hfx_r x, hcr1, neg_one_mul, neg_eq_iff_eq_neg, ZMod.val_one,
        neg_one_pow_eq_neg_one_iff_odd (by norm_num), Nat.odd_iff]
  · rintro ⟨r, ε, hr_even, hloc⟩; let y₀ := halfMode n r
    have hfc_eq : fc = (((-1 : ℝ) ^ ε.val : ℝ) : ℂ) • torusChar n y₀ := by
      ext x; simp only [fc, Pi.smul_apply, smul_eq_mul]
      dsimp only [y₀]; rw [torusChar_halfMode n hr_even x, ← Complex.ofReal_mul]; congr 1
      have hmod : (-1 : ℝ) ^ (x r).val = (-1 : ℝ) ^ ((x r).val % 2) := by
        conv_lhs => rw [← Nat.div_add_mod (x r).val 2]; rw [pow_add, pow_mul]; norm_num
      have hε_lt := ZMod.val_lt ε; have hx_lt : (x r).val % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hpar : (x r).val % 2 = ε.val
      · rw [(hloc x).2 hpar, hmod, hpar, ← pow_add, ← two_mul, pow_mul]; norm_num
      · have hfx : f x = -1 := (hf x).resolve_left fun h1 ↦ hpar ((hloc x).1 h1)
        rw [hfx, hmod, ← pow_add, show ε.val + (x r).val % 2 = 1 by omega, pow_one]
    have ha (y) : a y = (((-1 : ℝ) ^ ε.val : ℝ) : ℂ) * if y₀ = y then 1 else 0 := by
      simp only [a, fourierCoeff_apply, hfc_eq, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum, sum_torusChar_mul_conj]
      split_ifs
      · rw [mul_left_comm, inv_mul_cancel₀ (prod_natCast_ne_zero n), mul_one]
      · simp
    rw [quadForm_eq_fourier]
    simp_rw [show ∀ y, ‖fourierCoeff n (fun x ↦ (f x : ℂ)) y‖ ^ 2 =
        if y₀ = y then (1 : ℝ) else 0 from fun y ↦ by
      change ‖a y‖ ^ 2 = _; rw [ha y]; split_ifs <;> simp,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [(torusEig_eq_iff n y₀).2 ⟨r, hr_even, halfMode_spec n hr_even⟩]; ring

end Papers.arxiv_2211_14887
