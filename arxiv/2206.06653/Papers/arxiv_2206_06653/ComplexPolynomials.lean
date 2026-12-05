module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "C*-algebraic Schoenberg
   Conjecture", arXiv:2206.06653, https://arxiv.org/abs/2206.06653. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Classical Schoenberg, Cheung–Ng, and Kushel–Tyaglov Theorems for Complex Polynomials

This module formalizes Section 1 (`Introduction`) of K. Mahesh Krishna, *"C\*-algebraic Schoenberg
Conjecture"* (`arXiv:2206.06653v1`), proving all three classical inequalities for the zeros of the
derivative of a complex polynomial under standard Lean axioms via Pereira's projection-compression
differentiator matrix and Schur's eigenvalue–Frobenius inequality.

Given $a_1, \dots, a_d \in \mathbb{C}$ ($d \ge 2$) and the monic polynomial
$P(z) = \prod_{j=1}^d (z - a_j)$ whose derivative factors as
$P'(z) = d \prod_{k=1}^{d-1} (z - b_k)$, let
$Q_d = I_d - \frac{1}{d} J_d \in M_d(\mathbb{C})$ be the orthogonal projection onto the hyperplane
orthogonal to the all-ones vector, and let $M(a) = Q_d \mathrm{diag}(a_1, \dots, a_d) Q_d$ be the
Pereira compression matrix. Using the rank-one perturbation determinant identity, we compute
$\chi_{M(a)}(X) = X \prod_{k=1}^{d-1} (X - b_k)$, deduce the characteristic roots of $M(a)$ and
$M(a)^2$ via Schur unitary upper triangularization, and evaluate $\|M(a)\|_{\mathrm{F}}^2$ and
$\|M(a)^2\|_{\mathrm{F}}^2$ in closed form.

## Main declarations

- `Papers.arxiv_2206_06653.complexFactorPoly`: the monic degree-$d$ complex polynomial
  $\prod_{j=1}^d (X - a_j)$, with `eval_complexFactorPoly`, `monic_complexFactorPoly`,
  `natDegree_complexFactorPoly`, and `derivative_complexFactorPoly_eq_sum`.
- `Papers.arxiv_2206_06653.IsComplexDerivZeros`: derivative factorization predicate
  $P'(X) = d \prod_{k=1}^{d-1} (X - b_k)$, with `isComplexDerivZeros_iff_eval`,
  `isComplexDerivZeros_iff_roots`, and unconditional existence `exists_isComplexDerivZeros`.
- `Papers.arxiv_2206_06653.det_diagonal_add_rankOne`: determinant of a diagonal plus rank-one
  matrix over an arbitrary commutative ring.
- `Papers.arxiv_2206_06653.pereiraProj`, `Papers.arxiv_2206_06653.pereiraMatrix`: Pereira's
  orthogonal projection $I_d - d^{-1} J_d$ and compression differentiator $Q_d D_a Q_d$, together
  with `charpoly_pereiraMatrix_of_isComplexDerivZeros`, `roots_charpoly_pereiraMatrix`, and
  `roots_charpoly_pereiraMatrix_sq`.
- `Papers.arxiv_2206_06653.schoenberg_malamud_pereira`,
  `Papers.arxiv_2206_06653.schoenberg_malamud_pereira_roots`,
  `Papers.arxiv_2206_06653.schoenberg_malamud_pereira_degree_two_eq`: the Schoenberg Conjecture /
  Malamud–Pereira theorem and its degree-$2$ equality case.
- `Papers.arxiv_2206_06653.kushel_tyaglov`, `Papers.arxiv_2206_06653.kushel_tyaglov_roots`,
  `Papers.arxiv_2206_06653.kushel_tyaglov_const_eq`: the repaired fourth-moment Kushel–Tyaglov
  inequality and its equality case at coincident roots.
- `Papers.arxiv_2206_06653.kushelTyaglovPrintedRHS`,
  `Papers.arxiv_2206_06653.not_kushel_tyaglov_printed`: the printed right-hand side with inner
  coefficient $1/d^2$ and its explicit degree-$2$ counterexample at $a = (1 + i, 1 - i)$, $b = (1)$.
- `Papers.arxiv_2206_06653.de_bruin_sharma_cheung_ng`,
  `Papers.arxiv_2206_06653.de_bruin_sharma_cheung_ng_roots`: the centered fourth-moment
  de Bruin–Sharma Conjecture / Cheung–Ng theorem deduced from `kushel_tyaglov`.

## Source correspondence

-  (Conjecture 1.1, Malamud–Pereira theorem):
  `schoenberg_malamud_pereira`, `schoenberg_malamud_pereira_roots`,
  `schoenberg_malamud_pereira_degree_two_eq`.
-  (Conjecture 1.2, Cheung–Ng theorem):
  `de_bruin_sharma_cheung_ng`, `de_bruin_sharma_cheung_ng_roots`,
  `de_bruin_sharma_cheung_ng_degree_two_eq`.
-  (Theorem 1.3, Kushel–Tyaglov theorem):
  `kushel_tyaglov`, `kushel_tyaglov_roots`, `kushel_tyaglov_const_eq`,
  `kushelTyaglovPrintedRHS`, `isComplexDerivZeros_counterexample_two`,
  `sum_norm_pow_four_counterexample_two`, `kushelTyaglovPrintedRHS_counterexample_two`,
  `not_kushel_tyaglov_printed`.

## Formalization Notes

In `arXiv:2206.06653v1`, Theorem 1.3 (, line 131), the third summand
on the right-hand side is printed as
$\frac{1}{d^2}\left|\sum_{j=1}^d a_j^2 - \frac{1}{d^2}\left(\sum_{k=1}^d a_k\right)^2\right|^2$
with inner coefficient $\frac{1}{d^2}$ instead of $\frac{1}{d}$ (cf. Kushel–Tyaglov, 2016). For
$d = 2$, $a_1 = 1 + i$, $a_2 = 1 - i$, and $b_1 = 1$, we have $P'(z) = 2(z - 1)$
(`isComplexDerivZeros_counterexample_two`), $|b_1|^4 = 1$ (`sum_norm_pow_four_counterexample_two`),
whereas the printed right-hand side evaluates to $\frac{1}{4} < 1$
(`kushelTyaglovPrintedRHS_counterexample_two`, `not_kushel_tyaglov_printed`). Replacing the inner
$\frac{1}{d^2}$ by $\frac{1}{d}$ gives the exact identity $\|M(a)^2\|_{\mathrm{F}}^2$ and yields
`kushel_tyaglov`.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2206_06653

/-! ### Complex Linear-Factor Polynomials and Derivative-Zeros Factorizations -/

/-- The monic degree-`d` complex polynomial $P(X) = \prod_{j=0}^{d-1} (X - a_j)$ associated with a
tuple of complex roots `a : Fin d → ℂ`. -/
noncomputable def complexFactorPoly {d : ℕ} (a : Fin d → ℂ) : ℂ[X] :=
  ∏ j : Fin d, (Polynomial.X - Polynomial.C (a j))

/-- Definitional expansion of `complexFactorPoly`. -/
lemma complexFactorPoly_def {d : ℕ} (a : Fin d → ℂ) :
    complexFactorPoly a = ∏ j : Fin d, (Polynomial.X - Polynomial.C (a j)) := by rfl

/-- Evaluating `complexFactorPoly a` at `z : ℂ` yields the product $\prod_j (z - a_j)$. -/
@[simp, grind =]
theorem eval_complexFactorPoly {d : ℕ} (a : Fin d → ℂ) (z : ℂ) :
    (complexFactorPoly a).eval z = ∏ j : Fin d, (z - a j) := by
  simp [complexFactorPoly, Polynomial.eval_prod]

/-- Every `complexFactorPoly a` is monic. -/
theorem monic_complexFactorPoly {d : ℕ} (a : Fin d → ℂ) : (complexFactorPoly a).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (a j)

/-- Every `complexFactorPoly a` is nonzero. -/
theorem complexFactorPoly_ne_zero {d : ℕ} (a : Fin d → ℂ) : complexFactorPoly a ≠ 0 :=
  (monic_complexFactorPoly a).ne_zero

/-- The degree `natDegree` of `complexFactorPoly a` is `d`. -/
@[simp, grind =]
theorem natDegree_complexFactorPoly {d : ℕ} (a : Fin d → ℂ) :
    (complexFactorPoly a).natDegree = d := by
  rw [complexFactorPoly,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (a j)]
  simp

/-- For constant root tuple `fun _ ↦ c`, `complexFactorPoly` equals `(X - C c) ^ d`. -/
theorem complexFactorPoly_const {d : ℕ} (c : ℂ) :
    complexFactorPoly (fun _ : Fin d ↦ c) = (Polynomial.X - Polynomial.C c) ^ d := by
  simp [complexFactorPoly]

private lemma prod_X_sub_C_eq_multiset_prod {n : ℕ} (f : Fin n → ℂ) :
    (∏ k : Fin n, (Polynomial.X - Polynomial.C (f k))) =
      ((Finset.univ.val.map f).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

private lemma roots_prod_X_sub_C_fin {n : ℕ} (f : Fin n → ℂ) :
    (∏ k : Fin n, (Polynomial.X - Polynomial.C (f k))).roots = Multiset.map f Finset.univ.val := by
  rw [prod_X_sub_C_eq_multiset_prod, Polynomial.roots_multiset_prod_X_sub_C]

/-- The multiset of roots of `complexFactorPoly a` (counted with multiplicity) equals the multiset
image of `Finset.univ` under `a`. -/
theorem roots_complexFactorPoly {d : ℕ} (a : Fin d → ℂ) :
    (complexFactorPoly a).roots = Multiset.map a Finset.univ.val :=
  roots_prod_X_sub_C_fin a

/-- Product-rule expansion of the formal derivative of `complexFactorPoly a` as the sum over `j`
of the products omitting factor `j`. -/
theorem derivative_complexFactorPoly_eq_sum {d : ℕ} (a : Fin d → ℂ) :
    (complexFactorPoly a).derivative =
      ∑ j : Fin d, ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a i)) := by
  rw [complexFactorPoly, Polynomial.derivative_prod_finset]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Pointwise evaluation of `(complexFactorPoly a).derivative`. -/
theorem eval_derivative_complexFactorPoly {d : ℕ} (a : Fin d → ℂ) (z : ℂ) :
    (complexFactorPoly a).derivative.eval z =
      ∑ j : Fin d, ∏ i ∈ Finset.univ.erase j, (z - a i) := by
  rw [derivative_complexFactorPoly_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- For `1 ≤ d`, the `(d - 1)`-st coefficient of `(complexFactorPoly a).derivative` is `(d : ℂ)`. -/
theorem coeff_sub_one_derivative_complexFactorPoly {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℂ) :
    (complexFactorPoly a).derivative.coeff (d - 1) = (d : ℂ) := by
  have hlead : (complexFactorPoly a).coeff d = 1 := by
    simpa only [Polynomial.leadingCoeff, natDegree_complexFactorPoly] using
      (monic_complexFactorPoly a).leadingCoeff
  rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega, hlead, one_mul]
  exact_mod_cast (show d - 1 + 1 = d by omega)

/-- For `1 ≤ d`, `(complexFactorPoly a).derivative` has `natDegree` equal to `d - 1`. -/
theorem natDegree_derivative_complexFactorPoly {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℂ) :
    (complexFactorPoly a).derivative.natDegree = d - 1 := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · have hle := Polynomial.natDegree_derivative_le (complexFactorPoly a)
    rwa [natDegree_complexFactorPoly] at hle
  · rw [coeff_sub_one_derivative_complexFactorPoly hd a]
    exact Nat.cast_ne_zero.mpr (by omega)

/-- For `1 ≤ d`, `(complexFactorPoly a).derivative` is nonzero. -/
theorem derivative_complexFactorPoly_ne_zero {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℂ) :
    (complexFactorPoly a).derivative ≠ 0 := fun h0 ↦ by
  have hc := coeff_sub_one_derivative_complexFactorPoly hd a
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

/-- For `1 ≤ d`, the leading coefficient of `(complexFactorPoly a).derivative` is `(d : ℂ)`. -/
theorem leadingCoeff_derivative_complexFactorPoly {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℂ) :
    (complexFactorPoly a).derivative.leadingCoeff = (d : ℂ) := by
  rw [Polynomial.leadingCoeff, natDegree_derivative_complexFactorPoly hd a,
    coeff_sub_one_derivative_complexFactorPoly hd a]

/-- Predicate asserting that `b : Fin (d - 1) → ℂ` lists the zeros (counted with multiplicity) of
the derivative of `complexFactorPoly a`: $(P(X))' = d \prod_{k=0}^{d-2} (X - b_k)$. -/
def IsComplexDerivZeros {d : ℕ} (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ) : Prop :=
  (complexFactorPoly a).derivative =
    Polynomial.C (d : ℂ) * ∏ k : Fin (d - 1), (Polynomial.X - Polynomial.C (b k))

/-- Definitional expansion of `IsComplexDerivZeros`. -/
lemma isComplexDerivZeros_def {d : ℕ} (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ) :
    IsComplexDerivZeros a b ↔
      (complexFactorPoly a).derivative =
        Polynomial.C (d : ℂ) * ∏ k : Fin (d - 1), (Polynomial.X - Polynomial.C (b k)) := by rfl

/-- `IsComplexDerivZeros a b` holds if and only if `(complexFactorPoly a).derivative` agrees
pointwise on `ℂ` with $z \mapsto d \prod_{k=0}^{d-2} (z - b_k)$. -/
@[simp, grind =]
theorem isComplexDerivZeros_iff_eval {d : ℕ} (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ) :
    IsComplexDerivZeros a b ↔
      ∀ z : ℂ, (complexFactorPoly a).derivative.eval z =
        (d : ℂ) * ∏ k : Fin (d - 1), (z - b k) := by
  rw [isComplexDerivZeros_def]
  refine ⟨fun h z ↦ by rw [h]; simp [Polynomial.eval_prod], fun h ↦ Polynomial.funext fun z ↦ ?_⟩
  simpa [Polynomial.eval_prod] using h z

/-- If all roots of `complexFactorPoly` coincide at `c`, the derivative factors with all zeros equal
to `c`. -/
theorem isComplexDerivZeros_const {d : ℕ} (c : ℂ) :
    IsComplexDerivZeros (fun _ : Fin d ↦ c) (fun _ : Fin (d - 1) ↦ c) := by
  rw [isComplexDerivZeros_def, complexFactorPoly_const]
  rcases Nat.eq_zero_or_pos d with rfl | _
  · simp
  · rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]; simp [Finset.prod_const]

/-- For `2 ≤ d`, `IsComplexDerivZeros a b` is equivalent to the multiset identity
`Multiset.map b Finset.univ.val = (complexFactorPoly a).derivative.roots`. -/
theorem isComplexDerivZeros_iff_roots {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ)
    (b : Fin (d - 1) → ℂ) :
    IsComplexDerivZeros a b ↔
      Multiset.map b Finset.univ.val = (complexFactorPoly a).derivative.roots := by
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hb
    rw [(isComplexDerivZeros_def a b).mp hb, Polynomial.roots_C_mul _ hd_ne, roots_prod_X_sub_C_fin]
  · intro hroots
    rw [isComplexDerivZeros_def]
    have hsplit := (IsAlgClosed.splits (complexFactorPoly a).derivative).eq_prod_roots
    rwa [leadingCoeff_derivative_complexFactorPoly hd1 a, ← hroots,
      ← prod_X_sub_C_eq_multiset_prod] at hsplit

/-- Over `ℂ`, every `complexFactorPoly a` of degree `2 ≤ d` admits a tuple `b : Fin (d - 1) → ℂ`
of derivative zeros satisfying `IsComplexDerivZeros a b`. -/
theorem exists_isComplexDerivZeros {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ) :
    ∃ b : Fin (d - 1) → ℂ, IsComplexDerivZeros a b := by
  have hd1 : 1 ≤ d := by omega
  let r := (complexFactorPoly a).derivative.roots
  have hcard : r.card = d - 1 := by
    rw [← (IsAlgClosed.splits (complexFactorPoly a).derivative).natDegree_eq_card_roots,
      natDegree_derivative_complexFactorPoly hd1 a]
  let L := r.toList
  have hlen : L.length = d - 1 := by rw [Multiset.length_toList, hcard]
  refine ⟨fun k ↦ L[k.1]' (by omega), (isComplexDerivZeros_iff_roots hd a _).mpr ?_⟩
  have huniv : (Finset.univ : Finset (Fin (d - 1))).val =
      (List.finRange (d - 1) : Multiset (Fin (d - 1))) := by
    refine Multiset.eq_of_le_of_card_le ?_ (by simp)
    rw [Multiset.le_iff_subset Finset.univ.nodup]; exact fun x _ ↦ List.mem_finRange x
  have hlist : List.map (fun k : Fin (d - 1) ↦ L[k.1]' (by omega)) (List.finRange (d - 1)) = L :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
  rw [huniv, Multiset.map_coe, hlist, Multiset.coe_toList]

/-- If `2 ≤ d` and `IsComplexDerivZeros (fun _ ↦ c) b`, then every entry `b k` equals `c`. -/
theorem eq_const_of_isComplexDerivZeros_const {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {b : Fin (d - 1) → ℂ} (hb : IsComplexDerivZeros (fun _ : Fin d ↦ c) b) (k : Fin (d - 1)) :
    b k = c := by
  have hr1 := (isComplexDerivZeros_iff_roots hd (fun _ : Fin d ↦ c) b).mp hb
  have hr2 := (isComplexDerivZeros_iff_roots hd (fun _ : Fin d ↦ c) (fun _ : Fin (d - 1) ↦ c)).mp
    (isComplexDerivZeros_const c)
  have hmem : b k ∈ Multiset.map (fun _ : Fin (d - 1) ↦ c) Finset.univ.val :=
    (hr1.trans hr2.symm) ▸ Multiset.mem_map_of_mem b (Finset.mem_univ k)
  obtain ⟨_, _, hbc⟩ := Multiset.mem_map.mp hmem
  exact hbc.symm

/-- For degree `d = 2`, the unique derivative zero `b 0` of `(X - a 0)(X - a 1)` is the midpoint
`(a 0 + a 1) / 2`. -/
theorem derivZero_degree_two_eq (a : Fin 2 → ℂ) (b : Fin 1 → ℂ) (hb : IsComplexDerivZeros a b) :
    b 0 = (a 0 + a 1) / 2 := by
  have heval := (isComplexDerivZeros_iff_eval a b).mp hb (b 0)
  rw [eval_derivative_complexFactorPoly, Fin.sum_univ_two, Fin.prod_univ_one, sub_self,
    mul_zero] at heval
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton] at heval
  linear_combination heval / 2

/-! ### Rank-One Perturbation Determinants and the Pereira Differentiator Matrix -/

private lemma detRowAlternating_eq_zero_of_smul_same {R : Type*} [CommRing R] {d : ℕ}
    (r : Fin d → Fin d → R) {i j : Fin d} (hij : i ≠ j) (w : Fin d → R) (ci cj : R)
    (hi : r i = ci • w) (hj : r j = cj • w) : Matrix.detRowAlternating r = 0 := by
  let D : (Fin d → R) [⋀^Fin d]→ₗ[R] R := Matrix.detRowAlternating
  let r₀ : Fin d → Fin d → R := Function.update (Function.update r i w) j w
  have hr : r = Function.update (Function.update r₀ i (ci • w)) j (cj • w) := by
    ext idx col
    by_cases h1 : idx = j
    · subst h1; simp [hj]
    · by_cases h2 : idx = i
      · subst h2; simp [h1, hi]
      · simp [r₀, h1, h2]
  change D r = 0
  rw [hr, D.map_update_smul, Function.update_comm hij, D.map_update_smul]
  have hsame : Function.update (Function.update r₀ j w) i w i =
      Function.update (Function.update r₀ j w) i w j := by
    rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_self]
  rw [D.map_eq_zero_of_eq _ hsame hij, smul_zero, smul_zero]

private lemma detRowAlternating_piecewise_erase {R : Type*} [CommRing R] {d : ℕ}
    (f u v : Fin d → R) (j : Fin d) :
    let m : Fin d → Fin d → R := fun i ↦ Pi.single i (f i)
    Matrix.detRowAlternating ((Finset.univ.erase j).piecewise m (fun i ↦ u i • v)) =
      u j * v j * ∏ i ∈ Finset.univ.erase j, f i := by
  intro m
  let D : (Fin d → R) [⋀^Fin d]→ₗ[R] R := Matrix.detRowAlternating
  have hpw : (Finset.univ.erase j).piecewise m (fun i ↦ u i • v) =
      Function.update m j (u j • v) := by
    ext r col; by_cases hrj : r = j <;> [subst hrj; skip] <;> simp [*]
  change D ((Finset.univ.erase j).piecewise m (fun i ↦ u i • v)) = _
  rw [hpw, D.map_update_smul, smul_eq_mul]
  have hv : v = ∑ k : Fin d, Pi.single k (v k) := by ext col; simp [Pi.single_apply]
  change u j * D.toMultilinearMap (Function.update m j v) = _
  nth_rw 1 [hv]
  rw [D.toMultilinearMap.map_update_sum, Finset.sum_eq_single j]
  · have hdiag : Matrix.of (Function.update m j (Pi.single j (v j))) =
        Matrix.diagonal (Function.update f j (v j)) := by
      ext r col
      by_cases hrj : r = j
      · subst hrj
        by_cases hrc : r = col
        · subst hrc; simp
        · simp [Pi.single_eq_of_ne (Ne.symm hrc), Matrix.diagonal_apply_ne _ hrc]
      · by_cases hrc : r = col
        · subst hrc; simp [m, hrj]
        · simp [m, hrj, Pi.single_eq_of_ne (Ne.symm hrc), Matrix.diagonal_apply_ne _ hrc]
    change u j * (Matrix.of (Function.update m j (Pi.single j (v j)))).det = _
    rw [hdiag, Matrix.det_diagonal]
    have hprod := (Finset.mul_prod_erase Finset.univ (Function.update f j (v j))
      (Finset.mem_univ j)).symm
    rw [Function.update_self] at hprod
    have herase : ∏ i ∈ Finset.univ.erase j, Function.update f j (v j) i =
        ∏ i ∈ Finset.univ.erase j, f i :=
      Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hprod, herase, mul_assoc]
  · intro k _ hkj
    refine detRowAlternating_eq_zero_of_smul_same _ hkj (Pi.single k 1) (f k) (v k) ?_ ?_
    · rw [Function.update_of_ne hkj]; ext col; simp [m, Pi.single_apply]
    · rw [Function.update_self]; ext col; simp [Pi.single_apply]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- **Rank-one perturbation determinant identity**: over any commutative ring `R`, the determinant
of $\mathrm{diag}(f) + u v^{\mathsf{T}}$ equals
$\prod_i f_i + \sum_j u_j v_j \prod_{i \ne j} f_i$. -/
theorem det_diagonal_add_rankOne {R : Type*} [CommRing R] {d : ℕ} (f u v : Fin d → R) :
    (Matrix.diagonal f + Matrix.of fun i j ↦ u i * v j).det =
      (∏ i : Fin d, f i) + ∑ j : Fin d, u j * v j * ∏ i ∈ Finset.univ.erase j, f i := by
  let D : (Fin d → R) [⋀^Fin d]→ₗ[R] R := Matrix.detRowAlternating
  let m : Fin d → Fin d → R := fun i ↦ Pi.single i (f i)
  let m' : Fin d → Fin d → R := fun i ↦ u i • v
  have hm_mat : Matrix.of m = Matrix.diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [m]
    · simp [m, Pi.single_eq_of_ne (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]
  have hmat : Matrix.diagonal f + Matrix.of (fun i j ↦ u i * v j) = Matrix.of (m + m') := by
    rw [← hm_mat]; ext i j; simp [m']
  rw [hmat]; change D.toMultilinearMap (m + m') = _; rw [MultilinearMap.map_add_univ]
  let S₁ : Finset (Finset (Fin d)) := Finset.univ.image fun j : Fin d ↦ Finset.univ.erase j
  let S₀ : Finset (Finset (Fin d)) := insert Finset.univ S₁
  have hvanish : ∀ s ∈ (Finset.univ : Finset (Finset (Fin d))), s ∉ S₀ →
      D.toMultilinearMap (s.piecewise m m') = 0 := by
    intro s _ hs
    have hs_ne_univ : s ≠ Finset.univ := fun h ↦ hs (by simp [S₀, h])
    have hs_not_S₁ : s ∉ S₁ := fun h ↦ hs (by simp [S₀, h])
    obtain ⟨j₁, _, hj₁_not⟩ : ∃ j₁ ∈ (Finset.univ : Finset (Fin d)), j₁ ∉ s := by
      by_contra! hall
      exact hs_ne_univ (Finset.eq_univ_of_forall fun x ↦ hall x (Finset.mem_univ x))
    have hs_ne_erase : s ≠ Finset.univ.erase j₁ := fun h ↦
      hs_not_S₁ (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ j₁, h.symm⟩)
    have hs_sub : s ⊆ Finset.univ.erase j₁ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxj ↦ hj₁_not (hxj ▸ hx), Finset.mem_univ x⟩
    obtain ⟨j₂, hj₂_mem, hj₂_not⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hs_sub, hs_ne_erase⟩)
    exact detRowAlternating_eq_zero_of_smul_same (s.piecewise m m')
      (Finset.mem_erase.mp hj₂_mem).1 v (u j₂) (u j₁)
      (Finset.piecewise_eq_of_notMem _ _ _ hj₂_not)
      (Finset.piecewise_eq_of_notMem _ _ _ hj₁_not)
  rw [← Finset.sum_subset (Finset.subset_univ S₀) hvanish]
  have huniv_not_S₁ : (Finset.univ : Finset (Fin d)) ∉ S₁ := fun hmem ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hj_in : j ∈ Finset.univ.erase j := by rw [hj]; exact Finset.mem_univ j
    exact (Finset.mem_erase.mp hj_in).1 rfl
  have herase_inj : Function.Injective (fun j : Fin d ↦ Finset.univ.erase j) := fun j₁ j₂ h ↦ by
    by_contra hne
    have hj₁_in : j₁ ∈ Finset.univ.erase j₁ := by
      change j₁ ∈ (fun j ↦ Finset.univ.erase j) j₁
      rw [h]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
    exact (Finset.mem_erase.mp hj₁_in).1 rfl
  rw [Finset.sum_insert huniv_not_S₁, Finset.sum_image (fun x _ y _ hxy ↦ herase_inj hxy)]
  have hfirst : D.toMultilinearMap (Finset.univ.piecewise m m') = ∏ i : Fin d, f i := by
    rw [Finset.piecewise_univ]; change (Matrix.of m).det = _; rw [hm_mat, Matrix.det_diagonal]
  rw [hfirst]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ detRowAlternating_piecewise_erase f u v j

private def onesMat (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)

private lemma onesMat_apply {d : ℕ} (i j : Fin d) : onesMat d i j = 1 := rfl

private lemma conjTranspose_onesMat (d : ℕ) : (onesMat d)ᴴ = onesMat d := by ext i j; simp [onesMat]

private lemma onesMat_mul_onesMat (d : ℕ) : onesMat d * onesMat d = (d : ℂ) • onesMat d := by
  ext i j; simp [onesMat, Matrix.mul_apply]

/-- Pereira's orthogonal projection matrix $Q_d = I_d - d^{-1} J_d \in M_d(\mathbb{C})$ onto the
hyperplane orthogonal to the all-ones vector. -/
noncomputable def pereiraProj (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  1 - ((d : ℂ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℂ))

/-- Definitional expansion of `pereiraProj`. -/
lemma pereiraProj_def (d : ℕ) :
    pereiraProj d = 1 - ((d : ℂ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℂ)) := by rfl

/-- Entrywise formula for `pereiraProj d`. -/
@[simp, grind =]
theorem pereiraProj_apply {d : ℕ} (i j : Fin d) :
    pereiraProj d i j = (if i = j then (1 : ℂ) else 0) - (d : ℂ)⁻¹ := by
  simp [pereiraProj, Matrix.one_apply]

/-- `pereiraProj d` is Hermitian: $(Q_d)^{\mathrm{H}} = Q_d$. -/
@[simp, grind =]
theorem conjTranspose_pereiraProj (d : ℕ) : (pereiraProj d)ᴴ = pereiraProj d := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [pereiraProj]
  · simp [pereiraProj, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

/-- `pereiraProj d` satisfies `Matrix.IsHermitian`. -/
theorem isHermitian_pereiraProj (d : ℕ) : (pereiraProj d).IsHermitian :=
  conjTranspose_pereiraProj d

/-- For `d ≠ 0` (in particular `1 ≤ d`), `pereiraProj d` is idempotent: $Q_d^2 = Q_d$. -/
theorem pereiraProj_mul_pereiraProj {d : ℕ} (hd : d ≠ 0) :
    pereiraProj d * pereiraProj d = pereiraProj d := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  change (1 - ((d : ℂ)⁻¹) • onesMat d) * (1 - ((d : ℂ)⁻¹) • onesMat d) =
    1 - ((d : ℂ)⁻¹) • onesMat d
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    smul_mul_smul_comm, onesMat_mul_onesMat, smul_smul]
  have hinv : (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * (d : ℂ) = (d : ℂ)⁻¹ := by field_simp [hdC]
  rw [hinv, sub_self, sub_zero]

/-- Pereira's compression differentiator matrix
$M(a) = Q_d \mathrm{diag}(a) Q_d \in M_d(\mathbb{C})$ associated with `a : Fin d → ℂ`. -/
noncomputable def pereiraMatrix {d : ℕ} (a : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  pereiraProj d * Matrix.diagonal a * pereiraProj d

/-- Definitional expansion of `pereiraMatrix`. -/
lemma pereiraMatrix_def {d : ℕ} (a : Fin d → ℂ) :
    pereiraMatrix a = pereiraProj d * Matrix.diagonal a * pereiraProj d := by rfl

/-- Conjugate transpose of `pereiraMatrix a` equals `Q_d * (diagonal a)ᴴ * Q_d`. -/
theorem conjTranspose_pereiraMatrix {d : ℕ} (a : Fin d → ℂ) :
    (pereiraMatrix a)ᴴ = pereiraProj d * (Matrix.diagonal a)ᴴ * pereiraProj d := by
  simp only [pereiraMatrix, Matrix.conjTranspose_mul, conjTranspose_pereiraProj, Matrix.mul_assoc]

/-- Characteristic polynomial identity for `pereiraMatrix a`: for `d ≠ 0`,
$\chi_{M(a)}(X) = X \cdot d^{-1} P'(X)$ where $P = \mathrm{complexFactorPoly}(a)$. -/
theorem charpoly_pereiraMatrix_eq_mul_derivative {d : ℕ} (hd : d ≠ 0) (a : Fin d → ℂ) :
    (pereiraMatrix a).charpoly =
      Polynomial.X * Polynomial.C ((d : ℂ)⁻¹) * (complexFactorPoly a).derivative := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [pereiraMatrix, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    pereiraProj_mul_pereiraProj hd, Matrix.charpoly]
  have hcharmat : (pereiraProj d * Matrix.diagonal a).charmatrix =
      Matrix.diagonal (fun i : Fin d ↦ Polynomial.X - Polynomial.C (a i)) +
        Matrix.of (fun _ j : Fin d ↦ (1 : ℂ[X]) * Polynomial.C ((d : ℂ)⁻¹ * a j)) := by
    ext i j
    have hmul : (pereiraProj d * Matrix.diagonal a) i j =
        (if i = j then a i else 0) - (d : ℂ)⁻¹ * a j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp only [Matrix.diagonal_apply_eq, pereiraProj_apply, sub_mul]
        split_ifs with hij <;> [subst hij; skip] <;> ring
      · intro k _ hkj; rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq, hmul]; ring
    · simp [hmul, hij]
  rw [hcharmat, det_diagonal_add_rankOne, derivative_complexFactorPoly_eq_sum]
  have hsum_inv : ∑ _j : Fin d, Polynomial.C ((d : ℂ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Polynomial.C_eq_natCast, ← map_mul, mul_inv_cancel₀ hdC, map_one]
  have hfirst : (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))) =
      ∑ j : Fin d, Polynomial.C ((d : ℂ)⁻¹) * ((Polynomial.X - Polynomial.C (a j)) *
        ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (a i))) := by
    nth_rw 1 [← one_mul (∏ i : Fin d, (Polynomial.X - Polynomial.C (a i))), ← hsum_inv,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hfirst, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [one_mul, map_mul]; ring

/-- For `2 ≤ d` and `IsComplexDerivZeros a b`, the characteristic polynomial of `pereiraMatrix a`
factors as $X \prod_{k=0}^{d-2} (X - b_k)$. -/
theorem charpoly_pereiraMatrix_of_isComplexDerivZeros {d : ℕ} (hd : 2 ≤ d)
    (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros a b) :
    (pereiraMatrix a).charpoly =
      Polynomial.X * ∏ k : Fin (d - 1), (Polynomial.X - Polynomial.C (b k)) := by
  have hd0 : d ≠ 0 := by omega
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [charpoly_pereiraMatrix_eq_mul_derivative hd0 a, (isComplexDerivZeros_def a b).mp hb]
  calc Polynomial.X * Polynomial.C ((d : ℂ)⁻¹) *
        (Polynomial.C (d : ℂ) * ∏ k : Fin (d - 1), (Polynomial.X - Polynomial.C (b k)))
      = Polynomial.X * (Polynomial.C ((d : ℂ)⁻¹) * Polynomial.C (d : ℂ)) *
          ∏ k : Fin (d - 1), (Polynomial.X - Polynomial.C (b k)) := by ring
    _ = Polynomial.X * ∏ k : Fin (d - 1), (Polynomial.X - Polynomial.C (b k)) := by
          rw [← map_mul, inv_mul_cancel₀ hdC, map_one, mul_one]

/-- For `2 ≤ d` and `IsComplexDerivZeros a b`, the multiset of characteristic roots of
`pereiraMatrix a` is `0 ::ₘ Multiset.map b Finset.univ.val`. -/
theorem roots_charpoly_pereiraMatrix {d : ℕ} (hd : 2 ≤ d)
    (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros a b) :
    (pereiraMatrix a).charpoly.roots = 0 ::ₘ Multiset.map b Finset.univ.val := by
  rw [charpoly_pereiraMatrix_of_isComplexDerivZeros hd a b hb]
  have hprod_monic : (∏ k : Fin (d - 1), (Polynomial.X - Polynomial.C (b k))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (b k)
  rw [Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hprod_monic.ne_zero),
    Polynomial.roots_X, roots_prod_X_sub_C_fin, Multiset.singleton_add]

/-- For every complex square matrix `M`, the characteristic roots of `M ^ 2` (counted with
multiplicity) are the squares of the characteristic roots of `M`. -/
theorem roots_charpoly_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (M ^ 2).charpoly.roots = M.charpoly.roots.map (fun z : ℂ ↦ z ^ 2) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  have hconj_sq : star U * M ^ 2 * U = (star U * M * U) * (star U * M * U) := by
    rw [sq M]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  have hT_sq : (star U * M ^ 2 * U).IsUpperTriangular := hconj_sq ▸ hT.mul hT
  rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT_sq,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by
    rw [hconj_sq, Matrix.mul_apply_diag_of_isUpperTriangular hT hT, Function.comp_apply, sq]

/-- For `2 ≤ d` and `IsComplexDerivZeros a b`, the multiset of characteristic roots of
`(pereiraMatrix a) ^ 2` is `0 ::ₘ Multiset.map (fun k ↦ (b k) ^ 2) Finset.univ.val`. -/
theorem roots_charpoly_pereiraMatrix_sq {d : ℕ} (hd : 2 ≤ d)
    (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros a b) :
    ((pereiraMatrix a) ^ 2).charpoly.roots =
      0 ::ₘ Multiset.map (fun k ↦ (b k) ^ 2) Finset.univ.val := by
  rw [roots_charpoly_sq, roots_charpoly_pereiraMatrix hd a b hb, Multiset.map_cons,
    Multiset.map_map, zero_pow two_ne_zero]; rfl

/-! ### Projection-Diagonal Trace Calculus and the Schoenberg–Malamud–Pereira Theorem -/

private def meanProj (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := ((d : ℂ)⁻¹) • onesMat d

private lemma meanProj_mul_meanProj {d : ℕ} (hd : d ≠ 0) :
    meanProj d * meanProj d = meanProj d := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [meanProj, smul_mul_smul_comm, onesMat_mul_onesMat, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hdC, mul_one]

private lemma trace_meanProj {d : ℕ} (hd : d ≠ 0) : (meanProj d).trace = 1 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp [meanProj, onesMat, Matrix.trace, mul_inv_cancel₀ hdC]

private lemma trace_meanProj_mul_diagonal {d : ℕ} (x : Fin d → ℂ) :
    (meanProj d * Matrix.diagonal x).trace = (d : ℂ)⁻¹ * ∑ j : Fin d, x j := by
  rw [meanProj, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [onesMat]
  · intro k _ hki; rw [Matrix.diagonal_apply_ne _ hki, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma trace_diagonal_mul_meanProj {d : ℕ} (x : Fin d → ℂ) :
    (Matrix.diagonal x * meanProj d).trace = (d : ℂ)⁻¹ * ∑ j : Fin d, x j := by
  rw [Matrix.trace_mul_comm, trace_meanProj_mul_diagonal]

private lemma meanProj_mul_diagonal_mul_meanProj {d : ℕ} (x : Fin d → ℂ) :
    meanProj d * Matrix.diagonal x * meanProj d =
      ((d : ℂ)⁻¹ * ∑ j : Fin d, x j) • meanProj d := by
  ext i j
  simp only [meanProj, smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
  have hentry : (onesMat d * Matrix.diagonal x * onesMat d) i j = ∑ k : Fin d, x k := by
    rw [Matrix.mul_apply]; simp only [onesMat_apply, mul_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [onesMat_apply]
    · intro l _ hlk; rw [Matrix.diagonal_apply_ne _ hlk, mul_zero]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  rw [hentry, onesMat_apply]; ring

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma trace_diagonal_mul_conj_mul_meanProj {d : ℕ} (f : Fin d → ℂ) :
    (Matrix.diagonal f * Matrix.diagonal (star f) * meanProj d).trace =
      (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖f j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.diagonal_mul_diagonal, trace_diagonal_mul_meanProj, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_star_self_eq_ofReal_norm_sq (f j)

private lemma trace_diagonal_conj_mul_mul_meanProj {d : ℕ} (f : Fin d → ℂ) :
    (Matrix.diagonal (star f) * Matrix.diagonal f * meanProj d).trace =
      (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖f j‖ ^ 2 : ℝ) : ℂ) := by
  have hcomm : (fun i ↦ (star f) i * f i) = fun i ↦ f i * (star f) i :=
    funext fun _ ↦ mul_comm _ _
  rw [Matrix.diagonal_mul_diagonal, hcomm, ← Matrix.diagonal_mul_diagonal,
    trace_diagonal_mul_conj_mul_meanProj]

private lemma frobenius_norm_sq_eq_re_trace_mul_conjTranspose {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) : ‖A‖ ^ 2 = ((A * Aᴴ).trace).re := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma pereira_conj_trace_cycle {d : ℕ} (hd : d ≠ 0) (A : Matrix (Fin d) (Fin d) ℂ) :
    ((pereiraProj d * A * pereiraProj d) * (pereiraProj d * A * pereiraProj d)ᴴ).trace =
      (pereiraProj d * A * pereiraProj d * Aᴴ).trace := by
  rw [Matrix.conjTranspose_mul (pereiraProj d * A) (pereiraProj d),
    Matrix.conjTranspose_mul (pereiraProj d) A, conjTranspose_pereiraProj]
  calc (pereiraProj d * A * pereiraProj d * (pereiraProj d * (Aᴴ * pereiraProj d))).trace
      = ((pereiraProj d * A * pereiraProj d * pereiraProj d * Aᴴ) * pereiraProj d).trace := by
          simp only [Matrix.mul_assoc]
    _ = (pereiraProj d * (pereiraProj d * A * pereiraProj d * pereiraProj d * Aᴴ)).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((pereiraProj d * pereiraProj d) * A * (pereiraProj d * pereiraProj d) * Aᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (pereiraProj d * A * pereiraProj d * Aᴴ).trace := by rw [pereiraProj_mul_pereiraProj hd]

private lemma pereira_quad_expand {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    pereiraProj d * A * pereiraProj d * Aᴴ =
      A * Aᴴ - A * meanProj d * Aᴴ - meanProj d * A * Aᴴ + meanProj d * A * meanProj d * Aᴴ := by
  change (1 - meanProj d) * A * (1 - meanProj d) * Aᴴ = _
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel

/-- Exact Frobenius-norm identity for `pereiraMatrix a` ($d \ne 0$):
$$\|M(a)\|_{\mathrm{F}}^2 = \frac{1}{d^2}\left|\sum_j a_j\right|^2
  + \frac{d - 2}{d}\sum_j |a_j|^2.$$ -/
theorem frobenius_norm_sq_pereiraMatrix {d : ℕ} (hd : d ≠ 0) (a : Fin d → ℂ) :
    ‖pereiraMatrix a‖ ^ 2 =
      (1 / (d : ℝ) ^ 2) * ‖∑ j : Fin d, a j‖ ^ 2 +
        (((d : ℝ) - 2) / (d : ℝ)) * ∑ j : Fin d, ‖a j‖ ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [frobenius_norm_sq_eq_re_trace_mul_conjTranspose, pereiraMatrix_def,
    pereira_conj_trace_cycle hd, pereira_quad_expand, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_sub]
  set D := Matrix.diagonal a
  set P := meanProj d
  have hD_conj : Dᴴ = Matrix.diagonal (star a) := Matrix.diagonal_conjTranspose a
  have h1 : (D * Dᴴ).trace = ((∑ j : Fin d, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hD_conj, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_star_self_eq_ofReal_norm_sq (a j)
  have h2 : (D * P * Dᴴ).trace = (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm (D * P) Dᴴ, ← Matrix.mul_assoc, hD_conj]
    exact trace_diagonal_conj_mul_mul_meanProj a
  have h3 : (P * D * Dᴴ).trace = (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm P (D * Dᴴ), hD_conj]
    exact trace_diagonal_mul_conj_mul_meanProj a
  have h4 : (P * D * P * Dᴴ).trace = ((((d : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin d, a j‖ ^ 2 : ℝ) : ℂ) := by
    rw [meanProj_mul_diagonal_mul_meanProj, smul_mul_assoc, Matrix.trace_smul, hD_conj,
      trace_meanProj_mul_diagonal, smul_eq_mul,
      show (∑ j : Fin d, (star a) j) = star (∑ j : Fin d, a j) by
        simp only [Pi.star_apply, star_sum]]
    calc ((d : ℂ)⁻¹ * ∑ j : Fin d, a j) * ((d : ℂ)⁻¹ * star (∑ j : Fin d, a j))
        = ((d : ℂ)⁻¹) ^ 2 * ((∑ j : Fin d, a j) * star (∑ j : Fin d, a j)) := by ring
      _ = ((((d : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin d, a j‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_ofReal_norm_sq]; push_cast; rfl
  rw [h1, h2, h3, h4]; simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  field_simp [hdR]; ring

/-- **Schoenberg Conjecture / Malamud–Pereira Theorem**: for any monic complex polynomial
$P(z) = \prod_{j=1}^d (z - a_j)$ of degree $d \ge 2$ whose derivative factors as
$P'(z) = d \prod_{k=1}^{d-1} (z - b_k)$,
$$\sum_{k=1}^{d-1} |b_k|^2 \le \frac{1}{d^2}\left|\sum_{j=1}^d a_j\right|^2
  + \frac{d - 2}{d}\sum_{j=1}^d |a_j|^2.$$ -/
theorem schoenberg_malamud_pereira {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ)
    (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros a b) :
    ∑ k : Fin (d - 1), ‖b k‖ ^ 2 ≤
      (1 / (d : ℝ) ^ 2) * ‖∑ j : Fin d, a j‖ ^ 2 +
        (((d : ℝ) - 2) / (d : ℝ)) * ∑ j : Fin d, ‖a j‖ ^ 2 := by
  have hd0 : d ≠ 0 := by omega
  have hschur := Matrix.sum_norm_sq_roots_charpoly_le_frobenius_norm_sq (pereiraMatrix a)
  rw [roots_charpoly_pereiraMatrix hd a b hb, Multiset.map_cons, Multiset.sum_cons,
    norm_zero, zero_pow two_ne_zero, zero_add, Multiset.map_map] at hschur
  have hsum_eq : (Multiset.map ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ b) Finset.univ.val).sum =
      ∑ k : Fin (d - 1), ‖b k‖ ^ 2 := rfl
  rwa [hsum_eq, frobenius_norm_sq_pereiraMatrix hd0 a] at hschur

/-- Root-multiset formulation of the Schoenberg–Malamud–Pereira inequality directly on
`(complexFactorPoly a).derivative.roots` without choosing an auxiliary indexing of derivative
zeros. -/
theorem schoenberg_malamud_pereira_roots {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ) :
    ((complexFactorPoly a).derivative.roots.map fun w : ℂ ↦ ‖w‖ ^ 2).sum ≤
      (1 / (d : ℝ) ^ 2) * ‖∑ j : Fin d, a j‖ ^ 2 +
        (((d : ℝ) - 2) / (d : ℝ)) * ∑ j : Fin d, ‖a j‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_isComplexDerivZeros hd a
  rw [← (isComplexDerivZeros_iff_roots hd a b).mp hb, Multiset.map_map]
  exact schoenberg_malamud_pereira hd a b hb

/-- For degree `d = 2`, the Schoenberg–Malamud–Pereira inequality holds with exact equality. -/
theorem schoenberg_malamud_pereira_degree_two_eq (a : Fin 2 → ℂ) (b : Fin 1 → ℂ)
    (hb : IsComplexDerivZeros a b) :
    ∑ k : Fin 1, ‖b k‖ ^ 2 =
      (1 / (2 : ℝ) ^ 2) * ‖∑ j : Fin 2, a j‖ ^ 2 +
        (((2 : ℝ) - 2) / (2 : ℝ)) * ∑ j : Fin 2, ‖a j‖ ^ 2 := by
  rw [Fin.sum_univ_one, Fin.sum_univ_two, derivZero_degree_two_eq a b hb, norm_div,
    RCLike.norm_ofNat]; ring

/-- When all roots of `complexFactorPoly` coincide at `c`, the Schoenberg–Malamud–Pereira
inequality holds with exact equality for every `d ≥ 2`. -/
theorem schoenberg_malamud_pereira_const_eq {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros (fun _ : Fin d ↦ c) b) :
    ∑ k : Fin (d - 1), ‖b k‖ ^ 2 =
      (1 / (d : ℝ) ^ 2) * ‖∑ _j : Fin d, c‖ ^ 2 +
        (((d : ℝ) - 2) / (d : ℝ)) * ∑ _j : Fin d, ‖c‖ ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbk : ∀ k : Fin (d - 1), b k = c := eq_const_of_isComplexDerivZeros_const hd c hb
  simp only [hbk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast, Nat.cast_sub hd1, Nat.cast_one]
  field_simp [hdR]; ring

/-! ### Higher-Order Compression Trace Algebra and the Kushel–Tyaglov Theorem -/

private lemma complex_norm_add_sq_add_norm_sub_sq (z u : ℂ) :
    ‖z + u‖ ^ 2 + ‖z - u‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]; ring

private lemma quadComp_trace_piece_one {d : ℕ} (a : Fin d → ℂ) :
    ((Matrix.diagonal a * pereiraProj d * Matrix.diagonal a) *
        (Matrix.diagonal a * pereiraProj d * Matrix.diagonal a)ᴴ).trace =
      (((∑ j : Fin d, ‖a j‖ ^ 4) - 2 * (d : ℝ)⁻¹ * (∑ j : Fin d, ‖a j‖ ^ 4) +
        ((d : ℝ)⁻¹) ^ 2 * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  set D := Matrix.diagonal a
  set P := meanProj d
  have hD_conj : Dᴴ = Matrix.diagonal (star a) := Matrix.diagonal_conjTranspose a
  have hD2 : D * D = Matrix.diagonal (a ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; simp [sq]
  have hDh2 : Dᴴ * Dᴴ = Matrix.diagonal (star (a ^ 2)) := by
    rw [hD_conj, Matrix.diagonal_mul_diagonal]; congr 1; ext i; simp [sq]
  have hX : D * pereiraProj d * D = D * D - D * P * D := by
    change D * (1 - P) * D = _; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hXh : (D * pereiraProj d * D)ᴴ = Dᴴ * Dᴴ - Dᴴ * P * Dᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_pereiraProj,
      ← Matrix.mul_assoc]
    change Dᴴ * (1 - P) * Dᴴ = _; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hexp : (D * pereiraProj d * D) * (D * pereiraProj d * D)ᴴ =
      (D * D) * (Dᴴ * Dᴴ) - (D * D) * Dᴴ * P * Dᴴ -
        D * P * D * (Dᴴ * Dᴴ) + D * P * D * Dᴴ * P * Dᴴ := by
    rw [hXh, hX]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have hnorm_sq2 : (∑ j : Fin d, ‖(a ^ 2) j‖ ^ 2) = ∑ j : Fin d, ‖a j‖ ^ 4 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Pi.pow_apply, norm_pow, ← pow_mul]
  have h1 : ((D * D) * (Dᴴ * Dᴴ)).trace = ((∑ j : Fin d, ‖a j‖ ^ 4 : ℝ) : ℂ) := by
    rw [hD2, hDh2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← hnorm_sq2,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_star_self_eq_ofReal_norm_sq ((a ^ 2) j)
  have h2 : ((D * D) * Dᴴ * P * Dᴴ).trace =
      (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 4 : ℝ) : ℂ) := by
    have hdiag_eq : Dᴴ * (D * D) * Dᴴ =
        Matrix.diagonal (a ^ 2) * Matrix.diagonal (star (a ^ 2)) := by
      rw [hD2, hD_conj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i; simp only [Pi.pow_apply, Pi.star_apply, star_pow]; ring
    rw [Matrix.trace_mul_comm ((D * D * Dᴴ) * P) Dᴴ,
      show Dᴴ * (D * D * Dᴴ * P) = (Dᴴ * (D * D) * Dᴴ) * P by simp only [Matrix.mul_assoc],
      hdiag_eq, trace_diagonal_mul_conj_mul_meanProj, hnorm_sq2]
  have h3 : (D * P * D * (Dᴴ * Dᴴ)).trace =
      (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 4 : ℝ) : ℂ) := by
    have hdiag_eq : D * (Dᴴ * Dᴴ) * D =
        Matrix.diagonal (a ^ 2) * Matrix.diagonal (star (a ^ 2)) := by
      rw [hDh2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i; simp only [Pi.pow_apply, Pi.star_apply]; ring
    rw [show D * P * D * (Dᴴ * Dᴴ) = (D * P) * (D * (Dᴴ * Dᴴ)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show D * (Dᴴ * Dᴴ) * (D * P) = (D * (Dᴴ * Dᴴ) * D) * P by simp only [Matrix.mul_assoc],
      hdiag_eq, trace_diagonal_mul_conj_mul_meanProj, hnorm_sq2]
  have h4 : (D * P * D * Dᴴ * P * Dᴴ).trace =
      ((((d : ℝ)⁻¹) ^ 2 * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hmid : D * P * D * Dᴴ * P * Dᴴ = D * (P * (D * Dᴴ) * P) * Dᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hD_conj, Matrix.diagonal_mul_diagonal, meanProj_mul_diagonal_mul_meanProj,
      mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm (Matrix.diagonal a * P) (Matrix.diagonal (star a)),
      ← Matrix.mul_assoc, trace_diagonal_conj_mul_mul_meanProj]
    have hsum1 : (∑ j : Fin d, a j * (star a) j) = ((∑ j : Fin d, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_star_self_eq_ofReal_norm_sq (a j)
    rw [hsum1]; push_cast; ring
  rw [h1, h2, h3, h4]; push_cast; ring

private lemma quadComp_trace_piece_two_three {d : ℕ} (hd : d ≠ 0) (a : Fin d → ℂ) :
    let μ := (d : ℂ)⁻¹ * ∑ k : Fin d, a k
    ((Matrix.diagonal a * pereiraProj d * Matrix.diagonal a) * meanProj d *
        (Matrix.diagonal a * pereiraProj d * Matrix.diagonal a)ᴴ).trace =
        (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j - μ‖ ^ 2 : ℝ) : ℂ) ∧
      (meanProj d * (Matrix.diagonal a * pereiraProj d * Matrix.diagonal a) *
          (Matrix.diagonal a * pereiraProj d * Matrix.diagonal a)ᴴ).trace =
        (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j - μ‖ ^ 2 : ℝ) : ℂ) := by
  intro μ
  set X := Matrix.diagonal a * pereiraProj d * Matrix.diagonal a
  set D := Matrix.diagonal a
  set P := meanProj d
  have hP_conj : Pᴴ = P := by simp [P, meanProj, conjTranspose_onesMat]
  have hPP : P * P = P := meanProj_mul_meanProj hd
  have hX : X = D * D - D * P * D := by
    change D * (1 - P) * D = _; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  let f : Fin d → ℂ := fun j ↦ a j * (a j - μ)
  have hXP : X * P = Matrix.diagonal f * P := by
    rw [hX, Matrix.sub_mul, show D * P * D * P = D * (P * D * P) by simp only [Matrix.mul_assoc],
      meanProj_mul_diagonal_mul_meanProj, mul_smul_comm]
    change D * D * P - μ • (D * P) = Matrix.diagonal f * P
    rw [← smul_mul_assoc, ← Matrix.sub_mul]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp [D, f]; ring
    · simp [D, Matrix.diagonal_apply_ne _ hij]
  have hPX : P * X = P * Matrix.diagonal f := by
    rw [hX, Matrix.mul_sub, show P * (D * P * D) = (P * D * P) * D by simp only [Matrix.mul_assoc],
      meanProj_mul_diagonal_mul_meanProj, smul_mul_assoc]
    change P * (D * D) - μ • (P * D) = P * Matrix.diagonal f
    rw [← mul_smul_comm, ← Matrix.mul_sub]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp [D, f]; ring
    · simp [D, Matrix.diagonal_apply_ne _ hij]
  have hPXh : P * Xᴴ = P * Matrix.diagonal (star f) := by
    have hconj := congrArg Matrix.conjTranspose hXP
    rwa [Matrix.conjTranspose_mul X P, Matrix.conjTranspose_mul (Matrix.diagonal f) P, hP_conj,
      Matrix.diagonal_conjTranspose] at hconj
  have hXhP : Xᴴ * P = Matrix.diagonal (star f) * P := by
    have hconj := congrArg Matrix.conjTranspose hPX
    rwa [Matrix.conjTranspose_mul P X, Matrix.conjTranspose_mul P (Matrix.diagonal f), hP_conj,
      Matrix.diagonal_conjTranspose] at hconj
  have hsum_f : (∑ j : Fin d, ‖f j‖ ^ 2) = ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j - μ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [f, norm_mul, mul_pow]
  constructor
  · calc (X * P * Xᴴ).trace = ((X * P) * (P * Xᴴ)).trace := by
          nth_rw 1 [← hPP]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (star f) * Matrix.diagonal f * P).trace := by
          rw [hXP, hPXh, show (Matrix.diagonal f * P) * (P * Matrix.diagonal (star f)) =
              (Matrix.diagonal f * (P * P)) * Matrix.diagonal (star f) by
                simp only [Matrix.mul_assoc],
            hPP, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j - μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [trace_diagonal_conj_mul_mul_meanProj, hsum_f]
  · calc (P * X * Xᴴ).trace = ((Xᴴ * P) * (P * X)).trace := by
          rw [Matrix.trace_mul_comm]; nth_rw 1 [← hPP]; simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal f * Matrix.diagonal (star f) * P).trace := by
          rw [hXhP, hPX, show (Matrix.diagonal (star f) * P) * (P * Matrix.diagonal f) =
              (Matrix.diagonal (star f) * (P * P)) * Matrix.diagonal f by
                simp only [Matrix.mul_assoc],
            hPP, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (((d : ℝ)⁻¹ * ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j - μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [trace_diagonal_mul_conj_mul_meanProj, hsum_f]

private lemma quadComp_trace_piece_four {d : ℕ} (hd : d ≠ 0) (a : Fin d → ℂ) :
    (meanProj d * (Matrix.diagonal a * pereiraProj d * Matrix.diagonal a) * meanProj d *
        (Matrix.diagonal a * pereiraProj d * Matrix.diagonal a)ᴴ).trace =
      ((((d : ℝ)⁻¹) ^ 2 *
        ‖(∑ j : Fin d, a j ^ 2) - ((d : ℂ)⁻¹) * (∑ k : Fin d, a k) ^ 2‖ ^ 2 : ℝ) : ℂ) := by
  set X := Matrix.diagonal a * pereiraProj d * Matrix.diagonal a
  set D := Matrix.diagonal a
  set P := meanProj d
  have hP_conj : Pᴴ = P := by simp [P, meanProj, conjTranspose_onesMat]
  have hPP : P * P = P := meanProj_mul_meanProj hd
  have hX : X = D * D - D * P * D := by
    change D * (1 - P) * D = _; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  let γ : ℂ := (d : ℂ)⁻¹ * (∑ j : Fin d, a j ^ 2) - ((d : ℂ)⁻¹ * ∑ k : Fin d, a k) ^ 2
  have hPXP : P * X * P = γ • P := by
    have hmid : P * (D * P * D) * P = (P * D * P) * (P * D * P) := by
      nth_rw 2 [← hPP]; simp only [Matrix.mul_assoc]
    rw [hX, Matrix.mul_sub, Matrix.sub_mul,
      show D * D = Matrix.diagonal (fun j ↦ a j ^ 2) by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [sq],
      meanProj_mul_diagonal_mul_meanProj, hmid, meanProj_mul_diagonal_mul_meanProj,
      smul_mul_smul_comm, hPP, ← sq, ← sub_smul]
  have hPXhP : P * Xᴴ * P = (star γ) • P := by
    have hconj := congrArg Matrix.conjTranspose hPXP
    rwa [Matrix.conjTranspose_mul (P * X) P, Matrix.conjTranspose_mul P X,
      Matrix.conjTranspose_smul, hP_conj, ← Matrix.mul_assoc] at hconj
  have hcyc : (P * X * P * Xᴴ).trace = ((P * X * P) * (P * Xᴴ * P)).trace := by
    calc (P * X * P * Xᴴ).trace = ((P * P) * X * (P * P) * Xᴴ).trace := by rw [hPP]
      _ = (P * (P * X * P * P * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * X * P) * (P * Xᴴ * P)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [hcyc, hPXP, hPXhP, smul_mul_smul_comm, hPP, Matrix.trace_smul, trace_meanProj hd,
    smul_eq_mul, mul_one]
  have hγ : γ = (d : ℂ)⁻¹ * ((∑ j : Fin d, a j ^ 2) - (d : ℂ)⁻¹ * (∑ k : Fin d, a k) ^ 2) := by
    simp only [γ]; ring
  rw [hγ, star_mul', show star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ by simp]
  set z := (∑ j : Fin d, a j ^ 2) - (d : ℂ)⁻¹ * (∑ k : Fin d, a k) ^ 2
  calc (d : ℂ)⁻¹ * z * ((d : ℂ)⁻¹ * star z) = ((d : ℂ)⁻¹) ^ 2 * (z * star z) := by ring
    _ = ((((d : ℝ)⁻¹) ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_star_self_eq_ofReal_norm_sq]; push_cast; rfl

/-- Exact fourth-moment Frobenius-norm identity for `(pereiraMatrix a) ^ 2` ($d \ne 0$):
`‖(pereiraMatrix a) ^ 2‖ ^ 2` equals the repaired Kushel–Tyaglov right-hand side. -/
theorem frobenius_norm_sq_pereiraMatrix_sq {d : ℕ} (hd : d ≠ 0) (a : Fin d → ℂ) :
    ‖(pereiraMatrix a) ^ 2‖ ^ 2 =
      (((d : ℝ) - 6) / (d : ℝ)) * (∑ j : Fin d, ‖a j‖ ^ 4) +
        (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (1 / (d : ℝ) ^ 2) *
          ‖(∑ j : Fin d, a j ^ 2) - (1 / (d : ℂ)) * (∑ k : Fin d, a k) ^ 2‖ ^ 2 +
        (2 / (d : ℝ)) *
          (∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k : Fin d, a k‖ ^ 2) -
        (4 / (d : ℝ) ^ 3) * (∑ j : Fin d, ‖a j‖ ^ 2) * ‖∑ k : Fin d, a k‖ ^ 2 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [frobenius_norm_sq_eq_re_trace_mul_conjTranspose]
  set X := Matrix.diagonal a * pereiraProj d * Matrix.diagonal a
  have hM2 : (pereiraMatrix a) ^ 2 = pereiraProj d * X * pereiraProj d := by
    rw [sq, pereiraMatrix_def]
    calc (pereiraProj d * Matrix.diagonal a * pereiraProj d) *
          (pereiraProj d * Matrix.diagonal a * pereiraProj d)
        = pereiraProj d * Matrix.diagonal a * (pereiraProj d * pereiraProj d) *
            Matrix.diagonal a * pereiraProj d := by simp only [Matrix.mul_assoc]
      _ = pereiraProj d * X * pereiraProj d := by
            rw [pereiraProj_mul_pereiraProj hd]; simp only [X, Matrix.mul_assoc]
  rw [hM2, pereira_conj_trace_cycle hd, pereira_quad_expand, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_sub, quadComp_trace_piece_one a, (quadComp_trace_piece_two_three hd a).1,
    (quadComp_trace_piece_two_three hd a).2, quadComp_trace_piece_four hd a]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, one_div]
  set μ : ℂ := (d : ℂ)⁻¹ * ∑ k : Fin d, a k
  have hμ_norm_sq : ‖μ‖ ^ 2 = ((d : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin d, a k‖ ^ 2 := by
    simp only [μ, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have hpara : ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j - μ‖ ^ 2 =
      2 * (∑ j : Fin d, ‖a j‖ ^ 4) +
        2 * ((d : ℝ)⁻¹) ^ 2 * (∑ j : Fin d, ‖a j‖ ^ 2) * ‖∑ k : Fin d, a k‖ ^ 2 -
        ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j + μ‖ ^ 2 := by
    have hpt : ∀ j : Fin d, ‖a j‖ ^ 2 * ‖a j - μ‖ ^ 2 =
        2 * ‖a j‖ ^ 4 + 2 * (‖a j‖ ^ 2 * ‖μ‖ ^ 2) - ‖a j‖ ^ 2 * ‖a j + μ‖ ^ 2 := fun j ↦ by
      nlinarith [complex_norm_add_sq_add_norm_sub_sq (a j) μ, sq_nonneg ‖a j‖]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hμ_norm_sq]; ring
  rw [hpara]; field_simp [hdR]; ring

/-- **Kushel–Tyaglov Theorem**: for any monic complex polynomial $P(z) = \prod_{j=1}^d (z - a_j)$
of degree $d \ge 2$ whose derivative factors as $P'(z) = d \prod_{k=1}^{d-1} (z - b_k)$,
$$\begin{aligned}
\sum_{k=1}^{d-1} |b_k|^4 &\le \frac{d - 6}{d}\sum_{j=1}^d |a_j|^4
  + \frac{1}{d^2}\left(\sum_{j=1}^d |a_j|^2\right)^2
  + \frac{1}{d^2}\left|\sum_{j=1}^d a_j^2 - \frac{1}{d}\left(\sum_{k=1}^d a_k\right)^2\right|^2 \\
  &\quad + \frac{2}{d}\sum_{j=1}^d |a_j|^2\left|a_j + \frac{1}{d}\sum_{k=1}^d a_k\right|^2
  - \frac{4}{d^3}\sum_{j=1}^d |a_j|^2\left|\sum_{k=1}^d a_k\right|^2.
\end{aligned}$$ -/
theorem kushel_tyaglov {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ)
    (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros a b) :
    ∑ k : Fin (d - 1), ‖b k‖ ^ 4 ≤
      (((d : ℝ) - 6) / (d : ℝ)) * (∑ j : Fin d, ‖a j‖ ^ 4) +
        (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (1 / (d : ℝ) ^ 2) *
          ‖(∑ j : Fin d, a j ^ 2) - (1 / (d : ℂ)) * (∑ k : Fin d, a k) ^ 2‖ ^ 2 +
        (2 / (d : ℝ)) *
          (∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k : Fin d, a k‖ ^ 2) -
        (4 / (d : ℝ) ^ 3) * (∑ j : Fin d, ‖a j‖ ^ 2) * ‖∑ k : Fin d, a k‖ ^ 2 := by
  have hd0 : d ≠ 0 := by omega
  have hschur := Matrix.sum_norm_sq_roots_charpoly_le_frobenius_norm_sq ((pereiraMatrix a) ^ 2)
  rw [roots_charpoly_pereiraMatrix_sq hd a b hb, Multiset.map_cons, Multiset.sum_cons,
    norm_zero, zero_pow two_ne_zero, zero_add, Multiset.map_map] at hschur
  have hsum_eq :
      (Multiset.map ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ fun k ↦ (b k) ^ 2) Finset.univ.val).sum =
        ∑ k : Fin (d - 1), ‖b k‖ ^ 4 := by
    change ∑ k : Fin (d - 1), ‖(b k) ^ 2‖ ^ 2 = ∑ k : Fin (d - 1), ‖b k‖ ^ 4
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [norm_pow, ← pow_mul]
  rwa [hsum_eq, frobenius_norm_sq_pereiraMatrix_sq hd0 a] at hschur

/-- Root-multiset formulation of the Kushel–Tyaglov fourth-moment inequality directly on
`(complexFactorPoly a).derivative.roots`. -/
theorem kushel_tyaglov_roots {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ) :
    ((complexFactorPoly a).derivative.roots.map fun w : ℂ ↦ ‖w‖ ^ 4).sum ≤
      (((d : ℝ) - 6) / (d : ℝ)) * (∑ j : Fin d, ‖a j‖ ^ 4) +
        (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (1 / (d : ℝ) ^ 2) *
          ‖(∑ j : Fin d, a j ^ 2) - (1 / (d : ℂ)) * (∑ k : Fin d, a k) ^ 2‖ ^ 2 +
        (2 / (d : ℝ)) *
          (∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k : Fin d, a k‖ ^ 2) -
        (4 / (d : ℝ) ^ 3) * (∑ j : Fin d, ‖a j‖ ^ 2) * ‖∑ k : Fin d, a k‖ ^ 2 := by
  obtain ⟨b, hb⟩ := exists_isComplexDerivZeros hd a
  rw [← (isComplexDerivZeros_iff_roots hd a b).mp hb, Multiset.map_map]
  exact kushel_tyaglov hd a b hb

/-- When all roots of `complexFactorPoly` coincide at `c`, the Kushel–Tyaglov inequality holds with
exact equality for every `d ≥ 2`. -/
theorem kushel_tyaglov_const_eq {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros (fun _ : Fin d ↦ c) b) :
    ∑ k : Fin (d - 1), ‖b k‖ ^ 4 =
      (((d : ℝ) - 6) / (d : ℝ)) * (∑ _j : Fin d, ‖c‖ ^ 4) +
        (1 / (d : ℝ) ^ 2) * (∑ _j : Fin d, ‖c‖ ^ 2) ^ 2 +
        (1 / (d : ℝ) ^ 2) *
          ‖(∑ _j : Fin d, c ^ 2) - (1 / (d : ℂ)) * (∑ _k : Fin d, c) ^ 2‖ ^ 2 +
        (2 / (d : ℝ)) *
          (∑ _j : Fin d, ‖c‖ ^ 2 * ‖c + (1 / (d : ℂ)) * ∑ _k : Fin d, c‖ ^ 2) -
        (4 / (d : ℝ) ^ 3) * (∑ _j : Fin d, ‖c‖ ^ 2) * ‖∑ _k : Fin d, c‖ ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : d ≠ 0 := by omega
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hbk : ∀ k : Fin (d - 1), b k = c := eq_const_of_isComplexDerivZeros_const hd c hb
  simp only [hbk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hd1, Nat.cast_one]
  have hmid1 : (d : ℂ) * c ^ 2 - (1 / (d : ℂ)) * ((d : ℂ) * c) ^ 2 = 0 := by field_simp [hdC]; ring
  have hmid2 : c + (1 / (d : ℂ)) * ((d : ℂ) * c) = 2 * c := by field_simp [hdC]; ring
  rw [hmid1, hmid2, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_mul,
    RCLike.norm_ofNat, norm_mul, Complex.norm_natCast]
  field_simp [hdR]; ring

/-! ### Disproof of the Printed $1 / d^2$ Inner Coefficient in `arXiv:2206.06653v1` -/

/-- The right-hand side of the fourth-moment inequality as printed on line 131 of
`arXiv:2206.06653v1`, where the inner coefficient inside the third summand is written as
`1 / (d : ℂ) ^ 2` rather than `1 / (d : ℂ)`. -/
noncomputable def kushelTyaglovPrintedRHS {d : ℕ} (a : Fin d → ℂ) : ℝ :=
  (((d : ℝ) - 6) / (d : ℝ)) * (∑ j : Fin d, ‖a j‖ ^ 4) +
    (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
    (1 / (d : ℝ) ^ 2) *
      ‖(∑ j : Fin d, a j ^ 2) - (1 / (d : ℂ) ^ 2) * (∑ k : Fin d, a k) ^ 2‖ ^ 2 +
    (2 / (d : ℝ)) *
      (∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k : Fin d, a k‖ ^ 2) -
    (4 / (d : ℝ) ^ 3) * (∑ j : Fin d, ‖a j‖ ^ 2) * ‖∑ k : Fin d, a k‖ ^ 2

/-- Definitional expansion of `kushelTyaglovPrintedRHS`. -/
lemma kushelTyaglovPrintedRHS_def {d : ℕ} (a : Fin d → ℂ) :
    kushelTyaglovPrintedRHS a =
      (((d : ℝ) - 6) / (d : ℝ)) * (∑ j : Fin d, ‖a j‖ ^ 4) +
        (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (1 / (d : ℝ) ^ 2) *
          ‖(∑ j : Fin d, a j ^ 2) - (1 / (d : ℂ) ^ 2) * (∑ k : Fin d, a k) ^ 2‖ ^ 2 +
        (2 / (d : ℝ)) *
          (∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j + (1 / (d : ℂ)) * ∑ k : Fin d, a k‖ ^ 2) -
        (4 / (d : ℝ) ^ 3) * (∑ j : Fin d, ‖a j‖ ^ 2) * ‖∑ k : Fin d, a k‖ ^ 2 := by rfl

/-- For `d = 2` and root pair `![1 + i, 1 - i]`, the derivative of `(X - (1 + i))(X - (1 - i))`
has unique zero `![1]`. -/
theorem isComplexDerivZeros_counterexample_two :
    IsComplexDerivZeros ![1 + Complex.I, 1 - Complex.I] ![1] := by
  rw [isComplexDerivZeros_iff_eval]; intro z
  rw [eval_derivative_complexFactorPoly, Fin.sum_univ_two, Fin.prod_univ_one]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]; simp; ring

/-- The fourth-moment sum of `b = ![1]` equals `1`. -/
theorem sum_norm_pow_four_counterexample_two :
    ∑ k : Fin 1, ‖(![1] : Fin 1 → ℂ) k‖ ^ 4 = 1 := by simp

/-- At `d = 2` and `a = ![1 + i, 1 - i]`, `kushelTyaglovPrintedRHS a` evaluates to `1 / 4`. -/
theorem kushelTyaglovPrintedRHS_counterexample_two :
    kushelTyaglovPrintedRHS ![1 + Complex.I, 1 - Complex.I] = 1 / 4 := by
  have hnorm_pos : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hnorm_neg : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hnorm4_pos : ‖(1 : ℂ) + Complex.I‖ ^ 4 = 4 := by
    rw [show ‖(1 : ℂ) + Complex.I‖ ^ 4 = (‖(1 : ℂ) + Complex.I‖ ^ 2) ^ 2 by ring, hnorm_pos]
    norm_num
  have hnorm4_neg : ‖(1 : ℂ) - Complex.I‖ ^ 4 = 4 := by
    rw [show ‖(1 : ℂ) - Complex.I‖ ^ 4 = (‖(1 : ℂ) - Complex.I‖ ^ 2) ^ 2 by ring, hnorm_neg]
    norm_num
  have hnorm_2p : ‖(2 : ℂ) + Complex.I‖ ^ 2 = 5 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hnorm_2m : ‖(2 : ℂ) - Complex.I‖ ^ 2 = 5 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  change kushelTyaglovPrintedRHS (d := 2) ![1 + Complex.I, 1 - Complex.I] = 1 / 4
  rw [kushelTyaglovPrintedRHS_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  have hsum_a : (1 + Complex.I) + (1 - Complex.I) = (2 : ℂ) := by ring
  have hsum_sq : (1 + Complex.I) ^ 2 + (1 - Complex.I) ^ 2 = (0 : ℂ) := by
    rw [show (1 + Complex.I) ^ 2 + (1 - Complex.I) ^ 2 = 2 + 2 * Complex.I ^ 2 by ring,
      Complex.I_sq]; ring
  have hshift0 : (1 : ℂ) + Complex.I + 1 / 2 * 2 = 2 + Complex.I := by ring
  have hshift1 : (1 : ℂ) - Complex.I + 1 / 2 * 2 = 2 - Complex.I := by ring
  have hthird : (0 : ℂ) - 1 / 2 ^ 2 * 2 ^ 2 = -1 := by norm_num
  rw [hsum_a, hsum_sq, hshift0, hshift1, hthird, hnorm_pos, hnorm_neg, hnorm4_pos, hnorm4_neg,
    hnorm_2p, hnorm_2m]; norm_num

/-- The printed Kushel–Tyaglov formula with inner coefficient `1 / d ^ 2` does not hold for all
complex polynomials of degree `d ≥ 2`: it fails already at `d = 2`, `a = ![1 + i, 1 - i]`,
`b = ![1]`, where `1 > 1 / 4`. -/
theorem not_kushel_tyaglov_printed :
    ¬ (∀ (d : ℕ), 2 ≤ d → ∀ (a : Fin d → ℂ) (b : Fin (d - 1) → ℂ),
        IsComplexDerivZeros a b → ∑ k, ‖b k‖ ^ 4 ≤ kushelTyaglovPrintedRHS a) := by
  intro hall
  have h := hall 2 (le_refl 2) ![1 + Complex.I, 1 - Complex.I] ![1]
    isComplexDerivZeros_counterexample_two
  rw [sum_norm_pow_four_counterexample_two, kushelTyaglovPrintedRHS_counterexample_two] at h
  linarith

/-! ### The de Bruin–Sharma Conjecture / Cheung–Ng Theorem -/

/-- **de Bruin–Sharma Conjecture / Cheung–Ng Theorem**: for any monic complex polynomial
$P(z) = \prod_{j=1}^d (z - a_j)$ of degree $d \ge 2$ with centered roots $\sum_{j=1}^d a_j = 0$
whose derivative factors as $P'(z) = d \prod_{k=1}^{d-1} (z - b_k)$,
$$\sum_{k=1}^{d-1} |b_k|^4 \le \frac{2}{d^2}\left(\sum_{j=1}^d |a_j|^2\right)^2
  + \frac{d - 4}{d}\sum_{j=1}^d |a_j|^4.$$ -/
theorem de_bruin_sharma_cheung_ng {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ)
    (b : Fin (d - 1) → ℂ) (hb : IsComplexDerivZeros a b) (hsum : ∑ j : Fin d, a j = 0) :
    ∑ k : Fin (d - 1), ‖b k‖ ^ 4 ≤
      (2 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (((d : ℝ) - 4) / (d : ℝ)) * ∑ j : Fin d, ‖a j‖ ^ 4 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkt := kushel_tyaglov hd a b hb
  rw [hsum] at hkt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    add_zero, norm_zero] at hkt
  have hshift : ∑ j : Fin d, ‖a j‖ ^ 2 * ‖a j‖ ^ 2 = ∑ j : Fin d, ‖a j‖ ^ 4 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hshift] at hkt
  have htri : ‖∑ j : Fin d, a j ^ 2‖ ≤ ∑ j : Fin d, ‖a j‖ ^ 2 :=
    (norm_sum_le Finset.univ (fun j : Fin d ↦ a j ^ 2)).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ ↦ norm_pow (a j) 2))
  have hmul : (1 / (d : ℝ) ^ 2) * ‖∑ j : Fin d, a j ^ 2‖ ^ 2 ≤
      (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
  have hcomb :
      (((d : ℝ) - 6) / (d : ℝ)) * (∑ j : Fin d, ‖a j‖ ^ 4) +
        (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (1 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (2 / (d : ℝ)) * (∑ j : Fin d, ‖a j‖ ^ 4) =
      (2 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (((d : ℝ) - 4) / (d : ℝ)) * ∑ j : Fin d, ‖a j‖ ^ 4 := by field_simp [hdR]; ring
  linarith

/-- Root-multiset formulation of the de Bruin–Sharma / Cheung–Ng fourth-moment inequality directly
on `(complexFactorPoly a).derivative.roots`. -/
theorem de_bruin_sharma_cheung_ng_roots {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ)
    (hsum : ∑ j : Fin d, a j = 0) :
    ((complexFactorPoly a).derivative.roots.map fun w : ℂ ↦ ‖w‖ ^ 4).sum ≤
      (2 / (d : ℝ) ^ 2) * (∑ j : Fin d, ‖a j‖ ^ 2) ^ 2 +
        (((d : ℝ) - 4) / (d : ℝ)) * ∑ j : Fin d, ‖a j‖ ^ 4 := by
  obtain ⟨b, hb⟩ := exists_isComplexDerivZeros hd a
  rw [← (isComplexDerivZeros_iff_roots hd a b).mp hb, Multiset.map_map]
  exact de_bruin_sharma_cheung_ng hd a b hb hsum

/-- For centered degree-`2` complex polynomials (`a 0 + a 1 = 0`), both sides of the
de Bruin–Sharma / Cheung–Ng inequality vanish and equality holds. -/
theorem de_bruin_sharma_cheung_ng_degree_two_eq (a : Fin 2 → ℂ) (b : Fin 1 → ℂ)
    (hb : IsComplexDerivZeros a b) (hsum : ∑ j : Fin 2, a j = 0) :
    ∑ k : Fin 1, ‖b k‖ ^ 4 =
      (2 / (2 : ℝ) ^ 2) * (∑ j : Fin 2, ‖a j‖ ^ 2) ^ 2 +
        (((2 : ℝ) - 4) / (2 : ℝ)) * ∑ j : Fin 2, ‖a j‖ ^ 4 := by
  rw [Fin.sum_univ_two] at hsum
  have ha1 : a 1 = -a 0 := eq_neg_of_add_eq_zero_right hsum
  have hb0 : b 0 = 0 := by rw [derivZero_degree_two_eq a b hb, hsum, zero_div]
  rw [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two, hb0, ha1, norm_neg, norm_zero]; ring

end Papers.arxiv_2206_06653
