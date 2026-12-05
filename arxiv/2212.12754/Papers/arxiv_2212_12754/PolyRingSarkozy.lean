module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Li, Lisa Sauermann, "Sárközy’s Theorem
   in Various Finite Field Settings", arXiv:2212.12754, https://arxiv.org/abs/2212.12754, DOI:
   https://doi.org/10.1137/23m1563256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2212_12754.Preliminaries

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Sárközy's Theorem in Polynomial Rings over Finite Fields

This module formalizes Section 3 and the polynomial-ring results in Section 1 of
"Sárközy's Theorem in Various Finite Field Settings" (`arXiv:2212.12754`) in Lean with standard
axioms.

## Main declarations

* `IsPolyDiffFree`: predicate asserting that a finite set of polynomials avoids nontrivial
  differences of the form `f(b)`.
* `polyRingSarkozyMax`: maximum cardinality `γ_{q,k}(n)` of a polynomial-difference-free subset
  of polynomials of degree strictly less than `n` over a finite field.
* `green_polyRingSarkozy_bound`, `green_polyRingSarkozy_bound_tExp`: Green's power-saving bound
  `γ_{q,k}(n) ≤ 2 · t_{q,k} ^ n` under the hypothesis that the number of distinct roots of `F` in
  `F_q` is coprime to `q`.
* `polyRingSarkozy_bound`, `polyRingSarkozy_bound_tExp`: Li-Sauermann theorem removing the
  coprime-root assumption and achieving the base `tExp (Fintype.card F) k < Fintype.card F`.
* `exists_polyDiffFree_X_pow_card_sub_X_add_one`,
  `not_exists_power_saving_X_pow_card_sub_X_add_one`: necessity of the zero-constant-term
  hypothesis via `T ^ q - T + 1`.
* Concrete non-vacuity and separation witnesses, including `X ^ p - X` over `ZMod p` where Green's
  coprime-root hypothesis fails while `polyRingSarkozy_bound` applies.

## Source correspondence

* `thm:Green-S` -> `green_polyRingSarkozy_bound`, `green_polyRingSarkozy_bound_tExp`
* `thm:S` -> `polyRingSarkozy_bound`, `polyRingSarkozy_bound_tExp`
* `eq:t-exp` realization -> `polyRingSarkozy_bound_tExp`, `green_polyRingSarkozy_bound_tExp`
* Section 1 necessity remark -> `exists_polyDiffFree_X_pow_card_sub_X_add_one`,
  `not_exists_power_saving_X_pow_card_sub_X_add_one`
-/

@[expose] public section

namespace Papers.arxiv_2212_12754

open Polynomial

/-! ### Polynomial-Difference-Free Subsets and `γ_{q,k}(n)` -/

/-- A finite set `A` of polynomials over `F` is `f`-difference-free if no two distinct elements
`p₁, p₂ ∈ A` satisfy `p₁ - p₂ = f(b)` for any `b ∈ F[X]`. -/
def IsPolyDiffFree {F : Type*} [Field F] (f : Polynomial F) (A : Finset (Polynomial F)) :
    Prop :=
  ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ b : Polynomial F, p₁ - p₂ ≠ f.comp b

/-- Unfolding identity for `IsPolyDiffFree`. -/
theorem isPolyDiffFree_def {F : Type*} [Field F] (f : Polynomial F)
    (A : Finset (Polynomial F)) :
    IsPolyDiffFree f A ↔
      ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ ≠ p₂ → ∀ b : Polynomial F, p₁ - p₂ ≠ f.comp b :=
  Iff.rfl

/-- Characterization of `IsPolyDiffFree` in terms of `f.comp b`. -/
theorem isPolyDiffFree_iff {F : Type*} [Field F] (f : Polynomial F)
    (A : Finset (Polynomial F)) :
    IsPolyDiffFree f A ↔
      ∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ b : Polynomial F, p₁ - p₂ = f.comp b → p₁ = p₂ := by
  constructor
  · intro h p₁ hp₁ p₂ hp₂ b hb
    by_contra hne
    exact h p₁ hp₁ p₂ hp₂ hne b hb
  · intro h p₁ hp₁ p₂ hp₂ hne b hb
    exact hne (h p₁ hp₁ p₂ hp₂ b hb)

@[simp]
theorem isPolyDiffFree_empty {F : Type*} [Field F] (f : Polynomial F) :
    IsPolyDiffFree f ∅ := by
  intro p₁ hp₁
  simp at hp₁

@[simp]
theorem isPolyDiffFree_singleton {F : Type*} [Field F] (f p : Polynomial F) :
    IsPolyDiffFree f {p} := by
  intro p₁ hp₁ p₂ hp₂ hne
  simp only [Finset.mem_singleton] at hp₁ hp₂
  exact absurd (hp₁.trans hp₂.symm) hne

/-- Monotonicity of `IsPolyDiffFree` under subset inclusion. -/
theorem IsPolyDiffFree.mono {F : Type*} [Field F] {f : Polynomial F}
    {A B : Finset (Polynomial F)} (hsub : A ⊆ B) (hB : IsPolyDiffFree f B) :
    IsPolyDiffFree f A :=
  fun p₁ hp₁ p₂ hp₂ hne b ↦ hB p₁ (hsub hp₁) p₂ (hsub hp₂) hne b

private noncomputable def polyToTuple {F : Type*} [Semiring F] (n : ℕ)
    (p : Polynomial F) : Fin n → F :=
  fun i ↦ p.coeff (i : ℕ)

private theorem polyToTuple_injOn {F : Type*} [Semiring F] (n : ℕ) :
    Set.InjOn (polyToTuple (F := F) n) {p : Polynomial F | p.degree < (n : WithBot ℕ)} := by
  intro p hp q hq hpq
  have hp' : p ∈ Polynomial.degreeLT F n := Polynomial.mem_degreeLT.mpr hp
  have hq' : q ∈ Polynomial.degreeLT F n := Polynomial.mem_degreeLT.mpr hq
  have heq : Polynomial.degreeLTEquiv F n ⟨p, hp'⟩ = Polynomial.degreeLTEquiv F n ⟨q, hq'⟩ := by
    ext i
    exact congrFun hpq i
  exact congrArg Subtype.val ((Polynomial.degreeLTEquiv F n).injective heq)

private theorem card_le_pow_of_degree_lt {F : Type*} [Semiring F] [Fintype F]
    {n : ℕ} {A : Finset (Polynomial F)} (hdeg : ∀ p ∈ A, p.degree < (n : WithBot ℕ)) :
    A.card ≤ (Fintype.card F) ^ n := by
  have hinj : Set.InjOn (polyToTuple (F := F) n) (A : Set (Polynomial F)) :=
    (polyToTuple_injOn n).mono (fun p hp ↦ hdeg p hp)
  have hle : A.card ≤ Fintype.card (Fin n → F) :=
    Finset.card_le_card_of_injOn (polyToTuple n) (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

private def polyDiffFreeCardSet {F : Type*} [Field F] (f : Polynomial F) (n : ℕ) : Set ℕ :=
  {r : ℕ | ∃ A : Finset (Polynomial F),
    (∀ p ∈ A, p.degree < (n : WithBot ℕ)) ∧ IsPolyDiffFree f A ∧ A.card = r}

private theorem polyDiffFreeCardSet_nonempty {F : Type*} [Field F]
    (f : Polynomial F) (n : ℕ) : (polyDiffFreeCardSet f n).Nonempty :=
  ⟨0, ∅, fun _ h ↦ by simp at h, isPolyDiffFree_empty f, Finset.card_empty⟩

private theorem polyDiffFreeCardSet_bddAbove {F : Type*} [Field F] [Finite F]
    (f : Polynomial F) (n : ℕ) : BddAbove (polyDiffFreeCardSet f n) := by
  have := Fintype.ofFinite F
  refine ⟨(Fintype.card F) ^ n, ?_⟩
  rintro r ⟨A, hdeg, _, rfl⟩
  exact card_le_pow_of_degree_lt hdeg

/-- Maximum cardinality `γ_{q,k}(n)` of an `f`-difference-free set of polynomials over `F`
with degree strictly less than `n`. -/
noncomputable def polyRingSarkozyMax {F : Type*} [Field F]
    (f : Polynomial F) (n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ A : Finset (Polynomial F),
    (∀ p ∈ A, p.degree < (n : WithBot ℕ)) ∧ IsPolyDiffFree f A ∧ A.card = r}

/-- Unfolding identity for `polyRingSarkozyMax`. -/
theorem polyRingSarkozyMax_def {F : Type*} [Field F]
    (f : Polynomial F) (n : ℕ) :
    polyRingSarkozyMax f n =
      sSup {r : ℕ | ∃ A : Finset (Polynomial F),
        (∀ p ∈ A, p.degree < (n : WithBot ℕ)) ∧ IsPolyDiffFree f A ∧ A.card = r} :=
  rfl

/-- Trivial upper bound `polyRingSarkozyMax f n ≤ q ^ n`. -/
theorem polyRingSarkozyMax_le {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) (n : ℕ) : polyRingSarkozyMax f n ≤ (Fintype.card F) ^ n := by
  rw [polyRingSarkozyMax_def]
  refine csSup_le (polyDiffFreeCardSet_nonempty f n) ?_
  rintro r ⟨A, hdeg, _, rfl⟩
  exact card_le_pow_of_degree_lt hdeg

/-- Existence of a polynomial-difference-free set attaining `polyRingSarkozyMax f n`. -/
theorem exists_polyRingSarkozyMax_spec {F : Type*} [Field F] [Finite F]
    (f : Polynomial F) (n : ℕ) :
    ∃ A : Finset (Polynomial F),
      (∀ p ∈ A, p.degree < (n : WithBot ℕ)) ∧
        IsPolyDiffFree f A ∧ A.card = polyRingSarkozyMax f n :=
  Nat.sSup_mem (polyDiffFreeCardSet_nonempty f n) (polyDiffFreeCardSet_bddAbove f n)

/-- Every `f`-difference-free set of polynomials of degree `< n` has size at most
`polyRingSarkozyMax f n`. -/
theorem card_le_polyRingSarkozyMax {F : Type*} [Field F] [Finite F]
    {f : Polynomial F} {n : ℕ} {A : Finset (Polynomial F)}
    (hdeg : ∀ p ∈ A, p.degree < (n : WithBot ℕ)) (hfree : IsPolyDiffFree f A) :
    A.card ≤ polyRingSarkozyMax f n :=
  le_csSup (polyDiffFreeCardSet_bddAbove f n) ⟨A, hdeg, hfree, rfl⟩

@[simp]
theorem polyRingSarkozyMax_zero {F : Type*} [Field F] (f : Polynomial F) :
    polyRingSarkozyMax f 0 = 1 := by
  have hmem : (1 : ℕ) ∈ polyDiffFreeCardSet f 0 := by
    refine ⟨{0}, ?_, isPolyDiffFree_singleton f 0, Finset.card_singleton 0⟩
    intro p hp
    rw [Finset.mem_singleton.mp hp, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe 0
  have hle_one : ∀ r ∈ polyDiffFreeCardSet f 0, r ≤ 1 := by
    rintro r ⟨A, hdeg, _, rfl⟩
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    have hzero : ∀ p ∈ A, p = (0 : Polynomial F) := by
      intro p hp
      have hlt : p.degree < ((0 : ℕ) : WithBot ℕ) := hdeg p hp
      ext k
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (hlt.trans_le (WithBot.coe_le_coe.mpr (Nat.zero_le k)))
    exact (hzero p₁ hp₁).trans (hzero p₂ hp₂).symm
  exact le_antisymm (csSup_le (polyDiffFreeCardSet_nonempty f 0) hle_one)
    (le_csSup ⟨1, hle_one⟩ hmem)

/-! ### Base-`q` Digit Polynomial Map Representation -/

private def maxCoeffDeg {m : ℕ} {F : Type*} [CommSemiring F]
    (P : Polynomial (MvPolynomial (Fin m) F)) (D : ℕ) : Prop :=
  ∀ r : ℕ, (P.coeff r).totalDegree ≤ D

private theorem maxCoeffDeg_mono {m : ℕ} {F : Type*} [CommSemiring F]
    {P : Polynomial (MvPolynomial (Fin m) F)} {A B : ℕ} (h : maxCoeffDeg P A) (hAB : A ≤ B) :
    maxCoeffDeg P B :=
  fun r ↦ (h r).trans hAB

private theorem maxCoeffDeg_one {m : ℕ} {F : Type*} [CommSemiring F] :
    maxCoeffDeg (1 : Polynomial (MvPolynomial (Fin m) F)) 0 := by
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · simp [MvPolynomial.totalDegree_one]
  · simp [Polynomial.coeff_one, hr]

private theorem maxCoeffDeg_C_C {m : ℕ} {F : Type*} [CommSemiring F] (c : F) :
    maxCoeffDeg (Polynomial.C (MvPolynomial.C c) : Polynomial (MvPolynomial (Fin m) F)) 0 := by
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · simp [MvPolynomial.totalDegree_C]
  · simp [Polynomial.coeff_C, hr]

private theorem maxCoeffDeg_add {m : ℕ} {F : Type*} [CommSemiring F]
    {P Q : Polynomial (MvPolynomial (Fin m) F)} {D : ℕ}
    (hP : maxCoeffDeg P D) (hQ : maxCoeffDeg Q D) : maxCoeffDeg (P + Q) D := by
  intro r
  rw [Polynomial.coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hP r) (hQ r))

private theorem maxCoeffDeg_sum {ι : Type*} {m : ℕ} {F : Type*} [CommSemiring F]
    {s : Finset ι} {g : ι → Polynomial (MvPolynomial (Fin m) F)} {D : ℕ}
    (hg : ∀ x ∈ s, maxCoeffDeg (g x) D) : maxCoeffDeg (∑ x ∈ s, g x) D := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro r
    simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact maxCoeffDeg_add (hg x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

private theorem maxCoeffDeg_mul {m : ℕ} {F : Type*} [CommSemiring F]
    {P Q : Polynomial (MvPolynomial (Fin m) F)} {A B : ℕ}
    (hP : maxCoeffDeg P A) (hQ : maxCoeffDeg Q B) : maxCoeffDeg (P * Q) (A + B) := by
  intro r
  rw [Polynomial.coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun ij _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP ij.1) (hQ ij.2))

private theorem maxCoeffDeg_pow {m : ℕ} {F : Type*} [CommSemiring F]
    {P : Polynomial (MvPolynomial (Fin m) F)} {A : ℕ} (hP : maxCoeffDeg P A) (e : ℕ) :
    maxCoeffDeg (P ^ e) (e * A) := by
  induction e with
  | zero =>
    simpa using maxCoeffDeg_one
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact maxCoeffDeg_mul ih hP

private noncomputable def frobLinPoly (F : Type*) [CommSemiring F] (q m j : ℕ) :
    Polynomial (MvPolynomial (Fin m) F) :=
  ∑ i : Fin m, Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ ((i : ℕ) * q ^ j)

private theorem maxCoeffDeg_frobLinPoly (F : Type*) [CommSemiring F] [Nontrivial F]
    (q m j : ℕ) : maxCoeffDeg (frobLinPoly F q m j) 1 := by
  classical
  refine maxCoeffDeg_sum fun i _ r ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact (MvPolynomial.totalDegree_X i).le
  · simp

private noncomputable def digitsPolyAux (F : Type*) [CommSemiring F] (q m : ℕ) :
    ℕ → List ℕ → Polynomial (MvPolynomial (Fin m) F)
  | _, [] => 1
  | j, d :: ds => (frobLinPoly F q m j) ^ d * digitsPolyAux F q m (j + 1) ds

private theorem maxCoeffDeg_digitsPolyAux (F : Type*) [CommSemiring F] [Nontrivial F]
    (q m j : ℕ) (l : List ℕ) : maxCoeffDeg (digitsPolyAux F q m j l) l.sum := by
  induction l generalizing j with
  | nil => exact maxCoeffDeg_one
  | cons d ds ih =>
    simp only [digitsPolyAux, List.sum_cons]
    have hd : maxCoeffDeg ((frobLinPoly F q m j) ^ d) d := by
      simpa using maxCoeffDeg_pow (maxCoeffDeg_frobLinPoly F q m j) d
    exact maxCoeffDeg_mul hd (ih (j + 1))

private noncomputable def polyOfTuple {F : Type*} [Semiring F] {m : ℕ}
    (a : Fin m → F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)

private theorem polyOfTuple_coeff {F : Type*} [Semiring F] {m : ℕ}
    (a : Fin m → F) (i : Fin m) : (polyOfTuple a).coeff (i : ℕ) = a i := by
  classical
  simp only [polyOfTuple, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right (fun h ↦ hji (Fin.ext h.symm))
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem polyOfTuple_degree_lt {F : Type*} [Semiring F] {m : ℕ}
    (a : Fin m → F) : (polyOfTuple a).degree < (m : WithBot ℕ) := by
  rw [polyOfTuple]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (a i)).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr i.is_lt

private theorem map_frobLinPoly_eval {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (a : Fin m → F) (j : ℕ) :
    Polynomial.map (MvPolynomial.eval a) (frobLinPoly F (Fintype.card F) m j) =
      (polyOfTuple a) ^ ((Fintype.card F) ^ j) := by
  let φ : Polynomial F →ₐ[F] Polynomial F := FiniteField.frobeniusAlgHom F (Polynomial F)
  have hiter : ∀ (t : ℕ) (p : Polynomial F), (φ^[t]) p = p ^ ((Fintype.card F) ^ t) := by
    intro t
    induction t with
    | zero => intro p; simp
    | succ t ih =>
      intro p
      rw [Function.iterate_succ_apply', ih, FiniteField.coe_frobeniusAlgHom, pow_succ, pow_mul]
  have hiter_C : ∀ (t : ℕ) (c : F), (φ^[t]) (Polynomial.C c) = Polynomial.C c := by
    intro t
    induction t with
    | zero => intro c; simp
    | succ t ih =>
      intro c
      rw [Function.iterate_succ_apply', ih]
      exact φ.commutes c
  have hiter_sum : ∀ (t : ℕ) (s : Finset (Fin m)) (g : Fin m → Polynomial F),
      (φ^[t]) (∑ i ∈ s, g i) = ∑ i ∈ s, (φ^[t]) (g i) := by
    intro t
    induction t with
    | zero => intro s g; simp
    | succ t ih =>
      intro s g
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Function.iterate_succ_apply']
  have hiter_mul : ∀ (t : ℕ) (p q : Polynomial F),
      (φ^[t]) (p * q) = (φ^[t]) p * (φ^[t]) q := by
    intro t
    induction t with
    | zero => intro p q; simp
    | succ t ih =>
      intro p q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_mul]
  rw [← hiter j (polyOfTuple a)]
  dsimp [polyOfTuple, frobLinPoly]
  rw [Polynomial.map_sum, hiter_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    MvPolynomial.eval_X, hiter_mul, hiter_C, hiter, ← pow_mul]

private theorem map_digitsPolyAux_eval {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (a : Fin m → F) (j : ℕ) (l : List ℕ) :
    Polynomial.map (MvPolynomial.eval a) (digitsPolyAux F (Fintype.card F) m j l) =
      (polyOfTuple a) ^ ((Fintype.card F) ^ j * Nat.ofDigits (Fintype.card F) l) := by
  induction l generalizing j with
  | nil => simp [digitsPolyAux]
  | cons d ds ih =>
    simp only [digitsPolyAux, Polynomial.map_mul, Polynomial.map_pow, map_frobLinPoly_eval,
      ih (j + 1), Nat.ofDigits_cons]
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [pow_succ']
    ring

private noncomputable def evalCompPoly (F : Type*) [Field F] [Fintype F]
    (f : Polynomial F) (m : ℕ) : Polynomial (MvPolynomial (Fin m) F) :=
  ∑ t ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (MvPolynomial.C (f.coeff t)) *
      digitsPolyAux F (Fintype.card F) m 0 ((Fintype.card F).digits t)

private noncomputable def polyMapPhi (F : Type*) [Field F] [Fintype F]
    (f : Polynomial F) (m n : ℕ) : Fin n → MvPolynomial (Fin m) F :=
  fun i ↦ (evalCompPoly F f m).coeff (i : ℕ)

private theorem map_evalCompPoly_eval {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) {m : ℕ} (a : Fin m → F) :
    Polynomial.map (MvPolynomial.eval a) (evalCompPoly F f m) = f.comp (polyOfTuple a) := by
  dsimp [evalCompPoly]
  rw [Polynomial.map_sum]
  calc
    ∑ t ∈ Finset.range (f.natDegree + 1),
        Polynomial.map (MvPolynomial.eval a)
          (Polynomial.C (MvPolynomial.C (f.coeff t)) *
            digitsPolyAux F (Fintype.card F) m 0 ((Fintype.card F).digits t))
      = ∑ t ∈ Finset.range (f.natDegree + 1),
          Polynomial.C (f.coeff t) * (polyOfTuple a) ^ t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_C,
          map_digitsPolyAux_eval, pow_zero, one_mul, Nat.ofDigits_digits]
    _ = f.comp (polyOfTuple a) := by
        rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]

private theorem eval_polyMapPhi {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) {m n : ℕ} (a : Fin m → F) (i : Fin n) :
    MvPolynomial.eval a (polyMapPhi F f m n i) = (f.comp (polyOfTuple a)).coeff (i : ℕ) := by
  rw [polyMapPhi, ← Polynomial.coeff_map (MvPolynomial.eval a), map_evalCompPoly_eval]

private def polyDiffDegBound (q k : ℕ) : ℕ :=
  min k ((q - 1) * (1 + Nat.log q k))

private theorem polyDiffDegBound_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    0 < polyDiffDegBound q k := by
  rw [polyDiffDegBound]
  exact lt_min hk (Nat.mul_pos (Nat.sub_pos_of_lt hq) (Nat.add_pos_left Nat.zero_lt_one _))

private theorem polyDiffDegBound_le_tExpD {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (polyDiffDegBound q k : ℝ) ≤ tExpD q k := by
  rw [polyDiffDegBound, tExpD_def]
  have h1 : ((min k ((q - 1) * (1 + Nat.log q k)) : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast min_le_left k ((q - 1) * (1 + Nat.log q k))
  have h2 : ((min k ((q - 1) * (1 + Nat.log q k)) : ℕ) : ℝ) ≤
      ((q : ℝ) - 1) * (1 + Real.logb (q : ℝ) (k : ℝ)) := by
    have hm : ((min k ((q - 1) * (1 + Nat.log q k)) : ℕ) : ℝ) ≤
        (((q - 1) * (1 + Nat.log q k) : ℕ) : ℝ) := by
      exact_mod_cast min_le_right k ((q - 1) * (1 + Nat.log q k))
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq_ge : 1 ≤ q := by omega
    have hcast : (((q - 1) * (1 + Nat.log q k) : ℕ) : ℝ) =
        ((q : ℝ) - 1) * (1 + (Nat.log q k : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hq_ge, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    have hlog : (Nat.log q k : ℝ) ≤ Real.logb (q : ℝ) (k : ℝ) := by
      have hpow : (q : ℝ) ^ (Nat.log q k) ≤ (k : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self q (by omega : k ≠ 0)
      have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (Nat.log q k) := pow_pos (by linarith) _
      have hle := Real.logb_le_logb_of_le hq1 hpow_pos hpow
      rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hle
      exact hle
    have hq_sub : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    refine hm.trans ?_
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (by linarith) hq_sub
  exact le_min h1 h2

private theorem sum_digits_le_polyDiffDegBound {q k t : ℕ} (hq : 2 ≤ q) (ht : t ≤ k) :
    (q.digits t).sum ≤ polyDiffDegBound q k := by
  have hq1 : 1 < q := by omega
  have h1 : (q.digits t).sum ≤ k := by
    have hsum : (q.digits t).sum ≤ Nat.ofDigits q (q.digits t) :=
      Nat.sum_le_ofDigits (q.digits t) (by omega)
    rw [Nat.ofDigits_digits] at hsum
    exact hsum.trans ht
  have h2 : (q.digits t).sum ≤ (q - 1) * (1 + Nat.log q k) := by
    have hdig : (q.digits t).sum ≤ (q.digits t).length * (q - 1) := by
      have hle : ∀ d ∈ q.digits t, d ≤ q - 1 :=
        fun d hd ↦ Nat.le_sub_one_of_lt (Nat.digits_lt_base hq1 hd)
      simpa [smul_eq_mul] using List.sum_le_length_nsmul (q.digits t) (q - 1) hle
    have hlen : (q.digits t).length ≤ 1 + Nat.log q k := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · rw [Nat.length_digits q t hq1 ht0, Nat.add_comm]
        exact Nat.add_le_add_left (Nat.log_mono_right ht) 1
    calc
      (q.digits t).sum ≤ (q.digits t).length * (q - 1) := hdig
      _ ≤ (1 + Nat.log q k) * (q - 1) := Nat.mul_le_mul_right _ hlen
      _ = (q - 1) * (1 + Nat.log q k) := Nat.mul_comm _ _
  exact le_min h1 h2

private theorem totalDegree_polyMapPhi_le {F : Type*} [Field F] [Fintype F]
    {f : Polynomial F} {k m n : ℕ} (hk : f.degree = (k : WithBot ℕ)) (i : Fin n) :
    (polyMapPhi F f m n i).totalDegree ≤ polyDiffDegBound (Fintype.card F) k := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnat : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hk
  refine maxCoeffDeg_sum (fun t ht ↦ ?_) (i : ℕ)
  have ht_le : t ≤ k := by
    rw [Finset.mem_range, hnat] at ht
    exact Nat.lt_succ_iff.mp ht
  have hdig : ((Fintype.card F).digits t).sum ≤ polyDiffDegBound (Fintype.card F) k :=
    sum_digits_le_polyDiffDegBound hq ht_le
  refine maxCoeffDeg_mono ?_ (by simpa using hdig)
  simpa using maxCoeffDeg_mul (maxCoeffDeg_C_C (f.coeff t))
    (maxCoeffDeg_digitsPolyAux F (Fintype.card F) m 0 ((Fintype.card F).digits t))

private theorem comp_polyOfTuple_degree_lt {F : Type*} [Field F]
    {f : Polynomial F} {k m n : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ))
    (hn : 1 ≤ n) (hm_le : k * (m - 1) ≤ n - 1) (a : Fin m → F) :
    (f.comp (polyOfTuple a)).degree < (n : WithBot ℕ) := by
  by_cases hcomp : f.comp (polyOfTuple a) = 0
  · rw [hcomp, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe n
  · rw [← Polynomial.natDegree_lt_iff_degree_lt hcomp, Polynomial.natDegree_comp]
    have hnat : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hk
    rw [hnat]
    by_cases hpol : polyOfTuple a = 0
    · exfalso
      apply hcomp
      rw [hpol, Polynomial.comp_zero, ← Polynomial.coeff_zero_eq_eval_zero, hf0, Polynomial.C_0]
    · have hpol_nat : (polyOfTuple a).natDegree ≤ m - 1 := by
        have hlt := (Polynomial.natDegree_lt_iff_degree_lt hpol).mpr (polyOfTuple_degree_lt a)
        omega
      calc
        k * (polyOfTuple a).natDegree ≤ k * (m - 1) := Nat.mul_le_mul_left k hpol_nat
        _ ≤ n - 1 := hm_le
        _ < n := Nat.sub_lt hn Nat.one_pos

private theorem mem_polyMapPhi_preimage_zero_iff {F : Type*} [Field F] [Fintype F]
    {f : Polynomial F} {k m n : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ))
    (hk_pos : 1 ≤ k) (hn : 1 ≤ n) (hm_pos : 1 ≤ m) (hm_le : k * (m - 1) ≤ n - 1)
    (a : Fin m → F) :
    (fun i ↦ MvPolynomial.eval a (polyMapPhi F f m n i)) = 0 ↔
      f.IsRoot (a ⟨0, hm_pos⟩) ∧ ∀ j : Fin m, j.1 ≠ 0 → a j = 0 := by
  have hnat : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hk
  constructor
  · intro ha
    have hcomp_zero : f.comp (polyOfTuple a) = 0 := by
      have hdeg := comp_polyOfTuple_degree_lt hf0 hk hn hm_le a
      have heq : polyToTuple n (f.comp (polyOfTuple a)) = polyToTuple n 0 := by
        ext i
        rw [polyToTuple, ← eval_polyMapPhi, congrFun ha i]
        simp [polyToTuple]
      exact polyToTuple_injOn n hdeg (by simp) heq
    have hpol_nat : (polyOfTuple a).natDegree = 0 := by
      by_contra hne
      have hcomp_nat : (f.comp (polyOfTuple a)).natDegree = 0 := by rw [hcomp_zero, natDegree_zero]
      rw [Polynomial.natDegree_comp, hnat] at hcomp_nat
      have hpos : 0 < k * (polyOfTuple a).natDegree :=
        Nat.mul_pos hk_pos (Nat.pos_of_ne_zero hne)
      omega
    have hpol_C : polyOfTuple a = Polynomial.C (a ⟨0, hm_pos⟩) := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hpol_nat
      have hc0 : (polyOfTuple a).coeff 0 = a ⟨0, hm_pos⟩ := polyOfTuple_coeff a ⟨0, hm_pos⟩
      rwa [hc0] at hC
    have hroot : f.eval (a ⟨0, hm_pos⟩) = 0 := by
      have hC0 : Polynomial.C (f.eval (a ⟨0, hm_pos⟩)) = Polynomial.C 0 := by
        simpa [hpol_C, Polynomial.comp_C] using hcomp_zero
      exact Polynomial.C_inj.mp hC0
    refine ⟨hroot, fun j hj ↦ ?_⟩
    have hzero_coeff : (polyOfTuple a).coeff j.1 = 0 := by
      rw [hpol_C, Polynomial.coeff_C_of_ne_zero hj]
    simpa [polyOfTuple_coeff] using hzero_coeff
  · rintro ⟨hr, hjz⟩
    have ha_eq : a = fun j : Fin m ↦ if j.1 = 0 then a ⟨0, hm_pos⟩ else 0 := by
      ext j
      rcases eq_or_ne j.1 0 with hj | hj
      · have hj0 : j = ⟨0, hm_pos⟩ := Fin.ext hj
        simp [hj0]
      · simp [hj, hjz j hj]
    have hpol : polyOfTuple a = Polynomial.C (a ⟨0, hm_pos⟩) := by
      rw [ha_eq]
      ext s
      rw [polyOfTuple]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rcases eq_or_ne s 0 with rfl | hs
      · rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
        · simp
        · intro j _ hj0
          have hj : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp [hj]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_C_of_ne_zero hs]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j.1 = 0
        · simp [hj, hs]
        · simp [hj]
    ext i
    rw [eval_polyMapPhi, hpol, Polynomial.comp_C, hr, Polynomial.C_0, Polynomial.coeff_zero]
    rfl

private noncomputable def polyMapPhiZeroSet (F : Type*) [Field F] [Fintype F]
    (f : Polynomial F) (m n : ℕ) : Finset (Fin m → F) :=
  by classical exact Finset.univ.filter (fun a : Fin m → F ↦
    (fun i ↦ MvPolynomial.eval a (polyMapPhi F f m n i)) = 0)

private theorem mem_polyMapPhiZeroSet_iff (F : Type*) [Field F] [Fintype F]
    (f : Polynomial F) (m n : ℕ) (a : Fin m → F) :
    a ∈ polyMapPhiZeroSet F f m n ↔
      (fun i ↦ MvPolynomial.eval a (polyMapPhi F f m n i)) = 0 := by
  classical
  simp [polyMapPhiZeroSet]

private theorem card_polyMapPhi_preimage_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : Polynomial F} {k m n : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ))
    (hk_pos : 1 ≤ k) (hn : 1 ≤ n) (hm_pos : 1 ≤ m) (hm_le : k * (m - 1) ≤ n - 1) :
    (polyMapPhiZeroSet F f m n).card = f.roots.toFinset.card := by
  classical
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hk
  refine Finset.card_bij (fun a _ ↦ a ⟨0, hm_pos⟩) ?_ ?_ ?_
  · intro a ha
    have ha' := ((mem_polyMapPhi_preimage_zero_iff hf0 hk hk_pos hn hm_pos hm_le a).mp
      ((mem_polyMapPhiZeroSet_iff F f m n a).mp ha)).1
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr ha')
  · intro a₁ ha₁ a₂ ha₂ h0
    have hz₁ := ((mem_polyMapPhi_preimage_zero_iff hf0 hk hk_pos hn hm_pos hm_le a₁).mp
      ((mem_polyMapPhiZeroSet_iff F f m n a₁).mp ha₁)).2
    have hz₂ := ((mem_polyMapPhi_preimage_zero_iff hf0 hk hk_pos hn hm_pos hm_le a₂).mp
      ((mem_polyMapPhiZeroSet_iff F f m n a₂).mp ha₂)).2
    ext j
    rcases eq_or_ne j.1 0 with hj | hj
    · have hj0 : j = ⟨0, hm_pos⟩ := Fin.ext hj
      simpa [hj0] using h0
    · rw [hz₁ j hj, hz₂ j hj]
  · intro r hr
    have hr' : f.IsRoot r := (Polynomial.mem_roots hf_ne).mp (Multiset.mem_toFinset.mp hr)
    let a : Fin m → F := fun j ↦ if j.1 = 0 then r else 0
    have ha_mem : a ∈ polyMapPhiZeroSet F f m n := by
      rw [mem_polyMapPhiZeroSet_iff]
      exact (mem_polyMapPhi_preimage_zero_iff hf0 hk hk_pos hn hm_pos hm_le a).mpr
        ⟨by simpa [a] using hr', fun j hj ↦ by simp [a, hj]⟩
    exact ⟨a, ha_mem, by simp [a]⟩

private theorem sum_eval_polyMapPhi_preimage_zero_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {f : Polynomial F} {k m n : ℕ} (hf0 : f.coeff 0 = 0)
    (hk : f.degree = (k : WithBot ℕ)) (hk_pos : 1 ≤ k) (hn : 1 ≤ n) (hm_pos : 1 ≤ m)
    (hm_le : k * (m - 1) ≤ n - 1) :
    (∑ a ∈ polyMapPhiZeroSet F f m n, MvPolynomial.eval a (1 : MvPolynomial (Fin m) F)) =
      (f.roots.toFinset.card : F) := by
  simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  exact card_polyMapPhi_preimage_zero hf0 hk hk_pos hn hm_pos hm_le

/-! ### Core Polynomial-Method Bound -/

private theorem card_le_matrix_rank_of_diag_ne_zero {F α : Type*} [Field F] [Fintype α]
    (A : Finset α) (M : Matrix α α F)
    (hdiag : ∀ u ∈ A, M u u ≠ 0) (hoff : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → M u v = 0) :
    A.card ≤ M.rank := by
  classical
  let vec (v : ↥A) : LinearMap.range M.mulVecLin :=
    ⟨M.mulVecLin (Pi.single v.1 (1 : F)), ⟨Pi.single v.1 (1 : F), rfl⟩⟩
  have hli : LinearIndependent F vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hu : ((∑ v : ↥A, c v • vec v : LinearMap.range M.mulVecLin) : α → F) u.1 = 0 := by
      have hc0 := congrArg Subtype.val hc
      simpa using congrFun hc0 u.1
    have hsum : ((∑ v : ↥A, c v • vec v : LinearMap.range M.mulVecLin) : α → F) u.1 =
        ∑ v : ↥A, c v * M u.1 v.1 := by
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
      dsimp [vec]
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    rw [hsum, Finset.sum_eq_single u] at hu
    · exact (mul_eq_zero.mp hu).resolve_right (hdiag u.1 u.2)
    · intro v _ hvu
      have hne : u.1 ≠ v.1 := fun h ↦ hvu (Subtype.ext h).symm
      rw [hoff u.1 u.2 v.1 v.2 hne, mul_zero]
    · intro hu_mem
      exact absurd (Finset.mem_univ u) hu_mem
  calc
    A.card = Fintype.card ↥A := (Fintype.card_coe A).symm
    _ ≤ Module.finrank F (LinearMap.range M.mulVecLin) := hli.fintype_card_le_finrank
    _ = M.rank := rfl

private theorem card_le_of_isPolyDiffFree_of_weight {F : Type*} [Field F] [Fintype F]
    {f : Polynomial F} {k n : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ))
    (hk2 : 2 ≤ k) (hn : 1 ≤ n)
    {A : Finset (Polynomial F)} (hdegA : ∀ p ∈ A, p.degree < (n : WithBot ℕ))
    (hfree : IsPolyDiffFree f A)
    {μ : MvPolynomial (Fin ((n - 1) / k + 1)) F}
    (hμ : ∑ a ∈ polyMapPhiZeroSet F f ((n - 1) / k + 1) n, MvPolynomial.eval a μ ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (A.card : ℝ) ≤
      (2 / x ^ ((μ.totalDegree : ℝ) / (2 * (polyDiffDegBound (Fintype.card F) k : ℝ)))) *
        (tExpRatio (Fintype.card F) k x) ^ n := by
  classical
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hk_pos : 1 ≤ k := by omega
  let m : ℕ := (n - 1) / k + 1
  have hm_le : k * (m - 1) ≤ n - 1 := by
    simpa [m] using Nat.mul_div_le (n - 1) k
  have hn_le_km : n ≤ k * m := by
    have hdiv := Nat.div_add_mod (n - 1) k
    have hmod := Nat.mod_lt (n - 1) hk_pos
    have hmul : k * m = k * ((n - 1) / k) + k := by simp [m, Nat.mul_add]
    omega
  let dInt : ℕ := polyDiffDegBound q k
  have hdInt_pos : 0 < dInt := polyDiffDegBound_pos hq hk_pos
  have hdInt_le_d : (dInt : ℝ) ≤ tExpD q k := polyDiffDegBound_le_tExpD hq hk_pos
  let Φ : Fin n → MvPolynomial (Fin m) F := polyMapPhi F f m n
  have hΦ_deg : ∀ i : Fin n, (Φ i).totalDegree ≤ dInt :=
    fun i ↦ totalDegree_polyMapPhi_le hk i
  have hμ' :
      ∑ a ∈ by classical exact Finset.univ.filter (fun a : Fin m → F ↦
        (fun i ↦ MvPolynomial.eval a (Φ i)) = 0), MvPolynomial.eval a μ ≠ 0 := by
    refine ne_of_eq_of_ne (Finset.sum_congr (Finset.ext fun a ↦ ?_) fun _ _ ↦ rfl) hμ
    rw [Finset.mem_filter, mem_polyMapPhiZeroSet_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨P, hP_deg, hP_zero, hP_supp⟩ :=
    exists_poly_support_subset_range_of_sum_ne_zero hdInt_pos Φ hΦ_deg μ hμ'
  let e := Polynomial.degreeLTEquiv F n
  let A_vec : Finset (Fin n → F) :=
    Finset.univ.filter (fun u : Fin n → F ↦ (e.symm u : Polynomial F) ∈ A)
  have hA_card : A_vec.card = A.card := by
    refine Finset.card_bij (fun u _ ↦ (e.symm u : Polynomial F)) ?_ ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · intro u _ v _ huv
      exact e.symm.injective (Subtype.ext huv)
    · intro p hp
      let p' : Polynomial.degreeLT F n := ⟨p, Polynomial.mem_degreeLT.mpr (hdegA p hp)⟩
      refine ⟨e p', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [p'] using hp
      · simp [p']
  let M : Matrix (Fin n → F) (Fin n → F) F :=
    Matrix.of fun u v ↦ MvPolynomial.eval (u - v) P
  have hdiag : ∀ u ∈ A_vec, M u u ≠ 0 := by
    intro u _
    simpa [M] using hP_zero
  have hoff : ∀ u ∈ A_vec, ∀ v ∈ A_vec, u ≠ v → M u v = 0 := by
    intro u hu v hv huv
    by_contra hne
    obtain ⟨a, ha⟩ := hP_supp (u - v) hne
    have hp₁ : (e.symm u : Polynomial F) ∈ A := (Finset.mem_filter.mp hu).2
    have hp₂ : (e.symm v : Polynomial F) ∈ A := (Finset.mem_filter.mp hv).2
    have hp_ne : (e.symm u : Polynomial F) ≠ (e.symm v : Polynomial F) :=
      fun h ↦ huv (e.symm.injective (Subtype.ext h))
    have hcomp_deg : (f.comp (polyOfTuple a)).degree < (n : WithBot ℕ) :=
      comp_polyOfTuple_degree_lt hf0 hk hn hm_le a
    have he_eq : e ⟨f.comp (polyOfTuple a), Polynomial.mem_degreeLT.mpr hcomp_deg⟩ =
        e (e.symm u - e.symm v) := by
      rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
      ext i
      rw [← ha]
      change (f.comp (polyOfTuple a)).coeff (i : ℕ) = MvPolynomial.eval a (Φ i)
      exact (eval_polyMapPhi f a i).symm
    have hdiff : (e.symm u : Polynomial F) - (e.symm v : Polynomial F) = f.comp (polyOfTuple a) :=
      (congrArg Subtype.val (e.injective he_eq)).symm
    exact hfree _ hp₁ _ hp₂ hp_ne (polyOfTuple a) hdiff
  have hrank_ge : A.card ≤ M.rank := by
    rw [← hA_card]
    exact card_le_matrix_rank_of_diag_ne_zero A_vec M hdiag hoff
  have hrank_le :
      M.rank ≤
        2 * (Finset.univ.filter fun α : Fin n → Fin q ↦
          (∑ i : Fin n, (α i : ℕ)) ≤ P.totalDegree / 2).card :=
    matrix_rank_eval_sub_le P
  let S_idx : Finset (Fin n → Fin q) :=
    Finset.univ.filter fun α : Fin n → Fin q ↦ (∑ i : Fin n, (α i : ℕ)) ≤ P.totalDegree / 2
  have hcard_idx : A.card ≤ 2 * S_idx.card := hrank_ge.trans hrank_le
  let E : ℝ := ((q : ℝ) - 1) * ((n : ℝ) - (m : ℝ) / (dInt : ℝ)) + (μ.totalDegree : ℝ) / (dInt : ℝ)
  have hP_half_le : ((P.totalDegree / 2 : ℕ) : ℝ) ≤ E / 2 := by
    have hnat_half : ((P.totalDegree / 2 : ℕ) : ℝ) ≤ (P.totalDegree : ℝ) / 2 := by
      have h2 : 2 * (P.totalDegree / 2) ≤ P.totalDegree := Nat.mul_div_le P.totalDegree 2
      have h2r : (2 : ℝ) * ((P.totalDegree / 2 : ℕ) : ℝ) ≤ (P.totalDegree : ℝ) := by
        exact_mod_cast h2
      linarith
    have hE : (P.totalDegree : ℝ) ≤ E := hP_deg
    linarith
  have hE_le : E / 2 ≤
      tExpExp q k * (n : ℝ) + (μ.totalDegree : ℝ) / (2 * (dInt : ℝ)) := by
    have hd_pos : (0 : ℝ) < tExpD q k := tExpD_pos hq hk_pos
    have hdInt_rpos : (0 : ℝ) < (dInt : ℝ) := Nat.cast_pos.mpr hdInt_pos
    have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hnk_le_m : (n : ℝ) / (k : ℝ) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hk_rpos]
      exact_mod_cast (by simpa [Nat.mul_comm] using hn_le_km : n ≤ m * k)
    have hdiv_le : ((n : ℝ) / (k : ℝ)) / tExpD q k ≤ (m : ℝ) / (dInt : ℝ) :=
      div_le_div₀ (by positivity) hnk_le_m hdInt_rpos hdInt_le_d
    have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hmul_le : ((q : ℝ) - 1) * (((n : ℝ) / (k : ℝ)) / tExpD q k) ≤
        ((q : ℝ) - 1) * ((m : ℝ) / (dInt : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv_le hq1_nonneg
    have hleft : tExpExp q k * (n : ℝ) =
        ((q : ℝ) - 1) * (n : ℝ) / 2 -
          ((q : ℝ) - 1) * (((n : ℝ) / (k : ℝ)) / tExpD q k) / 2 := by
      rw [tExpExp_def]
      field_simp [hk_rpos.ne', hd_pos.ne']
    have hE_eq : E / 2 =
        ((q : ℝ) - 1) * (n : ℝ) / 2 - ((q : ℝ) - 1) * ((m : ℝ) / (dInt : ℝ)) / 2 +
          (μ.totalDegree : ℝ) / (2 * (dInt : ℝ)) := by
      dsimp [E]
      ring
    rw [hE_eq, hleft]
    linarith
  have hsum_idx :
      (S_idx.card : ℝ) * x ^ (E / 2) ≤ (∑ j ∈ Finset.range q, x ^ j) ^ n := by
    have hterm : ∀ α ∈ S_idx, x ^ (E / 2) ≤ ∏ i : Fin n, x ^ ((α i : ℕ)) := by
      intro α hα
      have hα_le : (∑ i : Fin n, (α i : ℕ)) ≤ P.totalDegree / 2 :=
        (Finset.mem_filter.mp hα).2
      have hα_r : ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) ≤ E / 2 := by
        have h1 : ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) ≤ ((P.totalDegree / 2 : ℕ) : ℝ) := by
          exact_mod_cast hα_le
        exact h1.trans hP_half_le
      calc
        x ^ (E / 2) ≤ x ^ ((∑ i : Fin n, (α i : ℕ) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hα_r
        _ = x ^ (∑ i : Fin n, (α i : ℕ)) := Real.rpow_natCast x _
        _ = ∏ i : Fin n, x ^ ((α i : ℕ)) := by rw [Finset.prod_pow_eq_pow_sum]
    calc
      (S_idx.card : ℝ) * x ^ (E / 2)
        = ∑ _α ∈ S_idx, x ^ (E / 2) := by simp [Finset.sum_const]
      _ ≤ ∑ α ∈ S_idx, ∏ i : Fin n, x ^ ((α i : ℕ)) := Finset.sum_le_sum hterm
      _ ≤ ∑ α : Fin n → Fin q, ∏ i : Fin n, x ^ ((α i : ℕ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun α ↦
            Finset.prod_nonneg fun i _ ↦ pow_nonneg hx.1.le _
      _ = ∏ _i : Fin n, ∑ j : Fin q, x ^ (j : ℕ) :=
          (Fintype.prod_sum (fun (_ : Fin n) (j : Fin q) ↦ x ^ (j : ℕ))).symm
      _ = (∑ j ∈ Finset.range q, x ^ j) ^ n := by
          simp [Fin.sum_univ_eq_sum_range]
  let errExp : ℝ := (μ.totalDegree : ℝ) / (2 * (dInt : ℝ))
  have hx_exp :
      x ^ (tExpExp q k * (n : ℝ) + errExp) ≤ x ^ (E / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hE_le
  have hden_pos : 0 < x ^ tExpExp q k := Real.rpow_pos_of_pos hx.1 _
  have herr_pos : 0 < x ^ errExp := Real.rpow_pos_of_pos hx.1 _
  have hx_split :
      x ^ (tExpExp q k * (n : ℝ) + errExp) = (x ^ tExpExp q k) ^ n * x ^ errExp := by
    rw [Real.rpow_add hx.1, ← Real.rpow_natCast (x ^ tExpExp q k) n, ← Real.rpow_mul hx.1.le]
  have hA_r : (A.card : ℝ) ≤ 2 * (S_idx.card : ℝ) := by exact_mod_cast hcard_idx
  have hmul_prod :
      (A.card : ℝ) * ((x ^ tExpExp q k) ^ n * x ^ errExp) ≤
        2 * (∑ j ∈ Finset.range q, x ^ j) ^ n := by
    calc
      (A.card : ℝ) * ((x ^ tExpExp q k) ^ n * x ^ errExp)
        = (A.card : ℝ) * x ^ (tExpExp q k * (n : ℝ) + errExp) := by rw [hx_split]
      _ ≤ (A.card : ℝ) * x ^ (E / 2) :=
          mul_le_mul_of_nonneg_left hx_exp (Nat.cast_nonneg _)
      _ ≤ (2 * (S_idx.card : ℝ)) * x ^ (E / 2) :=
          mul_le_mul_of_nonneg_right hA_r (Real.rpow_nonneg hx.1.le _)
      _ = 2 * ((S_idx.card : ℝ) * x ^ (E / 2)) := by ring
      _ ≤ 2 * (∑ j ∈ Finset.range q, x ^ j) ^ n :=
          mul_le_mul_of_nonneg_left hsum_idx (by norm_num)
  have hpow_pos : 0 < (x ^ tExpExp q k) ^ n * x ^ errExp :=
    mul_pos (pow_pos hden_pos n) herr_pos
  have hfinal :
      (A.card : ℝ) ≤
        (2 / x ^ errExp) * ((∑ j ∈ Finset.range q, x ^ j) / x ^ tExpExp q k) ^ n := by
    rw [← le_div_iff₀ hpow_pos] at hmul_prod
    refine hmul_prod.trans_eq ?_
    rw [div_pow]
    ring
  simpa [tExpRatio_def] using hfinal

private theorem card_le_one_of_degree_one {F : Type*} [Field F] {f : Polynomial F}
    (hf0 : f.coeff 0 = 0) (hk : f.degree = (1 : WithBot ℕ)) {A : Finset (Polynomial F)}
    (hfree : IsPolyDiffFree f A) : A.card ≤ 1 := by
  have hnat : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hk
  have hc1 : f.coeff 1 ≠ 0 := by
    rw [← hnat]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hk)
  have hf_eq : f = Polynomial.C (f.coeff 1) * Polynomial.X := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow f
    rw [hnat, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, hf0,
      Polynomial.C_0, zero_add] at hsum
    exact hsum
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  by_contra hne
  let b : Polynomial F := Polynomial.C (f.coeff 1)⁻¹ * (p₁ - p₂)
  have hcomp : f.comp b = p₁ - p₂ := by
    dsimp [b]
    nth_rw 1 [hf_eq]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, mul_inv_cancel₀ hc1, Polynomial.C_1, one_mul]
  exact hfree p₁ hp₁ p₂ hp₂ hne b hcomp.symm

private theorem natCast_coprime_ne_zero {F : Type*} [Field F] [Fintype F]
    {N : ℕ} (hcop : Nat.Coprime N (Fintype.card F)) : (N : F) ≠ 0 := by
  intro hN
  let p : ℕ := ringChar F
  have hq0 : ((Fintype.card F : ℕ) : F) = 0 := by simp
  have hpq : p ∣ Fintype.card F := (ringChar.spec F (Fintype.card F)).mp hq0
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_dvd_iff] at hpq
    exact Fintype.card_ne_zero hpq
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
  have hpN : p ∣ N := (ringChar.spec F N).mp hN
  have hpdvd1 : p ∣ Nat.gcd N (Fintype.card F) := Nat.dvd_gcd hpN hpq
  rw [hcop] at hpdvd1
  exact hp_prime.not_dvd_one hpdvd1

private theorem natDegree_pos_of_coeff_zero {F : Type*} [Field F] {f : Polynomial F} {k : ℕ}
    (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ)) : 1 ≤ k := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hk
  have hnat : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hk
  by_contra hk0
  have hk_eq : k = 0 := by omega
  have hfC := Polynomial.eq_C_of_natDegree_eq_zero (hnat.trans hk_eq)
  rw [hf0, Polynomial.C_0] at hfC
  exact hf_ne hfC

/-! ### Main Polynomial-Ring Sárközy Theorems -/

/-- Green's polynomial-ring Sárközy theorem with the explicit base `tExp (Fintype.card F) k`,
proved directly from the polynomial-method support lemma with weight `μ = 1`. -/
theorem green_polyRingSarkozy_bound_tExp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : Polynomial F} {k : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ))
    (hcop : Nat.Coprime f.roots.toFinset.card (Fintype.card F)) (n : ℕ) :
    (polyRingSarkozyMax f n : ℝ) ≤ 2 * (tExp (Fintype.card F) k) ^ n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk_pos : 1 ≤ k := natDegree_pos_of_coeff_zero hf0 hk
  have ht_ge : 1 ≤ tExp (Fintype.card F) k := one_le_tExp hq hk_pos
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rcases eq_or_lt_of_le hk_pos with rfl | hk2
  · obtain ⟨A, _, hfree, hcardA⟩ := exists_polyRingSarkozyMax_spec f n
    have hle1 : (A.card : ℝ) ≤ 1 := by exact_mod_cast card_le_one_of_degree_one hf0 hk hfree
    rw [← hcardA]
    have hpow : (1 : ℝ) ≤ (tExp (Fintype.card F) 1) ^ n := one_le_pow₀ ht_ge
    linarith
  · obtain ⟨A, hdegA, hfree, hcardA⟩ := exists_polyRingSarkozyMax_spec f n
    rw [← hcardA]
    let m : ℕ := (n - 1) / k + 1
    have hm_pos : 1 ≤ m := Nat.succ_pos _
    have hm_le : k * (m - 1) ≤ n - 1 := by
      simpa [m] using Nat.mul_div_le (n - 1) k
    have hsum_eq := sum_eval_polyMapPhi_preimage_zero_one hf0 hk hk_pos hn hm_pos hm_le
    have hμ :
        ∑ a ∈ polyMapPhiZeroSet F f m n, MvPolynomial.eval a (1 : MvPolynomial (Fin m) F) ≠ 0 := by
      rw [hsum_eq]
      exact natCast_coprime_ne_zero hcop
    obtain ⟨x, hx, hxmin⟩ := exists_tExpRatio_eq_tExp_of_two_le hq hk2
    have hbound := card_le_of_isPolyDiffFree_of_weight hf0 hk hk2 hn hdegA hfree hμ hx
    have hdegμ : (1 : MvPolynomial (Fin m) F).totalDegree = 0 := MvPolynomial.totalDegree_one
    rw [hdegμ, Nat.cast_zero, zero_div, Real.rpow_zero, div_one, hxmin] at hbound
    exact hbound

/-- Green's polynomial-ring Sárközy theorem under the coprime-root hypothesis. -/
theorem green_polyRingSarkozy_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : Polynomial F} {k : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ))
    (hcop : Nat.Coprime f.roots.toFinset.card (Fintype.card F)) :
    ∃ t : ℝ, 0 < t ∧ t < (Fintype.card F : ℝ) ∧
      ∀ n : ℕ, (polyRingSarkozyMax f n : ℝ) ≤ 2 * t ^ n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk_pos : 1 ≤ k := natDegree_pos_of_coeff_zero hf0 hk
  exact ⟨tExp (Fintype.card F) k, tExp_pos hq hk_pos, tExp_lt_card hq hk_pos,
    fun n ↦ green_polyRingSarkozy_bound_tExp hf0 hk hcop n⟩

/-- Polynomial-ring Sárközy theorem without the coprime-root hypothesis, achieving the
explicit exponential base `tExp (Fintype.card F) k`. -/
theorem polyRingSarkozy_bound_tExp {F : Type*} [Field F] [Fintype F]
    {f : Polynomial F} {k : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, (polyRingSarkozyMax f n : ℝ) ≤ c * (tExp (Fintype.card F) k) ^ n := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnat : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hk
  have hk_pos : 1 ≤ k := natDegree_pos_of_coeff_zero hf0 hk
  have ht_ge : 1 ≤ tExp (Fintype.card F) k := one_le_tExp hq hk_pos
  rcases eq_or_lt_of_le hk_pos with rfl | hk2
  · refine ⟨1, one_pos, fun n ↦ ?_⟩
    obtain ⟨A, _, hfree, hcardA⟩ := exists_polyRingSarkozyMax_spec f n
    have hle1 : (A.card : ℝ) ≤ 1 := by exact_mod_cast card_le_one_of_degree_one hf0 hk hfree
    rw [← hcardA, one_mul]
    exact hle1.trans (one_le_pow₀ ht_ge)
  · obtain ⟨x, hx, hxmin⟩ := exists_tExpRatio_eq_tExp_of_two_le hq hk2
    let dInt : ℕ := polyDiffDegBound (Fintype.card F) k
    have hdInt_pos : 0 < dInt := polyDiffDegBound_pos hq hk_pos
    let c : ℝ := 2 / x ^ (((k - 1 : ℕ) : ℝ) / (2 * (dInt : ℝ)))
    have hxpow_pos : 0 < x ^ (((k - 1 : ℕ) : ℝ) / (2 * (dInt : ℝ))) :=
      Real.rpow_pos_of_pos hx.1 _
    refine ⟨c, div_pos (by norm_num) hxpow_pos, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [polyRingSarkozyMax_zero, Nat.cast_one, pow_zero, mul_one]
      have hxpow_le : x ^ (((k - 1 : ℕ) : ℝ) / (2 * (dInt : ℝ))) ≤ 1 :=
        Real.rpow_le_one hx.1.le hx.2.le (by positivity)
      have hc2 : 2 ≤ c := by
        dsimp [c]
        rw [le_div_iff₀ hxpow_pos]
        nlinarith
      linarith
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      obtain ⟨A, hdegA, hfree, hcardA⟩ := exists_polyRingSarkozyMax_spec f n
      rw [← hcardA]
      let m : ℕ := (n - 1) / k + 1
      have hm_pos : 1 ≤ m := Nat.succ_pos _
      have hm_le : k * (m - 1) ≤ n - 1 := by
        simpa [m] using Nat.mul_div_le (n - 1) k
      let S0 : Finset (Fin m → F) := polyMapPhiZeroSet F f m n
      have hS0_pos : 1 ≤ S0.card := by
        rw [Finset.one_le_card]
        refine ⟨0, ?_⟩
        rw [mem_polyMapPhiZeroSet_iff]
        ext i
        change MvPolynomial.eval (0 : Fin m → F) (polyMapPhi F f m n i) = 0
        rw [eval_polyMapPhi]
        have hpol0 : polyOfTuple (0 : Fin m → F) = 0 := by simp [polyOfTuple]
        rw [hpol0, Polynomial.comp_zero, ← Polynomial.coeff_zero_eq_eval_zero, hf0,
          Polynomial.C_0, Polynomial.coeff_zero]
      have hS0_le : S0.card ≤ k := by
        have hcard_eq : S0.card = f.roots.toFinset.card :=
          card_polyMapPhi_preimage_zero hf0 hk hk_pos hn hm_pos hm_le
        rw [hcard_eq, ← hnat]
        exact (Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f)
      obtain ⟨μ, hμ_deg, hμ_sum⟩ := exists_weight_poly_sum_ne_zero S0 hS0_pos
      have hbound := card_le_of_isPolyDiffFree_of_weight hf0 hk hk2 hn hdegA hfree hμ_sum hx
      rw [hxmin] at hbound
      have hx_le_c :
          2 / x ^ ((μ.totalDegree : ℝ) / (2 * (dInt : ℝ))) ≤ c := by
        have hdeg_le : (μ.totalDegree : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast hμ_deg.trans (Nat.sub_le_sub_right hS0_le 1)
        have hexp_le :
            (μ.totalDegree : ℝ) / (2 * (dInt : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) / (2 * (dInt : ℝ)) :=
          div_le_div_of_nonneg_right hdeg_le (by positivity)
        have hpow_ge :
            x ^ (((k - 1 : ℕ) : ℝ) / (2 * (dInt : ℝ))) ≤
              x ^ ((μ.totalDegree : ℝ) / (2 * (dInt : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hexp_le
        exact div_le_div_of_nonneg_left (by norm_num) hxpow_pos hpow_ge
      have ht_nonneg : 0 ≤ (tExp (Fintype.card F) k) ^ n :=
        pow_nonneg (tExp_pos hq hk_pos).le n
      exact hbound.trans (mul_le_mul_of_nonneg_right hx_le_c ht_nonneg)

/-- Polynomial-ring Sárközy theorem: for any polynomial `f` of degree `k` over a finite field
with constant term zero, there exist `0 < t < q` and `c > 0` with `γ_{q,k}(n) ≤ c · t ^ n` for
all `n`. -/
theorem polyRingSarkozy_bound {F : Type*} [Field F] [Fintype F]
    {f : Polynomial F} {k : ℕ} (hf0 : f.coeff 0 = 0) (hk : f.degree = (k : WithBot ℕ)) :
    ∃ t : ℝ, 0 < t ∧ t < (Fintype.card F : ℝ) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, (polyRingSarkozyMax f n : ℝ) ≤ c * t ^ n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk_pos : 1 ≤ k := natDegree_pos_of_coeff_zero hf0 hk
  obtain ⟨c, hc, hbound⟩ := polyRingSarkozy_bound_tExp hf0 hk
  exact ⟨tExp (Fintype.card F) k, tExp_pos hq hk_pos, tExp_lt_card hq hk_pos, c, hc, hbound⟩

/-! ### Necessity of the Zero-Constant-Term Hypothesis (`T ^ q - T + 1`) -/

private noncomputable def shiftPoly {F : Type*} [Semiring F] {m : ℕ} (v : Fin m → F) :
    Polynomial F :=
  ∑ j : Fin m, Polynomial.C (v j) * Polynomial.X ^ ((j : ℕ) + 1)

private theorem shiftPoly_coeff_zero {F : Type*} [Semiring F] {m : ℕ} (v : Fin m → F) :
    (shiftPoly v).coeff 0 = 0 := by
  simp [shiftPoly]

private theorem shiftPoly_coeff_succ {F : Type*} [Semiring F] {m : ℕ} (v : Fin m → F)
    (j : Fin m) : (shiftPoly v).coeff ((j : ℕ) + 1) = v j := by
  classical
  simp only [shiftPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : (j : ℕ) + 1 ≠ (i : ℕ) + 1 := by
      intro h
      exact hij (Fin.ext (by omega))
    exact ite_eq_right hne
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem shiftPoly_injective {F : Type*} [Semiring F] (m : ℕ) :
    Function.Injective (shiftPoly (F := F) (m := m)) := by
  intro v w hvw
  ext j
  have := congrArg (fun p : Polynomial F ↦ p.coeff ((j : ℕ) + 1)) hvw
  simpa [shiftPoly_coeff_succ] using this

private theorem shiftPoly_degree_lt {F : Type*} [Semiring F] {n : ℕ} (hn : 1 ≤ n)
    (v : Fin (n - 1) → F) : (shiftPoly v).degree < (n : WithBot ℕ) := by
  rw [shiftPoly]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
  have hj : (j : ℕ) < n - 1 := j.is_lt
  refine (Polynomial.degree_C_mul_X_pow_le ((j : ℕ) + 1) (v j)).trans_lt ?_
  exact Nat.cast_lt.mpr (by omega)

/-- For `f = X ^ q - X + 1` over `F_q` and any `n ≥ 1`, the set of polynomials of degree `< n`
with zero constant term has cardinality `q ^ (n - 1)` and is `f`-difference-free. -/
theorem exists_polyDiffFree_X_pow_card_sub_X_add_one {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Finset (Polynomial F),
      (∀ p ∈ A, p.degree < (n : WithBot ℕ)) ∧
        IsPolyDiffFree ((Polynomial.X : Polynomial F) ^ Fintype.card F - Polynomial.X + 1) A ∧
        A.card = (Fintype.card F) ^ (n - 1) := by
  classical
  let f : Polynomial F := Polynomial.X ^ Fintype.card F - Polynomial.X + 1
  let A : Finset (Polynomial F) := Finset.univ.image (shiftPoly (F := F) (m := n - 1))
  refine ⟨A, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact shiftPoly_degree_lt hn v
  · intro p₁ hp₁ p₂ hp₂ _ b hb
    rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, rfl⟩
    have hcoeff_left : (shiftPoly v₁ - shiftPoly v₂).coeff 0 = 0 := by
      simp [shiftPoly_coeff_zero]
    have hcoeff_right : (f.comp b).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
      simp [f, FiniteField.pow_card]
    have h01 : (0 : F) = 1 := by
      rw [← hcoeff_left, hb, hcoeff_right]
    exact zero_ne_one h01
  · rw [Finset.card_image_of_injective _ (shiftPoly_injective (n - 1)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]

/-- Lower bound `q ^ (n - 1) ≤ polyRingSarkozyMax (X ^ q - X + 1) n` for `n ≥ 1`. -/
theorem le_polyRingSarkozyMax_X_pow_card_sub_X_add_one {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card F) ^ (n - 1) ≤
      polyRingSarkozyMax
        ((Polynomial.X : Polynomial F) ^ Fintype.card F - Polynomial.X + 1) n := by
  obtain ⟨A, hdeg, hfree, hcard⟩ := exists_polyDiffFree_X_pow_card_sub_X_add_one (F := F) hn
  exact hcard ▸ card_le_polyRingSarkozyMax hdeg hfree

/-- No power-saving bound `c · t ^ n` with `t < q` holds for `X ^ q - X + 1`, showing the
necessity of the zero-constant-term hypothesis. -/
theorem not_exists_power_saving_X_pow_card_sub_X_add_one (F : Type*) [Field F] [Fintype F] :
    ¬ ∃ t : ℝ, t < (Fintype.card F : ℝ) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ,
        (polyRingSarkozyMax
          ((Polynomial.X : Polynomial F) ^ Fintype.card F - Polynomial.X + 1) n : ℝ) ≤
          c * t ^ n := by
  rintro ⟨t, htq, c, hc, hbound⟩
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases ht_pos : 0 < t
  · have hratio_nonneg : 0 ≤ t / (q : ℝ) := div_nonneg ht_pos.le hq_pos.le
    have hratio_lt : t / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr htq
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
    have heps : 0 < 1 / (c * (q : ℝ)) := div_pos one_pos (mul_pos hc hq_pos)
    have hev := htend.eventually (gt_mem_nhds heps)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hpow_lt : (t / (q : ℝ)) ^ N < 1 / (c * (q : ℝ)) := hN₀ N (le_max_left _ _)
    have hle : ((q : ℝ) ^ (N - 1)) ≤ c * t ^ N := by
      have hnat : q ^ (N - 1) ≤
          polyRingSarkozyMax (Polynomial.X ^ Fintype.card F - Polynomial.X + 1 : Polynomial F) N :=
        le_polyRingSarkozyMax_X_pow_card_sub_X_add_one (F := F) hN1
      have hreal : ((q ^ (N - 1) : ℕ) : ℝ) ≤
          (polyRingSarkozyMax (Polynomial.X ^ Fintype.card F - Polynomial.X + 1 : Polynomial F) N :
            ℝ) := by
        exact_mod_cast hnat
      simpa [q] using hreal.trans (hbound N)
    have hqN : (q : ℝ) ^ N = (q : ℝ) ^ (N - 1) * (q : ℝ) := by
      have hsub : N = (N - 1) + 1 := (Nat.sub_add_cancel hN1).symm
      conv_lhs => rw [hsub, pow_succ]
    have hcontra : 1 / (c * (q : ℝ)) ≤ (t / (q : ℝ)) ^ N := by
      rw [div_pow, div_le_div_iff₀ (mul_pos hc hq_pos) (pow_pos hq_pos N), one_mul]
      calc
        (q : ℝ) ^ N = (q : ℝ) ^ (N - 1) * (q : ℝ) := hqN
        _ ≤ (c * t ^ N) * (q : ℝ) := mul_le_mul_of_nonneg_right hle hq_pos.le
        _ = t ^ N * (c * (q : ℝ)) := by ring
    linarith
  · push Not at ht_pos
    have h1 : (1 : ℝ) ≤ c * t := by
      have hnat := le_polyRingSarkozyMax_X_pow_card_sub_X_add_one (F := F) (n := 1) le_rfl
      have hreal : (1 : ℝ) ≤
          (polyRingSarkozyMax (Polynomial.X ^ Fintype.card F - Polynomial.X + 1 : Polynomial F) 1 :
            ℝ) := by
        simpa using (Nat.cast_le (α := ℝ)).mpr hnat
      simpa using hreal.trans (hbound 1)
    have hct : c * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le ht_pos
    linarith

/-! ### Non-Vacuity and Separation Witnesses -/

/-- Over `ZMod p` with `p` prime, `X ^ p - X` has constant term zero. -/
theorem zmod_X_pow_prime_sub_X_coeff_zero (p : ℕ) [Fact p.Prime] :
    ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p))).coeff 0 = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hp.symm,
    Polynomial.coeff_X_zero, sub_zero]

/-- Over `ZMod p` with `p` prime, `X ^ p - X` has degree `p`. -/
theorem zmod_X_pow_prime_sub_X_degree (p : ℕ) [Fact p.Prime] :
    ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p))).degree = (p : WithBot ℕ) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hlt : (Polynomial.X : Polynomial (ZMod p)).degree <
      (Polynomial.X ^ p : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    simpa using (WithBot.coe_lt_coe.mpr hp1 : ((1 : ℕ) : WithBot ℕ) < (p : WithBot ℕ))
  rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

/-- Over `ZMod p` with `p` prime, `X ^ p - X` has `p` distinct roots in `ZMod p`. -/
theorem zmod_X_pow_prime_sub_X_roots_card (p : ℕ) [Fact p.Prime] :
    ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p))).roots.toFinset.card = p := by
  have hroots :
      ((Polynomial.X ^ Fintype.card (ZMod p) - Polynomial.X :
        Polynomial (ZMod p))).roots = Finset.univ.val :=
    FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card p] at hroots
  rw [hroots]
  simp [ZMod.card p]

/-- Over `ZMod p` with `p` prime, the number of roots of `X ^ p - X` is not coprime to `p`,
so Green's coprime-root hypothesis does not hold. -/
theorem zmod_X_pow_prime_sub_X_not_coprime (p : ℕ) [Fact p.Prime] :
    ¬ Nat.Coprime
        ((Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p))).roots.toFinset.card
        (Fintype.card (ZMod p)) := by
  rw [zmod_X_pow_prime_sub_X_roots_card p, ZMod.card p, Nat.coprime_self]
  exact (Fact.out : p.Prime).ne_one

/-- Separation witness: `polyRingSarkozy_bound` applies to `X ^ p - X` over `ZMod p` even though
its `p` roots are not coprime to `p`. -/
theorem zmod_X_pow_prime_sub_X_bound (p : ℕ) [Fact p.Prime] :
    ∃ t : ℝ, 0 < t ∧ t < (p : ℝ) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ,
        (polyRingSarkozyMax (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) n : ℝ) ≤
          c * t ^ n := by
  simpa [ZMod.card p] using
    polyRingSarkozy_bound
      (zmod_X_pow_prime_sub_X_coeff_zero p) (zmod_X_pow_prime_sub_X_degree p)

/-- Concrete positive witness over `ZMod 2`: `{0, X}` is `X ^ 2`-difference-free. -/
theorem zmod2_isPolyDiffFree_X_sq_pair :
    IsPolyDiffFree (Polynomial.X ^ 2 : Polynomial (ZMod 2)) {0, Polynomial.X} := by
  intro p₁ hp₁ p₂ hp₂ hne b hb
  have hp_diff : p₁ - p₂ = Polynomial.X := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · exact absurd rfl hne
    · simp only [zero_sub]
      ext k
      simp [CharTwo.neg_eq]
    · simp
    · exact absurd rfl hne
  have hnat : (Polynomial.X : Polynomial (ZMod 2)).natDegree =
      ((Polynomial.X ^ 2 : Polynomial (ZMod 2)).comp b).natDegree := by
    nth_rw 1 [← hp_diff, hb]
  rw [Polynomial.natDegree_X, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hnat
  omega

/-- Concrete negative witness over `ZMod 2`: `{0, X ^ 2}` is not `X ^ 2`-difference-free. -/
theorem zmod2_not_isPolyDiffFree_X_sq_pair :
    ¬ IsPolyDiffFree (Polynomial.X ^ 2 : Polynomial (ZMod 2)) {0, Polynomial.X ^ 2} := by
  intro hfree
  have hne : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    simp at hdeg
  have hdiff : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) - 0 =
      (Polynomial.X ^ 2 : Polynomial (ZMod 2)).comp Polynomial.X := by
    simp
  exact hfree (Polynomial.X ^ 2) (by simp) 0 (by simp) hne Polynomial.X hdiff

end Papers.arxiv_2212_12754
