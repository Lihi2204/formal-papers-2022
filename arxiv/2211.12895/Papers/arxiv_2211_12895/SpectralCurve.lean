module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v1), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2211_12895.Monodromy

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trigonal Spectral Curve and Leading Coefficients

Formalizes the polynomial monodromy matrix in `Matrix (Fin 3) (Fin 3) \mathbb{C}[X]`, its
tracelessness, and the trigonal spectral curve `\mu^3 + \mathcal{A}(\lambda)\mu +
\mathcal{B}(\lambda) = 0` with exact degrees and top two leading coefficients for all `n \ge 1` in
`arXiv:2211.12895v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».laxVkPoly`, `monodromyPoly`, `monodromyPoly_map_eval`,
  `trace_monodromyPoly_eq_zero`, `trace_monodromyMatrix_eq_zero`: polynomial monodromy matrix in
  `\mathbb{C}[X]` and tracelessness.
* `Papers.«arxiv-2211.12895».spectralCurveA`, `spectralCurveB`, `spectralCurveA_map`,
  `spectralCurveB_map`, `charpoly_fin_three`, `charpoly_eq_depressed_cubic_of_trace_zero`,
  `monodromyCurveA`, `monodromyCurveB`, `charpoly_monodromyPoly_eq`,
  `charpoly_monodromyMatrix_eq`, `monodromyCurveAB_leading`: depressed cubic characteristic
  polynomial and exact top two leading coefficients of `\mathcal{A}(\lambda)` and
  `\mathcal{B}(\lambda)` for all `n \ge 1`.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v1`),
  Discussions & conclusions (`\label{eq.curve.mu}`, lines 1049–1061):
  `laxVkPoly`, `monodromyPoly`, `monodromyCurveA`, `monodromyCurveB`, `monodromyCurveAB_leading`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix Polynomial

/-! ### Private Fin and polynomial-degree helpers -/

private lemma fin3_cases_zero {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (0 : Fin 3) = a := rfl
private lemma fin3_cases_one {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (1 : Fin 3) = f 0 := rfl
private lemma fin3_cases_two {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (2 : Fin 3) = f 1 := rfl
private lemma fin2_cases_one {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (1 : Fin 2) = f 0 := rfl

private lemma natDeg_C_le {R : Type*} [CommRing R] (a : R) : (Polynomial.C a).natDegree ≤ 0 :=
  (Polynomial.natDegree_C a).le
private lemma natDeg_C_mul_le {R : Type*} [CommRing R] (c : R) {f : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) : (Polynomial.C c * f).natDegree ≤ d :=
  (Polynomial.natDegree_C_mul_le c f).trans hf
private lemma natDeg_C_X_pow_le {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k).natDegree ≤ k :=
  natDeg_C_mul_le a (Polynomial.natDegree_X_pow_le k)
private lemma natDeg_add {R : Type*} [CommRing R] {f g : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (f + g).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hf hg)
private lemma natDeg_sub {R : Type*} [CommRing R] {f g : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (f - g).natDegree ≤ d :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le hf hg)
private lemma natDeg_mul {R : Type*} [CommRing R] {f g : R[X]} {df dg : ℕ}
    (hf : f.natDegree ≤ df) (hg : g.natDegree ≤ dg) : (f * g).natDegree ≤ df + dg :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg)
private lemma natDeg_mul3 {R : Type*} [CommRing R] {a b c : R[X]} {da db dc : ℕ}
    (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) (hc : c.natDegree ≤ dc) :
    (a * b * c).natDegree ≤ da + db + dc := natDeg_mul (natDeg_mul ha hb) hc
private lemma natDeg_ofNat_mul {R : Type*} [CommRing R] (k : ℕ) [k.AtLeastTwo] {f : R[X]}
    {d : ℕ} (hf : f.natDegree ≤ d) : (OfNat.ofNat k * f).natDegree ≤ d :=
  (natDeg_mul (Polynomial.natDegree_ofNat k).le hf).trans_eq (zero_add d)

private lemma natDeg_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (d : ℕ)
    (h : ∀ x ∈ s, (f x).natDegree ≤ d) : (∑ x ∈ s, f x).natDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact natDeg_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma coeff_eq_of_sub_natDeg {R : Type*} [CommRing R] {f g : R[X]} {d k : ℕ}
    (h : (f - g).natDegree ≤ d) (hdk : d < k) : f.coeff k = g.coeff k :=
  sub_eq_zero.mp <| by
    rw [← Polynomial.coeff_sub]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hdk)

private lemma leading_two_of_sub_natDeg {f : ℂ[X]} {d : ℕ} (hd : 2 ≤ d)
    (a b : ℂ) (ha : a ≠ 0)
    (hsub : (f - (Polynomial.C a * Polynomial.X ^ d +
      Polynomial.C b * Polynomial.X ^ (d - 1))).natDegree ≤ d - 2) :
    f.natDegree = d ∧ f.coeff d = a ∧ f.coeff (d - 1) = b := by
  let g : ℂ[X] := Polynomial.C a * Polynomial.X ^ d + Polynomial.C b * Polynomial.X ^ (d - 1)
  have hgc : ∀ k, g.coeff k = (if k = d then a else 0) + (if k = d - 1 then b else 0) :=
    fun k ↦ by simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  have hfd : f.coeff d = a := by
    rw [coeff_eq_of_sub_natDeg hsub (by omega), hgc]; split_ifs <;> first | omega | simp
  have hfd1 : f.coeff (d - 1) = b := by
    rw [coeff_eq_of_sub_natDeg hsub (by omega), hgc]; split_ifs <;> first | omega | simp
  have hle : f.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    rw [coeff_eq_of_sub_natDeg hsub (by omega), hgc]; split_ifs <;> first | omega | simp
  exact ⟨le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hfd]; exact ha)), hfd, hfd1⟩

/-! ### Polynomial monodromy matrix and tracelessness -/

/-- Recursive polynomial Lax matrices `V_k(\lambda, t)` in `Matrix (Fin 3) (Fin 3) ℂ[X]`. -/
noncomputable def laxVkPoly (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) : ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℂ[X]
  | 0, t => ((-Polynomial.X : ℂ[X]) • matrixJ.map (Polynomial.C : ℂ →+* ℂ[X])) +
      (matrixQ (p t) (q t)).map (Polynomial.C : ℂ →+* ℂ[X])
  | k + 1, t => (Polynomial.X : ℂ[X]) • laxVkPoly p q H G F k t +
      (blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t)
        (F (k + 1) t)).map (Polynomial.C : ℂ →+* ℂ[X])

@[simp, grind =]
theorem laxVkPoly_zero (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    laxVkPoly p q H G F 0 t =
      ((-Polynomial.X : ℂ[X]) • matrixJ.map Polynomial.C) +
        (matrixQ (p t) (q t)).map Polynomial.C := by rfl

@[simp, grind =]
theorem laxVkPoly_succ (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (t : ℝ) :
    laxVkPoly p q H G F (k + 1) t =
      (Polynomial.X : ℂ[X]) • laxVkPoly p q H G F k t +
        (blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t)
          (F (k + 1) t)).map Polynomial.C := by rfl

/-- Polynomial monodromy matrix `M(\lambda, t)` in `Matrix (Fin 3) (Fin 3) ℂ[X]`. -/
noncomputable def monodromyPoly (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ[X] :=
  laxVkPoly p q H G F n t +
    (∑ k ∈ Finset.Icc 1 (n - 1), Polynomial.C (c k) • laxVkPoly p q H G F (n - k) t) +
    Polynomial.C (c n) • laxVkPoly p q H G F 0 t + (matrixJn n c).map Polynomial.C

theorem monodromyPoly_def (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    monodromyPoly p q H G F n c t =
      laxVkPoly p q H G F n t +
        (∑ k ∈ Finset.Icc 1 (n - 1), Polynomial.C (c k) • laxVkPoly p q H G F (n - k) t) +
        Polynomial.C (c n) • laxVkPoly p q H G F 0 t + (matrixJn n c).map Polynomial.C := by rfl

@[simp, grind =]
theorem monodromyPoly_apply (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) (i j : Fin 3) :
    monodromyPoly p q H G F n c t i j =
      laxVkPoly p q H G F n t i j +
        (∑ k ∈ Finset.Icc 1 (n - 1), Polynomial.C (c k) * laxVkPoly p q H G F (n - k) t i j) +
        Polynomial.C (c n) * laxVkPoly p q H G F 0 t i j +
        Polynomial.C (matrixJn n c i j) := by
  simp [monodromyPoly_def, Matrix.sum_apply]; ring

private lemma map_eval_laxVkPoly (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (lam : ℂ) (t : ℝ) :
    (laxVkPoly p q H G F k t).map (Polynomial.evalRingHom lam) = laxVk p q H G F k lam t := by
  induction k with
  | zero =>
    refine Matrix.ext fun i j ↦ ?_
    simp only [laxVkPoly_zero, laxVk_zero, matrixU0_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
  | succ k ih =>
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun (congr_fun ih i) j
    simp only [Matrix.map_apply, Polynomial.coe_evalRingHom] at hij
    simp [laxVkPoly_succ, laxVk_succ, hij]

/-- Evaluating `monodromyPoly` at `X = \lambda` recovers `monodromyMatrix`. -/
theorem monodromyPoly_map_eval (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (lam : ℂ) (t : ℝ) :
    (monodromyPoly p q H G F n c t).map (Polynomial.evalRingHom lam) =
      monodromyMatrix p q H G F n c lam t := by
  refine Matrix.ext fun i j ↦ ?_
  have hk : ∀ k, (Polynomial.evalRingHom lam) (laxVkPoly p q H G F k t i j) =
      laxVk p q H G F k lam t i j := fun k ↦
    congr_fun (congr_fun (map_eval_laxVkPoly p q H G F k lam t) i) j
  simp only [Matrix.map_apply, monodromyPoly_apply, monodromyMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_add, map_sum, map_mul, hk,
    ← laxVk_zero p q H G F lam t]
  simp [Polynomial.coe_evalRingHom]

private lemma trace_map_eq_zero {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {M : Matrix (Fin 3) (Fin 3) R} (hM : Matrix.trace M = 0) :
    Matrix.trace (M.map φ) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply] at hM ⊢
  rw [← map_sum, hM, map_zero]

private lemma trace_laxVkPoly_eq_zero (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (t : ℝ) :
    Matrix.trace (laxVkPoly p q H G F k t) = 0 := by
  have hJ : Matrix.trace matrixJ = 0 := by
    simp [Matrix.trace, Fin.sum_univ_three, matrixJ_apply]; norm_num
  have hQ : Matrix.trace (matrixQ (p t) (q t)) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_three, matrixQ_apply, fin3_cases_one, fin3_cases_two]
  induction k with
  | zero =>
    rw [laxVkPoly_zero, Matrix.trace_add, Matrix.trace_smul,
      trace_map_eq_zero Polynomial.C hJ, trace_map_eq_zero Polynomial.C hQ, smul_zero, add_zero]
  | succ k ih =>
    have hV : Matrix.trace (blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t)
        (F (k + 1) t)) = 0 := by
      simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, blockV0_apply, fin3_cases_one,
        fin3_cases_two]
    rw [laxVkPoly_succ, Matrix.trace_add, Matrix.trace_smul, ih, smul_zero, zero_add,
      trace_map_eq_zero Polynomial.C hV]

/-- Every polynomial monodromy matrix `monodromyPoly` has zero trace. -/
theorem trace_monodromyPoly_eq_zero (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    Matrix.trace (monodromyPoly p q H G F n c t) = 0 := by
  have hJn : Matrix.trace (matrixJn n c) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_three, matrixJn_apply, fin3_cases_one, fin3_cases_two,
      fin2_cases_one]; ring
  rw [monodromyPoly_def, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    trace_laxVkPoly_eq_zero, Matrix.trace_sum, Matrix.trace_smul, trace_laxVkPoly_eq_zero,
    trace_map_eq_zero Polynomial.C hJn]
  simp [Matrix.trace_smul, trace_laxVkPoly_eq_zero]

/-- Every evaluated monodromy matrix `monodromyMatrix` has zero trace. -/
theorem trace_monodromyMatrix_eq_zero (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (lam : ℂ) (t : ℝ) :
    Matrix.trace (monodromyMatrix p q H G F n c lam t) = 0 := by
  rw [← monodromyPoly_map_eval]
  exact trace_map_eq_zero (Polynomial.evalRingHom lam) (trace_monodromyPoly_eq_zero p q H G F n c t)

/-! ### Trigonal spectral curve and leading coefficients -/

/-- Linear coefficient `\mathcal{A}` of the characteristic polynomial of a $3 \times 3$ matrix. -/
def spectralCurveA {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
    M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1

/-- Constant coefficient `\mathcal{B} = -\det(M)` of the characteristic polynomial of a
$3 \times 3$ matrix. -/
def spectralCurveB {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R := -M.det

theorem spectralCurveA_def {R : Type*} [CommRing R] :
    spectralCurveA (R := R) = fun M : Matrix (Fin 3) (Fin 3) R ↦
      M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
        M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1 := by rfl

@[simp, grind =]
theorem spectralCurveA_apply {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    spectralCurveA M = M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
      M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1 := by rfl

theorem spectralCurveB_def {R : Type*} [CommRing R] :
    spectralCurveB (R := R) = fun M : Matrix (Fin 3) (Fin 3) R ↦ -M.det := by rfl

@[simp, grind =]
theorem spectralCurveB_apply {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    spectralCurveB M = -M.det := by rfl

/-- Functoriality of `spectralCurveA` under ring homomorphisms. -/
theorem spectralCurveA_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 3) (Fin 3) R) : spectralCurveA (M.map φ) = φ (spectralCurveA M) := by
  simp [spectralCurveA_apply]

/-- Functoriality of `spectralCurveB` under ring homomorphisms. -/
theorem spectralCurveB_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 3) (Fin 3) R) : spectralCurveB (M.map φ) = φ (spectralCurveB M) := by
  simp [spectralCurveB_apply, Matrix.det_fin_three]

/-- Exact characteristic polynomial formula for any $3 \times 3$ matrix over a commutative ring. -/
theorem charpoly_fin_three {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (Matrix.trace M) * Polynomial.X ^ 2 +
        Polynomial.C (spectralCurveA M) * Polynomial.X + Polynomial.C (spectralCurveB M) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three, Fin.isValue, ite_true, Fin.reduceEq, ite_false, zero_sub,
    spectralCurveA_apply, spectralCurveB_apply, Matrix.det_fin_three, map_add, map_sub, map_mul,
    map_neg]
  ring

/-- Depressed cubic characteristic polynomial for any traceless $3 \times 3$ matrix. -/
theorem charpoly_eq_depressed_cubic_of_trace_zero {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} (hTr : Matrix.trace M = 0) :
    M.charpoly =
      Polynomial.X ^ 3 + Polynomial.C (spectralCurveA M) * Polynomial.X +
        Polynomial.C (spectralCurveB M) := by
  rw [charpoly_fin_three M, hTr]; simp

/-- Polynomial spectral-curve coefficient `\mathcal{A}(\lambda)` of `monodromyPoly`. -/
noncomputable def monodromyCurveA (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ[X] :=
  spectralCurveA (monodromyPoly p q H G F n c t)

/-- Polynomial spectral-curve coefficient `\mathcal{B}(\lambda)` of `monodromyPoly`. -/
noncomputable def monodromyCurveB (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ[X] :=
  spectralCurveB (monodromyPoly p q H G F n c t)

theorem monodromyCurveA_def (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) :
    monodromyCurveA p q H G F n c = fun t ↦ spectralCurveA (monodromyPoly p q H G F n c t) := by
  rfl

@[simp, grind =]
theorem monodromyCurveA_apply (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    monodromyCurveA p q H G F n c t = spectralCurveA (monodromyPoly p q H G F n c t) := by rfl

theorem monodromyCurveB_def (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) :
    monodromyCurveB p q H G F n c = fun t ↦ spectralCurveB (monodromyPoly p q H G F n c t) := by
  rfl

@[simp, grind =]
theorem monodromyCurveB_apply (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    monodromyCurveB p q H G F n c t = spectralCurveB (monodromyPoly p q H G F n c t) := by rfl

/-- Characteristic polynomial of `monodromyPoly` in depressed trigonal form. -/
theorem charpoly_monodromyPoly_eq (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (monodromyPoly p q H G F n c t).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (monodromyCurveA p q H G F n c t) * Polynomial.X +
        Polynomial.C (monodromyCurveB p q H G F n c t) := by
  rw [monodromyCurveA_apply, monodromyCurveB_apply]
  exact charpoly_eq_depressed_cubic_of_trace_zero (trace_monodromyPoly_eq_zero p q H G F n c t)

/-- Characteristic polynomial of `monodromyMatrix` evaluated at `\lambda`. -/
theorem charpoly_monodromyMatrix_eq (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (c : ℕ → ℂ) (lam : ℂ) (t : ℝ) :
    (monodromyMatrix p q H G F n c lam t).charpoly =
      Polynomial.X ^ 3 +
        Polynomial.C ((monodromyCurveA p q H G F n c t).eval lam) * Polynomial.X +
        Polynomial.C ((monodromyCurveB p q H G F n c t).eval lam) := by
  rw [← monodromyPoly_map_eval,
    charpoly_eq_depressed_cubic_of_trace_zero (by
      rw [monodromyPoly_map_eval]; exact trace_monodromyMatrix_eq_zero p q H G F n c lam t),
    spectralCurveA_map, spectralCurveB_map, Polynomial.coe_evalRingHom]
  rfl

private lemma laxVkPoly_entry_deg (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (t : ℝ) :
    (∀ i, (laxVkPoly p q H G F k t i i - Polynomial.C (-matrixJ i i) *
        Polynomial.X ^ (k + 1)).natDegree ≤ k - 1) ∧
      (∀ i j, i ≠ j → (laxVkPoly p q H G F k t i j).natDegree ≤ k) ∧
      (∀ i j, (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) →
        (laxVkPoly p q H G F k t i j).natDegree ≤ k - 1) := by
  have hQd : ∀ i : Fin 3, matrixQ (p t) (q t) i i = 0 := fun i ↦ by
    fin_cases i <;> simp [matrixQ_apply, fin3_cases_one, fin3_cases_two]
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hz : laxVkPoly p q H G F 0 t i i -
          Polynomial.C (-matrixJ i i) * Polynomial.X ^ 1 = 0 := by
        rw [laxVkPoly_zero]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hQd i,
          map_zero, add_zero, map_neg]
        ring
      rw [hz, Polynomial.natDegree_zero]
    · have hJ : matrixJ i j = 0 := by simp [matrixJ_apply, hij]
      rw [laxVkPoly_zero]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hJ,
        map_zero, mul_zero, zero_add]
      exact natDeg_C_le _
    · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [laxVkPoly_zero, matrixJ_apply, matrixQ_apply, fin3_cases_one, fin3_cases_two]
  | succ k ih =>
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · have heq : laxVkPoly p q H G F 1 t i i - Polynomial.C (-matrixJ i i) * Polynomial.X ^ 2 =
            Polynomial.C (blockV0 (Matrix.trace (F 1 t)) (H 1 t) (G 1 t) (F 1 t) i i) := by
          simp only [laxVkPoly_succ, laxVkPoly_zero, Matrix.add_apply, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul, hQd i, map_zero, add_zero, map_neg]
          ring
        rw [heq]; exact natDeg_C_le _
      · have hdec : laxVkPoly p q H G F (k + 1) t i i -
            Polynomial.C (-matrixJ i i) * Polynomial.X ^ (k + 2) =
            Polynomial.X * (laxVkPoly p q H G F k t i i -
              Polynomial.C (-matrixJ i i) * Polynomial.X ^ (k + 1)) +
              Polynomial.C (blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t)
                (F (k + 1) t) i i) := by
          simp only [laxVkPoly_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
            smul_eq_mul]; ring
        rw [hdec]
        exact natDeg_add ((natDeg_mul Polynomial.natDegree_X_le (ih.1 i)).trans (by omega))
          ((natDeg_C_le _).trans (Nat.zero_le _))
    · simp only [laxVkPoly_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact natDeg_add ((natDeg_mul Polynomial.natDegree_X_le (ih.2.1 i j hij)).trans (by omega))
        ((natDeg_C_le _).trans (Nat.zero_le _))
    · rcases eq_or_ne k 0 with rfl | hk
      · have h0 : laxVkPoly p q H G F 0 t i j = 0 := by
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [laxVkPoly_zero, matrixJ_apply, matrixQ_apply, fin3_cases_one, fin3_cases_two]
        rw [laxVkPoly_succ]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, h0,
          mul_zero, zero_add]
        exact (natDeg_C_le _).trans (Nat.zero_le _)
      · simp only [laxVkPoly_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul]
        exact natDeg_add
          ((natDeg_mul Polynomial.natDegree_X_le (ih.2.2 i j hij)).trans (by omega))
          ((natDeg_C_le _).trans (Nat.zero_le _))

private lemma monodromyPoly_entry_deg (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (t : ℝ) :
    let S : ℂ[X] := Polynomial.X ^ (n + 1) + Polynomial.C (c 1) * Polynomial.X ^ n
    (∀ i, (monodromyPoly p q H G F n c t i i - Polynomial.C (-matrixJ i i) * S).natDegree ≤
        n - 1) ∧
      (∀ i j, i ≠ j → (monodromyPoly p q H G F n c t i j).natDegree ≤ n) ∧
      (∀ i j, (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) →
        (monodromyPoly p q H G F n c t i j).natDegree ≤ n - 1) := by
  intro S
  have hsplit : monodromyPoly p q H G F n c t =
      laxVkPoly p q H G F n t + Polynomial.C (c 1) • laxVkPoly p q H G F (n - 1) t +
        (∑ k ∈ Finset.Icc 2 n, Polynomial.C (c k) • laxVkPoly p q H G F (n - k) t) +
        (matrixJn n c).map Polynomial.C := by
    rw [monodromyPoly_def]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have h1 : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp; omega), Nat.sub_self]
      abel
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [hsplit]
    have hrew : (laxVkPoly p q H G F n t + Polynomial.C (c 1) • laxVkPoly p q H G F (n - 1) t +
          (∑ k ∈ Finset.Icc 2 n, Polynomial.C (c k) • laxVkPoly p q H G F (n - k) t) +
          (matrixJn n c).map Polynomial.C) i i - Polynomial.C (-matrixJ i i) * S =
        (laxVkPoly p q H G F n t i i - Polynomial.C (-matrixJ i i) * Polynomial.X ^ (n + 1)) +
          Polynomial.C (c 1) * (laxVkPoly p q H G F (n - 1) t i i -
            Polynomial.C (-matrixJ i i) * Polynomial.X ^ (n - 1 + 1)) +
          (∑ k ∈ Finset.Icc 2 n, Polynomial.C (c k) * laxVkPoly p q H G F (n - k) t i i) +
          Polynomial.C (matrixJn n c i i) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
        smul_eq_mul, S, show n - 1 + 1 = n by omega]; ring
    rw [hrew]
    refine natDeg_add (natDeg_add (natDeg_add ((laxVkPoly_entry_deg p q H G F n t).1 i)
      (natDeg_C_mul_le _ (((laxVkPoly_entry_deg p q H G F (n - 1) t).1 i).trans (by omega))))
      (natDeg_sum _ _ (n - 1) fun k hk ↦ ?_)) ((natDeg_C_le _).trans (Nat.zero_le _))
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
    refine natDeg_C_mul_le _ ?_
    rw [← sub_add_cancel (laxVkPoly p q H G F (n - k) t i i)
      (Polynomial.C (-matrixJ i i) * Polynomial.X ^ (n - k + 1))]
    exact natDeg_add (((laxVkPoly_entry_deg p q H G F (n - k) t).1 i).trans (by omega))
      ((natDeg_C_X_pow_le _ _).trans (by omega))
  · rw [hsplit]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.map_apply, smul_eq_mul]
    exact natDeg_add (natDeg_add (natDeg_add ((laxVkPoly_entry_deg p q H G F n t).2.1 i j hij)
      (natDeg_C_mul_le _
        (((laxVkPoly_entry_deg p q H G F (n - 1) t).2.1 i j hij).trans (by omega))))
      (natDeg_sum _ _ n fun k _ ↦ natDeg_C_mul_le _
        (((laxVkPoly_entry_deg p q H G F (n - k) t).2.1 i j hij).trans (by omega))))
      ((natDeg_C_le _).trans (Nat.zero_le _))
  · rw [hsplit]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.map_apply, smul_eq_mul]
    exact natDeg_add (natDeg_add (natDeg_add ((laxVkPoly_entry_deg p q H G F n t).2.2 i j hij)
      (natDeg_C_mul_le _
        (((laxVkPoly_entry_deg p q H G F (n - 1) t).2.2 i j hij).trans (by omega))))
      (natDeg_sum _ _ (n - 1) fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        exact natDeg_C_mul_le _
          (((laxVkPoly_entry_deg p q H G F (n - k) t).2.2 i j hij).trans (by omega))))
      ((natDeg_C_le _).trans (Nat.zero_le _))

/-- Exact degrees and top two leading coefficients of `\mathcal{A}(\lambda)` and
`\mathcal{B}(\lambda)` in the trigonal spectral curve for all `n \ge 1`. -/
theorem monodromyCurveAB_leading (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (t : ℝ) :
    (monodromyCurveA p q H G F n c t).natDegree = 2 * n + 2 ∧
      (monodromyCurveA p q H G F n c t).coeff (2 * n + 2) = -1 / 3 ∧
      (monodromyCurveA p q H G F n c t).coeff (2 * n + 1) = -2 * c 1 / 3 ∧
      (monodromyCurveB p q H G F n c t).natDegree = 3 * n + 3 ∧
      (monodromyCurveB p q H G F n c t).coeff (3 * n + 3) = 2 / 27 ∧
      (monodromyCurveB p q H G F n c t).coeff (3 * n + 2) = 2 * c 1 / 9 := by
  let M := monodromyPoly p q H G F n c t
  let c13 : ℂ[X] := Polynomial.C (1 / 3 : ℂ)
  let S : ℂ[X] := Polynomial.X ^ (n + 1) + Polynomial.C (c 1) * Polynomial.X ^ n
  have hS : S.natDegree ≤ n + 1 := natDeg_add (Polynomial.natDegree_X_pow_le (n + 1))
    ((natDeg_C_X_pow_le _ _).trans (by omega))
  have hentry := monodromyPoly_entry_deg p q H G F hn c t
  have hJ0 : Polynomial.C (-matrixJ 0 0) = -2 * c13 := by
    rw [matrixJ_apply]; simp only [ite_true, c13, ← Polynomial.C_ofNat, ← map_neg, ← map_mul]
    congr 1; norm_num
  have hJ1 : Polynomial.C (-matrixJ 1 1) = c13 := by
    rw [matrixJ_apply]; simp only [ite_true, Fin.reduceEq, ite_false, c13]; congr 1; norm_num
  have hJ2 : Polynomial.C (-matrixJ 2 2) = c13 := by
    rw [matrixJ_apply]; simp only [ite_true, Fin.reduceEq, ite_false, c13]; congr 1; norm_num
  let r0 := M 0 0 - (-2 * c13) * S
  let r1 := M 1 1 - c13 * S
  let r2 := M 2 2 - c13 * S
  have h00_sub : r0.natDegree ≤ n - 1 := by dsimp only [r0, M]; rw [← hJ0]; exact hentry.1 0
  have h11_sub : r1.natDegree ≤ n - 1 := by dsimp only [r1, M]; rw [← hJ1]; exact hentry.1 1
  have h22_sub : r2.natDegree ≤ n - 1 := by dsimp only [r2, M]; rw [← hJ2]; exact hentry.1 2
  have hm00 : M 0 0 = -2 * c13 * S + r0 := by simp [r0]
  have hm11 : M 1 1 = c13 * S + r1 := by simp [r1]
  have hm22 : M 2 2 = c13 * S + r2 := by simp [r2]
  have hc13 : c13.natDegree ≤ 0 := natDeg_C_le _
  have hneg2 : (-2 : ℂ[X]).natDegree ≤ 0 := by
    rw [Polynomial.natDegree_neg]; exact (Polynomial.natDegree_ofNat 2).le
  have hdeg00 : (M 0 0).natDegree ≤ n + 1 := by
    rw [hm00]
    exact natDeg_add ((natDeg_mul (natDeg_mul hneg2 hc13) hS).trans (by omega))
      (h00_sub.trans (by omega))
  have hdeg11 : (M 1 1).natDegree ≤ n + 1 := by
    rw [hm11]; exact natDeg_add ((natDeg_mul hc13 hS).trans (by omega)) (h11_sub.trans (by omega))
  have hdeg22 : (M 2 2).natDegree ≤ n + 1 := by
    rw [hm22]; exact natDeg_add ((natDeg_mul hc13 hS).trans (by omega)) (h22_sub.trans (by omega))
  have h01 := hentry.2.1 0 1 (by decide); have h10 := hentry.2.1 1 0 (by decide)
  have h02 := hentry.2.1 0 2 (by decide); have h20 := hentry.2.1 2 0 (by decide)
  have h12 := hentry.2.2 1 2 (Or.inl ⟨rfl, rfl⟩); have h21 := hentry.2.2 2 1 (Or.inr ⟨rfl, rfl⟩)
  have hdegS_r : ∀ r : ℂ[X], r.natDegree ≤ n - 1 → (c13 * S * r).natDegree ≤ 2 * n := fun r hr ↦
    (natDeg_mul3 hc13 hS hr).trans (by omega)
  have hA_S : (monodromyCurveA p q H G F n c t - (-3 * c13 ^ 2) * S ^ 2).natDegree ≤ 2 * n := by
    have hrew : monodromyCurveA p q H G F n c t - (-3 * c13 ^ 2) * S ^ 2 =
        2 * (c13 * S * r0) - c13 * S * r1 - c13 * S * r2 + r0 * r1 + r0 * r2 + r1 * r2 -
          (M 0 1 * M 1 0 + M 0 2 * M 2 0 + M 1 2 * M 2 1) := by
      rw [monodromyCurveA_apply, spectralCurveA_apply]; change M 0 0 * M 1 1 + M 0 0 * M 2 2 +
        M 1 1 * M 2 2 - M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1 - (-3 * c13 ^ 2) * S ^ 2 = _
      rw [hm00, hm11, hm22]; ring
    rw [hrew]
    refine natDeg_sub (natDeg_add (natDeg_add (natDeg_add (natDeg_sub (natDeg_sub
      (natDeg_ofNat_mul 2 (hdegS_r r0 h00_sub)) (hdegS_r r1 h11_sub)) (hdegS_r r2 h22_sub))
      ((natDeg_mul h00_sub h11_sub).trans (by omega)))
      ((natDeg_mul h00_sub h22_sub).trans (by omega)))
      ((natDeg_mul h11_sub h22_sub).trans (by omega)))
      (natDeg_add (natDeg_add ((natDeg_mul h01 h10).trans (by omega))
        ((natDeg_mul h02 h20).trans (by omega)))
        ((natDeg_mul h12 h21).trans (by omega)))
  have hA_c1 : Polynomial.C (-1 / 3 : ℂ) = -3 * c13 ^ 2 := by
    simp only [c13, ← Polynomial.C_ofNat, ← map_pow, ← map_neg, ← map_mul]; congr 1; norm_num
  have hA_c2 : Polynomial.C (-2 * c 1 / 3 : ℂ) = -6 * c13 ^ 2 * Polynomial.C (c 1) := by
    simp only [c13, ← Polynomial.C_ofNat, ← map_pow, ← map_neg, ← map_mul]; congr 1; ring
  have hS2 : S ^ 2 = Polynomial.X ^ (2 * n + 2) +
      2 * Polynomial.C (c 1) * Polynomial.X ^ (2 * n + 1) +
      Polynomial.C (c 1 ^ 2) * Polynomial.X ^ (2 * n) := by
    have h1 : (Polynomial.X : ℂ[X]) ^ (n + 1) * Polynomial.X ^ (n + 1) =
        Polynomial.X ^ (2 * n + 2) := by
      rw [← pow_add]; congr 1; omega
    have h2 : (Polynomial.X : ℂ[X]) ^ (n + 1) * Polynomial.X ^ n =
        Polynomial.X ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (Polynomial.X : ℂ[X]) ^ n * Polynomial.X ^ n = Polynomial.X ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [S]
    calc (Polynomial.X ^ (n + 1) + Polynomial.C (c 1) * Polynomial.X ^ n) ^ 2
        = Polynomial.X ^ (n + 1) * Polynomial.X ^ (n + 1) +
            2 * Polynomial.C (c 1) * (Polynomial.X ^ (n + 1) * Polynomial.X ^ n) +
            Polynomial.C (c 1) ^ 2 * (Polynomial.X ^ n * Polynomial.X ^ n) := by ring
      _ = _ := by rw [h1, h2, h3, map_pow]
  have hA_lead : (monodromyCurveA p q H G F n c t -
      (Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ (2 * n + 2) +
        Polynomial.C (-2 * c 1 / 3 : ℂ) * Polynomial.X ^ (2 * n + 1))).natDegree ≤ 2 * n := by
    rw [show monodromyCurveA p q H G F n c t -
        (Polynomial.C (-1 / 3 : ℂ) * Polynomial.X ^ (2 * n + 2) +
          Polynomial.C (-2 * c 1 / 3 : ℂ) * Polynomial.X ^ (2 * n + 1)) =
        (monodromyCurveA p q H G F n c t - (-3 * c13 ^ 2) * S ^ 2) +
          (-3 : ℂ[X]) * (c13 ^ 2 * (Polynomial.C (c 1 ^ 2) * Polynomial.X ^ (2 * n))) by
      rw [hA_c1, hA_c2, hS2]; ring]
    have hneg3 : (-3 : ℂ[X]).natDegree ≤ 0 := by
      rw [Polynomial.natDegree_neg]; exact (Polynomial.natDegree_ofNat 3).le
    have hrem : ((-3 : ℂ[X]) * (c13 ^ 2 * (Polynomial.C (c 1 ^ 2) *
        Polynomial.X ^ (2 * n)))).natDegree ≤ 2 * n := by
      rw [sq]
      exact (natDeg_mul hneg3 (natDeg_mul (natDeg_mul hc13 hc13)
        (natDeg_C_X_pow_le _ _))).trans (by omega)
    exact natDeg_add hA_S hrem
  obtain ⟨hAd, hAc1, hAc2⟩ := leading_two_of_sub_natDeg (d := 2 * n + 2) (by omega)
    (-1 / 3) (-2 * c 1 / 3) (by norm_num)
    (by rwa [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * n + 2 - 2 = 2 * n by omega])
  have hB_S : (monodromyCurveB p q H G F n c t - (2 * c13 ^ 3) * S ^ 3).natDegree ≤ 3 * n + 1 := by
    have hrew : monodromyCurveB p q H G F n c t - (2 * c13 ^ 3) * S ^ 3 =
        (2 * (c13 ^ 2 * S ^ 2 * r2) + 2 * (c13 ^ 2 * S ^ 2 * r1) - c13 ^ 2 * S ^ 2 * r0 +
          2 * (c13 * S * r1 * r2) - c13 * S * r0 * r2 - c13 * S * r0 * r1 - r0 * r1 * r2) +
        (M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 - M 0 1 * M 1 2 * M 2 0 -
          M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0) := by
      rw [monodromyCurveB_apply, spectralCurveB_apply]
      change -M.det - (2 * c13 ^ 3) * S ^ 3 = _
      rw [Matrix.det_fin_three, hm00, hm11, hm22]; ring
    have hc2S2 : (c13 ^ 2 * S ^ 2).natDegree ≤ 2 * n + 2 := by
      rw [sq c13, sq S]
      exact (natDeg_mul (natDeg_mul hc13 hc13) (natDeg_mul hS hS)).trans (by omega)
    have hcS : (c13 * S).natDegree ≤ n + 1 := (natDeg_mul hc13 hS).trans (by omega)
    have hb1 : (2 * (c13 ^ 2 * S ^ 2 * r2)).natDegree ≤ 3 * n + 1 :=
      natDeg_ofNat_mul 2 ((natDeg_mul hc2S2 h22_sub).trans (by omega))
    have hb2 : (2 * (c13 ^ 2 * S ^ 2 * r1)).natDegree ≤ 3 * n + 1 :=
      natDeg_ofNat_mul 2 ((natDeg_mul hc2S2 h11_sub).trans (by omega))
    have hb3 : (c13 ^ 2 * S ^ 2 * r0).natDegree ≤ 3 * n + 1 :=
      (natDeg_mul hc2S2 h00_sub).trans (by omega)
    have hb4 : (2 * (c13 * S * r1 * r2)).natDegree ≤ 3 * n + 1 :=
      natDeg_ofNat_mul 2 ((natDeg_mul3 hcS h11_sub h22_sub).trans (by omega))
    have hb5 : (c13 * S * r0 * r2).natDegree ≤ 3 * n + 1 :=
      (natDeg_mul3 hcS h00_sub h22_sub).trans (by omega)
    have hb6 : (c13 * S * r0 * r1).natDegree ≤ 3 * n + 1 :=
      (natDeg_mul3 hcS h00_sub h11_sub).trans (by omega)
    have hb7 : (r0 * r1 * r2).natDegree ≤ 3 * n + 1 :=
      (natDeg_mul3 h00_sub h11_sub h22_sub).trans (by omega)
    have hb_diag : (2 * (c13 ^ 2 * S ^ 2 * r2) + 2 * (c13 ^ 2 * S ^ 2 * r1) -
        c13 ^ 2 * S ^ 2 * r0 + 2 * (c13 * S * r1 * r2) - c13 * S * r0 * r2 -
        c13 * S * r0 * r1 - r0 * r1 * r2).natDegree ≤ 3 * n + 1 :=
      natDeg_sub (natDeg_sub (natDeg_sub (natDeg_add (natDeg_sub (natDeg_add hb1 hb2) hb3)
        hb4) hb5) hb6) hb7
    have hb_off : (M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 - M 0 1 * M 1 2 * M 2 0 -
        M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0).natDegree ≤ 3 * n + 1 :=
      natDeg_add (natDeg_sub (natDeg_sub (natDeg_add
        ((natDeg_mul3 hdeg00 h12 h21).trans (by omega))
        ((natDeg_mul3 h01 h10 hdeg22).trans (by omega)))
        ((natDeg_mul3 h01 h12 h20).trans (by omega)))
        ((natDeg_mul3 h02 h10 h21).trans (by omega)))
        ((natDeg_mul3 h02 hdeg11 h20).trans (by omega))
    rw [hrew]; exact natDeg_add hb_diag hb_off
  have hB_c1 : Polynomial.C (2 / 27 : ℂ) = 2 * c13 ^ 3 := by
    simp only [c13, ← Polynomial.C_ofNat, ← map_pow, ← map_mul]; congr 1; norm_num
  have hB_c2 : Polynomial.C (2 * c 1 / 9 : ℂ) = 6 * c13 ^ 3 * Polynomial.C (c 1) := by
    simp only [c13, ← Polynomial.C_ofNat, ← map_pow, ← map_mul]; congr 1; ring
  have hS3 : S ^ 3 = Polynomial.X ^ (3 * n + 3) +
      3 * Polynomial.C (c 1) * Polynomial.X ^ (3 * n + 2) +
      3 * Polynomial.C (c 1 ^ 2) * Polynomial.X ^ (3 * n + 1) +
      Polynomial.C (c 1 ^ 3) * Polynomial.X ^ (3 * n) := by
    have h3 : ((Polynomial.X : ℂ[X]) ^ (n + 1)) ^ 3 = Polynomial.X ^ (3 * n + 3) := by
      rw [← pow_mul]; congr 1; omega
    have h2 : ((Polynomial.X : ℂ[X]) ^ (n + 1)) ^ 2 * Polynomial.X ^ n =
        Polynomial.X ^ (3 * n + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h1 : (Polynomial.X : ℂ[X]) ^ (n + 1) * (Polynomial.X ^ n) ^ 2 =
        Polynomial.X ^ (3 * n + 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have h0 : ((Polynomial.X : ℂ[X]) ^ n) ^ 3 = Polynomial.X ^ (3 * n) := by
      rw [← pow_mul]; congr 1; omega
    dsimp only [S]
    calc (Polynomial.X ^ (n + 1) + Polynomial.C (c 1) * Polynomial.X ^ n) ^ 3
        = (Polynomial.X ^ (n + 1)) ^ 3 +
            3 * Polynomial.C (c 1) * ((Polynomial.X ^ (n + 1)) ^ 2 * Polynomial.X ^ n) +
            3 * Polynomial.C (c 1) ^ 2 * (Polynomial.X ^ (n + 1) * (Polynomial.X ^ n) ^ 2) +
            Polynomial.C (c 1) ^ 3 * (Polynomial.X ^ n) ^ 3 := by ring
      _ = _ := by rw [h3, h2, h1, h0, map_pow, map_pow]
  have hB_lead : (monodromyCurveB p q H G F n c t -
      (Polynomial.C (2 / 27 : ℂ) * Polynomial.X ^ (3 * n + 3) +
        Polynomial.C (2 * c 1 / 9 : ℂ) * Polynomial.X ^ (3 * n + 2))).natDegree ≤ 3 * n + 1 := by
    rw [show monodromyCurveB p q H G F n c t -
        (Polynomial.C (2 / 27 : ℂ) * Polynomial.X ^ (3 * n + 3) +
          Polynomial.C (2 * c 1 / 9 : ℂ) * Polynomial.X ^ (3 * n + 2)) =
        (monodromyCurveB p q H G F n c t - (2 * c13 ^ 3) * S ^ 3) +
          (6 * (c13 ^ 3 * (Polynomial.C (c 1 ^ 2) * Polynomial.X ^ (3 * n + 1))) +
            2 * (c13 ^ 3 * (Polynomial.C (c 1 ^ 3) * Polynomial.X ^ (3 * n)))) by
      rw [hB_c1, hB_c2, hS3]; ring]
    have hc13_3 : (c13 ^ 3).natDegree ≤ 0 := by
      rw [pow_succ, sq]; exact (natDeg_mul3 hc13 hc13 hc13).trans (by omega)
    exact natDeg_add hB_S (natDeg_add
      (natDeg_ofNat_mul 6 ((natDeg_mul hc13_3 (natDeg_C_X_pow_le _ _)).trans (by omega)))
      (natDeg_ofNat_mul 2 ((natDeg_mul hc13_3 (natDeg_C_X_pow_le _ _)).trans (by omega))))
  obtain ⟨hBd, hBc1, hBc2⟩ := leading_two_of_sub_natDeg (d := 3 * n + 3) (by omega)
    (2 / 27) (2 * c 1 / 9) (by norm_num)
    (by rwa [show 3 * n + 3 - 1 = 3 * n + 2 by omega, show 3 * n + 3 - 2 = 3 * n + 1 by omega])
  exact ⟨hAd, hAc1, hAc2, hBd, hBc1, hBc2⟩

end Papers.arxiv_2211_12895
