module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring

/-!
# Polynomial Recurrences and Eisenstein Irreducibility for Algebraic Degrees

This module formalizes the polynomial recurrence and Eisenstein irreducibility machinery from
Section 5.3 of Mani and Yu, *Turán Problems for Mixed Graphs* (`arXiv:2210.12888`), under
standard Lean axioms:

1. **Unified polynomial recurrence (`polyRecPair`)**:
   iterates $(P, Q) \mapsto (X^2(2Q - P), (4X - 1)Q - 2XP)$ over $\mathbb{Z}[X]$ from an
   arbitrary initial pair $(P_0, Q_0)$.
2. **Even-degree family (`evenPolyP`, `evenPolyQ`, `evenPolyDiff`)**:
   starts from $(0, 1)$. For every $k \ge 1$, `evenPolyDiff k = evenPolyP k - evenPolyQ k` has
   degree $2k$, leading coefficient $(-1)^{k+1} \cdot 2$, constant term $(-1)^{k+1}$, and all
   positive-degree coefficients even. Its reciprocal polynomial is Eisenstein at $2$ and
   primitive, hence `evenPolyDiff k` is irreducible over $\mathbb{Z}$ and over $\mathbb{Q}$, so
   every real root has algebraic degree $2k$ over $\mathbb{Q}$.
3. **Odd-degree family (`oddPolyP`, `oddPolyQ`, `oddPolyDiff`)**:
   starts from $(X, 2)$. For every $k \ge 0$, `oddPolyDiff k = oddPolyP k - oddPolyQ k` has
   degree $2k + 1$, leading coefficient $(-1)^k$, constant term $(-1)^{k+1} \cdot 2$, and all
   lower-degree coefficients even. It is directly Eisenstein at $2$ and primitive, hence
   irreducible over $\mathbb{Z}$ and over $\mathbb{Q}$, so every real root has algebraic degree
   $2k + 1$ over $\mathbb{Q}$.

## Main declarations

- `Papers.arxiv_2210_12888.polyRecPair`
- `Papers.arxiv_2210_12888.evenPolyP`, `Papers.arxiv_2210_12888.evenPolyQ`,
  `Papers.arxiv_2210_12888.evenPolyDiff`
- `Papers.arxiv_2210_12888.irreducible_evenPolyDiff_int`,
  `Papers.arxiv_2210_12888.irreducible_evenPolyDiff_rat`,
  `Papers.arxiv_2210_12888.isAlgebraic_of_aeval_evenPolyDiff_eq_zero`,
  `Papers.arxiv_2210_12888.natDegree_minpoly_of_aeval_evenPolyDiff_eq_zero`
- `Papers.arxiv_2210_12888.oddPolyP`, `Papers.arxiv_2210_12888.oddPolyQ`,
  `Papers.arxiv_2210_12888.oddPolyDiff`
- `Papers.arxiv_2210_12888.irreducible_oddPolyDiff_int`,
  `Papers.arxiv_2210_12888.irreducible_oddPolyDiff_rat`,
  `Papers.arxiv_2210_12888.isAlgebraic_of_aeval_oddPolyDiff_eq_zero`,
  `Papers.arxiv_2210_12888.natDegree_minpoly_of_aeval_oddPolyDiff_eq_zero`

## Source correspondence

- `arxiv_submission.tex`:
  - Section 5.3, proof of `\label{thm.alg-degree}`:
    `polyRecPair`, `evenPolyP`, `evenPolyQ`, `evenPolyDiff`, `irreducible_evenPolyDiff_int`,
    `irreducible_evenPolyDiff_rat`, `natDegree_minpoly_of_aeval_evenPolyDiff_eq_zero`, and the
    odd-degree family `oddPolyP`, `oddPolyQ`, `oddPolyDiff`, `irreducible_oddPolyDiff_int`,
    `irreducible_oddPolyDiff_rat`, `natDegree_minpoly_of_aeval_oddPolyDiff_eq_zero`.

## Formalization Notes

In the proof of `\label{thm.alg-degree}` (line 1052 of `arxiv_submission.tex`), the odd-degree
construction states that $B_k'$ is obtained by deleting the *first* row and column of $B_k$;
that deletion actually removes the directed apex vertex, leaving $D = 0$ for $k = 1$ and failing
to raise the algebraic degree to $2k - 1$. Deleting the *last* row and column of $B_k$ instead
yields the base matrix of size $2$ with density $\rho / 2$ (initial polynomials $P'_0 = X$,
$Q'_0 = 2$) followed by the exact same recurrence step, producing `oddPolyDiff k` of every odd
algebraic degree $2k + 1$ ($k \ge 0$). The geometric counterexample and matrix construction live
in `AlgebraicDegree.lean` and are recorded in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Polynomial

section AlgebraicHelpers

private lemma ideal_span_two_isPrime : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two

private lemma isPrimitive_of_isUnit_coeff {f : Polynomial ℤ} {i : ℕ}
    (hi : IsUnit (f.coeff i)) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨q, rfl⟩
  exact isUnit_of_dvd_unit (by rw [Polynomial.coeff_C_mul]; exact dvd_mul_right r _) hi

private lemma natDegree_eq_zero_and_isUnit_leadingCoeff_of_isUnit {f : Polynomial ℤ}
    (hf : IsUnit f) : f.natDegree = 0 ∧ IsUnit f.leadingCoeff := by
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  have hf0 : f ≠ 0 := hf.ne_zero
  have hg0 : g ≠ 0 := by
    intro hg
    rw [hg, mul_zero] at hfg
    exact zero_ne_one hfg
  have hdeg : f.natDegree + g.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, hfg, Polynomial.natDegree_one]
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, hfg, Polynomial.leadingCoeff_one]
  exact ⟨by omega, isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, hlc⟩⟩

private lemma isUnit_of_isUnit_reverse {f : Polynomial ℤ} (hf0 : f.coeff 0 ≠ 0)
    (hrev : IsUnit f.reverse) : IsUnit f := by
  obtain ⟨hdeg_rev, hlc_rev⟩ := natDegree_eq_zero_and_isUnit_leadingCoeff_of_isUnit hrev
  have htrail : f.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hf0)
  have hdeg : f.natDegree = 0 := by
    rw [f.natDegree_eq_reverse_natDegree_add_natTrailingDegree, hdeg_rev, htrail]
  have hcoeff0 : IsUnit (f.coeff 0) := by
    have heq : f.coeff 0 = f.reverse.leadingCoeff := by
      rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htrail]
    rwa [heq]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  exact hcoeff0.map Polynomial.C

private lemma irreducible_of_reverse_irreducible {f : Polynomial ℤ} (hf0 : f.coeff 0 ≠ 0)
    (hirr : Irreducible f.reverse) : Irreducible f := by
  refine ⟨?_, ?_⟩
  · intro hunit
    obtain ⟨g, hfg⟩ := hunit.exists_right_inv
    have hrev_mul : f.reverse * g.reverse = 1 := by
      rw [← Polynomial.reverse_mul_of_domain, hfg, ← Polynomial.C_1, Polynomial.reverse_C,
        Polynomial.C_1]
    exact hirr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨g.reverse, hrev_mul⟩)
  · intro a b hab
    have hmul0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
      simpa [hab, Polynomial.mul_coeff_zero] using hf0
    have ha0 : a.coeff 0 ≠ 0 := left_ne_zero_of_mul hmul0
    have hb0 : b.coeff 0 ≠ 0 := right_ne_zero_of_mul hmul0
    have hrev : f.reverse = a.reverse * b.reverse := by
      rw [hab, Polynomial.reverse_mul_of_domain]
    rcases hirr.isUnit_or_isUnit hrev with ha | hb
    · exact Or.inl (isUnit_of_isUnit_reverse ha0 ha)
    · exact Or.inr (isUnit_of_isUnit_reverse hb0 hb)

private lemma aeval_map_intCast_rat (p : Polynomial ℤ) (ρ : ℝ) :
    Polynomial.aeval ρ (p.map (Int.castRingHom ℚ)) = Polynomial.aeval ρ p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℝ :=
    Subsingleton.elim _ _
  rw [hcomp]

private lemma isAlgebraic_of_aeval_int_irreducible {p : Polynomial ℤ}
    (hirr : Irreducible (p.map (Int.castRingHom ℚ))) {ρ : ℝ}
    (hρ : Polynomial.aeval ρ p = 0) : IsAlgebraic ℚ ρ :=
  ⟨p.map (Int.castRingHom ℚ), hirr.ne_zero, by rw [aeval_map_intCast_rat, hρ]⟩

private lemma natDegree_minpoly_of_aeval_int_irreducible {p : Polynomial ℤ}
    (hirr : Irreducible (p.map (Int.castRingHom ℚ))) {ρ : ℝ}
    (hρ : Polynomial.aeval ρ p = 0) : (minpoly ℚ ρ).natDegree = p.natDegree := by
  set q : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  have hq : Polynomial.aeval ρ q = 0 := by
    rw [aeval_map_intCast_rat, hρ]
  have hmin : q * Polynomial.C q.leadingCoeff⁻¹ = minpoly ℚ ρ :=
    minpoly.eq_of_irreducible hirr hq
  have hlc : q.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero)
  rw [← hmin, Polynomial.natDegree_mul_C hlc]
  exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective p

private lemma neg_one_pow_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ m ih => rcases ih with h | h <;> simp [pow_succ, h]

private lemma neg_one_pow_not_dvd_two_mul {n : ℕ} : ¬ ((4 : ℤ) ∣ (-1 : ℤ) ^ n * 2) := by
  intro h
  rcases neg_one_pow_eq_one_or_neg_one n with hn | hn <;> rw [hn] at h <;> omega

private lemma two_not_dvd_neg_one_pow {n : ℕ} : ¬ ((2 : ℤ) ∣ (-1 : ℤ) ^ n) := by
  intro h
  rcases neg_one_pow_eq_one_or_neg_one n with hn | hn <;> rw [hn] at h <;> omega

private lemma isUnit_neg_one_pow (n : ℕ) : IsUnit ((-1 : ℤ) ^ n) :=
  isUnit_neg_one.pow n

private lemma coeff_two_mul (f : Polynomial ℤ) (i : ℕ) :
    (2 * f).coeff i = 2 * f.coeff i := by
  have h : (2 : Polynomial ℤ) * f = Polynomial.C 2 * f := by simp
  rw [h, Polynomial.coeff_C_mul]

private lemma coeff_two_mul_X_mul (f : Polynomial ℤ) (i : ℕ) :
    2 ∣ (2 * Polynomial.X * f).coeff i := by
  rw [mul_assoc, coeff_two_mul]
  exact dvd_mul_right 2 _

private lemma polyRec_step_natDegree_and_lc {P Q : Polynomial ℤ} {d : ℕ} {c : ℤ}
    (hPdeg : P.natDegree = d) (hPlc : P.leadingCoeff = c) (hc : c ≠ 0)
    (hQdeg : Q.natDegree < d) :
    (Polynomial.X ^ 2 * (2 * Q - P)).natDegree = d + 2 ∧
    (Polynomial.X ^ 2 * (2 * Q - P)).leadingCoeff = -c ∧
    ((4 * Polynomial.X - 1) * Q - 2 * Polynomial.X * P).natDegree = d + 1 ∧
    ((4 * Polynomial.X - 1) * Q - 2 * Polynomial.X * P).leadingCoeff = -2 * c := by
  have h2Q_lt : (2 * Q).natDegree < P.natDegree := by
    have hle : (2 * Q).natDegree ≤ Q.natDegree := by
      simpa using Polynomial.natDegree_C_mul_le (2 : ℤ) Q
    omega
  set R : Polynomial ℤ := 2 * Q - P
  have hRdeg : R.natDegree = d := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt h2Q_lt, hPdeg]
  have hRlc : R.leadingCoeff = -c := by
    rw [Polynomial.leadingCoeff, hRdeg, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (2 * Q).natDegree < d),
      zero_sub, ← hPdeg, ← Polynomial.leadingCoeff, hPlc]
  have hR0 : R ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hRlc
    exact hc (neg_eq_zero.mp hRlc.symm)
  have hX2_ne : (Polynomial.X ^ 2 : Polynomial ℤ) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hPnext_deg : (Polynomial.X ^ 2 * R).natDegree = d + 2 := by
    rw [Polynomial.natDegree_mul hX2_ne hR0, Polynomial.natDegree_X_pow, hRdeg]
    omega
  have hPnext_lc : (Polynomial.X ^ 2 * R).leadingCoeff = -c := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, one_mul, hRlc]
  have hQeq : (4 * Polynomial.X - 1) * Q - 2 * Polynomial.X * P = 2 * Polynomial.X * R - Q := by
    dsimp only [R]
    ring
  have h2XR_eq : 2 * Polynomial.X * R = Polynomial.C 2 * (Polynomial.X * R) := by
    simp [mul_assoc]
  have h2XR_deg : (2 * Polynomial.X * R).natDegree = d + 1 := by
    rw [h2XR_eq, Polynomial.natDegree_C_mul (by norm_num : (2 : ℤ) ≠ 0),
      Polynomial.natDegree_mul Polynomial.X_ne_zero hR0, Polynomial.natDegree_X, hRdeg]
    omega
  have h2XR_lc : (2 * Polynomial.X * R).leadingCoeff = -2 * c := by
    rw [h2XR_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hRlc]
    ring
  have hQ_lt : Q.natDegree < (2 * Polynomial.X * R).natDegree := by omega
  have hQnext_deg : (2 * Polynomial.X * R - Q).natDegree = d + 1 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hQ_lt, h2XR_deg]
  have hQnext_lc : (2 * Polynomial.X * R - Q).leadingCoeff = -2 * c := by
    have hQd : Q.coeff (d + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.leadingCoeff, hQnext_deg, Polynomial.coeff_sub, hQd,
      sub_zero, ← h2XR_deg, ← Polynomial.leadingCoeff, h2XR_lc]
  rw [hQeq]
  exact ⟨hPnext_deg, hPnext_lc, hQnext_deg, hQnext_lc⟩

end AlgebraicHelpers

/-! ## Unified Polynomial Recurrence -/

section PolynomialRecurrence

/-- Iterated polynomial pair `(P_k, Q_k)` over `ℤ[X]` starting from `(P₀, Q₀)` under the
recurrence `P_{k+1} = X ^ 2 * (2 * Q_k - P_k)` and
`Q_{k+1} = (4 * X - 1) * Q_k - 2 * X * P_k`. -/
noncomputable def polyRecPair (P₀ Q₀ : Polynomial ℤ) : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (P₀, Q₀)
  | k + 1 =>
    let pq := polyRecPair P₀ Q₀ k
    (Polynomial.X ^ 2 * (2 * pq.2 - pq.1),
      (4 * Polynomial.X - 1) * pq.2 - 2 * Polynomial.X * pq.1)

lemma polyRecPair_zero (P₀ Q₀ : Polynomial ℤ) : polyRecPair P₀ Q₀ 0 = (P₀, Q₀) := rfl

lemma polyRecPair_succ (P₀ Q₀ : Polynomial ℤ) (k : ℕ) :
    polyRecPair P₀ Q₀ (k + 1) =
      (Polynomial.X ^ 2 * (2 * (polyRecPair P₀ Q₀ k).2 - (polyRecPair P₀ Q₀ k).1),
        (4 * Polynomial.X - 1) * (polyRecPair P₀ Q₀ k).2 -
          2 * Polynomial.X * (polyRecPair P₀ Q₀ k).1) := rfl

@[simp]
lemma polyRecPair_zero_fst (P₀ Q₀ : Polynomial ℤ) : (polyRecPair P₀ Q₀ 0).1 = P₀ := rfl

@[simp]
lemma polyRecPair_zero_snd (P₀ Q₀ : Polynomial ℤ) : (polyRecPair P₀ Q₀ 0).2 = Q₀ := rfl

@[simp]
lemma polyRecPair_succ_fst (P₀ Q₀ : Polynomial ℤ) (k : ℕ) :
    (polyRecPair P₀ Q₀ (k + 1)).1 =
      Polynomial.X ^ 2 * (2 * (polyRecPair P₀ Q₀ k).2 - (polyRecPair P₀ Q₀ k).1) := rfl

@[simp]
lemma polyRecPair_succ_snd (P₀ Q₀ : Polynomial ℤ) (k : ℕ) :
    (polyRecPair P₀ Q₀ (k + 1)).2 =
      (4 * Polynomial.X - 1) * (polyRecPair P₀ Q₀ k).2 -
        2 * Polynomial.X * (polyRecPair P₀ Q₀ k).1 := rfl

end PolynomialRecurrence

/-! ## Even-Degree Polynomial Sequence -/

section EvenDegreeSequence

/-- Numerator polynomial `P_k ∈ ℤ[X]` for the even-degree sequence, defined recursively by
`P_0 = 0` and `P_{k+1} = X ^ 2 * (2 * Q_k - P_k)`. -/
noncomputable def evenPolyP (k : ℕ) : Polynomial ℤ :=
  (polyRecPair 0 1 k).1

/-- Denominator polynomial `Q_k ∈ ℤ[X]` for the even-degree sequence, defined recursively by
`Q_0 = 1` and `Q_{k+1} = (4 * X - 1) * Q_k - 2 * X * P_k`. -/
noncomputable def evenPolyQ (k : ℕ) : Polynomial ℤ :=
  (polyRecPair 0 1 k).2

/-- Difference polynomial `P_k - Q_k ∈ ℤ[X]` whose roots at `k ≥ 1` have algebraic degree `2 * k`
over `ℚ`. -/
noncomputable def evenPolyDiff (k : ℕ) : Polynomial ℤ :=
  evenPolyP k - evenPolyQ k

lemma evenPolyP_def (k : ℕ) : evenPolyP k = (polyRecPair 0 1 k).1 := rfl

lemma evenPolyQ_def (k : ℕ) : evenPolyQ k = (polyRecPair 0 1 k).2 := rfl

lemma evenPolyDiff_def (k : ℕ) : evenPolyDiff k = evenPolyP k - evenPolyQ k := rfl

@[simp]
lemma evenPolyP_zero : evenPolyP 0 = 0 := rfl

@[simp]
lemma evenPolyQ_zero : evenPolyQ 0 = 1 := rfl

@[simp]
lemma evenPolyP_succ (k : ℕ) :
    evenPolyP (k + 1) = Polynomial.X ^ 2 * (2 * evenPolyQ k - evenPolyP k) := rfl

@[simp]
lemma evenPolyQ_succ (k : ℕ) :
    evenPolyQ (k + 1) = (4 * Polynomial.X - 1) * evenPolyQ k - 2 * Polynomial.X * evenPolyP k := rfl

lemma evenPolyQ_succ_eq (k : ℕ) :
    evenPolyQ (k + 1) = 2 * Polynomial.X * (2 * evenPolyQ k - evenPolyP k) - evenPolyQ k := by
  rw [evenPolyQ_succ]
  ring

lemma evenPolyP_one : evenPolyP 1 = 2 * Polynomial.X ^ 2 := by
  simp [evenPolyP_succ, mul_comm]

lemma evenPolyQ_one : evenPolyQ 1 = 4 * Polynomial.X - 1 := by
  simp [evenPolyQ_succ]

lemma evenPolyDiff_one : evenPolyDiff 1 = 2 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by
  rw [evenPolyDiff_def, evenPolyP_one, evenPolyQ_one]
  ring

private lemma evenPoly_natDegree_and_lc :
    ∀ k : ℕ, 1 ≤ k →
      (evenPolyP k).natDegree = 2 * k ∧
      (evenPolyP k).leadingCoeff = (-1) ^ (k + 1) * 2 ∧
      (evenPolyQ k).natDegree = 2 * k - 1 ∧
      (evenPolyQ k).leadingCoeff = (-1) ^ (k + 1) * 4 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hP1 : evenPolyP 1 = Polynomial.C 2 * Polynomial.X ^ 2 := by
        rw [evenPolyP_one]
        simp
      have hQ1 : evenPolyQ 1 = Polynomial.C 4 * Polynomial.X - Polynomial.C 1 := by
        rw [evenPolyQ_one]
        simp
      have h4X_deg : (Polynomial.C (4 : ℤ) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (by norm_num : (4 : ℤ) ≠ 0), Polynomial.natDegree_X]
      have hQ1_deg : (evenPolyQ 1).natDegree = 1 := by
        rw [hQ1, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact h4X_deg
        · rw [Polynomial.natDegree_C, h4X_deg]
          omega
      refine ⟨?_, ?_, hQ1_deg, ?_⟩
      · rw [hP1, Polynomial.natDegree_C_mul (by norm_num : (2 : ℤ) ≠ 0),
          Polynomial.natDegree_X_pow]
      · rw [hP1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_X_pow]
        norm_num
      · rw [Polynomial.leadingCoeff, hQ1_deg, hQ1, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_C_succ]
        norm_num
    | succ n =>
      obtain ⟨hPdeg, hPlc, hQdeg, _⟩ := ih (by omega)
      have hstep := polyRec_step_natDegree_and_lc hPdeg hPlc
        (by
          rcases neg_one_pow_eq_one_or_neg_one (n + 1 + 1) with h | h <;> rw [h] <;> norm_num)
        (by omega : (evenPolyQ (n + 1)).natDegree < 2 * (n + 1))
      rw [← evenPolyP_succ, ← evenPolyQ_succ] at hstep
      refine ⟨by omega, ?_, by omega, ?_⟩
      · rw [hstep.2.1]
        ring
      · rw [hstep.2.2.2]
        ring

/-- For `k ≥ 1`, the numerator polynomial `evenPolyP k` has degree `2 * k`. -/
theorem natDegree_evenPolyP {k : ℕ} (hk : 1 ≤ k) : (evenPolyP k).natDegree = 2 * k :=
  (evenPoly_natDegree_and_lc k hk).1

/-- For `k ≥ 1`, the leading coefficient of `evenPolyP k` is `(-1) ^ (k + 1) * 2`. -/
theorem leadingCoeff_evenPolyP {k : ℕ} (hk : 1 ≤ k) :
    (evenPolyP k).leadingCoeff = (-1) ^ (k + 1) * 2 :=
  (evenPoly_natDegree_and_lc k hk).2.1

/-- For `k ≥ 1`, the denominator polynomial `evenPolyQ k` has degree `2 * k - 1`. -/
theorem natDegree_evenPolyQ {k : ℕ} (hk : 1 ≤ k) : (evenPolyQ k).natDegree = 2 * k - 1 :=
  (evenPoly_natDegree_and_lc k hk).2.2.1

/-- For `k ≥ 1`, the leading coefficient of `evenPolyQ k` is `(-1) ^ (k + 1) * 4`. -/
theorem leadingCoeff_evenPolyQ {k : ℕ} (hk : 1 ≤ k) :
    (evenPolyQ k).leadingCoeff = (-1) ^ (k + 1) * 4 :=
  (evenPoly_natDegree_and_lc k hk).2.2.2

/-- Every polynomial `evenPolyP k` is divisible by `X ^ 2`. -/
theorem X_sq_dvd_evenPolyP (k : ℕ) : Polynomial.X ^ 2 ∣ evenPolyP k := by
  cases k with
  | zero => exact dvd_zero _
  | succ m => exact dvd_mul_right _ _

/-- The constant term of `evenPolyP k` is `0` for all `k`. -/
@[simp]
lemma coeff_zero_evenPolyP (k : ℕ) : (evenPolyP k).coeff 0 = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [evenPolyP_succ, pow_two, mul_assoc, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_zero, zero_mul]

/-- The constant term of `evenPolyQ k` is `(-1) ^ k` for all `k`. -/
@[simp]
theorem coeff_zero_evenPolyQ (k : ℕ) : (evenPolyQ k).coeff 0 = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [evenPolyQ_succ_eq, Polynomial.coeff_sub, mul_assoc, coeff_two_mul,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, mul_zero, zero_sub, ih,
      pow_succ]
    ring

/-- Evaluating `evenPolyQ k` at `0` gives `(-1) ^ k`. -/
theorem evenPolyQ_eval_zero (k : ℕ) : (evenPolyQ k).eval 0 = (-1) ^ k := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_evenPolyQ]

/-- Every coefficient of `evenPolyP k` is even. -/
theorem evenPolyP_coeff_even (k i : ℕ) : (2 : ℤ) ∣ (evenPolyP k).coeff i := by
  induction k generalizing i with
  | zero => simp
  | succ m ih =>
    rw [evenPolyP_succ, Polynomial.coeff_X_pow_mul']
    split_ifs with hi
    · rw [Polynomial.coeff_sub, coeff_two_mul]
      exact dvd_sub (dvd_mul_right 2 _) (ih (i - 2))
    · exact dvd_zero 2

/-- Every positive-degree coefficient of `evenPolyQ k` is even. -/
theorem evenPolyQ_coeff_even_of_pos (k : ℕ) {i : ℕ} (hi : 0 < i) :
    (2 : ℤ) ∣ (evenPolyQ k).coeff i := by
  induction k with
  | zero =>
    have hi0 : i ≠ 0 := hi.ne'
    simp [Polynomial.coeff_one, hi0]
  | succ m ih =>
    rw [evenPolyQ_succ_eq, Polynomial.coeff_sub]
    exact dvd_sub (coeff_two_mul_X_mul _ i) ih

/-- For `k ≥ 1`, `evenPolyDiff k = evenPolyP k - evenPolyQ k` has degree `2 * k`. -/
theorem natDegree_evenPolyDiff {k : ℕ} (hk : 1 ≤ k) : (evenPolyDiff k).natDegree = 2 * k := by
  rw [evenPolyDiff_def, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_evenPolyP hk
  · rw [natDegree_evenPolyQ hk, natDegree_evenPolyP hk]
    omega

/-- For `k ≥ 1`, the leading coefficient of `evenPolyDiff k` is `(-1) ^ (k + 1) * 2`. -/
theorem leadingCoeff_evenPolyDiff {k : ℕ} (hk : 1 ≤ k) :
    (evenPolyDiff k).leadingCoeff = (-1) ^ (k + 1) * 2 := by
  have hQ0 : (evenPolyQ k).coeff (2 * k) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_evenPolyQ hk]; omega)
  rw [Polynomial.leadingCoeff, natDegree_evenPolyDiff hk, evenPolyDiff_def, Polynomial.coeff_sub,
    hQ0, sub_zero, ← natDegree_evenPolyP hk, ← Polynomial.leadingCoeff, leadingCoeff_evenPolyP hk]

/-- The constant term of `evenPolyDiff k` is `(-1) ^ (k + 1)` for all `k`. -/
@[simp]
theorem coeff_zero_evenPolyDiff (k : ℕ) : (evenPolyDiff k).coeff 0 = (-1) ^ (k + 1) := by
  rw [evenPolyDiff_def, Polynomial.coeff_sub, coeff_zero_evenPolyP, coeff_zero_evenPolyQ,
    zero_sub, pow_succ]
  ring

/-- Every positive-degree coefficient of `evenPolyDiff k` is even. -/
theorem coeff_even_of_pos_evenPolyDiff (k : ℕ) {i : ℕ} (hi : 0 < i) :
    (2 : ℤ) ∣ (evenPolyDiff k).coeff i := by
  rw [evenPolyDiff_def, Polynomial.coeff_sub]
  exact dvd_sub (evenPolyP_coeff_even k i) (evenPolyQ_coeff_even_of_pos k hi)

/-- For every `k`, `evenPolyDiff k` is primitive over `ℤ` (its constant term is `±1`). -/
theorem isPrimitive_evenPolyDiff (k : ℕ) : (evenPolyDiff k).IsPrimitive := by
  refine isPrimitive_of_isUnit_coeff (i := 0) ?_
  rw [coeff_zero_evenPolyDiff]
  exact isUnit_neg_one_pow (k + 1)

/-- For `k ≥ 1`, the polynomial `evenPolyDiff k` is irreducible over `ℤ`. -/
theorem irreducible_evenPolyDiff_int {k : ℕ} (hk : 1 ≤ k) : Irreducible (evenPolyDiff k) := by
  set f : Polynomial ℤ := evenPolyDiff k
  have hf0 : f.coeff 0 ≠ 0 := by
    rw [coeff_zero_evenPolyDiff]
    exact (isUnit_neg_one_pow (k + 1)).ne_zero
  have htrail : f.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hf0)
  have hdeg_f : f.natDegree = 2 * k := natDegree_evenPolyDiff hk
  have hdeg_rev : f.reverse.natDegree = 2 * k := by
    rw [Polynomial.reverse_natDegree, hdeg_f, htrail, Nat.sub_zero]
  have hlc_rev : f.reverse.leadingCoeff = (-1) ^ (k + 1) := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htrail, coeff_zero_evenPolyDiff]
  have heis : f.reverse.IsEisensteinAt (Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hlc_rev, Ideal.mem_span_singleton]
      exact two_not_dvd_neg_one_pow
    · intro n hn
      rw [hdeg_rev] at hn
      rw [Polynomial.coeff_reverse, hdeg_f, Polynomial.revAt_le (by omega : n ≤ 2 * k),
        Ideal.mem_span_singleton]
      exact coeff_even_of_pos_evenPolyDiff k (by omega)
    · rw [Polynomial.coeff_zero_reverse, leadingCoeff_evenPolyDiff hk, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      have hpow : (2 : ℤ) ^ 2 = 4 := by norm_num
      rw [hpow]
      exact neg_one_pow_not_dvd_two_mul
  have hprim_rev : f.reverse.IsPrimitive := by
    refine isPrimitive_of_isUnit_coeff (i := f.reverse.natDegree) ?_
    rw [← Polynomial.leadingCoeff, hlc_rev]
    exact isUnit_neg_one_pow (k + 1)
  have hirr_rev : Irreducible f.reverse :=
    heis.irreducible ideal_span_two_isPrime hprim_rev (by omega)
  exact irreducible_of_reverse_irreducible hf0 hirr_rev

/-- For `k ≥ 1`, `evenPolyDiff k` remains irreducible after casting coefficients to `ℚ`. -/
theorem irreducible_evenPolyDiff_rat {k : ℕ} (hk : 1 ≤ k) :
    Irreducible ((evenPolyDiff k).map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (isPrimitive_evenPolyDiff k)).mp (irreducible_evenPolyDiff_int hk)

/-- Any real root of `evenPolyDiff k` (for `k ≥ 1`) is algebraic over `ℚ`. -/
theorem isAlgebraic_of_aeval_evenPolyDiff_eq_zero {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ}
    (hρ : Polynomial.aeval ρ (evenPolyDiff k) = 0) : IsAlgebraic ℚ ρ :=
  isAlgebraic_of_aeval_int_irreducible (irreducible_evenPolyDiff_rat hk) hρ

/-- Any real root of `evenPolyDiff k` (for `k ≥ 1`) has minimal polynomial over `ℚ` of degree
`2 * k`. -/
theorem natDegree_minpoly_of_aeval_evenPolyDiff_eq_zero {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ}
    (hρ : Polynomial.aeval ρ (evenPolyDiff k) = 0) : (minpoly ℚ ρ).natDegree = 2 * k := by
  rw [natDegree_minpoly_of_aeval_int_irreducible (irreducible_evenPolyDiff_rat hk) hρ,
    natDegree_evenPolyDiff hk]

end EvenDegreeSequence

/-! ## Odd-Degree Polynomial Sequence -/

section OddDegreeSequence

/-- Numerator polynomial `P'_k ∈ ℤ[X]` for the odd-degree sequence, defined recursively by
`P'_0 = X` and `P'_{k+1} = X ^ 2 * (2 * Q'_k - P'_k)`. -/
noncomputable def oddPolyP (k : ℕ) : Polynomial ℤ :=
  (polyRecPair Polynomial.X 2 k).1

/-- Denominator polynomial `Q'_k ∈ ℤ[X]` for the odd-degree sequence, defined recursively by
`Q'_0 = 2` and `Q'_{k+1} = (4 * X - 1) * Q'_k - 2 * X * P'_k`. -/
noncomputable def oddPolyQ (k : ℕ) : Polynomial ℤ :=
  (polyRecPair Polynomial.X 2 k).2

/-- Difference polynomial `P'_k - Q'_k ∈ ℤ[X]` whose roots have algebraic degree `2 * k + 1`
over `ℚ`. -/
noncomputable def oddPolyDiff (k : ℕ) : Polynomial ℤ :=
  oddPolyP k - oddPolyQ k

lemma oddPolyP_def (k : ℕ) : oddPolyP k = (polyRecPair Polynomial.X 2 k).1 := rfl

lemma oddPolyQ_def (k : ℕ) : oddPolyQ k = (polyRecPair Polynomial.X 2 k).2 := rfl

lemma oddPolyDiff_def (k : ℕ) : oddPolyDiff k = oddPolyP k - oddPolyQ k := rfl

@[simp]
lemma oddPolyP_zero : oddPolyP 0 = Polynomial.X := rfl

@[simp]
lemma oddPolyQ_zero : oddPolyQ 0 = 2 := rfl

@[simp]
lemma oddPolyP_succ (k : ℕ) :
    oddPolyP (k + 1) = Polynomial.X ^ 2 * (2 * oddPolyQ k - oddPolyP k) := rfl

@[simp]
lemma oddPolyQ_succ (k : ℕ) :
    oddPolyQ (k + 1) = (4 * Polynomial.X - 1) * oddPolyQ k - 2 * Polynomial.X * oddPolyP k := rfl

lemma oddPolyQ_succ_eq (k : ℕ) :
    oddPolyQ (k + 1) = 2 * Polynomial.X * (2 * oddPolyQ k - oddPolyP k) - oddPolyQ k := by
  rw [oddPolyQ_succ]
  ring

lemma oddPolyDiff_zero : oddPolyDiff 0 = Polynomial.X - 2 := rfl

private lemma oddPoly_natDegree_and_lc :
    ∀ k : ℕ,
      (oddPolyP k).natDegree = 2 * k + 1 ∧
      (oddPolyP k).leadingCoeff = (-1) ^ k ∧
      (oddPolyQ k).natDegree = 2 * k ∧
      (oddPolyQ k).leadingCoeff = (-1) ^ k * 2 := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, by simp, ?_, ?_⟩
    · change (Polynomial.C (2 : ℤ)).natDegree = 0
      exact Polynomial.natDegree_C 2
    · change (Polynomial.C (2 : ℤ)).leadingCoeff = (-1) ^ 0 * 2
      rw [Polynomial.leadingCoeff_C]
      norm_num
  | succ m ih =>
    obtain ⟨hPdeg, hPlc, hQdeg, _⟩ := ih
    have hstep := polyRec_step_natDegree_and_lc hPdeg hPlc
      (isUnit_neg_one_pow m).ne_zero (by omega : (oddPolyQ m).natDegree < 2 * m + 1)
    rw [← oddPolyP_succ, ← oddPolyQ_succ] at hstep
    refine ⟨by omega, ?_, by omega, ?_⟩
    · rw [hstep.2.1, pow_succ]
      ring
    · rw [hstep.2.2.2, pow_succ]
      ring

/-- The numerator polynomial `oddPolyP k` has degree `2 * k + 1`. -/
theorem natDegree_oddPolyP (k : ℕ) : (oddPolyP k).natDegree = 2 * k + 1 :=
  (oddPoly_natDegree_and_lc k).1

/-- The leading coefficient of `oddPolyP k` is `(-1) ^ k`. -/
theorem leadingCoeff_oddPolyP (k : ℕ) : (oddPolyP k).leadingCoeff = (-1) ^ k :=
  (oddPoly_natDegree_and_lc k).2.1

/-- The denominator polynomial `oddPolyQ k` has degree `2 * k`. -/
theorem natDegree_oddPolyQ (k : ℕ) : (oddPolyQ k).natDegree = 2 * k :=
  (oddPoly_natDegree_and_lc k).2.2.1

/-- The leading coefficient of `oddPolyQ k` is `(-1) ^ k * 2`. -/
theorem leadingCoeff_oddPolyQ (k : ℕ) : (oddPolyQ k).leadingCoeff = (-1) ^ k * 2 :=
  (oddPoly_natDegree_and_lc k).2.2.2

/-- The constant term of `oddPolyP k` is `0` for all `k`. -/
@[simp]
theorem coeff_zero_oddPolyP (k : ℕ) : (oddPolyP k).coeff 0 = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [oddPolyP_succ, pow_two, mul_assoc, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_zero, zero_mul]

/-- The constant term of `oddPolyQ k` is `(-1) ^ k * 2` for all `k`. -/
@[simp]
theorem coeff_zero_oddPolyQ (k : ℕ) : (oddPolyQ k).coeff 0 = (-1) ^ k * 2 := by
  induction k with
  | zero =>
    change (Polynomial.C (2 : ℤ)).coeff 0 = (-1) ^ 0 * 2
    simp
  | succ m ih =>
    rw [oddPolyQ_succ_eq, Polynomial.coeff_sub, mul_assoc, coeff_two_mul,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, mul_zero, zero_sub, ih,
      pow_succ]
    ring

/-- Evaluating `oddPolyQ k` at `0` gives `(-1) ^ k * 2`. -/
theorem oddPolyQ_eval_zero (k : ℕ) : (oddPolyQ k).eval 0 = (-1) ^ k * 2 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_oddPolyQ]

/-- Every coefficient of `oddPolyQ k` is even. -/
theorem coeff_even_oddPolyQ (k i : ℕ) : (2 : ℤ) ∣ (oddPolyQ k).coeff i := by
  induction k with
  | zero =>
    change (2 : ℤ) ∣ (Polynomial.C (2 : ℤ)).coeff i
    rw [Polynomial.coeff_C]
    split_ifs <;> simp
  | succ m ih =>
    rw [oddPolyQ_succ_eq, Polynomial.coeff_sub]
    exact dvd_sub (coeff_two_mul_X_mul _ i) ih

/-- Every non-leading coefficient of `oddPolyP k` is even. -/
theorem coeff_even_of_lt_oddPolyP (k : ℕ) {i : ℕ} (hi : i < 2 * k + 1) :
    (2 : ℤ) ∣ (oddPolyP k).coeff i := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ m ih =>
    rw [oddPolyP_succ, Polynomial.coeff_X_pow_mul']
    split_ifs with h2
    · rw [Polynomial.coeff_sub, coeff_two_mul]
      exact dvd_sub (dvd_mul_right 2 _) (ih (by omega))
    · exact dvd_zero 2

/-- The difference polynomial `oddPolyDiff k = oddPolyP k - oddPolyQ k` has degree `2 * k + 1`. -/
theorem natDegree_oddPolyDiff (k : ℕ) : (oddPolyDiff k).natDegree = 2 * k + 1 := by
  rw [oddPolyDiff_def, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_oddPolyP k
  · rw [natDegree_oddPolyQ k, natDegree_oddPolyP k]
    omega

/-- The leading coefficient of `oddPolyDiff k` is `(-1) ^ k`. -/
theorem leadingCoeff_oddPolyDiff (k : ℕ) : (oddPolyDiff k).leadingCoeff = (-1) ^ k := by
  have hQ0 : (oddPolyQ k).coeff (2 * k + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_oddPolyQ k]; omega)
  rw [Polynomial.leadingCoeff, natDegree_oddPolyDiff k, oddPolyDiff_def, Polynomial.coeff_sub,
    hQ0, sub_zero, ← natDegree_oddPolyP k, ← Polynomial.leadingCoeff, leadingCoeff_oddPolyP k]

/-- The constant term of `oddPolyDiff k` is `(-1) ^ (k + 1) * 2`. -/
@[simp]
theorem coeff_zero_oddPolyDiff (k : ℕ) : (oddPolyDiff k).coeff 0 = (-1) ^ (k + 1) * 2 := by
  rw [oddPolyDiff_def, Polynomial.coeff_sub, coeff_zero_oddPolyP, coeff_zero_oddPolyQ,
    zero_sub, pow_succ]
  ring

/-- Every coefficient of `oddPolyDiff k` of degree strictly below `2 * k + 1` is even. -/
theorem coeff_even_of_lt_oddPolyDiff (k : ℕ) {i : ℕ} (hi : i < 2 * k + 1) :
    (2 : ℤ) ∣ (oddPolyDiff k).coeff i := by
  rw [oddPolyDiff_def, Polynomial.coeff_sub]
  exact dvd_sub (coeff_even_of_lt_oddPolyP k hi) (coeff_even_oddPolyQ k i)

/-- Every polynomial `oddPolyDiff k` is primitive over `ℤ` (its leading coefficient is `±1`). -/
theorem isPrimitive_oddPolyDiff (k : ℕ) : (oddPolyDiff k).IsPrimitive := by
  refine isPrimitive_of_isUnit_coeff (i := (oddPolyDiff k).natDegree) ?_
  rw [← Polynomial.leadingCoeff, leadingCoeff_oddPolyDiff k]
  exact isUnit_neg_one_pow k

/-- For every `k : ℕ`, `oddPolyDiff k` is directly Eisenstein at `2` and hence irreducible over
`ℤ`. -/
theorem irreducible_oddPolyDiff_int (k : ℕ) : Irreducible (oddPolyDiff k) := by
  have heis : (oddPolyDiff k).IsEisensteinAt (Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [leadingCoeff_oddPolyDiff k, Ideal.mem_span_singleton]
      exact two_not_dvd_neg_one_pow
    · intro n hn
      rw [natDegree_oddPolyDiff k] at hn
      rw [Ideal.mem_span_singleton]
      exact coeff_even_of_lt_oddPolyDiff k hn
    · rw [coeff_zero_oddPolyDiff k, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have hpow : (2 : ℤ) ^ 2 = 4 := by norm_num
      rw [hpow]
      exact neg_one_pow_not_dvd_two_mul
  exact heis.irreducible ideal_span_two_isPrime (isPrimitive_oddPolyDiff k)
    (by rw [natDegree_oddPolyDiff k]; omega)

/-- For every `k : ℕ`, `oddPolyDiff k` remains irreducible after casting coefficients to `ℚ`. -/
theorem irreducible_oddPolyDiff_rat (k : ℕ) :
    Irreducible ((oddPolyDiff k).map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (isPrimitive_oddPolyDiff k)).mp (irreducible_oddPolyDiff_int k)

/-- Any real root of `oddPolyDiff k` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_aeval_oddPolyDiff_eq_zero (k : ℕ) {ρ : ℝ}
    (hρ : Polynomial.aeval ρ (oddPolyDiff k) = 0) : IsAlgebraic ℚ ρ :=
  isAlgebraic_of_aeval_int_irreducible (irreducible_oddPolyDiff_rat k) hρ

/-- Any real root of `oddPolyDiff k` has minimal polynomial over `ℚ` of degree `2 * k + 1`. -/
theorem natDegree_minpoly_of_aeval_oddPolyDiff_eq_zero (k : ℕ) {ρ : ℝ}
    (hρ : Polynomial.aeval ρ (oddPolyDiff k) = 0) : (minpoly ℚ ρ).natDegree = 2 * k + 1 := by
  rw [natDegree_minpoly_of_aeval_int_irreducible (irreducible_oddPolyDiff_rat k) hρ,
    natDegree_oddPolyDiff k]

end OddDegreeSequence

end Papers.arxiv_2210_12888
