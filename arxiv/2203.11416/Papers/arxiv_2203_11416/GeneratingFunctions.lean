module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.FibStat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Bivariate Generating Functions for `(Fib, inv)` (`arXiv:2203.11416`)

Generating functions `F_n(q)`, `G_n^{A₁}(v, q)`, `G_n^{A₂}(v, q)`, `G_n^{B₁}(v, q)`, and
`G_n^{B₂}(v, q)` encoding the ending Fibonacci subsequence statistic `fibStat` and the inversion
number `invCount`, together with base values, the addition formula for `F_n(q)`, and repaired
explicit expressions, recurrences, and addition formulas across all four almost-Fibonacci classes,
proved under standard Lean axioms.

## Main declarations

- **Variables and generating functions**: `vVar`, `qVar`, `fibPoly`, `fibPolyVQ`, `gfA1`, `gfA2`,
  `gfB1`, `gfB2`, their definitional `_def` lemmas, and `fibPolyVQ_eq_eval₂`.
- **Fibonacci inversion polynomials**: `fibPoly_zero`, `fibPoly_one`, `fibPoly_two`,
  `fibPoly_add_two`, `fibPoly_add`, `fibPolyVQ_zero`, `fibPolyVQ_one`, `fibPolyVQ_two`,
  `fibPolyVQ_add_two`, `fibPolyVQ_add`, and boundary values `gf*_{zero,one,two}`.
- **Closed forms in terms of `F_n(q)`**: `gfA1_eq`, `gfA2_eq`, `gfB1_eq`, `gfB2_eq`, and `Icc`
  forms `gfA1_eq_Icc`, `gfA2_eq_Icc`, `gfB1_eq_Icc`, `gfB2_eq_Icc`.
- **Counting sequence and generating-function recurrences**: `almostFibCount`,
  `almostFibCount_def`, `almostFibCount_recurrence`, `gfA1_recurrence`, `gfA2_recurrence`,
  `gfB1_recurrence`, `gfB2_recurrence`.
- **Addition formulas**: `gfA1_add`, `gfA2_add`, `gfB1_add`, `gfB1_add_Icc`, `gfB2_add`.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
- Generating function definitions (`main.tex:490-500`): `fibPoly`, `fibPolyVQ`, `gfA1`, `gfA2`,
  `gfB1`, `gfB2`.
- Theorem 4.1 (`main.tex:501-514`, repaired for `B₁` and `B₂`): `gfA1_eq`, `gfA2_eq`, `gfB1_eq`,
  `gfB2_eq`, and `gf*_eq_Icc`.
- Theorem 4.2 (`main.tex:518-530`): `almostFibCount`, `almostFibCount_recurrence`.
- Theorem 4.3 (`main.tex:536-550`, repaired to `3 ≤ n`): `gfA1_recurrence`, `gfA2_recurrence`,
  `gfB1_recurrence`, `gfB2_recurrence`.
- Theorem 4.4 (`main.tex:555-579`, repaired for all four classes): `gfA1_add`, `gfA2_add`,
  `gfB1_add`, `gfB1_add_Icc`, `gfB2_add`.

## Notes

1. In the closed forms for `G_n^{B₁}` and `G_n^{B₂}` (Theorem 4.1), the pre-Fibonacci prefix has
   length `n - j`, contributing inversion exponents `(n - j).choose 2` and `n - j - 1`.
2. The generating-function recurrences (Theorem 4.3) hold for all `3 ≤ n`; at `n = 2`, every
   permutation in each class is Fibonacci (`(1 + qVar) * vVar ^ 2`), so no non-Fibonacci boundary
   term occurs.
3. In the addition formulas (Theorem 4.4) for `2 ≤ m, n`, the split-descent second term carries
   `vVar ^ (n + 1)` in all four classes; for `B₁`, the cross term has prefactor `qVar ^ m.choose 2`,
   sums over `0 ≤ i ≤ n - 1`, and carries exponent `(n - i).choose 2 + (n - i) * m`; and for `B₂`,
   the second factor is `fibPolyVQ (n - 1)` together with the boundary term
   `qVar ^ (m + 1) * vVar ^ (n - 2) * fibPolyVQ (n - 2)`.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Finset

/-! ### 1. Bivariate generating function definitions -/

section Definitions

/-- The variable `v` tracking the ending Fibonacci subsequence statistic `fibStat`. -/
noncomputable def vVar : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0

/-- The variable `q` tracking the inversion count `invCount`. -/
noncomputable def qVar : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1

/-- Univariate inversion generating polynomial `F_n(q) = ∑ π ∈ Av_n(231, 312, 321), q^inv(π)`. -/
noncomputable def fibPoly (n : ℕ) : Polynomial ℤ :=
  ∑ ω ∈ avFib n, Polynomial.X ^ invCount ω

/-- The polynomial `F_n(q)` embedded into the bivariate ring `ℤ[v, q]`. -/
noncomputable def fibPolyVQ (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ω ∈ avFib n, qVar ^ invCount ω

/-- Bivariate generating function `G_n^{A₁}(v, q) = ∑ π ∈ Av_n(A₁), v^Fib(π) q^inv(π)`. -/
noncomputable def gfA1 (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ω ∈ avA1 n, vVar ^ fibStat ω * qVar ^ invCount ω

/-- Bivariate generating function `G_n^{A₂}(v, q) = ∑ π ∈ Av_n(A₂), v^Fib(π) q^inv(π)`. -/
noncomputable def gfA2 (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ω ∈ avA2 n, vVar ^ fibStat ω * qVar ^ invCount ω

/-- Bivariate generating function `G_n^{B₁}(v, q) = ∑ π ∈ Av_n(B₁), v^Fib(π) q^inv(π)`. -/
noncomputable def gfB1 (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ω ∈ avB1 n, vVar ^ fibStat ω * qVar ^ invCount ω

/-- Bivariate generating function `G_n^{B₂}(v, q) = ∑ π ∈ Av_n(B₂), v^Fib(π) q^inv(π)`. -/
noncomputable def gfB2 (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ω ∈ avB2 n, vVar ^ fibStat ω * qVar ^ invCount ω

/-- Definitional unfolding of `vVar`. -/
theorem vVar_def : vVar = MvPolynomial.X 0 := by rfl

/-- Definitional unfolding of `qVar`. -/
theorem qVar_def : qVar = MvPolynomial.X 1 := by rfl

/-- Definitional unfolding of `fibPoly`. -/
theorem fibPoly_def (n : ℕ) :
    fibPoly n = ∑ ω ∈ avFib n, Polynomial.X ^ invCount ω := by rfl

/-- Definitional unfolding of `fibPolyVQ`. -/
theorem fibPolyVQ_def (n : ℕ) :
    fibPolyVQ n = ∑ ω ∈ avFib n, qVar ^ invCount ω := by rfl

/-- Definitional unfolding of `gfA1`. -/
theorem gfA1_def (n : ℕ) :
    gfA1 n = ∑ ω ∈ avA1 n, vVar ^ fibStat ω * qVar ^ invCount ω := by rfl

/-- Definitional unfolding of `gfA2`. -/
theorem gfA2_def (n : ℕ) :
    gfA2 n = ∑ ω ∈ avA2 n, vVar ^ fibStat ω * qVar ^ invCount ω := by rfl

/-- Definitional unfolding of `gfB1`. -/
theorem gfB1_def (n : ℕ) :
    gfB1 n = ∑ ω ∈ avB1 n, vVar ^ fibStat ω * qVar ^ invCount ω := by rfl

/-- Definitional unfolding of `gfB2`. -/
theorem gfB2_def (n : ℕ) :
    gfB2 n = ∑ ω ∈ avB2 n, vVar ^ fibStat ω * qVar ^ invCount ω := by rfl

/-- `fibPolyVQ n` is the image of `fibPoly n` under evaluating `X ↦ qVar`. -/
theorem fibPolyVQ_eq_eval₂ (n : ℕ) :
    fibPolyVQ n = Polynomial.eval₂ MvPolynomial.C qVar (fibPoly n) := by
  rw [fibPolyVQ_def, fibPoly_def]
  change _ = Polynomial.eval₂RingHom MvPolynomial.C qVar _
  rw [map_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

end Definitions

/-! ### 2. Base values, recurrence, and addition formula for `F_n(q)` -/

section FibPolynomials

/-- Base value `F_0(q) = 1`. -/
@[simp] theorem fibPoly_zero : fibPoly 0 = 1 := by
  rw [fibPoly_def, avFib_zero, Finset.sum_singleton, invCount_one, pow_zero]

/-- Base value `F_1(q) = 1`. -/
@[simp] theorem fibPoly_one : fibPoly 1 = 1 := by
  rw [fibPoly_def, avFib_one, Finset.sum_singleton, invCount_one, pow_zero]

/-- Recurrence `F_{n+2}(q) = F_{n+1}(q) + q F_n(q)` for Fibonacci inversion polynomials. -/
theorem fibPoly_add_two (n : ℕ) :
    fibPoly (n + 2) = fibPoly (n + 1) + Polynomial.X * fibPoly n := by
  rw [fibPoly_def, fibPoly_def, fibPoly_def]
  rw [← Finset.sum_coe_sort (avFib (n + 2)) (fun ω ↦ Polynomial.X ^ invCount ω)]
  rw [← Equiv.sum_comp (avFibFirstBlockEquiv n).symm
      (fun ω : avFib (n + 2) ↦ Polynomial.X ^ invCount ω.1), Fintype.sum_sum_type]
  congr 1
  · rw [← Finset.sum_coe_sort (avFib (n + 1)) (fun ω ↦ Polynomial.X ^ invCount ω)]
    refine Fintype.sum_congr _ _ fun τ ↦ ?_
    rw [invCount_avFibFirstBlockEquiv_symm_inl]
  · rw [← Finset.sum_coe_sort (avFib n) (fun ω ↦ Polynomial.X ^ invCount ω), Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun τ ↦ ?_
    rw [invCount_avFibFirstBlockEquiv_symm_inr, pow_add, pow_one, mul_comm]

/-- Base value `F_2(q) = 1 + q`. -/
@[simp] theorem fibPoly_two : fibPoly 2 = 1 + Polynomial.X := by
  rw [fibPoly_add_two 0, fibPoly_one, fibPoly_zero, mul_one]

private lemma fibPoly_succ_add (a b : ℕ) :
    fibPoly ((a + 1) + (b + 1)) =
      fibPoly (a + 1) * fibPoly (b + 1) + Polynomial.X * fibPoly a * fibPoly b := by
  induction a using Nat.twoStepInduction with
  | zero =>
    simp only [zero_add, fibPoly_one, fibPoly_zero, one_mul, mul_one]
    rw [show 1 + (b + 1) = b + 2 by omega, fibPoly_add_two]
  | one =>
    simp only [Nat.reduceAdd, fibPoly_two, fibPoly_one, mul_one]
    rw [show 2 + (b + 1) = (b + 1) + 2 by omega, fibPoly_add_two, fibPoly_add_two]
    ring
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 + (b + 1) = (k + 1 + (b + 1)) + 2 by omega, fibPoly_add_two,
      show k + 1 + (b + 1) + 1 = (k + 1 + 1) + (b + 1) by omega, ih1, ih0,
      show k + 2 + 1 = (k + 1) + 2 by omega, fibPoly_add_two (k + 1),
      show k + 1 + 1 = k + 2 by omega, fibPoly_add_two k]
    ring

/-- Addition formula `F_{m+n}(q) = F_m(q) F_n(q) + q F_{m-1}(q) F_{n-1}(q)` for `1 ≤ m, n`. -/
theorem fibPoly_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    fibPoly (m + n) =
      fibPoly m * fibPoly n + Polynomial.X * fibPoly (m - 1) * fibPoly (n - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using fibPoly_succ_add a b

/-- Base value `F_0(q) = 1` in `ℤ[v, q]`. -/
@[simp] theorem fibPolyVQ_zero : fibPolyVQ 0 = 1 := by
  rw [fibPolyVQ_eq_eval₂, fibPoly_zero, Polynomial.eval₂_one]

/-- Base value `F_1(q) = 1` in `ℤ[v, q]`. -/
@[simp] theorem fibPolyVQ_one : fibPolyVQ 1 = 1 := by
  rw [fibPolyVQ_eq_eval₂, fibPoly_one, Polynomial.eval₂_one]

/-- Recurrence `F_{n+2}(q) = F_{n+1}(q) + q F_n(q)` in `ℤ[v, q]`. -/
theorem fibPolyVQ_add_two (n : ℕ) :
    fibPolyVQ (n + 2) = fibPolyVQ (n + 1) + qVar * fibPolyVQ n := by
  simp only [fibPolyVQ_eq_eval₂, fibPoly_add_two]
  change Polynomial.eval₂RingHom MvPolynomial.C qVar _ = _
  rw [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- Base value `F_2(q) = 1 + q` in `ℤ[v, q]`. -/
@[simp] theorem fibPolyVQ_two : fibPolyVQ 2 = 1 + qVar := by
  rw [fibPolyVQ_add_two 0, fibPolyVQ_one, fibPolyVQ_zero, mul_one]

/-- Addition formula `F_{m+n}(q) = F_m(q) F_n(q) + q F_{m-1}(q) F_{n-1}(q)` in `ℤ[v, q]`. -/
theorem fibPolyVQ_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    fibPolyVQ (m + n) =
      fibPolyVQ m * fibPolyVQ n + qVar * fibPolyVQ (m - 1) * fibPolyVQ (n - 1) := by
  simp only [fibPolyVQ_eq_eval₂, fibPoly_add hm hn]
  change Polynomial.eval₂RingHom MvPolynomial.C qVar _ = _
  rw [map_add, map_mul, map_mul, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

end FibPolynomials

/-! ### 3. Closed forms in terms of `F_n(q)` and small-`n` evaluations -/

section ClosedForms

private lemma gf_eq_of_decompEquiv (n : ℕ) (A : Finset (Perm (Fin n)))
    (e : A ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1))
    (hinl : ∀ τ : avFib n, (e.symm (Sum.inl τ)).1 = τ.1)
    (hfibr : ∀ p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1,
      fibStat (e.symm (Sum.inr p)).1 = p.1.1)
    (c : ℕ → ℕ)
    (hinvr : ∀ p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1,
      invCount (e.symm (Sum.inr p)).1 = c p.1.1 + invCount p.2.1) :
    ∑ ω ∈ A, vVar ^ fibStat ω * qVar ^ invCount ω =
      fibPolyVQ n * vVar ^ n +
        ∑ j ∈ Finset.range (n - 2), qVar ^ c j * vVar ^ j * fibPolyVQ j := by
  let eIdx : {t : ℕ // t + 3 ≤ n} ≃ Finset.range (n - 2) :=
    { toFun := fun t ↦ ⟨t.1, Finset.mem_range.mpr (by have := t.2; omega)⟩
      invFun := fun t ↦ ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype {t : ℕ // t + 3 ≤ n} := Fintype.ofEquiv (Finset.range (n - 2)) eIdx.symm
  rw [← Finset.sum_coe_sort A (fun ω ↦ vVar ^ fibStat ω * qVar ^ invCount ω),
    ← Equiv.sum_comp e.symm (fun ω : A ↦ vVar ^ fibStat ω.1 * qVar ^ invCount ω.1),
    Fintype.sum_sum_type]
  congr 1
  · rw [fibPolyVQ_def, ← Finset.sum_coe_sort (avFib n) (fun ω ↦ qVar ^ invCount ω),
      Finset.sum_mul]
    refine Fintype.sum_congr _ _ fun τ ↦ ?_
    rw [hinl τ, fibStat_eq_of_avFib τ.2, mul_comm]
  · rw [Fintype.sum_sigma]
    have hinner (t : {t : ℕ // t + 3 ≤ n}) :
        (∑ τ : avFib t.1,
          vVar ^ fibStat (e.symm (Sum.inr ⟨t, τ⟩)).1 *
            qVar ^ invCount (e.symm (Sum.inr ⟨t, τ⟩)).1) =
          qVar ^ c t.1 * vVar ^ t.1 * fibPolyVQ t.1 := by
      rw [fibPolyVQ_def, ← Finset.sum_coe_sort (avFib t.1) (fun ω ↦ qVar ^ invCount ω),
        Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun τ ↦ ?_
      rw [hfibr ⟨t, τ⟩, hinvr ⟨t, τ⟩, pow_add]
      ring
    simp_rw [hinner]
    rw [← Equiv.sum_comp eIdx.symm
        (fun t : {t : ℕ // t + 3 ≤ n} ↦ qVar ^ c t.1 * vVar ^ t.1 * fibPolyVQ t.1),
      ← Finset.sum_coe_sort (Finset.range (n - 2))
        (fun j ↦ qVar ^ c j * vVar ^ j * fibPolyVQ j)]
    rfl

private lemma range_sub_two_eq_Icc {n : ℕ} (hn : 3 ≤ n) :
    Finset.range (n - 2) = Finset.Icc 0 (n - 3) := by
  ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega

/-- Closed-form expression for `gfA1 n` valid for all `n : ℕ`. -/
theorem gfA1_eq (n : ℕ) :
    gfA1 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.range (n - 2), qVar ^ 3 * vVar ^ j * fibPolyVQ j := by
  rw [gfA1_def]
  exact gf_eq_of_decompEquiv n (avA1 n) (avA1DecompEquiv n)
    (fun τ ↦ avA1DecompEquiv_symm_inl n τ) (fun p ↦ fibStat_avA1DecompEquiv_symm_inr n p)
    (fun _ ↦ 3) (fun p ↦ by rw [avA1DecompEquiv_symm_inr, invCount_glueA1Block])

/-- Closed-form expression for `gfA2 n` valid for all `n : ℕ`. -/
theorem gfA2_eq (n : ℕ) :
    gfA2 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.range (n - 2), qVar ^ 2 * vVar ^ j * fibPolyVQ j := by
  rw [gfA2_def]
  exact gf_eq_of_decompEquiv n (avA2 n) (avA2DecompEquiv n)
    (fun τ ↦ avA2DecompEquiv_symm_inl n τ) (fun p ↦ fibStat_avA2DecompEquiv_symm_inr n p)
    (fun _ ↦ 2) (fun p ↦ by rw [avA2DecompEquiv_symm_inr, invCount_glueA2Block])

/-- Repaired closed-form expression for `gfB1 n` valid for all `n : ℕ`. -/
theorem gfB1_eq (n : ℕ) :
    gfB1 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.range (n - 2), qVar ^ (n - j).choose 2 * vVar ^ j * fibPolyVQ j := by
  rw [gfB1_def]
  exact gf_eq_of_decompEquiv n (avB1 n) (avB1DecompEquiv n)
    (fun τ ↦ avB1DecompEquiv_symm_inl n τ) (fun p ↦ fibStat_avB1DecompEquiv_symm_inr n p)
    (fun j ↦ (n - j).choose 2) (fun p ↦ by
      rw [avB1DecompEquiv_symm_inr, invCount_glueB1Block]
      have hsub : n - 1 - p.1.1 + 1 = n - p.1.1 := by have := p.1.2; omega
      rw [hsub])

/-- Repaired closed-form expression for `gfB2 n` valid for all `n : ℕ`. -/
theorem gfB2_eq (n : ℕ) :
    gfB2 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.range (n - 2), qVar ^ (n - j - 1) * vVar ^ j * fibPolyVQ j := by
  rw [gfB2_def]
  exact gf_eq_of_decompEquiv n (avB2 n) (avB2DecompEquiv n)
    (fun τ ↦ avB2DecompEquiv_symm_inl n τ) (fun p ↦ fibStat_avB2DecompEquiv_symm_inr n p)
    (fun j ↦ n - j - 1) (fun p ↦ by
      rw [avB2DecompEquiv_symm_inr, invCount_glueB2Block,
        show n - 1 - p.1.1 = n - p.1.1 - 1 by omega])

/-- Closed-form expression for `gfA1 n` over `Finset.Icc 0 (n - 3)` when `3 ≤ n`. -/
theorem gfA1_eq_Icc {n : ℕ} (hn : 3 ≤ n) :
    gfA1 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.Icc 0 (n - 3), qVar ^ 3 * vVar ^ j * fibPolyVQ j := by
  rw [gfA1_eq, range_sub_two_eq_Icc hn]

/-- Closed-form expression for `gfA2 n` over `Finset.Icc 0 (n - 3)` when `3 ≤ n`. -/
theorem gfA2_eq_Icc {n : ℕ} (hn : 3 ≤ n) :
    gfA2 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.Icc 0 (n - 3), qVar ^ 2 * vVar ^ j * fibPolyVQ j := by
  rw [gfA2_eq, range_sub_two_eq_Icc hn]

/-- Repaired closed-form expression for `gfB1 n` over `Finset.Icc 0 (n - 3)` when `3 ≤ n`. -/
theorem gfB1_eq_Icc {n : ℕ} (hn : 3 ≤ n) :
    gfB1 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.Icc 0 (n - 3), qVar ^ (n - j).choose 2 * vVar ^ j * fibPolyVQ j := by
  rw [gfB1_eq, range_sub_two_eq_Icc hn]

/-- Repaired closed-form expression for `gfB2 n` over `Finset.Icc 0 (n - 3)` when `3 ≤ n`. -/
theorem gfB2_eq_Icc {n : ℕ} (hn : 3 ≤ n) :
    gfB2 n = fibPolyVQ n * vVar ^ n +
      ∑ j ∈ Finset.Icc 0 (n - 3), qVar ^ (n - j - 1) * vVar ^ j * fibPolyVQ j := by
  rw [gfB2_eq, range_sub_two_eq_Icc hn]

/-- Boundary evaluation `G_0^{A₁}(v, q) = 1`. -/
@[simp] theorem gfA1_zero : gfA1 0 = 1 := by simp [gfA1_eq]
/-- Boundary evaluation `G_1^{A₁}(v, q) = v`. -/
@[simp] theorem gfA1_one : gfA1 1 = vVar := by simp [gfA1_eq]
/-- Boundary evaluation `G_2^{A₁}(v, q) = F_2(q) v^2`. -/
theorem gfA1_two : gfA1 2 = fibPolyVQ 2 * vVar ^ 2 := by simp [gfA1_eq]

/-- Boundary evaluation `G_0^{A₂}(v, q) = 1`. -/
@[simp] theorem gfA2_zero : gfA2 0 = 1 := by simp [gfA2_eq]
/-- Boundary evaluation `G_1^{A₂}(v, q) = v`. -/
@[simp] theorem gfA2_one : gfA2 1 = vVar := by simp [gfA2_eq]
/-- Boundary evaluation `G_2^{A₂}(v, q) = F_2(q) v^2`. -/
theorem gfA2_two : gfA2 2 = fibPolyVQ 2 * vVar ^ 2 := by simp [gfA2_eq]

/-- Boundary evaluation `G_0^{B₁}(v, q) = 1`. -/
@[simp] theorem gfB1_zero : gfB1 0 = 1 := by simp [gfB1_eq]
/-- Boundary evaluation `G_1^{B₁}(v, q) = v`. -/
@[simp] theorem gfB1_one : gfB1 1 = vVar := by simp [gfB1_eq]
/-- Boundary evaluation `G_2^{B₁}(v, q) = F_2(q) v^2`. -/
theorem gfB1_two : gfB1 2 = fibPolyVQ 2 * vVar ^ 2 := by simp [gfB1_eq]

/-- Boundary evaluation `G_0^{B₂}(v, q) = 1`. -/
@[simp] theorem gfB2_zero : gfB2 0 = 1 := by simp [gfB2_eq]
/-- Boundary evaluation `G_1^{B₂}(v, q) = v`. -/
@[simp] theorem gfB2_one : gfB2 1 = vVar := by simp [gfB2_eq]
/-- Boundary evaluation `G_2^{B₂}(v, q) = F_2(q) v^2`. -/
theorem gfB2_two : gfB2 2 = fibPolyVQ 2 * vVar ^ 2 := by simp [gfB2_eq]

end ClosedForms

/-! ### 4. Counting sequence and generating-function recurrences -/

section Recurrences

/-- The almost-Fibonacci counting sequence `a_n = F_{n+1} - 1`. -/
def almostFibCount (n : ℕ) : ℕ := fibSeq (n + 1) - 1

/-- Definitional unfolding of `almostFibCount`. -/
theorem almostFibCount_def (n : ℕ) : almostFibCount n = fibSeq (n + 1) - 1 := by rfl

/-- Recurrence `a_n = a_{n-1} + a_{n-2} + 1` for `2 ≤ n`. -/
theorem almostFibCount_recurrence {n : ℕ} (hn : 2 ≤ n) :
    almostFibCount n = almostFibCount (n - 1) + almostFibCount (n - 2) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  rw [almostFibCount_def, almostFibCount_def, almostFibCount_def]
  rw [show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega]
  have h1 : 1 ≤ fibSeq (k + 2) := fibSeq_pos _
  have h2 : 1 ≤ fibSeq (k + 1) := fibSeq_pos _
  have hr : fibSeq (k + 3) = fibSeq (k + 1) + fibSeq (k + 2) := fibSeq_add_two (k + 1)
  omega

private lemma gf_recurrence_core (c : ℕ → ℕ) (G : ℕ → MvPolynomial (Fin 2) ℤ)
    (hG : ∀ k, G k = fibPolyVQ k * vVar ^ k +
      ∑ j ∈ Finset.range (k - 2), qVar ^ c (k - j) * vVar ^ j * fibPolyVQ j)
    {n : ℕ} (hn : 3 ≤ n) :
    G n = qVar ^ c n + vVar * G (n - 1) + qVar * vVar ^ 2 * G (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    rw [hG 3, hG 2, hG 1]
    simp only [Nat.reduceSub, Nat.zero_add, Finset.range_one, Finset.range_zero,
      Finset.sum_singleton, Finset.sum_empty, pow_zero, fibPolyVQ_zero, mul_one,
      add_zero, pow_one, fibPolyVQ_one, one_mul]
    rw [fibPolyVQ_add_two 1, fibPolyVQ_two, fibPolyVQ_one]
    ring
  | succ k =>
    rw [show k + 1 + 3 - 1 = k + 3 by omega, show k + 1 + 3 - 2 = k + 2 by omega,
      show k + 1 + 3 = k + 4 by omega, hG (k + 4), hG (k + 3), hG (k + 2)]
    rw [show k + 4 - 2 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 2 - 2 = k by omega]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, fibPolyVQ_zero, mul_one, zero_add, pow_one, fibPolyVQ_one]
    have hsub1 (x : ℕ) : k + 4 - (x + 1 + 1) = k + 2 - x := by omega
    have hsub2 (x : ℕ) : k + 3 - (x + 1) = k + 2 - x := by omega
    simp_rw [Nat.sub_zero, hsub1, hsub2]
    rw [show k + 4 - 1 = k + 3 by omega]
    have hfib : fibPolyVQ (k + 4) * vVar ^ (k + 4) =
        vVar * (fibPolyVQ (k + 3) * vVar ^ (k + 3)) +
          qVar * vVar ^ 2 * (fibPolyVQ (k + 2) * vVar ^ (k + 2)) := by
      rw [fibPolyVQ_add_two (k + 2)]
      ring
    have hsum : ∑ x ∈ Finset.range k, qVar ^ c (k + 2 - x) * vVar ^ (x + 2) * fibPolyVQ (x + 2) =
        vVar * ∑ x ∈ Finset.range k, qVar ^ c (k + 2 - x) * vVar ^ (x + 1) * fibPolyVQ (x + 1) +
          qVar * vVar ^ 2 *
            ∑ x ∈ Finset.range k, qVar ^ c (k + 2 - x) * vVar ^ x * fibPolyVQ x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [fibPolyVQ_add_two x]
      ring
    rw [hfib, show ∀ x, x + 1 + 1 = x + 2 from fun _ ↦ rfl, hsum]
    ring

/-- Repaired recurrence for `G_n^{A₁}(v, q)` valid for all `3 ≤ n`. -/
theorem gfA1_recurrence {n : ℕ} (hn : 3 ≤ n) :
    gfA1 n = qVar ^ 3 + vVar * gfA1 (n - 1) + qVar * vVar ^ 2 * gfA1 (n - 2) :=
  gf_recurrence_core (fun _ ↦ 3) gfA1 gfA1_eq hn

/-- Repaired recurrence for `G_n^{A₂}(v, q)` valid for all `3 ≤ n`. -/
theorem gfA2_recurrence {n : ℕ} (hn : 3 ≤ n) :
    gfA2 n = qVar ^ 2 + vVar * gfA2 (n - 1) + qVar * vVar ^ 2 * gfA2 (n - 2) :=
  gf_recurrence_core (fun _ ↦ 2) gfA2 gfA2_eq hn

/-- Repaired recurrence for `G_n^{B₁}(v, q)` valid for all `3 ≤ n`. -/
theorem gfB1_recurrence {n : ℕ} (hn : 3 ≤ n) :
    gfB1 n = qVar ^ n.choose 2 + vVar * gfB1 (n - 1) + qVar * vVar ^ 2 * gfB1 (n - 2) :=
  gf_recurrence_core (fun d ↦ d.choose 2) gfB1 gfB1_eq hn

/-- Repaired recurrence for `G_n^{B₂}(v, q)` valid for all `3 ≤ n`. -/
theorem gfB2_recurrence {n : ℕ} (hn : 3 ≤ n) :
    gfB2 n = qVar ^ (n - 1) + vVar * gfB2 (n - 1) + qVar * vVar ^ 2 * gfB2 (n - 2) :=
  gf_recurrence_core (fun d ↦ d - 1) gfB2 gfB2_eq hn

end Recurrences

/-! ### 5. Repaired addition formulas -/

section AdditionFormulas

private lemma gf_add_core (c : ℕ → ℕ) (G : ℕ → MvPolynomial (Fin 2) ℤ)
    (hG : ∀ k, G k = fibPolyVQ k * vVar ^ k +
      ∑ j ∈ Finset.range (k - 2), qVar ^ c (k - j) * vVar ^ j * fibPolyVQ j)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    G (m + n) =
      vVar ^ n * G m * fibPolyVQ n +
        vVar ^ (n + 1) * qVar * G (m - 1) * fibPolyVQ (n - 1) +
        ∑ i ∈ Finset.range n, qVar ^ c (m + n - i) * vVar ^ i * fibPolyVQ i := by
  rw [hG (m + n), show m + n - 2 = n + (m - 2) by omega, Finset.sum_range_add]
  have hfib : fibPolyVQ (m + n) * vVar ^ (m + n) =
      vVar ^ n * (fibPolyVQ m * vVar ^ m) * fibPolyVQ n +
        vVar ^ (n + 1) * qVar * (fibPolyVQ (m - 1) * vVar ^ (m - 1)) * fibPolyVQ (n - 1) := by
    have hm1 : vVar ^ m = vVar ^ (m - 1) * vVar := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [fibPolyVQ_add (by omega) (by omega), pow_add, hm1]
    ring
  have htail :
      ∑ j ∈ Finset.range (m - 2),
          qVar ^ c (m + n - (n + j)) * vVar ^ (n + j) * fibPolyVQ (n + j) =
        vVar ^ n * (∑ j ∈ Finset.range (m - 2), qVar ^ c (m - j) * vVar ^ j * fibPolyVQ j) *
            fibPolyVQ n +
          vVar ^ (n + 1) * qVar *
            (∑ j ∈ Finset.range (m - 1 - 2), qVar ^ c (m - 1 - j) * vVar ^ j * fibPolyVQ j) *
            fibPolyVQ (n - 1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
    cases a with
    | zero => simp
    | succ r =>
      have hsub1 : r + 1 + 2 - 2 = r + 1 := by omega
      have hsub2 : r + 1 + 2 - 1 - 2 = r := by omega
      rw [hsub1, hsub2, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.sub_zero, pow_zero, fibPolyVQ_zero, mul_one]
      have hstep : ∑ x ∈ Finset.range r,
          qVar ^ c (r + 1 + 2 + n - (n + (x + 1))) * vVar ^ (n + (x + 1)) *
            fibPolyVQ (n + (x + 1)) =
          vVar ^ n * (∑ x ∈ Finset.range r,
              qVar ^ c (r + 1 + 2 - (x + 1)) * vVar ^ (x + 1) * fibPolyVQ (x + 1)) *
              fibPolyVQ n +
            vVar ^ (n + 1) * qVar *
              (∑ x ∈ Finset.range r,
                qVar ^ c (r + 1 + 2 - 1 - x) * vVar ^ x * fibPolyVQ x) *
              fibPolyVQ (n - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show r + 1 + 2 + n - (n + (x + 1)) = r + 1 + 2 - (x + 1) by omega,
          show r + 1 + 2 - 1 - x = r + 1 + 2 - (x + 1) by omega,
          show n + (x + 1) = (x + 1) + n by omega,
          fibPolyVQ_add (by omega : 1 ≤ x + 1) (by omega),
          show x + 1 - 1 = x by omega, pow_add, pow_add, pow_succ]
        ring
      rw [hstep, show r + 1 + 2 + n - n = r + 1 + 2 by omega]
      ring
  rw [hG m, hG (m - 1), hfib, htail]
  ring

private lemma sum_range_split_two {n : ℕ} (hn : 2 ≤ n) (f : ℕ → MvPolynomial (Fin 2) ℤ) :
    ∑ i ∈ Finset.range n, f i =
      (∑ i ∈ Finset.range (n - 2), f i) + f (n - 2) + f (n - 1) := by
  have hn' : n = (n - 2) + 1 + 1 := by omega
  conv_lhs => rw [hn', Finset.sum_range_succ, Finset.sum_range_succ]
  rw [show n - 2 + 1 = n - 1 by omega]

/-- Repaired addition formula for `G_{m+n}^{A₁}(v, q)` valid for `2 ≤ m, n`. -/
theorem gfA1_add {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    gfA1 (m + n) =
      vVar ^ n * gfA1 m * fibPolyVQ n +
        vVar ^ (n + 1) * qVar * gfA1 (m - 1) * fibPolyVQ (n - 1) +
        vVar ^ (n - 1) * qVar ^ 3 * fibPolyVQ (n - 1) +
        vVar ^ (n - 2) * qVar ^ 3 * fibPolyVQ (n - 2) +
        gfA1 n - vVar ^ n * fibPolyVQ n := by
  rw [gf_add_core (fun _ ↦ 3) gfA1 gfA1_eq hm hn, sum_range_split_two hn, gfA1_eq n]
  ring

/-- Repaired addition formula for `G_{m+n}^{A₂}(v, q)` valid for `2 ≤ m, n`. -/
theorem gfA2_add {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    gfA2 (m + n) =
      vVar ^ n * gfA2 m * fibPolyVQ n +
        vVar ^ (n + 1) * qVar * gfA2 (m - 1) * fibPolyVQ (n - 1) +
        vVar ^ (n - 1) * qVar ^ 2 * fibPolyVQ (n - 1) +
        vVar ^ (n - 2) * qVar ^ 2 * fibPolyVQ (n - 2) +
        gfA2 n - vVar ^ n * fibPolyVQ n := by
  rw [gf_add_core (fun _ ↦ 2) gfA2 gfA2_eq hm hn, sum_range_split_two hn, gfA2_eq n]
  ring

private lemma choose_two_add (m d : ℕ) :
    (m + d).choose 2 = m.choose 2 + d.choose 2 + d * m := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ (m + k) 1, Nat.choose_one_right, ih,
      Nat.choose_succ_succ k 1, Nat.choose_one_right]
    ring

/-- Repaired addition formula for `G_{m+n}^{B₁}(v, q)` valid for `2 ≤ m, n`. -/
theorem gfB1_add {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    gfB1 (m + n) =
      vVar ^ n * gfB1 m * fibPolyVQ n +
        vVar ^ (n + 1) * qVar * gfB1 (m - 1) * fibPolyVQ (n - 1) +
        qVar ^ m.choose 2 *
          ∑ i ∈ Finset.range n,
            vVar ^ i * fibPolyVQ i * qVar ^ ((n - i).choose 2 + (n - i) * m) := by
  rw [gf_add_core (fun d ↦ d.choose 2) gfB1 gfB1_eq hm hn, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  rw [show m + n - i = m + (n - i) by omega, choose_two_add, pow_add]
  ring

/-- Repaired addition formula for `G_{m+n}^{B₁}(v, q)` summing over `Finset.Icc 0 (n - 1)`. -/
theorem gfB1_add_Icc {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    gfB1 (m + n) =
      vVar ^ n * gfB1 m * fibPolyVQ n +
        vVar ^ (n + 1) * qVar * gfB1 (m - 1) * fibPolyVQ (n - 1) +
        qVar ^ m.choose 2 *
          ∑ i ∈ Finset.Icc 0 (n - 1),
            vVar ^ i * fibPolyVQ i * qVar ^ ((n - i).choose 2 + (n - i) * m) := by
  have hIcc : Finset.range n = Finset.Icc 0 (n - 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [gfB1_add hm hn, hIcc]

/-- Repaired addition formula for `G_{m+n}^{B₂}(v, q)` valid for `2 ≤ m, n`. -/
theorem gfB2_add {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    gfB2 (m + n) =
      vVar ^ n * gfB2 m * fibPolyVQ n +
        qVar * vVar ^ (n + 1) * gfB2 (m - 1) * fibPolyVQ (n - 1) +
        qVar ^ m * vVar ^ (n - 1) * fibPolyVQ (n - 1) +
        qVar ^ (m + 1) * vVar ^ (n - 2) * fibPolyVQ (n - 2) +
        qVar ^ m * (gfB2 n - vVar ^ n * fibPolyVQ n) := by
  rw [gf_add_core (fun d ↦ d - 1) gfB2 gfB2_eq hm hn, sum_range_split_two hn, gfB2_eq n]
  have hsum : ∑ i ∈ Finset.range (n - 2),
      qVar ^ (m + n - i - 1) * vVar ^ i * fibPolyVQ i =
      qVar ^ m * ∑ i ∈ Finset.range (n - 2), qVar ^ (n - i - 1) * vVar ^ i * fibPolyVQ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < n - 2 := Finset.mem_range.mp hi
    rw [show m + n - i - 1 = m + (n - i - 1) by omega, pow_add]
    ring
  rw [hsum, show m + n - (n - 2) - 1 = m + 1 by omega, show m + n - (n - 1) - 1 = m by omega]
  ring

end AdditionFormulas

end Papers.arxiv_2203_11416
