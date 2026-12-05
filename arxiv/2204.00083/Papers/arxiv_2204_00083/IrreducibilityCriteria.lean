module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiong Zhang, "Irreducibility of
   Chebyshev-Lissajous polynomials", arXiv:2204.00083 (v1), https://arxiv.org/abs/2204.00083.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2204_00083.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Order.Interval.Finset.Nat
import Papers.arxiv_2204_00083.CoprimeIrreducibility
import Papers.arxiv_2204_00083.Factorization

/-!
# Irreducibility Criteria for Chebyshev-Lissajous Polynomials

This module establishes the complete necessary and sufficient irreducibility criteria over `ℝ` and
`ℂ` for both non-degenerate Chebyshev-Lissajous polynomials
$T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta$ and degenerate
Chebyshev-Lissajous polynomials $T_n(x) \mp T_m(y)$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_00083.not_irreducible_chebyshevLissajous_diag` and
  `Papers.arxiv_2204_00083.not_irreducible_chebyshevLissajousComplex_diag`: diagonal
  Chebyshev-Lissajous polynomials with $n > 1$ are reducible over `ℝ` and `ℂ`.
* `Papers.arxiv_2204_00083.not_irreducible_chebyshevLissajous_of_one_lt_gcd` and
  `Papers.arxiv_2204_00083.not_irreducible_chebyshevLissajousComplex_of_one_lt_gcd`: reducibility
  over `ℝ` and `ℂ` whenever $\gcd(m, n) > 1$ and $n > 0$.
* `Papers.arxiv_2204_00083.coprime_of_irreducible_chebyshevLissajous` and
  `Papers.arxiv_2204_00083.coprime_of_irreducible_chebyshevLissajousComplex`: irreducibility of
  `chebyshevLissajous n m δ` (over `ℝ` or `ℂ`) for positive `m, n` implies `m.Coprime n`.
* `Papers.arxiv_2204_00083.sin_ne_zero_of_irreducible_chebyshevLissajous` and
  `Papers.arxiv_2204_00083.sin_ne_zero_of_irreducible_chebyshevLissajousComplex`: irreducibility
  for $n > 0$ implies $\sin\delta \neq 0$.
* `Papers.arxiv_2204_00083.irreducible_chebyshevLissajous_iff_coprime`,
  `Papers.arxiv_2204_00083.irreducible_chebyshevLissajousComplex_iff_coprime`,
  `Papers.arxiv_2204_00083.irreducible_chebyshevLissajous_iff`, and
  `Papers.arxiv_2204_00083.irreducible_chebyshevLissajousComplex_iff`: complete real and complex
  irreducibility characterizations of `chebyshevLissajous n m δ`.
* `Papers.arxiv_2204_00083.irreducible_T_sub_T_real_iff`,
  `Papers.arxiv_2204_00083.irreducible_T_add_T_real_iff`,
  `Papers.arxiv_2204_00083.irreducible_T_sub_T_complex_iff`,
  `Papers.arxiv_2204_00083.irreducible_T_add_T_complex_iff`,
  `Papers.arxiv_2204_00083.degenerate_chebyshevLissajous_irreducible_real_iff`, and
  `Papers.arxiv_2204_00083.degenerate_chebyshevLissajous_irreducible_complex_iff`: complete real
  and complex irreducibility criteria for $T_n(x) - T_m(y)$ ($\gcd(m, n) = 1$) and $T_n(x) + T_m(y)$
  ($\gcd(m, n) \le 2$).
* `Papers.arxiv_2204_00083.irreducible_chebyshevLissajous_two_three`,
  `Papers.arxiv_2204_00083.irreducible_chebyshevLissajousComplex_two_three`,
  `Papers.arxiv_2204_00083.not_irreducible_chebyshevLissajous_four_six`,
  `Papers.arxiv_2204_00083.not_irreducible_chebyshevLissajousComplex_four_six`,
  `Papers.arxiv_2204_00083.irreducible_T_two_add_T_six_complex`, and
  `Papers.arxiv_2204_00083.not_irreducible_T_two_sub_T_six_real`: concrete intended-domain
  benchmark checks at non-orthogonal and degenerate parameters.

## Source correspondence

* Hanxiong Zhang, *Irreducibility of Chebyshev-Lissajous polynomials*, `arXiv:2204.00083v1`:
  * Section 1 (, lines 121–124) ->
    `irreducible_chebyshevLissajous_iff_coprime`,
    `irreducible_chebyshevLissajousComplex_iff_coprime`,
    `irreducible_chebyshevLissajous_iff`,
    `irreducible_chebyshevLissajousComplex_iff`.
  * Section 6 (lines 315–329) ->
    `not_irreducible_chebyshevLissajous_diag`,
    `not_irreducible_chebyshevLissajousComplex_diag`,
    `not_irreducible_chebyshevLissajous_of_one_lt_gcd`,
    `not_irreducible_chebyshevLissajousComplex_of_one_lt_gcd`,
    `coprime_of_irreducible_chebyshevLissajous`,
    `coprime_of_irreducible_chebyshevLissajousComplex`,
    `sin_ne_zero_of_irreducible_chebyshevLissajous`,
    `sin_ne_zero_of_irreducible_chebyshevLissajousComplex`.
  * Section 8 (lines 344–375) ->
    `irreducible_T_sub_T_real_iff`, `irreducible_T_add_T_real_iff`,
    `irreducible_T_sub_T_complex_iff`, `irreducible_T_add_T_complex_iff`,
    `degenerate_chebyshevLissajous_irreducible_real_iff`,
    `degenerate_chebyshevLissajous_irreducible_complex_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00083

/-! ### Univariate specialization at $y = 0$ and non-unit criteria -/

private noncomputable def evalSecondZero (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X, 0]

private theorem evalSecondZero_C {K : Type*} [CommSemiring K] (c : K) :
    evalSecondZero K (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalSecondZero]

private theorem evalSecondZero_aeval_X_zero {K : Type*} [CommSemiring K] (f : Polynomial K) :
    evalSecondZero K (f.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) = f := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | monomial k a =>
    simp only [evalSecondZero, Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.algebraMap_eq,
      Polynomial.C_mul_X_pow_eq_monomial]

private theorem evalSecondZero_aeval_X_one {K : Type*} [CommSemiring K] (f : Polynomial K) :
    evalSecondZero K (f.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) =
      Polynomial.C (f.eval 0) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | monomial k a =>
    simp only [evalSecondZero, Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul,
      map_pow, map_zero, AlgHom.commutes, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero, Polynomial.algebraMap_eq]

private theorem evalSecondZero_map_ofReal (P : MvPolynomial (Fin 2) ℝ) :
    evalSecondZero ℂ (MvPolynomial.map Complex.ofRealHom P) =
      Polynomial.map Complex.ofRealHom (evalSecondZero ℝ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [evalSecondZero]
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, Polynomial.map_add, ih₁, ih₂]
  | mul_X P i ih =>
    have hX :
        evalSecondZero ℂ (MvPolynomial.X i) =
          Polynomial.map Complex.ofRealHom (evalSecondZero ℝ (MvPolynomial.X i)) := by
      fin_cases i <;> simp [evalSecondZero]
    rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, Polynomial.map_mul, ih, hX]

private theorem not_isUnit_of_natDegree_evalSecondZero_pos {K : Type*} [Field K]
    {P : MvPolynomial (Fin 2) K} (hd : 0 < (evalSecondZero K P).natDegree) : ¬ IsUnit P := by
  intro hu
  have h0 : (evalSecondZero K P).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (hu.map (evalSecondZero K).toRingHom)
  exact hd.ne' h0

private theorem not_irreducible_of_mul_real {F A B : MvPolynomial (Fin 2) ℝ} (hF : F = A * B)
    (hA : 0 < (evalSecondZero ℝ A).natDegree) (hB : 0 < (evalSecondZero ℝ B).natDegree) :
    ¬ Irreducible F := by
  intro hirr
  rcases hirr.isUnit_or_isUnit hF with huA | huB
  · exact not_isUnit_of_natDegree_evalSecondZero_pos hA huA
  · exact not_isUnit_of_natDegree_evalSecondZero_pos hB huB

private theorem not_irreducible_map_ofReal_of_mul {F A B : MvPolynomial (Fin 2) ℝ}
    (hF : F = A * B) (hA : 0 < (evalSecondZero ℝ A).natDegree)
    (hB : 0 < (evalSecondZero ℝ B).natDegree) :
    ¬ Irreducible (MvPolynomial.map Complex.ofRealHom F) := by
  intro hirr
  have hmul :
      MvPolynomial.map Complex.ofRealHom F =
        MvPolynomial.map Complex.ofRealHom A * MvPolynomial.map Complex.ofRealHom B := by
    rw [hF, map_mul]
  have hAℂ : 0 < (evalSecondZero ℂ (MvPolynomial.map Complex.ofRealHom A)).natDegree := by
    rwa [evalSecondZero_map_ofReal,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hBℂ : 0 < (evalSecondZero ℂ (MvPolynomial.map Complex.ofRealHom B)).natDegree := by
    rwa [evalSecondZero_map_ofReal,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
  rcases hirr.isUnit_or_isUnit hmul with huA | huB
  · exact not_isUnit_of_natDegree_evalSecondZero_pos hAℂ huA
  · exact not_isUnit_of_natDegree_evalSecondZero_pos hBℂ huB

private theorem natDegree_evalSecondZero_T_sub_T {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (evalSecondZero ℝ
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
          (Polynomial.Chebyshev.T ℝ m).aeval
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))).natDegree = n := by
  rw [map_sub, evalSecondZero_aeval_X_zero, evalSecondZero_aeval_X_one]
  have hdegT : (Polynomial.Chebyshev.T ℝ n).natDegree = n := by simp
  have hlt :
      (Polynomial.C ((Polynomial.Chebyshev.T ℝ m).eval 0)).natDegree <
        (Polynomial.Chebyshev.T ℝ n).natDegree := by
    rwa [Polynomial.natDegree_C, hdegT]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdegT]

private theorem natDegree_evalSecondZero_T_add_T {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (evalSecondZero ℝ
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
          (Polynomial.Chebyshev.T ℝ m).aeval
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))).natDegree = n := by
  rw [map_add, evalSecondZero_aeval_X_zero, evalSecondZero_aeval_X_one]
  have hdegT : (Polynomial.Chebyshev.T ℝ n).natDegree = n := by simp
  have hlt :
      (Polynomial.C ((Polynomial.Chebyshev.T ℝ m).eval 0)).natDegree <
        (Polynomial.Chebyshev.T ℝ n).natDegree := by
    rwa [Polynomial.natDegree_C, hdegT]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdegT]

private theorem natDegree_evalSecondZero_chebyshevLissajous {n : ℕ} (hn : 0 < n) (m : ℕ)
    (δ : ℝ) :
    (evalSecondZero ℝ (chebyshevLissajous n m δ)).natDegree = 2 * n := by
  set T : Polynomial ℝ := Polynomial.Chebyshev.T ℝ n
  set c : ℝ := (Polynomial.Chebyshev.T ℝ m).eval 0
  have hdegT : T.natDegree = n := by simp [T]
  have heq :
      evalSecondZero ℝ (chebyshevLissajous n m δ) =
        T ^ 2 + (-Polynomial.C (2 * Real.cos δ * c) * T +
          Polynomial.C (c ^ 2 - Real.sin δ ^ 2)) := by
    rw [chebyshevLissajous_def]
    simp only [map_sub, map_add, map_mul, map_pow, evalSecondZero_C,
      evalSecondZero_aeval_X_zero, evalSecondZero_aeval_X_one, T, c]
    ring
  have hdeg_sq : (T ^ 2).natDegree = 2 * n := by
    rw [Polynomial.natDegree_pow, hdegT]
  have hdeg_low :
      (-Polynomial.C (2 * Real.cos δ * c) * T +
          Polynomial.C (c ^ 2 - Real.sin δ ^ 2)).natDegree ≤ n := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [neg_mul, Polynomial.natDegree_neg]
      exact (Polynomial.natDegree_C_mul_le _ _).trans hdegT.le
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le n
  have hn_lt : n < 2 * n := by
    rw [two_mul]
    exact Nat.lt_add_of_pos_right hn
  have hlt :
      (-Polynomial.C (2 * Real.cos δ * c) * T +
          Polynomial.C (c ^ 2 - Real.sin δ ^ 2)).natDegree < (T ^ 2).natDegree := by
    rw [hdeg_sq]
    exact hdeg_low.trans_lt hn_lt
  rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg_sq]

/-! ### Section 6: Diagonal reducibility, necessary conditions, and full Conjecture 2 -/

private theorem exists_mul_chebyshevLissajous_of_one_lt_gcd {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hgcd : 1 < Nat.gcd m n) (δ : ℝ) :
    ∃ A B : MvPolynomial (Fin 2) ℝ,
      chebyshevLissajous n m δ = A * B ∧
        0 < (evalSecondZero ℝ A).natDegree ∧
        0 < (evalSecondZero ℝ B).natDegree := by
  let d : ℕ := Nat.gcd m n
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  have hd_pos : 0 < d := zero_lt_one.trans hgcd
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hn'_pos : 0 < n' :=
    Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hn_eq, h0, mul_zero])
  have h2n'_pos : 0 < 2 * n' := Nat.mul_pos two_pos hn'_pos
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.aeval
      ![(Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0),
        (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)]
  have hfac := congrArg φ (chebyshevLissajous_diag_eq_prod_ellipseFactor hd_pos δ)
  have hlhs : φ (chebyshevLissajous d d δ) = chebyshevLissajous n m δ := by
    dsimp [φ]
    rw [aeval_T_chebyshevLissajous, hn_eq, hm_eq]
  have hrhs :
      φ (MvPolynomial.C (4 ^ (d - 1) : ℝ) *
            ∏ k ∈ Finset.Icc 1 d, ellipseFactor ((δ + 2 * k * Real.pi) / d)) =
        MvPolynomial.C (4 ^ (d - 1) : ℝ) *
          ∏ k ∈ Finset.Icc 1 d, chebyshevLissajous n' m' ((δ + 2 * k * Real.pi) / d) := by
    rw [map_mul, map_prod]
    dsimp [φ]
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun k _hk ↦ ?_
    exact aeval_T_ellipseFactor n' m' _
  have hIcc : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 d := by simp
  let g : ℕ → MvPolynomial (Fin 2) ℝ :=
    fun k ↦ chebyshevLissajous n' m' ((δ + 2 * k * Real.pi) / d)
  let A : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (4 ^ (d - 1) : ℝ) * g 1
  let B : MvPolynomial (Fin 2) ℝ := ∏ k ∈ Finset.Icc 2 d, g k
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [hlhs, hrhs] at hfac
    change chebyshevLissajous n m δ =
      MvPolynomial.C (4 ^ (d - 1) : ℝ) * (∏ k ∈ Finset.Icc 1 d, g k) at hfac
    rw [hfac, hIcc, Finset.prod_insert h1_not_mem, ← mul_assoc]
  · have hA_eval : evalSecondZero ℝ A = Polynomial.C (4 ^ (d - 1) : ℝ) * evalSecondZero ℝ (g 1) :=
      by simp only [A, map_mul, evalSecondZero_C]
    rw [hA_eval, Polynomial.natDegree_C_mul (by positivity),
      natDegree_evalSecondZero_chebyshevLissajous hn'_pos]
    exact h2n'_pos
  · have hB_eval :
        evalSecondZero ℝ B = ∏ k ∈ Finset.Icc 2 d, evalSecondZero ℝ (g k) :=
      map_prod (evalSecondZero ℝ) g (Finset.Icc 2 d)
    have hgk_deg (k : ℕ) : (evalSecondZero ℝ (g k)).natDegree = 2 * n' :=
      natDegree_evalSecondZero_chebyshevLissajous hn'_pos m' _
    have hgk_ne : ∀ k ∈ Finset.Icc 2 d, evalSecondZero ℝ (g k) ≠ 0 := fun k _hk ↦
      Polynomial.ne_zero_of_natDegree_gt (by rw [hgk_deg k]; exact h2n'_pos)
    have h2_mem : (2 : ℕ) ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨le_rfl, hgcd⟩
    rw [hB_eval, Polynomial.natDegree_prod _ _ hgk_ne]
    have hle :
        (evalSecondZero ℝ (g 2)).natDegree ≤
          ∑ k ∈ Finset.Icc 2 d, (evalSecondZero ℝ (g k)).natDegree :=
      Finset.single_le_sum (f := fun k ↦ (evalSecondZero ℝ (g k)).natDegree)
        (fun _ _ ↦ Nat.zero_le _) h2_mem
    rw [hgk_deg 2] at hle
    exact h2n'_pos.trans_le hle

/-- For any integer $n > 1$ and real phase $\delta$, the diagonal Chebyshev-Lissajous polynomial
`chebyshevLissajous n n δ` is reducible over `ℝ`. -/
theorem not_irreducible_chebyshevLissajous_diag {n : ℕ} (hn : 1 < n) (δ : ℝ) :
    ¬ Irreducible (chebyshevLissajous n n δ) := by
  obtain ⟨A, B, hF, hA, hB⟩ :=
    exists_mul_chebyshevLissajous_of_one_lt_gcd (zero_lt_one.trans hn) n
      (by rwa [Nat.gcd_self]) δ
  exact not_irreducible_of_mul_real hF hA hB

/-- For any integer $n > 1$ and real phase $\delta$, the diagonal Chebyshev-Lissajous polynomial
`chebyshevLissajousComplex n n δ` is reducible over `ℂ`. -/
theorem not_irreducible_chebyshevLissajousComplex_diag {n : ℕ} (hn : 1 < n) (δ : ℝ) :
    ¬ Irreducible (chebyshevLissajousComplex n n δ) := by
  obtain ⟨A, B, hF, hA, hB⟩ :=
    exists_mul_chebyshevLissajous_of_one_lt_gcd (zero_lt_one.trans hn) n
      (by rwa [Nat.gcd_self]) δ
  rw [← map_ofReal_chebyshevLissajous]
  exact not_irreducible_map_ofReal_of_mul hF hA hB

/-- Whenever $n > 0$ and $\gcd(m, n) > 1$, the Chebyshev-Lissajous polynomial
`chebyshevLissajous n m δ` is reducible over `ℝ`. -/
theorem not_irreducible_chebyshevLissajous_of_one_lt_gcd {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hgcd : 1 < Nat.gcd m n) (δ : ℝ) :
    ¬ Irreducible (chebyshevLissajous n m δ) := by
  obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_chebyshevLissajous_of_one_lt_gcd hn m hgcd δ
  exact not_irreducible_of_mul_real hF hA hB

/-- Whenever $n > 0$ and $\gcd(m, n) > 1$, the Chebyshev-Lissajous polynomial
`chebyshevLissajousComplex n m δ` is reducible over `ℂ`. -/
theorem not_irreducible_chebyshevLissajousComplex_of_one_lt_gcd {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hgcd : 1 < Nat.gcd m n) (δ : ℝ) :
    ¬ Irreducible (chebyshevLissajousComplex n m δ) := by
  obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_chebyshevLissajous_of_one_lt_gcd hn m hgcd δ
  rw [← map_ofReal_chebyshevLissajous]
  exact not_irreducible_map_ofReal_of_mul hF hA hB

/-- If `chebyshevLissajous n m δ` is irreducible over `ℝ` for positive integers `m` and `n`, then
`m` and `n` are coprime. -/
theorem coprime_of_irreducible_chebyshevLissajous {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {δ : ℝ}
    (hirr : Irreducible (chebyshevLissajous n m δ)) :
    m.Coprime n := by
  have hpos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have hle : Nat.gcd m n ≤ 1 :=
    not_lt.mp fun hgt ↦ not_irreducible_chebyshevLissajous_of_one_lt_gcd hn m hgt δ hirr
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.le_antisymm hle hpos)

/-- If `chebyshevLissajousComplex n m δ` is irreducible over `ℂ` for positive integers `m` and `n`,
then `m` and `n` are coprime. -/
theorem coprime_of_irreducible_chebyshevLissajousComplex {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ : ℝ} (hirr : Irreducible (chebyshevLissajousComplex n m δ)) :
    m.Coprime n := by
  have hpos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have hle : Nat.gcd m n ≤ 1 :=
    not_lt.mp fun hgt ↦ not_irreducible_chebyshevLissajousComplex_of_one_lt_gcd hn m hgt δ hirr
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.le_antisymm hle hpos)

private theorem exists_mul_chebyshevLissajous_of_sin_eq_zero {n : ℕ} (hn : 0 < n) (m : ℕ) {δ : ℝ}
    (hsin : Real.sin δ = 0) :
    ∃ A B : MvPolynomial (Fin 2) ℝ,
      chebyshevLissajous n m δ = A * B ∧
        0 < (evalSecondZero ℝ A).natDegree ∧
        0 < (evalSecondZero ℝ B).natDegree := by
  have hcos_sq : Real.cos δ ^ 2 = 1 := by
    linear_combination Real.cos_sq_add_sin_sq δ - Real.sin δ * hsin
  rcases sq_eq_one_iff.mp hcos_sq with hcos | hcos
  · let A : MvPolynomial (Fin 2) ℝ :=
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) -
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)
    have hdeg : 0 < (evalSecondZero ℝ A).natDegree := by
      rw [natDegree_evalSecondZero_T_sub_T hn]
      exact hn
    refine ⟨A, A, ?_, hdeg, hdeg⟩
    rw [chebyshevLissajous_def, hcos, hsin]
    simp only [mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero,
      sub_zero, map_ofNat, A]
    ring
  · let A : MvPolynomial (Fin 2) ℝ :=
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0) +
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1)
    have hdeg : 0 < (evalSecondZero ℝ A).natDegree := by
      rw [natDegree_evalSecondZero_T_add_T hn]
      exact hn
    refine ⟨A, A, ?_, hdeg, hdeg⟩
    rw [chebyshevLissajous_def, hcos, hsin]
    simp only [mul_neg, mul_one, map_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, map_zero, sub_zero, map_ofNat, A]
    ring

/-- If `chebyshevLissajous n m δ` is irreducible over `ℝ` and $n > 0$, then $\sin\delta \neq 0$. -/
theorem sin_ne_zero_of_irreducible_chebyshevLissajous {n m : ℕ} (hn : 0 < n) {δ : ℝ}
    (hirr : Irreducible (chebyshevLissajous n m δ)) :
    Real.sin δ ≠ 0 := by
  intro hsin
  obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_chebyshevLissajous_of_sin_eq_zero hn m hsin
  exact not_irreducible_of_mul_real hF hA hB hirr

/-- If `chebyshevLissajousComplex n m δ` is irreducible over `ℂ` and $n > 0$, then
$\sin\delta \neq 0$. -/
theorem sin_ne_zero_of_irreducible_chebyshevLissajousComplex {n m : ℕ} (hn : 0 < n) {δ : ℝ}
    (hirr : Irreducible (chebyshevLissajousComplex n m δ)) :
    Real.sin δ ≠ 0 := by
  intro hsin
  obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_chebyshevLissajous_of_sin_eq_zero hn m hsin
  rw [← map_ofReal_chebyshevLissajous] at hirr
  exact not_irreducible_map_ofReal_of_mul hF hA hB hirr

/-- For positive integers `m` and `n` and a real phase `δ` with $\sin\delta \neq 0$,
`chebyshevLissajous n m δ` is irreducible over `ℝ` if and only if `m` and `n` are coprime. -/
theorem irreducible_chebyshevLissajous_iff_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {δ : ℝ}
    (hsin : Real.sin δ ≠ 0) :
    Irreducible (chebyshevLissajous n m δ) ↔ m.Coprime n :=
  ⟨coprime_of_irreducible_chebyshevLissajous hm hn,
    fun hcop ↦ irreducible_chebyshevLissajous_of_coprime hm hn hcop hsin⟩

/-- For positive integers `m` and `n` and a real phase `δ` with $\sin\delta \neq 0$,
`chebyshevLissajousComplex n m δ` is irreducible over `ℂ` if and only if `m` and `n` are coprime. -/
theorem irreducible_chebyshevLissajousComplex_iff_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    Irreducible (chebyshevLissajousComplex n m δ) ↔ m.Coprime n :=
  ⟨coprime_of_irreducible_chebyshevLissajousComplex hm hn,
    fun hcop ↦ irreducible_chebyshevLissajousComplex_of_coprime hm hn hcop hsin⟩

/-- Unconditional irreducibility characterization over `ℝ`: for positive integers `m` and `n` and
any real phase `δ`, `chebyshevLissajous n m δ` is irreducible over `ℝ` if and only if `m` and `n`
are coprime and $\sin\delta \neq 0$. -/
theorem irreducible_chebyshevLissajous_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (δ : ℝ) :
    Irreducible (chebyshevLissajous n m δ) ↔ m.Coprime n ∧ Real.sin δ ≠ 0 :=
  ⟨fun hirr ↦
      ⟨coprime_of_irreducible_chebyshevLissajous hm hn hirr,
        sin_ne_zero_of_irreducible_chebyshevLissajous hn hirr⟩,
    fun ⟨hcop, hsin⟩ ↦ irreducible_chebyshevLissajous_of_coprime hm hn hcop hsin⟩

/-- Unconditional irreducibility characterization over `ℂ`: for positive integers `m` and `n` and
any real phase `δ`, `chebyshevLissajousComplex n m δ` is irreducible over `ℂ` if and only if `m`
and `n` are coprime and $\sin\delta \neq 0$. -/
theorem irreducible_chebyshevLissajousComplex_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (δ : ℝ) :
    Irreducible (chebyshevLissajousComplex n m δ) ↔ m.Coprime n ∧ Real.sin δ ≠ 0 :=
  ⟨fun hirr ↦
      ⟨coprime_of_irreducible_chebyshevLissajousComplex hm hn hirr,
        sin_ne_zero_of_irreducible_chebyshevLissajousComplex hn hirr⟩,
    fun ⟨hcop, hsin⟩ ↦ irreducible_chebyshevLissajousComplex_of_coprime hm hn hcop hsin⟩

/-! ### Section 8: Irreducibility criteria for degenerate Chebyshev-Lissajous polynomials -/

private theorem sub_dvd_pow_sub_pow {R : Type*} [CommRing R] (u v : R) (k : ℕ) :
    ∃ q : R, u ^ k - v ^ k = (u - v) * q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * v + u ^ k, ?_⟩
    linear_combination v * hq

private theorem sub_dvd_aeval_sub_aeval (P : Polynomial ℝ) (u v : MvPolynomial (Fin 2) ℝ) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, P.aeval u - P.aeval v = (u - v) * Q := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Qp, hQp⟩ := ihp
    obtain ⟨Qq, hQq⟩ := ihq
    refine ⟨Qp + Qq, ?_⟩
    simp only [map_add]
    linear_combination hQp + hQq
  | monomial k a =>
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow u v k
    refine ⟨MvPolynomial.C a * q, ?_⟩
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    linear_combination MvPolynomial.C a * hq

private theorem aeval_T_mul {R : Type*} [CommRing R] (d k : ℕ) (x : MvPolynomial (Fin 2) R) :
    (Polynomial.Chebyshev.T R (d * k : ℕ)).aeval x =
      (Polynomial.Chebyshev.T R d).aeval ((Polynomial.Chebyshev.T R k).aeval x) := by
  rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T,
    Nat.cast_mul, Polynomial.Chebyshev.T_mul, Polynomial.eval_comp]

private theorem map_ofReal_eval_T_X (k : ℤ) (i : Fin 2) :
    MvPolynomial.map Complex.ofRealHom
        ((Polynomial.Chebyshev.T (MvPolynomial (Fin 2) ℝ) k).eval (MvPolynomial.X i)) =
      (Polynomial.Chebyshev.T (MvPolynomial (Fin 2) ℂ) k).eval (MvPolynomial.X i) := by
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp
  | add_two k ih1 ih2 => simp [Polynomial.Chebyshev.T_add_two, ih1, ih2]
  | neg k ih => simp [ih]

private theorem map_ofReal_aeval_T_X (k : ℕ) (i : Fin 2) :
    MvPolynomial.map Complex.ofRealHom
        ((Polynomial.Chebyshev.T ℝ k).aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ)) =
      (Polynomial.Chebyshev.T ℂ k).aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) := by
  rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T, map_ofReal_eval_T_X]

private theorem exists_mul_T_sub_T_of_one_lt_gcd {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hgcd : 1 < Nat.gcd m n) :
    ∃ A B : MvPolynomial (Fin 2) ℝ,
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        A * B ∧
      0 < (evalSecondZero ℝ A).natDegree ∧
      0 < (evalSecondZero ℝ B).natDegree := by
  let d : ℕ := Nat.gcd m n
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hn'_pos : 0 < n' :=
    Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hn_eq, h0, mul_zero])
  let u : MvPolynomial (Fin 2) ℝ := (Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0)
  let v : MvPolynomial (Fin 2) ℝ := (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)
  obtain ⟨Q, hQ⟩ := sub_dvd_aeval_sub_aeval (Polynomial.Chebyshev.T ℝ d) u v
  have hF :
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        (u - v) * Q := by
    rw [← hn_eq, ← hm_eq, aeval_T_mul, aeval_T_mul]
    exact hQ
  have hdeg_lhs :
      (evalSecondZero ℝ
          ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
            (Polynomial.Chebyshev.T ℝ m).aeval
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))).natDegree = n :=
    natDegree_evalSecondZero_T_sub_T hn m
  have hdeg_A : (evalSecondZero ℝ (u - v)).natDegree = n' :=
    natDegree_evalSecondZero_T_sub_T hn'_pos m'
  have hlhs_ne : evalSecondZero ℝ ((u - v) * Q) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (by rw [← hF, hdeg_lhs]; exact hn)
  rw [map_mul] at hlhs_ne
  have hdeg_mul :
      n = n' + (evalSecondZero ℝ Q).natDegree := by
    rw [← hdeg_lhs, hF, map_mul,
      Polynomial.natDegree_mul (left_ne_zero_of_mul hlhs_ne) (right_ne_zero_of_mul hlhs_ne),
      hdeg_A]
  have hn'_lt : n' < n := by
    rw [← hn_eq]
    exact lt_mul_of_one_lt_left hn'_pos hgcd
  refine ⟨u - v, Q, hF, by rw [hdeg_A]; exact hn'_pos, ?_⟩
  omega

private theorem exists_mul_T_add_T_of_odd_gcd {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hgcd : 1 < Nat.gcd m n) (hodd : Odd (Nat.gcd m n)) :
    ∃ A B : MvPolynomial (Fin 2) ℝ,
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        A * B ∧
      0 < (evalSecondZero ℝ A).natDegree ∧
      0 < (evalSecondZero ℝ B).natDegree := by
  let d : ℕ := Nat.gcd m n
  let m' : ℕ := m / d
  let n' : ℕ := n / d
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hn'_pos : 0 < n' :=
    Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hn_eq, h0, mul_zero])
  let u : MvPolynomial (Fin 2) ℝ := (Polynomial.Chebyshev.T ℝ n').aeval (MvPolynomial.X 0)
  let v : MvPolynomial (Fin 2) ℝ := (Polynomial.Chebyshev.T ℝ m').aeval (MvPolynomial.X 1)
  have hT_neg : (Polynomial.Chebyshev.T ℝ d).aeval (-v) = -(Polynomial.Chebyshev.T ℝ d).aeval v :=
    by
      rcases hodd with ⟨e, he⟩
      have hoddZ : Odd ((d : ℤ)) := ⟨e, by dsimp [d]; rw [he]; push_cast; ring⟩
      rw [Polynomial.Chebyshev.aeval_T, Polynomial.Chebyshev.aeval_T,
        Polynomial.Chebyshev.T_eval_neg, Int.negOnePow_odd _ hoddZ]
      simp
  obtain ⟨Q, hQ⟩ := sub_dvd_aeval_sub_aeval (Polynomial.Chebyshev.T ℝ d) u (-v)
  have hF :
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        (u + v) * Q := by
    rw [← hn_eq, ← hm_eq, aeval_T_mul, aeval_T_mul]
    rw [hT_neg, sub_neg_eq_add, sub_neg_eq_add] at hQ
    exact hQ
  have hdeg_lhs :
      (evalSecondZero ℝ
          ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
            (Polynomial.Chebyshev.T ℝ m).aeval
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))).natDegree = n :=
    natDegree_evalSecondZero_T_add_T hn m
  have hdeg_A : (evalSecondZero ℝ (u + v)).natDegree = n' :=
    natDegree_evalSecondZero_T_add_T hn'_pos m'
  have hlhs_ne : evalSecondZero ℝ ((u + v) * Q) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (by rw [← hF, hdeg_lhs]; exact hn)
  rw [map_mul] at hlhs_ne
  have hdeg_mul :
      n = n' + (evalSecondZero ℝ Q).natDegree := by
    rw [← hdeg_lhs, hF, map_mul,
      Polynomial.natDegree_mul (left_ne_zero_of_mul hlhs_ne) (right_ne_zero_of_mul hlhs_ne),
      hdeg_A]
  have hn'_lt : n' < n := by
    rw [← hn_eq]
    exact lt_mul_of_one_lt_left hn'_pos hgcd
  refine ⟨u + v, Q, hF, by rw [hdeg_A]; exact hn'_pos, ?_⟩
  omega

private theorem aeval_T_two_mul_add {K : Type*} [CommRing K] (a b : ℕ) :
    (Polynomial.Chebyshev.T K (2 * a : ℕ)).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
        (Polynomial.Chebyshev.T K (2 * b : ℕ)).aeval
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
      MvPolynomial.C (2 : K) *
        ((Polynomial.Chebyshev.T K a).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 +
          (Polynomial.Chebyshev.T K b).aeval
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ 2 - 1) := by
  rw [aeval_T_mul 2 a, aeval_T_mul 2 b, Nat.cast_ofNat, Polynomial.Chebyshev.T_two, map_ofNat]
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, Polynomial.aeval_X]
  ring

private theorem irreducible_C_two_mul_iff {K : Type*} [Field K] [CharZero K]
    (G : MvPolynomial (Fin 2) K) :
    Irreducible (MvPolynomial.C (2 : K) * G) ↔ Irreducible G := by
  have hu : IsUnit (MvPolynomial.C (2 : K) : MvPolynomial (Fin 2) K) :=
    (Ne.isUnit (two_ne_zero : (2 : K) ≠ 0)).map MvPolynomial.C
  have hassoc : Associated G (MvPolynomial.C (2 : K) * G) :=
    ⟨hu.unit, by simp [mul_comm]⟩
  exact hassoc.irreducible_iff.symm

/-- For positive integers `m` and `n`, the degenerate Chebyshev-Lissajous difference polynomial
$T_n(x) - T_m(y)$ is irreducible over `ℝ` if and only if $\gcd(m, n) = 1$. -/
theorem irreducible_T_sub_T_real_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Irreducible
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) ↔
      Nat.gcd m n = 1 := by
  refine ⟨fun hirr ↦ ?_, fun hgcd ↦ ?_⟩
  · have hpos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hle : Nat.gcd m n ≤ 1 := by
      refine not_lt.mp fun hgt ↦ ?_
      obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_T_sub_T_of_one_lt_gcd hn m hgt
      exact not_irreducible_of_mul_real hF hA hB hirr
    exact Nat.le_antisymm hle hpos
  · have hcop : n.Coprime m := (Nat.coprime_iff_gcd_eq_one.mpr hgcd).symm
    exact irreducible_aeval_sub_aeval_of_coprime (by simpa using hn) (by simpa using hm)
      (by simpa using hcop)

/-- For positive integers `m` and `n`, the degenerate Chebyshev-Lissajous sum polynomial
$T_n(x) + T_m(y)$ is irreducible over `ℝ` if and only if $\gcd(m, n) \le 2$. -/
theorem irreducible_T_add_T_real_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Irreducible
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) ↔
      Nat.gcd m n ≤ 2 := by
  by_cases heven : Even (Nat.gcd m n)
  · have h2d : 2 ∣ Nat.gcd m n := even_iff_two_dvd.mp heven
    let m₁ : ℕ := m / 2
    let n₁ : ℕ := n / 2
    have hm_eq : 2 * m₁ = m := Nat.mul_div_cancel' (dvd_trans h2d (Nat.gcd_dvd_left m n))
    have hn_eq : 2 * n₁ = n := Nat.mul_div_cancel' (dvd_trans h2d (Nat.gcd_dvd_right m n))
    have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ hm.ne' (by rw [← hm_eq, h0, mul_zero])
    have hn₁ : 0 < n₁ := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hn_eq, h0, mul_zero])
    have hgcd_two : Nat.gcd m n = 2 * Nat.gcd m₁ n₁ := by
      rw [← hm_eq, ← hn_eq, Nat.gcd_mul_left]
    have hgcd_pos : 0 < Nat.gcd m₁ n₁ := Nat.gcd_pos_of_pos_left n₁ hm₁
    have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
      rw [Real.sin_pi_div_two]
      exact one_ne_zero
    rw [← hn_eq, ← hm_eq, aeval_T_two_mul_add, ← chebyshevLissajous_pi_div_two,
      irreducible_C_two_mul_iff, irreducible_chebyshevLissajous_iff_coprime hm₁ hn₁ hsin,
      Nat.coprime_iff_gcd_eq_one, hm_eq, hn_eq, hgcd_two]
    omega
  · have hodd : Odd (Nat.gcd m n) := Nat.not_even_iff_odd.mp heven
    have hpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hle_iff : Nat.gcd m n ≤ 2 ↔ Nat.gcd m n = 1 := by
      rcases hodd with ⟨k, hk⟩
      omega
    rw [hle_iff]
    refine ⟨fun hirr ↦ ?_, fun hgcd ↦ ?_⟩
    · have hle1 : Nat.gcd m n ≤ 1 := by
        refine not_lt.mp fun hgt ↦ ?_
        obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_T_add_T_of_odd_gcd hn m hgt hodd
        exact not_irreducible_of_mul_real hF hA hB hirr
      exact Nat.le_antisymm hle1 hpos
    · have hcop : n.Coprime m := (Nat.coprime_iff_gcd_eq_one.mpr hgcd).symm
      exact irreducible_aeval_add_aeval_of_coprime (by simpa using hn) (by simpa using hm)
        (by simpa using hcop)

/-- For positive integers `m` and `n`, the degenerate Chebyshev-Lissajous difference polynomial
$T_n(x) - T_m(y)$ is irreducible over `ℂ` if and only if $\gcd(m, n) = 1$. -/
theorem irreducible_T_sub_T_complex_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Irreducible
        ((Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) -
          (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) ↔
      Nat.gcd m n = 1 := by
  refine ⟨fun hirr ↦ ?_, fun hgcd ↦ ?_⟩
  · have hpos : 1 ≤ Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hle : Nat.gcd m n ≤ 1 := by
      refine not_lt.mp fun hgt ↦ ?_
      obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_T_sub_T_of_one_lt_gcd hn m hgt
      have hmap :
          MvPolynomial.map Complex.ofRealHom
              ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
                (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) =
            (Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) -
              (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) := by
        rw [map_sub, map_ofReal_aeval_T_X, map_ofReal_aeval_T_X]
      rw [← hmap] at hirr
      exact not_irreducible_map_ofReal_of_mul hF hA hB hirr
    exact Nat.le_antisymm hle hpos
  · have hcop : n.Coprime m := (Nat.coprime_iff_gcd_eq_one.mpr hgcd).symm
    exact irreducible_aeval_sub_aeval_of_coprime (by simpa using hn) (by simpa using hm)
      (by simpa using hcop)

/-- For positive integers `m` and `n`, the degenerate Chebyshev-Lissajous sum polynomial
$T_n(x) + T_m(y)$ is irreducible over `ℂ` if and only if $\gcd(m, n) \le 2$. -/
theorem irreducible_T_add_T_complex_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Irreducible
        ((Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
          (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) ↔
      Nat.gcd m n ≤ 2 := by
  by_cases heven : Even (Nat.gcd m n)
  · have h2d : 2 ∣ Nat.gcd m n := even_iff_two_dvd.mp heven
    let m₁ : ℕ := m / 2
    let n₁ : ℕ := n / 2
    have hm_eq : 2 * m₁ = m := Nat.mul_div_cancel' (dvd_trans h2d (Nat.gcd_dvd_left m n))
    have hn_eq : 2 * n₁ = n := Nat.mul_div_cancel' (dvd_trans h2d (Nat.gcd_dvd_right m n))
    have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ hm.ne' (by rw [← hm_eq, h0, mul_zero])
    have hn₁ : 0 < n₁ := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hn_eq, h0, mul_zero])
    have hgcd_two : Nat.gcd m n = 2 * Nat.gcd m₁ n₁ := by
      rw [← hm_eq, ← hn_eq, Nat.gcd_mul_left]
    have hgcd_pos : 0 < Nat.gcd m₁ n₁ := Nat.gcd_pos_of_pos_left n₁ hm₁
    have hsin : Real.sin (Real.pi / 2) ≠ 0 := by
      rw [Real.sin_pi_div_two]
      exact one_ne_zero
    rw [← hn_eq, ← hm_eq, aeval_T_two_mul_add, ← chebyshevLissajousComplex_pi_div_two,
      irreducible_C_two_mul_iff, irreducible_chebyshevLissajousComplex_iff_coprime hm₁ hn₁ hsin,
      Nat.coprime_iff_gcd_eq_one, hm_eq, hn_eq, hgcd_two]
    omega
  · have hodd : Odd (Nat.gcd m n) := Nat.not_even_iff_odd.mp heven
    have hpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hle_iff : Nat.gcd m n ≤ 2 ↔ Nat.gcd m n = 1 := by
      rcases hodd with ⟨k, hk⟩
      omega
    rw [hle_iff]
    refine ⟨fun hirr ↦ ?_, fun hgcd ↦ ?_⟩
    · have hle1 : Nat.gcd m n ≤ 1 := by
        refine not_lt.mp fun hgt ↦ ?_
        obtain ⟨A, B, hF, hA, hB⟩ := exists_mul_T_add_T_of_odd_gcd hn m hgt hodd
        have hmap :
            MvPolynomial.map Complex.ofRealHom
                ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
                  (Polynomial.Chebyshev.T ℝ m).aeval
                    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) =
              (Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
                (Polynomial.Chebyshev.T ℂ m).aeval
                  (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) := by
          rw [map_add, map_ofReal_aeval_T_X, map_ofReal_aeval_T_X]
        rw [← hmap] at hirr
        exact not_irreducible_map_ofReal_of_mul hF hA hB hirr
      exact Nat.le_antisymm hle1 hpos
    · have hcop : n.Coprime m := (Nat.coprime_iff_gcd_eq_one.mpr hgcd).symm
      exact irreducible_aeval_add_aeval_of_coprime (by simpa using hn) (by simpa using hm)
        (by simpa using hcop)

/-- Combined real irreducibility criteria for the degenerate Chebyshev-Lissajous polynomials
$T_n(x) \mp T_m(y)$ for positive integers `m` and `n`. -/
theorem degenerate_chebyshevLissajous_irreducible_real_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Irreducible
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) ↔
        Nat.gcd m n = 1) ∧
      (Irreducible
        ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) +
          (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) ↔
        Nat.gcd m n ≤ 2) :=
  ⟨irreducible_T_sub_T_real_iff hm hn, irreducible_T_add_T_real_iff hm hn⟩

/-- Combined complex irreducibility criteria for the degenerate Chebyshev-Lissajous polynomials
$T_n(x) \mp T_m(y)$ for positive integers `m` and `n`. -/
theorem degenerate_chebyshevLissajous_irreducible_complex_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Irreducible
        ((Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) -
          (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) ↔
        Nat.gcd m n = 1) ∧
      (Irreducible
        ((Polynomial.Chebyshev.T ℂ n).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
          (Polynomial.Chebyshev.T ℂ m).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) ↔
        Nat.gcd m n ≤ 2) :=
  ⟨irreducible_T_sub_T_complex_iff hm hn, irreducible_T_add_T_complex_iff hm hn⟩

/-! ### Concrete intended-domain benchmark checks -/

/-- At coprime frequencies `(m, n) = (3, 2)` and non-orthogonal phase `δ = π / 3`,
`chebyshevLissajous 2 3 (π / 3)` is irreducible over `ℝ`. -/
theorem irreducible_chebyshevLissajous_two_three :
    Irreducible (chebyshevLissajous 2 3 (Real.pi / 3)) := by
  rw [irreducible_chebyshevLissajous_iff (by decide) (by decide)]
  refine ⟨by decide, ?_⟩
  rw [Real.sin_pi_div_three]
  positivity

/-- At coprime frequencies `(m, n) = (3, 2)` and non-orthogonal phase `δ = π / 3`,
`chebyshevLissajousComplex 2 3 (π / 3)` is irreducible over `ℂ`. -/
theorem irreducible_chebyshevLissajousComplex_two_three :
    Irreducible (chebyshevLissajousComplex 2 3 (Real.pi / 3)) := by
  rw [irreducible_chebyshevLissajousComplex_iff (by decide) (by decide)]
  refine ⟨by decide, ?_⟩
  rw [Real.sin_pi_div_three]
  positivity

/-- At non-coprime frequencies `(m, n) = (6, 4)` (`gcd = 2`) and phase `δ = π / 3`,
`chebyshevLissajous 4 6 (π / 3)` is reducible over `ℝ`. -/
theorem not_irreducible_chebyshevLissajous_four_six :
    ¬ Irreducible (chebyshevLissajous 4 6 (Real.pi / 3)) :=
  not_irreducible_chebyshevLissajous_of_one_lt_gcd (by decide) 6 (by decide) (Real.pi / 3)

/-- At non-coprime frequencies `(m, n) = (6, 4)` (`gcd = 2`) and phase `δ = π / 3`,
`chebyshevLissajousComplex 4 6 (π / 3)` is reducible over `ℂ`. -/
theorem not_irreducible_chebyshevLissajousComplex_four_six :
    ¬ Irreducible (chebyshevLissajousComplex 4 6 (Real.pi / 3)) :=
  not_irreducible_chebyshevLissajousComplex_of_one_lt_gcd (by decide) 6 (by decide) (Real.pi / 3)

/-- At `(m, n) = (6, 2)` (`gcd = 2`), the degenerate sum polynomial $T_2(x) + T_6(y)$ is
irreducible over `ℂ`. -/
theorem irreducible_T_two_add_T_six_complex :
    Irreducible
      ((Polynomial.Chebyshev.T ℂ 2).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
        (Polynomial.Chebyshev.T ℂ 6).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) :=
  (irreducible_T_add_T_complex_iff (by decide) (by decide)).mpr (by decide)

/-- At `(m, n) = (6, 2)` (`gcd = 2`), the degenerate difference polynomial $T_2(x) - T_6(y)$ is
reducible over `ℝ`. -/
theorem not_irreducible_T_two_sub_T_six_real :
    ¬ Irreducible
      ((Polynomial.Chebyshev.T ℝ 2).aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) -
        (Polynomial.Chebyshev.T ℝ 6).aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) :=
  mt (irreducible_T_sub_T_real_iff (m := 6) (n := 2) (by decide) (by decide)).mp (by decide)

end Papers.arxiv_2204_00083
