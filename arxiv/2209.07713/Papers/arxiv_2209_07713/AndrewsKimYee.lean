module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.BaileyLattice
public import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
public import PaperLib.Analysis.QCalculus.Summation

/-!
# Identities of Andrews and Kim--Yee via the Bailey Lattice

Formalization of the even-modulus Andrews $q$-binomial multisum identity and the odd-modulus
Kim--Yee $q$-binomial multisum identity (together with their increment-sum forms and unified
parity-dispatch evaluation) over any complete nontrivially normed field `𝕜` under standard Lean
axioms, along with compiling counterexamples to the printed upper-summation-limit typos in
`arXiv:2209.07713`.

## Main declarations

* `Papers.arxiv_2209_07713.evenModulusAlpha`, `Papers.arxiv_2209_07713.evenModulusBeta`,
  `Papers.arxiv_2209_07713.isBaileyPair_evenModulus`: even-modulus Bailey pair relative to
  `(q, q)` with $\beta_n = (q^2; q^2)_n^{-1}$.
* `Papers.arxiv_2209_07713.summable_norm_qBinom_multisum`: absolute summability of the
  $M$-fold $q$-binomial multisum for `1 ≤ M`, `2 * a ≤ M`, and `‖q‖ < 1`.
* `Papers.arxiv_2209_07713.andrews_even_increment_sum`,
  `Papers.arxiv_2209_07713.andrews_even_multisum`: even-modulus Andrews identity in increment-sum
  and $q$-binomial multisum forms.
* `Papers.arxiv_2209_07713.kim_yee_odd_increment_sum`,
  `Papers.arxiv_2209_07713.kim_yee_odd_multisum`: odd-modulus Kim--Yee identity in increment-sum
  and $q$-binomial multisum forms.
* `Papers.arxiv_2209_07713.multisum_no_shift_eval`: unified $M$-fold $q$-binomial multisum
  evaluation for arbitrary positive `M` with `2 * a ≤ M`.
* `Papers.arxiv_2209_07713.andrews_even_literal_exponent_false`,
  `Papers.arxiv_2209_07713.kim_yee_odd_literal_exponent_false`: real counterexamples showing that
  truncating the triangular-number sum at `m` instead of `2 * m` (resp. `2 * m - 1`) violates the
  identities at `q = 1 / 2`.

## Source correspondence

* `main.tex` Section 5.1.3 (`lines 1365–1410`), Theorem 5.6
  (`\label{th:Andrews-even}`, `\eqref{eq:And-1.9}`) and Theorem 5.7 (`\label{th:KY-odd}`,
  `\eqref{eq:KY-1.2}`).

## Formalization Notes

* In `main.tex` (`arXiv:2209.07713`), the displayed statements
  `\eqref{eq:And-1.9}` (`line 1373`) and `\eqref{eq:KY-1.2}` (`line 1399`) print
  $\sum_{i=1}^m \binom{N_i + 1}{2}$ in the exponent of $q$, whereas the derivations in
  `lines 1388–1390` and `lines 1407–1409` require summing $\binom{N_i + 1}{2}$ over all $2m$
  (resp. $2m - 1$) summation indices. See `andrews_even_literal_exponent_false` and
  `kim_yee_odd_literal_exponent_false` for concrete counterexamples at `q = 1 / 2 : ℝ`, and
  `andrews_even_multisum` / `kim_yee_odd_multisum` for the repaired identities.
-/

public section

namespace Papers.arxiv_2209_07713

/-! ### Even-modulus Bailey pair relative to `(q, q)` -/

section EvenModulusBaileyPair

variable {F : Type*} [Field F]

/-- The $\alpha$-sequence of the even-modulus Bailey pair relative to `(q, q)`:
$\alpha_r(q) = (-1)^r q^{r^2} (1 - q^{2r + 1}) / (1 - q)$. -/
def evenModulusAlpha (q : F) (r : ℕ) : F :=
  (-1 : F) ^ r * q ^ (r ^ 2) * (1 - q ^ (2 * r + 1)) / (1 - q)

/-- Unapplied defining equation for `evenModulusAlpha`. -/
theorem evenModulusAlpha_def (q : F) :
    evenModulusAlpha q =
      fun r ↦ (-1 : F) ^ r * q ^ (r ^ 2) * (1 - q ^ (2 * r + 1)) / (1 - q) := by rfl

/-- Pointwise defining equation for `evenModulusAlpha`. -/
@[simp, grind =]
theorem evenModulusAlpha_apply (q : F) (r : ℕ) :
    evenModulusAlpha q r = (-1 : F) ^ r * q ^ (r ^ 2) * (1 - q ^ (2 * r + 1)) / (1 - q) := by rfl

/-- At `r = 0`, `evenModulusAlpha q 0 = 1` whenever `q ≠ 1`. -/
theorem evenModulusAlpha_zero {q : F} (hq : q ≠ 1) : evenModulusAlpha q 0 = 1 := by
  simp [evenModulusAlpha_apply, div_self (sub_ne_zero.mpr hq.symm)]

/-- The $\beta$-sequence of the even-modulus Bailey pair relative to `(q, q)`:
$\beta_n(q) = (q^2; q^2)_n^{-1}$. -/
def evenModulusBeta (q : F) (n : ℕ) : F := (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹

/-- Unapplied defining equation for `evenModulusBeta`. -/
theorem evenModulusBeta_def (q : F) :
    evenModulusBeta q = fun n ↦ (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ := by rfl

/-- Pointwise defining equation for `evenModulusBeta`. -/
@[simp, grind =]
theorem evenModulusBeta_apply (q : F) (n : ℕ) :
    evenModulusBeta q n = (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ := by rfl

/-- At `n = 0`, `evenModulusBeta q 0 = 1`. -/
@[grind =]
theorem evenModulusBeta_zero (q : F) : evenModulusBeta q 0 = 1 := by simp [evenModulusBeta_apply]

private lemma qBinom_inv_eq {q : F} (hq0 : q ≠ 0) (n k : ℕ) :
    QAnalogue.qBinom q⁻¹ n k = (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hkn : k + 1 ≤ n + 1
      · rw [QAnalogue.qBinom_succ_succ', ih (k + 1), ih k, QAnalogue.qBinom_succ_succ]
        by_cases hk1 : k + 1 ≤ n
        · have h1 : (k + 1) * (n + 1 - (k + 1)) = (k + 1) * (n - (k + 1)) + (k + 1) := by
            zify [hk1, hkn]; ring
          have h2 : (k + 1) * (n - (k + 1)) + (k + 1) = n - k + k * (n - k) := by
            zify [hk1, show k ≤ n by omega]; ring
          rw [inv_pow, h1, h2, pow_add]; field_simp [pow_ne_zero _ hq0]
          rw [mul_assoc (QAnalogue.qBinom q n (k + 1)), ← pow_add, ← h2, pow_add]; ring
        · obtain rfl : k = n := by omega
          rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self k)]; simp
      · rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega),
          QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero]

private lemma qPochhammer_inv_odd_mul {q : F} (hq0 : q ≠ 0) (n : ℕ) :
    (-1 : F) ^ n * q ^ (n ^ 2) * TauCeti.qPochhammer q⁻¹ ((q⁻¹) ^ 2) n =
      TauCeti.qPochhammer q (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← ih,
      show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add q (n ^ 2), pow_succ (-1 : F) n,
      ← pow_mul, inv_pow, inv_pow]
    have hmul : q ^ (2 * n + 1) * (1 - q⁻¹ * (q ^ (2 * n))⁻¹) = -(1 - q * (q ^ 2) ^ n) := by
      rw [← pow_mul, show (2 : ℕ) * n = 2 * n from rfl, mul_sub, mul_one, pow_succ q (2 * n)]
      field_simp [hq0, pow_ne_zero (2 * n) hq0]; ring
    calc
      _ = (-1 : F) ^ n * q ^ (n ^ 2) * TauCeti.qPochhammer q⁻¹ ((q ^ 2)⁻¹) n *
            -(q ^ (2 * n + 1) * (1 - q⁻¹ * (q ^ (2 * n))⁻¹)) := by ring
      _ = _ := by rw [hmul, neg_neg]

private lemma bilateral_even_sum_eq_inv {q : F} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n + 1),
        (-1 : F) ^ ((k : ℤ) - n).natAbs * q ^ (((k : ℤ) - n).natAbs ^ 2) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * n - k))) =
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ := by
  have h2n : TauCeti.qPochhammer q q (2 * n) ≠ 0 := hq (2 * n)
  have hdup : TauCeti.qPochhammer q q (2 * n) =
      TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n := by
    simpa [sq] using QCalculus.qPochhammer_two_mul q q n
  have hqodd : TauCeti.qPochhammer q (q ^ 2) n ≠ 0 := left_ne_zero_of_mul (hdup ▸ h2n)
  have hqeven : TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := right_ne_zero_of_mul (hdup ▸ h2n)
  have hmul_eq :
      ((-1 : F) ^ n * q ^ (n ^ 2) / TauCeti.qPochhammer q q (2 * n)) *
          (∑ k ∈ Finset.range (2 * n + 1), (-1 : F) ^ k * QAnalogue.qBinom q⁻¹ (2 * n) k) =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ := by
    rw [QCalculus.sum_neg_one_pow_mul_qBinom_even (q⁻¹) n]
    calc
      _ = ((-1 : F) ^ n * q ^ (n ^ 2) * TauCeti.qPochhammer q⁻¹ ((q⁻¹) ^ 2) n) /
            TauCeti.qPochhammer q q (2 * n) := by ring
      _ = TauCeti.qPochhammer q (q ^ 2) n /
            (TauCeti.qPochhammer q (q ^ 2) n * TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) := by
          rw [qPochhammer_inv_odd_mul hq0 n, hdup]
      _ = (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n)⁻¹ := by field_simp [hqodd, hqeven]
  rw [← hmul_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [qBinom_inv_eq hq0 (2 * n) k, QCalculus.qBinom_eq_qPochhammer_div hkn (hq k) (hq (2 * n - k))]
  have hsign : (-1 : F) ^ ((k : ℤ) - n).natAbs = (-1 : F) ^ n * (-1 : F) ^ k := by
    have hpar : ((k : ℤ) - n).natAbs + 2 * min k n = k + n := by
      rcases le_total k n with h | h
      · rw [show (k : ℤ) - n = -((n - k : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast,
          min_eq_left h]; omega
      · rw [show (k : ℤ) - n = ((k - n : ℕ) : ℤ) by omega, Int.natAbs_natCast,
          min_eq_right h]; omega
    calc
      (-1 : F) ^ ((k : ℤ) - n).natAbs = (-1 : F) ^ (((k : ℤ) - n).natAbs + 2 * min k n) := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : F) ^ n * (-1 : F) ^ k := by rw [hpar, pow_add, mul_comm]
  have hqpow : q ^ (((k : ℤ) - n).natAbs ^ 2) * q ^ (k * (2 * n - k)) = q ^ (n ^ 2) := by
    rw [← pow_add]; congr 1; zify [hkn]; rw [sq_abs]; ring
  rw [hsign, ← hqpow]; field_simp [h2n, hq k, hq (2 * n - k), pow_ne_zero _ hq0]

/-- The sequences `evenModulusAlpha q` and `evenModulusBeta q` form a Bailey pair relative to
`(q, q)` whenever `(q; q)_m ≠ 0` for every `m : ℕ`. -/
theorem isBaileyPair_evenModulus {q : F} (hq : ∀ m : ℕ, TauCeti.qPochhammer q q m ≠ 0) :
    QCalculus.IsBaileyPair q q (evenModulusAlpha q) (evenModulusBeta q) := by
  rw [QCalculus.isBaileyPair_iff]; intro n
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [evenModulusBeta_apply, zero_pow two_ne_zero, TauCeti.qPochhammer_zero_left, inv_one,
      Finset.sum_range_succ', Finset.sum_eq_zero fun r _ ↦ by
        simp [evenModulusAlpha_apply, zero_pow (by positivity : (r + 1) ^ 2 ≠ 0)]]
    simp [evenModulusAlpha_apply]
  · rw [evenModulusBeta_apply, ← bilateral_even_sum_eq_inv hq0 hq n]
    let U : ℕ → F := fun r ↦ (-1 : F) ^ r * q ^ (r ^ 2) /
      (TauCeti.qPochhammer q q (n + r) * TauCeti.qPochhammer q q (n - r))
    have hstep : ∀ r < n, evenModulusAlpha q r /
        (TauCeti.qPochhammer (q * q) q (n + r) * TauCeti.qPochhammer q q (n - r)) =
        U r + U (r + 1) := fun r hr ↦ by
      have hnr1 := hq (n + r + 1); have hsub := hq (n - r)
      have hsucc1 : TauCeti.qPochhammer q q (n + r + 1) =
          TauCeti.qPochhammer q q (n + r) * (1 - q ^ (n + r + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      have hsucc2 : TauCeti.qPochhammer q q (n - r) =
          TauCeti.qPochhammer q q (n - (r + 1)) * (1 - q ^ (n - r)) := by
        have hsub_eq : n - (r + 1) + 1 = n - r := by omega
        conv_lhs => rw [← hsub_eq, TauCeti.qPochhammer_succ, ← pow_succ', hsub_eq]
      have hsplit : 1 - q ^ (2 * r + 1) =
          (1 - q ^ (n + r + 1)) - q ^ (2 * r + 1) * (1 - q ^ (n - r)) := by
        rw [mul_sub, mul_one, ← pow_add, show 2 * r + 1 + (n - r) = n + r + 1 by omega]; ring
      dsimp only [U]; rw [evenModulusAlpha_apply, div_div, ← mul_assoc,
        (TauCeti.qPochhammer_succ_left q q (n + r)).symm, hsplit,
        show n + (r + 1) = n + r + 1 by omega, pow_succ (-1 : F) r,
        show (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) by ring, pow_add q (r ^ 2)]
      rw [hsucc1] at hnr1 ⊢; rw [hsucc2] at hsub ⊢
      field_simp [hq (n + r), hq (n - (r + 1)), right_ne_zero_of_mul hnr1,
        right_ne_zero_of_mul hsub]; ring
    have hlast : evenModulusAlpha q n /
        (TauCeti.qPochhammer (q * q) q (n + n) * TauCeti.qPochhammer q q (n - n)) = U n := by
      have hsucc : TauCeti.qPochhammer q q (n + n + 1) =
          TauCeti.qPochhammer q q (n + n) * (1 - q ^ (2 * n + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ', show n + n + 1 = 2 * n + 1 by omega]
      have hnn1 := hsucc ▸ hq (n + n + 1); dsimp only [U]
      rw [evenModulusAlpha_apply, div_div, ← mul_assoc,
        (TauCeti.qPochhammer_succ_left q q (n + n)).symm, hsucc, Nat.sub_self,
        TauCeti.qPochhammer_zero]
      field_simp [left_ne_zero_of_mul hnn1, right_ne_zero_of_mul hnn1]
    have hbailey : (∑ r ∈ Finset.range (n + 1), evenModulusAlpha q r /
          (TauCeti.qPochhammer (q * q) q (n + r) * TauCeti.qPochhammer q q (n - r))) =
        U 0 + (∑ r ∈ Finset.range n, U (r + 1)) + ∑ r ∈ Finset.range n, U (r + 1) := by
      rw [Finset.sum_range_succ, hlast,
        Finset.sum_congr rfl fun r hr ↦ hstep r (Finset.mem_range.mp hr), Finset.sum_add_distrib]
      have hshift : (∑ r ∈ Finset.range n, U r) + U n = U 0 + ∑ r ∈ Finset.range n, U (r + 1) := by
        rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_comm]
      linear_combination hshift
    rw [hbailey, show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add,
      Finset.sum_range_succ' _ n]
    have hlow : (∑ k ∈ Finset.range n, (-1 : F) ^ ((k : ℤ) - n).natAbs *
          q ^ (((k : ℤ) - n).natAbs ^ 2) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * n - k))) =
        ∑ r ∈ Finset.range n, U (r + 1) := by
      rw [← Finset.sum_range_reflect _ n]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r < n := Finset.mem_range.mp hr; dsimp only [U]
      rw [show (((n - 1 - r : ℕ) : ℤ) - n).natAbs = r + 1 by
          rw [show (((n - 1 - r : ℕ) : ℤ) - n) = -((r + 1 : ℕ) : ℤ) by omega,
            Int.natAbs_neg, Int.natAbs_natCast],
        show 2 * n - (n - 1 - r) = n + (r + 1) by omega,
        show n - 1 - r = n - (r + 1) by omega, mul_comm (TauCeti.qPochhammer q q (n - (r + 1)))]
    have hhigh : (∑ r ∈ Finset.range n, (-1 : F) ^ (((n + (r + 1) : ℕ) : ℤ) - n).natAbs *
          q ^ ((((n + (r + 1) : ℕ) : ℤ) - n).natAbs ^ 2) / (TauCeti.qPochhammer q q (n + (r + 1)) *
            TauCeti.qPochhammer q q (2 * n - (n + (r + 1))))) =
        ∑ r ∈ Finset.range n, U (r + 1) :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [U]; rw [show (((n + (r + 1) : ℕ) : ℤ) - n).natAbs = r + 1 by
            rw [show (((n + (r + 1) : ℕ) : ℤ) - n) = ((r + 1 : ℕ) : ℤ) by omega,
              Int.natAbs_natCast],
          show 2 * n - (n + (r + 1)) = n - (r + 1) by omega]
    have hmid : (-1 : F) ^ (((n + 0 : ℕ) : ℤ) - n).natAbs *
          q ^ ((((n + 0 : ℕ) : ℤ) - n).natAbs ^ 2) /
        (TauCeti.qPochhammer q q (n + 0) * TauCeti.qPochhammer q q (2 * n - (n + 0))) = U 0 := by
      dsimp only [U]; simp [show 2 * n - n = n by omega]
    rw [hlow, hhigh, hmid]; ring

end EvenModulusBaileyPair

/-! ### Telescoping $q$-binomial multisums and Jacobi triple product reduction -/

section MultisumProofs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma norm_pow_lt_one_of_pos {q : 𝕜} (hq : ‖q‖ < 1) {d : ℕ} (hd : 0 < d) :
    ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hd)

private lemma prod_qBinom_eq_zero_of_not_antitone (q : 𝕜) {M : ℕ} {N : Fin M → ℕ}
    (hN : ¬ Antitone N) :
    (∏ j : Fin (M - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) = 0 := by
  cases M with
  | zero => exfalso; exact hN fun i ↦ Fin.elim0 i
  | succ K => rw [Fin.antitone_iff_succ_le] at hN; push Not at hN; obtain ⟨j, hj⟩ := hN
              exact Finset.prod_eq_zero (Finset.mem_univ j) (QAnalogue.qBinom_eq_zero_of_lt q hj)

private lemma tsum_eq_tsum_antitone {M : ℕ} (f : (Fin M → ℕ) → 𝕜)
    (hf : ∀ N : Fin M → ℕ, ¬ Antitone N → f N = 0) :
    (∑' N : Fin M → ℕ, f N) = ∑' N : {N : Fin M → ℕ // Antitone N}, f N.1 :=
  (tsum_subtype_eq_of_support_subset (s := {N : Fin M → ℕ | Antitone N}) fun N hN ↦ by
    by_contra h; exact hN (hf N h)).symm

private lemma summable_pi_prod_real {k : ℕ} {f : ℕ → ℝ} (hnn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable fun v : Fin k → ℕ ↦ ∏ i : Fin k, f (v i) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    let e : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun _ ↦ Prod.ext rfl (by ext _; rfl), right_inv := Fin.cons_self_tail }
    refine e.summable_iff.mp ((hf.mul_of_nonneg ih hnn
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hnn _)).congr fun _ ↦ ?_)
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]; simp

private lemma choose_two_add (A d : ℕ) :
    (A + d + 1).choose 2 = (A + 1).choose 2 + d.choose 2 + (A + 1) * d := by
  have h : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := fun x ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd]
  have hmul : 2 * (A + d + 1).choose 2 = 2 * ((A + 1).choose 2 + d.choose 2 + (A + 1) * d) := by
    rw [h (A + d + 1), mul_add, mul_add, h (A + 1), h d]
    cases d with | zero => simp | succ d => simp only [Nat.add_sub_cancel]; ring
  omega

private lemma two_mul_choose_two_succ (n : ℕ) : 2 * (n + 1).choose 2 = n ^ 2 + n := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel'
    (by simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (n + 1)).two_dvd)]; ring

private lemma choose_two_le_add_self (n : ℕ) : n ≤ (n + 1).choose 2 := by
  have h := two_mul_choose_two_succ n; nlinarith

private lemma suffixSum_zero_eq_sum {M : ℕ} (hM : 1 ≤ M) (d : Fin M → ℕ) :
    QCalculus.suffixSum d ⟨0, by omega⟩ = ∑ s : Fin M, d s := by
  rw [QCalculus.suffixSum_def]; congr 1
  exact Finset.eq_univ_of_forall fun s ↦ Finset.mem_Ici.mpr (Fin.le_def.mpr (Nat.zero_le s.1))

private lemma increment_exp_ge_zero {M a : ℕ} (hM : 1 ≤ M) (ha : 2 * a ≤ M) (N : Fin M → ℕ) :
    N ⟨0, by omega⟩ ≤
      (∑ i : Fin M, (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩ := by
  let i₀ : Fin M := ⟨0, by omega⟩
  let emb : Fin a ↪ Fin M := ⟨fun r ↦ ⟨2 * r.1 + 1, by omega⟩, fun _ _ h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
  let S : Finset (Fin M) := Finset.univ.map emb
  have hi₀ : i₀ ∉ S := fun hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨r, _, hr⟩
    have hv : 2 * r.1 + 1 = 0 := congrArg Fin.val hr; omega
  have h1 : N i₀ ≤ (N i₀ + 1).choose 2 := choose_two_le_add_self _
  have h2 : (∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) ≤ ∑ i ∈ S, (N i + 1).choose 2 := by
    rw [Finset.sum_map]; exact Finset.sum_le_sum fun r _ ↦ choose_two_le_add_self _
  have h3 : (N i₀ + 1).choose 2 + (∑ i ∈ S, (N i + 1).choose 2) ≤
      ∑ i : Fin M, (N i + 1).choose 2 := by
    rw [← Finset.sum_insert (f := fun i ↦ (N i + 1).choose 2) hi₀]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact Nat.le_sub_of_add_le ((add_le_add h1 h2).trans h3)

private lemma increment_sum_zero {M a : ℕ} (hM : 1 ≤ M) (ha : 2 * a ≤ M) :
    (∑' d : Fin M → ℕ,
        (0 : 𝕜) ^ ((∑ i : Fin M, (QCalculus.suffixSum d i + 1).choose 2) -
            ∑ r : Fin a, QCalculus.suffixSum d ⟨2 * r.1 + 1, by omega⟩) /
          (∏ i : Fin M, TauCeti.qPochhammer (0 : 𝕜) 0 (d i))) = 1 := by
  rw [tsum_eq_single (0 : Fin M → ℕ)]
  · have hz : ∀ i : Fin M, QCalculus.suffixSum (0 : Fin M → ℕ) i = 0 := fun _ ↦ by
      simp [QCalculus.suffixSum_def]
    simp [hz]
  · intro d hd; obtain ⟨s, hs⟩ := Function.ne_iff.mp hd
    have hds : 1 ≤ d s := Nat.one_le_iff_ne_zero.mpr hs
    have hsum : d s ≤ QCalculus.suffixSum d ⟨0, by omega⟩ := by
      rw [suffixSum_zero_eq_sum hM d]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    have hexp := increment_exp_ge_zero hM ha (QCalculus.suffixSum d)
    rw [zero_pow (by omega), zero_div]

private lemma suffixSum_qPochhammer_prod {M : ℕ} (hM : 1 ≤ M) (q : 𝕜) (d : Fin M → ℕ) :
    TauCeti.qPochhammer q q (QCalculus.suffixSum d ⟨M - 1, by omega⟩) *
        (∏ j : Fin (M - 1), TauCeti.qPochhammer q q
          (QCalculus.suffixSum d ⟨j.1, by omega⟩ - QCalculus.suffixSum d ⟨j.1 + 1, by omega⟩)) =
      ∏ i : Fin M, TauCeti.qPochhammer q q (d i) := by
  simp only [QCalculus.suffixSum_sub_succ, QCalculus.suffixSum_last hM]
  cases M with | zero => omega | succ K => rw [mul_comm]; exact (Fin.prod_univ_castSucc
    fun i : Fin (K + 1) ↦ TauCeti.qPochhammer q q (d i)).symm

private lemma tsum_increment_eq_antitone_div {M a : ℕ} (hM : 1 ≤ M) (ha : 2 * a ≤ M) (q : 𝕜) :
    (∑' d : Fin M → ℕ,
        q ^ ((∑ i : Fin M, (QCalculus.suffixSum d i + 1).choose 2) -
            ∑ r : Fin a, QCalculus.suffixSum d ⟨2 * r.1 + 1, by omega⟩) /
          (∏ i : Fin M, TauCeti.qPochhammer q q (d i))) =
      ∑' N : {N : Fin M → ℕ // Antitone N},
        q ^ ((∑ i : Fin M, (N.1 i + 1).choose 2) -
            ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
          (TauCeti.qPochhammer q q (N.1 ⟨M - 1, by omega⟩) *
            ∏ j : Fin (M - 1),
              TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩)) := by
  rw [← (QCalculus.baileyChainEquiv M).tsum_eq]; refine tsum_congr fun d ↦ ?_
  rw [funext (QCalculus.baileyChainEquiv_apply d), suffixSum_qPochhammer_prod hM q d]

variable [CompleteSpace 𝕜]

private lemma qPochhammer_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer q q m ≠ 0 :=
  QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) m

private lemma qPochhammer_neg_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammer (-q) q m ≠ 0 :=
  QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rwa [norm_neg])) m

private lemma sum_odd_intermediate {q : 𝕜} (hq : ‖q‖ < 1) {a c : ℕ} (hca : c ≤ a) :
    (∑ d ∈ Finset.range (a - c + 1), q ^ ((c + d + 1).choose 2) /
        (TauCeti.qPochhammer q q (a - c - d) * TauCeti.qPochhammer q q d)) =
      q ^ ((c + 1).choose 2) * TauCeti.qPochhammer (-q) q a /
        (TauCeti.qPochhammer (-q) q c * TauCeti.qPochhammer q q (a - c)) := by
  have hfin := QCalculus.sum_qBinomial_finite (-(q ^ (c + 1))) (q := q) (n := a - c)
    (qPochhammer_self_ne_zero hq (a - c))
  have hneg : TauCeti.qPochhammer (-q) q a =
      TauCeti.qPochhammer (-q) q c * TauCeti.qPochhammer (-(q ^ (c + 1))) q (a - c) := by
    have h1 := TauCeti.qPochhammer_add (-q) q c (a - c)
    rwa [Nat.add_sub_of_le hca, neg_mul, ← pow_succ'] at h1
  have hrhs : q ^ ((c + 1).choose 2) * TauCeti.qPochhammer (-q) q a /
        (TauCeti.qPochhammer (-q) q c * TauCeti.qPochhammer q q (a - c)) =
      q ^ ((c + 1).choose 2) *
        (TauCeti.qPochhammer (-(q ^ (c + 1))) q (a - c) / TauCeti.qPochhammer q q (a - c)) := by
    rw [hneg]; field_simp [qPochhammer_neg_ne_zero hq c, qPochhammer_self_ne_zero hq (a - c)]
  rw [hrhs, ← hfin, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [choose_two_add c d, pow_add, pow_add, neg_pow (q ^ (c + 1)) d, ← pow_mul]
  have hsign : (-1 : 𝕜) ^ d * (-1 : 𝕜) ^ d = 1 := by
    rw [← mul_pow, show (-1 : 𝕜) * -1 = 1 by ring, one_pow]
  calc
    _ = q ^ ((c + 1).choose 2) * (((-1 : 𝕜) ^ d * (-1 : 𝕜) ^ d) * q ^ d.choose 2 *
          q ^ ((c + 1) * d) /
          (TauCeti.qPochhammer q q d * TauCeti.qPochhammer q q (a - c - d))) := by
        rw [hsign, one_mul, mul_comm (TauCeti.qPochhammer q q d)]; ring
    _ = _ := by ring

private lemma tsum_odd_top {q : 𝕜} (hq : ‖q‖ < 1) (A : ℕ) :
    (∑' d : ℕ, q ^ ((A + d + 1).choose 2) / TauCeti.qPochhammer q q d) =
      q ^ ((A + 1).choose 2) * TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammer (-q) q A := by
  have heul := QCalculus.tsum_euler_qPochhammerInf hq (-(q ^ (A + 1)))
  have hinf : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammer (-q) q A * TauCeti.qPochhammerInf (-(q ^ (A + 1))) q := by
    have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) A
    rwa [neg_mul, ← pow_succ'] at h1
  have hrhs : q ^ ((A + 1).choose 2) * TauCeti.qPochhammerInf (-q) q /
        TauCeti.qPochhammer (-q) q A =
      q ^ ((A + 1).choose 2) * TauCeti.qPochhammerInf (-(q ^ (A + 1))) q := by
    rw [hinf]; field_simp [qPochhammer_neg_ne_zero hq A]
  rw [hrhs, ← heul, ← tsum_mul_left]; refine tsum_congr fun d ↦ ?_
  rw [choose_two_add A d, pow_add, pow_add, neg_pow (q ^ (A + 1)) d, ← pow_mul]
  have hsign : (-1 : 𝕜) ^ d * (-1 : 𝕜) ^ d = 1 := by
    rw [← mul_pow, show (-1 : 𝕜) * -1 = 1 by ring, one_pow]
  calc
    _ = q ^ ((A + 1).choose 2) * (((-1 : 𝕜) ^ d * (-1 : 𝕜) ^ d) * q ^ d.choose 2 *
          q ^ ((A + 1) * d) / TauCeti.qPochhammer q q d) := by rw [hsign, one_mul]; ring
    _ = _ := by ring

private lemma prod_qBinom_antitone {q : 𝕜} (hq : ‖q‖ < 1) {M : ℕ} (hM : 1 ≤ M)
    {N : Fin M → ℕ} (hN : Antitone N) :
    (TauCeti.qPochhammer q q (N ⟨0, by omega⟩))⁻¹ *
        (∏ j : Fin (M - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) =
      (TauCeti.qPochhammer q q (N ⟨M - 1, by omega⟩) * ∏ j : Fin (M - 1),
        TauCeti.qPochhammer q q (N ⟨j.1, by omega⟩ - N ⟨j.1 + 1, by omega⟩))⁻¹ := by
  have hterm : ∀ j : Fin (M - 1),
      QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) =
        TauCeti.qPochhammer q q (N ⟨j.1, by omega⟩) /
          (TauCeti.qPochhammer q q (N ⟨j.1 + 1, by omega⟩) *
            TauCeti.qPochhammer q q (N ⟨j.1, by omega⟩ - N ⟨j.1 + 1, by omega⟩)) := fun j ↦
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (hN (Fin.le_def.mpr (by dsimp; omega)))
  rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hne : ∀ i : Fin M, TauCeti.qPochhammer q q (N i) ≠ 0 := fun i ↦ qPochhammer_self_ne_zero hq _
  have htel : TauCeti.qPochhammer q q (N ⟨M - 1, by omega⟩) *
        (∏ j : Fin (M - 1), TauCeti.qPochhammer q q (N ⟨j.1, by omega⟩)) =
      TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        (∏ j : Fin (M - 1), TauCeti.qPochhammer q q (N ⟨j.1 + 1, by omega⟩)) := by
    cases M with
    | zero => omega
    | succ K =>
      rw [mul_comm]; exact (Fin.prod_univ_castSucc fun i : Fin (K + 1) ↦
        TauCeti.qPochhammer q q (N i)).symm.trans (Fin.prod_univ_succ _)
  have hp1 : (∏ j : Fin (M - 1), TauCeti.qPochhammer q q (N ⟨j.1 + 1, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne ⟨j.1 + 1, by omega⟩
  have hp2 : (∏ j : Fin (M - 1),
        TauCeti.qPochhammer q q (N ⟨j.1, by omega⟩ - N ⟨j.1 + 1, by omega⟩)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ qPochhammer_self_ne_zero hq _
  rw [inv_mul_eq_div, div_div, inv_eq_one_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hp1 hp2) (hne ⟨0, by omega⟩))
      (mul_ne_zero (hne ⟨M - 1, by omega⟩) hp2), one_mul]
  calc
    _ = (TauCeti.qPochhammer q q (N ⟨M - 1, by omega⟩) *
          ∏ j : Fin (M - 1), TauCeti.qPochhammer q q (N ⟨j.1, by omega⟩)) *
          ∏ j : Fin (M - 1),
            TauCeti.qPochhammer q q (N ⟨j.1, by omega⟩ - N ⟨j.1 + 1, by omega⟩) := by ring
    _ = _ := by rw [htel]; ring

private lemma qBinom_multisum_term_eq_increment {M : ℕ} (hM : 1 ≤ M) {q : 𝕜} (hq : ‖q‖ < 1)
    (e : (Fin M → ℕ) → ℕ) (d : Fin M → ℕ) :
    q ^ e (QCalculus.suffixSum d) / TauCeti.qPochhammer q q (QCalculus.suffixSum d ⟨0, by omega⟩) *
        (∏ j : Fin (M - 1), QAnalogue.qBinom q (QCalculus.suffixSum d ⟨j.1, by omega⟩)
          (QCalculus.suffixSum d ⟨j.1 + 1, by omega⟩)) =
      q ^ e (QCalculus.suffixSum d) / ∏ i : Fin M, TauCeti.qPochhammer q q (d i) := by
  rw [div_eq_mul_inv, mul_assoc, prod_qBinom_antitone hq hM (QCalculus.suffixSum_antitone d),
    suffixSum_qPochhammer_prod hM q d, ← div_eq_mul_inv]

private lemma summable_norm_qBinom_of_ge_zero {M : ℕ} (hM : 1 ≤ M) {q : 𝕜} (hq : ‖q‖ < 1)
    (e : (Fin M → ℕ) → ℕ) (he : ∀ N : Fin M → ℕ, N ⟨0, hM⟩ ≤ e N) :
    Summable fun N : Fin M → ℕ ↦
      ‖q ^ e N / TauCeti.qPochhammer q q (N ⟨0, hM⟩) *
        ∏ j : Fin (M - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)‖ := by
  obtain ⟨B, hB, hinv_le⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ B := by
    have hinv := QCalculus.norm_inv_qPochhammer_le hq
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    exact ⟨_, (norm_nonneg _).trans (hinv 0), hinv⟩
  have hprod_sum : Summable fun d : Fin M → ℕ ↦ ∏ i : Fin M, (B * ‖q‖ ^ d i) :=
    summable_pi_prod_real (f := fun n ↦ B * ‖q‖ ^ n)
      (fun _ ↦ mul_nonneg hB (pow_nonneg (norm_nonneg q) _))
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left B)
  have hinc : Summable fun d : Fin M → ℕ ↦
      ‖q ^ e (QCalculus.suffixSum d) / ∏ i : Fin M, TauCeti.qPochhammer q q (d i)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hprod_sum
    rw [div_eq_mul_inv, norm_mul, norm_pow, ← Finset.prod_inv_distrib, norm_prod]
    have hpow : ‖q‖ ^ e (QCalculus.suffixSum d) ≤ ∏ i : Fin M, ‖q‖ ^ d i := by
      rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
        ((suffixSum_zero_eq_sum hM d).symm.le.trans (he _))
    have hden : (∏ i : Fin M, ‖(TauCeti.qPochhammer q q (d i))⁻¹‖) ≤ ∏ _i : Fin M, B := by
      gcongr with i _; exact hinv_le (d i)
    calc
      _ ≤ (∏ i : Fin M, ‖q‖ ^ d i) * (∏ _i : Fin M, B) := by gcongr
      _ = ∏ i : Fin M, (B * ‖q‖ ^ d i) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
  let g : (Fin M → ℕ) → ℝ := fun N ↦
    ‖q ^ e N / TauCeti.qPochhammer q q (N ⟨0, hM⟩) *
      ∏ j : Fin (M - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)‖
  have hsub : Summable fun N : {N : Fin M → ℕ // Antitone N} ↦ g N.1 :=
    (QCalculus.baileyChainEquiv M).summable_iff.mp (hinc.congr fun d ↦ by
      dsimp only [Function.comp_apply, g]; rw [funext (QCalculus.baileyChainEquiv_apply d),
        ← qBinom_multisum_term_eq_increment hM hq e d])
  refine (summable_subtype_iff_indicator (s := {N : Fin M → ℕ | Antitone N}) (f := g)).mp hsub
    |>.congr fun N ↦ ?_
  by_cases hN : Antitone N
  · exact Set.indicator_of_mem hN g
  · rw [Set.indicator_of_notMem hN, prod_qBinom_eq_zero_of_not_antitone q hN, mul_zero, norm_zero]

/-- Absolute summability of the $M$-fold $q$-binomial multisum for `1 ≤ M`, `2 * a ≤ M`, and
`‖q‖ < 1`. -/
theorem summable_norm_qBinom_multisum {M a : ℕ} (hM : 1 ≤ M) (ha : 2 * a ≤ M) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun N : Fin M → ℕ ↦
      ‖q ^ ((∑ i : Fin M, (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) /
        TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
        ∏ j : Fin (M - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)‖ :=
  summable_norm_qBinom_of_ge_zero hM hq _ (increment_exp_ge_zero hM ha)

private lemma tsum_qBinom_multisum_eq_increment_sum {M a : ℕ} (hM : 1 ≤ M) (ha : 2 * a ≤ M)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' N : Fin M → ℕ,
        q ^ ((∑ i : Fin M, (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (M - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) =
      ∑' d : Fin M → ℕ,
        q ^ ((∑ i : Fin M, (QCalculus.suffixSum d i + 1).choose 2) -
            ∑ r : Fin a, QCalculus.suffixSum d ⟨2 * r.1 + 1, by omega⟩) /
          (∏ i : Fin M, TauCeti.qPochhammer q q (d i)) := by
  rw [tsum_eq_tsum_antitone _ (fun N hN ↦ by
      rw [prod_qBinom_eq_zero_of_not_antitone q hN, mul_zero]),
    ← (QCalculus.baileyChainEquiv M).tsum_eq]
  refine tsum_congr fun d ↦ ?_
  rw [funext (QCalculus.baileyChainEquiv_apply d), qBinom_multisum_term_eq_increment hM hq
    (fun N ↦ (∑ i : Fin M, (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) d]

private abbrev EvenInterm (k : ℕ) (L : Fin k → ℕ) : Type :=
  ∀ r : Fin (k - 1), Fin (L ⟨r.1, by omega⟩ - L ⟨r.1 + 1, by omega⟩ + 1)

private abbrev EvenChainFiber (k : ℕ) : Type :=
  Σ L : {L : Fin k → ℕ // Antitone L}, ℕ × EvenInterm k L.1

private def evenChainVec {k : ℕ} (hk : 1 ≤ k) (p : EvenChainFiber k) (i : Fin (2 * k)) : ℕ :=
  if _h1 : i.1 % 2 = 1 then p.1.1 ⟨i.1 / 2, by omega⟩
  else if _h0 : i.1 = 0 then p.1.1 ⟨0, by omega⟩ + p.2.1
  else p.1.1 ⟨i.1 / 2, by omega⟩ + (p.2.2 ⟨i.1 / 2 - 1, by omega⟩).1

private lemma evenChainVec_zero {k : ℕ} (hk : 1 ≤ k) (p : EvenChainFiber k) :
    evenChainVec hk p ⟨0, by omega⟩ = p.1.1 ⟨0, by omega⟩ + p.2.1 := by simp [evenChainVec]

private lemma evenChainVec_odd {k : ℕ} (hk : 1 ≤ k) (p : EvenChainFiber k) (r : Fin k) :
    evenChainVec hk p ⟨2 * r.1 + 1, by omega⟩ = p.1.1 r := by
  have hmod : (2 * r.1 + 1) % 2 = 1 := by omega
  simp only [evenChainVec, hmod, ↓reduceDIte]; exact congrArg p.1.1 (Fin.ext (by dsimp; omega))

private lemma evenChainVec_even_succ {k : ℕ} (hk : 1 ≤ k) (p : EvenChainFiber k)
    (r : Fin (k - 1)) :
    evenChainVec hk p ⟨2 * r.1 + 2, by omega⟩ = p.1.1 ⟨r.1 + 1, by omega⟩ + (p.2.2 r).1 := by
  have hmod : (2 * r.1 + 2) % 2 ≠ 1 := by omega
  have hne0 : 2 * r.1 + 2 ≠ 0 := by omega
  simp only [evenChainVec, hmod, hne0, ↓reduceDIte]
  have hval : ∀ {x y : Fin (k - 1)}, x = y → (p.2.2 x).1 = (p.2.2 y).1 := by rintro x _ rfl; rfl
  exact congrArg₂ (· + ·) (congrArg p.1.1 (Fin.ext (by dsimp; omega)))
    (hval (Fin.ext (by dsimp; omega)))

private lemma antitone_fin_of_succ_le {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ j : Fin (n - 1), f ⟨j.1 + 1, by omega⟩ ≤ f ⟨j.1, by omega⟩) : Antitone f := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ _ => exact Fin.antitone_iff_succ_le.mpr fun j ↦ h j

private lemma evenChainVec_antitone {k : ℕ} (hk : 1 ≤ k) (p : EvenChainFiber k) :
    Antitone (evenChainVec hk p) := by
  refine antitone_fin_of_succ_le fun j ↦ ?_
  by_cases hodd : j.1 % 2 = 1
  · let r : Fin (k - 1) := ⟨j.1 / 2, by omega⟩
    have hj1 : (⟨j.1, by omega⟩ : Fin (2 * k)) =
        ⟨2 * (⟨r.1, by omega⟩ : Fin k).1 + 1, by dsimp; omega⟩ := Fin.ext (by dsimp [r]; omega)
    have hj2 : (⟨j.1 + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * r.1 + 2, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    rw [hj1, hj2, evenChainVec_odd hk p ⟨r.1, by omega⟩, evenChainVec_even_succ hk p r]
    have hL : p.1.1 ⟨r.1 + 1, by omega⟩ ≤ p.1.1 ⟨r.1, by omega⟩ :=
      p.1.2 (Fin.le_def.mpr (by dsimp; omega))
    have hu := (p.2.2 r).2; omega
  · by_cases h0 : j.1 = 0
    · have hj2 : (⟨j.1 + 1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * (⟨0, hk⟩ : Fin k).1 + 1, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
      rw [show (⟨j.1, by omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ from Fin.ext h0, hj2,
        evenChainVec_zero hk p, evenChainVec_odd hk p ⟨0, hk⟩]; omega
    · let r : Fin (k - 1) := ⟨j.1 / 2 - 1, by omega⟩
      have hj2 : (⟨j.1 + 1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * (⟨r.1 + 1, by omega⟩ : Fin k).1 + 1, by dsimp; omega⟩ :=
        Fin.ext (by dsimp [r]; omega)
      rw [show (⟨j.1, by omega⟩ : Fin (2 * k)) = ⟨2 * r.1 + 2, by omega⟩ from
          Fin.ext (by dsimp [r]; omega), hj2, evenChainVec_even_succ hk p r,
        evenChainVec_odd hk p ⟨r.1 + 1, by omega⟩]; omega

private def evenChainInv {k : ℕ} (hk : 1 ≤ k) (N : {N : Fin (2 * k) → ℕ // Antitone N}) :
    EvenChainFiber k :=
  ⟨⟨fun r ↦ N.1 ⟨2 * r.1 + 1, by omega⟩, fun _ _ hr ↦
      N.2 (Fin.le_def.mpr (by have := Fin.le_def.mp hr; dsimp at *; omega))⟩,
    (N.1 ⟨0, by omega⟩ - N.1 ⟨1, by omega⟩,
      fun r ↦ ⟨N.1 ⟨2 * r.1 + 2, by omega⟩ - N.1 ⟨2 * r.1 + 3, by omega⟩, by
        dsimp only
        rw [show (⟨2 * (r.1 + 1) + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * r.1 + 3, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        have h1 := N.2 (Fin.le_def.mpr (show (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)).1 ≤
          (⟨2 * r.1 + 2, by omega⟩ : Fin (2 * k)).1 by dsimp; omega))
        have h2 := N.2 (Fin.le_def.mpr (show (⟨2 * r.1 + 2, by omega⟩ : Fin (2 * k)).1 ≤
          (⟨2 * r.1 + 3, by omega⟩ : Fin (2 * k)).1 by dsimp; omega))
        omega⟩)⟩

private lemma evenChainFiber_ext {k : ℕ} {L₁ L₂ : {L : Fin k → ℕ // Antitone L}} {d₁ d₂ : ℕ}
    {u₁ : EvenInterm k L₁.1} {u₂ : EvenInterm k L₂.1} (hL : L₁ = L₂) (hd : d₁ = d₂)
    (hu : ∀ r, (u₁ r).1 = (u₂ r).1) : (⟨L₁, d₁, u₁⟩ : EvenChainFiber k) = ⟨L₂, d₂, u₂⟩ := by
  subst hL; subst hd; cases funext fun r ↦ Fin.ext (hu r); rfl

private def evenChainEquiv {k : ℕ} (hk : 1 ≤ k) :
    EvenChainFiber k ≃ {N : Fin (2 * k) → ℕ // Antitone N} where
  toFun p := ⟨evenChainVec hk p, evenChainVec_antitone hk p⟩
  invFun := evenChainInv hk
  left_inv := fun ⟨L, d₀, u⟩ ↦ by
    dsimp only [evenChainInv]; refine evenChainFiber_ext
      (Subtype.ext (funext fun r ↦ evenChainVec_odd hk ⟨L, d₀, u⟩ r)) ?_ (fun r ↦ ?_)
    · rw [evenChainVec_zero hk ⟨L, d₀, u⟩, show (⟨1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * (⟨0, hk⟩ : Fin k).1 + 1, by dsimp; omega⟩ from Fin.ext rfl,
        evenChainVec_odd hk ⟨L, d₀, u⟩ ⟨0, hk⟩]; dsimp only; omega
    · dsimp only
      rw [evenChainVec_even_succ hk ⟨L, d₀, u⟩ r, show (⟨2 * r.1 + 3, by omega⟩ : Fin (2 * k)) =
          ⟨2 * (⟨r.1 + 1, by omega⟩ : Fin k).1 + 1, by dsimp; omega⟩ from Fin.ext (by dsimp; omega),
        evenChainVec_odd hk ⟨L, d₀, u⟩ ⟨r.1 + 1, by omega⟩]; dsimp only; omega
  right_inv N := Subtype.ext (funext fun i ↦ by
    dsimp only [evenChainInv]; by_cases hodd : i.1 % 2 = 1
    · let r : Fin k := ⟨i.1 / 2, by omega⟩
      rw [show i = ⟨2 * r.1 + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega), evenChainVec_odd hk]
    · by_cases h0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, evenChainVec_zero hk]
        have hle := N.2 (Fin.le_def.mpr (show (⟨0, by omega⟩ : Fin (2 * k)).1 ≤
          (⟨1, by omega⟩ : Fin (2 * k)).1 by dsimp; omega))
        dsimp at hle ⊢; omega
      · let r : Fin (k - 1) := ⟨i.1 / 2 - 1, by omega⟩
        rw [show i = ⟨2 * r.1 + 2, by omega⟩ from Fin.ext (by dsimp [r]; omega),
          evenChainVec_even_succ hk]
        have hle := N.2 (Fin.le_def.mpr (show (⟨2 * r.1 + 2, by omega⟩ : Fin (2 * k)).1 ≤
          (⟨2 * r.1 + 3, by omega⟩ : Fin (2 * k)).1 by dsimp; omega))
        dsimp at hle ⊢
        rw [show (⟨2 * (r.1 + 1) + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * r.1 + 3, by omega⟩ from
          Fin.ext (by dsimp; omega)]; omega)

private lemma sum_fin_two_mul {k : ℕ} (hk : 1 ≤ k) (f : Fin (2 * k) → ℕ) :
    (∑ i : Fin (2 * k), f i) = f ⟨0, by omega⟩ + (∑ r : Fin (k - 1), f ⟨2 * r.1 + 2, by omega⟩) +
        ∑ r : Fin k, f ⟨2 * r.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => rw [Fin.sum_univ_two]; simp
  | succ m ih =>
    have hstep1 : (∑ i : Fin (2 * (m + 2)), f i) = (∑ i : Fin (2 * (m + 1)), f ⟨i.1, by omega⟩) +
        f ⟨2 * m + 2, by omega⟩ + f ⟨2 * m + 3, by omega⟩ :=
      (Fin.sum_univ_castSucc (n := 2 * m + 3) f).trans (by
        rw [Fin.sum_univ_castSucc (n := 2 * m + 2) (fun i : Fin (2 * m + 3) ↦ f i.castSucc)]; rfl)
    have hstep2 : (∑ r : Fin (m + 1 + 1 - 1), f ⟨2 * r.1 + 2, by omega⟩) =
        (∑ r : Fin (m + 1 - 1), f ⟨2 * r.1 + 2, by omega⟩) + f ⟨2 * m + 2, by omega⟩ :=
      (Fin.sum_univ_castSucc _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) rfl)
    have hstep3 : (∑ r : Fin (m + 1 + 1), f ⟨2 * r.1 + 1, by omega⟩) =
        (∑ r : Fin (m + 1), f ⟨2 * r.1 + 1, by omega⟩) + f ⟨2 * m + 3, by omega⟩ :=
      (Fin.sum_univ_castSucc _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) rfl)
    rw [hstep1, ih (by omega)]; dsimp only; rw [hstep2, hstep3]; omega

private lemma prod_fin_two_mul_sub_one {R : Type*} [CommMonoid R] {k : ℕ} (hk : 1 ≤ k)
    (g : Fin (2 * k - 1) → R) :
    (∏ j : Fin (2 * k - 1), g j) = g ⟨0, by omega⟩ *
      ∏ r : Fin (k - 1), (g ⟨2 * r.1 + 1, by omega⟩ * g ⟨2 * r.1 + 2, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep1 : (∏ j : Fin (2 * (m + 2) - 1), g j) =
        (∏ j : Fin (2 * (m + 1) - 1), g ⟨j.1, by omega⟩) *
          g ⟨2 * m + 1, by omega⟩ * g ⟨2 * m + 2, by omega⟩ :=
      (Fin.prod_univ_castSucc (n := 2 * m + 2) g).trans (by
        rw [Fin.prod_univ_castSucc (n := 2 * m + 1) (fun j : Fin (2 * m + 2) ↦ g j.castSucc)]; rfl)
    have hstep2 :
        (∏ r : Fin (m + 1 + 1 - 1), (g ⟨2 * r.1 + 1, by omega⟩ * g ⟨2 * r.1 + 2, by omega⟩)) =
          (∏ r : Fin (m + 1 - 1), (g ⟨2 * r.1 + 1, by omega⟩ * g ⟨2 * r.1 + 2, by omega⟩)) *
            (g ⟨2 * m + 1, by omega⟩ * g ⟨2 * m + 2, by omega⟩) :=
      (Fin.prod_univ_castSucc _).trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ rfl) rfl)
    rw [hstep1, ih (by omega)]; dsimp only; rw [hstep2]; simp only [mul_assoc]

private lemma prod_neg_qPochhammer_telescope {k : ℕ} (hk : 1 ≤ k) {q : 𝕜} (hq : ‖q‖ < 1)
    (L : Fin k → ℕ) :
    (TauCeti.qPochhammer (-q) q (L ⟨0, by omega⟩))⁻¹ *
        (∏ r : Fin (k - 1), TauCeti.qPochhammer (-q) q (L ⟨r.1, by omega⟩) /
          TauCeti.qPochhammer (-q) q (L ⟨r.1 + 1, by omega⟩)) =
      (TauCeti.qPochhammer (-q) q (L ⟨k - 1, by omega⟩))⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (∏ r : Fin (m + 1 + 1 - 1), TauCeti.qPochhammer (-q) q (L ⟨r.1, by omega⟩) /
          TauCeti.qPochhammer (-q) q (L ⟨r.1 + 1, by omega⟩)) =
        (∏ r : Fin (m + 1 - 1), TauCeti.qPochhammer (-q) q (L ⟨r.1, by omega⟩) /
          TauCeti.qPochhammer (-q) q (L ⟨r.1 + 1, by omega⟩)) *
          (TauCeti.qPochhammer (-q) q (L ⟨m, by omega⟩) /
            TauCeti.qPochhammer (-q) q (L ⟨m + 1, by omega⟩)) :=
      (Fin.prod_univ_castSucc _).trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ rfl) rfl)
    have hih := ih (by omega) (fun r ↦ L ⟨r.1, by omega⟩); dsimp only at hih
    rw [hstep, ← mul_assoc, hih,
      show (⟨m + 1 - 1, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ from rfl,
      show (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ from rfl,
      div_eq_mul_inv, inv_mul_cancel_left₀ (qPochhammer_neg_ne_zero hq _)]

private lemma two_mul_sum_choose_two_succ_sub {k a : ℕ} (ha : a ≤ k) (L : Fin k → ℕ) :
    (∑ r : Fin k, (L r + 1).choose 2) +
        ((∑ r : Fin k, (L r + 1).choose 2) - ∑ r : Fin a, L ⟨r.1, by omega⟩) =
      ((∑ r : Fin k, L r ^ 2) - ∑ r ∈ Finset.univ.filter (·.1 < a), L r) + ∑ r : Fin k, L r := by
  have hflt : (∑ r : Fin a, L ⟨r.1, by omega⟩) = ∑ r ∈ Finset.univ.filter (·.1 < a), L r := by
    let emb : Fin a ↪ Fin k := ⟨fun r ↦ ⟨r.1, by omega⟩, fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)⟩
    have hmap : Finset.univ.map emb = Finset.univ.filter (fun r : Fin k ↦ r.1 < a) := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
    rw [← hmap, Finset.sum_map]; rfl
  have hle1 : (∑ r : Fin a, L ⟨r.1, by omega⟩) ≤ ∑ r : Fin k, (L r + 1).choose 2 := by
    rw [hflt]; exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
      (Finset.sum_le_sum fun _ _ ↦ choose_two_le_add_self _)
  have hle2 : (∑ r ∈ Finset.univ.filter (·.1 < a), L r) ≤ ∑ r : Fin k, L r ^ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
      (Finset.sum_le_sum fun _ _ ↦ by nlinarith)
  have hdouble : 2 * (∑ r : Fin k, (L r + 1).choose 2) =
      (∑ r : Fin k, L r ^ 2) + ∑ r : Fin k, L r := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ two_mul_choose_two_succ (L r),
      Finset.sum_add_distrib]
  omega

private lemma tsum_even_antitone_collapse {k a : ℕ} (hk : 1 ≤ k) (ha : a ≤ k) {q : 𝕜}
    (hq : ‖q‖ < 1) (g : ℕ → 𝕜) {C : ℝ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ C * ‖(TauCeti.qPochhammer q q n)⁻¹‖) :
    (∑' N : {N : Fin (2 * k) → ℕ // Antitone N},
        q ^ ((∑ i : Fin (2 * k), (N.1 i + 1).choose 2) - ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
          (∏ j : Fin (2 * k - 1),
            TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩)) *
          g (N.1 ⟨2 * k - 1, by omega⟩)) =
      TauCeti.qPochhammerInf (-q) q *
        ∑' L : {L : Fin k → ℕ // Antitone L},
          q ^ ((∑ r : Fin k, L.1 r ^ 2) - ∑ r ∈ Finset.univ.filter (·.1 < a), L.1 r) *
            q ^ (∑ r : Fin k, L.1 r) /
            (∏ r : Fin (k - 1),
              TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩)) *
            (g (L.1 ⟨k - 1, by omega⟩) / TauCeti.qPochhammer (-q) q (L.1 ⟨k - 1, by omega⟩)) := by
  let term : {N : Fin (2 * k) → ℕ // Antitone N} → 𝕜 := fun N ↦
    q ^ ((∑ i : Fin (2 * k), (N.1 i + 1).choose 2) - ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
      (∏ j : Fin (2 * k - 1),
        TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩)) *
      g (N.1 ⟨2 * k - 1, by omega⟩)
  have hsum_norm : Summable fun N : {N : Fin (2 * k) → ℕ // Antitone N} ↦ ‖term N‖ := by
    have hbase := ((summable_norm_qBinom_multisum (M := 2 * k) (a := a) (by omega) (by omega) hq
      ).comp_injective (Subtype.val_injective (p := Antitone))).mul_left (max C 0)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbase
    dsimp only [Function.comp_apply, term]
    have hanti : q ^ ((∑ i : Fin (2 * k), (N.1 i + 1).choose 2) -
          ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) / TauCeti.qPochhammer q q (N.1 ⟨0, by omega⟩) *
        (∏ j : Fin (2 * k - 1),
          QAnalogue.qBinom q (N.1 ⟨j.1, by omega⟩) (N.1 ⟨j.1 + 1, by omega⟩)) =
        q ^ ((∑ i : Fin (2 * k), (N.1 i + 1).choose 2) -
          ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) *
        ((TauCeti.qPochhammer q q (N.1 ⟨2 * k - 1, by omega⟩))⁻¹ *
          (∏ j : Fin (2 * k - 1),
            TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩))⁻¹) := by
      rw [div_eq_mul_inv, mul_assoc, prod_qBinom_antitone hq (by omega) N.2, mul_inv]
    rw [hanti, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul]
    have hgN := (hg (N.1 ⟨2 * k - 1, by omega⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
    calc
      _ ≤ ‖q ^ _‖ * ‖(∏ j : Fin (2 * k - 1), _)⁻¹‖ *
            (max C 0 * ‖(TauCeti.qPochhammer q q (N.1 ⟨2 * k - 1, by omega⟩))⁻¹‖) := by gcongr
      _ = _ := by ring
  let e := evenChainEquiv hk
  have he_sum : Summable fun p : EvenChainFiber k ↦ term (e p) :=
    (e.summable_iff.mpr hsum_norm).of_norm
  change (∑' N, term N) = _
  rw [← e.tsum_eq, Summable.tsum_sigma' he_sum.sigma_factor he_sum, ← tsum_mul_left]
  refine tsum_congr fun L ↦ ?_
  rw [(he_sum.sigma_factor L).tsum_prod' (fun _ ↦ Summable.of_finite)]
  have hpoint : ∀ (d₀ : ℕ) (u : EvenInterm k L.1), term (e ⟨L, d₀, u⟩) =
      (q ^ ((L.1 ⟨0, by omega⟩ + d₀ + 1).choose 2) / TauCeti.qPochhammer q q d₀) *
        (∏ r : Fin (k - 1), q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + (u r).1 + 1).choose 2) /
          (TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ - (u r).1) *
            TauCeti.qPochhammer q q (u r).1)) *
        (q ^ ((∑ r : Fin k, (L.1 r + 1).choose 2) - ∑ r : Fin a, L.1 ⟨r.1, by omega⟩) *
          g (L.1 ⟨k - 1, by omega⟩)) := fun d₀ u ↦ by
    dsimp only [term, e, evenChainEquiv, Equiv.coe_fn_mk]
    let p : EvenChainFiber k := ⟨L, d₀, u⟩
    have hexp1 : (∑ i : Fin (2 * k), (evenChainVec hk p i + 1).choose 2) =
        (L.1 ⟨0, by omega⟩ + d₀ + 1).choose 2 +
          (∑ r : Fin (k - 1), (L.1 ⟨r.1 + 1, by omega⟩ + (u r).1 + 1).choose 2) +
          ∑ r : Fin k, (L.1 r + 1).choose 2 := by
      rw [sum_fin_two_mul hk, evenChainVec_zero hk p]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
        (Finset.sum_congr rfl fun r _ ↦ by rw [evenChainVec_even_succ hk p r]))
        (Finset.sum_congr rfl fun r _ ↦ by rw [evenChainVec_odd hk p r])
    have hexp2 : (∑ r : Fin a, evenChainVec hk p ⟨2 * r.1 + 1, by omega⟩) =
        ∑ r : Fin a, L.1 ⟨r.1, by omega⟩ :=
      Finset.sum_congr rfl fun r _ ↦ evenChainVec_odd hk p ⟨r.1, by omega⟩
    have hle : (∑ r : Fin a, L.1 ⟨r.1, by omega⟩) ≤ ∑ r : Fin k, (L.1 r + 1).choose 2 := by
      let emb : Fin a ↪ Fin k := ⟨fun r ↦ ⟨r.1, by omega⟩, fun _ _ h ↦
        Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)⟩
      calc
        (∑ r : Fin a, L.1 ⟨r.1, by omega⟩) = ∑ r ∈ Finset.univ.map emb, L.1 r := by
          rw [Finset.sum_map]; rfl
        _ ≤ ∑ r : Fin k, L.1 r := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ ≤ ∑ r : Fin k, (L.1 r + 1).choose 2 :=
          Finset.sum_le_sum fun _ _ ↦ choose_two_le_add_self _
    have hden : (∏ j : Fin (2 * k - 1), TauCeti.qPochhammer q q
          (evenChainVec hk p ⟨j.1, by omega⟩ - evenChainVec hk p ⟨j.1 + 1, by omega⟩)) =
        TauCeti.qPochhammer q q d₀ * ∏ r : Fin (k - 1),
          (TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ - (u r).1) *
            TauCeti.qPochhammer q q (u r).1) := by
      rw [prod_fin_two_mul_sub_one hk]; congr 1
      · rw [evenChainVec_zero hk p,
          show (⟨1, by omega⟩ : Fin (2 * k)) = ⟨2 * (⟨0, hk⟩ : Fin k).1 + 1, by omega⟩ from rfl,
          evenChainVec_odd hk p ⟨0, hk⟩, Nat.add_sub_cancel_left]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have h3 : (⟨2 * r.1 + 3, by omega⟩ : Fin (2 * k)) =
            ⟨2 * (⟨r.1 + 1, by omega⟩ : Fin k).1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [show (⟨2 * r.1 + 1 + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * r.1 + 2, by omega⟩ from rfl,
          show (⟨2 * r.1 + 2 + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * r.1 + 3, by omega⟩ from rfl,
          evenChainVec_odd hk p ⟨r.1, by omega⟩, evenChainVec_even_succ hk p r, h3,
          evenChainVec_odd hk p ⟨r.1 + 1, by omega⟩, Nat.sub_add_eq, Nat.add_sub_cancel_left]
    have hlast : evenChainVec hk p ⟨2 * k - 1, by omega⟩ = L.1 ⟨k - 1, by omega⟩ := by
      rw [show (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * (⟨k - 1, by omega⟩ : Fin k).1 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        evenChainVec_odd hk p ⟨k - 1, by omega⟩]
    rw [hexp1, hexp2, hden, hlast, Nat.add_sub_assoc hle, pow_add q, pow_add q,
      ← Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib]; ring
  simp_rw [hpoint, tsum_fintype, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (r : Fin (k - 1)) (x : Fin (L.1 ⟨r.1, by omega⟩ -
      L.1 ⟨r.1 + 1, by omega⟩ + 1)) ↦ q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + x.1 + 1).choose 2) /
        (TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ - x.1) *
          TauCeti.qPochhammer q q x.1)),
    mul_assoc, tsum_mul_right, tsum_odd_top hq (L.1 ⟨0, by omega⟩)]
  simp only [← mul_assoc]
  have hinterm : (∏ r : Fin (k - 1), ∑ x : Fin (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ + 1),
        q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + x.1 + 1).choose 2) /
          (TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ - x.1) *
            TauCeti.qPochhammer q q x.1)) =
      (∏ r : Fin (k - 1), q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + 1).choose 2)) *
        (∏ r : Fin (k - 1), TauCeti.qPochhammer (-q) q (L.1 ⟨r.1, by omega⟩) /
          TauCeti.qPochhammer (-q) q (L.1 ⟨r.1 + 1, by omega⟩)) /
        (∏ r : Fin (k - 1),
          TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩)) := by
    have hr : ∀ r : Fin (k - 1),
        (∑ x : Fin (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ + 1),
            q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + x.1 + 1).choose 2) /
              (TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ - x.1) *
                TauCeti.qPochhammer q q x.1)) =
          q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + 1).choose 2) *
            (TauCeti.qPochhammer (-q) q (L.1 ⟨r.1, by omega⟩) /
              TauCeti.qPochhammer (-q) q (L.1 ⟨r.1 + 1, by omega⟩)) /
            TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩) := fun r ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun d ↦ q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + d + 1).choose 2) /
          (TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩ - d) *
            TauCeti.qPochhammer q q d)),
        sum_odd_intermediate hq (L.2 (Fin.le_def.mpr (by dsimp; omega)))]; ring
    rw [Finset.prod_congr rfl fun r _ ↦ hr r, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hpow_comb : q ^ ((L.1 ⟨0, by omega⟩ + 1).choose 2) *
        (∏ r : Fin (k - 1), q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + 1).choose 2)) *
        q ^ ((∑ r : Fin k, (L.1 r + 1).choose 2) - ∑ r : Fin a, L.1 ⟨r.1, by omega⟩) =
      q ^ ((∑ r : Fin k, L.1 r ^ 2) - ∑ r ∈ Finset.univ.filter (·.1 < a), L.1 r) *
        q ^ (∑ r : Fin k, L.1 r) := by
    have hsum_succ : (L.1 ⟨0, by omega⟩ + 1).choose 2 +
        (∑ r : Fin (k - 1), (L.1 ⟨r.1 + 1, by omega⟩ + 1).choose 2) =
        ∑ r : Fin k, (L.1 r + 1).choose 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ rfl)).trans
        (Fin.sum_univ_succ (fun r : Fin (m + 1) ↦ (L.1 r + 1).choose 2)).symm
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_succ, ← pow_add,
      two_mul_sum_choose_two_succ_sub ha L.1, pow_add]
  rw [hinterm]; calc
    _ = TauCeti.qPochhammerInf (-q) q * (q ^ ((L.1 ⟨0, by omega⟩ + 1).choose 2) *
          (∏ r : Fin (k - 1), q ^ ((L.1 ⟨r.1 + 1, by omega⟩ + 1).choose 2)) *
          q ^ ((∑ r : Fin k, (L.1 r + 1).choose 2) - ∑ r : Fin a, L.1 ⟨r.1, by omega⟩)) /
        (∏ r : Fin (k - 1),
          TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩)) *
        (g (L.1 ⟨k - 1, by omega⟩) * ((TauCeti.qPochhammer (-q) q (L.1 ⟨0, by omega⟩))⁻¹ *
          ∏ r : Fin (k - 1), TauCeti.qPochhammer (-q) q (L.1 ⟨r.1, by omega⟩) /
            TauCeti.qPochhammer (-q) q (L.1 ⟨r.1 + 1, by omega⟩))) := by ring
    _ = _ := by rw [hpow_comb, prod_neg_qPochhammer_telescope hk hq L.1]; ring

private lemma tsum_unilateral_jacobi_eval {M a : ℕ} (ha : 2 * a ≤ M) {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' r : ℕ, (-1 : 𝕜) ^ r * q ^ ((M + 2) * r.choose 2 + (M + 1 - a) * r) *
        (1 - q ^ ((a + 1) * (2 * r + 1)))) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 1 - a)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 2)) (q ^ (M + 2)) := by
  let Q : 𝕜 := q ^ (M + 2); let Z : 𝕜 := q ^ (M + 1 - a)
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hq (by omega)
  have hZ : Z ≠ 0 := pow_ne_zero _ hq0
  have hQZ : Q / Z = q ^ (a + 1) := by
    rw [show Q = Z * q ^ (a + 1) by
      dsimp only [Q, Z]; rw [← pow_add, show M + 1 - a + (a + 1) = M + 2 by omega],
      mul_div_cancel_left₀ _ hZ]
  let J : ℤ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * Q ^ (n * (n - 1) / 2) * Z ^ n
  have hJ_sum : Summable J := (QCalculus.summable_norm_jacobi_triple_product hQ hZ).of_norm
  have hJ_nat : Summable fun r : ℕ ↦ J r := hJ_sum.comp_injective Int.ofNat_injective
  have hJ_neg : Summable fun r : ℕ ↦ J (-(r + 1 : ℤ)) := hJ_sum.comp_injective fun _ _ h ↦ by omega
  have hrhs : TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 1 - a)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 2)) (q ^ (M + 2)) = ∑' n : ℤ, J n := by
    dsimp only [J]; rw [QCalculus.tsum_jacobi_triple_product (q := Q) (z := Z) hQ hZ, hQZ]
    dsimp only [Q, Z]; ring
  rw [hrhs, tsum_of_nat_of_neg_add_one hJ_nat hJ_neg, ← hJ_nat.tsum_add hJ_neg]
  refine tsum_congr fun r ↦ ?_
  have hed1 : ((r : ℤ) * ((r : ℤ) - 1)) / 2 = (r.choose 2 : ℤ) := by
    rw [show (r : ℤ) * ((r : ℤ) - 1) = (r.choose 2 : ℤ) * 2 by cases r with
      | zero => simp
      | succ m => have hm := two_mul_choose_two_succ m; zify at hm; push_cast; linarith,
      Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  have hed2 : (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) / 2 =
      ((r.choose 2 + (2 * r + 1) : ℕ) : ℤ) := by
    rw [show (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) = ((r.choose 2 + (2 * r + 1) : ℕ) : ℤ) * 2 by
      cases r with
      | zero => norm_num
      | succ m => have hm := two_mul_choose_two_succ m; zify at hm; push_cast; linarith,
      Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  have hsign : (-1 : 𝕜) ^ (-(r + 1 : ℤ)) = -((-1 : 𝕜) ^ r) := by
    rw [show (-(r + 1 : ℤ)) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    exact inv_eq_of_mul_eq_one_right (by
      rw [pow_succ, show (-1 : 𝕜) ^ r * -1 * -((-1 : 𝕜) ^ r) = ((-1 : 𝕜) * -1) ^ r by
        rw [mul_pow]; ring, show (-1 : 𝕜) * -1 = 1 by ring, one_pow])
  have hpos : J r = (-1 : 𝕜) ^ r * q ^ ((M + 2) * r.choose 2 + (M + 1 - a) * r) := by
    dsimp only [J, Q, Z]
    rw [hed1, zpow_natCast, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have hneg : J (-(r + 1 : ℤ)) = -((-1 : 𝕜) ^ r) * q ^ ((M + 2) * r.choose 2 + (M + 1 - a) * r) *
      q ^ ((a + 1) * (2 * r + 1)) := by
    dsimp only [J]
    rw [hsign, hed2, zpow_natCast, show (-(r + 1 : ℤ)) = -((r + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_add Q]
    have hQodd : Q ^ (2 * r + 1) * (Z ^ (r + 1))⁻¹ =
        q ^ ((M + 1 - a) * r) * q ^ ((a + 1) * (2 * r + 1)) := by
      have hfac : Q ^ (2 * r + 1) =
          q ^ ((M + 1 - a) * r) * q ^ ((a + 1) * (2 * r + 1)) * Z ^ (r + 1) := by
        dsimp only [Q, Z]; rw [← pow_mul, ← pow_mul, show (M + 2) * (2 * r + 1) =
          (M + 1 - a) * r + (a + 1) * (2 * r + 1) + (M + 1 - a) * (r + 1) by
            rw [show M + 2 = (M + 1 - a) + (a + 1) by omega]; ring, pow_add, pow_add]
      rw [hfac, mul_inv_cancel_right₀ (pow_ne_zero _ hZ)]
    calc
      _ = -((-1 : 𝕜) ^ r) * Q ^ r.choose 2 * (Q ^ (2 * r + 1) * (Z ^ (r + 1))⁻¹) := by ring
      _ = -((-1 : 𝕜) ^ r) * q ^ ((M + 2) * r.choose 2) *
            (q ^ ((M + 1 - a) * r) * q ^ ((a + 1) * (2 * r + 1))) := by
          rw [hQodd]; dsimp only [Q]; rw [← pow_mul]
      _ = _ := by rw [mul_assoc (-((-1 : 𝕜) ^ r)), ← mul_assoc (q ^ _), ← pow_add]; ring
  rw [hpos, hneg]; ring

private lemma sq_eq_two_mul_choose_two_add (r : ℕ) : r ^ 2 = 2 * r.choose 2 + r := by
  cases r with | zero => simp | succ s => have h := two_mul_choose_two_succ s; nlinarith

private lemma bailey_quad_sub_eq {k a : ℕ} (ha : a ≤ k) (r : ℕ) :
    k * r ^ 2 - a * r = 2 * k * r.choose 2 + (k - a) * r := by
  rw [show k * r ^ 2 = 2 * k * r.choose 2 + k * r by rw [sq_eq_two_mul_choose_two_add r]; ring,
    Nat.add_sub_assoc (Nat.mul_le_mul_right r ha), ← Nat.sub_mul]

private lemma pentagonal_upper_eq (r : ℕ) : r * (3 * r + 1) / 2 = 3 * r.choose 2 + 2 * r := by
  rw [show r * (3 * r + 1) = (3 * r.choose 2 + 2 * r) * 2 by
      calc r * (3 * r + 1) = 3 * r ^ 2 + r := by ring
        _ = 3 * (2 * r.choose 2 + r) + r := by rw [sq_eq_two_mul_choose_two_add r]
        _ = (3 * r.choose 2 + 2 * r) * 2 := by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]

private lemma bailey_chain_to_jacobi_rhs {k a M : ℕ} (hk : 1 ≤ k) (ha : a ≤ k) (haM : 2 * a ≤ M)
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {α β : ℕ → 𝕜}
    (hpair : QCalculus.IsBaileyPair q q α β) (e : ℕ → ℕ)
    (hα_eq : ∀ r : ℕ, α r = (-1 : 𝕜) ^ r * q ^ e r * (1 - q ^ (2 * r + 1)) / (1 - q))
    (hexp : ∀ r : ℕ, k * r + (k * r ^ 2 - a * r) + e r = (M + 2) * r.choose 2 + (M + 1 - a) * r) :
    TauCeti.qPochhammerInf (-q) q *
        (∑' L : {L : Fin k → ℕ // Antitone L},
          q ^ ((∑ r : Fin k, L.1 r ^ 2) - ∑ r ∈ Finset.univ.filter (·.1 < a), L.1 r) *
            q ^ (∑ r : Fin k, L.1 r) /
            (∏ r : Fin (k - 1),
              TauCeti.qPochhammer q q (L.1 ⟨r.1, by omega⟩ - L.1 ⟨r.1 + 1, by omega⟩)) *
            β (L.1 ⟨k - 1, by omega⟩)) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 1 - a)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 2)) (q ^ (M + 2)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hα_sum : Summable fun r : ℕ ↦ ‖α r‖ * (‖q‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - a * r)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg q) _))) (fun r ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 * ‖(1 - q)⁻¹‖))
    rw [hα_eq r, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_pow]
    have hsub2 : ‖1 - q ^ (2 * r + 1)‖ ≤ 2 := (norm_sub_le 1 (q ^ (2 * r + 1))).trans (by
      rw [norm_one, norm_pow]; have := pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)
      linarith)
    have hpow_le : ‖q‖ ^ e r * (‖q‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - a * r)) ≤ ‖q‖ ^ r := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
        (by have := Nat.le_mul_of_pos_left r hk; omega)
    calc
      _ = (‖1 - q ^ (2 * r + 1)‖ * ‖(1 - q)⁻¹‖) *
            (‖q‖ ^ e r * (‖q‖ ^ (k * r) * ‖q‖ ^ (k * r ^ 2 - a * r))) := by ring
      _ ≤ (2 * ‖(1 - q)⁻¹‖) * ‖q‖ ^ r := by gcongr
  rw [QCalculus.tsum_bailey_lattice_chain hk ha hpair hq hqinf hα_sum]
  have hterm : ∀ r : ℕ, q ^ (k * r) * q ^ (k * r ^ 2 - a * r) *
        ((1 - q ^ (a + 1) * q ^ (2 * r * (a + 1))) / (1 - q * q ^ (2 * r))) * α r =
      (-1 : 𝕜) ^ r * q ^ ((M + 2) * r.choose 2 + (M + 1 - a) * r) *
        (1 - q ^ ((a + 1) * (2 * r + 1))) * (1 - q)⁻¹ := fun r ↦ by
    have h1q_odd : 1 - q ^ (2 * r + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hlt := norm_pow_lt_one_of_pos hq (show 0 < 2 * r + 1 by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hq_comb : q ^ (k * r) * q ^ (k * r ^ 2 - a * r) * q ^ e r =
        q ^ ((M + 2) * r.choose 2 + (M + 1 - a) * r) := by rw [← pow_add, ← pow_add, hexp r]
    rw [hα_eq r, show 1 - q * q ^ (2 * r) = 1 - q ^ (2 * r + 1) by rw [← pow_succ'],
      show q ^ (a + 1) * q ^ (2 * r * (a + 1)) = q ^ ((a + 1) * (2 * r + 1)) by
        rw [← pow_add, show a + 1 + 2 * r * (a + 1) = (a + 1) * (2 * r + 1) by ring],
      div_eq_mul_inv _ (1 - q ^ (2 * r + 1)), div_eq_mul_inv _ (1 - q)]
    calc
      _ = (-1 : 𝕜) ^ r * (q ^ (k * r) * q ^ (k * r ^ 2 - a * r) * q ^ e r) *
            (1 - q ^ ((a + 1) * (2 * r + 1))) *
            ((1 - q ^ (2 * r + 1))⁻¹ * (1 - q ^ (2 * r + 1))) * (1 - q)⁻¹ := by ring
      _ = _ := by rw [hq_comb, inv_mul_cancel₀ h1q_odd, mul_one]
  rw [tsum_congr hterm, tsum_mul_right, tsum_unilateral_jacobi_eval haM hq hq0,
    QCalculus.qPochhammerInf_neg_eq_inv_odd hq, div_eq_mul_inv,
    TauCeti.qPochhammerInf_eq_mul_shift hq q, mul_inv, mul_inv]; ring

/-- Even-modulus Andrews identity in increment-sum form (repaired Theorem 5.6 / `\eqref{eq:And-1.9}`
of `arXiv:2209.07713` with the triangular-number exponent summed over all `2 * m` indices). -/
theorem andrews_even_increment_sum {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' d : Fin (2 * m) → ℕ,
        q ^ ((∑ i : Fin (2 * m), (QCalculus.suffixSum d i + 1).choose 2) -
            ∑ r : Fin a, QCalculus.suffixSum d ⟨2 * r.1 + 1, by omega⟩) /
          (∏ i : Fin (2 * m), TauCeti.qPochhammer q q (d i))) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (2 * m + 2)) *
        TauCeti.qPochhammerInf (q ^ (2 * m + 1 - a)) (q ^ (2 * m + 2)) *
        TauCeti.qPochhammerInf (q ^ (2 * m + 2)) (q ^ (2 * m + 2)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [increment_sum_zero (by omega) (by omega), zero_pow (by omega), zero_pow (by omega),
      zero_pow (by omega), zero_pow two_ne_zero]; simp
  · have hnorm_inv : ∀ n : ℕ,
        ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ 1 * ‖(TauCeti.qPochhammer q q n)⁻¹‖ := fun _ ↦ by
      rw [one_mul]
    rw [tsum_increment_eq_antitone_div (by omega) (by omega) q]
    have hcongr : ∀ N : {N : Fin (2 * m) → ℕ // Antitone N},
        q ^ ((∑ i : Fin (2 * m), (N.1 i + 1).choose 2) -
            ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
          (TauCeti.qPochhammer q q (N.1 ⟨2 * m - 1, by omega⟩) *
            ∏ j : Fin (2 * m - 1),
              TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩)) =
        q ^ ((∑ i : Fin (2 * m), (N.1 i + 1).choose 2) -
            ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
          (∏ j : Fin (2 * m - 1),
            TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩)) *
          (TauCeti.qPochhammer q q (N.1 ⟨2 * m - 1, by omega⟩))⁻¹ := fun _ ↦ by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [tsum_congr hcongr, tsum_even_antitone_collapse hm ha hq
      (fun n ↦ (TauCeti.qPochhammer q q n)⁻¹) (C := 1) hnorm_inv]
    have hbeta : ∀ n : ℕ,
        (TauCeti.qPochhammer q q n)⁻¹ / TauCeti.qPochhammer (-q) q n = evenModulusBeta q n :=
      fun n ↦ by rw [evenModulusBeta_apply, QCalculus.qPochhammer_sq_sq q q n, mul_inv,
        div_eq_mul_inv]
    simp_rw [hbeta]; exact bailey_chain_to_jacobi_rhs hm ha (by omega) hq hq0
      (isBaileyPair_evenModulus (qPochhammer_self_ne_zero hq)) (fun r ↦ r ^ 2)
      (evenModulusAlpha_apply q) fun r ↦ by
        rw [bailey_quad_sub_eq ha r, sq_eq_two_mul_choose_two_add r,
          show m * r + (2 * m * r.choose 2 + (m - a) * r) + (2 * r.choose 2 + r) =
            (2 * m + 2) * r.choose 2 + (m - a + m + 1) * r by ring,
          show m - a + m + 1 = 2 * m + 1 - a by omega]

/-- Even-modulus Andrews $q$-binomial multisum identity (repaired Theorem 5.6 / `\eqref{eq:And-1.9}`
of `arXiv:2209.07713`). -/
theorem andrews_even_multisum {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' N : Fin (2 * m) → ℕ,
        q ^ ((∑ i : Fin (2 * m), (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (2 * m - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (2 * m + 2)) *
        TauCeti.qPochhammerInf (q ^ (2 * m + 1 - a)) (q ^ (2 * m + 2)) *
        TauCeti.qPochhammerInf (q ^ (2 * m + 2)) (q ^ (2 * m + 2)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  rw [tsum_qBinom_multisum_eq_increment_sum (by omega) (by omega) hq,
    andrews_even_increment_sum hm ha hq]

private def oddPeelVec {k : ℕ} (M : Fin (2 * k) → ℕ) (s : ℕ) (i : Fin (2 * k + 1)) : ℕ :=
  if _hi : i.1 < 2 * k then M ⟨i.1, _hi⟩ else s

private lemma oddPeelVec_lt {k : ℕ} (M : Fin (2 * k) → ℕ) (s : ℕ) {i : Fin (2 * k + 1)}
    (hi : i.1 < 2 * k) : oddPeelVec M s i = M ⟨i.1, hi⟩ := by
  simp only [oddPeelVec, hi, ↓reduceDIte]

private lemma oddPeelVec_last {k : ℕ} (M : Fin (2 * k) → ℕ) (s : ℕ) :
    oddPeelVec M s ⟨2 * k, by omega⟩ = s := by simp only [oddPeelVec, lt_irrefl, ↓reduceDIte]

private lemma odd_antitone_peel_last {k a : ℕ} (hk : 1 ≤ k) (ha : a ≤ k) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' N : {N : Fin (2 * k + 1) → ℕ // Antitone N},
        q ^ ((∑ i : Fin (2 * k + 1), (N.1 i + 1).choose 2) -
            ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
          (TauCeti.qPochhammer q q (N.1 ⟨2 * k, by omega⟩) *
            ∏ j : Fin (2 * k),
              TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩))) =
      ∑' M : {M : Fin (2 * k) → ℕ // Antitone M},
        q ^ ((∑ i : Fin (2 * k), (M.1 i + 1).choose 2) -
            ∑ r : Fin a, M.1 ⟨2 * r.1 + 1, by omega⟩) /
          (∏ j : Fin (2 * k - 1),
            TauCeti.qPochhammer q q (M.1 ⟨j.1, by omega⟩ - M.1 ⟨j.1 + 1, by omega⟩)) *
          (TauCeti.qPochhammer (-q) q (M.1 ⟨2 * k - 1, by omega⟩) /
            TauCeti.qPochhammer q q (M.1 ⟨2 * k - 1, by omega⟩)) := by
  let term : {N : Fin (2 * k + 1) → ℕ // Antitone N} → 𝕜 := fun N ↦
    q ^ ((∑ i : Fin (2 * k + 1), (N.1 i + 1).choose 2) -
        ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
      (TauCeti.qPochhammer q q (N.1 ⟨2 * k, by omega⟩) *
        ∏ j : Fin (2 * k),
          TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩))
  have hsum : Summable term := by
    refine (((summable_norm_qBinom_multisum (M := 2 * k + 1) (a := a) (by omega) (by omega) hq
      ).comp_injective Subtype.val_injective).of_norm).congr fun N ↦ ?_
    dsimp only [Function.comp_apply, term]
    rw [div_eq_mul_inv, mul_assoc, prod_qBinom_antitone hq (by omega) N.2, ← div_eq_mul_inv]; rfl
  let e : (Σ M : {M : Fin (2 * k) → ℕ // Antitone M}, Fin (M.1 ⟨2 * k - 1, by omega⟩ + 1)) ≃
      {N : Fin (2 * k + 1) → ℕ // Antitone N} :=
    { toFun := fun ⟨M, s⟩ ↦ ⟨oddPeelVec M.1 s.1, fun i₁ i₂ hij ↦ by
        have hij' : i₁.1 ≤ i₂.1 := Fin.le_def.mp hij
        by_cases h₂ : i₂.1 < 2 * k
        · have h₁ : i₁.1 < 2 * k := by omega
          rw [oddPeelVec_lt M.1 s.1 h₁, oddPeelVec_lt M.1 s.1 h₂]
          exact M.2 (Fin.le_def.mpr hij')
        · have hi₂ : i₂ = ⟨2 * k, by omega⟩ := by
            apply Fin.ext; dsimp; have hi2 := i₂.2; omega
          rw [hi₂, oddPeelVec_last]
          by_cases h₁ : i₁.1 < 2 * k
          · rw [oddPeelVec_lt M.1 s.1 h₁]
            have hs : s.1 ≤ M.1 ⟨2 * k - 1, by omega⟩ := Nat.lt_succ_iff.mp s.2
            have hM : M.1 ⟨2 * k - 1, by omega⟩ ≤ M.1 ⟨i₁.1, h₁⟩ :=
              M.2 (Fin.le_def.mpr (by dsimp; omega))
            omega
          · have hi₁ : i₁ = ⟨2 * k, by omega⟩ := by apply Fin.ext; dsimp; have hi1 := i₁.2; omega
            rw [hi₁, oddPeelVec_last]⟩
      invFun := fun N ↦
        ⟨⟨fun i ↦ N.1 ⟨i.1, by omega⟩, fun _ _ h ↦ N.2 (Fin.le_def.mpr (Fin.le_def.mp h))⟩,
          ⟨N.1 ⟨2 * k, by omega⟩, Nat.lt_succ_of_le (N.2 (Fin.le_def.mpr (by dsimp; omega)))⟩⟩
      left_inv := fun ⟨M, s⟩ ↦ by
        refine Sigma.ext (Subtype.ext (funext fun i ↦ oddPeelVec_lt M.1 s.1 i.2))
          ((Fin.heq_ext_iff ?_).mpr (oddPeelVec_last M.1 s.1))
        dsimp only; rw [oddPeelVec_lt M.1 s.1 (show 2 * k - 1 < 2 * k by omega)]
      right_inv := fun N ↦ Subtype.ext (funext fun i ↦ by
        dsimp only; by_cases hi : i.1 < 2 * k
        · exact oddPeelVec_lt _ _ hi
        · have hi' : i = ⟨2 * k, by omega⟩ := by apply Fin.ext; dsimp; have hi2 := i.2; omega
          rw [hi', oddPeelVec_last]) }
  have he_sum : Summable fun p ↦ term (e p) := e.summable_iff.mpr hsum
  change (∑' N, term N) = _; rw [← e.tsum_eq, he_sum.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun M ↦ ?_; rw [tsum_fintype]
  have hle : (∑ r : Fin a, M.1 ⟨2 * r.1 + 1, by omega⟩) ≤
      ∑ i : Fin (2 * k), (M.1 i + 1).choose 2 := by
    let emb : Fin a ↪ Fin (2 * k) := ⟨fun r ↦ ⟨2 * r.1 + 1, by omega⟩, fun _ _ h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)⟩
    calc
      (∑ r : Fin a, M.1 ⟨2 * r.1 + 1, by omega⟩) = ∑ i ∈ Finset.univ.map emb, M.1 i := by
        rw [Finset.sum_map]; rfl
      _ ≤ ∑ i : Fin (2 * k), M.1 i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ ∑ i : Fin (2 * k), (M.1 i + 1).choose 2 :=
        Finset.sum_le_sum fun _ _ ↦ choose_two_le_add_self _
  have hs_eq : ∀ s : Fin (M.1 ⟨2 * k - 1, by omega⟩ + 1), term (e ⟨M, s⟩) =
      q ^ ((∑ i : Fin (2 * k), (M.1 i + 1).choose 2) -
          ∑ r : Fin a, M.1 ⟨2 * r.1 + 1, by omega⟩) /
        (∏ j : Fin (2 * k - 1),
          TauCeti.qPochhammer q q (M.1 ⟨j.1, by omega⟩ - M.1 ⟨j.1 + 1, by omega⟩)) *
        (q ^ ((s.1 + 1).choose 2) /
          (TauCeti.qPochhammer q q (M.1 ⟨2 * k - 1, by omega⟩ - s.1) *
            TauCeti.qPochhammer q q s.1)) := fun s ↦ by
    dsimp only [term, e, Equiv.coe_fn_mk]
    have hsum1 : (∑ i : Fin (2 * k + 1), (oddPeelVec M.1 s.1 i + 1).choose 2) =
        (∑ i : Fin (2 * k), (M.1 i + 1).choose 2) + (s.1 + 1).choose 2 := by
      rw [Fin.sum_univ_castSucc]; exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ ↦ by rw [oddPeelVec_lt M.1 s.1 i.2]; rfl)
        (by rw [show Fin.last (2 * k) = ⟨2 * k, by omega⟩ from rfl, oddPeelVec_last])
    have hsum2 : (∑ r : Fin a, oddPeelVec M.1 s.1 ⟨2 * r.1 + 1, by omega⟩) =
        ∑ r : Fin a, M.1 ⟨2 * r.1 + 1, by omega⟩ :=
      Finset.sum_congr rfl fun r _ ↦ oddPeelVec_lt M.1 s.1 (show 2 * r.1 + 1 < 2 * k by omega)
    have hprod : (∏ j : Fin (2 * k), TauCeti.qPochhammer q q
          (oddPeelVec M.1 s.1 ⟨j.1, by omega⟩ - oddPeelVec M.1 s.1 ⟨j.1 + 1, by omega⟩)) =
        (∏ j : Fin (2 * k - 1),
          TauCeti.qPochhammer q q (M.1 ⟨j.1, by omega⟩ - M.1 ⟨j.1 + 1, by omega⟩)) *
          TauCeti.qPochhammer q q (M.1 ⟨2 * k - 1, by omega⟩ - s.1) := by
      obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 * k := ⟨2 * k - 1, by omega⟩
      let L : Fin (n + 1) → 𝕜 := fun j ↦ TauCeti.qPochhammer q q
        (oddPeelVec M.1 s.1 ⟨j.1, by omega⟩ - oddPeelVec M.1 s.1 ⟨j.1 + 1, by omega⟩)
      have hL1 : (∏ j : Fin (2 * k), TauCeti.qPochhammer q q
            (oddPeelVec M.1 s.1 ⟨j.1, by omega⟩ - oddPeelVec M.1 s.1 ⟨j.1 + 1, by omega⟩)) =
          ∏ i : Fin (n + 1), L i := by
        rw [← (finCongr hn).prod_comp]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
      have hL2 : (∏ i : Fin n, L i.castSucc) = ∏ j : Fin (2 * k - 1),
          TauCeti.qPochhammer q q (M.1 ⟨j.1, by omega⟩ - M.1 ⟨j.1 + 1, by omega⟩) := by
        rw [← (finCongr (by omega : 2 * k - 1 = n)).prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [L]
        rw [oddPeelVec_lt M.1 s.1 (show (j.1 : ℕ) < 2 * k by omega),
          oddPeelVec_lt M.1 s.1 (show (j.1 : ℕ) + 1 < 2 * k by omega)]; rfl
      have hL3 : L (Fin.last n) = TauCeti.qPochhammer q q (M.1 ⟨2 * k - 1, by omega⟩ - s.1) := by
        have hn1 : (Fin.last n).1 < 2 * k := by dsimp; omega
        dsimp only [L]; rw [oddPeelVec_lt M.1 s.1 hn1,
          show (⟨(Fin.last n).1 + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ from
            Fin.ext (by simp [hn]),
          oddPeelVec_last]
        exact congrArg (fun idx ↦ TauCeti.qPochhammer q q (M.1 idx - s.1))
          (Fin.ext (by dsimp; omega))
      rw [hL1, Fin.prod_univ_castSucc, hL2, hL3]
    rw [hsum1, hsum2, hprod, oddPeelVec_last, Nat.sub_add_comm hle, pow_add q]; ring
  have hodd := sum_odd_intermediate hq (Nat.zero_le (M.1 ⟨2 * k - 1, by omega⟩))
  simp only [Nat.sub_zero, zero_add] at hodd
  rw [Finset.sum_congr rfl fun s _ ↦ hs_eq s, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun d ↦ q ^ ((d + 1).choose 2) /
      (TauCeti.qPochhammer q q (M.1 ⟨2 * k - 1, by omega⟩ - d) * TauCeti.qPochhammer q q d)),
    hodd]; simp

/-- Odd-modulus Kim--Yee identity in increment-sum form (repaired Theorem 5.7 / `\eqref{eq:KY-1.2}`
of `arXiv:2209.07713` with the triangular-number exponent summed over all `2 * m - 1` indices). -/
theorem kim_yee_odd_increment_sum {m a : ℕ} (hm : 1 ≤ m) (ha : a + 1 ≤ m) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' d : Fin (2 * m - 1) → ℕ,
        q ^ ((∑ i : Fin (2 * m - 1), (QCalculus.suffixSum d i + 1).choose 2) -
            ∑ r : Fin a, QCalculus.suffixSum d ⟨2 * r.1 + 1, by omega⟩) /
          (∏ i : Fin (2 * m - 1), TauCeti.qPochhammer q q (d i))) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (2 * m + 1)) *
        TauCeti.qPochhammerInf (q ^ (2 * m - a)) (q ^ (2 * m + 1)) *
        TauCeti.qPochhammerInf (q ^ (2 * m + 1)) (q ^ (2 * m + 1)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [increment_sum_zero (by omega) (by omega), zero_pow (by omega), zero_pow (by omega),
      zero_pow (by omega), zero_pow two_ne_zero]; simp
  · by_cases hm1 : m = 1
    · subst hm1; obtain rfl : a = 0 := by omega
      let e1 : ℕ ≃ (Fin 1 → ℕ) :=
        { toFun := fun n _ ↦ n, invFun := fun d ↦ d 0
          left_inv := fun _ ↦ rfl, right_inv := fun d ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
      have hlhs : (∑' d : Fin 1 → ℕ,
            q ^ ((∑ i : Fin 1, (QCalculus.suffixSum d i + 1).choose 2) -
                ∑ r : Fin 0, QCalculus.suffixSum d ⟨2 * r.1 + 1, by omega⟩) /
              (∏ i : Fin 1, TauCeti.qPochhammer q q (d i))) =
          TauCeti.qPochhammerInf (-q) q := by
        rw [← e1.tsum_eq]
        have hcongr : ∀ n : ℕ,
            q ^ ((∑ i : Fin 1, (QCalculus.suffixSum (e1 n) i + 1).choose 2) -
                ∑ r : Fin 0, QCalculus.suffixSum (e1 n) ⟨2 * r.1 + 1, by omega⟩) /
              (∏ i : Fin 1, TauCeti.qPochhammer q q (e1 n i)) =
            q ^ ((0 + n + 1).choose 2) / TauCeti.qPochhammer q q n := fun n ↦ by
          have hsuf : QCalculus.suffixSum (e1 n) ⟨0, by omega⟩ = n := by
            simpa [e1] using suffixSum_zero_eq_sum (M := 1) le_rfl (e1 n)
          rw [Fin.sum_univ_one, Fin.prod_univ_one, show (∑ r : Fin 0,
              QCalculus.suffixSum (e1 n) ⟨2 * r.1 + 1, by omega⟩) = 0 from rfl,
            Nat.sub_zero, show (0 : Fin 1) = ⟨0, by omega⟩ from rfl, hsuf, zero_add]; rfl
        rw [tsum_congr hcongr, tsum_odd_top hq 0]; simp
      have hc := (QCalculus.qPochhammerInf_eq_mul_cube q hq).symm
      rw [← sq q, show q * q ^ 2 = q ^ 3 by ring] at hc
      change (∑' d : Fin 1 → ℕ, _) =
        TauCeti.qPochhammerInf (q ^ 1) (q ^ 3) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 3) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) /
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2))
      rw [hlhs, pow_one, hc, QCalculus.qPochhammerInf_neg_eq_inv_odd hq, div_eq_mul_inv, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq), one_mul]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk : 1 ≤ k := by omega
      have hak : a ≤ k := by omega
      change (∑' d : Fin (2 * k + 1) → ℕ,
            q ^ ((∑ i : Fin (2 * k + 1), (QCalculus.suffixSum d i + 1).choose 2) -
                ∑ r : Fin a, QCalculus.suffixSum d ⟨2 * r.1 + 1, by omega⟩) /
              (∏ i : Fin (2 * k + 1), TauCeti.qPochhammer q q (d i))) =
          TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (2 * k + 3)) *
            TauCeti.qPochhammerInf (q ^ (2 * k + 2 - a)) (q ^ (2 * k + 3)) *
            TauCeti.qPochhammerInf (q ^ (2 * k + 3)) (q ^ (2 * k + 3)) /
            (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2))
      have hsub2 : (∑' N : {N : Fin (2 * k + 1) → ℕ // Antitone N},
            q ^ ((∑ i : Fin (2 * k + 1), (N.1 i + 1).choose 2) -
                ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
              (TauCeti.qPochhammer q q (N.1 ⟨2 * k + 1 - 1, by omega⟩) * ∏ j : Fin (2 * k + 1 - 1),
                TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩))) =
          ∑' N : {N : Fin (2 * k + 1) → ℕ // Antitone N},
            q ^ ((∑ i : Fin (2 * k + 1), (N.1 i + 1).choose 2) -
                ∑ r : Fin a, N.1 ⟨2 * r.1 + 1, by omega⟩) /
              (TauCeti.qPochhammer q q (N.1 ⟨2 * k, by omega⟩) * ∏ j : Fin (2 * k),
                TauCeti.qPochhammer q q (N.1 ⟨j.1, by omega⟩ - N.1 ⟨j.1 + 1, by omega⟩)) := rfl
      rw [tsum_increment_eq_antitone_div (M := 2 * k + 1) (a := a) (by omega) (by omega) q,
        hsub2, odd_antitone_peel_last hk hak hq, tsum_even_antitone_collapse hk hak hq
          (fun n ↦ TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer q q n)
          (C := Real.exp (‖-q‖ / (1 - ‖q‖))) fun n ↦ by
            rw [div_eq_mul_inv, norm_mul]
            exact mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp (-q) hq n)
              (norm_nonneg _)]
      have hbeta : ∀ n : ℕ, (TauCeti.qPochhammer (-q) q n / TauCeti.qPochhammer q q n) /
          TauCeti.qPochhammer (-q) q n = QCalculus.slaterPentagonalBeta q n := fun n ↦ by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm,
          mul_inv_cancel₀ (qPochhammer_neg_ne_zero hq n), one_mul,
          QCalculus.slaterPentagonalBeta_def]
      simp_rw [hbeta]; exact bailey_chain_to_jacobi_rhs hk hak (M := 2 * k + 1) (by omega) hq hq0
        (QCalculus.isBaileyPair_slaterPentagonal (qPochhammer_self_ne_zero hq))
        (fun r ↦ r * (3 * r + 1) / 2) (QCalculus.slaterPentagonalAlpha_def q) fun r ↦ by
          rw [bailey_quad_sub_eq hak r, pentagonal_upper_eq r,
            show k * r + (2 * k * r.choose 2 + (k - a) * r) + (3 * r.choose 2 + 2 * r) =
              (2 * k + 3) * r.choose 2 + (k - a + k + 2) * r by ring,
            show k - a + k + 2 = 2 * k + 2 - a by omega]

/-- Odd-modulus Kim--Yee $q$-binomial multisum identity (repaired Theorem 5.7 / `\eqref{eq:KY-1.2}`
of `arXiv:2209.07713`). -/
theorem kim_yee_odd_multisum {m a : ℕ} (hm : 1 ≤ m) (ha : a + 1 ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' N : Fin (2 * m - 1) → ℕ,
        q ^ ((∑ i : Fin (2 * m - 1), (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (2 * m - 2), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (2 * m + 1)) *
        TauCeti.qPochhammerInf (q ^ (2 * m - a)) (q ^ (2 * m + 1)) *
        TauCeti.qPochhammerInf (q ^ (2 * m + 1)) (q ^ (2 * m + 1)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  have hprod : ∀ N : Fin (2 * m - 1) → ℕ,
      (∏ j : Fin (2 * m - 2), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) =
        ∏ j : Fin (2 * m - 1 - 1),
          QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := fun N ↦ by
    rw [← (finCongr (show 2 * m - 2 = 2 * m - 1 - 1 by omega)).prod_comp]; rfl
  simp_rw [hprod]
  rw [tsum_qBinom_multisum_eq_increment_sum (M := 2 * m - 1) (by omega) (by omega) hq,
    kim_yee_odd_increment_sum hm ha hq]

/-- Unified $M$-fold $q$-binomial multisum evaluation for arbitrary `1 ≤ M` and `2 * a ≤ M`,
combining `andrews_even_multisum` (even `M`) and `kim_yee_odd_multisum` (odd `M`). -/
theorem multisum_no_shift_eval {M a : ℕ} (hM : 1 ≤ M) (ha : 2 * a ≤ M) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' N : Fin M → ℕ,
        q ^ ((∑ i : Fin M, (N i + 1).choose 2) - ∑ r : Fin a, N ⟨2 * r.1 + 1, by omega⟩) /
          TauCeti.qPochhammer q q (N ⟨0, by omega⟩) *
          ∏ j : Fin (M - 1), QAnalogue.qBinom q (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) =
      TauCeti.qPochhammerInf (q ^ (a + 1)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 1 - a)) (q ^ (M + 2)) *
        TauCeti.qPochhammerInf (q ^ (M + 2)) (q ^ (M + 2)) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) := by
  rcases Nat.even_or_odd' M with ⟨m, rfl | rfl⟩
  · exact andrews_even_multisum (by omega) (by omega) hq
  · exact kim_yee_odd_multisum (m := m + 1) (a := a) (by omega) (by omega) hq

end MultisumProofs

/-! ### Counterexamples to the printed upper summation limits in `arXiv:2209.07713` -/

private lemma tsum_lt_trunc_exponent {K M : ℕ} (hK : 1 ≤ K) (hKM : K < M) :
    Summable (fun N : Fin M → ℕ ↦
      (1 / 2 : ℝ) ^ (∑ i : Fin K, (N ⟨i.1, by omega⟩ + 1).choose 2) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) (N ⟨0, by omega⟩) *
        ∏ j : Fin (M - 1), QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) ∧
    (∑' N : Fin M → ℕ,
        (1 / 2 : ℝ) ^ (∑ i : Fin M, (N i + 1).choose 2) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (N ⟨0, by omega⟩) *
          ∏ j : Fin (M - 1),
            QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) <
      ∑' N : Fin M → ℕ,
        (1 / 2 : ℝ) ^ (∑ i : Fin K, (N ⟨i.1, by omega⟩ + 1).choose 2) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (N ⟨0, by omega⟩) *
          ∏ j : Fin (M - 1),
            QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := by
  have hM : 1 ≤ M := by omega
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  let w : (Fin M → ℕ) → ℝ := fun N ↦ (TauCeti.qPochhammer (1 / 2) (1 / 2) (N ⟨0, by omega⟩))⁻¹ *
    ∏ j : Fin (M - 1), QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)
  let fFull : (Fin M → ℕ) → ℝ := fun N ↦ (1 / 2 : ℝ) ^ (∑ i : Fin M, (N i + 1).choose 2) * w N
  let fTrunc : (Fin M → ℕ) → ℝ :=
    fun N ↦ (1 / 2 : ℝ) ^ (∑ i : Fin K, (N ⟨i.1, by omega⟩ + 1).choose 2) * w N
  have hconv : ∀ (e : (Fin M → ℕ) → ℕ) (N : Fin M → ℕ), (1 / 2 : ℝ) ^ e N * w N =
      (1 / 2 : ℝ) ^ e N / TauCeti.qPochhammer (1 / 2) (1 / 2) (N ⟨0, by omega⟩) *
        ∏ j : Fin (M - 1), QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) :=
    fun _ _ ↦ by dsimp only [w]; ring
  have hw_pos : ∀ {N : Fin M → ℕ}, Antitone N → 0 < w N := fun {N} hN ↦ by
    have hprod := prod_qBinom_antitone (q := (1 / 2 : ℝ)) hq hM hN; dsimp only [w]; rw [hprod]
    exact inv_pos.mpr (mul_pos (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) _)
      (Finset.prod_pos fun _ _ ↦
        TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) _))
  have hTrunc_raw : Summable fun N : Fin M → ℕ ↦
      (1 / 2 : ℝ) ^ (∑ i : Fin K, (N ⟨i.1, by omega⟩ + 1).choose 2) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) (N ⟨0, hM⟩) *
        ∏ j : Fin (M - 1), QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) :=
    (summable_norm_qBinom_of_ge_zero hM hq _ fun N ↦
      (choose_two_le_add_self (N ⟨0, hM⟩)).trans
        (Finset.single_le_sum (f := fun i : Fin K ↦ (N ⟨i.1, by omega⟩ + 1).choose 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hK⟩ : Fin K)))).of_norm
  have hTrunc_sum : Summable fTrunc :=
    hTrunc_raw.congr fun N ↦ (hconv (fun v ↦ ∑ i : Fin K, (v ⟨i.1, by omega⟩ + 1).choose 2) N).symm
  have hFull_sum : Summable fFull := by
    have h0 := (summable_norm_qBinom_multisum (M := M) (a := 0) hM (by omega) hq).of_norm
    refine h0.congr fun N ↦ ?_
    have hsub : ((∑ i : Fin M, (N i + 1).choose 2) -
        ∑ r : Fin 0, N ⟨2 * r.1 + 1, by omega⟩) = ∑ i : Fin M, (N i + 1).choose 2 := rfl
    rw [hsub]; exact (hconv (fun v ↦ ∑ i : Fin M, (v i + 1).choose 2) N).symm
  have hle : fFull ≤ fTrunc := fun N ↦ by
    by_cases hN : Antitone N
    · have hexp : (∑ i : Fin K, (N ⟨i.1, by omega⟩ + 1).choose 2) ≤
          ∑ i : Fin M, (N i + 1).choose 2 := by
        let emb : Fin K ↪ Fin M := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦
          Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)⟩
        calc
          _ = ∑ i ∈ Finset.univ.map emb, (N i + 1).choose 2 := by rw [Finset.sum_map]; rfl
          _ ≤ ∑ i : Fin M, (N i + 1).choose 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp) (hw_pos hN).le
    · dsimp only [fFull, fTrunc, w]; rw [prod_qBinom_eq_zero_of_not_antitone _ hN]; simp
  have hlt : fFull (fun _ ↦ 1) < fTrunc (fun _ ↦ 1) := by
    dsimp only [fFull, fTrunc]; rw [show (∑ _i : Fin M, ((1 : ℕ) + 1).choose 2) = M by simp,
      show (∑ _i : Fin K, ((1 : ℕ) + 1).choose 2) = K by simp]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hKM)
      (hw_pos (N := fun _ ↦ 1) fun _ _ _ ↦ le_rfl)
  refine ⟨hTrunc_raw, ?_⟩
  rw [← tsum_congr (hconv (fun v ↦ ∑ i : Fin M, (v i + 1).choose 2)),
    ← tsum_congr (hconv (fun v ↦ ∑ i : Fin K, (v ⟨i.1, by omega⟩ + 1).choose 2))]
  exact Summable.tsum_lt_tsum (i := fun _ : Fin M ↦ 1) hle hlt hFull_sum hTrunc_sum

/-- Counterexample to the literal printed upper summation limit $\sum_{i=1}^m \binom{N_i + 1}{2}$
in `\eqref{eq:And-1.9}` (`main.tex` line 1373): at `m = 1`, `a = 0`,
and `q = 1 / 2 : ℝ`, the truncated-exponent series converges to a value strictly larger than the
product side. -/
theorem andrews_even_literal_exponent_false :
    Summable (fun N : Fin 2 → ℕ ↦
      (1 / 2 : ℝ) ^ ((∑ i : Fin 1, (N ⟨i.1, by omega⟩ + 1).choose 2) -
          ∑ r : Fin 0, N ⟨2 * r.1 + 1, by omega⟩) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) (N 0) *
        ∏ j : Fin 1, QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) ∧
    TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (0 + 1)) ((1 / 2) ^ (2 * 1 + 2)) *
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * 1 + 1 - 0)) ((1 / 2) ^ (2 * 1 + 2)) *
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * 1 + 2)) ((1 / 2) ^ (2 * 1 + 2)) /
        (TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 2) ((1 / 2) ^ 2)) <
      ∑' N : Fin 2 → ℕ,
        (1 / 2 : ℝ) ^ ((∑ i : Fin 1, (N ⟨i.1, by omega⟩ + 1).choose 2) -
            ∑ r : Fin 0, N ⟨2 * r.1 + 1, by omega⟩) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (N 0) *
          ∏ j : Fin 1, QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := by
  obtain ⟨hsum, hlt⟩ := tsum_lt_trunc_exponent (K := 1) (M := 2) le_rfl (by decide)
  have hev := andrews_even_multisum (m := 1) (a := 0) le_rfl (Nat.zero_le 1) (q := (1 / 2 : ℝ))
    (by norm_num)
  refine ⟨by simpa using hsum, ?_⟩
  rw [← hev]; simpa using hlt

/-- Counterexample to the literal printed upper summation limit $\sum_{i=1}^m \binom{N_i + 1}{2}$
in `\eqref{eq:KY-1.2}` (`main.tex` line 1399): at `m = 2`, `a = 0`,
and `q = 1 / 2 : ℝ`, the truncated-exponent series converges to a value strictly larger than the
product side. -/
theorem kim_yee_odd_literal_exponent_false :
    Summable (fun N : Fin 3 → ℕ ↦
      (1 / 2 : ℝ) ^ ((∑ i : Fin 2, (N ⟨i.1, by omega⟩ + 1).choose 2) -
          ∑ r : Fin 0, N ⟨2 * r.1 + 1, by omega⟩) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) (N 0) *
        ∏ j : Fin 2, QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩)) ∧
    TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ (0 + 1)) ((1 / 2) ^ (2 * 2 + 1)) *
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * 2 - 0)) ((1 / 2) ^ (2 * 2 + 1)) *
        TauCeti.qPochhammerInf ((1 / 2) ^ (2 * 2 + 1)) ((1 / 2) ^ (2 * 2 + 1)) /
        (TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
          TauCeti.qPochhammerInf (1 / 2) ((1 / 2) ^ 2)) <
      ∑' N : Fin 3 → ℕ,
        (1 / 2 : ℝ) ^ ((∑ i : Fin 2, (N ⟨i.1, by omega⟩ + 1).choose 2) -
            ∑ r : Fin 0, N ⟨2 * r.1 + 1, by omega⟩) /
          TauCeti.qPochhammer (1 / 2) (1 / 2) (N 0) *
          ∏ j : Fin 2, QAnalogue.qBinom (1 / 2) (N ⟨j.1, by omega⟩) (N ⟨j.1 + 1, by omega⟩) := by
  obtain ⟨hsum, hlt⟩ := tsum_lt_trunc_exponent (K := 2) (M := 3) (by decide) (by decide)
  have hod := kim_yee_odd_multisum (m := 2) (a := 0) (by decide) (by decide) (q := (1 / 2 : ℝ))
    (by norm_num)
  refine ⟨by simpa using hsum, ?_⟩
  rw [← hod]; simpa using hlt

end Papers.arxiv_2209_07713
