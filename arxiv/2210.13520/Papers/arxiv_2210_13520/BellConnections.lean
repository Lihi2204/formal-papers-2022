module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, "Gosper's algorithm
   and Bell numbers", arXiv:2210.13520 (v1), https://arxiv.org/abs/2210.13520v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13520.SummabilityTheorems
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Bell Number Connections and Concrete Hypergeometric Partial Sums

This module formalizes the connections between the hypergeometric exponential generating series
$f_{a, z}(X)$ and $g_{a, z}(X)$ and the Bell-number generating series $B(X) = \exp(\exp(X) - 1)$,
along with $m$-fold multinomial Bell convolutions, all five Section 4 specializations, all nine
concrete partial-sum identities, and counterexamples and characteristic-zero refutations for four
typographical discrepancies in Section 4 of Robert Dougherty-Bliss, "Gosper's algorithm and Bell
numbers" (`arXiv:2210.13520v1`):

1. **Binomial and $m$-fold multinomial convolution coefficient identities**:
   - General formal power series product rule `factorial_mul_coeff_mul` for
     $d! [X^d] (F \cdot G)$.
   - General binomial convolution coefficient formulas `factorial_mul_coeff_egfF_nat` for
     $f_{a, m}(X)$ ($m \in \mathbb{N}$), `factorial_mul_coeff_egfG_neg_inv_nat` for
     $g_{a, -1/m}(X)$ ($m \in \mathbb{N}$, $m \ne 0$), and
     `factorial_mul_coeff_evalNegHom_bellSeries` for $B(-X)$.
   - Explicit $m$-fold multinomial Bell and alternating Bell convolution identities
     `factorial_mul_coeff_bellSeries_pow` for $j! [X^j] B(X)^m$ and
     `factorial_mul_coeff_evalNegHom_bellSeries_pow` for $j! [X^j] B(-X)^m$.
2. **Rising-factorial half identity**:
   - `ascPochhammer_half_eq` and `inv_ascPochhammer_half_eq` relating
     $(1/2)^{\overline{k}}$ to $\frac{(2k)!}{4^k k!}$.
3. **Section 4 specializations and typographical counterexamples**:
   - $a = 1, z = 2$: `factorial_mul_coeff_egfF_one_two`,
     `gosperSummable_two_pow_div_factorial_iff`, `two_pow_bell_conv_values`,
     `erratum_f_one_two_conv_counterexample`, and
     `not_gosperSummable_two_pow_div_factorial_imp_printed`.
   - $a = 1/2, z = 1$: `egfF_half_one`, `erratum_g_half_one_counterexample`,
     `erratum_g_half_one_real_counterexample`, `factorial_mul_coeff_egfF_half_one`,
     `gosperSummable_div_ascPochhammer_half_iff`,
     `gosperSummable_four_pow_mul_factorial_div_two_mul_factorial_iff`,
     `erratum_f_half_one_conv_counterexample`, and
     `not_gosperSummable_div_ascPochhammer_half_imp_printed`.
   - $a = 1, z = -1$: `egfG_one_neg_one_eq_exp_mul_bellSeries_neg`.
   - $a = 1, z = -1/2$: `egfG_one_neg_half`, `egfG_one_neg_half_eq_deriv_mul`,
     `factorial_mul_coeff_egfG_one_neg_half`, and
     `gosperSummable_factorial_div_neg_two_pow_iff`.
   - $a = 1/2, z = -1$: `egfG_half_neg_one`, `factorial_mul_coeff_egfG_half_neg_one`,
     `gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff`,
     `gosperSummable_neg_one_pow_mul_two_mul_factorial_div_iff`,
     `erratum_g_half_neg_one_conv_counterexample`, and
     `not_gosperSummable_neg_one_pow_mul_ascPochhammer_half_imp_printed`.
4. **Nine concrete partial-sum identities**:
   - Four factorial partial sums from the Introduction (`sum_sub_one_div_factorial`,
     `sum_sq_sub_two_div_factorial`, `sum_cube_sub_five_div_factorial`,
     `sum_pow_four_sub_fifteen_div_factorial`).
   - Four $2^k / k!$ partial sums (`sum_sub_two_mul_two_pow_div_factorial`,
     `sum_sq_sub_six_mul_two_pow_div_factorial`, `sum_cube_sub_22_mul_two_pow_div_factorial`,
     `sum_pow_four_sub_94_mul_two_pow_div_factorial`) and the alternating $k! / (-2)^k$ partial sum
     (`sum_sq_sub_11_mul_factorial_div_neg_two_pow`) from Section 4.

## Main declarations

- `factorial_mul_coeff_mul`, `factorial_mul_coeff_egfF_nat`,
  `factorial_mul_coeff_egfG_neg_inv_nat`, `factorial_mul_coeff_evalNegHom_bellSeries`,
  `factorial_mul_coeff_bellSeries_pow`, `factorial_mul_coeff_evalNegHom_bellSeries_pow`
- `ascPochhammer_half_eq`, `inv_ascPochhammer_half_eq`
- `factorial_mul_coeff_egfF_one_two`, `gosperSummable_two_pow_div_factorial_iff`,
  `two_pow_bell_conv_values`, `erratum_f_one_two_conv_counterexample`,
  `not_gosperSummable_two_pow_div_factorial_imp_printed`
- `egfF_half_one`, `erratum_g_half_one_counterexample`,
  `erratum_g_half_one_real_counterexample`, `factorial_mul_coeff_egfF_half_one`,
  `gosperSummable_div_ascPochhammer_half_iff`,
  `gosperSummable_four_pow_mul_factorial_div_two_mul_factorial_iff`,
  `erratum_f_half_one_conv_counterexample`,
  `not_gosperSummable_div_ascPochhammer_half_imp_printed`
- `egfG_one_neg_one_eq_exp_mul_bellSeries_neg`
- `egfG_one_neg_half`, `egfG_one_neg_half_eq_deriv_mul`, `factorial_mul_coeff_egfG_one_neg_half`,
  `gosperSummable_factorial_div_neg_two_pow_iff`
- `egfG_half_neg_one`, `factorial_mul_coeff_egfG_half_neg_one`,
  `gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff`,
  `gosperSummable_neg_one_pow_mul_two_mul_factorial_div_iff`,
  `erratum_g_half_neg_one_conv_counterexample`,
  `not_gosperSummable_neg_one_pow_mul_ascPochhammer_half_imp_printed`
- `sum_sub_one_div_factorial`, `sum_sq_sub_two_div_factorial`,
  `sum_cube_sub_five_div_factorial`, `sum_pow_four_sub_fifteen_div_factorial`,
  `sum_sub_two_mul_two_pow_div_factorial`, `sum_sq_sub_six_mul_two_pow_div_factorial`,
  `sum_cube_sub_22_mul_two_pow_div_factorial`, `sum_pow_four_sub_94_mul_two_pow_div_factorial`,
  `sum_sq_sub_11_mul_factorial_div_neg_two_pow`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.13520v1`):
- Introduction: `sum_sub_one_div_factorial`, `sum_sq_sub_two_div_factorial`,
  `sum_cube_sub_five_div_factorial`, `sum_pow_four_sub_fifteen_div_factorial`.
- Section 4:
  - Equations `\eqref{feqn}` and `\eqref{geqn}` and $m$-fold multinomial Bell convolutions
    (lines 443–448): `factorial_mul_coeff_egfF_nat`,
    `factorial_mul_coeff_egfG_neg_inv_nat`, `factorial_mul_coeff_evalNegHom_bellSeries`,
    `factorial_mul_coeff_bellSeries_pow`, `factorial_mul_coeff_evalNegHom_bellSeries_pow`.
  - Example $a = 1, z = 2$: `factorial_mul_coeff_egfF_one_two`,
    `gosperSummable_two_pow_div_factorial_iff`, `two_pow_bell_conv_values`,
    `sum_sub_two_mul_two_pow_div_factorial`, `sum_sq_sub_six_mul_two_pow_div_factorial`,
    `sum_cube_sub_22_mul_two_pow_div_factorial`, `sum_pow_four_sub_94_mul_two_pow_div_factorial`,
    `erratum_f_one_two_conv_counterexample`,
    `not_gosperSummable_two_pow_div_factorial_imp_printed`.
  - Example $a = 1/2, z = 1$: `ascPochhammer_half_eq`, `inv_ascPochhammer_half_eq`,
    `egfF_half_one`, `factorial_mul_coeff_egfF_half_one`,
    `gosperSummable_div_ascPochhammer_half_iff`,
    `gosperSummable_four_pow_mul_factorial_div_two_mul_factorial_iff`,
    `erratum_g_half_one_counterexample`, `erratum_g_half_one_real_counterexample`,
    `erratum_f_half_one_conv_counterexample`,
    `not_gosperSummable_div_ascPochhammer_half_imp_printed`.
  - Example $a = 1, z = -1$: `egfG_one_neg_one_eq_exp_mul_bellSeries_neg`.
  - Example $a = 1, z = -1/2$: `egfG_one_neg_half`, `egfG_one_neg_half_eq_deriv_mul`,
    `factorial_mul_coeff_egfG_one_neg_half`, `gosperSummable_factorial_div_neg_two_pow_iff`,
    `sum_sq_sub_11_mul_factorial_div_neg_two_pow`.
  - Example $a = 1/2, z = -1$: `egfG_half_neg_one`, `factorial_mul_coeff_egfG_half_neg_one`,
    `gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff`,
    `gosperSummable_neg_one_pow_mul_two_mul_factorial_div_iff`,
    `erratum_g_half_neg_one_conv_counterexample`,
    `not_gosperSummable_neg_one_pow_mul_ascPochhammer_half_imp_printed`.

## Formalization notes

Four minor typographical discrepancies appear in Section 4 of
`main.tex` (`arXiv:2210.13520v1`):
1. At $a = 1, z = 2$ (line 461), the binomial convolution is printed as
   $c(d) = \sum_j \binom{d}{j} b(d) b(d - j)$ with $b(d)$ rather than $b(j)$ in the first factor
   (whereas the listed values $2, 6, 22, 94$ use $b(j)$). The formalization proves the exact
   identity (`factorial_mul_coeff_egfF_one_two`, `gosperSummable_two_pow_div_factorial_iff`)
   together with the $d = 2$ counterexample over `ℚ` (`erratum_f_one_two_conv_counterexample`) and
   the universally quantified refutation over any characteristic-zero field `K`
   (`not_gosperSummable_two_pow_div_factorial_imp_printed`).
2. At $a = 1/2, z = 1$ (line 469), the generating function label is printed as
   $g_{1/2, 1}(x) = e^{x/2} B(x)$ rather than $f_{1/2, 1}(x) = e^{x/2} B(x)$ (`egfF_half_one`);
   both the formal series identity and the real analytic relation fail for $g_{1/2, 1}$
   (`erratum_g_half_one_counterexample`, `erratum_g_half_one_real_counterexample`).
3. At $a = 1/2, z = 1$ (line 474), the binomial convolution is printed as
   $c(d) = \sum_j \binom{d}{j} b(d) / 2^{d - j}$ with $b(d)$ rather than $b(j)$. The formalization
   proves the corrected characterization (`factorial_mul_coeff_egfF_half_one`,
   `gosperSummable_div_ascPochhammer_half_iff`), the $d = 2$ counterexample over `ℚ`
   (`erratum_f_half_one_conv_counterexample`), and the general characteristic-zero refutation
   (`not_gosperSummable_div_ascPochhammer_half_imp_printed`).
4. At $a = 1/2, z = -1$ (line 497), the binomial convolution is printed as
   $c(d) = (-1)^d \sum_j \binom{d}{j} b(d) / 2^{d - j}$ with $b(d)$ rather than $b(j)$. The
   formalization proves the corrected characterization (`factorial_mul_coeff_egfG_half_neg_one`,
   `gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff`), the $d = 2$ counterexample over `ℚ`
   (`erratum_g_half_neg_one_conv_counterexample`), and the general characteristic-zero refutation
   (`not_gosperSummable_neg_one_pow_mul_ascPochhammer_half_imp_printed`).
-/

@[expose] public section

namespace Papers.arxiv_2210_13520

open Finset
open scoped PowerSeries

/-! ### 1. Binomial convolution coefficient identities -/

section BinomialConvolutions

private lemma factorial_mul_coeff_expSubst_C_mul_X {K : Type*} [CommRing K] [Algebra ℚ K]
    (c : K) (n : ℕ) :
    (n.factorial : K) *
        PowerSeries.coeff n ((PowerSeries.exp K).subst (PowerSeries.C c * PowerSeries.X)) =
      c ^ n := by
  have hresc : (PowerSeries.exp K).subst (PowerSeries.C c * PowerSeries.X) =
      PowerSeries.rescale c (PowerSeries.exp K) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul]
  rw [hresc, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hn_cast : (n.factorial : K) = algebraMap ℚ K (n.factorial : ℚ) := by simp
  have hinv : (n.factorial : K) * algebraMap ℚ K (1 / (n.factorial : ℚ)) = 1 := by
    rw [hn_cast, ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  calc
    (n.factorial : K) * (c ^ n * algebraMap ℚ K (1 / (n.factorial : ℚ)))
      = c ^ n * ((n.factorial : K) * algebraMap ℚ K (1 / (n.factorial : ℚ))) := by ring
    _ = c ^ n := by rw [hinv, mul_one]

private lemma factorial_mul_coeff_bellSeries {K : Type*} [CommRing K] [Algebra ℚ K] (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (bellSeries K) = (Nat.bell d : K) := by
  rw [coeff_bellSeries]
  have hd_cast : (d.factorial : K) = algebraMap ℚ K (d.factorial : ℚ) := by simp
  rw [← mul_assoc, hd_cast, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), map_one, one_mul]

/-- Factorial-scaled product coefficient identity (binomial convolution):
`d! [X^d] (F * G) = ∑ j ∈ range (d + 1), C(d, j) * (j! [X^j] F) * ((d - j)! [X^(d - j)] G)`
over any commutative ring `K`. -/
theorem factorial_mul_coeff_mul {K : Type*} [CommRing K]
    (F G : K⟦X⟧) (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (F * G) =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * ((j.factorial : K) * PowerSeries.coeff j F) *
          (((d - j).factorial : K) * PowerSeries.coeff (d - j) G) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (d.factorial : K) =
      (d.choose j : K) * (j.factorial : K) * ((d - j).factorial : K) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hjd]
  rw [hch]
  ring

/-- Binomial convolution formula for `d! [X^d] f_{a, m}(X)` when `m : ℕ`:
`d! [X^d] f_{a, m}(X) = ∑ j ∈ range (d + 1), C(d, j) * (1 - a)^(d - j) * (j! [X^j] B(X)^m)`. -/
theorem factorial_mul_coeff_egfF_nat {K : Type*} [CommRing K] [Algebra ℚ K]
    (a : K) (m d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (egfF a (m : K)) =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (1 - a) ^ (d - j) *
          ((j.factorial : K) * PowerSeries.coeff j (bellSeries K ^ m)) := by
  rw [egfF_eq_exp_mul_bellSeries_pow, mul_comm ((PowerSeries.exp K).subst _),
    factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorial_mul_coeff_expSubst_C_mul_X]
  ring

/-- Binomial convolution formula for `d! [X^d] g_{a, -1/m}(X)` when `m : ℕ` and `m ≠ 0`:
`d! [X^d] g_{a, -1/m}(X) = ∑ j ∈ range (d + 1), C(d, j) * (-a)^(d - j) * (j! [X^j] B(-X)^m)`.
-/
theorem factorial_mul_coeff_egfG_neg_inv_nat {K : Type*} [Field K] [CharZero K]
    (a : K) {m : ℕ} (hm : m ≠ 0) (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (egfG a (-(m : K)⁻¹)) =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (-a) ^ (d - j) *
          ((j.factorial : K) * PowerSeries.coeff j (PowerSeries.evalNegHom (bellSeries K) ^ m)) :=
  by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Nat.succ_eq_add_one]
  have hegf := egfG_inv_eq_exp_mul_bellSeries_neg_zpow a (-((k + 1 : ℕ) : ℤ)) (by omega)
  have hpow :
      ((((isUnit_bellSeries_neg K).unit ^ (-(-((k + 1 : ℕ) : ℤ))) : (K⟦X⟧)ˣ) : K⟦X⟧)) =
        PowerSeries.evalNegHom (bellSeries K) ^ (k + 1) := by
    rw [neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have harg : -PowerSeries.C a * PowerSeries.X = PowerSeries.C (-a) * PowerSeries.X := by
    rw [map_neg, neg_mul]
  rw [Int.cast_neg, show (((k + 1 : ℕ) : ℤ) : K) = ((k + 1 : ℕ) : K) from by simp, inv_neg,
    hpow, harg] at hegf
  rw [hegf, mul_comm ((PowerSeries.exp K).subst _), factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorial_mul_coeff_expSubst_C_mul_X]
  ring

/-- Factorial-scaled coefficients of `B(-X)` equal `(-1) ^ d * Nat.bell d`. -/
theorem factorial_mul_coeff_evalNegHom_bellSeries {K : Type*} [CommRing K] [Algebra ℚ K]
    (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (PowerSeries.evalNegHom (bellSeries K)) =
      (-1 : K) ^ d * (Nat.bell d : K) := by
  have hresc : PowerSeries.evalNegHom (bellSeries K) =
      PowerSeries.rescale (-1 : K) (bellSeries K) := rfl
  rw [hresc, PowerSeries.coeff_rescale, mul_left_comm, factorial_mul_coeff_bellSeries]

private lemma multinomial_fin_cons {m a : ℕ} (l : Fin m → ℕ) :
    Nat.multinomial Finset.univ (Fin.cons a l) =
      (a + ∑ i : Fin m, l i).choose a * Nat.multinomial Finset.univ l := by
  have hpos : 0 < a.factorial * ∏ i : Fin m, (l i).factorial :=
    Nat.mul_pos (Nat.factorial_pos a) (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (l i))
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hL :
      (a.factorial * ∏ i : Fin m, (l i).factorial) *
          Nat.multinomial Finset.univ (Fin.cons a l) =
        (a + ∑ i : Fin m, l i).factorial := by
    let k : Fin (m + 1) → ℕ := Fin.cons a l
    have hprod :
        (∏ i : Fin (m + 1), (k i).factorial) =
          a.factorial * ∏ i : Fin m, (l i).factorial := by
      rw [Fin.prod_univ_succ (fun i ↦ (k i).factorial)]
      simp [k]
    have hsum : (∑ i : Fin (m + 1), k i) = a + ∑ i : Fin m, l i := by
      rw [Fin.sum_univ_succ k]
      simp [k]
    change (a.factorial * ∏ i : Fin m, (l i).factorial) * Nat.multinomial Finset.univ k =
      (a + ∑ i : Fin m, l i).factorial
    rw [← hprod, ← hsum, Nat.multinomial_spec]
  have hR :
      (a.factorial * ∏ i : Fin m, (l i).factorial) *
          ((a + ∑ i : Fin m, l i).choose a * Nat.multinomial Finset.univ l) =
        (a + ∑ i : Fin m, l i).factorial := by
    calc
      (a.factorial * ∏ i : Fin m, (l i).factorial) *
          ((a + ∑ i : Fin m, l i).choose a * Nat.multinomial Finset.univ l)
        = (a + ∑ i : Fin m, l i).choose a * a.factorial *
            ((∏ i : Fin m, (l i).factorial) * Nat.multinomial Finset.univ l) := by ring
      _ = (a + ∑ i : Fin m, l i).choose a * a.factorial * (∑ i : Fin m, l i).factorial := by
          rw [Nat.multinomial_spec]
      _ = (a + ∑ i : Fin m, l i).choose a * a.factorial *
            ((a + ∑ i : Fin m, l i) - a).factorial := by rw [Nat.add_sub_cancel_left]
      _ = (a + ∑ i : Fin m, l i).factorial :=
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a _)
  exact hL.trans hR.symm

private lemma sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M]
    (m j : ℕ) (f : (Fin (m + 1) → ℕ) → M) :
    ∑ a ∈ Finset.range (j + 1),
        ∑ l ∈ Finset.Nat.antidiagonalTuple m (j - a), f (Fin.cons a l) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple (m + 1) j, f k := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2)
    (fun k _ ↦ ⟨k 0, Fin.tail k⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff,
      Finset.Nat.mem_antidiagonalTuple] at hp ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hp.2]
    exact Nat.add_sub_cancel' hp.1
  · intro k hk
    simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_sigma, Finset.mem_range,
      Nat.lt_succ_iff] at hk ⊢
    rw [Fin.sum_univ_succ] at hk
    have hsum : k 0 + ∑ i : Fin m, Fin.tail k i = j := hk
    exact ⟨by omega, by omega⟩
  · rintro ⟨a, l⟩ _
    rw [Fin.cons_zero, Fin.tail_cons]
  · intro k _
    exact Fin.cons_self_tail k
  · intro p _
    rfl

private lemma factorial_mul_coeff_pow {K : Type*} [CommRing K] (F : K⟦X⟧) (m j : ℕ) :
    (j.factorial : K) * PowerSeries.coeff j (F ^ m) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m j,
        (Nat.multinomial Finset.univ k : K) *
          ∏ i : Fin m, ((k i).factorial : K) * PowerSeries.coeff (k i) F := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      simp [Finset.Nat.antidiagonalTuple_zero_zero, Nat.multinomial]
    | succ j =>
      simp [Finset.Nat.antidiagonalTuple_zero_succ]
  | succ m ih =>
    rw [pow_succ', factorial_mul_coeff_mul, ← sum_antidiagonalTuple_succ]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [ih (j - a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hsum_l : ∑ i : Fin m, l i = j - a := Finset.Nat.mem_antidiagonalTuple.mp hl
    have hsum_al : a + ∑ i : Fin m, l i = j := by rw [hsum_l, Nat.add_sub_cancel' haj]
    rw [multinomial_fin_cons l, hsum_al, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_mul]
    ring

/-- Explicit $m$-fold multinomial Bell convolution formula for $j! [X^j] B(X)^m$
(`main.tex` lines 443–445):
`j! [X^j] B(X)^m = ∑ k ∈ antidiagonalTuple m j, multinomial univ k * ∏ i : Fin m, b(k i)`. -/
theorem factorial_mul_coeff_bellSeries_pow {K : Type*} [CommRing K] [Algebra ℚ K] (m j : ℕ) :
    (j.factorial : K) * PowerSeries.coeff j (bellSeries K ^ m) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m j,
        (Nat.multinomial Finset.univ k : K) * ∏ i : Fin m, (Nat.bell (k i) : K) := by
  rw [factorial_mul_coeff_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact factorial_mul_coeff_bellSeries (k i)

/-- Explicit $m$-fold multinomial alternating Bell convolution formula for $j! [X^j] B(-X)^m$
(`main.tex` lines 445–448): `j! [X^j] B(-X)^m =
∑ k ∈ antidiagonalTuple m j, multinomial univ k * ∏ i : Fin m, (-1)^(k i) b(k i)`. -/
theorem factorial_mul_coeff_evalNegHom_bellSeries_pow {K : Type*} [CommRing K] [Algebra ℚ K]
    (m j : ℕ) :
    (j.factorial : K) * PowerSeries.coeff j (PowerSeries.evalNegHom (bellSeries K) ^ m) =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m j,
        (Nat.multinomial Finset.univ k : K) *
          ∏ i : Fin m, ((-1 : K) ^ (k i) * (Nat.bell (k i) : K)) := by
  rw [factorial_mul_coeff_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact factorial_mul_coeff_evalNegHom_bellSeries (k i)

end BinomialConvolutions

/-! ### 2. Rising-factorial half identity -/

section RisingFactorialHalf

/-- Rising factorial at `1/2`: `(1/2)^{\overline{k}} = (2k)! / (4^k * k!)` over any
characteristic-zero field `K`. -/
theorem ascPochhammer_half_eq {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (ascPochhammer K k).eval (2⁻¹ : K) =
      ((2 * k).factorial : K) / ((4 : K) ^ k * (k.factorial : K)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.mul_add, mul_one, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k), Nat.factorial_succ k, pow_succ]
    have hk_fac : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : K) + 1 ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have h4 : (4 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast
    field_simp [hk_fac, hk1, h4]
    ring

/-- Reciprocal rising factorial at `1/2`: `((1/2)^{\overline{k}})^{-1} = (4^k * k!) / (2k)!`
over any characteristic-zero field `K`. -/
theorem inv_ascPochhammer_half_eq {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ((ascPochhammer K k).eval (2⁻¹ : K))⁻¹ =
      ((4 : K) ^ k * (k.factorial : K)) / ((2 * k).factorial : K) := by
  rw [ascPochhammer_half_eq, inv_div]

end RisingFactorialHalf

/-! ### 3. Section 4 specializations and typographical counterexamples -/

section Specializations

private lemma half_ne_neg_natCast {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (2⁻¹ : K) ≠ -(m : K) := by
  intro hm
  have h1 : (1 : K) = -2 * (m : K) := by
    calc
      (1 : K) = 2 * (2⁻¹ : K) := (mul_inv_cancel₀ (by norm_num)).symm
      _ = 2 * -(m : K) := by rw [hm]
      _ = -2 * (m : K) := by ring
  have h0 : ((2 * m + 1 : ℕ) : K) = 0 := by
    push_cast
    rw [h1]
    ring
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * m)) h0

private lemma neg_one_pow_mul_neg_one_pow_sub {K : Type*} [CommRing K] {j d : ℕ} (hjd : j ≤ d) :
    (-1 : K) ^ j * (-1 : K) ^ (d - j) = (-1 : K) ^ d := by
  rw [← pow_add, Nat.add_sub_cancel' hjd]

private lemma bell_three_eq : Nat.bell 3 = 5 := by
  rw [bell_succ_eq_sum_choose 2]
  simp [Finset.sum_range_succ]

private lemma bell_four_eq : Nat.bell 4 = 15 := by
  rw [bell_succ_eq_sum_choose 3]
  simp [Finset.sum_range_succ, bell_three_eq]

/-! #### Specialization $a = 1, z = 2$ ($f_{1, 2}(X) = B(X)^2$) -/

/-- Factorial-scaled coefficients of `f_{1, 2}(X) = B(X)^2` equal the binomial self-convolution
of the Bell numbers: `d! [X^d] f_{1, 2}(X) = ∑ j ∈ range (d + 1), C(d, j) * b(j) * b(d - j)`. -/
theorem factorial_mul_coeff_egfF_one_two {K : Type*} [CommRing K] [Algebra ℚ K] (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (egfF (1 : K) 2) =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) * (Nat.bell (d - j) : K) := by
  rw [egfF_one_two, sq, factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorial_mul_coeff_bellSeries, factorial_mul_coeff_bellSeries]

/-- Gosper summability characterization for `((k : K)^d - c) * 2^k / k!`: over any
characteristic-zero field `K`, the term is Gosper summable if and only if
`c = ∑ j ∈ range (d + 1), C(d, j) * b(j) * b(d - j)`. -/
theorem gosperSummable_two_pow_div_factorial_iff {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (c : K) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - c) * (2 : K) ^ k / (k.factorial : K)) ↔
      c = ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) * (Nat.bell (d - j) : K) := by
  rw [gosperSummable_pow_sub_mul_pow_div_factorial_iff (K := K) (z := 2) (β := c) two_ne_zero d,
    factorial_mul_coeff_egfF_one_two]

/-- Concrete values `2, 6, 22, 94` of the Bell self-convolution
`∑ j ∈ range (d + 1), C(d, j) * b(j) * b(d - j)` for `d = 1, 2, 3, 4`. -/
theorem two_pow_bell_conv_values :
    (∑ j ∈ Finset.range 2, Nat.choose 1 j * Nat.bell j * Nat.bell (1 - j) = 2) ∧
    (∑ j ∈ Finset.range 3, Nat.choose 2 j * Nat.bell j * Nat.bell (2 - j) = 6) ∧
    (∑ j ∈ Finset.range 4, Nat.choose 3 j * Nat.bell j * Nat.bell (3 - j) = 22) ∧
    (∑ j ∈ Finset.range 5, Nat.choose 4 j * Nat.bell j * Nat.bell (4 - j) = 94) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ, bell_three_eq]
  · have h42 : Nat.choose 4 2 = 6 := by decide
    simp [Finset.sum_range_succ, bell_three_eq, bell_four_eq, h42]

/-- Counterexample for the printed $a = 1, z = 2$ binomial convolution in Section 4: at $d = 2$
over `ℚ`, replacing $b(j)$ by $b(d)$ gives `10 ≠ 6`, and `(k^2 - 10) * 2^k / k!` is not Gosper
summable. -/
theorem erratum_f_one_two_conv_counterexample :
    (∑ j ∈ Finset.range 3, (Nat.choose 2 j : ℚ) * (Nat.bell 2 : ℚ) * (Nat.bell (2 - j) : ℚ) =
      10) ∧
    (10 : ℚ) ≠ 6 ∧
    ¬ IsGosperSummable (fun k : ℕ ↦ ((k : ℚ) ^ 2 - 10) * (2 : ℚ) ^ k / (k.factorial : ℚ)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp [Finset.sum_range_succ]
    norm_num
  · rw [gosperSummable_two_pow_div_factorial_iff]
    have h6 : (∑ j ∈ Finset.range 3,
        (Nat.choose 2 j : ℚ) * (Nat.bell j : ℚ) * (Nat.bell (2 - j) : ℚ)) = 6 := by
      exact_mod_cast two_pow_bell_conv_values.2.1
    rw [h6]
    norm_num

/-- Universally quantified refutation over any characteristic-zero field `K` for the printed
$a = 1, z = 2$ binomial convolution formula in Section 4 (`main.tex` line 461): at $d = 2$
with $c = 6$, the term is Gosper summable while the printed sum evaluates to $10$. -/
theorem not_gosperSummable_two_pow_div_factorial_imp_printed
    {K : Type*} [Field K] [CharZero K] :
    ¬ ∀ (d : ℕ) (c : K),
      IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - c) * (2 : K) ^ k / (k.factorial : K)) →
        c = ∑ j ∈ Finset.range (d + 1),
          (d.choose j : K) * (Nat.bell d : K) * (Nat.bell (d - j) : K) := by
  intro h
  have hsum : IsGosperSummable
      (fun k : ℕ ↦ ((k : K) ^ 2 - 6) * (2 : K) ^ k / (k.factorial : K)) := by
    rw [gosperSummable_two_pow_div_factorial_iff]
    symm
    exact_mod_cast two_pow_bell_conv_values.2.1
  have hprinted := h 2 (6 : K) hsum
  have hrhs : ∑ j ∈ Finset.range 3,
      (Nat.choose 2 j : K) * (Nat.bell 2 : K) * (Nat.bell (2 - j) : K) = (10 : K) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  rw [hrhs] at hprinted
  norm_num at hprinted

/-! #### Specialization $a = 1/2, z = 1$ ($f_{1/2, 1}(X) = \exp(X/2) B(X)$) -/

/-- Generating function factorization at $a = 1/2, z = 1$:
`egfF (2⁻¹ : K) 1 = (PowerSeries.exp K).subst (PowerSeries.C (2⁻¹ : K) * PowerSeries.X) *`
`bellSeries K`. -/
theorem egfF_half_one {K : Type*} [Field K] [CharZero K] :
    egfF (2⁻¹ : K) 1 =
      (PowerSeries.exp K).subst (PowerSeries.C (2⁻¹ : K) * PowerSeries.X) * bellSeries K := by
  have h1 : (1 : K) - (2⁻¹ : K) = (2⁻¹ : K) := by norm_num
  simpa [h1] using egfF_eq_exp_mul_bellSeries_pow (2⁻¹ : K) 1

/-- Factorial-scaled coefficients of `f_{1/2, 1}(X) = \exp(X/2) B(X)`:
`d! [X^d] f_{1/2, 1}(X) = ∑ j ∈ range (d + 1), C(d, j) * b(j) / 2^(d - j)`. -/
theorem factorial_mul_coeff_egfF_half_one {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (egfF (2⁻¹ : K) 1) =
      ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j) := by
  have h1 : (1 : K) - (2⁻¹ : K) = (2⁻¹ : K) := by norm_num
  have h := factorial_mul_coeff_egfF_nat (2⁻¹ : K) 1 d
  simp only [Nat.cast_one, pow_one, h1, factorial_mul_coeff_bellSeries] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inv_pow, ← div_eq_mul_inv]
  ring

/-- Counterexample for the printed $a = 1/2, z = 1$ generating function label in Section 4:
`egfG (2⁻¹ : ℚ) 1 ≠ (PowerSeries.exp ℚ).subst (PowerSeries.C (2⁻¹ : ℚ) * PowerSeries.X) *`
`bellSeries ℚ` (the linear coefficient of `egfG (2⁻¹ : ℚ) 1` is `1/2`, whereas that of
`egfF (2⁻¹ : ℚ) 1` is `3/2`). -/
theorem erratum_g_half_one_counterexample :
    egfG (2⁻¹ : ℚ) 1 ≠
      (PowerSeries.exp ℚ).subst (PowerSeries.C (2⁻¹ : ℚ) * PowerSeries.X) * bellSeries ℚ := by
  intro heq
  rw [← egfF_half_one] at heq
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have hF : PowerSeries.coeff 1 (egfF (2⁻¹ : ℚ) 1) = 3 / 2 := by
    have h := factorial_mul_coeff_egfF_half_one (K := ℚ) 1
    simp [Finset.sum_range_succ] at h
    linarith
  have hG : PowerSeries.coeff 1 (egfG (2⁻¹ : ℚ) 1) = 1 / 2 := by
    have h := factorial_mul_coeff_egfG_rec (K := ℚ) (a := 2⁻¹) (z := 1) one_ne_zero 0
    simp at h
    linarith
  rw [hG, hF] at h1
  norm_num at h1

/-- Real analytic counterexample for the printed $a = 1/2, z = 1$ generating function label
in Section 4 (`main.tex` line 469): at $x = 1$,
$\exp(1 - x/2 - e^{-x}) \ne e^{x/2} \exp(e^x - 1)$. -/
theorem erratum_g_half_one_real_counterexample :
    (fun x : ℝ ↦ Real.exp (1 - 2⁻¹ * x - Real.exp (-x))) ≠
      (fun x : ℝ ↦ Real.exp (2⁻¹ * x) * Real.exp (Real.exp x - 1)) := by
  intro heq
  have h1 := congrFun heq 1
  rw [← Real.exp_add] at h1
  have hexp := Real.exp_injective h1
  have hgt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hpos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  linarith

/-- Gosper summability characterization for `((k : K)^d - c) / (1/2)^{\overline{k}}`: over any
characteristic-zero field `K`, the term is Gosper summable if and only if
`c = ∑ j ∈ range (d + 1), C(d, j) * b(j) / 2^(d - j)`. -/
theorem gosperSummable_div_ascPochhammer_half_iff {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (c : K) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - c) / (ascPochhammer K k).eval (2⁻¹ : K)) ↔
      c = ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j) := by
  have hiff := gosperSummable_pow_sub_mul_pow_div_ascPochhammer_iff (K := K) (a := (2⁻¹ : K))
    (z := 1) (β := c) one_ne_zero (half_ne_neg_natCast (K := K)) d
  simpa [factorial_mul_coeff_egfF_half_one] using hiff

/-- Gosper summability characterization for `((k : K)^d - c) * (4^k * k! / (2k)!)`: over any
characteristic-zero field `K`, the term is Gosper summable if and only if
`c = ∑ j ∈ range (d + 1), C(d, j) * b(j) / 2^(d - j)`. -/
theorem gosperSummable_four_pow_mul_factorial_div_two_mul_factorial_iff
    {K : Type*} [Field K] [CharZero K] (d : ℕ) (c : K) :
    IsGosperSummable
      (fun k : ℕ ↦
        ((k : K) ^ d - c) * ((4 : K) ^ k * (k.factorial : K) / ((2 * k).factorial : K))) ↔
      c = ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j) := by
  have hfun :
      (fun k : ℕ ↦
        ((k : K) ^ d - c) * ((4 : K) ^ k * (k.factorial : K) / ((2 * k).factorial : K))) =
      fun k : ℕ ↦ ((k : K) ^ d - c) / (ascPochhammer K k).eval (2⁻¹ : K) := by
    ext k
    rw [← inv_ascPochhammer_half_eq, ← div_eq_mul_inv]
  rw [hfun, gosperSummable_div_ascPochhammer_half_iff]

/-- Counterexample for the printed $a = 1/2, z = 1$ binomial convolution in Section 4: at $d = 2$
over `ℚ`, replacing $b(j)$ by $b(d)$ gives `9/2 ≠ 13/4`, and
`(k^2 - 9/2) / (1/2)^{\overline{k}}` is not Gosper summable. -/
theorem erratum_f_half_one_conv_counterexample :
    (∑ j ∈ Finset.range 3, (Nat.choose 2 j : ℚ) * (Nat.bell 2 : ℚ) / (2 : ℚ) ^ (2 - j) =
      9 / 2) ∧
    (9 / 2 : ℚ) ≠ 13 / 4 ∧
    ¬ IsGosperSummable
      (fun k : ℕ ↦ ((k : ℚ) ^ 2 - (9 / 2 : ℚ)) / (ascPochhammer ℚ k).eval (2⁻¹ : ℚ)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp [Finset.sum_range_succ]
    norm_num
  · rw [gosperSummable_div_ascPochhammer_half_iff]
    simp [Finset.sum_range_succ]
    norm_num

/-- Universally quantified refutation over any characteristic-zero field `K` for the printed
$a = 1/2, z = 1$ binomial convolution formula in Section 4 (`main.tex` line 474): at $d = 2$
with $c = 13/4$, the term is Gosper summable while the printed sum evaluates to $9/2$. -/
theorem not_gosperSummable_div_ascPochhammer_half_imp_printed
    {K : Type*} [Field K] [CharZero K] :
    ¬ ∀ (d : ℕ) (c : K),
      IsGosperSummable
        (fun k : ℕ ↦ ((k : K) ^ d - c) / (ascPochhammer K k).eval (2⁻¹ : K)) →
        c = ∑ j ∈ Finset.range (d + 1),
          (d.choose j : K) * (Nat.bell d : K) / (2 : K) ^ (d - j) := by
  intro h
  have hsum : IsGosperSummable
      (fun k : ℕ ↦ ((k : K) ^ 2 - (13 / 4 : K)) / (ascPochhammer K k).eval (2⁻¹ : K)) := by
    rw [gosperSummable_div_ascPochhammer_half_iff]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hprinted := h 2 (13 / 4 : K) hsum
  have hrhs : ∑ j ∈ Finset.range 3,
      (Nat.choose 2 j : K) * (Nat.bell 2 : K) / (2 : K) ^ (2 - j) = (9 / 2 : K) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  rw [hrhs] at hprinted
  norm_num at hprinted

/-! #### Specialization $a = 1, z = -1$ ($g_{1, -1}(X) = e^{-X} B(-X) = B'(-X)$) -/

/-- Generating function factorization at $a = 1, z = -1$:
`egfG (1 : K) (-1) = (PowerSeries.exp K).subst (-PowerSeries.X) *`
`PowerSeries.evalNegHom (bellSeries K)`. -/
theorem egfG_one_neg_one_eq_exp_mul_bellSeries_neg {K : Type*} [Field K] [CharZero K] :
    egfG (1 : K) (-1) =
      (PowerSeries.exp K).subst (-PowerSeries.X) * PowerSeries.evalNegHom (bellSeries K) := by
  have hegf := egfG_inv_eq_exp_mul_bellSeries_neg_zpow (1 : K) (-1 : ℤ) (by decide)
  simpa using hegf

/-! #### Specialization $a = 1, z = -1/2$ ($g_{1, -1/2}(X) = e^{-X} B(-X)^2 = B'(-X) B(-X)$) -/

/-- Generating function factorization at $a = 1, z = -1/2$:
`egfG (1 : K) (-(2 : K)⁻¹) = (PowerSeries.exp K).subst (-PowerSeries.X) *`
`PowerSeries.evalNegHom (bellSeries K) ^ 2`. -/
theorem egfG_one_neg_half {K : Type*} [Field K] [CharZero K] :
    egfG (1 : K) (-(2 : K)⁻¹) =
      (PowerSeries.exp K).subst (-PowerSeries.X) * PowerSeries.evalNegHom (bellSeries K) ^ 2 := by
  have hegf := egfG_inv_eq_exp_mul_bellSeries_neg_zpow (1 : K) (-2 : ℤ)
  have hinv : ((-2 : ℤ) : K)⁻¹ = -(2 : K)⁻¹ := by
    rw [Int.cast_neg, Int.cast_ofNat, inv_neg]
  have hpow :
      ((((isUnit_bellSeries_neg K).unit ^ (-(-2 : ℤ)) : (K⟦X⟧)ˣ) : K⟦X⟧)) =
        PowerSeries.evalNegHom (bellSeries K) ^ 2 := by
    rw [neg_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  simpa [hinv, hpow] using hegf

/-- Derivative-product identity at $a = 1, z = -1/2$:
`egfG (1 : K) (-(2 : K)⁻¹) = PowerSeries.evalNegHom (PowerSeries.derivative (bellSeries K)) *`
`PowerSeries.evalNegHom (bellSeries K)`. -/
theorem egfG_one_neg_half_eq_deriv_mul {K : Type*} [Field K] [CharZero K] :
    egfG (1 : K) (-(2 : K)⁻¹) =
      PowerSeries.evalNegHom (PowerSeries.derivative (bellSeries K)) *
        PowerSeries.evalNegHom (bellSeries K) := by
  rw [egfG_one_neg_half, sq, ← mul_assoc, ← egfG_one_neg_one_eq_exp_mul_bellSeries_neg,
    egfG_one_neg_one]

/-- Factorial-scaled coefficients of `g_{1, -1/2}(X) = B'(-X) B(-X)`:
`d! [X^d] g_{1, -1/2}(X) = (-1)^d * ∑ j ∈ range (d + 1), C(d, j) * b(j + 1) * b(d - j)`. -/
theorem factorial_mul_coeff_egfG_one_neg_half {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (egfG (1 : K) (-(2 : K)⁻¹)) =
      (-1 : K) ^ d * ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell (j + 1) : K) * (Nat.bell (d - j) : K) := by
  rw [egfG_one_neg_half_eq_deriv_mul, factorial_mul_coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← egfG_one_neg_one, factorial_mul_coeff_egfG_one_neg_one,
    factorial_mul_coeff_evalNegHom_bellSeries]
  calc
    (d.choose j : K) * ((-1 : K) ^ j * (Nat.bell (j + 1) : K)) *
        ((-1 : K) ^ (d - j) * (Nat.bell (d - j) : K))
      = ((-1 : K) ^ j * (-1 : K) ^ (d - j)) *
          ((d.choose j : K) * (Nat.bell (j + 1) : K) * (Nat.bell (d - j) : K)) := by ring
    _ = (-1 : K) ^ d * ((d.choose j : K) * (Nat.bell (j + 1) : K) * (Nat.bell (d - j) : K)) := by
        rw [neg_one_pow_mul_neg_one_pow_sub hjd]

/-- Gosper summability characterization for `((k : K)^d - c) * k! / (-2)^k`: over any
characteristic-zero field `K`, the term is Gosper summable if and only if
`c = (-1)^d * ∑ j ∈ range (d + 1), C(d, j) * b(j + 1) * b(d - j)`. -/
theorem gosperSummable_factorial_div_neg_two_pow_iff {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (c : K) :
    IsGosperSummable (fun k : ℕ ↦ ((k : K) ^ d - c) * (k.factorial : K) / (-2 : K) ^ k) ↔
      c = (-1 : K) ^ d * ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell (j + 1) : K) * (Nat.bell (d - j) : K) := by
  have hz : -(2 : K)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by norm_num))
  have hiff := gosperSummable_pow_sub_mul_pow_mul_factorial_iff (K := K) (z := -(2 : K)⁻¹)
    (β := c) hz d
  have hfun : (fun k : ℕ ↦ ((k : K) ^ d - c) * (-(2 : K)⁻¹) ^ k * (k.factorial : K)) =
      fun k : ℕ ↦ ((k : K) ^ d - c) * (k.factorial : K) / (-2 : K) ^ k := by
    ext k
    rw [← inv_neg, inv_pow, div_eq_mul_inv]
    ring
  rw [hfun, factorial_mul_coeff_egfG_one_neg_half] at hiff
  exact hiff

/-! #### Specialization $a = 1/2, z = -1$ ($g_{1/2, -1}(X) = e^{-X/2} B(-X)$) -/

/-- Generating function factorization at $a = 1/2, z = -1$:
`egfG (2⁻¹ : K) (-1) = (PowerSeries.exp K).subst (-PowerSeries.C (2⁻¹ : K) * PowerSeries.X) *`
`PowerSeries.evalNegHom (bellSeries K)`. -/
theorem egfG_half_neg_one {K : Type*} [Field K] [CharZero K] :
    egfG (2⁻¹ : K) (-1) =
      (PowerSeries.exp K).subst (-PowerSeries.C (2⁻¹ : K) * PowerSeries.X) *
        PowerSeries.evalNegHom (bellSeries K) := by
  have hegf := egfG_inv_eq_exp_mul_bellSeries_neg_zpow (2⁻¹ : K) (-1 : ℤ) (by decide)
  simpa using hegf

/-- Factorial-scaled coefficients of `g_{1/2, -1}(X) = e^{-X/2} B(-X)`:
`d! [X^d] g_{1/2, -1}(X) = (-1)^d * ∑ j ∈ range (d + 1), C(d, j) * b(j) / 2^(d - j)`. -/
theorem factorial_mul_coeff_egfG_half_neg_one {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (d.factorial : K) * PowerSeries.coeff d (egfG (2⁻¹ : K) (-1)) =
      (-1 : K) ^ d * ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j) := by
  have h := factorial_mul_coeff_egfG_neg_inv_nat (2⁻¹ : K) one_ne_zero d
  simp only [Nat.cast_one, inv_one, pow_one, factorial_mul_coeff_evalNegHom_bellSeries] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hneg : (-(2⁻¹ : K)) ^ (d - j) = (-1 : K) ^ (d - j) * ((2 : K) ^ (d - j))⁻¹ := by
    rw [show -(2⁻¹ : K) = (-1 : K) * (2 : K)⁻¹ from by ring, mul_pow, inv_pow]
  rw [hneg]
  calc
    (d.choose j : K) * ((-1 : K) ^ (d - j) * ((2 : K) ^ (d - j))⁻¹) *
        ((-1 : K) ^ j * (Nat.bell j : K))
      = ((-1 : K) ^ j * (-1 : K) ^ (d - j)) *
          ((d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j)) := by
        rw [div_eq_mul_inv]
        ring
    _ = (-1 : K) ^ d * ((d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j)) := by
        rw [neg_one_pow_mul_neg_one_pow_sub hjd]

/-- Gosper summability characterization for `((k : K)^d - c) * (-1)^k * (1/2)^{\overline{k}}`:
over any characteristic-zero field `K`, the term is Gosper summable if and only if
`c = (-1)^d * ∑ j ∈ range (d + 1), C(d, j) * b(j) / 2^(d - j)`. -/
theorem gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff
    {K : Type*} [Field K] [CharZero K] (d : ℕ) (c : K) :
    IsGosperSummable
      (fun k : ℕ ↦ ((k : K) ^ d - c) * (-1 : K) ^ k * (ascPochhammer K k).eval (2⁻¹ : K)) ↔
      c = (-1 : K) ^ d * ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j) := by
  have hiff := gosperSummable_pow_sub_mul_pow_mul_ascPochhammer_iff (K := K) (a := (2⁻¹ : K))
    (z := (-1 : K)) (β := c) (neg_ne_zero.mpr one_ne_zero) (half_ne_neg_natCast (K := K)) d
  simpa [factorial_mul_coeff_egfG_half_neg_one] using hiff

/-- Gosper summability characterization for `((k : K)^d - c) * (-1)^k * ((2k)! / (4^k * k!))`:
over any characteristic-zero field `K`, the term is Gosper summable if and only if
`c = (-1)^d * ∑ j ∈ range (d + 1), C(d, j) * b(j) / 2^(d - j)`. -/
theorem gosperSummable_neg_one_pow_mul_two_mul_factorial_div_iff
    {K : Type*} [Field K] [CharZero K] (d : ℕ) (c : K) :
    IsGosperSummable
      (fun k : ℕ ↦
        ((k : K) ^ d - c) * (-1 : K) ^ k *
          (((2 * k).factorial : K) / ((4 : K) ^ k * (k.factorial : K)))) ↔
      c = (-1 : K) ^ d * ∑ j ∈ Finset.range (d + 1),
        (d.choose j : K) * (Nat.bell j : K) / (2 : K) ^ (d - j) := by
  have hfun :
      (fun k : ℕ ↦
        ((k : K) ^ d - c) * (-1 : K) ^ k *
          (((2 * k).factorial : K) / ((4 : K) ^ k * (k.factorial : K)))) =
      fun k : ℕ ↦ ((k : K) ^ d - c) * (-1 : K) ^ k * (ascPochhammer K k).eval (2⁻¹ : K) := by
    ext k
    rw [ascPochhammer_half_eq]
  rw [hfun, gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff]

/-- Counterexample for the printed $a = 1/2, z = -1$ binomial convolution in Section 4: at $d = 2$
over `ℚ`, replacing $b(j)$ by $b(d)$ gives `9/2 ≠ 13/4`, and
`(k^2 - 9/2) * (-1)^k * (1/2)^{\overline{k}}` is not Gosper summable. -/
theorem erratum_g_half_neg_one_conv_counterexample :
    ((-1 : ℚ) ^ 2 *
      ∑ j ∈ Finset.range 3, (Nat.choose 2 j : ℚ) * (Nat.bell 2 : ℚ) / (2 : ℚ) ^ (2 - j) =
      9 / 2) ∧
    (9 / 2 : ℚ) ≠ 13 / 4 ∧
    ¬ IsGosperSummable
      (fun k : ℕ ↦
        ((k : ℚ) ^ 2 - (9 / 2 : ℚ)) * (-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval (2⁻¹ : ℚ)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp [Finset.sum_range_succ]
    norm_num
  · rw [gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff]
    simp [Finset.sum_range_succ]
    norm_num

/-- Universally quantified refutation over any characteristic-zero field `K` for the printed
$a = 1/2, z = -1$ binomial convolution formula in Section 4 (`main.tex` line 497): at $d = 2$
with $c = 13/4$, the term is Gosper summable while the printed sum evaluates to $9/2$. -/
theorem not_gosperSummable_neg_one_pow_mul_ascPochhammer_half_imp_printed
    {K : Type*} [Field K] [CharZero K] :
    ¬ ∀ (d : ℕ) (c : K),
      IsGosperSummable
        (fun k : ℕ ↦ ((k : K) ^ d - c) * (-1 : K) ^ k * (ascPochhammer K k).eval (2⁻¹ : K)) →
        c = (-1 : K) ^ d * ∑ j ∈ Finset.range (d + 1),
          (d.choose j : K) * (Nat.bell d : K) / (2 : K) ^ (d - j) := by
  intro h
  have hsum : IsGosperSummable
      (fun k : ℕ ↦
        ((k : K) ^ 2 - (13 / 4 : K)) * (-1 : K) ^ k * (ascPochhammer K k).eval (2⁻¹ : K)) := by
    rw [gosperSummable_neg_one_pow_mul_ascPochhammer_half_iff]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hprinted := h 2 (13 / 4 : K) hsum
  have hrhs : (-1 : K) ^ 2 * ∑ j ∈ Finset.range 3,
      (Nat.choose 2 j : K) * (Nat.bell 2 : K) / (2 : K) ^ (2 - j) = (9 / 2 : K) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  rw [hrhs] at hprinted
  norm_num at hprinted

end Specializations

/-! ### 4. Concrete partial-sum identities -/

section ConcretePartialSums

private lemma sum_range_succ_eq_of_antidiff {K : Type*} [AddCommGroup K] (f F : ℕ → K)
    (h0 : F 0 = f 0) (hstep : ∀ n : ℕ, F (n + 1) - F n = f (n + 1)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k = F n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Finset.sum_range_succ, ih, ← hstep n, add_sub_cancel]

private lemma sum_fn_div_factorial {K : Type*} [Field K] [CharZero K] (P Q : K → K)
    (h0 : Q 0 = P 0)
    (hstep : ∀ x : K, Q (x + 1) - (x + 1) * Q x = P (x + 1)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P (k : K) / (k.factorial : K) =
      Q (n : K) / (n.factorial : K) := by
  refine sum_range_succ_eq_of_antidiff
    (fun k ↦ P (k : K) / (k.factorial : K))
    (fun m ↦ Q (m : K) / (m.factorial : K))
    (by simp [h0]) (fun m ↦ ?_) n
  have hm_fac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hstep (m : K)]
  field_simp [hm_fac, hm1]

private lemma sum_fn_mul_two_pow_div_factorial {K : Type*} [Field K] [CharZero K] (P Q : K → K)
    (h0 : 2 * Q 0 = P 0)
    (hstep : ∀ x : K, 2 * Q (x + 1) - (x + 1) * Q x = P (x + 1)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P (k : K) * (2 : K) ^ k / (k.factorial : K) =
      Q (n : K) * (2 : K) ^ (n + 1) / (n.factorial : K) := by
  refine sum_range_succ_eq_of_antidiff
    (fun k ↦ P (k : K) * (2 : K) ^ k / (k.factorial : K))
    (fun m ↦ Q (m : K) * (2 : K) ^ (m + 1) / (m.factorial : K))
    (by simp [← h0, mul_comm]) (fun m ↦ ?_) n
  have hm_fac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : (m : K) + 1 ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ (2 : K) (m + 1), ← hstep (m : K)]
  field_simp [hm_fac, hm1]

/-- Concrete partial sum (Introduction):
`∑ k ∈ range (n + 1), (k - 1) / k! = -1 / n!`. -/
theorem sum_sub_one_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) - 1) / (k.factorial : K) = -1 / (n.factorial : K) :=
  sum_fn_div_factorial (fun x ↦ x - 1) (fun _ ↦ -1) (by norm_num) (fun x ↦ by ring) n

/-- Concrete partial sum (Introduction):
`∑ k ∈ range (n + 1), (k^2 - 2) / k! = -(n + 2) / n!`. -/
theorem sum_sq_sub_two_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) ^ 2 - 2) / (k.factorial : K) =
      -((n : K) + 2) / (n.factorial : K) :=
  sum_fn_div_factorial (fun x ↦ x ^ 2 - 2) (fun x ↦ -(x + 2))
    (by norm_num) (fun x ↦ by ring) n

/-- Concrete partial sum (Introduction):
`∑ k ∈ range (n + 1), (k^3 - 5) / k! = -(n^2 + 3n + 5) / n!`. -/
theorem sum_cube_sub_five_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) ^ 3 - 5) / (k.factorial : K) =
      -((n : K) ^ 2 + 3 * (n : K) + 5) / (n.factorial : K) :=
  sum_fn_div_factorial (fun x ↦ x ^ 3 - 5) (fun x ↦ -(x ^ 2 + 3 * x + 5))
    (by norm_num) (fun x ↦ by ring) n

/-- Concrete partial sum (Introduction):
`∑ k ∈ range (n + 1), (k^4 - 15) / k! = -(n^3 + 4n^2 + 9n + 15) / n!`. -/
theorem sum_pow_four_sub_fifteen_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) ^ 4 - 15) / (k.factorial : K) =
      -((n : K) ^ 3 + 4 * (n : K) ^ 2 + 9 * (n : K) + 15) / (n.factorial : K) :=
  sum_fn_div_factorial (fun x ↦ x ^ 4 - 15) (fun x ↦ -(x ^ 3 + 4 * x ^ 2 + 9 * x + 15))
    (by norm_num) (fun x ↦ by ring) n

/-- Concrete partial sum (Section 4, $a = 1, z = 2, d = 1$):
`∑ k ∈ range (n + 1), (k - 2) * 2^k / k! = -2^(n + 1) / n!`. -/
theorem sum_sub_two_mul_two_pow_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) - 2) * (2 : K) ^ k / (k.factorial : K) =
      -(2 : K) ^ (n + 1) / (n.factorial : K) := by
  simpa using sum_fn_mul_two_pow_div_factorial (fun x : K ↦ x - 2) (fun _ : K ↦ -1)
    (by norm_num) (fun x : K ↦ by ring) n

/-- Concrete partial sum (Section 4, $a = 1, z = 2, d = 2$):
`∑ k ∈ range (n + 1), (k^2 - 6) * 2^k / k! = -(n + 3) * 2^(n + 1) / n!`. -/
theorem sum_sq_sub_six_mul_two_pow_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) ^ 2 - 6) * (2 : K) ^ k / (k.factorial : K) =
      -((n : K) + 3) * (2 : K) ^ (n + 1) / (n.factorial : K) :=
  sum_fn_mul_two_pow_div_factorial (fun x ↦ x ^ 2 - 6) (fun x ↦ -(x + 3))
    (by norm_num) (fun x ↦ by ring) n

/-- Concrete partial sum (Section 4, $a = 1, z = 2, d = 3$):
`∑ k ∈ range (n + 1), (k^3 - 22) * 2^k / k! = -(n^2 + 4n + 11) * 2^(n + 1) / n!`. -/
theorem sum_cube_sub_22_mul_two_pow_div_factorial {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) ^ 3 - 22) * (2 : K) ^ k / (k.factorial : K) =
      -((n : K) ^ 2 + 4 * (n : K) + 11) * (2 : K) ^ (n + 1) / (n.factorial : K) :=
  sum_fn_mul_two_pow_div_factorial (fun x ↦ x ^ 3 - 22) (fun x ↦ -(x ^ 2 + 4 * x + 11))
    (by norm_num) (fun x ↦ by ring) n

/-- Concrete partial sum (Section 4, $a = 1, z = 2, d = 4$):
`∑ k ∈ range (n + 1), (k^4 - 94) * 2^k / k! = -(n^3 + 5n^2 + 17n + 47) * 2^(n + 1) / n!`. -/
theorem sum_pow_four_sub_94_mul_two_pow_div_factorial
    {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) ^ 4 - 94) * (2 : K) ^ k / (k.factorial : K) =
      -((n : K) ^ 3 + 5 * (n : K) ^ 2 + 17 * (n : K) + 47) * (2 : K) ^ (n + 1) /
        (n.factorial : K) :=
  sum_fn_mul_two_pow_div_factorial (fun x ↦ x ^ 4 - 94)
    (fun x ↦ -(x ^ 3 + 5 * x ^ 2 + 17 * x + 47)) (by norm_num) (fun x ↦ by ring) n

/-- Concrete partial sum (Section 4, $a = 1, z = -1/2, d = 2$):
`∑ k ∈ range (n + 1), (k^2 - 11) * k! / (-2)^k = (n - 3) * (n + 1)! / (-2)^n - 8`. -/
theorem sum_sq_sub_11_mul_factorial_div_neg_two_pow
    {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k : K) ^ 2 - 11) * (k.factorial : K) / (-2 : K) ^ k =
      ((n : K) - 3) * ((n + 1).factorial : K) / (-2 : K) ^ n - 8 := by
  refine sum_range_succ_eq_of_antidiff
    (fun k ↦ ((k : K) ^ 2 - 11) * (k.factorial : K) / (-2 : K) ^ k)
    (fun m ↦ ((m : K) - 3) * ((m + 1).factorial : K) / (-2 : K) ^ m - 8)
    (by norm_num) (fun m ↦ ?_) n
  have hpow : (-2 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [Nat.factorial_succ (m + 1), pow_succ (-2 : K) m]
  push_cast
  field_simp [hpow]
  ring

end ConcretePartialSums

end Papers.arxiv_2210_13520
