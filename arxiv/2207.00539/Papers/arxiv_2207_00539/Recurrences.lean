module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00539.UnbiasedSquare
public import Papers.arxiv_2207_00539.UnbiasedTriangular
import Papers.arxiv_2207_00539.GeneratingFunctions

/-!
# Section 3 Inhomogeneous Recurrences and Small-N Parity

Formalizes the exact inhomogeneous recurrence relations Eqs. (1) and (2) and small-`N` parity
behavior in Section 3 (`arXiv:2207.00539v1`, lines 1760–1792) of Klotz and Sullivan under standard
Lean axioms:

* Power-series coefficient extraction `eq_zero_of_abs_tsum_eq_zero`.
* Exact third-order inhomogeneous recurrence Eq. (1) for `twoSidedSquareProbL N` (`N ≥ 5`, restoring
  the omitted `1 / 3` inhomogeneous prefactor) and disproof `twoSidedSquareProbL_rec_printed_ne` of
  the literal printed Eq. (1) for all `N ≥ 5`, `N ≠ 6`.
* Small-`N` values `P_8 = 1 / 32`, `P_9 = 31 / 384` and parity reversals `P_5 > P_6`, `P_7 > P_8`
  (`twoSidedSquareProbL_parity_small`).
* Exact fourth-order inhomogeneous recurrence Eq. (2) for `triDoubleProb N` (`N ≥ 6`), together
  with boundary counterexamples at `N = 4` and `N = 5` and strict initial monotonicity
  `δ_4 < δ_5 < δ_6 < δ_7` (`triDoubleProb_rec_printed_ne_four_five_and_mono`).

## Source correspondence

Corresponds to Section 3, Eqs. (1) and (2) (`arXiv:2207.00539v1`, lines 1760–1792).

## Formalization Notes

* Eq. (1) (`main.tex` lines 1774–1780) omits the factor `1 / 3` on the alternating inhomogeneous
  term; repaired in `twoSidedSquareProbL_rec` and disproved in `twoSidedSquareProbL_rec_printed_ne`.
* Eq. (2) (`main.tex` lines 1783–1789) holds identically for `N ≥ 6` (`triDoubleProb_rec`), but
  fails at the boundary initial indices `N = 4` and `N = 5`.
-/

public section

namespace Papers.arxiv_2207_00539

open Filter Finset
open scoped BigOperators

/-! ### 1. Power-Series Coefficient Uniqueness and Cauchy Convolution Helpers -/

lemma summable_mul_abs_pow {f : ℕ → ℝ} {R x : ℝ} (hx : |x| ≤ R)
    (hs : Summable fun n ↦ |f n| * R ^ n) : Summable fun n ↦ f n * x ^ n :=
  ((hs.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (abs_nonneg _)).congr
    fun n ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]).of_norm

lemma eq_zero_of_abs_tsum_eq_zero {d : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : Summable fun n ↦ |d n| * r ^ n) (h0 : ∀ x, |x| ≤ r → ∑' n, d n * x ^ n = 0) :
    ∀ n, d n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set M : ℝ := (r ^ (n + 1))⁻¹ * ∑' k, |d k| * r ^ k
    have hM0 : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))
      (tsum_nonneg fun k ↦ by positivity)
    have hle : ∀ x : ℝ, 0 < x → x ≤ r → |d n| ≤ x * M := by
      intro x hx0 hxr
      have hxs : Summable fun k ↦ d k * x ^ k :=
        summable_mul_abs_pow (by rw [abs_of_pos hx0]; exact hxr) hs
      have hsplit := hxs.sum_add_tsum_nat_add (n + 1)
      have hsum_pre : ∑ k ∈ Finset.range (n + 1), d k * x ^ k = d n * x ^ n := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
          rw [ih k (Finset.mem_range.mp hk), zero_mul]), zero_add]
      have hzero : d n * x ^ n + ∑' m, d (m + (n + 1)) * x ^ (m + (n + 1)) = 0 := by
        rw [← hsum_pre, hsplit, h0 x (by rw [abs_of_pos hx0]; exact hxr)]
      have htail_eq : ∑' m, d (m + (n + 1)) * x ^ (m + (n + 1)) =
          x ^ (n + 1) * ∑' m, d (m + (n + 1)) * x ^ m := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [pow_add]; ring
      rw [htail_eq] at hzero
      have htail_sum : Summable fun m ↦ |d (m + (n + 1))| * r ^ m := by
        refine (((summable_nat_add_iff (n + 1)).mpr hs).mul_left (r ^ (n + 1))⁻¹).congr
          fun m ↦ ?_
        have hpow : r ^ (m + (n + 1)) = r ^ (n + 1) * r ^ m := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [pow_ne_zero (n + 1) hr.ne']
      have htail_le : |∑' m, d (m + (n + 1)) * x ^ m| ≤ M := by
        have hm_sum : Summable fun m ↦ ‖d (m + (n + 1)) * x ^ m‖ :=
          htail_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxr m) (abs_nonneg _)
        refine (norm_tsum_le_tsum_norm hm_sum).trans ((hm_sum.tsum_le_tsum (fun m ↦ ?_)
          htail_sum).trans ?_)
        · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxr m) (abs_nonneg _)
        · have htsum_eq : ∑' m, |d (m + (n + 1))| * r ^ m =
              (r ^ (n + 1))⁻¹ * ∑' m, |d (m + (n + 1))| * r ^ (m + (n + 1)) := by
            rw [← tsum_mul_left]
            exact tsum_congr fun m ↦ by
              have hpow : r ^ (m + (n + 1)) = r ^ (n + 1) * r ^ m := by
                rw [← pow_add]; congr 1; omega
              rw [hpow]; field_simp [pow_ne_zero (n + 1) hr.ne']
          rw [htsum_eq]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg hr.le _))
          have hsp := hs.sum_add_tsum_nat_add (n + 1)
          have hpre : 0 ≤ ∑ k ∈ Finset.range (n + 1), |d k| * r ^ k :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
      have hxpow : x ^ n ≠ 0 := pow_ne_zero _ hx0.ne'
      have hd_eq : d n = -(x * ∑' m, d (m + (n + 1)) * x ^ m) := by
        apply mul_right_cancel₀ hxpow
        calc d n * x ^ n = -(x ^ (n + 1) * ∑' m, d (m + (n + 1)) * x ^ m) := by linarith
          _ = -(x * ∑' m, d (m + (n + 1)) * x ^ m) * x ^ n := by rw [pow_succ]; ring
      rw [hd_eq, abs_neg, abs_mul, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left htail_le hx0.le
    by_contra hne
    have hpos : 0 < |d n| := abs_pos.mpr hne
    set x := min r (|d n| / (2 * (M + 1)))
    have hx0 : 0 < x := lt_min hr (by positivity)
    have h2 : x * M ≤ |d n| * M / (2 * (M + 1)) := by
      calc x * M ≤ (|d n| / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0
        _ = |d n| * M / (2 * (M + 1)) := by ring
    have h3 : |d n| * M / (2 * (M + 1)) < |d n| := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * (M + 1))]
      nlinarith
    linarith [hle x hx0 (min_le_left _ _)]

private lemma hasSum_cauchy_sq_inv {a x : ℝ} (ha : 0 < a) (hx : |x ^ 2| < a) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * (a⁻¹) ^ (k + 2) * x ^ (2 * k)) ((a - x ^ 2)⁻¹ ^ 2) := by
  have hq : |a⁻¹ * (x ^ 2) ^ 1| < 1 := by
    rw [pow_one, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_lt_iff₀ ha, mul_one]; exact hx
  have hs := hasSum_geom_shift (a := a⁻¹) (q := a⁻¹) 0 1 hq
  have hval : a⁻¹ * (x ^ 2) ^ 0 / (1 - a⁻¹ * (x ^ 2) ^ 1) = (a - x ^ 2)⁻¹ := by
    have hax : a - x ^ 2 ≠ 0 := by linarith [(abs_lt.mp hx).2]
    have h1 : 1 - a⁻¹ * x ^ 2 ≠ 0 := by
      have hq2 := (abs_lt.mp hq).2; rw [pow_one] at hq2; linarith
    simp only [pow_zero, mul_one, pow_one]; rw [div_eq_iff h1]; field_simp [ha.ne', hax]
  rw [hval] at hs
  have hs' : HasSum (fun k ↦ (a⁻¹ * (a⁻¹) ^ k) * (x ^ 2) ^ k) ((a - x ^ 2)⁻¹) :=
    hs.congr_fun fun k ↦ by simp only [one_mul, add_zero, mul_assoc]
  have ha1 : Summable fun k ↦ |a⁻¹ * (a⁻¹) ^ k| * |x ^ 2| ^ k := by
    have hq' : |a⁻¹ * |x ^ 2| ^ 1| < 1 := by
      rwa [pow_one, abs_mul, abs_abs, ← abs_mul, ← pow_one (x ^ 2)]
    exact ((hasSum_geom_shift (a := a⁻¹) (q := a⁻¹) 0 1 hq').summable).congr fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (pow_nonneg (inv_nonneg.mpr ha.le) k)),
        abs_of_nonneg (sq_nonneg x)]
      simp only [one_mul, add_zero, mul_assoc]
  have hc := hasSum_cauchy_mul ha1 ha1
  rw [hs'.tsum_eq, ← sq] at hc
  refine hc.congr_fun fun k ↦ ?_
  have hsum : ∑ i ∈ Finset.range (k + 1), (a⁻¹ * (a⁻¹) ^ i) * (a⁻¹ * (a⁻¹) ^ (k - i)) =
      ((k : ℝ) + 1) * (a⁻¹) ^ (k + 2) := by
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (a⁻¹ * (a⁻¹) ^ i) * (a⁻¹ * (a⁻¹) ^ (k - i)) = (a⁻¹) ^ (k + 2) := fun i hi ↦ by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← pow_succ', ← pow_succ', ← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
  rw [hsum, ← pow_mul]

private lemma shifted_cauchy_mul_pow {f : ℕ → ℝ} {x S : ℝ} (m : ℕ)
    (hf : HasSum (fun k : ℕ ↦ f k * x ^ (2 * k)) S) :
    HasSum (fun n : ℕ ↦ (if n % 2 = m % 2 ∧ m ≤ n then f ((n - m) / 2) else 0) * x ^ n)
      (x ^ m * S) := by
  refine hasSum_step_seq m 2 (by omega)
    (fun n hn ↦ by
      have hnot : ¬(n % 2 = m % 2 ∧ m ≤ n) := fun h ↦ hn ((n - m) / 2) (by omega)
      simp [hnot])
    ((hf.mul_left (x ^ m)).congr_fun fun k ↦ ?_)
  have hcond : (2 * k + m) % 2 = m % 2 ∧ m ≤ 2 * k + m := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel,
    Nat.mul_div_right _ (by omega : 0 < 2), pow_add]
  ring

private lemma summable_nonneg_shift {p : ℕ → ℝ} {r : ℝ}
    (hsum : Summable fun n ↦ p n * r ^ n) (d : ℕ) :
    Summable fun n ↦ (if d ≤ n then p (n - d) else 0) * r ^ n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hsum
  · exact (hasSum_step_seq d 1 Nat.one_pos (fun n hn ↦ by
      have : n < d := by by_contra hle; exact hn (n - d) (by omega)
      simp [not_le.mpr this]) ((hsum.hasSum.mul_left (r ^ d)).congr_fun fun k ↦ by
      have hle : d ≤ k + d := by omega
      simp only [one_mul, Nat.add_sub_cancel, pow_add, hle, ↓reduceIte]; ring)).summable

private lemma hasSum_char_mul_sq {p : ℕ → ℝ} {c1 c2 c3 c4 r : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hsum : Summable fun n ↦ p n * r ^ n) {x : ℝ} (hx : |x| ≤ r) :
    HasSum (fun n : ℕ ↦ (p n + c1 * (if 1 ≤ n then p (n - 1) else 0) +
        c2 * (if 2 ≤ n then p (n - 2) else 0) +
        c3 * (if 3 ≤ n then p (n - 3) else 0) +
        c4 * (if 4 ≤ n then p (n - 4) else 0)) * x ^ n)
      ((1 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) * ∑' n, p n * x ^ n) := by
  have hpx := (summable_mul_pow_of_le hp hsum hx).hasSum
  have hshift : ∀ (d : ℕ) (c : ℝ),
      HasSum (fun n : ℕ ↦ (c * (if d ≤ n then p (n - d) else 0)) * x ^ n)
        (c * x ^ d * ∑' n, p n * x ^ n) := by
    intro d c
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [pow_zero, mul_one]
      exact (hpx.mul_left c).congr_fun fun n ↦ by simp; ring
    · refine hasSum_step_seq d 1 Nat.one_pos (fun n hn ↦ by
          have : n < d := by by_contra hle; exact hn (n - d) (by omega)
          simp [not_le.mpr this])
        ((hpx.mul_left (c * x ^ d)).congr_fun fun k ↦ by
          have hle : d ≤ k + d := by omega
          simp only [one_mul, Nat.add_sub_cancel, pow_add, hle, ↓reduceIte]; ring)
  have hcomb := (((hpx.add (hshift 1 c1)).add (hshift 2 c2)).add (hshift 3 c3)).add (hshift 4 c4)
  have hS : (∑' b, p b * x ^ b) + c1 * x ^ 1 * (∑' n, p n * x ^ n) +
      c2 * x ^ 2 * (∑' n, p n * x ^ n) + c3 * x ^ 3 * (∑' n, p n * x ^ n) +
      c4 * x ^ 4 * (∑' n, p n * x ^ n) =
      (1 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) * ∑' n, p n * x ^ n := by ring
  rw [← hS]
  exact hcomb.congr_fun fun n ↦ by ring

private lemma abs_add5 (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)

/-! ### 2. Square-Ladder Recurrence Eq. (1) and Small-N Parity Reversals -/

private noncomputable def sqInh (n : ℕ) : ℝ :=
  if n < 5 then 0
  else (1 / 3 : ℝ) * (if Even n then -(((n : ℝ) - 6) * (1 / 2 : ℝ) ^ ((n + 4) / 2))
    else ((n : ℝ) - 3) * (1 / 2 : ℝ) ^ ((n + 3) / 2))

private lemma sqInh_eq (n : ℕ) :
    (if n % 2 = 5 % 2 ∧ 5 ≤ n then
      (1 / 6 : ℝ) * ((((n - 5) / 2 : ℕ) : ℝ) + 1) * (2⁻¹) ^ ((n - 5) / 2 + 2) else 0) +
    (if n % 2 = 8 % 2 ∧ 8 ≤ n then
      (-1 / 24 : ℝ) * ((((n - 8) / 2 : ℕ) : ℝ) + 1) * (2⁻¹) ^ ((n - 8) / 2 + 2) else 0) =
    sqInh n := by
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · have hn5 : ¬(n % 2 = 5 % 2 ∧ 5 ≤ n) := by omega
    have hn8 : ¬(n % 2 = 8 % 2 ∧ 8 ≤ n) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn5, ite_eq_right_iff.mpr fun h ↦ absurd h hn8]
    simp [sqInh, hlt]
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : ¬((2 * k) % 2 = 5 % 2 ∧ 5 ≤ 2 * k) := by omega
      rcases lt_or_ge k 4 with hk4 | hk4
      · have hk3 : k = 3 := by omega
        subst hk3
        have h2 : ¬((2 * 3) % 2 = 8 % 2 ∧ 8 ≤ 2 * 3) := by omega
        have hev : Even (2 * 3) := ⟨3, rfl⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        simp only [add_zero, sqInh, hev, show ¬(2 * 3 < 5) by omega, ↓reduceIte]
        norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
        have h2 : (2 * (m + 4)) % 2 = 8 % 2 ∧ 8 ≤ 2 * (m + 4) := ⟨by omega, by omega⟩
        have hev : Even (2 * (m + 4)) := ⟨m + 4, two_mul _⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        simp only [zero_add, sqInh, hev, show ¬(2 * (m + 4) < 5) by omega, ↓reduceIte]
        rw [show (2 * (m + 4) - 8) / 2 = m by omega,
          show (2 * (m + 4) + 4) / 2 = m + 6 by omega,
          show (m + 6 : ℕ) = (m + 2) + 4 by omega, pow_add]
        push_cast; ring
    · have h2 : ¬((2 * k + 1) % 2 = 8 % 2 ∧ 8 ≤ 2 * k + 1) := by omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have h1 : (2 * (m + 2) + 1) % 2 = 5 % 2 ∧ 5 ≤ 2 * (m + 2) + 1 := ⟨by omega, by omega⟩
      have hodd : ¬Even (2 * (m + 2) + 1) := by rintro ⟨j, hj⟩; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      simp only [add_zero, sqInh, hodd, show ¬(2 * (m + 2) + 1 < 5) by omega, ↓reduceIte]
      rw [show (2 * (m + 2) + 1 - 5) / 2 = m by omega,
        show (2 * (m + 2) + 1 + 3) / 2 = m + 4 by omega,
        show (m + 4 : ℕ) = (m + 2) + 2 by omega, pow_add]
      push_cast; ring

private lemma hasSum_sqInh {x : ℝ} (hx : |x| ≤ 1 / 2) :
    HasSum (fun n ↦ sqInh n * x ^ n) (x ^ 5 * (4 - x ^ 3) / (24 * (2 - x ^ 2) ^ 2)) := by
  have hx2 : |x ^ 2| < 2 := by rw [abs_pow]; linarith [pow_le_pow_left₀ (abs_nonneg x) hx 2]
  have hsq := hasSum_cauchy_sq_inv (a := 2) (by norm_num) hx2
  have hodd := shifted_cauchy_mul_pow
    (f := fun k ↦ (1 / 6 : ℝ) * ((k : ℝ) + 1) * (2⁻¹) ^ (k + 2))
    5 ((hsq.mul_left (1 / 6)).congr_fun fun k ↦ by ring)
  have heven := shifted_cauchy_mul_pow
    (f := fun k ↦ (-1 / 24 : ℝ) * ((k : ℝ) + 1) * (2⁻¹) ^ (k + 2))
    8 ((hsq.mul_left (-1 / 24)).congr_fun fun k ↦ by ring)
  have h2 : 2 - x ^ 2 ≠ 0 := by linarith [(abs_lt.mp hx2).2]
  have hcomb := (hodd.add heven).congr_fun fun n ↦ by rw [← add_mul, sqInh_eq n]
  convert hcomb using 1
  field_simp [h2]; ring

private lemma summable_sqInh_abs : Summable fun n ↦ |sqInh n| * (1 / 2 : ℝ) ^ n := by
  have hdom : Summable fun n : ℕ ↦ ((n : ℝ) + 4) * (1 / 2 : ℝ) ^ n :=
    ((summable_norm_pow_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) 1
      (by norm_num)).add ((hasSum_geometric_of_abs_lt_one
      (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.mul_left 4)).congr fun n ↦ by
        simp; ring
  refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  dsimp only [sqInh]; split_ifs with h5 hev
  · rw [abs_zero]; positivity
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_neg, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ ((n + 4) / 2))]
    have hpow : (1 / 2 : ℝ) ^ ((n + 4) / 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hn6 : |(n : ℝ) - 6| ≤ (n : ℝ) + 4 := by
      rw [abs_le]; constructor <;> linarith [show (5 : ℝ) ≤ n by exact_mod_cast (not_lt.mp h5)]
    calc (1 / 3 : ℝ) * (|(n : ℝ) - 6| * (1 / 2 : ℝ) ^ ((n + 4) / 2))
        ≤ 1 * (((n : ℝ) + 4) * 1) := mul_le_mul (by norm_num)
          (mul_le_mul hn6 hpow (by positivity) (by positivity)) (by positivity) (by norm_num)
      _ = (n : ℝ) + 4 := by ring
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ ((n + 3) / 2))]
    have hpow : (1 / 2 : ℝ) ^ ((n + 3) / 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hn3 : |(n : ℝ) - 3| ≤ (n : ℝ) + 4 := by
      rw [abs_le]; constructor <;> linarith [show (5 : ℝ) ≤ n by exact_mod_cast (not_lt.mp h5)]
    calc (1 / 3 : ℝ) * (|(n : ℝ) - 3| * (1 / 2 : ℝ) ^ ((n + 3) / 2))
        ≤ 1 * (((n : ℝ) + 4) * 1) := mul_le_mul (by norm_num)
          (mul_le_mul hn3 hpow (by positivity) (by positivity)) (by positivity) (by norm_num)
      _ = (n : ℝ) + 4 := by ring

/-- Exact third-order inhomogeneous recurrence Eq. (1) for the unbiased double-sided square
ladder `L_∞` (`N ≥ 5`), restoring the omitted `1 / 3` inhomogeneous prefactor. -/
theorem twoSidedSquareProbL_rec (N : ℕ) (hN : 5 ≤ N) :
    twoSidedSquareProbL N = twoSidedSquareProbL (N - 1) / 2 +
      twoSidedSquareProbL (N - 2) / 2 - twoSidedSquareProbL (N - 3) / 8 +
      (1 / 3 : ℝ) * (if Even N then -(((N : ℝ) - 6) * (1 / 2 : ℝ) ^ ((N + 4) / 2))
        else ((N : ℝ) - 3) * (1 / 2 : ℝ) ^ ((N + 3) / 2)) := by
  let lhs : ℕ → ℝ := fun n ↦ twoSidedSquareProbL n +
    (-1 / 2 : ℝ) * (if 1 ≤ n then twoSidedSquareProbL (n - 1) else 0) +
    (-1 / 2 : ℝ) * (if 2 ≤ n then twoSidedSquareProbL (n - 2) else 0) +
    (1 / 8 : ℝ) * (if 3 ≤ n then twoSidedSquareProbL (n - 3) else 0) +
    (0 : ℝ) * (if 4 ≤ n then twoSidedSquareProbL (n - 4) else 0)
  have hsum_sq : Summable fun n ↦ twoSidedSquareProbL n * (1 / 2 : ℝ) ^ n :=
    (twoSidedSquare_length_ogf (by norm_num)).1.summable
  have hLHS : ∀ x : ℝ, |x| ≤ 1 / 2 →
      HasSum (fun n ↦ lhs n * x ^ n) (x ^ 5 * (4 - x ^ 3) / (24 * (2 - x ^ 2) ^ 2)) := by
    intro x hx
    have hs := hasSum_char_mul_sq (c1 := -1 / 2) (c2 := -1 / 2) (c3 := 1 / 8) (c4 := 0)
      twoSidedSquareProbL_nonneg hsum_sq hx
    convert hs using 1
    rw [(twoSidedSquare_length_ogf (hx.trans (by norm_num))).2]
    have hx' := abs_le.mp hx
    have h2_lt : x ^ 2 < 2 := by nlinarith
    have h2 : x ^ 2 - 2 ≠ 0 := by linarith
    have h2' : 2 - x ^ 2 ≠ 0 := by linarith
    have hq : x ^ 3 - 4 * x ^ 2 - 4 * x + 8 ≠ 0 := by nlinarith [sq_nonneg x]
    have hden1 : 24 * (2 - x ^ 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h2')
    have hden2 : 3 * (x ^ 2 - 2) ^ 2 * (x ^ 3 - 4 * x ^ 2 - 4 * x + 8) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2)) hq
    rw [mul_div_assoc', div_eq_div_iff hden1 hden2]; ring
  have hL_abs : Summable fun n ↦ |lhs n| * (1 / 2 : ℝ) ^ n := by
    have hsh := summable_nonneg_shift hsum_sq
    refine (((hsum_sq.add ((hsh 1).mul_left (1 / 2))).add ((hsh 2).mul_left (1 / 2))).add
      ((hsh 3).mul_left (1 / 8))).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hnn := twoSidedSquareProbL_nonneg
    dsimp only [lhs]
    have htri : |twoSidedSquareProbL n +
        (-1 / 2 : ℝ) * (if 1 ≤ n then twoSidedSquareProbL (n - 1) else 0) +
        (-1 / 2 : ℝ) * (if 2 ≤ n then twoSidedSquareProbL (n - 2) else 0) +
        (1 / 8 : ℝ) * (if 3 ≤ n then twoSidedSquareProbL (n - 3) else 0) +
        (0 : ℝ) * (if 4 ≤ n then twoSidedSquareProbL (n - 4) else 0)| ≤
        twoSidedSquareProbL n + (1 / 2) * (if 1 ≤ n then twoSidedSquareProbL (n - 1) else 0) +
        (1 / 2) * (if 2 ≤ n then twoSidedSquareProbL (n - 2) else 0) +
        (1 / 8) * (if 3 ≤ n then twoSidedSquareProbL (n - 3) else 0) := by
      refine (abs_add5 _ _ _ _ _).trans ?_
      have h0 := abs_of_nonneg (hnn n)
      have h1 : |if 1 ≤ n then twoSidedSquareProbL (n - 1) else 0| =
          if 1 ≤ n then twoSidedSquareProbL (n - 1) else 0 :=
        abs_of_nonneg (by split_ifs; exacts [hnn _, le_rfl])
      have h2 : |if 2 ≤ n then twoSidedSquareProbL (n - 2) else 0| =
          if 2 ≤ n then twoSidedSquareProbL (n - 2) else 0 :=
        abs_of_nonneg (by split_ifs; exacts [hnn _, le_rfl])
      have h3 : |if 3 ≤ n then twoSidedSquareProbL (n - 3) else 0| =
          if 3 ≤ n then twoSidedSquareProbL (n - 3) else 0 :=
        abs_of_nonneg (by split_ifs; exacts [hnn _, le_rfl])
      simp only [abs_mul, h0, h1, h2, h3]; norm_num
    calc |lhs n| * (1 / 2 : ℝ) ^ n ≤ _ * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = _ := by ring
  have hd_sum : Summable fun n ↦ |lhs n - sqInh n| * (1 / 2 : ℝ) ^ n :=
    (hL_abs.add summable_sqInh_abs).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans_eq (by ring)
  have heq := eq_zero_of_abs_tsum_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hd_sum fun x hx ↦ by
    have hdiff := (hLHS x hx).sub (hasSum_sqInh hx)
    rw [sub_self] at hdiff
    exact (hdiff.congr_fun fun n ↦ by ring).tsum_eq
  have h0 := heq N
  have h1 : 1 ≤ N := by omega
  have h2 : 2 ≤ N := by omega
  have h3 : 3 ≤ N := by omega
  have h5 : ¬N < 5 := by omega
  dsimp only [lhs, sqInh] at h0
  simp only [h1, h2, h3, h5, ↓reduceIte, zero_mul, add_zero] at h0
  linarith

/-- Erratum disproof: the literal printed Eq. (1) (`arXiv:2207.00539v1`, lines 1774–1780),
which omits the `1 / 3` factor on the inhomogeneous term, fails for every `N ≥ 5` with `N ≠ 6`. -/
theorem twoSidedSquareProbL_rec_printed_ne {N : ℕ} (hN : 5 ≤ N) (hN6 : N ≠ 6) :
    twoSidedSquareProbL N ≠ twoSidedSquareProbL (N - 1) / 2 +
      twoSidedSquareProbL (N - 2) / 2 - twoSidedSquareProbL (N - 3) / 8 +
      (if Even N then -(((N : ℝ) - 6) * (1 / 2 : ℝ) ^ ((N + 4) / 2))
        else ((N : ℝ) - 3) * (1 / 2 : ℝ) ^ ((N + 3) / 2)) := by
  rw [twoSidedSquareProbL_rec N hN]
  intro hEq
  have hzero : (if Even N then -(((N : ℝ) - 6) * (1 / 2 : ℝ) ^ ((N + 4) / 2))
      else ((N : ℝ) - 3) * (1 / 2 : ℝ) ^ ((N + 3) / 2)) = 0 := by linarith
  split_ifs at hzero with hev
  · have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ ((N + 4) / 2) := by positivity
    have h6 : (N : ℝ) = 6 := by nlinarith
    exact hN6 (by exact_mod_cast h6)
  · have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ ((N + 3) / 2) := by positivity
    have h3 : (N : ℝ) = 3 := by nlinarith
    have : N = 3 := by exact_mod_cast h3
    omega

/-- Exact square-ladder values `P_8 = 1 / 32`, `P_9 = 31 / 384`, and small-`N` parity reversals
`P_5 > P_6` and `P_7 > P_8` (`twoSidedSquareProbL`). -/
theorem twoSidedSquareProbL_parity_small :
    twoSidedSquareProbL 8 = 1 / 32 ∧ twoSidedSquareProbL 9 = 31 / 384 ∧
      twoSidedSquareProbL 5 > twoSidedSquareProbL 6 ∧
      twoSidedSquareProbL 7 > twoSidedSquareProbL 8 := by
  have hinit := twoSidedSquareProbL_init
  have h8 : twoSidedSquareProbL 8 = 1 / 32 := by
    have h := twoSidedSquareProbL_rec 8 (by omega)
    have hev : Even 8 := by decide
    simp only [hev, ↓reduceIte] at h
    norm_num [hinit.2.2.2.2.2.1, hinit.2.2.2.2.2.2.1, hinit.2.2.2.2.2.2.2] at h
    linarith
  have h9 : twoSidedSquareProbL 9 = 31 / 384 := by
    have h := twoSidedSquareProbL_rec 9 (by omega)
    have hodd : ¬Even 9 := by decide
    simp only [hodd, ↓reduceIte] at h
    norm_num [h8, hinit.2.2.2.2.2.2.1, hinit.2.2.2.2.2.2.2] at h
    linarith
  refine ⟨h8, h9, ?_, ?_⟩
  · norm_num [hinit.2.2.2.2.2.1, hinit.2.2.2.2.2.2.1]
  · norm_num [hinit.2.2.2.2.2.2.2, h8]

/-! ### 3. Triangular-Ladder Recurrence Eq. (2) and Boundary Counterexamples -/

private noncomputable def triInh (n : ℕ) : ℝ :=
  if n < 4 then 0
  else if n = 4 then 1 / 54
  else if n = 5 then 1 / 54
  else (1 / 16 : ℝ) * (if Even n then (5 / 2 * (n : ℝ) + 7) * (1 / 3 : ℝ) ^ ((n + 2) / 2)
    else (3 / 2 * (n : ℝ) + 7 / 2) * (1 / 3 : ℝ) ^ ((n + 1) / 2))

private lemma triInh_eq (n : ℕ) :
    (if n = 4 then (1 / 54 : ℝ) else 0) + (if n = 5 then (1 / 54 : ℝ) else 0) +
    (if n % 2 = 6 % 2 ∧ 6 ≤ n then
      (5 / 144 : ℝ) * ((((n - 6) / 2 : ℕ) : ℝ) + 1) * (3⁻¹) ^ ((n - 6) / 2 + 2) +
      (17 / 432 : ℝ) * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ ((n - 6) / 2) else 0) +
    (if n % 2 = 7 % 2 ∧ 7 ≤ n then
      (1 / 48 : ℝ) * ((((n - 7) / 2 : ℕ) : ℝ) + 1) * (3⁻¹) ^ ((n - 7) / 2 + 2) +
      (11 / 432 : ℝ) * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ ((n - 7) / 2) else 0) =
    triInh n := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have hE : ¬(n % 2 = 6 % 2 ∧ 6 ≤ n) := by omega
    have hO : ¬(n % 2 = 7 % 2 ∧ 7 ≤ n) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4, ite_eq_right_iff.mpr fun h ↦ absurd h h5,
      ite_eq_right_iff.mpr fun h ↦ absurd h hE, ite_eq_right_iff.mpr fun h ↦ absurd h hO]
    simp [triInh, hlt]
  · rcases eq_or_ne n 4 with rfl | hn4
    · norm_num [triInh]
    · rcases eq_or_ne n 5 with rfl | hn5
      · norm_num [triInh]
      · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
          have hE : (2 * (m + 3)) % 2 = 6 % 2 ∧ 6 ≤ 2 * (m + 3) := ⟨by omega, by omega⟩
          have hO : ¬((2 * (m + 3)) % 2 = 7 % 2 ∧ 7 ≤ 2 * (m + 3)) := by omega
          have hev : Even (2 * (m + 3)) := ⟨m + 3, two_mul _⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn4,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn5,
            ite_eq_left_iff.mpr fun h ↦ absurd hE h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hO]
          simp only [zero_add, add_zero, triInh, hn4, hn5, show ¬(2 * (m + 3) < 4) by omega,
            hev, ↓reduceIte]
          rw [show (2 * (m + 3) - 6) / 2 = m by omega,
            show (2 * (m + 3) + 2) / 2 = m + 4 by omega,
            show (m + 4 : ℕ) = m + 4 by rfl, show (m + 2 : ℕ) = m + 2 by rfl]
          push_cast; simp only [pow_add]; ring
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
          have hE : ¬((2 * (m + 3) + 1) % 2 = 6 % 2 ∧ 6 ≤ 2 * (m + 3) + 1) := by omega
          have hO : (2 * (m + 3) + 1) % 2 = 7 % 2 ∧ 7 ≤ 2 * (m + 3) + 1 := ⟨by omega, by omega⟩
          have hodd : ¬Even (2 * (m + 3) + 1) := by rintro ⟨j, hj⟩; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn4,
            ite_eq_right_iff.mpr fun h ↦ absurd h hn5,
            ite_eq_right_iff.mpr fun h ↦ absurd h hE,
            ite_eq_left_iff.mpr fun h ↦ absurd hO h]
          simp only [zero_add, triInh, hn4, hn5, show ¬(2 * (m + 3) + 1 < 4) by omega,
            hodd, ↓reduceIte]
          rw [show (2 * (m + 3) + 1 - 7) / 2 = m by omega,
            show (2 * (m + 3) + 1 + 1) / 2 = m + 4 by omega]
          push_cast; simp only [pow_add]; ring

private lemma hasSum_triInh {x : ℝ} (hx : |x| ≤ 1 / 2) :
    HasSum (fun n ↦ triInh n * x ^ n)
      (-x ^ 4 * (x - 2) * (x + 2) * (x ^ 3 + 3 * x ^ 2 + 6 * x + 6) / (144 * (x ^ 2 - 3) ^ 2)) := by
  have hx2 : |x ^ 2| < 3 := by rw [abs_pow]; linarith [pow_le_pow_left₀ (abs_nonneg x) hx 2]
  have hsq := hasSum_cauchy_sq_inv (a := 3) (by norm_num) hx2
  have hq1 : |(1 / 3 : ℝ) * (x ^ 2) ^ 1| < 1 := by
    rw [pow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]; linarith [hx2]
  have hlin : HasSum (fun k : ℕ ↦ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k * x ^ (2 * k))
      ((3 - x ^ 2)⁻¹) := by
    have hgeom := hasSum_geom_shift (a := 1 / 3) (q := 1 / 3) 0 1 hq1
    have hval : (1 / 3 : ℝ) * (x ^ 2) ^ 0 / (1 - 1 / 3 * (x ^ 2) ^ 1) = (3 - x ^ 2)⁻¹ := by
      have h3 : 3 - x ^ 2 ≠ 0 := by linarith [(abs_lt.mp hx2).2]
      have h1 : 1 - 1 / 3 * x ^ 2 ≠ 0 := by
        have hq' := (abs_lt.mp hq1).2; rw [pow_one] at hq'; linarith
      simp only [pow_zero, mul_one, pow_one]; rw [div_eq_iff h1]; field_simp [h3]
    rw [hval] at hgeom
    exact hgeom.congr_fun fun k ↦ by simp only [one_mul, add_zero, ← pow_mul]
  have hEven := shifted_cauchy_mul_pow
    (f := fun k ↦ (5 / 144 : ℝ) * ((k : ℝ) + 1) * (3⁻¹) ^ (k + 2) +
      (17 / 432 : ℝ) * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k)
    6 (((hsq.mul_left (5 / 144)).add (hlin.mul_left (17 / 432))).congr_fun fun k ↦ by ring)
  have hOdd := shifted_cauchy_mul_pow
    (f := fun k ↦ (1 / 48 : ℝ) * ((k : ℝ) + 1) * (3⁻¹) ^ (k + 2) +
      (11 / 432 : ℝ) * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k)
    7 (((hsq.mul_left (1 / 48)).add (hlin.mul_left (11 / 432))).congr_fun fun k ↦ by ring)
  have h4 : HasSum (fun n : ℕ ↦ (if n = 4 then (1 / 54 : ℝ) else 0) * x ^ n) (1 / 54 * x ^ 4) :=
    (hasSum_ite_eq 4 (1 / 54 * x ^ 4)).congr_fun fun n ↦ by split_ifs with h <;> simp [h]
  have h5 : HasSum (fun n : ℕ ↦ (if n = 5 then (1 / 54 : ℝ) else 0) * x ^ n) (1 / 54 * x ^ 5) :=
    (hasSum_ite_eq 5 (1 / 54 * x ^ 5)).congr_fun fun n ↦ by split_ifs with h <;> simp [h]
  have h3 : 3 - x ^ 2 ≠ 0 := by linarith [(abs_lt.mp hx2).2]
  have hcomb := (((h4.add h5).add hEven).add hOdd).congr_fun fun n ↦ by
    rw [← add_mul, ← add_mul, ← add_mul, triInh_eq n]
  convert hcomb using 1
  rw [show x ^ 2 - 3 = -(3 - x ^ 2) by ring]
  field_simp [h3]; ring

private lemma summable_triInh_abs : Summable fun n ↦ |triInh n| * (1 / 2 : ℝ) ^ n := by
  have hdom : Summable fun n : ℕ ↦ (3 * (n : ℝ) + 8) * (1 / 2 : ℝ) ^ n :=
    (((summable_norm_pow_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) 1
      (by norm_num)).mul_left 3).add ((hasSum_geometric_of_abs_lt_one
      (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.mul_left 8)).congr fun n ↦ by
        simp; ring
  refine hdom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  dsimp only [triInh]; split_ifs with hlt h4 h5 hev
  · rw [abs_zero]; positivity
  · norm_num; linarith
  · norm_num; linarith
  · rw [abs_of_nonneg (by positivity)]
    nlinarith [show (1 / 3 : ℝ) ^ ((n + 2) / 2) ≤ 1 from pow_le_one₀ (by positivity) (by norm_num)]
  · rw [abs_of_nonneg (by positivity)]
    nlinarith [show (1 / 3 : ℝ) ^ ((n + 1) / 2) ≤ 1 from pow_le_one₀ (by positivity) (by norm_num)]

/-- Exact fourth-order inhomogeneous recurrence Eq. (2) for the unbiased double-sided triangular
ladder `Δ_∞` (`N ≥ 6`, `main.tex` lines 1783–1789). -/
theorem triDoubleProb_rec (N : ℕ) (hN : 6 ≤ N) :
    triDoubleProb N = 5 / 6 * triDoubleProb (N - 1) - 1 / 18 * triDoubleProb (N - 2) +
      1 / 6 * triDoubleProb (N - 3) - 1 / 36 * triDoubleProb (N - 4) +
      (1 / 16 : ℝ) * (if Even N then (5 / 2 * (N : ℝ) + 7) * (1 / 3 : ℝ) ^ ((N + 2) / 2)
        else (3 / 2 * (N : ℝ) + 7 / 2) * (1 / 3 : ℝ) ^ ((N + 1) / 2)) := by
  let lhs : ℕ → ℝ := fun n ↦ triDoubleProb n +
    (-5 / 6 : ℝ) * (if 1 ≤ n then triDoubleProb (n - 1) else 0) +
    (1 / 18 : ℝ) * (if 2 ≤ n then triDoubleProb (n - 2) else 0) +
    (-1 / 6 : ℝ) * (if 3 ≤ n then triDoubleProb (n - 3) else 0) +
    (1 / 36 : ℝ) * (if 4 ≤ n then triDoubleProb (n - 4) else 0)
  have hsum_tri : Summable fun n ↦ triDoubleProb n * (1 / 2 : ℝ) ^ n :=
    summable_mul_pow_of_le triDoubleProb_nonneg triDouble_summable (by norm_num)
  have hLHS : ∀ x : ℝ, |x| ≤ 1 / 2 → HasSum (fun n ↦ lhs n * x ^ n)
      (-x ^ 4 * (x - 2) * (x + 2) * (x ^ 3 + 3 * x ^ 2 + 6 * x + 6) / (144 * (x ^ 2 - 3) ^ 2)) := by
    intro x hx
    have hs := hasSum_char_mul_sq (c1 := -5 / 6) (c2 := 1 / 18) (c3 := -1 / 6) (c4 := 1 / 36)
      triDoubleProb_nonneg hsum_tri hx
    convert hs using 1
    rw [triDouble_ogf (hx.trans (by norm_num))]
    have hx' := abs_le.mp hx
    have h3 : x ^ 2 - 3 ≠ 0 := by nlinarith
    have hq : x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36 ≠ 0 := by
      have : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    have hden1 : 144 * (x ^ 2 - 3) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)
    have hden2 : 4 * (x ^ 2 - 3) ^ 2 * (x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)) hq
    rw [mul_div_assoc', div_eq_div_iff hden1 hden2]; ring
  have hL_abs : Summable fun n ↦ |lhs n| * (1 / 2 : ℝ) ^ n := by
    have hsh := summable_nonneg_shift hsum_tri
    refine ((((hsum_tri.add ((hsh 1).mul_left (5 / 6))).add ((hsh 2).mul_left (1 / 18))).add
      ((hsh 3).mul_left (1 / 6))).add ((hsh 4).mul_left (1 / 36))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    have hnn := triDoubleProb_nonneg
    dsimp only [lhs]
    have htri : |triDoubleProb n + (-5 / 6) * (if 1 ≤ n then triDoubleProb (n - 1) else 0) +
        (1 / 18) * (if 2 ≤ n then triDoubleProb (n - 2) else 0) +
        (-1 / 6) * (if 3 ≤ n then triDoubleProb (n - 3) else 0) +
        (1 / 36) * (if 4 ≤ n then triDoubleProb (n - 4) else 0)| ≤
        triDoubleProb n + (5 / 6) * (if 1 ≤ n then triDoubleProb (n - 1) else 0) +
        (1 / 18) * (if 2 ≤ n then triDoubleProb (n - 2) else 0) +
        (1 / 6) * (if 3 ≤ n then triDoubleProb (n - 3) else 0) +
        (1 / 36) * (if 4 ≤ n then triDoubleProb (n - 4) else 0) := by
      refine (abs_add5 _ _ _ _ _).trans ?_
      have h0 := abs_of_nonneg (hnn n)
      have h1 : |if 1 ≤ n then triDoubleProb (n - 1) else 0| =
          if 1 ≤ n then triDoubleProb (n - 1) else 0 :=
        abs_of_nonneg (by split_ifs; exacts [hnn _, le_rfl])
      have h2 : |if 2 ≤ n then triDoubleProb (n - 2) else 0| =
          if 2 ≤ n then triDoubleProb (n - 2) else 0 :=
        abs_of_nonneg (by split_ifs; exacts [hnn _, le_rfl])
      have h3 : |if 3 ≤ n then triDoubleProb (n - 3) else 0| =
          if 3 ≤ n then triDoubleProb (n - 3) else 0 :=
        abs_of_nonneg (by split_ifs; exacts [hnn _, le_rfl])
      have h4 : |if 4 ≤ n then triDoubleProb (n - 4) else 0| =
          if 4 ≤ n then triDoubleProb (n - 4) else 0 :=
        abs_of_nonneg (by split_ifs; exacts [hnn _, le_rfl])
      simp only [abs_mul, h0, h1, h2, h3, h4]; norm_num
    calc |lhs n| * (1 / 2 : ℝ) ^ n ≤ _ * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = _ := by ring
  have hd_sum : Summable fun n ↦ |lhs n - triInh n| * (1 / 2 : ℝ) ^ n :=
    (hL_abs.add summable_triInh_abs).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans_eq (by ring)
  have heq := eq_zero_of_abs_tsum_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hd_sum fun x hx ↦ by
    have hdiff := (hLHS x hx).sub (hasSum_triInh hx)
    rw [sub_self] at hdiff
    exact (hdiff.congr_fun fun n ↦ by ring).tsum_eq
  have h0 := heq N
  have h1 : 1 ≤ N := by omega
  have h2 : 2 ≤ N := by omega
  have h3 : 3 ≤ N := by omega
  have h4 : 4 ≤ N := by omega
  have hlt : ¬N < 4 := by omega
  have hn4 : N ≠ 4 := by omega
  have hn5 : N ≠ 5 := by omega
  dsimp only [lhs, triInh] at h0
  simp only [h1, h2, h3, h4, hlt, hn4, hn5, ↓reduceIte] at h0
  linarith

/-- Boundary counterexamples and strict initial monotonicity for `triDoubleProb` (`Δ_∞`):
printed Eq. (2) fails at `N = 4` and `N = 5`, while `δ_4 < δ_5 < δ_6 < δ_7`. -/
theorem triDoubleProb_rec_printed_ne_four_five_and_mono :
    (triDoubleProb 4 ≠ 5 / 6 * triDoubleProb 3 - 1 / 18 * triDoubleProb 2 +
        1 / 6 * triDoubleProb 1 - 1 / 36 * triDoubleProb 0 +
        (1 / 16 : ℝ) * ((5 / 2 * (4 : ℝ) + 7) * (1 / 3 : ℝ) ^ ((4 + 2) / 2))) ∧
      (triDoubleProb 5 ≠ 5 / 6 * triDoubleProb 4 - 1 / 18 * triDoubleProb 3 +
        1 / 6 * triDoubleProb 2 - 1 / 36 * triDoubleProb 1 +
        (1 / 16 : ℝ) * ((3 / 2 * (5 : ℝ) + 7 / 2) * (1 / 3 : ℝ) ^ ((5 + 1) / 2))) ∧
      (triDoubleProb 4 < triDoubleProb 5 ∧ triDoubleProb 5 < triDoubleProb 6 ∧
        triDoubleProb 6 < triDoubleProb 7) := by
  have hinit := triDoubleProb_init
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1, hinit.2.2.2.2.1,
      hinit.2.2.2.2.2.1, hinit.2.2.2.2.2.2.1, hinit.2.2.2.2.2.2.2]

end Papers.arxiv_2207_00539
