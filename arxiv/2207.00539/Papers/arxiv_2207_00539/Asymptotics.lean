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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2207_00539.GeneratingFunctions
import Papers.arxiv_2207_00539.Recurrences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Div

/-!
# Section 3 Dominant Poles and Exponential Tail Asymptotics

Formalizes the analytic pole extraction and exponential tail asymptotics of Section 3
(`arXiv:2207.00539v1`, lines 1760–1792) of Klotz and Sullivan under standard Lean axioms:

* Analytic simple-pole asymptotic extraction `tendsto_mul_pow_of_pole_poly` via bounded
  analytic remainders (`AbsSeries`) and coefficient uniqueness (`eq_zero_of_abs_tsum_eq_zero`).
* Exact minimal cubic equation and bounds `0.900 < cos (π / 7) < 0.902`
  (`cos_pi_div_seven_cubic`), and unique smallest-modulus pole
  `x_sq = (cos (π / 7))⁻¹ ∈ (1.108, 1.112)` (`inv_cos_pi_div_seven_min_root`).
* Exponential tail asymptotic `twoSidedSquareProbL N / cos (π / 7) ^ N → c_sq > 0` on `L_∞`
  (`twoSidedSquareProbL_asymptotic`).
* Unique smallest-modulus triangular-ladder quartic root `x_tri ∈ (1.073, 1.074)`
  (`triDecayPole_exists_unique`, `triDecayPole_min_root`) and exponential tail
  `triDoubleProb N * x_tri ^ N → c_tri > 0` with `0.931 < x_tri⁻¹ < 0.932`
  (`triDoubleProb_asymptotic`).
* Strict comparison showing that `Δ_∞` has strictly larger expected trapping length
  (`941 / 48 > 17`) and strictly weaker exponential decay (`cos (π / 7) < x_tri⁻¹`) than `L_∞`
  (`square_vs_triangular_mean_and_decay`).

## Source correspondence

Corresponds to Section 3 (`arXiv:2207.00539v1`, lines 1760–1772 and 1791–1792) of Klotz and
Sullivan.

## Formalization Notes

None for the pole and asymptotic claims (`0.901^N` and `0.93^N`); see `Recurrences.lean` and
`README.md#formalization-notes` for Eqs. (1) and (2).
-/

public section

namespace Papers.arxiv_2207_00539

open Filter Finset Polynomial Set Topology
open scoped BigOperators

/-! ### 1. Analytic Remainders (`AbsSeries`) and Simple-Pole Asymptotics -/

private structure AbsSeries (R r₀ : ℝ) (f : ℕ → ℝ) (F : ℝ → ℝ) : Prop where
  summable : Summable fun n ↦ |f n| * R ^ n
  hasSum : ∀ x, |x| ≤ r₀ → HasSum (fun n ↦ f n * x ^ n) (F x)

private lemma absSeries_congr {R r₀ : ℝ} {f : ℕ → ℝ} {F G : ℝ → ℝ}
    (hf : AbsSeries R r₀ f F) (hFG : ∀ x, |x| ≤ r₀ → F x = G x) : AbsSeries R r₀ f G :=
  ⟨hf.summable, fun x hx ↦ (hFG x hx) ▸ hf.hasSum x hx⟩

private lemma absSeries_add {R r₀ : ℝ} (hR : 0 ≤ R) {f₁ f₂ : ℕ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (h1 : AbsSeries R r₀ f₁ F₁) (h2 : AbsSeries R r₀ f₂ F₂) :
    AbsSeries R r₀ (fun n ↦ f₁ n + f₂ n) (fun x ↦ F₁ x + F₂ x) :=
  ⟨(h1.summable.add h2.summable).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    calc |f₁ n + f₂ n| * R ^ n ≤ (|f₁ n| + |f₂ n|) * R ^ n :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hR n)
      _ = |f₁ n| * R ^ n + |f₂ n| * R ^ n := by ring,
   fun x hx ↦ ((h1.hasSum x hx).add (h2.hasSum x hx)).congr_fun fun n ↦ by ring⟩

private lemma absSeries_const {R r₀ : ℝ} (c : ℝ) :
    AbsSeries R r₀ (fun n ↦ if n = 0 then c else 0) (fun _ ↦ c) :=
  ⟨(hasSum_ite_eq 0 |c|).summable.congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn],
   fun _ _ ↦ (hasSum_ite_eq 0 c).congr_fun fun n ↦ by by_cases hn : n = 0 <;> simp [hn]⟩

private lemma absSeries_shift {R r₀ : ℝ} {f : ℕ → ℝ} {F : ℝ → ℝ}
    (hf : AbsSeries R r₀ f F) :
    AbsSeries R r₀ (fun n ↦ match n with | 0 => 0 | k + 1 => f k) (fun x ↦ x * F x) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hs : Summable fun k ↦ |f k| * R ^ (k + 1) :=
      (hf.summable.mul_left R).congr fun k ↦ by rw [pow_succ]; ring
    exact (summable_nat_add_iff 1).mp (by simpa using hs)
  · exact hasSum_step_seq 1 1 Nat.one_pos (fun n hn ↦ by
        cases n with | zero => simp | succ k => exact (hn k (by omega)).elim)
      (((hf.hasSum x hx).mul_left x).congr_fun fun k ↦ by rw [one_mul, pow_succ]; ring)

private lemma absSeries_mul {R r₀ : ℝ} (hR : 0 ≤ R) (hr₀ : r₀ ≤ R) {f₁ f₂ : ℕ → ℝ} {F₁ F₂ : ℝ → ℝ}
    (h1 : AbsSeries R r₀ f₁ F₁) (h2 : AbsSeries R r₀ f₂ F₂) :
    AbsSeries R r₀ (fun n ↦ ∑ i ∈ Finset.range (n + 1), f₁ i * f₂ (n - i))
      (fun x ↦ F₁ x * F₂ x) := by
  have h1R : Summable fun n ↦ |(|f₁ n|)| * |R| ^ n :=
    h1.summable.congr fun n ↦ by rw [abs_abs, abs_of_nonneg hR]
  have h2R : Summable fun n ↦ |(|f₂ n|)| * |R| ^ n :=
    h2.summable.congr fun n ↦ by rw [abs_abs, abs_of_nonneg hR]
  refine ⟨(hasSum_cauchy_mul h1R h2R).summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _))
      (pow_nonneg hR n)
  · have h1x : Summable fun n ↦ |f₁ n| * |x| ^ n :=
      h1.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (hx.trans hr₀) n) (abs_nonneg _)
    have h2x : Summable fun n ↦ |f₂ n| * |x| ^ n :=
      h2.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (hx.trans hr₀) n) (abs_nonneg _)
    have hc := hasSum_cauchy_mul h1x h2x
    rwa [(h1.hasSum x hx).tsum_eq, (h2.hasSum x hx).tsum_eq] at hc

private lemma absSeries_poly {R r₀ : ℝ} (hR : 0 ≤ R) (P : ℝ[X]) :
    ∃ f, AbsSeries R r₀ f (fun x ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨fp, hfp⟩ := hp; obtain ⟨fq, hfq⟩ := hq
    exact ⟨_, absSeries_congr (absSeries_add hR hfp hfq) fun x _ ↦ by simp⟩
  | monomial n a =>
    induction n with
    | zero => exact ⟨_, absSeries_congr (absSeries_const a) fun x _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨_, absSeries_congr (absSeries_shift hf) fun x _ ↦ by simp [pow_succ]; ring⟩

private lemma absSeries_sub_const {a R r₀ : ℝ} (hR : 0 ≤ R) (hr₀ : r₀ ≤ R) (ha : R < a) :
    AbsSeries R r₀ (fun n ↦ a⁻¹ * (a⁻¹) ^ n) (fun x ↦ (a - x)⁻¹) := by
  have ha0 : 0 < a := lt_of_le_of_lt hR ha
  have h1 : Summable fun n ↦ |a⁻¹ * (a⁻¹) ^ n| * R ^ n := by
    have hq : |a⁻¹ * R ^ 1| < 1 := by
      rw [pow_one, abs_mul, abs_of_pos (inv_pos.mpr ha0), abs_of_nonneg hR, inv_mul_lt_iff₀ ha0]
      linarith
    exact ((hasSum_geom_shift (a := a⁻¹) (q := a⁻¹) 0 1 hq).summable).congr fun n ↦ by
      rw [abs_of_nonneg (by positivity)]; simp only [one_mul, add_zero]
  refine ⟨h1, fun x hx ↦ ?_⟩
  have hxr : |x| ≤ R := hx.trans hr₀
  have hq : |a⁻¹ * x ^ 1| < 1 := by
    rw [pow_one, abs_mul, abs_of_pos (inv_pos.mpr ha0), inv_mul_lt_iff₀ ha0]
    linarith
  have hs := hasSum_geom_shift (a := a⁻¹) (q := a⁻¹) 0 1 hq
  have hax : a - x ≠ 0 := by linarith [(abs_le.mp hxr).2]
  have hax1 : 1 - a⁻¹ * x ≠ 0 := by
    have hq2 := (abs_lt.mp hq).2; rw [pow_one] at hq2; linarith
  have hs' : HasSum (fun n ↦ (a⁻¹ * (a⁻¹) ^ n) * x ^ n) (a⁻¹ * x ^ 0 / (1 - a⁻¹ * x ^ 1)) :=
    hs.congr_fun fun n ↦ by simp only [one_mul, add_zero, mul_assoc]
  convert hs' using 1
  rw [pow_zero, mul_one, pow_one, eq_div_iff hax1]; field_simp [ha0.ne', hax]

private lemma absSeries_const_sub_sq {a R r₀ : ℝ} (hR : 0 ≤ R) (hr₀ : r₀ ≤ R) (ha : R ^ 2 < a) :
    AbsSeries R r₀ (fun n ↦ if Even n then a⁻¹ * (a⁻¹) ^ (n / 2) else 0)
      (fun x ↦ (a - x ^ 2)⁻¹) := by
  have ha0 : 0 < a := lt_of_le_of_lt (pow_nonneg hR 2) ha
  have hge : ∀ x : ℝ, |x| ≤ R → |a⁻¹ * x ^ 2| < 1 := fun x hx ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha0), abs_pow, inv_mul_lt_iff₀ ha0, mul_one]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans_lt ha
  have hsum_fn : ∀ x : ℝ, |x| ≤ R →
      HasSum (fun n ↦ (if Even n then a⁻¹ * (a⁻¹) ^ (n / 2) else 0) * x ^ n)
        ((a - x ^ 2)⁻¹) := by
    intro x hx
    have hs := hasSum_step_seq (f := fun n ↦ (if Even n then a⁻¹ * (a⁻¹) ^ (n / 2) else 0) *
        x ^ n) 0 2 (by omega)
      (fun n hn ↦ by
        have hodd : ¬Even n := fun ⟨k, hk⟩ ↦ hn k (by omega)
        simp [hodd])
      ((hasSum_geom_shift (a := a⁻¹) (q := a⁻¹) 0 2 (by simpa using hge x hx)).congr_fun
        fun k ↦ by simp [Nat.mul_div_right _ (by omega : 0 < 2)])
    have hlt : x ^ 2 < a := by
      have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2]
    have hax : a - x ^ 2 ≠ 0 := by linarith
    have hax1 : 1 - a⁻¹ * x ^ 2 ≠ 0 := by have := (abs_lt.mp (hge x hx)).2; linarith
    convert hs using 1
    rw [pow_zero, mul_one, eq_div_iff hax1]; field_simp [ha0.ne', hax]
  refine ⟨(hsum_fn R (by rw [abs_of_nonneg hR])).summable.congr fun n ↦ ?_,
    fun x hx ↦ hsum_fn x (hx.trans hr₀)⟩
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte, abs_of_nonneg (by positivity : 0 ≤ a⁻¹ * (a⁻¹) ^ (n / 2))]
  · simp [hn]

private noncomputable def quadCoeff (p q : ℝ) : ℕ → ℝ
  | 0 => q⁻¹
  | 1 => -(p / q) * q⁻¹
  | n + 2 => -(p / q) * quadCoeff p q (n + 1) - (1 / q) * quadCoeff p q n

private noncomputable def quadMajorant (p q : ℝ) : ℕ → ℝ
  | 0 => |q⁻¹|
  | 1 => |p / q| * |q⁻¹|
  | n + 2 => |p / q| * quadMajorant p q (n + 1) + |1 / q| * quadMajorant p q n

private lemma quadMajorant_nonneg (p q : ℝ) (n : ℕ) : 0 ≤ quadMajorant p q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact abs_nonneg _
    · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    · exact add_nonneg (mul_nonneg (abs_nonneg _) (ih _ (by omega)))
        (mul_nonneg (abs_nonneg _) (ih _ (by omega)))

private lemma abs_quadCoeff_le (p q : ℝ) (n : ℕ) : |quadCoeff p q n| ≤ quadMajorant p q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [quadCoeff, quadMajorant]
    · simp [quadCoeff, quadMajorant, abs_mul]
    · dsimp only [quadCoeff, quadMajorant]
      calc |-(p / q) * quadCoeff p q (m + 1) - 1 / q * quadCoeff p q m|
          ≤ |-(p / q) * quadCoeff p q (m + 1)| + |1 / q * quadCoeff p q m| := abs_sub _ _
        _ = |p / q| * |quadCoeff p q (m + 1)| + |1 / q| * |quadCoeff p q m| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ |p / q| * quadMajorant p q (m + 1) + |1 / q| * quadMajorant p q m :=
            add_le_add (mul_le_mul_of_nonneg_left (ih _ (by omega)) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (ih _ (by omega)) (abs_nonneg _))

private lemma absSeries_quad {p q R r₀ : ℝ} (hR : 0 ≤ R) (hr₀ : r₀ ≤ R) (hq : q ≠ 0)
    (hb : |p / q| * R + |1 / q| * R ^ 2 < 1) :
    ∃ g, AbsSeries R r₀ g (fun x ↦ (x ^ 2 + p * x + q)⁻¹) := by
  let h : ℕ → ℝ := fun n ↦ if n = 0 then |q⁻¹| else 0
  let t : ℕ → ℝ := fun n ↦ if n = 1 then |p / q| else if n = 2 then |1 / q| else 0
  have hrec : ∀ n, quadMajorant p q n =
      h n + ∑ i ∈ Finset.range (n + 1), t i * quadMajorant p q (n - i) := by
    intro n
    have ht_split : ∀ i, t i * quadMajorant p q (n - i) =
        (if i = 1 then |p / q| * quadMajorant p q (n - 1) else 0) +
          (if i = 2 then |1 / q| * quadMajorant p q (n - 2) else 0) := fun i ↦ by
      by_cases hi1 : i = 1
      · subst hi1; simp [t]
      · by_cases hi2 : i = 2
        · subst hi2; simp [t, hi1]
        · simp [t, hi1, hi2]
    rw [Finset.sum_congr rfl fun i _ ↦ ht_split i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    rcases n with _ | _ | m <;> simp [quadMajorant, h]
  have ht_tsum : HasSum (fun n ↦ t n * R ^ n) (|p / q| * R + |1 / q| * R ^ 2) := by
    have hs : HasSum (fun n ↦ t n * R ^ n) (∑ n ∈ Finset.range 3, t n * R ^ n) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ by
        have : 3 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; omega
        simp [t, show n ≠ 1 by omega, show n ≠ 2 by omega]
    convert hs using 1
    simp [Finset.sum_range_succ, t]
  have hh_sum : Summable fun n ↦ h n * R ^ n :=
    (hasSum_ite_eq 0 |q⁻¹|).summable.congr fun n ↦ by by_cases hn : n = 0 <;> simp [h, hn]
  have hgm_sum : Summable fun n ↦ quadMajorant p q n * R ^ n :=
    summable_of_renewal_eq hR (quadMajorant_nonneg p q)
      (fun _ ↦ by dsimp only [h]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp only [t]; split_ifs <;> positivity) hrec hh_sum ht_tsum.summable
      (ht_tsum.tsum_eq ▸ hb)
  have hg_sum : Summable fun n ↦ |quadCoeff p q n| * R ^ n :=
    hgm_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (abs_quadCoeff_le p q n) (pow_nonneg hR n)
  refine ⟨quadCoeff p q, hg_sum, fun x hx ↦ ?_⟩
  have hxr : |x| ≤ R := hx.trans hr₀
  have hgx : Summable fun n ↦ quadCoeff p q n * x ^ n := summable_mul_abs_pow hxr hg_sum
  have hg_abs : Summable fun n ↦ |quadCoeff p q n| * |x| ^ n :=
    hg_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxr n) (abs_nonneg _)
  let k : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then p / q else if n = 2 then 1 / q else 0
  have hk_abs : Summable fun n ↦ |k n| * |x| ^ n :=
    (hasSum_sum_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ by
      have : 3 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; omega
      simp [k, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]).summable
  have hk_sum : ∑' n, k n * x ^ n = 1 + (p / q) * x + (1 / q) * x ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 3) fun n hn ↦ by
      have : 3 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; omega
      simp [k, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega]]
    simp [Finset.sum_range_succ, k]
  have hcauchy := hasSum_cauchy_mul hk_abs hg_abs
  have hconv : ∀ n, (∑ i ∈ Finset.range (n + 1), k i * quadCoeff p q (n - i)) =
      if n = 0 then q⁻¹ else 0 := by
    intro n
    have hk_split : ∀ i, k i * quadCoeff p q (n - i) =
        (if i = 0 then quadCoeff p q n else 0) +
        (if i = 1 then (p / q) * quadCoeff p q (n - 1) else 0) +
        (if i = 2 then (1 / q) * quadCoeff p q (n - 2) else 0) := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0; simp [k]
      · by_cases hi1 : i = 1
        · subst hi1; simp [k, hi0]
        · by_cases hi2 : i = 2
          · subst hi2; simp [k, hi0, hi1]
          · simp [k, hi0, hi1, hi2]
    rw [Finset.sum_congr rfl fun i _ ↦ hk_split i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    rcases n with _ | _ | m <;> simp [quadCoeff]; ring
  have hprod : (1 + (p / q) * x + (1 / q) * x ^ 2) * (∑' n, quadCoeff p q n * x ^ n) = q⁻¹ := by
    rw [← hk_sum, ← hcauchy.tsum_eq]
    rw [tsum_eq_single 0 fun n hn ↦ by
      by_cases h0 : n = 0
      · exact (hn h0).elim
      · simp [hconv n, h0]]
    simp [k, quadCoeff]
  have hmul_one : (x ^ 2 + p * x + q) * (∑' n, quadCoeff p q n * x ^ n) = 1 := by
    have hqeq : x ^ 2 + p * x + q = q * (1 + (p / q) * x + (1 / q) * x ^ 2) := by
      field_simp [hq]; ring
    rw [hqeq, mul_assoc, hprod, mul_inv_cancel₀ hq]
  convert hgx.hasSum using 1
  exact (eq_inv_of_mul_eq_one_right hmul_one).symm

private lemma tendsto_mul_pow_of_pole {p : ℕ → ℝ} {r₀ r₁ R c : ℝ} {F : ℝ → ℝ}
    (hr₀ : 0 < r₀) (h01 : r₀ < r₁) (h1R : r₁ < R) (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable fun n ↦ p n * r₀ ^ n)
    (hF : ∀ x, |x| ≤ r₀ → HasSum (fun n ↦ p n * x ^ n) (F x))
    (hdiff : ∃ g, AbsSeries R r₀ g (fun x ↦ F x - c / (1 - x / r₁))) :
    Tendsto (fun n : ℕ ↦ p n * r₁ ^ n) atTop (𝓝 c) := by
  obtain ⟨g, hg⟩ := hdiff
  have hr₁ : 0 < r₁ := hr₀.trans h01
  have hR : 0 < R := hr₁.trans h1R
  have hgeom : ∀ x : ℝ, |x| ≤ r₀ →
      HasSum (fun n ↦ (c * (r₁⁻¹) ^ n) * x ^ n) (c / (1 - x / r₁)) := by
    intro x hx
    have hq : |r₁⁻¹ * x ^ 1| < 1 := by
      rw [pow_one, abs_mul, abs_of_pos (inv_pos.mpr hr₁), inv_mul_lt_iff₀ hr₁, mul_one]
      exact hx.trans_lt h01
    convert hasSum_geom_shift (a := c) (q := r₁⁻¹) 0 1 hq using 1
    · ext n; simp only [one_mul, add_zero, mul_assoc]
    · simp [div_eq_mul_inv, mul_comm x r₁⁻¹]
  have hp_abs : Summable fun n ↦ |p n| * r₀ ^ n :=
    hsum.congr fun n ↦ by rw [abs_of_nonneg (hp n)]
  have hc_abs : Summable fun n ↦ |c * (r₁⁻¹) ^ n| * r₀ ^ n := by
    have hq : |r₁⁻¹ * r₀ ^ 1| < 1 := by
      rw [pow_one, abs_mul, abs_of_pos (inv_pos.mpr hr₁), abs_of_pos hr₀, inv_mul_lt_iff₀ hr₁]
      linarith
    exact ((hasSum_geom_shift (a := |c|) (q := r₁⁻¹) 0 1 hq).summable).congr fun n ↦ by
      rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hr₁)]; simp only [one_mul, add_zero]
  have hg_r0 : Summable fun n ↦ |g n| * r₀ ^ n :=
    hg.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le (h01.trans h1R).le n) (abs_nonneg _)
  have hdiff_sum : Summable fun n ↦ |p n - c * (r₁⁻¹) ^ n - g n| * r₀ ^ n := by
    refine ((hp_abs.add hc_abs).add hg_r0).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    calc |p n - c * (r₁⁻¹) ^ n - g n| * r₀ ^ n
        ≤ (|p n - c * (r₁⁻¹) ^ n| + |g n|) * r₀ ^ n :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hr₀.le _)
      _ ≤ (|p n| + |c * (r₁⁻¹) ^ n| + |g n|) * r₀ ^ n :=
          mul_le_mul_of_nonneg_right (add_le_add (abs_sub _ _) le_rfl) (pow_nonneg hr₀.le _)
      _ = |p n| * r₀ ^ n + |c * (r₁⁻¹) ^ n| * r₀ ^ n + |g n| * r₀ ^ n := by ring
  have heq : ∀ n, p n - c * (r₁⁻¹) ^ n - g n = 0 :=
    eq_zero_of_abs_tsum_eq_zero hr₀ hdiff_sum fun x hx ↦ by
      have htot := ((hF x hx).sub (hgeom x hx)).sub (hg.hasSum x hx)
      rw [(htot.congr_fun fun n ↦ by ring).tsum_eq]; ring
  have hp_eq : ∀ n, p n * r₁ ^ n - c = g n * r₁ ^ n := fun n ↦ by
    have hpn : p n = c * (r₁⁻¹) ^ n + g n := by linarith [heq n]
    rw [hpn, add_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hr₁.ne', one_pow, mul_one,
      add_sub_cancel_left]
  have hratio : Tendsto (fun n : ℕ ↦ (r₁ / R) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr₁.le hR.le) ((div_lt_one hR).mpr h1R)
  have hnorm : Tendsto (fun n : ℕ ↦ |g n * r₁ ^ n|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (|g n| * R ^ n) * (r₁ / R) ^ n) atTop (𝓝 (0 * 0)) :=
      hg.summable.tendsto_atTop_zero.mul hratio
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ ?_
    rw [abs_mul, abs_pow, abs_of_pos hr₁, div_pow]
    field_simp [pow_ne_zero n hR.ne']
  have hzero : Tendsto (fun n : ℕ ↦ g n * r₁ ^ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hnorm.congr fun n ↦ (Real.norm_eq_abs _).symm)
  simpa [add_zero] using (tendsto_const_nhds (x := c)).add (hzero.congr fun n ↦ (hp_eq n).symm)

private lemma tendsto_mul_pow_of_pole_poly {p : ℕ → ℝ} {r₀ r₁ R : ℝ} (A M : ℝ[X])
    (hr₀ : 0 < r₀) (h01 : r₀ < r₁) (h1R : r₁ < R) (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable fun n ↦ p n * r₀ ^ n)
    (hM_r1 : M.eval r₁ ≠ 0)
    (hM_ne : ∀ x, |x| ≤ r₀ → M.eval x ≠ 0)
    (hF : ∀ x, |x| ≤ r₀ → HasSum (fun n ↦ p n * x ^ n) (A.eval x / ((x - r₁) * M.eval x)))
    (hM_inv : ∃ m, AbsSeries R r₀ m (fun x ↦ (M.eval x)⁻¹)) :
    let c := -(A.eval r₁) / (M.eval r₁ * r₁)
    Tendsto (fun n : ℕ ↦ p n * r₁ ^ n) atTop (𝓝 c) := by
  intro c
  have hr₁ : 0 < r₁ := hr₀.trans h01
  have hR : 0 ≤ R := (hr₁.trans h1R).le
  have hroot : Polynomial.IsRoot (A + Polynomial.C (c * r₁) * M) r₁ := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, c]
    field_simp [hM_r1, hr₁.ne']; ring
  obtain ⟨B, hB⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨fB, hfB⟩ := absSeries_poly hR B
  obtain ⟨fm, hfm⟩ := hM_inv
  refine tendsto_mul_pow_of_pole hr₀ h01 h1R hp hsum hF ⟨_, absSeries_congr
    (absSeries_mul hR (h01.trans h1R).le hfB hfm) fun x hx ↦ ?_⟩
  have hMx := hM_ne x hx
  have hxr₁ : x - r₁ ≠ 0 := by linarith [(abs_le.mp hx).2]
  have hBval := congrArg (Polynomial.eval x) hB
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hBval
  have hc_eq : c / (1 - x / r₁) = -(c * r₁) / (x - r₁) := by
    have h1 : 1 - x / r₁ ≠ 0 := by
      have : x / r₁ < 1 := (div_lt_one hr₁).mpr ((abs_le.mp hx).2.trans_lt h01)
      linarith
    rw [div_eq_div_iff h1 hxr₁]
    field_simp [hr₁.ne']; ring
  rw [hc_eq, neg_div, sub_neg_eq_add, div_add_div _ _ (mul_ne_zero hxr₁ hMx) hxr₁,
    ← div_eq_mul_inv, div_eq_div_iff hMx (mul_ne_zero (mul_ne_zero hxr₁ hMx) hxr₁)]
  linear_combination -(x - r₁) * M.eval x * hBval

/-! ### 2. Dominant Poles (`(cos (π / 7))⁻¹`, `x_tri`) and Tail Asymptotics -/

/-- Exact minimal cubic equation and tight rational bounds for `cos (π / 7)`. -/
theorem cos_pi_div_seven_cubic :
    8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2 -
      4 * Real.cos (Real.pi / 7) + 1 = 0 ∧
      (900 / 1000 : ℝ) < Real.cos (Real.pi / 7) ∧ Real.cos (Real.pi / 7) < 902 / 1000 := by
  set θ := Real.pi / 7
  set c := Real.cos θ
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
  have hsum : Real.cos (3 * θ) + Real.cos (4 * θ) = 0 := by
    have hpi : Real.pi - 4 * θ = 3 * θ := by dsimp [θ]; ring
    rw [← hpi, Real.cos_pi_sub]; ring
  have hc3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := by
    have := Real.cos_three_mul θ; simpa [c] using this
  have hc4 : Real.cos (4 * θ) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
    dsimp [c]; ring
  have hdeg4 : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by
    linear_combination hsum - hc3 - hc4
  have hcub : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 :=
    (mul_eq_zero.mp hdeg4).resolve_left (by linarith)
  have hpi_lt : θ < Real.pi / 6 := by dsimp [θ]; linarith [Real.pi_pos]
  have hcos_gt_six : Real.cos (Real.pi / 6) < c :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpi_lt
  have h086 : (86 / 100 : ℝ) < c := by
    rw [Real.cos_pi_div_six] at hcos_gt_six
    have hrt : (86 / 50 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h1 : c ≤ 1 := Real.cos_le_one θ
  refine ⟨hcub, ?_, ?_⟩
  · rcases le_or_gt c (900 / 1000) with hle | hlt
    · exfalso
      have hfac : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 =
          (c - 900 / 1000) * (8 * c ^ 2 + (32 / 10) * c - 112 / 100) - 8 / 1000 := by ring
      have hpos : 0 < 8 * c ^ 2 + (32 / 10) * c - 112 / 100 := by nlinarith
      nlinarith
    · exact hlt
  · rcases lt_or_ge c (902 / 1000) with hlt | hge
    · exact hlt
    · exfalso
      have hfac : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 =
          (c - 902 / 1000) * (8 * c ^ 2 + (402 / 125) * c - 34349 / 31250) +
            133601 / 15625000 := by ring
      have hpos : 0 < 8 * c ^ 2 + (402 / 125) * c - 34349 / 31250 := by nlinarith
      nlinarith

/-- `x_sq = (cos (π / 7))⁻¹` is the unique smallest-modulus root of the square-ladder cubic
`x^3 - 4 x^2 - 4 x + 8` and satisfies `1.108 < x_sq < 1.112`. -/
theorem inv_cos_pi_div_seven_min_root :
    let x_sq := (Real.cos (Real.pi / 7))⁻¹
    x_sq ^ 3 - 4 * x_sq ^ 2 - 4 * x_sq + 8 = 0 ∧
      1108 / 1000 < x_sq ∧ x_sq < 1112 / 1000 ∧
      ∀ z : ℝ, z ^ 3 - 4 * z ^ 2 - 4 * z + 8 = 0 → z ≠ x_sq → x_sq < |z| := by
  intro x_sq
  obtain ⟨hcub, hlo, hhi⟩ := cos_pi_div_seven_cubic
  have hc0 : Real.cos (Real.pi / 7) ≠ 0 := by linarith
  have hx_eq : x_sq ^ 3 - 4 * x_sq ^ 2 - 4 * x_sq + 8 = 0 := by
    dsimp [x_sq]; rw [inv_pow, inv_pow]
    field_simp [hc0]; linear_combination hcub
  have hx_lo : (1108 / 1000 : ℝ) < x_sq := by
    dsimp [x_sq]; rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have hx_hi : x_sq < 1112 / 1000 := by
    dsimp [x_sq]; rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  refine ⟨hx_eq, hx_lo, hx_hi, fun z hz hne ↦ ?_⟩
  have hfac : z ^ 3 - 4 * z ^ 2 - 4 * z + 8 =
      (z - x_sq) * (z ^ 2 + (x_sq - 4) * z + (x_sq ^ 2 - 4 * x_sq - 4)) := by
    linear_combination hx_eq
  rw [hz] at hfac
  have hquad : z ^ 2 + (x_sq - 4) * z + (x_sq ^ 2 - 4 * x_sq - 4) = 0 :=
    (mul_eq_zero.mp hfac.symm).resolve_left (sub_ne_zero.mpr hne)
  rcases lt_or_ge x_sq |z| with hlt | hle
  · exact hlt
  · exfalso
    have hz6 : |z| ≤ 6 / 5 := hle.trans (by linarith)
    have hp_bd : |x_sq - 4| < 290 / 100 := by rw [abs_lt]; constructor <;> linarith
    have hq_bd : (720 / 100 : ℝ) < |x_sq ^ 2 - 4 * x_sq - 4| := by
      have hneg : x_sq ^ 2 - 4 * x_sq - 4 < -720 / 100 := by nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    have htri : |z ^ 2 + (x_sq - 4) * z| < |x_sq ^ 2 - 4 * x_sq - 4| := by
      calc |z ^ 2 + (x_sq - 4) * z| ≤ |z ^ 2| + |(x_sq - 4) * z| := abs_add_le _ _
        _ = |z| ^ 2 + |x_sq - 4| * |z| := by rw [abs_pow, abs_mul]
        _ ≤ (6 / 5) ^ 2 + (290 / 100) * (6 / 5) :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg z) hz6 2)
              (mul_le_mul hp_bd.le hz6 (abs_nonneg z) (by positivity))
        _ < 720 / 100 := by norm_num
        _ < |x_sq ^ 2 - 4 * x_sq - 4| := hq_bd
    have h0' : |z ^ 2 + (x_sq - 4) * z| = |x_sq ^ 2 - 4 * x_sq - 4| := by
      have : z ^ 2 + (x_sq - 4) * z = -(x_sq ^ 2 - 4 * x_sq - 4) := by linarith
      rw [this, abs_neg]
    linarith

/-- Exponential tail asymptotic on the double-sided square ladder `L_∞`:
`P_N / cos (π / 7) ^ N → c_sq` for some `c_sq > 0` (`main.tex` line 1771). -/
theorem twoSidedSquareProbL_asymptotic :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun N : ℕ ↦ twoSidedSquareProbL N / Real.cos (Real.pi / 7) ^ N) atTop (𝓝 c) := by
  set x_sq := (Real.cos (Real.pi / 7))⁻¹
  obtain ⟨hx_eq, hx_lo, hx_hi, _⟩ := inv_cos_pi_div_seven_min_root
  set p := x_sq - 4
  set q := x_sq ^ 2 - 4 * x_sq - 4
  have hq_neg : q < -720 / 100 := by dsimp [q]; nlinarith
  have hq_ne : q ≠ 0 := by linarith
  have hb_quad : |p / q| * (6 / 5) + |1 / q| * (6 / 5 : ℝ) ^ 2 < 1 := by
    have hp_bd : |p| < 290 / 100 := by rw [abs_lt]; dsimp [p]; constructor <;> linarith
    have hq_abs : (720 / 100 : ℝ) < |q| := by rw [abs_of_neg (by linarith)]; linarith
    rw [abs_div, abs_div, abs_one]
    have h1 : |p| / |q| ≤ (290 / 100) / (720 / 100) :=
      div_le_div₀ (by positivity) hp_bd.le (by positivity) hq_abs.le
    have h2 : 1 / |q| ≤ 1 / (720 / 100) :=
      div_le_div₀ (by positivity) le_rfl (by positivity) hq_abs.le
    linarith
  let A : ℝ[X] := X ^ 5 * (C 4 - X ^ 3)
  let Q₂ : ℝ[X] := X ^ 2 + C p * X + C q
  let M : ℝ[X] := C 3 * (X ^ 2 - C 2) ^ 2 * Q₂
  have hM_r1 : M.eval x_sq ≠ 0 := by
    have h2 : x_sq ^ 2 - 2 ≠ 0 := by nlinarith
    have hQ : Q₂.eval x_sq < 0 := by simp [Q₂, p, q]; nlinarith
    simp only [M, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2)) hQ.ne
  have hM_ne : ∀ x, |x| ≤ 105 / 100 → M.eval x ≠ 0 := by
    intro x hx
    have hx' := abs_le.mp hx
    have h2 : x ^ 2 - 2 ≠ 0 := by nlinarith
    have hQ : Q₂.eval x ≠ 0 := by
      have : |x ^ 2 + p * x| < |q| := by
        have hp_bd : |p| < 290 / 100 := by rw [abs_lt]; dsimp [p]; constructor <;> linarith
        calc |x ^ 2 + p * x| ≤ |x| ^ 2 + |p| * |x| := by
              rw [← abs_pow, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (105 / 100) ^ 2 + (290 / 100) * (105 / 100) :=
              add_le_add (pow_le_pow_left₀ (abs_nonneg x) hx 2)
                (mul_le_mul hp_bd.le hx (abs_nonneg x) (by positivity))
          _ < 720 / 100 := by norm_num
          _ < |q| := by rw [abs_of_neg (by linarith)]; linarith
      intro h0
      simp only [Q₂, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h0
      have : |x ^ 2 + p * x| = |q| := by
        have : x ^ 2 + p * x = -q := by linarith
        rw [this, abs_neg]
      linarith
    simp only [M, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2)) hQ
  have hf2 := absSeries_const_sub_sq (a := 2) (R := 6 / 5) (r₀ := 105 / 100) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨fq, hfq⟩ :=
    absSeries_quad (p := p) (q := q) (R := 6 / 5) (r₀ := 105 / 100) (by norm_num) (by norm_num)
      hq_ne hb_quad
  have hM_inv : ∃ m, AbsSeries (6 / 5) (105 / 100) m (fun x ↦ (M.eval x)⁻¹) := by
    refine ⟨_, absSeries_congr (absSeries_mul (by norm_num) (by norm_num)
      (absSeries_const (1 / 3)) (absSeries_mul (by norm_num) (by norm_num)
        (absSeries_mul (by norm_num) (by norm_num) hf2 hf2) hfq)) fun x _ ↦ ?_⟩
    simp only [M, Q₂, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X]
    rw [show 3 * (x ^ 2 - 2) ^ 2 * (x ^ 2 + p * x + q) =
        (3 : ℝ) * ((2 - x ^ 2) * (2 - x ^ 2)) * (x ^ 2 + p * x + q) by ring,
      mul_inv, mul_inv, mul_inv, show (3 : ℝ)⁻¹ = 1 / 3 by norm_num]; ring
  have hF : ∀ x, |x| ≤ 105 / 100 → HasSum (fun n ↦ twoSidedSquareProbL n * x ^ n)
      (A.eval x / ((x - x_sq) * M.eval x)) := by
    intro x hx
    convert (twoSidedSquare_length_ogf hx).1 using 1
    have hfac : x ^ 3 - 4 * x ^ 2 - 4 * x + 8 = (x - x_sq) * Q₂.eval x := by
      simp only [Q₂, eval_add, eval_mul, eval_pow, eval_X, eval_C, p, q]
      linear_combination hx_eq
    simp only [A, M, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    rw [hfac]; ring
  have hT := tendsto_mul_pow_of_pole_poly A M (r₀ := 105 / 100) (r₁ := x_sq) (R := 6 / 5)
    (by norm_num) (by linarith) (by linarith) twoSidedSquareProbL_nonneg
    (twoSidedSquare_length_ogf (by norm_num)).1.summable hM_r1 hM_ne hF hM_inv
  set c := -(A.eval x_sq) / (M.eval x_sq * x_sq)
  have hc_pos : 0 < c := by
    have hA_pos : 0 < A.eval x_sq := by
      simp only [A, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
      have hx2 : x_sq ^ 2 < 2 := by nlinarith
      have hx3 : x_sq ^ 3 < 2 := by nlinarith
      exact mul_pos (by positivity) (by linarith)
    have hM_neg : M.eval x_sq < 0 := by
      have h2 : 0 < (x_sq ^ 2 - 2) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
      have hQ : Q₂.eval x_sq < 0 := by simp [Q₂, p, q]; nlinarith
      simp only [M, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) h2) hQ
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hA_pos)
      (mul_neg_of_neg_of_pos hM_neg (by linarith))
  refine ⟨c, hc_pos, hT.congr fun N ↦ ?_⟩
  simp only [x_sq, inv_pow, div_eq_mul_inv]

/-- Unique smallest positive root `x_tri ∈ (1073 / 1000, 1074 / 1000)` of the triangular-ladder
quartic `x^4 - 6 x^3 + 2 x^2 - 30 x + 36`. -/
theorem triDecayPole_exists_unique :
    ∃! x_tri : ℝ, 1073 / 1000 < x_tri ∧ x_tri < 1074 / 1000 ∧
      x_tri ^ 4 - 6 * x_tri ^ 3 + 2 * x_tri ^ 2 - 30 * x_tri + 36 = 0 := by
  let Q : ℝ → ℝ := fun x ↦ x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36
  have hcont : ContinuousOn Q (Set.Icc (1073 / 1000) (1074 / 1000)) := by fun_prop
  have ha : 0 < Q (1073 / 1000) := by dsimp [Q]; norm_num
  have hb : Q (1074 / 1000) < 0 := by dsimp [Q]; norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc'
    (by norm_num : (1073 / 1000 : ℝ) ≤ 1074 / 1000) hcont ⟨hb.le, ha.le⟩
  have hanti : ∀ x y : ℝ, x ∈ Set.Icc (1073 / 1000) (1074 / 1000) →
      y ∈ Set.Icc (1073 / 1000) (1074 / 1000) → x < y → Q y < Q x := by
    intro x y hx hy hxy
    have hdiff : Q x - Q y = (y - x) *
        (30 - (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) + 6 * (x ^ 2 + x * y + y ^ 2) -
          2 * (x + y)) := by dsimp [Q]; ring
    have hfac : 0 < 30 - (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) +
        6 * (x ^ 2 + x * y + y ^ 2) - 2 * (x + y) := by
      have hx1 : (1 : ℝ) ≤ x := by linarith [hx.1]
      have hx2 : x ≤ 2 := by linarith [hx.2]
      have hy1 : (1 : ℝ) ≤ y := by linarith [hy.1]
      have hy2 : y ≤ 2 := by linarith [hy.2]
      nlinarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ y)]
    nlinarith
  have hr_lo : 1073 / 1000 < r :=
    lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_eq; linarith
  have hr_hi : r < 1074 / 1000 :=
    lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_eq; linarith
  refine ⟨r, ⟨hr_lo, hr_hi, hr_eq⟩, fun y ⟨hy1, hy2, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y r with h | h | h
  · exfalso; linarith [hanti y r ⟨hy1.le, hy2.le⟩ hr_mem h]
  · exact h
  · exfalso; linarith [hanti r y hr_mem ⟨hy1.le, hy2.le⟩ h]

/-- Exponential tail asymptotic on the double-sided triangular ladder `Δ_∞` (`main.tex` line 1771):
`δ_N * x_tri ^ N → c_tri > 0`, where `x_tri⁻¹ ∈ (0.931, 0.932)` (`≈ 0.93`). -/
theorem triDoubleProb_asymptotic :
    ∃ x_tri c : ℝ, 1073 / 1000 < x_tri ∧ x_tri < 1074 / 1000 ∧
      x_tri ^ 4 - 6 * x_tri ^ 3 + 2 * x_tri ^ 2 - 30 * x_tri + 36 = 0 ∧
      0 < c ∧ (931 / 1000 : ℝ) < x_tri⁻¹ ∧ x_tri⁻¹ < 932 / 1000 ∧
      Tendsto (fun N : ℕ ↦ triDoubleProb N * x_tri ^ N) atTop (𝓝 c) := by
  obtain ⟨x_tri, ⟨hx_lo, hx_hi, hx_eq⟩, _⟩ := triDecayPole_exists_unique
  let Q : ℝ → ℝ := fun x ↦ x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36
  obtain ⟨r₂, hr2_mem, hr2_eq⟩ := intermediate_value_Icc (by norm_num : (629 / 100 : ℝ) ≤ 630 / 100)
    (by fun_prop : ContinuousOn Q (Set.Icc (629 / 100) (630 / 100)))
    ⟨show Q (629 / 100) ≤ 0 by dsimp only [Q]; norm_num,
      show (0 : ℝ) ≤ Q (630 / 100) by dsimp only [Q]; norm_num⟩
  have hr2_eq' : r₂ ^ 4 - 6 * r₂ ^ 3 + 2 * r₂ ^ 2 - 30 * r₂ + 36 = 0 := hr2_eq
  set p := x_tri + r₂ - 6
  set q := x_tri ^ 2 + x_tri * r₂ + r₂ ^ 2 - 6 * (x_tri + r₂) + 2
  have hdiff_div : x_tri ^ 3 + x_tri ^ 2 * r₂ - 6 * x_tri ^ 2 + x_tri * r₂ ^ 2 - 6 * x_tri * r₂ +
      2 * x_tri + r₂ ^ 3 - 6 * r₂ ^ 2 + 2 * r₂ - 30 = 0 := by
    have hrne : r₂ - x_tri ≠ 0 := by linarith [hr2_mem.1]
    apply mul_right_cancel₀ hrne
    linear_combination hr2_eq' - hx_eq
  have hq_prod : x_tri * r₂ * q = 36 := by
    dsimp [q]; linear_combination -hx_eq + x_tri * hdiff_div
  have hqr_lo : (6749 / 1000 : ℝ) < x_tri * r₂ := by nlinarith [hr2_mem.1]
  have hqr_hi : x_tri * r₂ < 6767 / 1000 := by nlinarith [hr2_mem.2]
  have hq_lo : (531 / 100 : ℝ) < q := by nlinarith
  have hq_hi : q < 535 / 100 := by nlinarith
  have hp_lo : (136 / 100 : ℝ) < p := by dsimp [p]; linarith [hr2_mem.1]
  have hp_hi : p < 138 / 100 := by dsimp [p]; linarith [hr2_mem.2]
  have hb_quad : |p / q| * (6 / 5) + |1 / q| * (6 / 5 : ℝ) ^ 2 < 1 := by
    rw [abs_div, abs_div, abs_one, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    have h1 : p / q ≤ (138 / 100) / (531 / 100) :=
      div_le_div₀ (by positivity) hp_hi.le (by positivity) hq_lo.le
    have h2 : 1 / q ≤ 1 / (531 / 100) := div_le_div₀ (by positivity) le_rfl (by positivity) hq_lo.le
    linarith
  let A : ℝ[X] := X ^ 4 * (C 2 + X) * (C 12 + C 6 * X - X ^ 3 - X ^ 4)
  let Q₂ : ℝ[X] := X ^ 2 + C p * X + C q
  let M : ℝ[X] := C 4 * (X ^ 2 - C 3) ^ 2 * (X - C r₂) * Q₂
  have hM_r1 : M.eval x_tri ≠ 0 := by
    have h3 : x_tri ^ 2 - 3 ≠ 0 := by nlinarith
    have hr : x_tri - r₂ ≠ 0 := by linarith [hr2_mem.1]
    have hQ : 0 < Q₂.eval x_tri := by
      simp only [Q₂, eval_add, eval_mul, eval_pow, eval_X, eval_C]; positivity
    simp only [M, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)) hr) hQ.ne'
  have hM_ne : ∀ x, |x| ≤ 105 / 100 → M.eval x ≠ 0 := by
    intro x hx
    have hx' := abs_le.mp hx
    have h3 : x ^ 2 - 3 ≠ 0 := by nlinarith
    have hr : x - r₂ ≠ 0 := by linarith [hr2_mem.1]
    have hQ : 0 < Q₂.eval x := by
      simp only [Q₂, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      have : |p * x| < 138 / 100 * (105 / 100) := by
        rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
      linarith [(abs_lt.mp this).1, sq_nonneg x]
    simp only [M, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)) hr) hQ.ne'
  have hf3 := absSeries_const_sub_sq (a := 3) (R := 6 / 5) (r₀ := 105 / 100) (by norm_num)
    (by norm_num) (by norm_num)
  have hfr2 := absSeries_sub_const (a := r₂) (R := 6 / 5) (r₀ := 105 / 100) (by norm_num)
    (by norm_num) (by linarith [hr2_mem.1])
  obtain ⟨fq, hfq⟩ :=
    absSeries_quad (p := p) (q := q) (R := 6 / 5) (r₀ := 105 / 100) (by norm_num) (by norm_num)
      (by linarith) hb_quad
  have hM_inv : ∃ m, AbsSeries (6 / 5) (105 / 100) m (fun x ↦ (M.eval x)⁻¹) := by
    refine ⟨_, absSeries_congr (absSeries_mul (by norm_num) (by norm_num)
      (absSeries_const (-1 / 4)) (absSeries_mul (by norm_num) (by norm_num)
        (absSeries_mul (by norm_num) (by norm_num) hf3 hf3)
        (absSeries_mul (by norm_num) (by norm_num) hfr2 hfq))) fun x _ ↦ ?_⟩
    simp only [M, Q₂, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X]
    rw [show 4 * (x ^ 2 - 3) ^ 2 * (x - r₂) * (x ^ 2 + p * x + q) =
        (-4 : ℝ) * ((3 - x ^ 2) * (3 - x ^ 2)) * (r₂ - x) * (x ^ 2 + p * x + q) by ring,
      mul_inv, mul_inv, mul_inv, mul_inv, show (-4 : ℝ)⁻¹ = -1 / 4 by norm_num]; ring
  have hF : ∀ x, |x| ≤ 105 / 100 → HasSum (fun n ↦ triDoubleProb n * x ^ n)
      (A.eval x / ((x - x_tri) * M.eval x)) := by
    intro x hx
    convert (summable_mul_pow_of_le triDoubleProb_nonneg triDouble_summable hx).hasSum using 1
    rw [triDouble_ogf hx]
    have hfac : x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36 =
        (x - x_tri) * (x - r₂) * Q₂.eval x := by
      simp only [Q₂, eval_add, eval_mul, eval_pow, eval_X, eval_C, p, q]
      linear_combination hx_eq + (x - x_tri) * hdiff_div
    simp only [A, M, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X]
    rw [hfac]; ring
  have hT := tendsto_mul_pow_of_pole_poly A M (r₀ := 105 / 100) (r₁ := x_tri) (R := 6 / 5)
    (by norm_num) (by linarith) (by linarith) triDoubleProb_nonneg
    (summable_mul_pow_of_le triDoubleProb_nonneg triDouble_summable (by norm_num))
    hM_r1 hM_ne hF hM_inv
  set c := -(A.eval x_tri) / (M.eval x_tri * x_tri)
  have hc_pos : 0 < c := by
    have hA_pos : 0 < A.eval x_tri := by
      simp only [A, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X]
      have h1 : 0 < x_tri ^ 4 * (2 + x_tri) := by positivity
      have hx2 : x_tri ^ 2 < 2 := by nlinarith
      have hx3 : x_tri ^ 3 < 2 := by nlinarith
      have hx4 : x_tri ^ 4 < 2 := by nlinarith
      exact mul_pos h1 (by linarith)
    have hM_neg : M.eval x_tri < 0 := by
      have h3 : 0 < (x_tri ^ 2 - 3) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
      have hr : x_tri - r₂ < 0 := by linarith [hr2_mem.1]
      have hQ : 0 < Q₂.eval x_tri := by
        simp only [Q₂, eval_add, eval_mul, eval_pow, eval_X, eval_C]; positivity
      simp only [M, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h3) hr) hQ
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hA_pos)
      (mul_neg_of_neg_of_pos hM_neg (by linarith))
  refine ⟨x_tri, c, hx_lo, hx_hi, hx_eq, hc_pos, ?_, ?_, hT⟩
  · rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  · rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith

/-- `x_tri ∈ (1073 / 1000, 1074 / 1000)` is the unique smallest-modulus real root of the
triangular-ladder quartic `x^4 - 6 x^3 + 2 x^2 - 30 x + 36` (`main.tex` line 1771). -/
theorem triDecayPole_min_root :
    ∃! x_tri : ℝ, 1073 / 1000 < x_tri ∧ x_tri < 1074 / 1000 ∧
      x_tri ^ 4 - 6 * x_tri ^ 3 + 2 * x_tri ^ 2 - 30 * x_tri + 36 = 0 ∧
      ∀ z : ℝ, z ^ 4 - 6 * z ^ 3 + 2 * z ^ 2 - 30 * z + 36 = 0 → z ≠ x_tri → x_tri < |z| := by
  obtain ⟨x_tri, ⟨hx_lo, hx_hi, hx_eq⟩, hx_uniq⟩ := triDecayPole_exists_unique
  let Q : ℝ → ℝ := fun x ↦ x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 30 * x + 36
  obtain ⟨r₂, hr2_mem, hr2_eq⟩ := intermediate_value_Icc (by norm_num : (629 / 100 : ℝ) ≤ 630 / 100)
    (by fun_prop : ContinuousOn Q (Set.Icc (629 / 100) (630 / 100)))
    ⟨show Q (629 / 100) ≤ 0 by dsimp only [Q]; norm_num,
      show (0 : ℝ) ≤ Q (630 / 100) by dsimp only [Q]; norm_num⟩
  have hr2_eq' : r₂ ^ 4 - 6 * r₂ ^ 3 + 2 * r₂ ^ 2 - 30 * r₂ + 36 = 0 := hr2_eq
  set p := x_tri + r₂ - 6
  set q := x_tri ^ 2 + x_tri * r₂ + r₂ ^ 2 - 6 * (x_tri + r₂) + 2
  have hdiff_div : x_tri ^ 3 + x_tri ^ 2 * r₂ - 6 * x_tri ^ 2 + x_tri * r₂ ^ 2 - 6 * x_tri * r₂ +
      2 * x_tri + r₂ ^ 3 - 6 * r₂ ^ 2 + 2 * r₂ - 30 = 0 := by
    have hrne : r₂ - x_tri ≠ 0 := by linarith [hr2_mem.1]
    apply mul_right_cancel₀ hrne
    linear_combination hr2_eq' - hx_eq
  have hq_prod : x_tri * r₂ * q = 36 := by
    dsimp [q]; linear_combination -hx_eq + x_tri * hdiff_div
  have hqr_lo : (6749 / 1000 : ℝ) < x_tri * r₂ := by nlinarith [hr2_mem.1]
  have hqr_hi : x_tri * r₂ < 6767 / 1000 := by nlinarith [hr2_mem.2]
  have hq_lo : (531 / 100 : ℝ) < q := by nlinarith
  have hp_lo : (136 / 100 : ℝ) < p := by dsimp [p]; linarith [hr2_mem.1]
  have hp_hi : p < 138 / 100 := by dsimp [p]; linarith [hr2_mem.2]
  have hdisc : 0 < 4 * q - p ^ 2 := by nlinarith
  refine ⟨x_tri, ⟨hx_lo, hx_hi, hx_eq, fun z hz hne ↦ ?_⟩, fun y ⟨hy_lo, hy_hi, hy_eq, _⟩ ↦
    hx_uniq y ⟨hy_lo, hy_hi, hy_eq⟩⟩
  have hfac : z ^ 4 - 6 * z ^ 3 + 2 * z ^ 2 - 30 * z + 36 =
      (z - x_tri) * (z - r₂) * (z ^ 2 + p * z + q) := by
    dsimp [p, q]; linear_combination hx_eq + (z - x_tri) * hdiff_div
  rw [hz] at hfac
  have hquad_pos : 0 < z ^ 2 + p * z + q := by
    have hsq : 4 * (z ^ 2 + p * z + q) = (2 * z + p) ^ 2 + (4 * q - p ^ 2) := by ring
    nlinarith [sq_nonneg (2 * z + p)]
  have hzr2 : z - r₂ = 0 := by
    rcases mul_eq_zero.mp hfac.symm with h12 | h3
    · exact (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hne)
    · exact (hquad_pos.ne' h3).elim
  have hz_eq : z = r₂ := sub_eq_zero.mp hzr2
  have hxz : x_tri < z := by linarith [hr2_mem.1]
  exact lt_of_lt_of_le hxz (le_abs_self z)

/-- The triangular ladder `Δ_∞` has strictly larger expected trapping length (`941 / 48 > 17`)
and strictly larger exponential tail base (`x_tri⁻¹ > cos (π / 7)`, i.e. weaker decay) than the
square ladder `L_∞`. -/
theorem square_vs_triangular_mean_and_decay :
    (∑' ℓ : ℕ, (ℓ : ℝ) * twoSidedSquareProbL ℓ) < (∑' ℓ : ℕ, (ℓ : ℝ) * triDoubleProb ℓ) ∧
      ∃ x_tri c_sq c_tri : ℝ,
        1073 / 1000 < x_tri ∧ x_tri < 1074 / 1000 ∧
        x_tri ^ 4 - 6 * x_tri ^ 3 + 2 * x_tri ^ 2 - 30 * x_tri + 36 = 0 ∧
        0 < c_sq ∧ 0 < c_tri ∧ Real.cos (Real.pi / 7) < x_tri⁻¹ ∧
        Tendsto (fun N : ℕ ↦ twoSidedSquareProbL N / Real.cos (Real.pi / 7) ^ N) atTop (𝓝 c_sq) ∧
        Tendsto (fun N : ℕ ↦ triDoubleProb N * x_tri ^ N) atTop (𝓝 c_tri) := by
  obtain ⟨c_sq, hsq0, hsqT⟩ := twoSidedSquareProbL_asymptotic
  obtain ⟨x_tri, c_tri, hlo, hhi, hq, htri0, hinv_lo, _, htriT⟩ := triDoubleProb_asymptotic
  have hcos := cos_pi_div_seven_cubic.2.2
  refine ⟨?_, x_tri, c_sq, c_tri, hlo, hhi, hq, hsq0, htri0, by linarith, hsqT, htriT⟩
  rw [twoSidedSquare_expected_length, triDouble_expected_length]; norm_num

end Papers.arxiv_2207_00539
