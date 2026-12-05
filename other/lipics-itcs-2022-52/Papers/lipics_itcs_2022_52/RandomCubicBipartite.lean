module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_52.ExpanderModel
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 5.2 (Part 1b): Random 3-Regular Bipartite Expanders (Lemma 25)

This module proves **Lemma 25** (`card_nonExpander_triples_le`, `card_expander_triples_gt_half`,
`random_triple_expander_prob_tendsto`): with `α = 1 / 400`, a uniformly random graph in the
disjoint-3-matching model `disjointTripleFinset n` is an `α`-expander with probability tending
to `1` (and strictly exceeding `1 / 2` for all `n ≥ 651`).
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset Matrix

public section

private theorem div_pow_le_choose {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) :
    ((n : ℝ) / (b : ℝ)) ^ b ≤ (n.choose b : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  suffices h : (n : ℝ) ^ b ≤ (b : ℝ) ^ b * (n.choose b : ℝ) by
    rw [div_pow, div_le_iff₀ (pow_pos hbpos b)]; linarith
  have hmul : (n.choose b : ℝ) * (b.factorial : ℝ) = (n.descFactorial b : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose n b).symm)
  suffices hdesc : (n : ℝ) ^ b * (b.factorial : ℝ) ≤ (b : ℝ) ^ b * (n.descFactorial b : ℝ) by
    have hfpos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
    have h1 : (n : ℝ) ^ b * (b.factorial : ℝ) ≤
        (b : ℝ) ^ b * (n.choose b : ℝ) * (b.factorial : ℝ) := by rw [mul_assoc, hmul]; exact hdesc
    exact le_of_mul_le_mul_right h1 hfpos
  -- Prove by induction on `k ≤ b`: `(n / b)^k ≤ descFactorial n k / descFactorial b k` via `k!`.
  clear hmul
  suffices hgen : ∀ k ≤ b, (n : ℝ) ^ k * (b.descFactorial k : ℝ) ≤
      (b : ℝ) ^ k * (n.descFactorial k : ℝ) by
    have := hgen b (le_refl b)
    rwa [Nat.descFactorial_self] at this
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast [pow_succ]
    have hstep : (n : ℝ) * ((b - k : ℕ) : ℝ) ≤ (b : ℝ) * ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ b), Nat.cast_sub (by omega : k ≤ n)]
      have : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
      nlinarith
    have h1 : (n : ℝ) ^ k * (b.descFactorial k : ℝ) * ((n : ℝ) * ((b - k : ℕ) : ℝ)) ≤
        (b : ℝ) ^ k * (n.descFactorial k : ℝ) * ((b : ℝ) * ((n - k : ℕ) : ℝ)) :=
      mul_le_mul hprev hstep (by positivity) (by positivity)
    linarith

/-- Monotonicity of binomial coefficients up to `n / 2`. -/
private theorem choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ k hak ih =>
    have hprev := ih (by omega)
    have hrec := Nat.choose_succ_right_eq n k
    have hle : k + 1 ≤ n - k := by omega
    have hmul : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
      have : n.choose k * (k + 1) ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ hle
      linarith
    exact hprev.trans (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k))

/-- Elementary binomial ratio bound: `C(n, b + d) ≤ C(n, b) * (n / b)^d` for `1 ≤ b`. -/
private theorem choose_add_le_choose_mul_div_pow {n b d : ℕ} (hb : 1 ≤ b) :
    (n.choose (b + d) : ℝ) ≤ (n.choose b : ℝ) * ((n : ℝ) / (b : ℝ)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hstep : (n.choose (b + d + 1) : ℝ) ≤ (n.choose (b + d) : ℝ) * ((n : ℝ) / (b : ℝ)) := by
      have hrec := Nat.choose_succ_right_eq n (b + d)
      have hrec_r : (n.choose (b + d + 1) : ℝ) * ((b + d + 1 : ℕ) : ℝ) =
          (n.choose (b + d) : ℝ) * ((n - (b + d) : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [hrec] :
          n.choose (b + d + 1) * (b + d + 1) = n.choose (b + d) * (n - (b + d)))
      rw [mul_div_assoc', le_div_iff₀ hbpos]
      have hle1 : ((n - (b + d) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n (b + d)
      have hle2 : (b : ℝ) ≤ ((b + d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : b ≤ b + d + 1)
      have hnn1 : 0 ≤ (n.choose (b + d + 1) : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ (n.choose (b + d) : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [show b + (d + 1) = b + d + 1 from by omega, pow_succ]
    calc (n.choose (b + d + 1) : ℝ)
        ≤ (n.choose (b + d) : ℝ) * ((n : ℝ) / (b : ℝ)) := hstep
      _ ≤ (n.choose b : ℝ) * ((n : ℝ) / (b : ℝ)) ^ d * ((n : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (n.choose b : ℝ) * (((n : ℝ) / (b : ℝ)) ^ d * ((n : ℝ) / (b : ℝ))) := by ring

/-- Binomial Chernoff upper bound: for any `t > 0`, `C(m, k) ≤ (1 + t)^m / t^k`. -/
private theorem choose_le_one_add_pow_div {m k : ℕ} {t : ℝ} (ht : 0 < t) :
    (m.choose k : ℝ) ≤ (1 + t) ^ m / t ^ k := by
  rw [le_div_iff₀ (pow_pos ht k)]
  by_cases hkm : k ≤ m
  · have hsum := add_pow t 1 m
    rw [add_comm t 1] at hsum
    have hterm : t ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), t ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ) :=
      Finset.single_le_sum
        (f := fun i => t ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : k < m + 1))
    rw [one_pow, mul_one] at hterm
    linarith [hsum]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

/-- Elementary bound `b^8 ≤ (5 / 4)^b` for all `b ≥ 200`. -/
private theorem pow_eight_le_five_fourths_pow : ∀ b : ℕ, 200 ≤ b →
    ((b : ℝ) ^ 8) ≤ ((5 / 4 : ℝ)) ^ b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_r : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hratio : ((k + 1 : ℝ) / (k : ℝ)) ^ 8 ≤ (5 / 4 : ℝ) := by
      have h1 : (k + 1 : ℝ) / (k : ℝ) ≤ 201 / 200 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc ((k + 1 : ℝ) / (k : ℝ)) ^ 8
          ≤ (201 / 200 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
        _ ≤ 5 / 4 := by norm_num
    rw [Nat.cast_succ, pow_succ (5 / 4 : ℝ) k]
    have hmul : ((k + 1 : ℝ)) ^ 8 = (k : ℝ) ^ 8 * ((k + 1 : ℝ) / (k : ℝ)) ^ 8 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 8 (by linarith))]
    rw [hmul]
    exact mul_le_mul ih hratio (by positivity) (by positivity)

/-- Core single-tuple bound for `200 ≤ b ≤ n / 2` in Lemma 25 (`α = 1 / 400`). -/
private theorem tail_tuple_bound {n a b r₁ r₂ r₃ : ℕ}
    (hb200 : 200 ≤ b) (hbn : 2 * b ≤ n) (hba : b ≤ a)
    (hbad : 3 * (a - b) + 2 * (r₁ + r₂ + r₃) < (a + b : ℝ) / 400) :
    ((n.choose a : ℝ) / ((n.choose b : ℝ) ^ 2)) *
      ((a.choose (a - b + r₁) : ℝ) * ((n - a).choose r₁ : ℝ)) *
      ((a.choose (a - b + r₂) : ℝ) * ((n - a).choose r₂ : ℝ)) *
      ((a.choose (a - b + r₃) : ℝ) * ((n - a).choose r₃ : ℝ)) ≤
      ((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ b := by
  set d := a - b
  have ha_eq : a = b + d := by omega
  have hba_r : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hnb_ge2 : (2 : ℝ) ≤ (n : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ hb_pos]; exact_mod_cast hbn
  have hnb_pos : (0 : ℝ) < (n : ℝ) / (b : ℝ) := by linarith
  -- Parameter inequalities from `3d + 2(r₁+r₂+r₃) < (a+b)/400`.
  have hd_r : (d : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hlin :
      3 * (d : ℝ) + 2 * ((r₁ : ℝ) + (r₂ : ℝ) + (r₃ : ℝ)) < (2 * (b : ℝ) + (d : ℝ)) / 400 := by
    linarith [hbad, hd_r]
  have hr1_nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg r₁
  have hr2_nn : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg r₂
  have hr3_nn : (0 : ℝ) ≤ (r₃ : ℝ) := Nat.cast_nonneg r₃
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hd_le : (d : ℝ) ≤ (b : ℝ) / 400 := by linarith
  have hr1_le : (r₁ : ℝ) ≤ (b : ℝ) / 400 := by linarith
  have hr2_le : (r₂ : ℝ) ≤ (b : ℝ) / 400 := by linarith
  have hr3_le : (r₃ : ℝ) ≤ (b : ℝ) / 400 := by linarith
  have ha_le2b : a ≤ 2 * b := by
    have : (a : ℝ) ≤ 2 * (b : ℝ) := by linarith
    exact_mod_cast this
  -- Factor 0: `C(n, a) / C(n, b)^2 ≤ (n / b)^(d - b)`.
  have hchb_pos : (0 : ℝ) < (n.choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : b ≤ n)
  have hF0 : (n.choose a : ℝ) / ((n.choose b : ℝ) ^ 2) ≤
      ((n : ℝ) / (b : ℝ)) ^ ((d : ℝ) - (b : ℝ)) := by
    have h1 : (n.choose a : ℝ) ≤ (n.choose b : ℝ) * ((n : ℝ) / (b : ℝ)) ^ d := by
      rw [ha_eq]; exact choose_add_le_choose_mul_div_pow (by omega)
    have h2 : ((n : ℝ) / (b : ℝ)) ^ b ≤ (n.choose b : ℝ) :=
      div_pow_le_choose (by omega) (by omega)
    rw [div_le_iff₀ (pow_pos hchb_pos 2), Real.rpow_sub hnb_pos, Real.rpow_natCast,
      Real.rpow_natCast, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hnb_pos b)]
    calc (n.choose a : ℝ) * ((n : ℝ) / (b : ℝ)) ^ b
        ≤ ((n.choose b : ℝ) * ((n : ℝ) / (b : ℝ)) ^ d) * (n.choose b : ℝ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((n : ℝ) / (b : ℝ)) ^ d * (n.choose b : ℝ) ^ 2 := by ring
  -- Factor `i`: bound `C(a, d + r) * C(n - a, r)`.
  have hFi : ∀ r : ℕ, (r : ℝ) ≤ (b : ℝ) / 400 →
      (a.choose (d + r) : ℝ) * ((n - a).choose r : ℝ) ≤
        ((201 / 200 : ℝ) ^ 2 * (200 : ℝ) ^ ((1 / 200 : ℝ)) * Real.exp (1 / 400) *
          (400 : ℝ) ^ ((1 / 400 : ℝ))) ^ (b : ℝ) *
        ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400) := by
    intro r hr
    have hdr_le : ((d + r : ℕ) : ℝ) ≤ (b : ℝ) / 200 := by push_cast; linarith
    have hA1 : (a.choose (d + r) : ℝ) ≤
        ((201 / 200 : ℝ) ^ 2 * (200 : ℝ) ^ ((1 / 200 : ℝ))) ^ (b : ℝ) := by
      have hc := choose_le_one_add_pow_div (m := a) (k := d + r) (t := 1 / 200) (by norm_num)
      have h1 : (1 + (1 / 200 : ℝ)) ^ a ≤ (201 / 200 : ℝ) ^ (2 * b) := by
        rw [show (1 : ℝ) + 1 / 200 = 201 / 200 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) ha_le2b
      have h2 : (1 / (1 / 200 : ℝ) ^ (d + r)) = (200 : ℝ) ^ (d + r) := by
        rw [one_div_pow, one_div_div, div_one]
      have h3 : (200 : ℝ) ^ (d + r) ≤ (200 : ℝ) ^ ((b : ℝ) / 200) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdr_le
      calc (a.choose (d + r) : ℝ)
          ≤ (1 + (1 / 200 : ℝ)) ^ a * (1 / (1 / 200 : ℝ) ^ (d + r)) := by
            rw [mul_one_div]; exact hc
        _ ≤ (201 / 200 : ℝ) ^ (2 * b) * (200 : ℝ) ^ ((b : ℝ) / 200) := by
            rw [h2]; exact mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = ((201 / 200 : ℝ) ^ 2 * (200 : ℝ) ^ ((1 / 200 : ℝ))) ^ (b : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
              pow_mul, ← Real.rpow_natCast]
            congr 1; congr 1; ring
    have hB1 : ((n - a).choose r : ℝ) ≤
        (Real.exp (1 / 400) * (400 : ℝ) ^ ((1 / 400 : ℝ))) ^ (b : ℝ) *
        ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400) := by
      have hle_n : ((n - a).choose r : ℝ) ≤ (n.choose r : ℝ) := by
        exact_mod_cast Nat.choose_le_choose r (Nat.sub_le n a)
      set t := (b : ℝ) / (400 * (n : ℝ))
      have ht_pos : 0 < t := by positivity
      have hc := choose_le_one_add_pow_div (m := n) (k := r) (t := t) ht_pos
      have hexp : (1 + t) ^ n ≤ Real.exp ((b : ℝ) / 400) := by
        calc (1 + t) ^ n ≤ (Real.exp t) ^ n :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) n
          _ = Real.exp ((n : ℝ) * t) := by rw [← Real.exp_nat_mul]
          _ = Real.exp ((b : ℝ) / 400) := by
              congr 1; dsimp only [t]; field_simp
      have hinvt : 1 / t ^ r = (400 * ((n : ℝ) / (b : ℝ))) ^ r := by
        rw [← one_div_pow, one_div]; dsimp only [t]; congr 1; field_simp
      have hpow : (400 * ((n : ℝ) / (b : ℝ))) ^ r ≤
          (400 * ((n : ℝ) / (b : ℝ))) ^ ((b : ℝ) / 400) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hr
      calc ((n - a).choose r : ℝ)
          ≤ (n.choose r : ℝ) := hle_n
        _ ≤ (1 + t) ^ n * (1 / t ^ r) := by rw [mul_one_div]; exact hc
        _ ≤ Real.exp ((b : ℝ) / 400) * (400 * ((n : ℝ) / (b : ℝ))) ^ ((b : ℝ) / 400) := by
            rw [hinvt]; exact mul_le_mul hexp hpow (by positivity) (by positivity)
        _ = (Real.exp (1 / 400) * (400 : ℝ) ^ ((1 / 400 : ℝ))) ^ (b : ℝ) *
            ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.exp_mul, ← Real.rpow_mul (by norm_num)]
            ring_nf
    calc (a.choose (d + r) : ℝ) * ((n - a).choose r : ℝ)
        ≤ ((201 / 200 : ℝ) ^ 2 * (200 : ℝ) ^ ((1 / 200 : ℝ))) ^ (b : ℝ) *
          ((Real.exp (1 / 400) * (400 : ℝ) ^ ((1 / 400 : ℝ))) ^ (b : ℝ) *
            ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400)) :=
          mul_le_mul hA1 hB1 (by positivity) (by positivity)
      _ = ((201 / 200 : ℝ) ^ 2 * (200 : ℝ) ^ ((1 / 200 : ℝ)) * Real.exp (1 / 400) *
            (400 : ℝ) ^ ((1 / 400 : ℝ))) ^ (b : ℝ) *
          ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400) := by
          rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; congr 1; ring
  -- Numerical base bound: `C₀³ ≤ 5 / 4` and `2^(-0.97) * (5/4) ≤ 3 / 4`.
  set C₀ : ℝ := (201 / 200 : ℝ) ^ 2 * (200 : ℝ) ^ ((1 / 200 : ℝ)) *
    Real.exp (1 / 400) * (400 : ℝ) ^ ((1 / 400 : ℝ))
  have hC₀_pos : 0 < C₀ := by positivity
  have hbase_le : C₀ ^ 3 * (2 : ℝ) ^ (-(97 / 100 : ℝ)) ≤ 3 / 4 := by
    have h200 : (200 : ℝ) ^ ((3 / 200 : ℝ)) ≤ (2 : ℝ) ^ ((12 / 100 : ℝ)) := by
      calc (200 : ℝ) ^ ((3 / 200 : ℝ))
          ≤ ((2 : ℝ) ^ (8 : ℝ)) ^ ((3 / 200 : ℝ)) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ ((12 / 100 : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have h400 : (400 : ℝ) ^ ((3 / 400 : ℝ)) ≤ (2 : ℝ) ^ ((7 / 100 : ℝ)) := by
      calc (400 : ℝ) ^ ((3 / 400 : ℝ))
          ≤ ((2 : ℝ) ^ (9 : ℝ)) ^ ((3 / 400 : ℝ)) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ ((27 / 400 : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (2 : ℝ) ^ ((7 / 100 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hexp3 : Real.exp (3 / 400 : ℝ) ≤ 101 / 100 := by
      have h1 := Real.exp_bound' (x := (3 / 400 : ℝ)) (n := 2)
        (by norm_num) (by norm_num) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      linarith
    have h2_78 : (2 : ℝ) ^ (-(78 / 100 : ℝ)) ≤ 3 / 5 := by
      rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
      have hpow : ((5 / 3 : ℝ) ^ (100 : ℕ)) ≤ (2 : ℝ) ^ (78 : ℕ) := by norm_num
      have hpow' : ((5 / 3 : ℝ) ^ (100 : ℝ)) ≤ ((2 : ℝ) ^ ((78 / 100 : ℝ))) ^ (100 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num), show (78 / 100 : ℝ) * 100 = ((78 : ℕ) : ℝ) by norm_num,
          show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        exact hpow
      have h1 := Real.rpow_le_rpow (by positivity) hpow' (show (0 : ℝ) ≤ 1 / 100 by norm_num)
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h1
      simpa using h1
    have hC₀_cube : C₀ ^ 3 = (201 / 200 : ℝ) ^ 6 * (200 : ℝ) ^ ((3 / 200 : ℝ)) *
        Real.exp (3 / 400 : ℝ) * (400 : ℝ) ^ ((3 / 400 : ℝ)) := by
      dsimp only [C₀]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (200 ^ _),
        ← Real.rpow_mul (by norm_num), ← Real.exp_nat_mul,
        ← Real.rpow_natCast (400 ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hC₀_cube]
    have hprod_2 : (2 : ℝ) ^ ((12 / 100 : ℝ)) * (2 : ℝ) ^ ((7 / 100 : ℝ)) *
        (2 : ℝ) ^ (-(97 / 100 : ℝ)) = (2 : ℝ) ^ (-(78 / 100 : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    calc (201 / 200 : ℝ) ^ 6 * (200 : ℝ) ^ ((3 / 200 : ℝ)) *
            Real.exp (3 / 400 : ℝ) * (400 : ℝ) ^ ((3 / 400 : ℝ)) * (2 : ℝ) ^ (-(97 / 100 : ℝ))
        ≤ (201 / 200 : ℝ) ^ 6 * (2 : ℝ) ^ ((12 / 100 : ℝ)) *
            (101 / 100 : ℝ) * (2 : ℝ) ^ ((7 / 100 : ℝ)) * (2 : ℝ) ^ (-(97 / 100 : ℝ)) := by
          gcongr
      _ = ((201 / 200 : ℝ) ^ 6 * (101 / 100 : ℝ)) * (2 : ℝ) ^ (-(78 / 100 : ℝ)) := by
          rw [← hprod_2]; ring
      _ ≤ ((201 / 200 : ℝ) ^ 6 * (101 / 100 : ℝ)) * (3 / 5 : ℝ) := by gcongr
      _ ≤ 3 / 4 := by norm_num
  -- Combine all 4 factors.
  have h1 := hFi r₁ hr1_le
  have h2 := hFi r₂ hr2_le
  have h3 := hFi r₃ hr3_le
  have hexp_le : (d : ℝ) - (b : ℝ) + (b : ℝ) / 400 + (b : ℝ) / 400 + (b : ℝ) / 400 ≤
      -(4 : ℝ) - (97 / 100 : ℝ) * (b : ℝ) := by
    have hb200_r : (200 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb200
    linarith
  have hnb_pow : ((n : ℝ) / (b : ℝ)) ^
      ((d : ℝ) - (b : ℝ) + (b : ℝ) / 400 + (b : ℝ) / 400 + (b : ℝ) / 400) ≤
      ((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * ((2 : ℝ) ^ (-(97 / 100 : ℝ))) ^ (b : ℝ) := by
    calc ((n : ℝ) / (b : ℝ)) ^
            ((d : ℝ) - (b : ℝ) + (b : ℝ) / 400 + (b : ℝ) / 400 + (b : ℝ) / 400)
        ≤ ((n : ℝ) / (b : ℝ)) ^ (-(4 : ℝ) - (97 / 100 : ℝ) * (b : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
      _ = ((n : ℝ) / (b : ℝ)) ^ (-(4 : ℝ)) * ((n : ℝ) / (b : ℝ)) ^ (-(97 / 100 : ℝ) * (b : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add hnb_pos, neg_mul]
      _ ≤ ((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * ((2 : ℝ) ^ (-(97 / 100 : ℝ))) ^ (b : ℝ) := by
          have hA : ((n : ℝ) / (b : ℝ)) ^ (-(4 : ℝ)) = (b : ℝ) ^ 4 / (n : ℝ) ^ 4 := by
            rw [Real.rpow_neg hnb_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_pow, inv_div]
          have hB : ((n : ℝ) / (b : ℝ)) ^ (-(97 / 100 : ℝ) * (b : ℝ)) ≤
              ((2 : ℝ) ^ (-(97 / 100 : ℝ))) ^ (b : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]
            have hinv : ((n : ℝ) / (b : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ :=
              (inv_le_inv₀ hnb_pos (by norm_num)).mpr hnb_ge2
            have hpos : 0 ≤ (97 / 100 : ℝ) * (b : ℝ) := by positivity
            calc ((n : ℝ) / (b : ℝ)) ^ (-(97 / 100 : ℝ) * (b : ℝ))
                = (((n : ℝ) / (b : ℝ))⁻¹) ^ ((97 / 100 : ℝ) * (b : ℝ)) := by
                  rw [Real.inv_rpow hnb_pos.le, ← Real.rpow_neg hnb_pos.le, neg_mul]
              _ ≤ ((2 : ℝ)⁻¹) ^ ((97 / 100 : ℝ) * (b : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) hinv hpos
              _ = (2 : ℝ) ^ (-(97 / 100 : ℝ) * (b : ℝ)) := by
                  rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_mul]
          rw [hA]; exact mul_le_mul_of_nonneg_left hB (by positivity)
  calc ((n.choose a : ℝ) / ((n.choose b : ℝ) ^ 2)) *
        ((a.choose (d + r₁) : ℝ) * ((n - a).choose r₁ : ℝ)) *
        ((a.choose (d + r₂) : ℝ) * ((n - a).choose r₂ : ℝ)) *
        ((a.choose (d + r₃) : ℝ) * ((n - a).choose r₃ : ℝ))
      ≤ ((n : ℝ) / (b : ℝ)) ^ ((d : ℝ) - (b : ℝ)) *
          (C₀ ^ (b : ℝ) * ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400)) *
          (C₀ ^ (b : ℝ) * ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400)) *
          (C₀ ^ (b : ℝ) * ((n : ℝ) / (b : ℝ)) ^ ((b : ℝ) / 400)) := by
        gcongr
    _ = (C₀ ^ 3) ^ (b : ℝ) *
          ((n : ℝ) / (b : ℝ)) ^
            ((d : ℝ) - (b : ℝ) + (b : ℝ) / 400 + (b : ℝ) / 400 + (b : ℝ) / 400) := by
        rw [Real.rpow_add hnb_pos, Real.rpow_add hnb_pos, Real.rpow_add hnb_pos,
          ← Real.rpow_natCast C₀ 3, ← Real.rpow_mul hC₀_pos.le]
        have h3b : C₀ ^ (b : ℝ) * C₀ ^ (b : ℝ) * C₀ ^ (b : ℝ) = C₀ ^ ((3 : ℝ) * (b : ℝ)) := by
          rw [← Real.rpow_add hC₀_pos, ← Real.rpow_add hC₀_pos]; congr 1; ring
        have h3eq : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
        rw [h3eq, ← h3b]; ring
    _ ≤ (C₀ ^ 3) ^ (b : ℝ) *
          (((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * ((2 : ℝ) ^ (-(97 / 100 : ℝ))) ^ (b : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hnb_pow (by positivity)
    _ = ((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * (C₀ ^ 3 * (2 : ℝ) ^ (-(97 / 100 : ℝ))) ^ (b : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ ((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ (b : ℝ) := by
        gcongr
    _ = ((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ b := by rw [Real.rpow_natCast]

private noncomputable def badTupleFinset (n a b r₁ r₂ r₃ : ℕ) :
    Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) :=
  Finset.univ.filter fun t =>
    ∃ A B : Finset (Fin n), A.card = a ∧ B.card = b ∧
      (B.filter fun v => t.1⁻¹ v ∉ A).card = r₁ ∧
      (B.filter fun v => t.2.1⁻¹ v ∉ A).card = r₂ ∧
      (B.filter fun v => t.2.2⁻¹ v ∉ A).card = r₃

private lemma card_badTupleFinset_le {n a b r₁ r₂ r₃ : ℕ} (hba : b ≤ a) (hbn : b ≤ n) :
    ((badTupleFinset n a b r₁ r₂ r₃).card : ℝ) ≤
      ((n.factorial : ℝ) ^ 3) *
      ((n.choose a : ℝ) / ((n.choose b : ℝ) ^ 2)) *
      ((a.choose (a - b + r₁) : ℝ) * ((n - a).choose r₁ : ℝ)) *
      ((a.choose (a - b + r₂) : ℝ) * ((n - a).choose r₂ : ℝ)) *
      ((a.choose (a - b + r₃) : ℝ) * ((n - a).choose r₃ : ℝ)) := by
  let pairs := ((Finset.univ : Finset (Fin n)).powersetCard a) ×ˢ
    ((Finset.univ : Finset (Fin n)).powersetCard b)
  have hsub : badTupleFinset n a b r₁ r₂ r₃ ⊆ pairs.biUnion fun p =>
      (Finset.univ.filter fun π : Perm (Fin n) =>
        (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₁) ×ˢ
      ((Finset.univ.filter fun π : Perm (Fin n) =>
          (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₂) ×ˢ
       (Finset.univ.filter fun π : Perm (Fin n) =>
          (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₃)) := by
    intro t ht
    obtain ⟨_, A, B, hA, hB, hr1, hr2, hr3⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_biUnion.mpr ⟨(A, B), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr3⟩⟩⟩
  have hchb_pos : (0 : ℝ) < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbn
  have hcard_nat : (badTupleFinset n a b r₁ r₂ r₃).card * (n.choose b) ^ 3 ≤
      n.choose a * n.choose b *
      (a.choose (a - b + r₁) * (n - a).choose r₁ * n.factorial) *
      (a.choose (a - b + r₂) * (n - a).choose r₂ * n.factorial) *
      (a.choose (a - b + r₃) * (n - a).choose r₃ * n.factorial) := by
    have h1 : (badTupleFinset n a b r₁ r₂ r₃).card ≤
        ∑ p ∈ pairs,
          (Finset.univ.filter fun π : Perm (Fin n) =>
            (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₁).card *
          ((Finset.univ.filter fun π : Perm (Fin n) =>
              (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₂).card *
           (Finset.univ.filter fun π : Perm (Fin n) =>
              (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₃).card) := by
      calc (badTupleFinset n a b r₁ r₂ r₃).card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ = _ := Finset.sum_congr rfl fun p _ => by rw [Finset.card_product, Finset.card_product]
    have h2 := Nat.mul_le_mul_right ((n.choose b) ^ 3) h1
    rw [Finset.sum_mul] at h2
    refine h2.trans ?_
    have hterm : ∀ p ∈ pairs,
        (Finset.univ.filter fun π : Perm (Fin n) =>
          (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₁).card *
        ((Finset.univ.filter fun π : Perm (Fin n) =>
            (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₂).card *
         (Finset.univ.filter fun π : Perm (Fin n) =>
            (p.2.filter fun v => π⁻¹ v ∉ p.1).card = r₃).card) *
        (n.choose b) ^ 3 =
        (a.choose (a - b + r₁) * (n - a).choose r₁ * n.factorial) *
        (a.choose (a - b + r₂) * (n - a).choose r₂ * n.factorial) *
        (a.choose (a - b + r₃) * (n - a).choose r₃ * n.factorial) := by
      intro ⟨A, B⟩ hp
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
      have hAc : A.card = a := (Finset.mem_powersetCard.mp hA).2
      have hBc : B.card = b := (Finset.mem_powersetCard.mp hB).2
      have hm1 := card_perm_miss_mul_choose A B (by omega) r₁
      have hm2 := card_perm_miss_mul_choose A B (by omega) r₂
      have hm3 := card_perm_miss_mul_choose A B (by omega) r₃
      rw [hAc, hBc] at hm1 hm2 hm3
      calc _ = ((Finset.univ.filter fun π : Perm (Fin n) =>
                  (B.filter fun v => π⁻¹ v ∉ A).card = r₁).card * n.choose b) *
              ((Finset.univ.filter fun π : Perm (Fin n) =>
                  (B.filter fun v => π⁻¹ v ∉ A).card = r₂).card * n.choose b) *
              ((Finset.univ.filter fun π : Perm (Fin n) =>
                  (B.filter fun v => π⁻¹ v ∉ A).card = r₃).card * n.choose b) := by ring
        _ = _ := by rw [hm1, hm2, hm3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hpairs : pairs.card = n.choose a * n.choose b := by
      simp [pairs, Finset.card_product, Finset.card_powersetCard]
    rw [hpairs]; ring_nf; exact le_refl _
  have hcard_r : ((badTupleFinset n a b r₁ r₂ r₃).card : ℝ) * (n.choose b : ℝ) ^ 3 ≤
      (n.choose a : ℝ) * (n.choose b : ℝ) *
      ((a.choose (a - b + r₁) : ℝ) * ((n - a).choose r₁ : ℝ) * (n.factorial : ℝ)) *
      ((a.choose (a - b + r₂) : ℝ) * ((n - a).choose r₂ : ℝ) * (n.factorial : ℝ)) *
      ((a.choose (a - b + r₃) : ℝ) * ((n - a).choose r₃ : ℝ) * (n.factorial : ℝ)) := by
    exact_mod_cast hcard_nat
  have hdiv := (le_div_iff₀ (pow_pos hchb_pos 3)).mpr hcard_r
  refine hdiv.trans (le_of_eq ?_)
  field_simp

private lemma card_badSmall_union_le {n : ℕ} (hn : 404 ≤ n) :
    (((Finset.Ico 3 200).biUnion fun b => badTupleFinset n b b 0 0 0).card : ℝ) ≤
      ((n.factorial : ℝ) ^ 3) * (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ)) := by
  have h1 : (((Finset.Ico 3 200).biUnion fun b => badTupleFinset n b b 0 0 0).card : ℝ) ≤
      ∑ b ∈ Finset.Ico 3 200, ((badTupleFinset n b b 0 0 0).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  have hterm : ∀ b ∈ Finset.Ico 3 200, ((badTupleFinset n b b 0 0 0).card : ℝ) ≤
      ((n.factorial : ℝ) ^ 3) * (1 / (n.choose b : ℝ)) := by
    intro b hb
    have hb_le : b ≤ n := by have := (Finset.mem_Ico.mp hb).2; omega
    have hbt := card_badTupleFinset_le (n := n) (r₁ := 0) (r₂ := 0) (r₃ := 0) (le_refl b) hb_le
    have hchb : (0 : ℝ) < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb_le
    refine hbt.trans (le_of_eq ?_)
    simp only [Nat.sub_self, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3mem : (3 : ℕ) ∈ Finset.Ico 3 200 := Finset.mem_Ico.mpr ⟨le_refl _, by norm_num⟩
  rw [← Finset.add_sum_erase _ _ h3mem]
  refine add_le_add (le_refl _) ?_
  have h4le : ∀ b ∈ (Finset.Ico 3 200).erase 3,
      (1 : ℝ) / (n.choose b : ℝ) ≤ 1 / (n.choose 4 : ℝ) := by
    intro b hb
    have hb_ne : b ≠ 3 := (Finset.mem_erase.mp hb).1
    have hb_ico := Finset.mem_Ico.mp (Finset.mem_erase.mp hb).2
    have hch4 : n.choose 4 ≤ n.choose b := choose_mono_le_half (by omega) (by omega)
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.choose_pos (by omega : 4 ≤ n))
      (by exact_mod_cast hch4)
  calc ∑ b ∈ (Finset.Ico 3 200).erase 3, (1 : ℝ) / (n.choose b : ℝ)
      ≤ ∑ _b ∈ (Finset.Ico 3 200).erase 3, (1 : ℝ) / (n.choose 4 : ℝ) := Finset.sum_le_sum h4le
    _ = (((Finset.Ico 3 200).erase 3).card : ℝ) * (1 / (n.choose 4 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 196 / (n.choose 4 : ℝ) := by
        have hcard196 : ((Finset.Ico 3 200).erase 3).card = 196 := by
          rw [Finset.card_erase_of_mem h3mem, Nat.card_Ico]
        rw [hcard196]; ring

private noncomputable def badTailFiber (n b : ℕ) :
    Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) :=
  (Finset.Ico b (2 * b)).biUnion fun a =>
    (Finset.range b).biUnion fun r₁ =>
      (Finset.range b).biUnion fun r₂ =>
        (Finset.range b).biUnion fun r₃ =>
          if ((3 * (a - b) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) / 400 then
            badTupleFinset n a b r₁ r₂ r₃
          else ∅

private lemma mem_badTailFiber {n a b r₁ r₂ r₃ : ℕ}
    {t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n)}
    (hba : b ≤ a) (ha : a < 2 * b) (hr1 : r₁ < b) (hr2 : r₂ < b) (hr3 : r₃ < b)
    (hlt : ((3 * (a - b) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) / 400)
    (ht : t ∈ badTupleFinset n a b r₁ r₂ r₃) :
    t ∈ badTailFiber n b := by
  unfold badTailFiber
  refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨hba, ha⟩,
    Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_range.mpr hr1,
    Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_range.mpr hr2,
    Finset.mem_biUnion.mpr ⟨r₃, Finset.mem_range.mpr hr3, ?_⟩⟩⟩⟩
  simp only [hlt, ↓reduceIte]
  exact ht

private lemma card_badTail_union_le {n : ℕ} (hn : 404 ≤ n) :
    (((Finset.Icc 200 (n / 2)).biUnion fun b => badTailFiber n b).card : ℝ) ≤
      ((n.factorial : ℝ) ^ 3) / ((n : ℝ) ^ 4) := by
  have h1 : (((Finset.Icc 200 (n / 2)).biUnion fun b => badTailFiber n b).card : ℝ) ≤
      ∑ b ∈ Finset.Icc 200 (n / 2), ((badTailFiber n b).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine h1.trans ?_
  have hfib : ∀ b ∈ Finset.Icc 200 (n / 2), ((badTailFiber n b).card : ℝ) ≤
      ((n.factorial : ℝ) ^ 3) * (((b : ℝ) ^ 8 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ b) := by
    intro b hb
    have hb200 : 200 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbn2 : 2 * b ≤ n := by have := (Finset.mem_Icc.mp hb).2; omega
    have hM : ∀ a ∈ Finset.Ico b (2 * b), ∀ r₁ ∈ Finset.range b, ∀ r₂ ∈ Finset.range b,
        ∀ r₃ ∈ Finset.range b,
          (((if ((3 * (a - b) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) / 400 then
              badTupleFinset n a b r₁ r₂ r₃
            else ∅).card : ℝ)) ≤
          ((n.factorial : ℝ) ^ 3) * (((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ b) := by
      intro a ha r₁ _ r₂ _ r₃ _
      split_ifs with hlt
      · have hba : b ≤ a := (Finset.mem_Ico.mp ha).1
        have hbt := card_badTupleFinset_le (n := n) (a := a) (b := b)
          (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) hba (by omega)
        have hlt_r : 3 * ((a : ℝ) - (b : ℝ)) + 2 * ((r₁ : ℝ) + (r₂ : ℝ) + (r₃ : ℝ)) <
            ((a : ℝ) + (b : ℝ)) / 400 := by
          have hsub : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
          push_cast at hlt; linarith
        have htb := tail_tuple_bound hb200 hbn2 hba hlt_r
        calc ((badTupleFinset n a b r₁ r₂ r₃).card : ℝ)
            ≤ ((n.factorial : ℝ) ^ 3) *
              (((n.choose a : ℝ) / ((n.choose b : ℝ) ^ 2)) *
               ((a.choose (a - b + r₁) : ℝ) * ((n - a).choose r₁ : ℝ)) *
               ((a.choose (a - b + r₂) : ℝ) * ((n - a).choose r₂ : ℝ)) *
               ((a.choose (a - b + r₃) : ℝ) * ((n - a).choose r₃ : ℝ))) := by linarith
          _ ≤ ((n.factorial : ℝ) ^ 3) * (((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ b) :=
              mul_le_mul_of_nonneg_left htb (by positivity)
      · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hcbu : ∀ (s : Finset ℕ) (f : ℕ → Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n))),
        ((s.biUnion f).card : ℝ) ≤ ∑ x ∈ s, ((f x).card : ℝ) := fun s f => by
      exact_mod_cast Finset.card_biUnion_le
    set M : ℝ := ((n.factorial : ℝ) ^ 3) * (((b : ℝ) ^ 4 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ b)
    have hstep4 : ∀ a ∈ Finset.Ico b (2 * b), ∀ r₁ ∈ Finset.range b, ∀ r₂ ∈ Finset.range b,
        (((Finset.range b).biUnion fun r₃ =>
          if ((3 * (a - b) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) / 400 then
            badTupleFinset n a b r₁ r₂ r₃
          else ∅).card : ℝ) ≤ (b : ℝ) * M := by
      intro a ha r₁ hr₁ r₂ hr₂
      refine (hcbu _ _).trans ?_
      calc _ ≤ ∑ _r₃ ∈ Finset.range b, M :=
              Finset.sum_le_sum fun r₃ hr₃ => hM a ha r₁ hr₁ r₂ hr₂ r₃ hr₃
        _ = (b : ℝ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep3 : ∀ a ∈ Finset.Ico b (2 * b), ∀ r₁ ∈ Finset.range b,
        (((Finset.range b).biUnion fun r₂ =>
          (Finset.range b).biUnion fun r₃ =>
            if ((3 * (a - b) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) / 400 then
              badTupleFinset n a b r₁ r₂ r₃
            else ∅).card : ℝ) ≤ (b : ℝ) * ((b : ℝ) * M) := by
      intro a ha r₁ hr₁
      refine (hcbu _ _).trans ?_
      calc _ ≤ ∑ _r₂ ∈ Finset.range b, (b : ℝ) * M :=
              Finset.sum_le_sum fun r₂ hr₂ => hstep4 a ha r₁ hr₁ r₂ hr₂
        _ = (b : ℝ) * ((b : ℝ) * M) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep2 : ∀ a ∈ Finset.Ico b (2 * b),
        (((Finset.range b).biUnion fun r₁ =>
          (Finset.range b).biUnion fun r₂ =>
            (Finset.range b).biUnion fun r₃ =>
              if ((3 * (a - b) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) / 400 then
                badTupleFinset n a b r₁ r₂ r₃
              else ∅).card : ℝ) ≤ (b : ℝ) * ((b : ℝ) * ((b : ℝ) * M)) := by
      intro a ha
      refine (hcbu _ _).trans ?_
      calc _ ≤ ∑ _r₁ ∈ Finset.range b, (b : ℝ) * ((b : ℝ) * M) :=
              Finset.sum_le_sum fun r₁ hr₁ => hstep3 a ha r₁ hr₁
        _ = (b : ℝ) * ((b : ℝ) * ((b : ℝ) * M)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hstep1 : ((badTailFiber n b).card : ℝ) ≤
        (b : ℝ) * ((b : ℝ) * ((b : ℝ) * ((b : ℝ) * M))) := by
      unfold badTailFiber
      refine (hcbu _ _).trans ?_
      calc _ ≤ ∑ _a ∈ Finset.Ico b (2 * b), (b : ℝ) * ((b : ℝ) * ((b : ℝ) * M)) :=
              Finset.sum_le_sum fun a ha => hstep2 a ha
        _ = ((Finset.Ico b (2 * b)).card : ℝ) * ((b : ℝ) * ((b : ℝ) * ((b : ℝ) * M))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (b : ℝ) * ((b : ℝ) * ((b : ℝ) * ((b : ℝ) * M))) := by
            rw [Nat.card_Ico, show 2 * b - b = b by omega]
    refine hstep1.trans (le_of_eq ?_)
    dsimp only [M]; ring
  refine (Finset.sum_le_sum hfib).trans ?_
  have hgeom : ∑ b ∈ Finset.Icc 200 (n / 2), ((b : ℝ) ^ 8) * (3 / 4 : ℝ) ^ b ≤ 1 := by
    have hle : ∀ b ∈ Finset.Icc 200 (n / 2),
        ((b : ℝ) ^ 8) * (3 / 4 : ℝ) ^ b ≤ (15 / 16 : ℝ) ^ b := by
      intro b hb
      calc ((b : ℝ) ^ 8) * (3 / 4 : ℝ) ^ b
          ≤ (5 / 4 : ℝ) ^ b * (3 / 4 : ℝ) ^ b :=
            mul_le_mul_of_nonneg_right (pow_eight_le_five_fourths_pow b (Finset.mem_Icc.mp hb).1)
              (by positivity)
        _ = (15 / 16 : ℝ) ^ b := by rw [← mul_pow]; norm_num
    calc ∑ b ∈ Finset.Icc 200 (n / 2), ((b : ℝ) ^ 8) * (3 / 4 : ℝ) ^ b
        ≤ ∑ b ∈ Finset.Icc 200 (n / 2), (15 / 16 : ℝ) ^ b := Finset.sum_le_sum hle
      _ ≤ ∑ b ∈ Finset.range (n / 2 + 1), (15 / 16 : ℝ) ^ (b + 200) := by
          have hsub : Finset.Icc 200 (n / 2) ⊆ (Finset.range (n / 2 + 1)).image (· + 200) := by
            intro b hb; rw [Finset.mem_Icc] at hb
            exact Finset.mem_image.mpr ⟨b - 200, Finset.mem_range.mpr (by omega), by omega⟩
          calc ∑ b ∈ Finset.Icc 200 (n / 2), (15 / 16 : ℝ) ^ b
              ≤ ∑ b ∈ (Finset.range (n / 2 + 1)).image (· + 200), (15 / 16 : ℝ) ^ b :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ∑ b ∈ Finset.range (n / 2 + 1), (15 / 16 : ℝ) ^ (b + 200) :=
                Finset.sum_image fun _ _ _ _ h => by omega
      _ = (15 / 16 : ℝ) ^ 200 * ∑ b ∈ Finset.range (n / 2 + 1), (15 / 16 : ℝ) ^ b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; rw [pow_add, mul_comm]
      _ ≤ (15 / 16 : ℝ) ^ 200 * 16 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (15 / 16 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (15 / 16 : ℝ) ^ (n / 2 + 1) := by positivity
          rw [show (15 / 16 : ℝ) - 1 = -(1 / 16) by norm_num]
          linarith
      _ ≤ 1 := by norm_num
  calc ∑ b ∈ Finset.Icc 200 (n / 2),
          ((n.factorial : ℝ) ^ 3) * (((b : ℝ) ^ 8 / (n : ℝ) ^ 4) * (3 / 4 : ℝ) ^ b)
      = (((n.factorial : ℝ) ^ 3) / ((n : ℝ) ^ 4)) *
          ∑ b ∈ Finset.Icc 200 (n / 2), ((b : ℝ) ^ 8) * (3 / 4 : ℝ) ^ b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ (((n.factorial : ℝ) ^ 3) / ((n : ℝ) ^ 4)) * 1 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((n.factorial : ℝ) ^ 3) / ((n : ℝ) ^ 4) := mul_one _

/-- Explicit upper bound on the number of non-`(1 / 400)`-expander triples in
`disjointTripleFinset n` for all `n ≥ 404`. -/
theorem card_nonExpander_triples_le {n : ℕ} (hn : 404 ≤ n)
    [DecidablePred fun t =>
      ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)] :
    (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ)
      ≤ ((disjointTripleFinset n).card : ℝ) *
        (72 / ((n : ℝ) - 2) + 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) + 12 / ((n : ℝ) ^ 2)) := by
  let Bad := (disjointTripleFinset n).filter fun t =>
    ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)
  classical
  let BadL := (disjointTripleFinset n).filter fun t =>
    ∃ h : t ∈ disjointTripleFinset n, ∃ S : Finset (Fin n ⊕ Fin n),
      S.card ≤ n ∧
      (Finset.univ.filter fun v : Fin n => Sum.inr v ∈ S).card ≤
        (Finset.univ.filter fun u : Fin n => Sum.inl u ∈ S).card ∧
      (((tripleGraph t h).edgeBoundary S).card : ℝ) < (1 / 400 : ℝ) * (S.card : ℝ)
  have happ : ∀ (σ : Perm (Fin n)) (x : Fin n), σ (σ⁻¹ x) = x := fun σ x => σ.apply_symm_apply x
  have hinv : ∀ (σ : Perm (Fin n)) (x : Fin n), σ⁻¹ (σ x) = x := fun σ x => σ.symm_apply_apply x
  have hsym_card : Bad.card ≤ 2 * BadL.card := by
    let invT (t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) := (t.1⁻¹, t.2.1⁻¹, t.2.2⁻¹)
    have hinv_mem : ∀ t ∈ disjointTripleFinset n, invT t ∈ disjointTripleFinset n := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
      have hd := (Finset.mem_filter.mp ht).2
      refine ⟨fun h => (hd (t.1⁻¹ v)).1 (by rw [happ, h, happ]),
        fun h => (hd (t.1⁻¹ v)).2.1 (by rw [happ, h, happ]),
        fun h => (hd (t.2.1⁻¹ v)).2.2 (by rw [happ, h, happ])⟩
    have hinv_inj : Function.Injective invT := fun t₁ t₂ h => by
      rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩
      simp only [invT, Prod.mk.injEq, _root_.inv_inj] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    have hsub : Bad ⊆ BadL ∪ BadL.image invT := by
      intro t ht
      obtain ⟨htd, htd', hnot⟩ := Finset.mem_filter.mp ht
      rw [isAlphaExpander_iff] at hnot; push Not at hnot
      obtain ⟨S, hScard, hSlt⟩ := hnot
      by_cases hBA : (Finset.univ.filter fun v : Fin n => Sum.inr v ∈ S).card ≤
          (Finset.univ.filter fun u : Fin n => Sum.inl u ∈ S).card
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨htd, htd', S, hScard, hBA, hSlt⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨invT t, ?_, by
          rcases t with ⟨a, b, c⟩; simp [invT]⟩)
        let sw : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n := Equiv.sumComm (Fin n) (Fin n)
        have hsw_inv : ∀ x : Fin n ⊕ Fin n, sw (sw x) = x := fun x => by
          rcases x with u | v <;> rfl
        let S' : Finset (Fin n ⊕ Fin n) := S.image sw
        have hS'card : S'.card = S.card := Finset.card_image_of_injective S sw.injective
        have hAB' : (Finset.univ.filter fun v : Fin n => Sum.inr v ∈ S').card ≤
            (Finset.univ.filter fun u : Fin n => Sum.inl u ∈ S').card := by
          have hL : (Finset.univ.filter fun v : Fin n => Sum.inr v ∈ S') =
              Finset.univ.filter fun u : Fin n => Sum.inl u ∈ S := by
            ext u; simp [S', sw]
          have hR : (Finset.univ.filter fun u : Fin n => Sum.inl u ∈ S') =
              Finset.univ.filter fun v : Fin n => Sum.inr v ∈ S := by
            ext v; simp [S', sw]
          rw [hL, hR]; omega
        have hbd_eq : ((tripleGraph (invT t) (hinv_mem t htd)).edgeBoundary S').card =
            ((tripleGraph t htd').edgeBoundary S).card := by
          refine Finset.card_bij (fun p _ => (sw p.1, sw p.2)) ?_ ?_ ?_
          · intro ⟨x, y⟩ hp
            rw [CubicBipartiteGraph.mem_edgeBoundary] at hp ⊢
            obtain ⟨hx, hy, hadj⟩ := hp
            refine ⟨?_, ?_, ?_⟩
            · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
              rwa [hsw_inv]
            · intro hmem
              exact hy (Finset.mem_image.mpr ⟨sw y, hmem, hsw_inv y⟩)
            · rcases x with u | v <;> rcases y with u' | v'
              · simp at hadj
              · simp only [CubicBipartiteGraph.bipAdj_inl_inr, CubicBipartiteGraph.bipAdj_inr_inl,
                  sw, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, tripleGraph_adj, invT,
                  decide_eq_true_eq] at hadj ⊢
                rcases hadj with h | h | h
                · exact Or.inl (by rw [← h, happ])
                · exact Or.inr (Or.inl (by rw [← h, happ]))
                · exact Or.inr (Or.inr (by rw [← h, happ]))
              · simp only [CubicBipartiteGraph.bipAdj_inl_inr, CubicBipartiteGraph.bipAdj_inr_inl,
                  sw, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, tripleGraph_adj, invT,
                  decide_eq_true_eq] at hadj ⊢
                rcases hadj with h | h | h
                · exact Or.inl (by rw [← h, happ])
                · exact Or.inr (Or.inl (by rw [← h, happ]))
                · exact Or.inr (Or.inr (by rw [← h, happ]))
              · simp at hadj
          · intro p₁ _ p₂ _ h
            exact Prod.ext (sw.injective (Prod.mk.inj h).1) (sw.injective (Prod.mk.inj h).2)
          · intro ⟨x, y⟩ hp
            refine ⟨(sw x, sw y), ?_, by simp [hsw_inv]⟩
            rw [CubicBipartiteGraph.mem_edgeBoundary] at hp ⊢
            obtain ⟨hx, hy, hadj⟩ := hp
            refine ⟨Finset.mem_image_of_mem _ hx, ?_, ?_⟩
            · intro hm
              obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hm
              have : z = y := sw.injective heq
              exact hy (this ▸ hz)
            · rcases x with u | v <;> rcases y with u' | v'
              · simp at hadj
              · simp only [CubicBipartiteGraph.bipAdj_inl_inr, CubicBipartiteGraph.bipAdj_inr_inl,
                  sw, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, tripleGraph_adj, invT,
                  decide_eq_true_eq] at hadj ⊢
                rcases hadj with h | h | h
                · exact Or.inl (by rw [← h, hinv])
                · exact Or.inr (Or.inl (by rw [← h, hinv]))
                · exact Or.inr (Or.inr (by rw [← h, hinv]))
              · simp only [CubicBipartiteGraph.bipAdj_inl_inr, CubicBipartiteGraph.bipAdj_inr_inl,
                  sw, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, tripleGraph_adj, invT,
                  decide_eq_true_eq] at hadj ⊢
                rcases hadj with h | h | h
                · exact Or.inl (by rw [← h, hinv])
                · exact Or.inr (Or.inl (by rw [← h, hinv]))
                · exact Or.inr (Or.inr (by rw [← h, hinv]))
              · simp at hadj
        exact Finset.mem_filter.mpr ⟨hinv_mem t htd, hinv_mem t htd, S', by omega, hAB',
          by rw [hbd_eq, hS'card]; exact hSlt⟩
    calc Bad.card ≤ (BadL ∪ BadL.image invT).card := Finset.card_le_card hsub
      _ ≤ BadL.card + (BadL.image invT).card := Finset.card_union_le _ _
      _ = 2 * BadL.card := by rw [Finset.card_image_of_injective _ hinv_inj, two_mul]
  have hBadL_sub : BadL ⊆
      ((Finset.Ico 3 200).biUnion fun b => badTupleFinset n b b 0 0 0) ∪
      ((Finset.Icc 200 (n / 2)).biUnion fun b => badTailFiber n b) := by
    intro t ht
    obtain ⟨htd, htd', S, hScard, hBA, hSlt⟩ := Finset.mem_filter.mp ht
    set A := Finset.univ.filter fun u : Fin n => Sum.inl u ∈ S
    set B := Finset.univ.filter fun v : Fin n => Sum.inr v ∈ S
    have hAB_sum : A.card + B.card = S.card := by
      have h1 : S = A.image Sum.inl ∪ B.image Sum.inr := by
        ext x; rcases x with u | v <;> simp [A, B]
      have hdisj : Disjoint (A.image Sum.inl) (B.image Sum.inr) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
        exact Sum.inr_ne_inl h
      rw [h1, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hSpos : 0 < S.card := by
      by_contra h0
      have : S.card = 0 := by omega
      rw [this] at hSlt; simp at hSlt
      have hnn : (0 : ℝ) ≤ (((tripleGraph t htd').edgeBoundary S).card : ℝ) := Nat.cast_nonneg _
      linarith
    set r₁ := (B.filter fun v => t.1⁻¹ v ∉ A).card
    set r₂ := (B.filter fun v => t.2.1⁻¹ v ∉ A).card
    set r₃ := (B.filter fun v => t.2.2⁻¹ v ∉ A).card
    have hbd := tripleGraph_edgeBoundary_card t htd' S hBA
    rw [hbd, ← hAB_sum] at hSlt
    have hSlt' : ((3 * (A.card - B.card) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) <
        ((A.card + B.card : ℕ) : ℝ) / 400 := by
      simpa [A, B, r₁, r₂, r₃, div_eq_mul_inv, mul_comm] using hSlt
    by_cases hsmall : A.card + B.card < 400
    · have hzero : 3 * (A.card - B.card) + 2 * (r₁ + r₂ + r₃) = 0 := by
        have hlt1 : ((3 * (A.card - B.card) + 2 * (r₁ + r₂ + r₃) : ℕ) : ℝ) < 1 := by
          have : ((A.card + B.card : ℕ) : ℝ) < 400 := by exact_mod_cast hsmall
          linarith
        have : 3 * (A.card - B.card) + 2 * (r₁ + r₂ + r₃) < 1 := by exact_mod_cast hlt1
        omega
      have hab_eq : A.card = B.card := by omega
      have hr0 : r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0 := by omega
      have hB_ge3 : 3 ≤ B.card := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have hinB : ∀ π : Perm (Fin n), (B.filter fun v => π⁻¹ v ∉ A).card = 0 → π u ∈ B := by
          intro π h0
          have himg : B.image (π⁻¹ : Perm (Fin n)) ⊆ A := by
            intro x hx
            obtain ⟨v, hvB, rfl⟩ := Finset.mem_image.mp hx
            by_contra hnot
            have hpos : 0 < (B.filter fun v => π⁻¹ v ∉ A).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvB, hnot⟩⟩
            omega
          have hEq : B.image (π⁻¹ : Perm (Fin n)) = A :=
            Finset.eq_of_subset_of_card_le himg
              (by rw [Finset.card_image_of_injective _ π⁻¹.injective, hab_eq])
          rw [← hEq] at hu
          obtain ⟨v, hvB, hv⟩ := Finset.mem_image.mp hu
          rw [← hv, happ]; exact hvB
        have hsub3 : ({t.1 u, t.2.1 u, t.2.2 u} : Finset (Fin n)) ⊆ B := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hinB t.1 hr0.1
          · exact hinB t.2.1 hr0.2.1
          · exact hinB t.2.2 hr0.2.2
        have hd := (Finset.mem_filter.mp htd).2 u
        have hc3 : ({t.1 u, t.2.1 u, t.2.2 u} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hd.2.2]
          · simp [hd.1, hd.2.1]
        exact hc3 ▸ Finset.card_le_card hsub3
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨B.card, ?_, ?_⟩)
      · exact Finset.mem_Ico.mpr ⟨hB_ge3, by omega⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, B, hab_eq, rfl, hr0.1, hr0.2.1, hr0.2.2⟩
    · have hSlt_r : 3 * ((A.card - B.card : ℕ) : ℝ) +
          2 * ((r₁ : ℝ) + (r₂ : ℝ) + (r₃ : ℝ)) < ((A.card : ℝ) + (B.card : ℝ)) / 400 := by
        push_cast at hSlt'; linarith
      have hB200 : 200 ≤ B.card := by
        have hsum400 : (400 : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
          exact_mod_cast (by omega : 400 ≤ A.card + B.card)
        have h1 : (A.card : ℝ) - (B.card : ℝ) = ((A.card - B.card : ℕ) : ℝ) :=
          (Nat.cast_sub hBA).symm
        have hr1 : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg _
        have hr2 : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg _
        have hr3 : (0 : ℝ) ≤ (r₃ : ℝ) := Nat.cast_nonneg _
        have h2 : (199 : ℝ) < (B.card : ℝ) := by linarith
        have h2' : 199 < B.card := by exact_mod_cast h2
        omega
      have hA_lt : A.card < 2 * B.card := by
        have h1 : (A.card : ℝ) - (B.card : ℝ) = ((A.card - B.card : ℕ) : ℝ) :=
          (Nat.cast_sub hBA).symm
        have hr1 : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg _
        have hr2 : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg _
        have hr3 : (0 : ℝ) ≤ (r₃ : ℝ) := Nat.cast_nonneg _
        have h2 : (A.card : ℝ) < 2 * (B.card : ℝ) := by linarith
        exact_mod_cast h2
      have hri_lt : ∀ r : ℕ, 2 * (r : ℝ) < ((A.card : ℝ) + (B.card : ℝ)) / 400 → r < B.card := by
        intro r hr
        have hA2 : (A.card : ℝ) < 2 * (B.card : ℝ) := by exact_mod_cast hA_lt
        have : (r : ℝ) < (B.card : ℝ) := by linarith
        exact_mod_cast this
      have hnn0 : (0 : ℝ) ≤ ((A.card - B.card : ℕ) : ℝ) := Nat.cast_nonneg _
      have hr1nn : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg _
      have hr2nn : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg _
      have hr3nn : (0 : ℝ) ≤ (r₃ : ℝ) := Nat.cast_nonneg _
      have hr1_lt : r₁ < B.card := hri_lt _ (by linarith)
      have hr2_lt : r₂ < B.card := hri_lt _ (by linarith)
      have hr3_lt : r₃ < B.card := hri_lt _ (by linarith)
      have hmem : t ∈ badTupleFinset n A.card B.card r₁ r₂ r₃ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, B, rfl, rfl, rfl, rfl, rfl⟩
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      exact ⟨B.card, Finset.mem_Icc.mpr ⟨hB200, by omega⟩,
        mem_badTailFiber hBA hA_lt hr1_lt hr2_lt hr3_lt hSlt' hmem⟩
  have hBadL_le : (BadL.card : ℝ) ≤
      ((n.factorial : ℝ) ^ 3) *
        (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ) + 1 / ((n : ℝ) ^ 4)) := by
    have h1 : (BadL.card : ℝ) ≤
        (((Finset.Ico 3 200).biUnion fun b => badTupleFinset n b b 0 0 0).card : ℝ) +
        (((Finset.Icc 200 (n / 2)).biUnion fun b => badTailFiber n b).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBadL_sub).trans (Finset.card_union_le _ _)
    have hS := card_badSmall_union_le hn
    have hT := card_badTail_union_le hn
    have hEq : ((n.factorial : ℝ) ^ 3) * (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ)) +
        ((n.factorial : ℝ) ^ 3) / ((n : ℝ) ^ 4) =
        ((n.factorial : ℝ) ^ 3) *
          (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ) + 1 / ((n : ℝ) ^ 4)) := by ring
    linarith
  have hfac_le : ((n.factorial : ℝ) ^ 3) ≤
      ((disjointTripleFinset n).card : ℝ) * (6 * (n : ℝ) * ((n : ℝ) - 1)) := by
    have h := card_disjointTripleFinset_ge (by omega : 4 ≤ n)
    have h' : ((n.factorial ^ 3 : ℕ) : ℝ) ≤
        (((disjointTripleFinset n).card * (6 * n * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h'
    linarith
  have hch3_eq : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have h : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose n 3
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      linarith
    have h' : (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hcast : ((n.choose 3 * 6 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
      linarith
    linarith
  have hch4_eq : (n.choose 4 : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 := by
    have h : n.choose 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
      have := Nat.descFactorial_eq_factorial_mul_choose n 4
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      linarith
    have h' : (n.choose 4 : ℝ) * 24 =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have hcast :
          ((n.choose 4 * 24 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
        Nat.cast_sub (by omega : 3 ≤ n)] at hcast
      linarith
    linarith
  have hn_r : (404 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsimp : 2 * (6 * (n : ℝ) * ((n : ℝ) - 1)) *
      (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ) + 1 / ((n : ℝ) ^ 4)) ≤
      72 / ((n : ℝ) - 2) + 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) + 12 / ((n : ℝ) ^ 2) := by
    rw [hch3_eq, hch4_eq]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hn3 : (n : ℝ) - 3 ≠ 0 := by linarith
    have ht1 : 2 * (6 * (n : ℝ) * ((n : ℝ) - 1)) *
        (1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6)) = 72 / ((n : ℝ) - 2) := by
      field_simp; ring
    have ht2 : 2 * (6 * (n : ℝ) * ((n : ℝ) - 1)) *
        (196 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24)) =
        56448 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
      field_simp; ring
    have ht3 : 2 * (6 * (n : ℝ) * ((n : ℝ) - 1)) * (1 / ((n : ℝ) ^ 4)) ≤ 12 / ((n : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2le : (56448 : ℝ) / (((n : ℝ) - 2) * ((n : ℝ) - 3)) ≤
        56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) :=
      div_le_div_of_nonneg_right (by norm_num) (by nlinarith)
    linarith [ht1, ht2, ht3, h2le]
  calc (Bad.card : ℝ)
      ≤ 2 * (BadL.card : ℝ) := by exact_mod_cast hsym_card
    _ ≤ 2 * (((n.factorial : ℝ) ^ 3) *
          (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ) + 1 / ((n : ℝ) ^ 4))) := by linarith
    _ ≤ 2 * (((disjointTripleFinset n).card : ℝ) * (6 * (n : ℝ) * ((n : ℝ) - 1)) *
          (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ) + 1 / ((n : ℝ) ^ 4))) := by
        gcongr
    _ = ((disjointTripleFinset n).card : ℝ) *
          (2 * (6 * (n : ℝ) * ((n : ℝ) - 1)) *
            (1 / (n.choose 3 : ℝ) + 196 / (n.choose 4 : ℝ) + 1 / ((n : ℝ) ^ 4))) := by ring
    _ ≤ ((disjointTripleFinset n).card : ℝ) *
          (72 / ((n : ℝ) - 2) + 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) + 12 / ((n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsimp (Nat.cast_nonneg _)

/-- Quantitative finite-`n` form of Lemma 25: for all `n ≥ 651`, strictly more than half of all
triples in `disjointTripleFinset n` are `(1 / 400)`-expanders. -/
theorem card_expander_triples_gt_half {n : ℕ} (hn : 651 ≤ n)
    [DecidablePred fun t =>
      ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400)] :
    ((disjointTripleFinset n).card : ℝ) / 2 <
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n,
          IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) := by
  let Good := (disjointTripleFinset n).filter fun t =>
    ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400)
  classical
  have hbad := card_nonExpander_triples_le (by omega : 404 ≤ n)
  have hpart : Good.card +
      ((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card =
      (disjointTripleFinset n).card := by
    have hdisj : Disjoint Good
        ((disjointTripleFinset n).filter fun t =>
          ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨_, ht1, hexp⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, hnot⟩ := Finset.mem_filter.mp h2
      exact hnot hexp
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext t; simp only [Good, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.1),
      fun ht => (em (IsAlphaExpander (tripleGraph t ht) (1 / 400))).imp
        (fun h => ⟨ht, ht, h⟩) (fun h => ⟨ht, ht, h⟩)⟩
  have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsmall :
      72 / ((n : ℝ) - 2) + 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) + 12 / ((n : ℝ) ^ 2) <
        1 / 2 := by
    have h1 : 72 / ((n : ℝ) - 2) ≤ 72 / 649 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) ≤ 56736 / (649 * 648) := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    have h3 : 12 / ((n : ℝ) ^ 2) ≤ 12 / (651 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hpos : (0 : ℝ) < ((disjointTripleFinset n).card : ℝ) := by
    exact_mod_cast card_disjointTripleFinset_pos (by omega)
  have hpart_r : (Good.card : ℝ) +
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) =
      ((disjointTripleFinset n).card : ℝ) := by exact_mod_cast hpart
  change ((disjointTripleFinset n).card : ℝ) / 2 < (Good.card : ℝ)
  nlinarith

/-- **Lemma 25**: There exists `α > 0` (namely `α = 1 / 400`) such that a uniformly random
3-regular bipartite graph in the disjoint-3-matching model `disjointTripleFinset n` is an
`α`-expander with probability tending to `1` as `n → ∞`. -/
theorem random_triple_expander_prob_tendsto :
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto
        (fun n =>
          ((@Finset.filter _ (fun t =>
            ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) α)
            (fun _ => Classical.propDecidable _) (disjointTripleFinset n)).card : ℝ) /
          ((disjointTripleFinset n).card : ℝ))
        Filter.atTop (nhds 1) := by
  classical
  refine ⟨1 / 400, by norm_num, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (60000 / ε)
  refine ⟨max N 651, fun n hn => ?_⟩
  have hn651 : 651 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hpos : (0 : ℝ) < ((disjointTripleFinset n).card : ℝ) := by
    exact_mod_cast card_disjointTripleFinset_pos (by omega)
  have hbad := card_nonExpander_triples_le (by omega : 404 ≤ n)
  have hpart : ((disjointTripleFinset n).filter fun t =>
      ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400)).card +
      ((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card =
      (disjointTripleFinset n).card := by
    have hdisj : Disjoint
        ((disjointTripleFinset n).filter fun t =>
          ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400))
        ((disjointTripleFinset n).filter fun t =>
          ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2.choose_spec (Finset.mem_filter.mp h1).2.choose_spec
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.1),
      fun ht => (em (IsAlphaExpander (tripleGraph t ht) (1 / 400))).imp
        (fun h => ⟨ht, ht, h⟩) (fun h => ⟨ht, ht, h⟩)⟩
  have hpart_r : (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) +
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) =
      ((disjointTripleFinset n).card : ℝ) := by exact_mod_cast hpart
  have hdiff_eq : 1 -
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) /
      ((disjointTripleFinset n).card : ℝ) =
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) /
      ((disjointTripleFinset n).card : ℝ) := by
    field_simp; linarith
  have hnn : 0 ≤ (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) /
      ((disjointTripleFinset n).card : ℝ) := by positivity
  have hfilter_eq :
      (@Finset.filter _ (fun t =>
          ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400))
        (fun _ => Classical.propDecidable _) (disjointTripleFinset n)) =
      ((disjointTripleFinset n).filter fun t =>
          ∃ h : t ∈ disjointTripleFinset n, IsAlphaExpander (tripleGraph t h) (1 / 400)) := by
    ext t; simp
  rw [Real.dist_eq, abs_sub_comm, hfilter_eq, hdiff_eq, abs_of_nonneg hnn]
  have hdiv_le : (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n, ¬ IsAlphaExpander (tripleGraph t h) (1 / 400)).card : ℝ) /
      ((disjointTripleFinset n).card : ℝ) ≤
      72 / ((n : ℝ) - 2) + 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) + 12 / ((n : ℝ) ^ 2) :=
    (div_le_iff₀ hpos).mpr (by linarith)
  have hn_r : (651 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn651
  have hlt_eps :
      72 / ((n : ℝ) - 2) + 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) + 12 / ((n : ℝ) ^ 2) < ε := by
    have h1 : 72 / ((n : ℝ) - 2) ≤ 100 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h2 : 56736 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) ≤ 57000 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
    have h3 : 12 / ((n : ℝ) ^ 2) ≤ 12 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h4 : 60000 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
      have h5 : 60000 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
      nlinarith
    have hsum : 100 / (n : ℝ) + 57000 / (n : ℝ) + 12 / (n : ℝ) ≤ 60000 / (n : ℝ) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  exact lt_of_le_of_lt hdiv_le hlt_eps


end

end Papers.lipics_itcs_2022_52
