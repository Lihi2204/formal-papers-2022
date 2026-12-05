module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elchin Hasanalizade, "On a conjecture of
   Deaconescu", arXiv:2206.10355, https://arxiv.org/abs/2206.10355. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefix Products and Split Induction Steps for Nielsen's Bound

This module supplies the prefix-product machinery, base cases, and threshold-splitting induction
steps used in the proof of Lemma 2.2 (`\label{Eq3}`--`\label{Eq4}`) of Elchin Hasanalizade,
*On a conjecture of Deaconescu* (`arXiv:2206.10355`).

## Main declarations

- `prefixProd`, `numProd`, `denProd`: prefix rational products $\prod_{j < k} (1 - 1/x_j)$ and
  their integer numerator/denominator products.
- `partBFactor`: tightened inductive factor for sequences satisfying $a + 3 \le x_0$.
- `nielsen_split_real`, `nielsen_split_partB`: prefix-splitting induction steps when the full
  product does not exceed $a / (a + 1)$.
- `nielsen_base_zero`, `nielsen_s_one_a_one_vacuous`, `nielsen_peel_add_two`: $s = 0$ base case,
  vacuity of $s = a = 1$ with $x_0 \ge 4$, and peeling $x_0 = a + 2$.

## Source correspondence

- `main.tex` (`arXiv:2206.10355`, Section 2, Lemma 2.2):
  supporting splitting infrastructure for `nielsen_product_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_10355

namespace NielsenInternal

/-- Prefix product $\prod_{j < k} (1 - 1 / x_j)$ in `ℝ`. -/
noncomputable def prefixProd {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k ≤ s) : ℝ :=
  ∏ j : Fin k, (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ))

/-- Numerator prefix product $\prod_{j < k} (x_j - 1)$ in `ℕ`. -/
def numProd {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k ≤ s) : ℕ :=
  ∏ j : Fin k, (x ⟨j.1, by omega⟩ - 1)

/-- Denominator prefix product $\prod_{j < k} x_j$ in `ℕ`. -/
def denProd {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k ≤ s) : ℕ :=
  ∏ j : Fin k, x ⟨j.1, by omega⟩

/-- Empty prefix product equals `1`. -/
theorem prefixProd_zero {s : ℕ} (x : Fin s → ℕ) :
    prefixProd x 0 (Nat.zero_le s) = 1 := by
  simp [prefixProd]

/-- Empty numerator prefix product equals `1`. -/
theorem numProd_zero {s : ℕ} (x : Fin s → ℕ) :
    numProd x 0 (Nat.zero_le s) = 1 := by
  simp [numProd]

/-- Empty denominator prefix product equals `1`. -/
theorem denProd_zero {s : ℕ} (x : Fin s → ℕ) :
    denProd x 0 (Nat.zero_le s) = 1 := by
  simp [denProd]

/-- Definitional equation for `prefixProd`. -/
theorem prefixProd_def {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k ≤ s) :
    prefixProd x k hk = ∏ j : Fin k, (1 - 1 / (x ⟨j.1, by omega⟩ : ℝ)) := by
  rfl

/-- Definitional equation for `numProd`. -/
theorem numProd_def {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k ≤ s) :
    numProd x k hk = ∏ j : Fin k, (x ⟨j.1, by omega⟩ - 1) := by
  rfl

/-- Definitional equation for `denProd`. -/
theorem denProd_def {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k ≤ s) :
    denProd x k hk = ∏ j : Fin k, x ⟨j.1, by omega⟩ := by
  rfl

/-- Step relation for `prefixProd` at `k + 1`. -/
theorem prefixProd_succ {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k + 1 ≤ s) :
    prefixProd x (k + 1) hk =
      prefixProd x k (by omega) * (1 - 1 / (x ⟨k, by omega⟩ : ℝ)) := by
  simp [prefixProd, Fin.prod_univ_castSucc]

/-- Step relation for `numProd` at `k + 1`. -/
theorem numProd_succ {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k + 1 ≤ s) :
    numProd x (k + 1) hk = numProd x k (by omega) * (x ⟨k, by omega⟩ - 1) := by
  simp [numProd, Fin.prod_univ_castSucc]

/-- Step relation for `denProd` at `k + 1`. -/
theorem denProd_succ {s : ℕ} (x : Fin s → ℕ) (k : ℕ) (hk : k + 1 ≤ s) :
    denProd x (k + 1) hk = denProd x k (by omega) * x ⟨k, by omega⟩ := by
  simp [denProd, Fin.prod_univ_castSucc]

/-- Split relation for `prefixProd` at `p + m`. -/
theorem prefixProd_add {s : ℕ} (x : Fin s → ℕ) (p m : ℕ) (hpm : p + m ≤ s) :
    prefixProd x (p + m) hpm =
      prefixProd x p (by omega) *
        ∏ j : Fin m, (1 - 1 / (x ⟨p + j.1, by omega⟩ : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have h1 : p + (m + 1) = (p + m) + 1 := by omega
    have heq : prefixProd x (p + (m + 1)) hpm = prefixProd x ((p + m) + 1) (h1 ▸ hpm) := by
      congr 1
    rw [heq, prefixProd_succ x (p + m) (h1 ▸ hpm), ihm (by omega), Fin.prod_univ_castSucc,
      ← mul_assoc]
    rfl

/-- Split relation for `denProd` at `p + m`. -/
theorem denProd_add {s : ℕ} (x : Fin s → ℕ) (p m : ℕ) (hpm : p + m ≤ s) :
    denProd x (p + m) hpm =
      denProd x p (by omega) * ∏ j : Fin m, x ⟨p + j.1, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have h1 : p + (m + 1) = (p + m) + 1 := by omega
    have heq : denProd x (p + (m + 1)) hpm = denProd x ((p + m) + 1) (h1 ▸ hpm) := by
      congr 1
    rw [heq, denProd_succ x (p + m) (h1 ▸ hpm), ihm (by omega), Fin.prod_univ_castSucc,
      ← mul_assoc]
    rfl

/-- Cons decomposition of `prefixProd` at `s + 1`. -/
theorem prefixProd_cons {s : ℕ} (x : Fin (s + 1) → ℕ) :
    prefixProd x (s + 1) le_rfl =
      (1 - 1 / (x 0 : ℝ)) *
        prefixProd (fun j : Fin s ↦ x j.succ) s le_rfl := by
  simp only [prefixProd, Fin.prod_univ_succ]

/-- Cons decomposition of `denProd` at `s + 1`. -/
theorem denProd_cons {s : ℕ} (x : Fin (s + 1) → ℕ) :
    denProd x (s + 1) le_rfl =
      x 0 * denProd (fun j : Fin s ↦ x j.succ) s le_rfl := by
  simp only [denProd, Fin.prod_univ_succ]

/-- Cons decomposition of `numProd` at `s + 1`. -/
theorem numProd_cons {s : ℕ} (x : Fin (s + 1) → ℕ) :
    numProd x (s + 1) le_rfl =
      (x 0 - 1) * numProd (fun j : Fin s ↦ x j.succ) s le_rfl := by
  simp only [numProd, Fin.prod_univ_succ]

/-- Each factor `1 - 1 / m` is strictly positive for `m > 1`. -/
theorem factor_pos {m : ℕ} (hm : 1 < m) : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
  have hm_real : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  rw [sub_pos, div_lt_one hm_pos]
  exact hm_real

/-- Each factor `1 - 1 / m` is strictly less than `1` for `m > 1`. -/
theorem factor_lt_one {m : ℕ} (hm : 1 < m) : 1 - 1 / (m : ℝ) < 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
  linarith

/-- Positivity of `prefixProd` when all entries exceed `1`. -/
theorem prefixProd_pos {s : ℕ} {x : Fin s → ℕ} (hx : ∀ j : Fin s, 1 < x j)
    (k : ℕ) (hk : k ≤ s) : 0 < prefixProd x k hk :=
  Finset.prod_pos fun j _ ↦ factor_pos (hx ⟨j.1, by omega⟩)

/-- Antitonicity of `prefixProd` in prefix length `k`. -/
theorem prefixProd_anti {s : ℕ} {x : Fin s → ℕ} (hx : ∀ j : Fin s, 1 < x j)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ s) :
    prefixProd x k₂ hk₂ ≤ prefixProd x k₁ (hk₁₂.trans hk₂) := by
  induction k₂, hk₁₂ using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [prefixProd_succ x m hk₂]
    have hpos := prefixProd_pos hx m (by omega)
    have hlt := factor_lt_one (hx ⟨m, by omega⟩)
    calc prefixProd x m (by omega) * (1 - 1 / (x ⟨m, by omega⟩ : ℝ))
        ≤ prefixProd x m (by omega) * 1 := mul_le_mul_of_nonneg_left hlt.le hpos.le
      _ = prefixProd x m (by omega) := mul_one _
      _ ≤ prefixProd x k₁ _ := ih (by omega)

/-- Rational quotient representation `prefixProd = numProd / denProd`. -/
theorem prefixProd_eq_div {s : ℕ} {x : Fin s → ℕ} (hx : ∀ j : Fin s, 1 < x j)
    (k : ℕ) (hk : k ≤ s) :
    prefixProd x k hk = (numProd x k hk : ℝ) / (denProd x k hk : ℝ) := by
  simp only [prefixProd, numProd, denProd, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj := hx ⟨j.1, by omega⟩
  have hj_pos : (0 : ℝ) < (x ⟨j.1, by omega⟩ : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ x ⟨j.1, by omega⟩), Nat.cast_one, sub_div,
    div_self hj_pos.ne']

/-- Positivity of `numProd` when all entries exceed `1`. -/
theorem numProd_pos {s : ℕ} {x : Fin s → ℕ} (hx : ∀ j : Fin s, 1 < x j)
    (k : ℕ) (hk : k ≤ s) : 0 < numProd x k hk :=
  Finset.prod_pos fun j _ ↦ by have := hx ⟨j.1, by omega⟩; omega

/-- Positivity of `denProd` when all entries exceed `1`. -/
theorem denProd_pos {s : ℕ} {x : Fin s → ℕ} (hx : ∀ j : Fin s, 1 < x j)
    (k : ℕ) (hk : k ≤ s) : 0 < denProd x k hk :=
  Finset.prod_pos fun j _ ↦ by have := hx ⟨j.1, by omega⟩; omega

/-- Monotonicity of $u \mapsto u^{2 m} - u^m$ for $1 \le u \le v$. -/
theorem pow_two_mul_sub_pow_mono {u v m : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    u ^ (2 * m) - u ^ m ≤ v ^ (2 * m) - v ^ m := by
  set A := u ^ m
  set B := v ^ m
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hu
  have hAB : A ≤ B := Nat.pow_le_pow_left huv m
  have hA2 : u ^ (2 * m) = A ^ 2 := by rw [mul_comm, pow_mul]
  have hB2 : v ^ (2 * m) = B ^ 2 := by rw [mul_comm, pow_mul]
  rw [hA2, hB2]
  have hA_sq : A ≤ A ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) A
  have hB_sq : B ≤ B ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) B
  zify [hA_sq, hB_sq]
  nlinarith

/-- Real-cast expansion of natural-number subtraction $u^p - u^q$ for $1 \le u, q \le p$. -/
theorem real_cast_pow_sub_pow_eq (u p q : ℕ) (hu : 1 ≤ u) (hpq : q ≤ p) :
    (((u ^ p - u ^ q : ℕ) : ℝ)) = (u : ℝ) ^ p - (u : ℝ) ^ q := by
  have hle : u ^ q ≤ u ^ p := Nat.pow_le_pow_right hu hpq
  rw [Nat.cast_sub hle]
  push_cast
  rfl

/-- Elementary inequality $2^t \le 2^{t + 1}$. -/
private lemma two_pow_le_two_pow_succ (t : ℕ) : 2 ^ t ≤ 2 ^ (t + 1) :=
  Nat.pow_le_pow_right (by omega) (Nat.le_succ t)

/-- Part-B tightening factor when $a + 3 \le x_0$. -/
noncomputable def partBFactor (a s : ℕ) : ℝ :=
  if a = 1 then 1 / 2
  else if s = 1 then ((a : ℝ) + 1) / ((a : ℝ) + 2)
  else (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2

/-- `partBFactor 1 s = 1 / 2`. -/
@[simp]
theorem partBFactor_one (s : ℕ) : partBFactor 1 s = 1 / 2 := by
  simp [partBFactor]

/-- `partBFactor a 1 = (a + 1) / (a + 2)` when `a ≠ 1`. -/
theorem partBFactor_of_ne_one_one {a : ℕ} (ha : a ≠ 1) :
    partBFactor a 1 = ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
  simp [partBFactor, ha]

/-- `partBFactor a s = ((a + 1) / (a + 2))^2` when `a ≠ 1` and `s ≠ 1`. -/
theorem partBFactor_of_ne_one_ne_one {a s : ℕ} (ha : a ≠ 1) (hs : s ≠ 1) :
    partBFactor a s = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 := by
  simp [partBFactor, ha, hs]

/-- Strict positivity of `partBFactor`. -/
theorem partBFactor_pos (a s : ℕ) : 0 < partBFactor a s := by
  unfold partBFactor
  split_ifs <;> positivity

/-- `partBFactor a s ≤ 1` for all `a, s`. -/
theorem partBFactor_le_one (a s : ℕ) : partBFactor a s ≤ 1 := by
  unfold partBFactor
  split_ifs with h1 h2
  · norm_num
  · rw [div_le_one (by positivity)]
    linarith
  · have h : ((a : ℝ) + 1) / ((a : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h0 : 0 ≤ ((a : ℝ) + 1) / ((a : ℝ) + 2) := by positivity
    nlinarith

/-- Part B implies Part A for all $a \ge 1$ and $s \ge 1$. -/
theorem partBFactor_mul_pow_le_sub {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) :
    partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) ≤
      (((a + 1) ^ (2 ^ (s + 1)) - (a + 1) ^ (2 ^ s) : ℕ) : ℝ) := by
  rw [real_cast_pow_sub_pow_eq (a + 1) (2 ^ (s + 1)) (2 ^ s) (by omega)
    (two_pow_le_two_pow_succ s)]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h2s : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hpow2 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by
    rw [pow_succ, mul_two]
  have hsq : ((a : ℝ) + 1) ^ (2 ^ (s + 1)) =
      ((a : ℝ) + 1) ^ (2 ^ s) * ((a : ℝ) + 1) ^ (2 ^ s) := by
    rw [hpow2, pow_add]
  have hp_pos : (0 : ℝ) < ((a : ℝ) + 1) ^ (2 ^ s) := by positivity
  have hp_ge : ((a : ℝ) + 1) ^ 2 ≤ ((a : ℝ) + 1) ^ (2 ^ s) :=
    pow_le_pow_right₀ (by linarith) h2s
  unfold partBFactor
  split_ifs with h1 h2
  · subst h1
    have h_half : ((2 : ℝ)) ^ (2 ^ s) ≥ 2 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 ^ s) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    norm_num at hp_pos hsq ⊢
    nlinarith
  · have h_a1 : (a : ℝ) + 2 ≤ ((a : ℝ) + 1) ^ 2 := by
      have : ((a : ℝ) + 1) ^ 2 - ((a : ℝ) + 2) = (a : ℝ) ^ 2 + (a : ℝ) - 1 := by ring
      nlinarith
    have hle : (a : ℝ) + 2 ≤ ((a : ℝ) + 1) ^ (2 ^ s) := h_a1.trans hp_ge
    have h1m : (1 - ((a : ℝ) + 1) / ((a : ℝ) + 2)) = 1 / ((a : ℝ) + 2) := by
      field_simp
      ring
    have hdiff : ((a : ℝ) + 1) ^ (2 ^ (s + 1)) -
        ((a : ℝ) + 1) / ((a : ℝ) + 2) * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) =
        (1 / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
      rw [← one_sub_mul, h1m]
    have hsub : ((a : ℝ) + 1) ^ (2 ^ s) ≤
        (1 / ((a : ℝ) + 2)) * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
      rw [hsq, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hle hp_pos.le
    push_cast
    linarith
  · have hs2 : 2 ≤ s := by omega
    have h2s4 : 4 ≤ 2 ^ s := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs2
    have hge4 : ((a : ℝ) + 1) ^ 4 ≤ ((a : ℝ) + 1) ^ (2 ^ s) :=
      pow_le_pow_right₀ (by linarith) h2s4
    have h_a2 : ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ 4 := by
      have : ((a : ℝ) + 1) ^ 4 - ((a : ℝ) + 2) ^ 2 =
          ((a : ℝ) - 1) ^ 4 + 8 * ((a : ℝ) - 1) ^ 3 + 23 * ((a : ℝ) - 1) ^ 2 +
            26 * ((a : ℝ) - 1) + 7 := by ring
      have ha1' : 0 ≤ (a : ℝ) - 1 := by linarith
      nlinarith
    have hle : ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ (2 ^ s) := h_a2.trans hge4
    have h1m : 1 - (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 =
        (2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2 := by
      field_simp
      ring
    have hsub : ((a : ℝ) + 1) ^ (2 ^ s) ≤
        ((2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2) * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
      rw [hsq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h2a3 : (1 : ℝ) ≤ 2 * (a : ℝ) + 3 := by linarith
      calc ((a : ℝ) + 1) ^ (2 ^ s) * ((a : ℝ) + 2) ^ 2
          ≤ ((a : ℝ) + 1) ^ (2 ^ s) * ((a : ℝ) + 1) ^ (2 ^ s) :=
            mul_le_mul_of_nonneg_left hle hp_pos.le
        _ ≤ (2 * (a : ℝ) + 3) * (((a : ℝ) + 1) ^ (2 ^ s) * ((a : ℝ) + 1) ^ (2 ^ s)) :=
            le_mul_of_one_le_left (by positivity) h2a3
    have hdiff : ((a : ℝ) + 1) ^ (2 ^ (s + 1)) -
        (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) =
        ((2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2) * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
      rw [← one_sub_mul, h1m]
    push_cast
    linarith

/-- Base case $s = 0$ for the real-`$y$` Nielsen inequality. -/
theorem nielsen_base_zero {a b : ℕ} {x : Fin 0 → ℕ} {y : ℝ}
    (hy1 : 1 < y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlo : prefixProd x 0 le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x 0 le_rfl) :
    (a : ℝ) * (∏ j : Fin 0, (x j : ℝ)) * y ≤
      (((a + 1) ^ (2 ^ (0 + 1)) - (a + 1) ^ (2 ^ 0) : ℕ) : ℝ) := by
  rw [prefixProd_zero] at hlo hhi
  rw [one_mul] at hlo
  have hb0 : b ≠ 0 := by omega
  have hlt : a < b := by
    have : (a : ℝ) / (b : ℝ) < 1 := hhi
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))] at this
    exact Nat.cast_lt.mp this
  have hba : 1 ≤ b - a := by omega
  have hy_pos : 0 < y := by linarith
  have hy_le : y ≤ (a : ℝ) + 1 := by
    have h1 : ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ 1 / y := by
      rw [Nat.cast_sub hlt.le, sub_div, div_self (Nat.cast_ne_zero.mpr hb0)]
      linarith
    have h3 : ((b - a : ℕ) : ℝ) * y ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 hy_pos.le
      rw [one_div_mul_cancel hy_pos.ne'] at this
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_mul_eq_mul_div, div_le_one hb_pos] at this
      exact this
    have h4 : y ≤ (b : ℝ) / ((b - a : ℕ) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < b - a))]
      linarith
    have hne : (b : ℝ) - (a : ℝ) ≠ 0 := by
      have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    have h5 : (b : ℝ) / ((b - a : ℕ) : ℝ) = 1 + (a : ℝ) / ((b - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le]
      field_simp [hne]
      ring
    have h6 : (a : ℝ) / ((b - a : ℕ) : ℝ) ≤ (a : ℝ) :=
      div_le_self (by positivity) (by exact_mod_cast hba)
    linarith
  have hpow : (((a + 1) ^ (2 ^ (0 + 1)) - (a + 1) ^ (2 ^ 0) : ℕ) : ℝ) =
      (a : ℝ) * ((a : ℝ) + 1) := by
    rw [real_cast_pow_sub_pow_eq (a + 1) (2 ^ 1) (2 ^ 0) (by omega) (by omega)]
    norm_num
    ring
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [hpow]
  exact mul_le_mul_of_nonneg_left hy_le (by positivity)

/-- Vacuity of the case $s = 1, a = 1, 4 \le x_0$. -/
theorem nielsen_s_one_a_one_vacuous {b : ℕ} {x : Fin 1 → ℕ} {y : ℝ}
    (hx : ∀ j : Fin 1, 1 < x j) (hy_gt : ∀ j : Fin 1, (x j : ℝ) < y)
    (hb : 1 ≤ b) (hx0 : 4 ≤ x ⟨0, Nat.zero_lt_one⟩)
    (hlo : prefixProd x 1 le_rfl * (1 - 1 / y) ≤ (1 : ℝ) / (b : ℝ))
    (hhi : (1 : ℝ) / (b : ℝ) < prefixProd x 1 le_rfl) : False := by
  have hb2 : 2 ≤ b := by
    have hp1 : prefixProd x 1 le_rfl < 1 := by
      rw [prefixProd_succ x 0 le_rfl, prefixProd_zero, one_mul]
      exact factor_lt_one (hx ⟨0, Nat.zero_lt_one⟩)
    have : (1 : ℝ) / (b : ℝ) < 1 := hhi.trans hp1
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))] at this
    have : 1 < b := by exact_mod_cast this
    omega
  have hx0_r : (4 : ℝ) ≤ (x ⟨0, Nat.zero_lt_one⟩ : ℝ) := by exact_mod_cast hx0
  have hy4 : (4 : ℝ) < y := hx0_r.trans_lt (hy_gt ⟨0, Nat.zero_lt_one⟩)
  have h1 : (3 / 4 : ℝ) ≤ 1 - 1 / (x ⟨0, Nat.zero_lt_one⟩ : ℝ) := by
    have : 1 / (x ⟨0, Nat.zero_lt_one⟩ : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by positivity) hx0_r
    linarith
  have h2 : (3 / 4 : ℝ) < 1 - 1 / y := by
    have : 1 / y < 1 / 4 := one_div_lt_one_div_of_lt (by positivity) hy4
    linarith
  have h3 : prefixProd x 1 le_rfl * (1 - 1 / y) > (1 : ℝ) / 2 := by
    rw [prefixProd_succ x 0 le_rfl, prefixProd_zero, one_mul]
    have : (3 / 4 : ℝ) * (3 / 4) <
        (1 - 1 / (x ⟨0, Nat.zero_lt_one⟩ : ℝ)) * (1 - 1 / y) := by nlinarith
    linarith
  have h4 : (1 : ℝ) / (b : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hb2)
  linarith

/-- Lower bound `a + 1 ≤ b` whenever `a / b < prefixProd x s` ($s \ge 1$). -/
theorem nielsen_b_ge_add_one {s a b : ℕ} {x : Fin s → ℕ}
    (hx : ∀ j : Fin s, 1 < x j) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl) :
    a + 1 ≤ b := by
  have hle : prefixProd x s le_rfl ≤ prefixProd x 1 hs := prefixProd_anti hx hs le_rfl
  have hlt1 : prefixProd x 1 hs < 1 := by
    rw [prefixProd_succ x 0 hs, prefixProd_zero, one_mul]
    exact factor_lt_one (hx ⟨0, hs⟩)
  have hab : (a : ℝ) / (b : ℝ) < 1 := hhi.trans (hle.trans_lt hlt1)
  rw [div_lt_one (Nat.cast_pos.mpr (by omega))] at hab
  have : a < b := Nat.cast_lt.mp hab
  omega

/-- Lower bound `a + 2 ≤ x 0` whenever `a / (a + 1) < prefixProd x s` ($s \ge 1$). -/
theorem x0_gt_add_one_of_P_gt {s a : ℕ} {x : Fin s → ℕ}
    (hx : ∀ j : Fin s, 1 < x j) (hs : 1 ≤ s)
    (hgt : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x s le_rfl) :
    a + 2 ≤ x ⟨0, hs⟩ := by
  have h1 : prefixProd x s le_rfl ≤ prefixProd x 1 hs := prefixProd_anti hx hs le_rfl
  have h2 : prefixProd x 1 hs = 1 - 1 / (x ⟨0, hs⟩ : ℝ) := by
    rw [prefixProd_succ x 0 hs, prefixProd_zero, one_mul]
  have h3 : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < 1 - 1 / (x ⟨0, hs⟩ : ℝ) := by linarith
  have h4 : 1 / (x ⟨0, hs⟩ : ℝ) < 1 / ((a + 1 : ℕ) : ℝ) := by
    have : (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 - 1 / ((a + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    linarith
  have hx0_pos : (0 : ℝ) < (x ⟨0, hs⟩ : ℝ) :=
    Nat.cast_pos.mpr (by have := hx ⟨0, hs⟩; omega)
  have h5 : ((a + 1 : ℕ) : ℝ) < (x ⟨0, hs⟩ : ℝ) :=
    (one_div_lt_one_div hx0_pos (Nat.cast_pos.mpr (Nat.succ_pos a))).mp h4
  have h6 : a + 1 < x ⟨0, hs⟩ := Nat.cast_lt.mp h5
  omega

/-- Peeling `x 0 = a + 2` reduces `s` to `s - 1` with `a' = a * (a + 2)`. -/
theorem nielsen_peel_add_two {s a b : ℕ} {x : Fin s → ℕ} {y : ℝ}
    (hmono : StrictMono x) (hx : ∀ j : Fin s, 1 < x j)
    (hy1 : 1 < y) (hy_gt : ∀ j : Fin s, (x j : ℝ) < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hx0 : x ⟨0, hs⟩ = a + 2)
    (hlo : prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl)
    (ihA : ∀ {a' b' : ℕ} {x' : Fin (s - 1) → ℕ} {y' : ℝ},
      StrictMono x' → (∀ j : Fin (s - 1), 1 < x' j) →
      1 < y' → (∀ j : Fin (s - 1), (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
      prefixProd x' (s - 1) le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
      (a' : ℝ) / (b' : ℝ) < prefixProd x' (s - 1) le_rfl →
      (a' : ℝ) * (∏ j : Fin (s - 1), (x' j : ℝ)) * y' ≤
        (((a' + 1) ^ (2 ^ ((s - 1) + 1)) - (a' + 1) ^ (2 ^ (s - 1)) : ℕ) : ℝ)) :
    (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
      (((a + 1) ^ (2 ^ (s + 1)) - (a + 1) ^ (2 ^ s) : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ihA
  let x' : Fin m → ℕ := fun j ↦ x j.succ
  have hmono' : StrictMono x' := fun i j hij ↦ hmono (Fin.succ_lt_succ_iff.mpr hij)
  have hx' : ∀ j : Fin m, 1 < x' j := fun j ↦ hx j.succ
  have hy_gt' : ∀ j : Fin m, (x' j : ℝ) < y := fun j ↦ hy_gt j.succ
  have hx0' : x 0 = a + 2 := hx0
  have hfac0 : 1 - 1 / (x 0 : ℝ) = ((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ) := by
    rw [hx0']
    push_cast
    field_simp
    ring
  have hps : prefixProd x (m + 1) le_rfl =
      (((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ)) * prefixProd x' m le_rfl := by
    rw [prefixProd_cons, hfac0]
  let a' := a * (a + 2)
  let b' := b * (a + 1)
  have ha' : 1 ≤ a' := Nat.mul_pos ha (by omega)
  have hb' : 1 ≤ b' := Nat.mul_pos hb (by omega)
  have hratio : (a' : ℝ) / (b' : ℝ) =
      ((a : ℝ) / (b : ℝ)) / (((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ)) := by
    dsimp [a', b']
    push_cast
    field_simp
  have hpos_f : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hlo' : prefixProd x' m le_rfl * (1 - 1 / y) ≤ (a' : ℝ) / (b' : ℝ) := by
    rw [hratio, le_div_iff₀ hpos_f]
    calc prefixProd x' m le_rfl * (1 - 1 / y) * (((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ))
        = ((((a + 1 : ℕ) : ℝ) / ((a + 2 : ℕ) : ℝ)) * prefixProd x' m le_rfl) * (1 - 1 / y) := by
          ring
      _ ≤ (a : ℝ) / (b : ℝ) := hps ▸ hlo
  have hhi' : (a' : ℝ) / (b' : ℝ) < prefixProd x' m le_rfl := by
    rw [hratio, div_lt_iff₀ hpos_f, mul_comm (prefixProd x' m le_rfl), ← hps]
    exact hhi
  have hres := ihA hmono' hx' hy1 hy_gt' ha' hb' hlo' hhi'
  have ha1_eq : a' + 1 = (a + 1) ^ 2 := by
    dsimp [a']
    ring
  have hprod_eq : (a : ℝ) * (∏ j : Fin (m + 1), (x j : ℝ)) * y =
      (a' : ℝ) * (∏ j : Fin m, (x' j : ℝ)) * y := by
    rw [Fin.prod_univ_succ]
    change (a : ℝ) * ((x 0 : ℝ) * ∏ j : Fin m, (x' j : ℝ)) * y = _
    rw [hx0']
    dsimp [a']
    push_cast
    ring
  have hpow1 : (a' + 1) ^ (2 ^ (m + 1)) = (a + 1) ^ (2 ^ (m + 1 + 1)) := by
    rw [ha1_eq, ← pow_mul]
    congr 1
    rw [pow_succ']
    ring
  have hpow2 : (a' + 1) ^ (2 ^ m) = (a + 1) ^ (2 ^ (m + 1)) := by
    rw [ha1_eq, ← pow_mul]
    congr 1
    rw [pow_succ']
  rw [hprod_eq]
  rwa [hpow1, hpow2] at hres

/-- Split step (Part A) when `prefixProd x s ≤ a / (a + 1)` ($s \ge 1$). -/
theorem nielsen_split_real {s a b : ℕ} {x : Fin s → ℕ} {y : ℝ}
    (hmono : StrictMono x) (hx : ∀ j : Fin s, 1 < x j)
    (hy1 : 1 < y) (hy_gt : ∀ j : Fin s, (x j : ℝ) < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hlo : prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl)
    (hPs : prefixProd x s le_rfl ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ))
    (ih : ∀ {s' a' b' : ℕ} {x' : Fin s' → ℕ} {y' : ℝ},
      s' < s → StrictMono x' → (∀ j : Fin s', 1 < x' j) →
      1 < y' → (∀ j : Fin s', (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
      prefixProd x' s' le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
      (a' : ℝ) / (b' : ℝ) < prefixProd x' s' le_rfl →
      (a' : ℝ) * (∏ j : Fin s', (x' j : ℝ)) * y' ≤
        (((a' + 1) ^ (2 ^ (s' + 1)) - (a' + 1) ^ (2 ^ s') : ℕ) : ℝ)) :
    (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
      (((a + 1) ^ (2 ^ (s + 1)) - (a + 1) ^ (2 ^ s) : ℕ) : ℝ) := by
  let S := (Finset.range s).filter fun k ↦
    if hk : k ≤ s then (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x k hk else False
  have h0_mem : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.zero_le, ↓reduceDIte, prefixProd_zero]
    refine ⟨hs, ?_⟩
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self a)
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hk_lt : S.max' hS_ne < s :=
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).1
  let k := S.max' hS_ne
  have hk_le_s : k + 1 ≤ s := by omega
  have hk_hi : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x k (by omega) := by
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    simpa [k, (by omega : k ≤ s)] using hmem
  have hk_lo : prefixProd x (k + 1) hk_le_s ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hk_le_s with hk1_eq | hk1_lt
    · have hpeq : prefixProd x (k + 1) hk_le_s = prefixProd x s le_rfl := by congr 1
      exact hpeq ▸ hPs
    · by_contra hnot
      push Not at hnot
      have hk1_mem : k + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, hk_le_s, ↓reduceDIte]
        exact ⟨hk1_lt, hnot⟩
      have hle := Finset.le_max' S (k + 1) hk1_mem
      omega
  let x₁ : Fin k → ℕ := fun j ↦ x ⟨j.1, by omega⟩
  have hmono₁ : StrictMono x₁ := fun i j hij ↦ hmono (Fin.mk_lt_mk.mpr hij)
  have hx₁ : ∀ j : Fin k, 1 < x₁ j := fun j ↦ hx ⟨j.1, by omega⟩
  let y₁ : ℝ := (x ⟨k, hk_lt⟩ : ℝ)
  have hy₁1 : 1 < y₁ := Nat.one_lt_cast.mpr (hx ⟨k, hk_lt⟩)
  have hy₁_gt : ∀ j : Fin k, (x₁ j : ℝ) < y₁ := fun j ↦
    Nat.cast_lt.mpr (hmono (Fin.mk_lt_mk.mpr j.isLt))
  have hlo₁ : prefixProd x₁ k le_rfl * (1 - 1 / y₁) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    change prefixProd x k (by omega) * (1 - 1 / (x ⟨k, hk_lt⟩ : ℝ)) ≤ _
    rw [← prefixProd_succ x k hk_le_s]
    exact hk_lo
  have hih₁ := ih hk_lt hmono₁ hx₁ hy₁1 hy₁_gt ha (by omega : 1 ≤ a + 1) hlo₁ hk_hi
  let a₂ := a * denProd x (k + 1) hk_le_s
  let b₂ := b * numProd x (k + 1) hk_le_s
  have ha₂_nat : a₂ ≤ (a + 1) ^ (2 ^ (k + 1)) - (a + 1) ^ (2 ^ k) := by
    have hcast : ((a₂ : ℕ) : ℝ) = (a : ℝ) * (∏ j : Fin k, (x₁ j : ℝ)) * y₁ := by
      dsimp [a₂, y₁]
      rw [denProd_succ x k hk_le_s]
      simp only [denProd, x₁, Nat.cast_mul, Nat.cast_prod]
      ring
    rw [← hcast] at hih₁
    exact Nat.cast_le.mp hih₁
  have ha₂_add_le : a₂ + 1 ≤ (a + 1) ^ (2 ^ (k + 1)) := by
    have hpow_le : 1 ≤ (a + 1) ^ (2 ^ k) := Nat.one_le_pow _ _ (by omega)
    have hpow_mono : (a + 1) ^ (2 ^ k) ≤ (a + 1) ^ (2 ^ (k + 1)) :=
      Nat.pow_le_pow_right (by omega) (two_pow_le_two_pow_succ k)
    omega
  have ha₂ : 1 ≤ a₂ := Nat.mul_pos ha (denProd_pos hx (k + 1) hk_le_s)
  have hb₂ : 1 ≤ b₂ := Nat.mul_pos hb (numProd_pos hx (k + 1) hk_le_s)
  let t := s - (k + 1)
  have ht_lt : t < s := by omega
  let x₂ : Fin t → ℕ := fun j ↦ x ⟨(k + 1) + j.1, by omega⟩
  have hmono₂ : StrictMono x₂ := fun i j hij ↦ hmono (Fin.mk_lt_mk.mpr (by omega))
  have hx₂ : ∀ j : Fin t, 1 < x₂ j := fun j ↦ hx ⟨(k + 1) + j.1, by omega⟩
  have hy₂_gt : ∀ j : Fin t, (x₂ j : ℝ) < y := fun j ↦ hy_gt ⟨(k + 1) + j.1, by omega⟩
  have hP_k1_pos : 0 < prefixProd x (k + 1) hk_le_s := prefixProd_pos hx (k + 1) hk_le_s
  have ha₂b₂_eq : (a₂ : ℝ) / (b₂ : ℝ) =
      ((a : ℝ) / (b : ℝ)) / prefixProd x (k + 1) hk_le_s := by
    rw [prefixProd_eq_div hx (k + 1) hk_le_s]
    dsimp [a₂, b₂]
    push_cast
    rw [div_div_eq_mul_div]
    ring
  have hsplit_s : prefixProd x s le_rfl =
      prefixProd x (k + 1) hk_le_s * prefixProd x₂ t le_rfl := by
    have hkt : (k + 1) + t = s := by omega
    have h1 := prefixProd_add x (k + 1) t (by omega)
    have h2 : prefixProd x ((k + 1) + t) (by omega) = prefixProd x s le_rfl := by congr 1
    rw [← h2]
    exact h1
  have hlo₂ : prefixProd x₂ t le_rfl * (1 - 1 / y) ≤ (a₂ : ℝ) / (b₂ : ℝ) := by
    rw [ha₂b₂_eq, le_div_iff₀ hP_k1_pos, mul_comm, ← mul_assoc, ← hsplit_s]
    exact hlo
  have hhi₂ : (a₂ : ℝ) / (b₂ : ℝ) < prefixProd x₂ t le_rfl := by
    rw [ha₂b₂_eq, div_lt_iff₀ hP_k1_pos, mul_comm, ← hsplit_s]
    exact hhi
  have hih₂ := ih ht_lt hmono₂ hx₂ hy1 hy₂_gt ha₂ hb₂ hlo₂ hhi₂
  have hden_split : (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y =
      (a₂ : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y := by
    have h1 := denProd_add x (k + 1) t (by omega)
    have h2 : denProd x ((k + 1) + t) (by omega) = ∏ j : Fin s, x j := by
      have hkt : (k + 1) + t = s := by omega
      simp only [denProd]
      exact Finset.prod_equiv (Fin.castOrderIso hkt).toEquiv (by simp) (fun _ _ ↦ rfl)
    rw [h2] at h1
    have h1r := congrArg (Nat.cast : ℕ → ℝ) h1
    simp only [Nat.cast_mul, Nat.cast_prod] at h1r
    dsimp [a₂, x₂]
    rw [h1r, Nat.cast_mul]
    ring
  have hmono_pow : (a₂ + 1) ^ (2 ^ (t + 1)) - (a₂ + 1) ^ (2 ^ t) ≤
      (a + 1) ^ (2 ^ (s + 1)) - (a + 1) ^ (2 ^ s) := by
    have h2t : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
    have h2s : 2 ^ (k + 1) * (2 * 2 ^ t) = 2 ^ (s + 1) := by
      calc 2 ^ (k + 1) * (2 * 2 ^ t) = 2 ^ (k + 1) * 2 ^ (t + 1) := by rw [← h2t]
        _ = 2 ^ ((k + 1) + (t + 1)) := (pow_add 2 _ _).symm
        _ = 2 ^ (s + 1) := by congr 1; omega
    have h2s' : 2 ^ (k + 1) * 2 ^ t = 2 ^ s := by
      rw [← pow_add]
      congr 1
      omega
    have hm := pow_two_mul_sub_pow_mono (u := a₂ + 1) (v := (a + 1) ^ (2 ^ (k + 1)))
      (m := 2 ^ t) (by omega : 1 ≤ a₂ + 1) ha₂_add_le
    have hpow_l1 : ((a + 1) ^ (2 ^ (k + 1))) ^ (2 * 2 ^ t) = (a + 1) ^ (2 ^ (s + 1)) := by
      rw [← pow_mul, h2s]
    have hpow_l2 : ((a + 1) ^ (2 ^ (k + 1))) ^ (2 ^ t) = (a + 1) ^ (2 ^ s) := by
      rw [← pow_mul, h2s']
    rw [hpow_l1, hpow_l2, ← h2t] at hm
    exact hm
  calc (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y
      = (a₂ : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y := hden_split
    _ ≤ (((a₂ + 1) ^ (2 ^ (t + 1)) - (a₂ + 1) ^ (2 ^ t) : ℕ) : ℝ) := hih₂
    _ ≤ (((a + 1) ^ (2 ^ (s + 1)) - (a + 1) ^ (2 ^ s) : ℕ) : ℝ) := by exact_mod_cast hmono_pow

private lemma nat_mul_add_two_div_five {a a₂ : ℕ}
    (hle : (a + 2) * a₂ ≤ (a + 1) ^ 5) :
    (a + 2) * a₂ ≤ (a + 1) ^ 5 - (a + 1) ∧ (a + 2) * (a₂ + 1) ≤ (a + 1) ^ 5 + 1 := by
  have hpoly : (a + 1) ^ 5 + 1 = (a + 2) * (a ^ 4 + 3 * a ^ 3 + 4 * a ^ 2 + 2 * a + 1) := by
    ring
  set Q := a ^ 4 + 3 * a ^ 3 + 4 * a ^ 2 + 2 * a + 1
  have hQ : 1 ≤ Q := by dsimp [Q]; omega
  have hlt : (a + 2) * a₂ < (a + 2) * Q := by omega
  have ha2_lt : a₂ < Q := (Nat.mul_lt_mul_left (by omega : 0 < a + 2)).mp hlt
  have h1 : (a + 2) * a₂ ≤ (a + 2) * (Q - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (a + 2) * (a₂ + 1) ≤ (a + 2) * Q := Nat.mul_le_mul_left _ (by omega)
  have heq1 : (a + 2) * (Q - 1) = (a + 1) ^ 5 - (a + 1) := by
    have hmul : (a + 2) * (Q - 1) = (a + 2) * Q - (a + 2) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have h5 : a + 1 ≤ (a + 1) ^ 5 := Nat.le_self_pow (by omega : 5 ≠ 0) (a + 1)
    omega
  exact ⟨heq1 ▸ h1, hpoly ▸ h2⟩

private lemma two_pow_two_pow_ge_256 {k : ℕ} (hk : 2 ≤ k) :
    (256 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (k + 1)) := by
  have h2k : 8 ≤ 2 ^ (k + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : (2 : ℝ) ^ 8 ≤ (2 : ℝ) ^ (2 ^ (k + 1)) := pow_le_pow_right₀ (by norm_num) h2k
  norm_num at h ⊢
  exact h

private lemma add_two_sq_le_pow_two_pow {a k : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ (2 ^ (k + 1)) := by
  have h2k : 8 ≤ 2 ^ (k + 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have ha_ge : (3 : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ a + 1)
  have h1 : ((a : ℝ) + 1) ^ 8 ≤ ((a : ℝ) + 1) ^ (2 ^ (k + 1)) :=
    pow_le_pow_right₀ (by linarith) h2k
  have ha1' : (0 : ℝ) ≤ (a : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
    linarith
  have h4 : ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ 4 := by
    have : ((a : ℝ) + 1) ^ 4 - ((a : ℝ) + 2) ^ 2 =
        ((a : ℝ) - 1) ^ 4 + 8 * ((a : ℝ) - 1) ^ 3 + 23 * ((a : ℝ) - 1) ^ 2 +
          26 * ((a : ℝ) - 1) + 7 := by ring
    nlinarith
  have h4pos : (1 : ℝ) ≤ ((a : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  calc ((a : ℝ) + 2) ^ 2 ≤ ((a : ℝ) + 1) ^ 4 := h4
    _ ≤ ((a : ℝ) + 1) ^ 4 * ((a : ℝ) + 1) ^ 4 := le_mul_of_one_le_right (by positivity) h4pos
    _ = ((a : ℝ) + 1) ^ 8 := by ring
    _ ≤ ((a : ℝ) + 1) ^ (2 ^ (k + 1)) := h1

private lemma partB_t0_step {a k s a₂ : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hs : 2 ≤ s)
    (ha1 : a = 1 → 2 ≤ k)
    (ha2_real : (a₂ : ℝ) ≤ partBFactor a k * ((a : ℝ) + 1) ^ (2 ^ (k + 1))) :
    (a₂ : ℝ) * ((a₂ : ℝ) + 1) ≤ partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ (k + 1))) ^ 2 := by
  rcases eq_or_ne a 1 with rfl | ha_ne1
  · have hk2 : 2 ≤ k := ha1 rfl
    have hbf_k : partBFactor 1 k = 1 / 2 := by simp [partBFactor]
    have hbf_s : partBFactor 1 s = 1 / 2 := by simp [partBFactor]
    rw [hbf_k] at ha2_real
    rw [hbf_s]
    have hX := two_pow_two_pow_ge_256 hk2
    set X : ℝ := (2 : ℝ) ^ (2 ^ (k + 1))
    norm_num only [Nat.cast_one, one_add_one_eq_two] at ha2_real ⊢
    change (a₂ : ℝ) ≤ (1 / 2 : ℝ) * X at ha2_real
    change (a₂ : ℝ) * ((a₂ : ℝ) + 1) ≤ (1 / 2 : ℝ) * X ^ 2
    have ha2_nn : (0 : ℝ) ≤ (a₂ : ℝ) := Nat.cast_nonneg a₂
    calc (a₂ : ℝ) * ((a₂ : ℝ) + 1)
        ≤ ((1 / 2 : ℝ) * X) * ((1 / 2 : ℝ) * X + 1) := by nlinarith
      _ = (1 / 4 : ℝ) * X ^ 2 + (1 / 2 : ℝ) * X := by ring
      _ ≤ (1 / 4 : ℝ) * X ^ 2 + (1 / 4 : ℝ) * X ^ 2 := by nlinarith
      _ = (1 / 2 : ℝ) * X ^ 2 := by ring
  · have ha2 : 2 ≤ a := by omega
    have hbf_s : partBFactor a s = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 := by
      have hs1 : s ≠ 1 := by omega
      simp [partBFactor, ha_ne1, hs1]
    rw [hbf_s]
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · have hbf_1 : partBFactor a 1 = ((a : ℝ) + 1) / ((a : ℝ) + 2) := by
        simp [partBFactor, ha_ne1]
      rw [hbf_1] at ha2_real
      have h2_11 : 2 ^ (1 + 1) = 4 := by norm_num
      rw [h2_11] at ha2_real
      have hle_nat : (a + 2) * a₂ ≤ (a + 1) ^ 5 := by
        have hpos2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have h1 : (a₂ : ℝ) ≤ ((a : ℝ) + 1) ^ 5 / ((a : ℝ) + 2) := by
          calc (a₂ : ℝ) ≤ ((a : ℝ) + 1) / ((a : ℝ) + 2) * ((a : ℝ) + 1) ^ 4 := ha2_real
            _ = ((a : ℝ) + 1) ^ 5 / ((a : ℝ) + 2) := by ring
        rw [le_div_iff₀ hpos2] at h1
        have h2 : (((a + 2) * a₂ : ℕ) : ℝ) ≤ (((a + 1) ^ 5 : ℕ) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp h2
      obtain ⟨hm1, hm2⟩ := nat_mul_add_two_div_five hle_nat
      have hmul_nat : (a + 2) ^ 2 * (a₂ * (a₂ + 1)) ≤ (a + 1) ^ 10 := by
        have h5a : a + 1 ≤ (a + 1) ^ 5 := Nat.le_self_pow (by omega : 5 ≠ 0) (a + 1)
        have hprod_le : ((a + 2) * a₂) * ((a + 2) * (a₂ + 1)) ≤
            ((a + 1) ^ 5 - (a + 1)) * ((a + 1) ^ 5 + 1) := Nat.mul_le_mul hm1 hm2
        have hpoly_le : ((a + 1) ^ 5 - (a + 1)) * ((a + 1) ^ 5 + 1) ≤ (a + 1) ^ 10 := by
          zify [h5a]
          have h1z : (0 : ℤ) ≤ (a : ℤ) + 1 := by omega
          have h5_6 : ((a : ℤ) + 1) ^ 5 ≤ ((a : ℤ) + 1) ^ 6 := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (a : ℤ) + 1)
              (pow_nonneg h1z 5)
            simp [pow_succ'] at this ⊢
          nlinarith [show ((a : ℤ) + 1) ^ 10 = ((a : ℤ) + 1) ^ 5 * ((a : ℤ) + 1) ^ 5 by ring]
        calc (a + 2) ^ 2 * (a₂ * (a₂ + 1)) = ((a + 2) * a₂) * ((a + 2) * (a₂ + 1)) := by ring
          _ ≤ ((a + 1) ^ 5 - (a + 1)) * ((a + 1) ^ 5 + 1) := hprod_le
          _ ≤ (a + 1) ^ 10 := hpoly_le
      have hmul_real : ((a : ℝ) + 2) ^ 2 * ((a₂ : ℝ) * ((a₂ : ℝ) + 1)) ≤
          ((a : ℝ) + 1) ^ 2 * (((a : ℝ) + 1) ^ 4) ^ 2 := by
        have : (((a + 2) ^ 2 * (a₂ * (a₂ + 1)) : ℕ) : ℝ) ≤ (((a + 1) ^ 10 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hmul_nat
        push_cast at this
        linarith [show ((a : ℝ) + 1) ^ 10 = ((a : ℝ) + 1) ^ 2 * (((a : ℝ) + 1) ^ 4) ^ 2 by ring]
      rw [h2_11, div_pow, div_mul_eq_mul_div,
        le_div_iff₀' (by positivity : (0 : ℝ) < ((a : ℝ) + 2) ^ 2)]
      simpa [pow_add] using hmul_real
    · have hk2 : 2 ≤ k := by omega
      have hbf_k : partBFactor a k = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 := by
        simp [partBFactor, ha_ne1, hk_ne1]
      rw [hbf_k] at ha2_real
      set c : ℝ := (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2
      have hX_ge := add_two_sq_le_pow_two_pow ha2 hk2
      set X : ℝ := ((a : ℝ) + 1) ^ (2 ^ (k + 1))
      have hc0 : 0 ≤ c := by positivity
      have hc1 : 1 - c = (2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2 := by dsimp [c]; field_simp; ring
      have h1mcX : 1 ≤ (1 - c) * X := by
        rw [hc1]
        have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        calc (1 : ℝ) ≤ 2 * (a : ℝ) + 3 := by linarith
          _ = ((2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2) * ((a : ℝ) + 2) ^ 2 := by field_simp
          _ ≤ ((2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2) * X :=
            mul_le_mul_of_nonneg_left hX_ge (by positivity)
      have hcX1 : c * X + 1 ≤ X := by linarith
      have ha2_nn : (0 : ℝ) ≤ (a₂ : ℝ) := Nat.cast_nonneg a₂
      have hcX_nn : 0 ≤ c * X := mul_nonneg hc0 (by positivity)
      calc (a₂ : ℝ) * ((a₂ : ℝ) + 1) ≤ (c * X) * (c * X + 1) := by nlinarith
        _ ≤ (c * X) * X := mul_le_mul_of_nonneg_left hcX1 hcX_nn
        _ = c * X ^ 2 := by ring

private lemma partB_tpos_step {a k t s a₂ : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hs : 2 ≤ s) (ha1 : a = 1 → 2 ≤ k)
    (ha2_real : (a₂ : ℝ) ≤ partBFactor a k * ((a : ℝ) + 1) ^ (2 ^ (k + 1))) :
    ((a₂ : ℝ) + 1) ^ (2 ^ (t + 1)) ≤
      partBFactor a s * (((a : ℝ) + 1) ^ (2 ^ (k + 1))) ^ (2 ^ (t + 1)) := by
  have h2t_ge2 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  have h2t_eq : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
  rcases eq_or_ne a 1 with rfl | ha_ne1
  · have hk2 : 2 ≤ k := ha1 rfl
    have hbf_k : partBFactor 1 k = 1 / 2 := by simp [partBFactor]
    have hbf_s : partBFactor 1 s = 1 / 2 := by simp [partBFactor]
    rw [hbf_k] at ha2_real
    rw [hbf_s]
    have hX := two_pow_two_pow_ge_256 hk2
    set X : ℝ := (2 : ℝ) ^ (2 ^ (k + 1))
    norm_num only [Nat.cast_one, one_add_one_eq_two] at ha2_real ⊢
    change (a₂ : ℝ) ≤ (1 / 2 : ℝ) * X at ha2_real
    change ((a₂ : ℝ) + 1) ^ (2 ^ (t + 1)) ≤ (1 / 2 : ℝ) * X ^ (2 ^ (t + 1))
    have ha2_nn : (0 : ℝ) ≤ (a₂ : ℝ) := Nat.cast_nonneg a₂
    have hsq_le : ((a₂ : ℝ) + 1) ^ 2 ≤ (1 / 2 : ℝ) * X ^ 2 := by
      calc ((a₂ : ℝ) + 1) ^ 2 ≤ ((1 / 2 : ℝ) * X + 1) ^ 2 := by nlinarith
        _ = (1 / 4 : ℝ) * X ^ 2 + X + 1 := by ring
        _ ≤ (1 / 4 : ℝ) * X ^ 2 + (1 / 4 : ℝ) * X ^ 2 := by nlinarith
        _ = (1 / 2 : ℝ) * X ^ 2 := by ring
    rw [h2t_eq, pow_mul]
    calc (((a₂ : ℝ) + 1) ^ 2) ^ (2 ^ t)
        ≤ ((1 / 2 : ℝ) * X ^ 2) ^ (2 ^ t) := pow_le_pow_left₀ (by positivity) hsq_le (2 ^ t)
      _ = (1 / 2 : ℝ) ^ (2 ^ t) * (X ^ 2) ^ (2 ^ t) := mul_pow _ _ _
      _ ≤ (1 / 2 : ℝ) * (X ^ 2) ^ (2 ^ t) :=
        mul_le_mul_of_nonneg_right
          (pow_le_of_le_one (by norm_num) (by norm_num) (by omega : 2 ^ t ≠ 0)) (by positivity)
      _ = (1 / 2 : ℝ) * X ^ (2 * 2 ^ t) := by rw [← pow_mul]
  · have ha2 : 2 ≤ a := by omega
    have hbf_s : partBFactor a s = (((a : ℝ) + 1) / ((a : ℝ) + 2)) ^ 2 := by
      have hs1 : s ≠ 1 := by omega
      simp [partBFactor, ha_ne1, hs1]
    rw [hbf_s]
    set r : ℝ := ((a : ℝ) + 1) / ((a : ℝ) + 2)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity)]; linarith
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · have hbf_1 : partBFactor a 1 = r := by simp [partBFactor, ha_ne1, r]
      rw [hbf_1] at ha2_real
      have h2_11 : 2 ^ (1 + 1) = 4 := by norm_num
      rw [h2_11] at ha2_real ⊢
      have hle_nat : (a + 2) * a₂ ≤ (a + 1) ^ 5 := by
        have hpos2 : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have h1 : (a₂ : ℝ) ≤ ((a : ℝ) + 1) ^ 5 / ((a : ℝ) + 2) := by
          dsimp [r] at ha2_real
          calc (a₂ : ℝ) ≤ ((a : ℝ) + 1) / ((a : ℝ) + 2) * ((a : ℝ) + 1) ^ 4 := ha2_real
            _ = ((a : ℝ) + 1) ^ 5 / ((a : ℝ) + 2) := by ring
        rw [le_div_iff₀ hpos2] at h1
        have h2 : (((a + 2) * a₂ : ℕ) : ℝ) ≤ (((a + 1) ^ 5 : ℕ) : ℝ) := by
          push_cast; linarith
        exact Nat.cast_le.mp h2
      obtain ⟨_, hm2⟩ := nat_mul_add_two_div_five hle_nat
      have hsq_nat : (a + 2) ^ 2 * (a₂ + 1) ^ 2 ≤ (a + 1) * (a + 2) * (a + 1) ^ 8 := by
        have h1 : ((a + 2) * (a₂ + 1)) ^ 2 ≤ ((a + 1) ^ 5 + 1) ^ 2 := Nat.pow_le_pow_left hm2 2
        have h2 : ((a + 1) ^ 5 + 1) ^ 2 ≤ (a + 1) * (a + 2) * (a + 1) ^ 8 := by
          zify
          set u : ℤ := (a : ℤ) + 1
          have hge3 : (3 : ℤ) ≤ u := by dsimp [u]; omega
          have h1z : (0 : ℤ) ≤ u := by omega
          have hdiff : u * (u + 1) * u ^ 8 - (u ^ 5 + 1) ^ 2 = u ^ 9 - 2 * u ^ 5 - 1 := by ring
          have h9 : 3 * u ^ 8 ≤ u ^ 9 := by
            have := mul_le_mul_of_nonneg_right hge3 (pow_nonneg h1z 8)
            simpa [pow_succ'] using this
          have h5 : (1 : ℤ) ≤ u ^ 5 := one_le_pow₀ (by omega)
          have h3 : (27 : ℤ) ≤ u ^ 3 := by
            have : (3 : ℤ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hge3 3
            norm_num at this; exact this
          have h8 : 27 * u ^ 5 ≤ u ^ 8 := by
            rw [show u ^ 8 = u ^ 5 * u ^ 3 by ring]
            calc 27 * u ^ 5 = u ^ 5 * 27 := by ring
              _ ≤ u ^ 5 * u ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
          have htarget : 0 ≤ u * (u + 1) * u ^ 8 - (u ^ 5 + 1) ^ 2 := by linarith
          change ((a : ℤ) + 1) * ((a : ℤ) + 2) * ((a : ℤ) + 1) ^ 8 ≥
            (((a : ℤ) + 1) ^ 5 + 1) ^ 2
          dsimp [u] at htarget
          linarith
        calc (a + 2) ^ 2 * (a₂ + 1) ^ 2 = ((a + 2) * (a₂ + 1)) ^ 2 := by ring
          _ ≤ ((a + 1) ^ 5 + 1) ^ 2 := h1
          _ ≤ (a + 1) * (a + 2) * (a + 1) ^ 8 := h2
      set X : ℝ := ((a : ℝ) + 1) ^ 4
      have hsq_le : ((a₂ : ℝ) + 1) ^ 2 ≤ r * X ^ 2 := by
        have hreal : ((a : ℝ) + 2) ^ 2 * ((a₂ : ℝ) + 1) ^ 2 ≤
            ((a : ℝ) + 1) * ((a : ℝ) + 2) * X ^ 2 := by
          have : (((a + 2) ^ 2 * (a₂ + 1) ^ 2 : ℕ) : ℝ) ≤
              (((a + 1) * (a + 2) * (a + 1) ^ 8 : ℕ) : ℝ) := Nat.cast_le.mpr hsq_nat
          push_cast at this
          simpa [X, show ((a : ℝ) + 1) ^ 8 = (((a : ℝ) + 1) ^ 4) ^ 2 by ring] using this
        rw [show r * X ^ 2 = (((a : ℝ) + 1) * ((a : ℝ) + 2) * X ^ 2) / ((a : ℝ) + 2) ^ 2 by
          dsimp [r]; field_simp]
        rw [le_div_iff₀' (by positivity)]
        exact hreal
      change ((a₂ : ℝ) + 1) ^ (2 ^ (t + 1)) ≤ r ^ 2 * X ^ (2 ^ (t + 1))
      rw [h2t_eq, pow_mul]
      calc (((a₂ : ℝ) + 1) ^ 2) ^ (2 ^ t)
          ≤ (r * X ^ 2) ^ (2 ^ t) := pow_le_pow_left₀ (by positivity) hsq_le (2 ^ t)
        _ = r ^ (2 ^ t) * (X ^ 2) ^ (2 ^ t) := mul_pow _ _ _
        _ ≤ r ^ 2 * (X ^ 2) ^ (2 ^ t) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 h2t_ge2) (by positivity)
        _ = r ^ 2 * X ^ (2 * 2 ^ t) := by rw [← pow_mul]
    · have hk2 : 2 ≤ k := by omega
      have hbf_k : partBFactor a k = r ^ 2 := by simp [partBFactor, ha_ne1, hk_ne1, r]
      rw [hbf_k] at ha2_real
      have hX_ge := add_two_sq_le_pow_two_pow ha2 hk2
      set X : ℝ := ((a : ℝ) + 1) ^ (2 ^ (k + 1))
      have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
      have hr_ge : (3 / 4 : ℝ) ≤ r := by dsimp [r]; rw [le_div_iff₀ (by positivity)]; linarith
      have hr2_ge : (9 / 16 : ℝ) ≤ r ^ 2 := by nlinarith
      have h1mr2 : 1 - r ^ 2 = (2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2 := by
        dsimp [r]; field_simp; ring
      have h1mr2_X : 7 ≤ (1 - r ^ 2) * X := by
        rw [h1mr2]
        calc (7 : ℝ) ≤ 2 * (a : ℝ) + 3 := by linarith
          _ = ((2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2) * ((a : ℝ) + 2) ^ 2 := by field_simp
          _ ≤ ((2 * (a : ℝ) + 3) / ((a : ℝ) + 2) ^ 2) * X :=
            mul_le_mul_of_nonneg_left hX_ge (by positivity)
      have hX_ge16 : (16 : ℝ) ≤ X := le_trans (by nlinarith) hX_ge
      have ha2_nn : (0 : ℝ) ≤ (a₂ : ℝ) := Nat.cast_nonneg a₂
      have h1 : ((a₂ : ℝ) + 1) ^ 2 ≤ (r ^ 2 * X + 1) ^ 2 := by nlinarith
      have h2 : r ^ 2 * (1 - r ^ 2) * X ^ 2 ≥ (9 / 16 : ℝ) * 7 * X := by
        have hX0 : 0 ≤ X := by positivity
        calc r ^ 2 * (1 - r ^ 2) * X ^ 2 = r ^ 2 * ((1 - r ^ 2) * X) * X := by ring
          _ ≥ (9 / 16 : ℝ) * 7 * X :=
            mul_le_mul_of_nonneg_right (mul_le_mul hr2_ge h1mr2_X (by norm_num) (by positivity)) hX0
      have h3 : (9 / 16 : ℝ) * 7 * X ≥ 2 * (r ^ 2 * X) + 1 := by
        have : r ^ 2 ≤ 1 := by nlinarith
        have : 2 * (r ^ 2 * X) ≤ 2 * X := by nlinarith
        linarith
      have h4 : (r ^ 2 * X + 1) ^ 2 ≤ r ^ 2 * X ^ 2 := by
        have : r ^ 2 * X ^ 2 - (r ^ 2 * X + 1) ^ 2 =
            r ^ 2 * (1 - r ^ 2) * X ^ 2 - (2 * (r ^ 2 * X) + 1) := by ring
        linarith
      have hsq_le : ((a₂ : ℝ) + 1) ^ 2 ≤ r ^ 2 * X ^ 2 := h1.trans h4
      rw [h2t_eq, pow_mul]
      calc (((a₂ : ℝ) + 1) ^ 2) ^ (2 ^ t)
          ≤ (r ^ 2 * X ^ 2) ^ (2 ^ t) := pow_le_pow_left₀ (by positivity) hsq_le (2 ^ t)
        _ = (r ^ 2) ^ (2 ^ t) * (X ^ 2) ^ (2 ^ t) := mul_pow _ _ _
        _ ≤ r ^ 2 * (X ^ 2) ^ (2 ^ t) :=
          mul_le_mul_of_nonneg_right
            (pow_le_of_le_one (by positivity) (by nlinarith) (by omega : 2 ^ t ≠ 0))
            (by positivity)
        _ = r ^ 2 * X ^ (2 * 2 ^ t) := by rw [← pow_mul]

/-- Split step (Part B) when `prefixProd x s ≤ a / (a + 1)` and `a + 3 ≤ x 0` ($s \ge 1$). -/
theorem nielsen_split_partB {s a b : ℕ} {x : Fin s → ℕ} {y : ℝ}
    (hmono : StrictMono x) (hx : ∀ j : Fin s, 1 < x j)
    (hy1 : 1 < y) (hy_gt : ∀ j : Fin s, (x j : ℝ) < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 1 ≤ s)
    (hx0 : a + 3 ≤ x ⟨0, hs⟩)
    (hlo : prefixProd x s le_rfl * (1 - 1 / y) ≤ (a : ℝ) / (b : ℝ))
    (hhi : (a : ℝ) / (b : ℝ) < prefixProd x s le_rfl)
    (hPs : prefixProd x s le_rfl ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ))
    (ihA : ∀ {s' a' b' : ℕ} {x' : Fin s' → ℕ} {y' : ℝ},
      s' < s → StrictMono x' → (∀ j : Fin s', 1 < x' j) →
      1 < y' → (∀ j : Fin s', (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
      prefixProd x' s' le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
      (a' : ℝ) / (b' : ℝ) < prefixProd x' s' le_rfl →
      (a' : ℝ) * (∏ j : Fin s', (x' j : ℝ)) * y' ≤
        (((a' + 1) ^ (2 ^ (s' + 1)) - (a' + 1) ^ (2 ^ s') : ℕ) : ℝ))
    (ihB : ∀ {s' a' b' : ℕ} {x' : Fin s' → ℕ} {y' : ℝ},
      s' < s → (hs' : 1 ≤ s') → StrictMono x' → (∀ j : Fin s', 1 < x' j) →
      1 < y' → (∀ j : Fin s', (x' j : ℝ) < y') → 1 ≤ a' → 1 ≤ b' →
      a' + 3 ≤ x' ⟨0, hs'⟩ →
      prefixProd x' s' le_rfl * (1 - 1 / y') ≤ (a' : ℝ) / (b' : ℝ) →
      (a' : ℝ) / (b' : ℝ) < prefixProd x' s' le_rfl →
      (a' : ℝ) * (∏ j : Fin s', (x' j : ℝ)) * y' ≤
        partBFactor a' s' * ((a' : ℝ) + 1) ^ (2 ^ (s' + 1))) :
    (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y ≤
      partBFactor a s * ((a : ℝ) + 1) ^ (2 ^ (s + 1)) := by
  let S := (Finset.range s).filter fun k ↦
    if hk : k ≤ s then (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x k hk else False
  have h1_lt_s : 1 < s := by
    by_contra hnot
    have hs1 : s = 1 := by omega
    subst hs1
    have hlt_p : prefixProd x 1 le_rfl ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := hPs
    rw [prefixProd_succ x 0 le_rfl, prefixProd_zero, one_mul] at hlt_p
    have h1_le : 1 - 1 / ((a + 1 : ℕ) : ℝ) < 1 - 1 / (x ⟨0, Nat.zero_lt_one⟩ : ℝ) := by
      have hx_gt : ((a + 1 : ℕ) : ℝ) < (x ⟨0, hs⟩ : ℝ) := by
        exact_mod_cast (by omega : a + 1 < x ⟨0, hs⟩)
      have := one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) hx_gt
      linarith
    have heq_f : (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 - 1 / ((a + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have h1_mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, (by omega : 1 ≤ s), ↓reduceDIte]
    refine ⟨h1_lt_s, ?_⟩
    rw [prefixProd_succ x 0 (by omega), prefixProd_zero, one_mul]
    have hx_gt : ((a + 1 : ℕ) : ℝ) < (x ⟨0, hs⟩ : ℝ) := by
      exact_mod_cast (by omega : a + 1 < x ⟨0, hs⟩)
    have := one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) hx_gt
    have heq_f : (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 - 1 / ((a + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hk_ge1 : 1 ≤ S.max' hS_ne := Finset.le_max' S 1 h1_mem
  have hk_lt : S.max' hS_ne < s :=
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).1
  let k := S.max' hS_ne
  have hk_le_s : k + 1 ≤ s := by omega
  have hk_hi : (a : ℝ) / ((a + 1 : ℕ) : ℝ) < prefixProd x k (by omega) := by
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    simpa [k, (by omega : k ≤ s)] using hmem
  have hk_lo : prefixProd x (k + 1) hk_le_s ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hk_le_s with hk1_eq | hk1_lt
    · have hpeq : prefixProd x (k + 1) hk_le_s = prefixProd x s le_rfl := by congr 1
      exact hpeq ▸ hPs
    · by_contra hnot
      push Not at hnot
      have hk1_mem : k + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, hk_le_s, ↓reduceDIte]
        exact ⟨hk1_lt, hnot⟩
      have hle := Finset.le_max' S (k + 1) hk1_mem
      omega
  let x₁ : Fin k → ℕ := fun j ↦ x ⟨j.1, by omega⟩
  have hmono₁ : StrictMono x₁ := fun i j hij ↦ hmono (Fin.mk_lt_mk.mpr hij)
  have hx₁ : ∀ j : Fin k, 1 < x₁ j := fun j ↦ hx ⟨j.1, by omega⟩
  let y₁ : ℝ := (x ⟨k, hk_lt⟩ : ℝ)
  have hy₁1 : 1 < y₁ := Nat.one_lt_cast.mpr (hx ⟨k, hk_lt⟩)
  have hy₁_gt : ∀ j : Fin k, (x₁ j : ℝ) < y₁ := fun j ↦
    Nat.cast_lt.mpr (hmono (Fin.mk_lt_mk.mpr j.isLt))
  have hlo₁ : prefixProd x₁ k le_rfl * (1 - 1 / y₁) ≤ (a : ℝ) / ((a + 1 : ℕ) : ℝ) := by
    change prefixProd x k (by omega) * (1 - 1 / (x ⟨k, hk_lt⟩ : ℝ)) ≤ _
    rw [← prefixProd_succ x k hk_le_s]
    exact hk_lo
  have hih₁ := ihB hk_lt hk_ge1 hmono₁ hx₁ hy₁1 hy₁_gt ha (by omega : 1 ≤ a + 1)
    (by simpa [x₁] using hx0) hlo₁ hk_hi
  have ha1_ne : a = 1 → 2 ≤ k := by
    rintro rfl
    by_contra hk_lt2
    have hk1 : k = 1 := by omega
    let x₁' : Fin 1 → ℕ := fun j ↦ x ⟨j.1, by omega⟩
    have hx₁' : ∀ j : Fin 1, 1 < x₁' j := fun j ↦ hx ⟨j.1, by omega⟩
    have hy₁'_gt : ∀ j : Fin 1, (x₁' j : ℝ) < y₁ := fun j ↦
      Nat.cast_lt.mpr (hmono (Fin.mk_lt_mk.mpr (by omega)))
    have hlo₁' : prefixProd x₁' 1 le_rfl * (1 - 1 / y₁) ≤ (1 : ℝ) / (2 : ℕ) := by
      have hpeq : prefixProd x₁' 1 le_rfl = prefixProd x 1 (by omega) := rfl
      rw [hpeq]
      change prefixProd x 1 (by omega) * (1 - 1 / (x ⟨k, hk_lt⟩ : ℝ)) ≤ _
      have heq1 : prefixProd x 1 (by omega) = prefixProd x k (by omega) := by
        congr 1; exact hk1.symm
      rw [heq1, ← prefixProd_succ x k hk_le_s]
      simpa using hk_lo
    have hhi₁' : (1 : ℝ) / (2 : ℕ) < prefixProd x₁' 1 le_rfl := by
      have hpeq : prefixProd x₁' 1 le_rfl = prefixProd x k (by omega) := by
        simp only [prefixProd, x₁']
        exact Finset.prod_equiv (Fin.castOrderIso hk1.symm).toEquiv (by simp) (fun _ _ ↦ rfl)
      rw [hpeq]
      simpa using hk_hi
    exact nielsen_s_one_a_one_vacuous hx₁' hy₁'_gt (by omega : 1 ≤ 2)
      (by simpa [x₁'] using hx0) hlo₁' hhi₁'
  let a₂ := a * denProd x (k + 1) hk_le_s
  let b₂ := b * numProd x (k + 1) hk_le_s
  have ha₂_real : (a₂ : ℝ) ≤ partBFactor a k * ((a : ℝ) + 1) ^ (2 ^ (k + 1)) := by
    have hcast : ((a₂ : ℕ) : ℝ) = (a : ℝ) * (∏ j : Fin k, (x₁ j : ℝ)) * y₁ := by
      dsimp [a₂, y₁]
      rw [denProd_succ x k hk_le_s]
      simp only [denProd, x₁, Nat.cast_mul, Nat.cast_prod]
      ring
    rwa [hcast]
  have ha₂ : 1 ≤ a₂ := Nat.mul_pos ha (denProd_pos hx (k + 1) hk_le_s)
  have hb₂ : 1 ≤ b₂ := Nat.mul_pos hb (numProd_pos hx (k + 1) hk_le_s)
  let t := s - (k + 1)
  have ht_lt : t < s := by omega
  let x₂ : Fin t → ℕ := fun j ↦ x ⟨(k + 1) + j.1, by omega⟩
  have hmono₂ : StrictMono x₂ := fun i j hij ↦ hmono (Fin.mk_lt_mk.mpr (by omega))
  have hx₂ : ∀ j : Fin t, 1 < x₂ j := fun j ↦ hx ⟨(k + 1) + j.1, by omega⟩
  have hy₂_gt : ∀ j : Fin t, (x₂ j : ℝ) < y := fun j ↦ hy_gt ⟨(k + 1) + j.1, by omega⟩
  have hP_k1_pos : 0 < prefixProd x (k + 1) hk_le_s := prefixProd_pos hx (k + 1) hk_le_s
  have ha₂b₂_eq : (a₂ : ℝ) / (b₂ : ℝ) =
      ((a : ℝ) / (b : ℝ)) / prefixProd x (k + 1) hk_le_s := by
    rw [prefixProd_eq_div hx (k + 1) hk_le_s]
    dsimp [a₂, b₂]
    push_cast
    rw [div_div_eq_mul_div]
    ring
  have hsplit_s : prefixProd x s le_rfl =
      prefixProd x (k + 1) hk_le_s * prefixProd x₂ t le_rfl := by
    have hkt : (k + 1) + t = s := by omega
    have h1 := prefixProd_add x (k + 1) t (by omega)
    have h2 : prefixProd x ((k + 1) + t) (by omega) = prefixProd x s le_rfl := by congr 1
    rw [← h2]
    exact h1
  have hlo₂ : prefixProd x₂ t le_rfl * (1 - 1 / y) ≤ (a₂ : ℝ) / (b₂ : ℝ) := by
    rw [ha₂b₂_eq, le_div_iff₀ hP_k1_pos, mul_comm, ← mul_assoc, ← hsplit_s]
    exact hlo
  have hhi₂ : (a₂ : ℝ) / (b₂ : ℝ) < prefixProd x₂ t le_rfl := by
    rw [ha₂b₂_eq, div_lt_iff₀ hP_k1_pos, mul_comm, ← hsplit_s]
    exact hhi
  have hih₂ := ihA ht_lt hmono₂ hx₂ hy1 hy₂_gt ha₂ hb₂ hlo₂ hhi₂
  have hden_split : (a : ℝ) * (∏ j : Fin s, (x j : ℝ)) * y =
      (a₂ : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y := by
    have h1 := denProd_add x (k + 1) t (by omega)
    have h2 : denProd x ((k + 1) + t) (by omega) = ∏ j : Fin s, x j := by
      have hkt : (k + 1) + t = s := by omega
      simp only [denProd]
      exact Finset.prod_equiv (Fin.castOrderIso hkt).toEquiv (by simp) (fun _ _ ↦ rfl)
    rw [h2] at h1
    have h1r := congrArg (Nat.cast : ℕ → ℝ) h1
    simp only [Nat.cast_mul, Nat.cast_prod] at h1r
    dsimp [a₂, x₂]
    rw [h1r, Nat.cast_mul]
    ring
  have hpow_split : ((a : ℝ) + 1) ^ (2 ^ (s + 1)) =
      (((a : ℝ) + 1) ^ (2 ^ (k + 1))) ^ (2 ^ (t + 1)) := by
    rw [← pow_mul]
    congr 1
    rw [← pow_add]
    congr 1
    omega
  rw [hden_split]
  rcases eq_or_ne t 0 with ht0 | ht_ne0
  · have h2t : 2 ^ (t + 1) = 2 := by rw [ht0]; norm_num
    have h_a2_le : (a₂ : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y ≤
        (a₂ : ℝ) * ((a₂ : ℝ) + 1) := by
      have heq_sub : (((a₂ + 1) ^ (2 ^ (t + 1)) - (a₂ + 1) ^ (2 ^ t) : ℕ) : ℝ) =
          (a₂ : ℝ) * ((a₂ : ℝ) + 1) := by
        rw [ht0, real_cast_pow_sub_pow_eq (a₂ + 1) (2 ^ 1) (2 ^ 0) (by omega) (by omega)]
        norm_num
        ring
      exact hih₂.trans_eq heq_sub
    refine h_a2_le.trans ?_
    rw [hpow_split, h2t]
    exact partB_t0_step ha hk_ge1 (by omega : 2 ≤ s) ha1_ne ha₂_real
  · have ht1 : 1 ≤ t := by omega
    have hpow_le_main : (a₂ : ℝ) * (∏ j : Fin t, (x₂ j : ℝ)) * y ≤
        ((a₂ : ℝ) + 1) ^ (2 ^ (t + 1)) := by
      have hcast_le : (((a₂ + 1) ^ (2 ^ (t + 1)) - (a₂ + 1) ^ (2 ^ t) : ℕ) : ℝ) ≤
          ((a₂ : ℝ) + 1) ^ (2 ^ (t + 1)) := by
        rw [real_cast_pow_sub_pow_eq (a₂ + 1) (2 ^ (t + 1)) (2 ^ t) (by omega)
          (two_pow_le_two_pow_succ t)]
        have hp : (0 : ℝ) ≤ ((a₂ : ℝ) + 1) ^ (2 ^ t) := by positivity
        push_cast
        linarith
      exact hih₂.trans hcast_le
    refine hpow_le_main.trans ?_
    rw [hpow_split]
    exact partB_tpos_step ha hk_ge1 ht1 (by omega : 2 ≤ s) ha1_ne ha₂_real


end NielsenInternal

end Papers.arxiv_2206_10355

end
