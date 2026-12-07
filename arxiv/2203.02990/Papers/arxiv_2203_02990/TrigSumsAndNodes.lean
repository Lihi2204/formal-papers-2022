module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghua Dai, Zipu Yan, Xuechuan Wang,
   Xiaokui Yue, Satya N. Atluri, "Collocation-based harmonic balance framework for highly
   accurate periodic solution of nonlinear dynamical system", arXiv:2203.02990v2,
   https://arxiv.org/abs/2203.02990v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Trigonometric Sums and Collocation Nodes (`arxiv-2203.02990`)

Uniform collocation angles $\theta_n = \frac{2\pi n}{M}$, temporal collocation nodes
$t_n = \frac{\theta_n}{\omega}$, exact discrete root-of-unity sine and cosine sums,
product-to-sum discrete orthogonality identities (with arbitrary integer and natural-number
harmonic frequencies, including $2/M$-normalized and non-aliasing specializations), and
one-based indexing equivalence for $2\pi$-periodic functions.

## Main declarations

* `HarmonicBalance.collocationAngle`, `HarmonicBalance.collocationAngle_def`,
  `HarmonicBalance.collocationAngle_apply`, `HarmonicBalance.collocationAngle_zero`,
  `HarmonicBalance.collocationAngle_nonneg`, `HarmonicBalance.collocationAngle_lt_two_pi`:
  the $M$ uniform collocation angles on $[0, 2\pi)$.
* `HarmonicBalance.collocationNode`, `HarmonicBalance.collocationNode_def`,
  `HarmonicBalance.collocationNode_apply`, `HarmonicBalance.collocationNode_zero`,
  `HarmonicBalance.omega_mul_collocationNode`, `HarmonicBalance.collocationNode_nonneg`,
  `HarmonicBalance.collocationNode_lt_period`,
  `HarmonicBalance.int_mul_omega_mul_collocationNode`,
  `HarmonicBalance.nat_mul_omega_mul_collocationNode`:
  temporal collocation nodes $t_n = 2\pi n / (M\omega)$ over one period $[0, 2\pi/\omega)$.
* `HarmonicBalance.sum_sin_int_mul_collocationAngle`,
  `HarmonicBalance.sum_cos_int_mul_collocationAngle`,
  `HarmonicBalance.sum_sin_nat_mul_collocationAngle`,
  `HarmonicBalance.sum_cos_nat_mul_collocationAngle`,
  `HarmonicBalance.one_div_mul_sum_cos_int_collocationAngle`,
  `HarmonicBalance.one_div_mul_sum_cos_nat_collocationAngle`,
  `HarmonicBalance.one_div_mul_sum_cos_nat_collocationAngle_of_lt`:
  exact discrete root-of-unity sine and cosine sums.
* `HarmonicBalance.sum_cos_mul_cos_collocationAngle`,
  `HarmonicBalance.sum_sin_mul_sin_collocationAngle`,
  `HarmonicBalance.sum_sin_mul_cos_collocationAngle`,
  `HarmonicBalance.two_div_mul_sum_cos_mul_cos`,
  `HarmonicBalance.two_div_mul_sum_sin_mul_sin`,
  `HarmonicBalance.two_div_mul_sum_sin_mul_cos`:
  product-to-sum discrete orthogonality and $2/M$-normalized forms over $\mathbb{Z}$.
* `HarmonicBalance.sum_cos_mul_cos_nat_collocationAngle`,
  `HarmonicBalance.sum_sin_mul_sin_nat_collocationAngle`,
  `HarmonicBalance.sum_sin_mul_cos_nat_collocationAngle`,
  `HarmonicBalance.two_div_mul_sum_cos_mul_cos_nat`,
  `HarmonicBalance.two_div_mul_sum_sin_mul_sin_nat`,
  `HarmonicBalance.two_div_mul_sum_sin_mul_cos_nat`,
  `HarmonicBalance.two_div_mul_sum_cos_mul_cos_nat_of_add_lt`,
  `HarmonicBalance.two_div_mul_sum_sin_mul_sin_nat_of_add_lt`:
  natural-number frequency specializations and non-aliasing Kronecker delta forms.
* `HarmonicBalance.sum_sin_int_mul_omega_collocationNode`,
  `HarmonicBalance.sum_cos_int_mul_omega_collocationNode`,
  `HarmonicBalance.two_div_mul_sum_cos_mul_cos_node`,
  `HarmonicBalance.two_div_mul_sum_sin_mul_sin_node`,
  `HarmonicBalance.two_div_mul_sum_sin_mul_cos_node`:
  orthogonality identities stated directly in terms of `collocationNode`.
* `HarmonicBalance.sum_collocationAngle_add_one_eq`,
  `HarmonicBalance.sum_collocationNode_add_one_eq`:
  equivalence between $1$-based and $0$-based uniform collocation sums for periodic functions.

## Source correspondence

* Source: `arXiv:2203.02990v2`, Section 2.2 (Eq. (6)), Section 2.4 (Theorem 2, Table 1, and
  items 1–6 for the entries of the aliasing matrix $\mathbf{E}_{\mathrm{A}}$).
-/

@[expose] public section

namespace Papers.arxiv_2203_02990.HarmonicBalance

/-! ### Uniform collocation angles -/

section CollocationAngle

/-- The $n$-th uniform collocation angle $\frac{2\pi n}{M} \in [0, 2\pi)$ for $M$ collocation
points and index $n \in \mathrm{Fin}\,M$. -/
noncomputable def collocationAngle (M : ℕ) (n : Fin M) : ℝ :=
  2 * Real.pi * (n : ℝ) / M

/-- Definitional equation for `collocationAngle` as a function on `Fin M`. -/
theorem collocationAngle_def (M : ℕ) :
    collocationAngle M = fun n : Fin M ↦ 2 * Real.pi * (n : ℝ) / M := rfl

/-- Pointwise evaluation formula for `collocationAngle`. -/
@[simp, grind =]
theorem collocationAngle_apply (M : ℕ) (n : Fin M) :
    collocationAngle M n = 2 * Real.pi * (n : ℝ) / M := rfl

/-- When `M` is nonzero, the initial collocation angle at index `0` is `0`. -/
theorem collocationAngle_zero (M : ℕ) [NeZero M] : collocationAngle M 0 = 0 := by
  simp

/-- Every collocation angle is nonnegative. -/
theorem collocationAngle_nonneg (M : ℕ) (n : Fin M) : 0 ≤ collocationAngle M n := by
  rw [collocationAngle_apply]
  positivity

/-- Every collocation angle is strictly less than $2\pi$. -/
theorem collocationAngle_lt_two_pi (M : ℕ) (n : Fin M) :
    collocationAngle M n < 2 * Real.pi := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt n.isLt)
  have hn : (n : ℝ) < (M : ℝ) := Nat.cast_lt.mpr n.isLt
  rw [collocationAngle_apply, div_lt_iff₀ hM]
  exact mul_lt_mul_of_pos_left hn Real.two_pi_pos

end CollocationAngle

/-! ### Temporal collocation nodes -/

section CollocationNode

/-- The $n$-th uniform temporal collocation node $\frac{2\pi n}{M\omega}$ associated with
angular frequency $\omega$ and $M$ collocation points. -/
noncomputable def collocationNode (ω : ℝ) (M : ℕ) (n : Fin M) : ℝ :=
  collocationAngle M n / ω

/-- Definitional equation for `collocationNode` as a function on `Fin M`. -/
theorem collocationNode_def (ω : ℝ) (M : ℕ) :
    collocationNode ω M = fun n : Fin M ↦ collocationAngle M n / ω := rfl

/-- Pointwise evaluation formula for `collocationNode`. -/
@[simp, grind =]
theorem collocationNode_apply (ω : ℝ) (M : ℕ) (n : Fin M) :
    collocationNode ω M n = collocationAngle M n / ω := rfl

/-- When `M` is nonzero, the initial temporal collocation node at index `0` is `0`. -/
theorem collocationNode_zero (ω : ℝ) (M : ℕ) [NeZero M] : collocationNode ω M 0 = 0 := by
  simp

/-- Multiplying a temporal collocation node by a nonzero angular frequency `ω` recovers the
corresponding collocation angle. -/
theorem omega_mul_collocationNode {ω : ℝ} (hω : ω ≠ 0) (M : ℕ) (n : Fin M) :
    ω * collocationNode ω M n = collocationAngle M n := by
  rw [collocationNode_apply, mul_div_cancel₀ _ hω]

/-- For a positive angular frequency `ω`, every temporal collocation node is nonnegative. -/
theorem collocationNode_nonneg {ω : ℝ} (hω : 0 < ω) (M : ℕ) (n : Fin M) :
    0 ≤ collocationNode ω M n := by
  rw [collocationNode_apply]
  exact div_nonneg (collocationAngle_nonneg M n) hω.le

/-- For a positive angular frequency `ω`, every temporal collocation node lies strictly below
the period $2\pi / \omega$. -/
theorem collocationNode_lt_period {ω : ℝ} (hω : 0 < ω) (M : ℕ) (n : Fin M) :
    collocationNode ω M n < 2 * Real.pi / ω := by
  rw [collocationNode_apply]
  exact div_lt_div_of_pos_right (collocationAngle_lt_two_pi M n) hω

/-- Simplifies integer-harmonic temporal arguments `(m : ℝ) * ω * collocationNode ω M n` to
`(m : ℝ) * collocationAngle M n` when `ω ≠ 0`. -/
theorem int_mul_omega_mul_collocationNode {ω : ℝ} (hω : ω ≠ 0) (M : ℕ) (m : ℤ) (n : Fin M) :
    (m : ℝ) * ω * collocationNode ω M n = (m : ℝ) * collocationAngle M n := by
  rw [mul_assoc, omega_mul_collocationNode hω]

/-- Simplifies natural-number-harmonic temporal arguments `(k : ℝ) * ω * collocationNode ω M n`
to `(k : ℝ) * collocationAngle M n` when `ω ≠ 0`. -/
theorem nat_mul_omega_mul_collocationNode {ω : ℝ} (hω : ω ≠ 0) (M k : ℕ) (n : Fin M) :
    (k : ℝ) * ω * collocationNode ω M n = (k : ℝ) * collocationAngle M n := by
  rw [mul_assoc, omega_mul_collocationNode hω]

end CollocationNode

/-! ### Exact discrete root-of-unity trigonometric sums -/

section SingleTrigSums

private lemma int_mul_collocationAngle_of_eq_mul {M : ℕ} (hM : 1 ≤ M) (k : ℤ) (n : Fin M) :
    (((M : ℤ) * k : ℤ) : ℝ) * collocationAngle M n =
      ((k * (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [collocationAngle_apply]
  push_cast
  field_simp [hM0]

private lemma stepAngle_ne_int_mul_two_pi {M : ℕ} (hM : 1 ≤ M) {m : ℤ}
    (hm : ¬ (M : ℤ) ∣ m) :
    ∀ k : ℤ, (m : ℝ) * (2 * Real.pi / (M : ℝ)) ≠ k * (2 * Real.pi) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro k hk
  apply hm
  have h1 : (m : ℝ) * (2 * Real.pi) = ((k : ℝ) * (M : ℝ)) * (2 * Real.pi) := by
    have h2 : (m : ℝ) * (2 * Real.pi * (M : ℝ)⁻¹) = (k : ℝ) * (2 * Real.pi) := by
      simpa [div_eq_mul_inv] using hk
    calc (m : ℝ) * (2 * Real.pi)
      _ = (m : ℝ) * (2 * Real.pi * ((M : ℝ)⁻¹ * (M : ℝ))) := by
          rw [inv_mul_cancel₀ hM0, mul_one]
      _ = ((m : ℝ) * (2 * Real.pi * (M : ℝ)⁻¹)) * (M : ℝ) := by ring
      _ = ((k : ℝ) * (2 * Real.pi)) * (M : ℝ) := by rw [h2]
      _ = ((k : ℝ) * (M : ℝ)) * (2 * Real.pi) := by ring
  have h_real : (m : ℝ) = ((k * (M : ℤ) : ℤ) : ℝ) := by
    push_cast
    exact mul_right_cancel₀ Real.two_pi_pos.ne' h1
  exact ⟨k, by rw [Int.cast_injective h_real, mul_comm]⟩

private lemma fin_sum_eq_range_step {M : ℕ} (m : ℤ) (g : ℝ → ℝ) :
    ∑ n : Fin M, g ((m : ℝ) * collocationAngle M n) =
      ∑ i ∈ Finset.range M, g (((m : ℝ) * (2 * Real.pi / (M : ℝ))) * (i : ℝ) + 0) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ g (((m : ℝ) * (2 * Real.pi / (M : ℝ))) * (i : ℝ) + 0)) M]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [collocationAngle_apply]
  congr 1
  ring

private lemma mul_stepAngle_div_two {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    (M : ℝ) * ((m : ℝ) * (2 * Real.pi / (M : ℝ))) / 2 = (m : ℝ) * Real.pi := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hM0]

/-- The sum of $\sin(m \theta_n)$ over all $M$ uniform collocation angles vanishes for every
integer frequency $m \in \mathbb{Z}$ and every $M \in \mathbb{N}$. -/
theorem sum_sin_int_mul_collocationAngle (M : ℕ) (m : ℤ) :
    ∑ n : Fin M, Real.sin ((m : ℝ) * collocationAngle M n) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp
  · have hM : 1 ≤ M := hM_pos
    by_cases hm : (M : ℤ) ∣ m
    · obtain ⟨k, rfl⟩ := hm
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [int_mul_collocationAngle_of_eq_mul hM k n]
      simpa using Real.sin_add_int_mul_two_pi 0 (k * (n : ℤ))
    · rw [fin_sum_eq_range_step m Real.sin,
        Real.sum_sin M (stepAngle_ne_int_mul_two_pi hM hm) 0,
        mul_stepAngle_div_two hM m, Real.sin_int_mul_pi m, zero_mul, zero_div]

/-- For $M \ge 1$ and $m \in \mathbb{Z}$, the sum of $\cos(m \theta_n)$ over all $M$ uniform
collocation angles equals $M$ if $M \mid m$ and $0$ otherwise. -/
theorem sum_cos_int_mul_collocationAngle {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    ∑ n : Fin M, Real.cos ((m : ℝ) * collocationAngle M n) =
      if (M : ℤ) ∣ m then (M : ℝ) else 0 := by
  by_cases hm : (M : ℤ) ∣ m
  · simp only [hm, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hm
    have h_term : ∀ n : Fin M,
        Real.cos ((((M : ℤ) * k : ℤ) : ℝ) * collocationAngle M n) = 1 := fun n ↦ by
      rw [int_mul_collocationAngle_of_eq_mul hM k n]
      simpa using Real.cos_add_int_mul_two_pi 0 (k * (n : ℤ))
    simp_rw [h_term]
    simp
  · simp only [hm, ↓reduceIte]
    rw [fin_sum_eq_range_step m Real.cos,
      Real.sum_cos M (stepAngle_ne_int_mul_two_pi hM hm) 0,
      mul_stepAngle_div_two hM m, Real.sin_int_mul_pi m, zero_mul, zero_div]

/-- Natural-number frequency specialization of `sum_sin_int_mul_collocationAngle`. -/
theorem sum_sin_nat_mul_collocationAngle (M k : ℕ) :
    ∑ n : Fin M, Real.sin ((k : ℝ) * collocationAngle M n) = 0 := by
  simpa using sum_sin_int_mul_collocationAngle M (k : ℤ)

/-- Natural-number frequency specialization of `sum_cos_int_mul_collocationAngle`. -/
theorem sum_cos_nat_mul_collocationAngle {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∑ n : Fin M, Real.cos ((k : ℝ) * collocationAngle M n) =
      if M ∣ k then (M : ℝ) else 0 := by
  have h := sum_cos_int_mul_collocationAngle hM (k : ℤ)
  simpa [Int.natCast_dvd_natCast] using h

/-- Normalized $1/M$ cosine sum over collocation angles for an integer frequency $m$. -/
theorem one_div_mul_sum_cos_int_collocationAngle {M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    (1 / (M : ℝ)) * ∑ n : Fin M, Real.cos ((m : ℝ) * collocationAngle M n) =
      if (M : ℤ) ∣ m then (1 : ℝ) else 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_cos_int_mul_collocationAngle hM m]
  split_ifs <;> simp [hM0]

/-- Normalized $1/M$ cosine sum over collocation angles for a natural-number frequency $k$. -/
theorem one_div_mul_sum_cos_nat_collocationAngle {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    (1 / (M : ℝ)) * ∑ n : Fin M, Real.cos ((k : ℝ) * collocationAngle M n) =
      if M ∣ k then (1 : ℝ) else 0 := by
  have h := one_div_mul_sum_cos_int_collocationAngle hM (k : ℤ)
  simpa [Int.natCast_dvd_natCast] using h

/-- When $k < M$ and $M \ge 1$, the normalized $1/M$ cosine sum picks out $k = 0$. -/
theorem one_div_mul_sum_cos_nat_collocationAngle_of_lt {M k : ℕ} (hM : 1 ≤ M) (hk : k < M) :
    (1 / (M : ℝ)) * ∑ n : Fin M, Real.cos ((k : ℝ) * collocationAngle M n) =
      if k = 0 then (1 : ℝ) else 0 := by
  rw [one_div_mul_sum_cos_nat_collocationAngle hM k]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hndvd : ¬ M ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hk
    simp [hndvd, hk_pos.ne']

end SingleTrigSums

/-! ### Product-to-sum discrete orthogonality -/

section ProductOrthogonality

private lemma two_div_mul_cancel_half {M : ℕ} (hM : 1 ≤ M) (p q : Prop) [Decidable p]
    [Decidable q] :
    (2 / (M : ℝ)) *
      (((if p then (M : ℝ) else 0) + (if q then (M : ℝ) else 0)) / 2) =
      (if p then (1 : ℝ) else 0) + (if q then (1 : ℝ) else 0) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs <;> field_simp [hM0] <;> ring

private lemma two_div_mul_cancel_half_sub {M : ℕ} (hM : 1 ≤ M) (p q : Prop) [Decidable p]
    [Decidable q] :
    (2 / (M : ℝ)) *
      (((if p then (M : ℝ) else 0) - (if q then (M : ℝ) else 0)) / 2) =
      (if p then (1 : ℝ) else 0) - (if q then (1 : ℝ) else 0) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs <;> field_simp [hM0] <;> ring

private lemma nat_dvd_sub_iff_eq_of_add_lt {M j k : ℕ} (hjk : j + k < M) :
    (M : ℤ) ∣ ((j : ℤ) - (k : ℤ)) ↔ j = k := by
  constructor
  · intro hdvd
    by_contra hne
    have hpos : 0 < Int.natAbs ((j : ℤ) - (k : ℤ)) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (by omega))
    have hlt : Int.natAbs ((j : ℤ) - (k : ℤ)) < M := by omega
    have hdvd_nat : M ∣ Int.natAbs ((j : ℤ) - (k : ℤ)) := Int.ofNat_dvd_left.mp hdvd
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd_nat
  · rintro rfl
    simp

private lemma int_sub_mul_collocationAngle (a b : ℤ) (M : ℕ) (n : Fin M) :
    (a : ℝ) * collocationAngle M n - (b : ℝ) * collocationAngle M n =
      ((a - b : ℤ) : ℝ) * collocationAngle M n := by
  push_cast
  ring

private lemma int_add_mul_collocationAngle (a b : ℤ) (M : ℕ) (n : Fin M) :
    (a : ℝ) * collocationAngle M n + (b : ℝ) * collocationAngle M n =
      ((a + b : ℤ) : ℝ) * collocationAngle M n := by
  push_cast
  ring

/-- Product-to-sum discrete cosine-cosine orthogonality over all $M \ge 1$ collocation angles
for arbitrary integer frequencies $a, b \in \mathbb{Z}$. -/
theorem sum_cos_mul_cos_collocationAngle {M : ℕ} (hM : 1 ≤ M) (a b : ℤ) :
    ∑ n : Fin M,
        Real.cos ((a : ℝ) * collocationAngle M n) *
          Real.cos ((b : ℝ) * collocationAngle M n) =
      ((if (M : ℤ) ∣ (a - b) then (M : ℝ) else 0) +
        (if (M : ℤ) ∣ (a + b) then (M : ℝ) else 0)) / 2 := by
  have h_pt : ∀ n : Fin M,
      Real.cos ((a : ℝ) * collocationAngle M n) *
          Real.cos ((b : ℝ) * collocationAngle M n) =
        (Real.cos (((a - b : ℤ) : ℝ) * collocationAngle M n) +
          Real.cos (((a + b : ℤ) : ℝ) * collocationAngle M n)) / 2 := fun n ↦ by
    have h := Real.two_mul_cos_mul_cos ((a : ℝ) * collocationAngle M n)
      ((b : ℝ) * collocationAngle M n)
    rw [int_sub_mul_collocationAngle, int_add_mul_collocationAngle] at h
    linarith
  simp_rw [h_pt, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_cos_int_mul_collocationAngle hM]

/-- Product-to-sum discrete sine-sine orthogonality over all $M \ge 1$ collocation angles
for arbitrary integer frequencies $a, b \in \mathbb{Z}$. -/
theorem sum_sin_mul_sin_collocationAngle {M : ℕ} (hM : 1 ≤ M) (a b : ℤ) :
    ∑ n : Fin M,
        Real.sin ((a : ℝ) * collocationAngle M n) *
          Real.sin ((b : ℝ) * collocationAngle M n) =
      ((if (M : ℤ) ∣ (a - b) then (M : ℝ) else 0) -
        (if (M : ℤ) ∣ (a + b) then (M : ℝ) else 0)) / 2 := by
  have h_pt : ∀ n : Fin M,
      Real.sin ((a : ℝ) * collocationAngle M n) *
          Real.sin ((b : ℝ) * collocationAngle M n) =
        (Real.cos (((a - b : ℤ) : ℝ) * collocationAngle M n) -
          Real.cos (((a + b : ℤ) : ℝ) * collocationAngle M n)) / 2 := fun n ↦ by
    have h := Real.two_mul_sin_mul_sin ((a : ℝ) * collocationAngle M n)
      ((b : ℝ) * collocationAngle M n)
    rw [int_sub_mul_collocationAngle, int_add_mul_collocationAngle] at h
    linarith
  simp_rw [h_pt, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_cos_int_mul_collocationAngle hM]

/-- Product-to-sum discrete sine-cosine orthogonality over all $M$ collocation angles for
arbitrary integer frequencies $a, b \in \mathbb{Z}$. -/
theorem sum_sin_mul_cos_collocationAngle (M : ℕ) (a b : ℤ) :
    ∑ n : Fin M,
        Real.sin ((a : ℝ) * collocationAngle M n) *
          Real.cos ((b : ℝ) * collocationAngle M n) = 0 := by
  have h_pt : ∀ n : Fin M,
      Real.sin ((a : ℝ) * collocationAngle M n) *
          Real.cos ((b : ℝ) * collocationAngle M n) =
        (Real.sin (((a - b : ℤ) : ℝ) * collocationAngle M n) +
          Real.sin (((a + b : ℤ) : ℝ) * collocationAngle M n)) / 2 := fun n ↦ by
    have h := Real.two_mul_sin_mul_cos ((a : ℝ) * collocationAngle M n)
      ((b : ℝ) * collocationAngle M n)
    rw [int_sub_mul_collocationAngle, int_add_mul_collocationAngle] at h
    linarith
  simp_rw [h_pt, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_sin_int_mul_collocationAngle]
  norm_num

/-- Normalized $2/M$ discrete cosine-cosine orthogonality for integer frequencies $a, b$. -/
theorem two_div_mul_sum_cos_mul_cos {M : ℕ} (hM : 1 ≤ M) (a b : ℤ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.cos ((a : ℝ) * collocationAngle M n) *
            Real.cos ((b : ℝ) * collocationAngle M n) =
      (if (M : ℤ) ∣ (a - b) then (1 : ℝ) else 0) +
        (if (M : ℤ) ∣ (a + b) then (1 : ℝ) else 0) := by
  rw [sum_cos_mul_cos_collocationAngle hM a b]
  exact two_div_mul_cancel_half hM _ _

/-- Normalized $2/M$ discrete sine-sine orthogonality for integer frequencies $a, b$. -/
theorem two_div_mul_sum_sin_mul_sin {M : ℕ} (hM : 1 ≤ M) (a b : ℤ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.sin ((a : ℝ) * collocationAngle M n) *
            Real.sin ((b : ℝ) * collocationAngle M n) =
      (if (M : ℤ) ∣ (a - b) then (1 : ℝ) else 0) -
        (if (M : ℤ) ∣ (a + b) then (1 : ℝ) else 0) := by
  rw [sum_sin_mul_sin_collocationAngle hM a b]
  exact two_div_mul_cancel_half_sub hM _ _

/-- Normalized $2/M$ discrete sine-cosine orthogonality for integer frequencies $a, b$. -/
theorem two_div_mul_sum_sin_mul_cos (M : ℕ) (a b : ℤ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.sin ((a : ℝ) * collocationAngle M n) *
            Real.cos ((b : ℝ) * collocationAngle M n) = 0 := by
  rw [sum_sin_mul_cos_collocationAngle M a b, mul_zero]

/-- Natural-number frequency specialization of `sum_cos_mul_cos_collocationAngle`. -/
theorem sum_cos_mul_cos_nat_collocationAngle {M : ℕ} (hM : 1 ≤ M) (j k : ℕ) :
    ∑ n : Fin M,
        Real.cos ((j : ℝ) * collocationAngle M n) *
          Real.cos ((k : ℝ) * collocationAngle M n) =
      ((if (M : ℤ) ∣ ((j : ℤ) - k) then (M : ℝ) else 0) +
        (if M ∣ (j + k) then (M : ℝ) else 0)) / 2 := by
  have h := sum_cos_mul_cos_collocationAngle hM (j : ℤ) (k : ℤ)
  have hd : ((M : ℤ) ∣ (j : ℤ) + (k : ℤ)) ↔ M ∣ (j + k) := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
  simpa only [Int.cast_natCast, hd] using h

/-- Natural-number frequency specialization of `sum_sin_mul_sin_collocationAngle`. -/
theorem sum_sin_mul_sin_nat_collocationAngle {M : ℕ} (hM : 1 ≤ M) (j k : ℕ) :
    ∑ n : Fin M,
        Real.sin ((j : ℝ) * collocationAngle M n) *
          Real.sin ((k : ℝ) * collocationAngle M n) =
      ((if (M : ℤ) ∣ ((j : ℤ) - k) then (M : ℝ) else 0) -
        (if M ∣ (j + k) then (M : ℝ) else 0)) / 2 := by
  have h := sum_sin_mul_sin_collocationAngle hM (j : ℤ) (k : ℤ)
  have hd : ((M : ℤ) ∣ (j : ℤ) + (k : ℤ)) ↔ M ∣ (j + k) := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
  simpa only [Int.cast_natCast, hd] using h

/-- Natural-number frequency specialization of `sum_sin_mul_cos_collocationAngle`. -/
theorem sum_sin_mul_cos_nat_collocationAngle (M j k : ℕ) :
    ∑ n : Fin M,
        Real.sin ((j : ℝ) * collocationAngle M n) *
          Real.cos ((k : ℝ) * collocationAngle M n) = 0 := by
  simpa using sum_sin_mul_cos_collocationAngle M (j : ℤ) (k : ℤ)

/-- Normalized $2/M$ cosine-cosine orthogonality for natural-number frequencies $j, k$. -/
theorem two_div_mul_sum_cos_mul_cos_nat {M : ℕ} (hM : 1 ≤ M) (j k : ℕ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.cos ((j : ℝ) * collocationAngle M n) *
            Real.cos ((k : ℝ) * collocationAngle M n) =
      (if (M : ℤ) ∣ ((j : ℤ) - k) then (1 : ℝ) else 0) +
        (if M ∣ (j + k) then (1 : ℝ) else 0) := by
  have h := two_div_mul_sum_cos_mul_cos hM (j : ℤ) (k : ℤ)
  have hd : ((M : ℤ) ∣ (j : ℤ) + (k : ℤ)) ↔ M ∣ (j + k) := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
  simpa only [Int.cast_natCast, hd] using h

/-- Normalized $2/M$ sine-sine orthogonality for natural-number frequencies $j, k$. -/
theorem two_div_mul_sum_sin_mul_sin_nat {M : ℕ} (hM : 1 ≤ M) (j k : ℕ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.sin ((j : ℝ) * collocationAngle M n) *
            Real.sin ((k : ℝ) * collocationAngle M n) =
      (if (M : ℤ) ∣ ((j : ℤ) - k) then (1 : ℝ) else 0) -
        (if M ∣ (j + k) then (1 : ℝ) else 0) := by
  have h := two_div_mul_sum_sin_mul_sin hM (j : ℤ) (k : ℤ)
  have hd : ((M : ℤ) ∣ (j : ℤ) + (k : ℤ)) ↔ M ∣ (j + k) := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
  simpa only [Int.cast_natCast, hd] using h

/-- Normalized $2/M$ sine-cosine orthogonality for natural-number frequencies $j, k$. -/
theorem two_div_mul_sum_sin_mul_cos_nat (M j k : ℕ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.sin ((j : ℝ) * collocationAngle M n) *
            Real.cos ((k : ℝ) * collocationAngle M n) = 0 := by
  simpa using two_div_mul_sum_sin_mul_cos M (j : ℤ) (k : ℤ)

/-- Non-aliasing Kronecker delta cosine-cosine orthogonality when $0 < j + k < M$. -/
theorem two_div_mul_sum_cos_mul_cos_nat_of_add_lt {M j k : ℕ} (hpos : 0 < j + k)
    (hjk : j + k < M) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.cos ((j : ℝ) * collocationAngle M n) *
            Real.cos ((k : ℝ) * collocationAngle M n) =
      if j = k then (1 : ℝ) else 0 := by
  have hM : 1 ≤ M := lt_of_le_of_lt (Nat.zero_le _) hjk
  have hndvd : ¬ M ∣ (j + k) := Nat.not_dvd_of_pos_of_lt hpos hjk
  rw [two_div_mul_sum_cos_mul_cos_nat hM j k]
  simp only [nat_dvd_sub_iff_eq_of_add_lt hjk, hndvd, ↓reduceIte, add_zero]

/-- Non-aliasing Kronecker delta sine-sine orthogonality when $0 < j + k < M$. -/
theorem two_div_mul_sum_sin_mul_sin_nat_of_add_lt {M j k : ℕ} (hpos : 0 < j + k)
    (hjk : j + k < M) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.sin ((j : ℝ) * collocationAngle M n) *
            Real.sin ((k : ℝ) * collocationAngle M n) =
      if j = k then (1 : ℝ) else 0 := by
  have hM : 1 ≤ M := lt_of_le_of_lt (Nat.zero_le _) hjk
  have hndvd : ¬ M ∣ (j + k) := Nat.not_dvd_of_pos_of_lt hpos hjk
  rw [two_div_mul_sum_sin_mul_sin_nat hM j k]
  simp only [nat_dvd_sub_iff_eq_of_add_lt hjk, hndvd, ↓reduceIte, sub_zero]

end ProductOrthogonality

/-! ### Collocation-node trigonometric orthogonality -/

section NodeOrthogonality

/-- Temporal-node form of `sum_sin_int_mul_collocationAngle` for nonzero frequency `ω`. -/
theorem sum_sin_int_mul_omega_collocationNode {ω : ℝ} (hω : ω ≠ 0) (M : ℕ) (m : ℤ) :
    ∑ n : Fin M, Real.sin ((m : ℝ) * ω * collocationNode ω M n) = 0 := by
  simp_rw [int_mul_omega_mul_collocationNode hω]
  exact sum_sin_int_mul_collocationAngle M m

/-- Temporal-node form of `sum_cos_int_mul_collocationAngle` for nonzero frequency `ω`. -/
theorem sum_cos_int_mul_omega_collocationNode {ω : ℝ} (hω : ω ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (m : ℤ) :
    ∑ n : Fin M, Real.cos ((m : ℝ) * ω * collocationNode ω M n) =
      if (M : ℤ) ∣ m then (M : ℝ) else 0 := by
  simp_rw [int_mul_omega_mul_collocationNode hω]
  exact sum_cos_int_mul_collocationAngle hM m

/-- Normalized $2/M$ cosine-cosine orthogonality at temporal collocation nodes for `ω ≠ 0`. -/
theorem two_div_mul_sum_cos_mul_cos_node {ω : ℝ} (hω : ω ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a b : ℤ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.cos ((a : ℝ) * ω * collocationNode ω M n) *
            Real.cos ((b : ℝ) * ω * collocationNode ω M n) =
      (if (M : ℤ) ∣ (a - b) then (1 : ℝ) else 0) +
        (if (M : ℤ) ∣ (a + b) then (1 : ℝ) else 0) := by
  simp_rw [int_mul_omega_mul_collocationNode hω]
  exact two_div_mul_sum_cos_mul_cos hM a b

/-- Normalized $2/M$ sine-sine orthogonality at temporal collocation nodes for `ω ≠ 0`. -/
theorem two_div_mul_sum_sin_mul_sin_node {ω : ℝ} (hω : ω ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a b : ℤ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.sin ((a : ℝ) * ω * collocationNode ω M n) *
            Real.sin ((b : ℝ) * ω * collocationNode ω M n) =
      (if (M : ℤ) ∣ (a - b) then (1 : ℝ) else 0) -
        (if (M : ℤ) ∣ (a + b) then (1 : ℝ) else 0) := by
  simp_rw [int_mul_omega_mul_collocationNode hω]
  exact two_div_mul_sum_sin_mul_sin hM a b

/-- Normalized $2/M$ sine-cosine orthogonality at temporal collocation nodes for `ω ≠ 0`. -/
theorem two_div_mul_sum_sin_mul_cos_node {ω : ℝ} (hω : ω ≠ 0) (M : ℕ) (a b : ℤ) :
    (2 / (M : ℝ)) *
        ∑ n : Fin M,
          Real.sin ((a : ℝ) * ω * collocationNode ω M n) *
            Real.cos ((b : ℝ) * ω * collocationNode ω M n) = 0 := by
  simp_rw [int_mul_omega_mul_collocationNode hω]
  exact two_div_mul_sum_sin_mul_cos M a b

end NodeOrthogonality

/-! ### One-based collocation node equivalence -/

section OneBasedEquivalence

/-- For any $2\pi$-periodic function `f`, summing over the $1$-based shifted angles
`2 * Real.pi * ((n : ℝ) + 1) / M` equals summing over the $0$-based `collocationAngle M n`. -/
theorem sum_collocationAngle_add_one_eq {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (M : ℕ) :
    ∑ n : Fin M, f (2 * Real.pi * ((n : ℝ) + 1) / M) =
      ∑ n : Fin M, f (collocationAngle M n) := by
  cases M with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, add_comm]
    have h_last :
        f (2 * Real.pi * (((Fin.last m : Fin (m + 1)) : ℝ) + 1) / (m + 1 : ℕ)) =
          f (collocationAngle (m + 1) 0) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have harg : 2 * Real.pi * (((Fin.last m : Fin (m + 1)) : ℝ) + 1) / (m + 1 : ℕ) =
          0 + 2 * Real.pi := by
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
        field_simp [hm1]
        ring
      rw [harg, hf 0, collocationAngle_zero]
    have h_rest :
        ∑ i : Fin m, f (2 * Real.pi * ((i.castSucc : ℝ) + 1) / (m + 1 : ℕ)) =
          ∑ i : Fin m, f (collocationAngle (m + 1) i.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [collocationAngle_apply]
      simp [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [h_last, h_rest]

/-- For any $(2\pi/\omega)$-periodic function `f`, summing over the $1$-based shifted temporal
nodes `2 * Real.pi * ((n : ℝ) + 1) / (M * ω)` equals summing over `collocationNode ω M n`. -/
theorem sum_collocationNode_add_one_eq {ω : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi / ω)) (M : ℕ) :
    ∑ n : Fin M, f (2 * Real.pi * ((n : ℝ) + 1) / (M * ω)) =
      ∑ n : Fin M, f (collocationNode ω M n) := by
  have hper : Function.Periodic (fun θ ↦ f (θ / ω)) (2 * Real.pi) := fun θ ↦ by
    dsimp only
    rw [add_div, hf (θ / ω)]
  simpa [div_div, collocationNode_apply] using sum_collocationAngle_add_one_eq hper M

end OneBasedEquivalence

end Papers.arxiv_2203_02990.HarmonicBalance

end
