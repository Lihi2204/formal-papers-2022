module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.IndefiniteComponentsS10

/-!
# The Case $m = 1$: Explicit Shifts and $S$-Transformations (Section 11, Notes 11.1--11.2)

This module formalizes the explicit indefinite theta expressions and $S$-transformations for
$g_k^{[1,p]\,\ast}(\tau)$ ($p \in \{0, 1, 2\}$, $k \in \{0, 1\}$) in Section 11 of Minoru
Wakimoto, *Mock theta functions and indefinite modular forms II* (`arXiv:2210.02280v2`):

- **Equations `(11.2a)` and `(11.2b)`**: `eq_11_2a`, `eq_11_2b`.
- **Note 11.1**: `note_11_1_part1`, `note_11_1_part2`,
  `note_11_1_part3_p1`, `note_11_1_part3_symm`, `note_11_1_part4_p1`, `note_11_1_part4_symm`,
  including algebraic shift-cancellation proofs for $g_k^{[1,1]\,\ast} = g_k^{[1,2]\,\ast}$.
- **Note 11.2**: `note_11_2_part1`, `note_11_2_part2`,
  `note_11_2_part3`, `note_11_2_part4`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v2`), Section 11,
lines 5532--5753.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Equations `(11.2a)`--`(11.2b)` -/

/-- **Equation `(11.2a)`**: for $p \in \mathbb{N}$,
$$g_0^{[1,p]\,\ast}(\tau) = -\Big[\sum_{0 \le r \le j} - \sum_{j < r < 0}\Big]
(-1)^j q^{\frac32(j+\frac12+\frac{2p}{3})^2 - (r+\frac12+p)^2} -
\theta_{2p+\frac32, \frac32}^{(-)}(\tau, 0) \sum_{0 \le r \le p-1} q^{-(r+\frac12)^2}.$$ -/
theorem eq_11_2a (p : ℕ) (τ : ℂ) :
    g_j 1 p 0 τ =
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * p / 3) ^ 2 -
                ((r : ℂ) + 1 / 2 + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * p / 3) ^ 2 -
                ((r : ℂ) + 1 / 2 + p) ^ 2)))) -
        thetaMinus (2 * p + 3 / 2 : ℝ) (3 / 2) τ 0 *
          ∑ r ∈ Finset.range p, cexp (2 * π * I * τ * (-((r : ℂ) + 1 / 2) ^ 2)) := by
  have h := prop_9_4_part1_ii (m := 1) one_pos p τ
  rw [← g_j_def] at h
  have hhalf : g_j 1 p 0 τ = (2 * g_j 1 p 0 τ) / 2 := by ring
  rw [hhalf, h]
  simp only [Nat.cast_one, mul_one, one_mul, neg_one_mul]
  rw [show (2 * (p : ℝ) + (1 + 1 / 2 : ℝ) : ℝ) = 2 * p + 3 / 2 by ring,
    show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
    show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num,
    show (2 + 1 : ℂ) = 3 by norm_num]
  ring

/-- **Equation `(11.2b)`**: for $p \in \mathbb{N}$,
$$g_1^{[1,p]\,\ast}(\tau) = \Big[\sum_{0 \le r \le j} - \sum_{j < r < 0}\Big]
(-1)^j q^{\frac32(j+\frac12+\frac{2p}{3})^2 - (r+p)^2} +
\frac12 \theta_{2p+\frac32, \frac32}^{(-)}(\tau, 0)
\sum_{-(p-1) \le r \le p-1} q^{-r^2}.$$ -/
theorem eq_11_2b (p : ℕ) (τ : ℂ) :
    g_j 1 p 1 τ =
      (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * p / 3) ^ 2 - ((r : ℂ) + p) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * p / 3) ^ 2 - ((r : ℂ) + p) ^ 2)))) +
        (1 / 2 : ℂ) * thetaMinus (2 * p + 3 / 2 : ℝ) (3 / 2) τ 0 *
          ∑ r ∈ Finset.Ioo (-(p : ℤ)) p, cexp (2 * π * I * τ * (-((r : ℂ) ^ 2))) := by
  have h := prop_9_4_part1_iii (m := 1) one_pos p τ
  rw [← g_j_def] at h
  have hhalf : g_j 1 p 1 τ = (2 * g_j 1 p 1 τ) / 2 := by ring
  rw [hhalf, h]
  simp only [Nat.cast_one, pow_one, mul_one, one_mul, neg_one_mul]
  rw [show (2 * (p : ℝ) + (1 + 1 / 2 : ℝ) : ℝ) = 2 * p + 3 / 2 by ring,
    show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
    show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num,
    show (2 + 1 : ℂ) = 3 by norm_num]
  ring

/-! ### Note 11.1 -/

/-- **Note 11.1(1)**:
$$g_0^{[1,0]\,\ast}(\tau) = -\Big[\sum_{0 \le r \le j} - \sum_{j < r < 0}\Big]
(-1)^j q^{\frac32(j+\frac12)^2 - (r+\frac12)^2}.$$ -/
theorem note_11_1_part1 (τ : ℂ) :
    g_j 1 0 0 τ =
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2)))) := by
  have h := eq_11_2a 0 τ
  simpa using h

/-- **Note 11.1(2)**:
$$g_1^{[1,0]\,\ast}(\tau) = \Big[\sum_{0 \le r \le j} - \sum_{j < r < 0}\Big]
(-1)^j q^{\frac32(j+\frac12)^2 - r^2}.$$ -/
theorem note_11_1_part2 (τ : ℂ) :
    g_j 1 0 1 τ =
      (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - (r : ℂ) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - (r : ℂ) ^ 2)))) := by
  have h := eq_11_2b 0 τ
  simpa using h

private lemma summable_exp_neg_quad_11 {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun j : ℤ ↦ Real.exp (-a * (j : ℝ) ^ 2 + b * (j : ℝ)) := by
  have h := summable_exp_neg_quad_abs ha |b|
  refine h.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun j ↦ ?_
  rw [Real.exp_le_exp]
  nlinarith [le_abs_self (b * (j : ℝ)), abs_mul b (j : ℝ)]

private lemma summable_note11_1_diag0 {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
        ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((j : ℂ) + 1 / 2) ^ 2)) := by
  refine Summable.of_norm ?_
  have hbase := (summable_exp_neg_quad_11 (a := π * τ.im) (by positivity) (π * τ.im)).mul_left
    (Real.exp (2 * π * τ.im * (5 / 24)))
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
  have hre :
      (2 * π * I * τ * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((j : ℂ) + 1 / 2) ^ 2)).re =
        2 * π * τ.im * (5 / 24) + (-(π * τ.im) * (j : ℝ) ^ 2 + (π * τ.im) * (j : ℝ)) := by
    have heq : (3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((j : ℂ) + 1 / 2) ^ 2 =
        ((((1 / 2 * (j : ℝ) ^ 2 - 1 / 2 * (j : ℝ) - 5 / 24 : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq, show 2 * π * I * τ *
        ((((1 / 2 * (j : ℝ) ^ 2 - 1 / 2 * (j : ℝ) - 5 / 24 : ℝ) : ℝ) : ℂ)) =
        (((2 * π * (1 / 2 * (j : ℝ) ^ 2 - 1 / 2 * (j : ℝ) - 5 / 24) : ℝ) : ℂ) * τ) * I by
        push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
    ring
  rw [hre, Real.exp_add]

private lemma summable_note11_1_diag_shift {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
        ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (((j : ℂ) - 1) + 1 / 2) ^ 2)) := by
  refine Summable.of_norm ?_
  have hbase := (summable_exp_neg_quad_11 (a := π * τ.im) (by positivity)
      (-3 * π * τ.im)).mul_left (Real.exp (2 * π * τ.im * (5 / 24)))
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
  have hre :
      (2 * π * I * τ *
          ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (((j : ℂ) - 1) + 1 / 2) ^ 2)).re =
        2 * π * τ.im * (5 / 24) + (-(π * τ.im) * (j : ℝ) ^ 2 + (-3 * π * τ.im) * (j : ℝ)) := by
    have heq : (3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (((j : ℂ) - 1) + 1 / 2) ^ 2 =
        ((((1 / 2 * (j : ℝ) ^ 2 + 3 / 2 * (j : ℝ) - 5 / 24 : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq, show 2 * π * I * τ *
        ((((1 / 2 * (j : ℝ) ^ 2 + 3 / 2 * (j : ℝ) - 5 / 24 : ℝ) : ℝ) : ℂ)) =
        (((2 * π * (1 / 2 * (j : ℝ) ^ 2 + 3 / 2 * (j : ℝ) - 5 / 24) : ℝ) : ℂ) * τ) * I by
        push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
    ring
  rw [hre, Real.exp_add]

private lemma summable_note11_1_diag1 {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun j : ℤ ↦
      (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
        ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (j : ℂ) ^ 2)) := by
  refine Summable.of_norm ?_
  have hbase := (summable_exp_neg_quad_11 (a := π * τ.im) (by positivity)
      (-π * τ.im)).mul_left (Real.exp (-2 * π * τ.im * (1 / 24)))
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
  have hre :
      (2 * π * I * τ * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (j : ℂ) ^ 2)).re =
        -2 * π * τ.im * (1 / 24) + (-(π * τ.im) * (j : ℝ) ^ 2 + (-π * τ.im) * (j : ℝ)) := by
    have heq : (3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (j : ℂ) ^ 2 =
        ((((1 / 2 * (j : ℝ) ^ 2 + 1 / 2 * (j : ℝ) + 1 / 24 : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq, show 2 * π * I * τ *
        ((((1 / 2 * (j : ℝ) ^ 2 + 1 / 2 * (j : ℝ) + 1 / 24 : ℝ) : ℝ) : ℂ)) =
        (((2 * π * (1 / 2 * (j : ℝ) ^ 2 + 1 / 2 * (j : ℝ) + 1 / 24) : ℝ) : ℂ) * τ) * I by
        push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
    ring
  rw [hre, Real.exp_add]

private lemma summable_note11_1_new0 {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
          ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))) -
        ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
          ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2)) := by
  refine Summable.of_norm ?_
  let B : ℝ := 2 * π * τ.im * (1 / 2 + 1)
  let D : ℝ := Real.exp (2 * π * τ.im * (1 / 4 + 1 / 24))
  have hbase : Summable fun j : ℤ ↦
      D * (((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
    let c : ℝ := (π * τ.im) / 2
    have hc : 0 < c := by positivity
    have h0 := (summable_exp_neg_quad_abs hc B).mul_left (D * (1 / c + 2))
    refine h0.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    have hjabs : (j.natAbs : ℝ) = |(j : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1 : (j.natAbs : ℝ) + 1 ≤ (j : ℝ) ^ 2 + 2 := by
      rw [hjabs]; nlinarith [sq_abs (j : ℝ), sq_nonneg (|(j : ℝ)| - 1 / 2)]
    have h2 : (j : ℝ) ^ 2 ≤ Real.exp (c * (j : ℝ) ^ 2) / c := by
      have := Real.add_one_le_exp (c * (j : ℝ) ^ 2); rw [le_div_iff₀ hc]; linarith
    have h3 : (1 : ℝ) ≤ Real.exp (c * (j : ℝ) ^ 2) := Real.one_le_exp (by positivity)
    have h4 : ((j.natAbs + 1 : ℕ) : ℝ) ≤ (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by
      calc
        ((j.natAbs + 1 : ℕ) : ℝ) = (j.natAbs : ℝ) + 1 := by push_cast; ring
        _ ≤ (j : ℝ) ^ 2 + 2 := h1
        _ ≤ Real.exp (c * (j : ℝ) ^ 2) / c + 2 * Real.exp (c * (j : ℝ) ^ 2) := by gcongr; linarith
        _ = (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by ring
    calc
      D * (((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|))
        ≤ D * (((1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2)) *
            Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by gcongr
      _ = D * (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
        rw [mul_assoc _ (Real.exp (c * _)), ← Real.exp_add]
        have heq : c * (j : ℝ) ^ 2 + (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) =
            -c * (j : ℝ) ^ 2 + B * |(j : ℝ)| := by dsimp [c]; ring
        rw [heq]; ring
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hterm (r : ℤ) (hr : |r| ≤ |j|) :
      ‖(-1 : ℂ) ^ j * cexp (2 * π * I * τ *
          ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))‖ ≤
        D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    have hre :
        (2 * π * I * τ * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2)).re =
          -2 * π * τ.im * (3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - ((r : ℝ) + 1 / 2) ^ 2) := by
      have heq : (3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2 =
          ((((3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - ((r : ℝ) + 1 / 2) ^ 2 : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [heq, show 2 * π * I * τ *
          ((((3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - ((r : ℝ) + 1 / 2) ^ 2 : ℝ) : ℝ) : ℂ)) =
          (((2 * π * (3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - ((r : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) * τ) *
            I by push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
      ring
    rw [hre, ← Real.exp_add, Real.exp_le_exp]
    have hr_abs : |(r : ℝ)| ≤ |(j : ℝ)| := by exact_mod_cast hr
    have hr_sq : ((r : ℝ) + 1 / 2) ^ 2 ≤ |(j : ℝ)| ^ 2 + |(j : ℝ)| + 1 / 4 := by
      have h1 : |((r : ℝ) + 1 / 2)| ≤ |(j : ℝ)| + 1 / 2 := by
        have := abs_add_le (r : ℝ) (1 / 2 : ℝ)
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      linarith [show (|(j : ℝ)| + 1 / 2) ^ 2 = |(j : ℝ)| ^ 2 + |(j : ℝ)| + 1 / 4 by ring]
    have hj_sq : 3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 ≥ 3 / 2 * (j : ℝ) ^ 2 - 1 / 2 * |(j : ℝ)| := by
      have h1 : -|(j : ℝ)| ≤ (j : ℝ) := neg_abs_le (j : ℝ)
      linarith [show 3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 =
        3 / 2 * (j : ℝ) ^ 2 + 1 / 2 * (j : ℝ) + 1 / 24 by ring]
    rw [sq_abs] at hr_sq
    have hlow : 1 / 2 * (j : ℝ) ^ 2 - (1 / 2 + 1) * |(j : ℝ)| - (1 / 4 + 1 / 24) ≤
        3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - ((r : ℝ) + 1 / 2) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * π * τ.im)
    dsimp [D, B]; linarith
  by_cases hj : 0 ≤ j
  · rw [Finset.Ico_eq_empty (not_lt.mpr hj), Finset.sum_empty, sub_zero]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ Finset.Ico (0 : ℤ) j, ‖_‖
        ≤ ∑ _r ∈ Finset.Ico (0 : ℤ) j,
            D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
          refine Finset.sum_le_sum fun r hr ↦ hterm r ?_
          rw [Finset.mem_Ico] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg hj]; exact hr.2.le
      _ = ((Finset.Ico (0 : ℤ) j).card : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by simp [nsmul_eq_mul]
      _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
          gcongr
          exact_mod_cast (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega))
      _ = _ := by ring
  · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_not_ge hj)), Finset.sum_empty, zero_sub, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ Finset.Ico j (0 : ℤ), ‖_‖
        ≤ ∑ _r ∈ Finset.Ico j (0 : ℤ),
            D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
          refine Finset.sum_le_sum fun r hr ↦ hterm r ?_
          rw [Finset.mem_Ico] at hr
          rw [abs_of_neg hr.2, abs_of_neg (not_le.mp hj)]; omega
      _ = ((Finset.Ico j (0 : ℤ)).card : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by simp [nsmul_eq_mul]
      _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
          gcongr
          exact_mod_cast (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega))
      _ = _ := by ring

private lemma summable_note11_1_new1 {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun j : ℤ ↦
      (∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
          ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2))) -
        ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
          ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2)) := by
  refine Summable.of_norm ?_
  let B : ℝ := 2 * π * τ.im * (1 / 2)
  let D : ℝ := Real.exp (2 * π * τ.im * (1 / 24))
  have hbase : Summable fun j : ℤ ↦
      D * (((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
    let c : ℝ := (π * τ.im) / 2
    have hc : 0 < c := by positivity
    have h0 := (summable_exp_neg_quad_abs hc B).mul_left (D * (1 / c + 2))
    refine h0.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    have hjabs : (j.natAbs : ℝ) = |(j : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1 : (j.natAbs : ℝ) + 1 ≤ (j : ℝ) ^ 2 + 2 := by
      rw [hjabs]; nlinarith [sq_abs (j : ℝ), sq_nonneg (|(j : ℝ)| - 1 / 2)]
    have h2 : (j : ℝ) ^ 2 ≤ Real.exp (c * (j : ℝ) ^ 2) / c := by
      have := Real.add_one_le_exp (c * (j : ℝ) ^ 2); rw [le_div_iff₀ hc]; linarith
    have h3 : (1 : ℝ) ≤ Real.exp (c * (j : ℝ) ^ 2) := Real.one_le_exp (by positivity)
    have h4 : ((j.natAbs + 1 : ℕ) : ℝ) ≤ (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by
      calc
        ((j.natAbs + 1 : ℕ) : ℝ) = (j.natAbs : ℝ) + 1 := by push_cast; ring
        _ ≤ (j : ℝ) ^ 2 + 2 := h1
        _ ≤ Real.exp (c * (j : ℝ) ^ 2) / c + 2 * Real.exp (c * (j : ℝ) ^ 2) := by gcongr; linarith
        _ = (1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2) := by ring
    calc
      D * (((j.natAbs + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|))
        ≤ D * (((1 / c + 2) * Real.exp (c * (j : ℝ) ^ 2)) *
            Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by gcongr
      _ = D * (1 / c + 2) * Real.exp (-c * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
        rw [mul_assoc _ (Real.exp (c * _)), ← Real.exp_add]
        have heq : c * (j : ℝ) ^ 2 + (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) =
            -c * (j : ℝ) ^ 2 + B * |(j : ℝ)| := by dsimp [c]; ring
        rw [heq]; ring
  refine hbase.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hterm (r : ℤ) (hr : |r| ≤ |j|) :
      ‖(-1 : ℂ) ^ j * cexp (2 * π * I * τ *
          ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2))‖ ≤
        D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp]
    have hre :
        (2 * π * I * τ * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2)).re =
          -2 * π * τ.im * (3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - (r : ℝ) ^ 2) := by
      have heq : (3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2 =
          ((((3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - (r : ℝ) ^ 2 : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [heq, show 2 * π * I * τ *
          ((((3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - (r : ℝ) ^ 2 : ℝ) : ℝ) : ℂ)) =
          (((2 * π * (3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - (r : ℝ) ^ 2) : ℝ) : ℂ) * τ) *
            I by push_cast; ring, Complex.mul_I_re, Complex.im_ofReal_mul]
      ring
    rw [hre, ← Real.exp_add, Real.exp_le_exp]
    have hr_abs : |(r : ℝ)| ≤ |(j : ℝ)| := by exact_mod_cast hr
    have hr_sq : (r : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by rw [← sq_abs (r : ℝ), ← sq_abs (j : ℝ)]; gcongr
    have hj_sq : 3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 ≥ 3 / 2 * (j : ℝ) ^ 2 - 1 / 2 * |(j : ℝ)| := by
      have h1 : -|(j : ℝ)| ≤ (j : ℝ) := neg_abs_le (j : ℝ)
      linarith [show 3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 =
        3 / 2 * (j : ℝ) ^ 2 + 1 / 2 * (j : ℝ) + 1 / 24 by ring]
    have hlow : 1 / 2 * (j : ℝ) ^ 2 - (1 / 2) * |(j : ℝ)| - 1 / 24 ≤
        3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - (r : ℝ) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 * π * τ.im)
    dsimp [D, B]; linarith
  by_cases hj : 0 ≤ j
  · rw [Finset.Ico_eq_empty (not_lt.mpr hj), Finset.sum_empty, sub_zero]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ Finset.Ico (0 : ℤ) j, ‖_‖
        ≤ ∑ _r ∈ Finset.Ico (0 : ℤ) j,
            D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
          refine Finset.sum_le_sum fun r hr ↦ hterm r ?_
          rw [Finset.mem_Ico] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg hj]; exact hr.2.le
      _ = ((Finset.Ico (0 : ℤ) j).card : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by simp [nsmul_eq_mul]
      _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
          gcongr
          exact_mod_cast (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega))
      _ = _ := by ring
  · rw [Finset.Ico_eq_empty (not_lt.mpr (le_of_not_ge hj)), Finset.sum_empty, zero_sub, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ Finset.Ico j (0 : ℤ), ‖_‖
        ≤ ∑ _r ∈ Finset.Ico j (0 : ℤ),
            D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|) := by
          refine Finset.sum_le_sum fun r hr ↦ hterm r ?_
          rw [Finset.mem_Ico] at hr
          rw [abs_of_neg hr.2, abs_of_neg (not_le.mp hj)]; omega
      _ = ((Finset.Ico j (0 : ℤ)).card : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by simp [nsmul_eq_mul]
      _ ≤ ((j.natAbs + 1 : ℕ) : ℝ) *
            (D * Real.exp (-(π * τ.im) * (j : ℝ) ^ 2 + B * |(j : ℝ)|)) := by
          gcongr
          exact_mod_cast (by rw [Int.card_Ico]; exact Int.toNat_le.mpr (by omega))
      _ = _ := by ring

private lemma tsum_anti_involution_eq_zero {f : ℤ → ℂ} (k : ℤ)
    (hinv : ∀ j : ℤ, f (k - j) = -f j) : ∑' j : ℤ, f j = 0 := by
  have hrew : (∑' j : ℤ, f j) = ∑' j : ℤ, f (k - j) :=
    ((Equiv.subLeft k).tsum_eq f).symm
  have hneg : (∑' j : ℤ, f j) = -(∑' j : ℤ, f j) := by
    calc
      ∑' j : ℤ, f j = ∑' j : ℤ, f (k - j) := hrew
      _ = ∑' j : ℤ, (-f j) := tsum_congr hinv
      _ = -(∑' j : ℤ, f j) := tsum_neg
  linear_combination (1 / 2 : ℂ) * hneg

private lemma thetaMinus_half_three_halves_series (τ : ℂ) (c : ℂ) :
    cexp (2 * π * I * τ * c) * thetaMinus (1 / 2) (3 / 2) τ 0 =
      ∑' j : ℤ, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
        ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 + c)) := by
  rw [thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [thetaMinusTerm_def, thetaPlusTerm_def]
  push_cast
  have hexp :
      cexp (2 * π * I * τ * c) * ((-1 : ℂ) ^ j *
          cexp (2 * π * I * τ * (3 / 2) * ((j : ℂ) + (1 / 2) / (2 * (3 / 2))) ^ 2 +
            2 * π * I * (3 / 2) * ((j : ℂ) + (1 / 2) / (2 * (3 / 2))) * 0)) =
        (-1 : ℂ) ^ j * cexp (2 * π * I * τ * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 + c)) := by
    rw [mul_left_comm (cexp (2 * π * I * τ * c)), ← Complex.exp_add]
    congr 2
    ring
  exact hexp

/-- **Note 11.1(3)** (`\label{m1:note:2022-1002a}`, explicit series for $p = 1$): for
$\mathrm{Im}\,\tau > 0$,
$$g_0^{[1,1]\,\ast}(\tau) = \Big[\sum_{0 \le r < j} - \sum_{j \le r < 0}\Big]
(-1)^j q^{\frac32(j+\frac16)^2 - (r+\frac12)^2}.$$ -/
theorem note_11_1_part3_p1 {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 1 0 τ =
      ∑' j : ℤ,
        ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))) := by
  let G : ℤ → ℤ → ℂ := fun j r ↦ (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
    ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))
  have hbase := eq_11_2a 1 τ
  simp only [Nat.cast_one, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add] at hbase
  have hshift_sum :
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * 1 / 3) ^ 2 -
                ((r : ℂ) + 1 / 2 + 1) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * 1 / 3) ^ 2 -
                ((r : ℂ) + 1 / 2 + 1) ^ 2)))) =
        ∑' j' : ℤ, ((∑ r' ∈ Finset.Icc (1 : ℤ) j', G j' r') -
          ∑ r' ∈ Finset.Ioc j' (0 : ℤ), G j' r') := by
    rw [← tsum_neg, ← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun j' ↦ ?_
    simp only [Equiv.subRight_apply]
    have hterm (r : ℤ) :
        -((-1 : ℂ) ^ (j' - 1) * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 * 1 / 3) ^ 2 -
              ((r : ℂ) + 1 / 2 + 1) ^ 2))) =
          G j' (r + 1) := by
      dsimp only [G]
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_neg, div_one, neg_mul, neg_neg]
      have hexp :
          (2 : ℂ) * π * I * τ *
              ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 * 1 / 3) ^ 2 -
                ((r : ℂ) + 1 / 2 + 1) ^ 2) =
            2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 - (((r + 1 : ℤ) : ℂ) + 1 / 2) ^ 2) := by
        push_cast; ring
      rw [hexp]
    have hbij1 :
        -(∑ r ∈ Finset.Icc (0 : ℤ) (j' - 1), (-1 : ℂ) ^ (j' - 1) * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 * 1 / 3) ^ 2 -
              ((r : ℂ) + 1 / 2 + 1) ^ 2))) =
          ∑ r' ∈ Finset.Icc (1 : ℤ) j', G j' r' := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Icc] at hr'; exact ⟨r' - 1, by simp; omega, by omega⟩
    have hbij2 :
        -(∑ r ∈ Finset.Ioo (j' - 1) (0 : ℤ), (-1 : ℂ) ^ (j' - 1) * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 * 1 / 3) ^ 2 -
              ((r : ℂ) + 1 / 2 + 1) ^ 2))) =
          ∑ r' ∈ Finset.Ioc j' (0 : ℤ), G j' r' := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Ioo] at hr; simp only [Finset.mem_Ioc]; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Ioc] at hr'; exact ⟨r' - 1, by simp; omega, by omega⟩
    rw [show ∀ a b : ℂ, -(a - b) = (-a) - (-b) from fun _ _ ↦ by ring, hbij1, hbij2]
  have hid (j' : ℤ) :
      ((∑ r' ∈ Finset.Icc (1 : ℤ) j', G j' r') - ∑ r' ∈ Finset.Ioc j' (0 : ℤ), G j' r') =
        ((∑ r' ∈ Finset.Ico (0 : ℤ) j', G j' r') - ∑ r' ∈ Finset.Ico j' (0 : ℤ), G j' r') +
          G j' j' - G j' 0 := by
    rcases lt_trichotomy j' 0 with hjneg | rfl | hjpos
    · have he1 : Finset.Icc (1 : ℤ) j' = ∅ := Finset.Icc_eq_empty (by omega)
      have he2 : Finset.Ico (0 : ℤ) j' = ∅ := Finset.Ico_eq_empty (by omega)
      have h1 : Finset.Ioc j' (0 : ℤ) = insert 0 (Finset.Ioo j' 0) := by
        ext r; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
      have h2 : Finset.Ico j' (0 : ℤ) = insert j' (Finset.Ioo j' 0) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [he1, he2, Finset.sum_empty, zero_sub, zero_sub, h1, h2,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    · simp
    · have he1 : Finset.Ioc (j' : ℤ) 0 = ∅ := Finset.Ioc_eq_empty (by omega)
      have he2 : Finset.Ico (j' : ℤ) 0 = ∅ := Finset.Ico_eq_empty (by omega)
      have h1 : Finset.Icc (1 : ℤ) j' = insert j' (Finset.Ico 1 j') := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : Finset.Ico (0 : ℤ) j' = insert 0 (Finset.Ico 1 j') := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [he1, he2, Finset.sum_empty, sub_zero, sub_zero, h1, h2,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
  have hdiag : ∑' j' : ℤ, G j' j' = 0 := by
    refine tsum_anti_involution_eq_zero 1 fun j' ↦ ?_
    dsimp only [G]
    have hpow : (-1 : ℂ) ^ (1 - j') = -((-1 : ℂ) ^ j') := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_eq_mul_inv, ← inv_zpow, inv_neg,
        inv_one, neg_one_mul]
    have hexp :
        (3 / 2 : ℂ) * (((1 - j' : ℤ) : ℂ) + 1 / 6) ^ 2 - (((1 - j' : ℤ) : ℂ) + 1 / 2) ^ 2 =
          (3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 - ((j' : ℂ) + 1 / 2) ^ 2 := by
      push_cast; ring
    rw [hpow, hexp]
    ring
  have hzero_col : ∑' j' : ℤ, G j' 0 =
      cexp (2 * π * I * τ * (-(1 / 2 : ℂ) ^ 2)) * thetaMinus (1 / 2) (3 / 2) τ 0 := by
    rw [thetaMinus_half_three_halves_series]
    refine tsum_congr fun j' ↦ ?_
    dsimp only [G]
    push_cast
    ring_nf
  have hth_shift :
      thetaMinus (2 * (1 : ℝ) + 3 / 2 : ℝ) (3 / 2) τ 0 = -thetaMinus (1 / 2) (3 / 2) τ 0 := by
    rw [show (2 * (1 : ℝ) + 3 / 2 : ℝ) = (1 / 2 : ℝ) + 2 * ((1 : ℤ) : ℝ) * (3 / 2 : ℝ) by
        norm_num, thetaMinus_shift_index (1 / 2) (by norm_num) 1 τ 0, zpow_one, neg_one_mul]
  have hs_new := summable_note11_1_new0 hτ
  have hs_diag := summable_note11_1_diag0 hτ
  have hs_col : Summable (fun j' : ℤ ↦ G j' 0) := by
    have h0 : Summable (fun j' : ℤ ↦ (-1 : ℂ) ^ j' * cexp (2 * π * I * τ *
        ((3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 + (-(1 / 2 : ℂ) ^ 2)))) := by
      refine ((summable_thetaMinus_term (1 / 2) (by norm_num : (0 : ℝ) < 3 / 2) hτ 0).mul_left
          (cexp (2 * π * I * τ * (-(1 / 2 : ℂ) ^ 2)))).congr fun j' ↦ ?_
      rw [thetaMinusTerm_def, thetaPlusTerm_def, mul_left_comm (cexp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    exact h0.congr fun j' ↦ by dsimp only [G]; push_cast; ring_nf
  rw [hbase, hshift_sum]
  simp_rw [hid]
  rw [Summable.tsum_sub (hs_new.add hs_diag) hs_col, Summable.tsum_add hs_new hs_diag,
    hdiag, add_zero, hzero_col, hth_shift]
  ring

/-- **Note 11.1(3)** (`\label{m1:note:2022-1002a}`, $p = 2$ symmetry): for $\mathrm{Im}\,\tau > 0$,
$g_0^{[1,1]\,\ast}(\tau) = g_0^{[1,2]\,\ast}(\tau)$. -/
theorem note_11_1_part3_symm {τ : ℂ} (hτ : 0 < τ.im) : g_j 1 1 0 τ = g_j 1 2 0 τ := by
  rw [note_11_1_part3_p1 hτ]
  let G : ℤ → ℤ → ℂ := fun j r ↦ (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
    ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - ((r : ℂ) + 1 / 2) ^ 2))
  have hbase := eq_11_2a 2 τ
  push_cast at hbase
  rw [show Finset.range 2 = ({0, 1} : Finset ℕ) by decide,
    Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hbase
  have hshift_sum :
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
                ((r : ℂ) + 1 / 2 + 2) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
                ((r : ℂ) + 1 / 2 + 2) ^ 2)))) =
        ∑' j' : ℤ, ((∑ r' ∈ Finset.Icc (-2 : ℤ) (j' - 2), G j' r') -
          ∑ r' ∈ Finset.Icc (j' - 1) (-3 : ℤ), G j' r') := by
    rw [← tsum_neg, ← (Equiv.subLeft (-2 : ℤ)).tsum_eq]
    refine tsum_congr fun j' ↦ ?_
    simp only [Equiv.subLeft_apply]
    have hterm (r : ℤ) :
        (-1 : ℂ) ^ (-2 - j') * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((-2 - j' : ℤ) : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
              ((r : ℂ) + 1 / 2 + 2) ^ 2)) =
          G j' (-3 - r) := by
      dsimp only [G]
      have hpow : (-1 : ℂ) ^ (-2 - j') = (-1 : ℂ) ^ j' := by
        rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, one_div, ← inv_zpow, inv_neg, inv_one]
      rw [hpow]
      push_cast
      congr 2; congr 1; ring
    have hbij1 :
        (∑ r ∈ Finset.Icc (0 : ℤ) (-2 - j'), (-1 : ℂ) ^ (-2 - j') * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((-2 - j' : ℤ) : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
              ((r : ℂ) + 1 / 2 + 2) ^ 2))) =
          ∑ r' ∈ Finset.Icc (j' - 1) (-3 : ℤ), G j' r' := by
      refine Finset.sum_bij (fun r _ ↦ -3 - r) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Icc] at hr'; exact ⟨-3 - r', by simp; omega, by omega⟩
    have hbij2 :
        (∑ r ∈ Finset.Ioo (-2 - j') (0 : ℤ), (-1 : ℂ) ^ (-2 - j') * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((-2 - j' : ℤ) : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
              ((r : ℂ) + 1 / 2 + 2) ^ 2))) =
          ∑ r' ∈ Finset.Icc (-2 : ℤ) (j' - 2), G j' r' := by
      refine Finset.sum_bij (fun r _ ↦ -3 - r) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Ioo] at hr; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Icc] at hr'; exact ⟨-3 - r', by simp; omega, by omega⟩
    rw [neg_sub, hbij1, hbij2]
  have hid (j' : ℤ) :
      ((∑ r' ∈ Finset.Icc (-2 : ℤ) (j' - 2), G j' r') -
          ∑ r' ∈ Finset.Icc (j' - 1) (-3 : ℤ), G j' r') =
        ((∑ r' ∈ Finset.Ico (0 : ℤ) j', G j' r') - ∑ r' ∈ Finset.Ico j' (0 : ℤ), G j' r') +
          (G j' (-2) + G j' (-1)) - G j' (j' - 1) := by
    by_cases hj1 : 1 ≤ j'
    · have he1 : Finset.Icc (j' - 1) (-3 : ℤ) = ∅ := Finset.Icc_eq_empty (by omega)
      have he2 : Finset.Ico (j' : ℤ) 0 = ∅ := Finset.Ico_eq_empty (by omega)
      have hA : Finset.Icc (-2 : ℤ) (j' - 2) =
          insert (-2) (insert (-1) (Finset.Ico 0 (j' - 1))) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hB : Finset.Ico (0 : ℤ) j' = insert (j' - 1) (Finset.Ico 0 (j' - 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [he1, he2, Finset.sum_empty, sub_zero, sub_zero, hA, hB,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    · by_cases hj0 : j' = 0
      · subst hj0; simp [Finset.Icc_self]
      · by_cases hjm1 : j' = -1
        · subst hjm1
          have he1 : Finset.Icc (-2 : ℤ) (-3 : ℤ) = ∅ := Finset.Icc_eq_empty (by omega)
          have he2 : Finset.Icc (-2 : ℤ) (-3 : ℤ) = ∅ := Finset.Icc_eq_empty (by omega)
          have he3 : Finset.Ico (0 : ℤ) (-1) = ∅ := Finset.Ico_eq_empty (by omega)
          have h4 : Finset.Ico (-1 : ℤ) 0 = {-1} := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          simp only [show (-1 : ℤ) - 2 = -3 by rfl, show (-1 : ℤ) - 1 = -2 by rfl]
          rw [he1, he3, h4, Finset.sum_empty, Finset.sum_singleton]; ring
        · have hj2 : j' ≤ -2 := by omega
          have he1 : Finset.Icc (-2 : ℤ) (j' - 2) = ∅ := Finset.Icc_eq_empty (by omega)
          have he2 : Finset.Ico (0 : ℤ) j' = ∅ := Finset.Ico_eq_empty (by omega)
          have hA : Finset.Icc (j' - 1) (-3 : ℤ) =
              insert (j' - 1) (Finset.Ico j' (-2)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
          have hB : Finset.Ico j' (0 : ℤ) = insert (-2) (insert (-1) (Finset.Ico j' (-2))) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [he1, he2, Finset.sum_empty, zero_sub, zero_sub, hA, hB,
            Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          ring
  have hdiag : ∑' j' : ℤ, G j' (j' - 1) = 0 := by
    refine tsum_anti_involution_eq_zero (-3) fun j' ↦ ?_
    dsimp only [G]
    have hpow : (-1 : ℂ) ^ (-3 - j') = -((-1 : ℂ) ^ j') := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show (-1 : ℂ) ^ (-3 : ℤ) = -1 by norm_num, neg_div, one_div, ← inv_zpow, inv_neg, inv_one]
    have hexp :
        (3 / 2 : ℂ) * (((-3 - j' : ℤ) : ℂ) + 1 / 6) ^ 2 -
            ((((-3 - j' : ℤ) - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 =
          (3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 - (((j' - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 := by
      push_cast; ring
    rw [hpow]
    push_cast at hexp ⊢
    rw [hexp]
    ring
  have hcol_m2 : ∑' j' : ℤ, G j' (-2) =
      cexp (2 * π * I * τ * (-((1 : ℂ) + 1 / 2) ^ 2)) * thetaMinus (1 / 2) (3 / 2) τ 0 := by
    rw [thetaMinus_half_three_halves_series]
    refine tsum_congr fun j' ↦ ?_
    dsimp only [G]
    push_cast
    ring_nf
  have hcol_m1 : ∑' j' : ℤ, G j' (-1) =
      cexp (2 * π * I * τ * (-((0 : ℂ) + 1 / 2) ^ 2)) * thetaMinus (1 / 2) (3 / 2) τ 0 := by
    rw [thetaMinus_half_three_halves_series]
    refine tsum_congr fun j' ↦ ?_
    dsimp only [G]
    push_cast
    ring_nf
  have hth_shift :
      thetaMinus (2 * (2 : ℕ) + 3 / 2 : ℝ) (3 / 2) τ 0 = thetaMinus (1 / 2) (3 / 2) τ 0 := by
    have hneg : thetaMinus (-(1 / 2) : ℝ) (3 / 2) τ 0 = thetaMinus (1 / 2) (3 / 2) τ 0 := by
      rw [thetaMinus_neg_index, neg_zero]
    rw [show (2 * ((2 : ℕ) : ℝ) + 3 / 2 : ℝ) = -(1 / 2 : ℝ) + 2 * ((2 : ℤ) : ℝ) * (3 / 2 : ℝ) by
        norm_num, thetaMinus_shift_index (-(1 / 2)) (by norm_num) 2 τ 0,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_mul, hneg]
  have hs_new := summable_note11_1_new0 hτ
  have hs_diag := summable_note11_1_diag_shift hτ
  have hs_col (r : ℤ) : Summable (fun j' : ℤ ↦ G j' r) := by
    have h0 : Summable (fun j' : ℤ ↦ (-1 : ℂ) ^ j' * cexp (2 * π * I * τ *
        ((3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 + (-((r : ℂ) + 1 / 2) ^ 2)))) := by
      refine ((summable_thetaMinus_term (1 / 2) (by norm_num : (0 : ℝ) < 3 / 2) hτ 0).mul_left
          (cexp (2 * π * I * τ * (-((r : ℂ) + 1 / 2) ^ 2)))).congr fun j' ↦ ?_
      rw [thetaMinusTerm_def, thetaPlusTerm_def, mul_left_comm (cexp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    exact h0.congr fun j' ↦ by dsimp only [G]; ring_nf
  have hs_cols := (hs_col (-2)).add (hs_col (-1))
  have hs_new' : Summable (fun j' : ℤ ↦
      (∑ r' ∈ Finset.Ico (0 : ℤ) j', G j' r') - ∑ r' ∈ Finset.Ico j' (0 : ℤ), G j' r') :=
    hs_new
  have hs_diag' : Summable (fun j' : ℤ ↦ G j' (j' - 1)) :=
    hs_diag.congr fun j' ↦ by dsimp only [G]; push_cast; rfl
  have hsplit :
      (∑' j' : ℤ, ((∑ r' ∈ Finset.Ico (0 : ℤ) j', G j' r') -
          ∑ r' ∈ Finset.Ico j' (0 : ℤ), G j' r' + (G j' (-2) + G j' (-1)) - G j' (j' - 1))) =
        (∑' j' : ℤ, ((∑ r' ∈ Finset.Ico (0 : ℤ) j', G j' r') -
            ∑ r' ∈ Finset.Ico j' (0 : ℤ), G j' r')) +
          ((∑' j' : ℤ, G j' (-2)) + ∑' j' : ℤ, G j' (-1)) - ∑' j' : ℤ, G j' (j' - 1) := by
    rw [Summable.tsum_sub (hs_new'.add hs_cols) hs_diag', Summable.tsum_add hs_new' hs_cols,
      Summable.tsum_add (hs_col (-2)) (hs_col (-1))]
  rw [hbase, hshift_sum]
  simp_rw [hid]
  rw [hsplit, hdiag, sub_zero, hcol_m2, hcol_m1]
  push_cast at hth_shift ⊢
  rw [hth_shift]
  ring

/-- **Note 11.1(4)** (`\label{m1:note:2022-1002a}`, explicit series for $p = 1$): for
$\mathrm{Im}\,\tau > 0$,
$$g_1^{[1,1]\,\ast}(\tau) = -\Big[\sum_{0 \le r < j} - \sum_{j \le r < 0}\Big]
(-1)^j q^{\frac32(j+\frac16)^2 - r^2} + \frac12 \theta_{\frac12, \frac32}^{(-)}(\tau, 0).$$ -/
theorem note_11_1_part4_p1 {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 1 1 τ =
      -(∑' j : ℤ,
          ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2))) -
            ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2)))) +
        (1 / 2 : ℂ) * thetaMinus (1 / 2) (3 / 2) τ 0 := by
  let H : ℤ → ℤ → ℂ := fun j r ↦ (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
    ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2))
  have hbase := eq_11_2b 1 τ
  simp only [Nat.cast_one, show Finset.Ioo (-1 : ℤ) 1 = {0} by decide, Finset.sum_singleton,
    Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero,
    Complex.exp_zero, mul_one] at hbase
  have hshift_sum :
      (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 / 3) ^ 2 - ((r : ℂ) + 1) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 / 3) ^ 2 - ((r : ℂ) + 1) ^ 2)))) =
        ∑' j' : ℤ, (-((∑ r' ∈ Finset.Icc (1 : ℤ) j', H j' r') -
          ∑ r' ∈ Finset.Ioc j' (0 : ℤ), H j' r')) := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun j' ↦ ?_
    simp only [Equiv.subRight_apply]
    have hterm (r : ℤ) :
        (-1 : ℂ) ^ (j' - 1) * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 / 3) ^ 2 -
              ((r : ℂ) + 1) ^ 2)) =
          -(H j' (r + 1)) := by
      dsimp only [H]
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, div_neg, div_one, neg_mul]
      have hexp :
          (2 : ℂ) * π * I * τ *
              ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 / 3) ^ 2 -
                ((r : ℂ) + 1) ^ 2) =
            2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 - (((r + 1 : ℤ) : ℂ)) ^ 2) := by
        push_cast; ring
      rw [hexp]
    have hbij1 :
        (∑ r ∈ Finset.Icc (0 : ℤ) (j' - 1), (-1 : ℂ) ^ (j' - 1) * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 / 3) ^ 2 -
              ((r : ℂ) + 1) ^ 2))) =
          -(∑ r' ∈ Finset.Icc (1 : ℤ) j', H j' r') := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Icc] at hr'; exact ⟨r' - 1, by simp; omega, by omega⟩
    have hbij2 :
        (∑ r ∈ Finset.Ioo (j' - 1) (0 : ℤ), (-1 : ℂ) ^ (j' - 1) * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((j' - 1 : ℤ) : ℂ) + 1 / 2 + 2 / 3) ^ 2 -
              ((r : ℂ) + 1) ^ 2))) =
          -(∑ r' ∈ Finset.Ioc j' (0 : ℤ), H j' r') := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Ioo] at hr; simp only [Finset.mem_Ioc]; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Ioc] at hr'; exact ⟨r' - 1, by simp; omega, by omega⟩
    rw [hbij1, hbij2]; ring
  have hid (j' : ℤ) :
      -((∑ r' ∈ Finset.Icc (1 : ℤ) j', H j' r') - ∑ r' ∈ Finset.Ioc j' (0 : ℤ), H j' r') =
        -((∑ r' ∈ Finset.Ico (0 : ℤ) j', H j' r') - ∑ r' ∈ Finset.Ico j' (0 : ℤ), H j' r') -
          H j' j' + H j' 0 := by
    rcases lt_trichotomy j' 0 with hjneg | rfl | hjpos
    · have he1 : Finset.Icc (1 : ℤ) j' = ∅ := Finset.Icc_eq_empty (by omega)
      have he2 : Finset.Ico (0 : ℤ) j' = ∅ := Finset.Ico_eq_empty (by omega)
      have h1 : Finset.Ioc j' (0 : ℤ) = insert 0 (Finset.Ioo j' 0) := by
        ext r; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
      have h2 : Finset.Ico j' (0 : ℤ) = insert j' (Finset.Ioo j' 0) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [he1, he2, Finset.sum_empty, zero_sub, zero_sub, h1, h2,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
    · simp
    · have he1 : Finset.Ioc (j' : ℤ) 0 = ∅ := Finset.Ioc_eq_empty (by omega)
      have he2 : Finset.Ico (j' : ℤ) 0 = ∅ := Finset.Ico_eq_empty (by omega)
      have h1 : Finset.Icc (1 : ℤ) j' = insert j' (Finset.Ico 1 j') := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : Finset.Ico (0 : ℤ) j' = insert 0 (Finset.Ico 1 j') := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [he1, he2, Finset.sum_empty, sub_zero, sub_zero, h1, h2,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      ring
  have hdiag : ∑' j' : ℤ, H j' j' = 0 := by
    refine tsum_anti_involution_eq_zero (-1) fun j' ↦ ?_
    dsimp only [H]
    have hpow : (-1 : ℂ) ^ (-1 - j') = -((-1 : ℂ) ^ j') := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num, neg_div, one_div, ← inv_zpow, inv_neg, inv_one]
    have hexp :
        (3 / 2 : ℂ) * (((-1 - j' : ℤ) : ℂ) + 1 / 6) ^ 2 - ((-1 - j' : ℤ) : ℂ) ^ 2 =
          (3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 - (j' : ℂ) ^ 2 := by
      push_cast; ring
    rw [hpow, hexp]
    ring
  have hzero_col : ∑' j' : ℤ, H j' 0 = thetaMinus (1 / 2) (3 / 2) τ 0 := by
    have h := thetaMinus_half_three_halves_series τ 0
    simp only [mul_zero, Complex.exp_zero, one_mul, add_zero] at h
    rw [h]
    refine tsum_congr fun j' ↦ ?_
    dsimp only [H]
    simp
  have hth_shift :
      thetaMinus (2 + 3 / 2 : ℝ) (3 / 2) τ 0 = -thetaMinus (1 / 2) (3 / 2) τ 0 := by
    rw [show (2 + 3 / 2 : ℝ) = (1 / 2 : ℝ) + 2 * ((1 : ℤ) : ℝ) * (3 / 2 : ℝ) by
        norm_num, thetaMinus_shift_index (1 / 2) (by norm_num) 1 τ 0, zpow_one, neg_one_mul]
  have hs_new := summable_note11_1_new1 hτ
  have hs_diag := summable_note11_1_diag1 hτ
  have hs_col : Summable (fun j' : ℤ ↦ H j' 0) := by
    refine (summable_thetaMinus_term (1 / 2) (by norm_num : (0 : ℝ) < 3 / 2) hτ 0).congr
      fun j' ↦ ?_
    dsimp only [H]
    rw [thetaMinusTerm_def, thetaPlusTerm_def]
    congr 2; push_cast; ring
  rw [hbase, hshift_sum]
  simp_rw [hid]
  have hsub_add :
      (∑' j' : ℤ, (-((∑ r' ∈ Finset.Ico (0 : ℤ) j', H j' r') -
          ∑ r' ∈ Finset.Ico j' (0 : ℤ), H j' r') - H j' j' + H j' 0)) =
        -(∑' j' : ℤ, ((∑ r' ∈ Finset.Ico (0 : ℤ) j', H j' r') -
            ∑ r' ∈ Finset.Ico j' (0 : ℤ), H j' r')) -
          (∑' j' : ℤ, H j' j') + ∑' j' : ℤ, H j' 0 := by
    rw [Summable.tsum_add ((hs_new.neg).sub hs_diag) hs_col,
      Summable.tsum_sub hs_new.neg hs_diag, tsum_neg]
  rw [hsub_add, hdiag, sub_zero, hzero_col, hth_shift]
  ring

/-- **Note 11.1(4)** (`\label{m1:note:2022-1002a}`, $p = 2$ symmetry): for $\mathrm{Im}\,\tau > 0$,
$g_1^{[1,1]\,\ast}(\tau) = g_1^{[1,2]\,\ast}(\tau)$. -/
theorem note_11_1_part4_symm {τ : ℂ} (hτ : 0 < τ.im) : g_j 1 1 1 τ = g_j 1 2 1 τ := by
  rw [note_11_1_part4_p1 hτ]
  let H : ℤ → ℤ → ℂ := fun j r ↦ (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
    ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2))
  have hbase := eq_11_2b 2 τ
  push_cast at hbase
  rw [show Finset.Ioo (-2 : ℤ) 2 = ({-1, 0, 1} : Finset ℤ) by decide,
    Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton] at hbase
  have hshift_sum :
      (∑' j : ℤ,
          ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
                ((r : ℂ) + 2) ^ 2))) -
            ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j * cexp (2 * π * I * τ *
              ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
                ((r : ℂ) + 2) ^ 2)))) =
        ∑' j' : ℤ, ((∑ r' ∈ Finset.Icc j' (-2 : ℤ), H j' r') -
          ∑ r' ∈ Finset.Ico (-1 : ℤ) j', H j' r') := by
    rw [← (Equiv.subLeft (-2 : ℤ)).tsum_eq]
    refine tsum_congr fun j' ↦ ?_
    simp only [Equiv.subLeft_apply]
    have hterm (r : ℤ) :
        (-1 : ℂ) ^ (-2 - j') * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((-2 - j' : ℤ) : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
              ((r : ℂ) + 2) ^ 2)) =
          H j' (-2 - r) := by
      dsimp only [H]
      have hpow : (-1 : ℂ) ^ (-2 - j') = (-1 : ℂ) ^ j' := by
        rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show (-1 : ℂ) ^ (-2 : ℤ) = 1 by norm_num, one_div, ← inv_zpow, inv_neg, inv_one]
      rw [hpow]
      push_cast
      congr 2; congr 1; ring
    have hbij1 :
        (∑ r ∈ Finset.Icc (0 : ℤ) (-2 - j'), (-1 : ℂ) ^ (-2 - j') * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((-2 - j' : ℤ) : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
              ((r : ℂ) + 2) ^ 2))) =
          ∑ r' ∈ Finset.Icc j' (-2 : ℤ), H j' r' := by
      refine Finset.sum_bij (fun r _ ↦ -2 - r) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Icc] at hr'; exact ⟨-2 - r', by simp; omega, by omega⟩
    have hbij2 :
        (∑ r ∈ Finset.Ioo (-2 - j') (0 : ℤ), (-1 : ℂ) ^ (-2 - j') * cexp (2 * π * I * τ *
            ((3 / 2 : ℂ) * (((-2 - j' : ℤ) : ℂ) + 1 / 2 + 2 * 2 / 3) ^ 2 -
              ((r : ℂ) + 2) ^ 2))) =
          ∑ r' ∈ Finset.Ico (-1 : ℤ) j', H j' r' := by
      refine Finset.sum_bij (fun r _ ↦ -2 - r) ?_ ?_ ?_ (fun r _ ↦ hterm r)
      · intro r hr; simp only [Finset.mem_Ioo] at hr; simp only [Finset.mem_Ico]; omega
      · intro a _ b _ h; omega
      · intro r' hr'; simp only [Finset.mem_Ico] at hr'; exact ⟨-2 - r', by simp; omega, by omega⟩
    rw [hbij1, hbij2]
  have hid (j' : ℤ) :
      ((∑ r' ∈ Finset.Icc j' (-2 : ℤ), H j' r') - ∑ r' ∈ Finset.Ico (-1 : ℤ) j', H j' r') =
        -((∑ r' ∈ Finset.Ico (0 : ℤ) j', H j' r') - ∑ r' ∈ Finset.Ico j' (0 : ℤ), H j' r') -
          H j' (-1) := by
    by_cases hj0 : 0 ≤ j'
    · have he1 : Finset.Icc j' (-2 : ℤ) = ∅ := Finset.Icc_eq_empty (by omega)
      have he2 : Finset.Ico j' (0 : ℤ) = ∅ := Finset.Ico_eq_empty (by omega)
      have hA : Finset.Ico (-1 : ℤ) j' = insert (-1) (Finset.Ico 0 j') := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [he1, he2, Finset.sum_empty, zero_sub, sub_zero, hA,
        Finset.sum_insert (by simp)]
      ring
    · have hj1 : j' ≤ -1 := by omega
      have he1 : Finset.Ico (-1 : ℤ) j' = ∅ := Finset.Ico_eq_empty (by omega)
      have he2 : Finset.Ico (0 : ℤ) j' = ∅ := Finset.Ico_eq_empty (by omega)
      have hA : Finset.Ico j' (0 : ℤ) = insert (-1) (Finset.Icc j' (-2)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_insert]; omega
      rw [he1, he2, Finset.sum_empty, sub_zero, zero_sub, hA,
        Finset.sum_insert (by simp)]
      ring
  have hcol_m1 : ∑' j' : ℤ, H j' (-1) =
      cexp (2 * π * I * τ * (-(1 : ℂ))) * thetaMinus (1 / 2) (3 / 2) τ 0 := by
    rw [thetaMinus_half_three_halves_series]
    refine tsum_congr fun j' ↦ ?_
    dsimp only [H]
    push_cast
    ring_nf
  have hth_shift :
      thetaMinus (2 * (2 : ℕ) + 3 / 2 : ℝ) (3 / 2) τ 0 = thetaMinus (1 / 2) (3 / 2) τ 0 := by
    have hneg : thetaMinus (-(1 / 2) : ℝ) (3 / 2) τ 0 = thetaMinus (1 / 2) (3 / 2) τ 0 := by
      rw [thetaMinus_neg_index, neg_zero]
    rw [show (2 * ((2 : ℕ) : ℝ) + 3 / 2 : ℝ) = -(1 / 2 : ℝ) + 2 * ((2 : ℤ) : ℝ) * (3 / 2 : ℝ) by
        norm_num, thetaMinus_shift_index (-(1 / 2)) (by norm_num) 2 τ 0,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_mul, hneg]
  have hs_new := summable_note11_1_new1 hτ
  have hs_col : Summable (fun j' : ℤ ↦ H j' (-1)) := by
    have h0 : Summable (fun j' : ℤ ↦ (-1 : ℂ) ^ j' * cexp (2 * π * I * τ *
        ((3 / 2 : ℂ) * ((j' : ℂ) + 1 / 6) ^ 2 + (-(1 : ℂ))))) := by
      refine ((summable_thetaMinus_term (1 / 2) (by norm_num : (0 : ℝ) < 3 / 2) hτ 0).mul_left
          (cexp (2 * π * I * τ * (-(1 : ℂ))))).congr fun j' ↦ ?_
      rw [thetaMinusTerm_def, thetaPlusTerm_def, mul_left_comm (cexp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    exact h0.congr fun j' ↦ by dsimp only [H]; push_cast; ring_nf
  rw [hbase, hshift_sum]
  simp_rw [hid]
  rw [Summable.tsum_sub hs_new.neg hs_col, tsum_neg, hcol_m1]
  push_cast at hth_shift ⊢
  rw [hth_shift]
  have he : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have h1 : -(1 : ℂ) ^ 2 = -1 := by norm_num
  simp only [he, h1, neg_zero, zero_pow two_ne_zero,
    mul_zero, Complex.exp_zero, mul_neg, mul_one]
  ring

/-! ### Note 11.2 -/

private lemma cexp_third_pair_sum :
    cexp (2 * π * I / 3) + cexp (4 * π * I / 3) = -1 := by
  set ω : ℂ := cexp (2 * π * I / 3)
  have hω2 : ω ^ 2 = cexp (4 * π * I / 3) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat,
      show (3 : ℂ) * (2 * π * I / 3) = 2 * π * I by ring, Complex.exp_two_pi_mul_I]
  have hne : ω - 1 ≠ 0 := by
    intro h0
    have h1 : ω = 1 := sub_eq_zero.mp h0
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hmul : (2 * π * I / 3) / (2 * π * I) = (k : ℂ) := by rw [hk]; field_simp
    have hpi : (2 * π * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have h3 : (1 / 3 : ℂ) = (k : ℂ) := by
      rw [show (2 * π * I / 3) / (2 * π * I) = (1 / 3 : ℂ) by field_simp [hpi]] at hmul
      exact hmul
    have hR : (1 / 3 : ℝ) = (k : ℝ) := Complex.ofReal_inj.mp (by simpa using h3)
    have h3Z : (1 : ℤ) = 3 * k := by
      have : (1 : ℝ) = 3 * (k : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
  have hsum0 : 1 + ω + ω ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
  rw [← hω2]
  linear_combination hsum0

private lemma prop_10_1_m1_zero (p : ℕ) (hp : p ≤ 2) {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 p 0 (-1 / τ) =
      (-I * τ) / (Real.sqrt 6 : ℂ) *
        ∑ p' ∈ Finset.range 3, cexp (2 * π * I * p * p' / 3) *
          (g_j 1 p' 0 τ + g_j 1 p' 1 τ) := by
  have h := prop_10_1_part1_ii (m := 1) one_pos (p := p) hp hτ
  rw [show Finset.Ioo (0 : ℕ) 1 = ∅ by decide] at h
  simp only [Finset.sum_empty, Finset.sum_const_zero, mul_zero, zero_add] at h
  norm_num at h
  simpa only [neg_mul] using h

private lemma prop_10_1_m1_one (p : ℕ) (hp : p ≤ 2) {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 p 1 (-1 / τ) =
      (-I * τ) / (Real.sqrt 6 : ℂ) *
        ∑ p' ∈ Finset.range 3, cexp (2 * π * I * p * p' / 3) *
          (g_j 1 p' 0 τ - g_j 1 p' 1 τ) := by
  have h := prop_10_1_part1_iii (m := 1) one_pos (p := p) hp hτ
  rw [show Finset.Ioo (0 : ℕ) 1 = ∅ by decide] at h
  simp only [Finset.sum_empty, Finset.sum_const_zero, mul_zero, zero_add, pow_one,
    neg_one_mul] at h
  norm_num at h
  simpa only [neg_mul, sub_eq_add_neg] using h

/-- **Note 11.2(1)**:
$$g_0^{[1,0]\,\ast}\Big(-\frac{1}{\tau}\Big) = \frac{-i\tau}{\sqrt{6}}
\Big\{ g_0^{[1,0]\,\ast}(\tau) + g_1^{[1,0]\,\ast}(\tau) + 2 g_0^{[1,1]\,\ast}(\tau) +
2 g_1^{[1,1]\,\ast}(\tau) \Big\}.$$ -/
theorem note_11_2_part1 {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 0 0 (-1 / τ) =
      (-I * τ) / (Real.sqrt 6 : ℂ) *
        (g_j 1 0 0 τ + g_j 1 0 1 τ + 2 * g_j 1 1 0 τ + 2 * g_j 1 1 1 τ) := by
  rw [prop_10_1_m1_zero 0 (by omega) hτ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
    ← note_11_1_part3_symm hτ, ← note_11_1_part4_symm hτ]
  ring

/-- **Note 11.2(2)**:
$$g_1^{[1,0]\,\ast}\Big(-\frac{1}{\tau}\Big) = \frac{-i\tau}{\sqrt{6}}
\Big\{ g_0^{[1,0]\,\ast}(\tau) - g_1^{[1,0]\,\ast}(\tau) + 2 g_0^{[1,1]\,\ast}(\tau) -
2 g_1^{[1,1]\,\ast}(\tau) \Big\}.$$ -/
theorem note_11_2_part2 {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 0 1 (-1 / τ) =
      (-I * τ) / (Real.sqrt 6 : ℂ) *
        (g_j 1 0 0 τ - g_j 1 0 1 τ + 2 * g_j 1 1 0 τ - 2 * g_j 1 1 1 τ) := by
  rw [prop_10_1_m1_one 0 (by omega) hτ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
    ← note_11_1_part3_symm hτ, ← note_11_1_part4_symm hτ]
  ring

/-- **Note 11.2(3)**:
$$g_0^{[1,1]\,\ast}\Big(-\frac{1}{\tau}\Big) = \frac{-i\tau}{\sqrt{6}}
\Big\{ g_0^{[1,0]\,\ast}(\tau) + g_1^{[1,0]\,\ast}(\tau) - g_0^{[1,1]\,\ast}(\tau) -
g_1^{[1,1]\,\ast}(\tau) \Big\}.$$ -/
theorem note_11_2_part3 {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 1 0 (-1 / τ) =
      (-I * τ) / (Real.sqrt 6 : ℂ) *
        (g_j 1 0 0 τ + g_j 1 0 1 τ - g_j 1 1 0 τ - g_j 1 1 1 τ) := by
  rw [prop_10_1_m1_zero 1 (by omega) hτ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero,
    one_mul, mul_one, ← note_11_1_part3_symm hτ, ← note_11_1_part4_symm hτ]
  have h3 : (2 : ℂ) * π * I * 2 / 3 = 4 * π * I / 3 := by ring
  rw [h3]
  linear_combination
    ((-I * τ) / (Real.sqrt 6 : ℂ) * (g_j 1 1 0 τ + g_j 1 1 1 τ)) * cexp_third_pair_sum

/-- **Note 11.2(4)**:
$$g_1^{[1,1]\,\ast}\Big(-\frac{1}{\tau}\Big) = \frac{-i\tau}{\sqrt{6}}
\Big\{ g_0^{[1,0]\,\ast}(\tau) - g_1^{[1,0]\,\ast}(\tau) - g_0^{[1,1]\,\ast}(\tau) +
g_1^{[1,1]\,\ast}(\tau) \Big\}.$$ -/
theorem note_11_2_part4 {τ : ℂ} (hτ : 0 < τ.im) :
    g_j 1 1 1 (-1 / τ) =
      (-I * τ) / (Real.sqrt 6 : ℂ) *
        (g_j 1 0 0 τ - g_j 1 0 1 τ - g_j 1 1 0 τ + g_j 1 1 1 τ) := by
  rw [prop_10_1_m1_one 1 (by omega) hτ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Complex.exp_zero,
    one_mul, mul_one, ← note_11_1_part3_symm hτ, ← note_11_1_part4_symm hτ]
  have h3 : (2 : ℂ) * π * I * 2 / 3 = 4 * π * I / 3 := by ring
  rw [h3]
  linear_combination
    ((-I * τ) / (Real.sqrt 6 : ℂ) * (g_j 1 1 0 τ - g_j 1 1 1 τ)) * cexp_third_pair_sum

end Papers.arxiv_2210_02280
