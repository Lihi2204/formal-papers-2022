module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Nikolay D. Dimitrov, and
   Jagan Mohan Jonnalagadda, "Green's Functions and Existence of Solutions of Nonlinear Fractional
   Implicit Difference Equations with Dirichlet Boundary Conditions", arXiv:2212.08851 (v1),
   https://arxiv.org/abs/2212.08851. Original paper copyright (c) 2022 Alberto Cabada, Nikolay D.
   Dimitrov, and Jagan Mohan Jonnalagadda, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08851.Defs

/-!
# Initial-Value Representation for Linear Implicit Fractional Difference Equations

This module establishes the discrete convolution inversion and explicit initial-value solution
formula for Section 2 of Cabada, Dimitrov, and Jonnalagadda (`arXiv:2212.08851v1`,
`main.tex`) under standard Lean axioms:

1. **Generalized Chu--Vandermonde kernel recurrence**: `sum_sub_mul_discreteDeltaML_general`
   evaluates the discrete convolution of `multichoose (-υ) j - lam * multichoose (-μ) j` against
   the delta Mittag-Leffler kernel `e_{υ - μ, β}(lam, ·)` for arbitrary parameter `β > 0`.
2. **Linear implicit difference operator and basis solutions**: congruence on `dirichletDomain υ b`
   (`linearImplicit_operator_congr`), additivity (`linearImplicit_operator_add`), homogeneous
   initial-value basis solutions (`linearImplicit_basisB_eq`), and inhomogeneous discrete
   convolution response (`linearImplicit_basisH_eq`).
3. **Explicit initial-value representation (`\eqref{Main 5}`)**: `linearImplicit_ivp_eq` expresses
   any solution `y` of `-Δ^υ_{υ - 2} y(k) + α Δ^μ_{υ - 1} y(k + υ - μ) = h(k + υ - 1)` on a
   discrete interval in terms of `A = y(υ - 2)`, `B = (1 - υ) y(υ - 2) + y(υ - 1)`, and `h`.

## Main declarations

* `sum_sub_mul_discreteDeltaML_general`: generalized Chu--Vandermonde recurrence for
  `Real.discreteDeltaML (υ - μ) β lam`.
* `linearImplicit_operator_congr`, `linearImplicit_operator_add`: domain congruence and additivity
  for the linear implicit fractional difference operator.
* `linearImplicit_basisB_eq`, `linearImplicit_basisH_eq`: homogeneous second-initial-value basis
  solution and particular inhomogeneous solution via `raySum` against `Real.discreteDeltaML`.
* `linearImplicit_ivp_eq`: explicit initial-value representation formula on finite discrete grids.

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 2 (`main.tex:391--402`, `\eqref{Main 5}`): `sum_sub_mul_discreteDeltaML_general`,
    `linearImplicit_operator_congr`, `linearImplicit_operator_add`, `linearImplicit_basisB_eq`,
    `linearImplicit_basisH_eq`, `linearImplicit_ivp_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional

section InitialValueRepresentation

private lemma multichoose_abs_le (m : ℕ) (x : ℝ) :
    |Ring.multichoose x m| ≤ (|x| + m) ^ m / (m.factorial : ℝ) := by
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer x m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have heval : |(ascPochhammer ℝ m).eval x| ≤ (|x| + m) ^ m := by
    clear hm hfac
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, abs_mul, pow_succ]
      have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : |(ascPochhammer ℝ k).eval x| ≤ (|x| + ((k + 1 : ℕ) : ℝ)) ^ k :=
        ih.trans (pow_le_pow_left₀ (by positivity) (by linarith) k)
      have h2 : |x + (k : ℝ)| ≤ |x| + ((k + 1 : ℕ) : ℝ) :=
        (abs_add_le x (k : ℝ)).trans
          (by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]; linarith)
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hmc : (m.factorial : ℝ) * |Ring.multichoose x m| ≤ (|x| + m) ^ m := by
    rw [← abs_of_pos hfac, ← abs_mul, hm]
    exact heval
  exact (le_div_iff₀' hfac).mpr hmc

private lemma summable_lam_pow_mul_multichoose_add {δ γ lam : ℝ} (hδ : 0 ≤ δ)
    (hlam : |lam| < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦ lam ^ k * Ring.multichoose (δ * k + γ) m) := by
  let C : ℝ := (δ + |γ| + m) ^ m / (m.factorial : ℝ)
  have hpow : Summable (fun k : ℕ ↦ C * ((k : ℝ) + 1) ^ m * |lam| ^ k) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * |lam| ^ k) := by
      have h := summable_norm_pow_mul_geometric_of_norm_lt_one m (r := |lam|) (by simpa using hlam)
      refine h.congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
    have hshift : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * |lam| ^ (k + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    rcases eq_or_ne lam 0 with rfl | hlam0
    · simp only [abs_zero]
      exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [zero_pow hk0]
    · have hdiv : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * |lam| ^ k) := by
        have hmul := hshift.mul_left |lam|⁻¹
        refine hmul.congr fun k ↦ ?_
        have hne : |lam| ≠ 0 := abs_ne_zero.mpr hlam0
        rw [pow_succ']
        field_simp [hne]
      simpa [mul_assoc] using hdiv.mul_left C
  refine Summable.of_norm_bounded hpow fun k ↦ ?_
  have hbd : |δ * (k : ℝ) + γ| + (m : ℝ) ≤ (δ + |γ| + m) * ((k : ℝ) + 1) := by
    have h1 : |δ * (k : ℝ) + γ| ≤ δ * (k : ℝ) + |γ| :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg (mul_nonneg hδ (Nat.cast_nonneg k))])
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m, abs_nonneg γ]
  have hle : |Ring.multichoose (δ * (k : ℝ) + γ) m| ≤ C * ((k : ℝ) + 1) ^ m := by
    calc |Ring.multichoose (δ * (k : ℝ) + γ) m|
        ≤ (|δ * (k : ℝ) + γ| + m) ^ m / (m.factorial : ℝ) := multichoose_abs_le m _
      _ ≤ ((δ + |γ| + m) * ((k : ℝ) + 1)) ^ m / (m.factorial : ℝ) := by gcongr
      _ = C * ((k : ℝ) + 1) ^ m := by
          dsimp only [C]
          rw [mul_pow, div_mul_eq_mul_div]
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |lam| ^ k * |Ring.multichoose (δ * (k : ℝ) + γ) m|
      ≤ |lam| ^ k * (C * ((k : ℝ) + 1) ^ m) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = C * ((k : ℝ) + 1) ^ m * |lam| ^ k := by ring

/-- Generalized Chu--Vandermonde kernel recurrence for `Real.discreteDeltaML`:
for `μ ≤ υ`, `0 < β`, `|lam| < 1`, and `m : ℕ`,
`∑ j ∈ Finset.range (m + 1), (multichoose (-υ) j - lam * multichoose (-μ) j) *
  e_{υ - μ, β}(lam, m - j) = multichoose (β - υ) m`. -/
theorem sum_sub_mul_discreteDeltaML_general {υ μ β lam : ℝ} (hμυ : μ ≤ υ)
    (hβ : 0 < β) (hlam : |lam| < 1) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
          Real.discreteDeltaML (υ - μ) β lam (m - j : ℕ) =
      Ring.multichoose (β - υ) m := by
  have hα : 0 ≤ υ - μ := sub_nonneg.mpr hμυ
  have hterm_sum : ∀ n : ℕ,
      Summable (fun k : ℕ ↦ lam ^ k * Ring.multichoose ((υ - μ) * k + β) n) := by
    intro n
    have hs := Real.summable_discreteDeltaML_term_of_nonneg hα hβ hlam n
    refine hs.congr fun k ↦ ?_
    have hγpos : 0 < (υ - μ) * (k : ℝ) + β := by positivity
    have hΓne : Real.Gamma ((υ - μ) * (k : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos hγpos).ne'
    rw [mul_div_assoc, ← Real.risingPow_natCast_sub_one_div_Gamma hΓne n,
      Real.risingPow_eq_fallingPow,
      show (n : ℝ) + 1 + ((υ - μ) * (k : ℝ) + β - 1) - 1 =
        (n : ℝ) + (υ - μ) * (k : ℝ) + β - 1 by ring]
  have hsum_j : ∀ j ∈ Finset.range (m + 1),
      Summable (fun k : ℕ ↦
        (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
          (lam ^ k * Ring.multichoose ((υ - μ) * k + β) (m - j))) :=
    fun j _ ↦ (hterm_sum (m - j)).mul_left _
  have hrewrite :
      ∑ j ∈ Finset.range (m + 1),
          (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
            Real.discreteDeltaML (υ - μ) β lam (m - j : ℕ) =
        ∑ j ∈ Finset.range (m + 1), ∑' k : ℕ,
          (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
            (lam ^ k * Ring.multichoose ((υ - μ) * k + β) (m - j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.discreteDeltaML_eq_tsum_multichoose hα hβ lam (m - j), ← tsum_mul_left]
  let f : ℕ → ℝ := fun k ↦ lam ^ k * Ring.multichoose ((υ - μ) * k + (β - υ)) m
  have hf : Summable f := summable_lam_pow_mul_multichoose_add hα hlam m
  have htele :
      ∑' k : ℕ, ∑ j ∈ Finset.range (m + 1),
          (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
            (lam ^ k * Ring.multichoose ((υ - μ) * k + β) (m - j)) =
        ∑' k : ℕ, (f k - f (k + 1)) := by
    refine tsum_congr fun k ↦ ?_
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
            (Ring.multichoose (-υ) j - lam * Ring.multichoose (-μ) j) *
              (lam ^ k * Ring.multichoose ((υ - μ) * k + β) (m - j)) =
          lam ^ k * ∑ j ∈ Finset.range (m + 1),
              Ring.multichoose (-υ) j * Ring.multichoose ((υ - μ) * k + β) (m - j) -
            lam ^ (k + 1) * ∑ j ∈ Finset.range (m + 1),
              Ring.multichoose (-μ) j * Ring.multichoose ((υ - μ) * k + β) (m - j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsplit, ← Ring.multichoose_add_eq_sum_range (-υ) ((υ - μ) * k + β) m,
      ← Ring.multichoose_add_eq_sum_range (-μ) ((υ - μ) * k + β) m]
    have h1 : -υ + ((υ - μ) * (k : ℝ) + β) = (υ - μ) * (k : ℝ) + (β - υ) := by ring
    have h2 : -μ + ((υ - μ) * (k : ℝ) + β) = (υ - μ) * ((k + 1 : ℕ) : ℝ) + (β - υ) := by
      push_cast
      ring
    rw [h1, h2]
  rw [hrewrite, ← Summable.tsum_finsetSum hsum_j, htele,
    hf.tsum_sub ((summable_nat_add_iff 1).mpr hf), hf.tsum_eq_zero_add, add_sub_cancel_right]
  dsimp only [f]
  rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add]

private lemma multichoose_neg_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Ring.multichoose (-1 : ℝ) n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-1 : ℝ) (k + 2)
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
  have hfac : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))
  have heval : (ascPochhammer ℝ (k + 2)).eval (-1 : ℝ) = 0 := by
    clear hm hfac hn
    induction k with
    | zero => simp [ascPochhammer_succ_eval]
    | succ k ih =>
      have hk : k + 1 + 2 = (k + 2) + 1 := by omega
      rw [hk, ascPochhammer_succ_eval, ih, zero_mul]
  rw [heval] at hm
  exact (mul_eq_zero.mp hm).resolve_left hfac.ne'

private lemma linearImplicit_operator_on_seq {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (w : ℝ → ℝ) (k : ℕ) :
    -deltaRLDiff (υ - 2) υ w (k : ℝ) + α * deltaRLDiff (υ - 1) μ w ((k : ℝ) + υ - μ) =
      -(Ring.multichoose (-υ) (k + 2) * w (υ - 2) +
        ∑ i ∈ Finset.range (k + 2),
          (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
            w (υ - 2 + (k + 2 - i : ℕ))) := by
  have h1 := deltaRLDiff_eq_sum_multichoose (α := υ) (n := 2) (by omega)
    (by norm_num; exact hυ1) (by norm_num; exact hυ2) w k
  rw [show υ - ((2 : ℕ) : ℝ) = υ - 2 by norm_num] at h1
  have h1_split : deltaRLDiff (υ - 2) υ w (k : ℝ) =
      Ring.multichoose (-υ) (k + 2) * w (υ - 2) +
        ∑ i ∈ Finset.range (k + 2),
          Ring.multichoose (-υ) i * w (υ - 2 + (k + 2 - i : ℕ)) := by
    rw [h1, show k + 2 + 1 = (k + 2) + 1 by omega, Finset.sum_range_succ', Nat.sub_zero,
      Nat.cast_zero, add_zero, add_comm]
    congr 1
    have href := Finset.sum_range_reflect
      (fun i : ℕ ↦ Ring.multichoose (-υ) i * w (υ - 2 + ((k + 2 - i : ℕ) : ℝ))) (k + 2)
    refine Eq.trans ?_ href
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k + 2 := Finset.mem_range.mp hj
    rw [show k + 2 - (j + 1) = k + 2 - 1 - j by omega,
      show k + 2 - (k + 2 - 1 - j) = j + 1 by omega]
  have h2 := deltaRLDiff_eq_sum_multichoose (α := μ) (n := 1) (by omega)
    (by norm_num; exact hμ0) (by norm_num; exact hμ1) (fun s ↦ w (s + υ - μ)) k
  rw [show μ - ((1 : ℕ) : ℝ) = μ - 1 by norm_num] at h2
  have h2_shift : deltaRLDiff (υ - 1) μ w ((k : ℝ) + υ - μ) =
      ∑ i ∈ Finset.range (k + 2),
        Ring.multichoose (-μ) i * w (υ - 2 + (k + 2 - i : ℕ)) := by
    rw [← deltaRLDiff_shift_eq hμ0 hμ1 (k : ℝ) w, h2, show k + 1 + 1 = k + 2 by omega]
    have href := Finset.sum_range_reflect
      (fun i : ℕ ↦ Ring.multichoose (-μ) i * w (υ - 2 + ((k + 2 - i : ℕ) : ℝ))) (k + 2)
    refine Eq.trans ?_ href
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k + 2 := Finset.mem_range.mp hj
    rw [show k + 1 - j = k + 2 - 1 - j by omega,
      show k + 2 - (k + 2 - 1 - j) = j + 1 by omega,
      show μ - 1 + (j : ℝ) + υ - μ = υ - 2 + ((j + 1 : ℕ) : ℝ) by push_cast; ring]
  rw [h1_split, h2_shift, Finset.mul_sum]
  have hcongr :
      -(Ring.multichoose (-υ) (k + 2) * w (υ - 2) +
          ∑ i ∈ Finset.range (k + 2), Ring.multichoose (-υ) i * w (υ - 2 + (k + 2 - i : ℕ))) +
        ∑ i ∈ Finset.range (k + 2), α * (Ring.multichoose (-μ) i * w (υ - 2 + (k + 2 - i : ℕ))) =
      -(Ring.multichoose (-υ) (k + 2) * w (υ - 2) +
        (∑ i ∈ Finset.range (k + 2), Ring.multichoose (-υ) i * w (υ - 2 + (k + 2 - i : ℕ)) -
          ∑ i ∈ Finset.range (k + 2),
            α * (Ring.multichoose (-μ) i * w (υ - 2 + (k + 2 - i : ℕ))))) := by
    ring
  rw [hcongr, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Domain congruence for the linear implicit fractional difference operator: two functions that
agree on `dirichletDomain υ b` have equal operator values at every `k ∈ Finset.range (b + 2)`. -/
theorem linearImplicit_operator_congr {υ μ α : ℝ} {b : ℕ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {w₁ w₂ : ℝ → ℝ}
    (hw : ∀ t ∈ dirichletDomain υ b, w₁ t = w₂ t) {k : ℕ} (hk : k ∈ Finset.range (b + 2)) :
    -deltaRLDiff (υ - 2) υ w₁ (k : ℝ) + α * deltaRLDiff (υ - 1) μ w₁ ((k : ℝ) + υ - μ) =
      -deltaRLDiff (υ - 2) υ w₂ (k : ℝ) + α * deltaRLDiff (υ - 1) μ w₂ ((k : ℝ) + υ - μ) := by
  have hklt : k < b + 2 := Finset.mem_range.mp hk
  rw [linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 w₁ k,
    linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 w₂ k,
    hw _ (left_mem_dirichletDomain υ b)]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hw _ (mem_dirichletDomain_iff.mpr ⟨k + 2 - i, by omega, rfl⟩)]

/-- Additivity of the linear implicit fractional difference operator
`-Δ^υ_{υ - 2} w(k) + α Δ^μ_{υ - 1} w(k + υ - μ)` for `1 < υ < 2` and `0 < μ < 1`. -/
theorem linearImplicit_operator_add {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (w₁ w₂ : ℝ → ℝ) (k : ℕ) :
    -deltaRLDiff (υ - 2) υ (fun t ↦ w₁ t + w₂ t) (k : ℝ) +
        α * deltaRLDiff (υ - 1) μ (fun t ↦ w₁ t + w₂ t) ((k : ℝ) + υ - μ) =
      (-deltaRLDiff (υ - 2) υ w₁ (k : ℝ) + α * deltaRLDiff (υ - 1) μ w₁ ((k : ℝ) + υ - μ)) +
        (-deltaRLDiff (υ - 2) υ w₂ (k : ℝ) + α * deltaRLDiff (υ - 1) μ w₂ ((k : ℝ) + υ - μ)) := by
  rw [linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 (fun t ↦ w₁ t + w₂ t) k,
    linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 w₁ k,
    linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 w₂ k]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private lemma linearImplicit_operator_sub {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (w₁ w₂ : ℝ → ℝ) (k : ℕ) :
    -deltaRLDiff (υ - 2) υ (fun t ↦ w₁ t - w₂ t) (k : ℝ) +
        α * deltaRLDiff (υ - 1) μ (fun t ↦ w₁ t - w₂ t) ((k : ℝ) + υ - μ) =
      (-deltaRLDiff (υ - 2) υ w₁ (k : ℝ) + α * deltaRLDiff (υ - 1) μ w₁ ((k : ℝ) + υ - μ)) -
        (-deltaRLDiff (υ - 2) υ w₂ (k : ℝ) + α * deltaRLDiff (υ - 1) μ w₂ ((k : ℝ) + υ - μ)) := by
  rw [linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 (fun t ↦ w₁ t - w₂ t) k,
    linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 w₁ k,
    linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 w₂ k]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma linearImplicit_basisA_eq {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1) (A : ℝ) :
    let wA : ℝ → ℝ := fun t ↦
      (Real.discreteDeltaML (υ - μ) (υ - 1) α (t - υ + 2) +
        α * (1 - υ) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) -
        α * Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2)) * A
    wA (υ - 2) = A ∧ wA (υ - 1) = (υ - 1) * A ∧
      ∀ k : ℕ, -deltaRLDiff (υ - 2) υ wA (k : ℝ) +
        α * deltaRLDiff (υ - 1) μ wA ((k : ℝ) + υ - μ) = 0 := by
  intro wA
  have hne : 1 - α ≠ 0 := by
    have hlt := (abs_lt.mp hα).2
    linarith
  have h0 : wA (υ - 2) = A := by
    dsimp only [wA]
    rw [show (υ - 2) - υ + 2 = (0 : ℝ) by ring, show (υ - 2) - υ + 1 = (-1 : ℝ) by ring,
      Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα,
      Real.discreteDeltaML_at_neg_one,
      Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα]
    field_simp [hne]
    ring
  have h1 : wA (υ - 1) = (υ - 1) * A := by
    dsimp only [wA]
    rw [show (υ - 1) - υ + 2 = (1 : ℝ) by ring, show (υ - 1) - υ + 1 = (0 : ℝ) by ring,
      Real.discreteDeltaML_at_one (by linarith) (by linarith) hα,
      Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα,
      Real.discreteDeltaML_at_one (by linarith) (by linarith) hα]
    field_simp [hne]
    ring
  refine ⟨h0, h1, fun k ↦ ?_⟩
  rw [linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 wA k, h0]
  have hsplit : ∑ i ∈ Finset.range (k + 2),
      (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
        wA (υ - 2 + ((k + 2 - i : ℕ) : ℝ)) =
      A * (∑ i ∈ Finset.range (k + 2),
          (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
            Real.discreteDeltaML (υ - μ) (υ - 1) α ((k + 2 - i : ℕ) : ℝ) +
        α * (1 - υ) * ∑ i ∈ Finset.range (k + 2),
          (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
            Real.discreteDeltaML (υ - μ) υ α ((k + 1 - i : ℕ) : ℝ) -
        α * ∑ i ∈ Finset.range (k + 2),
          (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
            Real.discreteDeltaML (υ - μ) (υ - μ) α ((k + 2 - i : ℕ) : ℝ)) := by
    simp only [mul_sub, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < k + 2 := Finset.mem_range.mp hi
    dsimp only [wA]
    have ha1 : υ - 2 + ((k + 2 - i : ℕ) : ℝ) - υ + 2 = ((k + 2 - i : ℕ) : ℝ) := by ring
    have ha2 : υ - 2 + ((k + 2 - i : ℕ) : ℝ) - υ + 1 = ((k + 1 - i : ℕ) : ℝ) := by
      have hsub : k + 2 - i = (k + 1 - i) + 1 := by omega
      rw [hsub]
      push_cast
      ring
    rw [ha1, ha2]
    ring
  have hs1 : ∑ i ∈ Finset.range (k + 2),
      (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
        Real.discreteDeltaML (υ - μ) (υ - 1) α ((k + 2 - i : ℕ) : ℝ) =
      -(Ring.multichoose (-υ) (k + 2) - α * Ring.multichoose (-μ) (k + 2)) *
        (1 - α)⁻¹ := by
    have hfull := sum_sub_mul_discreteDeltaML_general (υ := υ) (μ := μ) (β := υ - 1) (lam := α)
      (by linarith) (by linarith) hα (k + 2)
    rw [show (k + 2) + 1 = (k + 2) + 1 by rfl, Finset.sum_range_succ, Nat.sub_self,
      Nat.cast_zero, Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα,
      show υ - 1 - υ = (-1 : ℝ) by ring, multichoose_neg_one_of_two_le (by omega)] at hfull
    linarith
  have hs2 : ∑ i ∈ Finset.range (k + 2),
      (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
        Real.discreteDeltaML (υ - μ) υ α ((k + 1 - i : ℕ) : ℝ) = 0 := by
    have hfull := Real.sum_sub_mul_discreteDeltaML_eq (υ := υ) (μ := μ) (lam := α)
      (by linarith) (by linarith) hα (k + 1)
    rw [show (k + 1) + 1 = k + 2 by omega] at hfull
    simpa using hfull
  have hs3 : ∑ i ∈ Finset.range (k + 2),
      (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
        Real.discreteDeltaML (υ - μ) (υ - μ) α ((k + 2 - i : ℕ) : ℝ) =
      Ring.multichoose (-μ) (k + 2) -
        (Ring.multichoose (-υ) (k + 2) - α * Ring.multichoose (-μ) (k + 2)) * (1 - α)⁻¹ := by
    have hfull := sum_sub_mul_discreteDeltaML_general (υ := υ) (μ := μ) (β := υ - μ) (lam := α)
      (by linarith) (by linarith) hα (k + 2)
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero,
      Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα,
      show (υ - μ) - υ = -μ by ring] at hfull
    linarith
  rw [hsplit, hs1, hs2, hs3]
  have hcancel : Ring.multichoose (-υ) (k + 2) * A +
      A * (-(Ring.multichoose (-υ) (k + 2) - α * Ring.multichoose (-μ) (k + 2)) * (1 - α)⁻¹ +
        α * (1 - υ) * 0 - α * (Ring.multichoose (-μ) (k + 2) -
        (Ring.multichoose (-υ) (k + 2) - α * Ring.multichoose (-μ) (k + 2)) * (1 - α)⁻¹)) = 0 := by
    field_simp [hne]
    ring
  rw [hcancel, neg_zero]

/-- Homogeneous basis solution `wB(t) = (1 - α) e_{υ - μ, υ}(α, t - υ + 1) B` satisfying
`wB(υ - 2) = 0`, `wB(υ - 1) = B`, and `-Δ^υ_{υ - 2} wB(k) + α Δ^μ_{υ - 1} wB(k + υ - μ) = 0`
for all `k : ℕ` when `1 < υ < 2`, `0 < μ < 1`, and `|α| < 1`. -/
theorem linearImplicit_basisB_eq {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1) (B : ℝ) :
    let wB : ℝ → ℝ := fun t ↦ (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) * B
    wB (υ - 2) = 0 ∧ wB (υ - 1) = B ∧
      ∀ k : ℕ, -deltaRLDiff (υ - 2) υ wB (k : ℝ) +
        α * deltaRLDiff (υ - 1) μ wB ((k : ℝ) + υ - μ) = 0 := by
  intro wB
  have hne : 1 - α ≠ 0 := by
    have hlt := (abs_lt.mp hα).2
    linarith
  have h0 : wB (υ - 2) = 0 := by
    dsimp only [wB]
    rw [show (υ - 2) - υ + 1 = (-1 : ℝ) by ring, Real.discreteDeltaML_at_neg_one, mul_zero,
      zero_mul]
  have h1 : wB (υ - 1) = B := by
    dsimp only [wB]
    rw [show (υ - 1) - υ + 1 = (0 : ℝ) by ring,
      Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα]
    field_simp [hne]
  refine ⟨h0, h1, fun k ↦ ?_⟩
  rw [linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 wB k, h0, mul_zero, zero_add]
  have hsum : ∑ i ∈ Finset.range (k + 2),
      (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
        wB (υ - 2 + ((k + 2 - i : ℕ) : ℝ)) = 0 := by
    have hcongr : ∑ i ∈ Finset.range (k + 2),
        (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
          wB (υ - 2 + ((k + 2 - i : ℕ) : ℝ)) =
        ((1 - α) * B) * ∑ i ∈ Finset.range (k + 2),
          (Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i) *
            Real.discreteDeltaML (υ - μ) υ α ((k + 1 - i : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i < k + 2 := Finset.mem_range.mp hi
      have ha : υ - 2 + ((k + 2 - i : ℕ) : ℝ) - υ + 1 = ((k + 1 - i : ℕ) : ℝ) := by
        have hsub : k + 2 - i = (k + 1 - i) + 1 := by omega
        rw [hsub]
        push_cast
        ring
      dsimp only [wB]
      rw [ha]
      ring
    have hfull := Real.sum_sub_mul_discreteDeltaML_eq (υ := υ) (μ := μ) (lam := α)
      (by linarith) (by linarith) hα (k + 1)
    rw [show (k + 1) + 1 = k + 2 by omega] at hfull
    rw [hcongr, hfull]
    simp
  rw [hsum, neg_zero]

private lemma raySum_discreteDeltaML_at_add_natCast {υ μ α : ℝ} (h : ℝ → ℝ)
    (n : ℕ) :
    raySum (υ - 1) (υ - 2 + (n : ℝ))
        (fun s ↦ Real.discreteDeltaML (υ - μ) υ α ((υ - 2 + (n : ℝ)) - s - 1) * h s) =
      ∑ r ∈ Finset.range (n - 1),
        Real.discreteDeltaML (υ - μ) υ α ((n - 2 - r : ℕ) : ℝ) * h (υ - 1 + (r : ℝ)) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, add_zero, Nat.zero_sub, Finset.range_zero, Finset.sum_empty,
      raySum_of_lt (by linarith)]
  | succ n =>
    cases n with
    | zero =>
      rw [Nat.cast_one, show υ - 2 + 1 = υ - 1 by ring, raySum_self, sub_self,
        show (0 : ℝ) - 1 = (-1 : ℝ) by ring, Real.discreteDeltaML_at_neg_one, zero_mul,
        Nat.sub_self, Finset.range_zero, Finset.sum_empty]
    | succ m =>
      have htop : υ - 2 + ((m + 2 : ℕ) : ℝ) = (υ - 1) + ((m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [htop, raySum_add_natCast, show m + 1 + 1 = (m + 1) + 1 by omega, Finset.sum_range_succ,
        show (υ - 1) + ((m + 1 : ℕ) : ℝ) - (υ - 1 + ((m + 1 : ℕ) : ℝ)) - 1 =
          (-1 : ℝ) by ring,
        Real.discreteDeltaML_at_neg_one, zero_mul, add_zero, show m + 2 - 1 = m + 1 by omega]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m + 1 := Finset.mem_range.mp hr
      have harg : (υ - 1) + ((m + 1 : ℕ) : ℝ) - ((υ - 1) + (r : ℝ)) - 1 =
          ((m + 2 - 2 - r : ℕ) : ℝ) := by
        have hsub : m + 2 - 2 - r = m - r := by omega
        rw [hsub, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [harg]

/-- Inhomogeneous convolution solution `wh(t) = -raySum (υ - 1) t (s ↦ e_{υ - μ, υ}(α, t - s - 1)
* h s)` satisfying vanishing initial conditions `wh(υ - 2) = 0`, `wh(υ - 1) = 0`, and
`-Δ^υ_{υ - 2} wh(k) + α Δ^μ_{υ - 1} wh(k + υ - μ) = h(k + υ - 1)` for all `k : ℕ` when
`1 < υ < 2`, `0 < μ < 1`, and `|α| < 1`. -/
theorem linearImplicit_basisH_eq {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1) (h : ℝ → ℝ) :
    let wh : ℝ → ℝ := fun t ↦
      -raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s)
    wh (υ - 2) = 0 ∧ wh (υ - 1) = 0 ∧
      ∀ k : ℕ, -deltaRLDiff (υ - 2) υ wh (k : ℝ) +
        α * deltaRLDiff (υ - 1) μ wh ((k : ℝ) + υ - μ) = h ((k : ℝ) + υ - 1) := by
  intro wh
  have h0 : wh (υ - 2) = 0 := by
    dsimp only [wh]
    rw [raySum_of_lt (by linarith), neg_zero]
  have h1 : wh (υ - 1) = 0 := by
    dsimp only [wh]
    rw [raySum_self, sub_self, show (0 : ℝ) - 1 = (-1 : ℝ) by ring,
      Real.discreteDeltaML_at_neg_one, zero_mul, neg_zero]
  refine ⟨h0, h1, fun k ↦ ?_⟩
  rw [linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 wh k, h0, mul_zero, zero_add]
  let c : ℕ → ℝ := fun i ↦ Ring.multichoose (-υ) i - α * Ring.multichoose (-μ) i
  let K : ℕ → ℝ := fun m ↦ Real.discreteDeltaML (υ - μ) υ α (m : ℝ)
  have hterm : ∑ i ∈ Finset.range (k + 2),
      c i * wh (υ - 2 + ((k + 2 - i : ℕ) : ℝ)) =
      -∑ i ∈ Finset.range (k + 1),
        ∑ r ∈ Finset.range (k + 1 - i), c i * (K (k - i - r) * h (υ - 1 + (r : ℝ))) := by
    rw [Finset.sum_range_succ, show k + 2 - (k + 1) = 1 by omega, Nat.cast_one,
      show υ - 2 + 1 = υ - 1 by ring, h1, mul_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < k + 1 := Finset.mem_range.mp hi
    dsimp only [wh]
    rw [raySum_discreteDeltaML_at_add_natCast h (k + 2 - i), mul_neg, Finset.mul_sum,
      show k + 2 - i - 1 = k + 1 - i by omega]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsub : k + 2 - i - 2 - r = k - i - r := by omega
    rw [hsub]
  have hswap : (∑ i ∈ Finset.range (k + 1),
      ∑ r ∈ Finset.range (k + 1 - i), c i * (K (k - i - r) * h (υ - 1 + (r : ℝ)))) =
      ∑ r ∈ Finset.range (k + 1), h (υ - 1 + (r : ℝ)) *
        ∑ i ∈ Finset.range (k - r + 1), c i * K (k - r - i) := by
    have hrhs : (∑ r ∈ Finset.range (k + 1), h (υ - 1 + (r : ℝ)) *
          ∑ i ∈ Finset.range (k - r + 1), c i * K (k - r - i)) =
        ∑ r ∈ Finset.range (k + 1),
          ∑ i ∈ Finset.range (k - r + 1), h (υ - 1 + (r : ℝ)) * (c i * K (k - r - i)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro p₁ _ p₂ _ hpeq
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff] at hpeq
      rcases hpeq with ⟨rfl, hfst⟩
      congr 1
      exact eq_of_heq hfst
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · intro p hp
      have hsub : k - p.1 - p.2 = k - p.2 - p.1 := by omega
      rw [hsub]
      ring
  have hcol : ∑ r ∈ Finset.range (k + 1), h (υ - 1 + (r : ℝ)) *
      ∑ i ∈ Finset.range (k - r + 1), c i * K (k - r - i) = h ((k : ℝ) + υ - 1) := by
    have hcongr : ∑ r ∈ Finset.range (k + 1), h (υ - 1 + (r : ℝ)) *
        ∑ i ∈ Finset.range (k - r + 1), c i * K (k - r - i) =
        ∑ r ∈ Finset.range (k + 1),
          (if r = k then h (υ - 1 + (r : ℝ)) else 0) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < k + 1 := Finset.mem_range.mp hr
      have hrec := Real.sum_sub_mul_discreteDeltaML_eq (υ := υ) (μ := μ) (lam := α)
        (by linarith) (by linarith) hα (k - r)
      dsimp only [c, K]
      rw [hrec]
      by_cases hrk : r = k
      · subst hrk
        simp
      · have hksub : k - r ≠ 0 := by omega
        simp [hksub, hrk]
    rw [hcongr, Finset.sum_ite_eq']
    simp only [Finset.mem_range, lt_add_one, ↓reduceIte]
    congr 1
    ring
  rw [hterm, hswap, hcol, neg_neg]

private lemma linearImplicit_zero_ivp_eq {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1) (N : ℕ) {u : ℝ → ℝ}
    (h0 : u (υ - 2) = 0) (h1 : u (υ - 1) = 0)
    (heq : ∀ k ∈ Finset.range N,
      -deltaRLDiff (υ - 2) υ u (k : ℝ) + α * deltaRLDiff (υ - 1) μ u ((k : ℝ) + υ - μ) = 0) :
    ∀ m : ℕ, m ≤ N + 1 → u (υ - 2 + (m : ℝ)) = 0 := by
  have hne : 1 - α ≠ 0 := by
    have hlt := (abs_lt.mp hα).2
    linarith
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simpa using h0
    | succ m =>
      cases m with
      | zero => simpa [show υ - 2 + 1 = υ - 1 by ring] using h1
      | succ k =>
        have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        have hstep := heq k hkN
        rw [linearImplicit_operator_on_seq hυ1 hυ2 hμ0 hμ1 u k, h0, mul_zero, zero_add,
          neg_eq_zero] at hstep
        rw [Finset.sum_range_succ'] at hstep
        have hrest : ∑ j ∈ Finset.range (k + 1),
            (Ring.multichoose (-υ) (j + 1) - α * Ring.multichoose (-μ) (j + 1)) *
              u (υ - 2 + ((k + 2 - (j + 1) : ℕ) : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjlt : j < k + 1 := Finset.mem_range.mp hj
          rw [ih (k + 2 - (j + 1)) (by omega) (by omega), mul_zero]
        rw [hrest, zero_add, Nat.sub_zero, Ring.multichoose_zero_right,
          Ring.multichoose_zero_right, mul_one] at hstep
        exact (mul_eq_zero.mp hstep).resolve_left hne

/-- Explicit initial-value representation on `[υ - 2, υ - 2 + (N + 1)]`: whenever
`-Δ^υ_{υ - 2} y(k) + α Δ^μ_{υ - 1} y(k + υ - μ) = h(k + υ - 1)` holds for all `k < N`, the value
`y(t)` at any grid point `t = υ - 2 + m` (`m ≤ N + 1`) is expressed explicitly in terms of
`A = y(υ - 2)`, `B = (1 - υ) y(υ - 2) + y(υ - 1)`, and `h` via `Real.discreteDeltaML`. -/
theorem linearImplicit_ivp_eq {υ μ α : ℝ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1) (N : ℕ) {h y : ℝ → ℝ}
    (heq : ∀ k ∈ Finset.range N,
      -deltaRLDiff (υ - 2) υ y (k : ℝ) +
        α * deltaRLDiff (υ - 1) μ y ((k : ℝ) + υ - μ) = h ((k : ℝ) + υ - 1)) :
    ∀ m : ℕ, m ≤ N + 1 →
      let t : ℝ := υ - 2 + (m : ℝ)
      let A : ℝ := y (υ - 2)
      let B : ℝ := (1 - υ) * y (υ - 2) + y (υ - 1)
      y t =
        (Real.discreteDeltaML (υ - μ) (υ - 1) α (t - υ + 2) +
            α * (1 - υ) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) -
            α * Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2)) * A +
          (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) * B -
          raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s) := by
  let A : ℝ := y (υ - 2)
  let B : ℝ := (1 - υ) * y (υ - 2) + y (υ - 1)
  let wA : ℝ → ℝ := fun t ↦
    (Real.discreteDeltaML (υ - μ) (υ - 1) α (t - υ + 2) +
      α * (1 - υ) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) -
      α * Real.discreteDeltaML (υ - μ) (υ - μ) α (t - υ + 2)) * A
  let wB : ℝ → ℝ := fun t ↦ (1 - α) * Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) * B
  let wh : ℝ → ℝ := fun t ↦
    -raySum (υ - 1) t (fun s ↦ Real.discreteDeltaML (υ - μ) υ α (t - s - 1) * h s)
  obtain ⟨hA0, hA1, hApde⟩ := linearImplicit_basisA_eq hυ1 hυ2 hμ0 hμ1 hα A
  obtain ⟨hB0, hB1, hBpde⟩ := linearImplicit_basisB_eq hυ1 hυ2 hμ0 hμ1 hα B
  obtain ⟨hH0, hH1, hHpde⟩ := linearImplicit_basisH_eq hυ1 hυ2 hμ0 hμ1 hα h
  let u : ℝ → ℝ := fun t ↦ y t - (wA t + wB t + wh t)
  have hu0 : u (υ - 2) = 0 := by
    dsimp only [u, wA, wB, wh] at hA0 hB0 hH0 ⊢
    rw [hA0, hB0, hH0]
    ring
  have hu1 : u (υ - 1) = 0 := by
    dsimp only [u, wA, wB, wh] at hA1 hB1 hH1 ⊢
    rw [hA1, hB1, hH1]
    dsimp only [A, B]
    ring
  have hupde : ∀ k ∈ Finset.range N,
      -deltaRLDiff (υ - 2) υ u (k : ℝ) + α * deltaRLDiff (υ - 1) μ u ((k : ℝ) + υ - μ) = 0 := by
    intro k hk
    dsimp only [u]
    rw [linearImplicit_operator_sub hυ1 hυ2 hμ0 hμ1 y (fun t ↦ wA t + wB t + wh t) k,
      linearImplicit_operator_add hυ1 hυ2 hμ0 hμ1 (fun t ↦ wA t + wB t) wh k,
      linearImplicit_operator_add hυ1 hυ2 hμ0 hμ1 wA wB k,
      heq k hk, hApde k, hBpde k, hHpde k]
    ring
  intro m hm
  have hum := linearImplicit_zero_ivp_eq hυ1 hυ2 hμ0 hμ1 hα N hu0 hu1 hupde m hm
  dsimp only [u, wA, wB, wh, A, B] at hum ⊢
  linarith

end InitialValueRepresentation

end Papers.arxiv_2212_08851
