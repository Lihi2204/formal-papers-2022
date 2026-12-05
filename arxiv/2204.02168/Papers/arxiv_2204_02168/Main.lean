module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Ponton, "A direct proof of the
   irrationality of $\tan^2(r \pi)$", arXiv:2204.02168 (v1), https://arxiv.org/abs/2204.02168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02168.Polynomial

/-!
# Main Irrationality Theorems for $\tan^2(r\pi)$, $\tan(r\pi)$, $\cos^2(r\pi)$, and $\cos(r\pi)$

Formalizes the main theorem and corollaries of Lionel Ponton, *"A direct proof of the
irrationality of $\tan^2(r \pi)$"* (`arXiv:2204.02168v1`).

## Main declarations

- `tan_zero_sq`, `tan_pi_div_four_sq`, `tan_pi_div_six_sq`, and `tan_pi_div_three_sq`: the four
  rational values $0 = \tan^2(0)$, $1 = \tan^2(\pi/4)$, $1/3 = \tan^2(\pi/6)$, and
  $3 = \tan^2(\pi/3)$.
- `Papers.«arxiv-2204.02168».irrational_tan_rat_mul_pi_sq` and
  `Papers.«arxiv-2204.02168».irrational_tan_rat_mul_pi_sq_of_not_int_two_mul`: irrationality of
  $\tan^2(r\pi)$ for $r \in \mathbb{Q}$ ($r.\mathrm{den} \neq 2$) outside $\{0, 1, 1/3, 3\}$.
- `Papers.«arxiv-2204.02168».irrational_tan_rat_mul_pi`: corollary for $\tan(r\pi)$ outside
  $\{-1, 0, 1\}$.
- `Papers.«arxiv-2204.02168».irrational_cos_rat_mul_pi_sq` and
  `Papers.«arxiv-2204.02168».irrational_cos_rat_mul_pi`: corollaries for $\cos^2(r\pi)$ outside
  $\{0, 1, 1/2, 1/4, 3/4\}$ and $\cos(r\pi)$ outside $\{0, \pm 1, \pm 1/2\}$.
- `Papers.«arxiv-2204.02168».irrational_tan_pi_div_eight_sq`: non-vacuity witness at $r = 1/8$.

## Source correspondence

- `main.tex`, abstract (line 110) and concluding theorems (lines
  148 and 150).
-/

namespace Papers.arxiv_2204_02168

public section

/-- $\tan^2(0) = 0$ (`main.tex`, line 148). -/
theorem tan_zero_sq : Real.tan 0 ^ 2 = 0 := by
  simp

/-- $\tan^2(\pi / 4) = 1$ (`main.tex`, line 148). -/
theorem tan_pi_div_four_sq : Real.tan (Real.pi / 4) ^ 2 = 1 := by
  rw [Real.tan_pi_div_four, one_pow]

/-- $\tan^2(\pi / 6) = 1 / 3$ (`main.tex`, line 148). -/
theorem tan_pi_div_six_sq : Real.tan (Real.pi / 6) ^ 2 = 1 / 3 := by
  rw [Real.tan_pi_div_six, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- $\tan^2(\pi / 3) = 3$ (`main.tex`, line 148). -/
theorem tan_pi_div_three_sq : Real.tan (Real.pi / 3) ^ 2 = 3 := by
  rw [Real.tan_pi_div_three, Real.sq_sqrt (by norm_num)]

/-- Main theorem in rational-value form (`main.tex`, lines 113 and 148): if $r = d/n \in \mathbb{Q}$
in lowest terms has $n \neq 2$ (`r.den ≠ 2`) and $\tan^2(r\pi)$ is rational, then
$\tan^2(r\pi) \in \{0, 1, 1/3, 3\}$. -/
theorem tan_rat_mul_pi_sq_mem_of_not_irrational {r : ℚ} (hr : r.den ≠ 2)
    (hnot : ¬ Irrational (Real.tan (r * Real.pi) ^ 2)) :
    Real.tan (r * Real.pi) ^ 2 ∈ ({0, 1, 1 / 3, 3} : Set ℝ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h0 : Real.tan (r * Real.pi) ^ 2 = 0
  · exact Or.inl h0
  by_cases h1 : Real.tan (r * Real.pi) ^ 2 = 1
  · exact Or.inr (Or.inl h1)
  have hrat : ∃ q : ℚ, (q : ℝ) = Real.tan (r * Real.pi) ^ 2 := by
    by_contra hno
    exact hnot hno
  rcases hrat with ⟨q, hq_eq⟩
  have hq0 : q ≠ 0 := fun h => h0 (by rw [← hq_eq, h, Rat.cast_zero])
  have hq1 : q ≠ 1 := fun h => h1 (by rw [← hq_eq, h, Rat.cast_one])
  have hq_spec : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan (r * Real.pi) ^ 2 = (q : ℝ) :=
    ⟨q, hq0, hq1, hq_eq.symm⟩
  have hcos : Real.cos (r * Real.pi) ≠ 0 := by
    rwa [ne_eq, cos_rat_mul_pi_eq_zero_iff]
  obtain ⟨k, m, r', hm, hden', hr'_cast⟩ := exists_two_pow_mul_odd_den hr hq_spec
  have harg' : (r' : ℝ) * Real.pi = ((2 ^ k : ℕ) : ℝ) * (r * Real.pi) := by
    rw [hr'_cast]
    ring
  obtain ⟨hcos_k, hq_k⟩ := exists_rat_tan_two_pow_mul_sq k hcos hq_spec
  rw [← harg'] at hcos_k hq_k
  have hodd_res := tan_sq_mem_third_three_of_odd_den hm hden' hcos_k hq_k
  rw [harg'] at hodd_res
  rcases tan_sq_mem_third_three_of_two_pow_mul k hcos hq_spec hodd_res with h13 | h3
  · exact Or.inr (Or.inr (Or.inl h13))
  · exact Or.inr (Or.inr (Or.inr h3))

/-- Main theorem (`main.tex`, lines 113 and 148): for $r \in \mathbb{Q}$ with
$r.\mathrm{den} \neq 2$, $\tan^2(r\pi)$ is irrational unless it equals $0$, $1$, $1/3$, or $3$. -/
theorem irrational_tan_rat_mul_pi_sq {r : ℚ} (hr : r.den ≠ 2)
    (h0 : Real.tan (r * Real.pi) ^ 2 ≠ 0)
    (h1 : Real.tan (r * Real.pi) ^ 2 ≠ 1)
    (h13 : Real.tan (r * Real.pi) ^ 2 ≠ 1 / 3)
    (h3 : Real.tan (r * Real.pi) ^ 2 ≠ 3) :
    Irrational (Real.tan (r * Real.pi) ^ 2) := by
  intro hnot
  have hmem := tan_rat_mul_pi_sq_mem_of_not_irrational hr (fun h => h hnot)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h
  · exact h0 h
  · exact h1 h
  · exact h13 h
  · exact h3 h

/-- Abstract statement (`main.tex`, line 110): given $r \in \mathbb{Q}$ such that $2r$ is not an
integer (`¬ ∃ k : ℤ, 2 * r = k`), $\tan^2(r\pi)$ is irrational unless it equals $0$, $1$, $3$, or
$1/3$. -/
theorem irrational_tan_rat_mul_pi_sq_of_not_int_two_mul {r : ℚ}
    (hr : ¬ ∃ k : ℤ, 2 * r = k)
    (h0 : Real.tan (r * Real.pi) ^ 2 ≠ 0)
    (h1 : Real.tan (r * Real.pi) ^ 2 ≠ 1)
    (h13 : Real.tan (r * Real.pi) ^ 2 ≠ 1 / 3)
    (h3 : Real.tan (r * Real.pi) ^ 2 ≠ 3) :
    Irrational (Real.tan (r * Real.pi) ^ 2) := by
  have hr2 : r.den ≠ 2 := by
    intro hden
    refine hr ⟨r.num, ?_⟩
    have hq : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    nth_rw 1 [hq]
    rw [hden]
    push_cast
    ring
  exact irrational_tan_rat_mul_pi_sq hr2 h0 h1 h13 h3

/-- First corollary (`main.tex`, line 150): for $r \in \mathbb{Q}$ with $r.\mathrm{den} \neq 2$,
$\tan(r\pi)$ is irrational unless it equals $-1$, $0$, or $1$. -/
theorem irrational_tan_rat_mul_pi {r : ℚ} (hr : r.den ≠ 2)
    (h0 : Real.tan (r * Real.pi) ≠ 0)
    (h1 : Real.tan (r * Real.pi) ≠ 1)
    (hm1 : Real.tan (r * Real.pi) ≠ -1) :
    Irrational (Real.tan (r * Real.pi)) := by
  intro hnot
  rcases hnot with ⟨q, hq⟩
  have hnot_sq : ¬ Irrational (Real.tan (r * Real.pi) ^ 2) := by
    refine fun hirr => hirr ⟨q ^ 2, ?_⟩
    push_cast
    rw [hq]
  have hmem := tan_rat_mul_pi_sq_mem_of_not_irrational hr hnot_sq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h
  · exact h0 (sq_eq_zero_iff.mp h)
  · rcases sq_eq_one_iff.mp h with hpos | hneg
    · exact h1 hpos
    · exact hm1 hneg
  · rw [← hq] at h
    have hsq : ((3 * q : ℚ) : ℝ) ^ 2 = 3 := by
      push_cast
      linear_combination 9 * h
    have habs : |((3 * q : ℚ) : ℝ)| = Real.sqrt 3 := by
      rw [← hsq, Real.sqrt_sq_eq_abs]
    have hrat3 : ¬ Irrational (Real.sqrt 3) := by
      rw [← habs]
      by_cases hnonneg : 0 ≤ ((3 * q : ℚ) : ℝ)
      · rw [abs_of_nonneg hnonneg]
        exact fun hirr => hirr ⟨3 * q, rfl⟩
      · rw [abs_of_neg (lt_of_not_ge hnonneg)]
        exact fun hirr => hirr ⟨-(3 * q), by push_cast; rfl⟩
    exact hrat3 (Nat.Prime.irrational_sqrt Nat.prime_three)
  · have habs : |(q : ℝ)| = Real.sqrt 3 := by
      rw [hq, ← h, Real.sqrt_sq_eq_abs]
    have hrat3 : ¬ Irrational (Real.sqrt 3) := by
      rw [← habs]
      by_cases hnonneg : 0 ≤ (q : ℝ)
      · rw [abs_of_nonneg hnonneg]
        exact fun hirr => hirr ⟨q, rfl⟩
      · rw [abs_of_neg (lt_of_not_ge hnonneg)]
        exact fun hirr => hirr ⟨-q, by push_cast; rfl⟩
    exact hrat3 (Nat.Prime.irrational_sqrt Nat.prime_three)

/-- Second corollary (`main.tex`, line 150): for any $r \in \mathbb{Q}$, $\cos^2(r\pi)$ is
irrational unless it equals $0$, $1$, $1/2$, $1/4$, or $3/4$. -/
theorem irrational_cos_rat_mul_pi_sq (r : ℚ)
    (h0 : Real.cos (r * Real.pi) ^ 2 ≠ 0)
    (h1 : Real.cos (r * Real.pi) ^ 2 ≠ 1)
    (h12 : Real.cos (r * Real.pi) ^ 2 ≠ 1 / 2)
    (h14 : Real.cos (r * Real.pi) ^ 2 ≠ 1 / 4)
    (h34 : Real.cos (r * Real.pi) ^ 2 ≠ 3 / 4) :
    Irrational (Real.cos (r * Real.pi) ^ 2) := by
  have hcos : Real.cos (r * Real.pi) ≠ 0 := (pow_ne_zero_iff (by norm_num)).mp h0
  have hr : r.den ≠ 2 := by
    rw [ne_eq, ← cos_rat_mul_pi_eq_zero_iff]
    exact hcos
  have hid : 1 + Real.tan (r * Real.pi) ^ 2 = (Real.cos (r * Real.pi) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hcos2 : Real.cos (r * Real.pi) ^ 2 ≠ 0 := h0
    field_simp [hcos2]
    linarith [Real.sin_sq_add_cos_sq (r * Real.pi)]
  intro hnot
  rcases hnot with ⟨q, hq⟩
  have hnot_tan : ¬ Irrational (Real.tan (r * Real.pi) ^ 2) := by
    refine fun hirr => hirr ⟨q⁻¹ - 1, ?_⟩
    push_cast
    rw [hq]
    linarith [hid]
  have hmem := tan_rat_mul_pi_sq_mem_of_not_irrational hr hnot_tan
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with ht | ht | ht | ht
  · apply h1
    have hinv : (Real.cos (r * Real.pi) ^ 2)⁻¹ = 1 := by linarith [hid, ht]
    exact inv_eq_one.mp hinv
  · apply h12
    have hinv : (Real.cos (r * Real.pi) ^ 2)⁻¹ = 2 := by linarith [hid, ht]
    have h2 : Real.cos (r * Real.pi) ^ 2 * 2 = 1 := by
      calc
        Real.cos (r * Real.pi) ^ 2 * 2 =
            Real.cos (r * Real.pi) ^ 2 * (Real.cos (r * Real.pi) ^ 2)⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel₀ h0
    linarith
  · apply h34
    have hinv : (Real.cos (r * Real.pi) ^ 2)⁻¹ = 4 / 3 := by linarith [hid, ht]
    have h43 : Real.cos (r * Real.pi) ^ 2 * (4 / 3) = 1 := by
      calc
        Real.cos (r * Real.pi) ^ 2 * (4 / 3) =
            Real.cos (r * Real.pi) ^ 2 * (Real.cos (r * Real.pi) ^ 2)⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel₀ h0
    linarith
  · apply h14
    have hinv : (Real.cos (r * Real.pi) ^ 2)⁻¹ = 4 := by linarith [hid, ht]
    have h4 : Real.cos (r * Real.pi) ^ 2 * 4 = 1 := by
      calc
        Real.cos (r * Real.pi) ^ 2 * 4 =
            Real.cos (r * Real.pi) ^ 2 * (Real.cos (r * Real.pi) ^ 2)⁻¹ := by rw [hinv]
        _ = 1 := mul_inv_cancel₀ h0
    linarith

/-- Third corollary (`main.tex`, line 150): for any $r \in \mathbb{Q}$, $\cos(r\pi)$ is irrational
unless it equals $0$, $\pm 1$, or $\pm 1 / 2$. -/
theorem irrational_cos_rat_mul_pi (r : ℚ)
    (h0 : Real.cos (r * Real.pi) ≠ 0)
    (h1 : Real.cos (r * Real.pi) ≠ 1)
    (hm1 : Real.cos (r * Real.pi) ≠ -1)
    (h12 : Real.cos (r * Real.pi) ≠ 1 / 2)
    (hm12 : Real.cos (r * Real.pi) ≠ -1 / 2) :
    Irrational (Real.cos (r * Real.pi)) := by
  intro hnot
  rcases hnot with ⟨q, hq⟩
  have hnot_sq : ¬ Irrational (Real.cos (r * Real.pi) ^ 2) := by
    refine fun hirr => hirr ⟨q ^ 2, ?_⟩
    push_cast
    rw [hq]
  apply irrational_cos_rat_mul_pi_sq r (pow_ne_zero 2 h0)
  · intro h
    rcases sq_eq_one_iff.mp h with hp | hn
    · exact h1 hp
    · exact hm1 hn
  · intro h
    rw [← hq] at h
    have hsq : ((2 * q : ℚ) : ℝ) ^ 2 = 2 := by
      push_cast
      linear_combination 4 * h
    have habs : |((2 * q : ℚ) : ℝ)| = Real.sqrt 2 := by
      rw [← hsq, Real.sqrt_sq_eq_abs]
    have hrat2 : ¬ Irrational (Real.sqrt 2) := by
      rw [← habs]
      by_cases hnonneg : 0 ≤ ((2 * q : ℚ) : ℝ)
      · rw [abs_of_nonneg hnonneg]
        exact fun hirr => hirr ⟨2 * q, rfl⟩
      · rw [abs_of_neg (lt_of_not_ge hnonneg)]
        exact fun hirr => hirr ⟨-(2 * q), by push_cast; rfl⟩
    exact hrat2 (Nat.Prime.irrational_sqrt Nat.prime_two)
  · intro h
    have hfac : (Real.cos (r * Real.pi) - 1 / 2) * (Real.cos (r * Real.pi) + 1 / 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with hp | hn
    · exact h12 (sub_eq_zero.mp hp)
    · exact hm12 (by linarith)
  · intro h
    rw [← hq] at h
    have hsq : ((2 * q : ℚ) : ℝ) ^ 2 = 3 := by
      push_cast
      linear_combination 4 * h
    have habs : |((2 * q : ℚ) : ℝ)| = Real.sqrt 3 := by
      rw [← hsq, Real.sqrt_sq_eq_abs]
    have hrat3 : ¬ Irrational (Real.sqrt 3) := by
      rw [← habs]
      by_cases hnonneg : 0 ≤ ((2 * q : ℚ) : ℝ)
      · rw [abs_of_nonneg hnonneg]
        exact fun hirr => hirr ⟨2 * q, rfl⟩
      · rw [abs_of_neg (lt_of_not_ge hnonneg)]
        exact fun hirr => hirr ⟨-(2 * q), by push_cast; rfl⟩
    exact hrat3 (Nat.Prime.irrational_sqrt Nat.prime_three)
  · by_contra hmem
    exact hnot_sq hmem

/-- Non-vacuity witness on a non-degenerate rational multiple of $\pi$: at $r = 1/8$,
$\tan^2(\pi / 8)$ satisfies all hypotheses of `irrational_tan_rat_mul_pi_sq` and is irrational. -/
theorem irrational_tan_pi_div_eight_sq :
    Irrational (Real.tan ((1 / 8 : ℚ) * Real.pi) ^ 2) := by
  have hden : (1 / 8 : ℚ).den ≠ 2 := by norm_num
  have hcos : Real.cos ((1 / 8 : ℚ) * Real.pi) ≠ 0 := by
    rwa [ne_eq, cos_rat_mul_pi_eq_zero_iff]
  have harg2 : 2 * (((1 / 8 : ℚ) : ℝ) * Real.pi) = Real.pi / 4 := by
    push_cast
    ring
  have h1 : Real.tan ((1 / 8 : ℚ) * Real.pi) ^ 2 ≠ 1 := by
    intro heq
    have hcos2 : Real.cos (2 * (((1 / 8 : ℚ) : ℝ) * Real.pi)) = 0 := by
      rw [Real.cos_two_mul]
      have hsin2 : Real.sin ((1 / 8 : ℚ) * Real.pi) ^ 2 = Real.cos ((1 / 8 : ℚ) * Real.pi) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hcos)] at heq
        exact heq
      linarith [Real.sin_sq_add_cos_sq ((1 / 8 : ℚ) * Real.pi)]
    rw [harg2, Real.cos_pi_div_four] at hcos2
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  have hrec : 4 * Real.tan ((1 / 8 : ℚ) * Real.pi) ^ 2 /
      (1 - Real.tan ((1 / 8 : ℚ) * Real.pi) ^ 2) ^ 2 = 1 := by
    rw [← tan_two_mul_sq hcos h1, harg2, tan_pi_div_four_sq]
  refine irrational_tan_rat_mul_pi_sq hden ?_ h1 ?_ ?_ <;> intro h <;> rw [h] at hrec <;>
    norm_num at hrec

end

end Papers.arxiv_2204_02168
