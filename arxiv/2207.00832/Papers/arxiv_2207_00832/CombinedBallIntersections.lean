module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.Defs
public import Papers.arxiv_2207_00832.SubstitutionAndBalls
public import Papers.arxiv_2207_00832.BallIntersections
public import Papers.arxiv_2207_00832.DeletionInsertionIntersections

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Combined Error-Ball Intersections and Balanced-Space Redundancy

Formalizes the Section 2 single-edit ball example (`main.tex:160`), the asymptotic balanced-space
redundancy $\Delta = \frac{1}{2}\log_2 n + \Theta(1)$ (`main.tex:278`), Corollary
 (`main.tex:328-330`), Proposition
(`main.tex:334-342`), and Proposition  (`main.tex:344-351`) of Wu and Zhang
(`arXiv:2207.00832v1`).

## Main declarations

- `Papers.arxiv_2207_00832.exampleWord1010`,
  `Papers.arxiv_2207_00832.ballS_exampleWord1010`,
  `Papers.arxiv_2207_00832.ballD_exampleWord1010`,
  `Papers.arxiv_2207_00832.ballI_exampleWord1010`: Section 2 concrete error balls for
  $\mathbf{x} = 1010 \in U_4$.
- `Papers.arxiv_2207_00832.balancedSpaceRedundancy_bounds`,
  `Papers.arxiv_2207_00832.balancedSpaceRedundancy_isBigO`: bounds and $\Theta(1)$ estimate
  $\Delta = \frac{1}{2} \log_2 n + \Theta(1)$.
- `Papers.arxiv_2207_00832.four_le_hammingDist_of_typeAConfusable_ge_two`,
  `Papers.arxiv_2207_00832.hammingDist_eq_two_of_typeAConfusable_one`,
  `Papers.arxiv_2207_00832.not_typeBConfusable_of_typeAConfusable`: distance and
  mutual-exclusion properties for Type-A and Type-B confusable pairs.
- `Papers.arxiv_2207_00832.ballInterCard_DI_mem`,
  `Papers.arxiv_2207_00832.ballInterCard_DI_eq_four_iff`,
  `Papers.arxiv_2207_00832.optBalancedRedundancy_DI_eq_balancedSpaceRedundancy`:
  Corollary  for $B^{\mathrm{DI}}$.
- `Papers.arxiv_2207_00832.ballInterCard_SD_eq_SI`,
  `Papers.arxiv_2207_00832.ballInterCard_SDI_eq_four_iff`,
  `Papers.arxiv_2207_00832.ballInterCard_SDI_ge_three_iff`,
  `Papers.arxiv_2207_00832.optBalancedRedundancy_SDI_eq_balancedSpaceRedundancy`:
  Proposition  for $B^{\mathrm{SD}}$ and $B^{\mathrm{SI}}$.
- `Papers.arxiv_2207_00832.ballInterCard_edit_mem`,
  `Papers.arxiv_2207_00832.ballInterCard_edit_eq_six_iff`,
  `Papers.arxiv_2207_00832.ballInterCard_edit_ge_four_iff`,
  `Papers.arxiv_2207_00832.optBalancedRedundancy_edit_eq_balancedSpaceRedundancy`:
  Proposition  for $B^{\mathrm{edit}}$.

## Source correspondence

- `main.tex:160`: concrete single-edit error balls for $\mathbf{x} = 1010 \in U_4$.
- `main.tex:278`: redundancy $\Delta = n - \log_2 \binom{n}{n/2} = \frac{1}{2}\log_2 n +
  \Theta(1)$ of the full balanced space $U_n$.
- `main.tex:328-330`: intersection sizes for $B^{\mathrm{DI}}$ and
  $\rho_b(n, N; B^{\mathrm{DI}}) = \Delta$ for $N \ge 5$.
- `main.tex:334-342`: intersection sizes for $B^{\mathrm{SD}}$ and
  $B^{\mathrm{SI}}$ and $\rho_b(n, N; B_2) = \Delta$ for $N \ge 5$.
- `main.tex:344-351`: intersection sizes for $B^{\mathrm{edit}}$ and
  $\rho_b(n, N; B^{\mathrm{edit}}) = \Delta$ for $N \ge 7$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### 1. Section 2 error-ball example (`main.tex:160`) -/

/-- The example balanced word $\mathbf{x} = 1010 \in U_4$ (`main.tex:160`). -/
def exampleWord1010 : Fin 4 → ZMod 2 := ![1, 0, 1, 0]

theorem exampleWord1010_def : exampleWord1010 = ![1, 0, 1, 0] := by
  unfold exampleWord1010
  rfl

/-- The word $1010$ belongs to $U_4$ (`main.tex:160`). -/
theorem exampleWord1010_mem_balancedWords : exampleWord1010 ∈ balancedWords 4 := by
  rw [mem_balancedWords, exampleWord1010_def]
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_four]
  decide

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hcast : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hcast, h1]
    norm_num

private theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : b = a + 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    revert h <;> decide

/-- Explicit single-substitution ball $B^{\mathrm{S}}(1010) = \{1010, 0010, 1110, 1000, 1011\}$
(`main.tex:160`). -/
theorem ballS_exampleWord1010 :
    ballS exampleWord1010 =
      {![1, 0, 1, 0], ![0, 0, 1, 0], ![1, 1, 1, 0], ![1, 0, 0, 0], ![1, 0, 1, 1]} := by
  ext y
  rw [mem_ballS, exampleWord1010_def]
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact Or.inl (hammingDist_eq_zero.mp h0).symm
    · have hcard : (Finset.univ.filter fun i : Fin 4 ↦
          (![1, 0, 1, 0] : Fin 4 → ZMod 2) i ≠ y i).card = 1 := h1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      have hdiff : ∀ j : Fin 4, j ≠ i →
          y j = (![1, 0, 1, 0] : Fin 4 → ZMod 2) j := by
        intro j hji
        by_contra hne
        have hj : j ∈ Finset.univ.filter fun k : Fin 4 ↦
            (![1, 0, 1, 0] : Fin 4 → ZMod 2) k ≠ y k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
        rw [hi, Finset.mem_singleton] at hj
        exact hji hj
      have hi_mem : i ∈ Finset.univ.filter fun k : Fin 4 ↦
          (![1, 0, 1, 0] : Fin 4 → ZMod 2) k ≠ y k := by
        rw [hi]
        exact Finset.mem_singleton_self i
      have hyi : y i = (![1, 0, 1, 0] : Fin 4 → ZMod 2) i + 1 :=
        zmod2_eq_add_one_of_ne (Finset.mem_filter.mp hi_mem).2
      fin_cases i
      · right; left; ext k; fin_cases k <;>
          first | (rw [hyi]; decide) | exact hdiff _ (by decide)
      · right; right; left; ext k; fin_cases k <;>
          first | (rw [hyi]; decide) | exact hdiff _ (by decide)
      · right; right; right; left; ext k; fin_cases k <;>
          first | (rw [hyi]; decide) | exact hdiff _ (by decide)
      · right; right; right; right; ext k; fin_cases k <;>
          first | (rw [hyi]; decide) | exact hdiff _ (by decide)
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
    · simp only [hammingDist, Finset.card_filter, Fin.sum_univ_four]
      decide

/-- The cardinality $|B^{\mathrm{S}}(1010)| = 5$ (`main.tex:160`). -/
theorem card_ballS_exampleWord1010 : (ballS exampleWord1010).card = 5 := by
  rw [ballS_exampleWord1010, Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

/-- Explicit single-deletion ball $B^{\mathrm{D}}(1010) = \{010, 110, 100, 101\}$
(`main.tex:160`). -/
theorem ballD_exampleWord1010 :
    ballD exampleWord1010 = {![0, 1, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]} := by
  ext y
  rw [mem_ballD, exampleWord1010_def]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨d, rfl⟩
    fin_cases d <;>
      first
      | (left; ext k; fin_cases k <;> decide)
      | (right; left; ext k; fin_cases k <;> decide)
      | (right; right; left; ext k; fin_cases k <;> decide)
      | (right; right; right; ext k; fin_cases k <;> decide)
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨1, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨2, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨3, ?_⟩; ext k; fin_cases k <;> decide

/-- The cardinality $|B^{\mathrm{D}}(1010)| = 4$ (`main.tex:160`). -/
theorem card_ballD_exampleWord1010 : (ballD exampleWord1010).card = 4 := by
  rw [ballD_exampleWord1010, Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_singleton]

/-- Explicit single-insertion ball
$B^{\mathrm{I}}(1010) = \{01010, 11010, 10010, 10110, 10100, 10101\}$ (`main.tex:160`). -/
theorem ballI_exampleWord1010 :
    ballI exampleWord1010 =
      {![0, 1, 0, 1, 0], ![1, 1, 0, 1, 0], ![1, 0, 0, 1, 0],
       ![1, 0, 1, 1, 0], ![1, 0, 1, 0, 0], ![1, 0, 1, 0, 1]} := by
  ext y
  rw [mem_ballI, exampleWord1010_def]
  simp only [mem_insert, mem_singleton, insertAt_def]
  constructor
  · rintro ⟨i, b, rfl⟩
    fin_cases i <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      first
      | (left; ext k; fin_cases k <;> decide)
      | (right; left; ext k; fin_cases k <;> decide)
      | (right; right; left; ext k; fin_cases k <;> decide)
      | (right; right; right; left; ext k; fin_cases k <;> decide)
      | (right; right; right; right; left; ext k; fin_cases k <;> decide)
      | (right; right; right; right; right; ext k; fin_cases k <;> decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨0, 0, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨0, 1, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨1, 0, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨2, 1, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨3, 0, ?_⟩; ext k; fin_cases k <;> decide
    · refine ⟨4, 1, ?_⟩; ext k; fin_cases k <;> decide

/-- The cardinality $|B^{\mathrm{I}}(1010)| = 6$ (`main.tex:160`). -/
theorem card_ballI_exampleWord1010 : (ballI exampleWord1010).card = 6 := by
  rw [ballI_exampleWord1010, Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_singleton]

/-- The cardinalities of the combined error balls of $1010$ (`main.tex:160`). -/
theorem card_ballDI_exampleWord1010 : (ballDI exampleWord1010).card = 10 := by
  rw [ballDI_def, Finset.card_disjSum, card_ballD_exampleWord1010,
    card_ballI_exampleWord1010]

theorem card_ballSD_exampleWord1010 : (ballSD exampleWord1010).card = 9 := by
  rw [ballSD_def, Finset.card_disjSum, card_ballS_exampleWord1010,
    card_ballD_exampleWord1010]

theorem card_ballSI_exampleWord1010 : (ballSI exampleWord1010).card = 11 := by
  rw [ballSI_def, Finset.card_disjSum, card_ballS_exampleWord1010,
    card_ballI_exampleWord1010]

theorem card_ballEdit_exampleWord1010 : (ballEdit exampleWord1010).card = 15 := by
  rw [ballEdit_def, Finset.card_disjSum, card_ballS_exampleWord1010,
    card_ballDI_exampleWord1010]

/-! ### 2. Asymptotic balanced-space redundancy (`main.tex:278`) -/

private theorem logb_two_rpow_half {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (Real.sqrt x) = 1 / 2 * Real.logb 2 x := by
  rw [Real.sqrt_eq_rpow, Real.logb, Real.log_rpow hx, mul_div_assoc]
  rfl

/-- Explicit bounds
$\frac{1}{2} \log_2 n \le \Delta \le \frac{1}{2} \log_2 n + \frac{1}{2}$ on the
balanced-space redundancy $\Delta = n - \log_2 \binom{n}{n/2}$ for even $n \ge 2$
(`main.tex:278`). -/
theorem balancedSpaceRedundancy_bounds {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    1 / 2 * Real.logb 2 (n : ℝ) ≤ balancedSpaceRedundancy n ∧
      balancedSpaceRedundancy n ≤ 1 / 2 * Real.logb 2 (n : ℝ) + 1 / 2 := by
  rw [balancedSpaceRedundancy_def]
  obtain ⟨hlb, hub⟩ := centralBinom_bounds heven hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have h2pow : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) n,
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  have hlog_ub :
      Real.logb 2 (n.choose (n / 2) : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) :=
    (Real.logb_le_logb (by norm_num) hch_pos (by positivity)).mpr hub
  have hlog_lb :
      Real.logb 2 ((2 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ))) ≤ Real.logb 2 (n.choose (n / 2) : ℝ) :=
    (Real.logb_le_logb (by norm_num) (by positivity) hch_pos).mpr hlb
  have hlog_rhs :
      Real.logb 2 ((2 : ℝ) ^ n / Real.sqrt (n : ℝ)) = (n : ℝ) - 1 / 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb_div (by positivity) (by positivity), h2pow, logb_two_rpow_half hn_pos]
  have hlog_lhs :
      Real.logb 2 ((2 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ))) =
        (n : ℝ) - (1 / 2 + 1 / 2 * Real.logb 2 (n : ℝ)) := by
    rw [Real.logb_div (by positivity) (by positivity), h2pow, Real.sqrt_mul (by norm_num),
      Real.logb_mul (by positivity) (by positivity), logb_two_rpow_half (by norm_num : (0 : ℝ) < 2),
      logb_two_rpow_half hn_pos, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  constructor <;> linarith

/-- Asymptotic estimate $\Delta(2k) = \frac{1}{2} \log_2 (2k) + \Theta(1)$
(`main.tex:278`). -/
theorem balancedSpaceRedundancy_isBigO :
    (fun k : ℕ ↦ balancedSpaceRedundancy (2 * k) - 1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
  obtain ⟨hlb, hub⟩ := balancedSpaceRedundancy_bounds ⟨k, by omega⟩ (by omega : 2 ≤ 2 * k)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one, abs_le]
  constructor <;> linarith

/-! ### 3. Confusability distance and mutual-exclusion helpers -/

/-- Type-A confusability with parameter $m \ge 2$ implies $d_{\mathrm{H}}(\mathbf{x},
\mathbf{y}) \ge 4$. -/
theorem four_le_hammingDist_of_typeAConfusable_ge_two {n m : ℕ} {x y : Fin n → ZMod 2}
    (hm : 2 ≤ m) (h : TypeAConfusable x y m) : 4 ≤ hammingDist x y := by
  rw [hammingDist_eq_of_typeAConfusable h]; omega

/-- Type-A confusability with $m = 1$ implies $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$. -/
theorem hammingDist_eq_two_of_typeAConfusable_one {n : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeAConfusable x y 1) : hammingDist x y = 2 := by
  simpa using hammingDist_eq_of_typeAConfusable h

/-- Type-A and Type-B confusability are mutually exclusive. -/
theorem not_typeBConfusable_of_typeAConfusable {n m : ℕ} {x y : Fin n → ZMod 2}
    (hA : TypeAConfusable x y m) : ∀ k, ¬ TypeBConfusable x y k := by
  intro k hB
  obtain ⟨hx, hy, hxy, _⟩ := (typeAConfusable_iff x y m).mp hA
  have hD2 : EditChannel.D.ballInterCard x y = 2 :=
    (ballInterCard_D_I_eq_two_iff (by simp) hx hy hxy).mpr ⟨m, hA⟩
  have hD1 : EditChannel.D.ballInterCard x y = 1 :=
    (ballInterCard_D_I_eq_one_iff_of_dist_two (by simp) hx hy
      (hammingDist_eq_two_of_typeBConfusable hB)).mpr ⟨k, hB⟩
  omega

private theorem typeA_exists_iff_one_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hdist : hammingDist x y = 2) :
    (∃ m, TypeAConfusable x y m) ↔ TypeAConfusable x y 1 := by
  constructor
  · rintro ⟨m, hm⟩
    have h2m := hammingDist_eq_of_typeAConfusable hm
    rwa [show m = 1 by omega] at hm
  · exact fun h ↦ ⟨1, h⟩

private theorem typeA_exists_iff_ge_two_of_four_le_dist {n : ℕ} {x y : Fin n → ZMod 2}
    (hdist : 4 ≤ hammingDist x y) :
    (∃ m, TypeAConfusable x y m) ↔ ∃ m, 2 ≤ m ∧ TypeAConfusable x y m := by
  constructor
  · rintro ⟨m, hm⟩
    have h2m := hammingDist_eq_of_typeAConfusable hm
    exact ⟨m, by omega, hm⟩
  · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩

private theorem dist_two_or_four_le {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    hammingDist x y = 2 ∨ 4 ≤ hammingDist x y := by
  have h2 := two_le_hammingDist_of_mem_balancedWords hx hy hxy
  obtain ⟨k, hk⟩ := even_hammingDist_of_mem_balancedWords hx hy
  omega

/-! ### 4. Corollary  (`main.tex:328-330`) -/

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{DI}}(\mathbf{x}) \cap B^{\mathrm{DI}}(\mathbf{y})| =
2 |B^{\mathrm{D}}(\mathbf{x}) \cap B^{\mathrm{D}}(\mathbf{y})|$. -/
theorem ballInterCard_DI_eq_two_mul_D {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.DI.ballInterCard x y = 2 * EditChannel.D.ballInterCard x y := by
  rw [EditChannel.ballInterCard_DI, EditChannel.ballInterCard_D, card_ballDI_inter,
    card_ballD_inter_eq_card_ballI_inter hx hy hxy]
  ring

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{DI}}(\mathbf{x}) \cap B^{\mathrm{DI}}(\mathbf{y})| \in \{0, 2, 4\}$. -/
theorem ballInterCard_DI_mem {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.DI.ballInterCard x y ∈ ({0, 2, 4} : Finset ℕ) := by
  rw [ballInterCard_DI_eq_two_mul_D hx hy hxy]
  have hle := ballInterCard_D_I_le_two (B := .D) (by simp) hx hy hxy
  simp only [mem_insert, mem_singleton]
  omega

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{DI}}(\mathbf{x}) \cap B^{\mathrm{DI}}(\mathbf{y})| = 4$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable. -/
theorem ballInterCard_DI_eq_four_iff {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.DI.ballInterCard x y = 4 ↔ ∃ m, TypeAConfusable x y m := by
  rw [ballInterCard_DI_eq_two_mul_D hx hy hxy,
    show 2 * EditChannel.D.ballInterCard x y = 4 ↔ EditChannel.D.ballInterCard x y = 2 by omega,
    ballInterCard_D_I_eq_two_iff (by simp) hx hy hxy]

/-- When $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B^{\mathrm{DI}}(\mathbf{x}) \cap B^{\mathrm{DI}}(\mathbf{y})| = 2$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-B-confusable. -/
theorem ballInterCard_DI_eq_two_iff_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    EditChannel.DI.ballInterCard x y = 2 ↔ ∃ m, TypeBConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_DI_eq_two_mul_D hx hy hxy,
    show 2 * EditChannel.D.ballInterCard x y = 2 ↔ EditChannel.D.ballInterCard x y = 1 by omega,
    ballInterCard_D_I_eq_one_iff_of_dist_two (by simp) hx hy hdist]

/-- For $N \ge 5$, $\rho_b(n, N; B^{\mathrm{DI}}) = \Delta$. -/
theorem optBalancedRedundancy_DI_eq_balancedSpaceRedundancy {n N : ℕ} (hN : 5 ≤ N) :
    optBalancedRedundancy n N .DI = balancedSpaceRedundancy n := by
  refine optBalancedRedundancy_eq_balancedSpaceRedundancy_of_readCoverage_lt ?_
  rw [readCoverage_lt_iff .DI (balancedWords n) (by omega)]
  intro x hx y hy hxy
  have hmem := ballInterCard_DI_mem hx hy hxy
  simp only [mem_insert, mem_singleton] at hmem
  omega

/-! ### 5. Proposition  (`main.tex:334-342`) -/

private theorem ballInterCard_SDI_eq_S_add_D {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    B.ballInterCard x y = (ballS x ∩ ballS y).card + EditChannel.D.ballInterCard x y := by
  simp only [mem_insert, mem_singleton] at hB
  rcases hB with rfl | rfl
  · rw [EditChannel.ballInterCard_SD, EditChannel.ballInterCard_D, card_ballSD_inter]
  · rw [EditChannel.ballInterCard_SI, EditChannel.ballInterCard_D, card_ballSI_inter,
      card_ballD_inter_eq_card_ballI_inter hx hy hxy]

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{SD}}(\mathbf{x}) \cap B^{\mathrm{SD}}(\mathbf{y})| =
|B^{\mathrm{SI}}(\mathbf{x}) \cap B^{\mathrm{SI}}(\mathbf{y})|$
((iii)). -/
theorem ballInterCard_SD_eq_SI {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.SD.ballInterCard x y = EditChannel.SI.ballInterCard x y := by
  rw [ballInterCard_SDI_eq_S_add_D (B := .SD) (by simp) hx hy hxy,
    ballInterCard_SDI_eq_S_add_D (B := .SI) (by simp) hx hy hxy]

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and $\mathbf{x}, \mathbf{y} \in U_n$
with $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| \in \{2, 3, 4\}$ ((i)). -/
theorem ballInterCard_SDI_mem_of_dist_two {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    B.ballInterCard x y ∈ ({2, 3, 4} : Finset ℕ) := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_SDI_eq_S_add_D hB hx hy hxy, card_ballS_inter_eq_two hdist]
  have hle := ballInterCard_D_I_le_two (B := .D) (by simp) hx hy hxy
  simp only [mem_insert, mem_singleton]
  omega

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and $\mathbf{x}, \mathbf{y} \in U_n$
with $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 4$ if and only if $\mathbf{x}$ and $\mathbf{y}$
are Type-A-confusable with $m = 1$ ((i)). -/
theorem ballInterCard_SDI_eq_four_iff_of_dist_two {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    B.ballInterCard x y = 4 ↔ TypeAConfusable x y 1 := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_SDI_eq_S_add_D hB hx hy hxy, card_ballS_inter_eq_two hdist,
    show 2 + EditChannel.D.ballInterCard x y = 4 ↔ EditChannel.D.ballInterCard x y = 2 by omega,
    ballInterCard_D_I_eq_two_iff (by simp) hx hy hxy, typeA_exists_iff_one_of_dist_two hdist]

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and $\mathbf{x}, \mathbf{y} \in U_n$
with $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 3$ if and only if $\mathbf{x}$ and $\mathbf{y}$
are Type-B-confusable ((i)). -/
theorem ballInterCard_SDI_eq_three_iff_of_dist_two {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    B.ballInterCard x y = 3 ↔ ∃ m, TypeBConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_SDI_eq_S_add_D hB hx hy hxy, card_ballS_inter_eq_two hdist,
    show 2 + EditChannel.D.ballInterCard x y = 3 ↔ EditChannel.D.ballInterCard x y = 1 by omega,
    ballInterCard_D_I_eq_one_iff_of_dist_two (by simp) hx hy hdist]

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and $\mathbf{x}, \mathbf{y} \in U_n$
with $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) \ge 4$,
$|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| \le 2$ ((ii)). -/
theorem ballInterCard_SDI_le_two_of_four_le_dist {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : 4 ≤ hammingDist x y) :
    B.ballInterCard x y ≤ 2 := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_SDI_eq_S_add_D hB hx hy hxy, card_ballS_inter_eq_zero hdist, zero_add]
  exact ballInterCard_D_I_le_two (by simp) hx hy hxy

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and $\mathbf{x}, \mathbf{y} \in U_n$
with $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) \ge 4$,
$|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 2$ if and only if $\mathbf{x}$ and $\mathbf{y}$
are Type-A-confusable with $m \ge 2$ ((ii)). -/
theorem ballInterCard_SDI_eq_two_iff_of_four_le_dist {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : 4 ≤ hammingDist x y) :
    B.ballInterCard x y = 2 ↔ ∃ m, 2 ≤ m ∧ TypeAConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_SDI_eq_S_add_D hB hx hy hxy, card_ballS_inter_eq_zero hdist, zero_add,
    ballInterCard_D_I_eq_two_iff (by simp) hx hy hxy,
    typeA_exists_iff_ge_two_of_four_le_dist hdist]

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and distinct
$\mathbf{x}, \mathbf{y} \in U_n$, $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| \le 4$. -/
theorem ballInterCard_SDI_le_four {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    B.ballInterCard x y ≤ 4 := by
  rcases dist_two_or_four_le hx hy hxy with h2 | h4
  · have hmem := ballInterCard_SDI_mem_of_dist_two hB hx hy h2
    simp only [mem_insert, mem_singleton] at hmem; omega
  · have hle := ballInterCard_SDI_le_two_of_four_le_dist hB hx hy h4; omega

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and distinct
$\mathbf{x}, \mathbf{y} \in U_n$, $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| = 4$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable with $m = 1$. -/
theorem ballInterCard_SDI_eq_four_iff {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    B.ballInterCard x y = 4 ↔ TypeAConfusable x y 1 := by
  rcases dist_two_or_four_le hx hy hxy with h2 | h4
  · exact ballInterCard_SDI_eq_four_iff_of_dist_two hB hx hy h2
  · have hle := ballInterCard_SDI_le_two_of_four_le_dist hB hx hy h4
    exact ⟨fun h4' ↦ by omega, fun hA ↦
      absurd (hammingDist_eq_two_of_typeAConfusable_one hA) (by omega)⟩

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and distinct
$\mathbf{x}, \mathbf{y} \in U_n$, $|B_2(\mathbf{x}) \cap B_2(\mathbf{y})| \ge 3$ if and only
if $\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable with $m = 1$ or Type-B-confusable. -/
theorem ballInterCard_SDI_ge_three_iff {n : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    3 ≤ B.ballInterCard x y ↔ TypeAConfusable x y 1 ∨ ∃ m, TypeBConfusable x y m := by
  rcases dist_two_or_four_le hx hy hxy with h2 | h4
  · have hmem := ballInterCard_SDI_mem_of_dist_two hB hx hy h2
    simp only [mem_insert, mem_singleton] at hmem
    rw [← ballInterCard_SDI_eq_four_iff_of_dist_two hB hx hy h2,
      ← ballInterCard_SDI_eq_three_iff_of_dist_two hB hx hy h2]
    omega
  · have hle := ballInterCard_SDI_le_two_of_four_le_dist hB hx hy h4
    refine ⟨fun hge ↦ by omega, ?_⟩
    rintro (hA | ⟨m, hB'⟩)
    · have h2 := hammingDist_eq_two_of_typeAConfusable_one hA; omega
    · have h2 := hammingDist_eq_two_of_typeBConfusable hB'; omega

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and $N \ge 5$,
$\rho_b(n, N; B_2) = \Delta$. -/
theorem optBalancedRedundancy_SDI_eq_balancedSpaceRedundancy {n N : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) (hN : 5 ≤ N) :
    optBalancedRedundancy n N B = balancedSpaceRedundancy n := by
  refine optBalancedRedundancy_eq_balancedSpaceRedundancy_of_readCoverage_lt ?_
  rw [readCoverage_lt_iff B (balancedWords n) (by omega)]
  exact fun x hx y hy hxy ↦ lt_of_le_of_lt (ballInterCard_SDI_le_four hB hx hy hxy) (by omega)

/-! ### 6. Proposition  (`main.tex:344-351`) -/

private theorem ballInterCard_edit_eq_S_add_two_mul_D {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.edit.ballInterCard x y =
      (ballS x ∩ ballS y).card + 2 * EditChannel.D.ballInterCard x y := by
  rw [EditChannel.ballInterCard_edit, EditChannel.ballInterCard_D, card_ballEdit_inter,
    card_ballD_inter_eq_card_ballI_inter hx hy hxy]
  ring

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| \in \{0, 2, 4, 6\}$. -/
theorem ballInterCard_edit_mem {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.edit.ballInterCard x y ∈ ({0, 2, 4, 6} : Finset ℕ) := by
  rw [ballInterCard_edit_eq_S_add_two_mul_D hx hy hxy]
  have hD := ballInterCard_D_I_le_two (B := .D) (by simp) hx hy hxy
  rcases dist_two_or_four_le hx hy hxy with h2 | h4
  · rw [card_ballS_inter_eq_two h2]; simp only [mem_insert, mem_singleton]; omega
  · rw [card_ballS_inter_eq_zero h4]; simp only [mem_insert, mem_singleton]; omega

/-- When $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| \in \{2, 4, 6\}$
((i)). -/
theorem ballInterCard_edit_mem_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    EditChannel.edit.ballInterCard x y ∈ ({2, 4, 6} : Finset ℕ) := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_edit_eq_S_add_two_mul_D hx hy hxy, card_ballS_inter_eq_two hdist]
  have hD := ballInterCard_D_I_le_two (B := .D) (by simp) hx hy hxy
  simp only [mem_insert, mem_singleton]; omega

/-- When $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| = 6$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable with $m = 1$ ((i)). -/
theorem ballInterCard_edit_eq_six_iff_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    EditChannel.edit.ballInterCard x y = 6 ↔ TypeAConfusable x y 1 := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_edit_eq_S_add_two_mul_D hx hy hxy, card_ballS_inter_eq_two hdist,
    show 2 + 2 * EditChannel.D.ballInterCard x y = 6 ↔ EditChannel.D.ballInterCard x y = 2 by omega,
    ballInterCard_D_I_eq_two_iff (by simp) hx hy hxy, typeA_exists_iff_one_of_dist_two hdist]

/-- When $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| = 4$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-B-confusable ((i)). -/
theorem ballInterCard_edit_eq_four_iff_of_dist_two {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : hammingDist x y = 2) :
    EditChannel.edit.ballInterCard x y = 4 ↔ ∃ m, TypeBConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_edit_eq_S_add_two_mul_D hx hy hxy, card_ballS_inter_eq_two hdist,
    show 2 + 2 * EditChannel.D.ballInterCard x y = 4 ↔ EditChannel.D.ballInterCard x y = 1 by omega,
    ballInterCard_D_I_eq_one_iff_of_dist_two (by simp) hx hy hdist]

/-- When $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) \ge 4$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| \in \{0, 2, 4\}$
((ii)). -/
theorem ballInterCard_edit_mem_of_four_le_dist {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : 4 ≤ hammingDist x y) :
    EditChannel.edit.ballInterCard x y ∈ ({0, 2, 4} : Finset ℕ) := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_edit_eq_S_add_two_mul_D hx hy hxy, card_ballS_inter_eq_zero hdist, zero_add]
  have hD := ballInterCard_D_I_le_two (B := .D) (by simp) hx hy hxy
  simp only [mem_insert, mem_singleton]; omega

/-- When $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) \ge 4$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| = 4$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable with $m \ge 2$ ((ii)). -/
theorem ballInterCard_edit_eq_four_iff_of_four_le_dist {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hdist : 4 ≤ hammingDist x y) :
    EditChannel.edit.ballInterCard x y = 4 ↔ ∃ m, 2 ≤ m ∧ TypeAConfusable x y m := by
  have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
  rw [ballInterCard_edit_eq_S_add_two_mul_D hx hy hxy, card_ballS_inter_eq_zero hdist, zero_add,
    show 2 * EditChannel.D.ballInterCard x y = 4 ↔ EditChannel.D.ballInterCard x y = 2 by omega,
    ballInterCard_D_I_eq_two_iff (by simp) hx hy hxy,
    typeA_exists_iff_ge_two_of_four_le_dist hdist]

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| \le 6$. -/
theorem ballInterCard_edit_le_six {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.edit.ballInterCard x y ≤ 6 := by
  have hmem := ballInterCard_edit_mem hx hy hxy
  simp only [mem_insert, mem_singleton] at hmem; omega

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| = 6$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable with $m = 1$. -/
theorem ballInterCard_edit_eq_six_iff {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.edit.ballInterCard x y = 6 ↔ TypeAConfusable x y 1 := by
  rcases dist_two_or_four_le hx hy hxy with h2 | h4
  · exact ballInterCard_edit_eq_six_iff_of_dist_two hx hy h2
  · have hmem := ballInterCard_edit_mem_of_four_le_dist hx hy h4
    simp only [mem_insert, mem_singleton] at hmem
    exact ⟨fun h6 ↦ by omega, fun hA ↦
      absurd (hammingDist_eq_two_of_typeAConfusable_one hA) (by omega)⟩

/-- Since $|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| \in \{0, 2, 4, 6\}$,
strictly below $3$ is equivalent to strictly below $4$. -/
theorem ballInterCard_edit_lt_three_iff_lt_four {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.edit.ballInterCard x y < 3 ↔ EditChannel.edit.ballInterCard x y < 4 := by
  have hmem := ballInterCard_edit_mem hx hy hxy
  simp only [mem_insert, mem_singleton] at hmem; omega

/-- For distinct $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| \ge 4$ if and only if
$\mathbf{x}$ and $\mathbf{y}$ are Type-A-confusable or Type-B-confusable. -/
theorem ballInterCard_edit_ge_four_iff {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    4 ≤ EditChannel.edit.ballInterCard x y ↔
      (∃ m, TypeAConfusable x y m) ∨ (∃ m, TypeBConfusable x y m) := by
  rcases dist_two_or_four_le hx hy hxy with h2 | h4
  · have hmem := ballInterCard_edit_mem_of_dist_two hx hy h2
    simp only [mem_insert, mem_singleton] at hmem
    rw [typeA_exists_iff_one_of_dist_two h2,
      ← ballInterCard_edit_eq_six_iff_of_dist_two hx hy h2,
      ← ballInterCard_edit_eq_four_iff_of_dist_two hx hy h2]
    omega
  · have hmem := ballInterCard_edit_mem_of_four_le_dist hx hy h4
    simp only [mem_insert, mem_singleton] at hmem
    rw [typeA_exists_iff_ge_two_of_four_le_dist h4,
      ← ballInterCard_edit_eq_four_iff_of_four_le_dist hx hy h4]
    refine ⟨fun hge ↦ Or.inl (by omega), ?_⟩
    rintro (h4' | ⟨m, hB⟩)
    · omega
    · have h2 := hammingDist_eq_two_of_typeBConfusable hB; omega

/-- Since $|B^{\mathrm{edit}}(\mathbf{x}) \cap B^{\mathrm{edit}}(\mathbf{y})| \in \{0, 2, 4, 6\}$,
strictly below $5$ is equivalent to strictly below $6$. -/
theorem ballInterCard_edit_lt_five_iff_lt_six {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    EditChannel.edit.ballInterCard x y < 5 ↔ EditChannel.edit.ballInterCard x y < 6 := by
  have hmem := ballInterCard_edit_mem hx hy hxy
  simp only [mem_insert, mem_singleton] at hmem; omega

/-- For $N \ge 7$, $\rho_b(n, N; B^{\mathrm{edit}}) = \Delta$. -/
theorem optBalancedRedundancy_edit_eq_balancedSpaceRedundancy {n N : ℕ} (hN : 7 ≤ N) :
    optBalancedRedundancy n N .edit = balancedSpaceRedundancy n := by
  refine optBalancedRedundancy_eq_balancedSpaceRedundancy_of_readCoverage_lt ?_
  rw [readCoverage_lt_iff .edit (balancedWords n) (by omega)]
  exact fun x hx y hy hxy ↦ lt_of_le_of_lt (ballInterCard_edit_le_six hx hy hxy) (by omega)

end Papers.arxiv_2207_00832
