module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gandolfo, Michel Rouleux,
   "Generalized Pell-Fermat equations and Pascal triangle", arXiv:2202.03387,
   https://arxiv.org/abs/2202.03387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03387.Defs
public import PaperLib.NumberTheory.Zsqrtd.SignedPell
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-!
# Triangular Numbers, Quartiles, and Pell-Fermat Sequences

Complete solutions and Diophantine approximations for `(C2)`, `(Q1)`, `(Q3)` (`Section 1b` via
`choose_two_add_one`, `Section 2` via `fundX_eight`, `fundY_eight`, `fundSign_eight`,
Proposition 2.1, `(2.1)–(2.6)`), together with the `(C4)` Pell parameterization (Proposition 3.2,
`(3.7)–(3.13)`), the `(22964, 460) -> (22964, 4060)` erratum (`Rama_bis.tex:271`), and
half-integer reduction/non-existence `(3.14)` (`Section 3b`, `eq3_14_of_half_eq3_12`) for Daniel
Gandolfo and Michel Rouleux, "Generalized Pell-Fermat equations and Pascal triangle"
(`arXiv:2202.03387`).
-/

namespace Papers.arxiv_2202_03387

public section

/-! ### Section 1b: Cumulant Sums and Triangle Lattice Points -/

/-- The binomial coefficient `(n + 1).choose 2` equals `∑ i ∈ Finset.range (n + 1), i`. -/
theorem choose_two_add_one (n : ℕ) :
    (n + 1).choose 2 = ∑ i ∈ Finset.range (n + 1), i := by
  rw [Finset.sum_range_id, Nat.choose_two_right]

/-- The order-2 simplicial equation `IsEqCkNat 2 m n` expressed as cumulant sums. -/
theorem isEqCkNat_two_sum (m n : ℕ) :
    IsEqCkNat 2 m n ↔ ∑ i ∈ Finset.range (n + 1), i = 2 * ∑ i ∈ Finset.range m, i + m := by
  rw [isEqCkNat_def, show n + 2 - 1 = n + 1 by omega, show m + 2 - 2 = m by omega,
    show (2 - 1 : ℕ) = 1 by rfl, Nat.choose_one_right, choose_two_add_one n,
    Nat.choose_two_right m, ← Finset.sum_range_id m]

/-- Number of nonnegative integer pairs `(x₁, x₂)` with `x₁ + x₂ < n` (i.e., `≤ n - 1`). -/
theorem triangle_card_eq_choose (n : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n)).card =
      (n + 1).choose 2 := by
  have hcard : ∀ k : ℕ,
      ((Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k)).card =
        ∑ x ∈ Finset.range k, (k - x) := by
    intro k; rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsub : (Finset.range k).filter (fun y => x + y < k) = Finset.range (k - x) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.card_filter, hsub, Finset.card_range]
  rw [hcard]; induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun x _ => Nat.succ_sub_succ n x, ih,
      Nat.sub_zero, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

/-- House of Ramanujan characterization (`Section 1b`): for `1 ≤ m ≤ n`, the sum of integers
`1, ..., m - 1` equals the sum of integers `m + 1, ..., n` iff `IsEqCkNat 2 m n`. -/
theorem house_of_ramanujan_sum_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ico 1 m, i = ∑ i ∈ Finset.Ico (m + 1) (n + 1), i ↔ IsEqCkNat 2 m n := by
  have h1 : ∑ i ∈ Finset.range m, i = ∑ i ∈ Finset.Ico 1 m, i := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm, zero_add]
  have h2 : ∑ i ∈ Finset.range (n + 1), i =
      ∑ i ∈ Finset.range (m + 1), i + ∑ i ∈ Finset.Ico (m + 1) (n + 1), i := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
  have h3 : ∑ i ∈ Finset.range (m + 1), i = ∑ i ∈ Finset.range m, i + m := Finset.sum_range_succ _ m
  rw [isEqCkNat_two_sum, ← h1, h2, h3]
  omega

/-- Number of nonnegative integer pairs `(x₁, x₂)` with `x₁ + x₂ ≤ n` equals `(n + 2).choose 2`. -/
theorem triangle_nonneg_le_card (n : ℕ) :
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n)).card =
      (n + 2).choose 2 := by
  have h : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n) =
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 < n + 1) := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  rw [h, triangle_card_eq_choose (n + 1)]

/-- Discrepancy in Section 1b (`Rama_bis.tex:55-57`): the non-strict triangle lattice count
`x₁ + x₂ ≤ n` (`(n + 2).choose 2`) disagrees with `(C2)` at `(m, n) = (6, 8)` (`45 ≠ 62`),
whereas the sharp strict inequality counts `x₁ + x₂ < n` and `x₁ + x₂ < m - 1` recover `(C2)`. -/
theorem c2_triangle_le_erratum :
    IsEqCkNat 2 6 8 ∧
      ((Finset.range 9 ×ˢ Finset.range 9).filter (fun p => p.1 + p.2 ≤ 8)).card ≠
        2 * ((Finset.range 7 ×ˢ Finset.range 7).filter (fun p => p.1 + p.2 ≤ 6)).card + 6 ∧
      ((Finset.range 8 ×ˢ Finset.range 8).filter (fun p => p.1 + p.2 < 8)).card =
        2 * ((Finset.range 5 ×ˢ Finset.range 5).filter (fun p => p.1 + p.2 < 5)).card + 6 := by
  refine ⟨by rw [isEqCkNat_def]; decide, ?_, ?_⟩ <;>
    simp only [triangle_nonneg_le_card, triangle_card_eq_choose] <;> decide

/-! ### Section 2: First Quartile `(Q1)` -/

/-- Exact algebraic solution of `(Q1)` into its two linear branches. -/
theorem isEqQ1_iff_branches {R : Type*} [Field R] [CharZero R] (m n : R) :
    IsEqQ1 m n ↔ m = (n + 1) / 2 ∨ m = -n / 2 := by
  rw [isEqQ1_iff_sq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;>
    [left; right; left; right] <;>
    first | linear_combination (1 / 4 : R) * h | linear_combination 4 * h

/-- For positive `m` and nonnegative `n` in an ordered field, `(Q1)` gives `m = (n + 1) / 2`. -/
theorem isEqQ1_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {m n : R}
    (hm : 0 < m) (hn : 0 ≤ n) : IsEqQ1 m n ↔ m = (n + 1) / 2 := by
  rw [isEqQ1_iff_branches]
  exact ⟨fun h => h.elim id fun _ => by exfalso; linarith, Or.inl⟩

/-- Natural-number form of `(Q1)` for `1 ≤ m`. -/
theorem isEqQ1_nat (m n : ℕ) (hm : 1 ≤ m) : IsEqQ1 (m : ℚ) (n : ℚ) ↔ 2 * m = n + 1 := by
  rw [isEqQ1_pos (by exact_mod_cast (by omega : 0 < m)) (Nat.cast_nonneg n)]
  exact ⟨fun h => by exact_mod_cast (by linarith : (2 : ℚ) * m = n + 1),
    fun h => by linarith [show (2 : ℚ) * m = n + 1 by exact_mod_cast h]⟩

/-! ### Section 2: Complete Solution of `(C2)` via `SignedPell` -/

/-- Trivial solutions of `(C2)` when `m = 0`. -/
theorem isEqC2_trivial {R : Type*} [Field R] [CharZero R] {m n : R} (hm : m = 0) :
    IsEqC2 m n ↔ n = 0 ∨ n = -1 := by
  rw [isEqC2_iff_polyP2, hm, polyP2_apply,
    show (2 * n + 1) ^ 2 - 8 * (0 : R) ^ 2 - 1 = 4 * (n * (n + 1)) by ring,
    mul_eq_zero, or_iff_right (by norm_num), mul_eq_zero, add_eq_zero_iff_eq_neg]

private lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  set q := x / 2; have hx : x = 2 * q + x % 2 := by omega
  rcases Int.emod_two_eq_zero_or_one x with hr | hr
  · have h : x ^ 2 = 4 * q ^ 2 := by { rw [hx, hr]; ring }; left; omega
  · have h : x ^ 2 = 4 * (q ^ 2 + q) + 1 := by { rw [hx, hr]; ring }; right; omega

private lemma hsol_eight : Pell.IsSignedPellSolution 8 3 1 :=
  Pell.isSignedPellSolution_iff.mpr (Or.inl (by norm_num))

private lemma not_isSquare_eight : ¬ IsSquare (8 : ℤ) :=
  Pell.not_isSquare_of_pos_isSignedPellSolution (by decide) (by decide) hsol_eight

/-- The fundamental Pell `x`-coordinate for `d = 8` is `3`. -/
theorem fundX_eight : Pell.fundX 8 = 3 :=
  Pell.fundX_eq_of_isSignedPellSolution_one (by decide) hsol_eight (by decide)

/-- The fundamental Pell `y`-coordinate for `d = 8` is `1`. -/
theorem fundY_eight : Pell.fundY 8 = 1 :=
  Pell.fundY_eq_one_of_isSignedPellSolution_one (by decide) hsol_eight (by decide)

/-- The fundamental Pell sign for `d = 8` is `+1`. -/
theorem fundSign_eight : Pell.fundSign 8 = 1 := by
  rw [Pell.fundSign_def, fundX_eight, fundY_eight]; norm_num

/-- There are no integer solutions to `x ^ 2 - 8 * y ^ 2 = -1` (impossible modulo `4`). -/
theorem no_neg_pell_eight :
    ¬ ∃ x y : ℤ, Pell.IsSignedPellSolution 8 x y ∧ x ^ 2 - 8 * y ^ 2 = -1 := by
  rintro ⟨x, y, _, h⟩; have hmod := sq_mod_four x; omega

private lemma pellXY_eight (α : ℕ) :
    Pell.pellX 8 α = 2 * (c2N α : ℤ) + 1 ∧ Pell.pellY 8 α = (c2M α : ℤ) := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Pell.pellX_succ, Pell.pellY_succ, fundX_eight, fundY_eight, ih.1, ih.2]
    simp only [c2N_succ, c2M_succ]; push_cast; constructor <;> ring

/-- The `α`-th Pell `x`-coordinate for `d = 8` equals `2 * c2N α + 1`. -/
theorem pellX_eight (α : ℕ) : Pell.pellX 8 α = 2 * (c2N α : ℤ) + 1 := (pellXY_eight α).1

/-- The `α`-th Pell `y`-coordinate for `d = 8` equals `c2M α`. -/
theorem pellY_eight (α : ℕ) : Pell.pellY 8 α = (c2M α : ℤ) := (pellXY_eight α).2

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma fundUnitConj_eight :
    Pell.fundUnit 8 = 3 + 2 * Real.sqrt 2 ∧ Pell.fundConj 8 = 3 - 2 * Real.sqrt 2 := by
  rw [Pell.fundUnit_def, Pell.fundConj_def, fundX_eight, fundY_eight]
  push_cast; rw [sqrt_eight_eq]; constructor <;> ring

/-- Explicit real radical formula for `c2N α`. -/
theorem c2N_real_eq (α : ℕ) :
    (c2N α : ℝ) = ((3 - 2 * Real.sqrt 2) ^ α + (3 + 2 * Real.sqrt 2) ^ α - 2) / 4 := by
  have hbin := Pell.two_mul_pellX_eq_fundUnit_pow_add_fundConj_pow (d := 8) (by decide) α
  have hx : (Pell.pellX 8 α : ℝ) = 2 * (c2N α : ℝ) + 1 := by exact_mod_cast pellX_eight α
  rw [fundUnitConj_eight.1, fundUnitConj_eight.2, hx] at hbin; linarith

/-- Explicit real radical formula for `c2M α`. -/
theorem c2M_real_eq (α : ℕ) :
    (c2M α : ℝ) = -Real.sqrt 2 / 8 * ((3 - 2 * Real.sqrt 2) ^ α - (3 + 2 * Real.sqrt 2) ^ α) := by
  have hplus := Pell.pellX_add_pellY_mul_sqrt (d := 8) (by decide) α
  have hminus := Pell.pellX_sub_pellY_mul_sqrt (d := 8) (by decide) α
  have hs8 : Real.sqrt ((8 : ℤ) : ℝ) = 2 * Real.sqrt 2 := by push_cast; exact sqrt_eight_eq
  rw [fundUnitConj_eight.1, hs8] at hplus; rw [fundUnitConj_eight.2, hs8] at hminus
  have hdiff : 4 * (c2M α : ℝ) * Real.sqrt 2 =
      (3 + 2 * Real.sqrt 2) ^ α - (3 - 2 * Real.sqrt 2) ^ α := by
    rw [← show (Pell.pellY 8 α : ℝ) = c2M α by exact_mod_cast pellY_eight α]; linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 8 : ℝ) * (Real.sqrt 2 * hdiff) - (1 / 2 : ℝ) * (c2M α : ℝ) * hs2

/-- Complete characterization of positive solutions to `IsEqCkNat 2 m n`. -/
theorem c2_pos_iff (m n : ℕ) (hm : 1 ≤ m) :
    IsEqCkNat 2 m n ↔ ∃ α : ℕ, 1 ≤ α ∧ m = c2M α ∧ n = c2N α := by
  constructor
  · intro h
    rw [isEqCkNat_two_iff (R := ℚ), isEqC2_iff_polyP2, polyP2_apply] at h
    have hz0 : (2 * (n : ℤ) + 1) ^ 2 - 8 * (m : ℤ) ^ 2 - 1 = 0 := by exact_mod_cast h
    have hsol : Pell.IsSignedPellSolution 8 (2 * (n : ℤ) + 1) (m : ℤ) := by
      rw [Pell.isSignedPellSolution_iff]; exact Or.inl (by omega)
    obtain ⟨α, hα, hx, hy⟩ :=
      (Pell.isSignedPellSolution_pos_iff_exists_pell (by decide) not_isSquare_eight).mp
        ⟨by omega, by omega, hsol⟩
    rw [pellX_eight] at hx; rw [pellY_eight] at hy; exact ⟨α, hα, by omega, by omega⟩
  · rintro ⟨α, _, rfl, rfl⟩
    exact (isEqCkNat_two_iff (R := ℚ) (c2M α) (c2N α)).mpr (isEqC2_c2Pair α)

/-- Uniqueness of the index `α` parameterizing a positive solution to `IsEqCkNat 2 m n`. -/
theorem c2_pos_existsUnique (m n : ℕ) (hm : 1 ≤ m) (h : IsEqCkNat 2 m n) :
    ∃! α : ℕ, 1 ≤ α ∧ m = c2M α ∧ n = c2N α := by
  obtain ⟨α, hα, hm_eq, hn_eq⟩ := (c2_pos_iff m n hm).mp h
  refine ⟨α, ⟨hα, hm_eq, hn_eq⟩, fun β ⟨_, hm_eq', _⟩ => ?_⟩
  exact ((Pell.pellY_strictMono (by decide) not_isSquare_eight).injective
    (by rw [pellY_eight, pellY_eight, ← hm_eq, ← hm_eq'])).symm

private def c2Eval : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | α + 1 => let p := c2Eval α; (3 * p.1 + 4 * p.2 + 1, 2 * p.1 + 3 * p.2 + 1)

private lemma c2Eval_eq (α : ℕ) : c2Eval α = (c2N α, c2M α) := by
  induction α with | zero => simp [c2Eval] | succ α ih => simp [c2Eval, ih]

/-- Verification of the first ten pairs `(m_α, n_α)` solving `(C2)`. -/
theorem c2_first_ten_pairs :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun α ↦ (c2M α, c2N α)) =
      [(1, 1), (6, 8), (35, 49), (204, 288), (1189, 1681), (6930, 9800), (40391, 57121),
        (235416, 332928), (1372105, 1940449), (7997214, 11309768)] := by
  have h : ∀ α, (c2M α, c2N α) = ((c2Eval α).2, (c2Eval α).1) := fun α => by rw [c2Eval_eq]
  simp only [h]; decide

/-- Exact remainder formula for `√8 - (2n + 1) / m` when `(m, n)` solves `(C2)`. -/
theorem c2_sqrt8_error {m n : ℕ} (hm : 1 ≤ m) (h : IsEqCkNat 2 m n) :
    Real.sqrt 8 - (2 * (n : ℝ) + 1) / (m : ℝ) =
      -1 / ((m : ℝ) * ((m : ℝ) * Real.sqrt 8 + (2 * (n : ℝ) + 1))) := by
  rw [isEqCkNat_two_iff (R := ℝ), isEqC2_iff_polyP2, polyP2_apply] at h
  have hden : 0 < (m : ℝ) * Real.sqrt 8 + (2 * (n : ℝ) + 1) := by positivity
  have hs8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  field_simp [show (0 : ℝ) < m by exact_mod_cast (by omega : 0 < m), hden.ne']
  linear_combination (m : ℝ) ^ 2 * hs8 - h

/-- Every `(2 * c2N α + 1, c2M α)` for `α ≥ 1` is a Diophantine approximation to `√8`. -/
theorem c2_diophantine_approx {α : ℕ} (hα : 1 ≤ α) :
    IsDiophantineApprox (Real.sqrt 8) (2 * (c2N α : ℤ) + 1) (c2M α : ℤ) := by
  have hm_ge : 1 ≤ c2M α := by
    have := Pell.one_le_pellY (d := 8) (by decide) not_isSquare_eight hα
    rw [pellY_eight] at this; exact_mod_cast this
  have herr := c2_sqrt8_error hm_ge ((c2_pos_iff (c2M α) (c2N α) hm_ge).mpr ⟨α, hα, rfl, rfl⟩)
  have hs8_gt : (1 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hmR : (1 : ℝ) ≤ c2M α := by exact_mod_cast hm_ge
  have hden_gt : (c2M α : ℝ) ^ 2 <
      (c2M α : ℝ) * ((c2M α : ℝ) * Real.sqrt 8 + (2 * (c2N α : ℝ) + 1)) := by
    nlinarith [show (0 : ℝ) ≤ c2N α from Nat.cast_nonneg _]
  rw [isDiophantineApprox_iff]; refine ⟨by exact_mod_cast (by omega : 0 < c2M α), ?_⟩
  push_cast; rw [herr, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
  exact one_div_lt_one_div_of_lt (by positivity) hden_gt

/-! ### Section 2: Third Quartile `(Q3)` and Diophantine Quasi-Solutions -/

/-- Trivial solutions of `(Q3)` when `m = 0` or `m = -1 / 2`. -/
theorem isEqQ3_trivial {R : Type*} [Field R] [CharZero R] {m n : R}
    (hm : m = 0 ∨ m = -1 / 2) : IsEqQ3 m n ↔ n = 0 ∨ n = -1 := by
  rw [isEqQ3_iff_polyQ2, polyQ2_apply]
  have hm_sq : (4 * m + 1) ^ 2 = 1 := by rcases hm with rfl | rfl <;> ring
  rw [hm_sq, show (1 - 3 * (2 * n + 1) ^ 2 + 2 : R) = -12 * (n * (n + 1)) by ring,
    mul_eq_zero, or_iff_right (by norm_num), mul_eq_zero, add_eq_zero_iff_eq_neg]

private lemma q3Pair_real_eq (k : ℕ) :
    (q3X k : ℝ) = ((2 + Real.sqrt 3) ^ (k + 1) * (3 - Real.sqrt 3) +
        (3 + Real.sqrt 3) * (2 - Real.sqrt 3) ^ (k + 1)) / 6 ∧
      (q3Y k : ℝ) = ((2 + Real.sqrt 3) ^ (k + 1) * (-1 + Real.sqrt 3) -
        (1 + Real.sqrt 3) * (2 - Real.sqrt 3) ^ (k + 1)) / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  induction k with
  | zero =>
    simp only [q3X_zero, q3Y_zero, Nat.cast_one, zero_add, pow_one]
    constructor <;> (ring_nf; rw [hs3]; ring)
  | succ k ih =>
    rw [q3X_succ, q3Y_succ]; push_cast; rw [ih.1, ih.2]
    rw [pow_succ (2 + Real.sqrt 3) (k + 1), pow_succ (2 - Real.sqrt 3) (k + 1)]
    generalize (2 + Real.sqrt 3) ^ (k + 1) = a; generalize (2 - Real.sqrt 3) ^ (k + 1) = b
    constructor <;> (ring_nf; rw [hs3]; ring)

/-- Explicit real radical formula for `q3X k`. -/
theorem q3X_real_eq (k : ℕ) :
    (q3X k : ℝ) = ((2 + Real.sqrt 3) ^ (k + 1) * (3 - Real.sqrt 3) +
      (3 + Real.sqrt 3) * (2 - Real.sqrt 3) ^ (k + 1)) / 6 := (q3Pair_real_eq k).1

/-- Explicit real radical formula for `q3Y k`. -/
theorem q3Y_real_eq (k : ℕ) :
    (q3Y k : ℝ) = ((2 + Real.sqrt 3) ^ (k + 1) * (-1 + Real.sqrt 3) -
      (1 + Real.sqrt 3) * (2 - Real.sqrt 3) ^ (k + 1)) / 2 := (q3Pair_real_eq k).2

private lemma q3_pos_aux :
    ∀ x y : ℕ, 0 < x → 0 < y → (y : ℤ) ^ 2 = 3 * (x : ℤ) ^ 2 - 2 →
      ∃ k : ℕ, x = q3X k ∧ y = q3Y k := by
  intro x; induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y hx hy hsol
    rcases eq_or_lt_of_le (show 1 ≤ x from hx) with h1 | hx_gt
    · rw [← h1] at hsol; have hy1 : (y : ℤ) ^ 2 = 1 := by omega
      exact ⟨0, by rw [q3X_zero, ← h1], by rw [q3Y_zero, show y = 1 by nlinarith]⟩
    · have : (x : ℤ) < y ∧ (y : ℤ) < 2 * x ∧ 3 * (x : ℤ) < 2 * y :=
        ⟨by nlinarith, by nlinarith, by nlinarith⟩
      set x' : ℕ := 2 * x - y; set y' : ℕ := 2 * y - 3 * x
      have hsol' : (y' : ℤ) ^ 2 = 3 * (x' : ℤ) ^ 2 - 2 := by
        rw [show (x' : ℤ) = 2 * x - y by omega, show (y' : ℤ) = 2 * y - 3 * x by omega]
        linear_combination hsol
      obtain ⟨k, hkx, hky⟩ := ih x' (by omega) y' (by omega) (by omega) hsol'
      exact ⟨k + 1, by rw [q3X_succ, ← hkx, ← hky]; omega, by rw [q3Y_succ, ← hkx, ← hky]; omega⟩

/-- Complete characterization of positive solutions to `y ^ 2 = 3 * x ^ 2 - 2`. -/
theorem q3_pell_pos_iff (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (y : ℤ) ^ 2 = 3 * (x : ℤ) ^ 2 - 2 ↔ ∃ k : ℕ, x = q3X k ∧ y = q3Y k :=
  ⟨q3_pos_aux x y hx hy, fun ⟨k, hkx, hky⟩ => by rw [hkx, hky]; exact q3_pell_identity k⟩

private lemma one_le_q3Pair (k : ℕ) : 1 ≤ q3X k ∧ 1 ≤ q3Y k := by
  induction k with | zero => simp | succ k ih => rw [q3X_succ, q3Y_succ]; omega

private lemma q3X_strictMono : StrictMono q3X :=
  strictMono_nat_of_lt_succ fun k => by have ⟨_, hy⟩ := one_le_q3Pair k; rw [q3X_succ]; omega

private def q3Eval : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => let p := q3Eval k; (2 * p.1 + p.2, 3 * p.1 + 2 * p.2)

private lemma q3Eval_eq (k : ℕ) : q3Eval k = (q3X k, q3Y k) := by
  induction k with | zero => simp [q3Eval] | succ k ih => simp [q3Eval, ih]

/-- Bounded completeness for `x < 10 ^ 8` (`k ≤ 14`). -/
theorem prop2_1_bounded (x y : ℕ) :
    (0 < x ∧ x < 10 ^ 8 ∧ 0 < y ∧ (y : ℤ) ^ 2 = 3 * (x : ℤ) ^ 2 - 2) ↔
      ∃ k : ℕ, k ≤ 14 ∧ x = q3X k ∧ y = q3Y k := by
  constructor
  · rintro ⟨hx, hxb, hy, hsol⟩
    obtain ⟨k, rfl, rfl⟩ := (q3_pell_pos_iff x y hx hy).mp hsol
    refine ⟨k, ?_, rfl, rfl⟩; by_contra hk
    have h15 : 10 ^ 8 ≤ q3X 15 := by rw [show q3X 15 = (q3Eval 15).1 by rw [q3Eval_eq]]; decide
    have hle : q3X 15 ≤ q3X k := q3X_strictMono.monotone (by omega); omega
  · rintro ⟨k, hk, rfl, rfl⟩
    have ⟨hx, hy⟩ := one_le_q3Pair k
    have h14 : q3X 14 < 10 ^ 8 := by rw [show q3X 14 = (q3Eval 14).1 by rw [q3Eval_eq]]; decide
    exact ⟨hx, lt_of_le_of_lt (q3X_strictMono.monotone hk) h14, hy, q3_pell_identity k⟩

private lemma q3Pair_mod_four_aux (k : ℕ) :
    q3X k % 4 = (if ((k + 1) / 2) % 2 = 0 then 1 else 3) ∧
      q3Y k % 4 = (if (k / 2) % 2 = 0 then 1 else 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihx, ihy⟩; rw [q3X_succ, q3Y_succ]
    have hdiv : ((k + 1 + 1) / 2) % 2 = (1 - (k / 2) % 2) := by omega
    split_ifs at ihx ihy ⊢ <;> omega

/-- Every `q3X k` is congruent modulo `4` to `1` or `3` according to `((k + 1) / 2) % 2`. -/
theorem q3X_mod_four (k : ℕ) : q3X k % 4 = if ((k + 1) / 2) % 2 = 0 then 1 else 3 :=
  (q3Pair_mod_four_aux k).1

/-- Every `q3Y k` is congruent modulo `4` to `1` or `3` according to `(k / 2) % 2`. -/
theorem q3Y_mod_four (k : ℕ) : q3Y k % 4 = if (k / 2) % 2 = 0 then 1 else 3 :=
  (q3Pair_mod_four_aux k).2

/-- Every `q3X k` is odd. -/
theorem q3X_odd (k : ℕ) : q3X k % 2 = 1 := by
  have h := q3X_mod_four k; split_ifs at h <;> omega

/-- Every `q3Y k` is odd. -/
theorem q3Y_odd (k : ℕ) : q3Y k % 2 = 1 := by
  have h := q3Y_mod_four k; split_ifs at h <;> omega

/-- Every `(q3X k, q3Y k)` yields a solution `((q3Y k - 1) / 4, (q3X k - 1) / 2)` to `(Q3)`. -/
theorem isEqQ3_q3Pair {R : Type*} [Field R] [CharZero R] (k : ℕ) :
    IsEqQ3 (((q3Y k : R) - 1) / 4) (((q3X k : R) - 1) / 2) := by
  rw [isEqQ3_iff_polyQ2, polyQ2_apply]
  have hid := congrArg (Int.cast (R := R)) (q3_pell_identity k); push_cast at hid
  rw [show 4 * (((q3Y k : R) - 1) / 4) + 1 = q3Y k by ring,
    show 2 * (((q3X k : R) - 1) / 2) + 1 = q3X k by ring]
  linear_combination hid

/-- Consecutive pairs `(4 * j, 4 * j + 1)` yield integer `m`, while `(4 * j + 2, 4 * j + 3)`
yield half-integer `m`. -/
theorem q3_integer_half_pairs (j : ℕ) :
    (∃ m n : ℕ, q3Y (4 * j) = 4 * m + 1 ∧ q3X (4 * j) = 2 * n + 1) ∧
      (∃ m n : ℕ, q3Y (4 * j + 1) = 4 * m + 1 ∧ q3X (4 * j + 1) = 2 * n + 1) ∧
      (∃ m n : ℕ, q3Y (4 * j + 2) = 4 * m + 3 ∧ q3X (4 * j + 2) = 2 * n + 1) ∧
      (∃ m n : ℕ, q3Y (4 * j + 3) = 4 * m + 3 ∧ q3X (4 * j + 3) = 2 * n + 1) := by
  have mk : ∀ k r : ℕ, q3Y k % 4 = r →
      ∃ m n : ℕ, q3Y k = 4 * m + r ∧ q3X k = 2 * n + 1 := fun k _ hr =>
    ⟨q3Y k / 4, q3X k / 2, by omega, by have := q3X_odd k; omega⟩
  refine ⟨mk (4 * j) 1 ?_, mk (4 * j + 1) 1 ?_, mk (4 * j + 2) 3 ?_, mk (4 * j + 3) 3 ?_⟩ <;>
    (rw [q3Y_mod_four]; split_ifs <;> omega)

/-- The initial couples `k = 0` (`(m, n) = (0, 0)`) and `k = 1` (`(m, n) = (1, 1)`). -/
theorem q3_trivial_couples : q3X 0 = 1 ∧ q3Y 0 = 1 ∧ q3X 1 = 3 ∧ q3Y 1 = 5 := by simp

/-- Verification of the eleven nontrivial `(Q3)` couples `(m, n)` for `k = 2..12`. -/
theorem q3_nontrivial_eleven_couples :
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map
        (fun k ↦ (((q3Y k : ℚ) - 1) / 4, ((q3X k : ℚ) - 1) / 2)) =
      [(9 / 2, 5), (35 / 2, 20), (66, 76), (247, 285), (1845 / 2, 1065), (6887 / 2, 3976),
        (12852, 14840), (47965, 55385), (358017 / 2, 206701), (1336139 / 2, 771420),
        (2493270, 2878980)] := by
  have hv : [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map q3Eval =
      [(11, 19), (41, 71), (153, 265), (571, 989), (2131, 3691), (7953, 13775), (29681, 51409),
        (110771, 191861), (413403, 716035), (1542841, 2672279), (5757961, 9973081)] := by
    decide
  have hxy : ∀ k, q3X k = (q3Eval k).1 ∧ q3Y k = (q3Eval k).2 := fun k => by
    rw [q3Eval_eq]; exact ⟨rfl, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv ⊢
  rcases hv with ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  simp only [hxy, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]; norm_num

/-- Every `(q3Y k, q3X k)` is a Diophantine approximation to `√3`. -/
theorem q3_diophantine_approx (k : ℕ) :
    IsDiophantineApprox (Real.sqrt 3) (q3Y k) (q3X k) := by
  have ⟨hx_pos, hy_pos⟩ := one_le_q3Pair k
  have hpid := congrArg (Int.cast (R := ℝ)) (q3_pell_identity k); push_cast at hpid
  have hxR : (1 : ℝ) ≤ q3X k := by exact_mod_cast hx_pos
  have hyR : (1 : ℝ) ≤ q3Y k := by exact_mod_cast hy_pos
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have herr : Real.sqrt 3 - (q3Y k : ℝ) / q3X k =
      2 / ((q3X k : ℝ) * ((q3X k : ℝ) * Real.sqrt 3 + q3Y k)) := by
    have hden : 0 < (q3X k : ℝ) * ((q3X k : ℝ) * Real.sqrt 3 + q3Y k) := by positivity
    field_simp [show (0 : ℝ) < q3X k by positivity, hden.ne']
    linear_combination (q3X k : ℝ) ^ 2 * hs3 - hpid
  have hden_gt : 2 * (q3X k : ℝ) ^ 2 < (q3X k : ℝ) * ((q3X k : ℝ) * Real.sqrt 3 + q3Y k) := by
    nlinarith [show (q3X k : ℝ) ≤ q3Y k by nlinarith]
  rw [isDiophantineApprox_iff]; refine ⟨by exact_mod_cast hx_pos, ?_⟩
  push_cast; rw [herr, abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Uniform error bounds for any Diophantine approximation `(p, q)` to `√3` with `3 ≤ q`. -/
theorem q3_diophantine_bound {p q : ℤ} (h : IsDiophantineApprox (Real.sqrt 3) p q)
    (hq : 3 ≤ q) :
    let m : ℝ := ((p : ℝ) - 1) / 4
    let n : ℝ := ((q : ℝ) - 1) / 2
    |(4 * m + 1) ^ 2 / (2 * n + 1) ^ 2 - 3 - 2 / (2 * n + 1) ^ 2| ≤ 10 / n ^ 2 ∧
      |Ring.choose (n + 1) 2 - (4 / 3 : ℝ) * Ring.choose m 2 - m| ≤ 5 := by
  intro m n; rw [isDiophantineApprox_iff] at h
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hn_ge : (1 : ℝ) ≤ n := by dsimp [n]; linarith
  have hm_eq : 4 * m + 1 = p := by dsimp [m]; ring
  have hn_eq : 2 * n + 1 = q := by dsimp [n]; ring
  set δ : ℝ := (p : ℝ) / q - Real.sqrt 3
  have hδ : |δ| < 1 / (q : ℝ) ^ 2 := by simpa [δ, abs_sub_comm] using h.2
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hδ_le : |δ| ≤ 1 / 9 :=
    hδ.le.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith : (9 : ℝ) ≤ q ^ 2))
  have hcore : |(p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3| ≤ 4 / (q : ℝ) ^ 2 := by
    have hid : (p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3 = δ * (2 * Real.sqrt 3 + δ) := by
      rw [← div_pow, show (p : ℝ) / q = Real.sqrt 3 + δ by ring]; ring_nf; rw [hs3]; ring
    have hlin : |2 * Real.sqrt 3 + δ| ≤ 4 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity)]; linarith)
    rw [hid, abs_mul]
    calc |δ| * |2 * Real.sqrt 3 + δ| ≤ (1 / (q : ℝ) ^ 2) * 4 := by gcongr
      _ = 4 / (q : ℝ) ^ 2 := by ring
  have hmain : |(p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3 - 2 / (q : ℝ) ^ 2| ≤ 6 / (q : ℝ) ^ 2 := by
    have h2 : |2 / (q : ℝ) ^ 2| = 2 / (q : ℝ) ^ 2 := abs_of_pos (by positivity)
    linarith [abs_sub ((p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3) (2 / (q : ℝ) ^ 2),
      show (4 : ℝ) / (q : ℝ) ^ 2 + 2 / (q : ℝ) ^ 2 = 6 / (q : ℝ) ^ 2 by ring]
  refine ⟨?_, ?_⟩
  · rw [hm_eq, hn_eq]; have h4n2 : 4 * n ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    exact hmain.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  · simp only [ringChoose_two]
    have hcho : (n + 1) * (n + 1 - 1) / 2 - (4 / 3 : ℝ) * (m * (m - 1) / 2) - m =
        -((q : ℝ) ^ 2 / 24) * ((p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3) - 1 / 12 := by
      rw [hm_eq.symm, hn_eq.symm]; field_simp [hq_pos.ne']; ring
    have h1 : |-((q : ℝ) ^ 2 / 24) * ((p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3)| ≤ 1 / 6 := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc (q : ℝ) ^ 2 / 24 * |(p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3|
          ≤ (q : ℝ) ^ 2 / 24 * (4 / (q : ℝ) ^ 2) := by gcongr
        _ = 1 / 6 := by field_simp [hq_pos.ne']; norm_num
    have htri := abs_sub (-((q : ℝ) ^ 2 / 24) * ((p : ℝ) ^ 2 / (q : ℝ) ^ 2 - 3)) (1 / 12 : ℝ)
    rw [hcho]; linarith [htri, h1, show |(1 / 12 : ℝ)| = 1 / 12 by norm_num]

/-- Asymptotic quasi-solution bound `(2.5)` for Diophantine approximations to `√3`. -/
theorem q3_quasi_isBigO_two_five {p q : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop, IsDiophantineApprox (Real.sqrt 3) (p α) (q α))
    (htend : Filter.Tendsto (fun α ↦ (q α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦
      (4 * (((p α : ℝ) - 1) / 4) + 1) ^ 2 / (2 * (((q α : ℝ) - 1) / 2) + 1) ^ 2 - 3 -
        2 / (2 * (((q α : ℝ) - 1) / 2) + 1) ^ 2) =O[Filter.atTop]
      (fun α ↦ 1 / (((q α : ℝ) - 1) / 2) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [h, htend (Filter.mem_atTop (3 : ℝ))] with α hα hqα
  dsimp at hqα; have hb := (q3_diophantine_bound hα (by exact_mod_cast hqα)).1
  have hnn : 0 ≤ 1 / (((q α : ℝ) - 1) / 2) ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  simpa only [mul_one_div] using hb

/-- Asymptotic quasi-solution bound `(2.6)` for Diophantine approximations to `√3`. -/
theorem q3_quasi_isBigO_two_six {p q : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop, IsDiophantineApprox (Real.sqrt 3) (p α) (q α))
    (htend : Filter.Tendsto (fun α ↦ (q α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦
      Ring.choose ((((q α : ℝ) - 1) / 2) + 1) 2 -
        (4 / 3 : ℝ) * Ring.choose (((p α : ℝ) - 1) / 4) 2 - (((p α : ℝ) - 1) / 4)) =O[Filter.atTop]
      (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [h, htend (Filter.mem_atTop (3 : ℝ))] with α hα hqα
  dsimp at hqα; simpa [Real.norm_eq_abs] using (q3_diophantine_bound hα (by exact_mod_cast hqα)).2

private lemma q3X_tendsto_atTop :
    Filter.Tendsto (fun k ↦ ((q3X k : ℤ) : ℝ)) Filter.atTop Filter.atTop := by
  have hge : ∀ k : ℕ, k + 1 ≤ q3X k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => have ⟨_, hy⟩ := one_le_q3Pair k; rw [q3X_succ]; omega
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt b
  exact ⟨N, fun k hk ↦ le_trans hN.le (by exact_mod_cast (by have := hge k; omega : N ≤ q3X k))⟩

/-- Specialization of the `(2.5)` quasi-solution bound to `(q3Y k, q3X k)`. -/
theorem q3Pair_isBigO_two_five :
    (fun k ↦
      (4 * (((q3Y k : ℝ) - 1) / 4) + 1) ^ 2 / (2 * (((q3X k : ℝ) - 1) / 2) + 1) ^ 2 - 3 -
        2 / (2 * (((q3X k : ℝ) - 1) / 2) + 1) ^ 2) =O[Filter.atTop]
      (fun k ↦ 1 / (((q3X k : ℝ) - 1) / 2) ^ 2) :=
  q3_quasi_isBigO_two_five (Filter.Eventually.of_forall q3_diophantine_approx) q3X_tendsto_atTop

/-- Specialization of the `(2.6)` quasi-solution bound to `(q3Y k, q3X k)`. -/
theorem q3Pair_isBigO_two_six :
    (fun k ↦
      Ring.choose ((((q3X k : ℝ) - 1) / 2) + 1) 2 -
        (4 / 3 : ℝ) * Ring.choose (((q3Y k : ℝ) - 1) / 4) 2 -
          (((q3Y k : ℝ) - 1) / 4)) =O[Filter.atTop]
      (fun _ ↦ (1 : ℝ)) :=
  q3_quasi_isBigO_two_six (Filter.Eventually.of_forall q3_diophantine_approx) q3X_tendsto_atTop

/-! ### Section 3b: `(C4)` Pell Sequences and Non-Existence of Half-Integer Solutions -/

private def c4Step (p : ℤ × ℤ) : ℤ × ℤ :=
  (577 * p.1 + 3264 * p.2 - 1632, 102 * p.1 + 577 * p.2 - 288)

private def c4Iter (p0 : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => p0
  | α + 1 => c4Step (c4Iter p0 α)

/-- First `(C4)` Pell sequence `(u_α, j_α)` from `(3.8)`. -/
def c4Seq1 (α : ℕ) : ℤ × ℤ := c4Iter (4, 0) α

/-- Second `(C4)` Pell sequence `(u_α, j_α)` from `(3.9)`. -/
def c4Seq2 (α : ℕ) : ℤ × ℤ := c4Iter (20, -3) α

/-- Third `(C4)` Pell sequence `(u_α, j_α)` from `(3.10)`. -/
def c4Seq3 (α : ℕ) : ℤ × ℤ := c4Iter (4, 1) α

/-- Fourth `(C4)` Pell sequence `(u_α, j_α)` from `(3.11)`. -/
def c4Seq4 (α : ℕ) : ℤ × ℤ := c4Iter (20, 4) α

@[simp] theorem c4Seq1_zero : c4Seq1 0 = (4, 0) := by rw [c4Seq1, c4Iter]
@[simp] theorem c4Seq2_zero : c4Seq2 0 = (20, -3) := by rw [c4Seq2, c4Iter]
@[simp] theorem c4Seq3_zero : c4Seq3 0 = (4, 1) := by rw [c4Seq3, c4Iter]
@[simp] theorem c4Seq4_zero : c4Seq4 0 = (20, 4) := by rw [c4Seq4, c4Iter]

@[simp] theorem c4Seq1_succ (α : ℕ) :
    c4Seq1 (α + 1) = (577 * (c4Seq1 α).1 + 3264 * (c4Seq1 α).2 - 1632,
      102 * (c4Seq1 α).1 + 577 * (c4Seq1 α).2 - 288) := by rw [c4Seq1, c4Iter, c4Step]; rfl
@[simp] theorem c4Seq2_succ (α : ℕ) :
    c4Seq2 (α + 1) = (577 * (c4Seq2 α).1 + 3264 * (c4Seq2 α).2 - 1632,
      102 * (c4Seq2 α).1 + 577 * (c4Seq2 α).2 - 288) := by rw [c4Seq2, c4Iter, c4Step]; rfl
@[simp] theorem c4Seq3_succ (α : ℕ) :
    c4Seq3 (α + 1) = (577 * (c4Seq3 α).1 + 3264 * (c4Seq3 α).2 - 1632,
      102 * (c4Seq3 α).1 + 577 * (c4Seq3 α).2 - 288) := by rw [c4Seq3, c4Iter, c4Step]; rfl
@[simp] theorem c4Seq4_succ (α : ℕ) :
    c4Seq4 (α + 1) = (577 * (c4Seq4 α).1 + 3264 * (c4Seq4 α).2 - 1632,
      102 * (c4Seq4 α).1 + 577 * (c4Seq4 α).2 - 288) := by rw [c4Seq4, c4Iter, c4Step]; rfl

private def c4GenPair : ℕ → ℤ × ℤ
  | 0 => (4, -1)
  | α + 1 => let (u, v) := c4GenPair α; (3 * u + 8 * v, u + 3 * v)

/-- The `u_α` coordinate of the general Pell sequence `(3.13)` for `u ^ 2 = 8 * v ^ 2 + 8`. -/
def c4GenU (α : ℕ) : ℤ := (c4GenPair α).1

/-- The `v_α` coordinate of the general Pell sequence `(3.13)` for `u ^ 2 = 8 * v ^ 2 + 8`. -/
def c4GenV (α : ℕ) : ℤ := (c4GenPair α).2

@[simp] theorem c4GenU_zero : c4GenU 0 = 4 := by rw [c4GenU, c4GenPair]
@[simp] theorem c4GenV_zero : c4GenV 0 = -1 := by rw [c4GenV, c4GenPair]
@[simp] theorem c4GenU_succ (α : ℕ) : c4GenU (α + 1) = 3 * c4GenU α + 8 * c4GenV α := by
  rw [c4GenU, c4GenPair]; rfl
@[simp] theorem c4GenV_succ (α : ℕ) : c4GenV (α + 1) = c4GenU α + 3 * c4GenV α := by
  rw [c4GenV, c4GenPair]; rfl

private lemma c4Gen_real_aux (α : ℕ) :
    (c4GenU α : ℝ) = (3 - 2 * Real.sqrt 2) ^ α * (2 + Real.sqrt 2) -
        (-2 + Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ α ∧
      (c4GenV α : ℝ) = ((3 + 2 * Real.sqrt 2) ^ α * (-1 + Real.sqrt 2) -
        (1 + Real.sqrt 2) * (3 - 2 * Real.sqrt 2) ^ α) / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction α with
  | zero => simp only [c4GenU_zero, c4GenV_zero, pow_zero]; constructor <;> ring
  | succ α ih =>
    rw [c4GenU_succ, c4GenV_succ]; push_cast; rw [ih.1, ih.2]
    rw [pow_succ (3 + 2 * Real.sqrt 2) α, pow_succ (3 - 2 * Real.sqrt 2) α]
    constructor <;> (ring_nf; rw [hs2]; ring)

/-- Exact real radical formula `(3.13)` for `c4GenU`. -/
theorem c4GenU_real_eq (α : ℕ) :
    (c4GenU α : ℝ) = (3 - 2 * Real.sqrt 2) ^ α * (2 + Real.sqrt 2) -
      (-2 + Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ α := (c4Gen_real_aux α).1

/-- Exact real radical formula `(3.13)` for `c4GenV`. -/
theorem c4GenV_real_eq (α : ℕ) :
    (c4GenV α : ℝ) = ((3 + 2 * Real.sqrt 2) ^ α * (-1 + Real.sqrt 2) -
      (1 + Real.sqrt 2) * (3 - 2 * Real.sqrt 2) ^ α) / 2 := (c4Gen_real_aux α).2

/-- Every pair `(c4GenU α, c4GenV α)` satisfies `u ^ 2 = 8 * v ^ 2 + 8`. -/
theorem c4Gen_pell_identity (α : ℕ) : c4GenU α ^ 2 = 8 * c4GenV α ^ 2 + 8 := by
  induction α with
  | zero => simp
  | succ α ih => rw [c4GenU_succ, c4GenV_succ]; linear_combination ih

private lemma c4Gen_step_four (α : ℕ) :
    c4GenU (α + 4) = 577 * c4GenU α + 1632 * c4GenV α ∧
      c4GenV (α + 4) = 204 * c4GenU α + 577 * c4GenV α := by
  simp only [c4GenU_succ, c4GenV_succ]; constructor <;> ring

private lemma c4Gen_mod_four (α : ℕ) :
    (c4GenU (4 * α) = (c4Seq1 α).1 ∧ c4GenV (4 * α) = 2 * (c4Seq1 α).2 - 1) ∧
      (c4GenU (4 * α + 1) = (c4Seq3 α).1 ∧ c4GenV (4 * α + 1) = 2 * (c4Seq3 α).2 - 1) ∧
      (c4GenU (4 * α + 2) = (c4Seq4 α).1 ∧ c4GenV (4 * α + 2) = 2 * (c4Seq4 α).2 - 1) ∧
      (c4GenU (4 * α + 3) = (c4Seq2 (α + 1)).1 ∧
        c4GenV (4 * α + 3) = 2 * (c4Seq2 (α + 1)).2 - 1) := by
  induction α with
  | zero => simp only [Nat.mul_zero, Nat.zero_add]; decide
  | succ α ih =>
    rcases ih with ⟨⟨h0u, h0v⟩, ⟨h1u, h1v⟩, ⟨h2u, h2v⟩, ⟨h3u, h3v⟩⟩
    have s0 := c4Gen_step_four (4 * α); have s1 := c4Gen_step_four (4 * α + 1)
    have s2 := c4Gen_step_four (4 * α + 2); have s3 := c4Gen_step_four (4 * α + 3)
    rw [show 4 * (α + 1) = 4 * α + 4 by omega, Nat.add_right_comm (4 * α) 4 1,
      Nat.add_right_comm (4 * α) 4 2, Nat.add_right_comm (4 * α) 4 3,
      c4Seq1_succ, c4Seq3_succ, c4Seq4_succ, c4Seq2_succ]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      [rw [s0.1, h0u, h0v]; rw [s0.2, h0u, h0v]; rw [s1.1, h1u, h1v]; rw [s1.2, h1u, h1v];
       rw [s2.1, h2u, h2v]; rw [s2.2, h2u, h2v]; rw [s3.1, h3u, h3v]; rw [s3.2, h3u, h3v]] <;> ring

private lemma c4_pow_rules (α : ℕ) :
    ((3 + 2 * Real.sqrt 2) ^ (4 * α) = (577 + 408 * Real.sqrt 2) ^ α ∧
      (3 - 2 * Real.sqrt 2) ^ (4 * α) = (577 - 408 * Real.sqrt 2) ^ α) ∧
    ((3 + 2 * Real.sqrt 2) ^ 2 = 17 + 12 * Real.sqrt 2 ∧
      (3 - 2 * Real.sqrt 2) ^ 2 = 17 - 12 * Real.sqrt 2) ∧
    ((3 + 2 * Real.sqrt 2) ^ 3 = 99 + 70 * Real.sqrt 2 ∧
      (3 - 2 * Real.sqrt 2) ^ 3 = 99 - 70 * Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : (3 + 2 * Real.sqrt 2) ^ 2 = 17 + 12 * Real.sqrt 2 := by ring_nf; rw [hs2]; ring
  have h2m : (3 - 2 * Real.sqrt 2) ^ 2 = 17 - 12 * Real.sqrt 2 := by ring_nf; rw [hs2]; ring
  have h4p : (3 + 2 * Real.sqrt 2) ^ 4 = 577 + 408 * Real.sqrt 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2p]; ring_nf; rw [hs2]; ring
  have h4m : (3 - 2 * Real.sqrt 2) ^ 4 = 577 - 408 * Real.sqrt 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2m]; ring_nf; rw [hs2]; ring
  refine ⟨⟨by rw [pow_mul, h4p], by rw [pow_mul, h4m]⟩, ⟨h2p, h2m⟩,
    ⟨by rw [pow_succ, h2p]; ring_nf; rw [hs2]; ring,
     by rw [pow_succ, h2m]; ring_nf; rw [hs2]; ring⟩⟩

private lemma c4Gen_seq_cast {k : ℕ} {p : ℤ × ℤ} (h : c4GenU k = p.1 ∧ c4GenV k = 2 * p.2 - 1) :
    (p.1 : ℝ) = (c4GenU k : ℝ) ∧ (p.2 : ℝ) = ((c4GenV k : ℝ) + 1) / 2 :=
  ⟨by exact_mod_cast h.1.symm,
    by linarith [show (c4GenV k : ℝ) = 2 * (p.2 : ℝ) - 1 by exact_mod_cast h.2]⟩

/-- Exact real radical formula `(3.8)` for `c4Seq1`. -/
theorem c4Seq1_real_eq (α : ℕ) :
    ((c4Seq1 α).1 : ℝ) = (577 - 408 * Real.sqrt 2) ^ α * (2 + Real.sqrt 2) -
        (-2 + Real.sqrt 2) * (577 + 408 * Real.sqrt 2) ^ α ∧
      ((c4Seq1 α).2 : ℝ) = (2 + (-1 + Real.sqrt 2) * (577 + 408 * Real.sqrt 2) ^ α -
        (577 - 408 * Real.sqrt 2) ^ α * (1 + Real.sqrt 2)) / 4 := by
  have hc := c4Gen_seq_cast (c4Gen_mod_four α).1
  rw [hc.1, hc.2, c4GenU_real_eq, c4GenV_real_eq, (c4_pow_rules α).1.1, (c4_pow_rules α).1.2]
  constructor <;> ring

/-- Exact real radical formula `(3.9)` for `c4Seq2`. -/
theorem c4Seq2_real_eq (α : ℕ) :
    ((c4Seq2 α).1 : ℝ) = (577 - 408 * Real.sqrt 2) ^ α * (10 + 7 * Real.sqrt 2) +
        (10 - 7 * Real.sqrt 2) * (577 + 408 * Real.sqrt 2) ^ α ∧
      ((c4Seq2 α).2 : ℝ) = (2 - (7 + 5 * Real.sqrt 2) * (577 - 408 * Real.sqrt 2) ^ α -
        (577 + 408 * Real.sqrt 2) ^ α * (7 - 5 * Real.sqrt 2)) / 4 := by
  cases α with
  | zero => simp only [c4Seq2_zero, pow_zero]; push_cast; constructor <;> ring
  | succ α =>
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hc := c4Gen_seq_cast (c4Gen_mod_four α).2.2.2
    rw [hc.1, hc.2, c4GenU_real_eq, c4GenV_real_eq, pow_add, pow_add, (c4_pow_rules α).1.1,
      (c4_pow_rules α).1.2, (c4_pow_rules α).2.2.1, (c4_pow_rules α).2.2.2,
      pow_succ (577 + 408 * Real.sqrt 2), pow_succ (577 - 408 * Real.sqrt 2)]
    constructor <;> (ring_nf; rw [hs2]; ring)

/-- Exact real radical formula `(3.10)` for `c4Seq3`. -/
theorem c4Seq3_real_eq (α : ℕ) :
    ((c4Seq3 α).1 : ℝ) = (577 + 408 * Real.sqrt 2) ^ α * (2 + Real.sqrt 2) -
        (-2 + Real.sqrt 2) * (577 - 408 * Real.sqrt 2) ^ α ∧
      ((c4Seq3 α).2 : ℝ) = (2 + (1 + Real.sqrt 2) * (577 + 408 * Real.sqrt 2) ^ α -
        (577 - 408 * Real.sqrt 2) ^ α * (-1 + Real.sqrt 2)) / 4 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := c4Gen_seq_cast (c4Gen_mod_four α).2.1
  rw [hc.1, hc.2, c4GenU_real_eq, c4GenV_real_eq, pow_succ (3 + 2 * Real.sqrt 2),
    pow_succ (3 - 2 * Real.sqrt 2), (c4_pow_rules α).1.1, (c4_pow_rules α).1.2]
  constructor <;> (ring_nf; rw [hs2]; ring)

/-- Exact real radical formula `(3.11)` for `c4Seq4`. -/
theorem c4Seq4_real_eq (α : ℕ) :
    ((c4Seq4 α).1 : ℝ) = (577 + 408 * Real.sqrt 2) ^ α * (10 + 7 * Real.sqrt 2) -
        (-10 + 7 * Real.sqrt 2) * (577 - 408 * Real.sqrt 2) ^ α ∧
      ((c4Seq4 α).2 : ℝ) = (2 + (7 + 5 * Real.sqrt 2) * (577 + 408 * Real.sqrt 2) ^ α -
        (577 - 408 * Real.sqrt 2) ^ α * (-7 + 5 * Real.sqrt 2)) / 4 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc := c4Gen_seq_cast (c4Gen_mod_four α).2.2.1
  rw [hc.1, hc.2, c4GenU_real_eq, c4GenV_real_eq, pow_add, pow_add, (c4_pow_rules α).1.1,
    (c4_pow_rules α).1.2, (c4_pow_rules α).2.1.1, (c4_pow_rules α).2.1.2]
  constructor <;> (ring_nf; rw [hs2]; ring)

private lemma c4Iter_sol {p0 : ℤ × ℤ} (h0 : p0.1 ^ 2 = 8 * (2 * p0.2 - 1) ^ 2 + 8) (α : ℕ) :
    (c4Iter p0 α).1 ^ 2 = 8 * (2 * (c4Iter p0 α).2 - 1) ^ 2 + 8 := by
  induction α with
  | zero => exact h0
  | succ α ih => dsimp [c4Iter, c4Step]; linear_combination ih

/-- Every term of `c4Seq1` solves `u ^ 2 = 8 * (2 * j - 1) ^ 2 + 8`. -/
theorem c4Seq1_sol (α : ℕ) : (c4Seq1 α).1 ^ 2 = 8 * (2 * (c4Seq1 α).2 - 1) ^ 2 + 8 :=
  c4Iter_sol (by decide) α

/-- Every term of `c4Seq2` solves `u ^ 2 = 8 * (2 * j - 1) ^ 2 + 8`. -/
theorem c4Seq2_sol (α : ℕ) : (c4Seq2 α).1 ^ 2 = 8 * (2 * (c4Seq2 α).2 - 1) ^ 2 + 8 :=
  c4Iter_sol (by decide) α

/-- Every term of `c4Seq3` solves `u ^ 2 = 8 * (2 * j - 1) ^ 2 + 8`. -/
theorem c4Seq3_sol (α : ℕ) : (c4Seq3 α).1 ^ 2 = 8 * (2 * (c4Seq3 α).2 - 1) ^ 2 + 8 :=
  c4Iter_sol (by decide) α

/-- Every term of `c4Seq4` solves `u ^ 2 = 8 * (2 * j - 1) ^ 2 + 8`. -/
theorem c4Seq4_sol (α : ℕ) : (c4Seq4 α).1 ^ 2 = 8 * (2 * (c4Seq4 α).2 - 1) ^ 2 + 8 :=
  c4Iter_sol (by decide) α

/-- The `α = 0` values of the four `(C4)` Pell sequences. -/
theorem prop3_2_alpha_zero :
    c4Seq1 0 = (4, 0) ∧ c4Seq2 0 = (20, -3) ∧ c4Seq3 0 = (4, 1) ∧ c4Seq4 0 = (20, 4) := by decide

/-- The `α = 1` and `α = 2` terms of the four `(C4)` Pell sequences. -/
theorem prop3_2_initial_terms :
    c4Seq1 1 = (676, 120) ∧ c4Seq1 2 = (780100, 137904) ∧
      c4Seq2 1 = (116, 21) ∧ c4Seq2 2 = (133844, 23661) ∧
      c4Seq3 1 = (3940, 697) ∧ c4Seq3 2 = (4546756, 803761) ∧
      c4Seq4 1 = (22964, 4060) ∧ c4Seq4 2 = (26500436, 4684660) := by decide

/-- Printed coordinate discrepancy in `(3.11)`: `(22964, 460)` does not solve `(3.7)`, whereas
`c4Seq4 1 = (22964, 4060)`. -/
theorem prop3_2_typo_counterexample :
    (22964 : ℤ) ^ 2 ≠ 8 * (2 * (460 : ℤ) - 1) ^ 2 + 8 ∧ c4Seq4 1 = (22964, 4060) := by decide

private lemma c4Gen_pos_aux :
    ∀ u v : ℕ, 0 < u → 0 < v → (u : ℤ) ^ 2 = 8 * (v : ℤ) ^ 2 + 8 →
      ∃ α : ℕ, 1 ≤ α ∧ (u : ℤ) = c4GenU α ∧ (v : ℤ) = c4GenV α := by
  intro u; induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v hu hv hsol
    rcases eq_or_lt_of_le (show 1 ≤ v from hv) with h1 | hv_gt
    · rw [← h1] at hsol; have hu16 : (u : ℤ) ^ 2 = 16 := by omega
      exact ⟨1, le_rfl, by rw [show u = 4 by nlinarith]; simp, by rw [← h1]; simp⟩
    · have hv_ne2 : v ≠ 2 := by
        rintro rfl; have hu40 : (u : ℤ) ^ 2 = 40 := by omega
        rcases (by omega : (u : ℤ) ≤ 6 ∨ 7 ≤ (u : ℤ)) with h | h <;> nlinarith
      have : 3 ≤ v := by omega
      have : 8 * (v : ℤ) < 3 * u ∧ (u : ℤ) < 3 * v := ⟨by nlinarith, by nlinarith⟩
      set u' : ℕ := 3 * u - 8 * v; set v' : ℕ := 3 * v - u
      have hsol' : (u' : ℤ) ^ 2 = 8 * (v' : ℤ) ^ 2 + 8 := by
        rw [show (u' : ℤ) = 3 * u - 8 * v by omega, show (v' : ℤ) = 3 * v - u by omega]
        linear_combination hsol
      obtain ⟨α, _, hαu, hαv⟩ := ih u' (by omega) v' (by omega) (by omega) hsol'
      exact ⟨α + 1, by omega, by rw [c4GenU_succ, ← hαu, ← hαv]; omega,
        by rw [c4GenV_succ, ← hαu, ← hαv]; omega⟩

/-- Complete characterization of positive integer solutions to `u ^ 2 = 8 * v ^ 2 + 8`. -/
theorem c4Gen_pos_iff (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    (u : ℤ) ^ 2 = 8 * (v : ℤ) ^ 2 + 8 ↔
      ∃ α : ℕ, 1 ≤ α ∧ (u : ℤ) = c4GenU α ∧ (v : ℤ) = c4GenV α :=
  ⟨c4Gen_pos_aux u v hu hv,
    fun ⟨_, _, hu_eq, hv_eq⟩ => by rw [hu_eq, hv_eq]; exact c4Gen_pell_identity _⟩

/-- Complete classification of positive integer solutions `(u, j)` to `(3.7)` by the four
fundamental sequences `(3.8)–(3.11)`. -/
theorem c4_pell_complete_3_7 (u j : ℕ) (hu : 0 < u) (hj : 1 ≤ j)
    (h : (u : ℤ) ^ 2 = 8 * (2 * (j : ℤ) - 1) ^ 2 + 8) :
    (∃ α : ℕ, 1 ≤ α ∧ ((u : ℤ), (j : ℤ)) = c4Seq1 α) ∨
      (∃ α : ℕ, 1 ≤ α ∧ ((u : ℤ), (j : ℤ)) = c4Seq2 α) ∨
      (∃ α : ℕ, ((u : ℤ), (j : ℤ)) = c4Seq3 α) ∨
      (∃ α : ℕ, ((u : ℤ), (j : ℤ)) = c4Seq4 α) := by
  set v : ℕ := 2 * j - 1
  have h' : (u : ℤ) ^ 2 = 8 * (v : ℤ) ^ 2 + 8 := by rwa [show (v : ℤ) = 2 * j - 1 by omega]
  obtain ⟨a, ha, hau, hav⟩ := (c4Gen_pos_iff u v hu (by omega)).mp h'
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with h0 | h1 | h2 | h3
  · left; refine ⟨a / 4, by omega, ?_⟩; have hm := (c4Gen_mod_four (a / 4)).1
    rw [show a = 4 * (a / 4) by omega] at hau hav; ext <;> dsimp <;> omega
  · right; right; left; refine ⟨a / 4, ?_⟩; have hm := (c4Gen_mod_four (a / 4)).2.1
    rw [show a = 4 * (a / 4) + 1 by omega] at hau hav; ext <;> dsimp <;> omega
  · right; right; right; refine ⟨a / 4, ?_⟩; have hm := (c4Gen_mod_four (a / 4)).2.2.1
    rw [show a = 4 * (a / 4) + 2 by omega] at hau hav; ext <;> dsimp <;> omega
  · right; left; refine ⟨a / 4 + 1, by omega, ?_⟩; have hm := (c4Gen_mod_four (a / 4)).2.2.2
    rw [show a = 4 * (a / 4) + 3 by omega] at hau hav; ext <;> dsimp <;> omega

/-- Substitution `v = w - 1 / 2` transforms `u ^ 2 = 8 * v ^ 2 + 8` into `(3.14)`. -/
theorem eq3_14_of_half_eq3_12 {R : Type*} [Field R] [CharZero R] (u w : R) :
    u ^ 2 = 8 * (w - 1 / 2) ^ 2 + 8 ↔ u ^ 2 = 2 * (2 * w - 1) ^ 2 + 8 := by
  rw [show (8 : R) * (w - 1 / 2) ^ 2 + 8 = 2 * (2 * w - 1) ^ 2 + 8 by ring]

/-- Half-integer quadratic reduction `w + 1 / 2 = 2 * (p - 1 / 2) ^ 2`. -/
theorem eq3_14_half_quadratic {R : Type*} [Field R] [CharZero R] (p w : R) :
    w + 1 / 2 = 2 * (p - 1 / 2) ^ 2 ↔ 2 * p ^ 2 - 2 * p - w = 0 :=
  ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

/-- Equation `(3.14)` has no integer solutions (modulo `4`). -/
theorem eq3_14_no_int_solutions : ¬ ∃ u w : ℤ, u ^ 2 = 2 * (2 * w - 1) ^ 2 + 8 := by
  rintro ⟨u, w, h⟩
  have hrhs : 2 * (2 * w - 1) ^ 2 + 8 = 4 * (2 * (w ^ 2 - w) + 2) + 2 := by ring
  have hmod := sq_mod_four u; omega

end

end Papers.arxiv_2202_03387
