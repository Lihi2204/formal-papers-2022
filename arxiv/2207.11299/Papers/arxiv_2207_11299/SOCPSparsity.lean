module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2207_11299.Sparsity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second-Order Cone Program Sparsification and Tightness

This module formalizes Subsection 3.2 (Theorem 3.5 and Example 3.6) of Zhen Dai and Lek-Heng Lim,
*"Rank-constrained Hyperbolic Programming"* (`arXiv:2207.11299`), in Lean with standard
Lean axioms:

1. **Second-order cone programs (SOCP)**: `socpLhsNorm`, `IsSOCPFeasible`, `IsSOCPOptimal`.
2. **SOCP sparsification & attainment boundary**: `exists_isSOCPOptimal_vecCard_le_of_optimal`
   proving existence of an optimal solution with `vecCard x* ≤ m + ∑ i, (ms i + 1)` from any
   optimal solution, paired with `socp_feasible_bddBelow_not_exists_optimal_counterexample`
   exhibiting a feasible rotated-hyperbola SOCP on `Fin 2` that is bounded below (infimum `0`) yet
   attains no optimal solution.
3. **Tightness of the SOCP sparsity bound**: `socpSparsityTightness` for arbitrary dimensions,
   equality counts, and cone sizes.

## Main declarations

- `Papers.arxiv_2207_11299.socpLhsNorm`, `Papers.arxiv_2207_11299.IsSOCPFeasible`,
  `Papers.arxiv_2207_11299.IsSOCPOptimal`,
  `Papers.arxiv_2207_11299.exists_isSOCPOptimal_vecCard_le_of_optimal`,
  `Papers.arxiv_2207_11299.socp_feasible_bddBelow_not_exists_optimal_counterexample`,
  `Papers.arxiv_2207_11299.socpSparsityTightness`.

## Source correspondence

- `main.tex`, Section 3.2, Theorem 3.5 (`thm:socp:sparsity`,
  `def:socp`) & Example 3.6 (`socp:sp:tight:eg`): `socpLhsNorm`, `IsSOCPFeasible`,
  `IsSOCPOptimal`, `exists_isSOCPOptimal_vecCard_le_of_optimal`, `socpSparsityTightness`.

## Formalization notes

- In `arXiv:2207.11299`, Theorem 3.5 (`thm:socp:sparsity`) states only that the SOCP is feasible,
  and opens its proof with *"Let $y$ be a solution to the SOCP..."*. Even when an SOCP is feasible,
  bounded below, and has trivial joint kernel, its infimum need not be attained:
  `socp_feasible_bddBelow_not_exists_optimal_counterexample` exhibits a rotated-hyperbola SOCP on
  `Fin 2` with infimum `0` and no optimal solution. Once an optimal solution exists,
  `exists_isSOCPOptimal_vecCard_le_of_optimal` proves the exact sparsity bound.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2207_11299

/-- Euclidean norm `‖A *ᵥ x + b‖₂` in `ℝ^m` appearing on the left-hand side of a second-order
cone constraint. -/
noncomputable def socpLhsNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (A *ᵥ x + b)‖

lemma socpLhsNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : socpLhsNorm A b x = ‖WithLp.toLp 2 (A *ᵥ x + b)‖ := rfl

lemma socpLhsNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    socpLhsNorm A b x ^ 2 = ∑ r : Fin m, ((A *ᵥ x) r + b r) ^ 2 := by
  rw [socpLhsNorm_def, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Feasibility for a second-order cone program (SOCP): `‖A i *ᵥ x + b i‖₂ ≤ c i ⬝ᵥ x + d i`
for all `i : Fin k` and `F *ᵥ x = g`. -/
def IsSOCPFeasible {m n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin k, socpLhsNorm (A i) (b i) x ≤ c i ⬝ᵥ x + d i) ∧ F *ᵥ x = g

lemma isSOCPFeasible_def {m n k : ℕ} {ms : Fin k → ℕ}
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (x : Fin n → ℝ) :
    IsSOCPFeasible A b c d F g x =
      ((∀ i : Fin k, socpLhsNorm (A i) (b i) x ≤ c i ⬝ᵥ x + d i) ∧ F *ᵥ x = g) := rfl

@[simp, grind =]
lemma isSOCPFeasible_iff {m n k : ℕ} {ms : Fin k → ℕ}
    {A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ} {b : ∀ i : Fin k, Fin (ms i) → ℝ}
    {c : Fin k → Fin n → ℝ} {d : Fin k → ℝ}
    {F : Matrix (Fin m) (Fin n) ℝ} {g : Fin m → ℝ} {x : Fin n → ℝ} :
    IsSOCPFeasible A b c d F g x ↔
      (∀ i : Fin k, socpLhsNorm (A i) (b i) x ≤ c i ⬝ᵥ x + d i) ∧ F *ᵥ x = g := Iff.rfl

/-- Optimality for a second-order cone program (SOCP): `x` is feasible and minimizes `obj ⬝ᵥ x`
among all feasible vectors. -/
def IsSOCPOptimal {m n k : ℕ} {ms : Fin k → ℕ} (obj : Fin n → ℝ)
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  IsSOCPFeasible A b c d F g x ∧
    ∀ y, IsSOCPFeasible A b c d F g y → obj ⬝ᵥ x ≤ obj ⬝ᵥ y

lemma isSOCPOptimal_def {m n k : ℕ} {ms : Fin k → ℕ} (obj : Fin n → ℝ)
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) (x : Fin n → ℝ) :
    IsSOCPOptimal obj A b c d F g x =
      (IsSOCPFeasible A b c d F g x ∧
        ∀ y, IsSOCPFeasible A b c d F g y → obj ⬝ᵥ x ≤ obj ⬝ᵥ y) := rfl

@[simp, grind =]
lemma isSOCPOptimal_iff {m n k : ℕ} {ms : Fin k → ℕ} {obj : Fin n → ℝ}
    {A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ} {b : ∀ i : Fin k, Fin (ms i) → ℝ}
    {c : Fin k → Fin n → ℝ} {d : Fin k → ℝ}
    {F : Matrix (Fin m) (Fin n) ℝ} {g : Fin m → ℝ} {x : Fin n → ℝ} :
    IsSOCPOptimal obj A b c d F g x ↔
      IsSOCPFeasible A b c d F g x ∧
        ∀ y, IsSOCPFeasible A b c d F g y → obj ⬝ᵥ x ≤ obj ⬝ᵥ y := Iff.rfl

/-- **SOCP sparsification from an optimal solution**: given an optimal solution `y` of an SOCP
`(obj, A, b, c, d, F, g)` with `k` cones of sizes `ms i` and `m` linear equality constraints, there
exists an optimal solution `x*` with `vecCard x* ≤ m + ∑ i : Fin k, (ms i + 1)`. -/
theorem exists_isSOCPOptimal_vecCard_le_of_optimal {m n k : ℕ} {ms : Fin k → ℕ} (obj : Fin n → ℝ)
    (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
    (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ) {y : Fin n → ℝ}
    (hy : IsSOCPOptimal obj A b c d F g y) :
    ∃ xStar : Fin n → ℝ, IsSOCPOptimal obj A b c d F g xStar ∧
      vecCard xStar ≤ m + ∑ i : Fin k, (ms i + 1) := by
  classical
  let RowIdx := (Σ i : Fin k, Fin (ms i)) ⊕ Fin k ⊕ Fin m
  let hCard : Fintype.card RowIdx = m + ∑ i : Fin k, (ms i + 1) := by
    simp only [RowIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega
  let eRow : Fin (m + ∑ i : Fin k, (ms i + 1)) ≃ RowIdx :=
    (Fintype.equivFinOfCardEq hCard).symm
  let rowMat : RowIdx → Fin n → ℝ
    | .inl ⟨i, t⟩ => A i t
    | .inr (.inl i) => c i
    | .inr (.inr s) => F s
  let rowRhs : RowIdx → ℝ
    | .inl ⟨i, t⟩ => (A i *ᵥ y) t
    | .inr (.inl i) => c i ⬝ᵥ y
    | .inr (.inr s) => g s
  let A_lp : Matrix (Fin (m + ∑ i : Fin k, (ms i + 1))) (Fin n) ℝ :=
    Matrix.of fun r j ↦ rowMat (eRow r) j
  let b_lp : Fin (m + ∑ i : Fin k, (ms i + 1)) → ℝ := fun r ↦ rowRhs (eRow r)
  have hfeas_iff : ∀ x : Fin n → ℝ,
      IsEqLPFeasible A_lp b_lp x ↔
        (∀ i : Fin k, A i *ᵥ x = A i *ᵥ y) ∧
          (∀ i : Fin k, c i ⬝ᵥ x = c i ⬝ᵥ y) ∧ F *ᵥ x = g := fun x ↦ by
    rw [isEqLPFeasible_iff]
    constructor
    · intro hx
      have hrow : ∀ rw : RowIdx, rowMat rw ⬝ᵥ x = rowRhs rw := fun rw ↦ by
        have h := congrFun hx (eRow.symm rw)
        simpa [A_lp, b_lp, Matrix.mulVec, Equiv.apply_symm_apply] using h
      refine ⟨fun i ↦ funext fun t ↦ hrow (.inl ⟨i, t⟩),
        fun i ↦ hrow (.inr (.inl i)), funext fun s ↦ hrow (.inr (.inr s))⟩
    · rintro ⟨h1, h2, h3⟩
      ext r
      change rowMat (eRow r) ⬝ᵥ x = rowRhs (eRow r)
      rcases eRow r with ⟨i, t⟩ | i | s
      · exact congrFun (h1 i) t
      · exact h2 i
      · exact congrFun h3 s
  have hy_lp_opt : IsEqLPOptimal A_lp b_lp obj y := by
    refine ⟨(hfeas_iff y).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, hy.1.2⟩, fun z hz ↦ ?_⟩
    obtain ⟨hAiz, hcz, hFz⟩ := (hfeas_iff z).mp hz
    have hz_socp : IsSOCPFeasible A b c d F g z := by
      refine ⟨fun i ↦ ?_, hFz⟩
      rw [socpLhsNorm_def, hAiz i, hcz i]
      exact hy.1.1 i
    exact hy.2 z hz_socp
  obtain ⟨xStar, hxStar_opt, hxStar_card, hxStar_obj⟩ :=
    exists_isEqLPOptimal_vecCard_le_of_optimal hy_lp_opt
  obtain ⟨hAix, hcx, hFx⟩ := (hfeas_iff xStar).mp hxStar_opt.1
  refine ⟨xStar, ⟨⟨fun i ↦ ?_, hFx⟩, fun z hz ↦ ?_⟩, hxStar_card⟩
  · rw [socpLhsNorm_def, hAix i, hcx i]
    exact hy.1.1 i
  · rw [hxStar_obj]
    exact hy.2 z hz

/-- **Rotated-hyperbola non-attainment counterexample for SOCP**: on `Fin 2`, minimizing `x₀`
subject to the second-order cone constraint `‖(x₀ - x₁, 2)‖₂ ≤ x₀ + x₁` (equivalent to `x₀ > 0`
and `x₀ x₁ ≥ 1`) is feasible and bounded below by `0` with trivial joint kernel, yet attains no
optimal solution (infimum `0` is unattained). -/
theorem socp_feasible_bddBelow_not_exists_optimal_counterexample :
    ∃ (obj : Fin 2 → ℝ)
      (A : ∀ _i : Fin 1, Matrix (Fin 2) (Fin 2) ℝ) (b : ∀ _i : Fin 1, Fin 2 → ℝ)
      (c : Fin 1 → Fin 2 → ℝ) (d : Fin 1 → ℝ)
      (F : Matrix (Fin 0) (Fin 2) ℝ) (g : Fin 0 → ℝ),
      (∃ x : Fin 2 → ℝ, IsSOCPFeasible A b c d F g x) ∧
      BddBelow ((obj ⬝ᵥ ·) '' {x | IsSOCPFeasible A b c d F g x}) ∧
      ¬ ∃ xStar : Fin 2 → ℝ, IsSOCPOptimal obj A b c d F g xStar := by
  let obj : Fin 2 → ℝ := ![1, 0]
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, -1], ![0, 0]]
  let b : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 2]
  let c : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  let d : Fin 1 → ℝ := 0
  let F : Matrix (Fin 0) (Fin 2) ℝ := 0
  let g : Fin 0 → ℝ := 0
  have hnorm_sq : ∀ x : Fin 2 → ℝ,
      socpLhsNorm (A 0) (b 0) x ^ 2 = (x 0 - x 1) ^ 2 + 4 := fun x ↦ by
    rw [socpLhsNorm_sq, Fin.sum_univ_two]
    simp only [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hfeas_iff : ∀ x : Fin 2 → ℝ,
      IsSOCPFeasible A b c d F g x ↔ 0 < x 0 ∧ 1 ≤ x 0 * x 1 := fun x ↦ by
    rw [isSOCPFeasible_iff]
    have hF : F *ᵥ x = g := by ext r; exact Fin.elim0 r
    have hc_val : c 0 ⬝ᵥ x + d 0 = x 0 + x 1 := by
      simp [c, d, dotProduct, Fin.sum_univ_two]
    constructor
    · rintro ⟨hcone, _⟩
      have h0 := hcone 0
      rw [hc_val] at h0
      have hnn : 0 ≤ x 0 + x 1 := (norm_nonneg _).trans h0
      have hsq : socpLhsNorm (A 0) (b 0) x ^ 2 ≤ (x 0 + x 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h0 2
      rw [hnorm_sq] at hsq
      have hprod : 1 ≤ x 0 * x 1 := by linarith
      have hx0_pos : 0 < x 0 := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with hx0 | hxneg
        · rw [hx0, zero_mul] at hprod; linarith
        · have hx1 : 0 ≤ x 1 := by linarith
          have : x 0 * x 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxneg.le hx1
          linarith
      exact ⟨hx0_pos, hprod⟩
    · rintro ⟨hx0_pos, hprod⟩
      refine ⟨fun i ↦ ?_, hF⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hc_val]
      have hsq : socpLhsNorm (A 0) (b 0) x ^ 2 ≤ (x 0 + x 1) ^ 2 := by
        rw [hnorm_sq]; linarith
      exact (abs_le_of_sq_le_sq' hsq (by nlinarith)).2
  have hfeas1 : IsSOCPFeasible A b c d F g ![1, 1] := (hfeas_iff _).mpr (by norm_num)
  have hbdd : BddBelow ((obj ⬝ᵥ ·) '' {x | IsSOCPFeasible A b c d F g x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx0, _⟩ := (hfeas_iff x).mp hx
    simp only [obj, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero]
    exact hx0.le
  refine ⟨obj, A, b, c, d, F, g, ⟨![1, 1], hfeas1⟩, hbdd, ?_⟩
  rintro ⟨xStar, hxStar_feas, hxStar_opt⟩
  obtain ⟨hx0, _⟩ := (hfeas_iff xStar).mp hxStar_feas
  let z : Fin 2 → ℝ := ![xStar 0 / 2, 2 / xStar 0]
  have hz_feas : IsSOCPFeasible A b c d F g z := (hfeas_iff z).mpr ⟨half_pos hx0, by
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : (xStar 0 / 2) * (2 / xStar 0) = 1 := by field_simp [hx0.ne']
    linarith⟩
  have hle := hxStar_opt z hz_feas
  simp only [obj, z, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, add_zero] at hle
  linarith

/-- **Tightness of the SOCP sparsity bound**: for every `m n k : ℕ` and cone sizes `ms : Fin k → ℕ`
satisfying `m + ∑ i, (ms i + 1) < n`, there exists an SOCP with `k` cones of sizes `ms i` and `m`
equality constraints that attains optimal value `k` and whose every optimal solution has cardinality
at least `m + ∑ i, (ms i + 1)`. -/
theorem socpSparsityTightness (m n k : ℕ) (ms : Fin k → ℕ)
    (hlt : m + ∑ i : Fin k, (ms i + 1) < n) :
    ∃ (obj : Fin n → ℝ)
      (A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ) (b : ∀ i : Fin k, Fin (ms i) → ℝ)
      (c : Fin k → Fin n → ℝ) (d : Fin k → ℝ)
      (F : Matrix (Fin m) (Fin n) ℝ) (g : Fin m → ℝ),
      (∃ xStar : Fin n → ℝ, IsSOCPOptimal obj A b c d F g xStar) ∧
      ∀ y : Fin n → ℝ, IsSOCPOptimal obj A b c d F g y →
        m + ∑ i : Fin k, (ms i + 1) ≤ vecCard y := by
  let r : Fin (k + 1) → ℕ := fun p ↦ ∑ j : Fin k, if j.1 < p.1 then ms j + 1 else 0
  have hr_zero : r 0 = 0 := by simp [r]
  have hr_succ : ∀ i : Fin k, r i.succ = r i.castSucc + (ms i + 1) := fun i ↦ by
    simp only [r, Fin.val_succ, Fin.val_castSucc]
    rw [show ms i + 1 = ∑ j : Fin k, if j = i then ms j + 1 else 0 from by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp
    · have h1 : j.1 < i.1 + 1 ↔ j.1 < i.1 := by
        have hne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h)
        omega
      simp [hij, h1]
  have hr_mono : Monotone r := fun a b hab ↦ Finset.sum_le_sum fun j _ ↦ by
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega
  have hr_last : r (Fin.last k) = ∑ i : Fin k, (ms i + 1) := by
    simp only [r, Fin.val_last]
    have hlt_all : ∀ j : Fin k, j.1 < k := fun j ↦ j.2
    simp [hlt_all]
  have hslot_lt : ∀ i : Fin k, r i.castSucc + ms i < r (Fin.last k) := fun i ↦ by
    have h1 : r i.castSucc + ms i < r i.succ := by rw [hr_succ i]; omega
    exact lt_of_lt_of_le h1 (hr_mono (Fin.le_last _))
  let A : ∀ i : Fin k, Matrix (Fin (ms i)) (Fin n) ℝ := fun i ↦
    Matrix.of fun row idx ↦ if idx.1 = r i.castSucc + row.1 then 1 else 0
  let b : ∀ i : Fin k, Fin (ms i) → ℝ := fun _ _ ↦ -1
  let c : Fin k → Fin n → ℝ := fun i idx ↦ if idx.1 = r i.castSucc + ms i then 1 else 0
  let d : Fin k → ℝ := fun _ ↦ -1
  let F : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun row idx ↦
    if idx.1 = r (Fin.last k) + row.1 then 1 else 0
  let g : Fin m → ℝ := fun _ ↦ 1
  let obj : Fin n → ℝ := fun idx ↦ ∑ i : Fin k, c i idx
  have hA_mul : ∀ (i : Fin k) (z : Fin n → ℝ) (row : Fin (ms i)),
      (A i *ᵥ z) row = z ⟨r i.castSucc + row.1, by
        have h1 := row.2; have h2 := hslot_lt i; rw [hr_last] at h2; omega⟩ := fun i z row ↦ by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨r i.castSucc + row.1, by
        have h1 := row.2; have h2 := hslot_lt i; rw [hr_last] at h2; omega⟩]
    · simp
    · intro idx _ hne
      have hne' : idx.1 ≠ r i.castSucc + row.1 := fun h ↦ hne (Fin.ext h)
      split_ifs
      · contradiction
      · ring
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hc_dot : ∀ (i : Fin k) (z : Fin n → ℝ),
      c i ⬝ᵥ z = z ⟨r i.castSucc + ms i, by
        have := hslot_lt i; rw [hr_last] at this; omega⟩ := fun i z ↦ by
    simp only [c, dotProduct, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨r i.castSucc + ms i, by
        have := hslot_lt i; rw [hr_last] at this; omega⟩]
    · simp
    · intro idx _ hne
      have hne' : idx.1 ≠ r i.castSucc + ms i := fun h ↦ hne (Fin.ext h)
      split_ifs
      · contradiction
      · ring
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hF_mul : ∀ (z : Fin n → ℝ) (row : Fin m),
      (F *ᵥ z) row = z ⟨r (Fin.last k) + row.1, by
        have := row.2; rw [hr_last]; omega⟩ := fun z row ↦ by
    simp only [F, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨r (Fin.last k) + row.1, by rw [hr_last]; omega⟩]
    · simp
    · intro idx _ hne
      have hne' : idx.1 ≠ r (Fin.last k) + row.1 := fun h ↦ hne (Fin.ext h)
      split_ifs
      · contradiction
      · ring
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hobj_dot : ∀ z : Fin n → ℝ,
      obj ⬝ᵥ z = ∑ i : Fin k, z ⟨r i.castSucc + ms i, by
        have := hslot_lt i; rw [hr_last] at this; omega⟩ := fun z ↦ by
    simp only [obj, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [dotProduct] using hc_dot i z
  have hfeas_lb : ∀ z : Fin n → ℝ, IsSOCPFeasible A b c d F g z →
      (k : ℝ) ≤ obj ⬝ᵥ z := fun z hz ↦ by
    have hz_slot : ∀ i : Fin k,
        1 ≤ z ⟨r i.castSucc + ms i, by
          have := hslot_lt i; rw [hr_last] at this; omega⟩ := fun i ↦ by
      have hci := hz.1 i
      rw [hc_dot i z] at hci
      have hnn : 0 ≤ socpLhsNorm (A i) (b i) z := norm_nonneg _
      dsimp only [d] at hci
      linarith
    rw [hobj_dot z]
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hz_slot i
  let xStar : Fin n → ℝ := fun idx ↦ if idx.1 < r (Fin.last k) + m then 1 else 0
  have hxStar_feas : IsSOCPFeasible A b c d F g xStar := by
    refine ⟨fun i ↦ ?_, funext fun row ↦ ?_⟩
    · have hzero : A i *ᵥ xStar + b i = 0 := by
        ext row
        rw [Pi.add_apply, hA_mul i xStar row]
        have hlt_u : r i.castSucc + row.1 < r (Fin.last k) + m := by
          have h1 := row.2; have h2 := hslot_lt i; omega
        have hlt_n : r i.castSucc + row.1 < n := by
          have h1 := row.2; have h2 := hslot_lt i; rw [hr_last] at h2; omega
        have hx1 : xStar ⟨r i.castSucc + row.1, hlt_n⟩ = 1 := by
          dsimp only [xStar]; split_ifs; rfl
        rw [hx1]
        norm_num [b]
      have hnorm0 : socpLhsNorm (A i) (b i) xStar = 0 := by
        rw [socpLhsNorm_def, hzero]; simp
      have hslot1 : xStar ⟨r i.castSucc + ms i, by
          have := hslot_lt i; rw [hr_last] at this; omega⟩ = 1 := by
        have hlt_u : r i.castSucc + ms i < r (Fin.last k) + m := by
          have := hslot_lt i; omega
        dsimp only [xStar]; split_ifs; rfl
      rw [hnorm0, hc_dot i xStar, hslot1]
      norm_num [d]
    · rw [hF_mul xStar row]
      have hlt_row : r (Fin.last k) + row.1 < r (Fin.last k) + m := by
        have := row.2; omega
      dsimp only [xStar]; split_ifs; rfl
  have hxStar_obj : obj ⬝ᵥ xStar = (k : ℝ) := by
    rw [hobj_dot xStar]
    have hslot1 : ∀ i : Fin k, xStar ⟨r i.castSucc + ms i, by
        have := hslot_lt i; rw [hr_last] at this; omega⟩ = 1 := fun i ↦ by
      have hlt_u : r i.castSucc + ms i < r (Fin.last k) + m := by
        have := hslot_lt i; omega
      dsimp only [xStar]; split_ifs; rfl
    simp [hslot1]
  have hxStar_opt : IsSOCPOptimal obj A b c d F g xStar :=
    ⟨hxStar_feas, fun z hz ↦ hxStar_obj.symm ▸ hfeas_lb z hz⟩
  refine ⟨obj, A, b, c, d, F, g, ⟨xStar, hxStar_opt⟩, fun y hy ↦ ?_⟩
  have hy_obj : obj ⬝ᵥ y = (k : ℝ) :=
    le_antisymm (hxStar_obj ▸ hy.2 xStar hxStar_feas) (hfeas_lb y hy.1)
  have hy_slot_ge : ∀ i : Fin k,
      1 ≤ y ⟨r i.castSucc + ms i, by
        have := hslot_lt i; rw [hr_last] at this; omega⟩ := fun i ↦ by
    have hci := hy.1.1 i
    rw [hc_dot i y] at hci
    have hnn : 0 ≤ socpLhsNorm (A i) (b i) y := norm_nonneg _
    dsimp only [d] at hci
    linarith
  have hy_slot_eq : ∀ i : Fin k,
      y ⟨r i.castSucc + ms i, by
        have := hslot_lt i; rw [hr_last] at this; omega⟩ = 1 := fun i ↦ by
    rw [hobj_dot y] at hy_obj
    have hsum0 : ∑ j : Fin k, (y ⟨r j.castSucc + ms j, by
        have := hslot_lt j; rw [hr_last] at this; omega⟩ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        hy_obj, sub_self]
    have hall := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hy_slot_ge j)) |>.mp
      hsum0 i (Finset.mem_univ i)
    linarith
  have hy_eq_one : ∀ (u : ℕ) (hu : u < r (Fin.last k) + m),
      y ⟨u, by rw [hr_last] at hu; omega⟩ = 1 := by
    intro u hu
    rcases lt_or_ge u (r (Fin.last k)) with hu_pre | hu_tail
    · have hfind : ∀ N : ℕ, (hN : N ≤ k) → u < r ⟨N, by omega⟩ →
          ∃ i : Fin k, r i.castSucc ≤ u ∧ u < r i.succ := by
        intro N
        induction N with
        | zero => intro _ h0; rw [show (⟨0, _⟩ : Fin (k + 1)) = 0 from rfl, hr_zero] at h0; omega
        | succ N' ih =>
          intro hNk hltN
          by_cases hprev : u < r ⟨N', by omega⟩
          · exact ih (by omega) hprev
          · refine ⟨⟨N', by omega⟩, not_lt.mp hprev, ?_⟩
            simpa [Fin.succ] using hltN
      obtain ⟨i, hi_lo, hi_hi⟩ := hfind k le_rfl (by simpa [Fin.last] using hu_pre)
      have hi_hi' : u < r i.castSucc + ms i + 1 := by rw [hr_succ i] at hi_hi; omega
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi_hi') with hu_eq | hu_lt
      · have := hy_slot_eq i
        simpa [hu_eq] using this
      · have hci := hy.1.1 i
        rw [hc_dot i y, hy_slot_eq i] at hci
        dsimp only [d] at hci
        have hnorm0 : socpLhsNorm (A i) (b i) y = 0 :=
          le_antisymm (by linarith) (norm_nonneg _)
        have hsq0 : socpLhsNorm (A i) (b i) y ^ 2 = 0 := by rw [hnorm0]; norm_num
        rw [socpLhsNorm_sq] at hsq0
        let row : Fin (ms i) := ⟨u - r i.castSucc, by omega⟩
        have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun (rw0 : Fin (ms i)) _ ↦
            sq_nonneg _) |>.mp hsq0 row (Finset.mem_univ row)
        have h0 := sq_eq_zero_iff.mp hterm
        rw [hA_mul i y row] at h0
        have hidx_eq : r i.castSucc + row.1 = u := by simp [row]; omega
        have hb0 : b i row = -1 := rfl
        have hy_congr : y ⟨r i.castSucc + row.1, by
              have h1 := row.2; have h2 := hslot_lt i; rw [hr_last] at h2; omega⟩ =
            y ⟨u, by rw [hr_last] at hu; omega⟩ := congrArg y (Fin.ext hidx_eq)
        rw [hb0, hy_congr] at h0
        linarith
    · let row : Fin m := ⟨u - r (Fin.last k), by omega⟩
      have hrow := congrFun hy.1.2 row
      rw [hF_mul y row] at hrow
      have hidx_eq : r (Fin.last k) + row.1 = u := by simp [row]; omega
      have hg0 : g row = 1 := rfl
      have hy_congr : y ⟨r (Fin.last k) + row.1, by
            have := row.2; rw [hr_last]; omega⟩ =
          y ⟨u, by rw [hr_last] at hu; omega⟩ := congrArg y (Fin.ext hidx_eq)
      rw [hg0, hy_congr] at hrow
      exact hrow
  have hsub : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < r (Fin.last k) + m) ⊆
      Finset.univ.filter fun idx : Fin n ↦ y idx ≠ 0 := by
    intro idx hidx
    have hlt_u : idx.1 < r (Fin.last k) + m := (Finset.mem_filter.mp hidx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩
    have h1 := hy_eq_one idx.1 hlt_u
    rw [show (⟨idx.1, _⟩ : Fin n) = idx from Fin.ext rfl] at h1
    rw [h1]
    exact one_ne_zero
  have hcard_range : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < r (Fin.last k) + m).card =
      r (Fin.last k) + m := by
    have hbi : (Finset.univ.filter fun idx : Fin n ↦ idx.1 < r (Fin.last k) + m).card =
        (Finset.range (r (Fin.last k) + m)).card := by
      refine Finset.card_bij (fun idx _ ↦ idx.1)
        (fun idx hidx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2)
        (fun a _ b _ hab ↦ Fin.ext hab)
        (fun u hu ↦ ⟨⟨u, by
          have := Finset.mem_range.mp hu
          rw [hr_last] at this
          omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hu⟩, rfl⟩)
    rw [hbi, Finset.card_range]
  calc m + ∑ i : Fin k, (ms i + 1)
      = r (Fin.last k) + m := by rw [hr_last, Nat.add_comm]
    _ = (Finset.univ.filter fun idx : Fin n ↦ idx.1 < r (Fin.last k) + m).card :=
          hcard_range.symm
    _ ≤ vecCard y := by simpa [vecCard_def] using Finset.card_le_card hsub

end Papers.arxiv_2207_11299
