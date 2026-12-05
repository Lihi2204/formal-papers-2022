module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shoan, "Enumeration of Tableaux of
   Unusual Shapes", arXiv:2206.11901, https://arxiv.org/abs/2206.11901. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11901.PivotHookRatio

/-!
# Rectangular Battery Shapes for k = 5 and k = 6

Formalizes the multiple hypergeometric enumeration theorems for rectangular battery shapes
`[(m^n), a, 5]` and `[(m^n), a, 6]` and the explicit height-`2` formula for `[(m^2), a, 5]`
from Section 5 of Amir Shoan, *Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`,
`main.tex`), under standard Lean axioms:

1. **The `k = 5` rectangular battery shape `[(m^n), a, 5]`** (`5 ≤ m`, `1 ≤ n`, `1 ≤ a`):
   `upperK5`, `lowerK5`, `rectBatteryCount_k5_term`, `rectBatteryCount_k5_generalized`, and the
   explicit height-`2` closed formula `rectBatteryCount_k5_n2`.
2. **The `k = 6` rectangular battery shape `[(m^n), a, 6]`** (`6 ≤ m`, `1 ≤ n`, `1 ≤ a`):
   `upperK6`, `upperK6Printed`, `lowerK6`, `rectBatteryCount_k6_term`, and
   `rectBatteryCount_k6_generalized`.

## Main declarations

- `upperK5`, `lowerK5`, `upperK5_zero`, `upperK5_one`, `upperK5_two`, `upperK5_three`,
  `lowerK5_zero`, `lowerK5_one`, `lowerK5_two`, `lowerK5_three`.
- `rectBatteryCount_k5_term`, `rectBatteryCount_k5_generalized`, `rectBatteryCount_k5_n2`.
- `upperK6`, `upperK6Printed`, `lowerK6`, `upperK6_zero`–`upperK6_four`,
  `upperK6Printed_zero`–`upperK6Printed_four`, `lowerK6_zero`–`lowerK6_four`.
- `rectBatteryCount_k6_term`, `rectBatteryCount_k6_generalized`.

## Source correspondence

- `main.tex:2545-2584` (Section 5, Theorem 5.9, `k = 5`) and `main.tex:2586-2982` (proof):
  `upperK5`, `lowerK5`, `rectBatteryCount_k5_term`, `rectBatteryCount_k5_generalized`.
- `main.tex:2983-3004` (Example 5.10, `[(m^2), a, 5]`): `rectBatteryCount_k5_n2`.
- `main.tex:3008-3068` (Section 5, Theorem 5.11, `k = 6`) and `main.tex:3070-3745` (proof):
  `upperK6`, `upperK6Printed`, `lowerK6`, `rectBatteryCount_k6_term`,
  `rectBatteryCount_k6_generalized`.

## Formalization Notes

- **`main.tex:3022, 3699` (Theorem 5.11, `k = 6` fifth upper parameter in row 2)**: In the third
  row (`ms = [t, v]`) of the multiple hypergeometric array for `[(m^n), a, 6]`, the fifth upper
  parameter is printed as `t - 1` (`upperK6Printed`) rather than `-t - 1` (`upperK6`), even
  though the paper's own binomial derivation uses `\binom{t+1}{w}^2`. The printed `t - 1` fails
  at `(m, n, a) = (6, 1, 1)` (giving `3` instead of `6`) and `(11, 7, 1)`. We formalize
  `rectBatteryCount_k6_term` and `rectBatteryCount_k6_generalized` with the repaired `-t - 1`
  (`upperK6`) and provide `upperK6Printed` for downstream erratum verification.
-/

public section

namespace Papers.arxiv_2206_11901

open Finset Nat

/-! ### Shared Pochhammer and Hypergeometric Expansion Helpers -/

section Helpers

private lemma ascPochhammer_eval_two' {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 2).eval x = x * (x + 1) := by
  simp [ascPochhammer_succ_eval]

private lemma generalizedCoeff_one_eval {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) :
    Hypergeometric.generalizedCoeff a b 1 1 = (∏ i, a i) / ∏ j, b j := by
  rw [Hypergeometric.generalizedCoeff_def]
  simp

private lemma generalizedCoeff_two_eval {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) :
    Hypergeometric.generalizedCoeff a b 1 2 =
      (∏ i, a i * (a i + 1)) / (2 * ∏ j, b j * (b j + 1)) := by
  rw [Hypergeometric.generalizedCoeff_def]
  simp [ascPochhammer_eval_two', Nat.factorial]

private lemma neg_cast_mul_two_eq {K : Type*} [Ring K] (m : ℕ) :
    -((m * 2 : ℕ) : K) = -(2 * (m : K)) := by
  rw [Nat.mul_comm, Nat.cast_mul, Nat.cast_ofNat]

private lemma neg_two_mul_add_two {K : Type*} [CommRing K] (m : K) :
    -(2 * m) + 2 = -2 * (m - 1) := by ring

private lemma neg_two_mul_add_four {K : Type*} [CommRing K] (m : K) :
    -(2 * m) + 4 = -2 * (m - 2) := by ring

private lemma neg_two_mul_add_six {K : Type*} [CommRing K] (m : K) :
    -(2 * m) + 6 = -2 * (m - 3) := by ring

private lemma neg_two_mul_add_odd {K : Type*} [CommRing K] (m c : K) :
    -(2 * m) + c = -(2 * m - c) := by ring

private lemma fin_mk_two {n : ℕ} (h : 2 < n + 3) : (⟨2, h⟩ : Fin (n + 3)) = 2 := rfl

private lemma fin_mk_three {n : ℕ} (h : 3 < n + 4) : (⟨3, h⟩ : Fin (n + 4)) = 3 := rfl

private lemma fin_val_three {n : ℕ} : ((3 : Fin (n + 4)) : ℕ) = 3 := rfl

private lemma pivot_prod_eq_of_rows {K : Type*} [Field K] [CharZero K] {p m n a : ℕ}
    (hp : p < m) (hn : 1 ≤ n) (ha : 1 ≤ a) (x y : Fin p → ℕ)
    (up : (i : Fin p) → (Fin i → ℕ) → Fin (x i) → K)
    (lo : (i : Fin p) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin p → K)
    (hrow : ∀ c : {c : Fin p → ℕ // IsBulletCols n p c}, ∀ i : Fin p,
      (ascPochhammer K (c.1 i)).eval
        ((a + ∑ j : Fin i.1, c.1 ⟨j.1, lt_trans j.2 i.2⟩ : ℕ) : K) *
      (ascPochhammer K (c.1 i)).eval ((m - i.1 : ℕ) : K) *
      (ascPochhammer K (c.1 i)).eval (-((n + i.1 : ℕ) : K)) *
      (∏ j : Fin i.1, ((ascPochhammer K (c.1 i)).eval
        (-(c.1 ⟨j.1, lt_trans j.2 i.2⟩ : K) - ((i.1 - j.1 - 1 : ℕ) : K))) ^ 2) /
      (((c.1 i)! : K) ^ 2 *
        (ascPochhammer K (c.1 i)).eval
          (-((m * n - ∑ j : Fin i.1, c.1 ⟨j.1, lt_trans j.2 i.2⟩ : ℕ) : K)) *
        ∏ j : Fin i.1, ((ascPochhammer K (c.1 i)).eval
          (-(c.1 ⟨j.1, lt_trans j.2 i.2⟩ : K) - ((i.1 - j.1 : ℕ) : K))) ^ 2) =
      Hypergeometric.generalizedCoeff (up i fun j ↦ c.1 ⟨j.1, lt_trans j.2 i.2⟩)
        (lo i fun j ↦ c.1 ⟨j.1, lt_trans j.2 i.2⟩) (z i) (c.1 i)) :
    (rectBatteryCount m n a (p + 1) : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        termMultipleHypergeom n x y up lo z := by
  have hF : (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero _)
  rw [rectBatteryCount_eq_sum_subtype m n a p hp hn ha]
  push_cast
  rw [termMultipleHypergeom_eq_sum_subtype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hs := pivot_summand_eq_prod (K := K) hp hn ha c.2
  calc
    ((a + ∑ j, c.1 j - 1).choose (∑ j, c.1 j) : K) *
        (TauCeti.standardCount (bulletDiagram c.1 c.2) : K) *
        (TauCeti.standardCount (circleDiagram m n c.1 c.2) : K)
      = (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
          (((a + ∑ j, c.1 j - 1).choose (∑ j, c.1 j) : K) *
            (TauCeti.standardCount (bulletDiagram c.1 c.2) : K) *
            (TauCeti.standardCount (circleDiagram m n c.1 c.2) : K) /
            (TauCeti.standardCount (YoungDiagram.rectangle n m) : K)) :=
          (mul_div_cancel₀ _ hF).symm
    _ = _ := by
          congr 1
          rw [hs]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp_rw [sum_filter_lt_eq_fin, prod_filter_lt_eq_fin]
          exact hrow c i

end Helpers

/-! ### 1. Rectangular Battery Shape `[(m^n), a, 5]` -/

section BatteryK5

/-- Upper parameter array for the `k = 5` rectangular battery shape `[(m^n), a, 5]`. -/
def upperK5 {K : Type*} [Ring K] (m n a : ℕ) :
    (i : Fin 4) → (Fin i → ℕ) → Fin (![3, 5, 7, 9] i) → K
  | ⟨0, _⟩, _ => ![(a : K), (m : K), -(n : K)]
  | ⟨1, _⟩, ms =>
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)]
  | ⟨2, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, -(ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)]
  | ⟨3, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K), (m : K) - 3, -(n : K) - 3,
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1,
        -(ms 2 : K), -(ms 2 : K)]
  | ⟨_ + 4, h⟩, _ => absurd h (by omega)

/-- Evaluation of `upperK5` at row `0`. -/
@[simp] theorem upperK5_zero {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 0 → ℕ) :
    upperK5 (K := K) m n a 0 ms = ![(a : K), (m : K), -(n : K)] := by rfl

/-- Evaluation of `upperK5` at row `1`. -/
@[simp] theorem upperK5_one {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 1 → ℕ) :
    upperK5 (K := K) m n a 1 ms =
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)] := by rfl

/-- Evaluation of `upperK5` at row `2`. -/
@[simp] theorem upperK5_two {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 2 → ℕ) :
    upperK5 (K := K) m n a 2 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, -(ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)] := by rfl

/-- Evaluation of `upperK5` at row `3`. -/
@[simp] theorem upperK5_three {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 3 → ℕ) :
    upperK5 (K := K) m n a 3 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K), (m : K) - 3, -(n : K) - 3,
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1,
        -(ms 2 : K), -(ms 2 : K)] := by rfl

/-- Lower parameter array for the `k = 5` rectangular battery shape `[(m^n), a, 5]`. -/
def lowerK5 {K : Type*} [Ring K] (m n : ℕ) :
    (i : Fin 4) → (Fin i → ℕ) → Fin (![2, 4, 6, 8] i) → K
  | ⟨0, _⟩, _ => ![-((m * n : ℕ) : K), 1]
  | ⟨1, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1]
  | ⟨2, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K),
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1, 1]
  | ⟨3, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K),
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, 1]
  | ⟨_ + 4, h⟩, _ => absurd h (by omega)

/-- Evaluation of `lowerK5` at row `0`. -/
@[simp] theorem lowerK5_zero {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 0 → ℕ) :
    lowerK5 (K := K) m n 0 ms = ![-((m * n : ℕ) : K), 1] := by rfl

/-- Evaluation of `lowerK5` at row `1`. -/
@[simp] theorem lowerK5_one {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 1 → ℕ) :
    lowerK5 (K := K) m n 1 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1] := by rfl

/-- Evaluation of `lowerK5` at row `2`. -/
@[simp] theorem lowerK5_two {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 2 → ℕ) :
    lowerK5 (K := K) m n 2 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K),
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1, 1] := by rfl

/-- Evaluation of `lowerK5` at row `3`. -/
@[simp] theorem lowerK5_three {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 3 → ℕ) :
    lowerK5 (K := K) m n 3 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K),
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, 1] := by rfl

/-- **Terminating multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 5]` (`5 ≤ m`, `1 ≤ n`, `1 ≤ a`). -/
theorem rectBatteryCount_k5_term {K : Type*} [Field K] [CharZero K] (m n a : ℕ)
    (hm : 5 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 5 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        termMultipleHypergeom n ![3, 5, 7, 9] ![2, 4, 6, 8]
          (upperK5 m n a) (lowerK5 m n) ![1, 1, 1, 1] := by
  refine pivot_prod_eq_of_rows (by omega) hn ha ![3, 5, 7, 9] ![2, 4, 6, 8]
    (upperK5 m n a) (lowerK5 m n) ![1, 1, 1, 1] fun c i ↦ ?_
  fin_cases i
  (on_goal 1 =>
    dsimp; simp only [Fin.sum_univ_zero, add_zero, Nat.sub_zero, Fin.prod_univ_zero, mul_one,
      upperK5_zero, lowerK5_zero])
  (on_goal 2 =>
    have hc0 : c.1 0 ≤ m * n := (c.2.le 0).trans (Nat.le_mul_of_pos_left n (by omega))
    dsimp; simp only [Fin.sum_univ_one, Fin.prod_univ_one, Fin.val_zero, Fin.zero_eta,
      upperK5_one, lowerK5_one])
  (on_goal 3 =>
    have hc01 : c.1 0 + c.1 1 ≤ m * n := by
      have := c.2.le 0; have := c.2.le 1
      have : 2 * n ≤ m * n := Nat.mul_le_mul_right n (by omega); omega
    dsimp; simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.zero_eta,
      Fin.mk_one, upperK5_two, lowerK5_two])
  (on_goal 4 =>
    have hc012 : c.1 0 + c.1 1 + c.1 2 ≤ m * n := by
      have := c.2.le 0; have := c.2.le 1; have := c.2.le 2
      have : 3 * n ≤ m * n := Nat.mul_le_mul_right n (by omega); omega
    dsimp; simp only [Fin.sum_univ_three, Fin.prod_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.zero_eta, Fin.mk_one, fin_mk_two, upperK5_three, lowerK5_three])
  all_goals
    rw [Hypergeometric.generalizedCoeff_def]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, ascPochhammer_eval_one]
    norm_num
    try rw [Nat.cast_sub (by omega)]
    try rw [Nat.cast_sub (by assumption)]
    push_cast; norm_num; ring_nf

/-- **Generalized multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 5]` (`5 ≤ m`, `1 ≤ n`, `1 ≤ a`). -/
theorem rectBatteryCount_k5_generalized {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (m n a : ℕ) (hm : 5 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 5 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        multipleHypergeom ![3, 5, 7, 9] ![2, 4, 6, 8]
          (upperK5 m n a) (lowerK5 m n) ![1, 1, 1, 1] := by
  have h := multipleHypergeom_eq_termMultipleHypergeom (K := K) (M := n)
    ![3, 5, 7, 9] ![2, 4, 6, 8] (upperK5 m n a) (lowerK5 m n) ![1, 1, 1, 1]
    (i₀ := (2 : Fin 3)) (by simp)
  rw [h]
  exact rectBatteryCount_k5_term m n a hm hn ha

private lemma termMultipleHypergeom_four_eq {K : Type*} [Field K] (M : ℕ) (x y : Fin 4 → ℕ)
    (a : (i : Fin 4) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin 4) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin 4 → K) :
    termMultipleHypergeom M x y a b z =
      ∑ m₀ ∈ range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          ∑ m₁ ∈ range (m₀ + 1),
            Hypergeometric.generalizedCoeff (a 1 ![m₀]) (b 1 ![m₀]) (z 1) m₁ *
              ∑ m₂ ∈ range (m₁ + 1),
                Hypergeometric.generalizedCoeff (a 2 ![m₀, m₁]) (b 2 ![m₀, m₁]) (z 2) m₂ *
                  ∑ m₃ ∈ range (m₂ + 1),
                    Hypergeometric.generalizedCoeff
                      (a 3 ![m₀, m₁, m₂]) (b 3 ![m₀, m₁, m₂]) (z 3) m₃ := by
  refine (termMultipleHypergeom_succ M x y a b z).trans ?_
  refine Finset.sum_congr rfl fun m₀ _ ↦ congrArg _ ?_
  refine (termMultipleHypergeom_succ m₀ (Fin.tail x) (Fin.tail y) _ _ (Fin.tail z)).trans ?_
  refine Finset.sum_congr rfl fun m₁ _ ↦ congrArg _ ?_
  refine (termMultipleHypergeom_succ m₁ (Fin.tail (Fin.tail x)) (Fin.tail (Fin.tail y))
    _ _ (Fin.tail (Fin.tail z))).trans ?_
  refine Finset.sum_congr rfl fun m₂ _ ↦ congrArg _ ?_
  refine (termMultipleHypergeom_succ m₂ (Fin.tail (Fin.tail (Fin.tail x)))
    (Fin.tail (Fin.tail (Fin.tail y))) _ _ (Fin.tail (Fin.tail (Fin.tail z)))).trans ?_
  refine Finset.sum_congr rfl fun m₃ _ ↦ ?_
  refine (congrArg (_ * ·) (termMultipleHypergeom_zero m₃ _ _ _ _ _)).trans ?_
  rw [mul_one]
  rfl

private noncomputable def k5Lvl3Sum {K : Type*} [Field K] (m a t v w : ℕ) : K :=
  ∑ r ∈ range (w + 1),
    Hypergeometric.generalizedCoeff (upperK5 m 2 a 3 ![t, v, w]) (lowerK5 m 2 3 ![t, v, w]) 1 r

private noncomputable def k5Lvl2Sum {K : Type*} [Field K] (m a t v : ℕ) : K :=
  ∑ w ∈ range (v + 1),
    Hypergeometric.generalizedCoeff (upperK5 m 2 a 2 ![t, v]) (lowerK5 m 2 2 ![t, v]) 1 w *
      k5Lvl3Sum m a t v w

private noncomputable def k5Lvl1Sum {K : Type*} [Field K] (m a t : ℕ) : K :=
  ∑ v ∈ range (t + 1),
    Hypergeometric.generalizedCoeff (upperK5 m 2 a 1 ![t]) (lowerK5 m 2 1 ![t]) 1 v *
      k5Lvl2Sum m a t v

private lemma k5Lvl3Sum_zero {K : Type*} [Field K] (m a t v : ℕ) :
    k5Lvl3Sum (K := K) m a t v 0 = 1 := by simp [k5Lvl3Sum]

private lemma k5Lvl3Sum_111 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl3Sum (K := K) m a 1 1 1 =
      (5 * (a : K) * (m : K) - 15 * (a : K) + 47 * (m : K) - 93) / (16 * (2 * (m : K) - 3)) := by
  rw [k5Lvl3Sum, Finset.sum_range_succ, Finset.sum_range_one]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    upperK5_three, lowerK5_three, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Nat.cast_one, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_odd]
  have hd3 : (m : K) * 2 - 3 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 3 ≠ 0)
  field

private lemma k5Lvl3Sum_211 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl3Sum (K := K) m a 2 1 1 =
      (8 * (a : K) * (m : K) - 24 * (a : K) + 77 * (m : K) - 186) / (45 * ((m : K) - 2)) := by
  rw [k5Lvl3Sum, Finset.sum_range_succ, Finset.sum_range_one]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    upperK5_three, lowerK5_three, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val, Nat.cast_one, Nat.cast_ofNat, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_four]
  have hdm2 : (m : K) - 2 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 2 ≠ 0)
  field

private lemma k5Lvl3Sum_221 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl3Sum (K := K) m a 2 2 1 =
      (9 * (a : K) * (m : K) - 27 * (a : K) + 85 * (m : K) - 235) / (20 * (2 * (m : K) - 5)) := by
  rw [k5Lvl3Sum, Finset.sum_range_succ, Finset.sum_range_one]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    upperK5_three, lowerK5_three, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val, Nat.cast_one, Nat.cast_ofNat, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_odd]
  have hd5 : (m : K) * 2 - 5 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 5 ≠ 0)
  field

private lemma k5Lvl3Sum_222 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl3Sum (K := K) m a 2 2 2 =
      ((a : K) ^ 2 * (m : K) - 2 * (a : K) ^ 2 + 45 * (a : K) * (m : K) -
        138 * (a : K) + 314 * (m : K) - 1036) / (40 * (2 * (m : K) - 7)) := by
  rw [k5Lvl3Sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    generalizedCoeff_two_eval, upperK5_three, lowerK5_three, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
    Nat.cast_ofNat, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_six, neg_two_mul_add_odd]
  have hdm3 : (m : K) - 3 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 3 ≠ 0)
  have hd7 : (m : K) * 2 - 7 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 7 ≠ 0)
  field

private lemma k5Lvl2Sum_zero {K : Type*} [Field K] (m a t : ℕ) :
    k5Lvl2Sum (K := K) m a t 0 = 1 := by simp [k5Lvl2Sum, k5Lvl3Sum_zero]

private lemma k5Lvl2Sum_11 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl2Sum (K := K) m a 1 1 =
      (5 * (a : K) ^ 2 * (m : K) ^ 2 - 25 * (a : K) ^ 2 * (m : K) + 30 * (a : K) ^ 2 +
        57 * (a : K) * (m : K) ^ 2 - 237 * (a : K) * (m : K) + 246 * (a : K) +
        238 * (m : K) ^ 2 - 734 * (m : K) + 588) /
      (72 * ((m : K) - 1) * (2 * (m : K) - 3)) := by
  rw [k5Lvl2Sum, Finset.sum_range_succ, Finset.sum_range_one, k5Lvl3Sum_zero,
    k5Lvl3Sum_111 hm a]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    upperK5_two, lowerK5_two, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Nat.cast_one, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_two]
  have hdm1 : (m : K) - 1 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 1 ≠ 0)
  have hd3 : 2 * (m : K) - 3 ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) - 3 ≠ 0)
  field_simp; ring

private lemma k5Lvl2Sum_21 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl2Sum (K := K) m a 2 1 =
      (8 * (a : K) ^ 2 * (m : K) - 24 * (a : K) ^ 2 + 101 * (a : K) * (m : K) -
        258 * (a : K) + 391 * (m : K) - 798) / (80 * (2 * (m : K) - 3)) := by
  rw [k5Lvl2Sum, Finset.sum_range_succ, Finset.sum_range_one, k5Lvl3Sum_zero,
    k5Lvl3Sum_211 hm a]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    upperK5_two, lowerK5_two, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val, Nat.cast_one, Nat.cast_ofNat, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_odd]
  have hdm2 : (m : K) - 2 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 2 ≠ 0)
  have hd3 : (m : K) * 2 - 3 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 3 ≠ 0)
  field

private lemma k5Lvl2Sum_22 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl2Sum (K := K) m a 2 2 =
      ((a : K) ^ 4 * (m : K) ^ 2 - 3 * (a : K) ^ 4 * (m : K) + 2 * (a : K) ^ 4 +
        54 * (a : K) ^ 3 * (m : K) ^ 2 - 210 * (a : K) ^ 3 * (m : K) + 156 * (a : K) ^ 3 +
        1171 * (a : K) ^ 2 * (m : K) ^ 2 - 5865 * (a : K) ^ 2 * (m : K) + 6854 * (a : K) ^ 2 +
        9534 * (a : K) * (m : K) ^ 2 - 52602 * (a : K) * (m : K) + 69708 * (a : K) +
        26440 * (m : K) ^ 2 - 152280 * (m : K) + 212240) /
      (960 * (2 * (m : K) - 7) * (2 * (m : K) - 5)) := by
  rw [k5Lvl2Sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    k5Lvl3Sum_zero, k5Lvl3Sum_221 hm a, k5Lvl3Sum_222 hm a]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    generalizedCoeff_two_eval, upperK5_two, lowerK5_two, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
    Nat.cast_ofNat, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_four, neg_two_mul_add_odd]
  have hdm2 : (m : K) - 2 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 2 ≠ 0)
  have hd5 : (m : K) * 2 - 5 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 5 ≠ 0)
  have hd7 : (m : K) * 2 - 7 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 7 ≠ 0)
  field

private lemma k5Lvl1Sum_zero {K : Type*} [Field K] (m a : ℕ) :
    k5Lvl1Sum (K := K) m a 0 = 1 := by simp [k5Lvl1Sum, k5Lvl2Sum_zero]

private lemma k5Lvl1Sum_1 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl1Sum (K := K) m a 1 =
      (5 * (a : K) ^ 3 * (m : K) ^ 2 - 25 * (a : K) ^ 3 * (m : K) + 30 * (a : K) ^ 3 +
        62 * (a : K) ^ 2 * (m : K) ^ 2 - 262 * (a : K) ^ 2 * (m : K) + 276 * (a : K) ^ 2 +
        295 * (a : K) * (m : K) ^ 2 - 971 * (a : K) * (m : K) + 834 * (a : K) +
        622 * (m : K) ^ 2 - 1502 * (m : K) + 876) /
      (96 * (2 * (m : K) - 3) * (2 * (m : K) - 1)) := by
  rw [k5Lvl1Sum, Finset.sum_range_succ, Finset.sum_range_one, k5Lvl2Sum_zero,
    k5Lvl2Sum_11 hm a]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    upperK5_one, lowerK5_one, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_one, mul_one, add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_odd]
  have hdm1 : (m : K) - 1 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 1 ≠ 0)
  have hd1 : (m : K) * 2 - 1 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 1 ≠ 0)
  have hd3 : (m : K) * 2 - 3 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 3 ≠ 0)
  field

private lemma k5Lvl1Sum_2 {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 5 ≤ m) (a : ℕ) :
    k5Lvl1Sum (K := K) m a 2 =
      ((a : K) ^ 6 * (m : K) ^ 3 - 3 * (a : K) ^ 6 * (m : K) ^ 2 + 2 * (a : K) ^ 6 * (m : K) +
        59 * (a : K) ^ 5 * (m : K) ^ 3 - 225 * (a : K) ^ 5 * (m : K) ^ 2 +
          166 * (a : K) ^ 5 * (m : K) +
        1447 * (a : K) ^ 4 * (m : K) ^ 3 - 6933 * (a : K) ^ 4 * (m : K) ^ 2 +
          7646 * (a : K) ^ 4 * (m : K) +
        18785 * (a : K) ^ 3 * (m : K) ^ 3 - 110835 * (a : K) ^ 3 * (m : K) ^ 2 +
          187090 * (a : K) ^ 3 * (m : K) - 80640 * (a : K) ^ 3 +
        126064 * (a : K) ^ 2 * (m : K) ^ 3 - 837552 * (a : K) ^ 2 * (m : K) ^ 2 +
          1700048 * (a : K) ^ 2 * (m : K) - 1028160 * (a : K) ^ 2 +
        417116 * (a : K) * (m : K) ^ 3 - 2947860 * (a : K) * (m : K) ^ 2 +
          6499384 * (a : K) * (m : K) - 4415040 * (a : K) +
        551088 * (m : K) ^ 3 - 4019472 * (m : K) ^ 2 + 9213984 * (m : K) - 6572160) /
      (11520 * (2 * (m : K) - 7) * (2 * (m : K) - 5) * (2 * (m : K) - 3)) := by
  rw [k5Lvl1Sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    k5Lvl2Sum_zero, k5Lvl2Sum_21 hm a, k5Lvl2Sum_22 hm a]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    generalizedCoeff_two_eval, upperK5_one, lowerK5_one, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_ofNat, mul_one,
    add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_two, neg_two_mul_add_odd]
  have hdm1 : (m : K) - 1 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 1 ≠ 0)
  have hd3 : 2 * (m : K) - 3 ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) - 3 ≠ 0)
  have hd5 : 2 * (m : K) - 5 ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) - 5 ≠ 0)
  have hd7 : 2 * (m : K) - 7 ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) - 7 ≠ 0)
  field_simp; ring

/-- **Explicit closed formula for `[(m^2), a, 5]`**: for `5 ≤ m` and `1 ≤ a`, expresses the SYT
count as `f^{(m^2)}` times an explicit rational function of `m` and `a`. -/
theorem rectBatteryCount_k5_n2 {K : Type*} [Field K] [CharZero K] (m a : ℕ)
    (hm : 5 ≤ m) (ha : 1 ≤ a) :
    (rectBatteryCount m 2 a 5 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle 2 m) : K) *
        (((a : K) + 1) * ((a : K) + 2) * ((a : K) + 3) * ((a : K) + 4) *
          ((a : K) ^ 4 * (m : K) * ((m : K) - 1) * ((m : K) + 1) * ((m : K) - 2) +
            2 * (a : K) ^ 3 * (m : K) * ((m : K) + 1) * ((m : K) - 1) * (25 * (m : K) - 74) +
            (a : K) ^ 2 * ((m : K) + 1) * (m : K) * ((m : K) - 2) * (971 * (m : K) - 3131) +
            2 * (a : K) * ((m : K) + 1) *
              (4361 * (m : K) ^ 3 - 29979 * (m : K) ^ 2 + 63418 * (m : K) - 40320) +
            1920 * (2 * (m : K) - 1) * (2 * (m : K) - 3) *
              (2 * (m : K) - 5) * (2 * (m : K) - 7)) /
          (46080 * (2 * (m : K) - 1) * (2 * (m : K) - 3) *
            (2 * (m : K) - 5) * (2 * (m : K) - 7))) := by
  rw [rectBatteryCount_k5_term m 2 a hm (by decide) ha]
  congr 1
  rw [termMultipleHypergeom_four_eq]
  change (∑ m₀ ∈ range 3,
      Hypergeometric.generalizedCoeff (upperK5 (K := K) m 2 a 0 Fin.elim0)
        (lowerK5 (K := K) m 2 0 Fin.elim0) 1 m₀ * k5Lvl1Sum m a m₀) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    k5Lvl1Sum_zero, k5Lvl1Sum_1 hm a, k5Lvl1Sum_2 hm a]; dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    generalizedCoeff_two_eval, upperK5_zero, lowerK5_zero, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_ofNat, mul_one,
    add_assoc]
  norm_num only
  rw [neg_cast_mul_two_eq, neg_two_mul_add_odd]
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (m : K) * 2 - 1 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 1 ≠ 0)
  have hd3 : (m : K) * 2 - 3 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 3 ≠ 0)
  have hd5 : (m : K) * 2 - 5 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 5 ≠ 0)
  have hd7 : (m : K) * 2 - 7 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 7 ≠ 0)
  field

end BatteryK5

/-! ### 2. Rectangular Battery Shape `[(m^n), a, 6]` -/

section BatteryK6

/-- Repaired upper parameter array for the `k = 6` rectangular battery shape `[(m^n), a, 6]`
(with `-t - 1` in the fifth entry of row `2`). -/
def upperK6 {K : Type*} [Ring K] (m n a : ℕ) :
    (i : Fin 5) → (Fin i → ℕ) → Fin (![3, 5, 7, 9, 11] i) → K
  | ⟨0, _⟩, _ => ![(a : K), (m : K), -(n : K)]
  | ⟨1, _⟩, ms =>
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)]
  | ⟨2, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, -(ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)]
  | ⟨3, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K), (m : K) - 3, -(n : K) - 3,
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1,
        -(ms 2 : K), -(ms 2 : K)]
  | ⟨4, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K) + (ms 3 : K), (m : K) - 4, -(n : K) - 4,
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, -(ms 3 : K), -(ms 3 : K)]
  | ⟨_ + 5, h⟩, _ => absurd h (by omega)

/-- Evaluation of `upperK6` at row `0`. -/
@[simp] theorem upperK6_zero {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 0 → ℕ) :
    upperK6 (K := K) m n a 0 ms = ![(a : K), (m : K), -(n : K)] := by rfl

/-- Evaluation of `upperK6` at row `1`. -/
@[simp] theorem upperK6_one {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 1 → ℕ) :
    upperK6 (K := K) m n a 1 ms =
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)] := by rfl

/-- Evaluation of `upperK6` at row `2`. -/
@[simp] theorem upperK6_two {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 2 → ℕ) :
    upperK6 (K := K) m n a 2 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, -(ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)] := by rfl

/-- Evaluation of `upperK6` at row `3`. -/
@[simp] theorem upperK6_three {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 3 → ℕ) :
    upperK6 (K := K) m n a 3 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K), (m : K) - 3, -(n : K) - 3,
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1,
        -(ms 2 : K), -(ms 2 : K)] := by rfl

/-- Evaluation of `upperK6` at row `4`. -/
@[simp] theorem upperK6_four {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 4 → ℕ) :
    upperK6 (K := K) m n a 4 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K) + (ms 3 : K), (m : K) - 4, -(n : K) - 4,
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, -(ms 3 : K), -(ms 3 : K)] := by rfl

/-- Literal printed upper parameter array for `[(m^n), a, 6]` with the erroneous `t - 1` in the
fifth entry of row `2`. -/
def upperK6Printed {K : Type*} [Ring K] (m n a : ℕ) :
    (i : Fin 5) → (Fin i → ℕ) → Fin (![3, 5, 7, 9, 11] i) → K
  | ⟨0, _⟩, _ => ![(a : K), (m : K), -(n : K)]
  | ⟨1, _⟩, ms =>
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)]
  | ⟨2, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, (ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)]
  | ⟨3, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K), (m : K) - 3, -(n : K) - 3,
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1,
        -(ms 2 : K), -(ms 2 : K)]
  | ⟨4, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K) + (ms 3 : K), (m : K) - 4, -(n : K) - 4,
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, -(ms 3 : K), -(ms 3 : K)]
  | ⟨_ + 5, h⟩, _ => absurd h (by omega)

/-- Evaluation of `upperK6Printed` at row `0`. -/
@[simp] theorem upperK6Printed_zero {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 0 → ℕ) :
    upperK6Printed (K := K) m n a 0 ms = ![(a : K), (m : K), -(n : K)] := by rfl

/-- Evaluation of `upperK6Printed` at row `1`. -/
@[simp] theorem upperK6Printed_one {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 1 → ℕ) :
    upperK6Printed (K := K) m n a 1 ms =
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)] := by rfl

/-- Evaluation of `upperK6Printed` at row `2`. -/
@[simp] theorem upperK6Printed_two {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 2 → ℕ) :
    upperK6Printed (K := K) m n a 2 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, (ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)] := by rfl

/-- Evaluation of `upperK6Printed` at row `3`. -/
@[simp] theorem upperK6Printed_three {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 3 → ℕ) :
    upperK6Printed (K := K) m n a 3 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K), (m : K) - 3, -(n : K) - 3,
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1,
        -(ms 2 : K), -(ms 2 : K)] := by rfl

/-- Evaluation of `upperK6Printed` at row `4`. -/
@[simp] theorem upperK6Printed_four {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 4 → ℕ) :
    upperK6Printed (K := K) m n a 4 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K) + (ms 3 : K), (m : K) - 4, -(n : K) - 4,
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, -(ms 3 : K), -(ms 3 : K)] := by rfl

/-- Lower parameter array for the `k = 6` rectangular battery shape `[(m^n), a, 6]`. -/
def lowerK6 {K : Type*} [Ring K] (m n : ℕ) :
    (i : Fin 5) → (Fin i → ℕ) → Fin (![2, 4, 6, 8, 10] i) → K
  | ⟨0, _⟩, _ => ![-((m * n : ℕ) : K), 1]
  | ⟨1, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1]
  | ⟨2, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K),
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1, 1]
  | ⟨3, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K),
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, 1]
  | ⟨4, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K) + (ms 3 : K),
        -(ms 0 : K) - 4, -(ms 0 : K) - 4, -(ms 1 : K) - 3, -(ms 1 : K) - 3,
        -(ms 2 : K) - 2, -(ms 2 : K) - 2, -(ms 3 : K) - 1, -(ms 3 : K) - 1, 1]
  | ⟨_ + 5, h⟩, _ => absurd h (by omega)

/-- Evaluation of `lowerK6` at row `0`. -/
@[simp] theorem lowerK6_zero {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 0 → ℕ) :
    lowerK6 (K := K) m n 0 ms = ![-((m * n : ℕ) : K), 1] := by rfl

/-- Evaluation of `lowerK6` at row `1`. -/
@[simp] theorem lowerK6_one {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 1 → ℕ) :
    lowerK6 (K := K) m n 1 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1] := by rfl

/-- Evaluation of `lowerK6` at row `2`. -/
@[simp] theorem lowerK6_two {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 2 → ℕ) :
    lowerK6 (K := K) m n 2 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K),
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1, 1] := by rfl

/-- Evaluation of `lowerK6` at row `3`. -/
@[simp] theorem lowerK6_three {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 3 → ℕ) :
    lowerK6 (K := K) m n 3 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K),
        -(ms 0 : K) - 3, -(ms 0 : K) - 3, -(ms 1 : K) - 2, -(ms 1 : K) - 2,
        -(ms 2 : K) - 1, -(ms 2 : K) - 1, 1] := by rfl

/-- Evaluation of `lowerK6` at row `4`. -/
@[simp] theorem lowerK6_four {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 4 → ℕ) :
    lowerK6 (K := K) m n 4 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K) + (ms 2 : K) + (ms 3 : K),
        -(ms 0 : K) - 4, -(ms 0 : K) - 4, -(ms 1 : K) - 3, -(ms 1 : K) - 3,
        -(ms 2 : K) - 2, -(ms 2 : K) - 2, -(ms 3 : K) - 1, -(ms 3 : K) - 1, 1] := by rfl

/-- **Terminating multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 6]` (`6 ≤ m`, `1 ≤ n`, `1 ≤ a`), using the repaired upper
parameter array `upperK6`. -/
theorem rectBatteryCount_k6_term {K : Type*} [Field K] [CharZero K] (m n a : ℕ)
    (hm : 6 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 6 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        termMultipleHypergeom n ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
          (upperK6 m n a) (lowerK6 m n) ![1, 1, 1, 1, 1] := by
  refine pivot_prod_eq_of_rows (by omega) hn ha ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
    (upperK6 m n a) (lowerK6 m n) ![1, 1, 1, 1, 1] fun c i ↦ ?_
  fin_cases i
  (on_goal 1 =>
    dsimp; simp only [Fin.sum_univ_zero, add_zero, Nat.sub_zero, Fin.prod_univ_zero, mul_one,
      upperK6_zero, lowerK6_zero])
  (on_goal 2 =>
    have hc0 : c.1 0 ≤ m * n := (c.2.le 0).trans (Nat.le_mul_of_pos_left n (by omega))
    dsimp; simp only [Fin.sum_univ_one, Fin.prod_univ_one, Fin.val_zero, Fin.zero_eta,
      upperK6_one, lowerK6_one])
  (on_goal 3 =>
    have hc01 : c.1 0 + c.1 1 ≤ m * n := by
      have := c.2.le 0; have := c.2.le 1
      have : 2 * n ≤ m * n := Nat.mul_le_mul_right n (by omega); omega
    dsimp; simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Fin.zero_eta,
      Fin.mk_one, upperK6_two, lowerK6_two])
  (on_goal 4 =>
    have hc012 : c.1 0 + c.1 1 + c.1 2 ≤ m * n := by
      have := c.2.le 0; have := c.2.le 1; have := c.2.le 2
      have : 3 * n ≤ m * n := Nat.mul_le_mul_right n (by omega); omega
    dsimp; simp only [Fin.sum_univ_three, Fin.prod_univ_three, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.zero_eta, Fin.mk_one, fin_mk_two, upperK6_three, lowerK6_three])
  (on_goal 5 =>
    have hc0123 : c.1 0 + c.1 1 + c.1 2 + c.1 3 ≤ m * n := by
      have := c.2.le 0; have := c.2.le 1; have := c.2.le 2; have := c.2.le 3
      have : 4 * n ≤ m * n := Nat.mul_le_mul_right n (by omega); omega
    dsimp; simp only [Fin.sum_univ_four, Fin.prod_univ_four, Fin.val_zero, Fin.val_one,
      Fin.val_two, fin_val_three, Fin.zero_eta, Fin.mk_one, fin_mk_two, fin_mk_three,
      upperK6_four, lowerK6_four])
  all_goals
    rw [Hypergeometric.generalizedCoeff_def]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, ascPochhammer_eval_one]
    norm_num
    try rw [Nat.cast_sub (by omega)]
    try rw [Nat.cast_sub (by assumption)]
    push_cast; norm_num; ring_nf

/-- **Generalized multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 6]` (`6 ≤ m`, `1 ≤ n`, `1 ≤ a`), using the repaired upper
parameter array `upperK6`. -/
theorem rectBatteryCount_k6_generalized {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (m n a : ℕ) (hm : 6 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 6 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        multipleHypergeom ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10]
          (upperK6 m n a) (lowerK6 m n) ![1, 1, 1, 1, 1] := by
  have h := multipleHypergeom_eq_termMultipleHypergeom (K := K) (M := n)
    ![3, 5, 7, 9, 11] ![2, 4, 6, 8, 10] (upperK6 m n a) (lowerK6 m n) ![1, 1, 1, 1, 1]
    (i₀ := (2 : Fin 3)) (by simp)
  rw [h]
  exact rectBatteryCount_k6_term m n a hm hn ha

end BatteryK6

end Papers.arxiv_2206_11901
