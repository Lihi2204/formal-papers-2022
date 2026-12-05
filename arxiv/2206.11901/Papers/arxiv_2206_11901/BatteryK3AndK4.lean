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
# Rectangular Battery Shapes for k = 3 and k = 4

Formalizes the multiple hypergeometric enumeration theorems and small-height explicit rational
formulas for rectangular battery shapes `[(m^n), a, 3]` and `[(m^n), a, 4]` from Section 5 of
Amir Shoan, *Enumeration of Tableaux of Unusual Shapes* (`arXiv:2206.11901`), under standard Lean
axioms:

1. **The `k = 3` rectangular battery shape `[(m^n), a, 3]`** (`3 ≤ m`, `1 ≤ n`, `1 ≤ a`):
   `upperK3`, `lowerK3`, `rectBatteryCount_k3_term`, `rectBatteryCount_k3_generalized`, and the
   explicit height-`2` and height-`3` formulas `rectBatteryCount_k3_n2` and
   `rectBatteryCount_k3_n3`.
2. **The `k = 4` rectangular battery shape `[(m^n), a, 4]`** (`4 ≤ m`, `1 ≤ n`, `1 ≤ a`):
   `upperK4`, `lowerK4`, `rectBatteryCount_k4_term`, `rectBatteryCount_k4_generalized`, and the
   explicit height-`2` formula `rectBatteryCount_k4_n2`.

## Main declarations

- `upperK3`, `lowerK3`, `upperK3_zero`, `upperK3_one`, `lowerK3_zero`, `lowerK3_one`.
- `rectBatteryCount_k3_term`, `rectBatteryCount_k3_generalized`, `rectBatteryCount_k3_n2`,
  `rectBatteryCount_k3_n3`.
- `upperK4`, `lowerK4`, `upperK4_zero`, `upperK4_one`, `upperK4_two`, `lowerK4_zero`,
  `lowerK4_one`, `lowerK4_two`.
- `rectBatteryCount_k4_term`, `rectBatteryCount_k4_generalized`, `rectBatteryCount_k4_n2`.

## Source correspondence

- `main.tex:1927-1938` (Section 5, Theorem 5.5, `k = 3`) and `main.tex:1942-2126` (proof):
  `upperK3`, `lowerK3`, `rectBatteryCount_k3_term`, `rectBatteryCount_k3_generalized`.
- `main.tex:2131-2136` (Section 5.1, Case 1): `rectBatteryCount_k3_n2`.
- `main.tex:2138-2161` (Section 5.1, Case 2): `rectBatteryCount_k3_n3`.
- `main.tex:2165-2198` (Theorem 5.6, `k = 4`) and `main.tex:2200-2496` (proof):
  `upperK4`, `lowerK4`, `rectBatteryCount_k4_term`, `rectBatteryCount_k4_generalized`.
- `main.tex:2522-2539` (Example 5.8, `[(m^2), a, 4]`): `rectBatteryCount_k4_n2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_11901

open Finset Nat

/-! ### Shared Pochhammer and Hypergeometric Expansion Helpers -/

section Helpers

private lemma ascPochhammer_eval_two' {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 2).eval x = x * (x + 1) := by
  simp [ascPochhammer_succ_eval]

private lemma ascPochhammer_eval_three' {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 3).eval x = x * (x + 1) * (x + 2) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_two']
  push_cast
  ring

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

private lemma generalizedCoeff_three_eval {K : Type*} [Field K] {p q : ℕ}
    (a : Fin p → K) (b : Fin q → K) :
    Hypergeometric.generalizedCoeff a b 1 3 =
      (∏ i, a i * (a i + 1) * (a i + 2)) / (6 * ∏ j, b j * (b j + 1) * (b j + 2)) := by
  rw [Hypergeometric.generalizedCoeff_def]
  have hfac : ((3 : ℕ)! : K) = 6 := by norm_num [Nat.factorial]
  simp [ascPochhammer_eval_three', hfac]

private lemma sum_range_two_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ range 2, f k = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]

private lemma sum_range_three_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ range 3, f k = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ, sum_range_two_eq]

private lemma sum_range_four_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ range 4, f k = f 0 + f 1 + f 2 + f 3 := by
  rw [Finset.sum_range_succ, sum_range_three_eq]

private lemma termMultipleHypergeom_two_eq {K : Type*} [Field K] (M : ℕ) (x y : Fin 2 → ℕ)
    (a : (i : Fin 2) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin 2) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin 2 → K) :
    termMultipleHypergeom M x y a b z =
      ∑ m₀ ∈ range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          ∑ m₁ ∈ range (m₀ + 1),
            Hypergeometric.generalizedCoeff
              (a 1 (Fin.cons m₀ Fin.elim0)) (b 1 (Fin.cons m₀ Fin.elim0)) (z 1) m₁ := by
  rw [termMultipleHypergeom_succ]
  refine Finset.sum_congr rfl fun m₀ _ ↦ congrArg _ ?_
  refine (termMultipleHypergeom_succ m₀ (Fin.tail x) (Fin.tail y)
    (fun j ms ↦ a j.succ (Fin.cons m₀ ms)) (fun j ms ↦ b j.succ (Fin.cons m₀ ms))
    (Fin.tail z)).trans ?_
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  exact (congrArg (_ * ·) (termMultipleHypergeom_zero m₁ _ _ _ _ _)).trans (by rw [mul_one]; rfl)

private lemma termMultipleHypergeom_three_eq {K : Type*} [Field K] (M : ℕ) (x y : Fin 3 → ℕ)
    (a : (i : Fin 3) → (Fin i → ℕ) → Fin (x i) → K)
    (b : (i : Fin 3) → (Fin i → ℕ) → Fin (y i) → K) (z : Fin 3 → K) :
    termMultipleHypergeom M x y a b z =
      ∑ m₀ ∈ range (M + 1),
        Hypergeometric.generalizedCoeff (a 0 Fin.elim0) (b 0 Fin.elim0) (z 0) m₀ *
          ∑ m₁ ∈ range (m₀ + 1),
            Hypergeometric.generalizedCoeff
              (a 1 (Fin.cons m₀ Fin.elim0)) (b 1 (Fin.cons m₀ Fin.elim0)) (z 1) m₁ *
              ∑ m₂ ∈ range (m₁ + 1),
                Hypergeometric.generalizedCoeff
                  (a 2 (Fin.cons m₀ (Fin.cons m₁ Fin.elim0)))
                  (b 2 (Fin.cons m₀ (Fin.cons m₁ Fin.elim0))) (z 2) m₂ := by
  rw [termMultipleHypergeom_succ]
  refine Finset.sum_congr rfl fun m₀ _ ↦ congrArg _ ?_
  refine (termMultipleHypergeom_two_eq m₀ (Fin.tail x) (Fin.tail y)
    (fun j ms ↦ a j.succ (Fin.cons m₀ ms)) (fun j ms ↦ b j.succ (Fin.cons m₀ ms))
    (Fin.tail z)).trans ?_
  rfl

private lemma two_mul_factors_ne_zero {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 3 ≤ m) :
    (m : K) ≠ 0 ∧ -(m : K) + 1 ≠ 0 ∧ -((m : K) * 2) + 1 ≠ 0 ∧ -((m : K) * 2) + 3 ≠ 0 ∧
      (m : K) * 2 - 1 ≠ 0 ∧ (m : K) * 2 - 3 ≠ 0 :=
  ⟨by exact_mod_cast (by omega : (m : ℤ) ≠ 0),
   by exact_mod_cast (by omega : -(m : ℤ) + 1 ≠ 0),
   by exact_mod_cast (by omega : -((m : ℤ) * 2) + 1 ≠ 0),
   by exact_mod_cast (by omega : -((m : ℤ) * 2) + 3 ≠ 0),
   by exact_mod_cast (by omega : (m : ℤ) * 2 - 1 ≠ 0),
   by exact_mod_cast (by omega : (m : ℤ) * 2 - 3 ≠ 0)⟩

end Helpers

/-! ### 1. Rectangular Battery Shape `[(m^n), a, 3]` -/

section BatteryK3

/-- Upper parameter array for the `k = 3` rectangular battery shape `[(m^n), a, 3]`. -/
def upperK3 {K : Type*} [Ring K] (m n a : ℕ) :
    (i : Fin 2) → (Fin i → ℕ) → Fin (![3, 5] i) → K
  | ⟨0, _⟩, _ => ![(a : K), (m : K), -(n : K)]
  | ⟨1, _⟩, ms =>
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)]
  | ⟨_ + 2, h⟩, _ => absurd h (by omega)

/-- Evaluation of `upperK3` at row `0`. -/
@[simp]
theorem upperK3_zero {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 0 → ℕ) :
    upperK3 (K := K) m n a 0 ms = ![(a : K), (m : K), -(n : K)] := by
  rfl

/-- Evaluation of `upperK3` at row `1`. -/
@[simp]
theorem upperK3_one {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 1 → ℕ) :
    upperK3 (K := K) m n a 1 ms =
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)] := by
  rfl

/-- Lower parameter array for the `k = 3` rectangular battery shape `[(m^n), a, 3]`. -/
def lowerK3 {K : Type*} [Ring K] (m n : ℕ) :
    (i : Fin 2) → (Fin i → ℕ) → Fin (![2, 4] i) → K
  | ⟨0, _⟩, _ => ![-((m * n : ℕ) : K), 1]
  | ⟨1, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1]
  | ⟨_ + 2, h⟩, _ => absurd h (by omega)

/-- Evaluation of `lowerK3` at row `0`. -/
@[simp]
theorem lowerK3_zero {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 0 → ℕ) :
    lowerK3 (K := K) m n 0 ms = ![-((m * n : ℕ) : K), 1] := by
  rfl

/-- Evaluation of `lowerK3` at row `1`. -/
@[simp]
theorem lowerK3_one {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 1 → ℕ) :
    lowerK3 (K := K) m n 1 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1] := by
  rfl

/-- **Terminating multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 3]` (`3 ≤ m`, `1 ≤ n`, `1 ≤ a`). -/
theorem rectBatteryCount_k3_term {K : Type*} [Field K] [CharZero K] (m n a : ℕ)
    (hm : 3 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 3 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        termMultipleHypergeom n ![3, 5] ![2, 4] (upperK3 m n a) (lowerK3 m n) ![1, 1] := by
  have hp : 2 < m := by omega
  have hF : (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero _)
  rw [rectBatteryCount_eq_sum_subtype m n a 2 hp hn ha]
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
          fin_cases i
          · dsimp
            simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, add_zero, Nat.sub_zero, mul_one,
              upperK3_zero, lowerK3_zero]
            rw [Hypergeometric.generalizedCoeff_def]
            simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, ascPochhammer_eval_one]
            ring
          · have hc0 : c.1 0 ≤ m * n :=
              (c.2.le 0).trans (Nat.le_mul_of_pos_left n (by omega))
            dsimp
            simp only [Fin.sum_univ_one, Fin.prod_univ_one, upperK3_one, lowerK3_one,
              Fin.val_zero, Fin.zero_eta]
            rw [Hypergeometric.generalizedCoeff_def]
            simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, ascPochhammer_eval_one]
            have h1 : ((a + c.1 0 : ℕ) : K) = (a : K) + (c.1 0 : K) := by push_cast; ring
            have h2 : ((m - 1 : ℕ) : K) = (m : K) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have h3 : -((n + 1 : ℕ) : K) = -(n : K) - 1 := by push_cast; ring
            have h4 : -((m * n - c.1 0 : ℕ) : K) = -((m * n : ℕ) : K) + (c.1 0 : K) := by
              rw [Nat.cast_sub hc0]; ring
            have h5 : -(c.1 0 : K) - ((1 - 0 - 1 : ℕ) : K) = -(c.1 0 : K) := by norm_num
            have h6 : -(c.1 0 : K) - ((1 - 0 : ℕ) : K) = -(c.1 0 : K) - 1 := by norm_num
            rw [h1, h2, h3, h4, h5, h6]
            ring

/-- **Generalized multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 3]` (`3 ≤ m`, `1 ≤ n`, `1 ≤ a`). -/
theorem rectBatteryCount_k3_generalized {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (m n a : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 3 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        multipleHypergeom ![3, 5] ![2, 4] (upperK3 m n a) (lowerK3 m n) ![1, 1] := by
  have h := multipleHypergeom_eq_termMultipleHypergeom (K := K) (M := n)
    ![3, 5] ![2, 4] (upperK3 m n a) (lowerK3 m n) ![1, 1] (i₀ := (2 : Fin 3)) rfl
  rw [h]
  exact rectBatteryCount_k3_term m n a hm hn ha

/-- **Explicit closed formula for `[(m^2), a, 3]`**: for `3 ≤ m` and `1 ≤ a`, expresses the SYT
count as `f^{(m^2)}` times an explicit rational function of `m` and `a`. -/
theorem rectBatteryCount_k3_n2 {K : Type*} [Field K] [CharZero K] (m a : ℕ)
    (hm : 3 ≤ m) (ha : 1 ≤ a) :
    (rectBatteryCount m 2 a 3 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle 2 m) : K) *
        (((a : K) + 1) * ((a : K) + 2) *
          ((a : K) ^ 2 * (m : K) * ((m : K) + 1) +
            (a : K) * ((m : K) + 1) * (19 * (m : K) - 24) +
            24 * (2 * (m : K) - 1) * (2 * (m : K) - 3)) /
          (48 * (2 * (m : K) - 1) * (2 * (m : K) - 3))) := by
  rw [rectBatteryCount_k3_term m 2 a hm (by decide) ha]
  congr 1
  rw [termMultipleHypergeom_two_eq, sum_range_three_eq]
  simp only [Nat.zero_add, Nat.reduceAdd, Finset.sum_range_one, sum_range_two_eq,
    sum_range_three_eq, Fin.cons_zero, upperK3_zero, lowerK3_zero, upperK3_one, lowerK3_one,
    Matrix.cons_val_zero]
  dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    generalizedCoeff_two_eval, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Nat.cast_zero, Nat.cast_one, mul_one]
  have hm_cast : ((m * 2 : ℕ) : K) = 2 * (m : K) := by rw [Nat.mul_comm]; push_cast; ring
  rcases two_mul_factors_ne_zero (K := K) hm with ⟨h0, h1, h2, h3, h4, h5⟩
  simp only [add_assoc]
  norm_num only
  rw [hm_cast]
  field

/-- **Explicit closed formula for `[(m^3), a, 3]`**: for `3 ≤ m` and `1 ≤ a`, expresses the SYT
count as `f^{(m^3)}` times an explicit rational function of `m` and `a`. -/
theorem rectBatteryCount_k3_n3 {K : Type*} [Field K] [CharZero K] (m a : ℕ)
    (hm : 3 ≤ m) (ha : 1 ≤ a) :
    (rectBatteryCount m 3 a 3 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle 3 m) : K) *
        (((a : K) + 1) * ((a : K) + 2) *
          ((a : K) ^ 4 * (m : K) * ((m : K) + 1) ^ 2 * ((m : K) + 2) +
            6 * (a : K) ^ 3 * (m : K) * (11 * (m : K) - 13) * ((m : K) + 1) * ((m : K) + 2) +
            (a : K) ^ 2 * ((m : K) + 1) ^ 2 *
              (1559 * (m : K) ^ 2 - 3722 * (m : K) + 2160) +
            6 * (a : K) * ((m : K) + 1) *
              (2521 * (m : K) ^ 3 - 8169 * (m : K) ^ 2 + 8078 * (m : K) - 2280) +
            648 * (3 * (m : K) - 1) * (3 * (m : K) - 2) *
              (3 * (m : K) - 4) * (3 * (m : K) - 5)) /
          (1296 * (3 * (m : K) - 1) * (3 * (m : K) - 2) *
            (3 * (m : K) - 4) * (3 * (m : K) - 5))) := by
  rw [rectBatteryCount_k3_term m 3 a hm (by decide) ha]
  congr 1
  rw [termMultipleHypergeom_two_eq, sum_range_four_eq]
  simp only [Nat.zero_add, Nat.reduceAdd, Finset.sum_range_one, sum_range_two_eq,
    sum_range_three_eq, sum_range_four_eq, Fin.cons_zero, upperK3_zero, lowerK3_zero,
    upperK3_one, lowerK3_one]
  dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    generalizedCoeff_two_eval, generalizedCoeff_three_eval, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_zero, Nat.cast_one,
    mul_one]
  have hm_cast : ((m * 3 : ℕ) : K) = 3 * (m : K) := by rw [Nat.mul_comm]; push_cast; ring
  simp only [add_assoc]
  norm_num only
  rw [hm_cast]
  have : (m : K) ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) ≠ 0)
  have : -(m : K) + 1 ≠ 0 := by exact_mod_cast (by omega : -(m : ℤ) + 1 ≠ 0)
  have : -((m : K) * 3) + 1 ≠ 0 := by exact_mod_cast (by omega : -((m : ℤ) * 3) + 1 ≠ 0)
  have : -((m : K) * 3) + 2 ≠ 0 := by exact_mod_cast (by omega : -((m : ℤ) * 3) + 2 ≠ 0)
  have : -((m : K) * 3) + 4 ≠ 0 := by exact_mod_cast (by omega : -((m : ℤ) * 3) + 4 ≠ 0)
  have : -((m : K) * 3) + 5 ≠ 0 := by exact_mod_cast (by omega : -((m : ℤ) * 3) + 5 ≠ 0)
  have : (m : K) * 3 - 1 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 3 - 1 ≠ 0)
  have : (m : K) * 3 - 2 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 3 - 2 ≠ 0)
  have : (m : K) * 3 - 4 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 3 - 4 ≠ 0)
  have : (m : K) * 3 - 5 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 3 - 5 ≠ 0)
  field

end BatteryK3

/-! ### 2. Rectangular Battery Shape `[(m^n), a, 4]` -/

section BatteryK4

/-- Upper parameter array for the `k = 4` rectangular battery shape `[(m^n), a, 4]`. -/
def upperK4 {K : Type*} [Ring K] (m n a : ℕ) :
    (i : Fin 3) → (Fin i → ℕ) → Fin (![3, 5, 7] i) → K
  | ⟨0, _⟩, _ => ![(a : K), (m : K), -(n : K)]
  | ⟨1, _⟩, ms =>
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)]
  | ⟨2, _⟩, ms =>
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, -(ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)]
  | ⟨_ + 3, h⟩, _ => absurd h (by omega)

/-- Evaluation of `upperK4` at row `0`. -/
@[simp]
theorem upperK4_zero {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 0 → ℕ) :
    upperK4 (K := K) m n a 0 ms = ![(a : K), (m : K), -(n : K)] := by
  rfl

/-- Evaluation of `upperK4` at row `1`. -/
@[simp]
theorem upperK4_one {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 1 → ℕ) :
    upperK4 (K := K) m n a 1 ms =
      ![(a : K) + (ms 0 : K), (m : K) - 1, -(n : K) - 1, -(ms 0 : K), -(ms 0 : K)] := by
  rfl

/-- Evaluation of `upperK4` at row `2`. -/
@[simp]
theorem upperK4_two {K : Type*} [Ring K] (m n a : ℕ) (ms : Fin 2 → ℕ) :
    upperK4 (K := K) m n a 2 ms =
      ![(a : K) + (ms 0 : K) + (ms 1 : K), (m : K) - 2, -(n : K) - 2,
        -(ms 0 : K) - 1, -(ms 0 : K) - 1, -(ms 1 : K), -(ms 1 : K)] := by
  rfl

/-- Lower parameter array for the `k = 4` rectangular battery shape `[(m^n), a, 4]`. -/
def lowerK4 {K : Type*} [Ring K] (m n : ℕ) :
    (i : Fin 3) → (Fin i → ℕ) → Fin (![2, 4, 6] i) → K
  | ⟨0, _⟩, _ => ![-((m * n : ℕ) : K), 1]
  | ⟨1, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1]
  | ⟨2, _⟩, ms =>
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K),
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1, 1]
  | ⟨_ + 3, h⟩, _ => absurd h (by omega)

/-- Evaluation of `lowerK4` at row `0`. -/
@[simp]
theorem lowerK4_zero {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 0 → ℕ) :
    lowerK4 (K := K) m n 0 ms = ![-((m * n : ℕ) : K), 1] := by
  rfl

/-- Evaluation of `lowerK4` at row `1`. -/
@[simp]
theorem lowerK4_one {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 1 → ℕ) :
    lowerK4 (K := K) m n 1 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K), -(ms 0 : K) - 1, -(ms 0 : K) - 1, 1] := by
  rfl

/-- Evaluation of `lowerK4` at row `2`. -/
@[simp]
theorem lowerK4_two {K : Type*} [Ring K] (m n : ℕ) (ms : Fin 2 → ℕ) :
    lowerK4 (K := K) m n 2 ms =
      ![-((m * n : ℕ) : K) + (ms 0 : K) + (ms 1 : K),
        -(ms 0 : K) - 2, -(ms 0 : K) - 2, -(ms 1 : K) - 1, -(ms 1 : K) - 1, 1] := by
  rfl

/-- **Terminating multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 4]` (`4 ≤ m`, `1 ≤ n`, `1 ≤ a`). -/
theorem rectBatteryCount_k4_term {K : Type*} [Field K] [CharZero K] (m n a : ℕ)
    (hm : 4 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 4 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        termMultipleHypergeom n ![3, 5, 7] ![2, 4, 6]
          (upperK4 m n a) (lowerK4 m n) ![1, 1, 1] := by
  have hp : 3 < m := by omega
  have hF : (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.standardCount_ne_zero _)
  rw [rectBatteryCount_eq_sum_subtype m n a 3 hp hn ha]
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
          fin_cases i
          · dsimp
            simp only [Fin.sum_univ_zero, Fin.prod_univ_zero, add_zero, Nat.sub_zero, mul_one,
              upperK4_zero, lowerK4_zero]
            rw [Hypergeometric.generalizedCoeff_def]
            simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, ascPochhammer_eval_one]
            ring
          · have hc0 : c.1 0 ≤ m * n :=
              (c.2.le 0).trans (Nat.le_mul_of_pos_left n (by omega))
            dsimp
            simp only [Fin.sum_univ_one, Fin.prod_univ_one, upperK4_one, lowerK4_one,
              Fin.val_zero, Fin.zero_eta]
            rw [Hypergeometric.generalizedCoeff_def]
            simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, ascPochhammer_eval_one]
            have h1 : ((a + c.1 0 : ℕ) : K) = (a : K) + (c.1 0 : K) := by push_cast; ring
            have h2 : ((m - 1 : ℕ) : K) = (m : K) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have h3 : -((n + 1 : ℕ) : K) = -(n : K) - 1 := by push_cast; ring
            have h4 : -((m * n - c.1 0 : ℕ) : K) = -((m * n : ℕ) : K) + (c.1 0 : K) := by
              rw [Nat.cast_sub hc0]; ring
            have h5 : -(c.1 0 : K) - ((1 - 0 - 1 : ℕ) : K) = -(c.1 0 : K) := by norm_num
            have h6 : -(c.1 0 : K) - ((1 - 0 : ℕ) : K) = -(c.1 0 : K) - 1 := by norm_num
            rw [h1, h2, h3, h4, h5, h6]
            ring
          · have hc01 : c.1 0 + c.1 1 ≤ m * n := by
              have h0 : c.1 0 ≤ n := c.2.le 0
              have h1 : c.1 1 ≤ n := c.2.le 1
              have h2 : 2 * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
              omega
            dsimp
            simp only [Fin.sum_univ_two, Fin.prod_univ_two, upperK4_two, lowerK4_two,
              Fin.val_zero, Fin.val_one, Fin.zero_eta, Fin.mk_one]
            rw [Hypergeometric.generalizedCoeff_def]
            simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, ascPochhammer_eval_one]
            have h1 : ((a + (c.1 0 + c.1 1) : ℕ) : K) =
                (a : K) + (c.1 0 : K) + (c.1 1 : K) := by
              push_cast; ring
            have h2 : ((m - 2 : ℕ) : K) = (m : K) - 2 := by
              rw [Nat.cast_sub (by omega)]; norm_num
            have h3 : -((n + 2 : ℕ) : K) = -(n : K) - 2 := by push_cast; ring
            have h4 : -((m * n - (c.1 0 + c.1 1) : ℕ) : K) =
                -((m * n : ℕ) : K) + (c.1 0 : K) + (c.1 1 : K) := by
              rw [Nat.cast_sub hc01]; push_cast; ring
            have h5 : -(c.1 0 : K) - ((2 - 0 - 1 : ℕ) : K) = -(c.1 0 : K) - 1 := by norm_num
            have h6 : -(c.1 1 : K) - ((2 - 1 - 1 : ℕ) : K) = -(c.1 1 : K) := by norm_num
            have h7 : -(c.1 0 : K) - ((2 - 0 : ℕ) : K) = -(c.1 0 : K) - 2 := by norm_num
            have h8 : -(c.1 1 : K) - ((2 - 1 : ℕ) : K) = -(c.1 1 : K) - 1 := by norm_num
            rw [h1, h2, h3, h4, h5, h6, h7, h8]
            ring

/-- **Generalized multiple hypergeometric formula** for the number of standard Young tableaux of
rectangular battery shape `[(m^n), a, 4]` (`4 ≤ m`, `1 ≤ n`, `1 ≤ a`). -/
theorem rectBatteryCount_k4_generalized {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (m n a : ℕ) (hm : 4 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (rectBatteryCount m n a 4 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle n m) : K) *
        multipleHypergeom ![3, 5, 7] ![2, 4, 6] (upperK4 m n a) (lowerK4 m n) ![1, 1, 1] := by
  have h := multipleHypergeom_eq_termMultipleHypergeom (K := K) (M := n)
    ![3, 5, 7] ![2, 4, 6] (upperK4 m n a) (lowerK4 m n) ![1, 1, 1] (i₀ := (2 : Fin 3)) rfl
  rw [h]
  exact rectBatteryCount_k4_term m n a hm hn ha

/-- **Explicit closed formula for `[(m^2), a, 4]`**: for `4 ≤ m` and `1 ≤ a`, expresses the SYT
count as `f^{(m^2)}` times an explicit rational function of `m` and `a`. -/
theorem rectBatteryCount_k4_n2 {K : Type*} [Field K] [CharZero K] (m a : ℕ)
    (hm : 4 ≤ m) (ha : 1 ≤ a) :
    (rectBatteryCount m 2 a 4 : K) =
      (TauCeti.standardCount (YoungDiagram.rectangle 2 m) : K) *
        (((a : K) + 1) * ((a : K) + 2) * ((a : K) + 3) *
          ((a : K) ^ 3 * (m : K) * ((m : K) - 1) * ((m : K) + 1) +
            3 * (a : K) ^ 2 * (m : K) * ((m : K) + 1) * (11 * (m : K) - 23) +
            4 * (a : K) * ((m : K) + 1) * (95 * (m : K) ^ 2 - 338 * (m : K) + 270) +
            192 * (2 * (m : K) - 1) * (2 * (m : K) - 3) * (2 * (m : K) - 5)) /
          (1152 * (2 * (m : K) - 1) * (2 * (m : K) - 3) * (2 * (m : K) - 5))) := by
  rw [rectBatteryCount_k4_term m 2 a hm (by decide) ha]
  congr 1
  rw [termMultipleHypergeom_three_eq, sum_range_three_eq]
  simp only [Nat.zero_add, Nat.reduceAdd, Finset.sum_range_one, sum_range_two_eq,
    sum_range_three_eq, Fin.cons_zero, Fin.cons_one, upperK4_zero, lowerK4_zero, upperK4_one,
    lowerK4_one, upperK4_two, lowerK4_two]
  dsimp
  simp only [Hypergeometric.generalizedCoeff_zero, generalizedCoeff_one_eval,
    generalizedCoeff_two_eval, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Nat.cast_zero, Nat.cast_one, mul_one]
  have hm_cast : ((m * 2 : ℕ) : K) = 2 * (m : K) := by rw [Nat.mul_comm]; push_cast; ring
  rcases two_mul_factors_ne_zero (K := K) (m := m) (by omega) with ⟨h0, h1, h2, h3, h4, h5⟩
  have : -((m : K) * 2) + 4 ≠ 0 := by exact_mod_cast (by omega : -((m : ℤ) * 2) + 4 ≠ 0)
  have : -((m : K) * 2) + 5 ≠ 0 := by exact_mod_cast (by omega : -((m : ℤ) * 2) + 5 ≠ 0)
  have : (m : K) * 2 - 5 ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) * 2 - 5 ≠ 0)
  simp only [add_assoc]
  norm_num only
  rw [hm_cast]
  field

end BatteryK4

end Papers.arxiv_2206_11901
