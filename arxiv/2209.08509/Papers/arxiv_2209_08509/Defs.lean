module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.ExactComplement
public import PaperLib.Combinatorics.Additive.RuzsaExcess

/-!
# Core Definitions for Thin-Set Additive Complements

This module provides the core definitions and basic simp/unfolding API for Jin-Hui Fang and
Csaba Sándor, *"Additive completition of thin sets"* (`arXiv:2209.08509v1`), inside
`Papers.arxiv_2209_08509`:

1. **One-indexed enumeration `posEnum` and super-lacunary condition `IsSuperLacunary`**:
   one-indexed increasing enumeration `a_1 < a_2 < ⋯` and condition `a_{n+1} / (n a_n) → +∞`.
2. **Truncated integer subsets and representation counts (`truncFinsetInt`, `truncSumRep`,
   `truncDiffRep`)** matching `σ(x, n)` and `δ(x, n)`.
3. **Normalized second-order excess ratio `fangSandorRatio`**.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2209_08509

/-! ### 1. One-indexed enumeration and super-lacunary sets -/

section SuperLacunary

/-- One-indexed order enumeration `a_n = Nat.nth (· ∈ A) (n - 1)` of `A ⊆ ℕ` for `n ≥ 1`. -/
@[expose] noncomputable def posEnum (A : Set ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ A) (n - 1)

/-- Definitional unfolding of `posEnum`. -/
theorem posEnum_def (A : Set ℕ) (n : ℕ) : posEnum A n = Nat.nth (· ∈ A) (n - 1) := rfl

@[simp, grind =]
theorem posEnum_succ (A : Set ℕ) (k : ℕ) : posEnum A (k + 1) = Nat.nth (· ∈ A) k := rfl

/-- Every term `posEnum A n` of an infinite set `A ⊆ ℕ` belongs to `A`. -/
theorem posEnum_mem {A : Set ℕ} (hA : A.Infinite) (n : ℕ) : posEnum A n ∈ A := by
  rw [posEnum_def]
  exact Nat.nth_mem_of_infinite hA (n - 1)

/-- For an infinite set `A ⊆ ℕ`, `posEnum A` is strictly increasing on `Set.Ici 1`. -/
theorem posEnum_strictMonoOn {A : Set ℕ} (hA : A.Infinite) :
    StrictMonoOn (posEnum A) (Set.Ici 1) := by
  intro m hm n hn hmn
  simp only [Set.mem_Ici] at hm hn
  rw [posEnum_def, posEnum_def]
  exact Nat.nth_strictMono hA (by omega)

/-- Evaluating `A.natCount` at `posEnum A n` recovers `n` for infinite `A ⊆ ℕ` and `1 ≤ n`. -/
theorem natCount_posEnum {A : Set ℕ} (hA : A.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    A.natCount (posEnum A n) = n := by
  rw [posEnum_def, Set.natCount_nth_of_infinite hA (n - 1), Nat.sub_add_cancel hn]

/-- Expressing `A.natMaxLe n` via `posEnum A` when `A` is infinite and `1 ≤ A.natCount n`. -/
theorem natMaxLe_eq_posEnum {A : Set ℕ} (hA : A.Infinite) {n : ℕ} (hc : 1 ≤ A.natCount n) :
    A.natMaxLe n = posEnum A (A.natCount n) := by
  rw [Set.natMaxLe_eq_nth hA hc, posEnum_def]

/-- `IsSuperLacunary A` states that `A ⊆ ℕ` is infinite and its strictly increasing enumeration
`a_k = Nat.nth (· ∈ A) k` satisfies `a_{k+1} / ((k + 1) * a_k) → +∞` as `k → ∞`. -/
@[expose] def IsSuperLacunary (A : Set ℕ) : Prop :=
  A.Infinite ∧
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.nth (· ∈ A) (n + 1) : ℝ) / ((n + 1 : ℝ) * Nat.nth (· ∈ A) n))
      Filter.atTop Filter.atTop

/-- Definitional unfolding of `IsSuperLacunary`. -/
theorem isSuperLacunary_def (A : Set ℕ) :
    IsSuperLacunary A = (A.Infinite ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (Nat.nth (· ∈ A) (n + 1) : ℝ) / ((n + 1 : ℝ) * Nat.nth (· ∈ A) n))
        Filter.atTop Filter.atTop) := rfl

@[simp, grind =]
theorem isSuperLacunary_iff {A : Set ℕ} :
    IsSuperLacunary A ↔ A.Infinite ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (Nat.nth (· ∈ A) (n + 1) : ℝ) / ((n + 1 : ℝ) * Nat.nth (· ∈ A) n))
        Filter.atTop Filter.atTop := Iff.rfl

/-- Every super-lacunary set `A ⊆ ℕ` is infinite. -/
theorem IsSuperLacunary.infinite {A : Set ℕ} (hlac : IsSuperLacunary A) : A.Infinite :=
  hlac.1

/-- Characterization of `IsSuperLacunary` via the one-indexed enumeration `posEnum`:
`IsSuperLacunary A` holds iff `A` is infinite and
`(posEnum A (n + 1) : ℝ) / (n * posEnum A n) → +∞` as `n → ∞`. -/
theorem isSuperLacunary_iff_posEnum {A : Set ℕ} :
    IsSuperLacunary A ↔ A.Infinite ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (posEnum A (n + 1) : ℝ) / ((n : ℝ) * posEnum A n))
        Filter.atTop Filter.atTop := by
  rw [isSuperLacunary_def]
  refine and_congr_right fun _ ↦ ?_
  rw [← Filter.tendsto_add_atTop_iff_nat (k := 1)
    (f := fun n : ℕ ↦ (posEnum A (n + 1) : ℝ) / ((n : ℝ) * posEnum A n))]
  exact Filter.tendsto_congr fun n ↦ by simp

end SuperLacunary

/-! ### 2. Truncated representation counts and normalized excess ratio -/

section TruncatedRep

/-- Finite subset of `ℤ` casting `A ∩ [0, ⌊x⌋₊]` for `0 ≤ x` (`∅` for `x < 0`). -/
@[expose] noncomputable def truncFinsetInt (A : Set ℕ) (x : ℝ) : Finset ℤ := by
  classical
  exact if x < 0 then ∅ else ((Finset.Iic ⌊x⌋₊).filter (· ∈ A)).image Nat.cast

/-- Definitional unfolding of `truncFinsetInt`. -/
theorem truncFinsetInt_def (A : Set ℕ) (x : ℝ) [DecidablePred (· ∈ A)] [Decidable (x < 0)] :
    truncFinsetInt A x =
      if x < 0 then ∅ else ((Finset.Iic ⌊x⌋₊).filter (· ∈ A)).image Nat.cast := by
  rw [truncFinsetInt]
  congr!

@[simp, grind =]
theorem mem_truncFinsetInt {A : Set ℕ} {x : ℝ} {z : ℤ} :
    z ∈ truncFinsetInt A x ↔ ∃ a ∈ A, (a : ℝ) ≤ x ∧ (a : ℤ) = z := by
  classical
  rw [truncFinsetInt_def]
  split_ifs with hx
  · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro a _ hax _
    linarith [Nat.cast_nonneg (α := ℝ) a]
  · push Not at hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Iic, Nat.le_floor_iff hx]
    exact ⟨fun ⟨a, ⟨hax, ha⟩, haz⟩ ↦ ⟨a, ha, hax, haz⟩,
      fun ⟨a, ha, hax, haz⟩ ↦ ⟨a, ⟨hax, ha⟩, haz⟩⟩

/-- Membership of `(a : ℤ)` in `truncFinsetInt A x` is equivalent to `a ∈ A ∧ (a : ℝ) ≤ x`. -/
theorem natCast_mem_truncFinsetInt {A : Set ℕ} {x : ℝ} {a : ℕ} :
    (a : ℤ) ∈ truncFinsetInt A x ↔ a ∈ A ∧ (a : ℝ) ≤ x := by
  simp

@[simp, grind =]
theorem truncFinsetInt_empty (x : ℝ) : truncFinsetInt (∅ : Set ℕ) x = ∅ := by
  ext z
  simp

/-- `truncFinsetInt A x = ∅` for negative `x`. -/
theorem truncFinsetInt_of_neg (A : Set ℕ) {x : ℝ} (hx : x < 0) : truncFinsetInt A x = ∅ := by
  ext z
  simp only [mem_truncFinsetInt, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro a _ hax _
  linarith [Nat.cast_nonneg (α := ℝ) a]

@[simp, grind =]
theorem card_truncFinsetInt (A : Set ℕ) (x : ℝ) : #(truncFinsetInt A x) = A.realCount x := by
  classical
  rw [truncFinsetInt_def]
  split_ifs with hx
  · simp [A.realCount_of_neg hx]
  · push Not at hx
    rw [Finset.card_image_of_injective _ Nat.cast_injective, ← A.natCount_eq_card_filter,
      A.realCount_eq_natCount_floor hx]

/-- Truncated sum-representation multiplicity `σ(x, n)`: number of pairs `(a, b) ∈ A × B` with
`a ≤ x`, `b ≤ x`, and `a + b = n`. -/
@[expose] noncomputable def truncSumRep (A B : Set ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  Finset.sumRepCard (truncFinsetInt A x) (truncFinsetInt B x) (n : ℤ)

/-- Definitional unfolding of `truncSumRep`. -/
theorem truncSumRep_def (A B : Set ℕ) (x : ℝ) (n : ℕ) :
    truncSumRep A B x n = Finset.sumRepCard (truncFinsetInt A x) (truncFinsetInt B x) (n : ℤ) :=
  rfl

/-- Truncated difference-representation multiplicity `δ(x, n)`: number of pairs `(a, b) ∈ A × B`
with `a ≤ x`, `b ≤ x`, and `(b : ℤ) - (a : ℤ) = n`. -/
@[expose] noncomputable def truncDiffRep (A B : Set ℕ) (x : ℝ) (n : ℤ) : ℕ :=
  Finset.diffRepCard (truncFinsetInt A x) (truncFinsetInt B x) n

/-- Definitional unfolding of `truncDiffRep`. -/
theorem truncDiffRep_def (A B : Set ℕ) (x : ℝ) (n : ℤ) :
    truncDiffRep A B x n = Finset.diffRepCard (truncFinsetInt A x) (truncFinsetInt B x) n := rfl

/-- Positivity criterion for `truncSumRep`. -/
theorem truncSumRep_pos_iff {A B : Set ℕ} {x : ℝ} {n : ℕ} :
    0 < truncSumRep A B x n ↔ ∃ a ∈ A, ∃ b ∈ B, (a : ℝ) ≤ x ∧ (b : ℝ) ≤ x ∧ a + b = n := by
  rw [truncSumRep_def, Finset.sumRepCard_pos_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨a, ha, hax, rfl⟩ := mem_truncFinsetInt.mp hu
    obtain ⟨b, hb, hbx, rfl⟩ := mem_truncFinsetInt.mp hv
    exact ⟨a, ha, b, hb, hax, hbx, by exact_mod_cast huv⟩
  · rintro ⟨a, ha, b, hb, hax, hbx, rfl⟩
    exact ⟨(a : ℤ), natCast_mem_truncFinsetInt.mpr ⟨ha, hax⟩,
      (b : ℤ), natCast_mem_truncFinsetInt.mpr ⟨hb, hbx⟩, by push_cast; rfl⟩

/-- Positivity criterion for `truncDiffRep`. -/
theorem truncDiffRep_pos_iff {A B : Set ℕ} {x : ℝ} {n : ℤ} :
    0 < truncDiffRep A B x n ↔
      ∃ a ∈ A, ∃ b ∈ B, (a : ℝ) ≤ x ∧ (b : ℝ) ≤ x ∧ (b : ℤ) - (a : ℤ) = n := by
  rw [truncDiffRep_def, Finset.diffRepCard_pos_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hvu⟩
    obtain ⟨a, ha, hax, rfl⟩ := mem_truncFinsetInt.mp hu
    obtain ⟨b, hb, hbx, rfl⟩ := mem_truncFinsetInt.mp hv
    exact ⟨a, ha, b, hb, hax, hbx, hvu⟩
  · rintro ⟨a, ha, b, hb, hax, hbx, rfl⟩
    exact ⟨(a : ℤ), natCast_mem_truncFinsetInt.mpr ⟨ha, hax⟩,
      (b : ℤ), natCast_mem_truncFinsetInt.mpr ⟨hb, hbx⟩, rfl⟩

/-- Normalized second-order excess ratio
`((A(x) * B(x) - x) - a^*(x) / A(x)) / (a^*(x) / A(x)^2)` on `ℝ`. -/
@[expose] noncomputable def fangSandorRatio (A B : Set ℕ) (x : ℝ) : ℝ :=
  ((A.realCount x * B.realCount x : ℝ) - x - (A.maxLe x : ℝ) / (A.realCount x : ℝ)) /
    ((A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2)

/-- Definitional unfolding of `fangSandorRatio`. -/
theorem fangSandorRatio_def (A B : Set ℕ) (x : ℝ) :
    fangSandorRatio A B x =
      ((A.realCount x * B.realCount x : ℝ) - x - (A.maxLe x : ℝ) / (A.realCount x : ℝ)) /
        ((A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2) := rfl

@[simp, grind =]
theorem fangSandorRatio_empty_left (B : Set ℕ) (x : ℝ) :
    fangSandorRatio (∅ : Set ℕ) B x = 0 := by
  simp [fangSandorRatio_def]

end TruncatedRep

end Papers.arxiv_2209_08509
