module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02283.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Configuration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lexicographic Sorting Termination, Examples, and Theoretical Constructions (`arXiv:2203.02283`)

This module formalizes Section 3.3 (Theorem 3.2 on alternating lexicographic sorting termination,
Figures 1 and 2, and the exact value $z_2(8) = 24$) and the theoretical constructions in
Sections 4 and 5 (Reiman's projective-plane theorem $z_2(q^2 + q + 1) = (q + 1)(q^2 + q + 1)$,
Yang's regime for $a \le m \le 2a$, and the circulant Sidon difference set $\{0, 1, 3, 8, 14\}$
modulo $23$ giving $z_2(23) \ge 115$) from Jeremy Tan, *An attack on Zarankiewicz's problem through
SAT solving* (`arXiv:2203.02283`). All results are proved under standard Lean axioms.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-! ### 1. Alternating Lexicographic Sorting (Theorem 3.2) -/

/-- Binary numerical value of row `i` of `A` with column `0` as most significant bit. -/
def rowVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : ℕ :=
  ∑ j : Fin n, if A i j then 2 ^ (n - 1 - j.1) else 0

lemma rowVal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    rowVal A i = ∑ j : Fin n, if A i j then 2 ^ (n - 1 - j.1) else 0 := by unfold rowVal; rfl

/-- Binary numerical value of column `j` of `A` with row `0` as most significant bit. -/
def colVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) : ℕ :=
  ∑ i : Fin m, if A i j then 2 ^ (m - 1 - i.1) else 0

lemma colVal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colVal A j = ∑ i : Fin m, if A i j then 2 ^ (m - 1 - i.1) else 0 := by unfold colVal; rfl

@[simp] lemma rowVal_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    rowVal Aᵀ j = colVal A j := by rw [rowVal_def, colVal_def]; rfl

@[simp] lemma colVal_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    colVal Aᵀ i = rowVal A i := by rw [colVal_def, rowVal_def]; rfl

/-- Potential function $f(A) = \sum_{i,j} 2^{(m-1-i)+(n-1-j)} a_{ij}$ from Theorem 3.2. -/
def lexPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin n, if A i j then 2 ^ ((m - 1 - i.1) + (n - 1 - j.1)) else 0

lemma lexPotential_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    lexPotential A =
      ∑ i : Fin m, ∑ j : Fin n, if A i j then 2 ^ ((m - 1 - i.1) + (n - 1 - j.1)) else 0 := by
  unfold lexPotential; rfl

lemma lexPotential_eq_rowVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    lexPotential A = ∑ i : Fin m, 2 ^ (m - 1 - i.1) * rowVal A i := by
  rw [lexPotential_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowVal_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [pow_add]

lemma lexPotential_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    lexPotential Aᵀ = lexPotential A := by
  rw [lexPotential_def, lexPotential_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.transpose_apply, Nat.add_comm]

lemma lexPotential_eq_colVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    lexPotential A = ∑ j : Fin n, 2 ^ (n - 1 - j.1) * colVal A j := by
  rw [← lexPotential_transpose, lexPotential_eq_rowVal]; simp

lemma lexPotential_le_max {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    lexPotential A ≤ ∑ i : Fin m, ∑ j : Fin n, 2 ^ ((m - 1 - i.1) + (n - 1 - j.1)) := by
  rw [lexPotential_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp

/-- Rows of `A` are reverse-lexicographically sorted within each `rowBlock` class. -/
def IsRevLexRowSortedInBlocks {m n : ℕ} {α : Type*} (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → rowBlock i₁ = rowBlock i₂ → rowVal A i₂ ≤ rowVal A i₁

lemma isRevLexRowSortedInBlocks_def {m n : ℕ} {α : Type*} (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsRevLexRowSortedInBlocks rowBlock A =
      (∀ i₁ i₂ : Fin m, i₁ < i₂ → rowBlock i₁ = rowBlock i₂ → rowVal A i₂ ≤ rowVal A i₁) := by
  unfold IsRevLexRowSortedInBlocks; rfl

@[simp] lemma isRevLexRowSortedInBlocks_iff {m n : ℕ} {α : Type*} (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsRevLexRowSortedInBlocks rowBlock A ↔
      ∀ i₁ i₂ : Fin m, i₁ < i₂ → rowBlock i₁ = rowBlock i₂ → rowVal A i₂ ≤ rowVal A i₁ := by
  rw [isRevLexRowSortedInBlocks_def]

/-- Columns of `A` are reverse-lexicographically sorted within each `colBlock` class. -/
def IsRevLexColSortedInBlocks {m n : ℕ} {β : Type*} (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ j₁ j₂ : Fin n, j₁ < j₂ → colBlock j₁ = colBlock j₂ → colVal A j₂ ≤ colVal A j₁

lemma isRevLexColSortedInBlocks_def {m n : ℕ} {β : Type*} (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsRevLexColSortedInBlocks colBlock A =
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → colBlock j₁ = colBlock j₂ → colVal A j₂ ≤ colVal A j₁) := by
  unfold IsRevLexColSortedInBlocks; rfl

@[simp] lemma isRevLexColSortedInBlocks_iff {m n : ℕ} {β : Type*} (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsRevLexColSortedInBlocks colBlock A ↔
      ∀ j₁ j₂ : Fin n, j₁ < j₂ → colBlock j₁ = colBlock j₂ → colVal A j₂ ≤ colVal A j₁ := by
  rw [isRevLexColSortedInBlocks_def]

/-- Rows of `A` are ascending-lexicographically sorted within each `rowBlock` class. -/
def IsLexRowSortedInBlocks {m n : ℕ} {α : Type*} (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ i₁ i₂ : Fin m, i₁ < i₂ → rowBlock i₁ = rowBlock i₂ → rowVal A i₁ ≤ rowVal A i₂

lemma isLexRowSortedInBlocks_def {m n : ℕ} {α : Type*} (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsLexRowSortedInBlocks rowBlock A =
      (∀ i₁ i₂ : Fin m, i₁ < i₂ → rowBlock i₁ = rowBlock i₂ → rowVal A i₁ ≤ rowVal A i₂) := by
  unfold IsLexRowSortedInBlocks; rfl

@[simp] lemma isLexRowSortedInBlocks_iff {m n : ℕ} {α : Type*} (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsLexRowSortedInBlocks rowBlock A ↔
      ∀ i₁ i₂ : Fin m, i₁ < i₂ → rowBlock i₁ = rowBlock i₂ → rowVal A i₁ ≤ rowVal A i₂ := by
  rw [isLexRowSortedInBlocks_def]

/-- Columns of `A` are ascending-lexicographically sorted within each `colBlock` class. -/
def IsLexColSortedInBlocks {m n : ℕ} {β : Type*} (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ j₁ j₂ : Fin n, j₁ < j₂ → colBlock j₁ = colBlock j₂ → colVal A j₁ ≤ colVal A j₂

lemma isLexColSortedInBlocks_def {m n : ℕ} {β : Type*} (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsLexColSortedInBlocks colBlock A =
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → colBlock j₁ = colBlock j₂ → colVal A j₁ ≤ colVal A j₂) := by
  unfold IsLexColSortedInBlocks; rfl

@[simp] lemma isLexColSortedInBlocks_iff {m n : ℕ} {β : Type*} (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) :
    IsLexColSortedInBlocks colBlock A ↔
      ∀ j₁ j₂ : Fin n, j₁ < j₂ → colBlock j₁ = colBlock j₂ → colVal A j₁ ≤ colVal A j₂ := by
  rw [isLexColSortedInBlocks_def]

/-! #### Internal Block-Preserving Exchange Sort Engine -/

private def dirLe (asc : Bool) (x y : ℕ) : Prop := if asc then x ≤ y else y ≤ x
private def dirLt (asc : Bool) (x y : ℕ) : Prop := if asc then y < x else x < y
private instance instDecidableDirLt (asc : Bool) (x y : ℕ) : Decidable (dirLt asc x y) := by
  unfold dirLt; split_ifs <;> infer_instance

private def permPot {m : ℕ} (key : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∑ i : Fin m, 2 ^ (m - 1 - i.1) * key (σ i)

private def potStepRel {m : ℕ} (asc : Bool) (key : Fin m → ℕ) (σ τ : Equiv.Perm (Fin m)) : Prop :=
  τ = σ ∨ if asc then permPot key τ < permPot key σ else permPot key σ < permPot key τ

private lemma potStepRel_trans {m : ℕ} (asc : Bool) (key : Fin m → ℕ)
    {σ₁ σ₂ σ₃ : Equiv.Perm (Fin m)}
    (h12 : potStepRel asc key σ₁ σ₂) (h23 : potStepRel asc key σ₂ σ₃) :
    potStepRel asc key σ₁ σ₃ := by
  rcases h12 with rfl | h12; · exact h23
  rcases h23 with rfl | h23; · exact Or.inr h12
  right; cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at h12 h23 ⊢ <;> omega

private lemma permPot_swap_strict {m : ℕ} (asc : Bool) (key : Fin m → ℕ)
    (σ : Equiv.Perm (Fin m)) {i j : Fin m} (hij : i < j)
    (hlt : dirLt asc (key (σ i)) (key (σ j))) :
    if asc then permPot key (σ * Equiv.swap i j) < permPot key σ
    else permPot key σ < permPot key (σ * Equiv.swap i j) := by
  have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩
  have hsplit : ∀ τ : Equiv.Perm (Fin m),
      permPot key τ = 2 ^ (m - 1 - i.1) * key (τ i) + 2 ^ (m - 1 - j.1) * key (τ j) +
        ∑ k ∈ (Finset.univ.erase i).erase j, 2 ^ (m - 1 - k.1) * key (τ k) := fun τ ↦ by
    unfold permPot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hji, add_assoc]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j, 2 ^ (m - 1 - k.1) * key ((σ * Equiv.swap i j) k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, 2 ^ (m - 1 - k.1) * key (σ k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hwi : 2 ^ (m - 1 - j.1) < 2 ^ (m - 1 - i.1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [hsplit (σ * Equiv.swap i j), hsplit σ, hrest]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  unfold dirLt at hlt
  cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> nlinarith

private def swapStep {m : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (block : Fin m → α) (key : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    Equiv.Perm (Fin m) :=
  if block i = block j ∧ dirLt asc (key (σ i)) (key (σ j)) then σ * Equiv.swap i j else σ

private def sortInner {m : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (block : Fin m → α) (key : Fin m → ℕ) (i : Fin m) :
    (r : ℕ) → r ≤ m → Equiv.Perm (Fin m) → Equiv.Perm (Fin m)
  | 0, _, σ => σ
  | r + 1, hr, σ =>
    let σ' := sortInner asc block key i r (Nat.le_of_succ_le hr) σ
    if i.1 < r then swapStep asc block key σ' i ⟨r, hr⟩ else σ'

private def sortOuter {m : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (block : Fin m → α) (key : Fin m → ℕ) :
    (k : ℕ) → k ≤ m → Equiv.Perm (Fin m) → Equiv.Perm (Fin m)
  | 0, _, σ => σ
  | k + 1, hk, σ =>
    sortInner asc block key ⟨k, hk⟩ m le_rfl (sortOuter asc block key k (Nat.le_of_succ_le hk) σ)

private lemma sortInner_spec {m : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (block : Fin m → α) (key : Fin m → ℕ) (i : Fin m) :
    ∀ (r : ℕ) (hr : r ≤ m) (σ : Equiv.Perm (Fin m)),
      (∀ x, block (σ x) = block x) →
      (∀ i₁ : Fin m, i₁ < i → ∀ i₂ : Fin m, i₁ < i₂ → block i₁ = block i₂ →
        dirLe asc (key (σ i₁)) (key (σ i₂))) →
      let τ := sortInner asc block key i r hr σ
      (∀ x, block (τ x) = block x) ∧
      potStepRel asc key σ τ ∧
      (∀ i₁ : Fin m, i₁ < i → ∀ i₂ : Fin m, i₁ < i₂ → block i₁ = block i₂ →
        dirLe asc (key (τ i₁)) (key (τ i₂))) ∧
      (∀ j : Fin m, i < j → j.1 < r → block i = block j → dirLe asc (key (τ i)) (key (τ j)))
  | 0, _, _, hblk, hpref => ⟨hblk, Or.inl rfl, hpref, fun _ _ hj _ ↦ by omega⟩
  | r + 1, hr, σ, hblk, hpref => by
    dsimp only [sortInner]
    set σ' := sortInner asc block key i r (Nat.le_of_succ_le hr) σ
    rcases sortInner_spec asc block key i r (Nat.le_of_succ_le hr) σ hblk hpref with
      ⟨hblk', hpot', hpref', hpiv'⟩
    split_ifs with hir
    · unfold swapStep; split_ifs with hswap
      · refine ⟨fun x ↦ ?_, potStepRel_trans asc key hpot'
          (Or.inr (permPot_swap_strict asc key σ' hir hswap.2)), fun i₁ hi₁ i₂ hi₁₂ hb ↦ ?_,
          fun j hij hjr hb ↦ ?_⟩
        · rw [Equiv.Perm.mul_apply, hblk']
          by_cases hxi : x = i; · subst hxi; simp [hswap.1]
          by_cases hxr : x = ⟨r, hr⟩; · subst hxr; simp [hswap.1]
          simp [Equiv.swap_apply_of_ne_of_ne hxi hxr]
        · have h1 : (σ' * Equiv.swap i ⟨r, hr⟩) i₁ = σ' i₁ := by
            rw [Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne (ne_of_lt hi₁) (ne_of_lt (lt_trans hi₁ hir))]
          rw [h1, Equiv.Perm.mul_apply]
          by_cases h2i : i₂ = i
          · subst h2i; rw [Equiv.swap_apply_left]
            exact hpref' i₁ hi₁ ⟨r, hr⟩ (lt_trans hi₁ hir) (hb.trans hswap.1)
          by_cases h2r : i₂ = ⟨r, hr⟩
          · subst h2r; rw [Equiv.swap_apply_right]
            exact hpref' i₁ hi₁ i hi₁ (hb.trans hswap.1.symm)
          rw [Equiv.swap_apply_of_ne_of_ne h2i h2r]; exact hpref' i₁ hi₁ i₂ hi₁₂ hb
        · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          by_cases hjr_eq : j.1 = r
          · have hj_eq : j = ⟨r, hr⟩ := Fin.ext hjr_eq
            subst hj_eq; rw [Equiv.swap_apply_right]
            unfold dirLt at hswap; unfold dirLe
            cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hswap ⊢ <;> omega
          · have hne_r : j ≠ ⟨r, hr⟩ := fun h ↦ hjr_eq (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) hne_r]
            have hprev : dirLe asc (key (σ' i)) (key (σ' j)) := hpiv' j hij (by omega) hb
            unfold dirLt at hswap; unfold dirLe at hprev ⊢
            cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hswap hprev ⊢ <;> omega
      · refine ⟨hblk', hpot', hpref', fun j hij hjr hb ↦ ?_⟩
        by_cases hjr_eq : j.1 = r
        · have hj_eq : j = ⟨r, hr⟩ := Fin.ext hjr_eq
          subst hj_eq
          have hnotlt : ¬ dirLt asc _ _ := fun hlt ↦ hswap ⟨hb, hlt⟩
          unfold dirLt at hnotlt; unfold dirLe
          cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnotlt ⊢ <;> omega
        · exact hpiv' j hij (by omega) hb
    · exact ⟨hblk', hpot', hpref', fun j hij hjr hb ↦ hpiv' j hij (by omega) hb⟩

private lemma sortOuter_spec {m : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (block : Fin m → α) (key : Fin m → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (σ : Equiv.Perm (Fin m)),
      (∀ x, block (σ x) = block x) →
      let τ := sortOuter asc block key k hk σ
      (∀ x, block (τ x) = block x) ∧
      potStepRel asc key σ τ ∧
      (∀ i₁ : Fin m, i₁.1 < k → ∀ i₂ : Fin m, i₁ < i₂ → block i₁ = block i₂ →
        dirLe asc (key (τ i₁)) (key (τ i₂)))
  | 0, _, _, hblk => ⟨hblk, Or.inl rfl, fun _ h _ _ _ ↦ by omega⟩
  | k + 1, hk, σ, hblk => by
    dsimp only [sortOuter]
    rcases sortOuter_spec asc block key k (Nat.le_of_succ_le hk) σ hblk with ⟨hblk', hpot', hs'⟩
    rcases sortInner_spec asc block key ⟨k, hk⟩ m le_rfl _ hblk' hs' with
      ⟨hblk'', hpot'', hpref'', hpiv''⟩
    refine ⟨hblk'', potStepRel_trans asc key hpot' hpot'', fun i₁ hi₁ i₂ hi₁₂ hb ↦ ?_⟩
    by_cases hik : i₁.1 < k
    · exact hpref'' i₁ hik i₂ hi₁₂ hb
    · have hi_eq : i₁ = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
      subst hi_eq; exact hpiv'' i₂ hi₁₂ i₂.2 hb

/-! #### Public Block-Sorted Operations and Theorem 3.2 -/

private def sortRowsDir {m n : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (rowBlock : Fin m → α) (A : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool :=
  A.submatrix (sortOuter asc rowBlock (rowVal A) m le_rfl 1) id

private def sortColsDir {m n : ℕ} {β : Type*} [DecidableEq β] (asc : Bool)
    (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool :=
  A.submatrix id (sortOuter asc colBlock (colVal A) n le_rfl 1)

private def isRowSortedDir {m n : ℕ} {α : Type*} (asc : Bool) (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  if asc then IsLexRowSortedInBlocks rowBlock A else IsRevLexRowSortedInBlocks rowBlock A

private def isColSortedDir {m n : ℕ} {β : Type*} (asc : Bool) (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) : Prop :=
  if asc then IsLexColSortedInBlocks colBlock A else IsRevLexColSortedInBlocks colBlock A

private lemma rowVal_submatrix_id {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) : rowVal (A.submatrix σ id) i = rowVal A (σ i) := by
  rw [rowVal_def, rowVal_def]; rfl

private lemma sortColsDir_transpose {m n : ℕ} {β : Type*} [DecidableEq β] (asc : Bool)
    (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    (sortColsDir asc colBlock A)ᵀ = sortRowsDir asc colBlock Aᵀ := by
  unfold sortColsDir sortRowsDir
  rw [show colVal A = rowVal Aᵀ from funext fun j ↦ (rowVal_transpose A j).symm]; rfl

private lemma isColSortedDir_iff_transpose {m n : ℕ} {β : Type*} (asc : Bool)
    (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    isColSortedDir asc colBlock A ↔ isRowSortedDir asc colBlock Aᵀ := by
  unfold isColSortedDir isRowSortedDir; cases asc <;> simp

private lemma isRowSortedDir_sortRowsDir {m n : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (rowBlock : Fin m → α) (A : Matrix (Fin m) (Fin n) Bool) :
    isRowSortedDir asc rowBlock (sortRowsDir asc rowBlock A) := by
  have h := (sortOuter_spec asc rowBlock (rowVal A) m le_rfl 1 fun _ ↦ rfl).2.2
  unfold isRowSortedDir sortRowsDir
  cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte, isRevLexRowSortedInBlocks_iff,
    isLexRowSortedInBlocks_iff] <;>
    exact fun i₁ i₂ hi hblk ↦ by
      rw [rowVal_submatrix_id, rowVal_submatrix_id]; exact h i₁ i₁.2 i₂ hi hblk

private lemma sortRowsDir_potStep {m n : ℕ} {α : Type*} [DecidableEq α] (asc : Bool)
    (rowBlock : Fin m → α) (A : Matrix (Fin m) (Fin n) Bool) :
    sortRowsDir asc rowBlock A = A ∨
      if asc then lexPotential (sortRowsDir asc rowBlock A) < lexPotential A
      else lexPotential A < lexPotential (sortRowsDir asc rowBlock A) := by
  have hrel := (sortOuter_spec asc rowBlock (rowVal A) m le_rfl 1 fun _ ↦ rfl).2.1
  have h1 : lexPotential A = permPot (rowVal A) 1 := by rw [lexPotential_eq_rowVal]; rfl
  rcases hrel with h | h
  · left; unfold sortRowsDir; rw [h]; rfl
  · right; unfold sortRowsDir
    have hsub : lexPotential (A.submatrix (sortOuter asc rowBlock (rowVal A) m le_rfl 1) id) =
        permPot (rowVal A) (sortOuter asc rowBlock (rowVal A) m le_rfl 1) := by
      rw [lexPotential_eq_rowVal]; unfold permPot
      exact Finset.sum_congr rfl fun i _ ↦ by rw [rowVal_submatrix_id]
    rw [hsub, h1]; exact h

private lemma sortColsDir_potStep {m n : ℕ} {β : Type*} [DecidableEq β] (asc : Bool)
    (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    sortColsDir asc colBlock A = A ∨
      if asc then lexPotential (sortColsDir asc colBlock A) < lexPotential A
      else lexPotential A < lexPotential (sortColsDir asc colBlock A) := by
  have h := sortRowsDir_potStep asc colBlock Aᵀ
  rw [← sortColsDir_transpose, lexPotential_transpose, lexPotential_transpose] at h
  rcases h with h | h
  · exact Or.inl (by simpa using congrArg Matrix.transpose h)
  · exact Or.inr h

private lemma lexStepDir_terminates {m n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (asc : Bool) (rowBlock : Fin m → α) (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      (∀ i, rowBlock (σ i) = rowBlock i) ∧ (∀ j, colBlock (τ j) = colBlock j) ∧
      let B := (fun X ↦ sortColsDir asc colBlock (sortRowsDir asc rowBlock X))^[k] A
      B = A.submatrix σ τ ∧ isRowSortedDir asc rowBlock B ∧ isColSortedDir asc colBlock B := by
  let M : ℕ := ∑ i : Fin m, ∑ j : Fin n, 2 ^ ((m - 1 - i.1) + (n - 1 - j.1))
  let meas : Matrix (Fin m) (Fin n) Bool → ℕ :=
    fun X ↦ if asc then lexPotential X else M - lexPotential X
  let step := fun X ↦ sortColsDir asc colBlock (sortRowsDir asc rowBlock X)
  have hstrict : ∀ X, ¬ (isRowSortedDir asc rowBlock X ∧ isColSortedDir asc colBlock X) →
      if asc then lexPotential (step X) < lexPotential X
      else lexPotential X < lexPotential (step X) := fun X hnot ↦ by
    dsimp only [step]
    rcases sortRowsDir_potStep asc rowBlock X with hReq | hRlt
    · rw [hReq]
      rcases sortColsDir_potStep asc colBlock X with hCeq | hClt
      · exfalso; apply hnot; refine ⟨hReq ▸ isRowSortedDir_sortRowsDir asc rowBlock X, ?_⟩
        rw [← hCeq, isColSortedDir_iff_transpose, sortColsDir_transpose]
        exact isRowSortedDir_sortRowsDir asc colBlock Xᵀ
      · exact hClt
    · rcases sortColsDir_potStep asc colBlock (sortRowsDir asc rowBlock X) with hCeq | hClt
      · rw [hCeq]; exact hRlt
      · cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hRlt hClt ⊢ <;> omega
  have hterm : ∀ d : ℕ, ∀ X, meas X ≤ d →
      ∃ k, isRowSortedDir asc rowBlock (step^[k] X) ∧ isColSortedDir asc colBlock (step^[k] X) := by
    intro d; induction d with
    | zero =>
      intro X hd
      by_cases hboth : isRowSortedDir asc rowBlock X ∧ isColSortedDir asc colBlock X
      · exact ⟨0, by simpa using hboth.1, by simpa using hboth.2⟩
      · exfalso; have hst := hstrict X hboth; have hle := lexPotential_le_max (step X)
        dsimp only [meas] at hd
        cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd hst <;> omega
    | succ d ih =>
      intro X hd
      by_cases hboth : isRowSortedDir asc rowBlock X ∧ isColSortedDir asc colBlock X
      · exact ⟨0, by simpa using hboth.1, by simpa using hboth.2⟩
      · have hst := hstrict X hboth; have hle := lexPotential_le_max (step X)
        have hmeas : meas (step X) ≤ d := by
          dsimp only [meas] at hd ⊢
          cases asc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd hst ⊢ <;> omega
        rcases ih (step X) hmeas with ⟨k, hr, hc⟩
        exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hr,
          by simpa [Function.iterate_succ_apply] using hc⟩
  have hperms : ∀ k : ℕ, ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      (∀ i, rowBlock (σ i) = rowBlock i) ∧ (∀ j, colBlock (τ j) = colBlock j) ∧
      step^[k] A = A.submatrix σ τ := by
    intro k; induction k with
    | zero => exact ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨σ, τ, hσ, hτ, hEq⟩
      rw [Function.iterate_succ_apply', hEq]; dsimp only [step]; unfold sortColsDir sortRowsDir
      let σ' := sortOuter asc rowBlock (rowVal (A.submatrix σ τ)) m le_rfl 1
      let τ' := sortOuter asc colBlock (colVal ((A.submatrix σ τ).submatrix σ' id)) n le_rfl 1
      have hσ' := (sortOuter_spec asc rowBlock (rowVal (A.submatrix σ τ)) m le_rfl 1 fun _ ↦ rfl).1
      have hτ' := (sortOuter_spec asc colBlock (colVal ((A.submatrix σ τ).submatrix σ' id)) n le_rfl
        1 fun _ ↦ rfl).1
      refine ⟨σ * σ', τ * τ', fun i ↦ by rw [Equiv.Perm.mul_apply, hσ, hσ'],
        fun j ↦ by rw [Equiv.Perm.mul_apply, hτ, hτ'], ?_⟩
      ext i j; simp [Matrix.submatrix_apply, σ', τ']
  rcases hterm (meas A) A le_rfl with ⟨k, hr, hc⟩
  rcases hperms k with ⟨σ, τ, hσ, hτ, hEq⟩
  exact ⟨k, σ, τ, hσ, hτ, hEq, hr, hc⟩

/-- Permute rows within each `rowBlock` class into reverse-lex (non-increasing `rowVal`) order. -/
def sortRowsInBlocks {m n : ℕ} {α : Type*} [DecidableEq α] (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool := sortRowsDir false rowBlock A

/-- Permute columns within each `colBlock` class into reverse-lex order. -/
def sortColsInBlocks {m n : ℕ} {β : Type*} [DecidableEq β] (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool := sortColsDir false colBlock A

/-- One alternating reverse-lexicographic sorting step: sort rows, then columns, within blocks. -/
def lexSortStep {m n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rowBlock : Fin m → α) (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    Matrix (Fin m) (Fin n) Bool := sortColsInBlocks colBlock (sortRowsInBlocks rowBlock A)

lemma lexSortStep_def {m n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rowBlock : Fin m → α) (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    lexSortStep rowBlock colBlock A = sortColsInBlocks colBlock (sortRowsInBlocks rowBlock A) := by
  unfold lexSortStep; rfl

/-- Permute rows within each `rowBlock` class into ascending-lex (non-decreasing `rowVal`) order. -/
def sortRowsInBlocksAsc {m n : ℕ} {α : Type*} [DecidableEq α] (rowBlock : Fin m → α)
    (A : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool := sortRowsDir true rowBlock A

/-- Permute columns within each `colBlock` class into ascending-lex order. -/
def sortColsInBlocksAsc {m n : ℕ} {β : Type*} [DecidableEq β] (colBlock : Fin n → β)
    (A : Matrix (Fin m) (Fin n) Bool) : Matrix (Fin m) (Fin n) Bool := sortColsDir true colBlock A

/-- One alternating ascending-lexicographic sorting step (potential strictly decreases). -/
def lexSortStepAsc {m n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rowBlock : Fin m → α) (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    Matrix (Fin m) (Fin n) Bool := sortColsInBlocksAsc colBlock (sortRowsInBlocksAsc rowBlock A)

lemma lexSortStepAsc_def {m n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rowBlock : Fin m → α) (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    lexSortStepAsc rowBlock colBlock A =
      sortColsInBlocksAsc colBlock (sortRowsInBlocksAsc rowBlock A) := by
  unfold lexSortStepAsc; rfl

lemma isRevLexRowSortedInBlocks_sortRowsInBlocks {m n : ℕ} {α : Type*} [DecidableEq α]
    (rowBlock : Fin m → α) (A : Matrix (Fin m) (Fin n) Bool) :
    IsRevLexRowSortedInBlocks rowBlock (sortRowsInBlocks rowBlock A) :=
  isRowSortedDir_sortRowsDir false rowBlock A

lemma isRevLexColSortedInBlocks_sortColsInBlocks {m n : ℕ} {β : Type*} [DecidableEq β]
    (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    IsRevLexColSortedInBlocks colBlock (sortColsInBlocks colBlock A) := by
  change isColSortedDir false colBlock (sortColsDir false colBlock A)
  rw [isColSortedDir_iff_transpose, sortColsDir_transpose]
  exact isRowSortedDir_sortRowsDir false colBlock Aᵀ

lemma sortRowsInBlocks_exists_perm {m n : ℕ} {α : Type*} [DecidableEq α]
    (rowBlock : Fin m → α) (A : Matrix (Fin m) (Fin n) Bool) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i, rowBlock (σ i) = rowBlock i) ∧ sortRowsInBlocks rowBlock A = A.submatrix σ id :=
  ⟨sortOuter false rowBlock (rowVal A) m le_rfl 1,
    (sortOuter_spec false rowBlock (rowVal A) m le_rfl 1 fun _ ↦ rfl).1, rfl⟩

lemma sortColsInBlocks_exists_perm {m n : ℕ} {β : Type*} [DecidableEq β]
    (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ j, colBlock (τ j) = colBlock j) ∧ sortColsInBlocks colBlock A = A.submatrix id τ :=
  ⟨sortOuter false colBlock (colVal A) n le_rfl 1,
    (sortOuter_spec false colBlock (colVal A) n le_rfl 1 fun _ ↦ rfl).1, rfl⟩

lemma lexPotential_le_sortRowsInBlocks {m n : ℕ} {α : Type*} [DecidableEq α]
    (rowBlock : Fin m → α) (A : Matrix (Fin m) (Fin n) Bool) :
    lexPotential A ≤ lexPotential (sortRowsInBlocks rowBlock A) := by
  rcases sortRowsDir_potStep false rowBlock A with h | h
  · rw [show sortRowsInBlocks rowBlock A = A from h]
  · exact le_of_lt (by simpa [sortRowsInBlocks] using h)

lemma lexPotential_lt_sortRowsInBlocks {m n : ℕ} {α : Type*} [DecidableEq α]
    (rowBlock : Fin m → α) {A : Matrix (Fin m) (Fin n) Bool}
    (hnot : ¬ IsRevLexRowSortedInBlocks rowBlock A) :
    lexPotential A < lexPotential (sortRowsInBlocks rowBlock A) := by
  rcases sortRowsDir_potStep false rowBlock A with h | h
  · exfalso; apply hnot
    have hs := isRevLexRowSortedInBlocks_sortRowsInBlocks rowBlock A
    rwa [show sortRowsInBlocks rowBlock A = A from h] at hs
  · simpa [sortRowsInBlocks] using h

lemma lexPotential_le_sortColsInBlocks {m n : ℕ} {β : Type*} [DecidableEq β]
    (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    lexPotential A ≤ lexPotential (sortColsInBlocks colBlock A) := by
  rcases sortColsDir_potStep false colBlock A with h | h
  · rw [show sortColsInBlocks colBlock A = A from h]
  · exact le_of_lt (by simpa [sortColsInBlocks] using h)

lemma lexPotential_lt_sortColsInBlocks {m n : ℕ} {β : Type*} [DecidableEq β]
    (colBlock : Fin n → β) {A : Matrix (Fin m) (Fin n) Bool}
    (hnot : ¬ IsRevLexColSortedInBlocks colBlock A) :
    lexPotential A < lexPotential (sortColsInBlocks colBlock A) := by
  rcases sortColsDir_potStep false colBlock A with h | h
  · exfalso; apply hnot
    have hs := isRevLexColSortedInBlocks_sortColsInBlocks colBlock A
    rwa [show sortColsInBlocks colBlock A = A from h] at hs
  · simpa [sortColsInBlocks] using h

/-- **Theorem 3.2** (partitioned reverse-lexicographic form, Section 3.3):
Alternately reverse-lexicographically sorting rows within `rowBlock` and columns within `colBlock`
reaches a simultaneously row- and column-sorted fixed point in finitely many steps. -/
theorem alternating_lex_sort_terminates_partitioned {m n : ℕ} {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (rowBlock : Fin m → α) (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      (∀ i, rowBlock (σ i) = rowBlock i) ∧ (∀ j, colBlock (τ j) = colBlock j) ∧
      let B := (lexSortStep rowBlock colBlock)^[k] A
      B = A.submatrix σ τ ∧
      IsRevLexRowSortedInBlocks rowBlock B ∧ IsRevLexColSortedInBlocks colBlock B :=
  lexStepDir_terminates false rowBlock colBlock A

/-- **Theorem 3.2** (unpartitioned corollary): Alternately reverse-lexicographically sorting rows
and columns reaches a simultaneously sorted matrix in finitely many steps. -/
theorem alternating_lex_sort_terminates {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      let B := (lexSortStep (fun _ : Fin m ↦ ()) (fun _ : Fin n ↦ ()))^[k] A
      B = A.submatrix σ τ ∧
      IsRevLexRowSortedInBlocks (fun _ : Fin m ↦ ()) B ∧
      IsRevLexColSortedInBlocks (fun _ : Fin n ↦ ()) B := by
  rcases alternating_lex_sort_terminates_partitioned (fun _ : Fin m ↦ ()) (fun _ : Fin n ↦ ()) A
    with ⟨k, σ, τ, _, _, hEq, hr, hc⟩
  exact ⟨k, σ, τ, hEq, hr, hc⟩

/-- **Theorem 3.2** (partitioned ascending-lexicographic form): Alternately sorting rows and
columns in ascending lexicographic order strictly decreases `lexPotential` to a fixed point. -/
theorem alternating_lex_sort_asc_terminates_partitioned {m n : ℕ} {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (rowBlock : Fin m → α) (colBlock : Fin n → β) (A : Matrix (Fin m) (Fin n) Bool) :
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      (∀ i, rowBlock (σ i) = rowBlock i) ∧ (∀ j, colBlock (τ j) = colBlock j) ∧
      let B := (lexSortStepAsc rowBlock colBlock)^[k] A
      B = A.submatrix σ τ ∧
      IsLexRowSortedInBlocks rowBlock B ∧ IsLexColSortedInBlocks colBlock B :=
  lexStepDir_terminates true rowBlock colBlock A

/-! ### 2. Figure 1 (`fig:lexsort`), Figure 2 (`fig:isomats`), and `z_2(8) = 24` -/

private lemma perm_eq_of_strictAnti_key {m : ℕ} {key : Fin m → ℕ}
    (hinj : Function.Injective key) {σ τ : Equiv.Perm (Fin m)}
    (hσ : ∀ i₁ i₂ : Fin m, i₁ < i₂ → key (σ i₂) ≤ key (σ i₁))
    (hτ : ∀ i₁ i₂ : Fin m, i₁ < i₂ → key (τ i₂) ≤ key (τ i₁)) : σ = τ := by
  have hσs : StrictAnti (key ∘ σ) := fun i₁ i₂ h ↦
    lt_of_le_of_ne (hσ i₁ i₂ h) fun heq ↦ ne_of_gt h (σ.injective (hinj heq))
  have hτs : StrictAnti (key ∘ τ) := fun i₁ i₂ h ↦
    lt_of_le_of_ne (hτ i₁ i₂ h) fun heq ↦ ne_of_gt h (τ.injective (hinj heq))
  let f : Equiv.Perm (Fin m) := σ.symm * τ
  have hf_mono : StrictMono f := fun a b hab ↦ by
    have h1 : key (σ (f b)) < key (σ (f a)) := by simpa [f, Equiv.Perm.mul_apply] using hτs hab
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
    · exact lt_irrefl _ (heq ▸ h1)
    · exact lt_asymm h1 (hσs hgt)
  have hfi_mono : StrictMono f.symm := fun a b hab ↦ by
    by_contra hnot
    have hle : f (f.symm b) ≤ f (f.symm a) := hf_mono.monotone (not_lt.mp hnot)
    simp only [Equiv.apply_symm_apply] at hle; exact not_lt.mpr hle hab
  refine Equiv.ext fun i ↦ ?_
  have hfi : f i = i := le_antisymm (by simpa using hfi_mono.id_le (f i)) (hf_mono.id_le i)
  simpa [f, Equiv.Perm.mul_apply] using (congrArg σ hfi).symm

private lemma sortRows_eq_of_perm {m n : ℕ} {A B : Matrix (Fin m) (Fin n) Bool}
    (τ : Equiv.Perm (Fin m)) (hB : A.submatrix τ id = B) (hinj : Function.Injective (rowVal A))
    (hτ : ∀ i₁ i₂ : Fin m, i₁ < i₂ → rowVal A (τ i₂) ≤ rowVal A (τ i₁)) :
    sortRowsInBlocks (fun _ : Fin m ↦ ()) A = B := by
  rcases sortRowsInBlocks_exists_perm (fun _ : Fin m ↦ ()) A with ⟨σ, _, hσ⟩
  have hσs : ∀ i₁ i₂ : Fin m, i₁ < i₂ → rowVal A (σ i₂) ≤ rowVal A (σ i₁) := by
    have hs := isRevLexRowSortedInBlocks_sortRowsInBlocks (fun _ : Fin m ↦ ()) A
    rw [hσ, isRevLexRowSortedInBlocks_iff] at hs
    exact fun i₁ i₂ hi ↦ by simpa [rowVal_submatrix_id] using hs i₁ i₂ hi rfl
  rw [hσ, perm_eq_of_strictAnti_key hinj hσs hτ, hB]

private lemma sortCols_eq_of_perm {m n : ℕ} {A B : Matrix (Fin m) (Fin n) Bool}
    (τ : Equiv.Perm (Fin n)) (hB : A.submatrix id τ = B) (hinj : Function.Injective (colVal A))
    (hτ : ∀ j₁ j₂ : Fin n, j₁ < j₂ → colVal A (τ j₂) ≤ colVal A (τ j₁)) :
    sortColsInBlocks (fun _ : Fin n ↦ ()) A = B := by
  rcases sortColsInBlocks_exists_perm (fun _ : Fin n ↦ ()) A with ⟨σ, _, hσ⟩
  have hcol : ∀ j : Fin n, colVal (A.submatrix id σ) j = colVal A (σ j) := fun j ↦ by
    rw [colVal_def, colVal_def]; rfl
  have hσs : ∀ j₁ j₂ : Fin n, j₁ < j₂ → colVal A (σ j₂) ≤ colVal A (σ j₁) := by
    have hs := isRevLexColSortedInBlocks_sortColsInBlocks (fun _ : Fin n ↦ ()) A
    rw [hσ, isRevLexColSortedInBlocks_iff] at hs
    exact fun j₁ j₂ hj ↦ by simpa only [hcol] using hs j₁ j₂ hj rfl
  rw [hσ, perm_eq_of_strictAnti_key hinj hσs hτ, hB]

/-- Initial `5 × 5` matrix from Figure 1. -/
def fig1Mat : Matrix (Fin 5) (Fin 5) Bool :=
  Matrix.of ![![false, true, true, true, true], ![true, true, false, true, false],
    ![false, false, false, false, true], ![false, true, false, true, true],
    ![false, true, false, false, false]]

/-- Row-sorted `5 × 5` matrix from Figure 1. -/
def fig1RowSorted : Matrix (Fin 5) (Fin 5) Bool :=
  Matrix.of ![![true, true, false, true, false], ![false, true, true, true, true],
    ![false, true, false, true, true], ![false, true, false, false, false],
    ![false, false, false, false, true]]

/-- Simultaneously row- and column-reverse-lex-sorted fixed point of `fig1Mat` (obtained by
permuting the columns of `fig1RowSorted` by `[1, 3, 0, 4, 2]`). -/
def fig1FixedPoint : Matrix (Fin 5) (Fin 5) Bool :=
  Matrix.of ![![true, true, true, false, false], ![true, true, false, true, true],
    ![true, true, false, true, false], ![true, false, false, false, false],
    ![false, false, false, true, false]]

lemma fig1_sortRows : sortRowsInBlocks (fun _ : Fin 5 ↦ ()) fig1Mat = fig1RowSorted :=
  sortRows_eq_of_perm ⟨![1, 0, 3, 4, 2], ![1, 0, 4, 2, 3], by decide, by decide⟩
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun a b h ↦ by revert a b h; simp only [rowVal_def]; decide)
    (fun i₁ i₂ hi ↦ by revert i₁ i₂ hi; simp only [rowVal_def]; decide)

lemma fig1_sortCols_fixed :
    sortColsInBlocks (fun _ : Fin 5 ↦ ()) fig1RowSorted = fig1FixedPoint :=
  sortCols_eq_of_perm ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3], by decide, by decide⟩
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun a b h ↦ by revert a b h; simp only [colVal_def]; decide)
    (fun j₁ j₂ hj ↦ by revert j₁ j₂ hj; simp only [colVal_def]; decide)

lemma fig1FixedPoint_isFixed :
    IsRevLexRowSortedInBlocks (fun _ : Fin 5 ↦ ()) fig1FixedPoint ∧
    IsRevLexColSortedInBlocks (fun _ : Fin 5 ↦ ()) fig1FixedPoint ∧
    lexSortStep (fun _ : Fin 5 ↦ ()) (fun _ : Fin 5 ↦ ()) fig1FixedPoint = fig1FixedPoint := by
  have hR : IsRevLexRowSortedInBlocks (fun _ : Fin 5 ↦ ()) fig1FixedPoint := by
    rw [isRevLexRowSortedInBlocks_iff]; simp only [rowVal_def]; decide
  have hC : IsRevLexColSortedInBlocks (fun _ : Fin 5 ↦ ()) fig1FixedPoint := by
    rw [isRevLexColSortedInBlocks_iff]; simp only [colVal_def]; decide
  refine ⟨hR, hC, ?_⟩
  rw [lexSortStep_def, sortRows_eq_of_perm 1 rfl
    (fun a b h ↦ by revert a b h; simp only [rowVal_def]; decide)
    (fun i₁ i₂ hi ↦ (isRevLexRowSortedInBlocks_iff _ _).mp hR i₁ i₂ hi rfl)]
  exact sortCols_eq_of_perm 1 rfl
    (fun a b h ↦ by revert a b h; simp only [colVal_def]; decide)
    (fun j₁ j₂ hj ↦ (isRevLexColSortedInBlocks_iff _ _).mp hC j₁ j₂ hj rfl)

/-- Note on Figure 1: the third printed matrix duplicates `fig1RowSorted`, which is column-sorted
within equal-column-sum blocks, though not globally column-sorted. -/
lemma fig1RowSorted_not_global_colSorted_but_colSumBlocks :
    ¬ IsRevLexColSortedInBlocks (fun _ : Fin 5 ↦ ()) fig1RowSorted ∧
    IsRevLexColSortedInBlocks (colSum fig1RowSorted) fig1RowSorted := by
  simp only [isRevLexColSortedInBlocks_iff, colVal_def, colSum_eq_sum]; decide

/-- First `8 × 8` binary matrix from Figure 2. -/
def fig2Mat1 : Matrix (Fin 8) (Fin 8) Bool :=
  Matrix.of ![![false, false, false, false, false, true, true, true],
    ![false, false, true, true, true, false, false, false],
    ![false, true, false, false, true, false, false, true],
    ![false, true, false, true, false, false, true, false],
    ![false, true, true, false, false, true, false, false],
    ![true, false, false, false, true, true, false, false],
    ![true, false, false, true, false, false, false, true],
    ![true, false, true, false, false, false, true, false]]

/-- Second `8 × 8` binary matrix from Figure 2. -/
def fig2Mat2 : Matrix (Fin 8) (Fin 8) Bool :=
  Matrix.of ![![false, false, false, false, false, true, true, true],
    ![false, false, false, true, true, false, false, true],
    ![false, false, true, false, true, false, true, false],
    ![false, true, false, false, true, true, false, false],
    ![false, true, true, true, false, false, false, false],
    ![true, false, false, true, false, false, true, false],
    ![true, false, true, false, false, true, false, false],
    ![true, true, false, false, false, false, false, true]]

lemma fig2Mat1_ne_fig2Mat2 : fig2Mat1 ≠ fig2Mat2 := fun h ↦
  absurd (congrFun (congrFun h 1) 2) (by decide)

lemma fig2Mat1_onesCount : onesCount fig2Mat1 = 24 := by
  rw [onesCount_def]; simp only [rowSum_eq_sum]; decide

lemma fig2Mat2_onesCount : onesCount fig2Mat2 = 24 := by
  rw [onesCount_def]; simp only [rowSum_eq_sum]; decide

lemma fig2Mat1_rowSum_colSum :
    (∀ i : Fin 8, rowSum fig2Mat1 i = 3) ∧ (∀ j : Fin 8, colSum fig2Mat1 j = 3) := by
  simp only [rowSum_eq_sum, colSum_eq_sum]; decide

lemma fig2Mat2_rowSum_colSum :
    (∀ i : Fin 8, rowSum fig2Mat2 i = 3) ∧ (∀ j : Fin 8, colSum fig2Mat2 j = 3) := by
  simp only [rowSum_eq_sum, colSum_eq_sum]; decide

lemma fig2Mat1_lexSorted :
    IsLexRowSortedInBlocks (fun _ : Fin 8 ↦ ()) fig2Mat1 ∧
    IsLexColSortedInBlocks (fun _ : Fin 8 ↦ ()) fig2Mat1 := by
  simp only [isLexRowSortedInBlocks_iff, isLexColSortedInBlocks_iff, rowVal_def, colVal_def]; decide

lemma fig2Mat2_lexSorted :
    IsLexRowSortedInBlocks (fun _ : Fin 8 ↦ ()) fig2Mat2 ∧
    IsLexColSortedInBlocks (fun _ : Fin 8 ↦ ()) fig2Mat2 := by
  simp only [isLexRowSortedInBlocks_iff, isLexColSortedInBlocks_iff, rowVal_def, colVal_def]; decide

/-- Bit-complementing (`1` before `0`, Section 3.3) makes both Figure 2 matrices
reverse-lexicographically sorted in both rows and columns. -/
lemma fig2_bitFlipped_revLexSorted :
    (IsRevLexRowSortedInBlocks (fun _ : Fin 8 ↦ ()) (fig2Mat1.map (!·)) ∧
      IsRevLexColSortedInBlocks (fun _ : Fin 8 ↦ ()) (fig2Mat1.map (!·))) ∧
    (IsRevLexRowSortedInBlocks (fun _ : Fin 8 ↦ ()) (fig2Mat2.map (!·)) ∧
      IsRevLexColSortedInBlocks (fun _ : Fin 8 ↦ ()) (fig2Mat2.map (!·))) := by
  simp only [isRevLexRowSortedInBlocks_iff, isRevLexColSortedInBlocks_iff, rowVal_def, colVal_def]
  decide

private lemma isAdmissible_two_two_iff_pairs {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    IsAdmissible 2 2 A ↔
      ∀ i₁ i₂ : Fin m, i₁ < i₂ → ∀ j₁ j₂ : Fin n, j₁ < j₂ →
        ¬ (A i₁ j₁ = true ∧ A i₁ j₂ = true ∧ A i₂ j₁ = true ∧ A i₂ j₂ = true) := by
  rw [isAdmissible_iff]
  constructor
  · intro h i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
    rcases h {i₁, i₂} {j₁, j₂} (Finset.card_pair (ne_of_lt hi)) (Finset.card_pair (ne_of_lt hj))
      with ⟨i, hi', j, hj', hfalse⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp_all
  · intro h R C hR hC
    rcases Finset.card_eq_two.mp hR with ⟨i₁, i₂, hne_i, rfl⟩
    rcases Finset.card_eq_two.mp hC with ⟨j₁, j₂, hne_j, rfl⟩
    by_contra hall; push Not at hall
    have hall' : ∀ i ∈ ({i₁, i₂} : Finset (Fin m)), ∀ j ∈ ({j₁, j₂} : Finset (Fin n)),
        A i j = true := fun i hi j hj ↦ Bool.eq_true_of_not_eq_false (hall i hi j hj)
    rcases lt_or_gt_of_ne hne_i with hi | hi <;> rcases lt_or_gt_of_ne hne_j with hj | hj
    · exact h i₁ i₂ hi j₁ j₂ hj ⟨hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp),
        hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp)⟩
    · exact h i₁ i₂ hi j₂ j₁ hj ⟨hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp),
        hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp)⟩
    · exact h i₂ i₁ hi j₁ j₂ hj ⟨hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp),
        hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp)⟩
    · exact h i₂ i₁ hi j₂ j₁ hj ⟨hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp),
        hall' _ (by simp) _ (by simp), hall' _ (by simp) _ (by simp)⟩

private lemma isAdmissible_two_two_of_bool {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (h : ∀ i₁ i₂ : Fin m, ∀ j₁ j₂ : Fin n,
      (decide (i₁ < i₂) && decide (j₁ < j₂) && A i₁ j₁ && A i₁ j₂ && A i₂ j₁ && A i₂ j₂) =
        false) : IsAdmissible 2 2 A := by
  rw [isAdmissible_two_two_iff_pairs]
  intro i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
  have hb := h i₁ i₂ j₁ j₂
  simp [hi, hj, h11, h12, h21, h22] at hb

lemma fig2Mat1_isAdmissible : IsAdmissible 2 2 fig2Mat1 :=
  isAdmissible_two_two_of_bool fig2Mat1 (by decide)

lemma fig2Mat2_isAdmissible : IsAdmissible 2 2 fig2Mat2 :=
  isAdmissible_two_two_of_bool fig2Mat2 (by decide)

/-- Explicit row/column permutation isomorphism between the two Figure 2 matrices. -/
theorem fig2_isomorphic :
    ∃ (σ τ : Equiv.Perm (Fin 8)), fig2Mat1.submatrix σ τ = fig2Mat2 := by
  refine ⟨⟨![0, 2, 4, 3, 1, 5, 7, 6], ![0, 4, 1, 3, 2, 5, 7, 6], by decide, by decide⟩,
    ⟨![0, 3, 2, 4, 1, 6, 5, 7], ![0, 4, 2, 1, 3, 6, 5, 7], by decide, by decide⟩, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma colSum_choose_two_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible 2 2 A) :
    ∑ j : Fin n, (colSum A j).choose 2 ≤ m.choose 2 := by
  have hfree := free_completeBipartiteGraph_diag_of_isAdmissible (by decide : 1 ≤ 2) hA
  have hle := SimpleGraph.sum_choose_degree_inr_le_of_free_completeBipartiteGraph
    (biadjGraph_le_completeBipartiteGraph A) hfree
  rw [show (2 - 1) * (Fintype.card (Fin m)).choose 2 = m.choose 2 by simp] at hle
  convert hle using 1
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℕ ↦ x.choose 2) ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, colSum_def]
  have hnb : (biadjGraph A).neighborFinset (Sum.inr j) =
      (Finset.univ.filter fun i : Fin m ↦ A i j = true).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext u; cases u <;> simp [SimpleGraph.mem_neighborFinset]
  rw [hnb, Finset.card_map]

private lemma argD_two_two {m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible 2 2 A) (i₀ : Fin m) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A i₀ j = true), (colSum A j - 1) ≤ m - 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ A i₀ j = true
  let f : Fin n → Finset (Fin m) := fun j ↦ (Finset.univ.filter fun i ↦ A i j = true).erase i₀
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n)) f := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    change Disjoint (f j₁) (f j₂); rw [Finset.disjoint_left]; intro i hi₁ hi₂
    have hi₁' := Finset.mem_erase.mp hi₁; have hi₂' := Finset.mem_erase.mp hi₂
    rw [isAdmissible_def, hasAllOneMinor_def] at hA
    refine hA ⟨{i₀, i}, {j₁, j₂}, Finset.card_pair hi₁'.1.symm, Finset.card_pair hne, ?_⟩
    intro r hr c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hr hc
    rcases hr with rfl | rfl <;> rcases hc with rfl | rfl
    · exact (Finset.mem_filter.mp hj₁).2
    · exact (Finset.mem_filter.mp hj₂).2
    · exact (Finset.mem_filter.mp hi₁'.2).2
    · exact (Finset.mem_filter.mp hi₂'.2).2
  have hsub : S.biUnion f ⊆ Finset.univ.erase i₀ := fun i hi ↦ by
    rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ i⟩
  have hcard : (S.biUnion f).card = ∑ j ∈ S, (colSum A j - 1) := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i₀, (Finset.mem_filter.mp hj).2⟩), colSum_def]
  calc ∑ j ∈ S, (colSum A j - 1) = (S.biUnion f).card := hcard.symm
    _ ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hsub
    _ = m - 1 := by simp

private lemma col_profile_of_admissible_8_25 {A : Matrix (Fin 8) (Fin 8) Bool}
    (hA : IsAdmissible 2 2 A) (h25 : 25 ≤ onesCount A) :
    onesCount A = 25 ∧
    ∃ j₀ : Fin 8, colSum A j₀ = 2 ∧
      (∀ j : Fin 8, j ≠ j₀ → colSum A j = 3 ∨ colSum A j = 4) ∧
      (Finset.univ.filter fun j : Fin 8 ↦ colSum A j = 4).card = 2 ∧
      (Finset.univ.filter fun j : Fin 8 ↦ colSum A j = 3).card = 5 := by
  have hrow4 : ∃ i₀ : Fin 8, 4 ≤ rowSum A i₀ := by
    by_contra hall; push Not at hall
    have hle : onesCount A ≤ ∑ _i : Fin 8, 3 := by
      rw [onesCount_def]; exact Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hall i)
    simp at hle; omega
  rcases hrow4 with ⟨i₀, hi₀⟩
  have hcol2 : ∃ j₀ : Fin 8, colSum A j₀ ≤ 2 := by
    by_contra hall; push Not at hall
    have hD := argD_two_two hA i₀
    have hge : 2 * rowSum A i₀ ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ A i₀ j = true), (colSum A j - 1) := by
      calc 2 * rowSum A i₀ = ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 ↦ A i₀ j = true), 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, rowSum_def]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ A i₀ j = true), (colSum A j - 1) :=
            Finset.sum_le_sum fun j _ ↦ by have := hall j; omega
    omega
  rcases hcol2 with ⟨j₀, hj₀⟩
  have hA_col : ∑ j : Fin 8, (colSum A j).choose 2 ≤ 28 := by
    have := colSum_choose_two_le hA
    have h28 : Nat.choose 8 2 = 28 := by decide
    omega
  let ex : Fin 8 → ℤ := fun j ↦ ((colSum A j : ℤ) - 3) * ((colSum A j : ℤ) - 4)
  have hex_eq : ∀ j : Fin 8,
      ex j = 2 * ((colSum A j).choose 2 : ℤ) - 6 * (colSum A j : ℤ) + 12 := fun j ↦ by
    have h2c : (2 : ℤ) * ((colSum A j).choose 2 : ℤ) =
        (colSum A j : ℤ) * ((colSum A j : ℤ) - 1) := by
      rcases hc : colSum A j with _ | c
      · simp
      · have hnat : (c + 1).choose 2 * 2 = (c + 1) * c := by
          rw [Nat.choose_two_right, Nat.add_sub_cancel]
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self (c + 1)).two_dvd
        have hZ : ((c + 1).choose 2 : ℤ) * 2 = ((c + 1 : ℕ) : ℤ) * (c : ℤ) := by exact_mod_cast hnat
        push_cast at hZ ⊢; linarith
    dsimp only [ex]; linarith
  have hex_sum : ∑ j : Fin 8, ex j =
      2 * (∑ j : Fin 8, ((colSum A j).choose 2 : ℤ)) - 6 * (onesCount A : ℤ) + 96 := by
    have hsum_c : ∑ j : Fin 8, (colSum A j : ℤ) = (onesCount A : ℤ) := by
      exact_mod_cast (onesCount_eq_sum_colSum A).symm
    have h1 : ∑ j : Fin 8, ex j =
        2 * (∑ j : Fin 8, ((colSum A j).choose 2 : ℤ)) -
        6 * (∑ j : Fin 8, (colSum A j : ℤ)) + ∑ _j : Fin 8, (12 : ℤ) := by
      simp_rw [hex_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, hsum_c]; norm_num
  have hA_colZ : ∑ j : Fin 8, ((colSum A j).choose 2 : ℤ) ≤ 28 := by exact_mod_cast hA_col
  have hex_le : ∑ j : Fin 8, ex j ≤ 152 - 6 * (onesCount A : ℤ) := by linarith
  have hex_nonneg : ∀ j : Fin 8, 0 ≤ ex j := fun j ↦ by
    dsimp only [ex]; by_cases h : colSum A j ≤ 3 <;> nlinarith
  have hex_j0_ge : 2 ≤ ex j₀ := by dsimp only [ex]; nlinarith
  have hex_split : ∑ j : Fin 8, ex j = ex j₀ + ∑ j ∈ Finset.univ.erase j₀, ex j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
  have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase j₀, ex j :=
    Finset.sum_nonneg fun j _ ↦ hex_nonneg j
  have h25eq : onesCount A = 25 := by omega
  have hcol_j0 : colSum A j₀ = 2 := by
    by_contra hne
    have hle1 : colSum A j₀ ≤ 1 := by omega
    have hge6 : 6 ≤ ex j₀ := by dsimp only [ex]; nlinarith
    omega
  have hex_j0_eq : ex j₀ = 2 := by dsimp only [ex]; rw [hcol_j0]; norm_num
  have hrest_zero : ∑ j ∈ Finset.univ.erase j₀, ex j = 0 := by omega
  have h34 : ∀ j : Fin 8, j ≠ j₀ → colSum A j = 3 ∨ colSum A j = 4 := fun j hj ↦ by
    have hex0 : ex j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hex_nonneg k).mp
      hrest_zero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    rcases mul_eq_zero.mp hex0 with h | h <;> omega
  let S4 := Finset.univ.filter fun j : Fin 8 ↦ colSum A j = 4
  let S3 := Finset.univ.filter fun j : Fin 8 ↦ colSum A j = 3
  have hdisj34 : Disjoint S4 S3 := by
    rw [Finset.disjoint_left]; intro j hj4 hj3
    have h4 := (Finset.mem_filter.mp hj4).2; have h3 := (Finset.mem_filter.mp hj3).2; omega
  have hunion : S4 ∪ S3 = Finset.univ.erase j₀ := by
    ext j
    simp only [S4, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro (h | h) <;> refine ⟨?_, trivial⟩ <;> intro heq <;> rw [heq] at h <;> omega
    · rintro ⟨hne, _⟩; exact (h34 j hne).symm
  have hcard34 : S4.card + S3.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj34, hunion]; simp
  have hsum_rest : ∑ j ∈ Finset.univ.erase j₀, colSum A j = 23 := by
    have htot := onesCount_eq_sum_colSum A
    rw [h25eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hcol_j0] at htot; omega
  have hsum34 : ∑ j ∈ Finset.univ.erase j₀, colSum A j = 4 * S4.card + 3 * S3.card := by
    rw [← hunion, Finset.sum_union hdisj34,
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2]
    simp [mul_comm, S4, S3]
  have hS4 : S4.card = 2 := by omega
  have hS3 : S3.card = 5 := by omega
  exact ⟨h25eq, j₀, hcol_j0, h34, hS4, hS3⟩

/-- Exact value $z_2(8) = 24$ (supporting Figure 2 and Table 2). -/
theorem zarankiewicz_2_8_eq_24 : zarankiewiczMatrix 2 2 8 8 = 24 := by
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff]
    intro A hA
    by_contra hgt
    rcases col_profile_of_admissible_8_25 hA (by omega) with ⟨_, j₀, hj₀, hcol34, _, hcard3⟩
    have hAt : IsAdmissible 2 2 Aᵀ := (isAdmissible_transpose_iff A 2 2).mpr hA
    rcases col_profile_of_admissible_8_25 hAt (by rw [onesCount_transpose]; omega) with
      ⟨_, _, _, _, hrow4card, _⟩
    have hrow4_eq : (Finset.univ.filter fun i : Fin 8 ↦ rowSum A i = 4).card = 2 := by
      simpa [colSum_transpose] using hrow4card
    rcases Finset.card_eq_two.mp hrow4_eq with ⟨r₁, r₂, hrne, hrset⟩
    have hr1 : rowSum A r₁ = 4 :=
      (Finset.mem_filter.mp (show r₁ ∈ Finset.univ.filter (fun i : Fin 8 ↦ rowSum A i = 4) by
        rw [hrset]; simp)).2
    have hr2 : rowSum A r₂ = 4 :=
      (Finset.mem_filter.mp (show r₂ ∈ Finset.univ.filter (fun i : Fin 8 ↦ rowSum A i = 4) by
        rw [hrset]; simp)).2
    have hrow4_props : ∀ r : Fin 8, rowSum A r = 4 →
        A r j₀ = true ∧
        ((Finset.univ.filter fun j : Fin 8 ↦ A r j = true).erase j₀) ⊆
          (Finset.univ.filter fun j : Fin 8 ↦ colSum A j = 3) := fun r hr ↦ by
      let Rj := Finset.univ.filter fun j : Fin 8 ↦ A r j = true
      have hRj_card : Rj.card = 4 := by rwa [← rowSum_def]
      have hD : ∑ j ∈ Rj, (colSum A j - 1) ≤ 7 := argD_two_two hA r
      have hj₀_mem : j₀ ∈ Rj := by
        by_contra hnot
        have hge : 2 * Rj.card ≤ ∑ j ∈ Rj, (colSum A j - 1) := by
          calc 2 * Rj.card = ∑ _j ∈ Rj, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ j ∈ Rj, (colSum A j - 1) := Finset.sum_le_sum fun j hj ↦ by
                rcases hcol34 j (fun heq ↦ hnot (heq ▸ hj)) with h | h <;> omega
        omega
      refine ⟨(Finset.mem_filter.mp hj₀_mem).2, fun j hj ↦ ?_⟩
      have hj' := Finset.mem_erase.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hne3
      have hcolj4 : colSum A j = 4 := (hcol34 j hj'.1).resolve_left hne3
      have hD' : ∑ k ∈ Rj, (colSum A k - 1) = (colSum A j₀ - 1) + (colSum A j - 1) +
          ∑ k ∈ (Rj.erase j₀).erase j, (colSum A k - 1) := by
        rw [← Finset.add_sum_erase _ _ hj₀_mem, ← Finset.add_sum_erase _ _ hj, add_assoc]
      have hrest_ge : 2 * ((Rj.erase j₀).erase j).card ≤
          ∑ k ∈ (Rj.erase j₀).erase j, (colSum A k - 1) := by
        calc 2 * ((Rj.erase j₀).erase j).card = ∑ _k ∈ (Rj.erase j₀).erase j, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ k ∈ (Rj.erase j₀).erase j, (colSum A k - 1) := Finset.sum_le_sum fun k hk ↦ by
              have hne : k ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rcases hcol34 k hne with h | h <;> omega
      have hcard_rest : ((Rj.erase j₀).erase j).card = 2 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hj₀_mem, hRj_card]
      omega
    rcases hrow4_props r₁ hr1 with ⟨hr1j0, hsub1⟩
    rcases hrow4_props r₂ hr2 with ⟨hr2j0, hsub2⟩
    let U₁ := (Finset.univ.filter fun j : Fin 8 ↦ A r₁ j = true).erase j₀
    let U₂ := (Finset.univ.filter fun j : Fin 8 ↦ A r₂ j = true).erase j₀
    have hU1_card : U₁.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hr1j0⟩),
        ← rowSum_def, hr1]
    have hU2_card : U₂.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hr2j0⟩),
        ← rowSum_def, hr2]
    have hnotdisj : ¬ Disjoint U₁ U₂ := fun hdisj ↦ by
      have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      rw [Finset.card_union_of_disjoint hdisj, hU1_card, hU2_card, hcard3] at hle; omega
    rcases Finset.not_disjoint_iff.mp hnotdisj with ⟨j₁, hj₁1, hj₁2⟩
    have hj₁_ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁1).1
    have hr1j1 : A r₁ j₁ = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁1).2).2
    have hr2j1 : A r₂ j₁ = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₁2).2).2
    rw [isAdmissible_def, hasAllOneMinor_def] at hA
    refine hA ⟨{r₁, r₂}, {j₀, j₁}, Finset.card_pair hrne, Finset.card_pair hj₁_ne.symm, ?_⟩
    intro i hi j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> assumption
  · rw [← fig2Mat1_onesCount]; exact onesCount_le_zarankiewiczMatrix fig2Mat1_isAdmissible

/-- Corollary for Mathlib's `SimpleGraph.zarankiewicz`: $z(8, 8; 2, 2) = 24$. -/
theorem simpleGraph_zarankiewicz_2_8_eq_24 : SimpleGraph.zarankiewicz 8 8 2 2 = 24 := by
  rw [← zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz (by decide : 1 ≤ 2),
    zarankiewicz_2_8_eq_24]

/-- Both Figure 2 matrices are maximal `(2, 2)`-admissible `8 × 8` matrices. -/
theorem fig2_maximal : IsMaximal 2 2 fig2Mat1 ∧ IsMaximal 2 2 fig2Mat2 := by
  simp only [isMaximal_iff, zarankiewicz_2_8_eq_24]
  exact ⟨⟨fig2Mat1_isAdmissible, fig2Mat1_onesCount⟩, ⟨fig2Mat2_isAdmissible, fig2Mat2_onesCount⟩⟩

/-! ### 3. Reiman's Projective Plane Theorem (Section 4.1) -/

/-- **Reiman's Theorem** (Section 4.1): For any finite field `K` of order `q`, the point-line
incidence matrix of `PG(2, q)` gives $z_2(q^2 + q + 1) = (q + 1)(q^2 + q + 1)$. -/
theorem reiman_projective_plane (K : Type*) [Field K] [Fintype K] :
    let q := Fintype.card K
    zarankiewiczMatrix 2 2 (q ^ 2 + q + 1) (q ^ 2 + q + 1) = (q + 1) * (q ^ 2 + q + 1) := by
  classical
  intro q; set N := q ^ 2 + q + 1 with hN
  apply le_antisymm
  · rw [zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz (by decide : 1 ≤ 2)]
    set z := SimpleGraph.zarankiewicz N N 2 2
    have hsq := SimpleGraph.zarankiewicz_two_sq_le N N 2
    rw [show 2 - 1 = 1 from rfl, one_mul, show N - 1 = q ^ 2 + q by omega] at hsq
    have hsqZ : (z : ℤ) ^ 2 ≤ (N : ℤ) * (z : ℤ) + (N : ℤ) * (N : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ)) := by
      exact_mod_cast hsq
    have hfac : ((z : ℤ) - ((q : ℤ) + 1) * (N : ℤ)) * ((z : ℤ) + (q : ℤ) * (N : ℤ)) ≤ 0 := by
      linarith
    have hpos : (0 : ℤ) < (z : ℤ) + (q : ℤ) * (N : ℤ) := by
      have hqpos : 0 < q := Fintype.card_pos
      have hNpos : 0 < N := by omega
      positivity
    exact_mod_cast (show (z : ℤ) ≤ ((q : ℤ) + 1) * (N : ℤ) by nlinarith)
  · let P := Projectivization K (Fin 3 → K)
    have _ : Finite P := Projectivization.finite_of_finite K (Fin 3 → K)
    let _ : Fintype P := Fintype.ofFinite P
    have hcardP : Fintype.card P = N := by
      rw [← Nat.card_eq_fintype_card,
        Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
        Nat.card_eq_fintype_card, hN]; ring
    have horder : Configuration.ProjectivePlane.order P P = q := by
      have hcp := Configuration.ProjectivePlane.card_points (P := P) (L := P)
      rw [hcardP, hN] at hcp; nlinarith
    let e : Fin N ≃ P := (Fintype.equivFinOfCardEq hcardP).symm
    let A : Matrix (Fin N) (Fin N) Bool := Matrix.of fun i j ↦ decide (e i ∈ e j)
    have hAdm : IsAdmissible 2 2 A := by
      rw [isAdmissible_two_two_iff_pairs]
      intro i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
      simp only [A, Matrix.of_apply, decide_eq_true_eq] at h11 h12 h21 h22
      rcases Configuration.Nondegenerate.eq_or_eq h11 h21 h12 h22 with heq | heq
      · exact ne_of_lt hi (e.injective heq)
      · exact ne_of_lt hj (e.injective heq)
    have hrow : ∀ i : Fin N, rowSum A i = q + 1 := fun i ↦ by
      rw [rowSum_def]
      have hcard_eq : (Finset.univ.filter fun j : Fin N ↦ A i j = true).card =
          Fintype.card { l : P // e i ∈ l } := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun j ↦ ⟨e j.1, by simpa [A] using (Finset.mem_filter.mp j.2).2⟩,
          fun l ↦ ⟨e.symm l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [A, l.2]⟩⟩,
          fun j ↦ Subtype.ext (e.symm_apply_apply j.1),
          fun l ↦ Subtype.ext (e.apply_symm_apply l.1)⟩
      rw [hcard_eq, ← Nat.card_eq_fintype_card]
      have hlc := Configuration.ProjectivePlane.lineCount_eq (P := P) (L := P) (e i)
      rw [horder] at hlc; simpa [Configuration.lineCount] using hlc
    have hones : onesCount A = (q + 1) * N := by rw [onesCount_def]; simp [hrow, mul_comm]
    rw [← hones]; exact onesCount_le_zarankiewiczMatrix hAdm

/-- Reiman's theorem stated on Mathlib's `SimpleGraph.zarankiewicz`. -/
theorem simpleGraph_reiman_projective_plane (K : Type*) [Field K] [Fintype K] :
    let q := Fintype.card K
    SimpleGraph.zarankiewicz (q ^ 2 + q + 1) (q ^ 2 + q + 1) 2 2 = (q + 1) * (q ^ 2 + q + 1) := by
  intro q
  rw [← zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz (by decide : 1 ≤ 2)]
  exact reiman_projective_plane K

/-! ### 4. Yang's Regime (`a ≤ m ≤ 2a`, Section 5.1) -/

private lemma onesCount_add_zeros_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    onesCount A + (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = false).card = m * n := by
  rw [onesCount_eq_card_filter]
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = true)
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = false) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
    rw [a1] at a2; cases a2
  have hunion : (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = true) ∪
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 = false) = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases A p.1 p.2 <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp

private lemma card_fin_filter_lt {m k : ℕ} (hkm : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin m ↦ i.1 < k).card = (Finset.range k).card :=
    Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦
        ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hkm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- **Yang's Regime ($a \le m < 2a$)** (Section 5.1): For $1 \le a \le m < 2a$, the complement of
a maximal matrix is $2(m - a) + 1$ isolated edges, so $z_a(m) = m^2 - (2(m - a) + 1)$. -/
theorem zarankiewiczMatrix_diag_lt_two_mul {a m : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hma : m < 2 * a) :
    zarankiewiczMatrix a a m m = m ^ 2 - (2 * (m - a) + 1) := by
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff]; intro A hA; by_contra hgt
    let Z : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ A p.1 p.2 = false
    have hsumZ : onesCount A + Z.card = m ^ 2 := by rw [sq]; exact onesCount_add_zeros_eq A
    have hZle : Z.card ≤ 2 * (m - a) := by
      have h1 : 2 * (m - a) + 1 ≤ m := by omega
      have h2 : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right m (lt_of_lt_of_le ha ham)
      omega
    have hsplit : ∃ Z₁ ⊆ Z, Z₁.card ≤ m - a ∧ (Z \ Z₁).card ≤ m - a := by
      by_cases hzk : Z.card ≤ m - a
      · exact ⟨Z, Subset.rfl, hzk, by simp⟩
      · rcases Finset.exists_subset_card_eq (by omega : m - a ≤ Z.card) with ⟨Z₁, hsub, hcard⟩
        exact ⟨Z₁, hsub, le_of_eq hcard, by rw [Finset.card_sdiff_of_subset hsub, hcard]; omega⟩
    rcases hsplit with ⟨Z₁, _, hZ₁card, hZ₂card⟩
    let R₀ := Z₁.image Prod.fst; let C₀ := (Z \ Z₁).image Prod.snd
    have hR₀ : R₀.card ≤ m - a := Finset.card_image_le.trans hZ₁card
    have hC₀ : C₀.card ≤ m - a := Finset.card_image_le.trans hZ₂card
    have haR : a ≤ (Finset.univ \ R₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
    have haC : a ≤ (Finset.univ \ C₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
    rcases Finset.exists_subset_card_eq haR with ⟨R, hRsub, hRcard⟩
    rcases Finset.exists_subset_card_eq haC with ⟨C, hCsub, hCcard⟩
    rw [isAdmissible_def, hasAllOneMinor_def] at hA
    refine hA ⟨R, C, hRcard, hCcard, fun i hi j hj ↦ ?_⟩
    by_contra hne
    have hmemZ : (i, j) ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hne⟩
    by_cases h1 : (i, j) ∈ Z₁
    · exact (Finset.mem_sdiff.mp (hRsub hi)).2 (Finset.mem_image.mpr ⟨(i, j), h1, rfl⟩)
    · exact (Finset.mem_sdiff.mp (hCsub hj)).2
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_sdiff.mpr ⟨hmemZ, h1⟩, rfl⟩)
  · let k := 2 * (m - a) + 1; have hkm : k ≤ m := by omega
    let A : Matrix (Fin m) (Fin m) Bool := Matrix.of fun i j ↦ !(decide (i = j ∧ i.1 < k))
    have hAdm : IsAdmissible a a A := by
      rw [isAdmissible_def, hasAllOneMinor_def]; rintro ⟨R, C, hR, hC, hall⟩
      let D : Finset (Fin m) := Finset.univ.filter fun i ↦ i.1 < k
      have hDcard : D.card = k := card_fin_filter_lt hkm
      have hdisj : Disjoint (R ∩ D) (C ∩ D) := by
        rw [Finset.disjoint_left]; intro i hiR hiC
        have htrue := hall i (Finset.mem_inter.mp hiR).1 i (Finset.mem_inter.mp hiC).1
        have hik : i.1 < k := (Finset.mem_filter.mp (Finset.mem_inter.mp hiR).2).2
        simp [A, hik] at htrue
      have hsum_le : (R ∩ D).card + (C ∩ D).card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hDcard]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
          Finset.inter_subset_right)
      have hR_le : (R \ D).card ≤ m - k :=
        (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ R) Subset.rfl)).trans_eq
          (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hDcard])
      have hC_le : (C \ D).card ≤ m - k :=
        (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ C) Subset.rfl)).trans_eq
          (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hDcard])
      have := Finset.card_sdiff_add_card_inter R D
      have := Finset.card_sdiff_add_card_inter C D
      omega
    have hones : onesCount A = m ^ 2 - k := by
      have hZcard : (Finset.univ.filter fun p : Fin m × Fin m ↦ A p.1 p.2 = false).card = k := by
        have hbij : (Finset.univ.filter fun p : Fin m × Fin m ↦ A p.1 p.2 = false).card =
            (Finset.range k).card :=
          Finset.card_bij (fun p _ ↦ p.1.1)
            (fun _ hp ↦ by
              have h := (Finset.mem_filter.mp hp).2
              simp only [A, Matrix.of_apply, Bool.not_eq_false', decide_eq_true_eq] at h
              exact Finset.mem_range.mpr h.2)
            (fun _ hp₁ _ hp₂ h ↦ by
              have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
              simp only [A, Matrix.of_apply, Bool.not_eq_false', decide_eq_true_eq] at h1 h2
              exact Prod.ext (Fin.ext h) (h1.1.symm.trans ((Fin.ext h).trans h2.1)))
            (fun x hx ↦ by
              have hxk := Finset.mem_range.mp hx
              let i : Fin m := ⟨x, lt_of_lt_of_le hxk hkm⟩
              exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [A, i, hxk]⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have htot := onesCount_add_zeros_eq A; rw [← sq] at htot; omega
    rw [← hones]; exact onesCount_le_zarankiewiczMatrix hAdm

/-- Yang's regime ($a \le m < 2a$) stated on Mathlib's `SimpleGraph.zarankiewicz`. -/
theorem simpleGraph_zarankiewicz_diag_lt_two_mul {a m : ℕ} (ha : 1 ≤ a) (ham : a ≤ m)
    (hma : m < 2 * a) :
    SimpleGraph.zarankiewicz m m a a = m ^ 2 - (2 * (m - a) + 1) := by
  rw [← zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz ha]
  exact zarankiewiczMatrix_diag_lt_two_mul ha ham hma

/-- **Yang's Regime ($m = 2a$)** (Section 5.1): Taking the complement to be $a - 1$ isolated
edges together with a $2(a + 1)$-cycle gives $z_a(2a) \ge 4a^2 - (3a + 1)$. -/
theorem zarankiewiczMatrix_diag_two_mul_ge {a : ℕ} (ha : 1 ≤ a) :
    4 * a ^ 2 - (3 * a + 1) ≤ zarankiewiczMatrix a a (2 * a) (2 * a) := by
  let shift : Fin (a + 1) → Fin (a + 1) := fun u ↦ ⟨(u.1 + 1) % (a + 1), Nat.mod_lt _ (by omega)⟩
  let isZero : Fin (2 * a) → Fin (2 * a) → Bool := fun i j ↦
    if i.1 < a - 1 then decide (i = j)
    else if a - 1 ≤ j.1 then
      let u := i.1 - (a - 1); let v := j.1 - (a - 1)
      decide (v = u ∨ v = (u + 1) % (a + 1))
    else false
  let A : Matrix (Fin (2 * a)) (Fin (2 * a)) Bool := Matrix.of fun i j ↦ !(isZero i j)
  have hAdm : IsAdmissible a a A := by
    rw [isAdmissible_def, hasAllOneMinor_def]; rintro ⟨R, C, hR, hC, hall⟩
    let I : Finset (Fin (2 * a)) := Finset.univ.filter fun x ↦ x.1 < a - 1
    have hIcard : I.card = a - 1 := card_fin_filter_lt (by omega)
    have hdisjI : Disjoint (R ∩ I) (C ∩ I) := by
      rw [Finset.disjoint_left]; intro i hiR hiC
      have htrue := hall i (Finset.mem_inter.mp hiR).1 i (Finset.mem_inter.mp hiC).1
      have hiI : i.1 < a - 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hiR).2).2
      simp [A, isZero, hiI] at htrue
    have hsumI : (R ∩ I).card + (C ∩ I).card ≤ a - 1 := by
      rw [← Finset.card_union_of_disjoint hdisjI, ← hIcard]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
        Finset.inter_subset_right)
    have := Finset.card_sdiff_add_card_inter R I; have := Finset.card_sdiff_add_card_inter C I
    have hsumJ : a + 1 ≤ (R \ I).card + (C \ I).card := by omega
    let emb : Fin (a + 1) ↪ Fin (2 * a) :=
      ⟨fun u ↦ ⟨u.1 + (a - 1), by omega⟩,
        fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
    have hemb : ∀ u : Fin (a + 1), (emb u).1 = u.1 + (a - 1) := fun _ ↦ rfl
    have hcard_emb : ∀ S : Finset (Fin (2 * a)),
        (Finset.univ.filter fun u : Fin (a + 1) ↦ emb u ∈ S \ I).card = (S \ I).card := fun S ↦
      Finset.card_bij (fun u _ ↦ emb u) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ emb.injective h) (fun x hx ↦ by
          have hge : a - 1 ≤ x.1 := by
            have hnot := (Finset.mem_sdiff.mp hx).2
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
          refine ⟨⟨x.1 - (a - 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (by rw [hemb]; dsimp only; omega)⟩
          convert hx using 1; exact Fin.ext (by rw [hemb]; dsimp only; omega))
    let U : Finset (Fin (a + 1)) := Finset.univ.filter fun u ↦ emb u ∈ R \ I
    let V : Finset (Fin (a + 1)) := Finset.univ.filter fun v ↦ emb v ∈ C \ I
    have hUcard : U.card = (R \ I).card := hcard_emb R
    have hVcard : V.card = (C \ I).card := hcard_emb C
    have hUle : U.card ≤ a := hUcard ▸ (Finset.card_le_card Finset.sdiff_subset).trans (le_of_eq hR)
    have hVle : V.card ≤ a := hVcard ▸ (Finset.card_le_card Finset.sdiff_subset).trans (le_of_eq hC)
    have hex_step : ∃ u ∈ U, shift u ∉ U := by
      by_contra hclosed; push Not at hclosed
      rcases Finset.card_pos.mp (by omega : 0 < U.card) with ⟨u₀, hu₀⟩
      have hiter : ∀ k : ℕ, (shift^[k] u₀) ∈ U := fun k ↦ by
        induction k with
        | zero => exact hu₀
        | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
      have hval : ∀ k : ℕ, (shift^[k] u₀).1 = (u₀.1 + k) % (a + 1) := fun k ↦ by
        induction k with
        | zero => simp [Nat.mod_eq_of_lt u₀.2]
        | succ k ih =>
          rw [Function.iterate_succ_apply']; dsimp [shift]; rw [ih, Nat.mod_add_mod, add_assoc]
      have hallU : U = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]
        let k := (x.1 + (a + 1) - u₀.1) % (a + 1)
        have hkx : shift^[k] u₀ = x := Fin.ext <| by
          rw [hval k, Nat.add_mod_mod, show u₀.1 + (x.1 + (a + 1) - u₀.1) = x.1 + (a + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
        rw [← hkx]; exact hiter k
      rw [hallU, Finset.card_fin] at hUle; omega
    rcases hex_step with ⟨u₀, hu₀, hsu₀⟩
    have hUV_avoid : ∀ u ∈ U, u ∉ V ∧ shift u ∉ V := fun u hu ↦ by
      have huR : emb u ∈ R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).2).1
      have hnotlt : ¬ (emb u).1 < a - 1 := by rw [hemb]; omega
      have hge_u : a - 1 ≤ (emb u).1 := by rw [hemb]; omega
      refine ⟨fun huV ↦ ?_, fun hsuV ↦ ?_⟩
      · have htrue := hall (emb u) huR (emb u) (Finset.mem_sdiff.mp (Finset.mem_filter.mp huV).2).1
        simp [A, isZero, hnotlt] at htrue; omega
      · have htrue := hall (emb u) huR (emb (shift u))
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hsuV).2).1
        have hge_su : a - 1 ≤ (emb (shift u)).1 := by rw [hemb]; omega
        have hsub_u : (emb u).1 - (a - 1) = u.1 := by rw [hemb]; omega
        have hsub_su : (emb (shift u)).1 - (a - 1) = (u.1 + 1) % (a + 1) := by
          rw [hemb]; dsimp [shift]; omega
        simp [A, isZero, hnotlt, hsub_u, hsub_su] at htrue; omega
    have hdisjUV : Disjoint (insert (shift u₀) U) V := by
      rw [Finset.disjoint_left]; intro x hx hxV
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · exact (hUV_avoid u₀ hu₀).2 hxV
      · exact (hUV_avoid x hxU).1 hxV
    have hle_tot : (insert (shift u₀) U).card + V.card ≤ a + 1 := by
      rw [← Finset.card_union_of_disjoint hdisjUV]
      exact (Finset.card_le_univ _).trans (by simp)
    rw [Finset.card_insert_of_notMem hsu₀] at hle_tot; omega
  have hones : onesCount A = 4 * a ^ 2 - (3 * a + 1) := by
    have hrow : ∀ i : Fin (2 * a),
        rowSum A i = if i.1 < a - 1 then 2 * a - 1 else 2 * a - 2 := fun i ↦ by
      have htot : rowSum A i + (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = false).card =
          2 * a := by
        rw [rowSum_def]
        have hdisj : Disjoint (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = true)
            (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = false) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
          rw [a1] at a2; cases a2
        have hunion : (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = true) ∪
            (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = false) = Finset.univ := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases A i j <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
      split_ifs with hilt
      · have hzero : (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = false) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, A,
            Matrix.of_apply, Bool.not_eq_false', isZero, hilt, ↓reduceIte, decide_eq_true_eq]
          exact eq_comm
        rw [hzero, Finset.card_singleton] at htot; omega
      · let u := i.1 - (a - 1)
        let j₁ : Fin (2 * a) := ⟨u + (a - 1), by omega⟩
        let j₂ : Fin (2 * a) := ⟨(u + 1) % (a + 1) + (a - 1), by
          have := Nat.mod_lt (u + 1) (by omega : 0 < a + 1); omega⟩
        have hjne : j₁ ≠ j₂ := fun h ↦ by
          have hv : u = (u + 1) % (a + 1) := by
            have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
          by_cases hlast : u = a
          · rw [hlast, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega : u + 1 < a + 1)] at hv; omega
        have hzero : (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = false) = {j₁, j₂} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, A, Matrix.of_apply, Bool.not_eq_false', isZero, hilt, ↓reduceIte]
          by_cases hj : a - 1 ≤ j.1
          · simp only [hj, ↓reduceIte, decide_eq_true_eq]
            constructor
            · rintro (h | h)
              · exact Or.inl (Fin.ext (by dsimp [j₁, u]; omega))
              · exact Or.inr (Fin.ext (by dsimp [j₂, u]; omega))
            · rintro (rfl | rfl)
              · left; dsimp [j₁, u]; omega
              · right; dsimp [j₂, u]; omega
          · simp only [hj, ↓reduceIte, Bool.false_eq_true, false_iff, not_or]
            constructor <;> intro heq <;> subst heq <;> dsimp [j₁, j₂] at hj <;> omega
        rw [hzero, Finset.card_pair hjne] at htot; omega
    rw [onesCount_def, Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_ite]
    have hcard_lt : (Finset.univ.filter fun i : Fin (2 * a) ↦ i.1 < a - 1).card = a - 1 :=
      card_fin_filter_lt (by omega)
    have hcard_ge : (Finset.univ.filter fun i : Fin (2 * a) ↦ ¬ i.1 < a - 1).card = a + 1 := by
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * a)))) (p := fun i : Fin (2 * a) ↦ i.1 < a - 1)
      rw [hcard_lt, Finset.card_fin] at hcompl; omega
    simp only [Finset.sum_const, smul_eq_mul, hcard_lt, hcard_ge]
    have hsq : (a - 1) * (2 * a - 1) + (a + 1) * (2 * a - 2) + (3 * a + 1) = 4 * a ^ 2 := by
      zify [ha, (by omega : 1 ≤ 2 * a), (by omega : 2 ≤ 2 * a)]; ring
    omega
  rw [← hones]; exact onesCount_le_zarankiewiczMatrix hAdm

private lemma zarankiewiczMatrix_diag_two_mul_le {a : ℕ} (ha : 1 ≤ a) :
    zarankiewiczMatrix a a (2 * a) (2 * a) ≤ 4 * a ^ 2 - (3 * a + 1) := by
  rw [zarankiewiczMatrix_le_iff]; intro A hA; by_contra hgt
  let zeroRow : Fin (2 * a) → ℕ := fun i ↦
    (Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = false).card
  have hZ_sum : ∑ i : Fin (2 * a), zeroRow i =
      (Finset.univ.filter fun p : Fin (2 * a) × Fin (2 * a) ↦ A p.1 p.2 = false).card := by
    simp only [zeroRow, Finset.card_filter, Fintype.sum_prod_type]
  have htot := onesCount_add_zeros_eq A
  have hsq : (2 * a) * (2 * a) = 4 * a ^ 2 := by ring
  have hsum_le : ∑ i : Fin (2 * a), zeroRow i ≤ 3 * a := by
    have : 3 * a + 1 ≤ 4 * a ^ 2 := by nlinarith
    omega
  let P := (Finset.univ : Finset (Fin (2 * a))).powersetCard a
  have hPne : P.Nonempty := by
    rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2 * a))))
      (by rw [Finset.card_fin]; omega : a ≤ (Finset.univ : Finset (Fin (2 * a))).card) with
      ⟨R, _, hR⟩
    exact ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩⟩
  obtain ⟨R, hRP, hRmin⟩ := Finset.exists_min_image P (fun S ↦ ∑ i ∈ S, zeroRow i) hPne
  have hRcard : R.card = a := (Finset.mem_powersetCard.mp hRP).2
  by_cases hSR : ∑ i ∈ R, zeroRow i ≤ a
  · let bad := R.biUnion fun i ↦ Finset.univ.filter fun j : Fin (2 * a) ↦ A i j = false
    have hbad_le : bad.card ≤ a := Finset.card_biUnion_le.trans hSR
    have hgood : a ≤ (Finset.univ \ bad).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
    rcases Finset.exists_subset_card_eq hgood with ⟨C, hCsub, hCcard⟩
    rw [isAdmissible_def, hasAllOneMinor_def] at hA
    refine hA ⟨R, C, hRcard, hCcard, fun i hi j hj ↦ ?_⟩; by_contra hne
    exact (Finset.mem_sdiff.mp (hCsub hj)).2 (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hne⟩⟩)
  · have hex_i0 : ∃ i₀ ∈ R, 2 ≤ zeroRow i₀ := by
      by_contra hall; push Not at hall
      have hle := Finset.sum_le_sum fun i hi ↦ Nat.lt_succ_iff.mp (hall i hi)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hRcard] at hle; omega
    rcases hex_i0 with ⟨i₀, hi₀R, hi₀_ge⟩
    have hcompl_ge : ∀ j ∈ Finset.univ \ R, 2 ≤ zeroRow j := fun j hj ↦ by
      have hjR : j ∉ R := (Finset.mem_sdiff.mp hj).2
      have hnotmem : j ∉ R.erase i₀ := fun h ↦ hjR (Finset.erase_subset _ _ h)
      have hR'card : (insert j (R.erase i₀)).card = a := by
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hi₀R, hRcard]; omega
      have hmin := hRmin (insert j (R.erase i₀))
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR'card⟩)
      have hsumR := (Finset.add_sum_erase _ zeroRow hi₀R).symm
      have hsumR' := Finset.sum_insert (f := zeroRow) hnotmem; omega
    have hcomp_card : (Finset.univ \ R).card = a := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hRcard]; omega
    have hcomp_sum : 2 * a ≤ ∑ j ∈ Finset.univ \ R, zeroRow j := by
      simpa [hcomp_card, mul_comm] using Finset.sum_le_sum hcompl_ge
    have hsplit := Finset.sum_sdiff (f := zeroRow) (Finset.subset_univ R); omega

/-- **Yang's Regime ($m = 2a$)** (Section 5.1): exact value
$z_a(2a) = 4a^2 - (3a + 1)$ for all $a \ge 1$. -/
theorem zarankiewiczMatrix_diag_two_mul {a : ℕ} (ha : 1 ≤ a) :
    zarankiewiczMatrix a a (2 * a) (2 * a) = 4 * a ^ 2 - (3 * a + 1) :=
  le_antisymm (zarankiewiczMatrix_diag_two_mul_le ha) (zarankiewiczMatrix_diag_two_mul_ge ha)

/-- Yang's $m = 2a$ lower bound stated on Mathlib's `SimpleGraph.zarankiewicz`. -/
theorem simpleGraph_zarankiewicz_diag_two_mul_ge {a : ℕ} (ha : 1 ≤ a) :
    4 * a ^ 2 - (3 * a + 1) ≤ SimpleGraph.zarankiewicz (2 * a) (2 * a) a a := by
  rw [← zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz ha]
  exact zarankiewiczMatrix_diag_two_mul_ge ha

/-- Yang's $m = 2a$ exact value stated on Mathlib's `SimpleGraph.zarankiewicz`. -/
theorem simpleGraph_zarankiewicz_diag_two_mul {a : ℕ} (ha : 1 ≤ a) :
    SimpleGraph.zarankiewicz (2 * a) (2 * a) a a = 4 * a ^ 2 - (3 * a + 1) := by
  rw [← zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz ha]
  exact zarankiewiczMatrix_diag_two_mul ha

/-! ### 5. Circulant Sidon Difference Set Modulo 23 (Section 5.1) -/

/-- The 5-element Sidon difference set `{0, 1, 3, 8, 14} ⊆ ZMod 23` (Section 5.1). -/
def sidonSet23 : Finset (ZMod 23) := {0, 1, 3, 8, 14}

lemma sidonSet23_def : sidonSet23 = ({0, 1, 3, 8, 14} : Finset (ZMod 23)) := by
  unfold sidonSet23; rfl

/-- The `23 × 23` circulant binary matrix generated by `sidonSet23`. -/
def circulant23Mat : Matrix (Fin 23) (Fin 23) Bool :=
  Matrix.of fun i j ↦ decide (((j.1 : ZMod 23) - (i.1 : ZMod 23)) ∈ sidonSet23)

lemma circulant23Mat_def :
    circulant23Mat =
      Matrix.of fun i j : Fin 23 ↦ decide (((j.1 : ZMod 23) - (i.1 : ZMod 23)) ∈ sidonSet23) := by
  unfold circulant23Mat; rfl

@[simp] lemma circulant23Mat_apply (i j : Fin 23) :
    circulant23Mat i j = true ↔ ((j.1 : ZMod 23) - (i.1 : ZMod 23)) ∈ sidonSet23 := by
  rw [circulant23Mat_def]; simp

private lemma sidonSet23_diff_inj :
    ∀ a ∈ sidonSet23, ∀ b ∈ sidonSet23, ∀ c ∈ sidonSet23, ∀ d ∈ sidonSet23,
      a - b = c - d → a ≠ b → a = c := by
  rw [sidonSet23_def]; decide

lemma circulant23Mat_isAdmissible : IsAdmissible 2 2 circulant23Mat := by
  rw [isAdmissible_two_two_iff_pairs]
  intro i₁ i₂ hi j₁ j₂ hj ⟨h11, h12, h21, h22⟩
  simp only [circulant23Mat_apply] at h11 h12 h21 h22
  have hdiff : ((j₁.1 : ZMod 23) - (i₁.1 : ZMod 23)) - ((j₂.1 : ZMod 23) - (i₁.1 : ZMod 23)) =
      ((j₁.1 : ZMod 23) - (i₂.1 : ZMod 23)) - ((j₂.1 : ZMod 23) - (i₂.1 : ZMod 23)) := by ring
  have hne_ab : (j₁.1 : ZMod 23) - (i₁.1 : ZMod 23) ≠ (j₂.1 : ZMod 23) - (i₁.1 : ZMod 23) := by
    intro h
    have hval := congrArg ZMod.val (sub_left_inj.mp h)
    rw [ZMod.val_natCast_of_lt j₁.2, ZMod.val_natCast_of_lt j₂.2] at hval
    exact ne_of_lt hj (Fin.ext hval)
  have heq_ac := sidonSet23_diff_inj _ h11 _ h12 _ h21 _ h22 hdiff hne_ab
  have hval := congrArg ZMod.val (sub_right_inj.mp heq_ac)
  rw [ZMod.val_natCast_of_lt i₁.2, ZMod.val_natCast_of_lt i₂.2] at hval
  exact ne_of_lt hi (Fin.ext hval)

lemma circulant23Mat_onesCount : onesCount circulant23Mat = 115 := by
  have hcardS : sidonSet23.card = 5 := by rw [sidonSet23_def]; decide
  have hrow : ∀ i : Fin 23, rowSum circulant23Mat i = 5 := fun i ↦ by
    rw [rowSum_def, ← hcardS]
    refine Finset.card_bij (fun j _ ↦ (j.1 : ZMod 23) - (i.1 : ZMod 23))
      (fun j hj ↦ (circulant23Mat_apply i j).mp (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ ?_) (fun x hx ↦ ?_)
    · have hval := congrArg ZMod.val (sub_left_inj.mp h)
      rw [ZMod.val_natCast_of_lt j₁.2, ZMod.val_natCast_of_lt j₂.2] at hval
      exact Fin.ext hval
    · let y := x + (i.1 : ZMod 23)
      refine ⟨⟨y.val, y.val_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [circulant23Mat_apply, ZMod.natCast_zmod_val]; simpa [y] using hx
      · rw [ZMod.natCast_zmod_val]; dsimp [y]; ring
  rw [onesCount_def]; simp [hrow]

/-- Lower bound $z_2(23) \ge 115$ from the circulant Sidon difference set `{0, 1, 3, 8, 14}` mod 23
(Section 5.1). -/
theorem zarankiewicz_2_23_ge_115 : 115 ≤ zarankiewiczMatrix 2 2 23 23 := by
  rw [← circulant23Mat_onesCount]; exact onesCount_le_zarankiewiczMatrix circulant23Mat_isAdmissible

/-- Lower bound $z(23, 23; 2, 2) \ge 115$ on Mathlib's `SimpleGraph.zarankiewicz`. -/
theorem simpleGraph_zarankiewicz_2_23_ge_115 : 115 ≤ SimpleGraph.zarankiewicz 23 23 2 2 := by
  rw [← zarankiewiczMatrix_diag_eq_simpleGraph_zarankiewicz (by decide : 1 ≤ 2)]
  exact zarankiewicz_2_23_ge_115

end Papers.arxiv_2203_02283
