module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.StructureA
public import Papers.arxiv_2203_11416.StructureB

/-!
# Ending Fibonacci Subsequence Statistic and Distribution (`arXiv:2203.11416`)

Definition and properties of the ending Fibonacci subsequence statistic `fibStat`, its behavior
under direct sums and glued block constructions for `Av(A₁)`, `Av(A₂)`, `Av(B₁)`, and `Av(B₂)`,
concrete permutation examples, and the repaired exact distribution across all four classes, proved
under standard Lean axioms.

## Main declarations

- **Ending Fibonacci suffix & statistic**: `HasFibSuffix`, `hasFibSuffix_def`,
  `hasFibSuffix_iff_suffix_avFib`, `instDecidableHasFibSuffix`, `hasFibSuffix_zero`,
  `hasFibSuffix_self_iff`, `hasFibSuffix_castPerm_iff`, `hasFibSuffix_of_permDirectSum`,
  anti-extension helpers `not_hasFibSuffix_of_lt_val_at`, `not_hasFibSuffix_of_perm231`,
  `not_hasFibSuffix_of_perm312`, `not_hasFibSuffix_of_perm321`, `fibStat`, `fibStat_def`,
  `fibStat_le`, `hasFibSuffix_fibStat`, `le_fibStat_of_hasFibSuffix`, `fibStat_eq_iff`,
  `fibStat_zero`, `fibStat_eq_self_iff`, `fibStat_eq_of_avFib`, `fibStat_lt_of_not_mem_avFib`,
  `fibStat_one`, `fibStat_castPerm`.
- **Direct sums & glued blocks**: `hasFibSuffix_permDirectSum_add_of_mem_avFib`,
  `fibStat_permDirectSum_of_mem_avFib`, `fibStat_permDirectSum_of_not_mem_avFib`,
  `fibStat_permDirectSum_one_right`, `fibStat_permDirectSum_revPerm_right`,
  `fibStat_glueA1Block`, `fibStat_glueA2Block`, `fibStat_glueB1Block`, `fibStat_glueB2Block`,
  and decomposition evaluations `fibStat_av*DecompEquiv_symm_{inl,inr}`.
- **Concrete examples**: `fibStat_example_321`, `fibStat_example_2341657`,
  `fibStat_example_1253467`, `fibStat_example_132`, `fibStat_example_231`.
- **Repaired distribution**: `card_avFib_fibStat`, `card_avA1_fibStat`, `card_avA2_fibStat`,
  `card_avB1_fibStat`, `card_avB2_fibStat` and boundary corollaries.

## Source correspondence

Corresponds to Section 3 of `main.tex`:
- Definition 3.6 (`main.tex:462-464`): `HasFibSuffix`, `fibStat`.
- Inline examples (`main.tex:466`): `fibStat_example_321`, `fibStat_example_2341657`,
  `fibStat_example_1253467`, `fibStat_example_132`, `fibStat_example_231`.
- Theorem 3.7 (`main.tex:468-470`, repaired): `card_avA1_fibStat`, `card_avA2_fibStat`,
  `card_avB1_fibStat`, `card_avB2_fibStat`.

## Notes

1. Under Definition 3.6, the permutation `132` avoids `231`, `312`, and `321`
   (`fibStat_example_132 = 3`) and `231` does not end in `3` (`fibStat_example_231 = 0`).
2. Because non-Fibonacci permutations in all four classes have a pre-Fibonacci block of length at
   least `3`, there are zero permutations of length `n` with `Fib(π) = k` when `n - 2 ≤ k < n` or
   `n < k`; the exact piecewise formula `if k = n ∨ k + 3 ≤ n then fibSeq k else 0` is proved here
   for all `n, k : ℕ`.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Equiv.Perm PatternPerm Finset

/-! ### 1. Ending Fibonacci suffix predicate and `fibStat` -/

section FibSuffixAndStat

/-- `HasFibSuffix ω k` holds when `k ≤ n` and the last `k` positions of `ω : Perm (Fin n)` form
a value-consecutive Fibonacci block `τ ∈ avFib k`, i.e., `ω = α ⊕ τ` up to `(n - k) + k = n`. -/
def HasFibSuffix {n : ℕ} (ω : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ (hk : k ≤ n) (α : Perm (Fin (n - k))) (τ : Perm (Fin k)),
    τ ∈ avFib k ∧ ω = castPerm (Nat.sub_add_cancel hk) (permDirectSum α τ)

/-- Definitional unfolding of `HasFibSuffix`. -/
theorem hasFibSuffix_def {n : ℕ} (ω : Perm (Fin n)) (k : ℕ) :
    HasFibSuffix ω k ↔ ∃ (hk : k ≤ n) (α : Perm (Fin (n - k))) (τ : Perm (Fin k)),
      τ ∈ avFib k ∧ ω = castPerm (Nat.sub_add_cancel hk) (permDirectSum α τ) := by rfl

private lemma split_left_lt_of_right_ge {m k : ℕ} (σ : Perm (Fin (m + k)))
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) :
    ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m := by
  intro i; by_contra hge; have hm := Nat.not_lt.mp hge
  let f : Option (Fin k) → Fin k := fun x ↦ match x with
    | none => ⟨(σ (Fin.castAdd k i)).val - m, by have := (σ (Fin.castAdd k i)).isLt; omega⟩
    | some j => ⟨(σ (Fin.natAdd m j)).val - m, by have := (σ (Fin.natAdd m j)).isLt; omega⟩
  have hfinj : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · rfl
    · have hv := congrArg Fin.val hab; dsimp only [f] at hv
      have hrb := hR b
      have heq : σ (Fin.castAdd k i) = σ (Fin.natAdd m b) := Fin.ext (by omega)
      have hidx := congrArg Fin.val (σ.injective heq)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hidx; omega
    · have hv := congrArg Fin.val hab; dsimp only [f] at hv
      have hra := hR a
      have heq : σ (Fin.natAdd m a) = σ (Fin.castAdd k i) := Fin.ext (by omega)
      have hidx := congrArg Fin.val (σ.injective heq)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hidx; omega
    · have hv := congrArg Fin.val hab; dsimp only [f] at hv
      have hra := hR a; have hrb := hR b
      have heq : σ (Fin.natAdd m a) = σ (Fin.natAdd m b) := Fin.ext (by omega)
      have hidx := congrArg Fin.val (σ.injective heq)
      simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hidx
      exact congrArg some (Fin.ext hidx)
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_option, Fintype.card_fin] at hcard; omega

private lemma triple_suffix_mp {n k : ℕ} (hk : k ≤ n) {ω : Perm (Fin n)} {τ : Perm (Fin k)}
    (hval : ∀ (i : Fin n) (_ : n - k ≤ i.val),
      (ω i).val = n - k + (τ ⟨i.val - (n - k), by have := i.isLt; omega⟩).val)
    {R : ℕ → ℕ → ℕ → Prop} (hshift : ∀ {d a b c : ℕ}, R (d + a) (d + b) (d + c) → R a b c)
    (hτ : ∀ a b c : Fin k, a < b → b < c → ¬ R (τ a).val (τ b).val (τ c).val) :
    ∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ R (ω i).val (ω j).val (ω r).val := by
  intro i j r hi hij hjr hR
  have hj := hi.trans (le_of_lt hij); have hr := hj.trans (le_of_lt hjr)
  rw [hval i hi, hval j hj, hval r hr] at hR
  exact hτ ⟨i.val - (n - k), by have := i.isLt; omega⟩
    ⟨j.val - (n - k), by have := j.isLt; omega⟩ ⟨r.val - (n - k), by have := r.isLt; omega⟩
    (Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp; omega))
    (Fin.lt_def.mpr (by have : j.val < r.val := hjr; dsimp; omega)) (hshift hR)

private lemma triple_suffix_mpr {n k : ℕ} (hk : k ≤ n) {ω : Perm (Fin n)} {τ : Perm (Fin k)}
    (hlift : ∀ a : Fin k, (τ a).val + (n - k) = (ω ⟨n - k + a.val, by omega⟩).val)
    {R : ℕ → ℕ → ℕ → Prop} (hshift : ∀ {d a b c : ℕ}, R a b c → R (a + d) (b + d) (c + d))
    (hω : ∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ R (ω i).val (ω j).val (ω r).val) :
    ∀ a b c : Fin k, a < b → b < c → ¬ R (τ a).val (τ b).val (τ c).val := by
  intro a b c hab hbc hR
  have := a.isLt; have := b.isLt; have := c.isLt
  refine hω ⟨n - k + a.val, by omega⟩ ⟨n - k + b.val, by omega⟩ ⟨n - k + c.val, by omega⟩
    (by dsimp; omega) (Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp; omega))
    (Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega)) ?_
  rw [← hlift a, ← hlift b, ← hlift c]; exact hshift hR

/-- Index-and-value characterization of `HasFibSuffix ω k`: `k ≤ n`, every position `i ≥ n - k`
maps to a value `ω i ≥ n - k`, and the suffix `[n - k, n)` avoids `231`, `312`, and `321`. -/
theorem hasFibSuffix_iff_suffix_avFib {n : ℕ} (ω : Perm (Fin n)) (k : ℕ) :
    HasFibSuffix ω k ↔
      k ≤ n ∧
        (∀ i : Fin n, n - k ≤ i.val → n - k ≤ (ω i).val) ∧
        (∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ (ω r < ω i ∧ ω i < ω j)) ∧
        (∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ (ω j < ω r ∧ ω r < ω i)) ∧
        (∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ (ω r < ω j ∧ ω j < ω i)) := by
  constructor
  · rintro ⟨hk, α, τ, hτ, rfl⟩
    have hval : ∀ (i : Fin n) (_ : n - k ≤ i.val),
        (castPerm (Nat.sub_add_cancel hk) (permDirectSum α τ) i).val =
          n - k + (τ ⟨i.val - (n - k), by have := i.isLt; omega⟩).val := fun i hi ↦ by
      rw [val_castPerm, val_permDirectSum_ge α τ (by simp only [Fin.val_cast]; exact hi)]; rfl
    rcases mem_avFib_iff.mp hτ with ⟨h231, h312, h321⟩
    simp only [Fin.lt_def]
    refine ⟨hk, fun i hi ↦ by rw [hval i hi]; omega,
      triple_suffix_mp hk hval (R := fun a b c ↦ c < a ∧ a < b)
        (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩)
        (fun a b c hab hbc ⟨h1, h2⟩ ↦ (avoidsPattern_perm231_iff τ).mp h231 a b c hab hbc
          ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩),
      triple_suffix_mp hk hval (R := fun a b c ↦ b < c ∧ c < a)
        (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩)
        (fun a b c hab hbc ⟨h1, h2⟩ ↦ (avoidsPattern_perm312_iff τ).mp h312 a b c hab hbc
          ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩),
      triple_suffix_mp hk hval (R := fun a b c ↦ c < b ∧ b < a)
        (fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩)
        (fun a b c hab hbc ⟨h1, h2⟩ ↦ (avoidsPattern_perm321_iff τ).mp h321 a b c hab hbc
          ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩)⟩
  · rintro ⟨hk, hval, h231, h312, h321⟩
    let σ := castPerm (Nat.sub_add_cancel hk).symm ω
    have hR : ∀ j : Fin k, n - k ≤ (σ (Fin.natAdd (n - k) j)).val := fun j ↦ by
      rw [val_castPerm]; exact hval _ (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)
    have hL := split_left_lt_of_right_ge σ hR
    let α := splitPermLeft (n - k) k σ hL hR
    let τ := splitPermRight (n - k) k σ hL hR
    have hlift (a : Fin k) : (τ a).val + (n - k) = (ω ⟨n - k + a.val, by omega⟩).val := by
      rw [val_splitPermRight, val_castPerm]
      have hge := hval ⟨n - k + a.val, by omega⟩ (by dsimp; omega)
      change (ω ⟨n - k + a.val, by omega⟩).val - (n - k) + (n - k) = _
      omega
    simp only [Fin.lt_def] at h231 h312 h321
    have hτ : τ ∈ avFib k := by
      rw [mem_avFib_iff, avoidsPattern_perm231_iff, avoidsPattern_perm312_iff,
        avoidsPattern_perm321_iff]
      refine ⟨fun a b c hab hbc ⟨h1, h2⟩ ↦ ?_, fun a b c hab hbc ⟨h1, h2⟩ ↦ ?_,
          fun a b c hab hbc ⟨h1, h2⟩ ↦ ?_⟩ <;> simp only [Fin.lt_def] at h1 h2
      · exact triple_suffix_mpr hk hlift (R := fun a b c ↦ c < a ∧ a < b)
          (fun ⟨x, y⟩ ↦ ⟨by omega, by omega⟩) h231 a b c hab hbc ⟨h1, h2⟩
      · exact triple_suffix_mpr hk hlift (R := fun a b c ↦ b < c ∧ c < a)
          (fun ⟨x, y⟩ ↦ ⟨by omega, by omega⟩) h312 a b c hab hbc ⟨h1, h2⟩
      · exact triple_suffix_mpr hk hlift (R := fun a b c ↦ c < b ∧ b < a)
          (fun ⟨x, y⟩ ↦ ⟨by omega, by omega⟩) h321 a b c hab hbc ⟨h1, h2⟩
    refine ⟨hk, α, τ, hτ, ?_⟩
    rw [permDirectSum_splitPerm, castPerm_castPerm, castPerm_rfl]

/-- Computable decidability of `HasFibSuffix ω k`. -/
instance instDecidableHasFibSuffix {n : ℕ} (ω : Perm (Fin n)) (k : ℕ) :
    Decidable (HasFibSuffix ω k) :=
  let _ : Decidable
      (∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ (ω r < ω i ∧ ω i < ω j)) :=
    inferInstance
  let _ : Decidable
      (∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ (ω j < ω r ∧ ω r < ω i)) :=
    inferInstance
  let _ : Decidable
      (∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ (ω r < ω j ∧ ω j < ω i)) :=
    inferInstance
  decidable_of_iff _ (hasFibSuffix_iff_suffix_avFib ω k).symm

/-- Every permutation has a trivial Fibonacci suffix of length `0`. -/
@[simp] theorem hasFibSuffix_zero {n : ℕ} (ω : Perm (Fin n)) : HasFibSuffix ω 0 := by
  rw [hasFibSuffix_iff_suffix_avFib, Nat.sub_zero]
  refine ⟨Nat.zero_le n, fun i hi ↦ ?_, fun i _ _ hi _ _ ↦ ?_, fun i _ _ hi _ _ ↦ ?_,
    fun i _ _ hi _ _ ↦ ?_⟩ <;> exact absurd i.isLt (Nat.not_lt.mpr hi)

/-- `ω : Perm (Fin n)` has a Fibonacci suffix of full length `n` iff `ω ∈ avFib n`. -/
@[simp] theorem hasFibSuffix_self_iff {n : ℕ} (ω : Perm (Fin n)) :
    HasFibSuffix ω n ↔ ω ∈ avFib n := by
  constructor
  · rintro ⟨_, α, τ, hτ, rfl⟩
    rw [castPerm_mem_avFib_iff, permDirectSum_mem_avFib_iff]
    refine ⟨?_, hτ⟩
    rw [← castPerm_mem_avFib_iff (Nat.sub_self n) α,
      Subsingleton.elim (castPerm (Nat.sub_self n) α) 1]
    exact one_mem_avFib 0
  · intro hω
    refine ⟨le_rfl, 1, ω, hω, ?_⟩
    ext i; rw [val_castPerm, val_permDirectSum_ge (1 : Perm (Fin (n - n))) ω
      (by simp only [Fin.val_cast, Nat.sub_self, Nat.zero_le])]
    simp

/-- `HasFibSuffix` is invariant under length-preserving casts `castPerm h`. -/
@[simp] theorem hasFibSuffix_castPerm_iff {m n k : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    HasFibSuffix (castPerm h ω) k ↔ HasFibSuffix ω k := by
  subst h; simp

/-- A direct sum `α ⊕ τ` with `τ ∈ avFib t` has a Fibonacci suffix of length `t`. -/
theorem hasFibSuffix_of_permDirectSum {m t : ℕ} (α : Perm (Fin m)) {τ : Perm (Fin t)}
    (hτ : τ ∈ avFib t) : HasFibSuffix (permDirectSum α τ) t := by
  have hk : t ≤ m + t := Nat.le_add_left t m
  have hm : m = m + t - t := (Nat.add_sub_cancel m t).symm
  refine ⟨hk, castPerm hm α, τ, hτ, ?_⟩
  ext i; rw [val_castPerm]
  by_cases hi : i.val < m
  · rw [val_permDirectSum_lt α τ hi,
      val_permDirectSum_lt _ _ (by simp only [Fin.val_cast]; omega), val_castPerm]
    rfl
  · have hge := Nat.not_lt.mp hi
    rw [val_permDirectSum_ge α τ hge,
      val_permDirectSum_ge _ _ (by simp only [Fin.val_cast]; omega)]
    congr 1; simp

/-- If position `i ≥ n - k` maps to `(ω i).val < n - k`, then `¬ HasFibSuffix ω k`. -/
theorem not_hasFibSuffix_of_lt_val_at {n k : ℕ} {ω : Perm (Fin n)} (i : Fin n)
    (hi : n - k ≤ i.val) (hval : (ω i).val < n - k) : ¬ HasFibSuffix ω k := by
  intro h; have h1 := (hasFibSuffix_iff_suffix_avFib ω k).mp h |>.2.1 i hi; omega

/-- If indices `n - k ≤ i < j < r` realize `231`, then `¬ HasFibSuffix ω k`. -/
theorem not_hasFibSuffix_of_perm231 {n k : ℕ} {ω : Perm (Fin n)} {i j r : Fin n}
    (hi : n - k ≤ i.val) (hij : i < j) (hjr : j < r) (h1 : ω r < ω i) (h2 : ω i < ω j) :
    ¬ HasFibSuffix ω k := fun h ↦
  (hasFibSuffix_iff_suffix_avFib ω k).mp h |>.2.2.1 i j r hi hij hjr ⟨h1, h2⟩

/-- If indices `n - k ≤ i < j < r` realize `312`, then `¬ HasFibSuffix ω k`. -/
theorem not_hasFibSuffix_of_perm312 {n k : ℕ} {ω : Perm (Fin n)} {i j r : Fin n}
    (hi : n - k ≤ i.val) (hij : i < j) (hjr : j < r) (h1 : ω j < ω r) (h2 : ω r < ω i) :
    ¬ HasFibSuffix ω k := fun h ↦
  (hasFibSuffix_iff_suffix_avFib ω k).mp h |>.2.2.2.1 i j r hi hij hjr ⟨h1, h2⟩

/-- If indices `n - k ≤ i < j < r` realize `321`, then `¬ HasFibSuffix ω k`. -/
theorem not_hasFibSuffix_of_perm321 {n k : ℕ} {ω : Perm (Fin n)} {i j r : Fin n}
    (hi : n - k ≤ i.val) (hij : i < j) (hjr : j < r) (h1 : ω r < ω j) (h2 : ω j < ω i) :
    ¬ HasFibSuffix ω k := fun h ↦
  (hasFibSuffix_iff_suffix_avFib ω k).mp h |>.2.2.2.2 i j r hi hij hjr ⟨h1, h2⟩

/-- Maximum length of a value-consecutive Fibonacci suffix of `ω : Perm (Fin n)`. -/
def fibStat {n : ℕ} (ω : Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter (HasFibSuffix ω)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hasFibSuffix_zero ω⟩⟩

/-- Definitional unfolding of `fibStat`. -/
theorem fibStat_def {n : ℕ} (ω : Perm (Fin n)) :
    fibStat ω = ((Finset.range (n + 1)).filter (HasFibSuffix ω)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),
        hasFibSuffix_zero ω⟩⟩ := by rfl

/-- The statistic `fibStat ω` never exceeds the permutation length `n`. -/
theorem fibStat_le {n : ℕ} (ω : Perm (Fin n)) : fibStat ω ≤ n :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

/-- Every permutation `ω` has a Fibonacci suffix of length `fibStat ω`. -/
theorem hasFibSuffix_fibStat {n : ℕ} (ω : Perm (Fin n)) : HasFibSuffix ω (fibStat ω) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

/-- Any valid Fibonacci suffix length `k` satisfies `k ≤ fibStat ω`. -/
theorem le_fibStat_of_hasFibSuffix {n k : ℕ} {ω : Perm (Fin n)} (hk : HasFibSuffix ω k) :
    k ≤ fibStat ω := by
  have hkn : k ≤ n := (hasFibSuffix_iff_suffix_avFib ω k).mp hk |>.1
  exact Finset.le_max' _ k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hk⟩)

/-- Characterization of `fibStat ω = k` as `HasFibSuffix ω k` together with maximality. -/
theorem fibStat_eq_iff {n k : ℕ} (ω : Perm (Fin n)) :
    fibStat ω = k ↔ HasFibSuffix ω k ∧ ∀ m, k < m → ¬ HasFibSuffix ω m := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨hasFibSuffix_fibStat ω, fun m hm hs ↦
      Nat.not_lt.mpr (le_fibStat_of_hasFibSuffix hs) hm⟩
  · rintro ⟨hk, hmax⟩
    refine le_antisymm ?_ (le_fibStat_of_hasFibSuffix hk)
    by_contra hlt
    exact hmax (fibStat ω) (Nat.not_le.mp hlt) (hasFibSuffix_fibStat ω)

/-- No suffix length strictly greater than `fibStat ω` satisfies `HasFibSuffix`. -/
theorem not_hasFibSuffix_of_fibStat_lt {n k : ℕ} {ω : Perm (Fin n)} (hk : fibStat ω < k) :
    ¬ HasFibSuffix ω k :=
  ((fibStat_eq_iff ω).mp rfl).2 k hk

/-- Every permutation of length `0` has `fibStat ω = 0`. -/
@[simp] theorem fibStat_zero (ω : Perm (Fin 0)) : fibStat ω = 0 :=
  Nat.eq_zero_of_le_zero (fibStat_le ω)

/-- `fibStat ω = n` if and only if `ω` is a Fibonacci permutation. -/
@[simp] theorem fibStat_eq_self_iff {n : ℕ} (ω : Perm (Fin n)) : fibStat ω = n ↔ ω ∈ avFib n := by
  refine ⟨fun h ↦ (hasFibSuffix_self_iff ω).mp ?_, fun h ↦ ?_⟩
  · exact Eq.mp (congrArg (HasFibSuffix ω) h) (hasFibSuffix_fibStat ω)
  · exact le_antisymm (fibStat_le ω) (le_fibStat_of_hasFibSuffix ((hasFibSuffix_self_iff ω).mpr h))

/-- Every Fibonacci permutation of length `n` satisfies `fibStat ω = n`. -/
theorem fibStat_eq_of_avFib {n : ℕ} {ω : Perm (Fin n)} (hω : ω ∈ avFib n) : fibStat ω = n :=
  (fibStat_eq_self_iff ω).mpr hω

/-- Any non-Fibonacci permutation of length `n` satisfies `fibStat ω < n`. -/
theorem fibStat_lt_of_not_mem_avFib {n : ℕ} {ω : Perm (Fin n)} (hω : ω ∉ avFib n) :
    fibStat ω < n :=
  lt_of_le_of_ne (fibStat_le ω) fun h ↦ hω ((fibStat_eq_self_iff ω).mp h)

/-- The identity permutation on `Fin n` has `fibStat 1 = n`. -/
@[simp] theorem fibStat_one (n : ℕ) : fibStat (1 : Perm (Fin n)) = n :=
  fibStat_eq_of_avFib (one_mem_avFib n)

/-- `fibStat` is invariant under length-preserving casts `castPerm h`. -/
@[simp] theorem fibStat_castPerm {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    fibStat (castPerm h ω) = fibStat ω := by
  subst h; simp

end FibSuffixAndStat

/-! ### 2. Direct sums, glued blocks, and concrete examples -/

section DirectSumsAndBlocks

private lemma triple_permDirectSum_suffix_iff {R : ℕ → ℕ → ℕ → Prop}
    (hlt : ∀ {a b c : ℕ}, R a b c → c < a)
    (hshift : ∀ d {a b c : ℕ}, R (d + a) (d + b) (d + c) ↔ R a b c)
    {m t d : ℕ} (hd : d ≤ m) (α : Perm (Fin m)) (τ : Perm (Fin t))
    (hτ : ∀ i j r : Fin t, i < j → j < r → ¬ R (τ i).val (τ j).val (τ r).val) :
    (∀ i j r : Fin (m + t), (m + t) - (d + t) ≤ i.val → i < j → j < r →
      ¬ R (permDirectSum α τ i).val (permDirectSum α τ j).val (permDirectSum α τ r).val) ↔
      (∀ i j r : Fin m, m - d ≤ i.val → i < j → j < r →
        ¬ R (α i).val (α j).val (α r).val) := by
  have hsub : (m + t) - (d + t) = m - d := by omega
  constructor
  · intro h i j r hi hij hjr hR
    have h' := h (Fin.castAdd t i) (Fin.castAdd t j) (Fin.castAdd t r)
      (by simp only [Fin.val_castAdd]; omega) ((Fin.strictMono_castAdd t).lt_iff_lt.mpr hij)
      ((Fin.strictMono_castAdd t).lt_iff_lt.mpr hjr)
    simp only [permDirectSum_castAdd, Fin.val_castAdd] at h'; exact h' hR
  · intro hα i j r hi hij hjr hR
    rw [hsub] at hi
    by_cases hr : r.val < m
    · have hi' := Nat.lt_trans (hij.trans hjr) hr; have hj' := Nat.lt_trans hjr hr
      rw [val_permDirectSum_lt α τ hi', val_permDirectSum_lt α τ hj',
        val_permDirectSum_lt α τ hr] at hR
      exact hα ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ ⟨r.val, hr⟩ hi hij hjr hR
    · have hrm := Nat.not_lt.mp hr
      by_cases him : i.val < m
      · have hlt' := hlt hR
        rw [val_permDirectSum_lt α τ him, val_permDirectSum_ge α τ hrm] at hlt'
        have := (α ⟨i.val, him⟩).isLt; omega
      · have him' := Nat.not_lt.mp him
        have hjm' := him'.trans (le_of_lt hij)
        rw [val_permDirectSum_ge α τ him', val_permDirectSum_ge α τ hjm',
          val_permDirectSum_ge α τ hrm, hshift m] at hR
        exact hτ ⟨i.val - m, by have := i.isLt; omega⟩ ⟨j.val - m, by have := j.isLt; omega⟩
          ⟨r.val - m, by have := r.isLt; omega⟩
          (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) hR

/-- Extending a permutation on the right by a Fibonacci permutation `τ ∈ avFib t` shifts valid
suffix lengths by `t`: `HasFibSuffix (α ⊕ τ) (d + t) ↔ HasFibSuffix α d`. -/
theorem hasFibSuffix_permDirectSum_add_of_mem_avFib {m t d : ℕ} (α : Perm (Fin m))
    {τ : Perm (Fin t)} (hτ : τ ∈ avFib t) :
    HasFibSuffix (permDirectSum α τ) (d + t) ↔ HasFibSuffix α d := by
  by_cases hd : d ≤ m
  · have hsub : (m + t) - (d + t) = m - d := by omega
    rw [hasFibSuffix_iff_suffix_avFib, hasFibSuffix_iff_suffix_avFib]
    rcases mem_avFib_iff.mp hτ with ⟨h231, h312, h321⟩
    have hv : (∀ i : Fin (m + t), (m + t) - (d + t) ≤ i.val →
        (m + t) - (d + t) ≤ (permDirectSum α τ i).val) ↔
        (∀ i : Fin m, m - d ≤ i.val → m - d ≤ (α i).val) := by
      rw [hsub]; constructor
      · intro h i hi
        have h' := h (Fin.castAdd t i) (by simpa using hi)
        rwa [permDirectSum_castAdd, Fin.val_castAdd] at h'
      · intro h i hi
        by_cases him : i.val < m
        · rw [val_permDirectSum_lt α τ him]; exact h ⟨i.val, him⟩ hi
        · rw [val_permDirectSum_ge α τ (Nat.not_lt.mp him)]; omega
    have t231 := triple_permDirectSum_suffix_iff (R := fun a b c ↦ c < a ∧ a < b)
      (fun h ↦ h.1) (fun _ ↦ by omega) hd α τ ((avoidsPattern_perm231_iff τ).mp h231)
    have t312 := triple_permDirectSum_suffix_iff (R := fun a b c ↦ b < c ∧ c < a)
      (fun h ↦ h.2) (fun _ ↦ by omega) hd α τ ((avoidsPattern_perm312_iff τ).mp h312)
    have t321 := triple_permDirectSum_suffix_iff (R := fun a b c ↦ c < b ∧ b < a)
      (fun h ↦ h.1.trans h.2) (fun _ ↦ by omega) hd α τ ((avoidsPattern_perm321_iff τ).mp h321)
    simp only [Fin.lt_def] at t231 t312 t321 ⊢
    constructor
    · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨hd, hv.mp h1, t231.mp h2, t312.mp h3, t321.mp h4⟩
    · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨by omega, hv.mpr h1, t231.mpr h2, t312.mpr h3, t321.mpr h4⟩
  · constructor
    · intro h; exact absurd ((hasFibSuffix_iff_suffix_avFib _ _).mp h).1 (by omega)
    · intro h; exact absurd ((hasFibSuffix_iff_suffix_avFib _ _).mp h).1 hd

/-- Direct sum on the right with a Fibonacci permutation `τ ∈ avFib t` adds `t` to `fibStat`. -/
theorem fibStat_permDirectSum_of_mem_avFib {m t : ℕ} (α : Perm (Fin m)) {τ : Perm (Fin t)}
    (hτ : τ ∈ avFib t) : fibStat (permDirectSum α τ) = fibStat α + t := by
  have h1 : fibStat α + t ≤ fibStat (permDirectSum α τ) := le_fibStat_of_hasFibSuffix <|
    (hasFibSuffix_permDirectSum_add_of_mem_avFib α hτ).mpr (hasFibSuffix_fibStat α)
  have ht : t ≤ fibStat (permDirectSum α τ) :=
    le_fibStat_of_hasFibSuffix (hasFibSuffix_of_permDirectSum α hτ)
  have hlen := fibStat_le (permDirectSum α τ)
  have hsub : HasFibSuffix α (fibStat (permDirectSum α τ) - t) :=
    (hasFibSuffix_permDirectSum_add_of_mem_avFib α hτ).mp <| by
      rw [Nat.sub_add_cancel ht]; exact hasFibSuffix_fibStat (permDirectSum α τ)
  have h2 := le_fibStat_of_hasFibSuffix hsub
  omega

/-- Direct sum with `1 : Perm (Fin 1)` on the right increases `fibStat` by `1`. -/
@[simp] theorem fibStat_permDirectSum_one_right {m : ℕ} (τ : Perm (Fin m)) :
    fibStat (permDirectSum τ (1 : Perm (Fin 1))) = fibStat τ + 1 :=
  fibStat_permDirectSum_of_mem_avFib τ (one_mem_avFib 1)

/-- Direct sum with `Fin.revPerm : Perm (Fin 2)` on the right increases `fibStat` by `2`. -/
@[simp] theorem fibStat_permDirectSum_revPerm_right {m : ℕ} (τ : Perm (Fin m)) :
    fibStat (permDirectSum τ (Fin.revPerm : Perm (Fin 2))) = fibStat τ + 2 :=
  fibStat_permDirectSum_of_mem_avFib τ revPerm_fin_two_mem_avFib

private lemma triple_permDirectSum_le_iff {R : ℕ → ℕ → ℕ → Prop}
    (hshift : ∀ d {a b c : ℕ}, R (d + a) (d + b) (d + c) ↔ R a b c)
    {m n k : ℕ} (α : Perm (Fin m)) (ω : Perm (Fin n)) :
    (∀ i j r : Fin (m + n), m + (n - k) ≤ i.val → i < j → j < r →
      ¬ R (permDirectSum α ω i).val (permDirectSum α ω j).val (permDirectSum α ω r).val) ↔
      (∀ i j r : Fin n, n - k ≤ i.val → i < j → j < r → ¬ R (ω i).val (ω j).val (ω r).val) := by
  constructor
  · intro h i j r hi hij hjr hR
    refine h (Fin.natAdd m i) (Fin.natAdd m j) (Fin.natAdd m r)
      (by simp only [Fin.val_natAdd]; omega) ((Fin.natAdd_lt_natAdd_iff m).mpr hij)
      ((Fin.natAdd_lt_natAdd_iff m).mpr hjr) ?_
    simpa only [permDirectSum_natAdd, Fin.val_natAdd, hshift m] using hR
  · intro h i j r hi hij hjr hR
    have hj := hi.trans (le_of_lt hij); have hr := hj.trans (le_of_lt hjr)
    have lift (x : Fin (m + n)) (hx : m + (n - k) ≤ x.val) :
        (permDirectSum α ω x).val = m + (ω ⟨x.val - m, by have := x.isLt; omega⟩).val :=
      val_permDirectSum_ge α ω (by omega)
    rw [lift i hi, lift j hj, lift r hr, hshift m] at hR
    exact h ⟨i.val - m, by have := i.isLt; omega⟩ ⟨j.val - m, by have := j.isLt; omega⟩
      ⟨r.val - m, by have := r.isLt; omega⟩ (by dsimp; omega)
      (Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp; omega))
      (Fin.lt_def.mpr (by have : j.val < r.val := hjr; dsimp; omega)) hR

private lemma hasFibSuffix_permDirectSum_le_iff {m n k : ℕ} (hk : k ≤ n)
    (α : Perm (Fin m)) (ω : Perm (Fin n)) :
    HasFibSuffix (permDirectSum α ω) k ↔ HasFibSuffix ω k := by
  have hsub : (m + n) - k = m + (n - k) := by omega
  rw [hasFibSuffix_iff_suffix_avFib, hasFibSuffix_iff_suffix_avFib, hsub]
  have hv : (∀ i : Fin (m + n), m + (n - k) ≤ i.val → m + (n - k) ≤ (permDirectSum α ω i).val) ↔
      (∀ i : Fin n, n - k ≤ i.val → n - k ≤ (ω i).val) := by
    constructor
    · intro h i hi
      have h' := h (Fin.natAdd m i) (by simp only [Fin.val_natAdd]; omega)
      rw [permDirectSum_natAdd, Fin.val_natAdd] at h'; omega
    · intro h i hi
      rw [val_permDirectSum_ge α ω (by omega)]
      have := h ⟨i.val - m, by have := i.isLt; omega⟩ (by dsimp; omega); omega
  have t231 := triple_permDirectSum_le_iff (R := fun a b c ↦ c < a ∧ a < b) (k := k)
    (fun _ ↦ by omega) α ω
  have t312 := triple_permDirectSum_le_iff (R := fun a b c ↦ b < c ∧ c < a) (k := k)
    (fun _ ↦ by omega) α ω
  have t321 := triple_permDirectSum_le_iff (R := fun a b c ↦ c < b ∧ b < a) (k := k)
    (fun _ ↦ by omega) α ω
  simp only [Fin.lt_def] at t231 t312 t321 ⊢
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨hk, hv.mp h1, t231.mp h2, t312.mp h3, t321.mp h4⟩
  · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨by omega, hv.mpr h1, t231.mpr h2, t312.mpr h3, t321.mpr h4⟩

/-- Prepending any prefix `α` on the left of a non-Fibonacci permutation `ω` preserves `fibStat`. -/
theorem fibStat_permDirectSum_of_not_mem_avFib {m n : ℕ} (α : Perm (Fin m)) {ω : Perm (Fin n)}
    (hω : ω ∉ avFib n) : fibStat (permDirectSum α ω) = fibStat ω := by
  have h1 : fibStat ω ≤ fibStat (permDirectSum α ω) :=
    le_fibStat_of_hasFibSuffix ((hasFibSuffix_permDirectSum_le_iff (fibStat_le ω) α ω).mpr
      (hasFibSuffix_fibStat ω))
  have hle : fibStat (permDirectSum α ω) ≤ n := by
    by_contra hlt; have hk := Nat.not_le.mp hlt
    have hs := hasFibSuffix_fibStat (permDirectSum α ω)
    have hkn : fibStat (permDirectSum α ω) ≤ m + n := fibStat_le _
    have hlt_lift {a b : Fin n} (hab : ω a < ω b) :
        permDirectSum α ω (Fin.natAdd m a) < permDirectSum α ω (Fin.natAdd m b) := by
      rw [Fin.lt_def] at hab ⊢; simp only [permDirectSum_natAdd, Fin.val_natAdd]; omega
    rw [mem_avFib_iff] at hω; push Not at hω
    by_cases h231 : ω.AvoidsPattern perm231
    · by_cases h312 : ω.AvoidsPattern perm312
      · have h321 := (avoidsPattern_perm321_iff ω).not.mp (hω h231 h312); push Not at h321
        rcases h321 with ⟨i, j, r, hij, hjr, h1', h2'⟩
        exact not_hasFibSuffix_of_perm321 (by simp only [Fin.val_natAdd]; omega)
          ((Fin.natAdd_lt_natAdd_iff m).mpr hij) ((Fin.natAdd_lt_natAdd_iff m).mpr hjr)
          (hlt_lift h1') (hlt_lift h2') hs
      · have h312' := (avoidsPattern_perm312_iff ω).not.mp h312; push Not at h312'
        rcases h312' with ⟨i, j, r, hij, hjr, h1', h2'⟩
        exact not_hasFibSuffix_of_perm312 (by simp only [Fin.val_natAdd]; omega)
          ((Fin.natAdd_lt_natAdd_iff m).mpr hij) ((Fin.natAdd_lt_natAdd_iff m).mpr hjr)
          (hlt_lift h1') (hlt_lift h2') hs
    · have h231' := (avoidsPattern_perm231_iff ω).not.mp h231; push Not at h231'
      rcases h231' with ⟨i, j, r, hij, hjr, h1', h2'⟩
      exact not_hasFibSuffix_of_perm231 (by simp only [Fin.val_natAdd]; omega)
        ((Fin.natAdd_lt_natAdd_iff m).mpr hij) ((Fin.natAdd_lt_natAdd_iff m).mpr hjr)
        (hlt_lift h1') (hlt_lift h2') hs
  have h2 := le_fibStat_of_hasFibSuffix
    ((hasFibSuffix_permDirectSum_le_iff hle α ω).mp (hasFibSuffix_fibStat (permDirectSum α ω)))
  exact le_antisymm h2 h1

private lemma perm321Block_not_mem_avFib : perm321Block ∉ avFib 3 := by
  intro h; exact (avoidsPattern_perm321_iff perm321Block).mp (mem_avFib_iff.mp h).2.2
    0 1 2 (by decide) (by decide) (by simp [Fin.lt_def])

private lemma perm312Block_not_mem_avFib : perm312Block ∉ avFib 3 := by
  intro h; rcases val_perm312Block with ⟨h0, h1, h2⟩
  exact (avoidsPattern_perm312_iff perm312Block).mp (mem_avFib_iff.mp h).2.1
    0 1 2 (by decide) (by decide) (by simp [Fin.lt_def, h0, h1, h2])

/-- The block `perm321Block` has `fibStat perm321Block = 0`. -/
@[simp] theorem fibStat_perm321Block : fibStat perm321Block = 0 := by
  have hle := fibStat_le perm321Block
  by_contra hne
  have hs := hasFibSuffix_fibStat perm321Block
  rcases (by omega : fibStat perm321Block = 1 ∨ fibStat perm321Block = 2 ∨
      fibStat perm321Block = 3) with h1 | h2 | h3
  · rw [h1] at hs
    exact not_hasFibSuffix_of_lt_val_at 2 (by decide) (by simp) hs
  · rw [h2] at hs
    exact not_hasFibSuffix_of_lt_val_at 2 (by decide) (by simp) hs
  · exact perm321Block_not_mem_avFib ((fibStat_eq_self_iff perm321Block).mp h3)

/-- The block `perm312Block` has `fibStat perm312Block = 0`. -/
@[simp] theorem fibStat_perm312Block : fibStat perm312Block = 0 := by
  rcases val_perm312Block with ⟨_, h1v, h2v⟩
  have hle := fibStat_le perm312Block
  by_contra hne
  have hs := hasFibSuffix_fibStat perm312Block
  rcases (by omega : fibStat perm312Block = 1 ∨ fibStat perm312Block = 2 ∨
      fibStat perm312Block = 3) with h1 | h2 | h3
  · rw [h1] at hs
    exact not_hasFibSuffix_of_lt_val_at 2 (by decide) (by omega) hs
  · rw [h2] at hs
    exact not_hasFibSuffix_of_lt_val_at 1 (by decide) (by omega) hs
  · exact perm312Block_not_mem_avFib ((fibStat_eq_self_iff perm312Block).mp h3)

/-- `fibStat (1_m ⊕ 321) = 0`. -/
@[simp] theorem fibStat_one_permDirectSum_perm321Block (m : ℕ) :
    fibStat (permDirectSum (1 : Perm (Fin m)) perm321Block) = 0 := by
  rw [fibStat_permDirectSum_of_not_mem_avFib _ perm321Block_not_mem_avFib, fibStat_perm321Block]

/-- `fibStat (1_m ⊕ 312) = 0`. -/
@[simp] theorem fibStat_one_permDirectSum_perm312Block (m : ℕ) :
    fibStat (permDirectSum (1 : Perm (Fin m)) perm312Block) = 0 := by
  rw [fibStat_permDirectSum_of_not_mem_avFib _ perm312Block_not_mem_avFib, fibStat_perm312Block]

/-- Exact value of `fibStat` on `glueA1Block`: `fibStat (glueA1Block h τ) = t` for `τ ∈ avFib t`.
-/
@[simp] theorem fibStat_glueA1Block {n m t : ℕ} (h : m + 3 + t = n) {τ : Perm (Fin t)}
    (hτ : τ ∈ avFib t) : fibStat (glueA1Block h τ) = t := by
  rw [glueA1Block_def, fibStat_castPerm, fibStat_permDirectSum_of_mem_avFib _ hτ,
    fibStat_one_permDirectSum_perm321Block, zero_add]

/-- Exact value of `fibStat` on `glueA2Block`: `fibStat (glueA2Block h τ) = t` for `τ ∈ avFib t`.
-/
@[simp] theorem fibStat_glueA2Block {n m t : ℕ} (h : m + 3 + t = n) {τ : Perm (Fin t)}
    (hτ : τ ∈ avFib t) : fibStat (glueA2Block h τ) = t := by
  rw [glueA2Block_def, fibStat_castPerm, fibStat_permDirectSum_of_mem_avFib _ hτ,
    fibStat_one_permDirectSum_perm312Block, zero_add]

/-- `fibStat (revPerm_m ⊖ 1) = 0` whenever `2 ≤ m`. -/
theorem fibStat_permSkewSum_revPerm_one {m : ℕ} (hm : 2 ≤ m) :
    fibStat (permSkewSum (Fin.revPerm : Perm (Fin m)) (1 : Perm (Fin 1))) = 0 := by
  set β := permSkewSum (Fin.revPerm : Perm (Fin m)) (1 : Perm (Fin 1))
  have hle := fibStat_le β
  by_contra hne
  have hs := hasFibSuffix_fibStat β
  by_cases hfull : fibStat β = m + 1
  · have hmem : β ∈ avFib (m + 1) := (fibStat_eq_self_iff β).mp hfull
    have hv (i : ℕ) (hi : i ≤ m) : (β ⟨i, by omega⟩).val = m - i := by
      by_cases him : i < m
      · rw [val_permSkewSum_lt _ _ (by dsimp; exact him)]
        simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      · have hieq : i = m := by omega
        subst hieq
        rw [val_permSkewSum_ge _ _ (by dsimp; omega)]; simp
    refine (avoidsPattern_perm321_iff β).mp (mem_avFib_iff.mp hmem).2.2
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) ⟨?_, ?_⟩
    · rw [Fin.lt_def, hv 2 (by omega), hv 1 (by omega)]; omega
    · rw [Fin.lt_def, hv 1 (by omega), hv 0 (by omega)]; omega
  · have hlt : fibStat β ≤ m := by omega
    refine not_hasFibSuffix_of_lt_val_at ⟨m, by omega⟩ (by dsimp; omega) ?_ hs
    rw [val_permSkewSum_ge _ _ (by dsimp; omega)]; dsimp; omega

/-- `fibStat (1_m ⊖ 1) = 0` whenever `2 ≤ m`. -/
theorem fibStat_permSkewSum_one_one {m : ℕ} (hm : 2 ≤ m) :
    fibStat (permSkewSum (1 : Perm (Fin m)) (1 : Perm (Fin 1))) = 0 := by
  set β := permSkewSum (1 : Perm (Fin m)) (1 : Perm (Fin 1))
  have hle := fibStat_le β
  by_contra hne
  have hs := hasFibSuffix_fibStat β
  by_cases hfull : fibStat β = m + 1
  · have hmem : β ∈ avFib (m + 1) := (fibStat_eq_self_iff β).mp hfull
    have hv (i : ℕ) (hi : i < m) : (β ⟨i, by omega⟩).val = i + 1 :=
      val_permSkewSum_lt _ _ (by dsimp; exact hi)
    refine (avoidsPattern_perm231_iff β).mp (mem_avFib_iff.mp hmem).1
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) ⟨?_, ?_⟩
    · rw [Fin.lt_def, val_permSkewSum_ge _ _ (by dsimp; omega), hv 0 (by omega)]
      simp only [Perm.coe_one, id_eq]; dsimp; omega
    · rw [Fin.lt_def, hv 0 (by omega), hv 1 (by omega)]; omega
  · have hlt : fibStat β ≤ m := by omega
    refine not_hasFibSuffix_of_lt_val_at ⟨m, by omega⟩ (by dsimp; omega) ?_ hs
    rw [val_permSkewSum_ge _ _ (by dsimp; omega)]; dsimp; omega

/-- Exact value of `fibStat` on `glueB1Block`: `fibStat (glueB1Block h σ) = t` when `2 ≤ m` and
`σ ∈ avFib t`. -/
@[simp] theorem fibStat_glueB1Block {n m t : ℕ} (h : m + 1 + t = n) (hm : 2 ≤ m)
    {σ : Perm (Fin t)} (hσ : σ ∈ avFib t) : fibStat (glueB1Block h σ) = t := by
  rw [glueB1Block_def, fibStat_castPerm, fibStat_permDirectSum_of_mem_avFib _ hσ,
    fibStat_permSkewSum_revPerm_one hm, zero_add]

/-- Exact value of `fibStat` on `glueB2Block`: `fibStat (glueB2Block h σ) = t` when `2 ≤ m` and
`σ ∈ avFib t`. -/
@[simp] theorem fibStat_glueB2Block {n m t : ℕ} (h : m + 1 + t = n) (hm : 2 ≤ m)
    {σ : Perm (Fin t)} (hσ : σ ∈ avFib t) : fibStat (glueB2Block h σ) = t := by
  rw [glueB2Block_def, fibStat_castPerm, fibStat_permDirectSum_of_mem_avFib _ hσ,
    fibStat_permSkewSum_one_one hm, zero_add]

/-- Concrete example: `fibStat (321) = 0`. -/
theorem fibStat_example_321 :
    fibStat (permOfList [3, 2, 1] (by decide) (by decide) (by decide)) = 0 := by
  set ω := permOfList [3, 2, 1] (by decide) (by decide) (by decide)
  have hv (x : Fin 3) : (ω x).val = [3, 2, 1][x.val] - 1 := by rw [val_permOfList]
  have hle : fibStat ω ≤ 3 := fibStat_le ω
  by_contra hne; have hs := hasFibSuffix_fibStat ω
  rcases (by omega : fibStat ω = 1 ∨ fibStat ω = 2 ∨ fibStat ω = 3) with h1 | h2 | h3
  · rw [h1] at hs; exact not_hasFibSuffix_of_lt_val_at 2 (by decide) (by rw [hv]; decide) hs
  · rw [h2] at hs; exact not_hasFibSuffix_of_lt_val_at 2 (by decide) (by rw [hv]; decide) hs
  · rw [h3] at hs
    exact not_hasFibSuffix_of_perm321 (i := 0) (j := 1) (r := 2) (by decide) (by decide)
      (by decide) (Fin.lt_def.mpr (by rw [hv, hv]; decide))
      (Fin.lt_def.mpr (by rw [hv, hv]; decide)) hs

private lemma fin3_strict_triple {a b c : Fin 3} :
    a < b → b < c → a = 0 ∧ b = 1 ∧ c = 2 := by
  decide +revert

/-- Concrete example: `fibStat (2341657) = 3`. -/
theorem fibStat_example_2341657 :
    fibStat (permOfList [2, 3, 4, 1, 6, 5, 7] (by decide) (by decide) (by decide)) = 3 := by
  set α := permOfList [2, 3, 4, 1] (by decide) (by decide) (by decide)
  set τ := permOfList [2, 1, 3] (by decide) (by decide) (by decide)
  have hvα (x : Fin 4) : (α x).val = [2, 3, 4, 1][x.val] - 1 := by rw [val_permOfList]
  have hvτ (x : Fin 3) : (τ x).val = [2, 1, 3][x.val] - 1 := by rw [val_permOfList]
  have hτ : τ ∈ avFib 3 := by
    rw [mem_avFib_iff, avoidsPattern_perm231_iff, avoidsPattern_perm312_iff,
      avoidsPattern_perm321_iff]
    refine ⟨fun i j k hij hjk ⟨h1, h2⟩ ↦ ?_, fun i j k hij hjk ⟨h1, h2⟩ ↦ ?_,
        fun i j k hij hjk ⟨h1, h2⟩ ↦ ?_⟩ <;>
      · obtain ⟨rfl, rfl, rfl⟩ := fin3_strict_triple hij hjk
        rw [Fin.lt_def, hvτ, hvτ] at h1 h2; revert h1 h2; decide
  have heq : permOfList [2, 3, 4, 1, 6, 5, 7] (by decide) (by decide) (by decide) =
      castPerm (by decide : 4 + 3 = 7) (permDirectSum α τ) := by
    ext i; rw [val_permOfList, val_castPerm, val_permDirectSum]
    fin_cases i <;> simp [hvα, hvτ]
  have hα : fibStat α = 0 := by
    have hle : fibStat α ≤ 4 := fibStat_le α
    by_contra hne; have hs := hasFibSuffix_fibStat α
    rcases (by omega : fibStat α = 1 ∨ fibStat α = 2 ∨ fibStat α = 3 ∨ fibStat α = 4) with
        h1 | h2 | h3 | h4
    · rw [h1] at hs; exact not_hasFibSuffix_of_lt_val_at 3 (by decide) (by rw [hvα]; decide) hs
    · rw [h2] at hs; exact not_hasFibSuffix_of_lt_val_at 3 (by decide) (by rw [hvα]; decide) hs
    · rw [h3] at hs; exact not_hasFibSuffix_of_lt_val_at 3 (by decide) (by rw [hvα]; decide) hs
    · rw [h4] at hs
      exact not_hasFibSuffix_of_perm231 (i := 0) (j := 1) (r := 3) (by decide) (by decide)
        (by decide) (Fin.lt_def.mpr (by rw [hvα, hvα]; decide))
        (Fin.lt_def.mpr (by rw [hvα, hvα]; decide)) hs
  rw [heq, fibStat_castPerm, fibStat_permDirectSum_of_mem_avFib α hτ, hα, zero_add]

/-- Concrete example: `fibStat (1253467) = 2`. -/
theorem fibStat_example_1253467 :
    fibStat (permOfList [1, 2, 5, 3, 4, 6, 7] (by decide) (by decide) (by decide)) = 2 := by
  set α := permOfList [1, 2, 5, 3, 4] (by decide) (by decide) (by decide)
  have hvα (x : Fin 5) : (α x).val = [1, 2, 5, 3, 4][x.val] - 1 := by rw [val_permOfList]
  have heq : permOfList [1, 2, 5, 3, 4, 6, 7] (by decide) (by decide) (by decide) =
      castPerm (by decide : 5 + 2 = 7) (permDirectSum α (1 : Perm (Fin 2))) := by
    ext i; rw [val_permOfList, val_castPerm, val_permDirectSum]
    fin_cases i <;> simp [hvα]
  have hα : fibStat α = 0 := by
    have hle : fibStat α ≤ 5 := fibStat_le α
    by_contra hne; have hs := hasFibSuffix_fibStat α
    rcases (by omega : fibStat α = 1 ∨ fibStat α = 2 ∨ 3 ≤ fibStat α) with h1 | h2 | h3
    · rw [h1] at hs; exact not_hasFibSuffix_of_lt_val_at 4 (by decide) (by rw [hvα]; decide) hs
    · rw [h2] at hs; exact not_hasFibSuffix_of_lt_val_at 3 (by decide) (by rw [hvα]; decide) hs
    · exact not_hasFibSuffix_of_perm312 (i := 2) (j := 3) (r := 4) (by dsimp; omega)
        (by decide) (by decide) (Fin.lt_def.mpr (by rw [hvα, hvα]; decide))
        (Fin.lt_def.mpr (by rw [hvα, hvα]; decide)) hs
  rw [heq, fibStat_castPerm, fibStat_permDirectSum_of_mem_avFib α (one_mem_avFib 2), hα, zero_add]

/-- Concrete example: `fibStat (132) = 3` (since `132 ∈ avFib 3`). -/
theorem fibStat_example_132 :
    fibStat (permOfList [1, 3, 2] (by decide) (by decide) (by decide)) = 3 := by
  set ω := permOfList [1, 3, 2] (by decide) (by decide) (by decide)
  have hv (x : Fin 3) : (ω x).val = [1, 3, 2][x.val] - 1 := by rw [val_permOfList]
  refine fibStat_eq_of_avFib ?_
  rw [mem_avFib_iff, avoidsPattern_perm231_iff, avoidsPattern_perm312_iff,
    avoidsPattern_perm321_iff]
  refine ⟨fun i j k hij hjk ⟨h1, h2⟩ ↦ ?_, fun i j k hij hjk ⟨h1, h2⟩ ↦ ?_,
      fun i j k hij hjk ⟨h1, h2⟩ ↦ ?_⟩ <;>
    · obtain ⟨rfl, rfl, rfl⟩ := fin3_strict_triple hij hjk
      rw [Fin.lt_def, hv, hv] at h1 h2; revert h1 h2; decide

/-- Concrete example: `fibStat (231) = 0`. -/
theorem fibStat_example_231 :
    fibStat (permOfList [2, 3, 1] (by decide) (by decide) (by decide)) = 0 := by
  set ω := permOfList [2, 3, 1] (by decide) (by decide) (by decide)
  have hv (x : Fin 3) : (ω x).val = [2, 3, 1][x.val] - 1 := by rw [val_permOfList]
  have hle : fibStat ω ≤ 3 := fibStat_le ω
  by_contra hne; have hs := hasFibSuffix_fibStat ω
  rcases (by omega : fibStat ω = 1 ∨ fibStat ω = 2 ∨ fibStat ω = 3) with h1 | h2 | h3
  · rw [h1] at hs; exact not_hasFibSuffix_of_lt_val_at 2 (by decide) (by rw [hv]; decide) hs
  · rw [h2] at hs; exact not_hasFibSuffix_of_lt_val_at 2 (by decide) (by rw [hv]; decide) hs
  · rw [h3] at hs
    exact not_hasFibSuffix_of_perm231 (i := 0) (j := 1) (r := 2) (by decide) (by decide)
      (by decide) (Fin.lt_def.mpr (by rw [hv, hv]; decide))
      (Fin.lt_def.mpr (by rw [hv, hv]; decide)) hs

end DirectSumsAndBlocks

/-! ### 3. Exact distribution of `fibStat` across `Av(A₁)`, `Av(A₂)`, `Av(B₁)`, and `Av(B₂)` -/

section FibStatDistribution

/-- Evaluation of `fibStat` on the Fibonacci summand of `avA1DecompEquiv n`. -/
theorem fibStat_avA1DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    fibStat ((avA1DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = n := by
  rw [avA1DecompEquiv_symm_inl, fibStat_eq_of_avFib τ.2]

/-- Evaluation of `fibStat` on the glued summand of `avA1DecompEquiv n`. -/
theorem fibStat_avA1DecompEquiv_symm_inr (n : ℕ)
    (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    fibStat ((avA1DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) = p.1.1 := by
  rw [avA1DecompEquiv_symm_inr, fibStat_glueA1Block _ p.2.2]

/-- Evaluation of `fibStat` on the Fibonacci summand of `avA2DecompEquiv n`. -/
theorem fibStat_avA2DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    fibStat ((avA2DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = n := by
  rw [avA2DecompEquiv_symm_inl, fibStat_eq_of_avFib τ.2]

/-- Evaluation of `fibStat` on the glued summand of `avA2DecompEquiv n`. -/
theorem fibStat_avA2DecompEquiv_symm_inr (n : ℕ)
    (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    fibStat ((avA2DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) = p.1.1 := by
  rw [avA2DecompEquiv_symm_inr, fibStat_glueA2Block _ p.2.2]

/-- Evaluation of `fibStat` on the Fibonacci summand of `avB1DecompEquiv n`. -/
theorem fibStat_avB1DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    fibStat ((avB1DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = n := by
  rw [avB1DecompEquiv_symm_inl, fibStat_eq_of_avFib τ.2]

/-- Evaluation of `fibStat` on the glued summand of `avB1DecompEquiv n`. -/
theorem fibStat_avB1DecompEquiv_symm_inr (n : ℕ)
    (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    fibStat ((avB1DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) = p.1.1 := by
  rw [avB1DecompEquiv_symm_inr, fibStat_glueB1Block _ (by have := p.1.2; omega) p.2.2]

/-- Evaluation of `fibStat` on the Fibonacci summand of `avB2DecompEquiv n`. -/
theorem fibStat_avB2DecompEquiv_symm_inl (n : ℕ) (τ : avFib n) :
    fibStat ((avB2DecompEquiv n).symm (Sum.inl τ) : Perm (Fin n)) = n := by
  rw [avB2DecompEquiv_symm_inl, fibStat_eq_of_avFib τ.2]

/-- Evaluation of `fibStat` on the glued summand of `avB2DecompEquiv n`. -/
theorem fibStat_avB2DecompEquiv_symm_inr (n : ℕ)
    (p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1) :
    fibStat ((avB2DecompEquiv n).symm (Sum.inr p) : Perm (Fin n)) = p.1.1 := by
  rw [avB2DecompEquiv_symm_inr, fibStat_glueB2Block _ (by have := p.1.2; omega) p.2.2]

private lemma card_filter_fibStat_of_decompEquiv {n k : ℕ} (A : Finset (Perm (Fin n)))
    (e : A ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1))
    (hinl : ∀ τ : avFib n, fibStat (e.symm (Sum.inl τ)).1 = n)
    (hinr : ∀ p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1,
      fibStat (e.symm (Sum.inr p)).1 = p.1.1) :
    #{ω ∈ A | fibStat ω = k} = if k = n ∨ k + 3 ≤ n then fibSeq k else 0 := by
  classical
  have hfilt : #{ω ∈ A | fibStat ω = k} = Fintype.card {ω : A // fibStat ω.1 = k} := by
    rw [← Fintype.card_coe (A.filter (fun ω ↦ fibStat ω = k))]
    refine Fintype.card_congr
      { toFun := fun ⟨ω, hω⟩ ↦ ⟨⟨ω, (Finset.mem_filter.mp hω).1⟩, (Finset.mem_filter.mp hω).2⟩
        invFun := fun ⟨⟨ω, hA⟩, hk⟩ ↦ ⟨ω, Finset.mem_filter.mpr ⟨hA, hk⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let S := avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1)
  let _ : Fintype S := Fintype.ofEquiv A e
  have hcongr : Fintype.card {ω : A // fibStat ω.1 = k} =
      Fintype.card {y : S // fibStat (e.symm y).1 = k} :=
    Fintype.card_congr (Equiv.subtypeEquiv e (fun x ↦ by rw [Equiv.symm_apply_apply]))
  rw [hfilt, hcongr]
  by_cases hkn : k = n
  · subst hkn
    have hc : Fintype.card {y : S // fibStat (e.symm y).1 = k} = Fintype.card (avFib k) := by
      refine Fintype.card_congr
        { toFun := fun ⟨y, hy⟩ ↦ match y with
            | Sum.inl τ => τ
            | Sum.inr p => False.elim (by have := hinr p; have := p.1.2; omega)
          invFun := fun τ ↦ ⟨Sum.inl τ, hinl τ⟩
          left_inv := fun ⟨y, hy⟩ ↦ match y with
            | Sum.inl τ => rfl
            | Sum.inr p => False.elim (by have := hinr p; have := p.1.2; omega)
          right_inv := fun _ ↦ rfl }
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl)), hc, Fintype.card_coe, card_avFib]
  · by_cases hk3 : k + 3 ≤ n
    · have hc : Fintype.card {y : S // fibStat (e.symm y).1 = k} = Fintype.card (avFib k) := by
        refine Fintype.card_congr
          { toFun := fun ⟨y, hy⟩ ↦ match y with
              | Sum.inl τ => False.elim (hkn (by simpa [hinl τ] using hy.symm))
              | Sum.inr ⟨⟨t, ht⟩, σ⟩ =>
                have htk : t = k := by simpa [hinr ⟨⟨t, ht⟩, σ⟩] using hy
                ⟨castPerm htk σ.1, (castPerm_mem_avFib_iff htk σ.1).mpr σ.2⟩
            invFun := fun σ ↦ ⟨Sum.inr ⟨⟨k, hk3⟩, σ⟩, hinr ⟨⟨k, hk3⟩, σ⟩⟩
            left_inv := fun ⟨y, hy⟩ ↦ match y with
              | Sum.inl τ => False.elim (hkn (by simpa [hinl τ] using hy.symm))
              | Sum.inr ⟨⟨t, ht⟩, σ⟩ => by
                have htk : t = k := by simpa [hinr ⟨⟨t, ht⟩, σ⟩] using hy
                subst htk; simp [castPerm_rfl]
            right_inv := fun σ ↦ by simp [castPerm_rfl] }
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hk3)), hc, Fintype.card_coe, card_avFib]
    · have hempty : IsEmpty {y : S // fibStat (e.symm y).1 = k} := ⟨fun ⟨y, hy⟩ ↦ match y with
        | Sum.inl τ => hkn (by simpa [hinl τ] using hy.symm)
        | Sum.inr p => hk3 (by
          have hp : p.1.1 = k := by simpa [hinr p] using hy
          have := p.1.2; omega)⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hkn, hk3⟩)), Fintype.card_eq_zero]

/-- Distribution of `fibStat` on `avFib n`: equals `fibSeq n` when `k = n` and `0` otherwise. -/
theorem card_avFib_fibStat (n k : ℕ) :
    #{ω ∈ avFib n | fibStat ω = k} = if k = n then fibSeq n else 0 := by
  by_cases hkn : k = n
  · subst hkn
    have heq : (avFib k).filter (fun ω ↦ fibStat ω = k) = avFib k :=
      Finset.filter_true_of_mem fun _ hω ↦ fibStat_eq_of_avFib hω
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), heq, card_avFib]
  · have heq : (avFib n).filter (fun ω ↦ fibStat ω = k) = ∅ :=
      Finset.filter_false_of_mem fun _ hω h ↦ hkn (h ▸ fibStat_eq_of_avFib hω)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hkn), heq, Finset.card_empty]

/-- Exact distribution of `fibStat` on `Av_n(A₁)` for all `n, k : ℕ`. -/
theorem card_avA1_fibStat (n k : ℕ) :
    #{ω ∈ avA1 n | fibStat ω = k} = if k = n ∨ k + 3 ≤ n then fibSeq k else 0 :=
  card_filter_fibStat_of_decompEquiv (avA1 n) (avA1DecompEquiv n)
    (fibStat_avA1DecompEquiv_symm_inl n) (fibStat_avA1DecompEquiv_symm_inr n)

/-- Exact distribution of `fibStat` on `Av_n(A₂)` for all `n, k : ℕ`. -/
theorem card_avA2_fibStat (n k : ℕ) :
    #{ω ∈ avA2 n | fibStat ω = k} = if k = n ∨ k + 3 ≤ n then fibSeq k else 0 :=
  card_filter_fibStat_of_decompEquiv (avA2 n) (avA2DecompEquiv n)
    (fibStat_avA2DecompEquiv_symm_inl n) (fibStat_avA2DecompEquiv_symm_inr n)

/-- Exact distribution of `fibStat` on `Av_n(B₁)` for all `n, k : ℕ`. -/
theorem card_avB1_fibStat (n k : ℕ) :
    #{ω ∈ avB1 n | fibStat ω = k} = if k = n ∨ k + 3 ≤ n then fibSeq k else 0 :=
  card_filter_fibStat_of_decompEquiv (avB1 n) (avB1DecompEquiv n)
    (fibStat_avB1DecompEquiv_symm_inl n) (fibStat_avB1DecompEquiv_symm_inr n)

/-- Exact distribution of `fibStat` on `Av_n(B₂)` for all `n, k : ℕ`. -/
theorem card_avB2_fibStat (n k : ℕ) :
    #{ω ∈ avB2 n | fibStat ω = k} = if k = n ∨ k + 3 ≤ n then fibSeq k else 0 :=
  card_filter_fibStat_of_decompEquiv (avB2 n) (avB2DecompEquiv n)
    (fibStat_avB2DecompEquiv_symm_inl n) (fibStat_avB2DecompEquiv_symm_inr n)

/-- Number of permutations in `Av_n(A₁)` with `fibStat ω = n`. -/
theorem card_avA1_fibStat_self (n : ℕ) : #{ω ∈ avA1 n | fibStat ω = n} = fibSeq n := by
  rw [card_avA1_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl))]

/-- Number of permutations in `Av_n(A₁)` with `fibStat ω = k` when `k + 3 ≤ n`. -/
theorem card_avA1_fibStat_of_add_three_le {n k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avA1 n | fibStat ω = k} = fibSeq k := by
  rw [card_avA1_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hk))]

/-- Number of permutations in `Av_n(A₁)` with `fibStat ω = k` when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avA1_fibStat_eq_zero {n k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avA1 n | fibStat ω = k} = 0 := by
  rw [card_avA1_fibStat, ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hne, hnot⟩))]

/-- Number of permutations in `Av_n(A₂)` with `fibStat ω = n`. -/
theorem card_avA2_fibStat_self (n : ℕ) : #{ω ∈ avA2 n | fibStat ω = n} = fibSeq n := by
  rw [card_avA2_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl))]

/-- Number of permutations in `Av_n(A₂)` with `fibStat ω = k` when `k + 3 ≤ n`. -/
theorem card_avA2_fibStat_of_add_three_le {n k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avA2 n | fibStat ω = k} = fibSeq k := by
  rw [card_avA2_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hk))]

/-- Number of permutations in `Av_n(A₂)` with `fibStat ω = k` when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avA2_fibStat_eq_zero {n k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avA2 n | fibStat ω = k} = 0 := by
  rw [card_avA2_fibStat, ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hne, hnot⟩))]

/-- Number of permutations in `Av_n(B₁)` with `fibStat ω = n`. -/
theorem card_avB1_fibStat_self (n : ℕ) : #{ω ∈ avB1 n | fibStat ω = n} = fibSeq n := by
  rw [card_avB1_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl))]

/-- Number of permutations in `Av_n(B₁)` with `fibStat ω = k` when `k + 3 ≤ n`. -/
theorem card_avB1_fibStat_of_add_three_le {n k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avB1 n | fibStat ω = k} = fibSeq k := by
  rw [card_avB1_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hk))]

/-- Number of permutations in `Av_n(B₁)` with `fibStat ω = k` when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avB1_fibStat_eq_zero {n k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avB1 n | fibStat ω = k} = 0 := by
  rw [card_avB1_fibStat, ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hne, hnot⟩))]

/-- Number of permutations in `Av_n(B₂)` with `fibStat ω = n`. -/
theorem card_avB2_fibStat_self (n : ℕ) : #{ω ∈ avB2 n | fibStat ω = n} = fibSeq n := by
  rw [card_avB2_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl))]

/-- Number of permutations in `Av_n(B₂)` with `fibStat ω = k` when `k + 3 ≤ n`. -/
theorem card_avB2_fibStat_of_add_three_le {n k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avB2 n | fibStat ω = k} = fibSeq k := by
  rw [card_avB2_fibStat, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hk))]

/-- Number of permutations in `Av_n(B₂)` with `fibStat ω = k` when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avB2_fibStat_eq_zero {n k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avB2 n | fibStat ω = k} = 0 := by
  rw [card_avB2_fibStat, ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hne, hnot⟩))]

end FibStatDistribution

end Papers.arxiv_2203_11416
