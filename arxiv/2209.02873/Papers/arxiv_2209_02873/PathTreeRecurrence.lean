module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2209_02873.Defs

/-!
# Path-Tree Recurrence, Fibonacci Cardinality, and Difference Expansion

Formalization of Remark 7 (`|\mathscr{A}_N| = F_{N+1}`), Lemma 2,
equations `\label{eq:d1d2}` and `\label{lemeq1}`, base formulas (`N = 2, 3`), and three-term
recurrences for `D_N^1` and `D_N^2` from Section 2.1 of `arXiv:2209.02873v1`.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `card_compactPathSet` (Remark 7: `|\mathscr{A}_N| = F_{N+1}`).
* `prod_mul_last_eq_sum_compactPathSet` (Lemma 2 `\label{lem2}`).
* `compactPolyD1`, `compactPolyD1_def`, `compactPolyD1_eq_sum`, `map_compactPolyD1`.
* `compactPolyD2`, `compactPolyD2_def`, `compactPolyD2_eq_sum`, `map_compactPolyD2`.
* `prod_mul_last_eq_compactPolyD1_mul_add_compactPolyD2`.
* `compactPolyD1_two`, `compactPolyD1_three`, `compactPolyD2_two`, `compactPolyD2_three`.
* `compactPolyD1_add_two`, `compactPolyD2_add_two`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 2.1:
  - Remark 7 (lines 396–398) -> `card_compactPathSet`
  - Lemma 2 -> `prod_mul_last_eq_sum_compactPathSet`
  - `\label{eq:d1d2}`, `\label{lemeq1}` -> `compactPolyD1`, `compactPolyD2`,
    `prod_mul_last_eq_compactPolyD1_mul_add_compactPolyD2`
  - Table 1 (`\label{tab:eigen_test}`, `N = 2, 3`) -> `compactPolyD1_two`, `compactPolyD1_three`

## Formalization Notes

None (see `VariableCoeffStability.lean` for the scalar-set indexing counterexample).
-/

public section

namespace Papers.arxiv_2209_02873

section PathSet

private def branchB {k : ℕ} (s : Fin (k + 2) → CompactBranchTag) :
    Fin (k + 3) → CompactBranchTag := Fin.snoc (α := fun _ ↦ CompactBranchTag) s .tagNegB

private def branchAC {k : ℕ} (s : Fin (k + 1) → CompactBranchTag) :
    Fin (k + 3) → CompactBranchTag :=
  Fin.snoc (α := fun _ ↦ CompactBranchTag)
    (Fin.snoc (α := fun _ ↦ CompactBranchTag) s .tagA) .tagNegC

private lemma branchB_apply {k : ℕ} (s : Fin (k + 2) → CompactBranchTag) (i : Fin (k + 3)) :
    branchB s i = if h : i.1 < k + 2 then s ⟨i.1, h⟩ else .tagNegB := by
  induction i using Fin.lastCases with
  | last => simp [branchB]
  | cast i => simp [branchB, i.isLt]

private lemma branchAC_apply {k : ℕ} (s : Fin (k + 1) → CompactBranchTag) (i : Fin (k + 3)) :
    branchAC s i =
      if h : i.1 < k + 1 then s ⟨i.1, h⟩ else if i.1 = k + 1 then .tagA else .tagNegC := by
  induction i using Fin.lastCases with
  | last => simp [branchAC]
  | cast i =>
    induction i using Fin.lastCases with
    | last => simp [branchAC]
    | cast i => simp [branchAC, i.isLt]

private lemma branchB_injective {k : ℕ} : Function.Injective (@branchB k) := fun s₁ s₂ h ↦ by
  ext ⟨i, hi⟩; have := congr_fun h ⟨i, by omega⟩; simpa [branchB_apply, hi] using this

private lemma branchAC_injective {k : ℕ} : Function.Injective (@branchAC k) := fun s₁ s₂ h ↦ by
  ext ⟨i, hi⟩; have := congr_fun h ⟨i, by omega⟩; simpa [branchAC_apply, hi] using this

private lemma branchB_ne_branchAC {k : ℕ} (s₁ : Fin (k + 2) → CompactBranchTag)
    (s₂ : Fin (k + 1) → CompactBranchTag) : branchB s₁ ≠ branchAC s₂ := fun h ↦ by
  have := congr_fun h ⟨k + 2, by omega⟩; simp [branchB_apply, branchAC_apply] at this

private lemma branchB_zero {k : ℕ} (s : Fin (k + 2) → CompactBranchTag) :
    branchB s ⟨0, by omega⟩ = s ⟨0, by omega⟩ := by simp [branchB_apply]

private lemma branchAC_zero {k : ℕ} (s : Fin (k + 1) → CompactBranchTag) :
    branchAC s ⟨0, by omega⟩ = s ⟨0, by omega⟩ := by simp [branchAC_apply]

private lemma branchB_mem_compactPathSet {k : ℕ} {s : Fin (k + 2) → CompactBranchTag}
    (hs : s ∈ compactPathSet (k + 3)) : branchB s ∈ compactPathSet (k + 4) := by
  rw [mem_compactPathSet_iff] at hs ⊢
  refine ⟨fun _ ↦ Or.inl (by simp [branchB_apply]), fun j hj ↦ ?_⟩
  have hj_lt : j.1 < k + 2 := by have := j.isLt; omega
  have hj1_lt : j.1 + 1 < k + 3 := by change j.1 + 1 < k + 4 - 1 at hj; omega
  by_cases htop : j.1 = k + 1
  · simp only [branchB_apply, hj_lt, show ¬(j.1 + 1 < k + 2) by omega, ↓reduceDIte,
      reduceCtorEq, ↓reduceIte]
    rw [show (⟨j.1, hj_lt⟩ : Fin (k + 2)) = ⟨k + 3 - 2, by omega⟩ from Fin.ext htop]
    exact hs.1 (by omega)
  · have h1 : j.1 + 1 < k + 2 := by omega
    simp only [branchB_apply, hj_lt, h1, ↓reduceDIte]; exact hs.2 ⟨j.1, hj_lt⟩ h1

private lemma branchAC_mem_compactPathSet {k : ℕ} {s : Fin (k + 1) → CompactBranchTag}
    (hs : s ∈ compactPathSet (k + 2)) : branchAC s ∈ compactPathSet (k + 4) := by
  rw [mem_compactPathSet_iff] at hs ⊢
  refine ⟨fun _ ↦ Or.inr (by simp [branchAC_apply]), fun j hj ↦ ?_⟩
  rw [branchAC_apply, branchAC_apply]
  by_cases htop : j.1 = k + 1
  · simp [htop, show ¬(k + 1 + 1 < k + 1) by omega]
  · by_cases hmid : j.1 = k
    · simp only [hmid, show ¬(k + 1 < k + 1) by omega, ↓reduceDIte, ↓reduceIte,
        show k < k + 1 by omega]
      exact hs.1 (by omega)
    · have hj_lt : j.1 < k + 2 := by have := j.isLt; omega
      have h1 : j.1 + 1 < k + 1 := by omega
      have h3 : j.1 < k + 1 := by omega
      simp only [h1, h3, ↓reduceDIte]; exact hs.2 ⟨j.1, h3⟩ h1

private lemma compactPathSet_add_four (k : ℕ) :
    compactPathSet (k + 4) =
      ((compactPathSet (k + 3)).image branchB).disjUnion
        ((compactPathSet (k + 2)).image branchAC) (by
          rw [Finset.disjoint_left]; rintro s hs₁ hs₂
          rcases Finset.mem_image.mp hs₁ with ⟨s₁, _, rfl⟩
          rcases Finset.mem_image.mp hs₂ with ⟨s₂, _, h⟩
          exact branchB_ne_branchAC s₁ s₂ h.symm) := by
  ext s; rw [Finset.mem_disjUnion, Finset.mem_image, Finset.mem_image]; constructor
  · intro hs; have hs' := mem_compactPathSet_iff.mp hs
    rcases hs'.1 (by omega) with hlast | hlast
    · refine Or.inl ⟨fun i ↦ s ⟨i.1, by omega⟩, mem_compactPathSet_iff.mpr ⟨fun _ ↦ ?_,
        fun j hj ↦ hs'.2 ⟨j.1, by have := j.isLt; omega⟩ (by dsimp; have := hj; omega)⟩, ?_⟩
      · have hj1 : (⟨k + 1, by omega⟩ : Fin (k + 4 - 1)).1 + 1 < k + 4 - 1 := by dsimp; omega
        have hstep := hs'.2 ⟨k + 1, by omega⟩ hj1
        have hidx : (⟨(⟨k + 1, by omega⟩ : Fin (k + 4 - 1)).1 + 1, hj1⟩ :
            Fin (k + 4 - 1)) = ⟨k + 4 - 2, by omega⟩ := Fin.ext (by simp)
        rw [hidx, hlast] at hstep; simpa using hstep
      · ext i; rw [branchB_apply]; split_ifs with hi
        · rfl
        · rw [show i = ⟨k + 4 - 2, by omega⟩ from Fin.ext (by dsimp; have := i.isLt; omega), hlast]
    · have hj_mid : (⟨k + 1, by omega⟩ : Fin (k + 4 - 1)).1 + 1 < k + 4 - 1 := by dsimp; omega
      have hmid : s ⟨k + 1, by omega⟩ = .tagA := by
        have hstep := hs'.2 ⟨k + 1, by omega⟩ hj_mid
        have hidx : (⟨(⟨k + 1, by omega⟩ : Fin (k + 4 - 1)).1 + 1, hj_mid⟩ :
            Fin (k + 4 - 1)) = ⟨k + 4 - 2, by omega⟩ := Fin.ext (by simp)
        rw [hidx, hlast] at hstep; simpa using hstep
      refine Or.inr ⟨fun i ↦ s ⟨i.1, by omega⟩, mem_compactPathSet_iff.mpr ⟨fun _ ↦ ?_,
        fun j hj ↦ hs'.2 ⟨j.1, by have := j.isLt; omega⟩ (by dsimp; have := hj; omega)⟩, ?_⟩
      · have hj_k : (⟨k, by omega⟩ : Fin (k + 4 - 1)).1 + 1 < k + 4 - 1 := by dsimp; omega
        have hstep := hs'.2 ⟨k, by omega⟩ hj_k
        have hidx : (⟨(⟨k, by omega⟩ : Fin (k + 4 - 1)).1 + 1, hj_k⟩ :
            Fin (k + 4 - 1)) = ⟨k + 1, by omega⟩ := Fin.ext (by simp)
        rw [hidx, hmid] at hstep; simpa using hstep
      · ext i; rw [branchAC_apply]; split_ifs with hi hmid'
        · rfl
        · rw [show i = ⟨k + 1, by omega⟩ from Fin.ext hmid', hmid]
        · rw [show i = ⟨k + 4 - 2, by omega⟩ from Fin.ext (by dsimp; have := i.isLt; omega), hlast]
  · rintro (⟨s', hs', rfl⟩ | ⟨s'', hs'', rfl⟩)
    · exact branchB_mem_compactPathSet hs'
    · exact branchAC_mem_compactPathSet hs''

private lemma compactPathSet_two :
    compactPathSet 2 = {fun _ ↦ .tagNegB, fun _ ↦ .tagNegC} := by
  ext s; rw [mem_compactPathSet_iff, Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨h1, _⟩; rcases h1 (by omega) with hb | hc
    · left; ext i; rw [show i = ⟨2 - 2, by omega⟩ from Fin.ext (by have := i.isLt; omega), hb]
    · right; ext i; rw [show i = ⟨2 - 2, by omega⟩ from Fin.ext (by have := i.isLt; omega), hc]
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ Or.inl rfl, fun j hj ↦ absurd hj (by omega)⟩
    · exact ⟨fun _ ↦ Or.inr rfl, fun j hj ↦ absurd hj (by omega)⟩

private lemma compactPathSet_three :
    compactPathSet 3 = {![.tagA, .tagNegC], ![.tagNegB, .tagNegB], ![.tagNegC, .tagNegB]} := by
  ext s; rw [mem_compactPathSet_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hstep : if s ⟨3 - 2, by decide⟩ = .tagNegC then s 0 = .tagA
        else s 0 = .tagNegB ∨ s 0 = .tagNegC := h2 0 (by decide)
    rcases h1 (by omega) with hb | hc
    · rw [hb] at hstep
      rcases hstep with hs0 | hs0
      · right; left; ext i; fin_cases i <;> first | exact hs0 | exact hb
      · right; right; ext i; fin_cases i <;> first | exact hs0 | exact hb
    · rw [hc] at hstep
      left; ext i; fin_cases i <;> first | exact hstep | exact hc
  · rintro (rfl | rfl | rfl) <;> refine ⟨fun _ ↦ by first | exact Or.inr rfl | exact Or.inl rfl,
      fun j hj ↦ ?_⟩
    · have hj0 : (j : ℕ) = 0 := by have := hj; omega
      have : j = 0 := Fin.ext hj0; subst this; simp
    · have hj0 : (j : ℕ) = 0 := by have := hj; omega
      have : j = 0 := Fin.ext hj0; subst this; simp
    · have hj0 : (j : ℕ) = 0 := by have := hj; omega
      have : j = 0 := Fin.ext hj0; subst this; simp

/-- For every `N ≥ 2`, the cardinality of the symbolic path set `compactPathSet N` equals the
Fibonacci number `Nat.fib (N + 1)`. -/
theorem card_compactPathSet (N : ℕ) (hN : 2 ≤ N) :
    (compactPathSet N).card = Nat.fib (N + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  clear hN
  induction k using Nat.twoStepInduction with
  | zero => rw [compactPathSet_two, Finset.card_pair (by decide)]; rfl
  | one =>
    rw [compactPathSet_three, Finset.card_insert_of_notMem (by decide),
      Finset.card_pair (by decide)]
    rfl
  | more k ih0 ih1 =>
    rw [show k + 2 + 2 = k + 4 by omega, compactPathSet_add_four, Finset.card_disjUnion,
      Finset.card_image_of_injective _ branchB_injective,
      Finset.card_image_of_injective _ branchAC_injective, ih1, ih0]
    have hfib : Nat.fib (k + 4 + 1) = Nat.fib (k + 2 + 1) + Nat.fib (k + 1 + 2 + 1) :=
      Nat.fib_add_two
    rw [hfib, add_comm]

end PathSet

/-! ### 2. Lemma 2 and Decomposition `\label{eq:d1d2}`, `\label{lemeq1}` -/

section DifferenceExpansion

private lemma prod_branchB {R : Type*} [CommRing R] (A B C : ℕ → R) {k : ℕ}
    (s : Fin (k + 2) → CompactBranchTag) :
    (∏ j : Fin (k + 3), compactPathWeight A B C (j.1 + 1) (branchB s j)) =
      (-B (k + 3)) * ∏ j : Fin (k + 2), compactPathWeight A B C (j.1 + 1) (s j) := by
  rw [Fin.prod_univ_castSucc, mul_comm]; congr 1
  · simp [branchB_apply]
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [branchB_apply, j.isLt]

private lemma prod_branchAC {R : Type*} [CommRing R] (A B C : ℕ → R) {k : ℕ}
    (s : Fin (k + 1) → CompactBranchTag) :
    (∏ j : Fin (k + 3), compactPathWeight A B C (j.1 + 1) (branchAC s j)) =
      (-C (k + 3) * A (k + 2)) * ∏ j : Fin (k + 1), compactPathWeight A B C (j.1 + 1) (s j) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have h1 : compactPathWeight A B C ((Fin.last (k + 2)).1 + 1)
      (branchAC s (Fin.last (k + 2))) = -C (k + 3) := by simp [branchAC_apply]
  have h2 : compactPathWeight A B C ((Fin.last (k + 1)).castSucc.1 + 1)
      (branchAC s (Fin.last (k + 1)).castSucc) = A (k + 2) := by simp [branchAC_apply]
  have h3 : (∏ j : Fin (k + 1),
      compactPathWeight A B C (j.castSucc.castSucc.1 + 1) (branchAC s j.castSucc.castSucc)) =
      ∏ j : Fin (k + 1), compactPathWeight A B C (j.1 + 1) (s j) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [branchAC_apply, j.isLt]
  rw [h1, h2, h3]; ring

private lemma prod_mul_last_eq_sum_compactPathSet_add_two {R : Type*} [CommRing R]
    (A B C x : ℕ → R) (k : ℕ) (hx0 : x 0 = 1)
    (hrec : ∀ j, 1 ≤ j → j ≤ k + 1 → C j * x (j - 1) + B j * x j + A j * x (j + 1) = 0) :
    (∏ j ∈ Finset.Icc 1 (k + 1), A j) * x (k + 2) =
      ∑ s ∈ compactPathSet (k + 2),
        compactS0 (x 1) (s ⟨0, by omega⟩) *
          ∏ j : Fin (k + 1), compactPathWeight A B C (j.1 + 1) (s j) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have heq1 : A 1 * x 2 = -B 1 * x 1 - C 1 := by
      have h1 := hrec 1 le_rfl (by omega); rw [hx0, mul_one] at h1; linear_combination h1
    rw [compactPathSet_two, Finset.sum_pair (by decide)]
    simp [Finset.Icc_self, heq1]; ring
  | one =>
    have h1 := hrec 1 le_rfl (by omega); have h2 := hrec 2 (by omega) (by omega)
    rw [hx0, mul_one] at h1
    have h12 : A 1 * A 2 * x 3 =
        x 1 * (A 1 * (-C 2)) + x 1 * ((-B 1) * (-B 2)) + (-C 1) * (-B 2) := by
      linear_combination A 1 * h2 + (-B 2) * h1
    rw [compactPathSet_three, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (∏ j ∈ Finset.Icc 1 (1 + 1), A j) = A 1 * A 2 by
        rw [Finset.prod_Icc_succ_top (by omega), Finset.Icc_self, Finset.prod_singleton], h12]
    simp; ring
  | more k ih0 ih1 =>
    have ih0' := ih0 (fun j hj1 hj2 ↦ hrec j hj1 (by omega))
    have ih1' := ih1 (fun j hj1 hj2 ↦ hrec j hj1 (by omega))
    have hstep := hrec (k + 3) (by omega) (by omega)
    rw [show k + 3 - 1 = k + 2 by omega] at hstep
    have hAstep : A (k + 3) * x (k + 4) = -B (k + 3) * x (k + 3) - C (k + 3) * x (k + 2) := by
      linear_combination hstep
    have hLHS : (∏ j ∈ Finset.Icc 1 (k + 2 + 1), A j) * x (k + 2 + 2) =
        (-B (k + 3)) * ((∏ j ∈ Finset.Icc 1 (k + 2), A j) * x (k + 3)) +
          (-C (k + 3) * A (k + 2)) * ((∏ j ∈ Finset.Icc 1 (k + 1), A j) * x (k + 2)) := by
      rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega,
        Finset.prod_Icc_succ_top (by omega), mul_assoc, hAstep, mul_sub,
        Finset.prod_Icc_succ_top (by omega)]
      ring
    change (∏ j ∈ Finset.Icc 1 (k + 2 + 1), A j) * x (k + 2 + 2) =
      ∑ s ∈ compactPathSet (k + 4),
        compactS0 (x 1) (s ⟨0, by omega⟩) *
          ∏ j : Fin (k + 3), compactPathWeight A B C (j.1 + 1) (s j)
    rw [hLHS, ih1', ih0', compactPathSet_add_four, Finset.sum_disjUnion,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · symm
      refine (Finset.sum_image fun _ _ _ _ h ↦ branchB_injective h).trans ?_
      exact Finset.sum_congr rfl fun s _ ↦ by rw [branchB_zero, prod_branchB]; ring
    · symm
      refine (Finset.sum_image fun _ _ _ _ h ↦ branchAC_injective h).trans ?_
      exact Finset.sum_congr rfl fun s _ ↦ by rw [branchAC_zero, prod_branchAC]; ring

/-- Over any commutative ring `R`, if `N ≥ 2` and `x : ℕ → R` satisfies `x 0 = 1` and
`C j * x (j - 1) + B j * x j + A j * x (j + 1) = 0` for all `1 ≤ j ≤ N - 1`, then
`(∏ j ∈ Icc 1 (N - 1), A j) * x N` equals the sum of
`compactS0 (x 1) (s 0) * ∏ j, compactPathWeight A B C (j + 1) (s j)` over `s ∈ compactPathSet N`.
-/
theorem prod_mul_last_eq_sum_compactPathSet {R : Type*} [CommRing R] (A B C x : ℕ → R)
    {N : ℕ} (hN : 2 ≤ N) (hx0 : x 0 = 1)
    (hrec : ∀ j, 1 ≤ j → j ≤ N - 1 → C j * x (j - 1) + B j * x j + A j * x (j + 1) = 0) :
    (∏ j ∈ Finset.Icc 1 (N - 1), A j) * x N =
      ∑ s ∈ compactPathSet N,
        compactS0 (x 1) (s ⟨0, by omega⟩) *
          ∏ j : Fin (N - 1), compactPathWeight A B C (j.1 + 1) (s j) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  exact prod_mul_last_eq_sum_compactPathSet_add_two A B C x k hx0 hrec

/-- The characteristic sum `D_N^1`: sum of branch-weight products over all paths
`s ∈ compactPathSet N` whose first tag is not `CompactBranchTag.tagNegC` (totalized to `0` for
`N < 2`). -/
def compactPolyD1 {R : Type*} [CommRing R] (A B C : ℕ → R) (N : ℕ) : R :=
  if h : 2 ≤ N then
    ∑ s ∈ (compactPathSet N).filter (fun s ↦ s ⟨0, by omega⟩ ≠ .tagNegC),
      ∏ j : Fin (N - 1), compactPathWeight A B C (j.1 + 1) (s j)
  else 0

/-- Definitional equation for `compactPolyD1`. -/
theorem compactPolyD1_def {R : Type*} [CommRing R] (A B C : ℕ → R) (N : ℕ) :
    compactPolyD1 A B C N =
      if h : 2 ≤ N then
        ∑ s ∈ (compactPathSet N).filter (fun s ↦ s ⟨0, by omega⟩ ≠ .tagNegC),
          ∏ j : Fin (N - 1), compactPathWeight A B C (j.1 + 1) (s j)
      else 0 := by rfl

/-- Sum expression for `compactPolyD1` when `2 ≤ N`. -/
theorem compactPolyD1_eq_sum {R : Type*} [CommRing R] (A B C : ℕ → R) {N : ℕ} (hN : 2 ≤ N) :
    compactPolyD1 A B C N =
      ∑ s ∈ (compactPathSet N).filter (fun s ↦ s ⟨0, by omega⟩ ≠ .tagNegC),
        ∏ j : Fin (N - 1), compactPathWeight A B C (j.1 + 1) (s j) := by
  simp [compactPolyD1_def, hN]

/-- Ring-homomorphism naturality of `compactPolyD1`. -/
@[simp, grind =]
theorem map_compactPolyD1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B C : ℕ → R) (N : ℕ) :
    f (compactPolyD1 A B C N) =
      compactPolyD1 (fun k ↦ f (A k)) (fun k ↦ f (B k)) (fun k ↦ f (C k)) N := by
  by_cases hN : 2 ≤ N
  · rw [compactPolyD1_eq_sum A B C hN, compactPolyD1_eq_sum _ _ _ hN, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ map_compactPathWeight f A B C _ _
  · simp [compactPolyD1_def, hN]

/-- The secondary sum `D_N^2`: sum of branch-weight products over all paths
`s ∈ compactPathSet N` whose first tag is `CompactBranchTag.tagNegC` (totalized to `0` for
`N < 2`). -/
def compactPolyD2 {R : Type*} [CommRing R] (A B C : ℕ → R) (N : ℕ) : R :=
  if h : 2 ≤ N then
    ∑ s ∈ (compactPathSet N).filter (fun s ↦ s ⟨0, by omega⟩ = .tagNegC),
      ∏ j : Fin (N - 1), compactPathWeight A B C (j.1 + 1) (s j)
  else 0

/-- Definitional equation for `compactPolyD2`. -/
theorem compactPolyD2_def {R : Type*} [CommRing R] (A B C : ℕ → R) (N : ℕ) :
    compactPolyD2 A B C N =
      if h : 2 ≤ N then
        ∑ s ∈ (compactPathSet N).filter (fun s ↦ s ⟨0, by omega⟩ = .tagNegC),
          ∏ j : Fin (N - 1), compactPathWeight A B C (j.1 + 1) (s j)
      else 0 := by rfl

/-- Sum expression for `compactPolyD2` when `2 ≤ N`. -/
theorem compactPolyD2_eq_sum {R : Type*} [CommRing R] (A B C : ℕ → R) {N : ℕ} (hN : 2 ≤ N) :
    compactPolyD2 A B C N =
      ∑ s ∈ (compactPathSet N).filter (fun s ↦ s ⟨0, by omega⟩ = .tagNegC),
        ∏ j : Fin (N - 1), compactPathWeight A B C (j.1 + 1) (s j) := by
  simp [compactPolyD2_def, hN]

/-- Ring-homomorphism naturality of `compactPolyD2`. -/
@[simp, grind =]
theorem map_compactPolyD2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B C : ℕ → R) (N : ℕ) :
    f (compactPolyD2 A B C N) =
      compactPolyD2 (fun k ↦ f (A k)) (fun k ↦ f (B k)) (fun k ↦ f (C k)) N := by
  by_cases hN : 2 ≤ N
  · rw [compactPolyD2_eq_sum A B C hN, compactPolyD2_eq_sum _ _ _ hN, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ map_compactPathWeight f A B C _ _
  · simp [compactPolyD2_def, hN]

/-- Over any commutative ring `R`, for `N ≥ 2` and any solution `x : ℕ → R` of the three-term
recurrence `C j * x (j - 1) + B j * x j + A j * x (j + 1) = 0` (`1 ≤ j ≤ N - 1`) with `x 0 = 1`,
`(∏ j ∈ Icc 1 (N - 1), A j) * x N = compactPolyD1 A B C N * x 1 + compactPolyD2 A B C N`. -/
theorem prod_mul_last_eq_compactPolyD1_mul_add_compactPolyD2 {R : Type*} [CommRing R]
    (A B C x : ℕ → R) {N : ℕ} (hN : 2 ≤ N) (hx0 : x 0 = 1)
    (hrec : ∀ j, 1 ≤ j → j ≤ N - 1 → C j * x (j - 1) + B j * x j + A j * x (j + 1) = 0) :
    (∏ j ∈ Finset.Icc 1 (N - 1), A j) * x N =
      compactPolyD1 A B C N * x 1 + compactPolyD2 A B C N := by
  rw [prod_mul_last_eq_sum_compactPathSet A B C x hN hx0 hrec,
    ← Finset.sum_filter_add_sum_filter_not (compactPathSet N) (fun s ↦ s ⟨0, by omega⟩ = .tagNegC),
    add_comm, compactPolyD1_eq_sum A B C hN, compactPolyD2_eq_sum A B C hN, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun s hs ↦ by
      simp [compactS0_def, (Finset.mem_filter.mp hs).2, mul_comm]
  · exact Finset.sum_congr rfl fun s hs ↦ by
      simp [compactS0_def, (Finset.mem_filter.mp hs).2]

end DifferenceExpansion

/-! ### 3. Base Formulas (`N = 2, 3`) and Three-Term Recurrences -/

section RecurrenceAndDet

/-- Base formula for `D_2^1`: `compactPolyD1 A B C 2 = -B 1`. -/
theorem compactPolyD1_two {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD1 A B C 2 = -B 1 := by
  rw [compactPolyD1_eq_sum A B C le_rfl, compactPathSet_two]
  have hfilt : Finset.filter (fun s : Fin 1 → CompactBranchTag ↦ s ⟨0, by omega⟩ ≠ .tagNegC)
      {fun _ ↦ .tagNegB, fun _ ↦ .tagNegC} = {fun _ ↦ .tagNegB} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right fun h0 ↦ hne (by simp [h0]),
      fun h ↦ ⟨Or.inl h, by simp [h]⟩⟩
  rw [hfilt, Finset.sum_singleton]; simp

/-- Base formula for `D_3^1`: `compactPolyD1 A B C 3 = B 1 * B 2 - A 1 * C 2`. -/
theorem compactPolyD1_three {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD1 A B C 3 = B 1 * B 2 - A 1 * C 2 := by
  rw [compactPolyD1_eq_sum A B C (by decide), compactPathSet_three]
  have hfilt : Finset.filter (fun s : Fin 2 → CompactBranchTag ↦ s ⟨0, by omega⟩ ≠ .tagNegC)
      {![.tagA, .tagNegC], ![.tagNegB, .tagNegB], ![.tagNegC, .tagNegB]} =
      {![.tagA, .tagNegC], ![.tagNegB, .tagNegB]} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hne⟩ ↦ h.imp id fun h' ↦ h'.resolve_right fun h0 ↦ hne (by simp [h0]),
      fun h ↦ ⟨h.imp id Or.inl, by rcases h with rfl | rfl <;> decide⟩⟩
  rw [hfilt, Finset.sum_pair (by decide)]; simp; ring

/-- Base formula for `D_2^2`: `compactPolyD2 A B C 2 = -C 1`. -/
theorem compactPolyD2_two {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD2 A B C 2 = -C 1 := by
  rw [compactPolyD2_eq_sum A B C le_rfl, compactPathSet_two]
  have hfilt : Finset.filter (fun s : Fin 1 → CompactBranchTag ↦ s ⟨0, by omega⟩ = .tagNegC)
      {fun _ ↦ .tagNegB, fun _ ↦ .tagNegC} = {fun _ ↦ .tagNegC} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, heq⟩ ↦ h.resolve_left fun h0 ↦ by simp [h0] at heq,
      fun h ↦ ⟨Or.inr h, by simp [h]⟩⟩
  rw [hfilt, Finset.sum_singleton]; simp

/-- Base formula for `D_3^2`: `compactPolyD2 A B C 3 = B 2 * C 1`. -/
theorem compactPolyD2_three {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD2 A B C 3 = B 2 * C 1 := by
  rw [compactPolyD2_eq_sum A B C (by decide), compactPathSet_three]
  have hfilt : Finset.filter (fun s : Fin 2 → CompactBranchTag ↦ s ⟨0, by omega⟩ = .tagNegC)
      {![.tagA, .tagNegC], ![.tagNegB, .tagNegB], ![.tagNegC, .tagNegB]} =
      {![.tagNegC, .tagNegB]} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, heq⟩ <;> first | exact absurd heq (by decide) | rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), rfl⟩
  rw [hfilt, Finset.sum_singleton]; simp; ring

private lemma compactPoly_filter_sum_add_four {R : Type*} [CommRing R] (A B C : ℕ → R) (k : ℕ)
    (P : CompactBranchTag → Prop) [DecidablePred P] :
    (∑ s ∈ (compactPathSet (k + 4)).filter
        (fun s : Fin (k + 3) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)),
        ∏ j : Fin (k + 3), compactPathWeight A B C (j.1 + 1) (s j)) =
      -B (k + 3) * (∑ s ∈ (compactPathSet (k + 3)).filter
        (fun s : Fin (k + 2) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)),
          ∏ j : Fin (k + 2), compactPathWeight A B C (j.1 + 1) (s j)) -
        A (k + 2) * C (k + 3) * (∑ s ∈ (compactPathSet (k + 2)).filter
          (fun s : Fin (k + 1) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)),
            ∏ j : Fin (k + 1), compactPathWeight A B C (j.1 + 1) (s j)) := by
  have hsplit : (compactPathSet (k + 4)).filter
        (fun s : Fin (k + 3) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)) =
      (((compactPathSet (k + 3)).filter
        (fun s : Fin (k + 2) → CompactBranchTag ↦ P (s ⟨0, by omega⟩))).image branchB).disjUnion
        (((compactPathSet (k + 2)).filter
          (fun s : Fin (k + 1) → CompactBranchTag ↦ P (s ⟨0, by omega⟩))).image branchAC) (by
            rw [Finset.disjoint_left]; rintro s hs₁ hs₂
            rcases Finset.mem_image.mp hs₁ with ⟨s₁, _, rfl⟩
            rcases Finset.mem_image.mp hs₂ with ⟨s₂, _, h⟩
            exact branchB_ne_branchAC s₁ s₂ h.symm) := by
    rw [compactPathSet_add_four, Finset.filter_disjUnion]; congr 1 <;> ext s <;>
      simp only [Finset.mem_filter, Finset.mem_image]
    · exact ⟨fun ⟨⟨s', hs', heq⟩, hP⟩ ↦ ⟨s', ⟨hs', by rwa [← heq, branchB_zero] at hP⟩, heq⟩,
        fun ⟨s', ⟨hs', hP⟩, heq⟩ ↦ ⟨⟨s', hs', heq⟩, by rwa [← heq, branchB_zero]⟩⟩
    · exact ⟨fun ⟨⟨s', hs', heq⟩, hP⟩ ↦ ⟨s', ⟨hs', by rwa [← heq, branchAC_zero] at hP⟩, heq⟩,
        fun ⟨s', ⟨hs', hP⟩, heq⟩ ↦ ⟨⟨s', hs', heq⟩, by rwa [← heq, branchAC_zero]⟩⟩
  rw [hsplit, Finset.sum_disjUnion,
    Finset.sum_image (g := branchB) (fun _ _ _ _ h ↦ branchB_injective h),
    Finset.sum_image (g := branchAC) (fun _ _ _ _ h ↦ branchAC_injective h)]
  have h1 : (∑ s ∈ (compactPathSet (k + 3)).filter
        (fun s : Fin (k + 2) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)),
        ∏ j : Fin (k + 3), compactPathWeight A B C (j.1 + 1) (branchB s j)) =
      -B (k + 3) * ∑ s ∈ (compactPathSet (k + 3)).filter
        (fun s : Fin (k + 2) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)),
          ∏ j : Fin (k + 2), compactPathWeight A B C (j.1 + 1) (s j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ prod_branchB A B C s
  have h2 : (∑ s ∈ (compactPathSet (k + 2)).filter
        (fun s : Fin (k + 1) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)),
        ∏ j : Fin (k + 3), compactPathWeight A B C (j.1 + 1) (branchAC s j)) =
      (-C (k + 3) * A (k + 2)) * ∑ s ∈ (compactPathSet (k + 2)).filter
        (fun s : Fin (k + 1) → CompactBranchTag ↦ P (s ⟨0, by omega⟩)),
          ∏ j : Fin (k + 1), compactPathWeight A B C (j.1 + 1) (s j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ prod_branchAC A B C s
  rw [h1, h2]; ring

/-- **Three-term recurrence for `D_N^1`.** For every `N ≥ 2` over a commutative ring `R`,
`compactPolyD1 A B C (N + 2) = -B (N + 1) * compactPolyD1 A B C (N + 1) -
  A N * C (N + 1) * compactPolyD1 A B C N`. -/
theorem compactPolyD1_add_two {R : Type*} [CommRing R] (A B C : ℕ → R) {N : ℕ} (hN : 2 ≤ N) :
    compactPolyD1 A B C (N + 2) =
      -B (N + 1) * compactPolyD1 A B C (N + 1) - A N * C (N + 1) * compactPolyD1 A B C N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  rw [show k + 2 + 2 = k + 4 by omega, compactPolyD1_eq_sum A B C (by omega),
    compactPolyD1_eq_sum A B C (by omega), compactPolyD1_eq_sum A B C (by omega)]
  exact compactPoly_filter_sum_add_four A B C k (fun t ↦ t ≠ .tagNegC)

/-- **Three-term recurrence for `D_N^2`.** For every `N ≥ 2` over a commutative ring `R`,
`compactPolyD2 A B C (N + 2) = -B (N + 1) * compactPolyD2 A B C (N + 1) -
  A N * C (N + 1) * compactPolyD2 A B C N`. -/
theorem compactPolyD2_add_two {R : Type*} [CommRing R] (A B C : ℕ → R) {N : ℕ} (hN : 2 ≤ N) :
    compactPolyD2 A B C (N + 2) =
      -B (N + 1) * compactPolyD2 A B C (N + 1) - A N * C (N + 1) * compactPolyD2 A B C N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  rw [show k + 2 + 2 = k + 4 by omega, compactPolyD2_eq_sum A B C (by omega),
    compactPolyD2_eq_sum A B C (by omega), compactPolyD2_eq_sum A B C (by omega)]
  exact compactPoly_filter_sum_add_four A B C k (fun t ↦ t = .tagNegC)


end RecurrenceAndDet

end Papers.arxiv_2209_02873
