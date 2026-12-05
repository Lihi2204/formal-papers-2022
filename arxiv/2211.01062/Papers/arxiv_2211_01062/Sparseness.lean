module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hu, Dieter van Melkebeek, Andrew
   Morgan, "Polynomial Identity Testing via Evaluation of Rational Functions", arXiv:2211.01062,
   https://arxiv.org/abs/2211.01062, DOI: https://doi.org/10.4086/toc.2024.v020a001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01062.Zoom

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Tight Sparseness Lower Bound for RFE Vanishing Ideals

This module formalizes Section 5 (`s.sparse.tex`), proving that `RFE^k_l` hits every nonzero
polynomial with fewer than `Nat.choose (k + l + 2) (l + 1)` monomials:

- `MinMaxOp`, `minDegFilter`, `maxDegFilter`, `applyMinMaxSeq`: the `↓_i` and `↑_i` extremal-degree
  filtering operations on sets of monomials.
- `exists_minMaxSeq_singleton` (`lem.rfe-hits-sparse.claim`): any nonempty set of fewer than
  `C(k + l + 2, l + 1)` monomials can be reduced to a singleton using at most `k` down-operations
  and at most `l` up-operations.
- `rfe_hits_sparse_symbolic`, `rfe_hits_sparse` (`lem.rfe-hits-sparse`): every nonzero polynomial
  with `p.support.card < Nat.choose (k + l + 2) (l + 1)` is hit by `RFE^k_l`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

/-! ### Extremal-degree filtering operations `↓_i` and `↑_i` -/

section MinMaxOps

/-- An operation selecting either minimal (`down i`, `↓_i`) or maximal (`up i`, `↑_i`) degree
monomials in variable `i` (`s.sparse.tex`). -/
inductive MinMaxOp (n : ℕ) where
  | down (i : Fin n)
  | up (i : Fin n)

/-- Filter `M` to monomials minimizing degree in variable `i` (`↓_i(M)`). -/
noncomputable def minDegFilter {n : ℕ} (i : Fin n) (M : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) := by
  classical
  exact M.filter fun m => ∀ m' ∈ M, m i ≤ m' i

/-- Filter `M` to monomials maximizing degree in variable `i` (`↑_i(M)`). -/
noncomputable def maxDegFilter {n : ℕ} (i : Fin n) (M : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) := by
  classical
  exact M.filter fun m => ∀ m' ∈ M, m' i ≤ m i

/-- Apply a single `MinMaxOp` to a set of monomials. -/
noncomputable def applyMinMaxOp {n : ℕ} (op : MinMaxOp n) (M : Finset (Fin n →₀ ℕ)) :
    Finset (Fin n →₀ ℕ) :=
  match op with
  | .down i => minDegFilter i M
  | .up i => maxDegFilter i M

/-- Apply a sequence of `MinMaxOp`s from left to right. -/
noncomputable def applyMinMaxSeq {n : ℕ} :
    List (MinMaxOp n) → Finset (Fin n →₀ ℕ) → Finset (Fin n →₀ ℕ)
  | [], M => M
  | op :: ops, M => applyMinMaxSeq ops (applyMinMaxOp op M)

/-- Count of `down` operations in a sequence. -/
def downCount {n : ℕ} : List (MinMaxOp n) → ℕ
  | [] => 0
  | .down _ :: ops => downCount ops + 1
  | .up _ :: ops => downCount ops

/-- Count of `up` operations in a sequence. -/
def upCount {n : ℕ} : List (MinMaxOp n) → ℕ
  | [] => 0
  | .down _ :: ops => upCount ops
  | .up _ :: ops => upCount ops + 1

/-- Set of variable indices used in `down` operations of `ops`. -/
def downSet {n : ℕ} : List (MinMaxOp n) → Finset (Fin n)
  | [] => ∅
  | .down i :: ops => insert i (downSet ops)
  | .up _ :: ops => downSet ops

/-- Set of variable indices used in `up` operations of `ops`. -/
def upSet {n : ℕ} : List (MinMaxOp n) → Finset (Fin n)
  | [] => ∅
  | .down _ :: ops => upSet ops
  | .up i :: ops => insert i (upSet ops)

/-- `(downSet ops).card ≤ downCount ops`. -/
theorem card_downSet_le {n : ℕ} (ops : List (MinMaxOp n)) :
    (downSet ops).card ≤ downCount ops := by
  induction ops with
  | nil => simp [downSet, downCount]
  | cons op ops ih =>
    cases op with
    | down i =>
      simp only [downSet, downCount]
      exact (Finset.card_insert_le i _).trans (Nat.add_le_add_right ih 1)
    | up i => simpa [downSet, downCount] using ih

/-- `(upSet ops).card ≤ upCount ops`. -/
theorem card_upSet_le {n : ℕ} (ops : List (MinMaxOp n)) :
    (upSet ops).card ≤ upCount ops := by
  induction ops with
  | nil => simp [upSet, upCount]
  | cons op ops ih =>
    cases op with
    | down i => simpa [upSet, upCount] using ih
    | up i =>
      simp only [upSet, upCount]
      exact (Finset.card_insert_le i _).trans (Nat.add_le_add_right ih 1)

private theorem minDegFilter_nonempty {n : ℕ} {i : Fin n} {M : Finset (Fin n →₀ ℕ)}
    (hM : M.Nonempty) : (minDegFilter i M).Nonempty := by
  classical
  obtain ⟨m, hm, hmin⟩ := M.exists_min_image (fun m : Fin n →₀ ℕ => m i) hM
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmin⟩⟩

private theorem maxDegFilter_nonempty {n : ℕ} {i : Fin n} {M : Finset (Fin n →₀ ℕ)}
    (hM : M.Nonempty) : (maxDegFilter i M).Nonempty := by
  classical
  obtain ⟨m, hm, hmax⟩ := M.exists_max_image (fun m : Fin n →₀ ℕ => m i) hM
  exact ⟨m, Finset.mem_filter.mpr ⟨hm, hmax⟩⟩

private theorem applyMinMaxSeq_subset {n : ℕ} (ops : List (MinMaxOp n))
    (M : Finset (Fin n →₀ ℕ)) : applyMinMaxSeq ops M ⊆ M := by
  induction ops generalizing M with
  | nil => exact Finset.Subset.rfl
  | cons op ops ih =>
    refine (ih _).trans ?_
    cases op <;> simp [applyMinMaxOp, minDegFilter, maxDegFilter]

private theorem applyMinMaxSeq_elim {n : ℕ} (ops : List (MinMaxOp n))
    {M : Finset (Fin n →₀ ℕ)} {m0 : Fin n →₀ ℕ} (hm0 : m0 ∈ applyMinMaxSeq ops M) :
    ∀ m ∈ M, m ∈ applyMinMaxSeq ops M ∨
      (∃ i ∈ downSet ops, m0 i < m i) ∨ (∃ i ∈ upSet ops, m i < m0 i) := by
  induction ops generalizing M with
  | nil => intro m hm; exact Or.inl hm
  | cons op ops ih =>
    intro m hm
    have hm0_step : m0 ∈ applyMinMaxOp op M := applyMinMaxSeq_subset ops _ hm0
    by_cases hm_step : m ∈ applyMinMaxOp op M
    · rcases ih hm0 m hm_step with h | ⟨i, hi, hlt⟩ | ⟨i, hi, hlt⟩
      · exact Or.inl h
      · refine Or.inr (Or.inl ⟨i, ?_, hlt⟩)
        cases op <;> simp [downSet, hi]
      · refine Or.inr (Or.inr ⟨i, ?_, hlt⟩)
        cases op <;> simp [upSet, hi]
    · cases op with
      | down i =>
        simp only [applyMinMaxOp, minDegFilter, Finset.mem_filter] at hm0_step hm_step
        have hle : m0 i ≤ m i := hm0_step.2 m hm
        have hlt : m0 i < m i := by
          by_contra hnot
          have heq : m i = m0 i := by omega
          exact hm_step ⟨hm, fun m' hm' => by rw [heq]; exact hm0_step.2 m' hm'⟩
        exact Or.inr (Or.inl ⟨i, by simp [downSet], hlt⟩)
      | up i =>
        simp only [applyMinMaxOp, maxDegFilter, Finset.mem_filter] at hm0_step hm_step
        have hle : m i ≤ m0 i := hm0_step.2 m hm
        have hlt : m i < m0 i := by
          by_contra hnot
          have heq : m i = m0 i := by omega
          exact hm_step ⟨hm, fun m' hm' => by rw [heq]; exact hm0_step.2 m' hm'⟩
        exact Or.inr (Or.inr ⟨i, by simp [upSet], hlt⟩)

/-- **Combinatorial singleton-isolation claim** (`s.sparse.tex`, Claim `lem.rfe-hits-sparse.claim`):
for any nonempty set `M` of fewer than `C(k + l + 2, l + 1)` monomials, there exists a sequence of
at most `k` `down` operations and at most `l` `up` operations reducing `M` to a singleton. -/
theorem exists_minMaxSeq_singleton {n : ℕ} :
    ∀ {N : ℕ} {k l : ℕ} {M : Finset (Fin n →₀ ℕ)},
      M.card = N → M.Nonempty → M.card < (k + l + 2).choose (l + 1) →
      ∃ ops : List (MinMaxOp n),
        downCount ops ≤ k ∧ upCount ops ≤ l ∧ (applyMinMaxSeq ops M).card = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k l M hN hne hlt
    by_cases h1 : M.card = 1
    · exact ⟨[], Nat.zero_le k, Nat.zero_le l, h1⟩
    · have hgt1 : 1 < M.card := by
        have := Finset.Nonempty.card_pos hne
        omega
      obtain ⟨m₁, hm₁, m₂, hm₂, hne12⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨i, hi⟩ : ∃ i : Fin n, m₁ i ≠ m₂ i := by
        by_contra hall
        push Not at hall
        exact hne12 (Finsupp.ext hall)
      let Mdown := minDegFilter i M
      let Mup := maxDegFilter i M
      have hdown_ne : Mdown.Nonempty := minDegFilter_nonempty hne
      have hup_ne : Mup.Nonempty := maxDegFilter_nonempty hne
      have hdisj : Disjoint Mdown Mup := by
        rw [Finset.disjoint_left]
        intro m hmd hmu
        simp only [Mdown, Mup, minDegFilter, maxDegFilter, Finset.mem_filter] at hmd hmu
        have h1le := hmd.2 m₁ hm₁
        have h2le := hmd.2 m₂ hm₂
        have h1ge := hmu.2 m₁ hm₁
        have h2ge := hmu.2 m₂ hm₂
        exact hi (by omega)
      have hsub : Mdown ∪ Mup ⊆ M :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hsum : Mdown.card + Mup.card ≤ M.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      have hdown_lt_N : Mdown.card < N := by
        have := Finset.Nonempty.card_pos hup_ne
        omega
      have hup_lt_N : Mup.card < N := by
        have := Finset.Nonempty.card_pos hdown_ne
        omega
      have hpascal :
          (k + l + 2).choose (l + 1) =
            (k + l + 1).choose (l + 1) + (k + l + 1).choose l :=
        (Nat.choose_succ_succ (k + l + 1) l).trans (add_comm _ _)
      by_cases hbranch : Mdown.card < (k + l + 1).choose (l + 1)
      · have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          rw [zero_add, Nat.choose_self] at hbranch
          have := Finset.Nonempty.card_pos hdown_ne
          omega
        have hk_eq : (k - 1) + l + 2 = k + l + 1 := by omega
        obtain ⟨ops, hdk, hul, hcard⟩ :=
          ih Mdown.card hdown_lt_N (k := k - 1) (l := l) rfl hdown_ne (hk_eq ▸ hbranch)
        exact ⟨.down i :: ops, by simp [downCount]; omega, by simpa [upCount] using hul, hcard⟩
      · have hup_lt : Mup.card < (k + l + 1).choose l := by omega
        have hl_pos : 0 < l := by
          by_contra hl0
          have hl0' : l = 0 := by omega
          subst hl0'
          rw [Nat.choose_zero_right] at hup_lt
          have := Finset.Nonempty.card_pos hup_ne
          omega
        have hl_eq : k + (l - 1) + 2 = k + l + 1 := by omega
        have hl_sub : (l - 1) + 1 = l := by omega
        obtain ⟨ops, hdk, hul, hcard⟩ :=
          ih Mup.card hup_lt_N (k := k) (l := l - 1) rfl hup_ne (by rwa [hl_eq, hl_sub])
        exact ⟨.up i :: ops, by simpa [downCount] using hdk, by simp [upCount]; omega, hcard⟩

end MinMaxOps

/-! ### Sparseness hitting theorem (`lem.rfe-hits-sparse`) -/

section Sparseness

variable {F : Type*} [Field F] {n : ℕ}

/-- **Sparseness bound (symbolic form)** (`s.sparse.tex`, Lemma `lem.rfe-hits-sparse`):
over any field `F`, if `p ≠ 0` has strictly fewer than `C(k + l + 2, l + 1)` monomials in its
support, then `RFE^k_l` symbolically hits `p`. -/
theorem rfe_hits_sparse_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0)
    (hsparse : p.support.card < (k + l + 2).choose (l + 1)) :
    RFESymbolicHits a k l p := by
  classical
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨ops, hdk, hul, hcard⟩ := exists_minMaxSeq_singleton rfl hne hsparse
  obtain ⟨m0, hm0_eq⟩ := Finset.card_eq_one.mp hcard
  have hm0_in_seq : m0 ∈ applyMinMaxSeq ops p.support := by
    rw [hm0_eq]; exact Finset.mem_singleton_self m0
  have hm0_supp : m0 ∈ p.support := applyMinMaxSeq_subset ops p.support hm0_in_seq
  let K := downSet ops
  let L := upSet ops
  have hKcard : K.card ≤ k := (card_downSet_le ops).trans hdk
  have hLcard : L.card ≤ l := (card_upSet_le ops).trans hul
  let dStar : DegreePattern (K ∪ L) := fun j => m0 j.1
  -- Show every monomial in p matching dStar (or satisfying the extremal inequality) must equal m0.
  have hunique : ∀ m ∈ p.support,
      (∀ (j : Fin n) (_ : j ∈ K), m j ≤ m0 j) →
      (∀ (j : Fin n) (_ : j ∈ L), m0 j ≤ m j) → m = m0 := by
    intro m hm hle hge
    rcases applyMinMaxSeq_elim ops hm0_in_seq m hm with hmem | ⟨i, hiK, hlt⟩ | ⟨i, hiL, hlt⟩
    · rw [hm0_eq, Finset.mem_singleton] at hmem; exact hmem
    · exfalso; have := hle i hiK; omega
    · exfalso; have := hge i hiL; omega
  have hext : IsExtremal K L p dStar := by
    rintro d ⟨m, hm, hmatch⟩ hle hge
    have hm_eq : m = m0 := hunique m hm
      (fun j hj => by have := hle j hj; rwa [← hmatch ⟨j, Finset.mem_union_left L hj⟩] at this)
      (fun j hj => by have := hge j hj; rwa [← hmatch ⟨j, Finset.mem_union_right K hj⟩] at this)
    subst hm_eq
    ext j; exact (hmatch j).symm
  -- patternCoeff dStar p is the single monomial m0.filter (· ∉ K ∪ L) with coeff p.coeff m0.
  have hpat_eq :
      patternCoeff dStar p = monomial (m0.filter (· ∉ K ∪ L)) (p.coeff m0) := by
    rw [patternCoeff_eq_sum, Finset.sum_eq_single m0]
    · intro m hm hne'
      exfalso
      rw [Finset.mem_filter] at hm
      exact hne' (hunique m hm.1
        (fun j hj => le_of_eq (hm.2 ⟨j, Finset.mem_union_left L hj⟩))
        (fun j hj => le_of_eq (hm.2 ⟨j, Finset.mem_union_right K hj⟩).symm))
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hm0_supp, fun _ => rfl⟩)
  -- Evaluate patternCoeff dStar p at rfeTestPoint a K L (z = 1): nonzero!
  have heval_ne : eval (fun i => (1 : F) * rfeTestPoint a K L i) (patternCoeff dStar p) ≠ 0 := by
    rw [hpat_eq, MvPolynomial.eval_monomial]
    refine mul_ne_zero (MvPolynomial.mem_support_iff.mp hm0_supp) ?_
    rw [Finsupp.prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
    have hi_not : i ∉ K ∪ L := by
      by_contra h
      simp [h] at hi
    rw [one_mul]
    exact pow_ne_zero _ (rfeTestPoint_ne_zero ha K L hi_not)
  have hhit := zoom_lemma_symbolic ha K L hext heval_ne
  intro hmem
  exact hhit (rfeSymbolicIdeal_antitone hKcard hLcard hmem)

/-- **Sparseness bound (pointwise form over infinite fields)** (`s.sparse.tex`, Lemma
`lem.rfe-hits-sparse`): every nonzero polynomial with fewer than `C(k + l + 2, l + 1)` monomials
is hit by `RFE^k_l`. -/
theorem rfe_hits_sparse [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p ≠ 0)
    (hsparse : p.support.card < (k + l + 2).choose (l + 1)) :
    RFEHits a k l p :=
  rfeHits_iff_rfeSymbolicHits.mpr (rfe_hits_sparse_symbolic ha hp hsparse)

end Sparseness

end Papers.arxiv_2211_01062
