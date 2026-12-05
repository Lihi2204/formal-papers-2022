module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14023.Defs
public import Papers.arxiv_2204_14023.GridModel

import Mathlib.Data.Fintype.Card

/-!
# Step-Insertion Bijection for Generalized $k_t$-Dyck Paths

This module formalizes the introductory step-insertion correspondence from Section 3 of
`arXiv:2204.14023v1` under standard Lean axioms: for $t < k$, inserting an up-step immediately
before every up-step starting at height $0 \equiv k \pmod{k}$ yields a bijection between
$k_t$-Dyck paths with down-step height statistics $(a_1, \ldots, a_k)$ and $(k + 1)_t$-Dyck
paths with statistics $(0, a_1, \ldots, a_k)$, together with its $d$-fold inductive extension to
$(k + d)_t$-Dyck paths with $(0, \ldots, 0, a_1, \ldots, a_k)$.

## Main declarations

- `Papers.arxiv_2204_14023.insertUpAtModZero`, `Papers.arxiv_2204_14023.deleteUpAtModZero`,
  `Papers.arxiv_2204_14023.expandUpCount`, `Papers.arxiv_2204_14023.contractUpCount`:
  step-level up-step insertion/deletion maps and cumulative up-step count transport.
- `Papers.arxiv_2204_14023.insertStepPath`, `Papers.arxiv_2204_14023.deleteStepPath`,
  `Papers.arxiv_2204_14023.equivSuccKPathsWithModCounts`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_succ_cons_zero`: step-insertion bijection
  from $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ to
  $\mathcal{K}_{k + 1, t}^n(0, a_1, \ldots, a_k)$ for $t < k$.
- `Papers.arxiv_2204_14023.padZeros`,
  `Papers.arxiv_2204_14023.equivAddKPathsWithModCounts`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_add_padZeros`: $d$-fold inductive
  step-insertion bijection to $\mathcal{K}_{k + d, t}^n(0, \ldots, 0, a_1, \ldots, a_k)$.

## Source correspondence

- `modk.tex` (lines 723–730, Section 3 step-insertion
  correspondence and inductive extension): `insertUpAtModZero`, `deleteUpAtModZero`,
  `expandUpCount`, `contractUpCount`, `insertStepPath`, `deleteStepPath`,
  `equivSuccKPathsWithModCounts`, `card_pathsWithModCounts_succ_cons_zero`, `padZeros`,
  `equivAddKPathsWithModCounts`, `card_pathsWithModCounts_add_padZeros`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_14023

/-! ### Step-insertion bijection from $k_t$-Dyck paths to $(k + 1)_t$-Dyck paths -/

/-- Insert an extra `.U` step immediately before every `.U` step whose running `.U`-count `c` is
congruent to `0` modulo `k` (up-steps starting at height `0 ≡ k (mod k)`). -/
def insertUpAtModZero (k c : ℕ) : List DyckStep → List DyckStep
  | [] => []
  | .U :: rest =>
    if c % k = 0 then .U :: .U :: insertUpAtModZero k (c + 1) rest
    else .U :: insertUpAtModZero k (c + 1) rest
  | .D :: rest => .D :: insertUpAtModZero k c rest

@[simp, grind =] theorem insertUpAtModZero_nil (k c : ℕ) :
    insertUpAtModZero k c [] = [] := by rfl

@[simp, grind =] theorem insertUpAtModZero_cons_U (k c : ℕ) (rest : List DyckStep) :
    insertUpAtModZero k c (.U :: rest) =
      if c % k = 0 then .U :: .U :: insertUpAtModZero k (c + 1) rest
      else .U :: insertUpAtModZero k (c + 1) rest := by rfl

@[simp, grind =] theorem insertUpAtModZero_cons_D (k c : ℕ) (rest : List DyckStep) :
    insertUpAtModZero k c (.D :: rest) = .D :: insertUpAtModZero k c rest := by rfl

/-- Inverse step-deletion map removing each `.U` step whose running `.U`-count `c` in the
`(k + 1)`-path is congruent to `0` modulo `k + 1`. -/
def deleteUpAtModZero (k c : ℕ) : List DyckStep → List DyckStep
  | [] => []
  | .U :: rest =>
    if c % (k + 1) = 0 then deleteUpAtModZero k (c + 1) rest
    else .U :: deleteUpAtModZero k (c + 1) rest
  | .D :: rest => .D :: deleteUpAtModZero k c rest

@[simp, grind =] theorem deleteUpAtModZero_nil (k c : ℕ) :
    deleteUpAtModZero k c [] = [] := by rfl

@[simp, grind =] theorem deleteUpAtModZero_cons_U (k c : ℕ) (rest : List DyckStep) :
    deleteUpAtModZero k c (.U :: rest) =
      if c % (k + 1) = 0 then deleteUpAtModZero k (c + 1) rest
      else .U :: deleteUpAtModZero k (c + 1) rest := by rfl

@[simp, grind =] theorem deleteUpAtModZero_cons_D (k c : ℕ) (rest : List DyckStep) :
    deleteUpAtModZero k c (.D :: rest) = .D :: deleteUpAtModZero k c rest := by rfl

/-- Cumulative `.U`-step count in `insertUpAtModZero k 0` after `u` original `.U`-steps. -/
def expandUpCount (k u : ℕ) : ℕ := u + (u + (k - 1)) / k

/-- Cumulative `.U`-step count retained by `deleteUpAtModZero k 0` out of `u'` `.U`-steps. -/
def contractUpCount (k u' : ℕ) : ℕ := u' - (u' + k) / (k + 1)

private lemma decomp_div_mod {k : ℕ} (hk : 0 < k) (x : ℕ) : ∃ q r, r < k ∧ x = q * k + r :=
  ⟨x / k, x % k, Nat.mod_lt x hk, by have := Nat.div_add_mod x k; rw [mul_comm] at this; omega⟩

private lemma expandUpCount_mul {k : ℕ} (hk : 0 < k) (q : ℕ) :
    expandUpCount k (q * k) = q * (k + 1) := by
  rw [expandUpCount, show q * k + (k - 1) = (k - 1) + q * k by omega,
    Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]; ring

/-- Explicit formula on `q * k + r + 1` for `r < k`: maps to `q * (k + 1) + r + 2`. -/
theorem expandUpCount_mul_add {k q r : ℕ} (hr : r < k) :
    expandUpCount k (q * k + r + 1) = q * (k + 1) + r + 2 := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  rw [expandUpCount, show q * k + r + 1 + (k - 1) = r + (q + 1) * k by ring_nf; omega,
    Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, zero_add]; ring

@[simp, grind =] theorem expandUpCount_zero {k : ℕ} (hk : 0 < k) :
    expandUpCount k 0 = 0 := by simpa using expandUpCount_mul hk 0

private lemma contractUpCount_mul (k q : ℕ) : contractUpCount k (q * (k + 1)) = q * k := by
  rw [contractUpCount, show q * (k + 1) + k = k + q * (k + 1) by omega,
    Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt (Nat.lt_succ_self k), zero_add]
  have hmul : q * (k + 1) = q * k + q := Nat.mul_succ q k; omega

private lemma contractUpCount_mul_add_of_pos {k q s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    contractUpCount k (q * (k + 1) + s) = q * k + (s - 1) := by
  rw [contractUpCount,
    show q * (k + 1) + s + k = (s - 1) + (q + 1) * (k + 1) by rw [Nat.succ_mul]; omega,
    Nat.add_mul_div_right _ _ (Nat.succ_pos k), Nat.div_eq_of_lt (by omega), zero_add]
  have hmul : q * (k + 1) = q * k + q := Nat.mul_succ q k; omega

@[simp, grind =] theorem contractUpCount_zero (k : ℕ) : contractUpCount k 0 = 0 := by
  simpa using contractUpCount_mul k 0

private lemma expandUpCount_succ_mod_zero {k c : ℕ} (hk : 0 < k) (hc : c % k = 0) :
    expandUpCount k (c + 1) = expandUpCount k c + 2 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hc
  rw [mul_comm k q, expandUpCount_mul hk q, show q * k + 1 = q * k + 0 + 1 by omega,
    expandUpCount_mul_add hk]

private lemma expandUpCount_succ_mod_ne_zero {k c : ℕ} (hk : 0 < k) (hc : c % k ≠ 0) :
    expandUpCount k (c + 1) = expandUpCount k c + 1 ∧ expandUpCount k c % (k + 1) ≠ 0 := by
  obtain ⟨q, r, hr, rfl⟩ := decomp_div_mod hk c
  have hr0 : r ≠ 0 := by rintro rfl; simp at hc
  rw [show q * k + r = q * k + (r - 1) + 1 by omega, expandUpCount_mul_add (by omega),
    show q * k + (r - 1) + 1 + 1 = q * k + r + 1 by omega, expandUpCount_mul_add hr]
  refine ⟨by omega, ?_⟩
  rw [show q * (k + 1) + (r - 1) + 2 = (r + 1) + q * (k + 1) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma contractUpCount_succ {k c : ℕ} :
    contractUpCount k (c + 1) = contractUpCount k c + if c % (k + 1) = 0 then 0 else 1 := by
  obtain ⟨q, s, hs, rfl⟩ := decomp_div_mod (by omega : 0 < k + 1) c
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
  rcases eq_or_ne s 0 with rfl | hs0
  · by_cases hk : k = 0
    · subst hk; simp [contractUpCount]
    · simp only [↓reduceIte, add_zero]
      rw [contractUpCount_mul, contractUpCount_mul_add_of_pos (by omega) (by omega)]; simp
  · simp only [hs0, ↓reduceIte]
    rcases (by omega : s < k ∨ s = k) with hlt | hsk
    · rw [show q * (k + 1) + s + 1 = q * (k + 1) + (s + 1) by omega,
        contractUpCount_mul_add_of_pos (by omega) (by omega),
        contractUpCount_mul_add_of_pos (by omega) (by omega)]; omega
    · subst hsk
      rw [show q * (s + 1) + s + 1 = (q + 1) * (s + 1) by ring, contractUpCount_mul,
        contractUpCount_mul_add_of_pos (by omega) le_rfl]
      have hmul : (q + 1) * s = q * s + s := Nat.succ_mul q s; omega

private lemma expandUpCount_contractUpCount {k u' : ℕ} (hk : 0 < k) (hu' : u' % (k + 1) ≠ 1) :
    expandUpCount k (contractUpCount k u') = u' := by
  obtain ⟨q, s, hs, rfl⟩ := decomp_div_mod (by omega : 0 < k + 1) u'
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [add_zero, contractUpCount_mul, expandUpCount_mul hk]
  · have hs1 : s ≠ 1 := by
      rintro rfl; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs] at hu'; exact hu' rfl
    rw [contractUpCount_mul_add_of_pos (by omega) (by omega),
      show q * k + (s - 1) = q * k + (s - 2) + 1 by omega, expandUpCount_mul_add (by omega)]
    omega

/-- `deleteUpAtModZero` is the exact step-level left inverse of `insertUpAtModZero`. -/
theorem deleteUpAtModZero_insertUpAtModZero {k : ℕ} (hk : 0 < k) (c : ℕ) (l : List DyckStep) :
    deleteUpAtModZero k (expandUpCount k c) (insertUpAtModZero k c l) = l := by
  induction l generalizing c with
  | nil => rfl
  | cons s rest ih => cases s with
    | D => simp [ih c]
    | U =>
      by_cases hmod : c % k = 0
      · obtain ⟨q, hcq⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hcq' : c = q * k := by rw [hcq, mul_comm]
        subst hcq'
        have hm0 : (q * (k + 1)) % (k + 1) = 0 := Nat.mul_mod_left q (k + 1)
        have hm1 : (q * (k + 1) + 1) % (k + 1) ≠ 0 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hstep := expandUpCount_succ_mod_zero hk (Nat.mul_mod_left q k)
        simp only [insertUpAtModZero_cons_U, Nat.mul_mod_left, ↓reduceIte,
          deleteUpAtModZero_cons_U, expandUpCount_mul hk q, hm0, hm1]
        rw [show q * (k + 1) + 1 + 1 = expandUpCount k (q * k + 1) by
          rw [hstep, expandUpCount_mul hk q], ih (q * k + 1)]
      · have ⟨hstep, hm⟩ := expandUpCount_succ_mod_ne_zero hk hmod
        simp only [insertUpAtModZero_cons_U, hmod, ↓reduceIte, deleteUpAtModZero_cons_U, hm]
        rw [← hstep, ih (c + 1)]

/-- `insertUpAtModZero` commutes with `GenDyckPath.upCountsFrom` via `expandUpCount`. -/
theorem upCountsFrom_insertUpAtModZero {k : ℕ} (hk : 0 < k) (c : ℕ) (l : List DyckStep) :
    GenDyckPath.upCountsFrom (expandUpCount k c) (insertUpAtModZero k c l) =
      (GenDyckPath.upCountsFrom c l).map (expandUpCount k) := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih => cases s with
    | D => simp [ih c]
    | U =>
      by_cases hmod : c % k = 0
      · have hstep := expandUpCount_succ_mod_zero hk hmod
        simp only [insertUpAtModZero_cons_U, hmod, ↓reduceIte, GenDyckPath.upCountsFrom_cons_U]
        rw [show expandUpCount k c + 1 + 1 = expandUpCount k (c + 1) by omega, ih (c + 1)]
      · have hstep := (expandUpCount_succ_mod_ne_zero hk hmod).1
        simp only [insertUpAtModZero_cons_U, hmod, ↓reduceIte, GenDyckPath.upCountsFrom_cons_U]
        rw [← hstep, ih (c + 1)]

/-- `deleteUpAtModZero` commutes with `GenDyckPath.upCountsFrom` via `contractUpCount`. -/
theorem upCountsFrom_deleteUpAtModZero (k c : ℕ) (l : List DyckStep) :
    GenDyckPath.upCountsFrom (contractUpCount k c) (deleteUpAtModZero k c l) =
      (GenDyckPath.upCountsFrom c l).map (contractUpCount k) := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih => cases s with
    | D => simp [ih c]
    | U =>
      have hstep := contractUpCount_succ (k := k) (c := c)
      by_cases hmod : c % (k + 1) = 0
      · simp only [deleteUpAtModZero_cons_U, hmod, ↓reduceIte, GenDyckPath.upCountsFrom_cons_U]
        simp only [hmod, ↓reduceIte, add_zero] at hstep; rw [← hstep, ih (c + 1)]
      · simp only [deleteUpAtModZero_cons_U, hmod, ↓reduceIte, GenDyckPath.upCountsFrom_cons_U]
        simp only [hmod, ↓reduceIte] at hstep; rw [← hstep, ih (c + 1)]

private lemma count_D_insertUpAtModZero (k c : ℕ) (l : List DyckStep) :
    (insertUpAtModZero k c l).count .D = l.count .D := by
  induction l generalizing c with
  | nil => rfl
  | cons s rest ih => cases s <;> [by_cases h : c % k = 0 <;> simp [h, ih]; simp [ih]]

private lemma count_U_insertUpAtModZero {k : ℕ} (hk : 0 < k) (c : ℕ) (l : List DyckStep) :
    expandUpCount k c + (insertUpAtModZero k c l).count .U = expandUpCount k (c + l.count .U) := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih => cases s with
    | D => simp [ih c]
    | U =>
      by_cases hmod : c % k = 0
      · have hstep := expandUpCount_succ_mod_zero hk hmod
        simp only [insertUpAtModZero_cons_U, hmod, ↓reduceIte, List.count_cons_self]
        rw [show c + (rest.count .U + 1) = c + 1 + rest.count .U by omega, ← ih (c + 1)]; omega
      · have hstep := (expandUpCount_succ_mod_ne_zero hk hmod).1
        simp only [insertUpAtModZero_cons_U, hmod, ↓reduceIte, List.count_cons_self]
        rw [show c + (rest.count .U + 1) = c + 1 + rest.count .U by omega, ← ih (c + 1)]; omega

private lemma count_D_deleteUpAtModZero (k c : ℕ) (l : List DyckStep) :
    (deleteUpAtModZero k c l).count .D = l.count .D := by
  induction l generalizing c with
  | nil => rfl
  | cons s rest ih => cases s <;> [by_cases h : c % (k + 1) = 0 <;> simp [h, ih]; simp [ih]]

private lemma count_U_deleteUpAtModZero (k c : ℕ) (l : List DyckStep) :
    contractUpCount k c + (deleteUpAtModZero k c l).count .U =
      contractUpCount k (c + l.count .U) := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih => cases s with
    | D => simp [ih c]
    | U =>
      have hstep := contractUpCount_succ (k := k) (c := c)
      by_cases hmod : c % (k + 1) = 0 <;>
        simp only [deleteUpAtModZero_cons_U, hmod, ↓reduceIte, List.count_cons_self]
      · simp only [hmod, ↓reduceIte, add_zero] at hstep
        rw [show c + (rest.count .U + 1) = c + 1 + rest.count .U by omega, ← ih (c + 1), hstep]
      · simp only [hmod, ↓reduceIte] at hstep
        rw [show c + (rest.count .U + 1) = c + 1 + rest.count .U by omega, ← ih (c + 1), hstep]
        omega

/-- Equivalence of the lower-boundary grid condition under `expandUpCount` for `t < k` and
`1 ≤ u`. -/
theorem mul_le_expandUpCount_add_iff {k t m u : ℕ} (ht : t < k) (hu : 1 ≤ u) :
    (m + 1) * (k + 1) ≤ expandUpCount k u + t ↔ (m + 1) * k ≤ u + t := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  obtain ⟨q, r, hr, _⟩ := decomp_div_mod hk (u - 1)
  rw [show u = q * k + r + 1 by omega, expandUpCount_mul_add hr]
  constructor <;> intro h
  · have hlt : (m + 1) * (k + 1) < (q + 2) * (k + 1) := by nlinarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)) with h1 | h1
    · exact le_trans (Nat.mul_le_mul_right k (Nat.lt_succ_iff.mp h1)) (by omega)
    · rw [h1] at h ⊢; nlinarith
  · have hlt : (m + 1) * k < (q + 2) * k := by nlinarith
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)) with h1 | h1
    · exact le_trans (Nat.mul_le_mul_right (k + 1) (Nat.lt_succ_iff.mp h1)) (by omega)
    · rw [h1] at h ⊢; nlinarith

private lemma length_upCountsFrom_eq (c : ℕ) (l : List DyckStep) :
    (GenDyckPath.upCountsFrom c l).length = l.count .D := by
  induction l generalizing c with | nil => simp | cons s rest ih => cases s <;> simp [ih]

private lemma upCountsFrom_append_eq (c : ℕ) (l₁ l₂ : List DyckStep) :
    GenDyckPath.upCountsFrom c (l₁ ++ l₂) =
      GenDyckPath.upCountsFrom c l₁ ++ GenDyckPath.upCountsFrom (c + l₁.count .U) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons s rest ih => cases s with
    | U =>
      simp only [List.cons_append, GenDyckPath.upCountsFrom_cons_U, List.count_cons_self]
      rw [ih (c + 1), show c + (rest.count .U + 1) = c + 1 + rest.count .U by omega]
    | D => simp [ih c]

private lemma mem_upCountsFrom_le_total (c : ℕ) (l : List DyckStep) {x : ℕ}
    (hx : x ∈ GenDyckPath.upCountsFrom c l) : x ≤ c + l.count .U := by
  induction l generalizing c with
  | nil => simp at hx
  | cons s rest ih => cases s with
    | U => rw [GenDyckPath.upCountsFrom_cons_U] at hx; have := ih (c + 1) hx; simp; omega
    | D =>
      simp only [GenDyckPath.upCountsFrom_cons_D, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · omega
      · have := ih c hx'; rw [List.count_cons_of_ne (by decide)]; omega

private lemma height_ge_of_upCountsFrom_bound {K t n : ℕ} {l : List DyckStep} (hD : l.count .D = n)
    (hbound : ∀ m : Fin n, (m.val + 1) * K ≤ (GenDyckPath.upCountsFrom 0 l)[m.val]'(by
      rw [length_upCountsFrom_eq, hD]; exact m.isLt) + t) :
    ∀ m ≤ l.length, -(t : ℤ) ≤ ((l.take m).map (GenDyckPath.stepDisplacement K)).sum := by
  intro m _; rw [GenDyckPath.sum_map_stepDisplacement]
  set d := (l.take m).count .D
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [hd0]; omega
  · have hd_lt : d - 1 < n := by
      have : l.count .D = (l.take m).count .D + (l.drop m).count .D := by
        rw [← List.count_append, List.take_append_drop]
      omega
    have happ : GenDyckPath.upCountsFrom 0 l = GenDyckPath.upCountsFrom 0 (l.take m) ++
        GenDyckPath.upCountsFrom ((l.take m).count .U) (l.drop m) := by
      conv_lhs => rw [← List.take_append_drop m l]
      simpa using upCountsFrom_append_eq 0 (l.take m) (l.drop m)
    have hd_lt_take : d - 1 < (GenDyckPath.upCountsFrom 0 (l.take m)).length := by
      rw [length_upCountsFrom_eq]; omega
    have hle_U : (GenDyckPath.upCountsFrom 0 l)[d - 1]'(by
        rw [length_upCountsFrom_eq, hD]; exact hd_lt) ≤ (l.take m).count .U := by
      have hget : (GenDyckPath.upCountsFrom 0 l)[d - 1]'(by
          rw [length_upCountsFrom_eq, hD]; exact hd_lt) =
          (GenDyckPath.upCountsFrom 0 (l.take m))[d - 1]'hd_lt_take := by
        simp [happ, List.getElem_append_left hd_lt_take]
      rw [hget]; simpa using mem_upCountsFrom_le_total 0 (l.take m) (List.getElem_mem _)
    have hb := hbound ⟨d - 1, hd_lt⟩
    simp only at hb; rw [Nat.sub_add_cancel hdpos] at hb
    have hmul_eq : ((d * K : ℕ) : ℤ) = (K : ℤ) * (d : ℤ) := by push_cast; ring
    have hboundZ : ((d * K : ℕ) : ℤ) ≤ ((l.take m).count .U : ℤ) + (t : ℤ) := by
      exact_mod_cast le_trans hb (Nat.add_le_add_right hle_U t)
    linarith

/-- Map a $k_t$-Dyck path (`t < k`) to a `(k + 1)_t`-Dyck path via `insertUpAtModZero k 0`. -/
def insertStepPath {k t n : ℕ} (ht : t < k) (p : GenDyckPath k t n) :
    GenDyckPath (k + 1) t n where
  steps := insertUpAtModZero k 0 p.steps
  count_up := by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
    have h := count_U_insertUpAtModZero hk 0 p.steps
    rw [expandUpCount_zero hk, zero_add, zero_add, p.count_up, mul_comm k n,
      expandUpCount_mul hk] at h
    simpa [mul_comm] using h
  count_down := by rw [count_D_insertUpAtModZero, p.count_down]
  height_ge := by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
    apply height_ge_of_upCountsFrom_bound (by rw [count_D_insertUpAtModZero, p.count_down])
    intro m
    have hup := upCountsFrom_insertUpAtModZero hk 0 p.steps
    rw [expandUpCount_zero hk] at hup
    have hget : (GenDyckPath.upCountsFrom 0 (insertUpAtModZero k 0 p.steps))[m.val]'(by
        rw [length_upCountsFrom_eq, count_D_insertUpAtModZero, p.count_down]; exact m.isLt) =
        expandUpCount k (p.upBeforeDown m) := by
      simp [hup, GenDyckPath.upBeforeDown_eq_upCountsFrom]
    rw [hget, mul_le_expandUpCount_add_iff ht (p.one_le_upBeforeDown ht m)]
    exact (GenDyckPath.isValidUpSeq_iff.mp p.isValidUpSeq_upBeforeDown).2.2 m

@[simp, grind =] theorem steps_insertStepPath {k t n : ℕ} (ht : t < k) (p : GenDyckPath k t n) :
    (insertStepPath ht p).steps = insertUpAtModZero k 0 p.steps := by rfl

@[simp, grind =] theorem upBeforeDown_insertStepPath {k t n : ℕ} (ht : t < k)
    (p : GenDyckPath k t n) (m : Fin n) :
    (insertStepPath ht p).upBeforeDown m = expandUpCount k (p.upBeforeDown m) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  have hup := upCountsFrom_insertUpAtModZero hk 0 p.steps
  rw [expandUpCount_zero hk] at hup; simp [GenDyckPath.upBeforeDown_eq_upCountsFrom, hup]

private lemma expandUpCount_not_modEq_one {k u : ℕ} (hk : 0 < k) (hu : 1 ≤ u) :
    ¬ ((expandUpCount k u : ℤ) ≡ (1 : ℤ) [ZMOD ((k + 1 : ℕ) : ℤ)]) := by
  change ¬ ((expandUpCount k u : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ((k + 1 : ℕ) : ℤ)])
  rw [Int.natCast_modEq_iff, Nat.ModEq]
  obtain ⟨q, r, hr, _⟩ := decomp_div_mod hk (u - 1)
  rw [show u = q * k + r + 1 by omega, expandUpCount_mul_add hr,
    show q * (k + 1) + r + 2 = (r + 2) + q * (k + 1) by omega, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with h | h
  · rw [show r + 2 = k + 1 by omega, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma expandUpCount_modEq_succ_iff {k u : ℕ} (hk : 0 < k) (hu : 1 ≤ u) (j : Fin k) :
    ((expandUpCount k u : ℤ) ≡ ((j.succ).val + 1 : ℤ) [ZMOD ((k + 1 : ℕ) : ℤ)]) ↔
      ((u : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)]) := by
  change ((expandUpCount k u : ℤ) ≡ ((j.val + 2 : ℕ) : ℤ) [ZMOD ((k + 1 : ℕ) : ℤ)]) ↔
    ((u : ℤ) ≡ ((j.val + 1 : ℕ) : ℤ) [ZMOD (k : ℤ)])
  rw [Int.natCast_modEq_iff, Int.natCast_modEq_iff, Nat.ModEq, Nat.ModEq]
  obtain ⟨q, r, hr, _⟩ := decomp_div_mod hk (u - 1)
  rw [show u = q * k + r + 1 by omega, expandUpCount_mul_add hr,
    show q * (k + 1) + r + 2 = (r + 2) + q * (k + 1) by omega,
    show q * k + r + 1 = (r + 1) + q * k by omega,
    Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  have hj := j.isLt
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hre | hrl <;>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hje | hjl
  · rw [show r + 2 = k + 1 by omega, show j.val + 2 = k + 1 by omega,
      show r + 1 = k by omega, show j.val + 1 = k by omega]; simp
  · rw [show r + 2 = k + 1 by omega, show r + 1 = k by omega, Nat.mod_self, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
  · rw [show j.val + 2 = k + 1 by omega, show j.val + 1 = k by omega, Nat.mod_self, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; constructor <;> omega

/-- `insertStepPath` prepends `0` to `downStepCountMod`. -/
@[simp, grind =]
theorem downStepCountMod_insertStepPath {k t n : ℕ} (ht : t < k) (p : GenDyckPath k t n) :
    (insertStepPath ht p).downStepCountMod = Fin.cons 0 p.downStepCountMod := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  ext j'; refine Fin.cases ?_ (fun j ↦ ?_) j'
  · simp only [GenDyckPath.downStepCountMod_eq_card_upBeforeDown, Fin.cons_zero, Fin.val_zero,
      Nat.cast_zero, zero_add, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_filter, Finset.mem_univ, true_and, upBeforeDown_insertStepPath]
    exact fun m ↦ expandUpCount_not_modEq_one hk (p.one_le_upBeforeDown ht m)
  · rw [GenDyckPath.downStepCountMod_eq_card_upBeforeDown, Fin.cons_succ,
      GenDyckPath.downStepCountMod_eq_card_upBeforeDown]
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      upBeforeDown_insertStepPath]
    exact expandUpCount_modEq_succ_iff hk (p.one_le_upBeforeDown ht m) j

private lemma upBeforeDown_mod_ne_one {k t n : ℕ} (hk : 0 < k)
    {p' : GenDyckPath (k + 1) t n} (h0 : p'.downStepCountMod 0 = 0) (m : Fin n) :
    p'.upBeforeDown m % (k + 1) ≠ 1 := by
  simp only [GenDyckPath.downStepCountMod_eq_card_upBeforeDown, Fin.val_zero, Nat.cast_zero,
    zero_add, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter,
    Finset.mem_univ, true_and] at h0
  intro hmod; apply h0 m
  change ((p'.upBeforeDown m : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ((k + 1 : ℕ) : ℤ)]
  rw [Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]; exact hmod

/-- Inverse path-level map deleting the inserted `.U` steps from a `(k + 1)_t`-Dyck path having
zero down-steps in residue class `1 (mod k + 1)`. -/
def deleteStepPath {k t n : ℕ} (ht : t < k) (p' : GenDyckPath (k + 1) t n)
    (h0 : p'.downStepCountMod 0 = 0) : GenDyckPath k t n where
  steps := deleteUpAtModZero k 0 p'.steps
  count_up := by
    have h := count_U_deleteUpAtModZero k 0 p'.steps
    rw [contractUpCount_zero, zero_add, zero_add, p'.count_up, mul_comm (k + 1) n,
      contractUpCount_mul] at h; simpa [mul_comm] using h
  count_down := by rw [count_D_deleteUpAtModZero, p'.count_down]
  height_ge := by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
    apply height_ge_of_upCountsFrom_bound (by rw [count_D_deleteUpAtModZero, p'.count_down])
    intro m
    have hup := upCountsFrom_deleteUpAtModZero k 0 p'.steps; rw [contractUpCount_zero] at hup
    have hget : (GenDyckPath.upCountsFrom 0 (deleteUpAtModZero k 0 p'.steps))[m.val]'(by
        rw [length_upCountsFrom_eq, count_D_deleteUpAtModZero, p'.count_down]; exact m.isLt) =
        contractUpCount k (p'.upBeforeDown m) := by
      simp [hup, GenDyckPath.upBeforeDown_eq_upCountsFrom]
    rw [hget]
    have hne1 := upBeforeDown_mod_ne_one hk h0 m
    have hpos' := p'.one_le_upBeforeDown (Nat.lt_succ_of_lt ht) m
    have hge2 : 2 ≤ p'.upBeforeDown m := by
      rcases eq_or_lt_of_le hpos' with heq | hlt
      · exfalso; apply hne1; rw [← heq, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]
      · omega
    have h1 : 1 ≤ contractUpCount k (p'.upBeforeDown m) := by
      rw [contractUpCount]
      have : (p'.upBeforeDown m + k) / (k + 1) < p'.upBeforeDown m := by
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos k)]; nlinarith
      omega
    rw [← mul_le_expandUpCount_add_iff ht h1, expandUpCount_contractUpCount hk hne1]
    exact (GenDyckPath.isValidUpSeq_iff.mp p'.isValidUpSeq_upBeforeDown).2.2 m

@[simp, grind =] theorem steps_deleteStepPath {k t n : ℕ} (ht : t < k)
    (p' : GenDyckPath (k + 1) t n) (h0 : p'.downStepCountMod 0 = 0) :
    (deleteStepPath ht p' h0).steps = deleteUpAtModZero k 0 p'.steps := by rfl

private lemma insertStepPath_deleteStepPath {k t n : ℕ} (ht : t < k)
    (p' : GenDyckPath (k + 1) t n) (h0 : p'.downStepCountMod 0 = 0) :
    insertStepPath ht (deleteStepPath ht p' h0) = p' := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  apply GenDyckPath.upBeforeDown_injective; ext m
  have hup := upCountsFrom_deleteUpAtModZero k 0 p'.steps; rw [contractUpCount_zero] at hup
  have hdel : (deleteStepPath ht p' h0).upBeforeDown m = contractUpCount k (p'.upBeforeDown m) := by
    simp [GenDyckPath.upBeforeDown_eq_upCountsFrom, hup]
  rw [upBeforeDown_insertStepPath, hdel,
    expandUpCount_contractUpCount hk (upBeforeDown_mod_ne_one hk h0 m)]

/-- Step-insertion bijection between $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ and
$\mathcal{K}_{k + 1, t}^n(0, a_1, \ldots, a_k)$ for $t < k$. -/
def equivSuccKPathsWithModCounts {k t : ℕ} (ht : t < k) (n : ℕ) (a : Fin k → ℕ) :
    {p : GenDyckPath k t n // p.downStepCountMod = a} ≃
      {p' : GenDyckPath (k + 1) t n // p'.downStepCountMod = Fin.cons 0 a} where
  toFun p := ⟨insertStepPath ht p.1, by rw [downStepCountMod_insertStepPath, p.2]⟩
  invFun p' :=
    ⟨deleteStepPath ht p'.1 (by simpa using congrFun p'.2 0), by
      have h0 : p'.1.downStepCountMod 0 = 0 := by simpa using congrFun p'.2 0
      have hmod := downStepCountMod_insertStepPath ht (deleteStepPath ht p'.1 h0)
      rw [insertStepPath_deleteStepPath ht p'.1 h0, p'.2] at hmod
      ext j; simpa using (congrFun hmod j.succ).symm⟩
  left_inv p := by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
    ext1; ext1; change deleteUpAtModZero k 0 (insertUpAtModZero k 0 p.1.steps) = p.1.steps
    simpa [expandUpCount_zero hk] using deleteUpAtModZero_insertUpAtModZero hk 0 p.1.steps
  right_inv p' := by
    ext1; exact insertStepPath_deleteStepPath ht p'.1 (by simpa using congrFun p'.2 0)

@[simp, grind =] theorem steps_equivSuccKPathsWithModCounts {k t : ℕ} (ht : t < k) (n : ℕ)
    (a : Fin k → ℕ) (p : {p : GenDyckPath k t n // p.downStepCountMod = a}) :
    (equivSuccKPathsWithModCounts ht n a p).1.steps = insertUpAtModZero k 0 p.1.steps := by rfl

@[simp, grind =] theorem steps_equivSuccKPathsWithModCounts_symm {k t : ℕ} (ht : t < k) (n : ℕ)
    (a : Fin k → ℕ) (p' : {p' : GenDyckPath (k + 1) t n // p'.downStepCountMod = Fin.cons 0 a}) :
    ((equivSuccKPathsWithModCounts ht n a).symm p').1.steps =
      deleteUpAtModZero k 0 p'.1.steps := by rfl

/-- Cardinality equality $|\mathcal{K}_{k + 1, t}^n(0, a_1, \ldots, a_k)| =
|\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)|$ for $t < k$. -/
theorem card_pathsWithModCounts_succ_cons_zero {k t : ℕ} (ht : t < k) (n : ℕ) (a : Fin k → ℕ) :
    #(GenDyckPath.pathsWithModCounts (k + 1) t n (Fin.cons 0 a)) =
      #(GenDyckPath.pathsWithModCounts k t n a) := by
  rw [GenDyckPath.pathsWithModCounts_def, GenDyckPath.pathsWithModCounts_def,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (equivSuccKPathsWithModCounts ht n a).symm

/-- Prepend `d` leading zeros to a residue-count tuple `a : Fin k → ℕ`. -/
def padZeros : (d : ℕ) → {k : ℕ} → (Fin k → ℕ) → (Fin (k + d) → ℕ)
  | 0, _, a => a
  | d + 1, _, a => Fin.cons 0 (padZeros d a)

@[simp, grind =] theorem padZeros_zero {k : ℕ} (a : Fin k → ℕ) : padZeros 0 a = a := by rfl
@[simp, grind =] theorem padZeros_succ (d : ℕ) {k : ℕ} (a : Fin k → ℕ) :
    padZeros (d + 1) a = Fin.cons 0 (padZeros d a) := by rfl

/-- The first `d` entries of `padZeros d a` are `0`. -/
theorem padZeros_apply_of_lt {d k : ℕ} (a : Fin k → ℕ) {j : Fin (k + d)} (hj : j.val < d) :
    padZeros d a j = 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · rfl
    · rw [padZeros_succ, Fin.cons_succ]; exact ih (by simp only [Fin.val_succ] at hj; omega)

/-- Entry `d + i` of `padZeros d a` equals `a i` for every `i : Fin k`. -/
theorem padZeros_apply_add (d : ℕ) {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    padZeros d a ⟨d + i.val, by have := i.isLt; exact Nat.lt_of_lt_of_le (by omega) le_rfl⟩ =
      a i := by
  induction d with
  | zero =>
    have hidx : (⟨0 + i.val, by have := i.isLt; omega⟩ : Fin k) = i := by ext; simp
    rw [hidx, padZeros_zero]
  | succ d ih =>
    have hi : d + i.val < k + d := by have := i.isLt; omega
    have hidx : (⟨d + 1 + i.val, by omega⟩ : Fin (k + (d + 1))) = Fin.succ ⟨d + i.val, hi⟩ := by
      ext; simp only [Fin.val_succ]; omega
    rw [hidx, padZeros_succ, Fin.cons_succ, ih]

/-- Inductive `d`-fold step-insertion bijection between $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$
and $\mathcal{K}_{k + d, t}^n(0, \ldots, 0, a_1, \ldots, a_k)$ for $t < k$. -/
def equivAddKPathsWithModCounts {k t : ℕ} (ht : t < k) (d n : ℕ) (a : Fin k → ℕ) :
    {p : GenDyckPath k t n // p.downStepCountMod = a} ≃
      {p' : GenDyckPath (k + d) t n // p'.downStepCountMod = padZeros d a} :=
  match d with
  | 0 => Equiv.refl _
  | d + 1 =>
    (equivAddKPathsWithModCounts ht d n a).trans
      (equivSuccKPathsWithModCounts (Nat.lt_of_lt_of_le ht (Nat.le_add_right k d)) n
        (padZeros d a))

/-- Cardinality equality for the `d`-fold step-insertion bijection (`t < k`). -/
theorem card_pathsWithModCounts_add_padZeros {k t : ℕ} (ht : t < k) (d n : ℕ) (a : Fin k → ℕ) :
    #(GenDyckPath.pathsWithModCounts (k + d) t n (padZeros d a)) =
      #(GenDyckPath.pathsWithModCounts k t n a) := by
  rw [GenDyckPath.pathsWithModCounts_def, GenDyckPath.pathsWithModCounts_def,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (equivAddKPathsWithModCounts ht d n a).symm

end Papers.arxiv_2204_14023
