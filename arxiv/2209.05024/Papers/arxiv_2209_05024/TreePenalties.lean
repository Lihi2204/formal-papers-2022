module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Carvalho, "QUBO formulations for
   NP-Hard spanning tree problems", arXiv:2209.05024 (v1), https://arxiv.org/abs/2209.05024.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutation and Parent-Position Structural Penalties

Formalizes the binary matrix encoding `(x_{v, i}, y_{v, j})` of rooted `k`-vertex tree
orderings and proves that the Section 5 quadratic structural penalty functions vanish if and
only if `(x, y)` encodes a valid rooted tree ordering, and are bounded below by `1` on every
invalid binary assignment (`arXiv:2209.05024v1`, Sections 4–5).

## Main declarations

- `IsBinaryMatrix`, `RootedTreeOrdering`, `ordPosX`, `ordParY`, `EncodesRootedTreeOrdering`.
- `permCollisionPenalty`, `permBijectionPenalty`, `forwardParentPenalty`,
  `parentCountPenaltyKMST`, `parentCountPenaltySpanning`, `kmstStructuralPenalty`,
  `spanningStructuralPenalty`.
- `kmstStructuralPenalty_nonneg`, `kmstStructuralPenalty_eq_zero_iff`,
  `one_le_kmstStructuralPenalty_of_not`.
- `spanningStructuralPenalty_nonneg`, `spanningStructuralPenalty_eq_zero_iff`,
  `one_le_spanningStructuralPenalty_of_not`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2209.05024v1`):

- Section 4 (`paper.tex:159-185`): position variables `x_{v, i}`, parent-position variables
  `y_{v, i}`, and forward-connection constraint.
- Section 5.1 (`paper.tex:215-222`), Section 5.2 (`paper.tex:269-276`), and Section 5.3
  (`paper.tex:339-346`): structural penalties `H_{Cst}^{(1)}` and `H_{Cst}^{(2)}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_05024

open scoped BigOperators

section BinaryAndWitness

/-- Entrywise `{0, 1}`-valued matrix predicate. -/
@[expose]
def IsBinaryMatrix {α β : Type*} (m : α → β → ℝ) : Prop :=
  ∀ a b, m a b = 0 ∨ m a b = 1

lemma IsBinaryMatrix.nonneg {α β : Type*} {m : α → β → ℝ}
    (hm : IsBinaryMatrix m) (a : α) (b : β) : 0 ≤ m a b := by
  rcases hm a b with h0 | h1 <;> linarith

lemma IsBinaryMatrix.le_one {α β : Type*} {m : α → β → ℝ}
    (hm : IsBinaryMatrix m) (a : α) (b : β) : m a b ≤ 1 := by
  rcases hm a b with h0 | h1 <;> linarith

lemma IsBinaryMatrix.mul_nonneg {α β γ δ : Type*} {m₁ : α → β → ℝ} {m₂ : γ → δ → ℝ}
    (hm₁ : IsBinaryMatrix m₁) (hm₂ : IsBinaryMatrix m₂) (a : α) (b : β) (c : γ) (d : δ) :
    0 ≤ m₁ a b * m₂ c d :=
  _root_.mul_nonneg (hm₁.nonneg a b) (hm₂.nonneg c d)

/-- A combinatorial witness for a `k`-vertex rooted tree ordering in `V`:
an injective sequence `ord : Fin k ↪ V` together with a parent index `par i hi < i`
for every position `i ≥ 1`. -/
structure RootedTreeOrdering (V : Type*) (k : ℕ) where
  /-- Injection assigning each position `0, ..., k - 1` to a distinct vertex in `V`. -/
  ord : Fin k ↪ V
  /-- Parent position in `0, ..., k - 2` for each non-root position `i ≥ 1`. -/
  par : ∀ i : Fin k, 1 ≤ i.1 → Fin (k - 1)
  /-- Every non-root vertex connects strictly to an earlier position in the sequence. -/
  par_lt : ∀ (i : Fin k) (hi : 1 ≤ i.1), (par i hi).1 < i.1

/-- Canonical position matrix `x_{v, i} ∈ {0, 1}` induced by `w : RootedTreeOrdering V k`. -/
@[expose]
def ordPosX {V : Type*} [DecidableEq V] {k : ℕ} (w : RootedTreeOrdering V k)
    (v : V) (i : Fin k) : ℝ :=
  if w.ord i = v then 1 else 0

/-- Canonical parent-position matrix `y_{v, j} ∈ {0, 1}` induced by `w : RootedTreeOrdering V k`. -/
@[expose]
def ordParY {V : Type*} [DecidableEq V] {k : ℕ} (w : RootedTreeOrdering V k)
    (v : V) (j : Fin (k - 1)) : ℝ :=
  if ∃ (i : Fin k) (hi : 1 ≤ i.1), w.ord i = v ∧ w.par i hi = j then 1 else 0

theorem ordPosX_apply {V : Type*} [DecidableEq V] {k : ℕ} (w : RootedTreeOrdering V k)
    (v : V) (i : Fin k) :
    ordPosX w v i = if w.ord i = v then 1 else 0 :=
  rfl

theorem ordParY_apply {V : Type*} [DecidableEq V] {k : ℕ} (w : RootedTreeOrdering V k)
    (v : V) (j : Fin (k - 1)) :
    ordParY w v j =
      if ∃ (i : Fin k) (hi : 1 ≤ i.1), w.ord i = v ∧ w.par i hi = j then 1 else 0 :=
  rfl

lemma isBinaryMatrix_ordPosX {V : Type*} [DecidableEq V] {k : ℕ} (w : RootedTreeOrdering V k) :
    IsBinaryMatrix (ordPosX w) := by
  intro v i
  simp only [ordPosX]
  split_ifs <;> simp

lemma isBinaryMatrix_ordParY {V : Type*} [DecidableEq V] {k : ℕ} (w : RootedTreeOrdering V k) :
    IsBinaryMatrix (ordParY w) := by
  intro v j
  simp only [ordParY]
  split_ifs <;> simp

/-- A pair `(x, y)` is a valid tree encoding of size `k` if it arises from some
`RootedTreeOrdering V k`. -/
@[expose]
def EncodesRootedTreeOrdering {V : Type*} [DecidableEq V] (k : ℕ)
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : Prop :=
  ∃ w : RootedTreeOrdering V k, x = ordPosX w ∧ y = ordParY w

lemma EncodesRootedTreeOrdering.isBinaryMatrix {V : Type*} [DecidableEq V] {k : ℕ}
    {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (h : EncodesRootedTreeOrdering k x y) : IsBinaryMatrix x ∧ IsBinaryMatrix y := by
  rcases h with ⟨w, rfl, rfl⟩
  exact ⟨isBinaryMatrix_ordPosX w, isBinaryMatrix_ordParY w⟩

end BinaryAndWitness

section Penalties

/-- Permutation collision and occupancy penalty (`H_{Cst}^{(1)} / \lambda_A` in kMST,
`paper.tex:215`). -/
@[expose]
def permCollisionPenalty {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (x : V → Fin k → ℝ) : ℝ :=
  (∑ v : V, ∑ u : V, if v < u then ∑ i : Fin k, x u i * x v i else 0) +
    (∑ i : Fin k, ∑ j : Fin k, if i < j then ∑ v : V, x v i * x v j else 0) +
    ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2

/-- Permutation bijection penalty (`H_{Cst}^{(1)} / \lambda_A` in DCMST and MLST,
`paper.tex:269, 339`). -/
@[expose]
def permBijectionPenalty {V : Type*} [Fintype V] {k : ℕ} (x : V → Fin k → ℝ) : ℝ :=
  (∑ v : V, (1 - ∑ i : Fin k, x v i) ^ 2) + ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2

/-- Forward-parent penalty (`paper.tex:184, 221, 275, 345`): penalizes a vertex at position
`i ≥ 2` connecting to any position `j ≥ i`. -/
@[expose]
def forwardParentPenalty {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  ∑ u : V, ∑ i : Fin k,
    if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0

/-- Parent-count penalty for `k`-vertex trees (`paper.tex:221`). -/
@[expose]
def parentCountPenaltyKMST {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  ∑ v : V, ((∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) - ∑ j : Fin (k - 1), y v j) ^ 2

/-- Parent-count penalty for spanning trees (`paper.tex:275, 345`). -/
@[expose]
def parentCountPenaltySpanning {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  ∑ v : V, (1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2

/-- Combined structural penalty (divided by `\lambda_A`) for kMST. -/
@[expose]
def kmstStructuralPenalty {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  permCollisionPenalty x + forwardParentPenalty x y + parentCountPenaltyKMST x y

/-- Combined structural penalty (divided by `\lambda_A`) for DCMST and MLST. -/
@[expose]
def spanningStructuralPenalty {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) : ℝ :=
  permBijectionPenalty x + forwardParentPenalty x y + parentCountPenaltySpanning x y

lemma permBijectionPenalty_def {V : Type*} [Fintype V] {k : ℕ} (x : V → Fin k → ℝ) :
    permBijectionPenalty x =
      (∑ v : V, (1 - ∑ i : Fin k, x v i) ^ 2) + ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 :=
  rfl

lemma forwardParentPenalty_def {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    forwardParentPenalty x y =
      ∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0 :=
  rfl

lemma parentCountPenaltySpanning_def {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    parentCountPenaltySpanning x y =
      ∑ v : V, (1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 :=
  rfl

lemma spanningStructuralPenalty_def {V : Type*} [Fintype V] {k : ℕ}
    (x : V → Fin k → ℝ) (y : V → Fin (k - 1) → ℝ) :
    spanningStructuralPenalty x y =
      permBijectionPenalty x + forwardParentPenalty x y + parentCountPenaltySpanning x y :=
  rfl

private lemma binary_sum_eq_card_filter {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) :
    (∑ a ∈ s, f a) = ((s.filter fun a ↦ f a = 1).card : ℝ) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rcases hf a ha with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma exists_int_sum_of_binary {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) : ∃ n : ℤ, (∑ a ∈ s, f a) = n := by
  refine ⟨((s.filter fun a ↦ f a = 1).card : ℤ), ?_⟩
  rw [binary_sum_eq_card_filter s f hf]
  norm_cast

private lemma exists_int_witness_of_valid {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y)
    (hpos : ∀ i : Fin k, (∑ v : V, x v i) = 1)
    (hcol : ∀ v : V, (∑ i : Fin k, x v i) ≤ 1)
    (hfwd : ∀ (u : V) (i : Fin k), 1 ≤ i.1 → x u i = 1 →
      ∀ j : Fin (k - 1), i.1 ≤ j.1 → y u j = 0)
    (hpar : ∀ v : V, (∑ j : Fin (k - 1), y v j) =
      ∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) :
    EncodesRootedTreeOrdering k x y := by
  have huniq_v : ∀ i : Fin k, ∃! v : V, x v i = 1 := by
    intro i
    have hcard : ((Finset.univ.filter fun v : V ↦ x v i = 1).card : ℝ) = 1 := by
      rw [← binary_sum_eq_card_filter _ _ fun v _ ↦ hx v i, hpos i]
    have hcard1 : (Finset.univ.filter fun v : V ↦ x v i = 1).card = 1 := by exact_mod_cast hcard
    rcases Finset.card_eq_one.mp hcard1 with ⟨v, hv⟩
    refine ⟨v, ?_, ?_⟩
    · have : v ∈ Finset.univ.filter fun v : V ↦ x v i = 1 := by
        rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp this).2
    · intro u hu
      have : u ∈ Finset.univ.filter fun v : V ↦ x v i = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hv] at this
      exact Finset.mem_singleton.mp this
  let ordFun : Fin k → V := fun i ↦ (huniq_v i).choose
  have hord_spec : ∀ i : Fin k, x (ordFun i) i = 1 := fun i ↦ (huniq_v i).choose_spec.1
  have hord_uniq : ∀ (i : Fin k) (v : V), x v i = 1 → ordFun i = v := fun i v hv ↦
    ((huniq_v i).choose_spec.2 v hv).symm
  have hord_inj : Function.Injective ordFun := by
    intro i₁ i₂ heq
    by_contra hne
    have hle := hcol (ordFun i₁)
    have hsum_ge : (2 : ℝ) ≤ ∑ i : Fin k, x (ordFun i₁) i := by
      have hpair : x (ordFun i₁) i₁ + x (ordFun i₁) i₂ ≤ ∑ i : Fin k, x (ordFun i₁) i := by
        have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hx.nonneg (ordFun i₁) i
        rw [Finset.sum_pair hne] at hle'
        exact hle'
      rw [hord_spec i₁, heq, hord_spec i₂, ← heq] at hpair
      linarith
    linarith
  have hx_eq : ∀ v i, x v i = if ordFun i = v then 1 else 0 := by
    intro v i
    split_ifs with h
    · rw [← h]; exact hord_spec i
    · rcases hx v i with h0 | h1
      · exact h0
      · exact absurd (hord_uniq i v h1) h
  have huniq_par : ∀ (i : Fin k), 1 ≤ i.1 → ∃! j : Fin (k - 1), y (ordFun i) j = 1 := by
    intro i hi
    have hsum_i : (∑ i' : Fin k, if 1 ≤ i'.1 then x (ordFun i) i' else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hi, hord_spec i]
      · intro i' _ hne
        have h0 : x (ordFun i) i' = 0 := by
          rw [hx_eq]
          simp only [ite_eq_right_iff]
          exact fun h ↦ absurd (hord_inj h) hne
        simp [h0]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    have hcard :
        ((Finset.univ.filter fun j : Fin (k - 1) ↦ y (ordFun i) j = 1).card : ℝ) = 1 := by
      rw [← binary_sum_eq_card_filter _ _ fun j _ ↦ hy (ordFun i) j, hpar (ordFun i), hsum_i]
    have hcard1 : (Finset.univ.filter fun j : Fin (k - 1) ↦ y (ordFun i) j = 1).card = 1 := by
      exact_mod_cast hcard
    rcases Finset.card_eq_one.mp hcard1 with ⟨j, hj⟩
    refine ⟨j, ?_, ?_⟩
    · have : j ∈ Finset.univ.filter fun j : Fin (k - 1) ↦ y (ordFun i) j = 1 := by
        rw [hj]; exact Finset.mem_singleton_self j
      exact (Finset.mem_filter.mp this).2
    · intro j' hj'
      have : j' ∈ Finset.univ.filter fun j : Fin (k - 1) ↦ y (ordFun i) j = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
      rw [hj] at this
      exact Finset.mem_singleton.mp this
  let parFun : ∀ i : Fin k, 1 ≤ i.1 → Fin (k - 1) := fun i hi ↦ (huniq_par i hi).choose
  have hpar_spec : ∀ (i : Fin k) (hi : 1 ≤ i.1), y (ordFun i) (parFun i hi) = 1 :=
    fun i hi ↦ (huniq_par i hi).choose_spec.1
  have hpar_lt : ∀ (i : Fin k) (hi : 1 ≤ i.1), (parFun i hi).1 < i.1 := by
    intro i hi
    by_contra hnot
    have h0 := hfwd (ordFun i) i hi (hord_spec i) (parFun i hi) (Nat.not_lt.mp hnot)
    have h1 := hpar_spec i hi
    linarith
  let w : RootedTreeOrdering V k := ⟨⟨ordFun, hord_inj⟩, parFun, hpar_lt⟩
  refine ⟨w, ?_, ?_⟩
  · ext v i
    exact hx_eq v i
  · ext v j
    simp only [ordParY, w]
    split_ifs with hex
    · rcases hex with ⟨i, hi, rfl, rfl⟩
      exact hpar_spec i hi
    · rcases hy v j with h0 | h1
      · exact h0
      · exfalso
        by_cases hin : ∃ i : Fin k, ordFun i = v
        · rcases hin with ⟨i, rfl⟩
          by_cases hi : 1 ≤ i.1
          · have hjeq : parFun i hi = j := ((huniq_par i hi).choose_spec.2 j h1).symm
            exact hex ⟨i, hi, rfl, hjeq⟩
          · have hsum0 : (∑ j' : Fin (k - 1), y (ordFun i) j') = 0 := by
              rw [hpar (ordFun i), Finset.sum_eq_single i]
              · simp [hi]
              · intro i' _ hne
                have hx0 : x (ordFun i) i' = 0 := by
                  rw [hx_eq]
                  simp only [ite_eq_right_iff]
                  exact fun h ↦ absurd (hord_inj h) hne
                simp [hx0]
              · intro hmem; exact absurd (Finset.mem_univ i) hmem
            have hle : y (ordFun i) j ≤ ∑ j' : Fin (k - 1), y (ordFun i) j' :=
              Finset.single_le_sum (fun j' _ ↦ hy.nonneg (ordFun i) j') (Finset.mem_univ j)
            linarith
        · have hsum0 : (∑ j' : Fin (k - 1), y v j') = 0 := by
            rw [hpar v]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hx0 : x v i = 0 := by
              rw [hx_eq]
              simp only [ite_eq_right_iff]
              exact fun h ↦ absurd ⟨i, h⟩ hin
            simp [hx0]
          have hle : y v j ≤ ∑ j' : Fin (k - 1), y v j' :=
            Finset.single_le_sum (fun j' _ ↦ hy.nonneg v j') (Finset.mem_univ j)
          linarith

/-- Nonnegativity of `kmstStructuralPenalty` on binary inputs. -/
theorem kmstStructuralPenalty_nonneg {V : Type*} [Fintype V] [LinearOrder V] {k : ℕ}
    {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y) :
    0 ≤ kmstStructuralPenalty x y := by
  rw [kmstStructuralPenalty, permCollisionPenalty, forwardParentPenalty, parentCountPenaltyKMST]
  have h1 : 0 ≤ ∑ v : V, ∑ u : V, if v < u then ∑ i : Fin k, x u i * x v i else 0 := by
    refine Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun u _ ↦ ?_
    split_ifs
    · exact Finset.sum_nonneg fun i _ ↦ hx.mul_nonneg hx u i v i
    · exact le_rfl
  have h2 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, if i < j then ∑ v : V, x v i * x v j else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact Finset.sum_nonneg fun v _ ↦ hx.mul_nonneg hx v i v j
    · exact le_rfl
  have h3 : 0 ≤ ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ u : V, ∑ i : Fin k,
      if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0 := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · refine mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ ?_)
      split_ifs
      · exact hy.nonneg u j
      · exact le_rfl
    · exact le_rfl
  have h5 :
      0 ≤ ∑ v : V, ((∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 :=
    Finset.sum_nonneg fun v _ ↦ sq_nonneg _
  linarith

/-- On binary inputs `(x, y)`, `kmstStructuralPenalty x y = 0` iff `(x, y)` is a valid tree
encoding of size `k`. -/
theorem kmstStructuralPenalty_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {k : ℕ} {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y) :
    kmstStructuralPenalty x y = 0 ↔ EncodesRootedTreeOrdering k x y := by
  constructor
  · intro hzero
    rw [kmstStructuralPenalty, permCollisionPenalty, forwardParentPenalty,
      parentCountPenaltyKMST] at hzero
    have h1 : 0 ≤ ∑ v : V, ∑ u : V, if v < u then ∑ i : Fin k, x u i * x v i else 0 :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun u _ ↦ by
        split_ifs
        · exact Finset.sum_nonneg fun i _ ↦ hx.mul_nonneg hx u i v i
        · exact le_rfl
    have h2 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, if i < j then ∑ v : V, x v i * x v j else 0 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact Finset.sum_nonneg fun v _ ↦ hx.mul_nonneg hx v i v j
        · exact le_rfl
    have h3 : 0 ≤ ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h4 : 0 ≤ ∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0 :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact hy.nonneg u j
            · exact le_rfl)
        · exact le_rfl
    have h5 : 0 ≤ ∑ v : V,
        ((∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 :=
      Finset.sum_nonneg fun v _ ↦ sq_nonneg _
    have hz2 :
        (∑ i : Fin k, ∑ j : Fin k, if i < j then ∑ v : V, x v i * x v j else 0) = 0 := by linarith
    have hz3 : (∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2) = 0 := by linarith
    have hz4 : (∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0) = 0 := by
      linarith
    have hz5 : (∑ v : V,
        ((∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) - ∑ j : Fin (k - 1), y v j) ^ 2) = 0 := by
      linarith
    have hpos : ∀ i : Fin k, (∑ v : V, x v i) = 1 := by
      intro i
      have hi :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hz3 i (Finset.mem_univ i)
      have hsq0 : 1 - ∑ v : V, x v i = 0 := sq_eq_zero_iff.mp hi
      linarith
    have hcol : ∀ v : V, (∑ i : Fin k, x v i) ≤ 1 := by
      intro v
      by_contra hgt
      have hcard : (1 : ℝ) < ((Finset.univ.filter fun i : Fin k ↦ x v i = 1).card : ℝ) := by
        rw [← binary_sum_eq_card_filter _ _ fun i _ ↦ hx v i]; linarith
      have hcard2 : 2 ≤ (Finset.univ.filter fun i : Fin k ↦ x v i = 1).card := by
        have : 1 < (Finset.univ.filter fun i : Fin k ↦ x v i = 1).card := by exact_mod_cast hcard
        omega
      rcases Finset.one_lt_card.mp
        (by omega : 1 < (Finset.univ.filter fun i : Fin k ↦ x v i = 1).card) with
        ⟨i₁, hi₁, i₂, hi₂, hne⟩
      have hx₁ : x v i₁ = 1 := (Finset.mem_filter.mp hi₁).2
      have hx₂ : x v i₂ = 1 := (Finset.mem_filter.mp hi₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact Finset.sum_nonneg fun u _ ↦ hx.mul_nonneg hx u i u j
            · exact le_rfl).mp hz2 i₁ (Finset.mem_univ i₁)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
          split_ifs
          · exact Finset.sum_nonneg fun u _ ↦ hx.mul_nonneg hx u i₁ u j
          · exact le_rfl).mp hi i₂ (Finset.mem_univ i₂)
        simp only [hlt, ↓reduceIte] at hj
        have hv := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hx.mul_nonneg hx u i₁ u i₂).mp hj
          v (Finset.mem_univ v)
        rw [hx₁, hx₂] at hv
        linarith
      · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact Finset.sum_nonneg fun u _ ↦ hx.mul_nonneg hx u i u j
            · exact le_rfl).mp hz2 i₂ (Finset.mem_univ i₂)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
          split_ifs
          · exact Finset.sum_nonneg fun u _ ↦ hx.mul_nonneg hx u i₂ u j
          · exact le_rfl).mp hi i₁ (Finset.mem_univ i₁)
        simp only [hgt', ↓reduceIte] at hj
        have hv := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hx.mul_nonneg hx u i₂ u i₁).mp hj
          v (Finset.mem_univ v)
        rw [hx₁, hx₂] at hv
        linarith
    have hfwd : ∀ (u : V) (i : Fin k), 1 ≤ i.1 → x u i = 1 →
        ∀ j : Fin (k - 1), i.1 ≤ j.1 → y u j = 0 := by
      intro u i hi hxu j hij
      have hu := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun i _ ↦ by
          split_ifs
          · exact mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ by
              split_ifs
              · exact hy.nonneg u j
              · exact le_rfl)
          · exact le_rfl).mp hz4 u (Finset.mem_univ u)
      have hi' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        split_ifs
        · exact mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact hy.nonneg u j
            · exact le_rfl)
        · exact le_rfl).mp hu i (Finset.mem_univ i)
      simp only [hi, ↓reduceIte, hxu, one_mul] at hi'
      have hj' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        split_ifs
        · exact hy.nonneg u j
        · exact le_rfl).mp hi' j (Finset.mem_univ j)
      simpa [hij] using hj'
    have hpar : ∀ v : V, (∑ j : Fin (k - 1), y v j) =
        ∑ i : Fin k, if 1 ≤ i.1 then x v i else 0 := by
      intro v
      have hv :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg _).mp hz5 v (Finset.mem_univ v)
      have hsq0 := sq_eq_zero_iff.mp hv
      linarith
    exact exists_int_witness_of_valid hx hy hpos hcol hfwd hpar
  · rintro ⟨w, rfl, rfl⟩
    rw [kmstStructuralPenalty, permCollisionPenalty, forwardParentPenalty, parentCountPenaltyKMST]
    have h1 :
        (∑ v : V, ∑ u : V,
          if v < u then ∑ i : Fin k, ordPosX w u i * ordPosX w v i else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with hlt
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [ordPosX]
        split_ifs with h1 h2
        · rw [← h1, ← h2] at hlt; exact absurd rfl (ne_of_lt hlt)
        · ring
        · ring
        · ring
      · rfl
    have h2 :
        (∑ i : Fin k, ∑ j : Fin k,
          if i < j then ∑ v : V, ordPosX w v i * ordPosX w v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hlt
      · refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp only [ordPosX]
        split_ifs with h1 h2
        · have heq := w.ord.injective (h1.trans h2.symm)
          rw [heq] at hlt; exact absurd rfl (ne_of_lt hlt)
        · ring
        · ring
        · ring
      · rfl
    have h3 : (∑ i : Fin k, (1 - ∑ v : V, ordPosX w v i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hs : (∑ v : V, ordPosX w v i) = 1 := by
        rw [Finset.sum_eq_single (w.ord i)]
        · simp [ordPosX]
        · intro v _ hne; simp [ordPosX, hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hs]; ring
    have h4 : (∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then ordPosX w u i *
          ∑ j : Fin (k - 1), if i.1 ≤ j.1 then ordParY w u j else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · by_cases hord : w.ord i = u
        · have hysum : (∑ j : Fin (k - 1), if i.1 ≤ j.1 then ordParY w u j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hij
            · simp only [ordParY]
              split_ifs with hex
              · rcases hex with ⟨i', hi', hord', hpar'⟩
                have hi_eq := w.ord.injective (hord'.trans hord.symm)
                subst hi_eq
                have hlt := w.par_lt i' hi'
                rw [hpar'] at hlt
                omega
              · rfl
            · rfl
          rw [hysum, mul_zero]
        · simp [ordPosX, hord]
      · rfl
    have h5 : (∑ v : V, ((∑ i : Fin k, if 1 ≤ i.1 then ordPosX w v i else 0) -
        ∑ j : Fin (k - 1), ordParY w v j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hin : ∃ i : Fin k, w.ord i = v
      · rcases hin with ⟨i, rfl⟩
        have hsx : (∑ i' : Fin k, if 1 ≤ i'.1 then ordPosX w (w.ord i) i' else 0) =
            if 1 ≤ i.1 then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp [ordPosX]
          · intro i' _ hne
            have h0 : ordPosX w (w.ord i) i' = 0 := by
              simp only [ordPosX, ite_eq_right_iff]
              exact fun h ↦ absurd (w.ord.injective h) hne
            simp [h0]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsy : (∑ j : Fin (k - 1), ordParY w (w.ord i) j) = if 1 ≤ i.1 then 1 else 0 := by
          by_cases hi : 1 ≤ i.1
          · simp only [hi, ↓reduceIte]
            rw [Finset.sum_eq_single (w.par i hi)]
            · simp only [ordParY, ite_eq_left_iff, not_exists, not_and]
              intro hall
              exact absurd rfl (hall _ hi rfl)
            · intro j _ hne
              simp only [ordParY, ite_eq_right_iff]
              rintro ⟨i', hi', hord', rfl⟩
              have hi_eq := w.ord.injective hord'
              subst hi_eq
              exact absurd rfl hne
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp only [ordParY, ite_eq_right_iff]
            rintro ⟨i', hi', hord', _⟩
            have hi_eq := w.ord.injective hord'
            subst hi_eq
            exact absurd hi' hi
        rw [hsx, hsy]; ring
      · have hsx : (∑ i : Fin k, if 1 ≤ i.1 then ordPosX w v i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have h0 : ordPosX w v i = 0 := by
            simp only [ordPosX, ite_eq_right_iff]
            exact fun h ↦ absurd ⟨i, h⟩ hin
          simp [h0]
        have hsy : (∑ j : Fin (k - 1), ordParY w v j) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [ordParY, ite_eq_right_iff]
          rintro ⟨i, _, hord, _⟩
          exact absurd ⟨i, hord⟩ hin
        rw [hsx, hsy]; ring
    linarith

private lemma binary_mul_mem {α β γ δ : Type*} {m₁ : α → β → ℝ} {m₂ : γ → δ → ℝ}
    (hm₁ : IsBinaryMatrix m₁) (hm₂ : IsBinaryMatrix m₂) (a : α) (b : β) (c : γ) (d : δ) :
    m₁ a b * m₂ c d = 0 ∨ m₁ a b * m₂ c d = 1 := by
  rcases hm₁ a b with h0 | h1 <;> rcases hm₂ c d with g0 | g1 <;> simp_all

/-- Integer quantization lower bound: on any binary input `(x, y)` that is NOT a valid
`k`-tree encoding, `kmstStructuralPenalty x y ≥ 1`. -/
theorem one_le_kmstStructuralPenalty_of_not {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {k : ℕ} {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y)
    (hnot : ¬EncodesRootedTreeOrdering k x y) :
    1 ≤ kmstStructuralPenalty x y := by
  have hne : kmstStructuralPenalty x y ≠ 0 :=
    fun hz ↦ hnot ((kmstStructuralPenalty_eq_zero_iff hx hy).mp hz)
  have hint : ∃ n : ℤ, kmstStructuralPenalty x y = n := by
    rw [kmstStructuralPenalty, permCollisionPenalty, forwardParentPenalty, parentCountPenaltyKMST]
    have h1 :
        ∃ n : ℤ, (∑ v : V, ∑ u : V, if v < u then ∑ i : Fin k, x u i * x v i else 0) = n := by
      have : ∀ v u : V, ∃ n : ℤ, (if v < u then ∑ i : Fin k, x u i * x v i else 0) = n := by
        intro v u
        split_ifs
        · exact exists_int_sum_of_binary _ _ fun i _ ↦ binary_mul_mem hx hx u i v i
        · exact ⟨0, by simp⟩
      choose f hf using this
      exact ⟨∑ v : V, ∑ u : V, f v u, by simp [hf]⟩
    have h2 :
        ∃ n : ℤ, (∑ i : Fin k, ∑ j : Fin k, if i < j then ∑ v : V, x v i * x v j else 0) = n := by
      have : ∀ i j : Fin k, ∃ n : ℤ, (if i < j then ∑ v : V, x v i * x v j else 0) = n := by
        intro i j
        split_ifs
        · exact exists_int_sum_of_binary _ _ fun v _ ↦ binary_mul_mem hx hx v i v j
        · exact ⟨0, by simp⟩
      choose f hf using this
      exact ⟨∑ i : Fin k, ∑ j : Fin k, f i j, by simp [hf]⟩
    have h3 : ∃ n : ℤ, (∑ i : Fin k, ((1 - ∑ v : V, x v i) ^ 2 : ℝ)) = (n : ℝ) := by
      have : ∀ i : Fin k, ∃ n : ℤ, ((1 - ∑ v : V, x v i) ^ 2 : ℝ) = (n : ℝ) := by
        intro i
        rcases exists_int_sum_of_binary Finset.univ (fun v ↦ x v i) fun v _ ↦ hx v i with ⟨m, hm⟩
        refine ⟨(1 - m) * (1 - m), ?_⟩
        rw [hm]; push_cast; ring
      choose f hf using this
      exact ⟨∑ i : Fin k, f i, by simp [hf]⟩
    have h4 : ∃ n : ℤ, (∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0) = n := by
      have : ∀ (u : V) (i : Fin k), ∃ n : ℤ,
          (if 1 ≤ i.1 then x u i *
            ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0) = n := by
        intro u i
        split_ifs
        · rcases hx u i with hx0 | hx1
          · exact ⟨0, by simp [hx0]⟩
          · rcases exists_int_sum_of_binary Finset.univ
                (fun j : Fin (k - 1) ↦ if i.1 ≤ j.1 then y u j else 0)
                (fun j _ ↦ by split_ifs <;> [exact hy u j; simp]) with ⟨m, hm⟩
            exact ⟨m, by rw [hx1, one_mul, hm]⟩
        · exact ⟨0, by simp⟩
      choose f hf using this
      exact ⟨∑ u : V, ∑ i : Fin k, f u i, by simp [hf]⟩
    have h5 : ∃ n : ℤ, (∑ v : V,
        ((∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) - ∑ j : Fin (k - 1), y v j) ^ 2) = n := by
      have : ∀ v : V, ∃ n : ℤ,
          (((∑ i : Fin k, if 1 ≤ i.1 then x v i else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 : ℝ) =
            (n : ℝ) := by
        intro v
        rcases exists_int_sum_of_binary Finset.univ
          (fun i : Fin k ↦ if 1 ≤ i.1 then x v i else 0)
          (fun i _ ↦ by split_ifs <;> [exact hx v i; simp]) with ⟨m₁, hm₁⟩
        rcases exists_int_sum_of_binary Finset.univ (fun j : Fin (k - 1) ↦ y v j)
          (fun j _ ↦ hy v j) with ⟨m₂, hm₂⟩
        refine ⟨(m₁ - m₂) * (m₁ - m₂), ?_⟩
        rw [hm₁, hm₂]; push_cast; ring
      choose f hf using this
      exact ⟨∑ v : V, f v, by simp [hf]⟩
    rcases h1 with ⟨n1, hn1⟩
    rcases h2 with ⟨n2, hn2⟩
    rcases h3 with ⟨n3, hn3⟩
    rcases h4 with ⟨n4, hn4⟩
    rcases h5 with ⟨n5, hn5⟩
    refine ⟨n1 + n2 + n3 + n4 + n5, ?_⟩
    rw [hn1, hn2, hn3, hn4, hn5]
    push_cast; ring
  have hnonneg := kmstStructuralPenalty_nonneg hx hy
  rcases hint with ⟨n, hn⟩
  rw [hn] at hnonneg hne ⊢
  have hpos : (0 : ℤ) < n :=
    lt_of_le_of_ne (by exact_mod_cast hnonneg) (by exact_mod_cast hne.symm)
  exact_mod_cast hpos

/-- Nonnegativity of `spanningStructuralPenalty` on binary inputs. -/
theorem spanningStructuralPenalty_nonneg {V : Type*} [Fintype V] {k : ℕ}
    {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y) :
    0 ≤ spanningStructuralPenalty x y := by
  rw [spanningStructuralPenalty, permBijectionPenalty, forwardParentPenalty,
    parentCountPenaltySpanning]
  have h1 :
      0 ≤ (∑ v : V, (1 - ∑ i : Fin k, x v i) ^ 2) + ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ ∑ u : V, ∑ i : Fin k,
      if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0 := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact hy.nonneg u j
        · exact le_rfl)
    · exact le_rfl
  have h3 : 0 ≤ ∑ v : V,
      (1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- On binary inputs `(x, y)` with `k = Fintype.card V`, `spanningStructuralPenalty x y = 0` iff
`(x, y)` is a valid spanning-tree encoding. -/
theorem spanningStructuralPenalty_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k = Fintype.card V) {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y) :
    spanningStructuralPenalty x y = 0 ↔ EncodesRootedTreeOrdering k x y := by
  constructor
  · intro hzero
    rw [spanningStructuralPenalty, permBijectionPenalty, forwardParentPenalty,
      parentCountPenaltySpanning] at hzero
    have h1 : 0 ≤ ∑ v : V, (1 - ∑ i : Fin k, x v i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ ∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0 :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact hy.nonneg u j
            · exact le_rfl)
        · exact le_rfl
    have h4 : 0 ≤ ∑ v : V,
        (1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hz1 : (∑ v : V, (1 - ∑ i : Fin k, x v i) ^ 2) = 0 := by linarith
    have hz2 : (∑ i : Fin k, (1 - ∑ v : V, x v i) ^ 2) = 0 := by linarith
    have hz3 : (∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0) = 0 := by
      linarith
    have hz4 : (∑ v : V,
        (1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2) = 0 := by
      linarith
    have hrow : ∀ v : V, (∑ i : Fin k, x v i) = 1 := by
      intro v
      have hv :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz1 v (Finset.mem_univ v)
      have hsq0 := sq_eq_zero_iff.mp hv
      linarith
    have hpos : ∀ i : Fin k, (∑ v : V, x v i) = 1 := by
      intro i
      have hi :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz2 i (Finset.mem_univ i)
      have hsq0 := sq_eq_zero_iff.mp hi
      linarith
    have hfwd : ∀ (u : V) (i : Fin k), 1 ≤ i.1 → x u i = 1 →
        ∀ j : Fin (k - 1), i.1 ≤ j.1 → y u j = 0 := by
      intro u i hi hxu j hij
      have hu := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun i _ ↦ by
          split_ifs
          · exact mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ by
              split_ifs
              · exact hy.nonneg u j
              · exact le_rfl)
          · exact le_rfl).mp hz3 u (Finset.mem_univ u)
      have hi' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
        split_ifs
        · exact mul_nonneg (hx.nonneg u i) (Finset.sum_nonneg fun j _ ↦ by
            split_ifs
            · exact hy.nonneg u j
            · exact le_rfl)
        · exact le_rfl).mp hu i (Finset.mem_univ i)
      simp only [hi, ↓reduceIte, hxu, one_mul] at hi'
      have hj' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        split_ifs
        · exact hy.nonneg u j
        · exact le_rfl).mp hi' j (Finset.mem_univ j)
      simpa [hij] using hj'
    have hpar : ∀ v : V, (∑ j : Fin (k - 1), y v j) =
        ∑ i : Fin k, if 1 ≤ i.1 then x v i else 0 := by
      intro v
      have hv :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz4 v (Finset.mem_univ v)
      have hsq0 := sq_eq_zero_iff.mp hv
      have hrow_split :
          (∑ i : Fin k, x v i) =
            (if h : 0 < k then x v ⟨0, h⟩ else 0) +
              ∑ i : Fin k, if 1 ≤ i.1 then x v i else 0 := by
        cases k with
        | zero => simp
        | succ m =>
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp
      linarith [hrow v]
    exact exists_int_witness_of_valid hx hy hpos (fun v ↦ le_of_eq (hrow v)) hfwd hpar
  · rintro ⟨w, rfl, rfl⟩
    rw [spanningStructuralPenalty, permBijectionPenalty, forwardParentPenalty,
      parentCountPenaltySpanning]
    have hord_bij : Function.Bijective w.ord :=
      (Fintype.bijective_iff_injective_and_card w.ord).mpr ⟨w.ord.injective, by simp [hk]⟩
    have hrow : (∑ v : V, (1 - ∑ i : Fin k, ordPosX w v i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rcases hord_bij.surjective v with ⟨i, rfl⟩
      have hs : (∑ i' : Fin k, ordPosX w (w.ord i) i') = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [ordPosX]
        · intro i' _ hne
          simp only [ordPosX, ite_eq_right_iff]
          exact fun h ↦ absurd (w.ord.injective h) hne
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hs]; ring
    have hpos : (∑ i : Fin k, (1 - ∑ v : V, ordPosX w v i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hs : (∑ v : V, ordPosX w v i) = 1 := by
        rw [Finset.sum_eq_single (w.ord i)]
        · simp [ordPosX]
        · intro v _ hne; simp [ordPosX, hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hs]; ring
    have hfwd : (∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then ordPosX w u i *
          ∑ j : Fin (k - 1), if i.1 ≤ j.1 then ordParY w u j else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · by_cases hord : w.ord i = u
        · have hysum : (∑ j : Fin (k - 1), if i.1 ≤ j.1 then ordParY w u j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hij
            · simp only [ordParY, ite_eq_right_iff]
              rintro ⟨i', hi', hord', rfl⟩
              have hi_eq := w.ord.injective (hord'.trans hord.symm)
              subst hi_eq
              have hlt := w.par_lt i' hi'
              omega
            · rfl
          rw [hysum, mul_zero]
        · simp [ordPosX, hord]
      · rfl
    have hpar : (∑ v : V, (1 - (if h : 0 < k then ordPosX w v ⟨0, h⟩ else 0) -
        ∑ j : Fin (k - 1), ordParY w v j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rcases hord_bij.surjective v with ⟨i, rfl⟩
      by_cases hi : 1 ≤ i.1
      · have hkpos : 0 < k := by omega
        have hx0 : ordPosX w (w.ord i) ⟨0, hkpos⟩ = 0 := by
          simp only [ordPosX, ite_eq_right_iff]
          intro h
          have heq := w.ord.injective h
          have h0 : (0 : ℕ) = i.1 := congrArg Fin.val heq
          omega
        have hsy : (∑ j : Fin (k - 1), ordParY w (w.ord i) j) = 1 := by
          rw [Finset.sum_eq_single (w.par i hi)]
          · simp only [ordParY, ite_eq_left_iff, not_exists, not_and]
            intro hall
            exact absurd rfl (hall _ hi rfl)
          · intro j _ hne
            simp only [ordParY, ite_eq_right_iff]
            rintro ⟨i', hi', hord', rfl⟩
            have hi_eq := w.ord.injective hord'
            subst hi_eq
            exact absurd rfl hne
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp [hkpos, hx0, hsy]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
          subst hk0; exact Fin.elim0 i
        have hi0 : i = ⟨0, hkpos⟩ := by ext; simp; omega
        subst hi0
        have hx1 : ordPosX w (w.ord ⟨0, hkpos⟩) ⟨0, hkpos⟩ = 1 := by simp [ordPosX]
        have hsy : (∑ j : Fin (k - 1), ordParY w (w.ord ⟨0, hkpos⟩) j) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [ordParY, ite_eq_right_iff]
          rintro ⟨i', hi', hord', _⟩
          have hi_eq := w.ord.injective hord'
          have h0 : i'.1 = (0 : ℕ) := congrArg Fin.val hi_eq
          omega
        simp [hkpos, hx1, hsy]
    linarith

/-- Integer quantization lower bound: on any binary input `(x, y)` with `k = Fintype.card V`
that is NOT a valid spanning-tree encoding, `spanningStructuralPenalty x y ≥ 1`. -/
theorem one_le_spanningStructuralPenalty_of_not {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k = Fintype.card V) {x : V → Fin k → ℝ} {y : V → Fin (k - 1) → ℝ}
    (hx : IsBinaryMatrix x) (hy : IsBinaryMatrix y)
    (hnot : ¬EncodesRootedTreeOrdering k x y) :
    1 ≤ spanningStructuralPenalty x y := by
  have hne : spanningStructuralPenalty x y ≠ 0 :=
    fun hz ↦ hnot ((spanningStructuralPenalty_eq_zero_iff hk hx hy).mp hz)
  have hint : ∃ n : ℤ, spanningStructuralPenalty x y = n := by
    rw [spanningStructuralPenalty, permBijectionPenalty, forwardParentPenalty,
      parentCountPenaltySpanning]
    have h1 : ∃ n : ℤ, (∑ v : V, ((1 - ∑ i : Fin k, x v i) ^ 2 : ℝ)) = (n : ℝ) := by
      have : ∀ v : V, ∃ n : ℤ, ((1 - ∑ i : Fin k, x v i) ^ 2 : ℝ) = (n : ℝ) := by
        intro v
        rcases exists_int_sum_of_binary Finset.univ (fun i ↦ x v i) fun i _ ↦ hx v i with ⟨m, hm⟩
        exact ⟨(1 - m) * (1 - m), by rw [hm]; push_cast; ring⟩
      choose f hf using this
      exact ⟨∑ v : V, f v, by simp [hf]⟩
    have h2 : ∃ n : ℤ, (∑ i : Fin k, ((1 - ∑ v : V, x v i) ^ 2 : ℝ)) = (n : ℝ) := by
      have : ∀ i : Fin k, ∃ n : ℤ, ((1 - ∑ v : V, x v i) ^ 2 : ℝ) = (n : ℝ) := by
        intro i
        rcases exists_int_sum_of_binary Finset.univ (fun v ↦ x v i) fun v _ ↦ hx v i with ⟨m, hm⟩
        exact ⟨(1 - m) * (1 - m), by rw [hm]; push_cast; ring⟩
      choose f hf using this
      exact ⟨∑ i : Fin k, f i, by simp [hf]⟩
    have h3 : ∃ n : ℤ, (∑ u : V, ∑ i : Fin k,
        if 1 ≤ i.1 then x u i * ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0) = n := by
      have : ∀ (u : V) (i : Fin k), ∃ n : ℤ,
          (if 1 ≤ i.1 then x u i *
            ∑ j : Fin (k - 1), if i.1 ≤ j.1 then y u j else 0 else 0) = n := by
        intro u i
        split_ifs
        · rcases hx u i with hx0 | hx1
          · exact ⟨0, by simp [hx0]⟩
          · rcases exists_int_sum_of_binary Finset.univ
                (fun j : Fin (k - 1) ↦ if i.1 ≤ j.1 then y u j else 0)
                (fun j _ ↦ by split_ifs <;> [exact hy u j; simp]) with ⟨m, hm⟩
            exact ⟨m, by rw [hx1, one_mul, hm]⟩
        · exact ⟨0, by simp⟩
      choose f hf using this
      exact ⟨∑ u : V, ∑ i : Fin k, f u i, by simp [hf]⟩
    have h4 : ∃ n : ℤ,
        (∑ v : V,
          ((1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 : ℝ)) =
          (n : ℝ) := by
      have : ∀ v : V, ∃ n : ℤ,
          ((1 - (if h : 0 < k then x v ⟨0, h⟩ else 0) - ∑ j : Fin (k - 1), y v j) ^ 2 : ℝ) =
            (n : ℝ) := by
        intro v
        have hx0 : ∃ a : ℤ, (if h : 0 < k then x v ⟨0, h⟩ else 0) = a := by
          split_ifs with hk0
          · rcases hx v ⟨0, hk0⟩ with h0 | h1
            · exact ⟨0, by simp [h0]⟩
            · exact ⟨1, by simp [h1]⟩
          · exact ⟨0, by simp⟩
        rcases hx0 with ⟨a, ha⟩
        rcases exists_int_sum_of_binary Finset.univ (fun j : Fin (k - 1) ↦ y v j)
          (fun j _ ↦ hy v j) with ⟨m, hm⟩
        exact ⟨(1 - a - m) * (1 - a - m), by rw [ha, hm]; push_cast; ring⟩
      choose f hf using this
      exact ⟨∑ v : V, f v, by simp [hf]⟩
    rcases h1 with ⟨n1, hn1⟩
    rcases h2 with ⟨n2, hn2⟩
    rcases h3 with ⟨n3, hn3⟩
    rcases h4 with ⟨n4, hn4⟩
    exact ⟨n1 + n2 + n3 + n4, by rw [hn1, hn2, hn3, hn4]; push_cast; ring⟩
  have hnonneg := spanningStructuralPenalty_nonneg hx hy
  rcases hint with ⟨n, hn⟩
  rw [hn] at hnonneg hne ⊢
  have hpos : (0 : ℤ) < n :=
    lt_of_le_of_ne (by exact_mod_cast hnonneg) (by exact_mod_cast hne.symm)
  exact_mod_cast hpos

end Penalties

end Papers.arxiv_2209_05024
