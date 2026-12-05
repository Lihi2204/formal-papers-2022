module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2209_01377.WeightedQuiver

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Power Series Generating Functions for Weighted Walks

Formal bivariate generating series in `(Polynomial ℤ)⟦T⟧` and univariate specialization
series in `ℤ⟦T⟧` for closed walks in finite weighted directed pseudographs (`weightedSeries`,
`walkSeries`, `walkCountSeries`), signed coefficient extraction (`seriesCoeffZ`,
`seriesCoeffZ₁`), and the fundamental generating-series factorization `(1 - W_cyc) * walkSeries = 1`
used in Section 6 (Theorem `\label{T:CN}`) and the Appendix (Theorem `\label{T:PCN}`) of
Michael A. Allen, *On a Two-Parameter Family of Generalizations of Pascal's Triangle*
(`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.listLen`, `Papers.arxiv_2209_01377.listCombs`: total length and
  comb count of a list of weighted objects.
- `Papers.arxiv_2209_01377.weightedSeries`, `Papers.arxiv_2209_01377.weightedSeries_congr`,
  `Papers.arxiv_2209_01377.weightedSeries_unit`, `Papers.arxiv_2209_01377.weightedSeries_sum`,
  `Papers.arxiv_2209_01377.weightedSeries_prod`,
  `Papers.arxiv_2209_01377.weightedSeries_list`: formal bivariate generating series and list
  recurrence.
- `Papers.arxiv_2209_01377.walkSeries`, `Papers.arxiv_2209_01377.walkCountSeries`,
  `Papers.arxiv_2209_01377.seriesCoeffZ`, `Papers.arxiv_2209_01377.seriesCoeffZ₁`: walk
  generating series and signed coefficient extraction.
- `Papers.arxiv_2209_01377.one_sub_firstReturnSeries_mul_walkSeries`: algebraic generating-series
  identity `(1 - firstReturnSeries G v₀) * walkSeries G v₀ = 1`.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 6 (`\label{s:idn}`, Theorem `\label{T:CN}`) and Appendix (Theorem `\label{T:PCN}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### List Weights and Bivariate Generating Series -/

/-- Total length of a list of elements with weight function `len`. -/
def listLen {α : Type*} (len : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: L => len a + listLen len L

/-- Total comb count of a list of elements with comb function `combs`. -/
def listCombs {α : Type*} (combs : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: L => combs a + listCombs combs L

@[simp] theorem listLen_nil {α : Type*} (len : α → ℕ) : listLen len [] = 0 := rfl

@[simp] theorem listLen_cons {α : Type*} (len : α → ℕ) (a : α) (L : List α) :
    listLen len (a :: L) = len a + listLen len L := rfl

@[simp] theorem listCombs_nil {α : Type*} (combs : α → ℕ) : listCombs combs [] = 0 := rfl

@[simp] theorem listCombs_cons {α : Type*} (combs : α → ℕ) (a : α) (L : List α) :
    listCombs combs (a :: L) = combs a + listCombs combs L := rfl

theorem listLen_eq_sum_map {α : Type*} (len : α → ℕ) (L : List α) :
    listLen len L = (L.map len).sum := by
  induction L <;> simp [*]

theorem listCombs_eq_sum_map {α : Type*} (combs : α → ℕ) (L : List α) :
    listCombs combs L = (L.map combs).sum := by
  induction L <;> simp [*]

/-- Finite set of lists of `α` with total `len` equal to `n`, assuming `1 ≤ len a` for all `a`. -/
def listsOfLen {α : Type*} [DecidableEq α] (len : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }] : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 =>
    (Finset.range (n + 1)).biUnion fun d' ↦
      ((Finset.univ : Finset { a : α // len a = d' + 1 }).image Subtype.val).biUnion fun a ↦
        (listsOfLen len (n - d')).image (a :: ·)

@[simp] theorem mem_listsOfLen_iff {α : Type*} [DecidableEq α] (len : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }]
    (hlen : ∀ a : α, 1 ≤ len a) (n : ℕ) (L : List α) :
    L ∈ listsOfLen len n ↔ listLen len L = n := by
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases n with
    | zero =>
      rw [listsOfLen, Finset.mem_singleton]
      cases L with
      | nil => simp
      | cons a L' =>
        have ha := hlen a
        simp only [listLen_cons, List.cons_ne_nil, false_iff]
        omega
    | succ m =>
      rw [listsOfLen]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
        true_and, Subtype.exists, exists_prop, exists_eq_right]
      cases L with
      | nil =>
        simp only [listLen_nil]
        constructor
        · rintro ⟨d', _, a, _, L', _, h⟩; exact absurd h (List.cons_ne_nil _ _)
        · intro h; omega
      | cons a L' =>
        rw [listLen_cons]
        constructor
        · rintro ⟨d', _, b, hb, M, hM, hcons⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
          rw [(ih (m - d') (by omega) M).mp hM, hb]
          omega
        · intro hsum
          have ha1 : 1 ≤ len a := hlen a
          refine ⟨len a - 1, by omega, a, by omega, L',
            (ih (m - (len a - 1)) (by omega) L').mpr (by omega), rfl⟩

/-- `Fintype` instance for `{ L : List α // listLen len L = n }` when `∀ a, 1 ≤ len a`. -/
@[instance_reducible]
def fintypeListOfLen {α : Type*} [DecidableEq α] (len : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }]
    (hlen : ∀ a : α, 1 ≤ len a) (n : ℕ) :
    Fintype { L : List α // listLen len L = n } :=
  Fintype.subtype (listsOfLen len n) (mem_listsOfLen_iff len hlen n)

/-- Generating formal power series in `(Polynomial ℤ)⟦T⟧` where each inhabitant `a : α` contributes
`Polynomial.X ^ combs a * T ^ len a`. -/
noncomputable def weightedSeries {α : Type*} (len combs : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }] : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ ∑ a : { a : α // len a = n }, Polynomial.X ^ combs a.1

@[simp] theorem coeff_weightedSeries {α : Type*} (len combs : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }] (n : ℕ) :
    PowerSeries.coeff n (weightedSeries len combs) =
      ∑ a : { a : α // len a = n }, Polynomial.X ^ combs a.1 :=
  PowerSeries.coeff_mk n _

theorem weightedSeries_congr {α β : Type*} (len₁ combs₁ : α → ℕ) (len₂ combs₂ : β → ℕ)
    [∀ n : ℕ, Fintype { a : α // len₁ a = n }] [∀ n : ℕ, Fintype { b : β // len₂ b = n }]
    (e : α ≃ β) (hlen : ∀ a, len₂ (e a) = len₁ a) (hcombs : ∀ a, combs₂ (e a) = combs₁ a) :
    weightedSeries len₁ combs₁ = weightedSeries len₂ combs₂ := by
  apply PowerSeries.ext
  intro n
  rw [coeff_weightedSeries, coeff_weightedSeries]
  let eSub : { a : α // len₁ a = n } ≃ { b : β // len₂ b = n } :=
    Equiv.subtypeEquiv e fun a ↦ by rw [hlen a]
  exact Fintype.sum_equiv eSub _ _ fun a ↦ by simp [eSub, hcombs a.1]

theorem weightedSeries_unit (L K : ℕ) [∀ n : ℕ, Fintype { _u : Unit // L = n }] :
    weightedSeries (fun _ : Unit ↦ L) (fun _ : Unit ↦ K) =
      PowerSeries.C (Polynomial.X ^ K) * PowerSeries.X ^ L := by
  apply PowerSeries.ext
  intro n
  rw [coeff_weightedSeries, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n = L
  · subst n
    let e : { _u : Unit // L = L } ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ ⟨(), rfl⟩,
      fun ⟨⟨⟩, _⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e _ (fun _ ↦ Polynomial.X ^ K) (fun _ ↦ rfl), Fintype.sum_unique,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun (x : { _u : Unit // L = n }) _ ↦ absurd x.2.symm hn

theorem weightedSeries_sum {α β : Type*} (len₁ combs₁ : α → ℕ) (len₂ combs₂ : β → ℕ)
    [∀ n : ℕ, Fintype { a : α // len₁ a = n }] [∀ n : ℕ, Fintype { b : β // len₂ b = n }]
    [∀ n : ℕ, Fintype { x : α ⊕ β // Sum.elim len₁ len₂ x = n }] :
    weightedSeries (Sum.elim len₁ len₂) (Sum.elim combs₁ combs₂) =
      weightedSeries len₁ combs₁ + weightedSeries len₂ combs₂ := by
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_weightedSeries, coeff_weightedSeries, coeff_weightedSeries]
  let e : { x : α ⊕ β // Sum.elim len₁ len₂ x = n } ≃
      { a : α // len₁ a = n } ⊕ { b : β // len₂ b = n } :=
    { toFun := fun
        | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩
        | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
      invFun := fun
        | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩
        | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Fintype.sum_equiv e _
    (Sum.elim (fun a : { a : α // len₁ a = n } ↦ Polynomial.X ^ combs₁ a.1)
      (fun b : { b : β // len₂ b = n } ↦ Polynomial.X ^ combs₂ b.1))
    (fun ⟨x, _⟩ ↦ by cases x <;> rfl),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

theorem weightedSeries_prod {α β : Type*} (len₁ combs₁ : α → ℕ) (len₂ combs₂ : β → ℕ)
    [∀ n : ℕ, Fintype { a : α // len₁ a = n }] [∀ n : ℕ, Fintype { b : β // len₂ b = n }]
    [∀ n : ℕ, Fintype { x : α × β // len₁ x.1 + len₂ x.2 = n }] :
    weightedSeries (fun x : α × β ↦ len₁ x.1 + len₂ x.2)
        (fun x : α × β ↦ combs₁ x.1 + combs₂ x.2) =
      weightedSeries len₁ combs₁ * weightedSeries len₂ combs₂ := by
  apply PowerSeries.ext
  intro n
  rw [coeff_weightedSeries, PowerSeries.coeff_mul]
  simp_rw [coeff_weightedSeries]
  have hsum_mul :
      (∑ p ∈ Finset.antidiagonal n,
        (∑ a : { a : α // len₁ a = p.1 }, (Polynomial.X ^ combs₁ a.1 : Polynomial ℤ)) *
          ∑ b : { b : β // len₂ b = p.2 }, (Polynomial.X ^ combs₂ b.1 : Polynomial ℤ)) =
      ∑ p ∈ Finset.antidiagonal n,
        ∑ a : { a : α // len₁ a = p.1 }, ∑ b : { b : β // len₂ b = p.2 },
          (Polynomial.X ^ (combs₁ a.1 + combs₂ b.1) : Polynomial ℤ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ (pow_add _ _ _).symm
  rw [hsum_mul]
  rw [← Finset.sum_coe_sort (Finset.antidiagonal n)]
  have hsig :
      (∑ p : Finset.antidiagonal n,
        ∑ a : { a : α // len₁ a = p.1.1 }, ∑ b : { b : β // len₂ b = p.1.2 },
          (Polynomial.X ^ (combs₁ a.1 + combs₂ b.1) : Polynomial ℤ)) =
      ∑ x : (p : Finset.antidiagonal n) ×
          ({ a : α // len₁ a = p.1.1 } × { b : β // len₂ b = p.1.2 }),
        (Polynomial.X ^ (combs₁ x.2.1.1 + combs₂ x.2.2.1) : Polynomial ℤ) := by
    symm
    rw [Fintype.sum_sigma]
    have hsub : ∀ p : Finset.antidiagonal n,
        (∑ y : { a : α // len₁ a = p.1.1 } × { b : β // len₂ b = p.1.2 },
          (Polynomial.X ^ (combs₁ y.1.1 + combs₂ y.2.1) : Polynomial ℤ)) =
        ∑ a : { a : α // len₁ a = p.1.1 }, ∑ b : { b : β // len₂ b = p.1.2 },
          (Polynomial.X ^ (combs₁ a.1 + combs₂ b.1) : Polynomial ℤ) :=
      fun p ↦ Fintype.sum_prod_type _
    exact Fintype.sum_congr _ _ hsub
  rw [hsig]
  let e : { x : α × β // len₁ x.1 + len₂ x.2 = n } ≃
      (p : Finset.antidiagonal n) ×
        ({ a : α // len₁ a = p.1.1 } × { b : β // len₂ b = p.1.2 }) :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ ↦
        ⟨⟨(len₁ a, len₂ b), Finset.mem_antidiagonal.mpr h⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩⟩
      invFun := fun ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩ ↦
        ⟨⟨a, b⟩, by rw [ha, hb, Finset.mem_antidiagonal.mp hij]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩ ↦ rfl }
  exact Fintype.sum_equiv e _ _ (fun ⟨⟨_, _⟩, _⟩ ↦ rfl)

@[instance_reducible]
private def fintypeConsOfLen {α : Type*} [DecidableEq α] (len : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }]
    (hlen : ∀ a : α, 1 ≤ len a) (n : ℕ) :
    Fintype { x : α × List α // len x.1 + listLen len x.2 = n } :=
  let instNonempty : Fintype { L : List α // listLen len L = n ∧ L ≠ [] } :=
    Fintype.subtype ((listsOfLen len n).filter (· ≠ []))
      (fun L ↦ by simp [mem_listsOfLen_iff len hlen n L])
  @Fintype.ofEquiv { x : α × List α // len x.1 + listLen len x.2 = n }
    { L : List α // listLen len L = n ∧ L ≠ [] } instNonempty
    { toFun := fun ⟨L, hL, hne⟩ ↦ match L, hne with
        | a :: L', _ => ⟨(a, L'), hL⟩
      invFun := fun ⟨⟨a, L'⟩, hL⟩ ↦ ⟨a :: L', hL, List.cons_ne_nil a L'⟩
      left_inv := fun ⟨L, hL, hne⟩ ↦ by cases L with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

@[instance_reducible]
private def fintypeUnitListSumOfLen {α : Type*} [DecidableEq α] (len : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }]
    (hlen : ∀ a : α, 1 ≤ len a) (n : ℕ) :
    Fintype { x : Unit ⊕ (α × List α) //
      Sum.elim (fun _ : Unit ↦ 0) (fun p : α × List α ↦ len p.1 + listLen len p.2) x = n } :=
  let instC := fintypeConsOfLen len hlen n
  @Fintype.ofEquiv
    { x : Unit ⊕ (α × List α) //
      Sum.elim (fun _ : Unit ↦ 0) (fun p : α × List α ↦ len p.1 + listLen len p.2) x = n }
    ({ _u : Unit // (0 : ℕ) = n } ⊕ { p : α × List α // len p.1 + listLen len p.2 = n })
    (@instFintypeSum _ _ _ instC)
    { toFun := fun
        | Sum.inl ⟨u, h⟩ => ⟨Sum.inl u, h⟩
        | Sum.inr ⟨p, h⟩ => ⟨Sum.inr p, h⟩
      invFun := fun
        | ⟨Sum.inl u, h⟩ => Sum.inl ⟨u, h⟩
        | ⟨Sum.inr p, h⟩ => Sum.inr ⟨p, h⟩
      left_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl }

theorem weightedSeries_list {α : Type*} [DecidableEq α] (len combs : α → ℕ)
    (hlen : ∀ a : α, 1 ≤ len a)
    [instA : ∀ n : ℕ, Fintype { a : α // len a = n }] :
    @weightedSeries (List α) (listLen len) (listCombs combs) (fintypeListOfLen len hlen) =
      1 + @weightedSeries α len combs instA *
        @weightedSeries (List α) (listLen len) (listCombs combs) (fintypeListOfLen len hlen) := by
  let instL := fintypeListOfLen len hlen
  let instC := fintypeConsOfLen len hlen
  let instS := fintypeUnitListSumOfLen len hlen
  let e : List α ≃ Unit ⊕ (α × List α) :=
    { toFun := fun
        | [] => Sum.inl ()
        | a :: L => Sum.inr (a, L)
      invFun := fun
        | Sum.inl () => []
        | Sum.inr (a, L) => a :: L
      left_inv := fun L ↦ by cases L <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨_, _⟩ <;> rfl }
  have h1 := @weightedSeries_congr (List α) (Unit ⊕ (α × List α))
    (listLen len) (listCombs combs)
    (Sum.elim (fun _ : Unit ↦ 0) (fun x : α × List α ↦ len x.1 + listLen len x.2))
    (Sum.elim (fun _ : Unit ↦ 0) (fun x : α × List α ↦ combs x.1 + listCombs combs x.2))
    instL instS e (fun L ↦ by cases L <;> rfl) (fun L ↦ by cases L <;> rfl)
  have hsum := @weightedSeries_sum Unit (α × List α)
    (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0)
    (fun x : α × List α ↦ len x.1 + listLen len x.2)
    (fun x : α × List α ↦ combs x.1 + listCombs combs x.2)
    inferInstance instC instS
  have hunit : weightedSeries (fun _ : Unit ↦ 0) (fun _ : Unit ↦ 0) = 1 := by
    rw [weightedSeries_unit]; simp
  have hprod := @weightedSeries_prod α (List α) len combs (listLen len) (listCombs combs)
    instA instL instC
  conv_lhs => rw [h1, hsum, hunit, hprod]

/-! ### Closed-Walk Generating Series and Signed Coefficient Extraction -/

/-- Generating series for closed walks at `v₀` in a finite weighted pseudograph. -/
noncomputable def walkSeries {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (walkCombsCountZ G v₀ n k : ℤ) • Polynomial.X ^ k

/-- Generating series for total closed-walk counts at `v₀` in `ℤ⟦T⟧`. -/
noncomputable def walkCountSeries {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) : PowerSeries ℤ :=
  (walkSeries G v₀).map (Polynomial.evalRingHom 1)

/-- Unfolding lemma for `walkCountSeries`. -/
theorem walkCountSeries_def {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) :
    walkCountSeries G v₀ = (walkSeries G v₀).map (Polynomial.evalRingHom 1) := rfl

/-- Signed coefficient extraction `(n, k) ↦ [x^k T^n] F` extended by `0` for `n < 0` or `k < 0`. -/
noncomputable def seriesCoeffZ (F : PowerSeries (Polynomial ℤ)) (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (PowerSeries.coeff n.toNat F).coeff k.toNat else 0

/-- Signed coefficient extraction `n ↦ [T^n] F` extended by `0` for `n < 0`. -/
noncomputable def seriesCoeffZ₁ (F : PowerSeries ℤ) (n : ℤ) : ℤ :=
  if 0 ≤ n then PowerSeries.coeff n.toNat F else 0

@[simp] theorem seriesCoeffZ_zero (n k : ℤ) : seriesCoeffZ 0 n k = 0 := by
  simp [seriesCoeffZ]

@[simp] theorem seriesCoeffZ_one (n k : ℤ) :
    seriesCoeffZ 1 n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  by_cases hn0 : n = 0
  · by_cases hk0 : k = 0
    · subst hn0 hk0; simp [seriesCoeffZ]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hk0)]
      by_cases hk : 0 ≤ k
      · subst hn0
        simp only [seriesCoeffZ, le_rfl, hk, and_self, ↓reduceIte, Int.toNat_zero,
          PowerSeries.coeff_zero_eq_constantCoeff, map_one, Polynomial.coeff_one]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · simp [seriesCoeffZ, hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hn0)]
    by_cases hn : 0 ≤ n
    · by_cases hk : 0 ≤ k
      · have hn_pos : n.toNat ≠ 0 := by omega
        simp [seriesCoeffZ, hn, hk, PowerSeries.coeff_one, hn_pos]
      · simp [seriesCoeffZ, hk]
    · simp [seriesCoeffZ, hn]

@[simp] theorem seriesCoeffZ_add (F G : PowerSeries (Polynomial ℤ)) (n k : ℤ) :
    seriesCoeffZ (F + G) n k = seriesCoeffZ F n k + seriesCoeffZ G n k := by
  simp only [seriesCoeffZ, map_add, Polynomial.coeff_add]
  split_ifs <;> simp

@[simp] theorem seriesCoeffZ_sub (F G : PowerSeries (Polynomial ℤ)) (n k : ℤ) :
    seriesCoeffZ (F - G) n k = seriesCoeffZ F n k - seriesCoeffZ G n k := by
  simp only [seriesCoeffZ, map_sub, Polynomial.coeff_sub]
  split_ifs <;> simp

@[simp] theorem seriesCoeffZ_neg (F : PowerSeries (Polynomial ℤ)) (n k : ℤ) :
    seriesCoeffZ (-F) n k = -seriesCoeffZ F n k := by
  simp only [seriesCoeffZ, map_neg, Polynomial.coeff_neg]
  split_ifs <;> simp

theorem seriesCoeffZ_sum {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries (Polynomial ℤ)) (n k : ℤ) :
    seriesCoeffZ (∑ i ∈ s, F i) n k = ∑ i ∈ s, seriesCoeffZ (F i) n k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesCoeffZ_add, ih]

theorem seriesCoeffZ_monomial (L K : ℕ) (n k : ℤ) :
    seriesCoeffZ (PowerSeries.C (Polynomial.X ^ K) * PowerSeries.X ^ L) n k =
      if n = L ∧ k = K then 1 else 0 := by
  by_cases hn : 0 ≤ n
  · by_cases hk : 0 ≤ k
    · lift n to ℕ using hn; lift k to ℕ using hk
      simp only [seriesCoeffZ, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
        PowerSeries.coeff_C_mul_X_pow]
      by_cases h1 : n = L
      · subst h1
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Polynomial.coeff_X_pow]
        split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (Int.natCast_inj.mp h.1) h1).symm
    · have hklt : k < 0 := Int.lt_of_not_ge hk
      simp [seriesCoeffZ, hk, show k ≠ K by omega]
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    simp [seriesCoeffZ, hn, show n ≠ L by omega]

theorem seriesCoeffZ_mul_monomial (F : PowerSeries (Polynomial ℤ)) (L K : ℕ) (n k : ℤ) :
    seriesCoeffZ (F * (PowerSeries.C (Polynomial.X ^ K) * PowerSeries.X ^ L)) n k =
      seriesCoeffZ F (n - L) (k - K) := by
  by_cases hnL : (L : ℤ) ≤ n
  · by_cases hkK : (K : ℤ) ≤ k
    · obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = (n' : ℤ) + L := ⟨(n - L).toNat, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = (k' : ℤ) + K := ⟨(k - K).toNat, by omega⟩
      have hn0 : 0 ≤ (n' : ℤ) + L := by omega
      have hk0 : 0 ≤ (k' : ℤ) + K := by omega
      have hmul :
          F * (PowerSeries.C (Polynomial.X ^ K) * PowerSeries.X ^ L) =
            (F * PowerSeries.X ^ L) * PowerSeries.C (Polynomial.X ^ K) := by ring
      simp only [seriesCoeffZ, hn0, hk0, and_self, ↓reduceIte, add_sub_cancel_right,
        Int.natCast_nonneg]
      rw [show ((n' : ℤ) + L).toNat = n' + L by omega,
        show ((k' : ℤ) + K).toNat = k' + K by omega,
        Int.toNat_natCast, Int.toNat_natCast, hmul, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_mul_X_pow, Polynomial.coeff_mul_X_pow]
    · have hklt : k < K := Int.lt_of_not_ge hkK
      have hrhs : seriesCoeffZ F (n - L) (k - K) = 0 := by
        rw [seriesCoeffZ]; exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hrhs]
      by_cases hn0 : 0 ≤ n
      · by_cases hk0 : 0 ≤ k
        · lift n to ℕ using hn0; lift k to ℕ using hk0
          have hkK' : ¬ (K ≤ k) := by omega
          have hmul :
              F * (PowerSeries.C (Polynomial.X ^ K) * PowerSeries.X ^ L) =
                (F * PowerSeries.X ^ L) * PowerSeries.C (Polynomial.X ^ K) := by ring
          rw [seriesCoeffZ, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Int.natCast_nonneg n,
            Int.natCast_nonneg k⟩ h), Int.toNat_natCast, Int.toNat_natCast, hmul,
            PowerSeries.coeff_mul_C, Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr
            (fun h ↦ absurd h hkK')]
        · simp [seriesCoeffZ, hk0]
      · simp [seriesCoeffZ, hn0]
  · have hnlt : n < L := Int.lt_of_not_ge hnL
    have hrhs : seriesCoeffZ F (n - L) (k - K) = 0 := by
      rw [seriesCoeffZ]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hrhs]
    by_cases hn0 : 0 ≤ n
    · by_cases hk0 : 0 ≤ k
      · lift n to ℕ using hn0; lift k to ℕ using hk0
        have hnL' : ¬ (L ≤ n) := by omega
        have hmul :
            F * (PowerSeries.C (Polynomial.X ^ K) * PowerSeries.X ^ L) =
              PowerSeries.X ^ L * (F * PowerSeries.C (Polynomial.X ^ K)) := by ring
        rw [seriesCoeffZ, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Int.natCast_nonneg n,
          Int.natCast_nonneg k⟩ h), Int.toNat_natCast, Int.toNat_natCast, hmul,
          PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h hnL'),
          Polynomial.coeff_zero]
      · simp [seriesCoeffZ, hk0]
    · simp [seriesCoeffZ, hn0]

@[simp] theorem seriesCoeffZ₁_zero (n : ℤ) : seriesCoeffZ₁ 0 n = 0 := by
  simp [seriesCoeffZ₁]

@[simp] theorem seriesCoeffZ₁_one (n : ℤ) :
    seriesCoeffZ₁ 1 n = if n = 0 then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [seriesCoeffZ₁]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
    by_cases hn : 0 ≤ n
    · have hn_pos : n.toNat ≠ 0 := by omega
      simp [seriesCoeffZ₁, hn, PowerSeries.coeff_one, hn_pos]
    · simp [seriesCoeffZ₁, hn]

@[simp] theorem seriesCoeffZ₁_add (F G : PowerSeries ℤ) (n : ℤ) :
    seriesCoeffZ₁ (F + G) n = seriesCoeffZ₁ F n + seriesCoeffZ₁ G n := by
  simp only [seriesCoeffZ₁, map_add]
  split_ifs <;> simp

@[simp] theorem seriesCoeffZ₁_sub (F G : PowerSeries ℤ) (n : ℤ) :
    seriesCoeffZ₁ (F - G) n = seriesCoeffZ₁ F n - seriesCoeffZ₁ G n := by
  simp only [seriesCoeffZ₁, map_sub]
  split_ifs <;> simp

@[simp] theorem seriesCoeffZ₁_neg (F : PowerSeries ℤ) (n : ℤ) :
    seriesCoeffZ₁ (-F) n = -seriesCoeffZ₁ F n := by
  simp only [seriesCoeffZ₁, map_neg]
  split_ifs <;> simp

theorem seriesCoeffZ₁_sum {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries ℤ) (n : ℤ) :
    seriesCoeffZ₁ (∑ i ∈ s, F i) n = ∑ i ∈ s, seriesCoeffZ₁ (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesCoeffZ₁_add, ih]

@[simp] theorem seriesCoeffZ₁_X_pow (L : ℕ) (n : ℤ) :
    seriesCoeffZ₁ (PowerSeries.X ^ L) n = if n = L then 1 else 0 := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    simp only [seriesCoeffZ₁, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      PowerSeries.coeff_X_pow]
    split_ifs <;> omega
  · simp [seriesCoeffZ₁, hn, show n ≠ L by omega]

@[simp] theorem seriesCoeffZ₁_mul_X_pow (F : PowerSeries ℤ) (L : ℕ) (n : ℤ) :
    seriesCoeffZ₁ (F * PowerSeries.X ^ L) n = seriesCoeffZ₁ F (n - L) := by
  by_cases hnL : (L : ℤ) ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = (n' : ℤ) + L := ⟨(n - L).toNat, by omega⟩
    have hn0 : 0 ≤ (n' : ℤ) + L := by omega
    simp only [seriesCoeffZ₁, hn0, ↓reduceIte, add_sub_cancel_right, Int.natCast_nonneg]
    rw [show ((n' : ℤ) + L).toNat = n' + L by omega, Int.toNat_natCast,
      PowerSeries.coeff_mul_X_pow]
  · have hnlt : n < L := Int.lt_of_not_ge hnL
    have hrhs : seriesCoeffZ₁ F (n - L) = 0 := by
      rw [seriesCoeffZ₁]; exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hrhs]
    by_cases hn0 : 0 ≤ n
    · lift n to ℕ using hn0
      have hnL' : ¬ (L ≤ n) := by omega
      rw [seriesCoeffZ₁, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg n) h),
        Int.toNat_natCast, mul_comm, PowerSeries.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnL')]
    · simp [seriesCoeffZ₁, hn0]

/-- Finite set of closed walks from `v₀` to `v₀` of weighted length `n`. -/
def closedWalkOfLenFinset {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) : Finset (Quiver.Path v₀ v₀) :=
  (boundedPathsFinset v₀ n v₀).filter fun p ↦ G.pathLen p = n

theorem mem_closedWalkOfLenFinset_iff {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) (p : Quiver.Path v₀ v₀) :
    p ∈ closedWalkOfLenFinset G v₀ n ↔ G.pathLen p = n := by
  rw [closedWalkOfLenFinset, Finset.mem_filter, mem_boundedPathsFinset_iff, and_iff_right_iff_imp]
  intro h; rw [← h]; exact G.length_le_pathLen p

/-- `Fintype` instance for `{ p : Quiver.Path v₀ v₀ // G.pathLen p = n }`. -/
@[instance_reducible]
def fintypeClosedWalkOfLen {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) :
    Fintype { p : Quiver.Path v₀ v₀ // G.pathLen p = n } :=
  Fintype.subtype (closedWalkOfLenFinset G v₀ n) (mem_closedWalkOfLenFinset_iff G v₀ n)

/-- `Fintype` instance for first-return cycles of length `n`. -/
@[instance_reducible]
def fintypeFirstReturnOfLen {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) :
    Fintype { c : FirstReturnCycle v₀ // G.pathLen c.1 = n } :=
  Fintype.subtype ((boundedFirstReturnFinset G v₀ n).filter fun c ↦ G.pathLen c.1 = n)
    (fun c ↦ by
      simp only [mem_filter, mem_boundedFirstReturnFinset_iff, and_iff_right_iff_imp]
      exact fun h ↦ le_of_eq h)

/-- `walkSeries G v₀` equals `weightedSeries G.pathLen G.pathCombs`. -/
theorem walkSeries_eq_weightedSeries {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) :
    walkSeries G v₀ =
      @weightedSeries (Quiver.Path v₀ v₀) G.pathLen G.pathCombs (fintypeClosedWalkOfLen G v₀) := by
  let instW := fintypeClosedWalkOfLen G v₀
  apply PowerSeries.ext
  intro n
  rw [walkSeries, PowerSeries.coeff_mk, coeff_weightedSeries]
  let S := closedWalkOfLenFinset G v₀ n
  have hS :
      (∑ p : { p : Quiver.Path v₀ v₀ // G.pathLen p = n },
        (Polynomial.X ^ G.pathCombs p.1 : Polynomial ℤ)) =
      ∑ p ∈ S, (Polynomial.X ^ G.pathCombs p : Polynomial ℤ) :=
    (Finset.sum_subtype S (mem_closedWalkOfLenFinset_iff G v₀ n)
      (fun p ↦ (Polynomial.X ^ G.pathCombs p : Polynomial ℤ))).symm
  rw [hS]
  have hpart :
      (∑ p ∈ S, (Polynomial.X ^ G.pathCombs p : Polynomial ℤ)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ _p ∈ S.filter (fun p ↦ G.pathCombs p = k), (Polynomial.X ^ k : Polynomial ℤ) := by
    have hinner : ∀ k,
        (∑ p ∈ S.filter (fun p ↦ G.pathCombs p = k),
          (Polynomial.X ^ G.pathCombs p : Polynomial ℤ)) =
        ∑ _p ∈ S.filter (fun p ↦ G.pathCombs p = k), (Polynomial.X ^ k : Polynomial ℤ) :=
      fun k ↦ Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    simp_rw [← hinner]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S,
        mem_closedWalkOfLenFinset_iff]
      refine ⟨fun hp ↦ ⟨G.pathCombs p, ?_, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      have hle := G.pathCombs_le_pathLen p; rw [hp] at hle; omega
    · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂; simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_const, walkCombsCountZ_ofNat, Nat.cast_smul_eq_nsmul ℤ]
  simp only [S, closedWalkOfLenFinset, Finset.filter_filter]

/-- Generating series for first-return cycles based at `v₀`. -/
noncomputable def firstReturnSeries {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) : PowerSeries (Polynomial ℤ) :=
  @weightedSeries (FirstReturnCycle v₀)
    (fun c ↦ G.pathLen c.1) (fun c ↦ G.pathCombs c.1) (fintypeFirstReturnOfLen G v₀)

/-- Unfolding lemma for `firstReturnSeries`. -/
theorem firstReturnSeries_def {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) :
    firstReturnSeries G v₀ = @weightedSeries (FirstReturnCycle v₀)
      (fun c ↦ G.pathLen c.1) (fun c ↦ G.pathCombs c.1) (fintypeFirstReturnOfLen G v₀) := rfl

private lemma pathLen_listFirstReturnToWalk {V : Type*} [Quiver V]
    (G : WeightedQuiver V) (v₀ : V) (L : List (FirstReturnCycle v₀)) :
    G.pathLen (WeightedQuiver.listFirstReturnToWalk v₀ L) =
      listLen (fun c : FirstReturnCycle v₀ ↦ G.pathLen c.1) L := by
  induction L with
  | nil => rfl
  | cons c cs ih => simp [ih]

private lemma pathCombs_listFirstReturnToWalk {V : Type*} [Quiver V]
    (G : WeightedQuiver V) (v₀ : V) (L : List (FirstReturnCycle v₀)) :
    G.pathCombs (WeightedQuiver.listFirstReturnToWalk v₀ L) =
      listCombs (fun c : FirstReturnCycle v₀ ↦ G.pathCombs c.1) L := by
  induction L with
  | nil => rfl
  | cons c cs ih => simp [ih]

/-- Fundamental generating-series equation `(1 - firstReturnSeries G v₀) * walkSeries G v₀ = 1`
for closed walks at `v₀` in any finite weighted directed pseudograph. -/
theorem one_sub_firstReturnSeries_mul_walkSeries {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) :
    (1 - firstReturnSeries G v₀) * walkSeries G v₀ = 1 := by
  let instW := fintypeClosedWalkOfLen G v₀
  let instF := fintypeFirstReturnOfLen G v₀
  let instL := fintypeListOfLen (fun c : FirstReturnCycle v₀ ↦ G.pathLen c.1)
    (fun c ↦ c.pathLen_pos G)
  have hcongr := @weightedSeries_congr (List (FirstReturnCycle v₀)) (Quiver.Path v₀ v₀)
    (listLen fun c : FirstReturnCycle v₀ ↦ G.pathLen c.1)
    (listCombs fun c : FirstReturnCycle v₀ ↦ G.pathCombs c.1)
    G.pathLen G.pathCombs instL instW
    (closedWalkEquivListFirstReturn v₀).symm
    (fun L ↦ pathLen_listFirstReturnToWalk G v₀ L)
    (fun L ↦ pathCombs_listFirstReturnToWalk G v₀ L)
  have hlist := @weightedSeries_list (FirstReturnCycle v₀) _
    (fun c : FirstReturnCycle v₀ ↦ G.pathLen c.1)
    (fun c : FirstReturnCycle v₀ ↦ G.pathCombs c.1)
    (fun c ↦ c.pathLen_pos G) instF
  have hwalk : walkSeries G v₀ =
      1 + firstReturnSeries G v₀ * walkSeries G v₀ := by
    rw [walkSeries_eq_weightedSeries]
    conv_lhs => rw [← hcongr, hlist, hcongr]
    rfl
  calc (1 - firstReturnSeries G v₀) * walkSeries G v₀
      = walkSeries G v₀ - firstReturnSeries G v₀ * walkSeries G v₀ := by ring
    _ = (1 + firstReturnSeries G v₀ * walkSeries G v₀) -
          firstReturnSeries G v₀ * walkSeries G v₀ := by nth_rw 1 [hwalk]
    _ = 1 := by ring

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (x : ℤ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem seriesCoeffZ_walkSeries {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n k : ℤ) :
    seriesCoeffZ (walkSeries G v₀) n k = (walkCombsCountZ G v₀ n k : ℤ) := by
  by_cases hn : 0 ≤ n
  · by_cases hk : 0 ≤ k
    · lift n to ℕ using hn; lift k to ℕ using hk
      simp only [seriesCoeffZ, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
        walkSeries, PowerSeries.coeff_mk]
      rw [coeff_finset_sum_poly]
      simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      by_cases hkn : k ≤ n
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbk.symm)]
        · intro hk_not; exact absurd (Finset.mem_range.mpr (by omega)) hk_not
      · rw [Finset.sum_eq_zero fun b hb ↦ by
          rw [Finset.mem_range] at hb; exact ite_eq_right_iff.mpr (fun h ↦ by omega)]
        symm
        rw [walkCombsCountZ_ofNat, Nat.cast_eq_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro p _ ⟨hpL, hpK⟩; have := G.pathCombs_le_pathLen p; omega
    · have hklt : k < 0 := Int.lt_of_not_ge hk
      rw [walkCombsCountZ_of_neg_right G v₀ n hklt]
      simp [seriesCoeffZ, hk]
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCombsCountZ_of_neg_left G v₀ hnlt k]
    simp [seriesCoeffZ, hn]

@[simp] theorem seriesCoeffZ₁_walkCountSeries {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℤ) :
    seriesCoeffZ₁ (walkCountSeries G v₀) n = (walkCountZ G v₀ n : ℤ) := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    simp only [seriesCoeffZ₁, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      walkCountSeries, PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
      walkSeries, PowerSeries.coeff_mk]
    rw [eval_finset_sum_poly]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, walkCountZ_ofNat]
    simp_rw [walkCombsCountZ_ofNat]
    norm_cast
    let S := (boundedPathsFinset v₀ n v₀).filter fun p ↦ G.pathLen p = n
    have hpart :
        (∑ k ∈ Finset.range (n + 1),
          ((boundedPathsFinset v₀ n v₀).filter
            fun p ↦ G.pathLen p = n ∧ G.pathCombs p = k).card) = S.card := by
      have hsub : ∀ k,
          ((boundedPathsFinset v₀ n v₀).filter
            fun p ↦ G.pathLen p = n ∧ G.pathCombs p = k) =
          S.filter fun p ↦ G.pathCombs p = k := fun k ↦ by
        ext p; simp only [S, Finset.mem_filter, and_assoc]
      simp_rw [hsub]
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S]
        refine ⟨fun ⟨_, _, hpS, _⟩ ↦ hpS, fun hpS ↦
          ⟨G.pathCombs p, by have := G.pathCombs_le_pathLen p; omega, hpS, rfl⟩⟩
      · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂; simp only [Finset.mem_filter] at hp₁ hp₂
        exact hne (hp₁.2.symm.trans hp₂.2)
    exact hpart
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCountZ_of_neg G v₀ hnlt]
    simp [seriesCoeffZ₁, hn]

end Papers.arxiv_2209_01377
