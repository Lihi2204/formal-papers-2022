module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic

import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity
import TauCeti.Combinatorics.Network.ShortestAugmentation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Bipartite `k`-Factors and Perfect Matching Lower Bound

This module proves the bipartite perfect-matching lower bound used in Sah–Sawhney's enumeration of
coprime permutations: every balanced bipartite graph on parts `A` and `B` of size `n` whose
bipartite complement has maximum degree `Δ ≤ n / 3` contains at least `((n - 2 * Δ) / e) ^ n`
perfect matchings.

The proof proceeds in three steps:
1. **Bipartite `k`-factor theorem** (Alon–Rödl–Ruciński): via the max-flow / min-cut theorem
   (`TauCeti.Flow.exists_val_eq_arrowSum`) on the four-layer network
   `source → row a → col b → sink`, a bipartite relation `E : A → B → Prop` admits a `k`-regular
   `{0, 1}`-matrix supported on `E` whenever every pair `(X, Y)` satisfies the cut condition
   `k * n ≤ k * (|X| + |Y|) + |{(a, b) ∈ Xᶜ ×ˢ Yᶜ | E a b}|`.
2. **Complement-degree cut inequality**: when `3 * Δ ≤ n` and every vertex has at most `Δ`
   non-neighbors in the opposite part, the cut condition holds for `k = n - 2 * Δ`.
3. **Permanent lower bound**: scaling a `k`-regular `{0, 1}`-matrix supported on `E` by `k⁻¹`
   produces a doubly stochastic matrix; applying the Egorychev–Falikman / van der Waerden permanent
   lower bound (`Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic`) and the elementary
   inequality `(n / e) ^ n ≤ n!` yields the lower bound on perfect matchings, both in bipartite
   relation form and for a `SimpleGraph (A ⊕ B)`.

## Main declarations

* `Papers.arxiv_2203_06268.exists_kFactorMatrix_of_cut`: bipartite `k`-factor existence from the
  Alon–Rödl–Ruciński cut condition via `TauCeti.Flow`.
* `Papers.arxiv_2203_06268.cut_ineq_of_complement_degree_le`: verification of the cut inequality
for
  `k = n - 2 * Δ` under maximum complement degree `Δ` with `3 * Δ ≤ n`.
* `Papers.arxiv_2203_06268.card_perfectMatchings_ge`: perfect matching lower bound
  `((n - 2 * Δ) / e) ^ n ≤ |{f : A ≃ B // ∀ a, E a (f a)}|` for a bipartite relation `E`.
* `Papers.arxiv_2203_06268.card_perfectMatchings_simpleGraph_ge`: `SimpleGraph (A ⊕ B)` bipartite
corollary
  bounding the number of spanning `SimpleGraph.Subgraph.IsPerfectMatching` subgraphs.
* `Papers.arxiv_2203_06268.card_perfectMatchings_completeBipartite_fin3` and
  `Papers.arxiv_2203_06268.card_perfectMatchings_cycle6`: concrete sanity checks on `K_{3,3}` (`Δ
  = 0`) and
  `C_6` (`Δ = 1`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2203.06268):
*  — `Papers.arxiv_2203_06268.card_perfectMatchings_ge` and
  `Papers.arxiv_2203_06268.card_perfectMatchings_simpleGraph_ge`, via
  `Papers.arxiv_2203_06268.exists_kFactorMatrix_of_cut`
  and `Papers.arxiv_2203_06268.cut_ineq_of_complement_degree_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_06268

open Finset

/-! ### 1. Bipartite `k`-factor theorem via network flows -/

section KFactorFlow

/-- Vertex type of the four-layer bipartite `k`-factor network on parts `A` and `B`. -/
private inductive KFactorVertex (A B : Type*) : Type _
  | source
  | row (a : A)
  | col (b : B)
  | sink
  deriving DecidableEq

private def kFactorVertexEquiv (A B : Type*) : KFactorVertex A B ≃ Unit ⊕ A ⊕ B ⊕ Unit where
  toFun
    | .source => .inl ()
    | .row a => .inr (.inl a)
    | .col b => .inr (.inr (.inl b))
    | .sink => .inr (.inr (.inr ()))
  invFun
    | .inl () => .source
    | .inr (.inl a) => .row a
    | .inr (.inr (.inl b)) => .col b
    | .inr (.inr (.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | a | b | ⟨⟩ <;> rfl

private instance instFintypeKFactorVertex (A B : Type*) [Fintype A] [Fintype B] :
    Fintype (KFactorVertex A B) :=
  Fintype.ofEquiv _ (kFactorVertexEquiv A B).symm

private lemma sum_kFactorVertex {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M]
    (f : KFactorVertex A B → M) :
    ∑ v : KFactorVertex A B, f v =
      f .source + (∑ a : A, f (.row a)) + (∑ b : B, f (.col b)) + f .sink := by
  rw [← (kFactorVertexEquiv A B).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

/-- Directed arrow family for the four-layer bipartite `k`-factor network. -/
private def KFactorArrow (A B : Type*) : KFactorVertex A B → KFactorVertex A B → Type
  | .source, .row _ | .row _, .col _ | .col _, .sink => PUnit
  | _, _ => PEmpty

private instance instFintypeKFactorArrow (A B : Type*) :
    ∀ u v : KFactorVertex A B, Fintype (KFactorArrow A B u v)
  | .source, .row _ | .row _, .col _ | .col _, .sink => inferInstanceAs (Fintype PUnit)
  | .source, .source | .source, .col _ | .source, .sink | .row _, .source | .row _, .row _
  | .row _, .sink | .col _, .source | .col _, .row _ | .col _, .col _ | .sink, _ =>
    inferInstanceAs (Fintype PEmpty)

private instance instDecidableEqKFactorArrow (A B : Type*) :
    ∀ u v : KFactorVertex A B, DecidableEq (KFactorArrow A B u v)
  | .source, .row _ | .row _, .col _ | .col _, .sink => inferInstanceAs (DecidableEq PUnit)
  | .source, .source | .source, .col _ | .source, .sink | .row _, .source | .row _, .row _
  | .row _, .sink | .col _, .source | .col _, .row _ | .col _, .col _ | .sink, _ =>
    inferInstanceAs (DecidableEq PEmpty)

section ArrowSums
variable {A B M : Type*} [AddCommMonoid M]
local notation "Arr" => KFactorArrow A B

@[simp] private lemma sum_kArr_src_row (a : A) (g : Arr .source (.row a) → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim
@[simp] private lemma sum_kArr_row_col (a : A) (b : B) (g : Arr (.row a) (.col b) → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim
@[simp] private lemma sum_kArr_col_sink (b : B) (g : Arr (.col b) .sink → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim
@[simp] private lemma sum_kArr_to_src (u : KFactorVertex A B) (g : Arr u .source → M) :
    ∑ e, g e = 0 := by cases u <;> exact Fintype.sum_eq_zero g fun e ↦ nomatch e
@[simp] private lemma sum_kArr_from_sink (v : KFactorVertex A B) (g : Arr .sink v → M) :
    ∑ e, g e = 0 := by cases v <;> exact Fintype.sum_eq_zero g fun e ↦ nomatch e
@[simp] private lemma sum_kArr_src_col (b : B) (g : Arr .source (.col b) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e
@[simp] private lemma sum_kArr_src_sink (g : Arr .source .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e
@[simp] private lemma sum_kArr_row_row (a a' : A) (g : Arr (.row a) (.row a') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e
@[simp] private lemma sum_kArr_row_sink (a : A) (g : Arr (.row a) .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e
@[simp] private lemma sum_kArr_col_row (b : B) (a : A) (g : Arr (.col b) (.row a) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e
@[simp] private lemma sum_kArr_col_col (b b' : B) (g : Arr (.col b) (.col b') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e
end ArrowSums

private lemma excessAt_kFactor_source {A B : Type*} [Fintype A] [Fintype B]
    (f : TauCeti.Assignment (KFactorArrow A B) ℤ) :
    TauCeti.excessAt f .source = -∑ a : A, f (x := .source) (y := .row a) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_kFactorVertex]

private lemma excessAt_kFactor_row {A B : Type*} [Fintype A] [Fintype B]
    (f : TauCeti.Assignment (KFactorArrow A B) ℤ) (a : A) :
    TauCeti.excessAt f (.row a) =
      f (x := .source) (y := .row a) PUnit.unit -
        ∑ b : B, f (x := .row a) (y := .col b) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_kFactorVertex]

private lemma excessAt_kFactor_col {A B : Type*} [Fintype A] [Fintype B]
    (f : TauCeti.Assignment (KFactorArrow A B) ℤ) (b : B) :
    TauCeti.excessAt f (.col b) =
      (∑ a : A, f (x := .row a) (y := .col b) PUnit.unit) -
        f (x := .col b) (y := .sink) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_kFactorVertex]

private lemma excessAt_kFactor_sink {A B : Type*} [Fintype A] [Fintype B]
    (f : TauCeti.Assignment (KFactorArrow A B) ℤ) :
    TauCeti.excessAt f .sink = ∑ b : B, f (x := .col b) (y := .sink) PUnit.unit := by
  simp [TauCeti.excessAt_def, sum_kFactorVertex]

private def kFactorCap {A B : Type*} (E : A → B → Prop) [DecidableRel E] (k : ℕ) :
    TauCeti.Assignment (KFactorArrow A B) ℤ := fun ⦃u v⦄ e ↦
  match u, v, e with
  | .source, .row _, _ => (k : ℤ)
  | .row a, .col b, _ => if E a b then 1 else 0
  | .col _, .sink, _ => (k : ℤ)

private lemma kFactorCap_nonneg {A B : Type*} (E : A → B → Prop) [DecidableRel E] (k : ℕ) :
    0 ≤ kFactorCap E k := by
  intro u v e
  change 0 ≤ kFactorCap E k e
  cases u <;> cases v <;> cases e
  · exact Int.natCast_nonneg k
  · dsimp [kFactorCap]; split_ifs <;> norm_num
  · exact Int.natCast_nonneg k

private def kFactorCut {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (X : Finset A) (Y : Finset B) : Finset (KFactorVertex A B) :=
  insert .source ((Xᶜ.image KFactorVertex.row) ∪ (Y.image KFactorVertex.col))

@[simp] private lemma source_mem_kFactorCut {A B : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B] (X : Finset A) (Y : Finset B) :
    KFactorVertex.source ∈ kFactorCut X Y := by
  simp [kFactorCut]

@[simp] private lemma sink_notMem_kFactorCut {A B : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B] (X : Finset A) (Y : Finset B) :
    KFactorVertex.sink ∉ kFactorCut X Y := by
  simp [kFactorCut]

@[simp] private lemma row_mem_kFactorCut {A B : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B] (X : Finset A) (Y : Finset B) (a : A) :
    KFactorVertex.row a ∈ kFactorCut X Y ↔ a ∉ X := by
  simp [kFactorCut]

@[simp] private lemma col_mem_kFactorCut {A B : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B] (X : Finset A) (Y : Finset B) (b : B) :
    KFactorVertex.col b ∈ kFactorCut X Y ↔ b ∈ Y := by
  simp [kFactorCut]

private lemma eq_kFactorCut {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {S : Finset (KFactorVertex A B)} (hs : KFactorVertex.source ∈ S)
    (ht : KFactorVertex.sink ∉ S) :
    S = kFactorCut (univ.filter fun a : A ↦ KFactorVertex.row a ∉ S)
      (univ.filter fun b : B ↦ KFactorVertex.col b ∈ S) := by
  ext v; cases v <;> simp [hs, ht]

private lemma arrowSum_kFactorCap_cut {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : A → B → Prop) [DecidableRel E] (k : ℕ)
    (X : Finset A) (Y : Finset B) :
    TauCeti.arrowSum (kFactorCap E k) (kFactorCut X Y) (kFactorCut X Y)ᶜ =
      (k : ℤ) * (X.card + Y.card : ℤ) +
        (((Xᶜ ×ˢ Yᶜ).filter fun p ↦ E p.1 p.2).card : ℤ) := by
  have hmid :
      (∑ a : A, ∑ b : B,
        if a ∉ X ∧ b ∉ Y then (if E a b then (1 : ℤ) else 0) else 0) =
      (((Xᶜ ×ˢ Yᶜ).filter fun p ↦ E p.1 p.2).card : ℤ) := by
    rw [card_filter, Nat.cast_sum, sum_product]
    have houter :
        (∑ a : A, ∑ b : B, if a ∉ X ∧ b ∉ Y then (if E a b then (1 : ℤ) else 0) else 0) =
        ∑ a ∈ Xᶜ, ∑ b ∈ Yᶜ, if E a b then (1 : ℤ) else 0 := by
      calc ∑ a : A, ∑ b : B,
            (if a ∉ X ∧ b ∉ Y then (if E a b then (1 : ℤ) else 0) else 0)
          = ∑ a : A, if a ∈ Xᶜ then
              ∑ b : B, (if b ∈ Yᶜ then (if E a b then (1 : ℤ) else 0) else 0) else 0 := by
            refine sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a ∈ X <;> simp [ha]
        _ = ∑ a ∈ Xᶜ, ∑ b ∈ Yᶜ, if E a b then (1 : ℤ) else 0 := by
            rw [sum_ite_mem, univ_inter]
            refine sum_congr rfl fun a _ ↦ ?_
            rw [sum_ite_mem, univ_inter]
    rw [houter]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  have hX : (∑ a : A, if a ∈ X then (k : ℤ) else 0) = (k : ℤ) * (X.card : ℤ) := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have hY : (∑ b : B, if b ∈ Y then (k : ℤ) else 0) = (k : ℤ) * (Y.card : ℤ) := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp only [sum_kFactorVertex, source_mem_kFactorCut, sink_notMem_kFactorCut, row_mem_kFactorCut,
    col_mem_kFactorCut, mem_compl, not_true_eq_false, not_false_eq_true, not_not, true_and,
    and_true, sum_kArr_src_row, sum_kArr_row_col, sum_kArr_col_sink, sum_kArr_to_src,
    sum_kArr_from_sink, sum_kArr_src_col, sum_kArr_src_sink, sum_kArr_row_row, sum_kArr_row_sink,
    sum_kArr_col_row, sum_kArr_col_col, sum_const_zero, add_zero, zero_add, kFactorCap]
  rw [hX, hY, hmid]
  ring

/-- **Bipartite `k`-factor theorem** (Alon–Rödl–Ruciński): given balanced finite vertex parts `A`
and `B` of cardinality `n` and a bipartite edge relation `E : A → B → Prop`, if every pair of
subsets `X ⊆ A`, `Y ⊆ B` satisfies the cut inequality
`k * n ≤ k * (|X| + |Y|) + |{(a, b) ∈ Xᶜ ×ˢ Yᶜ | E a b}|`, then there exists a `{0, 1}`-valued
matrix `M : Matrix A B ℕ` supported on `E` whose row and column sums all equal `k`. -/
theorem exists_kFactorMatrix_of_cut {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : A → B → Prop} [DecidableRel E] {n k : ℕ}
    (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (hcut : ∀ (X : Finset A) (Y : Finset B),
      k * n ≤ k * (X.card + Y.card) + ((Xᶜ ×ˢ Yᶜ).filter fun p ↦ E p.1 p.2).card) :
    ∃ M : Matrix A B ℕ,
      (∀ a b, M a b = 0 ∨ M a b = 1) ∧
      (∀ a b, M a b = 1 → E a b) ∧
      (∀ a, ∑ b, M a b = k) ∧
      (∀ b, ∑ a, M a b = k) := by
  obtain ⟨f, S, hs, ht, hfS⟩ := TauCeti.Flow.exists_val_eq_arrowSum
    (show (KFactorVertex.source : KFactorVertex A B) ≠ .sink by simp)
    (kFactorCap_nonneg E k)
  have hval_le : f.val ≤ (k : ℤ) * (n : ℤ) := by
    have hsrc := f.val_le_arrowSum (S := kFactorCut (univ : Finset A) (∅ : Finset B))
      (source_mem_kFactorCut _ _) (sink_notMem_kFactorCut _ _)
    rw [arrowSum_kFactorCap_cut] at hsrc
    simpa [hA] using hsrc
  have hval_ge : (k : ℤ) * (n : ℤ) ≤ f.val := by
    set X : Finset A := univ.filter fun a ↦ KFactorVertex.row a ∉ S
    set Y : Finset B := univ.filter fun b ↦ KFactorVertex.col b ∈ S
    have hS : S = kFactorCut X Y := eq_kFactorCut hs ht
    rw [hfS, hS, arrowSum_kFactorCap_cut]
    exact_mod_cast hcut X Y
  have hval : f.val = (k : ℤ) * (n : ℤ) := le_antisymm hval_le hval_ge
  have hval_src : f.val = ∑ a : A, f.toFun (x := .source) (y := .row a) PUnit.unit := by
    have hsrc := f.excessAt_source
    rw [excessAt_kFactor_source] at hsrc
    exact neg_inj.mp hsrc.symm
  have hval_sink : f.val = ∑ b : B, f.toFun (x := .col b) (y := .sink) PUnit.unit := by
    rw [TauCeti.BoundedFlow.val_def, excessAt_kFactor_sink]
  have hsrc_sat : ∀ a : A, f.toFun (x := .source) (y := .row a) PUnit.unit = (k : ℤ) := fun a ↦
    (sum_eq_sum_iff_of_le (s := univ) (g := fun _ : A ↦ (k : ℤ)) fun a' _ ↦
      f.le_upper (x := .source) (y := .row a') PUnit.unit).mp
      (by rw [← hval_src, hval, sum_const, card_univ, hA, nsmul_eq_mul, mul_comm]) a (mem_univ a)
  have hsink_sat : ∀ b : B, f.toFun (x := .col b) (y := .sink) PUnit.unit = (k : ℤ) := fun b ↦
    (sum_eq_sum_iff_of_le (s := univ) (g := fun _ : B ↦ (k : ℤ)) fun b' _ ↦
      f.le_upper (x := .col b') (y := .sink) PUnit.unit).mp
      (by rw [← hval_sink, hval, sum_const, card_univ, hB, nsmul_eq_mul, mul_comm]) b (mem_univ b)
  let M : Matrix A B ℕ := Matrix.of fun a b ↦ (f.toFun (x := .row a) (y := .col b) PUnit.unit).toNat
  have hcast : ∀ a b, (M a b : ℤ) = f.toFun (x := .row a) (y := .col b) PUnit.unit := fun a b ↦
    Int.toNat_of_nonneg (f.nonneg (x := .row a) (y := .col b) PUnit.unit)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro a b
    have hlo := f.nonneg (x := .row a) (y := .col b) PUnit.unit
    have hhi : f.toFun (x := .row a) (y := .col b) PUnit.unit ≤ if E a b then 1 else 0 :=
      f.le_upper (x := .row a) (y := .col b) PUnit.unit
    have hc := hcast a b
    split_ifs at hhi <;> omega
  · intro a b h1
    by_contra hne
    have hhi : f.toFun (x := .row a) (y := .col b) PUnit.unit ≤ if E a b then 1 else 0 :=
      f.le_upper (x := .row a) (y := .col b) PUnit.unit
    simp only [hne, ite_false] at hhi
    have hc := hcast a b
    omega
  · intro a
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum, sum_congr rfl fun b _ ↦ hcast a b]
    have hcons := f.conserve (.row a) (by simp) (by simp)
    rw [excessAt_kFactor_row] at hcons
    rw [← sub_eq_zero.mp hcons, hsrc_sat a]
  · intro b
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum, sum_congr rfl fun a _ ↦ hcast a b]
    have hcons := f.conserve (.col b) (by simp) (by simp)
    rw [excessAt_kFactor_col] at hcons
    rw [sub_eq_zero.mp hcons, hsink_sat b]

end KFactorFlow

/-! ### 2. Complement-degree cut inequality -/

section ComplementDegreeCut

/-- Pure integer inequality underlying the complement-degree cut condition: when `3 * Δ ≤ n`,
`x + y ≤ n`, and `y ≤ x`, we have `(n - 2 * Δ) * (n - x - y) ≤ (n - x) * (n - y - Δ)`. -/
private lemma cut_arith_of_le {n Δ x y : ℕ} (hΔ : 3 * Δ ≤ n) (hxy : x + y ≤ n) (hyx : y ≤ x) :
    (n - 2 * Δ) * (n - x - y) ≤ (n - x) * (n - y - Δ) := by
  have h1 : (n - 2 * Δ : ℤ) * (n - x - y : ℤ) ≤ (n - x : ℤ) * (n - y - Δ : ℤ) := by
    have hident :
        (n - x : ℤ) * (n - y - Δ : ℤ) - (n - 2 * Δ : ℤ) * (n - x - y : ℤ) =
          (Δ : ℤ) * (n - x - y : ℤ) + (y : ℤ) * (x - Δ : ℤ) := by ring
    have hident2 :
        (n - x : ℤ) * (n - y - Δ : ℤ) - (n - 2 * Δ : ℤ) * (n - x - y : ℤ) =
          (Δ : ℤ) * (n - 2 * Δ : ℤ) + (x - 2 * Δ : ℤ) * (y - Δ : ℤ) := by ring
    by_cases hxΔ : Δ ≤ x
    · have hnonneg : 0 ≤ (Δ : ℤ) * (n - x - y : ℤ) + (y : ℤ) * (x - Δ : ℤ) :=
        add_nonneg (mul_nonneg (by positivity) (by omega)) (mul_nonneg (by positivity) (by omega))
      linarith
    · have hnonneg : 0 ≤ (Δ : ℤ) * (n - 2 * Δ : ℤ) + (x - 2 * Δ : ℤ) * (y - Δ : ℤ) :=
        add_nonneg (mul_nonneg (by positivity) (by omega))
          (mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
      linarith
  by_cases hny : Δ ≤ n - y
  · zify [show 2 * Δ ≤ n by omega, show x + y ≤ n by omega,
      show y ≤ n - x by omega, show x ≤ n by omega, show y ≤ n by omega, hny]
    linarith
  · have : n - y - Δ = 0 := by omega
    -- In this case `n - y < Δ`, so `y > n - Δ`, hence `x ≥ y > n - Δ`, contradicting `x + y ≤ n`
    -- since `3 * Δ ≤ n` gives `2 * (n - Δ) > n` (unless `n = 0`, where `n - x - y = 0`).
    have h0 : n - x - y = 0 := by omega
    simp [h0]

/-- Lower bound on the number of `E`-edges between `Xᶜ` and `Yᶜ` via complement row degrees. -/
private lemma card_edges_compl_ge_left {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : A → B → Prop} [DecidableRel E] {n Δ : ℕ}
    (hA : Fintype.card A = n) (hB : Fintype.card B = n)
    (hdegA : ∀ a : A, (univ.filter fun b : B ↦ ¬ E a b).card ≤ Δ)
    (X : Finset A) (Y : Finset B) :
    (n - X.card) * (n - Y.card - Δ) ≤ ((Xᶜ ×ˢ Yᶜ).filter fun p ↦ E p.1 p.2).card := by
  have hXc : Xᶜ.card = n - X.card := by rw [card_compl, hA]
  have hYc : Yᶜ.card = n - Y.card := by rw [card_compl, hB]
  have hfiber :
      ((Xᶜ ×ˢ Yᶜ).filter fun p ↦ E p.1 p.2).card =
        ∑ a ∈ Xᶜ, (Yᶜ.filter fun b ↦ E a b).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [card_filter]
  rw [hfiber, ← hXc]
  calc Xᶜ.card * (n - Y.card - Δ)
      = ∑ _a ∈ Xᶜ, (n - Y.card - Δ) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ Xᶜ, (Yᶜ.filter fun b ↦ E a b).card := by
        refine sum_le_sum fun a _ ↦ ?_
        have hpart := card_filter_add_card_filter_not (s := Yᶜ) (p := fun b ↦ E a b)
        have hnon : (Yᶜ.filter fun b ↦ ¬ E a b).card ≤ Δ :=
          (card_le_card (filter_subset_filter _ (subset_univ Yᶜ))).trans (hdegA a)
        omega

/-- **Complement-degree cut inequality**: if balanced parts `A`, `B` of size `n` have maximum
bipartite complement degree at most `Δ` with `3 * Δ ≤ n`, then the Alon–Rödl–Ruciński cut
inequality holds for `k = n - 2 * Δ` and all `X ⊆ A`, `Y ⊆ B`. -/
theorem cut_ineq_of_complement_degree_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : A → B → Prop} [DecidableRel E] {n Δ : ℕ}
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) (hΔ : 3 * Δ ≤ n)
    (hdegA : ∀ a : A, (univ.filter fun b : B ↦ ¬ E a b).card ≤ Δ)
    (hdegB : ∀ b : B, (univ.filter fun a : A ↦ ¬ E a b).card ≤ Δ)
    (X : Finset A) (Y : Finset B) :
    (n - 2 * Δ) * n ≤
      (n - 2 * Δ) * (X.card + Y.card) + ((Xᶜ ×ˢ Yᶜ).filter fun p ↦ E p.1 p.2).card := by
  by_cases hxy : n ≤ X.card + Y.card
  · exact (Nat.mul_le_mul_left (n - 2 * Δ) hxy).trans (Nat.le_add_right _ _)
  · push Not at hxy
    have hsplit : (n - 2 * Δ) * n =
        (n - 2 * Δ) * (X.card + Y.card) + (n - 2 * Δ) * (n - X.card - Y.card) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [hsplit]
    refine Nat.add_le_add_left ?_ _
    rcases le_total Y.card X.card with hyx | hxy'
    · exact (cut_arith_of_le hΔ hxy.le hyx).trans (card_edges_compl_ge_left hA hB hdegA X Y)
    · have hswap :
          ((Yᶜ ×ˢ Xᶜ).filter fun p ↦ E p.2 p.1).card =
            ((Xᶜ ×ˢ Yᶜ).filter fun p ↦ E p.1 p.2).card := by
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          simp only [mem_filter, mem_product] at hp
          exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2], rfl⟩
      have hedge := card_edges_compl_ge_left (E := fun b a ↦ E a b) hB hA hdegB Y X
      rw [hswap] at hedge
      have harith := cut_arith_of_le hΔ (by omega : Y.card + X.card ≤ n) hxy'
      rw [show n - Y.card - X.card = n - X.card - Y.card by omega] at harith
      exact harith.trans hedge

end ComplementDegreeCut

/-! ### 3. Permanent and perfect matching lower bound (`lem:matchings`) -/

section PerfectMatchings

/-- Elementary Stirling lower bound: `(n / e) ^ n ≤ n!` for every `n : ℕ`. -/
private lemma div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_pos : (0 : ℝ) < Real.exp 1 ^ n := pow_pos (Real.exp_pos 1) n
  rw [div_pow, div_le_iff₀ hexp_pos, ← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ hfact_pos] at hexp
  linarith

/-- For a `{0, 1}`-valued matrix `M : Matrix A B ℕ` supported on `E`, transporting along any
bijection `e : A ≃ B` yields a real matrix whose permanent is at most the number of perfect
matchings `{f : A ≃ B // ∀ a, E a (f a)}`. -/
private lemma permanent_le_card_perfectMatchings {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : A → B → Prop} [DecidableRel E]
    (M : Matrix A B ℕ) (h01 : ∀ a b, M a b = 0 ∨ M a b = 1) (hsupp : ∀ a b, M a b = 1 → E a b)
    (e : A ≃ B) :
    ((M.submatrix id e).map (Nat.cast : ℕ → ℝ)).permanent ≤
      (Fintype.card {f : A ≃ B // ∀ a, E a (f a)} : ℝ) := by
  classical
  let A_mat : Matrix A A ℝ := (M.submatrix id e).map (Nat.cast : ℕ → ℝ)
  have hperm : A_mat.permanent = ∑ σ : Equiv.Perm A, ∏ a : A, A_mat a (σ a) := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    rfl
  rw [hperm]
  let good : Finset (Equiv.Perm A) := univ.filter fun σ ↦ ∀ a : A, E a (e (σ a))
  have hterm : ∀ σ : Equiv.Perm A,
      (∏ a : A, A_mat a (σ a)) ≤ if σ ∈ good then (1 : ℝ) else 0 := fun σ ↦ by
    by_cases hσ : σ ∈ good
    · simp only [hσ, ite_true]
      refine Finset.prod_le_one₀ (fun a _ ↦ Nat.cast_nonneg _) (fun a _ ↦ ?_)
      rcases h01 a (e (σ a)) with h0 | h1
      · simp [A_mat, h0]
      · simp [A_mat, h1]
    · simp only [hσ, ite_false]
      simp only [good, mem_filter, mem_univ, true_and, not_forall] at hσ
      rcases hσ with ⟨a₀, ha₀⟩
      have hzero : A_mat a₀ (σ a₀) = 0 := by
        rcases h01 a₀ (e (σ a₀)) with h0 | h1
        · simp [A_mat, h0]
        · exact (ha₀ (hsupp a₀ (e (σ a₀)) h1)).elim
      rw [Finset.prod_eq_zero (mem_univ a₀) hzero]
  have hsum_le : (∑ σ : Equiv.Perm A, ∏ a : A, A_mat a (σ a)) ≤ (good.card : ℝ) := by
    calc ∑ σ : Equiv.Perm A, ∏ a : A, A_mat a (σ a)
        ≤ ∑ σ : Equiv.Perm A, if σ ∈ good then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = (good.card : ℝ) := by simp
  refine hsum_le.trans ?_
  have hcard_eq : good.card = Fintype.card {f : A ≃ B // ∀ a, E a (f a)} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ.trans e, (mem_filter.mp hσ).2⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨f.trans e.symm, mem_filter.mpr ⟨mem_univ _, fun a ↦ by
          simpa using hf a⟩⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (by ext a; simp)
        right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by ext a; simp) }
  exact_mod_cast hcard_eq.le

/-- **Perfect matching lower bound** (`lem:matchings`, bipartite relation form): if balanced finite
sets `A` and `B` of cardinality `n` have an edge relation `E : A → B → Prop` whose bipartite
complement has maximum degree at most `Δ` with `3 * Δ ≤ n`, then the number of perfect matchings
`{f : A ≃ B // ∀ a, E a (f a)}` is at least `((n - 2 * Δ) / e) ^ n`. -/
theorem card_perfectMatchings_ge {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : A → B → Prop} [DecidableRel E] {n Δ : ℕ}
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) (hΔ : 3 * Δ ≤ n)
    (hdegA : ∀ a : A, (univ.filter fun b : B ↦ ¬ E a b).card ≤ Δ)
    (hdegB : ∀ b : B, (univ.filter fun a : A ↦ ¬ E a b).card ≤ Δ) :
    (((n : ℝ) - 2 * (Δ : ℝ)) / Real.exp 1) ^ n ≤
      (Fintype.card {f : A ≃ B // ∀ a, E a (f a)} : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hA
    have : IsEmpty B := Fintype.card_eq_zero_iff.mp hB
    have hpos : 0 < Fintype.card {f : A ≃ B // ∀ a, E a (f a)} :=
      Fintype.card_pos_iff.mpr ⟨⟨Equiv.equivOfIsEmpty A B, fun a ↦ isEmptyElim a⟩⟩
    rw [pow_zero]
    exact_mod_cast hpos
  · set k : ℕ := n - 2 * Δ
    have hk_pos : 0 < k := by omega
    have hk_cast : (k : ℝ) = (n : ℝ) - 2 * (Δ : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * Δ ≤ n), Nat.cast_mul, Nat.cast_ofNat]
    rw [← hk_cast]
    obtain ⟨M, h01, hsupp, hrow, hcol⟩ := exists_kFactorMatrix_of_cut hA hB
      (cut_ineq_of_complement_degree_le hA hB hΔ hdegA hdegB)
    have he_ex : Nonempty (A ≃ B) := Fintype.card_eq.mp (hA.trans hB.symm)
    obtain ⟨e⟩ := he_ex
    let A_mat : Matrix A A ℝ := (M.submatrix id e).map (Nat.cast : ℕ → ℝ)
    let D : Matrix A A ℝ := (k : ℝ)⁻¹ • A_mat
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hD_ds : D ∈ doublyStochastic ℝ A := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun a₁ a₂ ↦ ?_, fun a₁ ↦ ?_, fun a₂ ↦ ?_⟩
      · simp only [D, A_mat, Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
          smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hkR_pos.le) (Nat.cast_nonneg _)
      · simp only [D, A_mat, Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
          smul_eq_mul, ← mul_sum]
        have hsum : (∑ x : A, (M a₁ (e x) : ℝ)) = (k : ℝ) := by
          rw [Fintype.sum_equiv e (fun x ↦ (M a₁ (e x) : ℝ)) (fun b ↦ (M a₁ b : ℝ)) fun _ ↦ rfl]
          exact_mod_cast hrow a₁
        rw [hsum, inv_mul_cancel₀ hkR_pos.ne']
      · simp only [D, A_mat, Matrix.smul_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
          smul_eq_mul, ← mul_sum]
        have hsum : (∑ x : A, (M x (e a₂) : ℝ)) = (k : ℝ) := by
          exact_mod_cast hcol (e a₂)
        rw [hsum, inv_mul_cancel₀ hkR_pos.ne']
    have hvdw := Matrix.permanent_ge_factorial_div_pow_of_mem_doublyStochastic hD_ds
    rw [hA] at hvdw
    have hD_perm : D.permanent = (k : ℝ)⁻¹ ^ n * A_mat.permanent := by
      rw [Matrix.permanent_smul, hA]
    rw [hD_perm] at hvdw
    have hkn_pos : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hkR_pos n
    have hA_ge : ((k : ℝ) / (n : ℝ)) ^ n * (n.factorial : ℝ) ≤ A_mat.permanent := by
      have hmul := mul_le_mul_of_nonneg_left hvdw hkn_pos.le
      rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hkn_pos.ne', one_mul] at hmul
      calc ((k : ℝ) / (n : ℝ)) ^ n * (n.factorial : ℝ)
          = (k : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) := by rw [div_pow]; ring
        _ ≤ A_mat.permanent := hmul
    have hstirl : ((k : ℝ) / Real.exp 1) ^ n ≤ ((k : ℝ) / (n : ℝ)) ^ n * (n.factorial : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      calc ((k : ℝ) / Real.exp 1) ^ n
          = ((k : ℝ) / (n : ℝ)) ^ n * ((n : ℝ) / Real.exp 1) ^ n := by
            rw [← mul_pow, div_mul_div_cancel₀ hn_pos.ne']
        _ ≤ ((k : ℝ) / (n : ℝ)) ^ n * (n.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left (div_exp_pow_le_factorial n) (by positivity)
    exact (hstirl.trans hA_ge).trans (permanent_le_card_perfectMatchings M h01 hsupp e)

/-- **Perfect matching lower bound** (`lem:matchings`, `SimpleGraph` bipartite form): for a simple
graph `G` on `A ⊕ B` with `|A| = |B| = n` whose bipartite complement has maximum degree at most
`Δ` with `3 * Δ ≤ n`, the number of spanning perfect matching subgraphs of `G` is at least
`((n - 2 * Δ) / e) ^ n`. -/
theorem card_perfectMatchings_simpleGraph_ge {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] {n Δ : ℕ}
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) (hΔ : 3 * Δ ≤ n)
    (hdegA : ∀ a : A, (univ.filter fun b : B ↦ ¬ G.Adj (.inl a) (.inr b)).card ≤ Δ)
    (hdegB : ∀ b : B, (univ.filter fun a : A ↦ ¬ G.Adj (.inl a) (.inr b)).card ≤ Δ) :
    (((n : ℝ) - 2 * (Δ : ℝ)) / Real.exp 1) ^ n ≤
      (Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ) := by
  classical
  have hrel := card_perfectMatchings_ge (E := fun a b ↦ G.Adj (.inl a) (.inr b))
    hA hB hΔ hdegA hdegB
  refine hrel.trans ?_
  let φ : {f : A ≃ B // ∀ a, G.Adj (.inl a) (.inr (f a))} →
      {M : G.Subgraph // M.IsPerfectMatching} := fun ⟨f, hf⟩ ↦
    ⟨{ verts := Set.univ
       Adj := fun u v ↦
         match u, v with
         | .inl a, .inr b => f a = b
         | .inr b, .inl a => f a = b
         | _, _ => False
       adj_sub := by
         rintro (a | b) (a' | b') h
         · exact False.elim h
         · subst h; exact hf a
         · subst h; exact (hf a').symm
         · exact False.elim h
       edge_vert := fun _ ↦ trivial },
     ⟨fun v _ ↦ by
        cases v with
        | inl a =>
          refine ⟨.inr (f a), rfl, ?_⟩
          rintro (a' | b') h
          · exact False.elim h
          · exact congrArg Sum.inr (Eq.symm h)
        | inr b =>
          refine ⟨.inl (f.symm b), f.apply_symm_apply b, ?_⟩
          rintro (a' | b') h
          · exact congrArg Sum.inl (f.injective (Eq.trans h (f.apply_symm_apply b).symm))
          · exact False.elim h,
      fun _ ↦ trivial⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h
    apply Subtype.ext
    ext a
    have hadj : (φ ⟨f₁, hf₁⟩).1.Adj (.inl a) (.inr (f₁ a)) := rfl
    rw [h] at hadj
    exact Eq.symm hadj
  have hle : Fintype.card {f : A ≃ B // ∀ a, G.Adj (.inl a) (.inr (f a))} ≤
      Nat.card {M : G.Subgraph // M.IsPerfectMatching} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective φ hφ_inj
  exact_mod_cast hle

end PerfectMatchings

/-! ### 4. Concrete sanity checks (`K_{3,3}` and `C_6`) -/

section ConcreteChecks

/-- Sanity check on `K_{3,3}` (`n = 3`, `Δ = 0`): all `3! = 6` bijections `Fin 3 ≃ Fin 3` are
perfect matchings, and `card_perfectMatchings_ge` applies to give `(3 / e) ^ 3 ≤ 6`. -/
theorem card_perfectMatchings_completeBipartite_fin3 :
    let E : Fin 3 → Fin 3 → Prop := fun _ _ ↦ True
    Fintype.card {f : Fin 3 ≃ Fin 3 // ∀ a, E a (f a)} = 6 ∧
      (((3 : ℝ) - 2 * (0 : ℝ)) / Real.exp 1) ^ 3 ≤
        (Fintype.card {f : Fin 3 ≃ Fin 3 // ∀ a, E a (f a)} : ℝ) := by
  intro E
  have hbound := card_perfectMatchings_ge (E := E) (n := 3) (Δ := 0)
    (Fintype.card_fin 3) (Fintype.card_fin 3) (by decide)
    (fun a ↦ by simp [E]) (fun b ↦ by simp [E])
  refine ⟨?_, ?_⟩
  · have heq : Fintype.card {f : Fin 3 ≃ Fin 3 // ∀ a, E a (f a)} =
        Fintype.card (Equiv.Perm (Fin 3)) :=
      Fintype.card_congr
        { toFun := fun f ↦ f.1
          invFun := fun f ↦ ⟨f, fun _ ↦ trivial⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_perm, Fintype.card_fin]
    decide
  · have hcast : (((3 : ℝ) - 2 * (0 : ℝ)) / Real.exp 1) ^ 3 =
        ((((3 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) / Real.exp 1) ^ 3 := by norm_num
    rw [hcast]
    exact hbound.trans_eq (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _)))

/-- Sanity check on the 6-cycle `C_6` (`n = 3`, `Δ = 1`, `E a b ↔ a ≠ b`): the bipartite
complement is a perfect matching (`Δ = 1 = n / 3`), `C_6` has `2` perfect matchings (derangements
of `Fin 3`), and `card_perfectMatchings_ge` yields `((3 - 2) / e) ^ 3 ≤ 2`. -/
theorem card_perfectMatchings_cycle6 :
    let E : Fin 3 → Fin 3 → Prop := fun a b ↦ a ≠ b
    Fintype.card {f : Fin 3 ≃ Fin 3 // ∀ a, E a (f a)} = 2 ∧
      (((3 : ℝ) - 2 * (1 : ℝ)) / Real.exp 1) ^ 3 ≤
        (Fintype.card {f : Fin 3 ≃ Fin 3 // ∀ a, E a (f a)} : ℝ) := by
  intro E
  have hdegA : ∀ a : Fin 3, (univ.filter fun b : Fin 3 ↦ ¬ E a b).card ≤ 1 := fun a ↦ by
    fin_cases a <;> decide
  have hdegB : ∀ b : Fin 3, (univ.filter fun a : Fin 3 ↦ ¬ E a b).card ≤ 1 := fun b ↦ by
    fin_cases b <;> decide
  have hbound := card_perfectMatchings_ge (E := E) (n := 3) (Δ := 1)
    (Fintype.card_fin 3) (Fintype.card_fin 3) (by decide) hdegA hdegB
  refine ⟨by decide, ?_⟩
  have hcast : (((3 : ℝ) - 2 * (1 : ℝ)) / Real.exp 1) ^ 3 =
      ((((3 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ)) / Real.exp 1) ^ 3 := by norm_num
  rw [hcast]
  exact hbound.trans_eq (congrArg Nat.cast (Fintype.card_congr (Equiv.refl _)))

end ConcreteChecks

end Papers.arxiv_2203_06268
