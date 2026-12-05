module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holly Carter, N. Bradley Fox, "Odd Prime
   Graph Labelings", arXiv:2208.08488, https://arxiv.org/abs/2208.08488. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Papers.arxiv_2208_08488.Defs

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Odd Prime Labelings of Cycle Book Graphs and Prism Graphs

This module formalizes the book graph and prism graph results in Section 3 (*Combinations of
Cycles*, ) of Holly Carter and N. Bradley Fox, *Odd Prime Graph Labelings*
(`arXiv:2208.08488v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_08488.CycleBookVert`,
  `Papers.arxiv_2208_08488.cycleBookGraph`,
  `Papers.arxiv_2208_08488.card_cycleBookVert`,
  `Papers.arxiv_2208_08488.isOddPrime_cycleBookGraph`,
  `Papers.arxiv_2208_08488.cycleBookGraphThreeIso`,
  `Papers.arxiv_2208_08488.isOddPrime_bookGraph`:
  $n$-page $k$-cycle book graph $B_{n, k}$ on `Bool ⊕ (Fin n × Fin (k - 2))`, proof via
  Bertrand's postulate that $B_{n, k}$ is odd prime for $n \ge 1$ and $k \ge 3$, canonical graph
  isomorphism `cycleBookGraph n 3 ≃g bookGraph n`, and odd primality of `SimpleGraph.bookGraph n`
  for all $n$.
* `Papers.arxiv_2208_08488.cycleBookSinglePageShift`,
  `Papers.arxiv_2208_08488.not_isOddPrimeLabeling_cycleBookSinglePageShift_three_seven`:
  counterexample witness showing why the single-page shift in the source proof must be replaced by
  a global monotonic shift.
* `Papers.arxiv_2208_08488.prismGraphIsoBoxProd`,
  `Papers.arxiv_2208_08488.isOddPrime_generalizedPetersenGraph_one`,
  `Papers.arxiv_2208_08488.generalizedPetersenOddPrimeConjecture_one`:
  canonical isomorphism `generalizedPetersenGraph n 1 ≃g cycleGraph n □ pathGraph 2`, proof that
  every prism graph $\mathrm{GP}(n, 1)$ ($n \ge 3$) is odd prime, and bridge showing that the
  $k = 1$ specialization of `SimpleGraph.GeneralizedPetersenOddPrimeConjecture` holds.

## Source correspondence

* Section 3, book graphs $B_{n, k}$ (`OddPrimeGraphLabelings.tex`, lines 215–236):
  `CycleBookVert`, `cycleBookGraph`, `card_cycleBookVert`, `isOddPrime_cycleBookGraph`,
  `cycleBookGraphThreeIso`, `isOddPrime_bookGraph`, `cycleBookSinglePageShift`,
  `not_isOddPrimeLabeling_cycleBookSinglePageShift_three_seven`.
* Section 3, prism graphs $\mathrm{GP}(n, 1)$ (, lines 240–292):
  `prismGraphIsoBoxProd`, `isOddPrime_generalizedPetersenGraph_one`,
  `generalizedPetersenOddPrimeConjecture_one`.

## Formalization Notes

* In the proof for book graphs $B_{n, k}$ (`arXiv:2208.08488v1`, Section 3, lines 231–236),
  shifting only the single page $a$ containing the Bertrand prime $p$ leaves $w_{a, k-3}$ and
  $w_{a, k-2}$ with difference $2(k-2)(n - a) + 2$ when $a < n$ and $b < k - 2$; see
  `cycleBookSinglePageShift` and `not_isOddPrimeLabeling_cycleBookSinglePageShift_three_seven` for
  $B_{3, 7}$ at $p = 19$ (`gcd(21, 33) = 3`). Shifting `{3, 5, ..., 2(k-2)n + 3} \setminus {p}`
  globally across all pages proves `isOddPrime_cycleBookGraph`.
-/

public section

namespace Papers.arxiv_2208_08488

open SimpleGraph

private lemma coprime_odd_of_index_dist_one_or_two {a b : ℕ}
    (h : a + 1 = b ∨ b + 1 = a ∨ a + 2 = b ∨ b + 2 = a) :
    Nat.Coprime (2 * a + 1) (2 * b + 1) := by
  rcases h with h | h | h | h
  · exact nat_coprime_of_odd_of_dist_eq_two ⟨a, rfl⟩ (Or.inl (by omega))
  · exact nat_coprime_of_odd_of_dist_eq_two ⟨a, rfl⟩ (Or.inr (by omega))
  · exact nat_coprime_of_odd_of_dist_eq_four ⟨a, rfl⟩ (Or.inl (by omega))
  · exact nat_coprime_of_odd_of_dist_eq_four ⟨a, rfl⟩ (Or.inr (by omega))

/-! ### 1. Polygonal Cycle Book Graphs $B_{n, k}$ -/

section CycleBookGraphs

/-- Vertex carrier of the $n$-page $k$-cycle book graph $B_{n, k}$, consisting of the two
shared spine endpoints `Bool` (`.inl false` for $u$, `.inl true` for $v$) and $n$ pages of
$k - 2$ internal vertices `Fin n × Fin (k - 2)`. -/
abbrev CycleBookVert (n k : ℕ) : Type :=
  Bool ⊕ (Fin n × Fin (k - 2))

/-- The $n$-page $k$-cycle book graph $B_{n, k}$ formed by $n$ cycles of length $k$ sharing a
single common spine edge between $u = \mathrm{.inl\,false}$ and $v = \mathrm{.inl\,true}$, with
page vertices $w_{i, j} = \mathrm{.inr\,(i, j)}$ (`i : Fin n`, `j : Fin (k - 2)`). -/
def cycleBookGraph (n k : ℕ) : SimpleGraph (CycleBookVert n k) where
  Adj x y :=
    match x, y with
    | .inl b₁, .inl b₂ => b₁ ≠ b₂
    | .inl false, .inr (_, j) => (j : ℕ) = 0
    | .inl true, .inr (_, j) => (j : ℕ) + 1 = k - 2
    | .inr (_, j), .inl false => (j : ℕ) = 0
    | .inr (_, j), .inl true => (j : ℕ) + 1 = k - 2
    | .inr (i, j), .inr (i', j') =>
        i = i' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j)
  symm := ⟨by
    rintro (b₁ | ⟨i, j⟩) (b₂ | ⟨i', j'⟩) h
    · exact h.symm
    · cases b₁ <;> exact h
    · cases b₂ <;> exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (b | ⟨i, j⟩) h
    · exact h rfl
    · omega⟩

/-- Defining characterization of adjacency in `cycleBookGraph`. -/
theorem cycleBookGraph_adj_def (n k : ℕ) (x y : CycleBookVert n k) :
    (cycleBookGraph n k).Adj x y ↔
      match x, y with
      | .inl b₁, .inl b₂ => b₁ ≠ b₂
      | .inl false, .inr (_, j) => (j : ℕ) = 0
      | .inl true, .inr (_, j) => (j : ℕ) + 1 = k - 2
      | .inr (_, j), .inl false => (j : ℕ) = 0
      | .inr (_, j), .inl true => (j : ℕ) + 1 = k - 2
      | .inr (i, j), .inr (i', j') =>
          i = i' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j) := by rfl

/-- Adjacency between two spine endpoints in `cycleBookGraph`. -/
@[simp, grind =]
theorem cycleBookGraph_adj_inl_inl {n k : ℕ} (b₁ b₂ : Bool) :
    (cycleBookGraph n k).Adj (.inl b₁) (.inl b₂) ↔ b₁ ≠ b₂ := by rfl

/-- Adjacency between the first spine endpoint `false` and a page vertex in `cycleBookGraph`. -/
@[simp, grind =]
theorem cycleBookGraph_adj_false_inr {n k : ℕ} (i : Fin n) (j : Fin (k - 2)) :
    (cycleBookGraph n k).Adj (.inl false) (.inr (i, j)) ↔ (j : ℕ) = 0 := by rfl

/-- Adjacency between the second spine endpoint `true` and a page vertex in `cycleBookGraph`. -/
@[simp, grind =]
theorem cycleBookGraph_adj_true_inr {n k : ℕ} (i : Fin n) (j : Fin (k - 2)) :
    (cycleBookGraph n k).Adj (.inl true) (.inr (i, j)) ↔ (j : ℕ) + 1 = k - 2 := by rfl

/-- Adjacency between a page vertex and the first spine endpoint `false` in `cycleBookGraph`. -/
@[simp, grind =]
theorem cycleBookGraph_adj_inr_false {n k : ℕ} (i : Fin n) (j : Fin (k - 2)) :
    (cycleBookGraph n k).Adj (.inr (i, j)) (.inl false) ↔ (j : ℕ) = 0 := by rfl

/-- Adjacency between a page vertex and the second spine endpoint `true` in `cycleBookGraph`. -/
@[simp, grind =]
theorem cycleBookGraph_adj_inr_true {n k : ℕ} (i : Fin n) (j : Fin (k - 2)) :
    (cycleBookGraph n k).Adj (.inr (i, j)) (.inl true) ↔ (j : ℕ) + 1 = k - 2 := by rfl

/-- Adjacency between two page vertices in `cycleBookGraph`. -/
@[simp, grind =]
theorem cycleBookGraph_adj_inr_inr {n k : ℕ} (i i' : Fin n) (j j' : Fin (k - 2)) :
    (cycleBookGraph n k).Adj (.inr (i, j)) (.inr (i', j')) ↔
      i = i' ∧ ((j : ℕ) + 1 = j' ∨ (j' : ℕ) + 1 = j) := by rfl

/-- Decidability of adjacency in `cycleBookGraph`. -/
instance instDecidableRelCycleBookGraphAdj (n k : ℕ) :
    DecidableRel (cycleBookGraph n k).Adj := fun x y ↦
  match x, y with
  | .inl b₁, .inl b₂ => decidable_of_iff _ (cycleBookGraph_adj_inl_inl b₁ b₂).symm
  | .inl false, .inr (i, j) => decidable_of_iff _ (cycleBookGraph_adj_false_inr i j).symm
  | .inl true, .inr (i, j) => decidable_of_iff _ (cycleBookGraph_adj_true_inr i j).symm
  | .inr (i, j), .inl false => decidable_of_iff _ (cycleBookGraph_adj_inr_false i j).symm
  | .inr (i, j), .inl true => decidable_of_iff _ (cycleBookGraph_adj_inr_true i j).symm
  | .inr (i, j), .inr (i', j') =>
      decidable_of_iff _ (cycleBookGraph_adj_inr_inr i i' j j').symm

/-- The $n$-page $k$-cycle book graph $B_{n, k}$ has `(k - 2) * n + 2` vertices. -/
theorem card_cycleBookVert (n k : ℕ) :
    Fintype.card (CycleBookVert n k) = (k - 2) * n + 2 := by
  simp only [CycleBookVert, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin]
  ring

private lemma coprime_prime_of_ne_of_lt_two_mul {p m : ℕ} (hp : p.Prime) (hm0 : 0 < m)
    (hne : m ≠ p) (hlt : m < 2 * p) : Nat.Coprime p m := by
  refine hp.coprime_iff_not_dvd.mpr ?_
  rintro ⟨q, rfl⟩
  have hq0 : 0 < q := Nat.pos_of_mul_pos_left hm0
  have hq1 : q ≠ 1 := fun hq ↦ hne (by rw [hq, mul_one])
  have hq2 : 2 ≤ q := by omega
  have hge : 2 * p ≤ p * q := by
    rw [mul_comm 2 p]
    exact Nat.mul_le_mul_left p hq2
  omega

/-- Every $n$-page $k$-cycle book graph $B_{n, k}$ with $n \ge 1$ and $k \ge 3$ admits an odd prime
labeling, proved via Bertrand's postulate and a global monotonic odd-integer shift. -/
theorem isOddPrime_cycleBookGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    (cycleBookGraph n k).IsOddPrime := by
  let M := (k - 2) * n
  have hk1 : 1 ≤ k - 2 := by omega
  have hM : 1 ≤ M := Nat.mul_le_mul hk1 hn
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (M + 2) (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let r₀ := p / 2
  have hp_eq : 2 * r₀ + 1 = p := by
    rcases hp_odd with ⟨q, hq⟩
    dsimp only [r₀]
    omega
  have hr₀_lo : 1 ≤ r₀ := by omega
  have hr₀_hi : r₀ ≤ M + 1 := by omega
  let pageIdx : Fin n × Fin (k - 2) → ℕ := fun ⟨i, j⟩ ↦ (k - 2) * (i : ℕ) + (j : ℕ)
  have hpage_lt : ∀ w, pageIdx w < M := by
    rintro ⟨i, j⟩
    dsimp only [pageIdx, M]
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have hm := Nat.mul_le_mul_left (k - 2) hi
    have hj := j.isLt
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  have hpage_inj : Function.Injective pageIdx := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    dsimp only [pageIdx] at h
    have hkpos : 0 < k - 2 := by omega
    have hdiv₁ : ((k - 2) * (i₁ : ℕ) + (j₁ : ℕ)) / (k - 2) = i₁ := by
      rw [add_comm, mul_comm (k - 2), Nat.add_mul_div_right _ _ hkpos,
        Nat.div_eq_of_lt j₁.isLt, zero_add]
    have hdiv₂ : ((k - 2) * (i₂ : ℕ) + (j₂ : ℕ)) / (k - 2) = i₂ := by
      rw [add_comm, mul_comm (k - 2), Nat.add_mul_div_right _ _ hkpos,
        Nat.div_eq_of_lt j₂.isLt, zero_add]
    have hi : (i₁ : ℕ) = (i₂ : ℕ) := by rw [← hdiv₁, h, hdiv₂]
    rw [hi] at h
    exact congrArg₂ Prod.mk (Fin.ext hi) (Fin.ext (by omega))
  let step : ℕ → ℕ := fun t ↦ if t + 1 < r₀ then t + 1 else t + 2
  let f : CycleBookVert n k → ℕ := fun x ↦
    match x with
    | .inl false => 0
    | .inl true => r₀
    | .inr w => step (pageIdx w)
  have hcard := card_cycleBookVert n k
  have hcop_true : ∀ w, Nat.Coprime (2 * f (.inl true) + 1) (2 * f (.inr w) + 1) := fun w ↦ by
    dsimp only [f]
    rw [hp_eq]
    have hw := hpage_lt w
    refine coprime_prime_of_ne_of_lt_two_mul hp (by omega) ?_ ?_ <;>
      (dsimp only [step]; split_ifs <;> omega)
  refine isOddPrime_of_index f ?_ ?_ ?_
  · rintro (b₁ | w₁) (b₂ | w₂) h
    · cases b₁ <;> cases b₂ <;> dsimp only [f] at h <;> first | rfl | omega
    · cases b₁ <;> dsimp only [f, step] at h <;> split_ifs at h <;> omega
    · cases b₂ <;> dsimp only [f, step] at h <;> split_ifs at h <;> omega
    · dsimp only [f, step] at h
      exact congrArg Sum.inr (hpage_inj (by split_ifs at h <;> omega))
  · intro x
    rw [hcard]
    rcases x with (_ | _) | w <;> dsimp only [f, step]
    · omega
    · omega
    · have hw := hpage_lt w
      split_ifs <;> omega
  · rintro ((_ | _) | ⟨i, j⟩) ((_ | _) | ⟨i', j'⟩) hadj
    · exact False.elim (hadj rfl)
    · dsimp only [f]; exact Nat.coprime_one_left _
    · dsimp only [f]; exact Nat.coprime_one_left _
    · dsimp only [f]; exact Nat.coprime_one_right _
    · exact False.elim (hadj rfl)
    · exact hcop_true (i', j')
    · dsimp only [f]; exact Nat.coprime_one_right _
    · exact (hcop_true (i, j)).symm
    · refine coprime_odd_of_index_dist_one_or_two ?_
      dsimp only [f, step]
      rcases (cycleBookGraph_adj_inr_inr i i' j j').mp hadj with ⟨rfl, h | h⟩
      · have hidx : pageIdx (i, j) + 1 = pageIdx (i, j') := by
          dsimp only [pageIdx]
          omega
        rw [← hidx]
        split_ifs <;> omega
      · have hidx : pageIdx (i, j') + 1 = pageIdx (i, j) := by
          dsimp only [pageIdx]
          omega
        rw [← hidx]
        split_ifs <;> omega

/-- Canonical graph isomorphism between the $3$-cycle book graph `cycleBookGraph n 3` and the
triangular book graph `SimpleGraph.bookGraph n` (`Fin 2 ⊕ Fin n`). -/
def cycleBookGraphThreeIso (n : ℕ) : cycleBookGraph n 3 ≃g bookGraph n where
  toFun x := match x with
    | .inl false => .inl 0
    | .inl true => .inl 1
    | .inr (i, _) => .inr i
  invFun y :=
    match y with
    | .inl u => if u = 0 then .inl false else .inl true
    | .inr i => .inr (i, ⟨0, by decide⟩)
  left_inv x := by
    rcases x with (_ | _) | ⟨i, j⟩
    · rfl
    · rfl
    · fin_cases j
      rfl
  right_inv y := by
    rcases y with u | i
    · fin_cases u <;> rfl
    · rfl
  map_rel_iff' {x y} := by
    rcases x with (_ | _) | ⟨i, j⟩ <;> rcases y with (_ | _) | ⟨i', j'⟩
    · simp only [Equiv.coe_fn_mk, bookGraph_adj_inl, ne_eq, not_true_eq_false,
        cycleBookGraph_adj_inl_inl]
    · simp only [Equiv.coe_fn_mk, bookGraph_adj_inl, cycleBookGraph_adj_inl_inl]
      decide
    · fin_cases j'
      simp only [Equiv.coe_fn_mk, bookGraph_adj_inl_inr, cycleBookGraph_adj_false_inr,
        Fin.zero_eta, Fin.val_zero]
    · simp only [Equiv.coe_fn_mk, bookGraph_adj_inl, cycleBookGraph_adj_inl_inl]
      decide
    · simp only [Equiv.coe_fn_mk, bookGraph_adj_inl, ne_eq, not_true_eq_false,
        cycleBookGraph_adj_inl_inl]
    · fin_cases j'
      simp only [Equiv.coe_fn_mk, bookGraph_adj_inl_inr, cycleBookGraph_adj_true_inr,
        Fin.zero_eta, Fin.val_zero, zero_add]
    · fin_cases j
      simp only [Equiv.coe_fn_mk, bookGraph_adj_inr_inl, cycleBookGraph_adj_inr_false,
        Fin.zero_eta, Fin.val_zero]
    · fin_cases j
      simp only [Equiv.coe_fn_mk, bookGraph_adj_inr_inl, cycleBookGraph_adj_inr_true,
        Fin.zero_eta, Fin.val_zero, zero_add]
    · fin_cases j
      fin_cases j'
      simp only [Equiv.coe_fn_mk, bookGraph_adj_inr, cycleBookGraph_adj_inr_inr, Fin.zero_eta,
        Fin.val_zero, zero_add, one_ne_zero, or_self, and_false]

/-- Every triangular book graph `SimpleGraph.bookGraph n` admits an odd prime labeling. -/
theorem isOddPrime_bookGraph (n : ℕ) : (bookGraph n).IsOddPrime := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine isOddPrime_of_index
      (fun x ↦ match x with | .inl u => (u : ℕ) | .inr i => i.elim0) ?_ ?_ ?_
    · rintro (u | i) (v | j) h
      · exact congrArg Sum.inl (Fin.ext h)
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
    · rintro (u | i)
      · simpa [Fintype.card_sum] using u.isLt
      · exact i.elim0
    · rintro (u | i) (v | j) hadj
      · fin_cases u <;> fin_cases v
        · exact False.elim (bookGraph_adj_inl.mp hadj rfl)
        · decide
        · decide
        · exact False.elim (bookGraph_adj_inl.mp hadj rfl)
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
  · exact (cycleBookGraphThreeIso n).isOddPrime_iff.mp (isOddPrime_cycleBookGraph hn le_rfl)

/-- The literal single-page shift assignment on `cycleBookGraph n k` moving the initial odd label
at `(a, b)` to `.inl true` ($v$), shifting `(a, j)` (`b ≤ j`, `j + 1 < k - 2`) to the initial
label of `(a, j + 1)`, and placing `2 * (k - 2) * n + 3` at the end of page `a`. -/
def cycleBookSinglePageShift {n k : ℕ} (a : Fin n) (b : Fin (k - 2)) :
    CycleBookVert n k → ℕ
  | .inl false => 1
  | .inl true => 2 * ((k - 2) * (a : ℕ) + (b : ℕ) + 1) + 1
  | .inr (i, j) =>
      if i = a then
        if (j : ℕ) < (b : ℕ) then 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 1) + 1
        else if (j : ℕ) + 1 < k - 2 then 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 2) + 1
        else 2 * (k - 2) * n + 3
      else 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 1) + 1

/-- Definitional unfolding of `cycleBookSinglePageShift`. -/
theorem cycleBookSinglePageShift_def {n k : ℕ} (a : Fin n) (b : Fin (k - 2))
    (x : CycleBookVert n k) :
    cycleBookSinglePageShift a b x =
      match x with
      | .inl false => 1
      | .inl true => 2 * ((k - 2) * (a : ℕ) + (b : ℕ) + 1) + 1
      | .inr (i, j) =>
          if i = a then
            if (j : ℕ) < (b : ℕ) then 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 1) + 1
            else if (j : ℕ) + 1 < k - 2 then 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 2) + 1
            else 2 * (k - 2) * n + 3
          else 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 1) + 1 := by rfl

/-- Evaluation of `cycleBookSinglePageShift` at `.inl false`. -/
@[simp, grind =]
theorem cycleBookSinglePageShift_inl_false {n k : ℕ} (a : Fin n) (b : Fin (k - 2)) :
    cycleBookSinglePageShift a b (.inl false) = 1 := by rfl

/-- Evaluation of `cycleBookSinglePageShift` at `.inl true`. -/
@[simp, grind =]
theorem cycleBookSinglePageShift_inl_true {n k : ℕ} (a : Fin n) (b : Fin (k - 2)) :
    cycleBookSinglePageShift a b (.inl true) = 2 * ((k - 2) * (a : ℕ) + (b : ℕ) + 1) + 1 := by
  rfl

/-- Evaluation of `cycleBookSinglePageShift` on page vertices `.inr (i, j)`. -/
@[simp, grind =]
theorem cycleBookSinglePageShift_inr {n k : ℕ} (a : Fin n) (b : Fin (k - 2)) (i : Fin n)
    (j : Fin (k - 2)) :
    cycleBookSinglePageShift a b (.inr (i, j)) =
      if i = a then
        if (j : ℕ) < (b : ℕ) then 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 1) + 1
        else if (j : ℕ) + 1 < k - 2 then 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 2) + 1
        else 2 * (k - 2) * n + 3
      else 2 * ((k - 2) * (i : ℕ) + (j : ℕ) + 1) + 1 := by rfl

/-- On $B_{3, 7}$ (`n = 3 ≥ 1`, `k = 7 ≥ 3`, `17` vertices), choosing the Bertrand prime
`p = 19 ∈ (17, 34)` at `a = 1`, `b = 3` (`w_{2, 4}`) and shifting only page `a` assigns non-coprime
labels `21` and `33` (`gcd = 3`) to the adjacent vertices `(1, 3)` and `(1, 4)`. -/
theorem not_isOddPrimeLabeling_cycleBookSinglePageShift_three_seven :
    Nat.Prime
      (cycleBookSinglePageShift (n := 3) (k := 7) ⟨1, by decide⟩ ⟨3, by decide⟩ (.inl true)) ∧
    17 < cycleBookSinglePageShift (n := 3) (k := 7) ⟨1, by decide⟩ ⟨3, by decide⟩ (.inl true) ∧
    cycleBookSinglePageShift (n := 3) (k := 7) ⟨1, by decide⟩ ⟨3, by decide⟩ (.inl true) < 34 ∧
    ¬ (cycleBookGraph 3 7).IsOddPrimeLabeling
        (cycleBookSinglePageShift ⟨1, by decide⟩ ⟨3, by decide⟩) := by
  refine ⟨by decide, by decide, by decide, fun hℓ ↦ ?_⟩
  have hadj : (cycleBookGraph 3 7).Adj (.inr (⟨1, by decide⟩, ⟨3, by decide⟩))
      (.inr (⟨1, by decide⟩, ⟨4, by decide⟩)) := by
    rw [cycleBookGraph_adj_inr_inr]
    exact ⟨rfl, Or.inl rfl⟩
  have hcop := (isOddPrimeLabeling_iff.mp hℓ).2.2 hadj
  exact absurd hcop (by decide)

end CycleBookGraphs

/-! ### 2. Prism Graphs $\mathrm{GP}(n, 1)$ -/

section PrismGraphs

private lemma zmod_eq_add_one_iff {n : ℕ} (hn : 3 ≤ n) (i j : ZMod n) :
    j = i + 1 ↔ j.val = i.val + 1 ∨ (i.val + 1 = n ∧ j.val = 0) := by
  have : NeZero n := ⟨by omega⟩
  have hi := i.val_lt
  have hj := j.val_lt
  have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [← (ZMod.val_injective n).eq_iff, hcast]
  by_cases hlt : i.val + 1 < n
  · rw [ZMod.val_natCast_of_lt hlt]
    omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, ZMod.natCast_self, ZMod.val_zero]
    omega

/-- For $n \ge 3$, the prism graph `SimpleGraph.generalizedPetersenGraph n 1` is canonically
isomorphic to the Cartesian box product `SimpleGraph.cycleGraph n □ SimpleGraph.pathGraph 2`. -/
def prismGraphIsoBoxProd {n : ℕ} (hn : 3 ≤ n) :
    generalizedPetersenGraph n 1 ≃g cycleGraph n □ pathGraph 2 where
  toFun x :=
    have : NeZero n := ⟨by omega⟩
    match x with
    | .inl i => (⟨i.val, i.val_lt⟩, 0)
    | .inr i => (⟨i.val, i.val_lt⟩, 1)
  invFun y :=
    if y.2 = 0 then .inl (y.1.val : ZMod n) else .inr (y.1.val : ZMod n)
  left_inv x := by
    have : NeZero n := ⟨by omega⟩
    rcases x with i | i <;> simp
  right_inv y := by
    have : NeZero n := ⟨by omega⟩
    rcases y with ⟨u, b⟩
    fin_cases b <;> simp [ZMod.val_natCast_of_lt u.isLt]
  map_rel_iff' {x y} := by
    have : NeZero n := ⟨by omega⟩
    have hstep : ∀ (a b : ZMod n),
        (⟨a.val, a.val_lt⟩ - ⟨b.val, b.val_lt⟩ : Fin n).val = 1 ↔ a = b + 1 := by
      intro a b
      rw [zmod_eq_add_one_iff hn b a]
      have ha := a.val_lt
      have hb := b.val_lt
      by_cases hle : (⟨b.val, hb⟩ : Fin n) ≤ ⟨a.val, ha⟩
      · rw [Fin.sub_val_of_le hle]
        have hle' : b.val ≤ a.val := hle
        dsimp only
        omega
      · rw [Fin.coe_sub_iff_lt.mpr (not_le.mp hle)]
        have hlt' : a.val < b.val := not_le.mp hle
        dsimp only
        omega
    have hcyc : ∀ (i j : ZMod n),
        (cycleGraph n).Adj ⟨i.val, i.val_lt⟩ ⟨j.val, j.val_lt⟩ ↔
          i ≠ j ∧ (j = i + 1 ∨ i = j + 1) := by
      intro i j
      rw [cycleGraph_adj', hstep i j, hstep j i]
      refine ⟨?_, fun ⟨_, h⟩ ↦ h.symm⟩
      rintro (rfl | rfl)
      · exact ⟨(zmod_add_one_ne_self hn j), Or.inr rfl⟩
      · exact ⟨(zmod_add_one_ne_self hn i).symm, Or.inl rfl⟩
    rcases x with i | i <;> rcases y with j | j
    · simp only [Equiv.coe_fn_mk, boxProd_adj_left, generalizedPetersenGraph_adj_inl_inl]
      exact hcyc i j
    · simp only [Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, Fin.val_zero, Fin.val_one,
        zero_add, Nat.reduceAdd, true_or, true_and, Fin.mk.injEq,
        generalizedPetersenGraph_adj_inl_inr, (ZMod.val_injective n).eq_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h01⟩ ↦ absurd h01 (by decide)) id, Or.inr⟩
    · simp only [Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, Fin.val_zero, Fin.val_one,
        zero_add, Nat.reduceAdd, or_true, true_and, Fin.mk.injEq,
        generalizedPetersenGraph_adj_inr_inl, (ZMod.val_injective n).eq_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h10⟩ ↦ absurd h10 (by decide)) id, Or.inr⟩
    · simp only [Equiv.coe_fn_mk, boxProd_adj_left, generalizedPetersenGraph_adj_inr_inr,
        Nat.cast_one]
      exact hcyc i j

private def prismIndex {n : ℕ} (x : ZMod n ⊕ ZMod n) : ℕ :=
  match x with
  | .inl u => if n % 3 = 1 ∧ u.val = 0 then 1 else 2 * u.val
  | .inr u => if n % 3 = 1 ∧ u.val = 0 then 0 else 2 * u.val + 1

private lemma prism_outer_step_coprime {n : ℕ} (hn : 3 ≤ n) (i j : ZMod n) (hij : j = i + 1) :
    Nat.Coprime (2 * prismIndex (.inl i) + 1) (2 * prismIndex (.inl j) + 1) := by
  rcases (zmod_eq_add_one_iff hn i j).mp hij with hstep | ⟨hin, hj0⟩
  · dsimp only [prismIndex]
    by_cases h1 : n % 3 = 1 ∧ i.val = 0
    · rcases h1 with ⟨hn1, hi0⟩
      have hj1 : j.val = 1 := by omega
      simp only [hn1, hi0, and_self, ↓reduceIte, hj1, one_ne_zero, and_false]
      decide
    · have hj_ne : ¬ (n % 3 = 1 ∧ j.val = 0) := by omega
      simp only [h1, hj_ne, ↓reduceIte]
      exact coprime_odd_of_index_dist_one_or_two (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp only [prismIndex]
    have hi_ne : i.val ≠ 0 := by omega
    by_cases hn1 : n % 3 = 1
    · simp only [hn1, hi_ne, hj0, and_false, and_self, ↓reduceIte]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
    · simp only [hn1, false_and, ↓reduceIte, hj0, mul_zero, zero_add]
      exact Nat.coprime_one_right _

private lemma prism_inner_step_coprime {n : ℕ} (hn : 3 ≤ n) (i j : ZMod n) (hij : j = i + 1) :
    Nat.Coprime (2 * prismIndex (.inr i) + 1) (2 * prismIndex (.inr j) + 1) := by
  rcases (zmod_eq_add_one_iff hn i j).mp hij with hstep | ⟨hin, hj0⟩
  · dsimp only [prismIndex]
    by_cases h1 : n % 3 = 1 ∧ i.val = 0
    · simp only [h1, mul_zero, zero_add]
      exact Nat.coprime_one_left _
    · have hj_ne : ¬ (n % 3 = 1 ∧ j.val = 0) := by omega
      simp only [h1, hj_ne, ↓reduceIte]
      exact coprime_odd_of_index_dist_one_or_two (Or.inr (Or.inr (Or.inl (by omega))))
  · dsimp only [prismIndex]
    have hi_ne : i.val ≠ 0 := by omega
    by_cases hn1 : n % 3 = 1
    · simp only [hn1, hi_ne, hj0, and_false, and_self, ↓reduceIte, mul_zero, zero_add]
      exact Nat.coprime_one_right _
    · simp only [hn1, false_and, ↓reduceIte, hj0, mul_zero, zero_add]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm

/-- Every prism graph `SimpleGraph.generalizedPetersenGraph n 1` with $n \ge 3$ admits an odd
prime labeling. -/
theorem isOddPrime_generalizedPetersenGraph_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (generalizedPetersenGraph n 1).IsOddPrime := by
  have hdiv : ∀ x : ZMod n ⊕ ZMod n, (x.elim ZMod.val ZMod.val) = prismIndex x / 2 := by
    rintro (i | i) <;> dsimp only [prismIndex, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> omega
  have hcard : Fintype.card (ZMod n ⊕ ZMod n) = 2 * n := by
    rw [Fintype.card_sum, ZMod.card, two_mul]
  refine isOddPrime_of_index prismIndex ?_ ?_ ?_
  · rintro (i | i) (j | j) h
    · have h1 := hdiv (.inl i)
      have h2 := hdiv (.inl j)
      dsimp only [Sum.elim_inl] at h1 h2
      exact congrArg Sum.inl (ZMod.val_injective n (by omega))
    · exfalso
      have h1 := hdiv (.inl i)
      have h2 := hdiv (.inr j)
      dsimp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      have hval : i.val = j.val := by omega
      dsimp only [prismIndex] at h
      rw [hval] at h
      split_ifs at h
      omega
    · exfalso
      have h1 := hdiv (.inr i)
      have h2 := hdiv (.inl j)
      dsimp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      have hval : i.val = j.val := by omega
      dsimp only [prismIndex] at h
      rw [hval] at h
      split_ifs at h
      omega
    · have h1 := hdiv (.inr i)
      have h2 := hdiv (.inr j)
      dsimp only [Sum.elim_inr] at h1 h2
      exact congrArg Sum.inr (ZMod.val_injective n (by omega))
  · rintro (i | i) <;> rw [hcard] <;> dsimp only [prismIndex]
    · have hi := i.val_lt; split_ifs <;> omega
    · have hi := i.val_lt; split_ifs <;> omega
  · rintro (i | i) (j | j) hadj
    · rcases (generalizedPetersenGraph_adj_inl_inl i j).mp hadj with ⟨_, hij | hji⟩
      · exact prism_outer_step_coprime hn i j hij
      · exact (prism_outer_step_coprime hn j i hji).symm
    · have hij : i = j := (generalizedPetersenGraph_adj_inl_inr i j).mp hadj
      subst hij
      dsimp only [prismIndex]
      split_ifs
      · decide
      · exact coprime_odd_of_index_dist_one_or_two (Or.inl (by omega))
    · have hij : i = j := (generalizedPetersenGraph_adj_inr_inl i j).mp hadj
      subst hij
      dsimp only [prismIndex]
      split_ifs
      · decide
      · exact coprime_odd_of_index_dist_one_or_two (Or.inr (Or.inl (by omega)))
    · rw [generalizedPetersenGraph_adj_inr_inr, Nat.cast_one] at hadj
      rcases hadj with ⟨_, hij | hji⟩
      · exact prism_inner_step_coprime hn i j hij
      · exact (prism_inner_step_coprime hn j i hji).symm

/-- Bridge to the canonical open conjecture `SimpleGraph.GeneralizedPetersenOddPrimeConjecture`:
every $k = 1$ specialization (covering all `3 ≤ n`, where `2 * 1 < n`) is unconditionally true. -/
theorem generalizedPetersenOddPrimeConjecture_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (generalizedPetersenGraph n 1).IsOddPrime :=
  isOddPrime_generalizedPetersenGraph_one hn

end PrismGraphs

end Papers.arxiv_2208_08488
