module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Young's Lattice $L(m, n)$, Rank Function, Gap Tuples, and Multivariate Generating Series

This module defines the finite graded poset $L(m, n)$ of weakly increasing integer $m$-tuples
$0 \le a_0 \le a_1 \le \cdots \le a_{m-1} \le n$ under the coordinatewise partial order,
together with:

1. **Poset and rank structure**: `YoungLattice m n`, coordinatewise `PartialOrder`, `Fintype`,
   `DecidableEq`, `OrderBot`, `OrderTop`, `Lattice`, and the coordinate-sum rank function
   `YoungLattice.rank` with top rank `m * n`.
2. **Young diagram correspondence**: `YoungLattice.toYoungDiagram` and the order isomorphism
   `YoungLattice.orderIsoYoungDiagram` identifying `YoungLattice m n` with Young diagrams fitting
   inside an `m × n` bounding box, preserving cardinality (`card_toYoungDiagram`).
3. **Consecutive-difference (gap) bijection**: `YoungLattice.gapTuple` and
   `YoungLattice.equivGapTuple`, mapping `a : YoungLattice m n` bijectively to `(m + 1)`-tuples
   `d : Fin (m + 1) → ℕ` summing to `n`, corresponding to the exponents
   $(n - a_{m-1}, a_{m-1} - a_{m-2}, \dots, a_1 - a_0, a_0)$ of Section 4.
4. **Weight monomials and multivariate generating series**: `YoungLattice.weight` in
   `MvPolynomial (Fin (m + 1)) ℤ` and `YoungLattice.generatingSeries` in
   `MvPowerSeries (Fin (m + 1)) ℤ`, proving `generatingSeries_mul_prod_one_sub_eq_one`
   and `generatingSeries_eq_of_bij` for any family partitioning `YoungLattice m n` across `n : ℕ`.

## Main declarations

- `Papers.arxiv_2212_02700.YoungLattice`, `Papers.arxiv_2212_02700.YoungLattice.rank`,
  `Papers.arxiv_2212_02700.YoungLattice.rank_strictMono`.
- `Papers.arxiv_2212_02700.YoungLattice.toYoungDiagram`,
  `Papers.arxiv_2212_02700.YoungLattice.orderIsoYoungDiagram`.
- `Papers.arxiv_2212_02700.YoungLattice.gapTuple`,
  `Papers.arxiv_2212_02700.YoungLattice.equivGapTuple`.
- `Papers.arxiv_2212_02700.YoungLattice.weight`,
  `Papers.arxiv_2212_02700.YoungLattice.generatingSeries`,
  `Papers.arxiv_2212_02700.YoungLattice.generatingSeries_mul_prod_one_sub_eq_one`,
  `Papers.arxiv_2212_02700.YoungLattice.generatingSeries_eq_of_bij`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Sections 1 and 4):

- Section 1 (definition of $L(m, n)$ and `rank`): `YoungLattice`, `YoungLattice.rank`.
- Section 4 (weight $w(\vec{a})$ and multivariate generating function $F(x_0, \dots, x_m)$):
  `YoungLattice.gapTuple`, `YoungLattice.weight`, `YoungLattice.generatingSeries`,
  `YoungLattice.generatingSeries_mul_prod_one_sub_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2212_02700

/-! ### Young's lattice $L(m, n)$ -/

/-- Young's lattice $L(m, n)$: the poset of weakly increasing $m$-tuples
`0 ≤ a 0 ≤ a 1 ≤ ⋯ ≤ a (m - 1) ≤ n` under the coordinatewise partial order. -/
@[ext]
structure YoungLattice (m n : ℕ) where
  /-- The underlying `m`-tuple of natural numbers. -/
  val : Fin m → ℕ
  /-- Monotonicity `a 0 ≤ a 1 ≤ ⋯ ≤ a (m - 1)`. -/
  monotone : Monotone val
  /-- Upper bound `a i ≤ n` for every coordinate `i`. -/
  le_top : ∀ i : Fin m, val i ≤ n

namespace YoungLattice

section Poset

variable {m n : ℕ}

instance : PartialOrder (YoungLattice m n) where
  le a b := ∀ i : Fin m, a.val i ≤ b.val i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hab hbc i := le_trans (hab i) (hbc i)
  le_antisymm _ _ hab hba := YoungLattice.ext (funext fun i ↦ le_antisymm (hab i) (hba i))

/-- Characterization of `≤` on `YoungLattice m n`. -/
@[simp, grind =]
theorem le_iff {a b : YoungLattice m n} : a ≤ b ↔ ∀ i : Fin m, a.val i ≤ b.val i :=
  Iff.rfl

/-- Characterization of `<` on `YoungLattice m n`. -/
theorem lt_iff {a b : YoungLattice m n} :
    a < b ↔ (∀ i : Fin m, a.val i ≤ b.val i) ∧ ∃ i : Fin m, a.val i < b.val i := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩, fun ⟨hle, i, hi⟩ ↦ ⟨hle, fun h ↦ ?_⟩⟩
  · by_contra hall
    push Not at hall
    exact hne (YoungLattice.ext (funext fun i ↦ le_antisymm (hle i) (hall i)))
  · rw [h] at hi
    exact Nat.lt_irrefl _ hi

instance : DecidableEq (YoungLattice m n) := fun a b ↦
  decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ YoungLattice.ext h, fun h ↦ congrArg YoungLattice.val h⟩

instance : Fintype (YoungLattice m n) :=
  Fintype.ofEquiv
    { f : Fin m → Fin (n + 1) // Monotone f }
    { toFun := fun f ↦
        { val := fun i ↦ (f.1 i).val
          monotone := fun _ _ hij ↦ f.2 hij
          le_top := fun i ↦ Nat.le_of_lt_succ (f.1 i).isLt }
      invFun := fun a ↦
        ⟨fun i ↦ ⟨a.val i, Nat.lt_succ_of_le (a.le_top i)⟩, fun _ _ hij ↦ a.monotone hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : OrderBot (YoungLattice m n) where
  bot :=
    { val := fun _ ↦ 0
      monotone := fun _ _ _ ↦ le_rfl
      le_top := fun _ ↦ Nat.zero_le n }
  bot_le _ _ := Nat.zero_le _

instance : OrderTop (YoungLattice m n) where
  top :=
    { val := fun _ ↦ n
      monotone := fun _ _ _ ↦ le_rfl
      le_top := fun _ ↦ le_rfl }
  le_top a i := a.le_top i

instance : Lattice (YoungLattice m n) where
  sup a b :=
    { val := fun i ↦ max (a.val i) (b.val i)
      monotone := fun _ _ hij ↦ max_le_max (a.monotone hij) (b.monotone hij)
      le_top := fun i ↦ max_le (a.le_top i) (b.le_top i) }
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ hac hbc i := max_le (hac i) (hbc i)
  inf a b :=
    { val := fun i ↦ min (a.val i) (b.val i)
      monotone := fun _ _ hij ↦ min_le_min (a.monotone hij) (b.monotone hij)
      le_top := fun i ↦ le_trans (min_le_left _ _) (a.le_top i) }
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ hab hac i := le_min (hab i) (hac i)

@[simp]
theorem bot_val (i : Fin m) : (⊥ : YoungLattice m n).val i = 0 :=
  rfl

@[simp]
theorem top_val (i : Fin m) : (⊤ : YoungLattice m n).val i = n :=
  rfl

/-- The rank of `a : YoungLattice m n` is the coordinate sum `∑ i : Fin m, a.val i`. -/
def rank (a : YoungLattice m n) : ℕ :=
  ∑ i : Fin m, a.val i

/-- Definitional unfolding of `YoungLattice.rank`. -/
theorem rank_def (a : YoungLattice m n) : rank a = ∑ i : Fin m, a.val i :=
  rfl

/-- Every element of `YoungLattice m n` has rank at most `m * n`. -/
theorem rank_le (a : YoungLattice m n) : rank a ≤ m * n := by
  calc
    rank a = ∑ i : Fin m, a.val i := rfl
    _ ≤ ∑ _i : Fin m, n := Finset.sum_le_sum fun i _ ↦ a.le_top i
    _ = m * n := by simp

/-- `YoungLattice.rank` is monotone with respect to the partial order on `YoungLattice m n`. -/
theorem rank_mono {a b : YoungLattice m n} (hab : a ≤ b) : rank a ≤ rank b :=
  Finset.sum_le_sum fun i _ ↦ hab i

/-- `YoungLattice.rank` is strictly monotone on `YoungLattice m n`. -/
theorem rank_strictMono {a b : YoungLattice m n} (hab : a < b) : rank a < rank b := by
  rcases lt_iff.mp hab with ⟨hle, i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

@[simp]
theorem rank_bot : rank (⊥ : YoungLattice m n) = 0 := by
  simp [rank_def]

@[simp]
theorem rank_top : rank (⊤ : YoungLattice m n) = m * n := by
  simp [rank_def]

end Poset

/-! ### Order isomorphism with bounded Young diagrams -/

section YoungDiagramIso

variable {m n : ℕ}

/-- The `YoungDiagram` associated to `a : YoungLattice m n`, whose `r`-th row (`0 ≤ r < m`)
has length `a.val (m - 1 - r) ≤ n`. -/
def toYoungDiagram (a : YoungLattice m n) : YoungDiagram where
  cells :=
    (Finset.univ.filter fun p : Fin m × Fin n ↦
      p.2.val < a.val ⟨m - 1 - p.1.val, by omega⟩).image
      fun p ↦ (p.1.val, p.2.val)
  isLowerSet := by
    intro c₂ c₁ hle hc₂
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists] at hc₂ ⊢
    rcases hc₂ with ⟨i, j, hlt, heq⟩
    cases heq
    have hc₁_1 : c₁.1 < m := lt_of_le_of_lt hle.1 i.isLt
    have hc₁_2 : c₁.2 < n := lt_of_le_of_lt hle.2 j.isLt
    refine ⟨⟨c₁.1, hc₁_1⟩, ⟨c₁.2, hc₁_2⟩,
      lt_of_lt_of_le (lt_of_le_of_lt hle.2 hlt) (a.monotone ?_), rfl⟩
    change m - 1 - i.val ≤ m - 1 - c₁.1
    have hi : c₁.1 ≤ i.val := hle.1
    omega

@[simp]
theorem mem_toYoungDiagram_iff {a : YoungLattice m n} {c : ℕ × ℕ} :
    c ∈ toYoungDiagram a ↔
      ∃ (hm : c.1 < m), c.2 < n ∧ c.2 < a.val ⟨m - 1 - c.1, by omega⟩ := by
  change c ∈ (toYoungDiagram a).cells ↔ _
  simp only [toYoungDiagram, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hlt, heq⟩
    cases heq
    exact ⟨i.isLt, j.isLt, hlt⟩
  · rintro ⟨hm, hn, hlt⟩
    exact ⟨⟨c.1, hm⟩, ⟨c.2, hn⟩, hlt, rfl⟩

/-- Every cell of `toYoungDiagram a` lies in `Finset.range m ×ˢ Finset.range n`. -/
theorem toYoungDiagram_bounds (a : YoungLattice m n) :
    ∀ c ∈ toYoungDiagram a, c.1 < m ∧ c.2 < n := by
  intro c hc
  rcases mem_toYoungDiagram_iff.mp hc with ⟨hm, hn, _⟩
  exact ⟨hm, hn⟩

/-- The number of cells of `toYoungDiagram a` equals `YoungLattice.rank a`. -/
@[simp]
theorem card_toYoungDiagram (a : YoungLattice m n) :
    (toYoungDiagram a).card = rank a := by
  change (toYoungDiagram a).cells.card = ∑ i : Fin m, a.val i
  have hinj : Set.InjOn (fun p : Fin m × Fin n ↦ (p.1.val, p.2.val))
      (Finset.univ.filter fun p : Fin m × Fin n ↦ p.2.val < a.val ⟨m - 1 - p.1.val, by omega⟩) := by
    intro p₁ _ p₂ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  dsimp only [toYoungDiagram]
  rw [Finset.card_image_of_injOn hinj]
  have hfiber :
      #(Finset.univ.filter fun p : Fin m × Fin n ↦ p.2.val < a.val ⟨m - 1 - p.1.val, by omega⟩) =
        ∑ i : Fin m,
          #(Finset.univ.filter fun j : Fin n ↦ j.val < a.val ⟨m - 1 - i.val, by omega⟩) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  rw [hfiber]
  have hrow : ∀ i : Fin m,
      #(Finset.univ.filter fun j : Fin n ↦ j.val < a.val ⟨m - 1 - i.val, by omega⟩) =
        a.val ⟨m - 1 - i.val, by omega⟩ := by
    intro i
    let k := a.val ⟨m - 1 - i.val, by omega⟩
    have hk : k ≤ n := a.le_top _
    have hbij : #(Finset.univ.filter fun j : Fin n ↦ j.val < k) = #(Finset.range k) := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro x hx
        rw [Finset.mem_range] at hx
        exact ⟨⟨x, lt_of_lt_of_le hx hk⟩, by simp [hx], rfl⟩
    rw [hbij, Finset.card_range]
  simp_rw [hrow]
  let rev : Fin m ≃ Fin m :=
    { toFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
      invFun := fun i ↦ ⟨m - 1 - i.val, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  exact Fintype.sum_equiv rev (fun i ↦ a.val (rev i)) a.val fun _ ↦ rfl

/-- Construct `YoungLattice m n` from a bounded `YoungDiagram` inside `m × n`. -/
def ofBoundedYoungDiagram (m n : ℕ)
    (μ : { μ : YoungDiagram // ∀ c ∈ μ, c.1 < m ∧ c.2 < n }) : YoungLattice m n where
  val i := #(Finset.univ.filter fun j : Fin n ↦ (m - 1 - i.val, j.val) ∈ μ.1)
  monotone i₁ i₂ hij := by
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hij' : i₁.val ≤ i₂.val := hij
    exact μ.1.up_left_mem (by omega) le_rfl hj
  le_top i := by
    calc
      #(Finset.univ.filter fun j : Fin n ↦ (m - 1 - i.val, j.val) ∈ μ.1)
        ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n

/-- Order isomorphism between `YoungLattice m n` and the subposet of `YoungDiagram`s whose cells
have row index `< m` and column index `< n`. -/
def orderIsoYoungDiagram (m n : ℕ) :
    YoungLattice m n ≃o { μ : YoungDiagram // ∀ c ∈ μ, c.1 < m ∧ c.2 < n } where
  toFun a := ⟨toYoungDiagram a, toYoungDiagram_bounds a⟩
  invFun := ofBoundedYoungDiagram m n
  left_inv a := by
    ext i
    simp only [ofBoundedYoungDiagram, mem_toYoungDiagram_iff]
    have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i :=
      Fin.ext (by dsimp only; omega)
    have hfilter :
        (Finset.univ.filter fun j : Fin n ↦
          ∃ (hm : m - 1 - i.val < m), j.val < n ∧
            j.val < a.val ⟨m - 1 - (m - 1 - i.val), by omega⟩) =
          Finset.univ.filter fun j : Fin n ↦ j.val < a.val i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨by omega, j.isLt, h⟩⟩
    rw [hfilter]
    have hbij : #(Finset.univ.filter fun j : Fin n ↦ j.val < a.val i) =
        #(Finset.range (a.val i)) := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro x hx
        rw [Finset.mem_range] at hx
        exact ⟨⟨x, lt_of_lt_of_le hx (a.le_top i)⟩, by simp [hx], rfl⟩
    rw [hbij, Finset.card_range]
  right_inv μ := by
    apply Subtype.ext
    ext c
    change c ∈ toYoungDiagram (ofBoundedYoungDiagram m n μ) ↔ c ∈ μ.1
    rw [mem_toYoungDiagram_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hm, hn, hlt⟩
      simp only [ofBoundedYoungDiagram] at hlt
      have hidx : m - 1 - (m - 1 - c.1) = c.1 := by omega
      by_contra hnot
      have hsub :
          (Finset.univ.filter fun j : Fin n ↦ (m - 1 - (m - 1 - c.1), j.val) ∈ μ.1) ⊆
            Finset.univ.filter fun j : Fin n ↦ j.val < c.2 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx] at hj ⊢
        by_contra hge
        exact hnot (μ.1.up_left_mem le_rfl (by omega) hj)
      have hcard := Finset.card_le_card hsub
      have hrange : #(Finset.univ.filter fun j : Fin n ↦ j.val < c.2) ≤ c.2 := by
        calc
          #(Finset.univ.filter fun j : Fin n ↦ j.val < c.2)
            ≤ #(Finset.range c.2) := by
              refine Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val) ?_ ?_
              · intro j hj
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_range.mpr hj
              · intro j₁ _ j₂ _ h
                exact Fin.ext h
          _ = c.2 := Finset.card_range c.2
      omega
    · intro hc
      rcases μ.2 c hc with ⟨hm, hn⟩
      refine ⟨hm, hn, ?_⟩
      simp only [ofBoundedYoungDiagram]
      have hidx : m - 1 - (m - 1 - c.1) = c.1 := by omega
      have hsub :
          Finset.univ.filter (fun j : Fin n ↦ j.val ≤ c.2) ⊆
            Finset.univ.filter fun j : Fin n ↦ (m - 1 - (m - 1 - c.1), j.val) ∈ μ.1 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx] at hj ⊢
        exact μ.1.up_left_mem le_rfl hj hc
      have hcard := Finset.card_le_card hsub
      have hbij : #(Finset.univ.filter fun j : Fin n ↦ j.val ≤ c.2) =
          #(Finset.range (c.2 + 1)) := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro x hx
          rw [Finset.mem_range] at hx
          exact ⟨⟨x, by omega⟩, by simp [Nat.lt_succ_iff.mp hx], rfl⟩
      rw [hbij, Finset.card_range] at hcard
      omega
  map_rel_iff' {a b} := by
    change (toYoungDiagram a).cells ⊆ (toYoungDiagram b).cells ↔ ∀ i : Fin m, a.val i ≤ b.val i
    refine ⟨fun hsub i ↦ ?_, fun hle c hc ↦ ?_⟩
    · by_contra hgt
      have hlt : b.val i < a.val i := by omega
      let c : ℕ × ℕ := (m - 1 - i.val, b.val i)
      have hca : c ∈ toYoungDiagram a := by
        rw [mem_toYoungDiagram_iff]
        have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i :=
          Fin.ext (by dsimp only; omega)
        exact ⟨by dsimp only [c]; omega, lt_of_lt_of_le hlt (a.le_top i),
          by simpa [c, hidx] using hlt⟩
      have hcb := mem_toYoungDiagram_iff.mp (hsub hca)
      rcases hcb with ⟨_, _, hltb⟩
      dsimp only [c] at hltb
      have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hltb
      exact Nat.lt_irrefl _ hltb
    · rw [YoungDiagram.mem_cells, mem_toYoungDiagram_iff] at hc ⊢
      rcases hc with ⟨hm, hn, hlt⟩
      exact ⟨hm, hn, lt_of_lt_of_le hlt (hle _)⟩

end YoungDiagramIso

/-! ### Consecutive-difference (gap) bijection -/

section GapTuple

variable {m n : ℕ}

/-- Extended coordinate sequence `0 = a_{-1} ≤ a_0 ≤ ⋯ ≤ a_{m-1} ≤ a_m = n`
of `a : YoungLattice m n`. -/
def extVal (a : YoungLattice m n) (j : ℕ) : ℕ :=
  if hj0 : j = 0 then 0
  else if hjm : j ≤ m then
    a.val ⟨j - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos) hjm⟩
  else n

private lemma extVal_zero (a : YoungLattice m n) : extVal a 0 = 0 :=
  dite_eq_left rfl

private lemma extVal_succ_of_lt (a : YoungLattice m n) {i : ℕ} (hi : i < m) :
    extVal a (i + 1) = a.val ⟨i, hi⟩ := by
  rw [extVal, dite_eq_right (fun h ↦ absurd h (by omega)), dite_eq_left (by omega)]
  rfl

private lemma extVal_top (a : YoungLattice m n) : extVal a (m + 1) = n := by
  rw [extVal, dite_eq_right (fun h ↦ absurd h (by omega)),
    dite_eq_right (fun h ↦ absurd h (by omega))]

private lemma extVal_mono (a : YoungLattice m n) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    extVal a j₁ ≤ extVal a j₂ := by
  unfold extVal
  split_ifs with h1 h2 h3 h4 h5
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact a.monotone (by change j₁ - 1 ≤ j₂ - 1; omega)
  · exact a.le_top _
  · omega
  · omega
  · exact le_rfl

/-- The `(m + 1)`-tuple of consecutive differences
`(n - a_{m-1}, a_{m-1} - a_{m-2}, ..., a_1 - a_0, a_0)` associated to `a : YoungLattice m n`. -/
def gapTuple (a : YoungLattice m n) (c : Fin (m + 1)) : ℕ :=
  extVal a (m + 1 - c.val) - extVal a (m - c.val)

/-- Definitional unfolding of `YoungLattice.gapTuple`. -/
theorem gapTuple_def (a : YoungLattice m n) (c : Fin (m + 1)) :
    gapTuple a c = extVal a (m + 1 - c.val) - extVal a (m - c.val) :=
  rfl

/-- The sum of the consecutive differences `gapTuple a c` over `c : Fin (m + 1)` equals `n`. -/
@[simp]
theorem sum_gapTuple (a : YoungLattice m n) : ∑ c : Fin (m + 1), gapTuple a c = n := by
  let rev : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun c ↦ ⟨m - c.val, by omega⟩
      invFun := fun k ↦ ⟨m - k.val, by omega⟩
      left_inv := fun c ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  have hrev :
      ∑ c : Fin (m + 1), gapTuple a c =
        ∑ k ∈ Finset.range (m + 1), (extVal a (k + 1) - extVal a k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv rev (fun c ↦ gapTuple a c)
      (fun k ↦ extVal a (k.val + 1) - extVal a k.val) fun c ↦ ?_
    simp only [gapTuple_def, rev, Equiv.coe_fn_mk]
    have h1 : m + 1 - c.val = m - c.val + 1 := by omega
    rw [h1]
  rw [hrev]
  have htel : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (extVal a (k + 1) - extVal a k) = extVal a M := by
    intro M
    induction M with
    | zero => simp [extVal_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hle : extVal a M ≤ extVal a (M + 1) := extVal_mono a (Nat.le_succ M)
      omega
  rw [htel (m + 1), extVal_top]

/-- Inverse construction building `YoungLattice m n` from any `d : Fin (m + 1) → ℕ` summing to `n`
via suffix sums `a_i = ∑_{c ≥ m - i} d_c`. -/
def ofGapTuple (d : Fin (m + 1) → ℕ) (hd : ∑ c : Fin (m + 1), d c = n) : YoungLattice m n where
  val i := ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ m - i.val ≤ c.val), d c
  monotone i₁ i₂ hij := by
    refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have : i₁.val ≤ i₂.val := hij
    omega
  le_top i := by
    calc
      ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ m - i.val ≤ c.val), d c
        ≤ ∑ c : Fin (m + 1), d c := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n := hd

private lemma sum_suffix_gapTuple (a : YoungLattice m n) (k : ℕ) (hk : k ≤ m + 1) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ m + 1 - k ≤ c.val), gapTuple a c =
      extVal a k := by
  induction k with
  | zero =>
    have hempty :
        (Finset.univ.filter fun c : Fin (m + 1) ↦ m + 1 - 0 ≤ c.val) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty, extVal_zero]
  | succ k ih =>
    let c₀ : Fin (m + 1) := ⟨m - k, by omega⟩
    have hsplit :
        (Finset.univ.filter fun c : Fin (m + 1) ↦ m + 1 - (k + 1) ≤ c.val) =
          insert c₀ (Finset.univ.filter fun c : Fin (m + 1) ↦ m + 1 - k ≤ c.val) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c₀]
      omega
    have hnotmem :
        c₀ ∉ Finset.univ.filter (fun c : Fin (m + 1) ↦ m + 1 - k ≤ c.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₀]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih (by omega), gapTuple_def]
    simp only [c₀]
    have h1 : m + 1 - (m - k) = k + 1 := by omega
    have h2 : m - (m - k) = k := by omega
    rw [h1, h2]
    have hle : extVal a k ≤ extVal a (k + 1) := extVal_mono a (Nat.le_succ k)
    omega

private lemma extVal_ofGapTuple (f : Fin (m + 1) → ℕ) (hf : ∑ c : Fin (m + 1), f c = n)
    (k : ℕ) (hk : k ≤ m + 1) :
    extVal (ofGapTuple f hf) k =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ m + 1 - k ≤ c.val), f c := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [extVal_zero]
    have hempty : (Finset.univ.filter fun c : Fin (m + 1) ↦ m + 1 - 0 ≤ c.val) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
  · by_cases hkm : k ≤ m
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      rw [extVal_succ_of_lt _ (by omega)]
      simp only [ofGapTuple]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · have htop : k = m + 1 := by omega
      subst htop
      rw [extVal_top]
      have huniv :
          (Finset.univ.filter fun c : Fin (m + 1) ↦ m + 1 - (m + 1) ≤ c.val) = Finset.univ := by
        ext c
        simp
      rw [huniv, hf]

/-- Explicit bijection between `YoungLattice m n` and `{ d : Fin (m + 1) → ℕ // ∑ c, d c = n }`. -/
def equivGapTuple (m n : ℕ) :
    YoungLattice m n ≃ { d : Fin (m + 1) → ℕ // ∑ c : Fin (m + 1), d c = n } where
  toFun a := ⟨gapTuple a, sum_gapTuple a⟩
  invFun d := ofGapTuple d.1 d.2
  left_inv a := by
    ext i
    simp only [ofGapTuple]
    have h1 : m - i.val = m + 1 - (i.val + 1) := by omega
    simp_rw [h1]
    rw [sum_suffix_gapTuple a (i.val + 1) (by omega), extVal_succ_of_lt a i.isLt]
  right_inv d := by
    ext c
    rcases d with ⟨f, hf⟩
    dsimp only
    rw [gapTuple_def, extVal_ofGapTuple f hf (m + 1 - c.val) (by omega),
      extVal_ofGapTuple f hf (m - c.val) (by omega)]
    have h1 : m + 1 - (m + 1 - c.val) = c.val := by omega
    have h2 : m + 1 - (m - c.val) = c.val + 1 := by omega
    simp_rw [h1, h2]
    have hsplit :
        (Finset.univ.filter fun x : Fin (m + 1) ↦ c.val ≤ x.val) =
          insert c (Finset.univ.filter fun x : Fin (m + 1) ↦ c.val + 1 ≤ x.val) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : c ∉ Finset.univ.filter (fun x : Fin (m + 1) ↦ c.val + 1 ≤ x.val) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem]
    omega

@[simp]
theorem equivGapTuple_apply_coe (a : YoungLattice m n) :
    (equivGapTuple m n a : Fin (m + 1) → ℕ) = gapTuple a :=
  rfl

@[simp]
theorem gapTuple_equivGapTuple_symm (d : { d : Fin (m + 1) → ℕ // ∑ c : Fin (m + 1), d c = n }) :
    gapTuple ((equivGapTuple m n).symm d) = d.1 :=
  congrArg Subtype.val ((equivGapTuple m n).apply_symm_apply d)

/-- Explicit formulas for `gapTuple a` when `m = 5`:
`(n - a_4, a_4 - a_3, a_3 - a_2, a_2 - a_1, a_1 - a_0, a_0)`. -/
theorem gapTuple_five_eq (a : YoungLattice 5 n) :
    gapTuple a 0 = n - a.val 4 ∧
      gapTuple a 1 = a.val 4 - a.val 3 ∧
      gapTuple a 2 = a.val 3 - a.val 2 ∧
      gapTuple a 3 = a.val 2 - a.val 1 ∧
      gapTuple a 4 = a.val 1 - a.val 0 ∧
      gapTuple a 5 = a.val 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change extVal a 6 - extVal a 5 = n - a.val 4
    rw [extVal_top, extVal_succ_of_lt a (by omega)]
    rfl
  · change extVal a 5 - extVal a 4 = a.val 4 - a.val 3
    rw [extVal_succ_of_lt a (by omega), extVal_succ_of_lt a (by omega)]
    rfl
  · change extVal a 4 - extVal a 3 = a.val 3 - a.val 2
    rw [extVal_succ_of_lt a (by omega), extVal_succ_of_lt a (by omega)]
    rfl
  · change extVal a 3 - extVal a 2 = a.val 2 - a.val 1
    rw [extVal_succ_of_lt a (by omega), extVal_succ_of_lt a (by omega)]
    rfl
  · change extVal a 2 - extVal a 1 = a.val 1 - a.val 0
    rw [extVal_succ_of_lt a (by omega), extVal_succ_of_lt a (by omega)]
    rfl
  · change extVal a 1 - extVal a 0 = a.val 0
    rw [extVal_succ_of_lt a (by omega), extVal_zero]
    rfl

end GapTuple

/-! ### Weight monomials and multivariate generating series -/

section GeneratingSeries

/-- The multivariate weight monomial
`w(a) = X_0^{n - a_{m-1}} X_1^{a_{m-1} - a_{m-2}} ⋯ X_{m-1}^{a_1 - a_0} X_m^{a_0}`
in `MvPolynomial (Fin (m + 1)) ℤ`. -/
noncomputable def weight {m n : ℕ} (a : YoungLattice m n) : MvPolynomial (Fin (m + 1)) ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (gapTuple a)) 1

/-- Definitional unfolding of `YoungLattice.weight`. -/
theorem weight_def {m n : ℕ} (a : YoungLattice m n) :
    weight a = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (gapTuple a)) 1 :=
  rfl

/-- Product-of-powers expression `∏ c, X_c ^ gapTuple a c` for `YoungLattice.weight a`. -/
theorem weight_eq_prod {m n : ℕ} (a : YoungLattice m n) :
    weight a =
      ∏ c : Fin (m + 1), (MvPolynomial.X c : MvPolynomial (Fin (m + 1)) ℤ) ^ gapTuple a c := by
  rw [weight_def, MvPolynomial.monomial_eq, map_one, one_mul]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

/-- Coefficient of `e` in `(weight a).toMvPowerSeries`. -/
theorem coeff_weight_toMvPowerSeries {m n : ℕ} (a : YoungLattice m n)
    (e : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (weight a).toMvPowerSeries =
      if gapTuple a = (e : Fin (m + 1) → ℕ) then 1 else 0 := by
  rw [weight_def, MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial]
  have heq : (e = Finsupp.equivFunOnFinite.symm (gapTuple a)) ↔
      gapTuple a = (e : Fin (m + 1) → ℕ) := by
    constructor
    · intro h
      subst h
      rfl
    · intro h
      ext c
      exact (congrFun h c).symm
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h3) h1
  · rfl

/-- The ordinary multivariate generating function
`F(x_0, ..., x_m) = ∑_{n=0}^∞ ∑_{a ∈ L(m, n)} w(a)` in `MvPowerSeries (Fin (m + 1)) ℤ`. -/
noncomputable def generatingSeries (m : ℕ) : MvPowerSeries (Fin (m + 1)) ℤ :=
  fun e ↦ MvPowerSeries.coeff e
    (∑ a : YoungLattice m (∑ c, e c), (weight a).toMvPowerSeries)

/-- Every monomial `X^e` appears with coefficient `1` in `generatingSeries m`. -/
@[simp]
theorem coeff_generatingSeries (m : ℕ) (e : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (generatingSeries m) = 1 := by
  change MvPowerSeries.coeff e
    (∑ a : YoungLattice m (∑ c, e c), (weight a).toMvPowerSeries) = 1
  rw [map_sum]
  simp_rw [coeff_weight_toMvPowerSeries]
  let a₀ : YoungLattice m (∑ c, e c) :=
    (equivGapTuple m (∑ c, e c)).symm ⟨(e : Fin (m + 1) → ℕ), rfl⟩
  have hsingle : ∀ a ∈ (Finset.univ : Finset (YoungLattice m (∑ c, e c))),
      a ≠ a₀ → (if gapTuple a = (e : Fin (m + 1) → ℕ) then (1 : ℤ) else 0) = 0 := by
    intro a _ hne
    rw [ite_eq_right_iff]
    intro hgap
    exfalso
    apply hne
    apply (equivGapTuple m (∑ c, e c)).injective
    ext c
    change gapTuple a c = gapTuple a₀ c
    have hgap₀ : gapTuple a₀ = (e : Fin (m + 1) → ℕ) :=
      gapTuple_equivGapTuple_symm ⟨(e : Fin (m + 1) → ℕ), rfl⟩
    rw [hgap₀]
    exact congrFun hgap c
  rw [Finset.sum_eq_single a₀ hsingle (fun h ↦ absurd (Finset.mem_univ a₀) h)]
  have hgap₀ : gapTuple a₀ = (e : Fin (m + 1) → ℕ) :=
    gapTuple_equivGapTuple_symm ⟨(e : Fin (m + 1) → ℕ), rfl⟩
  simp [hgap₀]

private lemma coeff_generatingSeries_mul_finset_prod (m : ℕ) (s : Finset (Fin (m + 1))) :
    ∀ e : Fin (m + 1) →₀ ℕ,
      MvPowerSeries.coeff e (generatingSeries m * ∏ c ∈ s, (1 - MvPowerSeries.X c)) =
        if ∀ c ∈ s, e c = 0 then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro e
    simp
  | @insert c s hcs ih =>
    intro e
    rw [Finset.prod_insert hcs, ← mul_assoc, mul_sub, mul_one, sub_mul, map_sub]
    have hmulX :
        MvPowerSeries.coeff e
            ((generatingSeries m * MvPowerSeries.X c) * ∏ i ∈ s, (1 - MvPowerSeries.X i)) =
          if e c = 0 then 0
          else MvPowerSeries.coeff (e - Finsupp.single c 1)
            (generatingSeries m * ∏ i ∈ s, (1 - MvPowerSeries.X i)) := by
      rw [mul_right_comm, MvPowerSeries.X, MvPowerSeries.coeff_mul_monomial, mul_one]
      have hle : (Finsupp.single c 1 ≤ e) ↔ e c ≠ 0 := by
        rw [Finsupp.single_le_iff]
        omega
      by_cases h0 : e c = 0
      · have hnotle : ¬ Finsupp.single c 1 ≤ e := by rw [hle]; exact not_not.mpr h0
        simp [h0, hnotle]
      · have hle' : Finsupp.single c 1 ≤ e := hle.mpr h0
        simp [h0, hle']
    rw [hmulX, ih e]
    by_cases hce : e c = 0
    · simp [hce]
    · rw [ih (e - Finsupp.single c 1)]
      have hnotall : ¬ ∀ i ∈ insert c s, e i = 0 := fun h ↦ hce (h c (Finset.mem_insert_self c s))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotall),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hce)]
      by_cases hs : ∀ i ∈ s, e i = 0
      · have hs' : ∀ i ∈ s, (e - Finsupp.single c 1 : Fin (m + 1) →₀ ℕ) i = 0 := fun i hi ↦ by
          have hic : i ≠ c := fun h ↦ hcs (h ▸ hi)
          simp [Finsupp.tsub_apply, hic, hs i hi]
        rw [ite_eq_left hs, ite_eq_left hs', sub_self]
      · have hs' : ¬ ∀ i ∈ s, (e - Finsupp.single c 1 : Fin (m + 1) →₀ ℕ) i = 0 := by
          intro h
          apply hs
          intro i hi
          have hic : i ≠ c := fun h0 ↦ hcs (h0 ▸ hi)
          have := h i hi
          simpa [Finsupp.tsub_apply, hic] using this
        rw [ite_eq_right hs, ite_eq_right hs', sub_self]

/-- Multivariate generating function identity for $L(m, n)$:
`(∑_{n=0}^∞ ∑_{a ∈ L(m, n)} w(a)) * ∏_{c=0}^m (1 - X_c) = 1`. -/
theorem generatingSeries_mul_prod_one_sub_eq_one (m : ℕ) :
    generatingSeries m * ∏ c : Fin (m + 1), (1 - MvPowerSeries.X c) = 1 := by
  ext e
  rw [coeff_generatingSeries_mul_finset_prod m Finset.univ e, MvPowerSeries.coeff_one]
  by_cases he : e = 0
  · subst he
    simp
  · have hnot : ¬ ∀ c ∈ (Finset.univ : Finset (Fin (m + 1))), e c = 0 := by
      intro h
      exact he (Finsupp.ext fun c ↦ h c (Finset.mem_univ c))
    simpa [he] using hnot

/-- If a graded family `S : ℕ → Finset ι` maps bijectively onto `YoungLattice m n` for every `n : ℕ`
via `f`, then its formal generating series equals `generatingSeries m`. -/
theorem generatingSeries_eq_of_bij (m : ℕ) {ι : Type*} (S : ℕ → Finset ι)
    (f : ∀ n : ℕ, ι → YoungLattice m n)
    (hbij : ∀ n : ℕ, Set.BijOn (f n) (S n) Set.univ) :
    (fun e : Fin (m + 1) →₀ ℕ ↦
      MvPowerSeries.coeff e
        (∑ x ∈ S (∑ c, e c), (weight (f (∑ c, e c) x)).toMvPowerSeries)) =
      generatingSeries m := by
  ext e
  change MvPowerSeries.coeff e
    (∑ x ∈ S (∑ c, e c), (weight (f (∑ c, e c) x)).toMvPowerSeries) =
      MvPowerSeries.coeff e
        (∑ a : YoungLattice m (∑ c, e c), (weight a).toMvPowerSeries)
  congr 1
  exact Finset.sum_bij (fun x _ ↦ f (∑ c, e c) x)
    (fun x _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h ↦ (hbij _).injOn hx₁ hx₂ h)
    (fun a _ ↦ by
      obtain ⟨x, hx, rfl⟩ := (hbij _).surjOn (Set.mem_univ a)
      exact ⟨x, hx, rfl⟩)
    (fun _ _ ↦ rfl)

end GeneratingSeries

end YoungLattice

end Papers.arxiv_2212_02700
