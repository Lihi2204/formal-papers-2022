module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Mitrofanov, "Total orders on compact
   metric spaces and covering dimension", arXiv:2206.06099, https://arxiv.org/abs/2206.06099v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Algebra.Ring.Parity
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Snakes, Snake Numbers, and T-Convexity

Core definitions and API lemmas for snakes in ordered pairs of subsets, the pairwise and
global snake numbers of an ordered pseudo-metric space `(M, T)`, and `T`-convex subsets and
hulls, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2206_06099.ContainsSnake`: alternating `T`-increasing sequences in `(U₁, U₂)`.
- `Papers.arxiv_2206_06099.snakeNumberPair`: pairwise snake number in `ℕ∞`.
- `Papers.arxiv_2206_06099.snakeNumber`: global snake number of `(M, T)` in `ℕ∞`.
- `Papers.arxiv_2206_06099.IsTConvex` and `Papers.arxiv_2206_06099.tConvexHull`: `T`-convex
  subsets and `T`-convex hulls, together with `IsTConvex.exists_tripartition`.
-/

public section

namespace Papers.arxiv_2206_06099

/-! ### Snakes in ordered pairs of subsets -/

/-- An ordered pair `(U₁, U₂)` of subsets of `M` contains a snake of length `s` with respect to
a total order `T` if there exists a strictly `T`-increasing sequence `a₀ <_T a₁ <_T ... <_T a_s`
whose even-indexed points lie in `U₁` and whose odd-indexed points lie in `U₂`. -/
def ContainsSnake {M : Type*} (T : LinearOrder M) (U₁ U₂ : Set M) (s : ℕ) : Prop :=
  ∃ a : Fin (s + 1) → M,
    (∀ ⦃i j : Fin (s + 1)⦄, i < j → T.lt (a i) (a j)) ∧
    ∀ i : Fin (s + 1), if Even i.1 then a i ∈ U₁ else a i ∈ U₂

/-- Definitional unfolding of `ContainsSnake`. -/
theorem containsSnake_def {M : Type*} (T : LinearOrder M) (U₁ U₂ : Set M) (s : ℕ) :
    ContainsSnake T U₁ U₂ s =
      (∃ a : Fin (s + 1) → M,
        (∀ ⦃i j : Fin (s + 1)⦄, i < j → T.lt (a i) (a j)) ∧
        ∀ i : Fin (s + 1), if Even i.1 then a i ∈ U₁ else a i ∈ U₂) := by
  rfl

/-- Characterization of `ContainsSnake`. -/
@[simp, grind =]
theorem containsSnake_iff {M : Type*} (T : LinearOrder M) (U₁ U₂ : Set M) (s : ℕ) :
    ContainsSnake T U₁ U₂ s ↔
      ∃ a : Fin (s + 1) → M,
        (∀ ⦃i j : Fin (s + 1)⦄, i < j → T.lt (a i) (a j)) ∧
        ∀ i : Fin (s + 1), if Even i.1 then a i ∈ U₁ else a i ∈ U₂ :=
  Iff.rfl

/-- Monotonicity of snake existence in the snake length `s`. -/
theorem ContainsSnake.mono {M : Type*} {T : LinearOrder M} {U₁ U₂ : Set M} {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) (h : ContainsSnake T U₁ U₂ s₂) : ContainsSnake T U₁ U₂ s₁ := by
  rcases h with ⟨a, ha_lt, ha_mem⟩
  refine ⟨fun i => a (Fin.castLE (Nat.succ_le_succ hs) i), ?_, ?_⟩
  · intro i j hij
    exact ha_lt hij
  · intro i
    exact ha_mem (Fin.castLE (Nat.succ_le_succ hs) i)

/-- Enlarging both sets preserves the existence of a snake. -/
theorem ContainsSnake.subset {M : Type*} {T : LinearOrder M} {U₁ U₂ U₁' U₂' : Set M} {s : ℕ}
    (h₁ : U₁ ⊆ U₁') (h₂ : U₂ ⊆ U₂') (h : ContainsSnake T U₁ U₂ s) :
    ContainsSnake T U₁' U₂' s := by
  rcases h with ⟨a, ha_lt, ha_mem⟩
  refine ⟨a, ha_lt, fun i => ?_⟩
  have hi := ha_mem i
  split_ifs with he
  · exact h₁ (by simpa [he] using hi)
  · exact h₂ (by simpa [he] using hi)

/-- Pushing forward a snake along a strictly order-preserving map. -/
theorem ContainsSnake.map {M N : Type*} {T : LinearOrder M} {T' : LinearOrder N}
    {U₁ U₂ : Set M} {V₁ V₂ : Set N} {s : ℕ} {f : M → N}
    (hf : ∀ ⦃x y : M⦄, T.lt x y → T'.lt (f x) (f y))
    (h₁ : f '' U₁ ⊆ V₁) (h₂ : f '' U₂ ⊆ V₂) (h : ContainsSnake T U₁ U₂ s) :
    ContainsSnake T' V₁ V₂ s := by
  rcases h with ⟨a, ha_lt, ha_mem⟩
  refine ⟨fun i => f (a i), fun i j hij => hf (ha_lt hij), fun i => ?_⟩
  have hi := ha_mem i
  split_ifs with he
  · exact h₁ ⟨a i, by simpa [he] using hi, rfl⟩
  · exact h₂ ⟨a i, by simpa [he] using hi, rfl⟩

/-- A pair `(U₁, U₂)` contains a snake of length `0` iff `U₁` is nonempty. -/
theorem containsSnake_zero_iff {M : Type*} (T : LinearOrder M) (U₁ U₂ : Set M) :
    ContainsSnake T U₁ U₂ 0 ↔ U₁.Nonempty := by
  constructor
  · rintro ⟨a, -, ha_mem⟩
    exact ⟨a 0, by simpa using ha_mem 0⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun _ => x, ?_, ?_⟩
    · intro i j hij
      omega
    · intro i
      have : i.1 = 0 := by omega
      simp [hx]

/-- A pair `(U₁, U₂)` contains a snake of length `1` iff there exist `a₀ ∈ U₁` and `a₁ ∈ U₂`
with `a₀ <_T a₁`. -/
theorem containsSnake_one_iff {M : Type*} (T : LinearOrder M) (U₁ U₂ : Set M) :
    ContainsSnake T U₁ U₂ 1 ↔ ∃ a₀ ∈ U₁, ∃ a₁ ∈ U₂, T.lt a₀ a₁ := by
  constructor
  · rintro ⟨a, ha_lt, ha_mem⟩
    refine ⟨a 0, ?_, a 1, ?_, ha_lt (by decide : (0 : Fin 2) < 1)⟩
    · simpa using ha_mem 0
    · simpa using ha_mem 1
  · rintro ⟨a₀, ha₀, a₁, ha₁, hlt⟩
    refine ⟨fun i => if i = 0 then a₀ else a₁, ?_, ?_⟩
    · intro i j hij
      have hi : i = 0 := Fin.ext (show i.1 = 0 by omega)
      have hj : j = 1 := Fin.ext (show j.1 = 1 by omega)
      simp [hi, hj, hlt]
    · intro i
      rcases Nat.eq_zero_or_pos i.1 with hi | hi
      · have : i = 0 := Fin.ext hi
        simp [this, ha₀]
      · have hi1 : i.1 = 1 := by omega
        have : i = 1 := Fin.ext hi1
        simp [this, ha₁]

/-- A pair `(U₁, U₂)` contains a snake of length `2` iff there exist `a₀ ∈ U₁`, `a₁ ∈ U₂`,
and `a₂ ∈ U₁` with `a₀ <_T a₁ <_T a₂`. -/
theorem containsSnake_two_iff {M : Type*} (T : LinearOrder M) (U₁ U₂ : Set M) :
    ContainsSnake T U₁ U₂ 2 ↔ ∃ a₀ ∈ U₁, ∃ a₁ ∈ U₂, ∃ a₂ ∈ U₁, T.lt a₀ a₁ ∧ T.lt a₁ a₂ := by
  let _ := T
  constructor
  · rintro ⟨a, ha_lt, ha_mem⟩
    refine ⟨a 0, ?_, a 1, ?_, a 2, ?_,
      ha_lt (by decide : (0 : Fin 3) < 1), ha_lt (by decide : (1 : Fin 3) < 2)⟩
    · simpa using ha_mem 0
    · simpa using ha_mem 1
    · simpa using ha_mem 2
  · rintro ⟨a₀, ha₀, a₁, ha₁, a₂, ha₂, h₀₁, h₁₂⟩
    refine ⟨fun i => if i = 0 then a₀ else if i = 1 then a₁ else a₂, ?_, ?_⟩
    · intro i j hij
      rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with hi | hi | hi <;>
        rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 by omega) with hj | hj | hj
      all_goals try omega
      · have hi' : i = 0 := Fin.ext hi
        have hj' : j = 1 := Fin.ext hj
        simp [hi', hj', h₀₁]
      · have hi' : i = 0 := Fin.ext hi
        have hj' : j = 2 := Fin.ext hj
        simp [hi', hj', lt_trans h₀₁ h₁₂]
      · have hi' : i = 1 := Fin.ext hi
        have hj' : j = 2 := Fin.ext hj
        simp [hi', hj', h₁₂]
    · intro i
      rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with hi | hi | hi
      · have : i = 0 := Fin.ext hi
        simp [this, ha₀]
      · have : i = 1 := Fin.ext hi
        simp [this, ha₁]
      · have : i = 2 := Fin.ext hi
        simp [this, ha₂]

/-- If every element of `U₂` is `T`-less than or equal to every element of `U₁`, then `(U₁, U₂)`
contains no snake of positive length. -/
theorem ContainsSnake.not_of_forall_le {M : Type*} {T : LinearOrder M} {U₁ U₂ : Set M}
    (h : ∀ x ∈ U₁, ∀ y ∈ U₂, T.le y x) {s : ℕ} (hs : 1 ≤ s) :
    ¬ ContainsSnake T U₁ U₂ s := by
  let _ := T
  rintro ⟨a, ha_lt, ha_mem⟩
  have hlt : T.lt (a ⟨0, Nat.zero_lt_succ s⟩) (a ⟨1, Nat.succ_lt_succ hs⟩) :=
    ha_lt (show (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) < ⟨1, Nat.succ_lt_succ hs⟩ from
      Nat.zero_lt_one)
  have h0 : a ⟨0, Nat.zero_lt_succ s⟩ ∈ U₁ := by simpa using ha_mem ⟨0, Nat.zero_lt_succ s⟩
  have h1 : a ⟨1, Nat.succ_lt_succ hs⟩ ∈ U₂ := by simpa using ha_mem ⟨1, Nat.succ_lt_succ hs⟩
  exact (not_le_of_gt hlt) (h _ h0 _ h1)

/-- If every element of `U₂` is strictly `T`-less than every element of `U₁`, then `(U₁, U₂)`
contains no snake of positive length. -/
theorem ContainsSnake.not_of_forall_gt {M : Type*} {T : LinearOrder M} {U₁ U₂ : Set M}
    (h : ∀ x ∈ U₁, ∀ y ∈ U₂, T.lt y x) {s : ℕ} (hs : 1 ≤ s) :
    ¬ ContainsSnake T U₁ U₂ s := by
  let _ := T
  exact ContainsSnake.not_of_forall_le (fun x hx y hy => le_of_lt (h x hx y hy)) hs

/-- Appending a point strictly `T`-greater than the last entry of a snake `a` extends the snake
length by `1`. -/
theorem containsSnake_snoc_of_fn {M : Type*} (T : LinearOrder M) {U₁ U₂ : Set M} {s : ℕ}
    {b : M} (hb : if Even (s + 1) then b ∈ U₁ else b ∈ U₂) (a : Fin (s + 1) → M)
    (ha_lt : ∀ ⦃i j : Fin (s + 1)⦄, i < j → T.lt (a i) (a j))
    (ha_mem : ∀ i : Fin (s + 1), if Even i.1 then a i ∈ U₁ else a i ∈ U₂)
    (hlt : T.lt (a ⟨s, Nat.lt_succ_self s⟩) b) :
    ContainsSnake T U₁ U₂ (s + 1) := by
  let _ := T
  refine ⟨fun i => if hi : i.1 < s + 1 then a ⟨i.1, hi⟩ else b, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j.1 < s + 1
    · have hi : i.1 < s + 1 := Nat.lt_trans hij hj
      simp only [hi, hj, ↓reduceDIte]
      exact ha_lt hij
    · have hj_eq : j.1 = s + 1 := by omega
      have hi : i.1 < s + 1 := by omega
      simp only [hi, hj, ↓reduceDIte]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with his | his
      · exact lt_trans (ha_lt (show (⟨i.1, hi⟩ : Fin (s + 1)) < ⟨s, Nat.lt_succ_self s⟩ from
          his)) hlt
      · have hieq : (⟨i.1, hi⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext his
        simpa [hieq] using hlt
  · intro i
    by_cases hi : i.1 < s + 1
    · simp only [hi, ↓reduceDIte]
      exact ha_mem ⟨i.1, hi⟩
    · have hieq : i.1 = s + 1 := by omega
      simp only [hi, ↓reduceDIte]
      simpa [hieq] using hb

/-- Extending a snake at the right endpoint by a point `b` strictly `T`-greater than all points
in the alternating target set of index `s`. -/
theorem ContainsSnake.snoc {M : Type*} {T : LinearOrder M} {U₁ U₂ : Set M} {s : ℕ}
    (h : ContainsSnake T U₁ U₂ s) {b : M}
    (hb : if Even (s + 1) then b ∈ U₁ else b ∈ U₂)
    (hgt : ∀ x, (if Even s then x ∈ U₁ else x ∈ U₂) → T.lt x b) :
    ContainsSnake T U₁ U₂ (s + 1) := by
  rcases h with ⟨a, ha_lt, ha_mem⟩
  exact containsSnake_snoc_of_fn T hb a ha_lt ha_mem
    (hgt (a ⟨s, Nat.lt_succ_self s⟩) (ha_mem ⟨s, Nat.lt_succ_self s⟩))

/-- Prepending a point `b ∈ U₁` strictly `T`-less than the first entry `a 0` of a snake in
`(U₂, U₁)` yields a snake of length `s + 1` in `(U₁, U₂)`. -/
theorem containsSnake_cons_swap_of_fn {M : Type*} (T : LinearOrder M) {U₁ U₂ : Set M} {s : ℕ}
    {b : M} (hb : b ∈ U₁) (a : Fin (s + 1) → M)
    (ha_lt : ∀ ⦃i j : Fin (s + 1)⦄, i < j → T.lt (a i) (a j))
    (ha_mem : ∀ i : Fin (s + 1), if Even i.1 then a i ∈ U₂ else a i ∈ U₁)
    (hlt : T.lt b (a 0)) :
    ContainsSnake T U₁ U₂ (s + 1) := by
  let _ := T
  refine ⟨fun i => if hi : i.1 = 0 then b else a ⟨i.1 - 1, by omega⟩, ?_, ?_⟩
  · intro i j hij
    by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceDIte]
      rcases Nat.eq_zero_or_pos (j.1 - 1) with hj1 | hj1
      · have hjeq : (⟨j.1 - 1, by omega⟩ : Fin (s + 1)) = 0 := Fin.ext hj1
        simpa [hjeq] using hlt
      · exact lt_trans hlt (ha_lt (show (0 : Fin (s + 1)) < ⟨j.1 - 1, by omega⟩ from hj1))
    · have hj0 : j.1 ≠ 0 := by omega
      simp only [hi0, hj0, ↓reduceDIte]
      exact ha_lt (show (⟨i.1 - 1, by omega⟩ : Fin (s + 1)) < ⟨j.1 - 1, by omega⟩ from by
        change i.1 - 1 < j.1 - 1
        omega)
  · intro i
    by_cases hi0 : i.1 = 0
    · simp [hi0, hb]
    · simp only [hi0, ↓reduceDIte]
      have hm := ha_mem ⟨i.1 - 1, by omega⟩
      have hev : Even i.1 ↔ ¬ Even (i.1 - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        simp [hk, Nat.even_add_one]
      by_cases he : Even i.1
      · have hne : ¬ Even (i.1 - 1) := hev.mp he
        simpa [he, hne] using hm
      · have hne : Even (i.1 - 1) := by simpa [he] using hev.not.mp he
        simpa [he, hne] using hm

/-- Prepending a point `b ∈ U₁` strictly `T`-less than every point of `U₂` turns a snake of
length `s` in `(U₂, U₁)` into a snake of length `s + 1` in `(U₁, U₂)`. -/
theorem ContainsSnake.cons_swap_of_forall_lt {M : Type*} {T : LinearOrder M} {U₁ U₂ : Set M}
    {s : ℕ} {b : M} (hb : b ∈ U₁) (hlt : ∀ x ∈ U₂, T.lt b x)
    (h : ContainsSnake T U₂ U₁ s) : ContainsSnake T U₁ U₂ (s + 1) := by
  rcases h with ⟨a, ha_lt, ha_mem⟩
  exact containsSnake_cons_swap_of_fn T hb a ha_lt ha_mem
    (hlt (a 0) (by simpa using ha_mem 0))

/-- Prepending a point `b ∈ U₁` strictly `T`-less than every point of `U₁ ∪ U₂` turns a snake
of length `s` in `(U₂, U₁)` into a snake of length `s + 1` in `(U₁, U₂)`. -/
theorem ContainsSnake.cons_swap {M : Type*} {T : LinearOrder M} {U₁ U₂ : Set M} {s : ℕ}
    {b : M} (hb : b ∈ U₁) (hlt : ∀ x ∈ U₁ ∪ U₂, T.lt b x)
    (h : ContainsSnake T U₂ U₁ s) : ContainsSnake T U₁ U₂ (s + 1) :=
  h.cons_swap_of_forall_lt hb (fun x hx => hlt x (Or.inr hx))

/-- Dropping the first entry of a snake of length `s + 1` in `(U₁, U₂)` yields a snake of
length `s` in `(U₂, U₁)`. -/
theorem ContainsSnake.tail_swap {M : Type*} {T : LinearOrder M} {U₁ U₂ : Set M} {s : ℕ}
    (h : ContainsSnake T U₁ U₂ (s + 1)) : ContainsSnake T U₂ U₁ s := by
  rcases h with ⟨a, ha_lt, ha_mem⟩
  refine ⟨fun i => a i.succ, fun i j hij => ha_lt (Fin.succ_lt_succ_iff.mpr hij), fun i => ?_⟩
  have hm := ha_mem i.succ
  simp only [Fin.val_succ, Nat.even_add_one] at hm
  split_ifs with he <;> simpa [he] using hm

/-! ### Pairwise snake number -/

/-- The pairwise snake number `Snake_T(x, y)` in `ℕ∞`: the supremum of all lengths `s : ℕ`
such that `(B_ε(x), B_ε(y))` contains a snake of length `s` for every `ε > 0`. -/
noncomputable def snakeNumberPair {M : Type*} [PseudoMetricSpace M]
    (T : LinearOrder M) (x y : M) : ℕ∞ :=
  ⨆ (s : ℕ) (_ : ∀ ε > 0, ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) s), (s : ℕ∞)

/-- Definitional unfolding of `snakeNumberPair`. -/
theorem snakeNumberPair_def {M : Type*} [PseudoMetricSpace M]
    (T : LinearOrder M) (x y : M) :
    snakeNumberPair T x y =
      ⨆ (s : ℕ) (_ : ∀ ε > 0, ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) s),
        (s : ℕ∞) := by
  rfl

/-- Characterization of `(s : ℕ∞) ≤ snakeNumberPair T x y`. -/
theorem natCast_le_snakeNumberPair_iff {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M} {s : ℕ} :
    (s : ℕ∞) ≤ snakeNumberPair T x y ↔
      ∀ ε > 0, ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) s := by
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ε₀, hε₀, hno⟩
    have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · exfalso
        exact hno ((containsSnake_zero_iff T _ _).mpr ⟨x, Metric.mem_ball_self hε₀⟩)
      · exact hpos
    have hbound : snakeNumberPair T x y ≤ ((s - 1 : ℕ) : ℕ∞) := by
      rw [snakeNumberPair_def]
      refine iSup₂_le fun k hk => ?_
      have hks : k < s := by
        by_contra hge
        have hle' : s ≤ k := Nat.le_of_not_lt hge
        exact hno ((hk ε₀ hε₀).mono hle')
      exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hks)
    have hle_sub : s ≤ s - 1 := Nat.cast_le.mp (hle.trans hbound)
    omega
  · intro hs
    rw [snakeNumberPair_def]
    exact le_iSup₂ (f := fun (k : ℕ) (_ : _) => (k : ℕ∞)) s hs

/-- Characterization of `snakeNumberPair T x y ≤ (n : ℕ∞)`. -/
theorem snakeNumberPair_le_natCast_iff {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M} {n : ℕ} :
    snakeNumberPair T x y ≤ (n : ℕ∞) ↔
      ∃ ε > 0, ¬ ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) (n + 1) := by
  rw [← not_lt, ← ENat.add_one_le_iff (ENat.natCast_ne_top n), ← Nat.cast_succ,
    natCast_le_snakeNumberPair_iff]
  push Not
  rfl

/-- Characterization of `snakeNumberPair T x y = ⊤`. -/
theorem snakeNumberPair_eq_top_iff {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M} :
    snakeNumberPair T x y = ⊤ ↔
      ∀ s : ℕ, ∀ ε > 0, ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) s := by
  rw [ENat.eq_top_iff_forall_ge]
  simp only [natCast_le_snakeNumberPair_iff]

/-- Characterization of `snakeNumberPair T x y = (s : ℕ∞)`. -/
theorem snakeNumberPair_eq_natCast_iff {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M} {s : ℕ} :
    snakeNumberPair T x y = (s : ℕ∞) ↔
      (∀ ε > 0, ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) s) ∧
        ∃ ε > 0, ¬ ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) (s + 1) := by
  rw [le_antisymm_iff, snakeNumberPair_le_natCast_iff, natCast_le_snakeNumberPair_iff, and_comm]

/-- If `x <_T y`, then `1 ≤ snakeNumberPair T x y`. -/
theorem one_le_snakeNumberPair_of_lt {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M} (hxy : T.lt x y) :
    (1 : ℕ∞) ≤ snakeNumberPair T x y := by
  rw [← Nat.cast_one, natCast_le_snakeNumberPair_iff]
  intro ε hε
  exact (containsSnake_one_iff T _ _).mpr
    ⟨x, Metric.mem_ball_self hε, y, Metric.mem_ball_self hε, hxy⟩

/-- For any two distinct points `x ≠ y`, at least one of `snakeNumberPair T x y` and
`snakeNumberPair T y x` is at least `1`. -/
theorem one_le_max_snakeNumberPair_of_ne {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M} (hxy : x ≠ y) :
    (1 : ℕ∞) ≤ max (snakeNumberPair T x y) (snakeNumberPair T y x) := by
  let _ := T
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact le_trans (one_le_snakeNumberPair_of_lt hlt) (le_max_left _ _)
  · exact le_trans (one_le_snakeNumberPair_of_lt hgt) (le_max_right _ _)

/-- If some `ε`-balls around `x` and `y` have `B_ε(y) <_T B_ε(x)` pointwise, then
`snakeNumberPair T x y = 0`. -/
theorem snakeNumberPair_eq_zero_of_exists_ball_gt {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M}
    (h : ∃ ε > 0, ∀ a ∈ Metric.ball x ε, ∀ b ∈ Metric.ball y ε, T.lt b a) :
    snakeNumberPair T x y = 0 := by
  rw [← le_zero_iff, ← Nat.cast_zero, snakeNumberPair_le_natCast_iff]
  rcases h with ⟨ε, hε, hgt⟩
  exact ⟨ε, hε, ContainsSnake.not_of_forall_gt hgt le_rfl⟩

/-- If some `ε`-balls around `x` and `y` have `B_ε(x) <_T B_ε(y)` pointwise, then
`snakeNumberPair T x y ≤ 1`. -/
theorem snakeNumberPair_le_one_of_exists_ball_lt {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M}
    (h : ∃ ε > 0, ∀ a ∈ Metric.ball x ε, ∀ b ∈ Metric.ball y ε, T.lt a b) :
    snakeNumberPair T x y ≤ 1 := by
  let _ := T
  rw [← Nat.cast_one, snakeNumberPair_le_natCast_iff]
  rcases h with ⟨ε, hε, hlt⟩
  refine ⟨ε, hε, ?_⟩
  rw [containsSnake_two_iff]
  rintro ⟨_, -, a₁, ha₁, a₂, ha₂, -, h₁₂⟩
  exact lt_asymm (hlt a₂ ha₂ a₁ ha₁) h₁₂

/-- Pushing forward pairwise snake numbers along a map continuous at `x` and `y` that strictly
preserves the order. -/
theorem snakeNumberPair_le_of_continuousAt {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T_X : LinearOrder X} {T_Y : LinearOrder Y} {e : X → Y} {x y : X}
    (hx : ContinuousAt e x) (hy : ContinuousAt e y)
    (hT : ∀ ⦃a b : X⦄, T_X.lt a b → T_Y.lt (e a) (e b)) :
    snakeNumberPair T_X x y ≤ snakeNumberPair T_Y (e x) (e y) := by
  rw [snakeNumberPair_def]
  refine iSup₂_le fun s hs => ?_
  rw [natCast_le_snakeNumberPair_iff]
  intro ε hε
  rcases Metric.continuousAt_iff.mp hx ε hε with ⟨δ₁, hδ₁, hmap₁⟩
  rcases Metric.continuousAt_iff.mp hy ε hε with ⟨δ₂, hδ₂, hmap₂⟩
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  refine (hs (min δ₁ δ₂) hδ).map hT ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact hmap₁ (lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_left _ _))
  · rintro _ ⟨a, ha, rfl⟩
    exact hmap₂ (lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_right _ _))

/-! ### Global snake number -/

/-- The global snake number `Snake(M, T)` of an ordered pseudo-metric space `(M, T)` in `ℕ∞`:
the supremum of `snakeNumberPair T x y` over all distinct points `x ≠ y` in `M`. -/
noncomputable def snakeNumber (M : Type*) [PseudoMetricSpace M] (T : LinearOrder M) : ℕ∞ :=
  ⨆ (x : M) (y : M) (_ : x ≠ y), snakeNumberPair T x y

/-- Definitional unfolding of `snakeNumber`. -/
theorem snakeNumber_def (M : Type*) [PseudoMetricSpace M] (T : LinearOrder M) :
    snakeNumber M T = ⨆ (x : M) (y : M) (_ : x ≠ y), snakeNumberPair T x y := by
  rfl

/-- Characterization of upper bounds on `snakeNumber M T`. -/
theorem snakeNumber_le_iff {M : Type*} [PseudoMetricSpace M] {T : LinearOrder M} {d : ℕ∞} :
    snakeNumber M T ≤ d ↔ ∀ ⦃x y : M⦄, x ≠ y → snakeNumberPair T x y ≤ d := by
  simp only [snakeNumber_def, iSup_le_iff]

/-- Every pairwise snake number at distinct points is bounded above by `snakeNumber M T`. -/
theorem snakeNumberPair_le_snakeNumber {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {x y : M} (hxy : x ≠ y) :
    snakeNumberPair T x y ≤ snakeNumber M T :=
  snakeNumber_le_iff.mp le_rfl hxy

/-- Characterization of `snakeNumber M T ≤ (n : ℕ∞)`. -/
theorem snakeNumber_le_natCast_iff {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {n : ℕ} :
    snakeNumber M T ≤ (n : ℕ∞) ↔
      ∀ ⦃x y : M⦄, x ≠ y →
        ∃ ε > 0, ¬ ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) (n + 1) := by
  simp only [snakeNumber_le_iff, snakeNumberPair_le_natCast_iff]

/-- Characterization of `(n : ℕ∞) ≤ snakeNumber M T` for positive `n`. -/
theorem natCast_le_snakeNumber_iff {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℕ∞) ≤ snakeNumber M T ↔
      ∃ x y : M, x ≠ y ∧
        ∀ ε > 0, ContainsSnake T (Metric.ball x ε) (Metric.ball y ε) n := by
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    have hm : snakeNumber M T ≤ ((n - 1 : ℕ) : ℕ∞) := by
      rw [snakeNumber_le_natCast_iff]
      intro x y hxy
      obtain ⟨ε, hε, hno⟩ := hnot x y hxy
      refine ⟨ε, hε, ?_⟩
      rwa [Nat.sub_add_cancel hn]
    have hle' : n ≤ n - 1 := Nat.cast_le.mp (hle.trans hm)
    omega
  · rintro ⟨x, y, hxy, h⟩
    exact le_trans (natCast_le_snakeNumberPair_iff.mpr h) (snakeNumberPair_le_snakeNumber hxy)

/-- Finiteness of `snakeNumber M T` in `ℕ∞`. -/
theorem snakeNumber_lt_top_iff {M : Type*} [PseudoMetricSpace M] {T : LinearOrder M} :
    snakeNumber M T < ⊤ ↔ ∃ s : ℕ, snakeNumber M T ≤ (s : ℕ∞) := by
  constructor
  · intro hlt
    lift snakeNumber M T to ℕ using hlt.ne with s hs
    exact ⟨s, le_rfl⟩
  · rintro ⟨s, hs⟩
    exact lt_of_le_of_lt hs (ENat.natCast_lt_top s)

/-- `snakeNumber M T ≤ 0` iff `M` is a subsingleton. -/
theorem snakeNumber_le_zero_iff_subsingleton {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} : snakeNumber M T ≤ 0 ↔ Subsingleton M := by
  constructor
  · intro hle
    rw [subsingleton_iff]
    intro x y
    by_contra hxy
    have h1 : (1 : ℕ∞) ≤ max (snakeNumberPair T x y) (snakeNumberPair T y x) :=
      one_le_max_snakeNumberPair_of_ne hxy
    have h2 : max (snakeNumberPair T x y) (snakeNumberPair T y x) ≤ 0 :=
      max_le (le_trans (snakeNumberPair_le_snakeNumber hxy) hle)
        (le_trans (snakeNumberPair_le_snakeNumber (Ne.symm hxy)) hle)
    exact absurd (le_trans h1 h2) (by decide)
  · intro _
    rw [snakeNumber_le_iff]
    intro x y hxy
    exact False.elim (hxy (Subsingleton.elim x y))

/-- `snakeNumber M T = 0` iff `M` is a subsingleton. -/
theorem snakeNumber_eq_zero_iff_subsingleton {M : Type*} [PseudoMetricSpace M]
    {T : LinearOrder M} : snakeNumber M T = 0 ↔ Subsingleton M := by
  rw [← le_zero_iff, snakeNumber_le_zero_iff_subsingleton]

/-- On any nontrivial ordered pseudo-metric space, `1 ≤ snakeNumber M T`. -/
theorem one_le_snakeNumber_of_nontrivial {M : Type*} [PseudoMetricSpace M]
    (T : LinearOrder M) [Nontrivial M] : (1 : ℕ∞) ≤ snakeNumber M T := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact le_trans (one_le_max_snakeNumberPair_of_ne hxy)
    (max_le (snakeNumberPair_le_snakeNumber hxy)
      (snakeNumberPair_le_snakeNumber (Ne.symm hxy)))

/-- Continuous strictly order-preserving maps do not increase `snakeNumber`. -/
theorem snakeNumber_le_of_continuous {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T_X : LinearOrder X} {T_Y : LinearOrder Y} {e : X → Y}
    (he : Continuous e) (hT : ∀ ⦃x y : X⦄, T_X.lt x y → T_Y.lt (e x) (e y)) :
    snakeNumber X T_X ≤ snakeNumber Y T_Y := by
  let _ := T_X
  let _ := T_Y
  rw [snakeNumber_le_iff]
  intro x y hxy
  have hexy : e x ≠ e y := by
    intro heq
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hlt' : T_Y.lt (e x) (e y) := hT hlt
      rw [heq] at hlt'
      exact lt_irrefl (e y) hlt'
    · have hgt' : T_Y.lt (e y) (e x) := hT hgt
      rw [heq] at hgt'
      exact lt_irrefl (e y) hgt'
  exact le_trans (snakeNumberPair_le_of_continuousAt he.continuousAt he.continuousAt hT)
    (snakeNumberPair_le_snakeNumber hexy)

/-- Isometric strictly order-preserving maps do not increase `snakeNumber`. -/
theorem snakeNumber_le_of_isometry {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T_X : LinearOrder X} {T_Y : LinearOrder Y} {e : X → Y}
    (he : Isometry e) (hT : ∀ ⦃x y : X⦄, T_X.lt x y → T_Y.lt (e x) (e y)) :
    snakeNumber X T_X ≤ snakeNumber Y T_Y :=
  snakeNumber_le_of_continuous he.continuous hT

/-- Restricting an order `T₀` on `M` to a subset `S : Set M` does not increase `snakeNumber`. -/
theorem snakeNumber_subtype_le {M : Type*} [PseudoMetricSpace M] {T₀ : LinearOrder M}
    {S : Set M} (T : LinearOrder S) (hT : ∀ ⦃x y : S⦄, T.lt x y ↔ T₀.lt x.1 y.1) :
    snakeNumber S T ≤ snakeNumber M T₀ :=
  snakeNumber_le_of_continuous continuous_subtype_val (fun _ _ h => (hT).mp h)

/-- Homeomorphic order-isomorphic pseudo-metric spaces have equal snake numbers. -/
theorem snakeNumber_congr_homeomorph {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T_X : LinearOrder X} {T_Y : LinearOrder Y} (e : X ≃ₜ Y)
    (hT : ∀ ⦃x y : X⦄, T_X.lt x y ↔ T_Y.lt (e x) (e y)) :
    snakeNumber X T_X = snakeNumber Y T_Y := by
  let _ := T_X
  let _ := T_Y
  refine le_antisymm (snakeNumber_le_of_continuous e.continuous fun _ _ h => (hT).mp h) ?_
  refine snakeNumber_le_of_continuous e.symm.continuous fun x y hxy => ?_
  have hlt : T_X.lt (e.symm x) (e.symm y) ∨ e.symm x = e.symm y ∨
      T_X.lt (e.symm y) (e.symm x) := lt_trichotomy _ _
  rcases hlt with h1 | h2 | h3
  · exact h1
  · exfalso
    have h2' : x = y := e.symm.injective h2
    exact lt_irrefl x (h2' ▸ hxy)
  · exfalso
    have h3' : T_Y.lt y x := by simpa using (hT).mp h3
    exact lt_asymm hxy h3'

/-! ### T-convexity and T-convex hulls -/

/-- A subset `X ⊆ M` is `T`-convex if whenever `x <_T y <_T z` with `x, z ∈ X`, we have
`y ∈ X`. -/
def IsTConvex {M : Type*} (T : LinearOrder M) (X : Set M) : Prop :=
  ∀ ⦃x y z : M⦄, x ∈ X → z ∈ X → T.lt x y → T.lt y z → y ∈ X

/-- Definitional unfolding of `IsTConvex`. -/
theorem isTConvex_def {M : Type*} (T : LinearOrder M) (X : Set M) :
    IsTConvex T X = (∀ ⦃x y z : M⦄, x ∈ X → z ∈ X → T.lt x y → T.lt y z → y ∈ X) := by
  rfl

/-- Characterization of `IsTConvex`. -/
@[simp, grind =]
theorem isTConvex_iff {M : Type*} (T : LinearOrder M) (X : Set M) :
    IsTConvex T X ↔ ∀ ⦃x y z : M⦄, x ∈ X → z ∈ X → T.lt x y → T.lt y z → y ∈ X :=
  Iff.rfl

/-- `IsTConvex T X` is equivalent to `Set.OrdConnected X` with respect to `T`. -/
theorem isTConvex_iff_ordConnected {M : Type*} (T : LinearOrder M) (X : Set M) :
    IsTConvex T X ↔ @Set.OrdConnected M T.toPreorder X := by
  let _ := T
  constructor
  · intro hX
    refine ⟨fun x hx z hz y hy => ?_⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hxy
    · exact hx
    · rcases eq_or_lt_of_le hy.2 with rfl | hyz
      · exact hz
      · exact hX hx hz hxy hyz
  · intro hX x y z hx hz hxy hyz
    exact hX.out hx hz ⟨le_of_lt hxy, le_of_lt hyz⟩

/-- The empty set is `T`-convex. -/
theorem isTConvex_empty {M : Type*} (T : LinearOrder M) : IsTConvex T ∅ := by
  intro _ _ _ hx
  exact hx.elim

/-- The whole space `Set.univ` is `T`-convex. -/
theorem isTConvex_univ {M : Type*} (T : LinearOrder M) : IsTConvex T Set.univ := by
  intro _ _ _ _ _ _ _
  trivial

/-- The intersection of two `T`-convex sets is `T`-convex. -/
theorem IsTConvex.inter {M : Type*} {T : LinearOrder M} {X Y : Set M}
    (hX : IsTConvex T X) (hY : IsTConvex T Y) : IsTConvex T (X ∩ Y) :=
  fun _ _ _ hx hz hxy hyz => ⟨hX hx.1 hz.1 hxy hyz, hY hx.2 hz.2 hxy hyz⟩

/-- The `T`-convex hull of `A ⊆ M`: the intersection of all `T`-convex supersets of `A`. -/
def tConvexHull {M : Type*} (T : LinearOrder M) (A : Set M) : Set M :=
  ⋂ (X : Set M) (_ : IsTConvex T X) (_ : A ⊆ X), X

/-- Definitional unfolding of `tConvexHull`. -/
theorem tConvexHull_def {M : Type*} (T : LinearOrder M) (A : Set M) :
    tConvexHull T A = ⋂ (X : Set M) (_ : IsTConvex T X) (_ : A ⊆ X), X := by
  rfl

/-- Every set is contained in its `T`-convex hull. -/
theorem subset_tConvexHull {M : Type*} (T : LinearOrder M) (A : Set M) :
    A ⊆ tConvexHull T A := by
  intro x hx
  rw [tConvexHull_def]
  simp only [Set.mem_iInter]
  intro X _ hAX
  exact hAX hx

/-- The `T`-convex hull of any set is `T`-convex. -/
theorem isTConvex_tConvexHull {M : Type*} (T : LinearOrder M) (A : Set M) :
    IsTConvex T (tConvexHull T A) := by
  intro x y z hx hz hxy hyz
  rw [tConvexHull_def] at hx hz ⊢
  simp only [Set.mem_iInter] at hx hz ⊢
  intro X hX hAX
  exact hX (hx X hX hAX) (hz X hX hAX) hxy hyz

/-- The `T`-convex hull of `A` is contained in any `T`-convex superset of `A`. -/
theorem tConvexHull_minimal {M : Type*} {T : LinearOrder M} {A X : Set M}
    (hAX : A ⊆ X) (hX : IsTConvex T X) : tConvexHull T A ⊆ X := by
  intro y hy
  rw [tConvexHull_def] at hy
  simp only [Set.mem_iInter] at hy
  exact hy X hX hAX

/-- Monotonicity of `tConvexHull`. -/
theorem tConvexHull_mono {M : Type*} (T : LinearOrder M) {A B : Set M} (hAB : A ⊆ B) :
    tConvexHull T A ⊆ tConvexHull T B :=
  tConvexHull_minimal (hAB.trans (subset_tConvexHull T B)) (isTConvex_tConvexHull T B)

/-- A `T`-convex set equals its own `T`-convex hull. -/
theorem IsTConvex.tConvexHull_eq {M : Type*} {T : LinearOrder M} {X : Set M}
    (hX : IsTConvex T X) : tConvexHull T X = X :=
  Set.Subset.antisymm (tConvexHull_minimal Set.Subset.rfl hX) (subset_tConvexHull T X)

/-- Membership in `tConvexHull T A`: `y` lies in the `T`-convex hull of `A` iff `y` lies
`T`-between two elements of `A`. -/
@[simp, grind =]
theorem mem_tConvexHull_iff {M : Type*} (T : LinearOrder M) {A : Set M} {y : M} :
    y ∈ tConvexHull T A ↔ ∃ x ∈ A, ∃ z ∈ A, T.le x y ∧ T.le y z := by
  let _ := T
  constructor
  · intro hy
    let S : Set M := {u : M | ∃ x ∈ A, ∃ z ∈ A, T.le x u ∧ T.le u z}
    have hAS : A ⊆ S := fun u hu => ⟨u, hu, u, hu, le_rfl, le_rfl⟩
    have hS : IsTConvex T S := by
      rintro u v w ⟨x₁, hx₁, _, _, h₁, -⟩ ⟨_, _, z₂, hz₂, -, h₂⟩ huv hvw
      exact ⟨x₁, hx₁, z₂, hz₂, le_trans h₁ (le_of_lt huv), le_trans (le_of_lt hvw) h₂⟩
    exact tConvexHull_minimal hAS hS hy
  · rintro ⟨x, hx, z, hz, hxy, hyz⟩
    rw [tConvexHull_def]
    simp only [Set.mem_iInter]
    intro X hX hAX
    rcases lt_or_eq_of_le hxy with hlt₁ | rfl
    · rcases lt_or_eq_of_le hyz with hlt₂ | rfl
      · exact hX (hAX hx) (hAX hz) hlt₁ hlt₂
      · exact hAX hz
    · exact hAX hx

/-- Characterization of the `T`-convex hull of a pair `{a, b}`. -/
theorem tConvexHull_pair_iff {M : Type*} (T : LinearOrder M) {a b y : M} :
    y ∈ tConvexHull T {a, b} ↔ (T.le a y ∧ T.le y b) ∨ (T.le b y ∧ T.le y a) := by
  let _ := T
  rw [mem_tConvexHull_iff]
  constructor
  · rintro ⟨x, hx, z, hz, hxy, hyz⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
    rcases hx with hxa | hxb <;> rcases hz with hza | hzb
    · rw [hxa] at hxy
      rw [hza] at hyz
      rw [le_antisymm hyz hxy]
      rcases le_total a b with hab | hba
      · exact Or.inl ⟨le_rfl, hab⟩
      · exact Or.inr ⟨hba, le_rfl⟩
    · rw [hxa] at hxy
      rw [hzb] at hyz
      exact Or.inl ⟨hxy, hyz⟩
    · rw [hxb] at hxy
      rw [hza] at hyz
      exact Or.inr ⟨hxy, hyz⟩
    · rw [hxb] at hxy
      rw [hzb] at hyz
      rw [le_antisymm hyz hxy]
      rcases le_total a b with hab | hba
      · exact Or.inl ⟨hab, le_rfl⟩
      · exact Or.inr ⟨le_rfl, hba⟩
  · rintro (⟨hay, hyb⟩ | ⟨hby, hya⟩)
    · exact ⟨a, by simp, b, by simp, hay, hyb⟩
    · exact ⟨b, by simp, a, by simp, hby, hya⟩

/-- Every `T`-convex set `K ⊆ M` induces a tripartition `M = B_L ⊔ K ⊔ B_R` with
`B_L <_T K <_T B_R` and `B_L <_T B_R`. -/
theorem IsTConvex.exists_tripartition {M : Type*} {T : LinearOrder M} {K : Set M}
    (hK : IsTConvex T K) :
    ∃ B_L B_R : Set M,
      B_L ∪ K ∪ B_R = Set.univ ∧
      Disjoint B_L K ∧ Disjoint K B_R ∧ Disjoint B_L B_R ∧
      (∀ b ∈ B_L, ∀ k ∈ K, T.lt b k) ∧
      (∀ k ∈ K, ∀ c ∈ B_R, T.lt k c) ∧
      (∀ b ∈ B_L, ∀ c ∈ B_R, T.lt b c) := by
  let _ := T
  refine ⟨{x : M | x ∉ K ∧ ∀ k ∈ K, T.lt x k}, {x : M | x ∉ K ∧ ∃ k ∈ K, T.lt k x}, ?_⟩
  have hKR : ∀ k ∈ K, ∀ c ∈ {x : M | x ∉ K ∧ ∃ k₀ ∈ K, T.lt k₀ x}, T.lt k c := by
    rintro k hk c ⟨hcK, k₀, hk₀, hlt⟩
    by_contra hnot
    have hck : T.le c k := not_lt.mp hnot
    have hne : c ≠ k := fun h => hcK (h ▸ hk)
    exact hcK (hK hk₀ hk hlt (lt_of_le_of_ne hck hne))
  refine ⟨?_, ?_, ?_, ?_, ?_, hKR, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hx : x ∈ K
    · exact Or.inl (Or.inr hx)
    · by_cases hlt : ∀ k ∈ K, T.lt x k
      · exact Or.inl (Or.inl ⟨hx, hlt⟩)
      · push Not at hlt
        rcases hlt with ⟨k, hk, hkx⟩
        have hne : k ≠ x := fun h => hx (h ▸ hk)
        exact Or.inr ⟨hx, k, hk, lt_of_le_of_ne hkx hne⟩
  · exact Set.disjoint_left.mpr fun _ hx => hx.1
  · exact Set.disjoint_right.mpr fun _ hx => hx.1
  · exact Set.disjoint_left.mpr fun x ⟨_, hL⟩ ⟨_, k, hk, hkR⟩ => lt_asymm (hL k hk) hkR
  · intro b hb k hk
    exact hb.2 k hk
  · rintro b hb c ⟨_, k, hk, hkR⟩
    exact lt_trans (hb.2 k hk) hkR

/-! ### Non-vacuity and concrete checks -/

/-- Witness that `(Iio 1, Ioi 0)` in `ℝ` contains a snake of length `2`. -/
theorem containsSnake_real_two :
    ContainsSnake (inferInstance : LinearOrder ℝ) (Set.Iio 1) (Set.Ioi 0) 2 := by
  rw [containsSnake_two_iff]
  refine ⟨0, by norm_num, 1 / 2, by norm_num, 3 / 4, by norm_num, by norm_num, by norm_num⟩

/-- Non-vacuity check: the global snake number of `ℝ` with its standard order equals `1`. -/
theorem snakeNumber_real_eq_one :
    snakeNumber ℝ (inferInstance : LinearOrder ℝ) = 1 := by
  refine le_antisymm ?_ (one_le_snakeNumber_of_nontrivial _)
  rw [snakeNumber_le_iff]
  intro x y hxy
  have hpos : 0 < dist x y / 2 := half_pos (dist_pos.mpr hxy)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine snakeNumberPair_le_one_of_exists_ball_lt ⟨dist x y / 2, hpos, fun a ha b hb => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb
    have hdist : dist x y = y - x := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    linarith
  · have h0 : snakeNumberPair (inferInstance : LinearOrder ℝ) x y = 0 := by
      refine snakeNumberPair_eq_zero_of_exists_ball_gt ⟨dist x y / 2, hpos, fun a ha b hb => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb
      have hdist : dist x y = x - y := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      linarith
    rw [h0]
    exact bot_le

/-- Negative check on `T`-convexity: `{0, 2}` is not `T`-convex in `ℝ`. -/
theorem not_isTConvex_real_pair :
    ¬ IsTConvex (inferInstance : LinearOrder ℝ) {(0 : ℝ), 2} := by
  intro h
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ) :=
    h (x := 0) (y := 1) (z := 2) (by simp) (by simp) (by norm_num) (by norm_num)
  norm_num at h1

end Papers.arxiv_2206_06099

end
