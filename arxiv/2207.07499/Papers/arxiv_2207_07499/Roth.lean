module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Edmonds, Angeliki
   Koutsoukou-Argyraki, Lawrence C. Paulson, "Formalising Szemerédi's Regularity Lemma and
   Roth's Theorem on Arithmetic Progressions in Isabelle/HOL", arXiv:2207.07499,
   https://arxiv.org/abs/2207.07499. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2207_07499.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2207_07499.TriangleRemoval

/-!
# Diamond-Free Lemma, Roth's Theorem, van der Waerden's Theorem, and Corners Theorem

This module formalizes Section 4 (`sec:formalising-R`), Theorem 1 (van der Waerden) and
Theorem `\ref{RothTh}` (Roth) of Section 1 (`sec:intro`), and the Corners Theorem discussed in
Section 6 (`sec:Lean`) of Edmonds, Koutsoukou-Argyraki, and Paulson (`arXiv:2207.07499`).

## Main definitions

* `rothTripartiteGraph` (`main.tex:764-812`): the tripartite graph on `Fin 3 × ZMod (2 * N + 1)`
  associated with a subset `A ⊆ {0, ..., N - 1}`.

## Main results

* `diamond_free` (`main.tex:700-710`, Corollary `\ref{Diamond_free}`): the Ruzsa–Szemerédi
  Diamond-Free Lemma derived from `triangle_removal_lemma`.
* `rothTripartiteGraph_locallyLinear` (`main.tex:816-829`): when `A ⊆ {0, ..., N - 1}` is
  3-AP-free, every edge of `rothTripartiteGraph N A` belongs to a unique triangle.
* `card_edgeFinset_rothTripartiteGraph` (`main.tex:845-854`): `|E(G)| = 3 * (2 * N + 1) * |A|`.
* `roth_arithmetic_progressions_aux` (`main.tex:745-748, 756-761`): finite form of Roth's theorem.
* `roth_arithmetic_progressions_nat` (`main.tex:868-871`) and `roth_theorem`
  (`main.tex:108-109`, Theorem `\ref{RothTh}`): upper-asymptotic-density versions of Roth's
  theorem on `ℕ` and `ℤ`.
* `van_der_waerden_theorem` (`main.tex:89-90`): van der Waerden's theorem on monochromatic
  `k`-term arithmetic progressions, proved via `Mathlib.Combinatorics.HalesJewett`.
* `corners_theorem` (`main.tex:965-968`): Corners Theorem recalled from Mathlib's
  `corners_theorem_nat`.
-/

public section

namespace Papers.arxiv_2207_07499

open Finset Filter SimpleGraph

/-! ### The Diamond-Free Lemma (Section 4.1, Corollary `\ref{Diamond_free}`) -/

/-- **Diamond-Free Lemma / Ruzsa–Szemerédi bound** (`main.tex:700-710`, Corollary
`\ref{Diamond_free}`): for every `ε > 0`, there exists `N > 0` such that any finite graph `G` with
more than `N` vertices in which every edge belongs to a unique triangle (`G.LocallyLinear`) has at
most `ε * |V(G)| ^ 2` edges. -/
theorem diamond_free {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N < Fintype.card V → G.LocallyLinear →
        (#G.edgeFinset : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨δ, hδ_pos, hrem⟩ := triangle_removal_lemma (show (0 : ℝ) < ε / 3 by positivity)
  let N : ℕ := ⌈1 / (3 * δ)⌉₊ + 1
  refine ⟨N, Nat.succ_pos _, fun {V} _ _ G _ hcard hLL ↦ ?_⟩
  have hN_lt : 1 / (3 * δ) < (Fintype.card V : ℝ) := by
    have h1 : (N : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have h2 : 1 / (3 * δ) ≤ (⌈1 / (3 * δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈1 / (3 * δ)⌉₊ : ℝ) < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    linarith
  have hVpos : (0 : ℝ) < Fintype.card V := lt_trans (by positivity) hN_lt
  have hedge_tri : (#G.edgeFinset : ℝ) = 3 * (#(G.cliqueFinset 3) : ℝ) := by
    exact_mod_cast hLL.card_edgeFinset
  have hedge_le : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    have hnat : #G.edgeFinset ≤ (Fintype.card V) ^ 2 := by
      calc #G.edgeFinset
          ≤ (Fintype.card V).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
        _ ≤ (Fintype.card V) ^ 2 := by
            rw [Nat.choose_two_right, sq]
            exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact_mod_cast hnat
  have htri_le : (#(G.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 := by
    have h1 : 1 < 3 * δ * (Fintype.card V : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hN_lt (show (0 : ℝ) < 3 * δ by positivity)
      have hcancel : (3 * δ) * (1 / (3 * δ)) = 1 := by field_simp
      linarith
    have h2 : (Fintype.card V : ℝ) ^ 2 ≤ 3 * δ * (Fintype.card V : ℝ) ^ 3 := by
      calc (Fintype.card V : ℝ) ^ 2
          = 1 * (Fintype.card V : ℝ) ^ 2 := (one_mul _).symm
        _ ≤ (3 * δ * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h1.le (sq_nonneg _)
        _ = 3 * δ * (Fintype.card V : ℝ) ^ 3 := by ring
    linarith
  obtain ⟨G', hG'le, _, hG'free, hG'del⟩ := hrem G htri_le
  -- Every triangle in `G` loses an edge in `G \ G'`, and triangles are edge-disjoint.
  have htri_le_del : (#(G.cliqueFinset 3) : ℝ) ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
    let α : ℝ := (#(G.cliqueFinset 3) : ℝ) / (Fintype.card V : ℝ) ^ 2
    have hfar : G.FarFromTriangleFree α := by
      refine hLL.edgeDisjointTriangles.farFromTriangleFree ?_
      dsimp only [α]
      rw [Nat.cast_pow, div_mul_cancel₀ _ (sq_pos_of_pos hVpos).ne']
    have hlb := (SimpleGraph.farFromTriangleFree_iff.mp hfar) hG'le hG'free
    have hsubE : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
    have hsdiff : (#G.edgeFinset : ℝ) - (#G'.edgeFinset : ℝ) =
        (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
      have hnat := Finset.card_sdiff_add_card_eq_card hsubE
      have hreal : (#(G.edgeFinset \ G'.edgeFinset) : ℝ) + (#G'.edgeFinset : ℝ) =
          (#G.edgeFinset : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hsdiff] at hlb
    have hα_eq : α * ((Fintype.card V ^ 2 : ℕ) : ℝ) = (#(G.cliqueFinset 3) : ℝ) := by
      dsimp only [α]
      rw [Nat.cast_pow, div_mul_cancel₀ _ (sq_pos_of_pos hVpos).ne']
    linarith
  linarith

/-! ### Tripartite graph construction and Roth's Theorem (Section 4.2) -/

/-- Auxiliary cancellation lemma: multiplication by `2` is injective in `ZMod (2 * N + 1)`. -/
private lemma two_mul_zmod_inj {N : ℕ} {x y : ZMod (2 * N + 1)}
    (h : (2 : ZMod (2 * N + 1)) * x = 2 * y) : x = y := by
  have hinv : ((N + 1 : ℕ) : ZMod (2 * N + 1)) * 2 = 1 := by
    have hnat : (N + 1) * 2 = (2 * N + 1) + 1 := by omega
    calc ((N + 1 : ℕ) : ZMod (2 * N + 1)) * 2
        = (((N + 1) * 2 : ℕ) : ZMod (2 * N + 1)) := by push_cast; rfl
      _ = (((2 * N + 1) + 1 : ℕ) : ZMod (2 * N + 1)) := by rw [hnat]
      _ = 1 := by simp
  calc x = 1 * x := (one_mul x).symm
    _ = (((N + 1 : ℕ) : ZMod (2 * N + 1)) * 2) * x := by rw [hinv]
    _ = ((N + 1 : ℕ) : ZMod (2 * N + 1)) * (2 * x) := by rw [mul_assoc]
    _ = ((N + 1 : ℕ) : ZMod (2 * N + 1)) * (2 * y) := by rw [h]
    _ = (((N + 1 : ℕ) : ZMod (2 * N + 1)) * 2) * y := by rw [mul_assoc]
    _ = 1 * y := by rw [hinv]
    _ = y := one_mul y

/-- Natural numbers strictly below `2 * N + 1` map injectively into `ZMod (2 * N + 1)`. -/
private lemma zmod_natCast_inj_of_lt {N a b : ℕ} (ha : a < 2 * N + 1) (hb : b < 2 * N + 1)
    (h : (a : ZMod (2 * N + 1)) = (b : ZMod (2 * N + 1))) : a = b := by
  have hmod := (ZMod.natCast_eq_natCast_iff' a b (2 * N + 1)).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- The **tripartite Roth graph** on `Fin 3 × ZMod (2 * N + 1)` associated with a subset
`A ⊆ {0, ..., N - 1}` (`main.tex:764-812`):
- `(0, x)` is adjacent to `(1, y)` iff `y - x ∈ A (mod 2N + 1)`;
- `(1, y)` is adjacent to `(2, z)` iff `z - y ∈ A (mod 2N + 1)`;
- `(0, x)` is adjacent to `(2, z)` iff `z - x = 2 * a (mod 2N + 1)` for some `a ∈ A`. -/
def rothTripartiteGraph (N : ℕ) (A : Finset ℕ) : SimpleGraph (Fin 3 × ZMod (2 * N + 1)) where
  Adj u v :=
    (u.1 = 0 ∧ v.1 = 1 ∧ ∃ a ∈ A, v.2 - u.2 = (a : ZMod (2 * N + 1))) ∨
    (u.1 = 1 ∧ v.1 = 0 ∧ ∃ a ∈ A, u.2 - v.2 = (a : ZMod (2 * N + 1))) ∨
    (u.1 = 1 ∧ v.1 = 2 ∧ ∃ a ∈ A, v.2 - u.2 = (a : ZMod (2 * N + 1))) ∨
    (u.1 = 2 ∧ v.1 = 1 ∧ ∃ a ∈ A, u.2 - v.2 = (a : ZMod (2 * N + 1))) ∨
    (u.1 = 0 ∧ v.1 = 2 ∧ ∃ a ∈ A, v.2 - u.2 = 2 * (a : ZMod (2 * N + 1))) ∨
    (u.1 = 2 ∧ v.1 = 0 ∧ ∃ a ∈ A, u.2 - v.2 = 2 * (a : ZMod (2 * N + 1)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ | ⟨h1, h2, _⟩ | ⟨h2, h1, _⟩ |
      ⟨h0, h2, _⟩ | ⟨h2, h0, _⟩ <;> omega⟩

/-- Adjacency characterization for `rothTripartiteGraph`. -/
theorem rothTripartiteGraph_adj_iff {N : ℕ} {A : Finset ℕ} {u v : Fin 3 × ZMod (2 * N + 1)} :
    (rothTripartiteGraph N A).Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1 ∧ ∃ a ∈ A, v.2 - u.2 = (a : ZMod (2 * N + 1))) ∨
      (u.1 = 1 ∧ v.1 = 0 ∧ ∃ a ∈ A, u.2 - v.2 = (a : ZMod (2 * N + 1))) ∨
      (u.1 = 1 ∧ v.1 = 2 ∧ ∃ a ∈ A, v.2 - u.2 = (a : ZMod (2 * N + 1))) ∨
      (u.1 = 2 ∧ v.1 = 1 ∧ ∃ a ∈ A, u.2 - v.2 = (a : ZMod (2 * N + 1))) ∨
      (u.1 = 0 ∧ v.1 = 2 ∧ ∃ a ∈ A, v.2 - u.2 = 2 * (a : ZMod (2 * N + 1))) ∨
      (u.1 = 2 ∧ v.1 = 0 ∧ ∃ a ∈ A, u.2 - v.2 = 2 * (a : ZMod (2 * N + 1))) := by
  rfl

/-- Decidability of adjacency in `rothTripartiteGraph`. -/
instance instDecidableRelRothTripartiteGraph (N : ℕ) (A : Finset ℕ) :
    DecidableRel (rothTripartiteGraph N A).Adj :=
  fun _ _ ↦ decidable_of_iff' _ rothTripartiteGraph_adj_iff

/-- Adjacency characterization between parts `0` and `1` in `rothTripartiteGraph`. -/
private lemma rothTripartiteGraph_adj_01 {N : ℕ} {A : Finset ℕ} {x y : ZMod (2 * N + 1)} :
    (rothTripartiteGraph N A).Adj (0, x) (1, y) ↔ ∃ a ∈ A, y - x = (a : ZMod (2 * N + 1)) := by
  simp [rothTripartiteGraph]

/-- Adjacency characterization between parts `1` and `2` in `rothTripartiteGraph`. -/
private lemma rothTripartiteGraph_adj_12 {N : ℕ} {A : Finset ℕ} {y z : ZMod (2 * N + 1)} :
    (rothTripartiteGraph N A).Adj (1, y) (2, z) ↔ ∃ a ∈ A, z - y = (a : ZMod (2 * N + 1)) := by
  simp [rothTripartiteGraph]

/-- Adjacency characterization between parts `0` and `2` in `rothTripartiteGraph`. -/
private lemma rothTripartiteGraph_adj_02 {N : ℕ} {A : Finset ℕ} {x z : ZMod (2 * N + 1)} :
    (rothTripartiteGraph N A).Adj (0, x) (2, z) ↔
      ∃ a ∈ A, z - x = 2 * (a : ZMod (2 * N + 1)) := by
  simp [rothTripartiteGraph]

/-- No two vertices in the same part are adjacent in `rothTripartiteGraph`. -/
private lemma rothTripartiteGraph_fst_ne {N : ℕ} {A : Finset ℕ}
    {u v : Fin 3 × ZMod (2 * N + 1)} (h : (rothTripartiteGraph N A).Adj u v) : u.1 ≠ v.1 := by
  rcases h with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ | ⟨h1, h2, _⟩ | ⟨h2, h1, _⟩ |
    ⟨h0, h2, _⟩ | ⟨h2, h0, _⟩ <;> omega

/-- An ordered triangle `(0, x), (1, y), (2, z)` in `rothTripartiteGraph N A` for a 3-AP-free set
`A ⊆ range N` must have `y = x + a` and `z = x + 2 * a` for some `a ∈ A`. -/
private lemma rothTripartiteGraph_ordered_triangle {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range N)
    (hfree : ThreeAPFree (A : Set ℕ)) {x y z : ZMod (2 * N + 1)}
    (h01 : (rothTripartiteGraph N A).Adj (0, x) (1, y))
    (h12 : (rothTripartiteGraph N A).Adj (1, y) (2, z))
    (h02 : (rothTripartiteGraph N A).Adj (0, x) (2, z)) :
    ∃ a ∈ A, y = x + (a : ZMod (2 * N + 1)) ∧ z = x + 2 * (a : ZMod (2 * N + 1)) := by
  obtain ⟨a, haA, hya⟩ := rothTripartiteGraph_adj_01.mp h01
  obtain ⟨b, hbA, hzb⟩ := rothTripartiteGraph_adj_12.mp h12
  obtain ⟨c, hcA, hzc⟩ := rothTripartiteGraph_adj_02.mp h02
  have haN : a < N := mem_range.mp (hA haA)
  have hbN : b < N := mem_range.mp (hA hbA)
  have hcN : c < N := mem_range.mp (hA hcA)
  have hsum_zmod : ((a + b : ℕ) : ZMod (2 * N + 1)) = ((c + c : ℕ) : ZMod (2 * N + 1)) := by
    push_cast
    calc (a : ZMod (2 * N + 1)) + (b : ZMod (2 * N + 1))
        = (y - x) + (z - y) := by rw [← hya, ← hzb]
      _ = z - x := by ring
      _ = 2 * (c : ZMod (2 * N + 1)) := hzc
      _ = (c : ZMod (2 * N + 1)) + (c : ZMod (2 * N + 1)) := by ring
  have hsum_nat : a + b = c + c :=
    zmod_natCast_inj_of_lt (by omega) (by omega) hsum_zmod
  have hac : a = c := hfree (mem_coe.mpr haA) (mem_coe.mpr hcA) (mem_coe.mpr hbA) hsum_nat
  subst hac
  refine ⟨a, haA, ?_, ?_⟩
  · calc y = x + (y - x) := by ring
      _ = x + (a : ZMod (2 * N + 1)) := by rw [hya]
  · calc z = x + (z - x) := by ring
      _ = x + 2 * (a : ZMod (2 * N + 1)) := by rw [hzc]

/-- Characterization of every 3-clique in `rothTripartiteGraph N A` (`main.tex:816-820`):
every triangle is of the form `{(0, x), (1, x + a), (2, x + 2 * a)}` for some `x` and `a ∈ A`. -/
private lemma rothTripartiteGraph_is3Clique_char {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range N)
    (hfree : ThreeAPFree (A : Set ℕ)) {T : Finset (Fin 3 × ZMod (2 * N + 1))}
    (hT : (rothTripartiteGraph N A).IsNClique 3 T) :
    ∃ (x : ZMod (2 * N + 1)) (a : ℕ), a ∈ A ∧
      T = {(0, x), (1, x + (a : ZMod (2 * N + 1))), (2, x + 2 * (a : ZMod (2 * N + 1)))} := by
  obtain ⟨⟨i₁, x₁⟩, ⟨i₂, x₂⟩, ⟨i₃, x₃⟩, h12, h13, h23, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT
  have hne12 : i₁ ≠ i₂ := rothTripartiteGraph_fst_ne h12
  have hne13 : i₁ ≠ i₃ := rothTripartiteGraph_fst_ne h13
  have hne23 : i₂ ≠ i₃ := rothTripartiteGraph_fst_ne h23
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    simp_all only [ne_eq, not_true_eq_false]
  · obtain ⟨a, ha, rfl, rfl⟩ := rothTripartiteGraph_ordered_triangle hA hfree h12 h23 h13
    exact ⟨x₁, a, ha, rfl⟩
  · obtain ⟨a, ha, rfl, rfl⟩ := rothTripartiteGraph_ordered_triangle hA hfree h13 h23.symm h12
    exact ⟨x₁, a, ha, by ext p; simp; tauto⟩
  · obtain ⟨a, ha, rfl, rfl⟩ := rothTripartiteGraph_ordered_triangle hA hfree h12.symm h13 h23
    exact ⟨x₂, a, ha, by ext p; simp; tauto⟩
  · obtain ⟨a, ha, rfl, rfl⟩ :=
      rothTripartiteGraph_ordered_triangle hA hfree h13.symm h12 h23.symm
    exact ⟨x₃, a, ha, by ext p; simp; tauto⟩
  · obtain ⟨a, ha, rfl, rfl⟩ := rothTripartiteGraph_ordered_triangle hA hfree h23 h13.symm h12.symm
    exact ⟨x₂, a, ha, by ext p; simp; tauto⟩
  · obtain ⟨a, ha, rfl, rfl⟩ :=
      rothTripartiteGraph_ordered_triangle hA hfree h23.symm h12.symm h13.symm
    exact ⟨x₃, a, ha, by ext p; simp; tauto⟩

/-- Every edge of `rothTripartiteGraph N A` lies in a unique triangle (`main.tex:827`) when
`A ⊆ {0, ..., N - 1}` is 3-AP-free. -/
theorem rothTripartiteGraph_locallyLinear {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range N)
    (hfree : ThreeAPFree (A : Set ℕ)) :
    (rothTripartiteGraph N A).LocallyLinear := by
  constructor
  · -- Edge-disjoint triangles: two triangles sharing two vertices must coincide.
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Set.Subsingleton]
    rintro p ⟨hp₁, hp₂⟩ q ⟨hq₁, hq₂⟩
    by_contra hpq
    obtain ⟨x₁, a₁, ha₁, rfl⟩ := rothTripartiteGraph_is3Clique_char hA hfree hT₁
    obtain ⟨x₂, a₂, ha₂, rfl⟩ := rothTripartiteGraph_is3Clique_char hA hfree hT₂
    have ha₁N : a₁ < N := mem_range.mp (hA ha₁)
    have ha₂N : a₂ < N := mem_range.mp (hA ha₂)
    have hmem_eq : ∀ (x y : ZMod (2 * N + 1)) (a b : ℕ), a < N → b < N →
        x = y → (a : ZMod (2 * N + 1)) = (b : ZMod (2 * N + 1)) →
        ({(0, x), (1, x + (a : ZMod (2 * N + 1))), (2, x + 2 * (a : ZMod (2 * N + 1)))} :
          Finset (Fin 3 × ZMod (2 * N + 1))) =
        {(0, y), (1, y + (b : ZMod (2 * N + 1))), (2, y + 2 * (b : ZMod (2 * N + 1)))} := by
      rintro x _ a b haN hbN rfl hab
      have : a = b := zmod_natCast_inj_of_lt (by omega) (by omega) hab
      subst this
      rfl
    simp only [mem_coe, mem_insert, mem_singleton] at hp₁ hp₂ hq₁ hq₂
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with h1 | h1 | h1 <;>
      rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with h2 | h2 | h2 <;>
      simp only [Prod.mk.injEq, Fin.isValue, true_and, false_and, Fin.reduceEq,
        not_true_eq_false] at h1 h2 hpq
    · exact hne (hmem_eq x₁ x₂ a₁ a₂ ha₁N ha₂N h1 (by linear_combination h2 - h1))
    · exact hne (hmem_eq x₁ x₂ a₁ a₂ ha₁N ha₂N h1
        (two_mul_zmod_inj (by linear_combination h2 - h1)))
    · exact hne (hmem_eq x₁ x₂ a₁ a₂ ha₁N ha₂N h2 (by linear_combination h1 - h2))
    · exact hne (hmem_eq x₁ x₂ a₁ a₂ ha₁N ha₂N (by linear_combination 2 * h1 - h2)
        (by linear_combination h2 - h1))
    · exact hne (hmem_eq x₁ x₂ a₁ a₂ ha₁N ha₂N h2
        (two_mul_zmod_inj (by linear_combination h1 - h2)))
    · exact hne (hmem_eq x₁ x₂ a₁ a₂ ha₁N ha₂N (by linear_combination 2 * h2 - h1)
        (by linear_combination h1 - h2))
  · -- Existence: every edge lies in a triangle `{(0, x), (1, x + a), (2, x + 2 * a)}`.
    have htri : ∀ (x : ZMod (2 * N + 1)) {a : ℕ}, a ∈ A →
        (rothTripartiteGraph N A).IsNClique 3
          {(0, x), (1, x + (a : ZMod (2 * N + 1))), (2, x + 2 * (a : ZMod (2 * N + 1)))} := by
      intro x a ha
      rw [SimpleGraph.is3Clique_triple_iff]
      refine ⟨rothTripartiteGraph_adj_01.mpr ⟨a, ha, by ring⟩,
        rothTripartiteGraph_adj_02.mpr ⟨a, ha, by ring⟩,
        rothTripartiteGraph_adj_12.mpr ⟨a, ha, by ring⟩⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ hadj
    rcases hadj with ⟨rfl, rfl, a, ha, heq⟩ | ⟨rfl, rfl, a, ha, heq⟩ |
      ⟨rfl, rfl, a, ha, heq⟩ | ⟨rfl, rfl, a, ha, heq⟩ |
      ⟨rfl, rfl, a, ha, heq⟩ | ⟨rfl, rfl, a, ha, heq⟩
    · have hy : y = x + (a : ZMod (2 * N + 1)) := by linear_combination heq
      exact ⟨_, htri x ha, by simp, by simp [hy]⟩
    · have hx : x = y + (a : ZMod (2 * N + 1)) := by linear_combination heq
      exact ⟨_, htri y ha, by simp [hx], by simp⟩
    · have hy : y = (x - (a : ZMod (2 * N + 1))) + 2 * (a : ZMod (2 * N + 1)) := by
        linear_combination heq
      have hx : x = (x - (a : ZMod (2 * N + 1))) + (a : ZMod (2 * N + 1)) := by ring
      exact ⟨_, htri (x - (a : ZMod (2 * N + 1))) ha, by simp [← hx], by simp [hy]⟩
    · have hx : x = (y - (a : ZMod (2 * N + 1))) + 2 * (a : ZMod (2 * N + 1)) := by
        linear_combination heq
      have hy : y = (y - (a : ZMod (2 * N + 1))) + (a : ZMod (2 * N + 1)) := by ring
      exact ⟨_, htri (y - (a : ZMod (2 * N + 1))) ha, by simp [hx], by simp [← hy]⟩
    · have hy : y = x + 2 * (a : ZMod (2 * N + 1)) := by linear_combination heq
      exact ⟨_, htri x ha, by simp, by simp [hy]⟩
    · have hx : x = y + 2 * (a : ZMod (2 * N + 1)) := by linear_combination heq
      exact ⟨_, htri y ha, by simp [hx], by simp⟩

/-- Edge count of `rothTripartiteGraph N A` (`main.tex:845-854`):
`|E(G)| = 3 * (2 * N + 1) * |A|` whenever `A ⊆ {0, ..., N - 1}`. -/
theorem card_edgeFinset_rothTripartiteGraph {N : ℕ} {A : Finset ℕ} (hA : A ⊆ range N) :
    #(rothTripartiteGraph N A).edgeFinset = 3 * (2 * N + 1) * #A := by
  let idx : Finset (Fin 3 × ZMod (2 * N + 1) × ℕ) := (univ : Finset (Fin 3)) ×ˢ univ ×ˢ A
  have hcard_idx : #idx = 3 * (2 * N + 1) * #A := by
    simp only [idx, card_product, card_univ, Fintype.card_fin, ZMod.card, mul_assoc]
  rw [← hcard_idx]
  symm
  let f : Fin 3 × ZMod (2 * N + 1) × ℕ → Sym2 (Fin 3 × ZMod (2 * N + 1)) := fun t ↦
    match t.1 with
    | 0 => s((0, t.2.1), (1, t.2.1 + (t.2.2 : ZMod (2 * N + 1))))
    | 1 => s((1, t.2.1), (2, t.2.1 + (t.2.2 : ZMod (2 * N + 1))))
    | 2 => s((0, t.2.1), (2, t.2.1 + 2 * (t.2.2 : ZMod (2 * N + 1))))
  refine Finset.card_bij (fun t _ ↦ f t) ?_ ?_ ?_
  · rintro ⟨i, x, a⟩ ht
    simp only [idx, mem_product, mem_univ, true_and] at ht
    fin_cases i
    · dsimp only [f]
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact rothTripartiteGraph_adj_01.mpr ⟨a, ht, by ring⟩
    · dsimp only [f]
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact rothTripartiteGraph_adj_12.mpr ⟨a, ht, by ring⟩
    · dsimp only [f]
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact rothTripartiteGraph_adj_02.mpr ⟨a, ht, by ring⟩
  · rintro ⟨i₁, x₁, a₁⟩ h₁ ⟨i₂, x₂, a₂⟩ h₂ hfeq
    simp only [idx, mem_product, mem_univ, true_and] at h₁ h₂
    have ha₁ : a₁ < N := mem_range.mp (hA h₁)
    have ha₂ : a₂ < N := mem_range.mp (hA h₂)
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [f] at hfeq <;>
      rw [Sym2.eq_iff] at hfeq <;>
      simp only [Prod.mk.injEq, Fin.isValue, true_and, false_and, and_false, Fin.reduceEq,
        or_false] at hfeq
    · rcases hfeq with ⟨rfl, haeq⟩
      have : a₁ = a₂ :=
        zmod_natCast_inj_of_lt (N := N) (by omega) (by omega) (by linear_combination haeq)
      subst this; rfl
    · rcases hfeq with ⟨rfl, haeq⟩
      have : a₁ = a₂ :=
        zmod_natCast_inj_of_lt (N := N) (by omega) (by omega) (by linear_combination haeq)
      subst this; rfl
    · rcases hfeq with ⟨rfl, haeq⟩
      have : a₁ = a₂ :=
        zmod_natCast_inj_of_lt (N := N) (by omega) (by omega)
          (two_mul_zmod_inj (by linear_combination haeq))
      subst this; rfl
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with ⟨i, x⟩
      rcases v with ⟨j, y⟩
      change (rothTripartiteGraph N A).Adj (i, x) (j, y) at he
      rcases he with ⟨rfl, rfl, a, ha, heq⟩ | ⟨rfl, rfl, a, ha, heq⟩ |
        ⟨rfl, rfl, a, ha, heq⟩ | ⟨rfl, rfl, a, ha, heq⟩ |
        ⟨rfl, rfl, a, ha, heq⟩ | ⟨rfl, rfl, a, ha, heq⟩
      · refine ⟨(0, x, a), by simp [idx, ha], ?_⟩
        have hy : y = x + (a : ZMod (2 * N + 1)) := by linear_combination heq
        simp [f, hy]
      · refine ⟨(0, y, a), by simp [idx, ha], ?_⟩
        have hx : x = y + (a : ZMod (2 * N + 1)) := by linear_combination heq
        simp [f, hx, Sym2.eq_swap]
      · refine ⟨(1, x, a), by simp [idx, ha], ?_⟩
        have hy : y = x + (a : ZMod (2 * N + 1)) := by linear_combination heq
        simp [f, hy]
      · refine ⟨(1, y, a), by simp [idx, ha], ?_⟩
        have hx : x = y + (a : ZMod (2 * N + 1)) := by linear_combination heq
        simp [f, hx, Sym2.eq_swap]
      · refine ⟨(2, x, a), by simp [idx, ha], ?_⟩
        have hy : y = x + 2 * (a : ZMod (2 * N + 1)) := by linear_combination heq
        simp [f, hy]
      · refine ⟨(2, y, a), by simp [idx, ha], ?_⟩
        have hx : x = y + 2 * (a : ZMod (2 * N + 1)) := by linear_combination heq
        simp [f, hx, Sym2.eq_swap]

/-- **Roth's Theorem (finite form)** (`main.tex:745-748, 756-761`): for every `ε > 0`, there
exists `M : ℕ` such that for every `N ≥ M`, every subset `A ⊆ {0, ..., N - 1}` containing no
nontrivial 3-term arithmetic progression has cardinality `< ε * N`. Proved via the paper's
tripartite graph construction and `diamond_free`. -/
theorem roth_arithmetic_progressions_aux {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (¬ ∃ k d : ℕ, 0 < d ∧ progression3 k d ⊆ (A : Set ℕ)) →
      (#A : ℝ) < ε * (N : ℝ) := by
  obtain ⟨N₀, _, hDF⟩ := diamond_free (show (0 : ℝ) < ε / 12 by positivity)
  refine ⟨N₀ + 1, fun N hN A hA hno ↦ ?_⟩
  have hfree : ThreeAPFree (A : Set ℕ) := threeAPFree_nat_iff_not_exists_progression3.mpr hno
  let G := rothTripartiteGraph N A
  have hcardV : Fintype.card (Fin 3 × ZMod (2 * N + 1)) = 3 * (2 * N + 1) := by
    simp [Fintype.card_prod, ZMod.card]
  have hcard_gt : N₀ < Fintype.card (Fin 3 × ZMod (2 * N + 1)) := by
    rw [hcardV]
    omega
  have hLL : G.LocallyLinear := rothTripartiteGraph_locallyLinear hA hfree
  have hedge_ub := hDF G hcard_gt hLL
  have hedge_eq : (#G.edgeFinset : ℝ) = 3 * ((2 * N + 1 : ℕ) : ℝ) * (#A : ℝ) := by
    have hnat := card_edgeFinset_rothTripartiteGraph hA
    exact_mod_cast hnat
  rw [hcardV] at hedge_ub
  rw [hedge_eq] at hedge_ub
  have hMpos : (0 : ℝ) < (2 * N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hbound : (#A : ℝ) ≤ ε * (((2 * N + 1 : ℕ) : ℝ) / 4) := by
    have h1 : 3 * ((2 * N + 1 : ℕ) : ℝ) * (#A : ℝ) ≤
        3 * ((2 * N + 1 : ℕ) : ℝ) * (ε * (((2 * N + 1 : ℕ) : ℝ) / 4)) := by
      have hcast : ((3 * (2 * N + 1) : ℕ) : ℝ) = 3 * ((2 * N + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hedge_ub
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hlt : ((2 * N + 1 : ℕ) : ℝ) / 4 < (N : ℝ) := by
    have hNpos : 1 ≤ N := by omega
    have hnat : 2 * N + 1 < 4 * N := by omega
    have hreal : ((2 * N + 1 : ℕ) : ℝ) < 4 * (N : ℝ) := by exact_mod_cast hnat
    linarith
  calc (#A : ℝ) ≤ ε * (((2 * N + 1 : ℕ) : ℝ) / 4) := hbound
    _ < ε * (N : ℝ) := mul_lt_mul_of_pos_left hlt hε

/-! ### Roth's Theorem via upper asymptotic density (Section 4.3 & Section 1) -/

/-- **Roth's Theorem on `ℕ`** (`main.tex:868-871`, Isabelle `RothArithmeticProgressions`): every
subset `A ⊆ ℕ` with positive upper asymptotic density contains a nontrivial 3-term arithmetic
progression. -/
theorem roth_arithmetic_progressions_nat {A : Set ℕ} (hd : 0 < upperAsymptoticDensityNat A) :
    ∃ k d : ℕ, 0 < d ∧ progression3 k d ⊆ A := by
  classical
  by_contra hno
  let δ : ℝ := upperAsymptoticDensityNat A / 2
  have hδ : 0 < δ := half_pos hd
  obtain ⟨M, hM⟩ := roth_arithmetic_progressions_aux hδ
  have hev : ∀ᶠ N : ℕ in atTop, ((A ∩ Set.Iio N).ncard : ℝ) / (N : ℝ) ≤ δ := by
    rw [eventually_atTop]
    refine ⟨max M 1, fun N hN ↦ ?_⟩
    have hNM : M ≤ N := (le_max_left M 1).trans hN
    have hNpos : (0 : ℝ) < N :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hN))
    let B : Finset ℕ := (Finset.range N).filter (· ∈ A)
    have hBsub : B ⊆ Finset.range N := filter_subset _ _
    have hBno : ¬ ∃ k d : ℕ, 0 < d ∧ progression3 k d ⊆ (B : Set ℕ) := by
      rintro ⟨k, d, hd_pos, hsub⟩
      refine hno ⟨k, d, hd_pos, hsub.trans ?_⟩
      intro x hx
      exact (mem_filter.mp (mem_coe.mp hx)).2
    have hBlt : (#B : ℝ) < δ * (N : ℝ) := hM N hNM B hBsub hBno
    have hncard : (A ∩ Set.Iio N).ncard = #B := by
      have hset : (A ∩ Set.Iio N) = (B : Set ℕ) := by
        ext x
        simp only [B, Set.mem_inter_iff, Set.mem_Iio, mem_coe, mem_filter, mem_range, and_comm]
      rw [hset, Set.ncard_coe_finset]
    rw [hncard, div_le_iff₀ hNpos]
    exact hBlt.le
  have hle := upperAsymptoticDensityNat_le_of_eventually hev
  dsimp only [δ] at hle
  linarith

/-- **Roth's Theorem on `ℤ`** (`main.tex:108-109`, Theorem `\ref{RothTh}`): every subset `A ⊆ ℤ`
with positive upper asymptotic density contains a nontrivial 3-term arithmetic progression. -/
theorem roth_theorem {A : Set ℤ} (hd : 0 < upperAsymptoticDensity A) :
    ∃ k d : ℤ, 0 < d ∧ progression3 k d ⊆ A := by
  classical
  by_contra hno
  let δ : ℝ := upperAsymptoticDensity A / 2
  have hδ : 0 < δ := half_pos hd
  obtain ⟨M, hM⟩ := roth_arithmetic_progressions_aux hδ
  have hev : ∀ᶠ N : ℕ in atTop, ((A ∩ Set.Icc (1 : ℤ) N).ncard : ℝ) / (N : ℝ) ≤ δ := by
    rw [eventually_atTop]
    refine ⟨max M 1, fun N hN ↦ ?_⟩
    have hNM : M ≤ N := (le_max_left M 1).trans hN
    have hNpos : (0 : ℝ) < N :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hN))
    let B : Finset ℕ := (Finset.range N).filter fun n ↦ ((n + 1 : ℕ) : ℤ) ∈ A
    have hBsub : B ⊆ Finset.range N := filter_subset _ _
    have hBno : ¬ ∃ k d : ℕ, 0 < d ∧ progression3 k d ⊆ (B : Set ℕ) := by
      rintro ⟨k, d, hd_pos, hsub⟩
      rw [progression3_subset_iff] at hsub
      refine hno ⟨((k + 1 : ℕ) : ℤ), (d : ℤ), by exact_mod_cast hd_pos,
        progression3_subset_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · exact (mem_filter.mp (mem_coe.mp hsub.1)).2
      · have h2 := (mem_filter.mp (mem_coe.mp hsub.2.1)).2
        convert h2 using 1
        push_cast; ring
      · have h3 := (mem_filter.mp (mem_coe.mp hsub.2.2)).2
        convert h3 using 1
        push_cast; ring
    have hBlt : (#B : ℝ) < δ * (N : ℝ) := hM N hNM B hBsub hBno
    have hncard : (A ∩ Set.Icc (1 : ℤ) N).ncard = #B := by
      let S : Finset ℤ := (Finset.Icc (1 : ℤ) N).filter (· ∈ A)
      have hset : A ∩ Set.Icc (1 : ℤ) N = (S : Set ℤ) := by
        ext z
        simp only [S, Set.mem_inter_iff, Set.mem_Icc, mem_coe, mem_filter, Finset.mem_Icc,
          and_comm]
      rw [hset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun z _ ↦ (z - 1).toNat) ?_ ?_ ?_
      · intro z hz
        simp only [S, mem_filter, Finset.mem_Icc] at hz
        simp only [B, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        convert hz.2 using 1
        omega
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S, mem_filter, Finset.mem_Icc] at hz₁ hz₂
        omega
      · intro n hn
        simp only [B, mem_filter, mem_range] at hn
        refine ⟨((n + 1 : ℕ) : ℤ), ?_, by omega⟩
        simp only [S, mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hn.2⟩
    rw [hncard, div_le_iff₀ hNpos]
    exact hBlt.le
  have hle := upperAsymptoticDensity_le_of_eventually hev
  dsimp only [δ] at hle
  linarith

/-! ### van der Waerden's Theorem (Section 1) and Corners Theorem (Section 6) -/

/-- **van der Waerden's Theorem** (`main.tex:89-90`): for any `c, k : ℕ`, there exists `N : ℕ`
such that every `c`-coloring of `{1, ..., N}` contains a monochromatic `k`-term arithmetic
progression `a, a + d, ..., a + (k - 1) * d` with `d > 0`. Proved via the Hales–Jewett theorem
(`Mathlib.Combinatorics.HalesJewett`). -/
theorem van_der_waerden_theorem (c k : ℕ) :
    ∃ N : ℕ, ∀ f : {n : ℕ // 1 ≤ n ∧ n ≤ N} → Fin c,
      ∃ (a d : ℕ) (col : Fin c), 0 < d ∧
        ∀ i < k, ∃ h : 1 ≤ a + i * d ∧ a + i * d ≤ N, f ⟨a + i * d, h⟩ = col := by
  by_cases hc : c = 0
  · subst hc
    exact ⟨1, fun f ↦ (f ⟨1, le_rfl, le_rfl⟩).elim0⟩
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
  by_cases hk : k = 0
  · subst hk
    exact ⟨1, fun _ ↦ ⟨1, 1, ⟨0, hc_pos⟩, Nat.zero_lt_one, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨ι, hιfin, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin c)
  let N : ℕ := 1 + Fintype.card ι * k
  refine ⟨N, fun f ↦ ?_⟩
  have hsum_le : ∀ v : ι → Fin k, 1 + ∑ x : ι, (v x : ℕ) ≤ N := fun v ↦ by
    have h1 : ∑ x : ι, (v x : ℕ) ≤ ∑ _x : ι, k :=
      Finset.sum_le_sum fun x _ ↦ Nat.le_of_lt (v x).isLt
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    omega
  let C : (ι → Fin k) → Fin c := fun v ↦
    f ⟨1 + ∑ x : ι, (v x : ℕ), ⟨Nat.le_add_right 1 _, hsum_le v⟩⟩
  obtain ⟨l, col, hl⟩ := hHJ C
  classical
  let s : Finset ι := Finset.univ.filter fun x ↦ l.idxFun x = none
  have hs_pos : 0 < #s := by
    obtain ⟨x₀, hx₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  let a : ℕ := 1 + ∑ x ∈ sᶜ, ((l.idxFun x).map Fin.val).getD 0
  refine ⟨a, #s, col, hs_pos, fun i hi ↦ ?_⟩
  have heq : 1 + ∑ x : ι, ((l ⟨i, hi⟩ x : Fin k) : ℕ) = a + i * #s := by
    rw [← Finset.sum_add_sum_compl s]
    have h1 : ∑ x ∈ s, ((l ⟨i, hi⟩ x : Fin k) : ℕ) = i * #s := by
      calc ∑ x ∈ s, ((l ⟨i, hi⟩ x : Fin k) : ℕ)
          = ∑ _x ∈ s, i := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hnone : l.idxFun x = none := (Finset.mem_filter.mp hx).2
            simp [Combinatorics.Line.coe_apply, hnone]
        _ = #s * i := by rw [Finset.sum_const, smul_eq_mul]
        _ = i * #s := Nat.mul_comm _ _
    have h2 : ∑ x ∈ sᶜ, ((l ⟨i, hi⟩ x : Fin k) : ℕ) =
        ∑ x ∈ sᶜ, ((l.idxFun x).map Fin.val).getD 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : l.idxFun x ≠ none := by
        simpa [s] using hx
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
      simp [Combinatorics.Line.coe_apply, hy]
    rw [h1, h2]
    dsimp only [a]
    omega
  refine ⟨⟨by omega, by rw [← heq]; exact hsum_le (l ⟨i, hi⟩)⟩, ?_⟩
  have hcol := hl ⟨i, hi⟩
  dsimp only [C] at hcol
  convert hcol using 2
  exact Subtype.ext heq.symm

/-- **Corners Theorem** (`main.tex:965-968`, Section 6 discussion): every dense subset of
`{0, ..., n - 1}^2` for sufficiently large `n` contains an axis-aligned corner
`{(x, y), (x + d, y), (x, y + d)}` with `d > 0`. Recalled directly from Mathlib's
`corners_theorem_nat`. -/
theorem corners_theorem {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset (ℕ × ℕ),
      A ⊆ Finset.range n ×ˢ Finset.range n → ε * (n : ℝ) ^ 2 ≤ (#A : ℝ) →
      ¬ IsCornerFree (A : Set (ℕ × ℕ)) :=
  ⟨cornersTheoremBound (ε / 9), fun _ hn A hAn hAε ↦ corners_theorem_nat hε hn A hAn hAε⟩

/-! ### Non-degenerate intended-domain witnesses -/

/-- Witness that the even integers have upper asymptotic density at least `1 / 2 > 0`
(`main.tex:100`), inhabiting `roth_theorem`. -/
theorem witness_even_integers_pos_density :
    0 < upperAsymptoticDensity {z : ℤ | Even z} := by
  have hge : (1 / 3 : ℝ) ≤ upperAsymptoticDensity {z : ℤ | Even z} := by
    refine le_upperAsymptoticDensity_of_eventually ?_
    rw [eventually_atTop]
    refine ⟨6, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by norm_num) hNpos]
    let E : Finset ℤ := (Finset.Icc (1 : ℕ) (N / 2)).image (fun k : ℕ ↦ (2 * k : ℤ))
    have hsub : (E : Set ℤ) ⊆ {z : ℤ | Even z} ∩ Set.Icc (1 : ℤ) N := by
      intro z hz
      simp only [E, mem_coe, mem_image, Finset.mem_Icc] at hz
      obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hz
      exact ⟨⟨(k : ℤ), by ring⟩, by omega, by omega⟩
    have hcardE : #E = N / 2 := by
      rw [card_image_of_injective _ (fun a b h ↦ by omega), Nat.card_Icc]
      omega
    have hle : #E ≤ ({z : ℤ | Even z} ∩ Set.Icc (1 : ℤ) N).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.finite_Icc (1 : ℤ) N |>.subset Set.inter_subset_right)
    have hnat : N ≤ 3 * (N / 2) := by omega
    have hreal1 : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hreal2 : ((N / 2 : ℕ) : ℝ) ≤ (({z : ℤ | Even z} ∩ Set.Icc (1 : ℤ) N).ncard : ℝ) := by
      exact_mod_cast (hcardE ▸ hle)
    linarith
  linarith

/-- Witness that the even natural numbers have positive upper asymptotic density, inhabiting
`roth_arithmetic_progressions_nat`. -/
theorem witness_even_naturals_pos_density :
    0 < upperAsymptoticDensityNat {n : ℕ | Even n} := by
  have hge : (1 / 3 : ℝ) ≤ upperAsymptoticDensityNat {n : ℕ | Even n} := by
    refine le_upperAsymptoticDensityNat_of_eventually ?_
    rw [eventually_atTop]
    refine ⟨6, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by norm_num) hNpos]
    let E : Finset ℕ := (Finset.range (N / 2)).image (fun k ↦ 2 * k)
    have hsub : (E : Set ℕ) ⊆ {n : ℕ | Even n} ∩ Set.Iio N := by
      intro n hn
      simp only [E, mem_coe, mem_image, mem_range] at hn
      obtain ⟨k, hk, rfl⟩ := hn
      exact ⟨⟨k, by omega⟩, Set.mem_Iio.mpr (by omega)⟩
    have hcardE : #E = N / 2 := by
      rw [card_image_of_injective _ (fun a b h ↦ by omega), card_range]
    have hle : #E ≤ ({n : ℕ | Even n} ∩ Set.Iio N).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub ((Set.finite_lt_nat N).subset Set.inter_subset_right)
    have hnat : N ≤ 3 * (N / 2) := by omega
    have hreal1 : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hreal2 : ((N / 2 : ℕ) : ℝ) ≤ (({n : ℕ | Even n} ∩ Set.Iio N).ncard : ℝ) := by
      exact_mod_cast (hcardE ▸ hle)
    linarith
  linarith

/-- Witness that the complete graph `K₃` is locally linear (every edge lies in a unique triangle)
with `3` edges, inhabiting `diamond_free` and `LocallyLinear` on a non-degenerate graph. -/
theorem witness_completeGraph_three_locallyLinear :
    (⊤ : SimpleGraph (Fin 3)).LocallyLinear := by
  rw [locallyLinear_iff_unique_triangle]
  intro e he
  refine ⟨univ, ⟨⟨0, 1, 2, by decide, (isTriangle_iff _).mpr ⟨by decide, by decide, by decide⟩⟩,
    fun v _ ↦ mem_univ v⟩, ?_⟩
  rintro T ⟨⟨x, y, z, rfl, htri⟩, -⟩
  rw [isTriangle_iff] at htri
  obtain ⟨hxy, hyz, hxz⟩ := htri
  have hne1 : x ≠ y := hxy
  have hne2 : y ≠ z := hyz
  have hne3 : x ≠ z := hxz
  ext v
  simp only [mem_insert, mem_singleton, mem_univ, iff_true]
  omega

/-- Witness that `{0, 1, 3, 4} ⊆ {0, 1, 2, 3, 4}` is a 4-element 3-AP-free set, inhabiting
`roth_arithmetic_progressions_aux` and `rothTripartiteGraph_locallyLinear`. -/
theorem witness_four_element_threeAPFree :
    ({0, 1, 3, 4} : Finset ℕ) ⊆ Finset.range 5 ∧
      ¬ ∃ k d : ℕ, 0 < d ∧ progression3 k d ⊆ (({0, 1, 3, 4} : Finset ℕ) : Set ℕ) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨k, d, hd, hsub⟩
  rw [progression3_subset_iff] at hsub
  simp only [mem_coe, mem_insert, mem_singleton] at hsub
  omega

end Papers.arxiv_2207_07499
