module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.AsteroidalTriple
public import Papers.arxiv_2202_02599.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Longest Paths Versus Central Paths in AT-Free, Interval, and Proper Interval Graphs

This module formalizes the interval-graph and proper-interval-graph results on
`HasCentralLongestPaths` from Section 4.2 of Gómez and Gutiérrez, *Path eccentricity of graphs*
(`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **AT-free and interval graph dominating-path bounds**: `isATFree_of_isIntervalGraph`,
  `exists_isDominatingPath_one_of_isATFree`, `pathEccent_le_one_of_isATFree`,
  `exists_isDominatingPath_one_of_isIntervalGraph`, `pathEccent_le_one_of_isIntervalGraph`.
- **Interval graph counterexample family $G_k$ ($k \ge 3$)**: `IntervalCounterexampleVert`,
  `natCard_intervalCounterexampleVert`, `intervalNonCentralLeft`, `intervalNonCentralRight`,
  `intervalNonCentralGraph`, `isIntervalGraph_intervalNonCentralGraph`,
  `isATFree_intervalNonCentralGraph`, `IntervalCounterexampleAdj`,
  `intervalNonCentralGraph_adj_iff`, `connected_intervalNonCentralGraph`,
  `isPath_length_le_two_mul_of_intervalNonCentralGraph`, `intervalNonCentralLongestPath`,
  `isLongestPath_intervalNonCentralLongestPath`,
  `IsLongestPath.length_eq_of_intervalNonCentralGraph`,
  `IsLongestPath.walkVertSet_eq_of_intervalNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_of_intervalNonCentralGraph`, `intervalNonCentralCentralPath`,
  `isCentralPath_intervalNonCentralCentralPath`, `pathEccent_intervalNonCentralGraph`,
  `not_hasCentralLongestPaths_intervalNonCentralGraph`,
  `exists_isIntervalGraph_longestPath_walkEccent_gap`.
- **Proper interval graphs and Bertossi's Hamiltonian-path theorem**: `IsProperIntervalRepr`,
  `IsProperClosedIntervalRepr`, `exists_isProperClosedIntervalRepr_iff_exists_isProperIntervalRepr`,
  `IsProperIntervalGraph`, `isProperIntervalGraph_iff_exists_isProperClosedIntervalRepr`,
  `IsProperIntervalGraph.isIntervalGraph`, `unitIntervalGraph`, `IsUnitIntervalGraph`,
  `isProperIntervalGraph_of_isUnitIntervalGraph`,
  `bertossi_exists_isHamiltonian_walk_of_isProperIntervalGraph`,
  `pathEccent_eq_zero_of_isProperIntervalGraph`, `cor_longest_properinterval`,
  `hasCentralLongestPaths_of_isUnitIntervalGraph`,
  `not_isProperIntervalGraph_intervalNonCentralGraph`, `not_isProperIntervalGraph_claw`.

## Source correspondence

- `intro.tex` lines 81–85 and `longest.tex` lines 126–130, 156–157 (Corneil–Olariu–Stewart 1997;
  Lekkerkerker–Boland 1962; $\mathrm{pe}(G) \le 1$ on AT-free and interval graphs):
  `isATFree_of_isIntervalGraph`, `exists_isDominatingPath_one_of_isATFree`,
  `pathEccent_le_one_of_isATFree`, `exists_isDominatingPath_one_of_isIntervalGraph`,
  `pathEccent_le_one_of_isIntervalGraph`.
- `longest.tex` lines 135–164 (Figure 4, interval counterexample family $G_k$ for
  $k \ge 3$ with longest path $P$ of eccentricity $k - 1$ and central path $Q$ of eccentricity
  $1$): `IntervalCounterexampleVert`, `intervalNonCentralGraph`,
  `intervalNonCentralGraph_adj_iff`, `intervalNonCentralLongestPath`,
  `IsLongestPath.walkVertSet_eq_of_intervalNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_of_intervalNonCentralGraph`, `intervalNonCentralCentralPath`,
  `isCentralPath_intervalNonCentralCentralPath`, `pathEccent_intervalNonCentralGraph`,
  `not_hasCentralLongestPaths_intervalNonCentralGraph`.
- `longest.tex` lines 165–176 (proper interval graphs, Bertossi 1983 Lemma 2, and
  Corollary 7): `IsProperIntervalRepr`, `IsProperClosedIntervalRepr`,
  `IsProperIntervalGraph`, `bertossi_exists_isHamiltonian_walk_of_isProperIntervalGraph`,
  `cor_longest_properinterval`.

## Formalization Notes

None in the material formalized in this module (using the paper's standing connectedness
assumption from `intro.tex` line 1).
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph PaperLib.Combinatorics.IntervalGraph PaperLib.SimpleGraph

/-! ### 1. Dominating Paths and Path Eccentricity in AT-Free and Interval Graphs -/

section ATFreeIntervalBounds

variable {V : Type*}

/-- Every interval graph is asteroidal-triple-free. -/
theorem isATFree_of_isIntervalGraph {G : SimpleGraph V} (hI : IsIntervalGraph G) : IsATFree G :=
  isATFree_iff.mpr fun _ _ _ ↦ hI.not_isAsteroidalTriple

/-- Every finite connected AT-free graph admits a $1$-dominating path (Corneil–Olariu–Stewart). -/
theorem exists_isDominatingPath_one_of_isATFree [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hAT : IsATFree G) :
    ∃ (u v : V) (P : G.Walk u v), IsDominatingPath G 1 P := by
  obtain ⟨u, v, P, hP, hdom, -, -⟩ := hAT.exists_dominating_isPath_length_le_diam hconn
  exact ⟨u, v, P, hP, (walkEccent_le_one_iff_isDominatingSet hconn P).mpr hdom⟩

/-- Every finite connected AT-free graph has path eccentricity at most $1$. -/
theorem pathEccent_le_one_of_isATFree [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hAT : IsATFree G) : pathEccent G ≤ 1 := by
  have := hconn.nonempty
  exact (exists_isDominatingPath_iff_pathEccent_le 1).mp
    (exists_isDominatingPath_one_of_isATFree hconn hAT)

/-- Every finite connected interval graph admits a $1$-dominating path. -/
theorem exists_isDominatingPath_one_of_isIntervalGraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hI : IsIntervalGraph G) :
    ∃ (u v : V) (P : G.Walk u v), IsDominatingPath G 1 P :=
  exists_isDominatingPath_one_of_isATFree hconn (isATFree_of_isIntervalGraph hI)

/-- Every finite connected interval graph has path eccentricity at most $1$. -/
theorem pathEccent_le_one_of_isIntervalGraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hI : IsIntervalGraph G) : pathEccent G ≤ 1 :=
  pathEccent_le_one_of_isATFree hconn (isATFree_of_isIntervalGraph hI)

end ATFreeIntervalBounds

/-! ### 2. Interval Graph Counterexample Family $G_k$ ($k \ge 3$) -/

section IntervalCounterexample

/-- Vertex type of the $3k$-vertex interval graph counterexample $G_k$, with branches `a i`
($0 \le i < k$), `b i` ($0 \le i < k$), `c i` ($0 \le i < k - 1$), and hub vertex `d`. -/
inductive IntervalCounterexampleVert (k : ℕ) : Type
  | a (i : Fin k)
  | b (i : Fin k)
  | c (i : Fin (k - 1))
  | d
  deriving DecidableEq

/-- Canonical sum equivalence for `IntervalCounterexampleVert k`. -/
def intervalCounterexampleVertEquiv (k : ℕ) :
    IntervalCounterexampleVert k ≃ (Fin k ⊕ Fin k) ⊕ (Fin (k - 1) ⊕ Unit) where
  toFun
    | .a i => .inl (.inl i) | .b i => .inl (.inr i)
    | .c i => .inr (.inl i) | .d => .inr (.inr ())
  invFun
    | .inl (.inl i) => .a i | .inl (.inr i) => .b i
    | .inr (.inl i) => .c i | .inr (.inr ()) => .d
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with (i | i) | (i | ⟨⟩) <;> rfl

instance instFintypeIntervalCounterexampleVert (k : ℕ) : Fintype (IntervalCounterexampleVert k) :=
  Fintype.ofEquiv _ (intervalCounterexampleVertEquiv k).symm

instance instNonemptyIntervalCounterexampleVert (k : ℕ) : Nonempty (IntervalCounterexampleVert k) :=
  ⟨.d⟩

/-- For $k \ge 1$, `IntervalCounterexampleVert k` has $3k$ vertices. -/
theorem natCard_intervalCounterexampleVert {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (IntervalCounterexampleVert k) = 3 * k := by
  rw [Nat.card_congr (intervalCounterexampleVertEquiv k)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Left endpoints of the interval representation of $G_k$: $A_i = [1, 2^{k - 1 - i}]$,
$B_i = [2^{k - 1} + 1, 2^{k - 1} + 2^{k - 1 - i}]$, $C_i = [2^k + i + 1, 2^k + i + 2]$,
$D = [1, 2^k + 1]$. -/
noncomputable def intervalNonCentralLeft (k : ℕ) : IntervalCounterexampleVert k → ℝ
  | .a _ | .d => 1
  | .b _ => (2 : ℝ) ^ (k - 1) + 1
  | .c i => (2 : ℝ) ^ k + (i.1 : ℝ) + 1

/-- Definitional expansion of `intervalNonCentralLeft`. -/
theorem intervalNonCentralLeft_def (k : ℕ) (v : IntervalCounterexampleVert k) :
    intervalNonCentralLeft k v = match v with
      | .a _ | .d => 1 | .b _ => (2 : ℝ) ^ (k - 1) + 1 | .c i => (2 : ℝ) ^ k + (i.1 : ℝ) + 1 := by
  cases v <;> rfl

/-- Left endpoint of `a i` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralLeft_a (k : ℕ) (i : Fin k) :
    intervalNonCentralLeft k (.a i) = 1 := by rfl
/-- Left endpoint of `b i` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralLeft_b (k : ℕ) (i : Fin k) :
    intervalNonCentralLeft k (.b i) = (2 : ℝ) ^ (k - 1) + 1 := by rfl
/-- Left endpoint of `c i` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralLeft_c (k : ℕ) (i : Fin (k - 1)) :
    intervalNonCentralLeft k (.c i) = (2 : ℝ) ^ k + (i.1 : ℝ) + 1 := by rfl
/-- Left endpoint of `d` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralLeft_d (k : ℕ) :
    intervalNonCentralLeft k .d = 1 := by rfl

/-- Right endpoints of the interval representation of $G_k$. -/
noncomputable def intervalNonCentralRight (k : ℕ) : IntervalCounterexampleVert k → ℝ
  | .a i => (2 : ℝ) ^ (k - 1 - i.1)
  | .b i => (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1 - i.1)
  | .c i => (2 : ℝ) ^ k + (i.1 : ℝ) + 2
  | .d => (2 : ℝ) ^ k + 1

/-- Definitional expansion of `intervalNonCentralRight`. -/
theorem intervalNonCentralRight_def (k : ℕ) (v : IntervalCounterexampleVert k) :
    intervalNonCentralRight k v = match v with
      | .a i => (2 : ℝ) ^ (k - 1 - i.1)
      | .b i => (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1 - i.1)
      | .c i => (2 : ℝ) ^ k + (i.1 : ℝ) + 2
      | .d => (2 : ℝ) ^ k + 1 := by cases v <;> rfl

/-- Right endpoint of `a i` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralRight_a (k : ℕ) (i : Fin k) :
    intervalNonCentralRight k (.a i) = (2 : ℝ) ^ (k - 1 - i.1) := by rfl
/-- Right endpoint of `b i` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralRight_b (k : ℕ) (i : Fin k) :
    intervalNonCentralRight k (.b i) = (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1 - i.1) := by rfl
/-- Right endpoint of `c i` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralRight_c (k : ℕ) (i : Fin (k - 1)) :
    intervalNonCentralRight k (.c i) = (2 : ℝ) ^ k + (i.1 : ℝ) + 2 := by rfl
/-- Right endpoint of `d` in $G_k$. -/
@[simp, grind =] theorem intervalNonCentralRight_d (k : ℕ) :
    intervalNonCentralRight k .d = (2 : ℝ) ^ k + 1 := by rfl

/-- Every interval in the representation of $G_k$ has left endpoint at most its right endpoint. -/
theorem intervalNonCentralLeft_le_right (k : ℕ) (v : IntervalCounterexampleVert k) :
    intervalNonCentralLeft k v ≤ intervalNonCentralRight k v := by
  cases v with
  | a i => simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k - 1 - i.1))
  | b i =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1 - i.1) := one_le_pow₀ (by norm_num)
    simp only [intervalNonCentralLeft_b, intervalNonCentralRight_b]; linarith
  | c i => simp only [intervalNonCentralLeft_c, intervalNonCentralRight_c]; linarith
  | d =>
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    simp only [intervalNonCentralLeft_d, intervalNonCentralRight_d]; linarith

/-- The interval graph counterexample $G_k$ defined as `closedIntervalGraph` of
`intervalNonCentralLeft k` and `intervalNonCentralRight k`. -/
noncomputable def intervalNonCentralGraph (k : ℕ) : SimpleGraph (IntervalCounterexampleVert k) :=
  closedIntervalGraph (intervalNonCentralLeft k) (intervalNonCentralRight k)

/-- Definitional expansion of `intervalNonCentralGraph`. -/
theorem intervalNonCentralGraph_def (k : ℕ) :
    intervalNonCentralGraph k =
      closedIntervalGraph (intervalNonCentralLeft k) (intervalNonCentralRight k) := by rfl

/-- `(intervalNonCentralLeft k, intervalNonCentralRight k)` is a closed-interval representation of
`intervalNonCentralGraph k`. -/
theorem isClosedIntervalRepr_intervalNonCentralGraph (k : ℕ) :
    IsClosedIntervalRepr (intervalNonCentralGraph k)
      (intervalNonCentralLeft k) (intervalNonCentralRight k) :=
  isClosedIntervalRepr_closedIntervalGraph (intervalNonCentralLeft_le_right k)

/-- Every graph `intervalNonCentralGraph k` is an interval graph. -/
theorem isIntervalGraph_intervalNonCentralGraph (k : ℕ) :
    IsIntervalGraph (intervalNonCentralGraph k) :=
  (isClosedIntervalRepr_intervalNonCentralGraph k).isIntervalGraph

/-- Every graph `intervalNonCentralGraph k` is AT-free. -/
theorem isATFree_intervalNonCentralGraph (k : ℕ) : IsATFree (intervalNonCentralGraph k) :=
  isATFree_of_isIntervalGraph (isIntervalGraph_intervalNonCentralGraph k)

/-- Combinatorial adjacency relation of $G_k$ ($k \ge 1$): `{a i}` and `{b i}` are cliques joined
to `d`, `{c i}` is an induced path joined to `d` only at `c 0`, and no edges cross `a, b, c`. -/
def IntervalCounterexampleAdj (k : ℕ) :
    IntervalCounterexampleVert k → IntervalCounterexampleVert k → Prop
  | .a i, .a j => i ≠ j
  | .b i, .b j => i ≠ j
  | .c i, .c j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .d, .a _ | .a _, .d | .d, .b _ | .b _, .d => True
  | .d, .c i | .c i, .d => i.1 = 0
  | _, _ => False

/-- Definitional expansion of `IntervalCounterexampleAdj`. -/
theorem intervalCounterexampleAdj_def (k : ℕ) (u v : IntervalCounterexampleVert k) :
    IntervalCounterexampleAdj k u v = match u, v with
      | .a i, .a j => i ≠ j | .b i, .b j => i ≠ j
      | .c i, .c j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      | .d, .a _ | .a _, .d | .d, .b _ | .b _, .d => True
      | .d, .c i | .c i, .d => i.1 = 0 | _, _ => False := by cases u <;> cases v <;> rfl

/-- Exact combinatorial adjacency characterization of `intervalNonCentralGraph k` ($k \ge 1$). -/
theorem intervalNonCentralGraph_adj_iff {k : ℕ} (hk : 1 ≤ k) (u v : IntervalCounterexampleVert k) :
    (intervalNonCentralGraph k).Adj u v ↔ IntervalCounterexampleAdj k u v := by
  have h2k0 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have h2k : (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
    conv_rhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ]
    ring
  have hpow {i : Fin k} : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1 - i.1) ∧
      (2 : ℝ) ^ (k - 1 - i.1) ≤ (2 : ℝ) ^ (k - 1) :=
    ⟨one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)⟩
  have hraw (x y : IntervalCounterexampleVert k) :
      (intervalNonCentralGraph k).Adj x y ↔ x ≠ y ∧
        intervalNonCentralLeft k x ≤ intervalNonCentralRight k y ∧
        intervalNonCentralLeft k y ≤ intervalNonCentralRight k x := by
    rw [intervalNonCentralGraph_def, closedIntervalGraph_adj_iff_max_le_min, max_le_iff, le_min_iff,
      le_min_iff]
    exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne, h1.2, h2.1⟩, fun ⟨hne, hxy, hyx⟩ ↦
      ⟨hne, ⟨intervalNonCentralLeft_le_right k x, hxy⟩,
        ⟨hyx, intervalNonCentralLeft_le_right k y⟩⟩⟩
  have hda (i : Fin k) : (intervalNonCentralGraph k).Adj (.a i) .d ↔ True := by
    rw [hraw]; exact iff_of_true ⟨by simp, by simp [h2k0], (hpow (i := i)).1⟩ trivial
  have hdb (i : Fin k) : (intervalNonCentralGraph k).Adj (.b i) .d ↔ True := by
    rw [hraw]; have := hpow (i := i)
    exact iff_of_true ⟨by simp, by simp; linarith, by simp; linarith⟩ trivial
  have hdc (i : Fin (k - 1)) : (intervalNonCentralGraph k).Adj (.c i) .d ↔ i.1 = 0 := by
    rw [hraw]; have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, intervalNonCentralLeft_c,
      intervalNonCentralRight_d, intervalNonCentralLeft_d, intervalNonCentralRight_c]
    refine ⟨fun ⟨hle, _⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · have hin : i.1 ≤ 0 := by exact_mod_cast (by linarith : (i.1 : ℝ) ≤ 0)
      omega
    · rw [h0, Nat.cast_zero]; exact ⟨by linarith, by linarith⟩
  have hab (i j : Fin k) : ¬ (intervalNonCentralGraph k).Adj (.a i) (.b j) := by
    rw [hraw]; have := hpow (i := i); rintro ⟨_, _, hle⟩; simp at hle; linarith
  have hac (i : Fin k) (j : Fin (k - 1)) : ¬ (intervalNonCentralGraph k).Adj (.a i) (.c j) := by
    rw [hraw]; have := hpow (i := i); have : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    rintro ⟨_, _, hle⟩; simp at hle; linarith
  have hbc (i : Fin k) (j : Fin (k - 1)) : ¬ (intervalNonCentralGraph k).Adj (.b i) (.c j) := by
    rw [hraw]; have := hpow (i := i); have : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    rintro ⟨_, _, hle⟩; simp at hle; linarith
  match u, v with
  | .a i, .a j => rw [hraw]; simp [IntervalCounterexampleAdj, (hpow (i := i)).1, (hpow (i := j)).1]
  | .a i, .b j => exact iff_of_false (hab i j) id
  | .b i, .a j => rw [adj_comm]; exact iff_of_false (hab j i) id
  | .a i, .c j => exact iff_of_false (hac i j) id
  | .c i, .a j => rw [adj_comm]; exact iff_of_false (hac j i) id
  | .b i, .c j => exact iff_of_false (hbc i j) id
  | .c i, .b j => rw [adj_comm]; exact iff_of_false (hbc j i) id
  | .a i, .d => exact hda i
  | .d, .a i => rw [adj_comm]; exact hda i
  | .b i, .d => exact hdb i
  | .d, .b i => rw [adj_comm]; exact hdb i
  | .c i, .d => exact hdc i
  | .d, .c i => rw [adj_comm]; exact hdc i
  | .d, .d => simp [IntervalCounterexampleAdj]
  | .b i, .b j =>
    rw [hraw]; have hi := (hpow (i := i)).1; have hj := (hpow (i := j)).1
    simp only [IntervalCounterexampleAdj, ne_eq, IntervalCounterexampleVert.b.injEq,
      intervalNonCentralLeft_b, intervalNonCentralRight_b]
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, by linarith, by linarith⟩⟩
  | .c i, .c j =>
    rw [hraw]; simp only [IntervalCounterexampleAdj, ne_eq, IntervalCounterexampleVert.c.injEq,
      Fin.ext_iff, intervalNonCentralLeft_c, intervalNonCentralRight_c]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun hor ↦ ?_⟩
    · have h1n : i.1 ≤ j.1 + 1 := by exact_mod_cast (by linarith : (i.1 : ℝ) ≤ j.1 + 1)
      have h2n : j.1 ≤ i.1 + 1 := by exact_mod_cast (by linarith : (j.1 : ℝ) ≤ i.1 + 1)
      omega
    · have h1r : (i.1 : ℝ) ≤ j.1 + 1 := by exact_mod_cast (by omega : i.1 ≤ j.1 + 1)
      have h2r : (j.1 : ℝ) ≤ i.1 + 1 := by exact_mod_cast (by omega : j.1 ≤ i.1 + 1)
      exact ⟨by omega, by linarith, by linarith⟩

/-- For $k \ge 1$, `intervalNonCentralGraph k` is connected. -/
theorem connected_intervalNonCentralGraph {k : ℕ} (hk : 1 ≤ k) :
    (intervalNonCentralGraph k).Connected := by
  have hd_reach (v : IntervalCounterexampleVert k) :
      (intervalNonCentralGraph k).Reachable IntervalCounterexampleVert.d v := by
    cases v with
    | a i => exact Adj.reachable ((intervalNonCentralGraph_adj_iff hk .d (.a i)).mpr trivial)
    | b i => exact Adj.reachable ((intervalNonCentralGraph_adj_iff hk .d (.b i)).mpr trivial)
    | d => exact Reachable.refl _
    | c i =>
      obtain ⟨m, hm⟩ := i
      induction m with
      | zero => exact Adj.reachable ((intervalNonCentralGraph_adj_iff hk .d (.c ⟨0, hm⟩)).mpr rfl)
      | succ m ih =>
        exact (ih (by omega)).trans
          (Adj.reachable ((intervalNonCentralGraph_adj_iff hk _ _).mpr (Or.inl rfl)))
  exact Connected.mk fun u v ↦ (hd_reach u).symm.trans (hd_reach v)

private def branchIdx {k : ℕ} : IntervalCounterexampleVert k → Fin 4
  | .a _ => 0 | .b _ => 1 | .c _ => 2 | .d => 3

private theorem branchIdx_eq_of_walk_notMem_d {k : ℕ} (hk : 1 ≤ k) :
    ∀ {u v : IntervalCounterexampleVert k} (W : (intervalNonCentralGraph k).Walk u v),
      .d ∉ W.support → ∀ {x}, x ∈ W.support → branchIdx x = branchIdx u := by
  intro u v W hd x hx
  induction W with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; rfl
  | @cons w y _ hwy Q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hd hx
    rcases hx with rfl | hxQ
    · rfl
    · have hyd : y ≠ .d := fun h ↦ hd.2 (h ▸ Q.start_mem_support)
      have hp := (intervalNonCentralGraph_adj_iff hk w y).mp hwy
      have hstep : branchIdx y = branchIdx w := by
        cases w <;> cases y <;> simp [IntervalCounterexampleAdj, branchIdx] at hp hd hyd ⊢
      exact (ih hd.2 hxQ).trans hstep

private theorem exists_branch_of_isPath_from_d {k : ℕ} (hk : 1 ≤ k)
    {v : IntervalCounterexampleVert k} (W : (intervalNonCentralGraph k).Walk .d v) (hW : W.IsPath) :
    ∃ t : Fin 3, ∀ x ∈ W.support, x = .d ∨ branchIdx x = t.castSucc := by
  cases W with
  | nil => exact ⟨0, by simp⟩
  | @cons _ y _ hxy Q =>
    rw [Walk.cons_isPath_iff] at hW
    cases y with
    | a _ =>
      refine ⟨0, fun x hx ↦ ?_⟩; simp only [Walk.support_cons, List.mem_cons] at hx
      exact hx.elim Or.inl fun hxQ ↦ Or.inr (branchIdx_eq_of_walk_notMem_d hk Q hW.2 hxQ)
    | b _ =>
      refine ⟨1, fun x hx ↦ ?_⟩; simp only [Walk.support_cons, List.mem_cons] at hx
      exact hx.elim Or.inl fun hxQ ↦ Or.inr (branchIdx_eq_of_walk_notMem_d hk Q hW.2 hxQ)
    | c _ =>
      refine ⟨2, fun x hx ↦ ?_⟩; simp only [Walk.support_cons, List.mem_cons] at hx
      exact hx.elim Or.inl fun hxQ ↦ Or.inr (branchIdx_eq_of_walk_notMem_d hk Q hW.2 hxQ)
    | d => exact absurd rfl hxy.ne.symm

private theorem walkVertSet_isPath_subset_compl {k : ℕ} (hk : 1 ≤ k)
    {u v : IntervalCounterexampleVert k} {P : (intervalNonCentralGraph k).Walk u v}
    (hP : P.IsPath) :
    walkVertSet P ⊆ (Set.range IntervalCounterexampleVert.c)ᶜ ∨
      walkVertSet P ⊆ (Set.range IntervalCounterexampleVert.a)ᶜ ∨
      walkVertSet P ⊆ (Set.range IntervalCounterexampleVert.b)ᶜ := by
  have ⟨t₁, t₂, hall⟩ : ∃ t₁ t₂ : Fin 3,
      ∀ x ∈ P.support, x = .d ∨ branchIdx x = t₁.castSucc ∨ branchIdx x = t₂.castSucc := by
    by_cases hd : IntervalCounterexampleVert.d ∈ P.support
    · obtain ⟨t₁, h₁⟩ := exists_branch_of_isPath_from_d hk (P.takeUntil .d hd).reverse
        (hP.takeUntil hd).reverse
      obtain ⟨t₂, h₂⟩ := exists_branch_of_isPath_from_d hk (P.dropUntil .d hd) (hP.dropUntil hd)
      refine ⟨t₁, t₂, fun x hx ↦ ?_⟩
      rw [← P.take_spec hd, Walk.mem_support_append_iff] at hx
      rcases hx with hx₁ | hx₂
      · rcases h₁ x (by simpa [Walk.support_reverse] using hx₁) with rfl | ht₁
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ht₁)
      · rcases h₂ x hx₂ with rfl | ht₂
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht₂)
    · cases u with
      | a _ => exact ⟨0, 0, fun x hx ↦ Or.inr (Or.inl (branchIdx_eq_of_walk_notMem_d hk P hd hx))⟩
      | b _ => exact ⟨1, 1, fun x hx ↦ Or.inr (Or.inl (branchIdx_eq_of_walk_notMem_d hk P hd hx))⟩
      | c _ => exact ⟨2, 2, fun x hx ↦ Or.inr (Or.inl (branchIdx_eq_of_walk_notMem_d hk P hd hx))⟩
      | d => exact absurd P.start_mem_support hd
  by_cases h2 : t₁ ≠ 2 ∧ t₂ ≠ 2
  · left; rintro x hx ⟨i, rfl⟩
    rcases hall (.c i) hx with h | h | h
    · cases h
    · exact h2.1 (Fin.ext (by simpa [branchIdx] using congrArg Fin.val h.symm))
    · exact h2.2 (Fin.ext (by simpa [branchIdx] using congrArg Fin.val h.symm))
  · by_cases h0 : t₁ ≠ 0 ∧ t₂ ≠ 0
    · right; left; rintro x hx ⟨i, rfl⟩
      rcases hall (.a i) hx with h | h | h
      · cases h
      · exact h0.1 (Fin.ext (by simpa [branchIdx] using congrArg Fin.val h.symm))
      · exact h0.2 (Fin.ext (by simpa [branchIdx] using congrArg Fin.val h.symm))
    · right; right
      have h1 : t₁ ≠ 1 ∧ t₂ ≠ 1 := by fin_cases t₁ <;> fin_cases t₂ <;> simp_all
      rintro x hx ⟨i, rfl⟩
      rcases hall (.b i) hx with h | h | h
      · cases h
      · exact h1.1 (Fin.ext (by simpa [branchIdx] using congrArg Fin.val h.symm))
      · exact h1.2 (Fin.ext (by simpa [branchIdx] using congrArg Fin.val h.symm))

private theorem ncard_compl_range {k m : ℕ} (hk : 1 ≤ k) {f : Fin m → IntervalCounterexampleVert k}
    (hf : Function.Injective f) : (Set.range f)ᶜ.ncard + m = 3 * k := by
  have hsum := Set.ncard_add_ncard_compl (Set.range f)
  rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin,
    natCard_intervalCounterexampleVert hk] at hsum
  omega

/-- Every path in `intervalNonCentralGraph k` ($k \ge 1$) has length at most $2k$. -/
theorem isPath_length_le_two_mul_of_intervalNonCentralGraph {k : ℕ} (hk : 1 ≤ k)
    {u v : IntervalCounterexampleVert k} {P : (intervalNonCentralGraph k).Walk u v}
    (hP : P.IsPath) : P.length ≤ 2 * k := by
  have hcard := ncard_walkVertSet_of_isPath hP
  rcases walkVertSet_isPath_subset_compl hk hP with hC | hA | hB
  · have hle := Set.ncard_le_ncard hC (Set.toFinite _)
    have hc := ncard_compl_range hk (fun _ _ h ↦ IntervalCounterexampleVert.c.inj h)
    omega
  · have hle := Set.ncard_le_ncard hA (Set.toFinite _)
    have ha := ncard_compl_range hk (fun _ _ h ↦ IntervalCounterexampleVert.a.inj h)
    omega
  · have hle := Set.ncard_le_ncard hB (Set.toFinite _)
    have hb := ncard_compl_range hk (fun _ _ h ↦ IntervalCounterexampleVert.b.inj h)
    omega

private noncomputable def chainToCenter {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin L → V}
    {d : V} (h0 : ∀ h : 0 < L, G.Adj (f ⟨0, h⟩) d)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < L), G.Adj (f ⟨m + 1, hm⟩) (f ⟨m, Nat.lt_of_succ_lt hm⟩)) :
    (m : ℕ) → (hm : m < L) → G.Walk (f ⟨m, hm⟩) d
  | 0, hm => (h0 hm).toWalk
  | m + 1, hm => Walk.cons (hstep m hm) (chainToCenter h0 hstep m (Nat.lt_of_succ_lt hm))

private theorem chainToCenter_length {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin L → V}
    {d : V} (h0 : ∀ h : 0 < L, G.Adj (f ⟨0, h⟩) d)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < L), G.Adj (f ⟨m + 1, hm⟩) (f ⟨m, Nat.lt_of_succ_lt hm⟩))
    (m : ℕ) (hm : m < L) : (chainToCenter h0 hstep m hm).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [chainToCenter, ih (Nat.lt_of_succ_lt hm)]

private theorem mem_support_chainToCenter {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin L → V}
    {d : V} (h0 : ∀ h : 0 < L, G.Adj (f ⟨0, h⟩) d)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < L), G.Adj (f ⟨m + 1, hm⟩) (f ⟨m, Nat.lt_of_succ_lt hm⟩))
    (m : ℕ) (hm : m < L) (x : V) :
    x ∈ (chainToCenter h0 hstep m hm).support ↔ x = d ∨ ∃ j : Fin L, j.1 ≤ m ∧ x = f j := by
  induction m with
  | zero =>
    simp only [chainToCenter, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl); exacts [Or.inr ⟨⟨0, hm⟩, le_rfl, rfl⟩, Or.inl rfl]
    · rintro (rfl | ⟨⟨j, hj⟩, hj0, rfl⟩)
      · exact Or.inr rfl
      · have hjz : j = 0 := by simpa using hj0
        exact Or.inl (congrArg f (Fin.ext hjz))
  | succ m ih =>
    simp only [chainToCenter, Walk.support_cons, List.mem_cons, ih (Nat.lt_of_succ_lt hm)]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | ⟨j, hjm, rfl⟩)
      exacts [Or.inr ⟨⟨m + 1, hm⟩, le_rfl, rfl⟩, Or.inl rfl, Or.inr ⟨j, by omega, rfl⟩]
    · rintro (rfl | ⟨j, hjm, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases Nat.eq_or_lt_of_le hjm with heq | hlt
        · left; exact congrArg f (Fin.ext heq)
        · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)

private theorem isPath_chainToCenter {V : Type*} {G : SimpleGraph V} {L : ℕ} {f : Fin L → V}
    {d : V} (hf : Function.Injective f) (hfd : ∀ i, f i ≠ d)
    (h0 : ∀ h : 0 < L, G.Adj (f ⟨0, h⟩) d)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < L), G.Adj (f ⟨m + 1, hm⟩) (f ⟨m, Nat.lt_of_succ_lt hm⟩))
    (m : ℕ) (hm : m < L) : (chainToCenter h0 hstep m hm).IsPath := by
  induction m with
  | zero => simp [chainToCenter, Walk.cons_isPath_iff, hfd ⟨0, hm⟩]
  | succ m ih =>
    rw [chainToCenter, Walk.cons_isPath_iff, mem_support_chainToCenter]
    refine ⟨ih (Nat.lt_of_succ_lt hm), ?_⟩
    rintro (hd | ⟨j, hjm, hj⟩)
    · exact hfd _ hd
    · have hjeq : m + 1 = j.1 := Fin.ext_iff.mp (hf hj)
      omega

private noncomputable def walkAToD {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (hm : m < k) :
    (intervalNonCentralGraph k).Walk (.a ⟨m, hm⟩) .d :=
  chainToCenter (f := IntervalCounterexampleVert.a)
    (fun h ↦ (intervalNonCentralGraph_adj_iff hk (.a ⟨0, h⟩) .d).mpr trivial)
    (fun m _ ↦ (intervalNonCentralGraph_adj_iff hk _ _).mpr
      (Fin.ne_of_val_ne (Nat.succ_ne_self m))) m hm

private noncomputable def walkBToD {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (hm : m < k) :
    (intervalNonCentralGraph k).Walk (.b ⟨m, hm⟩) .d :=
  chainToCenter (f := IntervalCounterexampleVert.b)
    (fun h ↦ (intervalNonCentralGraph_adj_iff hk (.b ⟨0, h⟩) .d).mpr trivial)
    (fun m _ ↦ (intervalNonCentralGraph_adj_iff hk _ _).mpr
      (Fin.ne_of_val_ne (Nat.succ_ne_self m))) m hm

private noncomputable def walkCToD {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (hm : m < k - 1) :
    (intervalNonCentralGraph k).Walk (.c ⟨m, hm⟩) .d :=
  chainToCenter (f := IntervalCounterexampleVert.c)
    (fun h ↦ (intervalNonCentralGraph_adj_iff hk (.c ⟨0, h⟩) .d).mpr rfl)
    (fun _ _ ↦ (intervalNonCentralGraph_adj_iff hk _ _).mpr (Or.inr rfl)) m hm

private theorem isPath_append_of_inter_eq_singleton {V : Type*} {G : SimpleGraph V} {u v w : V}
    {P₁ : G.Walk u v} {P₂ : G.Walk v w} (h₁ : P₁.IsPath) (h₂ : P₂.IsPath)
    (hinter : ∀ x, x ∈ P₁.support → x ∈ P₂.support → x = v) : (P₁.append P₂).IsPath := by
  cases P₂ with
  | nil => simpa using h₁
  | cons hvw Q =>
    rw [Walk.cons_isPath_iff] at h₂
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨h₁.support_nodup, h₂.1.support_nodup, fun x hx₁ y hyQ hxy ↦ ?_⟩
    subst hxy
    exact h₂.2 (hinter x hx₁ (Walk.support_cons hvw Q ▸ List.mem_cons_of_mem _ hyQ) ▸ hyQ)

/-- The explicit longest path $P = \langle a_{k-1}, \dots, a_0, d, b_0, \dots, b_{k-1} \rangle$ of
length $2k$ in `intervalNonCentralGraph k` ($k \ge 1$). -/
noncomputable def intervalNonCentralLongestPath (k : ℕ) (hk : 1 ≤ k) :
    (intervalNonCentralGraph k).Walk (.a ⟨k - 1, by omega⟩) (.b ⟨k - 1, by omega⟩) :=
  (walkAToD hk (k - 1) (by omega)).append (walkBToD hk (k - 1) (by omega)).reverse

/-- `intervalNonCentralLongestPath k hk` has length $2k$. -/
@[simp]
theorem length_intervalNonCentralLongestPath {k : ℕ} (hk : 1 ≤ k) :
    (intervalNonCentralLongestPath k hk).length = 2 * k := by
  rw [intervalNonCentralLongestPath, Walk.length_append, Walk.length_reverse,
    walkAToD, walkBToD, chainToCenter_length, chainToCenter_length]; omega

/-- `intervalNonCentralLongestPath k hk` is a longest path in `intervalNonCentralGraph k`. -/
theorem isLongestPath_intervalNonCentralLongestPath {k : ℕ} (hk : 1 ≤ k) :
    IsLongestPath (intervalNonCentralGraph k) (intervalNonCentralLongestPath k hk) := by
  have hpathA : (walkAToD hk (k - 1) (by omega)).IsPath :=
    isPath_chainToCenter (fun _ _ h ↦ IntervalCounterexampleVert.a.inj h) (by simp) _ _ _ _
  have hpathB : (walkBToD hk (k - 1) (by omega)).IsPath :=
    isPath_chainToCenter (fun _ _ h ↦ IntervalCounterexampleVert.b.inj h) (by simp) _ _ _ _
  refine ⟨isPath_append_of_inter_eq_singleton hpathA hpathB.reverse fun x hx₁ hx₂ ↦ ?_,
    fun _ _ Q hQ ↦ ?_⟩
  · simp only [Walk.support_reverse, List.mem_reverse, walkAToD, walkBToD,
      mem_support_chainToCenter] at hx₁ hx₂
    rcases hx₁ with rfl | ⟨_, _, rfl⟩
    · rfl
    · rcases hx₂ with h | ⟨_, _, h⟩ <;> cases h
  · rw [length_intervalNonCentralLongestPath]
    exact isPath_length_le_two_mul_of_intervalNonCentralGraph hk hQ

/-- Every longest path in `intervalNonCentralGraph k` ($k \ge 1$) has length $2k$. -/
theorem IsLongestPath.length_eq_of_intervalNonCentralGraph {k : ℕ} (hk : 1 ≤ k)
    {u v : IntervalCounterexampleVert k} {P : (intervalNonCentralGraph k).Walk u v}
    (hP : IsLongestPath (intervalNonCentralGraph k) P) : P.length = 2 * k :=
  le_antisymm (isPath_length_le_two_mul_of_intervalNonCentralGraph hk hP.1)
    (by simpa using hP.2 _ _ _ (isLongestPath_intervalNonCentralLongestPath hk).1)

/-- Every longest path in `intervalNonCentralGraph k` ($k \ge 1$) visits precisely the vertices
outside the `c`-branch (`{a_i} ∪ {d} ∪ {b_i}`). -/
theorem IsLongestPath.walkVertSet_eq_of_intervalNonCentralGraph {k : ℕ} (hk : 1 ≤ k)
    {u v : IntervalCounterexampleVert k} {P : (intervalNonCentralGraph k).Walk u v}
    (hP : IsLongestPath (intervalNonCentralGraph k) P) :
    walkVertSet P = (Set.range IntervalCounterexampleVert.c)ᶜ := by
  have hcard : (walkVertSet P).ncard = 2 * k + 1 := by
    rw [ncard_walkVertSet_of_isPath hP.1, hP.length_eq_of_intervalNonCentralGraph hk]
  rcases walkVertSet_isPath_subset_compl hk hP.1 with hC | hA | hB
  · refine Set.eq_of_subset_of_ncard_le hC ?_ (Set.toFinite _)
    have hc := ncard_compl_range hk (fun _ _ h ↦ IntervalCounterexampleVert.c.inj h)
    omega
  · have hle := Set.ncard_le_ncard hA (Set.toFinite _)
    have ha := ncard_compl_range hk (fun _ _ h ↦ IntervalCounterexampleVert.a.inj h)
    omega
  · have hle := Set.ncard_le_ncard hB (Set.toFinite _)
    have hb := ncard_compl_range hk (fun _ _ h ↦ IntervalCounterexampleVert.b.inj h)
    omega

private def cPotential {k : ℕ} : IntervalCounterexampleVert k → ℕ
  | .c i => i.1 + 1
  | _ => 0

private theorem cPotential_walk_bound {k : ℕ} (hk : 1 ≤ k) :
    ∀ {u v : IntervalCounterexampleVert k} (W : (intervalNonCentralGraph k).Walk u v),
      cPotential u ≤ cPotential v + W.length := by
  intro u v W
  induction W with
  | nil => simp
  | @cons x y _ hxy Q ih =>
    have hpred := (intervalNonCentralGraph_adj_iff hk x y).mp hxy
    have hstep : cPotential x ≤ cPotential y + 1 := by
      cases x with
      | a _ | b _ | d => simp [cPotential]
      | c i =>
        cases y with
        | a _ | b _ => simp [IntervalCounterexampleAdj] at hpred
        | d => simp only [IntervalCounterexampleAdj] at hpred; simp [cPotential, hpred]
        | c j => simp only [IntervalCounterexampleAdj] at hpred; simp only [cPotential]; omega
    rw [Walk.length_cons]; omega

/-- Every longest path of `intervalNonCentralGraph k` ($k \ge 1$) has walk eccentricity $k - 1$. -/
theorem IsLongestPath.walkEccent_eq_of_intervalNonCentralGraph {k : ℕ} (hk : 1 ≤ k)
    {u v : IntervalCounterexampleVert k} {P : (intervalNonCentralGraph k).Walk u v}
    (hP : IsLongestPath (intervalNonCentralGraph k) P) :
    walkEccent (intervalNonCentralGraph k) P = k - 1 := by
  have hset := hP.walkVertSet_eq_of_intervalNonCentralGraph hk
  have hd_mem : (IntervalCounterexampleVert.d : IntervalCounterexampleVert k) ∈
      (Set.range IntervalCounterexampleVert.c)ᶜ := by rintro ⟨_, h⟩; cases h
  apply le_antisymm
  · rw [walkEccent_le_iff]; intro w; rw [hset]
    cases w with
    | a i => exact (distToSet_eq_zero_of_mem (by rintro ⟨_, h⟩; cases h)).le.trans (Nat.zero_le _)
    | b i => exact (distToSet_eq_zero_of_mem (by rintro ⟨_, h⟩; cases h)).le.trans (Nat.zero_le _)
    | d => exact (distToSet_eq_zero_of_mem hd_mem).le.trans (Nat.zero_le _)
    | c i =>
      calc distToSet (intervalNonCentralGraph k) (.c i) (Set.range IntervalCounterexampleVert.c)ᶜ
          ≤ (intervalNonCentralGraph k).dist (.c i) .d := distToSet_le_of_mem hd_mem
        _ ≤ (walkCToD hk i.1 i.2).length := SimpleGraph.dist_le _
        _ = i.1 + 1 := chainToCenter_length _ _ i.1 i.2
        _ ≤ k - 1 := by omega
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · simp
    · rw [le_walkEccent_iff]
      refine ⟨.c ⟨k - 2, by omega⟩, ?_⟩
      rw [hset, le_distToSet_iff ⟨.d, hd_mem⟩]
      intro z hz
      have hz0 : cPotential z = 0 := by
        cases z with
        | a _ | b _ | d => rfl
        | c i => exact absurd ⟨i, rfl⟩ hz
      obtain ⟨W, hWlen⟩ :=
        (connected_intervalNonCentralGraph hk).exists_walk_length_eq_dist (.c ⟨k - 2, by omega⟩) z
      have hpot := cPotential_walk_bound hk W
      rw [hz0, zero_add, hWlen] at hpot
      change (k - 2) + 1 ≤ _ at hpot
      omega

/-- The explicit longest path `intervalNonCentralLongestPath k hk` has walk eccentricity $k - 1$. -/
theorem walkEccent_intervalNonCentralLongestPath {k : ℕ} (hk : 1 ≤ k) :
    walkEccent (intervalNonCentralGraph k) (intervalNonCentralLongestPath k hk) = k - 1 :=
  (isLongestPath_intervalNonCentralLongestPath hk).walkEccent_eq_of_intervalNonCentralGraph hk

/-- The explicit central path $Q = \langle a_{k-1}, \dots, a_0, d, c_0, \dots, c_{k-2} \rangle$ in
`intervalNonCentralGraph k` ($k \ge 2$). -/
noncomputable def intervalNonCentralCentralPath (k : ℕ) (hk : 2 ≤ k) :
    (intervalNonCentralGraph k).Walk (.a ⟨k - 1, by omega⟩) (.c ⟨k - 2, by omega⟩) :=
  (walkAToD (by omega) (k - 1) (by omega)).append (walkCToD (by omega) (k - 2) (by omega)).reverse

/-- `intervalNonCentralCentralPath k hk` is a simple path in `intervalNonCentralGraph k`. -/
theorem isPath_intervalNonCentralCentralPath {k : ℕ} (hk : 2 ≤ k) :
    (intervalNonCentralCentralPath k hk).IsPath := by
  have hk1 : 1 ≤ k := by omega
  have hpathA : (walkAToD hk1 (k - 1) (by omega)).IsPath :=
    isPath_chainToCenter (fun _ _ h ↦ IntervalCounterexampleVert.a.inj h) (by simp) _ _ _ _
  have hpathC : (walkCToD hk1 (k - 2) (by omega)).IsPath :=
    isPath_chainToCenter (fun _ _ h ↦ IntervalCounterexampleVert.c.inj h) (by simp) _ _ _ _
  refine isPath_append_of_inter_eq_singleton hpathA hpathC.reverse fun x hx₁ hx₂ ↦ ?_
  simp only [Walk.support_reverse, List.mem_reverse, walkAToD, walkCToD,
    mem_support_chainToCenter] at hx₁ hx₂
  rcases hx₁ with rfl | ⟨_, _, rfl⟩
  · rfl
  · rcases hx₂ with h | ⟨_, _, h⟩ <;> cases h

/-- The path $Q$ (`intervalNonCentralCentralPath k hk`) has walk eccentricity $1$. -/
theorem walkEccent_intervalNonCentralCentralPath {k : ℕ} (hk : 2 ≤ k) :
    walkEccent (intervalNonCentralGraph k) (intervalNonCentralCentralPath k hk) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hconn := connected_intervalNonCentralGraph hk1
  have hd_mem : IntervalCounterexampleVert.d ∈ (intervalNonCentralCentralPath k hk).support := by
    rw [intervalNonCentralCentralPath, Walk.mem_support_append_iff, walkAToD,
      mem_support_chainToCenter]
    exact Or.inl (Or.inl rfl)
  apply le_antisymm
  · rw [walkEccent_le_iff_exists_mem]; intro w
    cases w with
    | a i =>
      refine ⟨.a i, ?_, by simp⟩
      rw [intervalNonCentralCentralPath, Walk.mem_support_append_iff, walkAToD,
        mem_support_chainToCenter]
      exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)
    | b i =>
      exact ⟨.d, hd_mem, SimpleGraph.dist_le
        (Adj.toWalk ((intervalNonCentralGraph_adj_iff hk1 (.b i) .d).mpr trivial))⟩
    | c i =>
      refine ⟨.c i, ?_, by simp⟩
      rw [intervalNonCentralCentralPath, Walk.mem_support_append_iff, Walk.support_reverse,
        List.mem_reverse, walkCToD, mem_support_chainToCenter]
      exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
    | d => exact ⟨.d, hd_mem, by simp⟩
  · rw [le_walkEccent_iff]; refine ⟨.b ⟨0, hk1⟩, ?_⟩
    have hb_notMem : IntervalCounterexampleVert.b ⟨0, hk1⟩ ∉
        walkVertSet (intervalNonCentralCentralPath k hk) := by
      rw [mem_walkVertSet, intervalNonCentralCentralPath, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse, walkAToD, walkCToD,
        mem_support_chainToCenter, mem_support_chainToCenter]
      rintro ((h | ⟨_, _, h⟩) | (h | ⟨_, _, h⟩)) <;> cases h
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦
      hb_notMem ((distToSet_eq_zero_iff hconn (walkVertSet_nonempty _)).mp h0)

/-- For $k \ge 2$, `intervalNonCentralGraph k` has exact path eccentricity $1$. -/
theorem pathEccent_intervalNonCentralGraph {k : ℕ} (hk : 2 ≤ k) :
    pathEccent (intervalNonCentralGraph k) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hconn := connected_intervalNonCentralGraph hk1
  have hle1 :=
    pathEccent_le_one_of_isIntervalGraph hconn (isIntervalGraph_intervalNonCentralGraph k)
  have hne0 : pathEccent (intervalNonCentralGraph k) ≠ 0 := by
    intro h0
    obtain ⟨u, v, H, hHam⟩ := (pathEccent_eq_zero_iff hconn).mp h0
    rw [Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq] at hHam
    have hlen_le := isPath_length_le_two_mul_of_intervalNonCentralGraph hk1 hHam.2.1
    have hcard := natCard_intervalCounterexampleVert hk1
    omega
  omega

/-- The path $Q$ (`intervalNonCentralCentralPath k hk`) is a central path of
`intervalNonCentralGraph k` ($k \ge 2$). -/
theorem isCentralPath_intervalNonCentralCentralPath {k : ℕ} (hk : 2 ≤ k) :
    IsCentralPath (intervalNonCentralGraph k) (intervalNonCentralCentralPath k hk) :=
  ⟨isPath_intervalNonCentralCentralPath hk,
    (walkEccent_intervalNonCentralCentralPath hk).trans
      (pathEccent_intervalNonCentralGraph hk).symm⟩

/-- For every $k \ge 3$, the connected interval graph `intervalNonCentralGraph k` fails
`HasCentralLongestPaths`: every longest path has eccentricity $k - 1 \ge 2$, whereas the path
eccentricity is $1$. -/
theorem not_hasCentralLongestPaths_intervalNonCentralGraph {k : ℕ} (hk : 3 ≤ k) :
    ¬ HasCentralLongestPaths (intervalNonCentralGraph k) := by
  intro hcentral
  have hk1 : 1 ≤ k := by omega
  have hC := hcentral (intervalNonCentralLongestPath k hk1)
    (isLongestPath_intervalNonCentralLongestPath hk1)
  have hecc := hC.2
  rw [walkEccent_intervalNonCentralLongestPath hk1,
    pathEccent_intervalNonCentralGraph (by omega)] at hecc
  omega

/-- Unbounded-gap corollary: for every target gap $M \in \mathbb{N}$, there exists a finite
connected interval graph of path eccentricity $1$ in which every longest path has eccentricity at
least $1 + M$. -/
theorem exists_isIntervalGraph_longestPath_walkEccent_gap (M : ℕ) :
    ∃ (k : ℕ), 3 ≤ k ∧ (intervalNonCentralGraph k).Connected ∧
      IsIntervalGraph (intervalNonCentralGraph k) ∧
      pathEccent (intervalNonCentralGraph k) = 1 ∧
      ∀ ⦃u v : IntervalCounterexampleVert k⦄ (P : (intervalNonCentralGraph k).Walk u v),
        IsLongestPath (intervalNonCentralGraph k) P →
          pathEccent (intervalNonCentralGraph k) + M ≤
            walkEccent (intervalNonCentralGraph k) P := by
  refine ⟨M + 3, by omega, connected_intervalNonCentralGraph (by omega),
    isIntervalGraph_intervalNonCentralGraph (M + 3),
    pathEccent_intervalNonCentralGraph (by omega), fun _ _ P hP ↦ ?_⟩
  rw [pathEccent_intervalNonCentralGraph (by omega),
    hP.walkEccent_eq_of_intervalNonCentralGraph (by omega)]
  omega

end IntervalCounterexample

/-! ### 3. Proper Interval Graphs, Bertossi's Hamiltonian-Path Theorem, and Longest Paths -/

section ProperIntervalGraphs

variable {V W α : Type*}

/-- `IsProperIntervalRepr G I` states that `I : V → Set α` is an interval representation of `G` in
which no interval is properly contained in another (`∀ u v, ¬ (I u ⊂ I v)`). -/
def IsProperIntervalRepr [LinearOrder α] (G : SimpleGraph V) (I : V → Set α) : Prop :=
  IsIntervalRepr G I ∧ ∀ u v : V, ¬ (I u ⊂ I v)

/-- Definitional expansion of `IsProperIntervalRepr`. -/
theorem isProperIntervalRepr_def [LinearOrder α] (G : SimpleGraph V) (I : V → Set α) :
    IsProperIntervalRepr G I = (IsIntervalRepr G I ∧ ∀ u v : V, ¬ (I u ⊂ I v)) := by rfl

/-- Logical characterization of `IsProperIntervalRepr`. -/
@[simp, grind =]
theorem isProperIntervalRepr_iff [LinearOrder α] {G : SimpleGraph V} {I : V → Set α} :
    IsProperIntervalRepr G I ↔ IsIntervalRepr G I ∧ ∀ u v : V, ¬ (I u ⊂ I v) := Iff.rfl

/-- `IsProperClosedIntervalRepr G l r` states that `(l, r)` is a closed-interval representation of
`G` in which no closed interval `[l u, r u]` is properly contained in another `[l v, r v]`. -/
def IsProperClosedIntervalRepr [LinearOrder α] (G : SimpleGraph V) (l r : V → α) : Prop :=
  IsClosedIntervalRepr G l r ∧ ∀ u v : V, ¬ (Set.Icc (l u) (r u) ⊂ Set.Icc (l v) (r v))

/-- Definitional expansion of `IsProperClosedIntervalRepr`. -/
theorem isProperClosedIntervalRepr_def [LinearOrder α] (G : SimpleGraph V) (l r : V → α) :
    IsProperClosedIntervalRepr G l r =
      (IsClosedIntervalRepr G l r ∧ ∀ u v : V, ¬ (Set.Icc (l u) (r u) ⊂ Set.Icc (l v) (r v))) := by
  rfl

/-- Logical characterization of `IsProperClosedIntervalRepr`. -/
@[simp, grind =]
theorem isProperClosedIntervalRepr_iff [LinearOrder α] {G : SimpleGraph V} {l r : V → α} :
    IsProperClosedIntervalRepr G l r ↔
      IsClosedIntervalRepr G l r ∧ ∀ u v : V, ¬ (Set.Icc (l u) (r u) ⊂ Set.Icc (l v) (r v)) :=
  Iff.rfl

/-- Every proper closed-interval representation is a proper interval representation. -/
theorem IsProperClosedIntervalRepr.isProperIntervalRepr [LinearOrder α] {G : SimpleGraph V}
    {l r : V → α} (h : IsProperClosedIntervalRepr G l r) :
    IsProperIntervalRepr G (fun v ↦ Set.Icc (l v) (r v)) := ⟨h.1.isIntervalRepr, h.2⟩

/-- Monotonicity transfer for proper closed-interval representations: if `l u ≤ l v`, then
`r u ≤ r v`. -/
theorem IsProperClosedIntervalRepr.right_le_of_left_le [LinearOrder α] {G : SimpleGraph V}
    {l r : V → α} (h : IsProperClosedIntervalRepr G l r) {u v : V} (hlu : l u ≤ l v) :
    r u ≤ r v := by
  by_contra! hrv
  refine h.2 v u (Set.ssubset_iff_subset_ne.mpr ⟨Set.Icc_subset_Icc hlu hrv.le, fun heq ↦ ?_⟩)
  have hmem : r u ∈ Set.Icc (l v) (r v) := heq.symm ▸ ⟨h.1.le u, le_rfl⟩
  exact hrv.not_ge hmem.2

/-- On a finite vertex type, admitting a proper closed-interval representation in `α` is equivalent
to admitting an arbitrary proper order-connected interval representation in `α`. -/
theorem exists_isProperClosedIntervalRepr_iff_exists_isProperIntervalRepr [Finite V]
    [LinearOrder α] {G : SimpleGraph V} :
    (∃ l r : V → α, IsProperClosedIntervalRepr G l r) ↔
      ∃ I : V → Set α, IsProperIntervalRepr G I := by
  refine ⟨fun ⟨l, r, h⟩ ↦ ⟨_, h.isProperIntervalRepr⟩, fun ⟨I, hI, hprop⟩ ↦ ?_⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P₁ : Finset (V × V) := Finset.univ.filter fun p ↦ (I p.1 ∩ I p.2).Nonempty
  let S₁ : Finset α := P₁.attach.image fun p ↦ (Finset.mem_filter.mp p.2).2.some
  let P₂ : Finset (V × V) := Finset.univ.filter fun p ↦ (I p.1 \ I p.2).Nonempty
  let S₂ : Finset α := P₂.attach.image fun p ↦ (Finset.mem_filter.mp p.2).2.some
  let S : Finset α := S₁ ∪ S₂
  have hmem_inter {u v : V} (huv : (I u ∩ I v).Nonempty) : ∃ x ∈ S, x ∈ I u ∧ x ∈ I v := by
    have hp : (u, v) ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    exact ⟨(Finset.mem_filter.mp hp).2.some, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨(u, v), hp⟩, Finset.mem_attach _ _, rfl⟩),
      (Finset.mem_filter.mp hp).2.some_mem⟩
  have hmem_diff {u v : V} (huv : (I u \ I v).Nonempty) : ∃ y ∈ S, y ∈ I u ∧ y ∉ I v := by
    have hp : (u, v) ∈ P₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    exact ⟨(Finset.mem_filter.mp hp).2.some, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨(u, v), hp⟩, Finset.mem_attach _ _, rfl⟩),
      (Finset.mem_filter.mp hp).2.some_mem⟩
  let Sv : V → Finset α := fun v ↦ S.filter (· ∈ I v)
  have hSv (v : V) : (Sv v).Nonempty := by
    obtain ⟨x, hxS, hxv, -⟩ := hmem_inter (by simpa using hI.nonempty v : (I v ∩ I v).Nonempty)
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxv⟩⟩
  let l : V → α := fun v ↦ (Sv v).min' (hSv v)
  let r : V → α := fun v ↦ (Sv v).max' (hSv v)
  have hsub (v : V) : Set.Icc (l v) (r v) ⊆ I v :=
    (hI.ordConnected v).out (Finset.mem_filter.mp ((Sv v).min'_mem (hSv v))).2
      (Finset.mem_filter.mp ((Sv v).max'_mem (hSv v))).2
  have hclosed : IsClosedIntervalRepr G l r := by
    refine ⟨fun v ↦ (Sv v).min'_le _ ((Sv v).max'_mem (hSv v)), fun u v hne ↦ ⟨?_, ?_⟩⟩
    · intro hadj
      obtain ⟨x, hxS, hxu, hxv⟩ := hmem_inter (hI.inter_nonempty_of_adj hadj)
      have hxu' : x ∈ Sv u := Finset.mem_filter.mpr ⟨hxS, hxu⟩
      have hxv' : x ∈ Sv v := Finset.mem_filter.mpr ⟨hxS, hxv⟩
      exact ⟨x, ⟨(Sv u).min'_le x hxu', (Sv u).le_max' x hxu'⟩,
        ⟨(Sv v).min'_le x hxv', (Sv v).le_max' x hxv'⟩⟩
    · rintro ⟨x, hxu, hxv⟩; exact (hI.adj_iff hne).mpr ⟨x, hsub u hxu, hsub v hxv⟩
  refine ⟨l, r, hclosed, fun u v hss ↦ ?_⟩
  by_cases huv_sub : I u ⊆ I v
  · have heq_I : I u = I v := huv_sub.eq_of_not_ssubset (hprop u v)
    have hlu_eq : l u = l v := le_antisymm
      ((Sv u).min'_le _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ((Sv v).min'_mem (hSv v))).1,
          heq_I ▸ (Finset.mem_filter.mp ((Sv v).min'_mem (hSv v))).2⟩))
      ((Sv v).min'_le _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ((Sv u).min'_mem (hSv u))).1,
          heq_I ▸ (Finset.mem_filter.mp ((Sv u).min'_mem (hSv u))).2⟩))
    have hru_eq : r u = r v := le_antisymm
      ((Sv v).le_max' _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ((Sv u).max'_mem (hSv u))).1,
          heq_I ▸ (Finset.mem_filter.mp ((Sv u).max'_mem (hSv u))).2⟩))
      ((Sv u).le_max' _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ((Sv v).max'_mem (hSv v))).1,
          heq_I ▸ (Finset.mem_filter.mp ((Sv v).max'_mem (hSv v))).2⟩))
    exact hss.ne (by rw [hlu_eq, hru_eq])
  · obtain ⟨y, hyS, hyu, hy_not_v⟩ := hmem_diff (Set.nonempty_iff_ne_empty.mpr
      (fun hempty ↦ huv_sub (Set.sdiff_eq_empty.mp hempty)))
    have hySv : y ∈ Sv u := Finset.mem_filter.mpr ⟨hyS, hyu⟩
    exact hy_not_v (hsub v (hss.subset ⟨(Sv u).min'_le y hySv, (Sv u).le_max' y hySv⟩))

/-- A graph `G` is a **proper interval graph** if it admits an interval representation in
$\mathbb{R}$ in which no interval is properly contained in another interval. -/
def IsProperIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ I : V → Set ℝ, IsProperIntervalRepr G I

/-- Definitional expansion of `IsProperIntervalGraph`. -/
theorem isProperIntervalGraph_def (G : SimpleGraph V) :
    IsProperIntervalGraph G = ∃ I : V → Set ℝ, IsProperIntervalRepr G I := by rfl

/-- Logical characterization of `IsProperIntervalGraph`. -/
@[simp, grind =]
theorem isProperIntervalGraph_iff {G : SimpleGraph V} :
    IsProperIntervalGraph G ↔ ∃ I : V → Set ℝ, IsProperIntervalRepr G I := Iff.rfl

/-- On finite graphs, `IsProperIntervalGraph G` is equivalent to admitting a proper closed-interval
representation in $\mathbb{R}$. -/
theorem isProperIntervalGraph_iff_exists_isProperClosedIntervalRepr [Finite V]
    {G : SimpleGraph V} :
    IsProperIntervalGraph G ↔ ∃ l r : V → ℝ, IsProperClosedIntervalRepr G l r :=
  exists_isProperClosedIntervalRepr_iff_exists_isProperIntervalRepr.symm

/-- Every proper interval graph is an interval graph. -/
theorem IsProperIntervalGraph.isIntervalGraph {G : SimpleGraph V} (h : IsProperIntervalGraph G) :
    IsIntervalGraph G := by obtain ⟨I, hI, _⟩ := h; exact hI.isIntervalGraph

/-- Every proper interval graph is AT-free. -/
theorem IsProperIntervalGraph.isATFree {G : SimpleGraph V} (h : IsProperIntervalGraph G) :
    IsATFree G := isATFree_of_isIntervalGraph h.isIntervalGraph

/-- Graph embeddings pull back proper interval graph structure. -/
theorem isProperIntervalGraph_of_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hH : IsProperIntervalGraph H) : IsProperIntervalGraph G := by
  obtain ⟨I, hI, hprop⟩ := hH
  exact ⟨I ∘ f, PaperLib.Combinatorics.IntervalGraph.Embedding.isIntervalRepr f hI,
    fun u v ↦ hprop (f u) (f v)⟩

/-- Induced subgraphs of proper interval graphs are proper interval graphs. -/
theorem IsProperIntervalGraph.induce {G : SimpleGraph V} (hG : IsProperIntervalGraph G)
    (S : Set V) : IsProperIntervalGraph (G.induce S) :=
  isProperIntervalGraph_of_embedding (SimpleGraph.Embedding.induce S) hG

/-- Graph isomorphisms preserve `IsProperIntervalGraph`. -/
theorem iso_isProperIntervalGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsProperIntervalGraph G ↔ IsProperIntervalGraph H :=
  ⟨isProperIntervalGraph_of_embedding e.symm.toEmbedding,
    isProperIntervalGraph_of_embedding e.toEmbedding⟩

/-- The unit interval graph on `V` associated to left endpoints `l : V → ℝ`, given by closed unit
intervals `[l v, l v + 1]`. -/
noncomputable def unitIntervalGraph (l : V → ℝ) : SimpleGraph V :=
  closedIntervalGraph l (fun v ↦ l v + 1)

/-- A graph `G` is a **unit interval graph** if it is the intersection graph of closed unit
intervals `[l v, l v + 1]` in $\mathbb{R}$. -/
def IsUnitIntervalGraph (G : SimpleGraph V) : Prop :=
  ∃ l : V → ℝ, G = unitIntervalGraph l

/-- Every unit interval graph is a proper interval graph. -/
theorem isProperIntervalGraph_of_isUnitIntervalGraph {G : SimpleGraph V}
    (hU : IsUnitIntervalGraph G) : IsProperIntervalGraph G := by
  obtain ⟨l, rfl⟩ := hU
  have hclosed := isClosedIntervalRepr_closedIntervalGraph (l := l) (r := fun v ↦ l v + 1)
    fun v ↦ by linarith
  refine ⟨_, hclosed.isIntervalRepr, fun u v hss ↦ ?_⟩
  have h1 : l v ≤ l u := (hss.subset ⟨le_rfl, by linarith⟩).1
  have h2 : l u + 1 ≤ l v + 1 := (hss.subset ⟨by linarith, le_rfl⟩).2
  exact hss.ne (by rw [show l u = l v by linarith])

private noncomputable def finChainWalk {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (e : Fin n ≃ V)
    (hadj : ∀ (m : ℕ) (hm : m + 1 < n), G.Adj (e ⟨m, Nat.lt_of_succ_lt hm⟩) (e ⟨m + 1, hm⟩)) :
    (m : ℕ) → (hm : m < n) → G.Walk (e ⟨m, hm⟩) (e ⟨0, hn⟩)
  | 0, _ => Walk.nil
  | m + 1, hm => Walk.cons (hadj m hm).symm (finChainWalk hn e hadj m (Nat.lt_of_succ_lt hm))

private theorem mem_support_finChainWalk {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (e : Fin n ≃ V)
    (hadj : ∀ (m : ℕ) (hm : m + 1 < n), G.Adj (e ⟨m, Nat.lt_of_succ_lt hm⟩) (e ⟨m + 1, hm⟩))
    (m : ℕ) (hm : m < n) (v : V) :
    v ∈ (finChainWalk hn e hadj m hm).support ↔ (e.symm v).1 ≤ m := by
  induction m with
  | zero =>
    simp only [finChainWalk, Walk.support_nil, List.mem_singleton, Nat.le_zero]
    refine ⟨fun hv ↦ by subst hv; simp, fun h0 ↦ ?_⟩
    simpa using congrArg e (Fin.ext h0 : e.symm v = ⟨0, hn⟩)
  | succ m ih =>
    simp only [finChainWalk, Walk.support_cons, List.mem_cons, ih (Nat.lt_of_succ_lt hm)]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hle)
      · simp
      · omega
    · intro hle
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · left; simpa using congrArg e (Fin.ext heq : e.symm v = ⟨m + 1, hm⟩)
      · exact Or.inr (by omega)

private theorem isPath_finChainWalk {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (e : Fin n ≃ V)
    (hadj : ∀ (m : ℕ) (hm : m + 1 < n), G.Adj (e ⟨m, Nat.lt_of_succ_lt hm⟩) (e ⟨m + 1, hm⟩))
    (m : ℕ) (hm : m < n) : (finChainWalk hn e hadj m hm).IsPath := by
  induction m with
  | zero => exact Walk.IsPath.nil
  | succ m ih =>
    rw [finChainWalk, Walk.cons_isPath_iff, mem_support_finChainWalk]
    exact ⟨ih (Nat.lt_of_succ_lt hm), by simp⟩

/-- **Bertossi's Hamiltonian-path theorem**: every finite connected proper interval graph admits a
Hamiltonian path. -/
theorem bertossi_exists_isHamiltonian_walk_of_isProperIntervalGraph [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hprop : IsProperIntervalGraph G) :
    ∃ (u v : V) (P : G.Walk u v), P.IsHamiltonian := by
  obtain ⟨l, r, hproper⟩ :=
    (isProperIntervalGraph_iff_exists_isProperClosedIntervalRepr (G := G)).mp hprop
  let _ : Fintype V := Fintype.ofFinite V
  let n : ℕ := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr hconn.nonempty
  let e₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let e : Fin n ≃ V := (Tuple.sort (l ∘ e₀)).trans e₀
  have hl_mono : Monotone (l ∘ e) := Tuple.monotone_sort (l ∘ e₀)
  have hr_mono : Monotone (r ∘ e) := fun _ _ hij ↦ hproper.right_le_of_left_le (hl_mono hij)
  have hadj_step : ∀ (m : ℕ) (hm : m + 1 < n),
      G.Adj (e ⟨m, Nat.lt_of_succ_lt hm⟩) (e ⟨m + 1, hm⟩) := by
    intro m hm; by_contra hnot_adj
    have hne : e ⟨m, Nat.lt_of_succ_lt hm⟩ ≠ e ⟨m + 1, hm⟩ := e.injective.ne (by simp [Fin.ext_iff])
    have hgap : r (e ⟨m, Nat.lt_of_succ_lt hm⟩) < l (e ⟨m + 1, hm⟩) := by
      by_contra! hle
      have hl_le : l (e ⟨m, Nat.lt_of_succ_lt hm⟩) ≤ r (e ⟨m + 1, hm⟩) :=
        (hl_mono (Fin.mk_le_mk.mpr (Nat.le_succ m))).trans (hproper.1.le _)
      exact hnot_adj ((hproper.1.adj_iff_le hne).mpr ⟨hl_le, hle⟩)
    have hcut : ∀ {x y : V}, G.Adj x y → (e.symm x).1 ≤ m → (e.symm y).1 ≤ m := by
      intro x y hxy hxm; by_contra! hym
      have hrx : r x ≤ r (e ⟨m, Nat.lt_of_succ_lt hm⟩) := by
        simpa [Function.comp_apply] using
          hr_mono (a := e.symm x) (b := ⟨m, Nat.lt_of_succ_lt hm⟩) (Fin.mk_le_mk.mpr hxm)
      have hly : l (e ⟨m + 1, hm⟩) ≤ l y := by
        simpa [Function.comp_apply] using
          hl_mono (a := ⟨m + 1, hm⟩) (b := e.symm y) (Fin.mk_le_mk.mpr hym)
      have hxy_le := ((hproper.1.adj_iff_le hxy.ne).mp hxy).2
      linarith
    have hwalk_cut : ∀ {x y : V} (W : G.Walk x y), (e.symm x).1 ≤ m → (e.symm y).1 ≤ m := by
      intro x y W hx; induction W with
      | nil => exact hx
      | cons hxy _ ih => exact ih (hcut hxy hx)
    obtain ⟨W⟩ := hconn (e ⟨m, Nat.lt_of_succ_lt hm⟩) (e ⟨m + 1, hm⟩)
    exact absurd (hwalk_cut W (by simp)) (by simp)
  refine ⟨e ⟨0, hn⟩, e ⟨n - 1, by omega⟩, (finChainWalk hn e hadj_step (n - 1) (by omega)).reverse,
    Walk.IsPath.isHamiltonian_of_mem ?_ ?_⟩
  · exact (isPath_finChainWalk hn e hadj_step (n - 1) (by omega)).reverse
  · intro w
    simp only [Walk.support_reverse, List.mem_reverse, mem_support_finChainWalk]
    have hlt := (e.symm w).2; omega

/-- Every finite connected proper interval graph has path eccentricity $0$. -/
theorem pathEccent_eq_zero_of_isProperIntervalGraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hprop : IsProperIntervalGraph G) : pathEccent G = 0 := by
  classical
  exact (pathEccent_eq_zero_iff hconn).mpr
    (bertossi_exists_isHamiltonian_walk_of_isProperIntervalGraph hconn hprop)

/-- In every finite connected proper interval graph, every longest path is a central path. -/
theorem cor_longest_properinterval [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hprop : IsProperIntervalGraph G) : HasCentralLongestPaths G := by
  classical
  exact hasCentralLongestPaths_of_exists_isHamiltonian hconn
    (bertossi_exists_isHamiltonian_walk_of_isProperIntervalGraph hconn hprop)

/-- Direct path-level form of `cor_longest_properinterval`: every longest path in a finite
connected proper interval graph is a central path. -/
theorem IsLongestPath.isCentralPath_of_isProperIntervalGraph [Finite V] {G : SimpleGraph V}
    {u v : V} {P : G.Walk u v} (hP : IsLongestPath G P) (hconn : G.Connected)
    (hprop : IsProperIntervalGraph G) : IsCentralPath G P :=
  cor_longest_properinterval hconn hprop P hP

/-- Every finite connected unit interval graph satisfies `HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isUnitIntervalGraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hU : IsUnitIntervalGraph G) : HasCentralLongestPaths G :=
  cor_longest_properinterval hconn (isProperIntervalGraph_of_isUnitIntervalGraph hU)

/-- For $k \ge 3$, the interval graph counterexample `intervalNonCentralGraph k` is not a proper
interval graph. -/
theorem not_isProperIntervalGraph_intervalNonCentralGraph {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsProperIntervalGraph (intervalNonCentralGraph k) :=
  fun hprop ↦ not_hasCentralLongestPaths_intervalNonCentralGraph hk
    (cor_longest_properinterval (connected_intervalNonCentralGraph (by omega)) hprop)

/-- The claw graph $K_{1,3}$ is not a proper interval graph. -/
theorem not_isProperIntervalGraph_claw :
    ¬ IsProperIntervalGraph (completeBipartiteGraph (Fin 1) (Fin 3)) := by
  intro hprop
  have hconn : (completeBipartiteGraph (Fin 1) (Fin 3)).Connected := by
    refine Connected.of_isUniversal (v := Sum.inl 0) fun w hw ↦ ?_
    rcases w with i | _
    · fin_cases i; exact absurd rfl hw
    · simp
  have h0 := pathEccent_eq_zero_of_isProperIntervalGraph hconn hprop
  rw [pathEccent_claw] at h0
  exact one_ne_zero h0

end ProperIntervalGraphs

end Papers.arxiv_2202_02599
