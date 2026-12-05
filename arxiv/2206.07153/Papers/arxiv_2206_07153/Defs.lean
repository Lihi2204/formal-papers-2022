module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Exoo, "A Mixed Graph Achieving A
   Moore-like Bound", arXiv:2206.07153, https://arxiv.org/abs/2206.07153. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.MixedCage
public import PaperLib.Combinatorics.SimpleGraph.DegreeDiameter

/-!
# Definitions for Mixed Cages and the AHM Bound

This module formalizes the definitions of regular mixed graphs, $(r, z, g)$-graphs, mixed cages,
the minimum order function $f(r, z, g)$, Equation (1), and the AHM lower-bound sum from Section 1
of Geoffrey Exoo, *"A Mixed Graph Achieving a Moore-like Bound"* (`arXiv:2206.07153v1`).

All mixed-cage predicates and the minimum cage order function are defined directly on the
canonical `PaperLib` carriers `MixedGraph` (`PaperLib.Combinatorics.MixedGraph.Basic`),
`MixedGraph.IsMixedRegular`, `MixedGraph.IsMixedRegularOfGirth`,
`MixedGraph.ExistsMixedRegularGirthOfOrder`, `MixedGraph.IsMixedCage`, and
`MixedGraph.mixedCageOrder` (`PaperLib.Combinatorics.MixedGraph.MixedCage`), translating the
paper's parameter ordering $(r, z, g)$ (undirected degree $r$, out-degree $z$, girth $g$) to the
library's `(z r g)` convention.

## Main declarations

- `Papers.arxiv_2206_07153.IsRegularParams`,
  `Papers.arxiv_2206_07153.IsRegularParams.inArcDegree_eq`,
  `Papers.arxiv_2206_07153.isRegularParams_iff_isMixedRegular`:
  nonempty finite mixed graphs whose undirected, outgoing, and incoming degrees are constant,
  proved equivalent via directed handshaking to `Nonempty V ∧ X.IsMixedRegular z r`.
- `Papers.arxiv_2206_07153.IsRZG`, `Papers.arxiv_2206_07153.ExistsRZGOrder`,
  `Papers.arxiv_2206_07153.mixedCageOrder`, `Papers.arxiv_2206_07153.IsMixedCage`:
  transparent abbreviations for the canonical `MixedGraph.MixedCage` definitions in `(r, z, g)`
  parameter order.
- `Papers.arxiv_2206_07153.ahmBound`, `Papers.arxiv_2206_07153.ahmBound_three_six`,
  `Papers.arxiv_2206_07153.ahmBound_six_six`,
  `Papers.arxiv_2206_07153.mul_mooreBoundOdd_eq_sub_two`,
  `Papers.arxiv_2206_07153.mooreBoundOdd_rat_eq_div`,
  `Papers.arxiv_2206_07153.moore_bound_degree_diameter`,
  `Papers.arxiv_2206_07153.moore_bound_degree_diameter_rat`:
  the AHM lower-bound sum $\sum_{i=0}^{g-1} n(r, \min(i, g - i - 1))$, algebraic identities
  linking `SimpleGraph.mooreBoundOdd` to $(r(r - 1)^d - 2) / (r - 2)$, and the degree/diameter
  Moore upper bound recalled from `PaperLib.Combinatorics.SimpleGraph.DegreeDiameter`.

## Source correspondence

- `note.tex` (`arXiv:2206.07153v1`, Section 1, lines 56–112):
  - Regular mixed graph, $(r, z, g)$-graph, $(r, z, g)$-cage, and $f(r, z, g)$ (lines 56–79).
  - Algebraic Moore-tree order formula (Equation (1), line 86) and AHM bound sum (line 109).
  - Numerical evaluations `30` for `(3, 1, 6)` (line 122) and `90` for `(6, 1, 6)` (line 164).

## Formalization notes

- Equation (1) in `note.tex` (lines 83–87) states the degree/diameter Moore bound with `≥` rather
  than `≤`; the sharp upper bound is recalled in `moore_bound_degree_diameter` and
  `moore_bound_degree_diameter_rat` (and the $K_{3,3}$ counterexample to `≥` is in `Cage316.lean`).
  The Moore tree of depth `d` summed in Theorem 1 (line 109) has order
  `SimpleGraph.mooreBoundOdd r d = 1 + r * ∑ k ∈ Finset.range d, (r - 1)^k`, agreeing with
  `(r * (r - 1)^d - 2) / (r - 2)` for `r ≥ 3` and remaining defined for `r ≤ 2`.
-/

public section

open Finset Function

namespace Papers.arxiv_2206_07153

/-! ### 1. Regular Mixed Graphs, `(r, z, g)`-Graphs, and Mixed Cages -/

section Definitions

variable {V : Type*}

/-- A nonempty finite mixed graph `X` is `(r, z)`-regular in the literal sense of `note.tex`
(lines 62–63) if every vertex has undirected degree `r`, outgoing arc degree `z`, and a constant
incoming arc degree `z'`. -/
def IsRegularParams [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (r z : ℕ) : Prop :=
  Nonempty V ∧
    (∀ v : V, X.digonDegree v = r) ∧
    (∀ v : V, X.outArcDegree v = z) ∧
    ∃ z' : ℕ, ∀ v : V, X.inArcDegree v = z'

/-- Definitional unfolding of `IsRegularParams`. -/
lemma isRegularParams_def [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (r z : ℕ) :
    IsRegularParams X r z =
      (Nonempty V ∧
        (∀ v : V, X.digonDegree v = r) ∧
        (∀ v : V, X.outArcDegree v = z) ∧
        ∃ z' : ℕ, ∀ v : V, X.inArcDegree v = z') := by rfl

/-- In any `(r, z)`-regular finite nonempty mixed graph, constant incoming arc degree necessarily
equals `z` by the directed handshaking identity. -/
theorem IsRegularParams.inArcDegree_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {r z : ℕ}
    (h : IsRegularParams X r z) (v : V) : X.inArcDegree v = z := by
  rcases h with ⟨hne, _, hout, z', hin⟩
  have hsum : ∑ u : V, X.inArcDegree u = ∑ u : V, X.outArcDegree u := by
    rw [X.sum_inArcDegree_eq_arcCount, X.sum_outArcDegree_eq_arcCount]
  simp_rw [hin, hout, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
  have hz : z' = z := Nat.eq_of_mul_eq_mul_left hpos hsum
  exact hz ▸ hin v

/-- Characterization of `IsRegularParams` in terms of the canonical `MixedGraph.IsMixedRegular`. -/
theorem isRegularParams_iff_isMixedRegular [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {r z : ℕ} :
    IsRegularParams X r z ↔ Nonempty V ∧ X.IsMixedRegular z r := by
  rw [MixedGraph.isMixedRegular_iff]
  constructor
  · intro h
    exact ⟨h.1, fun v ↦ ⟨h.inArcDegree_eq v, h.2.2.1 v, h.2.1 v⟩⟩
  · rintro ⟨hne, hreg⟩
    exact ⟨hne, fun v ↦ (hreg v).2.2, fun v ↦ (hreg v).2.1, z, fun v ↦ (hreg v).1⟩

/-- Characterization of `IsRegularParams` with explicit `inArcDegree = z`. -/
theorem isRegularParams_iff [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {r z : ℕ} :
    IsRegularParams X r z ↔
      Nonempty V ∧
        (∀ v : V, X.digonDegree v = r) ∧
        (∀ v : V, X.outArcDegree v = z) ∧
        (∀ v : V, X.inArcDegree v = z) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.inArcDegree_eq⟩,
    fun ⟨hne, hd, ho, hi⟩ ↦ ⟨hne, hd, ho, z, hi⟩⟩

/-- An `(r, z, g)`-graph in the `(r, z, g)` parameter convention of `note.tex`: a nonempty finite
mixed graph satisfying `MixedGraph.IsMixedRegularOfGirth z r g`. -/
abbrev IsRZG [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (r z g : ℕ) : Prop :=
  Nonempty V ∧ X.IsMixedRegularOfGirth z r g

/-- Existence of an `(r, z, g)`-graph of order `n`, delegating to the canonical
`MixedGraph.ExistsMixedRegularGirthOfOrder z r g n`. -/
abbrev ExistsRZGOrder (r z g n : ℕ) : Prop :=
  MixedGraph.ExistsMixedRegularGirthOfOrder z r g n

/-- The minimum order $f(r, z, g)$ of an `(r, z, g)`-graph, delegating to the canonical
`MixedGraph.mixedCageOrder z r g`. -/
noncomputable abbrev mixedCageOrder (r z g : ℕ) : ℕ :=
  MixedGraph.mixedCageOrder z r g

/-- An `(r, z, g)`-cage: a nonempty finite `(r, z, g)`-graph of minimum possible order, delegating
to the canonical `MixedGraph.IsMixedCage X z r g`. -/
abbrev IsMixedCage [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (r z g : ℕ) : Prop :=
  X.IsMixedCage z r g

/-- Characterization of `IsRZG` in terms of `IsRegularParams` and `mixedGirth`. -/
theorem isRZG_iff_isRegularParams [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {r z g : ℕ} :
    IsRZG X r z g ↔ IsRegularParams X r z ∧ X.mixedGirth = g := by
  rw [IsRZG, MixedGraph.isMixedRegularOfGirth_iff, isRegularParams_iff_isMixedRegular]
  tauto

/-- For `g ≠ 0`, an `(r, z, g)`-graph satisfies `X.mixedEgirth = g`. -/
theorem IsRZG.mixedEgirth_eq [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {r z g : ℕ}
    (h : IsRZG X r z g) (hg : g ≠ 0) : X.mixedEgirth = g :=
  (MixedGraph.mixedGirth_eq_iff_mixedEgirth_eq hg).mp h.2.mixedGirth_eq

/-- Every `(r, z, g)`-graph with `0 < z` has `3 ≤ g` and `X.mixedEgirth = g`. -/
theorem IsRZG.three_le_girth_of_pos [Fintype V] {X : MixedGraph V}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {r z g : ℕ}
    (h : IsRZG X r z g) (hz : 0 < z) : 3 ≤ g := by
  have : Nonempty V := h.1
  exact h.2.three_le_girth_of_pos_arc hz

end Definitions

/-! ### 2. The AHM Bound Sum and Equation (1) Identities -/

section AHMSum

/-- The AHM lower-bound sum $\sum_{i=0}^{g-1} n(r, \min(i, g - i - 1))$ where $n(r, d)$ is
`SimpleGraph.mooreBoundOdd r d`. -/
@[expose] def ahmBound (r g : ℕ) : ℕ :=
  ∑ i ∈ Finset.range g, SimpleGraph.mooreBoundOdd r (min i (g - 1 - i))

/-- Definitional unfolding of `ahmBound`. -/
lemma ahmBound_def (r g : ℕ) :
    ahmBound r g = ∑ i ∈ Finset.range g, SimpleGraph.mooreBoundOdd r (min i (g - 1 - i)) := rfl

/-- Evaluation of the AHM bound for `(r, g) = (3, 6)`: `1 + 4 + 10 + 10 + 4 + 1 = 30`. -/
@[simp] theorem ahmBound_three_six : ahmBound 3 6 = 30 := by decide

/-- Evaluation of the AHM bound for `(r, g) = (6, 6)`: `1 + 7 + 37 + 37 + 7 + 1 = 90`. -/
@[simp] theorem ahmBound_six_six : ahmBound 6 6 = 90 := by decide

/-- Monotonicity of `ahmBound` in the undirected degree `r`. -/
theorem ahmBound_mono_left {r₁ r₂ g : ℕ} (hr : r₁ ≤ r₂) :
    ahmBound r₁ g ≤ ahmBound r₂ g := by
  rw [ahmBound_def, ahmBound_def]
  exact Finset.sum_le_sum fun i _ ↦ SimpleGraph.mooreBoundOdd_mono hr le_rfl

private lemma mul_mooreBoundOdd_add_two {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    (r - 2) * SimpleGraph.mooreBoundOdd r d + 2 = r * (r - 1) ^ d := by
  induction d with
  | zero =>
    simp only [SimpleGraph.mooreBoundOdd_zero_right, mul_one, pow_zero]
    omega
  | succ n ih =>
    rw [SimpleGraph.mooreBoundOdd_succ, mul_add]
    calc (r - 2) * SimpleGraph.mooreBoundOdd r n + (r - 2) * (r * (r - 1) ^ n) + 2
        = ((r - 2) * SimpleGraph.mooreBoundOdd r n + 2) + (r - 2) * (r * (r - 1) ^ n) := by
            ring
      _ = r * (r - 1) ^ n + (r - 2) * (r * (r - 1) ^ n) := by rw [ih]
      _ = (1 + (r - 2)) * (r * (r - 1) ^ n) := by ring
      _ = (r - 1) * (r * (r - 1) ^ n) := by rw [show 1 + (r - 2) = r - 1 by omega]
      _ = r * (r - 1) ^ (n + 1) := by rw [pow_succ]; ring

/-- Natural-number identity equating `(r - 2) * SimpleGraph.mooreBoundOdd r d` with
`r * (r - 1) ^ d - 2` for `2 ≤ r`. -/
theorem mul_mooreBoundOdd_eq_sub_two {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    (r - 2) * SimpleGraph.mooreBoundOdd r d = r * (r - 1) ^ d - 2 := by
  have h := mul_mooreBoundOdd_add_two hr d
  omega

/-- Rational closed form `(SimpleGraph.mooreBoundOdd r d : ℚ) = (r * (r - 1)^d - 2) / (r - 2)`
for `3 ≤ r`. -/
theorem mooreBoundOdd_rat_eq_div {r : ℕ} (hr : 3 ≤ r) (d : ℕ) :
    (SimpleGraph.mooreBoundOdd r d : ℚ) =
      ((r : ℚ) * ((r : ℚ) - 1) ^ d - 2) / ((r : ℚ) - 2) := by
  have hne : (r : ℚ) - 2 ≠ 0 := by
    have : (3 : ℚ) ≤ r := by exact_mod_cast hr
    linarith
  have hnat := mul_mooreBoundOdd_add_two (show 2 ≤ r by omega) d
  have hq : (SimpleGraph.mooreBoundOdd r d : ℚ) * ((r : ℚ) - 2) =
      (r : ℚ) * ((r : ℚ) - 1) ^ d - 2 := by
    have hr2 : (2 : ℕ) ≤ r := by omega
    have hr1 : (1 : ℕ) ≤ r := by omega
    have hq0 : ((r - 2 : ℕ) : ℚ) * (SimpleGraph.mooreBoundOdd r d : ℚ) + 2 =
        (r : ℚ) * ((r - 1 : ℕ) : ℚ) ^ d := by exact_mod_cast hnat
    rw [Nat.cast_sub hr2, Nat.cast_sub hr1, Nat.cast_ofNat, Nat.cast_one] at hq0
    linarith
  exact eq_div_of_mul_eq hne hq

/-- **Equation (1) (repaired upper bound)**: every finite connected `r`-regular simple graph of
diameter at most `d` has order at most `SimpleGraph.mooreBoundOdd r d` (recalled from
`PaperLib.Combinatorics.SimpleGraph.DegreeDiameter`). -/
theorem moore_bound_degree_diameter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {r d : ℕ}
    (hreg : G.IsRegularOfDegree r) (hd : G.diam ≤ d) :
    Fintype.card V ≤ SimpleGraph.mooreBoundOdd r d :=
  SimpleGraph.card_le_mooreBoundOdd_of_isRegularOfDegree G hconn hreg le_rfl hd

/-- **Equation (1) (repaired rational form for `3 ≤ r`)**: every finite connected `r`-regular
simple graph of diameter at most `d` has order at most `(r * (r - 1)^d - 2) / (r - 2)`. -/
theorem moore_bound_degree_diameter_rat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {r d : ℕ} (hr : 3 ≤ r)
    (hreg : G.IsRegularOfDegree r) (hd : G.diam ≤ d) :
    (Fintype.card V : ℚ) ≤ ((r : ℚ) * ((r : ℚ) - 1) ^ d - 2) / ((r : ℚ) - 2) := by
  rw [← mooreBoundOdd_rat_eq_div hr d]
  exact_mod_cast moore_bound_degree_diameter G hconn hreg hd

end AHMSum

end Papers.arxiv_2206_07153
