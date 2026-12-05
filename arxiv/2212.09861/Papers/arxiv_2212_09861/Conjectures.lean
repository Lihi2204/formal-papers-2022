module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith,
   "Extending Grundy domination to $k$-Grundy domination", arXiv:2212.09861,
   https://arxiv.org/abs/2212.09861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KGrundy
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.Grid.TriangulatedGrid
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2212_09861.CyclesComplete
public import Papers.arxiv_2212_09861.DegreeBounds
public import Papers.arxiv_2212_09861.Errata
public import Papers.arxiv_2212_09861.Grid
public import Papers.arxiv_2212_09861.Hypercube
public import Papers.arxiv_2212_09861.KForcing
public import Papers.arxiv_2212_09861.TightExamples

/-!
# Conjectures and Open Problems

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all
conjectures and Section 5 open problems from Rebekah Herrman and Stephen G. Z. Smith,
*Extending Grundy domination to $k$-Grundy domination* (`arXiv:2212.09861`):

## Main declarations

- **Section 3 $k$-forcing equality conjecture (`Main.tex:317–320`)**:
  `sec3_kforcing_equality_one_of_finite`, `sec3_kforcing_equality_one_card`, and
  `sec3_kforcing_conjecture_status` (combining the positive $k = 1$ duality with the $k = 2$
  refutations `not_sec3KForcingEqualityStandingConjecture` and
  `not_sec3KForcingEqualityUnrestricted` from `Errata.lean`).
- **Subsection 4.4 hypercube equality conjecture (`cubeconjecture`, `Main.tex:531–533`)**:
  `HypercubeKLGrundyConjecture`, `HypercubeKLGrundyConjectureNat`,
  `hypercubeKLGrundyConjecture_iff_nat`, and proved exact cases
  `hypercubeGraph_kLGrundyDominationNumber_eq_ceil_of_eq`,
  `hypercubeGraph_kLGrundyDominationNumber_eq_ceil_sub_one`,
  `hypercubeGraph_kLGrundyDominationNumber_eq_ceil_sub_two`,
  `hypercubeGraph_two_kLGrundyDominationNumber_eq_ceil`,
  `hypercubeGraph_three_kLGrundyDominationNumber_eq_ceil`, and
  `hypercubeGraph_kLGrundyDominationNumber_zero_ne_ceil`.
- **Section 5 Problem 1 (infinite grid density on `gridGraphZ2`, `Main.tex:588–592`)**:
  `z2RectSubgridVertices`, `z2RectSubgrid`, `z2RectSubgridIsoRectGrid`,
  `z2RectSubgrid_kGrundyDominationNumber_eq`, `z2RectSubgrid_kGrundyDominationNumber_two`,
  `gridSubgridDensity`, `gridSubgridDensity_eq_z2RectSubgrid`,
  `gridAsymptoticUpperDensity`, `gridSubgridDensity_two_eq`,
  `tendsto_gridSubgridDensity_two`, and `gridAsymptoticUpperDensity_two_eq_one`.
- **Section 5 Problem 2 (finite triangulated lattices on `triangulatedGridGraph`,
  `Main.tex:594–596`)**:
  `triangulatedGridGraph_two_two_minDegree`, `isKLGrundySeq_two_triangulatedGridGraph_two_two`,
  `triangulatedGridGraph_two_two_kLGrundyDominationNumber`, and
  `triangulatedGridGraph_two_two_kGrundyDominationNumber`.
- **Section 5 Problem 3 (graphs with $\gamma_{\mathrm{gr}}^{L, k}(G) = n$, `Main.tex:600–602`)**:
  `IsKLGrundyFullOrder`, `IsKLGrundyFullOrder.minDegree_eq`,
  `exists_minDegree_eq_not_isKLGrundyFullOrder`, and `isKLGrundyFullOrder_known_families`.
- **Section 5 Problem 4 (box-product multiplicativity, `Main.tex:606–610`)**:
  `KLGrundyBoxProductQuestion`, `not_kLGrundyBoxProductQuestion`, and
  `kLGrundyBoxProductQuestion_one_counterexample`.

## Source correspondence

Formalizes `Main.tex`:
- Section 3 conjecture (`Main.tex:317–320`).
- Subsection 4.4 `cubeconjecture` (`Main.tex:531–533`).
- Section 5 Problems 1–4 (`Main.tex:588–610`).
-/

public section

namespace Papers.arxiv_2212_09861

open SimpleGraph Combinatorics.Grid Filter
open scoped Topology

universe u

/-! ### Helper Lemmas -/

section Helpers

private lemma ncard_lt_two_of_empty {α : Type*} {s : Set α} (hs : ∀ x, x ∉ s) : s.ncard < 2 := by
  have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr hs
  rw [hemp, Set.ncard_empty]
  decide

private lemma ncard_lt_two_of_subset_singleton {α : Type*} [Finite α] {s : Set α} (a : α)
    (hs : ∀ x ∈ s, x = a) : s.ncard < 2 := by
  have hsub : s ⊆ {a} := fun x hx ↦ Set.mem_singleton_iff.mpr (hs x hx)
  exact lt_of_le_of_lt ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
    (Set.ncard_singleton a)) (by decide)

private lemma iso_minDegree_eq {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.minDegree = H.minDegree := by
  have hneW : Nonempty W := ⟨e (Classical.arbitrary V)⟩
  have hdeg : ∀ v : V, G.degree v = H.degree (e v) := fun v ↦ by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr (e.mapNeighborSet v)
  refine le_antisymm ?_ ?_
  · refine le_minDegree_of_forall_le_degree H _ fun w ↦ ?_
    rw [← e.apply_symm_apply w, ← hdeg]
    exact G.minDegree_le_degree (e.symm w)
  · refine le_minDegree_of_forall_le_degree G _ fun v ↦ ?_
    rw [hdeg v]
    exact H.minDegree_le_degree (e v)

end Helpers

/-! ### 1. Section 3 $k$-Forcing Equality Conjecture -/

section Section3Conjecture

/-- Positive $k = 1$ resolution of the Section 3 equality conjecture (`Main.tex:284, 317–320`):
for every finite graph `G`, $\gamma_{\mathrm{gr}}^{Z, 1}(G) = |V(G)| - F_1(G)$. -/
theorem sec3_kforcing_equality_one_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.kZGrundyDominationNumber 1 = Nat.card V - G.kForcingNumber 1 :=
  kZGrundyDominationNumber_one_eq_natCard_sub_kForcingNumber_one G

/-- `Fintype.card` form of the $k = 1$ Section 3 equality: for every finite graph `G`,
$\gamma_{\mathrm{gr}}^{Z, 1}(G) = |V(G)| - F_1(G)$. -/
theorem sec3_kforcing_equality_one_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.kZGrundyDominationNumber 1 = Fintype.card V - G.kForcingNumber 1 := by
  simpa [Nat.card_eq_fintype_card] using sec3_kforcing_equality_one_of_finite G

/-- Summary of the Section 3 conjecture (`Main.tex:317–320`): equality holds unconditionally at
$k = 1$ for all finite graphs, whereas both the standing-assumption conjecture
($1 \le k \le \delta(G)$, connected) and the unrestricted conjecture fail at $k = 2$. -/
theorem sec3_kforcing_conjecture_status :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.kZGrundyDominationNumber 1 = Fintype.card V - G.kForcingNumber 1) ∧
    ¬ Sec3KForcingEqualityStandingConjecture.{u} ∧
    ¬ Sec3KForcingEqualityUnrestricted.{u} :=
  ⟨fun G ↦ sec3_kforcing_equality_one_card G,
    not_sec3KForcingEqualityStandingConjecture,
    not_sec3KForcingEqualityUnrestricted⟩

end Section3Conjecture

/-! ### 2. Subsection 4.4 Hypercube Equality Conjecture (`cubeconjecture`) -/

section HypercubeConjecture

/-- **Subsection 4.4 Conjecture (`cubeconjecture`, `Main.tex:531–533`)**: for every $d \ge 2$ and
$1 \le k \le d$, the $k$-$L$-Grundy domination number of the $d$-dimensional hypercube $Q_d$
equals $\lceil 2^d - 2^{d - (k + 1)} \rceil$. -/
@[expose] def HypercubeKLGrundyConjecture : Prop :=
  ∀ ⦃d k : ℕ⦄, 2 ≤ d → 1 ≤ k → k ≤ d →
    (hypercubeGraph d).kLGrundyDominationNumber k =
      Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - (k + 1 : ℤ)))

/-- Definitional unfolding of `HypercubeKLGrundyConjecture`. -/
lemma hypercubeKLGrundyConjecture_def :
    HypercubeKLGrundyConjecture =
      ∀ ⦃d k : ℕ⦄, 2 ≤ d → 1 ≤ k → k ≤ d →
        (hypercubeGraph d).kLGrundyDominationNumber k =
          Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - (k + 1 : ℤ))) := rfl

/-- Natural-number closed form of `HypercubeKLGrundyConjecture` (`2 ^ d - 2 ^ (d - k - 1)` when
`k < d` and `2 ^ d` when `k = d`). -/
@[expose] def HypercubeKLGrundyConjectureNat : Prop :=
  ∀ ⦃d k : ℕ⦄, 2 ≤ d → 1 ≤ k → k ≤ d →
    (hypercubeGraph d).kLGrundyDominationNumber k =
      if k < d then 2 ^ d - 2 ^ (d - k - 1) else 2 ^ d

/-- Definitional unfolding of `HypercubeKLGrundyConjectureNat`. -/
lemma hypercubeKLGrundyConjectureNat_def :
    HypercubeKLGrundyConjectureNat =
      ∀ ⦃d k : ℕ⦄, 2 ≤ d → 1 ≤ k → k ≤ d →
        (hypercubeGraph d).kLGrundyDominationNumber k =
          if k < d then 2 ^ d - 2 ^ (d - k - 1) else 2 ^ d := rfl

/-- Equivalence between the real ceiling formulation `HypercubeKLGrundyConjecture` and the
natural-number closed form `HypercubeKLGrundyConjectureNat`. -/
theorem hypercubeKLGrundyConjecture_iff_nat :
    HypercubeKLGrundyConjecture ↔ HypercubeKLGrundyConjectureNat := by
  simp only [HypercubeKLGrundyConjecture, HypercubeKLGrundyConjectureNat]
  refine ⟨fun h d k hd hk1 hkd ↦ ?_, fun h d k hd hk1 hkd ↦ ?_⟩
  · rw [← ceil_hypercube_target_eq hkd]
    exact h hd hk1 hkd
  · rw [ceil_hypercube_target_eq hkd]
    exact h hd hk1 hkd

/-- Verified case $k = d$ ($d \ge 1$):
$\gamma_{\mathrm{gr}}^{L, d}(Q_d) = \lceil 2^d - 2^{d - (d + 1)} \rceil = 2^d$. -/
theorem hypercubeGraph_kLGrundyDominationNumber_eq_ceil_of_eq {d : ℕ} (hd : 1 ≤ d) :
    (hypercubeGraph d).kLGrundyDominationNumber d =
      Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - (d + 1 : ℤ))) := by
  rw [ceil_hypercube_target_eq (d := d) (k := d) le_rfl,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl d)), thm_Lcube_k_eq_d hd]

/-- Verified case $k = d - 1$ ($d > 2$):
$\gamma_{\mathrm{gr}}^{L, d - 1}(Q_d) = \lceil 2^d - 2^{d - ((d - 1) + 1)} \rceil = 2^d - 1$. -/
theorem hypercubeGraph_kLGrundyDominationNumber_eq_ceil_sub_one {d : ℕ} (hd : 2 < d) :
    (hypercubeGraph d).kLGrundyDominationNumber (d - 1) =
      Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - ((d - 1 : ℕ) + 1 : ℤ))) :=
  (prop_Lcube_sub_one_sub_two_ceil hd).1.1

/-- Verified case $k = d - 2$ ($d > 2$):
$\gamma_{\mathrm{gr}}^{L, d - 2}(Q_d) = \lceil 2^d - 2^{d - ((d - 2) + 1)} \rceil = 2^d - 2$. -/
theorem hypercubeGraph_kLGrundyDominationNumber_eq_ceil_sub_two {d : ℕ} (hd : 2 < d) :
    (hypercubeGraph d).kLGrundyDominationNumber (d - 2) =
      Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - ((d - 2 : ℕ) + 1 : ℤ))) :=
  (prop_Lcube_sub_one_sub_two_ceil hd).2.1

/-- Complete evaluation in dimension $d = 2$ for all $1 \le k \le 2$. -/
theorem hypercubeGraph_two_kLGrundyDominationNumber_eq_ceil {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    (hypercubeGraph 2).kLGrundyDominationNumber k =
      Nat.ceil ((2 : ℝ) ^ (2 : ℕ) - (2 : ℝ) ^ ((2 : ℤ) - (k + 1 : ℤ))) := by
  interval_cases k
  · have hceil := ceil_hypercube_target_eq (d := 2) (k := 1) (by decide)
    simp only [Nat.cast_ofNat] at hceil
    rw [hceil, kLGrundyDominationNumber_hypercubeGraph_two_one]
    decide
  · have hceil := ceil_hypercube_target_eq (d := 2) (k := 2) le_rfl
    simp only [Nat.cast_ofNat] at hceil ⊢
    rw [hceil, kLGrundyDominationNumber_hypercubeGraph_two_two]
    decide

/-- Complete evaluation in dimension $d = 3$ for all $1 \le k \le 3$
(combining $k = 1 = d - 2$, $k = 2 = d - 1$, and $k = 3 = d$). -/
theorem hypercubeGraph_three_kLGrundyDominationNumber_eq_ceil {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    (hypercubeGraph 3).kLGrundyDominationNumber k =
      Nat.ceil ((2 : ℝ) ^ (3 : ℕ) - (2 : ℝ) ^ ((3 : ℤ) - (k + 1 : ℤ))) := by
  interval_cases k
  · exact hypercubeGraph_kLGrundyDominationNumber_eq_ceil_sub_two (d := 3) (by decide)
  · exact hypercubeGraph_kLGrundyDominationNumber_eq_ceil_sub_one (d := 3) (by decide)
  · exact hypercubeGraph_kLGrundyDominationNumber_eq_ceil_of_eq (d := 3) (by decide)

/-- Boundary sharpness at $k = 0$: neither $1 \le k$ (fails at $d = 2, k = 0$) nor $2 \le d$
(fails at $d = 0, k = 0$) can be omitted from the ceiling formula. -/
theorem hypercubeGraph_kLGrundyDominationNumber_zero_ne_ceil :
    ((hypercubeGraph 2).kLGrundyDominationNumber 0 = 0 ∧
      (hypercubeGraph 2).kLGrundyDominationNumber 0 ≠
        Nat.ceil ((2 : ℝ) ^ (2 : ℕ) - (2 : ℝ) ^ ((2 : ℤ) - (0 + 1 : ℤ)))) ∧
    ((hypercubeGraph 0).kLGrundyDominationNumber 0 = 0 ∧
      (hypercubeGraph 0).kLGrundyDominationNumber 0 ≠
        Nat.ceil ((2 : ℝ) ^ (0 : ℕ) - (2 : ℝ) ^ ((0 : ℤ) - (0 + 1 : ℤ)))) := by
  refine ⟨⟨(hypercubeGraph 2).kLGrundyDominationNumber_zero, ?_⟩,
    ⟨hypercubeGraph_zero_kLGrundyDominationNumber_zero.1, ?_⟩⟩
  · have hceil := ceil_hypercube_target_eq (d := 2) (k := 0) (by decide)
    simp only [Nat.cast_ofNat, Nat.cast_zero] at hceil
    rw [hceil, (hypercubeGraph 2).kLGrundyDominationNumber_zero]
    decide
  · have hceil := ceil_hypercube_target_eq (d := 0) (k := 0) le_rfl
    simp only [Nat.cast_zero] at hceil
    rw [hceil, hypercubeGraph_zero_kLGrundyDominationNumber_zero.1]
    decide

end HypercubeConjecture

/-! ### 3. Section 5 Problem 1: Infinite Grid Density in `gridGraphZ2` -/

section GridDensity

/-- The finite $m \times n$ rectangular vertex box embedded in the infinite integer grid
`Combinatorics.Grid.gridGraphZ2` via `Combinatorics.Grid.rectGridToZ2Embedding`. -/
@[expose] def z2RectSubgridVertices (m n : ℕ) : Set (ℤ × ℤ) :=
  Set.range (rectGridToZ2Embedding m n)

/-- Definitional unfolding of `z2RectSubgridVertices`. -/
lemma z2RectSubgridVertices_def (m n : ℕ) :
    z2RectSubgridVertices m n = Set.range (rectGridToZ2Embedding m n) := rfl

/-- The finite $m \times n$ induced subgraph of the infinite integer grid
`Combinatorics.Grid.gridGraphZ2` on `z2RectSubgridVertices m n`. -/
@[expose] def z2RectSubgrid (m n : ℕ) : SimpleGraph (z2RectSubgridVertices m n) :=
  gridGraphZ2.induce (z2RectSubgridVertices m n)

/-- Definitional unfolding of `z2RectSubgrid`. -/
lemma z2RectSubgrid_def (m n : ℕ) :
    z2RectSubgrid m n = gridGraphZ2.induce (z2RectSubgridVertices m n) := rfl

/-- Canonical graph isomorphism between the induced subgrid `z2RectSubgrid m n` of `gridGraphZ2`
and `Combinatorics.Grid.rectGridGraph m n`. -/
@[expose] noncomputable def z2RectSubgridIsoRectGrid (m n : ℕ) :
    z2RectSubgrid m n ≃g rectGridGraph m n where
  toEquiv := (Equiv.ofInjective (rectGridToZ2Embedding m n)
    (rectGridToZ2Embedding m n).injective).symm
  map_rel_iff' {a b} := by
    obtain ⟨u, hu⟩ := a.2
    obtain ⟨v, hv⟩ := b.2
    have ha : a = ⟨rectGridToZ2Embedding m n u, ⟨u, rfl⟩⟩ := Subtype.ext hu.symm
    have hb : b = ⟨rectGridToZ2Embedding m n v, ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
    subst ha hb
    change (rectGridGraph m n).Adj
      ((Equiv.ofInjective (rectGridToZ2Embedding m n)
        (rectGridToZ2Embedding m n).injective).symm
        ⟨rectGridToZ2Embedding m n u, ⟨u, rfl⟩⟩)
      ((Equiv.ofInjective (rectGridToZ2Embedding m n)
        (rectGridToZ2Embedding m n).injective).symm
        ⟨rectGridToZ2Embedding m n v, ⟨v, rfl⟩⟩) ↔
      gridGraphZ2.Adj (rectGridToZ2Embedding m n u) (rectGridToZ2Embedding m n v)
    simp only [Equiv.ofInjective_symm_apply, (rectGridToZ2Embedding m n).map_rel_iff]

/-- Every $k$-Grundy domination number of the induced subgrid `z2RectSubgrid m n` of `gridGraphZ2`
coincides with that of `rectGridGraph m n`. -/
theorem z2RectSubgrid_kGrundyDominationNumber_eq (k m n : ℕ) :
    (z2RectSubgrid m n).kGrundyDominationNumber k = (rectGridGraph m n).kGrundyDominationNumber k :=
  (z2RectSubgridIsoRectGrid m n).kGrundyDominationNumber_eq k

/-- Exact $2$-Grundy domination number of the finite $m \times n$ induced subgrid of
`gridGraphZ2` (`2 ≤ m, n`): $\gamma_{\mathrm{gr}}^2(\Gamma_{m, n}) = m n - 1$. -/
theorem z2RectSubgrid_kGrundyDominationNumber_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (z2RectSubgrid m n).kGrundyDominationNumber 2 = m * n - 1 := by
  rw [z2RectSubgrid_kGrundyDominationNumber_eq, thm_grid_rectGridGraph hm hn]

/-- Finite rectangular subgrid $k$-Grundy domination density
$\gamma_{\mathrm{gr}}^k(\Gamma_{m, n}) / (m n)$ (`Main.tex:586–592`). -/
@[expose] noncomputable def gridSubgridDensity (k m n : ℕ) : ℝ :=
  ((rectGridGraph m n).kGrundyDominationNumber k : ℝ) / ((m * n : ℕ) : ℝ)

/-- Definitional unfolding of `gridSubgridDensity`. -/
lemma gridSubgridDensity_def (k m n : ℕ) :
    gridSubgridDensity k m n =
      ((rectGridGraph m n).kGrundyDominationNumber k : ℝ) / ((m * n : ℕ) : ℝ) := rfl

/-- Expression of `gridSubgridDensity k m n` directly on the induced $m \times n$ box subgraph
`z2RectSubgrid m n` of the infinite integer grid `Combinatorics.Grid.gridGraphZ2`. -/
theorem gridSubgridDensity_eq_z2RectSubgrid (k m n : ℕ) :
    gridSubgridDensity k m n =
      ((z2RectSubgrid m n).kGrundyDominationNumber k : ℝ) / ((m * n : ℕ) : ℝ) := by
  rw [gridSubgridDensity_def, z2RectSubgrid_kGrundyDominationNumber_eq]

/-- Nonnegativity of `gridSubgridDensity`. -/
theorem gridSubgridDensity_nonneg (k m n : ℕ) : 0 ≤ gridSubgridDensity k m n := by
  rw [gridSubgridDensity_def]
  positivity

/-- Upper bound `gridSubgridDensity k m n ≤ 1` whenever `0 < m` and `0 < n`. -/
theorem gridSubgridDensity_le_one {k m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    gridSubgridDensity k m n ≤ 1 := by
  rw [gridSubgridDensity_def]
  have hpos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hn)
  refine (div_le_one hpos).mpr ?_
  have hle : (rectGridGraph m n).kGrundyDominationNumber k ≤ m * n := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      (rectGridGraph m n).kGrundyDominationNumber_le_card k
  exact_mod_cast hle

/-- Exact subgrid density at $k = 2$ for $2 \le m, n$:
$\delta_{\mathrm{gr}}^2(\Gamma_{m, n}) = (m n - 1) / (m n) = 1 - 1 / (m n)$. -/
theorem gridSubgridDensity_two_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    gridSubgridDensity 2 m n = ((m * n - 1 : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) := by
  rw [gridSubgridDensity_def, thm_grid_rectGridGraph hm hn]

/-- Subtraction form of `gridSubgridDensity_two_eq` for $2 \le m, n$. -/
theorem gridSubgridDensity_two_eq_one_sub {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    gridSubgridDensity 2 m n = 1 - 1 / ((m * n : ℕ) : ℝ) := by
  rw [gridSubgridDensity_two_eq hm hn]
  have hpos1 : 1 ≤ m * n := Nat.one_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hne : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hpos1, Nat.cast_one, sub_div, div_self hne]

/-- Asymptotic upper $k$-Grundy domination density
$\limsup_{m \to \infty} \delta_{\mathrm{gr}}^k(\Gamma_{m, m})$ along square subgrids of
`Combinatorics.Grid.gridGraphZ2` (`Main.tex:588–592`). -/
@[expose] noncomputable def gridAsymptoticUpperDensity (k : ℕ) : ℝ :=
  limsup (fun m : ℕ ↦ gridSubgridDensity k m m) atTop

/-- Definitional unfolding of `gridAsymptoticUpperDensity`. -/
lemma gridAsymptoticUpperDensity_def (k : ℕ) :
    gridAsymptoticUpperDensity k =
      limsup (fun m : ℕ ↦ gridSubgridDensity k m m) atTop := rfl

/-- Along square subgrids of `gridGraphZ2`, the $2$-Grundy domination density converges to $1$ as
$m \to \infty$ (`Main.tex:592`). -/
theorem tendsto_gridSubgridDensity_two :
    Tendsto (fun m : ℕ ↦ gridSubgridDensity 2 m m) atTop (𝓝 1) := by
  have hinv_sq : Tendsto (fun m : ℕ ↦ 1 / ((m * m : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
    · exact Eventually.of_forall fun m ↦ by positivity
    · refine (eventually_ge_atTop 1).mono fun m hm ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hle : (m : ℝ) ≤ ((m * m : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_self m
      exact one_div_le_one_div_of_le hm_pos hle
  have hlim : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m * m : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv_sq
  refine hlim.congr' ?_
  refine (eventually_ge_atTop 2).mono fun m hm ↦ ?_
  exact (gridSubgridDensity_two_eq_one_sub hm hm).symm

/-- The asymptotic upper $2$-Grundy domination density of square subgrids of `gridGraphZ2` equals
$1$ (`Main.tex:588–592`). -/
theorem gridAsymptoticUpperDensity_two_eq_one : gridAsymptoticUpperDensity 2 = 1 := by
  rw [gridAsymptoticUpperDensity_def]
  exact tendsto_gridSubgridDensity_two.limsup_eq

end GridDensity

/-! ### 4. Section 5 Problem 2: Finite Triangulated Lattice Graphs -/

section TriangularLattice

/-- The $2 \times 2$ triangulated grid graph `Combinatorics.Grid.triangulatedGridGraph 2 2` has
minimum degree `2` (attained at `(0, 1)` and `(1, 0)`). -/
theorem triangulatedGridGraph_two_two_minDegree :
    (triangulatedGridGraph 2 2).minDegree = 2 := by
  have hdeg : (triangulatedGridGraph 2 2).degree ((0 : Fin 2), (1 : Fin 2)) = 2 := by decide
  refine le_antisymm (hdeg ▸ (triangulatedGridGraph 2 2).minDegree_le_degree _) ?_
  refine (triangulatedGridGraph 2 2).le_minDegree_of_forall_le_degree 2 fun v ↦ ?_
  rcases v with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- Explicit $2$-$L$-Grundy sequence `[(0, 1), (1, 0), (0, 0), (1, 1)]` on
`Combinatorics.Grid.triangulatedGridGraph 2 2`. -/
theorem isKLGrundySeq_two_triangulatedGridGraph_two_two :
    (triangulatedGridGraph 2 2).IsKLGrundySeq 2
      [((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2)),
       ((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (1 : Fin 2))] := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨((0 : Fin 2), (0 : Fin 2)), (mem_kLGrundyFootprint_iff ..).mpr
      ⟨(triangulatedGridGraph 2 2).neighborSet_subset_closedNeighborSet _ (by decide),
        ncard_lt_two_of_empty fun j hj ↦ absurd hj.1 (Fin.not_lt_zero j)⟩⟩
  · refine ⟨((1 : Fin 2), (1 : Fin 2)), (mem_kLGrundyFootprint_iff ..).mpr
      ⟨(triangulatedGridGraph 2 2).neighborSet_subset_closedNeighborSet _ (by decide),
        ncard_lt_two_of_subset_singleton ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
    exact Fin.ext (Nat.lt_one_iff.mp hj.1)
  · refine ⟨((0 : Fin 2), (1 : Fin 2)), (mem_kLGrundyFootprint_iff ..).mpr
      ⟨(triangulatedGridGraph 2 2).neighborSet_subset_closedNeighborSet _ (by decide),
        ncard_lt_two_of_empty fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    rw [mem_neighborSet] at hjmem
    fin_cases j
    · exact absurd hjmem (by decide)
    · exact absurd hjmem (by decide)
    · exact absurd hjlt (by decide)
    · exact absurd hjlt (by decide)
  · refine ⟨((1 : Fin 2), (0 : Fin 2)), (mem_kLGrundyFootprint_iff ..).mpr
      ⟨(triangulatedGridGraph 2 2).neighborSet_subset_closedNeighborSet _ (by decide),
        ncard_lt_two_of_subset_singleton ⟨2, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    rw [mem_neighborSet] at hjmem
    fin_cases j
    · exact absurd hjmem (by decide)
    · exact absurd hjmem (by decide)
    · rfl
    · exact absurd hjlt (by decide)

/-- Benchmark for Section 5 Problem 2 (`Main.tex:594–596`): on
`Combinatorics.Grid.triangulatedGridGraph 2 2`, $\gamma_{\mathrm{gr}}^{L, 2} = 4$. -/
theorem triangulatedGridGraph_two_two_kLGrundyDominationNumber :
    (triangulatedGridGraph 2 2).kLGrundyDominationNumber 2 = 4 := by
  refine le_antisymm ?_ ?_
  · simpa [Fintype.card_prod, Fintype.card_fin] using
      (triangulatedGridGraph 2 2).kLGrundyDominationNumber_le_card 2
  · simpa using
      isKLGrundySeq_two_triangulatedGridGraph_two_two.length_le_kLGrundyDominationNumber

/-- Benchmark for Section 5 Problem 2 (`Main.tex:592`): on
`Combinatorics.Grid.triangulatedGridGraph 2 2`, $\gamma_{\mathrm{gr}}^2 = 3$. -/
theorem triangulatedGridGraph_two_two_kGrundyDominationNumber :
    (triangulatedGridGraph 2 2).kGrundyDominationNumber 2 = 3 := by
  have hle : (triangulatedGridGraph 2 2).kGrundyDominationNumber 2 ≤ 3 := by
    have hup := kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (triangulatedGridGraph 2 2) (k := 2) (by decide)
      (by rw [triangulatedGridGraph_two_two_minDegree])
    rw [Fintype.card_prod, Fintype.card_fin, triangulatedGridGraph_two_two_minDegree] at hup
    exact hup
  have hseq : (triangulatedGridGraph 2 2).IsKGrundySeq 2
      [((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))] := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · refine ⟨((1 : Fin 2), (1 : Fin 2)), (mem_kGrundyFootprint_iff ..).mpr
        ⟨(triangulatedGridGraph 2 2).neighborSet_subset_closedNeighborSet _ (by decide),
          ncard_lt_two_of_empty fun j hj ↦ absurd hj.1 (Fin.not_lt_zero j)⟩⟩
    · refine ⟨((0 : Fin 2), (1 : Fin 2)), (mem_kGrundyFootprint_iff ..).mpr
        ⟨(triangulatedGridGraph 2 2).self_mem_closedNeighborSet _,
          ncard_lt_two_of_subset_singleton ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
      exact Fin.ext (Nat.lt_one_iff.mp hj.1)
    · refine ⟨((1 : Fin 2), (0 : Fin 2)), (mem_kGrundyFootprint_iff ..).mpr
        ⟨(triangulatedGridGraph 2 2).self_mem_closedNeighborSet _,
          ncard_lt_two_of_subset_singleton ⟨0, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
      rw [mem_closedNeighborSet] at hjmem
      fin_cases j
      · rfl
      · exact absurd hjmem (by decide)
      · exact absurd hjlt (by decide)
  have hge : 3 ≤ (triangulatedGridGraph 2 2).kGrundyDominationNumber 2 := by
    simpa using hseq.length_le_kGrundyDominationNumber
  exact le_antisymm hle hge

end TriangularLattice

/-! ### 5. Section 5 Problem 3: Full-Order $k$-$L$-Grundy Domination -/

section FullOrderCharacterization

/-- Predicate characterizing finite graphs `G` whose $k$-$L$-Grundy domination number equals
their vertex count (`Main.tex:598–602`): $\gamma_{\mathrm{gr}}^{L, k}(G) = |V(G)|$. -/
@[expose] def IsKLGrundyFullOrder {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.kLGrundyDominationNumber k = Fintype.card V

/-- Definitional unfolding of `IsKLGrundyFullOrder`. -/
lemma isKLGrundyFullOrder_def {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    IsKLGrundyFullOrder G k = (G.kLGrundyDominationNumber k = Fintype.card V) := rfl

/-- Characterization of `IsKLGrundyFullOrder`. -/
@[simp, grind =] lemma isKLGrundyFullOrder_iff {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    IsKLGrundyFullOrder G k ↔ G.kLGrundyDominationNumber k = Fintype.card V := Iff.rfl

/-- Necessary condition (`Main.tex:598`): if $k \le \delta(G)$ and `IsKLGrundyFullOrder G k`,
then necessarily $\delta(G) = k$. -/
theorem IsKLGrundyFullOrder.minDegree_eq {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ G.minDegree)
    (hfull : IsKLGrundyFullOrder G k) : G.minDegree = k :=
  thm_degreeL_necessary_delta_eq_k G hk hfull

/-- Non-sufficiency (`Main.tex:598–602`): for every $k \ge 1$, there exists a finite nonempty graph
with $\delta(G) = k$ that does not satisfy `IsKLGrundyFullOrder G k`. -/
theorem exists_minDegree_eq_not_isKLGrundyFullOrder {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.minDegree = k ∧ ¬ IsKLGrundyFullOrder G k := by
  obtain ⟨V, hfin, hne, G, hdec, hdeg, hlt⟩ := minDegree_eq_k_not_sufficient hk
  exact ⟨V, hfin, hne, G, hdec, hdeg, ne_of_lt hlt⟩

/-- `tightExampleFig1` satisfies `IsKLGrundyFullOrder` at $k = 2$. -/
theorem isKLGrundyFullOrder_tightExampleFig1 : IsKLGrundyFullOrder tightExampleFig1 2 := by
  rw [isKLGrundyFullOrder_iff, tightExampleFig1_kLGrundyDominationNumber, Fintype.card_fin]

/-- Every height-$h$ binary-tree-pair graph (`h ≥ 3`) satisfies `IsKLGrundyFullOrder` at $k = 2$. -/
theorem isKLGrundyFullOrder_tightTreePairGraph {h : ℕ} (hh : 3 ≤ h) :
    IsKLGrundyFullOrder (tightTreePairGraph h) 2 := by
  rw [isKLGrundyFullOrder_iff, tightTreePairGraph_kLGrundyDominationNumber hh,
    tightTreePairGraph_card h]

/-- Every cycle $C_n$ ($n \ge 3$) satisfies `IsKLGrundyFullOrder` at $k = 2$. -/
theorem isKLGrundyFullOrder_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsKLGrundyFullOrder (cycleGraph n) 2 := by
  rw [isKLGrundyFullOrder_iff, kLGrundyDominationNumber_two_cycleGraph hn, Fintype.card_fin]

/-- Every hypercube $Q_d$ ($d \ge 1$) satisfies `IsKLGrundyFullOrder` at $k = d$. -/
theorem isKLGrundyFullOrder_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    IsKLGrundyFullOrder (hypercubeGraph d) d := by
  rw [isKLGrundyFullOrder_iff, thm_Lcube_k_eq_d hd, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Every rectangular grid $P_m \Box P_n$ satisfies `IsKLGrundyFullOrder` at $k = 2$. -/
theorem isKLGrundyFullOrder_pathGraph_boxProd (m n : ℕ) :
    IsKLGrundyFullOrder (pathGraph m □ pathGraph n) 2 := by
  rw [isKLGrundyFullOrder_iff, cor_lgrid_all m n, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Every complete graph $K_{k + 1}$ ($k \ge 1$) satisfies `IsKLGrundyFullOrder` at $k$. -/
theorem isKLGrundyFullOrder_top_fin {k : ℕ} (hk : 1 ≤ k) :
    IsKLGrundyFullOrder (⊤ : SimpleGraph (Fin (k + 1))) k := by
  rw [isKLGrundyFullOrder_iff,
    kLGrundyDominationNumber_top hk (by rw [Nat.card_fin]; omega), Fintype.card_fin]

/-- Summary of established extremal families achieving $\gamma_{\mathrm{gr}}^{L, k}(G) = |V(G)|$
(`Main.tex:600–602`). -/
theorem isKLGrundyFullOrder_known_families :
    IsKLGrundyFullOrder tightExampleFig1 2 ∧
      (∀ {h : ℕ}, 3 ≤ h → IsKLGrundyFullOrder (tightTreePairGraph h) 2) ∧
      (∀ {n : ℕ}, 3 ≤ n → IsKLGrundyFullOrder (cycleGraph n) 2) ∧
      (∀ {d : ℕ}, 1 ≤ d → IsKLGrundyFullOrder (hypercubeGraph d) d) ∧
      (∀ m n : ℕ, IsKLGrundyFullOrder (pathGraph m □ pathGraph n) 2) ∧
      (∀ {k : ℕ}, 1 ≤ k → IsKLGrundyFullOrder (⊤ : SimpleGraph (Fin (k + 1))) k) :=
  ⟨isKLGrundyFullOrder_tightExampleFig1,
    fun hh ↦ isKLGrundyFullOrder_tightTreePairGraph hh,
    fun hn ↦ isKLGrundyFullOrder_cycleGraph hn,
    fun hd ↦ isKLGrundyFullOrder_hypercubeGraph hd,
    isKLGrundyFullOrder_pathGraph_boxProd,
    fun hk ↦ isKLGrundyFullOrder_top_fin hk⟩

end FullOrderCharacterization

/-! ### 6. Section 5 Problem 4: Box-Product Multiplicativity Question -/

section BoxProductQuestion

/-- **Section 5 Problem 4 (`Main.tex:606–610`)**: whether
$\gamma_{\mathrm{gr}}^{L, k}(G \Box H) =
\gamma_{\mathrm{gr}}^{L, k}(G)\,\gamma_{\mathrm{gr}}^{L, k}(H)$
for all finite nonempty graphs $G, H$ with $\delta(G) \ge k$ and $\delta(H) \ge k$. -/
@[expose] def KLGrundyBoxProductQuestion (k : ℕ) : Prop :=
  ∀ {V W : Type u} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj],
    k ≤ G.minDegree → k ≤ H.minDegree →
      (G □ H).kLGrundyDominationNumber k =
        G.kLGrundyDominationNumber k * H.kLGrundyDominationNumber k

/-- Definitional unfolding of `KLGrundyBoxProductQuestion`. -/
lemma kLGrundyBoxProductQuestion_def (k : ℕ) :
    KLGrundyBoxProductQuestion.{u} k =
      ∀ {V W : Type u} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj],
        k ≤ G.minDegree → k ≤ H.minDegree →
          (G □ H).kLGrundyDominationNumber k =
            G.kLGrundyDominationNumber k * H.kLGrundyDominationNumber k := rfl

private lemma top_boxProd_top_minDegree (k : ℕ) :
    ((⊤ : SimpleGraph (Fin (k + 1))) □ (⊤ : SimpleGraph (Fin (k + 1)))).minDegree = 2 * k := by
  have hdegK : ∀ x : Fin (k + 1), (⊤ : SimpleGraph (Fin (k + 1))).degree x = k := fun x ↦ by
    rw [IsRegularOfDegree.top (V := Fin (k + 1)) x, Fintype.card_fin]
    omega
  refine le_antisymm ?_ ?_
  · have hle := ((⊤ : SimpleGraph (Fin (k + 1))) □
      (⊤ : SimpleGraph (Fin (k + 1)))).minDegree_le_degree ((0 : Fin (k + 1)), (0 : Fin (k + 1)))
    rw [degree_boxProd, hdegK] at hle
    omega
  · refine ((⊤ : SimpleGraph (Fin (k + 1))) □
      (⊤ : SimpleGraph (Fin (k + 1)))).le_minDegree_of_forall_le_degree (2 * k) fun p ↦ ?_
    rw [degree_boxProd, hdegK p.1, hdegK p.2]
    omega

/-- Negative resolution of Section 5 Problem 4 (`Main.tex:606–610`) for every $k \ge 1$:
taking $G = H = K_{k + 1}$ gives $\delta(G) = \delta(H) = k$,
$\gamma_{\mathrm{gr}}^{L, k}(G)\,\gamma_{\mathrm{gr}}^{L, k}(H) = (k + 1)^2$, whereas
$\gamma_{\mathrm{gr}}^{L, k}(K_{k + 1} \Box K_{k + 1}) \le k^2 + k + 1 < (k + 1)^2$. -/
theorem not_kLGrundyBoxProductQuestion {k : ℕ} (hk : 1 ≤ k) :
    ¬ KLGrundyBoxProductQuestion.{u} k := by
  intro hQ
  let K := (⊤ : SimpleGraph (Fin (k + 1)))
  let G := K.comap (Equiv.ulift : ULift.{u} (Fin (k + 1)) ≃ Fin (k + 1))
  let : DecidableRel G.Adj := fun x y ↦ inferInstanceAs (Decidable (K.Adj x.down y.down))
  let e : G ≃g K := Iso.comap Equiv.ulift K
  let eProd : (G □ G) ≃g (K □ K) :=
    { toEquiv := Equiv.prodCongr Equiv.ulift Equiv.ulift
      map_rel_iff' := by simp [G, boxProd_adj] }
  have hminK : K.minDegree = k := by
    rw [minDegree_top, Fintype.card_fin]
    omega
  have hminG : G.minDegree = k := (iso_minDegree_eq e).trans hminK
  have heq := hQ G G (by rw [hminG]) (by rw [hminG])
  rw [eProd.kLGrundyDominationNumber_eq k, e.kLGrundyDominationNumber_eq k] at heq
  have hK_val : K.kLGrundyDominationNumber k = k + 1 :=
    kLGrundyDominationNumber_top hk (by rw [Nat.card_fin]; omega)
  have hup := kLGrundyDominationNumber_le_card_sub_minDegree_add (K □ K) k
  rw [Fintype.card_prod, Fintype.card_fin, top_boxProd_top_minDegree k] at hup
  rw [hK_val] at heq
  have hmul : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
  have hsub : 2 * k ≤ (k + 1) * (k + 1) := by omega
  omega

/-- Explicit $k = 1$ counterexample (`Main.tex:610`): $K_2 \Box K_2 \cong C_4$ satisfies
$\delta(K_2) = 1$, $\gamma_{\mathrm{gr}}^{L, 1}(K_2) = 2$, and
$\gamma_{\mathrm{gr}}^{L, 1}(K_2 \Box K_2) = 3 \ne 2 \cdot 2$. -/
theorem kLGrundyBoxProductQuestion_one_counterexample :
    Nonempty ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2)) ≃g cycleGraph 4) ∧
      (⊤ : SimpleGraph (Fin 2)).minDegree = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 1 = 2 ∧
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).kLGrundyDominationNumber 1 = 3 ∧
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).kLGrundyDominationNumber 1 ≠
        (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 1 *
          (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 1 := by
  let iso : (⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2)) ≃g cycleGraph 4 :=
    { toFun := fun p ↦ match p with
        | (0, 0) => 0
        | (1, 0) => 1
        | (1, 1) => 2
        | (0, 1) => 3
      invFun := fun i ↦ match i with
        | 0 => (0, 0)
        | 1 => (1, 0)
        | 2 => (1, 1)
        | 3 => (0, 1)
      left_inv := fun p ↦ by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        intro p q
        rcases p with ⟨a₁, b₁⟩
        rcases q with ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide }
  have hmin : (⊤ : SimpleGraph (Fin 2)).minDegree = 1 := by
    rw [minDegree_top, Fintype.card_fin]
  have hK : (⊤ : SimpleGraph (Fin 2)).kLGrundyDominationNumber 1 = 2 :=
    kLGrundyDominationNumber_top (by decide) (by rw [Nat.card_fin]; decide)
  have hprod : ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))).kLGrundyDominationNumber 1 =
      3 := by
    rw [iso.kLGrundyDominationNumber_eq 1, kLGrundyDominationNumber_cycleGraph_four_one]
  refine ⟨⟨iso⟩, hmin, hK, hprod, ?_⟩
  rw [hprod, hK]
  decide

end BoxProductQuestion

end Papers.arxiv_2212_09861
