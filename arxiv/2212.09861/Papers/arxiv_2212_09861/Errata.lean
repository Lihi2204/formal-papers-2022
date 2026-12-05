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
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2212_09861.DegreeBounds
public import Papers.arxiv_2212_09861.Grid
public import Papers.arxiv_2212_09861.KForcing

/-!
# Formalization Notes Verification and Counterexamples

Formal verification under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
refuting two compiled statement discrepancies in Rebekah Herrman and Stephen G. Z. Smith,
*Extending Grundy domination to $k$-Grundy domination* (`arXiv:2212.09861v1`).

## Main declarations

- **Theorem 4.10 at $n = 1$**:
  `ClaimedThmGridStatement`,
  `pathGraph_boxProd_one_minDegree`,
  `rectGridGraph_n_one_minDegree`,
  `grid_n_eq_one_kGrundyDominationNumber`,
  `rectGridGraph_n_eq_one_kGrundyDominationNumber`,
  `isKGrundySeq_two_pathGraph_two_boxProd_one`,
  `isKGrundySeq_two_rectGridGraph_two_one`,
  `grid_two_one_counterexample`,
  `rectGridGraph_two_one_counterexample`, and
  `not_claimedThmGridStatement`.
- **Conjecture 3.2 (Section 3 $k$-forcing equality conjecture)**:
  `Sec3KForcingEqualityStandingConjecture`,
  `Sec3KForcingEqualityUnrestricted`,
  `errataSec3Graph`,
  `errataSec3Graph_connected`,
  `errataSec3Graph_minDegree`,
  `errataSec3Graph_kForcingNumber`,
  `errataSec3Graph_kZGrundyDominationNumber`,
  `errataSec3Graph_strict_ineq`,
  `pathGraph_three_sec3_counterexample`,
  `not_sec3KForcingEqualityStandingConjecture`, and
  `not_sec3KForcingEqualityUnrestricted`.

## Source correspondence

Analyzes and refutes two statements from the manuscript:
- Theorem 4.10, which claims $\gamma_{\mathrm{gr}}^2(P_m \Box P_n) = mn - 1$ for $m \ge 2$ and
  $n \ge 1$ while asserting $\delta(P_m \Box P_n) = 2$. At $n = 1$,
  $\delta(P_m \Box P_1) = 1 < 2$ and $\gamma_{\mathrm{gr}}^2(P_m \Box P_1) = m \ne m - 1$.
- Conjecture 3.2, which claims $\gamma_{\mathrm{gr}}^{Z, k}(G) = n - F_k(G)$. The 6-vertex graph
  $K_{2, 4} + \{2, 3\}$ is connected with $\delta = 2$, $F_2 = 2$, and
  $\gamma_{\mathrm{gr}}^{Z, 2} = 5 > 4 = 6 - 2$, refuting the conjecture even under the standing
  assumption $1 \le k \le \delta(G)$; $P_3$ gives a 3-vertex counterexample to the unrestricted
  statement ($\delta = 1 < 2$).
-/

public section

namespace Papers.arxiv_2212_09861

open SimpleGraph Combinatorics.Grid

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

private lemma iso_connected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Connected ↔ H.Connected := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have : Nonempty W := ⟨e hG.nonempty.some⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hG.preconnected (e.symm x) (e.symm y)
    exact ⟨(w.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩
  · have : Nonempty V := ⟨e.symm hH.nonempty.some⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hH.preconnected (e x) (e y)
    exact ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)⟩

end Helpers

/-! ### 1. Erratum 1: `thm:grid` at $n = 1$ -/

section ErratumGrid

/-- The claimed grid theorem statement: for all `m ≥ 2` and `n ≥ 1`, the $2$-Grundy domination
number of the $m \times n$ grid graph equals `m * n - 1`. -/
@[expose] def ClaimedThmGridStatement : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 1 ≤ n → (pathGraph m □ pathGraph n).kGrundyDominationNumber 2 = m * n - 1

/-- Definitional unfolding of `ClaimedThmGridStatement`. -/
lemma claimedThmGridStatement_def :
    ClaimedThmGridStatement =
      ∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
        (pathGraph m □ pathGraph n).kGrundyDominationNumber 2 = m * n - 1 := rfl

/-- For every `m ≥ 2`, the $m \times 1$ grid graph `pathGraph m □ pathGraph 1` has minimum degree
`1` (strictly below the standing requirement $k = 2$). -/
theorem pathGraph_boxProd_one_minDegree {m : ℕ} (hm : 2 ≤ m) :
    (pathGraph m □ pathGraph 1).minDegree = 1 :=
  minDegree_pathGraph_boxProd_one hm

/-- For every `m ≥ 2`, `Combinatorics.Grid.rectGridGraph m 1` has minimum degree `1`. -/
theorem rectGridGraph_n_one_minDegree {m : ℕ} (hm : 2 ≤ m) :
    (rectGridGraph m 1).minDegree = 1 := by
  have hne : Nonempty (Fin m × Fin 1) := ⟨(⟨0, by omega⟩, 0)⟩
  exact (iso_minDegree_eq (rectGridIsoBoxProd m 1)).trans (pathGraph_boxProd_one_minDegree hm)

/-- Exact $2$-Grundy domination number of `pathGraph m □ pathGraph 1` for every `m : ℕ`:
$\gamma_{\mathrm{gr}}^2(P_m \Box P_1) = m$ (in particular $\ne m \cdot 1 - 1$ for `m ≥ 2`). -/
theorem grid_n_eq_one_kGrundyDominationNumber (m : ℕ) :
    (pathGraph m □ pathGraph 1).kGrundyDominationNumber 2 = m :=
  kGrundyDominationNumber_two_grid_n_eq_one m

/-- Exact $2$-Grundy domination number of `Combinatorics.Grid.rectGridGraph m 1` for every
`m : ℕ`. -/
theorem rectGridGraph_n_eq_one_kGrundyDominationNumber (m : ℕ) :
    (rectGridGraph m 1).kGrundyDominationNumber 2 = m := by
  rw [rectGridGraph_eq_boxProd]
  exact grid_n_eq_one_kGrundyDominationNumber m

/-- For every `m ≥ 2`, `pathGraph m □ pathGraph 1` refutes the claimed `m * 1 - 1` formula. -/
theorem grid_n_eq_one_ne_claimed {m : ℕ} (hm : 2 ≤ m) :
    (pathGraph m □ pathGraph 1).kGrundyDominationNumber 2 ≠ m * 1 - 1 := by
  rw [grid_n_eq_one_kGrundyDominationNumber m]
  omega

/-- Explicit `2`-Grundy sequence witness `[(0, 0), (1, 0)]` on `pathGraph 2 □ pathGraph 1`. -/
theorem isKGrundySeq_two_pathGraph_two_boxProd_one :
    (pathGraph 2 □ pathGraph 1).IsKGrundySeq 2
      [((0 : Fin 2), (0 : Fin 1)), ((1 : Fin 2), (0 : Fin 1))] := by
  simpa [List.finRange_succ, Fin.coe_eq_castSucc] using isKGrundySeq_two_grid_n_eq_one 2

/-- Explicit `2`-Grundy sequence witness `[(0, 0), (1, 0)]` on `rectGridGraph 2 1`. -/
theorem isKGrundySeq_two_rectGridGraph_two_one :
    (rectGridGraph 2 1).IsKGrundySeq 2
      [((0 : Fin 2), (0 : Fin 1)), ((1 : Fin 2), (0 : Fin 1))] := by
  rw [rectGridGraph_eq_boxProd]
  exact isKGrundySeq_two_pathGraph_two_boxProd_one

/-- Minimal $m = 2, n = 1$ counterexample summary on `pathGraph 2 □ pathGraph 1`: minimum degree
is `1 < 2` and $\gamma_{\mathrm{gr}}^2(P_2 \Box P_1) = 2 \ne 2 \cdot 1 - 1$. -/
theorem grid_two_one_counterexample :
    (pathGraph 2 □ pathGraph 1).minDegree = 1 ∧
      (pathGraph 2 □ pathGraph 1).minDegree < 2 ∧
      (pathGraph 2 □ pathGraph 1).kGrundyDominationNumber 2 = 2 ∧
      (pathGraph 2 □ pathGraph 1).kGrundyDominationNumber 2 ≠ 2 * 1 - 1 := by
  have hdeg := pathGraph_boxProd_one_minDegree (m := 2) (by decide)
  have hval := grid_n_eq_one_kGrundyDominationNumber 2
  refine ⟨hdeg, by omega, hval, by omega⟩

/-- Minimal $m = 2, n = 1$ counterexample summary on `Combinatorics.Grid.rectGridGraph 2 1`:
minimum degree is `1 < 2` and $\gamma_{\mathrm{gr}}^2(\Gamma_{2, 1}) = 2 \ne 2 \cdot 1 - 1$. -/
theorem rectGridGraph_two_one_counterexample :
    (rectGridGraph 2 1).minDegree = 1 ∧
      (rectGridGraph 2 1).minDegree < 2 ∧
      (rectGridGraph 2 1).kGrundyDominationNumber 2 = 2 ∧
      (rectGridGraph 2 1).kGrundyDominationNumber 2 ≠ 2 * 1 - 1 := by
  have hdeg := rectGridGraph_n_one_minDegree (m := 2) (by decide)
  have hval := rectGridGraph_n_eq_one_kGrundyDominationNumber 2
  refine ⟨hdeg, by omega, hval, by omega⟩

/-- Refutation of `ClaimedThmGridStatement` (counterexample at $m = 2, n = 1$). -/
theorem not_claimedThmGridStatement : ¬ ClaimedThmGridStatement := by
  intro h
  exact grid_two_one_counterexample.2.2.2 (h 2 1 (by decide) (by decide))

end ErratumGrid

/-! ### 2. Erratum 2: Section 3 $k$-Forcing Equality Conjecture -/

section ErratumSec3

universe u

/-- Section 3 $k$-forcing equality conjecture under the standing assumptions: for every finite
connected graph `G` and every `k` with `1 ≤ k ≤ G.minDegree`,
$\gamma_{\mathrm{gr}}^{Z, k}(G) = |V(G)| - F_k(G)$. -/
@[expose] def Sec3KForcingEqualityStandingConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    G.Connected → 1 ≤ k → k ≤ G.minDegree →
      G.kZGrundyDominationNumber k = Fintype.card V - G.kForcingNumber k

/-- Definitional unfolding of `Sec3KForcingEqualityStandingConjecture`. -/
lemma sec3KForcingEqualityStandingConjecture_def :
    Sec3KForcingEqualityStandingConjecture.{u} =
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
        G.Connected → 1 ≤ k → k ≤ G.minDegree →
          G.kZGrundyDominationNumber k = Fintype.card V - G.kForcingNumber k := rfl

/-- Unrestricted Section 3 $k$-forcing equality conjecture: for every finite graph `G` and every
`k : ℕ`, $\gamma_{\mathrm{gr}}^{Z, k}(G) = |V(G)| - F_k(G)$. -/
@[expose] def Sec3KForcingEqualityUnrestricted : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ),
    G.kZGrundyDominationNumber k = Fintype.card V - G.kForcingNumber k

/-- Definitional unfolding of `Sec3KForcingEqualityUnrestricted`. -/
lemma sec3KForcingEqualityUnrestricted_def :
    Sec3KForcingEqualityUnrestricted.{u} =
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ),
        G.kZGrundyDominationNumber k = Fintype.card V - G.kForcingNumber k := rfl

/-- The minimal 6-vertex connected counterexample $K_{2, 4} + \{2, 3\}$ on `Fin 6`, with edges
`(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3)`. -/
@[expose] def errataSec3Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `errataSec3Graph`. -/
lemma errataSec3Graph_def :
    errataSec3Graph =
      { Adj := fun u v ↦
          (u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
        symm := errataSec3Graph.symm
        loopless := errataSec3Graph.loopless } := rfl

/-- Coordinate characterization of adjacency in `errataSec3Graph`. -/
@[simp, grind =] lemma errataSec3Graph_adj {u v : Fin 6} :
    errataSec3Graph.Adj u v ↔
      (u.1 < 2 ∧ 2 ≤ v.1) ∨ (2 ≤ u.1 ∧ v.1 < 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

/-- Adjacency in `errataSec3Graph` is decidable. -/
instance instDecidableRelErrataSec3GraphAdj : DecidableRel errataSec3Graph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ errataSec3Graph_adj

/-- `errataSec3Graph` is connected. -/
theorem errataSec3Graph_connected : errataSec3Graph.Connected := by
  have h0 : ∀ v : Fin 6, errataSec3Graph.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact ⟨Walk.cons (by decide : errataSec3Graph.Adj 0 2)
        (Walk.cons (by decide : errataSec3Graph.Adj 2 1) Walk.nil)⟩
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- `errataSec3Graph` has minimum degree `2` (attained at vertices `4` and `5`). -/
theorem errataSec3Graph_minDegree : errataSec3Graph.minDegree = 2 := by
  have hdeg4 : errataSec3Graph.degree 4 = 2 := by decide
  exact le_antisymm (hdeg4 ▸ errataSec3Graph.minDegree_le_degree 4)
    (errataSec3Graph.le_minDegree_of_forall_le_degree 2 fun v ↦ by fin_cases v <;> decide)

/-- Explicit sequential $2$-forcing chain `[(4, [0, 1]), (0, [2, 3])]` from `{4, 5}` in
`errataSec3Graph`. -/
theorem isKForcingSeq_errataSec3Graph :
    errataSec3Graph.IsKForcingSeq 2 ({4, 5} : Set (Fin 6)) [(4, [0, 1]), (0, [2, 3])] := by
  rw [isKForcingSeq_iff]
  intro i
  fin_cases i <;> dsimp
  · refine ⟨by rw [mem_kForcingPrefix]; exact Or.inl (by simp), by decide,
      fun v ↦ ?_, by decide, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_sdiff, mem_neighborSet,
      errataSec3Graph_adj, kForcingPrefix_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide
  · refine ⟨by rw [mem_kForcingPrefix]; exact Or.inr ⟨(4, [0, 1]), by decide, by decide⟩,
      by decide, fun v ↦ ?_, by decide, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_sdiff, mem_neighborSet,
      errataSec3Graph_adj, mem_kForcingPrefix, List.take_succ_cons, List.take_zero,
      exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide

private lemma not_isKForcingSet_of_subset_closed_finset {B : Set (Fin 6)}
    (hB : errataSec3Graph.IsKForcingSet 2 B) (C : Finset (Fin 6))
    (hBC : B ⊆ (C : Set (Fin 6))) (hCne : C ≠ Finset.univ)
    (hcard : ∀ u ∈ C, (∃ w ∉ C, errataSec3Graph.Adj u w) →
      3 ≤ (errataSec3Graph.neighborFinset u \ C).card) : False := by
  have hfix : errataSec3Graph.kForcingStep 2 (C : Set (Fin 6)) = (C : Set (Fin 6)) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (errataSec3Graph.subset_kForcingStep 2 _)
    rcases (errataSec3Graph.mem_kForcingStep 2 _ x).mp hx with hxC | ⟨u, huC, ⟨hadj, hxnot⟩, hle⟩
    · exact hxC
    · exfalso
      have huC' : u ∈ C := huC
      have hxnot' : x ∉ C := hxnot
      have heq : errataSec3Graph.neighborSet u \ (C : Set (Fin 6)) =
          ((errataSec3Graph.neighborFinset u \ C : Finset (Fin 6)) : Set (Fin 6)) := by
        ext w; simp
      rw [heq, Set.encard_coe_eq_coe_finsetCard] at hle
      have hge := hcard u huC' ⟨x, hxnot', hadj⟩
      have hlt : ((errataSec3Graph.neighborFinset u \ C).card : ℕ∞) ≤ 2 := hle
      norm_cast at hlt
      omega
  have hsub := (errataSec3Graph.kForcingClosure_mono hBC).trans
    (errataSec3Graph.kForcingClosure_le_of_kForcingStep_eq Set.Subset.rfl hfix)
  rw [(errataSec3Graph.isKForcingSet_iff 2 B).mp hB, Set.univ_subset_iff] at hsub
  exact hCne (Finset.coe_eq_univ.mp hsub)

/-- `errataSec3Graph` has $2$-forcing number `2` (upper bound from `{4, 5}`, lower bound by
checking no empty set or singleton is $2$-forcing). -/
theorem errataSec3Graph_kForcingNumber : errataSec3Graph.kForcingNumber 2 = 2 := by
  have hkf_set : errataSec3Graph.IsKForcingSet 2 ({4, 5} : Set (Fin 6)) := by
    refine isKForcingSet_of_isKForcingSeq isKForcingSeq_errataSec3Graph ?_
    ext v
    fin_cases v <;> simp
  have hle : errataSec3Graph.kForcingNumber 2 ≤ 2 := by
    calc
      errataSec3Graph.kForcingNumber 2 ≤ ({4, 5} : Set (Fin 6)).ncard :=
        errataSec3Graph.kForcingNumber_le_of_isKForcingSet hkf_set
      _ = 2 := Set.ncard_pair (by decide)
  have hge : 2 ≤ errataSec3Graph.kForcingNumber 2 := by
    refine errataSec3Graph.le_kForcingNumber_iff.mpr fun B hB ↦ ?_
    by_contra hlt
    have hlt' : B.ncard < 2 := Nat.lt_of_not_le hlt
    have hcases : B.ncard = 0 ∨ B.ncard = 1 := by omega
    rcases hcases with h0 | h1
    · have hemp : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp h0
      rw [hemp, errataSec3Graph.isKForcingSet_empty_iff 2] at hB
      exact IsEmpty.false (0 : Fin 6)
    · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
      fin_cases v
      · exact not_isKForcingSet_of_subset_closed_finset hB ({0} : Finset (Fin 6))
          (by simp) (by decide) (by decide)
      · exact not_isKForcingSet_of_subset_closed_finset hB ({1} : Finset (Fin 6))
          (by simp) (by decide) (by decide)
      · exact not_isKForcingSet_of_subset_closed_finset hB ({2} : Finset (Fin 6))
          (by simp) (by decide) (by decide)
      · exact not_isKForcingSet_of_subset_closed_finset hB ({3} : Finset (Fin 6))
          (by simp) (by decide) (by decide)
      · exact not_isKForcingSet_of_subset_closed_finset hB ({0, 1, 4} : Finset (Fin 6))
          (by simp) (by decide) (by decide)
      · exact not_isKForcingSet_of_subset_closed_finset hB ({0, 1, 5} : Finset (Fin 6))
          (by simp) (by decide) (by decide)
  exact le_antisymm hle hge

/-- Explicit $2$-$Z$-Grundy dominating sequence `[2, 4, 3, 0, 1]` of length `5` in
`errataSec3Graph`, footprinted by `[0, 1, 2, 5, 5]`. -/
theorem isKZGrundySeq_errataSec3Graph :
    errataSec3Graph.IsKZGrundySeq 2 ([2, 4, 3, 0, 1] : List (Fin 6)) := by
  refine ⟨by decide, fun i ↦ ?_⟩
  fin_cases i <;> dsimp
  · refine ⟨0, (mem_kZGrundyFootprint_iff ..).mpr ⟨by decide,
      ncard_lt_two_of_empty fun j hj ↦ absurd hj.1 (Fin.not_lt_zero j)⟩⟩
  · refine ⟨1, (mem_kZGrundyFootprint_iff ..).mpr ⟨by decide,
      ncard_lt_two_of_subset_singleton ⟨0, by decide⟩ fun j hj ↦ ?_⟩⟩
    exact Fin.ext (Nat.lt_one_iff.mp hj.1)
  · refine ⟨2, (mem_kZGrundyFootprint_iff ..).mpr ⟨by decide,
      ncard_lt_two_of_subset_singleton ⟨0, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    rw [mem_closedNeighborSet] at hjmem
    fin_cases j <;> first | rfl | exact absurd hjlt (by decide) | simp at hjmem
  · refine ⟨5, (mem_kZGrundyFootprint_iff ..).mpr ⟨by decide,
      ncard_lt_two_of_empty fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    rw [mem_closedNeighborSet] at hjmem
    fin_cases j <;> first | exact absurd hjlt (by decide) | simp at hjmem
  · refine ⟨5, (mem_kZGrundyFootprint_iff ..).mpr ⟨by decide,
      ncard_lt_two_of_subset_singleton ⟨3, by decide⟩ fun j ⟨hjlt, hjmem⟩ ↦ ?_⟩⟩
    rw [mem_closedNeighborSet] at hjmem
    fin_cases j <;> first | rfl | exact absurd hjlt (by decide) | simp at hjmem

/-- `errataSec3Graph` has $2$-$Z$-Grundy domination number `5`. -/
theorem errataSec3Graph_kZGrundyDominationNumber :
    errataSec3Graph.kZGrundyDominationNumber 2 = 5 := by
  have hle : errataSec3Graph.kZGrundyDominationNumber 2 ≤ 5 := by
    have hup := kZGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      errataSec3Graph (k := 2) (by decide) (by rw [errataSec3Graph_minDegree])
    rw [Fintype.card_fin, errataSec3Graph_minDegree] at hup
    exact hup
  have hge : 5 ≤ errataSec3Graph.kZGrundyDominationNumber 2 := by
    simpa using isKZGrundySeq_errataSec3Graph.length_le_kZGrundyDominationNumber
  exact le_antisymm hle hge

/-- Strict inequality on `errataSec3Graph`: $|V| - F_2 = 4 < 5 = \gamma_{\mathrm{gr}}^{Z, 2}$. -/
theorem errataSec3Graph_strict_ineq :
    Fintype.card (Fin 6) - errataSec3Graph.kForcingNumber 2 <
      errataSec3Graph.kZGrundyDominationNumber 2 := by
  rw [Fintype.card_fin, errataSec3Graph_kForcingNumber, errataSec3Graph_kZGrundyDominationNumber]
  decide

/-- The smaller 3-vertex connected strictness witness `pathGraph 3` (which violates the standing
condition $\delta(G) \ge k$ since $\delta(P_3) = 1 < 2$), recorded from
`strictness_witness_pathGraph_three`. -/
theorem pathGraph_three_sec3_counterexample :
    (pathGraph 3).Connected ∧
      (pathGraph 3).minDegree = 1 ∧
      (pathGraph 3).minDegree < 2 ∧
      Fintype.card (Fin 3) - (pathGraph 3).kForcingNumber 2 <
        (pathGraph 3).kZGrundyDominationNumber 2 := by
  obtain ⟨hconn, hdeg, _, _, hlt⟩ := strictness_witness_pathGraph_three
  refine ⟨hconn, hdeg, by omega, ?_⟩
  simpa [Nat.card_eq_fintype_card] using hlt

/-- The unrestricted conjecture implies the standing-hypothesis conjecture. -/
theorem sec3KForcingEqualityUnrestricted_imp_standing :
    Sec3KForcingEqualityUnrestricted.{u} → Sec3KForcingEqualityStandingConjecture.{u} :=
  fun h _ _ G _ k _ _ _ ↦ h G k

/-- Refutation of `Sec3KForcingEqualityStandingConjecture` (even under `G.Connected` and
`1 ≤ k ≤ G.minDegree`), witnessed by `errataSec3Graph` (lifted to any universe). -/
theorem not_sec3KForcingEqualityStandingConjecture :
    ¬ Sec3KForcingEqualityStandingConjecture := by
  intro h
  let e : errataSec3Graph.comap (Equiv.ulift : ULift (Fin 6) ≃ Fin 6) ≃g errataSec3Graph :=
    Iso.comap Equiv.ulift errataSec3Graph
  let G' := errataSec3Graph.comap (Equiv.ulift : ULift (Fin 6) ≃ Fin 6)
  let : DecidableRel G'.Adj :=
    fun x y ↦ inferInstanceAs (Decidable (errataSec3Graph.Adj x.down y.down))
  have hconn : G'.Connected := (iso_connected_iff e).mpr errataSec3Graph_connected
  have hdeg : G'.minDegree = 2 := (iso_minDegree_eq e).trans errataSec3Graph_minDegree
  have heq := h G' 2 hconn (by decide) (by rw [hdeg])
  have hkf : G'.kForcingNumber 2 = 2 :=
    (e.kForcingNumber_eq 2).trans errataSec3Graph_kForcingNumber
  have hkzg : G'.kZGrundyDominationNumber 2 = 5 :=
    (e.kZGrundyDominationNumber_eq 2).trans errataSec3Graph_kZGrundyDominationNumber
  rw [hkzg, hkf, Fintype.card_ulift, Fintype.card_fin] at heq
  omega

/-- Refutation of `Sec3KForcingEqualityUnrestricted` via `pathGraph 3` (and also implied by
`not_sec3KForcingEqualityStandingConjecture`). -/
theorem not_sec3KForcingEqualityUnrestricted : ¬ Sec3KForcingEqualityUnrestricted := by
  intro h
  let e : (pathGraph 3).comap (Equiv.ulift : ULift (Fin 3) ≃ Fin 3) ≃g pathGraph 3 :=
    Iso.comap Equiv.ulift (pathGraph 3)
  let G' := (pathGraph 3).comap (Equiv.ulift : ULift (Fin 3) ≃ Fin 3)
  have heq := h G' 2
  obtain ⟨_, _, hkf, hkzg, _⟩ := strictness_witness_pathGraph_three
  have hkf' : G'.kForcingNumber 2 = 1 := (e.kForcingNumber_eq 2).trans hkf
  have hkzg' : G'.kZGrundyDominationNumber 2 = 3 := (e.kZGrundyDominationNumber_eq 2).trans hkzg
  rw [hkzg', hkf', Fintype.card_ulift, Fintype.card_fin] at heq
  omega

end ErratumSec3

end Papers.arxiv_2212_09861
