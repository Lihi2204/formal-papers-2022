module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, "Odd Colorings of
   Sparse Graphs", arXiv:2201.01455, https://arxiv.org/abs/2201.01455. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01455.Basic

import PaperLib.Combinatorics.SimpleGraph.Brooks
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Maximum Average Degree and Odd Chromatic Number of Subdivided Cliques

Exact values of the maximum average degree and odd chromatic number of the `1`-subdivision $K_n^*$
(`subdividedCompleteGraph n`), the asymptotic sharpness sequence approaching `mad = 4`, the
unboundedness of odd chromatic number at threshold `4` (and realization of every natural value
below `4`), and the Brooks-contraction extension lemma for bipartite `(2, k)`-graphs avoiding
$K_{k+1}^*$, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2201.01455».maxAverageDegree_subdividedCompleteGraph`:
  `(subdividedCompleteGraph n).maxAverageDegree = 4 - 8 / ((n : ℝ) + 1)` for `1 ≤ n`.
- `Papers.«arxiv-2201.01455».oddChromaticNumber_subdividedCompleteGraph_one`,
  `Papers.«arxiv-2201.01455».oddChromaticNumber_subdividedCompleteGraph_two`,
  `Papers.«arxiv-2201.01455».oddChromaticNumber_subdividedCompleteGraph`:
  exact odd chromatic numbers of $K_1^*$ (`1`), $K_2^*$ (`3`), and $K_n^*$ (`n` for `3 ≤ n`).
- `Papers.«arxiv-2201.01455».exists_seq_mad_and_oddChromaticNumber_subdivided`:
  sequence `ε n → 0` with graphs satisfying `mad = 4 - ε n` and `χ_o = 8 / ε n - 1`.
- `Papers.«arxiv-2201.01455».oddChromaticNumberMadLtUndefined_of_four_le`,
  `Papers.«arxiv-2201.01455».exists_graph_mad_lt_four_oddChromaticNumber_eq`:
  unboundedness of `oddChromaticNumberSetOfMadLt α` for `4 ≤ α` and attainment of every `n : ℕ`
  with `mad < 4`.
- `Papers.«arxiv-2201.01455».oddColorable_of_bipartite_degTwo_degK_of_subdividedCompleteGraph_free`
  odd `k`-colorability of `(2, k)`-bipartite $K_{k+1}^*$-free graphs via Brooks' theorem.

## Source correspondence

Formalizes `draft.tex` (`arXiv:2201.01455v1`) Section 2
(`\label{lem1,mad4lem}`, `\label{cor1}`, `\label{cor2}`), the matching introductory sequence
statement, and the shared contraction argument of `\label{6color-cor}` and `\label{5color-cor}`.

## Formalization notes

At `n = 2`, `subdividedCompleteGraph 2` is isomorphic to $P_3$ and satisfies
`(subdividedCompleteGraph 2).oddChromaticNumber = 3 ≠ 2`, whereas `\label{lem1,mad4lem}` in
`draft.tex` states $\chi_o(K_n^*) = n$ without excluding `n = 2`. Using `ε n = 8 / (n + 3)` and
`subdividedCompleteGraph (n + 2)` validates `\label{cor1}` unconditionally for all `n ≥ 1`. See
`README.md#formalization-notes`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_01455

/-! ### 1. Degrees and Cardinalities of `subdividedCompleteGraph` -/

section SubdividedCompleteDegrees

private lemma two_mul_card_edgeFinset_top (n : ℕ) :
    2 * #(⊤ : SimpleGraph (Fin n)).edgeFinset = n * (n - 1) := by
  have hshake := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa [Fintype.card_fin] using SimpleGraph.IsRegularOfDegree.top (V := Fin n)
  have hsum : ∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n * (n - 1) := by
    simp [hreg.degree_eq]
  omega

private def oneSubdivVertexTopEquiv (n : ℕ) :
    SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)) ≃
      Fin n ⊕ ↥(⊤ : SimpleGraph (Fin n)).edgeFinset :=
  Equiv.sumCongr (Equiv.refl _)
    { toFun := fun e ↦ ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_oneSubdivVertex_top (n : ℕ) :
    2 * Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) = n * (n + 1) := by
  have hsum : Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) =
      n + #(⊤ : SimpleGraph (Fin n)).edgeFinset := by
    rw [Fintype.card_congr (oneSubdivVertexTopEquiv n), Fintype.card_sum, Fintype.card_fin,
      Fintype.card_coe]
  rw [hsum]
  have hedge := two_mul_card_edgeFinset_top n
  cases n with
  | zero =>
    have h0 : #(⊤ : SimpleGraph (Fin 0)).edgeFinset = 0 := by decide
    rw [h0]
  | succ m =>
    have hm : (m + 1) - 1 = m := Nat.succ_sub_one m
    rw [hm] at hedge
    nlinarith

private lemma degree_subdividedCompleteGraph_inl (n : ℕ) (v : Fin n) :
    (subdividedCompleteGraph n).degree (.inl v) = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : #((subdividedCompleteGraph n).neighborFinset (.inl v)) =
      #((⊤ : SimpleGraph (Fin n)).neighborFinset v) := by
    refine (Finset.card_bij
      (fun u hu ↦ .inr ⟨s(v, u), (SimpleGraph.mem_edgeSet _).mpr
        (((⊤ : SimpleGraph (Fin n)).mem_neighborFinset v u).mp hu)⟩)
      ?_ ?_ ?_).symm
    · intro u hu
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((subdividedCompleteGraph_adj_inl_inr n v _).mpr (Sym2.mem_mk_left v u))
    · intro u₁ _ u₂ hu₂ h
      have he := congrArg Subtype.val (Sum.inr.inj h)
      simp only [Sym2.eq_iff] at he
      rcases he with ⟨_, h12⟩ | ⟨hv2, _⟩
      · exact h12
      · exact absurd hv2.symm
          (((⊤ : SimpleGraph (Fin n)).mem_neighborFinset v u₂).mp hu₂).ne'
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      rcases y with w | ⟨e, he⟩
      · exact absurd hy (subdividedCompleteGraph_adj_inl_inl n v w)
      · rw [subdividedCompleteGraph_adj_inl_inr] at hy
        induction e using Sym2.ind with | _ a b =>
        have hab : (⊤ : SimpleGraph (Fin n)).Adj a b := (SimpleGraph.mem_edgeSet _).mp he
        simp only [Sym2.mem_iff] at hy
        rcases hy with rfl | rfl
        · exact ⟨b, ((⊤ : SimpleGraph (Fin n)).mem_neighborFinset v b).mpr hab, rfl⟩
        · exact ⟨a, ((⊤ : SimpleGraph (Fin n)).mem_neighborFinset v a).mpr hab.symm,
            congrArg Sum.inr (Subtype.ext Sym2.eq_swap)⟩
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree]
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    simpa [Fintype.card_fin] using SimpleGraph.IsRegularOfDegree.top (V := Fin n)
  exact hreg.degree_eq v

private lemma neighborFinset_subdividedCompleteGraph_inr (n : ℕ)
    (e : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet}) :
    (subdividedCompleteGraph n).neighborFinset (.inr e) =
      e.1.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
  constructor
  · intro hy
    rcases y with v | e'
    · rw [subdividedCompleteGraph_adj_inr_inl] at hy
      exact ⟨v, Sym2.mem_toFinset.mpr hy, rfl⟩
    · exact absurd hy (subdividedCompleteGraph_adj_inr_inr n e e')
  · rintro ⟨v, hv, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [subdividedCompleteGraph_adj_inr_inl]
    exact Sym2.mem_toFinset.mp hv

private lemma not_isDiag_of_mem_top_edgeSet {n : ℕ}
    (e : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet}) : ¬ e.1.IsDiag := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
  simpa using he

private lemma degree_subdividedCompleteGraph_inr (n : ℕ)
    (e : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet}) :
    (subdividedCompleteGraph n).degree (.inr e) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_subdividedCompleteGraph_inr,
    Finset.card_map]
  exact Sym2.card_toFinset_of_not_isDiag e.1 (not_isDiag_of_mem_top_edgeSet e)

private lemma sum_degrees_subdividedCompleteGraph (n : ℕ) :
    ∑ x : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)),
      (subdividedCompleteGraph n).degree x = 2 * n * (n - 1) := by
  rw [Fintype.sum_equiv (oneSubdivVertexTopEquiv n) _
    (fun
      | .inl v => (subdividedCompleteGraph n).degree (.inl v)
      | .inr e => (subdividedCompleteGraph n).degree
          (.inr ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩))
    (fun x ↦ by rcases x with v | e <;> rfl)]
  rw [Fintype.sum_sum_type]
  have h1 : ∑ v : Fin n, (subdividedCompleteGraph n).degree (.inl v) = n * (n - 1) := by
    simp [degree_subdividedCompleteGraph_inl]
  have h2 : ∑ e : ↥(⊤ : SimpleGraph (Fin n)).edgeFinset,
      (subdividedCompleteGraph n).degree (.inr ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩) =
      n * (n - 1) := by
    simp only [degree_subdividedCompleteGraph_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
    rw [mul_comm, two_mul_card_edgeFinset_top]
  rw [h1, h2]
  ring

end SubdividedCompleteDegrees

/-! ### 2. Maximum Average Degree and Odd Chromatic Number of $K_n^*$ -/

section Lemma1

/-- The maximum average degree of `subdividedCompleteGraph n` equals `4 - 8 / ((n : ℝ) + 1)` for
all `1 ≤ n`. -/
theorem maxAverageDegree_subdividedCompleteGraph {n : ℕ} (hn : 1 ≤ n) :
    (subdividedCompleteGraph n).maxAverageDegree = 4 - 8 / ((n : ℝ) + 1) := by
  let G := subdividedCompleteGraph n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hnonneg : 0 ≤ 4 - 8 / ((n : ℝ) + 1) := by
    have hle : 8 / ((n : ℝ) + 1) ≤ 4 := by
      rw [div_le_iff₀ hn1_pos]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      linarith
    linarith
  apply le_antisymm
  · rw [SimpleGraph.maxAverageDegree_le_iff hnonneg]
    intro S hS
    rw [SimpleGraph.inducedAverageDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    let w : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)) →
        SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)) → ℝ
      | .inl _, .inr _ => 4 / ((n : ℝ) + 1)
      | .inr _, .inl _ => 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)
      | _, _ => 0
    have hw_sum : ∀ x y, G.Adj x y → w x y + w y x = 2 := by
      intro x y hxy
      rcases x with u | e <;> rcases y with v | e'
      · exact absurd hxy (subdividedCompleteGraph_adj_inl_inl n u v)
      · dsimp only [w]; field_simp; ring
      · dsimp only [w]; field_simp; ring
      · exact absurd hxy (subdividedCompleteGraph_adj_inr_inr n e e')
    have hsum_eq : (∑ x ∈ S, (#(S.filter (G.Adj x)) : ℝ)) =
        ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then w x y else 0) := by
      have hLHS : (∑ x ∈ S, (#(S.filter (G.Adj x)) : ℝ)) =
          ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_filter]
        push_cast
        rfl
      let B := ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then w x y else 0)
      have hB_swap : B = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then w y x else 0) := by
        dsimp only [B]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [G.adj_comm]
      have h2B : 2 * B = 2 * ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
        calc 2 * B = B + B := by ring
          _ = (∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then w x y else 0)) +
                (∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then w y x else 0)) := by
              conv_lhs => rhs; rw [hB_swap]
          _ = ∑ x ∈ S, ∑ y ∈ S,
                ((if G.Adj x y then w x y else 0) + (if G.Adj x y then w y x else 0)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_add_distrib).symm
          _ = ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (2 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              split_ifs with h
              · exact hw_sum x y h
              · ring
          _ = 2 * ∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              split_ifs <;> ring
      rw [hLHS]; linarith
    have hrow : ∀ x ∈ S, (∑ y ∈ S, (if G.Adj x y then w x y else 0)) ≤ 4 - 8 / ((n : ℝ) + 1) := by
      intro x _
      have hsub : S.filter (G.Adj x) ⊆ G.neighborFinset x := fun y hy ↦
        (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2
      have hcard_le : (#(S.filter (G.Adj x)) : ℝ) ≤ (G.degree x : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (G.card_neighborFinset_eq_degree x).le
      rcases x with v | e
      · have hsum_x : (∑ y ∈ S, (if G.Adj (.inl v) y then w (.inl v) y else 0)) =
            (#(S.filter (G.Adj (.inl v))) : ℝ) * (4 / ((n : ℝ) + 1)) := by
          rw [← Finset.sum_filter (p := G.Adj (.inl v)) (s := S)
            (f := fun y ↦ w (.inl v) y)]
          have hconst : ∀ y ∈ S.filter (G.Adj (.inl v)),
              w (.inl v) y = 4 / ((n : ℝ) + 1) := by
            intro y hy
            have hadj := (Finset.mem_filter.mp hy).2
            rcases y with u | e'
            · exact absurd hadj (subdividedCompleteGraph_adj_inl_inl n v u)
            · rfl
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hdeg_v : (G.degree (.inl v) : ℝ) = (n : ℝ) - 1 := by
          have hd := degree_subdividedCompleteGraph_inl n v
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn, Nat.cast_one]
          rw [hd, hcast]
        have hbound : (#(S.filter (G.Adj (.inl v))) : ℝ) * (4 / ((n : ℝ) + 1)) ≤
            ((n : ℝ) - 1) * (4 / ((n : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
        calc (∑ y ∈ S, (if G.Adj (.inl v) y then w (.inl v) y else 0))
            = (#(S.filter (G.Adj (.inl v))) : ℝ) * (4 / ((n : ℝ) + 1)) := hsum_x
          _ ≤ ((n : ℝ) - 1) * (4 / ((n : ℝ) + 1)) := hbound
          _ = 4 - 8 / ((n : ℝ) + 1) := by field_simp; ring
      · have hsum_x : (∑ y ∈ S, (if G.Adj (.inr e) y then w (.inr e) y else 0)) =
            (#(S.filter (G.Adj (.inr e))) : ℝ) * (2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
          rw [← Finset.sum_filter (p := G.Adj (.inr e)) (s := S)
            (f := fun y ↦ w (.inr e) y)]
          have hconst : ∀ y ∈ S.filter (G.Adj (.inr e)),
              w (.inr e) y = 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
            intro y hy
            have hadj := (Finset.mem_filter.mp hy).2
            rcases y with u | e'
            · rfl
            · exact absurd hadj (subdividedCompleteGraph_adj_inr_inr n e e')
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have h1 : (0 : ℝ) ≤ 2 * ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          positivity
        have hdeg_e : (G.degree (.inr e) : ℝ) = 2 := by
          exact_mod_cast degree_subdividedCompleteGraph_inr n e
        calc (∑ y ∈ S, (if G.Adj (.inr e) y then w (.inr e) y else 0))
            = (#(S.filter (G.Adj (.inr e))) : ℝ) * (2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)) := hsum_x
          _ ≤ 2 * (2 * ((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ h1
              linarith
          _ = 4 - 8 / ((n : ℝ) + 1) := by field_simp; ring
    rw [hsum_eq]
    calc (∑ x ∈ S, ∑ y ∈ S, (if G.Adj x y then w x y else 0))
        ≤ ∑ _x ∈ S, (4 - 8 / ((n : ℝ) + 1)) := Finset.sum_le_sum hrow
      _ = (4 - 8 / ((n : ℝ) + 1)) * (#S : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have : Nonempty (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) := ⟨.inl ⟨0, hn⟩⟩
    have havg := G.averageDegree_le_maxAverageDegree
    rw [G.averageDegree_eq_sum_degrees_div] at havg
    have hsum : (∑ x : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)),
        (G.degree x : ℝ)) = 2 * (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat : (∑ x : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)),
          (G.degree x : ℝ)) = ((2 * n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast sum_degrees_subdividedCompleteGraph n
      have hcast : ((2 * n * (n - 1) : ℕ) : ℝ) = 2 * (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one]
      rw [hnat, hcast]
    have hcard : 2 * (Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) : ℝ) =
        (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast card_oneSubdivVertex_top n
    have heq : (∑ x : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)), (G.degree x : ℝ)) /
        (Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) : ℝ) =
        4 - 8 / ((n : ℝ) + 1) := by
      rw [hsum]
      have hcard' :
          (Fintype.card (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) : ℝ) =
            (n : ℝ) * ((n : ℝ) + 1) / 2 := by linarith
      rw [hcard']
      field_simp
      ring
    linarith

/-- The `1`-subdivision of $K_1$ has odd chromatic number `1`. -/
theorem oddChromaticNumber_subdividedCompleteGraph_one :
    (subdividedCompleteGraph 1).oddChromaticNumber = 1 := by
  apply le_antisymm
  · have hle := (subdividedCompleteGraph 1).oddChromaticNumber_le_card
    have hc := card_oneSubdivVertex_top 1
    omega
  · rw [SimpleGraph.le_oddChromaticNumber_iff]
    intro l hl hcol
    obtain ⟨c, _⟩ := SimpleGraph.oddColorable_iff.mp hcol
    exact absurd (c (.inl 0)).isLt (by omega)

/-- The `1`-subdivision of $K_2$ (a path of length `2` on `3` vertices) has odd chromatic number
`3`. -/
theorem oddChromaticNumber_subdividedCompleteGraph_two :
    (subdividedCompleteGraph 2).oddChromaticNumber = 3 := by
  apply le_antisymm
  · have hle := (subdividedCompleteGraph 2).oddChromaticNumber_le_card
    have hc := card_oneSubdivVertex_top 2
    omega
  · rw [SimpleGraph.le_oddChromaticNumber_iff]
    intro l hl hcol
    obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp hcol
    let e₀ : {e : Sym2 (Fin 2) // e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet} :=
      ⟨s(0, 1), (SimpleGraph.mem_edgeSet _).mpr (by decide)⟩
    have hadj0 : (subdividedCompleteGraph 2).Adj (.inr e₀) (.inl 0) :=
      (subdividedCompleteGraph_adj_inr_inl 2 e₀ 0).mpr (Sym2.mem_mk_left 0 1)
    have hadj1 : (subdividedCompleteGraph 2).Adj (.inr e₀) (.inl 1) :=
      (subdividedCompleteGraph_adj_inr_inl 2 e₀ 1).mpr (Sym2.mem_mk_right 0 1)
    have h0e : c (.inl 0) ≠ c (.inr e₀) := hc.isProperColoring hadj0.symm
    have h1e : c (.inl 1) ≠ c (.inr e₀) := hc.isProperColoring hadj1.symm
    have hd : (subdividedCompleteGraph 2).degree (.inr e₀) = 2 :=
      degree_subdividedCompleteGraph_inr 2 e₀
    have h01 : c (.inl 0) ≠ c (.inl 1) :=
      (SimpleGraph.admitsOddColorAt_of_degree_two_iff_ne hd hadj0 hadj1 (by decide)).mp
        (hc.admitsOddColorAt (.inr e₀))
    have h0_lt := (c (.inl 0)).isLt
    have h1_lt := (c (.inl 1)).isLt
    have he_lt := (c (.inr e₀)).isLt
    have hv0e : (c (.inl 0)).val ≠ (c (.inr e₀)).val := Fin.val_ne_of_ne h0e
    have hv1e : (c (.inl 1)).val ≠ (c (.inr e₀)).val := Fin.val_ne_of_ne h1e
    have hv01 : (c (.inl 0)).val ≠ (c (.inl 1)).val := Fin.val_ne_of_ne h01
    omega

/-- For every `3 ≤ n`, the `1`-subdivision `subdividedCompleteGraph n` has odd chromatic number
equal to `n`. -/
theorem oddChromaticNumber_subdividedCompleteGraph {n : ℕ} (hn : 3 ≤ n) :
    (subdividedCompleteGraph n).oddChromaticNumber = n := by
  let G := subdividedCompleteGraph n
  apply le_antisymm
  · rw [SimpleGraph.oddChromaticNumber_le_iff, SimpleGraph.oddColorable_iff]
    let S : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet} → Finset (Fin n) :=
      fun e ↦ Finset.univ.filter fun a : Fin n ↦ a ∉ e.1
    have hSne : ∀ e, (S e).Nonempty := fun e ↦ by
      have hcard_e : #e.1.toFinset = 2 :=
        Sym2.card_toFinset_of_not_isDiag e.1 (not_isDiag_of_mem_top_edgeSet e)
      have hlt : #e.1.toFinset < #(Finset.univ : Finset (Fin n)) := by
        rw [hcard_e, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, fun hmem ↦ ha (Sym2.mem_toFinset.mpr hmem)⟩⟩
    let c : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n)) → Fin n
      | .inl v => v
      | .inr e => (S e).min' (hSne e)
    refine ⟨c, ?_, ?_⟩
    · intro x y hxy
      rcases x with u | e <;> rcases y with v | e'
      · exact absurd hxy (subdividedCompleteGraph_adj_inl_inl n u v)
      · rw [subdividedCompleteGraph_adj_inl_inr] at hxy
        intro heq
        change u = (S e').min' (hSne e') at heq
        have hmem := (Finset.mem_filter.mp ((S e').min'_mem (hSne e'))).2
        exact hmem (heq ▸ hxy)
      · rw [subdividedCompleteGraph_adj_inr_inl] at hxy
        intro heq
        change (S e).min' (hSne e) = v at heq
        have hmem := (Finset.mem_filter.mp ((S e).min'_mem (hSne e))).2
        exact hmem (heq.symm ▸ hxy)
      · exact absurd hxy (subdividedCompleteGraph_adj_inr_inr n e e')
    · intro x
      rcases x with v | e
      · intro _
        let u₀ : Fin n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        let α₀ : Fin n :=
          if v.val = 0 then ⟨2, by omega⟩
          else if v.val = 1 then ⟨2, by omega⟩
          else ⟨1, by omega⟩
        have hu₀v : u₀ ≠ v := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only [u₀] at hv
          simp only [apply_ite Fin.val] at hv
          split_ifs at hv <;> omega
        have he₀_mem : s(v, u₀) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet :=
          (SimpleGraph.mem_edgeSet _).mpr hu₀v.symm
        let e₀ : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet} :=
          ⟨s(v, u₀), he₀_mem⟩
        have hc_e₀ : c (.inr e₀) = α₀ := by
          change (S e₀).min' (hSne e₀) = α₀
          apply le_antisymm
          · apply Finset.min'_le
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [e₀, Sym2.mem_iff, not_or]
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have hv := congrArg Fin.val h
              dsimp only [α₀] at hv
              simp only [apply_ite Fin.val] at hv
              split_ifs at hv <;> omega
            · have hv := congrArg Fin.val h
              dsimp only [α₀, u₀] at hv
              simp only [apply_ite Fin.val] at hv
              split_ifs at hv; omega
          · apply Finset.le_min'
            intro b hb
            have hb_not := (Finset.mem_filter.mp hb).2
            simp only [e₀, Sym2.mem_iff, not_or] at hb_not
            have hbv : b.val ≠ v.val := fun h ↦ hb_not.1 (Fin.ext h)
            have hbu : b.val ≠ u₀.val := fun h ↦ hb_not.2 (Fin.ext h)
            change α₀.val ≤ b.val
            dsimp only [α₀, u₀] at hbu ⊢
            simp only [apply_ite Fin.val] at hbu ⊢
            split_ifs at hbu ⊢ <;> omega
        have huniq : ∀ e' : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet},
            v ∈ e'.1 → c (.inr e') = α₀ → e' = e₀ := by
          intro e' hve' hc_e'
          rcases e' with ⟨e', he'⟩
          induction e' using Sym2.ind with | _ a b =>
          have hab : a ≠ b := (SimpleGraph.mem_edgeSet _).mp he'
          simp only [Sym2.mem_iff] at hve'
          have hex_u : ∃ u : Fin n, u ≠ v ∧ s(a, b) = s(v, u) := by
            rcases hve' with rfl | rfl
            · exact ⟨b, hab.symm, rfl⟩
            · exact ⟨a, hab, Sym2.eq_swap⟩
          obtain ⟨u, _, heq_s⟩ := hex_u
          by_cases hu0 : u = u₀
          · apply Subtype.ext
            simp only [e₀, heq_s, hu0]
          · exfalso
            have hu₀_not : u₀ ∉ s(a, b) := by
              rw [heq_s]
              simp only [Sym2.mem_iff, not_or]
              exact ⟨hu₀v, fun h ↦ hu0 h.symm⟩
            have hle_u₀ : c (.inr ⟨s(a, b), he'⟩) ≤ u₀ :=
              Finset.min'_le _ u₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_not⟩)
            have hlt_α₀ : u₀ < α₀ := by
              change u₀.val < α₀.val
              dsimp only [u₀, α₀]
              simp only [apply_ite Fin.val]
              split_ifs <;> omega
            exact (lt_of_le_of_lt hle_u₀ hlt_α₀).ne hc_e'
        refine ⟨α₀, ?_⟩
        rw [SimpleGraph.hasOddColorAt_iff]
        have hcol_eq : G.colorClassNeighbors c (.inl v) α₀ = {.inr e₀} := by
          ext y
          rw [SimpleGraph.mem_colorClassNeighbors_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hy_adj, hy_c⟩
            rcases y with w | e'
            · exact absurd hy_adj (subdividedCompleteGraph_adj_inl_inl n v w)
            · rw [subdividedCompleteGraph_adj_inl_inr] at hy_adj
              exact congrArg Sum.inr (huniq e' hy_adj hy_c)
          · rintro rfl
            refine ⟨(subdividedCompleteGraph_adj_inl_inr n v e₀).mpr ?_, hc_e₀⟩
            exact Sym2.mem_mk_left v u₀
        rw [hcol_eq, Finset.card_singleton]
        exact odd_one
      · rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        have hab : a ≠ b := (SimpleGraph.mem_edgeSet _).mp he
        have hadja : G.Adj (.inr ⟨s(a, b), he⟩) (.inl a) :=
          (subdividedCompleteGraph_adj_inr_inl n ⟨s(a, b), he⟩ a).mpr (Sym2.mem_mk_left a b)
        have hadjb : G.Adj (.inr ⟨s(a, b), he⟩) (.inl b) :=
          (subdividedCompleteGraph_adj_inr_inl n ⟨s(a, b), he⟩ b).mpr (Sym2.mem_mk_right a b)
        have hd : G.degree (.inr ⟨s(a, b), he⟩) = 2 :=
          degree_subdividedCompleteGraph_inr n ⟨s(a, b), he⟩
        have hne : (Sum.inl a : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) ≠ .inl b :=
          fun h ↦ hab (Sum.inl.inj h)
        have hcne : c (.inl a) ≠ c (.inl b) := hab
        exact (SimpleGraph.admitsOddColorAt_of_degree_two_iff_ne hd hadja hadjb hne).mpr hcne
  · obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp (SimpleGraph.oddChromaticNumber_spec G)
    have hinj : Function.Injective (fun v : Fin n ↦ c (.inl v)) := by
      intro u v h_eq
      by_contra huv
      let e : {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet} :=
        ⟨s(u, v), (SimpleGraph.mem_edgeSet _).mpr huv⟩
      have hadju : G.Adj (.inr e) (.inl u) :=
        (subdividedCompleteGraph_adj_inr_inl n e u).mpr (Sym2.mem_mk_left u v)
      have hadjv : G.Adj (.inr e) (.inl v) :=
        (subdividedCompleteGraph_adj_inr_inl n e v).mpr (Sym2.mem_mk_right u v)
      have hd : G.degree (.inr e) = 2 := degree_subdividedCompleteGraph_inr n e
      have hne : (Sum.inl u : SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin n))) ≠ .inl v :=
        fun h ↦ huv (Sum.inl.inj h)
      have hcne : c (.inl u) ≠ c (.inl v) :=
        (SimpleGraph.admitsOddColorAt_of_degree_two_iff_ne hd hadju hadjv hne).mp
          (hc.admitsOddColorAt (.inr e))
      exact hcne h_eq
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

end Lemma1

/-! ### 3. Asymptotic Sequence and Unboundedness Above `mad = 4` -/

section Corollaries1And2

/-- There exists a positive sequence `ε n → 0` such that for each `n ≥ 1`, some finite graph has
maximum average degree `4 - ε n` and odd chromatic number `8 / ε n - 1`. -/
theorem exists_seq_mad_and_oddChromaticNumber_subdivided :
    ∃ ε : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 < ε n) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
          G.maxAverageDegree = 4 - ε n ∧ (G.oddChromaticNumber : ℝ) = 8 / ε n - 1 := by
  refine ⟨fun n ↦ 8 / ((n : ℝ) + 3), ?_, ?_, ?_⟩
  · intro n _
    positivity
  · have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  · intro n hn
    let H := subdividedCompleteGraph (n + 2)
    let e := Fintype.equivFin (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin (n + 2))))
    let G : SimpleGraph (Fin (Fintype.card
        (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin (n + 2)))))) := H.map e.toEmbedding
    let φ : H ≃g G := SimpleGraph.Iso.map e H
    refine ⟨_, G, ?_, ?_⟩
    · rw [← φ.maxAverageDegree_eq, maxAverageDegree_subdividedCompleteGraph (by omega)]
      push_cast
      ring
    · rw [← φ.oddChromaticNumber_eq, oddChromaticNumber_subdividedCompleteGraph (by omega)]
      push_cast
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      field_simp
      ring

/-- For every `α ≥ 4`, the set of odd chromatic numbers of finite simple graphs with maximum
average degree strictly less than `α` is unbounded above. -/
theorem oddChromaticNumberMadLtUndefined_of_four_le {α : ℝ} (hα : 4 ≤ α) :
    OddChromaticNumberMadLtUndefined α := by
  rw [oddChromaticNumberMadLtUndefined_iff]
  rintro ⟨M, hM⟩
  let n : ℕ := max (M + 1) 3
  have hn3 : 3 ≤ n := le_max_right _ _
  have hmad : (subdividedCompleteGraph n).maxAverageDegree < α := by
    rw [maxAverageDegree_subdividedCompleteGraph (by omega)]
    have hpos : (0 : ℝ) < 8 / ((n : ℝ) + 1) := by positivity
    linarith
  have hmem : (subdividedCompleteGraph n).oddChromaticNumber ∈ oddChromaticNumberSetOfMadLt α :=
    oddChromaticNumber_mem_oddChromaticNumberSetOfMadLt hmad
  have hle := hM hmem
  rw [oddChromaticNumber_subdividedCompleteGraph hn3] at hle
  have hM1 : M + 1 ≤ n := le_max_left _ _
  omega

/-- Every natural number `n` is realized as the odd chromatic number of some finite simple graph
with maximum average degree strictly less than `4`. -/
theorem exists_graph_mad_lt_four_oddChromaticNumber_eq (n : ℕ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
      G.maxAverageDegree < 4 ∧ G.oddChromaticNumber = n := by
  rcases n with _ | _ | _ | m
  · refine ⟨0, ⊥, ?_, ?_⟩
    · simp
    · exact Nat.eq_zero_of_le_zero
        (SimpleGraph.oddChromaticNumber_le (SimpleGraph.oddColorable_of_isEmpty ⊥ 0))
  · refine ⟨1, ⊤, ?_, ?_⟩
    · rw [SimpleGraph.maxAverageDegree_top]; norm_num
    · rw [SimpleGraph.oddChromaticNumber_top, Fintype.card_fin]
  · refine ⟨2, ⊤, ?_, ?_⟩
    · rw [SimpleGraph.maxAverageDegree_top]; norm_num
    · rw [SimpleGraph.oddChromaticNumber_top, Fintype.card_fin]
  · let k : ℕ := m + 3
    let H := subdividedCompleteGraph k
    let e := Fintype.equivFin (SimpleGraph.OneSubdivVertex (⊤ : SimpleGraph (Fin k)))
    let G := H.map e.toEmbedding
    let φ : H ≃g G := SimpleGraph.Iso.map e H
    refine ⟨_, G, ?_, ?_⟩
    · rw [← φ.maxAverageDegree_eq, maxAverageDegree_subdividedCompleteGraph (by omega)]
      have hpos : (0 : ℝ) < 8 / ((k : ℝ) + 1) := by positivity
      linarith
    · rw [← φ.oddChromaticNumber_eq, oddChromaticNumber_subdividedCompleteGraph (by omega)]

end Corollaries1And2

/-! ### 4. Brooks Contraction Lemma for `(2, k)`-Bipartite $K_{k+1}^*$-Free Graphs -/

section BrooksSubdivision

/-- If `G` is bipartite with parts `A` (all of degree `2`) and `B` (all of degree `k ≥ 5`), and
`G` contains no `1`-subdivision of $K_{k+1}$, then `G` is odd `k`-colorable. -/
theorem oddColorable_of_bipartite_degTwo_degK_of_subdividedCompleteGraph_free
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k) (A B : Finset V) (hdisj : Disjoint A B)
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B)
    (hdegA : ∀ w ∈ A, G.degree w = 2)
    (hnbrA : ∀ w ∈ A, ∀ u : V, G.Adj w u → u ∈ B)
    (hdegB : ∀ v ∈ B, G.degree v = k)
    (hnbrB : ∀ v ∈ B, ∀ w : V, G.Adj v w → w ∈ A)
    (hfree : (subdividedCompleteGraph (k + 1)).Free G) : G.OddColorable k := by
  classical
  let H : SimpleGraph ↥(B : Set V) :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ w ∈ A, G.Adj w u.1 ∧ G.Adj w v.1
      symm := ⟨fun _ _ ⟨hne, w, hwA, hwu, hwv⟩ ↦ ⟨hne.symm, w, hwA, hwv, hwu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hdegH : ∀ u : ↥(B : Set V), H.degree u ≤ k := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdegB u.1 u.2,
      ← G.card_neighborFinset_eq_degree]
    let f : ↥(B : Set V) → V := fun v ↦
      if hv : H.Adj u v then hv.2.choose else u.1
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro v hv
      have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
      have hw := hadj.2.choose_spec
      simp only [f, hadj, ↓reduceDIte]
      exact Finset.mem_coe.mpr ((G.mem_neighborFinset u.1 _).mpr hw.2.1.symm)
    · intro v₁ hv₁ v₂ hv₂ hfeq
      have hadj₁ : H.Adj u v₁ := (H.mem_neighborFinset u v₁).mp hv₁
      have hadj₂ : H.Adj u v₂ := (H.mem_neighborFinset u v₂).mp hv₂
      simp only [f, hadj₁, hadj₂, ↓reduceDIte] at hfeq
      set w := hadj₁.2.choose
      have hw₁ := hadj₁.2.choose_spec
      have hw₂ := hadj₂.2.choose_spec
      have hwA : w ∈ A := hw₁.1
      have hwu : G.Adj w u.1 := hw₁.2.1
      have hwv₁ : G.Adj w v₁.1 := hw₁.2.2
      have hwv₂ : G.Adj w v₂.1 := hfeq ▸ hw₂.2.2
      have hdw : G.degree w = 2 := hdegA w hwA
      have hv₁u : v₁.1 ≠ u.1 := fun h ↦ hadj₁.1.symm (Subtype.ext h)
      have hv₂u : v₂.1 ≠ u.1 := fun h ↦ hadj₂.1.symm (Subtype.ext h)
      exact Subtype.ext ((G.otherNeighbor_eq_of_adj hdw hwu hwv₁ hv₁u).symm.trans
        (G.otherNeighbor_eq_of_adj hdw hwu hwv₂ hv₂u))
  have hcf : H.CliqueFree (k + 1) := by
    intro S hS
    have hcardS : Fintype.card S = k + 1 := by simp [hS.2]
    let eS : S ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcardS
    let f : Fin (k + 1) → ↥(B : Set V) := fun i ↦ (eS.symm i).1
    have hf_inj : Function.Injective f := fun i j h ↦
      eS.symm.injective (Subtype.ext h)
    have hf_adj : ∀ {i j : Fin (k + 1)}, i ≠ j → H.Adj (f i) (f j) := fun hij ↦
      hS.1 (eS.symm _).2 (eS.symm _).2 (fun h ↦ hij (hf_inj h))
    have hex_w : ∀ e : {e : Sym2 (Fin (k + 1)) //
        e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeSet},
        ∃ w ∈ A, ∀ i ∈ e.1, G.Adj w (f i).1 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := (SimpleGraph.mem_edgeSet _).mp he
      obtain ⟨w, hwA, hwa, hwb⟩ := (hf_adj hab).2
      refine ⟨w, hwA, fun i hi ↦ ?_⟩
      simp only [Sym2.mem_iff] at hi
      rcases hi with rfl | rfl
      exacts [hwa, hwb]
    let w : {e : Sym2 (Fin (k + 1)) // e ∈ (⊤ : SimpleGraph (Fin (k + 1))).edgeSet} → V :=
      fun e ↦ (hex_w e).choose
    have hw_spec : ∀ e, w e ∈ A ∧ ∀ i ∈ e.1, G.Adj (w e) (f i).1 := fun e ↦
      (hex_w e).choose_spec
    have hw_inj : Function.Injective w := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hweq
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have hab₁ : a₁ ≠ b₁ := (SimpleGraph.mem_edgeSet _).mp he₁
      have hab₂ : a₂ ≠ b₂ := (SimpleGraph.mem_edgeSet _).mp he₂
      have hwA : w ⟨s(a₁, b₁), he₁⟩ ∈ A := (hw_spec ⟨s(a₁, b₁), he₁⟩).1
      have hdw : G.degree (w ⟨s(a₁, b₁), he₁⟩) = 2 := hdegA _ hwA
      have ha₁ := (hw_spec ⟨s(a₁, b₁), he₁⟩).2 a₁ (Sym2.mem_mk_left a₁ b₁)
      have hb₁ := (hw_spec ⟨s(a₁, b₁), he₁⟩).2 b₁ (Sym2.mem_mk_right a₁ b₁)
      have ha₂ := hweq ▸ (hw_spec ⟨s(a₂, b₂), he₂⟩).2 a₂ (Sym2.mem_mk_left a₂ b₂)
      have hb₂ := hweq ▸ (hw_spec ⟨s(a₂, b₂), he₂⟩).2 b₂ (Sym2.mem_mk_right a₂ b₂)
      have hN : G.neighborFinset (w ⟨s(a₁, b₁), he₁⟩) = {(f a₁).1, (f b₁).1} :=
        G.neighborFinset_eq_pair_of_degree_two hdw ha₁ hb₁
          (fun h ↦ hab₁ (hf_inj (Subtype.ext h)))
      have ha₂_mem : (f a₂).1 ∈ ({(f a₁).1, (f b₁).1} : Finset V) :=
        hN ▸ (G.mem_neighborFinset _ _).mpr ha₂
      have hb₂_mem : (f b₂).1 ∈ ({(f a₁).1, (f b₁).1} : Finset V) :=
        hN ▸ (G.mem_neighborFinset _ _).mpr hb₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₂_mem hb₂_mem
      have ha₂_s : a₂ = a₁ ∨ a₂ = b₁ := ha₂_mem.imp (fun h ↦ hf_inj (Subtype.ext h))
        (fun h ↦ hf_inj (Subtype.ext h))
      have hb₂_s : b₂ = a₁ ∨ b₂ = b₁ := hb₂_mem.imp (fun h ↦ hf_inj (Subtype.ext h))
        (fun h ↦ hf_inj (Subtype.ext h))
      apply Subtype.ext
      dsimp only
      rcases ha₂_s with rfl | rfl <;> rcases hb₂_s with hba | hbb
      · exact absurd hba hab₂.symm
      · rw [hbb]
      · rw [hba, Sym2.eq_swap]
      · exact absurd hbb hab₂.symm
    let φ : SimpleGraph.Copy (subdividedCompleteGraph (k + 1)) G :=
      { toHom :=
          { toFun := fun
              | .inl i => (f i).1
              | .inr e => w e
            map_rel' := by
              intro x y hxy
              rcases x with i | e <;> rcases y with j | e'
              · exact absurd hxy (subdividedCompleteGraph_adj_inl_inl (k + 1) i j)
              · rw [subdividedCompleteGraph_adj_inl_inr] at hxy
                exact ((hw_spec e').2 i hxy).symm
              · rw [subdividedCompleteGraph_adj_inr_inl] at hxy
                exact (hw_spec e).2 j hxy
              · exact absurd hxy (subdividedCompleteGraph_adj_inr_inr (k + 1) e e') }
        injective' := by
          rintro (i | e₁) (j | e₂) heq
          · exact congrArg Sum.inl (hf_inj (Subtype.ext heq))
          · change (f i).1 = w e₂ at heq
            exact absurd (hw_spec e₂).1 (Finset.disjoint_right.mp hdisj (f i).2 |> fun h ↦
              by rwa [← heq])
          · change w e₁ = (f j).1 at heq
            exact absurd (hw_spec e₁).1 (Finset.disjoint_right.mp hdisj (f j).2 |> fun h ↦
              by rwa [heq])
          · exact congrArg Sum.inr (hw_inj heq) }
    exact hfree ⟨φ⟩
  obtain ⟨cH⟩ := SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree (by omega : 3 ≤ k)
    hdegH hcf
  let c : V → Fin k := fun x ↦ if hx : x ∈ B then cH ⟨x, hx⟩ else ⟨0, by omega⟩
  refine oddColorable_of_extend_degTwo_list hk A.toList B c A.nodup_toList ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    exact Finset.disjoint_left.mp hdisj (Finset.mem_toList.mp hw)
  · intro v
    exact (hcov v).elim (fun hvA ↦ Or.inr (Finset.mem_toList.mpr hvA)) Or.inl
  · intro w hw
    exact hdegA w (Finset.mem_toList.mp hw)
  · intro w hw u hwu
    exact hnbrA w (Finset.mem_toList.mp hw) u hwu
  · intro u hu v hv huv
    exact absurd (hnbrB u hu v huv) (Finset.disjoint_right.mp hdisj hv)
  · intro w hw u v hwu hwv huv
    have hwA : w ∈ A := Finset.mem_toList.mp hw
    have huB : u ∈ B := hnbrA w hwA u hwu
    have hvB : v ∈ B := hnbrA w hwA v hwv
    have hadjH : H.Adj ⟨u, huB⟩ ⟨v, hvB⟩ :=
      ⟨fun h ↦ huv (congrArg Subtype.val h), w, hwA, hwu, hwv⟩
    simpa only [c, huB, hvB, ↓reduceDIte] using cH.valid hadjH
  · intro x hxB hno
    exfalso
    have hpos : 0 < G.degree x := by rw [hdegB x hxB]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree x ▸ hpos)
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
    exact hno w (Finset.mem_toList.mpr (hnbrB x hxB w hxw)) hxw

end BrooksSubdivision

end Papers.arxiv_2201_01455
