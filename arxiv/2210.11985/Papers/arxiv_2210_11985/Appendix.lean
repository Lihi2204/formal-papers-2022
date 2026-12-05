module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Walter Fischer, "On sub-graphs of the
   Johnson J(n,k) graph induced by particle systems on simple graphs", arXiv:2210.11985 (v2),
   https://arxiv.org/abs/2210.11985. Original paper copyright (c) 2022 Jens Walter Fischer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2210_11985.RegularGraphs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases

/-!
# Appendix: Weighted Subset Bounds and Special Regular Cases

Formalizes Appendix A of `arXiv:2210.11985v2` in Lean with standard Lean axioms:

1. **Eq. (A.1) ($k = 2$)**: optimal weighted subset bound `appendixMaxCard L d` under the sharp
   threshold `d ^ 2 ≤ (n - 1 - d) * (d + 1)`, plus the `k222` (`n = 6, d = 4`) counterexample.
2. **Cycle graphs ($d = 2$)**: zero degree level `tokenDegreeLevel_cycleGraph_zero`, gap-encoding
   cardinality formulas for `tokenDegreeLevel (cycleGraph n) k (2 * l)`, `tokenDegreeSet`, and
   the Figure 6 benchmark `{0, 1, 5}` in `cycleGraph 7` (`k = 3`).
3. **Co-matching ($d = n - 2$)**: evenness of `n`, Appendix Lemma A.3 sum formula, `tokenDegreeSet`
   and degree-parity (Lemma A.2), rank remark, and Figure 7 (`k222ᶜ`).

## Main declarations

- **Appendix Eq. (A.1) and `k222`**: `appendixWeightDenom`, `appendixWeightDenom_def`,
  `appendixWeight`, `appendixWeight_def`, `appendixWeight_empty`, `appendixMaxCard`,
  `appendixMaxCard_def`, `card_le_appendixMaxCard`, `exists_card_eq_appendixMaxCard`,
  `appendixMaxCard_le_iff`, `card_tokenDegreeLevel_two_mul_pred`, `card_tokenDegreeLevel_two_mul`,
  `appendixMaxCard_eq_of_le`, `appendixMaxCard_eq_of_lt`, `k222`, `k222_def`, `k222_adj`,
  `instDecidableRelK222Adj`, `k222_connected`, `k222_isRegularOfDegree`,
  `appendix_eq1_counterexample_k222`.
- **Cycle graphs (`d = 2`)**: `tokenDegreeLevel_cycleGraph_zero`,
  `card_tokenDegreeLevel_cycleGraph_eq_add`, `mul_card_tokenDegreeLevel_cycleGraph`,
  `card_tokenDegreeLevel_cycleGraph_rat`, `tokenDegreeSet_cycleGraph`,
  `degree_tokenGraph_cycleGraph_seven_three`.
- **Co-matching (`d = n - 2`)**: `even_card_of_isRegularOfDegree_sub_two`,
  `card_tokenDegreeLevel_of_isRegularOfDegree_sub_two`,
  `tokenDegreeSet_of_isRegularOfDegree_sub_two`,
  `even_of_mem_tokenDegreeSet_of_isRegularOfDegree_sub_two`,
  `card_filter_gt_tokenDegreeSet_of_isRegularOfDegree_sub_two`, `k222_compl_adj_iff`,
  `k222_compl_isRegularOfDegree`, `k222_compl_edgeFinset_card`, `k222_compl_reachable_iff`,
  `k222_compl_card_reach`, `k222_compl_card_connectedComponent`.

## Source correspondence

Corresponds to `arXiv:2210.11985v2`, `Publication_Graph_induced_subG_of_Johnson_graphs.tex`:
- Appendix Eq. (A.1) (lines 171–201): `appendixWeight`, `appendixMaxCard`,
  `appendixMaxCard_eq_of_le`, `appendixMaxCard_eq_of_lt`, `appendix_eq1_counterexample_k222`.
- Cycle graphs (Lemma A.1,
  , lines 202–251): `tokenDegreeLevel_cycleGraph_zero`,
  `card_tokenDegreeLevel_cycleGraph_eq_add`, `mul_card_tokenDegreeLevel_cycleGraph`,
  `card_tokenDegreeLevel_cycleGraph_rat`, `tokenDegreeSet_cycleGraph`,
  `degree_tokenGraph_cycleGraph_seven_three`.
- Co-matching (Lemma A.2,
  , rank remark, Appendix Lemma A.3,
  lines 252–313): `even_card_of_isRegularOfDegree_sub_two`,
  `tokenDegreeSet_of_isRegularOfDegree_sub_two`,
  `even_of_mem_tokenDegreeSet_of_isRegularOfDegree_sub_two`,
  `card_filter_gt_tokenDegreeSet_of_isRegularOfDegree_sub_two`,
  `card_tokenDegreeLevel_of_isRegularOfDegree_sub_two`, `k222_compl_*`.

## Formalization notes

Discrepancies in `arXiv:2210.11985v2` documented in `Papers/arxiv_2210_11985/README.md`:
- Appendix Eq. (A.1) (lines 179–193): the radical threshold omits a factor of `2` before `d^2`;
  repaired via `d^2 ≤ (n - 1 - d) * (d + 1)` with `k222` counterexample
  `appendix_eq1_counterexample_k222`.
- Line 192 degree-level typo (`2(d - 1)` vs `2d`), Lemma A.1
  zero-index guard (`l ≥ 1`), and Appendix Lemma A.3 binomial convention
  (`if l + jd ≤ k then ... else 0`).
-/

public section

namespace Papers.arxiv_2210_11985

open Finset Function SimpleGraph

/-! ### 1. Appendix Eq. (A.1) Weighted Subset Bound and `K_{2,2,2}` Counterexample -/

section EqOneBound

/-- Denominator `(n * d^2 : ℚ) / 2 + (n * (n - 1 - d) * (d + 1) : ℚ) / 2` in Appendix Eq. (A.1). -/
@[expose] def appendixWeightDenom (n d : ℕ) : ℚ :=
  ((n * d ^ 2 : ℕ) : ℚ) / 2 + ((n * (n - 1 - d) * (d + 1) : ℕ) : ℚ) / 2

/-- Definitional unfolding of `appendixWeightDenom`. -/
theorem appendixWeightDenom_def (n d : ℕ) : appendixWeightDenom n d =
    ((n * d ^ 2 : ℕ) : ℚ) / 2 + ((n * (n - 1 - d) * (d + 1) : ℕ) : ℚ) / 2 := rfl

/-- Normalized degree-weighted measure `f(U)` on subsets `U` of `2`-configurations. -/
@[expose] def appendixWeight {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d : ℕ) (U : Finset {s : Finset V // s.card = 2}) : ℚ :=
  ((d : ℚ) * ((tokenDegreeLevel L 2 (2 * (d - 1)) ∩ U).card : ℚ) +
      ((d : ℚ) + 1) * ((tokenDegreeLevel L 2 (2 * d) ∩ U).card : ℚ)) /
    appendixWeightDenom (Fintype.card V) d

/-- Definitional unfolding of `appendixWeight`. -/
theorem appendixWeight_def {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d : ℕ) (U : Finset {s : Finset V // s.card = 2}) :
    appendixWeight L d U = ((d : ℚ) * ((tokenDegreeLevel L 2 (2 * (d - 1)) ∩ U).card : ℚ) +
      ((d : ℚ) + 1) * ((tokenDegreeLevel L 2 (2 * d) ∩ U).card : ℚ)) /
        appendixWeightDenom (Fintype.card V) d := rfl

/-- The empty subset has appendix weight `0`. -/
@[simp] theorem appendixWeight_empty {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d : ℕ) : appendixWeight L d ∅ = 0 := by simp [appendixWeight_def]

/-- Maximum cardinality of `U : Finset {s : Finset V // s.card = 2}` with
`appendixWeight L d U ≤ 1 / 2`. -/
@[expose] def appendixMaxCard {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] (d : ℕ) : ℕ :=
  ((((univ : Finset (Finset {s : Finset V // s.card = 2})).filter fun U ↦
    appendixWeight L d U ≤ 1 / 2).image Finset.card).max).unbotD 0

/-- Definitional unfolding of `appendixMaxCard`. -/
theorem appendixMaxCard_def {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d : ℕ) : appendixMaxCard L d =
      ((((univ : Finset (Finset {s : Finset V // s.card = 2})).filter fun U ↦
        appendixWeight L d U ≤ 1 / 2).image Finset.card).max).unbotD 0 := rfl

/-- Every `U` with `appendixWeight L d U ≤ 1 / 2` satisfies `U.card ≤ appendixMaxCard L d`. -/
theorem card_le_appendixMaxCard {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] {d : ℕ} {U : Finset {s : Finset V // s.card = 2}}
    (hU : appendixWeight L d U ≤ 1 / 2) : U.card ≤ appendixMaxCard L d := by
  have hm : U.card ∈ ((univ : Finset (Finset {s : Finset V // s.card = 2})).filter fun W ↦
      appendixWeight L d W ≤ 1 / 2).image Finset.card :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ U, hU⟩)
  obtain ⟨m, hmax⟩ := max_of_mem hm
  rw [appendixMaxCard_def, hmax, WithBot.unbotD_coe]; exact le_max_of_eq hm hmax

/-- There exists `U` attaining `appendixMaxCard L d` with `appendixWeight L d U ≤ 1 / 2`. -/
theorem exists_card_eq_appendixMaxCard {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d : ℕ) : ∃ U : Finset {s : Finset V // s.card = 2},
      appendixWeight L d U ≤ 1 / 2 ∧ U.card = appendixMaxCard L d := by
  have hmem0 : (0 : ℕ) ∈ ((univ : Finset (Finset {s : Finset V // s.card = 2})).filter fun U ↦
      appendixWeight L d U ≤ 1 / 2).image Finset.card :=
    mem_image.mpr ⟨∅, mem_filter.mpr ⟨mem_univ ∅, by simp⟩, card_empty⟩
  obtain ⟨m, hm⟩ := max_of_nonempty ⟨0, hmem0⟩
  obtain ⟨U, hUf, hUc⟩ := mem_image.mp (mem_of_max hm)
  exact ⟨U, (mem_filter.mp hUf).2, by rw [appendixMaxCard_def, hm, WithBot.unbotD_coe, hUc]⟩

/-- Least-upper-bound characterization of `appendixMaxCard L d`. -/
theorem appendixMaxCard_le_iff {V : Type*} [Fintype V] [DecidableEq V] (L : SimpleGraph V)
    [DecidableRel L.Adj] (d m : ℕ) : appendixMaxCard L d ≤ m ↔
      ∀ U : Finset {s : Finset V // s.card = 2}, appendixWeight L d U ≤ 1 / 2 → U.card ≤ m :=
  ⟨fun hm _ hU ↦ (card_le_appendixMaxCard L hU).trans hm,
   fun hall ↦ let ⟨U, hUf, hUc⟩ := exists_card_eq_appendixMaxCard L d; hUc ▸ hall U hUf⟩

private lemma two_mul_edges_eq_mul_deg {V : Type*} [Fintype V] {L : SimpleGraph V}
    [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d) :
    2 * L.edgeFinset.card = Fintype.card V * d := by
  rw [← L.sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]

private lemma degree_two_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd1 : 1 ≤ d) (s : {s : Finset V // s.card = 2}) :
    ((tokenGraph L 2).degree s = 2 * (d - 1) ↔ ∃ e ∈ L.edgeFinset, e.toFinset = s.1) ∧
      ((tokenGraph L 2).degree s = 2 * d ↔ ¬ ∃ e ∈ L.edgeFinset, e.toFinset = s.1) := by
  classical
  have hc1 : (L.induce (s.1 : Set V)).edgeFinset.card ≤ 1 := by
    simpa [s.2] using card_edgeFinset_le_card_choose_two (G := L.induce (s.1 : Set V))
  have hiff : 0 < (L.induce (s.1 : Set V)).edgeFinset.card ↔
      ∃ e ∈ L.edgeFinset, e.toFinset = s.1 := by
    rw [card_pos, Finset.Nonempty]; refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he, hto⟩ ↦ ?_⟩
    · induction e using Sym2.ind with | _ x y =>
      have hadj : L.Adj x.1 y.1 := mem_edgeFinset.mp he
      exact ⟨s(x.1, y.1), mem_edgeFinset.mpr hadj, Sym2.toFinset_mk_eq.trans
        (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨x.2, singleton_subset_iff.mpr y.2⟩)
          (by rw [card_pair (L.ne_of_adj hadj), s.2]))⟩
    · induction e using Sym2.ind with | _ x y =>
      rw [Sym2.toFinset_mk_eq] at hto
      exact ⟨s(⟨x, by simp [← hto]⟩, ⟨y, by simp [← hto]⟩),
        mem_edgeFinset.mpr (by exact mem_edgeFinset.mp he : (L.induce (s.1 : Set V)).Adj _ _)⟩
  rw [← hiff, degree_tokenGraph_eq_of_isRegularOfDegree L hreg s]; exact ⟨by omega, by omega⟩

private lemma tokenDegreeLevel_two_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (L : SimpleGraph V) [DecidableRel L.Adj] {d : ℕ} (hd1 : 1 ≤ d) :
    Disjoint (tokenDegreeLevel L 2 (2 * (d - 1))) (tokenDegreeLevel L 2 (2 * d)) :=
  disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_tokenDegreeLevel] at h1 h2; omega

private lemma tokenDegreeLevel_two_union {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd1 : 1 ≤ d) : tokenDegreeLevel L 2 (2 * (d - 1)) ∪ tokenDegreeLevel L 2 (2 * d) = univ := by
  ext s; simp only [mem_union, mem_tokenDegreeLevel, mem_univ, iff_true]
  have h := degree_two_eq_of_isRegularOfDegree hreg hd1 s
  exact if hex : ∃ e ∈ L.edgeFinset, e.toFinset = s.1
    then Or.inl (h.1.mpr hex) else Or.inr (h.2.mpr hex)

/-- For `d`-regular `L` with `1 ≤ d`, `(tokenDegreeLevel L 2 (2 * (d - 1))).card = n * d / 2`. -/
theorem card_tokenDegreeLevel_two_mul_pred {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (hd1 : 1 ≤ d) : (tokenDegreeLevel L 2 (2 * (d - 1))).card = Fintype.card V * d / 2 := by
  classical
  have := two_mul_edges_eq_mul_deg hreg
  have hbij : (tokenDegreeLevel L 2 (2 * (d - 1))).card = L.edgeFinset.card := by
    symm; refine card_bij (fun e he ↦ ⟨e.toFinset, card_toFinset_mem_edgeFinset ⟨e, he⟩⟩)
      (fun e he ↦ (mem_tokenDegreeLevel L (2 * (d - 1)) _).mpr
        ((degree_two_eq_of_isRegularOfDegree hreg hd1 _).1.mpr ⟨e, he, rfl⟩))
      (fun e₁ he₁ e₂ _ heq ↦ by
        have hto := congrArg Subtype.val heq
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
          have h1 := L.ne_of_adj (mem_edgeFinset.mp he₁)
          simp only [Sym2.toFinset_mk_eq, Finset.ext_iff, mem_insert, mem_singleton] at hto
          rcases (hto a₁).mp (Or.inl rfl) with rfl | rfl <;>
            rcases (hto b₁).mp (Or.inr rfl) with rfl | rfl <;>
            first | exact absurd rfl h1 | exact rfl | exact Sym2.eq_swap)
      (fun s hs ↦ by
        obtain ⟨e, he, hto⟩ := (degree_two_eq_of_isRegularOfDegree hreg hd1 s).1.mp
          ((mem_tokenDegreeLevel _ _ _).mp hs)
        exact ⟨e, he, Subtype.ext hto⟩)
  omega

/-- For `d`-regular `L` with `1 ≤ d` and `2 ≤ n`,
`(tokenDegreeLevel L 2 (2 * d)).card = n * (n - 1 - d) / 2`. -/
theorem card_tokenDegreeLevel_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d) :
    (tokenDegreeLevel L 2 (2 * d)).card = Fintype.card V * (Fintype.card V - 1 - d) / 2 := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hdn : d ≤ Fintype.card V - 1 :=
    Nat.le_sub_one_of_lt (hreg.degree_eq v₀ ▸ L.degree_lt_card_verts v₀)
  have hsum := card_union_of_disjoint (tokenDegreeLevel_two_disjoint L hd1)
  rw [tokenDegreeLevel_two_union hreg hd1, card_univ, card_finset_card_eq,
    card_tokenDegreeLevel_two_mul_pred hreg hd1, Nat.choose_two_right] at hsum
  have := two_mul_edges_eq_mul_deg hreg; have := two_mul_edges_eq_mul_deg hreg.compl
  have := show Fintype.card V * d + Fintype.card V * (Fintype.card V - 1 - d) =
    Fintype.card V * (Fintype.card V - 1) by rw [← Nat.mul_add, Nat.add_sub_cancel' hdn]
  omega

private lemma appendix_two_setup {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d)
    (hn : 2 ≤ Fintype.card V) (hd1 : 1 ≤ d) :
    ((Fintype.card V - 1 - d : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 - d ∧
      ((tokenDegreeLevel L 2 (2 * (d - 1))).card : ℚ) = (Fintype.card V : ℚ) * d / 2 ∧
      ((tokenDegreeLevel L 2 (2 * d)).card : ℚ) =
        (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1 - d) / 2 ∧
      (∀ U : Finset {s : Finset V // s.card = 2}, (tokenDegreeLevel L 2 (2 * (d - 1)) ∩ U).card +
        (tokenDegreeLevel L 2 (2 * d) ∩ U).card = U.card) ∧
      (∀ U : Finset {s : Finset V // s.card = 2}, appendixWeight L d U ≤ 1 / 2 ↔
        2 * ((d : ℚ) * ((tokenDegreeLevel L 2 (2 * (d - 1)) ∩ U).card : ℚ) +
          ((d : ℚ) + 1) * ((tokenDegreeLevel L 2 (2 * d) ∩ U).card : ℚ)) ≤
        (d : ℚ) * ((tokenDegreeLevel L 2 (2 * (d - 1))).card : ℚ) +
          ((d : ℚ) + 1) * ((tokenDegreeLevel L 2 (2 * d)).card : ℚ)) := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hc : ((Fintype.card V - 1 - d : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 - d := by
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (hreg.degree_eq v₀ ▸ L.degree_lt_card_verts v₀)),
      Nat.cast_sub (by omega), Nat.cast_one]
  have ha : ((tokenDegreeLevel L 2 (2 * (d - 1))).card : ℚ) = (Fintype.card V : ℚ) * d / 2 := by
    rw [card_tokenDegreeLevel_two_mul_pred hreg hd1, eq_div_iff (by norm_num)]
    exact_mod_cast Nat.div_mul_cancel ⟨L.edgeFinset.card, (two_mul_edges_eq_mul_deg hreg).symm⟩
  have hb : ((tokenDegreeLevel L 2 (2 * d)).card : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1 - d) / 2 := by
    rw [card_tokenDegreeLevel_two_mul hreg hn hd1, eq_div_iff (by norm_num), ← hc]
    exact_mod_cast Nat.div_mul_cancel ⟨Lᶜ.edgeFinset.card,
      (two_mul_edges_eq_mul_deg hreg.compl).symm⟩
  refine ⟨hc, ha, hb, fun U ↦ by rw [← card_union_of_disjoint ((tokenDegreeLevel_two_disjoint L
      hd1).mono inter_subset_left inter_subset_left), ← union_inter_distrib_right,
      tokenDegreeLevel_two_union hreg hd1, univ_inter], fun U ↦ ?_⟩
  have hpos : 0 < appendixWeightDenom (Fintype.card V) d := by
    have : (0 : ℚ) < (Fintype.card V * d ^ 2 : ℕ) := by
      exact_mod_cast Nat.mul_pos (by omega) (pow_pos hd1 2)
    rw [appendixWeightDenom_def]; positivity
  have hden : appendixWeightDenom (Fintype.card V) d =
      (d : ℚ) * ((tokenDegreeLevel L 2 (2 * (d - 1))).card : ℚ) +
        ((d : ℚ) + 1) * ((tokenDegreeLevel L 2 (2 * d)).card : ℚ) := by
    rw [appendixWeightDenom_def, ha, hb]; push_cast; rw [hc]; ring
  rw [appendixWeight_def, div_le_div_iff₀ hpos (by positivity), hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Repaired Appendix Eq. (A.1), first branch: under `d^2 ≤ (n - 1 - d)(d + 1)`,
`appendixMaxCard L d = n * d / 2 + Int.toNat ⌊n * (n - 1 - d) / 4 - d^2 * n / (4 * (d + 1))⌋`. -/
theorem appendixMaxCard_eq_of_le {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d) (hn : 2 ≤ Fintype.card V)
    (hd1 : 1 ≤ d) (hbranch : d ^ 2 ≤ (Fintype.card V - 1 - d) * (d + 1)) :
    appendixMaxCard L d = Fintype.card V * d / 2 +
      Int.toNat ⌊(Fintype.card V * (Fintype.card V - 1 - d) : ℚ) / 4 -
        (d ^ 2 * Fintype.card V : ℚ) / (4 * (d + 1))⌋ := by
  obtain ⟨hcast, ha_q, hb_q, hsplit, hiff⟩ := appendix_two_setup hreg hn hd1
  set A := tokenDegreeLevel L 2 (2 * (d - 1)); set B := tokenDegreeLevel L 2 (2 * d)
  set yq : ℚ := (Fintype.card V * (Fintype.card V - 1 - d) : ℚ) / 4 -
    (d ^ 2 * Fintype.card V : ℚ) / (4 * (d + 1))
  set y : ℕ := Int.toNat ⌊yq⌋; have hd1_ne : (d : ℚ) + 1 ≠ 0 := by positivity
  have hyq_eq : yq = (B.card : ℚ) / 2 - (d : ℚ) * (A.card : ℚ) / (2 * ((d : ℚ) + 1)) := by
    simp only [yq]; rw [ha_q, hb_q]; field_simp [hd1_ne]; ring
  have hyq_nn : 0 ≤ yq := by
    have hnat : d ^ 2 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1 - d) * (d + 1) := by
      rw [mul_comm (Fintype.card V), mul_right_comm]
      exact Nat.mul_le_mul_right _ hbranch
    have : (d ^ 2 * Fintype.card V : ℚ) ≤
        (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1 - d) * ((d : ℚ) + 1) := by
      rw [← hcast]; exact_mod_cast hnat
    simp only [yq]; rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hy_eq : (y : ℤ) = ⌊yq⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hyq_nn)
  have hy_le : (y : ℚ) ≤ yq := by exact_mod_cast hy_eq.symm ▸ Int.floor_le yq
  have hyB : y ≤ B.card := by
    have : (0 : ℚ) ≤ (d : ℚ) * (A.card : ℚ) / (2 * ((d : ℚ) + 1)) := by positivity
    exact_mod_cast (show (y : ℚ) ≤ B.card by linarith)
  refine le_antisymm ?_ ?_
  · rw [appendixMaxCard_le_iff]; intro U hU; have hw := (hiff U).mp hU
    have : (U.card : ℚ) = ((A ∩ U).card : ℚ) + ((B ∩ U).card : ℚ) := by
      exact_mod_cast (hsplit U).symm
    have : ((A ∩ U).card : ℚ) ≤ A.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
    have : 2 * ((d : ℚ) + 1) * yq = ((d : ℚ) + 1) * (B.card : ℚ) - (d : ℚ) * (A.card : ℚ) := by
      rw [hyq_eq]; field_simp [hd1_ne]
    have hU_int : (U.card : ℤ) - A.card ≤ ⌊yq⌋ := Int.le_floor.mpr (by
      push_cast; exact sub_le_iff_le_add'.mpr (le_of_mul_le_mul_left (by nlinarith :
        ((d : ℚ) + 1) * (U.card : ℚ) ≤ ((d : ℚ) + 1) * ((A.card : ℚ) + yq)) (by positivity)))
    rw [← hy_eq, card_tokenDegreeLevel_two_mul_pred hreg hd1] at hU_int; omega
  · obtain ⟨B', hB'sub, hB'card⟩ := exists_subset_card_eq hyB
    have hdj := tokenDegreeLevel_two_disjoint L hd1
    refine (by rw [card_union_of_disjoint (hdj.mono_right hB'sub),
        card_tokenDegreeLevel_two_mul_pred hreg hd1, hB'card] :
      (A ∪ B').card = Fintype.card V * d / 2 + y) ▸ card_le_appendixMaxCard L ?_
    rw [hiff, inter_eq_left.mpr subset_union_left, inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp hdj.symm, empty_union, inter_eq_right.mpr hB'sub, hB'card]
    have h1 := mul_le_mul_of_nonneg_left hy_le (by positivity : (0 : ℚ) ≤ (d : ℚ) + 1)
    rw [hyq_eq] at h1; field_simp [hd1_ne] at h1; linarith

/-- Repaired Appendix Eq. (A.1), second branch: under `(n - 1 - d)(d + 1) < d^2`,
`appendixMaxCard L d = Nat.floor (((d + 1 : ℚ) / d) * (n * (n - 1 - d) / 4) + d * n / 4)`. -/
theorem appendixMaxCard_eq_of_lt {V : Type*} [Fintype V] [DecidableEq V] {L : SimpleGraph V}
    [DecidableRel L.Adj] {d : ℕ} (hreg : L.IsRegularOfDegree d) (hn : 2 ≤ Fintype.card V)
    (hd1 : 1 ≤ d) (hbranch : (Fintype.card V - 1 - d) * (d + 1) < d ^ 2) :
    appendixMaxCard L d = Nat.floor (((d + 1 : ℚ) / d) *
      ((Fintype.card V * (Fintype.card V - 1 - d) : ℚ) / 4) + (d * Fintype.card V : ℚ) / 4) := by
  obtain ⟨hcast, ha_q, hb_q, hsplit, hiff⟩ := appendix_two_setup hreg hn hd1
  set A := tokenDegreeLevel L 2 (2 * (d - 1)); set B := tokenDegreeLevel L 2 (2 * d)
  set zq : ℚ := ((d + 1 : ℚ) / d) * ((Fintype.card V * (Fintype.card V - 1 - d) : ℚ) / 4) +
    (d * Fintype.card V : ℚ) / 4
  have hd_pos : (0 : ℚ) < d := by exact_mod_cast hd1
  have hz_eq : zq = ((d : ℚ) * (A.card : ℚ) + ((d : ℚ) + 1) * (B.card : ℚ)) / (2 * (d : ℚ)) := by
    simp only [zq]; rw [ha_q, hb_q]; field_simp [hd_pos.ne']; ring
  have hz_nn : 0 ≤ zq := by
    have : (0 : ℚ) ≤ (Fintype.card V : ℚ) - 1 - d := by rw [← hcast]; exact Nat.cast_nonneg _
    simp only [zq]; positivity
  have hzA : Nat.floor zq ≤ A.card := by
    have : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1 - d) * ((d : ℚ) + 1) <
        (d ^ 2 * Fintype.card V : ℚ) := by
      rw [← hcast]; exact_mod_cast (by nlinarith :
        Fintype.card V * (Fintype.card V - 1 - d) * (d + 1) < d ^ 2 * Fintype.card V)
    have : ((d : ℚ) + 1) * (B.card : ℚ) < (d : ℚ) * (A.card : ℚ) := by rw [ha_q, hb_q]; linarith
    exact_mod_cast (Nat.floor_le hz_nn).trans
      (by rw [hz_eq, div_lt_iff₀ (by positivity)]; linarith : zq < A.card).le
  have h2dz : 2 * ((d : ℚ) * zq) = (d : ℚ) * (A.card : ℚ) + ((d : ℚ) + 1) * (B.card : ℚ) := by
    rw [hz_eq]; field_simp [hd_pos.ne']
  refine le_antisymm ?_ ?_
  · rw [appendixMaxCard_le_iff]; intro U hU; have hw := (hiff U).mp hU
    have : (U.card : ℚ) = ((A ∩ U).card : ℚ) + ((B ∩ U).card : ℚ) := by
      exact_mod_cast (hsplit U).symm
    have : (0 : ℚ) ≤ ((B ∩ U).card : ℚ) := by positivity
    exact Nat.le_floor (le_of_mul_le_mul_left (by nlinarith) hd_pos)
  · obtain ⟨U, hUA, hUc⟩ := exists_subset_card_eq hzA
    refine hUc ▸ card_le_appendixMaxCard L ?_
    rw [hiff, inter_eq_right.mpr hUA, disjoint_iff_inter_eq_empty.mp
        ((tokenDegreeLevel_two_disjoint L hd1).symm.mono_right hUA),
      card_empty, Nat.cast_zero, mul_zero, add_zero, hUc]
    have : (Nat.floor zq : ℚ) ≤ zq := Nat.floor_le hz_nn; nlinarith

/-- The regular complete tripartite graph $K_{2,2,2}$ on `Fin 6`. -/
@[expose] def k222 : SimpleGraph (Fin 6) where
  Adj u v := u.val / 2 ≠ v.val / 2
  symm.symm _ _ h := h.symm
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- Definitional unfolding of adjacency in `k222`. -/
theorem k222_def : k222.Adj = fun u v : Fin 6 ↦ u.val / 2 ≠ v.val / 2 := rfl

/-- Adjacency characterization in `k222`. -/
@[simp, grind =] theorem k222_adj (u v : Fin 6) : k222.Adj u v ↔ u.val / 2 ≠ v.val / 2 := Iff.rfl

/-- Decidable adjacency for `k222`. -/
scoped instance instDecidableRelK222Adj : DecidableRel k222.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val / 2 ≠ v.val / 2))

/-- `k222` is connected. -/
theorem k222_connected : k222.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
  fin_cases v <;> first | exact Reachable.refl 0 | exact Adj.reachable (by decide) |
    exact (Adj.reachable (by decide : k222.Adj 0 2)).trans (Adj.reachable (by decide))

/-- `k222` is $4$-regular on `6` vertices. -/
theorem k222_isRegularOfDegree : k222.IsRegularOfDegree 4 := fun v ↦ by fin_cases v <;> decide

/-- Counterexample for Appendix Eq. (A.1): on `k222` (`n = 6, d = 4`), the source's
threshold triggers the first branch and evaluates to `8`, whereas `appendixMaxCard k222 4 = 7`. -/
theorem appendix_eq1_counterexample_k222 :
    (4 : ℝ) ≤ (5 + Real.sqrt (5 * (5 + 4))) / 2 ∧
      ((6 * 4 / 2 : ℕ) : ℤ) + ⌊(6 * 1 : ℚ) / 4 - (4 ^ 2 * 6 : ℚ) / (4 * 5)⌋ = 8 ∧
      appendixMaxCard k222 4 = 7 ∧
      (∀ U : Finset {s : Finset (Fin 6) // s.card = 2},
        appendixWeight k222 4 U ≤ 1 / 2 → U.card ≤ 7) ∧
      (∃ U : Finset {s : Finset (Fin 6) // s.card = 2},
        appendixWeight k222 4 U ≤ 1 / 2 ∧ U.card = 7) := by
  have hsqrt : (4 : ℝ) ≤ (5 + Real.sqrt (5 * (5 + 4))) / 2 :=
    calc (4 : ℝ) = (5 + 3) / 2 := by norm_num
      _ ≤ (5 + Real.sqrt (5 * (5 + 4))) / 2 := by
        have := Real.le_sqrt_of_sq_le (by norm_num : (3 : ℝ) ^ 2 ≤ 5 * (5 + 4)); gcongr
  have hmax : appendixMaxCard k222 4 = 7 := by
    rw [appendixMaxCard_eq_of_lt k222_isRegularOfDegree (by simp) (by omega) (by decide)]
    simp only [Fintype.card_fin]; rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  obtain ⟨U, hUf, hUc⟩ := exists_card_eq_appendixMaxCard k222 4
  exact ⟨hsqrt, by rw [show ⌊(6 * 1 : ℚ) / 4 - (4 ^ 2 * 6 : ℚ) / (4 * 5)⌋ = -4 by
      rw [Int.floor_eq_iff]; norm_num]; norm_num,
    hmax, fun _ hW ↦ hmax ▸ card_le_appendixMaxCard k222 hW, U, hUf, hUc.trans hmax⟩

end EqOneBound

/-! ### 2. Cycle Graphs ($d = 2$): Lemma A.1 and Figure 6 -/

section CycleGraphs

private def cycleExits {n : ℕ} [NeZero n] (s : Finset (Fin n)) : ℕ :=
  (s.filter fun v ↦ v + 1 ∉ s).card

private lemma cycleExits_sub_one_eq {n : ℕ} [NeZero n] (s : Finset (Fin n)) :
    (s.filter fun v ↦ v - 1 ∉ s).card = cycleExits s := by
  have hstay : (s.filter fun v ↦ v + 1 ∈ s).card = (s.filter fun v ↦ v - 1 ∈ s).card :=
    card_bij (fun v _ ↦ v + 1) (fun _ hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).2,
        by simpa using (mem_filter.mp hv).1⟩) (fun _ _ _ _ ↦ add_right_cancel) fun w hw ↦
      ⟨w - 1, mem_filter.mpr ⟨(mem_filter.mp hw).2, by simpa using (mem_filter.mp hw).1⟩, by simp⟩
  have := card_filter_add_card_filter_not (fun v ↦ v + 1 ∈ s) (s := s)
  have := card_filter_add_card_filter_not (fun v ↦ v - 1 ∈ s) (s := s)
  dsimp only [cycleExits]; omega

private lemma cycleExits_compl_eq {n : ℕ} [NeZero n] (s : Finset (Fin n)) :
    cycleExits sᶜ = cycleExits s := by
  rw [← cycleExits_sub_one_eq s]
  refine card_bij (fun v _ ↦ v + 1) (fun _ hv ↦ by
      simp only [mem_filter, mem_compl] at hv ⊢; exact ⟨not_not.mp hv.2, by simpa using hv.1⟩)
    (fun _ _ _ _ ↦ add_right_cancel) fun w hw ↦
      ⟨w - 1, mem_filter.mpr ⟨mem_compl.mpr (mem_filter.mp hw).2,
        by simpa [mem_compl] using (mem_filter.mp hw).1⟩, by simp⟩

private lemma degree_tokenGraph_cycleGraph_eq {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (s : {s : Finset (Fin n) // s.card = k}) :
    (tokenGraph (cycleGraph n) k).degree s = 2 * cycleExits s.1 := by
  rw [degree_tokenGraph_eq_card_interedges]
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  have hsub : ∀ x y : Fin n, (x - y).val = 1 ↔ x = y + 1 := fun x y ↦
    ⟨fun h ↦ (sub_eq_iff_eq_add.mp (Fin.ext (h.trans h1val.symm))).trans (add_comm 1 y),
     fun h ↦ by rw [h, add_comm, add_sub_cancel_right, h1val]⟩
  have hadj : ∀ u v : Fin n, (cycleGraph n).Adj u v ↔ v = u + 1 ∨ v = u - 1 := fun u v ↦ by
    rw [cycleGraph_adj', hsub v u, hsub u v, or_comm]
    exact or_congr_right ⟨eq_sub_iff_add_eq.mpr ∘ Eq.symm, Eq.symm ∘ eq_sub_iff_add_eq.mp⟩
  have hne : ∀ v : Fin n, v + 1 ≠ v - 1 := fun v h ↦ by
    have hv := congrArg Fin.val (show (1 : Fin n) + 1 = 0 by rw [← sub_eq_zero.mpr h]; abel)
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv; omega
  let S1 := (s.1.filter fun v ↦ v + 1 ∉ s.1).image fun v ↦ (v, v + 1)
  let S2 := (s.1.filter fun v ↦ v - 1 ∉ s.1).image fun v ↦ (v, v - 1)
  have hunion : (cycleGraph n).interedges s.1 s.1ᶜ = S1 ∪ S2 := by
    ext ⟨u, v⟩; simp only [S1, S2, mem_interedges_iff, mem_compl, mem_union, mem_image,
      mem_filter, hadj]
    exact ⟨fun ⟨hu, hv, h⟩ ↦ h.elim (fun h ↦ Or.inl ⟨u, ⟨hu, h ▸ hv⟩, h ▸ rfl⟩)
      (fun h ↦ Or.inr ⟨u, ⟨hu, h ▸ hv⟩, h ▸ rfl⟩), fun h ↦ by
        rcases h with ⟨x, ⟨hx, hx1⟩, he⟩ | ⟨x, ⟨hx, hx1⟩, he⟩ <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he <;> simp [hx, hx1]⟩
  have hdj : Disjoint S1 S2 := disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨u, -, rfl⟩ := mem_image.mp h1; obtain ⟨v, -, h⟩ := mem_image.mp h2
    exact hne u ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2).symm
  rw [hunion, card_union_of_disjoint hdj, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), cycleExits_sub_one_eq]
  dsimp only [cycleExits]; rw [two_mul]

private lemma cycleExits_pos {n : ℕ} [NeZero n] {s : Finset (Fin n)} (hne : s.Nonempty)
    (hlt : s.card < n) : 0 < cycleExits s := by
  by_contra h0; obtain ⟨v₀, hv₀⟩ := hne
  have hstep : ∀ v ∈ s, v + 1 ∈ s := fun v hv ↦ by
    by_contra hns; exact absurd (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hns⟩⟩) h0
  let f : ℕ → Fin n := fun m ↦ v₀ + ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩
  have hreach : ∀ m : ℕ, f m ∈ s := fun m ↦ by
    induction m with | zero => simpa [f] using hv₀ | succ m ih =>
      exact (show f (m + 1) = f m + 1 by
        dsimp only [f]; rw [add_assoc]; congr 1; exact Fin.ext (by simp [Fin.val_add])) ▸ hstep _ ih
  have := card_le_card (fun w _ ↦ by
    simpa [f, Nat.mod_eq_of_lt (w - v₀).isLt] using hreach (w - v₀).val : univ ⊆ s)
  rw [card_univ, Fintype.card_fin] at this; omega

private lemma card_cycle_zero_mem {n k l : ℕ} [NeZero n] (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hl1 : 1 ≤ l) :
    ((univ : Finset {s : Finset (Fin n) // s.card = k}).filter fun s ↦
      (0 : Fin n) ∈ s.1 ∧ cycleExits s.1 = l).card = k.choose l * (n - k - 1).choose (l - 1) := by
  by_cases hln : n - k < l
  · rw [card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
        have hle : cycleExits s.1 ≤ s.1ᶜ.card := card_le_card_of_injOn (· + 1)
          (fun _ hv ↦ mem_compl.mpr (mem_filter.mp hv).2) (fun _ _ _ _ ↦ add_right_cancel)
        rw [card_compl, Fintype.card_fin, s.2] at hle; have := (mem_filter.mp hs).2.2; omega),
      Nat.choose_eq_zero_of_lt (by omega : n - k - 1 < l - 1), mul_zero]
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  have hadd_lt : ∀ {x : Fin n}, x.val + 1 < n → (x + 1).val = x.val + 1 :=
    fun hx ↦ by rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hx]
  have hadd_top : ∀ {x : Fin n}, x.val = n - 1 → x + 1 = 0 := fun hx ↦ Fin.ext (by
    rw [Fin.val_add, h1val, hx, show n - 1 + 1 = n by omega, Nat.mod_self, Fin.val_zero])
  have hsum_count : ∀ {B : Finset (Fin k)} (m : Multiset B),
      ∑ b : B, m.count b = Multiset.card m := fun m ↦ by
    induction m using Multiset.induction_on <;> simp_all [Multiset.count_cons, sum_add_distrib]
  have hcnt_sum : ∀ {B : Finset (Fin k)} (S : Finset B) (f : B → Multiset B) (x : B),
      (∑ b ∈ S, f b).count x = ∑ b ∈ S, (f b).count x := fun S f x ↦ by
    induction S using Finset.induction <;> simp_all [Multiset.count_add]
  have hsigma_eq : ∀ {B₁ B₂ : Finset (Fin k)} (hB : B₁ = B₂) {m₁ : Sym B₁ (n - k - l)}
      {m₂ : Sym B₂ (n - k - l)}, (∀ i (hi₁ : i ∈ B₁) (hi₂ : i ∈ B₂),
        (m₁ : Multiset B₁).count ⟨i, hi₁⟩ = (m₂ : Multiset B₂).count ⟨i, hi₂⟩) →
      (⟨B₁, m₁⟩ : Σ B : Finset (Fin k), Sym B (n - k - l)) = ⟨B₂, m₂⟩ := by
    rintro B₁ _ rfl m₁ m₂ hc; congr 1; exact Sym.ext (Multiset.ext' fun b ↦ hc b.1 b.2 b.2)
  let dom := ((univ : Finset (Fin k)).powersetCard l).sigma fun B ↦
    (univ : Finset (Sym B (n - k - l)))
  have hdom_card : dom.card = k.choose l * (n - k - 1).choose (l - 1) := by
    rw [card_sigma, sum_congr rfl fun B hB ↦ by
        rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_coe, (mem_powersetCard.mp hB).2,
          show l + (n - k - l) - 1 = n - k - 1 by omega,
          show n - k - l = n - k - 1 - (l - 1) by omega,
          Nat.choose_symm (by omega : l - 1 ≤ n - k - 1)],
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hdom_card]
  let toGap : {s : Finset (Fin n) // s.card = k} → Fin k → ℕ := fun s i ↦
    let a := fun j : Fin k ↦ (s.1.orderEmbOfFin s.2 j).val
    if h : i.val + 1 < k then a ⟨i.val + 1, h⟩ - a i - 1 else n - 1 - a i
  let gapOf : (Σ B : Finset (Fin k), Sym B (n - k - l)) → Fin k → ℕ :=
    fun p i ↦ if hi : i ∈ p.1 then 1 + (p.2 : Multiset p.1).count ⟨i, hi⟩ else 0
  let pos : (Fin k → ℕ) → Fin k → ℕ := fun g i ↦ i.val + ∑ j ∈ univ.filter (· < i), g j
  have hpos_mono : ∀ g : Fin k → ℕ, StrictMono (pos g) := fun g i j hij ↦ by
    have hsum : ∑ m ∈ univ.filter (· < i), g m ≤ ∑ m ∈ univ.filter (· < j), g m :=
      sum_le_sum_of_subset fun m hm ↦ mem_filter.mpr
        ⟨mem_univ m, ((mem_filter.mp hm).2 : m < i).trans hij⟩
    have : i.val < j.val := hij; simp only [pos]; omega
  have hfilt_succ : ∀ (i : Fin k) (hi : i.val + 1 < k), univ.filter
      (· < (⟨i.val + 1, hi⟩ : Fin k)) = insert i (univ.filter (· < i)) := fun i hi ↦ by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  have hfilt_top : ∀ i : Fin k, i.val = k - 1 → univ = insert i (univ.filter (· < i)) :=
    fun i hi ↦ by ext j; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.lt_def,
      Fin.ext_iff, true_iff]; have := j.isLt; omega
  have ha_step : ∀ (s : {s : Finset (Fin n) // s.card = k}), (0 : Fin n) ∈ s.1 →
      ∀ i : Fin k, (s.1.orderEmbOfFin s.2 i).val = pos (toGap s) i := fun s h0 ⟨m, hm⟩ ↦ by
    induction m with
    | zero =>
      have hz : s.1.orderEmbOfFin s.2 ⟨0, hm⟩ = 0 :=
        le_antisymm ((orderEmbOfFin_zero s.2 hk1).symm ▸ min'_le s.1 0 h0) (Fin.zero_le _)
      simp [pos, show univ.filter (· < (⟨0, hm⟩ : Fin k)) = ∅ by ext ⟨j, _⟩; simp, hz]
    | succ m ih =>
      have hgap : toGap s ⟨m, by omega⟩ = (s.1.orderEmbOfFin s.2 ⟨m + 1, hm⟩).val -
          (s.1.orderEmbOfFin s.2 ⟨m, by omega⟩).val - 1 := by dsimp only [toGap]; split_ifs; rfl
      have := (s.1.orderEmbOfFin s.2).strictMono
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m) : (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩)
      have ih' := ih (by omega); dsimp only [pos] at ih' ⊢
      rw [hfilt_succ ⟨m, by omega⟩ hm, sum_insert (by simp)] at *; omega
  have hgap_pos_iff : ∀ (s : {s : Finset (Fin n) // s.card = k}), (0 : Fin n) ∈ s.1 →
      ∀ i : Fin k, 0 < toGap s i ↔ s.1.orderEmbOfFin s.2 i + 1 ∉ s.1 := fun s h0 i ↦ by
    let e := s.1.orderEmbOfFin s.2
    by_cases hnext : i.val + 1 < k
    · have hlt2 : (e i).val < (e ⟨i.val + 1, hnext⟩).val :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val) : i < ⟨i.val + 1, hnext⟩)
      have hval1 : (e i + 1).val = (e i).val + 1 :=
        hadd_lt (by have := (e ⟨i.val + 1, hnext⟩).isLt; omega)
      have hgap : toGap s i = (e ⟨i.val + 1, hnext⟩).val - (e i).val - 1 := by
        dsimp only [toGap]; split_ifs; rfl
      refine ⟨fun hpos hmem ↦ ?_, fun hnot ↦ by by_contra hle; exact hnot ((Fin.ext (by
        rw [hval1]; omega) : e i + 1 = e ⟨i.val + 1, hnext⟩) ▸ orderEmbOfFin_mem s.1 s.2 _)⟩
      obtain ⟨j, _, hj⟩ := mem_image.mp (by rwa [image_orderEmbOfFin_univ s.1 s.2] :
        e i + 1 ∈ univ.image e)
      have hjv : (e j).val = (e i).val + 1 := by rw [hj, hval1]
      have hij : i.val < j.val :=
        Fin.lt_def.mp (e.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega)))
      have := e.monotone (show (⟨i.val + 1, hnext⟩ : Fin k) ≤ j from Fin.le_def.mpr hij); omega
    · have hgap : toGap s i = n - 1 - (e i).val := by dsimp only [toGap]; split_ifs; rfl
      have hmax : ∀ v ∈ s.1, v.val ≤ (e i).val := fun v hv ↦ by
        obtain ⟨j, _, rfl⟩ := mem_image.mp (by rwa [image_orderEmbOfFin_univ s.1 s.2] :
          v ∈ univ.image e)
        exact e.monotone (Fin.le_def.mpr (by have := j.isLt; omega))
      by_cases htop : (e i).val = n - 1
      · exact ⟨fun _ ↦ by omega, fun hnot ↦ absurd ((hadd_top htop) ▸ h0) hnot⟩
      · have hval1 := hadd_lt (by have := (e i).isLt; omega : (e i).val + 1 < n)
        exact ⟨fun _ hmem ↦ by have := hmax _ hmem; rw [hval1] at this; omega, fun _ ↦ by omega⟩
  have hce : ∀ s : {s : Finset (Fin n) // s.card = k}, (0 : Fin n) ∈ s.1 →
      (univ.filter fun i ↦ 0 < toGap s i).card = cycleExits s.1 := fun s h0 ↦ by
    rw [cycleExits, ← card_image_of_injective _ (s.1.orderEmbOfFin s.2).injective]
    congr 1; ext v; simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hv⟩ ↦ hv ▸ ⟨orderEmbOfFin_mem s.1 s.2 i, (hgap_pos_iff s h0 i).mp hi⟩,
      fun ⟨_, hv1⟩ ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp (by rwa [image_orderEmbOfFin_univ s.1 s.2] :
      v ∈ univ.image (s.1.orderEmbOfFin s.2))
    exact ⟨i, (hgap_pos_iff s h0 i).mpr hv1, rfl⟩
  have hsum_gap : ∀ s : {s : Finset (Fin n) // s.card = k}, (0 : Fin n) ∈ s.1 →
      ∑ i, toGap s i = n - k := fun s h0 ↦ by
    have ha := ha_step s h0 ⟨k - 1, by omega⟩
    have hgl : toGap s ⟨k - 1, by omega⟩ =
        n - 1 - (s.1.orderEmbOfFin s.2 ⟨k - 1, by omega⟩).val := by
      dsimp only [toGap]; split_ifs with h <;> [omega; rfl]
    have := Nat.le_sub_one_of_lt (s.1.orderEmbOfFin s.2 ⟨k - 1, by omega⟩).isLt
    rw [hfilt_top ⟨k - 1, by omega⟩ rfl, sum_insert (by simp), hgl]
    simp only [pos] at ha; rw [ha]; change n - 1 - (k - 1 + _) + _ = n - k; omega
  have hgapOf_eq : ∀ {s : {s : Finset (Fin n) // s.card = k}} {B : Finset (Fin k)}
      (hB : B = univ.filter (0 < toGap s ·))
      (hc : (∑ b : B, Multiset.replicate (toGap s b.1 - 1) b).card = n - k - l),
      gapOf ⟨B, Sym.mk _ hc⟩ = toGap s := fun {s} _ hB _ ↦ by
    funext i; subst hB; dsimp only [gapOf]; split_ifs with hi
    · have hp : 0 < toGap s i := (mem_filter.mp hi).2
      rw [Sym.coe_mk, hcnt_sum]; simp [Multiset.count_replicate]; omega
    · simp at hi; omega
  refine card_bij (fun s hs ↦ ⟨univ.filter (0 < toGap s ·),
      Sym.mk (∑ b : univ.filter (0 < toGap s ·), Multiset.replicate (toGap s b.1 - 1) b) (by
        obtain ⟨_, h0, hexits⟩ := mem_filter.mp hs
        have hadd : ∑ i ∈ univ.filter (0 < toGap s ·), (toGap s i - 1 + 1) = n - k :=
          (sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (mem_filter.mp hi).2).trans
            ((sum_subset (subset_univ _) fun i _ hi ↦ Nat.eq_zero_of_not_pos
              fun hp ↦ hi (mem_filter.mpr ⟨mem_univ _, hp⟩)).trans (hsum_gap s h0))
        rw [Multiset.card_sum]; simp only [Multiset.card_replicate]
        rw [sum_coe_sort (univ.filter (0 < toGap s ·)) (fun b ↦ toGap s b - 1)]
        simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one,
          (hce s h0).trans hexits] at hadd
        omega)⟩)
    (fun s hs ↦ mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (hce s (mem_filter.mp hs).2.1).trans (mem_filter.mp hs).2.2⟩, mem_univ _⟩)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ by
      obtain ⟨_, h01, _⟩ := mem_filter.mp hs₁; obtain ⟨_, h02, _⟩ := mem_filter.mp hs₂
      have hgap := (hgapOf_eq rfl _).symm.trans ((congrArg gapOf heq).trans (hgapOf_eq rfl _))
      apply Subtype.ext
      rw [← image_orderEmbOfFin_univ s₁.1 s₁.2, ← image_orderEmbOfFin_univ s₂.1 s₂.2]
      congr 1; funext i; exact Fin.ext (by rw [ha_step s₁ h01 i, ha_step s₂ h02 i, hgap]))
    (fun ⟨B, m⟩ hBm ↦ by
      have hBc := (mem_powersetCard.mp (mem_sigma.mp hBm).1).2
      let g := gapOf ⟨B, m⟩
      have hsupp : univ.filter (0 < g ·) = B := by
        ext i; simp only [g, gapOf, mem_filter, mem_univ, true_and]
        split_ifs with hi <;> [exact iff_of_true (by omega) hi; exact iff_of_false (by omega) hi]
      have hsum : ∑ i, g i = n - k := by
        have hsum_not : ∑ i ∈ univ.filter (fun i ↦ i ∉ B), g i = 0 :=
          sum_eq_zero fun i hi ↦ by simp [g, gapOf, (mem_filter.mp hi).2]
        rw [← sum_filter_add_sum_filter_not univ (· ∈ B) g, hsum_not, add_zero,
          show univ.filter (· ∈ B) = B by ext i; simp,
          show ∑ i ∈ B, g i = ∑ b : B, (1 + (m : Multiset B).count b) by
            rw [← sum_coe_sort B g]; exact sum_congr rfl fun b _ ↦ by simp [g, gapOf, b.2],
          sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one,
          hsum_count, m.card_coe, hBc]; omega
      let f : Fin k → Fin n := fun i ↦ ⟨pos g i, by
        have := sum_le_sum_of_subset (f := g) (subset_univ (univ.filter (· < i)))
        have := i.isLt; simp only [pos]; omega⟩
      have hf_mono : StrictMono f := fun i j hij ↦ Fin.mk_lt_mk.mpr (hpos_mono g hij)
      have hs_card : (univ.image f).card = k := by
        rw [card_image_of_injective _ hf_mono.injective, card_univ, Fintype.card_fin]
      have hord : (univ.image f).orderEmbOfFin hs_card = f :=
        (orderEmbOfFin_unique hs_card (fun i ↦ mem_image_of_mem _ (mem_univ i)) hf_mono).symm
      let sv : {s : Finset (Fin n) // s.card = k} := ⟨univ.image f, hs_card⟩
      have h0 : (0 : Fin n) ∈ sv.1 := mem_image.mpr ⟨⟨0, hk1⟩, mem_univ _, Fin.ext (by
        simp [f, pos, show univ.filter (· < (⟨0, hk1⟩ : Fin k)) = ∅ by ext ⟨j, _⟩; simp])⟩
      have hgap_eq : toGap sv = g := by
        funext i; simp only [toGap, sv, hord]; split_ifs with hnext
        · dsimp only [f, pos]; rw [hfilt_succ i hnext, sum_insert (by simp)]; omega
        · rw [hfilt_top i (by omega : i.val = k - 1), sum_insert (by simp)] at hsum
          dsimp only [f, pos]; omega
      refine ⟨sv, mem_filter.mpr ⟨mem_univ _, h0, by rw [← hce sv h0, hgap_eq, hsupp, hBc]⟩,
        hsigma_eq (by rw [hgap_eq, hsupp]) fun i _ hi₂ ↦ ?_⟩
      simp only [Sym.coe_mk, hcnt_sum, Multiset.count_replicate, sum_ite_eq', mem_univ, ↓reduceIte]
      have : toGap sv i = 1 + (m : Multiset B).count ⟨i, hi₂⟩ := by
        rw [hgap_eq]; simp [g, gapOf, hi₂]
      omega)

/-- For `cycleGraph n` (`n ≥ 3`) and `1 ≤ k ≤ n - 1`, no configuration has degree `0`
(guarding division by `0` in Lemma A.1). -/
theorem tokenDegreeLevel_cycleGraph_zero {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    tokenDegreeLevel (cycleGraph n) k 0 = ∅ := by
  have : NeZero n := ⟨by omega⟩
  rw [eq_empty_iff_forall_notMem]; intro s hs
  rw [mem_tokenDegreeLevel, degree_tokenGraph_cycleGraph_eq hn s] at hs
  have := cycleExits_pos (card_pos.mp (by rw [s.2]; omega)) (by rw [s.2]; omega); omega

/-- Sum formula (Lemma A.1) for
`(tokenDegreeLevel (cycleGraph n) k (2 * l)).card` when `n ≥ 3`, `1 ≤ k ≤ n - 1`, and `1 ≤ l`. -/
theorem card_tokenDegreeLevel_cycleGraph_eq_add {n k l : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hl1 : 1 ≤ l) :
    (tokenDegreeLevel (cycleGraph n) k (2 * l)).card =
      k.choose l * (n - k - 1).choose (l - 1) + (k - 1).choose (l - 1) * (n - k).choose l := by
  have : NeZero n := ⟨by omega⟩
  set S := (univ : Finset {s : Finset (Fin n) // s.card = k}).filter (cycleExits ·.1 = l)
  have heq : tokenDegreeLevel (cycleGraph n) k (2 * l) = S := by
    ext s; simp only [S, mem_tokenDegreeLevel, mem_filter, mem_univ, true_and,
      degree_tokenGraph_cycleGraph_eq hn s]; omega
  have h1 : (S.filter fun s ↦ (0 : Fin n) ∈ s.1).card =
      k.choose l * (n - k - 1).choose (l - 1) := by
    rw [← card_cycle_zero_mem hn hk1 hkn hl1]; congr 1; ext s; simp [S, and_comm]
  have h2 : (S.filter fun s ↦ (0 : Fin n) ∉ s.1).card =
      (k - 1).choose (l - 1) * (n - k).choose l := by
    rw [← show n - (n - k) - 1 = k - 1 by omega, mul_comm,
      ← card_cycle_zero_mem hn (by omega : 1 ≤ n - k) (by omega : n - k ≤ n - 1) hl1]
    exact card_bij (fun s _ ↦ ⟨s.1ᶜ, by rw [card_compl, s.2, Fintype.card_fin]⟩)
      (fun s hs ↦ mem_filter.mpr ⟨mem_univ _, mem_compl.mpr (mem_filter.mp hs).2, by
        rw [cycleExits_compl_eq, (mem_filter.mp (mem_filter.mp hs).1).2]⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (compl_injective (congrArg Subtype.val h)))
      (fun t ht ↦ let ⟨_, h0, hex⟩ := mem_filter.mp ht
        ⟨⟨t.1ᶜ, by rw [card_compl, t.2, Fintype.card_fin]; omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simpa [cycleExits_compl_eq] using hex⟩,
            by simpa using h0⟩, Subtype.ext (compl_compl t.1)⟩)
  rw [heq, ← card_filter_add_card_filter_not (fun s ↦ (0 : Fin n) ∈ s.1) (s := S), h1, h2]

/-- Product identity for `(tokenDegreeLevel (cycleGraph n) k (2 * l)).card`
(Lemma A.1). -/
theorem mul_card_tokenDegreeLevel_cycleGraph {n k l : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hl1 : 1 ≤ l) :
    l * (tokenDegreeLevel (cycleGraph n) k (2 * l)).card =
      n * (k - 1).choose (l - 1) * (n - k - 1).choose (l - 1) := by
  have hch : ∀ a : ℕ, 1 ≤ a → l * a.choose l = a * (a - 1).choose (l - 1) := fun a ha ↦ by
    have h := Nat.add_one_mul_choose_eq (a - 1) (l - 1)
    rw [show a - 1 + 1 = a by omega, show l - 1 + 1 = l by omega] at h; linarith
  rw [card_tokenDegreeLevel_cycleGraph_eq_add hn hk1 hkn hl1, mul_add, ← mul_assoc, hch k hk1,
    ← mul_assoc l, mul_comm l, mul_assoc ((k - 1).choose _), hch (n - k) (by omega),
    show n * (k - 1).choose (l - 1) = (k + (n - k)) * (k - 1).choose (l - 1) by
      rw [Nat.add_sub_cancel' (by omega)]]; ring

/-- Rational formula (Lemma A.1) for
`(tokenDegreeLevel (cycleGraph n) k (2 * l)).card` when `n ≥ 3`, `1 ≤ k ≤ n - 1`, and `1 ≤ l`. -/
theorem card_tokenDegreeLevel_cycleGraph_rat {n k l : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (hl1 : 1 ≤ l) :
    ((tokenDegreeLevel (cycleGraph n) k (2 * l)).card : ℚ) =
      (k - 1).choose (l - 1) * (n - k - 1).choose (l - 1) * (n : ℚ) / l := by
  have hq : ((l * (tokenDegreeLevel (cycleGraph n) k (2 * l)).card : ℕ) : ℚ) =
      ((n * (k - 1).choose (l - 1) * (n - k - 1).choose (l - 1) : ℕ) : ℚ) := by
    exact_mod_cast mul_card_tokenDegreeLevel_cycleGraph hn hk1 hkn hl1
  push_cast at hq; exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (by linarith)

/-- Degree set of `tokenGraph (cycleGraph n) k` for `n ≥ 3` and `1 ≤ k ≤ n / 2`. -/
theorem tokenDegreeSet_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) :
    tokenDegreeSet (cycleGraph n) k = (Icc 1 k).image (2 * ·) := by
  have : NeZero n := ⟨by omega⟩
  ext d; rw [mem_tokenDegreeSet, mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩; rw [degree_tokenGraph_cycleGraph_eq hn s]
    exact ⟨cycleExits s.1, mem_Icc.mpr ⟨cycleExits_pos
      (card_pos.mp (by rw [s.2]; omega)) (by rw [s.2]; omega),
      (card_filter_le _ _).trans_eq s.2⟩, rfl⟩
  · rintro ⟨l, hl, rfl⟩; obtain ⟨hl1, _⟩ := mem_Icc.mp hl
    have hmul := mul_card_tokenDegreeLevel_cycleGraph hn hk1 (by omega) hl1
    have hpos : 0 < n * (k - 1).choose (l - 1) * (n - k - 1).choose (l - 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))
    obtain ⟨s, hs⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hmul ▸ hpos))
    exact ⟨s, (mem_tokenDegreeLevel _ _ _).mp hs⟩

/-- Figure 6 benchmark: `{0, 1, 5}` in `tokenGraph (cycleGraph 7) 3` has degree `4`. -/
theorem degree_tokenGraph_cycleGraph_seven_three :
    (tokenGraph (cycleGraph 7) 3).degree ⟨{0, 1, 5}, by decide⟩ = 4 := by
  rw [degree_tokenGraph_cycleGraph_eq (by omega)]; dsimp only [cycleExits]; decide

end CycleGraphs

/-! ### 3. Co-Matching Regular Graphs ($d = n - 2$)
Lemma A.2 and Appendix Lemma A.3 -/

section SubTwoRegular

/-- Every `(n - 2)`-regular graph on `n ≥ 2` vertices has an even number of vertices. -/
theorem even_card_of_isRegularOfDegree_sub_two {V : Type*} [Fintype V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hn : 2 ≤ Fintype.card V)
    (hreg : L.IsRegularOfDegree (Fintype.card V - 2)) : Even (Fintype.card V) := by
  classical
  have := two_mul_edges_eq_mul_deg ((show Fintype.card V - 1 - (Fintype.card V - 2) = 1 by
    omega) ▸ hreg.compl)
  exact ⟨Lᶜ.edgeFinset.card, by omega⟩

private noncomputable def complementEdgeEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hcompl : Lᶜ.IsRegularOfDegree 1) :
    Lᶜ.edgeFinset × Bool ≃ V :=
  let f (p : Lᶜ.edgeFinset × Bool) : V :=
    if p.2 then (Quot.out p.1.1).2 else (Quot.out p.1.1).1
  have hmem : ∀ e b, f (e, b) ∈ e.1 := fun e b ↦ (Quot.out_eq e.1) ▸ by
    cases b <;> [exact Sym2.mem_mk_left _ _; exact Sym2.mem_mk_right _ _]
  Equiv.ofBijective f ⟨fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h ↦ by
    obtain ⟨e₀, he₀⟩ := card_eq_one.mp
      ((Lᶜ.card_incidenceFinset_eq_degree (f (e₁, b₁))).trans (hcompl.degree_eq _))
    have hinc : ∀ e b, f (e, b) = f (e₁, b₁) → e.1 = e₀ := fun e b h' ↦
      mem_singleton.mp (he₀ ▸ mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp e.2, h' ▸ hmem e b⟩)
    obtain rfl : e₁ = e₂ := Subtype.ext ((hinc e₁ b₁ rfl).trans (hinc e₂ b₂ h.symm).symm)
    have hadj : Lᶜ.Adj (f (e₁, false)) (f (e₁, true)) :=
      mem_edgeFinset.mp ((Quot.out_eq e₁.1).symm ▸ e₁.2)
    cases b₁ <;> cases b₂ <;>
      first | rfl | exact absurd h (Lᶜ.ne_of_adj hadj) | exact absurd h.symm (Lᶜ.ne_of_adj hadj),
    fun v ↦ by
      obtain ⟨e₀, he₀⟩ := card_eq_one.mp
        ((Lᶜ.card_incidenceFinset_eq_degree v).trans (hcompl.degree_eq v))
      obtain ⟨he, hve⟩ := mem_incidenceFinset.mp (he₀ ▸ mem_singleton_self e₀)
      rw [← Quot.out_eq e₀, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl <;> [exact ⟨(⟨e₀, mem_edgeFinset.mpr he⟩, false), rfl⟩;
        exact ⟨(⟨e₀, mem_edgeFinset.mpr he⟩, true), rfl⟩]⟩

private lemma degree_tokenGraph_eq_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hn : 2 ≤ Fintype.card V)
    (hreg : L.IsRegularOfDegree (Fintype.card V - 2)) {k : ℕ} (hk : k ≤ Fintype.card V / 2)
    (s : {s : Finset V // s.card = k}) : (tokenGraph L k).degree s =
      k * (Fintype.card V - 2) - k * (k - 1) + 2 * (Lᶜ.induce (s.1 : Set V)).edgeFinset.card := by
  have := degree_tokenGraph_eq_of_isRegularOfDegree L hreg s
  have := card_edgeFinset_induce_add_compl L s
  have : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; have := (Nat.even_mul_pred_self k).two_dvd; omega
  have := Nat.mul_le_mul_left k (show k - 1 ≤ Fintype.card V - 2 by omega); omega

private lemma card_induce_compl_eq_inter {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hcompl : Lᶜ.IsRegularOfDegree 1) (s : Finset V) :
    (Lᶜ.induce (s : Set V)).edgeFinset.card =
      ((univ.filter fun e : Lᶜ.edgeFinset ↦ complementEdgeEquiv hcompl (e, false) ∈ s) ∩
        (univ.filter fun e : Lᶜ.edgeFinset ↦ complementEdgeEquiv hcompl (e, true) ∈ s)).card := by
  classical
  let φ := complementEdgeEquiv hcompl
  have hadj : ∀ e : Lᶜ.edgeFinset, Lᶜ.Adj (φ (e, false)) (φ (e, true)) := fun e ↦
    mem_edgeFinset.mp ((Quot.out_eq e.1).symm ▸ e.2)
  symm; refine card_bij (fun e he ↦ s(⟨φ (e, false), (mem_filter.mp (mem_inter.mp he).1).2⟩,
      ⟨φ (e, true), (mem_filter.mp (mem_inter.mp he).2).2⟩))
    (fun e _ ↦ mem_edgeFinset.mpr (hadj e)) (fun e₁ _ e₂ _ heq ↦ by
      have h := congrArg (Sym2.map Subtype.val) heq; simp only [Sym2.map_mk] at h
      exact Subtype.ext ((Quot.out_eq e₁.1).symm.trans (h.trans (Quot.out_eq e₂.1))))
    (fun e' he' ↦ by induction e' using Sym2.ind with | _ x y =>
      let e : Lᶜ.edgeFinset := ⟨s(x.1, y.1), mem_edgeFinset.mpr
        (mem_edgeFinset.mp he' : (Lᶜ.induce (s : Set V)).Adj x y)⟩
      have heq := Quot.out_eq e.1
      have hm : ∀ v ∈ e.1, v ∈ s := fun v hv ↦ by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact Subtype.coe_prop _
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨e,
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm _ (heq ▸ Sym2.mem_mk_left _ _)⟩,
          mem_filter.mpr ⟨mem_univ _, hm _ (heq ▸ Sym2.mem_mk_right _ _)⟩⟩,
        Sym2.eq_iff.mpr (by first | exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩ |
          exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)⟩)

/-- Exact formula for `(tokenDegreeLevel L k d).card` (Appendix Lemma A.3) when `L` is
`(n - 2)`-regular and `k ≤ n / 2`, for `d = k * (n - 2) - k * (k - 1) + 2 * jd`. -/
theorem card_tokenDegreeLevel_of_isRegularOfDegree_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hn : 2 ≤ Fintype.card V)
    (hreg : L.IsRegularOfDegree (Fintype.card V - 2)) {k : ℕ}
    (hkn : k ≤ Fintype.card V / 2) {jd : ℕ} :
    (tokenDegreeLevel L k (k * (Fintype.card V - 2) - k * (k - 1) + 2 * jd)).card =
      ∑ l ∈ Icc 0 k, if l + jd ≤ k then
        (Fintype.card V / 2).choose l * l.choose jd * (Fintype.card V / 2 - l).choose (k - l - jd)
      else 0 := by
  classical
  have hcompl : Lᶜ.IsRegularOfDegree 1 :=
    (show Fintype.card V - 1 - (Fintype.card V - 2) = 1 by omega) ▸ hreg.compl
  have hcardE : Fintype.card Lᶜ.edgeFinset = Fintype.card V / 2 := by
    have := two_mul_edges_eq_mul_deg hcompl; rw [Fintype.card_coe]; omega
  let φ := complementEdgeEquiv hcompl; let E := Lᶜ.edgeFinset
  let row0 : Finset V → Finset E := fun s ↦ univ.filter fun e ↦ φ (e, false) ∈ s
  let row1 : Finset V → Finset E := fun s ↦ univ.filter fun e ↦ φ (e, true) ∈ s
  let build : Finset E → Finset E → Finset V :=
    fun A B ↦ A.image (fun e ↦ φ (e, false)) ∪ B.image (fun e ↦ φ (e, true))
  have hinj_b : ∀ b : Bool, Injective (fun e : E ↦ φ (e, b)) :=
    fun _ _ _ h ↦ (Prod.mk.inj (φ.injective h)).1
  have hdj_lr : ∀ A B : Finset E, Disjoint (A.image fun e ↦ φ (e, false))
      (B.image fun e ↦ φ (e, true)) := fun _ _ ↦ disjoint_left.mpr fun _ h0 h1 ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp h0; obtain ⟨_, _, h⟩ := mem_image.mp h1
    exact Bool.noConfusion (Prod.mk.inj (φ.injective h)).2
  have hrows : ∀ A B : Finset E, row0 (build A B) = A ∧ row1 (build A B) = B := fun A B ↦ by
    constructor <;> ext e <;> simp [row0, row1, build, φ.injective.eq_iff]
  have hbuild_id : ∀ s : Finset V, build (row0 s) (row1 s) = s := fun s ↦ by
    ext v; simp only [build, row0, row1, mem_union, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun ⟨_, he, h⟩ ↦ h ▸ he) (fun ⟨_, he, h⟩ ↦ h ▸ he), fun hv ↦
      let ⟨⟨e, b⟩, h⟩ := φ.surjective v
      by cases b <;> [exact Or.inl ⟨e, h ▸ hv, h⟩; exact Or.inr ⟨e, h ▸ hv, h⟩]⟩
  have hsplit_jk : ∀ {A J K : Finset E}, J ⊆ A → K ⊆ Aᶜ → A ∩ (J ∪ K) = J ∧ (J ∪ K) \ A = K :=
    fun hJ hK ↦ ⟨by rw [inter_union_distrib_left, inter_eq_right.mpr hJ,
        disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_right hK), union_empty], by
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hJ, empty_union,
        Finset.sdiff_eq_self_iff_disjoint.mpr (disjoint_compl_left.mono_left hK)]⟩
  let d := k * (Fintype.card V - 2) - k * (k - 1) + 2 * jd
  let dom := ((Icc 0 k).filter (· + jd ≤ k)).sigma fun l ↦
    ((univ : Finset E).powersetCard l).sigma fun S0 ↦
      (S0.powersetCard jd) ×ˢ (S0ᶜ.powersetCard (k - l - jd))
  have hdom_card : dom.card = ∑ l ∈ Icc 0 k, if l + jd ≤ k then
      (Fintype.card V / 2).choose l * l.choose jd * (Fintype.card V / 2 - l).choose (k - l - jd)
    else 0 := by
    rw [card_sigma, ← sum_filter]; refine sum_congr rfl fun l _ ↦ ?_
    rw [card_sigma, sum_congr rfl fun S0 hS0 ↦ by rw [card_product, card_powersetCard,
        card_powersetCard, card_compl, Fintype.card_coe, ← Fintype.card_coe E, hcardE,
        (mem_powersetCard.mp hS0).2],
      sum_const, card_powersetCard, card_univ, hcardE, smul_eq_mul, mul_assoc]
  rw [← hdom_card]; symm
  refine card_bij (fun p hp ↦ ⟨build p.2.1 (p.2.2.1 ∪ p.2.2.2), by
      have hl := mem_filter.mp (mem_sigma.mp hp).1; have h1 := mem_sigma.mp (mem_sigma.mp hp).2
      have hJ := mem_powersetCard.mp (mem_product.mp h1.2).1
      have hK := mem_powersetCard.mp (mem_product.mp h1.2).2
      rw [card_union_of_disjoint (hdj_lr _ _), card_image_of_injective _ (hinj_b false),
        card_image_of_injective _ (hinj_b true), card_union_of_disjoint
          (disjoint_compl_right.mono hJ.1 hK.1), (mem_powersetCard.mp h1.1).2, hJ.2, hK.2]
      have := (mem_Icc.mp hl.1).2; have := hl.2; omega⟩)
    (fun p hp ↦ by
      have hJK := mem_product.mp (mem_sigma.mp (mem_sigma.mp hp).2).2
      rw [mem_tokenDegreeLevel, degree_tokenGraph_eq_sub_two hn hreg hkn,
        card_induce_compl_eq_inter hcompl]; change _ + 2 * (row0 _ ∩ row1 _).card = d
      rw [(hrows _ _).1, (hrows _ _).2, (hsplit_jk (mem_powersetCard.mp hJK.1).1
        (mem_powersetCard.mp hJK.2).1).1, (mem_powersetCard.mp hJK.1).2])
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hv := congrArg Subtype.val heq
      have hS := (hrows _ _).1.symm.trans ((congrArg row0 hv).trans (hrows _ _).1)
      have hU := (hrows _ _).2.symm.trans ((congrArg row1 hv).trans (hrows _ _).2)
      have h1 := mem_sigma.mp (mem_sigma.mp hp₁).2; have h2 := mem_sigma.mp (mem_sigma.mp hp₂).2
      have hl : p₁.1 = p₂.1 := by
        rw [← (mem_powersetCard.mp h1.1).2, ← (mem_powersetCard.mp h2.1).2, hS]
      have s1 := hsplit_jk (mem_powersetCard.mp (mem_product.mp h1.2).1).1
        (mem_powersetCard.mp (mem_product.mp h1.2).2).1
      have s2 := hsplit_jk (mem_powersetCard.mp (mem_product.mp h2.2).1).1
        (mem_powersetCard.mp (mem_product.mp h2.2).2).1
      rcases p₁ with ⟨l₁, S0₁, J₁, K₁⟩; rcases p₂ with ⟨l₂, S0₂, J₂, K₂⟩
      dsimp only at hl hS hU s1 s2; subst hl hS
      rw [show J₁ = J₂ by rw [← s1.1, hU, s2.1], show K₁ = K₂ by rw [← s1.2, hU, s2.2]])
    (fun s hs ↦ by
      rw [mem_tokenDegreeLevel, degree_tokenGraph_eq_sub_two hn hreg hkn,
        card_induce_compl_eq_inter hcompl] at hs
      have hc0 : k = (row0 s.1).card + (row1 s.1).card := by
        have := congrArg Finset.card (hbuild_id s.1)
        rw [card_union_of_disjoint (hdj_lr _ _), card_image_of_injective _ (hinj_b false),
          card_image_of_injective _ (hinj_b true), s.2] at this
        exact this.symm
      have := card_le_card (inter_subset_right (s₁ := row0 s.1) (s₂ := row1 s.1))
      have hu := card_sdiff_add_card_inter (row1 s.1) (row0 s.1); rw [inter_comm] at hu
      refine ⟨⟨(row0 s.1).card, row0 s.1, ⟨row0 s.1 ∩ row1 s.1, row1 s.1 \ row0 s.1⟩⟩, ?_,
        Subtype.ext ((congrArg (build (row0 s.1)) (by
          dsimp only; rw [union_comm, inter_comm (row0 s.1), sdiff_union_inter])).trans
            (hbuild_id s.1))⟩
      simp only [dom, mem_sigma, mem_filter, mem_Icc, mem_powersetCard, mem_product, subset_univ,
        true_and]
      change _ + 2 * (row0 s.1 ∩ row1 s.1).card = d at hs
      exact ⟨⟨⟨Nat.zero_le _, by omega⟩, by omega⟩, ⟨inter_subset_left, by omega⟩,
        fun e he ↦ mem_compl.mpr (mem_sdiff.mp he).2, by omega⟩)

/-- Degree set of `tokenGraph L k` (Lemma A.2) for `(n - 2)`-regular
`L` (`n ≥ 2`) and `k ≤ n / 2`. -/
theorem tokenDegreeSet_of_isRegularOfDegree_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [DecidableRel L.Adj] (hn : 2 ≤ Fintype.card V)
    (hreg : L.IsRegularOfDegree (Fintype.card V - 2)) {k : ℕ}
    (hkn : k ≤ Fintype.card V / 2) : tokenDegreeSet L k =
      (Icc 0 (k / 2)).image fun j ↦ k * (Fintype.card V - 2) - k * (k - 1) + 2 * j := by
  have hcompl : Lᶜ.IsRegularOfDegree 1 :=
    (show Fintype.card V - 1 - (Fintype.card V - 2) = 1 by omega) ▸ hreg.compl
  ext d; refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := (mem_tokenDegreeSet L k d).mp hd
    have := two_mul_card_edgeFinset_induce_le Lᶜ hcompl s
    exact mem_image.mpr ⟨(Lᶜ.induce (s.1 : Set V)).edgeFinset.card,
      mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, (degree_tokenGraph_eq_sub_two hn hreg hkn s).symm⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hd; have hj_le := (mem_Icc.mp hj).2
    rw [← nonempty_tokenDegreeLevel_iff, ← card_pos,
      card_tokenDegreeLevel_of_isRegularOfDegree_sub_two hn hreg hkn]
    refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k - j, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
    simp only [show k - j + j ≤ k by omega, ↓reduceIte, show k - (k - j) - j = 0 by omega,
      Nat.choose_zero_right, mul_one]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Every degree in `tokenDegreeSet L k` (Lemma A.2) is even when `L`
is `(n - 2)`-regular on `n ≥ 2` vertices. -/
theorem even_of_mem_tokenDegreeSet_of_isRegularOfDegree_sub_two {V : Type*} [Fintype V]
    [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj] (hn : 2 ≤ Fintype.card V)
    (hreg : L.IsRegularOfDegree (Fintype.card V - 2)) (k : ℕ) :
    ∀ d ∈ tokenDegreeSet L k, Even d := by
  obtain ⟨m, hm⟩ := even_card_of_isRegularOfDegree_sub_two hn hreg
  intro d hd; obtain ⟨s, rfl⟩ := (mem_tokenDegreeSet L k d).mp hd
  exact (even_degree_tokenGraph_iff L hreg s).mpr (Even.mul_left ⟨m - 1, by omega⟩ k)

/-- Rank remark (`line 301`): the number of distinct degrees in `tokenDegreeSet L k` strictly
exceeding `k * (n - 2) - k * (k - 1) + 2 * jd` equals `k / 2 - jd`. -/
theorem card_filter_gt_tokenDegreeSet_of_isRegularOfDegree_sub_two {V : Type*} [Fintype V]
    [DecidableEq V] {L : SimpleGraph V} [DecidableRel L.Adj] (hn : 2 ≤ Fintype.card V)
    (hreg : L.IsRegularOfDegree (Fintype.card V - 2)) {k : ℕ}
    (hkn : k ≤ Fintype.card V / 2) {jd : ℕ} :
    ((tokenDegreeSet L k).filter fun d' ↦
        k * (Fintype.card V - 2) - k * (k - 1) + 2 * jd < d').card = k / 2 - jd := by
  rw [tokenDegreeSet_of_isRegularOfDegree_sub_two hn hreg hkn]
  let f : ℕ → ℕ := fun j ↦ k * (Fintype.card V - 2) - k * (k - 1) + 2 * j
  have heq : ((Icc 0 (k / 2)).image f).filter (f jd < ·) = (Icc (jd + 1) (k / 2)).image f := by
    ext d'; simp only [mem_filter, mem_image, mem_Icc]
    exact ⟨fun ⟨⟨j, hj, h⟩, hlt⟩ ↦ ⟨j, ⟨by subst h; dsimp [f] at hlt; omega, hj.2⟩, h⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨⟨j, ⟨Nat.zero_le _, hj.2⟩, h⟩, by subst h; dsimp [f]; omega⟩⟩
  rw [heq, card_image_of_injective _ (fun _ _ h ↦ by dsimp [f] at h; omega), Nat.card_Icc]; omega

/-- Figure 7 benchmark: adjacency characterization in the complement `k222ᶜ`. -/
theorem k222_compl_adj_iff (u v : Fin 6) : k222ᶜ.Adj u v ↔ u ≠ v ∧ u.val / 2 = v.val / 2 := by
  simp [compl_adj, k222_adj]

/-- Figure 7 benchmark: `k222ᶜ` is `1`-regular on `Fin 6`. -/
theorem k222_compl_isRegularOfDegree :
    k222ᶜ.IsRegularOfDegree 1 := by simpa using k222_isRegularOfDegree.compl

/-- Figure 7 benchmark: `k222ᶜ` has `3` edges (disjoint union of three `K_2` components). -/
theorem k222_compl_edgeFinset_card : k222ᶜ.edgeFinset.card = 3 := by
  have := two_mul_edges_eq_mul_deg k222_compl_isRegularOfDegree; simp at this; omega

/-- Figure 7 benchmark: reachability in `k222ᶜ` agrees with equality of `u.val / 2` blocks. -/
theorem k222_compl_reachable_iff (u v : Fin 6) : k222ᶜ.Reachable u v ↔ u.val / 2 = v.val / 2 :=
  ⟨fun ⟨w⟩ ↦ w.rec (motive := fun {a b} _ ↦ a.val / 2 = b.val / 2) rfl
      fun h _ ih ↦ ((k222_compl_adj_iff _ _).mp h).2.trans ih,
   fun h ↦ if huv : u = v then huv ▸ Reachable.refl u else
    ((k222_compl_adj_iff u v).mpr ⟨huv, h⟩).reachable⟩

/-- Figure 7 benchmark: every connected component (reachability class) of `k222ᶜ` has size `2`. -/
theorem k222_compl_card_reach (u : Fin 6) : Nat.card {v : Fin 6 // k222ᶜ.Reachable u v} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (k222_compl_reachable_iff u)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]; fin_cases u <;> decide

/-- Figure 7 benchmark: `k222ᶜ` has `3` connected components. -/
theorem k222_compl_card_connectedComponent : Nat.card k222ᶜ.ConnectedComponent = 3 := by
  let e : k222ᶜ.ConnectedComponent ≃ Fin 3 :=
    { toFun := Quot.lift (fun v ↦ ⟨v.val / 2, by omega⟩)
        (fun _ _ h ↦ Fin.ext ((k222_compl_reachable_iff _ _).mp h))
      invFun := fun i ↦ k222ᶜ.connectedComponentMk ⟨2 * i.val, by omega⟩
      left_inv := Quot.ind fun v ↦ Quot.sound
        ((k222_compl_reachable_iff ⟨2 * (v.val / 2), by omega⟩ v).mpr (by dsimp only; omega))
      right_inv := fun i ↦ Fin.ext (by change (2 * i.val) / 2 = i.val; omega) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end SubTwoRegular

end Papers.arxiv_2210_11985
