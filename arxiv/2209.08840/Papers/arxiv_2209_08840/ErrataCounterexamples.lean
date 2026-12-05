module

/- Source paper attribution (adapted work):
   Adapted from: Ivan Jokić and Piet Van Mieghem, "Number of paths in a graph",
   arXiv:2209.08840 (v1), https://arxiv.org/abs/2209.08840.
   Copyright (c) 2022 Ivan Jokić and Piet Van Mieghem, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2209_08840.InclusionExclusionPaths
public import Papers.arxiv_2209_08840.SingleVisitPaths
import Papers.arxiv_2209_08840.ExplicitPathMatrices

/-!
# Formalized Counterexamples for Source Discrepancies

Compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
for the eight statement and index discrepancies in Ivan Jokić and Piet Van Mieghem, *Number of
paths in a graph* (`arXiv:2209.08840v1`): seven on genuine connected simple graphs satisfying
`1 ≤ k ≤ N - 1` (`N ≥ 3`) and one (`erratum_simplified_index_bounds_counterexample`) on the mixed
`0`/`1`-based summation index domain (`N = 3`, `k = 1 ≤ N - 1`).

## Main declarations

- `Papers.arxiv_2209_08840.erratum_inclusion_exclusion_truncation_counterexample`: `pathGraph 6`
  (`k = 5`) counterexample for  (Section 3.2; repaired
  in `Papers.arxiv_2209_08840.repeatUnionMatrix_eq_sum_powersetCard`).
- `Papers.arxiv_2209_08840.erratum_recursive_missing_adj_counterexample`:
  `⊤ : SimpleGraph (Fin 4)` (`k = 3`) counterexample for the display before
   (Section 3.3; repaired in
  `Papers.arxiv_2209_08840.pathMatrix_add_repeatUnion_eq_mul_adjMatrix`).
- `Papers.arxiv_2209_08840.erratum_paths_conditions_missing_guard_counterexample`: `pathGraph 4`
  (`k = 1`, `(0, 3)`) counterexample for  (Section 3.3; repaired
  in `Papers.arxiv_2209_08840.pathMatrix_succ_apply_eq_sum_neighborFinset`).
- `Papers.arxiv_2209_08840.erratum_k4_walk_identity_counterexample`: `⊤ : SimpleGraph (Fin 6)`
  (`k = 4`) counterexample for  (Section 3.7; repaired in
  `Papers.arxiv_2209_08840.adjMatrix_pow_four_eq_pathMatrix_four_add`).
- `Papers.arxiv_2209_08840.erratum_single_visit_formula_counterexample`: `pathGraph 3`
  (`k = 2`, vertex `1`) counterexample for  (Section 4; repaired
  in `Papers.arxiv_2209_08840.singleVisitWalkMatrix_eq`).
- `Papers.arxiv_2209_08840.erratum_unrestricted_seq_sum_counterexample`: `pathGraph 3` (`k = 2`)
  counterexample for  (Section 4.1; repaired in
  `Papers.arxiv_2209_08840.pathMatrix_eq_sum_embedding_seqEdgeProd`).
- `Papers.arxiv_2209_08840.erratum_simplified_index_bounds_counterexample`: `N = 3`, `k = 1`
  counterexample for  (Section 5.2; repaired in
  `Papers.arxiv_2209_08840.pathMatrix_eq_sum_strictMono_sub_inclusion_exclusion`).
- `Papers.arxiv_2209_08840.erratum_appendix_a_j2_guard_counterexample`: `⊤ : SimpleGraph (Fin 4)`
  (`k = 3`) counterexample for  and
   (Appendix A; repaired in
  `Papers.arxiv_2209_08840.sum_ordered_repeatPair_inter_split_j2_eq`).

## Source correspondence

Corresponds to `20220919_Network_Paths_ArXiv.tex`
(`arXiv:2209.08840v1`) and `Papers/arxiv_2209_08840/README.md` (`## Formalization Notes`).
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2209_08840

/-! ### Helper Lemmas -/

private lemma pathMatrix_diag_eq_zero {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] [AddMonoidWithOne R] {k : ℕ} (hk : 1 ≤ k) (u : V) :
    pathMatrix G R k u u = 0 := by
  rw [pathMatrix_apply]
  have hemp : pathFinset G k u u = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_pathFinset_iff] at hw
    have hnil : w.Nil := Walk.isPath_iff_nil.mp hw.1
    have h0 : w.length = 0 := Walk.Nil.length_eq_zero hnil
    omega
  simp [hemp]

private lemma pathMatrix_nat_eq_cast_int {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    ((pathMatrix G ℕ k u v : ℕ) : ℤ) = pathMatrix G ℤ k u v := by
  rw [pathMatrix_apply, pathMatrix_apply, Nat.cast_id]

private lemma pathMatrix_eq_nat_of_int_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ} {u v : V} {m : ℕ}
    (h : pathMatrix G ℤ k u v = (m : ℤ)) :
    pathMatrix G ℕ k u v = m := by
  rw [← Int.natCast_inj, pathMatrix_nat_eq_cast_int, h]

private lemma pathGraph_six_pathMatrix_five_01 :
    pathMatrix (pathGraph 6) ℤ 5 0 1 = 0 := by
  rw [pathMatrix_apply]
  have hemp : pathFinset (pathGraph 6) 5 0 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_pathFinset_iff] at hw
    rcases hw with ⟨hp, hl⟩
    cases w with
    | @cons _ b _ hadj w' =>
      have hb1 : b = 1 := by
        rw [pathGraph_adj] at hadj
        rcases hadj with h | h <;> fin_cases b <;> simp_all
      subst hb1
      have hpath' : w'.IsPath := (Walk.cons_isPath_iff hadj w').mp hp |>.1
      have hnil' : w'.Nil := Walk.isPath_iff_nil.mp hpath'
      have hlen' : w'.length = 0 := Walk.Nil.length_eq_zero hnil'
      simp only [Walk.length_cons, hlen'] at hl
      omega
  simp [hemp]

private lemma pathGraph_adj_parity {n : ℕ} {u v : Fin n} (h : (pathGraph n).Adj u v) :
    u.val % 2 ≠ v.val % 2 := by
  rw [pathGraph_adj] at h
  rcases h with h | h <;> omega

private lemma walk_pathGraph_getVert_parity {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v)
    {i : ℕ} (hi : i ≤ w.length) :
    (w.getVert i).val % 2 = (u.val + i) % 2 := by
  induction i generalizing u v with
  | zero => simp
  | succ i ih =>
    cases w with
    | nil => simp at hi
    | @cons _ b _ hadj w' =>
      simp only [Walk.length_cons] at hi
      rw [Walk.getVert_cons_succ, ih w' (by omega)]
      have hpar := pathGraph_adj_parity hadj
      omega

private lemma pathGraph_six_repeatInter_subset_evenOdd {S : Finset (ℕ × ℕ)} (hS : S ⊆ repeatPairs 5)
    {w : (pathGraph 6).Walk 0 1} (hw : w ∈ repeatInterWalkFinset (pathGraph 6) 5 S 0 1) :
    S ⊆ {(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)} := by
  intro p hp
  have hmem := (mem_repeatInterWalkFinset_iff (pathGraph 6)).mp hw
  have hp_mem := (mem_repeatPairs_iff).mp (hS hp)
  have hpar1 := walk_pathGraph_getVert_parity w (i := p.1) (by omega)
  have hpar2 := walk_pathGraph_getVert_parity w (i := p.2) (by omega)
  rw [hmem.2 p hp] at hpar1
  have hmod : p.1 % 2 = p.2 % 2 := by simpa using hpar1.symm.trans hpar2
  have hmemS : p ∈ (repeatPairs 5).filter fun q ↦ q.1 % 2 = q.2 % 2 :=
    Finset.mem_filter.mpr ⟨hS hp, hmod⟩
  have hfilt : (repeatPairs 5).filter (fun q ↦ q.1 % 2 = q.2 % 2) =
      {(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)} := by decide
  rwa [hfilt] at hmemS

private lemma pathGraph_six_repeatInter_evenOdd_card :
    (repeatInterWalkFinset (pathGraph 6) 5
      {(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)} 0 1).card = 1 := by
  have hadj01 : (pathGraph 6).Adj 0 1 := by rw [pathGraph_adj]; decide
  let w0 : (pathGraph 6).Walk 0 1 :=
    .cons hadj01 (.cons hadj01.symm (.cons hadj01 (.cons hadj01.symm (.cons hadj01 .nil))))
  have hsing : repeatInterWalkFinset (pathGraph 6) 5
      {(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)} 0 1 = {w0} := by
    ext w
    rw [mem_repeatInterWalkFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hl, hrep⟩ ↦ ?_, ?_⟩
    · have h0 : w.getVert 0 = 0 := Walk.getVert_zero w
      have h2 : w.getVert 2 = 0 := (hrep (0, 2) (by decide)).symm.trans h0
      have h4 : w.getVert 4 = 0 := (hrep (0, 4) (by decide)).symm.trans h0
      have h1 : w.getVert 1 = 1 := by
        have ha := w.adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero, pathGraph_adj] at ha
        rcases ha with h | h
        · exact Fin.ext (by simpa using h.symm)
        · simp at h
      have h3 : w.getVert 3 = 1 := (hrep (1, 3) (by decide)).symm.trans h1
      have h5 : w.getVert 5 = 1 := (hrep (1, 5) (by decide)).symm.trans h1
      apply Walk.ext_getVert_le_length (by simp [w0, hl])
      intro i hi
      rw [hl] at hi
      interval_cases i <;>
        first | exact h0.trans rfl | exact h1.trans rfl | exact h2.trans rfl |
          exact h3.trans rfl | exact h4.trans rfl | exact h5.trans rfl
    · rintro rfl
      refine ⟨rfl, fun p hp ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hsing, Finset.card_singleton]

/-! ### Counterexamples for Source Discrepancies -/

/-- Counterexample on `G = pathGraph 6` (`N = 6`, `k = 5 ≤ N - 1`) showing that truncating the
inclusion-exclusion sum for `repeatUnionMatrix G ℤ 5` at intersection order `m ≤ 5` (instead of
`5 * (5 - 1) / 2 = 10`) yields `6` at `(0, 1)` whereas `repeatUnionMatrix G ℤ 5 0 1 = 5`, giving
`(A^5 - truncSum) 0 1 = -1 ≠ 0 = P_5 0 1`. -/
theorem erratum_inclusion_exclusion_truncation_counterexample :
    let G := pathGraph 6
    let truncSum : Matrix (Fin 6) (Fin 6) ℤ :=
      ∑ m ∈ Finset.Icc 1 5, (-1 : ℤ) ^ (m - 1) •
        ∑ S ∈ (repeatPairs 5).powersetCard m, repeatInterMatrix G ℤ 5 S
    truncSum 0 1 = 6 ∧ repeatUnionMatrix G ℤ 5 0 1 = 5 ∧
      (G.adjMatrix ℤ ^ 5 - truncSum) 0 1 = -1 ∧ pathMatrix G ℤ 5 0 1 = 0 := by
  intro G truncSum
  have hp0 : pathMatrix G ℤ 5 0 1 = 0 := pathGraph_six_pathMatrix_five_01
  have hadj5 : (G.adjMatrix ℤ ^ 5) 0 1 = 5 := by decide
  have hrep : repeatUnionMatrix G ℤ 5 0 1 = 5 := by
    have h := congrFun (congrFun (pathMatrix_eq_adjMatrix_pow_sub_repeatUnion G ℤ 5) 0) 1
    rw [← repeatUnionMatrix_def, hp0, Matrix.sub_apply, hadj5] at h
    omega
  have hinc := congrFun (congrFun (repeatUnionMatrix_eq_sum_powersetCard G ℤ 5) 0) 1
  rw [show 5 * (5 - 1) / 2 = 10 by decide] at hinc
  have hsplit : Finset.Icc 1 10 = Finset.Icc 1 5 ∪ Finset.Icc 6 10 := by decide
  rw [hsplit, Finset.sum_union (by decide : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 10)),
    Matrix.add_apply] at hinc
  let evenOdd : Finset (ℕ × ℕ) := {(0, 2), (0, 4), (2, 4), (1, 3), (1, 5), (3, 5)}
  have heo : evenOdd ⊆ repeatPairs 5 ∧ evenOdd.card = 6 := by decide
  have hemp : ∀ {S : Finset (ℕ × ℕ)}, S ⊆ repeatPairs 5 → S ≠ evenOdd → 6 ≤ S.card →
      repeatInterWalkFinset G 5 S 0 1 = ∅ := fun hS hne hcard ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
      hne (Finset.eq_of_subset_of_card_le
        (pathGraph_six_repeatInter_subset_evenOdd hS hw) (by omega))
  have htail_ge7 : ∀ m ∈ Finset.Icc 7 10,
      (∑ S ∈ (repeatPairs 5).powersetCard m, repeatInterMatrix G ℤ 5 S) 0 1 = 0 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    simp [repeatInterMatrix_apply, hemp hS.1 (by rintro rfl; omega) (by omega)]
  have htail_6 :
      (∑ S ∈ (repeatPairs 5).powersetCard 6, repeatInterMatrix G ℤ 5 S) 0 1 = 1 := by
    rw [Matrix.sum_apply]
    have heo_mem : evenOdd ∈ (repeatPairs 5).powersetCard 6 := Finset.mem_powersetCard.mpr heo
    rw [Finset.sum_eq_single evenOdd ?_ (fun h ↦ (h heo_mem).elim)]
    · rw [repeatInterMatrix_apply, pathGraph_six_repeatInter_evenOdd_card]; rfl
    · intro S hS hne
      rw [Finset.mem_powersetCard] at hS
      simp [repeatInterMatrix_apply, hemp hS.1 hne (by omega)]
  have htail :
      (∑ m ∈ Finset.Icc 6 10, (-1 : ℤ) ^ (m - 1) •
        ∑ S ∈ (repeatPairs 5).powersetCard m, repeatInterMatrix G ℤ 5 S) 0 1 = -1 := by
    have h610 : Finset.Icc 6 10 = insert 6 (Finset.Icc 7 10) := by decide
    rw [h610, Matrix.sum_apply, Finset.sum_insert (by decide), Matrix.smul_apply, smul_eq_mul,
      htail_6, Finset.sum_eq_zero]
    · norm_num
    · intro m hm
      rw [Matrix.smul_apply, smul_eq_mul, htail_ge7 m hm, mul_zero]
  change repeatUnionMatrix G ℤ 5 0 1 = truncSum 0 1 + _ at hinc
  rw [htail, hrep] at hinc
  have htrunc : truncSum 0 1 = 6 := by omega
  refine ⟨htrunc, hrep, ?_, hp0⟩
  rw [Matrix.sub_apply, hadj5, htrunc]
  norm_num

/-- Counterexample on `G = (⊤ : SimpleGraph (Fin 4))` (`N = 4`, `k = 3 ≤ N - 1`) showing that
omitting the trailing adjacency factor `* A` on the second right-hand term of the recursive
repeating-walk identity breaks equality at `(0, 0)`: `(P_3 + M(∪ W[3])) 0 0 = 6`, whereas
`(P_2 * A + M(∪ W[2])) 0 0 = 9`. -/
theorem erratum_recursive_missing_adj_counterexample :
    let G : SimpleGraph (Fin 4) := ⊤
    (pathMatrix G ℤ 3 + repeatUnionMatrix G ℤ 3) 0 0 = 6 ∧
      (pathMatrix G ℤ 2 * G.adjMatrix ℤ + repeatUnionMatrix G ℤ 2) 0 0 = 9 := by
  intro G
  have hadd : pathMatrix G ℤ 3 + repeatUnionMatrix G ℤ 3 = G.adjMatrix ℤ ^ 3 := by
    rw [pathMatrix_eq_adjMatrix_pow_sub_repeatUnion, ← repeatUnionMatrix_def, sub_add_cancel]
  have hrep2 : repeatUnionMatrix G ℤ 2 = 1 ⊙ (G.adjMatrix ℤ ^ 2) := by
    have h := pathMatrix_eq_adjMatrix_pow_sub_repeatUnion G ℤ 2
    rw [← repeatUnionMatrix_def, pathMatrix_two] at h
    exact sub_right_inj.mp h.symm
  exact ⟨by rw [hadd]; decide, by rw [pathMatrix_two, hrep2]; decide⟩

/-- Counterexample on `G = pathGraph 4` (`N = 4`, `k = 1 ≤ N - 1`) at `(0, 3)` showing that
summing over all length-`1` paths starting at `0` without the terminal adjacency guard `G.Adj m 3`
and start-vertex guard `0 ≠ 3` yields `1`, whereas `pathMatrix G ℕ 2 0 3 = 0`. -/
theorem erratum_paths_conditions_missing_guard_counterexample :
    let G := pathGraph 4
    pathMatrix G ℕ 2 0 3 = 0 ∧
      (∑ m : Fin 4, ∑ _ ∈ pathFinset G 1 0 m, (1 : ℕ)) = 1 := by
  intro G
  have hpm : pathMatrix G ℕ 2 0 3 = 0 := by
    apply pathMatrix_eq_nat_of_int_eq G; rw [pathMatrix_two]; decide
  have hsum : (∑ m : Fin 4, ∑ _ ∈ pathFinset G 1 0 m, (1 : ℕ)) = 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one, pathFinset_one]
    have hcard : ∀ m : Fin 4, (G.finsetWalkLength 1 0 m).card = G.adjMatrix ℕ 0 m := fun m ↦ by
      have h := congrFun (congrFun (walkSetMatrix_finsetWalkLength_eq_adjMatrix_pow G ℕ 1) 0) m
      simpa [walkSetMatrix_apply, pow_one] using h
    simp_rw [hcard]; decide
  exact ⟨hpm, hsum⟩

/-- Counterexample on `G = (⊤ : SimpleGraph (Fin 6))` (`N = 6`, `k = 4 ≤ N - 1`) showing that
substituting `P_3` (`12` at `(0, 1)`) for `P_4` (`24` at `(0, 1)`) and omitting
`- M(W_{(0,2)}[4] ∩ W_{(0,4)}[4])` (`25` at `(0, 0)`) in the inclusion-exclusion expansion of
`A^4` yields a sum disagreeing with `A^4` at `(0, 1)` (`92 ≠ 104`) and `(0, 0)` (`130 ≠ 105`). -/
theorem erratum_k4_walk_identity_counterexample :
    let G : SimpleGraph (Fin 6) := ⊤
    let literalRHS : Matrix (Fin 6) (Fin 6) ℤ :=
      pathMatrix G ℤ 3 +
        repeatWalkMatrix G ℤ 4 0 2 + repeatWalkMatrix G ℤ 4 0 3 + repeatWalkMatrix G ℤ 4 0 4 +
        repeatWalkMatrix G ℤ 4 1 3 + repeatWalkMatrix G ℤ 4 1 4 + repeatWalkMatrix G ℤ 4 2 4 -
        repeatInterMatrix G ℤ 4 {(0, 2), (1, 3)} - repeatInterMatrix G ℤ 4 {(0, 2), (1, 4)} -
        repeatInterMatrix G ℤ 4 {(0, 2), (2, 4)} - repeatInterMatrix G ℤ 4 {(0, 3), (1, 4)} -
        repeatInterMatrix G ℤ 4 {(0, 3), (2, 4)} - repeatInterMatrix G ℤ 4 {(0, 4), (1, 3)} -
        repeatInterMatrix G ℤ 4 {(0, 4), (2, 4)} - repeatInterMatrix G ℤ 4 {(1, 3), (2, 4)} +
        repeatInterMatrix G ℤ 4 {(0, 2), (1, 3), (2, 4)} +
        repeatInterMatrix G ℤ 4 {(0, 2), (1, 3), (0, 4)} +
        repeatInterMatrix G ℤ 4 {(0, 2), (0, 4), (2, 4)} +
        repeatInterMatrix G ℤ 4 {(0, 4), (1, 3), (2, 4)} -
        repeatInterMatrix G ℤ 4 {(0, 2), (0, 4), (1, 3), (2, 4)}
    pathMatrix G ℤ 3 0 1 = 12 ∧ pathMatrix G ℤ 4 0 1 = 24 ∧
      repeatInterMatrix G ℤ 4 {(0, 2), (0, 4)} 0 0 = 25 ∧
      literalRHS 0 1 = 92 ∧ (G.adjMatrix ℤ ^ 4) 0 1 = 104 ∧
      literalRHS 0 1 ≠ (G.adjMatrix ℤ ^ 4) 0 1 ∧
      literalRHS 0 0 = 130 ∧ (G.adjMatrix ℤ ^ 4) 0 0 = 105 ∧
      literalRHS 0 0 ≠ (G.adjMatrix ℤ ^ 4) 0 0 := by
  intro G literalRHS
  have hdiag2 : (1 : Matrix (Fin 6) (Fin 6) ℤ) ⊙ (G.adjMatrix ℤ ^ 2) = 5 • 1 := by decide
  have hdiag3 : (1 : Matrix (Fin 6) (Fin 6) ℤ) ⊙ (G.adjMatrix ℤ ^ 3) = 20 • 1 := by decide
  have hdiag4 : (1 : Matrix (Fin 6) (Fin 6) ℤ) ⊙ (G.adjMatrix ℤ ^ 4) = 105 • 1 := by decide
  have hp3_01 : pathMatrix G ℤ 3 0 1 = 12 := by
    rw [pathMatrix_three, hdiag2, hdiag3]; decide
  have hp4_01 : pathMatrix G ℤ 4 0 1 = 24 := by
    rw [pathMatrix_four_simplified, hdiag2, hdiag3, hdiag4]; decide
  have hinter_eq : repeatInterMatrix G ℤ 4 {(0, 2), (0, 4)} = (1 ⊙ (G.adjMatrix ℤ ^ 2)) ^ 2 :=
    (repeatInterMatrix_four_pairs_eq_diag_sq G ℤ).1
  have hinter_01 : repeatInterMatrix G ℤ 4 {(0, 2), (0, 4)} 0 1 = 0 := by
    rw [hinter_eq, hdiag2]; decide
  have hinter_00 : repeatInterMatrix G ℤ 4 {(0, 2), (0, 4)} 0 0 = 25 := by
    rw [hinter_eq, hdiag2]; decide
  have ha4_01 : (G.adjMatrix ℤ ^ 4) 0 1 = 104 := by decide
  have ha4_00 : (G.adjMatrix ℤ ^ 4) 0 0 = 105 := by decide
  have hrel : literalRHS =
      G.adjMatrix ℤ ^ 4 - pathMatrix G ℤ 4 + pathMatrix G ℤ 3 +
        repeatInterMatrix G ℤ 4 {(0, 2), (0, 4)} := by
    rw [adjMatrix_pow_four_eq_pathMatrix_four_add G ℤ]
    dsimp only [literalRHS]
    abel
  have hl_01 : literalRHS 0 1 = 92 := by
    rw [hrel]; simp only [Matrix.add_apply, Matrix.sub_apply, ha4_01, hp4_01, hp3_01, hinter_01]
    norm_num
  have hp3_00 : pathMatrix G ℤ 3 0 0 = 0 := pathMatrix_diag_eq_zero G ℤ (by decide) 0
  have hp4_00 : pathMatrix G ℤ 4 0 0 = 0 := pathMatrix_diag_eq_zero G ℤ (by decide) 0
  have hl_00 : literalRHS 0 0 = 130 := by
    rw [hrel]; simp only [Matrix.add_apply, Matrix.sub_apply, ha4_00, hp4_00, hp3_00, hinter_00]
    norm_num
  refine ⟨hp3_01, hp4_01, hinter_00, hl_01, ha4_01, ?_, hl_00, ha4_00, ?_⟩ <;> omega

/-- Counterexample on `G = pathGraph 3` (`N = 3`, `k = 2 ≤ N - 1`, vertex `1`) showing that the
single-visit matrix expression omitting the middle outgoing factor and terminating with
`outEdgeMatrix G ℤ 1` evaluates to `0` at `(0, 2)`, whereas
`singleVisitWalkMatrix G ℤ 2 1 0 2 = 1`. -/
theorem erratum_single_visit_formula_counterexample :
    let G := pathGraph 3
    let literal : Matrix (Fin 3) (Fin 3) ℤ :=
      outEdgeMatrix G ℤ 1 * avoidAdjMatrix G ℤ 1 ^ 1 +
        (∑ p ∈ Finset.Ico 1 2,
          avoidAdjMatrix G ℤ 1 ^ (p - 1) * inEdgeMatrix G ℤ 1 *
            avoidAdjMatrix G ℤ 1 ^ (2 - p)) +
        avoidAdjMatrix G ℤ 1 ^ 1 * outEdgeMatrix G ℤ 1
    literal 0 2 = 0 ∧ singleVisitWalkMatrix G ℤ 2 1 0 2 = 1 := by
  intro G literal
  have hmid : ∑ p ∈ Finset.Ico 1 2,
      avoidAdjMatrix G ℤ 1 ^ (p - 1) * inEdgeMatrix G ℤ 1 * avoidAdjMatrix G ℤ 1 ^ (2 - p) =
      0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [mul_assoc, inEdgeMatrix_mul_avoidAdjMatrix_pow_eq_zero G ℤ
      (by have := (Finset.mem_Ico.mp hp).2; omega), mul_zero]
  have hlast : avoidAdjMatrix G ℤ 1 ^ 1 * outEdgeMatrix G ℤ 1 = 0 :=
    avoidAdjMatrix_pow_mul_outEdgeMatrix_eq_zero G ℤ le_rfl 1
  have hlit : literal 0 2 = 0 := by
    dsimp only [literal]
    rw [hmid, add_zero, hlast, add_zero, pow_one, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ ↦ by simp [outEdgeMatrix_apply]
  have htrue : singleVisitWalkMatrix G ℤ 2 1 0 2 = 1 := by
    rw [singleVisitWalkMatrix_eq G ℤ (by decide) 1,
      show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
    simp only [Nat.sub_self, pow_zero, show (2 : ℕ) - 1 = 1 by decide, pow_one, one_mul, mul_one,
      Matrix.add_apply]
    have hfirst : (outEdgeMatrix G ℤ 1 * avoidAdjMatrix G ℤ 1) 0 2 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun z _ ↦ by simp [outEdgeMatrix_apply]
    have hthird : (avoidAdjMatrix G ℤ 1 * inEdgeMatrix G ℤ 1) 0 2 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun z _ ↦ by simp [inEdgeMatrix_apply]
    have hmid_val : (inEdgeMatrix G ℤ 1 * outEdgeMatrix G ℤ 1) 0 2 = 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      have ha01 : G.Adj 0 1 := by rw [pathGraph_adj]; decide
      have ha12 : G.Adj 1 2 := by rw [pathGraph_adj]; decide
      simp [inEdgeMatrix_apply, outEdgeMatrix_apply, ha01, ha12]
    rw [hfirst, hmid_val, hthird]; norm_num
  exact ⟨hlit, htrue⟩

/-- Counterexample on `G = pathGraph 3` (`N = 3`, `k = 2 ≤ N - 1`) showing that summing
`seqEdgeProd G ℤ f` over all sequences `f : Fin 3 → Fin 3` (without requiring `f` to be
injective) equals `A^2`, giving `1` at `(0, 0)` whereas `pathMatrix G ℤ 2 0 0 = 0`. -/
theorem erratum_unrestricted_seq_sum_counterexample :
    let G := pathGraph 3
    (∑ f : Fin 3 → Fin 3, seqEdgeProd G ℤ f) 0 0 = 1 ∧ pathMatrix G ℤ 2 0 0 = 0 := by
  intro G
  have h1 : (∑ f : Fin 3 → Fin 3, seqEdgeProd G ℤ f) 0 0 = 1 := by
    rw [← adjMatrix_pow_eq_sum_seqEdgeProd G ℤ (by decide)]; decide
  exact ⟨h1, pathMatrix_diag_eq_zero G ℤ (by decide) 0⟩

/-- Counterexample for `N = 3`, `k = 1 ≤ N - 1` showing that the mixed-base nested bounds
`0 ≤ i₀ ≤ N - k - 1` and `i₀ + 1 ≤ i₁ ≤ N` span `5` pairs (including out-of-range index `3`)
instead of `Nat.choose 3 (1 + 1) = 3` subsets. -/
theorem erratum_simplified_index_bounds_counterexample :
    ((Finset.Icc 0 (3 - 1 - 1)).sigma fun i₀ ↦ Finset.Icc (i₀ + 1) 3).card = 5 ∧
      Nat.choose 3 (1 + 1) = 3 ∧
      (⟨0, 3⟩ : Σ _ : ℕ, ℕ) ∈
        ((Finset.Icc 0 (3 - 1 - 1)).sigma fun i₀ ↦ Finset.Icc (i₀ + 1) 3) := by
  decide

/-- Counterexample on `G = (⊤ : SimpleGraph (Fin 4))` (`N = 4`, `k = 3 ≤ N - 1`) showing that
splitting out `j₂ = k` (and subsequently `j₁ = k`) in the ordered double sum of pairwise
repeating-walk intersections without enforcing `q₂ i₁ j₁ i₂ ≤ k` introduces spurious diagonal
terms (`i₂ = i₁` with `j₁ = j₂ = k`), so both expanded right-hand sides yield `(6, 4)` at
`((0, 0), (0, 1))` instead of `(0, 1)`. -/
theorem erratum_appendix_a_j2_guard_counterexample :
    let G : SimpleGraph (Fin 4) := ⊤
    let q2 : ℕ → ℕ → ℕ → ℕ := fun i₁ j₁ i₂ ↦ if i₂ = i₁ then j₁ + 2 else i₂ + 2
    let lhs : Matrix (Fin 4) (Fin 4) ℤ :=
      ∑ i₁ ∈ Finset.Icc 0 1, ∑ j₁ ∈ Finset.Icc (i₁ + 2) 3,
        ∑ i₂ ∈ Finset.Icc i₁ 1, ∑ j₂ ∈ Finset.Icc (q2 i₁ j₁ i₂) 3,
          repeatInterMatrix G ℤ 3 {(i₁, j₁), (i₂, j₂)}
    let rhsTerm2Lit : Matrix (Fin 4) (Fin 4) ℤ :=
      (∑ i₁ ∈ Finset.Icc 0 1, ∑ j₁ ∈ Finset.Icc (i₁ + 2) 3,
        ∑ i₂ ∈ Finset.Icc i₁ 1, ∑ j₂ ∈ Finset.Icc (q2 i₁ j₁ i₂) 2,
          repeatInterMatrix G ℤ 3 {(i₁, j₁), (i₂, j₂)}) +
      (∑ i₁ ∈ Finset.Icc 0 1, ∑ j₁ ∈ Finset.Icc (i₁ + 2) 3,
        ∑ i₂ ∈ Finset.Icc i₁ 1, repeatInterMatrix G ℤ 3 {(i₁, j₁), (i₂, 3)})
    let rhsFullLit : Matrix (Fin 4) (Fin 4) ℤ :=
      (∑ i₁ ∈ Finset.Icc 0 1, ∑ j₁ ∈ Finset.Icc (i₁ + 2) 2,
        ∑ i₂ ∈ Finset.Icc i₁ 1, ∑ j₂ ∈ Finset.Icc (q2 i₁ j₁ i₂) 2,
          repeatInterMatrix G ℤ 3 {(i₁, j₁), (i₂, j₂)}) +
      (∑ i₁ ∈ Finset.Icc 0 1, ∑ i₂ ∈ Finset.Icc i₁ 1,
        ∑ j₂ ∈ Finset.Icc (q2 i₁ 3 i₂) 2, repeatInterMatrix G ℤ 3 {(i₁, 3), (i₂, j₂)}) +
      (∑ i₁ ∈ Finset.Icc 0 1, ∑ j₁ ∈ Finset.Icc (i₁ + 2) 2,
        ∑ i₂ ∈ Finset.Icc i₁ 1, repeatInterMatrix G ℤ 3 {(i₁, j₁), (i₂, 3)}) +
      (∑ i₁ ∈ Finset.Icc 0 1, ∑ i₂ ∈ Finset.Icc i₁ 1,
        repeatInterMatrix G ℤ 3 {(i₁, 3), (i₂, 3)})
    lhs 0 0 = 0 ∧ lhs 0 1 = 1 ∧
      rhsTerm2Lit 0 0 = 6 ∧ rhsTerm2Lit 0 1 = 4 ∧ rhsTerm2Lit ≠ lhs ∧
      rhsFullLit 0 0 = 6 ∧ rhsFullLit 0 1 = 4 ∧ rhsFullLit ≠ lhs := by
  intro G q2 lhs rhsTerm2Lit rhsFullLit
  have hs01 : ∀ f : ℕ → Matrix (Fin 4) (Fin 4) ℤ, ∑ x ∈ Finset.Icc 0 1, f x = f 0 + f 1 := fun f ↦
    by rw [show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  have hs23 : ∀ f : ℕ → Matrix (Fin 4) (Fin 4) ℤ, ∑ x ∈ Finset.Icc 2 3, f x = f 2 + f 3 := fun f ↦
    by rw [show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  have hs_sing : ∀ (a : ℕ) (f : ℕ → Matrix (Fin 4) (Fin 4) ℤ),
      ∑ x ∈ Finset.Icc a a, f x = f a := fun a f ↦ by simp
  have hs_emp : ∀ {a b : ℕ} (f : ℕ → Matrix (Fin 4) (Fin 4) ℤ), b < a →
      ∑ x ∈ Finset.Icc a b, f x = 0 := fun f h ↦ by
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hm0203 : repeatInterMatrix G ℤ 3 {(0, 2), (0, 3)} = 0 := by
    ext u v; simp [repeatInterWalkFinset_three_02_03_eq_empty]
  have hm0313 : repeatInterMatrix G ℤ 3 {(0, 3), (1, 3)} = 0 := by
    ext u v; simp [repeatInterWalkFinset_three_03_13_eq_empty]
  have hm0213 : repeatInterMatrix G ℤ 3 {(0, 2), (1, 3)} = G.adjMatrix ℤ :=
    repeatInterMatrix_three_02_13_eq_adjMatrix G ℤ
  have hm0303 : repeatInterMatrix G ℤ 3 {(0, 3), (0, 3)} = 1 ⊙ (G.adjMatrix ℤ ^ 3) := by
    rw [Finset.pair_eq_singleton, repeatInterMatrix_singleton, closedWalkMatrix_eq_one_hadamard]
  have hm1313 : repeatInterMatrix G ℤ 3 {(1, 3), (1, 3)} =
      G.adjMatrix ℤ * (1 ⊙ (G.adjMatrix ℤ ^ 2)) := by
    rw [Finset.pair_eq_singleton, repeatInterMatrix_singleton,
      repeatWalkMatrix_eq G ℤ (by decide) (by decide)]
    simp
  have hlhs_eq : lhs = G.adjMatrix ℤ := by
    dsimp only [lhs]
    simp only [hs01, hs23, hs_sing, q2, ↓reduceIte, Nat.reduceEqDiff, hm0213, hm0313,
      hs_emp _ (by decide : 3 < 4), hs_emp _ (by decide : 3 < 5), zero_add, add_zero]
  have hr2_eq : rhsTerm2Lit =
      G.adjMatrix ℤ + 1 ⊙ (G.adjMatrix ℤ ^ 3) + G.adjMatrix ℤ * (1 ⊙ (G.adjMatrix ℤ ^ 2)) := by
    dsimp only [rhsTerm2Lit]
    simp only [hs01, hs23, hs_sing, q2, ↓reduceIte, Nat.reduceEqDiff, hm0203, hm0213, hm0303,
      hm0313, hm1313, hs_emp _ (by decide : 2 < 4), hs_emp _ (by decide : 2 < 3),
      hs_emp _ (by decide : 2 < 5), zero_add, add_zero]
  have hrF_eq : rhsFullLit =
      G.adjMatrix ℤ + 1 ⊙ (G.adjMatrix ℤ ^ 3) + G.adjMatrix ℤ * (1 ⊙ (G.adjMatrix ℤ ^ 2)) := by
    dsimp only [rhsFullLit]
    simp only [hs01, hs_sing, q2, ↓reduceIte, Nat.reduceEqDiff, hm0203, hm0213, hm0303, hm0313,
      hm1313, hs_emp _ (by decide : 2 < 3), hs_emp _ (by decide : 2 < 4),
      hs_emp _ (by decide : 2 < 5), zero_add, add_zero]
    rw [add_assoc]
  have hl00 : lhs 0 0 = 0 := by rw [hlhs_eq]; decide
  have hr200 : rhsTerm2Lit 0 0 = 6 := by rw [hr2_eq]; decide
  have hrF00 : rhsFullLit 0 0 = 6 := by rw [hrF_eq]; decide
  refine ⟨hl00, by rw [hlhs_eq]; decide, hr200, by rw [hr2_eq]; decide, ?_,
    hrF00, by rw [hrF_eq]; decide, ?_⟩ <;>
    · intro h; have h00 := congrFun (congrFun h 0) 0; omega

end Papers.arxiv_2209_08840
