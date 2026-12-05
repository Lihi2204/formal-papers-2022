module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07000.Defs

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Edge Sign Flip Analysis for $\varepsilon$-Agreement and $\varepsilon$-Lightness

This module formalizes Section 3.1 and the Appendix of Ali Shakiba,
"Online Correlation Clustering for Dynamic Complete Signed Graphs" (`arXiv:2211.07000`):

- Appendix Lemma `lem:case:n:to:p:delta`, Lemma `lem:case:n:to:p:eps:agreement`,
  Proposition `prop:eps:agreement:status:n:to:p:neigh`, and
  Proposition `prop:eps:agreement:status:n:to:p:rest` (negative-to-positive edge flips,
  including counterexamples for the omitted hypothesis $w \notin \{u, v\}$ in the literal
  non-neighbor clauses and their sharp repairs).
- Appendix Lemma `lem:case:p:to:n:delta`, Lemma `lem:case:p:to:n:eps:agreement`,
  Proposition `prop:eps:agreement:status:p:to:n:neigh`, and
  Proposition `prop:eps:agreement:status:p:to:n:rest` (positive-to-negative edge flips).
- Corollary `cor:agreecount:not:changing:non:neighbors` and Theorem `thm:lightness:edge:flip`
  (invariance of $\agreecnt$ and $\varepsilon$-lightness outside $S$, plus sharpness witnesses
  inside $S$).
- The induced-subgraph symmetric-difference identity used in the local update complexity proof,
  and counterexamples documenting the pseudocode discrepancies in Algorithms 3 and 6 and Table 1.

## Main results

- `lem_case_n_to_p_delta_1`, `lem_case_n_to_p_delta_2`, `lem_case_n_to_p_delta_3`,
  `lem_case_n_to_p_delta_4`, `disproof_lem_case_n_to_p_delta_part5`,
  `lem_case_n_to_p_delta_5_repaired`.
- `lem_case_n_to_p_eps_agreement_1`, `lem_case_n_to_p_eps_agreement_2`,
  `lem_case_n_to_p_eps_agreement_3a`, `lem_case_n_to_p_eps_agreement_3b`,
  `lem_case_n_to_p_eps_agreement_3c`, `disproof_lem_case_n_to_p_eps_agreement_part4`,
  `lem_case_n_to_p_eps_agreement_4_repaired`.
- `prop_eps_agreement_status_n_to_p_neigh_1a`, `prop_eps_agreement_status_n_to_p_neigh_1b`,
  `prop_eps_agreement_status_n_to_p_neigh_2a`, `prop_eps_agreement_status_n_to_p_neigh_2b`,
  `disproof_prop_eps_agreement_status_n_to_p_rest`,
  `prop_eps_agreement_status_n_to_p_rest_repaired`.
- `lem_case_p_to_n_delta_1`, `lem_case_p_to_n_delta_2`, `lem_case_p_to_n_delta_3`,
  `lem_case_p_to_n_delta_4`.
- `lem_case_p_to_n_eps_agreement_1`, `lem_case_p_to_n_eps_agreement_2`,
  `lem_case_p_to_n_eps_agreement_3a`, `lem_case_p_to_n_eps_agreement_3b`,
  `lem_case_p_to_n_eps_agreement_3c`, `lem_case_p_to_n_eps_agreement_4`.
- `prop_eps_agreement_status_p_to_n_neigh_1a`, `prop_eps_agreement_status_p_to_n_neigh_1b`,
  `prop_eps_agreement_status_p_to_n_neigh_2a`, `prop_eps_agreement_status_p_to_n_neigh_2b`,
  `prop_eps_agreement_status_p_to_n_rest`.
- `cor_agreecount_not_changing_non_neighbors`, `thm_lightness_edge_flip_light`,
  `thm_lightness_edge_flip_heavy`, `thm_lightness_edge_flip_part3_light_to_heavy`,
  `thm_lightness_edge_flip_part3_heavy_to_light`.
- `card_symmDiff_neighborFinset_eq`, `inter_neighborFinset_subset_affectedSet`.
- `disproof_alg3_line388_boundary`, `disproof_alg3_postflip_guard`,
  `disproof_alg6_missed_lemma2`.

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022), Sections 3.1.1–3.1.3 and Appendix.
-/

public section

namespace Papers.arxiv_2211_07000

section SymmDiffHelpers

variable {α : Type*} [DecidableEq α]

private theorem symmDiff_insert_left_of_notMem_right {s t : Finset α} {a : α}
    (has : a ∉ s) (hat : a ∉ t) :
    symmDiff (insert a s) t = insert a (symmDiff s t) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  by_cases hxa : x = a
  · subst hxa; simp [has, hat]
  · simp [hxa]

private theorem symmDiff_insert_left_of_mem_right {s t : Finset α} {a : α}
    (has : a ∉ s) (hat : a ∈ t) :
    symmDiff (insert a s) t = (symmDiff s t).erase a := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa; simp [has, hat]
  · simp [hxa]

private theorem symmDiff_insert_both_of_notMem {s t : Finset α} {a b : α}
    (hab : a ≠ b) (has : a ∉ s) (hat : a ∉ t) (hbs : b ∉ s) (hbt : b ∉ t) :
    symmDiff (insert a s) (insert b t) = insert a (insert b (symmDiff s t)) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  by_cases hxa : x = a
  · subst hxa; simp [hab, has, hat]
  · by_cases hxb : x = b
    · subst hxb; simp [Ne.symm hab, hbs, hbt]
    · simp [hxa, hxb]

private theorem symmDiff_erase_left_of_notMem_right {s t : Finset α} {a : α}
    (has : a ∈ s) (hat : a ∉ t) :
    symmDiff (s.erase a) t = (symmDiff s t).erase a := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa; simp [has, hat]
  · simp [hxa]

private theorem symmDiff_erase_left_of_mem_right {s t : Finset α} {a : α}
    (has : a ∈ s) (hat : a ∈ t) :
    symmDiff (s.erase a) t = insert a (symmDiff s t) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert]
  by_cases hxa : x = a
  · subst hxa; simp [has, hat]
  · simp [hxa]

private theorem card_symmDiff_add_two_mul_inter (s t : Finset α) :
    (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h1 : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
  have h2 : (t \ s).card + (s ∩ t).card = t.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter t s
  have hdisj : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    exact (Finset.mem_sdiff.mp hxs).2 (Finset.mem_sdiff.mp hxt).1
  have hsd : symmDiff s t = (s \ t) ∪ (t \ s) := rfl
  rw [hsd, Finset.card_union_of_disjoint hdisj]
  omega

end SymmDiffHelpers

section NegativeToPositive

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Appendix Lemma `lem:case:n:to:p:delta` (1): flipping `{u, v}` from `-` to `+` preserves
membership in $N(u)$. -/
public theorem lem_case_n_to_p_delta_1 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) (hw : w ∈ G.neighborFinset u) :
    w ∈ (flipEdge G u v).neighborFinset u := by
  rw [flipEdge_neighborFinset_left_of_not_adj G huv hnot]
  exact Finset.mem_insert_of_mem hw

/-- Appendix Lemma `lem:case:n:to:p:delta` (2): for $w \in N_{G^+}(u) \setminus N_{G^+}(v)$
with $w \neq v$, flipping `{u, v}` from `-` to `+` increases $|N(u) \Delta N(w)|$ by $1$. -/
public theorem lem_case_n_to_p_delta_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v) :
    (symmDiff ((flipEdge G u v).neighborFinset u) ((flipEdge G u v).neighborFinset w)).card =
      (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card + 1 := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hwv_not : ¬ G.Adj v w := by
    intro h; exact (Finset.mem_sdiff.mp hw).2 ((SimpleGraph.mem_neighborFinset G v w).mpr h)
  have hwu : w ≠ u := hwu_adj.ne.symm
  rw [flipEdge_neighborFinset_left_of_not_adj G huv hnot,
    flipEdge_neighborFinset_of_ne G hwu hwv]
  have hvu : v ∉ G.neighborFinset u := by simp [hnot]
  have hvw : v ∉ G.neighborFinset w := by
    rw [SimpleGraph.mem_neighborFinset]; exact fun h => hwv_not h.symm
  rw [symmDiff_insert_left_of_notMem_right hvu hvw, Finset.card_insert_of_notMem]
  simp [Finset.mem_symmDiff, hvu, hvw]

/-- Appendix Lemma `lem:case:n:to:p:delta` (3): for $w \in N_{G^+}(u) \cap N_{G^+}(v)$,
flipping `{u, v}` from `-` to `+` decreases $|N(u) \Delta N(w)|$ by $1$ (with pre-flip value
at least $1$). -/
public theorem lem_case_n_to_p_delta_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    (symmDiff ((flipEdge G u v).neighborFinset u) ((flipEdge G u v).neighborFinset w)).card =
      (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card - 1 := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
  have hwv_adj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).2
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hwv : w ≠ v := hwv_adj.ne.symm
  rw [flipEdge_neighborFinset_left_of_not_adj G huv hnot,
    flipEdge_neighborFinset_of_ne G hwu hwv]
  have hvu : v ∉ G.neighborFinset u := by simp [hnot]
  have hvw : v ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w v).mpr hwv_adj.symm
  rw [symmDiff_insert_left_of_mem_right hvu hvw, Finset.card_erase_of_mem]
  simp [Finset.mem_symmDiff, hvu, hvw]

public theorem lem_case_n_to_p_delta_3_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    1 ≤ (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card := by
  have hwv_adj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).2
  exact Finset.card_pos.mpr ⟨v, by
    rw [Finset.mem_symmDiff]
    exact Or.inr ⟨(SimpleGraph.mem_neighborFinset G w v).mpr hwv_adj.symm, by simp [hnot]⟩⟩

/-- Appendix Lemma `lem:case:n:to:p:delta` (4): flipping `{u, v}` from `-` to `+` increases
$|N(u) \Delta N(v)|$ by $2$. -/
public theorem lem_case_n_to_p_delta_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    (symmDiff ((flipEdge G u v).neighborFinset u) ((flipEdge G u v).neighborFinset v)).card =
      (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card + 2 := by
  rw [flipEdge_neighborFinset_left_of_not_adj G huv hnot,
    flipEdge_neighborFinset_right_of_not_adj G huv hnot]
  have hvu : v ∉ G.neighborFinset u := by simp [hnot]
  have hvv : v ∉ G.neighborFinset v := by simp
  have huu : u ∉ G.neighborFinset u := by simp
  have huv_mem : u ∉ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]; exact fun h => hnot h.symm
  rw [symmDiff_insert_both_of_notMem huv.symm hvu hvv huu huv_mem]
  have hmem_v : v ∉ insert u (symmDiff (G.neighborFinset u) (G.neighborFinset v)) := by
    simp [Finset.mem_symmDiff, huv.symm, hvu, hvv]
  have hmem_u : u ∉ symmDiff (G.neighborFinset u) (G.neighborFinset v) := by
    simp [Finset.mem_symmDiff, huu, huv_mem]
  rw [Finset.card_insert_of_notMem hmem_v, Finset.card_insert_of_notMem hmem_u]

private lemma adj_disjoint_uv_of_not_mem_affectedSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x : V} (hw : w ∉ affectedSet G u v) (hx : x ∈ G.neighborFinset w) :
    w ≠ u ∧ w ≠ v ∧ x ≠ u ∧ x ≠ v := by
  rw [mem_affectedSet] at hw
  push Not at hw
  obtain ⟨hnu, hnv, hwu, hwv⟩ := hw
  have hwx : G.Adj w x := (SimpleGraph.mem_neighborFinset G w x).mp hx
  exact ⟨hwu, hwv, fun h => hnu (h ▸ hwx.symm), fun h => hnv (h ▸ hwx.symm)⟩

/-- Repaired Appendix Lemma `lem:case:n:to:p:delta` (5): under the sharp non-endpoint
condition $w \notin N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$, every $x \in N_{G^+}(w)$
satisfies $|N_{H^+}(x) \Delta N_{H^+}(w)| = |N_{G^+}(x) \Delta N_{G^+}(w)|$. -/
public theorem lem_case_n_to_p_delta_5_repaired (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x : V} (hw : w ∉ affectedSet G u v) (hx : x ∈ G.neighborFinset w) :
    (symmDiff ((flipEdge G u v).neighborFinset x) ((flipEdge G u v).neighborFinset w)).card =
      (symmDiff (G.neighborFinset x) (G.neighborFinset w)).card := by
  obtain ⟨hwu, hwv, hxu, hxv⟩ := adj_disjoint_uv_of_not_mem_affectedSet G hw hx
  rw [flipEdge_neighborFinset_of_ne G hxu hxv, flipEdge_neighborFinset_of_ne G hwu hwv]

/-- Symmetry in `u` and `v` for `lem:case:n:to:p:delta` (1)–(3): exchanging `u` and `v`
yields the identical statements for `v`. -/
public theorem lem_case_n_to_p_delta_1_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v) (hw : w ∈ G.neighborFinset v) :
    w ∈ (flipEdge G u v).neighborFinset v := by
  have h := lem_case_n_to_p_delta_1 G huv.symm (fun h => hnot h.symm) hw
  simpa [SimpleGraph.mem_neighborFinset, flipEdge_symm] using h

public theorem lem_case_n_to_p_delta_2_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset v \ G.neighborFinset u) (hwu : w ≠ u) :
    (symmDiff ((flipEdge G u v).neighborFinset v) ((flipEdge G u v).neighborFinset w)).card =
      (symmDiff (G.neighborFinset v) (G.neighborFinset w)).card + 1 := by
  have h := lem_case_n_to_p_delta_2 G huv.symm (fun h => hnot h.symm) hw hwu
  have heq : ∀ a : V, (flipEdge G u v).neighborFinset a = (flipEdge G v u).neighborFinset a := by
    intro a; ext b; simp [SimpleGraph.mem_neighborFinset, flipEdge_symm]
  rw [heq v, heq w]
  exact h

public theorem lem_case_n_to_p_delta_3_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset v ∩ G.neighborFinset u) :
    (symmDiff ((flipEdge G u v).neighborFinset v) ((flipEdge G u v).neighborFinset w)).card =
      (symmDiff (G.neighborFinset v) (G.neighborFinset w)).card - 1 := by
  have h := lem_case_n_to_p_delta_3 G huv.symm (fun h => hnot h.symm) hw
  have heq : ∀ a : V, (flipEdge G u v).neighborFinset a = (flipEdge G v u).neighborFinset a := by
    intro a; ext b; simp [SimpleGraph.mem_neighborFinset, flipEdge_symm]
  rw [heq v, heq w]
  exact h

/-- Lemma `lem:case:n:to:p:eps:agreement` (1): if $w \in N_{G^+}(u) \cap N_{G^+}(v)$, then
flipping `{u, v}` from `-` to `+` strictly decreases (hence does not increase)
$\textsc{NonAgreement}(u, w)$. -/
public theorem lem_case_n_to_p_eps_agreement_1_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    nonAgreement (flipEdge G u v) u w < nonAgreement G u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
  have hwv_adj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).2
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hwv : w ≠ v := hwv_adj.ne.symm
  have hdelta := lem_case_n_to_p_delta_3 G huv hnot hw
  have hpos_delta := lem_case_n_to_p_delta_3_pos G hnot hw
  have hdu := flipEdge_degree_left_of_not_adj G huv hnot
  have hdw := flipEdge_degree_of_ne G hwu hwv
  have hd_pos : (0 : ℝ) < ((max (G.degree u) (G.degree w) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (max_degree_pos_of_adj G hwu_adj)
  have hd_le : ((max (G.degree u) (G.degree w) : ℕ) : ℝ) ≤
      ((max (G.degree u + 1) (G.degree w) : ℕ) : ℝ) := by
    exact_mod_cast max_le_max_right _ (Nat.le_succ _)
  rw [nonAgreement_eq, nonAgreement_eq, hdelta, hdu, hdw]
  have hnum_lt : (((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card - 1 : ℕ) : ℝ) <
      ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) := by
    rw [Nat.cast_sub hpos_delta]
    simp
  have hnum_nonneg :
      (0 : ℝ) ≤ (((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card - 1 : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  calc
    (((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card - 1 : ℕ) : ℝ) /
        ((max (G.degree u + 1) (G.degree w) : ℕ) : ℝ)
      ≤ (((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card - 1 : ℕ) : ℝ) /
          ((max (G.degree u) (G.degree w) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hnum_nonneg hd_pos hd_le
    _ < ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) /
          ((max (G.degree u) (G.degree w) : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hnum_lt hd_pos

/-- Lemma `lem:case:n:to:p:eps:agreement` (1), stated with `≥` as in the source paper. -/
public theorem lem_case_n_to_p_eps_agreement_1 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    nonAgreement G u w ≥ nonAgreement (flipEdge G u v) u w :=
  le_of_lt (lem_case_n_to_p_eps_agreement_1_lt G huv hnot hw)

/-- Lemma `lem:case:n:to:p:eps:agreement` (2): if $w \in N_{G^+}(u) \setminus N_{G^+}(v)$,
$|N_{G^+}(u)| < |N_{G^+}(w)|$, and $w \neq v$, then flipping `{u, v}` from `-` to `+`
strictly increases $\textsc{NonAgreement}(u, w)$. -/
public theorem lem_case_n_to_p_eps_agreement_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree u < G.degree w)
    (hwv : w ≠ v) :
    nonAgreement G u w < nonAgreement (flipEdge G u v) u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hdelta := lem_case_n_to_p_delta_2 G huv hnot hw hwv
  have hdu := flipEdge_degree_left_of_not_adj G huv hnot
  have hdw := flipEdge_degree_of_ne G hwu hwv
  have hmax1 : max (G.degree u) (G.degree w) = G.degree w := max_eq_right (le_of_lt hdeg)
  have hmax2 : max (G.degree u + 1) (G.degree w) = G.degree w := max_eq_right hdeg
  have hdw_pos : (0 : ℝ) < (G.degree w : ℝ) := by
    have := max_degree_pos_of_adj G hwu_adj
    rw [hmax1] at this
    exact Nat.cast_pos.mpr this
  rw [nonAgreement_eq, nonAgreement_eq, hdelta, hdu, hdw, hmax1, hmax2]
  apply div_lt_div_of_pos_right _ hdw_pos
  push_cast
  linarith

/-- Helper identity for Lemma `lem:case:n:to:p:eps:agreement` (3). -/
private theorem lem_case_n_to_p_eps_agreement_3_diff (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w ≤ G.degree u)
    (hwv : w ≠ v) :
    nonAgreement (flipEdge G u v) u w - nonAgreement G u w =
      ((G.degree u : ℝ) - ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ)) /
        ((G.degree u : ℝ) * ((G.degree u : ℝ) + 1)) := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hdelta := lem_case_n_to_p_delta_2 G huv hnot hw hwv
  have hdu := flipEdge_degree_left_of_not_adj G huv hnot
  have hdw := flipEdge_degree_of_ne G hwu hwv
  have hmax1 : max (G.degree u) (G.degree w) = G.degree u := max_eq_left hdeg
  have hmax2 : max (G.degree u + 1) (G.degree w) = G.degree u + 1 :=
    max_eq_left (le_trans hdeg (Nat.le_succ _))
  have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := by
    have := max_degree_pos_of_adj G hwu_adj
    rw [hmax1] at this
    exact Nat.cast_pos.mpr this
  have hdu_ne : (G.degree u : ℝ) ≠ 0 := ne_of_gt hdu_pos
  have hdu1_ne : (G.degree u : ℝ) + 1 ≠ 0 := by linarith
  rw [nonAgreement_eq, nonAgreement_eq, hdelta, hdu, hdw, hmax1, hmax2]
  push_cast
  field_simp [hdu_ne, hdu1_ne]
  ring

/-- Lemma `lem:case:n:to:p:eps:agreement` (3-a). -/
public theorem lem_case_n_to_p_eps_agreement_3a (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w ≤ G.degree u)
    (hwv : w ≠ v)
    (hthresh : (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card < G.degree u) :
    nonAgreement G u w < nonAgreement (flipEdge G u v) u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := by
    have := max_degree_pos_of_adj G hwu_adj
    rw [max_eq_left hdeg] at this
    exact Nat.cast_pos.mpr this
  have hdiff := lem_case_n_to_p_eps_agreement_3_diff G huv hnot hw hdeg hwv
  have hnum : (0 : ℝ) <
      (G.degree u : ℝ) - ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) := by
    have : ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) < (G.degree u : ℝ) :=
      Nat.cast_lt.mpr hthresh
    linarith
  have hden : (0 : ℝ) < (G.degree u : ℝ) * ((G.degree u : ℝ) + 1) := by nlinarith
  have hpos : 0 < nonAgreement (flipEdge G u v) u w - nonAgreement G u w := by
    rw [hdiff]; exact div_pos hnum hden
  linarith

/-- Lemma `lem:case:n:to:p:eps:agreement` (3-b). -/
public theorem lem_case_n_to_p_eps_agreement_3b (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w ≤ G.degree u)
    (hwv : w ≠ v)
    (hthresh : (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card = G.degree u) :
    nonAgreement G u w = nonAgreement (flipEdge G u v) u w := by
  have hdiff := lem_case_n_to_p_eps_agreement_3_diff G huv hnot hw hdeg hwv
  have hzero : nonAgreement (flipEdge G u v) u w - nonAgreement G u w = 0 := by
    rw [hdiff, hthresh]; simp
  linarith

/-- Lemma `lem:case:n:to:p:eps:agreement` (3-c). -/
public theorem lem_case_n_to_p_eps_agreement_3c (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w ≤ G.degree u)
    (hwv : w ≠ v)
    (hthresh : G.degree u < (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card) :
    nonAgreement G u w > nonAgreement (flipEdge G u v) u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hdu_pos : (0 : ℝ) < (G.degree u : ℝ) := by
    have := max_degree_pos_of_adj G hwu_adj
    rw [max_eq_left hdeg] at this
    exact Nat.cast_pos.mpr this
  have hdiff := lem_case_n_to_p_eps_agreement_3_diff G huv hnot hw hdeg hwv
  have hnum : (G.degree u : ℝ) -
      ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) < 0 := by
    have : (G.degree u : ℝ) < ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) :=
      Nat.cast_lt.mpr hthresh
    linarith
  have hden : (0 : ℝ) < (G.degree u : ℝ) * ((G.degree u : ℝ) + 1) := by nlinarith
  have hneg : nonAgreement (flipEdge G u v) u w - nonAgreement G u w < 0 := by
    rw [hdiff]; exact div_neg_of_neg_of_pos hnum hden
  linarith

/-- Repaired Lemma `lem:case:n:to:p:eps:agreement` (4): under $w \notin S$,
$\textsc{NonAgreement}_{G^+}(x, w) = \textsc{NonAgreement}_{H^+}(x, w)$ for all
$x \in N_{G^+}(w)$. -/
public theorem lem_case_n_to_p_eps_agreement_4_repaired (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x : V} (hw : w ∉ affectedSet G u v) (hx : x ∈ G.neighborFinset w) :
    nonAgreement G x w = nonAgreement (flipEdge G u v) x w := by
  obtain ⟨hwu, hwv, hxu, hxv⟩ := adj_disjoint_uv_of_not_mem_affectedSet G hw hx
  rw [nonAgreement_eq, nonAgreement_eq,
    flipEdge_neighborFinset_of_ne G hxu hxv, flipEdge_neighborFinset_of_ne G hwu hwv,
    flipEdge_degree_of_ne G hxu hxv, flipEdge_degree_of_ne G hwu hwv]

/-- Proposition `prop:eps:agreement:status:n:to:p:neigh` (1-a). -/
public theorem prop_eps_agreement_status_n_to_p_neigh_1a (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hagree : IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    IsEpsAgreement (flipEdge G u v) ε u w := by
  rw [isEpsAgreement_iff]
  refine ⟨?_, lt_of_le_of_lt (lem_case_n_to_p_eps_agreement_1 G huv hnot hw)
    (isEpsAgreement_nonAgreement hagree)⟩
  rw [← SimpleGraph.mem_neighborFinset]
  exact lem_case_n_to_p_delta_1 G huv hnot (Finset.mem_inter.mp hw).1

/-- Proposition `prop:eps:agreement:status:n:to:p:neigh` (1-b). -/
public theorem prop_eps_agreement_status_n_to_p_neigh_1b (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hagree : IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v)
    (hdeg : G.degree w ≤ G.degree u)
    (hthresh : G.degree u ≤ (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card) :
    IsEpsAgreement (flipEdge G u v) ε u w := by
  rw [isEpsAgreement_iff]
  refine ⟨?_, ?_⟩
  · rw [← SimpleGraph.mem_neighborFinset]
    exact lem_case_n_to_p_delta_1 G huv hnot (Finset.mem_sdiff.mp hw).1
  · rcases lt_or_eq_of_le hthresh with hlt | heq
    · exact lt_trans (lem_case_n_to_p_eps_agreement_3c G huv hnot hw hdeg hwv hlt)
        (isEpsAgreement_nonAgreement hagree)
    · rw [← lem_case_n_to_p_eps_agreement_3b G huv hnot hw hdeg hwv heq.symm]
      exact isEpsAgreement_nonAgreement hagree

/-- Proposition `prop:eps:agreement:status:n:to:p:neigh` (2-a). -/
public theorem prop_eps_agreement_status_n_to_p_neigh_2a (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hnagree : ¬ IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v)
    (hdeg : G.degree u < G.degree w) :
    ¬ IsEpsAgreement (flipEdge G u v) ε u w := by
  intro h
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hge : ε ≤ nonAgreement G u w := by
    by_contra hlt
    exact hnagree ((isEpsAgreement_iff G ε u w).mpr ⟨hwu_adj, not_le.mp hlt⟩)
  have hlt := lem_case_n_to_p_eps_agreement_2 G huv hnot hw hdeg hwv
  linarith [isEpsAgreement_nonAgreement h]

/-- Proposition `prop:eps:agreement:status:n:to:p:neigh` (2-b). -/
public theorem prop_eps_agreement_status_n_to_p_neigh_2b (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hnagree : ¬ IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v)
    (hdeg : G.degree w ≤ G.degree u)
    (hthresh : (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card < G.degree u) :
    ¬ IsEpsAgreement (flipEdge G u v) ε u w := by
  intro h
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hge : ε ≤ nonAgreement G u w := by
    by_contra hlt
    exact hnagree ((isEpsAgreement_iff G ε u w).mpr ⟨hwu_adj, not_le.mp hlt⟩)
  have hlt := lem_case_n_to_p_eps_agreement_3a G huv hnot hw hdeg hwv hthresh
  linarith [isEpsAgreement_nonAgreement h]

/-- Repaired Proposition `prop:eps:agreement:status:n:to:p:rest`: for $w \notin S$ and
$x \in N_{G^+}(w)$, $\varepsilon$-agreement between $x$ and $w$ is identical in $G^+$ and $H^+$. -/
public theorem prop_eps_agreement_status_n_to_p_rest_repaired (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} {u v w x : V}
    (hw : w ∉ affectedSet G u v) (hx : x ∈ G.neighborFinset w) :
    IsEpsAgreement G ε x w ↔ IsEpsAgreement (flipEdge G u v) ε x w := by
  obtain ⟨hwu, hwv, hxu, hxv⟩ := adj_disjoint_uv_of_not_mem_affectedSet G hw hx
  have hne : s(x, w) ≠ s(u, v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxu rfl
    · exact hxv rfl
  have hna := lem_case_n_to_p_eps_agreement_4_repaired G hw hx
  rw [isEpsAgreement_iff, isEpsAgreement_iff, flipEdge_adj_of_ne G hne, hna]

end NegativeToPositive

section PositiveToNegative

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Appendix Lemma `lem:case:p:to:n:delta` (1): if $w \in N_{G^+}(u)$ and $w \neq v$, then
$w \in N_{H^+}(u)$ after flipping `{u, v}` from `+` to `-`. -/
public theorem lem_case_p_to_n_delta_1 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v) (hw : w ∈ G.neighborFinset u) (hwv : w ≠ v) :
    w ∈ (flipEdge G u v).neighborFinset u := by
  rw [flipEdge_neighborFinset_left_of_adj G hadj]
  exact Finset.mem_erase.mpr ⟨hwv, hw⟩

/-- Appendix Lemma `lem:case:p:to:n:delta` (2): if $w \in N_{G^+}(u) \setminus N_{G^+}(v)$
and $w \neq v$, then $|N_{G^+}(u) \Delta N_{G^+}(w)| = |N_{H^+}(u) \Delta N_{H^+}(w)| + 1$. -/
public theorem lem_case_p_to_n_delta_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card =
      (symmDiff ((flipEdge G u v).neighborFinset u) ((flipEdge G u v).neighborFinset w)).card +
        1 := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hwv_not : ¬ G.Adj v w := by
    intro h; exact (Finset.mem_sdiff.mp hw).2 ((SimpleGraph.mem_neighborFinset G v w).mpr h)
  have hwu : w ≠ u := hwu_adj.ne.symm
  rw [flipEdge_neighborFinset_left_of_adj G hadj, flipEdge_neighborFinset_of_ne G hwu hwv]
  have hvu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr hadj
  have hvw : v ∉ G.neighborFinset w := by
    rw [SimpleGraph.mem_neighborFinset]; exact fun h => hwv_not h.symm
  rw [symmDiff_erase_left_of_notMem_right hvu hvw]
  have hv_mem : v ∈ symmDiff (G.neighborFinset u) (G.neighborFinset w) := by
    rw [Finset.mem_symmDiff]; exact Or.inl ⟨hvu, hvw⟩
  exact (Finset.card_erase_add_one hv_mem).symm

/-- Appendix Lemma `lem:case:p:to:n:delta` (3): if $w \in N_{G^+}(u) \cap N_{G^+}(v)$, then
$|N_{H^+}(u) \Delta N_{H^+}(w)| = |N_{G^+}(u) \Delta N_{G^+}(w)| + 1$. -/
public theorem lem_case_p_to_n_delta_3_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    (symmDiff ((flipEdge G u v).neighborFinset u) ((flipEdge G u v).neighborFinset w)).card =
      (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card + 1 := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
  have hwv_adj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).2
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hwv : w ≠ v := hwv_adj.ne.symm
  rw [flipEdge_neighborFinset_left_of_adj G hadj, flipEdge_neighborFinset_of_ne G hwu hwv]
  have hvu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr hadj
  have hvw : v ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w v).mpr hwv_adj.symm
  rw [symmDiff_erase_left_of_mem_right hvu hvw, Finset.card_insert_of_notMem]
  simp [Finset.mem_symmDiff, hvu, hvw]

/-- Appendix Lemma `lem:case:p:to:n:delta` (3), stated in the paper's exact subtraction form. -/
public theorem lem_case_p_to_n_delta_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card =
      (symmDiff ((flipEdge G u v).neighborFinset u) ((flipEdge G u v).neighborFinset w)).card -
        1 := by
  rw [lem_case_p_to_n_delta_3_succ G hadj hw]
  omega

/-- Helper: when `{u, v}` is an edge of $G^+$, $w \notin N_{G^+}(u) \cup N_{G^+}(v)$ already
implies $w \notin S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$. -/
public theorem not_mem_affectedSet_of_adj_of_not_mem_union (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (hadj : G.Adj u v)
    (hw : w ∉ G.neighborFinset u ∪ G.neighborFinset v) :
    w ∉ affectedSet G u v := by
  rw [Finset.mem_union] at hw
  push Not at hw
  rw [mem_affectedSet]
  push Not
  refine ⟨by simpa [SimpleGraph.mem_neighborFinset] using hw.1,
    by simpa [SimpleGraph.mem_neighborFinset] using hw.2, ?_, ?_⟩
  · rintro rfl; exact hw.2 ((SimpleGraph.mem_neighborFinset G v w).mpr hadj.symm)
  · rintro rfl; exact hw.1 ((SimpleGraph.mem_neighborFinset G u w).mpr hadj)

/-- Appendix Lemma `lem:case:p:to:n:delta` (4): faithful as stated in the source paper, since
$G^+.\mathrm{Adj}\ u\ v$ automatically excludes $u, v$ from $V \setminus (N(u) \cup N(v))$. -/
public theorem lem_case_p_to_n_delta_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x : V} (hadj : G.Adj u v)
    (hw : w ∉ G.neighborFinset u ∪ G.neighborFinset v) (hx : x ∈ G.neighborFinset w) :
    (symmDiff ((flipEdge G u v).neighborFinset x) ((flipEdge G u v).neighborFinset w)).card =
      (symmDiff (G.neighborFinset x) (G.neighborFinset w)).card :=
  lem_case_n_to_p_delta_5_repaired G
    (not_mem_affectedSet_of_adj_of_not_mem_union G hadj hw) hx

/-- Symmetry in `u` and `v` for `lem:case:p:to:n:delta` (1)–(3). -/
public theorem lem_case_p_to_n_delta_1_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v) (hw : w ∈ G.neighborFinset v) (hwu : w ≠ u) :
    w ∈ (flipEdge G u v).neighborFinset v := by
  have h := lem_case_p_to_n_delta_1 G hadj.symm hw hwu
  simpa [SimpleGraph.mem_neighborFinset, flipEdge_symm] using h

public theorem lem_case_p_to_n_delta_2_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset v \ G.neighborFinset u) (hwu : w ≠ u) :
    (symmDiff (G.neighborFinset v) (G.neighborFinset w)).card =
      (symmDiff ((flipEdge G u v).neighborFinset v) ((flipEdge G u v).neighborFinset w)).card +
        1 := by
  have h := lem_case_p_to_n_delta_2 G hadj.symm hw hwu
  have heq : ∀ a : V, (flipEdge G u v).neighborFinset a = (flipEdge G v u).neighborFinset a := by
    intro a; ext b; simp [SimpleGraph.mem_neighborFinset, flipEdge_symm]
  rw [heq v, heq w]
  exact h

public theorem lem_case_p_to_n_delta_3_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset v ∩ G.neighborFinset u) :
    (symmDiff (G.neighborFinset v) (G.neighborFinset w)).card =
      (symmDiff ((flipEdge G u v).neighborFinset v) ((flipEdge G u v).neighborFinset w)).card -
        1 := by
  have h := lem_case_p_to_n_delta_3 G hadj.symm hw
  have heq : ∀ a : V, (flipEdge G u v).neighborFinset a = (flipEdge G v u).neighborFinset a := by
    intro a; ext b; simp [SimpleGraph.mem_neighborFinset, flipEdge_symm]
  rw [heq v, heq w]
  exact h

/-- Lemma `lem:case:p:to:n:eps:agreement` (1): if $w \in N_{G^+}(u) \cap N_{G^+}(v)$, then
flipping `{u, v}` from `+` to `-` strictly increases $\textsc{NonAgreement}(u, w)$. -/
public theorem lem_case_p_to_n_eps_agreement_1 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    nonAgreement (flipEdge G u v) u w > nonAgreement G u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
  have hwv_adj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).2
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hwv : w ≠ v := hwv_adj.ne.symm
  have hdelta := lem_case_p_to_n_delta_3_succ G hadj hw
  have hdu := flipEdge_degree_left_of_adj G hadj
  have hdw := flipEdge_degree_of_ne G hwu hwv
  have hdw_pos : 0 < G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G w u).mpr hwu_adj.symm⟩
  have hd_pos' : (0 : ℝ) < ((max (G.degree u - 1) (G.degree w) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hdw_pos (le_max_right _ _))
  have hd_le : ((max (G.degree u - 1) (G.degree w) : ℕ) : ℝ) ≤
      ((max (G.degree u) (G.degree w) : ℕ) : ℝ) := by
    exact_mod_cast max_le_max_right _ (Nat.sub_le _ _)
  rw [nonAgreement_eq, nonAgreement_eq, hdelta, hdu, hdw]
  calc
    ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) /
        ((max (G.degree u) (G.degree w) : ℕ) : ℝ)
      ≤ ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) /
          ((max (G.degree u - 1) (G.degree w) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_pos' hd_le
    _ < (((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card + 1 : ℕ) : ℝ) /
          ((max (G.degree u - 1) (G.degree w) : ℕ) : ℝ) := by
        apply div_lt_div_of_pos_right _ hd_pos'
        push_cast
        linarith

/-- Lemma `lem:case:p:to:n:eps:agreement` (2): if $w \in N_{G^+}(u) \setminus N_{G^+}(v)$,
$|N_{G^+}(u)| \le |N_{G^+}(w)|$, and $w \neq v$, then flipping `{u, v}` from `+` to `-`
strictly decreases $\textsc{NonAgreement}(u, w)$. -/
public theorem lem_case_p_to_n_eps_agreement_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree u ≤ G.degree w)
    (hwv : w ≠ v) :
    nonAgreement (flipEdge G u v) u w < nonAgreement G u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hdelta := lem_case_p_to_n_delta_2 G hadj hw hwv
  have hdu := flipEdge_degree_left_of_adj G hadj
  have hdw := flipEdge_degree_of_ne G hwu hwv
  have hmax1 : max (G.degree u) (G.degree w) = G.degree w := max_eq_right hdeg
  have hmax2 : max (G.degree u - 1) (G.degree w) = G.degree w :=
    max_eq_right (le_trans (Nat.sub_le _ _) hdeg)
  have hdw_pos : (0 : ℝ) < (G.degree w : ℝ) := by
    have := max_degree_pos_of_adj G hwu_adj
    rw [hmax1] at this
    exact Nat.cast_pos.mpr this
  rw [nonAgreement_eq, nonAgreement_eq, hdu, hdw, hmax1, hmax2, hdelta]
  apply div_lt_div_of_pos_right _ hdw_pos
  push_cast
  linarith

/-- Helper identity for Lemma `lem:case:p:to:n:eps:agreement` (3). -/
private theorem lem_case_p_to_n_eps_agreement_3_diff (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w < G.degree u)
    (hwv : w ≠ v) :
    nonAgreement G u w - nonAgreement (flipEdge G u v) u w =
      ((G.degree u : ℝ) - ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ)) /
        ((G.degree u : ℝ) * ((G.degree u : ℝ) - 1)) := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hwu : w ≠ u := hwu_adj.ne.symm
  have hdelta := lem_case_p_to_n_delta_2 G hadj hw hwv
  have hdu := flipEdge_degree_left_of_adj G hadj
  have hdw := flipEdge_degree_of_ne G hwu hwv
  have hdw_pos : 1 ≤ G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G w u).mpr hwu_adj.symm⟩
  have hdu_ge2 : 2 ≤ G.degree u := by omega
  have hmax1 : max (G.degree u) (G.degree w) = G.degree u := max_eq_left (le_of_lt hdeg)
  have hmax2 : max (G.degree u - 1) (G.degree w) = G.degree u - 1 :=
    max_eq_left (by omega)
  have hdu_ge2_r : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu_ge2
  have hdu_ne : (G.degree u : ℝ) ≠ 0 := by linarith
  have hdu1_ne : (G.degree u : ℝ) - 1 ≠ 0 := by linarith
  have hcast_sub : ((G.degree u - 1 : ℕ) : ℝ) = (G.degree u : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ G.degree u)]; simp
  rw [nonAgreement_eq, nonAgreement_eq, hdu, hdw, hmax1, hmax2, hcast_sub, hdelta]
  push_cast
  field_simp [hdu_ne, hdu1_ne]
  ring

/-- Lemma `lem:case:p:to:n:eps:agreement` (3-a). -/
public theorem lem_case_p_to_n_eps_agreement_3a (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w < G.degree u)
    (hwv : w ≠ v)
    (hthresh : (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card < G.degree u) :
    nonAgreement G u w > nonAgreement (flipEdge G u v) u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hdw_pos : 1 ≤ G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G w u).mpr hwu_adj.symm⟩
  have hdu_ge2 : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.degree u)
  have hdiff := lem_case_p_to_n_eps_agreement_3_diff G hadj hw hdeg hwv
  have hnum : (0 : ℝ) <
      (G.degree u : ℝ) - ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) := by
    have : ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) < (G.degree u : ℝ) :=
      Nat.cast_lt.mpr hthresh
    linarith
  have hden : (0 : ℝ) < (G.degree u : ℝ) * ((G.degree u : ℝ) - 1) := by nlinarith
  have hpos : 0 < nonAgreement G u w - nonAgreement (flipEdge G u v) u w := by
    rw [hdiff]; exact div_pos hnum hden
  linarith

/-- Lemma `lem:case:p:to:n:eps:agreement` (3-b). -/
public theorem lem_case_p_to_n_eps_agreement_3b (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w < G.degree u)
    (hwv : w ≠ v)
    (hthresh : (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card = G.degree u) :
    nonAgreement G u w = nonAgreement (flipEdge G u v) u w := by
  have hdiff := lem_case_p_to_n_eps_agreement_3_diff G hadj hw hdeg hwv
  have hzero : nonAgreement G u w - nonAgreement (flipEdge G u v) u w = 0 := by
    rw [hdiff, hthresh]; simp
  linarith

/-- Lemma `lem:case:p:to:n:eps:agreement` (3-c). -/
public theorem lem_case_p_to_n_eps_agreement_3c (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hadj : G.Adj u v)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hdeg : G.degree w < G.degree u)
    (hwv : w ≠ v)
    (hthresh : G.degree u < (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card) :
    nonAgreement G u w < nonAgreement (flipEdge G u v) u w := by
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hdw_pos : 1 ≤ G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset G w u).mpr hwu_adj.symm⟩
  have hdu_ge2 : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast (by omega : 2 ≤ G.degree u)
  have hdiff := lem_case_p_to_n_eps_agreement_3_diff G hadj hw hdeg hwv
  have hnum : (G.degree u : ℝ) -
      ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) < 0 := by
    have : (G.degree u : ℝ) < ((symmDiff (G.neighborFinset u) (G.neighborFinset w)).card : ℝ) :=
      Nat.cast_lt.mpr hthresh
    linarith
  have hden : (0 : ℝ) < (G.degree u : ℝ) * ((G.degree u : ℝ) - 1) := by nlinarith
  have hneg : nonAgreement G u w - nonAgreement (flipEdge G u v) u w < 0 := by
    rw [hdiff]; exact div_neg_of_neg_of_pos hnum hden
  linarith

/-- Lemma `lem:case:p:to:n:eps:agreement` (4): faithful as stated in the source paper. -/
public theorem lem_case_p_to_n_eps_agreement_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x : V} (hadj : G.Adj u v)
    (hw : w ∉ G.neighborFinset u ∪ G.neighborFinset v) (hx : x ∈ G.neighborFinset w) :
    nonAgreement G x w = nonAgreement (flipEdge G u v) x w :=
  lem_case_n_to_p_eps_agreement_4_repaired G
    (not_mem_affectedSet_of_adj_of_not_mem_union G hadj hw) hx

/-- Proposition `prop:eps:agreement:status:p:to:n:neigh` (1-a). -/
public theorem prop_eps_agreement_status_p_to_n_neigh_1a (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (hadj : G.Adj u v) (hagree : IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v)
    (hdeg : G.degree u ≤ G.degree w) :
    IsEpsAgreement (flipEdge G u v) ε u w := by
  rw [isEpsAgreement_iff]
  refine ⟨?_, lt_trans (lem_case_p_to_n_eps_agreement_2 G hadj hw hdeg hwv)
    (isEpsAgreement_nonAgreement hagree)⟩
  rw [← SimpleGraph.mem_neighborFinset]
  exact lem_case_p_to_n_delta_1 G hadj (Finset.mem_sdiff.mp hw).1 hwv

/-- Proposition `prop:eps:agreement:status:p:to:n:neigh` (1-b). -/
public theorem prop_eps_agreement_status_p_to_n_neigh_1b (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (hadj : G.Adj u v) (hagree : IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v)
    (hdeg : G.degree w < G.degree u)
    (hthresh : (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card ≤ G.degree u) :
    IsEpsAgreement (flipEdge G u v) ε u w := by
  rw [isEpsAgreement_iff]
  refine ⟨?_, ?_⟩
  · rw [← SimpleGraph.mem_neighborFinset]
    exact lem_case_p_to_n_delta_1 G hadj (Finset.mem_sdiff.mp hw).1 hwv
  · rcases lt_or_eq_of_le hthresh with hlt | heq
    · exact lt_trans (lem_case_p_to_n_eps_agreement_3a G hadj hw hdeg hwv hlt)
        (isEpsAgreement_nonAgreement hagree)
    · rw [← lem_case_p_to_n_eps_agreement_3b G hadj hw hdeg hwv heq]
      exact isEpsAgreement_nonAgreement hagree

/-- Proposition `prop:eps:agreement:status:p:to:n:neigh` (2-a). -/
public theorem prop_eps_agreement_status_p_to_n_neigh_2a (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (hadj : G.Adj u v) (hnagree : ¬ IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v) :
    ¬ IsEpsAgreement (flipEdge G u v) ε u w := by
  intro h
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1
  have hge : ε ≤ nonAgreement G u w := by
    by_contra hlt
    exact hnagree ((isEpsAgreement_iff G ε u w).mpr ⟨hwu_adj, not_le.mp hlt⟩)
  have hgt := lem_case_p_to_n_eps_agreement_1 G hadj hw
  linarith [isEpsAgreement_nonAgreement h]

/-- Proposition `prop:eps:agreement:status:p:to:n:neigh` (2-b). -/
public theorem prop_eps_agreement_status_p_to_n_neigh_2b (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (hadj : G.Adj u v) (hnagree : ¬ IsEpsAgreement G ε u w)
    (hw : w ∈ G.neighborFinset u \ G.neighborFinset v) (hwv : w ≠ v)
    (hdeg : G.degree w < G.degree u)
    (hthresh : G.degree u < (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card) :
    ¬ IsEpsAgreement (flipEdge G u v) ε u w := by
  intro h
  have hwu_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_sdiff.mp hw).1
  have hge : ε ≤ nonAgreement G u w := by
    by_contra hlt
    exact hnagree ((isEpsAgreement_iff G ε u w).mpr ⟨hwu_adj, not_le.mp hlt⟩)
  have hlt := lem_case_p_to_n_eps_agreement_3c G hadj hw hdeg hwv hthresh
  linarith [isEpsAgreement_nonAgreement h]

/-- Proposition `prop:eps:agreement:status:p:to:n:rest`: faithful as stated in the source paper. -/
public theorem prop_eps_agreement_status_p_to_n_rest (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w x : V} (hadj : G.Adj u v)
    (hw : w ∉ G.neighborFinset u ∪ G.neighborFinset v) (hx : x ∈ G.neighborFinset w) :
    IsEpsAgreement G ε x w ↔ IsEpsAgreement (flipEdge G u v) ε x w :=
  prop_eps_agreement_status_n_to_p_rest_repaired G
    (not_mem_affectedSet_of_adj_of_not_mem_union G hadj hw) hx

end PositiveToNegative

section LocalityAndLightness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any pair `{x, y}` disjoint from `{u, v}` has unchanged $\varepsilon$-agreement under
`flipEdge G u v` (both `-` to `+` and `+` to `-`). -/
public theorem isEpsAgreement_flipEdge_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v x y : V} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    IsEpsAgreement (flipEdge G u v) ε x y ↔ IsEpsAgreement G ε x y := by
  have hne : s(x, y) ≠ s(u, v) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxu rfl
    · exact hxv rfl
  rw [isEpsAgreement_iff, isEpsAgreement_iff, nonAgreement_eq, nonAgreement_eq,
    flipEdge_adj_of_ne G hne, flipEdge_neighborFinset_of_ne G hxu hxv,
    flipEdge_neighborFinset_of_ne G hyu hyv, flipEdge_degree_of_ne G hxu hxv,
    flipEdge_degree_of_ne G hyu hyv]

/-- Corollary `cor:agreecount:not:changing:non:neighbors` (`main.tex:315-318`): flipping
`{u, v}` (in either direction) leaves $\agreecnt(w)$ unchanged for all $w \notin S$. -/
public theorem cor_agreecount_not_changing_non_neighbors (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} {u v w : V} (hw : w ∉ affectedSet G u v) :
    agreeCount G ε w = agreeCount (flipEdge G u v) ε w := by
  rw [mem_affectedSet] at hw
  push Not at hw
  obtain ⟨hnu, hnv, hwu, hwv⟩ := hw
  rw [agreeCount_eq_card, agreeCount_eq_card]
  congr 1
  ext x
  simp only [mem_agreeFinset]
  by_cases hxu : x = u
  · subst hxu
    have h1 : ¬ IsEpsAgreement G ε w x := fun h => hnu (isEpsAgreement_adj h).symm
    have hne : s(w, x) ≠ s(x, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hwx, _⟩ | ⟨hwv', _⟩
      · exact hwu hwx
      · exact hwv hwv'
    have h2 : ¬ IsEpsAgreement (flipEdge G x v) ε w x := by
      intro h
      exact hnu ((flipEdge_adj_of_ne G hne).mp (isEpsAgreement_adj h)).symm
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  · by_cases hxv : x = v
    · subst hxv
      have h1 : ¬ IsEpsAgreement G ε w x := fun h => hnv (isEpsAgreement_adj h).symm
      have hne : s(w, x) ≠ s(u, x) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨hwu', _⟩ | ⟨hwv', _⟩
        · exact hwu hwu'
        · exact hwv hwv'
      have h2 : ¬ IsEpsAgreement (flipEdge G u x) ε w x := by
        intro h
        exact hnv ((flipEdge_adj_of_ne G hne).mp (isEpsAgreement_adj h)).symm
      exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · exact (isEpsAgreement_flipEdge_of_disjoint G hwu hwv hxu hxv).symm

/-- Theorem `thm:lightness:edge:flip` (1) & (2) (`main.tex:328-336`): for every vertex
$w \notin S$, $\varepsilon$-lightness is preserved under `flipEdge G u v`. -/
public theorem thm_lightness_edge_flip_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (hw : w ∉ affectedSet G u v) :
    IsEpsLight G ε w ↔ IsEpsLight (flipEdge G u v) ε w := by
  have hmem := hw
  rw [mem_affectedSet] at hmem
  push Not at hmem
  obtain ⟨_, _, hwu, hwv⟩ := hmem
  rw [isEpsLight_iff, isEpsLight_iff, cor_agreecount_not_changing_non_neighbors G hw,
    flipEdge_degree_of_ne G hwu hwv]

/-- Theorem `thm:lightness:edge:flip` (1). -/
public theorem thm_lightness_edge_flip_light (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (hw : w ∉ affectedSet G u v) (hlight : IsEpsLight G ε w) :
    IsEpsLight (flipEdge G u v) ε w :=
  (thm_lightness_edge_flip_iff G hw).mp hlight

/-- Theorem `thm:lightness:edge:flip` (2). -/
public theorem thm_lightness_edge_flip_heavy (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w : V} (hw : w ∉ affectedSet G u v) (hheavy : ¬ IsEpsLight G ε w) :
    ¬ IsEpsLight (flipEdge G u v) ε w :=
  fun h => hheavy ((thm_lightness_edge_flip_iff G hw).mpr h)

/-- Key algebraic identity for computing symmetric differences via common neighbors:
$|N(a) \Delta N(b)| = \deg(a) + \deg(b) - 2 |N(a) \cap N(b)|$. -/
public theorem card_symmDiff_neighborFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    (symmDiff (G.neighborFinset a) (G.neighborFinset b)).card =
      G.degree a + G.degree b - 2 * (G.neighborFinset a ∩ G.neighborFinset b).card := by
  have h := card_symmDiff_add_two_mul_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h
  omega

public theorem two_mul_inter_neighborFinset_le_add_degree (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) :
    2 * (G.neighborFinset a ∩ G.neighborFinset b).card ≤ G.degree a + G.degree b := by
  have h := card_symmDiff_add_two_mul_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h
  omega

/-- Every common neighbor of an endpoint `x ∈ {u, v}` and any vertex `w` lies inside the
local affected set $S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$. -/
public theorem inter_neighborFinset_subset_affectedSet (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v x w : V} (hx : x = u ∨ x = v) :
    G.neighborFinset x ∩ G.neighborFinset w ⊆ affectedSet G u v := by
  intro z hz
  have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp (Finset.mem_inter.mp hz).1
  rw [mem_affectedSet]
  rcases hx with rfl | rfl
  · exact Or.inl hxz
  · exact Or.inr (Or.inl hxz)

end LocalityAndLightness

section SourceNoteCounterexamples

/-- Small 4-vertex path graph on `Fin 4`: edges `{0, 2}` and `{2, 3}` (so `0` and `1` are
non-adjacent, `d(0) = 1`, `d(2) = 2`). -/
private def pathDisproofGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun a h => by fin_cases a <;> simp at h⟩

private instance instDecidableRelPathDisproofGraph : DecidableRel pathDisproofGraph.Adj := by
  intro a b
  unfold pathDisproofGraph
  infer_instance

/-- Counterexample to literal Appendix Lemma `lem:case:n:to:p:delta` (5) (`main.tex:531`),
which omits $w \notin \{u, v\}$: for $e = \{0, 1\} \notin E(G^+)$, $w = 0$ satisfies
$w \notin N_{G^+}(0) \cup N_{G^+}(1)$ and $x = 2 \in N_{G^+}(0)$, yet
$|N_{H^+}(2) \Delta N_{H^+}(0)| = 4 \neq 3 = |N_{G^+}(2) \Delta N_{G^+}(0)|$. -/
public theorem disproof_lem_case_n_to_p_delta_part5 :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (u v w x : Fin 4),
      u ≠ v ∧ ¬ G.Adj u v ∧
      w ∉ G.neighborFinset u ∪ G.neighborFinset v ∧
      x ∈ G.neighborFinset w ∧
      (symmDiff ((flipEdge G u v).neighborFinset x) ((flipEdge G u v).neighborFinset w)).card ≠
        (symmDiff (G.neighborFinset x) (G.neighborFinset w)).card := by
  refine ⟨pathDisproofGraph, instDecidableRelPathDisproofGraph, 0, 1, 0, 2,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Counterexample to literal Lemma `lem:case:n:to:p:eps:agreement` (4) (`main.tex:222`),
which omits $w \notin \{u, v\}$. -/
public theorem disproof_lem_case_n_to_p_eps_agreement_part4 :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (u v w x : Fin 4),
      u ≠ v ∧ ¬ G.Adj u v ∧
      w ∉ G.neighborFinset u ∪ G.neighborFinset v ∧
      x ∈ G.neighborFinset w ∧
      nonAgreement G x w ≠ nonAgreement (flipEdge G u v) x w := by
  refine ⟨pathDisproofGraph, instDecidableRelPathDisproofGraph, 0, 1, 0, 2,
    by decide, by decide, by decide, by decide, ?_⟩
  have h1 : (symmDiff (pathDisproofGraph.neighborFinset 2)
      (pathDisproofGraph.neighborFinset 0)).card = 3 := by decide
  have h2 : (symmDiff ((flipEdge pathDisproofGraph 0 1).neighborFinset 2)
      ((flipEdge pathDisproofGraph 0 1).neighborFinset 0)).card = 4 := by decide
  have hd2 : pathDisproofGraph.degree 2 = 2 := by decide
  have hd0 : pathDisproofGraph.degree 0 = 1 := by decide
  have hd2' : (flipEdge pathDisproofGraph 0 1).degree 2 = 2 := by decide
  have hd0' : (flipEdge pathDisproofGraph 0 1).degree 0 = 2 := by decide
  rw [nonAgreement_eq, nonAgreement_eq, h1, h2, hd2, hd0, hd2', hd0']
  norm_num

/-- Counterexample to literal Proposition `prop:eps:agreement:status:n:to:p:rest`
(`main.tex:242-246`), which omits $w \notin \{u, v\}$: at $\varepsilon = 7/4$, $x = 2$ and
$w = 0$ are in $\varepsilon$-agreement in $G^+$ ($3/2 < 7/4$) but not in $H^+$ ($4/2 = 2$). -/
public theorem disproof_prop_eps_agreement_status_n_to_p_rest :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v w x : Fin 4),
      0 < ε ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      w ∉ G.neighborFinset u ∪ G.neighborFinset v ∧
      x ∈ G.neighborFinset w ∧
      ¬ (IsEpsAgreement G ε x w ↔ IsEpsAgreement (flipEdge G u v) ε x w) := by
  refine ⟨pathDisproofGraph, instDecidableRelPathDisproofGraph, (7 : ℝ) / 4, 0, 1, 0, 2,
    by norm_num, by decide, by decide, by decide, by decide, ?_⟩
  have h1 : (symmDiff (pathDisproofGraph.neighborFinset 2)
      (pathDisproofGraph.neighborFinset 0)).card = 3 := by decide
  have h2 : (symmDiff ((flipEdge pathDisproofGraph 0 1).neighborFinset 2)
      ((flipEdge pathDisproofGraph 0 1).neighborFinset 0)).card = 4 := by decide
  have hd2 : pathDisproofGraph.degree 2 = 2 := by decide
  have hd0 : pathDisproofGraph.degree 0 = 1 := by decide
  have hd2' : (flipEdge pathDisproofGraph 0 1).degree 2 = 2 := by decide
  have hd0' : (flipEdge pathDisproofGraph 0 1).degree 0 = 2 := by decide
  have hadj1 : pathDisproofGraph.Adj 2 0 := by decide
  intro hiff
  have ha1 : IsEpsAgreement pathDisproofGraph ((7 : ℝ) / 4) 2 0 := by
    rw [isEpsAgreement_iff]
    refine ⟨hadj1, ?_⟩
    rw [nonAgreement_eq, h1, hd2, hd0]
    norm_num
  have ha2 : ¬ IsEpsAgreement (flipEdge pathDisproofGraph 0 1) ((7 : ℝ) / 4) 2 0 := by
    intro h
    have hlt := isEpsAgreement_nonAgreement h
    rw [nonAgreement_eq, h2, hd2', hd0'] at hlt
    norm_num at hlt
  exact ha2 (hiff.mp ha1)

/-- $K_4$ minus the single edge `{0, 1}` on `Fin 4`. -/
private def k4MinusEdge : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ s(a, b) ≠ s((0 : Fin 4), 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instDecidableRelK4MinusEdge : DecidableRel k4MinusEdge.Adj := by
  intro a b
  unfold k4MinusEdge
  infer_instance

/-- Theorem `thm:lightness:edge:flip` (3) sharpness witness (`-` to `+`): flipping `{0, 1}`
in $K_4 \setminus \{\{0, 1\}\}$ to $K_4$ at $\varepsilon = 3/4$ changes vertex $2 \in S$ from
$\varepsilon$-light ($1/3 < 3/4$) to $\varepsilon$-heavy ($3/3 \ge 3/4$). -/
public theorem thm_lightness_edge_flip_part3_light_to_heavy :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v w : Fin 4),
      0 < ε ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      w ∈ affectedSet G u v ∧
      IsEpsLight G ε w ∧ ¬ IsEpsLight (flipEdge G u v) ε w := by
  refine ⟨k4MinusEdge, instDecidableRelK4MinusEdge, (3 : ℝ) / 4, 0, 1, 2,
    by norm_num, by decide, by decide, (mem_affectedSet _ _ _ _).mpr (Or.inl (by decide)), ?_, ?_⟩
  · have hsub : agreeFinset k4MinusEdge ((3 : ℝ) / 4) 2 = {3} := by
      ext x
      rw [mem_agreeFinset, Finset.mem_singleton]
      fin_cases x
      · dsimp
        constructor
        · intro h
          have hlt := isEpsAgreement_nonAgreement h
          have hc : (symmDiff (k4MinusEdge.neighborFinset 2)
              (k4MinusEdge.neighborFinset 0)).card = 3 := by decide
          have hd2 : k4MinusEdge.degree 2 = 3 := by decide
          have hd0 : k4MinusEdge.degree 0 = 2 := by decide
          rw [nonAgreement_eq, hc, hd2, hd0] at hlt; norm_num at hlt
        · intro h; exact absurd h (by decide)
      · dsimp
        constructor
        · intro h
          have hlt := isEpsAgreement_nonAgreement h
          have hc : (symmDiff (k4MinusEdge.neighborFinset 2)
              (k4MinusEdge.neighborFinset 1)).card = 3 := by decide
          have hd2 : k4MinusEdge.degree 2 = 3 := by decide
          have hd1 : k4MinusEdge.degree 1 = 2 := by decide
          rw [nonAgreement_eq, hc, hd2, hd1] at hlt; norm_num at hlt
        · intro h; exact absurd h (by decide)
      · dsimp
        exact ⟨fun h => absurd (isEpsAgreement_adj h) (by decide),
          fun h => absurd h (by decide)⟩
      · dsimp
        constructor
        · intro _; rfl
        · intro _
          rw [isEpsAgreement_iff]
          refine ⟨by decide, ?_⟩
          have hc : (symmDiff (k4MinusEdge.neighborFinset 2)
              (k4MinusEdge.neighborFinset 3)).card = 2 := by decide
          have hd2 : k4MinusEdge.degree 2 = 3 := by decide
          have hd3 : k4MinusEdge.degree 3 = 3 := by decide
          rw [nonAgreement_eq, hc, hd2, hd3]; norm_num
    have hcnt : agreeCount k4MinusEdge ((3 : ℝ) / 4) 2 = 1 := by
      rw [agreeCount_eq_card, hsub]; decide
    have hd2 : k4MinusEdge.degree 2 = 3 := by decide
    rw [isEpsLight_iff, hcnt, hd2]; norm_num
  · let H := flipEdge k4MinusEdge 0 1
    have hsub : agreeFinset H ((3 : ℝ) / 4) 2 = {0, 1, 3} := by
      ext x
      rw [mem_agreeFinset]
      fin_cases x
      · dsimp
        constructor
        · intro _; decide
        · intro _
          rw [isEpsAgreement_iff]
          refine ⟨by decide, ?_⟩
          have hc : (symmDiff (H.neighborFinset 2) (H.neighborFinset 0)).card = 2 := by decide
          have hd2 : H.degree 2 = 3 := by decide
          have hd0 : H.degree 0 = 3 := by decide
          rw [nonAgreement_eq, hc, hd2, hd0]; norm_num
      · dsimp
        constructor
        · intro _; decide
        · intro _
          rw [isEpsAgreement_iff]
          refine ⟨by decide, ?_⟩
          have hc : (symmDiff (H.neighborFinset 2) (H.neighborFinset 1)).card = 2 := by decide
          have hd2 : H.degree 2 = 3 := by decide
          have hd1 : H.degree 1 = 3 := by decide
          rw [nonAgreement_eq, hc, hd2, hd1]; norm_num
      · dsimp
        exact ⟨fun h => absurd (isEpsAgreement_adj h) (by decide),
          fun h => absurd h (by decide)⟩
      · dsimp
        constructor
        · intro _; decide
        · intro _
          rw [isEpsAgreement_iff]
          refine ⟨by decide, ?_⟩
          have hc : (symmDiff (H.neighborFinset 2) (H.neighborFinset 3)).card = 2 := by decide
          have hd2 : H.degree 2 = 3 := by decide
          have hd3 : H.degree 3 = 3 := by decide
          rw [nonAgreement_eq, hc, hd2, hd3]; norm_num
    have hcnt : agreeCount H ((3 : ℝ) / 4) 2 = 3 := by
      rw [agreeCount_eq_card, hsub]; decide
    have hd2 : H.degree 2 = 3 := by decide
    rw [isEpsLight_iff]
    change ¬ ((agreeCount H ((3 : ℝ) / 4) 2 : ℝ) < (3 : ℝ) / 4 * (H.degree 2 : ℝ))
    rw [hcnt, hd2]; norm_num

/-- Theorem `thm:lightness:edge:flip` (3) sharpness witness (`+` to `-`): flipping `{0, 1}`
in $K_4$ to $K_4 \setminus \{\{0, 1\}\}$ at $\varepsilon = 3/4$ changes vertex $2 \in S$ from
$\varepsilon$-heavy to $\varepsilon$-light. -/
public theorem thm_lightness_edge_flip_part3_heavy_to_light :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v w : Fin 4),
      0 < ε ∧ G.Adj u v ∧
      w ∈ affectedSet G u v ∧
      ¬ IsEpsLight G ε w ∧ IsEpsLight (flipEdge G u v) ε w := by
  obtain ⟨G, hdec, ε, u, v, w, hε, huv, hnot, hw, hlight, hheavy⟩ :=
    thm_lightness_edge_flip_part3_light_to_heavy
  refine ⟨flipEdge G u v, instDecidableRelFlipEdgeAdj G u v, ε, u, v, w, hε,
    (flipEdge_adj_endpoints G huv).mpr hnot, by rwa [affectedSet_flipEdge], hheavy, ?_⟩
  have hinv := flipEdge_involutive G u v
  have hEq : ∀ (G₁ G₂ : SimpleGraph (Fin 4)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
      G₁ = G₂ → IsEpsLight G₁ ε w → IsEpsLight G₂ ε w := by
    intro G₁ G₂ _ _ h; subst h; exact fun hl => by convert hl
  exact hEq G (flipEdge (flipEdge G u v) u v) hinv.symm hlight

/-- Counterexample to Algorithm 3 (`alg:update:g:plus:flip:sign:n:to:p`, `main.tex:388`)
boundary condition `≤ ε`: on $K_4 \setminus \{\{0, 1\}\}$ with $\varepsilon = 2/3$, after
flipping `{0, 1}` to `+`, $\textsc{NonAgreement}_{H^+}(0, 1) = 2/3 \le \varepsilon$, yet
`0` and `1` are NOT in $\varepsilon$-agreement under Definition 1 (`< ε`). -/
public theorem disproof_alg3_line388_boundary :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v : Fin 4),
      0 < ε ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      nonAgreement (flipEdge G u v) u v ≤ ε ∧
      ¬ IsEpsAgreement (flipEdge G u v) ε u v := by
  refine ⟨k4MinusEdge, instDecidableRelK4MinusEdge, (2 : ℝ) / 3, 0, 1,
    by norm_num, by decide, by decide, ?_, ?_⟩
  · have hc : (symmDiff ((flipEdge k4MinusEdge 0 1).neighborFinset 0)
        ((flipEdge k4MinusEdge 0 1).neighborFinset 1)).card = 2 := by decide
    have hd0 : (flipEdge k4MinusEdge 0 1).degree 0 = 3 := by decide
    have hd1 : (flipEdge k4MinusEdge 0 1).degree 1 = 3 := by decide
    rw [nonAgreement_eq, hc, hd0, hd1]; norm_num
  · intro h
    have hlt := isEpsAgreement_nonAgreement h
    have hc : (symmDiff ((flipEdge k4MinusEdge 0 1).neighborFinset 0)
        ((flipEdge k4MinusEdge 0 1).neighborFinset 1)).card = 2 := by decide
    have hd0 : (flipEdge k4MinusEdge 0 1).degree 0 = 3 := by decide
    have hd1 : (flipEdge k4MinusEdge 0 1).degree 1 = 3 := by decide
    rw [nonAgreement_eq, hc, hd0, hd1] at hlt; norm_num at hlt

/-- 6-vertex graph witnessing the post-flip degree-guard bug in Algorithm 3 (`main.tex:374-378`):
edges `{0, 2}`, `{0, 3}`, `{2, 4}`, `{2, 5}` (so `d(0) = 2 < 3 = d(2)` in $G^+$, while
`d(0) = 3 = d(2)` in $H^+ = G^+ \cup \{\{0, 1\}\}$). -/
private def alg3GuardGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
    (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨
    (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
    (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2)
  symm := ⟨fun _ _ h => by rcases h with h | h | h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun a h => by fin_cases a <;> simp at h⟩

private instance instDecidableRelAlg3GuardGraph : DecidableRel alg3GuardGraph.Adj := by
  intro a b; unfold alg3GuardGraph; infer_instance

/-- Counterexample to Algorithm 3 (`alg:update:g:plus:flip:sign:n:to:p`, `main.tex:374-378`)
when its degree/threshold guards are evaluated on the post-flip graph $H^+ = G_t[E^+]$:
at $\varepsilon = 9/5$, edge `{0, 2}` loses $\varepsilon$-agreement ($5/3 < 9/5 \le 6/3$), yet
both post-flip guards $\deg_{H^+}(0) < \deg_{H^+}(2)$ and
$|N_{H^+}(0) \Delta N_{H^+}(2)| < \deg_{H^+}(0)$ are false. -/
public theorem disproof_alg3_postflip_guard :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v w : Fin 6),
      0 < ε ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      w ∈ G.neighborFinset u \ G.neighborFinset v ∧ w ≠ v ∧
      IsEpsAgreement G ε u w ∧
      ¬ IsEpsAgreement (flipEdge G u v) ε u w ∧
      ¬ ((flipEdge G u v).degree u < (flipEdge G u v).degree w) ∧
      ¬ ((symmDiff ((flipEdge G u v).neighborFinset u)
            ((flipEdge G u v).neighborFinset w)).card < (flipEdge G u v).degree u) := by
  refine ⟨alg3GuardGraph, instDecidableRelAlg3GuardGraph, (9 : ℝ) / 5, 0, 1, 2,
    by norm_num, by decide, by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · rw [isEpsAgreement_iff]
    refine ⟨by decide, ?_⟩
    have hc : (symmDiff (alg3GuardGraph.neighborFinset 0)
        (alg3GuardGraph.neighborFinset 2)).card = 5 := by decide
    have hd0 : alg3GuardGraph.degree 0 = 2 := by decide
    have hd2 : alg3GuardGraph.degree 2 = 3 := by decide
    rw [nonAgreement_eq, hc, hd0, hd2]; norm_num
  · intro h
    have hlt := isEpsAgreement_nonAgreement h
    have hc : (symmDiff ((flipEdge alg3GuardGraph 0 1).neighborFinset 0)
        ((flipEdge alg3GuardGraph 0 1).neighborFinset 2)).card = 6 := by decide
    have hd0 : (flipEdge alg3GuardGraph 0 1).degree 0 = 3 := by decide
    have hd2 : (flipEdge alg3GuardGraph 0 1).degree 2 = 3 := by decide
    rw [nonAgreement_eq, hc, hd0, hd2] at hlt; norm_num at hlt

/-- 4-vertex path `1 - 0 - 2 - 3` witnessing the missed Lemma (2) branch in Algorithm 6
(`alg:update:g:plus:flip:sign:p:to:n`, `main.tex:649-653`) and Table 1 (`main.tex:270-272`). -/
private def p4Graph : SimpleGraph (Fin 4) :=
  flipEdge pathDisproofGraph 0 1

private instance instDecidableRelP4Graph : DecidableRel p4Graph.Adj :=
  instDecidableRelFlipEdgeAdj pathDisproofGraph 0 1

/-- Counterexample to Algorithm 6 (`alg:update:g:plus:flip:sign:p:to:n`, `main.tex:649-653`)
and Table 1 (`main.tex:270-272`): flipping `{0, 1}` from `+` to `-` in `1 - 0 - 2 - 3` at
$\varepsilon = 9/5$ causes `{0, 2}` to transition from non-$\varepsilon$-agreement ($4/2 = 2$)
to $\varepsilon$-agreement ($3/2 < 9/5$), yet $\deg_{G^+}(0) \not> \deg_{G^+}(2)$ and
$\deg_{H^+}(0) \not> \deg_{H^+}(2)$, so the `f.Agree = False` branch skips `VerifyEdge`. -/
public theorem disproof_alg6_missed_lemma2 :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v w : Fin 4),
      0 < ε ∧ G.Adj u v ∧
      w ∈ G.neighborFinset u \ G.neighborFinset v ∧ w ≠ v ∧
      ¬ IsEpsAgreement G ε u w ∧
      IsEpsAgreement (flipEdge G u v) ε u w ∧
      ¬ (G.degree u > G.degree w) ∧
      ¬ ((flipEdge G u v).degree u > (flipEdge G u v).degree w) := by
  refine ⟨p4Graph, instDecidableRelP4Graph, (9 : ℝ) / 5, 0, 1, 2,
    by norm_num, by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · intro h
    have hlt := isEpsAgreement_nonAgreement h
    have hc : (symmDiff (p4Graph.neighborFinset 0) (p4Graph.neighborFinset 2)).card = 4 := by
      decide
    have hd0 : p4Graph.degree 0 = 2 := by decide
    have hd2 : p4Graph.degree 2 = 2 := by decide
    rw [nonAgreement_eq, hc, hd0, hd2] at hlt; norm_num at hlt
  · rw [isEpsAgreement_iff]
    refine ⟨by decide, ?_⟩
    have hc : (symmDiff ((flipEdge p4Graph 0 1).neighborFinset 0)
        ((flipEdge p4Graph 0 1).neighborFinset 2)).card = 3 := by decide
    have hd0 : (flipEdge p4Graph 0 1).degree 0 = 1 := by decide
    have hd2 : (flipEdge p4Graph 0 1).degree 2 = 2 := by decide
    rw [nonAgreement_eq, hc, hd0, hd2]; norm_num

end SourceNoteCounterexamples

end Papers.arxiv_2211_07000
