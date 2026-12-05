module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, Yeshwanth Cherapanamjeri,
   Abhishek Shetty, Nikita Zhivotovskiy, "The One-Inclusion Graph Algorithm is not Always
   Optimal", arXiv:2212.09270 (v1), https://arxiv.org/abs/2212.09270. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2212_09270.Prelims
public import Papers.arxiv_2212_09270.VTCodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction of Sub-Optimal One-Inclusion Graph Orientations and the Main Lower Bound

This module formalizes the second half of Section 3 and the main lower bound of Ishaq Aden-Ali,
Yeshwanth Cherapanamjeri, Abhishek Shetty, and Nikita Zhivotovskiy, *"The One-Inclusion Graph
Algorithm is not Always Optimal"* (`arXiv:2212.09270v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09270.preimageStar`, `Papers.arxiv_2212_09270.centerVertex`,
  `Papers.arxiv_2212_09270.leafVertex`: transport between finite subsets of the star set
  $\mathcal{S} \subseteq \mathcal{X}$ and index subsets of $\mathrm{Fin}\;m$, together with the
  projected center and leaf vertices in $\mathcal{F}|_{S'}$.
* `Papers.arxiv_2212_09270.badOIGOrientation`,
  `Papers.arxiv_2212_09270.badGlobalOrientationRule`: Algorithm 2 constructing sub-optimal
  one-inclusion graph orientations from a matching bipartite graph $G = (V_1, V_2, E)$, and the
  combined global orientation rule across sample cardinalities $k \in \{1, \dots, n\}$.
* `Papers.arxiv_2212_09270.maxOutDegree_badOIGOrientation_le`,
  `Papers.arxiv_2212_09270.isValidOrientationRule_badGlobalOrientationRule`: out-degree validity
  ($\mathrm{out}(\sigma_{S'}) \le d + 1$) of the reoriented one-inclusion graph family.
* `Papers.arxiv_2212_09270.badSetFin`, `Papers.arxiv_2212_09270.badTrainingSets`,
  `Papers.arxiv_2212_09270.predError_badGlobalOrientationRule_eq`,
  `Papers.arxiv_2212_09270.predError_badGlobalOrientationRule_ge`: the high-degree training-set
  family $W_1^k$ and the prediction error lower bound
  $\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}(S,\sigma)}) \ge \frac{1}{16} \frac{d}{\delta n}$.
* `Papers.arxiv_2212_09270.exists_valid_oig_high_prob_lower_bound`,
  `Papers.arxiv_2212_09270.exists_valid_oig_high_prob_lower_bound_const`: the main theorem
  refuting Warmuth's conjecture by exhibiting a valid one-inclusion graph orientation rule, a
  probability distribution $P$, and a target hypothesis $f^\star \in \mathcal{F}$ under which
  $\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}}) \ge c_3 \frac{d}{n \delta}$ with probability at least
  $\delta$.
* `Papers.arxiv_2212_09270.expected_predError_oigPredict_uniformOfFinset_le`,
  `Papers.arxiv_2212_09270.markov_tail_predError_oigPredict_uniformOfFinset_le`: the
  leave-one-out expected risk bound $\mathbb{E}[\mathrm{err}_P(\widehat{f}_{\mathrm{OIG}})] \le
  \frac{B}{n + 1}$ and Markov tail bound on uniform distributions.
* `Papers.arxiv_2212_09270.indicatorClassInt_joint_nonvacuity`: concrete joint non-vacuity and
  inhabitation of all hypotheses and conclusions on the integer singleton-indicator class
  $\mathcal{F}^{\mathrm{ind}}$ with $d = 1$, $n = 2000$, and $\delta = 1 / 800$.

## Source correspondence

* Algorithm 2 (`\label{alg:BadOIG}`, `construction.tex:109-133`) ↔ `badOIGOrientation`,
  `badGlobalOrientationRule`
* Lemma 3.4 (`\label{lem:valid_oig}`, `construction.tex:136-162`) ↔
  `outDegree_badOIGOrientation_centerVertex_le`, `maxOutDegree_badOIGOrientation_le`,
  `isValidOrientationRule_badGlobalOrientationRule`
* Equation (3) and Remark 3.5 (`\label{eq:errorboundforoig}`, `intro.tex:31-35`,
  `construction.tex:148-153`) ↔ `expected_predError_oigPredict_uniformOfFinset_le`,
  `markov_tail_predError_oigPredict_uniformOfFinset_le`
* Lemma 3.6 (`\label{lem:bad_dataset_error}`, `construction.tex:164-181`) ↔ `badSetFin`,
  `badTrainingSets`, `predError_badGlobalOrientationRule_eq`,
  `predError_badGlobalOrientationRule_ge`
* Theorem 1.1 (`\label{thm:ourlowerbound}`, `intro.tex:60-67`, `construction.tex:182-191`) ↔
  `exists_valid_oig_high_prob_lower_bound_const`, `exists_valid_oig_high_prob_lower_bound`

## Formalization Notes

* In `construction.tex:166`, the display defining $W_1^k$ writes the degree threshold with an extra
  factor of $n$ in the denominator as $|N(v)| \ge \frac{d}{8 \delta n}$, whereas Lemma 3.3
  (`construction.tex:63-64`) and the proof of Lemma 3.6 (`construction.tex:179`,
  $\frac{|N(S)|}{2n} \ge \frac{1}{16} \frac{d}{\delta n}$) use the threshold
  $|N(v)| \ge \frac{d}{8 \delta}$. Both the repaired definition `badSetFin` (threshold
  $\frac{d}{8 \delta}$ giving $\frac{1}{16} \frac{d}{\delta n}$) and the literal definition
  `badSetFinLiteral` (threshold $\frac{d}{8 \delta n}$ giving the sharp bound
  $\frac{1}{16} \frac{d}{\delta n^2}$, together with the counterexample
  `exists_counterexample_badTrainingSetsLiteral_lt` on `indicatorClassInt`) are formalized.
* In `intro.tex:63`, the statement of Theorem 1.1 writes `"with probability at least $1 - \delta$"`
  whereas the proof in Section 3 (`construction.tex:185, 189`) establishes the lower bound with
  probability at least $\delta$ (matching the Markov tail probability $\delta$ in Equation (3)).
  Theorem `markov_tail_valid_oig_lt_one_sub_delta` proves on `indicatorClassInt` that for every
  valid orientation rule and every finite-support uniform distribution, the probability of
  exceeding $c_3 \frac{d}{n \delta}$ is strictly less than $1 - \delta$ whenever
  $\delta \in (0, c_2)$.
-/

@[expose] public section

open Finset Function MeasureTheory
open scoped Sym2 ENNReal

namespace Papers.arxiv_2212_09270

variable {X : Type*}

private theorem c₁Const_eq : c₁Const = 2 := rfl
private theorem c₂Const_eq : c₂Const = 1 / 600 := rfl
private theorem c₃Const_eq : c₃Const = 1 / 16 := rfl

/-! ### Section 3.5: Star-Set Transport and Algorithm 2 (`badOIGOrientation`) -/

/-- The index preimage $\{i \in \mathrm{Fin}\;m : x_i \in S'\}$ of a finite subset `S' : Finset X`
with respect to a star set witness `W : StarSetWitness F m`. -/
def preimageStar [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ W.pts i ∈ S'

theorem preimageStar_def [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) :
    preimageStar W S' = Finset.univ.filter (fun i : Fin m ↦ W.pts i ∈ S') := rfl

@[simp, grind =]
theorem mem_preimageStar_iff [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    {W : StarSetWitness F m} {S' : Finset X} {i : Fin m} :
    i ∈ preimageStar W S' ↔ W.pts i ∈ S' := by simp [preimageStar]

@[simp]
theorem preimageStar_map [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S₀ : Finset (Fin m)) :
    preimageStar W (S₀.map W.pts) = S₀ := by ext i; simp

theorem preimageStar_insert_pts [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) (i : Fin m) :
    preimageStar W (insert (W.pts i) S') = insert i (preimageStar W S') := by
  ext j; simp [W.pts.injective.eq_iff]

theorem map_preimageStar_of_subset [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    {W : StarSetWitness F m} {S' : Finset X} (hS' : S' ⊆ starFinset W) :
    (preimageStar W S').map W.pts = S' := by
  ext x; simp only [Finset.mem_map, mem_preimageStar_iff]
  refine ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hx ↦ ?_⟩
  rcases (mem_starFinset_iff W).mp (hS' hx) with ⟨i, rfl⟩; exact ⟨i, hx, rfl⟩

theorem card_preimageStar_of_subset [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    {W : StarSetWitness F m} {S' : Finset X} (hS' : S' ⊆ starFinset W) :
    #(preimageStar W S') = #S' := by
  rw [← Finset.card_map W.pts, map_preimageStar_of_subset hS']

/-- The projected center hypothesis $f_0|_{S'} \in \mathcal{F}|_{S'}$ of a star set witness `W`. -/
noncomputable def centerVertex {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) : proj F S' :=
  ⟨restrictToFinset S' W.center, restrictToFinset_mem_proj W.center_mem S'⟩

theorem centerVertex_def {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) :
    centerVertex W S' =
      ⟨restrictToFinset S' W.center, restrictToFinset_mem_proj W.center_mem S'⟩ := rfl

@[simp, grind =]
theorem centerVertex_coe_apply {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) (x : S') :
    (centerVertex W S').1 x = W.center x.1 := rfl

/-- The projected `i`-th leaf hypothesis $f_i|_{S'} \in \mathcal{F}|_{S'}$ of a star set witness
`W`. -/
noncomputable def leafVertex {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) (i : Fin m) : proj F S' :=
  ⟨restrictToFinset S' (W.leaf i), restrictToFinset_mem_proj (W.leaf_mem i) S'⟩

theorem leafVertex_def {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) (i : Fin m) :
    leafVertex W S' i =
      ⟨restrictToFinset S' (W.leaf i), restrictToFinset_mem_proj (W.leaf_mem i) S'⟩ := rfl

@[simp, grind =]
theorem leafVertex_coe_apply {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S' : Finset X) (i : Fin m) (x : S') :
    (leafVertex W S' i).1 x = W.leaf i x.1 := rfl

theorem leafVertex_ne_centerVertex [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) {S' : Finset X} {i : Fin m} (hi : i ∈ preimageStar W S') :
    leafVertex W S' i ≠ centerVertex W S' := by
  intro hEq
  have hval := congr_fun (Subtype.ext_iff.mp hEq) ⟨W.pts i, mem_preimageStar_iff.mp hi⟩
  exact (W.disagree_iff i i).mpr rfl hval

theorem leafVertex_eq_leafVertex_iff [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) {S' : Finset X} {i : Fin m} (hi : i ∈ preimageStar W S')
    (j : Fin m) :
    leafVertex W S' i = leafVertex W S' j ↔ i = j := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hval : W.leaf i (W.pts i) = W.leaf j (W.pts i) :=
    congr_fun (Subtype.ext_iff.mp hEq) ⟨W.pts i, mem_preimageStar_iff.mp hi⟩
  have hdis : W.leaf j (W.pts i) ≠ W.center (W.pts i) := by
    rw [← hval]; exact (W.disagree_iff i i).mpr rfl
  exact (W.disagree_iff j i).mp hdis

theorem restrictToFinset_insert_pts_leaf [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S₀ : Finset (Fin m)) (i : Fin m) :
    restrictToFinset (insert (W.pts i) (S₀.map W.pts)) (W.leaf i) =
      extLabel (S₀.map W.pts) W.center (W.pts i) (!W.center (W.pts i)) := by
  funext ⟨x, hx⟩; rw [restrictToFinset_apply, extLabel_apply]
  by_cases hxi : x = W.pts i
  · subst hxi; simp only [↓reduceIte]
    have hdis : W.leaf i (W.pts i) ≠ W.center (W.pts i) := (W.disagree_iff i i).mpr rfl
    revert hdis; cases W.leaf i (W.pts i) <;> cases W.center (W.pts i) <;> decide
  · simp only [hxi, ↓reduceIte]
    rcases Finset.mem_insert.mp hx with rfl | hx_map
    · exact False.elim (hxi rfl)
    · rcases Finset.mem_map.mp hx_map with ⟨j, _, rfl⟩
      exact Classical.not_not.mp (mt (W.disagree_iff i j).mp fun h ↦ hxi (congr_arg W.pts h))

theorem extLabel_map_center_not_mem_proj [DecidableEq X] {F : Set (X → Bool)} {m : ℕ}
    (W : StarSetWitness F m) (S₀ : Finset (Fin m)) (i : Fin m) :
    extLabel (S₀.map W.pts) W.center (W.pts i) (!W.center (W.pts i)) ∈
      proj F (insert (W.pts i) (S₀.map W.pts)) := by
  rw [← restrictToFinset_insert_pts_leaf W S₀ i]
  exact restrictToFinset_mem_proj (W.leaf_mem i) (insert (W.pts i) (S₀.map W.pts))

/-- Predicate holding when index `i : Fin (2 * n)` is a leaf in `preimageStar W S'` whose deletion
`(preimageStar W S').erase i` is a neighbor of `preimageStar W S'` in `G` and whose projected leaf
vertex `leafVertex W S' i` is an endpoint of `e`. -/
def IsReorientedLeaf [DecidableEq X] {F : Set (X → Bool)} {n k : ℕ} {δ : ℝ}
    (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ)
    (S' : Finset X) (e : Sym2 (proj F S')) (i : Fin (2 * n)) : Prop :=
  i ∈ preimageStar W S' ∧
    (preimageStar W S').erase i ∈ G.rightNgh (preimageStar W S') ∧
    leafVertex W S' i ∈ e

noncomputable instance instDecidableIsReorientedLeaf [DecidableEq X] {F : Set (X → Bool)}
    {n k : ℕ} {δ : ℝ} (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ)
    (S' : Finset X) (e : Sym2 (proj F S')) (i : Fin (2 * n)) :
    Decidable (IsReorientedLeaf W G S' e i) := by
  unfold IsReorientedLeaf; infer_instance

theorem isReorientedLeaf_def [DecidableEq X] {F : Set (X → Bool)} {n k : ℕ} {δ : ℝ}
    (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ)
    (S' : Finset X) (e : Sym2 (proj F S')) (i : Fin (2 * n)) :
    IsReorientedLeaf W G S' e i =
      (i ∈ preimageStar W S' ∧
        (preimageStar W S').erase i ∈ G.rightNgh (preimageStar W S') ∧
        leafVertex W S' i ∈ e) := rfl

theorem exists_isReorientedLeaf_pair_iff [DecidableEq X] {F : Set (X → Bool)} {n k : ℕ} {δ : ℝ}
    (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ)
    {S' : Finset X} {i : Fin (2 * n)} (hi : i ∈ preimageStar W S') :
    (∃ j : Fin (2 * n),
        IsReorientedLeaf W G S' s(centerVertex W S', leafVertex W S' i) j) ↔
      (preimageStar W S').erase i ∈ G.rightNgh (preimageStar W S') := by
  refine ⟨fun ⟨j, hj_pre, hj_ngh, hj_mem⟩ ↦ ?_, fun hngh ↦ ⟨i, hi, hngh, Sym2.mem_mk_right _ _⟩⟩
  rcases Sym2.mem_iff.mp hj_mem with hj_center | hj_leaf
  · exact False.elim (leafVertex_ne_centerVertex W hj_pre hj_center)
  · rwa [← (leafVertex_eq_leafVertex_iff W hj_pre i).mp hj_leaf]

/-- **Algorithm 2** (`\label{alg:BadOIG}`, `construction.tex:109-133`): given a star set witness `W`
of size `2n`, a matching bipartite graph `G`, a finite subset `S' : Finset X`, and a base
orientation `σ₀ : OIGOrientation F S'`, reorient every edge `{f₀, fᵢ}` incident to the center
vertex `centerVertex W S'` towards `fᵢ` when `(preimageStar W S').erase i ∈ G.rightNgh
(preimageStar W S')`, and towards `f₀` otherwise, while leaving all edges not incident to `f₀`
oriented according to `σ₀`. -/
noncomputable def badOIGOrientation [DecidableEq X] {F : Set (X → Bool)} {n k : ℕ} {δ : ℝ}
    (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ) (S' : Finset X)
    (σ₀ : OIGOrientation F S') : OIGOrientation F S' where
  head e :=
    if h0 : centerVertex W S' ∈ (e.1 : Sym2 (proj F S')) then
      if ∃ i : Fin (2 * n), IsReorientedLeaf W G S' e.1 i then h0.other else centerVertex W S'
    else
      σ₀.head e
  head_mem e := by
    split_ifs with h0
    · exact Sym2.other_mem h0
    · exact h0
    · exact σ₀.head_mem e

theorem badOIGOrientation_head_of_notMem [DecidableEq X] {F : Set (X → Bool)} {n k : ℕ} {δ : ℝ}
    (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ) (S' : Finset X)
    (σ₀ : OIGOrientation F S') {e : (oneInclusionGraph F S').edgeFinset}
    (h0 : centerVertex W S' ∉ (e.1 : Sym2 (proj F S'))) :
    (badOIGOrientation W G S' σ₀).head e = σ₀.head e := by
  simp only [badOIGOrientation, h0, ↓reduceDIte]

theorem badOIGOrientation_head_eq_leafVertex_iff [DecidableEq X] {F : Set (X → Bool)}
    {n k : ℕ} {δ : ℝ} (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ)
    {S' : Finset X} (σ₀ : OIGOrientation F S')
    {e : (oneInclusionGraph F S').edgeFinset} {i : Fin (2 * n)}
    (hi : i ∈ preimageStar W S')
    (he : e.1 = s(centerVertex W S', leafVertex W S' i)) :
    (badOIGOrientation W G S' σ₀).head e = leafVertex W S' i ↔
      (preimageStar W S').erase i ∈ G.rightNgh (preimageStar W S') := by
  have h0 : centerVertex W S' ∈ (e.1 : Sym2 (proj F S')) := he ▸ Sym2.mem_mk_left _ _
  have hother : h0.other = leafVertex W S' i :=
    Sym2.congr_right.mp ((Sym2.other_spec h0).trans he)
  have hex_iff :
      (∃ j : Fin (2 * n), IsReorientedLeaf W G S' e.1 j) ↔
        (preimageStar W S').erase i ∈ G.rightNgh (preimageStar W S') :=
    he ▸ exists_isReorientedLeaf_pair_iff W G hi
  simp only [badOIGOrientation, h0, ↓reduceDIte]
  by_cases hex : ∃ j : Fin (2 * n), IsReorientedLeaf W G S' e.1 j
  · simp only [hex, ↓reduceIte, hother]
    exact ⟨fun _ ↦ hex_iff.mp hex, fun _ ↦ trivial⟩
  · simp only [hex, ↓reduceIte]
    exact ⟨fun hEq ↦ False.elim (leafVertex_ne_centerVertex W hi hEq.symm),
      fun hngh ↦ False.elim (hex (hex_iff.mpr hngh))⟩

/-! ### Section 3.6: Out-Degree Validity of Algorithm 2 (Lemma 3.4) -/

/-- The out-degree of the center vertex `centerVertex W S'` in `badOIGOrientation W G S' σ₀` is at
most `#(G.rightNgh (preimageStar W S'))`. -/
theorem outDegree_badOIGOrientation_centerVertex_le [DecidableEq X] {F : Set (X → Bool)}
    {n k : ℕ} {δ : ℝ} (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ)
    (S' : Finset X) (σ₀ : OIGOrientation F S') :
    outDegree (badOIGOrientation W G S' σ₀) (centerVertex W S') ≤
      #(G.rightNgh (preimageStar W S')) := by
  rw [outDegree_def]
  have hex : ∀ e : (oneInclusionGraph F S').edgeFinset,
      ∃ u : Finset (Fin (2 * n)),
        (centerVertex W S' ∈ (e.1 : Sym2 (proj F S')) ∧
          (badOIGOrientation W G S' σ₀).head e ≠ centerVertex W S') →
        ∃ i ∈ preimageStar W S',
          u ∈ G.rightNgh (preimageStar W S') ∧
          u = (preimageStar W S').erase i ∧
          e.1 = s(centerVertex W S', leafVertex W S' i) := by
    intro e
    by_cases he : centerVertex W S' ∈ (e.1 : Sym2 (proj F S')) ∧
        (badOIGOrientation W G S' σ₀).head e ≠ centerVertex W S'
    · rcases he with ⟨h0, hne⟩
      have hex_i : ∃ i : Fin (2 * n), IsReorientedLeaf W G S' e.1 i := by
        by_contra hnot
        exact hne (by simp only [badOIGOrientation, h0, ↓reduceDIte, hnot, ↓reduceIte])
      rcases hex_i with ⟨i, hi_pre, hi_ngh, hi_mem⟩
      have hedge : e.1 = s(centerVertex W S', leafVertex W S' i) :=
        Sym2.eq_of_ne_mem (leafVertex_ne_centerVertex W hi_pre).symm
          h0 hi_mem (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      exact ⟨(preimageStar W S').erase i, fun _ ↦ ⟨i, hi_pre, hi_ngh, rfl, hedge⟩⟩
    · exact ⟨∅, fun h ↦ False.elim (he h)⟩
  choose φ hφ using hex
  refine Finset.card_le_card_of_injOn φ
    (fun e he ↦ (hφ e (Finset.mem_filter.mp he).2).choose_spec.2.1)
    (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
  rcases hφ e₁ (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2 with ⟨i₁, hi₁, -, hφ₁, hedge₁⟩
  rcases hφ e₂ (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2 with ⟨i₂, -, -, hφ₂, hedge₂⟩
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have hmem : i₁ ∈ (preimageStar W S').erase i₂ := Finset.mem_erase.mpr ⟨hne, hi₁⟩
    rw [← hφ₂, ← hEq, hφ₁] at hmem
    exact Finset.notMem_erase i₁ (preimageStar W S') hmem
  exact Subtype.ext (by rw [hedge₁, hedge₂, hi_eq])

/-- For any vertex `v ≠ centerVertex W S'`, the out-degree of `v` in
`badOIGOrientation W G S' σ₀` is at most `outDegree σ₀ v + 1`. -/
theorem outDegree_badOIGOrientation_le_succ_of_ne [DecidableEq X] {F : Set (X → Bool)}
    {n k : ℕ} {δ : ℝ} (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ)
    (S' : Finset X) (σ₀ : OIGOrientation F S') {v : proj F S'}
    (hv : v ≠ centerVertex W S') :
    outDegree (badOIGOrientation W G S' σ₀) v ≤ outDegree σ₀ v + 1 := by
  let v₀ := centerVertex W S'
  let σ := badOIGOrientation W G S' σ₀
  let outE := Finset.univ.filter fun e : (oneInclusionGraph F S').edgeFinset ↦
    v ∈ (e.1 : Sym2 (proj F S')) ∧ σ.head e ≠ v
  let outE₀ := Finset.univ.filter fun e : (oneInclusionGraph F S').edgeFinset ↦
    v ∈ (e.1 : Sym2 (proj F S')) ∧ σ₀.head e ≠ v
  let inc₀ := Finset.univ.filter fun e : (oneInclusionGraph F S').edgeFinset ↦ e.1 = s(v, v₀)
  have hsub : outE ⊆ outE₀ ∪ inc₀ := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hve, hhead_ne⟩
    rw [Finset.mem_union]
    by_cases hv₀e : v₀ ∈ (e.1 : Sym2 (proj F S'))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ e,
        Sym2.eq_of_ne_mem hv hve hv₀e (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)⟩)
    · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hve, ?_⟩)
      rwa [← badOIGOrientation_head_of_notMem W G S' σ₀ hv₀e]
  have hcard_inc₀ : #inc₀ ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
    Subtype.ext (by rw [(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2])
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hcard_inc₀ (outDegree σ₀ v)))

/-- **Out-degree validity of Algorithm 2**: if the base orientation `σ₀` has maximum out-degree at
most `d` and `#(G.rightNgh (preimageStar W S')) ≤ d`, then `badOIGOrientation W G S' σ₀` has
maximum out-degree at most `d + 1`. -/
theorem maxOutDegree_badOIGOrientation_le [DecidableEq X] {F : Set (X → Bool)} {n k d : ℕ}
    {δ : ℝ} (W : StarSetWitness F (2 * n)) (G : MatchingBipartiteGraph n k δ) (S' : Finset X)
    (σ₀ : OIGOrientation F S') (hσ₀ : maxOutDegree σ₀ ≤ d)
    (hG : #(G.rightNgh (preimageStar W S')) ≤ d) :
    maxOutDegree (badOIGOrientation W G S' σ₀) ≤ d + 1 := by
  rw [maxOutDegree_le_iff]; intro v
  by_cases hv : v = centerVertex W S'
  · subst hv
    exact (outDegree_badOIGOrientation_centerVertex_le W G S' σ₀).trans (hG.trans (Nat.le_succ d))
  · exact (outDegree_badOIGOrientation_le_succ_of_ne W G S' σ₀ hv).trans
      (Nat.add_le_add_right ((outDegree_le_maxOutDegree σ₀ v).trans hσ₀) 1)

/-- The combined global orientation rule across all sample cardinalities `k ∈ {1, ..., n}`:
on subsets `S' ⊆ starFinset W` with `2 ≤ #S' ≤ n + 1`, use `badOIGOrientation` with the matching
bipartite graph `G (#S' - 1)`; on all other finite subsets `S'`, use the base orientation rule
`σ₀ S'`. -/
noncomputable def badGlobalOrientationRule [DecidableEq X] {F : Set (X → Bool)} {n : ℕ}
    {δ : ℝ} (W : StarSetWitness F (2 * n))
    (G : ∀ k : ℕ, MatchingBipartiteGraph n k δ) (σ₀ : OrientationRule F) :
    OrientationRule F :=
  fun S' ↦
    if S' ⊆ starFinset W ∧ 2 ≤ S'.card ∧ S'.card ≤ n + 1 then
      badOIGOrientation W (G (S'.card - 1)) S' (σ₀ S')
    else
      σ₀ S'

theorem badGlobalOrientationRule_of_cond [DecidableEq X] {F : Set (X → Bool)} {n : ℕ}
    {δ : ℝ} (W : StarSetWitness F (2 * n))
    (G : ∀ k : ℕ, MatchingBipartiteGraph n k δ) (σ₀ : OrientationRule F)
    {S' : Finset X} (hsub : S' ⊆ starFinset W) (h2 : 2 ≤ S'.card) (hle : S'.card ≤ n + 1) :
    badGlobalOrientationRule W G σ₀ S' =
      badOIGOrientation W (G (S'.card - 1)) S' (σ₀ S') := by
  simp [badGlobalOrientationRule, hsub, h2, hle]

/-- Global validity of `badGlobalOrientationRule`: if `σ₀` is strictly `d`-valid and each matching
bipartite graph `G k` (`1 ≤ k ≤ n`) has right degrees at most `d`, then
`badGlobalOrientationRule W G σ₀` is a valid orientation rule with uniform out-degree bound
`d + 1`. -/
theorem isValidOrientationRule_badGlobalOrientationRule [DecidableEq X] {F : Set (X → Bool)}
    {n d : ℕ} {δ : ℝ} (W : StarSetWitness F (2 * n))
    (G : ∀ k : ℕ, MatchingBipartiteGraph n k δ) (σ₀ : OrientationRule F)
    (hσ₀ : IsStrictValidOrientationRule F d σ₀)
    (hG : ∀ k ∈ Finset.Icc 1 n, ∀ v ∈ rightVertices n k, #((G k).rightNgh v) ≤ d) :
    IsValidOrientationRule F d (badGlobalOrientationRule W G σ₀) := by
  intro S'; dsimp [badGlobalOrientationRule]; split_ifs with hcond
  · rcases hcond with ⟨hsub, h2, hle⟩
    have hk_mem : S'.card - 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
    have hv_mem : preimageStar W S' ∈ rightVertices n (S'.card - 1) := by
      rw [mem_rightVertices_iff, card_preimageStar_of_subset hsub]; omega
    exact maxOutDegree_badOIGOrientation_le W (G (S'.card - 1)) S' (σ₀ S')
      (hσ₀ S') (hG (S'.card - 1) hk_mem (preimageStar W S') hv_mem)
  · exact (hσ₀ S').trans (Nat.le_succ d)

/-! ### Section 3.7: Prediction Error on Bad Training Sets (Lemma 3.6) and Erratum 1 -/

/-- The family $W_1^k = \{v' \in V_1 : |N(v')| \ge \frac{d}{8\delta}\}$ of high-degree left
vertices in $V_1 = \mathrm{leftVertices}\;n\;k\;\delta$ established by Lemma 3.3. -/
noncomputable def badSetFin (n k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    Finset (Finset (Fin (2 * n))) :=
  (leftVertices n k δ).filter fun v' ↦ (d : ℝ) / (8 * δ) ≤ (#(G.leftNgh v') : ℝ)

theorem badSetFin_def (n k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    badSetFin n k d δ G =
      (leftVertices n k δ).filter (fun v' ↦ (d : ℝ) / (8 * δ) ≤ (#(G.leftNgh v') : ℝ)) := rfl

@[simp, grind =]
theorem mem_badSetFin_iff {n k d : ℕ} {δ : ℝ} {G : MatchingBipartiteGraph n k δ}
    {v' : Finset (Fin (2 * n))} :
    v' ∈ badSetFin n k d δ G ↔
      v' ∈ leftVertices n k δ ∧ (d : ℝ) / (8 * δ) ≤ (#(G.leftNgh v') : ℝ) :=
  Finset.mem_filter

theorem badSetFin_subset_leftVertices (n k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    badSetFin n k d δ G ⊆ leftVertices n k δ := Finset.filter_subset _ _

theorem badSetFin_subset_fixedSizeSubsets (n k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    badSetFin n k d δ G ⊆ fixedSizeSubsets (2 * n) k :=
  (badSetFin_subset_leftVertices n k d δ G).trans (leftVertices_subset_fixedSizeSubsets n k δ)

/-- The family of bad `k`-element training subsets of `starFinset W ⊆ X` corresponding to
`badSetFin n k d δ G`. -/
noncomputable def badTrainingSets [DecidableEq X] {F : Set (X → Bool)} {n : ℕ}
    (W : StarSetWitness F (2 * n)) (k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    Finset (Finset X) :=
  (badSetFin n k d δ G).image fun S₀ ↦ S₀.map W.pts

theorem badTrainingSets_def [DecidableEq X] {F : Set (X → Bool)} {n : ℕ}
    (W : StarSetWitness F (2 * n)) (k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    badTrainingSets W k d δ G = (badSetFin n k d δ G).image (fun S₀ ↦ S₀.map W.pts) := rfl

@[simp, grind =]
theorem mem_badTrainingSets_iff [DecidableEq X] {F : Set (X → Bool)} {n k d : ℕ} {δ : ℝ}
    {W : StarSetWitness F (2 * n)} {G : MatchingBipartiteGraph n k δ} {S : Finset X} :
    S ∈ badTrainingSets W k d δ G ↔
      ∃ S₀ ∈ badSetFin n k d δ G, S₀.map W.pts = S := Finset.mem_image

/-- Pointwise characterization of prediction errors on `starFinset W`: for any `k`-element index
subset `S₀ ∈ fixedSizeSubsets (2 * n) k` with `1 ≤ k ≤ n` and any `i : Fin (2 * n)`, the
one-inclusion graph predictor using `badGlobalOrientationRule W G σ₀` on `S = S₀.map W.pts`
misclassifies `W.pts i` relative to `W.center` if and only if `insert i S₀ ∈ (G k).leftNgh S₀`. -/
theorem oigPredict_badGlobalOrientationRule_ne_iff [DecidableEq X] {F : Set (X → Bool)}
    {n k : ℕ} {δ : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (W : StarSetWitness F (2 * n))
    (G : ∀ j : ℕ, MatchingBipartiteGraph n j δ) (σ₀ : OrientationRule F)
    {S₀ : Finset (Fin (2 * n))} (hS₀ : S₀ ∈ fixedSizeSubsets (2 * n) k) (i : Fin (2 * n)) :
    oigPredict F (badGlobalOrientationRule W G σ₀) (S₀.map W.pts) W.center (W.pts i) ≠
        W.center (W.pts i) ↔
      insert i S₀ ∈ (G k).leftNgh S₀ := by
  have hS₀_card : S₀.card = k := mem_fixedSizeSubsets_iff.mp hS₀
  by_cases hi : i ∈ S₀
  · have hpts_mem : W.pts i ∈ S₀.map W.pts := Finset.mem_map_of_mem W.pts hi
    rw [oigPredict_of_mem _ W.center hpts_mem, ne_self_iff_false, false_iff,
      Finset.insert_eq_of_mem hi]
    intro hmem
    have hcard : S₀.card = k + 1 := mem_rightVertices_iff.mp (Finset.mem_filter.mp hmem).1
    omega
  · have hpts_notMem : W.pts i ∉ S₀.map W.pts := by simpa using hi
    have halt := extLabel_map_center_not_mem_proj W S₀ i
    rw [oigPredict_ne_iff_head_eq_alt (badGlobalOrientationRule W G σ₀)
      W.center_mem hpts_notMem halt]
    let S' : Finset X := insert (W.pts i) (S₀.map W.pts)
    have hS'_eq : S' = (insert i S₀).map W.pts := (Finset.map_insert W.pts i S₀).symm
    have hS'_sub : S' ⊆ starFinset W := by
      rw [hS'_eq, starFinset_def]; exact Finset.map_subset_map.mpr (Finset.subset_univ _)
    have hS'_card : S'.card = k + 1 := by
      rw [hS'_eq, Finset.card_map, Finset.card_insert_of_notMem hi, hS₀_card]
    have hsub1 : S'.card - 1 = k := by omega
    have hrule :
        badGlobalOrientationRule W G σ₀ S' = badOIGOrientation W (G k) S' (σ₀ S') := by
      rw [badGlobalOrientationRule_of_cond W G σ₀ hS'_sub (by omega) (by omega), hsub1]
    have hpre : preimageStar W S' = insert i S₀ := by rw [hS'_eq, preimageStar_map]
    have hi_pre : i ∈ preimageStar W S' := hpre ▸ Finset.mem_insert_self i S₀
    have herase : (preimageStar W S').erase i = S₀ := by rw [hpre, Finset.erase_insert hi]
    have halt_eq :
        (⟨extLabel (S₀.map W.pts) W.center (W.pts i) (!W.center (W.pts i)), halt⟩ :
          proj F S') = leafVertex W S' i :=
      Subtype.ext (restrictToFinset_insert_pts_leaf W S₀ i).symm
    have hedge_eq :
        (oigQueryEdge W.center_mem halt).1 = s(centerVertex W S', leafVertex W S' i) := by
      change s(centerVertex W S', ⟨extLabel (S₀.map W.pts) W.center (W.pts i)
        (!W.center (W.pts i)), halt⟩) = s(centerVertex W S', leafVertex W S' i)
      rw [halt_eq]
    change ((badGlobalOrientationRule W G σ₀ S').head (oigQueryEdge W.center_mem halt) =
      ⟨extLabel (S₀.map W.pts) W.center (W.pts i) (!W.center (W.pts i)), halt⟩) ↔
      insert i S₀ ∈ (G k).leftNgh S₀
    rw [hrule, halt_eq,
      badOIGOrientation_head_eq_leafVertex_iff W (G k) (σ₀ S') hi_pre hedge_eq,
      herase, hpre]
    have hrv : insert i S₀ ∈ rightVertices n k := by
      rw [mem_rightVertices_iff, Finset.card_insert_of_notMem hi, hS₀_card]
    exact (mem_leftNgh_iff (G k) hrv).symm

theorem card_filter_starFinset_oigPredict_ne [DecidableEq X] {F : Set (X → Bool)}
    {n k : ℕ} {δ : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (W : StarSetWitness F (2 * n))
    (G : ∀ j : ℕ, MatchingBipartiteGraph n j δ) (σ₀ : OrientationRule F)
    {S₀ : Finset (Fin (2 * n))} (hS₀ : S₀ ∈ fixedSizeSubsets (2 * n) k) :
    #((starFinset W).filter fun x ↦
        oigPredict F (badGlobalOrientationRule W G σ₀) (S₀.map W.pts) W.center x ≠
          W.center x) =
      #((G k).leftNgh S₀) := by
  have hS₀_card : S₀.card = k := mem_fixedSizeSubsets_iff.mp hS₀
  let h := oigPredict F (badGlobalOrientationRule W G σ₀) (S₀.map W.pts) W.center
  have hmap :
      #((starFinset W).filter fun x ↦ h x ≠ W.center x) =
        #(Finset.univ.filter fun i : Fin (2 * n) ↦ insert i S₀ ∈ (G k).leftNgh S₀) := by
    rw [starFinset_def, Finset.filter_map, Finset.card_map]
    exact congr_arg Finset.card (Finset.filter_congr fun i _ ↦
      oigPredict_badGlobalOrientationRule_ne_iff hk1 hkn W G σ₀ hS₀ i)
  rw [hmap]
  refine Finset.card_bij (fun i _ ↦ insert i S₀)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) ?_ ?_
  · intro i₁ hi₁ i₂ _ hEq
    have hmem₁ : insert i₁ S₀ ∈ (G k).leftNgh S₀ := (Finset.mem_filter.mp hi₁).2
    have hcard₁ : (insert i₁ S₀).card = k + 1 :=
      mem_rightVertices_iff.mp (Finset.mem_filter.mp hmem₁).1
    have hi₁_not : i₁ ∉ S₀ := fun hi₁S₀ ↦ by
      rw [Finset.insert_eq_of_mem hi₁S₀, hS₀_card] at hcard₁; omega
    exact (Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self i₁ S₀)).resolve_right hi₁_not
  · intro v hv
    have hv_cand : v ∈ candidateRightNeighbors n k S₀ :=
      leftNgh_subset_candidateRightNeighbors (G k) S₀ hv
    rcases (mem_candidateRightNeighbors_iff.mp hv_cand).2 with ⟨i, hiv, hS₀_eq⟩
    have hins : insert i S₀ = v := by rw [hS₀_eq, Finset.insert_erase hiv]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hins.symm ▸ hv⟩, hins⟩

/-- Exact prediction error of `oigPredict` with `badGlobalOrientationRule W G σ₀` on
`S = S₀.map W.pts` under the uniform distribution `Measure.uniformOfFinset (starFinset W)`. -/
theorem predError_badGlobalOrientationRule_eq [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {n k : ℕ} {δ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (W : StarSetWitness F (2 * n))
    (G : ∀ j : ℕ, MatchingBipartiteGraph n j δ) (σ₀ : OrientationRule F)
    {S₀ : Finset (Fin (2 * n))} (hS₀ : S₀ ∈ fixedSizeSubsets (2 * n) k) :
    predError (Measure.uniformOfFinset (starFinset W)) W.center
      (oigPredict F (badGlobalOrientationRule W G σ₀) (S₀.map W.pts) W.center) =
      (#((G k).leftNgh S₀) : ℝ) / (2 * (n : ℝ)) := by
  rw [predError_uniformOfFinset,
    card_filter_starFinset_oigPredict_ne hk1 hkn W G σ₀ hS₀,
    card_starFinset, Nat.cast_mul, Nat.cast_ofNat]

/-- **Lower bound on prediction error for bad training sets**: for any training set
`S ∈ badTrainingSets W k d δ (G k)` (`1 ≤ k ≤ n`), the one-inclusion graph predictor using
`badGlobalOrientationRule W G σ₀` has prediction error at least
`c₃Const * d / (δ * n) = (1 / 16) * (d / (δ * n))` under the uniform distribution on
`starFinset W`. -/
theorem predError_badGlobalOrientationRule_ge [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {n k d : ℕ} {δ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (W : StarSetWitness F (2 * n)) (G : ∀ j : ℕ, MatchingBipartiteGraph n j δ)
    (σ₀ : OrientationRule F) {S : Finset X}
    (hS : S ∈ badTrainingSets W k d δ (G k)) :
    c₃Const * (d : ℝ) / (δ * (n : ℝ)) ≤
      predError (Measure.uniformOfFinset (starFinset W)) W.center
        (oigPredict F (badGlobalOrientationRule W G σ₀) S W.center) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkn))
  rcases mem_badTrainingSets_iff.mp hS with ⟨S₀, hS₀_bad, rfl⟩
  rcases mem_badSetFin_iff.mp hS₀_bad with ⟨hS₀_left, hdeg⟩
  have hS₀_fixed : S₀ ∈ fixedSizeSubsets (2 * n) k :=
    leftVertices_subset_fixedSizeSubsets n k δ hS₀_left
  rw [predError_badGlobalOrientationRule_eq hk1 hkn W G σ₀ hS₀_fixed, c₃Const_eq]
  have hdiv : ((d : ℝ) / (8 * δ)) / (2 * (n : ℝ)) ≤ (#((G k).leftNgh S₀) : ℝ) / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_right hdeg (by positivity)
  have hEq : (1 / 16 : ℝ) * (d : ℝ) / (δ * (n : ℝ)) = ((d : ℝ) / (8 * δ)) / (2 * (n : ℝ)) := by
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hδ_ne, hn_ne]; ring
  linarith

/-- The literal set $W_{1,\mathrm{lit}}^k = \{v' \in V_1 : |N(v')| \ge \frac{d}{8 \delta n}\}$
written in `construction.tex:166` with an extra factor of `n` in the degree threshold
denominator. -/
noncomputable def badSetFinLiteral (n k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    Finset (Finset (Fin (2 * n))) :=
  (leftVertices n k δ).filter fun v' ↦ (d : ℝ) / (8 * δ * (n : ℝ)) ≤ (#(G.leftNgh v') : ℝ)

theorem badSetFinLiteral_def (n k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    badSetFinLiteral n k d δ G =
      (leftVertices n k δ).filter
        (fun v' ↦ (d : ℝ) / (8 * δ * (n : ℝ)) ≤ (#(G.leftNgh v') : ℝ)) := rfl

@[simp, grind =]
theorem mem_badSetFinLiteral_iff {n k d : ℕ} {δ : ℝ} {G : MatchingBipartiteGraph n k δ}
    {v' : Finset (Fin (2 * n))} :
    v' ∈ badSetFinLiteral n k d δ G ↔
      v' ∈ leftVertices n k δ ∧ (d : ℝ) / (8 * δ * (n : ℝ)) ≤ (#(G.leftNgh v') : ℝ) :=
  Finset.mem_filter

/-- The family of `k`-element training subsets of `starFinset W ⊆ X` corresponding to the literal
set `badSetFinLiteral n k d δ G`. -/
noncomputable def badTrainingSetsLiteral [DecidableEq X] {F : Set (X → Bool)} {n : ℕ}
    (W : StarSetWitness F (2 * n)) (k d : ℕ) (δ : ℝ) (G : MatchingBipartiteGraph n k δ) :
    Finset (Finset X) :=
  (badSetFinLiteral n k d δ G).image fun S₀ ↦ S₀.map W.pts

@[simp, grind =]
theorem mem_badTrainingSetsLiteral_iff [DecidableEq X] {F : Set (X → Bool)} {n k d : ℕ} {δ : ℝ}
    {W : StarSetWitness F (2 * n)} {G : MatchingBipartiteGraph n k δ} {S : Finset X} :
    S ∈ badTrainingSetsLiteral W k d δ G ↔
      ∃ S₀ ∈ badSetFinLiteral n k d δ G, S₀.map W.pts = S := Finset.mem_image

/-- Sharp lower bound under the literal definition `badTrainingSetsLiteral`: any
`S ∈ badTrainingSetsLiteral W k d δ (G k)` has prediction error at least
`c₃Const * d / (δ * n ^ 2) = (1 / 16) * (d / (δ * n ^ 2))`. -/
theorem predError_badGlobalOrientationRule_ge_of_mem_badTrainingSetsLiteral
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {F : Set (X → Bool)} {n k d : ℕ} {δ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (W : StarSetWitness F (2 * n)) (G : ∀ j : ℕ, MatchingBipartiteGraph n j δ)
    (σ₀ : OrientationRule F) {S : Finset X}
    (hS : S ∈ badTrainingSetsLiteral W k d δ (G k)) :
    c₃Const * (d : ℝ) / (δ * (n : ℝ) ^ 2) ≤
      predError (Measure.uniformOfFinset (starFinset W)) W.center
        (oigPredict F (badGlobalOrientationRule W G σ₀) S W.center) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkn))
  rcases mem_badTrainingSetsLiteral_iff.mp hS with ⟨S₀, hS₀_bad, rfl⟩
  rcases mem_badSetFinLiteral_iff.mp hS₀_bad with ⟨hS₀_left, hdeg⟩
  have hS₀_fixed : S₀ ∈ fixedSizeSubsets (2 * n) k :=
    leftVertices_subset_fixedSizeSubsets n k δ hS₀_left
  rw [predError_badGlobalOrientationRule_eq hk1 hkn W G σ₀ hS₀_fixed, c₃Const_eq]
  have hdiv : ((d : ℝ) / (8 * δ * (n : ℝ))) / (2 * (n : ℝ)) ≤
      (#((G k).leftNgh S₀) : ℝ) / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_right hdeg (by positivity)
  have hEq : (1 / 16 : ℝ) * (d : ℝ) / (δ * (n : ℝ) ^ 2) =
      ((d : ℝ) / (8 * δ * (n : ℝ))) / (2 * (n : ℝ)) := by
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hδ_ne, hn_ne]; ring
  linarith

/-! #### Counterexample for Erratum 1 (`badTrainingSetsLiteral` vs `c₃Const * d / (δ * n)`) -/

private lemma card_vtSlice_one_le_one (n : ℕ) (a : Fin (2 * n + 1)) :
    #(vtSlice n 1 a) ≤ 1 := by
  refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ ↦ ?_
  rcases mem_vtSlice_iff.mp hS₁ with ⟨hsyn₁, hcard₁⟩
  rcases mem_vtSlice_iff.mp hS₂ with ⟨hsyn₂, hcard₂⟩
  rcases Finset.card_eq_one.mp hcard₁ with ⟨i₁, rfl⟩
  rcases Finset.card_eq_one.mp hcard₂ with ⟨i₂, rfl⟩
  have hw₁ : vtSyndrome (2 * n) {i₁} = i₁.1 + 1 := by
    rw [vtSyndrome_def, vtWeight_def, Finset.sum_singleton]; exact Nat.mod_eq_of_lt (by omega)
  have hw₂ : vtSyndrome (2 * n) {i₂} = i₂.1 + 1 := by
    rw [vtSyndrome_def, vtWeight_def, Finset.sum_singleton]; exact Nat.mod_eq_of_lt (by omega)
  have hval : i₁ = i₂ := by ext; omega
  rw [hval]

private lemma card_leftVertices_one_le_numTopSlices (n : ℕ) (δ : ℝ) :
    #(leftVertices n 1 δ) ≤ numTopSlices n δ := by
  let I := Finset.univ.filter fun i : Fin (2 * n + 1) ↦ i.1 < numTopSlices n δ
  rw [card_leftVertices_eq_sum]
  calc
    ∑ i ∈ I, #(sortedVtSlice n 1 i)
        ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum fun i _ ↦
          card_vtSlice_one_le_one n (vtSliceSortPerm n 1 i)
    _ = #I := by simp
    _ ≤ numTopSlices n δ := by
      have hsub : I.image Fin.val ⊆ Finset.range (numTopSlices n δ) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      rw [← Finset.card_image_of_injective I Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by simp)

/-- Counterexample for Erratum 1 (`construction.tex:166`): on any hypothesis class `F` (such as
`indicatorClassInt` with `d = 1`), for any `n ≥ 1` and `δ ∈ (c₁Const * 1 / n, c₂Const)`, any star
set witness `W : StarSetWitness F (2 * n)`, and any base orientation rule `σ₀`, there exists a
family of matching bipartite graphs `G : ∀ j : ℕ, MatchingBipartiteGraph n j δ` such that `G 1`
satisfies both conclusions of Lemma 3.3 (`∀ v ∈ rightVertices n 1, #((G 1).rightNgh v) ≤ 1` and
`(3 / 4) * #(leftVertices n 1 δ) ≤ #(badSetFin n 1 1 δ (G 1))`), while there is a training set
`S ∈ badTrainingSetsLiteral W 1 1 δ (G 1)` whose prediction error is strictly less than
`c₃Const * 1 / (δ * n)`. -/
theorem exists_counterexample_badTrainingSetsLiteral_lt [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ_low : c₁Const * (1 : ℝ) / (n : ℝ) < δ) (hδ_high : δ < c₂Const)
    (W : StarSetWitness F (2 * n)) (σ₀ : OrientationRule F) :
    ∃ (G : ∀ j : ℕ, MatchingBipartiteGraph n j δ) (S : Finset X),
      (∀ v ∈ rightVertices n 1, #((G 1).rightNgh v) ≤ 1) ∧
      ((3 : ℝ) / 4) * (#(leftVertices n 1 δ) : ℝ) ≤ (#(badSetFin n 1 1 δ (G 1)) : ℝ) ∧
      S ∈ badTrainingSetsLiteral W 1 1 δ (G 1) ∧
      predError (Measure.uniformOfFinset (starFinset W)) W.center
        (oigPredict F (badGlobalOrientationRule W G σ₀) S W.center) <
        c₃Const * (1 : ℝ) / (δ * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [c₁Const_eq] at hδ_low; rw [c₂Const_eq] at hδ_high
  have h2_lt_δn : 2 < δ * (n : ℝ) := by have h := (div_lt_iff₀ hn_pos).mp hδ_low; linarith
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_low
  have hnumTop_le_real : (numTopSlices n δ : ℝ) ≤ 6 * δ * (n : ℝ) := by
    rw [numTopSlices_def, Nat.cast_mul, Nat.cast_ofNat]
    have hceil_lt : (⌈δ * (n : ℝ)⌉₊ : ℝ) < δ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hnumTop_le_n : numTopSlices n δ ≤ n := by
    have hlt : (numTopSlices n δ : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast le_of_lt hlt
  have hslice_le : numTopSlices n δ ≤ 2 * n + 1 := by omega
  have hleft_ge : 4 ≤ (#(leftVertices n 1 δ) : ℝ) := by
    have hge := card_leftVertices_ge n 1 δ hn hslice_le
    rw [card_fixedSizeSubsets, Nat.choose_one_right, Nat.cast_mul, Nat.cast_ofNat] at hge
    nlinarith
  have hleft_nonempty : (leftVertices n 1 δ).Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (#(leftVertices n 1 δ) : ℝ) := by linarith
    exact_mod_cast hpos
  let G₀ : MatchingBipartiteGraph n 1 δ :=
    { rightNgh := fun v ↦
        if #(candidateLeftNeighbors n 1 δ v) ≤ 1 then candidateLeftNeighbors n 1 δ v else ∅
      rightNgh_subset := fun v _ ↦ by
        split_ifs
        · exact Subset.rfl
        · exact Finset.empty_subset _ }
  have hG₀_deg : ∀ v' ∈ leftVertices n 1 δ, n ≤ #(G₀.leftNgh v') := by
    intro v' hv'
    rcases Finset.card_eq_one.mp
      (mem_fixedSizeSubsets_iff.mp (leftVertices_subset_fixedSizeSubsets n 1 δ hv')) with ⟨i, rfl⟩
    let U₁ := Finset.univ.filter fun j : Fin (2 * n) ↦
      ({j} : Finset (Fin (2 * n))) ∈ leftVertices n 1 δ
    let U₀ := Finset.univ.filter fun j : Fin (2 * n) ↦
      ({j} : Finset (Fin (2 * n))) ∉ leftVertices n 1 δ
    have hU₁_le : #U₁ ≤ numTopSlices n δ :=
      (Finset.card_le_card_of_injOn (fun j : Fin (2 * n) ↦ ({j} : Finset (Fin (2 * n))))
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ hEq ↦ Finset.singleton_injective hEq)).trans
        (card_leftVertices_one_le_numTopSlices n δ)
    have hU_sum : #U₁ + #U₀ = 2 * n := by
      dsimp [U₁, U₀]; rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
    refine (by omega : n ≤ #U₀).trans (Finset.card_le_card_of_injOn
      (fun j : Fin (2 * n) ↦ ({i, j} : Finset (Fin (2 * n))))
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ _ hEq ↦ ?_))
    · have hj_not : ({j} : Finset (Fin (2 * n))) ∉ leftVertices n 1 δ :=
        (Finset.mem_filter.mp hj).2
      have hji : i ≠ j := fun h ↦ hj_not (h ▸ hv')
      have hrv : ({i, j} : Finset (Fin (2 * n))) ∈ rightVertices n 1 := by
        rw [mem_rightVertices_iff, Finset.card_pair hji]
      have hcand_sub : candidateLeftNeighbors n 1 δ {i, j} ⊆ {{i}} := by
        intro u hu
        rcases mem_candidateLeftNeighbors_iff.mp hu with ⟨hu_left, hcov⟩
        rcases Finset.card_eq_one.mp
          (mem_fixedSizeSubsets_iff.mp (leftVertices_subset_fixedSizeSubsets n 1 δ hu_left)) with
          ⟨x, rfl⟩
        rw [Finset.mem_singleton]
        rcases Finset.mem_insert.mp (hcov.subset (Finset.mem_singleton_self x)) with rfl | hxj
        · rfl
        · rw [Finset.mem_singleton.mp hxj] at hu_left; exact False.elim (hj_not hu_left)
      have hcand_le : #(candidateLeftNeighbors n 1 δ {i, j}) ≤ 1 :=
        (Finset.card_le_card hcand_sub).trans (by simp)
      have hi_cand : {i} ∈ candidateLeftNeighbors n 1 δ {i, j} := by
        rw [mem_candidateLeftNeighbors_iff]
        refine ⟨hv', j, by simp, ?_⟩
        ext x; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h ↦ ⟨h ▸ hji, Or.inl h⟩, fun ⟨hne, h⟩ ↦ h.resolve_right hne⟩
      change ({i, j} : Finset (Fin (2 * n))) ∈ G₀.leftNgh {i}
      rw [mem_leftNgh_iff G₀ hrv]
      simp only [G₀, hcand_le, ↓reduceIte, hi_cand]
    · have hj₁_not : ({j₁} : Finset (Fin (2 * n))) ∉ leftVertices n 1 δ :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
      change ({i, j₁} : Finset (Fin (2 * n))) = {i, j₂} at hEq
      have hmem : j₁ ∈ ({i, j₂} : Finset (Fin (2 * n))) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left (fun h ↦ hj₁_not (h ▸ hv'))
  rcases hleft_nonempty with ⟨v₀', hv₀'_left⟩
  rcases Finset.card_pos.mp
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (hn.trans (hG₀_deg v₀' hv₀'_left))) with ⟨v₁, hv₁_mem⟩
  let G₁ : MatchingBipartiteGraph n 1 δ :=
    { rightNgh := fun v ↦ if v = v₁ then G₀.rightNgh v else (G₀.rightNgh v).erase v₀'
      rightNgh_subset := fun v hv ↦ by
        split_ifs
        · exact G₀.rightNgh_subset v hv
        · exact (Finset.erase_subset _ _).trans (G₀.rightNgh_subset v hv) }
  have hG₁_right : ∀ v ∈ rightVertices n 1, #(G₁.rightNgh v) ≤ 1 := by
    intro v _
    have hG₀_v : #(G₀.rightNgh v) ≤ 1 := by
      dsimp [G₀]; split_ifs with h
      · exact h
      · simp
    dsimp [G₁]; split_ifs
    · exact hG₀_v
    · exact Finset.card_erase_le.trans hG₀_v
  have hG₁_v₀' : G₁.leftNgh v₀' = {v₁} := by
    ext v; simp only [leftNgh, G₁, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun h ↦ ?_⟩
    · split_ifs at hmem with hv
      · exact hv
      · exact False.elim (Finset.notMem_erase v₀' (G₀.rightNgh v) hmem)
    · subst h
      rcases Finset.mem_filter.mp hv₁_mem with ⟨hv₁_rv, hv₁_ngh⟩
      simp [hv₁_rv, hv₁_ngh]
  have hG₁_other : ∀ v' ∈ (leftVertices n 1 δ).erase v₀', G₁.leftNgh v' = G₀.leftNgh v' := by
    intro v' hv'
    have hne : v' ≠ v₀' := (Finset.mem_erase.mp hv').1
    ext v; simp only [leftNgh, G₁, Finset.mem_filter]
    by_cases hv : v = v₁ <;> simp [hv, hne]
  have hG₁_bad_sub : (leftVertices n 1 δ).erase v₀' ⊆ badSetFin n 1 1 δ G₁ := by
    intro v' hv'
    rw [mem_badSetFin_iff, Nat.cast_one, hG₁_other v' hv']
    refine ⟨Finset.mem_of_mem_erase hv', ?_⟩
    have hdeg_n : (n : ℝ) ≤ (#(G₀.leftNgh v') : ℝ) := by
      exact_mod_cast hG₀_deg v' (Finset.mem_of_mem_erase hv')
    have hthresh : (1 : ℝ) / (8 * δ) ≤ (n : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
    exact hthresh.trans hdeg_n
  have hG₁_bad_card :
      ((3 : ℝ) / 4) * (#(leftVertices n 1 δ) : ℝ) ≤ (#(badSetFin n 1 1 δ G₁) : ℝ) := by
    have h1 : (#((leftVertices n 1 δ).erase v₀') : ℝ) + 1 = (#(leftVertices n 1 δ) : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hv₀'_left
    have h2 : (#((leftVertices n 1 δ).erase v₀') : ℝ) ≤ (#(badSetFin n 1 1 δ G₁) : ℝ) := by
      exact_mod_cast Finset.card_le_card hG₁_bad_sub
    linarith
  have hv₀'_lit : v₀' ∈ badSetFinLiteral n 1 1 δ G₁ := by
    rw [mem_badSetFinLiteral_iff, hG₁_v₀', Finset.card_singleton, Nat.cast_one]
    exact ⟨hv₀'_left, by rw [div_le_iff₀ (by positivity)]; linarith⟩
  let G : ∀ j : ℕ, MatchingBipartiteGraph n j δ :=
    fun j ↦ if h : j = 1 then h ▸ G₁ else ⟨fun _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _⟩
  have hG1 : G 1 = G₁ := by simp [G]
  refine ⟨G, v₀'.map W.pts, hG1 ▸ hG₁_right, hG1 ▸ hG₁_bad_card, ?_, ?_⟩
  · rw [hG1, mem_badTrainingSetsLiteral_iff]; exact ⟨v₀', hv₀'_lit, rfl⟩
  · rw [predError_badGlobalOrientationRule_eq le_rfl hn W G σ₀
      (leftVertices_subset_fixedSizeSubsets n 1 δ hv₀'_left),
      hG1, hG₁_v₀', Finset.card_singleton, Nat.cast_one, c₃Const_eq]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-! ### Section 3.8: Main High-Probability Lower Bound (Theorem 1.1) -/

theorem isProbabilityMeasure_uniformOfFinset [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Finset X} (hA : A.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset A) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hA.card_ne_zero) (ENNReal.natCast_ne_top #A)

private lemma measurableSet_singleton_pi [MeasurableSpace X] [MeasurableSingletonClass X]
    {n : ℕ} (barS : Fin n → X) :
    MeasurableSet ({barS} : Set (Fin n → X)) := by
  have hset : ({barS} : Set (Fin n → X)) = Set.univ.pi (fun i : Fin n ↦ ({barS i} : Set X)) := by
    ext y; simp [funext_iff]
  rw [hset]; exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (barS i)

private lemma measure_pi_uniformOfFinset_singleton [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Finset X} (hA : A.Nonempty) {n : ℕ} {barS : Fin n → X}
    (hbarS : barS ∈ Fintype.piFinset (fun _ : Fin n ↦ A)) :
    (Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset A)) {barS} =
      ((#A : ℝ≥0∞)⁻¹) ^ n := by
  let _ : IsProbabilityMeasure (Measure.uniformOfFinset A) :=
    isProbabilityMeasure_uniformOfFinset hA
  have hset : ({barS} : Set (Fin n → X)) = Set.univ.pi (fun i : Fin n ↦ ({barS i} : Set X)) := by
    ext y; simp [funext_iff]
  rw [hset, Measure.pi_pi]
  have hcoord : ∀ i : Fin n, Measure.uniformOfFinset A {barS i} = (#A : ℝ≥0∞)⁻¹ :=
    fun i ↦ Measure.uniformOfFinset_apply_singleton_of_mem (Fintype.mem_piFinset.mp hbarS i)
  simp [hcoord]

private lemma measure_pi_uniformOfFinset_finset_subset [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Finset X} (hA : A.Nonempty) {n : ℕ}
    {B : Finset (Fin n → X)} (hB : B ⊆ Fintype.piFinset (fun _ : Fin n ↦ A)) :
    (Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset A)) (B : Set (Fin n → X)) =
      (#B : ℝ≥0∞) * ((#A : ℝ≥0∞)⁻¹) ^ n := by
  have hU : (B : Set (Fin n → X)) = ⋃ barS ∈ B, ({barS} : Set (Fin n → X)) := by ext y; simp
  rw [hU, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton_pi x)]
  rw [Finset.sum_congr rfl fun barS hbarS ↦
    measure_pi_uniformOfFinset_singleton hA (hB hbarS)]
  simp

theorem measureReal_pi_uniformOfFinset_ge [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Finset X} (hA : A.Nonempty) {n : ℕ} {E : Set (Fin n → X)}
    {B : Finset (Fin n → X)} (hB_sub : B ⊆ Fintype.piFinset (fun _ : Fin n ↦ A))
    (hBE : (B : Set (Fin n → X)) ⊆ E) :
    (#B : ℝ) / ((#A : ℝ) ^ n) ≤
      (Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset A)).real E := by
  let _ : IsProbabilityMeasure (Measure.uniformOfFinset A) :=
    isProbabilityMeasure_uniformOfFinset hA
  refine le_trans ?_ (measureReal_mono hBE)
  rw [measureReal_def, measure_pi_uniformOfFinset_finset_subset hA hB_sub,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_pow, ← div_eq_mul_inv]

theorem measureReal_pi_uniformOfFinset_le [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Finset X} (hA : A.Nonempty) {n : ℕ} {E : Set (Fin n → X)}
    {B : Finset (Fin n → X)} (hB_sub : B ⊆ Fintype.piFinset (fun _ : Fin n ↦ A))
    (hEB : ∀ barS ∈ Fintype.piFinset (fun _ : Fin n ↦ A), barS ∈ E → barS ∈ B) :
    (Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset A)).real E ≤
      (#B : ℝ) / ((#A : ℝ) ^ n) := by
  let P := Measure.uniformOfFinset A
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOfFinset hA
  let Pn := Measure.pi (fun _ : Fin n ↦ P)
  let Ω_n := Fintype.piFinset (fun _ : Fin n ↦ A)
  have hΩ_meas : MeasurableSet (Ω_n : Set (Fin n → X)) := by
    have hU : (Ω_n : Set (Fin n → X)) = ⋃ barS ∈ Ω_n, ({barS} : Set (Fin n → X)) := by
      ext y; simp
    rw [hU]; exact Ω_n.measurableSet_biUnion fun x _ ↦ measurableSet_singleton_pi x
  have hApow_ne : (#A : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hA.card_ne_zero)
  have hApow_top : (#A : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top #A)
  have hΩ_prob : Pn (Ω_n : Set (Fin n → X)) = 1 := by
    rw [measure_pi_uniformOfFinset_finset_subset hA Subset.rfl]
    have hcard : #Ω_n = (#A) ^ n := by simp [Ω_n]
    rw [hcard, Nat.cast_pow, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel hApow_ne hApow_top]
  have hcompl_zero : Pn ((Ω_n : Set (Fin n → X))ᶜ) = 0 := by
    rw [measure_compl hΩ_meas (measure_ne_top Pn _), measure_univ, hΩ_prob, tsub_self]
  have hE_sub : E ⊆ (B : Set (Fin n → X)) ∪ (Ω_n : Set (Fin n → X))ᶜ := fun barS hbarS ↦ by
    by_cases hmem : barS ∈ Ω_n
    · exact Or.inl (hEB barS hmem hbarS)
    · exact Or.inr hmem
  have hle_ennreal : Pn E ≤ Pn (B : Set (Fin n → X)) :=
    (measure_mono hE_sub).trans
      ((measure_union_le _ _).trans (by rw [hcompl_zero, add_zero]))
  refine (ENNReal.toReal_mono (measure_ne_top Pn _) hle_ennreal).trans ?_
  rw [measure_pi_uniformOfFinset_finset_subset hA hB_sub,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_pow, ← div_eq_mul_inv]

/-! #### Conditional Uniformity of `sampleSet` on `fixedSizeSubsets` -/

private lemma exists_perm_map_eq_of_mem_fixedSizeSubsets {m k : ℕ}
    {S₁ S₂ : Finset (Fin m)} (hS₁ : S₁ ∈ fixedSizeSubsets m k)
    (hS₂ : S₂ ∈ fixedSizeSubsets m k) :
    ∃ π : Equiv.Perm (Fin m), S₁.map π.toEmbedding = S₂ := by
  have hcard₁ : Fintype.card {i : Fin m // i ∈ S₁} = Fintype.card {i : Fin m // i ∈ S₂} := by
    simp [mem_fixedSizeSubsets_iff.mp hS₁, mem_fixedSizeSubsets_iff.mp hS₂]
  have hcard₂ : Fintype.card {i : Fin m // i ∉ S₁} = Fintype.card {i : Fin m // i ∉ S₂} := by
    simp [Fintype.card_subtype_compl, mem_fixedSizeSubsets_iff.mp hS₁,
      mem_fixedSizeSubsets_iff.mp hS₂]
  let e₁ : {i : Fin m // i ∈ S₁} ≃ {i : Fin m // i ∈ S₂} := Fintype.equivOfCardEq hcard₁
  let e₂ : {i : Fin m // i ∉ S₁} ≃ {i : Fin m // i ∉ S₂} := Fintype.equivOfCardEq hcard₂
  let π : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ if h : i ∈ S₁ then (e₁ ⟨i, h⟩).1 else (e₂ ⟨i, h⟩).1
      invFun := fun j ↦ if h : j ∈ S₂ then (e₁.symm ⟨j, h⟩).1 else (e₂.symm ⟨j, h⟩).1
      left_inv := fun i ↦ by by_cases h : i ∈ S₁ <;> simp [h, (e₁ _).2, (e₂ _).2]
      right_inv := fun j ↦ by by_cases h : j ∈ S₂ <;> simp [h, (e₁.symm _).2, (e₂.symm _).2] }
  refine ⟨π, ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun hy ↦ ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩⟩
  · subst h; simp only [π, Equiv.coe_fn_mk, hx, ↓reduceDIte, (e₁ ⟨x, hx⟩).2]
  · simp [π, (e₁.symm ⟨y, hy⟩).2]

private lemma card_filter_sampleSet_eq_of_mem_fixedSizeSubsets {n m k : ℕ}
    {S₁ S₂ : Finset (Fin m)} (hS₁ : S₁ ∈ fixedSizeSubsets m k)
    (hS₂ : S₂ ∈ fixedSizeSubsets m k) :
    #(Finset.univ.filter fun u : Fin n → Fin m ↦ sampleSet u = S₁) =
      #(Finset.univ.filter fun u : Fin n → Fin m ↦ sampleSet u = S₂) := by
  rcases exists_perm_map_eq_of_mem_fixedSizeSubsets hS₁ hS₂ with ⟨π, hπ⟩
  have hsample_comp :
      ∀ u : Fin n → Fin m, sampleSet (π ∘ u) = (sampleSet u).map π.toEmbedding := by
    intro u; ext y
    simp only [mem_sampleSet_iff, Finset.mem_map, Equiv.toEmbedding_apply, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨u a, ⟨a, rfl⟩, ha⟩, fun ⟨x, ⟨a, ha⟩, hx⟩ ↦ ⟨a, ha ▸ hx⟩⟩
  refine Finset.card_bij (fun u _ ↦ π ∘ u)
    (fun u hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hsample_comp, (Finset.mem_filter.mp hu).2, hπ]⟩)
    (fun _ _ _ _ hEq ↦ funext fun j ↦ π.injective (congr_fun hEq j)) ?_
  intro v hv
  have hv_eq : sampleSet v = S₂ := (Finset.mem_filter.mp hv).2
  refine ⟨π.symm ∘ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by funext j; simp⟩
  apply Finset.map_injective π.toEmbedding
  rw [← hsample_comp (π.symm ∘ v), hπ, ← hv_eq]
  congr 1; funext j; simp

theorem card_filter_sampleSet_mem_mul_fixedSizeSubsets {n m k : ℕ}
    {W_k : Finset (Finset (Fin m))} (hW : W_k ⊆ fixedSizeSubsets m k) :
    #(Finset.univ.filter fun u : Fin n → Fin m ↦ sampleSet u ∈ W_k) *
        #(fixedSizeSubsets m k) =
      #W_k * #(Finset.univ.filter fun u : Fin n → Fin m ↦ (sampleSet u).card = k) := by
  let fiber : Finset (Fin m) → Finset (Fin n → Fin m) :=
    fun S₀ ↦ Finset.univ.filter fun u : Fin n → Fin m ↦ sampleSet u = S₀
  have hW_union :
      (Finset.univ.filter fun u : Fin n → Fin m ↦ sampleSet u ∈ W_k) = W_k.biUnion fiber := by
    ext u; simp [fiber]
  have hF_union :
      (Finset.univ.filter fun u : Fin n → Fin m ↦ (sampleSet u).card = k) =
        (fixedSizeSubsets m k).biUnion fiber := by
    ext u; simp [fiber, mem_fixedSizeSubsets_iff]
  have hdisj :
      ∀ (A : Finset (Finset (Fin m))),
        (A : Set (Finset (Fin m))).PairwiseDisjoint fiber := by
    intro A S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun u hu₁ hu₂ ↦ hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  rw [hW_union, hF_union, Finset.card_biUnion (hdisj W_k),
    Finset.card_biUnion (hdisj (fixedSizeSubsets m k)), Finset.sum_mul]
  have hrow :
      ∀ S₁ ∈ W_k,
        #(fiber S₁) * #(fixedSizeSubsets m k) =
          ∑ S₂ ∈ fixedSizeSubsets m k, #(fiber S₂) := by
    intro S₁ hS₁
    calc
      #(fiber S₁) * #(fixedSizeSubsets m k)
          = ∑ _S₂ ∈ fixedSizeSubsets m k, #(fiber S₁) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ S₂ ∈ fixedSizeSubsets m k, #(fiber S₂) :=
            Finset.sum_congr rfl fun S₂ hS₂ ↦
              card_filter_sampleSet_eq_of_mem_fixedSizeSubsets (hW hS₁) hS₂
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]

/-- **Main Lower Bound with Explicit Constants** (`c₁Const = 2`, `c₂Const = 1 / 600`,
`c₃Const = 1 / 16`): for any hypothesis class `F` with VC dimension at most `d` and star sets of
arbitrary size, any sample size `n ≥ 1`, and any confidence parameter
`δ ∈ (c₁Const * d / n, c₂Const)`, there exist a valid orientation rule `σ` for `F`, a probability
measure `P` on `X`, and a target hypothesis `fStar ∈ F` such that with probability at least `δ`
over an i.i.d. sample `barS ∼ P^n`,
`predError P fStar (oigPredict F σ (sampleSet barS) fStar) ≥ c₃Const * d / (n * δ)`. -/
theorem exists_valid_oig_high_prob_lower_bound_const [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDimLe F d) (hstar : HasArbitraryStarSets F)
    (n : ℕ) (δ : ℝ) (hn : 1 ≤ n)
    (hδ_low : c₁Const * (d : ℝ) / (n : ℝ) < δ) (hδ_high : δ < c₂Const) :
    ∃ (σ : OrientationRule F) (P : Measure X) (fStar : X → Bool),
      IsValidOrientationRule F d σ ∧
      IsProbabilityMeasure P ∧
      fStar ∈ F ∧
      δ ≤ (Measure.pi (fun _ : Fin n ↦ P)).real
        {barS : Fin n → X |
          c₃Const * (d : ℝ) / ((n : ℝ) * δ) ≤
            predError P fStar (oigPredict F σ (sampleSet barS) fStar)} := by
  have hd : 1 ≤ d := hstar.one_le_of_hasVCDimLe hvc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hδ_pos : 0 < δ := lt_trans (by rw [c₁Const_eq]; positivity) hδ_low
  have hslice_le : numTopSlices n δ ≤ 2 * n + 1 := by
    have hnumTop_le : (numTopSlices n δ : ℝ) ≤ 6 * δ * (n : ℝ) := by
      rw [numTopSlices_def, Nat.cast_mul, Nat.cast_ofNat]
      have hceil_lt : (⌈δ * (n : ℝ)⌉₊ : ℝ) < δ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2d_lt : 2 * (d : ℝ) < δ * (n : ℝ) := by
        rw [c₁Const_eq] at hδ_low; exact (div_lt_iff₀ hn_pos).mp hδ_low
      have hd_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    have hlt : (numTopSlices n δ : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by
      push_cast; rw [c₂Const_eq] at hδ_high; nlinarith
    exact_mod_cast le_of_lt hlt
  rcases hstar.nonempty_witness (2 * n) with ⟨W⟩
  rcases exists_isStrictValidOrientationRule hvc with ⟨σ₀, hσ₀⟩
  have hex_G :
      ∀ k : ℕ, ∃ G_k : MatchingBipartiteGraph n k δ,
        1 ≤ k → k ≤ n →
          (∀ v ∈ rightVertices n k, #(G_k.rightNgh v) ≤ d) ∧
          ((3 : ℝ) / 4) * (#(leftVertices n k δ) : ℝ) ≤ (#(badSetFin n k d δ G_k) : ℝ) := by
    intro k
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · rcases exists_matchingBipartiteGraph hd hk.1 hk.2 hδ_low hδ_high with
        ⟨G_k, hdeg_r, hdeg_l⟩
      exact ⟨G_k, fun _ _ ↦ ⟨hdeg_r, hdeg_l⟩⟩
    · exact ⟨⟨fun _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _⟩,
        fun hk1 hkn ↦ False.elim (hk ⟨hk1, hkn⟩)⟩
  choose G hG using hex_G
  let σ := badGlobalOrientationRule W G σ₀
  let P := Measure.uniformOfFinset (starFinset W)
  have hstar_nonempty : (starFinset W).Nonempty := by
    rw [← Finset.card_pos, card_starFinset]; omega
  refine ⟨σ, P, W.center,
    isValidOrientationRule_badGlobalOrientationRule W G σ₀ hσ₀
      (fun k hk ↦ (hG k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).1),
    isProbabilityMeasure_uniformOfFinset hstar_nonempty, W.center_mem, ?_⟩
  let E : Set (Fin n → X) :=
    {barS : Fin n → X |
      c₃Const * (d : ℝ) / ((n : ℝ) * δ) ≤
        predError P W.center (oigPredict F σ (sampleSet barS) W.center)}
  let mapSample : (Fin n → Fin (2 * n)) → (Fin n → X) := fun u j ↦ W.pts (u j)
  have hmapSample_inj : Function.Injective mapSample :=
    fun _ _ hEq ↦ funext fun j ↦ W.pts.injective (congr_fun hEq j)
  have hsampleSet_map :
      ∀ u : Fin n → Fin (2 * n), sampleSet (mapSample u) = (sampleSet u).map W.pts := by
    intro u; ext x; simp [mem_sampleSet_iff, mapSample]
  let B_k : ℕ → Finset (Fin n → Fin (2 * n)) :=
    fun k ↦ Finset.univ.filter fun u : Fin n → Fin (2 * n) ↦
      sampleSet u ∈ badSetFin n k d δ (G k)
  let F_k : ℕ → Finset (Fin n → Fin (2 * n)) :=
    fun k ↦ Finset.univ.filter fun u : Fin n → Fin (2 * n) ↦ (sampleSet u).card = k
  let U_bad : Finset (Fin n → Fin (2 * n)) := (Finset.Icc 1 n).biUnion B_k
  let B : Finset (Fin n → X) := U_bad.image mapSample
  have hB_sub : B ⊆ Fintype.piFinset (fun _ : Fin n ↦ starFinset W) := by
    intro barS hbarS
    rcases Finset.mem_image.mp hbarS with ⟨u, -, rfl⟩
    exact Fintype.mem_piFinset.mpr fun j ↦ pts_mem_starFinset W (u j)
  have hBE : (B : Set (Fin n → X)) ⊆ E := by
    intro barS hbarS
    rcases Finset.mem_image.mp hbarS with ⟨u, hu, rfl⟩
    rcases Finset.mem_biUnion.mp hu with ⟨k, hk_Icc, hu_filter⟩
    rcases Finset.mem_Icc.mp hk_Icc with ⟨hk1, hkn⟩
    have hS_bad : sampleSet (mapSample u) ∈ badTrainingSets W k d δ (G k) := by
      rw [hsampleSet_map, mem_badTrainingSets_iff]
      exact ⟨sampleSet u, (Finset.mem_filter.mp hu_filter).2, rfl⟩
    have herr := predError_badGlobalOrientationRule_ge hk1 hkn hδ_pos W G σ₀ hS_bad
    change c₃Const * (d : ℝ) / ((n : ℝ) * δ) ≤
      predError P W.center (oigPredict F σ (sampleSet (mapSample u)) W.center)
    rwa [mul_comm (n : ℝ) δ]
  have hdisj_U : ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).PairwiseDisjoint B_k := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have h₁ : (sampleSet u).card = k₁ :=
      mem_fixedSizeSubsets_iff.mp
        (badSetFin_subset_fixedSizeSubsets n k₁ d δ (G k₁) (Finset.mem_filter.mp hu₁).2)
    have h₂ : (sampleSet u).card = k₂ :=
      mem_fixedSizeSubsets_iff.mp
        (badSetFin_subset_fixedSizeSubsets n k₂ d δ (G k₂) (Finset.mem_filter.mp hu₂).2)
    exact hne (h₁.symm.trans h₂)
  have hcard_U_bad : (#U_bad : ℝ) = ∑ k ∈ Finset.Icc 1 n, (#(B_k k) : ℝ) := by
    exact_mod_cast Finset.card_biUnion hdisj_U
  have hterm_ge : ∀ k ∈ Finset.Icc 1 n, δ * (#(F_k k) : ℝ) ≤ (#(B_k k) : ℝ) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hbad_ge :
        δ * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤ (#(badSetFin n k d δ (G k)) : ℝ) := by
      have h1 := (hG k hk1 hkn).2
      have h2 := card_leftVertices_ge n k δ hn hslice_le
      linarith
    have hmul_id :
        (#(B_k k) : ℝ) * (#(fixedSizeSubsets (2 * n) k) : ℝ) =
          (#(badSetFin n k d δ (G k)) : ℝ) * (#(F_k k) : ℝ) := by
      exact_mod_cast card_filter_sampleSet_mem_mul_fixedSizeSubsets
        (badSetFin_subset_fixedSizeSubsets n k d δ (G k))
    have hfixed_pos : (0 : ℝ) < (#(fixedSizeSubsets (2 * n) k) : ℝ) := by
      rw [card_fixedSizeSubsets]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmul_ineq :
        (δ * (#(F_k k) : ℝ)) * (#(fixedSizeSubsets (2 * n) k) : ℝ) ≤
          (#(B_k k) : ℝ) * (#(fixedSizeSubsets (2 * n) k) : ℝ) := by
      rw [hmul_id, show (δ * (#(F_k k) : ℝ)) * (#(fixedSizeSubsets (2 * n) k) : ℝ) =
        (δ * (#(fixedSizeSubsets (2 * n) k) : ℝ)) * (#(F_k k) : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hbad_ge (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right hmul_ineq hfixed_pos
  have hsum_fibers : ∑ k ∈ Finset.Icc 1 n, #(F_k k) = (2 * n) ^ n := by
    have hbiUnion :
        (Finset.Icc 1 n).biUnion F_k = (Finset.univ : Finset (Fin n → Fin (2 * n))) := by
      ext u
      simp only [F_k, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨(sampleSet u).card, ⟨one_le_card_sampleSet hn u, card_sampleSet_le u⟩, rfl⟩
    have hdisj_card : ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).PairwiseDisjoint F_k := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      exact fun u hu₁ hu₂ ↦
        hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    rw [← Finset.card_biUnion hdisj_card, hbiUnion, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_fin, Fintype.card_fin]
  have hB_card_ge : δ * ((#(starFinset W) : ℝ) ^ n) ≤ (#B : ℝ) := by
    have hB_eq : (#B : ℝ) = (#U_bad : ℝ) := by
      exact_mod_cast Finset.card_image_of_injective U_bad hmapSample_inj
    have hsum_real :
        ∑ k ∈ Finset.Icc 1 n, (#(F_k k) : ℝ) = ((#(starFinset W) : ℝ) ^ n) := by
      rw [card_starFinset]; exact_mod_cast hsum_fibers
    rw [hB_eq, hcard_U_bad, ← hsum_real, Finset.mul_sum]
    exact Finset.sum_le_sum hterm_ge
  have hstar_pow_pos : (0 : ℝ) < ((#(starFinset W) : ℝ) ^ n) := by
    rw [card_starFinset]; positivity
  exact ((le_div_iff₀ hstar_pow_pos).mpr hB_card_ge).trans
    (measureReal_pi_uniformOfFinset_ge hstar_nonempty hB_sub hBE)

/-- **Main Lower Bound Refuting Warmuth's Conjecture**: for any hypothesis class `F` on a countable
domain `X` with finite VC dimension `d` (`HasVCDim F d`) and star sets of arbitrary size
(`HasArbitraryStarSets F`), there exist positive absolute constants `c₁, c₂, c₃ > 0` such that for
every sample size `n ≥ 1` and confidence parameter `δ ∈ (c₁ * d / n, c₂)`, there exist a valid
one-inclusion graph orientation rule `σ`, a probability distribution `P` over `X`, and a target
concept `fStar ∈ F` for which
`predError P fStar (oigPredict F σ (sampleSet barS) fStar) ≥ c₃ * d / (n * δ)`
with probability at least `δ` under `barS ∼ P^n`. -/
theorem exists_valid_oig_high_prob_lower_bound [Countable X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim F d) (hstar : HasArbitraryStarSets F) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (n : ℕ) (δ : ℝ), 1 ≤ n → c₁ * (d : ℝ) / (n : ℝ) < δ → δ < c₂ →
        ∃ (σ : OrientationRule F) (P : Measure X) (fStar : X → Bool),
          IsValidOrientationRule F d σ ∧
          IsProbabilityMeasure P ∧
          fStar ∈ F ∧
          δ ≤ (Measure.pi (fun _ : Fin n ↦ P)).real
            {barS : Fin n → X |
              c₃ * (d : ℝ) / ((n : ℝ) * δ) ≤
                predError P fStar (oigPredict F σ (sampleSet barS) fStar)} := by
  have _ : Countable X := inferInstance
  refine ⟨c₁Const, c₂Const, c₃Const,
    by rw [c₁Const_eq]; norm_num, by rw [c₂Const_eq]; norm_num, by rw [c₃Const_eq]; norm_num,
    fun n δ hn hδ_low hδ_high ↦
      exists_valid_oig_high_prob_lower_bound_const hvc.hasVCDimLe hstar n δ hn hδ_low hδ_high⟩

/-! ### Section 3.9: Leave-One-Out Expectation Bound, Markov Tail, Erratum 2, and Joint
Non-Vacuity -/

private theorem looSampleSet_eq [DecidableEq X] {n : ℕ} (xs : Fin (n + 1) → X) (i : Fin (n + 1)) :
    looSampleSet xs i = (Finset.univ.erase i).image xs := rfl

private lemma looSampleSet_comp_swap [DecidableEq X] {n : ℕ} (xs : Fin (n + 1) → X)
    (i : Fin (n + 1)) :
    looSampleSet (xs ∘ Equiv.swap i (Fin.last n)) i = looSampleSet xs (Fin.last n) := by
  ext x; simp only [looSampleSet_eq, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true, Function.comp_apply]
  refine ⟨fun ⟨j, hji, h⟩ ↦ ⟨Equiv.swap i (Fin.last n) j,
    fun hEq ↦ hji (by simpa using congr_arg (Equiv.swap i (Fin.last n)) hEq), h⟩,
    fun ⟨k, hkl, h⟩ ↦ ⟨Equiv.swap i (Fin.last n) k,
      fun hEq ↦ hkl (by simpa using congr_arg (Equiv.swap i (Fin.last n)) hEq), by simpa using h⟩⟩

private lemma looSampleSet_last [DecidableEq X] {n : ℕ} (xs : Fin (n + 1) → X) :
    looSampleSet xs (Fin.last n) = sampleSet (fun j : Fin n ↦ xs j.castSucc) := by
  ext x; simp only [looSampleSet_eq, mem_sampleSet_iff, Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true]
  exact ⟨fun ⟨k, hkl, hk⟩ ↦ ⟨k.castPred hkl, by simpa using hk⟩,
    fun ⟨j, hj⟩ ↦ ⟨j.castSucc, Fin.castSucc_ne_last j, hj⟩⟩

private lemma sum_loo_indicator_eq_last [DecidableEq X] {F : Set (X → Bool)}
    (σ : OrientationRule F) (fStar : X → Bool) (A : Finset X) {n : ℕ} (i : Fin (n + 1)) :
    ∑ xs ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ A),
        (if oigPredict F σ (looSampleSet xs i) fStar (xs i) ≠ fStar (xs i) then (1 : ℝ) else 0) =
      ∑ xs ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ A),
        (if oigPredict F σ (looSampleSet xs (Fin.last n)) fStar (xs (Fin.last n)) ≠
            fStar (xs (Fin.last n)) then (1 : ℝ) else 0) := by
  let π := Equiv.swap i (Fin.last n)
  refine Finset.sum_bij (fun xs _ ↦ xs ∘ π)
    (fun xs hxs ↦ Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hxs (π j))
    (fun _ _ _ _ hEq ↦ funext fun j ↦ by simpa [π] using congr_fun hEq (π j))
    (fun ys hys ↦ ⟨ys ∘ π, Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp hys (π j),
      by funext j; simp [π]⟩) fun xs _ ↦ ?_
  have hcomp : (xs ∘ π) ∘ π = xs := by funext j; simp [π]
  have hloo : looSampleSet xs i = looSampleSet (xs ∘ π) (Fin.last n) := by
    simpa [hcomp, π] using looSampleSet_comp_swap (xs ∘ π) i
  rw [hloo, show xs i = (xs ∘ π) (Fin.last n) by simp [π]]

private lemma sum_loo_last_eq_card_mul_sum_predError [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} (σ : OrientationRule F)
    (fStar : X → Bool) {A : Finset X} (hA : A.Nonempty) (n : ℕ) :
    ∑ xs ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ A),
        (if oigPredict F σ (looSampleSet xs (Fin.last n)) fStar (xs (Fin.last n)) ≠
            fStar (xs (Fin.last n)) then (1 : ℝ) else 0) =
      (#A : ℝ) *
        ∑ barS ∈ Fintype.piFinset (fun _ : Fin n ↦ A),
          predError (Measure.uniformOfFinset A) fStar
            (oigPredict F σ (sampleSet barS) fStar) := by
  let Ω_n := Fintype.piFinset (fun _ : Fin n ↦ A)
  let Ω_n1 := Fintype.piFinset (fun _ : Fin (n + 1) ↦ A)
  have hprod :
      ∑ xs ∈ Ω_n1,
          (if oigPredict F σ (looSampleSet xs (Fin.last n)) fStar (xs (Fin.last n)) ≠
              fStar (xs (Fin.last n)) then (1 : ℝ) else 0) =
        ∑ p ∈ Ω_n ×ˢ A,
          (if oigPredict F σ (sampleSet p.1) fStar p.2 ≠ fStar p.2 then (1 : ℝ) else 0) := by
    refine Finset.sum_bij (fun xs _ ↦ (fun j : Fin n ↦ xs j.castSucc, xs (Fin.last n)))
      (fun xs hxs ↦ Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        Fintype.mem_piFinset.mp hxs j.castSucc, Fintype.mem_piFinset.mp hxs (Fin.last n)⟩)
      (fun _ _ _ _ hEq ↦ funext fun k ↦ (Fin.eq_castSucc_or_eq_last k).elim
        (fun ⟨j, hj⟩ ↦ hj ▸ congr_fun (congr_arg Prod.fst hEq) j)
        (fun hk ↦ hk ▸ congr_arg Prod.snd hEq))
      ?_ (fun xs _ ↦ by rw [looSampleSet_last])
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    refine ⟨Fin.snoc p.1 p.2, Fintype.mem_piFinset.mpr fun k ↦ ?_, by ext <;> simp⟩
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · simpa using Fintype.mem_piFinset.mp hp1 j
    · simpa using hp2
  rw [hprod, Finset.sum_product, Finset.mul_sum]
  have hA_ne : (#A : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hA.card_pos)
  refine Finset.sum_congr rfl fun barS _ ↦ ?_
  rw [predError_uniformOfFinset, Finset.sum_boole, mul_div_cancel₀ _ hA_ne]

/-- Finite-support leave-one-out sum inequality: if `maxOutDegree (σ S') ≤ B` for all finite
subsets `S'` and `A` is nonempty, then the sum of prediction errors over all `barS ∈ A^n` scaled
by `n + 1` is at most `B * (#A)^n`. -/
theorem sum_predError_oigPredict_le [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {σ : OrientationRule F} {B : ℕ}
    (hσ : ∀ S' : Finset X, maxOutDegree (σ S') ≤ B) {fStar : X → Bool} (hf : fStar ∈ F)
    {A : Finset X} (hA : A.Nonempty) (n : ℕ) :
    ((n : ℝ) + 1) *
      (∑ barS ∈ Fintype.piFinset (fun _ : Fin n ↦ A),
        predError (Measure.uniformOfFinset A) fStar
          (oigPredict F σ (sampleSet barS) fStar)) ≤
      (B : ℝ) * ((#A : ℝ) ^ n) := by
  let Ω_n := Fintype.piFinset (fun _ : Fin n ↦ A)
  let Ω_n1 := Fintype.piFinset (fun _ : Fin (n + 1) ↦ A)
  let errInd : (Fin (n + 1) → X) → Fin (n + 1) → ℝ := fun xs i ↦
    if oigPredict F σ (looSampleSet xs i) fStar (xs i) ≠ fStar (xs i) then 1 else 0
  let errBar : (Fin n → X) → ℝ := fun barS ↦
    predError (Measure.uniformOfFinset A) fStar (oigPredict F σ (sampleSet barS) fStar)
  have hpoint : ∀ xs ∈ Ω_n1, ∑ i : Fin (n + 1), errInd xs i ≤ (B : ℝ) := by
    intro xs _
    have hnat :
        #(Finset.univ.filter fun i : Fin (n + 1) ↦
          oigPredict F σ (looSampleSet xs i) fStar (xs i) ≠ fStar (xs i)) ≤ B :=
      (card_looErrors_le_outDegree σ xs hf).trans
        ((outDegree_le_maxOutDegree (σ (sampleSet xs)) _).trans (hσ (sampleSet xs)))
    dsimp [errInd]; rw [Finset.sum_boole]; exact_mod_cast hnat
  have hsum_le : ∑ i : Fin (n + 1), ∑ xs ∈ Ω_n1, errInd xs i ≤ (B : ℝ) * (#Ω_n1 : ℝ) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum hpoint).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hLHS :
      ∑ i : Fin (n + 1), ∑ xs ∈ Ω_n1, errInd xs i =
        (#A : ℝ) * (((n : ℝ) + 1) * ∑ barS ∈ Ω_n, errBar barS) := by
    have hcongr :
        ∀ i : Fin (n + 1), ∑ xs ∈ Ω_n1, errInd xs i = (#A : ℝ) * ∑ barS ∈ Ω_n, errBar barS :=
      fun i ↦ (sum_loo_indicator_eq_last σ fStar A i).trans
        (sum_loo_last_eq_card_mul_sum_predError σ fStar hA n)
    rw [Finset.sum_congr rfl fun i _ ↦ hcongr i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hRHS : (B : ℝ) * (#Ω_n1 : ℝ) = (#A : ℝ) * ((B : ℝ) * ((#A : ℝ) ^ n)) := by
    have hcard : #Ω_n1 = (#A) ^ (n + 1) := by simp [Ω_n1]
    rw [hcard, Nat.cast_pow, pow_succ]; ring
  rw [hLHS, hRHS] at hsum_le
  exact le_of_mul_le_mul_left hsum_le (Nat.cast_pos.mpr hA.card_pos)

/-- **Expected risk bound for the one-inclusion graph algorithm** (Equation (3) and Remark 3.5):
for any orientation rule `σ` with uniform maximum out-degree at most `B`, any target hypothesis
`fStar ∈ F`, and any uniform distribution `P = Measure.uniformOfFinset A` (`A.Nonempty`), the
expected prediction error over an i.i.d. sample of size `n` is at most `B / (n + 1)`. -/
theorem expected_predError_oigPredict_uniformOfFinset_le [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {σ : OrientationRule F} {B : ℕ}
    (hσ : ∀ S' : Finset X, maxOutDegree (σ S') ≤ B) {fStar : X → Bool} (hf : fStar ∈ F)
    {A : Finset X} (hA : A.Nonempty) (n : ℕ) :
    (∑ barS ∈ Fintype.piFinset (fun _ : Fin n ↦ A),
        predError (Measure.uniformOfFinset A) fStar
          (oigPredict F σ (sampleSet barS) fStar)) / ((#A : ℝ) ^ n) ≤
      (B : ℝ) / ((n : ℝ) + 1) := by
  have hApow_pos : (0 : ℝ) < ((#A : ℝ) ^ n) := pow_pos (Nat.cast_pos.mpr hA.card_pos) n
  rw [div_le_div_iff₀ hApow_pos (by positivity)]
  have h := sum_predError_oigPredict_le hσ hf hA n
  linarith

/-- **Markov tail bound for the one-inclusion graph algorithm** (Equation (3) and Remark 3.5):
for any orientation rule `σ` with uniform maximum out-degree at most `B`, any target hypothesis
`fStar ∈ F`, any uniform distribution `P = Measure.uniformOfFinset A` (`A.Nonempty`), and any
threshold `ε > 0`, the probability under `P^n` that `predError P fStar (oigPredict F σ (sampleSet
barS) fStar) ≥ ε` is at most `B / ((n + 1) * ε)`. -/
theorem markov_tail_predError_oigPredict_uniformOfFinset_le [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {σ : OrientationRule F} {B : ℕ}
    (hσ : ∀ S' : Finset X, maxOutDegree (σ S') ≤ B) {fStar : X → Bool} (hf : fStar ∈ F)
    {A : Finset X} (hA : A.Nonempty) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset A)).real
      {barS : Fin n → X |
        ε ≤ predError (Measure.uniformOfFinset A) fStar
          (oigPredict F σ (sampleSet barS) fStar)} ≤
      (B : ℝ) / (((n : ℝ) + 1) * ε) := by
  classical
  let P := Measure.uniformOfFinset A
  let Ω_n := Fintype.piFinset (fun _ : Fin n ↦ A)
  let E : Set (Fin n → X) :=
    {barS : Fin n → X | ε ≤ predError P fStar (oigPredict F σ (sampleSet barS) fStar)}
  let Ω_bad := Ω_n.filter fun barS ↦ barS ∈ E
  have hmeas_le : (Measure.pi (fun _ : Fin n ↦ P)).real E ≤ (#Ω_bad : ℝ) / ((#A : ℝ) ^ n) :=
    measureReal_pi_uniformOfFinset_le hA (Finset.filter_subset _ _)
      (fun barS hbarS hE ↦ Finset.mem_filter.mpr ⟨hbarS, hE⟩)
  have hmarkov_sum :
      ε * (#Ω_bad : ℝ) ≤
        ∑ barS ∈ Ω_n, predError P fStar (oigPredict F σ (sampleSet barS) fStar) := by
    calc
      ε * (#Ω_bad : ℝ) = ∑ _barS ∈ Ω_bad, ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ barS ∈ Ω_bad, predError P fStar (oigPredict F σ (sampleSet barS) fStar) :=
            Finset.sum_le_sum fun barS hbarS ↦ (Finset.mem_filter.mp hbarS).2
      _ ≤ ∑ barS ∈ Ω_n, predError P fStar (oigPredict F σ (sampleSet barS) fStar) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun barS _ _ ↦ predError_nonneg P fStar _)
  have hsum_bound := sum_predError_oigPredict_le hσ hf hA n
  refine hmeas_le.trans ?_
  rw [div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hA.card_pos) n) (by positivity)]; nlinarith

/-- **Counterexample for Erratum 2** (`intro.tex:63`, `1 - δ` vs `δ`): for any hypothesis class `F`
with `1 ≤ d`, any valid orientation rule `σ` (`IsValidOrientationRule F d σ`), any uniform
distribution `P = Measure.uniformOfFinset A` (`A.Nonempty`), any target hypothesis `fStar ∈ F`,
any `n ≥ 1`, and any `δ ∈ (0, c₂Const)`, the probability under `P^n` that
`predError P fStar (oigPredict F σ (sampleSet barS) fStar) ≥ c₃Const * d / (n * δ)` is at most
`32 * δ < 1 - δ`. -/
theorem markov_tail_valid_oig_lt_one_sub_delta [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Set (X → Bool)} {d : ℕ} (hd : 1 ≤ d)
    {σ : OrientationRule F} (hσ : IsValidOrientationRule F d σ)
    {fStar : X → Bool} (hf : fStar ∈ F) {A : Finset X} (hA : A.Nonempty)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_high : δ < c₂Const) :
    (Measure.pi (fun _ : Fin n ↦ Measure.uniformOfFinset A)).real
      {barS : Fin n → X |
        c₃Const * (d : ℝ) / ((n : ℝ) * δ) ≤
          predError (Measure.uniformOfFinset A) fStar
            (oigPredict F σ (sampleSet barS) fStar)} <
      1 - δ := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hε_pos : 0 < c₃Const * (d : ℝ) / ((n : ℝ) * δ) := by rw [c₃Const_eq]; positivity
  refine lt_of_le_of_lt
    (markov_tail_predError_oigPredict_uniformOfFinset_le hσ hf hA n hε_pos) ?_
  rw [c₃Const_eq]; rw [c₂Const_eq] at hδ_high
  rw [Nat.cast_add, Nat.cast_one, div_lt_iff₀ (by positivity)]
  have hprod :
      ((n : ℝ) + 1) * ((1 / 16 : ℝ) * (d : ℝ) / ((n : ℝ) * δ)) =
        ((1 / 16 : ℝ) * (d : ℝ) / δ) + (1 / 16 : ℝ) * (d : ℝ) / ((n : ℝ) * δ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    field_simp [hn_ne, hδ_ne]
  have hge_main : (1 / 16 : ℝ) * (d : ℝ) / δ ≤
      ((n : ℝ) + 1) * ((1 / 16 : ℝ) * (d : ℝ) / ((n : ℝ) * δ)) := by
    have hpos_rem : (0 : ℝ) < (1 / 16 : ℝ) * (d : ℝ) / ((n : ℝ) * δ) := by positivity
    linarith
  have hmul_ge := mul_le_mul_of_nonneg_left hge_main (by linarith : (0 : ℝ) ≤ 1 - δ)
  have hlt_left : (d : ℝ) + 1 < (1 - δ) * ((1 / 16 : ℝ) * (d : ℝ) / δ) := by
    rw [mul_div_assoc', lt_div_iff₀ hδ_pos]; nlinarith
  linarith

/-- Concrete joint non-vacuity and intended-domain inhabitation on `indicatorClassInt`
($\mathcal{F}^{\mathrm{ind}}$ on $\mathbb{Z}$) with VC dimension $d = 1$, sample size $n = 2000$,
and confidence parameter $\delta = 1 / 800 \in (c_1 \cdot 1 / 2000, c_2)$. -/
theorem indicatorClassInt_joint_nonvacuity :
    HasVCDim indicatorClassInt 1 ∧
    HasArbitraryStarSets indicatorClassInt ∧
    (1 ≤ (2000 : ℕ)) ∧
    c₁Const * ((1 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ) < (1 / 800 : ℝ) ∧
    ((1 / 800 : ℝ) < c₂Const) ∧
    ∃ (σ : OrientationRule indicatorClassInt) (P : Measure ℤ) (fStar : ℤ → Bool),
      IsValidOrientationRule indicatorClassInt 1 σ ∧
      IsProbabilityMeasure P ∧
      fStar ∈ indicatorClassInt ∧
      (1 / 800 : ℝ) ≤ (Measure.pi (fun _ : Fin 2000 ↦ P)).real
        {barS : Fin 2000 → ℤ |
          c₃Const * ((1 : ℕ) : ℝ) / (((2000 : ℕ) : ℝ) * (1 / 800 : ℝ)) ≤
            predError P fStar (oigPredict indicatorClassInt σ (sampleSet barS) fStar)} := by
  have hn : 1 ≤ (2000 : ℕ) := by decide
  have hlow : c₁Const * ((1 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ) < (1 / 800 : ℝ) := by
    rw [c₁Const_eq]; norm_num
  have hhigh : (1 / 800 : ℝ) < c₂Const := by rw [c₂Const_eq]; norm_num
  exact ⟨hasVCDim_indicatorClassInt, hasArbitraryStarSets_indicatorClassInt, hn, hlow, hhigh,
    exists_valid_oig_high_prob_lower_bound_const hasVCDimLe_indicatorClassInt
      hasArbitraryStarSets_indicatorClassInt 2000 (1 / 800) hn hlow hhigh⟩

end Papers.arxiv_2212_09270
