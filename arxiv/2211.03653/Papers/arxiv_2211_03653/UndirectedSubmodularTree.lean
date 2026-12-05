module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianlorenzo D'Angelo, Esmaeil Delfaraz,
   "Approximation algorithms for Node-weighted Steiner Problems: Digraphs with Additive Prizes
   and Graphs with Submodular Prizes", arXiv:2211.03653, https://arxiv.org/abs/2211.03653.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03653.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sum

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Undirected Rooted Submodular Tree Problems (`arXiv:2211.03653`)

Under standard Lean axioms, this module formalizes Section 6 (`URST+QURST.tex:1-227`) of
Gianlorenzo D'Angelo and Esmaeil Delfaraz (`arXiv:2211.03653`):

* `lmClosedUnderIntersectionAndUnion`: Lemma 6.1 (`\label{lmClosedUnsderIntersectionAndUnion}`,
  `URST+QURST.tex:104-115`).
* `th_undirectedLPOptimality`, `qurst_lp_le_opt`, `burst_opt_le_lp`: Theorem 6.1
  (`\label{th-UndirectedLPOtimpality}`, `URST+QURST.tex:76-126`).
* `lmClaimKuoExtension`: Lemma 6.4 (`\label{lmClaimKuoExtension}`, `URST+QURST.tex:189-191`).
* `trimmingProcess`: Lemma 6.2 (`\label{trimmingProcess}`, `URST+QURST.tex:176-178`).
* `lmNewtrimmingProcess`: Lemma 6.3 (`\label{lmNewtrimmingProcess}`, `URST+QURST.tex:183-209`).
* `not_urst_tree_ratio` and `urst_standing_hypotheses_nonvacuous`: standard-Lean-axioms disproof
  of Theorem 6.2 (`\label{th:urst:tree-ratio}`, `URST+QURST.tex:133-136`) under all standing and
  local hypotheses (showing that the `n * x_w` node-capacity relaxation in `(Const-URST)` permits
  an unbounded `Ω(n^{1/2} / ln n)` integrality gap against `(i)` while simultaneously violating
  `(ii)`), paired with an explicit non-vacuity witness for the standing hypotheses.
-/

public section

namespace Papers.arxiv_2211_03653

open PaperLib

section SubmodularLPOptimality

variable {V : Type*}

/-- **Lemma 6.1 (`\label{lmClosedUnsderIntersectionAndUnion}`, `URST+QURST.tex:104-115`)**: if `p`
is submodular, `x` satisfies `∑ v ∈ S, x v * p {v} ≤ p S` for all `S ⊆ S₀`, and `U₁, U₂ ⊆ S₀` are
tight (`∑ v ∈ U_i, x v * p {v} = p U_i`), then both `U₁ ∪ U₂` and `U₁ ∩ U₂` are tight. -/
theorem lmClosedUnderIntersectionAndUnion [DecidableEq V] {p : Finset V → ℝ}
    (hp_submod : TauCeti.IsSubmodular p) {S₀ : Finset V} {x : V → ℝ}
    (hx : Submodular.IsWeightedPolymatroidOn p S₀ x) {U₁ U₂ : Finset V}
    (hU₁ : U₁ ⊆ S₀) (hU₂ : U₂ ⊆ S₀)
    (ht₁ : ∑ v ∈ U₁, x v * p {v} = p U₁)
    (ht₂ : ∑ v ∈ U₂, x v * p {v} = p U₂) :
    (∑ v ∈ U₁ ∪ U₂, x v * p {v} = p (U₁ ∪ U₂)) ∧
    (∑ v ∈ U₁ ∩ U₂, x v * p {v} = p (U₁ ∩ U₂)) := by
  have h := Submodular.isTightSubmodularSet_union_and_inter hp_submod hx hU₁ hU₂
    (Submodular.isTightSubmodularSet_iff.mpr ht₁)
    (Submodular.isTightSubmodularSet_iff.mpr ht₂)
  exact ⟨Submodular.isTightSubmodularSet_iff.mp h.1, Submodular.isTightSubmodularSet_iff.mp h.2⟩

/-- **Theorem 6.1 (`\label{th-UndirectedLPOtimpality}`, `URST+QURST.tex:76-124`)**: given an
undirected graph `G`, root `r`, nonnegative node costs `c`, nonnegative monotone submodular prize
function `p`, and an undirected tree `T` containing `r` with `c(T) ≤ B` and `Q ≤ p(T)`, there
exists a feasible solution `(x, f)` for `(Const-URST)` (`\eqref{lpUndirected-SubmodularFlow}`). -/
theorem th_undirectedLPOptimality [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V}
    {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) {p : Finset V → ℝ}
    (hp_nonneg : ∀ S, 0 ≤ p S) (hp_mono : Monotone p) (hp_submod : TauCeti.IsSubmodular p)
    {B Q : ℝ} (T : UndirRootedTree G r) (hcT : T.cost c ≤ B) (hpT : Q ≤ T.prize p) :
    ∃ (x : V → ℝ) (f : ∀ v : V, SimpleDirPath (Digraph.bidirected G) r v → ℝ),
      IsFeasibleConstURST G r c p B Q x f := by
  classical
  let S₀ : Finset V := T.verts
  have hS₀_ne : S₀.Nonempty := ⟨r, T.root_mem⟩
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
  let δ : ℝ := 1 / (Fintype.card V : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ * (S₀.card : ℝ) ≤ 1 := by
    have hle : (S₀.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S₀
    dsimp only [δ]
    rw [one_div_mul_eq_div]
    exact (div_le_one hn_pos).mpr hle
  obtain ⟨x, hx_out, hx_in, hx_poly, hx_tight⟩ :=
    Submodular.exists_tight_weightedPolymatroid_vec hp_submod hp_mono hp_nonneg hS₀_ne hδ0 hδ1
  obtain ⟨T_dir, hT_verts⟩ := T.exists_outSubtree
  have hex_path : ∀ v ∈ S₀, ∃ P : SimpleDirPath (Digraph.bidirected G) r v, P.vertSet ⊆ S₀ := by
    intro v hv
    have hv_T : v ∈ T.verts := hv
    obtain ⟨P, hP⟩ := exists_simpleDirPath_in_outSubtree T_dir (hT_verts.symm ▸ hv_T)
    have hP_T : P.vertSet ⊆ T.verts := hP.trans_eq hT_verts
    exact ⟨P, hP_T⟩
  let P_of : ∀ v ∈ S₀, SimpleDirPath (Digraph.bidirected G) r v :=
    fun v hv ↦ Classical.choose (hex_path v hv)
  let f : ∀ v : V, SimpleDirPath (Digraph.bidirected G) r v → ℝ := fun v P ↦
    if hv : v ∈ S₀ then (if P = P_of v hv then x v else 0) else 0
  have hx_bounds : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := by
    intro v
    by_cases hv : v ∈ S₀
    · exact ⟨hδ0.trans (hx_in v hv).1, (hx_in v hv).2⟩
    · rw [hx_out v hv]
      exact ⟨le_rfl, by norm_num⟩
  have hsum_univ : ∀ g : V → ℝ, ∑ v : V, x v * g v = ∑ v ∈ S₀, x v * g v := by
    intro g
    rw [Finset.sum_subset (Finset.subset_univ S₀)]
    intro v _ hv
    rw [hx_out v hv, zero_mul]
  refine ⟨x, f, hx_poly, ?_, ?_, hx_bounds, ?_, ?_, ?_⟩
  · rw [hsum_univ, hx_tight]
    exact hpT
  · rw [hsum_univ]
    calc
      ∑ v ∈ S₀, x v * c v ≤ ∑ v ∈ S₀, 1 * c v :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right (hx_in v hv).2 (hc v)
      _ = T.cost c := by
        rw [UndirRootedTree.cost_eq_sum]
        simp [S₀]
      _ ≤ B := hcT
  · intro v _ P
    dsimp only [f]
    by_cases hv : v ∈ S₀
    · rw [dite_eq_left hv]
      by_cases hP : P = P_of v hv
      · rw [ite_eq_left hP]
        exact hx_bounds v
      · rw [ite_eq_right hP]
        exact ⟨le_rfl, by norm_num⟩
    · rw [dite_eq_right hv]
      exact ⟨le_rfl, by norm_num⟩
  · intro v _
    dsimp only [f]
    by_cases hv : v ∈ S₀
    · have hrew : ∀ P : SimpleDirPath (Digraph.bidirected G) r v,
          (if h : v ∈ S₀ then if P = P_of v h then x v else 0 else 0) =
            if P = P_of v hv then x v else 0 :=
        fun _ ↦ dite_eq_left hv
      simp_rw [hrew]
      rw [Finset.sum_eq_single (P_of v hv)]
      · simp
      · intro P _ hne
        exact ite_eq_right hne
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · rw [hx_out v hv]
      exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right hv
  · intro v _ w _
    dsimp only [f]
    by_cases hv : v ∈ S₀
    · have hrew : ∀ P : SimpleDirPath (Digraph.bidirected G) r v,
          (if h : v ∈ S₀ then if P = P_of v h then x v else 0 else 0) =
            if P = P_of v hv then x v else 0 :=
        fun _ ↦ dite_eq_left hv
      simp_rw [hrew]
      by_cases hwP : w ∈ (P_of v hv).vertSet
      · have hwS₀ : w ∈ S₀ := (Classical.choose_spec (hex_path v hv)) hwP
        have hnx_ge1 : 1 ≤ (Fintype.card V : ℝ) * x w := by
          have hge : 1 / (Fintype.card V : ℝ) ≤ x w := (hx_in w hwS₀).1
          have hm := (div_le_iff₀ hn_pos).mp hge
          linarith
        rw [Finset.sum_eq_single (P_of v hv)]
        · rw [ite_eq_left rfl]
          exact (hx_in v hv).2.trans hnx_ge1
        · intro P _ hne
          exact ite_eq_right hne
        · intro habs
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (P_of v hv), hwP⟩) habs
      · have h0 : (∑ P ∈ Finset.univ.filter
            (fun P : SimpleDirPath (Digraph.bidirected G) r v ↦ w ∈ P.vertSet),
            if P = P_of v hv then x v else 0) = 0 := by
          refine Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun hPP ↦ hwP ?_
          exact hPP ▸ (Finset.mem_filter.mp hP).2
        rw [h0]
        exact mul_nonneg (Nat.cast_nonneg _) (hx_bounds w).1
    · have h0 : (∑ P ∈ Finset.univ.filter
          (fun P : SimpleDirPath (Digraph.bidirected G) r v ↦ w ∈ P.vertSet),
          if h : v ∈ S₀ then if P = P_of v h then x v else 0 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ dite_eq_right hv
      rw [h0]
      exact mul_nonneg (Nat.cast_nonneg _) (hx_bounds w).1

/-- `Q-URST-LP` lower bound (`URST+QURST.tex:125`): every feasible `Q-URST` tree `T_opt`
(`I.Q ≤ T_opt.prize I.p`) induces a feasible `(Const-URST)` solution at `B = T_opt.cost I.c`. -/
theorem qurst_lp_le_opt [Fintype V] [DecidableEq V] (I : QURSTInstance V)
    (T_opt : UndirRootedTree I.G I.r) (hT : I.Q ≤ T_opt.prize I.p) :
    ∃ (x : V → ℝ) (f : ∀ v : V, SimpleDirPath (Digraph.bidirected I.G) I.r v → ℝ),
      IsFeasibleConstURST I.G I.r I.c I.p (T_opt.cost I.c) I.Q x f :=
  th_undirectedLPOptimality I.c_nonneg I.p_nonneg I.p_mono I.p_submod T_opt le_rfl hT

/-- `B-URST-LP` upper bound (`URST+QURST.tex:126`): every feasible `B-URST` tree `T_opt`
(`T_opt.cost I.c ≤ I.B`) induces a feasible `(Const-URST)` solution at `Q = T_opt.prize I.p`. -/
theorem burst_opt_le_lp [Fintype V] [DecidableEq V] (I : BURSTInstance V)
    (T_opt : UndirRootedTree I.G I.r) (hT : T_opt.cost I.c ≤ I.B) :
    ∃ (x : V → ℝ) (f : ∀ v : V, SimpleDirPath (Digraph.bidirected I.G) I.r v → ℝ),
      IsFeasibleConstURST I.G I.r I.c I.p I.B (T_opt.prize I.p) x f :=
  th_undirectedLPOptimality I.c_nonneg I.p_nonneg I.p_mono I.p_submod T_opt hT le_rfl

end SubmodularLPOptimality

section SubmodularTrimmingLemmas

variable {V : Type*}

/-- **Lemma 6.4 (`\label{lmClaimKuoExtension}`, `URST+QURST.tex:189-191`, Lemma 4.3 in D'Angelo–
Delfaraz–Gilbert 2022)**: any out-tree `T_tilde` rooted at `r` with nonnegative node costs `c` and
threshold `0 < m ≤ c(T_tilde)` is covered by a nonempty list of at most
`5 * ⌊c(T_tilde) / m⌋₊` induced out-subtrees `T^i`, each satisfying `c(T^i) ≤ m + c(r_i)`. -/
theorem lmClaimKuoExtension [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T_tilde : Digraph.OutSubtree D r) {c : V → ℝ} {m : ℝ} (hm_pos : 0 < m)
    (hc_nn : ∀ x ∈ T_tilde.verts, 0 ≤ c x) (hm_le : m ≤ T_tilde.weight c) :
    ∃ pieces : List (Digraph.InducedOutSubtree T_tilde),
      pieces ≠ [] ∧
      pieces.length ≤ 5 * ⌊T_tilde.weight c / m⌋₊ ∧
      pieces.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ = T_tilde.verts ∧
      ∀ P ∈ pieces, P.tree.weight c ≤ m + c P.root := by
  obtain ⟨pieces, hlen, hunion, hwt⟩ :=
    Digraph.exists_outSubtree_cover_card_le T_tilde hc_nn hm_pos hm_le
  have hne : pieces ≠ [] := by
    rintro rfl
    have hr := T_tilde.root_mem
    rw [← hunion] at hr
    simp at hr
  exact ⟨pieces, hne, hlen, hunion, hwt⟩

private lemma foldr_union_subset_biUnion_fin {α : Type*} [DecidableEq α] (xs : List (Finset α)) :
    xs.foldr (· ∪ ·) ∅ ⊆ (Finset.univ : Finset (Fin xs.length)).biUnion (fun i ↦ xs[i.1]) := by
  intro a ha
  have hmem : ∀ (ys : List (Finset α)), a ∈ ys.foldr (· ∪ ·) ∅ →
      ∃ (j : ℕ) (hj : j < ys.length), a ∈ ys[j] := by
    intro ys hys
    induction ys with
    | nil => simp at hys
    | cons s rest ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hys
      rcases hys with has | harest
      · exact ⟨0, by simp, has⟩
      · obtain ⟨j, hj, haj⟩ := ih harest
        exact ⟨j + 1, Nat.succ_lt_succ hj, haj⟩
  obtain ⟨j, hj, haj⟩ := hmem xs ha
  exact Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, haj⟩

/-- **Lemma 6.2 (`\label{trimmingProcess}`, `URST+QURST.tex:176-178`, Lemma 4.2 in D'Angelo–
Delfaraz–Gilbert 2022)**: in any `B`-proper digraph `D` (`B > 0`) with nonnegative costs `c` and
nonnegative monotone submodular prize function `p`, if `T_tilde` is an out-tree rooted at `r` with
`ε * B / 2 ≤ c(T_tilde) ≤ h * B` (`h > 1`, `ε ∈ (0, 1]`), then there exists an out-tree `T_hat`
rooted at `r` satisfying `ε * B / 2 ≤ c(T_hat) ≤ (1 + ε) * B` and
`ε ^ 2 * (p(V(T_tilde)) / c(T_tilde)) / (32 * h) ≤ p(V(T_hat)) / c(T_hat)`. -/
theorem trimmingProcess [DecidableEq V] {D : _root_.Digraph V} {r : V} {c : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) {p : Finset V → ℝ} (hp_nonneg : ∀ S, 0 ≤ p S) (hp_mono : Monotone p)
    (hp_submod : TauCeti.IsSubmodular p) {B ε h : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hh1 : 1 < h) (hBproper : IsBProper D c r B) (T_tilde : Digraph.OutSubtree D r)
    (hc_lo : ε * B / 2 ≤ T_tilde.weight c) (_hc_hi : T_tilde.weight c ≤ h * B) :
    ∃ T_hat : Digraph.OutSubtree D r,
      ε * B / 2 ≤ T_hat.weight c ∧
      T_hat.weight c ≤ (1 + ε) * B ∧
      ε ^ 2 * (p T_tilde.verts / T_tilde.weight c) / (32 * h) ≤
        p T_hat.verts / T_hat.weight c := by
  have hcT_pos : 0 < T_tilde.weight c := lt_of_lt_of_le (by positivity) hc_lo
  have hγ_nn : 0 ≤ p T_tilde.verts / T_tilde.weight c :=
    div_nonneg (hp_nonneg T_tilde.verts) hcT_pos.le
  -- Note `ε ^ 2 / (32 * h) ≤ ε / 4` since `0 < ε ≤ 1` (`ε ^ 2 ≤ ε`) and `1 < h` (`4 < 32 * h`).
  have hcoeff_le :
      ε ^ 2 * (p T_tilde.verts / T_tilde.weight c) / (32 * h) ≤
        ε * (p T_tilde.verts / T_tilde.weight c) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have h1 : ε ^ 2 * 4 ≤ ε * (32 * h) := by nlinarith
    have hm := mul_le_mul_of_nonneg_right h1 hγ_nn
    linarith
  by_cases hc_le_bud : T_tilde.weight c ≤ (1 + ε) * B
  · refine ⟨T_tilde, hc_lo, hc_le_bud, hcoeff_le.trans ?_⟩
    nlinarith
  · push Not at hc_le_bud
    have hheavy : B + ε * B < T_tilde.weight c := by linarith
    obtain ⟨T₀, L, _, _, hT₀_lo, hT₀_hi, hpw, hunion⟩ :=
      Digraph.exists_bhl_partition T_tilde (fun v _ ↦ hc v)
        (fun v _ ↦ hBproper.cost_le hc v) (by positivity) (by nlinarith) hheavy
    let allSets : List (Finset V) := T₀.verts :: L.map Digraph.BHLSubtreePiece.piece
    have hunion_eq : allSets.foldr (· ∪ ·) ∅ = T_tilde.verts := by
      have haux : ∀ (qs : List (Digraph.BHLSubtreePiece T_tilde c (ε * B))),
          T₀.verts ∪ (qs.map Digraph.BHLSubtreePiece.piece).foldr (· ∪ ·) ∅ =
            qs.foldr (fun P acc ↦ P.piece ∪ acc) T₀.verts := by
        intro qs
        induction qs with
        | nil => simp
        | cons q qs' ih =>
          simp only [List.map_cons, List.foldr_cons, ← ih]
          ext x
          simp only [Finset.mem_union]
          exact ⟨fun hx ↦ match hx with
              | Or.inl h1 => Or.inr (Or.inl h1)
              | Or.inr (Or.inl h2) => Or.inl h2
              | Or.inr (Or.inr h3) => Or.inr (Or.inr h3),
            fun hx ↦ match hx with
              | Or.inl h2 => Or.inr (Or.inl h2)
              | Or.inr (Or.inl h1) => Or.inl h1
              | Or.inr (Or.inr h3) => Or.inr (Or.inr h3)⟩
      exact (haux L).trans hunion
    have hdisj_sum : ∑ a ∈ allSets.foldr (· ∪ ·) ∅, c a =
        (allSets.map fun s ↦ ∑ a ∈ s, c a).sum := by
      have haux_disj : ∀ (ys : List (Finset V)), ys.Pairwise Disjoint →
          ∑ a ∈ ys.foldr (· ∪ ·) ∅, c a = (ys.map fun s ↦ ∑ a ∈ s, c a).sum := by
        intro ys hpw_ys
        induction ys with
        | nil => simp
        | cons s xs ih =>
          obtain ⟨hd, hpw'⟩ := List.pairwise_cons.mp hpw_ys
          have hdisj_fold : Disjoint s (xs.foldr (· ∪ ·) ∅) := by
            have haux2 : ∀ (zs : List (Finset V)), (∀ u ∈ zs, Disjoint s u) →
                Disjoint s (zs.foldr (· ∪ ·) ∅) := by
              intro zs hzs
              induction zs with
              | nil => simp
              | cons t zs' ih2 =>
                simp only [List.foldr_cons, Finset.disjoint_union_right]
                exact ⟨hzs t List.mem_cons_self, ih2 fun u hu ↦ hzs u (List.mem_cons_of_mem t hu)⟩
            exact haux2 xs hd
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          rw [Finset.sum_union hdisj_fold, ih hpw']
      exact haux_disj allSets hpw
    have hall_lo : ∀ s ∈ allSets, ε * B / 2 ≤ ∑ a ∈ s, c a := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hsL
      · exact hT₀_lo
      · obtain ⟨P, _, rfl⟩ := List.mem_map.mp hsL
        exact P.half_theta_le
    have hlen_bound : (allSets.length : ℝ) * (ε * B / 2) ≤ T_tilde.weight c := by
      have hcs : (allSets.map fun s ↦ ∑ a ∈ s, c a).sum = T_tilde.weight c := by
        rw [← hdisj_sum, hunion_eq]
        rfl
      rw [← hcs]
      have hsum_lo : ∀ (ys : List (Finset V)), (∀ s ∈ ys, ε * B / 2 ≤ ∑ a ∈ s, c a) →
          (ys.length : ℝ) * (ε * B / 2) ≤ (ys.map fun s ↦ ∑ a ∈ s, c a).sum := by
        intro ys hlo
        induction ys with
        | nil => simp
        | cons s rest ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have hs := hlo s List.mem_cons_self
          have hr := ih fun t ht ↦ hlo t (List.mem_cons_of_mem s ht)
          linarith
      exact hsum_lo allSets hall_lo
    have hI_ne : (Finset.univ : Finset (Fin allSets.length)).Nonempty :=
      ⟨⟨0, by simp [allSets]⟩, Finset.mem_univ _⟩
    have hsub_bi :
        T_tilde.verts ⊆
          (Finset.univ : Finset (Fin allSets.length)).biUnion (fun i ↦ allSets[i.1]) :=
      hunion_eq ▸ foldr_union_subset_biUnion_fin allSets
    obtain ⟨idx, _, hidx_ge⟩ :=
      Submodular.exists_mem_card_nsmul_ge_of_subset_biUnion hp_submod hp_mono hp_nonneg hI_ne
        (fun i ↦ allSets[i.1]) hsub_bi
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hidx_ge
    let S_best : Finset V := allSets[idx.1]
    have hS_mem : S_best ∈ allSets := List.getElem_mem idx.2
    have hS_prize_ge :
        (ε * B / 2) * (p T_tilde.verts / T_tilde.weight c) ≤ p S_best := by
      have hp_mul :
          (ε * B / 2) * p T_tilde.verts ≤ T_tilde.weight c * p S_best := by
        calc
          (ε * B / 2) * p T_tilde.verts
              ≤ (ε * B / 2) * ((allSets.length : ℝ) * p S_best) :=
            mul_le_mul_of_nonneg_left hidx_ge (by positivity)
          _ = ((allSets.length : ℝ) * (ε * B / 2)) * p S_best := by ring
          _ ≤ T_tilde.weight c * p S_best :=
            mul_le_mul_of_nonneg_right hlen_bound (hp_nonneg S_best)
      rw [mul_div_assoc', div_le_iff₀ hcT_pos, mul_comm (p S_best)]
      exact hp_mul
    have hex_That : ∃ T_hat : Digraph.OutSubtree D r,
        S_best ⊆ T_hat.verts ∧
        ε * B / 2 ≤ T_hat.weight c ∧
        T_hat.weight c ≤ (1 + ε) * B := by
      rcases List.mem_cons.mp hS_mem with h_eq0 | hSL
      · exact ⟨T₀, h_eq0 ▸ Finset.Subset.rfl, hT₀_lo, by linarith⟩
      · obtain ⟨P, _, hP_eq⟩ := List.mem_map.mp hSL
        obtain ⟨Sv, hSv_verts, _⟩ := P.exists_subtree
        obtain ⟨Q_r, hQ_cost⟩ := hBproper P.anchor
        obtain ⟨T_hat, _, _, hSv_sub, _, hSv_wt_le, hThat_hi⟩ :=
          attach_path_to_outSubtree Q_r Sv hc
        have hpiece_sub : P.piece ⊆ Sv.verts := hSv_verts ▸ Finset.subset_insert P.anchor P.piece
        have herase_eq : Sv.verts.erase P.anchor = P.piece.erase P.anchor := by
          rw [hSv_verts, Finset.erase_insert_eq_erase]
        refine ⟨T_hat, hP_eq ▸ hpiece_sub.trans hSv_sub, ?_, ?_⟩
        · exact P.half_theta_le.trans
            ((Finset.sum_le_sum_of_subset_of_nonneg hpiece_sub fun x _ _ ↦ hc x).trans hSv_wt_le)
        · rw [herase_eq] at hThat_hi
          linarith [P.erase_le_theta]
    obtain ⟨T_hat, hsub_That, hThat_lo, hThat_hi⟩ := hex_That
    refine ⟨T_hat, hThat_lo, hThat_hi, hcoeff_le.trans ?_⟩
    have hThat_pos : 0 < T_hat.weight c := lt_of_lt_of_le (by positivity) hThat_lo
    have hThat_p : (ε * B / 2) * (p T_tilde.verts / T_tilde.weight c) ≤ p T_hat.verts :=
      hS_prize_ge.trans (hp_mono hsub_That)
    rw [le_div_iff₀ hThat_pos]
    have hThat_le_2B : T_hat.weight c ≤ 2 * B := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hThat_le_2B
      (show 0 ≤ ε * (p T_tilde.verts / T_tilde.weight c) / 4 by positivity)
    linarith

/-- **Lemma 6.3 (`\label{lmNewtrimmingProcess}`, `URST+QURST.tex:183-209`)**: refined submodular
trimming eliminating the `1 / h` degradation in the `(1 + ε) * B` branch via Kuo–Lin–Tsai pre-
decomposition (`lmClaimKuoExtension`). -/
theorem lmNewtrimmingProcess [DecidableEq V] {D : _root_.Digraph V} {r : V} {c : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) {p : Finset V → ℝ} (hp_nonneg : ∀ S, 0 ≤ p S) (hp_mono : Monotone p)
    (hp_submod : TauCeti.IsSubmodular p) {B ε h : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hh1 : 1 < h) (hBproper : IsBProper D c r B) (T : Digraph.OutSubtree D r)
    (_hc_lo : ε * B / 2 ≤ T.weight c) (hc_hi : T.weight c ≤ h * B) :
    ∃ T_hat : Digraph.OutSubtree D r,
      (ε * B / 2 ≤ T_hat.weight c ∧
        T_hat.weight c ≤ (1 + ε) * B ∧
        ε ^ 2 * (p T.verts / T.weight c) / 640 ≤ p T_hat.verts / T_hat.weight c) ∨
      (T_hat.weight c ≤ B ∧ p T.verts / (5 * h) ≤ p T_hat.verts) := by
  by_cases hc_le_B : T.weight c ≤ B
  · refine ⟨T, Or.inr ⟨hc_le_B, ?_⟩⟩
    have h5h_gt1 : 1 ≤ 5 * h := by linarith
    exact div_le_self (hp_nonneg T.verts) h5h_gt1
  · push Not at hc_le_B
    obtain ⟨pieces, hpieces_ne, hpieces_len, hpieces_union, hpieces_wt⟩ :=
      lmClaimKuoExtension T hB (fun x _ ↦ hc x) hc_le_B.le
    let sets : List (Finset V) := pieces.map fun P ↦ P.tree.verts
    have hsets_len : sets.length = pieces.length := List.length_map _
    have hsets_ne : 0 < sets.length := hsets_len ▸ List.length_pos_iff.mpr hpieces_ne
    have hsets_union : sets.foldr (· ∪ ·) ∅ = T.verts := by
      have hfold_map : ∀ (ps : List (Digraph.InducedOutSubtree T)),
          (ps.map fun P ↦ P.tree.verts).foldr (· ∪ ·) ∅ =
            ps.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ := by
        intro ps
        induction ps with
        | nil => rfl
        | cons P rest ih => simp [ih]
      exact (hfold_map pieces).trans hpieces_union
    have hI_ne : (Finset.univ : Finset (Fin sets.length)).Nonempty :=
      ⟨⟨0, hsets_ne⟩, Finset.mem_univ _⟩
    have hsub_bi :
        T.verts ⊆ (Finset.univ : Finset (Fin sets.length)).biUnion (fun i ↦ sets[i.1]) :=
      hsets_union ▸ foldr_union_subset_biUnion_fin sets
    obtain ⟨idx, _, hidx_ge⟩ :=
      Submodular.exists_mem_card_nsmul_ge_of_subset_biUnion hp_submod hp_mono hp_nonneg hI_ne
        (fun i ↦ sets[i.1]) hsub_bi
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsets_len] at hidx_ge
    have hidx_lt : idx.1 < pieces.length := hsets_len ▸ idx.2
    let P_z : Digraph.InducedOutSubtree T := pieces[idx.1]'hidx_lt
    have hPz_eq : sets[idx.1] = P_z.tree.verts := by simp [sets, P_z]
    rw [hPz_eq] at hidx_ge
    let h' : ℝ := T.weight c / B
    have hh'_le_h : h' ≤ h := (div_le_iff₀ hB).mpr hc_hi
    have hh'_pos : 1 < h' := (one_lt_div hB).mpr hc_le_B
    have hlen_le_5h' : (pieces.length : ℝ) ≤ 5 * h' := by
      have h1 : (pieces.length : ℝ) ≤ 5 * (⌊h'⌋₊ : ℝ) := by exact_mod_cast hpieces_len
      have h2 : (⌊h'⌋₊ : ℝ) ≤ h' := Nat.floor_le (by positivity)
      linarith
    have hp_Pz_ge : p T.verts / (5 * h') ≤ p P_z.tree.verts := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hidx_ge.trans (mul_le_mul_of_nonneg_right hlen_le_5h' (hp_nonneg _))
    obtain ⟨Q_r, hQ_cost⟩ := hBproper P_z.root
    obtain ⟨T', _, _, hPz_sub, _, _, hT'_hi⟩ :=
      attach_path_to_outSubtree Q_r P_z.tree hc
    have hPz_wt := hpieces_wt P_z (List.getElem_mem hidx_lt)
    have herase_le_B : ∑ x ∈ P_z.tree.verts.erase P_z.root, c x ≤ B := by
      have hsplit := Finset.sum_erase_add P_z.tree.verts c P_z.tree.root_mem
      have hw_def : P_z.tree.weight c = ∑ x ∈ P_z.tree.verts, c x := rfl
      linarith
    have hT'_le_2B : T'.weight c ≤ 2 * B := by linarith
    have hp_T'_ge : p T.verts / (5 * h') ≤ p T'.verts := hp_Pz_ge.trans (hp_mono hPz_sub)
    by_cases hT'_small : T'.weight c ≤ ε * B / 2
    · refine ⟨T', Or.inr ⟨by nlinarith, ?_⟩⟩
      have h5h_ge : 5 * h' ≤ 5 * h := by linarith
      have hdiv_le : p T.verts / (5 * h) ≤ p T.verts / (5 * h') :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          (mul_le_mul_of_nonneg_left h5h_ge (hp_nonneg T.verts))
      exact hdiv_le.trans hp_T'_ge
    · push Not at hT'_small
      obtain ⟨T_hat, hThat_lo, hThat_hi, hThat_rat⟩ :=
        trimmingProcess hc hp_nonneg hp_mono hp_submod hB hε0 hε1 (by norm_num : (1 : ℝ) < 2)
          hBproper T' hT'_small.le hT'_le_2B
      refine ⟨T_hat, Or.inl ⟨hThat_lo, hThat_hi, ?_⟩⟩
      have hT'_pos : 0 < T'.weight c := lt_of_lt_of_le (by positivity) hT'_small.le
      have h5h'B : 5 * h' * (2 * B) = 10 * T.weight c := by
        dsimp only [h']
        field_simp [hB.ne']
        ring
      have hrat_T' : (p T.verts / T.weight c) / 10 ≤ p T'.verts / T'.weight c := by
        have hstep : p T.verts / (10 * T.weight c) ≤ p T'.verts / T'.weight c := by
          rw [← h5h'B, div_mul_eq_div_div]
          exact (div_le_div_iff₀ (by positivity) hT'_pos).mpr
            (mul_le_mul hp_T'_ge hT'_le_2B hT'_pos.le (hp_nonneg T'.verts))
        have hrew : (p T.verts / T.weight c) / 10 = p T.verts / (10 * T.weight c) := by
          rw [div_div, mul_comm]
        rwa [hrew]
      have h64 :
          ε ^ 2 * (p T.verts / T.weight c) / 640 ≤
            ε ^ 2 * (p T'.verts / T'.weight c) / (32 * 2) := by
        have hm := mul_le_mul_of_nonneg_left hrat_T' (sq_nonneg ε)
        linarith
      exact h64.trans hThat_rat

end SubmodularTrimmingLemmas

section RefutationOfTheorem62

/-- Vertex set of size `2 * k + 1` for the subdivided-star counterexample to Theorem 6.2
(`\label{th:urst:tree-ratio}`, `URST+QURST.tex:133-136`): root `inl ()`, `k` heavy bridge vertices
`inr (inl i)` of cost `n ^ 2`, and `k` unit-prize leaf terminals `inr (inr i)` of cost `1`. -/
abbrev UrstVertex (k : ℕ) : Type := Unit ⊕ (Fin k ⊕ Fin k)

/-- Root vertex of `UrstVertex k`. -/
abbrev urstRoot (k : ℕ) : UrstVertex k := Sum.inl ()

/-- `i`-th heavy bridge vertex of `UrstVertex k`. -/
abbrev urstBridge {k : ℕ} (i : Fin k) : UrstVertex k := Sum.inr (Sum.inl i)

/-- `i`-th leaf terminal of `UrstVertex k`. -/
abbrev urstTerm {k : ℕ} (i : Fin k) : UrstVertex k := Sum.inr (Sum.inr i)

/-- Adjacency relation of the subdivided-star graph on `UrstVertex k`. -/
@[expose]
def urstAdj {k : ℕ} : UrstVertex k → UrstVertex k → Prop
  | .inl (), .inr (.inl _) => True
  | .inr (.inl _), .inl () => True
  | .inr (.inl i), .inr (.inr j) => i = j
  | .inr (.inr i), .inr (.inl j) => i = j
  | _, _ => False

/-- Subdivided-star `SimpleGraph` on `UrstVertex k`. -/
@[expose]
def urstGraph (k : ℕ) : SimpleGraph (UrstVertex k) where
  Adj := urstAdj
  symm := ⟨by
    rintro (⟨⟩ | (_ | i)) (⟨⟩ | (_ | j)) h
    · exact False.elim h
    · trivial
    · exact False.elim h
    · trivial
    · exact False.elim h
    · exact Eq.symm h
    · exact False.elim h
    · exact Eq.symm h
    · exact False.elim h⟩
  loopless := ⟨by rintro (⟨⟩ | (_ | i)) h <;> simp [urstAdj] at h⟩

private lemma urstGraph_adj_term_iff {k : ℕ} {u : UrstVertex k} {i : Fin k} :
    (urstGraph k).Adj u (urstTerm i) ↔ u = urstBridge i := by
  rcases u with ⟨⟩ | (_ | j) <;> simp [urstGraph, urstAdj, urstTerm, urstBridge, eq_comm]

/-- Strictly positive node cost function on `UrstVertex k`: `n ^ 2` on bridges, `1` elsewhere. -/
@[expose]
def urstCost (k : ℕ) : UrstVertex k → ℝ
  | .inl () => 1
  | .inr (.inl _) => ((2 * k + 1 : ℕ) : ℝ) ^ 2
  | .inr (.inr _) => 1

/-- Singleton prize weight on `UrstVertex k`: `1` on leaf terminals, `0` elsewhere. -/
@[expose]
def urstUnitPrize {k : ℕ} : UrstVertex k → ℝ
  | .inr (.inr _) => 1
  | _ => 0

/-- Normalized nonnegative monotone submodular (additive) prize function on `UrstVertex k`. -/
@[expose]
def urstPrize (k : ℕ) (S : Finset (UrstVertex k)) : ℝ :=
  ∑ v ∈ S, urstUnitPrize v

/-- Fractional node-capacity vector `x` on `UrstVertex k`: `1` at root and leaf terminals,
`1 / (2k + 1)` at heavy bridges. -/
@[expose]
noncomputable def urstX (k : ℕ) : UrstVertex k → ℝ
  | .inl () => 1
  | .inr (.inl _) => 1 / ((2 * k + 1 : ℕ) : ℝ)
  | .inr (.inr _) => 1

private lemma card_urstVertex (k : ℕ) : Fintype.card (UrstVertex k) = 2 * k + 1 := by
  simp only [UrstVertex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

private def urstPathBridge {k : ℕ} (i : Fin k) :
    SimpleDirPath (Digraph.bidirected (urstGraph k)) (urstRoot k) (urstBridge i) where
  verts := [urstRoot k, urstBridge i]
  ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  getLast_eq := rfl
  nodup := by simp [urstRoot, urstBridge]
  isChain := List.isChain_cons_cons.mpr
    ⟨Digraph.bidirected_adj.mpr trivial, List.isChain_singleton _⟩

private def urstPathTerm {k : ℕ} (i : Fin k) :
    SimpleDirPath (Digraph.bidirected (urstGraph k)) (urstRoot k) (urstTerm i) where
  verts := [urstRoot k, urstBridge i, urstTerm i]
  ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  getLast_eq := rfl
  nodup := by simp [urstRoot, urstBridge, urstTerm]
  isChain := List.isChain_cons_cons.mpr
    ⟨Digraph.bidirected_adj.mpr trivial,
      List.isChain_cons_cons.mpr ⟨Digraph.bidirected_adj.mpr rfl, List.isChain_singleton _⟩⟩

private noncomputable def urstFlow (k : ℕ) :
    ∀ v : UrstVertex k,
      SimpleDirPath (Digraph.bidirected (urstGraph k)) (urstRoot k) v → ℝ
  | .inl (), _ => 0
  | .inr (.inl i), P => if P = urstPathBridge i then 1 / ((2 * k + 1 : ℕ) : ℝ) else 0
  | .inr (.inr i), P => if P = urstPathTerm i then 1 else 0

private lemma urst_instance_properties {k : ℕ} (hk : 1 ≤ k) :
    let n : ℕ := 2 * k + 1
    let B : ℝ := (n : ℝ) ^ 2 + 2
    let Q : ℝ := (k : ℝ)
    (∀ v, 0 < urstCost k v) ∧
    urstPrize k ∅ = 0 ∧
    (∀ S, 0 ≤ urstPrize k S) ∧
    Monotone (urstPrize k) ∧
    TauCeti.IsSubmodular (urstPrize k) ∧
    IsBProper (Digraph.bidirected (urstGraph k)) (urstCost k) (urstRoot k) B ∧
    IsFeasibleConstURST (urstGraph k) (urstRoot k) (urstCost k) (urstPrize k) B Q
      (urstX k) (urstFlow k) := by
  classical
  intro n B Q
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hunit_nn : ∀ v : UrstVertex k, 0 ≤ urstUnitPrize v := by
    rintro (_ | (_ | _)) <;> norm_num [urstUnitPrize]
  have hcost_pos : ∀ v : UrstVertex k, 0 < urstCost k v := by
    rintro (_ | (_ | _))
    · norm_num [urstCost]
    · simp only [urstCost]
      positivity
    · norm_num [urstCost]
  refine ⟨hcost_pos, Finset.sum_empty, fun S ↦ Finset.sum_nonneg fun v _ ↦ hunit_nn v,
    fun A B hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg hAB fun v _ _ ↦ hunit_nn v,
    Submodular.isSubmodular_iff_cslib.mpr fun A B ↦
      (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := urstUnitPrize)).le,
    ?_, ?_⟩
  · -- `B`-properness (`F = B = n^2 + 2`):
    rintro (⟨⟩ | (i | i))
    · refine ⟨SimpleDirPath.refl _ (urstRoot k), ?_⟩
      rw [SimpleDirPath.cost_refl]
      simp only [urstCost, B]
      linarith [sq_nonneg (n : ℝ)]
    · refine ⟨urstPathBridge i, ?_⟩
      have hv : (urstPathBridge i).vertSet = {urstRoot k, urstBridge i} := by
        ext z
        rw [SimpleDirPath.vertSet_eq_toFinset]
        simp [urstPathBridge]
      have hne_rb : urstRoot k ≠ urstBridge i := by simp [urstRoot, urstBridge]
      rw [SimpleDirPath.cost_eq_sum, hv, Finset.sum_pair hne_rb]
      simp only [urstCost, B, n]
      linarith
    · refine ⟨urstPathTerm i, ?_⟩
      have hv : (urstPathTerm i).vertSet = {urstRoot k, urstBridge i, urstTerm i} := by
        ext z
        rw [SimpleDirPath.vertSet_eq_toFinset]
        simp [urstPathTerm]
      have h12 : urstRoot k ∉ ({urstBridge i, urstTerm i} : Finset (UrstVertex k)) := by
        simp [urstRoot, urstBridge, urstTerm]
      have h23 : urstBridge i ≠ urstTerm i := by simp [urstBridge, urstTerm]
      rw [SimpleDirPath.cost_eq_sum, hv, Finset.sum_insert h12, Finset.sum_pair h23]
      simp only [urstCost, B, n]
      linarith
  · -- `IsFeasibleConstURST`:
    have hx_bounds : ∀ v : UrstVertex k, 0 ≤ urstX k v ∧ urstX k v ≤ 1 := by
      rintro (_ | (_ | _))
      · simp [urstX]
      · simp only [urstX]
        exact ⟨by positivity, div_le_one_of_le₀ hn_ge1 (by positivity)⟩
      · simp [urstX]
    refine ⟨?_, ?_, ?_, hx_bounds, ?_, ?_, ?_⟩
    · intro S
      calc
        ∑ v ∈ S, urstX k v * urstPrize k {v}
            = ∑ v ∈ S, urstX k v * urstUnitPrize v := by simp [urstPrize]
        _ ≤ ∑ v ∈ S, 1 * urstUnitPrize v :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hx_bounds v).2 (hunit_nn v)
        _ = urstPrize k S := by simp [urstPrize]
    · simp only [urstPrize, Finset.sum_singleton, Fintype.sum_sum_type, urstX, urstUnitPrize,
        mul_zero, zero_add, mul_one, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      linarith
    · simp only [Fintype.sum_sum_type, Fintype.sum_unique, urstX, urstCost, mul_one]
      have hbridge_sum :
          (∑ _x : Fin k, 1 / ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
            (k : ℝ) * (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (k : ℝ) * (1 / (n : ℝ) * (n : ℝ) ^ 2) = (k : ℝ) * (n : ℝ)
        field_simp [hn_pos.ne']
      have hterm_sum : (∑ _x : Fin k, (1 : ℝ)) = (k : ℝ) := by simp
      rw [hbridge_sum, hterm_sum]
      have hn_def : (n : ℝ) = 2 * (k : ℝ) + 1 := by simp [n]
      dsimp only [B]
      nlinarith
    · rintro (⟨⟩ | (i | i)) hvr P
      · exact absurd rfl hvr
      · dsimp only [urstFlow]
        by_cases hP : P = urstPathBridge i
        · rw [ite_eq_left hP]
          exact ⟨by positivity, div_le_one_of_le₀ hn_ge1 (by positivity)⟩
        · rw [ite_eq_right hP]; norm_num
      · dsimp only [urstFlow]
        by_cases hP : P = urstPathTerm i
        · rw [ite_eq_left hP]; norm_num
        · rw [ite_eq_right hP]; norm_num
    · rintro (⟨⟩ | (i | i)) hvr
      · exact absurd rfl hvr
      · dsimp only [urstFlow, urstX]
        rw [Finset.sum_eq_single (urstPathBridge i)]
        · simp
        · intro P _ hne; exact ite_eq_right hne
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · dsimp only [urstFlow, urstX]
        rw [Finset.sum_eq_single (urstPathTerm i)]
        · simp
        · intro P _ hne; exact ite_eq_right hne
        · intro habs; exact absurd (Finset.mem_univ _) habs
    · rintro (⟨⟩ | (i | i)) hvr w hwv
      · exact absurd rfl hvr
      · rw [card_urstVertex k]
        dsimp only [urstFlow]
        by_cases hwP : w ∈ (urstPathBridge i).vertSet
        · have hw_root : w = urstRoot k := by
            rw [SimpleDirPath.vertSet_eq_toFinset] at hwP
            simp only [urstPathBridge, List.toFinset_cons,
              List.toFinset_nil, insert_empty_eq, Finset.mem_insert, Finset.mem_singleton] at hwP
            exact hwP.resolve_right hwv
          rw [hw_root, Finset.sum_eq_single (urstPathBridge i)]
          · rw [ite_eq_left rfl]
            simp only [urstX, mul_one]
            change 1 / (n : ℝ) ≤ (n : ℝ)
            exact (div_le_one_of_le₀ hn_ge1 (by positivity)).trans hn_ge1
          · intro P _ hne; exact ite_eq_right hne
          · intro habs
            exact absurd (Finset.mem_filter.mpr
              ⟨Finset.mem_univ (urstPathBridge i), hw_root ▸ hwP⟩) habs
        · have h0 : (∑ P ∈ Finset.univ.filter
              (fun P : SimpleDirPath (Digraph.bidirected (urstGraph k))
                (urstRoot k) (.inr (.inl i)) ↦ w ∈ P.vertSet),
              if P = urstPathBridge i then 1 / ((2 * k + 1 : ℕ) : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun hPP ↦ hwP ?_
            exact hPP ▸ (Finset.mem_filter.mp hP).2
          rw [h0]
          exact mul_nonneg (Nat.cast_nonneg _) (hx_bounds w).1
      · rw [card_urstVertex k]
        dsimp only [urstFlow]
        by_cases hwP : w ∈ (urstPathTerm i).vertSet
        · have hw_cases : w = urstRoot k ∨ w = urstBridge i := by
            rw [SimpleDirPath.vertSet_eq_toFinset] at hwP
            simp only [urstPathTerm, List.toFinset_cons,
              List.toFinset_nil, insert_empty_eq, Finset.mem_insert, Finset.mem_singleton] at hwP
            rcases hwP with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hwv
          rw [Finset.sum_eq_single (urstPathTerm i)]
          · rw [ite_eq_left rfl]
            rcases hw_cases with rfl | rfl
            · simp only [urstX, mul_one]
              exact hn_ge1
            · simp only [urstX]
              change (1 : ℝ) ≤ (n : ℝ) * (1 / (n : ℝ))
              rw [mul_one_div_cancel hn_pos.ne']
          · intro P _ hne; exact ite_eq_right hne
          · intro habs
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (urstPathTerm i), hwP⟩) habs
        · have h0 : (∑ P ∈ Finset.univ.filter
              (fun P : SimpleDirPath (Digraph.bidirected (urstGraph k))
                (urstRoot k) (.inr (.inr i)) ↦ w ∈ P.vertSet),
              if P = urstPathTerm i then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun hPP ↦ hwP ?_
            exact hPP ▸ (Finset.mem_filter.mp hP).2
          rw [h0]
          exact mul_nonneg (Nat.cast_nonneg _) (hx_bounds w).1

private lemma walk_exists_last_adj {α : Type*} {G' : SimpleGraph α} {x y : α}
    (w : G'.Walk x y) (hne : x ≠ y) : ∃ z : α, G'.Adj z y := by
  induction w with
  | nil => exact absurd rfl hne
  | @cons u v z hadj p ih =>
    by_cases hvz : v = z
    · exact ⟨u, hvz ▸ hadj⟩
    · exact ih hvz

private lemma bridge_mem_of_term_mem {k : ℕ}
    (T : UndirRootedTree (urstGraph k) (urstRoot k)) {i : Fin k}
    (hterm : urstTerm i ∈ T.verts) :
    urstBridge i ∈ T.verts := by
  obtain ⟨hconn, _⟩ := T.isTree
  let a : T.subgraph.verts := ⟨urstRoot k, T.verts_eq ▸ T.root_mem⟩
  let b : T.subgraph.verts := ⟨urstTerm i, T.verts_eq ▸ hterm⟩
  have hab_ne : a ≠ b := by
    intro h
    have hval : urstRoot k = urstTerm i := congrArg Subtype.val h
    simp [urstRoot, urstTerm] at hval
  obtain ⟨w⟩ := hconn.preconnected a b
  obtain ⟨y, h_adj⟩ := walk_exists_last_adj w hab_ne
  have hg : (urstGraph k).Adj y.1 (urstTerm i) := T.subgraph.adj_sub h_adj
  have hy : y.1 = urstBridge i := urstGraph_adj_term_iff.mp hg
  have hy_set : y.1 ∈ (T.verts : Set (UrstVertex k)) := T.verts_eq ▸ y.2
  have hy_mem : y.1 ∈ T.verts := Finset.mem_coe.mp hy_set
  exact hy ▸ hy_mem

/-- **Public Standing-Hypothesis Non-Vacuity Witness for Section 6 (`URST+QURST.tex:52-61, 133`)**:
exhibits a 5-vertex simple graph `urstGraph 2` with strictly positive node costs, normalized
nonnegative monotone submodular prize function, `B`-properness (`F = B > 0`), `Q > 0`, and an
explicit `(x, f)` satisfying `(Const-URST)`. -/
theorem urst_standing_hypotheses_nonvacuous :
    let G := urstGraph 2
    let r := urstRoot 2
    let c := urstCost 2
    let p := urstPrize 2
    let B : ℝ := ((2 * 2 + 1 : ℕ) : ℝ) ^ 2 + 2
    let Q : ℝ := 2
    2 ≤ Fintype.card (UrstVertex 2) ∧
    0 < B ∧ 0 < Q ∧
    (∀ v, 0 < c v) ∧
    p ∅ = 0 ∧
    (∀ S, 0 ≤ p S) ∧
    Monotone p ∧
    TauCeti.IsSubmodular p ∧
    IsBProper (Digraph.bidirected G) c r B ∧
    ∃ (x : UrstVertex 2 → ℝ)
      (f : ∀ v : UrstVertex 2, SimpleDirPath (Digraph.bidirected G) r v → ℝ),
      IsFeasibleConstURST G r c p B Q x f := by
  intro G r c p B Q
  obtain ⟨hc, hp0, hp_nn, hp_mono, hp_sub, hBprop, hfeas⟩ :=
    urst_instance_properties (k := 2) (by norm_num)
  refine ⟨by rw [card_urstVertex 2]; norm_num, by dsimp only [B]; norm_num,
    by dsimp only [Q]; norm_num, hc, hp0, hp_nn, hp_mono, hp_sub, hBprop,
    ⟨urstX 2, urstFlow 2, ?_⟩⟩
  convert hfeas using 1

/-- **Disproof of Theorem 6.2 (`\label{th:urst:tree-ratio}`, `URST+QURST.tex:133-136`)**:
under standard Lean axioms and all standing and local hypotheses of Section 6 (including strictly
positive node costs, normalized nonnegative monotone submodular—indeed additive—prizes `p ∅ = 0`,
`B`-properness `F = B > 0`, and `Q > 0`), there is **no** universal constant `C > 0` such that
every feasible solution `(x, f)` of `(Const-URST)` admits a rooted tree `T` satisfying either
`(i) c(T) ≤ C * B * √n * ln n ∧ p(T) ≥ Q / 2` or `(ii) c(T) ≤ F ∧ p(T) ≥ Q / (2 * √n)`. -/
theorem not_urst_tree_ratio :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (_hk : 2 ≤ k),
        let G := urstGraph k
        let r := urstRoot k
        let c := urstCost k
        let p := urstPrize k
        let n : ℕ := Fintype.card (UrstVertex k)
        let B : ℝ := (n : ℝ) ^ 2 + 2
        let F : ℝ := B
        let Q : ℝ := (k : ℝ)
        (∀ v, 0 < c v) →
        p ∅ = 0 →
        (∀ S, 0 ≤ p S) →
        Monotone p →
        TauCeti.IsSubmodular p →
        IsBoundedRootDist (Digraph.bidirected G) c r F →
        (∃ (x : UrstVertex k → ℝ)
            (f : ∀ v : UrstVertex k, SimpleDirPath (Digraph.bidirected G) r v → ℝ),
          IsFeasibleConstURST G r c p B Q x f) →
        ∃ T : UndirRootedTree G r,
          (T.cost c ≤ C * B * Real.sqrt n * Real.log n ∧ Q / 2 ≤ T.prize p) ∨
          (T.cost c ≤ F ∧ Q / (2 * Real.sqrt n) ≤ T.prize p) := by
  classical
  rintro ⟨C, hC_pos, hall⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = ⌈48 * max C 1⌉₊ + 3 := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = M ^ 4 := ⟨_, rfl⟩
  have hM_ge3 : 3 ≤ M := by omega
  have hk_ge81 : 81 ≤ k := by
    have h81 : 3 ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hM_ge3 4
    omega
  have hk_ge2 : 2 ≤ k := by omega
  have hk_ge1 : 1 ≤ k := by omega
  obtain ⟨hc, hp0, hp_nn, hp_mono, hp_sub, hBprop, hfeas⟩ := urst_instance_properties hk_ge1
  have hcard_eq := card_urstVertex k
  have hspec := hall k hk_ge2
  dsimp only at hspec
  rw [hcard_eq] at hspec
  obtain ⟨T, hdisj⟩ :=
    hspec hc hp0 hp_nn hp_mono hp_sub hBprop ⟨urstX k, urstFlow k, hfeas⟩
  -- Let `A = {i : Fin k | urstTerm i ∈ T.verts}` and `m = A.card`.
  let A : Finset (Fin k) := Finset.univ.filter fun i ↦ urstTerm i ∈ T.verts
  have hprize_eq : T.prize (urstPrize k) = (A.card : ℝ) := by
    rw [UndirRootedTree.prize_eq]
    dsimp only [urstPrize]
    have hbij : ∑ v ∈ T.verts, urstUnitPrize v = ∑ _i ∈ A, (1 : ℝ) := by
      symm
      refine Finset.sum_bij_ne_zero (fun i _ _ ↦ urstTerm i)
        (fun i hi _ ↦ (Finset.mem_filter.mp hi).2)
        (fun i₁ _ _ i₂ _ _ heq ↦ by simpa [urstTerm] using heq)
        (fun v hv hv0 ↦ ?_)
        (fun _ _ _ ↦ rfl)
      rcases v with _ | (j | j)
      · simp [urstUnitPrize] at hv0
      · simp [urstUnitPrize] at hv0
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩, by simp, rfl⟩
    rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Every `i ∈ A` forces `urstBridge i ∈ T.verts`, plus `urstRoot k ∈ T.verts` (`c = 1`).
  let Bset : Finset (UrstVertex k) := insert (urstRoot k) (A.image urstBridge)
  have hBset_sub : Bset ⊆ T.verts := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv_im
    · exact T.root_mem
    · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hv_im
      exact bridge_mem_of_term_mem T (Finset.mem_filter.mp hiA).2
  have hroot_not_im : urstRoot k ∉ A.image urstBridge := by
    simp [urstRoot, urstBridge]
  obtain ⟨n_r, hn_r_def⟩ : ∃ n_r : ℝ, n_r = ((2 * k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hcost_ge :
      1 + (A.card : ℝ) * n_r ^ 2 ≤ T.cost (urstCost k) := by
    have him_sum :
        ∑ v ∈ A.image urstBridge, urstCost k v =
          (A.card : ℝ) * n_r ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by simpa [urstBridge] using h), hn_r_def]
      simp [urstCost]
    calc
      1 + (A.card : ℝ) * n_r ^ 2
          = urstCost k (urstRoot k) + ∑ v ∈ A.image urstBridge, urstCost k v := by
        rw [him_sum]; rfl
      _ = ∑ v ∈ Bset, urstCost k v := (Finset.sum_insert hroot_not_im).symm
      _ ≤ T.cost (urstCost k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hBset_sub fun v _ _ ↦ (hc v).le
  rw [← hn_r_def] at hdisj
  have hn_r_cast : n_r = 2 * (k : ℝ) + 1 := by
    rw [hn_r_def]
    push_cast
    ring
  have hk81_r : (81 : ℝ) ≤ k := by exact_mod_cast hk_ge81
  have hn_pos : 0 < n_r := by linarith
  rcases hdisj with ⟨hcost1, hprize1⟩ | ⟨hcost2, hprize2⟩
  · -- Refute branch `(i)`: `T.cost ≤ C * B * √n * ln n` and `k / 2 ≤ A.card`.
    rw [hprize_eq] at hprize1
    obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = Real.sqrt (Real.sqrt n_r) := ⟨_, rfl⟩
    have hq_pos : 0 < q := by rw [hq_def]; positivity
    have hq2 : q ^ 2 = Real.sqrt n_r := by
      rw [hq_def]
      exact Real.sq_sqrt (Real.sqrt_nonneg n_r)
    have hq4 : q ^ 4 = n_r := by
      calc
        q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = (Real.sqrt n_r) ^ 2 := by rw [hq2]
        _ = n_r := Real.sq_sqrt hn_pos.le
    have hM_lt_q : (M : ℝ) < q := by
      have hM4 : (M : ℝ) ^ 4 < q ^ 4 := by
        have hk_r : (k : ℝ) = (M : ℝ) ^ 4 := by rw [hk_def]; push_cast; rfl
        have hM_pos : (0 : ℝ) < M := by positivity
        have hM4_pos : 0 < (M : ℝ) ^ 4 := pow_pos hM_pos 4
        linarith
      by_contra hle
      push Not at hle
      have hpow4 : q ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ hq_pos.le hle 4
      linarith
    have h48C_lt_q : 48 * C < q := by
      have hceil : 48 * max C 1 ≤ ⌈48 * max C 1⌉₊ := Nat.le_ceil _
      have hmax : C ≤ max C 1 := le_max_left C 1
      have hM_r : (M : ℝ) = (⌈48 * max C 1⌉₊ : ℝ) + 3 := by rw [hM_def]; push_cast; ring
      linarith
    have hlog_n : Real.log n_r ≤ 4 * q := by
      rw [← hq4, Real.log_pow]
      have hlog_q : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq_pos
      norm_num
      linarith
    have hB_le : n_r ^ 2 + 2 ≤ 2 * q ^ 8 := by
      have h2_le : (2 : ℝ) ≤ n_r ^ 2 := by nlinarith
      have hn2_q8 : n_r ^ 2 = q ^ 8 := by rw [← hq4]; ring
      linarith
    have hcost_lo : q ^ 12 / 6 ≤ T.cost (urstCost k) := by
      have hn_le_3k : n_r ≤ 3 * (k : ℝ) := by linarith
      have hm_ge : n_r / 6 ≤ A.card := by linarith
      have hmul : (n_r / 6) * n_r ^ 2 ≤ (A.card : ℝ) * n_r ^ 2 :=
        mul_le_mul_of_nonneg_right hm_ge (sq_nonneg n_r)
      have hn3_q12 : (n_r / 6) * n_r ^ 2 = q ^ 12 / 6 := by rw [← hq4]; ring
      linarith
    have hcost_hi :
        C * (n_r ^ 2 + 2) * Real.sqrt n_r * Real.log n_r ≤ 8 * C * q ^ 11 := by
      have hsqrt_log : Real.sqrt n_r * Real.log n_r ≤ 4 * q ^ 3 := by
        rw [← hq2]
        have hm := mul_le_mul_of_nonneg_left hlog_n (sq_nonneg q)
        linarith [show q ^ 2 * (4 * q) = 4 * q ^ 3 by ring]
      have hCB_le : C * (n_r ^ 2 + 2) ≤ 2 * C * q ^ 8 := by
        have hm := mul_le_mul_of_nonneg_left hB_le hC_pos.le
        linarith
      have hlog_nn : 0 ≤ Real.log n_r := Real.log_nonneg (by linarith)
      calc
        C * (n_r ^ 2 + 2) * Real.sqrt n_r * Real.log n_r
            = (C * (n_r ^ 2 + 2)) * (Real.sqrt n_r * Real.log n_r) := by ring
        _ ≤ (2 * C * q ^ 8) * (4 * q ^ 3) :=
          mul_le_mul hCB_le hsqrt_log
            (mul_nonneg (Real.sqrt_nonneg _) hlog_nn)
            (by positivity)
        _ = 8 * C * q ^ 11 := by ring
    have hq11_pos : 0 < q ^ 11 := pow_pos hq_pos 11
    have hstrict : 8 * C * q ^ 11 < q ^ 12 / 6 := by
      have hm := mul_lt_mul_of_pos_right h48C_lt_q hq11_pos
      have hrew : q * q ^ 11 = q ^ 12 := by ring
      linarith
    linarith
  · -- Refute branch `(ii)`: `T.cost ≤ n_r^2 + 2` forces `A.card ≤ 1`,
    -- contradicting `k / (2√n) > 1`.
    rw [hprize_eq] at hprize2
    have hn2_gt1 : 1 < n_r ^ 2 := by nlinarith
    have hm_lt2 : (A.card : ℝ) < 2 := by nlinarith
    have hm_nat_lt2 : A.card < 2 := by exact_mod_cast hm_lt2
    have hm_le1 : (A.card : ℝ) ≤ 1 := by
      have : A.card ≤ 1 := by omega
      exact_mod_cast this
    have hk_gt : 2 * Real.sqrt n_r < (k : ℝ) := by
      have hsq_lt : (2 * Real.sqrt n_r) ^ 2 < (k : ℝ) ^ 2 := by
        have hrew : (2 * Real.sqrt n_r) ^ 2 = 4 * n_r := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le]
          ring
        rw [hrew]
        nlinarith
      nlinarith [Real.sqrt_nonneg n_r]
    have hquot_gt1 : 1 < (k : ℝ) / (2 * Real.sqrt n_r) :=
      (one_lt_div (by positivity)).mpr hk_gt
    linarith

end RefutationOfTheorem62

end Papers.arxiv_2211_03653
