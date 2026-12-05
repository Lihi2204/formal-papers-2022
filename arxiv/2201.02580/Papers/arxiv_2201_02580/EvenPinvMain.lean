module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Hessert and Sudipta Mallik,
   "The Inverse of the Incidence Matrix of a Unicyclic Graph", arXiv:2201.02580 (v1),
   https://arxiv.org/abs/2201.02580. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02580.EvenPinvProducts

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Combinatorial Formula for `H * M`, Moore–Penrose Theorem, and Corollaries

This module formalizes the combinatorial formula for `H * M` (, `\eqref{HMeq}`),
the main Moore–Penrose inverse theorem `M⁺ = H`, and the pendant-entry and
cycle-diagonal corollaries from Section 2 of Ryan Hessert and Sudipta Mallik, *"The Inverse of
the Incidence Matrix of a Unicyclic Graph"* (`arXiv:2201.02580v1`,
`main.tex` lines 451–547).

## Main declarations

* `Papers.arxiv_2201_02580.unicyclicPinvCandidate_mul_edgeIncMatrix`,
  `Papers.arxiv_2201_02580.isHermitian_unicyclicPinvCandidate_mul_edgeIncMatrix`:
  combinatorial formula for `H * G.edgeIncMatrix ℝ` and its symmetry (,
  `\eqref{HMeq}`).
* `Papers.arxiv_2201_02580.isMoorePenroseInverse_unicyclicPinvCandidate`,
  `Papers.arxiv_2201_02580.pinv_edgeIncMatrix_eq_unicyclicPinvCandidate`:
  proof that `(G.edgeIncMatrix ℝ).pinv = unicyclicPinvCandidate hU` for every even unicyclic
  graph `G`.
* `Papers.arxiv_2201_02580.pinv_edgeIncMatrix_eq_sub_one_div_iff`,
  `Papers.arxiv_2201_02580.pinv_mul_edgeIncMatrix_diag_eq_iff`:
  pendant characterization of `(G.edgeIncMatrix ℝ).pinv e j = (n - 1) / n` and cycle
  characterization of `((G.edgeIncMatrix ℝ).pinv * G.edgeIncMatrix ℝ) e e = (|C| - 1) / |C|`.

## Source correspondence

* `main.tex` (Section 2, lines 451–547):
  - Theorem (, `\eqref{HMeq}`, lines 453–524):
    `unicyclicPinvCandidate_mul_edgeIncMatrix` and
    `isHermitian_unicyclicPinvCandidate_mul_edgeIncMatrix`.
  - Theorem (, lines 528–537):
    `isMoorePenroseInverse_unicyclicPinvCandidate` and
    `pinv_edgeIncMatrix_eq_unicyclicPinvCandidate`.
  - Unnumbered Corollary (lines 540–547):
    `pinv_edgeIncMatrix_eq_sub_one_div_iff` (part (a)) and
    `pinv_mul_edgeIncMatrix_diag_eq_iff` (part (b)).

## Formalization Notes

See `Papers/arxiv_2201_02580/Errata.lean` and `README.md#formalization-notes` for lines
504–512 inside the informal proof of Theorem  Case 2 Subcase (b), where the
branch-weighted sum is written with $d_{G \setminus e_j}(r_i, t)$ instead of
$d_{G \setminus e_i}(r_i, t)$ and line 507 writes $r_i^* = r_i, s_i^* = s_i$ instead of
$r_j^* = r_j, s_j^* = s_j$.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph
open scoped Matrix

/-! ### 1. Product `H * M` and Symmetry -/

section MatrixProductHM

private lemma edgeEdgeDist_achieved {V : Type*} {G : SimpleGraph V} (a b u v : V) :
    ∃ r ∈ s(a, b), ∃ y ∈ s(u, v), edgeEdgeDist G s(a, b) s(u, v) = G.dist r y ∧
      ∀ x ∈ s(a, b), ∀ z ∈ s(u, v), G.dist r y ≤ G.dist x z := by
  have hle : ∀ x ∈ s(a, b), ∀ z ∈ s(u, v),
      min (min (G.dist a u) (G.dist b u)) (min (G.dist a v) (G.dist b v)) ≤ G.dist x z := by
    intro x hx z hz
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> omega
  have hrw : edgeEdgeDist G s(a, b) s(u, v) =
      min (min (G.dist a u) (G.dist b u)) (min (G.dist a v) (G.dist b v)) := by
    rw [edgeEdgeDist_mk, edgeDist_mk, edgeDist_mk, G.dist_comm (u := u) (v := a),
      G.dist_comm (u := u) (v := b), G.dist_comm (u := v) (v := a),
      G.dist_comm (u := v) (v := b)]
  rw [hrw]
  rcases min_choice (min (G.dist a u) (G.dist b u))
      (min (G.dist a v) (G.dist b v)) with h1 | h1 <;>
    [rcases min_choice (G.dist a u) (G.dist b u) with h2 | h2;
     rcases min_choice (G.dist a v) (G.dist b v) with h2 | h2] <;>
    exact ⟨_, by simp, _, by simp, h1.trans h2,
      fun x hx z hz ↦ by rw [← h2, ← h1]; exact hle x hx z hz⟩

private lemma exists_endpoints_edgeEdgeDist_deleteEdge {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hU : G.IsUnicyclic) {e₁ e₂ : G.edgeFinset} (hne : e₁ ≠ e₂)
    (he₁ : e₁.1 ∈ (unicyclicCycle hU).edges) (_ : e₂.1 ∈ (unicyclicCycle hU).edges) :
    ∃ r₁ ∈ e₁.1, ∃ r₂ s₂ : V, e₂.1 = s(r₂, s₂) ∧
      (G.deleteEdges {e₁.1}).dist r₁ s₂ = edgeEdgeDist G e₁.1 e₂.1 ∧
      (G.deleteEdges {e₁.1}).dist r₁ r₂ = (G.deleteEdges {e₁.1}).dist r₁ s₂ + 1 := by
  classical
  rcases e₁ with ⟨e₁v, he₁_fin⟩
  rcases e₂ with ⟨e₂v, he₂_fin⟩
  have hne_val : e₁v ≠ e₂v := fun h ↦ hne (Subtype.ext h)
  induction e₁v using Sym2.ind with
  | _ a b => induction e₂v using Sym2.ind with
    | _ u v =>
      obtain ⟨r₁, hr₁, s₂, hs₂, hdist_eq, hmin⟩ := edgeEdgeDist_achieved (G := G) a b u v
      obtain ⟨s₁, hs₁_eq⟩ : ∃ s₁ : V, s(a, b) = s(r₁, s₁) := by
        rcases Sym2.mem_iff.mp hr₁ with rfl | rfl <;> [exact ⟨b, rfl⟩; exact ⟨a, Sym2.eq_swap⟩]
      obtain ⟨r₂, hr₂_eq⟩ : ∃ r₂ : V, s(u, v) = s(r₂, s₂) := by
        rcases Sym2.mem_iff.mp hs₂ with rfl | rfl <;> [exact ⟨v, Sym2.eq_swap⟩; exact ⟨u, rfl⟩]
      have hT : (G.deleteEdges {s(a, b)}).IsTree := hU.deleteEdge_isTree_of_mem he₁
      obtain ⟨p, hp, hplen⟩ := hU.1.exists_path_of_dist r₁ s₂
      have hnot_mem : s(a, b) ∉ p.edges := by
        intro hmem
        have hmem' : s(r₁, s₁) ∈ p.edges := hs₁_eq ▸ hmem
        have hs₁_supp := p.snd_mem_support_of_mem_edges hmem'
        have hne_rs : r₁ ≠ s₁ :=
          (by simpa [hs₁_eq] using G.mem_edgeFinset.mp he₁_fin : G.Adj r₁ s₁).ne
        have hsnd_eq : s₁ = p.snd := by
          cases p with
          | nil => simp at hmem'
          | @cons _ w _ _ q =>
            rw [Walk.edges_cons, List.mem_cons] at hmem'
            rcases hmem' with heq | hq
            · simpa using Sym2.congr_right.mp heq
            · have hnodup := hp.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnodup
              exact (hnodup.1 (q.fst_mem_support_of_mem_edges hq)).elim
        have htake_pos : 0 < (p.takeUntil s₁ hs₁_supp).length := by
          by_contra h0
          exact hne_rs (Walk.Nil.eq (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)))
        have hsplit := (Walk.length_append (p.takeUntil s₁ hs₁_supp)
          (p.dropUntil s₁ hs₁_supp)).symm.trans (congrArg Walk.length (Walk.take_spec p hs₁_supp))
        have hle_drop := dist_le (p.dropUntil s₁ hs₁_supp)
        have hmin' := hmin s₁ (hs₁_eq ▸ Sym2.mem_mk_right r₁ s₁) s₂ hs₂
        omega
      have hdist_del : (G.deleteEdges {s(a, b)}).dist r₁ s₂ = edgeEdgeDist G s(a, b) s(u, v) := by
        have hle1 := (hT.connected r₁ s₂).dist_anti (deleteEdges_le {s(a, b)})
        have hle2 : (G.deleteEdges {s(a, b)}).dist r₁ s₂ ≤ G.dist r₁ s₂ := by
          have hd := dist_le (p.toDeleteEdge s(a, b) hnot_mem)
          rw [Walk.length_transfer, hplen] at hd
          exact hd
        rw [le_antisymm hle2 hle1, ← hdist_eq]
      have hadj₂ : G.Adj s₂ r₂ :=
        (by simpa [hr₂_eq] using G.mem_edgeFinset.mp he₂_fin : G.Adj r₂ s₂).symm
      have hadjT : (G.deleteEdges {s(a, b)}).Adj s₂ r₂ := deleteEdges_adj.mpr ⟨hadj₂, fun hmem ↦ by
        rw [Set.mem_singleton_iff, Sym2.eq_swap, ← hr₂_eq] at hmem
        exact hne_val hmem.symm⟩
      have hle_r₂ : (G.deleteEdges {s(a, b)}).dist r₁ s₂ ≤
          (G.deleteEdges {s(a, b)}).dist r₁ r₂ := by
        have h1 := (hT.connected r₁ r₂).dist_anti (deleteEdges_le {s(a, b)})
        have h2 := hmin r₁ hr₁ r₂ (hr₂_eq ▸ Sym2.mem_mk_left r₂ s₂)
        omega
      have hstep : (G.deleteEdges {s(a, b)}).dist r₁ r₂ =
          (G.deleteEdges {s(a, b)}).dist r₁ s₂ + 1 := by
        rcases hT.dist_eq_dist_add_one_of_adj r₁ hadjT with hplus | hminus <;> [omega; exact hminus]
      exact ⟨r₁, hr₁, r₂, s₂, hr₂_eq, hdist_del, hstep⟩

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma nonCycle_offDiag_mul_eq_zero (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {e₁ : G.edgeFinset} (he₁ : e₁.1 ∉ (unicyclicCycle hU).edges) {u v : V}
    (hadj₂ : G.Adj u v) (hne : s(u, v) ≠ e₁.1) :
    unicyclicPinvCandidate hU e₁ u + unicyclicPinvCandidate hU e₁ v = 0 := by
  obtain ⟨r, s, he₁_eq, hadj₁, hr_cyc, hs_non⟩ :=
    exists_split_endpoints_of_notMem hU (G.mem_edgeFinset.mp e₁.2) he₁
  obtain ⟨col⟩ := coloringBool_of_isBipartite hBip
  have hcol_ne : col u ≠ col v := col.valid hadj₂
  have hneg_uv : (if col u then (1 : ℝ) else -1) + (if col v then 1 else -1) = 0 := by
    cases hcu : col u <;> cases hcv : col v <;> simp_all
  have hsame := adj_mem_nonCycleCompVerts_iff_of_ne hU hadj₂ hne
  have hfac : ∀ (w : V) (c : ℝ),
      ((if col w then (1 : ℝ) else -1) * (if col u then 1 else -1) * c / (Fintype.card V : ℝ)) +
        ((if col w then 1 else -1) * (if col v then 1 else -1) * c / (Fintype.card V : ℝ)) = 0 :=
    fun w c ↦ by
      calc _ = (if col w then (1 : ℝ) else -1) *
            ((if col u then (1 : ℝ) else -1) + (if col v then 1 else -1)) * c /
            (Fintype.card V : ℝ) := by ring
        _ = 0 := by rw [hneg_uv, mul_zero, zero_mul, zero_div]
  by_cases hu_non : u ∈ nonCycleCompVerts hU e₁.1
  · have hv_non := hsame.mp hu_non
    rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU he₁ hu_non,
      unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU he₁ hv_non,
      edgeDist_eq_dist_of_mem_nonCycleCompVerts hU he₁_eq hadj₁ hr_cyc hs_non hu_non,
      edgeDist_eq_dist_of_mem_nonCycleCompVerts hU he₁_eq hadj₁ hr_cyc hs_non hv_non,
      neg_one_pow_dist_eq_colorSign hU.1 col s u, neg_one_pow_dist_eq_colorSign hU.1 col s v]
    exact hfac s _
  · have hu_cyc : u ∈ cycleCompVerts hU e₁.1 := by
      by_contra hnot
      exact hu_non ((mem_nonCycleCompVerts_iff hU).mpr hnot)
    have hv_cyc : v ∈ cycleCompVerts hU e₁.1 := by
      by_contra hnot
      exact hu_non (hsame.mpr ((mem_nonCycleCompVerts_iff hU).mpr hnot))
    rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU he₁ hu_cyc,
      unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU he₁ hv_cyc,
      edgeDist_eq_dist_of_mem_cycleCompVerts hU he₁_eq hadj₁ hr_cyc hs_non hu_cyc,
      edgeDist_eq_dist_of_mem_cycleCompVerts hU he₁_eq hadj₁ hr_cyc hs_non hv_cyc,
      neg_one_pow_dist_eq_colorSign hU.1 col r u, neg_one_pow_dist_eq_colorSign hU.1 col r v]
    exact hfac r _

/-- Combinatorial formula for the product `H * G.edgeIncMatrix ℝ` on an even unicyclic graph `G`
(, `\eqref{HMeq}`). -/
theorem unicyclicPinvCandidate_mul_edgeIncMatrix (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) (e₁ e₂ : G.edgeFinset) :
    (unicyclicPinvCandidate hU * G.edgeIncMatrix ℝ) e₁ e₂ =
      if e₁ = e₂ ∧ e₁.1 ∉ (unicyclicCycle hU).edges then 1
      else if e₁ = e₂ ∧ e₁.1 ∈ (unicyclicCycle hU).edges then
        (((unicyclicCycle hU).length : ℝ) - 1) / ((unicyclicCycle hU).length : ℝ)
      else if e₁ ≠ e₂ ∧ e₁.1 ∈ (unicyclicCycle hU).edges ∧ e₂.1 ∈ (unicyclicCycle hU).edges then
        (-1 : ℝ) ^ edgeEdgeDist G e₁.1 e₂.1 / ((unicyclicCycle hU).length : ℝ)
      else 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := four_le_card hU hBip; omega)
  have hc : ((unicyclicCycle hU).length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := four_le_unicyclicCycle_length hU hBip; omega)
  by_cases he₁ : e₁.1 ∈ (unicyclicCycle hU).edges
  · by_cases heq : e₁ = e₂
    · subst heq
      simp only [he₁, not_true_eq_false, and_false, ↓reduceIte, and_self]
      let r := e₁.1.out.1
      let s := e₁.1.out.2
      have hout : e₁.1 = s(r, s) := e₁.1.mk_fst_out_snd_out.symm
      have hr_mem := Sym2.out_fst_mem e₁.1
      have hr_cyc := mem_unicyclicCycleVerts_of_mem_edges hU he₁ hr_mem
      have hs_cyc := mem_unicyclicCycleVerts_of_mem_edges hU he₁ (Sym2.out_snd_mem e₁.1)
      rw [mul_edgeIncMatrix_apply _ e₁ (r := r) (s := s) hout,
        unicyclicPinvCandidate_apply_of_mem hU hBip he₁ hr_mem r,
        unicyclicPinvCandidate_apply_of_mem hU hBip he₁ hr_mem s,
        closestCycleVertex_eq_self hU hr_cyc, closestCycleVertex_eq_self hU hs_cyc,
        dist_self, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add]
      have hrs_sum : (G.deleteEdges {e₁.1}).dist r s = (unicyclicCycle hU).length - 1 := by
        have h0 := sum_dist_cycle_endpoints_deleteEdge hU (hout ▸ he₁) hs_cyc
        rwa [← hout, dist_self, add_zero] at h0
      have hodd_rs : Odd ((G.deleteEdges {e₁.1}).dist r s) := by
        rw [hrs_sum]
        obtain ⟨k, hk⟩ := (isBipartite_iff_even_unicyclicCycle_length hU).mp hBip
        have h3 := three_le_unicyclicCycle_length hU
        exact ⟨k - 1, by omega⟩
      have hdist_rs_R : ((G.deleteEdges {e₁.1}).dist r s : ℝ) =
          ((unicyclicCycle hU).length : ℝ) - 1 := by
        have h3 := three_le_unicyclicCycle_length hU
        have hcast : ((G.deleteEdges {e₁.1}).dist r s : ℝ) =
            (((unicyclicCycle hU).length - 1 : ℕ) : ℝ) := by exact_mod_cast hrs_sum
        rwa [Nat.cast_sub (by omega : 1 ≤ (unicyclicCycle hU).length), Nat.cast_one] at hcast
      rw [hodd_rs.neg_one_pow, hdist_rs_R]
      field_simp [hn, hc]
      ring
    · by_cases he₂ : e₂.1 ∈ (unicyclicCycle hU).edges
      · simp only [heq, false_and, ↓reduceIte, he₁, he₂, ne_eq, not_false_eq_true, and_self]
        obtain ⟨r₁, hr₁, r₂, s₂, hr₂_eq, hdist_del, hstep⟩ :=
          exists_endpoints_edgeEdgeDist_deleteEdge hU heq he₁ he₂
        rw [mul_edgeIncMatrix_apply _ e₁ (r := r₂) (s := s₂) hr₂_eq,
          unicyclicPinvCandidate_apply_of_mem hU hBip he₁ hr₁ r₂,
          unicyclicPinvCandidate_apply_of_mem hU hBip he₁ hr₁ s₂,
          closestCycleVertex_eq_self hU
            (mem_unicyclicCycleVerts_of_mem_edges hU he₂ (hr₂_eq ▸ Sym2.mem_mk_left r₂ s₂)),
          closestCycleVertex_eq_self hU
            (mem_unicyclicCycleVerts_of_mem_edges hU he₂ (hr₂_eq ▸ Sym2.mem_mk_right r₂ s₂)),
          hstep, pow_succ', hdist_del]
        push_cast
        field_simp [hn, hc]
        ring
      · simp only [heq, false_and, ↓reduceIte, he₂, and_false]
        rcases e₂ with ⟨e₂v, he₂_fin⟩
        induction e₂v using Sym2.ind with
        | _ u v =>
          have hadj₂ : G.Adj u v := by simpa using G.mem_edgeFinset.mp he₂_fin
          let r₁ := e₁.1.out.1
          have hr₁ := Sym2.out_fst_mem e₁.1
          rw [mul_edgeIncMatrix_apply _ e₁ (r := u) (s := v) rfl,
            unicyclicPinvCandidate_apply_of_mem hU hBip he₁ hr₁ u,
            unicyclicPinvCandidate_apply_of_mem hU hBip he₁ hr₁ v,
            closestCycleVertex_eq_of_adj_of_notMem hU hadj₂ he₂]
          have hT := hU.deleteEdge_isTree_of_mem he₁
          have hadjT : (G.deleteEdges {e₁.1}).Adj u v := deleteEdges_adj.mpr
            ⟨hadj₂, fun hmem ↦ heq (Subtype.ext (Set.mem_singleton_iff.mp hmem).symm)⟩
          have hneg : (-1 : ℝ) ^ (G.deleteEdges {e₁.1}).dist r₁ u +
              (-1 : ℝ) ^ (G.deleteEdges {e₁.1}).dist r₁ v = 0 := by
            rcases hT.dist_eq_dist_add_one_of_adj r₁ hadjT with h | h <;>
              [rw [h, pow_succ']; rw [h, pow_succ']] <;> ring
          rw [← add_div, ← add_mul, hneg, zero_mul, zero_div]
  · by_cases heq : e₁ = e₂
    · subst heq
      simp only [he₁, not_false_eq_true, and_self, ↓reduceIte]
      obtain ⟨r, s, he₁_eq, _, hr_cyc, hs_non⟩ :=
        exists_split_endpoints_of_notMem hU (G.mem_edgeFinset.mp e₁.2) he₁
      rw [mul_edgeIncMatrix_apply _ e₁ (r := r) (s := s) he₁_eq,
        unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU he₁ hr_cyc,
        unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU he₁ hs_non,
        hU.1.edgeDist_eq_zero_iff.mpr (he₁_eq ▸ Sym2.mem_mk_left r s),
        hU.1.edgeDist_eq_zero_iff.mpr (he₁_eq ▸ Sym2.mem_mk_right r s),
        pow_zero, one_mul]
      have htot : ((cycleCompVerts hU e₁.1).card : ℝ) +
          ((nonCycleCompVerts hU e₁.1).card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast card_cycleCompVerts_add_card_nonCycleCompVerts hU e₁.1
      field_simp [hn]
      linarith
    · simp only [heq, false_and, ↓reduceIte, he₁, and_false]
      rcases e₂ with ⟨e₂v, he₂_fin⟩
      induction e₂v using Sym2.ind with
      | _ u v =>
        have hadj₂ : G.Adj u v := by simpa using G.mem_edgeFinset.mp he₂_fin
        rw [mul_edgeIncMatrix_apply _ e₁ (r := u) (s := v) rfl]
        exact nonCycle_offDiag_mul_eq_zero hU hBip he₁ hadj₂ (fun h ↦ heq (Subtype.ext h.symm))

/-- Symmetry (Hermitian property) of `unicyclicPinvCandidate hU * G.edgeIncMatrix ℝ` for
any even unicyclic graph `G`. -/
theorem isHermitian_unicyclicPinvCandidate_mul_edgeIncMatrix (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) : (unicyclicPinvCandidate hU * G.edgeIncMatrix ℝ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun e₁ e₂ ↦ ?_
  rw [star_trivial, unicyclicPinvCandidate_mul_edgeIncMatrix hU hBip e₂ e₁,
    unicyclicPinvCandidate_mul_edgeIncMatrix hU hBip e₁ e₂]
  by_cases heq : e₁ = e₂
  · subst heq
    simp
  · have hne : e₂ ≠ e₁ := Ne.symm heq
    simp only [heq, hne, false_and, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hmem : e₁.1 ∈ (unicyclicCycle hU).edges ∧ e₂.1 ∈ (unicyclicCycle hU).edges
    · simp only [hmem, and_self, ↓reduceIte, edgeEdgeDist_comm]
    · have hmem' : ¬(e₂.1 ∈ (unicyclicCycle hU).edges ∧ e₁.1 ∈ (unicyclicCycle hU).edges) :=
        fun h ↦ hmem ⟨h.2, h.1⟩
      simp [hmem, hmem']

end MatrixProductHM

/-! ### 2. Moore–Penrose Inverse Theorem and Corollaries -/

section MainTheoremAndCorollaries

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- `unicyclicPinvCandidate hU` is the Moore–Penrose inverse of `G.edgeIncMatrix ℝ` for any
even unicyclic graph `G`. -/
theorem isMoorePenroseInverse_unicyclicPinvCandidate (hU : G.IsUnicyclic) (hBip : G.IsBipartite) :
    Matrix.IsMoorePenroseInverse (G.edgeIncMatrix ℝ) (unicyclicPinvCandidate hU) := by
  let H := unicyclicPinvCandidate hU
  have hSM := distSignMatrix_mul_edgeIncMatrix_eq_zero hU.1 hBip
  have hHS := unicyclicPinvCandidate_mul_distSignMatrix hU hBip
  have hMH := edgeIncMatrix_mul_unicyclicPinvCandidate hU hBip
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, isHermitian_unicyclicPinvCandidate_mul_edgeIncMatrix hU hBip⟩
  · rw [hMH, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hSM, smul_zero, sub_zero]
  · rw [Matrix.mul_assoc, hMH, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      hHS, smul_zero, sub_zero]
  · rw [hMH]
    exact Matrix.isHermitian_one.sub ((distSignMatrix_isHermitian G).smul (star_trivial _))

/-- Explicit formula for `(G.edgeIncMatrix ℝ).pinv` on an even unicyclic graph `G`. -/
theorem pinv_edgeIncMatrix_eq_unicyclicPinvCandidate (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) :
    (G.edgeIncMatrix ℝ).pinv = unicyclicPinvCandidate hU :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_unicyclicPinvCandidate hU hBip)

private lemma unicyclicPinvCandidate_ne_sub_one_div_of_mem (hU : G.IsUnicyclic)
    (hBip : G.IsBipartite) {e : G.edgeFinset} (he : e.1 ∈ (unicyclicCycle hU).edges) (j : V) :
    unicyclicPinvCandidate hU e j ≠ ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  intro heq
  have h4n := four_le_card hU hBip
  have h4c := four_le_unicyclicCycle_length hU hBip
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < ((unicyclicCycle hU).length : ℝ) := by positivity
  let a := e.1.out.1
  let b := e.1.out.2
  have hout : e.1 = s(a, b) := e.1.mk_fst_out_snd_out.symm
  have hpar := deleteEdge_dist_opposite_parity hU hBip (hout ▸ he) j
  rw [← hout] at hpar
  obtain ⟨r, hr_mem, hr_pow⟩ : ∃ r ∈ e.1, (-1 : ℝ) ^ (G.deleteEdges {e.1}).dist r j = 1 := by
    rcases Nat.even_or_odd ((G.deleteEdges {e.1}).dist a j) with ha | ha <;>
      [exact ⟨a, Sym2.out_fst_mem e.1, ha.neg_one_pow⟩;
       exact ⟨b, Sym2.out_snd_mem e.1, by rw [ha.neg_one_pow] at hpar; linarith⟩]
  have hr_cyc := mem_unicyclicCycleVerts_of_mem_edges hU he hr_mem
  rw [unicyclicPinvCandidate_apply_of_mem hU hBip he hr_mem j, hr_pow, one_mul] at heq
  have hsum_le : ∑ t ∈ unicyclicCycleVerts hU,
      (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist r t : ℝ) ≤
      ((Fintype.card V : ℝ) - 1) * (((unicyclicCycle hU).length : ℝ) - 1) := by
    rw [← Finset.add_sum_erase _ _ hr_cyc, dist_self, Nat.cast_zero, mul_zero, zero_add]
    have hterm_le : ∀ t ∈ (unicyclicCycleVerts hU).erase r,
        (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist r t : ℝ) ≤
          (branchSize hU t : ℝ) * (((unicyclicCycle hU).length : ℝ) - 1) := fun t ht ↦ by
      obtain ⟨s', hs'_eq⟩ : ∃ s' : V, e.1 = s(r, s') := by
        rw [hout, Sym2.mem_iff] at hr_mem
        rcases hr_mem with rfl | rfl <;> [exact ⟨b, hout⟩; exact ⟨a, hout.trans Sym2.eq_swap⟩]
      have hcast := sum_deleteEdge_dist_endpoints_real hU (hs'_eq ▸ he) (Finset.mem_of_mem_erase ht)
      rw [← hs'_eq] at hcast
      have h0 : (0 : ℝ) ≤ ((G.deleteEdges {e.1}).dist s' t : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h1 := Finset.sum_le_sum hterm_le
    rw [← Finset.sum_mul] at h1
    have htot0 : ∑ t ∈ unicyclicCycleVerts hU, (branchSize hU t : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast sum_branchSize_eq_card hU
    rw [← Finset.add_sum_erase (unicyclicCycleVerts hU) (fun t ↦ (branchSize hU t : ℝ)) hr_cyc]
      at htot0
    have hbr1 : (1 : ℝ) ≤ branchSize hU r := by exact_mod_cast one_le_branchSize hU hr_cyc
    have hc4 : (4 : ℝ) ≤ ((unicyclicCycle hU).length : ℝ) := by exact_mod_cast h4c
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hnonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) *
      ((G.deleteEdges {e.1}).dist r (closestCycleVertex hU j) : ℝ) := by positivity
  rw [div_eq_div_iff (mul_ne_zero hn_pos.ne' hc_pos.ne') hn_pos.ne'] at heq
  have heq_mul := mul_right_cancel₀ hn_pos.ne' (by linarith : (-(Fintype.card V : ℝ) *
      ((G.deleteEdges {e.1}).dist r (closestCycleVertex hU j) : ℝ) +
      ∑ t ∈ unicyclicCycleVerts hU,
        (branchSize hU t : ℝ) * ((G.deleteEdges {e.1}).dist r t : ℝ)) * (Fintype.card V : ℝ) =
      (((Fintype.card V : ℝ) - 1) * ((unicyclicCycle hU).length : ℝ)) * (Fintype.card V : ℝ))
  have hn4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4n
  have hlt : ((Fintype.card V : ℝ) - 1) * (((unicyclicCycle hU).length : ℝ) - 1) <
      ((Fintype.card V : ℝ) - 1) * ((unicyclicCycle hU).length : ℝ) := by linarith
  linarith

private lemma isPendant_of_nonCycle_sub_one_div (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    {e : G.edgeFinset} (he_cyc : e.1 ∉ (unicyclicCycle hU).edges) {j : V}
    (hj_non : j ∈ nonCycleCompVerts hU e.1)
    (heq : unicyclicPinvCandidate hU e j = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) :
    G.IsPendant j ∧ j ∈ e.1 := by
  have h4n := four_le_card hU hBip
  have hn4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4n
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU he_cyc hj_non] at heq
  have hmul := mul_right_cancel₀ hn_pos.ne' ((div_eq_div_iff hn_pos.ne' hn_pos.ne').mp heq)
  have heSet := G.mem_edgeFinset.mp e.2
  have hnon_pos := Finset.card_pos.mpr (nonCycleCompVerts_nonempty_of_notMem hU heSet he_cyc)
  have htot := card_cycleCompVerts_add_card_nonCycleCompVerts hU e.1
  have hcyc_eq : (cycleCompVerts hU e.1).card = Fintype.card V - 1 := by
    rcases Nat.even_or_odd (G.edgeDist j e.1) with hd | hd
    · rw [hd.neg_one_pow, one_mul] at hmul
      have h0 : ((cycleCompVerts hU e.1).card : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
        exact hmul
      exact Nat.cast_injective h0
    · exfalso
      rw [hd.neg_one_pow] at hmul
      have h0 : (0 : ℝ) ≤ ((cycleCompVerts hU e.1).card : ℝ) := by positivity
      linarith
  obtain ⟨j', hj'_eq⟩ := Finset.card_eq_one.mp (by omega : (nonCycleCompVerts hU e.1).card = 1)
  have hj_eq : j = j' := by
    rw [hj'_eq, Finset.mem_singleton] at hj_non
    exact hj_non
  obtain ⟨r, s, he_eq, hadj, _, hs_non⟩ := exists_split_endpoints_of_notMem hU heSet he_cyc
  have hs_eq : s = j := by
    rw [hj'_eq, Finset.mem_singleton] at hs_non
    exact hs_non.trans hj_eq.symm
  rw [hs_eq] at he_eq hadj
  have hneigh : G.neighborFinset j = {r} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun h_jw ↦ by_contra fun hwr ↦ ?_, fun h ↦ h ▸ hadj.symm⟩
    have hne_e : s(j, w) ≠ e.1 := by
      rw [he_eq]
      intro h_eq
      rw [Sym2.eq_iff] at h_eq
      rcases h_eq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hadj.ne h1.symm; exact hwr h2]
    have hw_non := (adj_mem_nonCycleCompVerts_iff_of_ne hU h_jw hne_e).mp hj_non
    rw [hj'_eq, Finset.mem_singleton, ← hj_eq] at hw_non
    exact h_jw.ne hw_non.symm
  refine ⟨?_, he_eq ▸ Sym2.mem_mk_right r j⟩
  rw [isPendant_iff, ← card_neighborFinset_eq_degree, hneigh, Finset.card_singleton]

/-- An entry `(G.edgeIncMatrix ℝ).pinv e j` equals `(n - 1) / n` if and only if `j` is a
pendant vertex incident with `e`. -/
theorem pinv_edgeIncMatrix_eq_sub_one_div_iff (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    (e : G.edgeFinset) (j : V) :
    (G.edgeIncMatrix ℝ).pinv e j = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ↔
      G.IsPendant j ∧ j ∈ e.1 := by
  rw [pinv_edgeIncMatrix_eq_unicyclicPinvCandidate hU hBip]
  have h4n := four_le_card hU hBip
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hn4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4n
  constructor
  · intro heq
    by_cases he_cyc : e.1 ∈ (unicyclicCycle hU).edges
    · exact absurd heq (unicyclicPinvCandidate_ne_sub_one_div_of_mem hU hBip he_cyc j)
    · by_cases hj_non : j ∈ nonCycleCompVerts hU e.1
      · exact isPendant_of_nonCycle_sub_one_div hU hBip he_cyc hj_non heq
      · exfalso
        have hj_cyc : j ∈ cycleCompVerts hU e.1 := by
          by_contra hnot
          exact hj_non ((mem_nonCycleCompVerts_iff hU).mpr hnot)
        rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_cycleCompVerts hU he_cyc hj_cyc] at heq
        have hmul := mul_right_cancel₀ hn_pos.ne' ((div_eq_div_iff hn_pos.ne' hn_pos.ne').mp heq)
        have hcyc_ge : 4 ≤ (cycleCompVerts hU e.1).card := by
          have hcard := Finset.card_le_card (unicyclicCycleVerts_subset_cycleCompVerts hU e.1)
          have h4c := four_le_unicyclicCycle_length hU hBip
          rw [card_unicyclicCycleVerts_eq_length] at hcard
          omega
        have htot := card_cycleCompVerts_add_card_nonCycleCompVerts hU e.1
        have hnon_le : ((nonCycleCompVerts hU e.1).card : ℝ) ≤ (Fintype.card V : ℝ) - 4 := by
          have h0 : ((nonCycleCompVerts hU e.1).card : ℝ) ≤ ((Fintype.card V - 4 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (nonCycleCompVerts hU e.1).card ≤ Fintype.card V - 4)
          rwa [Nat.cast_sub (by omega : 4 ≤ Fintype.card V)] at h0
        rcases Nat.even_or_odd (G.edgeDist j e.1) with hd | hd
        · rw [hd.neg_one_pow, one_mul] at hmul
          linarith
        · rw [hd.neg_one_pow] at hmul
          have h0 : (0 : ℝ) ≤ ((nonCycleCompVerts hU e.1).card : ℝ) := by positivity
          linarith
  · rintro ⟨hp, hj_mem⟩
    have hj_not_cyc : j ∉ unicyclicCycleVerts hU := fun hj_cyc ↦ by
      obtain ⟨w, c₀, hc₀, hceq₀⟩ := (unicyclicCycle hU).exists_ofWalk_eq
      have h2 := two_le_degree_of_mem_cycle_support hc₀
        ((mem_support_of_mem_unicyclicCycleVerts hU hc₀ hceq₀).mp hj_cyc)
      rw [isPendant_iff] at hp
      omega
    have he_not : e.1 ∉ (unicyclicCycle hU).edges :=
      fun hc ↦ hj_not_cyc (mem_unicyclicCycleVerts_of_mem_edges hU hc hj_mem)
    obtain ⟨u, _, huniq⟩ := hp.existsUnique_adj
    have he_eq : e.1 = s(j, u) := by
      have hout := e.1.mk_fst_out_snd_out
      have hadj_out : G.Adj e.1.out.1 e.1.out.2 := by
        have hmem := G.mem_edgeFinset.mp e.2
        rwa [← hout, mem_edgeSet] at hmem
      rw [← hout, Sym2.mem_iff] at hj_mem
      rcases hj_mem with h1 | h2
      · have h2' := huniq _ (h1 ▸ hadj_out)
        rw [← hout, h1, h2']
      · have h1' := huniq _ (h2 ▸ hadj_out.symm)
        rw [← hout, h1', h2, Sym2.eq_swap]
    have hreach_j : ∀ x, (G.deleteEdges {e.1}).Reachable j x → x = j := fun x ⟨q⟩ ↦ by
      cases q with
      | nil => rfl
      | @cons _ y _ hdy _ =>
        obtain ⟨hjy, hne⟩ := deleteEdges_adj.mp hdy
        exact absurd (by rw [Set.mem_singleton_iff, he_eq, huniq y hjy]) hne
    have hj_non : j ∈ nonCycleCompVerts hU e.1 := by
      by_contra hj_not_non
      have hj_cyc : j ∈ cycleCompVerts hU e.1 := by
        by_contra hnot
        exact hj_not_non ((mem_nonCycleCompVerts_iff hU).mpr hnot)
      obtain ⟨u₀, hu₀⟩ := unicyclicCycleVerts_nonempty hU
      exact hj_not_cyc ((hreach_j u₀
        ((mem_cycleCompVerts_iff_of_notMem hU he_not hu₀ j).mp hj_cyc).symm) ▸ hu₀)
    have hnon_eq : nonCycleCompVerts hU e.1 = {j} := by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨fun hx ↦ hreach_j x (reachable_deleteEdges_of_mem_nonCycleCompVerts hU
        (G.mem_edgeFinset.mp e.2) he_not hj_non hx), fun h ↦ h ▸ hj_non⟩
    have hcyc_card_R : ((cycleCompVerts hU e.1).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have htot := card_cycleCompVerts_add_card_nonCycleCompVerts hU e.1
      rw [hnon_eq, Finset.card_singleton] at htot
      have h0 : ((cycleCompVerts hU e.1).card : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (cycleCompVerts hU e.1).card = Fintype.card V - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at h0
    rw [unicyclicPinvCandidate_apply_of_notMem_of_mem_nonCycleCompVerts hU he_not hj_non,
      hU.1.edgeDist_eq_zero_iff.mpr hj_mem, pow_zero, one_mul, hcyc_card_R]

/-- The `(e, e)` diagonal entry of `(G.edgeIncMatrix ℝ).pinv * G.edgeIncMatrix ℝ` equals
`(|C| - 1) / |C|` if and only if `e` lies on the unique cycle `unicyclicCycle hU`. -/
theorem pinv_mul_edgeIncMatrix_diag_eq_iff (hU : G.IsUnicyclic) (hBip : G.IsBipartite)
    (e : G.edgeFinset) :
    ((G.edgeIncMatrix ℝ).pinv * G.edgeIncMatrix ℝ) e e =
      (((unicyclicCycle hU).length : ℝ) - 1) / ((unicyclicCycle hU).length : ℝ) ↔
      e.1 ∈ (unicyclicCycle hU).edges := by
  rw [pinv_edgeIncMatrix_eq_unicyclicPinvCandidate hU hBip,
    unicyclicPinvCandidate_mul_edgeIncMatrix hU hBip e e]
  have h4c := four_le_unicyclicCycle_length hU hBip
  have hc_pos : (0 : ℝ) < (unicyclicCycle hU).length := by positivity
  by_cases he : e.1 ∈ (unicyclicCycle hU).edges
  · simp [he]
  · simp only [he, not_false_eq_true, and_self, ↓reduceIte, iff_false]
    intro heq
    have h1 := (div_eq_one_iff_eq hc_pos.ne').mp heq.symm
    linarith

end MainTheoremAndCorollaries

end Papers.arxiv_2201_02580
