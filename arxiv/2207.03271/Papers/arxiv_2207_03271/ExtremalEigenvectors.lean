module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Ni, Lele Liu, Liying Kang, "Spectral
   Turán-Type Problems on Cancellative Hypergraphs", arXiv:2207.03271,
   https://arxiv.org/abs/2207.03271, DOI: https://doi.org/10.37236/12345. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03271.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Eigenvectors and Vertex-Switching Chains for Cancellative Hypergraphs

Eigenvector positivity, non-adjacent coordinate symmetry, spectral-preserving vertex switching,
finite link-graph saturation chains, and min-max coordinate ratio bounds for 3-uniform hypergraphs
in `spectralExtremalCancellative p n`, from Subsection 3.2 of Zhenyu Ni, Lele Liu, and Liying
Kang, *Spectral Turán-Type Problems on Cancellative Hypergraphs* (`arXiv:2207.03271`,
`main.tex`), proved under standard Lean axioms.

## Source correspondence

- `main.tex` Subsection 3.2 (`L327–336`):
  `pSpectralRadius_pos_of_mem_spectralExtremalCancellative`,
  `eigenvector_pos_of_mem_spectralExtremalCancellative`.
- `main.tex` Lemma 3.4 (`\label{lem:xu=xv}`, `L333–351`): `lem_xu_eq_xv`,
  `counterexample_lem_xu_eq_xv_two`.
- `main.tex` Lemma 3.5 switching step & chain (`\label{lem:construction}`, `L353–375`, `L424–425`,
  `L560–564`): `lem_construction_switching`, `exists_switching_chain_to_link_saturated`.
- `main.tex` Lemma 3.6 (`\label{lem:xmin-xmax}`, `L379–414`):
  `sum_sdiff_incEdges_edgeProd_ge` (`\eqref{eq:Ev-Eu}`), `lem_xmin_gt_xmax_coord`,
  `lem_xmin_gt_xmax`, `counterexample_lem_xmin_gt_xmax_two`.
-/

public section

namespace Papers.arxiv_2207_03271

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Positivity of Spectral Radius and Eigenvectors on Extremal Cancellative 3-Graphs -/

private lemma eq_empty_of_lt_three {n : ℕ} (hn : n < 3) (H : UniformHypergraph 3 (Fin n)) :
    H = empty 3 (Fin n) := by
  refine UniformHypergraph.ext (edges_empty.symm ▸ eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)
  have hcard := H.edge_card e he
  have hle : #e ≤ n := (card_le_univ e).trans_eq (Fintype.card_fin n)
  omega

private lemma mem_spectralExtremalCancellative_of_lt_three {n : ℕ} (hn : n < 3) (p : ℝ)
    {G : UniformHypergraph 3 (Fin n)} (hG : G.IsCancellative) :
    G ∈ spectralExtremalCancellative p n :=
  mem_spectralExtremalCancellative_iff.mpr ⟨hG, fun H _ ↦ by
    rw [eq_empty_of_lt_three hn H, eq_empty_of_lt_three hn G]⟩

/-- Every `G ∈ spectralExtremalCancellative p n` with `3 ≤ n` and `1 < p` has strictly positive
`p`-spectral radius and a nonempty hyperedge finset. -/
theorem pSpectralRadius_pos_of_mem_spectralExtremalCancellative {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : 1 < p) {G : UniformHypergraph 3 (Fin n)}
    (hG : G ∈ spectralExtremalCancellative p n) :
    0 < G.pSpectralRadius p ∧ G.edges.Nonempty := by
  have hbt_pos : 0 < balancedTripartiteCount n := by
    rw [balancedTripartiteCount_def]; refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_ <;> omega
  have hbt_ne : (balancedTripartite3 n).edges.Nonempty :=
    card_pos.mp (by rwa [card_edges_balancedTripartite3])
  have hpos : 0 < G.pSpectralRadius p :=
    (pSpectralRadius_pos_of_edges_nonempty (by decide) (zero_lt_one.trans hp) hbt_ne).trans_le
      ((mem_spectralExtremalCancellative_iff.mp hG).2 (balancedTripartite3 n)
        (isCancellative_balancedTripartite3 n))
  refine ⟨hpos, ?_⟩
  rcases G.edges.eq_empty_or_nonempty with hemp | hne
  · rw [UniformHypergraph.ext (hemp.trans edges_empty.symm), pSpectralRadius_empty] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hne

private lemma exists_eps_rpow_cube_lt {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε ^ p) ^ (3 : ℝ) < (1 + 3 * c * ε) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hbase : 0 < p * c / 3 := by positivity
  let ε : ℝ := min 1 ((p * c / 3) ^ (1 / (p - 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos hbase _)
  have hε_rpow : ε ^ (p - 1) ≤ p * c / 3 := by
    calc ε ^ (p - 1)
        ≤ ((p * c / 3) ^ (1 / (p - 1))) ^ (p - 1) :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hp1.le
      _ = p * c / 3 := by
          rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  set t := ε ^ p
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hε_pos p
  have ht_le_one : t ≤ 1 := Real.rpow_le_one hε_pos.le (min_le_left _ _) hp0.le
  have ht_decomp : t = ε * ε ^ (p - 1) := by
    dsimp [t]; conv_lhs => rw [show p = 1 + (p - 1) by ring]
    exact Real.rpow_one_add' hε_pos.le (by linarith)
  have hcube_le : (1 + t) ^ (3 : ℝ) ≤ 1 + 7 * t := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht3 : t ^ 3 ≤ t := by nlinarith
    nlinarith
  have hbern : 1 + p * (3 * c * ε) ≤ (1 + 3 * c * ε) ^ p :=
    one_add_mul_self_le_rpow_one_add (by linarith [show 0 ≤ 3 * c * ε by positivity]) hp.le
  have hmul : ε * ε ^ (p - 1) ≤ ε * (p * c / 3) := mul_le_mul_of_nonneg_left hε_rpow hε_pos.le
  exact ⟨ε, hε_pos, by linarith [show 0 < p * c * ε by positivity]⟩

/-- Every nonnegative `p`-eigenvector `x ∈ lpSphereNonneg p (Fin n)` of
`G ∈ spectralExtremalCancellative p n` (`3 ≤ n`, `1 < p`) has strictly positive coordinates. -/
theorem eigenvector_pos_of_mem_spectralExtremalCancellative {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : 1 < p) {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative p n)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg p (Fin n)) (heig : G.IsPEigenvector p x) :
    ∀ u : Fin n, 0 < x u := by
  intro u
  rcases eq_or_lt_of_le ((mem_lpSphereNonneg_iff.mp hx).1 u) with hxu0 | hpos
  · exfalso
    have hxu : x u = 0 := hxu0.symm
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hsum1 : ∑ w : Fin n, x w ^ p = 1 := (mem_lpSphereNonneg_iff.mp hx).2
    obtain ⟨v, _, hv_ne⟩ := exists_ne_zero_of_sum_ne_zero (by rw [hsum1]; exact one_ne_zero)
    have hxv : 0 < x v := lt_of_le_of_ne ((mem_lpSphereNonneg_iff.mp hx).1 v) fun h ↦
      hv_ne (by rw [← h, Real.zero_rpow hp0.ne'])
    have huv : u ≠ v := fun h ↦ by linarith [h ▸ hxu]
    have hrad_pos := (pSpectralRadius_pos_of_mem_spectralExtremalCancellative hn hp hG).1
    let H := transferHypergraph G u v
    have hH_le := (mem_spectralExtremalCancellative_iff.mp hG).2 H
      (lem_transfer_cancellative (mem_spectralExtremalCancellative_iff.mp hG).1 u v)
    obtain ⟨ε, hε, hstrict⟩ := exists_eps_rpow_cube_lt hp (Real.rpow_pos_of_pos hxv (p - 1))
    have hεp : 0 ≤ ε ^ p := Real.rpow_nonneg hε.le p
    let y : Fin n → ℝ := Function.update x u ε
    have hyu : y u = ε := Function.update_self u ε x
    have hy_nn : ∀ w, 0 ≤ y w := fun w ↦ by
      by_cases hw : w = u
      · subst hw; simp [y, hε.le]
      · simp [y, hw, (mem_lpSphereNonneg_iff.mp hx).1 w]
    have hy_sum : ∑ w : Fin n, y w ^ p = 1 + ε ^ p := by
      have hy_split := add_sum_erase univ (fun w ↦ y w ^ p) (mem_univ u)
      have hx_split := add_sum_erase univ (fun w ↦ x w ^ p) (mem_univ u)
      have herase : ∑ w ∈ univ.erase u, y w ^ p = ∑ w ∈ univ.erase u, x w ^ p :=
        sum_congr rfl fun w hw ↦ by simp [y, (mem_erase.mp hw).1]
      rw [← hy_split, herase, hyu]
      rw [← hx_split, hxu, Real.zero_rpow hp0.ne', zero_add] at hsum1; linarith
    have hkeep : G.polyForm y - 3 * ∑ e ∈ G.incEdges u, edgeProd y e = G.pSpectralRadius p := by
      have hsub_u : G.incEdges u ⊆ G.edges := fun e he ↦ (mem_incEdges_iff.mp he).1
      have hA_y := sum_sdiff_eq_sub hsub_u (f := edgeProd y)
      have hA_x := sum_sdiff_eq_sub hsub_u (f := edgeProd x)
      have hA_eq : ∑ e ∈ G.edges \ G.incEdges u, edgeProd y e =
          ∑ e ∈ G.edges \ G.incEdges u, edgeProd x e := by
        refine sum_congr rfl fun e he ↦ ?_; simp only [edgeProd_apply]
        refine prod_congr rfl fun w hw ↦ ?_; rcases mem_sdiff.mp he with ⟨heG, hnu⟩
        simp [y, show w ≠ u from fun h ↦ hnu (mem_incEdges_iff.mpr ⟨heG, h ▸ hw⟩)]
      have hx_inc_u : ∑ e ∈ G.incEdges u, edgeProd x e = 0 := by
        rw [sum_incEdges_edgeProd_eq (by decide) hp.le hx heig u, hxu,
          Real.zero_rpow hp0.ne', mul_zero]
      have hx_poly := (isPEigenvector_iff.mp heig).2
      rw [polyForm_eq_sum_edgeProd G x] at hx_poly; rw [polyForm_eq_sum_edgeProd G y]
      push_cast at hx_poly ⊢; linarith
    have hcopy : ∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd y (e.erase v) * y u =
        G.pSpectralRadius p * x v ^ (p - 1) * ε := by
      have hy_eq : ∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd y (e.erase v) * y u =
          (∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x (e.erase v)) * ε := by
        rw [← sum_mul, hyu]; refine congrArg (· * ε) (sum_congr rfl fun e he ↦ ?_)
        simp only [edgeProd_apply]; refine prod_congr rfl fun w hw ↦ ?_
        rcases mem_sdiff.mp he with ⟨hev, hnu⟩
        simp [y, show w ≠ u from fun h ↦
          hnu (mem_incEdges_iff.mpr ⟨(mem_incEdges_iff.mp hev).1, h ▸ mem_of_mem_erase hw⟩)]
      have hsdiff_eq : ∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x (e.erase v) =
          ∑ e ∈ G.incEdges v, edgeProd x (e.erase v) := by
        refine sum_subset sdiff_subset fun e hev hnot ↦ ?_
        have heu : e ∈ G.incEdges u := by by_contra hnu; exact hnot (mem_sdiff.mpr ⟨hev, hnu⟩)
        exact (edgeProd_apply x _).trans
          (prod_eq_zero (mem_erase.mpr ⟨huv, (mem_incEdges_iff.mp heu).2⟩) hxu)
      rw [hy_eq, hsdiff_eq, ← eigenequation (by decide) hp.le hx heig hxv]
    have hpoly_y : H.polyForm y = G.pSpectralRadius p * (1 + 3 * x v ^ (p - 1) * ε) := by
      rw [polyForm_transferHypergraph G u v y, hkeep, hcopy]; ring
    have hub : H.polyForm y ≤ G.pSpectralRadius p * (1 + ε ^ p) ^ ((3 : ℝ) / p) :=
      (H.polyForm_le_pSpectralRadius_mul hp0 hy_nn).trans
        (hy_sum ▸ mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg (by linarith) _))
    have hrpow_le : (1 + 3 * x v ^ (p - 1) * ε) ^ p ≤ (1 + ε ^ p) ^ (3 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) (by nlinarith) hp0.le).trans_eq
        (by rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hp0.ne'])
    linarith
  · exact hpos

/-! ### Non-Adjacent Vertex Symmetry on Spectral Extremal Hypergraphs -/

private lemma coord_le_of_not_adj {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 1 < p)
    {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative p n)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg p (Fin n)) (heig : G.IsPEigenvector p x)
    {u v : Fin n} (huv : u ≠ v) (hnadj : ¬ G.shadowGraph.Adj u v) :
    x v ≤ x u := by
  have hpos := eigenvector_pos_of_mem_spectralExtremalCancellative hn hp hG hx heig
  have hxu : 0 < x u := hpos u; have hxv : 0 < x v := hpos v
  have hrad_pos := (pSpectralRadius_pos_of_mem_spectralExtremalCancellative hn hp hG).1
  let H := transferHypergraph G u v
  have hpoly_le : H.polyForm x ≤ G.pSpectralRadius p :=
    (H.polyForm_le_pSpectralRadius (zero_lt_one.trans hp) (isPEigenvector_iff.mp heig).1).trans
      ((mem_spectralExtremalCancellative_iff.mp hG).2 H
        (lem_transfer_cancellative (mem_spectralExtremalCancellative_iff.mp hG).1 u v))
  have hxu_pow : x u ^ p = x u ^ (p - 1) * x u := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_one_add' hxu.le (by linarith)]; ring
  have hpoly_eq : H.polyForm x =
      G.pSpectralRadius p + 3 * G.pSpectralRadius p * (x v ^ (p - 1) - x u ^ (p - 1)) * x u := by
    rw [polyForm_transferHypergraph_of_not_adj G huv hnadj x, (isPEigenvector_iff.mp heig).2,
      sum_incEdges_edgeProd_eq (by decide) hp.le hx heig u, ← sum_mul,
      ← eigenequation (by decide) hp.le hx heig hxv, hxu_pow]; ring
  have hrpow_le : x v ^ (p - 1) ≤ x u ^ (p - 1) := by
    nlinarith [show 0 < 3 * G.pSpectralRadius p * x u by positivity]
  exact (Real.rpow_le_rpow_iff hxv.le hxu.le (sub_pos.mpr hp)).mp hrpow_le

/-- Non-adjacent vertices in `G.shadowGraph` of `G ∈ spectralExtremalCancellative p n` (`3 ≤ n`,
`1 < p`) have equal coordinates in every nonnegative `p`-eigenvector. -/
theorem lem_xu_eq_xv {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp : 1 < p)
    {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative p n)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg p (Fin n)) (heig : G.IsPEigenvector p x)
    {u v : Fin n} (hnadj : ¬ G.shadowGraph.Adj u v) :
    x u = x v := by
  by_cases huv : u = v
  · subst huv; rfl
  · exact le_antisymm
      (coord_le_of_not_adj hn hp hG hx heig (Ne.symm huv) fun h ↦ hnadj h.symm)
      (coord_le_of_not_adj hn hp hG hx heig huv hnadj)

/-- Genuine-carrier counterexample on `Fin 2` (`n = 2 < 3`, `p = 2`) showing that non-adjacent
vertices of `balancedTripartite3 2 ∈ spectralExtremalCancellative 2 2` need not have equal
coordinates in a nonnegative `2`-eigenvector. -/
theorem counterexample_lem_xu_eq_xv_two :
    balancedTripartite3 2 ∈ spectralExtremalCancellative 2 2 ∧
      (![1, 0] : Fin 2 → ℝ) ∈ lpSphereNonneg 2 (Fin 2) ∧
      (balancedTripartite3 2).IsPEigenvector 2 (![1, 0] : Fin 2 → ℝ) ∧
      ¬ (balancedTripartite3 2).shadowGraph.Adj 0 1 ∧
      (![1, 0] : Fin 2 → ℝ) 0 ≠ (![1, 0] : Fin 2 → ℝ) 1 := by
  let G : UniformHypergraph 3 (Fin 2) := balancedTripartite3 2
  let x : Fin 2 → ℝ := ![1, 0]
  have hG_emp : G = empty 3 (Fin 2) := eq_empty_of_lt_three (by decide) G
  have hx_mem : x ∈ lpSphereNonneg 2 (Fin 2) := by
    rw [mem_lpSphereNonneg_iff, Fin.forall_fin_two, Fin.sum_univ_two]; simp [x]
  have heig : G.IsPEigenvector 2 x := isPEigenvector_iff.mpr
    ⟨lpSphereNonneg_subset_lpSphere 2 (Fin 2) hx_mem, by
      rw [hG_emp, polyForm_empty, pSpectralRadius_empty]⟩
  have hnadj : ¬ G.shadowGraph.Adj 0 1 := by
    rw [hG_emp, shadowGraph_adj]; rintro ⟨_, e, he, _⟩; rw [edges_empty] at he
    exact notMem_empty e he
  exact ⟨mem_spectralExtremalCancellative_of_lt_three (by decide) 2
      (isCancellative_balancedTripartite3 2), hx_mem, heig, hnadj, by simp⟩

/-! ### Spectral-Preserving Vertex Switching and Finite Link-Saturation Chains -/

/-- For `1 < p` and distinct non-adjacent vertices `u, v` of
`G ∈ spectralExtremalCancellative p n`, `transferHypergraph G u v` remains in
`spectralExtremalCancellative p n`, equates the link graphs of `u` and `v`, and preserves
`pSpectralRadius p`. -/
theorem lem_construction_switching {n : ℕ} {p : ℝ} (hp : 1 < p)
    {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative p n)
    {u v : Fin n} (huv : u ≠ v) (hnadj : ¬ G.shadowGraph.Adj u v) :
    transferHypergraph G u v ∈ spectralExtremalCancellative p n ∧
      (transferHypergraph G u v).linkGraph u = (transferHypergraph G u v).linkGraph v ∧
      (transferHypergraph G u v).pSpectralRadius p = G.pSpectralRadius p := by
  let H := transferHypergraph G u v
  have hH_can := lem_transfer_cancellative (mem_spectralExtremalCancellative_iff.mp hG).1 u v
  have hrad : H.pSpectralRadius p = G.pSpectralRadius p := by
    rcases lt_or_ge n 3 with hn | hn
    · rw [eq_empty_of_lt_three hn H, eq_empty_of_lt_three hn G]
    · let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨x, hx_mem, hx_poly⟩ :=
        G.exists_isMaxOn_polyForm_lpSphereNonneg (zero_lt_one.trans hp)
      have heig : G.IsPEigenvector p x :=
        isPEigenvector_iff.mpr ⟨lpSphereNonneg_subset_lpSphere p (Fin n) hx_mem, hx_poly⟩
      have hxu_xv := lem_xu_eq_xv hn hp hG hx_mem heig hnadj
      have hxv := eigenvector_pos_of_mem_spectralExtremalCancellative hn hp hG hx_mem heig v
      have hxv_pow : x v ^ (p - 1) * x v = x v ^ p := by
        symm; conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_one_add' hxv.le (by linarith)]; ring
      have hH_poly : H.polyForm x = G.pSpectralRadius p := by
        rw [polyForm_transferHypergraph_of_not_adj G huv hnadj x, hx_poly,
          sum_incEdges_edgeProd_eq (by decide) hp.le hx_mem heig u, ← sum_mul,
          ← eigenequation (by decide) hp.le hx_mem heig hxv, hxu_xv, mul_assoc, hxv_pow]; ring
      exact le_antisymm ((mem_spectralExtremalCancellative_iff.mp hG).2 H hH_can)
        (hH_poly.symm.trans_le
          (H.polyForm_le_pSpectralRadius (zero_lt_one.trans hp) (isPEigenvector_iff.mp heig).1))
  exact ⟨mem_spectralExtremalCancellative_iff.mpr ⟨hH_can, fun K hK ↦
      ((mem_spectralExtremalCancellative_iff.mp hG).2 K hK).trans_eq hrad.symm⟩,
    linkGraph_transferHypergraph_eq huv hnadj, hrad⟩

private noncomputable def linkClass {n : ℕ} (H : UniformHypergraph 3 (Fin n))
    (w : Fin n) : Finset (Fin n) := by
  classical exact univ.filter fun z ↦ H.linkGraph z = H.linkGraph w

private noncomputable def linkEqPairs {n : ℕ}
    (H : UniformHypergraph 3 (Fin n)) : Finset (Fin n × Fin n) := by
  classical exact (univ ×ˢ univ).filter fun q ↦ H.linkGraph q.1 = H.linkGraph q.2

private lemma card_linkEqPairs_le_sq {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    #(linkEqPairs H) ≤ n * n := by
  classical dsimp [linkEqPairs]; exact (card_filter_le _ _).trans_eq (by simp)

private lemma card_linkEqPairs_lt_transferHypergraph {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {a b : Fin n} (hab : a ≠ b) (hnadj : ¬ H.shadowGraph.Adj a b)
    (hne_link : H.linkGraph a ≠ H.linkGraph b) (hcard : #(linkClass H a) ≤ #(linkClass H b)) :
    #(linkEqPairs H) < #(linkEqPairs (transferHypergraph H a b)) := by
  classical
  set H' := transferHypergraph H a b
  set Ca := univ.filter fun z : Fin n ↦ H.linkGraph z = H.linkGraph a
  set Cb := univ.filter fun z : Fin n ↦ H.linkGraph z = H.linkGraph b
  set E := (univ ×ˢ univ).filter fun q : Fin n × Fin n ↦ H.linkGraph q.1 = H.linkGraph q.2
  set E' := (univ ×ˢ univ).filter fun q : Fin n × Fin n ↦ H'.linkGraph q.1 = H'.linkGraph q.2
  rw [show linkClass H a = Ca by simp [linkClass, Ca],
    show linkClass H b = Cb by simp [linkClass, Cb]] at hcard
  rw [show linkEqPairs H = E by simp [linkEqPairs, E],
    show linkEqPairs H' = E' by simp [linkEqPairs, E']]
  set Keep := E.filter fun q ↦ q.1 ≠ a ∧ q.2 ≠ a
  have hCa_er : #(Ca.erase a) + 1 = #Ca := card_erase_add_one (mem_filter.mpr ⟨mem_univ a, rfl⟩)
  have hE_sub : E ⊆ Keep ∪ (({a} ×ˢ Ca.erase a) ∪ (Ca.erase a ×ˢ {a}) ∪ {(a, a)}) := by
    intro q hq; rcases mem_filter.mp hq with ⟨_, hq_eq⟩
    by_cases h1 : q.1 = a <;> by_cases h2 : q.2 = a
    · exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr (Prod.ext h1 h2)))
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_product.mpr
        ⟨mem_singleton.mpr h1,
          mem_erase.mpr ⟨h2, mem_filter.mpr ⟨mem_univ _, (h1 ▸ hq_eq).symm⟩⟩⟩)))
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_erase.mpr ⟨h1, mem_filter.mpr ⟨mem_univ _, h2 ▸ hq_eq⟩⟩, mem_singleton.mpr h2⟩)))
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h1, h2⟩)
  have hE_upper : #E ≤ #Keep + 2 * #(Ca.erase a) + 1 := by
    have h1 := (card_le_card hE_sub).trans (card_union_le _ _)
    have h2 := card_union_le (({a} ×ˢ Ca.erase a) ∪ (Ca.erase a ×ˢ {a})) {(a, a)}
    have h3 := card_union_le ({a} ×ˢ Ca.erase a) (Ca.erase a ×ˢ {a})
    simp only [card_product, card_singleton, one_mul, mul_one] at h2 h3; omega
  have hza_of_Cb : ∀ z ∈ Cb, z ≠ a := by rintro z hz rfl; exact hne_link (mem_filter.mp hz).2
  have hH'_ab : H'.linkGraph a = H'.linkGraph b := linkGraph_transferHypergraph_eq hab hnadj
  have hH'_Cb : ∀ z ∈ Cb, H'.linkGraph z = H'.linkGraph b := fun z hz ↦
    linkGraph_eq_transferHypergraph_of_linkGraph_eq (hza_of_Cb z hz) hab.symm (mem_filter.mp hz).2
  let L := {a} ×ˢ Cb; let R := Cb ×ˢ {a}
  have hdisj_LR : Disjoint L R := Finset.disjoint_left.mpr fun q hL hR ↦
    hza_of_Cb q.2 (mem_product.mp hL).2 (mem_singleton.mp (mem_product.mp hR).2)
  have hdisj_K : Disjoint Keep (L ∪ R) := Finset.disjoint_left.mpr fun q hK hLR ↦ by
    rcases mem_filter.mp hK with ⟨_, h1, h2⟩; rcases mem_union.mp hLR with hL | hR
    · exact h1 (mem_singleton.mp (mem_product.mp hL).1)
    · exact h2 (mem_singleton.mp (mem_product.mp hR).2)
  have hsub_E' : Keep ∪ (L ∪ R) ⊆ E' := fun q hq ↦ by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
    rcases mem_union.mp hq with hK | hLR
    · rcases mem_filter.mp hK with ⟨hqE, h1, h2⟩
      exact linkGraph_eq_transferHypergraph_of_linkGraph_eq h1 h2 (mem_filter.mp hqE).2
    · rcases mem_union.mp hLR with hL | hR
      · rcases mem_product.mp hL with ⟨hq1, hq2⟩
        rw [mem_singleton.mp hq1, hH'_ab, hH'_Cb q.2 hq2]
      · rcases mem_product.mp hR with ⟨hq1, hq2⟩
        rw [mem_singleton.mp hq2, hH'_ab, hH'_Cb q.1 hq1]
  have hE'_lower : #Keep + 2 * #Cb ≤ #E' := by
    have hcard_union : #(Keep ∪ (L ∪ R)) = #Keep + (#L + #R) := by
      rw [card_union_of_disjoint hdisj_K, card_union_of_disjoint hdisj_LR]
    have hLR : #L + #R = 2 * #Cb := by simp only [L, R, card_product, card_singleton]; omega
    exact (by omega : #Keep + 2 * #Cb ≤ #(Keep ∪ (L ∪ R))).trans (card_le_card hsub_E')
  omega

private lemma exists_switching_chain_aux {n : ℕ} {p : ℝ} (hp : 1 < p) :
    ∀ (m : ℕ) {G : UniformHypergraph 3 (Fin n)},
      G ∈ spectralExtremalCancellative p n →
      n * n - #(linkEqPairs G) ≤ m →
      ∃ (s : ℕ) (seq : Fin (s + 1) → UniformHypergraph 3 (Fin n))
        (pairs : Fin s → Fin n × Fin n),
        seq 0 = G ∧
        (∀ i : Fin s,
          (pairs i).1 ≠ (pairs i).2 ∧
          ¬ (seq i.castSucc).shadowGraph.Adj (pairs i).1 (pairs i).2 ∧
          seq i.succ = transferHypergraph (seq i.castSucc) (pairs i).1 (pairs i).2 ∧
          seq i.succ ∈ spectralExtremalCancellative p n) ∧
        (∀ u v : Fin n, u ≠ v → ¬ (seq (Fin.last s)).shadowGraph.Adj u v →
          (seq (Fin.last s)).linkGraph u = (seq (Fin.last s)).linkGraph v)
  | m, G, hG, hm => by
      classical
      by_cases hex : ∃ u v : Fin n, u ≠ v ∧ ¬ G.shadowGraph.Adj u v ∧
          G.linkGraph u ≠ G.linkGraph v
      · rcases hex with ⟨u₀, v₀, huv₀, hnadj₀, hne₀⟩
        let ab : Fin n × Fin n :=
          if #(linkClass G u₀) ≤ #(linkClass G v₀) then (u₀, v₀) else (v₀, u₀)
        have hab : ab.1 ≠ ab.2 := by dsimp [ab]; split_ifs <;> [exact huv₀; exact huv₀.symm]
        have hnadj : ¬ G.shadowGraph.Adj ab.1 ab.2 := by
          dsimp [ab]; split_ifs <;> [exact hnadj₀; exact fun h ↦ hnadj₀ h.symm]
        have hne_link : G.linkGraph ab.1 ≠ G.linkGraph ab.2 := by
          dsimp [ab]; split_ifs <;> [exact hne₀; exact hne₀.symm]
        have hcard : #(linkClass G ab.1) ≤ #(linkClass G ab.2) := by
          dsimp [ab]; split_ifs with hle <;> [exact hle; exact le_of_not_ge hle]
        let G₁ := transferHypergraph G ab.1 ab.2
        have hG₁ : G₁ ∈ spectralExtremalCancellative p n :=
          (lem_construction_switching hp hG hab hnadj).1
        have hlt : #(linkEqPairs G) < #(linkEqPairs G₁) :=
          card_linkEqPairs_lt_transferHypergraph hab hnadj hne_link hcard
        have hle_sq : #(linkEqPairs G₁) ≤ n * n := card_linkEqPairs_le_sq G₁
        rcases hm_eq : m with _ | m'
        · omega
        · obtain ⟨s', seq', pairs', hseq0, hstep, hsat⟩ :=
            exists_switching_chain_aux hp m' hG₁ (by omega)
          refine ⟨s' + 1, Fin.cons G seq', Fin.cons ab pairs', rfl, ?_, ?_⟩
          · intro i; refine Fin.cases ?_ ?_ i
            · simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one,
                Fin.cons_one, hseq0]
              exact ⟨hab, hnadj, rfl, hG₁⟩
            · intro j; simp only [Fin.cons_succ, Fin.castSucc_succ]; exact hstep j
          · simpa [Fin.last_add_one] using hsat
      · push Not at hex; exact ⟨0, fun _ ↦ G, Fin.elim0, rfl, fun i ↦ i.elim0, hex⟩
  termination_by m => m
  decreasing_by omega

/-- Starting from any `G ∈ spectralExtremalCancellative p n` (`1 < p`), there exists a finite
sequence of vertex switchings on distinct non-adjacent vertex pairs staying inside
`spectralExtremalCancellative p n` and terminating at a 3-graph in which all distinct non-adjacent
vertices have equal link graphs. -/
theorem exists_switching_chain_to_link_saturated {n : ℕ} {p : ℝ} (hp : 1 < p)
    {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative p n) :
    ∃ (s : ℕ) (seq : Fin (s + 1) → UniformHypergraph 3 (Fin n))
      (pairs : Fin s → Fin n × Fin n),
      seq 0 = G ∧
      (∀ i : Fin s,
        (pairs i).1 ≠ (pairs i).2 ∧
        ¬ (seq i.castSucc).shadowGraph.Adj (pairs i).1 (pairs i).2 ∧
        seq i.succ = transferHypergraph (seq i.castSucc) (pairs i).1 (pairs i).2 ∧
        seq i.succ ∈ spectralExtremalCancellative p n) ∧
      (∀ u v : Fin n, u ≠ v → ¬ (seq (Fin.last s)).shadowGraph.Adj u v →
        (seq (Fin.last s)).linkGraph u = (seq (Fin.last s)).linkGraph v) :=
  exists_switching_chain_aux hp (n * n - #(linkEqPairs G)) hG le_rfl

/-! ### Min-Max Coordinate Ratio Bound for Extremal Eigenvectors -/

/-- Algebraic inequality for `1 < p ≤ 3`: if `0 < xv`, `0 ≤ xu`, and
`xu ≤ (3 / 4) ^ (2 / (p - 1)) * xv`, then `xv ^ p - xu ^ p > xu ^ (p - 1) * xv`. -/
private lemma rpow_sub_gt_rpow_sub_one_mul {p xv xu : ℝ} (hp1 : 1 < p) (hp3 : p ≤ 3)
    (hxv : 0 < xv) (hxu : 0 ≤ xu) (hle : xu ≤ (3 / 4 : ℝ) ^ (2 / (p - 1)) * xv) :
    xv ^ p - xu ^ p > xu ^ (p - 1) * xv := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set t := xu / xv
  have ht_nn : 0 ≤ t := div_nonneg hxu hxv.le
  have hxu_eq : xu = t * xv := (div_mul_cancel₀ xu hxv.ne').symm
  have ht_le : t ≤ (3 / 4 : ℝ) ^ (2 / (p - 1)) := (div_le_iff₀ hxv).mpr hle
  have hrpow_le : (3 / 4 : ℝ) ^ (2 / (p - 1)) ≤ 3 / 4 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      ((one_le_div hp_sub).mpr (by linarith))).trans_eq (Real.rpow_one _)
  have ht_pow_le : t ^ (p - 1) ≤ 9 / 16 := (Real.rpow_le_rpow ht_nn ht_le hp_sub.le).trans_eq
    (by rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hp_sub.ne', Real.rpow_two]; norm_num)
  have hprod_lt_one : (1 + t) * t ^ (p - 1) < 1 := by
    linarith [mul_le_mul (by linarith : 1 + t ≤ 7 / 4) ht_pow_le
      (Real.rpow_nonneg ht_nn _) (by norm_num)]
  have ht_p : t ^ p = t * t ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]; exact Real.rpow_one_add' ht_nn (by linarith)
  have hxv_p : xv ^ p = xv * xv ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]; exact Real.rpow_one_add' hxv.le (by linarith)
  have hId : xu ^ (p - 1) * xv + xu ^ p = ((1 + t) * t ^ (p - 1)) * xv ^ p := by
    rw [hxu_eq, Real.mul_rpow ht_nn hxv.le, Real.mul_rpow ht_nn hxv.le, ht_p, hxv_p]; ring
  nlinarith [Real.rpow_pos_of_pos hxv p]

/-- Degree-difference eigenequation lower bound on
`∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x e` for any nonnegative `p`-eigenvector
(`1 ≤ p`). -/
theorem sum_sdiff_incEdges_edgeProd_ge {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}
    (hp : 1 ≤ p) {G : UniformHypergraph 3 V} {x : V → ℝ} (hx : x ∈ lpSphereNonneg p V)
    (heig : G.IsPEigenvector p x) (u v : V) :
    G.pSpectralRadius p * (x v ^ p - x u ^ p) ≤
      ∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x e := by
  have hnn : ∀ e, 0 ≤ edgeProd x e := fun e ↦
    (edgeProd_apply x e).symm ▸ prod_nonneg fun w _ ↦ (mem_lpSphereNonneg_iff.mp hx).1 w
  have hv_split : ∑ e ∈ G.incEdges v, edgeProd x e =
      (∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x e) +
        ∑ e ∈ G.incEdges v ∩ G.incEdges u, edgeProd x e := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hinter_le : ∑ e ∈ G.incEdges v ∩ G.incEdges u, edgeProd x e ≤
      ∑ e ∈ G.incEdges u, edgeProd x e :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ ↦ hnn e
  linarith [sum_incEdges_edgeProd_eq (by decide) hp hx heig v,
    sum_incEdges_edgeProd_eq (by decide) hp hx heig u]

/-- Coordinate-wise lower bound for any nonnegative `p`-eigenvector of
`G ∈ spectralExtremalCancellative p n` when `3 ≤ n` and `1 < p ≤ 3`. -/
theorem lem_xmin_gt_xmax_coord {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp1 : 1 < p) (hp3 : p ≤ 3)
    {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative p n)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg p (Fin n)) (heig : G.IsPEigenvector p x)
    (u v : Fin n) :
    x u > (3 / 4 : ℝ) ^ (2 / (p - 1)) * x v := by
  have hpos := eigenvector_pos_of_mem_spectralExtremalCancellative hn hp1 hG hx heig
  have hxu : 0 < x u := hpos u; have hxv : 0 < x v := hpos v
  have hrad_pos := (pSpectralRadius_pos_of_mem_spectralExtremalCancellative hn hp1 hG).1
  by_contra! hle
  have hstrict := rpow_sub_gt_rpow_sub_one_mul hp1 hp3 hxv hxu.le hle
  have hsdiff_ge := sum_sdiff_incEdges_edgeProd_ge hp1.le hx heig u v
  have hsdiff_factor : ∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x e =
      x v * ∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x (e.erase v) := by
    rw [mul_sum]; refine sum_congr rfl fun e he ↦ ?_; simp only [edgeProd_apply]
    exact (mul_prod_erase e x (mem_incEdges_iff.mp (mem_sdiff.mp he).1).2).symm
  let H := transferHypergraph G u v
  have hpoly_le : H.polyForm x ≤ G.pSpectralRadius p :=
    (H.polyForm_le_pSpectralRadius (zero_lt_one.trans hp1) (isPEigenvector_iff.mp heig).1).trans
      ((mem_spectralExtremalCancellative_iff.mp hG).2 H
        (lem_transfer_cancellative (mem_spectralExtremalCancellative_iff.mp hG).1 u v))
  have hxu_pow : x u ^ p = x u ^ (p - 1) * x u := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_one_add' hxu.le (by linarith)]; ring
  have hpoly_xv : x v * H.polyForm x =
      x v * G.pSpectralRadius p - 3 * x v * (G.pSpectralRadius p * x u ^ p) +
        3 * (∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x e) * x u := by
    rw [polyForm_transferHypergraph G u v x, (isPEigenvector_iff.mp heig).2,
      sum_incEdges_edgeProd_eq (by decide) hp1.le hx heig u, ← sum_mul, hsdiff_factor]; ring
  have hterm_gt : G.pSpectralRadius p * (x u ^ (p - 1) * x v) * x u <
      (∑ e ∈ G.incEdges v \ G.incEdges u, edgeProd x e) * x u :=
    mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_left hstrict hrad_pos).trans_le hsdiff_ge) hxu
  have hlhs_gt : x v * G.pSpectralRadius p < x v * H.polyForm x := by
    linarith [show x v * (G.pSpectralRadius p * x u ^ p) =
      G.pSpectralRadius p * (x u ^ (p - 1) * x v) * x u by rw [hxu_pow]; ring]
  nlinarith

/-- Min-max coordinate ratio bound for any nonnegative `p`-eigenvector `x` of
`G ∈ spectralExtremalCancellative p n` when `3 ≤ n` and `1 < p ≤ 3`. -/
theorem lem_xmin_gt_xmax {n : ℕ} [Nonempty (Fin n)] (hn : 3 ≤ n) {p : ℝ} (hp1 : 1 < p)
    (hp3 : p ≤ 3) {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative p n)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg p (Fin n)) (heig : G.IsPEigenvector p x) :
    vecMin x > (3 / 4 : ℝ) ^ (2 / (p - 1)) * vecMax x := by
  have hx_nn := (mem_lpSphereNonneg_iff.mp hx).1
  obtain ⟨u, hu⟩ := exists_eq_vecMin_of_nonneg hx_nn
  obtain ⟨v, hv⟩ := exists_eq_vecMax_of_nonneg hx_nn
  rw [← hu, ← hv]; exact lem_xmin_gt_xmax_coord hn hp1 hp3 hG hx heig u v

/-- Genuine-carrier counterexample on `Fin 2` (`n = 2 < 3`, `p = 2`) showing that the min-max
coordinate ratio bound fails when `n = 2`. -/
theorem counterexample_lem_xmin_gt_xmax_two :
    balancedTripartite3 2 ∈ spectralExtremalCancellative 2 2 ∧
      (![1, 0] : Fin 2 → ℝ) ∈ lpSphereNonneg 2 (Fin 2) ∧
      (balancedTripartite3 2).IsPEigenvector 2 (![1, 0] : Fin 2 → ℝ) ∧
      ¬ (vecMin (![1, 0] : Fin 2 → ℝ) >
        (3 / 4 : ℝ) ^ (2 / ((2 : ℝ) - 1)) * vecMax (![1, 0] : Fin 2 → ℝ)) := by
  rcases counterexample_lem_xu_eq_xv_two with ⟨hG, hx_mem, heig, _, _⟩
  refine ⟨hG, hx_mem, heig, ?_⟩
  let x : Fin 2 → ℝ := ![1, 0]
  have hmin : vecMin x ≤ 0 := by simpa [x] using vecMin_le_abs x 1
  have hmax : 1 ≤ vecMax x := by simpa [x] using abs_le_vecMax x 0
  have hrhs_pos : 0 < (3 / 4 : ℝ) ^ (2 / ((2 : ℝ) - 1)) * vecMax x :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (lt_of_lt_of_le zero_lt_one hmax)
  exact not_lt.mpr (hmin.trans hrhs_pos.le)

end Papers.arxiv_2207_03271
