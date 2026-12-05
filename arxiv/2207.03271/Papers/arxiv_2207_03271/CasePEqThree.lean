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

public import Papers.arxiv_2207_03271.ExtremalEigenvectors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Extremal Cancellative 3-Graphs at `p = 3` and Divisible Edge Extremality

Complete, Bollobás-free formalization of the `p = 3` spectral Turán theorem for cancellative
3-uniform hypergraphs and the resulting spectral proof of Bollobás's edge-extremal bound when
`3 ∣ n`, from Subsection 3.3 of Zhenyu Ni, Lele Liu, and Liying Kang, *Spectral Turán-Type
Problems on Cancellative Hypergraphs* (`arXiv:2207.03271`,
`main.tex`), proved under standard Lean axioms.

## Source correspondence

- `main.tex` Equation (3.6) (`\eqref{eq:lower-bound-p-spectral-radius}`, `L461–463`):
  `twentyseven_mul_balancedTripartiteCount_ge`, `lower_bound_pSpectralRadius_three`.
- `main.tex` Claim 3.1 (`\label{claim:degree}`, `L435–507`): `claim_degree`.
- `main.tex` Claim 3.2 (`\label{claim:color}`, `L509–538`): `claim_color`.
- `main.tex` Claim 3.3 & link-saturated characterization (`\label{claim:emptyset}`, `L540–557`):
  `claim_emptyset`, `isIso_balancedTripartite3_of_link_saturated`.
- `main.tex` Backward switching rigidity (`L559–579`):
  `eq_of_transferHypergraph_isIso_balancedTripartite3`.
- `main.tex` Theorem 3.7 (`\label{thm:p-leq-3}`, `L418–421`, `L559–580`): `thm_p_eq_three`.
- `main.tex` Corollary 3.8 (`\label{coro:edge-extremal}`, `L608–629`): `coro_edge_extremal`.
-/

public section

namespace Papers.arxiv_2207_03271

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Algebraic Lower Bounds for the `3`-Spectral Radius -/

/-- For every `2 ≤ n`, `27 * balancedTripartiteCount n` is at least `(n - 2) * (n + 1) ^ 2`. -/
theorem twentyseven_mul_balancedTripartiteCount_ge {n : ℕ} (hn : 2 ≤ n) :
    (n - 2) * (n + 1) ^ 2 ≤ 27 * balancedTripartiteCount n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ m = 3 * q + r :=
    ⟨m / 3, m % 3, Nat.mod_lt m (by decide), (Nat.div_add_mod m 3).symm⟩
  rw [balancedTripartiteCount_def]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · rw [show (3 * q + 0 + 2) / 3 = q by omega, show (3 * q + 0 + 2 + 1) / 3 = q + 1 by omega,
      show (3 * q + 0 + 2 + 2) / 3 = q + 1 by omega]; simp only [Nat.add_sub_cancel]; nlinarith
  · rw [show (3 * q + 1 + 2) / 3 = q + 1 by omega, show (3 * q + 1 + 2 + 1) / 3 = q + 1 by omega,
      show (3 * q + 1 + 2 + 2) / 3 = q + 1 by omega]; simp only [Nat.add_sub_cancel]; nlinarith
  · rw [show (3 * q + 2 + 2) / 3 = q + 1 by omega, show (3 * q + 2 + 2 + 1) / 3 = q + 1 by omega,
      show (3 * q + 2 + 2 + 2) / 3 = q + 2 by omega]; simp only [Nat.add_sub_cancel]; nlinarith

/-- Lower bound on the `3`-spectral radius of any extremal cancellative 3-graph (`3 ≤ n`). -/
theorem lower_bound_pSpectralRadius_three {n : ℕ} (hn : 3 ≤ n)
    {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative 3 n) :
    G.pSpectralRadius 3 ≥ (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) ^ ((2 : ℝ) / 3) / 9 ∧
      (((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2) ^ ((2 : ℝ) / 3) / 9 >
        (n : ℝ) * ((n : ℝ) - 1) / 9 := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := ((n : ℝ) - 2) * ((n : ℝ) + 1) ^ 2; set b : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  have hb_pos : 0 < b := by dsimp [b]; nlinarith
  refine ⟨?_, ?_⟩
  · have hbt_le := (mem_spectralExtremalCancellative_iff.mp hG).2 (balancedTripartite3 n)
      (isCancellative_balancedTripartite3 n)
    have hcast : a ≤ (27 : ℝ) * (balancedTripartiteCount n : ℝ) := by
      have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (m := 2) (n := n) (by omega)
      have hr : (((n - 2) * (n + 1) ^ 2 : ℕ) : ℝ) ≤ ((27 * balancedTripartiteCount n : ℕ) : ℝ) :=
        by exact_mod_cast twentyseven_mul_balancedTripartiteCount_ge (by omega)
      push_cast [hsub] at hr; exact hr
    rw [pSpectralRadius_balancedTripartite3 (by norm_num) n,
      show (1 : ℝ) - 1 / 3 = (2 : ℝ) / 3 by norm_num] at hbt_le
    exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow ha_pos.le hcast (by positivity))
      (by norm_num)).trans hbt_le
  · have hdiff : a ^ 2 - b ^ 3 =
        3 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) + 1) + 12 * (n : ℝ) + 4 := by
      dsimp [a, b]; ring
    have hnn : 0 ≤ 3 * (n : ℝ) ^ 2 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
        (by positivity)
    have hrpow_lt : (b ^ 3) ^ ((1 : ℝ) / 3) < (a ^ 2) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity)
    rw [show b ^ 3 = b ^ (3 : ℝ) by norm_num, ← Real.rpow_mul hb_pos.le,
      show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
      show a ^ 2 = a ^ (2 : ℝ) by norm_num, ← Real.rpow_mul ha_pos.le,
      show (2 : ℝ) * (1 / 3) = (2 : ℝ) / 3 by norm_num] at hrpow_lt
    linarith

/-! ### Vertex Degree Lower Bounds under Link Saturation -/

section Helpers
variable {V : Type*} [DecidableEq V]
private lemma perm132 (a b c : V) : ({a, c, b} : Finset V) = {a, b, c} := by ext; simp; tauto
private lemma perm213 (a b c : V) : ({b, a, c} : Finset V) = {a, b, c} := by ext; simp; tauto
private lemma perm231 (a b c : V) : ({b, c, a} : Finset V) = {a, b, c} := by ext; simp; tauto
private lemma perm312 (a b c : V) : ({c, a, b} : Finset V) = {a, b, c} := by ext; simp; tauto
private lemma shadowGraph_adj_of_mem {G : UniformHypergraph 3 V} {u v : V} {e : Finset V}
    (huv : u ≠ v) (he : e ∈ G.edges) (hu : u ∈ e) (hv : v ∈ e) : G.shadowGraph.Adj u v :=
  shadowGraph_adj.mpr ⟨huv, e, he, fun w hw ↦ by
    simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption⟩
private lemma triple_mem_edges_distinct {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hc := G.edge_card {a, b, c} he; refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [insert_idem] at hc; have hle := card_insert_le a {c}; simp at hle; omega
  · subst h; rw [perm132, insert_idem] at hc; have hle := card_insert_le a {b}; simp at hle; omega
  · subst h; rw [pair_eq_singleton] at hc; have hle := card_insert_le a {b}; simp at hle; omega
private lemma triple_mem_edges_adj {G : UniformHypergraph 3 V} {a b c : V}
    (he : ({a, b, c} : Finset V) ∈ G.edges) :
    G.shadowGraph.Adj a b ∧ G.shadowGraph.Adj a c ∧ G.shadowGraph.Adj b c := by
  rcases triple_mem_edges_distinct he with ⟨hab, hac, hbc⟩
  exact ⟨shadowGraph_adj_of_mem hab he (by simp) (by simp),
    shadowGraph_adj_of_mem hac he (by simp) (by simp),
    shadowGraph_adj_of_mem hbc he (by simp) (by simp)⟩
private lemma exists_third_of_mem_edges {G : UniformHypergraph 3 V} {e : Finset V}
    (he : e ∈ G.edges) {a b : V} (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset V) = e := by
  have hbe : b ∈ e.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  obtain ⟨c, hc_er⟩ := card_eq_one.mp
    (by rw [card_erase_of_mem hbe, card_erase_of_mem ha, G.edge_card e he])
  have hc_mem : c ∈ (e.erase a).erase b := hc_er ▸ mem_singleton_self c
  refine ⟨c, (mem_erase.mp (mem_of_mem_erase hc_mem)).1, (mem_erase.mp hc_mem).1, ?_⟩
  rw [← insert_erase ha, ← insert_erase hbe, hc_er]
end Helpers

section LinkSaturated
variable {n : ℕ} {G : UniformHypergraph 3 (Fin n)}

private lemma three_le_of_mem_edges {e : Finset (Fin n)} (he : e ∈ G.edges) : 3 ≤ n := by
  have hc := G.edge_card e he; have hle := (card_le_univ e).trans_eq (Fintype.card_fin n); omega

private lemma not_adj_of_common_link (hcan : G.IsCancellative) {x y a b : Fin n}
    (hx : (G.linkGraph x).Adj a b) (hy : (G.linkGraph y).Adj a b) :
    ¬ G.shadowGraph.Adj x y := fun hadj ↦ by
  classical
  exact Finset.disjoint_left.mp (lem_union_triangle_free hcan hadj)
    (SimpleGraph.mem_edgeFinset.mpr (show s(a, b) ∈ (G.linkGraph x).edgeSet from hx))
    (SimpleGraph.mem_edgeFinset.mpr (show s(a, b) ∈ (G.linkGraph y).edgeSet from hy))

private lemma linkGraph_eq_of_notMem_neighborFinset
    (hsat : ∀ u v : Fin n, u ≠ v → ¬ G.shadowGraph.Adj u v → G.linkGraph u = G.linkGraph v)
    {u w : Fin n} (hw : w ∉ neighborFinset G u) : G.linkGraph w = G.linkGraph u :=
  if hwu : w = u then hwu ▸ rfl
  else hsat w u hwu fun hadj ↦ hw (mem_neighborFinset_iff.mpr hadj.symm)

/-- Degree lower bounds for a maximum-eigenvector vertex `u₁`, a neighbor `u₂` maximizing the
eigenvector in `neighborFinset G u₁`, and an arbitrary vertex `v` in a link-saturated extremal
cancellative 3-graph `G`. -/
theorem claim_degree (hG : G ∈ spectralExtremalCancellative 3 n)
    (hsat : ∀ u v : Fin n, u ≠ v → ¬ G.shadowGraph.Adj u v → G.linkGraph u = G.linkGraph v)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg 3 (Fin n)) (heig : G.IsPEigenvector 3 x)
    {u₁ u₂ : Fin n} (hu₁ : ∀ v : Fin n, x v ≤ x u₁) (hu₂_mem : u₂ ∈ neighborFinset G u₁)
    (hu₂ : ∀ v ∈ neighborFinset G u₁, x v ≤ x u₂) :
    ((G.degree u₁ : ℝ) > (n : ℝ) * ((n : ℝ) - 1) / 9) ∧
      ((G.degree u₂ : ℝ) > (n : ℝ) * ((n : ℝ) - 1) / 12) ∧
      (∀ v : Fin n, (G.degree v : ℝ) > (n : ℝ) * ((n : ℝ) - 1) / 16) := by
  rcases shadowGraph_adj.mp (mem_neighborFinset_iff.mp hu₂_mem) with ⟨_, e₀, he₀, _⟩
  have hn : 3 ≤ n := three_le_of_mem_edges he₀
  have hpos := eigenvector_pos_of_mem_spectralExtremalCancellative hn (by norm_num) hG hx heig
  have hxu₁ : 0 < x u₁ := hpos u₁; have hxu₂ : 0 < x u₂ := hpos u₂
  rcases lower_bound_pSpectralRadius_three hn hG with ⟨hrad_ge, hmid_gt⟩
  have hrad_gt : (n : ℝ) * ((n : ℝ) - 1) / 9 < G.pSpectralRadius 3 := hmid_gt.trans_le hrad_ge
  have hB_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by have : (3 : ℝ) ≤ n := mod_cast hn; nlinarith
  have heig_sq : ∀ w : Fin n,
      G.pSpectralRadius 3 * x w ^ 2 = ∑ e ∈ G.incEdges w, edgeProd x (e.erase w) := fun w ↦ by
    have h := eigenequation (by decide) (by norm_num : (1 : ℝ) ≤ 3) hx heig (hpos w)
    rwa [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] at h
  have hsum_ub : ∀ w : Fin n,
      G.pSpectralRadius 3 * x w ^ 2 ≤ (G.degree w : ℝ) * x u₁ ^ 2 := fun w ↦ by
    rw [heig_sq w]
    refine (sum_le_sum (g := fun _ ↦ x u₁ ^ 2) fun e he ↦ ?_).trans_eq (by simp [degree_def])
    rcases mem_incEdges_iff.mp he with ⟨heG, hwe⟩
    obtain ⟨a, b, hab, her⟩ := card_eq_two.mp (by rw [card_erase_of_mem hwe, G.edge_card e heG])
    rw [her, edgeProd_apply, prod_pair hab]; nlinarith [hpos a, hpos b, hu₁ a, hu₁ b]
  have hratio : ∀ w : Fin n, (3 / 4 : ℝ) * x u₁ < x w := fun w ↦ by
    have h := lem_xmin_gt_xmax_coord hn (by norm_num) le_rfl hG hx heig w u₁
    rwa [show (2 : ℝ) / ((3 : ℝ) - 1) = 1 by norm_num, Real.rpow_one] at h
  refine ⟨by nlinarith [hsum_ub u₁, sq_pos_of_pos hxu₁], ?_, fun v ↦ ?_⟩
  · have hu₂_sum : G.pSpectralRadius 3 * x u₂ ^ 2 ≤ (G.degree u₂ : ℝ) * (x u₁ * x u₂) := by
      rw [heig_sq u₂]
      refine (sum_le_sum (g := fun _ ↦ x u₁ * x u₂) fun e he ↦ ?_).trans_eq (by simp [degree_def])
      rcases mem_incEdges_iff.mp he with ⟨heG, hu₂e⟩
      obtain ⟨a, b, hab, her⟩ :=
        card_eq_two.mp (by rw [card_erase_of_mem hu₂e, G.edge_card e heG])
      have hu₂b : u₂ ≠ b := fun h ↦ notMem_erase u₂ e (by rw [her, h]; simp)
      have he_eq : ({u₂, a, b} : Finset (Fin n)) = e := by rw [← her, insert_erase hu₂e]
      have hmem_or : a ∈ neighborFinset G u₁ ∨ b ∈ neighborFinset G u₁ := by
        by_contra! hnot
        have hla := linkGraph_eq_of_notMem_neighborFinset hsat hnot.1
        have hlb := linkGraph_eq_of_notMem_neighborFinset hsat hnot.2
        exact G.not_linkGraph_adj_self_right b u₂
          (hlb.symm ▸ hla ▸ linkGraph_adj.mpr ⟨hu₂b, perm213 u₂ a b ▸ he_eq ▸ heG⟩)
      rw [her, edgeProd_apply, prod_pair hab]
      rcases hmem_or with ha | hb
      · nlinarith [hpos a, hpos b, hu₂ a ha, hu₁ b]
      · nlinarith [hpos a, hpos b, hu₁ a, hu₂ b hb]
    have hmul1 := mul_lt_mul'' hrad_gt (hratio u₂) (by positivity) (by positivity)
    nlinarith [mul_lt_mul_of_pos_right hmul1 hxu₂, mul_pos hxu₁ hxu₂]
  · have hrv_sq : (9 / 16 : ℝ) * x u₁ ^ 2 < x v ^ 2 := by nlinarith [hratio v]
    nlinarith [mul_lt_mul'' hrad_gt hrv_sq (by positivity) (by positivity),
      hsum_ub v, sq_pos_of_pos hxu₁]

/-! ### Absence of Rainbow `K_{1,3}` Stars and Emptiness of the Residual Set `L` -/

/-- No rainbow `K_{1,3}` star occurs in the induced union of `G.linkGraph u₁`, `G.linkGraph u₂`,
and `G.linkGraph u₃` on `L = univ \ (U₁ ∪ U₂ ∪ U₃)`. -/
theorem claim_color (hG : G ∈ spectralExtremalCancellative 3 n)
    (hsat : ∀ u v : Fin n, u ≠ v → ¬ G.shadowGraph.Adj u v → G.linkGraph u = G.linkGraph v)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg 3 (Fin n)) (heig : G.IsPEigenvector 3 x)
    {u₁ u₂ u₃ : Fin n} (hu₁ : ∀ v : Fin n, x v ≤ x u₁)
    (hu₂ : ∀ v ∈ neighborFinset G u₁, x v ≤ x u₂)
    (he_u : ({u₁, u₂, u₃} : Finset (Fin n)) ∈ G.edges) :
    let L := univ \ ((univ \ neighborFinset G u₁) ∪ (univ \ neighborFinset G u₂) ∪
      (univ \ neighborFinset G u₃))
    ¬ ∃ v₁ ∈ L, ∃ v₂ ∈ L, ∃ v₃ ∈ L, ∃ v₄ ∈ L,
      (G.linkGraph u₁).Adj v₁ v₂ ∧ (G.linkGraph u₂).Adj v₁ v₃ ∧
        (G.linkGraph u₃).Adj v₁ v₄ := by
  classical
  intro L; rintro ⟨v₁, hv₁L, v₂, hv₂L, v₃, hv₃L, v₄, hv₄L, h12, h13, h14⟩
  have hcan : G.IsCancellative := (mem_spectralExtremalCancellative_iff.mp hG).1
  have hn : 3 ≤ n := three_le_of_mem_edges he_u
  rcases triple_mem_edges_adj he_u with ⟨hu12, hu13, hu23⟩
  have hdeg := claim_degree hG hsat hx heig hu₁ (mem_neighborFinset_iff.mpr hu12) hu₂
  have hleaf : ∀ {ua ub uc wa wb : Fin n}, ({ua, ub, uc} : Finset (Fin n)) ∈ G.edges →
      (G.linkGraph ua).Adj v₁ wa → (G.linkGraph ub).Adj v₁ wb → G.shadowGraph.Adj wa wb :=
    fun {ua ub uc wa wb} he ha hb ↦ by
      have hadj_ab := (triple_mem_edges_adj he).1
      have hwab : wa ≠ wb := fun h ↦ not_adj_of_common_link hcan ha (h ▸ hb) hadj_ab
      by_contra hnadj
      have hub_v₁ : ub ≠ v₁ := fun h ↦ G.not_linkGraph_adj_self_left ub wb (h ▸ hb)
      have hadj_wa : (G.linkGraph wa).Adj ub v₁ := (hsat wa wb hwab hnadj).symm ▸
        linkGraph_adj.mpr ⟨hub_v₁, perm312 ub v₁ wb ▸ (linkGraph_adj.mp hb).2⟩
      exact not_adj_of_common_link hcan ha (linkGraph_adj.mpr
        ⟨(linkGraph_adj.mp ha).1, (perm312 ub v₁ wa).symm ▸ (linkGraph_adj.mp hadj_wa).2⟩) hadj_ab
  have hmemL : ∀ {w : Fin n}, w ∈ L →
      G.shadowGraph.Adj u₁ w ∧ G.shadowGraph.Adj u₂ w ∧ G.shadowGraph.Adj u₃ w := fun hw ↦ by
    simp only [L, mem_sdiff, mem_union, mem_univ, true_and, not_or, not_not,
      mem_neighborFinset_iff] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  rcases hmemL hv₁L with ⟨hu1v1, hu2v1, hu3v1⟩; rcases hmemL hv₂L with ⟨hu1v2, hu2v2, hu3v2⟩
  rcases hmemL hv₃L with ⟨hu1v3, hu2v3, hu3v3⟩; rcases hmemL hv₄L with ⟨hu1v4, hu2v4, hu3v4⟩
  have hv12 := shadowGraph_adj_of_mem h12.ne (linkGraph_adj.mp h12).2 (by simp) (by simp)
  have hv13 := shadowGraph_adj_of_mem h13.ne (linkGraph_adj.mp h13).2 (by simp) (by simp)
  have hv14 := shadowGraph_adj_of_mem h14.ne (linkGraph_adj.mp h14).2 (by simp) (by simp)
  have hv23 := hleaf he_u h12 h13
  have hv24 := hleaf (perm132 u₁ u₂ u₃ ▸ he_u) h12 h14
  have hv34 := hleaf (perm231 u₁ u₂ u₃ ▸ he_u) h13 h14
  let S₇ : Fin 7 → Fin n := ![u₁, u₂, u₃, v₁, v₂, v₃, v₄]
  have hS₇_lt : ∀ i j : Fin 7, i < j → G.shadowGraph.Adj (S₇ i) (S₇ j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.lt_def, Fin.val_zero, Fin.reduceFinMk] at hij
    all_goals try omega
    all_goals dsimp [S₇]; assumption
  have hS₇ : ∀ i j : Fin 7, i ≠ j → G.shadowGraph.Adj (S₇ i) (S₇ j) := fun i j hij ↦
    (lt_or_gt_of_ne hij).elim (hS₇_lt i j) fun h ↦ (hS₇_lt j i h).symm
  let U : Finset (Sym2 (Fin n)) := univ.biUnion fun k : Fin 7 ↦ (G.linkGraph (S₇ k)).edgeFinset
  have hcard_U : #U = ∑ k : Fin 7, G.degree (S₇ k) :=
    (card_biUnion fun i _ j _ hij ↦ lem_union_triangle_free hcan (hS₇ i j hij)).trans
      (sum_congr rfl fun k _ ↦ card_edgeFinset_linkGraph G (S₇ k))
  have h2U_le : 2 * #U ≤ n * (n - 1) := by
    have hinj : #U = #(U.image Sym2.toFinset) :=
      (card_image_of_injOn fun s₁ _ s₂ _ h ↦
        Sym2.ext fun w ↦ by simp [← Sym2.mem_toFinset, h]).symm
    have hsub : U.image Sym2.toFinset ⊆ (univ : Finset (Fin n)).powersetCard 2 := fun T hT ↦ by
      rcases mem_image.mp hT with ⟨s, hs, rfl⟩; rcases mem_biUnion.mp hs with ⟨k, _, hsk⟩
      exact mem_powersetCard.mpr ⟨subset_univ _, Sym2.card_toFinset_of_not_isDiag s
        ((G.linkGraph (S₇ k)).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hsk))⟩
    have h1 := Nat.mul_le_mul_left 2
      (hinj.trans_le ((card_le_card hsub).trans_eq (by rw [card_powersetCard, card_fin])))
    rw [Nat.choose_two_right] at h1
    exact h1.trans (by rw [mul_comm]; exact Nat.div_mul_le_self (n * (n - 1)) 2)
  have hsum_le : (∑ k : Fin 7, (G.degree (S₇ k) : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hcast : ((2 * ∑ k : Fin 7, G.degree (S₇ k) : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
      rw [← hcard_U]; exact_mod_cast h2U_le
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    push_cast [hsub] at hcast; linarith
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, S₇, Matrix.cons_val_zero,
    Matrix.cons_val_succ] at hsum_le
  have hB_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) := by have : (3 : ℝ) ≤ n := mod_cast hn; nlinarith
  linarith [hdeg.1, hdeg.2.1, hdeg.2.2 u₃, hdeg.2.2 v₁, hdeg.2.2 v₂, hdeg.2.2 v₃, hdeg.2.2 v₄]

/-- The residual vertex set `L = univ \ (U₁ ∪ U₂ ∪ U₃)` of vertices adjacent to all three of
`u₁, u₂, u₃` in a link-saturated extremal cancellative 3-graph is empty. -/
theorem claim_emptyset (hG : G ∈ spectralExtremalCancellative 3 n)
    (hsat : ∀ u v : Fin n, u ≠ v → ¬ G.shadowGraph.Adj u v → G.linkGraph u = G.linkGraph v)
    {x : Fin n → ℝ} (hx : x ∈ lpSphereNonneg 3 (Fin n)) (heig : G.IsPEigenvector 3 x)
    {u₁ u₂ u₃ : Fin n} (hu₁ : ∀ v : Fin n, x v ≤ x u₁)
    (hu₂ : ∀ v ∈ neighborFinset G u₁, x v ≤ x u₂)
    (he_u : ({u₁, u₂, u₃} : Finset (Fin n)) ∈ G.edges) :
    univ \ ((univ \ neighborFinset G u₁) ∪ (univ \ neighborFinset G u₂) ∪
      (univ \ neighborFinset G u₃)) = ∅ := by
  set L := univ \ ((univ \ neighborFinset G u₁) ∪ (univ \ neighborFinset G u₂) ∪
    (univ \ neighborFinset G u₃))
  have hcan : G.IsCancellative := (mem_spectralExtremalCancellative_iff.mp hG).1
  have hiso_nb : ∀ {ua ub uc w w' : Fin n}, ({ua, ub, uc} : Finset (Fin n)) ∈ G.edges →
      (G.linkGraph ua).Adj w w' → w ∈ neighborFinset G uc → w' ∈ neighborFinset G ub :=
    fun {ua ub uc w w'} he hw_adj hwc ↦ by
      by_contra hnb
      have huaw' : ua ≠ w' := fun h ↦ G.not_linkGraph_adj_self_right ua w (h ▸ hw_adj)
      have hadj_w' : (G.linkGraph w').Adj ua uc :=
        (linkGraph_eq_of_notMem_neighborFinset hsat hnb) ▸
          linkGraph_adj.mpr ⟨(triple_mem_edges_distinct he).2.1, perm213 ua ub uc ▸ he⟩
      have hadj_uc : (G.linkGraph uc).Adj ua w' := linkGraph_adj.mpr
        ⟨huaw', by rw [perm213, ← perm312]; exact (linkGraph_adj.mp hadj_w').2⟩
      exact not_adj_of_common_link hcan hadj_uc
        (linkGraph_adj.mpr ⟨huaw', perm213 ua w w' ▸ (linkGraph_adj.mp hw_adj).2⟩)
        (mem_neighborFinset_iff.mp hwc)
  have hex_nb : ∀ {ua ub uc w : Fin n}, ({ua, ub, uc} : Finset (Fin n)) ∈ G.edges →
      w ∈ neighborFinset G ua → w ∈ neighborFinset G ub → w ∈ neighborFinset G uc →
      ∃ w', (w' ∈ neighborFinset G ua ∧ w' ∈ neighborFinset G ub ∧ w' ∈ neighborFinset G uc) ∧
        (G.linkGraph ua).Adj w w' := fun {ua ub uc w} he hwa hwb hwc ↦ by
    rcases shadowGraph_adj.mp (mem_neighborFinset_iff.mp hwa) with ⟨huaw, f, hf, hsub_f⟩
    obtain ⟨w', hw'ua, hw'w, hf_eq⟩ :=
      exists_third_of_mem_edges hf huaw (hsub_f (by simp)) (hsub_f (by simp))
    have hadj : (G.linkGraph ua).Adj w w' := linkGraph_adj.mpr ⟨hw'w.symm, hf_eq ▸ hf⟩
    exact ⟨w', ⟨mem_neighborFinset_iff.mpr (shadowGraph_adj_of_mem hw'ua.symm hf
        (hf_eq ▸ by simp) (hf_eq ▸ by simp)),
      hiso_nb he hadj hwc, hiso_nb (perm132 ua ub uc ▸ he) hadj hwb⟩, hadj⟩
  have hmemL : ∀ {w : Fin n}, w ∈ L ↔
      w ∈ neighborFinset G u₁ ∧ w ∈ neighborFinset G u₂ ∧ w ∈ neighborFinset G u₃ := fun {w} ↦ by
    simp only [L, mem_sdiff, mem_union, mem_univ, true_and, not_or, not_not, and_assoc]
  by_contra hne; obtain ⟨v₁, hv₁⟩ := nonempty_iff_ne_empty.mpr hne
  rcases hmemL.mp hv₁ with ⟨hv₁1, hv₁2, hv₁3⟩
  obtain ⟨v₂, hv₂, h12⟩ := hex_nb he_u hv₁1 hv₁2 hv₁3
  obtain ⟨v₃, hv₃, h13⟩ := hex_nb (perm213 u₁ u₂ u₃ ▸ he_u) hv₁2 hv₁1 hv₁3
  obtain ⟨v₄, hv₄, h14⟩ := hex_nb (perm312 u₁ u₂ u₃ ▸ he_u) hv₁3 hv₁1 hv₁2
  exact claim_color hG hsat hx heig hu₁ hu₂ he_u ⟨v₁, hv₁, v₂, hmemL.mpr hv₂,
    v₃, hmemL.mpr ⟨hv₃.2.1, hv₃.1, hv₃.2.2⟩, v₄, hmemL.mpr ⟨hv₄.2.1, hv₄.2.2, hv₄.1⟩,
    h12, h13, h14⟩

/-! ### Link-Saturated Extremal Characterization and Backward Switching Rigidity -/

/-- Every link-saturated extremal cancellative 3-graph on `Fin n` (`3 ≤ n`) is complete 3-partite
and isomorphic to `balancedTripartite3 n`. -/
theorem isIso_balancedTripartite3_of_link_saturated (hn : 3 ≤ n)
    (hG : G ∈ spectralExtremalCancellative 3 n)
    (hsat : ∀ u v : Fin n, u ≠ v → ¬ G.shadowGraph.Adj u v → G.linkGraph u = G.linkGraph v) :
    G.IsCompleteTripartite3 ∧ G.IsIso (balancedTripartite3 n) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx, hx_poly⟩ := G.exists_isMaxOn_polyForm_lpSphereNonneg (by norm_num : (0 : ℝ) < 3)
  have heig : G.IsPEigenvector 3 x :=
    isPEigenvector_iff.mpr ⟨lpSphereNonneg_subset_lpSphere 3 (Fin n) hx, hx_poly⟩
  have hpos := eigenvector_pos_of_mem_spectralExtremalCancellative hn (by norm_num) hG hx heig
  have hrad_pos := (pSpectralRadius_pos_of_mem_spectralExtremalCancellative hn (by norm_num) hG).1
  obtain ⟨u₁, _, hu₁_max⟩ := univ.exists_max_image x univ_nonempty
  have hu₁ : ∀ v : Fin n, x v ≤ x u₁ := fun v ↦ hu₁_max v (mem_univ v)
  have hne_nbhd : (neighborFinset G u₁).Nonempty := by
    have hsum_pos : 0 < ∑ e ∈ G.incEdges u₁, edgeProd x (e.erase u₁) :=
      eigenequation (by decide) (by norm_num : (1 : ℝ) ≤ 3) hx heig (hpos u₁) ▸
        mul_pos hrad_pos (Real.rpow_pos_of_pos (hpos u₁) _)
    obtain ⟨e₀, he₀, _⟩ := exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    rcases mem_incEdges_iff.mp he₀ with ⟨he₀G, hu₁e₀⟩
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hu₁e₀, G.edge_card e₀ he₀G]; omega)
    exact ⟨w, mem_neighborFinset_iff.mpr (shadowGraph_adj_of_mem (mem_erase.mp hw).1.symm
      he₀G hu₁e₀ (mem_of_mem_erase hw))⟩
  obtain ⟨u₂, hu₂_mem, hu₂⟩ := (neighborFinset G u₁).exists_max_image x hne_nbhd
  rcases shadowGraph_adj.mp (mem_neighborFinset_iff.mp hu₂_mem) with ⟨hu₁₂, e₁, he₁, hsub₁⟩
  obtain ⟨u₃, _, _, he_u_eq⟩ :=
    exists_third_of_mem_edges he₁ hu₁₂ (hsub₁ (by simp)) (hsub₁ (by simp))
  have he_u : ({u₁, u₂, u₃} : Finset (Fin n)) ∈ G.edges := he_u_eq ▸ he₁
  set U₁ := univ \ neighborFinset G u₁; set U₂ := univ \ neighborFinset G u₂
  set U₃ := univ \ neighborFinset G u₃
  have hemp := claim_emptyset hG hsat hx heig hu₁ hu₂ he_u
  have hunion : U₁ ∪ U₂ ∪ U₃ = univ := eq_univ_iff_forall.mpr fun w ↦ by
    by_contra hw; exact notMem_empty w (hemp ▸ mem_sdiff.mpr ⟨mem_univ w, hw⟩)
  have hdisj_of : ∀ {ua ub uc : Fin n}, ({ua, ub, uc} : Finset (Fin n)) ∈ G.edges →
      Disjoint (univ \ neighborFinset G ua) (univ \ neighborFinset G ub) := fun he ↦
    Finset.disjoint_left.mpr fun _ hza hzb ↦ G.not_linkGraph_adj_self_left _ _
      ((linkGraph_eq_of_notMem_neighborFinset hsat (mem_sdiff.mp hzb).2) ▸
        (linkGraph_eq_of_notMem_neighborFinset hsat (mem_sdiff.mp hza).2).symm ▸
        linkGraph_adj.mpr ⟨(triple_mem_edges_distinct he).2.2, he⟩)
  have hd12 : Disjoint U₁ U₂ := hdisj_of he_u
  have hd13 : Disjoint U₁ U₃ := hdisj_of (perm132 u₁ u₂ u₃ ▸ he_u)
  have hd23 : Disjoint U₂ U₃ := hdisj_of (perm231 u₁ u₂ u₃ ▸ he_u)
  have hpart : IsTripartition U₁ U₂ U₃ := isTripartition_iff.mpr ⟨hd12, hd13, hd23, hunion⟩
  have hle_one : ∀ (uk : Fin n) {e : Finset (Fin n)}, e ∈ G.edges →
      #(e ∩ (univ \ neighborFinset G uk)) ≤ 1 := fun uk {e} he ↦ by
    by_contra! hgt; obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
    rcases mem_inter.mp ha with ⟨hae, haU⟩; rcases mem_inter.mp hb with ⟨hbe, hbU⟩
    obtain ⟨c, _, hcb, he_eq⟩ := exists_third_of_mem_edges he hab hae hbe
    exact G.not_linkGraph_adj_self_right b c
      ((linkGraph_eq_of_notMem_neighborFinset hsat (mem_sdiff.mp hbU).2).symm ▸
        (linkGraph_eq_of_notMem_neighborFinset hsat (mem_sdiff.mp haU).2) ▸
        linkGraph_adj.mpr ⟨hcb, perm132 a b c ▸ he_eq ▸ he⟩)
  have hcomp : G.IsCompleteTripartite3 := by
    refine isCompleteTripartite3_iff.mpr ⟨U₁, U₂, U₃, hpart, ?_⟩
    ext e; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨fun he ↦ ⟨G.edge_card e he, ?_⟩, fun ⟨_, hcr⟩ ↦ ?_⟩
    · have hsum : #(e ∩ U₁) + #(e ∩ U₂) + #(e ∩ U₃) = 3 := by
        rw [← card_union_of_disjoint (hd12.mono inter_subset_right inter_subset_right),
          ← card_union_of_disjoint (disjoint_union_left.mpr
            ⟨hd13.mono inter_subset_right inter_subset_right,
              hd23.mono inter_subset_right inter_subset_right⟩),
          ← inter_union_distrib_left, ← inter_union_distrib_left, hunion, inter_univ,
          G.edge_card e he]
      have hc1 : #(e ∩ U₁) ≤ 1 := hle_one u₁ he; have hc2 : #(e ∩ U₂) ≤ 1 := hle_one u₂ he
      have hc3 : #(e ∩ U₃) ≤ 1 := hle_one u₃ he
      exact isCrossTriple_iff.mpr ⟨by omega, by omega, by omega⟩
    · obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := (isCrossTriple_iff_exists_mem hpart).mp hcr
      have hu₃U₃ : u₃ ∈ U₃ := mem_sdiff.mpr ⟨mem_univ _, notMem_neighborFinset_self G u₃⟩
      have ha_u₃ : a ≠ u₃ := fun h ↦ Finset.disjoint_left.mp hd13 ha (h ▸ hu₃U₃)
      have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hd12 ha (h ▸ hb)
      have he1 : ({a, u₂, u₃} : Finset (Fin n)) ∈ G.edges := (linkGraph_adj.mp
        ((linkGraph_eq_of_notMem_neighborFinset hsat (mem_sdiff.mp ha).2).symm ▸
          linkGraph_adj.mpr ⟨(triple_mem_edges_distinct he_u).2.2, he_u⟩)).2
      have he2 : ({b, a, u₃} : Finset (Fin n)) ∈ G.edges := (linkGraph_adj.mp
        ((linkGraph_eq_of_notMem_neighborFinset hsat (mem_sdiff.mp hb).2).symm ▸
          linkGraph_adj.mpr ⟨ha_u₃, perm213 a u₂ u₃ ▸ he1⟩)).2
      exact perm312 a b c ▸ (linkGraph_adj.mp
        ((linkGraph_eq_of_notMem_neighborFinset hsat (mem_sdiff.mp hc).2).symm ▸
          linkGraph_adj.mpr ⟨hab, by rw [perm312, perm213]; exact he2⟩)).2
  refine ⟨hcomp, ?_⟩
  have hcard_le : #G.edges ≤ balancedTripartiteCount n := by
    simpa using card_edges_le_balancedTripartiteCount_of_isTripartite3 hcomp.isTripartite3
  have hrad_le := (mem_spectralExtremalCancellative_iff.mp hG).2 (balancedTripartite3 n)
    (isCancellative_balancedTripartite3 n)
  rw [pSpectralRadius_balancedTripartite3 (by norm_num) n,
    lem_complete_tripartite_pSpectralRadius (by norm_num) hcomp,
    show (1 : ℝ) - 1 / 3 = (2 : ℝ) / 3 by norm_num] at hrad_le
  have hmul_le : (27 : ℝ) * (balancedTripartiteCount n : ℝ) ≤ (27 : ℝ) * (#G.edges : ℝ) :=
    (Real.rpow_le_rpow_iff (z := (2 : ℝ) / 3) (by positivity) (by positivity) (by positivity)).mp
      (by linarith)
  exact hcomp.isIso_balancedTripartite3_of_card_edges_eq (le_antisymm hcard_le
    (by exact_mod_cast (show (balancedTripartiteCount n : ℝ) ≤ (#G.edges : ℝ) by linarith)))

end LinkSaturated

private lemma linkGraph_adj_completeTripartite_third {n : ℕ} {H' : UniformHypergraph 3 (Fin n)}
    {M₁ M₂ M₃ : Finset (Fin n)} (hpM : IsTripartition M₁ M₂ M₃)
    (heM : H'.edges = (univ.powersetCard 3).filter (IsCrossTriple M₁ M₂ M₃))
    {w a b : Fin n} (hw : w ∈ M₃) :
    (H'.linkGraph w).Adj a b ↔ (a ∈ M₁ ∧ b ∈ M₂) ∨ (a ∈ M₂ ∧ b ∈ M₁) := by
  rcases isTripartition_iff.mp hpM with ⟨dm12, dm13, dm23, _⟩
  have hadj_of : ∀ {x y : Fin n}, x ∈ M₁ → y ∈ M₂ → (H'.linkGraph w).Adj x y :=
    fun {x y} hx hy ↦ by
      have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp dm12 hx (h ▸ hy)
      have hwx : w ≠ x := fun h ↦ Finset.disjoint_right.mp dm13 hw (h ▸ hx)
      have hwy : w ≠ y := fun h ↦ Finset.disjoint_right.mp dm23 hw (h ▸ hy)
      refine linkGraph_adj.mpr ⟨hxy, ?_⟩; rw [heM, mem_filter, mem_powersetCard]
      exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem (by simp [hwx, hwy]), card_pair hxy]⟩,
        (isCrossTriple_iff_exists_mem hpM).mpr ⟨x, hx, y, hy, w, hw, perm312 x y w⟩⟩
  refine ⟨fun hadj ↦ ?_, fun hmem ↦ hmem.elim (fun h ↦ hadj_of h.1 h.2)
    fun h ↦ (hadj_of h.2 h.1).symm⟩
  rcases linkGraph_adj.mp hadj with ⟨hab, he⟩; rw [heM, mem_filter] at he
  obtain ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, hEq⟩ := (isCrossTriple_iff_exists_mem hpM).mp he.2
  have hw_m₃ : w = m₃ := by
    have hm : w ∈ ({m₁, m₂, m₃} : Finset (Fin n)) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm
    exact hm.elim (fun h ↦ absurd (h ▸ hw) (Finset.disjoint_left.mp dm13 hm₁))
      fun h ↦ h.elim (fun h ↦ absurd (h ▸ hw) (Finset.disjoint_left.mp dm23 hm₂)) id
  subst hw_m₃
  have hwa : w ≠ a := fun h ↦ H'.not_linkGraph_adj_self_left w b (h ▸ hadj)
  have hwb : w ≠ b := fun h ↦ H'.not_linkGraph_adj_self_right w a (h ▸ hadj)
  have ha_or : a = m₁ ∨ a = m₂ := by
    simpa [hwa.symm] using (show a ∈ ({m₁, m₂, w} : Finset (Fin n)) from hEq ▸ by simp)
  have hb_or : b = m₁ ∨ b = m₂ := by
    simpa [hwb.symm] using (show b ∈ ({m₁, m₂, w} : Finset (Fin n)) from hEq ▸ by simp)
  rcases ha_or with rfl | rfl <;> rcases hb_or with rfl | rfl
  exacts [absurd rfl hab, Or.inl ⟨hm₁, hm₂⟩, Or.inr ⟨hm₂, hm₁⟩, absurd rfl hab]

private lemma exists_tripartition_of_isIso_balanced {n : ℕ} (hn : 3 ≤ n)
    {H' : UniformHypergraph 3 (Fin n)} (hiso : H'.IsIso (balancedTripartite3 n))
    {u v : Fin n} (huv : u ≠ v) (hnadj : ¬ H'.shadowGraph.Adj u v) :
    ∃ M₁ M₂ M₃ : Finset (Fin n), IsTripartition M₁ M₂ M₃ ∧
      H'.edges = (univ.powersetCard 3).filter (IsCrossTriple M₁ M₂ M₃) ∧
      M₁.Nonempty ∧ M₂.Nonempty ∧ u ∈ M₃ ∧ v ∈ M₃ := by
  rcases isTripartite3_iff.mp
      ((isTripartite3_congr hiso).mpr (isTripartite3_balancedTripartite3 n)) with
    ⟨V₁, V₂, V₃, hpV, hcrV⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  have hcard : #H'.edges = balancedTripartiteCount n :=
    φ.card_edges_eq.trans (card_edges_balancedTripartite3 n)
  have hedges : H'.edges = (univ.powersetCard 3).filter (IsCrossTriple V₁ V₂ V₃) :=
    eq_of_subset_of_card_le (fun e he ↦ mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, H'.edge_card e he⟩, hcrV e he⟩)
      (((card_crossTriples_eq_mul_mul hpV).trans_le (mul_mul_le_balancedTripartiteCount
        ((card_add_card_add_card_of_isTripartition hpV).trans (Fintype.card_fin n)))).trans_eq
        hcard.symm)
  have hprod : 0 < #V₁ * #V₂ * #V₃ := by
    rw [← card_crossTriples_eq_mul_mul hpV, ← hedges, hcard, balancedTripartiteCount_def]
    refine Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_ <;> omega
  have h1 : V₁.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod)
  have h2 : V₂.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod)
  have h3 : V₃.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hprod)
  have hrot : ∀ {A B C : Finset (Fin n)}, IsTripartition A B C →
      H'.edges = (univ.powersetCard 3).filter (IsCrossTriple A B C) →
      IsTripartition B C A ∧ H'.edges = (univ.powersetCard 3).filter (IsCrossTriple B C A) :=
    fun hp he ↦ ⟨by rcases isTripartition_iff.mp hp with ⟨d1, d2, d3, hu⟩; exact
      isTripartition_iff.mpr ⟨d3, d1.symm, d2.symm, by rw [← hu]; ext; simp; tauto⟩,
      he.trans (filter_congr fun _ _ ↦ by simp only [isCrossTriple_iff]; tauto)⟩
  have hrot_u : ∃ M₁ M₂ M₃ : Finset (Fin n), IsTripartition M₁ M₂ M₃ ∧
      H'.edges = (univ.powersetCard 3).filter (IsCrossTriple M₁ M₂ M₃) ∧
      M₁.Nonempty ∧ M₂.Nonempty ∧ u ∈ M₃ := by
    rcases mem_union.mp ((isTripartition_iff.mp hpV).2.2.2.symm ▸ mem_univ u) with hu12 | hu3
    · rcases mem_union.mp hu12 with hu1 | hu2
      · exact ⟨V₂, V₃, V₁, (hrot hpV hedges).1, (hrot hpV hedges).2, h2, h3, hu1⟩
      · have hr2 := hrot (hrot hpV hedges).1 (hrot hpV hedges).2
        exact ⟨V₃, V₁, V₂, hr2.1, hr2.2, h3, h1, hu2⟩
    · exact ⟨V₁, V₂, V₃, hpV, hedges, h1, h2, hu3⟩
  rcases hrot_u with ⟨M₁, M₂, M₃, hpM, heM, hM₁, hM₂, hu₃⟩
  rcases mem_union.mp ((isTripartition_iff.mp hpM).2.2.2.symm ▸ mem_univ v) with hv12 | hv3
  · rcases mem_union.mp hv12 with hv1 | hv2
    · obtain ⟨m₂, hm₂⟩ := hM₂
      exact absurd (shadowGraph_adj_of_mem huv (linkGraph_adj.mp
        ((linkGraph_adj_completeTripartite_third hpM heM hu₃).mpr (Or.inl ⟨hv1, hm₂⟩))).2
        (by simp) (by simp)) hnadj
    · obtain ⟨m₁, hm₁⟩ := hM₁
      exact absurd (shadowGraph_adj_of_mem huv (linkGraph_adj.mp
        ((linkGraph_adj_completeTripartite_third hpM heM hu₃).mpr (Or.inr ⟨hv2, hm₁⟩))).2
        (by simp) (by simp)) hnadj
  · exact ⟨M₁, M₂, M₃, hpM, heM, hM₁, hM₂, hu₃, hv3⟩

private lemma linkGraph_eq_of_le_of_coord_eq {n : ℕ} (hn : 3 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hH : H ∈ spectralExtremalCancellative 3 n)
    {z : Fin n → ℝ} (hz : z ∈ lpSphereNonneg 3 (Fin n)) (heig : H.IsPEigenvector 3 z)
    {p q : Fin n} (hpq : z p = z q)
    (hle : ∀ a b, (H.linkGraph p).Adj a b → (H.linkGraph q).Adj a b) :
    H.linkGraph p = H.linkGraph q := by
  classical
  have hz_pos := eigenvector_pos_of_mem_spectralExtremalCancellative hn (by norm_num) hH hz heig
  have hsub : (H.linkGraph p).edgeFinset ⊆ (H.linkGraph q).edgeFinset := fun s hs ↦ by
    induction s using Sym2.ind with | _ a b =>
    exact SimpleGraph.mem_edgeFinset.mpr (hle a b (SimpleGraph.mem_edgeFinset.mp hs))
  have hsum : ∑ s ∈ (H.linkGraph p).edgeFinset, edgeProd z s.toFinset =
      ∑ s ∈ (H.linkGraph q).edgeFinset, edgeProd z s.toFinset := by
    rw [← eigenequation_three (by norm_num : (1 : ℝ) ≤ 3) hz heig (hz_pos p),
      ← eigenequation_three (by norm_num : (1 : ℝ) ≤ 3) hz heig (hz_pos q), hpq]
  have hEq : (H.linkGraph p).edgeFinset = (H.linkGraph q).edgeFinset := by
    by_contra hne
    have hsdiff : ((H.linkGraph q).edgeFinset \ (H.linkGraph p).edgeFinset).Nonempty :=
      sdiff_nonempty.mpr fun h ↦ hne (Subset.antisymm hsub h)
    linarith [sum_pos (fun s _ ↦ (edgeProd_apply z s.toFinset).symm ▸ prod_pos fun r _ ↦ hz_pos r)
      hsdiff, sum_sdiff_eq_sub hsub (f := fun s ↦ edgeProd z s.toFinset)]
  ext a b; simp [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hEq]

/-- Backward vertex-switching rigidity: if switching `u` onto `v` (`u ≠ v`, non-adjacent in
`H.shadowGraph`) on `H ∈ spectralExtremalCancellative 3 n` (`3 ≤ n`) produces a 3-graph isomorphic
to `balancedTripartite3 n`, then `H = transferHypergraph H u v`. -/
theorem eq_of_transferHypergraph_isIso_balancedTripartite3 {n : ℕ} (hn : 3 ≤ n)
    {H : UniformHypergraph 3 (Fin n)} (hH : H ∈ spectralExtremalCancellative 3 n)
    {u v : Fin n} (huv : u ≠ v) (hnadj : ¬ H.shadowGraph.Adj u v)
    (hiso : (transferHypergraph H u v).IsIso (balancedTripartite3 n)) :
    H = transferHypergraph H u v := by
  have hcan_H : H.IsCancellative := (mem_spectralExtremalCancellative_iff.mp hH).1
  obtain ⟨M₁, M₂, M₃, hpM, heM, hM₁, hM₂, hu₃, hv₃⟩ := exists_tripartition_of_isIso_balanced
    hn hiso huv (not_shadowGraph_adj_transferHypergraph H u v)
  rcases isTripartition_iff.mp hpM with ⟨dm12, dm13, dm23, hunionM⟩
  have hadj_Hv : ∀ a b : Fin n,
      (H.linkGraph v).Adj a b ↔ (a ∈ M₁ ∧ b ∈ M₂) ∨ (a ∈ M₂ ∧ b ∈ M₁) := fun a b ↦ by
    rw [← linkGraph_transferHypergraph_right huv hnadj,
      linkGraph_adj_completeTripartite_third hpM heM hv₃]
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz, hz_poly⟩ := H.exists_isMaxOn_polyForm_lpSphereNonneg (by norm_num : (0 : ℝ) < 3)
  have heig_z : H.IsPEigenvector 3 z :=
    isPEigenvector_iff.mpr ⟨lpSphereNonneg_subset_lpSphere 3 (Fin n) hz, hz_poly⟩
  have hlink_M₃ : ∀ w ∈ M₃, w ≠ u → w ≠ v → H.linkGraph w = H.linkGraph v :=
    fun w hw₃ hwu hwv ↦ by
      have hnadj_vw : ¬ H.shadowGraph.Adj v w := by
        rw [shadowGraph_adj]; rintro ⟨hvw, e, he, hsub⟩
        obtain ⟨c, _, hcw, he_eq⟩ :=
          exists_third_of_mem_edges he hvw (hsub (by simp)) (hsub (by simp))
        rcases (hadj_Hv w c).mp (linkGraph_adj.mpr ⟨hcw.symm, he_eq ▸ he⟩) with
          ⟨hw1, _⟩ | ⟨hw2, _⟩
        exacts [Finset.disjoint_left.mp dm13 hw1 hw₃, Finset.disjoint_left.mp dm23 hw2 hw₃]
      refine (linkGraph_eq_of_le_of_coord_eq hn hH hz heig_z
        (lem_xu_eq_xv hn (by norm_num) hH hz heig_z hnadj_vw) fun a b hadj ↦ ?_).symm
      rcases linkGraph_adj.mp
        ((linkGraph_adj_completeTripartite_third hpM heM hw₃).mpr ((hadj_Hv a b).mp hadj))
        with ⟨hab, he_H'⟩
      have hu_not : u ∉ ({w, a, b} : Finset (Fin n)) := by
        rcases (hadj_Hv a b).mp hadj with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · simp [hwu.symm, show u ≠ a from fun h ↦ Finset.disjoint_right.mp dm13 hu₃ (h ▸ ha1),
            show u ≠ b from fun h ↦ Finset.disjoint_right.mp dm23 hu₃ (h ▸ hb2)]
        · simp [hwu.symm, show u ≠ a from fun h ↦ Finset.disjoint_right.mp dm23 hu₃ (h ▸ ha2),
            show u ≠ b from fun h ↦ Finset.disjoint_right.mp dm13 hu₃ (h ▸ hb1)]
      rcases mem_transferHypergraph_edges_iff.mp he_H' with ⟨heH, _⟩ | ⟨hu_in, _, _⟩
      exacts [linkGraph_adj.mpr ⟨hab, heH⟩, absurd hu_in hu_not]
  have hlink_uv : H.linkGraph u = H.linkGraph v := by
    by_contra hne_uv
    have hnot_le : ¬ ∀ v₁ v₂, (H.linkGraph u).Adj v₁ v₂ → (H.linkGraph v).Adj v₁ v₂ :=
      fun hle ↦ hne_uv (linkGraph_eq_of_le_of_coord_eq hn hH hz heig_z
        (lem_xu_eq_xv hn (by norm_num) hH hz heig_z hnadj) hle)
    push Not at hnot_le; rcases hnot_le with ⟨v₁, v₂, hsu, hsv⟩
    rcases linkGraph_adj.mp hsu with ⟨hv₁₂, he_uv₁₂⟩
    have hnot_M₃ : ∀ {w q : Fin n}, w ∈ M₃ → (H.linkGraph u).Adj w q → False :=
      fun {w q} hw₃ hadj_uwq ↦ by
        have hwu : w ≠ u := fun h ↦ H.not_linkGraph_adj_self_left u q (h ▸ hadj_uwq)
        have hwv : w ≠ v := fun h ↦ hnadj
          (shadowGraph_adj_of_mem huv (linkGraph_adj.mp hadj_uwq).2 (by simp) (by simp [h]))
        have huq : u ≠ q := fun h ↦ H.not_linkGraph_adj_self_right u w (h ▸ hadj_uwq)
        have hadj_v : (H.linkGraph v).Adj u q := hlink_M₃ w hw₃ hwu hwv ▸
          linkGraph_adj.mpr ⟨huq, perm213 u w q ▸ (linkGraph_adj.mp hadj_uwq).2⟩
        exact hnadj (shadowGraph_adj_of_mem huv (linkGraph_adj.mp hadj_v).2 (by simp) (by simp))
    have hv₁_12 : v₁ ∈ M₁ ∪ M₂ :=
      (mem_union.mp (hunionM.symm ▸ mem_univ v₁)).resolve_right fun h3 ↦ hnot_M₃ h3 hsu
    have hv₂_12 : v₂ ∈ M₁ ∪ M₂ :=
      (mem_union.mp (hunionM.symm ▸ mem_univ v₂)).resolve_right fun h3 ↦ hnot_M₃ h3 hsu.symm
    have hex_m : ∃ m : Fin n, (H.linkGraph v).Adj m v₁ ∧ (H.linkGraph v).Adj m v₂ := by
      rcases mem_union.mp hv₁_12 with hv₁1 | hv₁2 <;>
        rcases mem_union.mp hv₂_12 with hv₂1 | hv₂2
      · obtain ⟨m, hm⟩ := hM₂
        exact ⟨m, (hadj_Hv m v₁).mpr (Or.inr ⟨hm, hv₁1⟩), (hadj_Hv m v₂).mpr (Or.inr ⟨hm, hv₂1⟩)⟩
      · exact absurd ((hadj_Hv v₁ v₂).mpr (Or.inl ⟨hv₁1, hv₂2⟩)) hsv
      · exact absurd ((hadj_Hv v₁ v₂).mpr (Or.inr ⟨hv₁2, hv₂1⟩)) hsv
      · obtain ⟨m, hm⟩ := hM₁
        exact ⟨m, (hadj_Hv m v₁).mpr (Or.inl ⟨hm, hv₁2⟩), (hadj_Hv m v₂).mpr (Or.inl ⟨hm, hv₂2⟩)⟩
    obtain ⟨m, hmv₁, hmv₂⟩ := hex_m
    have hvm : v ≠ m := fun h ↦ H.not_linkGraph_adj_self_left v v₁ (h ▸ hmv₁)
    exact not_adj_of_common_link hcan_H
      (linkGraph_adj.mpr ⟨hvm, perm312 v m v₁ ▸ (linkGraph_adj.mp hmv₁).2⟩)
      (linkGraph_adj.mpr ⟨hvm, perm312 v m v₂ ▸ (linkGraph_adj.mp hmv₂).2⟩)
      (shadowGraph_adj_of_mem hv₁₂ he_uv₁₂ (by simp) (by simp))
  ext e; rw [mem_transferHypergraph_edges_iff]
  by_cases hue : u ∈ e
  · simp only [hue, not_true_eq_false, and_false, false_or, true_and]
    refine ⟨fun he ↦ ?_, fun ⟨hve, hins⟩ ↦ ?_⟩
    · obtain ⟨a, b, hab, her⟩ := card_eq_two.mp (by rw [card_erase_of_mem hue, H.edge_card e he])
      have he_eq : ({u, a, b} : Finset (Fin n)) = e := by rw [← her, insert_erase hue]
      exact ⟨fun hv ↦ hnadj (shadowGraph_adj_of_mem huv he hue hv),
        her ▸ (linkGraph_adj.mp (hlink_uv ▸ linkGraph_adj.mpr ⟨hab, he_eq ▸ he⟩)).2⟩
    · have hv_er : v ∉ e.erase u := fun hv ↦ hve (mem_of_mem_erase hv)
      have hc2 : #(e.erase u) = 2 := by
        have hc := H.edge_card (insert v (e.erase u)) hins
        rw [card_insert_of_notMem hv_er] at hc; omega
      obtain ⟨a, b, hab, her⟩ := card_eq_two.mp hc2
      rw [← insert_erase hue, her]
      exact (linkGraph_adj.mp (hlink_uv.symm ▸ linkGraph_adj.mpr ⟨hab, her ▸ hins⟩)).2
  · simp [hue]

/-! ### Main Spectral Extremal Theorem at `p = 3` and Divisible Edge Extremality -/

private lemma eq_empty_of_lt_three {n : ℕ} (hn : n < 3) (H : UniformHypergraph 3 (Fin n)) :
    H = empty 3 (Fin n) := by
  refine UniformHypergraph.ext (edges_empty.symm ▸ eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)
  have hc := three_le_of_mem_edges he; omega

private lemma isIso_balancedTripartite3_of_mem_spectralExtremalCancellative {n : ℕ} (hn : 3 ≤ n)
    {G : UniformHypergraph 3 (Fin n)} (hG : G ∈ spectralExtremalCancellative 3 n) :
    G.IsIso (balancedTripartite3 n) := by
  obtain ⟨s, seq, pairs, hseq0, hstep, hsat⟩ :=
    exists_switching_chain_to_link_saturated (by norm_num : (1 : ℝ) < 3) hG
  have hmem : ∀ k : Fin (s + 1), seq k ∈ spectralExtremalCancellative 3 n :=
    Fin.cases (hseq0.symm ▸ hG) fun i ↦ (hstep i).2.2.2
  have hiso_last : (seq (Fin.last s)).IsIso (balancedTripartite3 n) :=
    (isIso_balancedTripartite3_of_link_saturated hn (hmem (Fin.last s)) hsat).2
  have hback : ∀ d (hd : d ≤ s), seq ⟨s - d, by omega⟩ = seq (Fin.last s) := by
    intro d; induction d with
    | zero => intro _; exact congrArg seq (Fin.ext (by simp [Fin.last]))
    | succ d ih =>
      intro hd
      let i : Fin s := ⟨s - (d + 1), by omega⟩
      have hsucc : seq i.succ = seq (Fin.last s) := by
        simpa [i, show s - (d + 1) + 1 = s - d by omega] using ih (by omega)
      exact (eq_of_transferHypergraph_isIso_balancedTripartite3 hn (hmem i.castSucc)
        (hstep i).1 (hstep i).2.1 ((hstep i).2.2.1 ▸ hsucc ▸ hiso_last)).trans
        ((hstep i).2.2.1.symm.trans hsucc)
  have hG_eq : G = seq (Fin.last s) := by simpa [Nat.sub_self, hseq0] using hback s le_rfl
  rwa [hG_eq]

/-- Every cancellative 3-uniform hypergraph `G` on `Fin n` satisfies
`G.pSpectralRadius 3 ≤ (balancedTripartite3 n).pSpectralRadius 3`, with equality if and only if
`G` is isomorphic to `balancedTripartite3 n`. -/
theorem thm_p_eq_three {n : ℕ} {G : UniformHypergraph 3 (Fin n)} (hG : G.IsCancellative) :
    G.pSpectralRadius 3 ≤ (balancedTripartite3 n).pSpectralRadius 3 ∧
      (G.pSpectralRadius 3 = (balancedTripartite3 n).pSpectralRadius 3 ↔
        G.IsIso (balancedTripartite3 n)) := by
  rcases lt_or_ge n 3 with hn | hn
  · have hEq : G = balancedTripartite3 n :=
      (eq_empty_of_lt_three hn G).trans (eq_empty_of_lt_three hn (balancedTripartite3 n)).symm
    subst hEq; exact ⟨le_rfl, ⟨fun _ ↦ isIso_refl _, fun _ ↦ rfl⟩⟩
  · obtain ⟨G₀, hG₀⟩ := exists_mem_spectralExtremalCancellative 3 n
    have hub : ∀ H : UniformHypergraph 3 (Fin n), H.IsCancellative →
        H.pSpectralRadius 3 ≤ (balancedTripartite3 n).pSpectralRadius 3 := fun H hH ↦
      ((mem_spectralExtremalCancellative_iff.mp hG₀).2 H hH).trans_eq (pSpectralRadius_congr_iso 3
        (isIso_balancedTripartite3_of_mem_spectralExtremalCancellative hn hG₀))
    refine ⟨hub G hG, ⟨fun hEq ↦ ?_, fun hiso ↦ pSpectralRadius_congr_iso 3 hiso⟩⟩
    exact isIso_balancedTripartite3_of_mem_spectralExtremalCancellative hn
      (mem_spectralExtremalCancellative_iff.mpr ⟨hG, fun H hH ↦ (hub H hH).trans_eq hEq.symm⟩)

/-- Spectral proof of Bollobás's edge-extremal theorem when `n % 3 = 0`: every cancellative
3-graph `G` on `Fin n` has at most `balancedTripartiteCount n` hyperedges, with equality if and
only if `G` is isomorphic to `balancedTripartite3 n`. -/
theorem coro_edge_extremal {n : ℕ} (hmod : n % 3 = 0) {G : UniformHypergraph 3 (Fin n)}
    (hG : G.IsCancellative) :
    #G.edges ≤ balancedTripartiteCount n ∧
      (#G.edges = balancedTripartiteCount n ↔ G.IsIso (balancedTripartite3 n)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hEq : G = balancedTripartite3 0 := (eq_empty_of_lt_three (by decide) G).trans
      (eq_empty_of_lt_three (by decide) (balancedTripartite3 0)).symm
    subst hEq; rw [card_edges_balancedTripartite3]
    exact ⟨le_rfl, ⟨fun _ ↦ isIso_refl _, fun _ ↦ rfl⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by have := Nat.div_add_mod n 3; omega⟩
    have hk : 1 ≤ k := by omega
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hnR : (0 : ℝ) < ((3 * k : ℕ) : ℝ) := by positivity
    have hbt_eq : balancedTripartiteCount (3 * k) = k ^ 3 := by
      rw [balancedTripartiteCount_def, show 3 * k / 3 = k by omega,
        show (3 * k + 1) / 3 = k by omega, show (3 * k + 2) / 3 = k by omega]; ring
    have hrad_bt : (balancedTripartite3 (3 * k)).pSpectralRadius 3 = (k : ℝ) ^ 2 := by
      rw [pSpectralRadius_balancedTripartite3 (by norm_num) (3 * k), hbt_eq,
        show (1 : ℝ) - 1 / 3 = (2 : ℝ) / 3 by norm_num,
        show (27 : ℝ) * ((k ^ 3 : ℕ) : ℝ) = (3 * (k : ℝ)) ^ (3 : ℕ) by push_cast; ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num; ring
    let _ : Nonempty (Fin (3 * k)) := ⟨⟨0, by omega⟩⟩
    let z := uniformLpVec 3 (Fin (3 * k))
    have hz_sphere : z ∈ lpSphere 3 (Fin (3 * k)) := lpSphereNonneg_subset_lpSphere 3 _
      (uniformLpVec_mem_lpSphereNonneg (by norm_num) (Fin (3 * k)))
    have hpoly_z : G.polyForm z = (#G.edges : ℝ) / (k : ℝ) := by
      rw [polyForm_def, sum_congr rfl (g := fun _ ↦ (((3 * k : ℕ) : ℝ))⁻¹) fun e he ↦ ?_,
        sum_const, nsmul_eq_mul]
      · push_cast; field_simp
      · simp only [z, uniformLpVec_apply, Fintype.card_fin, prod_const, G.edge_card e he]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le,
          show -(1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hpoly_le := G.polyForm_le_pSpectralRadius (by norm_num) hz_sphere
    rcases thm_p_eq_three hG with ⟨hrad_le, hrad_iff⟩
    have hdiv_le : (#G.edges : ℝ) / (k : ℝ) ≤ (k : ℝ) ^ 2 :=
      hpoly_z ▸ hpoly_le.trans (hrad_le.trans_eq hrad_bt)
    have hcard_le : #G.edges ≤ balancedTripartiteCount (3 * k) := by
      rw [hbt_eq]; exact_mod_cast (show (#G.edges : ℝ) ≤ ((k ^ 3 : ℕ) : ℝ) by
        push_cast; nlinarith [(div_le_iff₀ hkR).mp hdiv_le])
    refine ⟨hcard_le, ⟨fun hEq ↦ hrad_iff.mp ?_, fun hiso ↦ ?_⟩⟩
    · have hpoly_eq : G.polyForm z = (k : ℝ) ^ 2 := by
        rw [hpoly_z, hEq, hbt_eq]; push_cast; field_simp
      linarith [hpoly_le, hrad_le, hrad_bt]
    · rcases isIso_iff.mp hiso with ⟨φ⟩
      exact φ.card_edges_eq.trans (card_edges_balancedTripartite3 (3 * k))

end Papers.arxiv_2207_03271
