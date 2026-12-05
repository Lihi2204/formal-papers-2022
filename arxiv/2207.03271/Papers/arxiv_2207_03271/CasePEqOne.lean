module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Ni, Lele Liu, Liying Kang, "Spectral
   Turán-Type Problems on Cancellative Hypergraphs", arXiv:2207.03271v2,
   https://arxiv.org/abs/2207.03271. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CancellativeTuran
public import Papers.arxiv_2207_03271.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Extremal Turán Theorem, Spectral Monotonicity, and the `p = 1` Case

Formalization of Bollobás's edge-extremal theorem for cancellative 3-uniform hypergraphs,
Nikiforov's monotonicity lemma for scaled `p`-spectral powers, the Frankl–Rödl minimum-support
pair-covering lemma, the step-by-step determination of the `1`-spectral radius of nonempty
cancellative 3-graphs, and the hypergraph Lagrangian identity, from Sections 1 and 3.2 of
Zhenyu Ni, Lele Liu, and Liying Kang, *Spectral Turán-Type Problems on Cancellative Hypergraphs*
(`arXiv:2207.03271v2`, `main.tex`), proved under standard Lean
axioms.

## Source correspondence

- `main.tex` Theorem 1.1 (`\label{thm:edge-extremal}`, `L163–165`): `thm_edge_extremal_card`,
  `thm_edge_extremal`, `turanNumber_cancellativeForbiddenFamily`.
- `main.tex` Lemma 3.7 (`\label{lem:nonincreasing}`, `L633–639`): `scaledSpectralPower`,
  `scaledSpectralPower_denom_pos`, `scaledSpectralPower_le_of_le`, `lem_nonincreasing`.
- `main.tex` Subsection 3.2 & Lemma 3.8 (`\label{lem:cover}`, `L663–671`):
  `exists_minSupport_isPEigenvector_one`, `lem_cover`.
- `main.tex` Theorem 3.3 (`\label{thm:p=1}`, `\eqref{eq:sum-eigenequations}`, `L673–711`):
  `induce_minSupport_steiner_properties`, `eq_sum_eigenequations`,
  `pSpectralRadius_one_eq_of_minSupport`, `one_ninth_le_pSpectralRadius_one`, `thm_p_eq_one`,
  `thm_p_eq_one_le`, `thm_p_eq_one_iff`, `counterexample_thm_p_eq_one_empty`.
- `main.tex` Remark 3.1 (`L713–717`): `hypergraphLagrangian`,
  `rem_pSpectralRadius_one_div_eq_lagrangian`.
-/

public section

namespace Papers.arxiv_2207_03271

open Finset TauCeti TauCeti.UniformHypergraph
open scoped symmDiff

/-! ### Edge-Extremal Turán Bound for Cancellative 3-Graphs -/

/-- Every cancellative 3-uniform hypergraph on a finite vertex type `V` has at most
`balancedTripartiteCount (Fintype.card V)` hyperedges. -/
theorem thm_edge_extremal_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : G.IsCancellative) :
    #G.edges ≤ balancedTripartiteCount (Fintype.card V) :=
  hG.card_edges_le_balancedTripartiteCount

/-- Bollobás's edge-extremal bound and uniqueness up to isomorphism for cancellative 3-graphs
on `Fin n`. -/
theorem thm_edge_extremal {n : ℕ} {G : UniformHypergraph 3 (Fin n)} (hG : G.IsCancellative) :
    #G.edges ≤ balancedTripartiteCount n ∧
      (#G.edges = balancedTripartiteCount n ↔ G.IsIso (balancedTripartite3 n)) :=
  ⟨by simpa using hG.card_edges_le_balancedTripartiteCount,
    hG.card_edges_eq_balancedTripartiteCount_iff_isIso⟩

/-- The family Turán number `ex(n, {F_4, F_5})` of the forbidden cancellative pair equals
`balancedTripartiteCount n`. -/
theorem turanNumber_cancellativeForbiddenFamily (n : ℕ) :
    turanNumber 3 cancellativeForbiddenFamily n = balancedTripartiteCount n := by
  refine le_antisymm ?_ ?_
  · rw [turanNumber_def]
    exact Finset.sup_le fun G hG ↦
      (thm_edge_extremal
        ((isCancellative_iff_isFree_cancellativeForbiddenFamily G).mpr
          (mem_freeHypergraphs_iff.mp hG))).1
  · rw [← card_edges_balancedTripartite3 n]
    exact card_edges_le_turanNumber
      ((isCancellative_iff_isFree_cancellativeForbiddenFamily _).mp
        (isCancellative_balancedTripartite3 n))

/-! ### Monotonicity of the Scaled `p`-Spectral Power -/

/-- Nikiforov's scaled `p`-spectral power `f_G(p) = (λ^{(p)}(G) / (r * |E(G)|)) ^ p`. -/
noncomputable def scaledSpectralPower {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) (p : ℝ) : ℝ :=
  (G.pSpectralRadius p / ((r : ℝ) * (#G.edges : ℝ))) ^ p

/-- Definitional unfolding of `scaledSpectralPower`. -/
theorem scaledSpectralPower_def {r : ℕ} {V : Type*} [Fintype V] (G : UniformHypergraph r V) :
    scaledSpectralPower G = fun p : ℝ ↦ (G.pSpectralRadius p / ((r : ℝ) * (#G.edges : ℝ))) ^ p :=
  by rfl

/-- Pointwise evaluation of `scaledSpectralPower G p`. -/
@[simp, grind =]
theorem scaledSpectralPower_apply {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) (p : ℝ) :
    scaledSpectralPower G p = (G.pSpectralRadius p / ((r : ℝ) * (#G.edges : ℝ))) ^ p := by rfl

/-- Strict positivity of the denominator `(r : ℝ) * (#G.edges : ℝ)` in `scaledSpectralPower`
when `1 ≤ r` and `G.edges.Nonempty`. -/
theorem scaledSpectralPower_denom_pos {r : ℕ} {V : Type*} {G : UniformHypergraph r V}
    (hr : 1 ≤ r) (hne : G.edges.Nonempty) :
    0 < (r : ℝ) * (#G.edges : ℝ) :=
  mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hne.card_pos)

/-- Pairwise monotonicity of `scaledSpectralPower G` for `1 ≤ q ≤ p`. -/
theorem scaledSpectralPower_le_of_le {r : ℕ} {V : Type*} [Fintype V]
    {p q : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (G : UniformHypergraph r V) :
    scaledSpectralPower G p ≤ scaledSpectralPower G q := by
  simpa only [scaledSpectralPower_apply] using
    G.pSpectralRadius_div_rpow_antitone (zero_lt_one.trans_le hq) hqp

/-- The function `p ↦ scaledSpectralPower G p` is non-increasing on `[1, ∞)`. -/
theorem lem_nonincreasing {r : ℕ} {V : Type*} [Fintype V] (G : UniformHypergraph r V) :
    AntitoneOn (scaledSpectralPower G) (Set.Ici 1) :=
  fun _q hq _p _hp hqp ↦ scaledSpectralPower_le_of_le hq hqp G

/-! ### Minimum-Support Eigenvectors and Pair Covering at `p = 1` -/

/-- On any nonempty finite vertex set `V`, `G` admits a nonnegative `1`-eigenvector of minimum
support cardinality among all nonnegative `1`-eigenvectors. -/
theorem exists_minSupport_isPEigenvector_one {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (G : UniformHypergraph r V) :
    ∃ x ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 x ∧
      ∀ y ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 y → #(vecSupport x) ≤ #(vecSupport y) := by
  classical
  obtain ⟨x₀, hx₀, hmax₀⟩ := G.exists_isMaxOn_polyForm_lpSphereNonneg zero_lt_one
  have heig₀ : G.IsPEigenvector 1 x₀ :=
    isPEigenvector_iff.mpr ⟨lpSphereNonneg_subset_lpSphere 1 V hx₀, hmax₀⟩
  let P : ℕ → Prop := fun k ↦
    ∃ x ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 x ∧ #(vecSupport x) = k
  have hP : ∃ k, P k := ⟨#(vecSupport x₀), x₀, hx₀, heig₀, rfl⟩
  obtain ⟨x, hx, heig, hcard⟩ := Nat.find_spec hP
  exact ⟨x, hx, heig, fun y hy hyeig ↦ hcard ▸ Nat.find_min' hP ⟨y, hy, hyeig, rfl⟩⟩

/-- Frankl–Rödl minimum-support pair-covering property: if `x ∈ lpSphereNonneg 1 V` is a
`1`-eigenvector of `G` with minimum support cardinality, every pair of distinct vertices in
`vecSupport x` lies in an edge of `G.induce (vecSupport x)`. -/
theorem lem_cover {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {x : V → ℝ}
    (hx : x ∈ lpSphereNonneg 1 V) (heig : G.IsPEigenvector 1 x)
    (hmin : ∀ y ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 y → #(vecSupport x) ≤ #(vecSupport y))
    {u v : V} (huv : u ≠ v) (hu : u ∈ vecSupport x) (hv : v ∈ vecSupport x) :
    ∃ e ∈ (G.induce (vecSupport x)).edges, u ∈ e ∧ v ∈ e := by
  have hmin' : ∀ y ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 y →
      #(univ.filter fun w ↦ x w ≠ 0) ≤ #(univ.filter fun w ↦ y w ≠ 0) := fun y hy hyeig ↦ by
    rw [← vecSupport_eq_filter x, ← vecSupport_eq_filter y]; exact hmin y hy hyeig
  rw [vecSupport_eq_filter x] at hu hv ⊢
  exact G.exists_edge_mem_induce_of_minSupport_isPEigenvector hx heig hmin' huv hu hv

/-! ### Induced Steiner-Triple Structure and the `1`-Spectral Radius of Cancellative 3-Graphs -/

private lemma isCancellative_induce {V : Type*} [DecidableEq V] {G : UniformHypergraph 3 V}
    (hG : G.IsCancellative) (S : Finset V) : (G.induce S).IsCancellative :=
  isCancellative_iff.mpr fun A hA B hB C hC ↦
    isCancellative_iff.mp hG A (mem_induce_edges_iff.mp hA).1
      B (mem_induce_edges_iff.mp hB).1 C (mem_induce_edges_iff.mp hC).1

private lemma sum_offDiag_add_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ p ∈ s.offDiag, f p.1 * f p.2) + ∑ u ∈ s, f u ^ 2 = (∑ u ∈ s, f u) ^ 2 := by
  classical
  have hpart : s ×ˢ s = s.offDiag ∪ s.image fun u ↦ (u, u) := by
    ext ⟨u, v⟩; simp only [mem_product, mem_union, mem_offDiag, mem_image, Prod.mk.injEq]
    by_cases huv : u = v <;> simp [huv]
  have hdisj : Disjoint s.offDiag (s.image fun u ↦ (u, u)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases mem_image.mp hp2 with ⟨_, _, rfl⟩; exact (mem_offDiag.mp hp1).2.2 rfl
  rw [show ∑ u ∈ s, f u ^ 2 = ∑ p ∈ s.image (fun u ↦ (u, u)), f p.1 * f p.2 by
    rw [sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1]
    exact sum_congr rfl fun u _ ↦ sq (f u),
    ← sum_union hdisj, ← hpart, sum_product, ← sum_mul_sum, ← sq]

private lemma shadowGraph_induce_adj_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {x : V → ℝ}
    (hx : x ∈ lpSphereNonneg 1 V) (heig : G.IsPEigenvector 1 x)
    (hmin : ∀ y ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 y → #(vecSupport x) ≤ #(vecSupport y))
    {u v : V} :
    (G.induce (vecSupport x)).shadowGraph.Adj u v ↔
      u ∈ vecSupport x ∧ v ∈ vecSupport x ∧ u ≠ v := by
  rw [shadowGraph_adj]
  refine ⟨fun ⟨huv, e, he, hsub⟩ ↦ ?_, fun ⟨hu, hv, huv⟩ ↦ ⟨huv, ?_⟩⟩
  · have heS := (mem_induce_edges_iff.mp he).2
    exact ⟨heS (hsub (by simp)), heS (hsub (by simp)), huv⟩
  · obtain ⟨e, he, hue, hve⟩ := lem_cover hx heig hmin huv hu hv
    exact ⟨e, he, fun w hw ↦ by
      rcases mem_insert.mp hw with rfl | hw' <;> [exact hue; exact (mem_singleton.mp hw') ▸ hve]⟩

/-- Steiner-triple structure on `H = G.induce (vecSupport x)` for a minimum-support nonnegative
`1`-eigenvector `x` of a nonempty cancellative 3-graph `G`: support size `3 ≤ #S`, cancellativity
of `H`, unique edge covering every distinct pair in `S`, completeness of `H.shadowGraph` on `S`,
link-graph edge-disjointness, regularity `2 * H.degree v = #S - 1` (`H.degree v = (#S - 1) / 2`),
and `6 * #H.edges = #S * (#S - 1)`. -/
theorem induce_minSupport_steiner_properties {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : G.IsCancellative) (hne : G.edges.Nonempty) {x : V → ℝ}
    (hx : x ∈ lpSphereNonneg 1 V) (heig : G.IsPEigenvector 1 x)
    (hmin : ∀ y ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 y → #(vecSupport x) ≤ #(vecSupport y)) :
    let S := vecSupport x
    let H := G.induce S
    3 ≤ #S ∧ H.IsCancellative ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃! e, e ∈ H.edges ∧ u ∈ e ∧ v ∈ e) ∧
      H.shadowGraph.induce (S : Set V) = ⊤ ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ [DecidableRel (H.linkGraph u).Adj]
        [DecidableRel (H.linkGraph v).Adj],
        Disjoint (H.linkGraph u).edgeFinset (H.linkGraph v).edgeFinset) ∧
      (∀ v ∈ S, 2 * H.degree v = #S - 1 ∧ H.degree v = (#S - 1) / 2) ∧
      6 * #H.edges = #S * (#S - 1) := by
  dsimp only
  let S := vecSupport x
  let H := G.induce S
  have hS3 : 3 ≤ #S := by
    have hpos : 0 < G.polyForm x :=
      (G.pSpectralRadius_pos_of_edges_nonempty (by decide) zero_lt_one hne).trans_eq heig.2.symm
    rw [polyForm_def] at hpos
    have ⟨e, he, hprod⟩ : ∃ e ∈ G.edges, ∏ w ∈ e, x w ≠ 0 := by
      by_contra hall; push Not at hall; rw [sum_eq_zero hall, mul_zero] at hpos; linarith
    exact (G.edge_card e he).symm.trans_le
      (card_le_card fun w hw ↦ mem_vecSupport_iff.mpr ((prod_ne_zero_iff.mp hprod) w hw))
  have hH_can : H.IsCancellative := isCancellative_induce hG S
  have huniq_pair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃! e, e ∈ H.edges ∧ u ∈ e ∧ v ∈ e := by
    intro u hu v hv huv
    obtain ⟨e₀, he₀, hu₀, hv₀⟩ := lem_cover hx heig hmin huv hu hv
    refine ⟨e₀, ⟨he₀, hu₀, hv₀⟩, fun e₁ ⟨he₁, hu₁, hv₁⟩ ↦ ?_⟩
    by_contra hne_e
    have hsub₁ : ({u, v} : Finset V) ⊆ e₁ := fun w hw ↦ by
      rcases mem_insert.mp hw with rfl | hw' <;> [exact hu₁; exact (mem_singleton.mp hw') ▸ hv₁]
    have hsub₀ : ({u, v} : Finset V) ⊆ e₀ := fun w hw ↦ by
      rcases mem_insert.mp hw with rfl | hw' <;> [exact hu₀; exact (mem_singleton.mp hw') ▸ hv₀]
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset hsub₁, H.edge_card e₁ he₁, card_pair huv] : #(e₁ \ {u, v}) = 1)
    obtain ⟨b, hb_eq⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset hsub₀, H.edge_card e₀ he₀, card_pair huv] : #(e₀ \ {u, v}) = 1)
    have haS : a ∈ S := (mem_induce_edges_iff.mp he₁).2
      (mem_sdiff.mp (ha_eq.symm ▸ mem_singleton_self a)).1
    have hbS : b ∈ S := (mem_induce_edges_iff.mp he₀).2
      (mem_sdiff.mp (hb_eq.symm ▸ mem_singleton_self b)).1
    have hab : a ≠ b := fun h ↦ hne_e <| by
      rw [← sdiff_union_of_subset hsub₁, ← sdiff_union_of_subset hsub₀, ha_eq, hb_eq, h]
    obtain ⟨e₃, he₃, ha₃, hb₃⟩ := lem_cover hx heig hmin hab haS hbS
    refine isCancellative_iff.mp hH_can e₁ he₁ e₀ he₀ e₃ he₃ hne_e fun w hw ↦ ?_
    rcases mem_symmDiff.mp hw with ⟨hw₁, hw₀⟩ | ⟨hw₀, hw₁⟩
    · have hsd : w ∈ e₁ \ {u, v} := mem_sdiff.mpr ⟨hw₁, fun h ↦ hw₀ (hsub₀ h)⟩
      rw [ha_eq, mem_singleton] at hsd; exact hsd ▸ ha₃
    · have hsd : w ∈ e₀ \ {u, v} := mem_sdiff.mpr ⟨hw₀, fun h ↦ hw₁ (hsub₁ h)⟩
      rw [hb_eq, mem_singleton] at hsd; exact hsd ▸ hb₃
  have htop : H.shadowGraph.induce (S : Set V) = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, Ne, Subtype.mk.injEq]
    exact ⟨fun h ↦ ((shadowGraph_induce_adj_iff hx heig hmin).mp h).2.2,
      fun huv ↦ (shadowGraph_induce_adj_iff hx heig hmin).mpr ⟨mem_coe.mp hu, mem_coe.mp hv, huv⟩⟩
  have hdisj_link : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ [DecidableRel (H.linkGraph u).Adj]
      [DecidableRel (H.linkGraph v).Adj],
      Disjoint (H.linkGraph u).edgeFinset (H.linkGraph v).edgeFinset :=
    fun u hu v hv huv _ _ ↦ lem_union_triangle_free hH_can
      ((shadowGraph_induce_adj_iff hx heig hmin).mpr ⟨hu, hv, huv⟩)
  have hdeg2 : ∀ v ∈ S, 2 * H.degree v = #S - 1 := fun v hv ↦ by
    have hpart : S.erase v = (H.incEdges v).biUnion (·.erase v) := by
      ext u; rw [mem_erase, mem_biUnion]
      refine ⟨fun ⟨huv, hu⟩ ↦ ?_, fun ⟨e, he, hu_er⟩ ↦ ?_⟩
      · obtain ⟨e, he, hue, hve⟩ := lem_cover hx heig hmin huv hu hv
        exact ⟨e, mem_incEdges_iff.mpr ⟨he, hve⟩, mem_erase.mpr ⟨huv, hue⟩⟩
      · exact ⟨(mem_erase.mp hu_er).1,
          (mem_induce_edges_iff.mp (mem_incEdges_iff.mp he).1).2 (mem_of_mem_erase hu_er)⟩
    have hdisj : ∀ e₁ ∈ H.incEdges v, ∀ e₂ ∈ H.incEdges v, e₁ ≠ e₂ →
        Disjoint (e₁.erase v) (e₂.erase v) := fun e₁ he₁ e₂ he₂ hne_e ↦
      Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne_e <| by
        have huS : u ∈ S := (mem_induce_edges_iff.mp (mem_incEdges_iff.mp he₁).1).2
          (mem_of_mem_erase hu₁)
        obtain ⟨_, _, huniq⟩ := huniq_pair u huS v hv (mem_erase.mp hu₁).1
        exact (huniq e₁ ⟨(mem_incEdges_iff.mp he₁).1, mem_of_mem_erase hu₁,
          (mem_incEdges_iff.mp he₁).2⟩).trans
          (huniq e₂ ⟨(mem_incEdges_iff.mp he₂).1, mem_of_mem_erase hu₂,
            (mem_incEdges_iff.mp he₂).2⟩).symm
    have hcard_er : ∀ e ∈ H.incEdges v, #(e.erase v) = 2 := fun e he ↦ by
      rw [card_erase_of_mem (mem_incEdges_iff.mp he).2, H.edge_card e (mem_incEdges_iff.mp he).1]
    calc 2 * H.degree v = H.degree v * 2 := mul_comm _ _
      _ = ∑ e ∈ H.incEdges v, #(e.erase v) := by
          rw [sum_congr rfl hcard_er, sum_const, ← degree_def, smul_eq_mul]
      _ = #(S.erase v) := by rw [hpart, card_biUnion hdisj]
      _ = #S - 1 := card_erase_of_mem hv
  have h6m : 6 * #H.edges = #S * (#S - 1) := by
    have hsum_deg : ∑ v ∈ S, H.degree v = 3 * #H.edges := by
      rw [← H.sum_degree_eq_mul_card_edges]
      refine sum_subset (subset_univ S) fun v _ hvS ↦ ?_
      rw [degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he; exact hvS ((mem_induce_edges_iff.mp (mem_incEdges_iff.mp he).1).2
        (mem_incEdges_iff.mp he).2)
    calc 6 * #H.edges = 2 * (3 * #H.edges) := by ring
      _ = ∑ v ∈ S, 2 * H.degree v := by rw [← hsum_deg, mul_sum]
      _ = ∑ _v ∈ S, (#S - 1) := sum_congr rfl fun v hv ↦ hdeg2 v hv
      _ = #S * (#S - 1) := by rw [sum_const, smul_eq_mul]
  exact ⟨hS3, hH_can, huniq_pair, htop, hdisj_link,
    fun v hv ↦ ⟨hdeg2 v hv, by have hd := hdeg2 v hv; dsimp only [H, S] at hd ⊢; omega⟩, h6m⟩

/-- Summed `p = 1` eigenequations and Motzkin–Straus / Cauchy–Schwarz upper bound on
`vecSupport x`. -/
theorem eq_sum_eigenequations {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : G.IsCancellative) (hne : G.edges.Nonempty) {x : V → ℝ}
    (hx : x ∈ lpSphereNonneg 1 V) (heig : G.IsPEigenvector 1 x)
    (hmin : ∀ y ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 y → #(vecSupport x) ≤ #(vecSupport y))
    [DecidableRel (G.induce (vecSupport x)).shadowGraph.Adj] :
    let S := vecSupport x
    let H := G.induce S
    (#S : ℝ) * G.pSpectralRadius 1 = ∑ s ∈ H.shadowGraph.edgeFinset, edgeProd x s.toFinset ∧
      ∑ s ∈ H.shadowGraph.edgeFinset, edgeProd x s.toFinset =
        (1 / 2 : ℝ) * ∑ p ∈ S.offDiag, x p.1 * x p.2 ∧
      (#S : ℝ) * G.pSpectralRadius 1 ≤ (1 / 2 : ℝ) * (1 - 1 / (#S : ℝ)) := by
  dsimp only
  let S := vecSupport x
  let H := G.induce S
  obtain ⟨hS3, _, _, _, hdisj_link, _, _⟩ :=
    induce_minSupport_steiner_properties hG hne hx heig hmin
  let _ : ∀ u : V, DecidableRel (H.linkGraph u).Adj := fun _ ↦ Classical.decRel _
  have hu_eq : ∀ u ∈ S, G.pSpectralRadius 1 =
      ∑ s ∈ (H.linkGraph u).edgeFinset, edgeProd x s.toFinset := fun u hu ↦ by
    have hxu : 0 < x u := lt_of_le_of_ne (hx.1 u) (Ne.symm (mem_vecSupport_iff.mp hu))
    have heig_u := eigenequation (by decide : 1 ≤ 3) le_rfl hx heig hxu
    rw [sub_self, Real.rpow_zero, mul_one] at heig_u
    rw [heig_u, ← sum_incEdges_edgeProd_erase_eq_sum_linkGraph H x u]
    refine (sum_subset (fun e he ↦ mem_incEdges_iff.mpr
      ⟨(mem_induce_edges_iff.mp (mem_incEdges_iff.mp he).1).1, (mem_incEdges_iff.mp he).2⟩)
      fun e heG heH ↦ ?_).symm
    rcases mem_incEdges_iff.mp heG with ⟨he_edges, hue⟩
    have hnotS : ¬ e ⊆ S := fun hsub ↦
      heH (mem_incEdges_iff.mpr ⟨mem_induce_edges_iff.mpr ⟨he_edges, hsub⟩, hue⟩)
    obtain ⟨w, hwe, hwS⟩ := Finset.not_subset.mp hnotS
    rw [edgeProd_apply]
    exact prod_eq_zero (mem_erase.mpr ⟨by rintro rfl; exact hwS hu, hwe⟩)
      (not_not.mp (mt mem_vecSupport_iff.mpr hwS))
  have hshadow : H.shadowGraph.edgeFinset = S.biUnion fun u ↦ (H.linkGraph u).edgeFinset := by
    ext s; induction s using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_biUnion]
    refine ⟨fun hadj ↦ ?_, fun ⟨u, _, hs⟩ ↦ ?_⟩
    · rcases shadowGraph_adj.mp hadj with ⟨hab, e, heH, hsub⟩
      obtain ⟨u, hu_eq'⟩ := card_eq_one.mp
        (by rw [card_sdiff_of_subset hsub, H.edge_card e heH, card_pair hab] : #(e \ {a, b}) = 1)
      rcases mem_sdiff.mp (hu_eq'.symm ▸ mem_singleton_self u) with ⟨hue, hu_not⟩
      have he_eq : ({u, a, b} : Finset V) = e :=
        eq_of_subset_of_card_le (fun w hw ↦ by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;>
            [exact hue; exact hsub (by simp); exact hsub (by simp)])
          (by rw [H.edge_card e heH, card_insert_of_notMem
            (by simp [show u ≠ a from fun h ↦ hu_not (by simp [h]),
              show u ≠ b from fun h ↦ hu_not (by simp [h])]), card_pair hab])
      refine ⟨u, (mem_induce_edges_iff.mp heH).2 hue, ?_⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj]
      exact ⟨hab, he_eq.symm ▸ heH⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, linkGraph_adj] at hs
      exact shadowGraph_adj.mpr ⟨hs.1, {u, a, b}, hs.2, fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hw' <;>
          [simp; exact (mem_singleton.mp hw') ▸ by simp]⟩
  have hEq1 : (#S : ℝ) * G.pSpectralRadius 1 =
      ∑ s ∈ H.shadowGraph.edgeFinset, edgeProd x s.toFinset := by
    rw [hshadow, sum_biUnion fun u hu v hv huv ↦ hdisj_link u hu v hv huv,
      ← sum_congr rfl fun u hu ↦ hu_eq u hu, sum_const, nsmul_eq_mul]
  have hEq2 : ∑ s ∈ H.shadowGraph.edgeFinset, edgeProd x s.toFinset =
      (1 / 2 : ℝ) * ∑ p ∈ S.offDiag, x p.1 * x p.2 := by
    have hoff_bi : S.offDiag = H.shadowGraph.edgeFinset.biUnion fun s ↦ s.toFinset.offDiag := by
      ext ⟨a, b⟩; rw [mem_offDiag, mem_biUnion]
      refine ⟨fun ⟨ha, hb, hab⟩ ↦ ⟨s(a, b), ?_, ?_⟩, fun ⟨s, hs, hp⟩ ↦ ?_⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          shadowGraph_induce_adj_iff hx heig hmin]; exact ⟨ha, hb, hab⟩
      · rw [Sym2.toFinset_mk_eq, mem_offDiag]; simp [hab]
      · induction s using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          shadowGraph_induce_adj_iff hx heig hmin] at hs
        rw [Sym2.toFinset_mk_eq, mem_offDiag] at hp
        exact ⟨by rcases mem_insert.mp hp.1 with rfl | h <;>
            [exact hs.1; exact (mem_singleton.mp h) ▸ hs.2.1],
          by rcases mem_insert.mp hp.2.1 with rfl | h <;>
            [exact hs.1; exact (mem_singleton.mp h) ▸ hs.2.1], hp.2.2⟩
    have hdisj_off : ∀ s₁ ∈ H.shadowGraph.edgeFinset, ∀ s₂ ∈ H.shadowGraph.edgeFinset, s₁ ≠ s₂ →
        Disjoint s₁.toFinset.offDiag s₂.toFinset.offDiag := fun s₁ _ s₂ _ hne_s ↦
      Finset.disjoint_left.mpr fun ⟨a, b⟩ hp₁ hp₂ ↦ hne_s <| by
        rcases mem_offDiag.mp hp₁ with ⟨h1a, h1b, hab⟩
        rcases mem_offDiag.mp hp₂ with ⟨h2a, h2b, _⟩
        have hsub : ∀ s : Sym2 V, a ∈ s.toFinset → b ∈ s.toFinset → s = s(a, b) := by
          intro s ha hb; induction s using Sym2.ind with | _ u v =>
          rw [Sym2.toFinset_mk_eq] at ha hb; simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          exacts [absurd rfl hab, rfl, Sym2.eq_swap, absurd rfl hab]
        exact (hsub s₁ h1a h1b).trans (hsub s₂ h2a h2b).symm
    have hterm : ∀ s ∈ H.shadowGraph.edgeFinset,
        ∑ p ∈ s.toFinset.offDiag, x p.1 * x p.2 = 2 * edgeProd x s.toFinset := fun s hs ↦ by
      induction s using Sym2.ind with | _ a b =>
      have hab : a ≠ b := H.shadowGraph.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hs)
      rw [Sym2.toFinset_mk_eq, edgeProd_apply, prod_pair hab]
      have hsq := sum_offDiag_add_sum_sq ({a, b} : Finset V) x
      rw [sum_pair hab, sum_pair hab] at hsq
      linarith [show (x a + x b) ^ 2 = 2 * (x a * x b) + (x a ^ 2 + x b ^ 2) by ring]
    rw [hoff_bi, sum_biUnion hdisj_off, sum_congr rfl hterm, ← mul_sum]; ring
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by dsimp only [S]; positivity
  have hsum_S : ∑ u ∈ S, x u = 1 := by
    have h1 := hx.2; simp only [Real.rpow_one] at h1; rw [← h1]
    exact sum_subset (subset_univ S) fun u _ huS ↦ not_not.mp (mt mem_vecSupport_iff.mpr huS)
  have hcs : 1 / (#S : ℝ) ≤ ∑ u ∈ S, x u ^ 2 := (div_le_iff₀' hS_pos).mpr <| by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := x); rwa [hsum_S, one_pow] at h
  have hsplit := sum_offDiag_add_sum_sq S x
  rw [hsum_S, one_pow] at hsplit
  exact ⟨hEq1, hEq2, by linarith⟩

/-- Exact formula `G.pSpectralRadius 1 = (#S - 1) / (2 * #S ^ 2)` in terms of the minimum support
`S = vecSupport x` via the uniform test vector on `S`. -/
theorem pSpectralRadius_one_eq_of_minSupport {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hG : G.IsCancellative) (hne : G.edges.Nonempty) {x : V → ℝ}
    (hx : x ∈ lpSphereNonneg 1 V) (heig : G.IsPEigenvector 1 x)
    (hmin : ∀ y ∈ lpSphereNonneg 1 V, G.IsPEigenvector 1 y → #(vecSupport x) ≤ #(vecSupport y)) :
    G.pSpectralRadius 1 =
      ((#(vecSupport x) : ℝ) - 1) / (2 * (#(vecSupport x) : ℝ) ^ 2) := by
  classical
  let S := vecSupport x
  let H := G.induce S
  obtain ⟨hS3, _, _, _, _, _, h6m_nat⟩ :=
    induce_minSupport_steiner_properties hG hne hx heig hmin
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by dsimp only [S]; positivity
  let z : V → ℝ := fun v ↦ if v ∈ S then 1 / (#S : ℝ) else 0
  have hz_nn : ∀ v, 0 ≤ z v := fun v ↦ by dsimp only [z]; split_ifs <;> positivity
  have hz_mem : z ∈ lpSphereNonneg 1 V := by
    refine ⟨hz_nn, ?_⟩; simp only [z, Real.rpow_one]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div_cancel hS_pos.ne']
  have hz_low : ((#S : ℝ) - 1) / (2 * (#S : ℝ) ^ 2) ≤ G.pSpectralRadius 1 := by
    have hpoly_le := G.polyForm_le_pSpectralRadius zero_lt_one
      (lpSphereNonneg_subset_lpSphere 1 V hz_mem)
    have hsub_sum : 3 * ∑ e ∈ H.edges, edgeProd z e ≤ G.polyForm z := by
      rw [polyForm_eq_sum_edgeProd, edges_induce]; push_cast
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ G.edges)
          fun e _ _ ↦ by rw [edgeProd_apply]; exact prod_nonneg fun v _ ↦ hz_nn v) (by norm_num)
    have hprod_z : ∀ e ∈ H.edges, edgeProd z e = 1 / (#S : ℝ) ^ 3 := fun e he ↦ by
      have hz_eq : ∀ v ∈ e, z v = 1 / (#S : ℝ) := fun v hv ↦
        ite_eq_left_iff.mpr fun hn ↦ absurd ((mem_induce_edges_iff.mp he).2 hv) hn
      rw [edgeProd_apply, prod_congr rfl hz_eq, prod_const, H.edge_card e he, one_div_pow]
    have h6m : 6 * (#H.edges : ℝ) = (#S : ℝ) * ((#S : ℝ) - 1) := by
      have hc : (6 : ℝ) * (#H.edges : ℝ) = (#S : ℝ) * ((#S - 1 : ℕ) : ℝ) := by
        exact_mod_cast h6m_nat
      have hS1 : 1 ≤ #S := by dsimp only [S]; omega
      rwa [Nat.cast_sub hS1, Nat.cast_one] at hc
    have hval : 3 * ∑ e ∈ H.edges, edgeProd z e = ((#S : ℝ) - 1) / (2 * (#S : ℝ) ^ 2) := by
      rw [sum_congr rfl hprod_z, sum_const, nsmul_eq_mul]; field_simp [hS_pos.ne']; linarith
    linarith
  have hz_high : G.pSpectralRadius 1 ≤ ((#S : ℝ) - 1) / (2 * (#S : ℝ) ^ 2) := by
    have hup := (eq_sum_eigenequations hG hne hx heig hmin).2.2
    rw [le_div_iff₀ (by positivity : 0 < 2 * (#S : ℝ) ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right hup (by positivity : 0 ≤ 2 * (#S : ℝ))
    have hrhs : (1 / 2 : ℝ) * (1 - 1 / (#S : ℝ)) * (2 * (#S : ℝ)) = (#S : ℝ) - 1 := by
      field_simp [hS_pos.ne']
    linarith
  exact le_antisymm hz_high hz_low

/-- Single-edge Lagrangian lower bound: any 3-uniform hypergraph `G` with `G.edges.Nonempty`
satisfies `1 / 9 ≤ G.pSpectralRadius 1`. -/
theorem one_ninth_le_pSpectralRadius_one {V : Type*} [Fintype V]
    {G : UniformHypergraph 3 V} (hne : G.edges.Nonempty) :
    1 / 9 ≤ G.pSpectralRadius 1 := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  have he₀_card : #e₀ = 3 := G.edge_card e₀ he₀
  let w : V → ℝ := fun v ↦ if v ∈ e₀ then (1 / 3 : ℝ) else 0
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hw_mem : w ∈ lpSphereNonneg 1 V := by
    refine ⟨hw_nn, ?_⟩; simp only [w, Real.rpow_one]
    rw [sum_ite_mem, univ_inter, sum_const, he₀_card]; norm_num
  have hpoly_le := G.polyForm_le_pSpectralRadius zero_lt_one
    (lpSphereNonneg_subset_lpSphere 1 V hw_mem)
  have hsingle : (1 / 27 : ℝ) ≤ ∑ e ∈ G.edges, edgeProd w e := by
    refine (le_of_eq ?_).trans
      (single_le_sum (fun e _ ↦ by rw [edgeProd_apply]; exact prod_nonneg fun v _ ↦ hw_nn v) he₀)
    have hw_eq : ∀ v ∈ e₀, w v = 1 / 3 := fun v hv ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hv hn
    rw [edgeProd_apply, prod_congr rfl hw_eq, prod_const, he₀_card]; norm_num
  rw [polyForm_eq_sum_edgeProd] at hpoly_le; push_cast at hpoly_le
  linarith

/-- Every cancellative 3-uniform hypergraph `G` with `G.edges.Nonempty` satisfies
`G.pSpectralRadius 1 = 1 / 9`. -/
theorem thm_p_eq_one {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hG : G.IsCancellative) (hne : G.edges.Nonempty) :
    G.pSpectralRadius 1 = 1 / 9 := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v₀, _⟩ := card_pos.mp (by rw [G.edge_card e₀ he₀]; decide : 0 < #e₀)
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨x, hx, heig, hmin⟩ := exists_minSupport_isPEigenvector_one G
  have hS3 : (3 : ℝ) ≤ (#(vecSupport x) : ℝ) := by
    exact_mod_cast (induce_minSupport_steiner_properties hG ⟨e₀, he₀⟩ hx heig hmin).1
  have hS_pos : (0 : ℝ) < (#(vecSupport x) : ℝ) := by linarith
  have hle : G.pSpectralRadius 1 ≤ 1 / 9 := by
    rw [pSpectralRadius_one_eq_of_minSupport hG ⟨e₀, he₀⟩ hx heig hmin,
      div_le_iff₀ (by positivity : 0 < 2 * (#(vecSupport x) : ℝ) ^ 2)]
    have hquad : 0 ≤ (2 * (#(vecSupport x) : ℝ) - 3) * ((#(vecSupport x) : ℝ) - 3) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  exact le_antisymm hle (one_ninth_le_pSpectralRadius_one ⟨e₀, he₀⟩)

/-- Every cancellative 3-uniform hypergraph `G` (including edgeless hypergraphs) satisfies
`G.pSpectralRadius 1 ≤ 1 / 9`. -/
theorem thm_p_eq_one_le {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hG : G.IsCancellative) :
    G.pSpectralRadius 1 ≤ 1 / 9 := by
  rcases G.edges.eq_empty_or_nonempty with hemp | hne
  · have hG_emp : G = empty 3 V := UniformHypergraph.ext (hemp.trans edges_empty.symm)
    rw [hG_emp, pSpectralRadius_empty]; norm_num
  · exact (thm_p_eq_one hG hne).le

/-- For a cancellative 3-uniform hypergraph `G`, `G.pSpectralRadius 1 = 1 / 9` holds if and only
if `G.edges.Nonempty`. -/
theorem thm_p_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hG : G.IsCancellative) :
    G.pSpectralRadius 1 = 1 / 9 ↔ G.edges.Nonempty := by
  refine ⟨fun hEq ↦ ?_, thm_p_eq_one hG⟩
  rcases G.edges.eq_empty_or_nonempty with hemp | hne
  · have hG_emp : G = empty 3 V := UniformHypergraph.ext (hemp.trans edges_empty.symm)
    rw [hG_emp, pSpectralRadius_empty] at hEq; norm_num at hEq
  · exact hne

/-- The edgeless 3-uniform hypergraph on `Fin 3` is cancellative and has `1`-spectral radius `0`,
showing the necessity of `G.edges.Nonempty` for `G.pSpectralRadius 1 = 1 / 9`. -/
theorem counterexample_thm_p_eq_one_empty :
    (empty 3 (Fin 3)).IsCancellative ∧
      (empty 3 (Fin 3)).pSpectralRadius 1 = 0 ∧
      (empty 3 (Fin 3)).pSpectralRadius 1 ≠ 1 / 9 :=
  ⟨isCancellative_iff.mpr (by simp [edges_empty]),
    pSpectralRadius_empty 1,
    by rw [pSpectralRadius_empty]; norm_num⟩

/-! ### Hypergraph Lagrangian Identity -/

/-- The hypergraph Lagrangian `λ(G) = sup_{x ∈ Δ} ∑_{e ∈ E(G)} x(e)` over `lpSphereNonneg 1 V`. -/
noncomputable def hypergraphLagrangian {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) : ℝ :=
  sSup ((fun x : V → ℝ ↦ ∑ e ∈ G.edges, edgeProd x e) '' lpSphereNonneg 1 V)

/-- Definitional unfolding of `hypergraphLagrangian`. -/
theorem hypergraphLagrangian_def {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) :
    hypergraphLagrangian G =
      sSup ((fun x : V → ℝ ↦ ∑ e ∈ G.edges, edgeProd x e) '' lpSphereNonneg 1 V) := by rfl

/-- For any `r`-uniform hypergraph `G` (`1 ≤ r`) on a nonempty finite vertex set `V`,
`G.pSpectralRadius 1 / (r : ℝ)` equals the hypergraph Lagrangian `hypergraphLagrangian G`. -/
theorem rem_pSpectralRadius_one_div_eq_lagrangian {r : ℕ} (hr : 1 ≤ r)
    {V : Type*} [Fintype V] [Nonempty V] (G : UniformHypergraph r V) :
    G.pSpectralRadius 1 / (r : ℝ) = hypergraphLagrangian G := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let L : (V → ℝ) → ℝ := fun x ↦ ∑ e ∈ G.edges, edgeProd x e
  have hL_eq : ∀ x : V → ℝ, L x = G.polyForm x / (r : ℝ) := fun x ↦ by
    rw [polyForm_eq_sum_edgeProd, mul_div_cancel_left₀ _ hr_pos.ne']
  have hL_le : ∀ x ∈ lpSphereNonneg 1 V, L x ≤ G.pSpectralRadius 1 / (r : ℝ) := fun x hx ↦ by
    rw [hL_eq x]
    exact div_le_div_of_nonneg_right
      (G.polyForm_le_pSpectralRadius zero_lt_one (lpSphereNonneg_subset_lpSphere 1 V hx))
      hr_pos.le
  obtain ⟨x₀, hx₀, hmax₀⟩ := G.exists_isMaxOn_polyForm_lpSphereNonneg zero_lt_one
  rw [hypergraphLagrangian_def]
  refine le_antisymm ?_ (csSup_le ⟨L x₀, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hL_le x hx)
  rw [← hmax₀, ← hL_eq x₀]
  exact le_csSup ⟨G.pSpectralRadius 1 / (r : ℝ), fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ hL_le x hx⟩
    ⟨x₀, hx₀, rfl⟩

end Papers.arxiv_2207_03271
