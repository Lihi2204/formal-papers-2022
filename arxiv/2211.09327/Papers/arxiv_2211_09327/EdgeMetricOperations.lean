module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09327.EdgeMetricFamilies
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Nat.Log

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith

/-!
# Regular Bounds, Zubrilina's Characterization, and Corona/Join Edge Metric Dimension

This module formalizes the remaining Section 2 (`\label{prelim}`) edge-metric-dimension theorems
of `arXiv:2211.09327v1` under standard Lean axioms, together with counterexamples and sharp
repaired statements where cited claims omit structural hypotheses:
- **Filipović–Kartelj–Kratica regular bound (`\label{tab:fili}`)**:
  `one_add_clog_le_edgeMetricDim_of_isRegularOfDegree`.
- **Zubrilina's characterization of $\beta_e = n - 1$ (`\label{thm:theorem}`,
  `\label{thm:collary}`)**: exact iff criterion `edgeMetricDim_eq_card_sub_one_iff`, counterexample
  `diam_completeGraph_fin_three_ne_two` ($\mathrm{diam}(K_3) = 1 \ne 2$), sharp diameter repairs
  `diam_le_two_of_edgeMetricDim_eq_card_sub_one` and
  `diam_eq_two_iff_ne_top_of_edgeMetricDim_eq_card_sub_one`, and every-edge triangle membership
  `exists_common_neighbor_of_edgeMetricDim_eq_card_sub_one_of_adj`.
- **Corona and join edge metric dimension (`\label{thm:corona}`, `\label{thm:join}`)**:
  counterexample `edgeMetricDim_corona_completeGraph_one_two_ne` ($K_1 \odot K_2 \cong K_3$) with
  `[Nontrivial V]` repair `edgeMetricDim_corona`, and counterexample
  `edgeMetricDim_join_pathGraph_four_ne` ($P_4 \vee P_4$) with exact dominating-edge
  characterization `edgeMetricDim_join_eq_card_add_card_sub_one_iff`.

## Source correspondence

- Section 2 (`\label{prelim}`):
  - Filipović et al. (`\label{tab:fili}`): `one_add_clog_le_edgeMetricDim_of_isRegularOfDegree`.
  - Zubrilina (`\label{thm:theorem}`, `\label{thm:collary}`): `edgeMetricDim_eq_card_sub_one_iff`,
    `diam_completeGraph_fin_three_ne_two`, `diam_le_two_of_edgeMetricDim_eq_card_sub_one`,
    `diam_eq_two_iff_ne_top_of_edgeMetricDim_eq_card_sub_one`,
    `exists_common_neighbor_of_edgeMetricDim_eq_card_sub_one_of_adj`,
    `exists_triangle_of_edgeMetricDim_eq_card_sub_one`.
  - Peterin–Yero (`\label{thm:corona}`, `\label{thm:join}`):
    `edgeMetricDim_corona_completeGraph_one_two_ne`, `card_mul_sub_one_le_edgeMetricDim_corona`,
    `edgeMetricDim_corona`, `edgeMetricDim_join_eq_card_add_card_sub_one_iff`,
    `edgeMetricDim_join_pathGraph_four_ne`, `edgeMetricDim_join_completeGraph_left`,
    `edgeMetricDim_join_completeGraph_right`.

## Formalization notes

1. **Corona product (`\label{thm:corona}`)**: When $|V(\Gamma)| = 1$ ($\Gamma = K_1$) and
   $\Omega = K_2$, $\Gamma \odot \Omega \cong K_3$ has $\beta_e = 2 \ne 1 \cdot (2 - 1)$
   (`edgeMetricDim_corona_completeGraph_one_two_ne`). Adding $|V(\Gamma)| \ge 2$ yields
   $\beta_e(\Gamma \odot \Omega) = |V(\Gamma)|(|V(\Omega)| - 1)$ (`edgeMetricDim_corona`).
2. **Graph join (`\label{thm:join}`)**: For connected $\Gamma = \Omega = P_4$,
   $\beta_e(P_4 \vee P_4) \le 6 \ne 4 + 4 - 1$ (`edgeMetricDim_join_pathGraph_four_ne`). By
   Zubrilina's characterization, $\beta_e(G \vee H) = |V| + |W| - 1$ holds iff in at least one
   factor every vertex lies in a dominating edge
   (`edgeMetricDim_join_eq_card_add_card_sub_one_iff`).
3. **Diameter at $\beta_e = n - 1$ (`\label{thm:collary}`)**: For $\Gamma = K_3$ ($n = 3$),
   $\beta_e(K_3) = 2 = n - 1$, whereas $\mathrm{diam}(K_3) = 1 \ne 2$
   (`diam_completeGraph_fin_three_ne_two`). In general $\mathrm{diam}(\Gamma) \le 2$, with equality
   iff $\Gamma \ne K_n$ (`diam_eq_two_iff_ne_top_of_edgeMetricDim_eq_card_sub_one`), and every
   edge lies on a triangle (`exists_common_neighbor_of_edgeMetricDim_eq_card_sub_one_of_adj`).
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

section SharedCombinatorialHelpers

private lemma sym2_eq_of_forall_ne_mem {α : Type*} {v₀ a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ∀ z ≠ v₀, z ∈ s(a, b) ↔ z ∈ s(c, d)) : s(a, b) = s(c, d) := by
  classical
  have hdir : ∀ {p q r t : α}, r ≠ t → (∀ z ≠ v₀, z ∈ s(p, q) ↔ z ∈ s(r, t)) →
      v₀ ∈ s(p, q) → v₀ ∈ s(r, t) := fun {p q r t} hrt hm hv₀ ↦ by
    by_contra hnot
    have hr := (hm r (fun hr0 ↦ hnot (hr0 ▸ Sym2.mem_mk_left r t))).mpr (Sym2.mem_mk_left r t)
    have ht := (hm t (fun ht0 ↦ hnot (ht0 ▸ Sym2.mem_mk_right r t))).mpr (Sym2.mem_mk_right r t)
    simp only [Sym2.mem_iff] at hv₀ hr ht
    rcases hv₀ with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;>
      first | exact hrt rfl | exact hnot (by simp)
  exact Sym2.ext fun z ↦ if hz : z = v₀ then
    hz ▸ ⟨hdir hcd h, hdir hab fun w hw ↦ (h w hw).symm⟩ else h z hz

private lemma card_sdiff_le_one_of_pairwise_inter_nonempty {α : Type*} [DecidableEq α]
    {A S : Finset α} (hpair : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((S : Set α) ∩ {u, v}).Nonempty) :
    (A \ S).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro u v hu hv; by_contra huv
  obtain ⟨z, hzS, hmem⟩ := hpair u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
  exact hmem.elim (fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hzS))
    fun h ↦ (Finset.mem_sdiff.mp hv).2 (h ▸ hzS)

private lemma card_sub_one_le_inter_of_pairwise_inter_nonempty {α : Type*} [DecidableEq α]
    {A S : Finset α} (hpair : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((S : Set α) ∩ {u, v}).Nonempty) :
    A.card - 1 ≤ (A ∩ S).card := by
  have := card_sdiff_le_one_of_pairwise_inter_nonempty hpair
  have := Finset.card_inter_add_card_sdiff A S; omega

end SharedCombinatorialHelpers

/-! ### 5. Regular Graph Logarithmic Lower Bound (Filipović et al.) -/

section RegularGraphLogBound

variable {V : Type*}

/-- On a finite connected `r`-regular graph `G` with `2 ≤ r`,
`1 + Nat.clog 2 r ≤ G.edgeMetricDim`. -/
theorem one_add_clog_le_edgeMetricDim_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) : 1 + Nat.clog 2 r ≤ G.edgeMetricDim := by
  classical
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim; obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (G.neighborFinset v₀).card by rw [card_neighborFinset_eq_degree, hreg v₀]; omega)
  have hadj_a := (G.mem_neighborFinset v₀ a).mp ha; have hadj_b := (G.mem_neighborFinset v₀ b).mp hb
  have hnt : Nontrivial G.edgeSet := ⟨⟨s(v₀, a), hadj_a⟩, ⟨s(v₀, b), hadj_b⟩, fun h ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
      (fun ⟨_, h2⟩ ↦ hab h2) fun ⟨h1, _⟩ ↦ hadj_b.ne h1⟩
  obtain ⟨u₀, hu₀S⟩ := Finset.card_pos.mp
    (hScard ▸ one_le_edgeMetricDim_of_nontrivial_edgeSet G : 0 < S.card)
  let S' : Finset V := S.erase u₀
  let code : V → (S' → Bool) := fun x w ↦ decide (G.edgeDist w.1 s(u₀, x) = G.dist w.1 u₀)
  have hinj : Set.InjOn code (G.neighborFinset u₀ : Set V) := fun x hx y hy hcode ↦ by
    by_contra hxy
    have hux := (G.mem_neighborFinset u₀ x).mp hx; have huy := (G.mem_neighborFinset u₀ y).mp hy
    let e₁ : G.edgeSet := ⟨s(u₀, x), hux⟩; let e₂ : G.edgeSet := ⟨s(u₀, y), huy⟩
    have hne : e₁ ≠ e₂ := fun h ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim (fun ⟨_, h2⟩ ↦ hxy h2) fun ⟨h1, _⟩ ↦ huy.ne h1
    obtain ⟨w, hwS, hdiff⟩ := (hconn.isEdgeMetricGenerator_iff_dist S).mp hS hne
    by_cases hwu : w = u₀
    · subst hwu; simp [e₁, e₂] at hdiff
    · have hcw := congrFun hcode ⟨w, Finset.mem_erase.mpr ⟨hwu, hwS⟩⟩
      simp only [code, decide_eq_decide] at hcw
      have := hconn.pos_dist_of_ne hwu
      have := hux.diff_dist_adj (u := w); have := huy.diff_dist_adj (u := w)
      simp only [e₁, e₂, edgeDist_mk] at hdiff; rw [edgeDist_mk, edgeDist_mk] at hcw; omega
  have hr_le : r ≤ 2 ^ S'.card := calc r = G.degree u₀ := (hreg u₀).symm
    _ = (G.neighborFinset u₀).card := (card_neighborFinset_eq_degree G u₀).symm
    _ = ((G.neighborFinset u₀).image code).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (S' → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ S'.card := by simp
  have hclog : Nat.clog 2 r ≤ S'.card := Nat.clog_le_of_le_pow hr_le
  have hcard' : S'.card + 1 = S.card := Finset.card_erase_add_one hu₀S; omega

/-- Boundary counterexample to unguarded Corollary 1 (`\label{tab:fili}`) at `r = 1`:
`completeGraph (Fin 2)` is finite, connected, and `1`-regular, yet
`1 + Nat.clog 2 1 = 1 > 0 = (completeGraph (Fin 2)).edgeMetricDim` (`2 ≤ r` is required). -/
theorem one_add_clog_le_edgeMetricDim_completeGraph_fin_two_ne :
    (completeGraph (Fin 2)).Connected ∧
      (completeGraph (Fin 2)).IsRegularOfDegree 1 ∧
      ¬ (1 + Nat.clog 2 1 ≤ (completeGraph (Fin 2)).edgeMetricDim) := by
  refine ⟨connected_top, fun v ↦ by fin_cases v <;> decide, ?_⟩
  rw [edgeMetricDim_completeGraph_fin_two]; decide

end RegularGraphLogBound

/-! ### 6. Zubrilina's Characterization of $\beta_e = n - 1$ and Sharp Diameter Repair -/

section ZubrilinaCharacterization

variable {V : Type*}

private lemma adj_of_edgeEDist_spoke_eq {G : SimpleGraph V} {u w x y : V} (huw : u ≠ w)
    (huy : u ≠ y) (hx_adj : G.Adj x u) (hy_not : ¬ G.Adj y u)
    (heq : G.edgeEDist u s(w, x) = G.edgeEDist u s(w, y)) : G.Adj u w := by
  have hdx : G.edist u x = 1 := edist_eq_one_iff_adj.mpr hx_adj.symm
  have hdw_pos : 1 ≤ G.edist u w := Order.one_le_iff_pos.mpr (edist_pos_of_ne huw)
  have hdy_gt : 1 < G.edist u y := lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne huy))
    fun h1 ↦ hy_not (edist_eq_one_iff_adj.mp h1.symm).symm
  have h1 : G.edgeEDist u s(w, x) = 1 := by rw [edgeEDist_mk, hdx, min_eq_right hdw_pos]
  rw [h1, eq_comm, edgeEDist_mk] at heq
  rcases min_cases (G.edist u w) (G.edist u y) with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact edist_eq_one_iff_adj.mp (hm.symm.trans heq)
  · rw [hm] at heq; exact (ne_of_gt hdy_gt heq).elim

private lemma common_neighbor_of_not_isEdgeMetricGenerator_compl_pair {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (hnot : ¬ G.IsEdgeMetricGenerator (({x, y} : Set V)ᶜ)) :
    ∃ w : V, G.Adj x w ∧ G.Adj y w ∧
      ∀ u ∈ symmDiff (G.neighborSet x) (G.neighborSet y), G.Adj u w := by
  rw [G.isEdgeMetricGenerator_iff] at hnot; push Not at hnot
  obtain ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, heq, hne⟩ := hnot
  have hmem : ∀ z : V, z ≠ x → z ≠ y → (z ∈ e₁ ↔ z ∈ e₂) := fun z hzx hzy ↦ by
    rw [← G.edgeEDist_eq_zero_iff, ← G.edgeEDist_eq_zero_iff, heq z (by simp [hzx, hzy])]
  have hex_out : ∀ {e : Sym2 V}, e ∈ G.edgeSet → e = s(x, y) ∨ ∃ z ∈ e, z ≠ x ∧ z ≠ y := by
    intro e he; induction e using Sym2.ind with | _ a b =>
      have hab := (G.mem_edgeSet.mp he).ne
      by_cases ha : a = x ∨ a = y
      · by_cases hb : b = x ∨ b = y
        · left; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
        · push Not at hb; exact Or.inr ⟨b, Sym2.mem_mk_right a b, hb⟩
      · push Not at ha; exact Or.inr ⟨a, Sym2.mem_mk_left a b, ha⟩
  have he₁_not_xy : e₁ ≠ s(x, y) := fun h1 ↦ by
    rcases hex_out he₂ with h2 | ⟨z, hz2, hzx, hzy⟩
    · exact hne (Subtype.ext (h1.trans h2.symm))
    · exact (Sym2.mem_iff.mp (h1 ▸ (hmem z hzx hzy).mpr hz2)).elim hzx hzy
  obtain ⟨w, hw1, hwx, hwy⟩ := (hex_out he₁).resolve_left he₁_not_xy
  have hw2 : w ∈ e₂ := (hmem w hwx hwy).mp hw1
  obtain ⟨a, ha_eq⟩ := Sym2.mem_iff_exists.mp hw1; obtain ⟨b, hb_eq⟩ := Sym2.mem_iff_exists.mp hw2
  have hwa := (G.mem_edgeSet.mp (ha_eq ▸ he₁)).ne; have hwb := (G.mem_edgeSet.mp (hb_eq ▸ he₂)).ne
  have hab : a ≠ b := fun h ↦ hne (Subtype.ext (ha_eq.trans (h ▸ hb_eq.symm)))
  have ha_xy : a = x ∨ a = y := by
    by_contra ha_out; push Not at ha_out
    exact (Sym2.mem_iff.mp (hb_eq ▸ (hmem a ha_out.1 ha_out.2).mp
      (ha_eq ▸ Sym2.mem_mk_right w a))).elim hwa.symm hab
  have hb_xy : b = x ∨ b = y := by
    by_contra hb_out; push Not at hb_out
    exact (Sym2.mem_iff.mp (ha_eq ▸ (hmem b hb_out.1 hb_out.2).mpr
      (hb_eq ▸ Sym2.mem_mk_right w b))).elim hwb.symm hab.symm
  have h_wlog : ∀ {x' y' : V}, ({x', y'} : Set V) = {x, y} → G.Adj w x' → G.Adj w y' →
      (∀ z ∈ ({x, y} : Set V)ᶜ, G.edgeEDist z s(w, x') = G.edgeEDist z s(w, y')) →
      ∀ u ∈ symmDiff (G.neighborSet x') (G.neighborSet y'), u ∉ ({x', y'} : Set V) → G.Adj u w := by
    intro x' y' hset hwx' hwy' heq' u hu hu_not
    have hu_c : u ∈ ({x, y} : Set V)ᶜ := hset ▸ hu_not
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu_not
    have huw : u ≠ w := fun h ↦ by
      subst h; simp [mem_neighborSet, symmDiff_def, hwx'.symm, hwy'.symm] at hu
    simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, mem_neighborSet] at hu
    rcases hu with ⟨hx_adj, hy_not⟩ | ⟨hy_adj, hx_not⟩
    · exact adj_of_edgeEDist_spoke_eq huw hu_not.2 hx_adj hy_not (heq' u hu_c)
    · exact adj_of_edgeEDist_spoke_eq huw hu_not.1 hy_adj hx_not (heq' u hu_c).symm
  rcases ha_xy with hax | hay <;> rcases hb_xy with hbx | hby
  · exact (hab (hax.trans hbx.symm)).elim
  · subst hax hby
    have hxw := (G.mem_edgeSet.mp (ha_eq ▸ he₁)).symm
    have hyw := (G.mem_edgeSet.mp (hb_eq ▸ he₂)).symm
    refine ⟨w, hxw, hyw, fun u hu ↦ ?_⟩
    by_cases hux : u = a; · exact hux ▸ hxw
    by_cases huy : u = b; · exact huy ▸ hyw
    exact h_wlog rfl hxw.symm hyw.symm (fun z hz ↦ by simpa [ha_eq, hb_eq] using heq z hz)
      u hu (by simp [hux, huy])
  · subst hay hbx
    have hyw := (G.mem_edgeSet.mp (ha_eq ▸ he₁)).symm
    have hxw := (G.mem_edgeSet.mp (hb_eq ▸ he₂)).symm
    refine ⟨w, hxw, hyw, fun u hu ↦ ?_⟩
    by_cases hux : u = b; · exact hux ▸ hxw
    by_cases huy : u = a; · exact huy ▸ hyw
    exact h_wlog rfl hxw.symm hyw.symm (fun z hz ↦ by simpa [ha_eq, hb_eq] using (heq z hz).symm)
      u hu (by simp [hux, huy])
  · exact (hab (hay.trans hby.symm)).elim

private lemma not_isEdgeMetricGenerator_compl_pair_of_eq [Fintype V] {G : SimpleGraph V}
    (hV : 3 ≤ Fintype.card V) (hed : G.edgeMetricDim = Fintype.card V - 1)
    {x y : V} (hxy : x ≠ y) : ¬ G.IsEdgeMetricGenerator (({x, y} : Set V)ᶜ) := by
  classical
  intro hgen; let S : Finset V := (Finset.univ.erase x).erase y
  have hgenS : G.IsEdgeMetricGenerator (S : Set V) := fun e₁ e₂ hne ↦ by
    obtain ⟨z, hz, hdiff⟩ := hgen hne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact ⟨z, Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨hz.2, Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ z⟩⟩), hdiff⟩
  have hle := G.edgeMetricDim_le_of_isEdgeMetricGenerator hgenS
  have hcardS : S.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (by simp [hxy.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  omega

private lemma connected_of_edgeMetricDim_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hV : 3 ≤ Fintype.card V) (hed : G.edgeMetricDim = Fintype.card V - 1) : G.Connected := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun x y ↦ if hxy : x = y then hxy ▸ Reachable.refl x else ?_⟩
  obtain ⟨w, hxw, hyw, _⟩ := common_neighbor_of_not_isEdgeMetricGenerator_compl_pair hxy
    (not_isEdgeMetricGenerator_compl_pair_of_eq hV hed hxy)
  exact hxw.reachable.trans hyw.symm.reachable

private lemma edgeMetricDim_eq_zero_of_card_le_two [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V ≤ 2) : G.edgeMetricDim = 0 := by
  refine Nat.eq_zero_of_le_zero
    ((G.edgeMetricDim_le_of_isEdgeMetricGenerator (S := (∅ : Finset V)) ?_).trans_eq
      Finset.card_empty)
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
  exfalso; apply hne; apply Subtype.ext
  by_cases hemp : IsEmpty V
  · exact hemp.elim e₁.out.1
  · have hpos : 1 ≤ Fintype.card V :=
      @Fintype.card_pos V _ (not_isEmpty_iff.mp hemp)
    rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        exact ((G.mem_edgeSet.mp he₁).ne (Subsingleton.elim a₁ b₁)).elim
    · let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq (by omega)
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
          have h1' : e a₁ ≠ e b₁ := fun h ↦ (G.mem_edgeSet.mp he₁).ne (e.injective h)
          have h2' : e a₂ ≠ e b₂ := fun h ↦ (G.mem_edgeSet.mp he₂).ne (e.injective h)
          have hs : s(e a₁, e b₁) = s(e a₂, e b₂) := by
            rcases Fin.exists_fin_two.mp ⟨e a₁, rfl⟩ with ha1 | ha1 <;>
              rcases Fin.exists_fin_two.mp ⟨e b₁, rfl⟩ with hb1 | hb1 <;>
              rcases Fin.exists_fin_two.mp ⟨e a₂, rfl⟩ with ha2 | ha2 <;>
              rcases Fin.exists_fin_two.mp ⟨e b₂, rfl⟩ with hb2 | hb2 <;>
              simp_all [Sym2.eq_swap]
          simpa using congrArg (Sym2.map e.symm) hs

private lemma card_le_two_not_edgeMetricDim_eq_card_sub_one_of_connected [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hV : ¬ 3 ≤ Fintype.card V) :
    G.edgeMetricDim = Fintype.card V - 1 ↔
      ∀ x y : V, x ≠ y → ∃ w : V, G.Adj x w ∧ G.Adj y w ∧
        ∀ u ∈ symmDiff (G.neighborSet x) (G.neighborSet y), G.Adj u w := by
  have hpos : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hconn.nonempty
  rw [edgeMetricDim_eq_zero_of_card_le_two G (by omega)]
  have hcard_cases : Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
  rcases hcard_cases with h1 | h2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    simp only [h1, Nat.sub_self, true_iff]
    intro x y hxy; exact (hxy (Subsingleton.elim x y)).elim
  · rw [h2]; simp only [Nat.reduceSub, zero_ne_one, false_iff, not_forall, not_exists, not_and]
    let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq h2
    refine ⟨e.symm 0, e.symm 1, fun h ↦ by simpa using e.symm.injective h, fun w hxw hyw ↦ ?_⟩
    exfalso
    rcases Fin.exists_fin_two.mp ⟨e w, rfl⟩ with hw0 | hw1
    · have : w = e.symm 0 := e.injective (by simpa using hw0)
      subst this; exact G.loopless.irrefl _ hxw
    · have : w = e.symm 1 := e.injective (by simpa using hw1)
      subst this; exact G.loopless.irrefl _ hyw

/-- On a finite connected graph `G`, `G.edgeMetricDim = Fintype.card V - 1` iff for every
`x ≠ y`, some common neighbor `w` of `x` and `y` is adjacent to every
`u ∈ symmDiff (G.neighborSet x) (G.neighborSet y)`. -/
theorem edgeMetricDim_eq_card_sub_one_iff [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.edgeMetricDim = Fintype.card V - 1 ↔
      ∀ x y : V, x ≠ y → ∃ w : V, G.Adj x w ∧ G.Adj y w ∧
        ∀ u ∈ symmDiff (G.neighborSet x) (G.neighborSet y), G.Adj u w := by
  classical
  by_cases hV : 3 ≤ Fintype.card V
  · have : Nonempty V := hconn.nonempty
    refine ⟨fun hed x y hxy ↦ common_neighbor_of_not_isEdgeMetricGenerator_compl_pair hxy
      (not_isEdgeMetricGenerator_compl_pair_of_eq hV hed hxy), fun hzub ↦ ?_⟩
    have hdiam2 : ∀ a b : V, G.dist a b ≤ 2 := fun a b ↦
      if hab : a = b then by subst hab; simp
      else let ⟨w, haw, hbw, _⟩ := hzub a b hab; G.dist_le (Walk.cons haw (Walk.cons hbw.symm .nil))
    apply le_antisymm (edgeMetricDim_le_card_sub_one_of_nonempty G)
    obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim; rw [← hScard]
    suffices hcompl : (Sᶜ : Finset V).card ≤ 1 by have := Finset.card_add_card_compl S; omega
    rw [Finset.card_le_one_iff]; intro x y hx hy; by_contra hxy
    obtain ⟨w, hxw, hyw, hsymm⟩ := hzub x y hxy
    let e₁ : G.edgeSet := ⟨s(w, x), hxw.symm⟩; let e₂ : G.edgeSet := ⟨s(w, y), hyw.symm⟩
    have he_ne : e₁ ≠ e₂ := fun h ↦ (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
      (fun ⟨_, h2⟩ ↦ hxy h2) fun ⟨h1, _⟩ ↦ hyw.ne h1.symm
    obtain ⟨z, hzS, hdiff⟩ := (hconn.isEdgeMetricGenerator_iff_dist S).mp hS he_ne
    have hzx : z ≠ x := fun h ↦ (Finset.mem_compl.mp hx) (h ▸ hzS)
    have hzy : z ≠ y := fun h ↦ (Finset.mem_compl.mp hy) (h ▸ hzS)
    apply hdiff; simp only [e₁, e₂, edgeDist_mk]
    by_cases hzw : z = w
    · subst hzw; simp
    · have hzw_pos := hconn.pos_dist_of_ne hzw
      by_cases hxz : G.Adj x z <;> by_cases hyz : G.Adj y z
      · rw [dist_eq_one_iff_adj.mpr hxz.symm, dist_eq_one_iff_adj.mpr hyz.symm,
          min_eq_right hzw_pos]
      · rw [dist_eq_one_iff_adj.mpr (hsymm z (Or.inl ⟨hxz, hyz⟩)),
          min_eq_left (hconn.pos_dist_of_ne hzx), min_eq_left (hconn.pos_dist_of_ne hzy)]
      · rw [dist_eq_one_iff_adj.mpr (hsymm z (Or.inr ⟨hyz, hxz⟩)),
          min_eq_left (hconn.pos_dist_of_ne hzx), min_eq_left (hconn.pos_dist_of_ne hzy)]
      · rw [le_antisymm (hdiam2 z x) (hconn.one_lt_dist_of_ne_of_not_adj hzx fun h ↦ hxz h.symm),
          le_antisymm (hdiam2 z y) (hconn.one_lt_dist_of_ne_of_not_adj hzy fun h ↦ hyz h.symm)]
  · exact card_le_two_not_edgeMetricDim_eq_card_sub_one_of_connected hconn hV

/-- On `completeGraph (Fin 3)`, `edgeMetricDim = 2 = 3 - 1` while `diam = 1 ≠ 2`. -/
theorem diam_completeGraph_fin_three_ne_two :
    (completeGraph (Fin 3)).Connected ∧
      (completeGraph (Fin 3)).edgeMetricDim = Fintype.card (Fin 3) - 1 ∧
      (completeGraph (Fin 3)).diam = 1 ∧ (completeGraph (Fin 3)).diam ≠ 2 :=
  ⟨connected_top, edgeMetricDim_completeGraph (by decide), diam_top, by rw [diam_top]; decide⟩

private lemma card_le_one_and_top_of_card_le_two [Fintype V] {G : SimpleGraph V}
    (hV : Fintype.card V ≤ 2) (hed : G.edgeMetricDim = Fintype.card V - 1) :
    Fintype.card V ≤ 1 ∧ G = ⊤ := by
  have hed0 := edgeMetricDim_eq_zero_of_card_le_two G hV
  have hle1 : Fintype.card V ≤ 1 := by omega
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
  exact ⟨hle1, Subsingleton.elim G ⊤⟩

private lemma diam_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.diam = 0 := by
  by_cases hemp : IsEmpty V
  · exact diam_eq_zero_of_not_connected fun h ↦ hemp.elim h.nonempty.some
  · have hed0 : G.ediam ≤ 0 := ediam_le_of_edist_le fun x y ↦ by rw [Subsingleton.elim x y]; simp
    exact Nat.eq_zero_of_le_zero ((ENat.toNat_le_toNat hed0 (by simp)).trans_eq rfl)

/-- If `G.edgeMetricDim = Fintype.card V - 1` on a finite graph `G`, then `G.diam ≤ 2`. -/
theorem diam_le_two_of_edgeMetricDim_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hed : G.edgeMetricDim = Fintype.card V - 1) : G.diam ≤ 2 := by
  classical
  by_cases hV : 3 ≤ Fintype.card V
  · have hzub := (edgeMetricDim_eq_card_sub_one_iff
      (connected_of_edgeMetricDim_eq_card_sub_one hV hed)).mp hed
    have hediam : G.ediam ≤ 2 := ediam_le_of_edist_le fun x y ↦
      if hxy : x = y then by subst hxy; simp
      else let ⟨w, hxw, hyw, _⟩ :=
        hzub x y hxy; G.edist_le (Walk.cons hxw (Walk.cons hyw.symm .nil))
    exact (ENat.toNat_le_toNat hediam (by simp)).trans_eq rfl
  · obtain ⟨hle1, _⟩ := card_le_one_and_top_of_card_le_two (by omega) hed
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    rw [diam_eq_zero_of_subsingleton G]; decide

/-- When `G.edgeMetricDim = Fintype.card V - 1` on a finite graph `G`, `G.diam = 2 ↔ G ≠ ⊤`. -/
theorem diam_eq_two_iff_ne_top_of_edgeMetricDim_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hed : G.edgeMetricDim = Fintype.card V - 1) : G.diam = 2 ↔ G ≠ ⊤ := by
  by_cases hV : 3 ≤ Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hle2 := diam_le_two_of_edgeMetricDim_eq_card_sub_one hed
    have hne0 := connected_iff_diam_ne_zero.mp (connected_of_edgeMetricDim_eq_card_sub_one hV hed)
    change G.diam = 2 ↔ ¬ G = ⊤; rw [← G.diam_eq_one]; omega
  · obtain ⟨hle1, htop⟩ := card_le_one_and_top_of_card_le_two (by omega) hed
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    rw [diam_eq_zero_of_subsingleton G, htop]; simp

/-- If `G.edgeMetricDim = Fintype.card V - 1` on a finite graph `G`, then every edge of `G` lies on
a triangle. -/
theorem exists_common_neighbor_of_edgeMetricDim_eq_card_sub_one_of_adj [Fintype V]
    {G : SimpleGraph V} (hed : G.edgeMetricDim = Fintype.card V - 1) {a b : V} (hab : G.Adj a b) :
    ∃ c : V, G.Adj a c ∧ G.Adj b c := by
  by_cases hV : 3 ≤ Fintype.card V
  · have hconn := connected_of_edgeMetricDim_eq_card_sub_one hV hed
    obtain ⟨c, hac, hbc, _⟩ := (edgeMetricDim_eq_card_sub_one_iff hconn).mp hed a b hab.ne
    exact ⟨c, hac, hbc⟩
  · obtain ⟨hle1, _⟩ := card_le_one_and_top_of_card_le_two (by omega) hed
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact (hab.ne (Subsingleton.elim a b)).elim

/-- If `3 ≤ Fintype.card V` and `G.edgeMetricDim = Fintype.card V - 1`, then `G` contains a
triangle. -/
theorem exists_triangle_of_edgeMetricDim_eq_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hV : 3 ≤ Fintype.card V) (hed : G.edgeMetricDim = Fintype.card V - 1) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn := connected_of_edgeMetricDim_eq_card_sub_one hV hed
  obtain ⟨a, d, had⟩ := exists_pair_ne V; obtain ⟨p⟩ := hconn a d
  cases p with | nil => exact (had rfl).elim | @cons _ b _ hab _ =>
    obtain ⟨c, hac, hbc⟩ :=
      exists_common_neighbor_of_edgeMetricDim_eq_card_sub_one_of_adj hed hab
    exact ⟨a, b, c, hab, hbc, hac⟩

end ZubrilinaCharacterization

/-! ### 7. Corona and Join Edge Metric Dimension (Peterin–Yero) and Sharp Repairs -/

section CoronaAndJoin

variable {V W : Type*}

/-- When `G = completeGraph (Fin 1)` (`|V| = 1`) and `H = completeGraph (Fin 2)`,
`(G.corona H).edgeMetricDim = 2 ≠ 1 * (2 - 1)`. -/
theorem edgeMetricDim_corona_completeGraph_one_two_ne :
    (completeGraph (Fin 1)).Connected ∧ (completeGraph (Fin 2)).Connected ∧
      ((completeGraph (Fin 1)).corona (completeGraph (Fin 2))).edgeMetricDim = 2 ∧
      ((completeGraph (Fin 1)).corona (completeGraph (Fin 2))).edgeMetricDim ≠
        Fintype.card (Fin 1) * (Fintype.card (Fin 2) - 1) := by
  let G := completeGraph (Fin 1); let H := completeGraph (Fin 2)
  have htop : G.corona H = completeGraph (Fin 1 ⊕ Fin 1 × Fin 2) := by
    ext (u | ⟨u, w⟩) (v | ⟨v, z⟩) <;> simp [G, H, Subsingleton.elim u v, Prod.ext_iff]
  have hed : (G.corona H).edgeMetricDim = 2 := by
    rw [htop, edgeMetricDim_completeGraph (by decide)]; decide
  exact ⟨connected_top, connected_top, hed, by rw [hed]; decide⟩

private def coronaProj : V ⊕ V × W → V | .inl v => v | .inr p => p.1
private def coronaInFiber : V ⊕ V × W → ℕ | .inl _ => 0 | .inr _ => 1

private lemma corona_walk_length_ge {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V ⊕ V × W} (p : (G.corona H).Walk x y) (hne : coronaProj x ≠ coronaProj y) :
    coronaInFiber x + G.dist (coronaProj x) (coronaProj y) + coronaInFiber y ≤ p.length := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a z b hadj q ih =>
    simp only [Walk.length_cons]
    by_cases hzb : coronaProj z = coronaProj b
    · have haz : coronaProj a ≠ coronaProj z := fun h ↦ hne (h.trans hzb)
      rcases a with u | ⟨u, w⟩ <;> rcases z with v | ⟨v, w'⟩
      · have hduv : G.dist u v = 1 := dist_eq_one_iff_adj.mpr hadj
        rcases b with bv | ⟨bv, bw⟩
        · dsimp only [coronaProj, coronaInFiber] at hzb ⊢; subst hzb; simp [hduv]
        · dsimp only [coronaProj, coronaInFiber] at hzb ⊢; subst hzb
          have hq_pos : 1 ≤ q.length := by cases q with | cons _ _ => simp
          omega
      · exact (haz hadj).elim
      · exact (haz hadj).elim
      · exact (haz hadj.1).elim
    · have hih := ih hzb
      rcases a with u | ⟨u, w⟩ <;> rcases z with v | ⟨v, w'⟩
      · have htri := (corona_adj_inl_inl.mp hadj).diff_dist_adj (u := coronaProj b)
        rw [G.dist_comm (u := coronaProj b), G.dist_comm (u := coronaProj b)] at htri
        dsimp only [coronaProj, coronaInFiber] at *; omega
      · subst hadj; dsimp only [coronaProj, coronaInFiber] at *; omega
      · subst hadj; dsimp only [coronaProj, coronaInFiber] at *; omega
      · have huv : u = v := hadj.1; subst huv
        dsimp only [coronaProj, coronaInFiber] at *; omega

private lemma dist_corona_cross {G : SimpleGraph V} (H : SimpleGraph W) (hG : G.Connected)
    {x y : V ⊕ V × W} (hne : coronaProj x ≠ coronaProj y) :
    (G.corona H).dist x y =
      coronaInFiber x + G.dist (coronaProj x) (coronaProj y) + coronaInFiber y := by
  have hconn : (G.corona H).Connected := hG.corona H
  refine le_antisymm ?_ (by obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist x y
                            exact hq ▸ corona_walk_length_ge q hne)
  rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, w'⟩ <;>
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v <;>
    (let pm : (G.corona H).Walk (.inl u) (.inl v) := p.map (Embedding.coronaInl G H).toHom
     have hlen : pm.length = G.dist u v := (Walk.length_map _ _).trans hp)
  · exact ((G.corona H).dist_le pm).trans_eq (by simp [coronaProj, coronaInFiber, hlen])
  · exact ((G.corona H).dist_le (pm.concat (corona_adj_inl_inr.mpr rfl))).trans_eq
      (by simp [coronaProj, coronaInFiber, hlen])
  · exact ((G.corona H).dist_le (Walk.cons (corona_adj_inr_inl.mpr rfl) pm)).trans_eq
      (by simp [coronaProj, coronaInFiber, hlen]; omega)
  · exact ((G.corona H).dist_le
      (Walk.cons (corona_adj_inr_inl.mpr rfl) (pm.concat (corona_adj_inl_inr.mpr rfl)))).trans_eq
      (by simp [coronaProj, coronaInFiber, hlen]; omega)

private lemma edgeDist_eq_zero_iff_mem {α : Type*} {G' : SimpleGraph α} (hc : G'.Connected)
    (z : α) (e : Sym2 α) : G'.edgeDist z e = 0 ↔ z ∈ e := by
  induction e using Sym2.ind with | _ a b =>
    rw [edgeDist_mk, Nat.min_eq_zero_iff, (hc z a).dist_eq_zero_iff, (hc z b).dist_eq_zero_iff,
      Sym2.mem_iff]

/-- Unconditional corona lower bound for connected `G`:
`Fintype.card V * (Fintype.card W - 1) ≤ (G.corona H).edgeMetricDim`. -/
theorem card_mul_sub_one_le_edgeMetricDim_corona [Fintype V] [Fintype W]
    {G : SimpleGraph V} (H : SimpleGraph W) (hG : G.Connected) :
    Fintype.card V * (Fintype.card W - 1) ≤ (G.corona H).edgeMetricDim := by
  classical
  by_cases hW : Fintype.card W ≤ 1
  · rw [show Fintype.card W - 1 = 0 by omega, mul_zero]; exact Nat.zero_le _
  have hconn : (G.corona H).Connected := hG.corona H
  obtain ⟨S, hScard, hS⟩ := (G.corona H).exists_finset_card_eq_edgeMetricDim; rw [← hScard]
  let fib : V → Finset (V ⊕ V × W) := fun v ↦ Finset.univ.image (fun w : W ↦ Sum.inr (v, w))
  have hfib_le : ∀ v : V, Fintype.card W - 1 ≤ (fib v ∩ S).card := fun v ↦ by
    have hcard_fv : (fib v).card = Fintype.card W :=
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
    rw [← hcard_fv]
    refine card_sub_one_le_inter_of_pairwise_inter_nonempty (A := fib v) (S := S)
      fun x hx y hy hxy ↦ ?_
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hy
    have hw_ne : w₁ ≠ w₂ := fun h ↦ hxy (by rw [h])
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1S : Sum.inr (v, w₁) ∉ S := fun h ↦
      Set.eq_empty_iff_forall_notMem.mp hemp (Sum.inr (v, w₁)) ⟨Finset.mem_coe.mpr h, by simp⟩
    have h2S : Sum.inr (v, w₂) ∉ S := fun h ↦
      Set.eq_empty_iff_forall_notMem.mp hemp (Sum.inr (v, w₂)) ⟨Finset.mem_coe.mpr h, by simp⟩
    let e₁ : (G.corona H).edgeSet :=
      ⟨s(.inl v, .inr (v, w₁)), (G.corona H).mem_edgeSet.mpr (corona_adj_inl_inr.mpr rfl)⟩
    let e₂ : (G.corona H).edgeSet :=
      ⟨s(.inl v, .inr (v, w₂)), (G.corona H).mem_edgeSet.mpr (corona_adj_inl_inr.mpr rfl)⟩
    have he_ne : e₁ ≠ e₂ := fun h ↦
      (Sym2.eq_iff.mp (congrArg Subtype.val h)).elim
        (fun ⟨_, h2⟩ ↦ hw_ne (Prod.mk.inj (Sum.inr.inj h2)).2) fun ⟨h1, _⟩ ↦ nomatch h1
    obtain ⟨z, hzS, hdiff⟩ := (hconn.isEdgeMetricGenerator_iff_dist S).mp hS he_ne
    apply hdiff; simp only [e₁, e₂, edgeDist_mk]
    by_cases hzv : coronaProj z = v
    · rcases z with zv | ⟨zv, zw⟩
      · simp only [coronaProj] at hzv; subst hzv; simp [SimpleGraph.dist_self]
      · simp only [coronaProj] at hzv; subst hzv
        have hza := hconn.pos_dist_of_ne (v := .inr (zv, w₁))
          fun h ↦ h1S (h ▸ Finset.mem_coe.mp hzS)
        have hzb := hconn.pos_dist_of_ne (v := .inr (zv, w₂))
          fun h ↦ h2S (h ▸ Finset.mem_coe.mp hzS)
        rw [dist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl), min_eq_left hza, min_eq_left hzb]
    · rw [dist_corona_cross H hG hzv, dist_corona_cross H hG hzv, dist_corona_cross H hG hzv]
      simp only [coronaProj, coronaInFiber]
  have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint (fun v ↦ fib v ∩ S) :=
    fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx2).1
      exact hne.symm (Prod.mk.inj (Sum.inr.inj heq)).1
  calc Fintype.card V * (Fintype.card W - 1) = ∑ _v : V, (Fintype.card W - 1) := by simp
    _ ≤ ∑ v : V, (fib v ∩ S).card := Finset.sum_le_sum fun v _ ↦ hfib_le v
    _ = (Finset.univ.biUnion fun v ↦ fib v ∩ S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)

/-- When `G` is connected on `[Nontrivial V]` and `2 ≤ Fintype.card W`,
`(G.corona H).edgeMetricDim = Fintype.card V * (Fintype.card W - 1)`. -/
theorem edgeMetricDim_corona [Fintype V] [Fintype W] [Nontrivial V]
    {G : SimpleGraph V} (H : SimpleGraph W) (hG : G.Connected) (hW : 2 ≤ Fintype.card W) :
    (G.corona H).edgeMetricDim = Fintype.card V * (Fintype.card W - 1) := by
  classical
  apply le_antisymm _ (card_mul_sub_one_le_edgeMetricDim_corona H hG)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀, w₁, hw₁₀⟩ := exists_pair_ne W; have hw₁ : w₁ ≠ w₀ := hw₁₀.symm
  let S : Finset (V ⊕ V × W) :=
    Finset.univ.biUnion fun v : V ↦ (Finset.univ.erase w₀).image fun w ↦ Sum.inr (v, w)
  have hScard : S.card = Fintype.card V * (Fintype.card W - 1) := by
    rw [Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2,
        Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ, Finset.sum_const]; rfl
    · exact fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        exact hne.symm (Prod.mk.inj (Sum.inr.inj heq)).1
  have hmemS : ∀ (v : V) {w : W}, w ≠ w₀ → Sum.inr (v, w) ∈ S := fun v {w} hw ↦
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩, rfl⟩⟩
  have hconn : (G.corona H).Connected := hG.corona H
  have hgen : (G.corona H).IsEdgeMetricGenerator (S : Set _) := by
    rw [hconn.isEdgeMetricGenerator_iff_dist]; rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
    by_contra hcoll; push Not at hcoll; dsimp only at hcoll
    have hzero : ∀ (v : V) {w : W}, w ≠ w₀ → (Sum.inr (v, w) ∈ e₁ ↔ Sum.inr (v, w) ∈ e₂) :=
      fun v {w} hw ↦ by
        rw [← edgeDist_eq_zero_iff_mem hconn, ← edgeDist_eq_zero_iff_mem hconn,
          hcoll _ (hmemS v hw)]
    have hclass : ∀ {e : Sym2 (V ⊕ V × W)}, e ∈ (G.corona H).edgeSet →
        (∃ a b : V, G.Adj a b ∧ e = s(.inl a, .inl b)) ∨
        (∃ v : V, (∃ w : W, e = s(.inl v, .inr (v, w))) ∨
          (∃ a b : W, H.Adj a b ∧ e = s(.inr (v, a), .inr (v, b)))) := fun {e} he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with u | ⟨u, a⟩ <;> rcases y with v | ⟨v, b⟩
        · exact Or.inl ⟨u, v, he, rfl⟩
        · subst he; exact Or.inr ⟨u, Or.inl ⟨b, rfl⟩⟩
        · subst he; exact Or.inr ⟨u, Or.inl ⟨a, Sym2.eq_swap⟩⟩
        · rcases he with ⟨rfl, hab⟩; exact Or.inr ⟨u, Or.inr ⟨a, b, hab, rfl⟩⟩
    have hd_base : ∀ (u a b : V), G.Adj a b →
        ((G.corona H).edgeDist (.inr (u, w₁)) s(.inl a, .inl b) ≤ 1 ↔ u = a ∨ u = b) := by
      intro u a b _
      have hadj_self : ∀ v : V, (G.corona H).dist (.inr (v, w₁)) (.inl v) = 1 :=
        fun v ↦ dist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl)
      by_cases hua : u = a; · subst hua; simp [edgeDist_mk, hadj_self]
      by_cases hub : u = b; · subst hub; simp [edgeDist_mk, hadj_self]
      rw [edgeDist_mk, dist_corona_cross H hG (by simp [coronaProj, hua]),
        dist_corona_cross H hG (by simp [coronaProj, hub])]
      have := hG.pos_dist_of_ne hua; have := hG.pos_dist_of_ne hub
      simp only [coronaProj, coronaInFiber, hua, hub, or_self, iff_false]; omega
    have hd_fib_gt : ∀ {u v : V} (huv : u ≠ v) (w : W) {e : Sym2 (V ⊕ V × W)},
        ((∃ z : W, e = s(.inl v, .inr (v, z))) ∨
          (∃ a b : W, H.Adj a b ∧ e = s(.inr (v, a), .inr (v, b)))) →
        2 ≤ (G.corona H).edgeDist (.inr (u, w)) e := fun {u v} huv w {e} hfib ↦ by
      have := hG.pos_dist_of_ne huv
      rcases hfib with ⟨z, rfl⟩ | ⟨a, b, _, rfl⟩ <;>
        · rw [edgeDist_mk, dist_corona_cross H hG (by simp [coronaProj, huv]),
            dist_corona_cross H hG (by simp [coronaProj, huv])]
          simp only [coronaProj, coronaInFiber]; omega
    have hd_fib_self : ∀ (v : V) {e : Sym2 (V ⊕ V × W)},
        ((∃ z : W, e = s(.inl v, .inr (v, z))) ∨
          (∃ a b : W, H.Adj a b ∧ e = s(.inr (v, a), .inr (v, b)))) →
        ∃ w : W, w ≠ w₀ ∧ (G.corona H).edgeDist (.inr (v, w)) e ≤ 1 := fun v {e} hfib ↦ by
      rcases hfib with ⟨z, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact ⟨w₁, hw₁, by
          rw [edgeDist_mk, dist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl)]
          exact min_le_left _ _⟩
      · exact if ha0 : a = w₀ then
          ⟨b, ha0 ▸ hab.ne.symm, by rw [edgeDist_mk, SimpleGraph.dist_self]; simp⟩
        else ⟨a, ha0, by rw [edgeDist_mk, SimpleGraph.dist_self]; simp⟩
    have hbase_fib_contra : ∀ {a₁ b₁ v₂ : V} {e₂ : Sym2 (V ⊕ V × W)},
        G.Adj a₁ b₁ → (∀ u : V, (G.corona H).edgeDist (.inr (u, w₁)) s(.inl a₁, .inl b₁) =
          (G.corona H).edgeDist (.inr (u, w₁)) e₂) →
        ((∃ z : W, e₂ = s(.inl v₂, .inr (v₂, z))) ∨
          (∃ a b : W, H.Adj a b ∧ e₂ = s(.inr (v₂, a), .inr (v₂, b)))) → False := by
      intro a₁ b₁ v₂ e₂ hab₁ hc hfib₂
      have hsame : ∀ u : V, u = a₁ ∨ u = b₁ → u = v₂ := fun u hu ↦ by
        by_contra h; have h1 := (hd_base u a₁ b₁ hab₁).mpr hu
        have h2 := hd_fib_gt h w₁ hfib₂; rw [hc u] at h1; omega
      exact hab₁.ne ((hsame a₁ (Or.inl rfl)).trans (hsame b₁ (Or.inr rfl)).symm)
    have he_eq : e₁ = e₂ := by
      rcases hclass he₁ with ⟨a₁, b₁, hab₁, h1_eq⟩ | ⟨v₁, hfib₁⟩ <;>
        rcases hclass he₂ with ⟨a₂, b₂, hab₂, h2_eq⟩ | ⟨v₂, hfib₂⟩
      · subst h1_eq h2_eq
        have hp : ∀ u : V, u = a₁ ∨ u = b₁ ↔ u = a₂ ∨ u = b₂ := fun u ↦ by
          rw [← hd_base u a₁ b₁ hab₁, ← hd_base u a₂ b₂ hab₂, hcoll _ (hmemS u hw₁)]
        rcases (hp a₁).mp (Or.inl rfl) with rfl | rfl <;>
          rcases (hp b₁).mp (Or.inr rfl) with h1 | h2
        · exact (hab₁.ne h1.symm).elim
        · subst h2; rfl
        · subst h1; exact Sym2.eq_swap
        · exact (hab₁.ne h2.symm).elim
      · subst h1_eq; exact (hbase_fib_contra hab₁ (fun u ↦ hcoll _ (hmemS u hw₁)) hfib₂).elim
      · subst h2_eq; exact (hbase_fib_contra hab₂ (fun u ↦ (hcoll _ (hmemS u hw₁)).symm) hfib₁).elim
      · have hv_eq : v₁ = v₂ := by
          by_contra hvv; obtain ⟨w, hw, hle1⟩ := hd_fib_self v₁ hfib₁
          have hge2 := hd_fib_gt hvv w hfib₂; rw [hcoll _ (hmemS v₁ hw)] at hle1; omega
        subst hv_eq; obtain ⟨u, huv⟩ := exists_ne v₁
        have htype_sep : ∀ (w' a b : W),
            (G.corona H).edgeDist (.inr (u, w₁)) s(.inl v₁, .inr (v₁, w')) ≠
              (G.corona H).edgeDist (.inr (u, w₁)) s(.inr (v₁, a), .inr (v₁, b)) :=
          fun w' a b ↦ by
            rw [edgeDist_mk, edgeDist_mk, dist_corona_cross H hG (by simp [coronaProj, huv]),
              dist_corona_cross H hG (by simp [coronaProj, huv]),
              dist_corona_cross H hG (by simp [coronaProj, huv]),
              dist_corona_cross H hG (by simp [coronaProj, huv])]
            simp only [coronaProj, coronaInFiber]; omega
        rcases hfib₁ with ⟨z₁, h1_eq⟩ | ⟨a₁, b₁, hab₁, h1_eq⟩ <;>
          rcases hfib₂ with ⟨z₂, h2_eq⟩ | ⟨a₂, b₂, hab₂, h2_eq⟩
        · subst h1_eq h2_eq
          by_cases hz₁ : z₁ = w₀
          · subst hz₁; by_cases hz₂ : z₂ = z₁
            · subst hz₂; rfl
            · rcases Sym2.mem_iff.mp ((hzero v₁ hz₂).mpr (Sym2.mem_mk_right _ _)) with h1 | h2
              · exact nomatch h1
              · exact (hz₂ (Prod.mk.inj (Sum.inr.inj h2)).2).elim
          · rcases Sym2.mem_iff.mp ((hzero v₁ hz₁).mp (Sym2.mem_mk_right _ _)) with h1 | h2
            · exact nomatch h1
            · rw [(Prod.mk.inj (Sum.inr.inj h2)).2]
        · subst h1_eq h2_eq; exact (htype_sep z₁ a₂ b₂ (hcoll _ (hmemS u hw₁))).elim
        · subst h1_eq h2_eq; exact (htype_sep z₂ a₁ b₁ (hcoll _ (hmemS u hw₁)).symm).elim
        · subst h1_eq h2_eq
          simpa using congrArg (Sym2.map fun w : W ↦ (Sum.inr (v₁, w) : V ⊕ V × W))
            (sym2_eq_of_forall_ne_mem hab₁.ne hab₂.ne fun z hz ↦ by
              simpa [Prod.ext_iff] using hzero v₁ hz)
    exact hne (Subtype.ext he_eq)
  exact ((G.corona H).edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq hScard

private lemma connected_join_aux [Nonempty V] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : (G.join H).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
  have : Nonempty (V ⊕ W) := ⟨.inl v₀⟩; refine ⟨fun x y ↦ ?_⟩
  have hr : ∀ z : V ⊕ W, (G.join H).Reachable z (.inl v₀)
    | .inl v => (Adj.reachable (join_adj_inl_inr v w₀)).trans
        (Adj.reachable (join_adj_inr_inl w₀ v₀))
    | .inr w => Adj.reachable (join_adj_inr_inl w v₀)
  exact (hr x).trans (hr y).symm

private lemma adj_and_isDominatingSet_pair_iff {α : Type*} {G' : SimpleGraph α} (a b : α) :
    (G'.Adj a b ∧ G'.IsDominatingSet ({a, b} : Set α)) ↔
      G'.Adj a b ∧ ∀ u : α, ¬ G'.Adj a u → G'.Adj u b := by
  classical
  refine ⟨fun ⟨hadj, hdom⟩ ↦ ⟨hadj, fun u hnu ↦ ?_⟩, fun ⟨hadj, hall⟩ ↦ ⟨hadj, fun u hu ↦ ?_⟩⟩
  · by_cases hua : u = a; · exact hua ▸ hadj
    by_cases hub : u = b; · exact (hnu (hub ▸ hadj)).elim
    obtain ⟨z, hz, huz⟩ := hdom u (by simp [hua, hub])
    exact hz.elim (fun h ↦ (hnu (h ▸ huz).symm).elim) fun h ↦ h ▸ huz
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    exact if hau : G'.Adj a u then ⟨a, by simp, hau.symm⟩ else ⟨b, by simp, hall u hau⟩

/-- On nonempty finite graphs `G` and `H`,
`(G.join H).edgeMetricDim = Fintype.card V + Fintype.card W - 1` iff in at least one factor every
vertex lies in a dominating edge. -/
theorem edgeMetricDim_join_eq_card_add_card_sub_one_iff [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).edgeMetricDim = Fintype.card V + Fintype.card W - 1 ↔
      (∀ v : V, ∃ v' : V, G.Adj v v' ∧ G.IsDominatingSet ({v, v'} : Set V)) ∨
        (∀ w : W, ∃ w' : W, H.Adj w w' ∧ H.IsDominatingSet ({w, w'} : Set W)) := by
  have hconn := connected_join_aux G H
  rw [← Fintype.card_sum, edgeMetricDim_eq_card_sub_one_iff hconn]
  refine ⟨fun hzub ↦ ?_, fun hor x y _ ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := hnot
    obtain ⟨z, hxz, hyz, hsym⟩ := hzub (.inl v) (.inr w) (fun h ↦ nomatch h)
    rcases z with v' | w'
    · exact hv v' hxz ((adj_and_isDominatingSet_pair_iff v v').mpr
        ⟨hxz, fun u hnu ↦ hsym (.inl u) (Or.inr ⟨trivial, hnu⟩)⟩).2
    · exact hw w' hyz ((adj_and_isDominatingSet_pair_iff w w').mpr
        ⟨hyz, fun u hnu ↦ hsym (.inr u) (Or.inl ⟨trivial, hnu⟩)⟩).2
  · obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨w₀⟩ := ‹Nonempty W›
    have hL_wit : ∀ (x : V) (w : W),
        (∀ v : V, ∃ v' : V, G.Adj v v' ∧ G.IsDominatingSet ({v, v'} : Set V)) →
        ∃ z : V ⊕ W, (G.join H).Adj (.inl x) z ∧ (G.join H).Adj (.inr w) z ∧
          ∀ u ∈ symmDiff ((G.join H).neighborSet (.inl x)) ((G.join H).neighborSet (.inr w)),
            (G.join H).Adj u z := fun x _ hL ↦ by
      obtain ⟨v', hv'⟩ := hL x
      obtain ⟨hadj, hall⟩ := (adj_and_isDominatingSet_pair_iff x v').mp hv'
      refine ⟨.inl v', hadj, trivial, fun z hz ↦ ?_⟩
      rcases z with u | _; · simp_all [symmDiff_def]
      · trivial
    have hR_wit : ∀ (x : V) (w : W),
        (∀ w : W, ∃ w' : W, H.Adj w w' ∧ H.IsDominatingSet ({w, w'} : Set W)) →
        ∃ z : V ⊕ W, (G.join H).Adj (.inl x) z ∧ (G.join H).Adj (.inr w) z ∧
          ∀ u ∈ symmDiff ((G.join H).neighborSet (.inl x)) ((G.join H).neighborSet (.inr w)),
            (G.join H).Adj u z := fun _ w hR ↦ by
      obtain ⟨w', hw'⟩ := hR w
      obtain ⟨hadj, hall⟩ := (adj_and_isDominatingSet_pair_iff w w').mp hw'
      refine ⟨.inr w', trivial, hadj, fun z hz ↦ ?_⟩
      rcases z with _ | u; · trivial
      · simp_all [symmDiff_def]
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
    · exact ⟨.inr w₀, trivial, trivial, fun z hz ↦ by
        rcases z with _ | _; · trivial
        · simp [mem_neighborSet, symmDiff_def] at hz⟩
    · exact hor.elim (hL_wit v₁ w₂) (hR_wit v₁ w₂)
    · obtain ⟨z, hz1, hz2, hsym⟩ := hor.elim (hL_wit v₂ w₁) (hR_wit v₂ w₁)
      exact ⟨z, hz2, hz1, fun u hu ↦ hsym u (by rw [symmDiff_comm]; exact hu)⟩
    · exact ⟨.inl v₀, trivial, trivial, fun z hz ↦ by
        rcases z with _ | _; · simp [mem_neighborSet, symmDiff_def] at hz
        · trivial⟩

/-- On `pathGraph 4` and `pathGraph 4`, `((pathGraph 4).join (pathGraph 4)).edgeMetricDim ≤ 6`
and is not equal to `4 + 4 - 1 = 7`. -/
theorem edgeMetricDim_join_pathGraph_four_ne :
    (pathGraph 4).Connected ∧ ((pathGraph 4).join (pathGraph 4)).edgeMetricDim ≤ 6 ∧
      ((pathGraph 4).join (pathGraph 4)).edgeMetricDim ≠
        Fintype.card (Fin 4) + Fintype.card (Fin 4) - 1 := by
  have hne : ((pathGraph 4).join (pathGraph 4)).edgeMetricDim ≠
      Fintype.card (Fin 4) + Fintype.card (Fin 4) - 1 := fun heq ↦ by
    rw [edgeMetricDim_join_eq_card_add_card_sub_one_iff, or_self] at heq
    obtain ⟨v', hadj, hdomSet⟩ := heq 0; fin_cases v'
    · exact (pathGraph 4).loopless.irrefl 0 hadj
    · obtain ⟨z, hz, h3z⟩ := hdomSet 3 (by decide)
      rcases hz with rfl | rfl <;> revert h3z <;> decide
    · revert hadj; decide
    · revert hadj; decide
  have hupper := edgeMetricDim_le_card_sub_one_of_nonempty ((pathGraph 4).join (pathGraph 4))
  rw [Fintype.card_sum] at hupper; refine ⟨connected_pathGraph.mpr (by decide), ?_, hne⟩
  simp only [Fintype.card_fin] at hupper hne; omega

/-- Clique-join corollary on the left factor `completeGraph V` (`|V| ≥ 2`). -/
theorem edgeMetricDim_join_completeGraph_left [Fintype V] [Fintype W] [Nontrivial V] [Nonempty W]
    (H : SimpleGraph W) :
    ((completeGraph V).join H).edgeMetricDim = Fintype.card V + Fintype.card W - 1 := by
  rw [edgeMetricDim_join_eq_card_add_card_sub_one_iff]
  left; intro v; obtain ⟨v', hv'⟩ := exists_ne v
  exact ⟨v', hv'.symm, fun u hu ↦ ⟨v, by simp, fun h ↦ hu (by simp [h])⟩⟩

/-- Symmetric clique-join corollary on the right factor `completeGraph W` (`|W| ≥ 2`). -/
theorem edgeMetricDim_join_completeGraph_right [Fintype V] [Fintype W] [Nonempty V] [Nontrivial W]
    (G : SimpleGraph V) :
    (G.join (completeGraph W)).edgeMetricDim = Fintype.card V + Fintype.card W - 1 := by
  rw [(Iso.joinComm (G := G) (H := completeGraph W)).edgeMetricDim_eq,
    edgeMetricDim_join_completeGraph_left, add_comm]

end CoronaAndJoin

end Papers.arxiv_2211_09327
