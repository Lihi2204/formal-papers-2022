module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushovan Majhi, Carola Wenk, "Distance
   Measures for Geometric Graphs", arXiv:2209.12869, https://arxiv.org/abs/2209.12869. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12869.GED
public import Papers.arxiv_2209_12869.GGD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing GED and GGD (Proposition 5)

This module formalizes Proposition 5 (`prop:compare`, `main.tex:808-910`) of Sushovan Majhi and
Carola Wenk, *Distance Measures for Geometric Graphs* (`arXiv:2209.12869`,
`main.tex`):

- `matchingOfEditPath`: the inexact matching `π_P ∈ Π(G, H)` induced by an edit path `P ∈ 𝒫(G, H)`.
- `ggd_le_ged`: `GGD(G, H) ≤ GED(G, H)` for all `G, H ∈ 𝒢(ℝ^d)` (`C_V, C_E ≥ 0`).
- `ged_le_mul_ggd`: `GED(G, H) ≤ (1 + Δ C_E / C_V) GGD(G, H)` for all `G, H ∈ 𝒢(ℝ^d)` (`C_V > 0`,
  `C_E ≥ 0`), where `Δ = max (Δ(G)) (Δ(H))`.
- `ggd_le_ged_and_ged_le_mul_ggd`: combined statement of Proposition 5.
-/

public section

namespace Papers.arxiv_2209_12869

private theorem sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

/-- The inexact matching `π_P ∈ Π(G, H)` induced by an edit path `P ∈ 𝒫(G, H)`
(`main.tex:816-820`). -/
noncomputable def matchingOfEditPath {d : ℕ} {G H : GeometricGraph d}
    (P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph) : InexactMatching G H where
  toFun u := (P.vertexEnd (some u.1)).pmap Subtype.mk
    fun _ hv ↦ P.mem_vertices_of_vertexEnd_eq_some u.2 hv
  invFun v := (P.inv.vertexEnd (some v.1)).pmap Subtype.mk
    fun _ hu ↦ P.inv.mem_vertices_of_vertexEnd_eq_some v.2 hu
  map_iff u v := by
    simp only [Option.pmap_eq_some_iff]
    constructor
    · rintro ⟨w, hw_mem, hw, hsub⟩
      have hvw : w = v.1 := (congrArg Subtype.val hsub).symm
      subst hvw
      exact ⟨u.1, u.2, (P.vertexEnd_inv_iff u.2 v.2).mp hw, Subtype.ext rfl⟩
    · rintro ⟨w, hw_mem, hw, hsub⟩
      have huw : w = u.1 := (congrArg Subtype.val hsub).symm
      subst huw
      exact ⟨v.1, v.2, (P.vertexEnd_inv_iff u.2 v.2).mpr hw, Subtype.ext rfl⟩

private theorem matchingOfEditPath_mapPt {d : ℕ} {G H : GeometricGraph d}
    (P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph) {u : Point d} (hu : u ∈ G.vertices) :
    (matchingOfEditPath P).mapPt u = P.vertexEnd (some u) := by
  cases h : P.vertexEnd (some u) with
  | none =>
    cases h' : (matchingOfEditPath P).mapPt u with
    | none => rfl
    | some v =>
      rcases (matchingOfEditPath P).mapPt_eq_some_iff.mp h' with ⟨_, _, hf⟩
      simp [matchingOfEditPath, h] at hf
  | some v =>
    rw [InexactMatching.mapPt_eq_some_iff]
    refine ⟨hu, P.mem_vertices_of_vertexEnd_eq_some hu h, ?_⟩
    simp [matchingOfEditPath, h]

/-- First inequality of **Proposition 5** (`prop:compare`, `main.tex:811, 816-829`):
`GGD(G, H) ≤ GED(G, H)`. -/
theorem ggd_le_ged {d : ℕ} {C_V C_E : ℝ} (hCV : 0 ≤ C_V) (hCE : 0 ≤ C_E)
    (G H : GeometricGraph d) : ggd C_V C_E G H ≤ ged C_V C_E G H := by
  classical
  rw [ged_eq_sInf]
  obtain ⟨P₀⟩ := EditPath.nonempty G.toEmbeddedGraph H.toEmbeddedGraph
  refine le_csInf ⟨P₀.cost C_V C_E, ?_⟩ ?_
  · exact ⟨P₀, rfl⟩
  · rintro c ⟨P, rfl⟩
    let π := matchingOfEditPath P
    refine (ggd_le_cost C_V C_E π).trans ?_
    refine le_trans ?_ (editPath_cost_ge_lower_bound hCV hCE P)
    rw [InexactMatching.cost_eq_sums]
    have hV :
        ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) =
        ∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
          C_V * optDist (some u) (P.vertexEnd (some u)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [matchingOfEditPath_mapPt P hu]
      rcases Option.eq_none_or_eq_some (P.vertexEnd (some u)) with h | ⟨v, h⟩ <;> simp [h]
    have hsurv : ∀ e ∈ G.edges, ∀ f, P.edgeEnd (some e) = some f → π.mapEdge e = some f := by
      intro e he f hpe
      have hfH := P.mem_edges_of_edgeEnd_eq_some he hpe
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨a', b', ha', hb', rfl⟩ := P.edgeEnd_eq_some_endpoints he hpe
        rw [InexactMatching.mapEdge_mk_eq_some_iff]
        exact ⟨a', b',
          (matchingOfEditPath_mapPt P (G.edges_mem_vertices _ he a (by simp))).trans ha',
          (matchingOfEditPath_mapPt P (G.edges_mem_vertices _ he b (by simp))).trans hb',
          hfH, rfl⟩
    have hsurv_inv :
        ∀ f ∈ H.edges, ∀ e, P.inv.edgeEnd (some f) = some e → π.invEdge f = some e := by
      intro f hf e hpf
      have heG := P.inv.mem_edges_of_edgeEnd_eq_some hf hpf
      have hfwd := (P.edgeEnd_inv_iff heG hf).mpr hpf
      exact (π.mapEdge_eq_some_iff_invEdge heG hf).mp (hsurv e heG f hfwd)
    let D_P_G := G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isNone)
    let S_P_G := G.edges.filter (fun e ↦ (P.edgeEnd (some e)).isSome)
    let D_P_H := H.edges.filter (fun f ↦ (P.inv.edgeEnd (some f)).isNone)
    have hEG_split :
        (∑ e ∈ G.edges,
          match π.mapEdge e with
          | some f => C_E * |edgeLen e - edgeLen f|
          | none => C_E * edgeLen e) ≤
        (∑ e ∈ S_P_G, C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))|) +
        (∑ e ∈ D_P_G, C_E * edgeLen e) +
        (∑ e ∈ D_P_G, match π.mapEdge e with | some f => C_E * edgeLen f | none => 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not G.edges (fun e ↦ (P.edgeEnd (some e)).isSome)]
      have hD : G.edges.filter (fun e ↦ ¬(P.edgeEnd (some e)).isSome = true) = D_P_G := by
        ext e; simp [D_P_G]
      rw [hD, add_assoc]
      refine add_le_add ?_ ?_
      · refine le_of_eq (Finset.sum_congr rfl fun e he ↦ ?_)
        rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2 with ⟨f, hf⟩
        rw [hf, hsurv e (Finset.mem_filter.mp he).1 f hf, optEdgeLen_some]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        cases π.mapEdge e with
        | none => simp
        | some f =>
          have htri : |edgeLen e - edgeLen f| ≤ edgeLen e + edgeLen f := by
            have := abs_sub (edgeLen e) (edgeLen f)
            rwa [abs_of_nonneg (edgeLen_nonneg e), abs_of_nonneg (edgeLen_nonneg f)] at this
          nlinarith
    let extraG := D_P_G.filter (fun e ↦ (π.mapEdge e).isSome)
    let fMap : Sym2 (Point d) → Sym2 (Point d) := fun e ↦ (π.mapEdge e).getD s(0, 0)
    have hsub_extra : extraG.image fMap ⊆ D_P_H.filter (fun f ↦ (π.invEdge f).isSome) := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
      have heDP := (Finset.mem_filter.mp he).1
      have heG := (Finset.mem_filter.mp heDP).1
      have heNone : P.edgeEnd (some e) = none :=
        Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp heDP).2
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2 with ⟨f', hf'⟩
      have hfMap : fMap e = f' := by simp [fMap, hf']
      have hf'H := π.mem_edges_of_mapEdge_eq_some hf'
      have hinv_π : π.invEdge f' = some e := (π.mapEdge_eq_some_iff_invEdge heG hf'H).mp hf'
      have hf'None : P.inv.edgeEnd (some f') = none := by
        cases hpf : P.inv.edgeEnd (some f') with
        | none => rfl
        | some e' =>
          exfalso
          have hinv' := hsurv_inv f' hf'H e' hpf
          rw [hinv_π] at hinv'
          have hee' : e = e' := Option.some.inj hinv'
          have hfwd := (P.edgeEnd_inv_iff (hee' ▸ heG) hf'H).mpr hpf
          rw [← hee', heNone] at hfwd
          exact absurd hfwd (by simp)
      rw [hfMap]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hf'H, by simp [hf'None]⟩, by simp [hinv_π]⟩
    have hinj_extra : Set.InjOn fMap extraG := by
      intro e₁ he₁ e₂ he₂ heq
      have he₁G := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).1
      have he₂G := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).1
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₁).2 with ⟨f₁, hf₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he₂).2 with ⟨f₂, hf₂⟩
      have h1 : fMap e₁ = f₁ := by simp [fMap, hf₁]
      have h2 : fMap e₂ = f₂ := by simp [fMap, hf₂]
      rw [h1, h2] at heq
      exact π.mapEdge_injective he₁G he₂G hf₁ (heq ▸ hf₂)
    have hextra_le :
        (∑ e ∈ D_P_G, match π.mapEdge e with | some f => C_E * edgeLen f | none => 0) ≤
        ∑ f ∈ D_P_H.filter (fun f ↦ (π.invEdge f).isSome), C_E * edgeLen f := by
      rw [← Finset.sum_filter_add_sum_filter_not D_P_G (fun e ↦ (π.mapEdge e).isSome)]
      have hzero : ∑ e ∈ D_P_G with ¬(π.mapEdge e).isSome = true,
          (match π.mapEdge e with | some f => C_E * edgeLen f | none => 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hnone :=
            Option.not_isSome_iff_eq_none.mp (by simpa using (Finset.mem_filter.mp he).2)
          simp [hnone]
      rw [hzero, add_zero]
      have hrew : (∑ e ∈ extraG, match π.mapEdge e with | some f => C_E * edgeLen f | none => 0) =
          ∑ f ∈ extraG.image fMap, C_E * edgeLen f := by
        rw [Finset.sum_image hinj_extra]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2 with ⟨f', hf'⟩
        have hfMap : fMap e = f' := by simp [fMap, hf']
        rw [hfMap, hf']
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_extra fun f _ _ ↦
        mul_nonneg hCE (edgeLen_nonneg f)
    have hH_unmatched :
        (∑ f ∈ H.edges, match π.invEdge f with | some _ => 0 | none => C_E * edgeLen f) =
        ∑ f ∈ D_P_H.filter (fun f ↦ ¬(π.invEdge f).isSome = true), C_E * edgeLen f := by
      rw [← Finset.sum_filter_add_sum_filter_not H.edges (fun f ↦ (π.invEdge f).isSome)]
      have hzero : ∑ f ∈ H.edges with (π.invEdge f).isSome = true,
          (match π.invEdge f with | some _ => (0 : ℝ) | none => C_E * edgeLen f) = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by
          rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf).2 with ⟨e, he⟩
          simp [he]
      rw [hzero, zero_add]
      have hset : H.edges.filter (fun f ↦ ¬(π.invEdge f).isSome = true) =
          D_P_H.filter (fun f ↦ ¬(π.invEdge f).isSome = true) := by
        ext f
        simp only [Finset.mem_filter, D_P_H]
        constructor
        · rintro ⟨hf, hnone⟩
          have hpf : P.inv.edgeEnd (some f) = none := by
            cases hi : P.inv.edgeEnd (some f) with
            | none => rfl
            | some e =>
              have := hsurv_inv f hf e hi
              exact absurd (by simp [this]) hnone
          exact ⟨⟨hf, by simp [hpf]⟩, hnone⟩
        · rintro ⟨⟨hf, _⟩, hnone⟩
          exact ⟨hf, hnone⟩
      rw [hset]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hnone := Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hf).2
      simp [hnone]
    have hD_P_H_part :
        (∑ f ∈ D_P_H.filter (fun f ↦ (π.invEdge f).isSome), C_E * edgeLen f) +
        (∑ f ∈ D_P_H.filter (fun f ↦ ¬(π.invEdge f).isSome = true), C_E * edgeLen f) =
        ∑ f ∈ D_P_H, C_E * edgeLen f :=
      Finset.sum_filter_add_sum_filter_not D_P_H
        (fun f ↦ (π.invEdge f).isSome) (fun f ↦ C_E * edgeLen f)
    have hgoal_rew :
        (∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u)) +
        (∑ e ∈ G.edges,
          match π.mapEdge e with
          | some f => C_E * |edgeLen e - edgeLen f|
          | none => C_E * edgeLen e) +
        (∑ f ∈ H.edges,
          match π.invEdge f with
          | some _ => (0 : ℝ)
          | none => C_E * edgeLen f) ≤
        (∑ u ∈ G.vertices.filter (fun u ↦ (P.vertexEnd (some u)).isSome),
          C_V * optDist (some u) (P.vertexEnd (some u))) +
        (∑ e ∈ S_P_G, C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))|) +
        (∑ e ∈ D_P_G, C_E * edgeLen e) +
        (∑ f ∈ D_P_H, C_E * edgeLen f) := by
      have hG_eq :
          (∑ e ∈ G.edges,
            match π.mapEdge e with
            | some f => C_E * |edgeLen e - edgeLen f|
            | none => C_E * edgeLen e) ≤
          (∑ e ∈ S_P_G, C_E * |edgeLen e - optEdgeLen (P.edgeEnd (some e))|) +
          (∑ e ∈ D_P_G, C_E * edgeLen e) +
          (∑ e ∈ D_P_G, match π.mapEdge e with | some f => C_E * edgeLen f | none => 0) :=
        le_trans (le_of_eq (Finset.sum_congr rfl fun e _ ↦ by cases π.mapEdge e <;> rfl)) hEG_split
      have hH_eq :
          (∑ f ∈ H.edges,
            match π.invEdge f with
            | some _ => (0 : ℝ)
            | none => C_E * edgeLen f) =
          ∑ f ∈ D_P_H.filter (fun f ↦ ¬(π.invEdge f).isSome = true), C_E * edgeLen f :=
        (Finset.sum_congr rfl fun f _ ↦ by cases π.invEdge f <;> rfl).trans hH_unmatched
      linarith
    exact le_trans (le_of_eq (by
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
      · exact Finset.sum_congr rfl fun e _ ↦ by cases π.mapEdge e <;> rfl
      · exact Finset.sum_congr rfl fun f _ ↦ by cases π.invEdge f <;> rfl)) hgoal_rew

/-- Helper: in `ℝ^d` with `0 < d`, given any finite forbidden set `F`, any nodup list `xs`, and
`δ > 0`, there exists a map `w : Point d → Point d` placing each `u ∈ xs` at a distinct fresh
point outside `F` within distance `< δ` of `u`. -/
private theorem exists_fresh_points {d : ℕ} (hd : 0 < d) (F : Finset (Point d))
    (xs : List (Point d)) (hnd : xs.Nodup) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Point d → Point d,
      (∀ u ∈ xs, w u ∉ F) ∧
      (∀ u ∈ xs, dist u (w u) < δ) ∧
      Set.InjOn w {u | u ∈ xs} := by
  classical
  induction xs generalizing F with
  | nil => exact ⟨id, by simp, by simp, by simp⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    let e0 : Point d := EuclideanSpace.single ⟨0, hd⟩ 1
    have he0_norm : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0]
    let g : ℝ → Point d := fun t ↦ u + t • e0
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ h
      have h1 : (t₁ - t₂) • e0 = 0 := by
        have : t₁ • e0 = t₂ • e0 := add_left_cancel h
        rw [sub_smul, this, sub_self]
      have := congrArg (fun p : Point d ↦ ‖p‖) h1
      rw [norm_smul, he0_norm, norm_zero, mul_one, Real.norm_eq_abs, abs_eq_zero] at this
      linarith
    have hinf : (g '' Set.Ioo 0 δ).Infinite := (Set.Ioo_infinite hδ).image hg_inj.injOn
    obtain ⟨w₀, ⟨t, ⟨ht0, htδ⟩, rfl⟩, hw₀F⟩ := hinf.exists_notMem_finset F
    have hdist_w₀ : dist u (g t) < δ := by
      rw [dist_eq_norm, show u - g t = -(t • e0) by simp [g], norm_neg, norm_smul, he0_norm,
        mul_one, Real.norm_eq_abs, abs_of_pos ht0]
      exact htδ
    obtain ⟨w_rest, hwF, hwD, hwInj⟩ := ih (insert (g t) F) hnd.2
    refine ⟨fun x ↦ if x = u then g t else w_rest x, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [hw₀F]
      · have hxu : x ≠ u := fun h' ↦ hnd.1 (h' ▸ hx')
        simp only [hxu, ↓reduceIte]
        exact fun hmem ↦ hwF x hx' (Finset.mem_insert_of_mem hmem)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [hdist_w₀]
      · have hxu : x ≠ u := fun h' ↦ hnd.1 (h' ▸ hx')
        simp only [hxu, ↓reduceIte]
        exact hwD x hx'
    · intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq, List.mem_cons] at hx hy
      rcases hx with hxu | hx' <;> rcases hy with hyu | hy'
      · exact hxu.trans hyu.symm
      · have hne : y ≠ u := fun h' ↦ hnd.1 (h' ▸ hy')
        simp only [hxu, ↓reduceIte, hne] at hxy
        exact absurd (hxy ▸ Finset.mem_insert_self (g t) F) (hwF y hy')
      · have hne : x ≠ u := fun h' ↦ hnd.1 (h' ▸ hx')
        simp only [hyu, ↓reduceIte, hne] at hxy
        exact absurd (hxy.symm ▸ Finset.mem_insert_self (g t) F) (hwF x hx')
      · have hnx : x ≠ u := fun h' ↦ hnd.1 (h' ▸ hx')
        have hny : y ≠ u := fun h' ↦ hnd.1 (h' ▸ hy')
        simp only [hnx, hny, ↓reduceIte] at hxy
        exact hwInj hx' hy' hxy

/-- Delete a nodup list of edges from an embedded graph, with exact cost `∑ C_E |e|`. -/
private theorem exists_delEdges_path {d : ℕ} (C_V C_E : ℝ) (G : EmbeddedGraph d)
    (es : List (Sym2 (Point d))) (hnd : es.Nodup) (hsub : ∀ e ∈ es, e ∈ G.edges) :
    ∃ (G' : EmbeddedGraph d) (P : EditPath G G'),
      G'.vertices = G.vertices ∧
      G'.edges = G.edges \ es.toFinset ∧
      P.cost C_V C_E = ∑ e ∈ es.toFinset, C_E * edgeLen e := by
  classical
  induction es generalizing G with
  | nil =>
    exact ⟨G, EditPath.nil G, rfl, by simp, by simp⟩
  | cons e rest ih =>
    rw [List.nodup_cons] at hnd
    have heG : e ∈ G.edges := hsub e (List.mem_cons_self ..)
    have hleg : (EditOp.delEdge e).IsLegal G := (EditOp.isLegal_delEdge_iff e G).mpr heG
    let G1 := (EditOp.delEdge e).apply G hleg
    have hG1v : G1.vertices = G.vertices := EditOp.vertices_apply_delEdge hleg
    have hG1e : G1.edges = G.edges.erase e := by
      ext x; exact (EditOp.mem_edges_apply_delEdge hleg).trans Finset.mem_erase.symm
    have hsub' : ∀ e' ∈ rest, e' ∈ G1.edges := fun e' he' ↦ by
      rw [hG1e]
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnd.1 (hEq ▸ he'), hsub e' (List.mem_cons_of_mem e he')⟩
    obtain ⟨G', P', hV', hE', hcost'⟩ := ih G1 hnd.2 hsub'
    refine ⟨G', EditPath.cons (.delEdge e) hleg P', hV'.trans hG1v, ?_, ?_⟩
    · rw [hE', hG1e]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
      tauto
    · rw [EditPath.cost_cons, EditOp.cost_delEdge, hcost', List.toFinset_cons,
        Finset.sum_insert (by simpa using hnd.1)]

/-- Delete a nodup list of isolated vertices from an embedded graph, at zero cost. -/
private theorem exists_delIsoVertices_path {d : ℕ} (C_V C_E : ℝ) (G : EmbeddedGraph d)
    (vs : List (Point d)) (hnd : vs.Nodup)
    (hsub : ∀ u ∈ vs, u ∈ G.vertices ∧ ∀ e ∈ G.edges, u ∉ e) :
    ∃ (G' : EmbeddedGraph d) (P : EditPath G G'),
      G'.vertices = G.vertices \ vs.toFinset ∧
      G'.edges = G.edges ∧
      P.cost C_V C_E = 0 := by
  classical
  induction vs generalizing G with
  | nil => exact ⟨G, EditPath.nil G, by simp, rfl, EditPath.cost_nil C_V C_E G⟩
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have hu := hsub u (List.mem_cons_self ..)
    have hleg : (EditOp.delVertex u).IsLegal G := (EditOp.isLegal_delVertex_iff u G).mpr hu
    let G1 := (EditOp.delVertex u).apply G hleg
    have hG1v : G1.vertices = G.vertices.erase u := by
      ext x; exact (EditOp.mem_vertices_apply_delVertex hleg).trans Finset.mem_erase.symm
    have hG1e : G1.edges = G.edges := EditOp.edges_apply_delVertex hleg
    have hsub' : ∀ u' ∈ rest, u' ∈ G1.vertices ∧ ∀ e ∈ G1.edges, u' ∉ e := fun u' hu' ↦ by
      have h' := hsub u' (List.mem_cons_of_mem u hu')
      rw [hG1v, hG1e]
      exact ⟨Finset.mem_erase.mpr ⟨fun hEq ↦ hnd.1 (hEq ▸ hu'), h'.1⟩, h'.2⟩
    obtain ⟨G', P', hV', hE', hcost'⟩ := ih G1 hnd.2 hsub'
    refine ⟨G', EditPath.cons (.delVertex u) hleg P', ?_, hE'.trans hG1e, ?_⟩
    · rw [hV', hG1v]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
      tauto
    · simp [hcost']

/-- Translate a disjoint list of vertices `(u, f u)` one by one, where all targets `f u` lie
outside `G.vertices` and are pairwise distinct. Preserves max degree and bounds total cost by
`∑ (C_V + Δ C_E) * dist u (f u)`. -/
private theorem exists_translate_list_path {d : ℕ} {C_V C_E : ℝ} (hCE : 0 ≤ C_E) (Δ : ℕ)
    (G : EmbeddedGraph d) (hdeg : ∀ v ∈ G.vertices, G.degree v ≤ Δ)
    (xs : List (Point d)) (f : Point d → Point d)
    (hnd : xs.Nodup) (hsub : ∀ u ∈ xs, u ∈ G.vertices)
    (hdisj : ∀ u ∈ xs, f u ∉ G.vertices) (hinj : Set.InjOn f {u | u ∈ xs}) :
    let g : Point d → Point d := fun x ↦ by classical exact if x ∈ xs then f x else x
    ∃ (G' : EmbeddedGraph d) (P : EditPath G G'),
      G'.vertices = G.vertices.image g ∧
      G'.edges = G.edges.image (Sym2.map g) ∧
      (∀ v ∈ G'.vertices, G'.degree v ≤ Δ) ∧
      P.cost C_V C_E ≤ ∑ u ∈ xs.toFinset, (C_V + (Δ : ℝ) * C_E) * dist u (f u) := by
  classical
  induction xs generalizing G with
  | nil =>
    refine ⟨G, EditPath.nil G, by simp, ?_, hdeg, by simp⟩
    ext e; simp [Sym2.map_id']
  | cons u rest ih =>
    rw [List.nodup_cons] at hnd
    have huG : u ∈ G.vertices := hsub u (List.mem_cons_self ..)
    have hfuG : f u ∉ G.vertices := hdisj u (List.mem_cons_self ..)
    have hleg : (EditOp.translate u (f u)).IsLegal G :=
      (EditOp.isLegal_translate_iff u (f u) G).mpr ⟨huG, Or.inl hfuG⟩
    let G1 := (EditOp.translate u (f u)).apply G hleg
    have hG1v : G1.vertices = G.vertices.image (replacePt u (f u)) := by
      ext x; exact (EditOp.mem_vertices_apply_translate hleg).trans Finset.mem_image.symm
    have hG1e : G1.edges = G.edges.image (replaceInEdge u (f u)) := by
      ext e; exact (EditOp.mem_edges_apply_translate hleg).trans Finset.mem_image.symm
    have hdeg1 : ∀ v ∈ G1.vertices, G1.degree v ≤ Δ := by
      intro v hv
      rw [hG1v] at hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hcard : G1.degree (replacePt u (f u) x) = G.degree x := by
        simp only [EmbeddedGraph.degree_eq_card]
        have hinc : G1.incidentEdges (replacePt u (f u) x) =
            (G.incidentEdges x).image (replaceInEdge u (f u)) := by
          ext e'
          simp only [EmbeddedGraph.mem_incidentEdges, hG1e, Finset.mem_image]
          constructor
          · rintro ⟨⟨e, he, rfl⟩, hmem⟩
            refine ⟨e, ⟨he, ?_⟩, rfl⟩
            induction e using Sym2.ind with
            | _ a b =>
              simp only [replaceInEdge_mk, Sym2.mem_iff] at hmem ⊢
              have hinjR : Set.InjOn (replacePt u (f u)) G.vertices := replacePt_injOn (Or.inl hfuG)
              have haG := G.edges_mem_vertices _ he a (by simp)
              have hbG := G.edges_mem_vertices _ he b (by simp)
              rcases hmem with hmem | hmem
              · exact Or.inl (hinjR hx haG hmem)
              · exact Or.inr (hinjR hx hbG hmem)
          · rintro ⟨e, ⟨he, hxe⟩, rfl⟩
            refine ⟨⟨e, he, rfl⟩, ?_⟩
            induction e using Sym2.ind with
            | _ a b =>
              rw [replaceInEdge_mk]
              rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> simp
        rw [hinc, Finset.card_image_of_injOn]
        intro e₁ he₁ e₂ he₂ heq
        have h1 : f u ∉ e₁ ∨ f u = u :=
          Or.inl fun h' ↦ hfuG (G.edges_mem_vertices e₁ (EmbeddedGraph.mem_incidentEdges.mp he₁).1
            (f u) h')
        have h2 : f u ∉ e₂ ∨ f u = u :=
          Or.inl fun h' ↦ hfuG (G.edges_mem_vertices e₂ (EmbeddedGraph.mem_incidentEdges.mp he₂).1
            (f u) h')
        calc e₁ = replaceInEdge (f u) u (replaceInEdge u (f u) e₁) := (replaceInEdge_inv h1).symm
          _ = replaceInEdge (f u) u (replaceInEdge u (f u) e₂) :=
            congrArg (replaceInEdge (f u) u) heq
          _ = e₂ := replaceInEdge_inv h2
      rw [hcard]
      exact hdeg x hx
    have hcost1 : (EditOp.translate u (f u)).cost C_V C_E G ≤
        (C_V + (Δ : ℝ) * C_E) * dist u (f u) := by
      rw [EditOp.cost_translate]
      have hsum :
          ∑ e ∈ G.incidentEdges u, C_E * |edgeLen e - edgeLen (replaceInEdge u (f u) e)| ≤
          (G.degree u : ℝ) * (C_E * dist u (f u)) := by
        calc ∑ e ∈ G.incidentEdges u, C_E * |edgeLen e - edgeLen (replaceInEdge u (f u) e)|
            ≤ ∑ _e ∈ G.incidentEdges u, C_E * dist u (f u) :=
              Finset.sum_le_sum fun e _ ↦
                mul_le_mul_of_nonneg_left (abs_edgeLen_sub_replaceInEdge_le u (f u) e) hCE
          _ = (G.degree u : ℝ) * (C_E * dist u (f u)) := by
              rw [Finset.sum_const, nsmul_eq_mul, EmbeddedGraph.degree_eq_card]
      have hdeg_le : (G.degree u : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hdeg u huG)
      have hmul := mul_le_mul_of_nonneg_right hdeg_le
        (mul_nonneg hCE (dist_nonneg (x := u) (y := f u)))
      linarith
    have hsub' : ∀ x ∈ rest, x ∈ G1.vertices := fun x hx ↦ by
      rw [hG1v]
      have hxu : x ≠ u := fun h' ↦ hnd.1 (h' ▸ hx)
      exact Finset.mem_image.mpr ⟨x, hsub x (List.mem_cons_of_mem u hx), replacePt_of_ne hxu⟩
    have hdisj' : ∀ x ∈ rest, f x ∉ G1.vertices := fun x hx hmem ↦ by
      rw [hG1v] at hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyfx⟩
      by_cases hyu : y = u
      · rw [hyu, replacePt_self] at hyfx
        have hxu : u = x := hinj (List.mem_cons_self ..) (List.mem_cons_of_mem u hx) hyfx
        exact hnd.1 (hxu ▸ hx)
      · rw [replacePt_of_ne hyu] at hyfx
        exact hdisj x (List.mem_cons_of_mem u hx) (hyfx ▸ hy)
    have hinj' : Set.InjOn f {x | x ∈ rest} :=
      hinj.mono fun x hx ↦ List.mem_cons_of_mem u hx
    obtain ⟨G', P', hV', hE', hdeg', hcost'⟩ := ih G1 hdeg1 hnd.2 hsub' hdisj' hinj'
    let g : Point d → Point d := fun x ↦ if x ∈ u :: rest then f x else x
    let g_rest : Point d → Point d := fun x ↦ if x ∈ rest then f x else x
    have hcomp_pt : ∀ x ∈ G.vertices, g_rest (replacePt u (f u) x) = g x := by
      intro x hx
      by_cases hxu : x = u
      · rw [hxu, replacePt_self]
        have hfu_not : f u ∉ rest := fun hmem ↦ hfuG (hsub (f u) (List.mem_cons_of_mem u hmem))
        simp [g_rest, g, hfu_not]
      · rw [replacePt_of_ne hxu]
        simp [g_rest, g, hxu]
    refine ⟨G', EditPath.cons (.translate u (f u)) hleg P', ?_, ?_, hdeg', ?_⟩
    · rw [hV', hG1v, Finset.image_image]
      exact Finset.image_congr fun x hx ↦ hcomp_pt x hx
    · rw [hE', hG1e, Finset.image_image]
      refine Finset.image_congr fun e he ↦ ?_
      change Sym2.map g_rest (replaceInEdge u (f u) e) = Sym2.map g e
      induction e using Sym2.ind with
      | _ a b =>
        rw [replaceInEdge_mk, sym2_map_mk, sym2_map_mk,
          hcomp_pt a (G.edges_mem_vertices _ he a (by simp)),
          hcomp_pt b (G.edges_mem_vertices _ he b (by simp))]
    · rw [EditPath.cost_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
      linarith

/-- Second inequality of **Proposition 5** (`prop:compare`, `main.tex:811, 831-910`):
`GED(G, H) ≤ (1 + Δ C_E / C_V) GGD(G, H)`, where `Δ = max (Δ(G)) (Δ(H))`. -/
theorem ged_le_mul_ggd {d : ℕ} {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : 0 ≤ C_E)
    (G H : GeometricGraph d) :
    ged C_V C_E G H ≤
      (1 + (max G.maxDegree H.maxDegree : ℝ) * (C_E / C_V)) * ggd C_V C_E G H := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have hEG : G.edges = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he
      induction e using Sym2.ind with
      | _ a b =>
        have : a = b := Subsingleton.elim a b
        exact G.loopless _ he (by simp [this])
    have hEH : H.edges = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]
      intro he
      induction e using Sym2.ind with
      | _ a b =>
        have : a = b := Subsingleton.elim a b
        exact H.loopless _ he (by simp [this])
    obtain ⟨G0, PG, hVG, hEG0, hcostG⟩ := exists_delIsoVertices_path C_V C_E G.toEmbeddedGraph
      G.vertices.toList (Finset.nodup_toList _) (fun u hu ↦ ⟨(Finset.mem_toList).mp hu, by
        simp [hEG]⟩)
    obtain ⟨H0, PH, hVH, hEH0, hcostH⟩ := exists_delIsoVertices_path C_V C_E H.toEmbeddedGraph
      H.vertices.toList (Finset.nodup_toList _) (fun u hu ↦ ⟨(Finset.mem_toList).mp hu, by
        simp [hEH]⟩)
    have hGH0 : G0 = H0 := by
      ext x
      · rw [hVG, hVH]; simp
      · rw [hEG0, hEH0, hEG, hEH]
    let P : EditPath G.toEmbeddedGraph H.toEmbeddedGraph := (PG.cast hGH0).append PH.inv
    have hP0 : P.cost C_V C_E = 0 := by simp [P, hcostG, hcostH]
    have hged0 : ged C_V C_E G H ≤ 0 := (ged_le_cost hCV.le hCE P).trans hP0.le
    have hrhs : 0 ≤ (1 + (max G.maxDegree H.maxDegree : ℝ) * (C_E / C_V)) * ggd C_V C_E G H :=
      mul_nonneg (by positivity) (ggd_nonneg hCV.le hCE G H)
    linarith
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨π, hπ⟩ := exists_matching_cost_eq_ggd C_V C_E G H
  rw [← hπ]
  let Δ : ℕ := max G.maxDegree H.maxDegree
  have hΔ_cast : (Δ : ℝ) = max (G.maxDegree : ℝ) (H.maxDegree : ℝ) := Nat.cast_max _ _
  rw [← hΔ_cast]
  apply le_of_forall_pos_le_add
  intro ε hε
  let A_V := G.vertices.filter (fun u ↦ (π.mapPt u).isSome)
  let D_V := G.vertices.filter (fun u ↦ (π.mapPt u).isNone)
  let D_E := G.edges.filter (fun e ↦ (π.mapEdge e).isNone)
  let B_V := H.vertices.filter (fun v ↦ (π.invPt v).isSome)
  let I_V := H.vertices.filter (fun v ↦ (π.invPt v).isNone)
  let I_E := H.edges.filter (fun f ↦ (π.invEdge f).isNone)
  obtain ⟨G1, P_DE, hG1v, hG1e, hcost_DE⟩ := exists_delEdges_path C_V C_E G.toEmbeddedGraph
    D_E.toList (Finset.nodup_toList _)
    (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp he)).1)
  have hG1e' : G1.edges = G.edges.filter (fun e ↦ (π.mapEdge e).isSome) := by
    rw [hG1e, Finset.toList_toFinset]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter, D_E, Option.isNone_iff_eq_none,
      Option.isSome_iff_ne_none]
    tauto
  have hDV_iso : ∀ u ∈ D_V.toList, u ∈ G1.vertices ∧ ∀ e ∈ G1.edges, u ∉ e := by
    intro u hu
    have hu' := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    refine ⟨hG1v.symm ▸ hu'.1, fun e he hue ↦ ?_⟩
    rw [hG1e'] at he
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2 with ⟨f, hf⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases π.mapEdge_mk_eq_some_iff.mp hf with ⟨a', b', ha', hb', _, _⟩
      have hunone : π.mapPt u = none := Option.isNone_iff_eq_none.mp hu'.2
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · rw [hunone] at ha'; exact absurd ha' (by simp)
      · rw [hunone] at hb'; exact absurd hb' (by simp)
  obtain ⟨G_sub, P_DV, hGsub_v, hGsub_e, hcost_DV⟩ := exists_delIsoVertices_path C_V C_E G1
    D_V.toList (Finset.nodup_toList _) hDV_iso
  have hGsub_v' : G_sub.vertices = A_V := by
    rw [hGsub_v, hG1v, Finset.toList_toFinset]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_filter, A_V, D_V, Option.isNone_iff_eq_none,
      Option.isSome_iff_ne_none]
    tauto
  have hGsub_e' : G_sub.edges = G.edges.filter (fun e ↦ (π.mapEdge e).isSome) :=
    hGsub_e.trans hG1e'
  obtain ⟨H1, P_IE_rev, hH1v, hH1e, hcost_IE⟩ := exists_delEdges_path C_V C_E H.toEmbeddedGraph
    I_E.toList (Finset.nodup_toList _)
    (fun f hf ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hf)).1)
  have hH1e' : H1.edges = H.edges.filter (fun f ↦ (π.invEdge f).isSome) := by
    rw [hH1e, Finset.toList_toFinset]
    ext f
    simp only [Finset.mem_sdiff, Finset.mem_filter, I_E, Option.isNone_iff_eq_none,
      Option.isSome_iff_ne_none]
    tauto
  have hIV_iso : ∀ v ∈ I_V.toList, v ∈ H1.vertices ∧ ∀ f ∈ H1.edges, v ∉ f := by
    intro v hv
    have hv' := Finset.mem_filter.mp (Finset.mem_toList.mp hv)
    refine ⟨hH1v.symm ▸ hv'.1, fun f hf hvf ↦ ?_⟩
    rw [hH1e'] at hf
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hf).2 with ⟨e, he⟩
    induction f using Sym2.ind with
    | _ a b =>
      have he' : π.symm.mapEdge s(a, b) = some e := by rwa [InexactMatching.mapEdge_symm]
      rcases π.symm.mapEdge_mk_eq_some_iff.mp he' with ⟨a', b', ha', hb', _, _⟩
      have hvnone : π.invPt v = none := Option.isNone_iff_eq_none.mp hv'.2
      rcases Sym2.mem_iff.mp hvf with rfl | rfl
      · rw [InexactMatching.mapPt_symm, hvnone] at ha'; exact absurd ha' (by simp)
      · rw [InexactMatching.mapPt_symm, hvnone] at hb'; exact absurd hb' (by simp)
  obtain ⟨H_sub, P_IV_rev, hHsub_v, hHsub_e, hcost_IV⟩ := exists_delIsoVertices_path C_V C_E H1
    I_V.toList (Finset.nodup_toList _) hIV_iso
  have hHsub_v' : H_sub.vertices = B_V := by
    rw [hHsub_v, hH1v, Finset.toList_toFinset]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_filter, B_V, I_V, Option.isNone_iff_eq_none,
      Option.isSome_iff_ne_none]
    tauto
  have hHsub_e' : H_sub.edges = H.edges.filter (fun f ↦ (π.invEdge f).isSome) :=
    hHsub_e.trans hH1e'
  let denom : ℝ := 2 * ((A_V.card : ℝ) + 1) * (C_V + (Δ : ℝ) * C_E + 1)
  have hdenom : 0 < denom := by positivity
  let δ : ℝ := ε / denom
  have hδ : 0 < δ := div_pos hε hdenom
  obtain ⟨w, hwF, hwDist, hwInj⟩ := exists_fresh_points hd (A_V ∪ B_V) A_V.toList
    (Finset.nodup_toList _) hδ
  have hdeg_Gsub : ∀ u ∈ G_sub.vertices, G_sub.degree u ≤ Δ := by
    intro u hu
    rw [hGsub_v'] at hu
    have huG := (Finset.mem_filter.mp hu).1
    have hsubE : G_sub.incidentEdges u ⊆ G.toEmbeddedGraph.incidentEdges u := by
      intro e he
      simp only [EmbeddedGraph.mem_incidentEdges, hGsub_e', Finset.mem_filter] at he ⊢
      exact ⟨he.1.1, he.2⟩
    rw [EmbeddedGraph.degree_eq_card]
    calc (G_sub.incidentEdges u).card ≤ (G.toEmbeddedGraph.incidentEdges u).card :=
          Finset.card_le_card hsubE
      _ = G.degree u := (EmbeddedGraph.degree_eq_card G.toEmbeddedGraph u).symm
      _ ≤ Δ := (G.degree_le_maxDegree huG).trans (le_max_left _ _)
  obtain ⟨W_sub, P_T1, hWv, hWe, hdeg_W, hcost_T1⟩ := exists_translate_list_path (C_V := C_V) hCE Δ
    G_sub hdeg_Gsub A_V.toList w (Finset.nodup_toList _)
    (fun u hu ↦ hGsub_v'.symm ▸ Finset.mem_toList.mp hu)
    (fun u hu hmem ↦ hwF u hu (Finset.mem_union_left _ (hGsub_v' ▸ hmem)))
    hwInj
  have hWv' : W_sub.vertices = A_V.image w := by
    rw [hWv, hGsub_v']
    refine Finset.image_congr fun u hu ↦ ?_
    simp [Finset.mem_toList.mpr hu]
  have hWe' : W_sub.edges = G_sub.edges.image (Sym2.map w) := by
    rw [hWe]
    refine Finset.image_congr fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ A_V := hGsub_v' ▸ G_sub.edges_mem_vertices _ he a (by simp)
      have hb : b ∈ A_V := hGsub_v' ▸ G_sub.edges_mem_vertices _ he b (by simp)
      rw [sym2_map_mk, sym2_map_mk]
      simp [Finset.mem_toList.mpr ha, Finset.mem_toList.mpr hb]
  let dest : Point d → Point d := fun x ↦
    if hx : ∃ u ∈ A_V, w u = x then (π.mapPt hx.choose).getD 0 else x
  have hdest_w : ∀ u ∈ A_V, π.mapPt u = some (dest (w u)) := by
    intro u hu
    have hex : ∃ u' ∈ A_V, w u' = w u := ⟨u, hu, rfl⟩
    have hu' : hex.choose = u := hwInj (Finset.mem_toList.mpr hex.choose_spec.1)
      (Finset.mem_toList.mpr hu) hex.choose_spec.2
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2 with ⟨v, hv⟩
    simp only [dest, hex, ↓reduceDIte, hu', hv, Option.getD_some]
  have hWlist_nd : (A_V.toList.map w).Nodup :=
    (Finset.nodup_toList A_V).map_on fun x hx y hy hxy ↦ hwInj hx hy hxy
  have hW_sub : ∀ x ∈ A_V.toList.map w, x ∈ W_sub.vertices := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    rw [hWv']
    exact Finset.mem_image_of_mem w (Finset.mem_toList.mp hu)
  have hW_disj : ∀ x ∈ A_V.toList.map w, dest x ∉ W_sub.vertices := fun x hx hmem ↦ by
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have huA := Finset.mem_toList.mp hu
    have hmap := hdest_w u huA
    have hvB : dest (w u) ∈ B_V := by
      have hvH := π.mem_vertices_of_mapPt_eq_some hmap
      have hinv := π.mapPt_eq_some_iff_invPt.mp hmap
      exact Finset.mem_filter.mpr ⟨hvH, by simp [hinv]⟩
    rw [hWv'] at hmem
    rcases Finset.mem_image.mp hmem with ⟨u', hu', hwu'⟩
    exact hwF u' (Finset.mem_toList.mpr hu') (Finset.mem_union_right _ (hwu' ▸ hvB))
  have hW_inj : Set.InjOn dest {x | x ∈ A_V.toList.map w} := by
    intro x₁ hx₁ x₂ hx₂ heq
    rcases List.mem_map.mp hx₁ with ⟨u₁, hu₁, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨u₂, hu₂, rfl⟩
    have h1 := hdest_w u₁ (Finset.mem_toList.mp hu₁)
    have h2 := hdest_w u₂ (Finset.mem_toList.mp hu₂)
    have hu12 := π.mapPt_injective h1 (heq ▸ h2)
    rw [hu12]
  obtain ⟨H_sub', P_T2, hH'v, hH'e, _, hcost_T2⟩ := exists_translate_list_path (C_V := C_V) hCE Δ
    W_sub hdeg_W (A_V.toList.map w) dest hWlist_nd hW_sub hW_disj hW_inj
  have hH_eq : H_sub' = H_sub := by
    ext x
    · rw [hH'v, hWv', hHsub_v', Finset.image_image]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmemL : w u ∈ A_V.toList.map w := List.mem_map_of_mem (Finset.mem_toList.mpr hu)
        simp only [Function.comp_apply, hmemL, ↓reduceIte]
        have hmap := hdest_w u hu
        exact Finset.mem_filter.mpr
          ⟨π.mem_vertices_of_mapPt_eq_some hmap, by simp [π.mapPt_eq_some_iff_invPt.mp hmap]⟩
      · intro hv
        rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2 with ⟨u, hu⟩
        have hmap : π.mapPt u = some x := π.mapPt_eq_some_iff_invPt.mpr hu
        have huA : u ∈ A_V := Finset.mem_filter.mpr
          ⟨(π.mapPt_eq_some_iff.mp hmap).1, by simp [hmap]⟩
        refine ⟨u, huA, ?_⟩
        have hmemL : w u ∈ A_V.toList.map w := List.mem_map_of_mem (Finset.mem_toList.mpr huA)
        simp only [Function.comp_apply, hmemL, ↓reduceIte]
        exact Option.some.inj ((hdest_w u huA).symm.trans hmap)
    · rw [hH'e, hWe', hGsub_e', hHsub_e', Finset.image_image]
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨heG, hs⟩, rfl⟩
        rcases Option.isSome_iff_exists.mp hs with ⟨f, hf⟩
        have hfH := π.mem_edges_of_mapEdge_eq_some hf
        have hinv := (π.mapEdge_eq_some_iff_invEdge heG hfH).mp hf
        have hfeq : (Sym2.map (fun y ↦ if y ∈ A_V.toList.map w then dest y else y) ∘ Sym2.map w)
            e = f := by
          induction e using Sym2.ind with
          | _ a b =>
            rcases π.mapEdge_mk_eq_some_iff.mp hf with ⟨a', b', ha', hb', _, rfl⟩
            have haA : a ∈ A_V := Finset.mem_filter.mpr
              ⟨G.edges_mem_vertices _ heG a (by simp), by simp [ha']⟩
            have hbA : b ∈ A_V := Finset.mem_filter.mpr
              ⟨G.edges_mem_vertices _ heG b (by simp), by simp [hb']⟩
            have hma : w a ∈ A_V.toList.map w := List.mem_map_of_mem (Finset.mem_toList.mpr haA)
            have hmb : w b ∈ A_V.toList.map w := List.mem_map_of_mem (Finset.mem_toList.mpr hbA)
            simp only [Function.comp_apply, sym2_map_mk, hma, hmb, ↓reduceIte]
            rw [Option.some.inj ((hdest_w a haA).symm.trans ha'),
              Option.some.inj ((hdest_w b hbA).symm.trans hb')]
        rw [hfeq]
        exact ⟨hfH, by simp [hinv]⟩
      · rintro ⟨hfH, hs⟩
        rcases Option.isSome_iff_exists.mp hs with ⟨e, he⟩
        have he' : π.symm.mapEdge x = some e := by rwa [InexactMatching.mapEdge_symm]
        have heG := π.symm.mem_edges_of_mapEdge_eq_some he'
        have hfwd := (π.mapEdge_eq_some_iff_invEdge heG hfH).mpr he
        refine ⟨e, ⟨heG, by simp [hfwd]⟩, ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          rcases π.mapEdge_mk_eq_some_iff.mp hfwd with ⟨a', b', ha', hb', _, hseq⟩
          have haA : a ∈ A_V := Finset.mem_filter.mpr
            ⟨G.edges_mem_vertices _ heG a (by simp), by simp [ha']⟩
          have hbA : b ∈ A_V := Finset.mem_filter.mpr
            ⟨G.edges_mem_vertices _ heG b (by simp), by simp [hb']⟩
          have hma : w a ∈ A_V.toList.map w := List.mem_map_of_mem (Finset.mem_toList.mpr haA)
          have hmb : w b ∈ A_V.toList.map w := List.mem_map_of_mem (Finset.mem_toList.mpr hbA)
          simp only [Function.comp_apply, sym2_map_mk, hma, hmb, ↓reduceIte]
          rw [Option.some.inj ((hdest_w a haA).symm.trans ha'),
            Option.some.inj ((hdest_w b hbA).symm.trans hb'), hseq]
  let P_full : EditPath G.toEmbeddedGraph H.toEmbeddedGraph :=
    (((P_DE.append P_DV).append P_T1).append (P_T2.cast hH_eq)).append
      (P_IE_rev.append P_IV_rev).inv
  have hP_cost :
      P_full.cost C_V C_E ≤
        (1 + (Δ : ℝ) * (C_E / C_V)) * π.cost C_V C_E + ε := by
    simp only [P_full, EditPath.cost_append, EditPath.cost_cast, EditPath.cost_inv,
      hcost_DE, hcost_DV, hcost_IE, hcost_IV, Finset.toList_toFinset, add_zero]
    have hT1_bound :
        ∑ u ∈ A_V, (C_V + (Δ : ℝ) * C_E) * dist u (w u) ≤
        (A_V.card : ℝ) * ((C_V + (Δ : ℝ) * C_E) * δ) := by
      calc ∑ u ∈ A_V, (C_V + (Δ : ℝ) * C_E) * dist u (w u)
          ≤ ∑ _u ∈ A_V, (C_V + (Δ : ℝ) * C_E) * δ :=
            Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left
              (hwDist u (Finset.mem_toList.mpr hu)).le (by positivity)
        _ = (A_V.card : ℝ) * ((C_V + (Δ : ℝ) * C_E) * δ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hT2_eq : (A_V.toList.map w).toFinset = A_V.image w := by
      ext x; simp
    have hT2_bound :
        ∑ x ∈ (A_V.toList.map w).toFinset, (C_V + (Δ : ℝ) * C_E) * dist x (dest x) ≤
        (∑ u ∈ A_V, (C_V + (Δ : ℝ) * C_E) * optDist (some u) (π.mapPt u)) +
        (A_V.card : ℝ) * ((C_V + (Δ : ℝ) * C_E) * δ) := by
      rw [hT2_eq, Finset.sum_image (fun x hx y hy hxy ↦
        hwInj (Finset.mem_toList.mpr hx) (Finset.mem_toList.mpr hy) hxy)]
      calc ∑ u ∈ A_V, (C_V + (Δ : ℝ) * C_E) * dist (w u) (dest (w u))
          ≤ ∑ u ∈ A_V, ((C_V + (Δ : ℝ) * C_E) * optDist (some u) (π.mapPt u) +
              (C_V + (Δ : ℝ) * C_E) * δ) := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            rw [hdest_w u hu, optDist_some_some, ← mul_add]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htri : dist (w u) (dest (w u)) ≤ dist (w u) u + dist u (dest (w u)) :=
              dist_triangle _ u _
            rw [dist_comm (w u) u] at htri
            linarith [hwDist u (Finset.mem_toList.mpr hu)]
        _ = (∑ u ∈ A_V, (C_V + (Δ : ℝ) * C_E) * optDist (some u) (π.mapPt u)) +
            (A_V.card : ℝ) * ((C_V + (Δ : ℝ) * C_E) * δ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hV_split :
        ∑ u ∈ A_V, (C_V + (Δ : ℝ) * C_E) * optDist (some u) (π.mapPt u) =
        (1 + (Δ : ℝ) * (C_E / C_V)) *
          (∑ u ∈ A_V, C_V * optDist (some u) (π.mapPt u)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      field_simp [hCV.ne']
    have hcost_eq :
        π.cost C_V C_E =
          (∑ u ∈ A_V, C_V * optDist (some u) (π.mapPt u)) +
          (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isSome),
            C_E * |edgeLen e - optEdgeLen (π.mapEdge e)|) +
          (∑ e ∈ D_E, C_E * edgeLen e) +
          (∑ f ∈ I_E, C_E * edgeLen f) := by
      rw [InexactMatching.cost_eq_sums]
      have h1 : ∑ u ∈ G.vertices, C_V * optDist (some u) (π.mapPt u) =
          ∑ u ∈ A_V, C_V * optDist (some u) (π.mapPt u) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases Option.eq_none_or_eq_some (π.mapPt u) with h | ⟨v, h⟩ <;> simp [h]
      have h2 :
          (∑ e ∈ G.edges,
            match π.mapEdge e with
            | some f => C_E * |edgeLen e - edgeLen f|
            | none => C_E * edgeLen e) =
          (∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isSome),
            C_E * |edgeLen e - optEdgeLen (π.mapEdge e)|) +
          (∑ e ∈ D_E, C_E * edgeLen e) := by
        rw [← Finset.sum_filter_add_sum_filter_not G.edges (fun e ↦ (π.mapEdge e).isSome)]
        have hD : G.edges.filter (fun e ↦ ¬(π.mapEdge e).isSome = true) = D_E := by
          ext e; simp [D_E]
        rw [hD]
        congr 1
        · refine Finset.sum_congr rfl fun e he ↦ ?_
          rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp he).2 with ⟨f, hf⟩
          simp [hf]
        · refine Finset.sum_congr rfl fun e he ↦ ?_
          have hnone := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp he).2
          simp [hnone]
      have h3 :
          (∑ f ∈ H.edges, match π.invEdge f with | some _ => 0 | none => C_E * edgeLen f) =
          ∑ f ∈ I_E, C_E * edgeLen f := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rcases Option.eq_none_or_eq_some (π.invEdge f) with h | ⟨e, h⟩ <;> simp [h]
      calc _ =
          (∑ u ∈ A_V, C_V * optDist (some u) (π.mapPt u)) +
          (∑ e ∈ G.edges,
            match π.mapEdge e with
            | some f => C_E * |edgeLen e - edgeLen f|
            | none => C_E * edgeLen e) +
          (∑ f ∈ H.edges, match π.invEdge f with | some _ => 0 | none => C_E * edgeLen f) := by
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 ?_) ?_
            · exact Finset.sum_congr rfl fun e _ ↦ by cases π.mapEdge e <;> rfl
            · exact Finset.sum_congr rfl fun f _ ↦ by cases π.invEdge f <;> rfl
        _ = _ := by rw [h2, h3]; ring
    have hET_nn : 0 ≤ ∑ e ∈ G.edges.filter (fun e ↦ (π.mapEdge e).isSome),
        C_E * |edgeLen e - optEdgeLen (π.mapEdge e)| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hCE (abs_nonneg _)
    have hDE_nn : 0 ≤ ∑ e ∈ D_E, C_E * edgeLen e :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg hCE (edgeLen_nonneg e)
    have hIE_nn : 0 ≤ ∑ f ∈ I_E, C_E * edgeLen f :=
      Finset.sum_nonneg fun f _ ↦ mul_nonneg hCE (edgeLen_nonneg f)
    have hfac_nn : 0 ≤ (Δ : ℝ) * (C_E / C_V) := by positivity
    have hε_bound : 2 * ((A_V.card : ℝ) * ((C_V + (Δ : ℝ) * C_E) * δ)) ≤ ε := by
      have h1 : 2 * ((A_V.card : ℝ) * (C_V + (Δ : ℝ) * C_E)) ≤ denom := by
        simp only [denom]
        nlinarith [Nat.cast_nonneg (α := ℝ) A_V.card, hCV,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) Δ) hCE]
      have h2 : 2 * ((A_V.card : ℝ) * ((C_V + (Δ : ℝ) * C_E) * δ)) =
          (2 * ((A_V.card : ℝ) * (C_V + (Δ : ℝ) * C_E))) * δ := by ring
      rw [h2]
      calc (2 * ((A_V.card : ℝ) * (C_V + (Δ : ℝ) * C_E))) * δ
          ≤ denom * δ := mul_le_mul_of_nonneg_right h1 hδ.le
        _ = ε := mul_div_cancel₀ ε hdenom.ne'
    rw [Finset.toList_toFinset] at hcost_T1
    nlinarith
  exact (ged_le_cost hCV.le hCE P_full).trans hP_cost

/-- **Proposition 5** (`prop:compare`, `main.tex:808-910`):
for any two geometric graphs `G, H ∈ 𝒢(ℝ^d)` and cost coefficients `C_V > 0`, `C_E ≥ 0`,
`GGD(G, H) ≤ GED(G, H) ≤ (1 + Δ C_E / C_V) GGD(G, H)`, where `Δ = max (Δ(G)) (Δ(H))`. -/
theorem ggd_le_ged_and_ged_le_mul_ggd {d : ℕ} {C_V C_E : ℝ} (hCV : 0 < C_V) (hCE : 0 ≤ C_E)
    (G H : GeometricGraph d) :
    ggd C_V C_E G H ≤ ged C_V C_E G H ∧
    ged C_V C_E G H ≤
      (1 + (max G.maxDegree H.maxDegree : ℝ) * (C_E / C_V)) * ggd C_V C_E G H :=
  ⟨ggd_le_ged hCV.le hCE G H, ged_le_mul_ggd hCV hCE G H⟩

end Papers.arxiv_2209_12869
