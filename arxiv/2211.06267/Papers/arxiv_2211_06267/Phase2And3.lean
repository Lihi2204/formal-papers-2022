module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Davis Issac, Nikhil
   Kumar, Nadym Mallek, Ziena Zeif, "Approximate Max-Flow Min-Multicut Theorem for Graphs of
   Bounded Treewidth", arXiv:2211.06267, https://arxiv.org/abs/2211.06267. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06267.RegionGrowing
public import Papers.arxiv_2211_06267.ShadowBound

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Phases 2 and 3: Component Growing, Cut-Weight Bound, and Theorem 6

This module formalizes Phases 2 and 3 of Section 7 (`main.tex:515-607`) and Section 9
(`main.tex:990-1070`) of *Approximate Max-Flow Min-Multicut Theorem for Graphs of Bounded
Treewidth* (`arXiv:2211.06267`):

* **Phase 2 top-down component growing (`phase2CoreOrder`, `phase2Records`, `phase2Cut`)**:
  processes Phase-1 cores in non-decreasing order of `W.level R.centerBag`, carving out balls
  `S_i = B_{G_i}(R'_i, t_i)` with radii `t_i ∈ [0, b - a)` chosen via the region-growing lemma
  (`exists_region_growing_radius`) and zero-volume boundary guard
  (`ballCutCap_eq_zero_of_ballVolPrime_eq_zero`).
* **Lemmas 11 and 12 (`main.tex:568-581`)**: every vertex of `S_i` lies at `G`-distance at most
  `b` from `R_i.center` (`phase2_near_center`), and the components `S_i` partition `V`
  (`phase2_partition`).
* **Phase 2 shadow containment & Lemma 14 (`main.tex:664-668, 683-685`)**: each ball
  `B_{G_i}(R'_i, b - a)` lies inside `shadow W l a b R_i` (`phase2_ball_subset_shadow`), so each
  edge appears in `B_{G_i}(R'_i, b - a)` for at most `2 * r ^ 3 + 2 * r` steps
  (`card_phase2_ball_containing_edge_le`).
* **Claim 23 & Lemma 22 (`main.tex:992-1062`)**: total shadow-volume bound
  (`phase2_sum_ballVolPrime_le`) and Phase 2 cut-capacity bound
  `cutCap c (phase2Cut W c l a b) ≤ (16 / a) * Real.log (r + 1) * edgeVol G c l`
  (`phase2_cut_weight_le`).
* **Phase 3, Lemma 13 & Theorem 6 (`lem:smalldiameterdecomp`, `Theorem: main`,
  `main.tex:390-392, 585-605, 1063-1070`)**: applying `exists_sdd_on_subset_of_near_set` (repaired
  Lemma 4) to each Phase 2 component at `a = 1/8, b = 1/4` yields a small-diameter decomposition
  `E' = X₂ ∪ X₃` (`phase23_isSmallDiameterDecomp`) of total capacity at most
  `136 * Real.log (r + 1) * edgeVol G c l` (`exists_sdd_of_width_le`).
-/

namespace Papers.arxiv_2211_06267

open SimpleGraph

public section

section Phase2Definitions

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- Phase-1 cores sorted in top-down (non-decreasing `W.level R.centerBag`) order for Phase 2
(`main.tex:525`). -/
noncomputable def phase2CoreOrder (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ) :
    List (Core W) :=
  (phase1Cores W l a).mergeSort
    (fun R₁ R₂ ↦ decide (W.level R₁.centerBag ≤ W.level R₂.centerBag))

/-- `phase2CoreOrder` is a permutation of `phase1Cores`. -/
theorem phase2CoreOrder_perm (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ) :
    (phase2CoreOrder W l a).Perm (phase1Cores W l a) :=
  List.mergeSort_perm _ _

/-- Membership in `phase2CoreOrder` coincides with membership in `phase1Cores`. -/
theorem mem_phase2CoreOrder_iff {W : WidthDecomposition G r} {l : Sym2 V → ℝ} {a : ℝ}
    {R : Core W} :
    R ∈ phase2CoreOrder W l a ↔ R ∈ phase1Cores W l a :=
  (phase2CoreOrder_perm W l a).mem_iff

/-- `phase2CoreOrder` has no duplicate cores. -/
theorem nodup_phase2CoreOrder {W : WidthDecomposition G r} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a : ℝ} (ha : 0 ≤ a) :
    (phase2CoreOrder W l a).Nodup :=
  (phase2CoreOrder_perm W l a).nodup_iff.mpr (nodup_phase1Cores hl ha)

/-- `phase2CoreOrder` is ordered in non-decreasing order of `W.level R.centerBag`. -/
theorem pairwise_phase2CoreOrder (W : WidthDecomposition G r) (l : Sym2 V → ℝ) (a : ℝ) :
    (phase2CoreOrder W l a).Pairwise (fun R₁ R₂ ↦ W.level R₁.centerBag ≤ W.level R₂.centerBag) := by
  have hpw := List.pairwise_mergeSort (l := phase1Cores W l a)
    (le := fun R₁ R₂ ↦ decide (W.level R₁.centerBag ≤ W.level R₂.centerBag))
    (fun x y z hxy hyz ↦ by
      simp only [decide_eq_true_eq] at hxy hyz ⊢; exact hxy.trans hyz)
    (fun x y ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
  exact hpw.imp fun h ↦ of_decide_eq_true h

/-- Radius `t_i ∈ [0, b - a)` chosen for a single Phase 2 step (`main.tex:534-539`), using the
region-growing lemma with initial volume `Vol'_{G_i}(R'_i, b - a) / (2 r^3 + 2 r)` when positive
and `0` when the volume vanishes. -/
noncomputable def phase2Radius (G : SimpleGraph V) (c l : Sym2 V → ℝ) (r : ℕ)
    (rem Rverts : Finset V) (a b : ℝ) : ℝ := by
  classical
  let H := restrictGraph G (rem : Set V)
  let R' := Rverts ∩ rem
  let h : ℝ := ((2 * r ^ 3 + 2 * r : ℕ) : ℝ)
  let volB := ballVolPrime H c l R' (b - a)
  exact if hcond : IsNonnegEdgeWeight G c ∧ IsNonnegEdgeWeight G l ∧ a < b ∧ 0 < volB ∧ 0 < h then
    (exists_region_growing_radius (hcond.1.restrictGraph (rem : Set V))
      (hcond.2.1.restrictGraph (rem : Set V))
      R' (div_pos hcond.2.2.2.1 hcond.2.2.2.2) (sub_pos.mpr hcond.2.2.1)).choose
  else 0

/-- Per-step radius bounds and region-growing cut-capacity estimate for `phase2Radius`. -/
theorem phase2Radius_spec {G : SimpleGraph V} {c l : Sym2 V → ℝ} {r : ℕ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    (rem Rverts : Finset V) {a b : ℝ} (hab : a < b) (hr : 1 ≤ r) :
    let H := restrictGraph G (rem : Set V)
    let R' : Finset V := by classical exact Rverts ∩ rem
    let h : ℝ := ((2 * r ^ 3 + 2 * r : ℕ) : ℝ)
    let t := phase2Radius G c l r rem Rverts a b
    0 ≤ t ∧ t < b - a ∧
      ballCutCap H c l R' t ≤
        (1 / (b - a)) * Real.log (1 + h) *
          (ballVolPrime H c l R' (b - a) / h + ballVolPrime H c l R' t) := by
  classical
  set H := restrictGraph G (rem : Set V)
  set R' := Rverts ∩ rem
  set h : ℝ := ((2 * r ^ 3 + 2 * r : ℕ) : ℝ)
  set volB := ballVolPrime H c l R' (b - a)
  have hh_pos : 0 < h := by
    have hnat : 0 < 2 * r ^ 3 + 2 * r := by
      have : 1 ≤ r ^ 3 := one_le_pow₀ hr
      omega
    change (0 : ℝ) < ((2 * r ^ 3 + 2 * r : ℕ) : ℝ)
    exact_mod_cast hnat
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hhc : IsNonnegEdgeWeight H c := hc.restrictGraph _
  have hhl : IsNonnegEdgeWeight H l := hl.restrictGraph _
  have hvolB_nn : 0 ≤ volB := ballVolPrime_nonneg hhc hhl R' (b - a)
  by_cases hvolB_pos : 0 < volB
  · have hcond : IsNonnegEdgeWeight G c ∧ IsNonnegEdgeWeight G l ∧ a < b ∧ 0 < volB ∧ 0 < h :=
      ⟨hc, hl, hab, hvolB_pos, hh_pos⟩
    have ht_eq : phase2Radius G c l r rem Rverts a b =
        (exists_region_growing_radius (hcond.1.restrictGraph (rem : Set V))
          (hcond.2.1.restrictGraph (rem : Set V))
          R' (div_pos hcond.2.2.2.1 hcond.2.2.2.2) (sub_pos.mpr hcond.2.2.1)).choose := by
      unfold phase2Radius
      dsimp only
      split_ifs with h'
      · rfl
      · exact (h' hcond).elim
    have hspec := (exists_region_growing_radius (hcond.1.restrictGraph (rem : Set V))
      (hcond.2.1.restrictGraph (rem : Set V)) R' (div_pos hcond.2.2.2.1 hcond.2.2.2.2)
      (sub_pos.mpr hcond.2.2.1)).choose_spec
    set t := phase2Radius G c l r rem Rverts a b
    rw [← ht_eq] at hspec
    refine ⟨hspec.1.1, hspec.1.2, ?_⟩
    set V₀ := volB / h
    have hV₀_pos : 0 < V₀ := div_pos hvolB_pos hh_pos
    have hvol0_ge : V₀ ≤ ballVol H c l R' V₀ 0 := by
      rw [ballVol_eq_add]
      linarith [ballVolPrime_nonneg hhc hhl R' 0]
    have hvolba_eq : ballVol H c l R' V₀ (b - a) = (1 + h) * V₀ := by
      rw [ballVol_eq_add]
      change V₀ + volB = (1 + h) * V₀
      have : h * V₀ = volB := mul_div_cancel₀ volB hh_pos.ne'
      linarith
    have hratio_le : ballVol H c l R' V₀ (b - a) / ballVol H c l R' V₀ 0 ≤ 1 + h := by
      rw [div_le_iff₀ (ballVol_pos hhc hhl R' hV₀_pos 0), hvolba_eq]
      exact mul_le_mul_of_nonneg_left hvol0_ge (by linarith)
    have hlog_le : Real.log (ballVol H c l R' V₀ (b - a) / ballVol H c l R' V₀ 0) ≤
        Real.log (1 + h) :=
      Real.log_le_log
        (div_pos (ballVol_pos hhc hhl R' hV₀_pos (b - a)) (ballVol_pos hhc hhl R' hV₀_pos 0))
        hratio_le
    have hvolt_nn : 0 ≤ ballVol H c l R' V₀ t := (ballVol_pos hhc hhl R' hV₀_pos t).le
    have h1 : ballCutCap H c l R' t ≤
        (1 / (b - a)) * Real.log (ballVol H c l R' V₀ (b - a) / ballVol H c l R' V₀ 0) *
          ballVol H c l R' V₀ t := by
      simpa only [sub_zero] using hspec.2
    calc
      ballCutCap H c l R' t
        ≤ (1 / (b - a)) * Real.log (ballVol H c l R' V₀ (b - a) / ballVol H c l R' V₀ 0) *
            ballVol H c l R' V₀ t := h1
      _ ≤ (1 / (b - a)) * Real.log (1 + h) * ballVol H c l R' V₀ t := by
          refine mul_le_mul_of_nonneg_right ?_ hvolt_nn
          exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (1 / (b - a)) * Real.log (1 + h) * (volB / h + ballVolPrime H c l R' t) := by
          rw [ballVol_eq_add]
  · have hvolB_zero : volB = 0 := le_antisymm (le_of_not_gt hvolB_pos) hvolB_nn
    have hcond_false : ¬ (IsNonnegEdgeWeight G c ∧ IsNonnegEdgeWeight G l ∧
        a < b ∧ 0 < volB ∧ 0 < h) := fun hc' ↦ hvolB_pos hc'.2.2.2.1
    have ht_zero : phase2Radius G c l r rem Rverts a b = 0 := by
      unfold phase2Radius
      dsimp only
      split_ifs with h'
      · exact (hcond_false h').elim
      · rfl
    rw [ht_zero]
    refine ⟨le_rfl, hba_pos, ?_⟩
    rw [ballCutCap_eq_zero_of_ballVolPrime_eq_zero hhc hhl R' hba_pos hvolB_zero]
    have hlog_nn : 0 ≤ Real.log (1 + h) := Real.log_nonneg (by linarith)
    have hvt_nn : 0 ≤ ballVolPrime H c l R' 0 := ballVolPrime_nonneg hhc hhl R' 0
    have hdiv_nn : 0 ≤ volB / h := div_nonneg hvolB_nn hh_pos.le
    positivity

/-- One recorded step of Phase 2 (`main.tex:529-540`). -/
@[ext]
structure Phase2Record (W : WidthDecomposition G r) where
  /-- The Phase-1 core `R_i` being processed. -/
  core : Core W
  /-- The remaining vertex set `V(G_i)` when processing `R_i`. -/
  rem : Finset V
  /-- The remaining core vertices `R'_i = R_i ∩ V(G_i)`. -/
  coreRem : Finset V
  /-- The region-growing radius `t_i ∈ [0, b - a)`. -/
  radius : ℝ
  /-- The resulting Phase 2 component `S_i = B_{G_i}(R'_i, t_i)`. -/
  comp : Finset V
  /-- The cut edges `δ_{G_i}(S_i)` removed at this step. -/
  cutEdges : Finset (Sym2 V)

/-- Recursive execution of Phase 2 over a list of cores starting from remaining vertex set `rem`. -/
private noncomputable def phase2RunAux (W : WidthDecomposition G r) (c l : Sym2 V → ℝ)
    (a b : ℝ) : List (Core W) → Finset V → List (Phase2Record W) × Finset V
  | [], rem => ([], rem)
  | R :: rest, rem => by
    classical
    let H := restrictGraph G (rem : Set V)
    let R' := R.verts ∩ rem
    let t := phase2Radius G c l r rem R.verts a b
    let S := ball H l R' t
    let cut := edgeCut H S
    let step : Phase2Record W := ⟨R, rem, R', t, S, cut⟩
    let res := phase2RunAux W c l a b rest (rem \ S)
    exact (step :: res.1, res.2)

/-- The ordered list of all Phase 2 step records (`main.tex:525-561`). -/
noncomputable def phase2Records (W : WidthDecomposition G r) (c l : Sym2 V → ℝ) (a b : ℝ) :
    List (Phase2Record W) :=
  (phase2RunAux W c l a b (phase2CoreOrder W l a) Finset.univ).1

/-- The set `X₂` of cut edges picked in Phase 2 (`main.tex:562, 1006`). -/
noncomputable def phase2Cut (W : WidthDecomposition G r) (c l : Sym2 V → ℝ) (a b : ℝ) :
    Finset (Sym2 V) := by
  classical
  exact (phase2Records W c l a b).foldl (fun acc rec ↦ acc ∪ rec.cutEdges) ∅

/-- Membership characterization for `phase2Cut`. -/
theorem mem_phase2Cut_iff {W : WidthDecomposition G r} {c l : Sym2 V → ℝ} {a b : ℝ}
    {e : Sym2 V} :
    e ∈ phase2Cut W c l a b ↔ ∃ rec ∈ phase2Records W c l a b, e ∈ rec.cutEdges := by
  classical
  have haux : ∀ (L : List (Phase2Record W)) (init : Finset (Sym2 V)),
      e ∈ L.foldl (fun acc rec ↦ acc ∪ rec.cutEdges) init ↔
        e ∈ init ∨ ∃ rec ∈ L, e ∈ rec.cutEdges := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons rec tl ih =>
      intro init
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨rec', hrec', he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rec, Or.inl rfl, h⟩
        · exact Or.inr ⟨rec', Or.inr hrec', he⟩
      · rintro (h | ⟨rec', rfl | hrec', he⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨rec', hrec', he⟩
  simpa [phase2Cut] using haux (phase2Records W c l a b) ∅

end Phase2Definitions

section Phase2Properties

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- Structural invariants of `phase2RunAux W c l a b L rem`. -/
private theorem phase2RunAux_spec (W : WidthDecomposition G r) {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (hab : a < b) (hr : 1 ≤ r) :
    ∀ (L : List (Core W)) (rem : Finset V),
      let recs := (phase2RunAux W c l a b L rem).1
      let finalRem := (phase2RunAux W c l a b L rem).2
      recs.map Phase2Record.core = L ∧
      finalRem ⊆ rem ∧
      (∀ rec ∈ recs,
        rec.rem ⊆ rem ∧
        rec.coreRem = (by classical exact rec.core.verts ∩ rec.rem) ∧
        rec.radius = phase2Radius G c l r rec.rem rec.core.verts a b ∧
        rec.comp = ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem rec.radius ∧
        rec.cutEdges = edgeCut (restrictGraph G (rec.rem : Set V)) rec.comp ∧
        rec.coreRem ⊆ rec.comp ∧
        rec.comp ⊆ rec.rem ∧
        Disjoint rec.comp finalRem) ∧
      (recs.Pairwise fun rec₁ rec₂ ↦ ∀ v ∈ rec₂.rem, v ∈ rec₁.rem ∧ v ∉ rec₁.comp) ∧
      (∀ v ∈ rem, (v ∈ finalRem ∧ ∀ rec ∈ recs, v ∉ rec.comp) ∨
        (v ∉ finalRem ∧ ∃ rec ∈ recs, v ∈ rec.comp)) ∧
      (∀ R ∈ L, Disjoint R.verts finalRem) := by
  classical
  intro L
  induction L with
  | nil =>
    intro rem
    dsimp only [phase2RunAux]
    refine ⟨rfl, Finset.Subset.refl _, (fun _ h ↦ by cases h), List.Pairwise.nil,
      (fun v hv ↦ Or.inl ⟨hv, fun _ h ↦ by cases h⟩), (fun _ h ↦ by cases h)⟩
  | cons R tl ih =>
    intro rem
    dsimp only [phase2RunAux]
    set H := restrictGraph G (rem : Set V)
    set R' := R.verts ∩ rem
    set t := phase2Radius G c l r rem R.verts a b
    set S := ball H l R' t
    set cut := edgeCut H S
    set rec0 : Phase2Record W := ⟨R, rem, R', t, S, cut⟩
    obtain ⟨hmap, hfin_sub, hmem, hpw, hpart, hdisj_tl⟩ := ih (rem \ S)
    have hrad := phase2Radius_spec hc hl rem R.verts hab hr
    have hR'_sub_S : R' ⊆ S := subset_ball_of_nonneg (hl.restrictGraph _) R' hrad.1
    have hS_sub_rem : S ⊆ rem := fun v hv ↦
      ball_restrictGraph_subset (U := (rem : Set V)) (S := R')
        (fun x hx ↦ (Finset.mem_inter.mp hx).2) t hv
    have hdisj_S_fin : Disjoint S (phase2RunAux W c l a b tl (rem \ S)).2 :=
      Finset.disjoint_left.mpr fun v hvS hvfin ↦ (Finset.mem_sdiff.mp (hfin_sub hvfin)).2 hvS
    refine ⟨by simp [rec0, hmap], hfin_sub.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
    · intro rec hrec
      rw [List.mem_cons] at hrec
      rcases hrec with rfl | hrec
      · exact ⟨Finset.Subset.refl _, rfl, rfl, rfl, rfl, hR'_sub_S, hS_sub_rem, hdisj_S_fin⟩
      · obtain ⟨hsub, hcr, hrad', hcomp, hcut, hcrS, hSrem, hdisj⟩ := hmem rec hrec
        exact ⟨hsub.trans Finset.sdiff_subset, hcr, hrad', hcomp, hcut, hcrS, hSrem, hdisj⟩
    · rw [List.pairwise_cons]
      refine ⟨fun rec hrec v hv ↦ Finset.mem_sdiff.mp ((hmem rec hrec).1 hv), hpw⟩
    · intro v hv
      by_cases hvS : v ∈ S
      · refine Or.inr ⟨fun hvfin ↦ Finset.disjoint_left.mp hdisj_S_fin hvS hvfin,
          rec0, List.mem_cons_self .., hvS⟩
      · have hv_sdiff : v ∈ rem \ S := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
        rcases hpart v hv_sdiff with ⟨hvfin, hnot⟩ | ⟨hnfin, rec, hrec, hvrec⟩
        · refine Or.inl ⟨hvfin, fun rec hrec ↦ ?_⟩
          rw [List.mem_cons] at hrec
          rcases hrec with rfl | hrec
          · exact hvS
          · exact hnot rec hrec
        · exact Or.inr ⟨hnfin, rec, List.mem_cons_of_mem _ hrec, hvrec⟩
    · intro Q hQ
      rw [List.mem_cons] at hQ
      rcases hQ with rfl | hQ
      · rw [Finset.disjoint_left]
        intro v hvQ hvfin
        have hv_sdiff := hfin_sub hvfin
        rw [Finset.mem_sdiff] at hv_sdiff
        exact hv_sdiff.2 (hR'_sub_S (Finset.mem_inter.mpr ⟨hvQ, hv_sdiff.1⟩))
      · exact hdisj_tl Q hQ

/-- When `r = 0` and `0 ≤ a`, `phase2Records` is empty. -/
private theorem phase2Records_eq_nil_of_zero {W : WidthDecomposition G 0} {c l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {a b : ℝ} (ha : 0 ≤ a) :
    phase2Records W c l a b = [] := by
  have h1 : phase1Cores W l a = [] := by
    cases h : phase1Cores W l a with
    | nil => rfl
    | cons R _ =>
      have := rank_pos_and_le hl ha (h ▸ List.mem_cons_self ..)
      omega
  have h2 : phase2CoreOrder W l a = [] := by
    simpa [h1] using phase2CoreOrder_perm W l a
  simp [phase2Records, h2, phase2RunAux]

/-- Map of `Phase2Record.core` over `phase2Records` recovers `phase2CoreOrder`. -/
theorem phase2Records_map_core {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (phase2Records W c l a b).map Phase2Record.core = phase2CoreOrder W l a := by
  by_cases hr : 1 ≤ r
  · exact (phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ).1
  · have hr0 : r = 0 := by omega
    subst hr0
    have h1 : phase1Cores W l a = [] := by
      cases h : phase1Cores W l a with
      | nil => rfl
      | cons R _ =>
        have := rank_pos_and_le hl ha (h ▸ List.mem_cons_self ..)
        omega
    have h2 : phase2CoreOrder W l a = [] := by
      simpa [h1] using phase2CoreOrder_perm W l a
    rw [phase2Records_eq_nil_of_zero hl ha, h2, List.map_nil]

/-- Every record in `phase2Records` has a core belonging to `phase1Cores`. -/
theorem core_mem_phase1Cores_of_mem_phase2Records {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {rec : Phase2Record W}
    (hrec : rec ∈ phase2Records W c l a b) :
    rec.core ∈ phase1Cores W l a := by
  rw [← mem_phase2CoreOrder_iff, ← phase2Records_map_core hc hl ha hab]
  exact List.mem_map_of_mem hrec

/-- `phase2Records` has no duplicate records (its `core` projection is already `Nodup`). -/
theorem nodup_phase2Records {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (phase2Records W c l a b).Nodup := by
  have hnodup : ((phase2Records W c l a b).map Phase2Record.core).Nodup := by
    rw [phase2Records_map_core hc hl ha hab]
    exact nodup_phase2CoreOrder hl ha
  exact List.Nodup.of_map Phase2Record.core hnodup

/-- **Lemma 11 (`lem:nearcentre`, `main.tex:568-572`)**: every vertex in a Phase 2 component
`rec.comp` is at `G`-distance at most `b` from the center `rec.core.center`. -/
theorem phase2_near_center {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {rec : Phase2Record W} (hrec : rec ∈ phase2Records W c l a b)
    {v : V} (hv : v ∈ rec.comp) :
    setDist G l rec.core.center v ≤ (b : WithTop ℝ) := by
  classical
  have hR : rec.core ∈ phase1Cores W l a :=
    core_mem_phase1Cores_of_mem_phase2Records hc hl ha hab hrec
  have hr : 1 ≤ r := (rank_pos_and_le hl ha hR).1.trans (rank_pos_and_le hl ha hR).2
  obtain ⟨_, _, hmem, _, _, _⟩ :=
    phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ
  obtain ⟨_, hcr, hrad_eq, hcomp_eq, _, _, _, _⟩ := hmem rec hrec
  have hrad := phase2Radius_spec hc hl rec.rem rec.core.verts hab hr
  rw [hcomp_eq, mem_ball_iff, setDist_le_coe_iff] at hv
  obtain ⟨y, hyR', hyv⟩ := hv
  have hyR : y ∈ rec.core.verts := by
    rw [hcr] at hyR'
    exact (Finset.mem_inter.mp hyR').1
  have hyvG : weightedDist G l y v ≤ ((b - a : ℝ) : WithTop ℝ) :=
    (weightedDist_anti (restrictGraph_le G _) hl y v).trans
      (hyv.trans (WithTop.coe_le_coe.mpr (hrad_eq ▸ hrad.2.1.le)))
  have hxy_set := setDist_center_le_of_mem_core hl ha hR hyR
  rw [setDist_le_coe_iff] at hxy_set
  obtain ⟨x, hxC, hxy⟩ := hxy_set
  have htri := weightedDist_triangle hl x y v
  have hsum : weightedDist G l x y + weightedDist G l y v ≤ ((a + (b - a) : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_add]
    exact add_le_add hxy hyvG
  have hba : a + (b - a) = b := by ring
  rw [hba] at hsum
  exact (setDist_le_of_mem hxC v).trans (htri.trans hsum)

/-- **Lemma 12 (`main.tex:574-581`)**: the Phase 2 components partition `V` — every vertex `v : V`
belongs to a unique `rec ∈ phase2Records W c l a b` with `v ∈ rec.comp`, and distinct records have
pairwise disjoint components. -/
theorem phase2_partition {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (phase2Records W c l a b).Pairwise (fun rec₁ rec₂ ↦ Disjoint rec₁.comp rec₂.comp) ∧
      ∀ v : V, ∃! rec, rec ∈ phase2Records W c l a b ∧ v ∈ rec.comp := by
  classical
  by_cases hr : 1 ≤ r
  · obtain ⟨_, _, hmem, hpw, hpart, hdisj_all⟩ :=
      phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ
    have hpw_disj : (phase2Records W c l a b).Pairwise
        (fun rec₁ rec₂ ↦ Disjoint rec₁.comp rec₂.comp) := by
      refine hpw.imp_of_mem fun {rec₁ rec₂} _ h₂ hsub ↦ ?_
      have h₂sub := (hmem rec₂ h₂).2.2.2.2.2.2.1
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ (hsub v (h₂sub hv₂)).2 hv₁
    refine ⟨hpw_disj, fun v ↦ ?_⟩
    obtain ⟨R, hR, hvR⟩ := mem_some_core (W := W) hl ha v
    have hv_not_fin : v ∉ (phase2RunAux W c l a b (phase2CoreOrder W l a) Finset.univ).2 :=
      Finset.disjoint_left.mp (hdisj_all R (mem_phase2CoreOrder_iff.mpr hR)) hvR
    rcases hpart v (Finset.mem_univ v) with ⟨hvfin, _⟩ | ⟨_, rec, hrec, hvrec⟩
    · exact (hv_not_fin hvfin).elim
    · refine ⟨rec, ⟨hrec, hvrec⟩, fun rec' ⟨hrec', hvrec'⟩ ↦ ?_⟩
      by_contra hne
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrec
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrec'
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hdisj := List.pairwise_iff_getElem.mp hpw_disj i j hi hj hij
        exact Finset.disjoint_left.mp hdisj hvrec hvrec'
      · exact hne rfl
      · have hdisj := List.pairwise_iff_getElem.mp hpw_disj j i hj hi hji
        exact Finset.disjoint_left.mp hdisj hvrec' hvrec
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [phase2Records_eq_nil_of_zero hl ha]
    refine ⟨List.Pairwise.nil, fun v ↦ ?_⟩
    have hcard := W.card_bag_le (W.bagOf v)
    have hpos : 0 < (W.bag (W.bagOf v)).card := Finset.card_pos.mpr ⟨v, W.mem_bag_bagOf v⟩
    omega

/-- Every edge of `phase2Cut` is an edge of `G`. -/
theorem phase2Cut_subset_edgeSet {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (phase2Cut W c l a b : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  rw [Finset.mem_coe, mem_phase2Cut_iff] at he
  obtain ⟨rec, hrec, hecut⟩ := he
  by_cases hr : 1 ≤ r
  · obtain ⟨_, _, hmem, _, _, _⟩ :=
      phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ
    rw [(hmem rec hrec).2.2.2.2.1] at hecut
    have hmemE := mem_edgesFinset_iff.mp (edgeCut_subset_edgesFinset _ _ hecut)
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, restrictGraph_adj] at hmemE
      exact hmemE.2.2
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [phase2Records_eq_nil_of_zero hl ha] at hrec
    cases hrec

/-- Every edge of `G` with endpoints in distinct Phase 2 components belongs to `phase2Cut`
(`main.tex:562, 602, 1006`). -/
theorem adj_mem_phase2Cut_of_ne_comp {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {rec₁ rec₂ : Phase2Record W} (h₁ : rec₁ ∈ phase2Records W c l a b)
    (h₂ : rec₂ ∈ phase2Records W c l a b) (hne : rec₁ ≠ rec₂)
    {u v : V} (huv : G.Adj u v) (hu : u ∈ rec₁.comp) (hv : v ∈ rec₂.comp) :
    s(u, v) ∈ phase2Cut W c l a b := by
  by_cases hr : 1 ≤ r
  · obtain ⟨_, _, hmem, hpw, _, _⟩ :=
      phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hsub := List.pairwise_iff_getElem.mp hpw i j hi hj hij
      have h1 := hmem _ h₁
      have h2 := hmem _ h₂
      have hu_rem : u ∈ (phase2Records W c l a b)[i].rem := h1.2.2.2.2.2.2.1 hu
      have hv_sdiff := hsub v (h2.2.2.2.2.2.2.1 hv)
      rw [mem_phase2Cut_iff]
      refine ⟨(phase2Records W c l a b)[i], h₁, ?_⟩
      rw [h1.2.2.2.2.1, mem_edgeCut_iff, restrictGraph_adj]
      exact ⟨⟨hu_rem, hv_sdiff.1, huv⟩, Or.inl ⟨hu, hv_sdiff.2⟩⟩
    · exact (hne rfl).elim
    · have hsub := List.pairwise_iff_getElem.mp hpw j i hj hi hji
      have h1 := hmem _ h₁
      have h2 := hmem _ h₂
      have hv_rem : v ∈ (phase2Records W c l a b)[j].rem := h2.2.2.2.2.2.2.1 hv
      have hu_sdiff := hsub u (h1.2.2.2.2.2.2.1 hu)
      rw [mem_phase2Cut_iff]
      refine ⟨(phase2Records W c l a b)[j], h₂, ?_⟩
      rw [h2.2.2.2.2.1, mem_edgeCut_iff, restrictGraph_adj]
      exact ⟨⟨hu_sdiff.1, hv_rem, huv⟩, Or.inr ⟨hv, hu_sdiff.2⟩⟩
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [phase2Records_eq_nil_of_zero hl ha] at h₁
    cases h₁

omit [Fintype V] in
/-- Helper: any walk inside `restrictGraph G U` starting in `W.subtreeVerts B` stays inside
`W.subtreeVerts B` whenever `B = 0` or `W.bag (W.parent B)` is disjoint from `U`. -/
private theorem walk_mem_subtreeVerts_of_disjoint_parent (W : WidthDecomposition G r)
    {B : Fin (W.numBags + 1)} {U : Set V}
    (hpar : B ≠ 0 → ∀ w ∈ U, w ∉ W.bag (W.parent B))
    {u v : V} (p : (restrictGraph G U).Walk u v)
    (hu : u ∈ W.subtreeVerts B) :
    ∀ w ∈ p.support, w ∈ W.subtreeVerts B := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | cons hadj rest ih =>
    rename_i u₁ w₁ v₁
    have hw₁ : w₁ ∈ W.subtreeVerts B := by
      rw [W.mem_subtreeVerts_iff] at hu ⊢
      by_cases h0 : B = 0
      · subst h0; exact W.isAncestor_zero _
      · rcases W.bagOf_adj_cases (restrictGraph_adj.mp hadj).2.2 with heq | hpu | hpw
        · rw [← heq]; exact hu
        · rw [W.isAncestor_iff_eq_or_parent] at hu
          rcases hu with heq | ⟨_, hp⟩
          · exact (hpar h0 w₁ (restrictGraph_adj.mp hadj).2.1
              (W.mem_bag_iff.mpr (hpu.symm.trans (heq ▸ rfl)))).elim
          · rwa [hpu] at hp
        · rw [← hpw] at hu
          exact hu.trans (W.isAncestor_parent _)
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact hu
    · exact ih hw₁ w hw'

/-- **Phase 2 Shadow Containment (`main.tex:683-685`)**: for every Phase 2 step `rec`, the ball
`B_{G_i}(R'_i, b - a)` is contained in `shadow W l a b rec.core`. -/
theorem phase2_ball_subset_shadow {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {rec : Phase2Record W} (hrec : rec ∈ phase2Records W c l a b) :
    ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a) ⊆
      shadow W l a b rec.core := by
  classical
  have hR : rec.core ∈ phase1Cores W l a :=
    core_mem_phase1Cores_of_mem_phase2Records hc hl ha hab hrec
  have hr : 1 ≤ r := (rank_pos_and_le hl ha hR).1.trans (rank_pos_and_le hl ha hR).2
  obtain ⟨hmap, _, hmem, hpw, _, _⟩ :=
    phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ
  change (phase2Records W c l a b).map Phase2Record.core = phase2CoreOrder W l a at hmap
  change (phase2Records W c l a b).Pairwise _ at hpw
  have hord_pw := pairwise_phase2CoreOrder W l a
  rw [← hmap, List.pairwise_map] at hord_pw
  -- Step 1: Every strict ancestor core `Q` precedes `rec`, hence is disjoint from `rec.rem`.
  have hstrict_disj : ∀ Q ∈ phase1Cores W l a,
      W.IsStrictAncestor Q.centerBag rec.core.centerBag →
      ∀ w ∈ rec.rem, w ∉ Q.verts := by
    intro Q hQ hanc w hw_rem hwQ
    have hQ_ord : Q ∈ (phase2Records W c l a b).map Phase2Record.core := by
      rw [hmap]; exact mem_phase2CoreOrder_iff.mpr hQ
    obtain ⟨recQ, hrecQ, hrecQ_eq⟩ := List.mem_map.mp hQ_ord
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hrecQ
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hrec
    have hlt_lev : W.level ((phase2Records W c l a b)[i].core.centerBag) <
        W.level ((phase2Records W c l a b)[j].core.centerBag) := by
      rw [hi_eq, hj_eq, hrecQ_eq]
      exact hanc.level_lt
    have hij : i < j := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact (lt_irrefl _ hlt_lev).elim
      · have hle := List.pairwise_iff_getElem.mp hord_pw j i hj hi hji
        omega
    have hsub := List.pairwise_iff_getElem.mp hpw i j hi hj hij
    rw [hi_eq, hj_eq] at hsub
    have hw_sdiff := hsub w hw_rem
    have hQ_sub := (hmem recQ hrecQ).2.2.2.2.2.1
    rw [(hmem recQ hrecQ).2.1, hrecQ_eq] at hQ_sub
    exact hw_sdiff.2 (hQ_sub (Finset.mem_inter.mpr ⟨hwQ, hw_sdiff.1⟩))
  -- Step 2: When `B ≠ 0`, `W.bag (W.parent B)` is disjoint from `rec.rem`.
  have hpar_disj : rec.core.centerBag ≠ 0 →
      ∀ w ∈ (rec.rem : Set V), w ∉ W.bag (W.parent rec.core.centerBag) := by
    intro hB0 w hw_rem hw_par
    obtain ⟨Q, hQ, hwQ⟩ := mem_some_core (W := W) hl ha w
    have hQ_anc_par : W.IsAncestor Q.centerBag (W.parent rec.core.centerBag) := by
      have hsub := verts_subset_subtreeVerts hl ha hQ hwQ
      rw [W.mem_subtreeVerts_iff, W.bagOf_eq_of_mem hw_par] at hsub
      exact hsub
    have hQ_strict : W.IsStrictAncestor Q.centerBag rec.core.centerBag := by
      refine W.isStrictAncestor_iff.mpr ⟨hQ_anc_par.trans (W.isAncestor_parent _), fun heq ↦ ?_⟩
      have hlev := hQ_anc_par.level_le
      have hlt := W.level_parent_lt hB0
      rw [heq] at hlev
      omega
    exact hstrict_disj Q hQ hQ_strict w hw_rem hwQ
  -- Step 3: Lift any walk of length `≤ b - a` from `rec.coreRem` inside `restrictGraph G rec.rem`
  -- into `restrictGraph G (shadowDomainVerts ...)` and apply `ball_shadowDomain_subset_shadow`.
  intro v hv
  apply ball_shadowDomain_subset_shadow hl ha hR
  rw [mem_ball_iff, setDist_le_coe_iff] at hv ⊢
  obtain ⟨y, hyR', hyv⟩ := hv
  have hy_inter : y ∈ rec.core.verts ∧ y ∈ rec.rem := by
    rw [(hmem rec hrec).2.1] at hyR'
    exact Finset.mem_inter.mp hyR'
  have hlH := hl.restrictGraph (rec.rem : Set V)
  rw [weightedDist_le_coe_iff_exists_walk hlH] at hyv
  obtain ⟨p, hp_len⟩ := hyv
  have hp_rem : ∀ w ∈ p.support, w ∈ (rec.rem : Set V) :=
    mem_of_mem_walk_support_restrictGraph p hy_inter.2
  have hp_sub : ∀ w ∈ p.support, w ∈ W.subtreeVerts rec.core.centerBag :=
    walk_mem_subtreeVerts_of_disjoint_parent W hpar_disj p
      (verts_subset_subtreeVerts hl ha hR hy_inter.1)
  have hp_sd : ∀ w ∈ p.support,
      w ∈ shadowDomainVerts (phase1Cores W l a) rec.core.centerBag rec.core.rank := by
    intro w hw
    exact mem_shadowDomainVerts_iff.mpr
      ⟨hp_sub w hw, fun Q hQ hanc _ ↦ hstrict_disj Q hQ hanc w (hp_rem w hw)⟩
  let pG := p.map (Hom.ofLE (restrictGraph_le G _))
  have hpG_sd : ∀ w ∈ pG.support,
      w ∈ shadowDomainVerts (phase1Cores W l a) rec.core.centerBag rec.core.rank := by
    simpa [pG] using hp_sd
  let p' := walkToRestrictGraph pG hpG_sd
  refine ⟨y, hy_inter.1, ?_⟩
  have hlen' : walkLength l p' = walkLength l p := by
    rw [walkLength_walkToRestrictGraph, walkLength_map_ofLE]
  exact (weightedDist_le_walkLength (hl.restrictGraph _) p').trans
    (WithTop.coe_le_coe.mpr (hlen'.le.trans hp_len))

/-- **Lemma 14 (`lem:edgeVolbound`, Phase 2 form, `main.tex:664-668`)**: when `b = 2 * a > 0`,
for any vertices `u, v`, at most `2 * r ^ 3 + 2 * r` Phase 2 steps have `u` or `v` inside
`ball (restrictGraph G rec.rem) l rec.coreRem (b - a)`. -/
theorem card_phase2_ball_containing_edge_le {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 < a) (hba : b = 2 * a) (u v : V) :
    (by classical
      exact ((phase2Records W c l a b).filter fun rec ↦
        u ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a) ∨
        v ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a)).length) ≤
      2 * r ^ 3 + 2 * r := by
  classical
  have hab : a < b := by linarith
  set Lf := (phase2Records W c l a b).filter fun rec ↦
    u ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a) ∨
    v ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a)
  have hnodup_map : (Lf.map Phase2Record.core).Nodup := by
    have hsub : Lf.Sublist (phase2Records W c l a b) := List.filter_sublist
    have hnodup_all : ((phase2Records W c l a b).map Phase2Record.core).Nodup := by
      rw [phase2Records_map_core hc hl ha.le hab]
      exact nodup_phase2CoreOrder hl ha.le
    exact hnodup_all.sublist (hsub.map Phase2Record.core)
  have hlen_eq : Lf.length = (Lf.map Phase2Record.core).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  rw [hlen_eq]
  have hsub_fin : (Lf.map Phase2Record.core).toFinset ⊆
      (phase1Cores W l a).toFinset.filter
        (fun R ↦ u ∈ shadow W l a b R ∨ v ∈ shadow W l a b R) := by
    intro R hR
    rw [List.mem_toFinset, List.mem_map] at hR
    obtain ⟨rec, hrecLf, rfl⟩ := hR
    rw [List.mem_filter] at hrecLf
    have hrec := hrecLf.1
    have hball : u ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a) ∨
        v ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a) :=
      of_decide_eq_true hrecLf.2
    have hsub_sh := phase2_ball_subset_shadow hc hl ha.le hab hrec
    refine Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (core_mem_phase1Cores_of_mem_phase2Records hc hl ha.le hab hrec), ?_⟩
    exact hball.imp (fun hu ↦ hsub_sh hu) (fun hv ↦ hsub_sh hv)
  exact (Finset.card_le_card hsub_fin).trans (card_edge_in_shadow_le hl ha.le hba u v)

end Phase2Properties

section Phase2CutBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- Helper: swap a list sum and a `Finset` sum. -/
private theorem list_sum_map_finset_sum {α β : Type*} (L : List α) (s : Finset β)
    (f : α → β → ℝ) :
    (L.map (fun x ↦ ∑ y ∈ s, f x y)).sum = ∑ y ∈ s, (L.map (fun x ↦ f x y)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Helper: rewrite a sum over `edgesFinset (restrictGraph G U)` as an indicator sum over
`edgesFinset G`. -/
private theorem sum_edgesFinset_restrictGraph_eq {G : SimpleGraph V} (U : Set V)
    (f : Sym2 V → ℝ) :
    ∑ e ∈ edgesFinset (restrictGraph G U), f e =
      (by classical
        exact ∑ e ∈ edgesFinset G, if e ∈ edgesFinset (restrictGraph G U) then f e else 0) := by
  classical
  rw [← Finset.sum_filter]
  congr 1; ext e
  simp only [Finset.mem_filter, iff_and_self]
  intro he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet, restrictGraph_adj] at he
    exact mem_edgesFinset_iff.mpr he.2.2

/-- **Claim 23 (`claim: coreset_bound_volume`, `main.tex:1019-1021`)**: when `b = 2 * a > 0`,
the sum of shadow-ball volumes `Vol'_{G_i}(R'_i, b - a)` over all Phase 2 steps is at most
`(2 * r ^ 3 + 2 * r) * edgeVol G c l`. -/
theorem phase2_sum_ballVolPrime_le {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 < a) (hba : b = 2 * a) :
    ((phase2Records W c l a b).map (fun rec ↦
        ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a))).sum ≤
      ((2 * r ^ 3 + 2 * r : ℕ) : ℝ) * edgeVol G c l := by
  classical
  set recs := phase2Records W c l a b
  have hrew : ∀ rec ∈ recs,
      ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) =
        ∑ e ∈ edgesFinset G,
          if e ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
            edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) e
          else 0 := fun rec _ ↦ by
    rw [ballVolPrime_eq_sum, sum_edgesFinset_restrictGraph_eq]
  have hsum_eq :
      (recs.map (fun rec ↦
          ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a))).sum =
        (recs.map (fun rec ↦ ∑ e ∈ edgesFinset G,
          if e ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
            edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) e
          else 0)).sum := by
    congr 1
    exact List.map_congr_left hrew
  rw [hsum_eq, list_sum_map_finset_sum, edgeVol_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
    have hcl_nn : 0 ≤ c s(u, v) * l s(u, v) := mul_nonneg (hc.apply he) (hl.apply he)
    let pred : Phase2Record W → Bool := fun rec ↦
      decide (u ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a) ∨
        v ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a))
    have hterm_le : ∀ rec : Phase2Record W,
        (if s(u, v) ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
          edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) s(u, v)
        else 0) ≤ if pred rec then c s(u, v) * l s(u, v) else 0 := by
      intro rec
      split_ifs with h1 h2 h2
      · rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at h1
        exact (edgeVolContrib_nonneg_and_le (hc.restrictGraph _) (hl.restrictGraph _)
          rec.coreRem (b - a) h1).2
      · have hnot : ¬ (u ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a) ∨
            v ∈ ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem (b - a)) := by
          simpa [pred] using h2
        push Not at hnot
        rw [edgeVolContrib_eq_zero_of_not_mem_ball hnot.1 hnot.2]
      · exact hcl_nn
      · exact le_rfl
    have hlist_le : ∀ (L : List (Phase2Record W)),
        (L.map (fun rec ↦
          if s(u, v) ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
            edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) s(u, v)
          else 0)).sum ≤ ((L.filter pred).length : ℝ) * (c s(u, v) * l s(u, v)) := by
      intro L
      induction L with
      | nil => simp
      | cons rec tl ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have h1 := hterm_le rec
        cases hp : pred rec <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
        · linarith
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
    have hcard_le : ((recs.filter pred).length : ℝ) ≤ ((2 * r ^ 3 + 2 * r : ℕ) : ℝ) := by
      exact_mod_cast card_phase2_ball_containing_edge_le hc hl ha hba u v
    calc
      (recs.map (fun rec ↦
        if s(u, v) ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
          edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) s(u, v)
        else 0)).sum
        ≤ ((recs.filter pred).length : ℝ) * (c s(u, v) * l s(u, v)) := hlist_le recs
      _ ≤ ((2 * r ^ 3 + 2 * r : ℕ) : ℝ) * (c s(u, v) * l s(u, v)) :=
          mul_le_mul_of_nonneg_right hcard_le hcl_nn

/-- **Disjointness of realized Phase 2 ball volumes (`main.tex:1061`)**: every edge contributes to
at most one term `Vol'_{G_i}(R'_i, t_i)`, so their sum is at most `edgeVol G c l`. -/
theorem phase2_sum_ballVolPrime_radius_le {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ((phase2Records W c l a b).map (fun rec ↦
        ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius)).sum ≤
      edgeVol G c l := by
  classical
  by_cases hr : 1 ≤ r
  · set recs := phase2Records W c l a b
    obtain ⟨_, _, hmem, hpw, _, _⟩ :=
      phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ
    have hrew : ∀ rec ∈ recs,
        ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius =
          ∑ e ∈ edgesFinset G,
            if e ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
              edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius e
            else 0 := fun rec _ ↦ by
      rw [ballVolPrime_eq_sum, sum_edgesFinset_restrictGraph_eq]
    have hsum_eq :
        (recs.map (fun rec ↦
            ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius)).sum =
          (recs.map (fun rec ↦ ∑ e ∈ edgesFinset G,
            if e ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
              edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius e
            else 0)).sum := by
      congr 1; exact List.map_congr_left hrew
    rw [hsum_eq, list_sum_map_finset_sum, edgeVol_eq_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
      have hcl_nn : 0 ≤ c s(u, v) * l s(u, v) := mul_nonneg (hc.apply he) (hl.apply he)
      -- General list bound: if `L` satisfies the `Pairwise` removal invariant, the sum of
      -- `edgeVolContrib` for edge `s(u, v)` over `L` is at most `c s(u, v) * l s(u, v)`.
      have haux : ∀ (L : List (Phase2Record W)),
          (∀ rec ∈ L,
            rec.comp = ball (restrictGraph G (rec.rem : Set V)) l rec.coreRem rec.radius) →
          L.Pairwise (fun rec₁ rec₂ ↦ ∀ w ∈ rec₂.rem, w ∈ rec₁.rem ∧ w ∉ rec₁.comp) →
          (L.map (fun rec ↦
            if s(u, v) ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
              edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius s(u, v)
            else 0)).sum ≤ c s(u, v) * l s(u, v) := by
        intro L
        induction L with
        | nil => intro _ _; simpa using hcl_nn
        | cons rec tl ih =>
          intro hcompL hpwL
          rw [List.pairwise_cons] at hpwL
          simp only [List.map_cons, List.sum_cons]
          have hcomp0 := hcompL rec (List.mem_cons_self ..)
          by_cases hhit : u ∈ rec.comp ∨ v ∈ rec.comp
          · -- After `rec`, at least one of `u, v` is removed, so all `tl` terms vanish!
            have htl_zero : (tl.map (fun rec' ↦
                if s(u, v) ∈ edgesFinset (restrictGraph G (rec'.rem : Set V)) then
                  edgeVolContrib (restrictGraph G (rec'.rem : Set V)) c l
                    rec'.coreRem rec'.radius s(u, v)
                else 0)).sum = 0 := by
              refine List.sum_eq_zero fun x hx ↦ ?_
              rw [List.mem_map] at hx
              obtain ⟨rec', hrec', rfl⟩ := hx
              have hnot_in : s(u, v) ∉ edgesFinset (restrictGraph G (rec'.rem : Set V)) := by
                intro hmemE
                rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet, restrictGraph_adj] at hmemE
                have hsub := hpwL.1 rec' hrec'
                rcases hhit with hu | hv
                · exact (hsub u hmemE.1).2 hu
                · exact (hsub v hmemE.2.1).2 hv
              simp [hnot_in]
            rw [htl_zero, add_zero]
            split_ifs with hmemE
            · rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at hmemE
              exact (edgeVolContrib_nonneg_and_le (hc.restrictGraph _) (hl.restrictGraph _)
                rec.coreRem rec.radius hmemE).2
            · exact hcl_nn
          · -- Neither endpoint lies in `rec.comp`, so `rec` contributes `0`!
            push Not at hhit
            have hrec_zero : (if s(u, v) ∈ edgesFinset (restrictGraph G (rec.rem : Set V)) then
                edgeVolContrib (restrictGraph G (rec.rem : Set V)) c l
                  rec.coreRem rec.radius s(u, v)
              else 0) = 0 := by
              split_ifs
              · rw [hcomp0] at hhit
                exact edgeVolContrib_eq_zero_of_not_mem_ball hhit.1 hhit.2
              · rfl
            rw [hrec_zero, zero_add]
            exact ih (fun r' hr' ↦ hcompL r' (List.mem_cons_of_mem _ hr')) hpwL.2
      exact haux recs (fun rec hrec ↦ (hmem rec hrec).2.2.2.1) hpw
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [phase2Records_eq_nil_of_zero hl ha]
    simpa using edgeVol_nonneg hc hl

/-- Elementary logarithm bound `ln (1 + 2 r^3 + 2 r) ≤ 8 * ln (r + 1)` (`main.tex:1053-1054`). -/
private theorem log_one_add_two_cube_add_two_le (r : ℕ) :
    Real.log (1 + ((2 * r ^ 3 + 2 * r : ℕ) : ℝ)) ≤ 8 * Real.log ((r : ℝ) + 1) := by
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  push_cast
  have hpoly : 1 + (2 * (r : ℝ) ^ 3 + 2 * (r : ℝ)) ≤ ((r : ℝ) + 1) ^ (4 : ℕ) := by
    nlinarith [sq_nonneg (r : ℝ), sq_nonneg ((r : ℝ) ^ 2)]
  have h1 : Real.log (1 + (2 * (r : ℝ) ^ 3 + 2 * (r : ℝ))) ≤
      Real.log (((r : ℝ) + 1) ^ (4 : ℕ)) :=
    Real.log_le_log (by positivity) hpoly
  rw [Real.log_pow] at h1
  have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
  push_cast at h1
  linarith

/-- **Lemma 22 (`lemma:phase_2_bound_weight`, `main.tex:992-1062`)**: when `b = 2 * a > 0`, the
total capacity of the Phase 2 cut edges `X₂ = phase2Cut W c l a b` is at most
`(16 / a) * ln(r + 1) * F*`, where `F* = edgeVol G c l`. -/
theorem phase2_cut_weight_le {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 < a) (hba : b = 2 * a) :
    cutCap c (phase2Cut W c l a b) ≤ (16 / a) * Real.log (r + 1) * edgeVol G c l := by
  classical
  have hF_nn : 0 ≤ edgeVol G c l := edgeVol_nonneg hc hl
  have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
  by_cases hr : 1 ≤ r
  · have hab : a < b := by linarith
    set recs := phase2Records W c l a b
    obtain ⟨_, _, hmem, _, _, _⟩ :=
      phase2RunAux_spec W hc hl hab hr (phase2CoreOrder W l a) Finset.univ
    -- First bound `cutCap c (phase2Cut)` by the sum of per-step `cutCap c rec.cutEdges`.
    have hcap_fold : ∀ (L : List (Phase2Record W)) (init : Finset (Sym2 V)),
        (∀ e ∈ init, 0 ≤ c e) →
        (∀ rec ∈ L, ∀ e ∈ rec.cutEdges, 0 ≤ c e) →
        cutCap c (L.foldl (fun acc rec ↦ acc ∪ rec.cutEdges) init) ≤
          cutCap c init + (L.map (fun rec ↦ cutCap c rec.cutEdges)).sum := by
      intro L
      induction L with
      | nil => intro init _ _; simp
      | cons rec tl ih =>
        intro init hinit hL
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hrec_nn := hL rec (List.mem_cons_self ..)
        have htl_nn : ∀ r' ∈ tl, ∀ e ∈ r'.cutEdges, 0 ≤ c e :=
          fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr')
        have hunion_nn : ∀ e ∈ init ∪ rec.cutEdges, 0 ≤ c e := by
          intro e he
          rcases Finset.mem_union.mp he with h | h
          · exact hinit e h
          · exact hrec_nn e h
        have h1 := ih (init ∪ rec.cutEdges) hunion_nn htl_nn
        have h2 := cutCap_union_le (c := c) (E₁ := init) (E₂ := rec.cutEdges) hunion_nn
        linarith
    have hrecs_c_nn : ∀ rec ∈ recs, ∀ e ∈ rec.cutEdges, 0 ≤ c e := by
      intro rec hrec e he
      have heG : e ∈ G.edgeSet :=
        phase2Cut_subset_edgeSet hc hl ha.le hab (mem_phase2Cut_iff.mpr ⟨rec, hrec, he⟩)
      induction e using Sym2.ind with
      | _ u v => exact hc.apply heG
    have hcut_sum : cutCap c (phase2Cut W c l a b) ≤
        (recs.map (fun rec ↦ cutCap c rec.cutEdges)).sum := by
      have h0 := hcap_fold recs ∅ (fun _ h ↦ by cases h) hrecs_c_nn
      simpa [phase2Cut, cutCap_eq_sum] using h0
    -- Bound each step using `phase2Radius_spec`.
    set h : ℝ := ((2 * r ^ 3 + 2 * r : ℕ) : ℝ)
    have hh_pos : 0 < h := by
      have hnat : 0 < 2 * r ^ 3 + 2 * r := by
        have : 1 ≤ r ^ 3 := one_le_pow₀ hr
        omega
      change (0 : ℝ) < ((2 * r ^ 3 + 2 * r : ℕ) : ℝ)
      exact_mod_cast hnat
    have hstep_le : ∀ rec ∈ recs,
        cutCap c rec.cutEdges ≤
          (1 / a) * Real.log (1 + h) *
            (ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) / h +
              ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius) := by
      intro rec hrec
      obtain ⟨_, hcr, hrad_eq, hcomp_eq, hcut_eq, _, _, _⟩ := hmem rec hrec
      have hspec := phase2Radius_spec hc hl rec.rem rec.core.verts hab hr
      have hcut_eq' : cutCap c rec.cutEdges =
          ballCutCap (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius := by
        rw [hcut_eq, hcomp_eq, ballCutCap_eq]
      rw [hcut_eq', hcr, hrad_eq]
      have hba' : b - a = a := by linarith
      simpa only [hba'] using hspec.2.2
    have hlist_step :
        (recs.map (fun rec ↦ cutCap c rec.cutEdges)).sum ≤
          (1 / a) * Real.log (1 + h) *
            ((recs.map (fun rec ↦
                ballVolPrime (restrictGraph G (rec.rem : Set V)) c l
                  rec.coreRem (b - a))).sum / h +
              (recs.map (fun rec ↦
                ballVolPrime (restrictGraph G (rec.rem : Set V)) c l
                  rec.coreRem rec.radius)).sum) := by
      have haux : ∀ (L : List (Phase2Record W)),
          (∀ rec ∈ L, cutCap c rec.cutEdges ≤
            (1 / a) * Real.log (1 + h) *
              (ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a) / h +
                ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius)) →
          (L.map (fun rec ↦ cutCap c rec.cutEdges)).sum ≤
            (1 / a) * Real.log (1 + h) *
              ((L.map (fun rec ↦
                  ballVolPrime (restrictGraph G (rec.rem : Set V)) c l
                    rec.coreRem (b - a))).sum / h +
                (L.map (fun rec ↦
                  ballVolPrime (restrictGraph G (rec.rem : Set V)) c l
                    rec.coreRem rec.radius)).sum) := by
        intro L
        induction L with
        | nil => simp
        | cons rec tl ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons]
          have h1 := hL rec (List.mem_cons_self ..)
          have h2 := ih (fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr'))
          rw [add_div]
          linarith
      exact haux recs hstep_le
    -- Apply Claim 22 and disjointness of realized ball volumes.
    have hclaim22 :
        (recs.map (fun rec ↦
            ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem (b - a))).sum / h ≤
          edgeVol G c l := by
      rw [div_le_iff₀ hh_pos, mul_comm]
      exact phase2_sum_ballVolPrime_le hc hl ha hba
    have hdisj_vol :
        (recs.map (fun rec ↦
            ballVolPrime (restrictGraph G (rec.rem : Set V)) c l rec.coreRem rec.radius)).sum ≤
          edgeVol G c l :=
      phase2_sum_ballVolPrime_radius_le hc hl ha.le hab
    have hlog_nn' : 0 ≤ Real.log (1 + h) := Real.log_nonneg (by linarith)
    have hlog_bound : Real.log (1 + h) ≤ 8 * Real.log ((r : ℝ) + 1) :=
      log_one_add_two_cube_add_two_le r
    calc
      cutCap c (phase2Cut W c l a b)
        ≤ (recs.map (fun rec ↦ cutCap c rec.cutEdges)).sum := hcut_sum
      _ ≤ (1 / a) * Real.log (1 + h) *
            ((recs.map (fun rec ↦
                ballVolPrime (restrictGraph G (rec.rem : Set V)) c l
                  rec.coreRem (b - a))).sum / h +
              (recs.map (fun rec ↦
                ballVolPrime (restrictGraph G (rec.rem : Set V)) c l
                  rec.coreRem rec.radius)).sum) :=
          hlist_step
      _ ≤ (1 / a) * Real.log (1 + h) * (edgeVol G c l + edgeVol G c l) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hclaim22 hdisj_vol) (by positivity)
      _ ≤ (1 / a) * (8 * Real.log ((r : ℝ) + 1)) * (edgeVol G c l + edgeVol G c l) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact mul_le_mul_of_nonneg_left hlog_bound (by positivity)
      _ = (16 / a) * Real.log (r + 1) * edgeVol G c l := by ring
  · have hr0 : r = 0 := by omega
    subst hr0
    have hcut0 : phase2Cut W c l a b = ∅ := by
      simp [phase2Cut, phase2Records_eq_nil_of_zero hl ha.le]
    rw [hcut0, cutCap_eq_sum, Finset.sum_empty]
    positivity

end Phase2CutBound

section Phase3AndTheorem6

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

/-- Helper: sum of `edgeVol (restrictGraph G S)` over pairwise disjoint vertex subsets `S` is at
most `edgeVol G c l`. -/
private theorem sum_edgeVol_restrictGraph_le {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) :
    ∀ (L : List (Finset V)),
      L.Pairwise Disjoint →
      (L.map (fun (S : Finset V) ↦ edgeVol (restrictGraph G (S : Set V)) c l)).sum ≤
        edgeVol G c l := by
  classical
  intro L hpw
  have hsum_eq :
      (L.map (fun (S : Finset V) ↦ edgeVol (restrictGraph G (S : Set V)) c l)).sum =
      ∑ e ∈ edgesFinset G,
        (L.map (fun (S : Finset V) ↦
          if e ∈ edgesFinset (restrictGraph G (S : Set V)) then c e * l e else 0)).sum := by
    rw [← list_sum_map_finset_sum]
    congr 1
    refine List.map_congr_left fun S _ ↦ ?_
    rw [edgeVol_eq_sum, sum_edgesFinset_restrictGraph_eq]
  rw [hsum_eq, edgeVol_eq_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
    have hcl_nn : 0 ≤ c s(u, v) * l s(u, v) := mul_nonneg (hc.apply he) (hl.apply he)
    clear hsum_eq
    induction L with
    | nil => simpa using hcl_nn
    | cons S tl ih =>
      rw [List.pairwise_cons] at hpw
      simp only [List.map_cons, List.sum_cons]
      by_cases hmem : s(u, v) ∈ edgesFinset (restrictGraph G (S : Set V))
      · simp only [hmem, ↓reduceIte]
        have huS : u ∈ S := (restrictGraph_adj.mp (mem_edgesFinset_iff.mp hmem)).1
        have htl_zero : (tl.map (fun (S' : Finset V) ↦
            if s(u, v) ∈ edgesFinset (restrictGraph G (S' : Set V)) then
              c s(u, v) * l s(u, v)
            else 0)).sum = 0 := by
          refine List.sum_eq_zero fun x hx ↦ ?_
          rw [List.mem_map] at hx
          obtain ⟨S', hS', rfl⟩ := hx
          have hnot : s(u, v) ∉ edgesFinset (restrictGraph G (S' : Set V)) := by
            intro h'
            have huS' : u ∈ S' := (restrictGraph_adj.mp (mem_edgesFinset_iff.mp h')).1
            exact Finset.disjoint_left.mp (hpw.1 S' hS') huS huS'
          simp [hnot]
        rw [htl_zero, add_zero]
      · simp only [hmem, ↓reduceIte, zero_add]
        exact ih hpw.2

/-- **Lemma 13 (`lem:smalldiameterdecomp`, `main.tex:597-605`)**: combining the Phase 2 cut
`X₂ = phase2Cut W c l a b` with any family of per-component Phase 3 cuts `Xrec` whose union `X₃`
lies inside `G.edgeSet` and guarantees `weightedDist G l u v < 1` within every component
`G[rec.comp] \ Xrec rec` produces a small-diameter decomposition `X₂ ∪ X₃` of `G`. -/
theorem phase23_isSmallDiameterDecomp {W : WidthDecomposition G r} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (Xrec : Phase2Record W → Finset (Sym2 V)) (X₃ : Finset (Sym2 V))
    (hX₃_sub : (X₃ : Set (Sym2 V)) ⊆ G.edgeSet)
    (hXrec_mem : ∀ rec ∈ phase2Records W c l a b, Xrec rec ⊆ X₃)
    (hXrec_diam : ∀ rec ∈ phase2Records W c l a b, ∀ u v : V,
      ((restrictGraph G (rec.comp : Set V)).deleteEdges (Xrec rec : Set (Sym2 V))).Reachable u v →
      u ∈ rec.comp → weightedDist G l u v < (1 : WithTop ℝ)) :
    IsSmallDiameterDecomp G l (by classical exact phase2Cut W c l a b ∪ X₃) := by
  classical
  set X₂ := phase2Cut W c l a b
  obtain ⟨_, hpart⟩ := phase2_partition (W := W) hc hl ha hab
  have hX₂_sub : (X₂ : Set (Sym2 V)) ⊆ G.edgeSet := phase2Cut_subset_edgeSet hc hl ha hab
  refine isSmallDiameterDecomp_iff.mpr ⟨?_, fun u v hreach ↦ ?_⟩
  · intro e he
    rw [Finset.mem_coe, Finset.mem_union] at he
    rcases he with he | he
    · exact hX₂_sub he
    · exact hX₃_sub he
  · obtain ⟨rec, ⟨hrec, hu_comp⟩, _⟩ := hpart u
    obtain ⟨p⟩ := hreach
    have hwalk_lift : ∀ {x y : V}
        (q : (G.deleteEdges ((X₂ ∪ X₃ : Finset (Sym2 V)) : Set (Sym2 V))).Walk x y),
        x ∈ rec.comp →
        ((restrictGraph G (rec.comp : Set V)).deleteEdges
          (Xrec rec : Set (Sym2 V))).Walk x y := by
      intro x y q
      induction q with
      | nil => intro _; exact Walk.nil
      | cons hadj rest ih =>
        rename_i x₁ y₁ z₁
        intro hx
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hy : y₁ ∈ rec.comp := by
          obtain ⟨recY, ⟨hrecY, hyY⟩, _⟩ := hpart y₁
          by_cases hsame : rec = recY
          · exact hsame ▸ hyY
          · exfalso
            have hinX₂ : s(x₁, y₁) ∈ X₂ :=
              adj_mem_phase2Cut_of_ne_comp hc hl ha hab hrec hrecY hsame hadj.1 hx hyY
            exact hadj.2 (Finset.mem_coe.mpr (Finset.mem_union_left X₃ hinX₂))
        have hadj' : ((restrictGraph G (rec.comp : Set V)).deleteEdges
            (Xrec rec : Set (Sym2 V))).Adj x₁ y₁ := by
          rw [SimpleGraph.deleteEdges_adj, restrictGraph_adj]
          refine ⟨⟨hx, hy, hadj.1⟩, fun hmem ↦ hadj.2 ?_⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_right X₂ (hXrec_mem rec hrec hmem))
        exact Walk.cons hadj' (ih hy)
    exact hXrec_diam rec hrec u v ⟨hwalk_lift p hu_comp⟩ hu_comp

/-- **Phase 3 & Theorem 6 (`Theorem: main`, `main.tex:390-392, 585-605, 1063-1070`)**: given a
width-`r` decomposition `W`, combining the Phase 2 cut `X₂` (at `a = 1/8, b = 1/4`) with
per-component Phase 3 cuts `X₃` produced by `exists_sdd_on_subset_of_near_set` yields a
small-diameter decomposition `E' = X₂ ∪ X₃` of total capacity at most `136 * ln(r + 1) * F`. -/
theorem exists_sdd_of_widthDecomposition (W : WidthDecomposition G r) {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) :
    ∃ E' : Finset (Sym2 V),
      IsSmallDiameterDecomp G l E' ∧
      cutCap c E' ≤ 136 * Real.log (r + 1) * edgeVol G c l := by
  classical
  set a : ℝ := 1 / 8
  set b : ℝ := 1 / 4
  have ha : 0 < a := by norm_num [a]
  have hab : a < b := by norm_num [a, b]
  have hba : b = 2 * a := by norm_num [a, b]
  set recs := phase2Records W c l a b
  set X₂ := phase2Cut W c l a b
  obtain ⟨hpw_disj, _⟩ := phase2_partition (W := W) hc hl ha.le hab
  -- For each Phase 2 component `rec`, construct its Phase 3 cut `X(rec)` via repaired Lemma 4.
  have hphase3_each : ∀ rec : Phase2Record W, rec ∈ recs →
      ∃ Erec : Finset (Sym2 V),
        (Erec : Set (Sym2 V)) ⊆ (restrictGraph G (rec.comp : Set V)).edgeSet ∧
        (∀ u v : V,
          ((restrictGraph G (rec.comp : Set V)).deleteEdges (Erec : Set (Sym2 V))).Reachable u v →
          u ∈ rec.comp → weightedDist G l u v < (1 : WithTop ℝ)) ∧
        cutCap c Erec ≤
          8 * Real.log (r + 1) * edgeVol (restrictGraph G (rec.comp : Set V)) c l := by
    intro rec hrec
    have hR : rec.core ∈ phase1Cores W l a :=
      core_mem_phase1Cores_of_mem_phase2Records hc hl ha.le hab hrec
    have hcard : rec.core.center.card ≤ r :=
      (Finset.card_le_card (center_subset_bag hl ha.le hR).2).trans
        (W.card_bag_le rec.core.centerBag)
    have hnear : ∀ u ∈ rec.comp, setDist G l rec.core.center u ≤ ((1 / 4 : ℝ) : WithTop ℝ) :=
      fun u hu ↦ phase2_near_center hc hl ha.le hab hrec hu
    exact exists_sdd_on_subset_of_near_set hc hl rec.comp rec.core.center hcard hnear
  let Xrec : Phase2Record W → Finset (Sym2 V) := fun rec ↦
    if h : rec ∈ recs then (hphase3_each rec h).choose else ∅
  have hXrec_spec : ∀ rec (hrec : rec ∈ recs),
      (Xrec rec : Set (Sym2 V)) ⊆ (restrictGraph G (rec.comp : Set V)).edgeSet ∧
      (∀ u v : V,
        ((restrictGraph G (rec.comp : Set V)).deleteEdges (Xrec rec : Set (Sym2 V))).Reachable u v →
        u ∈ rec.comp → weightedDist G l u v < (1 : WithTop ℝ)) ∧
      cutCap c (Xrec rec) ≤
        8 * Real.log (r + 1) * edgeVol (restrictGraph G (rec.comp : Set V)) c l := by
    intro rec hrec
    simpa only [Xrec, hrec, ↓reduceDIte] using (hphase3_each rec hrec).choose_spec
  let X₃ : Finset (Sym2 V) := recs.foldl (fun acc rec ↦ acc ∪ Xrec rec) ∅
  have hmem_X₃ : ∀ e : Sym2 V, e ∈ X₃ ↔ ∃ rec ∈ recs, e ∈ Xrec rec := by
    intro e
    have haux : ∀ (L : List (Phase2Record W)) (init : Finset (Sym2 V)),
        e ∈ L.foldl (fun acc rec ↦ acc ∪ Xrec rec) init ↔
          e ∈ init ∨ ∃ rec ∈ L, e ∈ Xrec rec := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons rec tl ih =>
        intro init
        simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
        constructor
        · rintro ((h | h) | ⟨r', hr', he⟩)
          · exact Or.inl h
          · exact Or.inr ⟨rec, Or.inl rfl, h⟩
          · exact Or.inr ⟨r', Or.inr hr', he⟩
        · rintro (h | ⟨r', rfl | hr', he⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr he)
          · exact Or.inr ⟨r', hr', he⟩
    simpa [X₃] using haux recs ∅
  have hX₃_sub_G : (X₃ : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rw [Finset.mem_coe, hmem_X₃] at he
    obtain ⟨rec, hrec, heR⟩ := he
    have he' := (hXrec_spec rec hrec).1 heR
    induction e using Sym2.ind with
    | _ u v => exact (restrictGraph_adj.mp he').2.2
  have hX₂_sub_G : (X₂ : Set (Sym2 V)) ⊆ G.edgeSet := phase2Cut_subset_edgeSet hc hl ha.le hab
  refine ⟨X₂ ∪ X₃, ?_, ?_⟩
  · exact phase23_isSmallDiameterDecomp hc hl ha.le hab Xrec X₃ hX₃_sub_G
      (fun rec hrec e he ↦ (hmem_X₃ e).mpr ⟨rec, hrec, he⟩)
      (fun rec hrec ↦ (hXrec_spec rec hrec).2.1)
  · -- Bound `cutCap c (X₂ ∪ X₃) ≤ 128 * ln(r + 1) * F + 8 * ln(r + 1) * F = 136 * ln(r + 1) * F`.
    have hX₂_cap : cutCap c X₂ ≤ 128 * Real.log (r + 1) * edgeVol G c l := by
      have h21 := phase2_cut_weight_le (W := W) hc hl ha hba
      have h16 : (16 : ℝ) / a = 128 := by norm_num [a]
      rwa [h16] at h21
    have hX₃_cap : cutCap c X₃ ≤ 8 * Real.log (r + 1) * edgeVol G c l := by
      have hcap_fold : ∀ (L : List (Phase2Record W)) (init : Finset (Sym2 V)),
          (∀ e ∈ init, 0 ≤ c e) →
          (∀ rec ∈ L, ∀ e ∈ Xrec rec, 0 ≤ c e) →
          cutCap c (L.foldl (fun acc rec ↦ acc ∪ Xrec rec) init) ≤
            cutCap c init + (L.map (fun rec ↦ cutCap c (Xrec rec))).sum := by
        intro L
        induction L with
        | nil => intro init _ _; simp
        | cons rec tl ih =>
          intro init hinit hL
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have hrec_nn := hL rec (List.mem_cons_self ..)
          have htl_nn : ∀ r' ∈ tl, ∀ e ∈ Xrec r', 0 ≤ c e :=
            fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr')
          have hunion_nn : ∀ e ∈ init ∪ Xrec rec, 0 ≤ c e := by
            intro e he
            rcases Finset.mem_union.mp he with h | h
            · exact hinit e h
            · exact hrec_nn e h
          have h1 := ih (init ∪ Xrec rec) hunion_nn htl_nn
          have h2 := cutCap_union_le (c := c) (E₁ := init) (E₂ := Xrec rec) hunion_nn
          linarith
      have hXrec_c_nn : ∀ rec ∈ recs, ∀ e ∈ Xrec rec, 0 ≤ c e := by
        intro rec hrec e he
        have heG : e ∈ G.edgeSet := hX₃_sub_G ((hmem_X₃ e).mpr ⟨rec, hrec, he⟩)
        induction e using Sym2.ind with
        | _ u v => exact hc.apply heG
      have hfold_bound : cutCap c X₃ ≤ (recs.map (fun rec ↦ cutCap c (Xrec rec))).sum := by
        have h0 := hcap_fold recs ∅ (fun _ h ↦ by cases h) hXrec_c_nn
        simpa [X₃, cutCap_eq_sum] using h0
      have hmap_le : ∀ (L : List (Phase2Record W)),
          (∀ rec ∈ L, cutCap c (Xrec rec) ≤
            8 * Real.log (r + 1) * edgeVol (restrictGraph G (rec.comp : Set V)) c l) →
          (L.map (fun rec ↦ cutCap c (Xrec rec))).sum ≤
            8 * Real.log (r + 1) *
              (L.map (fun rec ↦ edgeVol (restrictGraph G (rec.comp : Set V)) c l)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons rec tl ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons]
          have h1 := hL rec (List.mem_cons_self ..)
          have h2 := ih (fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr'))
          linarith
      have hpw_comp : (recs.map Phase2Record.comp).Pairwise Disjoint := by
        rwa [List.pairwise_map]
      have hvol_sum_le :
          (recs.map (fun rec ↦ edgeVol (restrictGraph G (rec.comp : Set V)) c l)).sum ≤
            edgeVol G c l := by
        have h := sum_edgeVol_restrictGraph_le hc hl (recs.map Phase2Record.comp) hpw_comp
        simpa [List.map_map, Function.comp_def] using h
      have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
      calc
        cutCap c X₃ ≤ (recs.map (fun rec ↦ cutCap c (Xrec rec))).sum := hfold_bound
        _ ≤ 8 * Real.log (r + 1) *
              (recs.map (fun rec ↦ edgeVol (restrictGraph G (rec.comp : Set V)) c l)).sum :=
            hmap_le recs (fun rec hrec ↦ (hXrec_spec rec hrec).2.2)
        _ ≤ 8 * Real.log (r + 1) * edgeVol G c l :=
            mul_le_mul_of_nonneg_left hvol_sum_le (by positivity)
    have hunion_c_nn : ∀ e ∈ X₂ ∪ X₃, 0 ≤ c e := by
      intro e he
      have heG : e ∈ G.edgeSet := by
        rcases Finset.mem_union.mp he with h | h
        · exact hX₂_sub_G h
        · exact hX₃_sub_G h
      induction e using Sym2.ind with
      | _ u v => exact hc.apply heG
    calc
      cutCap c (X₂ ∪ X₃) ≤ cutCap c X₂ + cutCap c X₃ := cutCap_union_le hunion_c_nn
      _ ≤ 128 * Real.log (r + 1) * edgeVol G c l + 8 * Real.log (r + 1) * edgeVol G c l :=
          add_le_add hX₂_cap hX₃_cap
      _ = 136 * Real.log (r + 1) * edgeVol G c l := by ring

/-- **Theorem 6 (`Theorem: main`, `main.tex:390-392, 1063-1070`)**: every finite graph `G` of width
at most `r` with nonnegative edge capacities `c` and edge lengths `l` admits a small-diameter
decomposition `E'` of total capacity at most `136 * ln(r + 1) * ∑_{e ∈ E} c(e) l(e)`. -/
theorem exists_sdd_of_width_le {G : SimpleGraph V} {c l : Sym2 V → ℝ} {r : ℕ}
    (hW : HasWidthLe G r) (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) :
    ∃ E' : Finset (Sym2 V),
      IsSmallDiameterDecomp G l E' ∧
      cutCap c E' ≤ 136 * Real.log (r + 1) * edgeVol G c l := by
  obtain ⟨W⟩ := hasWidthLe_iff.mp hW
  exact exists_sdd_of_widthDecomposition W hc hl

end Phase3AndTheorem6

end

end Papers.arxiv_2211_06267
