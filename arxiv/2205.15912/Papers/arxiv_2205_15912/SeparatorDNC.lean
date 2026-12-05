module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15912.RandDNC
public import Papers.arxiv_2205_15912.Subroutines

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separator Divide-and-Conquer Framework for `GET-EDGES` and `GET-EDGES-OPTIMIZED`

This module formalizes the generic separator-driven recursive tree-edge algorithm shared by
Section 4 (`GET-EDGES`, L293–L334) and Section 5 (`GET-EDGES-OPTIMIZED`, L484–L519) of
*Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`):

- **`mapEdgesChildrenProg` & `getEdgesWithSepProg`**: recursive edge-finding scheme parameterized
  by a randomized separator oracle `findSep`.
- **`treeEdges_decomposition`**: exact order-theoretic disjoint partition of `treeEdges H` around
  any separator `c ∈ H`.
- **`getEdgesWithSepProg_correct`**: probability-1 termination and exact duplicate-free output of
  `treeEdges H` for any pseudo-centroid separator oracle.
- **`getEdgesWithSepProg_time_le`**: worst-case expected time and query bound via
  `randomised_dnc_family_ennreal` (Appendix A, L609–L614).
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal BigOperators
open Cslib

section SeparatorEdgesFramework

/-- Recursively solve child subtrees `Xs` and attach edges `(c, GET-ROOT(X))`
(Section 4 L310–L313, Section 5 L510–L513). -/
def mapEdgesChildrenProg {α : Type} (rec : List α → RandProg α (List (α × α))) (c : α) :
    List (List α) → RandProg α (List (α × α))
  | [] => .pure []
  | X :: Xs =>
    (rec X).bind fun eX ↦
      (RandProg.ofFreeM (getRootProg X)).bind fun oroot ↦
        (mapEdgesChildrenProg rec c Xs).bind fun eRest ↦
          .pure (Option.elim oroot (eX ++ eRest) fun r ↦ (c, r) :: (eX ++ eRest))

/-- Generic separator-based recursive tree-edge algorithm (unifying `GET-EDGES` L293–L319 and
`GET-EDGES-OPTIMIZED` L493–L519 via separator oracle `findSep`). -/
def getEdgesWithSepProg {α : Type} [DecidableEq α]
    (findSep : ∀ (ys : List α), ys ≠ [] → RandProg α α) :
    ℕ → List α → RandProg α (List (α × α))
  | 0, _ => .pure []
  | fuel + 1, xs =>
    if hlen : xs.length ≤ 1 then .pure []
    else
      have hne : xs ≠ [] := fun h ↦ by simp [h] at hlen
      (findSep xs hne).bind fun c ↦
        (RandProg.ofFreeM (getSubtreesOfChildrenProg c xs)).bind fun chi ↦
          (RandProg.ofFreeM (partitionSubtreeProg c xs)).bind fun pair ↦
            let Y := pair.2
            (getEdgesWithSepProg findSep fuel Y).bind fun eY ↦
              (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel) c chi).bind fun eChi ↦
                if Y.isEmpty then .pure (eY ++ eChi)
                else
                  (RandProg.ofFreeM (findParentProg c Y)).bind fun op ↦
                    .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi))

/-- Pure order-theoretic edge decomposition around any node `c ∈ H` in a finite tree poset `H`:
every edge `(u, v) ∈ treeEdges H` belongs to exactly one of:
1. `treeEdges (H \ subtree H c)`
2. `treeEdges (subtree H x)` for a unique `x ∈ children H c`
3. `(c, x)` for a unique `x ∈ children H c`
4. `(p, c)` where `p` is the unique parent of `c` in `H` (iff `H \ subtree H c ≠ ∅`). -/
theorem treeEdges_decomposition {α : Type*} [PartialOrder α] [DecidableEq α]
    (hT : IsTreePoset α) {H : Finset α} {c : α} (hcH : c ∈ H) {u v : α} :
    (u, v) ∈ treeEdges H ↔
      (u, v) ∈ treeEdges (H \ subtree H c) ∨
      (∃ x ∈ children H c, (u, v) ∈ treeEdges (subtree H x)) ∨
      (u = c ∧ v ∈ children H c) ∨
      (v = c ∧ IsChildIn H u c) := by
  have hYconv : IsConvexIn H (H \ subtree H c) :=
    (sdiff_subtree_isUpwardClosedIn H c).isConvexIn
  constructor
  · intro huv
    have hch : IsChildIn H u v := mem_treeEdges_iff.mp huv
    by_cases hu : u ∈ subtree H c
    · have hule : u ≤ c := (mem_subtree.mp hu).2
      rcases eq_or_lt_of_le hule with rfl | hult
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, mem_children_iff.mpr hch⟩))
      · obtain ⟨x, ⟨hxch, hux⟩, _⟩ := hT.existsUnique_child_ge hcH hch.1 hult
        have hvx : v ≤ x := le_trans hch.2.2.1.le hux
        have hXconv : IsConvexIn H (subtree H x) := (subtree_isDownwardClosedIn H x).isConvexIn
        refine Or.inr (Or.inl ⟨x, mem_children_iff.mpr hxch, mem_treeEdges_iff.mpr ?_⟩)
        exact (isChildIn_of_isConvexIn hXconv).mpr
          ⟨mem_subtree.mpr ⟨hch.1, hux⟩, mem_subtree.mpr ⟨hch.2.1, hvx⟩, hch⟩
    · by_cases hv : v ∈ subtree H c
      · have hvle : v ≤ c := (mem_subtree.mp hv).2
        have hcu : c < u := by
          rcases hT.le_ancestors_comparable hvle hch.2.2.1.le with hcu' | huc'
          · exact lt_of_le_of_ne hcu' fun hEq ↦ hu (hEq ▸ self_mem_subtree hcH)
          · exact absurd (mem_subtree.mpr ⟨hch.1, huc'⟩) hu
        rcases eq_or_lt_of_le hvle with rfl | hvlt
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hch⟩))
        · exact absurd ⟨hvlt, hcu⟩ (hch.2.2.2 c hcH)
      · refine Or.inl (mem_treeEdges_iff.mpr ?_)
        exact (isChildIn_of_isConvexIn hYconv).mpr
          ⟨Finset.mem_sdiff.mpr ⟨hch.1, hu⟩, Finset.mem_sdiff.mpr ⟨hch.2.1, hv⟩, hch⟩
  · intro h
    rw [mem_treeEdges_iff]
    rcases h with hY | ⟨x, hxch, hX⟩ | ⟨rfl, hvch⟩ | ⟨rfl, hpc⟩
    · exact ((isChildIn_of_isConvexIn hYconv).mp (mem_treeEdges_iff.mp hY)).2.2
    · have hXconv : IsConvexIn H (subtree H x) := (subtree_isDownwardClosedIn H x).isConvexIn
      exact ((isChildIn_of_isConvexIn hXconv).mp (mem_treeEdges_iff.mp hX)).2.2
    · exact mem_children_iff.mp hvch
    · exact hpc

private theorem mapEdgesChildrenProg_spec {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] {H : Finset α} {c : α}
    (rec : List α → RandProg α (List (α × α))) :
    ∀ (Xs : List (List α)),
      (∀ X ∈ Xs, X.Nodup ∧ ∃ x ∈ children H c, X.toFinset = subtree H x) →
      Xs.Pairwise (fun X Y ↦ Disjoint X.toFinset Y.toFinset) →
      (∀ X ∈ Xs, evalDist compOracleFn (rec X) none = 0 ∧
        ∀ e q t, some (e, q, t) ∈ (evalDist compOracleFn (rec X)).support →
          e.Nodup ∧ e.toFinset = treeEdges X.toFinset) →
      evalDist compOracleFn (mapEdgesChildrenProg rec c Xs) none = 0 ∧
      (∀ E q t, some (E, q, t) ∈ (evalDist compOracleFn (mapEdgesChildrenProg rec c Xs)).support →
        E.Nodup ∧
        ∀ e : α × α, e ∈ E ↔
          ∃ X ∈ Xs, e ∈ treeEdges X.toFinset ∨
            (e.1 = c ∧ ∃ x ∈ children H c, X.toFinset = subtree H x ∧ e.2 = x)) ∧
      expectedTime compOracleFn (mapEdgesChildrenProg rec c Xs) ≤
        (Xs.map fun X ↦ expectedTime compOracleFn (rec X) + (X.length : ℝ≥0∞)).sum := by
  intro Xs
  induction Xs with
  | nil =>
    intro _ _ _
    refine ⟨evalDist_pure_none_eq_zero _ _, fun E q t h ↦ ?_, by simp [mapEdgesChildrenProg]⟩
    rw [mapEdgesChildrenProg, evalDist_pure, PMF.mem_support_pure_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    exact ⟨List.nodup_nil, fun e ↦ by simp⟩
  | cons X Xs ih =>
    intro hMem hPw hRec
    obtain ⟨hndX, x, hxch, hXeq⟩ := hMem X (List.mem_cons_self ..)
    have hxH : x ∈ H := (mem_children_iff.mp hxch).2.1
    have hXne : X ≠ [] := by
      intro hnil
      have hxIn : x ∈ X.toFinset := hXeq.symm ▸ self_mem_subtree hxH
      simp [hnil] at hxIn
    obtain ⟨rx, hrxEq, hrxMem, hrxMax⟩ := eval_getRootProg_spec hXne
    have hrx_eq_x : rx = x := by
      have hrx_le : rx ≤ x := (mem_subtree.mp (hXeq ▸ List.mem_toFinset.mpr hrxMem)).2
      rcases eq_or_lt_of_le hrx_le with hEq | hlt
      · exact hEq
      · exact absurd hlt (hrxMax.2 x (hXeq.symm ▸ self_mem_subtree hxH))
    rw [hrx_eq_x] at hrxEq
    have hMem' : ∀ Y ∈ Xs, Y.Nodup ∧ ∃ y ∈ children H c, Y.toFinset = subtree H y :=
      fun Y hY ↦ hMem Y (List.mem_cons_of_mem X hY)
    have hPw' := (List.pairwise_cons.mp hPw).2
    have hDisjX := (List.pairwise_cons.mp hPw).1
    have hRecX := hRec X (List.mem_cons_self ..)
    have hRec' := fun Y hY ↦ hRec Y (List.mem_cons_of_mem X hY)
    obtain ⟨ihNone, ihSup, ihTime⟩ := ih hMem' hPw' hRec'
    refine ⟨?_, ?_, ?_⟩
    · refine evalDist_bind_none_eq_zero _ _ _ hRecX.1 fun eX _ _ _ ↦ ?_
      refine evalDist_bind_none_eq_zero _ _ _ (evalDist_ofFreeM_none_eq_zero _ _)
        fun oroot _ _ _ ↦ ?_
      refine evalDist_bind_none_eq_zero _ _ _ ihNone fun eRest _ _ _ ↦ ?_
      exact evalDist_pure_none_eq_zero _ _
    · intro E q t hsup
      obtain ⟨eX, _, _, _, _, heXsup, h1, _, _⟩ := mem_support_evalDist_bind _ _ _ hsup
      obtain ⟨oroot, _, _, _, _, hrootsup, h2, _, _⟩ := mem_support_evalDist_bind _ _ _ h1
      obtain ⟨eRest, _, _, _, _, hRestsup, h3, _, _⟩ := mem_support_evalDist_bind _ _ _ h2
      obtain ⟨horoot, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hrootsup
      rw [hrxEq] at horoot
      subst horoot
      rw [evalDist_pure, PMF.mem_support_pure_iff] at h3
      simp only [Option.elim_some, Option.some.injEq, Prod.mk.injEq] at h3
      rcases h3 with ⟨rfl, _, _⟩
      obtain ⟨hndeX, heXset⟩ := hRecX.2 _ _ _ heXsup
      obtain ⟨hndeRest, heRestMem⟩ := ihSup _ _ _ hRestsup
      have hmem_eX : ∀ e, e ∈ eX ↔ e ∈ treeEdges X.toFinset := fun e ↦ by
        rw [← List.mem_toFinset, heXset]
      have hdisj_eX_Rest : ∀ e, e ∈ eX → e ∉ eRest := by
        intro e he1 he2
        have hch1 : IsChildIn X.toFinset e.1 e.2 := mem_treeEdges_iff.mp ((hmem_eX e).mp he1)
        obtain ⟨Y, hY, hYe⟩ := (heRestMem e).mp he2
        rcases hYe with hYedge | ⟨hce1, y, _, hYeq, rfl⟩
        · have hch2 : IsChildIn Y.toFinset e.1 e.2 := mem_treeEdges_iff.mp hYedge
          exact Finset.disjoint_left.mp (hDisjX Y hY) hch1.1 hch2.1
        · have hce1_sub : c ∈ subtree H x := hXeq ▸ (hce1 ▸ hch1.1)
          have hcx : c ≤ x := (mem_subtree.mp hce1_sub).2
          exact not_le_of_gt (mem_children_iff.mp hxch).2.2.1 hcx
      have hnot_cx_eX : (c, x) ∉ eX := by
        intro hmem
        have hch1 : IsChildIn X.toFinset c x := mem_treeEdges_iff.mp ((hmem_eX _).mp hmem)
        have hcx : c ≤ x := (mem_subtree.mp (hXeq ▸ hch1.1)).2
        exact not_le_of_gt (mem_children_iff.mp hxch).2.2.1 hcx
      have hnot_cx_Rest : (c, x) ∉ eRest := by
        intro hmem
        obtain ⟨Y, hY, hYe⟩ := (heRestMem _).mp hmem
        rcases hYe with hYedge | ⟨_, y, _, hYeq, hxy⟩
        · have hch2 : IsChildIn Y.toFinset c x := mem_treeEdges_iff.mp hYedge
          exact Finset.disjoint_left.mp (hDisjX Y hY)
            (hXeq.symm ▸ self_mem_subtree hxH) hch2.2.1
        · subst hxy
          exact Finset.disjoint_left.mp (hDisjX Y hY)
            (hXeq.symm ▸ self_mem_subtree hxH) (hYeq.symm ▸ self_mem_subtree hxH)
      refine ⟨?_, fun e ↦ ?_⟩
      · rw [List.nodup_cons, List.nodup_append]
        refine ⟨fun hm ↦ ?_, hndeX, hndeRest, fun a ha b hb hab ↦ hdisj_eX_Rest a ha (hab ▸ hb)⟩
        rcases List.mem_append.mp hm with h | h
        · exact hnot_cx_eX h
        · exact hnot_cx_Rest h
      · simp only [List.mem_cons, List.mem_append, hmem_eX, heRestMem]
        constructor
        · rintro (rfl | h | ⟨Y, hY, hYe⟩)
          · exact ⟨X, Or.inl rfl, Or.inr ⟨rfl, x, hxch, hXeq, rfl⟩⟩
          · exact ⟨X, Or.inl rfl, Or.inl h⟩
          · exact ⟨Y, Or.inr hY, hYe⟩
        · rintro ⟨Y, hY, hYe⟩
          rcases hY with rfl | hY'
          · rcases hYe with h | ⟨he1, y, hych, hYeq, he2⟩
            · exact Or.inr (Or.inl h)
            · have hxy : x = y := by
                have hx_in : x ∈ subtree H y := hYeq ▸ (hXeq.symm ▸ self_mem_subtree hxH)
                have hy_in : y ∈ subtree H x := hXeq ▸ (hYeq.symm ▸
                  self_mem_subtree (mem_children_iff.mp hych).2.1)
                exact le_antisymm (mem_subtree.mp hx_in).2 (mem_subtree.mp hy_in).2
              exact Or.inl (Prod.ext he1 (he2.trans hxy.symm))
          · exact Or.inr (Or.inr ⟨Y, hY', hYe⟩)
    · simp only [mapEdgesChildrenProg, List.map_cons, List.sum_cons]
      have h2 := expectedTime_bind_le compOracleFn (rec X)
        (fun eX ↦ (RandProg.ofFreeM (getRootProg X)).bind fun oroot ↦
          (mapEdgesChildrenProg rec c Xs).bind fun eRest ↦
            .pure (Option.elim oroot (eX ++ eRest) fun r ↦ (c, r) :: (eX ++ eRest)))
        (B₁ := expectedTime compOracleFn (rec X))
        (B₂ := (X.length : ℝ≥0∞) +
          (Xs.map fun Y ↦ expectedTime compOracleFn (rec Y) + (Y.length : ℝ≥0∞)).sum)
        hRecX.1 le_rfl fun eX _ _ _ ↦ by
          refine expectedTime_bind_le _ _ _ (evalDist_ofFreeM_none_eq_zero _ _) ?_
            fun oroot _ _ _ ↦ ?_
          · rw [expectedTime_ofFreeM]
            exact_mod_cast timedTimeCost_getRootProg_le compOracleFn X
          · have h3 := expectedTime_bind_le compOracleFn (mapEdgesChildrenProg rec c Xs)
              (fun eRest ↦ .pure (Option.elim oroot (eX ++ eRest) fun r ↦ (c, r) :: (eX ++ eRest)))
              (B₁ := (Xs.map fun Y ↦
                expectedTime compOracleFn (rec Y) + (Y.length : ℝ≥0∞)).sum) (B₂ := 0)
              ihNone ihTime (fun _ _ _ _ ↦ by simp)
            simpa using h3
      rwa [← add_assoc] at h2

/-- Correctness and probability-1 termination of `getEdgesWithSepProg` for any sound separator
oracle `findSep`. -/
theorem getEdgesWithSepProg_correct {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α)
    (findSep : ∀ (ys : List α), ys ≠ [] → RandProg α α)
    (hSep_ok : ∀ (H : Finset α) (xs : List α) (hne : xs ≠ []),
      SingleRooted H → 2 ≤ H.card → xs.Nodup → xs.toFinset = H →
      evalDist compOracleFn (findSep xs hne) none = 0 ∧
      ∀ c q t, some (c, q, t) ∈ (evalDist compOracleFn (findSep xs hne)).support →
        IsPseudoCentroid H c) :
    ∀ (fuel : ℕ) (xs : List α),
      xs.Nodup → SingleRooted xs.toFinset → xs.length ≤ fuel →
      evalDist compOracleFn (getEdgesWithSepProg findSep fuel xs) none = 0 ∧
      ∀ E q t,
        some (E, q, t) ∈ (evalDist compOracleFn (getEdgesWithSepProg findSep fuel xs)).support →
        E.Nodup ∧ E.toFinset = treeEdges xs.toFinset ∧ E.length = xs.toFinset.card - 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs _ hSR hle
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
    subst hnil
    exfalso
    have := hSR.nonempty
    simp at this
  | succ fuel ih =>
    intro xs hnd hSR hle
    set H := xs.toFinset
    have hlen_xs : xs.length = H.card := (List.toFinset_card_of_nodup hnd).symm
    by_cases h1 : xs.length ≤ 1
    · have heq : getEdgesWithSepProg findSep (fuel + 1) xs = .pure [] := by
        rw [getEdgesWithSepProg, dite_eq_left h1]
      rw [heq]
      refine ⟨evalDist_pure_none_eq_zero _ _, fun E q t hsup ↦ ?_⟩
      rw [evalDist_pure, PMF.mem_support_pure_iff] at hsup
      simp only [Option.some.injEq, Prod.mk.injEq] at hsup
      rcases hsup with ⟨rfl, _, _⟩
      have hcard1 : H.card = 1 := by
        have hpos := Finset.card_pos.mpr hSR.nonempty
        omega
      have hedges : treeEdges H = ∅ := by
        rw [← Finset.card_eq_zero, hT.card_treeEdges_eq_sub_one hSR, hcard1]
      exact ⟨List.nodup_nil, by simp [hedges], by simp [hcard1]⟩
    · have hge2 : 2 ≤ H.card := by omega
      have hne : xs ≠ [] := fun h ↦ by simp [h] at h1
      have heq : getEdgesWithSepProg findSep (fuel + 1) xs =
          (findSep xs hne).bind fun c ↦
            (RandProg.ofFreeM (getSubtreesOfChildrenProg c xs)).bind fun chi ↦
              (RandProg.ofFreeM (partitionSubtreeProg c xs)).bind fun pair ↦
                let Y := pair.2
                (getEdgesWithSepProg findSep fuel Y).bind fun eY ↦
                  (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel) c chi).bind fun eChi ↦
                    if Y.isEmpty then .pure (eY ++ eChi)
                    else
                      (RandProg.ofFreeM (findParentProg c Y)).bind fun op ↦
                        .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi)) := by
        rw [getEdgesWithSepProg, dite_eq_right h1]
      rw [heq]
      obtain ⟨hSepNone, hSepSup⟩ := hSep_ok H xs hne hSR hge2 hnd rfl
      have hbranch : ∀ c q₀ t₀,
          some (c, q₀, t₀) ∈ (evalDist compOracleFn (findSep xs hne)).support →
          let chi := (getSubtreesOfChildrenProg c xs).eval (TimedCompQuery.oracleOf compOracleFn)
          let Y := ((partitionSubtreeProg c xs).eval (TimedCompQuery.oracleOf compOracleFn)).2
          Y.Nodup ∧ Y.toFinset = H \ subtree H c ∧ Y.length ≤ fuel ∧
          (Y ≠ [] → SingleRooted Y.toFinset) ∧
          (∀ X ∈ chi, X.Nodup ∧ (∃ x ∈ children H c, X.toFinset = subtree H x) ∧
            SingleRooted X.toFinset ∧ X.length ≤ fuel) ∧
          chi.Pairwise (fun X Z ↦ Disjoint X.toFinset Z.toFinset) := by
        intro c q₀ t₀ hcsup
        have hPC : IsPseudoCentroid H c := hSepSup c q₀ t₀ hcsup
        obtain ⟨hchiMem, _, _, hchiPw, _⟩ := getSubtreesOfChildrenProg_spec hT hPC.1 hnd rfl
        have hndY : ((partitionSubtreeProg c xs).eval
            (TimedCompQuery.oracleOf compOracleFn)).2.Nodup :=
          (nodup_eval_partitionSubtreeProg c hnd).2
        have hYset : ((partitionSubtreeProg c xs).eval
            (TimedCompQuery.oracleOf compOracleFn)).2.toFinset = H \ subtree H c := by
          ext z
          simp only [List.mem_toFinset, mem_eval_partitionSubtreeProg_snd, Finset.mem_sdiff,
            mem_subtree, H]
          tauto
        have hYlen : ((partitionSubtreeProg c xs).eval
            (TimedCompQuery.oracleOf compOracleFn)).2.length ≤ fuel := by
          have hcardY : ((partitionSubtreeProg c xs).eval
              (TimedCompQuery.oracleOf compOracleFn)).2.length = (H \ subtree H c).card := by
            rw [← hYset, List.toFinset_card_of_nodup hndY]
          have hc_in : c ∈ subtree H c := self_mem_subtree hPC.1
          have hsub_pos : 1 ≤ (subtree H c).card := Finset.card_pos.mpr ⟨c, hc_in⟩
          have hsdiff := Finset.card_sdiff_add_card_eq_card (subtree_subset (H := H) (t := c))
          omega
        refine ⟨hndY, hYset, hYlen, fun hYne ↦ ?_, fun X hX ↦ ?_, hchiPw⟩
        · rw [hYset]
          refine singleRooted_sdiff_subtree hSR ?_
          rw [← hYset]
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hYne
          exact ⟨y, List.mem_toFinset.mpr hy⟩
        · obtain ⟨hndX, x, hxch, hXeq⟩ := hchiMem X hX
          have hxH : x ∈ H := (mem_children_iff.mp hxch).2.1
          have hXlt : (subtree H x).card < H.card := by
            have := hPC.2.2 x hxch
            omega
          have hXlen : X.length ≤ fuel := by
            have : X.length = (subtree H x).card := by rw [← hXeq, List.toFinset_card_of_nodup hndX]
            omega
          exact ⟨hndX, ⟨x, hxch, hXeq⟩, hXeq.symm ▸ singleRooted_subtree hxH, hXlen⟩
      refine ⟨?_, ?_⟩
      · refine evalDist_bind_none_eq_zero _ _ _ hSepNone fun c q₀ t₀ hcsup ↦ ?_
        obtain ⟨hndY, hYset, hYlen, hYSR, hchiAll, hchiPw⟩ := hbranch c q₀ t₀ hcsup
        refine evalDist_bind_none_eq_zero _ _ _ (evalDist_ofFreeM_none_eq_zero _ _)
          fun chi _ _ hchisup ↦ ?_
        obtain ⟨hchiEq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hchisup
        subst hchiEq
        refine evalDist_bind_none_eq_zero _ _ _ (evalDist_ofFreeM_none_eq_zero _ _)
          fun pair _ _ hpairsup ↦ ?_
        obtain ⟨hpairEq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hpairsup
        subst hpairEq
        set Y := ((partitionSubtreeProg c xs).eval (TimedCompQuery.oracleOf compOracleFn)).2
        have hYnone : evalDist compOracleFn (getEdgesWithSepProg findSep fuel Y) none = 0 := by
          by_cases hYne : Y = []
          · rw [hYne]
            cases fuel with
            | zero => exact evalDist_pure_none_eq_zero _ _
            | succ f =>
              rw [getEdgesWithSepProg, dite_eq_left (by simp)]
              exact evalDist_pure_none_eq_zero _ _
          · exact (ih Y hndY (hYSR hYne) hYlen).1
        refine evalDist_bind_none_eq_zero _ _ _ hYnone fun eY _ _ _ ↦ ?_
        have hmap := mapEdgesChildrenProg_spec (H := H) (c := c)
          (getEdgesWithSepProg findSep fuel) _
          (fun X hX ↦ ⟨(hchiAll X hX).1, (hchiAll X hX).2.1⟩) hchiPw
          (fun X hX ↦ by
            have hih := ih X (hchiAll X hX).1 (hchiAll X hX).2.2.1 (hchiAll X hX).2.2.2
            exact ⟨hih.1, fun e q t hs ↦ ⟨(hih.2 e q t hs).1, (hih.2 e q t hs).2.1⟩⟩)
        refine evalDist_bind_none_eq_zero _ _ _ hmap.1 fun eChi _ _ _ ↦ ?_
        by_cases hYemp : Y.isEmpty
        · simp only [hYemp, ↓reduceIte]
          exact evalDist_pure_none_eq_zero _ _
        · simp only [hYemp, Bool.false_eq_true, ↓reduceIte]
          refine evalDist_bind_none_eq_zero _ _ _ (evalDist_ofFreeM_none_eq_zero _ _)
            fun _ _ _ _ ↦ evalDist_pure_none_eq_zero _ _
      · intro E q t hsup
        obtain ⟨c, q₀, t₀, _, _, hcsup, h1, _, _⟩ := mem_support_evalDist_bind _ _ _ hsup
        have hPC : IsPseudoCentroid H c := hSepSup c q₀ t₀ hcsup
        obtain ⟨hndY, hYset, hYlen, hYSR, hchiAll, hchiPw⟩ := hbranch c q₀ t₀ hcsup
        obtain ⟨chi, _, _, _, _, hchisup, h2, _, _⟩ := mem_support_evalDist_bind _ _ _ h1
        obtain ⟨hchiEq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hchisup
        subst hchiEq
        obtain ⟨_, hchiCov, _, _, _⟩ := getSubtreesOfChildrenProg_spec hT hPC.1 hnd rfl
        obtain ⟨pair, _, _, _, _, hpairsup, h3, _, _⟩ := mem_support_evalDist_bind _ _ _ h2
        obtain ⟨hpairEq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hpairsup
        subst hpairEq
        set Y := ((partitionSubtreeProg c xs).eval (TimedCompQuery.oracleOf compOracleFn)).2
        obtain ⟨eY, _, _, _, _, heYsup, h4, _, _⟩ := mem_support_evalDist_bind _ _ _ h3
        obtain ⟨eChi, _, _, _, _, heChisup, h5, _, _⟩ := mem_support_evalDist_bind _ _ _ h4
        have hmap := mapEdgesChildrenProg_spec (H := H) (c := c)
          (getEdgesWithSepProg findSep fuel) _
          (fun X hX ↦ ⟨(hchiAll X hX).1, (hchiAll X hX).2.1⟩) hchiPw
          (fun X hX ↦ by
            have hih := ih X (hchiAll X hX).1 (hchiAll X hX).2.2.1 (hchiAll X hX).2.2.2
            exact ⟨hih.1, fun e q t hs ↦ ⟨(hih.2 e q t hs).1, (hih.2 e q t hs).2.1⟩⟩)
        obtain ⟨hndeChi, heChiMem⟩ := hmap.2.1 _ _ _ heChisup
        have heChi_iff : ∀ e : α × α, e ∈ eChi ↔
            (∃ x ∈ children H c, e ∈ treeEdges (subtree H x)) ∨ (e.1 = c ∧ e.2 ∈ children H c) := by
          intro e
          rw [heChiMem e]
          constructor
          · rintro ⟨X, hX, hXe⟩
            obtain ⟨x, hxch, hXeq⟩ := (hchiAll X hX).2.1
            rcases hXe with hedge | ⟨h1', y, hych, _, h2'⟩
            · exact Or.inl ⟨x, hxch, hXeq ▸ hedge⟩
            · exact Or.inr ⟨h1', h2' ▸ hych⟩
          · rintro (⟨x, hxch, hedge⟩ | ⟨he1, he2⟩)
            · obtain ⟨X, hX, hXeq⟩ := hchiCov x hxch
              exact ⟨X, hX, Or.inl (hXeq.symm ▸ hedge)⟩
            · obtain ⟨X, hX, hXeq⟩ := hchiCov e.2 he2
              exact ⟨X, hX, Or.inr ⟨he1, e.2, he2, hXeq, rfl⟩⟩
        have heYspec : eY.Nodup ∧ eY.toFinset = treeEdges (H \ subtree H c) := by
          by_cases hYne : Y = []
          · have hYemp : H \ subtree H c = ∅ := by rw [← hYset, hYne]; simp
            have hpure : getEdgesWithSepProg findSep fuel Y = .pure [] := by
              rw [hYne]
              cases fuel with
              | zero => rfl
              | succ f => rw [getEdgesWithSepProg, dite_eq_left (by simp)]
            rw [hpure, evalDist_pure, PMF.mem_support_pure_iff] at heYsup
            simp only [Option.some.injEq, Prod.mk.injEq] at heYsup
            rcases heYsup with ⟨rfl, _, _⟩
            exact ⟨List.nodup_nil, by simp [hYemp]⟩
          · obtain ⟨hnd', hset', _⟩ := (ih Y hndY (hYSR hYne) hYlen).2 _ _ _ heYsup
            exact ⟨hnd', hYset ▸ hset'⟩
        have hdisj_eY_eChi : ∀ e, e ∈ eY → e ∉ eChi := by
          intro e he1 he2
          have hch1 : IsChildIn (H \ subtree H c) e.1 e.2 :=
            mem_treeEdges_iff.mp (heYspec.2 ▸ List.mem_toFinset.mpr he1)
          have h1_not : e.1 ∉ subtree H c := (Finset.mem_sdiff.mp hch1.1).2
          rcases (heChi_iff e).mp he2 with ⟨x, hxch, hXedge⟩ | ⟨he1eq, _⟩
          · have hch2 : IsChildIn (subtree H x) e.1 e.2 := mem_treeEdges_iff.mp hXedge
            have hle : e.1 ≤ c := le_trans (mem_subtree.mp hch2.1).2
              (mem_children_iff.mp hxch).2.2.1.le
            exact h1_not (mem_subtree.mpr ⟨(mem_subtree.mp hch2.1).1, hle⟩)
          · exact h1_not (he1eq.symm ▸ self_mem_subtree hPC.1)
        have hYsub : Y.toFinset ⊆ H := hYset.symm ▸ Finset.sdiff_subset
        have hYanc : ancestors H c ⊆ Y.toFinset := by
          rw [hYset]
          intro y hy
          have hyH := (mem_ancestors.mp hy).1
          have hcy := (mem_ancestors.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨hyH, fun hsub ↦ not_le_of_gt hcy (mem_subtree.mp hsub).2⟩
        by_cases hYemp : Y.isEmpty
        · simp only [hYemp, ↓reduceIte] at h5
          rw [evalDist_pure, PMF.mem_support_pure_iff] at h5
          simp only [Option.some.injEq, Prod.mk.injEq] at h5
          rcases h5 with ⟨rfl, _, _⟩
          have hYnil : Y = [] := List.isEmpty_iff.mp hYemp
          have hYempty : H \ subtree H c = ∅ := by rw [← hYset, hYnil]; simp
          have hno_par : ∀ u, ¬ IsChildIn H u c := by
            intro u huc
            have huY : u ∈ H \ subtree H c :=
              Finset.mem_sdiff.mpr ⟨huc.1, fun hs ↦ not_le_of_gt huc.2.2.1 (mem_subtree.mp hs).2⟩
            rw [hYempty] at huY
            exact Finset.notMem_empty u huY
          have hndE : (eY ++ eChi).Nodup :=
            List.nodup_append.mpr ⟨heYspec.1, hndeChi, fun a ha b hb hab ↦
              hdisj_eY_eChi a ha (hab ▸ hb)⟩
          have hsetE : (eY ++ eChi).toFinset = treeEdges H := by
            ext ⟨u, v⟩
            rw [List.mem_toFinset, List.mem_append, treeEdges_decomposition hT hPC.1,
              ← List.mem_toFinset, heYspec.2, heChi_iff]
            constructor
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
            · rintro (h | h | h | ⟨rfl, huc⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · exact absurd huc (hno_par u)
          refine ⟨hndE, hsetE, ?_⟩
          rw [← List.toFinset_card_of_nodup hndE, hsetE, hT.card_treeEdges_eq_sub_one hSR]
        · simp only [hYemp, Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨op, _, _, _, _, hopsup, h6, _, _⟩ := mem_support_evalDist_bind _ _ _ h5
          obtain ⟨hopEq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hopsup
          rw [evalDist_pure, PMF.mem_support_pure_iff] at h6
          simp only [Option.some.injEq, Prod.mk.injEq] at h6
          rcases h6 with ⟨rfl, _, _⟩
          have hparSpec := eval_findParentProg_spec hPC.1 hYsub hYanc
          rw [← hopEq] at hparSpec
          cases op with
          | none =>
            have hcMax : IsMaximalIn H c := hparSpec
            have hno_par : ∀ u, ¬ IsChildIn H u c := fun u huc ↦ hcMax.2 u huc.1 huc.2.2.1
            have hndE : (eY ++ eChi).Nodup :=
              List.nodup_append.mpr ⟨heYspec.1, hndeChi, fun a ha b hb hab ↦
                hdisj_eY_eChi a ha (hab ▸ hb)⟩
            have hsetE : (eY ++ eChi).toFinset = treeEdges H := by
              ext ⟨u, v⟩
              rw [List.mem_toFinset, List.mem_append, treeEdges_decomposition hT hPC.1,
                ← List.mem_toFinset, heYspec.2, heChi_iff]
              constructor
              · rintro (h | h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
              · rintro (h | h | h | ⟨rfl, huc⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
                · exact absurd huc (hno_par u)
            refine ⟨hndE, hsetE, ?_⟩
            simp only [Option.elim_none]
            rw [← List.toFinset_card_of_nodup hndE, hsetE, hT.card_treeEdges_eq_sub_one hSR]
          | some p =>
            have hpc : IsChildIn H p c := hparSpec
            have hnot_pc_eY : (p, c) ∉ eY := by
              intro hm
              have hch : IsChildIn (H \ subtree H c) p c :=
                mem_treeEdges_iff.mp (heYspec.2 ▸ List.mem_toFinset.mpr hm)
              exact (Finset.mem_sdiff.mp hch.2.1).2 (self_mem_subtree hPC.1)
            have hnot_pc_eChi : (p, c) ∉ eChi := by
              intro hm
              rcases (heChi_iff (p, c)).mp hm with ⟨x, hxch, hXedge⟩ | ⟨heq, _⟩
              · have hch : IsChildIn (subtree H x) p c := mem_treeEdges_iff.mp hXedge
                have hcx : c ≤ x := (mem_subtree.mp hch.2.1).2
                exact not_le_of_gt (mem_children_iff.mp hxch).2.2.1 hcx
              · exact lt_irrefl c (heq ▸ hpc.2.2.1)
            have hndE : ((p, c) :: (eY ++ eChi)).Nodup := by
              rw [List.nodup_cons, List.nodup_append]
              refine ⟨fun hm ↦ ?_, heYspec.1, hndeChi, fun a ha b hb hab ↦
                hdisj_eY_eChi a ha (hab ▸ hb)⟩
              rcases List.mem_append.mp hm with h | h
              · exact hnot_pc_eY h
              · exact hnot_pc_eChi h
            have hsetE : ((p, c) :: (eY ++ eChi)).toFinset = treeEdges H := by
              ext ⟨u, v⟩
              rw [List.mem_toFinset, List.mem_cons, List.mem_append,
                treeEdges_decomposition hT hPC.1, ← List.mem_toFinset, heYspec.2, heChi_iff]
              constructor
              · rintro (hEq | h | h | h)
                · simp only [Prod.mk.injEq] at hEq
                  rcases hEq with ⟨rfl, rfl⟩
                  exact Or.inr (Or.inr (Or.inr ⟨rfl, hpc⟩))
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
              · rintro (h | h | h | ⟨hvc, huc⟩)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h))
                · have hnm : ¬ IsMaximalIn H c := fun hm ↦ hm.2 u huc.1 huc.2.2.1
                  obtain ⟨p', _, huniq⟩ := hT.existsUnique_parent hPC.1 hnm
                  have hup : u = p := (huniq u huc).trans (huniq p hpc).symm
                  exact Or.inl (Prod.ext hup hvc)
            refine ⟨hndE, hsetE, ?_⟩
            simp only [Option.elim_some]
            rw [← List.toFinset_card_of_nodup hndE, hsetE, hT.card_treeEdges_eq_sub_one hSR]

/-- Worst-case expected time complexity of `getEdgesWithSepProg` via `randomised_dnc_family_ennreal`
(Appendix A, L609–L614). -/
theorem getEdgesWithSepProg_time_le {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α)
    (findSep : ∀ (ys : List α), ys ≠ [] → RandProg α α)
    {d : ℕ} {shrink C : ℝ} {f : ℕ → ℝ}
    (hsh0 : 0 < shrink) (hsh1 : shrink < 1) (hC : 0 ≤ C)
    (hf0 : ∀ n, 0 ≤ f n)
    (hf_super : ∀ u v, 1 ≤ u → 1 ≤ v → f u + f v ≤ f (u + v))
    (hSep_spec : ∀ (H : Finset α) (xs : List α) (hne : xs ≠ []),
      SingleRooted H → maxTreeDeg H ≤ d → 2 ≤ H.card → xs.Nodup → xs.toFinset = H →
      evalDist compOracleFn (findSep xs hne) none = 0 ∧
      (∀ c q t, some (c, q, t) ∈ (evalDist compOracleFn (findSep xs hne)).support →
        c ∈ H ∧
        ((H \ subtree H c).card : ℝ) ≤ shrink * (H.card : ℝ) ∧
        ∀ x ∈ children H c, ((subtree H x).card : ℝ) ≤ shrink * (H.card : ℝ)) ∧
      expectedTime compOracleFn (findSep xs hne) +
          ENNReal.ofReal ((2 * (d : ℝ) + 5) * (H.card : ℝ)) ≤
        ENNReal.ofReal (C * f H.card)) :
    ∀ (xs : List α) (fuel : ℕ),
      xs.Nodup → SingleRooted xs.toFinset → maxTreeDeg xs.toFinset ≤ d → xs.length ≤ fuel →
      expectedTime compOracleFn (getEdgesWithSepProg findSep fuel xs) ≤
        ENNReal.ofReal (C * f xs.toFinset.card *
          (1 + Real.log (xs.toFinset.card : ℝ) / Real.log (1 / shrink))) := by
  let Inst : ℕ → Type := fun n ↦
    { p : List α × ℕ // p.1.Nodup ∧ SingleRooted p.1.toFinset ∧ maxTreeDeg p.1.toFinset ≤ d ∧
      p.1.length = n ∧ n ≤ p.2 }
  let cost : ∀ n, Inst n → ℝ≥0∞ := fun _ inst ↦
    expectedTime compOracleFn (getEdgesWithSepProg findSep inst.1.2 inst.1.1)
  have hmain := randomised_dnc_family_ennreal (Inst := Inst) (cost := cost) (f := f) (c := shrink)
    (C := C) hsh0 hsh1 hC hf0 hf_super ?_
  · intro xs fuel hnd hSR hdeg hle
    have hcard : xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have hn1 : 1 ≤ xs.toFinset.card := Finset.card_pos.mpr hSR.nonempty
    exact hmain xs.toFinset.card hn1 ⟨(xs, fuel), hnd, hSR, hdeg, hcard, hcard ▸ hle⟩
  · intro n hn inst
    rcases inst with ⟨⟨xs, fuel⟩, hnd, hSR, hdeg, hlen, hfuel⟩
    dsimp only at hnd hSR hdeg hlen hfuel
    set H := xs.toFinset
    have hcard : H.card = n := (List.toFinset_card_of_nodup hnd).trans hlen
    by_cases h1 : xs.length ≤ 1
    · refine ⟨PUnit, PMF.pure PUnit.unit, fun _ ↦ [], fun _ _ ↦ by simp, ?_⟩
      cases fuel with
      | zero => omega
      | succ f' =>
        dsimp only [cost]
        rw [getEdgesWithSepProg, dite_eq_left h1, expectedTime_pure]
        exact bot_le
    · have hge2 : 2 ≤ H.card := by omega
      have hne : xs ≠ [] := fun h ↦ by simp [h] at h1
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      obtain ⟨hSepNone, hSepSize, hSepTime⟩ := hSep_spec H xs hne hSR hdeg hge2 hnd rfl
      have hsub_make : ∀ c, (c ∈ H ∧ ((H \ subtree H c).card : ℝ) ≤ shrink * (H.card : ℝ) ∧
            ∀ x ∈ children H c, ((subtree H x).card : ℝ) ≤ shrink * (H.card : ℝ)) →
          ∃ (sub : List (Σ m, Inst m)),
            (∀ p ∈ sub, 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ shrink * (n : ℝ)) ∧
            (sub.map Sigma.fst).sum ≤ n ∧
            (expectedTime compOracleFn
              ((RandProg.ofFreeM (getSubtreesOfChildrenProg c xs)).bind fun chi ↦
                (RandProg.ofFreeM (partitionSubtreeProg c xs)).bind fun pair ↦
                  let Y := pair.2
                  (getEdgesWithSepProg findSep fuel' Y).bind fun eY ↦
                    (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi).bind fun eChi ↦
                      if Y.isEmpty then .pure (eY ++ eChi)
                      else
                        (RandProg.ofFreeM (findParentProg c Y)).bind fun op ↦
                          .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi)))) ≤
              ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) +
                (sub.map fun p ↦ cost p.1 p.2).sum := by
        intro c ⟨hcH, hYshrink, hXshrink⟩
        set chi := (getSubtreesOfChildrenProg c xs).eval (TimedCompQuery.oracleOf compOracleFn)
        set Y := ((partitionSubtreeProg c xs).eval (TimedCompQuery.oracleOf compOracleFn)).2
        obtain ⟨hchiMem, _, _, hchiPw, hchiCost⟩ := getSubtreesOfChildrenProg_spec hT hcH hnd rfl
        have hndY : Y.Nodup := (nodup_eval_partitionSubtreeProg c hnd).2
        have hYset : Y.toFinset = H \ subtree H c := by
          ext z
          simp only [Y, List.mem_toFinset, mem_eval_partitionSubtreeProg_snd, Finset.mem_sdiff,
            mem_subtree, H]
          tauto
        have hYlen_eq : Y.length = (H \ subtree H c).card := by
          rw [← hYset, List.toFinset_card_of_nodup hndY]
        have hYlt_n : Y.length < n := by
          have hc_in : c ∈ subtree H c := self_mem_subtree hcH
          have hpos : 1 ≤ (subtree H c).card := Finset.card_pos.mpr ⟨c, hc_in⟩
          have hsdiff := Finset.card_sdiff_add_card_eq_card (subtree_subset (H := H) (t := c))
          omega
        have hchiBuild : ∀ (Xs : List (List α)),
            (∀ X ∈ Xs, X.Nodup ∧ ∃ x ∈ children H c, X.toFinset = subtree H x) →
            ∃ (subChi : List (Σ m, Inst m)),
              subChi.map Sigma.fst = Xs.map List.length ∧
              (∀ p ∈ subChi, 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ shrink * (n : ℝ)) ∧
              (subChi.map fun p ↦ cost p.1 p.2).sum =
                (Xs.map fun X ↦ expectedTime compOracleFn
                  (getEdgesWithSepProg findSep fuel' X)).sum := by
          intro Xs
          induction Xs with
          | nil => intro _; exact ⟨[], rfl, fun _ h ↦ by simp at h, rfl⟩
          | cons X Xs ihXs =>
            intro hM
            obtain ⟨hndX, x, hxch, hXeq⟩ := hM X (List.mem_cons_self ..)
            obtain ⟨subRest, hmapR, hbdR, hsumR⟩ :=
              ihXs fun Z hZ ↦ hM Z (List.mem_cons_of_mem X hZ)
            have hxH : x ∈ H := (mem_children_iff.mp hxch).2.1
            have hXSR : SingleRooted X.toFinset := hXeq.symm ▸ singleRooted_subtree hxH
            have hXdeg : maxTreeDeg X.toFinset ≤ d := by
              have hconv : IsConvexIn H X.toFinset :=
                hXeq.symm ▸ (subtree_isDownwardClosedIn H x).isConvexIn
              exact le_trans (maxTreeDeg_le_of_isConvexIn hSR hXSR hconv) hdeg
            have hXlen_eq : X.length = (subtree H x).card := by
              rw [← hXeq, List.toFinset_card_of_nodup hndX]
            have hX1 : 1 ≤ X.length := by
              rw [hXlen_eq]; exact Finset.card_pos.mpr ⟨x, self_mem_subtree hxH⟩
            have hXsh : (X.length : ℝ) ≤ shrink * (n : ℝ) := by
              rw [hXlen_eq, ← hcard]; exact hXshrink x hxch
            have hXlt_n : X.length < n := by
              have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
              have : (X.length : ℝ) < (n : ℝ) := lt_of_le_of_lt hXsh (by nlinarith)
              exact_mod_cast this
            let pX : Σ m, Inst m :=
              ⟨X.length, ⟨(X, fuel'), hndX, hXSR, hXdeg, rfl, by omega⟩⟩
            refine ⟨pX :: subRest, ?_, ?_, ?_⟩
            · simp [pX, hmapR]
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨hX1, hXsh⟩
              · exact hbdR p hp'
            · simp [pX, cost, hsumR]
        obtain ⟨subChi, hmapChi, hbdChi, hsumChi⟩ := hchiBuild chi hchiMem
        have hchi_sum_le : (chi.map List.length).sum ≤ (subtree H c).card - 1 := by
          have hsum_card : ∀ (Xs : List (List α)),
              (∀ X ∈ Xs, X.Nodup ∧ ∃ x ∈ children H c, X.toFinset = subtree H x) →
              Xs.Pairwise (fun X Z ↦ Disjoint X.toFinset Z.toFinset) →
              (Xs.map List.length).sum ≤ (descendants H c).card := by
            intro Xs hM hP
            have hsub : ∀ X ∈ Xs, X.toFinset ⊆ descendants H c := by
              intro X hX
              obtain ⟨_, x, hxch, hXeq⟩ := hM X hX
              rw [hXeq]
              intro z hz
              exact mem_descendants.mpr ⟨(mem_subtree.mp hz).1,
                lt_of_le_of_lt (mem_subtree.mp hz).2 (mem_children_iff.mp hxch).2.2.1⟩
            have hlen_union : ∀ (Ys : List (List α)),
                (∀ X ∈ Ys, X.Nodup ∧ X.toFinset ⊆ descendants H c) →
                Ys.Pairwise (fun X Z ↦ Disjoint X.toFinset Z.toFinset) →
                (Ys.map List.length).sum =
                  (Ys.foldr (fun (X : List α) (acc : Finset α) ↦ X.toFinset ∪ acc) ∅).card ∧
                Ys.foldr (fun (X : List α) (acc : Finset α) ↦ X.toFinset ∪ acc) ∅ ⊆
                  descendants H c := by
              intro Ys
              induction Ys with
              | nil => intro _ _; simp
              | cons X Ys ihY =>
                intro hMY hPY
                obtain ⟨hndX, hXsub⟩ := hMY X (List.mem_cons_self ..)
                obtain ⟨hcardY, hsubY⟩ := ihY (fun Z hZ ↦ hMY Z (List.mem_cons_of_mem X hZ))
                  (List.pairwise_cons.mp hPY).2
                have hdisj : Disjoint X.toFinset
                    (Ys.foldr (fun (Z : List α) (acc : Finset α) ↦ Z.toFinset ∪ acc) ∅) := by
                  have hPW := (List.pairwise_cons.mp hPY).1
                  clear ihY hcardY hsubY hMY hPY
                  induction Ys with
                  | nil => simp
                  | cons Z Zs ihZ =>
                    exact Finset.disjoint_union_right.mpr
                      ⟨hPW Z (List.mem_cons_self ..),
                        ihZ fun W hW ↦ hPW W (List.mem_cons_of_mem Z hW)⟩
                refine ⟨?_, Finset.union_subset hXsub hsubY⟩
                simp only [List.map_cons, List.sum_cons, List.foldr_cons,
                  Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hndX, hcardY]
            obtain ⟨hEqU, hsubU⟩ := hlen_union Xs (fun X hX ↦ ⟨(hM X hX).1, hsub X hX⟩) hP
            rw [hEqU]
            exact Finset.card_le_card hsubU
          have hdesc : (descendants H c).card = (subtree H c).card - 1 := by
            rw [subtree_eq_insert_descendants hcH, Finset.card_insert_of_notMem (by simp)]
            omega
          exact (hsum_card chi hchiMem hchiPw).trans (le_of_eq hdesc)
        have hY_add_chi : Y.length + (chi.map List.length).sum ≤ n := by
          have hsdiff := Finset.card_sdiff_add_card_eq_card (subtree_subset (H := H) (t := c))
          omega
        have hmap_time : expectedTime compOracleFn
              (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi) ≤
            (chi.map fun X ↦ expectedTime compOracleFn
              (getEdgesWithSepProg findSep fuel' X)).sum + (n : ℝ≥0∞) := by
          have h1 : ∀ (Xs : List (List α)),
              expectedTime compOracleFn
                (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c Xs) ≤
              (Xs.map fun X ↦ expectedTime compOracleFn
                (getEdgesWithSepProg findSep fuel' X) + (X.length : ℝ≥0∞)).sum := by
            intro Xs
            induction Xs with
            | nil => simp [mapEdgesChildrenProg]
            | cons X Xs ihXs =>
              simp only [mapEdgesChildrenProg, List.map_cons, List.sum_cons]
              by_cases hnoneX :
                  evalDist compOracleFn (getEdgesWithSepProg findSep fuel' X) none = 0
              · have hstep := expectedTime_bind_le compOracleFn
                  (getEdgesWithSepProg findSep fuel' X)
                  (fun eX ↦ (RandProg.ofFreeM (getRootProg X)).bind fun oroot ↦
                    (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c Xs).bind fun eRest ↦
                      .pure (Option.elim oroot (eX ++ eRest) fun r ↦ (c, r) :: (eX ++ eRest)))
                  (B₁ := expectedTime compOracleFn (getEdgesWithSepProg findSep fuel' X))
                  (B₂ := (X.length : ℝ≥0∞) + (Xs.map fun Z ↦ expectedTime compOracleFn
                    (getEdgesWithSepProg findSep fuel' Z) + (Z.length : ℝ≥0∞)).sum)
                  hnoneX le_rfl fun eX _ _ _ ↦ by
                    refine expectedTime_bind_le _ _ _ (evalDist_ofFreeM_none_eq_zero _ _) ?_
                      fun oroot _ _ _ ↦ ?_
                    · rw [expectedTime_ofFreeM]
                      exact_mod_cast timedTimeCost_getRootProg_le compOracleFn X
                    · by_cases h0 : evalDist compOracleFn
                          (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c Xs) none = 0
                      · have h3 := expectedTime_bind_le compOracleFn
                          (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c Xs)
                          (fun eRest ↦ .pure (Option.elim oroot (eX ++ eRest) fun r ↦
                            (c, r) :: (eX ++ eRest)))
                          (B₁ := (Xs.map fun Z ↦ expectedTime compOracleFn
                            (getEdgesWithSepProg findSep fuel' Z) + (Z.length : ℝ≥0∞)).sum)
                          (B₂ := 0) h0 ihXs (fun _ _ _ _ ↦ by simp)
                        simpa using h3
                      · have htop := expectedTime_eq_top_of_none_ne_zero compOracleFn
                          (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c Xs) h0
                        rw [htop] at ihXs
                        exact le_top.trans ihXs
                rwa [← add_assoc] at hstep
              · have htop := expectedTime_eq_top_of_none_ne_zero compOracleFn
                  (getEdgesWithSepProg findSep fuel' X) hnoneX
                rw [htop, top_add, top_add]
                exact le_top
          have hsplit : ∀ (Xs : List (List α)),
              (Xs.map fun X ↦ expectedTime compOracleFn
                (getEdgesWithSepProg findSep fuel' X) + (X.length : ℝ≥0∞)).sum =
              (Xs.map fun X ↦ expectedTime compOracleFn
                (getEdgesWithSepProg findSep fuel' X)).sum + ((Xs.map List.length).sum : ℝ≥0∞) := by
            intro Xs
            induction Xs with
            | nil => simp
            | cons X Xs ihXs =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add, ihXs]
              ring
          calc _ ≤ _ := h1 chi
            _ = _ := hsplit chi
            _ ≤ _ := add_le_add le_rfl
                (by exact_mod_cast (show (chi.map List.length).sum ≤ n by omega))
        have hdet_and_rec :
            expectedTime compOracleFn
              ((RandProg.ofFreeM (getSubtreesOfChildrenProg c xs)).bind fun chi' ↦
                (RandProg.ofFreeM (partitionSubtreeProg c xs)).bind fun pair ↦
                  let Y' := pair.2
                  (getEdgesWithSepProg findSep fuel' Y').bind fun eY ↦
                    (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi').bind
                      fun eChi ↦
                      if Y'.isEmpty then .pure (eY ++ eChi)
                      else
                        (RandProg.ofFreeM (findParentProg c Y')).bind fun op ↦
                          .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi))) ≤
            ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) +
              (expectedTime compOracleFn (getEdgesWithSepProg findSep fuel' Y) +
                (chi.map fun X ↦ expectedTime compOracleFn
                  (getEdgesWithSepProg findSep fuel' X)).sum) := by
          have hwork_chi : expectedTime compOracleFn (.ofFreeM (getSubtreesOfChildrenProg c xs)) ≤
              (((2 * d + 1) * n : ℕ) : ℝ≥0∞) := by
            rw [expectedTime_ofFreeM]
            have h1 : (2 * maxTreeDeg H + 1) * H.card ≤ (2 * d + 1) * n := by
              rw [hcard]; exact Nat.mul_le_mul_right n (by omega)
            exact_mod_cast hchiCost.trans h1
          have hwork_part : expectedTime compOracleFn (.ofFreeM (partitionSubtreeProg c xs)) ≤
              (n : ℝ≥0∞) := by
            rw [expectedTime_ofFreeM, timedTimeCost_partitionSubtreeProg, hlen]
          have hwork_par : expectedTime compOracleFn (.ofFreeM (findParentProg c Y)) ≤
              ((2 * n : ℕ) : ℝ≥0∞) := by
            rw [expectedTime_ofFreeM]
            have h1 := timedTimeCost_findParentProg_le compOracleFn c Y
            exact_mod_cast (show timedTimeCost compOracleFn (findParentProg c Y) ≤ 2 * n by omega)
          have htail : ∀ eY eChi,
              expectedTime compOracleFn (if Y.isEmpty then .pure (eY ++ eChi)
                else (RandProg.ofFreeM (findParentProg c Y)).bind fun op ↦
                  .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi))) ≤
              ((2 * n : ℕ) : ℝ≥0∞) := by
            intro eY eChi
            by_cases hYe : Y.isEmpty
            · simp [hYe]
            · simp only [hYe, Bool.false_eq_true, ↓reduceIte]
              have hb := expectedTime_bind_le compOracleFn (.ofFreeM (findParentProg c Y))
                (fun op ↦ .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi)))
                (B₁ := ((2 * n : ℕ) : ℝ≥0∞)) (B₂ := 0)
                (evalDist_ofFreeM_none_eq_zero _ _) hwork_par (fun _ _ _ _ ↦ by simp)
              simpa using hb
          have hstep3 : ∀ eY,
              expectedTime compOracleFn
                ((mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi).bind fun eChi ↦
                  if Y.isEmpty then .pure (eY ++ eChi)
                  else (RandProg.ofFreeM (findParentProg c Y)).bind fun op ↦
                    .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi))) ≤
              ((chi.map fun X ↦ expectedTime compOracleFn
                (getEdgesWithSepProg findSep fuel' X)).sum + (n : ℝ≥0∞)) +
                ((2 * n : ℕ) : ℝ≥0∞) := by
            intro eY
            by_cases h0 : evalDist compOracleFn
                (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi) none = 0
            · exact expectedTime_bind_le _ _ _ h0 hmap_time fun eChi _ _ _ ↦ htail eY eChi
            · have htop := expectedTime_eq_top_of_none_ne_zero compOracleFn
                (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi) h0
              rw [htop] at hmap_time
              exact le_top.trans (add_le_add hmap_time le_rfl)
          have hstep2 :
              expectedTime compOracleFn
                ((getEdgesWithSepProg findSep fuel' Y).bind fun eY ↦
                  (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi).bind fun eChi ↦
                    if Y.isEmpty then .pure (eY ++ eChi)
                    else (RandProg.ofFreeM (findParentProg c Y)).bind fun op ↦
                      .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi))) ≤
              expectedTime compOracleFn (getEdgesWithSepProg findSep fuel' Y) +
                (((chi.map fun X ↦ expectedTime compOracleFn
                  (getEdgesWithSepProg findSep fuel' X)).sum + (n : ℝ≥0∞)) +
                  ((2 * n : ℕ) : ℝ≥0∞)) := by
            by_cases h0 : evalDist compOracleFn (getEdgesWithSepProg findSep fuel' Y) none = 0
            · exact expectedTime_bind_le _ _ _ h0 le_rfl fun eY _ _ _ ↦ hstep3 eY
            · have htop := expectedTime_eq_top_of_none_ne_zero compOracleFn
                (getEdgesWithSepProg findSep fuel' Y) h0
              rw [htop, top_add]
              exact le_top
          have hstep1 :
              expectedTime compOracleFn
                ((RandProg.ofFreeM (getSubtreesOfChildrenProg c xs)).bind fun chi' ↦
                  (RandProg.ofFreeM (partitionSubtreeProg c xs)).bind fun pair ↦
                    let Y' := pair.2
                    (getEdgesWithSepProg findSep fuel' Y').bind fun eY ↦
                      (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi').bind
                        fun eChi ↦
                          if Y'.isEmpty then .pure (eY ++ eChi)
                          else
                            (RandProg.ofFreeM (findParentProg c Y')).bind fun op ↦
                              .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi))) ≤
              (((2 * d + 1) * n : ℕ) : ℝ≥0∞) +
                ((n : ℝ≥0∞) +
                  (expectedTime compOracleFn (getEdgesWithSepProg findSep fuel' Y) +
                    (((chi.map fun X ↦ expectedTime compOracleFn
                      (getEdgesWithSepProg findSep fuel' X)).sum + (n : ℝ≥0∞)) +
                      ((2 * n : ℕ) : ℝ≥0∞)))) := by
            refine expectedTime_bind_le _ _ _ (evalDist_ofFreeM_none_eq_zero _ _) hwork_chi
              fun chi' _ _ hchisup ↦ ?_
            obtain ⟨hchiEq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hchisup
            subst hchiEq
            refine expectedTime_bind_le _ _ _ (evalDist_ofFreeM_none_eq_zero _ _) hwork_part
              fun pair _ _ hpairsup ↦ ?_
            obtain ⟨hpairEq, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hpairsup
            subst hpairEq
            exact hstep2
          refine hstep1.trans ?_
          have hconst_eq : (((2 * d + 1) * n : ℕ) : ℝ≥0∞) + (n : ℝ≥0∞) + (n : ℝ≥0∞) +
              ((2 * n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _)]
            congr 1
            push_cast
            ring
          exact le_of_eq (by
            calc _ = ((((2 * d + 1) * n : ℕ) : ℝ≥0∞) + (n : ℝ≥0∞) + (n : ℝ≥0∞) +
                    ((2 * n : ℕ) : ℝ≥0∞)) +
                  (expectedTime compOracleFn (getEdgesWithSepProg findSep fuel' Y) +
                    (chi.map fun X ↦ expectedTime compOracleFn
                      (getEdgesWithSepProg findSep fuel' X)).sum) := by ring
              _ = _ := by rw [hconst_eq])
        by_cases hYne : Y = []
        · refine ⟨subChi, hbdChi, by rw [hmapChi]; omega, ?_⟩
          have hYtime0 : expectedTime compOracleFn (getEdgesWithSepProg findSep fuel' Y) = 0 := by
            rw [hYne]
            cases fuel' with
            | zero => simp [getEdgesWithSepProg]
            | succ f'' => rw [getEdgesWithSepProg, dite_eq_left (by simp), expectedTime_pure]
          simpa [hYtime0, hsumChi] using hdet_and_rec
        · have hYSR : SingleRooted Y.toFinset := by
            rw [hYset]
            refine singleRooted_sdiff_subtree hSR ?_
            rw [← hYset]
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil Y hYne
            exact ⟨y, List.mem_toFinset.mpr hy⟩
          have hYdeg : maxTreeDeg Y.toFinset ≤ d := by
            have hconv : IsConvexIn H Y.toFinset :=
              hYset.symm ▸ (sdiff_subtree_isUpwardClosedIn H c).isConvexIn
            exact le_trans (maxTreeDeg_le_of_isConvexIn hSR hYSR hconv) hdeg
          have hY1 : 1 ≤ Y.length := List.length_pos_of_ne_nil hYne
          have hYsh : (Y.length : ℝ) ≤ shrink * (n : ℝ) := by
            rw [hYlen_eq, ← hcard]; exact hYshrink
          let pY : Σ m, Inst m := ⟨Y.length, ⟨(Y, fuel'), hndY, hYSR, hYdeg, rfl, by omega⟩⟩
          refine ⟨pY :: subChi, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hY1, hYsh⟩
            · exact hbdChi p hp'
          · simp only [List.map_cons, List.sum_cons, pY, hmapChi]
            exact hY_add_chi
          · simpa [pY, cost, hsumChi] using hdet_and_rec
      classical
      let subOf : Option (α × ℕ × ℕ) → List (Σ m, Inst m) := fun res ↦
        if h : ∃ (c : α) (q t : ℕ), res = some (c, q, t) ∧
            some (c, q, t) ∈ (evalDist compOracleFn (findSep xs hne)).support then
          let c := h.choose
          (hsub_make c (hSepSize c h.choose_spec.choose h.choose_spec.choose_spec.choose
            h.choose_spec.choose_spec.choose_spec.2)).choose
        else []
      refine ⟨Option (α × ℕ × ℕ), evalDist compOracleFn (findSep xs hne), subOf, ?_, ?_⟩
      · intro res hres
        cases res with
        | none => exact absurd hSepNone ((PMF.mem_support_iff _ _).mp hres)
        | some p =>
          rcases p with ⟨c, q, t⟩
          have hex : ∃ (c' : α) (q' t' : ℕ), some (c, q, t) = some (c', q', t') ∧
              some (c', q', t') ∈ (evalDist compOracleFn (findSep xs hne)).support :=
            ⟨c, q, t, rfl, hres⟩
          dsimp only [subOf]
          rw [dite_eq_left hex]
          have hspec := (hsub_make hex.choose (hSepSize hex.choose hex.choose_spec.choose
            hex.choose_spec.choose_spec.choose
            hex.choose_spec.choose_spec.choose_spec.2)).choose_spec
          exact ⟨hspec.1, hspec.2.1⟩
      · dsimp only [cost]
        rw [getEdgesWithSepProg, dite_eq_right h1, expectedTime_bind]
        let rest : α → RandProg α (List (α × α)) := fun c ↦
          (RandProg.ofFreeM (getSubtreesOfChildrenProg c xs)).bind fun chi ↦
            (RandProg.ofFreeM (partitionSubtreeProg c xs)).bind fun pair ↦
              let Y := pair.2
              (getEdgesWithSepProg findSep fuel' Y).bind fun eY ↦
                (mapEdgesChildrenProg (getEdgesWithSepProg findSep fuel') c chi).bind
                  fun eChi ↦
                    if Y.isEmpty then .pure (eY ++ eChi)
                    else
                      (RandProg.ofFreeM (findParentProg c Y)).bind fun op ↦
                        .pure (Option.elim op (eY ++ eChi) fun p ↦ (p, c) :: (eY ++ eChi))
        have hsum_le :
            (∑' res : Option (α × ℕ × ℕ), evalDist compOracleFn (findSep xs hne) res *
              match res with
              | none => ⊤
              | some (c, _, _) => expectedTime compOracleFn (rest c)) ≤
            ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) +
              ∑' res, evalDist compOracleFn (findSep xs hne) res *
                ((subOf res).map fun p ↦ cost p.1 p.2).sum := by
          have hpt : ∀ res : Option (α × ℕ × ℕ),
              evalDist compOracleFn (findSep xs hne) res *
                (match res with
                  | none => ⊤
                  | some (c, _, _) => expectedTime compOracleFn (rest c)) ≤
              evalDist compOracleFn (findSep xs hne) res *
                ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) +
              evalDist compOracleFn (findSep xs hne) res *
                ((subOf res).map fun p ↦ cost p.1 p.2).sum := by
            intro res
            cases res with
            | none => simp [hSepNone]
            | some p =>
              rcases p with ⟨c, q, t⟩
              by_cases h0 : evalDist compOracleFn (findSep xs hne) (some (c, q, t)) = 0
              · simp [h0]
              · have hres : some (c, q, t) ∈ (evalDist compOracleFn (findSep xs hne)).support :=
                  (PMF.mem_support_iff _ _).mpr h0
                have hex : ∃ (c' : α) (q' t' : ℕ), some (c, q, t) = some (c', q', t') ∧
                    some (c', q', t') ∈ (evalDist compOracleFn (findSep xs hne)).support :=
                  ⟨c, q, t, rfl, hres⟩
                have hcEq : hex.choose = c :=
                  (Prod.mk.inj (Option.some.inj
                    hex.choose_spec.choose_spec.choose_spec.1)).1.symm
                dsimp only [subOf]
                rw [dite_eq_left hex, ← mul_add]
                refine mul_le_mul_right ?_ _
                have hspec := (hsub_make hex.choose (hSepSize hex.choose hex.choose_spec.choose
                  hex.choose_spec.choose_spec.choose
                  hex.choose_spec.choose_spec.choose_spec.2)).choose_spec.2.2
                conv_lhs => rw [← hcEq]
                exact hspec
          calc _ ≤ ∑' res, (evalDist compOracleFn (findSep xs hne) res *
                  ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) +
                evalDist compOracleFn (findSep xs hne) res *
                  ((subOf res).map fun p ↦ cost p.1 p.2).sum) := tsum_le_tsum hpt
            _ = ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) +
                ∑' res, evalDist compOracleFn (findSep xs hne) res *
                  ((subOf res).map fun p ↦ cost p.1 p.2).sum := by
                rw [tsum_add, ENNReal.tsum_mul_right,
                  (evalDist compOracleFn (findSep xs hne)).tsum_coe, one_mul]
        calc _ ≤ expectedTime compOracleFn (findSep xs hne) +
                (ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ)) +
                  ∑' res, evalDist compOracleFn (findSep xs hne) res *
                    ((subOf res).map fun p ↦ cost p.1 p.2).sum) := add_le_add le_rfl hsum_le
          _ = (expectedTime compOracleFn (findSep xs hne) +
                ENNReal.ofReal ((2 * (d : ℝ) + 5) * (n : ℝ))) +
                ∑' res, evalDist compOracleFn (findSep xs hne) res *
                  ((subOf res).map fun p ↦ cost p.1 p.2).sum := (add_assoc ..).symm
          _ ≤ ENNReal.ofReal (C * f n) +
                ∑' res, evalDist compOracleFn (findSep xs hne) res *
                  ((subOf res).map fun p ↦ cost p.1 p.2).sum :=
              add_le_add (hcard ▸ hSepTime) le_rfl

end SeparatorEdgesFramework

end Papers.arxiv_2205_15912
