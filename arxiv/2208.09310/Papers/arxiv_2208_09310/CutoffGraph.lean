module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.EulerianTour
public import Papers.arxiv_2208_09310.ArrivalWords

import Mathlib.Tactic.Linarith

/-!
# Finite Cutoff Graphs $M^{\le k}$, Anchored Eulerian Tours, and Directed Tree Distances

Formalizes the finite cutoff graph $M^{\le k}$ (§5.2), its `(k, [0])`-anchored Eulerian tour
and $T$-graph balance, general directed-tree distance APIs `directedTreeDist` and
`isOutArborescence_of_dist_step`, and the first-arrival out-arborescence `cutoffTreeEdges` /
`cutoffTreeDist` of Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima*
(`arXiv:2208.09310v2`), under standard Lean axioms.

## Main declarations

- `CutoffVert`, `CutoffEdge`, `cutoffGraph`, `finite_cutoffVert`, `finite_cutoffEdge`,
  `boundaryEdge_cutoff_iff`: finite cutoff multigraph $M^{\le k}$ on vertices with weight `v ≤ k`.
- `cutoffRoot`, `cutoffTour`, `isAnchoredEulerianTour_cutoffTour`, `isBalanced_cutoffGraph`,
  `mrscSin_cutoffRoot_eq_one`, `mrscArrivalWord_cutoffRoot_eq`, `tgt_cutoff_src_le_of_ne_root`:
  `(k, [0])`-anchored Eulerian tour, $T$-graph balance, and root arrival-word structure.
- `directedTreeDist`, `directedTreeDist_eq_length`, `directedTreeDist_tgt`,
  `isOutArborescence_of_dist_step`, `directedTreeDist_eq_of_step`: distance in a rooted
  out-arborescence and potential criterion for out-arborescences.
- `cutoffTreeEdges`, `isOutArborescence_cutoffTreeEdges`,
  `head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges`, `cutoffTreeDist`: first-arrival spanning
  out-arborescence $T^{\le k}$ of $M^{\le k}$ and root distances.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §5.2)

- Defs (1833–1839) & Prop. `image works` (1845–1913, cutoff $T$-graph part): `CutoffVert`,
  `CutoffEdge`, `cutoffGraph`, `cutoffRoot`, `cutoffTour`, `isAnchoredEulerianTour_cutoffTour`,
  `isBalanced_cutoffGraph`, `cutoffTreeEdges`, `isOutArborescence_cutoffTreeEdges`,
  `cutoffTreeDist`.

-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

private theorem finite_of_imp {α : Type*} {P Q : α → Prop} [Finite {a : α // P a}]
    (hPQ : ∀ a, Q a → P a) : Finite {a : α // Q a} :=
  Finite.of_injective (fun x ↦ (⟨x.1, hPQ x.1 x.2⟩ : {a : α // P a}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private theorem filter_map_eq {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).filter p = (l.filter (fun a ↦ p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.filter_cons, ih]; split_ifs <;> rfl

private theorem eq_of_perm_of_pairwise_lt :
    ∀ {l₁ l₂ : List ℤ}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: _, b :: _, hp, h₁, h₂ => by
    obtain ⟨ha₁, ht₁⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb₂, ht₂⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb'; · rfl
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha'; · rfl
      exact absurd ((ha₁ b hb').trans (hb₂ a ha')) (lt_irrefl a)
    subst hab; exact congrArg (a :: ·)
      (eq_of_perm_of_pairwise_lt (by simpa using List.cons_perm_iff_perm_erase.mp hp) ht₁ ht₂)

/-! ### 1. Finite cutoff multigraph $M^{\le k}$, Eulerian tour, and $T$-graph balance -/

/-- Vertices of $M^{\le k}$: active vertices `(v, i)` of `M_{r,s,c}(lam)` with `v ≤ k`. -/
abbrev CutoffVert (r s c : ℕ) (lam : YoungDiagram) (k : ℤ) : Type :=
  {u : ℤ × ZMod c // IsMrscVert r s c lam u ∧ u.1 ≤ k}

/-- Edges of $M^{\le k}$: boundary edges whose source and target both have weight `≤ k`. -/
abbrev CutoffEdge (r s c : ℕ) (lam : YoungDiagram) (k : ℤ) : Type :=
  {e : BoundaryEdge lam //
    ((mrscAmbientGraph r s c lam).src e).1 ≤ k ∧
      ((mrscAmbientGraph r s c lam).tgt e).1 ≤ k}

/-- Induced finite SE directed multigraph $M^{\le k}$ on `CutoffVert` and `CutoffEdge`. -/
def cutoffGraph (r s c : ℕ) (lam : YoungDiagram) (k : ℤ) :
    SEMultigraph (CutoffVert r s c lam k) (CutoffEdge r s c lam k) where
  src e := ⟨(mrscAmbientGraph r s c lam).src e.1, ⟨(boundaryGraph lam).src e.1, rfl⟩, e.2.1⟩
  tgt e := ⟨(mrscAmbientGraph r s c lam).tgt e.1, ⟨(boundaryGraph lam).tgt e.1, rfl⟩, e.2.2⟩
  dir e := e.1.dir

theorem cutoffGraph_def (r s c : ℕ) (lam : YoungDiagram) (k : ℤ) :
    cutoffGraph r s c lam k =
      ⟨⟨fun e ↦ ⟨(mrscAmbientGraph r s c lam).src e.1, ⟨(boundaryGraph lam).src e.1, rfl⟩, e.2.1⟩,
        fun e ↦ ⟨(mrscAmbientGraph r s c lam).tgt e.1, ⟨(boundaryGraph lam).tgt e.1, rfl⟩, e.2.2⟩⟩,
        fun e ↦ e.1.dir⟩ := by rw [cutoffGraph]

@[simp, grind =] theorem cutoffGraph_src_coe (r s c : ℕ) (lam : YoungDiagram) (k : ℤ)
    (e : CutoffEdge r s c lam k) :
    ((cutoffGraph r s c lam k).src e : ℤ × ZMod c) = (mrscAmbientGraph r s c lam).src e.1 := by
  rw [cutoffGraph_def]

@[simp, grind =] theorem cutoffGraph_tgt_coe (r s c : ℕ) (lam : YoungDiagram) (k : ℤ)
    (e : CutoffEdge r s c lam k) :
    ((cutoffGraph r s c lam k).tgt e : ℤ × ZMod c) = (mrscAmbientGraph r s c lam).tgt e.1 := by
  rw [cutoffGraph_def]

@[simp, grind =] theorem cutoffGraph_dir (r s c : ℕ) (lam : YoungDiagram) (k : ℤ)
    (e : CutoffEdge r s c lam k) : (cutoffGraph r s c lam k).dir e = e.1.dir := by
  rw [cutoffGraph_def]

/-- For `0 < r` and `0 < s`, `CutoffVert r s c lam k` is finite. -/
theorem finite_cutoffVert {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (lam : YoungDiagram) (k : ℤ) : Finite (CutoffVert r s c lam k) := by
  classical
  by_cases hemp : IsEmpty (CutoffVert r s c lam k)
  · exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _ hemp)
  obtain ⟨u₀⟩ := not_isEmpty_iff.mp hemp
  have hk0 : 0 ≤ k := u₀.2.1.fst_nonneg.trans u₀.2.2
  let f : Fin (k.toNat + 1) × Fin (k.toNat + 1) → CutoffVert r s c lam k := fun ⟨x, y⟩ ↦
    if h : IsMrscVert r s c lam (mrscVertexMap r s c (x.1, y.1)) ∧
        (mrscVertexMap r s c (x.1, y.1)).1 ≤ k then ⟨_, h⟩ else u₀
  refine Finite.of_surjective f fun u ↦ ?_
  obtain ⟨⟨p, hp⟩, hu⟩ := u.2.1
  have hwt : (s : ℤ) * p.1 + (r : ℤ) * p.2 ≤ k := by
    have := congrArg Prod.fst hu; rw [mrscVertexMap_apply] at this; linarith [u.2.2]
  have : (p.1 : ℤ) ≤ (s : ℤ) * p.1 := by nlinarith
  have : (p.2 : ℤ) ≤ (r : ℤ) * p.2 := by nlinarith
  refine ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩), Subtype.ext ?_⟩
  have hc : IsMrscVert r s c lam (mrscVertexMap r s c p) ∧ (mrscVertexMap r s c p).1 ≤ k :=
    ⟨⟨⟨p, hp⟩, rfl⟩, hu.symm ▸ u.2.2⟩
  dsimp only [f]; simp only [dite_eq_left hc]; exact hu

private theorem abs_boundaryEdgeIndex_le_cutoff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {k : ℤ} (e : CutoffEdge r s c lam k) :
    0 ≤ k ∧ -k ≤ boundaryEdgeIndex e.1 ∧ boundaryEdgeIndex e.1 ≤ k := by
  have : (s : ℤ) * e.1.tgtPt.1 + (r : ℤ) * e.1.tgtPt.2 ≤ k := e.2.2
  have : (e.1.tgtPt.1 : ℤ) ≤ (s : ℤ) * e.1.tgtPt.1 := by nlinarith
  have : (e.1.tgtPt.2 : ℤ) ≤ (r : ℤ) * e.1.tgtPt.2 := by nlinarith
  rw [boundaryEdgeIndex_def]; refine ⟨?_, ?_, ?_⟩ <;> omega

/-- For `0 < r` and `0 < s`, `CutoffEdge r s c lam k` is finite. -/
theorem finite_cutoffEdge {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (lam : YoungDiagram) (k : ℤ) : Finite (CutoffEdge r s c lam k) := by
  by_cases hk : k < 0
  · exact @Finite.of_fintype _ (@Fintype.ofIsEmpty _
      ⟨fun e ↦ by linarith [(abs_boundaryEdgeIndex_le_cutoff hr hs e).1]⟩)
  refine Finite.of_injective (fun e : CutoffEdge r s c lam k ↦
      (⟨(boundaryEdgeIndex e.1 + k).toNat, by
        have := abs_boundaryEdgeIndex_le_cutoff hr hs e; omega⟩ : Fin (2 * k + 1).toNat))
    fun e₁ e₂ h ↦ Subtype.ext ((bijective_boundaryEdgeIndex lam).1 (by
      have := abs_boundaryEdgeIndex_le_cutoff hr hs e₁
      have := abs_boundaryEdgeIndex_le_cutoff hr hs e₂
      have := Fin.mk.inj h; omega))

theorem mrscVertexMap_yAxis_cutoff {r s c k k₁ : ℕ} (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) : mrscVertexMap r s c (0, k₁ * s) = ((k : ℤ), 0) := by
  obtain ⟨q, hqc⟩ := hc_dvd; rw [mrscVertexMap_apply]
  exact Prod.ext (by rw [hk]; push_cast; ring) (by rw [hqc]; simp [mul_comm c q])

theorem mrscVertexMap_xAxis_cutoff {r s c k k₁ : ℕ} (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) : mrscVertexMap r s c (k₁ * r, 0) = ((k : ℤ), 0) := by
  obtain ⟨q, hqc⟩ := hc_dvd; rw [mrscVertexMap_apply]
  exact Prod.ext (by rw [hk]; push_cast; ring) (by rw [hqc]; simp [mul_comm c q])

theorem mrscAmbientGraph_tgt_eq_of_src_eq_of_dir_eq {r s c : ℕ} {lam μ : YoungDiagram}
    {e₁ : BoundaryEdge lam} {e₂ : BoundaryEdge μ}
    (hsrc : (mrscAmbientGraph r s c lam).src e₁ = (mrscAmbientGraph r s c μ).src e₂)
    (hdir : (mrscAmbientGraph r s c lam).dir e₁ = (mrscAmbientGraph r s c μ).dir e₂) :
    (mrscAmbientGraph r s c lam).tgt e₁ = (mrscAmbientGraph r s c μ).tgt e₂ := by
  rcases SEDir.eq_south_or_eq_east ((mrscAmbientGraph r s c lam).dir e₁) with hS | hE
  · rw [mrscAmbientGraph_tgt_of_dir_south hS,
      mrscAmbientGraph_tgt_of_dir_south (hdir.symm.trans hS), hsrc]
  · rw [mrscAmbientGraph_tgt_of_dir_east hE,
      mrscAmbientGraph_tgt_of_dir_east (hdir.symm.trans hE), hsrc]

theorem colLen_zero_le_of_le_rskDiagram {r s k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    lam.colLen 0 ≤ k₁ * s := not_lt.mp fun hlt ↦ by
  have := topRight_weight_le_of_le_rskDiagram hr hs hle (k₁ * s, 0) (mem_iff_lt_colLen.mpr hlt)
  dsimp only at this; nlinarith

theorem rowLen_zero_le_of_le_rskDiagram {r s k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    lam.rowLen 0 ≤ k₁ * r := not_lt.mp fun hlt ↦ by
  have := topRight_weight_le_of_le_rskDiagram hr hs hle (0, k₁ * r) (mem_iff_lt_rowLen.mpr hlt)
  dsimp only at this; nlinarith

theorem boundaryTour_le_neg_mul {r s k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {j : ℤ} (hj : j ≤ -((k₁ * s : ℕ) : ℤ)) :
    ∃ hS : IsBoundarySouthStep lam 0 (-j).toNat, boundaryTour lam j = .south 0 (-j).toNat hS := by
  have hS : IsBoundarySouthStep lam 0 (-j).toNat := (isBoundarySouthStep_def _ _ _).mpr
    (Or.inl ⟨rfl, by have := colLen_zero_le_of_le_rskDiagram hr hs hk hle; omega⟩)
  refine ⟨hS, ?_⟩
  have hb := boundaryTour_boundaryEdgeIndex (BoundaryEdge.south 0 (-j).toNat hS)
  rwa [show boundaryEdgeIndex (.south 0 (-j).toNat hS) = j by rw [boundaryEdgeIndex_south]; omega]
    at hb

theorem boundaryTour_gt_mul {r s k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {j : ℤ} (hj : ((k₁ * r : ℕ) : ℤ) < j) :
    ∃ hE : IsBoundaryEastStep lam (j - 1).toNat 0,
      boundaryTour lam j = .east (j - 1).toNat 0 hE := by
  have hE : IsBoundaryEastStep lam (j - 1).toNat 0 := (isBoundaryEastStep_def _ _ _).mpr
    (Or.inl ⟨rfl, by have := rowLen_zero_le_of_le_rskDiagram hr hs hk hle; omega⟩)
  refine ⟨hE, ?_⟩
  have hb := boundaryTour_boundaryEdgeIndex (BoundaryEdge.east (j - 1).toNat 0 hE)
  rwa [show boundaryEdgeIndex (.east (j - 1).toNat 0 hE) = j by rw [boundaryEdgeIndex_east]; omega]
    at hb

theorem cutoffIdx_spec {r s k₁ : ℕ} {j : ℤ}
    (hlo : -((k₁ * s : ℕ) : ℤ) < j) (hhi : j ≤ ((k₁ * r : ℕ) : ℤ)) :
    (j - (-((k₁ * s : ℕ) : ℤ) + 1)).toNat < (r + s) * k₁ ∧
      -((k₁ * s : ℕ) : ℤ) + 1 + ((j - (-((k₁ * s : ℕ) : ℤ) + 1)).toNat : ℤ) = j := by
  have hk_sum : (((r + s) * k₁ : ℕ) : ℤ) = ((k₁ * s : ℕ) : ℤ) + ((k₁ * r : ℕ) : ℤ) := by
    push_cast; ring
  have hj0 : 0 ≤ j - (-((k₁ * s : ℕ) : ℤ) + 1) := by omega
  exact ⟨by rw [← Int.ofNat_lt, Int.toNat_of_nonneg hj0, hk_sum]; omega, by omega⟩

/-- When `k = r * s * k₁` and `lam ≤ rskDiagram r s k`, an edge lies in `M^{\le k}` iff its
boundary tour index satisfies `-(k₁ * s) < j ≤ k₁ * r`. -/
theorem boundaryEdge_cutoff_iff {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (e : BoundaryEdge lam) :
    ((mrscAmbientGraph r s c lam).src e).1 ≤ (k : ℤ) ∧
      ((mrscAmbientGraph r s c lam).tgt e).1 ≤ (k : ℤ) ↔
      -((k₁ * s : ℕ) : ℤ) < boundaryEdgeIndex e ∧ boundaryEdgeIndex e ≤ ((k₁ * r : ℕ) : ℤ) := by
  have hbdd := topRight_weight_le_of_le_rskDiagram hr hs hle
  have hk_r : (k : ℤ) = (r : ℤ) * ((k₁ * s : ℕ) : ℤ) := by rw [hk]; push_cast; ring
  have hk_s : (k : ℤ) = (s : ℤ) * ((k₁ * r : ℕ) : ℤ) := by rw [hk]; push_cast; ring
  cases e with
  | south x y hS =>
    simp only [mrscAmbientGraph_src, mrscAmbientGraph_tgt, BoundaryEdge.srcPt_south,
      BoundaryEdge.tgtPt_south, mrscVertexMap_apply, boundaryEdgeIndex_south]
    refine ⟨fun ⟨hsrc, _⟩ ↦ ?_, fun ⟨hlo, _⟩ ↦ ?_⟩
    · have hsrcN : s * x + r * (y + 1) ≤ r * s * k₁ := hk ▸ (by exact_mod_cast hsrc)
      have h1 : r * (y + 1) ≤ r * (k₁ * s) := by nlinarith
      have h2 := Nat.le_of_mul_le_mul_left h1 hr
      have hx1 : s * x ≤ s * (k₁ * r) := by nlinarith
      have hx2 := Nat.le_of_mul_le_mul_left hx1 hs
      omega
    · have hsrc : (s : ℤ) * x + (r : ℤ) * ((y : ℤ) + 1) ≤ k := by
        rcases Nat.eq_zero_or_pos x with rfl | hxpos
        · rw [Nat.cast_zero, mul_zero, zero_add, hk_r]
          exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
        · have hb := hbdd (y, x - 1) (mem_iff_lt_rowLen.mpr
            (by rw [← isBoundarySouthStep_iff.mp hS]; omega))
          dsimp only at hb; rw [show x - 1 + 1 = x by omega] at hb; exact_mod_cast hb
      exact ⟨hsrc, by nlinarith⟩
  | east x y hE =>
    simp only [mrscAmbientGraph_src, mrscAmbientGraph_tgt, BoundaryEdge.srcPt_east,
      BoundaryEdge.tgtPt_east, mrscVertexMap_apply, boundaryEdgeIndex_east]
    refine ⟨fun ⟨_, htgt⟩ ↦ ?_, fun ⟨_, hhi⟩ ↦ ?_⟩
    · have htgtN : s * (x + 1) + r * y ≤ r * s * k₁ := hk ▸ (by exact_mod_cast htgt)
      have h1 : s * (x + 1) ≤ s * (k₁ * r) := by nlinarith
      have h2 := Nat.le_of_mul_le_mul_left h1 hs
      have hy1 : r * y ≤ r * (k₁ * s) := by nlinarith
      have hy2 := Nat.le_of_mul_le_mul_left hy1 hr
      omega
    · have htgt : (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * y ≤ k := by
        rcases Nat.eq_zero_or_pos y with rfl | hypos
        · rw [Nat.cast_zero, mul_zero, add_zero, hk_s]
          exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
        · have hb := hbdd (y - 1, x) (mem_iff_lt_colLen.mpr
            (by rw [← isBoundaryEastStep_iff.mp hE]; omega))
          dsimp only at hb; rw [show y - 1 + 1 = y by omega] at hb; exact_mod_cast hb
      exact ⟨by nlinarith, htgt⟩

/-- The root vertex `(k, [0])` of $M^{\le k}$ when `k = r * s * k₁`, `c ∣ k₁`, and
`lam ≤ rskDiagram r s k`. -/
def cutoffRoot {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    CutoffVert r s c lam k :=
  ⟨((k : ℤ), 0), ⟨⟨(0, k₁ * s), Or.inr ⟨.south 0 (k₁ * s) ((isBoundarySouthStep_def _ _ _).mpr
    (Or.inl ⟨rfl, colLen_zero_le_of_le_rskDiagram hr hs hk hle⟩)), rfl⟩⟩,
    mrscVertexMap_yAxis_cutoff hk hc_dvd⟩, le_rfl⟩

@[simp, grind =]
theorem cutoffRoot_coe {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    (cutoffRoot hr hs hk hc_dvd hle : ℤ × ZMod c) = ((k : ℤ), 0) := by rw [cutoffRoot]

/-- The `(k, [0])`-anchored Eulerian tour of `cutoffGraph r s c lam k`. -/
noncomputable def cutoffTour {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    Fin ((r + s) * k₁) → CutoffEdge r s c lam k := fun i ↦
  ⟨mrscTour r s c lam (-((k₁ * s : ℕ) : ℤ) + 1 + (i.1 : ℤ)),
    (boundaryEdge_cutoff_iff hr hs hk hle _).mpr <| by
      rw [mrscTour_apply, boundaryEdgeIndex_boundaryTour]
      have hk_sum : (((r + s) * k₁ : ℕ) : ℤ) = ((k₁ * s : ℕ) : ℤ) + ((k₁ * r : ℕ) : ℤ) := by
        push_cast; ring
      have := i.2; omega⟩

@[simp, grind =]
theorem cutoffTour_apply_coe {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) (i : Fin ((r + s) * k₁)) :
    (cutoffTour (c := c) hr hs hk hle i).1 =
      mrscTour r s c lam (-((k₁ * s : ℕ) : ℤ) + 1 + (i.1 : ℤ)) := by rw [cutoffTour]

/-- `cutoffTour` is a `(cutoffRoot)`-anchored Eulerian tour of `cutoffGraph`. -/
theorem isAnchoredEulerianTour_cutoffTour {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) :
    (cutoffGraph r s c lam k).toDirectedMultigraph.IsAnchoredEulerianTour
      (cutoffRoot hr hs hk hc_dvd hle) (cutoffTour hr hs hk hle) := by
  have hk_sum : (((r + s) * k₁ : ℕ) : ℤ) = ((k₁ * s : ℕ) : ℤ) + ((k₁ * r : ℕ) : ℤ) := by
    push_cast; ring
  refine ⟨⟨fun i₁ i₂ heq ↦ Fin.ext ?_, fun e ↦ ?_⟩, fun hm ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩,
    fun i hi ↦ Subtype.ext ?_⟩
  · have h1 := congrArg (fun x : CutoffEdge r s c lam k ↦ boundaryEdgeIndex x.1) heq
    simp only [cutoffTour_apply_coe, mrscTour_apply, boundaryEdgeIndex_boundaryTour] at h1; omega
  · have hb := (boundaryEdge_cutoff_iff hr hs hk hle e.1).mp e.2
    obtain ⟨hidx, hid⟩ := cutoffIdx_spec (r := r) (s := s) (k₁ := k₁) hb.1 hb.2
    exact ⟨⟨_, hidx⟩, Subtype.ext (by
      rw [cutoffTour_apply_coe, hid, mrscTour_apply, boundaryTour_boundaryEdgeIndex])⟩
  · obtain ⟨_, htour⟩ := boundaryTour_le_neg_mul hr hs hk hle (j := -((k₁ * s : ℕ) : ℤ)) le_rfl
    have hcirc := (isCompleteCircuit_mrscAmbientTour r s c lam).2 (-((k₁ * s : ℕ) : ℤ))
    simp only [mrscTour_apply] at hcirc
    rw [cutoffGraph_src_coe, cutoffRoot_coe, cutoffTour_apply_coe, Nat.cast_zero, add_zero,
      mrscTour_apply, ← hcirc, htour, mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_south,
      show (-(-((k₁ * s : ℕ) : ℤ))).toNat = k₁ * s by omega]
    exact mrscVertexMap_yAxis_cutoff hk hc_dvd
  · obtain ⟨_, htour⟩ := boundaryTour_gt_mul hr hs hk hle
      (j := ((k₁ * r : ℕ) : ℤ) + 1) (by omega)
    have hcirc := (isCompleteCircuit_mrscAmbientTour r s c lam).2 ((k₁ * r : ℕ) : ℤ)
    simp only [mrscTour_apply] at hcirc
    rw [cutoffGraph_tgt_coe, cutoffRoot_coe, cutoffTour_apply_coe,
      show -((k₁ * s : ℕ) : ℤ) + 1 + (((r + s) * k₁ - 1 : ℕ) : ℤ) = ((k₁ * r : ℕ) : ℤ) by omega,
      mrscTour_apply, hcirc, htour, mrscAmbientGraph_src, BoundaryEdge.srcPt_east,
      show ((((k₁ * r : ℕ) : ℤ) + 1 - 1).toNat) = k₁ * r by omega]
    exact mrscVertexMap_xAxis_cutoff hk hc_dvd
  · have hcirc := (isCompleteCircuit_mrscAmbientTour r s c lam).2
      (-((k₁ * s : ℕ) : ℤ) + 1 + (i : ℤ))
    rw [cutoffGraph_tgt_coe, cutoffGraph_src_coe, cutoffTour_apply_coe, cutoffTour_apply_coe]
    convert hcirc using 2; simp [add_assoc]

/-- For `k = r * s * k₁`, `c ∣ k₁`, and `lam ≤ rskDiagram r s k`, `cutoffGraph r s c lam k` is
balanced (a $T$-graph). -/
theorem isBalanced_cutoffGraph {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) :
    (cutoffGraph r s c lam k).toDirectedMultigraph.IsTGraph :=
  (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).isTGraph

/-- For `k = r * s * k₁`, `c ∣ k₁`, and `lam ≤ rskDiagram r s k`, $\mathrm{Sin}(k, 0) = 1$. -/
theorem mrscSin_cutoffRoot_eq_one {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) : mrscSin r s c lam ((k : ℤ), 0) = 1 := by
  obtain ⟨q, hqc⟩ := hc_dvd
  have hmod0 : ((-((k₁ * s : ℕ) : ℤ) : ℤ) : ZMod c) = 0 := by rw [hqc]; simp [mul_comm c q]
  have hdiv : (k : ℤ) / r = ((k₁ * s : ℕ) : ℤ) := by
    rw [hk, show ((r * s * k₁ : ℕ) : ℤ) = ((k₁ * s : ℕ) : ℤ) * r by push_cast; ring,
      Int.mul_ediv_cancel _ (by positivity)]
  have hiff : ∀ j : ℤ, IsMrscArrival r s c lam ((k : ℤ), 0) .south j ↔
      j = -((k₁ * s : ℕ) : ℤ) := fun j ↦ by
    rw [mem_south_arrival_iff_of_gt_sub_bound hr hs
      (topRight_weight_le_of_le_rskDiagram hr hs hle) (by omega), hdiv, hmod0]
    exact ⟨fun ⟨_, _, hj⟩ ↦ hj, fun hj ↦ ⟨⟨((k₁ * s : ℕ) : ℤ), by rw [hk]; push_cast; ring⟩,
      rfl, hj⟩⟩
  rw [mrscSin_def, Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  exact (Nat.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨_, rfl⟩,
    fun ⟨_, h⟩ ↦ Subtype.ext h.symm, fun _ ↦ rfl⟩).trans Nat.card_unique

/-- In `M_{r,s,c}(lam)` (`lam ≤ rskDiagram r s k`, `k = r * s * k₁`, `c ∣ k₁`), the arrival word
at `(k, [0])` starts with `.south` followed by `mrscEin r s c lam (k, 0)` copies of `.east`. -/
theorem mrscArrivalWord_cutoffRoot_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) :
    mrscArrivalWord r s c lam ((k : ℤ), 0) =
      .south :: List.replicate (mrscEin r s c lam ((k : ℤ), 0)) .east := by
  have hS1 := mrscSin_cutoffRoot_eq_one hr hs hk hc_dvd hle
  have hlen : (mrscArrivalWord r s c lam ((k : ℤ), 0)).length =
      mrscEin r s c lam ((k : ℤ), 0) + 1 := by rw [length_mrscArrivalWord hr hs, hS1]
  obtain ⟨_, htour0⟩ := boundaryTour_le_neg_mul hr hs hk hle (j := -((k₁ * s : ℕ) : ℤ)) le_rfl
  have hidx_mem : -((k₁ * s : ℕ) : ℤ) ∈ mrscArrivalIndices r s c lam ((k : ℤ), 0) := by
    rw [mem_mrscArrivalIndices_iff hr hs, mrscTour_apply, htour0, mrscAmbientGraph_tgt,
      BoundaryEdge.tgtPt_south, show (-(-((k₁ * s : ℕ) : ℤ))).toNat = k₁ * s by omega]
    exact mrscVertexMap_yAxis_cutoff hk hc_dvd
  have hmin : ∀ j ∈ mrscArrivalIndices r s c lam ((k : ℤ), 0), -((k₁ * s : ℕ) : ℤ) ≤ j :=
    fun j hj ↦ not_lt.mp fun hlt ↦ by
      rw [mem_mrscArrivalIndices_iff hr hs] at hj
      obtain ⟨_, htour⟩ := boundaryTour_le_neg_mul hr hs hk hle hlt.le
      have hwt : (r : ℤ) * ((-j).toNat : ℤ) = k := by
        simpa [mrscTour_apply, htour, mrscAmbientGraph_tgt, mrscVertexMap_apply] using
          congrArg Prod.fst hj
      have : (r : ℤ) * ((k₁ * s : ℕ) : ℤ) = k := by rw [hk]; push_cast; ring
      nlinarith [show ((k₁ * s : ℕ) : ℤ) < ((-j).toNat : ℤ) by omega]
  have hhd_dir : (mrscArrivalWord r s c lam ((k : ℤ), 0)).head? = some .south := by
    rw [mrscArrivalWord_def, List.head?_map]
    cases hidx : mrscArrivalIndices r s c lam ((k : ℤ), 0) with
    | nil => rw [hidx] at hidx_mem; simp at hidx_mem
    | cons a tl =>
      have hp := pairwise_lt_mrscArrivalIndices r s c lam ((k : ℤ), 0)
      rw [hidx, List.pairwise_cons] at hp
      rw [hidx] at hidx_mem
      have ha_le : a ≤ -((k₁ * s : ℕ) : ℤ) :=
        (List.mem_cons.mp hidx_mem).elim (fun h ↦ h.symm.le) fun h' ↦ (hp.1 _ h').le
      have ha_ge : -((k₁ * s : ℕ) : ℤ) ≤ a := hmin a (hidx ▸ List.mem_cons_self)
      rw [show a = -((k₁ * s : ℕ) : ℤ) by omega, List.head?_cons, Option.map_some,
        mrscAmbientGraph_dir, mrscTour_apply, htour0]; rfl
  cases hw : mrscArrivalWord r s c lam ((k : ℤ), 0) with
  | nil => simp [hw] at hhd_dir
  | cons d tl =>
    rw [hw, List.head?_cons, Option.some.injEq] at hhd_dir; subst hhd_dir
    have hS_tl : tl.count .south = 0 := by
      have hc := count_south_mrscArrivalWord (c := c) hr hs lam ((k : ℤ), 0)
      rw [hw, hS1, List.count_cons_self] at hc; omega
    have hall_E : tl = List.replicate tl.length .east := List.eq_replicate_iff.mpr
      ⟨rfl, fun x hx ↦ SEDir.ne_south_iff.mp fun hxs ↦ by
        have := List.count_pos_iff.mpr (hxs ▸ hx); omega⟩
    rw [hw, List.length_cons, Nat.add_right_cancel_iff] at hlen; rw [hall_E, hlen]

/-- Every edge arriving at a cutoff vertex `u ≠ (k, [0])` has source weight `≤ k`. -/
theorem tgt_cutoff_src_le_of_ne_root {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {e : BoundaryEdge lam}
    (htgt : ((mrscAmbientGraph r s c lam).tgt e).1 ≤ (k : ℤ))
    (hne : (mrscAmbientGraph r s c lam).tgt e ≠ ((k : ℤ), 0)) :
    ((mrscAmbientGraph r s c lam).src e).1 ≤ (k : ℤ) := by
  by_contra hgt; push Not at hgt
  cases e with
  | east x y _ =>
    simp only [mrscAmbientGraph_src, BoundaryEdge.srcPt_east, mrscVertexMap_apply] at hgt
    simp only [mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_east, mrscVertexMap_apply] at htgt
    push_cast at htgt; nlinarith
  | south x y hs_step =>
    have hwt : (k : ℤ) - r < ((mrscAmbientGraph r s c lam).tgt (.south x y hs_step)).1 := by
      simp only [mrscAmbientGraph_src, BoundaryEdge.srcPt_south, mrscVertexMap_apply] at hgt
      simp only [mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_south, mrscVertexMap_apply]
      push_cast at hgt ⊢; linarith
    obtain ⟨rfl, hy_wt, _⟩ := south_on_yAxis_of_gt_sub_bound (c := c)
      (topRight_weight_le_of_le_rskDiagram hr hs hle) hwt hs_step rfl
    have hk_mul : (k : ℤ) = (r : ℤ) * ((k₁ * s : ℕ) : ℤ) := by rw [hk]; push_cast; ring
    have hlt_mul : (r : ℤ) * ((k₁ * s : ℕ) : ℤ) < (r : ℤ) * ((y : ℤ) + 1) := by
      rw [← hk_mul]; simpa [mrscAmbientGraph_src, mrscVertexMap_apply] using hgt
    have hle_mul : (r : ℤ) * (y : ℤ) ≤ (r : ℤ) * ((k₁ * s : ℕ) : ℤ) := by
      rw [← hk_mul, ← hy_wt]; exact htgt
    have : y = k₁ * s := by
      have := le_of_mul_le_mul_left hle_mul (by positivity)
      have := lt_of_mul_lt_mul_left hlt_mul (by positivity)
      omega
    subst this; exact hne (mrscVertexMap_yAxis_cutoff hk hc_dvd)

theorem cutoffEdge_tgt_root_dir_east {r s c k : ℕ} (hr : 0 < r)
    {lam : YoungDiagram} (e : CutoffEdge r s c lam k)
    (ht : ((cutoffGraph r s c lam k).tgt e : ℤ × ZMod c) = ((k : ℤ), 0)) :
    e.1.dir = .east := by
  rcases SEDir.eq_south_or_eq_east e.1.dir with hS | hE
  · have hwt := congrArg Prod.fst
      (mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hS)
    rw [← cutoffGraph_tgt_coe, ht] at hwt; dsimp only at hwt; have := e.2.1; omega
  · exact hE

theorem tourArrivalList_cutoff_map_dir {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam μ : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) (hμ_le : μ ≤ rskDiagram r s k)
    {tour : Fin ((r + s) * k₁) → CutoffEdge r s c lam k}
    (htour_dir : ∀ i : Fin ((r + s) * k₁),
      (boundaryTour μ (-((k₁ * s : ℕ) : ℤ) + 1 + i.1)).dir = (tour i).1.dir)
    (hvert : ∀ i : Fin ((r + s) * k₁),
      (mrscAmbientGraph r s c μ).tgt (mrscTour r s c μ (-((k₁ * s : ℕ) : ℤ) + 1 + i.1)) =
        ((cutoffGraph r s c lam k).tgt (tour i) : ℤ × ZMod c))
    {u : CutoffVert r s c lam k} (hne : u ≠ cutoffRoot hr hs hk hc_dvd hle) :
    mrscArrivalWord r s c μ u.1 =
      (((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList tour u).map
        fun e ↦ e.1.dir) := by
  classical
  have hmap : (((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList tour u).map
        fun e ↦ e.1.dir) =
      (((List.finRange ((r + s) * k₁)).filter fun i ↦
        decide ((cutoffGraph r s c lam k).tgt (tour i) = u)).map fun i ↦ (tour i).1.dir) := by
    rw [DirectedMultigraph.tourArrivalList_eq_filter, filter_map_eq, List.map_map]; rfl
  let js' : List ℤ := ((List.finRange ((r + s) * k₁)).filter fun i ↦
    decide ((cutoffGraph r s c lam k).tgt (tour i) = u)).map
      fun i ↦ -((k₁ * s : ℕ) : ℤ) + 1 + (i.1 : ℤ)
  have hjs'_eq : js' = mrscArrivalIndices r s c μ u.1 := by
    refine eq_of_perm_of_pairwise_lt ?_ ?_ (pairwise_lt_mrscArrivalIndices r s c μ u.1)
    · refine (List.perm_ext_iff_of_nodup (List.Nodup.map (fun _ _ h ↦ Fin.ext (by omega))
        ((List.nodup_finRange _).filter _)) (nodup_mrscArrivalIndices r s c μ u.1)).mpr
        fun j ↦ ?_
      rw [mem_mrscArrivalIndices_iff hr hs]
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      refine ⟨fun ⟨i, htgt, heq⟩ ↦ heq ▸ (hvert i).trans (congrArg Subtype.val htgt), fun hj ↦ ?_⟩
      have hbd := (boundaryEdge_cutoff_iff hr hs hk hμ_le (mrscTour r s c μ j)).mp
        ⟨tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hμ_le (hj ▸ u.2.2)
          (hj ▸ fun h ↦ hne (Subtype.ext h)), hj ▸ u.2.2⟩
      rw [mrscTour_apply, boundaryEdgeIndex_boundaryTour] at hbd
      obtain ⟨hidx, hid⟩ := cutoffIdx_spec (r := r) (s := s) (k₁ := k₁) hbd.1 hbd.2
      exact ⟨⟨_, hidx⟩, Subtype.ext (by rw [← hvert ⟨_, hidx⟩, hid, hj]), hid⟩
    · rw [List.pairwise_map]
      exact (List.Pairwise.filter _ (List.pairwise_lt_finRange _)).imp fun {a b} hab ↦ by
        change (a.1 : ℕ) < b.1 at hab; omega
  rw [hmap, mrscArrivalWord_def, ← hjs'_eq, List.map_map]
  exact List.map_congr_left fun i _ ↦ htour_dir i

theorem tourArrivalList_cutoffTour_map_dir {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {u : CutoffVert r s c lam k}
    (hne : u ≠ cutoffRoot hr hs hk hc_dvd hle) :
    (((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList
      (cutoffTour hr hs hk hle) u).map fun e ↦ e.1.dir) =
      mrscArrivalWord r s c lam u.1 :=
  (tourArrivalList_cutoff_map_dir hr hs hk hc_dvd hle hle (fun _ ↦ rfl)
    (fun _ ↦ by simp [cutoffTour_apply_coe]) hne).symm

theorem map_dir_cutoffRoot_arr_eq {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {arr : CutoffVert r s c lam k → List (CutoffEdge r s c lam k)}
    (harr : (cutoffGraph r s c lam k).toDirectedMultigraph.IsArrivalAssignment arr) :
    (arr (cutoffRoot hr hs hk hc_dvd hle)).map (fun e ↦ e.1.dir) =
      List.replicate (mrscEin r s c lam ((k : ℤ), 0)) .east := by
  have _ := finite_cutoffEdge hr hs c lam k
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  let rt := cutoffRoot hr hs hk hc_dvd hle
  refine List.eq_replicate_iff.mpr ⟨?_, fun d hd ↦ ?_⟩
  · rw [List.length_map, harr.length_eq_indeg, DirectedMultigraph.indeg_def,
      DirectedMultigraph.inEdges_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
      mrscEin_eq_card_edges]
    exact Nat.card_congr
      { toFun := fun e ↦ ⟨e.1.1, congrArg Subtype.val (Finset.mem_filter.mp e.2).2,
          cutoffEdge_tgt_root_dir_east hr e.1 (congrArg Subtype.val (Finset.mem_filter.mp e.2).2)⟩
        invFun := fun e ↦ ⟨⟨e.1, by
          have hsrc := congrArg Prod.fst (mrscAmbientGraph_src_of_dir_east e.2.2)
          dsimp only at hsrc; rw [e.2.1] at hsrc; dsimp only at hsrc
          exact ⟨by omega, by rw [e.2.1]⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext e.2.1⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact cutoffEdge_tgt_root_dir_east hr e (congrArg Subtype.val (((harr rt).2 e).mp he))

/-! ### 2. Directed tree distances and first-arrival out-arborescence `cutoffTreeEdges` -/

theorem mrscGraph_src_of_dir_east {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscGraph r s c lam).dir e = .east) :
    ((mrscGraph r s c lam).src e).1 =
      (((mrscGraph r s c lam).tgt e).1.1 - (s : ℤ), ((mrscGraph r s c lam).tgt e).1.2 - 1) := by
  simpa [mrscGraph_src_coe, mrscGraph_tgt_coe] using
    mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) h

theorem mrscGraph_src_of_dir_south {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscGraph r s c lam).dir e = .south) :
    ((mrscGraph r s c lam).src e).1 =
      (((mrscGraph r s c lam).tgt e).1.1 + (r : ℤ), ((mrscGraph r s c lam).tgt e).1.2 - 1) := by
  simpa [mrscGraph_src_coe, mrscGraph_tgt_coe] using
    mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) h

theorem mrscGraph_tgt_of_dir_east {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscGraph r s c lam).dir e = .east) :
    ((mrscGraph r s c lam).tgt e).1 =
      (((mrscGraph r s c lam).src e).1.1 + (s : ℤ), ((mrscGraph r s c lam).src e).1.2 + 1) := by
  simpa [mrscGraph_src_coe, mrscGraph_tgt_coe] using
    mrscAmbientGraph_tgt_of_dir_east (r := r) (s := s) (c := c) h

theorem mrscGraph_tgt_of_dir_south {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (h : (mrscGraph r s c lam).dir e = .south) :
    ((mrscGraph r s c lam).tgt e).1 =
      (((mrscGraph r s c lam).src e).1.1 - (r : ℤ), ((mrscGraph r s c lam).src e).1.2 + 1) := by
  simpa [mrscGraph_src_coe, mrscGraph_tgt_coe] using
    mrscAmbientGraph_tgt_of_dir_south (r := r) (s := s) (c := c) h

private def directedWalkForward {V E : Type*} {G : DirectedMultigraph V E} {T : Finset E} :
    ∀ {a b : V}, G.DirectedWalk T a b → G.op.DirectedWalk T b a
  | _, _, .nil a => .nil a
  | _, _, .cons e he hs ht rest =>
      (directedWalkForward rest).append (.cons (G := G.op) e he ht hs (.nil _))

private theorem length_directedWalkForward {V E : Type*} {G : DirectedMultigraph V E}
    {T : Finset E} {a b : V} (w : G.DirectedWalk T a b) :
    (directedWalkForward w).length = w.length := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ _ ih =>
    rw [directedWalkForward, DirectedMultigraph.DirectedWalk.length_append, ih]; rfl

/-- Tree distance from root `r` to `v` in an `r`-rooted out-arborescence `T` of `G`. -/
noncomputable def directedTreeDist {V E : Type*} (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) (v : V) : ℕ :=
  let _ := Classical.propDecidable
  if h : G.ReachesIn T r v then
    ((G.op.reachesIn_iff_nonempty_directedWalk T v r).mp
      ((G.reachesIn_op T v r).mpr h)).some.length
  else 0

theorem directedTreeDist_def {V E : Type*} (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) (v : V) :
    directedTreeDist G r T v =
      let _ := Classical.propDecidable
      if h : G.ReachesIn T r v then
        ((G.op.reachesIn_iff_nonempty_directedWalk T v r).mp
          ((G.reachesIn_op T v r).mpr h)).some.length
      else 0 := by rw [directedTreeDist]

private theorem directedTreeDist_eq_length_rev {V E : Type*} {G : DirectedMultigraph V E}
    {r : V} {T : Finset E} (hT : G.IsOutTree r T) {v : V}
    (w : G.op.DirectedWalk T v r) : directedTreeDist G r T v = w.length := by
  classical
  have hreach : G.ReachesIn T r v :=
    (G.reachesIn_op T v r).mp ((G.op.reachesIn_iff_nonempty_directedWalk T v r).mpr ⟨w⟩)
  rw [directedTreeDist_def, dite_eq_left hreach]
  obtain ⟨u⟩ := (G.op.isInArborescence_iff_unique_directedWalk r T).mp
    ((G.isOutTree_iff_op r T).mp hT) v
  exact congrArg DirectedMultigraph.DirectedWalk.length ((u.uniq _).trans (u.uniq w).symm)

theorem directedTreeDist_eq_length {V E : Type*} {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsOutTree r T) {v : V} (w : G.DirectedWalk T r v) :
    directedTreeDist G r T v = w.length :=
  (directedTreeDist_eq_length_rev hT (directedWalkForward w)).trans (length_directedWalkForward w)

@[grind =]
theorem directedTreeDist_root {V E : Type*} {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsOutTree r T) : directedTreeDist G r T r = 0 :=
  directedTreeDist_eq_length_rev hT (.nil r)

theorem directedTreeDist_tgt {V E : Type*} {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hT : G.IsOutTree r T) {e : E} (he : e ∈ T) :
    directedTreeDist G r T (G.tgt e) = directedTreeDist G r T (G.src e) + 1 := by
  obtain ⟨w⟩ := (G.op.reachesIn_iff_nonempty_directedWalk T (G.src e) r).mp
    ((G.reachesIn_op T (G.src e) r).mpr (hT.2.2 (G.src e)))
  have hstep := directedTreeDist_eq_length_rev hT
    (.cons (G := G.op) e he (congrFun G.op_src e) (congrFun G.op_tgt e) w)
  rw [hstep, directedTreeDist_eq_length_rev hT w]; rfl

theorem directedTreeDist_pos_of_ne {V E : Type*} {G : DirectedMultigraph V E} {r : V}
    {T : Finset E} (hT : G.IsOutTree r T) {v : V} (hv : v ≠ r) :
    0 < directedTreeDist G r T v := by
  obtain ⟨e, ⟨he, htgt⟩, _⟩ := hT.2.1 v hv
  rw [← htgt, directedTreeDist_tgt hT he]; exact Nat.succ_pos _

/-- Any edge finset with in-degree `0` at `r` and `1` away from `r` admitting a strictly
increasing potential `d : V → ℕ` along edges of `T'` is an `r`-rooted out-arborescence. -/
theorem isOutArborescence_of_dist_step {V E : Type*} {G : DirectedMultigraph V E}
    {r : V} {T' : Finset E} (hr' : ∀ e ∈ T', G.tgt e ≠ r)
    (huniq' : ∀ v, v ≠ r → ∃! e ∈ T', G.tgt e = v)
    {d : V → ℕ} (hstep : ∀ e ∈ T', d (G.tgt e) = d (G.src e) + 1) :
    G.IsOutTree r T' := by
  rw [DirectedMultigraph.isOutTree_iff_no_cycle]
  refine ⟨hr', huniq', fun v hcyc ↦ ?_⟩
  suffices ∀ a b, Relation.TransGen (fun x y ↦ ∃ e ∈ T', G.src e = x ∧ G.tgt e = y) a b →
      d a < d b from lt_irrefl _ (this v v hcyc)
  intro a b hab; induction hab with
  | single h => rcases h with ⟨e, he, rfl, rfl⟩; rw [hstep e he]; exact Nat.lt_succ_self _
  | tail _ h ih =>
    rcases h with ⟨e, he, rfl, rfl⟩; exact ih.trans (by rw [hstep e he]; exact Nat.lt_succ_self _)

/-- Under `hstep : d (G.tgt e) = d (G.src e) + 1` on `T'`, `directedTreeDist G r T' = d`. -/
theorem directedTreeDist_eq_of_step {V E : Type*} {G : DirectedMultigraph V E}
    {r : V} {T' : Finset E} (hT' : G.IsOutTree r T') {d : V → ℕ}
    (hstep : ∀ e ∈ T', d (G.tgt e) = d (G.src e) + 1) (hroot : d r = 0) (v : V) :
    directedTreeDist G r T' v = d v := by
  obtain ⟨w⟩ := (G.op.reachesIn_iff_nonempty_directedWalk T' v r).mp
    ((G.reachesIn_op T' v r).mpr (hT'.2.2 v))
  have hlen : ∀ {a b : V} (w' : G.op.DirectedWalk T' a b), w'.length + d b = d a := by
    intro a b w'; induction w' with
    | nil _ => simp
    | cons e he hs ht _ ih =>
      rw [DirectedMultigraph.op_src] at hs; rw [DirectedMultigraph.op_tgt] at ht
      rw [DirectedMultigraph.DirectedWalk.length_cons, Nat.add_right_comm, ih, ← hs, ← ht,
        hstep e he]
  have hv := hlen w; rw [hroot, add_zero] at hv
  exact (directedTreeDist_eq_length_rev hT' w).trans hv

/-- First-arrival out-arborescence edges of `cutoffGraph r s c lam k` along `cutoffTour`. -/
noncomputable def cutoffTreeEdges {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    Finset (CutoffEdge r s c lam k) :=
  have _ := finite_cutoffVert hr hs c lam k; have _ := finite_cutoffEdge hr hs c lam k
  let _ := Fintype.ofFinite (CutoffVert r s c lam k)
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle)
    ((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList (cutoffTour hr hs hk hle))

theorem cutoffTreeEdges_def {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    cutoffTreeEdges hr hs hk hc_dvd hle =
      have _ := finite_cutoffVert hr hs c lam k; have _ := finite_cutoffEdge hr hs c lam k
      let _ := Fintype.ofFinite (CutoffVert r s c lam k)
      let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
      DirectedMultigraph.firstArrivalTreeEdges (cutoffRoot hr hs hk hc_dvd hle)
        ((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList
          (cutoffTour hr hs hk hle)) := by rw [cutoffTreeEdges]

@[simp, grind =]
theorem mem_cutoffTreeEdges_iff {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (e : CutoffEdge r s c lam k) :
    e ∈ cutoffTreeEdges hr hs hk hc_dvd hle ↔
      ∃ v ≠ cutoffRoot hr hs hk hc_dvd hle,
        ((cutoffGraph r s c lam k).toDirectedMultigraph.tourArrivalList
          (cutoffTour hr hs hk hle) v).head? = some e := by
  have _ := finite_cutoffVert hr hs c lam k; have _ := finite_cutoffEdge hr hs c lam k
  let _ := Fintype.ofFinite (CutoffVert r s c lam k)
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  rw [cutoffTreeEdges_def]; exact DirectedMultigraph.mem_firstArrivalTreeEdges _ _ e

theorem isOutArborescence_cutoffTreeEdges {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    (cutoffGraph r s c lam k).toDirectedMultigraph.IsOutTree
      (cutoffRoot hr hs hk hc_dvd hle) (cutoffTreeEdges hr hs hk hc_dvd hle) := by
  have _ := finite_cutoffVert hr hs c lam k; have _ := finite_cutoffEdge hr hs c lam k
  let _ := Fintype.ofFinite (CutoffVert r s c lam k)
  let _ := Fintype.ofFinite (CutoffEdge r s c lam k)
  rw [cutoffTreeEdges_def]
  exact DirectedMultigraph.isOutTree_firstArrivalTreeEdges_of_tour
    (isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle) fun v hv ↦ by
      obtain ⟨e, he⟩ := isMrscVert_iff_exists_tgt.mp v.2.1
      exact ⟨⟨e, tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hle (he ▸ v.2.2)
        (he ▸ fun h ↦ hv (Subtype.ext h)), he ▸ v.2.2⟩, Subtype.ext he⟩

theorem head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k) {e : CutoffEdge r s c lam k}
    (he : e ∈ cutoffTreeEdges hr hs hk hc_dvd hle) :
    (cutoffGraph r s c lam k).tgt e ≠ cutoffRoot hr hs hk hc_dvd hle ∧
      (mrscArrivalWord r s c lam ((cutoffGraph r s c lam k).tgt e).1).head? = some e.1.dir := by
  obtain ⟨v, hv, hhd⟩ := (mem_cutoffTreeEdges_iff hr hs hk hc_dvd hle e).mp he
  have htgt : (cutoffGraph r s c lam k).tgt e = v :=
    ((isAnchoredEulerianTour_cutoffTour hr hs hk hc_dvd hle).isArrivalAssignment v).2 e |>.mp
      (List.mem_of_head? hhd)
  subst htgt; refine ⟨hv, ?_⟩
  rw [← tourArrivalList_cutoffTour_map_dir hr hs hk hc_dvd hle hv, List.head?_map, hhd]; rfl

/-- Tree distance in `cutoffTreeEdges` from `cutoffRoot` to `u : CutoffVert r s c lam k`. -/
noncomputable def cutoffTreeDist {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) : ℕ :=
  directedTreeDist (cutoffGraph r s c lam k).toDirectedMultigraph
    (cutoffRoot hr hs hk hc_dvd hle) (cutoffTreeEdges hr hs hk hc_dvd hle) u

theorem cutoffTreeDist_def {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (u : CutoffVert r s c lam k) :
    cutoffTreeDist hr hs hk hc_dvd hle u = directedTreeDist
      (cutoffGraph r s c lam k).toDirectedMultigraph (cutoffRoot hr hs hk hc_dvd hle)
      (cutoffTreeEdges hr hs hk hc_dvd hle) u := by rw [cutoffTreeDist]

@[simp, grind =]
theorem cutoffTreeDist_root {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    cutoffTreeDist hr hs hk hc_dvd hle (cutoffRoot hr hs hk hc_dvd hle) = 0 := by
  rw [cutoffTreeDist_def,
    directedTreeDist_root (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle)]

theorem cutoffTreeDist_tgt {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hk : k = r * s * k₁)
    (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {e : CutoffEdge r s c lam k} (he : e ∈ cutoffTreeEdges hr hs hk hc_dvd hle) :
    cutoffTreeDist hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).tgt e) =
      cutoffTreeDist hr hs hk hc_dvd hle ((cutoffGraph r s c lam k).src e) + 1 := by
  rw [cutoffTreeDist_def, cutoffTreeDist_def]
  exact directedTreeDist_tgt (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle) he

theorem cutoffTreeDist_pos_of_ne {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {u : CutoffVert r s c lam k} (hu : u ≠ cutoffRoot hr hs hk hc_dvd hle) :
    0 < cutoffTreeDist hr hs hk hc_dvd hle u := by
  rw [cutoffTreeDist_def]
  exact directedTreeDist_pos_of_ne (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle) hu

end Papers.arxiv_2208_09310
end
