module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeWitness
public import Papers.arxiv_2209_05520.QuadtreePatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dissection-Box Boundary Portal Geometry and Crossing Bounds

Bridges the patched grid multigraph (`QuadtreePatch`) to the integer-scaled dissection portal
indexing (`QuadtreeDissection`, `QuadtreeGlue`, `QuadtreeWitness`):

- `DBox.Aligned`, `dissectionLevel_aligned`: dyadic alignment of every dissection box
  (`b.2.1 ∣ b.1.1`, `b.2.2 ∣ b.1.2`, bounds inside `[0, 2 * 2^h]²`).
- `boxCrosses`, `boxCrossSide`, `boxPortalIdx`: exact portal-slot assignment for every bridge
  crossing the boundary `∂b` of an aligned dissection box.
- `boxPortalIdx_spec`: proves `boxPortalIdx m0 b e < totalPortals m0` and exact scaled coordinate
  equality `natPtToPlane (portalPt m0 b (boxPortalIdx m0 b e)) = (2 * m0) • e.1.pos`.
- `boxPortalIdx_lift1_outer`, `boxPortalIdx_lift2_outer`, `boxPortalIdx_lift_wall`: proves exact
  compatibility with `liftPortal1` and `liftPortal2` on outer boundaries and shared walls.
- `boxSideCrossCount_le`: proves that `IsCrossingBounded r0 h H` bounds the number of crossings on
  every side `s ∈ {0, 1, 2, 3}` of every aligned dissection box by `r0 + 4`.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Dyadic Alignment of Dissection Boxes -/

/-- Dyadic alignment invariant satisfied by every box `b ∈ dissectionLevel (2^h) d`. -/
@[expose] def DBox.Aligned (h : ℕ) (b : DBox) : Prop :=
  b.Valid ∧ b.2.1 ∣ b.1.1 ∧ b.2.2 ∣ b.1.2 ∧
  b.1.1 + b.2.1 ≤ 2 * 2 ^ h ∧ b.1.2 + b.2.2 ≤ 2 * 2 ^ h

theorem DBox.aligned_root (h : ℕ) : (rootDBox (2 ^ h)).Aligned h :=
  ⟨DBox.valid_root h, dvd_zero _, dvd_zero _, by simp [rootDBox_eq], by simp [rootDBox_eq]⟩

theorem DBox.aligned_children {h : ℕ} {b : DBox} (ha : b.Aligned h) (hnot : b.isLeaf = false) :
    b.child1.Aligned h ∧ b.child2.Aligned h := by
  obtain ⟨hv, hdx, hdy, hbx, hby⟩ := ha
  obtain ⟨hv1, hv2, hV, hH⟩ := DBox.valid_children hv hnot
  cases hvf : b.isVert with
  | true =>
    obtain ⟨h2, _⟩ := hV hvf
    have hdiv_w : b.2.1 / 2 ∣ b.2.1 := ⟨2, by omega⟩
    have hdx1 : b.2.1 / 2 ∣ b.1.1 := dvd_trans hdiv_w hdx
    have hdx2 : b.2.1 / 2 ∣ b.1.1 + b.2.1 / 2 := dvd_add hdx1 (dvd_refl _)
    refine ⟨⟨hv1, ?_, ?_, ?_, ?_⟩, ⟨hv2, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [DBox.child1_eq, DBox.child2_eq, hvf, ↓reduceIte]
    · exact hdx1
    · exact hdy
    · omega
    · omega
    · exact hdx2
    · exact hdy
    · omega
    · omega
  | false =>
    obtain ⟨h2, _⟩ := hH hvf
    have hdiv_h : b.2.2 / 2 ∣ b.2.2 := ⟨2, by omega⟩
    have hdy1 : b.2.2 / 2 ∣ b.1.2 := dvd_trans hdiv_h hdy
    have hdy2 : b.2.2 / 2 ∣ b.1.2 + b.2.2 / 2 := dvd_add hdy1 (dvd_refl _)
    refine ⟨⟨hv1, ?_, ?_, ?_, ?_⟩, ⟨hv2, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [DBox.child1_eq, DBox.child2_eq, hvf, Bool.false_eq_true, ↓reduceIte]
    · exact hdx
    · exact hdy1
    · omega
    · omega
    · exact hdx
    · exact hdy2
    · omega
    · omega

theorem dissectionLevel_aligned (h d : ℕ) (hd : d ≤ 2 * (h + 1)) :
    ∀ b ∈ dissectionLevel (2 ^ h) d, b.Aligned h := by
  induction d with
  | zero =>
    intro b hb; simp only [dissectionLevel_zero, List.mem_singleton] at hb
    subst hb; exact DBox.aligned_root h
  | succ d ih =>
    intro b hb
    rw [dissectionLevel_succ] at hb
    obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp hb
    have hpa := ih (by omega) p hp
    have hnot := dissectionLevel_internal h d (by omega) p hp
    obtain ⟨h1, h2⟩ := DBox.aligned_children hpa hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact h1
    · exact h2

private theorem pow2_le_lev2_of_dvd {h k c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < 2 * 2 ^ h)
    (hdvd : 2 ^ k ∣ c) : k ≤ lev2 h c := by
  have hk_le : k ≤ h := by
    by_contra hgt
    have hge : h + 1 ≤ k := by omega
    have hpow : 2 * 2 ^ h ≤ 2 ^ k := by
      calc 2 * 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
    have hle_c : 2 ^ k ≤ c := Nat.le_of_dvd (by omega) hdvd
    omega
  exact (le_lev2_iff hk_le).mpr hdvd

private theorem DBox.Valid.pos_dims {b : DBox} (hv : b.Valid) : 1 ≤ b.2.1 ∧ 1 ≤ b.2.2 := by
  rcases hv with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ <;>
    exact ⟨by rw [hw]; exact Nat.one_le_two_pow, by rw [hh]; exact Nat.one_le_two_pow⟩

private theorem DBox.Aligned.vert_side_dvd {h u : ℕ} {b : DBox} (ha : b.Aligned h)
    (hu : u = b.1.1 ∨ u = b.1.1 + b.2.1) (hu1 : 1 ≤ u) (hu2 : u < 2 * 2 ^ h) :
    b.2.1 ∣ 2 ^ lev2 h u ∧ b.2.2 ∣ 2 * 2 ^ lev2 h u := by
  have hdu : b.2.1 ∣ u := by
    rcases hu with rfl | rfl
    · exact ha.2.1
    · exact dvd_add ha.2.1 (dvd_refl _)
  rcases ha.1 with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩
  · have hkl : k ≤ lev2 h u := pow2_le_lev2_of_dvd hu1 hu2 (hw ▸ hdu)
    refine ⟨hw ▸ Nat.pow_dvd_pow 2 hkl, ?_⟩
    rw [hh]; exact dvd_trans (Nat.pow_dvd_pow 2 hkl) (dvd_mul_left _ _)
  · have hkl : k ≤ lev2 h u := pow2_le_lev2_of_dvd hu1 hu2 (hw ▸ hdu)
    refine ⟨hw ▸ Nat.pow_dvd_pow 2 hkl, ?_⟩
    rw [hh, pow_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 hkl)

private theorem DBox.Aligned.horiz_side_dvd {h v : ℕ} {b : DBox} (ha : b.Aligned h)
    (hv : v = b.1.2 ∨ v = b.1.2 + b.2.2) (hv1 : 1 ≤ v) (hv2 : v < 2 * 2 ^ h) :
    b.2.2 ∣ 2 ^ lev2 h v ∧ b.2.1 ∣ 2 ^ lev2 h v := by
  have hdv : b.2.2 ∣ v := by
    rcases hv with rfl | rfl
    · exact ha.2.2.1
    · exact dvd_add ha.2.2.1 (dvd_refl _)
  rcases ha.1 with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩
  · have hkl : k ≤ lev2 h v := pow2_le_lev2_of_dvd hv1 hv2 (hh ▸ hdv)
    exact ⟨hh ▸ Nat.pow_dvd_pow 2 hkl, hw ▸ Nat.pow_dvd_pow 2 hkl⟩
  · have hkl : k + 1 ≤ lev2 h v := pow2_le_lev2_of_dvd hv1 hv2 (hh ▸ hdv)
    exact ⟨hh ▸ Nat.pow_dvd_pow 2 hkl, hw ▸ Nat.pow_dvd_pow 2 (by omega)⟩

/-! ### Boundary Crossing Predicate, Side Classifier, and Exact Portal Index -/

/-- Decidable symmetric test whether an edge `e` crosses the boundary `∂b` of box `b`. -/
@[expose] def boxCrosses (b : DBox) (e : GVert × GVert) : Bool :=
  b.contains e.1.cell != b.contains e.2.cell

theorem boxCrosses_eq (b : DBox) (e : GVert × GVert) :
    boxCrosses b e = (b.contains e.1.cell != b.contains e.2.cell) := rfl

theorem boxCrosses_symm (b : DBox) (e : GVert × GVert) :
    boxCrosses b (e.2, e.1) = boxCrosses b e := by
  unfold boxCrosses; cases b.contains e.1.cell <;> cases b.contains e.2.cell <;> rfl

/-- Classifies which side `s ∈ {0, 1, 2, 3}` (0 = bottom, 1 = right, 2 = top, 3 = left) of box `b`
is crossed by a valid bridge edge `e`. -/
@[expose] def boxCrossSide (b : DBox) (e : GVert × GVert) : ℕ :=
  let x1 := e.1.cell.1; let y1 := e.1.cell.2
  let x2 := e.2.cell.1; let y2 := e.2.cell.2
  if min y1 y2 + 1 = b.1.2 ∧ max y1 y2 = b.1.2 then 0
  else if min x1 x2 + 1 = b.1.1 + b.2.1 ∧ max x1 x2 = b.1.1 + b.2.1 then 1
  else if min y1 y2 + 1 = b.1.2 + b.2.2 ∧ max y1 y2 = b.1.2 + b.2.2 then 2
  else 3

theorem boxCrossSide_symm (b : DBox) (e : GVert × GVert) :
    boxCrossSide b (e.2, e.1) = boxCrossSide b e := by
  unfold boxCrossSide; dsimp only
  rw [Nat.min_comm e.2.cell.2 e.1.cell.2, Nat.max_comm e.2.cell.2 e.1.cell.2,
    Nat.min_comm e.2.cell.1 e.1.cell.1, Nat.max_comm e.2.cell.1 e.1.cell.1]

/-- Exact portal slot index `< 4 * (2 * m0 + 1)` on box `b` for a portal-aligned crossing bridge
`e`. -/
@[expose] noncomputable def boxPortalIdx (m0 : ℕ) (b : DBox) (e : GVert × GVert) : ℕ :=
  let s := boxCrossSide b e
  let ps := sidePortals m0
  if s = 0 then
    (Int.toNat ⌊2 * (m0 : ℝ) * e.1.pos 0 + 1 / 2⌋ - 2 * m0 * b.1.1) / b.2.1
  else if s = 1 then
    ps + (Int.toNat ⌊2 * (m0 : ℝ) * e.1.pos 1 + 1 / 2⌋ - 2 * m0 * b.1.2) / b.2.2
  else if s = 2 then
    2 * ps + (Int.toNat ⌊2 * (m0 : ℝ) * e.1.pos 0 + 1 / 2⌋ - 2 * m0 * b.1.1) / b.2.1
  else
    3 * ps + (Int.toNat ⌊2 * (m0 : ℝ) * e.1.pos 1 + 1 / 2⌋ - 2 * m0 * b.1.2) / b.2.2

private theorem toNat_floor_nat_add_half (n : ℕ) : Int.toNat ⌊(n : ℝ) + 1 / 2⌋ = n := by
  have h1 : (n : ℤ) ≤ ⌊(n : ℝ) + 1 / 2⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have h2 : ⌊(n : ℝ) + 1 / 2⌋ < (n : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
  have heq : ⌊(n : ℝ) + 1 / 2⌋ = (n : ℤ) := by omega
  rw [heq]; rfl

private theorem cast_sub_one_add_one {n : ℕ} (h : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
  rw [Nat.cast_sub h]; simp

theorem bridge_endpoints_pos_eq {L : ℕ} {e : GVert × GVert}
    (hvalid : IsValidGridEdge L e) (hne : e.1.cell ≠ e.2.cell) : e.1.pos = e.2.pos := by
  rcases hvalid.2.2 with hcell | ⟨u, cy, y, hu, heq | heq⟩ | ⟨cx, v, x, hv, heq | heq⟩
  · exact absurd hcell hne
  · rw [heq]; simp only [mkVBridge_eq, GVert.pos_port, cast_sub_one_add_one hu]
  · rw [heq]; simp only [mkVBridge_eq, Prod.swap, GVert.pos_port, cast_sub_one_add_one hu]
  · rw [heq]; simp only [mkHBridge_eq, GVert.pos_port, cast_sub_one_add_one hv]
  · rw [heq]; simp only [mkHBridge_eq, Prod.swap, GVert.pos_port, cast_sub_one_add_one hv]

theorem boxPortalIdx_symm {L m0 : ℕ} {b : DBox} {e : GVert × GVert}
    (hvalid : IsValidGridEdge L e) (hcross : boxCrosses b e = true) :
    boxPortalIdx m0 b (e.2, e.1) = boxPortalIdx m0 b e := by
  have hne : e.1.cell ≠ e.2.cell := by
    intro h; unfold boxCrosses at hcross; rw [h] at hcross; simp at hcross
  have hpos := bridge_endpoints_pos_eq hvalid hne
  unfold boxPortalIdx
  rw [boxCrossSide_symm, ← hpos]

/-- Exact characterization of a valid edge crossing `∂b`: it is either a bottom/top horizontal
bridge or a right/left vertical bridge on one of the 4 sides of `b`. -/
theorem boxCrosses_classify {L : ℕ} {b : DBox} (hv : b.Valid) {e : GVert × GVert}
    (hvalid : IsValidGridEdge L e) (hcross : boxCrosses b e = true) :
    (boxCrossSide b e = 0 ∧ ∃ cx x, b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧
      IsHBridgeAt cx b.1.2 x e ∧ (cx : ℝ) ≤ x ∧ x ≤ (cx : ℝ) + 1) ∨
    (boxCrossSide b e = 1 ∧ ∃ cy y, b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2 ∧
      IsVBridgeAt (b.1.1 + b.2.1) cy y e ∧ (cy : ℝ) ≤ y ∧ y ≤ (cy : ℝ) + 1) ∨
    (boxCrossSide b e = 2 ∧ ∃ cx x, b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧
      IsHBridgeAt cx (b.1.2 + b.2.2) x e ∧ (cx : ℝ) ≤ x ∧ x ≤ (cx : ℝ) + 1) ∨
    (boxCrossSide b e = 3 ∧ ∃ cy y, b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2 ∧
      IsVBridgeAt b.1.1 cy y e ∧ (cy : ℝ) ≤ y ∧ y ≤ (cy : ℝ) + 1) := by
  obtain ⟨hw1, hh1⟩ := hv.pos_dims
  have hne : e.1.cell ≠ e.2.cell := by
    intro h; unfold boxCrosses at hcross; rw [h] at hcross; simp at hcross
  rcases hvalid.2.2 with hcell | ⟨u, cy, y, hvb⟩ | ⟨cx, v, x, hhb⟩
  · exact absurd hcell hne
  · have hon : isVBridgeOn u e = true := by classical exact decide_eq_true ⟨cy, y, hvb⟩
    have hb := vBridgeCoord_in_bounds hvalid hon
    have huniq := isVBridgeAt_unique (isVBridgeAt_of_isVBridgeOn hon) hvb
    rw [huniq.2.1, huniq.2.2] at hb
    have hcells : (e.1.cell = (u - 1, cy) ∧ e.2.cell = (u, cy)) ∨
        (e.1.cell = (u, cy) ∧ e.2.cell = (u - 1, cy)) := by
      rcases hvb with ⟨_, rfl | rfl⟩
      · left; simp [mkVBridge_eq]
      · right; simp [mkVBridge_eq, Prod.swap]
    have hcy_range : b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2 := by
      unfold boxCrosses at hcross
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [h1, h2] at hcross; simp only [DBox.contains_eq] at hcross;
         by_contra hnot;
         have hfa : ¬ (b.1.1 ≤ u - 1 ∧ u - 1 < b.1.1 + b.2.1 ∧ b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2) :=
           fun h => hnot ⟨h.2.2.1, h.2.2.2⟩
         have hfb : ¬ (b.1.1 ≤ u ∧ u < b.1.1 + b.2.1 ∧ b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2) :=
           fun h => hnot ⟨h.2.2.1, h.2.2.2⟩
         simp [hfa, hfb] at hcross)
    have hu_side : u = b.1.1 ∨ u = b.1.1 + b.2.1 := by
      unfold boxCrosses at hcross
      have hu1 := hvb.1
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [h1, h2] at hcross; simp only [DBox.contains_eq] at hcross;
         by_cases hA : b.1.1 ≤ u - 1 ∧ u - 1 < b.1.1 + b.2.1 ∧ b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2
         · by_cases hB : b.1.1 ≤ u ∧ u < b.1.1 + b.2.1 ∧ b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2
           · simp [hA, hB] at hcross
           · omega
         · by_cases hB : b.1.1 ≤ u ∧ u < b.1.1 + b.2.1 ∧ b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2
           · omega
           · simp [hA, hB] at hcross)
    have hmin_x : min e.1.cell.1 e.2.cell.1 = u - 1 := by
      have hu1 := hvb.1; rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    have hmax_x : max e.1.cell.1 e.2.cell.1 = u := by
      have hu1 := hvb.1; rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    have hmin_y : min e.1.cell.2 e.2.cell.2 = cy := by
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    have hmax_y : max e.1.cell.2 e.2.cell.2 = cy := by
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    rcases hu_side with rfl | rfl
    · right; right; right
      have hs3 : boxCrossSide b e = 3 := by
        unfold boxCrossSide; dsimp only
        rw [hmin_y, hmax_y, hmin_x, hmax_x]
        have hu1 := hvb.1
        split_ifs <;> omega
      exact ⟨hs3, cy, y, hcy_range.1, hcy_range.2, hvb, hb.2⟩
    · right; left
      have hs1 : boxCrossSide b e = 1 := by
        unfold boxCrossSide; dsimp only
        rw [hmin_y, hmax_y, hmin_x, hmax_x]
        have hu1 := hvb.1
        split_ifs <;> omega
      exact ⟨hs1, cy, y, hcy_range.1, hcy_range.2, hvb, hb.2⟩
  · have hon : isHBridgeOn v e = true := by classical exact decide_eq_true ⟨cx, x, hhb⟩
    have hb := hBridgeCoord_in_bounds hvalid hon
    have huniq := isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn hon) hhb
    rw [huniq.1, huniq.2.2] at hb
    have hcells : (e.1.cell = (cx, v - 1) ∧ e.2.cell = (cx, v)) ∨
        (e.1.cell = (cx, v) ∧ e.2.cell = (cx, v - 1)) := by
      rcases hhb with ⟨_, rfl | rfl⟩
      · left; simp [mkHBridge_eq]
      · right; simp [mkHBridge_eq, Prod.swap]
    have hcx_range : b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 := by
      unfold boxCrosses at hcross
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [h1, h2] at hcross; simp only [DBox.contains_eq] at hcross;
         by_contra hnot;
         have hfa : ¬ (b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧ b.1.2 ≤ v - 1 ∧ v - 1 < b.1.2 + b.2.2) :=
           fun h => hnot ⟨h.1, h.2.1⟩
         have hfb : ¬ (b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧ b.1.2 ≤ v ∧ v < b.1.2 + b.2.2) :=
           fun h => hnot ⟨h.1, h.2.1⟩
         simp [hfa, hfb] at hcross)
    have hv_side : v = b.1.2 ∨ v = b.1.2 + b.2.2 := by
      unfold boxCrosses at hcross
      have hv1 := hhb.1
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [h1, h2] at hcross; simp only [DBox.contains_eq] at hcross;
         by_cases hA : b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧ b.1.2 ≤ v - 1 ∧ v - 1 < b.1.2 + b.2.2
         · by_cases hB : b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧ b.1.2 ≤ v ∧ v < b.1.2 + b.2.2
           · simp [hA, hB] at hcross
           · omega
         · by_cases hB : b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧ b.1.2 ≤ v ∧ v < b.1.2 + b.2.2
           · omega
           · simp [hA, hB] at hcross)
    have hmin_y : min e.1.cell.2 e.2.cell.2 = v - 1 := by
      have hv1 := hhb.1; rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    have hmax_y : max e.1.cell.2 e.2.cell.2 = v := by
      have hv1 := hhb.1; rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    have hmin_x : min e.1.cell.1 e.2.cell.1 = cx := by
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    have hmax_x : max e.1.cell.1 e.2.cell.1 = cx := by
      rcases hcells with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; simp)
    rcases hv_side with rfl | rfl
    · left
      have hs0 : boxCrossSide b e = 0 := by
        unfold boxCrossSide; dsimp only
        rw [hmin_y, hmax_y, hmin_x, hmax_x]
        have hv1 := hhb.1
        split_ifs <;> omega
      exact ⟨hs0, cx, x, hcx_range.1, hcx_range.2, hhb, hb.2⟩
    · right; right; left
      have hs2 : boxCrossSide b e = 2 := by
        unfold boxCrossSide; dsimp only
        rw [hmin_y, hmax_y, hmin_x, hmax_x]
        have hv1 := hhb.1
        split_ifs <;> omega
      exact ⟨hs2, cx, x, hcx_range.1, hcx_range.2, hhb, hb.2⟩

/-- Helper extracting exact integer portal offset `k ≤ 2 * m0` from a portal-aligned real coordinate
lying in `[c0, c0 + W]`. -/
private theorem exact_portal_offset {m0 c0 W step K : ℕ} {z : ℝ}
    (hm0 : 1 ≤ m0) (hW_pos : 1 ≤ W) (hW_c0 : W ∣ c0) (hW_step : W ∣ step)
    (hz_eq : z = (K : ℝ) * (step : ℝ) / (2 * (m0 : ℝ)))
    (hz_lo : (c0 : ℝ) ≤ z) (hz_hi : z ≤ ((c0 + W : ℕ) : ℝ)) :
    let zS := Int.toNat ⌊2 * (m0 : ℝ) * z + 1 / 2⌋
    let k := (zS - 2 * m0 * c0) / W
    k ≤ 2 * m0 ∧ 2 * m0 * c0 + k * W = zS ∧ (zS : ℝ) = 2 * (m0 : ℝ) * z := by
  intro zS k
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0
  have h2mz : 2 * (m0 : ℝ) * z = ((K * step : ℕ) : ℝ) := by
    rw [hz_eq]; push_cast; field_simp
  have hzS_eq : zS = K * step := by
    dsimp only [zS]; rw [h2mz]; exact toNat_floor_nat_add_half (K * step)
  have hlo_n : 2 * m0 * c0 ≤ K * step := by
    have : ((2 * m0 * c0 : ℕ) : ℝ) ≤ ((K * step : ℕ) : ℝ) := by
      rw [← h2mz]; push_cast; nlinarith
    exact_mod_cast this
  have hhi_n : K * step ≤ 2 * m0 * (c0 + W) := by
    have : ((K * step : ℕ) : ℝ) ≤ ((2 * m0 * (c0 + W) : ℕ) : ℝ) := by
      rw [← h2mz]; push_cast at hz_hi ⊢; nlinarith
    exact_mod_cast this
  have hdvd_diff : W ∣ (K * step - 2 * m0 * c0) := by
    have h1 : W ∣ K * step := dvd_mul_of_dvd_right hW_step K
    have h2 : W ∣ 2 * m0 * c0 := dvd_mul_of_dvd_right hW_c0 (2 * m0)
    exact Nat.dvd_sub h1 h2
  obtain ⟨q, hq⟩ := hdvd_diff
  have hk_eq : k = q := by
    dsimp only [k]; rw [hzS_eq, hq, Nat.mul_div_cancel_left q (by omega)]
  have hmul : 2 * m0 * c0 + k * W = zS := by
    rw [hk_eq, hzS_eq, Nat.mul_comm q W, ← hq, Nat.add_sub_cancel' hlo_n]
  have hk_le : k ≤ 2 * m0 := by
    have : k * W ≤ (2 * m0) * W := by nlinarith [hmul, hhi_n, hzS_eq]
    exact Nat.le_of_mul_le_mul_right this (by omega)
  exact ⟨hk_le, hmul, by rw [hzS_eq, h2mz]⟩

private theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Specification of `boxPortalIdx`: for any aligned dissection box `b`, valid portal-aligned edge
`e` crossing `∂b`, `boxPortalIdx m0 b e` is a valid portal slot `< totalPortals m0` on side
`boxCrossSide b e` whose scaled coordinates equal `(2 * m0) • e.1.pos`
(and `(2 * m0) • e.2.pos`). -/
theorem boxPortalIdx_spec {h m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox} (ha : b.Aligned h)
    {e : GVert × GVert} (hvalid : IsValidGridEdge (2 ^ h) e)
    (hportV : ∀ u cy y, IsVBridgeAt u cy y e →
      ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ))
    (hportH : ∀ cx v x, IsHBridgeAt cx v x e →
      ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ)))
    (hcross : boxCrosses b e = true) :
    let p := boxPortalIdx m0 b e
    p / sidePortals m0 = boxCrossSide b e ∧
    p < totalPortals m0 ∧
    natPtToPlane (portalPt m0 b p) = (2 * (m0 : ℝ)) • e.1.pos ∧
    natPtToPlane (portalPt m0 b p) = (2 * (m0 : ℝ)) • e.2.pos := by
  intro p
  obtain ⟨hw1, hh1⟩ := ha.1.pos_dims
  have hne : e.1.cell ≠ e.2.cell := by
    intro h; unfold boxCrosses at hcross; rw [h] at hcross; simp at hcross
  have hpos_eq : e.1.pos = e.2.pos := bridge_endpoints_pos_eq hvalid hne
  have hps_pos : 0 < sidePortals m0 := by rw [sidePortals_eq]; omega
  have hdiv_mod : ∀ s k, k ≤ 2 * m0 →
      (s * sidePortals m0 + k) / sidePortals m0 = s ∧
      (s * sidePortals m0 + k) % sidePortals m0 = k := by
    intro s k hk
    have hk' : k < sidePortals m0 := by rw [sidePortals_eq]; omega
    constructor
    · rw [Nat.mul_comm s, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt hk', add_zero]
    · rw [Nat.mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt hk']
  rcases boxCrosses_classify ha.1 hvalid hcross with
    ⟨hs, cx, x, hcx1, hcx2, hhb, hx1, hx2⟩ |
    ⟨hs, cy, y, hcy1, hcy2, hvb, hy1, hy2⟩ |
    ⟨hs, cx, x, hcx1, hcx2, hhb, hx1, hx2⟩ |
    ⟨hs, cy, y, hcy1, hcy2, hvb, hy1, hy2⟩
  · -- Side 0 (bottom): `y = b.1.2`
    have hv1 : 1 ≤ b.1.2 := hhb.1
    have hv2 : b.1.2 < 2 * 2 ^ h := by
      rcases hhb with ⟨_, rfl | rfl⟩
      · exact hvalid.2.1.2.1
      · exact hvalid.1.2.1
    have hpos1 : e.1.pos = mkPlane x (b.1.2 : ℝ) := by
      rcases hhb with ⟨_, rfl | rfl⟩
      · simp [mkHBridge_eq, cast_sub_one_add_one hv1]
      · simp [mkHBridge_eq, Prod.swap]
    obtain ⟨K, hK⟩ := hportH cx b.1.2 x hhb
    have hdv := (ha.horiz_side_dvd (Or.inl rfl) hv1 hv2).2
    have hx_lo : (b.1.1 : ℝ) ≤ x := le_trans (by exact_mod_cast hcx1) hx1
    have hx_hi : x ≤ ((b.1.1 + b.2.1 : ℕ) : ℝ) := le_trans hx2 (by exact_mod_cast hcx2)
    obtain ⟨hk_le, hmul, hzS⟩ := exact_portal_offset hm0 hw1 ha.2.1 hdv hK hx_lo hx_hi
    have hp_eq : p = (Int.toNat ⌊2 * (m0 : ℝ) * x + 1 / 2⌋ - 2 * m0 * b.1.1) / b.2.1 := by
      simp [p, boxPortalIdx, hs, hpos1, mkPlane_zero]
    have hdm := hdiv_mod 0 p (hp_eq ▸ hk_le)
    simp only [zero_mul, zero_add] at hdm
    have hplane : natPtToPlane (portalPt m0 b p) = (2 * (m0 : ℝ)) • e.1.pos := by
      rw [portalPt_eq, hdm.1, hdm.2]
      simp only [↓reduceIte]
      rw [hp_eq, hmul, hpos1]
      apply plane_ext
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, hzS]
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_one]; push_cast; ring
    refine ⟨by rw [hs]; exact hdm.1, ?_, hplane, hpos_eq ▸ hplane⟩
    rw [totalPortals_eq, sidePortals_eq]; omega
  · -- Side 1 (right): `x = b.1.1 + b.2.1`
    have hu1 : 1 ≤ b.1.1 + b.2.1 := hvb.1
    have hu2 : b.1.1 + b.2.1 < 2 * 2 ^ h := by
      rcases hvb with ⟨_, rfl | rfl⟩
      · exact hvalid.2.1.1
      · exact hvalid.1.1
    have hpos1 : e.1.pos = mkPlane ((b.1.1 + b.2.1 : ℕ) : ℝ) y := by
      rcases hvb with ⟨_, rfl | rfl⟩
      · simp [mkVBridge_eq, cast_sub_one_add_one hu1]
      · simp [mkVBridge_eq, Prod.swap]
    obtain ⟨K, hK⟩ := hportV (b.1.1 + b.2.1) cy y hvb
    have hK2 : y = (K : ℝ) * ((2 * 2 ^ lev2 h (b.1.1 + b.2.1) : ℕ) : ℝ) / (2 * (m0 : ℝ)) := by
      rw [hK]; push_cast; ring
    have hdu := (ha.vert_side_dvd (Or.inr rfl) hu1 hu2).2
    have hy_lo : (b.1.2 : ℝ) ≤ y := le_trans (by exact_mod_cast hcy1) hy1
    have hy_hi : y ≤ ((b.1.2 + b.2.2 : ℕ) : ℝ) := le_trans hy2 (by exact_mod_cast hcy2)
    obtain ⟨hk_le, hmul, hzS⟩ := exact_portal_offset hm0 hh1 ha.2.2.1 hdu hK2 hy_lo hy_hi
    set k := (Int.toNat ⌊2 * (m0 : ℝ) * y + 1 / 2⌋ - 2 * m0 * b.1.2) / b.2.2
    have hp_eq : p = 1 * sidePortals m0 + k := by
      simp [p, boxPortalIdx, hs, hpos1, mkPlane_one, k]
    have hdm := hdiv_mod 1 k hk_le
    rw [← hp_eq] at hdm
    have hplane : natPtToPlane (portalPt m0 b p) = (2 * (m0 : ℝ)) • e.1.pos := by
      rw [portalPt_eq, hdm.1, hdm.2]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [hmul, hpos1]
      apply plane_ext
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_zero]; push_cast; ring
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_one, hzS]
    refine ⟨by rw [hs]; exact hdm.1, ?_, hplane, hpos_eq ▸ hplane⟩
    rw [totalPortals_eq, sidePortals_eq] at *; omega
  · -- Side 2 (top): `y = b.1.2 + b.2.2`
    have hv1 : 1 ≤ b.1.2 + b.2.2 := hhb.1
    have hv2 : b.1.2 + b.2.2 < 2 * 2 ^ h := by
      rcases hhb with ⟨_, rfl | rfl⟩
      · exact hvalid.2.1.2.1
      · exact hvalid.1.2.1
    have hpos1 : e.1.pos = mkPlane x ((b.1.2 + b.2.2 : ℕ) : ℝ) := by
      rcases hhb with ⟨_, rfl | rfl⟩
      · simp [mkHBridge_eq, cast_sub_one_add_one hv1]
      · simp [mkHBridge_eq, Prod.swap]
    obtain ⟨K, hK⟩ := hportH cx (b.1.2 + b.2.2) x hhb
    have hdv := (ha.horiz_side_dvd (Or.inr rfl) hv1 hv2).2
    have hx_lo : (b.1.1 : ℝ) ≤ x := le_trans (by exact_mod_cast hcx1) hx1
    have hx_hi : x ≤ ((b.1.1 + b.2.1 : ℕ) : ℝ) := le_trans hx2 (by exact_mod_cast hcx2)
    obtain ⟨hk_le, hmul, hzS⟩ := exact_portal_offset hm0 hw1 ha.2.1 hdv hK hx_lo hx_hi
    set k := (Int.toNat ⌊2 * (m0 : ℝ) * x + 1 / 2⌋ - 2 * m0 * b.1.1) / b.2.1
    have hp_eq : p = 2 * sidePortals m0 + k := by
      simp [p, boxPortalIdx, hs, hpos1, mkPlane_zero, k]
    have hdm := hdiv_mod 2 k hk_le
    rw [← hp_eq] at hdm
    have hplane : natPtToPlane (portalPt m0 b p) = (2 * (m0 : ℝ)) • e.1.pos := by
      rw [portalPt_eq, hdm.1, hdm.2]
      simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [hmul, hpos1]
      apply plane_ext
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_zero, hzS]
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_one]; push_cast; ring
    refine ⟨by rw [hs]; exact hdm.1, ?_, hplane, hpos_eq ▸ hplane⟩
    rw [totalPortals_eq, sidePortals_eq] at *; omega
  · -- Side 3 (left): `x = b.1.1`
    have hu1 : 1 ≤ b.1.1 := hvb.1
    have hu2 : b.1.1 < 2 * 2 ^ h := by
      rcases hvb with ⟨_, rfl | rfl⟩
      · exact hvalid.2.1.1
      · exact hvalid.1.1
    have hpos1 : e.1.pos = mkPlane (b.1.1 : ℝ) y := by
      rcases hvb with ⟨_, rfl | rfl⟩
      · simp [mkVBridge_eq, cast_sub_one_add_one hu1]
      · simp [mkVBridge_eq, Prod.swap]
    obtain ⟨K, hK⟩ := hportV b.1.1 cy y hvb
    have hK2 : y = (K : ℝ) * ((2 * 2 ^ lev2 h b.1.1 : ℕ) : ℝ) / (2 * (m0 : ℝ)) := by
      rw [hK]; push_cast; ring
    have hdu := (ha.vert_side_dvd (Or.inl rfl) hu1 hu2).2
    have hy_lo : (b.1.2 : ℝ) ≤ y := le_trans (by exact_mod_cast hcy1) hy1
    have hy_hi : y ≤ ((b.1.2 + b.2.2 : ℕ) : ℝ) := le_trans hy2 (by exact_mod_cast hcy2)
    obtain ⟨hk_le, hmul, hzS⟩ := exact_portal_offset hm0 hh1 ha.2.2.1 hdu hK2 hy_lo hy_hi
    set k := (Int.toNat ⌊2 * (m0 : ℝ) * y + 1 / 2⌋ - 2 * m0 * b.1.2) / b.2.2
    have hp_eq : p = 3 * sidePortals m0 + k := by
      simp [p, boxPortalIdx, hs, hpos1, mkPlane_one, k]
    have hdm := hdiv_mod 3 k hk_le
    rw [← hp_eq] at hdm
    have hplane : natPtToPlane (portalPt m0 b p) = (2 * (m0 : ℝ)) • e.1.pos := by
      rw [portalPt_eq, hdm.1, hdm.2]
      simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [hmul, hpos1]
      apply plane_ext
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_zero]; push_cast; ring
      · simp only [natPtToPlane_eq, PiLp.smul_apply, smul_eq_mul, mkPlane_one, hzS]
    refine ⟨by rw [hs]; exact hdm.1, ?_, hplane, hpos_eq ▸ hplane⟩
    rw [totalPortals_eq, sidePortals_eq] at *; omega

/-! ### Child-to-Parent Lifting Compatibility (`liftPortal1`, `liftPortal2`) -/

private theorem portalPt_eq_of_plane_eq {p₁ p₂ : ℕ × ℕ}
    (h : natPtToPlane p₁ = natPtToPlane p₂) : p₁ = p₂ := by
  have h0 := congrArg (fun q : Plane => q 0) h
  have h1 := congrArg (fun q : Plane => q 1) h
  simp only [natPtToPlane_eq, mkPlane_zero, mkPlane_one] at h0 h1
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

private theorem portal_idx_unique_on_side {m0 : ℕ} {b : DBox} (hv : b.Valid)
    {p₁ p₂ : ℕ} (hs : p₁ / sidePortals m0 = p₂ / sidePortals m0)
    (hpt : portalPt m0 b p₁ = portalPt m0 b p₂) : p₁ = p₂ := by
  obtain ⟨hw1, hh1⟩ := hv.pos_dims
  have hk_eq : p₁ % sidePortals m0 = p₂ % sidePortals m0 := by
    rw [portalPt_eq, portalPt_eq] at hpt; dsimp only at hpt; rw [← hs] at hpt
    split_ifs at hpt
    · have h1 := congrArg Prod.fst hpt; dsimp only at h1
      have : p₁ % sidePortals m0 * b.2.1 = p₂ % sidePortals m0 * b.2.1 := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    · have h2 := congrArg Prod.snd hpt; dsimp only at h2
      have : p₁ % sidePortals m0 * b.2.2 = p₂ % sidePortals m0 * b.2.2 := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    · have h1 := congrArg Prod.fst hpt; dsimp only at h1
      have : p₁ % sidePortals m0 * b.2.1 = p₂ % sidePortals m0 * b.2.1 := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    · have h2 := congrArg Prod.snd hpt; dsimp only at h2
      have : p₁ % sidePortals m0 * b.2.2 = p₂ % sidePortals m0 * b.2.2 := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have h1 := Nat.div_add_mod p₁ (sidePortals m0)
  have h2 := Nat.div_add_mod p₂ (sidePortals m0)
  rw [hs, hk_eq] at h1; omega

/-- Shared-wall lifting: if `e` crosses between `b.child1` and `b.child2`, then `liftPortal1` on
`boxPortalIdx m0 b.child1 e` and `liftPortal2` on `boxPortalIdx m0 b.child2 e` both yield the exact
same wall portal index `some (Sum.inl w)`. -/
theorem boxPortalIdx_lift_wall {h m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox}
    (ha : b.Aligned h) (hnot : b.isLeaf = false) {e : GVert × GVert}
    (hvalid : IsValidGridEdge (2 ^ h) e)
    (hportV : ∀ u cy y, IsVBridgeAt u cy y e →
      ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ))
    (hportH : ∀ cx v x, IsHBridgeAt cx v x e →
      ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ)))
    (hc1 : boxCrosses b.child1 e = true) (hc2 : boxCrosses b.child2 e = true) :
    ∃ w < sidePortals m0,
      liftPortal1 m0 b.isVert (boxPortalIdx m0 b.child1 e) = some (Sum.inl w) ∧
      liftPortal2 m0 b.isVert (boxPortalIdx m0 b.child2 e) = some (Sum.inl w) := by
  obtain ⟨ha1, ha2⟩ := DBox.aligned_children ha hnot
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children ha.1 hnot
  obtain ⟨hs1_eq, hp1_lt, hpt1, _⟩ := boxPortalIdx_spec hm0 ha1 hvalid hportV hportH hc1
  obtain ⟨hs2_eq, hp2_lt, hpt2, _⟩ := boxPortalIdx_spec hm0 ha2 hvalid hportV hportH hc2
  have hpt_eq : portalPt m0 b.child1 (boxPortalIdx m0 b.child1 e) =
      portalPt m0 b.child2 (boxPortalIdx m0 b.child2 e) :=
    portalPt_eq_of_plane_eq (hpt1.trans hpt2.symm)
  -- `e` cannot cross `∂b`, because its two endpoints lie in `b.child1` and `b.child2`!
  have hinB : b.contains e.1.cell = true ∧ b.contains e.2.cell = true := by
    obtain ⟨h1_iff, h1_disj⟩ := DBox.contains_children_iff ha.1 hnot e.1.cell
    obtain ⟨h2_iff, h2_disj⟩ := DBox.contains_children_iff ha.1 hnot e.2.cell
    unfold boxCrosses at hc1 hc2
    cases a1 : b.child1.contains e.1.cell <;> cases a2 : b.child1.contains e.2.cell <;>
      cases b1 : b.child2.contains e.1.cell <;> cases b2 : b.child2.contains e.2.cell <;>
      simp_all
  have hps_pos : 0 < sidePortals m0 := by rw [sidePortals_eq]; omega
  cases hvf : b.isVert with
  | true =>
    obtain ⟨h2, hpos⟩ := hV hvf
    have hs1 : boxCrossSide b.child1 e = 1 := by
      rcases boxCrosses_classify ha1.1 hvalid hc1 with
        ⟨hs, cx, x, _, _, hhb, _⟩ | ⟨hs, _⟩ | ⟨hs, cx, x, _, _, hhb, _⟩ | ⟨hs, cy, y, _, _, hvb, _⟩
      · exfalso
        rcases hhb with ⟨hv1, rfl | rfl⟩ <;>
          (simp [mkHBridge_eq, Prod.swap, DBox.child1_eq, DBox.contains_eq, hvf] at hv1 hinB;
           omega)
      · exact hs
      · exfalso
        rcases hhb with ⟨hv1, rfl | rfl⟩ <;>
          simp [mkHBridge_eq, Prod.swap, DBox.child1_eq, DBox.contains_eq, hvf] at hv1 hinB
      · exfalso
        rcases hvb with ⟨hu1, rfl | rfl⟩ <;>
          (simp [mkVBridge_eq, Prod.swap, DBox.child1_eq, DBox.contains_eq, hvf] at hu1 hinB;
           omega)
    have hs2 : boxCrossSide b.child2 e = 3 := by
      rcases boxCrosses_classify ha2.1 hvalid hc2 with
        ⟨hs, cx, x, _, _, hhb, _⟩ | ⟨hs, cy, y, _, _, hvb, _⟩ |
        ⟨hs, cx, x, _, _, hhb, _⟩ | ⟨hs, _⟩
      · exfalso
        rcases hhb with ⟨hv1, rfl | rfl⟩ <;>
          (simp [mkHBridge_eq, Prod.swap, DBox.child2_eq, DBox.contains_eq, hvf] at hv1 hinB;
           omega)
      · exfalso
        rcases hvb with ⟨hu1, rfl | rfl⟩ <;>
          (simp [mkVBridge_eq, Prod.swap, DBox.child2_eq, DBox.contains_eq, hvf] at hu1 hinB;
           omega)
      · exfalso
        rcases hhb with ⟨hv1, rfl | rfl⟩ <;>
          simp [mkHBridge_eq, Prod.swap, DBox.child2_eq, DBox.contains_eq, hvf] at hv1 hinB
      · exact hs
    set k1 := boxPortalIdx m0 b.child1 e % sidePortals m0
    set k2 := boxPortalIdx m0 b.child2 e % sidePortals m0
    have hl1 : liftPortal1 m0 true (boxPortalIdx m0 b.child1 e) = some (Sum.inl k1) := by
      simp [liftPortal1_eq, hs1_eq, hs1, k1]
    have hl2 : liftPortal2 m0 true (boxPortalIdx m0 b.child2 e) = some (Sum.inl k2) := by
      simp [liftPortal2_eq, hs2_eq, hs2, k2]
    have hw_eq : wallPt m0 b k1 = wallPt m0 b k2 := by
      have h1 := (portalPt_liftPortal1_wall ha.1 hnot hp1_lt (hvf ▸ hl1)).2
      have h2 := (portalPt_liftPortal2_wall ha.1 hnot hp2_lt (hvf ▸ hl2)).2
      exact h1.symm.trans (hpt_eq.trans h2)
    have hk_eq : k1 = k2 := by
      have hy := congrArg Prod.snd hw_eq
      simp only [wallPt_eq, hvf, ↓reduceIte] at hy
      have hh1 := ha.1.pos_dims.2
      have : k1 * b.2.2 = k2 * b.2.2 := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    exact ⟨k1, Nat.mod_lt _ hps_pos, hl1, hk_eq ▸ hl2⟩
  | false =>
    obtain ⟨h2, hpos⟩ := hH hvf
    have hs1 : boxCrossSide b.child1 e = 2 := by
      rcases boxCrosses_classify ha1.1 hvalid hc1 with
        ⟨hs, cx, x, _, _, hhb, _⟩ | ⟨hs, cy, y, _, _, hvb, _⟩ |
        ⟨hs, _⟩ | ⟨hs, cy, y, _, _, hvb, _⟩
      · exfalso
        rcases hhb with ⟨hv1, rfl | rfl⟩ <;>
          (simp [mkHBridge_eq, Prod.swap, DBox.child1_eq, DBox.contains_eq, hvf] at hv1 hinB;
           omega)
      · exfalso
        rcases hvb with ⟨hu1, rfl | rfl⟩ <;>
          simp [mkVBridge_eq, Prod.swap, DBox.child1_eq, DBox.contains_eq, hvf] at hu1 hinB
      · exact hs
      · exfalso
        rcases hvb with ⟨hu1, rfl | rfl⟩ <;>
          (simp [mkVBridge_eq, Prod.swap, DBox.child1_eq, DBox.contains_eq, hvf] at hu1 hinB;
           omega)
    have hs2 : boxCrossSide b.child2 e = 0 := by
      rcases boxCrosses_classify ha2.1 hvalid hc2 with
        ⟨hs, _⟩ | ⟨hs, cy, y, _, _, hvb, _⟩ |
        ⟨hs, cx, x, _, _, hhb, _⟩ | ⟨hs, cy, y, _, _, hvb, _⟩
      · exact hs
      · exfalso
        rcases hvb with ⟨hu1, rfl | rfl⟩ <;>
          simp [mkVBridge_eq, Prod.swap, DBox.child2_eq, DBox.contains_eq, hvf] at hu1 hinB
      · exfalso
        rcases hhb with ⟨hv1, rfl | rfl⟩ <;>
          (simp [mkHBridge_eq, Prod.swap, DBox.child2_eq, DBox.contains_eq, hvf] at hv1 hinB;
           omega)
      · exfalso
        rcases hvb with ⟨hu1, rfl | rfl⟩ <;>
          (simp [mkVBridge_eq, Prod.swap, DBox.child2_eq, DBox.contains_eq, hvf] at hu1 hinB;
           omega)
    set k1 := boxPortalIdx m0 b.child1 e % sidePortals m0
    set k2 := boxPortalIdx m0 b.child2 e % sidePortals m0
    have hl1 : liftPortal1 m0 false (boxPortalIdx m0 b.child1 e) = some (Sum.inl k1) := by
      simp [liftPortal1_eq, hs1_eq, hs1, k1]
    have hl2 : liftPortal2 m0 false (boxPortalIdx m0 b.child2 e) = some (Sum.inl k2) := by
      simp [liftPortal2_eq, hs2_eq, hs2, k2]
    have hw_eq : wallPt m0 b k1 = wallPt m0 b k2 := by
      have h1 := (portalPt_liftPortal1_wall ha.1 hnot hp1_lt (hvf ▸ hl1)).2
      have h2 := (portalPt_liftPortal2_wall ha.1 hnot hp2_lt (hvf ▸ hl2)).2
      exact h1.symm.trans (hpt_eq.trans h2)
    have hk_eq : k1 = k2 := by
      have hx := congrArg Prod.fst hw_eq
      simp only [wallPt_eq, hvf, Bool.false_eq_true, ↓reduceIte] at hx
      have hw1 := ha.1.pos_dims.1
      have : k1 * b.2.1 = k2 * b.2.1 := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    exact ⟨k1, Nat.mod_lt _ hps_pos, hl1, hk_eq ▸ hl2⟩

/-- Outer-boundary lifting for `b.child1`: if `e` crosses both `∂(b.child1)` and `∂b`, then
`liftPortal1` maps `boxPortalIdx m0 b.child1 e` to `some (Sum.inr (boxPortalIdx m0 b e))`. -/
theorem boxPortalIdx_lift1_outer {h m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox}
    (ha : b.Aligned h) (hnot : b.isLeaf = false) {e : GVert × GVert}
    (hvalid : IsValidGridEdge (2 ^ h) e)
    (hportV : ∀ u cy y, IsVBridgeAt u cy y e →
      ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ))
    (hportH : ∀ cx v x, IsHBridgeAt cx v x e →
      ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ)))
    (hc1 : boxCrosses b.child1 e = true) (hcb : boxCrosses b e = true) :
    liftPortal1 m0 b.isVert (boxPortalIdx m0 b.child1 e) =
      some (Sum.inr (boxPortalIdx m0 b e)) := by
  obtain ⟨ha1, _⟩ := DBox.aligned_children ha hnot
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children ha.1 hnot
  obtain ⟨hs1_eq, hp1_lt, hpt1, _⟩ := boxPortalIdx_spec hm0 ha1 hvalid hportV hportH hc1
  obtain ⟨hsP_eq, _, hptP, _⟩ := boxPortalIdx_spec hm0 ha hvalid hportV hportH hcb
  have hpt_eq : portalPt m0 b.child1 (boxPortalIdx m0 b.child1 e) =
      portalPt m0 b (boxPortalIdx m0 b e) :=
    portalPt_eq_of_plane_eq (hpt1.trans hptP.symm)
  -- Determine matching side and parity directly from `hpt_eq` + `boxCrossSide`!
  have hs_same : boxCrossSide b.child1 e = boxCrossSide b e := by
    -- A crossing of both `∂(b.child1)` and `∂b` must lie on a shared outer side.
    obtain ⟨hw1, hh1⟩ := ha.1.pos_dims
    have h1_c := boxCrosses_classify ha1.1 hvalid hc1
    have hP_c := boxCrosses_classify ha.1 hvalid hcb
    cases hvf : b.isVert with
    | true =>
      obtain ⟨h2, hpos⟩ := hV hvf
      rcases h1_c with ⟨hs1, cx1, x1, _, _, hh1', _⟩ | ⟨hs1, cy1, y1, _, _, hv1', _⟩ |
          ⟨hs1, cx1, x1, _, _, hh1', _⟩ | ⟨hs1, cy1, y1, _, _, hv1', _⟩ <;>
        rcases hP_c with ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ |
            ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ <;>
        first
        | (exact hs1.trans hsP.symm)
        | (exfalso; rcases hh1' with ⟨_, rfl | rfl⟩ <;> rcases hvP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (exfalso; rcases hv1' with ⟨_, rfl | rfl⟩ <;> rcases hhP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (have hEq := (isHBridgeAt_unique hh1' hhP').2.1
           simp [DBox.child1_eq, hvf] at hEq; omega)
        | (have hEq := (isVBridgeAt_unique hv1' hvP').1
           simp [DBox.child1_eq, hvf] at hEq; omega)
    | false =>
      obtain ⟨h2, hpos⟩ := hH hvf
      rcases h1_c with ⟨hs1, cx1, x1, _, _, hh1', _⟩ | ⟨hs1, cy1, y1, _, _, hv1', _⟩ |
          ⟨hs1, cx1, x1, _, _, hh1', _⟩ | ⟨hs1, cy1, y1, _, _, hv1', _⟩ <;>
        rcases hP_c with ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ |
            ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ <;>
        first
        | (exact hs1.trans hsP.symm)
        | (exfalso; rcases hh1' with ⟨_, rfl | rfl⟩ <;> rcases hvP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (exfalso; rcases hv1' with ⟨_, rfl | rfl⟩ <;> rcases hhP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (have hEq := (isHBridgeAt_unique hh1' hhP').2.1
           simp [DBox.child1_eq, hvf] at hEq; omega)
        | (have hEq := (isVBridgeAt_unique hv1' hvP').1
           simp [DBox.child1_eq, hvf] at hEq; omega)
  set p1 := boxPortalIdx m0 b.child1 e
  set pP := boxPortalIdx m0 b e
  set k1 := p1 % sidePortals m0
  set kP := pP % sidePortals m0
  let ps := sidePortals m0
  have hps_pos : 0 < sidePortals m0 := by rw [sidePortals_eq]; omega
  cases hvf : b.isVert with
  | true =>
    obtain ⟨h2, hpos⟩ := hV hvf
    have hs1_not1 : boxCrossSide b.child1 e ≠ 1 := by
      intro h1
      rcases boxCrosses_classify ha1.1 hvalid hc1 with ⟨hs, _⟩ | ⟨_, _, _, _, _, hv1', _⟩ |
          ⟨hs, _⟩ | ⟨hs, _⟩
      · omega
      · rcases boxCrosses_classify ha.1 hvalid hcb with ⟨hs', _⟩ | ⟨_, _, _, _, _, hvP', _⟩ |
            ⟨hs', _⟩ | ⟨hs', _⟩
        · omega
        · have := (isVBridgeAt_unique hv1' hvP').1; simp [DBox.child1_eq, hvf] at this; omega
        · omega
        · omega
      · omega
      · omega
    have hcases : boxCrossSide b.child1 e = 0 ∨ boxCrossSide b.child1 e = 2 ∨
        boxCrossSide b.child1 e = 3 := by
      have : p1 / sidePortals m0 < 4 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [hs1_eq] at this; omega
    rcases hcases with hs0 | hs2 | hs3
    · have hfx := congrArg Prod.fst hpt_eq
      simp only [portalPt_eq, hs1_eq, hsP_eq, ← hs_same, hs0, ↓reduceIte] at hfx
      simp only [DBox.child1_eq, hvf, ↓reduceIte] at hfx
      have hk_eq : k1 = 2 * kP := by
        have hmul : k1 * (b.2.1 / 2) = (2 * kP) * (b.2.1 / 2) := by
          dsimp only [k1, kP]
          have h2' : pP % ps * b.2.1 = 2 * (pP % ps) * (b.2.1 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hlift : liftPortal1 m0 true p1 = some (Sum.inr kP) := by
        simp [liftPortal1_eq, hs1_eq, hs0, k1, hk_eq]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs0]; exact Nat.div_eq_of_lt (Nat.mod_lt _ hps_pos))
        ((portalPt_liftPortal1_outer ha.1 hnot hp1_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hfx := congrArg Prod.fst hpt_eq
      simp only [portalPt_eq, hs1_eq, hsP_eq, ← hs_same, hs2, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hfx
      simp only [DBox.child1_eq, hvf, ↓reduceIte] at hfx
      have hk_eq : k1 = 2 * kP := by
        have hmul : k1 * (b.2.1 / 2) = (2 * kP) * (b.2.1 / 2) := by
          dsimp only [k1, kP]
          have h2' : pP % ps * b.2.1 = 2 * (pP % ps) * (b.2.1 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hlift : liftPortal1 m0 true p1 = some (Sum.inr (2 * ps + kP)) := by
        simp [liftPortal1_eq, hs1_eq, hs2, k1, hk_eq, ps]
      have hkP_lt : kP < ps := Nat.mod_lt _ hps_pos
      have hdiv2 : (2 * ps + kP) / ps = 2 := by
        rw [Nat.mul_comm 2 ps, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt hkP_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := 2 * ps + kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs2, hdiv2])
        ((portalPt_liftPortal1_outer ha.1 hnot hp1_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hlift : liftPortal1 m0 true p1 = some (Sum.inr (3 * ps + k1)) := by
        simp [liftPortal1_eq, hs1_eq, hs3, k1, ps]
      have hk1_lt : k1 < ps := Nat.mod_lt _ hps_pos
      have hdiv3 : (3 * ps + k1) / ps = 3 := by
        rw [Nat.mul_comm 3 ps, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt hk1_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := 3 * ps + k1) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs3, hdiv3])
        ((portalPt_liftPortal1_outer ha.1 hnot hp1_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
  | false =>
    obtain ⟨h2, hpos⟩ := hH hvf
    have hs1_not2 : boxCrossSide b.child1 e ≠ 2 := by
      intro h2'
      rcases boxCrosses_classify ha1.1 hvalid hc1 with ⟨hs, _⟩ | ⟨hs, _⟩ |
          ⟨_, _, _, _, _, hh1', _⟩ | ⟨hs, _⟩
      · omega
      · omega
      · rcases boxCrosses_classify ha.1 hvalid hcb with ⟨hs', _⟩ | ⟨hs', _⟩ |
            ⟨_, _, _, _, _, hhP', _⟩ | ⟨hs', _⟩
        · omega
        · omega
        · have := (isHBridgeAt_unique hh1' hhP').2.1; simp [DBox.child1_eq, hvf] at this; omega
        · omega
      · omega
    have hcases : boxCrossSide b.child1 e = 0 ∨ boxCrossSide b.child1 e = 1 ∨
        boxCrossSide b.child1 e = 3 := by
      have : p1 / sidePortals m0 < 4 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [hs1_eq] at this; omega
    rcases hcases with hs0 | hs1 | hs3
    · have hlift : liftPortal1 m0 false p1 = some (Sum.inr k1) := by
        simp [liftPortal1_eq, hs1_eq, hs0, k1]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := k1) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs0]; exact Nat.div_eq_of_lt (Nat.mod_lt _ hps_pos))
        ((portalPt_liftPortal1_outer ha.1 hnot hp1_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hfy := congrArg Prod.snd hpt_eq
      simp only [portalPt_eq, hs1_eq, hsP_eq, ← hs_same, hs1, show (1 : ℕ) ≠ 0 by decide,
        ↓reduceIte] at hfy
      simp only [DBox.child1_eq, hvf, Bool.false_eq_true, ↓reduceIte] at hfy
      have hk_eq : k1 = 2 * kP := by
        have hmul : k1 * (b.2.2 / 2) = (2 * kP) * (b.2.2 / 2) := by
          dsimp only [k1, kP]
          have h2' : pP % ps * b.2.2 = 2 * (pP % ps) * (b.2.2 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hlift : liftPortal1 m0 false p1 = some (Sum.inr (ps + kP)) := by
        simp [liftPortal1_eq, hs1_eq, hs1, k1, hk_eq, ps]
      have hkP_lt : kP < ps := Nat.mod_lt _ hps_pos
      have hdiv1 : (ps + kP) / ps = 1 := by
        rw [show ps + kP = ps * 1 + kP by ring, Nat.mul_add_div hps_pos,
          Nat.div_eq_of_lt hkP_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := ps + kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs1, hdiv1])
        ((portalPt_liftPortal1_outer ha.1 hnot hp1_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hfy := congrArg Prod.snd hpt_eq
      simp only [portalPt_eq, hs1_eq, hsP_eq, ← hs_same, hs3, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfy
      simp only [DBox.child1_eq, hvf, Bool.false_eq_true, ↓reduceIte] at hfy
      have hk_eq : k1 = 2 * kP := by
        have hmul : k1 * (b.2.2 / 2) = (2 * kP) * (b.2.2 / 2) := by
          dsimp only [k1, kP]
          have h2' : pP % ps * b.2.2 = 2 * (pP % ps) * (b.2.2 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hlift : liftPortal1 m0 false p1 = some (Sum.inr (3 * ps + kP)) := by
        simp [liftPortal1_eq, hs1_eq, hs3, k1, hk_eq, ps]
      have hkP_lt : kP < ps := Nat.mod_lt _ hps_pos
      have hdiv3 : (3 * ps + kP) / ps = 3 := by
        rw [Nat.mul_comm 3 ps, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt hkP_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := 3 * ps + kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs3, hdiv3])
        ((portalPt_liftPortal1_outer ha.1 hnot hp1_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]

/-- Outer-boundary lifting for `b.child2`: if `e` crosses both `∂(b.child2)` and `∂b`, then
`liftPortal2` maps `boxPortalIdx m0 b.child2 e` to `some (Sum.inr (boxPortalIdx m0 b e))`. -/
theorem boxPortalIdx_lift2_outer {h m0 : ℕ} (hm0 : 1 ≤ m0) {b : DBox}
    (ha : b.Aligned h) (hnot : b.isLeaf = false) {e : GVert × GVert}
    (hvalid : IsValidGridEdge (2 ^ h) e)
    (hportV : ∀ u cy y, IsVBridgeAt u cy y e →
      ∃ k : ℕ, y = (k : ℝ) * ((2 ^ lev2 h u : ℕ) : ℝ) / (m0 : ℝ))
    (hportH : ∀ cx v x, IsHBridgeAt cx v x e →
      ∃ k : ℕ, x = (k : ℝ) * ((2 ^ lev2 h v : ℕ) : ℝ) / (2 * (m0 : ℝ)))
    (hc2 : boxCrosses b.child2 e = true) (hcb : boxCrosses b e = true) :
    liftPortal2 m0 b.isVert (boxPortalIdx m0 b.child2 e) =
      some (Sum.inr (boxPortalIdx m0 b e)) := by
  obtain ⟨_, ha2⟩ := DBox.aligned_children ha hnot
  obtain ⟨_, _, hV, hH⟩ := DBox.valid_children ha.1 hnot
  obtain ⟨hs2_eq, hp2_lt, hpt2, _⟩ := boxPortalIdx_spec hm0 ha2 hvalid hportV hportH hc2
  obtain ⟨hsP_eq, _, hptP, _⟩ := boxPortalIdx_spec hm0 ha hvalid hportV hportH hcb
  have hpt_eq : portalPt m0 b.child2 (boxPortalIdx m0 b.child2 e) =
      portalPt m0 b (boxPortalIdx m0 b e) :=
    portalPt_eq_of_plane_eq (hpt2.trans hptP.symm)
  have hs_same : boxCrossSide b.child2 e = boxCrossSide b e := by
    obtain ⟨hw1, hh1⟩ := ha.1.pos_dims
    have h2_c := boxCrosses_classify ha2.1 hvalid hc2
    have hP_c := boxCrosses_classify ha.1 hvalid hcb
    cases hvf : b.isVert with
    | true =>
      obtain ⟨h2, hpos⟩ := hV hvf
      rcases h2_c with ⟨hs2, cx2, x2, _, _, hh2', _⟩ | ⟨hs2, cy2, y2, _, _, hv2', _⟩ |
          ⟨hs2, cx2, x2, _, _, hh2', _⟩ | ⟨hs2, cy2, y2, _, _, hv2', _⟩ <;>
        rcases hP_c with ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ |
            ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ <;>
        first
        | (exact hs2.trans hsP.symm)
        | (exfalso; rcases hh2' with ⟨_, rfl | rfl⟩ <;> rcases hvP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (exfalso; rcases hv2' with ⟨_, rfl | rfl⟩ <;> rcases hhP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (have hEq := (isHBridgeAt_unique hh2' hhP').2.1
           simp [DBox.child2_eq, hvf] at hEq; omega)
        | (have hEq := (isVBridgeAt_unique hv2' hvP').1
           simp [DBox.child2_eq, hvf] at hEq; omega)
    | false =>
      obtain ⟨h2, hpos⟩ := hH hvf
      rcases h2_c with ⟨hs2, cx2, x2, _, _, hh2', _⟩ | ⟨hs2, cy2, y2, _, _, hv2', _⟩ |
          ⟨hs2, cx2, x2, _, _, hh2', _⟩ | ⟨hs2, cy2, y2, _, _, hv2', _⟩ <;>
        rcases hP_c with ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ |
            ⟨hsP, cxP, xP, _, _, hhP', _⟩ | ⟨hsP, cyP, yP, _, _, hvP', _⟩ <;>
        first
        | (exact hs2.trans hsP.symm)
        | (exfalso; rcases hh2' with ⟨_, rfl | rfl⟩ <;> rcases hvP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (exfalso; rcases hv2' with ⟨_, rfl | rfl⟩ <;> rcases hhP' with ⟨_, h | h⟩ <;>
            simp [mkVBridge_eq, mkHBridge_eq, Prod.swap] at h)
        | (have hEq := (isHBridgeAt_unique hh2' hhP').2.1
           simp [DBox.child2_eq, hvf] at hEq; omega)
        | (have hEq := (isVBridgeAt_unique hv2' hvP').1
           simp [DBox.child2_eq, hvf] at hEq; omega)
  set p2 := boxPortalIdx m0 b.child2 e
  set pP := boxPortalIdx m0 b e
  set k2 := p2 % sidePortals m0
  set kP := pP % sidePortals m0
  let ps := sidePortals m0
  have hps_pos : 0 < sidePortals m0 := by rw [sidePortals_eq]; omega
  cases hvf : b.isVert with
  | true =>
    obtain ⟨h2, hpos⟩ := hV hvf
    have hs2_not3 : boxCrossSide b.child2 e ≠ 3 := by
      intro h3
      rcases boxCrosses_classify ha2.1 hvalid hc2 with ⟨hs, _⟩ | ⟨hs, _⟩ |
          ⟨hs, _⟩ | ⟨_, _, _, _, _, hv2', _⟩
      · omega
      · omega
      · omega
      · rcases boxCrosses_classify ha.1 hvalid hcb with ⟨hs', _⟩ | ⟨hs', _⟩ |
            ⟨hs', _⟩ | ⟨_, _, _, _, _, hvP', _⟩
        · omega
        · omega
        · omega
        · have := (isVBridgeAt_unique hv2' hvP').1; simp [DBox.child2_eq, hvf] at this; omega
    have hcases : boxCrossSide b.child2 e = 0 ∨ boxCrossSide b.child2 e = 1 ∨
        boxCrossSide b.child2 e = 2 := by
      have : p2 / sidePortals m0 < 4 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [hs2_eq] at this; omega
    rcases hcases with hs0 | hs1 | hs2
    · have hfx := congrArg Prod.fst hpt_eq
      simp only [portalPt_eq, hs2_eq, hsP_eq, ← hs_same, hs0, ↓reduceIte] at hfx
      simp only [DBox.child2_eq, hvf, ↓reduceIte] at hfx
      have hk_eq : k2 + 2 * m0 = 2 * kP := by
        have hmul : (k2 + 2 * m0) * (b.2.1 / 2) = (2 * kP) * (b.2.1 / 2) := by
          dsimp only [k2, kP]
          have h1 : 2 * m0 * (b.1.1 + b.2.1 / 2) + p2 % ps * (b.2.1 / 2) =
              2 * m0 * b.1.1 + (p2 % ps + 2 * m0) * (b.2.1 / 2) := by ring
          have h2' : 2 * m0 * b.1.1 + pP % ps * b.2.1 =
              2 * m0 * b.1.1 + (2 * (pP % ps)) * (b.2.1 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h1 h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hk2_even : k2 % 2 = 0 := by omega
      have hkP_eq : m0 + k2 / 2 = kP := by omega
      have hlift : liftPortal2 m0 true p2 = some (Sum.inr kP) := by
        simp [liftPortal2_eq, hs2_eq, hs0, k2, hk2_even, hkP_eq]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs0]; exact Nat.div_eq_of_lt (Nat.mod_lt _ hps_pos))
        ((portalPt_liftPortal2_outer ha.1 hnot hp2_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hlift : liftPortal2 m0 true p2 = some (Sum.inr (ps + k2)) := by
        simp [liftPortal2_eq, hs2_eq, hs1, k2, ps]
      have hk2_lt : k2 < ps := Nat.mod_lt _ hps_pos
      have hdiv1 : (ps + k2) / ps = 1 := by
        rw [show ps + k2 = ps * 1 + k2 by ring, Nat.mul_add_div hps_pos,
          Nat.div_eq_of_lt hk2_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := ps + k2) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs1, hdiv1])
        ((portalPt_liftPortal2_outer ha.1 hnot hp2_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hfx := congrArg Prod.fst hpt_eq
      simp only [portalPt_eq, hs2_eq, hsP_eq, ← hs_same, hs2, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hfx
      simp only [DBox.child2_eq, hvf, ↓reduceIte] at hfx
      have hk_eq : k2 + 2 * m0 = 2 * kP := by
        have hmul : (k2 + 2 * m0) * (b.2.1 / 2) = (2 * kP) * (b.2.1 / 2) := by
          dsimp only [k2, kP]
          have h1 : 2 * m0 * (b.1.1 + b.2.1 / 2) + p2 % ps * (b.2.1 / 2) =
              2 * m0 * b.1.1 + (p2 % ps + 2 * m0) * (b.2.1 / 2) := by ring
          have h2' : 2 * m0 * b.1.1 + pP % ps * b.2.1 =
              2 * m0 * b.1.1 + (2 * (pP % ps)) * (b.2.1 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h1 h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hk2_even : k2 % 2 = 0 := by omega
      have hkP_eq : m0 + k2 / 2 = kP := by omega
      have hlift : liftPortal2 m0 true p2 = some (Sum.inr (2 * ps + kP)) := by
        simp [liftPortal2_eq, hs2_eq, hs2, k2, hk2_even, hkP_eq, ps]
      have hkP_lt : kP < ps := Nat.mod_lt _ hps_pos
      have hdiv2 : (2 * ps + kP) / ps = 2 := by
        rw [Nat.mul_comm 2 ps, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt hkP_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := 2 * ps + kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs2, hdiv2])
        ((portalPt_liftPortal2_outer ha.1 hnot hp2_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
  | false =>
    obtain ⟨h2, hpos⟩ := hH hvf
    have hs2_not0 : boxCrossSide b.child2 e ≠ 0 := by
      intro h0
      rcases boxCrosses_classify ha2.1 hvalid hc2 with ⟨_, _, _, _, _, hh2', _⟩ | ⟨hs, _⟩ |
          ⟨hs, _⟩ | ⟨hs, _⟩
      · rcases boxCrosses_classify ha.1 hvalid hcb with ⟨_, _, _, _, _, hhP', _⟩ | ⟨hs', _⟩ |
            ⟨hs', _⟩ | ⟨hs', _⟩
        · have := (isHBridgeAt_unique hh2' hhP').2.1; simp [DBox.child2_eq, hvf] at this; omega
        · omega
        · omega
        · omega
      · omega
      · omega
      · omega
    have hcases : boxCrossSide b.child2 e = 1 ∨ boxCrossSide b.child2 e = 2 ∨
        boxCrossSide b.child2 e = 3 := by
      have : p2 / sidePortals m0 < 4 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      rw [hs2_eq] at this; omega
    rcases hcases with hs1 | hs2 | hs3
    · have hfy := congrArg Prod.snd hpt_eq
      simp only [portalPt_eq, hs2_eq, hsP_eq, ← hs_same, hs1, show (1 : ℕ) ≠ 0 by decide,
        ↓reduceIte] at hfy
      simp only [DBox.child2_eq, hvf, Bool.false_eq_true, ↓reduceIte] at hfy
      have hk_eq : k2 + 2 * m0 = 2 * kP := by
        have hmul : (k2 + 2 * m0) * (b.2.2 / 2) = (2 * kP) * (b.2.2 / 2) := by
          dsimp only [k2, kP]
          have h1 : 2 * m0 * (b.1.2 + b.2.2 / 2) + p2 % ps * (b.2.2 / 2) =
              2 * m0 * b.1.2 + (p2 % ps + 2 * m0) * (b.2.2 / 2) := by ring
          have h2' : 2 * m0 * b.1.2 + pP % ps * b.2.2 =
              2 * m0 * b.1.2 + (2 * (pP % ps)) * (b.2.2 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h1 h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hk2_even : k2 % 2 = 0 := by omega
      have hkP_eq : m0 + k2 / 2 = kP := by omega
      have hlift : liftPortal2 m0 false p2 = some (Sum.inr (ps + kP)) := by
        simp [liftPortal2_eq, hs2_eq, hs1, k2, hk2_even, hkP_eq, ps]
      have hkP_lt : kP < ps := Nat.mod_lt _ hps_pos
      have hdiv1 : (ps + kP) / ps = 1 := by
        rw [show ps + kP = ps * 1 + kP by ring, Nat.mul_add_div hps_pos,
          Nat.div_eq_of_lt hkP_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := ps + kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs1, hdiv1])
        ((portalPt_liftPortal2_outer ha.1 hnot hp2_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hlift : liftPortal2 m0 false p2 = some (Sum.inr (2 * ps + k2)) := by
        simp [liftPortal2_eq, hs2_eq, hs2, k2, ps]
      have hk2_lt : k2 < ps := Nat.mod_lt _ hps_pos
      have hdiv2 : (2 * ps + k2) / ps = 2 := by
        rw [Nat.mul_comm 2 ps, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt hk2_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := 2 * ps + k2) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs2, hdiv2])
        ((portalPt_liftPortal2_outer ha.1 hnot hp2_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]
    · have hfy := congrArg Prod.snd hpt_eq
      simp only [portalPt_eq, hs2_eq, hsP_eq, ← hs_same, hs3, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfy
      simp only [DBox.child2_eq, hvf, Bool.false_eq_true, ↓reduceIte] at hfy
      have hk_eq : k2 + 2 * m0 = 2 * kP := by
        have hmul : (k2 + 2 * m0) * (b.2.2 / 2) = (2 * kP) * (b.2.2 / 2) := by
          dsimp only [k2, kP]
          have h1 : 2 * m0 * (b.1.2 + b.2.2 / 2) + p2 % ps * (b.2.2 / 2) =
              2 * m0 * b.1.2 + (p2 % ps + 2 * m0) * (b.2.2 / 2) := by ring
          have h2' : 2 * m0 * b.1.2 + pP % ps * b.2.2 =
              2 * m0 * b.1.2 + (2 * (pP % ps)) * (b.2.2 / 2) := by
            conv_lhs => rw [← h2]
            ring
          dsimp only [ps] at h1 h2'
          omega
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hk2_even : k2 % 2 = 0 := by omega
      have hkP_eq : m0 + k2 / 2 = kP := by omega
      have hlift : liftPortal2 m0 false p2 = some (Sum.inr (3 * ps + kP)) := by
        simp [liftPortal2_eq, hs2_eq, hs3, k2, hk2_even, hkP_eq, ps]
      have hkP_lt : kP < ps := Nat.mod_lt _ hps_pos
      have hdiv3 : (3 * ps + kP) / ps = 3 := by
        rw [Nat.mul_comm 3 ps, Nat.mul_add_div hps_pos, Nat.div_eq_of_lt hkP_lt, add_zero]
      have hsame := portal_idx_unique_on_side ha.1 (p₁ := 3 * ps + kP) (p₂ := pP)
        (by rw [hsP_eq, ← hs_same, hs3, hdiv3])
        ((portalPt_liftPortal2_outer ha.1 hnot hp2_lt (hvf ▸ hlift)).2.symm.trans hpt_eq)
      rw [hlift, hsame]

/-! ### Per-Side Crossing Bound (`≤ r0 + 4`) -/

private theorem filter_le_sum_three {α : Type*} (l : List α) (p p1 p2 p3 : α → Bool)
    (hcov : ∀ x ∈ l, p x = true → p1 x = true ∨ p2 x = true ∨ p3 x = true) :
    (l.filter p).length ≤ (l.filter p1).length + (l.filter p2).length + (l.filter p3).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ih' := ih fun x hx => hcov x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases p1 a <;> cases p2 a <;> cases p3 a <;> simp <;> omega
    · simp only [↓reduceIte, List.length_cons]
      rcases hcov a List.mem_cons_self hp with h1 | h2 | h3
      · rw [h1]; cases p2 a <;> cases p3 a <;> simp <;> omega
      · rw [h2]; cases p1 a <;> cases p3 a <;> simp <;> omega
      · rw [h3]; cases p1 a <;> cases p2 a <;> simp <;> omega

/-- Crossing-count bound: if `H` is valid and `IsCrossingBounded r0 h H`, then every side
`s ∈ {0, 1, 2, 3}` of every aligned dissection box `b` is crossed by at most `r0 + 4` edges of
`H`. -/
theorem boxSideCrossCount_le {h r0 : ℕ} {b : DBox} (ha : b.Aligned h)
    {H : List (GVert × GVert)} (hvalid : ∀ e ∈ H, IsValidGridEdge (2 ^ h) e)
    (hcb : IsCrossingBounded r0 h H) (s : ℕ) (hs : s < 4) :
    (H.filter fun e => boxCrosses b e && decide (boxCrossSide b e = s)).length ≤ r0 + 4 := by
  classical
  obtain ⟨hw1, hh1⟩ := ha.1.pos_dims
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  -- Helper for horizontal sides (`s = 0` or `s = 2`)
  have hhoriz : ∀ (v : ℕ), (v = b.1.2 ∨ v = b.1.2 + b.2.2) →
      (∀ e ∈ H, boxCrosses b e = true → boxCrossSide b e = s →
        ∃ cx x, b.1.1 ≤ cx ∧ cx < b.1.1 + b.2.1 ∧ IsHBridgeAt cx v x e ∧
          (cx : ℝ) ≤ x ∧ x ≤ (cx : ℝ) + 1) →
      (H.filter fun e => boxCrosses b e && decide (boxCrossSide b e = s)).length ≤ r0 + 4 := by
    intro v hv hspec
    by_cases hvr : 1 ≤ v ∧ v < 2 * 2 ^ h
    · obtain ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩ := ha.1
      all_goals
        have hle_lev : k ≤ lev2 h v := by
          have hd := (ha.horiz_side_dvd hv hvr.1 hvr.2).2
          rw [hw] at hd
          exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
            (Nat.le_of_dvd (by positivity) hd)
        obtain ⟨q, hq⟩ := ha.2.1
        have hq_lt : q < 2 * 2 ^ h := by
          have : (q + 1) * b.2.1 ≤ 2 * 2 ^ h := by
            rw [Nat.add_mul, one_mul, Nat.mul_comm, ← hq]; exact ha.2.2.2.1
          nlinarith
        have hb1 := (hcb.2 v hvr.1 hvr.2).1 k hle_lev q hq_lt
        have hb2 := (hcb.2 v hvr.1 hvr.2).2 b.1.1 (b.1.1 : ℝ)
        have hb3 := (hcb.2 v hvr.1 hvr.2).2 (b.1.1 + b.2.1 - 1) ((b.1.1 + b.2.1 : ℕ) : ℝ)
        have hcov := filter_le_sum_three H
          (fun e => boxCrosses b e && decide (boxCrossSide b e = s))
          (fun e => isHBridgeOn v e && inOpenSeg (2 ^ k) q (hBridgeCoord e))
          (fun e => decide (IsHBridgeAt b.1.1 v (b.1.1 : ℝ) e))
          (fun e => decide (IsHBridgeAt (b.1.1 + b.2.1 - 1) v ((b.1.1 + b.2.1 : ℕ) : ℝ) e))
          (fun e he hpe => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
            obtain ⟨cx, x, hcx1, hcx2, hhb, hx1, hx2⟩ := hspec e he hpe.1 hpe.2
            have hon : isHBridgeOn v e = true := decide_eq_true ⟨cx, x, hhb⟩
            have hc_eq : hBridgeCoord e = (cx, x) := by
              have hu := isHBridgeAt_unique (isHBridgeAt_of_isHBridgeOn hon) hhb
              exact Prod.ext hu.1 hu.2.2
            have hlo : ((q * 2 ^ k : ℕ) : ℝ) ≤ x := by
              have : q * 2 ^ k ≤ cx := by rw [← hw, Nat.mul_comm, ← hq]; exact hcx1
              exact le_trans (by exact_mod_cast this) hx1
            have hhi : x ≤ (((q + 1) * 2 ^ k : ℕ) : ℝ) := by
              have : cx + 1 ≤ (q + 1) * 2 ^ k := by
                rw [← hw, Nat.add_mul, one_mul, Nat.mul_comm q, ← hq]; omega
              exact le_trans hx2 (by exact_mod_cast this)
            by_cases hlt1 : ((q * 2 ^ k : ℕ) : ℝ) < x
            · by_cases hlt2 : x < (((q + 1) * 2 ^ k : ℕ) : ℝ)
              · left
                push_cast at hlt1 hlt2
                simp [hon, inOpenSeg_eq, hc_eq, hlt1, hlt2]
              · right; right
                have hxeq : x = ((b.1.1 + b.2.1 : ℕ) : ℝ) := by
                  have : (q + 1) * 2 ^ k = b.1.1 + b.2.1 := by
                    rw [← hw, Nat.add_mul, one_mul, Nat.mul_comm q, ← hq]
                  rw [this] at hhi hlt2; linarith
                have hcxeq : cx = b.1.1 + b.2.1 - 1 := by
                  have : ((b.1.1 + b.2.1 : ℕ) : ℝ) ≤ (cx : ℝ) + 1 := by linarith
                  have : b.1.1 + b.2.1 ≤ cx + 1 := by exact_mod_cast this
                  omega
                rw [hcxeq, hxeq] at hhb; exact decide_eq_true hhb
            · right; left
              have hxeq : x = (b.1.1 : ℝ) := by
                have : q * 2 ^ k = b.1.1 := by rw [← hw, Nat.mul_comm, ← hq]
                rw [this] at hlo hlt1; linarith
              have hcxeq : cx = b.1.1 := by
                have : (cx : ℝ) ≤ (b.1.1 : ℝ) := by linarith
                have : cx ≤ b.1.1 := by exact_mod_cast this
                omega
              rw [hcxeq, hxeq] at hhb; exact decide_eq_true hhb)
        omega
    · have hnil : (H.filter fun e => boxCrosses b e && decide (boxCrossSide b e = s)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he hpe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
        obtain ⟨cx, x, _, _, hhb, _⟩ := hspec e he hpe.1 hpe.2
        have hv1 : 1 ≤ v := hhb.1
        have hve := hvalid e he
        have hv2 : v < 2 * 2 ^ h := by
          rcases hhb with ⟨_, rfl | rfl⟩
          · exact hve.2.1.2.1
          · exact hve.1.2.1
        exact hvr ⟨hv1, hv2⟩
      rw [hnil]; simp
  -- Helper for vertical sides (`s = 1` or `s = 3`)
  have hvert : ∀ (u : ℕ), (u = b.1.1 ∨ u = b.1.1 + b.2.1) →
      (∀ e ∈ H, boxCrosses b e = true → boxCrossSide b e = s →
        ∃ cy y, b.1.2 ≤ cy ∧ cy < b.1.2 + b.2.2 ∧ IsVBridgeAt u cy y e ∧
          (cy : ℝ) ≤ y ∧ y ≤ (cy : ℝ) + 1) →
      (H.filter fun e => boxCrosses b e && decide (boxCrossSide b e = s)).length ≤ r0 + 4 := by
    intro u hu hspec
    by_cases hur : 1 ≤ u ∧ u < 2 * 2 ^ h
    · have hdu := (ha.vert_side_dvd hu hur.1 hur.2).2
      have hopen_ex : ∃ j q, j ≤ lev2 h u ∧ q < 2 * 2 ^ h ∧
          q * (2 * 2 ^ j) ≤ b.1.2 ∧ b.1.2 + b.2.2 ≤ (q + 1) * (2 * 2 ^ j) := by
        rcases ha.1 with ⟨k, ⟨hw, hh⟩ | ⟨hw, hh⟩⟩
        · cases k with
          | zero =>
            refine ⟨0, b.1.2 / 2, Nat.zero_le _, by have := ha.2.2.2.2; omega, by omega, by omega⟩
          | succ k' =>
            have hkl : k' ≤ lev2 h u := by
              rw [hh, pow_succ, Nat.mul_comm] at hdu
              have hd2 : 2 ^ k' ∣ 2 ^ lev2 h u :=
                (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdu
              exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
                (Nat.le_of_dvd (by positivity) hd2)
            obtain ⟨q, hq⟩ := ha.2.2.1
            have h2k : 2 * 2 ^ k' = b.2.2 := by rw [hh, pow_succ]; ring
            have hq_lt : q < 2 * 2 ^ h := by
              have : (q + 1) * b.2.2 ≤ 2 * 2 ^ h := by
                rw [Nat.add_mul, one_mul, Nat.mul_comm, ← hq]; exact ha.2.2.2.2
              nlinarith
            refine ⟨k', q, hkl, hq_lt, ?_, ?_⟩
            · rw [h2k, Nat.mul_comm, ← hq]
            · rw [h2k, Nat.add_mul, one_mul, Nat.mul_comm q, ← hq]
        · have hkl : k ≤ lev2 h u := by
            rw [hh, pow_succ, Nat.mul_comm] at hdu
            have hd2 : 2 ^ k ∣ 2 ^ lev2 h u :=
              (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdu
            exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
              (Nat.le_of_dvd (by positivity) hd2)
          obtain ⟨q, hq⟩ := ha.2.2.1
          have h2k : 2 * 2 ^ k = b.2.2 := by rw [hh, pow_succ]; ring
          have hq_lt : q < 2 * 2 ^ h := by
            have : (q + 1) * b.2.2 ≤ 2 * 2 ^ h := by
              rw [Nat.add_mul, one_mul, Nat.mul_comm, ← hq]; exact ha.2.2.2.2
            nlinarith
          refine ⟨k, q, hkl, hq_lt, ?_, ?_⟩
          · rw [h2k, Nat.mul_comm, ← hq]
          · rw [h2k, Nat.add_mul, one_mul, Nat.mul_comm q, ← hq]
      obtain ⟨j, q, hj_le, hq_lt, hq_lo, hq_hi⟩ := hopen_ex
      have hb1 := (hcb.1 u hur.1 hur.2).1 j hj_le q hq_lt
      have hb2 := (hcb.1 u hur.1 hur.2).2 b.1.2 (b.1.2 : ℝ)
      have hb3 := (hcb.1 u hur.1 hur.2).2 (b.1.2 + b.2.2 - 1) ((b.1.2 + b.2.2 : ℕ) : ℝ)
      have hcov := filter_le_sum_three H
        (fun e => boxCrosses b e && decide (boxCrossSide b e = s))
        (fun e => isVBridgeOn u e && inOpenSeg (2 * 2 ^ j) q (vBridgeCoord e))
        (fun e => decide (IsVBridgeAt u b.1.2 (b.1.2 : ℝ) e))
        (fun e => decide (IsVBridgeAt u (b.1.2 + b.2.2 - 1) ((b.1.2 + b.2.2 : ℕ) : ℝ) e))
        (fun e he hpe => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
          obtain ⟨cy, y, hcy1, hcy2, hvb, hy1, hy2⟩ := hspec e he hpe.1 hpe.2
          have hon : isVBridgeOn u e = true := decide_eq_true ⟨cy, y, hvb⟩
          have hc_eq : vBridgeCoord e = (cy, y) := by
            have hu := isVBridgeAt_unique (isVBridgeAt_of_isVBridgeOn hon) hvb
            exact Prod.ext hu.2.1 hu.2.2
          have hlo : (b.1.2 : ℝ) ≤ y := le_trans (by exact_mod_cast hcy1) hy1
          have hhi : y ≤ ((b.1.2 + b.2.2 : ℕ) : ℝ) := le_trans hy2 (by exact_mod_cast hcy2)
          by_cases hlt1 : (b.1.2 : ℝ) < y
          · by_cases hlt2 : y < ((b.1.2 + b.2.2 : ℕ) : ℝ)
            · left
              have hq1 : ((q * (2 * 2 ^ j) : ℕ) : ℝ) < y :=
                lt_of_le_of_lt (by exact_mod_cast hq_lo) hlt1
              have hq2 : y < (((q + 1) * (2 * 2 ^ j) : ℕ) : ℝ) :=
                lt_of_lt_of_le hlt2 (by exact_mod_cast hq_hi)
              push_cast at hq1 hq2
              simp [hon, inOpenSeg_eq, hc_eq, hq1, hq2]
            · right; right
              have hyeq : y = ((b.1.2 + b.2.2 : ℕ) : ℝ) := by linarith
              have hcyeq : cy = b.1.2 + b.2.2 - 1 := by
                have : ((b.1.2 + b.2.2 : ℕ) : ℝ) ≤ (cy : ℝ) + 1 := by linarith
                have : b.1.2 + b.2.2 ≤ cy + 1 := by exact_mod_cast this
                omega
              rw [hcyeq, hyeq] at hvb; exact decide_eq_true hvb
          · right; left
            have hyeq : y = (b.1.2 : ℝ) := by linarith
            have hcyeq : cy = b.1.2 := by
              have : (cy : ℝ) ≤ (b.1.2 : ℝ) := by linarith
              have : cy ≤ b.1.2 := by exact_mod_cast this
              omega
            rw [hcyeq, hyeq] at hvb; exact decide_eq_true hvb)
      omega
    · have hnil : (H.filter fun e => boxCrosses b e && decide (boxCrossSide b e = s)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he hpe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
        obtain ⟨cy, y, _, _, hvb, _⟩ := hspec e he hpe.1 hpe.2
        have hu1 : 1 ≤ u := hvb.1
        have hve := hvalid e he
        have hu2 : u < 2 * 2 ^ h := by
          rcases hvb with ⟨_, rfl | rfl⟩
          · exact hve.2.1.1
          · exact hve.1.1
        exact hur ⟨hu1, hu2⟩
      rw [hnil]; simp
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hhoriz b.1.2 (Or.inl rfl) fun e he hc hse => by
      rcases boxCrosses_classify ha.1 (hvalid e he) hc with h | h | h | h
      · exact h.2
      · omega
      · omega
      · omega
  · exact hvert (b.1.1 + b.2.1) (Or.inr rfl) fun e he hc hse => by
      rcases boxCrosses_classify ha.1 (hvalid e he) hc with h | h | h | h
      · omega
      · exact h.2
      · omega
      · omega
  · exact hhoriz (b.1.2 + b.2.2) (Or.inr rfl) fun e he hc hse => by
      rcases boxCrosses_classify ha.1 (hvalid e he) hc with h | h | h | h
      · omega
      · omega
      · exact h.2
      · omega
  · exact hvert b.1.1 (Or.inl rfl) fun e he hc hse => by
      rcases boxCrosses_classify ha.1 (hvalid e he) hc with h | h | h | h
      · omega
      · omega
      · omega
      · exact h.2

end Papers.arxiv_2209_05520
