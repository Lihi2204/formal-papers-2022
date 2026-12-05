module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_10583.HullBST
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Right Convex Hull Composition and Bridge Geometry (`arXiv:2210.10583`)

This module establishes the geometric invariants underlying the Overmars–van Leeuwen (1981)
dynamic lower-right convex hull used in `GreedyOr` (`main.tex:514-573`):

* Half-plane epigraph characterization `ChainEpi` of `IsLowerRightChain` (`mem_chainEpi_iff`).
* Hull composition theorem `isLowerRightConvexHull_union_of_hulls`
  (`hull(X₁ ∪ X₂) = hull(H₁ ∪ H₂)`).
* Bridge characterization `IsBridge`, existence (`exists_isBridge`), and uniqueness
  (`IsBridge.unique`) for strictly `x`-separated lower-right chains, together with exact
  4-point affine-sandwich elimination identities.
-/

public section

namespace Papers.arxiv_2210_10583

/-! ### Exact Rational Orientation Determinant and Supporting-Line Lemmas -/

/-- Exact rational twice-area determinant
`(q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)`. -/
@[expose] def cross2DQ {ι : Type*} (p q r : HullPoint ι) : ℚ :=
  (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)

/-- Casting `cross2DQ` to `ℝ` equals `cross2D` on `toProd`. -/
theorem cross2DQ_cast {ι : Type*} (p q r : HullPoint ι) :
    (cross2DQ p q r : ℝ) = cross2D p.toProd q.toProd r.toProd := by
  simp [cross2DQ, cross2D_eq_det]

/-- Cyclic invariance of `cross2D`. -/
theorem cross2D_cycle (a b c : ℝ × ℝ) : cross2D a b c = cross2D b c a := by
  simp only [cross2D_eq_det]; ring

/-- Antisymmetry of `cross2D` in the last two arguments. -/
theorem cross2D_swap23 (a b c : ℝ × ℝ) : cross2D a c b = -cross2D a b c := by
  simp only [cross2D_eq_det]; ring

/-- On any lower-right chain `L`, every element `L[j]` lies on or above the line through any
consecutive pair `(L[i], L[i + 1])`, with strict inequality when `j ∉ {i, i + 1}`. -/
theorem IsLowerRightChain.cross2D_consec_nonneg {L : List (ℝ × ℝ)} (hL : IsLowerRightChain L)
    {i j : ℕ} (hi : i + 1 < L.length) (hj : j < L.length) :
    0 ≤ cross2D L[i] L[i + 1] L[j] := by
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have hc := hL.cross2D_pos hlt (by omega : i < i + 1) hi
    rw [cross2D_cycle] at hc
    exact le_of_lt hc
  · simp only [cross2D_eq_det]; ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
    · change 0 ≤ cross2D L[i] L[i + 1] L[i + 1]
      simp only [cross2D_eq_det]; ring_nf; exact le_rfl
    · exact le_of_lt (hL.cross2D_pos (by omega : i < i + 1) hgt2 hj)

/-- Strict version: on any lower-right chain `L`, if `j < i` or `i + 1 < j`, then
`0 < cross2D L[i] L[i + 1] L[j]`. -/
theorem IsLowerRightChain.cross2D_consec_pos {L : List (ℝ × ℝ)} (hL : IsLowerRightChain L)
    {i j : ℕ} (hi : i + 1 < L.length) (hj : j < L.length) (hne1 : j ≠ i) (hne2 : j ≠ i + 1) :
    0 < cross2D L[i] L[i + 1] L[j] := by
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have hc := hL.cross2D_pos hlt (by omega : i < i + 1) hi
    rw [cross2D_cycle] at hc
    exact hc
  · exact hL.cross2D_pos (by omega : i < i + 1) (by omega : i + 1 < j) hj

/-! ### Half-Plane Epigraph Characterization and Hull Composition -/

/-- Half-plane epigraph of a nonempty lower-right chain `H`: the set of points `z` with
`z.1 ≤ H.last.1`, `H.head.2 ≤ z.2`, and `0 ≤ cross2D H[i] H[i+1] z` for every consecutive edge. -/
@[expose] def ChainEpi (H : List (ℝ × ℝ)) (hne : H ≠ []) (z : ℝ × ℝ) : Prop :=
  z.1 ≤ (H.getLast hne).1 ∧ (H.head hne).2 ≤ z.2 ∧
  ∀ i (hi : i + 1 < H.length), 0 ≤ cross2D H[i] H[i + 1] z

/-- Exact equivalence between Definition 1 coverage (`q ∈ H ∨ dominated ∨ on/above segment`) and
membership in `ChainEpi H`. -/
theorem mem_chainEpi_iff {H : List (ℝ × ℝ)} (hH : IsLowerRightChain H) (hne : H ≠ [])
    (z : ℝ × ℝ) :
    ChainEpi H hne z ↔
      z ∈ H ∨ (∃ r ∈ H, Dominates r z) ∨ (∃ a ∈ H, ∃ b ∈ H, OnOrAboveSegment a z b) := by
  have hxy : ∀ i j (hij : i < j) (hj : j < H.length),
      (H[i]'(lt_trans hij hj)).1 < H[j].1 ∧ (H[i]'(lt_trans hij hj)).2 < H[j].2 :=
    fun i j hij hj ↦ List.pairwise_iff_getElem.mp hH.1 i j (lt_trans hij hj) hj hij
  have hlen_pos : 0 < H.length := List.length_pos_of_ne_nil hne
  have hhead_eq : H.head hne = H[0]'hlen_pos := List.head_eq_getElem_zero hne
  have hlast_eq : H.getLast hne = H[H.length - 1]'(by omega) := List.getLast_eq_getElem hne
  constructor
  · rintro ⟨hzx, hzy, hcross⟩
    rw [hhead_eq] at hzy
    rw [hlast_eq] at hzx
    by_cases hle0 : z.1 ≤ (H[0]'hlen_pos).1
    · by_cases heq : z = H[0]'hlen_pos
      · exact Or.inl (heq ▸ List.getElem_mem hlen_pos)
      · exact Or.inr (Or.inl ⟨H[0]'hlen_pos, List.getElem_mem hlen_pos, Ne.symm heq, hle0, hzy⟩)
    · push Not at hle0
      -- Find the first `k < H.length` with `z.1 ≤ H[k].1`.
      have hex_ge : ∃ k, ∃ (hk : k < H.length), z.1 ≤ (H[k]'hk).1 :=
        ⟨H.length - 1, by omega, hzx⟩
      classical
      let k := Nat.find hex_ge
      have hk_spec : ∃ (hk : k < H.length), z.1 ≤ (H[k]'hk).1 := Nat.find_spec hex_ge
      obtain ⟨hk_lt, hzk_le⟩ := hk_spec
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        have hzk0 : z.1 ≤ (H[0]'hlen_pos).1 := by
          have : H[k]'hk_lt = H[0]'hlen_pos := by congr 1
          rwa [this] at hzk_le
        linarith
      have hprev_lt : (H[k - 1]'(by omega)).1 < z.1 := by
        by_contra hge
        push Not at hge
        exact Nat.find_min hex_ge (by omega : k - 1 < k) ⟨by omega, hge⟩
      have hkm : k - 1 + 1 = k := by omega
      have hc := hcross (k - 1) (by omega)
      have hget1 : H[k - 1 + 1]'(by omega) = H[k]'hk_lt := by congr 1
      rw [hget1] at hc
      simp only [cross2D_eq_det] at hc
      rcases eq_or_lt_of_le hzk_le with hzeq | hzlt
      · -- `z.1 = H[k].1`: `hc` gives `H[k].2 ≤ z.2`!
        have hstep := (hxy (k - 1) k (by omega) hk_lt).1
        rw [hzeq] at hc
        have hzy_ge : (H[k]'hk_lt).2 ≤ z.2 := by nlinarith
        by_cases heq : z = H[k]'hk_lt
        · exact Or.inl (heq ▸ List.getElem_mem hk_lt)
        · exact Or.inr (Or.inl ⟨H[k]'hk_lt, List.getElem_mem hk_lt, Ne.symm heq, hzk_le, hzy_ge⟩)
      · -- `H[k - 1].1 < z.1 < H[k].1`: `hc` is literally `OnOrAboveSegment H[k - 1] z H[k]`!
        refine Or.inr (Or.inr ⟨H[k - 1]'(by omega), List.getElem_mem _, H[k]'hk_lt,
          List.getElem_mem _, hprev_lt, hzlt, by linarith⟩)
  · have hmem_in : ∀ p ∈ H, ChainEpi H hne p := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      refine ⟨?_, ?_, fun i hi ↦ hH.cross2D_consec_nonneg hi hj⟩
      · rw [hlast_eq]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hxy j (H.length - 1) hlt (by omega)).1
      · rw [hhead_eq]
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (hxy 0 j hpos hj).2
    have hup : ∀ {p q : ℝ × ℝ}, ChainEpi H hne p → q.1 ≤ p.1 → p.2 ≤ q.2 → ChainEpi H hne q := by
      intro p q ⟨hpx, hpy, hpc⟩ hqx hqy
      refine ⟨le_trans hqx hpx, le_trans hpy hqy, fun i hi ↦ ?_⟩
      have h1 := hxy i (i + 1) (by omega) hi
      have h2 := hpc i hi
      simp only [cross2D_eq_det] at h2 ⊢
      nlinarith
    rintro (hzH | ⟨r, hrH, _, hzx, hzy⟩ | ⟨a, haH, b, hbH, hax, hbx, hseg⟩)
    · exact hmem_in z hzH
    · exact hup (hmem_in r hrH) hzx hzy
    · have haE := hmem_in a haH
      have hbE := hmem_in b hbH
      have hab : 0 < b.1 - a.1 := by linarith
      -- `w = (z.1, a.2 + (b.2 - a.2) * (z.1 - a.1) / (b.1 - a.1))` is a convex comb of `a, b`.
      have hzw : (b.2 - a.2) * (z.1 - a.1) ≤ (z.2 - a.2) * (b.1 - a.1) := hseg
      refine ⟨le_trans (le_of_lt hbx) hbE.1, ?_, fun i hi ↦ ?_⟩
      · have hya : (H.head hne).2 ≤ a.2 := haE.2.1
        have hyb : (H.head hne).2 ≤ b.2 := hbE.2.1
        have hmul : (b.1 - a.1) * (H.head hne).2 ≤ (b.1 - a.1) * z.2 := by nlinarith
        exact le_of_mul_le_mul_left hmul hab
      · have hca := haE.2.2 i hi
        have hcb := hbE.2.2 i hi
        have h1 := hxy i (i + 1) (by omega) hi
        simp only [cross2D_eq_det] at hca hcb ⊢
        have hmul : (b.1 - a.1) *
            ((H[i + 1].1 - H[i].1) * (z.2 - H[i].2) -
             (H[i + 1].2 - H[i].2) * (z.1 - H[i].1)) ≥ 0 := by
          have hlin : (b.1 - z.1) *
              ((H[i + 1].1 - H[i].1) * (a.2 - H[i].2) -
               (H[i + 1].2 - H[i].2) * (a.1 - H[i].1)) +
            (z.1 - a.1) *
              ((H[i + 1].1 - H[i].1) * (b.2 - H[i].2) -
               (H[i + 1].2 - H[i].2) * (b.1 - H[i].1)) ≥ 0 := by nlinarith
          have hid : (b.1 - a.1) *
              ((H[i + 1].1 - H[i].1) * (z.2 - H[i].2) -
               (H[i + 1].2 - H[i].2) * (z.1 - H[i].1)) -
            ((b.1 - z.1) *
              ((H[i + 1].1 - H[i].1) * (a.2 - H[i].2) -
               (H[i + 1].2 - H[i].2) * (a.1 - H[i].1)) +
            (z.1 - a.1) *
              ((H[i + 1].1 - H[i].1) * (b.2 - H[i].2) -
               (H[i + 1].2 - H[i].2) * (b.1 - H[i].1))) =
            (H[i + 1].1 - H[i].1) *
              ((z.2 - a.2) * (b.1 - a.1) - (b.2 - a.2) * (z.1 - a.1)) := by ring
          nlinarith
        nlinarith

/-- **Hull composition theorem**: `hull(X₁ ∪ X₂) = hull(H₁ ∪ H₂)` whenever `H₁ = hull(X₁)` and
`H₂ = hull(X₂)`. -/
theorem isLowerRightConvexHull_union_of_hulls {X₁ X₂ H₁ H₂ H : Finset (ℝ × ℝ)}
    (h1 : IsLowerRightConvexHull X₁ H₁) (h2 : IsLowerRightConvexHull X₂ H₂)
    (h12 : IsLowerRightConvexHull (H₁ ∪ H₂) H) :
    IsLowerRightConvexHull (X₁ ∪ X₂) H := by
  classical
  -- Use canonical list `HL := lowerRightHullList (H₁ ∪ H₂)` whose finset is `H`.
  have hH_eq : H = lowerRightHull (H₁ ∪ H₂) :=
    h12.unique (isLowerRightConvexHull_lowerRightHull (H₁ ∪ H₂))
  by_cases hHemp : H = ∅
  · subst hHemp
    have hH12 : H₁ ∪ H₂ = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := (h12.2 p hp).mp (Finset.notMem_empty p)
      rcases this with ⟨r, hr, _⟩ | ⟨a, ha, _⟩ <;> exact Finset.notMem_empty _ (by assumption)
    have hH1 : H₁ = ∅ := Finset.union_eq_empty.mp hH12 |>.1
    have hH2 : H₂ = ∅ := Finset.union_eq_empty.mp hH12 |>.2
    have hX1 : X₁ = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := (h1.2 p hp).mp (hH1 ▸ Finset.notMem_empty p)
      rcases this with ⟨r, hr, _⟩ | ⟨a, ha, _⟩
      · exact Finset.notMem_empty r (hH1 ▸ hr)
      · exact Finset.notMem_empty a (hH1 ▸ ha)
    have hX2 : X₂ = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := (h2.2 p hp).mp (hH2 ▸ Finset.notMem_empty p)
      rcases this with ⟨r, hr, _⟩ | ⟨a, ha, _⟩
      · exact Finset.notMem_empty r (hH2 ▸ hr)
      · exact Finset.notMem_empty a (hH2 ▸ ha)
    subst hX1; subst hX2
    exact ⟨Finset.empty_subset _, fun _ h ↦ by cases h⟩
  · let HL := lowerRightHullList (H₁ ∪ H₂)
    have hchain : IsLowerRightChain HL := isLowerRightChain_lowerRightHullList (H₁ ∪ H₂)
    have hHL_mem : ∀ z, z ∈ HL ↔ z ∈ H := fun z ↦ by
      rw [hH_eq]; exact (mem_lowerRightHull_iff (H₁ ∪ H₂) z).symm
    have hHL_ne : HL ≠ [] := by
      intro hemp
      apply hHemp
      ext z
      simp [← hHL_mem, hemp]
    have hH12_epi : ∀ z ∈ H₁ ∪ H₂, ChainEpi HL hHL_ne z := by
      intro z hz
      rw [mem_chainEpi_iff hchain hHL_ne]
      by_cases hzH : z ∈ H
      · exact Or.inl ((hHL_mem z).mpr hzH)
      · rcases (h12.2 z hz).mp hzH with ⟨r, hr, hd⟩ | ⟨a, ha, b, hb, hs⟩
        · exact Or.inr (Or.inl ⟨r, (hHL_mem r).mpr hr, hd⟩)
        · exact Or.inr (Or.inr ⟨a, (hHL_mem a).mpr ha, b, (hHL_mem b).mpr hb, hs⟩)
    -- `ChainEpi HL` is upward-left closed and segment-closed, so every `z ∈ X₁ ∪ X₂` is in it!
    have hxy : ∀ i j (hij : i < j) (hj : j < HL.length),
        (HL[i]'(lt_trans hij hj)).1 < HL[j].1 ∧ (HL[i]'(lt_trans hij hj)).2 < HL[j].2 :=
      fun i j hij hj ↦ List.pairwise_iff_getElem.mp hchain.1 i j (lt_trans hij hj) hj hij
    have hlift : ∀ {X Hi : Finset (ℝ × ℝ)}, IsLowerRightConvexHull X Hi → Hi ⊆ H₁ ∪ H₂ →
        ∀ z ∈ X, ChainEpi HL hHL_ne z := by
      intro X Hi hXHi hsub z hz
      by_cases hzHi : z ∈ Hi
      · exact hH12_epi z (hsub hzHi)
      · rcases (hXHi.2 z hz).mp hzHi with ⟨r, hr, _, hzx, hzy⟩ | ⟨a, ha, b, hb, hax, hbx, hseg⟩
        · obtain ⟨hrx, hry, hrc⟩ := hH12_epi r (hsub hr)
          refine ⟨le_trans hzx hrx, le_trans hry hzy, fun i hi ↦ ?_⟩
          have h1' := hxy i (i + 1) (by omega) hi
          have h2' := hrc i hi
          simp only [cross2D_eq_det] at h2' ⊢
          nlinarith
        · obtain ⟨haxE, hayE, hac⟩ := hH12_epi a (hsub ha)
          obtain ⟨hbxE, hbyE, hbc⟩ := hH12_epi b (hsub hb)
          have hab : 0 < b.1 - a.1 := by linarith
          refine ⟨le_trans (le_of_lt hbx) hbxE, ?_, fun i hi ↦ ?_⟩
          · have hmul : (b.1 - a.1) * (HL.head hHL_ne).2 ≤ (b.1 - a.1) * z.2 := by nlinarith
            exact le_of_mul_le_mul_left hmul hab
          · have hca := hac i hi
            have hcb := hbc i hi
            have h1' := hxy i (i + 1) (by omega) hi
            simp only [cross2D_eq_det] at hca hcb ⊢
            have hlin : (b.1 - z.1) *
                ((HL[i + 1].1 - HL[i].1) * (a.2 - HL[i].2) -
                 (HL[i + 1].2 - HL[i].2) * (a.1 - HL[i].1)) +
              (z.1 - a.1) *
                ((HL[i + 1].1 - HL[i].1) * (b.2 - HL[i].2) -
                 (HL[i + 1].2 - HL[i].2) * (b.1 - HL[i].1)) ≥ 0 := by nlinarith
            have hid : (b.1 - a.1) *
                ((HL[i + 1].1 - HL[i].1) * (z.2 - HL[i].2) -
                 (HL[i + 1].2 - HL[i].2) * (z.1 - HL[i].1)) -
              ((b.1 - z.1) *
                ((HL[i + 1].1 - HL[i].1) * (a.2 - HL[i].2) -
                 (HL[i + 1].2 - HL[i].2) * (a.1 - HL[i].1)) +
              (z.1 - a.1) *
                ((HL[i + 1].1 - HL[i].1) * (b.2 - HL[i].2) -
                 (HL[i + 1].2 - HL[i].2) * (b.1 - HL[i].1))) =
              (HL[i + 1].1 - HL[i].1) *
                ((z.2 - a.2) * (b.1 - a.1) - (b.2 - a.2) * (z.1 - a.1)) := by ring
            nlinarith
    refine ⟨h12.1.trans (Finset.union_subset_union h1.1 h2.1), fun q hq ↦ ?_⟩
    constructor
    · intro hqnot
      have hqE : ChainEpi HL hHL_ne q := by
        rcases Finset.mem_union.mp hq with hq1 | hq2
        · exact hlift h1 Finset.subset_union_left q hq1
        · exact hlift h2 Finset.subset_union_right q hq2
      rw [mem_chainEpi_iff hchain hHL_ne] at hqE
      rcases hqE with hmem | ⟨r, hr, hd⟩ | ⟨a, ha, b, hb, hs⟩
      · exact absurd ((hHL_mem q).mp hmem) hqnot
      · exact Or.inl ⟨r, (hHL_mem r).mp hr, hd⟩
      · exact Or.inr ⟨a, (hHL_mem a).mp ha, b, (hHL_mem b).mp hb, hs⟩
    · intro hcov hqH
      exact (h12.2 q (h12.1 hqH)).mpr hcov hqH

/-- Finite set of real planar coordinates represented by a list of `HullPoint`s. -/
@[expose] noncomputable def hullCoordSet {ι : Type*} (pts : List (HullPoint ι)) :
    Finset (ℝ × ℝ) :=
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  (pts.map HullPoint.toProd).toFinset

/-- Membership characterization for `hullCoordSet`. -/
theorem mem_hullCoordSet {ι : Type*} {pts : List (HullPoint ι)} {z : ℝ × ℝ} :
    z ∈ hullCoordSet pts ↔ ∃ p ∈ pts, p.toProd = z := by
  unfold hullCoordSet
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  simp only [List.mem_toFinset, List.mem_map]

/-- `hullCoordSet` distributes over list append as finset union. -/
theorem hullCoordSet_append {ι : Type*} (pts₁ pts₂ : List (HullPoint ι)) :
    hullCoordSet (pts₁ ++ pts₂) = hullCoordSet pts₁ ∪ hullCoordSet pts₂ := by
  ext z
  simp only [Finset.mem_union, mem_hullCoordSet, List.mem_append]
  constructor
  · rintro ⟨p, h1 | h2, rfl⟩
    · exact Or.inl ⟨p, h1, rfl⟩
    · exact Or.inr ⟨p, h2, rfl⟩
  · rintro (⟨p, h1, rfl⟩ | ⟨p, h2, rfl⟩)
    · exact ⟨p, Or.inl h1, rfl⟩
    · exact ⟨p, Or.inr h2, rfl⟩

/-- `H` is a valid hull BST representing the exact lower-right convex hull of `pts`, with all
hull vertices drawn from `pts`. -/
@[expose] def IsHullOf {ι : Type*} (pts : List (HullPoint ι)) (H : HullBST ι) : Prop :=
  H.IsHullTree ∧
  (∀ p ∈ H.toList, p ∈ pts) ∧
  IsLowerRightConvexHull (hullCoordSet pts) (hullCoordSet H.toList)

/-- Singleton hull invariant. -/
theorem isHullOf_singleton {ι : Type*} (p : HullPoint ι) :
    IsHullOf [p] (HullBST.singleton p) := by
  refine ⟨HullBST.isHullTree_singleton p, fun q hq ↦ by simpa using hq, Finset.Subset.rfl, ?_⟩
  intro q hq
  rw [mem_hullCoordSet] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  simp only [List.mem_singleton] at hr
  subst hr
  have hmem : r.toProd ∈ hullCoordSet (HullBST.singleton r).toList :=
    mem_hullCoordSet.mpr ⟨r, by simp, rfl⟩
  constructor
  · intro hnot; exact absurd hmem hnot
  · rintro (⟨s, hs, hne, _, _⟩ | ⟨a, ha, b, hb, hax, hbx, _⟩)
    · obtain ⟨s', hs', rfl⟩ := mem_hullCoordSet.mp hs
      simp only [HullBST.toList_singleton, List.mem_singleton] at hs'
      exact absurd (congrArg HullPoint.toProd hs') hne
    · obtain ⟨a', ha', rfl⟩ := mem_hullCoordSet.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_hullCoordSet.mp hb
      simp only [HullBST.toList_singleton, List.mem_singleton] at ha' hb'
      subst ha'; subst hb'; linarith

/-! ### Lower-Right Bridge Characterization and Existence -/

section Bridge

variable {ι : Type*}

/-- `(pStar, qStar) ∈ L × R` is the lower-right common tangent (bridge) between two strictly
`x`-separated lower-right chains `L` and `R`. -/
@[expose] def IsBridge (L R : List (HullPoint ι)) (pStar qStar : HullPoint ι) : Prop :=
  pStar ∈ L ∧ qStar ∈ R ∧ pStar.y < qStar.y ∧
  (∀ a ∈ L, a.x < pStar.x → 0 < cross2D pStar.toProd qStar.toProd a.toProd) ∧
  (∀ a ∈ L, pStar.x < a.x → 0 ≤ cross2D pStar.toProd qStar.toProd a.toProd) ∧
  (∀ b ∈ R, b.x < qStar.x → 0 ≤ cross2D pStar.toProd qStar.toProd b.toProd) ∧
  (∀ b ∈ R, qStar.x < b.x → 0 < cross2D pStar.toProd qStar.toProd b.toProd)

/-- Every point of `L ∪ R` lies on or above the bridge line `p* → q*`. -/
theorem IsBridge.cross2D_nonneg_left {L R : List (HullPoint ι)} {pStar qStar : HullPoint ι}
    (hb : IsBridge L R pStar qStar) (hordL : L.Pairwise (fun a b ↦ a.x < b.x))
    {a : HullPoint ι} (ha : a ∈ L) :
    0 ≤ cross2D pStar.toProd qStar.toProd a.toProd := by
  rcases lt_trichotomy a.x pStar.x with hlt | heq | hgt
  · exact le_of_lt (hb.2.2.2.1 a ha hlt)
  · have ha_eq : a = pStar := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb.1
      rcases lt_trichotomy i j with hij | rfl | hji
      · linarith [List.pairwise_iff_getElem.mp hordL i j hi hj hij]
      · rfl
      · linarith [List.pairwise_iff_getElem.mp hordL j i hj hi hji]
    rw [ha_eq]; simp only [cross2D_eq_det]; ring_nf; exact le_rfl
  · exact hb.2.2.2.2.1 a ha hgt

theorem IsBridge.cross2D_nonneg_right {L R : List (HullPoint ι)} {pStar qStar : HullPoint ι}
    (hb : IsBridge L R pStar qStar) (hordR : R.Pairwise (fun a b ↦ a.x < b.x))
    {b : HullPoint ι} (hb_mem : b ∈ R) :
    0 ≤ cross2D pStar.toProd qStar.toProd b.toProd := by
  rcases lt_trichotomy b.x qStar.x with hlt | heq | hgt
  · exact hb.2.2.2.2.2.1 b hb_mem hlt
  · have hb_eq : b = qStar := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb_mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb.2.1
      rcases lt_trichotomy i j with hij | rfl | hji
      · linarith [List.pairwise_iff_getElem.mp hordR i j hi hj hij]
      · rfl
      · linarith [List.pairwise_iff_getElem.mp hordR j i hj hi hji]
    rw [hb_eq]; simp only [cross2D_eq_det]; ring_nf; exact le_rfl
  · exact le_of_lt (hb.2.2.2.2.2.2 b hb_mem hgt)

/-- Helper: strict coordinate monotonicity on `IsLowerRightChain (L.map HullPoint.toProd)`. -/
private lemma chain_getElem_lt {L : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd)) {i j : ℕ}
    (hj : j < L.length) (hij : i < j) :
    (L[i]'(lt_trans hij hj)).x < L[j].x ∧ (L[i]'(lt_trans hij hj)).y < L[j].y := by
  have h := List.pairwise_iff_getElem.mp hL.1 i j
    (by simpa using lt_trans hij hj) (by simpa using hj) hij
  simp only [List.getElem_map, HullPoint.toProd_fst, HullPoint.toProd_snd] at h
  exact ⟨Rat.cast_lt.mp h.1, Rat.cast_lt.mp h.2⟩

/-- Existence of a bridge whenever `L` and `R` are nonempty strictly `x`-separated lower-right
chains with `L.head.y < R.head.y`. -/
theorem exists_isBridge {L R : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    (hR : IsLowerRightChain (R.map HullPoint.toProd))
    (hLne : L ≠ []) (hRne : R ≠ [])
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a.x < b.x)
    (hymin : (L.head hLne).y < (R.head hRne).y) :
    ∃ pStar qStar, IsBridge L R pStar qStar := by
  classical
  let X := hullCoordSet (L ++ R)
  let H := lowerRightHullList X
  have hHchain : IsLowerRightChain H := isLowerRightChain_lowerRightHullList X
  have hHspec := isLowerRightConvexHull_lowerRightHull X
  have hLmin_mem : (L.head hLne).toProd ∈ H := by
    rw [← mem_lowerRightHull_iff X]
    by_contra hnot
    have hXmem : (L.head hLne).toProd ∈ X :=
      mem_hullCoordSet.mpr ⟨L.head hLne, List.mem_append_left _ (List.head_mem hLne), rfl⟩
    have hLmin_le_y : ∀ z ∈ X, (L.head hLne).toProd.2 ≤ z.2 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hz
      rcases List.mem_append.mp hu with huL | huR
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huL
        rw [List.head_eq_getElem_zero]
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (Rat.cast_lt.mpr (chain_getElem_lt hL hi hpos).2)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huR
        have hR0 : (R.head hRne).toProd.2 ≤ R[j].toProd.2 := by
          rw [List.head_eq_getElem_zero]
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · exact le_rfl
          · exact le_of_lt (Rat.cast_lt.mpr (chain_getElem_lt hR hj hpos).2)
        have hyminR : (L.head hLne).toProd.2 < (R.head hRne).toProd.2 := Rat.cast_lt.mpr hymin
        linarith
    have hLmin_le_x : ∀ a ∈ L, (L.head hLne).toProd.1 ≤ a.toProd.1 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.head_eq_getElem_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (Rat.cast_lt.mpr (chain_getElem_lt hL hi hpos).1)
    have hmin_x : ∀ z ∈ X, (L.head hLne).toProd.1 ≤ z.1 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hz
      rcases List.mem_append.mp hu with huL | huR
      · exact hLmin_le_x u huL
      · exact le_of_lt (Rat.cast_lt.mpr (hsep _ (List.head_mem hLne) u huR))
    rcases (hHspec.2 _ hXmem).mp hnot with ⟨r, hr, hne, hrx, hry⟩ | ⟨a, ha, _, _, hax, _, _⟩
    · have hrX := hHspec.1 hr
      have hry_eq : r.2 = (L.head hLne).toProd.2 := le_antisymm hry (hLmin_le_y r hrX)
      -- Any `r ∈ X` with `r.2 = L.head.2` must be in `L` and equal `L.head`!
      obtain ⟨u, hu, hu_eq⟩ := mem_hullCoordSet.mp hrX
      rcases List.mem_append.mp hu with huL | huR
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huL
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · apply hne; rw [← hu_eq, List.head_eq_getElem_zero]
        · have hlt : (L[0]'(List.length_pos_of_ne_nil hLne)).toProd.2 < L[i].toProd.2 :=
            Rat.cast_lt.mpr (chain_getElem_lt hL hi hpos).2
          rw [List.head_eq_getElem_zero] at hry_eq
          have : r.2 = L[i].toProd.2 := by rw [← hu_eq]
          linarith
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huR
        have hR0 : (R.head hRne).toProd.2 ≤ R[j].toProd.2 := by
          rw [List.head_eq_getElem_zero]
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · exact le_rfl
          · exact le_of_lt (Rat.cast_lt.mpr (chain_getElem_lt hR hj hpos).2)
        have hyminR : (L.head hLne).toProd.2 < (R.head hRne).toProd.2 := Rat.cast_lt.mpr hymin
        have : r.2 = R[j].toProd.2 := by rw [← hu_eq]
        linarith
    · linarith [hmin_x a (hHspec.1 ha)]
  have hRmax_mem : (R.getLast hRne).toProd ∈ H := by
    rw [← mem_lowerRightHull_iff X]
    by_contra hnot
    have hXmem : (R.getLast hRne).toProd ∈ X :=
      mem_hullCoordSet.mpr ⟨R.getLast hRne, List.mem_append_right _ (List.getLast_mem hRne), rfl⟩
    have hmax_x : ∀ z ∈ X, z.1 ≤ (R.getLast hRne).toProd.1 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hz
      rcases List.mem_append.mp hu with huL | huR
      · exact le_of_lt (Rat.cast_lt.mpr (hsep u huL _ (List.getLast_mem hRne)))
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huR
        rw [List.getLast_eq_getElem]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (Rat.cast_lt.mpr (chain_getElem_lt hR
            (Nat.sub_lt (List.length_pos_of_ne_nil hRne) Nat.one_pos) hlt).1)
    rcases (hHspec.2 _ hXmem).mp hnot with ⟨r, hr, hne, hrx, _⟩ | ⟨_, _, b, hb, _, hbx, _⟩
    · have hrX := hHspec.1 hr
      have hrx_eq : r.1 = (R.getLast hRne).toProd.1 := le_antisymm (hmax_x r hrX) hrx
      obtain ⟨u, hu, hu_eq⟩ := mem_hullCoordSet.mp hrX
      rcases List.mem_append.mp hu with huL | huR
      · have hlt : u.toProd.1 < (R.getLast hRne).toProd.1 :=
          Rat.cast_lt.mpr (hsep u huL _ (List.getLast_mem hRne))
        have : r.1 = u.toProd.1 := by rw [← hu_eq]
        linarith
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huR
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
        · apply hne; rw [← hu_eq, List.getLast_eq_getElem]
        · have hRlast : R.length - 1 < R.length :=
            Nat.sub_lt (List.length_pos_of_ne_nil hRne) Nat.one_pos
          have hlt' : R[j].toProd.1 < (R[R.length - 1]'hRlast).toProd.1 :=
            Rat.cast_lt.mpr (chain_getElem_lt hR hRlast hlt).1
          rw [List.getLast_eq_getElem] at hrx_eq
          have : r.1 = R[j].toProd.1 := by rw [← hu_eq]
          linarith
    · linarith [hmax_x b (hHspec.1 hb)]
  -- Find the first index `k` in `H` whose point comes from `R`!
  have hLmax_lt_Rmin : ((L.getLast hLne).x : ℝ) < ((R.head hRne).x : ℝ) :=
    Rat.cast_lt.mpr (hsep _ (List.getLast_mem hLne) _ (List.head_mem hRne))
  have hexR : ∃ k, ∃ (hk : k < H.length), ((R.head hRne).x : ℝ) ≤ (H[k]'hk).1 := by
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hRmax_mem
    refine ⟨j, hj, ?_⟩
    rw [hget]
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
    rcases Nat.eq_zero_or_pos (R.length - 1) with h0 | hpos
    · simp [h0]
    · exact le_of_lt (Rat.cast_lt.mpr (chain_getElem_lt hR
        (Nat.sub_lt (List.length_pos_of_ne_nil hRne) Nat.one_pos) hpos).1)
  let k := Nat.find hexR
  obtain ⟨hk_lt, hk_ge⟩ := Nat.find_spec hexR
  have hk_pos : 0 < k := by
    obtain ⟨j0, hj0, hget0⟩ := List.getElem_of_mem hLmin_mem
    by_contra hk0
    have hk0' : k = 0 := by omega
    have h0_lt : 0 < H.length := by omega
    have h0_ge : ((R.head hRne).x : ℝ) ≤ (H[0]'h0_lt).1 := by
      have : H[k]'hk_lt = H[0]'h0_lt := by congr 1
      rwa [this] at hk_ge
    have h0_le : (H[0]'h0_lt).1 ≤ (H[j0]'hj0).1 := by
      rcases Nat.eq_zero_or_pos j0 with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hHchain.1 0 j0 h0_lt hj0 hpos).1
    rw [hget0] at h0_le
    have hLmin_lt : (L.head hLne).toProd.1 < ((R.head hRne).x : ℝ) :=
      Rat.cast_lt.mpr (hsep _ (List.head_mem hLne) _ (List.head_mem hRne))
    linarith
  -- Let `p*` come from `H[k - 1]` (must be in `L`) and `q*` come from `H[k]` (must be in `R`)!
  have hp_inX : H[k - 1]'(by omega) ∈ X :=
    hHspec.1 ((mem_lowerRightHull_iff X _).mpr (List.getElem_mem _))
  have hq_inX : H[k]'hk_lt ∈ X :=
    hHspec.1 ((mem_lowerRightHull_iff X _).mpr (List.getElem_mem _))
  obtain ⟨pStar, hp_mem, hp_eq⟩ := mem_hullCoordSet.mp hp_inX
  obtain ⟨qStar, hq_mem, hq_eq⟩ := mem_hullCoordSet.mp hq_inX
  have hpL : pStar ∈ L := by
    rcases List.mem_append.mp hp_mem with h | hR'
    · exact h
    · exfalso
      have hge : ((R.head hRne).x : ℝ) ≤ (H[k - 1]'(by omega)).1 := by
        rw [← hp_eq]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR'
        rw [List.head_eq_getElem_zero]
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (Rat.cast_lt.mpr (chain_getElem_lt hR hj hpos).1)
      exact Nat.find_min hexR (by omega : k - 1 < k) ⟨by omega, hge⟩
  have hqR : qStar ∈ R := by
    rcases List.mem_append.mp hq_mem with hL' | h
    · exfalso
      have hlt : qStar.toProd.1 < ((R.head hRne).x : ℝ) :=
        Rat.cast_lt.mpr (hsep qStar hL' _ (List.head_mem hRne))
      rw [hq_eq] at hlt
      linarith
    · exact h
  have hkm : k - 1 + 1 = k := by omega
  have hpq_xy := List.pairwise_iff_getElem.mp hHchain.1 (k - 1) k (by omega) hk_lt (by omega)
  have hpy_lt : pStar.y < qStar.y := by
    have : (pStar.y : ℝ) < (qStar.y : ℝ) := by
      change pStar.toProd.2 < qStar.toProd.2
      rw [hp_eq, hq_eq]; exact hpq_xy.2
    exact Rat.cast_lt.mp this
  have hHne : H ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hall_cross : ∀ z ∈ X, 0 ≤ cross2D pStar.toProd qStar.toProd z := by
    intro z hz
    have hzE : ChainEpi H hHne z := by
      rw [mem_chainEpi_iff hHchain hHne]
      by_cases hzH : z ∈ lowerRightHull X
      · exact Or.inl ((mem_lowerRightHull_iff X z).mp hzH)
      · rcases (hHspec.2 z hz).mp hzH with ⟨r, hr, hd⟩ | ⟨a, ha, b, hb, hs⟩
        · exact Or.inr (Or.inl ⟨r, (mem_lowerRightHull_iff X r).mp hr, hd⟩)
        · exact Or.inr (Or.inr ⟨a, (mem_lowerRightHull_iff X a).mp ha,
            b, (mem_lowerRightHull_iff X b).mp hb, hs⟩)
    have hc := hzE.2.2 (k - 1) (by omega)
    have hget1 : H[k - 1 + 1]'(by omega) = H[k]'hk_lt := by congr 1
    rw [hget1, ← hp_eq, ← hq_eq] at hc
    exact hc
  refine ⟨pStar, qStar, hpL, hqR, hpy_lt, ?_, ?_, ?_, ?_⟩
  · -- `a ∈ L, a.x < pStar.x → 0 < cross2D p* q* a`
    intro a haL hax
    have hc_ge := hall_cross a.toProd (mem_hullCoordSet.mpr ⟨a, List.mem_append_left _ haL, rfl⟩)
    rcases lt_or_eq_of_le hc_ge with hpos | heq0
    · exact hpos
    · exfalso
      -- If `cross2D p* q* a = 0` with `a.x < p*.x < q*.x`, then `p*` is `OnOrAboveSegment a p* q*`,
      -- wait: `a` may not be in `H`, so `a ∈ ChainEpi H` has `0 ≤ cross2D H[k-1] H[k] a`, and `a`
      -- is covered by `H`! Actually: since `a ∈ L`, `a ∈ ChainEpi H`, AND `p* ∈ H`; if `p*` were
      -- collinear with `a` and `q*`, then `a` lies strictly left of `p*` on line `p* q*`, so for
      -- every `j < k - 1`, `H[j]` is strictly above `p* q*` (Wait: `H[0]` is at `x ≤ a.x`!).
      have hH_le : ∀ z ∈ H, z.1 < pStar.toProd.1 → 0 < cross2D pStar.toProd qStar.toProd z := by
        intro z hz hzx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        have hjk : j < k - 1 := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · rw [← hp_eq] at hzx; exact lt_irrefl _ hzx
          · have := (List.pairwise_iff_getElem.mp hHchain.1 (k - 1) j (by omega) hj hlt).1
            rw [← hp_eq] at this; linarith
        have hc := hHchain.cross2D_consec_pos (i := k - 1) (j := j) (by omega) hj
          (by omega) (by omega)
        have hget1 : H[k - 1 + 1]'(by omega) = H[k]'hk_lt := by congr 1
        rw [hget1, ← hp_eq, ← hq_eq] at hc
        exact hc
      have ha_inX : a.toProd ∈ X := mem_hullCoordSet.mpr ⟨a, List.mem_append_left _ haL, rfl⟩
      have ha_lt_p : a.toProd.1 < pStar.toProd.1 := Rat.cast_lt.mpr hax
      by_cases haH : a.toProd ∈ lowerRightHull X
      · have := hH_le a.toProd ((mem_lowerRightHull_iff X _).mp haH) ha_lt_p
        linarith
      · rcases (hHspec.2 _ ha_inX).mp haH with
            ⟨r, hr, hne, hrx, hry⟩ | ⟨u, hu, v, hv, hux, hvx, hseg⟩
        · have hrH := (mem_lowerRightHull_iff X r).mp hr
          have hcr := hall_cross r (hHspec.1 hr)
          have hpqx : 0 < qStar.toProd.1 - pStar.toProd.1 :=
            sub_pos.mpr (Rat.cast_lt.mpr (hsep pStar hpL qStar hqR))
          have hpqy : 0 < qStar.toProd.2 - pStar.toProd.2 :=
            sub_pos.mpr (Rat.cast_lt.mpr hpy_lt)
          simp only [cross2D_eq_det] at hcr heq0
          -- `r.1 ≥ a.1`, `r.2 ≤ a.2`, `r ≠ a` implies `cross2D p* q* r < cross2D p* q* a = 0`.
          have hstrict : (qStar.toProd.1 - pStar.toProd.1) * (r.2 - pStar.toProd.2) -
              (qStar.toProd.2 - pStar.toProd.2) * (r.1 - pStar.toProd.1) < 0 := by
            rcases eq_or_lt_of_le hrx with hxeq | hxlt
            · have hylt : r.2 < a.toProd.2 := lt_of_le_of_ne hry fun hyeq ↦
                hne (Prod.ext hxeq.symm hyeq)
              nlinarith
            · nlinarith
          linarith
        · have huH := (mem_lowerRightHull_iff X u).mp hu
          have hvH := (mem_lowerRightHull_iff X v).mp hv
          have hcu : 0 < cross2D pStar.toProd qStar.toProd u :=
            hH_le u huH (lt_trans hux ha_lt_p)
          have hcv : 0 ≤ cross2D pStar.toProd qStar.toProd v := hall_cross v (hHspec.1 hv)
          have hpqx : 0 < qStar.toProd.1 - pStar.toProd.1 :=
            sub_pos.mpr (Rat.cast_lt.mpr (hsep pStar hpL qStar hqR))
          have huv : 0 < v.1 - u.1 := by linarith
          simp only [cross2D_eq_det] at hcu hcv heq0
          have hid : (v.1 - u.1) *
              ((qStar.toProd.1 - pStar.toProd.1) * (a.toProd.2 - pStar.toProd.2) -
               (qStar.toProd.2 - pStar.toProd.2) * (a.toProd.1 - pStar.toProd.1)) -
            ((v.1 - a.toProd.1) *
              ((qStar.toProd.1 - pStar.toProd.1) * (u.2 - pStar.toProd.2) -
               (qStar.toProd.2 - pStar.toProd.2) * (u.1 - pStar.toProd.1)) +
             (a.toProd.1 - u.1) *
              ((qStar.toProd.1 - pStar.toProd.1) * (v.2 - pStar.toProd.2) -
               (qStar.toProd.2 - pStar.toProd.2) * (v.1 - pStar.toProd.1))) =
            (qStar.toProd.1 - pStar.toProd.1) *
              ((a.toProd.2 - u.2) * (v.1 - u.1) - (v.2 - u.2) * (a.toProd.1 - u.1)) := by ring
          nlinarith
  · -- `a ∈ L, pStar.x < a.x → 0 ≤ cross2D p* q* a`
    intro a haL _
    exact hall_cross a.toProd (mem_hullCoordSet.mpr ⟨a, List.mem_append_left _ haL, rfl⟩)
  · -- `b ∈ R, b.x < qStar.x → 0 ≤ cross2D p* q* b`
    intro b hbR _
    exact hall_cross b.toProd (mem_hullCoordSet.mpr ⟨b, List.mem_append_right _ hbR, rfl⟩)
  · -- `b ∈ R, qStar.x < b.x → 0 < cross2D p* q* b`
    intro b hbR hbx
    have hc_ge := hall_cross b.toProd (mem_hullCoordSet.mpr ⟨b, List.mem_append_right _ hbR, rfl⟩)
    rcases lt_or_eq_of_le hc_ge with hpos | heq0
    · exact hpos
    · exfalso
      have hH_gt : ∀ z ∈ H, qStar.toProd.1 < z.1 → 0 < cross2D pStar.toProd qStar.toProd z := by
        intro z hz hzx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        have hjk : k < j := by
          by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [← hq_eq] at hzx; exact lt_irrefl _ hzx
          · have := (List.pairwise_iff_getElem.mp hHchain.1 j k hj hk_lt hlt).1
            rw [← hq_eq] at this; linarith
        have hc := hHchain.cross2D_consec_pos (i := k - 1) (j := j) (by omega) hj
          (by omega) (by omega)
        have hget1 : H[k - 1 + 1]'(by omega) = H[k]'hk_lt := by congr 1
        rw [hget1, ← hp_eq, ← hq_eq] at hc
        exact hc
      have hb_inX : b.toProd ∈ X := mem_hullCoordSet.mpr ⟨b, List.mem_append_right _ hbR, rfl⟩
      have hb_gt_q : qStar.toProd.1 < b.toProd.1 := Rat.cast_lt.mpr hbx
      by_cases hbH : b.toProd ∈ lowerRightHull X
      · have := hH_gt b.toProd ((mem_lowerRightHull_iff X _).mp hbH) hb_gt_q
        linarith
      · rcases (hHspec.2 _ hb_inX).mp hbH with
            ⟨r, hr, hne, hrx, hry⟩ | ⟨u, hu, v, hv, hux, hvx, hseg⟩
        · have hcr := hall_cross r (hHspec.1 hr)
          have hpqx : 0 < qStar.toProd.1 - pStar.toProd.1 :=
            sub_pos.mpr (Rat.cast_lt.mpr (hsep pStar hpL qStar hqR))
          have hpqy : 0 < qStar.toProd.2 - pStar.toProd.2 :=
            sub_pos.mpr (Rat.cast_lt.mpr hpy_lt)
          simp only [cross2D_eq_det] at hcr heq0
          have hstrict : (qStar.toProd.1 - pStar.toProd.1) * (r.2 - pStar.toProd.2) -
              (qStar.toProd.2 - pStar.toProd.2) * (r.1 - pStar.toProd.1) < 0 := by
            rcases eq_or_lt_of_le hrx with hxeq | hxlt
            · have hylt : r.2 < b.toProd.2 := lt_of_le_of_ne hry fun hyeq ↦
                hne (Prod.ext hxeq.symm hyeq)
              nlinarith
            · nlinarith
          linarith
        · have huH := (mem_lowerRightHull_iff X u).mp hu
          have hvH := (mem_lowerRightHull_iff X v).mp hv
          have hcu : 0 ≤ cross2D pStar.toProd qStar.toProd u := hall_cross u (hHspec.1 hu)
          have hcv : 0 < cross2D pStar.toProd qStar.toProd v :=
            hH_gt v hvH (lt_trans hb_gt_q hvx)
          have hpqx : 0 < qStar.toProd.1 - pStar.toProd.1 :=
            sub_pos.mpr (Rat.cast_lt.mpr (hsep pStar hpL qStar hqR))
          have huv : 0 < v.1 - u.1 := by linarith
          simp only [cross2D_eq_det] at hcu hcv heq0
          have hid : (v.1 - u.1) *
              ((qStar.toProd.1 - pStar.toProd.1) * (b.toProd.2 - pStar.toProd.2) -
               (qStar.toProd.2 - pStar.toProd.2) * (b.toProd.1 - pStar.toProd.1)) -
            ((v.1 - b.toProd.1) *
              ((qStar.toProd.1 - pStar.toProd.1) * (u.2 - pStar.toProd.2) -
               (qStar.toProd.2 - pStar.toProd.2) * (u.1 - pStar.toProd.1)) +
             (b.toProd.1 - u.1) *
              ((qStar.toProd.1 - pStar.toProd.1) * (v.2 - pStar.toProd.2) -
               (qStar.toProd.2 - pStar.toProd.2) * (v.1 - pStar.toProd.1))) =
            (qStar.toProd.1 - pStar.toProd.1) *
              ((b.toProd.2 - u.2) * (v.1 - u.1) - (v.2 - u.2) * (b.toProd.1 - u.1)) := by ring
          nlinarith


/-! ### Geometric Elimination Lemmas for the 6 Cases of `findBridgeAux` -/

/-- Exact 1-line affine-sandwich polynomial identity for `p*` between `p` and `q`. -/
theorem affine_sandwich_left (p q pStar qStar : ℝ × ℝ) :
    (qStar.1 - pStar.1) * cross2D p q pStar +
    (q.1 - pStar.1) * cross2D pStar qStar p +
    (pStar.1 - p.1) * cross2D pStar qStar q = 0 := by
  simp only [cross2D_eq_det]; ring

/-- Exact 1-line affine-sandwich polynomial identity for `q*` between `p` and `q`. -/
theorem affine_sandwich_right (p q pStar qStar : ℝ × ℝ) :
    (qStar.1 - pStar.1) * cross2D p q qStar +
    (q.1 - qStar.1) * cross2D pStar qStar p +
    (qStar.1 - p.1) * cross2D pStar qStar q = 0 := by
  simp only [cross2D_eq_det]; ring

/-- Exact 4-point identity at `p = p*`. -/
theorem four_point_at_p (p q qStar a : ℝ × ℝ) :
    (p.1 - a.1) * cross2D p qStar q =
    (qStar.1 - p.1) * cross2D p q a - (q.1 - p.1) * cross2D p qStar a := by
  simp only [cross2D_eq_det]; ring

/-- Exact 4-point identity at `q = q*`. -/
theorem four_point_at_q (p pStar q b : ℝ × ℝ) :
    (b.1 - q.1) * cross2D pStar q p =
    (q.1 - pStar.1) * cross2D p q b - (q.1 - p.1) * cross2D pStar q b := by
  simp only [cross2D_eq_det]; ring

/-- Helper: strict slope ordering on `L` from `IsLowerRightChain`. -/
theorem chain_cross_of_lt {L : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    {a b c : HullPoint ι} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : a.x < b.x) (hbc : b.x < c.x) :
    0 < cross2D a.toProd b.toProd c.toProd := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
  have hxy : ∀ i j (hij : i < j) (hj : j < L.length), L[i].x < L[j].x := fun i j hij hj ↦ by
    have h := (List.pairwise_iff_getElem.mp hL.1 i j (by simpa using lt_trans hij hj)
      (by simpa using hj) hij).1
    simp only [List.getElem_map] at h
    exact Rat.cast_lt.mp h
  have hiab : ia < ib := by
    rcases lt_trichotomy ia ib with h | rfl | h
    · exact h
    · exact absurd rfl (ne_of_lt hab)
    · linarith [hxy ib ia h hia]
  have hibc : ib < ic := by
    rcases lt_trichotomy ib ic with h | rfl | h
    · exact h
    · exact absurd rfl (ne_of_lt hbc)
    · linarith [hxy ic ib h hib]
  have hc' := hL.cross2D_pos hiab hibc (by simpa using hic)
  simpa using hc'

/-- Helper: on a lower-right chain, `a.x < b.x` implies `a.y < b.y`. -/
theorem chain_y_lt_of_x_lt {L : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    {a b : HullPoint ι} (ha : a ∈ L) (hb : b ∈ L) (hab : a.x < b.x) :
    a.y < b.y := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have hxy : ∀ i j (hij : i < j) (hj : j < L.length), L[i].x < L[j].x ∧ L[i].y < L[j].y :=
    fun i j hij hj ↦ by
      have h := List.pairwise_iff_getElem.mp hL.1 i j (by simpa using lt_trans hij hj)
        (by simpa using hj) hij
      simp only [List.getElem_map] at h
      exact ⟨Rat.cast_lt.mp h.1, Rat.cast_lt.mp h.2⟩
  rcases lt_trichotomy ia ib with h | rfl | h
  · exact (hxy ia ib h hib).2
  · exact absurd rfl (ne_of_lt hab)
  · linarith [(hxy ib ia h hia).1]

/-- Helper: on a lower-right chain, `a.x = b.x` implies `a = b`. -/
theorem chain_eq_of_x_eq {L : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    {a b : HullPoint ι} (ha : a ∈ L) (hb : b ∈ L) (hab : a.x = b.x) :
    a = b := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have hx : ∀ i j (hij : i < j) (hj : j < L.length), L[i].x < L[j].x := fun i j hij hj ↦ by
    have h := (List.pairwise_iff_getElem.mp hL.1 i j (by simpa using lt_trans hij hj)
      (by simpa using hj) hij).1
    simp only [List.getElem_map] at h
    exact Rat.cast_lt.mp h
  rcases lt_trichotomy ia ib with h | rfl | h
  · linarith [hx ia ib h hib]
  · rfl
  · linarith [hx ib ia h hia]

/-- Helper: if `L` is a lower-right chain and `p` is locally left/right supporting w.r.t. `q`,
then every point of `L` satisfies the global bridge inequalities w.r.t. `(p, q)`. -/
theorem global_left_of_local {L : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    {k : ℕ} (hk : k < L.length) {q : HullPoint ι} (hqx : ∀ a ∈ L, a.x < q.x)
    (hleft : ∀ (hk0 : 0 < k), 0 < cross2D L[k].toProd q.toProd (L[k - 1]'(by omega)).toProd)
    (hright : ∀ (hk1 : k + 1 < L.length), 0 ≤ cross2D L[k].toProd q.toProd (L[k + 1]'hk1).toProd) :
    (∀ a ∈ L, a.x < L[k].x → 0 < cross2D L[k].toProd q.toProd a.toProd) ∧
    (∀ a ∈ L, L[k].x < a.x → 0 ≤ cross2D L[k].toProd q.toProd a.toProd) := by
  constructor
  · intro a ha hax
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hjk : j < k := by
      rcases lt_trichotomy j k with h | rfl | h
      · exact h
      · exact absurd rfl (ne_of_lt hax)
      · exact absurd hax (not_lt.mpr (le_of_lt (chain_getElem_lt hL hj h).1))
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hjk) with rfl | hlt
    · exact hleft (by omega)
    · have hc_prev := hleft (by omega)
      have hc_chain := hL.cross2D_pos hlt (by omega : k - 1 < k) (by simpa using hk)
      simp only [List.getElem_map] at hc_chain
      have h1 : (L[j].x : ℝ) < (L[k - 1]'(by omega)).x :=
        Rat.cast_lt.mpr (chain_getElem_lt hL (by omega) hlt).1
      have h2 : ((L[k - 1]'(by omega)).x : ℝ) < L[k].x :=
        Rat.cast_lt.mpr (chain_getElem_lt hL hk (by omega)).1
      have h3 : (L[k].x : ℝ) < q.x := Rat.cast_lt.mpr (hqx L[k] (List.getElem_mem hk))
      simp only [cross2D_eq_det] at hc_prev hc_chain ⊢
      have hid : ((L[k - 1]'(by omega)).toProd.1 - L[k].toProd.1) *
          cross2D L[k].toProd q.toProd L[j].toProd =
          (L[j].toProd.1 - L[k].toProd.1) *
            cross2D L[k].toProd q.toProd (L[k - 1]'(by omega)).toProd -
          (q.toProd.1 - L[k].toProd.1) *
            cross2D L[j].toProd (L[k - 1]'(by omega)).toProd L[k].toProd := by
        simp only [cross2D_eq_det]; ring
      simp only [cross2D_eq_det] at hid
      have hneg : (L[k - 1]'(by omega)).toProd.1 - L[k].toProd.1 < 0 := by
        change ((L[k - 1]'(by omega)).x : ℝ) - (L[k].x : ℝ) < 0; linarith
      have hmul_neg : ((L[k - 1]'(by omega)).toProd.1 - L[k].toProd.1) *
          ((q.toProd.1 - L[k].toProd.1) * (L[j].toProd.2 - L[k].toProd.2) -
           (q.toProd.2 - L[k].toProd.2) * (L[j].toProd.1 - L[k].toProd.1)) < 0 := by
        have hlj : L[j].toProd.1 - L[k].toProd.1 < 0 := by
          change (L[j].x : ℝ) - (L[k].x : ℝ) < 0; linarith
        have hq : 0 < q.toProd.1 - L[k].toProd.1 := by
          change 0 < (q.x : ℝ) - (L[k].x : ℝ); linarith
        nlinarith
      nlinarith
  · intro a ha hax
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hkj : k < j := by
      rcases lt_trichotomy k j with h | rfl | h
      · exact h
      · exact absurd rfl (ne_of_lt hax)
      · exact absurd hax (not_lt.mpr (le_of_lt (chain_getElem_lt hL hk h).1))
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hlt
    · exact hright hj
    · have hc_next := hright (by omega)
      have hc_chain := hL.cross2D_pos (by omega : k < k + 1) hlt (by simpa using hj)
      simp only [List.getElem_map] at hc_chain
      have h1 : (L[k].x : ℝ) < (L[k + 1]'(by omega)).x :=
        Rat.cast_lt.mpr (chain_getElem_lt hL (by omega) (by omega)).1
      have h2 : ((L[k + 1]'(by omega)).x : ℝ) < L[j].x :=
        Rat.cast_lt.mpr (chain_getElem_lt hL hj hlt).1
      have h3 : (L[k].x : ℝ) < q.x := Rat.cast_lt.mpr (hqx L[k] (List.getElem_mem hk))
      have hid : ((L[k + 1]'(by omega)).toProd.1 - L[k].toProd.1) *
          cross2D L[k].toProd q.toProd L[j].toProd =
          (L[j].toProd.1 - L[k].toProd.1) *
            cross2D L[k].toProd q.toProd (L[k + 1]'(by omega)).toProd +
          (q.toProd.1 - L[k].toProd.1) *
            cross2D L[k].toProd (L[k + 1]'(by omega)).toProd L[j].toProd := by
        simp only [cross2D_eq_det]; ring
      have hpos1 : 0 < (L[k + 1]'(by omega)).toProd.1 - L[k].toProd.1 := by
        change 0 < ((L[k + 1]'(by omega)).x : ℝ) - (L[k].x : ℝ); linarith
      have hpos2 : 0 < L[j].toProd.1 - L[k].toProd.1 := by
        change 0 < (L[j].x : ℝ) - (L[k].x : ℝ); linarith
      have hpos3 : 0 < q.toProd.1 - L[k].toProd.1 := by
        change 0 < (q.x : ℝ) - (L[k].x : ℝ); linarith
      nlinarith

/-- Symmetric helper on `R`: local support at `R[k]` implies global bridge inequalities on `R`. -/
theorem global_right_of_local {R : List (HullPoint ι)}
    (hR : IsLowerRightChain (R.map HullPoint.toProd))
    {k : ℕ} (hk : k < R.length) {p : HullPoint ι} (hpx : ∀ b ∈ R, p.x < b.x)
    (hleft : ∀ (hk0 : 0 < k), 0 ≤ cross2D p.toProd R[k].toProd (R[k - 1]'(by omega)).toProd)
    (hright : ∀ (hk1 : k + 1 < R.length), 0 < cross2D p.toProd R[k].toProd (R[k + 1]'hk1).toProd) :
    (∀ b ∈ R, b.x < R[k].x → 0 ≤ cross2D p.toProd R[k].toProd b.toProd) ∧
    (∀ b ∈ R, R[k].x < b.x → 0 < cross2D p.toProd R[k].toProd b.toProd) := by
  constructor
  · intro b hb hbx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hjk : j < k := by
      rcases lt_trichotomy j k with h | rfl | h
      · exact h
      · exact absurd rfl (ne_of_lt hbx)
      · exact absurd hbx (not_lt.mpr (le_of_lt (chain_getElem_lt hR hj h).1))
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hjk) with rfl | hlt
    · exact hleft (by omega)
    · have hc_prev := hleft (by omega)
      have hc_chain := hR.cross2D_pos hlt (by omega : k - 1 < k) (by simpa using hk)
      simp only [List.getElem_map] at hc_chain
      have h1 : (R[j].x : ℝ) < (R[k - 1]'(by omega)).x :=
        Rat.cast_lt.mpr (chain_getElem_lt hR (by omega) hlt).1
      have h2 : ((R[k - 1]'(by omega)).x : ℝ) < R[k].x :=
        Rat.cast_lt.mpr (chain_getElem_lt hR hk (by omega)).1
      have h3 : (p.x : ℝ) < R[k].x := Rat.cast_lt.mpr (hpx R[k] (List.getElem_mem hk))
      have hid : (R[k].toProd.1 - (R[k - 1]'(by omega)).toProd.1) *
          cross2D p.toProd R[k].toProd R[j].toProd =
          (R[k].toProd.1 - R[j].toProd.1) *
            cross2D p.toProd R[k].toProd (R[k - 1]'(by omega)).toProd +
          (R[k].toProd.1 - p.toProd.1) *
            cross2D R[j].toProd (R[k - 1]'(by omega)).toProd R[k].toProd := by
        simp only [cross2D_eq_det]; ring
      have hpos1 : 0 < R[k].toProd.1 - (R[k - 1]'(by omega)).toProd.1 := by
        change 0 < (R[k].x : ℝ) - ((R[k - 1]'(by omega)).x : ℝ); linarith
      have hpos2 : 0 < R[k].toProd.1 - R[j].toProd.1 := by
        change 0 < (R[k].x : ℝ) - (R[j].x : ℝ); linarith
      have hpos3 : 0 < R[k].toProd.1 - p.toProd.1 := by
        change 0 < (R[k].x : ℝ) - (p.x : ℝ); linarith
      nlinarith
  · intro b hb hbx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hkj : k < j := by
      rcases lt_trichotomy k j with h | rfl | h
      · exact h
      · exact absurd rfl (ne_of_lt hbx)
      · exact absurd hbx (not_lt.mpr (le_of_lt (chain_getElem_lt hR hk h).1))
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hlt
    · exact hright hj
    · have hc_next := hright (by omega)
      have hc_chain := hR.cross2D_pos (by omega : k < k + 1) hlt (by simpa using hj)
      simp only [List.getElem_map] at hc_chain
      have h1 : (R[k].x : ℝ) < (R[k + 1]'(by omega)).x :=
        Rat.cast_lt.mpr (chain_getElem_lt hR (by omega) (by omega)).1
      have h2 : ((R[k + 1]'(by omega)).x : ℝ) < R[j].x :=
        Rat.cast_lt.mpr (chain_getElem_lt hR hj hlt).1
      have h3 : (p.x : ℝ) < R[k].x := Rat.cast_lt.mpr (hpx R[k] (List.getElem_mem hk))
      have hid : ((R[k + 1]'(by omega)).toProd.1 - R[k].toProd.1) *
          cross2D p.toProd R[k].toProd R[j].toProd =
          (R[j].toProd.1 - R[k].toProd.1) *
            cross2D p.toProd R[k].toProd (R[k + 1]'(by omega)).toProd +
          (R[k].toProd.1 - p.toProd.1) *
            cross2D R[k].toProd (R[k + 1]'(by omega)).toProd R[j].toProd := by
        simp only [cross2D_eq_det]; ring
      have hpos1 : 0 < (R[k + 1]'(by omega)).toProd.1 - R[k].toProd.1 := by
        change 0 < ((R[k + 1]'(by omega)).x : ℝ) - (R[k].x : ℝ); linarith
      have hpos2 : 0 < R[j].toProd.1 - R[k].toProd.1 := by
        change 0 < (R[j].x : ℝ) - (R[k].x : ℝ); linarith
      have hpos3 : 0 < R[k].toProd.1 - p.toProd.1 := by
        change 0 < (R[k].x : ℝ) - (p.x : ℝ); linarith
      nlinarith

/-- Uniqueness of the lower-right bridge between strictly `x`-separated lower-right chains. -/
theorem IsBridge.unique {L R : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    (hR : IsLowerRightChain (R.map HullPoint.toProd))
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a.x < b.x)
    {p₁ q₁ p₂ q₂ : HullPoint ι}
    (hb1 : IsBridge L R p₁ q₁) (hb2 : IsBridge L R p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hordL : L.Pairwise (fun a b ↦ a.x < b.x) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have h := (List.pairwise_iff_getElem.mp hL.1 i j (by simpa using hi) (by simpa using hj) hij).1
    simp only [List.getElem_map] at h; exact Rat.cast_lt.mp h
  have hordR : R.Pairwise (fun a b ↦ a.x < b.x) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have h := (List.pairwise_iff_getElem.mp hR.1 i j (by simpa using hi) (by simpa using hj) hij).1
    simp only [List.getElem_map] at h; exact Rat.cast_lt.mp h
  have hp_eq : p₁.x = p₂.x := by
    rcases lt_trichotomy p₁.x p₂.x with hlt | heq | hgt
    · exfalso
      have h1 : 0 < cross2D p₂.toProd q₂.toProd p₁.toProd := hb2.2.2.2.1 p₁ hb1.1 hlt
      have h2 : 0 ≤ cross2D p₁.toProd q₁.toProd p₂.toProd := hb1.cross2D_nonneg_left hordL hb2.1
      have h3 : 0 ≤ cross2D p₁.toProd q₁.toProd q₂.toProd := hb1.cross2D_nonneg_right hordR hb2.2.1
      have hid := affine_sandwich_left p₁.toProd q₁.toProd p₂.toProd q₂.toProd
      have hid' : (q₂.toProd.1 - p₂.toProd.1) * cross2D p₁.toProd q₁.toProd p₂.toProd +
          (q₁.toProd.1 - p₂.toProd.1) * cross2D p₂.toProd q₂.toProd p₁.toProd +
          (p₂.toProd.1 - p₁.toProd.1) * cross2D p₂.toProd q₂.toProd q₁.toProd = 0 :=
        affine_sandwich_left p₁.toProd q₁.toProd p₂.toProd q₂.toProd
      have h4 : 0 ≤ cross2D p₂.toProd q₂.toProd q₁.toProd := hb2.cross2D_nonneg_right hordR hb1.2.1
      have hx1 : 0 < q₂.toProd.1 - p₂.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₂ hb2.1 q₂ hb2.2.1))
      have hx2 : 0 < q₁.toProd.1 - p₂.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₂ hb2.1 q₁ hb1.2.1))
      have hx3 : 0 < p₂.toProd.1 - p₁.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hlt)
      nlinarith
    · exact heq
    · exfalso
      have h1 : 0 < cross2D p₁.toProd q₁.toProd p₂.toProd := hb1.2.2.2.1 p₂ hb2.1 hgt
      have h2 : 0 ≤ cross2D p₂.toProd q₂.toProd p₁.toProd := hb2.cross2D_nonneg_left hordL hb1.1
      have h4 : 0 ≤ cross2D p₁.toProd q₁.toProd q₂.toProd := hb1.cross2D_nonneg_right hordR hb2.2.1
      have hid' := affine_sandwich_left p₂.toProd q₂.toProd p₁.toProd q₁.toProd
      have hx1 : 0 < q₁.toProd.1 - p₁.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₁ hb1.1 q₁ hb1.2.1))
      have hx2 : 0 < q₂.toProd.1 - p₁.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₁ hb1.1 q₂ hb2.2.1))
      have hx3 : 0 < p₁.toProd.1 - p₂.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hgt)
      nlinarith
  have hq_eq : q₁.x = q₂.x := by
    rcases lt_trichotomy q₁.x q₂.x with hlt | heq | hgt
    · exfalso
      have h1 : 0 < cross2D p₁.toProd q₁.toProd q₂.toProd := hb1.2.2.2.2.2.2 q₂ hb2.2.1 hlt
      have h2 : 0 ≤ cross2D p₂.toProd q₂.toProd q₁.toProd := hb2.cross2D_nonneg_right hordR hb1.2.1
      have h3 : 0 ≤ cross2D p₁.toProd q₁.toProd p₂.toProd := hb1.cross2D_nonneg_left hordL hb2.1
      have hid' := affine_sandwich_right p₂.toProd q₂.toProd p₁.toProd q₁.toProd
      have hx1 : 0 < q₁.toProd.1 - p₁.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₁ hb1.1 q₁ hb1.2.1))
      have hx2 : 0 < q₂.toProd.1 - q₁.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hlt)
      have hx3 : 0 < q₁.toProd.1 - p₂.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₂ hb2.1 q₁ hb1.2.1))
      nlinarith
    · exact heq
    · exfalso
      have h1 : 0 < cross2D p₂.toProd q₂.toProd q₁.toProd := hb2.2.2.2.2.2.2 q₁ hb1.2.1 hgt
      have h2 : 0 ≤ cross2D p₁.toProd q₁.toProd q₂.toProd := hb1.cross2D_nonneg_right hordR hb2.2.1
      have h3 : 0 ≤ cross2D p₂.toProd q₂.toProd p₁.toProd := hb2.cross2D_nonneg_left hordL hb1.1
      have hid' := affine_sandwich_right p₁.toProd q₁.toProd p₂.toProd q₂.toProd
      have hx1 : 0 < q₂.toProd.1 - p₂.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₂ hb2.1 q₂ hb2.2.1))
      have hx2 : 0 < q₁.toProd.1 - q₂.toProd.1 := sub_pos.mpr (Rat.cast_lt.mpr hgt)
      have hx3 : 0 < q₂.toProd.1 - p₁.toProd.1 :=
        sub_pos.mpr (Rat.cast_lt.mpr (hsep p₁ hb1.1 q₂ hb2.2.1))
      nlinarith
  exact ⟨chain_eq_of_x_eq hL hb1.1 hb2.1 hp_eq, chain_eq_of_x_eq hR hb1.2.1 hb2.2.1 hq_eq⟩


end Bridge

end Papers.arxiv_2210_10583
