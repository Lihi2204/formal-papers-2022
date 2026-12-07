module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "On the Longest Flip Sequence to Untangle Segments in the Plane",
   arXiv:2210.12036v3, https://arxiv.org/abs/2210.12036v3. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12036.TriangleCrossing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Convex Flip Sequence Bounds (`arXiv:2210.12036`, §3)

Under standard Lean axioms, this module formalizes Section 3 (`main.tex:165-220`) and the convex
upper bound from Section 1 (`main.tex:71`) of Guilherme D. da Fonseca, Yan Gerard, and Bastien
Rivier, *"On the Longest Flip Sequence to Untangle Segments in the Plane"* (`arXiv:2210.12036`):

* `nearConvexLines`: the line set `L = L₁ ∪ L₂` (`main.tex:183`) combining lines spanned by pairs
  in `P` meeting `P \ C` (`L₁`) with supporting convex-hull boundary lines
  `convexHullBoundaryLines C` (`L₂`).
* `nearConvexPotential_step_drop`: every monochromatic-matching flip strictly decreases the
  combined potential `Φ(M) = Φ_X(M) + Φ_L(M)` by at least `1` (`main.tex:187-220`).
* `convex_monochromaticMatching_flipSeq_le_choose_two`: sharp convex-position bound
  `m ≤ n.choose 2` (`main.tex:71`).
* `nearConvex_monochromaticMatching_flipSeq_le`: unified bound `m ≤ (2 * t + 3) * n ^ 2` for all
  `t ≥ 0`.
* `thm_convexToGeneralBis` and `thm_convexToGeneralBis_bigO`: **Theorem 3.1
  (`thm:ConvexToGeneralBis`, `main.tex:171-174`)** establishing `m ≤ 5 * t * n ^ 2` (hence
  `m = O(t n²)`) for `1 ≤ t`, paired with `not_nearConvex_bound_at_t_zero` documenting the `t = 0`
  boundary positivity clarification and `nearConvex_nonvacuity_witness` on a genuine `n = 3, t = 1`
  non-convex configuration.
-/

public section

open scoped Affine Sym2

namespace Papers.arxiv_2210_12036

open PaperLib PaperLib.EuclideanGeometry

/-! ### Near-convex line set `L = L₁ ∪ L₂` and potential-drop proof (`main.tex:180-220`) -/

/-- Non-convex incident line set `L₁` (`main.tex:183`): lines through distinct `u, v ∈ P` with at
least one endpoint outside `C`. -/
noncomputable def nonConvexIncidentLines (P C : Finset Plane) :
    Finset (AffineSubspace ℝ Plane) := by
  classical
  exact (P.offDiag.filter fun uv ↦ uv.1 ∉ C ∨ uv.2 ∉ C).image fun uv ↦ line[ℝ, uv.1, uv.2]

/-- Combined near-convex line set `L = L₁ ∪ L₂` (`main.tex:183`). -/
noncomputable def nearConvexLines (P C : Finset Plane) :
    Finset (AffineSubspace ℝ Plane) := by
  classical
  exact nonConvexIncidentLines P C ∪ convexHullBoundaryLines C

/-- Membership characterization for `nonConvexIncidentLines P C`. -/
theorem mem_nonConvexIncidentLines_iff {P C : Finset Plane} {ℓ : AffineSubspace ℝ Plane} :
    ℓ ∈ nonConvexIncidentLines P C ↔
      ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ (u ∉ C ∨ v ∉ C) ∧ ℓ = line[ℝ, u, v] := by
  classical
  unfold nonConvexIncidentLines
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv, huv⟩, hnotC⟩, hℓ⟩
    exact ⟨u, hu, v, hv, huv, hnotC, hℓ.symm⟩
  · rintro ⟨u, hu, v, hv, huv, hnotC, rfl⟩
    exact ⟨u, v, ⟨⟨hu, hv, huv⟩, hnotC⟩, rfl⟩

/-- Cardinality bound `(nonConvexIncidentLines P C).card ≤ (P \ C).card * P.card` (`O(tn)` lines,
`main.tex:183`). -/
theorem card_nonConvexIncidentLines_le (P C : Finset Plane) :
    (nonConvexIncidentLines P C).card ≤ (P \ C).card * P.card := by
  classical
  have hsub : nonConvexIncidentLines P C ⊆
      ((P \ C) ×ˢ P).image (fun uv ↦ line[ℝ, uv.1, uv.2]) := by
    intro ℓ hℓ
    rcases mem_nonConvexIncidentLines_iff.mp hℓ with ⟨u, hu, v, hv, _, hnotC, rfl⟩
    rw [Finset.mem_image]
    rcases hnotC with huC | hvC
    · exact ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huC⟩, hv⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hvC⟩, hu⟩,
        AffineSubspace.affineSpan_pair_comm⟩
  calc (nonConvexIncidentLines P C).card
      ≤ (((P \ C) ×ˢ P).image (fun uv ↦ line[ℝ, uv.1, uv.2])).card := Finset.card_le_card hsub
    _ ≤ ((P \ C) ×ˢ P).card := Finset.card_image_le
    _ = (P \ C).card * P.card := Finset.card_product _ _

/-- On a general-position point set `P` with `C ⊆ P`, `L₁` and `L₂` are disjoint. -/
private theorem disjoint_nonConvexIncidentLines_convexHullBoundaryLines
    {P C : Finset Plane} (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hC_sub : C ⊆ P) :
    Disjoint (nonConvexIncidentLines P C) (convexHullBoundaryLines C) := by
  classical
  rw [Finset.disjoint_left]
  intro ℓ h1 h2
  rcases mem_nonConvexIncidentLines_iff.mp h1 with ⟨u₁, hu₁, v₁, hv₁, hne₁, hnotC, rfl⟩
  by_cases hC3 : 3 ≤ C.card
  · rcases (mem_convexHullBoundaryLines_iff hC3).mp h2 with ⟨u₂, v₂, hbnd, hline⟩
    rcases isConvexHullBoundaryPair_iff.mp hbnd with ⟨hu₂C, hv₂C, hne₂, _⟩
    have hpair := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
      hu₁ hv₁ (hC_sub hu₂C) (hC_sub hv₂C) hne₁ hne₂).mp hline
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnotC.elim (fun h ↦ h hu₂C) (fun h ↦ h hv₂C)
    · exact hnotC.elim (fun h ↦ h hv₂C) (fun h ↦ h hu₂C)
  · rw [convexHullBoundaryLines_eq_empty_of_lt (not_le.mp hC3)] at h2
    exact Finset.notMem_empty _ h2

/-- If `q ∈ InOpenTriangle p₁ px p₄` where `px ∈ openSegment ℝ p₁ p₃ ∩ openSegment ℝ p₂ p₄`,
then for any `C` in convex position containing `{q, p₁, p₄}` with `q ∉ {p₁, p₂, p₃, p₄}`, neither
`p₂` nor `p₃` can belong to `C`. -/
private theorem notMem_convex_of_inOpenTriangle {C : Finset Plane}
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition C)
    {p₁ p₂ p₃ p₄ px q : Plane}
    (hpx1 : px ∈ openSegment ℝ p₁ p₃) (hpx2 : px ∈ openSegment ℝ p₂ p₄)
    (hq_tri : InOpenTriangle p₁ px p₄ q)
    (hqC : q ∈ C) (hp₁C : p₁ ∈ C) (hp₄C : p₄ ∈ C)
    (hq1 : q ≠ p₁) (hq2 : q ≠ p₂) (hq3 : q ≠ p₃) (hq4 : q ≠ p₄) :
    p₂ ∉ C ∧ p₃ ∉ C := by
  rw [openSegment_eq_image] at hpx1 hpx2
  rcases hpx1 with ⟨α, ⟨hα0, hα1⟩, hαpx⟩
  rcases hpx2 with ⟨β, ⟨hβ0, hβ1⟩, hβpx⟩
  dsimp only at hαpx hβpx
  rcases inOpenTriangle_iff.mp hq_tri with ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcsum, hq_eq⟩
  have hnot_ch := _root_.EuclideanGeometry.isInConvexPosition_iff.mp hconv q hqC
  have hmem_ch3 : ∀ {a b d : Plane} {w₁ w₂ w₃ : ℝ},
      a ∈ (C : Set Plane) \ {q} → b ∈ (C : Set Plane) \ {q} → d ∈ (C : Set Plane) \ {q} →
      0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
      w₁ • a + w₂ • b + w₃ • d ∈ convexHull ℝ ((C : Set Plane) \ {q}) := by
    intro a b d w₁ w₂ w₃ ha hb hd hw1 hw2 hw3 hwsum
    have hconv_ch := convex_convexHull ℝ ((C : Set Plane) \ {q})
    have ha' := subset_convexHull ℝ _ ha
    have hb' := subset_convexHull ℝ _ hb
    have hd' := subset_convexHull ℝ _ hd
    by_cases hw12 : w₁ + w₂ = 0
    · have hw1_0 : w₁ = 0 := by linarith
      have hw2_0 : w₂ = 0 := by linarith
      have hw3_1 : w₃ = 1 := by linarith
      rw [hw1_0, hw2_0, hw3_1, zero_smul, zero_smul, one_smul, add_zero, zero_add]
      exact hd'
    · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
      let m := (w₁ / (w₁ + w₂)) • a + (w₂ / (w₁ + w₂)) • b
      have hm_ch : m ∈ convexHull ℝ ((C : Set Plane) \ {q}) :=
        hconv_ch ha' hb' (div_nonneg hw1 hw12_pos.le) (div_nonneg hw2 hw12_pos.le)
          (by field_simp [hw12])
      have heq : w₁ • a + w₂ • b + w₃ • d = (w₁ + w₂) • m + w₃ • d := by
        dsimp [m]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hw12, mul_div_cancel₀ _ hw12]
      rw [heq]
      exact hconv_ch hm_ch hd' hw12_pos.le hw3 hwsum
  refine ⟨fun hp₂C ↦ hnot_ch ?_, fun hp₃C ↦ hnot_ch ?_⟩
  · have hq_p2 : q = c₁ • p₁ + (c₂ * (1 - β)) • p₂ + (c₂ * β + c₃) • p₄ := by
      rw [hq_eq, ← hβpx]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hmem : c₁ • p₁ + (c₂ * (1 - β)) • p₂ + (c₂ * β + c₃) • p₄ ∈
        convexHull ℝ ((C : Set Plane) \ {q}) :=
      hmem_ch3 (w₁ := c₁) (w₂ := c₂ * (1 - β)) (w₃ := c₂ * β + c₃)
        ⟨hp₁C, hq1.symm⟩ ⟨hp₂C, hq2.symm⟩ ⟨hp₄C, hq4.symm⟩
        hc1.le (mul_nonneg hc2.le (sub_nonneg.mpr hβ1.le)) (by nlinarith)
        (by linear_combination hcsum)
    rwa [← hq_p2] at hmem
  · have hq_p3 : q = (c₁ + c₂ * (1 - α)) • p₁ + (c₂ * α) • p₃ + c₃ • p₄ := by
      rw [hq_eq, ← hαpx]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hmem : (c₁ + c₂ * (1 - α)) • p₁ + (c₂ * α) • p₃ + c₃ • p₄ ∈
        convexHull ℝ ((C : Set Plane) \ {q}) :=
      hmem_ch3 (w₁ := c₁ + c₂ * (1 - α)) (w₂ := c₂ * α) (w₃ := c₃)
        ⟨hp₁C, hq1.symm⟩ ⟨hp₃C, hq3.symm⟩ ⟨hp₄C, hq4.symm⟩
        (by nlinarith) (mul_nonneg hc2.le hα0.le) hc3.le (by linear_combination hcsum)
    rwa [← hq_p3] at hmem

/-- For `q ∈ InOpenTriangle p₁ px p₄` (`px ∈ openSegment p₁ p₃ ∩ openSegment p₂ p₄`) with
`{q, p₁, p₄} ⊆ P` in general position and `q ∉ {p₁, p₄}`, both `line[ℝ, q, p₁]` and
`line[ℝ, q, p₄]` are `f`-critical lines whose `linePotential` drops by `1` (`main.tex:196`). -/
private theorem critical_drop_of_inOpenTriangle {P : Finset Plane}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    {p₁ p₂ p₃ p₄ px q : Plane}
    (hp₁ : p₁ ∈ P) (hp₄ : p₄ ∈ P) (hqP : q ∈ P)
    (hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    (hpx1 : px ∈ openSegment ℝ p₁ p₃) (hpx2 : px ∈ openSegment ℝ p₂ p₄)
    (hq_tri : InOpenTriangle p₁ px p₄ q)
    (hq1 : q ≠ p₁) (hq4 : q ≠ p₄)
    {f : Flip} {M : Multiset (Sym2 Plane)} (ha : f.Applicable P M)
    (hs1 : f.s₁ = s(p₁, p₃)) (hs2 : f.s₂ = s(p₂, p₄))
    (hs1' : f.s₁' = s(p₁, p₄)) (hs2' : f.s₂' = s(p₂, p₃)) :
    linePotential line[ℝ, q, p₁] (f.apply M) + 1 = linePotential line[ℝ, q, p₁] M ∧
      linePotential line[ℝ, q, p₄] (f.apply M) + 1 = linePotential line[ℝ, q, p₄] M := by
  classical
  have hgp_cr := (inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero (P : Set Plane)).mp hgp
  rcases hcr.pairwise_ne with ⟨_, _, _, hp14, _, _⟩
  rw [openSegment_eq_image] at hpx1 hpx2
  rcases hpx1 with ⟨α, ⟨hα0, hα1⟩, hαpx⟩
  rcases hpx2 with ⟨β, ⟨hβ0, hβ1⟩, hβpx⟩
  dsimp only at hαpx hβpx
  rcases inOpenTriangle_iff.mp hq_tri with ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcsum, hq_eq⟩
  obtain ⟨R, hM_eq, happ_eq⟩ := ha.exists_decomp
  have hcrit_drop : ∀ {u v : Plane} (huv : u ≠ v),
      (cross2D (v - u) (p₁ - u) = 0 ∧ 0 < cross2D (v - u) (p₄ - u) ∧
        cross2D (v - u) (p₂ - u) < 0 ∧ cross2D (v - u) (p₃ - u) < 0) ∨
      (cross2D (v - u) (p₁ - u) = 0 ∧ cross2D (v - u) (p₄ - u) < 0 ∧
        0 < cross2D (v - u) (p₂ - u) ∧ 0 < cross2D (v - u) (p₃ - u)) ∨
      (0 < cross2D (v - u) (p₁ - u) ∧ cross2D (v - u) (p₄ - u) = 0 ∧
        cross2D (v - u) (p₂ - u) < 0 ∧ cross2D (v - u) (p₃ - u) < 0) ∨
      (cross2D (v - u) (p₁ - u) < 0 ∧ cross2D (v - u) (p₄ - u) = 0 ∧
        0 < cross2D (v - u) (p₂ - u) ∧ 0 < cross2D (v - u) (p₃ - u)) →
      linePotential line[ℝ, u, v] (f.apply M) + 1 = linePotential line[ℝ, u, v] M := by
    intro u v huv hcases
    have hflip_sign : ∀ x : Plane,
        cross2D (u - v) (x - v) = -cross2D (v - u) (x - u) := by
      intro x
      have hu : u - v = (-1 : ℝ) • (v - u) := by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hx : x - v = (x - u) - (v - u) := by abel
      rw [hu, hx, cross2D_smul_left, cross2D_sub_right, cross2D_self]
      ring
    rw [happ_eq, hM_eq, hs1, hs2, hs1', hs2',
      linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons]
    rcases hcases with ⟨hz1, hp4, hn2, hn3⟩ | ⟨hz1, hn4, hp2, hp3⟩ |
        ⟨hp1, hz4, hn2, hn3⟩ | ⟨hn1, hz4, hp2, hp3⟩
    · have hd := vanLeeuwen_line_drop_eq_one_of_critical' huv (by linarith) hp4.le
        (Or.inl hz1) (by linarith) hn2 hn3
      omega
    · rw [AffineSubspace.affineSpan_pair_comm (k := ℝ) (p₁ := u) (p₂ := v)]
      have hd := vanLeeuwen_line_drop_eq_one_of_critical' (p₁ := p₁) (p₂ := p₂) (p₃ := p₃)
        (p₄ := p₄) huv.symm
        (by rw [hflip_sign]; linarith) (by rw [hflip_sign]; linarith)
        (Or.inl (by rw [hflip_sign, hz1, neg_zero]))
        (by rw [hflip_sign, hflip_sign]; linarith)
        (by rw [hflip_sign]; linarith) (by rw [hflip_sign]; linarith)
      omega
    · have hd := vanLeeuwen_line_drop_eq_one_of_critical' huv hp1.le (by linarith)
        (Or.inr hz4) (by linarith) hn2 hn3
      omega
    · rw [AffineSubspace.affineSpan_pair_comm (k := ℝ) (p₁ := u) (p₂ := v)]
      have hd := vanLeeuwen_line_drop_eq_one_of_critical' (p₁ := p₁) (p₂ := p₂) (p₃ := p₃)
        (p₄ := p₄) huv.symm
        (by rw [hflip_sign]; linarith) (by rw [hflip_sign]; linarith)
        (Or.inr (by rw [hflip_sign, hz4, neg_zero]))
        (by rw [hflip_sign, hflip_sign]; linarith)
        (by rw [hflip_sign]; linarith) (by rw [hflip_sign]; linarith)
      omega
  have hq_p3 : q - p₁ = (c₂ * α) • (p₃ - p₁) + c₃ • (p₄ - p₁) := by
    rw [hq_eq, ← hαpx]
    have hc1_eq : c₁ = 1 - c₂ - c₃ := by linarith
    rw [hc1_eq]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hq_p2 : q - p₁ = (c₂ * (1 - β)) • (p₂ - p₁) + (c₂ * β + c₃) • (p₄ - p₁) := by
    rw [hq_eq, ← hβpx]
    have hc1_eq : c₁ = 1 - c₂ - c₃ := by linarith
    rw [hc1_eq]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hq4_p3 : q - p₄ = (c₁ + c₂ * (1 - α)) • (p₁ - p₄) + (c₂ * α) • (p₃ - p₄) := by
    rw [hq_eq, ← hαpx]
    have hc3_eq : c₃ = 1 - c₁ - c₂ := by linarith
    rw [hc3_eq]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hq4_p2 : q - p₄ = c₁ • (p₁ - p₄) + (c₂ * (1 - β)) • (p₂ - p₄) := by
    rw [hq_eq, ← hβpx]
    have hc3_eq : c₃ = 1 - c₁ - c₂ := by linarith
    rw [hc3_eq]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · apply hcrit_drop hq1
    have hshift : ∀ x : Plane, cross2D (p₁ - q) (x - q) = cross2D (p₁ - q) (x - p₁) := by
      intro x
      have hx : x - q = (x - p₁) + (p₁ - q) := by abel
      rw [hx, cross2D_add_right, cross2D_self, add_zero]
    have hz1 : cross2D (p₁ - q) (p₁ - q) = 0 := cross2D_self _
    have hrel3 : (c₂ * α) * cross2D (p₁ - q) (p₃ - q) +
        c₃ * cross2D (p₁ - q) (p₄ - q) = 0 := by
      rw [hshift p₃, hshift p₄]
      have h0 : cross2D (p₁ - q) (q - p₁) = 0 := by
        rw [show q - p₁ = (-1 : ℝ) • (p₁ - q) by
          ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          cross2D_smul_right, cross2D_self, mul_zero]
      rw [hq_p3, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
      exact h0
    have hrel2 : (c₂ * (1 - β)) * cross2D (p₁ - q) (p₂ - q) +
        (c₂ * β + c₃) * cross2D (p₁ - q) (p₄ - q) = 0 := by
      rw [hshift p₂, hshift p₄]
      have h0 : cross2D (p₁ - q) (q - p₁) = 0 := by
        rw [show q - p₁ = (-1 : ℝ) • (p₁ - q) by
          ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          cross2D_smul_right, cross2D_self, mul_zero]
      rw [hq_p2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
      exact h0
    have hp4_ne : cross2D (p₁ - q) (p₄ - q) ≠ 0 :=
      hgp_cr q hqP p₁ hp₁ p₄ hp₄ hq1 hq4 hp14
    have hw_α : 0 < c₂ * α := mul_pos hc2 hα0
    have hw_β : 0 < c₂ * (1 - β) := mul_pos hc2 (sub_pos.mpr hβ1)
    have hw_β3 : 0 < c₂ * β + c₃ := by nlinarith
    rcases lt_or_gt_of_ne hp4_ne with hn4 | hp4
    · right; left
      refine ⟨hz1, hn4, ?_, ?_⟩
      · have : 0 < (c₂ * (1 - β)) * cross2D (p₁ - q) (p₂ - q) := by nlinarith
        exact (mul_pos_iff_of_pos_left hw_β).mp this
      · have : 0 < (c₂ * α) * cross2D (p₁ - q) (p₃ - q) := by nlinarith
        exact (mul_pos_iff_of_pos_left hw_α).mp this
    · left
      refine ⟨hz1, hp4, ?_, ?_⟩
      · have : (c₂ * (1 - β)) * cross2D (p₁ - q) (p₂ - q) < 0 := by nlinarith
        nlinarith
      · have : (c₂ * α) * cross2D (p₁ - q) (p₃ - q) < 0 := by nlinarith
        nlinarith
  · apply hcrit_drop hq4
    have hshift : ∀ x : Plane, cross2D (p₄ - q) (x - q) = cross2D (p₄ - q) (x - p₄) := by
      intro x
      have hx : x - q = (x - p₄) + (p₄ - q) := by abel
      rw [hx, cross2D_add_right, cross2D_self, add_zero]
    have hz4 : cross2D (p₄ - q) (p₄ - q) = 0 := cross2D_self _
    have hrel3 : (c₁ + c₂ * (1 - α)) * cross2D (p₄ - q) (p₁ - q) +
        (c₂ * α) * cross2D (p₄ - q) (p₃ - q) = 0 := by
      rw [hshift p₁, hshift p₃]
      have h0 : cross2D (p₄ - q) (q - p₄) = 0 := by
        rw [show q - p₄ = (-1 : ℝ) • (p₄ - q) by
          ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          cross2D_smul_right, cross2D_self, mul_zero]
      rw [hq4_p3, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
      exact h0
    have hrel2 : c₁ * cross2D (p₄ - q) (p₁ - q) +
        (c₂ * (1 - β)) * cross2D (p₄ - q) (p₂ - q) = 0 := by
      rw [hshift p₁, hshift p₂]
      have h0 : cross2D (p₄ - q) (q - p₄) = 0 := by
        rw [show q - p₄ = (-1 : ℝ) • (p₄ - q) by
          ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
          cross2D_smul_right, cross2D_self, mul_zero]
      rw [hq4_p2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
      exact h0
    have hp1_ne : cross2D (p₄ - q) (p₁ - q) ≠ 0 :=
      hgp_cr q hqP p₄ hp₄ p₁ hp₁ hq4 hq1 hp14.symm
    have hw_α : 0 < c₂ * α := mul_pos hc2 hα0
    have hw_1α : 0 < c₁ + c₂ * (1 - α) := by nlinarith [sub_pos.mpr hα1]
    have hw_β : 0 < c₂ * (1 - β) := mul_pos hc2 (sub_pos.mpr hβ1)
    rcases lt_or_gt_of_ne hp1_ne with hn1 | hp1
    · right; right; right
      refine ⟨hn1, hz4, ?_, ?_⟩
      · have : 0 < (c₂ * (1 - β)) * cross2D (p₄ - q) (p₂ - q) := by nlinarith
        exact (mul_pos_iff_of_pos_left hw_β).mp this
      · have : 0 < (c₂ * α) * cross2D (p₄ - q) (p₃ - q) := by nlinarith
        exact (mul_pos_iff_of_pos_left hw_α).mp this
    · right; right; left
      refine ⟨hp1, hz4, ?_, ?_⟩
      · have : (c₂ * (1 - β)) * cross2D (p₄ - q) (p₂ - q) < 0 := by nlinarith
        nlinarith
      · have : (c₂ * α) * cross2D (p₄ - q) (p₃ - q) < 0 := by nlinarith
        nlinarith

/-- **Case 2b Boundary-Line Drop (`main.tex:218-219`)**: if `S_b ⊆ C` is a subset of points
lying in `InOpenTriangle p₁ px p₄` (`q ∉ {p₁, p₂, p₃, p₄}`) with `p₁ ∈ C` and `p₄ ∈ C`, then
`totalLinePotential (convexHullBoundaryLines C) (f.apply M) + S_b.card ≤
totalLinePotential (convexHullBoundaryLines C) M`. -/
private theorem boundaryLines_drop_of_inOpenTriangle {P C : Finset Plane}
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition C)
    {p₁ p₂ p₃ p₄ px : Plane}
    (hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    (hpx1 : px ∈ openSegment ℝ p₁ p₃) (hpx2 : px ∈ openSegment ℝ p₂ p₄)
    (hp₁C : p₁ ∈ C) (hp₄C : p₄ ∈ C)
    {f : Flip} {M : Multiset (Sym2 Plane)} (ha : f.Applicable P M)
    (hs1 : f.s₁ = s(p₁, p₃)) (hs2 : f.s₂ = s(p₂, p₄))
    (hs1' : f.s₁' = s(p₁, p₄)) (hs2' : f.s₂' = s(p₂, p₃))
    (Sb : Finset Plane)
    (hSb_C : Sb ⊆ C)
    (hSb_tri : ∀ q ∈ Sb, InOpenTriangle p₁ px p₄ q ∧ q ≠ p₁ ∧ q ≠ p₄) :
    totalLinePotential (convexHullBoundaryLines C) (f.apply M) + Sb.card ≤
      totalLinePotential (convexHullBoundaryLines C) M := by
  classical
  let L₂ := convexHullBoundaryLines C
  by_cases hSb_ne : Sb.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hSb_ne
    have hq₀C : q₀ ∈ C := hSb_C hq₀
    rcases hSb_tri q₀ hq₀ with ⟨_, hq₀1, hq₀4⟩
    have hp14 : p₁ ≠ p₄ := hcr.pairwise_ne.2.2.2.1
    have hC3 : 3 ≤ C.card := by
      have hsub3 : ({q₀, p₁, p₄} : Finset Plane) ⊆ C := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hc3 : ({q₀, p₁, p₄} : Finset Plane).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hq₀1, hq₀4]), Finset.card_pair hp14]
      exact hc3 ▸ Finset.card_le_card hsub3
    have hgpC := isInConvexPosition_inAffineGeneralPosition hconv
    have hgpC_cr := (inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero (C : Set Plane)).mp hgpC
    obtain ⟨R, hM_eq, happ_eq⟩ := ha.exists_decomp
    have hmono : ∀ ℓ ∈ L₂, linePotential ℓ (f.apply M) ≤ linePotential ℓ M := by
      intro ℓ hℓ
      rcases (mem_convexHullBoundaryLines_iff hC3).mp hℓ with ⟨u, v, hbnd, rfl⟩
      exact ha.linePotential_apply_le (isConvexHullBoundaryPair_iff.mp hbnd).2.2.1
    have hline_inc : ∀ ℓ ∈ L₂,
        (Sb.filter fun q ↦ q ∈ ℓ).card + 2 * linePotential ℓ (f.apply M) ≤
          2 * linePotential ℓ M := by
      intro ℓ hℓ
      by_cases hinc : (Sb.filter fun q ↦ q ∈ ℓ).Nonempty
      · obtain ⟨q, hq_flt⟩ := hinc
        rcases Finset.mem_filter.mp hq_flt with ⟨hqSb, hq_ℓ⟩
        have hqC : q ∈ C := hSb_C hqSb
        rcases hSb_tri q hqSb with ⟨hq_tri, hq1, hq4⟩
        rcases (mem_convexHullBoundaryLines_iff hC3).mp hℓ with ⟨u, v, hbnd, rfl⟩
        rcases isConvexHullBoundaryPair_iff.mp hbnd with ⟨huC, hvC, huv, hbnd_pos⟩
        have hcard_le2 : (Sb.filter fun x ↦ x ∈ line[ℝ, u, v]).card ≤ 2 := by
          have hsub_uv : Sb.filter (fun x ↦ x ∈ line[ℝ, u, v]) ⊆ {u, v} := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxSb, hx_line⟩
            rw [mem_line_iff_cross2D_eq_zero huv] at hx_line
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_contra hnot
            push Not at hnot
            exact hgpC_cr u huC v hvC x (hSb_C hxSb) huv hnot.1.symm hnot.2.symm hx_line
          exact (Finset.card_le_card hsub_uv).trans (Finset.card_insert_le u {v})
        have hq_zero : cross2D (v - u) (q - u) = 0 :=
          (mem_line_iff_cross2D_eq_zero huv).mp hq_ℓ
        have hq_uv : q = u ∨ q = v := by
          by_contra hnot; push Not at hnot
          exact hgpC_cr u huC v hvC q hqC huv hnot.1.symm hnot.2.symm hq_zero
        have hp1_nn : 0 ≤ cross2D (v - u) (p₁ - u) := by
          by_cases h1u : p₁ = u
          · subst h1u; simp
          · by_cases h1v : p₁ = v
            · subst h1v; simp [cross2D_self]
            · exact (hbnd_pos p₁ hp₁C h1u h1v).le
        have hp4_nn : 0 ≤ cross2D (v - u) (p₄ - u) := by
          by_cases h4u : p₄ = u
          · subst h4u; simp
          · by_cases h4v : p₄ = v
            · subst h4v; simp [cross2D_self]
            · exact (hbnd_pos p₄ hp₄C h4u h4v).le
        have hp14_sum_pos : 0 < cross2D (v - u) (p₁ - u) + cross2D (v - u) (p₄ - u) := by
          by_cases h1_uv : p₁ = u ∨ p₁ = v
          · have h4_not : p₄ ≠ u ∧ p₄ ≠ v := by
              rcases hq_uv with rfl | rfl <;> rcases h1_uv with h1 | h1
              · exact absurd h1.symm hq1
              · subst h1; exact ⟨hq4.symm, hp14.symm⟩
              · subst h1; exact ⟨hp14.symm, hq4.symm⟩
              · exact absurd h1.symm hq1
            have hp4_pos := hbnd_pos p₄ hp₄C h4_not.1 h4_not.2
            linarith
          · push Not at h1_uv
            have hp1_pos := hbnd_pos p₁ hp₁C h1_uv.1 h1_uv.2
            linarith
        have hrw_px1 := hpx1; have hrw_px2 := hpx2
        rw [openSegment_eq_image] at hrw_px1 hrw_px2
        rcases hrw_px1 with ⟨α, ⟨hα0, hα1⟩, hαpx⟩
        rcases hrw_px2 with ⟨β, ⟨hβ0, hβ1⟩, hβpx⟩
        dsimp only at hαpx hβpx
        rcases inOpenTriangle_iff.mp hq_tri with ⟨c₁, c₂, c₃, hc1, hc2, hc3, hcsum, hq_eq⟩
        have hp3_neg : cross2D (v - u) (p₃ - u) < 0 := by
          have hsub : q - u = (c₁ + c₂ * (1 - α)) • (p₁ - u) +
              (c₂ * α) • (p₃ - u) + c₃ • (p₄ - u) := by
            rw [hq_eq, ← hαpx]
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination u i * hcsum
          have h0 := hq_zero
          rw [hsub, cross2D_add_right, cross2D_add_right, cross2D_smul_right,
            cross2D_smul_right, cross2D_smul_right] at h0
          have hw1 : 0 < c₁ + c₂ * (1 - α) := by nlinarith [sub_pos.mpr hα1]
          have hw2 : 0 < c₂ * α := mul_pos hc2 hα0
          have hpos_rest : 0 < (c₁ + c₂ * (1 - α)) * cross2D (v - u) (p₁ - u) +
              c₃ * cross2D (v - u) (p₄ - u) := by
            rcases eq_or_lt_of_le hp1_nn with hz1 | hp1
            · have hp4 : 0 < cross2D (v - u) (p₄ - u) := by linarith
              have := mul_pos hc3 hp4
              nlinarith
            · have := mul_pos hw1 hp1
              nlinarith [mul_nonneg hc3.le hp4_nn]
          nlinarith
        have hp2_neg : cross2D (v - u) (p₂ - u) < 0 := by
          have hsub : q - u = c₁ • (p₁ - u) +
              (c₂ * (1 - β)) • (p₂ - u) + (c₂ * β + c₃) • (p₄ - u) := by
            rw [hq_eq, ← hβpx]
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination u i * hcsum
          have h0 := hq_zero
          rw [hsub, cross2D_add_right, cross2D_add_right, cross2D_smul_right,
            cross2D_smul_right, cross2D_smul_right] at h0
          have hw2 : 0 < c₂ * (1 - β) := mul_pos hc2 (sub_pos.mpr hβ1)
          have hw3 : 0 < c₂ * β + c₃ := by nlinarith
          have hpos_rest : 0 < c₁ * cross2D (v - u) (p₁ - u) +
              (c₂ * β + c₃) * cross2D (v - u) (p₄ - u) := by
            rcases eq_or_lt_of_le hp1_nn with hz1 | hp1
            · have hp4 : 0 < cross2D (v - u) (p₄ - u) := by linarith
              have := mul_pos hw3 hp4
              nlinarith
            · have := mul_pos hc1 hp1
              nlinarith [mul_nonneg hw3.le hp4_nn]
          nlinarith
        have hdrop1 : linePotential line[ℝ, u, v] (f.apply M) + 1 ≤
            linePotential line[ℝ, u, v] M := by
          rw [happ_eq, hM_eq, hs1, hs2, hs1', hs2',
            linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons]
          by_cases hz : cross2D (v - u) (p₁ - u) = 0 ∨ cross2D (v - u) (p₄ - u) = 0
          · have hd := vanLeeuwen_line_drop_eq_one_of_critical' huv hp1_nn hp4_nn hz
              hp14_sum_pos hp2_neg hp3_neg
            omega
          · push Not at hz
            have hp1_pos : 0 < cross2D (v - u) (p₁ - u) := lt_of_le_of_ne hp1_nn hz.1.symm
            have hp4_pos : 0 < cross2D (v - u) (p₄ - u) := lt_of_le_of_ne hp4_nn hz.2.symm
            have hd := vanLeeuwen_line_drop_eq_two_of_strictSep' huv
              (Or.inl ⟨hp1_pos, hp4_pos, hp2_neg, hp3_neg⟩)
            omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hinc, Finset.card_empty, zero_add]
        exact Nat.mul_le_mul_left 2 (hmono ℓ hℓ)
    have hpt_two : 2 * Sb.card ≤ ∑ q ∈ Sb, (L₂.filter fun ℓ ↦ q ∈ ℓ).card := by
      calc 2 * Sb.card = ∑ _q ∈ Sb, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ q ∈ Sb, (L₂.filter fun ℓ ↦ q ∈ ℓ).card := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne12, hq1_in, hq2_in⟩ :=
            exists_two_convexHullBoundaryLines_through hconv hC3 (hSb_C hq)
          have hsub2 : ({ℓ₁, ℓ₂} : Finset (AffineSubspace ℝ Plane)) ⊆
              L₂.filter (fun ℓ ↦ q ∈ ℓ) := by
            intro ℓ hℓ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
            rcases hℓ with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hℓ₁, hq1_in⟩
            · exact Finset.mem_filter.mpr ⟨hℓ₂, hq2_in⟩
          calc 2 = ({ℓ₁, ℓ₂} : Finset (AffineSubspace ℝ Plane)).card :=
                (Finset.card_pair hne12).symm
            _ ≤ (L₂.filter fun ℓ ↦ q ∈ ℓ).card := Finset.card_le_card hsub2
    have hdouble_count :
        ∑ q ∈ Sb, (L₂.filter fun ℓ ↦ q ∈ ℓ).card =
          ∑ ℓ ∈ L₂, (Sb.filter fun q ↦ q ∈ ℓ).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hsum_L2 :
        (∑ ℓ ∈ L₂, (Sb.filter fun q ↦ q ∈ ℓ).card) +
          2 * totalLinePotential L₂ (f.apply M) ≤
        2 * totalLinePotential L₂ M := by
      rw [totalLinePotential_sum_eq, totalLinePotential_sum_eq, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hline_inc
    change totalLinePotential L₂ (f.apply M) + Sb.card ≤ totalLinePotential L₂ M
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSb_ne, Finset.card_empty, add_zero]
    rw [totalLinePotential_sum_eq, totalLinePotential_sum_eq]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    by_cases hC3 : 3 ≤ C.card
    · rcases (mem_convexHullBoundaryLines_iff hC3).mp hℓ with ⟨u, v, hbnd, rfl⟩
      exact ha.linePotential_apply_le (isConvexHullBoundaryPair_iff.mp hbnd).2.2.1
    · rw [convexHullBoundaryLines_eq_empty_of_lt (not_le.mp hC3)] at hℓ
      exact absurd hℓ (Finset.notMem_empty _)

/-- **Combined Near-Convex Potential Drop (`main.tex:185-220`)**: for `P` in affine general
position, `C ⊆ P` in convex position, a monochromatic matching `M` on `P`, and any flip `f`
applicable to `M`, `Φ(f(M)) + 1 ≤ Φ(M)` where `Φ(N) = crossingPotential N +
totalLinePotential (nearConvexLines P C) N`. -/
theorem nearConvexPotential_step_drop {P C : Finset Plane} {n : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hC_sub : C ⊆ P)
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition C)
    {M : Multiset (Sym2 Plane)} (hmm : IsMonochromaticMatchingOn P n M)
    {f : Flip} (ha : f.Applicable P M) :
    (crossingPotential (f.apply M) + totalLinePotential (nearConvexLines P C) (f.apply M)) + 1 ≤
      crossingPotential M + totalLinePotential (nearConvexLines P C) M := by
  classical
  rcases flip_isValidOn_iff.mp (flip_applicable_iff.mp ha).1 with
    ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
  obtain ⟨px, hpx1, hpx2, _⟩ := hcr.exists_inter_openSegment
  rw [segOpen_mk] at hpx1 hpx2
  let P_rem := P \ {p₁, p₂, p₃, p₄}
  let Q₁ := P_rem.filter fun q ↦ InOpenTriangle p₁ px p₄ q
  let Q₂ := P_rem.filter fun q ↦ InOpenTriangle p₂ px p₃ q
  let Q := Q₁ ∪ Q₂
  have hQ_sub : Q ⊆ P \ {p₁, p₂, p₃, p₄} :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hQ_def : ∀ w ∈ P, w ∉ ({p₁, p₂, p₃, p₄} : Finset Plane) →
      (InOpenTriangle p₁ px p₄ w ∨ InOpenTriangle p₂ px p₃ w) → w ∈ Q := by
    intro w hwP hw4 htri
    have hw_rem : w ∈ P_rem := Finset.mem_sdiff.mpr ⟨hwP, hw4⟩
    rcases htri with h1 | h2
    · exact Finset.mem_union_left Q₂ (Finset.mem_filter.mpr ⟨hw_rem, h1⟩)
    · exact Finset.mem_union_right Q₁ (Finset.mem_filter.mpr ⟨hw_rem, h2⟩)
  have hcross_step := crossingPotential_apply_le_add_triangle_points hgp hmm ha
    hp₁ hp₂ hp₃ hp₄ hcr hs1 hs2 hs1' hs2' hpx1 hpx2 Q hQ_sub hQ_def
  let Q₁b := Q₁.filter fun q ↦ q ∈ C ∧ p₁ ∈ C ∧ p₄ ∈ C
  let Q₁a := Q₁.filter fun q ↦ ¬ (q ∈ C ∧ p₁ ∈ C ∧ p₄ ∈ C)
  let Q₂b := Q₂.filter fun q ↦ q ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C
  let Q₂a := Q₂.filter fun q ↦ ¬ (q ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C)
  have hQ_card_le : Q.card ≤ Q₁a.card + Q₂a.card + Q₁b.card + Q₂b.card := by
    have h1 : Q₁ ⊆ Q₁b ∪ Q₁a := fun q hq ↦ by
      by_cases hc : q ∈ C ∧ p₁ ∈ C ∧ p₄ ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hc⟩)
    have h2 : Q₂ ⊆ Q₂b ∪ Q₂a := fun q hq ↦ by
      by_cases hc : q ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hc⟩)
    have hc1 : Q₁.card ≤ Q₁b.card + Q₁a.card :=
      (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have hc2 : Q₂.card ≤ Q₂b.card + Q₂a.card :=
      (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    have hU : Q.card ≤ Q₁.card + Q₂.card := Finset.card_union_le Q₁ Q₂
    omega
  let L₁ := nonConvexIncidentLines P C
  let L₂ := convexHullBoundaryLines C
  have hdisj_L : Disjoint L₁ L₂ :=
    disjoint_nonConvexIncidentLines_convexHullBoundaryLines hgp hC_sub
  have htot_split : ∀ N : Multiset (Sym2 Plane),
      totalLinePotential (nearConvexLines P C) N =
        totalLinePotential L₁ N + totalLinePotential L₂ N := by
    intro N
    have heq : nearConvexLines P C = L₁ ∪ L₂ := by
      unfold nearConvexLines; congr!
    rw [heq, totalLinePotential_union_disjoint hdisj_L]
  have hL₁_drop :
      totalLinePotential L₁ (f.apply M) + Q₁a.card + Q₂a.card ≤ totalLinePotential L₁ M := by
    let line₁ : Plane → AffineSubspace ℝ Plane :=
      fun q ↦ if q ∉ C ∨ p₁ ∉ C then line[ℝ, q, p₁] else line[ℝ, q, p₄]
    let line₂ : Plane → AffineSubspace ℝ Plane :=
      fun q ↦ if q ∉ C ∨ p₂ ∉ C then line[ℝ, q, p₂] else line[ℝ, q, p₃]
    have h1_spec : ∀ q ∈ Q₁a,
        line₁ q ∈ L₁ ∧
          linePotential (line₁ q) (f.apply M) + 1 = linePotential (line₁ q) M ∧
          (∃ r ∈ ({p₁, p₄} : Finset Plane), line₁ q = line[ℝ, q, r]) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqQ1, hnotC⟩
      rcases Finset.mem_filter.mp hqQ1 with ⟨hq_rem, hq_tri⟩
      rcases Finset.mem_sdiff.mp hq_rem with ⟨hqP, hq_not4⟩
      have hq1 : q ≠ p₁ := fun h ↦ hq_not4 (by simp [h])
      have hq4 : q ≠ p₄ := fun h ↦ hq_not4 (by simp [h])
      have hcrit := critical_drop_of_inOpenTriangle hgp hp₁ hp₄ hqP hcr hpx1 hpx2
        hq_tri hq1 hq4 ha hs1 hs2 hs1' hs2'
      dsimp [line₁]
      split_ifs with hc
      · exact ⟨mem_nonConvexIncidentLines_iff.mpr ⟨q, hqP, p₁, hp₁, hq1, hc, rfl⟩,
          hcrit.1, p₁, by simp, rfl⟩
      · have hp4_notC : p₄ ∉ C := fun hp4C ↦ hnotC ⟨by tauto, by tauto, hp4C⟩
        exact ⟨mem_nonConvexIncidentLines_iff.mpr
            ⟨q, hqP, p₄, hp₄, hq4, Or.inr hp4_notC, rfl⟩,
          hcrit.2, p₄, by simp, rfl⟩
    have h2_spec : ∀ q ∈ Q₂a,
        line₂ q ∈ L₁ ∧
          linePotential (line₂ q) (f.apply M) + 1 = linePotential (line₂ q) M ∧
          (∃ r ∈ ({p₂, p₃} : Finset Plane), line₂ q = line[ℝ, q, r]) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqQ2, hnotC⟩
      rcases Finset.mem_filter.mp hqQ2 with ⟨hq_rem, hq_tri⟩
      rcases Finset.mem_sdiff.mp hq_rem with ⟨hqP, hq_not4⟩
      have hq2 : q ≠ p₂ := fun h ↦ hq_not4 (by simp [h])
      have hq3 : q ≠ p₃ := fun h ↦ hq_not4 (by simp [h])
      let f_sym : Flip := ⟨s(p₂, p₄), s(p₁, p₃), s(p₂, p₃), s(p₁, p₄)⟩
      have ha_sym : f_sym.Applicable P M := by
        rcases flip_applicable_iff.mp ha with ⟨_, hm1, hm2⟩
        exact flip_applicable_iff.mpr ⟨flip_isValidOn_iff.mpr
          ⟨p₂, hp₂, p₁, hp₁, p₄, hp₄, p₃, hp₃, hcr.symm, rfl, rfl, rfl, rfl⟩,
          show s(p₂, p₄) ∈ M from hs2 ▸ hm2, show s(p₁, p₃) ∈ M from hs1 ▸ hm1⟩
      have happly_eq : ∀ ℓ, linePotential ℓ (f_sym.apply M) = linePotential ℓ (f.apply M) := by
        intro ℓ
        obtain ⟨R₁, hM₁, happ₁⟩ := ha.exists_decomp
        obtain ⟨R₂, hM₂, happ₂⟩ := ha_sym.exists_decomp
        have hR : R₁ = R₂ := by
          have heq : f_sym.s₁ ::ₘ f_sym.s₂ ::ₘ R₂ = f.s₂ ::ₘ f.s₁ ::ₘ R₂ :=
            congrArg₂ _ hs2.symm (congrArg₂ _ hs1.symm rfl)
          rw [heq, Multiset.cons_swap] at hM₂
          simpa using hM₁.symm.trans hM₂
        rw [happ₁, happ₂, ← hR, hs1', hs2']
        dsimp [f_sym]
        rw [Multiset.cons_swap]
      have hcrit := critical_drop_of_inOpenTriangle hgp hp₂ hp₃ hqP hcr.symm hpx2 hpx1
        hq_tri hq2 hq3 ha_sym rfl rfl rfl rfl
      rw [happly_eq, happly_eq] at hcrit
      dsimp [line₂]
      split_ifs with hc
      · exact ⟨mem_nonConvexIncidentLines_iff.mpr ⟨q, hqP, p₂, hp₂, hq2, hc, rfl⟩,
          hcrit.1, p₂, by simp, rfl⟩
      · have hp3_notC : p₃ ∉ C := fun hp3C ↦ hnotC ⟨by tauto, by tauto, hp3C⟩
        exact ⟨mem_nonConvexIncidentLines_iff.mpr
            ⟨q, hqP, p₃, hp₃, hq3, Or.inr hp3_notC, rfl⟩,
          hcrit.2, p₃, by simp, rfl⟩
    have hinj1 : Set.InjOn line₁ (Q₁a : Set Plane) := by
      intro a ha b hb hab
      rcases (h1_spec a ha).2.2 with ⟨ra, hra, hla⟩
      rcases (h1_spec b hb).2.2 with ⟨rb, hrb, hlb⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 with
        ⟨haP, ha4⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 with
        ⟨hbP, hb4⟩
      have hraP : ra ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hra
        rcases hra with rfl | rfl <;> assumption
      have hrbP : rb ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrb
        rcases hrb with rfl | rfl <;> assumption
      have ha_ne_ra : a ≠ ra := fun h ↦ ha4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hra ⊢; tauto)
      have hb_ne_rb : b ≠ rb := fun h ↦ hb4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hrb ⊢; tauto)
      have ha_ne_rb : a ≠ rb := fun h ↦ ha4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hrb ⊢; tauto)
      rw [hla, hlb] at hab
      have hsym := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
        haP hraP hbP hrbP ha_ne_ra hb_ne_rb).mp hab
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h ha_ne_rb
    have hinj2 : Set.InjOn line₂ (Q₂a : Set Plane) := by
      intro a ha b hb hab
      rcases (h2_spec a ha).2.2 with ⟨ra, hra, hla⟩
      rcases (h2_spec b hb).2.2 with ⟨rb, hrb, hlb⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 with
        ⟨haP, ha4⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 with
        ⟨hbP, hb4⟩
      have hraP : ra ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hra
        rcases hra with rfl | rfl <;> assumption
      have hrbP : rb ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrb
        rcases hrb with rfl | rfl <;> assumption
      have ha_ne_ra : a ≠ ra := fun h ↦ ha4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hra ⊢; tauto)
      have hb_ne_rb : b ≠ rb := fun h ↦ hb4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hrb ⊢; tauto)
      have ha_ne_rb : a ≠ rb := fun h ↦ ha4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hrb ⊢; tauto)
      rw [hla, hlb] at hab
      have hsym := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
        haP hraP hbP hrbP ha_ne_ra hb_ne_rb).mp hab
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h ha_ne_rb
    have hdisj12 : Disjoint (Q₁a.image line₁) (Q₂a.image line₂) := by
      rw [Finset.disjoint_left]
      intro ℓ hℓ1 hℓ2
      rcases Finset.mem_image.mp hℓ1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hℓ2 with ⟨b, hb, heq⟩
      rcases (h1_spec a ha).2.2 with ⟨ra, hra, hla⟩
      rcases (h2_spec b hb).2.2 with ⟨rb, hrb, hlb⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 with
        ⟨haP, ha4⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 with
        ⟨hbP, hb4⟩
      have hraP : ra ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hra
        rcases hra with rfl | rfl <;> assumption
      have hrbP : rb ∈ P := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrb
        rcases hrb with rfl | rfl <;> assumption
      have ha_ne_ra : a ≠ ra := fun h ↦ ha4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hra ⊢; tauto)
      have hb_ne_rb : b ≠ rb := fun h ↦ hb4 (by
        subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hrb ⊢; tauto)
      rw [hla, hlb] at heq
      have hsym := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
        hbP hrbP haP hraP hb_ne_rb ha_ne_ra).mp heq
      rw [Sym2.eq_iff] at hsym
      rcases hcr.pairwise_ne with ⟨hp13, hp24, hp12, _, _, hp34⟩
      rcases hsym with ⟨_, hr_eq⟩ | ⟨hb_ra, _⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hra hrb
        rcases hra with rfl | rfl <;> rcases hrb with rfl | rfl
        · exact hp12 hr_eq.symm
        · exact hp13 hr_eq.symm
        · exact hp24 hr_eq
        · exact hp34 hr_eq
      · exact hb4 (by
          subst hb_ra; simp only [Finset.mem_insert, Finset.mem_singleton] at hra ⊢; tauto)
    let L₁_act := Q₁a.image line₁ ∪ Q₂a.image line₂
    have hL₁_sub : L₁_act ⊆ L₁ := by
      intro ℓ hℓ
      rcases Finset.mem_union.mp hℓ with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩; exact (h1_spec q hq).1
      · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩; exact (h2_spec q hq).1
    have hact_card : L₁_act.card = Q₁a.card + Q₂a.card := by
      rw [Finset.card_union_of_disjoint hdisj12,
        Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
    have hact_drop : ∀ ℓ ∈ L₁_act, linePotential ℓ (f.apply M) + 1 ≤ linePotential ℓ M := by
      intro ℓ hℓ
      rcases Finset.mem_union.mp hℓ with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨q, hq, rfl⟩; exact ((h1_spec q hq).2.1).le
      · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩; exact ((h2_spec q hq).2.1).le
    have hrest_mono : ∀ ℓ ∈ L₁ \ L₁_act, linePotential ℓ (f.apply M) ≤ linePotential ℓ M := by
      intro ℓ hℓ
      rcases mem_nonConvexIncidentLines_iff.mp (Finset.mem_sdiff.mp hℓ).1 with
        ⟨u, _, v, _, huv, _, rfl⟩
      exact ha.linePotential_apply_le huv
    have hsplit_sum : ∀ N : Multiset (Sym2 Plane),
        totalLinePotential L₁ N =
          (∑ ℓ ∈ L₁_act, linePotential ℓ N) + (∑ ℓ ∈ L₁ \ L₁_act, linePotential ℓ N) := by
      intro N
      rw [totalLinePotential_sum_eq, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hL₁_sub]
    rw [hsplit_sum (f.apply M), hsplit_sum M]
    have hs1_le : (∑ ℓ ∈ L₁_act, linePotential ℓ (f.apply M)) + L₁_act.card ≤
        ∑ ℓ ∈ L₁_act, linePotential ℓ M := by
      calc (∑ ℓ ∈ L₁_act, linePotential ℓ (f.apply M)) + L₁_act.card
          = ∑ ℓ ∈ L₁_act, (linePotential ℓ (f.apply M) + 1) := by
              rw [Finset.sum_add_distrib]; simp
        _ ≤ ∑ ℓ ∈ L₁_act, linePotential ℓ M := Finset.sum_le_sum hact_drop
    have hs2_le : ∑ ℓ ∈ L₁ \ L₁_act, linePotential ℓ (f.apply M) ≤
        ∑ ℓ ∈ L₁ \ L₁_act, linePotential ℓ M := Finset.sum_le_sum hrest_mono
    omega
  have hL₂_drop :
      totalLinePotential L₂ (f.apply M) + Q₁b.card + Q₂b.card ≤ totalLinePotential L₂ M := by
    by_cases h1b : Q₁b.Nonempty
    · obtain ⟨q₀, hq₀⟩ := h1b
      rcases Finset.mem_filter.mp hq₀ with ⟨hq₀_Q1, hq₀C, hp₁C, hp₄C⟩
      rcases Finset.mem_filter.mp hq₀_Q1 with ⟨hq₀_rem, hq₀_tri⟩
      have hq₀_not4 := (Finset.mem_sdiff.mp hq₀_rem).2
      have hnot23 := notMem_convex_of_inOpenTriangle hconv hpx1 hpx2 hq₀_tri hq₀C hp₁C hp₄C
        (fun h ↦ hq₀_not4 (by simp [h])) (fun h ↦ hq₀_not4 (by simp [h]))
        (fun h ↦ hq₀_not4 (by simp [h])) (fun h ↦ hq₀_not4 (by simp [h]))
      have hQ₂b_empty : Q₂b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact hnot23.1 (Finset.mem_filter.mp hq).2.2.1
      rw [hQ₂b_empty, Finset.card_empty, add_zero]
      exact boundaryLines_drop_of_inOpenTriangle hconv hcr hpx1 hpx2 hp₁C hp₄C ha
        hs1 hs2 hs1' hs2' Q₁b
        (fun q hq ↦ (Finset.mem_filter.mp hq).2.1)
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqQ1, _⟩
          rcases Finset.mem_filter.mp hqQ1 with ⟨hq_rem, htri⟩
          have hn4 := (Finset.mem_sdiff.mp hq_rem).2
          exact ⟨htri, fun h ↦ hn4 (by simp [h]), fun h ↦ hn4 (by simp [h])⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1b, Finset.card_empty, add_zero]
      by_cases h2b : Q₂b.Nonempty
      · obtain ⟨q₀, hq₀⟩ := h2b
        rcases Finset.mem_filter.mp hq₀ with ⟨_, _, hp₂C, hp₃C⟩
        let f_sym : Flip := ⟨s(p₂, p₄), s(p₁, p₃), s(p₂, p₃), s(p₁, p₄)⟩
        have ha_sym : f_sym.Applicable P M := by
          rcases flip_applicable_iff.mp ha with ⟨_, hm1, hm2⟩
          exact flip_applicable_iff.mpr ⟨flip_isValidOn_iff.mpr
            ⟨p₂, hp₂, p₁, hp₁, p₄, hp₄, p₃, hp₃, hcr.symm, rfl, rfl, rfl, rfl⟩,
            show s(p₂, p₄) ∈ M from hs2 ▸ hm2, show s(p₁, p₃) ∈ M from hs1 ▸ hm1⟩
        have happly_L2 : totalLinePotential L₂ (f_sym.apply M) =
            totalLinePotential L₂ (f.apply M) := by
          obtain ⟨R₁, hM₁, happ₁⟩ := ha.exists_decomp
          obtain ⟨R₂, hM₂, happ₂⟩ := ha_sym.exists_decomp
          have hR : R₁ = R₂ := by
            have heq : f_sym.s₁ ::ₘ f_sym.s₂ ::ₘ R₂ = f.s₂ ::ₘ f.s₁ ::ₘ R₂ :=
              congrArg₂ _ hs2.symm (congrArg₂ _ hs1.symm rfl)
            rw [heq, Multiset.cons_swap] at hM₂
            simpa using hM₁.symm.trans hM₂
          rw [totalLinePotential_sum_eq, totalLinePotential_sum_eq]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [happ₁, happ₂, ← hR, hs1', hs2']
          dsimp [f_sym]
          rw [Multiset.cons_swap]
        rw [← happly_L2]
        exact boundaryLines_drop_of_inOpenTriangle hconv hcr.symm hpx2 hpx1 hp₂C hp₃C ha_sym
          rfl rfl rfl rfl Q₂b
          (fun q hq ↦ (Finset.mem_filter.mp hq).2.1)
          (fun q hq ↦ by
            rcases Finset.mem_filter.mp hq with ⟨hqQ2, _⟩
            rcases Finset.mem_filter.mp hqQ2 with ⟨hq_rem, htri⟩
            have hn4 := (Finset.mem_sdiff.mp hq_rem).2
            exact ⟨htri, fun h ↦ hn4 (by simp [h]), fun h ↦ hn4 (by simp [h])⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h2b, Finset.card_empty, add_zero]
        rw [totalLinePotential_sum_eq, totalLinePotential_sum_eq]
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        dsimp only [L₂] at hℓ
        by_cases hC3 : 3 ≤ C.card
        · rcases (mem_convexHullBoundaryLines_iff hC3).mp hℓ with ⟨u, v, hbnd, rfl⟩
          exact ha.linePotential_apply_le (isConvexHullBoundaryPair_iff.mp hbnd).2.2.1
        · rw [convexHullBoundaryLines_eq_empty_of_lt (not_le.mp hC3)] at hℓ
          exact absurd hℓ (Finset.notMem_empty _)
  rw [htot_split (f.apply M), htot_split M]
  omega

/-! ### Convex Bound, Near-Convex Theorem 3.1, Boundary Counterexample, and Witness -/

/-- **Convex-Position Monochromatic Matching Bound (`main.tex:71, 177`)**: if `P` is in convex
position, every monochromatic-matching flip sequence on `P` with `n` segments has length at most
`n.choose 2` (as `crossingPotential` strictly decreases at every flip). -/
theorem convex_monochromaticMatching_flipSeq_le_choose_two {P : Finset Plane} {n m : ℕ}
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition P)
    (seq : FlipSequence P m)
    (hst : ∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) :
    m ≤ n.choose 2 := by
  classical
  have hgp := isInConvexPosition_inAffineGeneralPosition hconv
  have hstep : ∀ i : Fin m,
      crossingPotential (seq.states i.succ) + 1 ≤ crossingPotential (seq.states i.castSucc) := by
    intro i
    rw [seq.step_eq i]
    have ha := seq.applicable i
    rcases flip_isValidOn_iff.mp (flip_applicable_iff.mp ha).1 with
      ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
    obtain ⟨px, hpx1, hpx2, _⟩ := hcr.exists_inter_openSegment
    rw [segOpen_mk] at hpx1 hpx2
    have hQ_empty : ∀ w ∈ P, w ∉ ({p₁, p₂, p₃, p₄} : Finset Plane) →
        (InOpenTriangle p₁ px p₄ w ∨ InOpenTriangle p₂ px p₃ w) → w ∈ (∅ : Finset Plane) := by
      intro w hwP hw4 htri
      exfalso
      rcases htri with h1 | h2
      · exact (notMem_convex_of_inOpenTriangle hconv hpx1 hpx2 h1 hwP hp₁ hp₄
          (fun h ↦ hw4 (by simp [h])) (fun h ↦ hw4 (by simp [h]))
          (fun h ↦ hw4 (by simp [h])) (fun h ↦ hw4 (by simp [h]))).1 hp₂
      · exact (notMem_convex_of_inOpenTriangle hconv hpx2 hpx1 h2 hwP hp₂ hp₃
          (fun h ↦ hw4 (by simp [h])) (fun h ↦ hw4 (by simp [h]))
          (fun h ↦ hw4 (by simp [h])) (fun h ↦ hw4 (by simp [h]))).1 hp₁
    simpa using crossingPotential_apply_le_add_triangle_points hgp (hst i.castSucc) ha
      hp₁ hp₂ hp₃ hp₄ hcr hs1 hs2 hs1' hs2' hpx1 hpx2 ∅ (Finset.empty_subset _) hQ_empty
  have htel : m + crossingPotential (seq.states (Fin.last m)) ≤
      crossingPotential (seq.states 0) := by
    have haux : ∀ k : ℕ, (hk : k ≤ m) →
        k + crossingPotential (seq.states ⟨k, Nat.lt_succ_of_le hk⟩) ≤
          crossingPotential (seq.states 0) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have ih' := ih hk_lt.le
        have hst_k := hstep ⟨k, hk_lt⟩
        change crossingPotential (seq.states ⟨k + 1, _⟩) + 1 ≤
          crossingPotential (seq.states ⟨k, _⟩) at hst_k
        omega
    exact haux m le_rfl
  have hcard0 : (seq.states 0).card = n :=
    (isMultigraphOn_iff.mp (isMonochromaticMatchingOn_iff.mp (hst 0)).1).1
  have hmax : crossingPotential (seq.states 0) ≤ n.choose 2 :=
    hcard0 ▸ crossingPotential_le_choose_two (seq.states 0)
  omega

/-- **Unified Near-Convex Bound for all `t ≥ 0` (`main.tex:171-187`)**: if `P` is in affine general
position and all except at most `t` points of `P` lie in a convex-position subset `C ⊆ P`, then
every monochromatic-matching flip sequence on `P` with `n` segments has length
`m ≤ (2 * t + 3) * n ^ 2`. -/
theorem nearConvex_monochromaticMatching_flipSeq_le {P C : Finset Plane} {n t m : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hC_sub : C ⊆ P)
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition C)
    (ht : (P \ C).card ≤ t)
    (seq : FlipSequence P m)
    (hst : ∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) :
    m ≤ (2 * t + 3) * n ^ 2 := by
  let Φ : Fin (m + 1) → ℕ := fun k ↦
    crossingPotential (seq.states k) +
      totalLinePotential (nearConvexLines P C) (seq.states k)
  have hstep : ∀ i : Fin m, Φ i.succ + 1 ≤ Φ i.castSucc := by
    intro i
    dsimp [Φ]
    rw [seq.step_eq i]
    exact nearConvexPotential_step_drop hgp hC_sub hconv (hst i.castSucc) (seq.applicable i)
  have htel : m + Φ (Fin.last m) ≤ Φ 0 := by
    have haux : ∀ k : ℕ, (hk : k ≤ m) → k + Φ ⟨k, Nat.lt_succ_of_le hk⟩ ≤ Φ 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have ih' := ih hk_lt.le
        have hst_k := hstep ⟨k, hk_lt⟩
        change Φ ⟨k + 1, _⟩ + 1 ≤ Φ ⟨k, _⟩ at hst_k
        omega
    exact haux m le_rfl
  rcases isMonochromaticMatchingOn_iff.mp (hst 0) with ⟨hmg0, hPcard, _⟩
  have hM0_card : (seq.states 0).card = n := (isMultigraphOn_iff.mp hmg0).1
  have hΦX : crossingPotential (seq.states 0) ≤ n ^ 2 := by
    have h1 : crossingPotential (seq.states 0) ≤ n.choose 2 :=
      hM0_card ▸ crossingPotential_le_choose_two (seq.states 0)
    have h2 : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      have hmul : n * (n - 1) ≤ 2 * n ^ 2 := by
        calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          _ ≤ 2 * (n * n) := Nat.le_mul_of_pos_left _ two_pos
          _ = 2 * n ^ 2 := by ring
      exact Nat.div_le_of_le_mul hmul
    exact h1.trans h2
  have hL_card : (nearConvexLines P C).card ≤ (2 * t + 2) * n := by
    classical
    have hU : (nearConvexLines P C).card ≤
        (nonConvexIncidentLines P C).card + (convexHullBoundaryLines C).card := by
      unfold nearConvexLines
      exact (Finset.card_union_le _ _).trans (le_of_eq (by congr!))
    have h1 : (nonConvexIncidentLines P C).card ≤ 2 * t * n := by
      calc (nonConvexIncidentLines P C).card
          ≤ (P \ C).card * P.card := card_nonConvexIncidentLines_le P C
        _ ≤ t * (2 * n) := Nat.mul_le_mul ht hPcard.le
        _ = 2 * t * n := by ring
    have h2 : (convexHullBoundaryLines C).card ≤ 2 * n := by
      calc (convexHullBoundaryLines C).card
          ≤ C.card := card_convexHullBoundaryLines_le C
        _ ≤ P.card := Finset.card_le_card hC_sub
        _ = 2 * n := hPcard
    calc (nearConvexLines P C).card
        ≤ 2 * t * n + 2 * n := hU.trans (Nat.add_le_add h1 h2)
      _ = (2 * t + 2) * n := by ring
  have hΦL : totalLinePotential (nearConvexLines P C) (seq.states 0) ≤ (2 * t + 2) * n ^ 2 := by
    calc totalLinePotential (nearConvexLines P C) (seq.states 0)
        ≤ (nearConvexLines P C).card * (seq.states 0).card := totalLinePotential_le _ _
      _ ≤ ((2 * t + 2) * n) * n := by
          rw [hM0_card]; exact Nat.mul_le_mul_right n hL_card
      _ = (2 * t + 2) * n ^ 2 := by ring
  have hΦ0 : Φ 0 ≤ (2 * t + 3) * n ^ 2 := by
    dsimp [Φ]
    calc crossingPotential (seq.states 0) +
          totalLinePotential (nearConvexLines P C) (seq.states 0)
        ≤ n ^ 2 + (2 * t + 2) * n ^ 2 := Nat.add_le_add hΦX hΦL
      _ = (2 * t + 3) * n ^ 2 := by ring
  omega

/-- **Theorem 3.1 (`thm:ConvexToGeneralBis`, `main.tex:171-174`, explicit constant `c = 5`)**:
in the monochromatic matching version with `n` segments, if `1 ≤ t` and all except at most `t`
points of `P` are in convex position, then every flip sequence has length `m ≤ 5 * t * n ^ 2`. -/
theorem thm_convexToGeneralBis {P C : Finset Plane} {n t m : ℕ}
    (ht_pos : 1 ≤ t)
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hC_sub : C ⊆ P)
    (hconv : _root_.EuclideanGeometry.IsInConvexPosition C)
    (ht : (P \ C).card ≤ t)
    (seq : FlipSequence P m)
    (hst : ∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) :
    m ≤ 5 * t * n ^ 2 := by
  have h := nearConvex_monochromaticMatching_flipSeq_le hgp hC_sub hconv ht seq hst
  have hcoef : 2 * t + 3 ≤ 5 * t := by omega
  exact h.trans (Nat.mul_le_mul_right (n ^ 2) hcoef)

/-- **Theorem 3.1 (`thm:ConvexToGeneralBis`, `main.tex:171-174`, uniform `O(t n²)` form)**:
there exists an absolute constant `c : ℕ` such that for all `P, C, n, t ≥ 1, m` and every
monochromatic-matching flip sequence `seq : FlipSequence P m` where `(P \ C).card ≤ t` and `C ⊆ P`
is in convex position, `m ≤ c * t * n ^ 2`. -/
theorem thm_convexToGeneralBis_bigO :
    ∃ c : ℕ, ∀ {P C : Finset Plane} {n t m : ℕ},
      1 ≤ t →
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      C ⊆ P →
      _root_.EuclideanGeometry.IsInConvexPosition C →
      (P \ C).card ≤ t →
      ∀ (seq : FlipSequence P m),
        (∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) →
        m ≤ c * t * n ^ 2 :=
  ⟨5, fun ht_pos hgp hC_sub hconv ht seq hst ↦
    thm_convexToGeneralBis ht_pos hgp hC_sub hconv ht seq hst⟩

/-- **Boundary Counterexample at `t = 0` (`README.md ## Formalization Notes`)**: the literal
bound `m ≤ c * t * n ^ 2` cannot hold at `t = 0` (when all points of `P` are in convex position),
because `c * 0 * n ^ 2 = 0` whereas on the unit square (`n = 2`, `4` convex-position vertices) a
valid monochromatic-matching flip sequence of length `m = 1` exists. -/
theorem not_nearConvex_bound_at_t_zero :
    ¬ ∃ c : ℕ, ∀ (P C : Finset Plane) (n m : ℕ) (seq : FlipSequence P m),
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      C ⊆ P →
      _root_.EuclideanGeometry.IsInConvexPosition C →
      (P \ C).card ≤ 0 →
      (∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) →
      m ≤ c * 0 * n ^ 2 := by
  classical
  rintro ⟨c, hc⟩
  let p₁ : Plane := pt2 0 0
  let p₂ : Plane := pt2 1 0
  let p₃ : Plane := pt2 1 1
  let p₄ : Plane := pt2 0 1
  let P : Finset Plane := {p₁, p₂, p₃, p₄}
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₁, p₂] at this
  have hp13 : p₁ ≠ p₃ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₁, p₃] at this
  have hp14 : p₁ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 1) h; norm_num [p₁, p₄] at this
  have hp23 : p₂ ≠ p₃ := fun h ↦ by have := congrArg (fun q ↦ q 1) h; norm_num [p₂, p₃] at this
  have hp24 : p₂ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₂, p₄] at this
  have hp34 : p₃ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₃, p₄] at this
  have hPcard : P.card = 4 := by
    dsimp [P]
    rw [Finset.card_insert_of_notMem (by simp [hp12, hp13, hp14]),
      Finset.card_insert_of_notMem (by simp [hp23, hp24]),
      Finset.card_pair hp34]
  have hconv : _root_.EuclideanGeometry.IsInConvexPosition P := by
    rw [_root_.EuclideanGeometry.isInConvexPosition_iff]
    intro x hxP hx_ch
    have hsep : ∀ (a b : ℝ) (pt : Plane),
        (∀ y ∈ (P : Set Plane) \ {pt}, a * y 0 + b * y 1 < a * pt 0 + b * pt 1) →
        pt ∉ convexHull ℝ ((P : Set Plane) \ {pt}) := by
      intro a b pt hlt hc_mem
      let H : Set Plane := { y | a * y 0 + b * y 1 < a * pt 0 + b * pt 1 }
      have hconvH : Convex ℝ H := by
        intro u hu v hv α β hα hβ hαβ
        change a * _ + b * _ < _ at hu hv ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hlin : α * (a * pt 0 + b * pt 1) + β * (a * pt 0 + b * pt 1) =
            a * pt 0 + b * pt 1 := by
          calc _ = (α + β) * (a * pt 0 + b * pt 1) := by ring
            _ = _ := by rw [hαβ, one_mul]
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hb1 : β = 1 := by linarith
          subst hb1; linarith
        · nlinarith [mul_lt_mul_of_pos_left hu hα_pos, mul_le_mul_of_nonneg_left hv.le hβ]
      have hinH : pt ∈ H :=
        convexHull_min (s := (P : Set Plane) \ {pt}) (t := H) (fun y hy ↦ hlt y hy) hconvH hc_mem
      exact lt_irrefl _ (Set.mem_ofPred_eq.mp hinH)
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl | rfl | rfl
    · refine hsep (-1) (-1) p₁ ?_ hx_ch
      rintro y ⟨hyP, hyne⟩
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyP
      rcases hyP with rfl | rfl | rfl | rfl
      · exact absurd rfl hyne
      all_goals norm_num [p₁, p₂, p₃, p₄]
    · refine hsep 1 (-1) p₂ ?_ hx_ch
      rintro y ⟨hyP, hyne⟩
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyP
      rcases hyP with rfl | rfl | rfl | rfl
      · norm_num [p₁, p₂]
      · exact absurd rfl hyne
      all_goals norm_num [p₂, p₃, p₄]
    · refine hsep 1 1 p₃ ?_ hx_ch
      rintro y ⟨hyP, hyne⟩
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyP
      rcases hyP with rfl | rfl | rfl | rfl
      · norm_num [p₁, p₃]
      · norm_num [p₂, p₃]
      · exact absurd rfl hyne
      · norm_num [p₃, p₄]
    · refine hsep (-1) 1 p₄ ?_ hx_ch
      rintro y ⟨hyP, hyne⟩
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hyP
      rcases hyP with rfl | rfl | rfl | rfl
      · norm_num [p₁, p₄]
      · norm_num [p₂, p₄]
      · norm_num [p₃, p₄]
      · exact absurd rfl hyne
  have hgp := isInConvexPosition_inAffineGeneralPosition hconv
  have hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄) := by
    rw [segmentsCross_iff_cross2D]
    simp only [p₁, p₂, p₃, p₄, sub_pt2, cross2D_pt2]
    norm_num
  let f : Flip := ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩
  let M₀ : Multiset (Sym2 Plane) := s(p₁, p₃) ::ₘ s(p₂, p₄) ::ₘ 0
  have hf_val : f.IsValidOn P :=
    flip_isValidOn_iff.mpr ⟨p₁, by simp [P], p₂, by simp [P], p₃, by simp [P], p₄, by simp [P],
      hcr, rfl, rfl, rfl, rfl⟩
  have ha0 : f.Applicable P M₀ :=
    flip_applicable_iff.mpr ⟨hf_val, Multiset.mem_cons_self _ _,
      Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
  let seq : FlipSequence P 1 :=
    { states := ![M₀, f.apply M₀]
      flips := fun _ ↦ f
      applicable := fun i ↦ by fin_cases i; exact ha0
      step_eq := fun i ↦ by fin_cases i; rfl }
  have hmm0 : IsMonochromaticMatchingOn P 2 M₀ := by
    refine isMonochromaticMatchingOn_iff.mpr ⟨isMultigraphOn_iff.mpr ⟨by simp [M₀], ?_⟩,
      hPcard, ?_⟩
    · intro s hs
      simp only [M₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hs
      rcases hs with rfl | rfl
      · exact validSeg_mk_iff.mpr ⟨hp13, by simp [P], by simp [P]⟩
      · exact validSeg_mk_iff.mpr ⟨hp24, by simp [P], by simp [P]⟩
    · intro v hv
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
      dsimp [M₀]
      rw [vertexDegree_cons, ← Multiset.cons_zero, vertexDegree_cons, vertexDegree_zero]
      simp only [Sym2.mem_iff]
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hp12, hp12.symm, hp13, hp13.symm, hp14, hp14.symm, hp23, hp23.symm,
          hp24, hp24.symm, hp34, hp34.symm]
  have hst : ∀ k : Fin 2, IsMonochromaticMatchingOn P 2 (seq.states k) := by
    intro k
    fin_cases k
    · exact hmm0
    · change IsMonochromaticMatchingOn P 2 (f.apply M₀)
      rcases isMonochromaticMatchingOn_iff.mp hmm0 with ⟨hmg0, _, hdeg0⟩
      rcases isMultigraphOn_iff.mp hmg0 with ⟨hc0, hv0⟩
      exact isMonochromaticMatchingOn_iff.mpr
        ⟨isMultigraphOn_iff.mpr ⟨ha0.card_apply.trans hc0, ha0.validSeg_apply hv0⟩,
          hPcard, fun v hv ↦ (ha0.vertexDegree_apply v).trans (hdeg0 v hv)⟩
  have hbound := hc P P 2 1 seq hgp (Finset.Subset.refl P) hconv (by simp) hst
  simp at hbound

/-- **Joint Non-Vacuity Witness for Theorem 3.1 (`n = 3, t = 1, m = 1`)**: there exist a `6`-point
set `P` in affine general position that is genuinely NOT in convex position (`¬ IsInConvexPosition
P`), a `5`-point convex-position subset `C ⊆ P` with `(P \ C).card = 1`, and a non-trivial
monochromatic-matching flip sequence `seq : FlipSequence P 1` satisfying every hypothesis of
`thm_convexToGeneralBis`. -/
theorem nearConvex_nonvacuity_witness :
    ∃ (P C : Finset Plane) (seq : FlipSequence P 1),
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) ∧
      ¬ _root_.EuclideanGeometry.IsInConvexPosition P ∧
      C ⊆ P ∧
      _root_.EuclideanGeometry.IsInConvexPosition C ∧
      (P \ C).card = 1 ∧
      ∀ k : Fin 2, IsMonochromaticMatchingOn P 3 (seq.states k) := by
  classical
  let c₁ : Plane := pt2 0 0
  let c₂ : Plane := pt2 4 0
  let c₃ : Plane := pt2 4 4
  let c₄ : Plane := pt2 2 5
  let c₅ : Plane := pt2 0 4
  let q : Plane := pt2 2 1
  let C : Finset Plane := {c₁, c₂, c₃, c₄, c₅}
  let P : Finset Plane := insert q C
  have hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane) := by
    rw [inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero]
    intro a ha b hb d hd hab had hbd
    simp only [P, C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hd
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | contradiction
      | (simp only [c₁, c₂, c₃, c₄, c₅, q, sub_pt2, cross2D_pt2]; norm_num)
  have hnot_convP : ¬ _root_.EuclideanGeometry.IsInConvexPosition P := by
    rw [_root_.EuclideanGeometry.isInConvexPosition_iff]
    intro hall
    apply hall q (by simp [P])
    have hconv_ch := convex_convexHull ℝ ((P : Set Plane) \ {q})
    have hm1 : c₁ ∈ convexHull ℝ ((P : Set Plane) \ {q}) := subset_convexHull ℝ _ ⟨by simp [P, C],
      fun h ↦ by have := congrArg (fun p ↦ p 0) h; norm_num [q, c₁] at this⟩
    have hm2 : c₂ ∈ convexHull ℝ ((P : Set Plane) \ {q}) := subset_convexHull ℝ _ ⟨by simp [P, C],
      fun h ↦ by have := congrArg (fun p ↦ p 0) h; norm_num [q, c₂] at this⟩
    have hm3 : c₃ ∈ convexHull ℝ ((P : Set Plane) \ {q}) := subset_convexHull ℝ _ ⟨by simp [P, C],
      fun h ↦ by have := congrArg (fun p ↦ p 0) h; norm_num [q, c₃] at this⟩
    have h23 : (1 / 2 : ℝ) • c₂ + (1 / 2 : ℝ) • c₃ ∈ convexHull ℝ ((P : Set Plane) \ {q}) :=
      hconv_ch hm2 hm3 (by norm_num) (by norm_num) (by norm_num)
    have hq_eq : q = (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • c₂ + (1 / 2 : ℝ) • c₃) := by
      ext i
      fin_cases i <;> simp [q, c₁, c₂, c₃] <;> norm_num
    have hmem : (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • c₂ + (1 / 2 : ℝ) • c₃) ∈
        convexHull ℝ ((P : Set Plane) \ {q}) :=
      @hconv_ch _ hm1 _ h23 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rwa [← hq_eq] at hmem
  have hconvC : _root_.EuclideanGeometry.IsInConvexPosition C := by
    rw [_root_.EuclideanGeometry.isInConvexPosition_iff]
    intro x hxC hx_ch
    have hsep : ∀ (a b : ℝ) (c : Plane),
        (∀ y ∈ (C : Set Plane) \ {c}, a * y 0 + b * y 1 < a * c 0 + b * c 1) →
        c ∉ convexHull ℝ ((C : Set Plane) \ {c}) := by
      intro a b c hlt hc_mem
      let H : Set Plane := { y | a * y 0 + b * y 1 < a * c 0 + b * c 1 }
      have hconvH : Convex ℝ H := by
        intro u hu v hv α β hα hβ hαβ
        change a * _ + b * _ < _ at hu hv ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hlin : α * (a * c 0 + b * c 1) + β * (a * c 0 + b * c 1) = a * c 0 + b * c 1 := by
          calc _ = (α + β) * (a * c 0 + b * c 1) := by ring
            _ = _ := by rw [hαβ, one_mul]
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hb1 : β = 1 := by linarith
          subst hb1; linarith
        · nlinarith [mul_lt_mul_of_pos_left hu hα_pos, mul_le_mul_of_nonneg_left hv.le hβ]
      have hinH : c ∈ H :=
        convexHull_min (s := (C : Set Plane) \ {c}) (t := H) (fun y hy ↦ hlt y hy) hconvH hc_mem
      exact lt_irrefl _ (Set.mem_ofPred_eq.mp hinH)
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hxC
    rcases hxC with rfl | rfl | rfl | rfl | rfl
    · refine hsep (-1) (-1) c₁ ?_ hx_ch
      rintro y ⟨hy, hyne⟩
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hyne
      all_goals norm_num [c₁, c₂, c₃, c₄, c₅]
    · refine hsep 1 (-1) c₂ ?_ hx_ch
      rintro y ⟨hy, hyne⟩
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · norm_num [c₁, c₂]
      · exact absurd rfl hyne
      all_goals norm_num [c₂, c₃, c₄, c₅]
    · refine hsep 2 1 c₃ ?_ hx_ch
      rintro y ⟨hy, hyne⟩
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · norm_num [c₁, c₃]
      · norm_num [c₂, c₃]
      · exact absurd rfl hyne
      all_goals norm_num [c₃, c₄, c₅]
    · refine hsep 0 1 c₄ ?_ hx_ch
      rintro y ⟨hy, hyne⟩
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · norm_num [c₁, c₄]
      · norm_num [c₂, c₄]
      · norm_num [c₃, c₄]
      · exact absurd rfl hyne
      · norm_num [c₄, c₅]
    · refine hsep (-2) 1 c₅ ?_ hx_ch
      rintro y ⟨hy, hyne⟩
      simp only [C, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · norm_num [c₁, c₅]
      · norm_num [c₂, c₅]
      · norm_num [c₃, c₅]
      · norm_num [c₄, c₅]
      · exact absurd rfl hyne
  have hpt_ne : ∀ {u v : Plane}, (u 0 ≠ v 0 ∨ u 1 ≠ v 1) → u ≠ v := by
    rintro u v (h0 | h1) heq
    · exact h0 (congrArg (fun p ↦ p 0) heq)
    · exact h1 (congrArg (fun p ↦ p 1) heq)
  have hne_pts : [q, c₁, c₂, c₃, c₄, c₅].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      apply hpt_ne <;> norm_num [q, c₁, c₂, c₃, c₄, c₅]
  have hq_notC : q ∉ C := by
    have := (List.nodup_cons.mp hne_pts).1
    simpa [C] using this
  have hCcard : C.card = 5 := by
    have hnd := (List.nodup_cons.mp hne_pts).2
    have hval : C = ([c₁, c₂, c₃, c₄, c₅]).toFinset := by simp [C]
    rw [hval, List.toFinset_card_of_nodup hnd]; rfl
  have hPcard : P.card = 6 := by
    dsimp [P]; rw [Finset.card_insert_of_notMem hq_notC, hCcard]
  have hsdiff : (P \ C).card = 1 := by
    have hsd : P \ C = {q} := by
      ext x; simp only [P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hq_notC⟩⟩
    rw [hsd, Finset.card_singleton]
  have hcr : SegmentsCross s(c₁, c₃) s(c₂, c₅) := by
    rw [segmentsCross_iff_cross2D]
    simp only [c₁, c₂, c₃, c₅, sub_pt2, cross2D_pt2]
    norm_num
  let f : Flip := ⟨s(c₁, c₃), s(c₂, c₅), s(c₁, c₅), s(c₂, c₃)⟩
  let M₀ : Multiset (Sym2 Plane) := s(c₁, c₃) ::ₘ s(c₂, c₅) ::ₘ s(q, c₄) ::ₘ 0
  have hf_val : f.IsValidOn P :=
    flip_isValidOn_iff.mpr
      ⟨c₁, by simp [P, C], c₂, by simp [P, C], c₃, by simp [P, C], c₅, by simp [P, C],
        hcr, rfl, rfl, rfl, rfl⟩
  have ha0 : f.Applicable P M₀ :=
    flip_applicable_iff.mpr ⟨hf_val, Multiset.mem_cons_self _ _,
      Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
  let seq : FlipSequence P 1 :=
    { states := ![M₀, f.apply M₀]
      flips := fun _ ↦ f
      applicable := fun i ↦ by fin_cases i; exact ha0
      step_eq := fun i ↦ by fin_cases i; rfl }
  have hmm0 : IsMonochromaticMatchingOn P 3 M₀ := by
    refine isMonochromaticMatchingOn_iff.mpr
      ⟨isMultigraphOn_iff.mpr ⟨by simp [M₀], ?_⟩, hPcard, ?_⟩
    · intro s hs
      simp only [M₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact validSeg_mk_iff.mpr ⟨hcr.pairwise_ne.1, by simp [P, C], by simp [P, C]⟩
      · exact validSeg_mk_iff.mpr ⟨hcr.pairwise_ne.2.1, by simp [P, C], by simp [P, C]⟩
      · refine validSeg_mk_iff.mpr ⟨fun h ↦ ?_, by simp [P], by simp [P, C]⟩
        have := congrArg (fun p ↦ p 1) h; norm_num [q, c₄] at this
    · intro v hv
      simp only [P, C, Finset.mem_insert, Finset.mem_singleton] at hv
      dsimp [M₀]
      rw [vertexDegree_cons, vertexDegree_cons, ← Multiset.cons_zero, vertexDegree_cons,
        vertexDegree_zero]
      simp only [Sym2.mem_iff, ext_fin_two]
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [q, c₁, c₂, c₃, c₄, c₅]
  refine ⟨P, C, seq, hgp, hnot_convP, Finset.subset_insert q C, hconvC, hsdiff, ?_⟩
  intro k
  fin_cases k
  · exact hmm0
  · change IsMonochromaticMatchingOn P 3 (f.apply M₀)
    rcases isMonochromaticMatchingOn_iff.mp hmm0 with ⟨hmg0, _, hdeg0⟩
    rcases isMultigraphOn_iff.mp hmg0 with ⟨hc0, hv0⟩
    exact isMonochromaticMatchingOn_iff.mpr
      ⟨isMultigraphOn_iff.mpr ⟨ha0.card_apply.trans hc0, ha0.validSeg_apply hv0⟩,
        hPcard, fun v hv ↦ (ha0.vertexDegree_apply v).trans (hdeg0 v hv)⟩

end Papers.arxiv_2210_12036
