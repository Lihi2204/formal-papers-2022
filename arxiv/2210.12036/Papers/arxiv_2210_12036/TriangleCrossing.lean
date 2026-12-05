module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "On the Longest Flip Sequence to Untangle Segments in the Plane",
   arXiv:2210.12036v2, https://arxiv.org/abs/2210.12036v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12036.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open-Triangle Crossing-Potential Change Bound (`arXiv:2210.12036`, §3)

Under standard Lean axioms, this module formalizes the geometric crossing-potential analysis of
Section 3 (`main.tex:176-210`) of Guilherme D. da Fonseca, Yan Gerard, and Bastien Rivier,
*"On the Longest Flip Sequence to Untangle Segments in the Plane"* (`arXiv:2210.12036`):

* `InOpenTriangle`: strict barycentric interior of an open planar triangle `△(a, b, c)`, together
  with `inOpenTriangle_iff` exposing its barycentric characterization.
* `crossingPotential_apply_le_add_triangle_points`: when a flip `f = (s(p₁, p₃), s(p₂, p₄) ↠
  s(p₁, p₄), s(p₂, p₃))` with diagonal intersection `px` is applied to a monochromatic matching `M`
  on a general-position planar point set `P`, any increase in `crossingPotential` is bounded by
  `Q.card - 1`, where `Q` collects the points of `P \ {p₁, p₂, p₃, p₄}` strictly inside
  `△(p₁, px, p₄) ∪ △(p₂, px, p₃)`.
-/

public section

open scoped Affine Sym2

namespace Papers.arxiv_2210_12036

open PaperLib PaperLib.EuclideanGeometry

/-! ### Open triangle interiors and segment-crossing helpers -/

/-- Point `q` lies strictly inside the open planar triangle `△(a, b, c)` (`main.tex:196, 213`). -/
def InOpenTriangle (a b c q : Plane) : Prop :=
  ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
    q = w₁ • a + w₂ • b + w₃ • c

/-- Barycentric characterization of `InOpenTriangle a b c q`. -/
theorem inOpenTriangle_iff {a b c q : Plane} :
    InOpenTriangle a b c q ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        q = w₁ • a + w₂ • b + w₃ • c := Iff.rfl

/-- If `openSegment ℝ u v` and `openSegment ℝ a b` share a point `z` and `u` does not lie on
`line[ℝ, a, b]` (`cross2D (b - a) (u - a) ≠ 0`), then `s(u, v)` and `s(a, b)` properly cross. -/
private theorem segmentsCross_of_openSegment_inter {u v a b z : Plane}
    (hcr_u : cross2D (b - a) (u - a) ≠ 0)
    (hzu : z ∈ openSegment ℝ u v) (hza : z ∈ openSegment ℝ a b) :
    SegmentsCross s(u, v) s(a, b) := by
  rw [openSegment_eq_image] at hzu hza
  rcases hzu with ⟨t, ⟨ht0, ht1⟩, htz⟩
  rcases hza with ⟨s, ⟨hs0, hs1⟩, hsz⟩
  dsimp only at htz hsz
  let du := cross2D (b - a) (u - a)
  let dv := cross2D (b - a) (v - a)
  have hcomb1 : (1 - t) * du + t * dv = 0 := by
    have hz1 : z - a = s • (b - a) := by
      rw [← hsz]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hz2 : z - a = (1 - t) • (u - a) + t • (v - a) := by
      rw [← htz]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h0 : cross2D (b - a) (z - a) = 0 := by
      rw [hz1, cross2D_smul_right, cross2D_self, mul_zero]
    rw [hz2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
    exact h0
  have hprod2 : du * dv < 0 := by
    have hdv : dv = -((1 - t) / t) * du := by field_simp [ht0.ne']; linarith
    rw [hdv]
    have hrat : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
    have hsq : 0 < du ^ 2 := sq_pos_of_ne_zero hcr_u
    nlinarith
  let ea := cross2D (v - u) (a - u)
  let eb := cross2D (v - u) (b - u)
  have hcomb2 : (1 - s) * ea + s * eb = 0 := by
    have hz1 : z - u = t • (v - u) := by
      rw [← htz]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hz2 : z - u = (1 - s) • (a - u) + s • (b - u) := by
      rw [← hsz]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h0 : cross2D (v - u) (z - u) = 0 := by
      rw [hz1, cross2D_smul_right, cross2D_self, mul_zero]
    rw [hz2, cross2D_add_right, cross2D_smul_right, cross2D_smul_right] at h0
    exact h0
  have hea_ne : ea ≠ 0 := by
    intro hea0
    have heb0 : eb = 0 := by
      rw [hea0, mul_zero, zero_add] at hcomb2
      exact (mul_eq_zero.mp hcomb2).resolve_left hs0.ne'
    have hdiff1 : eb - ea = cross2D (v - u) (b - a) := by
      dsimp [ea, eb]
      rw [← cross2D_sub_right, show (b - u) - (a - u) = b - a by abel]
    have hdiff2 : dv - du = cross2D (b - a) (v - u) := by
      dsimp [du, dv]
      rw [← cross2D_sub_right, show (v - a) - (u - a) = v - u by abel]
    rw [cross2D_anticomm] at hdiff2
    have hdu_eq_dv : du = dv := by linarith
    rw [hdu_eq_dv] at hprod2
    nlinarith [sq_nonneg dv]
  have hprod1 : ea * eb < 0 := by
    have heb : eb = -((1 - s) / s) * ea := by field_simp [hs0.ne']; linarith
    rw [heb]
    have hrat : 0 < (1 - s) / s := div_pos (sub_pos.mpr hs1) hs0
    have hsq : 0 < ea ^ 2 := sq_pos_of_ne_zero hea_ne
    nlinarith
  exact segmentsCross_mk_iff_cross2D.mpr ⟨hprod1, hprod2⟩

/-- Purely scalar quadrant-exit lemma: if `(xw, yw)` has `xw ≠ 0, yw ≠ 0, xw + yw < 1` and is not
in the open first quadrant `(0, ∞) × (0, ∞)`, `(xy, yy)` lies on the open simplex `xy > 0, yy > 0,
xy + yy = 1`, and the open segment between them avoids `(0, 0)`, then that open segment crosses
either `(0, 1) × {0}` or `{0} × (0, 1)`. -/
private theorem scalar_quadrant_exit {xw yw xy yy : ℝ}
    (hxw0 : xw ≠ 0) (hyw0 : yw ≠ 0) (hsum_w : xw + yw < 1)
    (hnot_pos : ¬ (0 < xw ∧ 0 < yw))
    (hxy : 0 < xy) (hyy : 0 < yy) (hsum_y : xy + yy = 1)
    (hno_orig : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ¬ ((1 - θ) * xw + θ * xy = 0 ∧ (1 - θ) * yw + θ * yy = 0)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (((1 - θ) * yw + θ * yy = 0 ∧
          0 < (1 - θ) * xw + θ * xy ∧ (1 - θ) * xw + θ * xy < 1) ∨
       ((1 - θ) * xw + θ * xy = 0 ∧
          0 < (1 - θ) * yw + θ * yy ∧ (1 - θ) * yw + θ * yy < 1)) := by
  have hsum_θ : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ((1 - θ) * xw + θ * xy) + ((1 - θ) * yw + θ * yy) < 1 := by
    intro θ _ hθ1
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hle : (1 - θ) * (xw + yw) < (1 - θ) * 1 := mul_lt_mul_of_pos_left hsum_w h1θ
    have hθy : θ * (xy + yy) = θ := by rw [hsum_y, mul_one]
    linarith
  rcases lt_or_gt_of_ne hxw0 with hxw_neg | hxw_pos
  · rcases lt_or_gt_of_ne hyw0 with hyw_neg | hyw_pos
    · let θ₁ := -xw / (xy - xw)
      let θ₂ := -yw / (yy - yw)
      have hd1 : 0 < xy - xw := by linarith
      have hd2 : 0 < yy - yw := by linarith
      have hθ₁_0 : 0 < θ₁ := div_pos (by linarith) hd1
      have hθ₁_1 : θ₁ < 1 := (div_lt_one hd1).mpr (by linarith)
      have hθ₂_0 : 0 < θ₂ := div_pos (by linarith) hd2
      have hθ₂_1 : θ₂ < 1 := (div_lt_one hd2).mpr (by linarith)
      have hz1 : (1 - θ₁) * xw + θ₁ * xy = 0 := by
        dsimp [θ₁]; field_simp [hd1.ne']; ring
      have hz2 : (1 - θ₂) * yw + θ₂ * yy = 0 := by
        dsimp [θ₂]; field_simp [hd2.ne']; ring
      have hne_θ : θ₁ ≠ θ₂ := fun heq ↦ by
        rw [← heq] at hz2
        exact hno_orig θ₁ hθ₁_0 hθ₁_1 ⟨hz1, hz2⟩
      rcases lt_or_gt_of_ne hne_θ with hlt | hgt
      · refine ⟨θ₂, hθ₂_0, hθ₂_1, Or.inl ⟨hz2, ?_, ?_⟩⟩
        · have hdiff : ((1 - θ₂) * xw + θ₂ * xy) - ((1 - θ₁) * xw + θ₁ * xy) =
              (θ₂ - θ₁) * (xy - xw) := by ring
          have hpos : 0 < (θ₂ - θ₁) * (xy - xw) := mul_pos (sub_pos.mpr hlt) hd1
          linarith
        · have hs := hsum_θ θ₂ hθ₂_0 hθ₂_1
          linarith
      · refine ⟨θ₁, hθ₁_0, hθ₁_1, Or.inr ⟨hz1, ?_, ?_⟩⟩
        · have hdiff : ((1 - θ₁) * yw + θ₁ * yy) - ((1 - θ₂) * yw + θ₂ * yy) =
              (θ₁ - θ₂) * (yy - yw) := by ring
          have hpos : 0 < (θ₁ - θ₂) * (yy - yw) := mul_pos (sub_pos.mpr hgt) hd2
          linarith
        · have hs := hsum_θ θ₁ hθ₁_0 hθ₁_1
          linarith
    · let θ₁ := -xw / (xy - xw)
      have hd1 : 0 < xy - xw := by linarith
      have hθ₁_0 : 0 < θ₁ := div_pos (by linarith) hd1
      have hθ₁_1 : θ₁ < 1 := (div_lt_one hd1).mpr (by linarith)
      have hz1 : (1 - θ₁) * xw + θ₁ * xy = 0 := by
        dsimp [θ₁]; field_simp [hd1.ne']; ring
      refine ⟨θ₁, hθ₁_0, hθ₁_1, Or.inr ⟨hz1, ?_, ?_⟩⟩
      · have h1 : 0 < (1 - θ₁) * yw := mul_pos (sub_pos.mpr hθ₁_1) hyw_pos
        have h2 : 0 < θ₁ * yy := mul_pos hθ₁_0 hyy
        linarith
      · have hs := hsum_θ θ₁ hθ₁_0 hθ₁_1
        linarith
  · have hyw_neg : yw < 0 := by
      rcases lt_or_gt_of_ne hyw0 with h | h
      · exact h
      · exact absurd ⟨hxw_pos, h⟩ hnot_pos
    let θ₂ := -yw / (yy - yw)
    have hd2 : 0 < yy - yw := by linarith
    have hθ₂_0 : 0 < θ₂ := div_pos (by linarith) hd2
    have hθ₂_1 : θ₂ < 1 := (div_lt_one hd2).mpr (by linarith)
    have hz2 : (1 - θ₂) * yw + θ₂ * yy = 0 := by
      dsimp [θ₂]; field_simp [hd2.ne']; ring
    refine ⟨θ₂, hθ₂_0, hθ₂_1, Or.inl ⟨hz2, ?_, ?_⟩⟩
    · have h1 : 0 < (1 - θ₂) * xw := mul_pos (sub_pos.mpr hθ₂_1) hxw_pos
      have h2 : 0 < θ₂ * xy := mul_pos hθ₂_0 hxy
      linarith
    · have hs := hsum_θ θ₂ hθ₂_0 hθ₂_1
      linarith

/-- Purely propositional `ℕ` indicator inequality isolating the case split of
`single_seg_crossing_increase_le` from ambient planar geometry. -/
private theorem nat_ite_four_bound {C14 C23 C13 C24 T1u T2u T1v T2v : Prop}
    [Decidable C14] [Decidable C23] [Decidable C13] [Decidable C24]
    [Decidable (T1u ∨ T2u)] [Decidable (T1v ∨ T2v)]
    (hdisj_u : T1u → T2u → False) (hdisj_v : T1v → T2v → False)
    (h14 : C14 → ¬ T1u → ¬ T1v → C13 ∨ C24)
    (h23 : C23 → ¬ T2u → ¬ T2v → C13 ∨ C24)
    (hboth : C14 → C23 → ¬ T1u → ¬ T1v → ¬ T2u → ¬ T2v → C13 ∧ C24) :
    (if C14 then 1 else 0) + (if C23 then 1 else 0) ≤
      (if C13 then 1 else 0) + (if C24 then 1 else 0) +
        (if T1u ∨ T2u then 1 else 0) + (if T1v ∨ T2v then 1 else 0) := by
  by_cases c14 : C14 <;> by_cases c23 : C23
  · by_cases hu : T1u ∨ T2u <;> by_cases hv : T1v ∨ T2v
    · simp only [c14, c23, hu, hv, ↓reduceIte]; omega
    · push Not at hv
      have hc : C13 ∨ C24 := by
        rcases hu with h1 | h2
        · exact h23 c23 (hdisj_u h1) hv.2
        · exact h14 c14 (fun h1 ↦ hdisj_u h1 h2) hv.1
      have hge1 : 1 ≤ (if C13 then 1 else 0) + (if C24 then 1 else 0) := by
        rcases hc with hc | hc <;> simp [hc]
      have hnv : ¬ (T1v ∨ T2v) := by tauto
      have htu : T1u ∨ T2u := hu
      simp only [c14, c23, htu, hnv, ↓reduceIte]; omega
    · push Not at hu
      have hc : C13 ∨ C24 := by
        rcases hv with h1 | h2
        · exact h23 c23 hu.2 (hdisj_v h1)
        · exact h14 c14 hu.1 (fun h1 ↦ hdisj_v h1 h2)
      have hge1 : 1 ≤ (if C13 then 1 else 0) + (if C24 then 1 else 0) := by
        rcases hc with hc | hc <;> simp [hc]
      have hnu : ¬ (T1u ∨ T2u) := by tauto
      have htv : T1v ∨ T2v := hv
      simp only [c14, c23, hnu, htv, ↓reduceIte]; omega
    · push Not at hu hv
      rcases hboth c14 c23 hu.1 hv.1 hu.2 hv.2 with ⟨hc13, hc24⟩
      simp only [c14, c23, hc13, hc24, ↓reduceIte]; omega
  · by_cases h1 : T1u ∨ T1v
    · have hge1 : 1 ≤ (if T1u ∨ T2u then 1 else 0) + (if T1v ∨ T2v then 1 else 0) := by
        rcases h1 with h | h <;> simp [h]
      simp only [c14, c23, ↓reduceIte]; omega
    · push Not at h1
      have hge1 : 1 ≤ (if C13 then 1 else 0) + (if C24 then 1 else 0) := by
        rcases h14 c14 h1.1 h1.2 with hc | hc <;> simp [hc]
      simp only [c14, c23, ↓reduceIte]; omega
  · by_cases h2 : T2u ∨ T2v
    · have hge1 : 1 ≤ (if T1u ∨ T2u then 1 else 0) + (if T1v ∨ T2v then 1 else 0) := by
        rcases h2 with h | h <;> simp [h]
      simp only [c14, c23, ↓reduceIte]; omega
    · push Not at h2
      have hge1 : 1 ≤ (if C13 then 1 else 0) + (if C24 then 1 else 0) := by
        rcases h23 c23 h2.1 h2.2 with hc | hc <;> simp [hc]
      simp only [c14, c23, ↓reduceIte]; omega
  · simp [c14, c23]

/-- Geometric barycentric-quadrant exit lemma when `px ∉ openSegment ℝ u v`:
1. `△(p₁, px, p₄)` and `△(p₂, px, p₃)` are disjoint;
2. crossing `s(p₁, p₄)` with neither endpoint in `△(p₁, px, p₄)` forces crossing `s(p₁, p₃)` or
   `s(p₂, p₄)`;
3. crossing `s(p₂, p₃)` with neither endpoint in `△(p₂, px, p₃)` forces crossing `s(p₁, p₃)` or
   `s(p₂, p₄)`;
4. crossing both `s(p₁, p₄)` and `s(p₂, p₃)` with neither endpoint in either triangle forces
   crossing both `s(p₁, p₃)` and `s(p₂, p₄)`. -/
private theorem added_crossings_imply_removed_or_triangles {p₁ p₂ p₃ p₄ px u v : Plane}
    (hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    (hpx1 : px ∈ openSegment ℝ p₁ p₃) (hpx2 : px ∈ openSegment ℝ p₂ p₄)
    (hpx_uv : px ∉ openSegment ℝ u v)
    (hu_n13 : cross2D (p₃ - p₁) (u - p₁) ≠ 0)
    (hv_n13 : cross2D (p₃ - p₁) (v - p₁) ≠ 0)
    (hu_n24 : cross2D (p₄ - p₂) (u - p₂) ≠ 0)
    (hv_n24 : cross2D (p₄ - p₂) (v - p₂) ≠ 0) :
    (∀ {w : Plane}, InOpenTriangle p₁ px p₄ w → InOpenTriangle p₂ px p₃ w → False) ∧
    (SegmentsCross s(u, v) s(p₁, p₄) →
      ¬ InOpenTriangle p₁ px p₄ u → ¬ InOpenTriangle p₁ px p₄ v →
      SegmentsCross s(u, v) s(p₁, p₃) ∨ SegmentsCross s(u, v) s(p₂, p₄)) ∧
    (SegmentsCross s(u, v) s(p₂, p₃) →
      ¬ InOpenTriangle p₂ px p₃ u → ¬ InOpenTriangle p₂ px p₃ v →
      SegmentsCross s(u, v) s(p₁, p₃) ∨ SegmentsCross s(u, v) s(p₂, p₄)) ∧
    (SegmentsCross s(u, v) s(p₁, p₄) → SegmentsCross s(u, v) s(p₂, p₃) →
      ¬ InOpenTriangle p₁ px p₄ u → ¬ InOpenTriangle p₁ px p₄ v →
      ¬ InOpenTriangle p₂ px p₃ u → ¬ InOpenTriangle p₂ px p₃ v →
      SegmentsCross s(u, v) s(p₁, p₃) ∧ SegmentsCross s(u, v) s(p₂, p₄)) := by
  rw [openSegment_eq_image] at hpx1 hpx2
  rcases hpx1 with ⟨α, ⟨hα0, hα1⟩, hαpx⟩
  rcases hpx2 with ⟨β, ⟨hβ0, hβ1⟩, hβpx⟩
  dsimp only at hαpx hβpx
  let e₁ := p₁ - px
  let e₄ := p₄ - px
  let Δ := cross2D e₁ e₄
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have he₁_eq : e₁ = α • (p₁ - p₃) := by
    dsimp [e₁]; rw [← hαpx]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hΔ_eq : Δ = -α * cross2D (p₃ - p₁) (p₄ - p₁) := by
    dsimp [Δ]
    have he₄_shift : e₄ = (p₄ - p₁) + e₁ := by dsimp [e₁, e₄]; abel
    have hneg : p₁ - p₃ = (-1 : ℝ) • (p₃ - p₁) := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [he₄_shift, cross2D_add_right, cross2D_self, add_zero, he₁_eq, hneg,
      cross2D_smul_left, cross2D_smul_left]
    ring
  have hΔ_ne : Δ ≠ 0 := by
    rw [hΔ_eq]
    have hcr1 := (segmentsCross_mk_iff_cross2D.mp hcr).1
    have hne4 : cross2D (p₃ - p₁) (p₄ - p₁) ≠ 0 :=
      fun h0 ↦ lt_irrefl (0 : ℝ) (by rw [h0, mul_zero] at hcr1; exact hcr1)
    exact mul_ne_zero (neg_ne_zero.mpr hα0.ne') hne4
  let ξ : Plane → ℝ := fun q ↦ cross2D (q - px) e₄ / Δ
  let η : Plane → ℝ := fun q ↦ cross2D e₁ (q - px) / Δ
  have hcoord_rep : ∀ q : Plane, q = px + ξ q • e₁ + η q • e₄ := by
    intro q
    have hcram := cross2D_cramer e₁ e₄ (q - px)
    change Δ • (q - px) = cross2D (q - px) e₄ • e₁ + cross2D e₁ (q - px) • e₄ at hcram
    have hdiv : q - px = ξ q • e₁ + η q • e₄ := by
      calc q - px = Δ⁻¹ • (Δ • (q - px)) := by rw [inv_smul_smul₀ hΔ_ne]
        _ = Δ⁻¹ • (cross2D (q - px) e₄ • e₁ + cross2D e₁ (q - px) • e₄) := by rw [hcram]
        _ = ξ q • e₁ + η q • e₄ := by
              rw [smul_add, smul_smul, smul_smul]
              dsimp [ξ, η]
              rw [div_eq_inv_mul, div_eq_inv_mul]
    calc q = px + (q - px) := (add_sub_cancel px q).symm
      _ = px + ξ q • e₁ + η q • e₄ := by rw [hdiv, add_assoc]
  have hcoord_uniq : ∀ {q : Plane} {c₁ c₄ : ℝ},
      q = px + c₁ • e₁ + c₄ • e₄ → ξ q = c₁ ∧ η q = c₄ := by
    intro q c₁ c₄ hq
    have hsub : q - px = c₁ • e₁ + c₄ • e₄ := by rw [hq]; abel
    refine ⟨?_, ?_⟩
    · dsimp [ξ]
      rw [hsub, cross2D_add_left, cross2D_smul_left, cross2D_smul_left, cross2D_self,
        mul_zero, add_zero]
      exact mul_div_cancel_right₀ c₁ hΔ_ne
    · dsimp [η]
      rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right, cross2D_self,
        mul_zero, zero_add]
      exact mul_div_cancel_right₀ c₄ hΔ_ne
  have hξ_aff : ∀ (t : ℝ) (x y : Plane),
      ξ ((1 - t) • x + t • y) = (1 - t) * ξ x + t * ξ y := by
    intro t x y
    dsimp [ξ]
    have hsub : (1 - t) • x + t • y - px = (1 - t) • (x - px) + t • (y - px) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub, cross2D_add_left, cross2D_smul_left, cross2D_smul_left]
    ring
  have hη_aff : ∀ (t : ℝ) (x y : Plane),
      η ((1 - t) • x + t • y) = (1 - t) * η x + t * η y := by
    intro t x y
    dsimp [η]
    have hsub : (1 - t) • x + t • y - px = (1 - t) • (x - px) + t • (y - px) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
    ring
  let a := (1 - α) / α
  let b := β / (1 - β)
  have ha_pos : 0 < a := div_pos h1α hα0
  have hb_pos : 0 < b := div_pos hβ0 h1β
  have hp1_c : ξ p₁ = 1 ∧ η p₁ = 0 := hcoord_uniq (by dsimp [e₁]; simp)
  have hp4_c : ξ p₄ = 0 ∧ η p₄ = 1 := hcoord_uniq (by dsimp [e₄]; simp)
  have hp3_c : ξ p₃ = -a ∧ η p₃ = 0 := by
    apply hcoord_uniq
    dsimp [a, e₁]
    rw [← hαpx]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hα0.ne']
    ring
  have hp2_c : ξ p₂ = 0 ∧ η p₂ = -b := by
    apply hcoord_uniq
    dsimp [b, e₄]
    rw [← hβpx]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [h1β.ne']
    ring
  have hη_ne_of_n13 : ∀ {w : Plane}, cross2D (p₃ - p₁) (w - p₁) ≠ 0 → η w ≠ 0 := by
    intro w hw hη0
    apply hw
    have hw_rep := hcoord_rep w
    rw [hη0, zero_smul, add_zero] at hw_rep
    have hw_sub : w - p₁ = (ξ w - 1) • e₁ := by
      conv_lhs => rw [hw_rep]
      dsimp [e₁]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hp31 : p₃ - p₁ = -(α⁻¹) • e₁ := by
      rw [he₁_eq, smul_smul, neg_mul, inv_mul_cancel₀ hα0.ne', neg_one_smul]
      abel
    rw [hw_sub, hp31, cross2D_smul_left, cross2D_smul_right, cross2D_self, mul_zero, mul_zero]
  have hξ_ne_of_n24 : ∀ {w : Plane}, cross2D (p₄ - p₂) (w - p₂) ≠ 0 → ξ w ≠ 0 := by
    intro w hw hξ0
    apply hw
    have hw_rep := hcoord_rep w
    rw [hξ0, zero_smul, add_zero] at hw_rep
    have hp2_rep : p₂ = px + (-b) • e₄ := by
      have hr := hcoord_rep p₂; rw [hp2_c.1, hp2_c.2, zero_smul, add_zero] at hr; exact hr
    have hw_sub : w - p₂ = (η w + b) • e₄ := by
      conv_lhs => rw [hw_rep, hp2_rep]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hp42 : p₄ - p₂ = (1 + b) • e₄ := by
      rw [hp2_rep]; dsimp [e₄]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hw_sub, hp42, cross2D_smul_left, cross2D_smul_right, cross2D_self, mul_zero, mul_zero]
  have hηu : η u ≠ 0 := hη_ne_of_n13 hu_n13
  have hηv : η v ≠ 0 := hη_ne_of_n13 hv_n13
  have hξu : ξ u ≠ 0 := hξ_ne_of_n24 hu_n24
  have hξv : ξ v ≠ 0 := hξ_ne_of_n24 hv_n24
  have hT1_of_pos : ∀ {w : Plane}, 0 < ξ w → 0 < η w → ξ w + η w < 1 →
      InOpenTriangle p₁ px p₄ w := by
    intro w h1 h2 h3
    refine ⟨ξ w, 1 - ξ w - η w, η w, h1, by linarith, h2, by ring, ?_⟩
    conv_lhs => rw [hcoord_rep w]
    dsimp [e₁, e₄]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hT2_of_neg : ∀ {w : Plane}, ξ w < 0 → η w < 0 → (-ξ w) / a + (-η w) / b < 1 →
      InOpenTriangle p₂ px p₃ w := by
    intro w h1 h2 h3
    let w₁ := (-η w) / b
    let w₃ := (-ξ w) / a
    let w₂ := 1 - w₁ - w₃
    have hw₁ : 0 < w₁ := div_pos (by linarith) hb_pos
    have hw₃ : 0 < w₃ := div_pos (by linarith) ha_pos
    refine ⟨w₁, w₂, w₃, hw₁, by dsimp [w₂, w₁, w₃]; linarith, hw₃,
      by dsimp [w₂]; ring, ?_⟩
    have hp2_rep : p₂ = px + (-b) • e₄ := by
      have hr := hcoord_rep p₂; rw [hp2_c.1, hp2_c.2, zero_smul, add_zero] at hr; exact hr
    have hp3_rep : p₃ = px + (-a) • e₁ := by
      have hr := hcoord_rep p₃; rw [hp3_c.1, hp3_c.2, zero_smul, add_zero] at hr; exact hr
    conv_lhs => rw [hcoord_rep w]
    rw [hp2_rep, hp3_rep]
    dsimp [w₂, w₁, w₃]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  have hdisj_T12 : ∀ {w : Plane}, InOpenTriangle p₁ px p₄ w → InOpenTriangle p₂ px p₃ w →
      False := by
    intro w h1 h2
    rcases h1 with ⟨w₁, w₂, w₃, hw1, _, _, hsum, hw_eq⟩
    have hc1 : ξ w = w₁ := (hcoord_uniq (c₁ := w₁) (c₄ := w₃) (by
      rw [hw_eq]; dsimp [e₁, e₄]
      have hw2 : w₂ = 1 - w₁ - w₃ := by linarith
      rw [hw2]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)).1
    rcases h2 with ⟨v₁, v₂, v₃, _, _, hv3, hvsum, hw_eq2⟩
    have hp2_rep : p₂ = px + (-b) • e₄ := by
      have hr := hcoord_rep p₂; rw [hp2_c.1, hp2_c.2, zero_smul, add_zero] at hr; exact hr
    have hp3_rep : p₃ = px + (-a) • e₁ := by
      have hr := hcoord_rep p₃; rw [hp3_c.1, hp3_c.2, zero_smul, add_zero] at hr; exact hr
    have hc2 : ξ w = -(v₃ * a) := (hcoord_uniq (c₁ := -(v₃ * a)) (c₄ := -(v₁ * b)) (by
      rw [hw_eq2, hp2_rep, hp3_rep]
      have hv2 : v₂ = 1 - v₁ - v₃ := by linarith
      rw [hv2]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)).1
    have : 0 < v₃ * a := mul_pos hv3 ha_pos
    linarith
  have hopen_sub : ∀ {w y : Plane} {θ : ℝ},
      (w = u ∨ w = v) → y ∈ openSegment ℝ u v → 0 < θ → θ < 1 →
      (1 - θ) • w + θ • y ∈ openSegment ℝ u v := by
    intro w y θ hw hy hθ0 hθ1
    rw [openSegment_eq_image] at hy ⊢
    rcases hy with ⟨ty, ⟨hty0, hty1⟩, rfl⟩
    dsimp only
    rcases hw with rfl | rfl
    · refine ⟨θ * ty, ⟨mul_pos hθ0 hty0, by nlinarith⟩, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · refine ⟨1 - θ + θ * ty, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hexit14 : SegmentsCross s(u, v) s(p₁, p₄) →
      ¬ InOpenTriangle p₁ px p₄ u → ¬ InOpenTriangle p₁ px p₄ v →
      (∃ z ∈ openSegment ℝ u v, η z = 0 ∧ 0 < ξ z ∧ ξ z < 1) ∨
      (∃ z ∈ openSegment ℝ u v, ξ z = 0 ∧ 0 < η z ∧ η z < 1) := by
    intro hc14 hnu hnv
    obtain ⟨y, hy_uv, hy_14, _⟩ := hc14.exists_inter_openSegment
    rw [segOpen_mk] at hy_uv hy_14
    have hy_coords : 0 < ξ y ∧ 0 < η y ∧ ξ y + η y = 1 := by
      rw [openSegment_eq_image] at hy_14
      rcases hy_14 with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      dsimp only
      rw [hξ_aff, hη_aff, hp1_c.1, hp1_c.2, hp4_c.1, hp4_c.2]
      exact ⟨by linarith, by linarith, by ring⟩
    have hside : ξ u + η u < 1 ∨ ξ v + η v < 1 := by
      have hcr14 := (segmentsCross_mk_iff_cross2D.mp hc14).2
      have hdet : ∀ w : Plane, cross2D (p₄ - p₁) (w - p₁) = Δ * (1 - ξ w - η w) := by
        intro w
        have hw_sub : w - p₁ = (ξ w - 1) • e₁ + η w • e₄ := by
          conv_lhs => rw [hcoord_rep w]
          dsimp [e₁]; ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hp41 : p₄ - p₁ = e₄ - e₁ := by dsimp [e₁, e₄]; abel
        rw [hw_sub, hp41, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
          cross2D_sub_left e₄ e₁ e₁, cross2D_sub_left e₄ e₁ e₄,
          cross2D_self e₁, cross2D_self e₄, cross2D_anticomm e₄ e₁]
        dsimp [Δ]; ring
      rw [hdet u, hdet v] at hcr14
      have hprod_neg : (1 - ξ u - η u) * (1 - ξ v - η v) < 0 := by
        have hsq : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ_ne
        nlinarith
      by_contra hboth
      push Not at hboth
      have : 0 ≤ (1 - ξ u - η u) * (1 - ξ v - η v) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    obtain ⟨w, hw_uv, hξw, hηw, hsum_w, hnw⟩ :
        ∃ w, (w = u ∨ w = v) ∧ ξ w ≠ 0 ∧ η w ≠ 0 ∧ ξ w + η w < 1 ∧
          ¬ InOpenTriangle p₁ px p₄ w := by
      rcases hside with hu_lt | hv_lt
      · exact ⟨u, Or.inl rfl, hξu, hηu, hu_lt, hnu⟩
      · exact ⟨v, Or.inr rfl, hξv, hηv, hv_lt, hnv⟩
    have hnot_pos : ¬ (0 < ξ w ∧ 0 < η w) :=
      fun ⟨h1, h2⟩ ↦ hnw (hT1_of_pos h1 h2 hsum_w)
    have hno_orig : ∀ θ : ℝ, 0 < θ → θ < 1 →
        ¬ ((1 - θ) * ξ w + θ * ξ y = 0 ∧ (1 - θ) * η w + θ * η y = 0) := by
      intro θ hθ0 hθ1 ⟨hzx, hzy⟩
      let z := (1 - θ) • w + θ • y
      have hz_eq_px : z = px := by
        have hr := hcoord_rep z
        rw [show ξ z = 0 by rw [hξ_aff]; exact hzx,
          show η z = 0 by rw [hη_aff]; exact hzy,
          zero_smul, zero_smul, add_zero, add_zero] at hr
        exact hr
      exact hpx_uv (hz_eq_px ▸ hopen_sub hw_uv hy_uv hθ0 hθ1)
    obtain ⟨θ, hθ0, hθ1, hleft | hright⟩ := scalar_quadrant_exit hξw hηw hsum_w hnot_pos
      hy_coords.1 hy_coords.2.1 hy_coords.2.2 hno_orig
    · left
      refine ⟨(1 - θ) • w + θ • y, hopen_sub hw_uv hy_uv hθ0 hθ1, ?_⟩
      rw [hη_aff, hξ_aff]; exact hleft
    · right
      refine ⟨(1 - θ) • w + θ • y, hopen_sub hw_uv hy_uv hθ0 hθ1, ?_⟩
      rw [hξ_aff, hη_aff]; exact hright
  have hexit23 : SegmentsCross s(u, v) s(p₂, p₃) →
      ¬ InOpenTriangle p₂ px p₃ u → ¬ InOpenTriangle p₂ px p₃ v →
      (∃ z ∈ openSegment ℝ u v, η z = 0 ∧ -a < ξ z ∧ ξ z < 0) ∨
      (∃ z ∈ openSegment ℝ u v, ξ z = 0 ∧ -b < η z ∧ η z < 0) := by
    intro hc23 hnu hnv
    obtain ⟨y, hy_uv, hy_23, _⟩ := hc23.exists_inter_openSegment
    rw [segOpen_mk] at hy_uv hy_23
    let ξ' : Plane → ℝ := fun q ↦ -ξ q / a
    let η' : Plane → ℝ := fun q ↦ -η q / b
    have hy_coords : 0 < ξ' y ∧ 0 < η' y ∧ ξ' y + η' y = 1 := by
      rw [openSegment_eq_image] at hy_23
      rcases hy_23 with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      dsimp only [ξ', η']
      rw [hξ_aff, hη_aff, hp2_c.1, hp2_c.2, hp3_c.1, hp3_c.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [show -((1 - s) * 0 + s * -a) / a = s by field_simp [ha_pos.ne']; ring]
        exact hs0
      · rw [show -((1 - s) * -b + s * 0) / b = 1 - s by field_simp [hb_pos.ne']; ring]
        linarith
      · field_simp [ha_pos.ne', hb_pos.ne']
        ring
    have hside : ξ' u + η' u < 1 ∨ ξ' v + η' v < 1 := by
      have hcr23 := (segmentsCross_mk_iff_cross2D.mp hc23).2
      have hdet : ∀ w : Plane,
          cross2D (p₃ - p₂) (w - p₂) = a * b * Δ * (ξ' w + η' w - 1) := by
        intro w
        have hp2_rep : p₂ = px + (-b) • e₄ := by
          have hr := hcoord_rep p₂; rw [hp2_c.1, hp2_c.2, zero_smul, add_zero] at hr; exact hr
        have hp3_rep : p₃ = px + (-a) • e₁ := by
          have hr := hcoord_rep p₃; rw [hp3_c.1, hp3_c.2, zero_smul, add_zero] at hr; exact hr
        have hw_sub : w - p₂ = ξ w • e₁ + (η w + b) • e₄ := by
          conv_lhs => rw [hcoord_rep w]
          rw [hp2_rep]; ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hp32 : p₃ - p₂ = (-a) • e₁ + b • e₄ := by
          rw [hp3_rep, hp2_rep]; ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hw_sub, hp32, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
          cross2D_add_left ((-a) • e₁) (b • e₄) e₁,
          cross2D_add_left ((-a) • e₁) (b • e₄) e₄,
          cross2D_smul_left (-a) e₁ e₁, cross2D_smul_left b e₄ e₁,
          cross2D_smul_left (-a) e₁ e₄, cross2D_smul_left b e₄ e₄,
          cross2D_self e₁, cross2D_self e₄, cross2D_anticomm e₄ e₁]
        dsimp [Δ, ξ', η']
        field_simp [ha_pos.ne', hb_pos.ne']
        ring
      rw [hdet u, hdet v] at hcr23
      have habΔ_sq : 0 < (a * b * Δ) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ha_pos.ne' hb_pos.ne') hΔ_ne)
      have hprod_neg : (ξ' u + η' u - 1) * (ξ' v + η' v - 1) < 0 := by nlinarith
      by_contra hboth
      push Not at hboth
      have : 0 ≤ (ξ' u + η' u - 1) * (ξ' v + η' v - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    obtain ⟨w, hw_uv, hξw, hηw, hsum_w, hnw⟩ :
        ∃ w, (w = u ∨ w = v) ∧ ξ' w ≠ 0 ∧ η' w ≠ 0 ∧ ξ' w + η' w < 1 ∧
          ¬ InOpenTriangle p₂ px p₃ w := by
      have hξ'u : ξ' u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hξu) ha_pos.ne'
      have hη'u : η' u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hηu) hb_pos.ne'
      have hξ'v : ξ' v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hξv) ha_pos.ne'
      have hη'v : η' v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hηv) hb_pos.ne'
      rcases hside with hu_lt | hv_lt
      · exact ⟨u, Or.inl rfl, hξ'u, hη'u, hu_lt, hnu⟩
      · exact ⟨v, Or.inr rfl, hξ'v, hη'v, hv_lt, hnv⟩
    have hnot_pos : ¬ (0 < ξ' w ∧ 0 < η' w) := by
      rintro ⟨h1, h2⟩
      have hξ_neg : ξ w < 0 := by
        dsimp [ξ'] at h1; have := (div_pos_iff_of_pos_right ha_pos).mp h1; linarith
      have hη_neg : η w < 0 := by
        dsimp [η'] at h2; have := (div_pos_iff_of_pos_right hb_pos).mp h2; linarith
      exact hnw (hT2_of_neg hξ_neg hη_neg hsum_w)
    have hno_orig : ∀ θ : ℝ, 0 < θ → θ < 1 →
        ¬ ((1 - θ) * ξ' w + θ * ξ' y = 0 ∧ (1 - θ) * η' w + θ * η' y = 0) := by
      intro θ hθ0 hθ1 ⟨hzx, hzy⟩
      let z := (1 - θ) • w + θ • y
      have hz_ξ : ξ z = 0 := by
        dsimp [ξ'] at hzx
        have h1 : -((1 - θ) * ξ w + θ * ξ y) / a = 0 := by
          convert hzx using 1; field_simp [ha_pos.ne']; ring
        have h2 := (div_eq_zero_iff.mp h1).resolve_right ha_pos.ne'
        rw [hξ_aff]; linarith
      have hz_η : η z = 0 := by
        dsimp [η'] at hzy
        have h1 : -((1 - θ) * η w + θ * η y) / b = 0 := by
          convert hzy using 1; field_simp [hb_pos.ne']; ring
        have h2 := (div_eq_zero_iff.mp h1).resolve_right hb_pos.ne'
        rw [hη_aff]; linarith
      have hz_eq_px : z = px := by
        have hr := hcoord_rep z
        rw [hz_ξ, hz_η, zero_smul, zero_smul, add_zero, add_zero] at hr
        exact hr
      exact hpx_uv (hz_eq_px ▸ hopen_sub hw_uv hy_uv hθ0 hθ1)
    obtain ⟨θ, hθ0, hθ1, hleft | hright⟩ := scalar_quadrant_exit hξw hηw hsum_w hnot_pos
      hy_coords.1 hy_coords.2.1 hy_coords.2.2 hno_orig
    · left
      let z := (1 - θ) • w + θ • y
      refine ⟨z, hopen_sub hw_uv hy_uv hθ0 hθ1, ?_, ?_, ?_⟩
      · have h1 : -η z / b = 0 := by
          dsimp [z]; rw [hη_aff]; dsimp [η'] at hleft
          convert hleft.1 using 1; field_simp [hb_pos.ne']; ring
        have := (div_eq_zero_iff.mp h1).resolve_right hb_pos.ne'; linarith
      · have h1 : -ξ z / a < 1 := by
          dsimp [z]; rw [hξ_aff]; dsimp [ξ'] at hleft
          convert hleft.2.2 using 1; field_simp [ha_pos.ne']; ring
        rw [div_lt_one ha_pos] at h1; linarith
      · have h1 : 0 < -ξ z / a := by
          dsimp [z]; rw [hξ_aff]; dsimp [ξ'] at hleft
          convert hleft.2.1 using 1; field_simp [ha_pos.ne']; ring
        have := (div_pos_iff_of_pos_right ha_pos).mp h1; linarith
    · right
      let z := (1 - θ) • w + θ • y
      refine ⟨z, hopen_sub hw_uv hy_uv hθ0 hθ1, ?_, ?_, ?_⟩
      · have h1 : -ξ z / a = 0 := by
          dsimp [z]; rw [hξ_aff]; dsimp [ξ'] at hright
          convert hright.1 using 1; field_simp [ha_pos.ne']; ring
        have := (div_eq_zero_iff.mp h1).resolve_right ha_pos.ne'; linarith
      · have h1 : -η z / b < 1 := by
          dsimp [z]; rw [hη_aff]; dsimp [η'] at hright
          convert hright.2.2 using 1; field_simp [hb_pos.ne']; ring
        rw [div_lt_one hb_pos] at h1; linarith
      · have h1 : 0 < -η z / b := by
          dsimp [z]; rw [hη_aff]; dsimp [η'] at hright
          convert hright.2.1 using 1; field_simp [hb_pos.ne']; ring
        have := (div_pos_iff_of_pos_right hb_pos).mp h1; linarith
  have hmem_open13 : ∀ {z : Plane}, η z = 0 → -a < ξ z → ξ z < 1 →
      z ∈ openSegment ℝ p₁ p₃ := by
    intro z hηz hlow hhigh
    rw [openSegment_eq_image]
    let s := (1 - ξ z) / (1 + a)
    have hd : 0 < 1 + a := by linarith
    refine ⟨s, ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    have hp3_rep : p₃ = px + (-a) • e₁ := by
      have hr := hcoord_rep p₃; rw [hp3_c.1, hp3_c.2, zero_smul, add_zero] at hr; exact hr
    have hp1_rep : p₁ = px + (1 : ℝ) • e₁ := by dsimp [e₁]; simp
    have hz_rep := hcoord_rep z
    rw [hηz, zero_smul, add_zero] at hz_rep
    conv_rhs => rw [hz_rep]
    rw [hp1_rep, hp3_rep]
    dsimp [s]; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hd.ne']; ring
  have hmem_open24 : ∀ {z : Plane}, ξ z = 0 → -b < η z → η z < 1 →
      z ∈ openSegment ℝ p₂ p₄ := by
    intro z hξz hlow hhigh
    rw [openSegment_eq_image]
    let s := (η z + b) / (1 + b)
    have hd : 0 < 1 + b := by linarith
    refine ⟨s, ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    have hp2_rep : p₂ = px + (-b) • e₄ := by
      have hr := hcoord_rep p₂; rw [hp2_c.1, hp2_c.2, zero_smul, add_zero] at hr; exact hr
    have hp4_rep : p₄ = px + (1 : ℝ) • e₄ := by dsimp [e₄]; simp
    have hz_rep := hcoord_rep z
    rw [hξz, zero_smul, add_zero] at hz_rep
    conv_rhs => rw [hz_rep]
    rw [hp2_rep, hp4_rep]
    dsimp [s]; ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hd.ne']; ring
  have hη_zero_uniq : ∀ {z₁ z₂ : Plane},
      z₁ ∈ openSegment ℝ u v → z₂ ∈ openSegment ℝ u v → η z₁ = 0 → η z₂ = 0 → z₁ = z₂ := by
    intro z₁ z₂ hz1 hz2 h01 h02
    rw [openSegment_eq_image] at hz1 hz2
    rcases hz1 with ⟨t₁, _, rfl⟩
    rcases hz2 with ⟨t₂, _, rfl⟩
    dsimp only at h01 h02 ⊢
    rw [hη_aff] at h01 h02
    have hdiff : (t₁ - t₂) * (η v - η u) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with ht_eq | hη_eq
    · rw [sub_eq_zero.mp ht_eq]
    · rw [sub_eq_zero.mp hη_eq] at h01
      exact absurd (by linarith : η u = 0) hηu
  have hξ_zero_uniq : ∀ {z₁ z₂ : Plane},
      z₁ ∈ openSegment ℝ u v → z₂ ∈ openSegment ℝ u v → ξ z₁ = 0 → ξ z₂ = 0 → z₁ = z₂ := by
    intro z₁ z₂ hz1 hz2 h01 h02
    rw [openSegment_eq_image] at hz1 hz2
    rcases hz1 with ⟨t₁, _, rfl⟩
    rcases hz2 with ⟨t₂, _, rfl⟩
    dsimp only at h01 h02 ⊢
    rw [hξ_aff] at h01 h02
    have hdiff : (t₁ - t₂) * (ξ v - ξ u) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with ht_eq | hξ_eq
    · rw [sub_eq_zero.mp ht_eq]
    · rw [sub_eq_zero.mp hξ_eq] at h01
      exact absurd (by linarith : ξ u = 0) hξu
  refine ⟨hdisj_T12, ?_, ?_, ?_⟩
  · intro hc14 h1u h1v
    rcases hexit14 hc14 h1u h1v with ⟨z, hz, hηz, hlow, hhigh⟩ | ⟨z, hz, hξz, hlow, hhigh⟩
    · exact Or.inl (segmentsCross_of_openSegment_inter hu_n13 hz
        (hmem_open13 hηz (by linarith) hhigh))
    · exact Or.inr (segmentsCross_of_openSegment_inter hu_n24 hz
        (hmem_open24 hξz (by linarith) hhigh))
  · intro hc23 h2u h2v
    rcases hexit23 hc23 h2u h2v with ⟨z, hz, hηz, hlow, hhigh⟩ | ⟨z, hz, hξz, hlow, hhigh⟩
    · exact Or.inl (segmentsCross_of_openSegment_inter hu_n13 hz
        (hmem_open13 hηz hlow (by linarith)))
    · exact Or.inr (segmentsCross_of_openSegment_inter hu_n24 hz
        (hmem_open24 hξz hlow (by linarith)))
  · intro hc14 hc23 h1u h1v h2u h2v
    rcases hexit14 hc14 h1u h1v with ⟨z₁, hz₁, hηz₁, hlow₁, hhigh₁⟩ |
        ⟨z₁, hz₁, hξz₁, hlow₁, hhigh₁⟩ <;>
      rcases hexit23 hc23 h2u h2v with ⟨z₂, hz₂, hηz₂, hlow₂, hhigh₂⟩ |
        ⟨z₂, hz₂, hξz₂, hlow₂, hhigh₂⟩
    · exfalso
      have heq := hη_zero_uniq hz₁ hz₂ hηz₁ hηz₂
      rw [heq] at hlow₁; linarith
    · exact ⟨segmentsCross_of_openSegment_inter hu_n13 hz₁
          (hmem_open13 hηz₁ (by linarith) hhigh₁),
        segmentsCross_of_openSegment_inter hu_n24 hz₂
          (hmem_open24 hξz₂ hlow₂ (by linarith))⟩
    · exact ⟨segmentsCross_of_openSegment_inter hu_n13 hz₂
          (hmem_open13 hηz₂ hlow₂ (by linarith)),
        segmentsCross_of_openSegment_inter hu_n24 hz₁
          (hmem_open24 hξz₁ (by linarith) hhigh₁)⟩
    · exfalso
      have heq := hξ_zero_uniq hz₁ hz₂ hξz₁ hξz₂
      rw [heq] at hlow₁; linarith

/-- Single-segment crossing-change bound across a flip `s(p₁, p₃), s(p₂, p₄) ↠ s(p₁, p₄),
s(p₂, p₃)` with intersection `px` (`main.tex:210`). -/
private theorem single_seg_crossing_increase_le {p₁ p₂ p₃ p₄ px u v : Plane}
    (hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    (hpx1 : px ∈ openSegment ℝ p₁ p₃) (hpx2 : px ∈ openSegment ℝ p₂ p₄)
    (hu_n13 : cross2D (p₃ - p₁) (u - p₁) ≠ 0)
    (hv_n13 : cross2D (p₃ - p₁) (v - p₁) ≠ 0)
    (hu_n24 : cross2D (p₄ - p₂) (u - p₂) ≠ 0)
    (hv_n24 : cross2D (p₄ - p₂) (v - p₂) ≠ 0)
    [Decidable (SegmentsCross s(u, v) s(p₁, p₄))]
    [Decidable (SegmentsCross s(u, v) s(p₂, p₃))]
    [Decidable (SegmentsCross s(u, v) s(p₁, p₃))]
    [Decidable (SegmentsCross s(u, v) s(p₂, p₄))]
    [Decidable (InOpenTriangle p₁ px p₄ u ∨ InOpenTriangle p₂ px p₃ u)]
    [Decidable (InOpenTriangle p₁ px p₄ v ∨ InOpenTriangle p₂ px p₃ v)] :
    (if SegmentsCross s(u, v) s(p₁, p₄) then 1 else 0) +
      (if SegmentsCross s(u, v) s(p₂, p₃) then 1 else 0) ≤
    (if SegmentsCross s(u, v) s(p₁, p₃) then 1 else 0) +
      (if SegmentsCross s(u, v) s(p₂, p₄) then 1 else 0) +
      (if InOpenTriangle p₁ px p₄ u ∨ InOpenTriangle p₂ px p₃ u then 1 else 0) +
      (if InOpenTriangle p₁ px p₄ v ∨ InOpenTriangle p₂ px p₃ v then 1 else 0) := by
  by_cases hpx_uv : px ∈ openSegment ℝ u v
  · have hc13 : SegmentsCross s(u, v) s(p₁, p₃) :=
      segmentsCross_of_openSegment_inter hu_n13 hpx_uv hpx1
    have hc24 : SegmentsCross s(u, v) s(p₂, p₄) :=
      segmentsCross_of_openSegment_inter hu_n24 hpx_uv hpx2
    simp only [hc13, hc24, ↓reduceIte]
    split_ifs <;> omega
  · rcases added_crossings_imply_removed_or_triangles hcr hpx1 hpx2 hpx_uv
        hu_n13 hv_n13 hu_n24 hv_n24 with ⟨hdisj, h14, h23, hboth⟩
    exact nat_ite_four_bound hdisj hdisj h14 h23 hboth

/-! ### Crossing-potential bound on monochromatic matchings -/

private theorem segCrossCount_add_bound_on_remainder {P : Finset Plane} [DecidableEq Plane]
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    {p₁ p₂ p₃ p₄ px : Plane}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P) (hp₄ : p₄ ∈ P)
    (hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    (hpx1 : px ∈ openSegment ℝ p₁ p₃) (hpx2 : px ∈ openSegment ℝ p₂ p₄)
    (Q : Finset Plane)
    (hQ_def : ∀ w ∈ P, w ∉ ({p₁, p₂, p₃, p₄} : Finset Plane) →
      (InOpenTriangle p₁ px p₄ w ∨ InOpenTriangle p₂ px p₃ w) → w ∈ Q)
    (R : Multiset (Sym2 Plane))
    (hR_valid : ∀ s ∈ R, ValidSeg P s)
    (hR_disj : ∀ s ∈ R, ∀ x ∈ ({p₁, p₂, p₃, p₄} : Finset Plane), x ∉ s) :
    segCrossCount s(p₁, p₄) R + segCrossCount s(p₂, p₃) R ≤
      segCrossCount s(p₁, p₃) R + segCrossCount s(p₂, p₄) R +
        ∑ q ∈ Q, vertexDegree R q := by
  have hgp_cr := (inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero (P : Set Plane)).mp hgp
  rcases hcr.pairwise_ne with ⟨hp13, hp24, _, _, _, _⟩
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons e R ih =>
    have he_val : ValidSeg P e := hR_valid e (Multiset.mem_cons_self _ _)
    have he_disj : ∀ x ∈ ({p₁, p₂, p₃, p₄} : Finset Plane), x ∉ e :=
      hR_disj e (Multiset.mem_cons_self _ _)
    have ih' := ih (fun s hs ↦ hR_valid s (Multiset.mem_cons_of_mem hs))
      (fun s hs ↦ hR_disj s (Multiset.mem_cons_of_mem hs))
    induction e using Sym2.ind with
    | _ u v =>
      rcases validSeg_mk_iff.mp he_val with ⟨huv, huP, hvP⟩
      have hu_not4 : u ∉ ({p₁, p₂, p₃, p₄} : Finset Plane) :=
        fun h ↦ he_disj u h (by simp)
      have hv_not4 : v ∉ ({p₁, p₂, p₃, p₄} : Finset Plane) :=
        fun h ↦ he_disj v h (by simp)
      have hu_not4' := hu_not4
      have hv_not4' := hv_not4
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not4' hv_not4'
      have hu_n13 : cross2D (p₃ - p₁) (u - p₁) ≠ 0 :=
        hgp_cr p₁ hp₁ p₃ hp₃ u huP hp13 (Ne.symm hu_not4'.1) (Ne.symm hu_not4'.2.2.1)
      have hv_n13 : cross2D (p₃ - p₁) (v - p₁) ≠ 0 :=
        hgp_cr p₁ hp₁ p₃ hp₃ v hvP hp13 (Ne.symm hv_not4'.1) (Ne.symm hv_not4'.2.2.1)
      have hu_n24 : cross2D (p₄ - p₂) (u - p₂) ≠ 0 :=
        hgp_cr p₂ hp₂ p₄ hp₄ u huP hp24 (Ne.symm hu_not4'.2.1) (Ne.symm hu_not4'.2.2.2)
      have hv_n24 : cross2D (p₄ - p₂) (v - p₂) ≠ 0 :=
        hgp_cr p₂ hp₂ p₄ hp₄ v hvP hp24 (Ne.symm hv_not4'.2.1) (Ne.symm hv_not4'.2.2.2)
      have hu_memQ : InOpenTriangle p₁ px p₄ u ∨ InOpenTriangle p₂ px p₃ u → u ∈ Q :=
        hQ_def u huP hu_not4
      have hv_memQ : InOpenTriangle p₁ px p₄ v ∨ InOpenTriangle p₂ px p₃ v → v ∈ Q :=
        hQ_def v hvP hv_not4
      classical
      have hsingle := single_seg_crossing_increase_le hcr hpx1 hpx2 hu_n13 hv_n13 hu_n24 hv_n24
      rw [segCrossCount_cons, segCrossCount_cons, segCrossCount_cons, segCrossCount_cons]
      simp only [segmentsCross_comm_iff (s₂ := s(u, v))]
      have hdeg_sum : ∑ q ∈ Q, vertexDegree (s(u, v) ::ₘ R) q =
          (∑ q ∈ Q, if q ∈ s(u, v) then 1 else 0) + ∑ q ∈ Q, vertexDegree R q := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ vertexDegree_cons s(u, v) R q
      have hind_le :
          (if InOpenTriangle p₁ px p₄ u ∨ InOpenTriangle p₂ px p₃ u then 1 else 0) +
            (if InOpenTriangle p₁ px p₄ v ∨ InOpenTriangle p₂ px p₃ v then 1 else 0) ≤
          ∑ q ∈ Q, if q ∈ s(u, v) then 1 else 0 := by
        by_cases huT : InOpenTriangle p₁ px p₄ u ∨ InOpenTriangle p₂ px p₃ u <;>
          by_cases hvT : InOpenTriangle p₁ px p₄ v ∨ InOpenTriangle p₂ px p₃ v <;>
          simp only [huT, hvT, ↓reduceIte, zero_add, add_zero, Nat.zero_le]
        · have hsub : ({u, v} : Finset Plane) ⊆ Q := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hu_memQ huT
            · exact hv_memQ hvT
          calc 1 + 1 = ∑ q ∈ ({u, v} : Finset Plane), (if q ∈ s(u, v) then 1 else 0) := by
                rw [Finset.sum_pair huv]; simp
            _ ≤ ∑ q ∈ Q, (if q ∈ s(u, v) then 1 else 0) :=
                Finset.sum_le_sum_of_subset hsub
        · calc 1 = if u ∈ s(u, v) then 1 else 0 := by simp
            _ ≤ ∑ q ∈ Q, (if q ∈ s(u, v) then 1 else 0) :=
                Finset.single_le_sum (f := fun q ↦ if q ∈ s(u, v) then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) (hu_memQ huT)
        · calc 1 = if v ∈ s(u, v) then 1 else 0 := by simp
            _ ≤ ∑ q ∈ Q, (if q ∈ s(u, v) then 1 else 0) :=
                Finset.single_le_sum (f := fun q ↦ if q ∈ s(u, v) then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) (hv_memQ hvT)
      rw [hdeg_sum]
      omega

/-- **Matching Crossing-Potential Change Bound**: for a flip `f : s(p₁, p₃), s(p₂, p₄) ↠
s(p₁, p₄), s(p₂, p₃)` with intersection `px` on a monochromatic matching `M` on `P`,
`crossingPotential (f.apply M) + 1 ≤ crossingPotential M + Q.card`, where `Q` consists of the
points of `P \ {p₁, p₂, p₃, p₄}` inside `△(p₁, px, p₄) ∪ △(p₂, px, p₃)`. -/
theorem crossingPotential_apply_le_add_triangle_points {P : Finset Plane} {n : ℕ}
    [DecidableEq Plane]
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    {M : Multiset (Sym2 Plane)} (hmm : IsMonochromaticMatchingOn P n M)
    {f : Flip} (ha : f.Applicable P M)
    {p₁ p₂ p₃ p₄ px : Plane}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P) (hp₄ : p₄ ∈ P)
    (hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄))
    (hs1 : f.s₁ = s(p₁, p₃)) (hs2 : f.s₂ = s(p₂, p₄))
    (hs1' : f.s₁' = s(p₁, p₄)) (hs2' : f.s₂' = s(p₂, p₃))
    (hpx1 : px ∈ openSegment ℝ p₁ p₃) (hpx2 : px ∈ openSegment ℝ p₂ p₄)
    (Q : Finset Plane)
    (hQ_sub : Q ⊆ P \ {p₁, p₂, p₃, p₄})
    (hQ_def : ∀ w ∈ P, w ∉ ({p₁, p₂, p₃, p₄} : Finset Plane) →
      (InOpenTriangle p₁ px p₄ w ∨ InOpenTriangle p₂ px p₃ w) → w ∈ Q) :
    crossingPotential (f.apply M) + 1 ≤ crossingPotential M + Q.card := by
  obtain ⟨R, hM_eq, happ_eq⟩ := ha.exists_decomp
  rcases isMonochromaticMatchingOn_iff.mp hmm with ⟨hmg, _, hdeg⟩
  rcases isMultigraphOn_iff.mp hmg with ⟨_, hM_val⟩
  have hR_val : ∀ s ∈ R, ValidSeg P s := fun s hs ↦
    hM_val s (by rw [hM_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
  have hR_disj : ∀ s ∈ R, ∀ x ∈ ({p₁, p₂, p₃, p₄} : Finset Plane), x ∉ s := by
    intro s hs x hx hxs
    classical
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hs
    have hxP : x ∈ P := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hd1 : vertexDegree M x = 1 := hdeg x hxP
    rw [hM_eq, hs1, hs2, vertexDegree_cons, vertexDegree_cons, vertexDegree_cons] at hd1
    simp only [hxs, ↓reduceIte] at hd1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp only [Sym2.mem_iff, true_or, ↓reduceIte] at hd1; omega
    · simp only [Sym2.mem_iff, true_or, ↓reduceIte] at hd1; omega
    · simp only [Sym2.mem_iff, or_true, ↓reduceIte] at hd1; omega
    · simp only [Sym2.mem_iff, or_true, ↓reduceIte] at hd1; omega
  have hQ_deg : ∑ q ∈ Q, vertexDegree R q ≤ Q.card := by
    calc ∑ q ∈ Q, vertexDegree R q
        ≤ ∑ _q ∈ Q, 1 := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqP : q ∈ P := (Finset.mem_sdiff.mp (hQ_sub hq)).1
          classical
          have hd1 : vertexDegree M q = 1 := hdeg q hqP
          rw [hM_eq, vertexDegree_cons, vertexDegree_cons] at hd1
          omega
      _ = Q.card := by simp
  have hrem := segCrossCount_add_bound_on_remainder hgp hp₁ hp₂ hp₃ hp₄ hcr hpx1 hpx2
    Q hQ_def R hR_val hR_disj
  classical
  have hnc_opp : ¬ SegmentsCross s(p₁, p₄) s(p₂, p₃) :=
    not_segmentsCross_opposite_of_segmentsCross hcr
  rw [happ_eq, hM_eq, hs1, hs2, hs1', hs2',
    crossingPotential_cons, crossingPotential_cons, segCrossCount_cons,
    crossingPotential_cons, crossingPotential_cons, segCrossCount_cons]
  simp only [hcr, hnc_opp, ↓reduceIte]
  omega

end Papers.arxiv_2210_12036
