module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Q. Rieck, "Related Problems in
   Spherical and Solid Geometry", arXiv:2212.14017, https://arxiv.org/abs/2212.14017v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14017.SullivanLemmas
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Propositions 1–2 and Orthogonal Frame Lines

Coordinate-free versions of Propositions 1 and 2 and the Section 4 orthogonal-lines
characterization for Michael Q. Rieck, *Related Problems in Spherical and Solid Geometry*,
`arXiv:2212.14017v2` (Corollary 7 is formalized in `EllipticPlane.lean`).

## Main declarations

* `Papers.arxiv_2212_14017.spherical_side_bounds_of_linearIndependent`.
* `Papers.arxiv_2212_14017.solidTriangleQuestion_of_le_pi_div_two` (Proposition 2).
* `Papers.arxiv_2212_14017.solidTriangleQuestion_of_finrank_one`.
* `Papers.arxiv_2212_14017.sphericalGreatCircleQuestion_of_le_pi_div_two` (Proposition 1).
* `Papers.arxiv_2212_14017.acute_or_right_of_orthogonal_lines`,
  `Papers.arxiv_2212_14017.solidTriangleQuestion_orthogonal_lines`.

## Source correspondence

Sections 1–2 and 4 of `Rieck_Spherical_and_Solid_Geometry.tex` (lines 85–97, 117–119, 234–237,
246–254, Propositions 1–2 and the orthogonal-lines analysis).

## Formalization notes

None for Propositions 1–2 or the Section 4 orthogonal-lines characterization under
`SphericalGreatCircleQuestion` and `SolidTriangleQuestion`; see `Tetrahedron.lean` for the
tetrahedron vertex-collapse counterexamples and sharp repairs for Corollary 6.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_14017

open scoped RealInnerProductSpace
open EuclideanGeometry

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Spherical Side Constraints from Linearly Independent Unit Vectors -/

private lemma norm_coe_sphere2'' (p : Sphere2) : ‖(p : Euc3)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 p.2

private lemma inner_coe_eq_cos_sphericalDist'' (p q : Sphere2) :
    ⟪(p : Euc3), (q : Euc3)⟫ = Real.cos (Metric.sphericalDist 1 p q) := by
  rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle, norm_coe_sphere2'' p,
    norm_coe_sphere2'' q, one_mul, div_one]

private lemma sphericalDist_lt_pi_of_linearIndependent {p q : Sphere2}
    (hli : LinearIndependent ℝ ![(p : Euc3), (q : Euc3)]) :
    0 < Metric.sphericalDist 1 p q ∧ Metric.sphericalDist 1 p q < Real.pi := by
  have hne_neg : (p : Euc3) ≠ -(q : Euc3) := fun h ↦ by
    have h0 : (1 : ℝ) • ![(p : Euc3), (q : Euc3)] 0 + (1 : ℝ) • ![(p : Euc3), (q : Euc3)] 1 = 0 :=
      by simp [h]
    have hc := Fintype.linearIndependent_iff.1 hli ![1, 1]
      (by simpa [Fin.sum_univ_two] using h0) 0
    norm_num at hc
  have hne_pos : (p : Euc3) ≠ (q : Euc3) := fun h ↦ by
    have h0 : (1 : ℝ) • ![(p : Euc3), (q : Euc3)] 0 + (-1 : ℝ) • ![(p : Euc3), (q : Euc3)] 1 = 0 :=
      by simp [h]
    have hc := Fintype.linearIndependent_iff.1 hli ![1, -1]
      (by simpa [Fin.sum_univ_two] using h0) 0
    norm_num at hc
  have h0 : 0 < Metric.sphericalDist 1 p q := by
    rw [Metric.sphericalDist_one]
    refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun heq ↦ ?_
    obtain ⟨_, r, hr_pos, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.1 heq.symm
    have hr1 : r = 1 := by
      have hn : ‖r • (p : Euc3)‖ = ‖(q : Euc3)‖ := congrArg norm hr.symm
      rw [norm_smul, Real.norm_eq_abs, norm_coe_sphere2'' p, norm_coe_sphere2'' q, mul_one,
        abs_of_pos hr_pos] at hn
      exact hn
    exact hne_pos (by simpa [hr1] using hr.symm)
  have hpi : Metric.sphericalDist 1 p q < Real.pi := by
    rw [Metric.sphericalDist_one]
    refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun heq ↦ ?_
    obtain ⟨_, r, hr_neg, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.1 heq
    have hr1 : r = -1 := by
      have hn : ‖r • (p : Euc3)‖ = ‖(q : Euc3)‖ := congrArg norm hr.symm
      rw [norm_smul, Real.norm_eq_abs, norm_coe_sphere2'' p, norm_coe_sphere2'' q, mul_one,
        abs_of_neg hr_neg] at hn
      linarith
    exact hne_neg (neg_eq_iff_eq_neg.1 (by simpa [hr1, neg_smul, one_smul] using hr.symm))
  exact ⟨h0, hpi⟩

/-- Any three linearly independent points `q₁, q₂, q₃` on the unit sphere in `ℝ³` have
pairwise spherical distances `(α, β, γ)` satisfying all Section 1 constraints: `0 < α, β, γ`,
`α + β + γ < 2 * π`, `α < β + γ`, `β < γ + α`, and `γ < α + β`. -/
theorem spherical_side_bounds_of_linearIndependent {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)]) :
    let α := Metric.sphericalDist 1 q₂ q₃
    let β := Metric.sphericalDist 1 q₃ q₁
    let γ := Metric.sphericalDist 1 q₁ q₂
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 2 * Real.pi ∧
      α < β + γ ∧ β < γ + α ∧ γ < α + β := by
  intro α β γ
  have hli₂₃ : LinearIndependent ℝ ![(q₂ : Euc3), (q₃ : Euc3)] := by
    convert hli.comp ![1, 2] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hli₃₁ : LinearIndependent ℝ ![(q₃ : Euc3), (q₁ : Euc3)] := by
    convert hli.comp ![2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hli₁₂ : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3)] := by
    convert hli.comp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
  obtain ⟨hα₀, hα_pi⟩ := sphericalDist_lt_pi_of_linearIndependent hli₂₃
  obtain ⟨hβ₀, hβ_pi⟩ := sphericalDist_lt_pi_of_linearIndependent hli₃₁
  obtain ⟨hγ₀, hγ_pi⟩ := sphericalDist_lt_pi_of_linearIndependent hli₁₂
  have hα_le : α ≤ β + γ := by
    dsimp [α, β, γ]; simp only [Metric.sphericalDist_one]
    rw [InnerProductGeometry.angle_comm (q₃ : Euc3) (q₁ : Euc3)]
    exact InnerProductGeometry.angle_le_angle_add_angle (q₂ : Euc3) (q₁ : Euc3) (q₃ : Euc3)
      |>.trans_eq (by rw [InnerProductGeometry.angle_comm (q₂ : Euc3) (q₁ : Euc3), add_comm])
  have hβ_le : β ≤ γ + α := by
    dsimp [α, β, γ]; simp only [Metric.sphericalDist_one]
    rw [InnerProductGeometry.angle_comm (q₃ : Euc3) (q₁ : Euc3)]
    exact InnerProductGeometry.angle_le_angle_add_angle (q₁ : Euc3) (q₂ : Euc3) (q₃ : Euc3)
      |>.trans_eq (by ring)
  have hγ_le : γ ≤ α + β := by
    dsimp [α, β, γ]; simp only [Metric.sphericalDist_one]
    exact InnerProductGeometry.angle_le_angle_add_angle (q₁ : Euc3) (q₃ : Euc3) (q₂ : Euc3)
      |>.trans_eq (by rw [InnerProductGeometry.angle_comm (q₁ : Euc3) (q₃ : Euc3),
        InnerProductGeometry.angle_comm (q₃ : Euc3) (q₂ : Euc3), add_comm])
  have hsum_le : α + β + γ ≤ 2 * Real.pi := by
    have hneg : Metric.sphericalDist 1 q₂ q₃ ≤
        InnerProductGeometry.angle (q₂ : Euc3) (-(q₁ : Euc3)) +
          InnerProductGeometry.angle (-(q₁ : Euc3)) (q₃ : Euc3) := by
      rw [Metric.sphericalDist_one]
      exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left,
      InnerProductGeometry.angle_comm (q₂ : Euc3) (q₁ : Euc3),
      InnerProductGeometry.angle_comm (q₁ : Euc3) (q₃ : Euc3),
      ← Metric.sphericalDist_one, ← Metric.sphericalDist_one] at hneg
    change α ≤ (Real.pi - γ) + (Real.pi - β) at hneg
    linarith
  have htp_pos : 0 < 1 + 2 * Real.cos α * Real.cos β * Real.cos γ -
      Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 := by
    have hsq := EuclideanSpace.tripleProd_sq_of_norm_one (norm_coe_sphere2'' q₁)
      (norm_coe_sphere2'' q₂) (norm_coe_sphere2'' q₃)
    rw [inner_coe_eq_cos_sphericalDist'' q₂ q₃, inner_coe_eq_cos_sphericalDist'' q₃ q₁,
      inner_coe_eq_cos_sphericalDist'' q₁ q₂] at hsq
    change EuclideanSpace.tripleProd (q₁ : Euc3) (q₂ : Euc3) (q₃ : Euc3) ^ 2 =
      1 + 2 * Real.cos α * Real.cos β * Real.cos γ -
        Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 at hsq
    rw [← hsq]
    exact sq_pos_of_ne_zero (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.2 hli)
  set s₀ : ℝ := (α + β + γ) / 2; set s₁ : ℝ := (-α + β + γ) / 2
  set s₂ : ℝ := (α - β + γ) / 2; set s₃ : ℝ := (α + β - γ) / 2
  have hident : 1 + 2 * Real.cos α * Real.cos β * Real.cos γ - Real.cos α ^ 2 -
      Real.cos β ^ 2 - Real.cos γ ^ 2 =
      4 * Real.sin s₀ * Real.sin s₁ * Real.sin s₂ * Real.sin s₃ := by
    have hp₁ : 2 * Real.sin s₀ * Real.sin s₁ = Real.cos α - Real.cos (β + γ) := by
      rw [show α = s₀ - s₁ by dsimp [s₀, s₁]; ring,
        show β + γ = s₀ + s₁ by dsimp [s₀, s₁]; ring, Real.cos_sub, Real.cos_add]; ring
    have hp₂ : 2 * Real.sin s₂ * Real.sin s₃ = Real.cos (γ - β) - Real.cos α := by
      rw [show γ - β = s₂ - s₃ by dsimp [s₂, s₃]; ring,
        show α = s₂ + s₃ by dsimp [s₂, s₃]; ring, Real.cos_sub, Real.cos_add]; ring
    have hcos_sub : Real.cos (γ - β) = Real.cos β * Real.cos γ + Real.sin β * Real.sin γ := by
      rw [show γ - β = -(β - γ) by ring, Real.cos_neg, Real.cos_sub]
    rw [show 4 * Real.sin s₀ * Real.sin s₁ * Real.sin s₂ * Real.sin s₃ =
      (2 * Real.sin s₀ * Real.sin s₁) * (2 * Real.sin s₂ * Real.sin s₃) by ring,
      hp₁, hp₂, Real.cos_add, hcos_sub]
    linear_combination -(1 - Real.cos γ ^ 2) * Real.sin_sq_add_cos_sq β -
      Real.sin β ^ 2 * Real.sin_sq_add_cos_sq γ
  rw [hident] at htp_pos
  have hs₀_ne : Real.sin s₀ ≠ 0 := fun h ↦ by simp [h] at htp_pos
  have hs₁_ne : Real.sin s₁ ≠ 0 := fun h ↦ by simp [h] at htp_pos
  have hs₂_ne : Real.sin s₂ ≠ 0 := fun h ↦ by simp [h] at htp_pos
  have hs₃_ne : Real.sin s₃ ≠ 0 := fun h ↦ by simp [h] at htp_pos
  have hs₀_lt : s₀ < Real.pi :=
    lt_of_le_of_ne (by dsimp [s₀]; linarith) fun h ↦ hs₀_ne (by rw [h, Real.sin_pi])
  have hs₁_gt : 0 < s₁ :=
    lt_of_le_of_ne (by dsimp [s₁]; linarith) fun h ↦ hs₁_ne (by rw [← h, Real.sin_zero])
  have hs₂_gt : 0 < s₂ :=
    lt_of_le_of_ne (by dsimp [s₂]; linarith) fun h ↦ hs₂_ne (by rw [← h, Real.sin_zero])
  have hs₃_gt : 0 < s₃ :=
    lt_of_le_of_ne (by dsimp [s₃]; linarith) fun h ↦ hs₃_ne (by rw [← h, Real.sin_zero])
  exact ⟨hα₀, hβ₀, hγ₀, by dsimp [s₀] at hs₀_lt; linarith, by dsimp [s₁] at hs₁_gt; linarith,
    by dsimp [s₂] at hs₂_gt; linarith, by dsimp [s₃] at hs₃_gt; linarith⟩

/-! ### 2. Propositions 1 and 2 in Full Generality -/

private lemma exists_sullivan_reference_sphere_points {α β γ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hsum : α + β + γ < 2 * Real.pi)
    (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β) :
    ∃ r₁ r₂ r₃ : Sphere2,
      (r₁ : Euc3) = mkEuc3 1 0 0 ∧
      (r₂ : Euc3) = mkEuc3 (Real.cos γ) (Real.sin γ) 0 ∧
      Metric.sphericalDist 1 r₂ r₃ = α ∧ Metric.sphericalDist 1 r₃ r₁ = β ∧
      Metric.sphericalDist 1 r₁ r₂ = γ := by
  obtain ⟨q₁, q₂, q₃, _, h₂₃, h₃₁, h₁₂⟩ :=
    exists_spherical_triangle_vertices hα₀ hβ₀ hγ₀ hsum hα hβ hγ
  obtain ⟨_, _, hγpi⟩ := lt_pi_of_spherical_side_bounds hsum hα hβ hγ
  let r₁ : Sphere2 := ⟨mkEuc3 1 0 0, mem_sphere_zero_iff_norm.2 <| by
    have : ‖mkEuc3 1 0 0‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp
    nlinarith [norm_nonneg (mkEuc3 1 0 0)]⟩
  let r₂ : Sphere2 := ⟨mkEuc3 (Real.cos γ) (Real.sin γ) 0, mem_sphere_zero_iff_norm.2 <| by
    have hsq : ‖mkEuc3 (Real.cos γ) (Real.sin γ) 0‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, mkEuc3_zero, mkEuc3_one, mkEuc3_two]
      linear_combination Real.sin_sq_add_cos_sq γ
    nlinarith [norm_nonneg (mkEuc3 (Real.cos γ) (Real.sin γ) 0)]⟩
  have hr₁₂ : Metric.sphericalDist 1 r₁ r₂ = γ := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2'' r₁,
      norm_coe_sphere2'' r₂, one_mul, div_one]
    have hi : ⟪(r₁ : Euc3), (r₂ : Euc3)⟫ = Real.cos γ := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [r₁, r₂, RCLike.inner_apply]
    rw [hi, Real.arccos_cos hγ₀.le hγpi.le]
  have hr₁₂_sub : ⟪(q₁ : Euc3), (q₂ : Euc3)⟫ = ⟪(r₁ : Euc3), (r₂ : Euc3)⟫ := by
    rw [inner_coe_eq_cos_sphericalDist'', inner_coe_eq_cos_sphericalDist'', h₁₂, hr₁₂]
  have horth_exists : ∀ {u v u' v' : Euc3}, ‖u‖ = 1 → ‖v‖ = 1 → ‖u'‖ = 1 → ‖v'‖ = 1 →
      ⟪u, v⟫ = ⟪u', v'⟫ → LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![u', v'] →
      ∃ e : Euc3 ≃ₗᵢ[ℝ] Euc3, e u = u' ∧ e v = v' := by
    intro u v u' v' hu hv hu' hv' huv hli hli'
    have hnp : 0 < ‖u.cross v‖ :=
      norm_pos_iff.2 (EuclideanSpace.cross_ne_zero_iff_linearIndependent.2 hli)
    have hnp' : ‖u'.cross v'‖ = ‖u.cross v‖ := by
      have hsq : ‖u'.cross v'‖ ^ 2 = ‖u.cross v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_cross, EuclideanSpace.norm_sq_cross, hu, hv, hu', hv', huv]
      nlinarith [norm_nonneg (u'.cross v'), norm_nonneg (u.cross v)]
    let w : Euc3 := ‖u.cross v‖⁻¹ • u.cross v
    let w' : Euc3 := ‖u'.cross v'‖⁻¹ • u'.cross v'
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnp.ne']
    have hw' : ‖w'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hnp', inv_mul_cancel₀ hnp.ne']
    have htp : ∀ {x y : Euc3}, 0 < ‖x.cross y‖ →
        LinearIndependent ℝ ![x, y, ‖x.cross y‖⁻¹ • x.cross y] := fun hp ↦
      EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.1 <| by
        rw [EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_cyclic,
          EuclideanSpace.tripleProd_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
        positivity
    have hwu : ⟪w, u⟫ = ⟪w', u'⟫ := by
      dsimp [w, w']; rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm u,
        EuclideanSpace.inner_self_cross, real_inner_comm u', EuclideanSpace.inner_self_cross,
        mul_zero, mul_zero]
    obtain ⟨e, heu, hev, _⟩ := InnerProductGeometry.exists_linearIsometryEquiv_of_inner_eq
      hu hv hw hu' hv' hw' (htp hnp) (htp (hnp' ▸ hnp))
      (by simp [w, w', real_inner_smul_right]) hwu huv
    exact ⟨e, heu, hev⟩
  have hsγ : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ₀ hγpi).ne'
  have hli_q : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3)] :=
    EuclideanSpace.cross_ne_zero_iff_linearIndependent.1 <| fun h0 ↦ by
      have hsq : ‖(q₁ : Euc3).cross (q₂ : Euc3)‖ ^ 2 = 0 := by simp [h0]
      rw [EuclideanSpace.norm_sq_cross, norm_coe_sphere2'' q₁, norm_coe_sphere2'' q₂,
        inner_coe_eq_cos_sphericalDist'', h₁₂] at hsq
      have : Real.sin γ ^ 2 = 0 := by linear_combination hsq + Real.sin_sq_add_cos_sq γ
      exact hsγ (sq_eq_zero_iff.1 this)
  have hli_r : LinearIndependent ℝ ![(r₁ : Euc3), (r₂ : Euc3)] :=
    EuclideanSpace.cross_ne_zero_iff_linearIndependent.1 <| fun h0 ↦ by
      have hsq : ‖(r₁ : Euc3).cross (r₂ : Euc3)‖ ^ 2 = 0 := by simp [h0]
      rw [EuclideanSpace.norm_sq_cross, norm_coe_sphere2'' r₁, norm_coe_sphere2'' r₂,
        inner_coe_eq_cos_sphericalDist'', hr₁₂] at hsq
      have : Real.sin γ ^ 2 = 0 := by linear_combination hsq + Real.sin_sq_add_cos_sq γ
      exact hsγ (sq_eq_zero_iff.1 this)
  obtain ⟨e, he1, he2⟩ := horth_exists (norm_coe_sphere2'' q₁) (norm_coe_sphere2'' q₂)
    (norm_coe_sphere2'' r₁) (norm_coe_sphere2'' r₂) hr₁₂_sub hli_q hli_r
  let r₃ : Sphere2 := e.sphereEquiv 1 q₃
  have hr₁' : e.sphereEquiv 1 q₁ = r₁ := Subtype.ext (by simpa using he1)
  have hr₂' : e.sphereEquiv 1 q₂ = r₂ := Subtype.ext (by simpa using he2)
  refine ⟨r₁, r₂, r₃, rfl, rfl, ?_, ?_, hr₁₂⟩
  · rw [← hr₂', show r₃ = e.sphereEquiv 1 q₃ from rfl, Metric.sphericalDist_sphereEquiv, h₂₃]
  · rw [← hr₁', show r₃ = e.sphereEquiv 1 q₃ from rfl, Metric.sphericalDist_sphereEquiv, h₃₁]

/-- **Proposition 2** (coordinate-free): for any linearly independent unit vectors `q₁, q₂, q₃`
on `S² ⊂ ℝ³` and any positive angles `∠A, ∠B, ∠C ≤ π / 2` summing to `π`, there exist distinct
points `A ∈ originLine q₁`, `B ∈ originLine q₂`, `C ∈ originLine q₃` forming a triangle with
interior angles `∠A, ∠B, ∠C`. -/
theorem solidTriangleQuestion_of_le_pi_div_two {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} (hA0 : 0 < angA) (hB0 : 0 < angB) (hC0 : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (hA : angA ≤ Real.pi / 2) (hB : angB ≤ Real.pi / 2) (hC : angC ≤ Real.pi / 2) :
    SolidTriangleQuestion (originLine (q₁ : Euc3)) (originLine (q₂ : Euc3))
      (originLine (q₃ : Euc3)) angA angB angC := by
  obtain ⟨hα₀, hβ₀, hγ₀, hsph, hα, hβ, hγ⟩ := spherical_side_bounds_of_linearIndependent hli
  let α := Metric.sphericalDist 1 q₂ q₃
  let β := Metric.sphericalDist 1 q₃ q₁
  let γ := Metric.sphericalDist 1 q₁ q₂
  obtain ⟨r₁, r₂, r₃, hr₁_def, hr₂_def, hr₂₃, hr₃₁, hr₁₂⟩ :=
    exists_sullivan_reference_sphere_points hα₀ hβ₀ hγ₀ hsph hα hβ hγ
  have hcongr := solidTriangleQuestion_congr_of_spherical_sides (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
    (q'₁ := r₁) (q'₂ := r₂) (q'₃ := r₃) hr₂₃.symm hr₃₁.symm hr₁₂.symm
    (angA := angA) (angB := angB) (angC := angC)
  rw [hcongr]
  have hℓ₁ : originLine (r₁ : Euc3) = sullivanLine1 := by rw [hr₁_def, sullivanLine1_def]
  have hℓ₂ : originLine (r₂ : Euc3) = sullivanLine2 γ := by rw [hr₂_def, sullivanLine2_def]
  rw [hℓ₁, hℓ₂]
  have hγpi : γ < Real.pi := (lt_pi_of_spherical_side_bounds hsph hα hβ hγ).2.2
  have hli_r := linearIndependent_of_spherical_side_bounds hα₀ hβ₀ hγ₀ hsph hα hβ hγ hr₂₃ hr₃₁ hr₁₂
  have hz3 : (r₃ : Euc3) 2 ≠ 0 := by
    intro hz0
    have hsγ : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ₀ hγpi).ne'
    let c : Fin 3 → ℝ := fun i ↦ match i with
      | 0 => -((r₃ : Euc3) 0 - (r₃ : Euc3) 1 * Real.cos γ / Real.sin γ)
      | 1 => -((r₃ : Euc3) 1 / Real.sin γ)
      | 2 => 1
    have hlin := Fintype.linearIndependent_iff.1 hli_r c ?_ 2
    · simp [c] at hlin
    · have hsum_eq : (∑ i : Fin 3, c i • (![(r₁ : Euc3), (r₂ : Euc3), (r₃ : Euc3)] i)) =
          c 0 • (r₁ : Euc3) + c 1 • (r₂ : Euc3) + c 2 • (r₃ : Euc3) := by
        rw [Fin.sum_univ_three]; rfl
      rw [hsum_eq]
      refine euc3_ext ?_ ?_ ?_
      · simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hr₁_def,
          hr₂_def, mkEuc3_zero, mul_one]; field_simp [hsγ]; ring
      · simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hr₁_def,
          hr₂_def, mkEuc3_one, mul_zero]; field_simp [hsγ]; ring
      · simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hr₁_def,
          hr₂_def, mkEuc3_two, mul_zero, add_zero, hz0]
  exact solidTriangleQuestion_sullivan_of_le_pi_div_two hA0 hB0 hC0 hsum hA hB hC hγ₀ hγpi
    ⟨(r₃ : Euc3), mem_originLine.2 ⟨1, one_smul _ _⟩, hz3⟩

/-- **Proposition 2** (subspace form): for any three `1`-dimensional linear subspaces `ℓ₁, ℓ₂, ℓ₃`
spanning `ℝ³` (`ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃ = ⊤`) and angles `∠A, ∠B, ∠C ≤ π / 2` summing to `π`,
`SolidTriangleQuestion ℓ₁ ℓ₂ ℓ₃ ∠A ∠B ∠C` holds. -/
theorem solidTriangleQuestion_of_finrank_one {ℓ₁ ℓ₂ ℓ₃ : Submodule ℝ Euc3}
    (h1 : Module.finrank ℝ ℓ₁ = 1) (h2 : Module.finrank ℝ ℓ₂ = 1) (h3 : Module.finrank ℝ ℓ₃ = 1)
    (hspan : ℓ₁ ⊔ ℓ₂ ⊔ ℓ₃ = ⊤)
    {angA angB angC : ℝ} (hA0 : 0 < angA) (hB0 : 0 < angB) (hC0 : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (hA : angA ≤ Real.pi / 2) (hB : angB ≤ Real.pi / 2) (hC : angC ≤ Real.pi / 2) :
    SolidTriangleQuestion ℓ₁ ℓ₂ ℓ₃ angA angB angC := by
  have unitOf : ∀ (ℓ : Submodule ℝ Euc3), Module.finrank ℝ ℓ = 1 →
      ∃ q : Sphere2, originLine (q : Euc3) = ℓ := by
    intro ℓ hℓ
    have hne : ℓ ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hℓ; omega
    obtain ⟨v, hvℓ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let q : Sphere2 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩
    have hle : originLine (q : Euc3) ≤ ℓ := by
      rw [originLine_def, Submodule.span_singleton_le_iff_mem]
      exact ℓ.smul_mem _ hvℓ
    have hq0 : (q : Euc3) ≠ 0 := fun h ↦ by
      have hn := norm_coe_sphere2'' q; rw [h, norm_zero] at hn; norm_num at hn
    exact ⟨q, Submodule.eq_of_le_of_finrank_eq hle ((finrank_originLine hq0).trans hℓ.symm)⟩
  obtain ⟨q₁, hq₁⟩ := unitOf ℓ₁ h1
  obtain ⟨q₂, hq₂⟩ := unitOf ℓ₂ h2
  obtain ⟨q₃, hq₃⟩ := unitOf ℓ₃ h3
  have hsp : Submodule.span ℝ (Set.range ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)]) = ⊤ := by
    have hr : Set.range ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] =
        {(q₁ : Euc3)} ∪ {(q₂ : Euc3)} ∪ {(q₃ : Euc3)} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro ((rfl | rfl) | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [hr, Submodule.span_union, Submodule.span_union, ← originLine_def, ← originLine_def,
      ← originLine_def, hq₁, hq₂, hq₃, hspan]
  have hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge
      (by simp [finrank_euclideanSpace])
  rw [← hq₁, ← hq₂, ← hq₃]
  exact solidTriangleQuestion_of_le_pi_div_two hli hA0 hB0 hC0 hsum hA hB hC

/-- **Proposition 1**: for any linearly independent points `q₁, q₂, q₃` on `S² ⊂ ℝ³` and any
positive angles `∠A, ∠B, ∠C ≤ π / 2` summing to `π`, Question 1 holds on the side great circles
`(sideGreatCircle q₂ q₃, sideGreatCircle q₃ q₁, sideGreatCircle q₁ q₂)`. -/
theorem sphericalGreatCircleQuestion_of_le_pi_div_two {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} (hA0 : 0 < angA) (hB0 : 0 < angB) (hC0 : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (hA : angA ≤ Real.pi / 2) (hB : angB ≤ Real.pi / 2) (hC : angC ≤ Real.pi / 2) :
    SphericalGreatCircleQuestion
      (sideGreatCircle q₂ q₃) (sideGreatCircle q₃ q₁) (sideGreatCircle q₁ q₂) angA angB angC :=
  (sphericalGreatCircleQuestion_iff_solidTriangleQuestion hli hA0 hB0 hC0 hsum).2
    (solidTriangleQuestion_of_le_pi_div_two hli hA0 hB0 hC0 hsum hA hB hC)

/-! ### 3. Section 4 Orthogonal Lines Characterization -/

/-- On pairwise orthogonal lines through the origin, every nondegenerate triangle `(A, B, C)` with
`A ∈ ℓ₁`, `B ∈ ℓ₂`, `C ∈ ℓ₃` has all three interior angles `≤ π / 2` summing to `π`, with at most
one right angle; equality `∠ C A B = π / 2` occurs if and only if `A = 0` (and likewise for `B`
and `C`). -/
theorem acute_or_right_of_orthogonal_lines {q₁ q₂ q₃ : Sphere2}
    (h₂₃ : ⟪(q₂ : Euc3), (q₃ : Euc3)⟫ = 0) (h₃₁ : ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 0)
    (h₁₂ : ⟪(q₁ : Euc3), (q₂ : Euc3)⟫ = 0) {A B C : Euc3}
    (hA : A ∈ originLine (q₁ : Euc3)) (hB : B ∈ originLine (q₂ : Euc3))
    (hC : C ∈ originLine (q₃ : Euc3)) (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) :
    ∠ C A B ≤ Real.pi / 2 ∧ ∠ A B C ≤ Real.pi / 2 ∧ ∠ B C A ≤ Real.pi / 2 ∧
      (∠ C A B = Real.pi / 2 ↔ A = 0) ∧ (∠ A B C = Real.pi / 2 ↔ B = 0) ∧
      (∠ B C A = Real.pi / 2 ↔ C = 0) ∧
      ∠ C A B + ∠ A B C + ∠ B C A = Real.pi ∧
      ¬ (∠ C A B = Real.pi / 2 ∧ ∠ A B C = Real.pi / 2) ∧
      ¬ (∠ A B C = Real.pi / 2 ∧ ∠ B C A = Real.pi / 2) ∧
      ¬ (∠ B C A = Real.pi / 2 ∧ ∠ C A B = Real.pi / 2) := by
  have hsum_ang : ∠ C A B + ∠ A B C + ∠ B C A = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi B hCA.symm
  obtain ⟨x, rfl⟩ := mem_originLine.1 hA
  obtain ⟨y, rfl⟩ := mem_originLine.1 hB
  obtain ⟨z, rfl⟩ := mem_originLine.1 hC
  have h11 : ⟪(q₁ : Euc3), (q₁ : Euc3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_sphere2'' q₁, one_pow]
  have h22 : ⟪(q₂ : Euc3), (q₂ : Euc3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_sphere2'' q₂, one_pow]
  have h33 : ⟪(q₃ : Euc3), (q₃ : Euc3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_sphere2'' q₃, one_pow]
  have h₃₂ : ⟪(q₃ : Euc3), (q₂ : Euc3)⟫ = 0 := by rw [real_inner_comm]; exact h₂₃
  have h₁₃ : ⟪(q₁ : Euc3), (q₃ : Euc3)⟫ = 0 := by rw [real_inner_comm]; exact h₃₁
  have h₂₁ : ⟪(q₂ : Euc3), (q₁ : Euc3)⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  have hiA : ⟪z • (q₃ : Euc3) - x • (q₁ : Euc3), y • (q₂ : Euc3) - x • (q₁ : Euc3)⟫ = x ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h11, h₃₁, h₁₂, h₃₂]
    ring
  have hiB : ⟪x • (q₁ : Euc3) - y • (q₂ : Euc3), z • (q₃ : Euc3) - y • (q₂ : Euc3)⟫ = y ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h22, h₂₃, h₁₂, h₁₃]
    ring
  have hiC : ⟪y • (q₂ : Euc3) - z • (q₃ : Euc3), x • (q₁ : Euc3) - z • (q₃ : Euc3)⟫ = z ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      h33, h₂₃, h₃₁, h₂₁]
    ring
  have hle_of_nonneg : ∀ {u v : Euc3}, 0 ≤ ⟪u, v⟫ → InnerProductGeometry.angle u v ≤ Real.pi / 2 :=
    fun {u v} h0 ↦ not_lt.1 (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.not.1
      (not_lt.2 h0))
  have hpi2_iff : ∀ {u v : Euc3} {r : ℝ}, ⟪u, v⟫ = r ^ 2 →
      (InnerProductGeometry.angle u v = Real.pi / 2 ↔ r = 0) := fun {u v r} hi ↦ by
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, hi, sq_eq_zero_iff]
  have hq₁_ne : (q₁ : Euc3) ≠ 0 := fun h ↦ by
    have h1 := norm_coe_sphere2'' q₁; rw [h, norm_zero] at h1; norm_num at h1
  have hq₂_ne : (q₂ : Euc3) ≠ 0 := fun h ↦ by
    have h1 := norm_coe_sphere2'' q₂; rw [h, norm_zero] at h1; norm_num at h1
  have hq₃_ne : (q₃ : Euc3) ≠ 0 := fun h ↦ by
    have h1 := norm_coe_sphere2'' q₃; rw [h, norm_zero] at h1; norm_num at h1
  have hiffA : ∠ (z • (q₃ : Euc3)) (x • (q₁ : Euc3)) (y • (q₂ : Euc3)) = Real.pi / 2 ↔
      x • (q₁ : Euc3) = 0 := by
    change InnerProductGeometry.angle (z • (q₃ : Euc3) - x • (q₁ : Euc3))
        (y • (q₂ : Euc3) - x • (q₁ : Euc3)) = Real.pi / 2 ↔ x • (q₁ : Euc3) = 0
    rw [hpi2_iff hiA, smul_eq_zero, or_iff_left hq₁_ne]
  have hiffB : ∠ (x • (q₁ : Euc3)) (y • (q₂ : Euc3)) (z • (q₃ : Euc3)) = Real.pi / 2 ↔
      y • (q₂ : Euc3) = 0 := by
    change InnerProductGeometry.angle (x • (q₁ : Euc3) - y • (q₂ : Euc3))
        (z • (q₃ : Euc3) - y • (q₂ : Euc3)) = Real.pi / 2 ↔ y • (q₂ : Euc3) = 0
    rw [hpi2_iff hiB, smul_eq_zero, or_iff_left hq₂_ne]
  have hiffC : ∠ (y • (q₂ : Euc3)) (z • (q₃ : Euc3)) (x • (q₁ : Euc3)) = Real.pi / 2 ↔
      z • (q₃ : Euc3) = 0 := by
    change InnerProductGeometry.angle (y • (q₂ : Euc3) - z • (q₃ : Euc3))
        (x • (q₁ : Euc3) - z • (q₃ : Euc3)) = Real.pi / 2 ↔ z • (q₃ : Euc3) = 0
    rw [hpi2_iff hiC, smul_eq_zero, or_iff_left hq₃_ne]
  exact ⟨hle_of_nonneg (hiA ▸ sq_nonneg x), hle_of_nonneg (hiB ▸ sq_nonneg y),
    hle_of_nonneg (hiC ▸ sq_nonneg z), hiffA, hiffB, hiffC, hsum_ang,
    fun ⟨h1, h2⟩ ↦ hAB ((hiffA.1 h1).trans (hiffB.1 h2).symm),
    fun ⟨h1, h2⟩ ↦ hBC ((hiffB.1 h1).trans (hiffC.1 h2).symm),
    fun ⟨h1, h2⟩ ↦ hCA ((hiffC.1 h1).trans (hiffA.1 h2).symm)⟩

/-- **Section 4 Orthogonal Lines Theorem**: on three pairwise orthogonal lines through the origin,
`SolidTriangleQuestion` holds if and only if all three angles are `≤ π / 2`. -/
theorem solidTriangleQuestion_orthogonal_lines {q₁ q₂ q₃ : Sphere2}
    (h₂₃ : ⟪(q₂ : Euc3), (q₃ : Euc3)⟫ = 0) (h₃₁ : ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 0)
    (h₁₂ : ⟪(q₁ : Euc3), (q₂ : Euc3)⟫ = 0)
    {angA angB angC : ℝ} (hA0 : 0 < angA) (hB0 : 0 < angB) (hC0 : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    SolidTriangleQuestion (originLine (q₁ : Euc3)) (originLine (q₂ : Euc3))
      (originLine (q₃ : Euc3)) angA angB angC ↔
      angA ≤ Real.pi / 2 ∧ angB ≤ Real.pi / 2 ∧ angC ≤ Real.pi / 2 := by
  have horth : Orthonormal ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> exact norm_coe_sphere2'' _
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact h₁₂
      · rw [real_inner_comm]; exact h₃₁
      · rw [real_inner_comm]; exact h₁₂
      · exact h₂₃
      · exact h₃₁
      · rw [real_inner_comm]; exact h₂₃
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB, hC⟩ ↦
      solidTriangleQuestion_of_le_pi_div_two horth.linearIndependent hA0 hB0 hC0 hsum hA hB hC⟩
  obtain ⟨_, hAm, _, hBm, _, hCm, hAB, hBC, hCA, haA, haB, haC⟩ :=
    (solidTriangleQuestion_def _ _ _ _ _ _).1 h
  have hle := acute_or_right_of_orthogonal_lines h₂₃ h₃₁ h₁₂ hAm hBm hCm hAB hBC hCA
  exact ⟨haA ▸ hle.1, haB ▸ hle.2.1, haC ▸ hle.2.2.1⟩

end Papers.arxiv_2212_14017
