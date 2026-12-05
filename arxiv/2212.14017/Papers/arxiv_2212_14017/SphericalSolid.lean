module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Q. Rieck, "Related Problems in
   Spherical and Solid Geometry", arXiv:2212.14017, https://arxiv.org/abs/2212.14017v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import PaperLib.Geometry.Sphere.Triangle

/-!
# Spherical Great Circles and Solid Triangle Realizations

Sections 1 and 2 of Michael Q. Rieck, *Related Problems in Spherical and Solid Geometry*,
`arXiv:2212.14017v1`, formalized in Lean on `EuclideanSpace ℝ (Fin 3)` and its unit sphere:
spherical side constraints, Gram positivity, vertex realization, and `O(3)` rigidity; side great
circles, origin lines, cyclic arc decompositions, and Questions 1 and 2; and equivalence and
congruence invariance (Proposition 3) along with its transverse/nonzero-vertex refinement.

## Main declarations

* `Papers.arxiv_2212_14017.lt_pi_of_spherical_side_bounds`,
  `Papers.arxiv_2212_14017.gram_det_pos_of_spherical_side_bounds`,
  `Papers.arxiv_2212_14017.linearIndependent_of_spherical_side_bounds`,
  `Papers.arxiv_2212_14017.exists_spherical_triangle_vertices`,
  `Papers.arxiv_2212_14017.exists_linearIsometryEquiv_of_spherical_sides`,
  `Papers.arxiv_2212_14017.sideGreatCircle`, `Papers.arxiv_2212_14017.originLine`,
  `Papers.arxiv_2212_14017.HasCyclicGreatCircleArcs`,
  `Papers.arxiv_2212_14017.inter_eq_pair_of_isGreatSubsphere_ne`,
  `Papers.arxiv_2212_14017.SphericalGreatCircleQuestion`,
  `Papers.arxiv_2212_14017.TransverseSphericalQuestion`,
  `Papers.arxiv_2212_14017.SolidTriangleQuestion`,
  `Papers.arxiv_2212_14017.SolidNonzeroTriangleQuestion`,
  `Papers.arxiv_2212_14017.sphericalGreatCircleQuestion_iff_solidTriangleQuestion`,
  `Papers.arxiv_2212_14017.transverseSphericalQuestion_iff_solidNonzeroTriangleQuestion`,
  `Papers.arxiv_2212_14017.sphericalGreatCircleQuestion_congr_of_spherical_sides`,
  `Papers.arxiv_2212_14017.solidTriangleQuestion_congr_of_spherical_sides`.

## Source correspondence

Sections 1–2 of `Rieck_Spherical_and_Solid_Geometry.tex` (lines 85–133, Proposition 3).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2212_14017
open scoped RealInnerProductSpace
open EuclideanGeometry
local notation "Euc3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma norm_coe_sphere2 (p : Sphere2) : ‖(p : Euc3)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
private lemma coe_sphere2_ne_zero (p : Sphere2) : (p : Euc3) ≠ 0 := fun h ↦
  zero_ne_one (h ▸ norm_coe_sphere2 p |> norm_zero.symm.trans)
private lemma inner_coe_eq_cos_sphericalDist (p q : Sphere2) :
    ⟪(p : Euc3), (q : Euc3)⟫ = Real.cos (Metric.sphericalDist 1 p q) := by
  rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle, norm_coe_sphere2 p,
    norm_coe_sphere2 q, one_mul, div_one]
private lemma sphericalDist_eq_of_inner_eq_cos {p q : Sphere2} {θ : ℝ}
    (hinner : ⟪(p : Euc3), (q : Euc3)⟫ = Real.cos θ) (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    Metric.sphericalDist 1 p q = θ := by
  rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2 p,
    norm_coe_sphere2 q, one_mul, div_one, hinner, Real.arccos_cos h0 hpi]

/-! ### 1. Spherical Side Constraints, Gram Positivity, Existence, and `O(3)` Rigidity -/

/-- If `α + β + γ < 2 * π` and `α < β + γ`, `β < γ + α`, `γ < α + β`, then each side is `< π`. -/
theorem lt_pi_of_spherical_side_bounds {α β γ : ℝ} (hsum : α + β + γ < 2 * Real.pi)
    (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β) :
    α < Real.pi ∧ β < Real.pi ∧ γ < Real.pi := ⟨by linarith, by linarith, by linarith⟩
/-- Under the Section 1 spherical side bounds, the $3 \times 3$ unit-vector Gram determinant
`1 + 2 * cos α * cos β * cos γ - cos α ^ 2 - cos β ^ 2 - cos γ ^ 2` is strictly positive. -/
theorem gram_det_pos_of_spherical_side_bounds {α β γ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hsum : α + β + γ < 2 * Real.pi)
    (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β) :
    0 < 1 + 2 * Real.cos α * Real.cos β * Real.cos γ -
      Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 := by
  set s₀ : ℝ := (α + β + γ) / 2; set s₁ : ℝ := (-α + β + γ) / 2
  set s₂ : ℝ := (α - β + γ) / 2; set s₃ : ℝ := (α + β - γ) / 2
  have hs₀ : 0 < Real.sin s₀ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [s₀]; linarith) (by dsimp [s₀]; linarith)
  have hs₁ : 0 < Real.sin s₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [s₁]; linarith) (by dsimp [s₁]; linarith)
  have hs₂ : 0 < Real.sin s₂ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [s₂]; linarith) (by dsimp [s₂]; linarith)
  have hs₃ : 0 < Real.sin s₃ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [s₃]; linarith) (by dsimp [s₃]; linarith)
  have hp₁ : 2 * Real.sin s₀ * Real.sin s₁ = Real.cos α - Real.cos (β + γ) := by
    rw [show α = s₀ - s₁ by dsimp [s₀, s₁]; ring, show β + γ = s₀ + s₁ by dsimp [s₀, s₁]; ring,
      Real.cos_sub, Real.cos_add]; ring
  have hp₂ : 2 * Real.sin s₂ * Real.sin s₃ = Real.cos (γ - β) - Real.cos α := by
    rw [show γ - β = s₂ - s₃ by dsimp [s₂, s₃]; ring, show α = s₂ + s₃ by dsimp [s₂, s₃]; ring,
      Real.cos_sub, Real.cos_add]; ring
  have hcos_sub : Real.cos (γ - β) = Real.cos β * Real.cos γ + Real.sin β * Real.sin γ := by
    rw [show γ - β = -(β - γ) by ring, Real.cos_neg, Real.cos_sub]
  have hident : 1 + 2 * Real.cos α * Real.cos β * Real.cos γ - Real.cos α ^ 2 - Real.cos β ^ 2 -
      Real.cos γ ^ 2 = 4 * Real.sin s₀ * Real.sin s₁ * Real.sin s₂ * Real.sin s₃ := by
    rw [show 4 * Real.sin s₀ * Real.sin s₁ * Real.sin s₂ * Real.sin s₃ =
      (2 * Real.sin s₀ * Real.sin s₁) * (2 * Real.sin s₂ * Real.sin s₃) by ring,
      hp₁, hp₂, Real.cos_add, hcos_sub]
    linear_combination -(1 - Real.cos γ ^ 2) * Real.sin_sq_add_cos_sq β -
      Real.sin β ^ 2 * Real.sin_sq_add_cos_sq γ
  rw [hident]; positivity
/-- Any three unit vectors `q₁, q₂, q₃` whose pairwise intrinsic spherical distances `(α, β, γ)`
satisfy the Section 1 bounds are linearly independent over `ℝ`. -/
theorem linearIndependent_of_spherical_side_bounds {q₁ q₂ q₃ : Sphere2} {α β γ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hsum : α + β + γ < 2 * Real.pi)
    (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β)
    (h₂₃ : Metric.sphericalDist 1 q₂ q₃ = α) (h₃₁ : Metric.sphericalDist 1 q₃ q₁ = β)
    (h₁₂ : Metric.sphericalDist 1 q₁ q₂ = γ) :
    LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] := by
  have hΔ := gram_det_pos_of_spherical_side_bounds hα₀ hβ₀ hγ₀ hsum hα hβ hγ
  have hsq := EuclideanSpace.tripleProd_sq_of_norm_one (norm_coe_sphere2 q₁)
    (norm_coe_sphere2 q₂) (norm_coe_sphere2 q₃)
  rw [inner_coe_eq_cos_sphericalDist q₂ q₃, inner_coe_eq_cos_sphericalDist q₃ q₁,
    inner_coe_eq_cos_sphericalDist q₁ q₂, h₂₃, h₃₁, h₁₂] at hsq
  exact EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.1 fun h0 ↦ by
    rw [h0] at hsq; linarith
/-- Under the Section 1 spherical side bounds, there exist linearly independent unit vectors
`q₁, q₂, q₃` on the unit sphere realizing side lengths `α`, `β`, and `γ`. -/
theorem exists_spherical_triangle_vertices {α β γ : ℝ}
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hsum : α + β + γ < 2 * Real.pi)
    (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β) :
    ∃ q₁ q₂ q₃ : Sphere2, LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] ∧
      Metric.sphericalDist 1 q₂ q₃ = α ∧ Metric.sphericalDist 1 q₃ q₁ = β ∧
      Metric.sphericalDist 1 q₁ q₂ = γ := by
  obtain ⟨hα_pi, hβ_pi, hγ_pi⟩ := lt_pi_of_spherical_side_bounds hsum hα hβ hγ
  have hcos_γ : Real.cos γ ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Real.cos_pi ▸ Real.strictAntiOn_cos (Set.mem_Icc.2 ⟨hγ₀.le, hγ_pi.le⟩)
        (Set.mem_Icc.2 ⟨Real.pi_nonneg, le_rfl⟩) hγ_pi,
      Real.cos_zero ▸ Real.strictAntiOn_cos (Set.mem_Icc.2 ⟨le_rfl, Real.pi_nonneg⟩)
        (Set.mem_Icc.2 ⟨hγ₀.le, hγ_pi.le⟩) hγ₀⟩
  obtain ⟨A, B, C, hA, hB, hC, hBC, hCA, hAB, _, hli⟩ :=
    InnerProductGeometry.exists_unit_vectors_inner_eq hcos_γ
      (gram_det_pos_of_spherical_side_bounds hα₀ hβ₀ hγ₀ hsum hα hβ hγ)
  exact ⟨⟨A, mem_sphere_zero_iff_norm.2 hA⟩, ⟨B, mem_sphere_zero_iff_norm.2 hB⟩,
    ⟨C, mem_sphere_zero_iff_norm.2 hC⟩, hli, sphericalDist_eq_of_inner_eq_cos hBC hα₀.le hα_pi.le,
    sphericalDist_eq_of_inner_eq_cos hCA hβ₀.le hβ_pi.le,
    sphericalDist_eq_of_inner_eq_cos hAB hγ₀.le hγ_pi.le⟩

private lemma smul_eq_of_not_linearIndependent_unit {u v : Euc3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hdep : ¬ LinearIndependent ℝ ![u, v]) : ⟪u, v⟫ • u = v := by
  have hcr : u.cross v = 0 :=
    not_ne_iff.1 fun h ↦ hdep (EuclideanSpace.cross_ne_zero_iff_linearIndependent.1 h)
  have hc : ‖u.cross v‖ ^ 2 = 0 := by simp [hcr]
  rw [EuclideanSpace.norm_sq_cross, hu, hv] at hc
  have hsq : ‖⟪u, v⟫ • u - v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm u v]
    linear_combination hc
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
private lemma not_linearIndependent_unit_of_inner_eq {u v u' v' : Euc3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
    (huv : ⟪u, v⟫ = ⟪u', v'⟫) (hdep : ¬ LinearIndependent ℝ ![u, v]) :
    ¬ LinearIndependent ℝ ![u', v'] := fun h' ↦ by
  have hcr : u.cross v = 0 :=
    not_ne_iff.1 fun h ↦ hdep (EuclideanSpace.cross_ne_zero_iff_linearIndependent.1 h)
  have hsq : ‖u'.cross v'‖ ^ 2 = 0 := by
    calc ‖u'.cross v'‖ ^ 2 = ‖u.cross v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_cross, EuclideanSpace.norm_sq_cross, hu, hv, hu', hv', huv]
      _ = 0 := by simp [hcr]
  exact EuclideanSpace.cross_ne_zero_iff_linearIndependent.2 h'
    (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
private lemma exists_linearIsometryEquiv_pair_unit {u v u' v' : Euc3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1) (huv : ⟪u, v⟫ = ⟪u', v'⟫) :
    ∃ e : Euc3 ≃ₗᵢ[ℝ] Euc3, e u = u' ∧ e v = v' := by
  by_cases hli : LinearIndependent ℝ ![u, v]
  · have hnpos : 0 < ‖u.cross v‖ :=
      norm_pos_iff.2 (EuclideanSpace.cross_ne_zero_iff_linearIndependent.2 hli)
    have hn_eq : ‖u'.cross v'‖ = ‖u.cross v‖ := by
      have hsq : ‖u'.cross v'‖ ^ 2 = ‖u.cross v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_cross, EuclideanSpace.norm_sq_cross, hu, hv, hu', hv', huv]
      nlinarith [norm_nonneg (u'.cross v'), norm_nonneg (u.cross v)]
    let w : Euc3 := ‖u.cross v‖⁻¹ • u.cross v; let w' : Euc3 := ‖u'.cross v'‖⁻¹ • u'.cross v'
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnpos.ne']
    have hw' : ‖w'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hn_eq, inv_mul_cancel₀ hnpos.ne']
    have htp : ∀ {a b : Euc3}, 0 < ‖a.cross b‖ →
        LinearIndependent ℝ ![a, b, ‖a.cross b‖⁻¹ • a.cross b] := fun hp ↦
      EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.1 <| by
        rw [EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_cyclic,
          EuclideanSpace.tripleProd_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
        positivity
    have hwu : ⟪w, u⟫ = ⟪w', u'⟫ := by
      dsimp [w, w']; rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm u,
        EuclideanSpace.inner_self_cross, real_inner_comm u', EuclideanSpace.inner_self_cross,
        mul_zero, mul_zero]
    obtain ⟨e, heu, hev, _⟩ := InnerProductGeometry.exists_linearIsometryEquiv_of_inner_eq
      hu hv hw hu' hv' hw' (htp hnpos) (htp (hn_eq ▸ hnpos))
      (by simp [w, w', real_inner_smul_right]) hwu huv
    exact ⟨e, heu, hev⟩
  · obtain ⟨e, heu⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ)
      (mem_sphere_zero_iff_norm.2 hu) (mem_sphere_zero_iff_norm.2 hu')
    exact ⟨e, heu, by
      rw [← smul_eq_of_not_linearIndependent_unit hu hv hli, map_smul, heu, huv,
        smul_eq_of_not_linearIndependent_unit hu' hv'
          (not_linearIndependent_unit_of_inner_eq hu hv hu' hv' huv hli)]⟩
private lemma norm_sq_cross_smul_eq_of_inner_cross_eq_zero {x y z : Euc3}
    (hz : ⟪z, x.cross y⟫ = 0) :
    ‖x.cross y‖ ^ 2 • z =
      (⟪z, x⟫ * ⟪y, y⟫ - ⟪z, y⟫ * ⟪x, y⟫) • x + (⟪z, y⟫ * ⟪x, x⟫ - ⟪z, x⟫ * ⟪y, x⟫) • y := by
  have h1 := EuclideanSpace.cross_cross_left z (x.cross y) (x.cross y)
  rw [hz, zero_smul, zero_sub, real_inner_self_eq_norm_sq] at h1
  have h2 := EuclideanSpace.cross_cross_right (z.cross (x.cross y)) x y
  conv at h2 =>
    rhs; rw [EuclideanSpace.cross_cross_right z x y, inner_sub_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  rw [neg_eq_iff_eq_neg.1 (h1.symm.trans h2)]; module

/-- Any two triples `(q₁, q₂, q₃)` and `(q'₁, q'₂, q'₃)` on the unit sphere in `ℝ³` with equal
pairwise `Metric.sphericalDist 1` side lengths are related by a linear isometric equivalence `e`
via `e.sphereEquiv 1`. -/
theorem exists_linearIsometryEquiv_of_spherical_sides {q₁ q₂ q₃ q'₁ q'₂ q'₃ : Sphere2}
    (h₂₃ : Metric.sphericalDist 1 q₂ q₃ = Metric.sphericalDist 1 q'₂ q'₃)
    (h₃₁ : Metric.sphericalDist 1 q₃ q₁ = Metric.sphericalDist 1 q'₃ q'₁)
    (h₁₂ : Metric.sphericalDist 1 q₁ q₂ = Metric.sphericalDist 1 q'₁ q'₂) :
    ∃ e : Euc3 ≃ₗᵢ[ℝ] Euc3,
      e.sphereEquiv 1 q₁ = q'₁ ∧ e.sphereEquiv 1 q₂ = q'₂ ∧ e.sphereEquiv 1 q₃ = q'₃ := by
  have hcos : ∀ {p q p' q' : Sphere2},
      Metric.sphericalDist 1 p q = Metric.sphericalDist 1 p' q' →
      ⟪(p : Euc3), (q : Euc3)⟫ = ⟪(p' : Euc3), (q' : Euc3)⟫ := fun h ↦ by
    rw [inner_coe_eq_cos_sphericalDist, inner_coe_eq_cos_sphericalDist, h]
  have hi₂₃ := hcos h₂₃; have hi₃₁ := hcos h₃₁; have hi₁₂ := hcos h₁₂
  have hi₁₃ : ⟪(q₁ : Euc3), (q₃ : Euc3)⟫ = ⟪(q'₁ : Euc3), (q'₃ : Euc3)⟫ := by
    rw [real_inner_comm, hi₃₁, real_inner_comm]
  suffices ∃ e : Euc3 ≃ₗᵢ[ℝ] Euc3,
      e (q₁ : Euc3) = (q'₁ : Euc3) ∧ e (q₂ : Euc3) = (q'₂ : Euc3) ∧ e (q₃ : Euc3) = (q'₃ : Euc3) by
    obtain ⟨e, h1, h2, h3⟩ := this
    exact ⟨e, Subtype.ext (by simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using h1),
      Subtype.ext (by simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using h2),
      Subtype.ext (by simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using h3)⟩
  have h1 := norm_coe_sphere2 q₁; have h2 := norm_coe_sphere2 q₂; have h3 := norm_coe_sphere2 q₃
  have h1' := norm_coe_sphere2 q'₁; have h2' := norm_coe_sphere2 q'₂
  have h3' := norm_coe_sphere2 q'₃
  have htp_sq : EuclideanSpace.tripleProd (q₁ : Euc3) (q₂ : Euc3) (q₃ : Euc3) ^ 2 =
      EuclideanSpace.tripleProd (q'₁ : Euc3) (q'₂ : Euc3) (q'₃ : Euc3) ^ 2 := by
    rw [EuclideanSpace.tripleProd_sq_of_norm_one h1 h2 h3,
      EuclideanSpace.tripleProd_sq_of_norm_one h1' h2' h3', hi₂₃, hi₃₁, hi₁₂]
  by_cases hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)]
  · have htp := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.2 hli
    exact InnerProductGeometry.exists_linearIsometryEquiv_of_inner_eq h1 h2 h3 h1' h2' h3' hli
      (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.1 fun h0 ↦
        htp (sq_eq_zero_iff.1 (htp_sq.trans (by simp [h0])))) hi₂₃ hi₃₁ hi₁₂
  · by_cases hli₁₂ : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3)]
    · have hcr := EuclideanSpace.cross_ne_zero_iff_linearIndependent.2 hli₁₂
      have htp0 : EuclideanSpace.tripleProd (q₁ : Euc3) (q₂ : Euc3) (q₃ : Euc3) = 0 :=
        not_ne_iff.1 fun h ↦ hli (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.1 h)
      have hz : ⟪(q₃ : Euc3), (q₁ : Euc3).cross (q₂ : Euc3)⟫ = 0 := by
        rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic, htp0]
      have hz' : ⟪(q'₃ : Euc3), (q'₁ : Euc3).cross (q'₂ : Euc3)⟫ = 0 := by
        rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
          sq_eq_zero_iff.1 (htp_sq.symm.trans (by simp [htp0]))]
      have hn_sq : ‖(q₁ : Euc3).cross (q₂ : Euc3)‖ ^ 2 = ‖(q'₁ : Euc3).cross (q'₂ : Euc3)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_cross, EuclideanSpace.norm_sq_cross, h1, h2, h1', h2', hi₁₂]
      obtain ⟨e, he1, he2⟩ := exists_linearIsometryEquiv_pair_unit h1 h2 h1' h2' hi₁₂
      refine ⟨e, he1, he2, smul_right_injective Euc3 (pow_ne_zero 2 (norm_ne_zero_iff.2 hcr)) ?_⟩
      dsimp only; have heq1 := congrArg e (norm_sq_cross_smul_eq_of_inner_cross_eq_zero hz)
      rw [map_smul, map_add, map_smul, map_smul, he1, he2] at heq1
      rw [heq1, hn_sq, norm_sq_cross_smul_eq_of_inner_cross_eq_zero hz',
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, h1, h2, h1', h2', real_inner_comm (q₁ : Euc3) (q₃ : Euc3),
        real_inner_comm (q'₁ : Euc3) (q'₃ : Euc3), real_inner_comm (q₂ : Euc3) (q₃ : Euc3),
        real_inner_comm (q'₂ : Euc3) (q'₃ : Euc3), real_inner_comm (q₁ : Euc3) (q₂ : Euc3),
        real_inner_comm (q'₁ : Euc3) (q'₂ : Euc3), hi₁₂, hi₂₃, hi₁₃]
    · obtain ⟨e, he1, he3⟩ := exists_linearIsometryEquiv_pair_unit h1 h3 h1' h3' hi₁₃
      exact ⟨e, he1, by
        rw [← smul_eq_of_not_linearIndependent_unit h1 h2 hli₁₂, map_smul, he1, hi₁₂,
          smul_eq_of_not_linearIndependent_unit h1' h2'
            (not_linearIndependent_unit_of_inner_eq h1 h2 h1' h2' hi₁₂ hli₁₂)], he3⟩

/-! ### 2. Great Circles, Origin Lines, Cyclic Arcs, Question 1, and Question 2 -/

/-- Subset of the unit sphere in `ℝ³` cut out by `Submodule.span ℝ {(q : ℝ³), (u : ℝ³)}`. -/
def sideGreatCircle (q u : Sphere2) : Set Sphere2 :=
  {p | (p : Euc3) ∈ Submodule.span ℝ {(q : Euc3), (u : Euc3)}}

/-- Definitional unfolding of `Papers.arxiv_2212_14017.sideGreatCircle`. -/
theorem sideGreatCircle_def (q u : Sphere2) :
    sideGreatCircle q u = {p : Sphere2 | (p : Euc3) ∈ Submodule.span ℝ {(q : Euc3), (u : Euc3)}} :=
  (rfl)
@[simp, grind =]
theorem mem_sideGreatCircle {p q u : Sphere2} :
    p ∈ sideGreatCircle q u ↔ (p : Euc3) ∈ Submodule.span ℝ {(q : Euc3), (u : Euc3)} := Iff.rfl
/-- Symmetry of `Papers.arxiv_2212_14017.sideGreatCircle` in its two spanning points. -/
theorem sideGreatCircle_comm (q u : Sphere2) : sideGreatCircle q u = sideGreatCircle u q := by
  ext p; simp only [mem_sideGreatCircle, Set.pair_comm]
/-- Antipodal invariance of `Papers.arxiv_2212_14017.sideGreatCircle`. -/
theorem neg_mem_sideGreatCircle {p q u : Sphere2} (hp : p ∈ sideGreatCircle q u) :
    -p ∈ sideGreatCircle q u := by
  rw [mem_sideGreatCircle] at hp ⊢; simpa using Submodule.neg_mem _ hp

/-- When `q` and `u` are linearly independent in `ℝ³`, `sideGreatCircle q u` is a great circle. -/
theorem isGreatSubsphere_sideGreatCircle {q u : Sphere2}
    (hli : LinearIndependent ℝ ![(q : Euc3), (u : Euc3)]) :
    Metric.IsGreatSubsphere 1 1 (sideGreatCircle q u) := by
  refine Metric.isGreatSubsphere_of_finrank_eq 1 ?_
  have hrange : Set.range ![(q : Euc3), (u : Euc3)] = {(q : Euc3), (u : Euc3)} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Linear isometric equivalences carry `sideGreatCircle q u` to the side great circle of images. -/
theorem map_sphereEquiv_sideGreatCircle (e : Euc3 ≃ₗᵢ[ℝ] Euc3) (q u : Sphere2) :
    e.sphereEquiv 1 '' sideGreatCircle q u =
      sideGreatCircle (e.sphereEquiv 1 q) (e.sphereEquiv 1 u) := by
  ext p; simp only [Set.mem_image, mem_sideGreatCircle, LinearIsometryEquiv.coe_sphereEquiv_apply]
  have hspan : Submodule.span ℝ {e (q : Euc3), e (u : Euc3)} =
      (Submodule.span ℝ {(q : Euc3), (u : Euc3)}).map e.toLinearMap := by
    rw [Submodule.map_span, Set.image_pair]; rfl
  refine ⟨fun ⟨x, hx, hxp⟩ ↦ ?_, fun hp ↦ ?_⟩
  · rw [← hxp, LinearIsometryEquiv.coe_sphereEquiv_apply, hspan]; exact Submodule.mem_map_of_mem hx
  · rw [hspan, Submodule.mem_map] at hp; obtain ⟨v, hv, hveq⟩ := hp
    have hveq' : e v = (p : Euc3) := hveq
    refine ⟨⟨v, (e.map_mem_sphere_iff 1 v).1 (hveq' ▸ p.2)⟩, hv, Subtype.ext ?_⟩
    simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using hveq'

/-- The real line through the origin in `EuclideanSpace ℝ (Fin 3)` spanned by `v`. -/
def originLine (v : Euc3) : Submodule ℝ Euc3 := Submodule.span ℝ {v}
/-- Definitional unfolding of `Papers.arxiv_2212_14017.originLine`. -/
theorem originLine_def (v : Euc3) : originLine v = Submodule.span ℝ {v} := (rfl)
@[simp, grind =]
theorem mem_originLine {x v : Euc3} : x ∈ originLine v ↔ ∃ c : ℝ, c • v = x := by
  rw [originLine_def, Submodule.mem_span_singleton]
/-- For any nonzero vector `v` in `ℝ³`, `originLine v` has dimension `1`. -/
theorem finrank_originLine {v : Euc3} (hv : v ≠ 0) : Module.finrank ℝ (originLine v) = 1 := by
  rw [originLine_def]; exact finrank_span_singleton hv
/-- Linear maps carry `originLine v` to `originLine (f v)`. -/
theorem map_originLine (f : Euc3 →ₗ[ℝ] Euc3) (v : Euc3) :
    (originLine v).map f = originLine (f v) := by
  rw [originLine_def, originLine_def, Submodule.map_span, Set.image_singleton]

/-- Predicate expressing that `C` is a great circle on the unit sphere in `ℝ³` along which
`p₁, p₂, p₃, -p₁, -p₂, -p₃` occur in cyclic order with successive arc lengths `angC`, `angA`,
`angB` summing to `π`. -/
def HasCyclicGreatCircleArcs (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2) (angC angA angB : ℝ) : Prop :=
  0 < angA ∧ 0 < angB ∧ 0 < angC ∧ angA + angB + angC = Real.pi ∧
    ∃ (u v : Sphere2) (huv : ⟪(u : Euc3), (v : Euc3)⟫ = 0),
      Set.range (TauCeti.greatCircle u v huv) = C ∧ p₁ = TauCeti.greatCircle u v huv 0 ∧
        p₂ = TauCeti.greatCircle u v huv angC ∧ p₃ = TauCeti.greatCircle u v huv (angC + angA)
/-- Definitional unfolding of `Papers.arxiv_2212_14017.HasCyclicGreatCircleArcs`. -/
theorem hasCyclicGreatCircleArcs_def (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2) (angC angA angB : ℝ) :
    HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB ↔
      0 < angA ∧ 0 < angB ∧ 0 < angC ∧ angA + angB + angC = Real.pi ∧
        ∃ (u v : Sphere2) (huv : ⟪(u : Euc3), (v : Euc3)⟫ = 0),
          Set.range (TauCeti.greatCircle u v huv) = C ∧ p₁ = TauCeti.greatCircle u v huv 0 ∧
            p₂ = TauCeti.greatCircle u v huv angC ∧
            p₃ = TauCeti.greatCircle u v huv (angC + angA) := (Iff.rfl)

section CyclicArcs
variable {C : Set Sphere2} {p₁ p₂ p₃ : Sphere2} {angC angA angB : ℝ}

/-- Any set `C` admitting cyclic great-circle arcs is a great `1`-subsphere on the unit sphere. -/
theorem HasCyclicGreatCircleArcs.isGreatSubsphere
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) : Metric.IsGreatSubsphere 1 1 C := by
  obtain ⟨_, _, _, _, u, v, huv, rfl, _, _, _⟩ := h; rw [TauCeti.range_greatCircle]
  refine isGreatSubsphere_sideGreatCircle (Orthonormal.linearIndependent ⟨fun i ↦ ?_, ?_⟩)
  · fin_cases i <;> exact norm_coe_sphere2 _
  · intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact huv
    · rw [real_inner_comm]; exact huv
/-- The first point `p₁` lies on `C`. -/
theorem HasCyclicGreatCircleArcs.mem_first
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) : p₁ ∈ C := by
  obtain ⟨_, _, _, _, _, _, _, rfl, rfl, _, _⟩ := h; exact ⟨0, rfl⟩
/-- The second point `p₂` lies on `C`. -/
theorem HasCyclicGreatCircleArcs.mem_second
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) : p₂ ∈ C := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, rfl, _⟩ := h; exact ⟨angC, rfl⟩
/-- The third point `p₃` lies on `C`. -/
theorem HasCyclicGreatCircleArcs.mem_third
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) : p₃ ∈ C := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, rfl⟩ := h; exact ⟨angC + angA, rfl⟩
/-- Along `C`, the intrinsic spherical distance between `p₁` and `p₂` equals `angC`. -/
theorem HasCyclicGreatCircleArcs.sphericalDist_first_second
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) :
    Metric.sphericalDist 1 p₁ p₂ = angC := by
  obtain ⟨_, _, hC, _, u, v, huv, _, rfl, rfl, _⟩ := h
  exact sphericalDist_eq_of_inner_eq_cos
    (by rw [TauCeti.inner_greatCircle, zero_sub, Real.cos_neg]) hC.le (by linarith)
/-- Along `C`, the intrinsic spherical distance between `p₂` and `p₃` equals `angA`. -/
theorem HasCyclicGreatCircleArcs.sphericalDist_second_third
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) :
    Metric.sphericalDist 1 p₂ p₃ = angA := by
  obtain ⟨hA, _, _, _, u, v, huv, _, _, rfl, rfl⟩ := h
  refine sphericalDist_eq_of_inner_eq_cos ?_ hA.le (by linarith)
  rw [TauCeti.inner_greatCircle, show angC - (angC + angA) = -angA by ring, Real.cos_neg]
/-- Along `C`, the intrinsic spherical distance between `p₃` and `-p₁` equals `angB`. -/
theorem HasCyclicGreatCircleArcs.sphericalDist_third_neg_first
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) :
    Metric.sphericalDist 1 p₃ (-p₁) = angB := by
  obtain ⟨_, hB, _, _, u, v, huv, _, rfl, _, rfl⟩ := h
  refine sphericalDist_eq_of_inner_eq_cos ?_ hB.le (by linarith)
  rw [← TauCeti.greatCircle_add_pi u v huv 0, TauCeti.inner_greatCircle,
    show angC + angA - (0 + Real.pi) = -angB by linarith, Real.cos_neg]

/-- The six points `p₁, p₂, p₃, -p₁, -p₂, -p₃` along `C` are pairwise distinct. -/
theorem HasCyclicGreatCircleArcs.injective_six_points
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) :
    Function.Injective ![p₁, p₂, p₃, -p₁, -p₂, -p₃] := by
  obtain ⟨hA, hB, hC, hsum, u, v, huv, _, rfl, rfl, rfl⟩ := h
  let θ : Fin 6 → ℝ := ![0, angC, angC + angA, Real.pi, angC + Real.pi, angC + angA + Real.pi]
  have hpts : ![TauCeti.greatCircle u v huv 0, TauCeti.greatCircle u v huv angC,
      TauCeti.greatCircle u v huv (angC + angA), -TauCeti.greatCircle u v huv 0,
      -TauCeti.greatCircle u v huv angC, -TauCeti.greatCircle u v huv (angC + angA)] =
      fun i ↦ TauCeti.greatCircle u v huv (θ i) := by
    ext1 i; have h0 := (TauCeti.greatCircle_add_pi u v huv 0).symm
    rw [zero_add, TauCeti.greatCircle_zero] at h0
    fin_cases i <;> simp [θ, h0, (TauCeti.greatCircle_add_pi u v huv _).symm]
  rw [hpts]
  have hmono : StrictMono θ := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i <;> dsimp [θ] <;> linarith
  have hlt2pi : ∀ i : Fin 6, θ i < 2 * Real.pi := fun i ↦ by fin_cases i <;> dsimp [θ] <;> linarith
  have hnonneg : ∀ i : Fin 6, 0 ≤ θ i := fun i ↦ by fin_cases i <;> dsimp [θ] <;> linarith
  have hne : ∀ {i j : Fin 6}, i < j →
      TauCeti.greatCircle u v huv (θ i) ≠ TauCeti.greatCircle u v huv (θ j) := by
    intro i j hij heq
    have hlt := hmono hij
    have hd : dist (TauCeti.greatCircle u v huv (θ j)) (TauCeti.greatCircle u v huv (θ i)) = 0 := by
      rw [heq, dist_self]
    rw [TauCeti.dist_greatCircle] at hd
    have hsin : 0 < Real.sin ((θ j - θ i) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hlt2pi j, hnonneg i])
    have : 0 < 2 * |Real.sin ((θ j - θ i) / 2)| := by positivity
    linarith
  intro i j hij; rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hne hlt)
  · rfl
  · exact absurd hij.symm (hne hgt)
/-- Sine-law linear relation `sin angA • p₁ + sin angC • p₃ = sin angB • p₂`. -/
theorem HasCyclicGreatCircleArcs.sin_smul_eq
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) :
    Real.sin angA • (p₁ : Euc3) + Real.sin angC • (p₃ : Euc3) = Real.sin angB • (p₂ : Euc3) := by
  obtain ⟨_, _, _, hsum, u, v, huv, _, rfl, rfl, rfl⟩ := h
  have hsinB : Real.sin angB = Real.sin (angC + angA) := by
    rw [show angB = Real.pi - (angC + angA) by linarith, Real.sin_pi_sub]
  have hsinA : Real.sin angA + Real.sin angC * Real.cos (angC + angA) =
      Real.sin angB * Real.cos angC := by
    rw [hsinB, show Real.sin angA = Real.sin (angC + angA - angC) by congr 1; ring, Real.sin_sub]
    ring
  simp only [TauCeti.coe_greatCircle_apply, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    add_zero, smul_add, smul_smul]
  rw [show Real.sin angA • (u : Euc3) + ((Real.sin angC * Real.cos (angC + angA)) • (u : Euc3) +
      (Real.sin angC * Real.sin (angC + angA)) • (v : Euc3)) =
      (Real.sin angA + Real.sin angC * Real.cos (angC + angA)) • (u : Euc3) +
        (Real.sin angC * Real.sin (angC + angA)) • (v : Euc3) by module,
    hsinA, hsinB, mul_comm (Real.sin angC) (Real.sin (angC + angA))]
/-- Linear isometric equivalences preserve `HasCyclicGreatCircleArcs`. -/
theorem HasCyclicGreatCircleArcs.map_linearIsometryEquiv
    (h : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) (e : Euc3 ≃ₗᵢ[ℝ] Euc3) :
    HasCyclicGreatCircleArcs (e.sphereEquiv 1 '' C)
      (e.sphereEquiv 1 p₁) (e.sphereEquiv 1 p₂) (e.sphereEquiv 1 p₃) angC angA angB := by
  obtain ⟨hA, hB, hC, hsum, u, v, huv, rfl, rfl, rfl, rfl⟩ := h
  have huv' : ⟪(e.sphereEquiv 1 u : Euc3), (e.sphereEquiv 1 v : Euc3)⟫ = 0 := by
    simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using
      (e.inner_map_map (u : Euc3) (v : Euc3)).trans huv
  have hmap : ∀ θ : ℝ, e.sphereEquiv 1 (TauCeti.greatCircle u v huv θ) =
      TauCeti.greatCircle (e.sphereEquiv 1 u) (e.sphereEquiv 1 v) huv' θ := fun θ ↦
    Subtype.ext (by simp [TauCeti.coe_greatCircle_apply])
  refine ⟨hA, hB, hC, hsum, e.sphereEquiv 1 u, e.sphereEquiv 1 v, huv', ?_,
    hmap 0, hmap angC, hmap (angC + angA)⟩
  ext q; simp only [Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨TauCeti.greatCircle u v huv θ, ⟨θ, rfl⟩, (hmap θ).trans hθ⟩,
    fun ⟨_, ⟨θ, rfl⟩, hq⟩ ↦ ⟨θ, (hmap θ).symm.trans hq⟩⟩
end CyclicArcs
/-- Two distinct great circles on the unit sphere in `ℝ³` sharing `p` intersect in `{p, -p}`. -/
theorem inter_eq_pair_of_isGreatSubsphere_ne {C C' : Set Sphere2} {p : Sphere2}
    (hC : Metric.IsGreatSubsphere 1 1 C) (hC' : Metric.IsGreatSubsphere 1 1 C')
    (hne : C ≠ C') (hp : p ∈ C ∩ C') : C ∩ C' = {p, -p} := by
  obtain ⟨W, hW, rfl⟩ := Metric.isGreatSubsphere_iff.1 hC
  obtain ⟨W', hW', rfl⟩ := Metric.isGreatSubsphere_iff.1 hC'
  have hWW' : W ≠ W' := fun h ↦ hne (h ▸ rfl)
  have hline_le : originLine (p : Euc3) ≤ W ⊓ W' := by
    rw [originLine_def, Submodule.span_singleton_le_iff_mem]; exact ⟨hp.1, hp.2⟩
  have hfr_le : Module.finrank ℝ ↥(W ⊓ W') ≤ 1 := by
    have hle2 : Module.finrank ℝ ↥(W ⊓ W') ≤ 2 := (Submodule.finrank_mono inf_le_left).trans hW.le
    by_contra! hgt; have hfr2 : Module.finrank ℝ ↥(W ⊓ W') = 2 := by omega
    exact hWW' ((Submodule.eq_of_le_of_finrank_eq inf_le_left (hfr2.trans hW.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (hfr2.trans hW'.symm)))
  have h1 := finrank_originLine (coe_sphere2_ne_zero p)
  have hinter_eq : originLine (p : Euc3) = W ⊓ W' := Submodule.eq_of_le_of_finrank_eq hline_le
    (h1.trans (le_antisymm hfr_le (h1 ▸ Submodule.finrank_mono hline_le)).symm)
  ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (q : Euc3) ∈ W ⊓ W' ↔ q = p ∨ q = -p; rw [← hinter_eq, mem_originLine]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_,
    fun h ↦ h.elim (fun h ↦ h ▸ ⟨1, one_smul _ _⟩) (fun h ↦ h ▸ ⟨-1, by simp⟩)⟩
  have hn : |c| = 1 := by
    have hq := norm_coe_sphere2 q
    rw [← hc, norm_smul, Real.norm_eq_abs, norm_coe_sphere2 p, mul_one] at hq; exact hq
  rcases abs_eq (zero_le_one' ℝ) |>.1 hn with rfl | rfl
  · exact Or.inl (Subtype.ext (by simpa using hc.symm))
  · exact Or.inr (Subtype.ext (by simpa using hc.symm))

/-- **Question 1** (Section 1): existence of a great circle `C` meeting `C₁, C₂, C₃` at points
`p₁, p₂, p₃` forming cyclic great-circle arcs of lengths `angC`, `angA`, `angB`. -/
def SphericalGreatCircleQuestion (C₁ C₂ C₃ : Set Sphere2) (angA angB angC : ℝ) : Prop :=
  ∃ (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2),
    p₁ ∈ C ∩ C₁ ∧ p₂ ∈ C ∩ C₂ ∧ p₃ ∈ C ∩ C₃ ∧ HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB
/-- Definitional unfolding of `Papers.arxiv_2212_14017.SphericalGreatCircleQuestion`. -/
theorem sphericalGreatCircleQuestion_def (C₁ C₂ C₃ : Set Sphere2) (angA angB angC : ℝ) :
    SphericalGreatCircleQuestion C₁ C₂ C₃ angA angB angC ↔
      ∃ (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2), p₁ ∈ C ∩ C₁ ∧ p₂ ∈ C ∩ C₂ ∧ p₃ ∈ C ∩ C₃ ∧
        HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB := (Iff.rfl)
/-- Transverse refinement of Question 1 requiring `C ∉ {C₁, C₂, C₃}`. -/
def TransverseSphericalQuestion (C₁ C₂ C₃ : Set Sphere2) (angA angB angC : ℝ) : Prop :=
  ∃ (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2), C ≠ C₁ ∧ C ≠ C₂ ∧ C ≠ C₃ ∧
    p₁ ∈ C ∩ C₁ ∧ p₂ ∈ C ∩ C₂ ∧ p₃ ∈ C ∩ C₃ ∧ HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB
/-- Definitional unfolding of `Papers.arxiv_2212_14017.TransverseSphericalQuestion`. -/
theorem transverseSphericalQuestion_def (C₁ C₂ C₃ : Set Sphere2) (angA angB angC : ℝ) :
    TransverseSphericalQuestion C₁ C₂ C₃ angA angB angC ↔
      ∃ (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2), C ≠ C₁ ∧ C ≠ C₂ ∧ C ≠ C₃ ∧ p₁ ∈ C ∩ C₁ ∧
        p₂ ∈ C ∩ C₂ ∧ p₃ ∈ C ∩ C₃ ∧ HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB := (Iff.rfl)
/-- **Question 2** (Section 2): existence of distinct points `A ∈ ℓ₁`, `B ∈ ℓ₂`, `C ∈ ℓ₃` forming a
triangle with interior angles `angA`, `angB`, `angC`. -/
def SolidTriangleQuestion (ℓ₁ ℓ₂ ℓ₃ : Submodule ℝ Euc3) (angA angB angC : ℝ) : Prop :=
  ∃ A ∈ ℓ₁, ∃ B ∈ ℓ₂, ∃ C ∈ ℓ₃,
    A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ ∠ C A B = angA ∧ ∠ A B C = angB ∧ ∠ B C A = angC
/-- Definitional unfolding of `Papers.arxiv_2212_14017.SolidTriangleQuestion`. -/
theorem solidTriangleQuestion_def (ℓ₁ ℓ₂ ℓ₃ : Submodule ℝ Euc3) (angA angB angC : ℝ) :
    SolidTriangleQuestion ℓ₁ ℓ₂ ℓ₃ angA angB angC ↔ ∃ A ∈ ℓ₁, ∃ B ∈ ℓ₂, ∃ C ∈ ℓ₃,
      A ≠ B ∧ B ≠ C ∧ C ≠ A ∧ ∠ C A B = angA ∧ ∠ A B C = angB ∧ ∠ B C A = angC := (Iff.rfl)
/-- Nonzero-vertex refinement of Question 2 requiring `A ≠ 0`, `B ≠ 0`, and `C ≠ 0`. -/
def SolidNonzeroTriangleQuestion (ℓ₁ ℓ₂ ℓ₃ : Submodule ℝ Euc3) (angA angB angC : ℝ) : Prop :=
  ∃ A ∈ ℓ₁, ∃ B ∈ ℓ₂, ∃ C ∈ ℓ₃, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
    ∠ C A B = angA ∧ ∠ A B C = angB ∧ ∠ B C A = angC
/-- Definitional unfolding of `Papers.arxiv_2212_14017.SolidNonzeroTriangleQuestion`. -/
theorem solidNonzeroTriangleQuestion_def (ℓ₁ ℓ₂ ℓ₃ : Submodule ℝ Euc3) (angA angB angC : ℝ) :
    SolidNonzeroTriangleQuestion ℓ₁ ℓ₂ ℓ₃ angA angB angC ↔
      ∃ A ∈ ℓ₁, ∃ B ∈ ℓ₂, ∃ C ∈ ℓ₃, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ A ≠ B ∧ B ≠ C ∧ C ≠ A ∧
        ∠ C A B = angA ∧ ∠ A B C = angB ∧ ∠ B C A = angC := (Iff.rfl)

/-! ### 3. Equivalence of Questions 1 and 2 and Parameter Invariance (Proposition 3) -/

private lemma li_perm_three {u v w : Euc3} (hli : LinearIndependent ℝ ![u, v, w]) :
    LinearIndependent ℝ ![v, w, u] ∧ LinearIndependent ℝ ![w, u, v] ∧
      LinearIndependent ℝ ![v, w] ∧ LinearIndependent ℝ ![w, u] ∧ LinearIndependent ℝ ![u, v] := by
  have hcomp : ∀ {k : ℕ} (f : Fin k → Fin 3), Function.Injective f →
      LinearIndependent ℝ (![u, v, w] ∘ f) := fun f hf ↦ hli.comp f hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert hcomp ![1, 2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![2, 0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![1, 2] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl
  · convert hcomp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
private lemma eq_zero_of_mem_originLine_and_span_pair {u v w x : Euc3}
    (hli : LinearIndependent ℝ ![u, v, w]) (hx₁ : x ∈ originLine u)
    (hx₂ : x ∈ Submodule.span ℝ {v, w}) : x = 0 := by
  obtain ⟨a, rfl⟩ := mem_originLine.1 hx₁; obtain ⟨b, c, hbc⟩ := Submodule.mem_span_pair.1 hx₂
  have h0 : a • u + (-b) • v + (-c) • w = 0 := by
    rw [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact sub_eq_zero.2 (by rw [← hbc]; abel)
  have hlin := Fintype.linearIndependent_iff.1 hli ![a, -b, -c]
    (by simpa [Fin.sum_univ_three, add_assoc] using h0) 0
  simpa using congrArg (· • u) hlin
private lemma mem_originLine_of_mem_span_pairs {u v w x : Euc3}
    (hli : LinearIndependent ℝ ![u, v, w])
    (hx₁ : x ∈ Submodule.span ℝ {v, w}) (hx₂ : x ∈ Submodule.span ℝ {w, u}) :
    x ∈ originLine w := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx₁
  obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 hx₂
  have h0 : (-d) • u + a • v + (b - c) • w = 0 := by
    calc (-d) • u + a • v + (b - c) • w = (a • v + b • w) - (c • w + d • u) := by module
      _ = x - x := by rw [hab, hcd]
      _ = 0 := sub_self x
  have ha0 : a = 0 := by
    simpa using Fintype.linearIndependent_iff.1 hli ![-d, a, b - c]
      (by simpa [Fin.sum_univ_three, add_assoc] using h0) 1
  exact mem_originLine.2 ⟨b, by simpa [ha0] using hab⟩
private noncomputable def unitDir (v : Euc3) (hv : v ≠ 0) : Sphere2 :=
  ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_pos.2 (norm_pos_iff.2 hv)).le,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
private lemma coe_unitDir (v : Euc3) (hv : v ≠ 0) : (unitDir v hv : Euc3) = ‖v‖⁻¹ • v := rfl
private lemma norm_smul_unitDir (v : Euc3) (hv : v ≠ 0) : ‖v‖ • (unitDir v hv : Euc3) = v :=
  smul_inv_smul₀ (norm_ne_zero_iff.2 hv) v
private lemma sub_mem_span_pair_of_mem_originLine {x y : Euc3} {q u : Sphere2}
    (hx : x ∈ originLine (q : Euc3)) (hy : y ∈ originLine (u : Euc3)) :
    x - y ∈ Submodule.span ℝ {(q : Euc3), (u : Euc3)} := by
  obtain ⟨cx, rfl⟩ := mem_originLine.1 hx; obtain ⟨cy, rfl⟩ := mem_originLine.1 hy
  exact Submodule.sub_mem _ (Submodule.smul_mem _ cx (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ cy (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
private lemma solid_angles_of_pos_smul {C : Set Sphere2} {p₁ p₂ p₃ : Sphere2}
    {angC angA angB r₁ r₂ r₃ : ℝ} {A B C_pt : Euc3}
    (hcyc : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hBC : B - C_pt = r₁ • (p₁ : Euc3)) (hAC : A - C_pt = r₂ • (p₂ : Euc3))
    (hAB : A - B = r₃ • (p₃ : Euc3)) :
    A ≠ B ∧ B ≠ C_pt ∧ C_pt ≠ A ∧
      ∠ C_pt A B = angA ∧ ∠ A B C_pt = angB ∧ ∠ B C_pt A = angC := by
  refine ⟨sub_ne_zero.1 (hAB ▸ smul_ne_zero hr₃.ne' (coe_sphere2_ne_zero p₃)),
    sub_ne_zero.1 (hBC ▸ smul_ne_zero hr₁.ne' (coe_sphere2_ne_zero p₁)),
    (sub_ne_zero.1 (hAC ▸ smul_ne_zero hr₂.ne' (coe_sphere2_ne_zero p₂))).symm, ?_, ?_, ?_⟩
  · change InnerProductGeometry.angle (C_pt - A) (B - A) = angA
    rw [show C_pt - A = r₂ • -(p₂ : Euc3) by rw [smul_neg, ← hAC, neg_sub],
      show B - A = r₃ • -(p₃ : Euc3) by rw [smul_neg, ← hAB, neg_sub],
      InnerProductGeometry.angle_smul_left_of_pos _ _ hr₂,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hr₃, InnerProductGeometry.angle_neg_neg,
      ← Metric.sphericalDist_one]; exact hcyc.sphericalDist_second_third
  · change InnerProductGeometry.angle (A - B) (C_pt - B) = angB
    have hCB : C_pt - B = r₁ • ((-p₁ : Sphere2) : Euc3) := by
      rw [coe_neg_sphere, smul_neg, ← hBC, neg_sub]
    rw [hAB, hCB, InnerProductGeometry.angle_smul_left_of_pos _ _ hr₃,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hr₁, ← Metric.sphericalDist_one]
    exact hcyc.sphericalDist_third_neg_first
  · change InnerProductGeometry.angle (B - C_pt) (A - C_pt) = angC
    rw [hBC, hAC, InnerProductGeometry.angle_smul_left_of_pos _ _ hr₁,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hr₂, ← Metric.sphericalDist_one]
    exact hcyc.sphericalDist_first_second

private lemma cyclic_greatCircle_of_solid_triangle {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    {A B C_pt : Euc3} (hA_mem : A ∈ originLine (q₁ : Euc3))
    (hB_mem : B ∈ originLine (q₂ : Euc3)) (hC_mem : C_pt ∈ originLine (q₃ : Euc3))
    (hneAB : A ≠ B) (hneBC : B ≠ C_pt) (hneCA : C_pt ≠ A)
    (hangB : ∠ A B C_pt = angB) (hangC : ∠ B C_pt A = angC) :
    ∃ (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2),
      p₁ ∈ C ∩ sideGreatCircle q₂ q₃ ∧ p₂ ∈ C ∩ sideGreatCircle q₃ q₁ ∧
      p₃ ∈ C ∩ sideGreatCircle q₁ q₂ ∧ HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB ∧
      (A ≠ 0 → C ≠ sideGreatCircle q₂ q₃) ∧ (B ≠ 0 → C ≠ sideGreatCircle q₃ q₁) ∧
      (C_pt ≠ 0 → C ≠ sideGreatCircle q₁ q₂) := by
  set p₁ := unitDir (B - C_pt) (sub_ne_zero.2 hneBC)
  set p₂ := unitDir (A - C_pt) (sub_ne_zero.2 hneCA.symm)
  set p₃ := unitDir (A - B) (sub_ne_zero.2 hneAB)
  set d₁ : ℝ := ‖B - C_pt‖; set d₂ : ℝ := ‖A - C_pt‖; set d₃ : ℝ := ‖A - B‖
  have hd₁ : 0 < d₁ := norm_pos_iff.2 (sub_ne_zero.2 hneBC)
  have hd₂ : 0 < d₂ := norm_pos_iff.2 (sub_ne_zero.2 hneCA.symm)
  have hd₃ : 0 < d₃ := norm_pos_iff.2 (sub_ne_zero.2 hneAB)
  have hp₁_vec : d₁ • (p₁ : Euc3) = B - C_pt := norm_smul_unitDir _ _
  have hp₂_vec : d₂ • (p₂ : Euc3) = A - C_pt := norm_smul_unitDir _ _
  have hp₃_vec : d₃ • (p₃ : Euc3) = A - B := norm_smul_unitDir _ _
  have hip₁₂ : ⟪(p₁ : Euc3), (p₂ : Euc3)⟫ = Real.cos angC := by
    rw [inner_coe_eq_cos_sphericalDist, Metric.sphericalDist_one,
      ← InnerProductGeometry.angle_smul_left_of_pos (p₁ : Euc3) (p₂ : Euc3) hd₁,
      ← InnerProductGeometry.angle_smul_right_of_pos _ (p₂ : Euc3) hd₂, hp₁_vec, hp₂_vec]
    exact congrArg Real.cos hangC
  have hip₃₁ : ⟪(p₃ : Euc3), (p₁ : Euc3)⟫ = Real.cos (angC + angA) := by
    have hneg := inner_coe_eq_cos_sphericalDist p₃ (-p₁)
    rw [Metric.sphericalDist_one, ← InnerProductGeometry.angle_smul_left_of_pos (p₃ : Euc3) _ hd₃,
      ← InnerProductGeometry.angle_smul_right_of_pos _ _ hd₁, hp₃_vec, coe_neg_sphere, smul_neg,
      hp₁_vec, neg_sub, show InnerProductGeometry.angle (A - B) (C_pt - B) = angB from hangB,
      inner_neg_right] at hneg
    rw [show angC + angA = Real.pi - angB by linarith, Real.cos_pi_sub]; linarith
  have hsinC := Real.sin_pos_of_pos_of_lt_pi hC (by linarith)
  have hv_norm_eq : ‖(p₂ : Euc3) - Real.cos angC • (p₁ : Euc3)‖ = Real.sin angC := by
    have hsq : ‖(p₂ : Euc3) - Real.cos angC • (p₁ : Euc3)‖ ^ 2 = Real.sin angC ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; simp only [inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]; rw [real_inner_self_eq_norm_sq (p₁ : Euc3),
        real_inner_self_eq_norm_sq (p₂ : Euc3), norm_coe_sphere2 p₁, norm_coe_sphere2 p₂,
        real_inner_comm (p₁ : Euc3) (p₂ : Euc3), hip₁₂]
      linear_combination -Real.sin_sq_add_cos_sq angC
    nlinarith [norm_nonneg ((p₂ : Euc3) - Real.cos angC • (p₁ : Euc3)), hsinC]
  have hv_ne : (p₂ : Euc3) - Real.cos angC • (p₁ : Euc3) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hv_norm_eq; linarith
  set v : Sphere2 := unitDir ((p₂ : Euc3) - Real.cos angC • (p₁ : Euc3)) hv_ne
  have huv_orth : ⟪(p₁ : Euc3), (v : Euc3)⟫ = 0 := by
    rw [coe_unitDir ((p₂ : Euc3) - Real.cos angC • (p₁ : Euc3)) hv_ne, hv_norm_eq,
      real_inner_smul_right, inner_sub_right, real_inner_smul_right, hip₁₂,
      real_inner_self_eq_norm_sq, norm_coe_sphere2 p₁]; ring
  set C : Set Sphere2 := Set.range (TauCeti.greatCircle p₁ v huv_orth)
  have hp₂_eq : p₂ = TauCeti.greatCircle p₁ v huv_orth angC := Subtype.ext <| by
    rw [TauCeti.coe_greatCircle_apply,
      coe_unitDir ((p₂ : Euc3) - Real.cos angC • (p₁ : Euc3)) hv_ne, hv_norm_eq,
      smul_inv_smul₀ hsinC.ne']; abel
  have hp₃_eq : p₃ = TauCeti.greatCircle p₁ v huv_orth (angC + angA) := by
    have hp₃_comb : (p₃ : Euc3) = (d₃⁻¹ * d₂ * Real.cos angC - d₃⁻¹ * d₁) • (p₁ : Euc3) +
        (d₃⁻¹ * d₂ * Real.sin angC) • (v : Euc3) := by
      have hsub : (p₃ : Euc3) = d₃⁻¹ • (d₂ • (p₂ : Euc3) - d₁ • (p₁ : Euc3)) := by
        rw [hp₂_vec, hp₁_vec, sub_sub_sub_cancel_right]; rfl
      have hp₂_v : (p₂ : Euc3) = Real.cos angC • (p₁ : Euc3) + Real.sin angC • (v : Euc3) := by
        simpa [TauCeti.coe_greatCircle_apply] using congrArg Subtype.val hp₂_eq
      rw [hsub, hp₂_v]; module
    have ha : d₃⁻¹ * d₂ * Real.cos angC - d₃⁻¹ * d₁ = Real.cos (angC + angA) := by
      have hi := hip₃₁; rw [hp₃_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_coe_sphere2 p₁, real_inner_comm (p₁ : Euc3) (v : Euc3),
        huv_orth] at hi; linarith
    have hb_sq : (d₃⁻¹ * d₂ * Real.sin angC) ^ 2 = Real.sin (angC + angA) ^ 2 := by
      have hn1 : ⟪(p₃ : Euc3), (p₃ : Euc3)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_coe_sphere2 p₃, one_pow]
      rw [hp₃_comb, ha] at hn1; simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at hn1; rw [real_inner_self_eq_norm_sq (p₁ : Euc3),
        real_inner_self_eq_norm_sq (v : Euc3), norm_coe_sphere2 p₁, norm_coe_sphere2 v,
        real_inner_comm (p₁ : Euc3) (v : Euc3), huv_orth] at hn1
      linear_combination hn1 - Real.sin_sq_add_cos_sq (angC + angA)
    have hsinCA := Real.sin_pos_of_pos_of_lt_pi (x := angC + angA) (by linarith) (by linarith)
    have hb : d₃⁻¹ * d₂ * Real.sin angC = Real.sin (angC + angA) := by
      have hb_pos : 0 < d₃⁻¹ * d₂ * Real.sin angC := by positivity
      nlinarith [hb_sq, hb_pos, hsinCA]
    exact Subtype.ext (by rw [TauCeti.coe_greatCircle_apply, hp₃_comb, ha, hb])
  have hcyc : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB :=
    ⟨hA, hB, hC, hsum, p₁, v, huv_orth, rfl, (TauCeti.greatCircle_zero _ _ _).symm, hp₂_eq, hp₃_eq⟩
  have hC_span : C = {x : Sphere2 | (x : Euc3) ∈ Submodule.span ℝ {(p₁ : Euc3), (v : Euc3)}} :=
    TauCeti.range_greatCircle p₁ v huv_orth
  have hAC_W : A - C_pt ∈ Submodule.span ℝ {(p₁ : Euc3), (v : Euc3)} :=
    hp₂_vec ▸ Submodule.smul_mem _ d₂ (by have hm := hcyc.mem_second; rwa [hC_span] at hm)
  have hBC_W : B - C_pt ∈ Submodule.span ℝ {(p₁ : Euc3), (v : Euc3)} :=
    hp₁_vec ▸ Submodule.smul_mem _ d₁ (Submodule.subset_span (Set.mem_insert _ _))
  obtain ⟨hli₂₃₁, hli₃₁₂, _, _, _⟩ := li_perm_three hli
  have hne_side : ∀ {q u w : Sphere2} {X Y : Euc3},
      LinearIndependent ℝ ![(q : Euc3), (u : Euc3), (w : Euc3)] →
      X ∈ originLine (q : Euc3) → X ≠ 0 → Y ∈ Submodule.span ℝ {(u : Euc3), (w : Euc3)} →
      X - Y ∈ Submodule.span ℝ {(p₁ : Euc3), (v : Euc3)} → C ≠ sideGreatCircle u w := by
    intro q u w X Y hli' hXm hX0 hYm hXY hCeq
    rw [hC_span, sideGreatCircle_def, Metric.sphere_inter_submodule_inj one_pos] at hCeq
    exact hX0 (eq_zero_of_mem_originLine_and_span_pair hli' hXm
      ((sub_add_cancel X Y) ▸ Submodule.add_mem _ (hCeq ▸ hXY) hYm))
  have hm_l_span : ∀ {X : Euc3} {q u : Sphere2}, X ∈ originLine (q : Euc3) →
      X ∈ Submodule.span ℝ {(q : Euc3), (u : Euc3)} := fun hX ↦ by
    obtain ⟨c, rfl⟩ := mem_originLine.1 hX
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_insert _ _))
  refine ⟨C, p₁, p₂, p₃,
    ⟨hcyc.mem_first, Submodule.smul_mem _ _ (sub_mem_span_pair_of_mem_originLine hB_mem hC_mem)⟩,
    ⟨hcyc.mem_second, sideGreatCircle_comm q₃ q₁ ▸
      Submodule.smul_mem _ _ (sub_mem_span_pair_of_mem_originLine hA_mem hC_mem)⟩,
    ⟨hcyc.mem_third, Submodule.smul_mem _ _ (sub_mem_span_pair_of_mem_originLine hA_mem hB_mem)⟩,
    hcyc, fun hA0 ↦ hne_side hli hA_mem hA0 (Set.pair_comm (q₂ : Euc3) _ ▸ hm_l_span hC_mem) hAC_W,
    fun hB0 ↦ hne_side hli₂₃₁ hB_mem hB0 (hm_l_span hC_mem) hBC_W, fun hC0 ↦
      hne_side hli₃₁₂ hC_mem hC0 (hm_l_span hA_mem)
        (by simpa only [neg_sub] using Submodule.neg_mem _ hAC_W)⟩

private lemma mem_originLine_of_mem_inter_ne {C C' : Set Sphere2} {p : Sphere2}
    {W W' : Submodule ℝ Euc3} (hC : Metric.IsGreatSubsphere 1 1 C)
    (hC' : Metric.IsGreatSubsphere 1 1 C') (hCW : C = {x : Sphere2 | (x : Euc3) ∈ W})
    (hC'W' : C' = {x : Sphere2 | (x : Euc3) ∈ W'}) (hne : C ≠ C') (hp : p ∈ C ∩ C')
    (v : Euc3) (hvW : v ∈ W) (hvW' : v ∈ W') : v ∈ originLine (p : Euc3) := by
  by_cases hv0 : v = 0
  · subst hv0; exact Submodule.zero_mem _
  · let q : Sphere2 := unitDir v hv0
    have hq_inter : q ∈ C ∩ C' := by rw [hCW, hC'W']; exact ⟨W.smul_mem _ hvW, W'.smul_mem _ hvW'⟩
    rw [inter_eq_pair_of_isGreatSubsphere_ne hC hC' hne hp] at hq_inter
    rcases hq_inter with hqp | hqp
    · exact mem_originLine.2 ⟨‖v‖, by rw [← congrArg Subtype.val hqp, norm_smul_unitDir]⟩
    · refine mem_originLine.2 ⟨-‖v‖, ?_⟩
      have hval : (q : Euc3) = -(p : Euc3) := by simpa using congrArg Subtype.val hqp
      rw [neg_smul, ← smul_neg, ← hval, norm_smul_unitDir]
private lemma mem_span_orthonormal_of_inner_cross_eq_zero {u v : Sphere2}
    (huv : ⟪(u : Euc3), (v : Euc3)⟫ = 0) {x : Euc3}
    (hxn : ⟪x, (u : Euc3).cross (v : Euc3)⟫ = 0) :
    x ∈ Submodule.span ℝ {(u : Euc3), (v : Euc3)} := by
  set n : Euc3 := (u : Euc3).cross (v : Euc3)
  have hn2 : ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_cross, norm_coe_sphere2 u,
      norm_coe_sphere2 v, huv]; ring
  have h1 := EuclideanSpace.cross_cross_left x n n
  rw [hxn, hn2, zero_smul, one_smul, zero_sub] at h1
  have h2 := EuclideanSpace.cross_cross_right (x.cross n) (u : Euc3) (v : Euc3)
  have hx_eq : x = (-⟪x.cross n, (v : Euc3)⟫) • (u : Euc3) +
      ⟪x.cross n, (u : Euc3)⟫ • (v : Euc3) := by
    have hneg : x = -((x.cross n).cross n) := by rw [h1, neg_neg]
    conv_lhs => rw [hneg, h2]
    module
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma solid_nonzero_of_transverse_spherical {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} {C : Set Sphere2} {p₁ p₂ p₃ : Sphere2}
    (hne₁ : C ≠ sideGreatCircle q₂ q₃) (hne₂ : C ≠ sideGreatCircle q₃ q₁)
    (hne₃ : C ≠ sideGreatCircle q₁ q₂)
    (hp₁ : p₁ ∈ C ∩ sideGreatCircle q₂ q₃) (hp₂ : p₂ ∈ C ∩ sideGreatCircle q₃ q₁)
    (hp₃ : p₃ ∈ C ∩ sideGreatCircle q₁ q₂)
    (hcyc : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB) :
    SolidNonzeroTriangleQuestion
      (originLine (q₁ : Euc3)) (originLine (q₂ : Euc3)) (originLine (q₃ : Euc3))
      angA angB angC := by
  have hC_sub := hcyc.isGreatSubsphere; have hinj := hcyc.injective_six_points
  have hsin_eq := hcyc.sin_smul_eq
  obtain ⟨hA, hB, hC, hsum, u, v, huv, hC_range, hp₁_u, hp₂_uv, hp₃_uv⟩ := hcyc
  obtain ⟨_, _, hli₂₃, hli₃₁, hli₁₂⟩ := li_perm_three hli
  have hC₁_sub := isGreatSubsphere_sideGreatCircle hli₂₃
  have hC₂_sub := isGreatSubsphere_sideGreatCircle hli₃₁
  have hC₃_sub := isGreatSubsphere_sideGreatCircle hli₁₂
  set W : Submodule ℝ Euc3 := Submodule.span ℝ {(u : Euc3), (v : Euc3)}
  have hCW : C = {x : Sphere2 | (x : Euc3) ∈ W} :=
    hC_range.symm.trans (TauCeti.range_greatCircle u v huv)
  set n : Euc3 := (u : Euc3).cross (v : Euc3)
  have hqn_ne : ∀ {q : Sphere2} {C' C'' : Set Sphere2} {p' p'' : Sphere2},
      p' ≠ p'' → p' ≠ -p'' → Metric.IsGreatSubsphere 1 1 C' → Metric.IsGreatSubsphere 1 1 C'' →
      C ≠ C' → C ≠ C'' → p' ∈ C ∩ C' → p'' ∈ C ∩ C'' → q ∈ C' → q ∈ C'' → ⟪(q : Euc3), n⟫ ≠ 0 := by
    intro q C' C'' p' p'' hne_p hneg_p hC' hC'' hne' hne'' hp' hp'' hq' hq'' h0
    have hqC : q ∈ C := hCW ▸ mem_span_orthonormal_of_inner_cross_eq_zero huv h0
    have h1 : q ∈ C ∩ C' := ⟨hqC, hq'⟩; have h2 : q ∈ C ∩ C'' := ⟨hqC, hq''⟩
    rw [inter_eq_pair_of_isGreatSubsphere_ne hC_sub hC' hne' hp'] at h1
    rw [inter_eq_pair_of_isGreatSubsphere_ne hC_sub hC'' hne'' hp''] at h2
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
    · exact hne_p heq
    · exact hneg_p heq
    · exact hneg_p (neg_eq_iff_eq_neg.1 heq)
    · exact hne_p (neg_inj.1 heq)
  have hm1 : ∀ {a b : Sphere2}, (a : Euc3) ∈ Submodule.span ℝ {(a : Euc3), (b : Euc3)} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hm2 : ∀ {a b : Sphere2}, (b : Euc3) ∈ Submodule.span ℝ {(a : Euc3), (b : Euc3)} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hq₁n : ⟪(q₁ : Euc3), n⟫ ≠ 0 :=
    hqn_ne (hinj.ne (by decide : (1 : Fin 6) ≠ 2)) (hinj.ne (by decide : (1 : Fin 6) ≠ 5))
      hC₂_sub hC₃_sub hne₂ hne₃ hp₂ hp₃ hm2 hm1
  have hq₂n : ⟪(q₂ : Euc3), n⟫ ≠ 0 :=
    hqn_ne (hinj.ne (by decide : (0 : Fin 6) ≠ 2)) (hinj.ne (by decide : (0 : Fin 6) ≠ 5))
      hC₁_sub hC₃_sub hne₁ hne₃ hp₁ hp₃ hm1 hm2
  have hq₃n : ⟪(q₃ : Euc3), n⟫ ≠ 0 :=
    hqn_ne (hinj.ne (by decide : (0 : Fin 6) ≠ 1)) (hinj.ne (by decide : (0 : Fin 6) ≠ 4))
      hC₁_sub hC₂_sub hne₁ hne₂ hp₁ hp₂ hm2 hm1
  let X : Sphere2 → Euc3 := fun q ↦ ⟪(q : Euc3), n⟫⁻¹ • (q : Euc3)
  have hX_ne : ∀ {q : Sphere2}, ⟪(q : Euc3), n⟫ ≠ 0 → X q ≠ 0 :=
    fun hqn ↦ smul_ne_zero (inv_ne_zero hqn) (coe_sphere2_ne_zero _)
  have hX_n : ∀ {q : Sphere2}, ⟪(q : Euc3), n⟫ ≠ 0 → ⟪X q, n⟫ = 1 :=
    fun hqn ↦ by dsimp [X]; rw [real_inner_smul_left, inv_mul_cancel₀ hqn]
  have hX_mem : ∀ q : Sphere2, X q ∈ originLine (q : Euc3) := fun _ ↦ mem_originLine.2 ⟨_, rfl⟩
  have hμ_ex : ∀ {p' a b : Sphere2} {X' X'' : Euc3},
      Metric.IsGreatSubsphere 1 1 (sideGreatCircle a b) → C ≠ sideGreatCircle a b →
      p' ∈ C ∩ sideGreatCircle a b → ⟪X', n⟫ = 1 → ⟪X'', n⟫ = 1 →
      X' - X'' ∈ Submodule.span ℝ {(a : Euc3), (b : Euc3)} →
      ∃ μ : ℝ, μ • (p' : Euc3) = X' - X'' := by
    intro p' a b X' X'' hCg hne hp' h1 h2 hspan
    exact mem_originLine.1 <| mem_originLine_of_mem_inter_ne hC_sub hCg hCW
      (sideGreatCircle_def a b) hne hp' (X' - X'')
      (mem_span_orthonormal_of_inner_cross_eq_zero huv (by rw [inner_sub_left, h1, h2, sub_self]))
      hspan
  obtain ⟨μ₁, hμ₁⟩ := hμ_ex hC₁_sub hne₁ hp₁ (hX_n hq₂n) (hX_n hq₃n)
    (sub_mem_span_pair_of_mem_originLine (hX_mem q₂) (hX_mem q₃))
  obtain ⟨μ₂, hμ₂⟩ := hμ_ex hC₂_sub hne₂ hp₂ (hX_n hq₁n) (hX_n hq₃n)
    (by rw [Set.pair_comm]; exact sub_mem_span_pair_of_mem_originLine (hX_mem q₁) (hX_mem q₃))
  obtain ⟨μ₃, hμ₃⟩ := hμ_ex hC₃_sub hne₃ hp₃ (hX_n hq₁n) (hX_n hq₂n)
    (sub_mem_span_pair_of_mem_originLine (hX_mem q₁) (hX_mem q₂))
  have hμ₂_ne : μ₂ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hμ₂
    exact hX_ne hq₁n (eq_zero_of_mem_originLine_and_span_pair hli (hX_mem q₁)
      (sub_eq_zero.1 hμ₂.symm ▸ Submodule.smul_mem _ _ hm2))
  have hμ_rel : μ₁ • (p₁ : Euc3) + μ₃ • (p₃ : Euc3) = μ₂ • (p₂ : Euc3) := by
    rw [hμ₁, hμ₂, hμ₃]; abel
  have hsinA_pos := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsinB_pos := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsinC_pos := Real.sin_pos_of_pos_of_lt_pi hC (by linarith)
  have hcomb0 : (μ₁ * Real.sin angB - μ₂ * Real.sin angA) • (p₁ : Euc3) +
      (μ₃ * Real.sin angB - μ₂ * Real.sin angC) • (p₃ : Euc3) = 0 := by
    calc (μ₁ * Real.sin angB - μ₂ * Real.sin angA) • (p₁ : Euc3) +
          (μ₃ * Real.sin angB - μ₂ * Real.sin angC) • (p₃ : Euc3)
        = Real.sin angB • (μ₁ • (p₁ : Euc3) + μ₃ • (p₃ : Euc3)) -
            μ₂ • (Real.sin angA • (p₁ : Euc3) + Real.sin angC • (p₃ : Euc3)) := by module
      _ = 0 := by rw [hμ_rel, hsin_eq]; module
  have hμ₃_eq : μ₃ * Real.sin angB = μ₂ * Real.sin angC := by
    have hiv : ⟪(μ₁ * Real.sin angB - μ₂ * Real.sin angA) • (p₁ : Euc3) +
        (μ₃ * Real.sin angB - μ₂ * Real.sin angC) • (p₃ : Euc3), (v : Euc3)⟫ = 0 := by
      rw [hcomb0, inner_zero_left]
    rw [hp₁_u, hp₃_uv, TauCeti.greatCircle_zero, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, huv, TauCeti.inner_greatCircle_right,
      show angC + angA = Real.pi - angB by linarith, Real.sin_pi_sub, mul_zero, zero_add] at hiv
    exact sub_eq_zero.1 ((mul_eq_zero.1 hiv).resolve_right hsinB_pos.ne')
  have hμ₁_eq : μ₁ * Real.sin angB = μ₂ * Real.sin angA := by
    rw [sub_eq_zero.2 hμ₃_eq, zero_smul, add_zero, smul_eq_zero] at hcomb0
    exact sub_eq_zero.1 (hcomb0.resolve_right (coe_sphere2_ne_zero p₁))
  have hcyc' : HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB :=
    ⟨hA, hB, hC, hsum, u, v, huv, hC_range, hp₁_u, hp₂_uv, hp₃_uv⟩
  let s : ℝ := if 0 < μ₂ then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hsμ₂ : 0 < s * μ₂ := by
    dsimp [s]; split_ifs with hpos; · linarith
    · linarith [lt_of_le_of_ne (not_lt.1 hpos) hμ₂_ne]
  have hsμ₁ : s * μ₁ * Real.sin angB = s * μ₂ * Real.sin angA := by linear_combination s * hμ₁_eq
  have hsμ₃ : s * μ₃ * Real.sin angB = s * μ₂ * Real.sin angC := by linear_combination s * hμ₃_eq
  have ⟨hneAB, hneBC, hneCA, haA, haB, haC⟩ := solid_angles_of_pos_smul hcyc'
    (r₁ := s * μ₁) (r₂ := s * μ₂) (r₃ := s * μ₃) (by nlinarith) hsμ₂ (by nlinarith)
    (A := s • X q₁) (B := s • X q₂) (C_pt := s • X q₃)
    (by rw [← smul_sub, ← hμ₁, smul_smul]) (by rw [← smul_sub, ← hμ₂, smul_smul])
    (by rw [← smul_sub, ← hμ₃, smul_smul])
  exact ⟨s • X q₁, Submodule.smul_mem _ _ (hX_mem q₁), s • X q₂, Submodule.smul_mem _ _ (hX_mem q₂),
    s • X q₃, Submodule.smul_mem _ _ (hX_mem q₃), smul_ne_zero hs_ne (hX_ne hq₁n),
    smul_ne_zero hs_ne (hX_ne hq₂n), smul_ne_zero hs_ne (hX_ne hq₃n),
    hneAB, hneBC, hneCA, haA, haB, haC⟩
/-- **Transverse Refinement of Proposition 3**: for linearly independent `q₁, q₂, q₃` on the unit
sphere in `ℝ³` and positive angles `angA, angB, angC` summing to `π`,
`TransverseSphericalQuestion` holds if and only if `SolidNonzeroTriangleQuestion` holds. -/
theorem transverseSphericalQuestion_iff_solidNonzeroTriangleQuestion
    {q₁ q₂ q₃ : Sphere2} (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    TransverseSphericalQuestion
      (sideGreatCircle q₂ q₃) (sideGreatCircle q₃ q₁) (sideGreatCircle q₁ q₂) angA angB angC ↔
    SolidNonzeroTriangleQuestion
      (originLine (q₁ : Euc3)) (originLine (q₂ : Euc3)) (originLine (q₃ : Euc3)) angA angB angC :=
  ⟨fun ⟨_, _, _, _, hne₁, hne₂, hne₃, hp₁, hp₂, hp₃, hcyc⟩ ↦
      solid_nonzero_of_transverse_spherical hli hne₁ hne₂ hne₃ hp₁ hp₂ hp₃ hcyc,
    fun ⟨_, hAm, _, hBm, _, hCm, hA0, hB0, hC0, hAB, hBC, hCA, _, hangB, hangC⟩ ↦ by
      obtain ⟨C, p₁, p₂, p₃, hp₁, hp₂, hp₃, hcyc, hne₁, hne₂, hne₃⟩ :=
        cyclic_greatCircle_of_solid_triangle hli hA hB hC hsum hAm hBm hCm hAB hBC hCA hangB hangC
      exact ⟨C, p₁, p₂, p₃, hne₁ hA0, hne₂ hB0, hne₃ hC0, hp₁, hp₂, hp₃, hcyc⟩⟩
/-- **Equivalence of Questions 1 and 2 (Proposition 3)**: for linearly independent `q₁, q₂, q₃` on
the unit sphere in `ℝ³` and positive angles `angA, angB, angC` summing to `π`, Question 1 on the
side great circles is equivalent to Question 2 on the spanned origin lines. -/
theorem sphericalGreatCircleQuestion_iff_solidTriangleQuestion
    {q₁ q₂ q₃ : Sphere2} (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)])
    {angA angB angC : ℝ} (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) :
    SphericalGreatCircleQuestion
      (sideGreatCircle q₂ q₃) (sideGreatCircle q₃ q₁) (sideGreatCircle q₁ q₂) angA angB angC ↔
    SolidTriangleQuestion (originLine (q₁ : Euc3)) (originLine (q₂ : Euc3))
      (originLine (q₃ : Euc3)) angA angB angC := by
  refine ⟨?_, fun ⟨_, hAm, _, hBm, _, hCm, hAB, hBC, hCA, _, hangB, hangC⟩ ↦ ?_⟩
  · rintro ⟨C, p₁, p₂, p₃, hp₁, hp₂, hp₃, hcyc⟩
    have hsA := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
    have hsB := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
    have hsC := Real.sin_pos_of_pos_of_lt_pi hC (by linarith)
    have hsin_eq := hcyc.sin_smul_eq
    obtain ⟨hli₂₃₁, hli₃₁₂, _, _, _⟩ := li_perm_three hli
    have hl : ∀ {a b c p : Sphere2}, LinearIndependent ℝ ![(a : Euc3), (b : Euc3), (c : Euc3)] →
        p ∈ sideGreatCircle b c → p ∈ sideGreatCircle a c → (p : Euc3) ∈ originLine (c : Euc3) :=
      fun hli' h1 h2 ↦ mem_originLine_of_mem_span_pairs hli' h1 (by simpa [Set.pair_comm] using h2)
    by_cases hC₁ : C = sideGreatCircle q₂ q₃
    · subst hC₁
      have ⟨hAB, hBC, hCA, haA, haB, haC⟩ := solid_angles_of_pos_smul hcyc hsA hsB hsC
        (A := 0) (B := -(Real.sin angC • (p₃ : Euc3)))
        (C_pt := -(Real.sin angB • (p₂ : Euc3))) (by rw [← hsin_eq]; abel) (by abel) (by abel)
      exact ⟨0, Submodule.zero_mem _, _, Submodule.neg_mem _ (Submodule.smul_mem _ _
          (hl hli₃₁₂ hp₃.2 (sideGreatCircle_comm q₂ q₃ ▸ hp₃.1))),
        _, Submodule.neg_mem _ (Submodule.smul_mem _ _
          (hl hli hp₂.1 (sideGreatCircle_comm q₃ q₁ ▸ hp₂.2))), hAB, hBC, hCA, haA, haB, haC⟩
    · by_cases hC₂ : C = sideGreatCircle q₃ q₁
      · subst hC₂
        have ⟨hAB, hBC, hCA, haA, haB, haC⟩ := solid_angles_of_pos_smul hcyc hsA hsB hsC
          (A := Real.sin angC • (p₃ : Euc3)) (B := 0) (C_pt := -(Real.sin angA • (p₁ : Euc3)))
          (by abel) (by rw [← hsin_eq]; abel) (by abel)
        exact ⟨_, Submodule.smul_mem _ _ (hl hli₂₃₁ hp₃.1 (sideGreatCircle_comm q₁ q₂ ▸ hp₃.2)),
          0, Submodule.zero_mem _, _, Submodule.neg_mem _ (Submodule.smul_mem _ _
            (hl hli hp₁.2 (sideGreatCircle_comm q₃ q₁ ▸ hp₁.1))), hAB, hBC, hCA, haA, haB, haC⟩
      · by_cases hC₃ : C = sideGreatCircle q₁ q₂
        · subst hC₃
          have ⟨hAB, hBC, hCA, haA, haB, haC⟩ := solid_angles_of_pos_smul hcyc hsA hsB hsC
            (A := Real.sin angB • (p₂ : Euc3)) (B := Real.sin angA • (p₁ : Euc3)) (C_pt := 0)
            (by abel) (by abel) (by rw [← hsin_eq]; abel)
          exact ⟨_, Submodule.smul_mem _ _ (hl hli₂₃₁ hp₂.2 (sideGreatCircle_comm q₁ q₂ ▸ hp₂.1)),
            _, Submodule.smul_mem _ _ (hl hli₃₁₂ hp₁.1 (sideGreatCircle_comm q₂ q₃ ▸ hp₁.2)),
            0, Submodule.zero_mem _, hAB, hBC, hCA, haA, haB, haC⟩
        · obtain ⟨A, hAm, B, hBm, C_pt, hCm, _, _, _, hAB, hBC, hCA, haA, haB, haC⟩ :=
            solid_nonzero_of_transverse_spherical hli hC₁ hC₂ hC₃ hp₁ hp₂ hp₃ hcyc
          exact ⟨A, hAm, B, hBm, C_pt, hCm, hAB, hBC, hCA, haA, haB, haC⟩
  · obtain ⟨C, p₁, p₂, p₃, hp₁, hp₂, hp₃, hcyc, _, _, _⟩ :=
      cyclic_greatCircle_of_solid_triangle hli hA hB hC hsum hAm hBm hCm hAB hBC hCA hangB hangC
    exact ⟨C, p₁, p₂, p₃, hp₁, hp₂, hp₃, hcyc⟩

private lemma congr_of_linearIsometryEquiv_imp {P : Sphere2 → Sphere2 → Sphere2 → Prop}
    {q₁ q₂ q₃ q'₁ q'₂ q'₃ : Sphere2}
    (h₂₃ : Metric.sphericalDist 1 q₂ q₃ = Metric.sphericalDist 1 q'₂ q'₃)
    (h₃₁ : Metric.sphericalDist 1 q₃ q₁ = Metric.sphericalDist 1 q'₃ q'₁)
    (h₁₂ : Metric.sphericalDist 1 q₁ q₂ = Metric.sphericalDist 1 q'₁ q'₂)
    (himp : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : Sphere2} (e : Euc3 ≃ₗᵢ[ℝ] Euc3),
      e.sphereEquiv 1 a₁ = b₁ → e.sphereEquiv 1 a₂ = b₂ → e.sphereEquiv 1 a₃ = b₃ →
      P a₁ a₂ a₃ → P b₁ b₂ b₃) :
    P q₁ q₂ q₃ ↔ P q'₁ q'₂ q'₃ := by
  obtain ⟨e, he₁, he₂, he₃⟩ := exists_linearIsometryEquiv_of_spherical_sides h₂₃ h₃₁ h₁₂
  have sym : ∀ {q q' : Sphere2}, e.sphereEquiv 1 q = q' → e.symm.sphereEquiv 1 q' = q := fun h ↦ by
    rw [← h, ← LinearIsometryEquiv.sphereEquiv_symm]; exact (e.sphereEquiv 1).symm_apply_apply _
  exact ⟨himp e he₁ he₂ he₃, himp e.symm (sym he₁) (sym he₂) (sym he₃)⟩

/-- **Invariance of Question 1 under spherical side lengths**: any two triples `(q₁, q₂, q₃)` and
`(q'₁, q'₂, q'₃)` on the unit sphere in `ℝ³` with equal pairwise intrinsic side lengths have the
same truth value for `SphericalGreatCircleQuestion`. -/
theorem sphericalGreatCircleQuestion_congr_of_spherical_sides {q₁ q₂ q₃ q'₁ q'₂ q'₃ : Sphere2}
    (h₂₃ : Metric.sphericalDist 1 q₂ q₃ = Metric.sphericalDist 1 q'₂ q'₃)
    (h₃₁ : Metric.sphericalDist 1 q₃ q₁ = Metric.sphericalDist 1 q'₃ q'₁)
    (h₁₂ : Metric.sphericalDist 1 q₁ q₂ = Metric.sphericalDist 1 q'₁ q'₂) {angA angB angC : ℝ} :
    SphericalGreatCircleQuestion
      (sideGreatCircle q₂ q₃) (sideGreatCircle q₃ q₁) (sideGreatCircle q₁ q₂) angA angB angC ↔
    SphericalGreatCircleQuestion (sideGreatCircle q'₂ q'₃) (sideGreatCircle q'₃ q'₁)
      (sideGreatCircle q'₁ q'₂) angA angB angC :=
  congr_of_linearIsometryEquiv_imp (P := fun a b c ↦ SphericalGreatCircleQuestion
    (sideGreatCircle b c) (sideGreatCircle c a) (sideGreatCircle a b) angA angB angC)
    h₂₃ h₃₁ h₁₂ fun e he₁ he₂ he₃ ⟨C, p₁, p₂, p₃, hp₁, hp₂, hp₃, hcyc⟩ ↦ by
      have hm : ∀ {p a b a' b' : Sphere2}, e.sphereEquiv 1 a = a' → e.sphereEquiv 1 b = b' →
          p ∈ C ∩ sideGreatCircle a b →
          e.sphereEquiv 1 p ∈ e.sphereEquiv 1 '' C ∩ sideGreatCircle a' b' := fun ha hb hp ↦ by
        rw [← ha, ← hb, ← map_sphereEquiv_sideGreatCircle]
        exact ⟨Set.mem_image_of_mem _ hp.1, Set.mem_image_of_mem _ hp.2⟩
      exact ⟨_, _, _, _, hm he₂ he₃ hp₁, hm he₃ he₁ hp₂, hm he₁ he₂ hp₃,
        hcyc.map_linearIsometryEquiv e⟩

/-- **Invariance of Question 2 under spherical side lengths**: any two triples `(q₁, q₂, q₃)` and
`(q'₁, q'₂, q'₃)` on the unit sphere in `ℝ³` with equal pairwise intrinsic side lengths have the
same truth value for `SolidTriangleQuestion` on their spanned origin lines. -/
theorem solidTriangleQuestion_congr_of_spherical_sides {q₁ q₂ q₃ q'₁ q'₂ q'₃ : Sphere2}
    (h₂₃ : Metric.sphericalDist 1 q₂ q₃ = Metric.sphericalDist 1 q'₂ q'₃)
    (h₃₁ : Metric.sphericalDist 1 q₃ q₁ = Metric.sphericalDist 1 q'₃ q'₁)
    (h₁₂ : Metric.sphericalDist 1 q₁ q₂ = Metric.sphericalDist 1 q'₁ q'₂) {angA angB angC : ℝ} :
    SolidTriangleQuestion
      (originLine (q₁ : Euc3)) (originLine (q₂ : Euc3)) (originLine (q₃ : Euc3)) angA angB angC ↔
    SolidTriangleQuestion (originLine (q'₁ : Euc3)) (originLine (q'₂ : Euc3))
      (originLine (q'₃ : Euc3)) angA angB angC :=
  congr_of_linearIsometryEquiv_imp (P := fun a b c ↦ SolidTriangleQuestion
    (originLine (a : Euc3)) (originLine (b : Euc3)) (originLine (c : Euc3)) angA angB angC)
    h₂₃ h₃₁ h₁₂ fun e he₁ he₂ he₃ ⟨A, hAm, B, hBm, C_pt, hCm, hAB, hBC, hCA, haA, haB, haC⟩ ↦ by
      have hm : ∀ {x : Euc3} {q q' : Sphere2}, e.sphereEquiv 1 q = q' →
          x ∈ originLine (q : Euc3) → e x ∈ originLine (q' : Euc3) := by
        intro x q q' hqq' hx
        have hq_val : e.toLinearMap (q : Euc3) = (q' : Euc3) := by
          simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using congrArg Subtype.val hqq'
        change e.toLinearMap x ∈ originLine (q' : Euc3)
        rw [← hq_val, ← map_originLine]; exact Submodule.mem_map_of_mem hx
      refine ⟨e A, hm he₁ hAm, e B, hm he₂ hBm, e C_pt, hm he₃ hCm, e.injective.ne hAB,
        e.injective.ne hBC, e.injective.ne hCA, ?_, ?_, ?_⟩
      · simpa using e.toLinearIsometry.toAffineIsometry.angle_map C_pt A B |>.trans haA
      · simpa using e.toLinearIsometry.toAffineIsometry.angle_map A B C_pt |>.trans haB
      · simpa using e.toLinearIsometry.toAffineIsometry.angle_map B C_pt A |>.trans haC

end Papers.arxiv_2212_14017
