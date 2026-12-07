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

public import PaperLib.LinearAlgebra.Projectivization.AngularMetric
public import Papers.arxiv_2212_14017.Propositions

/-!
# Real Projective Plane Models, the Elliptic Metric, and Triangle Incidence

Section 4 of Michael Q. Rieck, *Related Problems in Spherical and Solid Geometry*,
`arXiv:2212.14017v2`, formalized in Lean on `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` equipped with the
elliptic angular metric `Projectivization.Elliptic`: the antipodal unit-sphere quotient map
`sphereToElliptic`, the bijection `ellipticSubspaceEquiv` (and `originLineToElliptic`) with
`1`-dimensional linear subspaces of `ℝ³`, the elliptic distance formula `dist_sphereToElliptic`,
collinearity `EllipticCollinear` in `ℙ ℝ (EuclideanSpace ℝ (Fin 3))`, the triangle incidence
existence theorem `exists_elliptic_triangle` (Corollary 7) deduced from the spherical
great-circle theorem, and a concrete unconditional equilateral domain witness.

## Main declarations

* `Papers.arxiv_2212_14017.sphereToElliptic`,
  `Papers.arxiv_2212_14017.sphereToElliptic_eq_iff`,
  `Papers.arxiv_2212_14017.sphereToElliptic_preimage_singleton`,
  `Papers.arxiv_2212_14017.ellipticLineSubmodule`,
  `Papers.arxiv_2212_14017.originLineToElliptic`,
  `Papers.arxiv_2212_14017.ellipticSubspaceEquiv`,
  `Papers.arxiv_2212_14017.sphere_inter_ellipticLineSubmodule`,
  `Papers.arxiv_2212_14017.angularDist_sphereToElliptic`,
  `Papers.arxiv_2212_14017.dist_sphereToElliptic`.
* `Papers.arxiv_2212_14017.EllipticCollinear`,
  `Papers.arxiv_2212_14017.ellipticCollinear_iff_not_linearIndependent`,
  `Papers.arxiv_2212_14017.ellipticCollinear_mk_iff`,
  `Papers.arxiv_2212_14017.ellipticCollinear_sphereToElliptic_iff`.
* `Papers.arxiv_2212_14017.exists_elliptic_triangle`,
  `Papers.arxiv_2212_14017.exists_elliptic_triangle_equilateral_unconditional`.

## Source correspondence

Section 4 of `Rieck_Spherical_and_Solid_Geometry.tex` (lines 246–254, Corollary 7).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_14017

open scoped LinearAlgebra.Projectivization RealInnerProductSpace
open Projectivization EuclideanGeometry

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma norm_coe_sphere2 (p : Sphere2) : ‖(p : Euc3)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 p.2

private lemma coe_sphere2_ne_zero (p : Sphere2) : (p : Euc3) ≠ 0 := fun h ↦
  zero_ne_one (h ▸ norm_coe_sphere2 p |> norm_zero.symm.trans)

private lemma inner_coe_eq_cos_sphericalDist (p q : Sphere2) :
    ⟪(p : Euc3), (q : Euc3)⟫ = Real.cos (Metric.sphericalDist 1 p q) := by
  rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle, norm_coe_sphere2 p,
    norm_coe_sphere2 q, one_mul, div_one]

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
    let w : Euc3 := ‖u.cross v‖⁻¹ • u.cross v
    let w' : Euc3 := ‖u'.cross v'‖⁻¹ • u'.cross v'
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

private lemma exists_orthonormal_basis_of_finrank_two {W : Submodule ℝ Euc3}
    (hW : Module.finrank ℝ W = 2) :
    ∃ u v : Sphere2, ⟪(u : Euc3), (v : Euc3)⟫ = 0 ∧
      Submodule.span ℝ {(u : Euc3), (v : Euc3)} = W := by
  let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Metric.greatSubsphereLinearIsometryEquiv W hW
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let u : Sphere2 := ⟨(e.symm e₀ : Euc3), mem_sphere_zero_iff_norm.2
    ((Submodule.norm_coe _).trans ((e.symm.norm_map e₀).trans he₀))⟩
  let v : Sphere2 := ⟨(e.symm e₁ : Euc3), mem_sphere_zero_iff_norm.2
    ((Submodule.norm_coe _).trans ((e.symm.norm_map e₁).trans he₁))⟩
  have huv : ⟪(u : Euc3), (v : Euc3)⟫ = 0 :=
    (e.symm.inner_map_map e₀ e₁).trans he₀₁
  have hle : Submodule.span ℝ {(u : Euc3), (v : Euc3)} ≤ W :=
    Submodule.span_le.2 (Set.pair_subset (e.symm e₀).2 (e.symm e₁).2)
  have horth : Orthonormal ℝ ![(u : Euc3), (v : Euc3)] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> exact norm_coe_sphere2 _
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · exact huv
      · rw [real_inner_comm]; exact huv
  have hrange : Set.range ![(u : Euc3), (v : Euc3)] = {(u : Euc3), (v : Euc3)} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  have hfr : Module.finrank ℝ (Submodule.span ℝ {(u : Euc3), (v : Euc3)}) = 2 := by
    rw [← hrange, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  exact ⟨u, v, huv, Submodule.eq_of_le_of_finrank_eq hle (hfr.trans hW.symm)⟩

/-! ### 1. Real Projective Plane Models and the Elliptic Metric -/

/-- Canonical quotient map from the unit sphere `S² ⊂ ℝ³` to the real projective / elliptic
plane `ℙ ℝ (EuclideanSpace ℝ (Fin 3))`. -/
@[expose] noncomputable def sphereToElliptic (q : Sphere2) : ℙ ℝ Euc3 :=
  Projectivization.mk ℝ (q : Euc3) fun h ↦
    zero_ne_one (h ▸ mem_sphere_zero_iff_norm.1 q.2 |> norm_zero.symm.trans)

/-- Definitional unfolding of `Papers.arxiv_2212_14017.sphereToElliptic`. -/
theorem sphereToElliptic_def (q : Sphere2) :
    sphereToElliptic q = Projectivization.mk ℝ (q : Euc3)
      (fun h ↦ zero_ne_one (h ▸ mem_sphere_zero_iff_norm.1 q.2 |> norm_zero.symm.trans)) := rfl

/-- Antipodal points on `S²` map to the same point of `ℙ ℝ (EuclideanSpace ℝ (Fin 3))`. -/
@[simp]
theorem sphereToElliptic_neg (q : Sphere2) : sphereToElliptic (-q) = sphereToElliptic q := by
  rw [sphereToElliptic_def, sphereToElliptic_def]
  exact (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by simp⟩

/-- Applying `sphereToElliptic` to the unit-sphere point `P.unitRep` recovers `P`. -/
@[simp]
theorem sphereToElliptic_unitRep (P : ℙ ℝ Euc3) :
    sphereToElliptic ⟨P.unitRep, mem_sphere_zero_iff_norm.2 P.norm_unitRep⟩ = P :=
  P.mk_unitRep

/-- The quotient map `sphereToElliptic` from `S²` onto `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` is
surjective. -/
theorem surjective_sphereToElliptic : Function.Surjective sphereToElliptic := fun P ↦
  ⟨⟨P.unitRep, mem_sphere_zero_iff_norm.2 P.norm_unitRep⟩, sphereToElliptic_unitRep P⟩

/-- Two unit-sphere points project to the same point in `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` if and
only if they are equal or antipodal. -/
@[simp, grind =]
theorem sphereToElliptic_eq_iff (q₁ q₂ : Sphere2) :
    sphereToElliptic q₁ = sphereToElliptic q₂ ↔ q₁ = q₂ ∨ q₁ = -q₂ := by
  rw [sphereToElliptic_def, sphereToElliptic_def,
    mk_eq_mk_iff' ℝ (q₁ : Euc3) (q₂ : Euc3) (coe_sphere2_ne_zero q₁) (coe_sphere2_ne_zero q₂)]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hn : |(c : ℝ)| = 1 := by
      have hq := norm_coe_sphere2 q₁
      rw [← hc, norm_smul, Real.norm_eq_abs, norm_coe_sphere2 q₂, mul_one] at hq
      exact hq
    rcases abs_eq (zero_le_one' ℝ) |>.1 hn with hc1 | hcm1
    · exact Or.inl (Subtype.ext (by rw [← hc, hc1, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [← hc, hcm1, neg_one_smul]; rfl))
  · rcases h with rfl | rfl
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, by simp⟩

/-- The fiber of `sphereToElliptic` over `sphereToElliptic q` is the antipodal pair `{q, -q}`. -/
theorem sphereToElliptic_preimage_singleton (q : Sphere2) :
    sphereToElliptic ⁻¹' {sphereToElliptic q} = {q, -q} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sphereToElliptic_eq_iff,
    Set.mem_insert_iff]

/-- The line through the origin in `ℝ³` corresponding to a projective point
`P : ℙ ℝ (EuclideanSpace ℝ (Fin 3))`. -/
@[expose] noncomputable def ellipticLineSubmodule (P : ℙ ℝ Euc3) : Submodule ℝ Euc3 :=
  originLine P.unitRep

/-- Definitional unfolding of `Papers.arxiv_2212_14017.ellipticLineSubmodule`. -/
theorem ellipticLineSubmodule_def (P : ℙ ℝ Euc3) :
    ellipticLineSubmodule P = originLine P.unitRep := rfl

/-- Every projective point `P : ℙ ℝ (EuclideanSpace ℝ (Fin 3))` determines a `1`-dimensional
linear subspace of `ℝ³`. -/
theorem finrank_ellipticLineSubmodule (P : ℙ ℝ Euc3) :
    Module.finrank ℝ (ellipticLineSubmodule P) = 1 :=
  finrank_originLine P.unitRep_ne_zero

/-- The origin line associated to `sphereToElliptic q` equals `originLine (q : Euc3)`. -/
@[simp]
theorem ellipticLineSubmodule_sphereToElliptic (q : Sphere2) :
    ellipticLineSubmodule (sphereToElliptic q) = originLine (q : Euc3) := by
  obtain ⟨ζ, hζ1, hζ⟩ := Projectivization.exists_unit_norm_smul_eq_unitRep
    (coe_sphere2_ne_zero q) (norm_coe_sphere2 q) (sphereToElliptic_def q).symm
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; exact zero_ne_one hζ1
  rw [ellipticLineSubmodule_def, ← hζ, originLine_def, originLine_def,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 ζ hζ0)]

/-- Intersecting the origin line `ellipticLineSubmodule (sphereToElliptic q)` with the unit
sphere `S²` yields the antipodal pair `{q, -q}`. -/
theorem sphere_inter_ellipticLineSubmodule (q : Sphere2) :
    {p : Sphere2 | (p : Euc3) ∈ ellipticLineSubmodule (sphereToElliptic q)} = {q, -q} := by
  ext p
  simp only [Set.mem_ofPred_eq, ellipticLineSubmodule_sphereToElliptic, mem_originLine,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hn : |c| = 1 := by
      have hp := norm_coe_sphere2 p
      rw [← hc, norm_smul, Real.norm_eq_abs, norm_coe_sphere2 q, mul_one] at hp
      exact hp
    rcases abs_eq (zero_le_one' ℝ) |>.1 hn with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hc.symm))
    · exact Or.inr (Subtype.ext (by simpa using hc.symm))
  · rcases h with rfl | rfl
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, by simp⟩

/-- The point of `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` corresponding to a `1`-dimensional linear
subspace of `ℝ³`. -/
@[expose] noncomputable def originLineToElliptic
    (ℓ : {ℓ : Submodule ℝ Euc3 // Module.finrank ℝ ℓ = 1}) : ℙ ℝ Euc3 :=
  have hne : ℓ.1 ≠ ⊥ := fun h ↦ by
    have hfr := ℓ.2
    rw [h, finrank_bot] at hfr
    exact zero_ne_one hfr
  let hv := Submodule.exists_mem_ne_zero_of_ne_bot hne
  Projectivization.mk ℝ hv.choose hv.choose_spec.2

/-- Definitional unfolding of `Papers.arxiv_2212_14017.originLineToElliptic`. -/
theorem originLineToElliptic_def
    (ℓ : {ℓ : Submodule ℝ Euc3 // Module.finrank ℝ ℓ = 1}) :
    originLineToElliptic ℓ =
      (have hne : ℓ.1 ≠ ⊥ := fun h ↦ by
        have hfr := ℓ.2
        rw [h, finrank_bot] at hfr
        exact zero_ne_one hfr
      let hv := Submodule.exists_mem_ne_zero_of_ne_bot hne
      Projectivization.mk ℝ hv.choose hv.choose_spec.2) := rfl

private lemma originLineToElliptic_eq_mk_of_mem
    {ℓ : {ℓ : Submodule ℝ Euc3 // Module.finrank ℝ ℓ = 1}}
    {v : Euc3} (hvℓ : v ∈ ℓ.1) (hv0 : v ≠ 0) :
    originLineToElliptic ℓ = Projectivization.mk ℝ v hv0 := by
  have hne : ℓ.1 ≠ ⊥ := fun h ↦ hv0 (by rw [h, Submodule.mem_bot] at hvℓ; exact hvℓ)
  let hw := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : originLine v ≤ ℓ.1 := by
    rw [originLine_def]; exact (Submodule.span_singleton_le_iff_mem _ _).2 hvℓ
  have hspan : originLine v = ℓ.1 :=
    Submodule.eq_of_le_of_finrank_eq hle ((finrank_originLine hv0).trans ℓ.2.symm)
  have hw_mem : hw.choose ∈ originLine v := hspan.symm ▸ hw.choose_spec.1
  obtain ⟨c, hc⟩ := mem_originLine.1 hw_mem
  have hc0 : c ≠ 0 := fun h0 ↦ hw.choose_spec.2 (by rw [← hc, h0, zero_smul])
  rw [originLineToElliptic_def]
  exact (mk_eq_mk_iff' ℝ hw.choose v hw.choose_spec.2 hv0).2 ⟨Units.mk0 c hc0, hc⟩

/-- Evaluating `originLineToElliptic` on `originLine v` produces `Projectivization.mk ℝ v hv`. -/
@[simp]
theorem originLineToElliptic_originLine {v : Euc3} (hv : v ≠ 0) :
    originLineToElliptic ⟨originLine v, finrank_originLine hv⟩ = Projectivization.mk ℝ v hv :=
  originLineToElliptic_eq_mk_of_mem (mem_originLine.2 ⟨1, one_smul _ _⟩) hv

/-- Evaluating `originLineToElliptic` on `originLine (q : Euc3)` produces `sphereToElliptic q`. -/
@[simp]
theorem originLineToElliptic_originLine_sphere (q : Sphere2) :
    originLineToElliptic ⟨originLine (q : Euc3),
      finrank_originLine (fun h ↦ zero_ne_one
        (h ▸ mem_sphere_zero_iff_norm.1 q.2 |> norm_zero.symm.trans))⟩ =
      sphereToElliptic q :=
  originLineToElliptic_originLine (coe_sphere2_ne_zero q)

/-- Canonical bijection between points of the real projective plane `ℙ ℝ Euc3` and
`1`-dimensional subspaces of `ℝ³` (lines through the origin). -/
@[expose] noncomputable def ellipticSubspaceEquiv :
    ℙ ℝ Euc3 ≃ {ℓ : Submodule ℝ Euc3 // Module.finrank ℝ ℓ = 1} where
  toFun P := ⟨ellipticLineSubmodule P, finrank_ellipticLineSubmodule P⟩
  invFun := originLineToElliptic
  left_inv P := by
    dsimp only
    exact (originLineToElliptic_eq_mk_of_mem (mem_originLine.2 ⟨1, one_smul _ _⟩)
      P.unitRep_ne_zero).trans P.mk_unitRep
  right_inv ℓ := by
    ext x
    dsimp only
    have hne : ℓ.1 ≠ ⊥ := fun h ↦ by
      have hfr := ℓ.2
      rw [h, finrank_bot] at hfr
      exact zero_ne_one hfr
    obtain ⟨v, hvℓ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hle : originLine v ≤ ℓ.1 := by
      rw [originLine_def]; exact (Submodule.span_singleton_le_iff_mem _ _).2 hvℓ
    have hℓ_val : ℓ.1 = originLine v :=
      (Submodule.eq_of_le_of_finrank_eq hle ((finrank_originLine hv0).trans ℓ.2.symm)).symm
    let q : Sphere2 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩
    have hmk : Projectivization.mk ℝ v hv0 = sphereToElliptic q :=
      (mk_eq_mk_iff' ℝ v (q : Euc3) hv0 (coe_sphere2_ne_zero q)).2
        ⟨Units.mk0 ‖v‖ (norm_ne_zero_iff.2 hv0),
          smul_inv_smul₀ (norm_ne_zero_iff.2 hv0) v⟩
    rw [originLineToElliptic_eq_mk_of_mem hvℓ hv0, hmk, ellipticLineSubmodule_sphereToElliptic,
      hℓ_val, originLine_def, originLine_def,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hv0)))]

/-- Forward application of `ellipticSubspaceEquiv` yields `ellipticLineSubmodule P`. -/
@[simp]
theorem ellipticSubspaceEquiv_apply (P : ℙ ℝ Euc3) :
    (ellipticSubspaceEquiv P : Submodule ℝ Euc3) = ellipticLineSubmodule P := rfl

/-- Inverse application of `ellipticSubspaceEquiv` yields `originLineToElliptic ℓ`. -/
@[simp]
theorem ellipticSubspaceEquiv_symm_apply
    (ℓ : {ℓ : Submodule ℝ Euc3 // Module.finrank ℝ ℓ = 1}) :
    ellipticSubspaceEquiv.symm ℓ = originLineToElliptic ℓ := rfl

/-- Distinct points of `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` determine distinct origin lines. -/
theorem ellipticLineSubmodule_injective : Function.Injective ellipticLineSubmodule := fun _ _ h ↦
  ellipticSubspaceEquiv.injective (Subtype.ext h)

/-- The elliptic angular distance between `sphereToElliptic p` and `sphereToElliptic q` equals
`min (sphericalDist 1 p q) (π - sphericalDist 1 p q)`. -/
@[simp]
theorem angularDist_sphereToElliptic (p q : Sphere2) :
    (sphereToElliptic p).angularDist (sphereToElliptic q) =
      min (Metric.sphericalDist 1 p q) (Real.pi - Metric.sphericalDist 1 p q) := by
  rw [sphereToElliptic_def, sphereToElliptic_def, Projectivization.angularDist_mk_real,
    Metric.sphericalDist_one]

/-- Under the scoped elliptic metric `Projectivization.Elliptic` on `ℙ ℝ Euc3`, the distance
between `sphereToElliptic p` and `sphereToElliptic q` equals
`min (sphericalDist 1 p q) (π - sphericalDist 1 p q)`. -/
theorem dist_sphereToElliptic (p q : Sphere2) :
    let _inst := Projectivization.Elliptic.instMetricSpace (K := ℝ) (V := Euc3)
    dist (sphereToElliptic p) (sphereToElliptic q) =
      min (Metric.sphericalDist 1 p q) (Real.pi - Metric.sphericalDist 1 p q) := by
  dsimp only
  rw [Projectivization.Elliptic.dist_eq_angularDist, angularDist_sphereToElliptic]

/-! ### 2. Collinearity in the Elliptic Plane -/

/-- Three points `P₁, P₂, P₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 3))` are collinear in the projective /
elliptic plane if their unit representatives lie in a common `2`-dimensional linear subspace
(projective line / great-circle projection). -/
def EllipticCollinear (P₁ P₂ P₃ : ℙ ℝ Euc3) : Prop :=
  ∃ W : Submodule ℝ Euc3, Module.finrank ℝ W = 2 ∧
    P₁.unitRep ∈ W ∧ P₂.unitRep ∈ W ∧ P₃.unitRep ∈ W

/-- Definitional unfolding of `Papers.arxiv_2212_14017.EllipticCollinear`. -/
theorem ellipticCollinear_def (P₁ P₂ P₃ : ℙ ℝ Euc3) :
    EllipticCollinear P₁ P₂ P₃ ↔ ∃ W : Submodule ℝ Euc3, Module.finrank ℝ W = 2 ∧
      P₁.unitRep ∈ W ∧ P₂.unitRep ∈ W ∧ P₃.unitRep ∈ W := Iff.rfl

/-- Three points `P₁, P₂, P₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 3))` are collinear if and only if
their unit representatives are linearly dependent over `ℝ`. -/
@[simp]
theorem ellipticCollinear_iff_not_linearIndependent (P₁ P₂ P₃ : ℙ ℝ Euc3) :
    EllipticCollinear P₁ P₂ P₃ ↔ ¬ LinearIndependent ℝ ![P₁.unitRep, P₂.unitRep, P₃.unitRep] := by
  refine ⟨fun ⟨W, hW, h1, h2, h3⟩ hli ↦ ?_, fun hdep ↦ ?_⟩
  · have hle : Submodule.span ℝ (Set.range ![P₁.unitRep, P₂.unitRep, P₃.unitRep]) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    have hfr := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at hfr
    omega
  · set v : Fin 3 → Euc3 := ![P₁.unitRep, P₂.unitRep, P₃.unitRep]
    set S : Submodule ℝ Euc3 := Submodule.span ℝ (Set.range v)
    have h1S : P₁.unitRep ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have h2S : P₂.unitRep ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have h3S : P₃.unitRep ∈ S := Submodule.subset_span ⟨2, rfl⟩
    have hpair_le : ∀ a b : Euc3, Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set Euc3)) ≤ 2 := by
      intro a b
      rw [← Finset.coe_singleton, ← Finset.coe_insert]
      exact (finrank_span_le_card (R := ℝ) _).trans
        (by simpa using (Finset.card_insert_le a {b}).trans (by norm_num))
    have hfr_le : Module.finrank ℝ S ≤ 2 := by
      obtain ⟨g, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
      rw [Fin.sum_univ_three] at hsum
      have hsub : ∃ a b : Euc3, S ≤ Submodule.span ℝ ({a, b} : Set Euc3) := by
        fin_cases i
        · dsimp only at hi
          refine ⟨v 1, v 2, Submodule.span_le.2 ?_⟩
          rintro _ ⟨j, rfl⟩
          fin_cases j
          · change v 0 ∈ _
            have hv0 : v 0 = (-(g 0)⁻¹ * g 1) • v 1 + (-(g 0)⁻¹ * g 2) • v 2 := by
              have h0 : g 0 • v 0 = (-g 1) • v 1 + (-g 2) • v 2 := by
                have h0' : g 0 • v 0 = (g 0 • v 0 + g 1 • v 1 + g 2 • v 2) -
                    g 1 • v 1 - g 2 • v 2 := by abel
                rw [hsum, zero_sub, sub_eq_add_neg, ← neg_smul, ← neg_smul] at h0'
                exact h0'
              calc v 0 = (g 0)⁻¹ • (g 0 • v 0) := (inv_smul_smul₀ hi _).symm
                _ = (g 0)⁻¹ • ((-g 1) • v 1 + (-g 2) • v 2) := by rw [h0]
                _ = (-(g 0)⁻¹ * g 1) • v 1 + (-(g 0)⁻¹ * g 2) • v 2 := by module
            rw [hv0]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
        · dsimp only at hi
          refine ⟨v 0, v 2, Submodule.span_le.2 ?_⟩
          rintro _ ⟨j, rfl⟩
          fin_cases j
          · exact Submodule.subset_span (by simp)
          · change v 1 ∈ _
            have hv1 : v 1 = (-(g 1)⁻¹ * g 0) • v 0 + (-(g 1)⁻¹ * g 2) • v 2 := by
              have h1 : g 1 • v 1 = (-g 0) • v 0 + (-g 2) • v 2 := by
                have h1' : g 1 • v 1 = (g 0 • v 0 + g 1 • v 1 + g 2 • v 2) -
                    g 0 • v 0 - g 2 • v 2 := by abel
                rw [hsum, zero_sub, sub_eq_add_neg, ← neg_smul, ← neg_smul] at h1'
                exact h1'
              calc v 1 = (g 1)⁻¹ • (g 1 • v 1) := (inv_smul_smul₀ hi _).symm
                _ = (g 1)⁻¹ • ((-g 0) • v 0 + (-g 2) • v 2) := by rw [h1]
                _ = (-(g 1)⁻¹ * g 0) • v 0 + (-(g 1)⁻¹ * g 2) • v 2 := by module
            rw [hv1]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          · exact Submodule.subset_span (by simp)
        · dsimp only at hi
          refine ⟨v 0, v 1, Submodule.span_le.2 ?_⟩
          rintro _ ⟨j, rfl⟩
          fin_cases j
          · exact Submodule.subset_span (by simp)
          · exact Submodule.subset_span (by simp)
          · change v 2 ∈ _
            have hv2 : v 2 = (-(g 2)⁻¹ * g 0) • v 0 + (-(g 2)⁻¹ * g 1) • v 1 := by
              have h2 : g 2 • v 2 = (-g 0) • v 0 + (-g 1) • v 1 := by
                have h2' : g 2 • v 2 = (g 0 • v 0 + g 1 • v 1 + g 2 • v 2) -
                    g 0 • v 0 - g 1 • v 1 := by abel
                rw [hsum, zero_sub, sub_eq_add_neg, ← neg_smul, ← neg_smul] at h2'
                exact h2'
              calc v 2 = (g 2)⁻¹ • (g 2 • v 2) := (inv_smul_smul₀ hi _).symm
                _ = (g 2)⁻¹ • ((-g 0) • v 0 + (-g 1) • v 1) := by rw [h2]
                _ = (-(g 2)⁻¹ * g 0) • v 0 + (-(g 2)⁻¹ * g 1) • v 1 := by module
            rw [hv2]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      obtain ⟨a, b, hab⟩ := hsub
      exact (Submodule.finrank_mono hab).trans (hpair_le a b)
    have hfr_ge : 1 ≤ Module.finrank ℝ S := by
      have hle1 : originLine P₁.unitRep ≤ S := by
        rw [originLine_def]; exact (Submodule.span_singleton_le_iff_mem _ _).2 h1S
      rw [← finrank_originLine P₁.unitRep_ne_zero]
      exact Submodule.finrank_mono hle1
    have hfr_cases : Module.finrank ℝ S = 1 ∨ Module.finrank ℝ S = 2 := by omega
    rcases hfr_cases with hfr1 | hfr2
    · obtain ⟨K, hK⟩ := Submodule.exists_isCompl S
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S K
      rw [hK.codisjoint.eq_top, hK.disjoint.eq_bot, finrank_top, finrank_bot,
        finrank_euclideanSpace, Fintype.card_fin, hfr1] at hsum
      have hKne : K ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hsum; omega
      obtain ⟨z, hzK, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
      have hlez : originLine z ≤ K := by
        rw [originLine_def]; exact (Submodule.span_singleton_le_iff_mem _ _).2 hzK
      have hdisj : Disjoint S (originLine z) := hK.disjoint.mono_right hlez
      have hW_fr : Module.finrank ℝ (S ⊔ originLine z : Submodule ℝ Euc3) = 2 := by
        have hs := Submodule.finrank_sup_add_finrank_inf_eq S (originLine z)
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_originLine hz0] at hs
        omega
      exact ⟨(S ⊔ originLine z : Submodule ℝ Euc3), hW_fr,
        Submodule.mem_sup_left h1S, Submodule.mem_sup_left h2S, Submodule.mem_sup_left h3S⟩
    · exact ⟨S, hfr2, h1S, h2S, h3S⟩

/-- Characterization of `EllipticCollinear` on nonzero vector representatives `[u₁], [u₂], [u₃]`. -/
theorem ellipticCollinear_mk_iff {u₁ u₂ u₃ : Euc3} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hu₃ : u₃ ≠ 0) :
    EllipticCollinear (Projectivization.mk ℝ u₁ hu₁) (Projectivization.mk ℝ u₂ hu₂)
      (Projectivization.mk ℝ u₃ hu₃) ↔
    ∃ W : Submodule ℝ Euc3, Module.finrank ℝ W = 2 ∧ u₁ ∈ W ∧ u₂ ∈ W ∧ u₃ ∈ W := by
  have hmem : ∀ (u : Euc3) (hu : u ≠ 0) (W : Submodule ℝ Euc3),
      (Projectivization.mk ℝ u hu).unitRep ∈ W ↔ u ∈ W := by
    intro u hu W
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ u (unitRep_ne_zero _) hu).1
      (mk_unitRep (Projectivization.mk ℝ u hu))
    have hc0 : c ≠ 0 := fun h0 ↦ (Projectivization.mk ℝ u hu).unitRep_ne_zero
      (by rw [← hc, h0, zero_smul])
    refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
    · rw [← inv_smul_smul₀ hc0 u, hc]
      exact Submodule.smul_mem W c⁻¹ hW
    · rw [← hc]
      exact Submodule.smul_mem W c hW
  simp only [ellipticCollinear_def, hmem]

/-- Three points `sphereToElliptic p₁`, `sphereToElliptic p₂`, `sphereToElliptic p₃` are collinear
in `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` if and only if `p₁, p₂, p₃` lie on a common great circle. -/
theorem ellipticCollinear_sphereToElliptic_iff {p₁ p₂ p₃ : Sphere2} :
    EllipticCollinear (sphereToElliptic p₁) (sphereToElliptic p₂) (sphereToElliptic p₃) ↔
      ∃ C : Set Sphere2, Metric.IsGreatSubsphere 1 1 C ∧ p₁ ∈ C ∧ p₂ ∈ C ∧ p₃ ∈ C := by
  rw [sphereToElliptic_def, sphereToElliptic_def, sphereToElliptic_def, ellipticCollinear_mk_iff]
  refine ⟨fun ⟨W, hW, h1, h2, h3⟩ ↦ ⟨{p : Sphere2 | (p : Euc3) ∈ W},
      Metric.isGreatSubsphere_of_finrank_eq 1 hW, h1, h2, h3⟩,
    fun ⟨C, hC, h1, h2, h3⟩ ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := Metric.isGreatSubsphere_iff.1 hC
  exact ⟨W, hW, h1, h2, h3⟩

/-- Cyclic permutation `(P₁, P₂, P₃) ↦ (P₂, P₃, P₁)` preserves `EllipticCollinear`. -/
theorem EllipticCollinear.perm₂₃₁ {P₁ P₂ P₃ : ℙ ℝ Euc3} (h : EllipticCollinear P₁ P₂ P₃) :
    EllipticCollinear P₂ P₃ P₁ := by
  obtain ⟨W, hW, h1, h2, h3⟩ := h
  exact ⟨W, hW, h2, h3, h1⟩

/-- Cyclic permutation `(P₁, P₂, P₃) ↦ (P₃, P₁, P₂)` preserves `EllipticCollinear`. -/
theorem EllipticCollinear.perm₃₁₂ {P₁ P₂ P₃ : ℙ ℝ Euc3} (h : EllipticCollinear P₁ P₂ P₃) :
    EllipticCollinear P₃ P₁ P₂ :=
  h.perm₂₃₁.perm₂₃₁

/-- Any two equal points `P₁ = P₂` are collinear with any third point `P₃`. -/
theorem ellipticCollinear_of_eq_left {P₁ P₂ P₃ : ℙ ℝ Euc3} (h : P₁ = P₂) :
    EllipticCollinear P₁ P₂ P₃ := by
  subst h
  rw [ellipticCollinear_iff_not_linearIndependent]
  intro hli
  have heq : (0 : Fin 3) = 1 := hli.injective rfl
  exact absurd heq (by decide)

/-- Any two equal points `P₂ = P₃` are collinear with any first point `P₁`. -/
theorem ellipticCollinear_of_eq_right {P₁ P₂ P₃ : ℙ ℝ Euc3} (h : P₂ = P₃) :
    EllipticCollinear P₁ P₂ P₃ :=
  (ellipticCollinear_of_eq_left h).perm₃₁₂

/-- Any two equal points `P₁ = P₃` are collinear with any middle point `P₂`. -/
theorem ellipticCollinear_of_eq_outer {P₁ P₂ P₃ : ℙ ℝ Euc3} (h : P₁ = P₃) :
    EllipticCollinear P₁ P₂ P₃ :=
  (ellipticCollinear_of_eq_left h.symm).perm₂₃₁

/-! ### 3. Triangle Incidence in the Elliptic Plane -/

private lemma hasCyclicGreatCircleArcs_greatCircle {u v : Sphere2}
    (huv : ⟪(u : Euc3), (v : Euc3)⟫ = 0) {angA angB angC : ℝ}
    (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi) :
    HasCyclicGreatCircleArcs (Set.range (TauCeti.greatCircle u v huv))
      (TauCeti.greatCircle u v huv 0) (TauCeti.greatCircle u v huv angC)
      (TauCeti.greatCircle u v huv (angC + angA)) angC angA angB :=
  (hasCyclicGreatCircleArcs_def _ _ _ _ _ _ _).2
    ⟨hA, hB, hC, hsum, u, v, huv, rfl, rfl, rfl, rfl⟩

private lemma exists_cyclic_lift_of_ellipticCollinear {P₁ P₂ P₃ : ℙ ℝ Euc3}
    (hcol : EllipticCollinear P₁ P₂ P₃)
    (hd₂₃ : P₂.angularDist P₃ ≤ Real.pi / 2)
    (hd₃₁ : P₃.angularDist P₁ ≤ Real.pi / 2)
    (hd₁₂ : P₁.angularDist P₂ ≤ Real.pi / 2)
    (hdsum : P₂.angularDist P₃ + P₃.angularDist P₁ + P₁.angularDist P₂ = Real.pi)
    (hA0 : 0 < P₂.angularDist P₃) (hB0 : 0 < P₃.angularDist P₁)
    (hC0 : 0 < P₁.angularDist P₂) :
    ∃ (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2),
      sphereToElliptic p₁ = P₁ ∧ sphereToElliptic p₂ = P₂ ∧ sphereToElliptic p₃ = P₃ ∧
      HasCyclicGreatCircleArcs C p₁ p₂ p₃
        (P₁.angularDist P₂) (P₂.angularDist P₃) (P₃.angularDist P₁) := by
  set angA : ℝ := P₂.angularDist P₃
  set angB : ℝ := P₃.angularDist P₁
  set angC : ℝ := P₁.angularDist P₂
  obtain ⟨W, hW, hP₁W, hP₂W, hP₃W⟩ := hcol
  obtain ⟨u₀, v₀, huv₀, hspan₀⟩ := exists_orthonormal_basis_of_finrank_two hW
  let r₁ : Sphere2 := ⟨P₁.unitRep, mem_sphere_zero_iff_norm.2 P₁.norm_unitRep⟩
  let r₂ : Sphere2 := ⟨P₂.unitRep, mem_sphere_zero_iff_norm.2 P₂.norm_unitRep⟩
  let r₃ : Sphere2 := ⟨P₃.unitRep, mem_sphere_zero_iff_norm.2 P₃.norm_unitRep⟩
  have hr₁ : r₁ ∈ Set.range (TauCeti.greatCircle u₀ v₀ huv₀) := by
    rw [TauCeti.range_greatCircle, hspan₀]; exact hP₁W
  obtain ⟨θ₁, hθ₁⟩ := hr₁
  let v₁ : Sphere2 := TauCeti.greatCircle u₀ v₀ huv₀ (θ₁ + Real.pi / 2)
  have hr₁v₁ : ⟪(r₁ : Euc3), (v₁ : Euc3)⟫ = 0 := by
    rw [← hθ₁, TauCeti.inner_greatCircle, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two]
  have hspan₁ : Submodule.span ℝ {(r₁ : Euc3), (v₁ : Euc3)} = W := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (Set.pair_subset hP₁W ?_)) ?_
    · rw [← hspan₀, TauCeti.coe_greatCircle_apply]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · have horth : Orthonormal ℝ ![(r₁ : Euc3), (v₁ : Euc3)] := by
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · fin_cases i <;> exact norm_coe_sphere2 _
        · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
          · exact hr₁v₁
          · rw [real_inner_comm]; exact hr₁v₁
      have hrange : Set.range ![(r₁ : Euc3), (v₁ : Euc3)] = {(r₁ : Euc3), (v₁ : Euc3)} := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
      rw [← hrange, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hW]
  obtain ⟨φ₂, hφ₂⟩ : r₂ ∈ Set.range (TauCeti.greatCircle r₁ v₁ hr₁v₁) := by
    rw [TauCeti.range_greatCircle, hspan₁]; exact hP₂W
  have hcos_φ₂_abs : |Real.cos φ₂| = Real.cos angC := by
    have hcos_eq : Real.cos angC = |⟪(r₁ : Euc3), (r₂ : Euc3)⟫| := by
      have hc := Projectivization.cos_angularDist P₁ P₂
      rw [Projectivization.innerOverlap_def, Real.norm_eq_abs] at hc
      exact hc
    rw [← hφ₂, real_inner_comm, TauCeti.inner_greatCircle_left] at hcos_eq
    exact hcos_eq.symm
  have hsin_φ₂_sq : Real.sin φ₂ ^ 2 = Real.sin angC ^ 2 := by
    have hsq : Real.cos φ₂ ^ 2 = Real.cos angC ^ 2 := by
      rw [← sq_abs (Real.cos φ₂), hcos_φ₂_abs]
    linear_combination Real.sin_sq_add_cos_sq φ₂ - Real.sin_sq_add_cos_sq angC - hsq
  have hstep1 : ∃ (p₂' v' : Sphere2) (hp₁v' : ⟪(r₁ : Euc3), (v' : Euc3)⟫ = 0),
      sphereToElliptic p₂' = P₂ ∧ p₂' = TauCeti.greatCircle r₁ v' hp₁v' angC ∧
      Submodule.span ℝ {(r₁ : Euc3), (v' : Euc3)} = W := by
    have hr₂_mk : sphereToElliptic r₂ = P₂ := sphereToElliptic_unitRep P₂
    have hr₂_neg_mk : sphereToElliptic (-r₂) = P₂ := by rw [sphereToElliptic_neg, hr₂_mk]
    have hv₁_neg : ⟪(r₁ : Euc3), ((-v₁ : Sphere2) : Euc3)⟫ = 0 := by
      rw [coe_neg_sphere, inner_neg_right, hr₁v₁, neg_zero]
    have hspan_neg : Submodule.span ℝ {(r₁ : Euc3), ((-v₁ : Sphere2) : Euc3)} = W := by
      rw [← hspan₁]
      refine le_antisymm (Submodule.span_le.2 (Set.pair_subset
        (Submodule.subset_span (Set.mem_insert _ _)) ?_)) (Submodule.span_le.2 (Set.pair_subset
        (Submodule.subset_span (Set.mem_insert _ _)) ?_))
      · rw [coe_neg_sphere]
        exact Submodule.neg_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · rw [← neg_neg (v₁ : Euc3), ← coe_neg_sphere]
        exact Submodule.neg_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rcases abs_eq (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hd₁₂⟩) |>.1 hcos_φ₂_abs with
      hc_pos | hc_neg
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_φ₂_sq with hs_pos | hs_neg
      · refine ⟨r₂, v₁, hr₁v₁, hr₂_mk, Subtype.ext ?_, hspan₁⟩
        rw [← hφ₂, TauCeti.coe_greatCircle_apply r₁ v₁, TauCeti.coe_greatCircle_apply r₁ v₁,
          hc_pos, hs_pos]
      · refine ⟨r₂, -v₁, hv₁_neg, hr₂_mk, Subtype.ext ?_, hspan_neg⟩
        rw [← hφ₂, TauCeti.coe_greatCircle_apply r₁ v₁, TauCeti.coe_greatCircle_apply r₁ (-v₁),
          coe_neg_sphere, smul_neg, hc_pos, hs_neg]
        module
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_φ₂_sq with hs_pos | hs_neg
      · refine ⟨-r₂, -v₁, hv₁_neg, hr₂_neg_mk, Subtype.ext ?_, hspan_neg⟩
        rw [coe_neg_sphere, ← hφ₂, TauCeti.coe_greatCircle_apply r₁ v₁,
          TauCeti.coe_greatCircle_apply r₁ (-v₁), coe_neg_sphere, smul_neg, hc_neg, hs_pos]
        module
      · refine ⟨-r₂, v₁, hr₁v₁, hr₂_neg_mk, Subtype.ext ?_, hspan₁⟩
        rw [coe_neg_sphere, ← hφ₂, TauCeti.coe_greatCircle_apply r₁ v₁,
          TauCeti.coe_greatCircle_apply r₁ v₁, hc_neg, hs_neg]
        module
  obtain ⟨p₂', v', hp₁v', hp₂'_mk, hp₂'_eq, hspan'⟩ := hstep1
  obtain ⟨ψ, hψ⟩ : r₃ ∈ Set.range (TauCeti.greatCircle r₁ v' hp₁v') := by
    rw [TauCeti.range_greatCircle, hspan']; exact hP₃W
  have hcos_ψ_abs : |Real.cos ψ| = Real.cos angB := by
    have hcos_eq : Real.cos angB = |⟪(r₁ : Euc3), (r₃ : Euc3)⟫| := by
      have hc := Projectivization.cos_angularDist P₁ P₃
      rw [Projectivization.innerOverlap_def, Real.norm_eq_abs, angularDist_comm] at hc
      exact hc
    rw [← hψ, real_inner_comm, TauCeti.inner_greatCircle_left] at hcos_eq
    exact hcos_eq.symm
  have hcos_ψC_abs : |Real.cos (ψ - angC)| = Real.cos angA := by
    have hcos_eq : Real.cos angA = |⟪(p₂' : Euc3), (r₃ : Euc3)⟫| := by
      have hc := Projectivization.cos_angularDist (sphereToElliptic p₂') (sphereToElliptic r₃)
      rw [sphereToElliptic_def, sphereToElliptic_def,
        innerOverlap_mk_of_norm_eq_one (coe_sphere2_ne_zero p₂') (coe_sphere2_ne_zero r₃)
          (norm_coe_sphere2 p₂') (norm_coe_sphere2 r₃), Real.norm_eq_abs,
        ← sphereToElliptic_def, ← sphereToElliptic_def, hp₂'_mk, sphereToElliptic_unitRep] at hc
      exact hc
    rw [hp₂'_eq, ← hψ, TauCeti.inner_greatCircle,
      show angC - ψ = -(ψ - angC) by ring, Real.cos_neg] at hcos_eq
    exact hcos_eq.symm
  have hsin_ψ_sq : Real.sin ψ ^ 2 = Real.sin angB ^ 2 := by
    have hsq : Real.cos ψ ^ 2 = Real.cos angB ^ 2 := by
      rw [← sq_abs (Real.cos ψ), hcos_ψ_abs]
    linear_combination Real.sin_sq_add_cos_sq ψ - Real.sin_sq_add_cos_sq angB - hsq
  have hcosB_nonneg : 0 ≤ Real.cos angB :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hd₃₁⟩
  have hCA_eq : angC + angA = Real.pi - angB := by linarith
  have hcos_CA : Real.cos (angC + angA) = -Real.cos angB := by
    rw [hCA_eq, Real.cos_pi_sub]
  have hsin_CA : Real.sin (angC + angA) = Real.sin angB := by
    rw [hCA_eq, Real.sin_pi_sub]
  have hr₁_mk : sphereToElliptic r₁ = P₁ := sphereToElliptic_unitRep P₁
  have hr₃_mk : sphereToElliptic r₃ = P₃ := sphereToElliptic_unitRep P₃
  have hcase_std : Real.cos ψ * Real.sin ψ = -(Real.cos angB * Real.sin angB) →
      ∃ (C : Set Sphere2) (p₁ p₂ p₃ : Sphere2),
        sphereToElliptic p₁ = P₁ ∧ sphereToElliptic p₂ = P₂ ∧ sphereToElliptic p₃ = P₃ ∧
        HasCyclicGreatCircleArcs C p₁ p₂ p₃ angC angA angB := by
    intro hprod
    rcases abs_eq hcosB_nonneg |>.1 hcos_ψ_abs with hc_pos | hc_neg
    · by_cases hB_pi2 : Real.cos angB = 0
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_ψ_sq with hs_pos | hs_neg
        · have hr₃_eq : r₃ = TauCeti.greatCircle r₁ v' hp₁v' (angC + angA) := Subtype.ext <| by
            rw [← hψ, TauCeti.coe_greatCircle_apply r₁ v', TauCeti.coe_greatCircle_apply r₁ v',
              hc_pos, hB_pi2, hcos_CA, hB_pi2, neg_zero, hs_pos, hsin_CA]
          exact ⟨Set.range (TauCeti.greatCircle r₁ v' hp₁v'), r₁, p₂', r₃,
            hr₁_mk, hp₂'_mk, hr₃_mk, by
              convert hasCyclicGreatCircleArcs_greatCircle hp₁v' hA0 hB0 hC0 hdsum
              · exact (TauCeti.greatCircle_zero r₁ v' hp₁v').symm⟩
        · have hr₃_eq : -r₃ = TauCeti.greatCircle r₁ v' hp₁v' (angC + angA) := Subtype.ext <| by
            rw [coe_neg_sphere, ← hψ, TauCeti.coe_greatCircle_apply r₁ v',
              TauCeti.coe_greatCircle_apply r₁ v', hc_pos, hB_pi2, hcos_CA, hB_pi2,
              neg_zero, hs_neg, hsin_CA]
            module
          exact ⟨Set.range (TauCeti.greatCircle r₁ v' hp₁v'), r₁, p₂', -r₃,
            hr₁_mk, hp₂'_mk, by rw [sphereToElliptic_neg, hr₃_mk], by
              convert hasCyclicGreatCircleArcs_greatCircle hp₁v' hA0 hB0 hC0 hdsum
              · exact (TauCeti.greatCircle_zero r₁ v' hp₁v').symm⟩
      · have hs_neg : Real.sin ψ = -Real.sin angB := by
          rw [hc_pos] at hprod
          exact mul_left_cancel₀ hB_pi2 (by linarith)
        have hr₃_eq : -r₃ = TauCeti.greatCircle r₁ v' hp₁v' (angC + angA) := Subtype.ext <| by
          rw [coe_neg_sphere, ← hψ, TauCeti.coe_greatCircle_apply r₁ v',
            TauCeti.coe_greatCircle_apply r₁ v', hc_pos, hcos_CA, hs_neg, hsin_CA]
          module
        exact ⟨Set.range (TauCeti.greatCircle r₁ v' hp₁v'), r₁, p₂', -r₃,
          hr₁_mk, hp₂'_mk, by rw [sphereToElliptic_neg, hr₃_mk], by
            convert hasCyclicGreatCircleArcs_greatCircle hp₁v' hA0 hB0 hC0 hdsum
            · exact (TauCeti.greatCircle_zero r₁ v' hp₁v').symm⟩
    · by_cases hB_pi2 : Real.cos angB = 0
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsin_ψ_sq with hs_pos | hs_neg
        · have hr₃_eq : r₃ = TauCeti.greatCircle r₁ v' hp₁v' (angC + angA) := Subtype.ext <| by
            rw [← hψ, TauCeti.coe_greatCircle_apply r₁ v', TauCeti.coe_greatCircle_apply r₁ v',
              hc_neg, hB_pi2, hcos_CA, hB_pi2, neg_zero, hs_pos, hsin_CA]
          exact ⟨Set.range (TauCeti.greatCircle r₁ v' hp₁v'), r₁, p₂', r₃,
            hr₁_mk, hp₂'_mk, hr₃_mk, by
              convert hasCyclicGreatCircleArcs_greatCircle hp₁v' hA0 hB0 hC0 hdsum
              · exact (TauCeti.greatCircle_zero r₁ v' hp₁v').symm⟩
        · have hr₃_eq : -r₃ = TauCeti.greatCircle r₁ v' hp₁v' (angC + angA) := Subtype.ext <| by
            rw [coe_neg_sphere, ← hψ, TauCeti.coe_greatCircle_apply r₁ v',
              TauCeti.coe_greatCircle_apply r₁ v', hc_neg, hB_pi2, hcos_CA, hB_pi2,
              neg_zero, hs_neg, hsin_CA]
            module
          exact ⟨Set.range (TauCeti.greatCircle r₁ v' hp₁v'), r₁, p₂', -r₃,
            hr₁_mk, hp₂'_mk, by rw [sphereToElliptic_neg, hr₃_mk], by
              convert hasCyclicGreatCircleArcs_greatCircle hp₁v' hA0 hB0 hC0 hdsum
              · exact (TauCeti.greatCircle_zero r₁ v' hp₁v').symm⟩
      · have hs_pos : Real.sin ψ = Real.sin angB := by
          rw [hc_neg] at hprod
          exact mul_left_cancel₀ (neg_ne_zero.2 hB_pi2) (by linarith)
        have hr₃_eq : r₃ = TauCeti.greatCircle r₁ v' hp₁v' (angC + angA) := Subtype.ext <| by
          rw [← hψ, TauCeti.coe_greatCircle_apply r₁ v', TauCeti.coe_greatCircle_apply r₁ v',
            hc_neg, hcos_CA, hs_pos, hsin_CA]
        exact ⟨Set.range (TauCeti.greatCircle r₁ v' hp₁v'), r₁, p₂', r₃,
          hr₁_mk, hp₂'_mk, hr₃_mk, by
            convert hasCyclicGreatCircleArcs_greatCircle hp₁v' hA0 hB0 hC0 hdsum
            · exact (TauCeti.greatCircle_zero r₁ v' hp₁v').symm⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1
    (show (Real.cos ψ * Real.sin ψ) ^ 2 = (Real.cos angB * Real.sin angB) ^ 2 by
      have hsq : Real.cos ψ ^ 2 = Real.cos angB ^ 2 := by
        rw [← sq_abs (Real.cos ψ), hcos_ψ_abs]
      calc (Real.cos ψ * Real.sin ψ) ^ 2 = Real.cos ψ ^ 2 * Real.sin ψ ^ 2 := by ring
        _ = Real.cos angB ^ 2 * Real.sin angB ^ 2 := by rw [hsq, hsin_ψ_sq]
        _ = (Real.cos angB * Real.sin angB) ^ 2 := by ring) with hsame | hopp
  · have hcos_sub_sq : Real.cos (ψ - angC) ^ 2 = Real.cos (angB - angC) ^ 2 := by
      have hsq : Real.cos ψ ^ 2 = Real.cos angB ^ 2 := by
        rw [← sq_abs (Real.cos ψ), hcos_ψ_abs]
      rw [Real.cos_sub, Real.cos_sub]
      calc (Real.cos ψ * Real.cos angC + Real.sin ψ * Real.sin angC) ^ 2
          = Real.cos ψ ^ 2 * Real.cos angC ^ 2 + 2 * (Real.cos ψ * Real.sin ψ) *
              (Real.cos angC * Real.sin angC) + Real.sin ψ ^ 2 * Real.sin angC ^ 2 := by ring
        _ = Real.cos angB ^ 2 * Real.cos angC ^ 2 + 2 * (Real.cos angB * Real.sin angB) *
              (Real.cos angC * Real.sin angC) + Real.sin angB ^ 2 * Real.sin angC ^ 2 := by
            rw [hsq, hsame, hsin_ψ_sq]
        _ = (Real.cos angB * Real.cos angC + Real.sin angB * Real.sin angC) ^ 2 := by ring
    have hcos_add_sq : Real.cos (angB + angC) ^ 2 = Real.cos angA ^ 2 := by
      rw [show angB + angC = Real.pi - angA by linarith, Real.cos_pi_sub]; ring
    have htrig : 4 * (Real.cos angB * Real.sin angB) * (Real.cos angC * Real.sin angC) = 0 := by
      have hdiff : Real.cos (ψ - angC) ^ 2 = Real.cos angA ^ 2 := by
        rw [← sq_abs (Real.cos (ψ - angC)), hcos_ψC_abs]
      rw [hcos_sub_sq, ← hcos_add_sq, Real.cos_sub, Real.cos_add] at hdiff
      linarith
    have hsinB_pos : 0 < Real.sin angB := Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith)
    have hsinC_pos : 0 < Real.sin angC := Real.sin_pos_of_pos_of_lt_pi hC0 (by linarith)
    have htrig' : (Real.cos angB * Real.sin angB) * (Real.cos angC * Real.sin angC) = 0 := by
      linarith
    rcases mul_eq_zero.1 htrig' with hB_zero | hC_zero
    · have hcosB0 : Real.cos angB = 0 := (mul_eq_zero.1 hB_zero).resolve_right hsinB_pos.ne'
      have hcosψ0 : Real.cos ψ = 0 := abs_eq_zero.1 (hcos_ψ_abs.trans hcosB0)
      exact hcase_std (by rw [hcosψ0, hcosB0]; ring)
    · have hcosC0 : Real.cos angC = 0 := (mul_eq_zero.1 hC_zero).resolve_right hsinC_pos.ne'
      have hangC_eq : angC = Real.pi / 2 := by
        have hlt : angC < Real.pi := by linarith
        exact le_antisymm hd₁₂ (by
          by_contra! hlt2
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt2⟩).ne' hcosC0)
      have hAB_pi2 : angA + angB = Real.pi / 2 := by linarith
      have hcosA_eq : Real.cos angA = Real.sin angB := by
        rw [show angA = Real.pi / 2 - angB by linarith, Real.cos_pi_div_two_sub]
      have hsinA_eq : Real.sin angA = Real.cos angB := by
        rw [show angA = Real.pi / 2 - angB by linarith, Real.sin_pi_div_two_sub]
      have hsinC1 : Real.sin angC = 1 := by rw [hangC_eq, Real.sin_pi_div_two]
      have hsin_ψ_abs : |Real.sin ψ| = Real.sin angB := by
        rw [← hcosA_eq, ← hcos_ψC_abs, Real.cos_sub, hcosC0, hsinC1, mul_zero, zero_add, mul_one]
      have horth_neg : ⟪((-r₁ : Sphere2) : Euc3), (v' : Euc3)⟫ = 0 := by
        rw [coe_neg_sphere, inner_neg_left, hp₁v', neg_zero]
      have hp₂'_alt : p₂' = TauCeti.greatCircle (-r₁) v' horth_neg angC := Subtype.ext <| by
        rw [hp₂'_eq, TauCeti.coe_greatCircle_apply r₁ v', TauCeti.coe_greatCircle_apply (-r₁) v',
          hcosC0, zero_smul, zero_smul]
      rcases abs_eq hcosB_nonneg |>.1 hcos_ψ_abs with hc_pos | hc_neg
      · rcases abs_eq hsinB_pos.le |>.1 hsin_ψ_abs with hs_pos | hs_neg
        · have hr₃_eq : r₃ = TauCeti.greatCircle (-r₁) v' horth_neg (angC + angA) :=
            Subtype.ext <| by
              rw [← hψ, TauCeti.coe_greatCircle_apply r₁ v', TauCeti.coe_greatCircle_apply (-r₁) v',
                coe_neg_sphere, show angC + angA = angA + Real.pi / 2 by linarith,
                Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hsinA_eq, hcosA_eq, hc_pos,
                hs_pos]
              module
          exact ⟨Set.range (TauCeti.greatCircle (-r₁) v' horth_neg), -r₁, p₂', r₃,
            by rw [sphereToElliptic_neg, hr₁_mk], hp₂'_mk, hr₃_mk, by
              convert hasCyclicGreatCircleArcs_greatCircle horth_neg hA0 hB0 hC0 hdsum
              · exact (TauCeti.greatCircle_zero (-r₁) v' horth_neg).symm⟩
        · exact hcase_std (by rw [hc_pos, hs_neg]; ring)
      · rcases abs_eq hsinB_pos.le |>.1 hsin_ψ_abs with hs_pos | hs_neg
        · exact hcase_std (by rw [hc_neg, hs_pos]; ring)
        · have hr₃_eq : -r₃ = TauCeti.greatCircle (-r₁) v' horth_neg (angC + angA) :=
            Subtype.ext <| by
              rw [coe_neg_sphere, ← hψ, TauCeti.coe_greatCircle_apply r₁ v',
                TauCeti.coe_greatCircle_apply (-r₁) v', coe_neg_sphere,
                show angC + angA = angA + Real.pi / 2 by linarith,
                Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hsinA_eq, hcosA_eq, hc_neg,
                hs_neg]
              module
          exact ⟨Set.range (TauCeti.greatCircle (-r₁) v' horth_neg), -r₁, p₂', -r₃,
            by rw [sphereToElliptic_neg, hr₁_mk], hp₂'_mk, by rw [sphereToElliptic_neg, hr₃_mk], by
              convert hasCyclicGreatCircleArcs_greatCircle horth_neg hA0 hB0 hC0 hdsum
              · exact (TauCeti.greatCircle_zero (-r₁) v' horth_neg).symm⟩
  · exact hcase_std hopp

private lemma not_ellipticCollinear_sphereToElliptic_of_linearIndependent {q₁ q₂ q₃ : Sphere2}
    (hli : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)]) :
    ¬ EllipticCollinear (sphereToElliptic q₁) (sphereToElliptic q₂) (sphereToElliptic q₃) := by
  rw [sphereToElliptic_def, sphereToElliptic_def, sphereToElliptic_def, ellipticCollinear_mk_iff]
  rintro ⟨W, hW, h1, h2, h3⟩
  have hle : Submodule.span ℝ (Set.range ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)]) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  have hfr := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at hfr
  omega

private lemma exists_elliptic_triangle_of_angularDist_eq_zero
    {P₁ P₂ P₃ : ℙ ℝ Euc3}
    (hd₃₁ : P₃.angularDist P₁ ≤ Real.pi / 2)
    (hdsum : P₂.angularDist P₃ + P₃.angularDist P₁ + P₁.angularDist P₂ = Real.pi)
    (hd₁₂ : P₁.angularDist P₂ = 0)
    {α β γ : ℝ} (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ)
    (hsum : α + β + γ < 2 * Real.pi) (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β) :
    ∃ Q₁ Q₂ Q₃ : ℙ ℝ Euc3,
      ¬ EllipticCollinear Q₁ Q₂ Q₃ ∧
      EllipticCollinear P₁ Q₂ Q₃ ∧ EllipticCollinear P₂ Q₃ Q₁ ∧ EllipticCollinear P₃ Q₁ Q₂ ∧
      Q₂.angularDist Q₃ = min α (Real.pi - α) ∧
      Q₃.angularDist Q₁ = min β (Real.pi - β) ∧
      Q₁.angularDist Q₂ = min γ (Real.pi - γ) := by
  have hP₁₂ : P₁ = P₂ := (Projectivization.angularDist_eq_zero_iff P₁ P₂).1 hd₁₂
  have hd_eq : P₂.angularDist P₃ = P₃.angularDist P₁ := by
    rw [← hP₁₂, angularDist_comm]
  have hd_pi2 : P₁.angularDist P₃ = Real.pi / 2 := by
    rw [hP₁₂]; linarith
  have horth_P : ⟪P₁.unitRep, P₃.unitRep⟫ = 0 :=
    (Projectivization.angularDist_eq_pi_div_two_iff P₁ P₃).1 hd_pi2
  obtain ⟨q₁, q₂, q₃, hli, hq₂₃, hq₃₁, hq₁₂⟩ :=
    exists_spherical_triangle_vertices hα₀ hβ₀ hγ₀ hsum hα hβ hγ
  have hli₁₂ : LinearIndependent ℝ ![(q₁ : Euc3), (q₂ : Euc3)] := by
    convert hli.comp ![0, 1] (by decide) using 1
    ext i; fin_cases i <;> rfl
  classical
  let w : Euc3 :=
    if ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 0 ∧ ⟪(q₃ : Euc3), (q₂ : Euc3)⟫ = 0 then (q₂ : Euc3)
    else ⟪(q₃ : Euc3), (q₂ : Euc3)⟫ • (q₁ : Euc3) - ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ • (q₂ : Euc3)
  have hw_mem : w ∈ Submodule.span ℝ {(q₁ : Euc3), (q₂ : Euc3)} := by
    dsimp [w]
    split_ifs
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hw_orth : ⟪(q₃ : Euc3), w⟫ = 0 := by
    dsimp [w]
    split_ifs with h0
    · exact h0.2
    · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      ring
  have hw_ne : w ≠ 0 := by
    dsimp [w]
    split_ifs with h0
    · exact coe_sphere2_ne_zero q₂
    · intro hzero
      have hcomb : ⟪(q₃ : Euc3), (q₂ : Euc3)⟫ • (q₁ : Euc3) +
          (-⟪(q₃ : Euc3), (q₁ : Euc3)⟫) • (q₂ : Euc3) = 0 := by
        rw [neg_smul, ← sub_eq_add_neg]; exact hzero
      have hc₁ : ⟪(q₃ : Euc3), (q₂ : Euc3)⟫ = 0 := by
        simpa using Fintype.linearIndependent_iff.1 hli₁₂
          ![⟪(q₃ : Euc3), (q₂ : Euc3)⟫, -⟪(q₃ : Euc3), (q₁ : Euc3)⟫]
          (by simpa [Fin.sum_univ_two] using hcomb) 0
      have hc₂ : ⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 0 := by
        have hneg : -⟪(q₃ : Euc3), (q₁ : Euc3)⟫ = 0 := by
          simpa using Fintype.linearIndependent_iff.1 hli₁₂
            ![⟪(q₃ : Euc3), (q₂ : Euc3)⟫, -⟪(q₃ : Euc3), (q₁ : Euc3)⟫]
            (by simpa [Fin.sum_univ_two] using hcomb) 1
        exact neg_eq_zero.1 hneg
      exact h0 ⟨hc₂, hc₁⟩
  let v : Euc3 := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw_ne)]
  have hv_orth : ⟪(q₃ : Euc3), v⟫ = 0 := by
    dsimp [v]; rw [real_inner_smul_right, hw_orth, mul_zero]
  have hv_mem : v ∈ Submodule.span ℝ {(q₁ : Euc3), (q₂ : Euc3)} :=
    Submodule.smul_mem _ _ hw_mem
  obtain ⟨e, he₃, hev⟩ := exists_linearIsometryEquiv_pair_unit
    (norm_coe_sphere2 q₃) hv_norm P₁.norm_unitRep P₃.norm_unitRep (hv_orth.trans horth_P.symm)
  let q'₁ : Sphere2 := e.sphereEquiv 1 q₁
  let q'₂ : Sphere2 := e.sphereEquiv 1 q₂
  let q'₃ : Sphere2 := e.sphereEquiv 1 q₃
  let Q₁ : ℙ ℝ Euc3 := sphereToElliptic q'₁
  let Q₂ : ℙ ℝ Euc3 := sphereToElliptic q'₂
  let Q₃ : ℙ ℝ Euc3 := sphereToElliptic q'₃
  have hli' : LinearIndependent ℝ ![(q'₁ : Euc3), (q'₂ : Euc3), (q'₃ : Euc3)] := by
    have hmap : ![(q'₁ : Euc3), (q'₂ : Euc3), (q'₃ : Euc3)] =
        e.toLinearMap ∘ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] := by
      ext i; fin_cases i <;> simp [q'₁, q'₂, q'₃]
    rw [hmap]
    exact hli.map' e.toLinearMap e.toLinearEquiv.ker
  have hQ₃_eq : Q₃ = P₁ := by
    have hval : (q'₃ : Euc3) = P₁.unitRep := by
      simpa [q'₃] using he₃
    have hq_eq : q'₃ = ⟨P₁.unitRep, mem_sphere_zero_iff_norm.2 P₁.norm_unitRep⟩ :=
      Subtype.ext hval
    dsimp [Q₃]
    rw [hq_eq, sphereToElliptic_unitRep]
  have hP₃_mem : P₃.unitRep ∈ Submodule.span ℝ {(q'₁ : Euc3), (q'₂ : Euc3)} := by
    have hspan_map : Submodule.span ℝ {(q'₁ : Euc3), (q'₂ : Euc3)} =
        (Submodule.span ℝ {(q₁ : Euc3), (q₂ : Euc3)}).map e.toLinearMap := by
      rw [Submodule.map_span, Set.image_pair]
      simp [q'₁, q'₂]
    rw [← hev, hspan_map]
    exact Submodule.mem_map_of_mem hv_mem
  have hfinrank_12 : Module.finrank ℝ (Submodule.span ℝ {(q'₁ : Euc3), (q'₂ : Euc3)}) = 2 := by
    have hli'₁₂ : LinearIndependent ℝ ![(q'₁ : Euc3), (q'₂ : Euc3)] := by
      have hmap : ![(q'₁ : Euc3), (q'₂ : Euc3)] = e.toLinearMap ∘ ![(q₁ : Euc3), (q₂ : Euc3)] := by
        ext i; fin_cases i <;> simp [q'₁, q'₂]
      rw [hmap]
      exact hli₁₂.map' e.toLinearMap e.toLinearEquiv.ker
    have hrange : Set.range ![(q'₁ : Euc3), (q'₂ : Euc3)] = {(q'₁ : Euc3), (q'₂ : Euc3)} := by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [← hrange, finrank_span_eq_card hli'₁₂, Fintype.card_fin]
  have hcol₃ : EllipticCollinear P₃ Q₁ Q₂ := by
    rw [← P₃.mk_unitRep]
    refine (ellipticCollinear_mk_iff P₃.unitRep_ne_zero
      (coe_sphere2_ne_zero q'₁) (coe_sphere2_ne_zero q'₂)).2 ?_
    exact ⟨Submodule.span ℝ {(q'₁ : Euc3), (q'₂ : Euc3)}, hfinrank_12, hP₃_mem,
      Submodule.subset_span (Set.mem_insert _ _),
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  refine ⟨Q₁, Q₂, Q₃, not_ellipticCollinear_sphereToElliptic_of_linearIndependent hli',
    ellipticCollinear_of_eq_outer hQ₃_eq.symm,
    ellipticCollinear_of_eq_left (hP₁₂.symm.trans hQ₃_eq.symm), hcol₃, ?_, ?_, ?_⟩
  · dsimp [Q₂, Q₃, q'₂, q'₃]
    rw [angularDist_sphereToElliptic, Metric.sphericalDist_sphereEquiv, hq₂₃]
  · dsimp [Q₃, Q₁, q'₃, q'₁]
    rw [angularDist_sphereToElliptic, Metric.sphericalDist_sphereEquiv, hq₃₁]
  · dsimp [Q₁, Q₂, q'₁, q'₂]
    rw [angularDist_sphereToElliptic, Metric.sphericalDist_sphereEquiv, hq₁₂]

/-- **Corollary 7 (Triangle Incidence in the Elliptic Plane)**: given three collinear points
`P₁, P₂, P₃` in `ℙ ℝ (EuclideanSpace ℝ (Fin 3))` whose pairwise elliptic distances are at most
`π / 2` and sum to `π`, and positive real numbers `α, β, γ` satisfying the spherical triangle
side bounds `α + β + γ < 2 * π`, `α < β + γ`, `β < γ + α`, and `γ < α + β`, there exist three
non-collinear points `Q₁, Q₂, Q₃` in the elliptic plane such that `(P₁, Q₂, Q₃)`, `(P₂, Q₃, Q₁)`,
and `(P₃, Q₁, Q₂)` are each collinear and the pairwise elliptic distances of `(Q₁, Q₂, Q₃)` are
`min α (π - α)`, `min β (π - β)`, and `min γ (π - γ)`. -/
theorem exists_elliptic_triangle
    {P₁ P₂ P₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 3))} (hcol : EllipticCollinear P₁ P₂ P₃)
    (hd₂₃ : P₂.angularDist P₃ ≤ Real.pi / 2)
    (hd₃₁ : P₃.angularDist P₁ ≤ Real.pi / 2)
    (hd₁₂ : P₁.angularDist P₂ ≤ Real.pi / 2)
    (hdsum : P₂.angularDist P₃ + P₃.angularDist P₁ + P₁.angularDist P₂ = Real.pi)
    {α β γ : ℝ} (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ)
    (hsum : α + β + γ < 2 * Real.pi) (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β) :
    ∃ Q₁ Q₂ Q₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)),
      ¬ EllipticCollinear Q₁ Q₂ Q₃ ∧
      EllipticCollinear P₁ Q₂ Q₃ ∧ EllipticCollinear P₂ Q₃ Q₁ ∧ EllipticCollinear P₃ Q₁ Q₂ ∧
      Q₂.angularDist Q₃ = min α (Real.pi - α) ∧
      Q₃.angularDist Q₁ = min β (Real.pi - β) ∧
      Q₁.angularDist Q₂ = min γ (Real.pi - γ) := by
  by_cases hC0 : P₁.angularDist P₂ = 0
  · exact exists_elliptic_triangle_of_angularDist_eq_zero hd₃₁ hdsum hC0 hα₀ hβ₀ hγ₀ hsum hα hβ hγ
  · by_cases hA0 : P₂.angularDist P₃ = 0
    · obtain ⟨Q₂, Q₃, Q₁, hncol, h1, h2, h3, d1, d2, d3⟩ :=
        exists_elliptic_triangle_of_angularDist_eq_zero hd₁₂ (by linarith) hA0
          hβ₀ hγ₀ hα₀ (by linarith) hβ hγ hα
      exact ⟨Q₁, Q₂, Q₃, fun h ↦ hncol h.perm₂₃₁, h3, h1, h2, d3, d1, d2⟩
    · by_cases hB0 : P₃.angularDist P₁ = 0
      · obtain ⟨Q₃, Q₁, Q₂, hncol, h1, h2, h3, d1, d2, d3⟩ :=
          exists_elliptic_triangle_of_angularDist_eq_zero hd₂₃ (by linarith) hB0
            hγ₀ hα₀ hβ₀ (by linarith) hγ hα hβ
        exact ⟨Q₁, Q₂, Q₃, fun h ↦ hncol h.perm₃₁₂, h2, h3, h1, d2, d3, d1⟩
      · have hA_pos : 0 < P₂.angularDist P₃ :=
          lt_of_le_of_ne (Projectivization.angularDist_nonneg _ _) (Ne.symm hA0)
        have hB_pos : 0 < P₃.angularDist P₁ :=
          lt_of_le_of_ne (Projectivization.angularDist_nonneg _ _) (Ne.symm hB0)
        have hC_pos : 0 < P₁.angularDist P₂ :=
          lt_of_le_of_ne (Projectivization.angularDist_nonneg _ _) (Ne.symm hC0)
        obtain ⟨C, p₁, p₂, p₃, hp₁_mk, hp₂_mk, hp₃_mk, hcyc⟩ :=
          exists_cyclic_lift_of_ellipticCollinear hcol hd₂₃ hd₃₁ hd₁₂ hdsum hA_pos hB_pos hC_pos
        obtain ⟨q₁, q₂, q₃, hli, hq₂₃, hq₃₁, hq₁₂⟩ :=
          exists_spherical_triangle_vertices hα₀ hβ₀ hγ₀ hsum hα hβ hγ
        obtain ⟨C', p'₁, p'₂, p'₃, hp'₁, hp'₂, hp'₃, hcyc'⟩ :=
          (sphericalGreatCircleQuestion_def _ _ _ _ _ _).1
            (sphericalGreatCircleQuestion_of_le_pi_div_two hli
              hA_pos hB_pos hC_pos hdsum hd₂₃ hd₃₁ hd₁₂)
        have hd_p₂₃ : Metric.sphericalDist 1 p'₂ p'₃ = Metric.sphericalDist 1 p₂ p₃ :=
          hcyc'.sphericalDist_second_third.trans hcyc.sphericalDist_second_third.symm
        have hd_p₁₂ : Metric.sphericalDist 1 p'₁ p'₂ = Metric.sphericalDist 1 p₁ p₂ :=
          hcyc'.sphericalDist_first_second.trans hcyc.sphericalDist_first_second.symm
        have hd_p₃₁ : Metric.sphericalDist 1 p'₃ p'₁ = Metric.sphericalDist 1 p₃ p₁ := by
          have hneg' := hcyc'.sphericalDist_third_neg_first
          have hneg := hcyc.sphericalDist_third_neg_first
          rw [Metric.sphericalDist_one, coe_neg_sphere, InnerProductGeometry.angle_neg_right,
            ← Metric.sphericalDist_one] at hneg' hneg
          linarith
        obtain ⟨e, he₁, he₂, he₃⟩ :=
          exists_linearIsometryEquiv_of_spherical_sides hd_p₂₃ hd_p₃₁ hd_p₁₂
        let q'₁ : Sphere2 := e.sphereEquiv 1 q₁
        let q'₂ : Sphere2 := e.sphereEquiv 1 q₂
        let q'₃ : Sphere2 := e.sphereEquiv 1 q₃
        let Q₁ : ℙ ℝ Euc3 := sphereToElliptic q'₁
        let Q₂ : ℙ ℝ Euc3 := sphereToElliptic q'₂
        let Q₃ : ℙ ℝ Euc3 := sphereToElliptic q'₃
        have hli' : LinearIndependent ℝ ![(q'₁ : Euc3), (q'₂ : Euc3), (q'₃ : Euc3)] := by
          have hmap : ![(q'₁ : Euc3), (q'₂ : Euc3), (q'₃ : Euc3)] =
              e.toLinearMap ∘ ![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] := by
            ext i; fin_cases i <;> simp [q'₁, q'₂, q'₃]
          rw [hmap]
          exact hli.map' e.toLinearMap e.toLinearEquiv.ker
        have hli₂₃ : LinearIndependent ℝ ![(q'₂ : Euc3), (q'₃ : Euc3)] := by
          convert hli'.comp ![1, 2] (by decide) using 1
          ext1 k; fin_cases k <;> rfl
        have hli₃₁ : LinearIndependent ℝ ![(q'₃ : Euc3), (q'₁ : Euc3)] := by
          convert hli'.comp ![2, 0] (by decide) using 1
          ext1 k; fin_cases k <;> rfl
        have hli₁₂ : LinearIndependent ℝ ![(q'₁ : Euc3), (q'₂ : Euc3)] := by
          convert hli'.comp ![0, 1] (by decide) using 1
          ext1 k; fin_cases k <;> rfl
        have hcol_side : ∀ {p a b : Sphere2},
            LinearIndependent ℝ ![(a : Euc3), (b : Euc3)] →
            p ∈ sideGreatCircle a b →
            EllipticCollinear (sphereToElliptic p) (sphereToElliptic a) (sphereToElliptic b) := by
          intro p a b hli_ab hp_ab
          rw [ellipticCollinear_sphereToElliptic_iff]
          exact ⟨sideGreatCircle a b, isGreatSubsphere_sideGreatCircle hli_ab, hp_ab,
            mem_sideGreatCircle.2 (Submodule.subset_span (Set.mem_insert _ _)),
            mem_sideGreatCircle.2
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
        have hp₁_side : p₁ ∈ sideGreatCircle q'₂ q'₃ := by
          rw [← he₁, ← map_sphereEquiv_sideGreatCircle]
          exact Set.mem_image_of_mem _ hp'₁.2
        have hp₂_side : p₂ ∈ sideGreatCircle q'₃ q'₁ := by
          rw [← he₂, ← map_sphereEquiv_sideGreatCircle]
          exact Set.mem_image_of_mem _ hp'₂.2
        have hp₃_side : p₃ ∈ sideGreatCircle q'₁ q'₂ := by
          rw [← he₃, ← map_sphereEquiv_sideGreatCircle]
          exact Set.mem_image_of_mem _ hp'₃.2
        have hd_map : ∀ a b : Sphere2,
            (sphereToElliptic (e.sphereEquiv 1 a)).angularDist
              (sphereToElliptic (e.sphereEquiv 1 b)) =
            min (Metric.sphericalDist 1 a b) (Real.pi - Metric.sphericalDist 1 a b) := fun a b ↦ by
          rw [angularDist_sphereToElliptic, Metric.sphericalDist_sphereEquiv]
        refine ⟨Q₁, Q₂, Q₃, not_ellipticCollinear_sphereToElliptic_of_linearIndependent hli',
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hp₁_mk]
          exact hcol_side hli₂₃ hp₁_side
        · rw [← hp₂_mk]
          exact hcol_side hli₃₁ hp₂_side
        · rw [← hp₃_mk]
          exact hcol_side hli₁₂ hp₃_side
        · exact (hd_map q₂ q₃).trans (by rw [hq₂₃])
        · exact (hd_map q₃ q₁).trans (by rw [hq₃₁])
        · exact (hd_map q₁ q₂).trans (by rw [hq₁₂])

/-- Concrete intended-domain witness for elliptic triangle incidence: three pairwise distinct
collinear points on the equatorial projective line at mutual elliptic distances `π / 3` satisfy all
hypotheses of `exists_elliptic_triangle` with `α = β = γ = π / 3` and admit non-collinear
elliptic triangle vertices `Q₁, Q₂, Q₃`. -/
theorem exists_elliptic_triangle_equilateral_unconditional :
    ∃ P₁ P₂ P₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)),
      P₁ ≠ P₂ ∧ P₂ ≠ P₃ ∧ P₃ ≠ P₁ ∧
      EllipticCollinear P₁ P₂ P₃ ∧
      P₂.angularDist P₃ = Real.pi / 3 ∧
      P₃.angularDist P₁ = Real.pi / 3 ∧
      P₁.angularDist P₂ = Real.pi / 3 ∧
      ∃ Q₁ Q₂ Q₃ : ℙ ℝ (EuclideanSpace ℝ (Fin 3)),
        ¬ EllipticCollinear Q₁ Q₂ Q₃ ∧
        EllipticCollinear P₁ Q₂ Q₃ ∧ EllipticCollinear P₂ Q₃ Q₁ ∧ EllipticCollinear P₃ Q₁ Q₂ ∧
        Q₂.angularDist Q₃ = Real.pi / 3 ∧
        Q₃.angularDist Q₁ = Real.pi / 3 ∧
        Q₁.angularDist Q₂ = Real.pi / 3 := by
  let e₀ : Euc3 := EuclideanSpace.single 0 1
  let e₁ : Euc3 := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let u₀ : Sphere2 := ⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩
  let u₁ : Sphere2 := ⟨e₁, mem_sphere_zero_iff_norm.2 he₁⟩
  let p₁ : Sphere2 := TauCeti.greatCircle u₀ u₁ he₀₁ 0
  let p₂ : Sphere2 := TauCeti.greatCircle u₀ u₁ he₀₁ (Real.pi / 3)
  let p₃ : Sphere2 := TauCeti.greatCircle u₀ u₁ he₀₁ (2 * Real.pi / 3)
  let P₁ : ℙ ℝ Euc3 := sphereToElliptic p₁
  let P₂ : ℙ ℝ Euc3 := sphereToElliptic p₂
  let P₃ : ℙ ℝ Euc3 := sphereToElliptic p₃
  have hd₁₂_sph : Metric.sphericalDist 1 p₁ p₂ = Real.pi / 3 := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2 p₁,
      norm_coe_sphere2 p₂, one_mul, div_one, TauCeti.inner_greatCircle, zero_sub, Real.cos_neg,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hd₂₃_sph : Metric.sphericalDist 1 p₂ p₃ = Real.pi / 3 := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2 p₂,
      norm_coe_sphere2 p₃, one_mul, div_one, TauCeti.inner_greatCircle,
      show Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hd₃₁_sph : Metric.sphericalDist 1 p₃ p₁ = 2 * Real.pi / 3 := by
    rw [Metric.sphericalDist_one, InnerProductGeometry.angle, norm_coe_sphere2 p₃,
      norm_coe_sphere2 p₁, one_mul, div_one, TauCeti.inner_greatCircle, sub_zero,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hd₁₂ : P₁.angularDist P₂ = Real.pi / 3 := by
    dsimp [P₁, P₂]; rw [angularDist_sphereToElliptic, hd₁₂_sph]
    exact min_eq_left (by linarith [Real.pi_pos])
  have hd₂₃ : P₂.angularDist P₃ = Real.pi / 3 := by
    dsimp [P₂, P₃]; rw [angularDist_sphereToElliptic, hd₂₃_sph]
    exact min_eq_left (by linarith [Real.pi_pos])
  have hd₃₁ : P₃.angularDist P₁ = Real.pi / 3 := by
    dsimp [P₃, P₁]; rw [angularDist_sphereToElliptic, hd₃₁_sph]
    rw [show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring]
    exact min_eq_right (by linarith [Real.pi_pos])
  have hcol : EllipticCollinear P₁ P₂ P₃ := by
    rw [ellipticCollinear_sphereToElliptic_iff]
    refine ⟨Set.range (TauCeti.greatCircle u₀ u₁ he₀₁), ?_, ⟨0, rfl⟩,
      ⟨Real.pi / 3, rfl⟩, ⟨2 * Real.pi / 3, rfl⟩⟩
    rw [TauCeti.range_greatCircle]
    refine Metric.isGreatSubsphere_of_finrank_eq 1 ?_
    have horth : Orthonormal ℝ ![(u₀ : Euc3), (u₁ : Euc3)] := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> exact norm_coe_sphere2 _
      · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
        · exact he₀₁
        · rw [real_inner_comm]; exact he₀₁
    have hrange : Set.range ![(u₀ : Euc3), (u₁ : Euc3)] = {(u₀ : Euc3), (u₁ : Euc3)} := by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [← hrange, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  have hpi3 : 0 < Real.pi / 3 := by linarith [Real.pi_pos]
  obtain ⟨Q₁, Q₂, Q₃, hncol, h1, h2, h3, dq23, dq31, dq12⟩ :=
    exists_elliptic_triangle hcol
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith) hpi3 hpi3 hpi3 (by linarith [Real.pi_pos]) (by linarith) (by linarith)
      (by linarith)
  have hmin : min (Real.pi / 3) (Real.pi - Real.pi / 3) = Real.pi / 3 := by
    rw [show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring]
    exact min_eq_left (by linarith [Real.pi_pos])
  refine ⟨P₁, P₂, P₃,
    fun h ↦ by rw [h, angularDist_self] at hd₁₂; linarith,
    fun h ↦ by rw [h, angularDist_self] at hd₂₃; linarith,
    fun h ↦ by rw [h, angularDist_self] at hd₃₁; linarith,
    hcol, hd₂₃, hd₃₁, hd₁₂, Q₁, Q₂, Q₃, hncol, h1, h2, h3,
    dq23.trans hmin, dq31.trans hmin, dq12.trans hmin⟩

end Papers.arxiv_2212_14017
