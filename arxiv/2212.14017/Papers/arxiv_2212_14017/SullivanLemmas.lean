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

public import Papers.arxiv_2212_14017.Sullivan
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sullivan Lemma 4, Lemma 5, and Coordinate-Frame Proposition 2

Second half of Section 3 of Michael Q. Rieck, *Related Problems in Spherical and Solid Geometry*,
`arXiv:2212.14017v2`, formalized on `EuclideanSpace ℝ (Fin 3)`:
Lemma 4 (`(i) ↔ (ii)`, `(iii) ↔ (iv)`, `(iii) → (ii)`), Lemma 5 (in general form and specialized
to spherical-side vertex coordinates), and the coordinate-frame proof of Proposition 2.

## Main declarations

* `Papers.arxiv_2212_14017.sullivan_lemma4_i_iff_ii`,
  `Papers.arxiv_2212_14017.sullivan_lemma4_iii_iff_iv`,
  `Papers.arxiv_2212_14017.sullivan_lemma4_quad_C'0`,
  `Papers.arxiv_2212_14017.sullivan_lemma4_quad_C''0`,
  `Papers.arxiv_2212_14017.sullivan_lemma4_iii_imp_ii`.
* `Papers.arxiv_2212_14017.sullivan_lemma5`,
  `Papers.arxiv_2212_14017.sullivan_lemma5_spherical`,
  `Papers.arxiv_2212_14017.solidTriangleQuestion_sullivan_of_le_pi_div_two`.

## Source correspondence

Section 3 of `Rieck_Spherical_and_Solid_Geometry.tex` (lines 185–232, Lemmas 4–5 and Prop. 2).

## Formalization notes

* Line 205: the inverse planar rigid motion adds an extra translation term `+ c csc γ sin θ` in
  its first coordinate (handled via `sullivanRigidMotionInv`; see `Sullivan.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2212_14017

open scoped RealInnerProductSpace
open EuclideanGeometry

local notation "Euc3" => EuclideanSpace ℝ (Fin 3)
local notation "Sphere2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Lemma 4 -/

private lemma sullivanRigidMotion_segment_C'C'' (a angA angB angC γ θ : ℝ) {P : Euc3}
    (hP : P ∈ segment ℝ (sullivanC' a angA angB angC γ 0) (sullivanC'' a angA angB angC γ 0)) :
    sullivanRigidMotion a angA angC γ θ P ∈
      segment ℝ (sullivanC' a angA angB angC γ θ) (sullivanC'' a angA angB angC γ θ) := by
  obtain ⟨_, _, hC'θ, hC''θ, _⟩ := sullivanRigidMotion_points a angA angB angC γ θ
  rw [segment_eq_image] at hP ⊢
  obtain ⟨t, ht, rfl⟩ := hP
  exact ⟨t, ht, by rw [sullivanRigidMotion_affine, hC'θ, hC''θ]⟩

/-- **Lemma 4 `(i) ↔ (ii)`**: `Ĉ(θ, ψ)` lies on the `z`-axis for some `(θ, ψ)` if and only if
the segment `C'(θ)C''(θ)` intersects `oabCircle` for every `θ`. -/
theorem sullivan_lemma4_i_iff_ii {a angA angB angC γ : ℝ}
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) (hγ0 : 0 < γ) (hγpi : γ < Real.pi) :
    (∃ θ ψ : ℝ, (sullivanC_hat a angA angB angC γ θ ψ) 0 = 0 ∧
        (sullivanC_hat a angA angB angC γ θ ψ) 1 = 0) ↔
      ∀ θ : ℝ, ((segment ℝ (sullivanC' a angA angB angC γ θ)
        (sullivanC'' a angA angB angC γ θ)) ∩ oabCircle a angA angC γ θ).Nonempty := by
  constructor
  · rintro ⟨θ₀, ψ₀, h0, h1⟩ θ
    have hseg0 : (0 : Euc3) ∈
        segment ℝ (sullivanC' a angA angB angC γ θ₀) (sullivanC'' a angA angB angC γ θ₀) :=
      (euc3_ext h0 h1 rfl : mkEuc3 ((sullivanC_hat a angA angB angC γ θ₀ ψ₀) 0)
        ((sullivanC_hat a angA angB angC γ θ₀ ψ₀) 1) 0 = 0) ▸
        xyProj_sullivanC_hat_mem_segment a angA angB angC γ θ₀ ψ₀
    set G₀ := sullivanRigidMotionInv a angA angC γ θ₀ 0
    have hG₀_seg : G₀ ∈
        segment ℝ (sullivanC' a angA angB angC γ 0) (sullivanC'' a angA angB angC γ 0) := by
      obtain ⟨_, _, hC'₀, hC''₀, _⟩ := sullivanRigidMotion_points a angA angB angC γ θ₀
      rw [segment_eq_image] at hseg0 ⊢
      obtain ⟨t, ht, hteq⟩ := hseg0
      dsimp only at hteq
      refine ⟨t, ht, (isometry_sullivanRigidMotion a angA angC γ θ₀).injective ?_⟩
      rw [sullivanRigidMotion_affine, hC'₀, hC''₀, hteq,
        sullivanRigidMotion_apply_sullivanRigidMotionInv]
    exact ⟨sullivanRigidMotion a angA angC γ θ G₀,
      sullivanRigidMotion_segment_C'C'' a angA angB angC γ θ hG₀_seg,
      (sullivanRigidMotion_mem_oabCircle_iff a angA angC γ θ G₀).2
        (sullivanRigidMotionInv_zero_mem_oabCircle0 a angA angC γ θ₀)⟩
  · intro hall
    obtain ⟨G, hG_seg, hG_circ⟩ := hall 0
    have hs₀ : 0 < sullivanSideC a angA angC / Real.sin γ :=
      div_pos (sullivanSideC_pos ha hA hB hC hsum) (Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi)
    obtain ⟨θ, hθ⟩ := exists_theta_sullivanRigidMotionInv_zero_eq hs₀ hG_circ
    have h0_seg : (0 : Euc3) ∈
        segment ℝ (sullivanC' a angA angB angC γ θ) (sullivanC'' a angA angB angC γ θ) := by
      have hm := sullivanRigidMotion_segment_C'C'' a angA angB angC γ θ hG_seg
      rwa [← hθ, sullivanRigidMotion_apply_sullivanRigidMotionInv] at hm
    obtain ⟨ψ, hψ⟩ := exists_psi_xyProj_sullivanC_hat_eq a angA angB angC γ θ h0_seg
    exact ⟨θ, ψ, by simpa using congrFun (congrArg WithLp.ofLp hψ) 0,
      by simpa using congrFun (congrArg WithLp.ofLp hψ) 1⟩

/-- **Lemma 4 `(iii) ↔ (iv)`**: equivalence of `∠C ≤ max(γ, π - γ)` and
`cos γ ≤ cos ∠C ∨ cos γ ≥ -cos ∠C`. -/
theorem sullivan_lemma4_iii_iff_iv {a angA angB angC γ θ : ℝ}
    (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi)
    (hγ0 : 0 < γ) (hγpi : γ < Real.pi) :
    (sullivanF a angA angB angC γ θ ∈ oabClosedDisk a angA angC γ θ ∧
        angC ≤ max γ (Real.pi - γ)) ↔
      (sullivanF a angA angB angC γ θ ∈ oabClosedDisk a angA angC γ θ ∧
        (Real.cos γ ≤ Real.cos angC ∨ Real.cos γ ≥ -Real.cos angC)) := by
  have hCpi : angC ≤ Real.pi := by linarith
  have h1 : angC ≤ γ ↔ Real.cos γ ≤ Real.cos angC :=
    ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi hC.le hγpi.le h,
      fun h ↦ not_lt.1 fun hlt ↦ not_le.2 (Real.strictAntiOn_cos ⟨hγ0.le, hγpi.le⟩
        ⟨hC.le, hCpi⟩ hlt) h⟩
  have h2 : angC ≤ Real.pi - γ ↔ Real.cos γ ≥ -Real.cos angC := by
    have h2' : angC ≤ Real.pi - γ ↔ Real.cos (Real.pi - γ) ≤ Real.cos angC :=
      ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi hC.le (by linarith) h,
        fun h ↦ not_lt.1 fun hlt ↦ not_le.2 (Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
          ⟨hC.le, hCpi⟩ hlt) h⟩
    rw [h2', Real.cos_pi_sub]; constructor <;> intro h <;> linarith
  rw [le_max_iff, h1, h2]

/-- Exact quadratic-form evaluation at `C'₀` and `C''₀`. -/
private lemma sullivan_lemma4_quad_pm {a angA angB angC γ ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi)
    (hγ : Real.sin γ ≠ 0) :
    let b := sullivanSideB a angA angB; let s₀ := sullivanSideC a angA angC / Real.sin γ
    let x := b * Real.cos (ε * angA + γ); let y := b * Real.sin (ε * angA + γ)
    Real.sin γ * (x ^ 2 + y ^ 2 - s₀ * y) = a * b * Real.sin (γ - ε * angC) := by
  intro b s₀ x y
  have hsA : Real.sin angA ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hA (by linarith)).ne'
  obtain ⟨hbA, hcA, _, _, _, _, _, _⟩ := sullivanSide_trig_identities (a := a) hA hB hC hsum
  set c := sullivanSideC a angA angC
  have hsinB : Real.sin angB = Real.sin (angA + angC) := by
    rw [show angB = Real.pi - (angA + angC) by linarith, Real.sin_pi_sub]
  have htrig : Real.sin (angA + angC) * Real.sin γ -
      Real.sin angC * Real.sin (ε * angA + γ) = Real.sin angA * Real.sin (γ - ε * angC) := by
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul, Real.sin_add, Real.sin_add, Real.sin_sub]; ring
    · rw [show -1 * angA + γ = γ - angA by ring, show γ - -1 * angC = γ + angC by ring,
        Real.sin_add, Real.sin_sub, Real.sin_add]; ring
  apply mul_right_cancel₀ hsA
  have hsimp : Real.sin γ * (x ^ 2 + y ^ 2 - s₀ * y) * Real.sin angA =
      b * ((b * Real.sin angA) * Real.sin γ - (c * Real.sin angA) * Real.sin (ε * angA + γ)) := by
    dsimp [x, y, s₀, c]
    have htrig_id : (b * Real.cos (ε * angA + γ)) ^ 2 + (b * Real.sin (ε * angA + γ)) ^ 2 =
        b ^ 2 := by
      linear_combination b ^ 2 * Real.sin_sq_add_cos_sq (ε * angA + γ)
    rw [show x ^ 2 + y ^ 2 = (b * Real.cos (ε * angA + γ)) ^ 2 + (b * Real.sin (ε * angA + γ)) ^ 2
      from rfl]
    rw [htrig_id]
    field_simp [hγ]
  rw [hsimp, hbA, hcA, hsinB]
  calc b * (a * Real.sin (angA + angC) * Real.sin γ - a * Real.sin angC * Real.sin (ε * angA + γ))
      = a * b * (Real.sin (angA + angC) * Real.sin γ -
          Real.sin angC * Real.sin (ε * angA + γ)) := by ring
    _ = a * b * Real.sin (γ - ε * angC) * Real.sin angA := by rw [htrig]; ring

/-- Exact quadratic-form evaluation at `C'₀`: `sin γ * Q₀(C'₀) = a * b * sin(γ - ∠C)`. -/
theorem sullivan_lemma4_quad_C'0 {a angA angB angC γ : ℝ}
    (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi)
    (hγ : Real.sin γ ≠ 0) :
    let C'₀ := sullivanC' a angA angB angC γ 0; let s₀ := sullivanSideC a angA angC / Real.sin γ
    Real.sin γ * (C'₀ 0 ^ 2 + C'₀ 1 ^ 2 - s₀ * C'₀ 1) =
      a * sullivanSideB a angA angB * Real.sin (γ - angC) := by
  simpa [sullivanC'_zero, sullivanC'_one] using
    sullivan_lemma4_quad_pm (a := a) (γ := γ) (Or.inl rfl) hA hB hC hsum hγ

/-- Exact quadratic-form evaluation at `C''₀`: `sin γ * Q₀(C''₀) = a * b * sin(π - γ - ∠C)`. -/
theorem sullivan_lemma4_quad_C''0 {a angA angB angC γ : ℝ}
    (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi)
    (hγ : Real.sin γ ≠ 0) :
    let C''₀ := sullivanC'' a angA angB angC γ 0; let s₀ := sullivanSideC a angA angC / Real.sin γ
    Real.sin γ * (C''₀ 0 ^ 2 + C''₀ 1 ^ 2 - s₀ * C''₀ 1) =
      a * sullivanSideB a angA angB * Real.sin (Real.pi - γ - angC) := by
  have h := sullivan_lemma4_quad_pm (a := a) (γ := γ) (Or.inr rfl) hA hB hC hsum hγ
  have hpi : Real.sin (Real.pi - γ - angC) = Real.sin (γ - -1 * angC) := by
    rw [show Real.pi - γ - angC = Real.pi - (γ - -1 * angC) by ring, Real.sin_pi_sub]
  simpa [sullivanC''_zero, sullivanC''_one, hpi] using h

/-- **Lemma 4 `(iii) → (ii)`**: if `F(θ₀)` lies in the closed disk `OAB` and `∠C ≤ max(γ, π - γ)`,
then `C'(θ)C''(θ)` intersects `oabCircle` for all `θ`. -/
theorem sullivan_lemma4_iii_imp_ii {a angA angB angC γ θ₀ : ℝ}
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    (hF : sullivanF a angA angB angC γ θ₀ ∈ oabClosedDisk a angA angC γ θ₀)
    (hang : angC ≤ max γ (Real.pi - γ)) :
    ∀ θ : ℝ, ((segment ℝ (sullivanC' a angA angB angC γ θ)
      (sullivanC'' a angA angB angC γ θ)) ∩ oabCircle a angA angC γ θ).Nonempty := by
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
  have hb_pos := sullivanSideB_pos ha hA hB hC hsum
  obtain ⟨_, _, _, _, hFθ₀⟩ := sullivanRigidMotion_points a angA angB angC γ θ₀
  have hF₀ : sullivanF a angA angB angC γ 0 ∈ oabClosedDisk a angA angC γ 0 :=
    (sullivanRigidMotion_mem_oabClosedDisk_iff a angA angC γ θ₀ _).1 (hFθ₀.symm ▸ hF)
  set s₀ := sullivanSideC a angA angC / Real.sin γ
  set Q₀ : Euc3 → ℝ := fun p ↦ p 0 ^ 2 + p 1 ^ 2 - s₀ * p 1
  have hQF₀ : Q₀ (sullivanF a angA angB angC γ 0) ≤ 0 := by
    simp only [mem_oabClosedDisk, Real.sin_zero, Real.cos_zero, zero_mul, one_mul, zero_add] at hF₀
    dsimp [Q₀, s₀]; linarith [hF₀.2]
  have hQ_ivt : ∀ {E : Euc3}, E 2 = 0 → 0 ≤ Q₀ E →
      ∃ P ∈ segment ℝ (sullivanF a angA angB angC γ 0) E, P ∈ oabCircle a angA angC γ 0 := by
    intro E hE2 hQE
    set F₀ := sullivanF a angA angB angC γ 0
    set g : ℝ → ℝ := fun t ↦ Q₀ ((1 - t) • F₀ + t • E)
    have hg_cont : Continuous g := by dsimp [g, Q₀]; fun_prop
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one' ℝ) hg_cont.continuousOn
      ⟨by simpa [g] using hQF₀, by simpa [g] using hQE⟩
    refine ⟨(1 - t) • F₀ + t • E, segment_eq_image ℝ F₀ E ▸ ⟨t, ht, rfl⟩, ?_⟩
    have hgt' := sub_eq_zero.1 hgt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hgt'
    rw [mem_oabCircle]
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sullivanF_two, mul_zero, hE2,
        add_zero, F₀]
    · simp only [Real.sin_zero, Real.cos_zero, zero_mul, one_mul, zero_add,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact hgt'
  have h0_inter : ((segment ℝ (sullivanC' a angA angB angC γ 0)
      (sullivanC'' a angA angB angC γ 0)) ∩ oabCircle a angA angC γ 0).Nonempty := by
    rcases le_max_iff.1 hang with hCγ | hCpiγ
    · have hsin : 0 ≤ Real.sin (γ - angC) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hQC' : 0 ≤ Q₀ (sullivanC' a angA angB angC γ 0) := by
        have hq := sullivan_lemma4_quad_C'0 (a := a) hA hB hC hsum hsγ.ne'
        dsimp [Q₀, s₀] at hq ⊢
        exact nonneg_of_mul_nonneg_right (by rw [hq]; positivity) hsγ
      obtain ⟨P, hP_seg, hP_circ⟩ := hQ_ivt (sullivanC'_two a angA angB angC γ 0) hQC'
      exact ⟨P, (convex_segment _ _).segment_subset
        (sullivanF_mem_segment a angA angB angC γ 0) (left_mem_segment _ _ _) hP_seg, hP_circ⟩
    · have hsin : 0 ≤ Real.sin (Real.pi - γ - angC) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hQC'' : 0 ≤ Q₀ (sullivanC'' a angA angB angC γ 0) := by
        have hq := sullivan_lemma4_quad_C''0 (a := a) hA hB hC hsum hsγ.ne'
        dsimp [Q₀, s₀] at hq ⊢
        exact nonneg_of_mul_nonneg_right (by rw [hq]; positivity) hsγ
      obtain ⟨P, hP_seg, hP_circ⟩ := hQ_ivt (sullivanC''_two a angA angB angC γ 0) hQC''
      exact ⟨P, (convex_segment _ _).segment_subset
        (sullivanF_mem_segment a angA angB angC γ 0) (right_mem_segment _ _ _) hP_seg, hP_circ⟩
  intro θ
  obtain ⟨G₀, hG₀_seg, hG₀_circ⟩ := h0_inter
  exact ⟨sullivanRigidMotion a angA angC γ θ G₀,
    sullivanRigidMotion_segment_C'C'' a angA angB angC γ θ hG₀_seg,
    (sullivanRigidMotion_mem_oabCircle_iff a angA angC γ θ G₀).2 hG₀_circ⟩

/-! ### 2. Lemma 5 and Coordinate-Frame Proposition 2 -/

private lemma sullivanC_hat_xy_eq {a angA angB angC γ θ ψ : ℝ} {x y : ℝ}
    (hx : (sullivanC_hat a angA angB angC γ θ ψ) 0 = x)
    (hy : (sullivanC_hat a angA angB angC γ θ ψ) 1 = y) :
    let b := sullivanSideB a angA angB; let F := sullivanF a angA angB angC γ θ
    F 0 * Real.cos (γ + θ) + F 1 * Real.sin (γ + θ) =
        x * Real.cos (γ + θ) + y * Real.sin (γ + θ) ∧
      b * Real.sin angA * Real.cos ψ =
        (x - F 0) * (-Real.sin (γ + θ)) + (y - F 1) * Real.cos (γ + θ) := by
  intro b F
  have hx' : F 0 - b * Real.sin angA * Real.sin (γ + θ) * Real.cos ψ = x := by
    simpa [F, b] using hx
  have hy' : F 1 + b * Real.sin angA * Real.cos (γ + θ) * Real.cos ψ = y := by
    simpa [F, b] using hy
  refine ⟨?_, ?_⟩
  · linear_combination Real.cos (γ + θ) * hx' + Real.sin (γ + θ) * hy'
  · linear_combination -Real.sin (γ + θ) * hx' + Real.cos (γ + θ) * hy' -
      b * Real.sin angA * Real.cos ψ * Real.sin_sq_add_cos_sq (γ + θ)

private lemma exists_psi_sullivanC_hat_eq_of_circle {a angA angB angC γ θ x y z : ℝ}
    (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC) (hsum : angA + angB + angC = Real.pi)
    (hb : 0 < sullivanSideB a angA angB)
    (hlam : (sullivanF a angA angB angC γ θ) 0 * Real.cos (γ + θ) +
        (sullivanF a angA angB angC γ θ) 1 * Real.sin (γ + θ) =
      x * Real.cos (γ + θ) + y * Real.sin (γ + θ))
    (hcirc : ((x - (sullivanF a angA angB angC γ θ) 0) * (-Real.sin (γ + θ)) +
        (y - (sullivanF a angA angB angC γ θ) 1) * Real.cos (γ + θ)) ^ 2 + z ^ 2 =
      (sullivanSideB a angA angB * Real.sin angA) ^ 2) :
    ∃ ψ : ℝ, sullivanC_hat a angA angB angC γ θ ψ = mkEuc3 x y z := by
  set b := sullivanSideB a angA angB; set F := sullivanF a angA angB angC γ θ
  set h := b * Real.sin angA
  have hh : 0 < h := mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hA (by linarith [hB, hC, hsum]))
  set u := (x - F 0) * (-Real.sin (γ + θ)) + (y - F 1) * Real.cos (γ + θ)
  have hunit : (u / h) ^ 2 + (z / h) ^ 2 = 1 := by field_simp [hh.ne']; exact hcirc
  obtain ⟨hcosψ, hsinψ⟩ := cos_sin_unitAngle hunit
  set ψ := unitAngle (u / h) (z / h)
  have hu_eq : h * Real.cos ψ = u := by rw [hcosψ]; exact mul_div_cancel₀ _ hh.ne'
  refine ⟨ψ, euc3_ext ?_ ?_ ?_⟩
  · simp only [sullivanC_hat_apply_zero, mkEuc3_zero]
    have hF0 : sullivanSideB a angA angB * Real.cos angA * Real.cos (γ + θ) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ = F 0 := by simp [F]
    rw [hF0]; dsimp [b, h]
    rw [show b * Real.sin angA * Real.sin (γ + θ) * Real.cos ψ =
      (h * Real.cos ψ) * Real.sin (γ + θ) by ring, hu_eq]
    dsimp [u]
    linear_combination Real.cos (γ + θ) * hlam + (x - F 0) * Real.sin_sq_add_cos_sq (γ + θ)
  · simp only [sullivanC_hat_apply_one, mkEuc3_one]
    have hF1 : sullivanSideB a angA angB * Real.cos angA * Real.sin (γ + θ) = F 1 := by simp [F]
    rw [hF1]; dsimp [b, h]
    rw [show b * Real.sin angA * Real.cos (γ + θ) * Real.cos ψ =
      (h * Real.cos ψ) * Real.cos (γ + θ) by ring, hu_eq]
    dsimp [u]
    linear_combination Real.sin (γ + θ) * hlam + (y - F 1) * Real.sin_sq_add_cos_sq (γ + θ)
  · simp only [sullivanC_hat_apply_two, mkEuc3_two]
    change h * Real.sin ψ = z
    rw [hsinψ]; exact mul_div_cancel₀ _ hh.ne'

private lemma exists_left_Ioo_of_continuousAt_gt {φ : ℝ → ℝ} {θ₀ θ₁ c : ℝ}
    (hφ : Continuous φ) (hθ : θ₀ < θ₁) (h1 : c < φ θ₁) :
    ∃ θ_star ∈ Set.Ioo θ₀ θ₁, c < φ θ_star := by
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hφ.continuousAt (φ θ₁ - c) (sub_pos.2 h1)
  set d := min ((θ₁ - θ₀) / 2) (ε / 2)
  have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  refine ⟨θ₁ - d, ⟨by dsimp [d]; linarith [min_le_left ((θ₁ - θ₀) / 2) (ε / 2)], by linarith⟩, ?_⟩
  have hdist : dist (θ₁ - d) θ₁ < ε := by
    rw [Real.dist_eq, show θ₁ - d - θ₁ = -d by ring, abs_neg, abs_of_pos hd_pos]
    dsimp [d]; linarith [min_le_right ((θ₁ - θ₀) / 2) (ε / 2)]
  have := hball hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.1 this).1]

private lemma ratio_sq_lower_bound {μ lam δ rad h : ℝ} (hh : 0 < h) :
    rad ^ 2 / ((1 + μ ^ 2) * h ^ 2) ≤ ((μ * (lam / δ) - rad) ^ 2 + (lam / δ) ^ 2) / h ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hh)]
  have hident : (1 + μ ^ 2) * ((μ * (lam / δ) - rad) ^ 2 + (lam / δ) ^ 2) =
      ((1 + μ ^ 2) * (lam / δ) - μ * rad) ^ 2 + rad ^ 2 := by ring
  nlinarith [sq_nonneg ((1 + μ ^ 2) * (lam / δ) - μ * rad)]

private lemma ratio_sq_gt_one_of_gt {μ lam δ rad h : ℝ} (hδ : δ ≠ 0) (hh : 0 < h)
    (hgt : 0 < (lam / h) ^ 2 - 2 * δ ^ 2) :
    1 < ((μ * (lam / δ) - rad) ^ 2 + (lam / δ) ^ 2) / h ^ 2 := by
  have hnum : 2 * (δ ^ 2 * h ^ 2) < lam ^ 2 := by
    have hmul : 0 < h ^ 2 * ((lam / h) ^ 2 - 2 * δ ^ 2) := mul_pos (sq_pos_of_pos hh) hgt
    have hdiv : h ^ 2 * (lam / h) ^ 2 = lam ^ 2 := by field_simp [hh.ne']
    linarith
  have hgt2 : 2 < (lam / δ) ^ 2 / h ^ 2 := by
    calc (2 : ℝ) = (2 * (δ ^ 2 * h ^ 2)) / (δ ^ 2 * h ^ 2) := by field_simp [hδ, hh.ne']
      _ < lam ^ 2 / (δ ^ 2 * h ^ 2) :=
          div_lt_div_of_pos_right hnum (mul_pos (sq_pos_of_ne_zero hδ) (sq_pos_of_pos hh))
      _ = (lam / δ) ^ 2 / h ^ 2 := by field_simp [hδ, hh.ne']
  have hnonneg : 0 ≤ (μ * (lam / δ) - rad) ^ 2 / h ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith [add_div ((μ * (lam / δ) - rad) ^ 2) ((lam / δ) ^ 2) (h ^ 2)]

private lemma sullivan_lemma5_setup {a angA angB angC γ θ₀ ψ₀ : ℝ}
    (hb : 0 < sullivanSideB a angA angB) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (h0 : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 0 = 0)
    (h1 : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 1 = 0)
    (hz₀ : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 2 ≠ 0) :
    let h := sullivanSideB a angA angB * Real.sin angA; let r₀ := h * Real.cos ψ₀
    0 < h ∧ r₀ ^ 2 < h ^ 2 ∧
      (sullivanF a angA angB angC γ θ₀) 0 * Real.cos (γ + θ₀) +
        (sullivanF a angA angB angC γ θ₀) 1 * Real.sin (γ + θ₀) = 0 ∧
      (sullivanF a angA angB angC γ θ₀) 0 * Real.sin (γ + θ₀) -
        (sullivanF a angA angB angC γ θ₀) 1 * Real.cos (γ + θ₀) = r₀ := by
  intro h r₀
  have hh : 0 < h := mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hA (by linarith [hB, hC, hsum]))
  obtain ⟨hlam₀, hr₀_eq⟩ := sullivanC_hat_xy_eq h0 h1
  have hr₀_lt : r₀ ^ 2 < h ^ 2 := by
    have hsq : r₀ ^ 2 + (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 2 ^ 2 = h ^ 2 := by
      simp only [r₀, h, sullivanC_hat_apply_two]
      linear_combination h ^ 2 * Real.sin_sq_add_cos_sq ψ₀
    nlinarith [sq_pos_iff.2 hz₀]
  refine ⟨hh, hr₀_lt, by linarith [hlam₀], ?_⟩
  dsimp [r₀, h]; linear_combination -hr₀_eq

private lemma sullivan_lemma5_degenerate {a angA angB angC γ θ₀ ψ₀ m n : ℝ}
    (hb : 0 < sullivanSideB a angA angB) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (h0 : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 0 = 0)
    (h1 : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 1 = 0)
    (hz₀ : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 2 ≠ 0)
    (hmn : ¬ (m = 0 ∧ n = 0))
    (hδ₀ : m * Real.cos (γ + θ₀) + n * Real.sin (γ + θ₀) = 0) :
    ∃ ψ z : ℝ, sullivanC_hat a angA angB angC γ θ₀ ψ = mkEuc3 (m * z) (n * z) z := by
  obtain ⟨b, hb_def⟩ : ∃ b, b = sullivanSideB a angA angB := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h, h = b * Real.sin angA := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀, r₀ = h * Real.cos ψ₀ := ⟨_, rfl⟩
  obtain ⟨hh, hr₀_lt, hF₀_lam, hF₀_rad⟩ :=
    sullivan_lemma5_setup hb hA hB hC hsum h0 h1 hz₀
  rw [← hb_def, ← hh_def] at hh hr₀_lt hF₀_rad
  rw [← hr₀_def] at hr₀_lt hF₀_rad
  obtain ⟨μ₀, hμ₀_def⟩ : ∃ μ₀, μ₀ = -m * Real.sin (γ + θ₀) + n * Real.cos (γ + θ₀) := ⟨_, rfl⟩
  have hμ₀_sq : μ₀ ^ 2 = m ^ 2 + n ^ 2 := by
    rw [hμ₀_def]; linear_combination (m ^ 2 + n ^ 2) * Real.sin_sq_add_cos_sq (γ + θ₀) -
      (m * Real.cos (γ + θ₀) + n * Real.sin (γ + θ₀)) * hδ₀
  have hμ₀_ne : μ₀ ≠ 0 := fun h0' ↦ hmn ⟨by nlinarith, by nlinarith⟩
  set g : ℝ → ℝ := fun ψ ↦ h * Real.cos ψ - μ₀ * h * Real.sin ψ - r₀
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg0 : 0 < g 0 := by
    dsimp [g]; simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
    nlinarith [abs_lt_of_sq_lt_sq' hr₀_lt hh.le]
  have hgpi : g Real.pi < 0 := by
    dsimp [g]; simp only [Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, sub_zero]
    nlinarith [abs_lt_of_sq_lt_sq' hr₀_lt hh.le]
  obtain ⟨ψ, _, hgψ⟩ :=
    intermediate_value_Icc' Real.pi_nonneg hg_cont.continuousOn ⟨hgpi.le, hg0.le⟩
  obtain ⟨z, hz_def⟩ : ∃ z, z = h * Real.sin ψ := ⟨_, rfl⟩
  have hz_eq : μ₀ * z = h * Real.cos ψ - r₀ := by dsimp [g] at hgψ; rw [hz_def]; linarith
  have hm_eq : m * z = -(μ₀ * z) * Real.sin (γ + θ₀) := by
    rw [hμ₀_def]; linear_combination z * Real.cos (γ + θ₀) * hδ₀ -
      m * z * Real.sin_sq_add_cos_sq (γ + θ₀)
  have hn_eq : n * z = (μ₀ * z) * Real.cos (γ + θ₀) := by
    rw [hμ₀_def]; linear_combination z * Real.sin (γ + θ₀) * hδ₀ -
      n * z * Real.sin_sq_add_cos_sq (γ + θ₀)
  refine ⟨ψ, z, euc3_ext ?_ ?_ (by simp [hz_def, hh_def, hb_def])⟩
  · simp only [sullivanC_hat_apply_zero, mkEuc3_zero]
    have hF0 : sullivanSideB a angA angB * Real.cos angA * Real.cos (γ + θ₀) +
        sullivanSideC a angA angC / Real.sin γ * Real.sin θ₀ =
        (sullivanF a angA angB angC γ θ₀) 0 := by simp
    rw [hF0, ← hb_def, ← hh_def, hm_eq, hz_eq]
    linear_combination Real.cos (γ + θ₀) * hF₀_lam + Real.sin (γ + θ₀) * hF₀_rad -
      (sullivanF a angA angB angC γ θ₀) 0 * Real.sin_sq_add_cos_sq (γ + θ₀)
  · simp only [sullivanC_hat_apply_one, mkEuc3_one]
    have hF1 : sullivanSideB a angA angB * Real.cos angA * Real.sin (γ + θ₀) =
        (sullivanF a angA angB angC γ θ₀) 1 := by simp
    rw [hF1, ← hb_def, ← hh_def, hn_eq, hz_eq]
    linear_combination Real.sin (γ + θ₀) * hF₀_lam - Real.cos (γ + θ₀) * hF₀_rad -
      (sullivanF a angA angB angC γ θ₀) 1 * Real.sin_sq_add_cos_sq (γ + θ₀)

private lemma sullivan_lemma5_transverse {a angA angB angC γ θ₀ ψ₀ m n : ℝ}
    (hb : 0 < sullivanSideB a angA angB) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (h0 : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 0 = 0)
    (h1 : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 1 = 0)
    (hz₀ : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 2 ≠ 0)
    (hmn : ¬ (m = 0 ∧ n = 0))
    (hδ₀ : m * Real.cos (γ + θ₀) + n * Real.sin (γ + θ₀) ≠ 0) :
    ∃ θ ψ z : ℝ, sullivanC_hat a angA angB angC γ θ ψ = mkEuc3 (m * z) (n * z) z := by
  obtain ⟨b, hb_def⟩ : ∃ b, b = sullivanSideB a angA angB := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h, h = b * Real.sin angA := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀, r₀ = h * Real.cos ψ₀ := ⟨_, rfl⟩
  obtain ⟨hh, hr₀_lt, hF₀_lam, hF₀_rad⟩ :=
    sullivan_lemma5_setup hb hA hB hC hsum h0 h1 hz₀
  rw [← hb_def, ← hh_def] at hh hr₀_lt hF₀_rad
  rw [← hr₀_def] at hr₀_lt hF₀_rad
  set δ : ℝ → ℝ := fun θ ↦ m * Real.cos (γ + θ) + n * Real.sin (γ + θ)
  set μ : ℝ → ℝ := fun θ ↦ -m * Real.sin (γ + θ) + n * Real.cos (γ + θ)
  set lam : ℝ → ℝ := fun θ ↦ (sullivanF a angA angB angC γ θ) 0 * Real.cos (γ + θ) +
    (sullivanF a angA angB angC γ θ) 1 * Real.sin (γ + θ)
  set rad : ℝ → ℝ := fun θ ↦ (sullivanF a angA angB angC γ θ) 0 * (-Real.sin (γ + θ)) +
    (sullivanF a angA angB angC γ θ) 1 * Real.cos (γ + θ)
  have hmn_pos : 0 < m ^ 2 + n ^ 2 := by
    rcases ne_or_eq m 0 with hm | hm
    · positivity
    · have hn : n ≠ 0 := fun hn ↦ hmn ⟨hm, hn⟩; rw [hm]; positivity
  set s_mn := Real.sqrt (m ^ 2 + n ^ 2)
  have hs_mn : 0 < s_mn := Real.sqrt_pos.2 hmn_pos
  have hunit1 : (-n / s_mn) ^ 2 + (m / s_mn) ^ 2 = 1 := by
    field_simp [hs_mn.ne']; rw [Real.sq_sqrt hmn_pos.le]; ring
  obtain ⟨hcos1, hsin1⟩ := cos_sin_unitAngle hunit1
  set θ_raw := unitAngle (-n / s_mn) (m / s_mn) - γ
  have hδ_sin : ∀ θ : ℝ, δ θ = s_mn * Real.sin (θ_raw - θ) := by
    intro θ
    have hm_eq : m = s_mn * Real.sin (γ + θ_raw) := by
      dsimp [θ_raw]; rw [add_sub_cancel, hsin1]; exact (mul_div_cancel₀ _ hs_mn.ne').symm
    have hn_eq : n = -s_mn * Real.cos (γ + θ_raw) := by
      dsimp [θ_raw]; rw [add_sub_cancel, hcos1]; field_simp [hs_mn.ne']
    have hsub : θ_raw - θ = (γ + θ_raw) - (γ + θ) := by ring
    dsimp [δ]; rw [hm_eq, hn_eq, hsub, Real.sin_sub]; ring
  set k : ℤ := ⌊(θ_raw - θ₀) / Real.pi⌋; set θ₁ := θ_raw - (k : ℝ) * Real.pi
  have hδ₁ : δ θ₁ = 0 := by
    rw [hδ_sin]; dsimp [θ₁]
    rw [show θ_raw - (θ_raw - (k : ℝ) * Real.pi) = (k : ℝ) * Real.pi by ring,
      Real.sin_int_mul_pi, mul_zero]
  have hk_le : (k : ℝ) * Real.pi ≤ θ_raw - θ₀ := (le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)
  have hlt_k1 : θ_raw - θ₀ < ((k : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)
  have hθ₀_lt_θ₁ : θ₀ < θ₁ := lt_of_le_of_ne (by dsimp [θ₁]; linarith) fun h ↦ hδ₀ (h ▸ hδ₁)
  have hθ₁_sub_lt_pi : θ₁ - θ₀ < Real.pi := by dsimp [θ₁]; linarith
  have hδ_ne_Ico : ∀ θ ∈ Set.Ico θ₀ θ₁, δ θ ≠ 0 := by
    intro θ hθ; rw [hδ_sin]
    have hsin_k : Real.sin (θ_raw - θ) = (-1 : ℝ) ^ k * Real.sin (θ₁ - θ) := by
      rw [show θ_raw - θ = (θ₁ - θ) + (k : ℝ) * Real.pi by dsimp [θ₁]; ring,
        Real.sin_add_int_mul_pi]
    rw [hsin_k]
    have hsin_pos : 0 < Real.sin (θ₁ - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1, hθ₁_sub_lt_pi])
    exact mul_ne_zero hs_mn.ne' (mul_ne_zero (zpow_ne_zero k (by norm_num)) hsin_pos.ne')
  by_cases hquad₁ : lam θ₁ = 0 ∧ rad θ₁ ^ 2 ≤ (1 + μ θ₁ ^ 2) * h ^ 2
  · obtain ⟨hlam₁, hdisc⟩ := hquad₁
    have hδ₁' : m * Real.cos (γ + θ₁) + n * Real.sin (γ + θ₁) = 0 := hδ₁
    have h1μ : 0 < 1 + μ θ₁ ^ 2 := by positivity
    obtain ⟨D, hD⟩ : ∃ D, D = (1 + μ θ₁ ^ 2) * h ^ 2 - rad θ₁ ^ 2 := ⟨_, rfl⟩
    obtain ⟨z, hz_def⟩ : ∃ z, z = (μ θ₁ * rad θ₁ + Real.sqrt D) / (1 + μ θ₁ ^ 2) := ⟨_, rfl⟩
    have hz_quad : (μ θ₁ * z - rad θ₁) ^ 2 + z ^ 2 = h ^ 2 := by
      have hident : (1 + μ θ₁ ^ 2) * ((μ θ₁ * z - rad θ₁) ^ 2 + z ^ 2) =
          ((1 + μ θ₁ ^ 2) * z - μ θ₁ * rad θ₁) ^ 2 + rad θ₁ ^ 2 := by ring
      have hlin : (1 + μ θ₁ ^ 2) * z - μ θ₁ * rad θ₁ = Real.sqrt D := by
        rw [hz_def]; field_simp [h1μ.ne']; ring
      rw [hlin, Real.sq_sqrt (hD ▸ sub_nonneg.2 hdisc), hD] at hident
      exact mul_left_cancel₀ h1μ.ne' (by linarith)
    have hm_eq : m * z = -(μ θ₁ * z) * Real.sin (γ + θ₁) := by
      dsimp [μ]; linear_combination z * Real.cos (γ + θ₁) * hδ₁' -
        m * z * Real.sin_sq_add_cos_sq (γ + θ₁)
    have hn_eq : n * z = (μ θ₁ * z) * Real.cos (γ + θ₁) := by
      dsimp [μ]; linear_combination z * Real.sin (γ + θ₁) * hδ₁' -
        n * z * Real.sin_sq_add_cos_sq (γ + θ₁)
    have hlam_eq : (sullivanF a angA angB angC γ θ₁) 0 * Real.cos (γ + θ₁) +
        (sullivanF a angA angB angC γ θ₁) 1 * Real.sin (γ + θ₁) =
        (m * z) * Real.cos (γ + θ₁) + (n * z) * Real.sin (γ + θ₁) := by
      rw [hm_eq, hn_eq]; dsimp [lam] at hlam₁; linarith
    have hu_eq : (m * z - (sullivanF a angA angB angC γ θ₁) 0) * (-Real.sin (γ + θ₁)) +
        (n * z - (sullivanF a angA angB angC γ θ₁) 1) * Real.cos (γ + θ₁) =
        μ θ₁ * z - rad θ₁ := by
      dsimp [μ, rad]; ring
    obtain ⟨ψ, hψ⟩ := exists_psi_sullivanC_hat_eq_of_circle hA hB hC hsum hb hlam_eq
      (by rw [hu_eq, ← hb_def, ← hh_def]; exact hz_quad)
    exact ⟨θ₁, ψ, z, hψ⟩
  · set f : ℝ → ℝ := fun θ ↦ ((μ θ * (lam θ / δ θ) - rad θ) ^ 2 + (lam θ / δ θ) ^ 2) / h ^ 2
    have hf₀ : f θ₀ < 1 := by
      have hlam₀' : lam θ₀ = 0 := hF₀_lam
      have hrad₀' : rad θ₀ = -r₀ := by dsimp [rad]; linear_combination -hF₀_rad
      dsimp [f]; rw [hlam₀', zero_div, mul_zero, zero_sub, hrad₀', zero_pow two_ne_zero,
        add_zero, neg_neg]; exact (div_lt_one (sq_pos_of_pos hh)).2 hr₀_lt
    have hδ_cont : Continuous δ := by dsimp [δ]; fun_prop
    have hμ_cont : Continuous μ := by dsimp [μ]; fun_prop
    have hlam_cont : Continuous lam := by
      dsimp [lam]; simp only [sullivanF_zero, sullivanF_one]; fun_prop
    have hrad_cont : Continuous rad := by
      dsimp [rad]; simp only [sullivanF_zero, sullivanF_one]; fun_prop
    have h_exists_star : ∃ θ_star ∈ Set.Ioo θ₀ θ₁, 1 < f θ_star := by
      by_cases hlam₁ : lam θ₁ = 0
      · have hdisc_gt : (1 + μ θ₁ ^ 2) * h ^ 2 < rad θ₁ ^ 2 :=
          lt_of_not_ge fun hle ↦ hquad₁ ⟨hlam₁, hle⟩
        set lb : ℝ → ℝ := fun θ ↦ rad θ ^ 2 / ((1 + μ θ ^ 2) * h ^ 2)
        have hlb_cont : Continuous lb := (hrad_cont.pow 2).div (by fun_prop) fun θ ↦ by positivity
        obtain ⟨θ_star, hstar_mem, hlb_star⟩ := exists_left_Ioo_of_continuousAt_gt hlb_cont
          hθ₀_lt_θ₁ ((one_lt_div (by positivity)).2 hdisc_gt)
        exact ⟨θ_star, hstar_mem, lt_of_lt_of_le hlb_star (ratio_sq_lower_bound hh)⟩
      · set g_rat : ℝ → ℝ := fun θ ↦ (lam θ / h) ^ 2 - 2 * δ θ ^ 2
        have hg_cont : Continuous g_rat := by dsimp [g_rat]; fun_prop
        have hg₁ : 0 < g_rat θ₁ := by
          dsimp [g_rat]; rw [hδ₁]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, sub_zero]
          exact sq_pos_of_ne_zero (div_ne_zero hlam₁ hh.ne')
        obtain ⟨θ_star, hstar_mem, hg_star⟩ :=
          exists_left_Ioo_of_continuousAt_gt hg_cont hθ₀_lt_θ₁ hg₁
        have hδ_star : δ θ_star ≠ 0 := hδ_ne_Ico θ_star ⟨hstar_mem.1.le, hstar_mem.2⟩
        exact ⟨θ_star, hstar_mem, ratio_sq_gt_one_of_gt hδ_star hh hg_star⟩
    obtain ⟨θ_star, hstar_mem, hf_star⟩ := h_exists_star
    have hf_contOn : ContinuousOn f (Set.Icc θ₀ θ_star) := by
      have hdiv : ContinuousOn (fun θ ↦ lam θ / δ θ) (Set.Icc θ₀ θ_star) :=
        hlam_cont.continuousOn.div hδ_cont.continuousOn fun θ hθ ↦
          hδ_ne_Ico θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hstar_mem.2⟩
      exact (((hμ_cont.continuousOn.mul hdiv).sub hrad_cont.continuousOn).pow 2 |>.add
        (hdiv.pow 2)).div_const (h ^ 2)
    obtain ⟨θ, hθ_mem, hfθ⟩ := intermediate_value_Icc hstar_mem.1.le hf_contOn
      ⟨hf₀.le, hf_star.le⟩
    have hδθ : δ θ ≠ 0 := hδ_ne_Ico θ ⟨hθ_mem.1, lt_of_le_of_lt hθ_mem.2 hstar_mem.2⟩
    obtain ⟨z, hz_def⟩ : ∃ z, z = lam θ / δ θ := ⟨_, rfl⟩
    set u := μ θ * z - rad θ
    have hcirc : u ^ 2 + z ^ 2 = h ^ 2 := by
      dsimp [f, u] at hfθ; rw [← hz_def] at hfθ
      exact (div_eq_one_iff_eq (sq_pos_of_pos hh).ne').1 hfθ
    have hlam_eq : (sullivanF a angA angB angC γ θ) 0 * Real.cos (γ + θ) +
        (sullivanF a angA angB angC γ θ) 1 * Real.sin (γ + θ) =
        (m * z) * Real.cos (γ + θ) + (n * z) * Real.sin (γ + θ) := by
      have hzδ : z * δ θ = lam θ := by rw [hz_def]; exact div_mul_cancel₀ _ hδθ
      dsimp [lam, δ] at hzδ; linarith
    have hu_eq : (m * z - (sullivanF a angA angB angC γ θ) 0) * (-Real.sin (γ + θ)) +
        (n * z - (sullivanF a angA angB angC γ θ) 1) * Real.cos (γ + θ) = u := by
      dsimp [u, μ, rad]; ring
    obtain ⟨ψ, hψ⟩ := exists_psi_sullivanC_hat_eq_of_circle hA hB hC hsum hb hlam_eq
      (by rw [hu_eq, ← hb_def, ← hh_def]; exact hcirc)
    exact ⟨θ, ψ, z, hψ⟩

/-- **Lemma 5**: if condition `(ii)` of Lemma 4 holds, then `SolidTriangleQuestion` holds on
`(ℓ₁, ℓ₂, ℓ₃)` for any linear subspace `ℓ₃` of `ℝ³` not contained in the `xy`-plane, in particular
any origin line not in the `xy`-plane. -/
theorem sullivan_lemma5 {a angA angB angC γ : ℝ} {ℓ₃ : Submodule ℝ Euc3}
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi) (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    (hnot_xy : ∃ p ∈ ℓ₃, p 2 ≠ 0)
    (hii : ∀ θ : ℝ, ((segment ℝ (sullivanC' a angA angB angC γ θ)
      (sullivanC'' a angA angB angC γ θ)) ∩ oabCircle a angA angC γ θ).Nonempty) :
    SolidTriangleQuestion sullivanLine1 (sullivanLine2 γ) ℓ₃ angA angB angC := by
  have hsγ : Real.sin γ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi).ne'
  have hb := sullivanSideB_pos ha hA hB hC hsum
  obtain ⟨w, hw_mem, hw2⟩ := hnot_xy
  obtain ⟨m, n, hm_def, hn_def⟩ : ∃ m n : ℝ, m = w 0 / w 2 ∧ n = w 1 / w 2 := ⟨_, _, rfl, rfl⟩
  have hv₃_mem : mkEuc3 m n 1 ∈ ℓ₃ := by
    have heq : (w 2)⁻¹ • w = mkEuc3 m n 1 := euc3_ext
      (by simp [hm_def, div_eq_inv_mul, mul_comm]) (by simp [hn_def, div_eq_inv_mul, mul_comm])
      (by simp [inv_mul_cancel₀ hw2])
    rw [← heq]; exact ℓ₃.smul_mem _ hw_mem
  have hmem_ℓ₃ : ∀ z : ℝ, mkEuc3 (m * z) (n * z) z ∈ ℓ₃ := fun z ↦ by
    have heq : z • mkEuc3 m n 1 = mkEuc3 (m * z) (n * z) z :=
      euc3_ext (by simp [mul_comm]) (by simp [mul_comm]) (by simp)
    rw [← heq]; exact ℓ₃.smul_mem _ hv₃_mem
  suffices hhit : ∃ θ ψ : ℝ, sullivanC_hat a angA angB angC γ θ ψ ∈ ℓ₃ by
    obtain ⟨θ, ψ, hC_mem⟩ := hhit
    obtain ⟨_, _, _, hAB, hBC, hCA, haA, haB, haC⟩ :=
      sullivan_triangle_ABC_hat γ θ ψ ha hA hB hC hsum
    rw [solidTriangleQuestion_def]
    exact ⟨sullivanA a angA angC γ θ, sullivanA_mem_sullivanLine1 a angA angC γ θ,
      sullivanB a angA angC γ θ, sullivanB_mem_sullivanLine2 hsγ a angA angC θ,
      sullivanC_hat a angA angB angC γ θ ψ, hC_mem, hAB, hBC, hCA, haA, haB, haC⟩
  obtain ⟨θ₀, ψ₀, h0, h1⟩ := (sullivan_lemma4_i_iff_ii ha hA hB hC hsum hγ0 hγpi).2 hii
  by_cases hz₀ : (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 2 = 0
  · refine ⟨θ₀, ψ₀, ?_⟩
    have heq : sullivanC_hat a angA angB angC γ θ₀ ψ₀ = mkEuc3 (m * 0) (n * 0) 0 :=
      euc3_ext (by simpa using h0) (by simpa using h1) (by simpa using hz₀)
    rw [heq]; exact hmem_ℓ₃ 0
  · by_cases hmn : m = 0 ∧ n = 0
    · set z₀ := (sullivanC_hat a angA angB angC γ θ₀ ψ₀) 2
      refine ⟨θ₀, ψ₀, ?_⟩
      have heq : sullivanC_hat a angA angB angC γ θ₀ ψ₀ = mkEuc3 (m * z₀) (n * z₀) z₀ :=
        euc3_ext (by simp [h0, hmn.1]) (by simp [h1, hmn.2]) rfl
      rw [heq]; exact hmem_ℓ₃ z₀
    · by_cases hδ₀ : m * Real.cos (γ + θ₀) + n * Real.sin (γ + θ₀) = 0
      · obtain ⟨ψ, z, hψ⟩ := sullivan_lemma5_degenerate hb hA hB hC hsum h0 h1 hz₀ hmn hδ₀
        exact ⟨θ₀, ψ, hψ ▸ hmem_ℓ₃ z⟩
      · obtain ⟨θ, ψ, z, hψ⟩ := sullivan_lemma5_transverse hb hA hB hC hsum h0 h1 hz₀ hmn hδ₀
        exact ⟨θ, ψ, hψ ▸ hmem_ℓ₃ z⟩

private lemma third_coord_ne_zero_of_spherical_sides {q₁ q₂ q₃ : Sphere2} {α β γ : ℝ}
    (hq₁ : (q₁ : Euc3) = mkEuc3 1 0 0)
    (hq₂ : (q₂ : Euc3) = mkEuc3 (Real.cos γ) (Real.sin γ) 0)
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hsum : α + β + γ < 2 * Real.pi)
    (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β)
    (h₂₃ : Metric.sphericalDist 1 q₂ q₃ = α) (h₃₁ : Metric.sphericalDist 1 q₃ q₁ = β)
    (h₁₂ : Metric.sphericalDist 1 q₁ q₂ = γ) :
    (q₃ : Euc3) 2 ≠ 0 := by
  have hli := linearIndependent_of_spherical_side_bounds hα₀ hβ₀ hγ₀ hsum hα hβ hγ h₂₃ h₃₁ h₁₂
  intro hz0
  have hsγ : Real.sin γ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hγ₀ (lt_pi_of_spherical_side_bounds hsum hα hβ hγ).2.2).ne'
  let c : Fin 3 → ℝ := fun i ↦ match i with
    | 0 => -((q₃ : Euc3) 0 - (q₃ : Euc3) 1 * Real.cos γ / Real.sin γ)
    | 1 => -((q₃ : Euc3) 1 / Real.sin γ)
    | 2 => 1
  have hlin := Fintype.linearIndependent_iff.1 hli c ?_ 2
  · simp [c] at hlin
  · have hsum_eq : (∑ i : Fin 3, c i • (![(q₁ : Euc3), (q₂ : Euc3), (q₃ : Euc3)] i)) =
        c 0 • (q₁ : Euc3) + c 1 • (q₂ : Euc3) + c 2 • (q₃ : Euc3) := by
      rw [Fin.sum_univ_three]; rfl
    rw [hsum_eq]
    refine euc3_ext ?_ ?_ ?_
    · simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hq₁, hq₂,
        mkEuc3_zero, mul_one]; field_simp [hsγ]; ring
    · simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hq₁, hq₂,
        mkEuc3_one, mul_zero]; field_simp [hsγ]; ring
    · simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hq₁, hq₂,
        mkEuc3_two, mul_zero, add_zero, hz0]

/-- **Lemma 5 (spherical-side specialization)**: when `q₁ = (1, 0, 0)`, `q₂ = (cos γ, sin γ, 0)`,
and `q₁, q₂, q₃` have spherical side lengths `(α, β, γ)`, condition `(ii)` of Lemma 4 implies
`SolidTriangleQuestion` on `(ℓ₁, ℓ₂, originLine q₃)`. -/
theorem sullivan_lemma5_spherical {a angA angB angC α β γ : ℝ} {q₁ q₂ q₃ : Sphere2}
    (ha : 0 < a) (hA : 0 < angA) (hB : 0 < angB) (hC : 0 < angC)
    (hsum : angA + angB + angC = Real.pi)
    (hq₁ : (q₁ : Euc3) = mkEuc3 1 0 0)
    (hq₂ : (q₂ : Euc3) = mkEuc3 (Real.cos γ) (Real.sin γ) 0)
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hsph : α + β + γ < 2 * Real.pi)
    (hα : α < β + γ) (hβ : β < γ + α) (hγ : γ < α + β)
    (h₂₃ : Metric.sphericalDist 1 q₂ q₃ = α) (h₃₁ : Metric.sphericalDist 1 q₃ q₁ = β)
    (h₁₂ : Metric.sphericalDist 1 q₁ q₂ = γ)
    (hii : ∀ θ : ℝ, ((segment ℝ (sullivanC' a angA angB angC γ θ)
      (sullivanC'' a angA angB angC γ θ)) ∩ oabCircle a angA angC γ θ).Nonempty) :
    SolidTriangleQuestion sullivanLine1 (sullivanLine2 γ) (originLine (q₃ : Euc3))
      angA angB angC := by
  have hγpi : γ < Real.pi := (lt_pi_of_spherical_side_bounds hsph hα hβ hγ).2.2
  have hz3 := third_coord_ne_zero_of_spherical_sides hq₁ hq₂ hα₀ hβ₀ hγ₀ hsph hα hβ hγ h₂₃ h₃₁ h₁₂
  exact sullivan_lemma5 ha hA hB hC hsum hγ₀ hγpi
    ⟨(q₃ : Euc3), mem_originLine.2 ⟨1, one_smul _ _⟩, hz3⟩ hii

/-- **Coordinate-Frame Proposition 2**: if `∠A, ∠B, ∠C ≤ π / 2`, then `SolidTriangleQuestion`
holds on `(ℓ₁, ℓ₂, ℓ₃)` for any linear subspace `ℓ₃` of `ℝ³` not contained in the `xy`-plane, in
particular any origin line not in the `xy`-plane. -/
theorem solidTriangleQuestion_sullivan_of_le_pi_div_two {angA angB angC γ : ℝ}
    {ℓ₃ : Submodule ℝ Euc3}
    (hA0 : 0 < angA) (hB0 : 0 < angB) (hC0 : 0 < angC) (hsum : angA + angB + angC = Real.pi)
    (hA : angA ≤ Real.pi / 2) (hB : angB ≤ Real.pi / 2) (hC : angC ≤ Real.pi / 2)
    (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    (hnot_xy : ∃ p ∈ ℓ₃, p 2 ≠ 0) :
    SolidTriangleQuestion sullivanLine1 (sullivanLine2 γ) ℓ₃ angA angB angC := by
  have hb := sullivanSideB_pos zero_lt_one hA0 hB0 hC0 hsum
  obtain ⟨_, _, _, _, hc_eq, _, _, _⟩ := sullivanSide_trig_identities (a := 1) hA0 hB0 hC0 hsum
  have hcosA : 0 ≤ Real.cos angA := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hA⟩
  have hcosB : 0 ≤ Real.cos angB := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hB⟩
  have hF₀ : sullivanF 1 angA angB angC γ 0 ∈ oabClosedDisk 1 angA angC γ 0 := by
    simp only [mem_oabClosedDisk, sullivanF_zero, sullivanF_one, sullivanF_two, add_zero,
      Real.sin_zero, Real.cos_zero, mul_zero, zero_mul, one_mul, zero_add, true_and]
    set b := sullivanSideB 1 angA angB; set c := sullivanSideC 1 angA angC
    have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
    calc (b * Real.cos angA * Real.cos γ) ^ 2 + (b * Real.cos angA * Real.sin γ) ^ 2
        = (b * Real.cos angA) ^ 2 := by
          linear_combination (b * Real.cos angA) ^ 2 * Real.sin_sq_add_cos_sq γ
      _ ≤ (b * Real.cos angA) * c := by
          have hbc : b * Real.cos angA ≤ c := by dsimp [b, c] at hc_eq ⊢; linarith [hcosB]
          have hmul := mul_le_mul_of_nonneg_left hbc (mul_nonneg hb.le hcosA)
          linarith [sq (b * Real.cos angA)]
      _ = c / Real.sin γ * (b * Real.cos angA * Real.sin γ) := by field_simp [hsγ.ne']
  have hangC : angC ≤ max γ (Real.pi - γ) := by
    rcases le_or_gt γ (Real.pi / 2) with hγ | hγ
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  exact sullivan_lemma5 zero_lt_one hA0 hB0 hC0 hsum hγ0 hγpi hnot_xy
    (sullivan_lemma4_iii_imp_ii zero_lt_one hA0 hB0 hC0 hsum hγ0 hγpi hF₀ hangC)

end Papers.arxiv_2212_14017
