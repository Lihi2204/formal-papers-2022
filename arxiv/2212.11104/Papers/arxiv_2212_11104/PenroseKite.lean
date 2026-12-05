module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiammetta Battaglia, Elisa Prato,
   "Generalized Laurent monomials in nonrational toric geometry", arXiv:2212.11104,
   https://arxiv.org/abs/2212.11104, DOI: https://doi.org/10.1090/conm/794/15927. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2212_11104.CanonicalAtlas
public import Papers.arxiv_2212_11104.HRepPolytope

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Penrose Kite Toric Quasifold

Section 3.4 of Battaglia–Prato (`arXiv:2212.11104`), constructing the nonrational Penrose kite
toric quasifold `X_Δ` over the pentagonal quasilattice `Q_5`:

- **Golden ratio and fifth roots of unity**: exact coordinates of `Y_0, ..., Y_4` in terms of
  `φ = (1 + √5) / 2` and `√(2 + φ)`, together with `φ = 1 + 1 / φ`, the linear relations
  `Y_2 = -Y_1 - φ Y_4`, `Y_3 = -φ Y_1 - Y_4`, and `∑ k, Y_k = 0`.
- **Pentagonal quasilattice `Q_5` and Penrose kite `Δ`**: inward facet normals
  `X_1 = -Y_1, X_2 = -Y_3, X_3 = Y_2, X_4 = Y_4`, H/V-representation equivalence of the kite with
  vertices `(0, 0), (√(2 + φ)/2, φ²/2), (0, φ), (-√(2 + φ)/2, φ²/2)`, edge lengths `(φ, φ, 1, 1)`,
  interior angles `(2π/5, 2π/5, 2π/5, 4π/5)`, quasirationality with respect to `Q_5`, and
  nonrationality via the irrational cross-ratio `φ² = φ + 1`.
- **Fundamental triple, `U_Σ`, and `N_ℂ`**: `kiteTriple` and `PenroseKiteQuasifold`, explicit
  open fan set `U_Σ = (ℂ² \ {0}) × (ℂ² \ {0})`, and explicit complex kernel
  `N_ℂ = {(e^{2πi(φ v - w)}, e^{2πi v}, e^{2πi w}, e^{2πi(φ w - v)}) | v, w ∈ ℂ}`.
- **Canonical 4-chart atlas and Laurent transition**: the four maximal cones
  `σ₂₃, σ₁₃, σ₁₄, σ₂₄`, fixed points `[0 : 1 : 1 : 0]` and `[1 : 0 : 1 : 0]`, explicit local cone
  groups `Γ₁₄ = {(e^{2πi φ h}, e^{2πi φ k})}` and `Γ₂₄ = {(e^{2πi(φ h + φ k)}, e^{-2πi φ h})}`,
  chart domains `V₁₄, V₂₄` and maps `η₁₄, η₂₄`, and the generalized Laurent transition
  `[z₁ : z₄] ↦ [z₁^{-1/φ} : z₁^{1/φ} z₄]`.

## Main declarations

- `Papers.arxiv_2212_11104.goldenRatio_eq_one_add_inv`, `fifthRootVec`, `fifthRootVec_zero`,
  `fifthRootVec_one`, `fifthRootVec_two`, `fifthRootVec_three`, `fifthRootVec_four`,
  `fifthRootVec_two_eq`, `fifthRootVec_three_eq`, `sum_fifthRootVec_eq_zero`.
- `Papers.arxiv_2212_11104.pentagonalQuasilattice`, `kiteRays`,
  `pentagonalQuasilattice_eq_span_kiteRays`, `mem_pentagonalQuasilattice_iff`,
  `isQuasilattice_pentagonalQuasilattice`, `kiteVerts`, `kiteBounds`, `penroseKite`,
  `penroseKite_edge_lengths`, `penroseKite_angles`, `penroseKite_eq_convexHull`,
  `not_isRationalPolytope_penroseKite`, `isQuasirationalPolytope_penroseKite`.
- `Papers.arxiv_2212_11104.kiteTriple`, `PenroseKiteQuasifold`, `kiteCone23`, `kiteCone13`,
  `kiteCone14`, `kiteCone24`, `kite_maximalCones_eq`, `openFanSet_kiteTriple`,
  `mem_complexKernel_kiteTriple_iff`.
- `Papers.arxiv_2212_11104.kite_fixedPoint_14`, `kite_fixedPoint_24`, `kiteEquiv14`,
  `kiteEquiv24`, `mem_localConeGroup_sigma14_iff`, `mem_localConeGroup_sigma24_iff`,
  `kite_chartDomain14_eq`, `kite_chartMap14_apply`, `kite_chartDomain24_eq`,
  `kite_chartMap24_apply`, `kite_chartTransition_14_to_24`,
  `kite_chartTransition_14_to_24_chosenLog`.

## Source correspondence

Compiled source: `laurent.tex` (`arXiv:2212.11104`),
Section 3.4 (lines 812–887) and Figure 3 (`kite.pdf`, `kitefan.pdf`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_11104

open Convex Convex.PolyhedralFan
open scoped RealInnerProductSpace

private lemma inner_toLp_two (x : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    ⟪x, WithLp.toLp 2 ![u, v]⟫ = x 0 * u + x 1 * v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma toLp_two_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ j : Fin 4, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma phi_gt_one : (1 : ℝ) < Real.goldenRatio := by
  have hsq := Real.goldenRatio_sq
  nlinarith [Real.goldenRatio_pos]

private lemma sqrt_two_add_phi_pos : 0 < Real.sqrt (2 + Real.goldenRatio) :=
  Real.sqrt_pos.mpr (by linarith [Real.goldenRatio_pos])

private lemma sq_sqrt_two_add_phi : Real.sqrt (2 + Real.goldenRatio) ^ 2 = 2 + Real.goldenRatio :=
  Real.sq_sqrt (by linarith [Real.goldenRatio_pos])

private lemma sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-! ### 1. Golden Ratio Identities and Fifth Roots of Unity -/

/-- The golden ratio identity `φ = 1 + 1 / φ`. -/
theorem goldenRatio_eq_one_add_inv : Real.goldenRatio = 1 + Real.goldenRatio⁻¹ := by
  have hne := Real.goldenRatio_ne_zero
  field_simp [hne]
  nlinarith [sq_sqrt_five]

/-- Exact value `cos (2π/5) = 1 / (2φ)`. -/
theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = 1 / (2 * Real.goldenRatio) := by
  have hpi5 : Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
    rw [Real.cos_pi_div_five, Real.goldenRatio]; ring
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, hpi5]
  have hne := Real.goldenRatio_ne_zero
  field_simp [hne]
  nlinarith [sq_sqrt_five]

/-- Exact value `sin (2π/5) = √(2 + φ) / 2`. -/
theorem sin_two_pi_div_five :
    Real.sin (2 * Real.pi / 5) = Real.sqrt (2 + Real.goldenRatio) / 2 := by
  have hsin_nn : 0 ≤ Real.sin (2 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hrhs_nn : 0 ≤ Real.sqrt (2 + Real.goldenRatio) / 2 := by positivity
  have hsq_eq : Real.sin (2 * Real.pi / 5) ^ 2 = (Real.sqrt (2 + Real.goldenRatio) / 2) ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
    rw [cos_two_pi_div_five] at hpyth
    have hne := Real.goldenRatio_ne_zero
    have h1 : Real.sin (2 * Real.pi / 5) ^ 2 = 1 - (1 / (2 * Real.goldenRatio)) ^ 2 := by linarith
    rw [h1, div_pow, div_pow, sq_sqrt_two_add_phi]
    field_simp [hne]
    nlinarith [sq_sqrt_five]
  nlinarith [sq_eq_sq₀ hsin_nn hrhs_nn]

/-- Exact value `cos (4π/5) = -φ / 2`. -/
theorem cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -Real.goldenRatio / 2 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_five, Real.goldenRatio]
  ring

/-- Exact value `sin (4π/5) = √(2 + φ) / (2φ)`. -/
theorem sin_four_pi_div_five :
    Real.sin (4 * Real.pi / 5) = Real.sqrt (2 + Real.goldenRatio) / (2 * Real.goldenRatio) := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have h2 := Real.sin_two_mul (Real.pi / 5)
  rw [show 2 * (Real.pi / 5) = 2 * Real.pi / 5 by ring, sin_two_pi_div_five,
    show Real.cos (Real.pi / 5) = Real.goldenRatio / 2 by
      rw [Real.cos_pi_div_five, Real.goldenRatio]; ring] at h2
  have hne := Real.goldenRatio_ne_zero
  field_simp [hne] at h2 ⊢
  linarith

/-- The five fifth roots of unity `Y_k = (cos(2πk/5), sin(2πk/5))` in `ℝ²`. -/
noncomputable def fifthRootVec (k : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k : ℝ) / 5), Real.sin (2 * Real.pi * (k : ℝ) / 5)]

/-- Definitional unfolding of `fifthRootVec`. -/
theorem fifthRootVec_def (k : Fin 5) :
    fifthRootVec k =
      WithLp.toLp 2
        ![Real.cos (2 * Real.pi * (k : ℝ) / 5), Real.sin (2 * Real.pi * (k : ℝ) / 5)] := by rfl

/-- Exact coordinates of `Y_0 = (1, 0)`. -/
theorem fifthRootVec_zero : fifthRootVec 0 = WithLp.toLp 2 ![1, 0] := by
  rw [fifthRootVec_def]; apply toLp_two_ext <;> simp

/-- Exact coordinates of `Y_1 = (1 / (2φ), √(2 + φ) / 2)`. -/
theorem fifthRootVec_one :
    fifthRootVec 1 =
      WithLp.toLp 2 ![1 / (2 * Real.goldenRatio), Real.sqrt (2 + Real.goldenRatio) / 2] := by
  rw [fifthRootVec_def]
  apply toLp_two_ext <;> simp [cos_two_pi_div_five, sin_two_pi_div_five]

/-- Exact coordinates of `Y_2 = (-φ / 2, √(2 + φ) / (2φ))`. -/
theorem fifthRootVec_two :
    fifthRootVec 2 =
      WithLp.toLp 2
        ![-Real.goldenRatio / 2, Real.sqrt (2 + Real.goldenRatio) / (2 * Real.goldenRatio)] := by
  rw [fifthRootVec_def]
  have harg : 2 * Real.pi * ((2 : Fin 5) : ℝ) / 5 = 4 * Real.pi / 5 := by norm_num; ring
  apply toLp_two_ext
  · simp only [Matrix.cons_val_zero, harg, cos_four_pi_div_five]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, harg, sin_four_pi_div_five]

/-- Exact coordinates of `Y_3 = (-φ / 2, -√(2 + φ) / (2φ))`. -/
theorem fifthRootVec_three :
    fifthRootVec 3 =
      WithLp.toLp 2
        ![-Real.goldenRatio / 2, -Real.sqrt (2 + Real.goldenRatio) / (2 * Real.goldenRatio)] := by
  rw [fifthRootVec_def]
  have harg : 2 * Real.pi * ((3 : Fin 5) : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by
    norm_num; ring
  apply toLp_two_ext
  · simp only [Matrix.cons_val_zero, harg, Real.cos_two_pi_sub, cos_four_pi_div_five]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, harg, Real.sin_two_pi_sub,
      sin_four_pi_div_five, neg_div]

/-- Exact coordinates of `Y_4 = (1 / (2φ), -√(2 + φ) / 2)`. -/
theorem fifthRootVec_four :
    fifthRootVec 4 =
      WithLp.toLp 2 ![1 / (2 * Real.goldenRatio), -Real.sqrt (2 + Real.goldenRatio) / 2] := by
  rw [fifthRootVec_def]
  have harg : 2 * Real.pi * ((4 : Fin 5) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
    norm_num; ring
  apply toLp_two_ext
  · simp only [Matrix.cons_val_zero, harg, Real.cos_two_pi_sub, cos_two_pi_div_five]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, harg, Real.sin_two_pi_sub,
      sin_two_pi_div_five, neg_div]

/-- Linear relation `Y_2 = -Y_1 - φ Y_4`. -/
theorem fifthRootVec_two_eq :
    fifthRootVec 2 = -fifthRootVec 1 - Real.goldenRatio • fifthRootVec 4 := by
  have hne := Real.goldenRatio_ne_zero
  apply toLp_two_ext
  · simp only [fifthRootVec_two, fifthRootVec_one, fifthRootVec_four, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hne]; nlinarith [sq_sqrt_five]
  · simp only [fifthRootVec_two, fifthRootVec_one, fifthRootVec_four, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hne]; nlinarith [sq_sqrt_five]

/-- Linear relation `Y_3 = -φ Y_1 - Y_4`. -/
theorem fifthRootVec_three_eq :
    fifthRootVec 3 = -(Real.goldenRatio • fifthRootVec 1) - fifthRootVec 4 := by
  have hne := Real.goldenRatio_ne_zero
  apply toLp_two_ext
  · simp only [fifthRootVec_three, fifthRootVec_one, fifthRootVec_four, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hne]; nlinarith [sq_sqrt_five]
  · simp only [fifthRootVec_three, fifthRootVec_one, fifthRootVec_four, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hne]; nlinarith [sq_sqrt_five]

/-- Linear relation `Y_0 = φ Y_1 + φ Y_4`. -/
theorem fifthRootVec_zero_eq :
    fifthRootVec 0 = Real.goldenRatio • fifthRootVec 1 + Real.goldenRatio • fifthRootVec 4 := by
  have hne := Real.goldenRatio_ne_zero
  apply toLp_two_ext
  · simp only [fifthRootVec_zero, fifthRootVec_one, fifthRootVec_four, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hne]; ring
  · simp only [fifthRootVec_zero, fifthRootVec_one, fifthRootVec_four, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- The five fifth roots of unity sum to zero: `∑ k, Y_k = 0`. -/
theorem sum_fifthRootVec_eq_zero : ∑ k : Fin 5, fifthRootVec k = 0 := by
  rw [Fin.sum_univ_five, fifthRootVec_zero_eq, fifthRootVec_two_eq, fifthRootVec_three_eq]
  abel

private lemma Y1_Y4_eq_imp {a₁ b₁ a₂ b₂ : ℝ}
    (h : a₁ • fifthRootVec 1 + b₁ • fifthRootVec 4 =
      a₂ • fifthRootVec 1 + b₂ • fifthRootVec 4) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fifthRootVec_one, fifthRootVec_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hphi := Real.goldenRatio_pos
  have hs := sqrt_two_add_phi_pos
  have hadd : (a₁ - a₂) + (b₁ - b₂) = 0 := by
    have hm : ((a₁ - a₂) + (b₁ - b₂)) * (1 / (2 * Real.goldenRatio)) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_right (by positivity)
  have hsub : (a₁ - a₂) - (b₁ - b₂) = 0 := by
    have hm : ((a₁ - a₂) - (b₁ - b₂)) * (Real.sqrt (2 + Real.goldenRatio) / 2) = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_right (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma vec_eq_Y1_Y4 (v : EuclideanSpace ℝ (Fin 2)) :
    v = (Real.goldenRatio * v 0 + v 1 / Real.sqrt (2 + Real.goldenRatio)) • fifthRootVec 1 +
      (Real.goldenRatio * v 0 - v 1 / Real.sqrt (2 + Real.goldenRatio)) • fifthRootVec 4 := by
  have hphi := Real.goldenRatio_ne_zero
  have hs := sqrt_two_add_phi_pos.ne'
  apply toLp_two_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fifthRootVec_one, fifthRootVec_four,
      Matrix.cons_val_zero]
    field_simp [hphi, hs]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fifthRootVec_one, fifthRootVec_four,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hphi, hs]; ring

/-! ### 2. Pentagonal Quasilattice `Q_5`, Normals, and Penrose Kite Polytope `Δ` -/

/-- The pentagonal quasilattice `Q_5 ⊆ ℝ²` generated over `ℤ` by the five fifth roots of unity. -/
noncomputable def pentagonalQuasilattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range fifthRootVec)

/-- Definitional unfolding of `pentagonalQuasilattice`. -/
theorem pentagonalQuasilattice_def :
    pentagonalQuasilattice = Submodule.span ℤ (Set.range fifthRootVec) := by rfl

/-- The four inward facet normals `X_1 = -Y_1`, `X_2 = -Y_3`, `X_3 = Y_2`, `X_4 = Y_4` of the
Penrose kite. -/
noncomputable def kiteRays : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![-fifthRootVec 1, -fifthRootVec 3, fifthRootVec 2, fifthRootVec 4]

/-- Definitional unfolding of `kiteRays`. -/
theorem kiteRays_def :
    kiteRays = ![-fifthRootVec 1, -fifthRootVec 3, fifthRootVec 2, fifthRootVec 4] := by rfl

@[simp]
theorem kiteRays_zero : kiteRays 0 = -fifthRootVec 1 := by rfl

@[simp]
theorem kiteRays_one : kiteRays 1 = -fifthRootVec 3 := by rfl

@[simp]
theorem kiteRays_two : kiteRays 2 = fifthRootVec 2 := by rfl

@[simp]
theorem kiteRays_three : kiteRays 3 = fifthRootVec 4 := by rfl

/-- Expansion `X_2 = φ Y_1 + Y_4`. -/
theorem kiteRays_one_eq : kiteRays 1 = Real.goldenRatio • fifthRootVec 1 + fifthRootVec 4 := by
  rw [kiteRays_one, fifthRootVec_three_eq]; abel

/-- Expansion `X_3 = -Y_1 - φ Y_4`. -/
theorem kiteRays_two_eq : kiteRays 2 = -fifthRootVec 1 - Real.goldenRatio • fifthRootVec 4 := by
  rw [kiteRays_two, fifthRootVec_two_eq]

private lemma kiteRays_zero_coords :
    kiteRays 0 =
      WithLp.toLp 2 ![-(1 / (2 * Real.goldenRatio)), -(Real.sqrt (2 + Real.goldenRatio) / 2)] := by
  rw [kiteRays_zero, fifthRootVec_one]; apply toLp_two_ext <;> simp

private lemma kiteRays_one_coords :
    kiteRays 1 =
      WithLp.toLp 2
        ![Real.goldenRatio / 2, Real.sqrt (2 + Real.goldenRatio) / (2 * Real.goldenRatio)] := by
  rw [kiteRays_one, fifthRootVec_three]; apply toLp_two_ext <;> simp [neg_div]

private lemma kiteRays_two_coords :
    kiteRays 2 =
      WithLp.toLp 2
        ![-Real.goldenRatio / 2, Real.sqrt (2 + Real.goldenRatio) / (2 * Real.goldenRatio)] := by
  rw [kiteRays_two, fifthRootVec_two]

private lemma kiteRays_three_coords :
    kiteRays 3 =
      WithLp.toLp 2 ![1 / (2 * Real.goldenRatio), -Real.sqrt (2 + Real.goldenRatio) / 2] := by
  rw [kiteRays_three, fifthRootVec_four]

/-- `Q_5` coincides with the `ℤ`-span of the four inward normals `{X_1, X_2, X_3, X_4}`. -/
theorem pentagonalQuasilattice_eq_span_kiteRays :
    pentagonalQuasilattice = Submodule.span ℤ (Set.range kiteRays) := by
  apply le_antisymm
  · rw [pentagonalQuasilattice_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hx0 : -fifthRootVec 1 ∈ Submodule.span ℤ (Set.range kiteRays) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hx1 : -fifthRootVec 3 ∈ Submodule.span ℤ (Set.range kiteRays) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hx2 : fifthRootVec 2 ∈ Submodule.span ℤ (Set.range kiteRays) :=
      Submodule.subset_span ⟨2, rfl⟩
    have hx3 : fifthRootVec 4 ∈ Submodule.span ℤ (Set.range kiteRays) :=
      Submodule.subset_span ⟨3, rfl⟩
    have hy1 : fifthRootVec 1 ∈ Submodule.span ℤ (Set.range kiteRays) := by
      simpa using Submodule.neg_mem _ hx0
    have hy3 : fifthRootVec 3 ∈ Submodule.span ℤ (Set.range kiteRays) := by
      simpa using Submodule.neg_mem _ hx1
    fin_cases k
    · have hy0 : fifthRootVec 0 =
          -(fifthRootVec 1 + fifthRootVec 2 + fifthRootVec 3 + fifthRootVec 4) := by
        have hsum := sum_fifthRootVec_eq_zero
        rw [Fin.sum_univ_five] at hsum
        refine eq_neg_of_add_eq_zero_left ?_
        rw [← hsum]; abel
      change fifthRootVec 0 ∈ _
      rw [SetLike.mem_coe, hy0]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ hy1 hx2) hy3) hx3)
    · exact hy1
    · exact hx2
    · exact hy3
    · exact hx3
  · rw [pentagonalQuasilattice_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨3, rfl⟩)
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩

private lemma kiteRays_mem_pentagonalQuasilattice :
    ∀ j : Fin 4, kiteRays j ∈ pentagonalQuasilattice := fun j ↦ by
  rw [pentagonalQuasilattice_eq_span_kiteRays]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Explicit characterization of `Q_5` in the `ℝ`-basis `{Y_1, Y_4}`:
`v ∈ Q_5 ↔ ∃ a b c d : ℤ, v = (a + b φ) Y_1 + (c + d φ) Y_4`. -/
theorem mem_pentagonalQuasilattice_iff {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ pentagonalQuasilattice ↔
      ∃ a b c d : ℤ,
        v = ((a : ℝ) + (b : ℝ) * Real.goldenRatio) • fifthRootVec 1 +
          ((c : ℝ) + (d : ℝ) * Real.goldenRatio) • fifthRootVec 4 := by
  constructor
  · intro hv
    rw [pentagonalQuasilattice_def] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      fin_cases k
      · exact ⟨0, 1, 0, 1, by simp [fifthRootVec_zero_eq]⟩
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨-1, 0, 0, -1, by simp [fifthRootVec_two_eq, sub_eq_add_neg]⟩
      · exact ⟨0, -1, -1, 0, by simp [fifthRootVec_three_eq, sub_eq_add_neg]⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
    | zero => exact ⟨0, 0, 0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := hx
      obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := hy
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, ?_⟩
      simp only [Int.cast_add, add_mul, add_smul]
      abel
    | smul m x _ hx =>
      obtain ⟨a, b, c, d, rfl⟩ := hx
      refine ⟨m * a, m * b, m * c, m * d, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_add, smul_smul, smul_smul]
      push_cast; congr 2 <;> ring
  · rintro ⟨a, b, c, d, rfl⟩
    have hv :
        ((a : ℝ) + (b : ℝ) * Real.goldenRatio) • fifthRootVec 1 +
          ((c : ℝ) + (d : ℝ) * Real.goldenRatio) • fifthRootVec 4 =
        (a - d) • fifthRootVec 1 + (c - b) • fifthRootVec 4 +
          (-d) • fifthRootVec 2 + (-b) • fifthRootVec 3 := by
      simp only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_sub, Int.cast_neg, fifthRootVec_two_eq,
        fifthRootVec_three_eq]
      rw [smul_sub, smul_neg, smul_smul, smul_sub, smul_neg, smul_smul]
      simp only [neg_smul, neg_neg, sub_smul, add_smul, neg_mul, mul_comm (b : ℝ),
        mul_comm (d : ℝ)]
      abel
    rw [hv, pentagonalQuasilattice_def]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))

/-- `Q_5` is a quasilattice in `ℝ²`. -/
theorem isQuasilattice_pentagonalQuasilattice : IsQuasilattice pentagonalQuasilattice := by
  rw [isQuasilattice_iff]
  refine ⟨Submodule.fg_span (Set.finite_range _), eq_top_iff.mpr fun v _ ↦ ?_⟩
  rw [vec_eq_Y1_Y4 v]
  have hy1 : fifthRootVec 1 ∈ (pentagonalQuasilattice : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hy4 : fifthRootVec 4 ∈ (pentagonalQuasilattice : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.subset_span ⟨4, rfl⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hy1))
    (Submodule.smul_mem _ _ (Submodule.subset_span hy4))

/-- The four vertices of the Penrose kite `Δ`: `V_{23} = (0, 0)`, `V_{13} = (√(2 + φ)/2, φ²/2)`,
`V_{14} = (0, φ)`, `V_{24} = (-√(2 + φ)/2, φ²/2)`. -/
noncomputable def kiteVerts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0],
    WithLp.toLp 2 ![Real.sqrt (2 + Real.goldenRatio) / 2, Real.goldenRatio ^ 2 / 2],
    WithLp.toLp 2 ![0, Real.goldenRatio],
    WithLp.toLp 2 ![-Real.sqrt (2 + Real.goldenRatio) / 2, Real.goldenRatio ^ 2 / 2]]

/-- Definitional unfolding of `kiteVerts`. -/
theorem kiteVerts_def :
    kiteVerts =
      ![WithLp.toLp 2 ![0, 0],
        WithLp.toLp 2 ![Real.sqrt (2 + Real.goldenRatio) / 2, Real.goldenRatio ^ 2 / 2],
        WithLp.toLp 2 ![0, Real.goldenRatio],
        WithLp.toLp 2 ![-Real.sqrt (2 + Real.goldenRatio) / 2, Real.goldenRatio ^ 2 / 2]] := by rfl

@[simp]
theorem kiteVerts_zero : kiteVerts 0 = WithLp.toLp 2 ![0, 0] := by rfl

@[simp]
theorem kiteVerts_one :
    kiteVerts 1 =
      WithLp.toLp 2 ![Real.sqrt (2 + Real.goldenRatio) / 2, Real.goldenRatio ^ 2 / 2] := by rfl

@[simp]
theorem kiteVerts_two : kiteVerts 2 = WithLp.toLp 2 ![0, Real.goldenRatio] := by rfl

@[simp]
theorem kiteVerts_three :
    kiteVerts 3 =
      WithLp.toLp 2 ![-Real.sqrt (2 + Real.goldenRatio) / 2, Real.goldenRatio ^ 2 / 2] := by rfl

/-- The four H-representation lower bounds `b_j` for the Penrose kite `Δ`. -/
noncomputable def kiteBounds : Fin 4 → ℝ :=
  ![-Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2,
    0,
    0,
    -Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2]

/-- Definitional unfolding of `kiteBounds`. -/
theorem kiteBounds_def :
    kiteBounds =
      ![-Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2,
        0,
        0,
        -Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2] := by rfl

@[simp]
theorem kiteBounds_zero :
    kiteBounds 0 = -Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2 := by rfl

@[simp]
theorem kiteBounds_one : kiteBounds 1 = 0 := by rfl

@[simp]
theorem kiteBounds_two : kiteBounds 2 = 0 := by rfl

@[simp]
theorem kiteBounds_three :
    kiteBounds 3 = -Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2 := by rfl

/-- The Penrose kite polytope `Δ = {x ∈ ℝ² | ∀ j, b_j ≤ ⟪x, X_j⟫}`. -/
def penroseKite : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ j : Fin 4, kiteBounds j ≤ ⟪x, kiteRays j⟫}

/-- Definitional unfolding of `penroseKite`. -/
theorem penroseKite_def :
    penroseKite = {x | ∀ j : Fin 4, kiteBounds j ≤ ⟪x, kiteRays j⟫} := by rfl

/-- Coordinate characterization of membership in `penroseKite`. -/
theorem mem_penroseKite_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ penroseKite ↔
      x 0 / Real.goldenRatio + Real.sqrt (2 + Real.goldenRatio) * x 1 ≤
          Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) ∧
        0 ≤ Real.goldenRatio ^ 2 * x 0 + Real.sqrt (2 + Real.goldenRatio) * x 1 ∧
        Real.goldenRatio ^ 2 * x 0 ≤ Real.sqrt (2 + Real.goldenRatio) * x 1 ∧
        -(x 0 / Real.goldenRatio) + Real.sqrt (2 + Real.goldenRatio) * x 1 ≤
          Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) := by
  rw [penroseKite_def, Set.mem_ofPred_eq, forall_fin_four]
  simp only [kiteBounds_zero, kiteBounds_one, kiteBounds_two, kiteBounds_three,
    kiteRays_zero_coords, kiteRays_one_coords, kiteRays_two_coords, kiteRays_three_coords,
    inner_toLp_two]
  have hphi := Real.goldenRatio_pos
  have hne := Real.goldenRatio_ne_zero
  have e0 : x 0 * -(1 / (2 * Real.goldenRatio)) = -(x 0 / Real.goldenRatio) / 2 := by
    field_simp [hne]
  have e1 : x 0 * (Real.goldenRatio / 2) +
      x 1 * (Real.sqrt (2 + Real.goldenRatio) / (2 * Real.goldenRatio)) =
      (Real.goldenRatio ^ 2 * x 0 + Real.sqrt (2 + Real.goldenRatio) * x 1) /
        (2 * Real.goldenRatio) := by field_simp [hne]
  have e2 : x 0 * (-Real.goldenRatio / 2) +
      x 1 * (Real.sqrt (2 + Real.goldenRatio) / (2 * Real.goldenRatio)) =
      (Real.sqrt (2 + Real.goldenRatio) * x 1 - Real.goldenRatio ^ 2 * x 0) /
        (2 * Real.goldenRatio) := by field_simp [hne]; ring
  have e3 : x 0 * (1 / (2 * Real.goldenRatio)) = (x 0 / Real.goldenRatio) / 2 := by
    field_simp [hne]
  rw [e0, e1, e2, e3, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), zero_mul]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Edge lengths of the Penrose kite: two long edges of length `φ` and two short edges of length
`1` (ratio `φ`). -/
theorem penroseKite_edge_lengths :
    ‖kiteVerts 1 - kiteVerts 0‖ = Real.goldenRatio ∧
      ‖kiteVerts 3 - kiteVerts 0‖ = Real.goldenRatio ∧
      ‖kiteVerts 2 - kiteVerts 1‖ = 1 ∧
      ‖kiteVerts 2 - kiteVerts 3‖ = 1 := by
  have hsq := Real.goldenRatio_sq
  have hs := sq_sqrt_two_add_phi
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ‖kiteVerts 1 - kiteVerts 0‖ ^ 2 = Real.goldenRatio ^ 2 := by
      rw [hnorm_sq]; simp only [kiteVerts_one, kiteVerts_zero, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      nlinarith [div_pow (Real.sqrt (2 + Real.goldenRatio)) 2 2]
    nlinarith [norm_nonneg (kiteVerts 1 - kiteVerts 0), Real.goldenRatio_pos,
      sq_eq_sq₀ (norm_nonneg (kiteVerts 1 - kiteVerts 0)) Real.goldenRatio_pos.le]
  · have h2 : ‖kiteVerts 3 - kiteVerts 0‖ ^ 2 = Real.goldenRatio ^ 2 := by
      rw [hnorm_sq]; simp only [kiteVerts_three, kiteVerts_zero, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      nlinarith [div_pow (-Real.sqrt (2 + Real.goldenRatio)) 2 2]
    nlinarith [norm_nonneg (kiteVerts 3 - kiteVerts 0), Real.goldenRatio_pos,
      sq_eq_sq₀ (norm_nonneg (kiteVerts 3 - kiteVerts 0)) Real.goldenRatio_pos.le]
  · have h3 : ‖kiteVerts 2 - kiteVerts 1‖ ^ 2 = 1 ^ 2 := by
      rw [hnorm_sq]; simp only [kiteVerts_two, kiteVerts_one, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub]
      nlinarith [div_pow (Real.sqrt (2 + Real.goldenRatio)) 2 2]
    nlinarith [norm_nonneg (kiteVerts 2 - kiteVerts 1),
      sq_eq_sq₀ (norm_nonneg (kiteVerts 2 - kiteVerts 1)) zero_le_one]
  · have h4 : ‖kiteVerts 2 - kiteVerts 3‖ ^ 2 = 1 ^ 2 := by
      rw [hnorm_sq]; simp only [kiteVerts_two, kiteVerts_three, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub]
      nlinarith [div_pow (Real.sqrt (2 + Real.goldenRatio)) 2 2]
    nlinarith [norm_nonneg (kiteVerts 2 - kiteVerts 3),
      sq_eq_sq₀ (norm_nonneg (kiteVerts 2 - kiteVerts 3)) zero_le_one]

/-- The four interior angles of the Penrose kite are `2π/5`, `2π/5`, `2π/5`, and `4π/5`. -/
theorem penroseKite_angles :
    InnerProductGeometry.angle (kiteVerts 1 - kiteVerts 0) (kiteVerts 3 - kiteVerts 0) =
        2 * Real.pi / 5 ∧
      InnerProductGeometry.angle (kiteVerts 0 - kiteVerts 1) (kiteVerts 2 - kiteVerts 1) =
        2 * Real.pi / 5 ∧
      InnerProductGeometry.angle (kiteVerts 0 - kiteVerts 3) (kiteVerts 2 - kiteVerts 3) =
        2 * Real.pi / 5 ∧
      InnerProductGeometry.angle (kiteVerts 1 - kiteVerts 2) (kiteVerts 3 - kiteVerts 2) =
        4 * Real.pi / 5 := by
  obtain ⟨hl1, hl3, hs1, hs3⟩ := penroseKite_edge_lengths
  have hsq := Real.goldenRatio_sq
  have hne := Real.goldenRatio_ne_zero
  have hs := sq_sqrt_two_add_phi
  have hpi := Real.pi_pos
  have h25_lo : (0 : ℝ) ≤ 2 * Real.pi / 5 := by positivity
  have h25_hi : 2 * Real.pi / 5 ≤ Real.pi := by linarith
  have h45_lo : (0 : ℝ) ≤ 4 * Real.pi / 5 := by positivity
  have h45_hi : 4 * Real.pi / 5 ≤ Real.pi := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [InnerProductGeometry.angle, hl1, hl3]
    have hinner : ⟪kiteVerts 1 - kiteVerts 0, kiteVerts 3 - kiteVerts 0⟫ =
        Real.goldenRatio / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [kiteVerts_one, kiteVerts_three, kiteVerts_zero, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero,
        RCLike.inner_apply, conj_trivial]
      nlinarith
    rw [hinner, show Real.goldenRatio / 2 / (Real.goldenRatio * Real.goldenRatio) =
        1 / (2 * Real.goldenRatio) by field_simp [hne],
      ← cos_two_pi_div_five, Real.arccos_cos h25_lo h25_hi]
  · rw [InnerProductGeometry.angle, norm_sub_rev (kiteVerts 0), hl1, hs1]
    have hinner : ⟪kiteVerts 0 - kiteVerts 1, kiteVerts 2 - kiteVerts 1⟫ = 1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [kiteVerts_zero, kiteVerts_one, kiteVerts_two, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub,
        RCLike.inner_apply, conj_trivial]
      nlinarith
    rw [hinner, mul_one, div_div, ← cos_two_pi_div_five, Real.arccos_cos h25_lo h25_hi]
  · rw [InnerProductGeometry.angle, norm_sub_rev (kiteVerts 0), hl3, hs3]
    have hinner : ⟪kiteVerts 0 - kiteVerts 3, kiteVerts 2 - kiteVerts 3⟫ = 1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [kiteVerts_zero, kiteVerts_three, kiteVerts_two, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub,
        RCLike.inner_apply, conj_trivial]
      nlinarith
    rw [hinner, mul_one, div_div, ← cos_two_pi_div_five, Real.arccos_cos h25_lo h25_hi]
  · rw [InnerProductGeometry.angle, norm_sub_rev (kiteVerts 1), norm_sub_rev (kiteVerts 3),
      hs1, hs3, mul_one, div_one]
    have hinner : ⟪kiteVerts 1 - kiteVerts 2, kiteVerts 3 - kiteVerts 2⟫ =
        -Real.goldenRatio / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [kiteVerts_one, kiteVerts_two, kiteVerts_three, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        RCLike.inner_apply, conj_trivial]
      nlinarith
    rw [hinner, ← cos_four_pi_div_five, Real.arccos_cos h45_lo h45_hi]

private lemma inner_kiteVert_kiteRay_values :
    (⟪kiteVerts 0, kiteRays 0⟫ = 0 ∧ ⟪kiteVerts 0, kiteRays 1⟫ = 0 ∧
      ⟪kiteVerts 0, kiteRays 2⟫ = 0 ∧ ⟪kiteVerts 0, kiteRays 3⟫ = 0) ∧
    (⟪kiteVerts 1, kiteRays 0⟫ = kiteBounds 0 ∧
      ⟪kiteVerts 1, kiteRays 1⟫ = Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2 ∧
      ⟪kiteVerts 1, kiteRays 2⟫ = 0 ∧
      ⟪kiteVerts 1, kiteRays 3⟫ = -Real.sqrt (2 + Real.goldenRatio) / 2) ∧
    (⟪kiteVerts 2, kiteRays 0⟫ = kiteBounds 0 ∧
      ⟪kiteVerts 2, kiteRays 1⟫ = Real.sqrt (2 + Real.goldenRatio) / 2 ∧
      ⟪kiteVerts 2, kiteRays 2⟫ = Real.sqrt (2 + Real.goldenRatio) / 2 ∧
      ⟪kiteVerts 2, kiteRays 3⟫ = kiteBounds 3) ∧
    (⟪kiteVerts 3, kiteRays 0⟫ = -Real.sqrt (2 + Real.goldenRatio) / 2 ∧
      ⟪kiteVerts 3, kiteRays 1⟫ = 0 ∧
      ⟪kiteVerts 3, kiteRays 2⟫ = Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) / 2 ∧
      ⟪kiteVerts 3, kiteRays 3⟫ = kiteBounds 3) := by
  have hne := Real.goldenRatio_ne_zero
  have h5c : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, sq_sqrt_five]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  · simp only [kiteVerts_zero, kiteVerts_one, kiteVerts_two, kiteVerts_three,
      kiteRays_zero_coords, kiteRays_one_coords, kiteRays_two_coords, kiteRays_three_coords,
      kiteBounds_zero, kiteBounds_three, inner_toLp_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hne]
    nlinarith [sq_sqrt_five, h5c]

private lemma mem_convexHull_of_bary3 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {v₀ v₁ v₂ x : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ∈ convexHull ℝ S)
    (hv₁ : v₁ ∈ convexHull ℝ S) (hv₂ : v₂ ∈ convexHull ℝ S)
    (c₀ c₁ c₂ : ℝ) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : c₀ + c₁ + c₂ = 1) (hx : x = c₀ • v₀ + c₁ • v₁ + c₂ • v₂) :
    x ∈ convexHull ℝ S := by
  by_cases h12 : c₁ + c₂ = 0
  · rw [hx, show c₁ = 0 by linarith, show c₂ = 0 by linarith, show c₀ = 1 by linarith,
      one_smul, zero_smul, zero_smul, add_zero, add_zero]
    exact hv₀
  · have h12_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    have hp : (c₁ / (c₁ + c₂)) • v₁ + (c₂ / (c₁ + c₂)) • v₂ ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S).segment_subset hv₁ hv₂
        ⟨c₁ / (c₁ + c₂), c₂ / (c₁ + c₂), div_nonneg hc₁ h12_pos.le,
          div_nonneg hc₂ h12_pos.le, by field_simp [h12], rfl⟩
    refine (convex_convexHull ℝ S).segment_subset hv₀ hp
      ⟨c₀, c₁ + c₂, hc₀, h12_pos.le, by linarith, ?_⟩
    rw [hx, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]

/-- H/V-representation equivalence: `penroseKite = convexHull ℝ (Set.range kiteVerts)`. -/
theorem penroseKite_eq_convexHull : penroseKite = convexHull ℝ (Set.range kiteVerts) := by
  have hphi := Real.goldenRatio_pos
  have hne := Real.goldenRatio_ne_zero
  have hs := sqrt_two_add_phi_pos
  have hs_ne := hs.ne'
  have hbary_sum : ∀ (φ s a b : ℝ), φ ≠ 0 → s ≠ 0 → φ ^ 2 = φ + 1 →
      (φ * s - a / φ - s * b) / (φ * s) + 2 * a / s + (s * b - φ ^ 2 * a) / (φ * s) = 1 := by
    intro φ s a b hφ hs' hφ2
    field_simp [hφ, hs']
    linear_combination -a * (φ - 1) * hφ2
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨h0, h1, h2, h3⟩ := mem_penroseKite_iff.mp hx
    have hv : ∀ i : Fin 4, kiteVerts i ∈ convexHull ℝ (Set.range kiteVerts) :=
      fun i ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
    rcases le_total 0 (x 0) with hx0 | hx0
    · refine mem_convexHull_of_bary3 (hv 0) (hv 1) (hv 2)
        ((Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) -
            x 0 / Real.goldenRatio - Real.sqrt (2 + Real.goldenRatio) * x 1) /
          (Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio)))
        (2 * x 0 / Real.sqrt (2 + Real.goldenRatio))
        ((Real.sqrt (2 + Real.goldenRatio) * x 1 - Real.goldenRatio ^ 2 * x 0) /
          (Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio)))
        (div_nonneg (by linarith) (by positivity))
        (div_nonneg (by linarith) hs.le)
        (div_nonneg (by linarith) (by positivity))
        (hbary_sum _ _ (x 0) (x 1) hne hs_ne Real.goldenRatio_sq) ?_
      apply toLp_two_ext
      · simp only [kiteVerts_zero, kiteVerts_one, kiteVerts_two, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero, zero_add, add_zero]
        field_simp [hs_ne]
      · simp only [kiteVerts_zero, kiteVerts_one, kiteVerts_two, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_zero, zero_add]
        field_simp [hne, hs_ne]; ring
    · refine mem_convexHull_of_bary3 (hv 0) (hv 3) (hv 2)
        ((Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio) +
            x 0 / Real.goldenRatio - Real.sqrt (2 + Real.goldenRatio) * x 1) /
          (Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio)))
        (-2 * x 0 / Real.sqrt (2 + Real.goldenRatio))
        ((Real.sqrt (2 + Real.goldenRatio) * x 1 + Real.goldenRatio ^ 2 * x 0) /
          (Real.goldenRatio * Real.sqrt (2 + Real.goldenRatio)))
        (div_nonneg (by linarith) (by positivity))
        (div_nonneg (by linarith) hs.le)
        (div_nonneg (by linarith) (by positivity)) ?_ ?_
      · have h := hbary_sum _ _ (-x 0) (x 1) hne hs_ne Real.goldenRatio_sq
        simpa [sub_neg_eq_add, neg_div, mul_neg] using h
      · apply toLp_two_ext
        · simp only [kiteVerts_zero, kiteVerts_three, kiteVerts_two, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero, zero_add, add_zero]
          field_simp [hs_ne]
        · simp only [kiteVerts_zero, kiteVerts_three, kiteVerts_two, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            mul_zero, zero_add]
          field_simp [hne, hs_ne]; ring
  · obtain ⟨⟨v00, v01, v02, v03⟩, ⟨v10, v11, v12, v13⟩,
      ⟨v20, v21, v22, v23⟩, ⟨v30, v31, v32, v33⟩⟩ := inner_kiteVert_kiteRay_values
    have hphi1 := phi_gt_one
    refine convexHull_min (Set.range_subset_iff.mpr (forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩)) ?_
    · rw [penroseKite_def, Set.mem_ofPred_eq, forall_fin_four, v00, v01, v02, v03,
        kiteBounds_zero, kiteBounds_one, kiteBounds_two, kiteBounds_three]
      exact ⟨by nlinarith, le_rfl, le_rfl, by nlinarith⟩
    · rw [penroseKite_def, Set.mem_ofPred_eq, forall_fin_four, v10, v11, v12, v13,
        kiteBounds_one, kiteBounds_two, kiteBounds_three]
      exact ⟨le_rfl, by positivity, le_rfl, by nlinarith⟩
    · rw [penroseKite_def, Set.mem_ofPred_eq, forall_fin_four, v20, v21, v22, v23,
        kiteBounds_one, kiteBounds_two]
      exact ⟨le_rfl, by positivity, by positivity, le_rfl⟩
    · rw [penroseKite_def, Set.mem_ofPred_eq, forall_fin_four, v30, v31, v32, v33,
        kiteBounds_zero, kiteBounds_one, kiteBounds_two]
      exact ⟨by nlinarith, le_rfl, by positivity, le_rfl⟩
    · intro x hx y hy c d hc hd hcd
      rw [penroseKite_def, Set.mem_ofPred_eq] at hx hy ⊢
      intro j
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (hx j) hc
      have h2 := mul_le_mul_of_nonneg_left (hy j) hd
      have h3 : c * kiteBounds j + d * kiteBounds j = kiteBounds j := by
        linear_combination kiteBounds j * hcd
      linarith

/-- `(0, 1)` is a strict interior point of `penroseKite`. -/
theorem penroseKite_strict_interior :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 4, kiteBounds j < ⟪x₀, kiteRays j⟫ := by
  have hphi := Real.goldenRatio_pos
  have hphi1 := phi_gt_one
  have hs := sqrt_two_add_phi_pos
  refine ⟨WithLp.toLp 2 ![0, 1], forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [kiteBounds_zero, kiteRays_zero_coords, inner_toLp_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]; nlinarith
  · simp only [kiteBounds_one, kiteRays_one_coords, inner_toLp_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]; positivity
  · simp only [kiteBounds_two, kiteRays_two_coords, inner_toLp_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]; positivity
  · simp only [kiteBounds_three, kiteRays_three_coords, inner_toLp_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add]; nlinarith

/-- Each of the four facet inequalities of `Δ` is uniquely tight at its edge midpoint. -/
theorem penroseKite_tight_midpoints :
    ∀ j : Fin 4, ∃ p ∈ penroseKite,
      ⟪p, kiteRays j⟫ = kiteBounds j ∧ ∀ k ≠ j, kiteBounds k < ⟪p, kiteRays k⟫ := by
  obtain ⟨⟨v00, v01, v02, v03⟩, ⟨v10, v11, v12, v13⟩, ⟨v20, v21, v22, v23⟩, ⟨v30, v31, v32, v33⟩⟩ :=
    inner_kiteVert_kiteRay_values
  have hphi := Real.goldenRatio_pos
  have hphi1 := phi_gt_one
  have hs := sqrt_two_add_phi_pos
  have hmid : ∀ a b : Fin 4, ((1 / 2 : ℝ) • (kiteVerts a + kiteVerts b)) ∈ penroseKite :=
    fun a b ↦ by
      rw [penroseKite_eq_convexHull, smul_add]
      exact (convex_convexHull ℝ (Set.range kiteVerts))
        (subset_convexHull ℝ _ (Set.mem_range_self a))
        (subset_convexHull ℝ _ (Set.mem_range_self b)) (by norm_num) (by norm_num) (by norm_num)
  refine forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(1 / 2 : ℝ) • (kiteVerts 1 + kiteVerts 2), hmid 1 2,
      by rw [real_inner_smul_left, inner_add_left, v10, v20]; ring,
      forall_fin_four.mpr ⟨fun h ↦ (h rfl).elim,
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v11, v21, kiteBounds_one]; nlinarith,
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v12, v22, kiteBounds_two]; linarith,
        fun _ ↦ by
          rw [real_inner_smul_left, inner_add_left, v13, v23, kiteBounds_three]; nlinarith⟩⟩
  · refine ⟨(1 / 2 : ℝ) • (kiteVerts 0 + kiteVerts 3), hmid 0 3,
      by rw [real_inner_smul_left, inner_add_left, v01, v31, kiteBounds_one]; ring,
      forall_fin_four.mpr ⟨
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v00, v30, kiteBounds_zero]; nlinarith,
        fun h ↦ (h rfl).elim,
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v02, v32, kiteBounds_two]; nlinarith,
        fun _ ↦ by
          rw [real_inner_smul_left, inner_add_left, v03, v33, kiteBounds_three]; nlinarith⟩⟩
  · refine ⟨(1 / 2 : ℝ) • (kiteVerts 0 + kiteVerts 1), hmid 0 1,
      by rw [real_inner_smul_left, inner_add_left, v02, v12, kiteBounds_two]; ring,
      forall_fin_four.mpr ⟨
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v00, v10, kiteBounds_zero]; nlinarith,
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v01, v11, kiteBounds_one]; nlinarith,
        fun h ↦ (h rfl).elim,
        fun _ ↦ by
          rw [real_inner_smul_left, inner_add_left, v03, v13, kiteBounds_three]; nlinarith⟩⟩
  · refine ⟨(1 / 2 : ℝ) • (kiteVerts 2 + kiteVerts 3), hmid 2 3,
      by rw [real_inner_smul_left, inner_add_left, v23, v33]; ring,
      forall_fin_four.mpr ⟨
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v20, v30, kiteBounds_zero]; nlinarith,
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v21, v31, kiteBounds_one]; linarith,
        fun _ ↦ by rw [real_inner_smul_left, inner_add_left, v22, v32, kiteBounds_two]; nlinarith,
        fun h ↦ (h rfl).elim⟩⟩

private lemma filter_tight_kiteVert (i : Fin 4) :
    Finset.univ.filter (fun j : Fin 4 ↦ ⟪kiteVerts i, kiteRays j⟫ = kiteBounds j) =
      match i with
      | ⟨0, _⟩ => ({1, 2} : Finset (Fin 4))
      | ⟨1, _⟩ => ({0, 2} : Finset (Fin 4))
      | ⟨2, _⟩ => ({0, 3} : Finset (Fin 4))
      | ⟨3, _⟩ => ({1, 3} : Finset (Fin 4)) := by
  obtain ⟨⟨v00, v01, v02, v03⟩, ⟨v10, v11, v12, v13⟩, ⟨v20, v21, v22, v23⟩, ⟨v30, v31, v32, v33⟩⟩ :=
    inner_kiteVert_kiteRay_values
  have hphi := Real.goldenRatio_pos
  have hphi1 := phi_gt_one
  have hs := sqrt_two_add_phi_pos
  fin_cases i <;>
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [v00, v01, v02, v03, v10, v11, v12, v13, v20, v21, v22, v23,
        v30, v31, v32, v33, kiteBounds_zero, kiteBounds_one, kiteBounds_two, kiteBounds_three,
        Fin.isValue, Fin.reduceEq, or_self, or_true, true_or, iff_false] <;>
      nlinarith

private lemma linearIndependent_pair_Y1_Y4 {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂)
    {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : kiteRays j₁ = a₁ • fifthRootVec 1 + b₁ • fifthRootVec 4)
    (h2 : kiteRays j₂ = a₂ • fifthRootVec 1 + b₂ • fifthRootVec 4)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    LinearIndependent ℝ (fun j : ({j₁, j₂} : Finset (Fin 4)) ↦ kiteRays j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset ({j₁, j₂} : Finset (Fin 4))) =
      {⟨j₁, Finset.mem_insert_self _ _⟩,
       ⟨j₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact (Finset.mem_insert.mp hx).imp id Finset.mem_singleton.mp
  rw [huniv, Finset.sum_pair (fun h ↦ hne (congrArg Subtype.val h)), h1, h2] at hg
  set c₁ : ℝ := g ⟨j₁, Finset.mem_insert_self _ _⟩
  set c₂ : ℝ := g ⟨j₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hcomb :
      (c₁ * a₁ + c₂ * a₂) • fifthRootVec 1 + (c₁ * b₁ + c₂ * b₂) • fifthRootVec 4 =
      (0 : ℝ) • fifthRootVec 1 + (0 : ℝ) • fifthRootVec 4 := by
    simp only [zero_smul, add_zero, add_smul]
    rw [← hg, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    abel
  obtain ⟨eq1, eq2⟩ := Y1_Y4_eq_imp hcomb
  have hc1 : c₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination b₂ * eq1 - a₂ * eq2)).resolve_right hdet
  have hc2 : c₂ = 0 :=
    (mul_eq_zero.mp (by linear_combination a₁ * eq2 - b₁ * eq1)).resolve_right hdet
  rintro ⟨j, hj⟩
  rcases Finset.mem_insert.mp hj with rfl | hj2
  · exact hc1
  · rcases Finset.mem_singleton.mp hj2 with rfl
    exact hc2

/-- Every vertex of `penroseKite` has exactly 2 tight facet inequalities, and their inward normals
are linearly independent over `ℝ`. -/
theorem penroseKite_vertex_linearIndependent :
    ∀ i : Fin 4,
      let I := Finset.univ.filter (fun j : Fin 4 ↦ ⟪kiteVerts i, kiteRays j⟫ = kiteBounds j)
      I.card = 2 ∧ LinearIndependent ℝ (fun j : I ↦ kiteRays j.1) := by
  have hsq := Real.goldenRatio_sq
  have hphi := Real.goldenRatio_pos
  have hX0 : kiteRays 0 = (-1 : ℝ) • fifthRootVec 1 + (0 : ℝ) • fifthRootVec 4 := by
    simp [kiteRays_zero]
  have hX1 : kiteRays 1 = Real.goldenRatio • fifthRootVec 1 + (1 : ℝ) • fifthRootVec 4 := by
    rw [kiteRays_one_eq, one_smul]
  have hX2 : kiteRays 2 = (-1 : ℝ) • fifthRootVec 1 + (-Real.goldenRatio) • fifthRootVec 4 := by
    rw [kiteRays_two_eq, sub_eq_add_neg, neg_one_smul, neg_smul]
  have hX3 : kiteRays 3 = (0 : ℝ) • fifthRootVec 1 + (1 : ℝ) • fifthRootVec 4 := by
    simp [kiteRays_three]
  refine forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rw [filter_tight_kiteVert 0]
    exact ⟨by decide, linearIndependent_pair_Y1_Y4 (by decide) hX1 hX2 (by nlinarith)⟩
  · dsimp only; rw [filter_tight_kiteVert 1]
    exact ⟨by decide, linearIndependent_pair_Y1_Y4 (by decide) hX0 hX2 (by nlinarith)⟩
  · dsimp only; rw [filter_tight_kiteVert 2]
    exact ⟨by decide, linearIndependent_pair_Y1_Y4 (by decide) hX0 hX3 (by norm_num)⟩
  · dsimp only; rw [filter_tight_kiteVert 3]
    exact ⟨by decide, linearIndependent_pair_Y1_Y4 (by decide) hX1 hX3 (by nlinarith)⟩

/-- **Nonrationality of the Penrose kite**: the inward normal fan of `Δ` is not rational, since the
cross-ratio of `X_2 = -φ X_1 + X_4` and `X_3 = X_1 - φ X_4` in the basis `{X_1, X_4}` equals
`φ² = φ + 1`, which is irrational. -/
theorem not_isRationalPolytope_penroseKite :
    ¬ IsRationalPolytope
        (isPolytope_of_eq_convexHull_range penroseKite_eq_convexHull)
        (interior_nonempty_of_strict_ineq penroseKite_def penroseKite_strict_interior) := by
  rw [isRationalPolytope_iff]
  have hSimp := inwardNormalFan_isSimplicial_of_hrep penroseKite_eq_convexHull
    penroseKite_def penroseKite_strict_interior penroseKite_tight_midpoints
    penroseKite_vertex_linearIndependent
  have hRay := inwardNormalFan_hasRayGenerators_of_hrep penroseKite_eq_convexHull
    penroseKite_def penroseKite_strict_interior penroseKite_tight_midpoints
    penroseKite_vertex_linearIndependent
  have hb : LinearIndependent ℝ (fun i : Fin 2 ↦ kiteRays ((![0, 3] : Fin 2 → Fin 4) i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      kiteRays_zero, kiteRays_three, smul_neg] at hg
    obtain ⟨h0, h1⟩ := Y1_Y4_eq_imp (a₁ := -g 0) (b₁ := g 1) (a₂ := 0) (b₂ := 0)
      (by simp only [zero_smul, add_zero, neg_smul]; exact hg)
    intro i
    fin_cases i
    · change g 0 = 0; linarith
    · exact h1
  refine not_isRationalFan_of_irrational_crossRatio hSimp hRay (![0, 3] : Fin 2 → Fin 4) hb
    (by simp) 1 2 0 1 ![-Real.goldenRatio, 1] ![1, -Real.goldenRatio] ?_ ?_ one_ne_zero
    one_ne_zero ?_
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      kiteRays_zero, kiteRays_three, one_smul, neg_smul, smul_neg, neg_neg]
    exact kiteRays_one_eq
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      kiteRays_zero, kiteRays_three, one_smul, neg_smul]
    rw [kiteRays_two_eq, sub_eq_add_neg]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one,
      ← sq, neg_sq, Real.goldenRatio_sq]
    simpa using Real.goldenRatio_irrational.add_ratCast 1

/-- The Penrose kite `Δ` is quasirational with respect to the pentagonal quasilattice `Q_5`. -/
theorem isQuasirationalPolytope_penroseKite :
    IsQuasirationalPolytope
      (isPolytope_of_eq_convexHull_range penroseKite_eq_convexHull)
      (interior_nonempty_of_strict_ineq penroseKite_def penroseKite_strict_interior)
      pentagonalQuasilattice :=
  fundamentalTripleOfHRep_isQuasirationalPolytope penroseKite_eq_convexHull penroseKite_def
    penroseKite_strict_interior penroseKite_tight_midpoints penroseKite_vertex_linearIndependent
    pentagonalQuasilattice isQuasilattice_pentagonalQuasilattice kiteRays_mem_pentagonalQuasilattice

/-! ### 3. Fundamental Triple, `U_Σ`, and `N_ℂ` -/

/-- The fundamental triple `(Σ_Δ, Q_5, {X_1, X_2, X_3, X_4})` of the Penrose kite. -/
noncomputable def kiteTriple : FundamentalTriple 2 4 :=
  fundamentalTripleOfHRep
    penroseKite_eq_convexHull
    penroseKite_def
    penroseKite_strict_interior
    penroseKite_tight_midpoints
    penroseKite_vertex_linearIndependent
    pentagonalQuasilattice
    isQuasilattice_pentagonalQuasilattice
    kiteRays_mem_pentagonalQuasilattice

@[simp]
theorem kiteTriple_fan :
    kiteTriple.fan =
      inwardNormalFan
        (isPolytope_of_eq_convexHull_range penroseKite_eq_convexHull)
        (interior_nonempty_of_strict_ineq penroseKite_def penroseKite_strict_interior) :=
  fundamentalTripleOfHRep_fan _ _ _ _ _ _ _ _

@[simp]
theorem kiteTriple_quasilattice : kiteTriple.quasilattice = pentagonalQuasilattice :=
  fundamentalTripleOfHRep_quasilattice _ _ _ _ _ _ _ _

@[simp]
theorem kiteTriple_rays : kiteTriple.rays = kiteRays :=
  fundamentalTripleOfHRep_rays _ _ _ _ _ _ _ _

/-- The Penrose kite toric quasifold `X_Δ`. -/
abbrev PenroseKiteQuasifold : Type :=
  ToricQuasifold kiteTriple

private lemma kiteVert_subset_penroseKite (i : Fin 4) : {kiteVerts i} ⊆ penroseKite :=
  Set.singleton_subset_iff.mpr
    (penroseKite_eq_convexHull ▸ subset_convexHull ℝ _ ⟨i, rfl⟩)

/-- Maximal cone `σ₂₃` at `V_{23} = (0, 0)` with active ray indices `{1, 2}` (1-based `{2, 3}`). -/
noncomputable def kiteCone23 : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone penroseKite {kiteVerts 0} (kiteVert_subset_penroseKite 0)

/-- Maximal cone `σ₁₃` at `V_{13}` with active ray indices `{0, 2}` (1-based `{1, 3}`). -/
noncomputable def kiteCone13 : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone penroseKite {kiteVerts 1} (kiteVert_subset_penroseKite 1)

/-- Maximal cone `σ₁₄` at `V_{14} = (0, φ)` with active ray indices `{0, 3}` (1-based `{1, 4}`). -/
noncomputable def kiteCone14 : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone penroseKite {kiteVerts 2} (kiteVert_subset_penroseKite 2)

/-- Maximal cone `σ₂₄` at `V_{24}` with active ray indices `{1, 3}` (1-based `{2, 4}`). -/
noncomputable def kiteCone24 : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
  inwardNormalPointedCone penroseKite {kiteVerts 3} (kiteVert_subset_penroseKite 3)

theorem kiteCone23_mem_maximalCones : kiteCone23 ∈ maximalCones kiteTriple.fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff _ _ _ _ _ _ _ _).mpr ⟨0, rfl⟩

theorem kiteCone13_mem_maximalCones : kiteCone13 ∈ maximalCones kiteTriple.fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff _ _ _ _ _ _ _ _).mpr ⟨1, rfl⟩

theorem kiteCone14_mem_maximalCones : kiteCone14 ∈ maximalCones kiteTriple.fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff _ _ _ _ _ _ _ _).mpr ⟨2, rfl⟩

theorem kiteCone24_mem_maximalCones : kiteCone24 ∈ maximalCones kiteTriple.fan :=
  (fundamentalTripleOfHRep_mem_maximalCones_iff _ _ _ _ _ _ _ _).mpr ⟨3, rfl⟩

/-- The inward normal fan of the Penrose kite has exactly the four maximal cones
`σ₂₃, σ₁₃, σ₁₄, σ₂₄`. -/
theorem kite_maximalCones_eq :
    maximalCones kiteTriple.fan = {kiteCone23, kiteCone13, kiteCone14, kiteCone24} := by
  ext σ
  rw [kiteTriple, fundamentalTripleOfHRep_mem_maximalCones_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

@[simp]
theorem kiteCone23_indexSet : kiteTriple.indexSet kiteCone23 = {1, 2} := by
  rw [kiteTriple, kiteCone23, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_kiteVert 0

@[simp]
theorem kiteCone13_indexSet : kiteTriple.indexSet kiteCone13 = {0, 2} := by
  rw [kiteTriple, kiteCone13, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_kiteVert 1

@[simp]
theorem kiteCone14_indexSet : kiteTriple.indexSet kiteCone14 = {0, 3} := by
  rw [kiteTriple, kiteCone14, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_kiteVert 2

@[simp]
theorem kiteCone24_indexSet : kiteTriple.indexSet kiteCone24 = {1, 3} := by
  rw [kiteTriple, kiteCone24, fundamentalTripleOfHRep_indexSet_vertex]
  exact filter_tight_kiteVert 3

private lemma mem_openConeSet_kite23_iff {z : Fin 4 → ℂ} :
    z ∈ kiteTriple.openConeSet kiteCone23 ↔ z 0 * z 3 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, kiteCone23_indexSet, forall_fin_four, mul_ne_zero_iff]
  simp

private lemma mem_openConeSet_kite13_iff {z : Fin 4 → ℂ} :
    z ∈ kiteTriple.openConeSet kiteCone13 ↔ z 1 * z 3 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, kiteCone13_indexSet, forall_fin_four, mul_ne_zero_iff]
  simp

private lemma mem_openConeSet_kite14_iff {z : Fin 4 → ℂ} :
    z ∈ kiteTriple.openConeSet kiteCone14 ↔ z 1 * z 2 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, kiteCone14_indexSet, forall_fin_four, mul_ne_zero_iff]
  simp

private lemma mem_openConeSet_kite24_iff {z : Fin 4 → ℂ} :
    z ∈ kiteTriple.openConeSet kiteCone24 ↔ z 0 * z 2 ≠ 0 := by
  rw [FundamentalTriple.mem_openConeSet_iff, kiteCone24_indexSet, forall_fin_four, mul_ne_zero_iff]
  simp

/-- Explicit product description `U_Σ = (ℂ² \ {0}) × (ℂ² \ {0})` for the Penrose kite. -/
theorem openFanSet_kiteTriple {z : Fin 4 → ℂ} :
    z ∈ kiteTriple.openFanSet ↔ (z 0 ≠ 0 ∨ z 1 ≠ 0) ∧ (z 2 ≠ 0 ∨ z 3 ≠ 0) := by
  rw [FundamentalTriple.mem_openFanSet_iff, kite_maximalCones_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    mem_openConeSet_kite23_iff, mem_openConeSet_kite13_iff,
    mem_openConeSet_kite14_iff, mem_openConeSet_kite24_iff, mul_ne_zero_iff]
  tauto

/-- Explicit complex kernel
`N_ℂ = {(e^{2πi(φ v - w)}, e^{2πi v}, e^{2πi w}, e^{2πi(φ w - v)}) | v, w ∈ ℂ}`
for the Penrose kite. -/
theorem mem_complexKernel_kiteTriple_iff {u : (Fin 4 → ℂ)ˣ} :
    u ∈ kiteTriple.complexKernel ↔
      ∃ v w : ℂ, u = torusExp ![(Real.goldenRatio : ℂ) * v - w, v, w,
        (Real.goldenRatio : ℂ) * w - v] := by
  have hker : kiteTriple.complexKernel = kiteTriple.expComplexLieAlg :=
    kiteTriple.complexKernel_eq_expComplexLieAlg_of_span_rays (by
      rw [kiteTriple_quasilattice, kiteTriple_rays]; exact pentagonalQuasilattice_eq_span_kiteRays)
  rw [hker, FundamentalTriple.mem_expComplexLieAlg_iff]
  have hlin : ∀ z : Fin 4 → ℂ,
      kiteTriple.rayLinearMapComplex z =
        ((-z 0 + (Real.goldenRatio : ℂ) * z 1 - z 2) • ofRealVec (fifthRootVec 1) +
          (z 1 - (Real.goldenRatio : ℂ) * z 2 + z 3) • ofRealVec (fifthRootVec 4)) := fun z ↦ by
    ext i
    simp only [FundamentalTriple.rayLinearMapComplex_apply, Fin.sum_univ_four, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply, kiteTriple_rays,
      kiteRays_zero, kiteRays_one_eq, kiteRays_two_eq, kiteRays_three,
      PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff, hlin] at hz
    set A : ℂ := -z 0 + (Real.goldenRatio : ℂ) * z 1 - z 2
    set B : ℂ := z 1 - (Real.goldenRatio : ℂ) * z 2 + z 3
    have h0 := congrFun hz 0
    have h1 := congrFun hz 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ofRealVec_apply,
      fifthRootVec_one, fifthRootVec_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    have hAB_add : A + B = 0 := by
      have hc0 : ((1 / (2 * Real.goldenRatio) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero
          (mul_ne_zero two_ne_zero Real.goldenRatio_ne_zero))
      exact (mul_eq_zero.mp (show (A + B) * ((1 / (2 * Real.goldenRatio) : ℝ) : ℂ) = 0 by
        linear_combination h0)).resolve_right hc0
    have hAB_sub : A - B = 0 := by
      have hc1 : ((Real.sqrt (2 + Real.goldenRatio) / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_ne_zero sqrt_two_add_phi_pos.ne' two_ne_zero)
      have hneg : ((-Real.sqrt (2 + Real.goldenRatio) / 2 : ℝ) : ℂ) =
          -((Real.sqrt (2 + Real.goldenRatio) / 2 : ℝ) : ℂ) := by
        rw [neg_div, Complex.ofReal_neg]
      rw [hneg] at h1
      exact (mul_eq_zero.mp (show (A - B) * ((Real.sqrt (2 + Real.goldenRatio) / 2 : ℝ) : ℂ) = 0 by
        linear_combination h1)).resolve_right hc1
    have hA : A = 0 := by linear_combination (hAB_add + hAB_sub) / 2
    have hB : B = 0 := by linear_combination (hAB_add - hAB_sub) / 2
    refine ⟨z 1, z 2, congrArg torusExp (funext (forall_fin_four.mpr ⟨?_, rfl, rfl, ?_⟩))⟩
    · simp only [Matrix.cons_val_zero]; linear_combination -hA
    · simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]; linear_combination hB
  · rintro ⟨v, w, rfl⟩
    refine ⟨![(Real.goldenRatio : ℂ) * v - w, v, w, (Real.goldenRatio : ℂ) * w - v], ?_, rfl⟩
    rw [FundamentalTriple.mem_complexLieAlg_iff, hlin]
    have h1 : -((Real.goldenRatio : ℂ) * v - w) + (Real.goldenRatio : ℂ) * v - w = 0 := by ring
    have h2 : v - (Real.goldenRatio : ℂ) * w + ((Real.goldenRatio : ℂ) * w - v) = 0 := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, h1, h2, zero_smul, add_zero]

/-! ### 4. Explicit Charts `V₁₄`, `V₂₄`, Local Cone Groups, and Generalized Laurent Transition -/

/-- The fixed point of `σ₁₄` is `[0 : 1 : 1 : 0]`. -/
theorem kite_fixedPoint_14 :
    kiteTriple.fixedPoint kiteCone14_mem_maximalCones =
      kiteTriple.toricMk
        ⟨![0, 1, 1, 0], openFanSet_kiteTriple.mpr ⟨Or.inr one_ne_zero, Or.inl one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1; ext j
  rw [FundamentalTriple.coneOrbitRep_coe_apply, kiteCone14_indexSet]
  fin_cases j <;> simp

/-- The fixed point of `σ₂₄` is `[1 : 0 : 1 : 0]`. -/
theorem kite_fixedPoint_24 :
    kiteTriple.fixedPoint kiteCone24_mem_maximalCones =
      kiteTriple.toricMk
        ⟨![1, 0, 1, 0], openFanSet_kiteTriple.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.fixedPoint_def]
  congr 1; ext j
  rw [FundamentalTriple.coneOrbitRep_coe_apply, kiteCone24_indexSet]
  fin_cases j <;> simp

/-- Ordered index equivalence `Fin 2 ≃ I_{σ₁₄}` sending `0 ↦ 0` (`X_1`) and `1 ↦ 3` (`X_4`). -/
noncomputable def kiteEquiv14 : Fin 2 ≃ kiteTriple.indexSet kiteCone14 where
  toFun := ![⟨0, by rw [kiteCone14_indexSet]; decide⟩,
             ⟨3, by rw [kiteCone14_indexSet]; decide⟩]
  invFun := fun i ↦ if i.1 = 0 then 0 else 1
  left_inv := fun k ↦ by fin_cases k <;> simp
  right_inv := fun ⟨j, hj⟩ ↦ by
    rw [kiteCone14_indexSet] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj3
    · simp
    · rcases Finset.mem_singleton.mp hj3 with rfl; simp

/-- Ordered index equivalence `Fin 2 ≃ I_{σ₂₄}` sending `0 ↦ 1` (`X_2`) and `1 ↦ 3` (`X_4`). -/
noncomputable def kiteEquiv24 : Fin 2 ≃ kiteTriple.indexSet kiteCone24 where
  toFun := ![⟨1, by rw [kiteCone24_indexSet]; decide⟩,
             ⟨3, by rw [kiteCone24_indexSet]; decide⟩]
  invFun := fun i ↦ if i.1 = 1 then 0 else 1
  left_inv := fun k ↦ by fin_cases k <;> simp
  right_inv := fun ⟨j, hj⟩ ↦ by
    rw [kiteCone24_indexSet] at hj
    rcases Finset.mem_insert.mp hj with rfl | hj3
    · simp
    · rcases Finset.mem_singleton.mp hj3 with rfl; simp

@[simp]
theorem kiteEquiv14_zero : (kiteEquiv14 0).1 = 0 := by rfl

@[simp]
theorem kiteEquiv14_one : (kiteEquiv14 1).1 = 3 := by rfl

@[simp]
theorem kiteEquiv24_zero : (kiteEquiv24 0).1 = 1 := by rfl

@[simp]
theorem kiteEquiv24_one : (kiteEquiv24 1).1 = 3 := by rfl

private lemma piRestricted_kite14 (x : Fin 2 → ℝ) :
    kiteTriple.piRestricted kiteCone14_mem_maximalCones (x ∘ kiteEquiv14.symm) =
      (-x 0) • fifthRootVec 1 + (x 1) • fifthRootVec 4 := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum :
      (∑ i : kiteTriple.indexSet kiteCone14,
        (x ∘ kiteEquiv14.symm) i • kiteTriple.rays i.1) =
      ∑ k : Fin 2, x k • kiteRays (kiteEquiv14 k).1 :=
    Fintype.sum_equiv kiteEquiv14.symm _ _ fun i ↦ by simp
  rw [hsum, Fin.sum_univ_two]; simp [smul_neg]

private lemma piRestricted_kite24 (x : Fin 2 → ℝ) :
    kiteTriple.piRestricted kiteCone24_mem_maximalCones (x ∘ kiteEquiv24.symm) =
      (Real.goldenRatio * x 0) • fifthRootVec 1 + (x 0 + x 1) • fifthRootVec 4 := by
  rw [FundamentalTriple.piRestricted_apply]
  have hsum :
      (∑ i : kiteTriple.indexSet kiteCone24,
        (x ∘ kiteEquiv24.symm) i • kiteTriple.rays i.1) =
      ∑ k : Fin 2, x k • kiteRays (kiteEquiv24 k).1 :=
    Fintype.sum_equiv kiteEquiv24.symm _ _ fun i ↦ by simp
  rw [hsum, Fin.sum_univ_two]
  simp only [kiteEquiv24_zero, kiteEquiv24_one, kiteRays_one_eq, kiteRays_three, smul_add,
    smul_smul, add_smul, mul_comm (x 0) Real.goldenRatio]
  abel

private lemma realTorusExp_eq_iff_sub_int {ι : Type*} {x y : ι → ℝ} :
    realTorusExp x = realTorusExp y ↔ ∀ j, ∃ k : ℤ, x j - y j = k := by
  have h : realTorusExp x = realTorusExp y ↔ realTorusExp (x - y) = 1 := by
    rw [sub_eq_add_neg, realTorusExp_add, realTorusExp_neg, mul_inv_eq_one]
  rw [h, realTorusExp_eq_one_iff]; rfl

/-- Explicit local cone group `Γ₁₄ = {(e^{2πi φ h}, e^{2πi φ k}) | h, k ∈ ℤ}`. -/
theorem mem_localConeGroup_sigma14_iff {u : (Fin 2 → ℂ)ˣ} :
    u ∈ kiteTriple.reindexLocalConeGroup kiteCone14_mem_maximalCones kiteEquiv14 ↔
      ∃ h k : ℤ, u = realTorusExp ![Real.goldenRatio * (h : ℝ), Real.goldenRatio * (k : ℝ)] := by
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [piRestricted_kite14, kiteTriple_quasilattice, mem_pentagonalQuasilattice_iff] at hxq
    obtain ⟨a, b, c, d, hcomb⟩ := hxq
    obtain ⟨h0, h1⟩ := Y1_Y4_eq_imp hcomb
    refine ⟨-b, d, realTorusExp_eq_iff_sub_int.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · exact ⟨-a, by simp only [Matrix.cons_val_zero, Int.cast_neg]; linarith⟩
    · exact ⟨c, by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith⟩
  · rintro ⟨h, k, rfl⟩
    refine ⟨![Real.goldenRatio * (h : ℝ), Real.goldenRatio * (k : ℝ)], ?_, rfl⟩
    rw [piRestricted_kite14, kiteTriple_quasilattice, mem_pentagonalQuasilattice_iff]
    refine ⟨0, -h, 0, k, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_zero, Int.cast_neg, zero_add]
    congr 2 <;> ring

/-- Explicit local cone group `Γ₂₄ = {(e^{2πi(φ h + φ k)}, e^{-2πi φ h}) | h, k ∈ ℤ}`. -/
theorem mem_localConeGroup_sigma24_iff {u : (Fin 2 → ℂ)ˣ} :
    u ∈ kiteTriple.reindexLocalConeGroup kiteCone24_mem_maximalCones kiteEquiv24 ↔
      ∃ h k : ℤ,
        u = realTorusExp ![Real.goldenRatio * (h : ℝ) + Real.goldenRatio * (k : ℝ),
          -(Real.goldenRatio * (h : ℝ))] := by
  have hsq := Real.goldenRatio_sq
  have hne := Real.goldenRatio_ne_zero
  rw [FundamentalTriple.mem_reindexLocalConeGroup_iff]
  constructor
  · rintro ⟨x, hxq, rfl⟩
    rw [piRestricted_kite24, kiteTriple_quasilattice, mem_pentagonalQuasilattice_iff] at hxq
    obtain ⟨a, b, c, d, hcomb⟩ := hxq
    obtain ⟨h0, h1⟩ := Y1_Y4_eq_imp hcomb
    have hx0 : x 0 = ((b - a : ℤ) : ℝ) + (a : ℝ) * Real.goldenRatio := by
      refine mul_left_cancel₀ hne ?_
      rw [h0]; push_cast; linear_combination -(a : ℝ) * hsq
    refine ⟨a - d, d, realTorusExp_eq_iff_sub_int.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · exact ⟨b - a, by simp only [Matrix.cons_val_zero, Int.cast_sub] at hx0 ⊢; linarith⟩
    · exact ⟨c - b + a, by
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_add, Int.cast_sub] at hx0 ⊢
        linarith⟩
  · rintro ⟨h, k, rfl⟩
    refine ⟨![Real.goldenRatio * (h : ℝ) + Real.goldenRatio * (k : ℝ),
      -(Real.goldenRatio * (h : ℝ))], ?_, rfl⟩
    rw [piRestricted_kite24, kiteTriple_quasilattice, mem_pentagonalQuasilattice_iff]
    refine ⟨h + k, h + k, 0, k, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_add, Int.cast_zero, zero_add]
    congr 2
    · linear_combination ((h : ℝ) + (k : ℝ)) * hsq
    · ring

/-- Explicit chart domain `V₁₄ = {[z₁ : z₂ : z₃ : z₄] ∈ X_Δ | z₂ z₃ ≠ 0}`. -/
theorem kite_chartDomain14_eq :
    kiteTriple.chartDomain kiteCone14_mem_maximalCones =
      kiteTriple.toricMk '' {z : kiteTriple.openFanSet | z.1 1 * z.1 2 ≠ 0} := by
  rw [FundamentalTriple.chartDomain_def]
  congr 1; ext z; exact mem_openConeSet_kite14_iff

/-- Explicit chart map `η₁₄([z₁ : z₄]) = [z₁ : 1 : 1 : z₄]`. -/
theorem kite_chartMap14_apply (z₁ z₄ : ℂ) :
    kiteTriple.chartMap kiteCone14_mem_maximalCones kiteEquiv14 (localQuasifoldMk _ ![z₁, z₄]) =
      kiteTriple.toricMk
        ⟨![z₁, 1, 1, z₄], openFanSet_kiteTriple.mpr ⟨Or.inr one_ne_zero, Or.inl one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  refine Subtype.ext (funext (forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩))
  · simpa using kiteTriple.chartLift_coe_equiv kiteCone14_mem_maximalCones kiteEquiv14 ![z₁, z₄] 0
  · exact kiteTriple.chartLift_coe_of_notMem kiteCone14_mem_maximalCones kiteEquiv14 _
      (by rw [kiteCone14_indexSet]; decide)
  · exact kiteTriple.chartLift_coe_of_notMem kiteCone14_mem_maximalCones kiteEquiv14 _
      (by rw [kiteCone14_indexSet]; decide)
  · simpa using kiteTriple.chartLift_coe_equiv kiteCone14_mem_maximalCones kiteEquiv14 ![z₁, z₄] 1

/-- Explicit chart domain `V₂₄ = {[z₁ : z₂ : z₃ : z₄] ∈ X_Δ | z₁ z₃ ≠ 0}`. -/
theorem kite_chartDomain24_eq :
    kiteTriple.chartDomain kiteCone24_mem_maximalCones =
      kiteTriple.toricMk '' {z : kiteTriple.openFanSet | z.1 0 * z.1 2 ≠ 0} := by
  rw [FundamentalTriple.chartDomain_def]
  congr 1; ext z; exact mem_openConeSet_kite24_iff

/-- Explicit chart map `η₂₄([w₂ : w₄]) = [1 : w₂ : 1 : w₄]`. -/
theorem kite_chartMap24_apply (w₂ w₄ : ℂ) :
    kiteTriple.chartMap kiteCone24_mem_maximalCones kiteEquiv24 (localQuasifoldMk _ ![w₂, w₄]) =
      kiteTriple.toricMk
        ⟨![1, w₂, 1, w₄], openFanSet_kiteTriple.mpr ⟨Or.inl one_ne_zero, Or.inl one_ne_zero⟩⟩ := by
  rw [FundamentalTriple.chartMap_mk]
  congr 1
  refine Subtype.ext (funext (forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩))
  · exact kiteTriple.chartLift_coe_of_notMem kiteCone24_mem_maximalCones kiteEquiv24 _
      (by rw [kiteCone24_indexSet]; decide)
  · simpa using kiteTriple.chartLift_coe_equiv kiteCone24_mem_maximalCones kiteEquiv24 ![w₂, w₄] 0
  · exact kiteTriple.chartLift_coe_of_notMem kiteCone24_mem_maximalCones kiteEquiv24 _
      (by rw [kiteCone24_indexSet]; decide)
  · simpa using kiteTriple.chartLift_coe_equiv kiteCone24_mem_maximalCones kiteEquiv24 ![w₂, w₄] 1

/-- Overlap membership criterion for `[z₁ : z₄]` in `η₁₄⁻¹(V₁₄ ∩ V₂₄)`: `z₁ ≠ 0`. -/
theorem kite_mem_overlap_14_24 {z₁ z₄ : ℂ} (hz₁ : z₁ ≠ 0) :
    localQuasifoldMk
        (kiteTriple.reindexLocalConeGroup kiteCone14_mem_maximalCones kiteEquiv14)
        ![z₁, z₄] ∈
      kiteTriple.chartOverlap kiteCone14_mem_maximalCones kiteEquiv14
        kiteCone24_mem_maximalCones := by
  rw [FundamentalTriple.mem_chartOverlap_iff, Fin.forall_fin_two]
  refine ⟨fun _ ↦ hz₁, fun hl ↦ (hl ?_).elim⟩
  rw [kiteEquiv14_one, kiteCone24_indexSet]
  decide

/-- **Chart transition `η₂₄⁻¹ ∘ η₁₄` on `X_Δ`**: for `z₁ ≠ 0` and any logarithm branch `w₁` with
`e^{2πi w₁} = z₁`, the transition sends `[z₁ : z₄]` to `[z₁^{-1/φ} : z₁^{1/φ} z₄]`. -/
theorem kite_chartTransition_14_to_24 {z₁ z₄ w₁ : ℂ} (hz₁ : z₁ ≠ 0)
    (hw₁ : Complex.exp (2 * ↑Real.pi * Complex.I * w₁) = z₁) :
    (kiteTriple.chartTransition
        kiteCone14_mem_maximalCones kiteEquiv14
        kiteCone24_mem_maximalCones kiteEquiv24
        ⟨localQuasifoldMk _ ![z₁, z₄], kite_mem_overlap_14_24 hz₁⟩).1 =
      localQuasifoldMk _
        ![expRealPower (-Real.goldenRatio⁻¹) w₁, expRealPower Real.goldenRatio⁻¹ w₁ * z₄] := by
  apply kiteTriple.chartMap_injective kiteCone24_mem_maximalCones kiteEquiv24
  rw [FundamentalTriple.chartMap_chartTransition, kite_chartMap14_apply, kite_chartMap24_apply,
    FundamentalTriple.toricMk_eq_iff]
  have hphi_c : (Real.goldenRatio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.goldenRatio_ne_zero
  let v : ℂ := ((Real.goldenRatio⁻¹ : ℝ) : ℂ) * w₁
  let g : (Fin 4 → ℂ)ˣ := torusExp ![(Real.goldenRatio : ℂ) * v - 0, v, 0,
    (Real.goldenRatio : ℂ) * 0 - v]
  refine ⟨g, mem_complexKernel_kiteTriple_iff.mpr ⟨v, 0, rfl⟩,
    funext (forall_fin_four.mpr ⟨?_, ?_, ?_, ?_⟩)⟩
  · simp only [Pi.mul_apply, g, torusExp_coe_apply, Matrix.cons_val_zero, mul_one]
    have harg : (Real.goldenRatio : ℂ) * v - 0 = w₁ := by
      dsimp only [v]; rw [sub_zero, Complex.ofReal_inv]; field_simp [hphi_c]
    rw [harg, hw₁]
  · simp only [Pi.mul_apply, g, torusExp_coe_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      v, expRealPower_def, Complex.ofReal_neg, ← Complex.exp_add]
    have h0 : 2 * ↑Real.pi * Complex.I * (↑Real.goldenRatio⁻¹ * w₁) +
        2 * ↑Real.pi * Complex.I * -↑Real.goldenRatio⁻¹ * w₁ = 0 := by ring
    rw [h0, Complex.exp_zero]
  · simp [g]
  · simp only [Pi.mul_apply, g, torusExp_coe_apply, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons, v, expRealPower_def, mul_zero, zero_sub, ← mul_assoc, ← Complex.exp_add]
    have h0 : 2 * ↑Real.pi * Complex.I * -(↑Real.goldenRatio⁻¹ * w₁) +
        2 * ↑Real.pi * Complex.I * ↑Real.goldenRatio⁻¹ * w₁ = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]

/-- Principal-branch specialization of `kite_chartTransition_14_to_24` using `chosenLog z₁`. -/
theorem kite_chartTransition_14_to_24_chosenLog {z₁ z₄ : ℂ} (hz₁ : z₁ ≠ 0) :
    (kiteTriple.chartTransition
        kiteCone14_mem_maximalCones kiteEquiv14
        kiteCone24_mem_maximalCones kiteEquiv24
        ⟨localQuasifoldMk _ ![z₁, z₄], kite_mem_overlap_14_24 hz₁⟩).1 =
      localQuasifoldMk _
        ![expRealPower (-Real.goldenRatio⁻¹) (chosenLog z₁),
          expRealPower Real.goldenRatio⁻¹ (chosenLog z₁) * z₄] :=
  kite_chartTransition_14_to_24 hz₁ (exp_chosenLog hz₁)

end Papers.arxiv_2212_11104
