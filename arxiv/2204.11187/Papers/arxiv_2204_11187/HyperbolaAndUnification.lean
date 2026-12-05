module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Jennings, David Ni, Wai Yan Pong,
   Serban Raianu, "The Integral of Secant and Stereographic Projections of Conic Sections",
   arXiv:2204.11187 (v1), https://arxiv.org/abs/2204.11187. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11187.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Stereographic Projection of the Hyperbola and Unification of the Secant Substitutions

This module formalizes Section 4 (lines 184–237) and Figures 3–4 of *The Integral of Secant and
Stereographic Projections of Conic Sections* (`arXiv:2204.11187v1`), together with non-vacuity
witnesses and counterexamples for two minor source typos, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_11187.homogHyperbola_inter_lineAtInfinity`: `z = 0` meets
  `x ^ 2 - y ^ 2 = z ^ 2` precisely at `P₋ = [1 : 1 : 0]` and `P₊ = [1 : -1 : 0]`.
* `Papers.arxiv_2204_11187.projStereographic_PPlus_xAxis`, `hyperbolaStereoEquiv`,
  `hyperbolaRightBranchEquiv`, and `integral_sec_via_hyperbola_u`: stereographic projection from
  `P₊` onto the `x`-axis (`u = x + y`).
* `Papers.arxiv_2204_11187.projStereographic_PPlus_diagAsymptote`,
  `hyperbolaParamPoint_two_mul`, `hyperbolaParamPoint_mul_sqrt_two`,
  `hyperbolaPoint_eq_weierstrass`, `hyperbolaPoint_eq_param_tan_shifted`, `dist_diag_zero`:
  parametrizations in `v = u/2`, `w = v√2 = u/√2`, `t = tan(θ/2)`, `s = tan(θ/2 + π/4)`.
* `Papers.arxiv_2204_11187.circleToHyperbola`, `fig4_collinear_B_T_C_A`, `fig4_collinear_O_C_F`,
  `fig4_tangent_C_A'`, `fig4_collinear_D_C_S`, `fig4_AS_parallel_DE`, and
  `stereographic_circle_eq_hyperbola`: Figure 4 unified geometry and main coincidence theorem.
* `Papers.arxiv_2204_11187.erratum_line217_sqrt_two_v_counterexample` and
  `erratum_line170_intercept_point`: counterexamples and repairs for lines 170 and 217.
-/

public section

namespace Papers.arxiv_2204_11187

open Real Set MeasureTheory
open scoped LinearAlgebra.Projectivization RealInnerProductSpace

/-! ### Homogenized hyperbola and points at infinity -/

private theorem affineToProj_ne_projHyperbolaPPlus (p : ℝ × ℝ) :
    affineToProj p ≠ projHyperbolaPPlus := by
  intro h
  have hmem : affineToProj p ∈ lineAtInfinity := by
    rw [h, projHyperbolaPPlus_eq, mk_mem_lineAtInfinity_iff]; simp
  rw [show p = (p.1, p.2) from rfl, affineToProj_eq_mk, mk_mem_lineAtInfinity_iff] at hmem
  simp at hmem

/-- The line at infinity `z = 0` intersects the homogenized hyperbola `x ^ 2 - y ^ 2 = z ^ 2`
precisely at `P₋ = [1 : 1 : 0]` and `P₊ = [1 : -1 : 0]`. -/
theorem homogHyperbola_inter_lineAtInfinity :
    homogHyperbolaZeroLocus ∩ lineAtInfinity = {projHyperbolaPMinus, projHyperbolaPPlus} := by
  ext L; constructor
  · rintro ⟨hH, hInf⟩
    induction L using Projectivization.ind with | h v hv =>
    rw [mk_mem_homogHyperbolaZeroLocus_iff] at hH
    rw [mk_mem_lineAtInfinity_iff] at hInf
    have hsq : (v 0 - v 1) * (v 0 + v 1) = 0 := by
      calc (v 0 - v 1) * (v 0 + v 1) = v 0 ^ 2 - v 1 ^ 2 := by ring
        _ = v 2 ^ 2 := hH
        _ = 0 := by rw [hInf, zero_pow two_ne_zero]
    have hv0 : v 0 ≠ 0 := fun h0 => hv <| by
      have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by rw [h0, hInf] at hH; linarith)
      ext i; fin_cases i <;> dsimp <;> simp [h0, hv1, hInf]
    rcases mul_eq_zero.mp hsq with hsub | hadd
    · left; rw [projHyperbolaPMinus_eq, Projectivization.mk_eq_mk_iff']
      exact ⟨v 0, by ext i; fin_cases i <;> dsimp <;> simp [sub_eq_zero.mp hsub, hInf]⟩
    · right; rw [Set.mem_singleton_iff, projHyperbolaPPlus_eq, Projectivization.mk_eq_mk_iff']
      exact ⟨v 0, by ext i; fin_cases i <;> dsimp <;> simp [show v 1 = -v 0 by linarith, hInf]⟩
  · rintro (rfl | rfl)
    · rw [projHyperbolaPMinus_eq]; exact ⟨(mk_mem_homogHyperbolaZeroLocus_iff _).mpr (by simp),
        (mk_mem_lineAtInfinity_iff _).mpr (by simp)⟩
    · rw [projHyperbolaPPlus_eq]; exact ⟨(mk_mem_homogHyperbolaZeroLocus_iff _).mpr (by simp),
        (mk_mem_lineAtInfinity_iff _).mpr (by simp)⟩

private theorem xAxisForm_projHyperbolaPPlus_rep_ne_zero :
    xAxisForm projHyperbolaPPlus.rep ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    ![(1 : ℝ), -1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩)
  rw [← projHyperbolaPPlus_eq] at ha
  have h1 : (a : ℝ) * (-1) = projHyperbolaPPlus.rep 1 := congrFun ha 1
  rw [xAxisForm_apply, ← h1]; exact mul_ne_zero a.ne_zero (by norm_num)

private theorem diagAsymptoteForm_projHyperbolaPPlus_rep_ne_zero :
    diagAsymptoteForm projHyperbolaPPlus.rep ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    ![(1 : ℝ), -1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩)
  rw [← projHyperbolaPPlus_eq] at ha
  have h0 : (a : ℝ) * 1 = projHyperbolaPPlus.rep 0 := congrFun ha 0
  have h1 : (a : ℝ) * (-1) = projHyperbolaPPlus.rep 1 := congrFun ha 1
  rw [diagAsymptoteForm_apply, ← h0, ← h1, show (a : ℝ) * 1 - (a : ℝ) * (-1) = 2 * a by ring]
  exact mul_ne_zero two_ne_zero a.ne_zero

/-! ### Stereographic projection of the hyperbola from `P₊` onto the `x`-axis -/

/-- Stereographic projection from `P₊ = [1 : -1 : 0]` onto the `x`-axis sends any `(x, y)` to
`(x + y, 0)` (projection parallel to the asymptote `x + y = 0`). -/
theorem projStereographic_PPlus_xAxis (x y : ℝ) :
    projStereographic projHyperbolaPPlus xAxisForm (affineToProj (x, y)) =
      affineToProj (x + y, 0) := by
  have hv : (![x, y, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hne : Projectivization.mk ℝ ![x, y, 1] hv ≠ projHyperbolaPPlus := by
    rw [← affineToProj_eq_mk]; exact affineToProj_ne_projHyperbolaPPlus (x, y)
  rw [affineToProj_eq_mk, projStereographic_mk xAxisForm_projHyperbolaPPlus_rep_ne_zero hv hne,
    affineToProj_eq_mk, Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    ![(1 : ℝ), -1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩)
  rw [← projHyperbolaPPlus_eq] at ha
  refine ⟨-(a : ℝ), ?_⟩
  rw [← ha, Units.smul_def]
  ext i; fin_cases i <;> dsimp <;> simp [xAxisForm_apply] <;> ring

/-- On `(sec θ, tan θ)` (`cos θ ≠ 0`), `(sec θ, tan θ)` lies on `unitHyperbolaSet` and
stereographic projection from `P₊` yields `(sec θ + tan θ, 0)` (Figure 3). -/
theorem projStereographic_hyperbolaPoint_xAxis {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    hyperbolaPoint θ ∈ unitHyperbolaSet ∧
    projStereographic projHyperbolaPPlus xAxisForm (affineToProj (hyperbolaPoint θ)) =
      affineToProj (sec θ + Real.tan θ, 0) := by
  refine ⟨hyperbolaPoint_mem_unitHyperbolaSet hθ, ?_⟩
  rw [show hyperbolaPoint θ = (sec θ, Real.tan θ) from
    Prod.ext (hyperbolaPoint_fst θ) (hyperbolaPoint_snd θ)]
  exact projStereographic_PPlus_xAxis (sec θ) (Real.tan θ)

/-- `(x, y)` lies on the projective line `P₊ ⊔ (x + y, 0)`, and
`(x, y) - (x + y, 0) = y • (-1, 1)` along the asymptote direction `x + y = 0`. -/
theorem mem_line_PPlus_xAxis (x y : ℝ) :
    (affineToProj (x, y)).rep ∈
      projHyperbolaPPlus.submodule ⊔ (affineToProj (x + y, 0)).submodule ∧
    (!₂[x, y] - !₂[x + y, 0] : EuclideanSpace ℝ (Fin 2)) = y • !₂[-1, 1] := by
  constructor
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
      ![(1 : ℝ), -1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩)
    obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
      ![x + y, 0, (1 : ℝ)] (Function.ne_iff.mpr ⟨2, by simp⟩)
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
      ![x, y, (1 : ℝ)] (Function.ne_iff.mpr ⟨2, by simp⟩)
    rw [← projHyperbolaPPlus_eq] at ha; rw [← affineToProj_eq_mk] at hb hc
    rw [projHyperbolaPPlus.submodule_eq, (affineToProj (x + y, 0)).submodule_eq,
      Submodule.mem_sup]
    refine ⟨(-(c : ℝ) * y * (a : ℝ)⁻¹) • projHyperbolaPPlus.rep,
      Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      ((c : ℝ) * (b : ℝ)⁻¹) • (affineToProj (x + y, 0)).rep,
      Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
    rw [← ha, ← hb, ← hc]; simp only [Units.smul_def, smul_smul]
    ext i; fin_cases i <;> dsimp <;> simp [mul_assoc]; ring
  · ext i; fin_cases i <;> dsimp <;> simp

/-- If `x ^ 2 - y ^ 2 = 1` and `x + y = u`, then `u ≠ 0`, `x - y = u⁻¹`, and
`(x, y) = hyperbolaParamPoint u`. -/
theorem eq_hyperbolaParamPoint_of_unitHyperbola {x y u : ℝ} (hxy : x ^ 2 - y ^ 2 = 1)
    (hu : x + y = u) : u ≠ 0 ∧ x - y = u⁻¹ ∧ (x, y) = hyperbolaParamPoint u := by
  have hprod : u * (x - y) = 1 := by
    calc u * (x - y) = (x + y) * (x - y) := by rw [hu]
      _ = x ^ 2 - y ^ 2 := by ring
      _ = 1 := hxy
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have hsub : x - y = u⁻¹ := eq_inv_of_mul_eq_one_right hprod
  refine ⟨hu0, hsub, ?_⟩
  ext
  · rw [hyperbolaParamPoint_fst, eq_div_iff (mul_ne_zero two_ne_zero hu0)]
    calc x * (2 * u) = u * ((x + y) + (x - y)) := by ring
      _ = u * (u + u⁻¹) := by rw [hu, hsub]
      _ = u ^ 2 + 1 := by rw [mul_add, mul_inv_cancel₀ hu0]; ring
  · rw [hyperbolaParamPoint_snd, eq_div_iff (mul_ne_zero two_ne_zero hu0)]
    calc y * (2 * u) = u * ((x + y) - (x - y)) := by ring
      _ = u * (u - u⁻¹) := by rw [hu, hsub]
      _ = u ^ 2 - 1 := by rw [mul_sub, mul_inv_cancel₀ hu0]; ring

/-- Coordinate sum along the hyperbola parametrization recovers `u`. -/
theorem hyperbolaParamPoint_add {u : ℝ} (hu : u ≠ 0) :
    (hyperbolaParamPoint u).1 + (hyperbolaParamPoint u).2 = u := by
  rw [hyperbolaParamPoint_fst, hyperbolaParamPoint_snd]; field_simp [hu]; ring

theorem unitHyperbolaRightBranch_add_pos {p : ℝ × ℝ} (hp : p ∈ unitHyperbolaRightBranch) :
    0 < p.1 + p.2 := by
  rw [mem_unitHyperbolaRightBranch] at hp
  have hprod : (p.1 + p.2) * (p.1 - p.2) = 1 := by linear_combination hp.1
  by_contra hle; push Not at hle
  have hlt : p.1 + p.2 < 0 := lt_of_le_of_ne hle fun h0 => by
    rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
  have hsub : p.1 - p.2 < 0 := by nlinarith
  linarith [hp.2]

theorem hyperbolaParamPoint_mem_rightBranch {u : ℝ} (hu : 0 < u) :
    hyperbolaParamPoint u ∈ unitHyperbolaRightBranch := by
  rw [mem_unitHyperbolaRightBranch]
  refine ⟨mem_unitHyperbolaSet.mp (hyperbolaParamPoint_mem_unitHyperbolaSet hu.ne'), ?_⟩
  rw [hyperbolaParamPoint_fst]; positivity

/-- Stereographic equivalence `{p ∈ unitHyperbolaSet} ≃ ℝˣ` via `p ↦ p.1 + p.2`. -/
noncomputable def hyperbolaStereoEquiv :
    {p : ℝ × ℝ // p ∈ unitHyperbolaSet} ≃ ℝˣ where
  toFun p := Units.mk0 (p.1.1 + p.1.2)
    (eq_hyperbolaParamPoint_of_unitHyperbola (mem_unitHyperbolaSet.mp p.2) rfl).1
  invFun u := ⟨hyperbolaParamPoint (u : ℝ), hyperbolaParamPoint_mem_unitHyperbolaSet u.ne_zero⟩
  left_inv p := Subtype.ext
    (eq_hyperbolaParamPoint_of_unitHyperbola (mem_unitHyperbolaSet.mp p.2) rfl).2.2.symm
  right_inv u := Units.ext (hyperbolaParamPoint_add u.ne_zero)

@[simp] theorem hyperbolaStereoEquiv_apply (p : {p : ℝ × ℝ // p ∈ unitHyperbolaSet}) :
    (hyperbolaStereoEquiv p : ℝ) = p.1.1 + p.1.2 := (rfl)
@[simp] theorem hyperbolaStereoEquiv_symm_apply (u : ℝˣ) :
    (hyperbolaStereoEquiv.symm u : ℝ × ℝ) = hyperbolaParamPoint (u : ℝ) := (rfl)

/-- Stereographic equivalence `{p ∈ unitHyperbolaRightBranch} ≃ {u // 0 < u}`. -/
noncomputable def hyperbolaRightBranchEquiv :
    {p : ℝ × ℝ // p ∈ unitHyperbolaRightBranch} ≃ {u : ℝ // 0 < u} where
  toFun p := ⟨p.1.1 + p.1.2, unitHyperbolaRightBranch_add_pos p.2⟩
  invFun u := ⟨hyperbolaParamPoint u.1, hyperbolaParamPoint_mem_rightBranch u.2⟩
  left_inv p := Subtype.ext (eq_hyperbolaParamPoint_of_unitHyperbola
    (mem_unitHyperbolaRightBranch.mp p.2).1 rfl).2.2.symm
  right_inv u := Subtype.ext (hyperbolaParamPoint_add u.2.ne')

@[simp] theorem hyperbolaRightBranchEquiv_apply
    (p : {p : ℝ × ℝ // p ∈ unitHyperbolaRightBranch}) :
    (hyperbolaRightBranchEquiv p : ℝ) = p.1.1 + p.1.2 := (rfl)
@[simp] theorem hyperbolaRightBranchEquiv_symm_apply (u : {u : ℝ // 0 < u}) :
    (hyperbolaRightBranchEquiv.symm u : ℝ × ℝ) = hyperbolaParamPoint u.1 := (rfl)

/-- Evaluating `hyperbolaParamPoint` at `u = sec θ + tan θ` recovers `hyperbolaPoint θ`. -/
theorem hyperbolaParam_eq_hyperbolaPoint {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    hyperbolaParamPoint (sec θ + Real.tan θ) = hyperbolaPoint θ := by
  have hp := mem_unitHyperbolaSet.mp (hyperbolaPoint_mem_unitHyperbolaSet hθ)
  rw [hyperbolaPoint_fst, hyperbolaPoint_snd] at hp
  have hpt : hyperbolaPoint θ = (sec θ, Real.tan θ) :=
    Prod.ext (hyperbolaPoint_fst θ) (hyperbolaPoint_snd θ)
  rw [hpt]
  exact (eq_hyperbolaParamPoint_of_unitHyperbola hp rfl).2.2.symm

/-- Differential relation `du = (sec θ + tan θ) * sec θ dθ` for `u = sec θ + tan θ`. -/
theorem hasDerivAt_sec_add_tan_du {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    HasDerivAt (fun x => sec x + Real.tan x) ((sec θ + Real.tan θ) * sec θ) θ := by
  convert (hasDerivAt_sec hθ).add (Real.hasDerivAt_tan hθ) using 1
  rw [sec_def]; field_simp [hθ]; ring

private theorem integral_sec_via_scaled_u {a b c : ℝ} (hc : c ≠ 0)
    (h : ∀ θ ∈ Set.uIcc a b, Real.cos θ ≠ 0) :
    ∫ θ in a..b, sec θ =
      ∫ u in (c * (sec a + Real.tan a))..(c * (sec b + Real.tan b)), u⁻¹ := by
  let f : ℝ → ℝ := fun θ => c * (sec θ + Real.tan θ)
  let f' : ℝ → ℝ := fun θ => c * ((sec θ + Real.tan θ) * sec θ)
  have hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (f' θ) θ := fun θ hθ =>
    (hasDerivAt_sec_add_tan_du (h θ hθ)).const_mul c
  have hf' : ContinuousOn f' (Set.uIcc a b) :=
    continuousOn_const.mul ((continuousOn_sec.mono h |>.add (Real.continuousOn_tan.mono h)).mul
      (continuousOn_sec.mono h))
  have hg : ContinuousOn Inv.inv (f '' Set.uIcc a b) :=
    continuousOn_inv₀.mono fun _ ⟨θ, hθ, hfx⟩ =>
      hfx ▸ mul_ne_zero hc (sec_add_tan_ne_zero (h θ hθ))
  rw [← intervalIntegral.integral_comp_mul_deriv' hf hf' hg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hne : sec θ + Real.tan θ ≠ 0 := sec_add_tan_ne_zero (h θ hθ)
  change sec θ = (c * (sec θ + Real.tan θ))⁻¹ * (c * ((sec θ + Real.tan θ) * sec θ))
  field_simp [hc, hne]

/-- Hyperbola substitution `u = sec θ + tan θ` reduces `∫ sec θ` to `∫ u⁻¹`. -/
theorem integral_sec_via_hyperbola_u {a b : ℝ} (h : ∀ θ ∈ Set.uIcc a b, Real.cos θ ≠ 0) :
    ∫ θ in a..b, sec θ = ∫ u in (sec a + Real.tan a)..(sec b + Real.tan b), u⁻¹ := by
  simpa [one_mul] using integral_sec_via_scaled_u (c := 1) one_ne_zero h

/-! ### Alternative rational parametrizations `v`, `w`, `t`, `s` of the hyperbola -/

/-- Stereographic projection from `P₊` onto `y = x` sends `(x, y)` to `((x+y)/2, (x+y)/2)`. -/
theorem projStereographic_PPlus_diagAsymptote (x y : ℝ) :
    projStereographic projHyperbolaPPlus diagAsymptoteForm (affineToProj (x, y)) =
      affineToProj ((x + y) / 2, (x + y) / 2) := by
  have hv : (![x, y, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hne : Projectivization.mk ℝ ![x, y, 1] hv ≠ projHyperbolaPPlus := by
    rw [← affineToProj_eq_mk]; exact affineToProj_ne_projHyperbolaPPlus (x, y)
  rw [affineToProj_eq_mk,
    projStereographic_mk diagAsymptoteForm_projHyperbolaPPlus_rep_ne_zero hv hne,
    affineToProj_eq_mk, Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    ![(1 : ℝ), -1, 0] (Function.ne_iff.mpr ⟨0, by simp⟩)
  rw [← projHyperbolaPPlus_eq] at ha
  refine ⟨2 * (a : ℝ), ?_⟩
  rw [← ha, Units.smul_def]
  ext i; fin_cases i <;> dsimp <;> simp [diagAsymptoteForm_apply] <;> ring

/-- Rational parametrization in `v = u / 2`: `hyperbolaParamPoint (2 * v)` and
`hyperbolaPoint θ = ((4 * v ^ 2 + 1) / (4 * v), (4 * v ^ 2 - 1) / (4 * v))`. -/
theorem hyperbolaParamPoint_two_mul (v : ℝ) :
    hyperbolaParamPoint (2 * v) = ((4 * v ^ 2 + 1) / (4 * v), (4 * v ^ 2 - 1) / (4 * v)) := by
  ext <;> simp <;> ring

theorem hyperbolaPoint_param_v {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    let v := (sec θ + Real.tan θ) / 2
    hyperbolaPoint θ = ((4 * v ^ 2 + 1) / (4 * v), (4 * v ^ 2 - 1) / (4 * v)) := by
  intro v; rw [← hyperbolaParamPoint_two_mul v]
  dsimp [v]; rw [mul_div_cancel₀ _ two_ne_zero]; exact (hyperbolaParam_eq_hyperbolaPoint hθ).symm

theorem hasDerivAt_sec_add_tan_dv {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    HasDerivAt (fun x => (sec x + Real.tan x) / 2) (((sec θ + Real.tan θ) / 2) * sec θ) θ := by
  convert (hasDerivAt_sec_add_tan_du hθ).div_const 2 using 1; ring

theorem integral_sec_via_hyperbola_v {a b : ℝ} (h : ∀ θ ∈ Set.uIcc a b, Real.cos θ ≠ 0) :
    ∫ θ in a..b, sec θ =
      ∫ v in ((sec a + Real.tan a) / 2)..((sec b + Real.tan b) / 2), v⁻¹ := by
  simpa [div_eq_inv_mul] using
    integral_sec_via_scaled_u (c := (2 : ℝ)⁻¹) (inv_ne_zero two_ne_zero) h

/-- Distance from `(v, v)` to `(0, 0)` in `EuclideanSpace ℝ (Fin 2)` equals `|v| * √2`, and
equals `v * √2` when `0 ≤ v`. -/
theorem dist_diag_zero (v : ℝ) :
    dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = |v| * Real.sqrt 2 ∧
    (0 ≤ v → dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = v * Real.sqrt 2) := by
  have h : dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = |v| * Real.sqrt 2 := by
    rw [dist_eq_norm, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖v‖ ^ 2 + ‖v‖ ^ 2 = 2 * v ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsq]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, mul_comm]
  exact ⟨h, fun hv => h.trans (by rw [abs_of_nonneg hv])⟩

/-- Rational parametrization in `w = v * √2 = u / √2`. -/
theorem hyperbolaParamPoint_mul_sqrt_two (w : ℝ) :
    hyperbolaParamPoint (w * Real.sqrt 2) =
      ((2 * w ^ 2 + 1) / (2 * Real.sqrt 2 * w),
       (2 * w ^ 2 - 1) / (2 * Real.sqrt 2 * w)) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext
  · rw [hyperbolaParamPoint_fst]
    calc ((w * Real.sqrt 2) ^ 2 + 1) / (2 * (w * Real.sqrt 2))
        = (w ^ 2 * Real.sqrt 2 ^ 2 + 1) / (2 * Real.sqrt 2 * w) := by ring
      _ = (2 * w ^ 2 + 1) / (2 * Real.sqrt 2 * w) := by rw [hsq]; ring
  · rw [hyperbolaParamPoint_snd]
    calc ((w * Real.sqrt 2) ^ 2 - 1) / (2 * (w * Real.sqrt 2))
        = (w ^ 2 * Real.sqrt 2 ^ 2 - 1) / (2 * Real.sqrt 2 * w) := by ring
      _ = (2 * w ^ 2 - 1) / (2 * Real.sqrt 2 * w) := by rw [hsq]; ring

theorem hyperbolaPoint_param_w {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    let w := (sec θ + Real.tan θ) / Real.sqrt 2
    hyperbolaPoint θ =
      ((2 * w ^ 2 + 1) / (2 * Real.sqrt 2 * w),
       (2 * w ^ 2 - 1) / (2 * Real.sqrt 2 * w)) := by
  intro w; rw [← hyperbolaParamPoint_mul_sqrt_two w]
  dsimp [w]; rw [div_mul_cancel₀ _ (by positivity)]
  exact (hyperbolaParam_eq_hyperbolaPoint hθ).symm

theorem hasDerivAt_sec_add_tan_dw {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    HasDerivAt (fun x => (sec x + Real.tan x) / Real.sqrt 2)
      (((sec θ + Real.tan θ) / Real.sqrt 2) * sec θ) θ := by
  convert (hasDerivAt_sec_add_tan_du hθ).div_const (Real.sqrt 2) using 1; ring

theorem integral_sec_via_hyperbola_w {a b : ℝ} (h : ∀ θ ∈ Set.uIcc a b, Real.cos θ ≠ 0) :
    ∫ θ in a..b, sec θ =
      ∫ w in ((sec a + Real.tan a) / Real.sqrt 2)..((sec b + Real.tan b) / Real.sqrt 2),
        w⁻¹ := by
  simpa [div_eq_inv_mul] using
    integral_sec_via_scaled_u (c := (Real.sqrt 2)⁻¹) (inv_ne_zero (by positivity)) h

/-- Hyperbola parametrization in the Weierstrass parameter `t = tan (θ / 2)`. -/
theorem hyperbolaPoint_eq_weierstrass {θ : ℝ} (hθ : Real.cos θ ≠ 0)
    (hθ2 : Real.cos (θ / 2) ≠ 0) :
    let t := Real.tan (θ / 2)
    hyperbolaPoint θ = ((1 + t ^ 2) / (1 - t ^ 2), 2 * t / (1 - t ^ 2)) := by
  intro t
  have hcos := cos_eq_one_sub_tan_half_sq_div hθ2
  have hsin := sin_eq_two_mul_tan_half_div hθ2
  have h1m : 1 - t ^ 2 ≠ 0 := fun h0 => hθ <| by
    have ht0 : 1 - Real.tan (θ / 2) ^ 2 = 0 := h0; rw [hcos, ht0, zero_div]
  have h1p : 1 + t ^ 2 ≠ 0 := by positivity
  ext
  · rw [hyperbolaPoint_fst, sec_def, hcos, inv_div]
  · rw [hyperbolaPoint_snd, Real.tan_eq_sin_div_cos, hsin, hcos]
    change (2 * t / (1 + t ^ 2)) / ((1 - t ^ 2) / (1 + t ^ 2)) = 2 * t / (1 - t ^ 2)
    field_simp [h1p, h1m]

/-- Hyperbola parametrization in `s = tan (θ / 2 + π / 4)`. -/
theorem hyperbolaPoint_eq_param_tan_shifted {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    hyperbolaPoint θ = hyperbolaParamPoint (Real.tan (θ / 2 + π / 4)) := by
  rw [tan_shifted_eq_sec_add_tan hθ]; exact (hyperbolaParam_eq_hyperbolaPoint hθ).symm

/-! ### Figure 4 unified geometry and main coincidence theorem -/

/-- Birational correspondence `(x, y) ↦ (1 / x, y / x)` between `{p ∈ unitCircleSet | p.1 ≠ 0}`
and `{q ∈ unitHyperbolaSet | q.1 ≠ 0}` (self-inverse involution sending `C(θ)` to `A(θ)`). -/
noncomputable def circleToHyperbola :
    {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ 0} ≃
      {q : ℝ × ℝ // q ∈ unitHyperbolaSet ∧ q.1 ≠ 0} where
  toFun p := ⟨(1 / p.1.1, p.1.2 / p.1.1), by
    have hcirc := mem_unitCircleSet.mp p.2.1; have hx := p.2.2
    refine ⟨?_, div_ne_zero one_ne_zero hx⟩; rw [mem_unitHyperbolaSet]; field_simp [hx]; linarith⟩
  invFun q := ⟨(1 / q.1.1, q.1.2 / q.1.1), by
    have hhyp := mem_unitHyperbolaSet.mp q.2.1; have hx := q.2.2
    refine ⟨?_, div_ne_zero one_ne_zero hx⟩; rw [mem_unitCircleSet]; field_simp [hx]; linarith⟩
  left_inv p := Subtype.ext <| by have hx := p.2.2; ext <;> simp [hx]
  right_inv q := Subtype.ext <| by have hx := q.2.2; ext <;> simp [hx]

@[simp] theorem circleToHyperbola_apply (p : {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ 0}) :
    (circleToHyperbola p : ℝ × ℝ) = (1 / p.1.1, p.1.2 / p.1.1) := (rfl)
@[simp] theorem circleToHyperbola_symm_apply
    (q : {q : ℝ × ℝ // q ∈ unitHyperbolaSet ∧ q.1 ≠ 0}) :
    (circleToHyperbola.symm q : ℝ × ℝ) = (1 / q.1.1, q.1.2 / q.1.1) := (rfl)

theorem circleToHyperbola_circlePoint {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    (circleToHyperbola ⟨circlePoint θ, circlePoint_mem_unitCircleSet θ,
      by simp [hθ]⟩ : ℝ × ℝ) = hyperbolaPoint θ := by
  ext <;> simp [sec_eq_one_div, Real.tan_eq_sin_div_cos]

/-- In Figure 4, `B(-1, 0)`, `T(0, tan (θ / 2))`, `C(cos θ, sin θ)`, and `A(sec θ, tan θ)` lie
on the line `y = tan (θ / 2) * (x + 1)` and are collinear. -/
theorem fig4_collinear_B_T_C_A {θ : ℝ} (hθ : Real.cos θ ≠ 0) (hθ2 : Real.cos (θ / 2) ≠ 0) :
    (∀ p ∈ ({eucB, eucT θ, eucC θ, eucA θ} : Set (EuclideanSpace ℝ (Fin 2))),
      p 1 = Real.tan (θ / 2) * (p 0 + 1)) ∧
    Collinear ℝ ({eucB, eucT θ, eucC θ, eucA θ} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let t : ℝ := Real.tan (θ / 2)
  have h1p : 1 + t ^ 2 ≠ 0 := by positivity
  have h1m : 1 - t ^ 2 ≠ 0 := fun h0 => hθ <| by
    have hcos := cos_eq_one_sub_tan_half_sq_div hθ2
    have ht0 : 1 - Real.tan (θ / 2) ^ 2 = 0 := h0; rw [hcos, ht0, zero_div]
  have hline : ∀ p ∈ ({eucB, eucT θ, eucC θ, eucA θ} : Set (EuclideanSpace ℝ (Fin 2))),
      p 1 = t * (p 0 + 1) := by
    intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp
    · simp [t]
    · simp only [eucC_one, eucC_zero, sin_eq_two_mul_tan_half_div hθ2,
        cos_eq_one_sub_tan_half_sq_div hθ2]
      change 2 * t / (1 + t ^ 2) = t * ((1 - t ^ 2) / (1 + t ^ 2) + 1)
      field_simp [h1p]; ring
    · have hhyp := hyperbolaPoint_eq_weierstrass hθ hθ2
      have hfst : sec θ = (1 + t ^ 2) / (1 - t ^ 2) := by
        simpa [hyperbolaPoint_fst] using congrArg Prod.fst hhyp
      have hsnd : Real.tan θ = 2 * t / (1 - t ^ 2) := by
        simpa [hyperbolaPoint_snd] using congrArg Prod.snd hhyp
      simp only [eucA_one, eucA_zero, hfst, hsnd]; field_simp [h1m]; ring
  refine ⟨hline, (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    ⟨eucB, !₂[1, t], fun p hp => ?_⟩⟩
  refine ⟨p 0 + 1, ?_⟩
  ext i; fin_cases i <;> dsimp
  · simp
  · simp [hline p hp]; ring

/-- In Figure 4, `O`, `C(cos θ, sin θ)`, and `F(1, tan θ)` are collinear (`C = cos θ • F`),
with `F θ 1 = A θ 1 = tan θ` and `A θ 0 = A' θ 0 = sec θ`. -/
theorem fig4_collinear_O_C_F {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    eucC θ = Real.cos θ • eucF θ ∧
    Collinear ℝ ({eucO, eucC θ, eucF θ} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    eucF θ 1 = eucA θ 1 ∧ eucF θ 1 = Real.tan θ ∧
    eucA θ 0 = eucA' θ 0 ∧ eucA' θ 0 = sec θ := by
  have heucO : eucO = 0 := by ext i; fin_cases i <;> dsimp <;> simp
  have hCF : eucC θ = Real.cos θ • eucF θ := by
    ext i; fin_cases i <;> dsimp
    · simp
    · simp [Real.tan_eq_sin_div_cos]; field_simp [hθ]
  refine ⟨hCF, ?_, (eucF_one θ).trans (eucA_one θ).symm, eucF_one θ,
    (eucA_zero θ).trans (eucA'_zero θ).symm, eucA'_zero θ⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨eucO, eucF θ, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨Real.cos θ, by simp [vadd_eq_add, heucO, hCF]⟩
  · exact ⟨1, by simp [vadd_eq_add, heucO]⟩

/-- In Figure 3, the right triangle `O(0, 0)`, `E(1, 0)`, `F(1, tan θ)` satisfies `dist O E = 1`,
`dist E F = |tan θ|`, `dist O F = sec θ` (`0 < cos θ`), and the projection segment from
`S(sec θ + tan θ, 0)` to `A(sec θ, tan θ)` makes angle `π / 4` with `(-1, 0)` (`0 < tan θ`). -/
theorem fig3_rightTriangle_and_proj_angle {θ : ℝ} (hθ : 0 < Real.cos θ) :
    dist eucO eucE = 1 ∧
    dist eucE (eucF θ) = |Real.tan θ| ∧
    dist eucO (eucF θ) = sec θ ∧
    (0 < Real.tan θ →
      InnerProductGeometry.angle (eucA θ - eucS θ) (!₂[-1, 0]) = π / 4) := by
  have hOE : dist eucO eucE = 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hEF : dist eucE (eucF θ) = |Real.tan θ| := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs]
  have hOF : dist eucO (eucF θ) = sec θ := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : 1 + Real.tan θ ^ 2 = sec θ ^ 2 := by linarith [sec_sq_sub_tan_sq hθ.ne']
    have hsec_pos : 0 ≤ sec θ := by rw [sec_def]; positivity
    simp only [PiLp.sub_apply, eucO_zero, eucF_zero, zero_sub, eucO_one, eucF_one, norm_neg,
      norm_one, one_pow, Real.norm_eq_abs, sq_abs, hsq, Real.sqrt_sq hsec_pos]
  refine ⟨hOE, hEF, hOF, fun htan => ?_⟩
  have hAS : eucA θ - eucS θ = !₂[-Real.tan θ, Real.tan θ] := by
    ext i; fin_cases i <;> dsimp <;> simp
  have hinner : ⟪eucA θ - eucS θ, (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))⟫ = Real.tan θ := by
    rw [hAS]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hn1 : ‖eucA θ - eucS θ‖ = Real.tan θ * Real.sqrt 2 := by
    rw [hAS, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : Real.tan θ ^ 2 + Real.tan θ ^ 2 = 2 * Real.tan θ ^ 2 := by ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Real.norm_eq_abs, sq_abs, hsq]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq htan.le, mul_comm]
  have hn2 : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  rw [InnerProductGeometry.angle, hinner, hn1, hn2, mul_one,
    div_mul_cancel_left₀ htan.ne' (Real.sqrt 2)]
  have hcos : (Real.sqrt 2)⁻¹ = Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; linarith
  rw [hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- In Figure 4, `C A'` is orthogonal to the radius `O C` (tangent to the unit circle at `C`). -/
theorem fig4_tangent_C_A' {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    ⟪eucC θ - eucA' θ, eucC θ⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    PiLp.sub_apply, star_trivial, eucC_zero, eucA'_zero, eucC_one, eucA'_one, sub_zero, sec_def]
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  field_simp [hθ]; linarith

/-- In Figure 4, `D(0, 1)`, `C(cos θ, sin θ)`, and `S(sec θ + tan θ, 0)` satisfy
`C - D = (cos θ / (sec θ + tan θ)) • (S - D)` and are collinear. -/
theorem fig4_collinear_D_C_S {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    eucC θ - eucD = (Real.cos θ / (sec θ + Real.tan θ)) • (eucS θ - eucD) ∧
    Collinear ℝ ({eucD, eucC θ, eucS θ} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcoeff : Real.cos θ / (sec θ + Real.tan θ) = 1 - Real.sin θ := by
    rw [sec_add_tan_eq_div]
    have hsq := Real.sin_sq_add_cos_sq θ
    have h1s : 1 + Real.sin θ ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hθ
    field_simp [hθ, h1s]; linarith
  have heq : eucC θ - eucD = (Real.cos θ / (sec θ + Real.tan θ)) • (eucS θ - eucD) := by
    rw [hcoeff]; ext i; fin_cases i <;> dsimp
    · simp [sec_add_tan_eq_div]
      have hsq := Real.sin_sq_add_cos_sq θ; field_simp [hθ]; linarith
    · simp
  refine ⟨heq, (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    ⟨eucD, eucS θ - eucD, fun p hp => ?_⟩⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨Real.cos θ / (sec θ + Real.tan θ), by simp [vadd_eq_add, ← heq]⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩

/-- In Figure 4, `A S` is parallel to `D E`: `S - A = tan θ • (E - D)`. -/
theorem fig4_AS_parallel_DE (θ : ℝ) :
    eucS θ - eucA θ = Real.tan θ • (eucE - eucD) := by
  ext i; fin_cases i <;> dsimp <;> simp

private theorem xAxisForm_projPointD_rep_ne_zero : xAxisForm projPointD.rep ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    ![(0 : ℝ), 1, 1] (Function.ne_iff.mpr ⟨2, by simp⟩)
  rw [← affineToProj_eq_mk, ← projPointD_eq] at ha
  have h1 : (a : ℝ) * 1 = projPointD.rep 1 := congrFun ha 1
  rw [xAxisForm_apply, ← h1, mul_one]; exact a.ne_zero

private theorem projStereographic_D_xAxis_aux {x y : ℝ} (hy : y ≠ 1) :
    projStereographic projPointD xAxisForm (affineToProj (x, y)) =
      affineToProj (x / (1 - y), 0) := by
  have hv : (![x, y, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨2, by simp⟩
  have hne : Projectivization.mk ℝ ![x, y, 1] hv ≠ projPointD := by
    rw [← affineToProj_eq_mk, projPointD_eq]
    intro h; exact hy (congrArg Prod.snd (affineToProj_injective h))
  rw [affineToProj_eq_mk, projStereographic_mk xAxisForm_projPointD_rep_ne_zero hv hne,
    affineToProj_eq_mk, Projectivization.mk_eq_mk_iff']
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ
    ![(0 : ℝ), 1, 1] (Function.ne_iff.mpr ⟨2, by simp⟩)
  rw [← affineToProj_eq_mk, ← projPointD_eq] at ha
  have hy1 : 1 - y ≠ 0 := fun h0 => hy (by linarith)
  refine ⟨(a : ℝ) * (1 - y), ?_⟩
  rw [← ha, Units.smul_def]
  ext i; fin_cases i <;> dsimp <;> simp [xAxisForm_apply]
  · field_simp [hy1]
  · ring
  · ring

/-- Main Geometric Unification Theorem (Section 4, line 236): for every circle point `(x, y)`
with `x ≠ 0` (`y ≠ 1` follows automatically), stereographic projection of the circle from
`D(0, 1)` onto the `x`-axis equals stereographic projection of `circleToHyperbola (x, y)` from
`P₊ = [1 : -1 : 0]` onto the `x`-axis. -/
theorem stereographic_circle_eq_hyperbola
    (p : {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ 0}) :
    p.1.2 ≠ 1 ∧
    projStereographic projPointD xAxisForm (affineToProj p.1) =
      projStereographic projHyperbolaPPlus xAxisForm
        (affineToProj (circleToHyperbola p : ℝ × ℝ)) := by
  rcases p with ⟨⟨x, y⟩, hcirc, hx⟩
  rw [mem_unitCircleSet] at hcirc
  have hy : y ≠ 1 := fun hy1 => hx (sq_eq_zero_iff.mp (by rw [hy1] at hcirc; linarith))
  have hy1 : 1 - y ≠ 0 := fun h0 => hy (by linarith)
  refine ⟨hy, ?_⟩
  rw [projStereographic_D_xAxis_aux hy, circleToHyperbola_apply, projStereographic_PPlus_xAxis]
  congr 1; ext
  · simp only; field_simp [hx, hy1]; linarith
  · rfl

/-- Trigonometric form of `stereographic_circle_eq_hyperbola` at `cos θ ≠ 0`. -/
theorem stereographic_circlePoint_eq_hyperbolaPoint {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    projStereographic projPointD xAxisForm (affineToProj (circlePoint θ)) =
      projStereographic projHyperbolaPPlus xAxisForm (affineToProj (hyperbolaPoint θ)) ∧
    projStereographic projHyperbolaPPlus xAxisForm (affineToProj (hyperbolaPoint θ)) =
      affineToProj (sec θ + Real.tan θ, 0) ∧
    affineToProj (sec θ + Real.tan θ, 0) =
      affineToProj (Real.tan (θ / 2 + π / 4), 0) := by
  let p : {p : ℝ × ℝ // p ∈ unitCircleSet ∧ p.1 ≠ 0} :=
    ⟨circlePoint θ, circlePoint_mem_unitCircleSet θ, by simp [hθ]⟩
  have hmain := (stereographic_circle_eq_hyperbola p).2
  rw [circleToHyperbola_circlePoint hθ] at hmain
  refine ⟨hmain, (projStereographic_hyperbolaPoint_xAxis hθ).2, ?_⟩
  rw [tan_shifted_eq_sec_add_tan hθ]

/-! ### Non-vacuity witnesses and errata counterexamples -/

/-- Joint non-vacuity witness at `θ = π / 4` verifying every Figure 4 conclusion. -/
theorem nonvacuity_fig4_pi_div_four :
    Real.cos (π / 4) ≠ 0 ∧ Real.cos ((π / 4) / 2) ≠ 0 ∧
    circlePoint (π / 4) ∈ unitCircleSet ∧ hyperbolaPoint (π / 4) ∈ unitHyperbolaRightBranch ∧
    sec (π / 4) = Real.sqrt 2 ∧ Real.tan (π / 4) = 1 ∧
    Collinear ℝ ({eucB, eucT (π / 4), eucC (π / 4), eucA (π / 4)} :
      Set (EuclideanSpace ℝ (Fin 2))) ∧
    ⟪eucC (π / 4) - eucA' (π / 4), eucC (π / 4)⟫ = 0 ∧
    eucS (π / 4) - eucA (π / 4) = Real.tan (π / 4) • (eucE - eucD) ∧
    projStereographic projPointD xAxisForm (affineToProj (circlePoint (π / 4))) =
      affineToProj (Real.sqrt 2 + 1, 0) ∧
    projStereographic projHyperbolaPPlus xAxisForm (affineToProj (hyperbolaPoint (π / 4))) =
      affineToProj (Real.sqrt 2 + 1, 0) := by
  have hcos : 0 < Real.cos (π / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos2 : Real.cos ((π / 4) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hsec : sec (π / 4) = Real.sqrt 2 := by
    rw [sec_def, Real.cos_pi_div_four, inv_div]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; linarith
  have htan : Real.tan (π / 4) = 1 := Real.tan_pi_div_four
  have huni := stereographic_circlePoint_eq_hyperbolaPoint hcos.ne'
  refine ⟨hcos.ne', hcos2, circlePoint_mem_unitCircleSet (π / 4),
    hyperbolaPoint_mem_rightBranch hcos, hsec, htan,
    (fig4_collinear_B_T_C_A hcos.ne' hcos2).2, fig4_tangent_C_A' hcos.ne',
    fig4_AS_parallel_DE (π / 4), ?_, ?_⟩
  · rw [huni.1, huni.2.1, hsec, htan]
  · rw [huni.2.1, hsec, htan]

/-- Concrete witness at `θ = π / 6` where `sec (π / 6) + tan (π / 6) = √3`. -/
theorem nonvacuity_pi_div_six :
    Real.cos (π / 6) ≠ 0 ∧ hyperbolaPoint (π / 6) ∈ unitHyperbolaRightBranch ∧
    sec (π / 6) + Real.tan (π / 6) = Real.sqrt 3 ∧
    projStereographic projPointD xAxisForm (affineToProj (circlePoint (π / 6))) =
      affineToProj (Real.sqrt 3, 0) ∧
    projStereographic projHyperbolaPPlus xAxisForm (affineToProj (hyperbolaPoint (π / 6))) =
      affineToProj (Real.sqrt 3, 0) := by
  have hcos : 0 < Real.cos (π / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hval : sec (π / 6) + Real.tan (π / 6) = Real.sqrt 3 := by
    rw [sec_def, Real.tan_eq_sin_div_cos, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); field_simp; linarith
  have huni := stereographic_circlePoint_eq_hyperbolaPoint hcos.ne'
  refine ⟨hcos.ne', hyperbolaPoint_mem_rightBranch hcos, hval, ?_, ?_⟩
  · rw [huni.1, huni.2.1, hval]
  · rw [huni.2.1, hval]

/-- Rational `(3, 4, 5)` witness: `(3/5, 4/5)` maps to `(5/3, 4/3)` and projects to `(3, 0)`. -/
theorem nonvacuity_three_four_five :
    let p : ℝ × ℝ := (3 / 5, 4 / 5)
    have hp : p ∈ unitCircleSet ∧ p.1 ≠ 0 := ⟨by simp; norm_num, by norm_num⟩
    (circleToHyperbola ⟨p, hp⟩ : ℝ × ℝ) = (5 / 3, 4 / 3) ∧
    (5 / 3, 4 / 3) ∈ unitHyperbolaRightBranch ∧
    projStereographic projPointD xAxisForm (affineToProj p) = affineToProj (3, 0) ∧
    projStereographic projHyperbolaPPlus xAxisForm (affineToProj (5 / 3, 4 / 3)) =
      affineToProj (3, 0) := by
  have hp : ((3 / 5, 4 / 5) : ℝ × ℝ) ∈ unitCircleSet ∧ ((3 / 5, 4 / 5) : ℝ × ℝ).1 ≠ 0 :=
    ⟨by simp; norm_num, by norm_num⟩
  have hq : (circleToHyperbola ⟨(3 / 5, 4 / 5), hp⟩ : ℝ × ℝ) = (5 / 3, 4 / 3) := by
    ext <;> simp; norm_num
  have hmem : ((5 / 3, 4 / 3) : ℝ × ℝ) ∈ unitHyperbolaRightBranch := by simp; norm_num
  have huni := (stereographic_circle_eq_hyperbola ⟨(3 / 5, 4 / 5), hp⟩).2
  rw [hq] at huni
  have hproj : projStereographic projHyperbolaPPlus xAxisForm
      (affineToProj ((5 / 3 : ℝ), (4 / 3 : ℝ))) = affineToProj (3, 0) := by
    rw [projStereographic_PPlus_xAxis]; congr 1; ext <;> norm_num
  exact ⟨hq, hmem, huni.trans hproj, hproj⟩

/-- Counterexample to `w = √(2v)` (`secant-arxiv.tex` line 217): at `θ = 0`, `u = 1`, `v = 1/2`,
`dist !₂[v, v] 0 = u / √2`, whereas `√(2 * v) = 1 ≠ u / √2`. -/
theorem erratum_line217_sqrt_two_v_counterexample :
    let θ : ℝ := 0
    let u : ℝ := sec θ + Real.tan θ
    let v : ℝ := u / 2
    u = 1 ∧ v = 1 / 2 ∧
    dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = u / Real.sqrt 2 ∧
    v * Real.sqrt 2 = u / Real.sqrt 2 ∧
    Real.sqrt (2 * v) ≠ u / Real.sqrt 2 := by
  have hu : sec 0 + Real.tan 0 = 1 := by simp
  have hv : (sec 0 + Real.tan 0) / 2 = 1 / 2 := by rw [hu]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdist : dist !₂[(sec 0 + Real.tan 0) / 2, (sec 0 + Real.tan 0) / 2]
      (0 : EuclideanSpace ℝ (Fin 2)) = (sec 0 + Real.tan 0) / Real.sqrt 2 := by
    rw [hu, (dist_diag_zero (1 / 2)).2 (by norm_num)]; field_simp; linarith
  have hw : (sec 0 + Real.tan 0) / 2 * Real.sqrt 2 = (sec 0 + Real.tan 0) / Real.sqrt 2 := by
    rw [hu]; field_simp; linarith
  have hne : Real.sqrt (2 * ((sec 0 + Real.tan 0) / 2)) ≠
      (sec 0 + Real.tan 0) / Real.sqrt 2 := by
    rw [hu]; intro heq
    have h1 : (1 : ℝ) = 1 / Real.sqrt 2 := by
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one] at heq; exact heq
    have h2 : Real.sqrt 2 = 1 := by field_simp at h1; exact h1
    have h3 : (2 : ℝ) = 1 := by rw [← hsq, h2, one_pow]
    norm_num at h3
  exact ⟨hu, hv, hdist, hw, hne⟩

/-- Sharp repaired formula for line 217 using `w = v * √2 = u / √2` when `u ≠ 0`. -/
theorem erratum_line217_repaired_w_formula {u : ℝ} (hu : u ≠ 0) :
    let v : ℝ := u / 2
    let w : ℝ := v * Real.sqrt 2
    hyperbolaParamPoint u ∈ unitHyperbolaSet ∧
    w = u / Real.sqrt 2 ∧
    dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = |w| ∧
    (0 ≤ u → dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = w) ∧
    hyperbolaParamPoint u =
      ((2 * w ^ 2 + 1) / (2 * Real.sqrt 2 * w),
       (2 * w ^ 2 - 1) / (2 * Real.sqrt 2 * w)) := by
  intro v w
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hw_eq : w = u / Real.sqrt 2 := by dsimp [w, v]; field_simp; linarith
  have hdist : dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = |w| := by
    rw [(dist_diag_zero v).1, show |v| * Real.sqrt 2 = |v * Real.sqrt 2| by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]]
  have hdist_pos : 0 ≤ u → dist !₂[v, v] (0 : EuclideanSpace ℝ (Fin 2)) = w := fun hu0 => by
    have hw0 : 0 ≤ w := by dsimp [w, v]; positivity
    rw [hdist, abs_of_nonneg hw0]
  have hparam : hyperbolaParamPoint u =
      ((2 * w ^ 2 + 1) / (2 * Real.sqrt 2 * w),
       (2 * w ^ 2 - 1) / (2 * Real.sqrt 2 * w)) := by
    rw [← hyperbolaParamPoint_mul_sqrt_two w, hw_eq, div_mul_cancel₀ _ (by positivity)]
  exact ⟨hyperbolaParamPoint_mem_unitHyperbolaSet hu, hw_eq, hdist, hdist_pos, hparam⟩

/-- Counterexample and repair for the coordinate-order typo `(0, s)` on line 170. -/
theorem erratum_line170_intercept_point :
    (∀ s : ℝ, ((0, s) : ℝ × ℝ).2 = 0 ↔ s = 0) ∧
    (∀ s : ℝ, affineToProj (0, s) ∈ (LinearMap.ker xAxisForm).projectivization ↔ s = 0) ∧
    projStereographic projPointD xAxisForm (affineToProj (1, 0)) = affineToProj (1, 0) ∧
    affineToProj (0, 1) ≠ affineToProj (1, 0) ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → x ≠ 0 → y ≠ 1 →
      let s := x / (1 - y)
      (s, 0).2 = 0 ∧
      affineToProj (s, 0) ∈ (LinearMap.ker xAxisForm).projectivization ∧
      projStereographic projPointD xAxisForm (affineToProj (x, y)) = affineToProj (s, 0) ∧
      (y - 1) / x = -1 / s) := by
  refine ⟨fun _ => Iff.rfl, fun s => ?_,
    by simpa using projStereographic_D_xAxis_aux (x := 1) (y := 0) (by norm_num), ?_, ?_⟩
  · rw [affineToProj_eq_mk, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
      xAxisForm_apply]; simp
  · intro h; exact zero_ne_one (congrArg Prod.fst (affineToProj_injective h))
  · intro x y _ hx hy s
    have hy1 : 1 - y ≠ 0 := fun h0 => hy (by linarith)
    refine ⟨rfl, ?_, projStereographic_D_xAxis_aux hy, ?_⟩
    · rw [affineToProj_eq_mk, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
        xAxisForm_apply]; simp
    · dsimp [s]; field_simp [hx, hy1]; ring

end Papers.arxiv_2204_11187
