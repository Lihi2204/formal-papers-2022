module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.LambDipole.Radius

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Explicit QGSW Lamb Dipole Profile and PDE Verification

Explicit QGSW Lamb dipole stream function `Ψ_L` (`lambStreamFun`), vorticity `ω_L`
(`lambVorticity`), radial profile (`lambRadialProfile`), and mass-to-impulse ratio `ϱ(λ)`
(`lambVarRho`), together with:
1. `W`-scaling, `x₂`-odd symmetry, boundary vanishing on `∂Π`, positivity on `Π = {x | 0 < x₁}`,
   exact vorticity support characterization `0 < ω_L(x) ↔ ‖x‖ < a(λ)` on `Π`, and exponential decay
   at infinity.
2. Global `C²` regularity of `lambStreamFun lam W` on `ℝ² = EuclideanSpace ℝ (Fin 2)` and the exact
   semilinear PDE identity `-Δ Ψ_L + Ψ_L = ω_L` on `Π`.
3. `L¹` and `L²` integrability of `lambVorticity lam W` on `Π`, strict positivity of its integral
   and impulse `I_Π(ω_L)`, and positivity `0 < lambVarRho lam`.

## Main declarations

* `Papers.«arxiv-2206.02174».lambCoeffA`, `Papers.«arxiv-2206.02174».lambRadialProfile`,
  `Papers.«arxiv-2206.02174».lambStreamFun`, `Papers.«arxiv-2206.02174».lambVorticity`,
  `Papers.«arxiv-2206.02174».lambVarRho`:
  explicit Lamb dipole profile and parameters `(1.7)` (`\label{1.8}`).
* `Papers.«arxiv-2206.02174».lambStreamFun_eq_mul_one`,
  `Papers.«arxiv-2206.02174».lambVorticity_eq_mul_one`,
  `Papers.«arxiv-2206.02174».lambStreamFun_reflect`,
  `Papers.«arxiv-2206.02174».lambStreamFun_boundary_eq_zero`,
  `Papers.«arxiv-2206.02174».lambStreamFun_pos_of_pos`,
  `Papers.«arxiv-2206.02174».lambVorticity_pos_iff`,
  `Papers.«arxiv-2206.02174».tendsto_lambStreamFun_cocompact`: symmetry, scaling, support,
  positivity, and decay at infinity.
* `Papers.«arxiv-2206.02174».contDiff_lambStreamFun`,
  `Papers.«arxiv-2206.02174».neg_laplacian_add_lambStreamFun_eq_lambVorticity`: `C²` regularity on
  `ℝ²` and the exact elliptic equation `(1.6)` (`\label{1.7}`) on `Π`.
* `Papers.«arxiv-2206.02174».memLp_one_lambVorticity`,
  `Papers.«arxiv-2206.02174».memLp_two_lambVorticity`,
  `Papers.«arxiv-2206.02174».setIntegral_impulse_lambVorticity_pos`,
  `Papers.«arxiv-2206.02174».lambVarRho_pos`:
  `L¹ ∩ L²` regularity, positive impulse, and `0 < ϱ(λ)`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`):
  - Section 1.2, equations `(1.6)` (`\label{1.7}`) and `(1.7)` (`\label{1.8}`):
    `Papers.«arxiv-2206.02174».lambCoeffA`,
    `Papers.«arxiv-2206.02174».lambRadialProfile`, `Papers.«arxiv-2206.02174».lambStreamFun`,
    `Papers.«arxiv-2206.02174».lambVorticity`, `Papers.«arxiv-2206.02174».contDiff_lambStreamFun`,
    `Papers.«arxiv-2206.02174».neg_laplacian_add_lambStreamFun_eq_lambVorticity`.
  - Section 2 (`\label{sec1.5}`, Proposition `2.1` / `\label{thm1.2}`) and Section 3
    (`\label{sect2}`, line 665): `Papers.«arxiv-2206.02174».lambVarRho`,
    `Papers.«arxiv-2206.02174».setIntegral_impulse_lambVorticity_pos`,
    `Papers.«arxiv-2206.02174».lambVarRho_pos`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02174

private lemma contDiff_besselJ_one : ContDiff ℝ ∞ (Real.besselJ 1) := by
  simpa using Real.contDiff_besselJ_int 1

/-! ### Definitions, scaling, symmetry, positivity, and support of `Ψ_L` and `ω_L` -/

/-- Interior Bessel amplitude `A_L(λ, W) = -(W a) / ((λ - 1) J₁(√(λ - 1) a))` of the QGSW Lamb
dipole stream function, with `a = lambRadius lam`. -/
def lambCoeffA (lam W : ℝ) : ℝ :=
  -(W * lambRadius lam) / ((lam - 1) * Real.besselJ 1 (Real.sqrt (lam - 1) * lambRadius lam))

/-- Unfolds `Papers.«arxiv-2206.02174».lambCoeffA`. -/
lemma lambCoeffA_def (lam W : ℝ) :
    lambCoeffA lam W = -(W * lambRadius lam) /
      ((lam - 1) * Real.besselJ 1 (Real.sqrt (lam - 1) * lambRadius lam)) := rfl

/-- Radial profile `r ↦ (A_L J₁(√(λ - 1) r) + W λ / (λ - 1) r)` (`r ≤ a`) and
`(W a / K₁(a)) K₁(r)` (`r > a`) of the QGSW Lamb dipole stream function (`a = lambRadius lam`). -/
def lambRadialProfile (lam W r : ℝ) : ℝ :=
  if r ≤ lambRadius lam then
    lambCoeffA lam W * Real.besselJ 1 (Real.sqrt (lam - 1) * r) + (W * lam / (lam - 1)) * r
  else
    (W * lambRadius lam / Real.besselK 1 (lambRadius lam)) * Real.besselK 1 r

/-- Unfolds `Papers.«arxiv-2206.02174».lambRadialProfile`. -/
lemma lambRadialProfile_def (lam W r : ℝ) :
    lambRadialProfile lam W r =
      if r ≤ lambRadius lam then
        lambCoeffA lam W * Real.besselJ 1 (Real.sqrt (lam - 1) * r) + (W * lam / (lam - 1)) * r
      else
        (W * lambRadius lam / Real.besselK 1 (lambRadius lam)) * Real.besselK 1 r := rfl

/-- Explicit QGSW Lamb dipole stream function `Ψ_L` on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def lambStreamFun (lam W : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = 0 then 0 else lambRadialProfile lam W ‖x‖ * (x 1 / ‖x‖)

/-- Unfolds `Papers.«arxiv-2206.02174».lambStreamFun`. -/
lemma lambStreamFun_def (lam W : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lambStreamFun lam W x =
      if x = 0 then 0 else lambRadialProfile lam W ‖x‖ * (x 1 / ‖x‖) := rfl

/-- Explicit QGSW Lamb dipole potential vorticity `ω_L(x) = λ (Ψ_L(x) - W x₂)_+` on `ℝ²`. -/
def lambVorticity (lam W : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam * max (lambStreamFun lam W x - W * x 1) 0

/-- Unfolds `Papers.«arxiv-2206.02174».lambVorticity`. -/
lemma lambVorticity_def (lam W : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lambVorticity lam W x = lam * max (lambStreamFun lam W x - W * x 1) 0 := rfl

/-- Mass-to-impulse ratio `ϱ(λ) = ∫_Π ω_L^{λ,1} dx / ∫_Π x₂ ω_L^{λ,1} dx`. -/
def lambVarRho (lam : ℝ) : ℝ :=
  (∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, lambVorticity lam 1 x) /
    (∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, x 1 * lambVorticity lam 1 x)

/-- Unfolds `Papers.«arxiv-2206.02174».lambVarRho`. -/
lemma lambVarRho_def (lam : ℝ) :
    lambVarRho lam =
      (∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, lambVorticity lam 1 x) /
        (∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, x 1 * lambVorticity lam 1 x) := rfl

/-- Linear scaling in `W` for `lambCoeffA`. -/
theorem lambCoeffA_eq_mul_one (lam W : ℝ) : lambCoeffA lam W = W * lambCoeffA lam 1 := by
  rw [lambCoeffA_def, lambCoeffA_def]
  ring

/-- Linear scaling in `W` for `lambRadialProfile`. -/
theorem lambRadialProfile_eq_mul_one (lam W r : ℝ) :
    lambRadialProfile lam W r = W * lambRadialProfile lam 1 r := by
  rw [lambRadialProfile_def, lambRadialProfile_def, lambCoeffA_eq_mul_one]
  split_ifs <;> ring

/-- Linear scaling in `W` for `lambStreamFun`. -/
theorem lambStreamFun_eq_mul_one (lam W : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lambStreamFun lam W x = W * lambStreamFun lam 1 x := by
  rw [lambStreamFun_def, lambStreamFun_def, lambRadialProfile_eq_mul_one]
  split_ifs <;> ring

/-- Positive homogeneity in `W ≥ 0` for `lambVorticity`. -/
theorem lambVorticity_eq_mul_one (lam : ℝ) {W : ℝ} (hW : 0 ≤ W) (x : EuclideanSpace ℝ (Fin 2)) :
    lambVorticity lam W x = W * lambVorticity lam 1 x := by
  rw [lambVorticity_def, lambVorticity_def, lambStreamFun_eq_mul_one]
  have hmax : max (W * (lambStreamFun lam 1 x - 1 * x 1)) (W * 0) =
      W * max (lambStreamFun lam 1 x - 1 * x 1) 0 := (mul_max_of_nonneg _ _ hW).symm
  rw [show W * lambStreamFun lam 1 x - W * x 1 = W * (lambStreamFun lam 1 x - 1 * x 1) by ring,
    show (0 : ℝ) = W * 0 from (mul_zero W).symm, hmax, mul_zero]
  ring

/-- Value at the origin: `lambStreamFun lam W 0 = 0`. -/
@[simp, grind =]
theorem lambStreamFun_zero (lam W : ℝ) : lambStreamFun lam W 0 = 0 := by
  simp [lambStreamFun_def]

/-- Value at the origin: `lambRadialProfile lam W 0 = 0`. -/
@[simp, grind =]
theorem lambRadialProfile_zero (lam W : ℝ) : lambRadialProfile lam W 0 = 0 := by
  rw [lambRadialProfile_def]
  split_ifs
  · simp
  · have hK0 : Real.besselK 1 0 = 0 := by
      rw [Real.besselK_def]
      exact MeasureTheory.integral_undef (by
        have h := Real.not_besselKIntegrable_of_nonpos 1 le_rfl
        rwa [Real.besselKIntegrable_def] at h)
    simp [hK0]

/-- Value at `r = lambRadius lam`: for `1 < lam`,
`lambRadialProfile lam W (lambRadius lam) = W * lambRadius lam`. -/
@[simp, grind =]
theorem lambRadialProfile_lambRadius {lam : ℝ} (hlam : 1 < lam) (W : ℝ) :
    lambRadialProfile lam W (lambRadius lam) = W * lambRadius lam := by
  simp only [lambRadialProfile_def, le_rfl, ↓reduceIte, lambCoeffA_def]
  have hlam1 : lam - 1 ≠ 0 := by linarith
  set J1 := Real.besselJ 1 (Real.sqrt (lam - 1) * lambRadius lam)
  have hJ : J1 ≠ 0 := besselJ_one_lambRadius_ne_zero hlam
  change -(W * lambRadius lam) / ((lam - 1) * J1) * J1 + W * lam / (lam - 1) * lambRadius lam =
    W * lambRadius lam
  field_simp [hlam1, hJ]
  ring

/-- Odd symmetry in `x₂`: `lambStreamFun lam W (x₁, -x₂) = -lambStreamFun lam W (x₁, x₂)`. -/
theorem lambStreamFun_reflect (lam W : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    lambStreamFun lam W (WithLp.toLp 2 ![x 0, -x 1]) = -lambStreamFun lam W x := by
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, -x 1]
  have hnorm : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [y]
  have hy1 : y 1 = -x 1 := rfl
  have hzero_iff : y = 0 ↔ x = 0 := by
    rw [← norm_eq_zero, ← norm_eq_zero (a := x), hnorm]
  rw [lambStreamFun_def, lambStreamFun_def]
  split_ifs with hy0 hx0 hx0
  · rw [neg_zero]
  · exact absurd (hzero_iff.mp hy0) hx0
  · exact absurd (hzero_iff.mpr hx0) hy0
  · rw [hnorm, hy1]; ring

/-- Boundary vanishing on `∂Π`: if `x 1 = 0`, then `lambStreamFun lam W x = 0`. -/
theorem lambStreamFun_boundary_eq_zero (lam W : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    lambStreamFun lam W x = 0 := by
  rw [lambStreamFun_def]
  split_ifs
  · rfl
  · simp [hx]

/-- Strict positivity of `lambCoeffA lam W` for `1 < lam` and `0 < W`. -/
theorem lambCoeffA_pos {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) : 0 < lambCoeffA lam W := by
  rw [lambCoeffA_def]
  have ha := lambRadius_pos hlam
  have hJ := besselJ_one_lambRadius_neg hlam
  have hnum : -(W * lambRadius lam) < 0 := neg_lt_zero.mpr (mul_pos hW ha)
  have hden : (lam - 1) * Real.besselJ 1 (Real.sqrt (lam - 1) * lambRadius lam) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hJ
  exact div_pos_of_neg_of_neg hnum hden

/-- On `(0, lambRadius lam)`, `W * r < lambRadialProfile lam W r`. -/
theorem lambRadialProfile_gt_mul_of_lt {lam W r : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    (hr0 : 0 < r) (hra : r < lambRadius lam) : W * r < lambRadialProfile lam W r := by
  set a := lambRadius lam
  set k := Real.sqrt (lam - 1)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hj21 : k * a < Real.besselJNatZero 2 1 :=
    (lt_div_iff₀' hk_pos).mp (lambRadius_mem_Ioo hlam).2
  have hJ1a : Real.besselJ 1 (k * a) < 0 := besselJ_one_lambRadius_neg hlam
  have hmono := strictAntiOn_besselJ_one_div
    ⟨mul_pos hk_pos hr0, ((mul_lt_mul_of_pos_left hra hk_pos).trans hj21).le⟩
    ⟨mul_pos hk_pos (lambRadius_pos hlam), hj21.le⟩ (mul_lt_mul_of_pos_left hra hk_pos)
  have hdiv : Real.besselJ 1 (k * a) / a < Real.besselJ 1 (k * r) / r := by
    have h1 := mul_lt_mul_of_pos_left hmono hk_pos
    field_simp [hk_pos.ne'] at h1 ⊢
    simpa [mul_comm] using h1
  have hJ_lt : a * Real.besselJ 1 (k * r) / Real.besselJ 1 (k * a) < r := by
    have h2 : Real.besselJ 1 (k * a) * (r / a) < Real.besselJ 1 (k * r) := by
      have h := (lt_div_iff₀ hr0).mp hdiv
      linarith [show Real.besselJ 1 (k * a) / a * r = Real.besselJ 1 (k * a) * (r / a) by ring]
    rw [div_lt_iff_of_neg hJ1a]
    nlinarith [(lambRadius_pos hlam).ne', div_mul_cancel₀ r (lambRadius_pos hlam).ne']
  rw [lambRadialProfile_def]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hra.le h]
  have hlam1 : 0 < lam - 1 := by linarith
  set J1a := Real.besselJ 1 (k * a)
  set J1r := Real.besselJ 1 (k * r)
  have hdiff : lambCoeffA lam W * J1r + (W * lam / (lam - 1)) * r - W * r =
      (W / (lam - 1)) * (r - a * J1r / J1a) := by
    rw [lambCoeffA_def]
    change -(W * a) / ((lam - 1) * J1a) * J1r + W * lam / (lam - 1) * r - W * r =
      W / (lam - 1) * (r - a * J1r / J1a)
    field_simp [hlam1.ne', hJ1a.ne]
    ring
  have hpos_rhs : 0 < (W / (lam - 1)) * (r - a * J1r / J1a) :=
    mul_pos (div_pos hW hlam1) (sub_pos.mpr hJ_lt)
  linarith

/-- On `(lambRadius lam, ∞)`, `lambRadialProfile lam W r < W * r`. -/
theorem lambRadialProfile_lt_mul_of_gt {lam W r : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    (hra : lambRadius lam < r) : lambRadialProfile lam W r < W * r := by
  set a := lambRadius lam
  have ha_pos : 0 < a := lambRadius_pos hlam
  have hr_pos : 0 < r := ha_pos.trans hra
  have hKa : 0 < Real.besselK 1 a := Real.besselK_pos 1 ha_pos
  have hmono : Real.besselK 1 r / r < Real.besselK 1 a / a :=
    strictAntiOn_besselK_one_div ha_pos hr_pos hra
  have hlt1 : (a / Real.besselK 1 a) * Real.besselK 1 r < r := by
    rw [div_lt_div_iff₀ hr_pos ha_pos] at hmono
    rw [div_mul_eq_mul_div, div_lt_iff₀ hKa]
    linarith
  rw [lambRadialProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hra.not_ge]
  have hmul : W * ((a / Real.besselK 1 a) * Real.besselK 1 r) < W * r :=
    mul_lt_mul_of_pos_left hlt1 hW
  linarith [show W * a / Real.besselK 1 a * Real.besselK 1 r =
    W * (a / Real.besselK 1 a * Real.besselK 1 r) by ring]

/-- Strict positivity `0 < lambRadialProfile lam W r` for all `r > 0` (`1 < λ`, `0 < W`). -/
theorem lambRadialProfile_pos {lam W r : ℝ} (hlam : 1 < lam) (hW : 0 < W) (hr : 0 < r) :
    0 < lambRadialProfile lam W r := by
  rcases lt_trichotomy r (lambRadius lam) with hlt | rfl | hgt
  · exact (mul_pos hW hr).trans (lambRadialProfile_gt_mul_of_lt hlam hW hr hlt)
  · rw [lambRadialProfile_lambRadius hlam]; exact mul_pos hW hr
  · simp only [lambRadialProfile_def, hgt.not_ge, ↓reduceIte]
    exact mul_pos (div_pos (mul_pos hW (lambRadius_pos hlam))
        (Real.besselK_pos 1 (lambRadius_pos hlam))) (Real.besselK_pos 1 hr)

/-- Strict positivity of `lambStreamFun lam W` on `Π = {x | 0 < x 1}`. -/
theorem lambStreamFun_pos_of_pos {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) : 0 < lambStreamFun lam W x := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  simp only [lambStreamFun_def, hx0, ↓reduceIte]
  exact mul_pos (lambRadialProfile_pos hlam hW (norm_pos_iff.mpr hx0))
    (div_pos hx (norm_pos_iff.mpr hx0))

/-- On `Π`, `W * x 1 < lambStreamFun lam W x ↔ ‖x‖ < lambRadius lam`. -/
theorem lambStreamFun_sub_mul_pos_iff {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) :
    W * x 1 < lambStreamFun lam W x ↔ ‖x‖ < lambRadius lam := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  simp only [lambStreamFun_def, hx0, ↓reduceIte]
  have hmul : W * x 1 = (W * ‖x‖) * (x 1 / ‖x‖) := by
    field_simp [hnorm.ne']
  rw [hmul, mul_lt_mul_iff_left₀ (div_pos hx hnorm)]
  constructor
  · intro hlt
    by_contra! hge
    rcases hge.eq_or_lt with heq | hgt
    · rw [← heq, lambRadialProfile_lambRadius hlam] at hlt
      exact lt_irrefl _ hlt
    · exact (lambRadialProfile_lt_mul_of_gt hlam hW hgt).not_gt hlt
  · exact lambRadialProfile_gt_mul_of_lt hlam hW hnorm

/-- Exact vorticity support characterization on `Π`: for `0 < x 1`,
`0 < lambVorticity lam W x ↔ ‖x‖ < lambRadius lam`. -/
theorem lambVorticity_pos_iff {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) :
    0 < lambVorticity lam W x ↔ ‖x‖ < lambRadius lam := by
  rw [lambVorticity_def, mul_pos_iff_of_pos_left (by linarith), lt_max_iff, sub_pos,
    or_iff_left (lt_irrefl 0), lambStreamFun_sub_mul_pos_iff hlam hW hx]

/-- On `{x | 0 ≤ x 1}`, `lambVorticity lam W x = 0` outside the open disk `‖x‖ < lambRadius lam`. -/
theorem lambVorticity_eq_zero_of_le {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 1) (hnorm : lambRadius lam ≤ ‖x‖) :
    lambVorticity lam W x = 0 := by
  rcases hx.eq_or_lt with hx0 | hxpos
  · rw [lambVorticity_def, lambStreamFun_boundary_eq_zero lam W hx0.symm, hx0.symm]
    simp
  · have hnot : ¬ (0 < lambVorticity lam W x) := by
      rw [lambVorticity_pos_iff hlam hW hxpos]
      exact hnorm.not_gt
    have hnn : 0 ≤ lambVorticity lam W x := by
      rw [lambVorticity_def]
      exact mul_nonneg (by linarith) (le_max_right _ _)
    exact le_antisymm (not_lt.mp hnot) hnn

/-! ### Decay at infinity -/

/-- Exponential decay bound for `lambStreamFun lam W` on `ℝ²`. -/
theorem exists_abs_lambStreamFun_le_exp {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2), |lambStreamFun lam W x| ≤ C * Real.exp (-‖x‖) := by
  set a := lambRadius lam
  have ha : 0 < a := lambRadius_pos hlam
  have hKa : 0 < Real.besselK 1 a := Real.besselK_pos 1 ha
  set k := Real.sqrt (lam - 1)
  have hk : 0 < k := Real.sqrt_pos.mpr (by linarith)
  set C_in := (lambCoeffA lam W * 1 + (W * lam / (lam - 1)) * a) * Real.exp a
  set C_out := (W * a / Real.besselK 1 a) * Real.sqrt (2 * Real.pi / a) * Real.exp (1 / (2 * a))
  refine ⟨max C_in C_out + 1, by
    have h1 : 0 < C_out := by positivity
    positivity, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp only [lambStreamFun_zero, abs_zero, norm_zero, neg_zero, Real.exp_zero, mul_one]
    have h1 : 0 < C_out := by positivity
    positivity
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsin_le : |x 1 / ‖x‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm_pos, div_le_one hnorm_pos]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have hpsi_le : |lambStreamFun lam W x| ≤ |lambRadialProfile lam W ‖x‖| := by
    simp only [lambStreamFun_def, hx0, ↓reduceIte, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hsin_le
  by_cases hle : ‖x‖ ≤ a
  · have hrad_nn : 0 ≤ lambRadialProfile lam W ‖x‖ :=
      (lambRadialProfile_pos hlam hW hnorm_pos).le
    have hA : 0 < lambCoeffA lam W := lambCoeffA_pos hlam hW
    have hrad_le : lambRadialProfile lam W ‖x‖ ≤
        lambCoeffA lam W * 1 + (W * lam / (lam - 1)) * a := by
      rw [lambRadialProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      have hJ : Real.besselJ 1 (k * ‖x‖) ≤ 1 := by
        simpa using (Real.abs_besselJ_int_le_one 1 (k * ‖x‖)).trans' (le_abs_self _)
      have hcoef : 0 ≤ W * lam / (lam - 1) := by positivity
      nlinarith
    have hexp : 1 ≤ Real.exp a * Real.exp (-‖x‖) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    have hM_nn : 0 ≤ lambCoeffA lam W * 1 + (W * lam / (lam - 1)) * a := by positivity
    calc |lambStreamFun lam W x|
        ≤ lambRadialProfile lam W ‖x‖ := by rwa [abs_of_nonneg hrad_nn] at hpsi_le
      _ ≤ (lambCoeffA lam W * 1 + (W * lam / (lam - 1)) * a) * 1 := by rw [mul_one]; exact hrad_le
      _ ≤ (lambCoeffA lam W * 1 + (W * lam / (lam - 1)) * a) * (Real.exp a * Real.exp (-‖x‖)) :=
          mul_le_mul_of_nonneg_left hexp hM_nn
      _ = C_in * Real.exp (-‖x‖) := by dsimp [C_in]; ring
      _ ≤ (max C_in C_out + 1) * Real.exp (-‖x‖) := by
          gcongr
          linarith [le_max_left C_in C_out]
  · push Not at hle
    have hK_le := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 1 hnorm_pos
    have hsqrt_le : Real.sqrt (2 * Real.pi / ‖x‖) ≤ Real.sqrt (2 * Real.pi / a) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) ha hle.le)
    have hexp_le : Real.exp (-‖x‖ + 1 ^ 2 / (2 * ‖x‖)) ≤
        Real.exp (1 / (2 * a)) * Real.exp (-‖x‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hinv : 1 / (2 * ‖x‖) ≤ 1 / (2 * a) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
    have hK_bd : Real.besselK 1 ‖x‖ ≤
        Real.sqrt (2 * Real.pi / a) * Real.exp (1 / (2 * a)) * Real.exp (-‖x‖) := by
      calc Real.besselK 1 ‖x‖
          ≤ Real.sqrt (2 * Real.pi / ‖x‖) * Real.exp (-‖x‖ + 1 ^ 2 / (2 * ‖x‖)) := hK_le
        _ ≤ Real.sqrt (2 * Real.pi / a) * (Real.exp (1 / (2 * a)) * Real.exp (-‖x‖)) :=
            mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * Real.pi / a) * Real.exp (1 / (2 * a)) * Real.exp (-‖x‖) := by ring
    have hrad_nn : 0 ≤ lambRadialProfile lam W ‖x‖ :=
      (lambRadialProfile_pos hlam hW hnorm_pos).le
    rw [abs_of_nonneg hrad_nn] at hpsi_le
    rw [lambRadialProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hle.not_ge] at hpsi_le
    have hC0 : 0 < W * a / Real.besselK 1 a := by positivity
    calc |lambStreamFun lam W x|
        ≤ (W * a / Real.besselK 1 a) * Real.besselK 1 ‖x‖ := hpsi_le
      _ ≤ (W * a / Real.besselK 1 a) *
            (Real.sqrt (2 * Real.pi / a) * Real.exp (1 / (2 * a)) * Real.exp (-‖x‖)) :=
          mul_le_mul_of_nonneg_left hK_bd hC0.le
      _ = C_out * Real.exp (-‖x‖) := by dsimp [C_out]; ring
      _ ≤ (max C_in C_out + 1) * Real.exp (-‖x‖) := by
          gcongr
          linarith [le_max_right C_in C_out]

/-- Decay at infinity: `lambStreamFun lam W x → 0` as `‖x‖ → ∞` (`cocompact`). -/
theorem tendsto_lambStreamFun_cocompact {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    Tendsto (lambStreamFun lam W) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_lambStreamFun_le_exp hlam hW
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ C * Real.exp (-‖x‖))
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2)))).const_mul C
    simpa only [mul_zero, Function.comp_def] using h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun x ↦ by simpa [Real.norm_eq_abs] using hbd x) hlim

/-! ### `C²` regularity of `lambStreamFun` and the exact PDE `(1.6)` (`\label{1.7}`) -/

/-- `C²` regularity of `lambRadialProfile lam W` on `(0, ∞)`. -/
theorem contDiffOn_lambRadialProfile_Ioi {lam W : ℝ} (hlam : 1 < lam) :
    ContDiffOn ℝ 2 (lambRadialProfile lam W) (Ioi 0) := by
  set a := lambRadius lam
  set k := Real.sqrt (lam - 1)
  have ha : 0 < a := lambRadius_pos hlam
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk_sq : k ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hlam1 : lam - 1 ≠ 0 := by linarith
  have hJ : Real.besselJ 1 (k * a) ≠ 0 := besselJ_one_lambRadius_ne_zero hlam
  have hKa : Real.besselK 1 a ≠ 0 := (Real.besselK_pos 1 ha).ne'
  let f₁ : ℝ → ℝ := fun r ↦ lambCoeffA lam W * Real.besselJ 1 (k * r) + (W * lam / (lam - 1)) * r
  let f₂ : ℝ → ℝ := fun r ↦ (W * a / Real.besselK 1 a) * Real.besselK 1 r
  have hf₁_cd : ContDiffOn ℝ 2 f₁ (Ioi 0) := by
    have hcd : ContDiff ℝ ∞ f₁ :=
      (contDiff_const.mul (contDiff_besselJ_one.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul contDiff_id)
    exact (hcd.of_le (by norm_num)).contDiffOn
  have hf₂_cd : ContDiffOn ℝ 2 f₂ (Ioi 0) :=
    (contDiffOn_const.mul (Real.contDiffOn_besselK_Ioi 1)).of_le (by norm_num)
  have hf₁_d1 (r : ℝ) : HasDerivAt f₁
      (lambCoeffA lam W * k * deriv (Real.besselJ 1) (k * r) + W * lam / (lam - 1)) r := by
    have hJ' : HasDerivAt (fun x ↦ Real.besselJ 1 (k * x))
        (k * deriv (Real.besselJ 1) (k * r)) r := by
      have h := (contDiff_besselJ_one.differentiable (by simp) (k * r)).hasDerivAt.comp r
        ((hasDerivAt_id' r).const_mul k)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)).congr_deriv (by ring)
    exact ((hJ'.const_mul (lambCoeffA lam W)).add
      ((hasDerivAt_id' r).const_mul (W * lam / (lam - 1)))).congr_deriv (by ring)
  have hf₁_d2 (r : ℝ) : HasDerivAt (deriv f₁)
      (lambCoeffA lam W * k ^ 2 * deriv (deriv (Real.besselJ 1)) (k * r)) r := by
    rw [show deriv f₁ = fun x ↦
        lambCoeffA lam W * k * deriv (Real.besselJ 1) (k * x) + W * lam / (lam - 1) from
      funext fun x ↦ (hf₁_d1 x).deriv]
    have hJ'' : HasDerivAt (fun x ↦ deriv (Real.besselJ 1) (k * x))
        (k * deriv (deriv (Real.besselJ 1)) (k * r)) r := by
      have hd_cd : ContDiff ℝ 2 (deriv (Real.besselJ 1)) :=
        (contDiff_besselJ_one.of_le (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ ∞)).deriv'
      have h := (hd_cd.differentiable (by norm_num) (k * r)).hasDerivAt.comp r
        ((hasDerivAt_id' r).const_mul k)
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)).congr_deriv (by ring)
    exact ((hJ''.const_mul (lambCoeffA lam W * k)).add_const _).congr_deriv (by ring)
  have hf₂_d1 {r : ℝ} (hr : 0 < r) : HasDerivAt f₂
      ((W * a / Real.besselK 1 a) * deriv (Real.besselK 1) r) r :=
    ((Real.hasDerivAt_besselK 1 hr).differentiableAt.hasDerivAt).const_mul _
  have hf₂_d2 {r : ℝ} (hr : 0 < r) : HasDerivAt (deriv f₂)
      ((W * a / Real.besselK 1 a) * deriv (deriv (Real.besselK 1)) r) r := by
    have hev : deriv f₂ =ᶠ[𝓝 r] fun x ↦ (W * a / Real.besselK 1 a) * deriv (Real.besselK 1) x := by
      filter_upwards [eventually_gt_nhds hr] with x hx; exact (hf₂_d1 hx).deriv
    have hK'' : HasDerivAt (deriv (Real.besselK 1)) (deriv (deriv (Real.besselK 1)) r) r :=
      ((((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds hr)).derivWithin
        (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
    exact (hK''.const_mul _).congr_of_eventuallyEq hev
  have h0 : f₁ a = f₂ a := by
    dsimp only [f₁, f₂]; rw [lambCoeffA_def]
    set J1 := Real.besselJ 1 (k * a)
    set K1 := Real.besselK 1 a
    change -(W * a) / ((lam - 1) * J1) * J1 + W * lam / (lam - 1) * a = W * a / K1 * K1
    field_simp [hlam1, hJ, hKa]; ring
  have h1 : deriv f₁ a = deriv f₂ a := by
    rw [(hf₁_d1 a).deriv, (hf₂_d1 ha).deriv, lambCoeffA_def]
    have hmatch := lambMatchingLHS_lambRadius hlam
    rw [lambMatchingLHS_def] at hmatch
    set dJ := deriv (Real.besselJ 1) (k * a)
    set J1 := Real.besselJ 1 (k * a)
    set dK := deriv (Real.besselK 1) a
    set K1 := Real.besselK 1 a
    change -(W * a) / ((lam - 1) * J1) * k * dJ + W * lam / (lam - 1) = W * a / K1 * dK
    have hm : a * (dK / K1 + k⁻¹ * dJ / J1) = lam / (lam - 1) := hmatch
    field_simp [ha.ne', hk_pos.ne', hlam1, hJ, hKa] at hm ⊢
    rw [← hk_sq] at hm ⊢
    have hmul : k * (-(W * a * k * dJ * K1) + W * lam * J1 * K1 - W * a * dK * k ^ 2 * J1) = 0 := by
      linear_combination -(W * hm)
    have h0' := (mul_eq_zero.mp hmul).resolve_left hk_pos.ne'
    linarith
  have h2 : deriv (deriv f₁) a = deriv (deriv f₂) a := by
    have hodeJ := Real.sq_mul_deriv_deriv_besselJ_int_add 1 (k * a)
    simp only [Int.cast_one, one_pow] at hodeJ
    have hode1 : a ^ 2 * deriv (deriv f₁) a + a * deriv f₁ a - (a ^ 2 + 1) * f₁ a = 0 := by
      rw [(hf₁_d2 a).deriv, (hf₁_d1 a).deriv]
      dsimp only [f₁]; rw [lambCoeffA_def]
      set ddJ := deriv (deriv (Real.besselJ 1)) (k * a)
      set dJ := deriv (Real.besselJ 1) (k * a)
      set J1 := Real.besselJ 1 (k * a)
      change a ^ 2 * (-(W * a) / ((lam - 1) * J1) * k ^ 2 * ddJ) +
          a * (-(W * a) / ((lam - 1) * J1) * k * dJ + W * lam / (lam - 1)) -
          (a ^ 2 + 1) * (-(W * a) / ((lam - 1) * J1) * J1 + W * lam / (lam - 1) * a) = 0
      field_simp [hlam1, hJ]
      have hodeJ' : k ^ 2 * a ^ 2 * ddJ + k * a * dJ + (k ^ 2 * a ^ 2 - 1) * J1 = 0 := by
        linear_combination hodeJ
      linear_combination -(W * a * hodeJ') + (W * a ^ 3 * J1) * hk_sq
    have hodeK := Real.sq_mul_deriv_deriv_besselK_sub 1 ha
    simp only [one_pow] at hodeK
    have hode2 : a ^ 2 * deriv (deriv f₂) a + a * deriv f₂ a - (a ^ 2 + 1) * f₂ a = 0 := by
      rw [(hf₂_d2 ha).deriv, (hf₂_d1 ha).deriv]
      dsimp only [f₂]; linear_combination (W * a / Real.besselK 1 a) * hodeK
    have hdiff : a ^ 2 * (deriv (deriv f₁) a - deriv (deriv f₂) a) = 0 := by
      linear_combination hode1 - hode2 + (a ^ 2 + 1) * h0 - a * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 2 ha.ne'))
  exact contDiffOn_piecewise_two hf₁_cd hf₂_cd ha h0 h1 h2

private lemma lambStreamFun_eq_sinMode_on_ball {lam W : ℝ} (hlam : 1 < lam)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ lambRadius lam) :
    lambStreamFun lam W x =
      lambCoeffA lam W * Real.unitDiskBesselSinMode 1 (Real.sqrt (lam - 1)) x +
        (W * lam / (lam - 1)) * x 1 := by
  set k := Real.sqrt (lam - 1)
  by_cases hx0 : x = 0
  · subst hx0
    simp [lambStreamFun_zero, Real.unitDiskBesselSinMode_zero_point]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hJred : Real.besselJ 1 (k * ‖x‖) =
        ‖x‖ * (k / 2 * Real.besselJReduced 1 (k ^ 2 * (x 0 ^ 2 + x 1 ^ 2))) := by
      have h := Real.besselJ_natCast_eq_pow_mul_besselJReduced 1 (k * ‖x‖)
      simp only [Nat.cast_one, pow_one] at h
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      rw [h, ← hsq, mul_pow]
      ring
    simp only [lambStreamFun_def, hx0, ↓reduceIte, lambRadialProfile_def, hx,
      Real.unitDiskBesselSinMode_def]
    have him : ((⟨x 0, x 1⟩ : ℂ) ^ 1).im = x 1 := by simp
    rw [pow_one, him, hJred]
    field_simp [hnorm_pos.ne']

/-- Global `C²` regularity of `lambStreamFun lam W` on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_lambStreamFun {lam W : ℝ} (hlam : 1 < lam) :
    ContDiff ℝ 2 (lambStreamFun lam W) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hball : ‖x‖ < lambRadius lam
  · have hev : lambStreamFun lam W =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦
        lambCoeffA lam W * Real.unitDiskBesselSinMode 1 (Real.sqrt (lam - 1)) y +
          (W * lam / (lam - 1)) * y 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hball)] with y hy
      exact lambStreamFun_eq_sinMode_on_ball hlam (mem_ball_zero_iff.mp hy).le
    have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        lambCoeffA lam W * Real.unitDiskBesselSinMode 1 (Real.sqrt (lam - 1)) y +
          (W * lam / (lam - 1)) * y 1) :=
      ((contDiff_const.mul (Real.contDiff_unitDiskBesselSinMode 1 (Real.sqrt (lam - 1)))).of_le
        (by norm_num)).add
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff (n := 2)))
    exact hcd.contDiffAt.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := fun h ↦ by
      have ha := lambRadius_pos hlam
      simp [h] at hball
      linarith
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hev : lambStreamFun lam W =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin 2) ↦
        lambRadialProfile lam W ‖y‖ * (y 1 / ‖y‖) := by
      filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
      simp only [lambStreamFun_def, hy, ↓reduceIte]
    have hrad : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ lambRadialProfile lam W ‖y‖) x :=
      ((contDiffOn_lambRadialProfile_Ioi hlam).contDiffAt (isOpen_Ioi.mem_nhds hnorm_pos)).comp x
        (contDiffAt_norm ℝ hx0)
    have hang : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / ‖y‖) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffAt).div
        (contDiffAt_norm ℝ hx0) hnorm_pos.ne'
    exact (hrad.mul hang).congr_of_eventuallyEq hev

/-- Continuity of `lambVorticity lam W` on `ℝ²`. -/
@[fun_prop]
theorem continuous_lambVorticity {lam W : ℝ} (hlam : 1 < lam) :
    Continuous (lambVorticity lam W) := by
  have h1 : Continuous (lambStreamFun lam W) := (contDiff_lambStreamFun hlam).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ W * x 1) :=
    continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact continuous_const.mul ((h1.sub h2).max continuous_const)

private lemma hasGradientAt_norm_euclid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt (norm : EuclideanSpace ℝ (Fin 2) → ℝ) (‖x‖⁻¹ • x) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖x‖)) (‖x‖ ^ 2) := by
    simpa [Real.sqrt_sq hnorm_pos.le] using Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x)) x := hsqrt.comp_hasFDerivAt x hsq
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (‖y‖ ^ 2)) = norm := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp [hnorm_pos.ne']

private lemma laplacian_norm_euclid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1 / ‖x‖ := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp_fun : (norm : EuclideanSpace ℝ (Fin 2) → ℝ) =
      Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 := by
    ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (‖x‖ ^ 2) :=
    contDiffAt_id.sqrt (pow_ne_zero 2 hnorm_pos.ne')
  have hsq_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hgrad_sq : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    ext v
    simp [two_smul]
  have hΔsq : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4 := by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hd1 : deriv Real.sqrt (‖x‖ ^ 2) = 1 / (2 * ‖x‖) := by
    have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')).deriv
    simpa [Real.sqrt_sq hnorm_pos.le] using h
  have hd2 : deriv (deriv Real.sqrt) (‖x‖ ^ 2) = -(1 / (4 * ‖x‖ ^ 3)) := by
    have hev : deriv Real.sqrt =ᶠ[𝓝 (‖x‖ ^ 2)] fun s : ℝ ↦ (2 * Real.sqrt s)⁻¹ := by
      filter_upwards [Ioi_mem_nhds (sq_pos_of_pos hnorm_pos)] with s (hs : 0 < s)
      rw [(Real.hasDerivAt_sqrt hs.ne').deriv, one_div]
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) (1 / ‖x‖) (‖x‖ ^ 2) := by
      have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_pos.ne')).const_mul 2
      refine h.congr_deriv ?_
      rw [Real.sqrt_sq hnorm_pos.le]
      field_simp [hnorm_pos.ne']
    have hinv := h1.inv (mul_ne_zero two_ne_zero
      (by rw [Real.sqrt_sq hnorm_pos.le]; exact hnorm_pos.ne'))
    rw [(hinv.congr_of_eventuallyEq hev).deriv, Real.sqrt_sq hnorm_pos.le]
    field_simp [hnorm_pos.ne']
    ring
  have hlap := hsqrt_cd.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) hsq_cd
  conv_lhs => rw [hcomp_fun]
  rw [hlap, hd1, hd2, hgrad_sq, hΔsq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  field_simp [hnorm_pos.ne']
  ring

private lemma laplacian_besselK_div_mode {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 * (Real.besselK 1 ‖y‖ / ‖y‖)) x =
      x 1 * (Real.besselK 1 ‖x‖ / ‖x‖) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let g : ℝ → ℝ := fun r ↦ Real.besselK 1 r / r
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
  have hg_cd : ContDiffOn ℝ 2 g (Ioi 0) :=
    ((Real.contDiffOn_besselK_Ioi 1).of_le (by norm_num)).div contDiffOn_id
      fun r (hr0 : 0 < r) ↦ hr0.ne'
  have hg_at : ContDiffAt ℝ 2 g ‖x‖ := hg_cd.contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hnorm_cd : ContDiffAt ℝ 2 (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
    contDiffAt_norm ℝ hx
  have hh_cd : ContDiffAt ℝ 2 h x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffAt
  have hΔh : Δ h x = 0 := by
    have hL : fderiv ℝ h = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :=
      funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.fderiv
    simp [TauCeti.laplacian_eq_traceL, hL]
  have hgrad_h : ∇ h x = EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ) := by
    refine HasGradientAt.gradient ?_
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ)) =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hgrad_g : ∇ (g ∘ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) x =
      (deriv g ‖x‖ * ‖x‖⁻¹) • x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hg1 : HasDerivAt g (deriv g ‖x‖) ‖x‖ :=
      (hg_at.differentiableAt (by norm_num)).hasDerivAt
    have hcomp := hg1.comp_hasFDerivAt x (hasGradientAt_norm_euclid hx).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [smul_smul, mul_comm]
  have hΔg : Δ (g ∘ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) x =
      deriv (deriv g) ‖x‖ + deriv g ‖x‖ / ‖x‖ := by
    rw [hg_at.laplacian_comp hnorm_cd, (hasGradientAt_norm_euclid hx).gradient, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne', one_pow, mul_one,
      laplacian_norm_euclid hx, mul_one_div]
  have hK_ode : deriv (deriv g) ‖x‖ + 3 * deriv g ‖x‖ / ‖x‖ = g ‖x‖ := by
    have hK_d1 : ∀ r > 0, HasDerivAt (fun s ↦ s * g s) (g r + r * deriv g r) r := fun r hr0 ↦ by
      have hg_r := ((hg_cd.contDiffAt (isOpen_Ioi.mem_nhds hr0)).differentiableAt
        (by norm_num)).hasDerivAt
      exact ((hasDerivAt_id' r).mul hg_r).congr_deriv (by ring)
    have hK1 : deriv (Real.besselK 1) ‖x‖ = g ‖x‖ + ‖x‖ * deriv g ‖x‖ := by
      have hev : Real.besselK 1 =ᶠ[𝓝 ‖x‖] fun s ↦ s * g s := by
        filter_upwards [eventually_gt_nhds hr] with s hs
        simp [g, mul_div_cancel₀ _ hs.ne']
      exact ((hK_d1 ‖x‖ hr).congr_of_eventuallyEq hev).deriv
    have hK2 : deriv (deriv (Real.besselK 1)) ‖x‖ =
        2 * deriv g ‖x‖ + ‖x‖ * deriv (deriv g) ‖x‖ := by
      have hev : deriv (Real.besselK 1) =ᶠ[𝓝 ‖x‖] fun s ↦ g s + s * deriv g s := by
        filter_upwards [eventually_gt_nhds hr] with s hs
        have hev_s : Real.besselK 1 =ᶠ[𝓝 s] fun t ↦ t * g t := by
          filter_upwards [eventually_gt_nhds hs] with t ht
          simp [g, mul_div_cancel₀ _ ht.ne']
        exact ((hK_d1 s hs).congr_of_eventuallyEq hev_s).deriv
      have hg' := (hg_at.differentiableAt (by norm_num)).hasDerivAt
      have hg'' := ((hg_at.derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt
      have hcomb := (hg'.add ((hasDerivAt_id' ‖x‖).mul hg'')).congr_of_eventuallyEq hev
      exact hcomb.deriv.trans (by ring)
    have hode := Real.sq_mul_deriv_deriv_besselK_sub 1 hr
    simp only [one_pow] at hode
    rw [hK2, hK1] at hode
    have hKg : Real.besselK 1 ‖x‖ = ‖x‖ * g ‖x‖ := by simp [g, mul_div_cancel₀ _ hr.ne']
    rw [hKg] at hode
    have hfac : ‖x‖ ^ 2 * (‖x‖ * deriv (deriv g) ‖x‖ + 3 * deriv g ‖x‖ - ‖x‖ * g ‖x‖) = 0 := by
      linear_combination hode
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hr.ne')
    field_simp [hr.ne']
    linarith
  have hmul := hh_cd.laplacian_fun_mul (hg_at.comp x hnorm_cd)
  change Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 * (Real.besselK 1 ‖y‖ / ‖y‖)) x =
      h x * Δ (g ∘ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) x +
        2 * ⟪∇ h x, ∇ (g ∘ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) x⟫ +
        (g ∘ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) x * Δ h x at hmul
  rw [hmul, hΔh, mul_zero, add_zero, hgrad_h, hgrad_g, real_inner_smul_right,
    EuclideanSpace.inner_single_left, hΔg]
  simp only [map_one, one_mul, h]
  change x 1 * (deriv (deriv g) ‖x‖ + deriv g ‖x‖ / ‖x‖) + 2 * (deriv g ‖x‖ * ‖x‖⁻¹ * x 1) =
    x 1 * g ‖x‖
  rw [← hK_ode]
  field_simp [hr.ne']
  ring

/-- Semilinear screened-Poisson PDE for the QGSW Lamb dipole stream function on the upper
half-plane `Π`: for `1 < lam`, `0 < W`, and `0 < x 1`,
`-Δ (lambStreamFun lam W) x + lambStreamFun lam W x = lambVorticity lam W x`. -/
theorem neg_laplacian_add_lambStreamFun_eq_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) :
    -Δ (lambStreamFun lam W) x + lambStreamFun lam W x = lambVorticity lam W x := by
  set a := lambRadius lam
  set k := Real.sqrt (lam - 1)
  have hk_sq : k ^ 2 = lam - 1 := Real.sq_sqrt (by linarith)
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ < a →
      -Δ (lambStreamFun lam W) y + lambStreamFun lam W y =
        lam * (lambStreamFun lam W y - W * y 1) := by
    intro y hy
    have hev : lambStreamFun lam W =ᶠ[𝓝 y] fun z : EuclideanSpace ℝ (Fin 2) ↦
        lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k z +
          (W * lam / (lam - 1)) * z 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
      exact lambStreamFun_eq_sinMode_on_ball hlam (mem_ball_zero_iff.mp hz).le
    have h1_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦
        lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k z) :=
      (contDiff_const.mul (Real.contDiff_unitDiskBesselSinMode 1 k)).of_le (by norm_num)
    have h2_cd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (W * lam / (lam - 1)) * z 1) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff (n := 2))
    have hΔ2 : Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (W * lam / (lam - 1)) * z 1) y = 0 := by
      have hL : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (W * lam / (lam - 1)) * z 1) =
          fun _ ↦ (W * lam / (lam - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :=
        funext fun _ ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.const_mul _).fderiv
      simp [TauCeti.laplacian_eq_traceL, hL]
    have hΔ_sin : Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k z) y =
        -k ^ 2 * (lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k y) := by
      rw [show (fun z ↦ lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k z) =
          lambCoeffA lam W • Real.unitDiskBesselSinMode 1 k from rfl,
        InnerProductSpace.laplacian_smul _
          ((Real.contDiff_unitDiskBesselSinMode 1 k).contDiffAt.of_le (by norm_num)),
        Real.laplacian_unitDiskBesselSinMode]
      simp only [smul_eq_mul]
      ring
    have hlap_add := h1_cd.contDiffAt.laplacian_add h2_cd.contDiffAt (x := y)
    rw [InnerProductSpace.laplacian_congr_nhds hev |>.eq_of_nhds,
      show (fun z : EuclideanSpace ℝ (Fin 2) ↦
          lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k z + (W * lam / (lam - 1)) * z 1) =
        (fun z ↦ lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k z) +
          (fun z ↦ (W * lam / (lam - 1)) * z 1) from rfl,
      hlap_add, hΔ_sin, hΔ2, add_zero, lambStreamFun_eq_sinMode_on_ball hlam hy.le]
    have hlam1 : lam - 1 ≠ 0 := by linarith
    field_simp [hlam1]
    linear_combination (lambCoeffA lam W * Real.unitDiskBesselSinMode 1 k y * (lam - 1)) * hk_sq
  have houter : ∀ y : EuclideanSpace ℝ (Fin 2), a < ‖y‖ →
      -Δ (lambStreamFun lam W) y + lambStreamFun lam W y = 0 := by
    intro y hy
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp ((lambRadius_pos hlam).trans hy).ne'
    have hKa : Real.besselK 1 a ≠ 0 := (Real.besselK_pos 1 (lambRadius_pos hlam)).ne'
    have hev : lambStreamFun lam W =ᶠ[𝓝 y] fun z : EuclideanSpace ℝ (Fin 2) ↦
        (W * a / Real.besselK 1 a) * (z 1 * (Real.besselK 1 ‖z‖ / ‖z‖)) := by
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | a < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hy] with z (hz : a < ‖z‖)
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((lambRadius_pos hlam).trans hz).ne'
      rw [lambStreamFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz0,
        lambRadialProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz.not_ge]
      ring
    have hmode_cd : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * (Real.besselK 1 ‖z‖ / ‖z‖)) y := by
      have hg_cd : ContDiffOn ℝ 2 (fun r ↦ Real.besselK 1 r / r) (Ioi 0) :=
        ((Real.contDiffOn_besselK_Ioi 1).of_le (by norm_num)).div contDiffOn_id
          fun r (hr0 : 0 < r) ↦ hr0.ne'
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.contDiffAt).mul
        ((hg_cd.contDiffAt (isOpen_Ioi.mem_nhds ((lambRadius_pos hlam).trans hy))).comp y
          (contDiffAt_norm ℝ hy0))
    have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (W * a / Real.besselK 1 a) * (z 1 * (Real.besselK 1 ‖z‖ / ‖z‖))) =
        (W * a / Real.besselK 1 a) •
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * (Real.besselK 1 ‖z‖ / ‖z‖)) := rfl
    rw [InnerProductSpace.laplacian_congr_nhds hev |>.eq_of_nhds, hsmul,
      InnerProductSpace.laplacian_smul _ hmode_cd, laplacian_besselK_div_mode hy0, hev.eq_of_nhds]
    simp only [smul_eq_mul]
    ring
  rcases lt_trichotomy ‖x‖ a with hlt | heq | hgt
  · rw [hinner x hlt, lambVorticity_def, max_eq_left
      (sub_nonneg.mpr ((lambStreamFun_sub_mul_pos_iff hlam hW hx).mpr hlt).le)]
  · have hcontL : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -Δ (lambStreamFun lam W) y + lambStreamFun lam W y) :=
      ((contDiff_lambStreamFun hlam).continuous_laplacian.neg).add
        (contDiff_lambStreamFun hlam).continuous
    have hcontR : Continuous (lambVorticity lam W) := continuous_lambVorticity hlam
    let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • x
    have hseq_tend : Tendsto seq atTop (𝓝 x) := by
      have hc : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [one_smul] using hc.smul (tendsto_const_nhds (x := x))
    have hseq_eq (n : ℕ) :
        -Δ (lambStreamFun lam W) (seq n) + lambStreamFun lam W (seq n) =
          lambVorticity lam W (seq n) := by
      have hs_gt : 1 < 1 + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right 1 (by positivity)
      have ha_pos : 0 < a := lambRadius_pos hlam
      have hnorm_gt : a < ‖seq n‖ := by
        dsimp only [seq]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), heq]
        exact lt_mul_of_one_lt_left ha_pos hs_gt
      have hseq_x1 : 0 < seq n 1 := by
        dsimp only [seq]
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_pos (by positivity) hx
      rw [houter (seq n) hnorm_gt,
        (lambVorticity_eq_zero_of_le hlam hW hseq_x1.le hnorm_gt.le).symm]
    exact tendsto_nhds_unique (hcontL.continuousAt.tendsto.comp hseq_tend)
      ((hcontR.continuousAt.tendsto.comp hseq_tend).congr fun n ↦ (hseq_eq n).symm)
  · rw [houter x hgt, lambVorticity_eq_zero_of_le hlam hW hx.le hgt.le]

/-! ### `L¹` and `L²` regularity, positive impulse, and `0 < lambVarRho lam` -/

private lemma memLp_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) (p : ENNReal) :
    MemLp (lambVorticity lam W) p (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}) := by
  set a := lambRadius lam
  set K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 a
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := K.indicator (lambVorticity lam W)
  have hcont : Continuous (lambVorticity lam W) := continuous_lambVorticity hlam
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) a).exists_bound_of_continuousOn
      hcont.continuousOn
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a)
      Set.support_indicator_subset
  have hg_meas : AEStronglyMeasurable g volume :=
    (hcont.aestronglyMeasurable.indicator measurableSet_closedBall)
  have hg_bound : ∀ᵐ x ∂volume, ‖g x‖ ≤ max C 0 := Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ K
    · simp only [g, Set.indicator_of_mem hx]
      exact (hC x hx).trans (le_max_left C 0)
    · simp only [g, Set.indicator_of_notMem hx, norm_zero]
      exact le_max_right C 0
  have hg_lp : MemLp g p volume := hg_supp.memLp_of_bound hg_meas (max C 0) hg_bound
  have hg_res : MemLp g p (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}) :=
    hg_lp.mono_measure Measure.restrict_le_self
  have hae :
      g =ᵐ[volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}] lambVorticity lam W := by
    refine ae_restrict_of_forall_mem (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).measurableSet fun x hx ↦ ?_
    dsimp only [g]
    by_cases hxK : x ∈ K
    · exact Set.indicator_of_mem hxK _
    · rw [Set.indicator_of_notMem hxK]
      have hnot : a < ‖x‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hxK
      exact (lambVorticity_eq_zero_of_le hlam hW hx.le hnot.le).symm
  exact hg_res.ae_eq hae

/-- `lambVorticity lam W ∈ L¹(Π)` for `1 < λ` and `0 < W`. -/
theorem memLp_one_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    MemLp (lambVorticity lam W) 1 (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}) :=
  memLp_lambVorticity hlam hW 1

/-- `lambVorticity lam W ∈ L²(Π)` for `1 < λ` and `0 < W`. -/
theorem memLp_two_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    MemLp (lambVorticity lam W) 2 (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}) :=
  memLp_lambVorticity hlam hW 2

/-- Integrability of `lambVorticity lam W` on `Π = {x | 0 < x 1}`. -/
theorem integrableOn_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    IntegrableOn (lambVorticity lam W) {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
  memLp_one_iff_integrable.mp (memLp_one_lambVorticity hlam hW)

/-- Integrability of the impulse density `x ↦ x₁ * lambVorticity lam W x` on `Π = {x | 0 < x 1}`. -/
theorem integrableOn_impulse_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 * lambVorticity lam W x)
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
  set a := lambRadius lam
  have hint : Integrable (lambVorticity lam W)
      (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}) :=
    integrableOn_lambVorticity hlam hW
  have hmul : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) a).indicator (fun y ↦ y 1) x) *
        lambVorticity lam W x)
      (volume.restrict {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}) := by
    refine hint.bdd_mul (c := a)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.aestronglyMeasurable.indicator
        measurableSet_closedBall) ?_
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hxK : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) a
    · rw [Set.indicator_of_mem hxK]
      have hle : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
      have hnorm : ‖x‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hxK
      simpa [Real.norm_eq_abs] using hle.trans hnorm
    · rw [Set.indicator_of_notMem hxK, norm_zero]
      exact (lambRadius_pos hlam).le
  refine hmul.congr ?_
  refine ae_restrict_of_forall_mem (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).measurableSet fun x hx ↦ ?_
  by_cases hxK : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) a
  · simp [Set.indicator_of_mem hxK]
  · have hnot : a < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxK
    simp [Set.indicator_of_notMem hxK, lambVorticity_eq_zero_of_le hlam hW hx.le hnot.le]

private lemma setIntegral_upperHalfPlane_pos_of_vorticity_witness {lam W : ℝ} (hlam : 1 < lam)
    (hW : 0 < W) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cont : Continuous f)
    (hf_int : IntegrableOn f {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1})
    (hf_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 1 → 0 ≤ f x)
    (hf_pos : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < x 1 → 0 < lambVorticity lam W x → 0 < f x) :
    0 < ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, f x := by
  set Hset : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
  have hH_open : IsOpen Hset :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hH_open.measurableSet hf_nn) hf_int]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, lambRadius lam / 2]
  have hx₀_pos : 0 < x₀ 1 := half_pos (lambRadius_pos hlam)
  have hx₀_norm : ‖x₀‖ < lambRadius lam := by
    have hsq : ‖x₀‖ ^ 2 = (lambRadius lam / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x₀, abs_of_pos (lambRadius_pos hlam)]
    have hnn : ‖x₀‖ = lambRadius lam / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg x₀), hsq, Real.sqrt_sq (half_pos (lambRadius_pos hlam)).le]
    exact hnn ▸ half_lt_self (lambRadius_pos hlam)
  have hx₀_mem : x₀ ∈ Hset ∩ f ⁻¹' Ioi 0 :=
    ⟨hx₀_pos, hf_pos x₀ hx₀_pos ((lambVorticity_pos_iff hlam hW hx₀_pos).mpr hx₀_norm)⟩
  have hU_open : IsOpen (Hset ∩ f ⁻¹' Ioi 0) := hH_open.inter (isOpen_Ioi.preimage hf_cont)
  exact (hU_open.measure_pos volume ⟨x₀, hx₀_mem⟩).trans_le
    (measure_mono fun x hx ↦ ⟨hx.2.ne', hx.1⟩)

/-- Strict positivity of `∫_Π lambVorticity lam W x` for `1 < λ` and `0 < W`. -/
theorem setIntegral_lambVorticity_pos {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    0 < ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, lambVorticity lam W x :=
  setIntegral_upperHalfPlane_pos_of_vorticity_witness hlam hW (continuous_lambVorticity hlam)
    (integrableOn_lambVorticity hlam hW)
    (fun _ _ ↦ mul_nonneg (by linarith) (le_max_right _ _)) (fun _ _ h ↦ h)

/-- Strict positivity of the impulse `I_Π(ω_L) = ∫_Π x₂ * ω_L(x) dx > 0` for `1 < λ` and `0 < W`. -/
theorem setIntegral_impulse_lambVorticity_pos {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    0 < ∫ x in {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}, x 1 * lambVorticity lam W x :=
  setIntegral_upperHalfPlane_pos_of_vorticity_witness hlam hW
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.mul (continuous_lambVorticity hlam))
    (integrableOn_impulse_lambVorticity hlam hW)
    (fun _ hx ↦ mul_nonneg hx.le (mul_nonneg (by linarith) (le_max_right _ _)))
    (fun _ hx hv ↦ mul_pos hx hv)

/-- Strict positivity `0 < lambVarRho lam` for `1 < λ`. -/
theorem lambVarRho_pos {lam : ℝ} (hlam : 1 < lam) : 0 < lambVarRho lam := by
  rw [lambVarRho_def]
  exact div_pos (setIntegral_lambVorticity_pos hlam zero_lt_one)
    (setIntegral_impulse_lambVorticity_pos hlam zero_lt_one)

end Papers.arxiv_2206_02174

end
