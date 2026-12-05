module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Cole, Stuart J. Hall, Rachael
   Pirie, "Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian",
   arXiv:2201.04230 (v1), https://arxiv.org/abs/2201.04230. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.Euclidean.BallIntersection
public import PaperLib.Geometry.MinimalSurface.Weierstrass.GaussMap
public import PaperLib.Geometry.MinimalSurface.Weierstrass.Mobius

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Stereographic Projection, Two-Atom Map, and `SO(3)`–`SU(2)` Rotation Action

Section 2.3 of Daniel J. Cole, Stuart J. Hall, and Rachael Pirie, *Riemannian Geometry and
Molecular Surfaces I: Spectrum of the Laplacian* (`arXiv:2201.04230v1`), using standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): `stereoProj` / `stereoProjInv`, repaired
`Phi2A` (with literal counterexample `Phi2ALiteral`), `rotMatrix` and `lem:rot_lem` (`rotMobius`
with unsquared counterexample and sharp squared `iff` repair), skew metric pullback, and the
`(D₁, D₂)` algebraic denominator factorization.
-/

public section
namespace Papers.arxiv_2201_04230
open Filter Function Matrix WithLp WeierstrassMinimalSurface ParametricSurface
open scoped ComplexConjugate Matrix RealInnerProductSpace Topology
noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
private lemma one_add_norm_sq_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity
private lemma one_add_norm_sq_ne (z : ℂ) : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity

/-! ### 1. Stereographic projection, truncated spheres, and Euclidean–complex bridge -/
section Stereographic
/-- Stereographic projection `φ_r : ℂ → ℝ³` onto the sphere of radius `r` at `0`. -/
def stereoProj (r : ℝ) (z : ℂ) : ℝ³ := r • weierstrassNormal z
theorem stereoProj_def (r : ℝ) (z : ℂ) : stereoProj r z = r • weierstrassNormal z := by rfl
@[simp, grind =] theorem stereoProj_apply_zero (r : ℝ) (z : ℂ) :
    stereoProj r z 0 = 2 * r * z.re / (1 + ‖z‖ ^ 2) := by
  rw [stereoProj_def, PiLp.smul_apply, smul_eq_mul, weierstrassNormal_apply_zero]; ring
@[simp, grind =] theorem stereoProj_apply_one (r : ℝ) (z : ℂ) :
    stereoProj r z 1 = 2 * r * z.im / (1 + ‖z‖ ^ 2) := by
  rw [stereoProj_def, PiLp.smul_apply, smul_eq_mul, weierstrassNormal_apply_one]; ring
@[simp, grind =] theorem stereoProj_apply_two (r : ℝ) (z : ℂ) :
    stereoProj r z 2 = r * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) := by
  rw [stereoProj_def, PiLp.smul_apply, smul_eq_mul, weierstrassNormal_apply_two]; ring
theorem norm_stereoProj {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖stereoProj r z‖ = r := by
  rw [stereoProj_def, norm_smul, Real.norm_of_nonneg hr, norm_weierstrassNormal, mul_one]
theorem stereoProj_mem_sphere {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    stereoProj r z ∈ Metric.sphere (0 : ℝ³) r := by
  rw [Metric.mem_sphere, dist_zero_right, norm_stereoProj hr z]
theorem stereoProj_ne_northPole {r : ℝ} (hr : 0 < r) (z : ℂ) :
    stereoProj r z ≠ toLp 2 ![0, 0, r] := fun h ↦ by
  have h2 : r * (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = r := by
    simpa [stereoProj_apply_two] using congrArg (fun x : ℝ³ ↦ x 2) h
  rw [div_eq_iff (one_add_norm_sq_ne z)] at h2; nlinarith

/-- Inverse stereographic projection `φ_r⁻¹ : ℝ³ → ℂ` from the punctured sphere of radius `r`. -/
def stereoProjInv (r : ℝ) (x : ℝ³) : ℂ := ⟨x 0 / (r - x 2), x 1 / (r - x 2)⟩
theorem stereoProjInv_def (r : ℝ) (x : ℝ³) :
    stereoProjInv r x = ⟨x 0 / (r - x 2), x 1 / (r - x 2)⟩ := by rfl
@[simp, grind =] theorem stereoProjInv_re (r : ℝ) (x : ℝ³) :
    (stereoProjInv r x).re = x 0 / (r - x 2) := by rfl
@[simp, grind =] theorem stereoProjInv_im (r : ℝ) (x : ℝ³) :
    (stereoProjInv r x).im = x 1 / (r - x 2) := by rfl
@[simp, grind =] theorem stereoProjInv_stereoProj {r : ℝ} (hr : 0 < r) (z : ℂ) :
    stereoProjInv r (stereoProj r z) = z := by
  have hden := one_add_norm_sq_ne z
  have hsub : r - stereoProj r z 2 = 2 * r / (1 + ‖z‖ ^ 2) := by
    rw [stereoProj_apply_two]; field_simp [hden]; ring
  apply Complex.ext <;> simp only [stereoProjInv_re, stereoProjInv_im,
    stereoProj_apply_zero, stereoProj_apply_one, hsub] <;> field_simp [hden, hr.ne']
theorem stereoProj_stereoProjInv {r : ℝ} (hr : 0 < r) {x : ℝ³}
    (hx : x ∈ Metric.sphere (0 : ℝ³) r \ {toLp 2 ![0, 0, r]}) :
    stereoProj r (stereoProjInv r x) = x := by
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
    have h1 : inner ℝ x x = r ^ 2 := by
      rw [real_inner_self_eq_norm_sq, show ‖x‖ = r by
        simpa [Metric.mem_sphere, dist_zero_right] using hx.1]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h1; simpa [sq] using h1
  have hr_sub : r - x 2 ≠ 0 := fun hsub ↦ hx.2 (by
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext k; fin_cases k <;> simp [hx0, hx1, show x 2 = r by linarith])
  have hw_sq : 1 + ‖stereoProjInv r x‖ ^ 2 = 2 * r / (r - x 2) := by
    rw [norm_sq_eq, stereoProjInv_re, stereoProjInv_im]
    field_simp [hr_sub]; linear_combination hx_sq
  ext k; fin_cases k <;> dsimp
  · rw [stereoProj_apply_zero, stereoProjInv_re, hw_sq]; field_simp [hr.ne', hr_sub]
  · rw [stereoProj_apply_one, stereoProjInv_im, hw_sq]; field_simp [hr.ne', hr_sub]
  · rw [stereoProj_apply_two, hw_sq, show ‖stereoProjInv r x‖ ^ 2 = 2 * r / (r - x 2) - 1 by
      linarith]; field_simp [hr.ne', hr_sub]; ring
theorem range_stereoProj {r : ℝ} (hr : 0 < r) :
    Set.range (stereoProj r) = Metric.sphere (0 : ℝ³) r \ {toLp 2 ![0, 0, r]} := by
  ext x; refine ⟨?_, fun hx ↦ ⟨stereoProjInv r x, stereoProj_stereoProjInv hr hx⟩⟩
  rintro ⟨z, rfl⟩; exact ⟨stereoProj_mem_sphere hr.le z, stereoProj_ne_northPole hr z⟩
theorem stereoProj_injective {r : ℝ} (hr : 0 < r) : Injective (stereoProj r) := fun _ _ h ↦ by
  simpa [stereoProjInv_stereoProj hr] using congrArg (stereoProjInv r) h

/-- Truncated sphere characterization (lower cap `x₃ ≤ h`). -/
theorem stereoProj_two_le_iff {r h : ℝ} (hh_hi : h < r) (z : ℂ) :
    stereoProj r z 2 ≤ h ↔ ‖z‖ ^ 2 ≤ (r + h) / (r - h) := by
  rw [stereoProj_apply_two, div_le_iff₀ (one_add_norm_sq_pos z), le_div_iff₀ (sub_pos.mpr hh_hi)]
  constructor <;> intro <;> linarith
theorem stereoProj_two_le_iff_norm_le_sqrt {r h : ℝ} (hh_lo : -r < h) (hh_hi : h < r) (z : ℂ) :
    stereoProj r z 2 ≤ h ↔ ‖z‖ ≤ Real.sqrt ((r + h) / (r - h)) := by
  rw [stereoProj_two_le_iff hh_hi,
    Real.le_sqrt (norm_nonneg z) (div_nonneg (by linarith) (sub_pos.mpr hh_hi).le)]

/-- Truncated sphere characterization (upper cap `h ≤ x₃`). -/
theorem le_stereoProj_two_iff {r h : ℝ} (hh_hi : h < r) (z : ℂ) :
    h ≤ stereoProj r z 2 ↔ (r + h) / (r - h) ≤ ‖z‖ ^ 2 := by
  rw [stereoProj_apply_two, le_div_iff₀ (one_add_norm_sq_pos z), div_le_iff₀ (sub_pos.mpr hh_hi)]
  constructor <;> intro <;> linarith
theorem le_stereoProj_two_iff_sqrt_le_norm {r h : ℝ} (hh_hi : h < r) (z : ℂ) :
    h ≤ stereoProj r z 2 ↔ Real.sqrt ((r + h) / (r - h)) ≤ ‖z‖ := by
  rw [le_stereoProj_two_iff hh_hi, Real.sqrt_le_iff]
  exact ⟨fun hle ↦ ⟨norm_nonneg z, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩

/-- Identification `EuclideanSpace ℝ (Fin 2) → ℂ`, `p ↦ p 0 + i p 1`. -/
def ofEucl2 (p : ℝ²) : ℂ := ⟨p 0, p 1⟩
theorem ofEucl2_def (p : ℝ²) : ofEucl2 p = ⟨p 0, p 1⟩ := by rfl
@[simp, grind =] theorem ofEucl2_re (p : ℝ²) : (ofEucl2 p).re = p 0 := by rfl
@[simp, grind =] theorem ofEucl2_im (p : ℝ²) : (ofEucl2 p).im = p 1 := by rfl
/-- Identification `ℂ → EuclideanSpace ℝ (Fin 2)`, `z ↦ (Re z, Im z)`. -/
def toEucl2 (z : ℂ) : ℝ² := toLp 2 ![z.re, z.im]
theorem toEucl2_def (z : ℂ) : toEucl2 z = toLp 2 ![z.re, z.im] := by rfl
@[simp, grind =] theorem toEucl2_apply_zero (z : ℂ) : toEucl2 z 0 = z.re := by rfl
@[simp, grind =] theorem toEucl2_apply_one (z : ℂ) : toEucl2 z 1 = z.im := by rfl
@[simp, grind =] theorem ofEucl2_toEucl2 (z : ℂ) : ofEucl2 (toEucl2 z) = z := Complex.ext rfl rfl
@[simp, grind =] theorem toEucl2_ofEucl2 (p : ℝ²) : toEucl2 (ofEucl2 p) = p := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem norm_ofEucl2 (p : ℝ²) : ‖ofEucl2 p‖ = ‖p‖ :=
  complexEquivEuclidean2.symm.norm_map p
@[simp, grind =] theorem norm_toEucl2 (z : ℂ) : ‖toEucl2 z‖ = ‖z‖ :=
  complexEquivEuclidean2.norm_map z
@[simp, grind =] theorem ofEucl2_single_zero :
    ofEucl2 (EuclideanSpace.single 0 (1 : ℝ)) = 1 := complexEquivEuclidean2_symm_single_zero
@[simp, grind =] theorem ofEucl2_single_one :
    ofEucl2 (EuclideanSpace.single 1 (1 : ℝ)) = Complex.I :=
  complexEquivEuclidean2_symm_single_one
private lemma continuous_ofEucl2 : Continuous ofEucl2 := complexEquivEuclidean2.symm.continuous
private lemma firstFundForm_stereoProj_comp_of_eventuallyEq {σ : ℝ² → ℝ³} {p : ℝ²}
    (g : ℂ → ℂ) {g' : ℂ} {r : ℝ} {c : ℝ³}
    (hev : σ =ᶠ[𝓝 p] fun q ↦ stereoProj r (g (ofEucl2 q)) + c)
    (hg : HasDerivAt g g' (ofEucl2 p)) :
    firstFundForm σ p = (4 * r ^ 2 * ‖g'‖ ^ 2 / (1 + ‖g (ofEucl2 p)‖ ^ 2) ^ 2) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let e : ℝ² →L[ℝ] ℂ := complexEquivEuclidean2.symm.toContinuousLinearMap
  let z := ofEucl2 p; let u (i : Fin 2) := ofEucl2 (EuclideanSpace.single i (1 : ℝ))
  have hcomp : HasFDerivAt (fun q ↦ stereoProj r (g (ofEucl2 q)) + c)
      (r • ((fderiv ℝ weierstrassNormal (g z)).comp
        ((ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ g')).comp e))) p := by
    simp_rw [stereoProj_def]
    exact (((differentiable_weierstrassNormal (g z)).hasFDerivAt.comp p
      ((hg.hasFDerivAt.restrictScalars ℝ).comp p e.hasFDerivAt)).const_smul r).add_const c
  have htang (i : Fin 2) :
      paramTangent σ p i = r • fderiv ℝ weierstrassNormal (g z) (g' * u i) := by
    rw [paramTangent_def, hev.fderiv_eq, hcomp.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]; rfl
  ext i j
  rw [firstFundForm_apply, htang i, htang j, real_inner_smul_left, real_inner_smul_right,
    inner_fderiv_weierstrassNormal]
  have hg' : g' * star g' = ((‖g'‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj' g'
  rw [show (g' * u i) * star (g' * u j) = ((‖g'‖ ^ 2 : ℝ) : ℂ) * (u i * star (u j)) by
      rw [star_mul]; linear_combination (u i * star (u j)) * hg', Complex.re_ofReal_mul]
  fin_cases i <;> fin_cases j <;> simp [u] <;> ring
/-- First fundamental form of a translated stereographic sphere parametrization. -/
theorem firstFundForm_stereoProj_add (r : ℝ) (c : ℝ³) (p : ℝ²) :
    firstFundForm (fun q ↦ stereoProj r (ofEucl2 q) + c) p =
      (4 * r ^ 2 / (1 + ‖ofEucl2 p‖ ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := firstFundForm_stereoProj_comp_of_eventuallyEq id
    (σ := fun q ↦ stereoProj r (ofEucl2 q) + c) EventuallyEq.rfl (hasDerivAt_id (ofEucl2 p))
  rw [h]; congr 1; rw [norm_one, one_pow, mul_one, id_eq]
end Stereographic

/-! ### 2. Two-atom piecewise stereographic projection `Φ_{2A}` (erratum and repair) -/
section TwoAtom
open EuclideanGeometry (ballOverlapSignedDist₁ ballOverlapSignedDist₁_def
  ballOverlapSignedDist₂_eq_swap ballOverlapSignedDist₁_add_ballOverlapSignedDist₂
  neg_lt_ballOverlapSignedDist₁ ballOverlapSignedDist₁_lt sq_sub_ballOverlapSignedDist₁_sq_eq)
/-- Literal formula for `Φ_{2A}` placing `+ c` inside the numerator before rescaling. -/
def Phi2ALiteral (r₁ r₂ c τ R₂ : ℝ) (z : ℂ) : ℝ³ :=
  if ‖z‖ < R₂ then stereoProj r₂ z else (r₁ / (1 + ‖(τ : ℂ) * z‖ ^ 2)) •
    toLp 2 ![2 * ((τ : ℂ) * z).re, 2 * ((τ : ℂ) * z).im, ‖(τ : ℂ) * z‖ ^ 2 - 1 + c]
theorem Phi2ALiteral_def (r₁ r₂ c τ R₂ : ℝ) (z : ℂ) : Phi2ALiteral r₁ r₂ c τ R₂ z =
    if ‖z‖ < R₂ then stereoProj r₂ z else (r₁ / (1 + ‖(τ : ℂ) * z‖ ^ 2)) •
      toLp 2 ![2 * ((τ : ℂ) * z).re, 2 * ((τ : ℂ) * z).im, ‖(τ : ℂ) * z‖ ^ 2 - 1 + c] := by rfl
@[simp, grind =] theorem Phi2ALiteral_of_lt {r₁ r₂ c τ R₂ : ℝ} {z : ℂ} (hz : ‖z‖ < R₂) :
    Phi2ALiteral r₁ r₂ c τ R₂ z = stereoProj r₂ z := by
  rw [Phi2ALiteral_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
@[simp, grind =] theorem Phi2ALiteral_of_le {r₁ r₂ c τ R₂ : ℝ} {z : ℂ} (hz : R₂ ≤ ‖z‖) :
    Phi2ALiteral r₁ r₂ c τ R₂ z = (r₁ / (1 + ‖(τ : ℂ) * z‖ ^ 2)) •
      toLp 2 ![2 * ((τ : ℂ) * z).re, 2 * ((τ : ℂ) * z).im, ‖(τ : ℂ) * z‖ ^ 2 - 1 + c] := by
  rw [Phi2ALiteral_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)

/-- Height parameter `hᵢ = 2 rᵢ - |rᵢ - λᵢ|` of an intersecting sphere cap. -/
def twoAtomHeight (rᵢ rⱼ c : ℝ) : ℝ := 2 * rᵢ - |rᵢ - ballOverlapSignedDist₁ rᵢ rⱼ c|
theorem twoAtomHeight_def (rᵢ rⱼ c : ℝ) :
    twoAtomHeight rᵢ rⱼ c = 2 * rᵢ - |rᵢ - ballOverlapSignedDist₁ rᵢ rⱼ c| := by rfl
theorem twoAtomHeight_eq_add {rᵢ rⱼ c : ℝ} (hrᵢ : 0 < rᵢ) (hrⱼ : 0 < rⱼ)
    (hc₁ : |rᵢ - rⱼ| < c) (hc₂ : c < rᵢ + rⱼ) :
    twoAtomHeight rᵢ rⱼ c = rᵢ + ballOverlapSignedDist₁ rᵢ rⱼ c ∧
      0 < twoAtomHeight rᵢ rⱼ c ∧ twoAtomHeight rᵢ rⱼ c < 2 * rᵢ := by
  have hlo := neg_lt_ballOverlapSignedDist₁ hrᵢ hrⱼ hc₁
  have hhi := ballOverlapSignedDist₁_lt hc₁ hc₂
  rw [twoAtomHeight_def, abs_of_pos (sub_pos.mpr hhi)]; exact ⟨by ring, by linarith, by linarith⟩
/-- Disc cutoff radius `R₁ = √((2 r₁ - h₁) / h₁)` for the first sphere. -/
def twoAtomRadius₁ (r₁ r₂ c : ℝ) : ℝ :=
  Real.sqrt ((2 * r₁ - twoAtomHeight r₁ r₂ c) / twoAtomHeight r₁ r₂ c)
theorem twoAtomRadius₁_def (r₁ r₂ c : ℝ) : twoAtomRadius₁ r₁ r₂ c =
    Real.sqrt ((2 * r₁ - twoAtomHeight r₁ r₂ c) / twoAtomHeight r₁ r₂ c) := by rfl
/-- Disc cutoff radius `R₂ = √(h₂ / (2 r₂ - h₂))` for the second (base) sphere. -/
def twoAtomRadius₂ (r₁ r₂ c : ℝ) : ℝ :=
  Real.sqrt (twoAtomHeight r₂ r₁ c / (2 * r₂ - twoAtomHeight r₂ r₁ c))
theorem twoAtomRadius₂_def (r₁ r₂ c : ℝ) : twoAtomRadius₂ r₁ r₂ c =
    Real.sqrt (twoAtomHeight r₂ r₁ c / (2 * r₂ - twoAtomHeight r₂ r₁ c)) := by rfl
/-- Rescaling factor `τ = R₁ / R₂` matching the two cutoff circles. -/
def twoAtomScale (r₁ r₂ c : ℝ) : ℝ := twoAtomRadius₁ r₁ r₂ c / twoAtomRadius₂ r₁ r₂ c
theorem twoAtomScale_def (r₁ r₂ c : ℝ) :
    twoAtomScale r₁ r₂ c = twoAtomRadius₁ r₁ r₂ c / twoAtomRadius₂ r₁ r₂ c := by rfl
theorem twoAtomRadius₁_pos {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : |r₁ - r₂| < c) (hc₂ : c < r₁ + r₂) : 0 < twoAtomRadius₁ r₁ r₂ c := by
  obtain ⟨_, h0, h2⟩ := twoAtomHeight_eq_add hr₁ hr₂ hc₁ hc₂
  rw [twoAtomRadius₁_def]; exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h2) h0)
theorem twoAtomRadius₂_pos {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : |r₁ - r₂| < c) (hc₂ : c < r₁ + r₂) : 0 < twoAtomRadius₂ r₁ r₂ c := by
  obtain ⟨_, h0, h2⟩ := twoAtomHeight_eq_add hr₂ hr₁ (by rwa [abs_sub_comm]) (by linarith)
  rw [twoAtomRadius₂_def]; exact Real.sqrt_pos.mpr (div_pos h0 (sub_pos.mpr h2))
theorem twoAtomScale_pos {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : |r₁ - r₂| < c) (hc₂ : c < r₁ + r₂) : 0 < twoAtomScale r₁ r₂ c :=
  div_pos (twoAtomRadius₁_pos hr₁ hr₂ hc₁ hc₂) (twoAtomRadius₂_pos hr₁ hr₂ hc₁ hc₂)
theorem twoAtomRadius₁_sq {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : |r₁ - r₂| < c) (hc₂ : c < r₁ + r₂) : twoAtomRadius₁ r₁ r₂ c ^ 2 =
      (r₁ - ballOverlapSignedDist₁ r₁ r₂ c) / (r₁ + ballOverlapSignedDist₁ r₁ r₂ c) := by
  obtain ⟨heq, h0, h2⟩ := twoAtomHeight_eq_add hr₁ hr₂ hc₁ hc₂
  rw [twoAtomRadius₁_def, Real.sq_sqrt (div_pos (sub_pos.mpr h2) h0).le, heq]; ring_nf
theorem twoAtomRadius₂_sq {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : |r₁ - r₂| < c) (hc₂ : c < r₁ + r₂) : twoAtomRadius₂ r₁ r₂ c ^ 2 =
      (r₂ + ballOverlapSignedDist₁ r₂ r₁ c) / (r₂ - ballOverlapSignedDist₁ r₂ r₁ c) := by
  obtain ⟨heq, h0, h2⟩ := twoAtomHeight_eq_add hr₂ hr₁ (by rwa [abs_sub_comm]) (by linarith)
  rw [twoAtomRadius₂_def, Real.sq_sqrt (div_pos h0 (sub_pos.mpr h2)).le, heq]; ring_nf

/-- Counterexample to `Phi2ALiteral` mapping outside `Metric.sphere (toLp 2 ![0, 0, c]) r₁`. -/
theorem exists_not_mem_sphere_Phi2ALiteral :
    ∃ (r₁ r₂ c : ℝ) (z : ℂ), 0 < r₁ ∧ 0 < r₂ ∧ |r₁ - r₂| < c ∧ c < r₁ + r₂ ∧
      twoAtomRadius₂ r₁ r₂ c ≤ ‖z‖ ∧
      Phi2ALiteral r₁ r₂ c (twoAtomScale r₁ r₂ c) (twoAtomRadius₂ r₁ r₂ c) z ∉
        Metric.sphere (toLp 2 ![0, 0, c]) r₁ := by
  have hR₁ : twoAtomRadius₁ 1 1 1 = Real.sqrt (1 / 3) := by
    rw [twoAtomRadius₁_def, twoAtomHeight_def, ballOverlapSignedDist₁_def]; norm_num
  have hR₂ : twoAtomRadius₂ 1 1 1 = Real.sqrt 3 := by
    rw [twoAtomRadius₂_def, twoAtomHeight_def, ballOverlapSignedDist₁_def]; norm_num
  have hτ : twoAtomScale 1 1 1 = 1 / 3 := by
    rw [twoAtomScale_def, hR₁, hR₂, Real.sqrt_div (by norm_num), Real.sqrt_one, div_div,
      Real.mul_self_sqrt (by norm_num)]
  have hle : twoAtomRadius₂ 1 1 1 ≤ ‖(3 : ℂ)‖ := by rw [hR₂]; norm_num [Real.sqrt_le_iff]
  refine ⟨1, 1, 1, 3, one_pos, one_pos, by norm_num, by norm_num, hle, fun hmem ↦ ?_⟩
  rw [Phi2ALiteral_of_le hle, hτ, Metric.mem_sphere, dist_eq_norm] at hmem
  have hmem' : ‖((1 / 2 : ℝ) • toLp 2 ![2, 0, 1] - toLp 2 ![0, 0, 1] : ℝ³)‖ = 1 := by
    simpa [show ((1 / 3 : ℝ) : ℂ) * 3 = 1 by norm_num,
      show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hmem
  have hsq := congrArg (· ^ 2) hmem'
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at hsq
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial] at hsq; norm_num at hsq

/-- Repaired 2-atom piecewise stereographic projection `Φ_{2A} : ℂ → ℝ³`. -/
def Phi2A (r₁ r₂ c τ R₂ : ℝ) (z : ℂ) : ℝ³ :=
  if ‖z‖ < R₂ then stereoProj r₂ z else stereoProj r₁ ((τ : ℂ) * z) + toLp 2 ![0, 0, c]
theorem Phi2A_def (r₁ r₂ c τ R₂ : ℝ) (z : ℂ) : Phi2A r₁ r₂ c τ R₂ z =
    if ‖z‖ < R₂ then stereoProj r₂ z else stereoProj r₁ ((τ : ℂ) * z) + toLp 2 ![0, 0, c] := by
  rfl
@[simp, grind =] theorem Phi2A_of_lt {r₁ r₂ c τ R₂ : ℝ} {z : ℂ} (hz : ‖z‖ < R₂) :
    Phi2A r₁ r₂ c τ R₂ z = stereoProj r₂ z := by
  rw [Phi2A_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
@[simp, grind =] theorem Phi2A_of_le {r₁ r₂ c τ R₂ : ℝ} {z : ℂ} (hz : R₂ ≤ ‖z‖) :
    Phi2A r₁ r₂ c τ R₂ z = stereoProj r₁ ((τ : ℂ) * z) + toLp 2 ![0, 0, c] := by
  rw [Phi2A_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)
theorem Phi2A_mem_sphere_of_lt {r₁ r₂ c τ R₂ : ℝ} (hr₂ : 0 ≤ r₂) {z : ℂ} (hz : ‖z‖ < R₂) :
    Phi2A r₁ r₂ c τ R₂ z ∈ Metric.sphere (0 : ℝ³) r₂ := by
  rw [Phi2A_of_lt hz]; exact stereoProj_mem_sphere hr₂ z
theorem Phi2A_mem_sphere_of_le {r₁ r₂ c τ R₂ : ℝ} (hr₁ : 0 ≤ r₁) {z : ℂ} (hz : R₂ ≤ ‖z‖) :
    Phi2A r₁ r₂ c τ R₂ z ∈ Metric.sphere (toLp 2 ![0, 0, c]) r₁ := by
  rw [Phi2A_of_le hz, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right]
  exact norm_stereoProj hr₁ ((τ : ℂ) * z)
/-- Seam agreement along `‖z‖ = R₂` when `R₁, R₂, τ` arise from intersecting spheres. -/
theorem Phi2A_seam_eq {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : |r₁ - r₂| < c) (hc₂ : c < r₁ + r₂) {z : ℂ} (hz : ‖z‖ = twoAtomRadius₂ r₁ r₂ c) :
    stereoProj r₁ ((twoAtomScale r₁ r₂ c : ℂ) * z) + toLp 2 ![0, 0, c] = stereoProj r₂ z := by
  let R₁ := twoAtomRadius₁ r₁ r₂ c; let R₂ := twoAtomRadius₂ r₁ r₂ c
  let τ := twoAtomScale r₁ r₂ c
  let l₁ := ballOverlapSignedDist₁ r₁ r₂ c; let l₂ := ballOverlapSignedDist₁ r₂ r₁ c
  have hR₁_sq : R₁ ^ 2 = (r₁ - l₁) / (r₁ + l₁) := twoAtomRadius₁_sq hr₁ hr₂ hc₁ hc₂
  have hR₂_sq : R₂ ^ 2 = (r₂ + l₂) / (r₂ - l₂) := twoAtomRadius₂_sq hr₁ hr₂ hc₁ hc₂
  have hc_ne : c ≠ 0 := (lt_of_le_of_lt (abs_nonneg _) hc₁).ne'
  have hsum : l₁ + l₂ = c := by simpa [l₁, l₂, ballOverlapSignedDist₂_eq_swap] using
    ballOverlapSignedDist₁_add_ballOverlapSignedDist₂ (r₁ := r₁) (r₂ := r₂) hc_ne
  have hpyth : r₁ ^ 2 - l₁ ^ 2 = r₂ ^ 2 - l₂ ^ 2 := by
    simpa [l₁, l₂, ballOverlapSignedDist₂_eq_swap] using
      sq_sub_ballOverlapSignedDist₁_sq_eq (r₁ := r₁) (r₂ := r₂) hc_ne
  have hτ_pos := twoAtomScale_pos hr₁ hr₂ hc₁ hc₂
  have hτz_sq : ‖(τ : ℂ) * z‖ ^ 2 = R₁ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le, hz,
      show τ * R₂ = R₁ from div_mul_cancel₀ _ (twoAtomRadius₂_pos hr₁ hr₂ hc₁ hc₂).ne']
  have hl₁ : 0 < r₁ + l₁ := by linarith [neg_lt_ballOverlapSignedDist₁ hr₁ hr₂ hc₁]
  have hl₂s : 0 < r₂ - l₂ := by
    linarith [ballOverlapSignedDist₁_lt (by rwa [abs_sub_comm]) (by linarith)]
  have hl₂a : 0 < r₂ + l₂ := by
    linarith [neg_lt_ballOverlapSignedDist₁ hr₂ hr₁ (by rwa [abs_sub_comm])]
  have h1z : 1 + ‖z‖ ^ 2 = 2 * r₂ / (r₂ - l₂) := by rw [hz, hR₂_sq]; field_simp [hl₂s.ne']; ring
  have h1τz : 1 + ‖(τ : ℂ) * z‖ ^ 2 = 2 * r₁ / (r₁ + l₁) := by
    rw [hτz_sq, hR₁_sq]; field_simp [hl₁.ne']; ring
  have hscale : τ * (r₁ + l₁) = r₂ - l₂ := by
    have hsq : (τ * (r₁ + l₁)) ^ 2 = (r₂ - l₂) ^ 2 := by
      rw [mul_pow, show τ = R₁ / R₂ from rfl, div_pow, hR₁_sq, hR₂_sq]
      field_simp [hl₁.ne', hl₂s.ne', hl₂a.ne']; linear_combination hpyth
    nlinarith [mul_pos hτ_pos hl₁]
  ext k; fin_cases k <;> dsimp
  · change stereoProj r₁ ((τ : ℂ) * z) 0 + 0 = stereoProj r₂ z 0
    simp only [stereoProj_apply_zero, h1τz, h1z, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp [hr₁.ne', hr₂.ne', hl₁.ne', hl₂s.ne']; linear_combination z.re * hscale
  · change stereoProj r₁ ((τ : ℂ) * z) 1 + 0 = stereoProj r₂ z 1
    simp only [stereoProj_apply_one, h1τz, h1z, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hr₁.ne', hr₂.ne', hl₁.ne', hl₂s.ne']; linear_combination z.im * hscale
  · change stereoProj r₁ ((τ : ℂ) * z) 2 + c = stereoProj r₂ z 2
    rw [show stereoProj r₁ ((τ : ℂ) * z) 2 + c = c - l₁ by
        rw [stereoProj_apply_two, h1τz, hτz_sq, hR₁_sq]; field_simp [hr₁.ne', hl₁.ne']; ring,
      show stereoProj r₂ z 2 = l₂ by
        rw [stereoProj_apply_two, h1z, hz, hR₂_sq]; field_simp [hr₂.ne', hl₂s.ne']; ring]
    linarith [hsum]
private lemma continuous_stereoProj (r : ℝ) : Continuous (stereoProj r) := by
  rw [show stereoProj r = fun z ↦ r • weierstrassNormal z from funext (stereoProj_def r)]
  exact contDiff_weierstrassNormal.continuous.const_smul r
/-- Global continuity of the repaired 2-atom map `Phi2A` across the seam `‖z‖ = R₂`. -/
theorem continuous_Phi2A {r₁ r₂ c : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : |r₁ - r₂| < c) (hc₂ : c < r₁ + r₂) :
    Continuous (Phi2A r₁ r₂ c (twoAtomScale r₁ r₂ c) (twoAtomRadius₂ r₁ r₂ c)) := by
  set R₂ := twoAtomRadius₂ r₁ r₂ c; set τ := twoAtomScale r₁ r₂ c
  have hf₂ : Continuous fun z : ℂ ↦ stereoProj r₁ ((τ : ℂ) * z) + toLp 2 ![0, 0, c] :=
    ((continuous_stereoProj r₁).comp (continuous_const.mul continuous_id)).add continuous_const
  have hunion : Metric.closedBall (0 : ℂ) R₂ ∪ (Metric.ball (0 : ℂ) R₂)ᶜ = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ by simpa [dist_zero_right] using le_total ‖z‖ R₂
  rw [← continuousOn_univ, ← hunion]
  refine ((continuous_stereoProj r₂).continuousOn.congr fun z hz ↦ ?_).union_of_isClosed
    (hf₂.continuousOn.congr fun z hz ↦ by
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
      exact Phi2A_of_le hz) Metric.isClosed_closedBall Metric.isOpen_ball.isClosed_compl
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rcases hz.lt_or_eq with hlt | heq
  · exact Phi2A_of_lt hlt
  · rw [Phi2A_of_le heq.ge]; exact Phi2A_seam_eq hr₁ hr₂ hc₁ hc₂ heq
/-- First fundamental form of `Phi2A` on the interior ball `‖ofEucl2 p‖ < R₂`. -/
theorem firstFundForm_Phi2A_of_lt {r₁ r₂ c τ R₂ : ℝ} {p : ℝ²} (hp : ‖ofEucl2 p‖ < R₂) :
    firstFundForm (fun q ↦ Phi2A r₁ r₂ c τ R₂ (ofEucl2 q)) p =
      (4 * r₂ ^ 2 / (1 + ‖ofEucl2 p‖ ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hev : (fun q ↦ Phi2A r₁ r₂ c τ R₂ (ofEucl2 q)) =ᶠ[𝓝 p]
      fun q ↦ stereoProj r₂ (ofEucl2 q) + 0 := by
    filter_upwards [(isOpen_lt continuous_ofEucl2.norm continuous_const).mem_nhds hp] with q hq
    rw [Phi2A_of_lt hq, add_zero]
  rw [firstFundForm_stereoProj_comp_of_eventuallyEq id hev (hasDerivAt_id (ofEucl2 p))]
  congr 1; rw [norm_one, one_pow, mul_one, id_eq]
/-- First fundamental form of `Phi2A` on the exterior domain `R₂ < ‖ofEucl2 p‖`. -/
theorem firstFundForm_Phi2A_of_gt {r₁ r₂ c τ R₂ : ℝ} {p : ℝ²} (hp : R₂ < ‖ofEucl2 p‖) :
    firstFundForm (fun q ↦ Phi2A r₁ r₂ c τ R₂ (ofEucl2 q)) p =
      (4 * τ ^ 2 * r₁ ^ 2 / (1 + ‖(τ : ℂ) * ofEucl2 p‖ ^ 2) ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hev : (fun q ↦ Phi2A r₁ r₂ c τ R₂ (ofEucl2 q)) =ᶠ[𝓝 p]
      fun q ↦ stereoProj r₁ ((τ : ℂ) * ofEucl2 q) + toLp 2 ![0, 0, c] := by
    filter_upwards [(isOpen_lt continuous_const continuous_ofEucl2.norm).mem_nhds hp] with q hq
    exact Phi2A_of_le hq.le
  rw [firstFundForm_stereoProj_comp_of_eventuallyEq _ hev
    (by simpa using (hasDerivAt_id (ofEucl2 p)).const_mul (τ : ℂ))]
  congr 1; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
end TwoAtom

/-! ### 3. Rotation matrix `M_{rot}` and Lemma `lem:rot_lem` (erratum and repair) -/
section Rotation
/-- Explicit `SO(3)` matrix `M_{rot}` rotating `(0, 0, 1)` onto a unit vector `v` (`v 2 ≠ -1`). -/
def rotMatrix (v : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 - v 0 ^ 2 / (1 + v 2), -(v 0 * v 1) / (1 + v 2), v 0],
    ![-(v 0 * v 1) / (1 + v 2), 1 - v 1 ^ 2 / (1 + v 2), v 1], ![-v 0, -v 1, v 2]]
theorem rotMatrix_def (v : ℝ³) :
    rotMatrix v = Matrix.of ![![1 - v 0 ^ 2 / (1 + v 2), -(v 0 * v 1) / (1 + v 2), v 0],
      ![-(v 0 * v 1) / (1 + v 2), 1 - v 1 ^ 2 / (1 + v 2), v 1], ![-v 0, -v 1, v 2]] := by rfl
private lemma unit_vec_sq_sum {v : ℝ³} (hv : ‖v‖ = 1) : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  have h1 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h1; simpa [sq] using h1
private lemma one_add_v2_pos {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) : 0 < 1 + v 2 :=
  lt_of_le_of_ne (by linarith [(abs_le.mp (hv ▸ PiLp.norm_apply_le v 2)).1])
    fun h ↦ hv2 (by linarith)
theorem rotMatrix_transpose_mul {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    (rotMatrix v)ᵀ * rotMatrix v = 1 := by
  have hv_sq := unit_vec_sq_sum hv; have hs : 1 + v 2 ≠ 0 := (one_add_v2_pos hv hv2).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMatrix_def, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hs] <;>
    first | exact hv_sq | linear_combination v 0 ^ 2 * hv_sq |
      linear_combination v 1 ^ 2 * hv_sq | linear_combination v 0 * v 1 * hv_sq |
      linear_combination -v 0 * hv_sq | linear_combination -v 1 * hv_sq
theorem det_rotMatrix {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) : (rotMatrix v).det = 1 := by
  have hv_sq := unit_vec_sq_sum hv; have hs : 1 + v 2 ≠ 0 := (one_add_v2_pos hv hv2).ne'
  rw [rotMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hs]; linear_combination (1 + v 2) * hv_sq
theorem rotMatrix_mulVec_e3 (v : ℝ³) : toLp 2 (rotMatrix v *ᵥ ofLp e3) = v := by
  ext i; fin_cases i <;> simp [rotMatrix_def, Matrix.mulVec, dotProduct, e3_apply]
/-- Parameter `α = √((1 + v₃) / 2)` for the induced `SU(2)` Möbius transformation. -/
def rotAlpha (v : ℝ³) : ℝ := Real.sqrt ((1 + v 2) / 2)
theorem rotAlpha_def (v : ℝ³) : rotAlpha v = Real.sqrt ((1 + v 2) / 2) := by rfl
/-- Parameter `β = -√(1 / (2 (1 + v₃))) (v₁ + i v₂)` for the induced `SU(2)` Möbius map. -/
def rotBeta (v : ℝ³) : ℂ := -((Real.sqrt (1 / (2 * (1 + v 2))) : ℝ) : ℂ) * ⟨v 0, v 1⟩
theorem rotBeta_def (v : ℝ³) :
    rotBeta v = -((Real.sqrt (1 / (2 * (1 + v 2))) : ℝ) : ℂ) * ⟨v 0, v 1⟩ := by rfl
@[simp, grind =] theorem rotBeta_re (v : ℝ³) :
    (rotBeta v).re = -Real.sqrt (1 / (2 * (1 + v 2))) * v 0 := by
  rw [rotBeta_def, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring
@[simp, grind =] theorem rotBeta_im (v : ℝ³) :
    (rotBeta v).im = -Real.sqrt (1 / (2 * (1 + v 2))) * v 1 := by
  rw [rotBeta_def, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring
theorem rotAlpha_pos {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) : 0 < rotAlpha v := by
  rw [rotAlpha_def]; exact Real.sqrt_pos.mpr (div_pos (one_add_v2_pos hv hv2) two_pos)
theorem rotAlpha_sq {v : ℝ³} (hv : ‖v‖ = 1) : rotAlpha v ^ 2 = (1 + v 2) / 2 := by
  rw [rotAlpha_def, Real.sq_sqrt (by linarith [(abs_le.mp (hv ▸ PiLp.norm_apply_le v 2)).1])]
theorem norm_rotBeta_sq {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    ‖rotBeta v‖ ^ 2 = (1 - v 2) / 2 := by
  have hv_sq := unit_vec_sq_sum hv; have hs := one_add_v2_pos hv hv2
  have hsq := Real.sq_sqrt (show 0 ≤ 1 / (2 * (1 + v 2)) by positivity)
  rw [norm_sq_eq, rotBeta_re, rotBeta_im, neg_mul, neg_sq, neg_mul, neg_sq, mul_pow,
    mul_pow, hsq]
  field_simp [hs.ne']; linear_combination hv_sq
/-- Unitary normalization identity `α² + |β|² = 1` whenever `‖v‖ = 1` and `v 2 ≠ -1`. -/
theorem rotAlpha_sq_add_norm_rotBeta_sq {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    rotAlpha v ^ 2 + ‖rotBeta v‖ ^ 2 = 1 := by
  rw [rotAlpha_sq hv, norm_rotBeta_sq hv hv2]; ring

/-- Induced `SU(2)` Möbius transformation `η(w) = (α w + β) / (α - star β w)`. -/
def rotMobius (v : ℝ³) (w : ℂ) : ℂ := su2Mobius (rotAlpha v) (-star (rotBeta v)) w
theorem rotMobius_def (v : ℝ³) (w : ℂ) :
    rotMobius v w = su2Mobius (rotAlpha v) (-star (rotBeta v)) w := by rfl
@[simp, grind =] theorem rotMobius_apply (v : ℝ³) (w : ℂ) : rotMobius v w =
    ((rotAlpha v : ℂ) * w + rotBeta v) / ((rotAlpha v : ℂ) - star (rotBeta v) * w) := by
  rw [rotMobius_def, su2Mobius_apply, star_neg, star_star, sub_neg_eq_add, neg_mul,
    Complex.star_def, Complex.conj_ofReal, sub_eq_add_neg, add_comm (- _)]
/-- Inverse `SU(2)` Möbius transformation `η⁻¹(z) = (α z - β) / (star β z + α)`. -/
def rotMobiusInv (v : ℝ³) (z : ℂ) : ℂ := su2Mobius (rotAlpha v) (star (rotBeta v)) z
theorem rotMobiusInv_def (v : ℝ³) (z : ℂ) :
    rotMobiusInv v z = su2Mobius (rotAlpha v) (star (rotBeta v)) z := by rfl
@[simp, grind =] theorem rotMobiusInv_apply (v : ℝ³) (z : ℂ) : rotMobiusInv v z =
    ((rotAlpha v : ℂ) * z - rotBeta v) / (star (rotBeta v) * z + (rotAlpha v : ℂ)) := by
  rw [rotMobiusInv_def, su2Mobius_apply, star_star, Complex.star_def, Complex.conj_ofReal]
private lemma norm_su2_rotInv_params {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    ‖(rotAlpha v : ℂ)‖ ^ 2 + ‖star (rotBeta v)‖ ^ 2 = 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (rotAlpha_pos hv hv2).le, norm_star]
  exact rotAlpha_sq_add_norm_rotBeta_sq hv hv2
theorem rotMobiusInv_rotMobius {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) {w : ℂ}
    (hw : (rotAlpha v : ℂ) - star (rotBeta v) * w ≠ 0) :
    star (rotBeta v) * rotMobius v w + (rotAlpha v : ℂ) ≠ 0 ∧
      rotMobiusInv v (rotMobius v w) = w := by
  have hsu : ‖(rotAlpha v : ℂ)‖ ^ 2 + ‖-star (rotBeta v)‖ ^ 2 = 1 := by
    rw [norm_neg]; exact norm_su2_rotInv_params hv hv2
  rw [rotMobius_def, rotMobiusInv_def]
  simpa [Complex.star_def, Complex.conj_ofReal] using su2Mobius_inv_left hsu
    (by simpa [neg_mul, Complex.star_def, Complex.conj_ofReal, sub_eq_add_neg, add_comm] using hw)
theorem rotMobius_rotMobiusInv {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) {z : ℂ}
    (hz : star (rotBeta v) * z + (rotAlpha v : ℂ) ≠ 0) :
    (rotAlpha v : ℂ) - star (rotBeta v) * rotMobiusInv v z ≠ 0 ∧
      rotMobius v (rotMobiusInv v z) = z := by
  rw [rotMobius_def, rotMobiusInv_def]
  simpa [Complex.star_def, Complex.conj_ofReal, neg_mul, sub_eq_add_neg, add_comm] using
    su2Mobius_inv_left (norm_su2_rotInv_params hv hv2)
      (by simpa [Complex.star_def, Complex.conj_ofReal] using hz)
/-- Intertwining of `rotMatrix v` with `stereoProj r` via `rotMobius v`. -/
theorem rotMatrix_mulVec_stereoProj {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) (r : ℝ) {w : ℂ}
    (hw : (rotAlpha v : ℂ) - star (rotBeta v) * w ≠ 0) :
    toLp 2 (rotMatrix v *ᵥ ofLp (stereoProj r w)) = stereoProj r (rotMobius v w) := by
  have hv_sq := unit_vec_sq_sum hv; have hs := one_add_v2_pos hv hv2
  have h1w : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne w
  set N : ℂ := (rotAlpha v : ℂ) * w + rotBeta v
  set D : ℂ := (rotAlpha v : ℂ) - star (rotBeta v) * w
  have hrot : rotMobius v w = N / D := rotMobius_apply v w
  have hD_ne : ‖D‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsum_ND : ‖D‖ ^ 2 + ‖N‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
    have hpy := norm_su2_denom_sq_add_num_sq (rotAlpha v) (-star (rotBeta v)) w
    rwa [show (-star (rotBeta v)) * w + star (rotAlpha v : ℂ) = D by simp [D, sub_eq_add_neg,
        add_comm], show (rotAlpha v : ℂ) * w - star (-star (rotBeta v)) = N by
        simp [N, sub_neg_eq_add], show ‖(rotAlpha v : ℂ)‖ ^ 2 + ‖-star (rotBeta v)‖ ^ 2 = 1 by
        rw [norm_neg]; exact norm_su2_rotInv_params hv hv2, one_mul] at hpy
  have hden : 1 + ‖rotMobius v w‖ ^ 2 = (1 + ‖w‖ ^ 2) / ‖D‖ ^ 2 := by
    rw [hrot, norm_div, div_pow, one_add_div hD_ne, hsum_ND]
  have hdiv : rotMobius v w = (N * star D) / ((‖D‖ ^ 2 : ℝ) : ℂ) := by
    rw [hrot, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.star_def,
      ← mul_assoc, Complex.ofReal_inv, ← div_eq_mul_inv]
  set α : ℝ := rotAlpha v; set cs : ℝ := Real.sqrt (1 / (2 * (1 + v 2)))
  have hα_sq : α ^ 2 = (1 + v 2) / 2 := rotAlpha_sq hv
  have hcs_sq : cs ^ 2 = 1 / (2 * (1 + v 2)) := Real.sq_sqrt (by positivity)
  have hα_cs : α * cs = 1 / 2 := by
    dsimp only [α, cs]; rw [rotAlpha_def, ← Real.sqrt_mul (by positivity),
      show (1 + v 2) / 2 * (1 / (2 * (1 + v 2))) = (1 / 2) ^ 2 by field_simp [hs.ne'],
      Real.sqrt_sq (by norm_num)]
  have hNre : N.re = α * w.re - cs * v 0 := by simp [N, α, cs, sub_eq_add_neg]
  have hNim : N.im = α * w.im - cs * v 1 := by simp [N, α, cs, sub_eq_add_neg]
  have hDre : D.re = α + cs * (v 0 * w.re + v 1 * w.im) := by simp [D, α, cs]; ring
  have hDim : D.im = cs * (v 0 * w.im - v 1 * w.re) := by simp [D, cs]; ring
  have hre_id : 2 * (N * star D).re = (1 + v 2) * w.re + v 0 * (w.re ^ 2 + w.im ^ 2 - 1) +
      (1 / (1 + v 2)) * ((-v 0 ^ 2 + v 1 ^ 2) * w.re - 2 * v 0 * v 1 * w.im) := by
    rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      hNre, hNim, hDre, hDim]
    trans 2 * α ^ 2 * w.re + 2 * (α * cs) * (v 0 * (w.re ^ 2 + w.im ^ 2 - 1)) +
      cs ^ 2 * (2 * ((-v 0 ^ 2 + v 1 ^ 2) * w.re - 2 * v 0 * v 1 * w.im))
    · ring
    · rw [hα_sq, hα_cs, hcs_sq]; field_simp [hs.ne']
  have him_id : 2 * (N * star D).im = (1 + v 2) * w.im + v 1 * (w.re ^ 2 + w.im ^ 2 - 1) +
      (1 / (1 + v 2)) * ((v 0 ^ 2 - v 1 ^ 2) * w.im - 2 * v 0 * v 1 * w.re) := by
    rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      hNre, hNim, hDre, hDim]
    trans 2 * α ^ 2 * w.im + 2 * (α * cs) * (v 1 * (w.re ^ 2 + w.im ^ 2 - 1)) +
      cs ^ 2 * (2 * ((v 0 ^ 2 - v 1 ^ 2) * w.im - 2 * v 0 * v 1 * w.re))
    · ring
    · rw [hα_sq, hα_cs, hcs_sq]; field_simp [hs.ne']
  have hnorm_id : ‖N‖ ^ 2 - ‖D‖ ^ 2 =
      ((1 + v 2) / 2) * (w.re ^ 2 + w.im ^ 2 - 1) - 2 * (v 0 * w.re + v 1 * w.im) +
        (1 / (2 * (1 + v 2))) * ((v 0 ^ 2 + v 1 ^ 2) * (1 - w.re ^ 2 - w.im ^ 2)) := by
    rw [norm_sq_eq N, norm_sq_eq D, hNre, hNim, hDre, hDim]
    trans α ^ 2 * (w.re ^ 2 + w.im ^ 2 - 1) - 4 * (α * cs) * (v 0 * w.re + v 1 * w.im) +
      cs ^ 2 * ((v 0 ^ 2 + v 1 ^ 2) * (1 - w.re ^ 2 - w.im ^ 2))
    · ring
    · rw [hα_sq, hα_cs, hcs_sq]; field_simp [hs.ne']; ring
  have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := norm_sq_eq w
  have hrq (x : ℝ) : 2 * r * (x / ‖D‖ ^ 2) / ((1 + ‖w‖ ^ 2) / ‖D‖ ^ 2) =
      r * (2 * x) / (1 + ‖w‖ ^ 2) := by field_simp [hD_ne]
  ext k; fin_cases k <;> dsimp
  · rw [stereoProj_apply_zero, hden, hdiv, Complex.div_ofReal_re, hrq, hre_id]
    simp [rotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hwsq]
    field_simp [hs.ne', h1w]; linear_combination -r * w.re * hv_sq
  · rw [stereoProj_apply_one, hden, hdiv, Complex.div_ofReal_im, hrq, him_id]
    simp [rotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hwsq]
    field_simp [hs.ne', h1w]; linear_combination -r * w.im * hv_sq
  · rw [stereoProj_apply_two, hden, hrot, norm_div, div_pow, div_sub_one hD_ne, mul_div_assoc',
      div_div_div_cancel_right₀ hD_ne, hnorm_id]
    simp [rotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hwsq]
    field_simp [hs.ne', h1w]; linear_combination -r * (1 - w.re ^ 2 - w.im ^ 2) * hv_sq
/-- **Lemma `lem:rot_lem` (Part 1)**: `φ_r⁻¹(M_{rot} φ_r(w)) = η(w)`. -/
theorem stereoProjInv_rotMatrix_mulVec_stereoProj {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1)
    {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : (rotAlpha v : ℂ) - star (rotBeta v) * w ≠ 0) :
    stereoProjInv r (toLp 2 (rotMatrix v *ᵥ ofLp (stereoProj r w))) = rotMobius v w := by
  rw [rotMatrix_mulVec_stereoProj hv hv2 r hw, stereoProjInv_stereoProj hr]

/-- Counterexample to the literal unsquared inequality in `lem:rot_lem`. -/
theorem lem_rot_lem_literal_counterexample :
    let v : ℝ³ := e3; let R : ℝ := 2; let w : ℂ := 3
    let d : ℝ := rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2
    let c : ℂ := (((1 + R ^ 2) * rotAlpha v : ℝ) : ℂ) * rotBeta v / (d : ℂ)
    w ∉ rotMobius v ''
        (Metric.closedBall (0 : ℂ) R ∩ {z | (rotAlpha v : ℂ) - star (rotBeta v) * z ≠ 0}) ∧
      ‖w - c‖ ≤ R ^ 2 / d ^ 2 := by
  intro v R w d c
  have hα : rotAlpha v = 1 := by rw [rotAlpha_def, show v 2 = 1 by simp [v, e3_apply]]; norm_num
  have hβ : rotBeta v = 0 := Complex.ext
    (by simp [rotBeta_re, v, e3_apply]) (by simp [rotBeta_im, v, e3_apply])
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hz, _⟩, hzw⟩
    rw [show rotMobius v z = z by simp [rotMobius_apply, hα, hβ]] at hzw; subst hzw
    rw [Metric.mem_closedBall, dist_zero_right] at hz; norm_num [w] at hz
  · rw [show c = 0 by simp [c, hβ], sub_zero, show d = 1 by simp [d, hα, hβ]]; norm_num [w, R]
private lemma rotMobius_disc_sq_identity {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1)
    {R d : ℝ} (hd_def : d = rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2) (hd : d ≠ 0) (z : ℂ) :
    let c : ℂ := (((1 + R ^ 2) * rotAlpha v : ℝ) : ℂ) * rotBeta v / (d : ℂ)
    d ^ 2 * ‖z - c‖ ^ 2 - R ^ 2 = d * (‖(rotAlpha v : ℂ) * z - rotBeta v‖ ^ 2 -
      R ^ 2 * ‖star (rotBeta v) * z + (rotAlpha v : ℂ)‖ ^ 2) := by
  intro c
  have h1 : rotAlpha v ^ 2 + ((rotBeta v).re ^ 2 + (rotBeta v).im ^ 2) = 1 := by
    rw [← norm_sq_eq]; exact rotAlpha_sq_add_norm_rotBeta_sq hv hv2
  have hmul : (d : ℂ) * (z - c) =
      (d : ℂ) * z - (((1 + R ^ 2) * rotAlpha v : ℝ) : ℂ) * rotBeta v := by
    dsimp only [c]; rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd)]
  rw [show d ^ 2 * ‖z - c‖ ^ 2 = ‖(d : ℂ) * (z - c)‖ ^ 2 by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], hmul]
  simp only [norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hd_def]
  linear_combination
    (R ^ 2 * (rotAlpha v ^ 2 + (rotBeta v).re ^ 2 + (rotBeta v).im ^ 2 + 1)) * h1
private lemma rotMobius_disc_iff_aux {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1)
    {R : ℝ} (hR : 0 ≤ R) (hd : rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2 ≠ 0) (z : ℂ) :
    let d : ℝ := rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2
    let c : ℂ := (((1 + R ^ 2) * rotAlpha v : ℝ) : ℂ) * rotBeta v / (d : ℂ)
    z ∈ rotMobius v '' (Metric.closedBall (0 : ℂ) R ∩
        {w | (rotAlpha v : ℂ) - star (rotBeta v) * w ≠ 0}) ↔
      (d ^ 2 * ‖z - c‖ ^ 2 - R ^ 2) * d ≤ 0 := by
  intro d c; refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hwR, hwpole⟩, rfl⟩
    obtain ⟨hzpole, hinv⟩ := rotMobiusInv_rotMobius hv hv2 hwpole
    have hnorm : ‖rotMobiusInv v (rotMobius v w)‖ ≤ R := by
      rw [hinv]; simpa [Metric.mem_closedBall, dist_zero_right] using hwR
    rw [rotMobiusInv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr hzpole)] at hnorm
    have hle : ‖(rotAlpha v : ℂ) * rotMobius v w - rotBeta v‖ ^ 2 ≤
        R ^ 2 * ‖star (rotBeta v) * rotMobius v w + (rotAlpha v : ℂ)‖ ^ 2 := by
      nlinarith [norm_nonneg ((rotAlpha v : ℂ) * rotMobius v w - rotBeta v),
        norm_nonneg (star (rotBeta v) * rotMobius v w + (rotAlpha v : ℂ))]
    rw [rotMobius_disc_sq_identity hv hv2 (R := R) rfl hd (rotMobius v w), mul_comm d,
      mul_assoc, ← sq]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg d)
  · intro hle; have hid := rotMobius_disc_sq_identity hv hv2 (R := R) rfl hd z
    have hzpole : star (rotBeta v) * z + (rotAlpha v : ℂ) ≠ 0 := fun hz ↦ by
      have hpy := norm_su2_denom_sq_add_num_sq (rotAlpha v) (star (rotBeta v)) z
      rw [norm_su2_rotInv_params hv hv2, one_mul, show star (rotAlpha v : ℂ) = (rotAlpha v : ℂ)
        by simp, star_star, hz, norm_zero, zero_pow two_ne_zero, zero_add] at hpy
      rw [hid, hz, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, hpy, mul_comm d,
        mul_assoc, ← sq] at hle
      linarith [mul_pos (one_add_norm_sq_pos z) (sq_pos_of_ne_zero hd)]
    rw [hid, mul_comm d, mul_assoc, ← sq] at hle
    have hsq : ‖(rotAlpha v : ℂ) * z - rotBeta v‖ ^ 2 ≤
        R ^ 2 * ‖star (rotBeta v) * z + (rotAlpha v : ℂ)‖ ^ 2 :=
      sub_nonpos.mp (nonpos_of_mul_nonpos_left hle (sq_pos_of_ne_zero hd))
    obtain ⟨hwpole, hmap⟩ := rotMobius_rotMobiusInv hv hv2 hzpole
    refine ⟨rotMobiusInv v z, ⟨?_, hwpole⟩, hmap⟩
    rw [Metric.mem_closedBall, dist_zero_right, rotMobiusInv_apply, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hzpole)]
    nlinarith [norm_nonneg ((rotAlpha v : ℂ) * z - rotBeta v),
      mul_nonneg hR (norm_nonneg (star (rotBeta v) * z + (rotAlpha v : ℂ)))]

/-- **Lemma `lem:rot_lem` (Part 2, positive-discriminant repair)**. -/
theorem mem_image_closedBall_rotMobius_pos {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1)
    {R : ℝ} (hR : 0 ≤ R) (hd : 0 < rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2) (z : ℂ) :
    let d : ℝ := rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2
    let c : ℂ := (((1 + R ^ 2) * rotAlpha v : ℝ) : ℂ) * rotBeta v / (d : ℂ)
    z ∈ rotMobius v ''
        (Metric.closedBall (0 : ℂ) R ∩ {w | (rotAlpha v : ℂ) - star (rotBeta v) * w ≠ 0}) ↔
      ‖z - c‖ ^ 2 ≤ R ^ 2 / d ^ 2 := by
  intro d c; refine (rotMobius_disc_iff_aux hv hv2 hR hd.ne' z).trans ⟨?_, ?_⟩
  · exact fun h ↦ (le_div_iff₀' (sq_pos_of_pos hd)).mpr
      (sub_nonpos.mp (nonpos_of_mul_nonpos_left h hd))
  · exact fun h ↦ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((le_div_iff₀' (sq_pos_of_pos hd)).mp h)) hd.le
/-- **Lemma `lem:rot_lem` (Part 2, negative-discriminant repair)**. -/
theorem mem_image_closedBall_rotMobius_neg {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1)
    {R : ℝ} (hR : 0 ≤ R) (hd : rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2 < 0) (z : ℂ) :
    let d : ℝ := rotAlpha v ^ 2 - R ^ 2 * ‖rotBeta v‖ ^ 2
    let c : ℂ := (((1 + R ^ 2) * rotAlpha v : ℝ) : ℂ) * rotBeta v / (d : ℂ)
    z ∈ rotMobius v ''
        (Metric.closedBall (0 : ℂ) R ∩ {w | (rotAlpha v : ℂ) - star (rotBeta v) * w ≠ 0}) ↔
      R ^ 2 / d ^ 2 ≤ ‖z - c‖ ^ 2 := by
  intro d c; refine (rotMobius_disc_iff_aux hv hv2 hR hd.ne z).trans ⟨?_, ?_⟩
  · intro h; rw [← neg_mul_neg] at h
    exact (div_le_iff₀' (sq_pos_of_neg hd)).mpr
      (sub_nonneg.mp (neg_nonpos.mp (nonpos_of_mul_nonpos_left h (neg_pos.mpr hd))))
  · exact fun h ↦ mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ((div_le_iff₀' (sq_pos_of_neg hd)).mp h)) hd.le
end Rotation

/-! ### 4. Skew two-atom metric pullback and `(D₁, D₂)` algebraic factorization -/
section SkewMetric
private lemma continuousAt_rotMobiusInv (v : ℝ³) {p : ℝ²}
    (hpole : star (rotBeta v) * ofEucl2 p + (rotAlpha v : ℂ) ≠ 0) :
    ContinuousAt (fun q : ℝ² ↦ rotMobiusInv v (ofEucl2 q)) p := by
  simp_rw [rotMobiusInv_apply]
  exact ((continuousAt_const.mul continuous_ofEucl2.continuousAt).sub continuousAt_const).div
    ((continuousAt_const.mul continuous_ofEucl2.continuousAt).add continuousAt_const) hpole
private lemma hasDerivAt_rotMobiusInv {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) {z : ℂ}
    (hz : star (rotBeta v) * z + (rotAlpha v : ℂ) ≠ 0) :
    HasDerivAt (rotMobiusInv v) (1 / (star (rotBeta v) * z + (rotAlpha v : ℂ)) ^ 2) z := by
  have h := hasDerivAt_su2Mobius (rotAlpha v) (star (rotBeta v)) z
    (by simpa [Complex.star_def, Complex.conj_ofReal] using hz)
  rw [norm_su2_rotInv_params hv hv2, Complex.ofReal_one] at h
  rw [show rotMobiusInv v = su2Mobius (rotAlpha v) (star (rotBeta v)) from
    funext (rotMobiusInv_def v)]
  convert h using 2; simp [Complex.conj_ofReal]
/-- First fundamental form of `Phi2A ∘ rotMobiusInv` on `‖rotMobiusInv v (ofEucl2 p)‖ < R₂`. -/
theorem firstFundForm_Phi2A_comp_rotMobiusInv_of_lt {r₁ r₂ c τ R₂ : ℝ} {v : ℝ³}
    (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) {p : ℝ²}
    (hpole : star (rotBeta v) * ofEucl2 p + (rotAlpha v : ℂ) ≠ 0)
    (hlt : ‖rotMobiusInv v (ofEucl2 p)‖ < R₂) :
    firstFundForm (fun q ↦ Phi2A r₁ r₂ c τ R₂ (rotMobiusInv v (ofEucl2 q))) p =
      (4 * r₂ ^ 2 / (1 + ‖ofEucl2 p‖ ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hev : (fun q ↦ Phi2A r₁ r₂ c τ R₂ (rotMobiusInv v (ofEucl2 q))) =ᶠ[𝓝 p]
      fun q ↦ stereoProj r₂ (rotMobiusInv v (ofEucl2 q)) + 0 := by
    filter_upwards [(continuousAt_rotMobiusInv v hpole).norm.eventually_lt continuousAt_const
      hlt] with q hq; rw [Phi2A_of_lt hq, add_zero]
  have h1m := one_add_norm_su2Mobius_sq (rotAlpha v) (star (rotBeta v)) (ofEucl2 p)
    (by simpa [Complex.star_def, Complex.conj_ofReal] using hpole)
  rw [norm_su2_rotInv_params hv hv2, one_mul, ← rotMobiusInv_def] at h1m
  rw [firstFundForm_stereoProj_comp_of_eventuallyEq (rotMobiusInv v) hev
    (hasDerivAt_rotMobiusInv hv hv2 hpole)]
  congr 1; rw [h1m, show star (rotAlpha v : ℂ) = (rotAlpha v : ℂ) by simp, norm_div, norm_one,
    norm_pow, _root_.one_div_pow, div_pow]
  field_simp [norm_ne_zero_iff.mpr hpole, one_add_norm_sq_ne (ofEucl2 p)]
/-- First fundamental form of `Phi2A ∘ rotMobiusInv` on `R₂ < ‖rotMobiusInv v (ofEucl2 p)‖`. -/
theorem firstFundForm_Phi2A_comp_rotMobiusInv_of_gt {r₁ r₂ c τ R₂ : ℝ} {v : ℝ³}
    (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) {p : ℝ²}
    (hpole : star (rotBeta v) * ofEucl2 p + (rotAlpha v : ℂ) ≠ 0)
    (hgt : R₂ < ‖rotMobiusInv v (ofEucl2 p)‖) :
    let z : ℂ := ofEucl2 p
    firstFundForm (fun q ↦ Phi2A r₁ r₂ c τ R₂ (rotMobiusInv v (ofEucl2 q))) p =
      (4 * τ ^ 2 * r₁ ^ 2 / (‖star (rotBeta v) * z + (rotAlpha v : ℂ)‖ ^ 2 +
          τ ^ 2 * ‖(rotAlpha v : ℂ) * z - rotBeta v‖ ^ 2) ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro z
  have hev : (fun q ↦ Phi2A r₁ r₂ c τ R₂ (rotMobiusInv v (ofEucl2 q))) =ᶠ[𝓝 p]
      fun q ↦ stereoProj r₁ ((τ : ℂ) * rotMobiusInv v (ofEucl2 q)) + toLp 2 ![0, 0, c] := by
    filter_upwards [continuousAt_const.eventually_lt (continuousAt_rotMobiusInv v hpole).norm
      hgt] with q hq; exact Phi2A_of_le hq.le
  set D : ℂ := star (rotBeta v) * z + (rotAlpha v : ℂ)
  set N : ℂ := (rotAlpha v : ℂ) * z - rotBeta v
  have hD_ne : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hpole
  have h1m :
      1 + ‖(τ : ℂ) * rotMobiusInv v z‖ ^ 2 = (‖D‖ ^ 2 + τ ^ 2 * ‖N‖ ^ 2) / ‖D‖ ^ 2 := by
    rw [rotMobiusInv_apply, norm_mul, Complex.norm_real, norm_div, mul_pow, Real.norm_eq_abs,
      sq_abs, div_pow, ← mul_div_assoc, one_add_div (pow_ne_zero 2 hD_ne)]
  rw [firstFundForm_stereoProj_comp_of_eventuallyEq (fun w ↦ (τ : ℂ) * rotMobiusInv v w) hev
    ((hasDerivAt_rotMobiusInv hv hv2 hpole).const_mul (τ : ℂ))]
  congr 1; rw [norm_mul, Complex.norm_real, norm_div, norm_one, norm_pow, mul_pow,
    Real.norm_eq_abs, sq_abs, _root_.one_div_pow, h1m, div_pow,
    show 4 * r₁ ^ 2 * (τ ^ 2 * (1 / (‖D‖ ^ 2) ^ 2)) = 4 * τ ^ 2 * r₁ ^ 2 / (‖D‖ ^ 2) ^ 2 by
      ring]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (pow_ne_zero 2 hD_ne)) _ _

/-- Skew metric center `D₁ = ((τ² - 1) α β) / (|β|² + τ² α²)`. -/
def skewCenter (τ : ℝ) (v : ℝ³) : ℂ :=
  (((τ ^ 2 - 1) * rotAlpha v : ℝ) : ℂ) * rotBeta v /
    ((‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2 : ℝ) : ℂ)
theorem skewCenter_def (τ : ℝ) (v : ℝ³) :
    skewCenter τ v = (((τ ^ 2 - 1) * rotAlpha v : ℝ) : ℂ) * rotBeta v /
      ((‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2 : ℝ) : ℂ) := by rfl
/-- Skew metric constant `D₂ = τ² / (|β|² + τ² α²)²`. -/
def skewRadiusSq (τ : ℝ) (v : ℝ³) : ℝ := τ ^ 2 / (‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2) ^ 2
theorem skewRadiusSq_def (τ : ℝ) (v : ℝ³) :
    skewRadiusSq τ v = τ ^ 2 / (‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2) ^ 2 := by rfl
private lemma skew_weight_pos {τ : ℝ} (hτ : τ ≠ 0) {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    0 < ‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (sq_pos_of_ne_zero hτ) (sq_pos_of_pos (rotAlpha_pos hv hv2)))
theorem skewRadiusSq_pos {τ : ℝ} (hτ : τ ≠ 0) {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    0 < skewRadiusSq τ v := by
  rw [skewRadiusSq_def]
  exact div_pos (sq_pos_of_ne_zero hτ) (sq_pos_of_pos (skew_weight_pos hτ hv hv2))

/-- Exact `(D₁, D₂)` denominator factorization for the rotated exterior sphere metric. -/
theorem skewDenom_eq_mul_norm_sq_add {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) {τ : ℝ}
    (hτ : τ ≠ 0) (z : ℂ) :
    ‖star (rotBeta v) * z + (rotAlpha v : ℂ)‖ ^ 2 +
        τ ^ 2 * ‖(rotAlpha v : ℂ) * z - rotBeta v‖ ^ 2 =
      (‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2) *
        (‖z - skewCenter τ v‖ ^ 2 + skewRadiusSq τ v) := by
  set A : ℝ := ‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2
  have hA_ne : A ≠ 0 := (skew_weight_pos hτ hv hv2).ne'
  have h1 : rotAlpha v ^ 2 + ((rotBeta v).re ^ 2 + (rotBeta v).im ^ 2) = 1 := by
    rw [← norm_sq_eq]; exact rotAlpha_sq_add_norm_rotBeta_sq hv hv2
  have hmul : (A : ℂ) * (z - skewCenter τ v) =
      (A : ℂ) * z - (((τ ^ 2 - 1) * rotAlpha v : ℝ) : ℂ) * rotBeta v := by
    rw [skewCenter_def, mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hA_ne)]
  rw [eq_comm, show A * (‖z - skewCenter τ v‖ ^ 2 + skewRadiusSq τ v) =
        (A ^ 2 * ‖z - skewCenter τ v‖ ^ 2 + τ ^ 2) / A by
      rw [show skewRadiusSq τ v = τ ^ 2 / A ^ 2 from skewRadiusSq_def τ v]; field_simp [hA_ne],
    div_eq_iff hA_ne,
    show A ^ 2 * ‖z - skewCenter τ v‖ ^ 2 = ‖(A : ℂ) * (z - skewCenter τ v)‖ ^ 2 by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], hmul]
  simp only [norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, A]
  linear_combination
    -τ ^ 2 * (rotAlpha v ^ 2 + (rotBeta v).re ^ 2 + (rotBeta v).im ^ 2 + 1) * h1
/-- Rational metric factor identity in `(D₁, D₂)` form. -/
theorem skewMetricFactor_eq {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) {τ : ℝ} (hτ : τ ≠ 0)
    (r₁ : ℝ) (z : ℂ) :
    2 * τ ^ 2 * r₁ ^ 2 /
        (‖star (rotBeta v) * z + (rotAlpha v : ℂ)‖ ^ 2 +
          τ ^ 2 * ‖(rotAlpha v : ℂ) * z - rotBeta v‖ ^ 2) ^ 2 =
      2 * (‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2) ^ (-2 : ℤ) * τ ^ 2 * r₁ ^ 2 /
        (‖z - skewCenter τ v‖ ^ 2 + skewRadiusSq τ v) ^ 2 := by
  have hA_ne : ‖rotBeta v‖ ^ 2 + τ ^ 2 * rotAlpha v ^ 2 ≠ 0 :=
    (skew_weight_pos hτ hv hv2).ne'
  have hpos : 0 < ‖z - skewCenter τ v‖ ^ 2 + skewRadiusSq τ v :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (skewRadiusSq_pos hτ hv hv2)
  rw [skewDenom_eq_mul_norm_sq_add hv hv2 hτ z, mul_pow, _root_.zpow_neg, zpow_two]
  field_simp [hA_ne, hpos.ne']
end SkewMetric
end
end Papers.arxiv_2201_04230
