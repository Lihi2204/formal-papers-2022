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
public import PaperLib.Geometry.MinimalSurface.Weierstrass.GaussMap
public import Papers.arxiv_2201_04230.StereographicRotation

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Fractional-Linear Charts, Rigid Frames, and Inductive Sphere Trees

Fractional-linear charts (`LinearFrac`), conformal round metric pullbacks, disc preimages,
orthogonal rigid frames, and the inductive `SphereTree` / `piecewiseStereoProj` / `PatchData`
definitions for Section 2.3 (`eqn:metric_form_gen`) of Daniel J. Cole, Stuart J. Hall, and
Rachael Pirie, *Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian*
(`arXiv:2201.04230v1`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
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
private lemma one_add_norm_sq_ne (z : ℂ) : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
private lemma ofEucl2_eq_equiv (p : ℝ²) : ofEucl2 p = complexEquivEuclidean2.symm p :=
  Complex.ext (by rw [ofEucl2_re, complexEquivEuclidean2_symm_re])
    (by rw [ofEucl2_im, complexEquivEuclidean2_symm_im])

/-! ### 1. Fractional-linear charts, round metric pullback, and disc preimages -/
section LinearFrac

/-- Nonsingular complex fractional-linear transformation `z ↦ (p z + q) / (u z + v)`. -/
@[ext]
structure LinearFrac where
  /-- Linear numerator coefficient `p`. -/
  p : ℂ
  /-- Constant numerator coefficient `q`. -/
  q : ℂ
  /-- Linear denominator coefficient `u`. -/
  u : ℂ
  /-- Constant denominator coefficient `v`. -/
  v : ℂ
  /-- Nonsingularity `p v - q u ≠ 0`. -/
  det_ne_zero : p * v - q * u ≠ 0

/-- Evaluation of a fractional-linear transformation at `z : ℂ`. -/
def LinearFrac.eval (m : LinearFrac) (z : ℂ) : ℂ := (m.p * z + m.q) / (m.u * z + m.v)
theorem LinearFrac.eval_def (m : LinearFrac) :
    m.eval = fun z ↦ (m.p * z + m.q) / (m.u * z + m.v) := by rfl
@[simp, grind =] theorem LinearFrac.eval_apply (m : LinearFrac) (z : ℂ) :
    m.eval z = (m.p * z + m.q) / (m.u * z + m.v) := by rfl

/-- Identity fractional-linear transformation `z ↦ z`. -/
def LinearFrac.id : LinearFrac := ⟨1, 0, 0, 1, by norm_num⟩
theorem LinearFrac.id_def : LinearFrac.id = ⟨1, 0, 0, 1, by norm_num⟩ := by rfl
@[simp, grind =] theorem LinearFrac.id_p : LinearFrac.id.p = 1 := by rfl
@[simp, grind =] theorem LinearFrac.id_q : LinearFrac.id.q = 0 := by rfl
@[simp, grind =] theorem LinearFrac.id_u : LinearFrac.id.u = 0 := by rfl
@[simp, grind =] theorem LinearFrac.id_v : LinearFrac.id.v = 1 := by rfl
theorem LinearFrac.eval_id (z : ℂ) : LinearFrac.id.eval z = z := by
  simp [LinearFrac.eval_apply]

/-- Inversion fractional-linear transformation `z ↦ z⁻¹`. -/
def LinearFrac.inv : LinearFrac := ⟨0, 1, 1, 0, by norm_num⟩
theorem LinearFrac.inv_def : LinearFrac.inv = ⟨0, 1, 1, 0, by norm_num⟩ := by rfl
@[simp, grind =] theorem LinearFrac.inv_p : LinearFrac.inv.p = 0 := by rfl
@[simp, grind =] theorem LinearFrac.inv_q : LinearFrac.inv.q = 1 := by rfl
@[simp, grind =] theorem LinearFrac.inv_u : LinearFrac.inv.u = 1 := by rfl
@[simp, grind =] theorem LinearFrac.inv_v : LinearFrac.inv.v = 0 := by rfl
theorem LinearFrac.eval_inv (z : ℂ) : LinearFrac.inv.eval z = z⁻¹ := by
  simp [LinearFrac.eval_apply]

/-- Composition of two fractional-linear transformations via `2 × 2` matrix multiplication. -/
def LinearFrac.comp (m₁ m₂ : LinearFrac) : LinearFrac where
  p := m₁.p * m₂.p + m₁.q * m₂.u
  q := m₁.p * m₂.q + m₁.q * m₂.v
  u := m₁.u * m₂.p + m₁.v * m₂.u
  v := m₁.u * m₂.q + m₁.v * m₂.v
  det_ne_zero := by
    rw [show (m₁.p * m₂.p + m₁.q * m₂.u) * (m₁.u * m₂.q + m₁.v * m₂.v) -
        (m₁.p * m₂.q + m₁.q * m₂.v) * (m₁.u * m₂.p + m₁.v * m₂.u) =
      (m₁.p * m₁.v - m₁.q * m₁.u) * (m₂.p * m₂.v - m₂.q * m₂.u) by ring]
    exact mul_ne_zero m₁.det_ne_zero m₂.det_ne_zero
@[simp, grind =] theorem LinearFrac.comp_p (m₁ m₂ : LinearFrac) :
    (m₁.comp m₂).p = m₁.p * m₂.p + m₁.q * m₂.u := by rfl
@[simp, grind =] theorem LinearFrac.comp_q (m₁ m₂ : LinearFrac) :
    (m₁.comp m₂).q = m₁.p * m₂.q + m₁.q * m₂.v := by rfl
@[simp, grind =] theorem LinearFrac.comp_u (m₁ m₂ : LinearFrac) :
    (m₁.comp m₂).u = m₁.u * m₂.p + m₁.v * m₂.u := by rfl
@[simp, grind =] theorem LinearFrac.comp_v (m₁ m₂ : LinearFrac) :
    (m₁.comp m₂).v = m₁.u * m₂.q + m₁.v * m₂.v := by rfl
theorem LinearFrac.comp_denom_eq (m₁ m₂ : LinearFrac) (z : ℂ) :
    (m₁.comp m₂).u * z + (m₁.comp m₂).v =
      m₁.u * (m₂.p * z + m₂.q) + m₁.v * (m₂.u * z + m₂.v) := by
  simp only [LinearFrac.comp_u, LinearFrac.comp_v]; ring
theorem LinearFrac.comp_num_eq (m₁ m₂ : LinearFrac) (z : ℂ) :
    (m₁.comp m₂).p * z + (m₁.comp m₂).q =
      m₁.p * (m₂.p * z + m₂.q) + m₁.q * (m₂.u * z + m₂.v) := by
  simp only [LinearFrac.comp_p, LinearFrac.comp_q]; ring
theorem LinearFrac.eval_comp (m₁ m₂ : LinearFrac) {z : ℂ} (hz : m₂.u * z + m₂.v ≠ 0) :
    (m₁.comp m₂).eval z = m₁.eval (m₂.eval z) := by
  have hz' : z * m₂.u + m₂.v ≠ 0 := by rwa [mul_comm]
  rw [LinearFrac.eval_apply, LinearFrac.eval_apply, LinearFrac.eval_apply,
    LinearFrac.comp_num_eq, LinearFrac.comp_denom_eq]
  have hnum : m₁.p * ((m₂.p * z + m₂.q) / (m₂.u * z + m₂.v)) + m₁.q =
      (m₁.p * (m₂.p * z + m₂.q) + m₁.q * (m₂.u * z + m₂.v)) / (m₂.u * z + m₂.v) := by
    field_simp [hz, hz']
  have hden : m₁.u * ((m₂.p * z + m₂.q) / (m₂.u * z + m₂.v)) + m₁.v =
      (m₁.u * (m₂.p * z + m₂.q) + m₁.v * (m₂.u * z + m₂.v)) / (m₂.u * z + m₂.v) := by
    field_simp [hz, hz']
  rw [hnum, hden, div_div_div_cancel_right₀ hz]

/-- Positive real scaling `z ↦ τ z` as a `LinearFrac`. -/
def LinearFrac.scale (τ : ℝ) (hτ : 0 < τ) : LinearFrac :=
  ⟨(τ : ℂ), 0, 0, 1, by simpa using Complex.ofReal_ne_zero.mpr hτ.ne'⟩
@[simp, grind =] theorem LinearFrac.scale_p (τ : ℝ) (hτ : 0 < τ) :
    (LinearFrac.scale τ hτ).p = (τ : ℂ) := by rfl
@[simp, grind =] theorem LinearFrac.scale_q (τ : ℝ) (hτ : 0 < τ) :
    (LinearFrac.scale τ hτ).q = 0 := by rfl
@[simp, grind =] theorem LinearFrac.scale_u (τ : ℝ) (hτ : 0 < τ) :
    (LinearFrac.scale τ hτ).u = 0 := by rfl
@[simp, grind =] theorem LinearFrac.scale_v (τ : ℝ) (hτ : 0 < τ) :
    (LinearFrac.scale τ hτ).v = 1 := by rfl
theorem LinearFrac.eval_scale (τ : ℝ) (hτ : 0 < τ) (z : ℂ) :
    (LinearFrac.scale τ hτ).eval z = (τ : ℂ) * z := by simp [LinearFrac.eval_apply]

/-- Totalized real scaling `LinearFrac.scale τ` for `0 < τ`, defaulting to `LinearFrac.id`. -/
def LinearFrac.scaleOrId (τ : ℝ) : LinearFrac :=
  if h : 0 < τ then LinearFrac.scale τ h else LinearFrac.id
theorem LinearFrac.scaleOrId_def (τ : ℝ) :
    LinearFrac.scaleOrId τ = if h : 0 < τ then LinearFrac.scale τ h else LinearFrac.id := by rfl
theorem LinearFrac.scaleOrId_eq {τ : ℝ} (hτ : 0 < τ) :
    LinearFrac.scaleOrId τ = LinearFrac.scale τ hτ := by
  rw [LinearFrac.scaleOrId_def]; split_ifs; rfl

/-- Inverse `SU(2)` rotation Möbius transformation `rotMobiusInv v` as a `LinearFrac`. -/
def LinearFrac.ofRotMobiusInv (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) : LinearFrac where
  p := (rotAlpha v : ℂ)
  q := -rotBeta v
  u := star (rotBeta v)
  v := (rotAlpha v : ℂ)
  det_ne_zero := by
    have hmul : rotBeta v * star (rotBeta v) = ((‖rotBeta v‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj' (rotBeta v)
    rw [neg_mul, sub_neg_eq_add, hmul, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      rotAlpha_sq_add_norm_rotBeta_sq hv hv2, Complex.ofReal_one]
    exact one_ne_zero
@[simp, grind =] theorem LinearFrac.ofRotMobiusInv_p (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    (LinearFrac.ofRotMobiusInv v hv hv2).p = (rotAlpha v : ℂ) := by rfl
@[simp, grind =] theorem LinearFrac.ofRotMobiusInv_q (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    (LinearFrac.ofRotMobiusInv v hv hv2).q = -rotBeta v := by rfl
@[simp, grind =] theorem LinearFrac.ofRotMobiusInv_u (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    (LinearFrac.ofRotMobiusInv v hv hv2).u = star (rotBeta v) := by rfl
@[simp, grind =] theorem LinearFrac.ofRotMobiusInv_v (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    (LinearFrac.ofRotMobiusInv v hv hv2).v = (rotAlpha v : ℂ) := by rfl
theorem LinearFrac.eval_ofRotMobiusInv (v : ℝ³) (hv : ‖v‖ = 1)
    (hv2 : v 2 ≠ -1) (z : ℂ) :
    (LinearFrac.ofRotMobiusInv v hv hv2).eval z = rotMobiusInv v z := by
  rw [LinearFrac.eval_apply, LinearFrac.ofRotMobiusInv_p, LinearFrac.ofRotMobiusInv_q,
    LinearFrac.ofRotMobiusInv_u, LinearFrac.ofRotMobiusInv_v, rotMobiusInv_apply, sub_eq_add_neg]

/-- Totalized `ofRotMobiusInv` defaulting to `LinearFrac.id` outside the unit non-south locus. -/
def LinearFrac.ofRotMobiusInvOrId (v : ℝ³) : LinearFrac :=
  if h : ‖v‖ = 1 ∧ v 2 ≠ -1 then LinearFrac.ofRotMobiusInv v h.1 h.2 else LinearFrac.id
theorem LinearFrac.ofRotMobiusInvOrId_def (v : ℝ³) :
    LinearFrac.ofRotMobiusInvOrId v =
      if h : ‖v‖ = 1 ∧ v 2 ≠ -1 then LinearFrac.ofRotMobiusInv v h.1 h.2 else LinearFrac.id := by
  rfl
theorem LinearFrac.ofRotMobiusInvOrId_eq {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    LinearFrac.ofRotMobiusInvOrId v = LinearFrac.ofRotMobiusInv v hv hv2 := by
  rw [LinearFrac.ofRotMobiusInvOrId_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hv, hv2⟩ h

/-- Complex derivative of `m.eval` away from the pole `m.u * z + m.v = 0`. -/
theorem LinearFrac.hasDerivAt_eval (m : LinearFrac) {z : ℂ} (hz : m.u * z + m.v ≠ 0) :
    HasDerivAt m.eval ((m.p * m.v - m.q * m.u) / (m.u * z + m.v) ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ ↦ m.p * w + m.q) m.p z := by
    simpa using ((hasDerivAt_id z).const_mul m.p).add_const m.q
  have hden : HasDerivAt (fun w : ℂ ↦ m.u * w + m.v) m.u z := by
    simpa using ((hasDerivAt_id z).const_mul m.u).add_const m.v
  rw [LinearFrac.eval_def]; convert hnum.div hden hz using 1; ring

/-- Leading weight `L = ‖u‖² + ‖p‖²` in the round metric pullback denominator. -/
def roundPullbackL (m : LinearFrac) : ℝ := ‖m.u‖ ^ 2 + ‖m.p‖ ^ 2
theorem roundPullbackL_def (m : LinearFrac) : roundPullbackL m = ‖m.u‖ ^ 2 + ‖m.p‖ ^ 2 := by rfl
theorem roundPullbackL_pos (m : LinearFrac) : 0 < roundPullbackL m := by
  rw [roundPullbackL_def]
  refine lt_of_le_of_ne (by positivity) fun h ↦ m.det_ne_zero ?_
  have hu : m.u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg ‖m.u‖, sq_nonneg ‖m.p‖]))
  have hp : m.p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg ‖m.u‖, sq_nonneg ‖m.p‖]))
  simp [hu, hp]

/-- Conformal metric center `A = -(ū v + p̄ q) / (‖u‖² + ‖p‖²)`. -/
def roundPullbackCenter (m : LinearFrac) : ℂ :=
  -(star m.u * m.v + star m.p * m.q) / (roundPullbackL m : ℂ)
theorem roundPullbackCenter_def (m : LinearFrac) :
    roundPullbackCenter m = -(star m.u * m.v + star m.p * m.q) / (roundPullbackL m : ℂ) := by rfl

/-- Conformal metric shift `B = ‖p v - q u‖² / (‖u‖² + ‖p‖²)²`. -/
def roundPullbackShift (m : LinearFrac) : ℝ :=
  ‖m.p * m.v - m.q * m.u‖ ^ 2 / (roundPullbackL m) ^ 2
theorem roundPullbackShift_def (m : LinearFrac) :
    roundPullbackShift m = ‖m.p * m.v - m.q * m.u‖ ^ 2 / (roundPullbackL m) ^ 2 := by rfl
theorem roundPullbackShift_pos (m : LinearFrac) : 0 < roundPullbackShift m :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr m.det_ne_zero)) (sq_pos_of_pos (roundPullbackL_pos m))

/-- Conformal metric scale `C = 4 r² B`. -/
def roundPullbackScale (r : ℝ) (m : LinearFrac) : ℝ := 4 * r ^ 2 * roundPullbackShift m
theorem roundPullbackScale_def (r : ℝ) (m : LinearFrac) :
    roundPullbackScale r m = 4 * r ^ 2 * roundPullbackShift m := by rfl
theorem roundPullbackScale_pos {r : ℝ} (hr : 0 < r) (m : LinearFrac) :
    0 < roundPullbackScale r m :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr)) (roundPullbackShift_pos m)

/-- Exact Lagrange completion-of-the-square identity for the round metric pullback denominator. -/
theorem roundPullback_denom_eq (m : LinearFrac) (z : ℂ) :
    ‖m.u * z + m.v‖ ^ 2 + ‖m.p * z + m.q‖ ^ 2 =
      roundPullbackL m * (‖z - roundPullbackCenter m‖ ^ 2 + roundPullbackShift m) := by
  set L : ℝ := roundPullbackL m; have hL : L ≠ 0 := (roundPullbackL_pos m).ne'
  have hmul : (L : ℂ) * (z - roundPullbackCenter m) =
      (L : ℂ) * z + (star m.u * m.v + star m.p * m.q) := by
    rw [roundPullbackCenter_def, mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL),
      sub_neg_eq_add]
  rw [eq_comm, show L * (‖z - roundPullbackCenter m‖ ^ 2 + roundPullbackShift m) =
        (L ^ 2 * ‖z - roundPullbackCenter m‖ ^ 2 + ‖m.p * m.v - m.q * m.u‖ ^ 2) / L by
      rw [show roundPullbackShift m = ‖m.p * m.v - m.q * m.u‖ ^ 2 / L ^ 2 from
        roundPullbackShift_def m]; field_simp [hL], div_eq_iff hL,
    show L ^ 2 * ‖z - roundPullbackCenter m‖ ^ 2 =
        ‖(L : ℂ) * (z - roundPullbackCenter m)‖ ^ 2 by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], hmul]
  simp only [L, roundPullbackL_def, norm_sq_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma firstFundForm_rigid_stereoProj_comp_of_eventuallyEq {σ : ℝ² → ℝ³} {p : ℝ²}
    (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (g : ℂ → ℂ) {g' : ℂ} {r : ℝ} {c : ℝ³}
    (hev : σ =ᶠ[𝓝 p] fun q ↦ Q (stereoProj r (g (ofEucl2 q))) + c)
    (hg : HasDerivAt g g' (ofEucl2 p)) :
    firstFundForm σ p = (4 * r ^ 2 * ‖g'‖ ^ 2 / (1 + ‖g (ofEucl2 p)‖ ^ 2) ^ 2) •
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let e : ℝ² →L[ℝ] ℂ := complexEquivEuclidean2.symm.toContinuousLinearMap
  let z := ofEucl2 p; let u (i : Fin 2) := ofEucl2 (EuclideanSpace.single i (1 : ℝ))
  have hbase : HasFDerivAt (fun q ↦ stereoProj r (g (ofEucl2 q)))
      (r • ((fderiv ℝ weierstrassNormal (g z)).comp
        ((ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ g')).comp e))) p := by
    have hg_eq : g (complexEquivEuclidean2.symm p) = g z := by rw [← ofEucl2_eq_equiv]
    have hcomp0 := HasFDerivAt.comp (g := weierstrassNormal)
      (f := fun q ↦ g (complexEquivEuclidean2.symm q)) p
      (differentiable_weierstrassNormal (g (complexEquivEuclidean2.symm p))).hasFDerivAt
      (((ofEucl2_eq_equiv p ▸ hg).hasFDerivAt.restrictScalars ℝ).comp p e.hasFDerivAt)
    rw [hg_eq] at hcomp0
    simp_rw [stereoProj_def, ofEucl2_eq_equiv]
    exact hcomp0.const_smul r
  have hcomp : HasFDerivAt (fun q ↦ Q (stereoProj r (g (ofEucl2 q))) + c)
      (Q.toContinuousLinearMap.comp (r • ((fderiv ℝ weierstrassNormal (g z)).comp
        ((ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ g')).comp e)))) p :=
    (Q.toContinuousLinearMap.hasFDerivAt.comp p hbase).add_const c
  have htang (i : Fin 2) :
      paramTangent σ p i = Q (r • fderiv ℝ weierstrassNormal (g z) (g' * u i)) := by
    rw [paramTangent_def, hev.fderiv_eq, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm, u, ofEucl2_eq_equiv]; rfl
  ext i j
  rw [firstFundForm_apply, htang i, htang j, Q.inner_map_map, real_inner_smul_left,
    real_inner_smul_right, inner_fderiv_weierstrassNormal]
  have hg' : g' * star g' = ((‖g'‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj' g'
  rw [show (g' * u i) * star (g' * u j) = ((‖g'‖ ^ 2 : ℝ) : ℂ) * (u i * star (u j)) by
      rw [star_mul]; linear_combination (u i * star (u j)) * hg', Complex.re_ofReal_mul]
  fin_cases i <;> fin_cases j <;> simp [u] <;> ring

/-- Local conformal round metric pullback under an eventually-equal rigid motion and chart. -/
theorem firstFundForm_rigid_stereoProj_comp_linearFrac_of_eventuallyEq {σ : ℝ² → ℝ³}
    (r : ℝ) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³) (m : LinearFrac) {z : ℂ} (hz : m.u * z + m.v ≠ 0)
    (hev : σ =ᶠ[𝓝 (toEucl2 z)] fun q ↦ Q (stereoProj r (m.eval (ofEucl2 q))) + c) :
    firstFundForm σ (toEucl2 z) =
      (roundPullbackScale r m /
        (‖z - roundPullbackCenter m‖ ^ 2 + roundPullbackShift m) ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hg : HasDerivAt m.eval ((m.p * m.v - m.q * m.u) / (m.u * z + m.v) ^ 2)
      (ofEucl2 (toEucl2 z)) := by rw [ofEucl2_toEucl2]; exact m.hasDerivAt_eval hz
  rw [firstFundForm_rigid_stereoProj_comp_of_eventuallyEq Q m.eval hev hg, ofEucl2_toEucl2]
  congr 1
  set D : ℂ := m.u * z + m.v; set N : ℂ := m.p * z + m.q
  have hD : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hL : roundPullbackL m ≠ 0 := (roundPullbackL_pos m).ne'
  have hpos : 0 < ‖z - roundPullbackCenter m‖ ^ 2 + roundPullbackShift m :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (roundPullbackShift_pos m)
  have h1m : 1 + ‖m.eval z‖ ^ 2 = (‖D‖ ^ 2 + ‖N‖ ^ 2) / ‖D‖ ^ 2 := by
    rw [LinearFrac.eval_apply, norm_div, div_pow, one_add_div (pow_ne_zero 2 hD)]
  rw [h1m, roundPullback_denom_eq m z, roundPullbackScale_def, roundPullbackShift_def,
    norm_div, norm_pow, div_pow, div_pow, mul_pow]
  field_simp [hD, hL, hpos.ne']

/-- Conformal round metric pullback under a rigid motion and fractional-linear chart. -/
theorem firstFundForm_rigid_stereoProj_comp_linearFrac (r : ℝ) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (c : ℝ³) (m : LinearFrac) {z : ℂ} (hz : m.u * z + m.v ≠ 0) :
    firstFundForm (fun p ↦ Q (stereoProj r (m.eval (ofEucl2 p))) + c) (toEucl2 z) =
      (roundPullbackScale r m /
        (‖z - roundPullbackCenter m‖ ^ 2 + roundPullbackShift m) ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  firstFundForm_rigid_stereoProj_comp_linearFrac_of_eventuallyEq r Q c m hz EventuallyEq.rfl

/-- Disc preimage discriminant `δ = ‖p‖² - R² ‖u‖²`. -/
def discDelta (m : LinearFrac) (R : ℝ) : ℝ := ‖m.p‖ ^ 2 - R ^ 2 * ‖m.u‖ ^ 2
theorem discDelta_def (m : LinearFrac) (R : ℝ) :
    discDelta m R = ‖m.p‖ ^ 2 - R ^ 2 * ‖m.u‖ ^ 2 := by rfl

/-- Center `a = (R² ū v - p̄ q) / δ` of the preimage disc of `closedBall 0 R` under `m`. -/
def discCenter (m : LinearFrac) (R : ℝ) : ℂ :=
  (R ^ 2 * star m.u * m.v - star m.p * m.q) / (discDelta m R : ℂ)
theorem discCenter_def (m : LinearFrac) (R : ℝ) :
    discCenter m R = (R ^ 2 * star m.u * m.v - star m.p * m.q) / (discDelta m R : ℂ) := by rfl

/-- Radius `R' = R ‖p v - q u‖ / δ` of the preimage disc of `closedBall 0 R` under `m`. -/
def discRadius (m : LinearFrac) (R : ℝ) : ℝ := R * ‖m.p * m.v - m.q * m.u‖ / discDelta m R
theorem discRadius_def (m : LinearFrac) (R : ℝ) :
    discRadius m R = R * ‖m.p * m.v - m.q * m.u‖ / discDelta m R := by rfl
theorem discRadius_pos {m : LinearFrac} {R : ℝ} (hR : 0 < R) (hδ : 0 < discDelta m R) :
    0 < discRadius m R := div_pos (mul_pos hR (norm_pos_iff.mpr m.det_ne_zero)) hδ

private lemma linearFrac_disc_sq_identity (m : LinearFrac) {R : ℝ} (hδ : discDelta m R ≠ 0)
    (z : ℂ) :
    discDelta m R ^ 2 * (‖z - discCenter m R‖ ^ 2 - discRadius m R ^ 2) =
      discDelta m R * (‖m.p * z + m.q‖ ^ 2 - R ^ 2 * ‖m.u * z + m.v‖ ^ 2) := by
  set δ : ℝ := discDelta m R
  have hmul : (δ : ℂ) * (z - discCenter m R) =
      (δ : ℂ) * z - (((R ^ 2 : ℝ) : ℂ) * star m.u * m.v - star m.p * m.q) := by
    rw [discCenter_def, mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hδ),
      Complex.ofReal_pow]
  have hrad : δ ^ 2 * discRadius m R ^ 2 = R ^ 2 * ‖m.p * m.v - m.q * m.u‖ ^ 2 := by
    rw [discRadius_def, div_pow, mul_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hδ)]
  rw [mul_sub, hrad, show δ ^ 2 * ‖z - discCenter m R‖ ^ 2 =
      ‖(δ : ℂ) * (z - discCenter m R)‖ ^ 2 by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], hmul]
  simp only [δ, discDelta_def, norm_sq_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- Positive discriminant automatically keeps the pole of `m` outside `closedBall a R'`. -/
theorem LinearFrac.denom_ne_zero_of_mem_closedBall {m : LinearFrac} {R : ℝ} (hR : 0 < R)
    (hδ : 0 < discDelta m R) {z : ℂ}
    (hz : z ∈ Metric.closedBall (discCenter m R) (discRadius m R)) :
    m.u * z + m.v ≠ 0 := fun hden ↦ by
  have hnum : m.p * z + m.q ≠ 0 := fun hnum ↦ m.det_ne_zero (by
    have h := congrArg (m.p * ·) hden; have h' := congrArg (m.u * ·) hnum
    simp only [mul_zero] at h h'; linear_combination h - h')
  have hid := linearFrac_disc_sq_identity m hδ.ne' z
  rw [hden, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hid
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hR' := discRadius_pos hR hδ
  have hsq : ‖z - discCenter m R‖ ^ 2 ≤ discRadius m R ^ 2 := by
    nlinarith [norm_nonneg (z - discCenter m R)]
  nlinarith [sq_pos_of_pos hδ, mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hnum))]

/-- Closed-disc preimage characterization under `LinearFrac` when `discDelta m R > 0`. -/
theorem mem_closedBall_linearFrac_iff {m : LinearFrac} {R : ℝ} (hR : 0 < R)
    (hδ : 0 < discDelta m R) {z : ℂ} (hpole : m.u * z + m.v ≠ 0) :
    m.eval z ∈ Metric.closedBall (0 : ℂ) R ↔
      z ∈ Metric.closedBall (discCenter m R) (discRadius m R) := by
  have hid := linearFrac_disc_sq_identity m hδ.ne' z
  have hden : 0 < ‖m.u * z + m.v‖ := norm_pos_iff.mpr hpole
  have hR' := discRadius_pos hR hδ
  rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_eq_norm,
    LinearFrac.eval_apply, norm_div, div_le_iff₀ hden]
  constructor <;> intro h
  · have h1 : ‖m.p * z + m.q‖ ^ 2 ≤ R ^ 2 * ‖m.u * z + m.v‖ ^ 2 := by
      nlinarith [norm_nonneg (m.p * z + m.q), mul_nonneg hR.le hden.le]
    have h2 : ‖z - discCenter m R‖ ^ 2 ≤ discRadius m R ^ 2 := sub_nonpos.mp
      (nonpos_of_mul_nonpos_right (hid ▸ mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr h1))
        (sq_pos_of_pos hδ))
    nlinarith [norm_nonneg (z - discCenter m R), hR'.le]
  · have h1 : ‖z - discCenter m R‖ ^ 2 ≤ discRadius m R ^ 2 := by
      nlinarith [norm_nonneg (z - discCenter m R)]
    have h2 : ‖m.p * z + m.q‖ ^ 2 ≤ R ^ 2 * ‖m.u * z + m.v‖ ^ 2 := sub_nonpos.mp
      (nonpos_of_mul_nonpos_right (hid.symm ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (sub_nonpos.mpr h1)) hδ)
    nlinarith [norm_nonneg (m.p * z + m.q), mul_nonneg hR.le hden.le]

/-- Open-disc preimage characterization under `LinearFrac` when `discDelta m R > 0`. -/
theorem mem_ball_linearFrac_iff {m : LinearFrac} {R : ℝ} (hR : 0 < R)
    (hδ : 0 < discDelta m R) {z : ℂ} (hpole : m.u * z + m.v ≠ 0) :
    m.eval z ∈ Metric.ball (0 : ℂ) R ↔
      z ∈ Metric.ball (discCenter m R) (discRadius m R) := by
  have hid := linearFrac_disc_sq_identity m hδ.ne' z
  have hden : 0 < ‖m.u * z + m.v‖ := norm_pos_iff.mpr hpole
  have hR' := discRadius_pos hR hδ
  rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm,
    LinearFrac.eval_apply, norm_div, div_lt_iff₀ hden]
  constructor <;> intro h
  · have h1 : ‖m.p * z + m.q‖ ^ 2 < R ^ 2 * ‖m.u * z + m.v‖ ^ 2 := by
      nlinarith [norm_nonneg (m.p * z + m.q), mul_nonneg hR.le hden.le]
    have h2 : ‖z - discCenter m R‖ ^ 2 < discRadius m R ^ 2 := sub_neg.mp
      (neg_of_mul_neg_right (hid ▸ mul_neg_of_pos_of_neg hδ (sub_neg.mpr h1))
        (sq_pos_of_pos hδ).le)
    nlinarith [norm_nonneg (z - discCenter m R), hR'.le]
  · have h1 : ‖z - discCenter m R‖ ^ 2 < discRadius m R ^ 2 := by
      nlinarith [norm_nonneg (z - discCenter m R)]
    have h2 : ‖m.p * z + m.q‖ ^ 2 < R ^ 2 * ‖m.u * z + m.v‖ ^ 2 := sub_neg.mp
      (neg_of_mul_neg_right (hid.symm ▸ mul_neg_of_pos_of_neg (sq_pos_of_pos hδ)
        (sub_neg.mpr h1)) hδ.le)
    nlinarith [norm_nonneg (m.p * z + m.q), mul_nonneg hR.le hden.le]

/-- Circle preimage characterization under `LinearFrac` when `discDelta m R > 0`. -/
theorem mem_sphere_linearFrac_iff {m : LinearFrac} {R : ℝ} (hR : 0 < R)
    (hδ : 0 < discDelta m R) {z : ℂ} (hpole : m.u * z + m.v ≠ 0) :
    m.eval z ∈ Metric.sphere (0 : ℂ) R ↔
      z ∈ Metric.sphere (discCenter m R) (discRadius m R) := by
  have hcl := mem_closedBall_linearFrac_iff hR hδ hpole
  have hbl := mem_ball_linearFrac_iff hR hδ hpole
  simp only [Metric.mem_sphere, Metric.mem_closedBall, Metric.mem_ball] at hcl hbl ⊢
  exact ⟨fun h ↦ le_antisymm (hcl.mp h.le) (not_lt.mp fun hlt ↦ (hbl.mpr hlt).ne h),
    fun h ↦ le_antisymm (hcl.mpr h.le) (not_lt.mp fun hlt ↦ (hbl.mp hlt).ne h)⟩

end LinearFrac

/-! ### 2. Orthogonal rigid frames and inversion-rotation intertwining -/
section RigidFrames

private lemma norm_mulVec_of_orth {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ * M = 1) (x : ℝ³) :
    ‖toLp 2 (M *ᵥ ofLp x)‖ = ‖x‖ := by
  have hsq : ‖toLp 2 (M *ᵥ ofLp x)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    change dotProduct (M *ᵥ ofLp x) (M *ᵥ ofLp x) = dotProduct (ofLp x) (ofLp x)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM,
      Matrix.one_mulVec]
  nlinarith [norm_nonneg (toLp 2 (M *ᵥ ofLp x)), norm_nonneg x]

/-- Linear isometry equivalence of `ℝ³` induced by an orthogonal `3 × 3` matrix `Mᵀ * M = 1`. -/
def orthMatrixEquiv (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ * M = 1) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := by
  have hMM : M * Mᵀ = 1 := _root_.mul_eq_one_comm.mp hM
  refine LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ toLp 2 (M *ᵥ ofLp x)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun a x ↦ by ext i; simp [Matrix.mulVec_smul]
      invFun := fun x ↦ toLp 2 (Mᵀ *ᵥ ofLp x)
      left_inv := fun x ↦ by ext i; simp [Matrix.mulVec_mulVec, hM]
      right_inv := fun x ↦ by ext i; simp [Matrix.mulVec_mulVec, hMM] }
    (fun x ↦ le_of_eq (norm_mulVec_of_orth hM x))
    (fun x ↦ le_of_eq (norm_mulVec_of_orth (by rwa [Matrix.transpose_transpose]) x))

@[simp, grind =] theorem orthMatrixEquiv_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : Mᵀ * M = 1) (x : ℝ³) : orthMatrixEquiv M hM x = toLp 2 (M *ᵥ ofLp x) := by rfl
@[simp, grind =] theorem orthMatrixEquiv_symm_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : Mᵀ * M = 1) (x : ℝ³) : (orthMatrixEquiv M hM).symm x = toLp 2 (Mᵀ *ᵥ ofLp x) := by rfl

/-- Rotation isometry `ℝ³ ≃ₗᵢ[ℝ] ℝ³` sending `e₃` onto a unit vector `v` (`v 2 ≠ -1`). -/
def rotIsometry (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  orthMatrixEquiv (rotMatrix v) (rotMatrix_transpose_mul hv hv2)
theorem rotIsometry_def (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    rotIsometry v hv hv2 = orthMatrixEquiv (rotMatrix v) (rotMatrix_transpose_mul hv hv2) := by rfl
@[simp, grind =] theorem rotIsometry_apply (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) (x : ℝ³) :
    rotIsometry v hv hv2 x = toLp 2 (rotMatrix v *ᵥ ofLp x) := by rfl
theorem rotIsometry_e3 (v : ℝ³) (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    rotIsometry v hv hv2 e3 = v := rotMatrix_mulVec_e3 v

/-- Totalized rotation isometry defaulting to `refl` outside the unit non-south locus. -/
def rotIsometryOrId (v : ℝ³) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  if h : ‖v‖ = 1 ∧ v 2 ≠ -1 then rotIsometry v h.1 h.2 else LinearIsometryEquiv.refl ℝ ℝ³
theorem rotIsometryOrId_def (v : ℝ³) : rotIsometryOrId v =
    if h : ‖v‖ = 1 ∧ v 2 ≠ -1 then rotIsometry v h.1 h.2 else LinearIsometryEquiv.refl ℝ ℝ³ := by
  rfl
theorem rotIsometryOrId_eq {v : ℝ³} (hv : ‖v‖ = 1) (hv2 : v 2 ≠ -1) :
    rotIsometryOrId v = rotIsometry v hv hv2 := by
  rw [rotIsometryOrId_def]; split_ifs with h
  · rfl
  · exact absurd ⟨hv, hv2⟩ h

/-- `SO(3)` half-turn `J = diag(1, -1, -1)` intertwining `w ↦ w⁻¹` with `stereoProj`. -/
def axisFlipIsometry : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  orthMatrixEquiv (Matrix.diagonal ![1, -1, -1]) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
@[simp, grind =] theorem axisFlipIsometry_apply_zero (x : ℝ³) : axisFlipIsometry x 0 = x 0 := by
  rw [axisFlipIsometry, orthMatrixEquiv_apply]; simp [Matrix.mulVec_diagonal]
@[simp, grind =] theorem axisFlipIsometry_apply_one (x : ℝ³) : axisFlipIsometry x 1 = -x 1 := by
  rw [axisFlipIsometry, orthMatrixEquiv_apply]; simp [Matrix.mulVec_diagonal]
@[simp, grind =] theorem axisFlipIsometry_apply_two (x : ℝ³) : axisFlipIsometry x 2 = -x 2 := by
  rw [axisFlipIsometry, orthMatrixEquiv_apply]; simp [Matrix.mulVec_diagonal]
@[simp, grind =] theorem axisFlipIsometry_symm_apply_zero (x : ℝ³) :
    axisFlipIsometry.symm x 0 = x 0 := by
  rw [axisFlipIsometry, orthMatrixEquiv_symm_apply]; simp [Matrix.mulVec_diagonal]
@[simp, grind =] theorem axisFlipIsometry_symm_apply_one (x : ℝ³) :
    axisFlipIsometry.symm x 1 = -x 1 := by
  rw [axisFlipIsometry, orthMatrixEquiv_symm_apply]; simp [Matrix.mulVec_diagonal]
@[simp, grind =] theorem axisFlipIsometry_symm_apply_two (x : ℝ³) :
    axisFlipIsometry.symm x 2 = -x 2 := by
  rw [axisFlipIsometry, orthMatrixEquiv_symm_apply]; simp [Matrix.mulVec_diagonal]

/-- Intertwining identity `J (φ_r(w⁻¹)) = φ_r(w)` for all `w ≠ 0`. -/
theorem axisFlipIsometry_stereoProj_inv (r : ℝ) {w : ℂ} (hw : w ≠ 0) :
    axisFlipIsometry (stereoProj r w⁻¹) = stereoProj r w := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have h1w : 1 + ‖w‖ ^ 2 ≠ 0 := one_add_norm_sq_ne w
  have hre : (w⁻¹).re = w.re / ‖w‖ ^ 2 := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have him : (w⁻¹).im = -w.im / ‖w‖ ^ 2 := by rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
  have hnorm : ‖w⁻¹‖ ^ 2 = (‖w‖ ^ 2)⁻¹ := by rw [norm_inv, inv_pow]
  ext k; fin_cases k
  · simp only [Fin.zero_eta, axisFlipIsometry_apply_zero, stereoProj_apply_zero, hre, hnorm]
    field_simp [hw2, h1w]; ring
  · simp only [Fin.mk_one, axisFlipIsometry_apply_one, stereoProj_apply_one, him, hnorm]
    field_simp [hw2, h1w]; ring
  · simp only [Fin.reduceFinMk, axisFlipIsometry_apply_two, stereoProj_apply_two, hnorm]
    field_simp [hw2, h1w]; ring

end RigidFrames

/-! ### 3. Inductive `SphereTree`, node frames, and `piecewiseStereoProj` -/
section SphereTreeDefs

/-- Inductive hierarchy of intersecting spheres rooted at the level-0 base sphere. -/
inductive SphereTree : Type
  | node (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ) (children : List SphereTree)

/-- Ambient center of the root sphere of a `SphereTree`. -/
@[expose] def SphereTree.center : SphereTree → ℝ³ | .node c _ _ => c
/-- Radius of the root sphere of a `SphereTree`. -/
@[expose] def SphereTree.radius : SphereTree → ℝ | .node _ r _ => r
/-- Direct child subtrees of a `SphereTree`. -/
@[expose] def SphereTree.children : SphereTree → List SphereTree | .node _ _ chs => chs
@[simp, grind =] theorem SphereTree.center_node (c : ℝ³) (r : ℝ) (chs : List SphereTree) :
    (SphereTree.node c r chs).center = c := by rfl
@[simp, grind =] theorem SphereTree.radius_node (c : ℝ³) (r : ℝ) (chs : List SphereTree) :
    (SphereTree.node c r chs).radius = r := by rfl
@[simp, grind =] theorem SphereTree.children_node (c : ℝ³) (r : ℝ) (chs : List SphereTree) :
    (SphereTree.node c r chs).children = chs := by rfl

/-- Rigid ambient frame and global-to-local fractional-linear chart carried at each tree node. -/
structure NodeFrame where
  /-- Orthogonal rigid frame `Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³`. -/
  rot : ℝ³ ≃ₗᵢ[ℝ] ℝ³
  /-- Ambient center of the node sphere. -/
  center : ℝ³
  /-- Radius of the node sphere. -/
  radius : ℝ
  /-- Fractional-linear chart mapping global `z ∈ ℂ` to node-local coordinate. -/
  chart : LinearFrac

/-- Root frame `(id, t.center, t.radius, LinearFrac.id)`. -/
@[expose] def rootFrame (t : SphereTree) : NodeFrame :=
  ⟨LinearIsometryEquiv.refl ℝ ℝ³, t.center, t.radius, LinearFrac.id⟩
theorem rootFrame_def (t : SphereTree) :
    rootFrame t = ⟨LinearIsometryEquiv.refl ℝ ℝ³, t.center, t.radius, LinearFrac.id⟩ := by rfl
@[simp, grind =] theorem rootFrame_rot (t : SphereTree) :
    (rootFrame t).rot = LinearIsometryEquiv.refl ℝ ℝ³ := by rfl
@[simp, grind =] theorem rootFrame_center (t : SphereTree) :
    (rootFrame t).center = t.center := by rfl
@[simp, grind =] theorem rootFrame_radius (t : SphereTree) :
    (rootFrame t).radius = t.radius := by rfl
@[simp, grind =] theorem rootFrame_chart (t : SphereTree) :
    (rootFrame t).chart = LinearFrac.id := by rfl

/-- Unit relative direction `u = d⁻¹ • Q_p⁻¹(c_ch - c_p)` from parent to child in parent frame. -/
@[expose] def childAxis (pf : NodeFrame) (ch : SphereTree) : ℝ³ :=
  (dist pf.center ch.center)⁻¹ • pf.rot.symm (ch.center - pf.center)
theorem childAxis_def (pf : NodeFrame) (ch : SphereTree) :
    childAxis pf ch = (dist pf.center ch.center)⁻¹ • pf.rot.symm (ch.center - pf.center) := by rfl

/-- Inverted rotated fractional-linear chart `w ↦ (rotMobiusInv u (m_p w))⁻¹` for a child disc. -/
@[expose] def childInvDiscChart (pf : NodeFrame) (ch : SphereTree) : LinearFrac :=
  LinearFrac.inv.comp ((LinearFrac.ofRotMobiusInvOrId (childAxis pf ch)).comp pf.chart)
theorem childInvDiscChart_def (pf : NodeFrame) (ch : SphereTree) :
    childInvDiscChart pf ch =
      LinearFrac.inv.comp ((LinearFrac.ofRotMobiusInvOrId (childAxis pf ch)).comp pf.chart) := by
  rfl

/-- Child rigid frame and local fractional-linear chart induced by a parent `NodeFrame`. -/
@[expose] def childFrame (pf : NodeFrame) (ch : SphereTree) : NodeFrame where
  rot := (axisFlipIsometry.trans (rotIsometryOrId (childAxis pf ch))).trans pf.rot
  center := ch.center
  radius := ch.radius
  chart := (LinearFrac.scaleOrId
    (twoAtomScale ch.radius pf.radius (dist pf.center ch.center))⁻¹).comp
    (childInvDiscChart pf ch)
theorem childFrame_def (pf : NodeFrame) (ch : SphereTree) : childFrame pf ch =
    ⟨(axisFlipIsometry.trans (rotIsometryOrId (childAxis pf ch))).trans pf.rot, ch.center,
      ch.radius, (LinearFrac.scaleOrId
        (twoAtomScale ch.radius pf.radius (dist pf.center ch.center))⁻¹).comp
        (childInvDiscChart pf ch)⟩ := by rfl
@[simp, grind =] theorem childFrame_center (pf : NodeFrame) (ch : SphereTree) :
    (childFrame pf ch).center = ch.center := by rfl
@[simp, grind =] theorem childFrame_radius (pf : NodeFrame) (ch : SphereTree) :
    (childFrame pf ch).radius = ch.radius := by rfl

/-- Disc discriminant `δ_ch` of a child sphere in global `ℂ`. -/
@[expose] def childDiscDelta (pf : NodeFrame) (ch : SphereTree) : ℝ :=
  discDelta (childInvDiscChart pf ch)
    (twoAtomRadius₂ ch.radius pf.radius (dist pf.center ch.center))⁻¹
theorem childDiscDelta_def (pf : NodeFrame) (ch : SphereTree) : childDiscDelta pf ch =
    discDelta (childInvDiscChart pf ch)
      (twoAtomRadius₂ ch.radius pf.radius (dist pf.center ch.center))⁻¹ := by rfl

/-- Center `a_ch ∈ ℂ` of a child disc in global `ℂ`. -/
@[expose] def childDiscCenter (pf : NodeFrame) (ch : SphereTree) : ℂ :=
  discCenter (childInvDiscChart pf ch)
    (twoAtomRadius₂ ch.radius pf.radius (dist pf.center ch.center))⁻¹
theorem childDiscCenter_def (pf : NodeFrame) (ch : SphereTree) : childDiscCenter pf ch =
    discCenter (childInvDiscChart pf ch)
      (twoAtomRadius₂ ch.radius pf.radius (dist pf.center ch.center))⁻¹ := by rfl

/-- Radius `R_ch > 0` of a child disc in global `ℂ`. -/
@[expose] def childDiscRadius (pf : NodeFrame) (ch : SphereTree) : ℝ :=
  discRadius (childInvDiscChart pf ch)
    (twoAtomRadius₂ ch.radius pf.radius (dist pf.center ch.center))⁻¹
theorem childDiscRadius_def (pf : NodeFrame) (ch : SphereTree) : childDiscRadius pf ch =
    discRadius (childInvDiscChart pf ch)
      (twoAtomRadius₂ ch.radius pf.radius (dist pf.center ch.center))⁻¹ := by rfl

mutual
/-- Recursive evaluation of the piecewise stereographic projection on a subtree. -/
@[expose] def evalSphereTree (pf : NodeFrame) : SphereTree → ℂ → ℝ³
  | .node _ _ chs, z => evalSphereChildren pf chs z

/-- Helper dispatching `z ∈ ℂ` into the matching child disc or evaluating the parent sphere. -/
@[expose] def evalSphereChildren (pf : NodeFrame) : List SphereTree → ℂ → ℝ³
  | [], z => pf.rot (stereoProj pf.radius (pf.chart.eval z)) + pf.center
  | ch :: rest, z =>
    if dist z (childDiscCenter pf ch) < childDiscRadius pf ch then
      evalSphereTree (childFrame pf ch) ch z
    else evalSphereChildren pf rest z
end

theorem evalSphereTree_node (pf : NodeFrame) (c : ℝ³) (r : ℝ) (chs : List SphereTree) (z : ℂ) :
    evalSphereTree pf (.node c r chs) z = evalSphereChildren pf chs z := by rfl

theorem evalSphereChildren_nil (pf : NodeFrame) (z : ℂ) :
    evalSphereChildren pf [] z = pf.rot (stereoProj pf.radius (pf.chart.eval z)) + pf.center := by
  rfl

theorem evalSphereChildren_cons (pf : NodeFrame) (ch : SphereTree) (rest : List SphereTree)
    (z : ℂ) :
    evalSphereChildren pf (ch :: rest) z =
      if dist z (childDiscCenter pf ch) < childDiscRadius pf ch then
        evalSphereTree (childFrame pf ch) ch z
      else evalSphereChildren pf rest z := by
  rfl

/-- Global piecewise stereographic projection `Φ_{ps} : ℂ → ℝ³` of a `SphereTree`. -/
@[expose] def piecewiseStereoProj (t : SphereTree) (z : ℂ) : ℝ³ := evalSphereTree (rootFrame t) t z
theorem piecewiseStereoProj_def (t : SphereTree) :
    piecewiseStereoProj t = evalSphereTree (rootFrame t) t := by rfl
@[simp, grind =] theorem piecewiseStereoProj_apply (t : SphereTree) (z : ℂ) :
    piecewiseStereoProj t z = evalSphereTree (rootFrame t) t z := by rfl

/-- Geometric validity of a subtree `t` at frame `pf` inside ambient open domain `dom ⊆ ℂ`:
positive radii, proper parent-child intersections, non-antipodal axes, positive disc
discriminants (implying pole avoidance), strict nesting of child closed discs inside `dom`,
and pairwise disjointness of sibling closed discs. -/
@[expose] def SphereTree.ValidAt (pf : NodeFrame) (dom : Set ℂ) : SphereTree → Prop
  | .node c r chs =>
    0 < r ∧ pf.center = c ∧ pf.radius = r ∧
    (∀ ch ∈ chs,
      |ch.radius - r| < dist c ch.center ∧ dist c ch.center < ch.radius + r ∧
      (childAxis pf ch) 2 ≠ -1 ∧ 0 < childDiscDelta pf ch ∧
      Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch) ⊆ dom ∧
      SphereTree.ValidAt (childFrame pf ch)
        (Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)) ch) ∧
    chs.Pairwise fun c₁ c₂ ↦
      Disjoint (Metric.closedBall (childDiscCenter pf c₁) (childDiscRadius pf c₁))
        (Metric.closedBall (childDiscCenter pf c₂) (childDiscRadius pf c₂))

@[simp] theorem SphereTree.ValidAt_node (pf : NodeFrame) (dom : Set ℂ) (c : ℝ³) (r : ℝ)
    (chs : List SphereTree) :
    SphereTree.ValidAt pf dom (.node c r chs) ↔
      0 < r ∧ pf.center = c ∧ pf.radius = r ∧
      (∀ ch ∈ chs,
        |ch.radius - r| < dist c ch.center ∧ dist c ch.center < ch.radius + r ∧
        (childAxis pf ch) 2 ≠ -1 ∧ 0 < childDiscDelta pf ch ∧
        Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch) ⊆ dom ∧
        SphereTree.ValidAt (childFrame pf ch)
          (Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)) ch) ∧
      chs.Pairwise fun c₁ c₂ ↦
        Disjoint (Metric.closedBall (childDiscCenter pf c₁) (childDiscRadius pf c₁))
          (Metric.closedBall (childDiscCenter pf c₂) (childDiscRadius pf c₂)) := by
  rw [SphereTree.ValidAt.eq_1]

/-- Geometric validity of a `SphereTree` rooted at `rootFrame t` over all of `ℂ`. -/
@[expose] def SphereTree.Valid (t : SphereTree) : Prop :=
  SphereTree.ValidAt (rootFrame t) Set.univ t
theorem SphereTree.Valid_def (t : SphereTree) :
    t.Valid = SphereTree.ValidAt (rootFrame t) Set.univ t := by rfl

/-- Flattened data for a non-root sphere patch in Theorem 2.1 (`eqn:metric_form_gen`). -/
structure PatchData where
  /-- Ambient center of this sphere in `ℝ³`. -/
  center : ℝ³
  /-- Radius of this sphere. -/
  radius : ℝ
  /-- Global disc center `a ∈ ℂ`. -/
  discCenter : ℂ
  /-- Global disc radius `R > 0`. -/
  discRadius : ℝ
  /-- Conformal metric center `A ∈ ℂ`. -/
  metricA : ℂ
  /-- Conformal metric shift `B > 0`. -/
  shiftB : ℝ
  /-- Conformal metric scale `C > 0`. -/
  scaleC : ℝ
  /-- Open exposed domain `ball a R \ ⋃ child, closedBall a_child R_child`. -/
  exposedDom : Set ℂ

mutual
/-- Collect all non-root patch data beneath a node at frame `pf`. -/
@[expose] def patchesFrom (pf : NodeFrame) : SphereTree → List PatchData
  | .node _ _ chs => patchesFromChildren pf chs

/-- Helper collecting patches from a list of direct children and their descendants. -/
@[expose] def patchesFromChildren (pf : NodeFrame) : List SphereTree → List PatchData
  | [] => []
  | ch :: rest =>
    let cf := childFrame pf ch; let a := childDiscCenter pf ch; let R := childDiscRadius pf ch
    { center := ch.center, radius := ch.radius, discCenter := a, discRadius := R,
      metricA := roundPullbackCenter cf.chart, shiftB := roundPullbackShift cf.chart,
      scaleC := roundPullbackScale ch.radius cf.chart,
      exposedDom := Metric.ball a R \ ⋃ gc ∈ ch.children,
        Metric.closedBall (childDiscCenter cf gc) (childDiscRadius cf gc) } ::
      (patchesFrom cf ch ++ patchesFromChildren pf rest)
end

theorem patchesFrom_node (pf : NodeFrame) (c : ℝ³) (r : ℝ) (chs : List SphereTree) :
    patchesFrom pf (.node c r chs) = patchesFromChildren pf chs := by
  rfl

theorem patchesFromChildren_nil (pf : NodeFrame) :
    patchesFromChildren pf [] = [] := by
  rfl

theorem patchesFromChildren_cons (pf : NodeFrame) (ch : SphereTree) (rest : List SphereTree) :
    patchesFromChildren pf (ch :: rest) =
      let cf := childFrame pf ch; let a := childDiscCenter pf ch; let R := childDiscRadius pf ch
      { center := ch.center, radius := ch.radius, discCenter := a, discRadius := R,
        metricA := roundPullbackCenter cf.chart, shiftB := roundPullbackShift cf.chart,
        scaleC := roundPullbackScale ch.radius cf.chart,
        exposedDom := Metric.ball a R \ ⋃ gc ∈ ch.children,
          Metric.closedBall (childDiscCenter cf gc) (childDiscRadius cf gc) } ::
        (patchesFrom cf ch ++ patchesFromChildren pf rest) := by
  rfl

/-- Flattened list of all non-root patches of a `SphereTree`. -/
@[expose] def SphereTree.patches (t : SphereTree) : List PatchData := patchesFrom (rootFrame t) t
theorem SphereTree.patches_def (t : SphereTree) : t.patches = patchesFrom (rootFrame t) t := by rfl

/-- Open exposed domain `ℂ \ ⋃ ch ∈ t.children, closedBall a_ch R_ch` of the root sphere. -/
@[expose] def SphereTree.rootExposedDom (t : SphereTree) : Set ℂ :=
  Set.univ \ ⋃ ch ∈ t.children,
    Metric.closedBall (childDiscCenter (rootFrame t) ch) (childDiscRadius (rootFrame t) ch)
theorem SphereTree.rootExposedDom_def (t : SphereTree) :
    t.rootExposedDom = Set.univ \ ⋃ ch ∈ t.children,
      Metric.closedBall (childDiscCenter (rootFrame t) ch) (childDiscRadius (rootFrame t) ch) := by
  rfl

end SphereTreeDefs
end
end Papers.arxiv_2201_04230
