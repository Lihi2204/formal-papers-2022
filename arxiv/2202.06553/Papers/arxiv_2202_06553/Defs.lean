module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, A. Ebadian, S. Esmaeili,
   "Composition operators on Harmonic Bloch-type spaces", arXiv:2202.06553,
   https://arxiv.org/abs/2202.06553. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
public import PaperLib.Analysis.Complex.HarmonicBloch.Basic
public import PaperLib.Analysis.Complex.HarmonicBloch.Defs
public import PaperLib.Analysis.Complex.HarmonicBloch.RadialDilation
public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Shared Definitions and Operator Infrastructure for `arxiv-2202.06553`

Defines the paper's core notions on canonical `PaperLib` and `TauCeti` carriers:
the hyperbolic-weight ratio `tauWeight`, disk automorphisms `IsDiscAutomorphism` (and
Schwarz–Pick equality rigidity), iteration sequences `IsIterationSequence`, the harmonic
order-`m` vanishing subspace `harmonicBlochOrderSubspace`, composition isometries
`IsCompositionIsometry`, rotation/half-`I` composition operators on `HarmonicBlochSpace α` and
`LittleHarmonicBlochSpace α`, and the Möbius harmonic test functions `moebiusSymmTest`.

## Main declarations

* `Papers.arxiv_2202_06553.tauWeight`: hyperbolic derivative ratio $\tau_{\varphi, \alpha}(z)$.
* `Papers.arxiv_2202_06553.IsDiscAutomorphism`,
  `Papers.arxiv_2202_06553.tauWeight_one_eq_one_iff_isDiscAutomorphism`:
  unit-disk automorphisms and Schwarz–Pick equality rigidity.
* `Papers.arxiv_2202_06553.IsIterationSequence`: forward iteration sequences $(z_k)$.
* `Papers.arxiv_2202_06553.harmonicBlochOrderSubspace`,
  `Papers.arxiv_2202_06553.evalSubspaceCLM`: harmonic order-`m` vanishing subspace.
* `Papers.arxiv_2202_06553.IsCompositionIsometry`:
  isometric composition predicate on $HB(\alpha)$.
* `Papers.arxiv_2202_06553.rotationCLM`, `Papers.arxiv_2202_06553.littleRotationCLM`,
  `Papers.arxiv_2202_06553.halfICompCLM`, `Papers.arxiv_2202_06553.halfILittleCompCLM`:
  rotational and compact `(I / 2) * z` composition operators on $HB(\alpha)$ and $HB_0(\alpha)$.
* `Papers.arxiv_2202_06553.discMoebius`, `Papers.arxiv_2202_06553.moebiusSymmTest`:
  disc Möbius involutions and symmetric harmonic test functions.

## Source correspondence

Corresponds to the definitions and standing notation in `main.tex`
(`arXiv:2202.06553`, Section 1 lines 71–160 and Section 2 lines 308–335).

## Formalization Notes

In `main.tex:156`, $HB_m(\alpha) := z^m HB(\alpha)$ is not a harmonic subspace for $m \ge 1$ since
$z \bar z$ is not harmonic; `harmonicBlochOrderSubspace` formalizes the harmonic zero-of-order-$m$
description at `main.tex:157`.
-/

public section

namespace Papers.arxiv_2202_06553

open Complex Filter InnerProductSpace Metric PaperLib.Complex Set Topology
open scoped ComplexConjugate Real

section PrivateHelpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma one_sub_star_mul_ne_zero {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (1 : ℂ) - star a * z ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp ha)

private lemma eventuallyEq_on_ball {f g : ℂ → ℂ} (heq : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩

end PrivateHelpers

/-! ### 1. Hyperbolic Weight Ratio `tauWeight` and Disk Automorphisms -/

section WeightAndAutomorphisms

/-- The weighted hyperbolic derivative distortion ratio
$\tau_{\varphi, \alpha}(z) = \frac{(1 - |z|^2)^\alpha |\varphi'(z)|}{(1 - |\varphi(z)|^2)^\alpha}$.
-/
noncomputable def tauWeight (α : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2) ^ α

/-- Function-level unfolding of `tauWeight`. -/
lemma tauWeight_def (α : ℝ) (φ : ℂ → ℂ) :
    tauWeight α φ = fun z ↦ (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2) ^ α := by
  rfl

/-- Pointwise unfolding of `tauWeight`. -/
@[simp, grind =]
lemma tauWeight_apply (α : ℝ) (φ : ℂ → ℂ) (z : ℂ) :
    tauWeight α φ z = (1 - ‖z‖ ^ 2) ^ α * ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2) ^ α := by
  rfl

/-- Nonnegativity of `tauWeight α φ z` for `z ∈ ball 0 1` and `φ z ∈ ball 0 1`. -/
lemma tauWeight_nonneg (α : ℝ) {φ : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hφz : φ z ∈ ball (0 : ℂ) 1) : 0 ≤ tauWeight α φ z := by
  rw [tauWeight_apply]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le α) (norm_nonneg _))
    (Real.rpow_nonneg (one_sub_norm_sq_pos hφz).le α)

/-- Equivalence of `tauWeight` with the ratio form used in `HarmonicBlochSpace.compCLMOfBound`. -/
lemma tauWeight_eq_div_mul (α : ℝ) (φ : ℂ → ℂ) (z : ℂ) :
    tauWeight α φ z = (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ := by
  rw [tauWeight_apply]; ring

/-- Schwarz–Pick bound: for any holomorphic self-map `φ` of the open unit disk,
`tauWeight 1 φ z ≤ 1` for every `z ∈ ball 0 1`. -/
theorem tauWeight_one_le_one {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    tauWeight 1 φ z ≤ 1 := by
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff hφ_maps hz
  have hmul : (1 - ‖z‖ ^ 2) * (‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2)) ≤ 1 := by
    calc (1 - ‖z‖ ^ 2) * (‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2))
        ≤ (1 - ‖z‖ ^ 2) * (1 / (1 - ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left hsp hz_pos.le
      _ = 1 := by field_simp [hz_pos.ne']
  simpa [tauWeight_apply, mul_div_assoc] using hmul

/-- A map `φ : ℂ → ℂ` is a biholomorphic automorphism of the open unit disk `ball 0 1`
if it agrees on `ball 0 1` with `z ↦ u * ((z - a) / (1 - conj a * z))` for some `u : Circle` and
`a : Complex.UnitDisc`. -/
def IsDiscAutomorphism (φ : ℂ → ℂ) : Prop :=
  ∃ (u : Circle) (a : Complex.UnitDisc),
    EqOn φ (fun z : ℂ ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - star (a : ℂ) * z))) (ball (0 : ℂ) 1)

/-- Definitional unfolding of `IsDiscAutomorphism`. -/
lemma isDiscAutomorphism_def (φ : ℂ → ℂ) :
    IsDiscAutomorphism φ =
      ∃ (u : Circle) (a : Complex.UnitDisc),
        EqOn φ (fun z : ℂ ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - star (a : ℂ) * z)))
          (ball (0 : ℂ) 1) := by
  rfl

/-- Equivalence characterization of `IsDiscAutomorphism`. -/
@[simp, grind =]
lemma isDiscAutomorphism_iff {φ : ℂ → ℂ} :
    IsDiscAutomorphism φ ↔
      ∃ (u : Circle) (a : Complex.UnitDisc),
        EqOn φ (fun z : ℂ ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - star (a : ℂ) * z)))
          (ball (0 : ℂ) 1) := by
  exact Iff.rfl

/-- Invariance of `IsDiscAutomorphism` under `EqOn` agreement on `ball 0 1`. -/
lemma IsDiscAutomorphism.congr {φ₁ φ₂ : ℂ → ℂ} (h : IsDiscAutomorphism φ₁)
    (heq : EqOn φ₁ φ₂ (ball (0 : ℂ) 1)) : IsDiscAutomorphism φ₂ := by
  rcases h with ⟨u, a, hφ⟩
  exact ⟨u, a, heq.symm.trans hφ⟩

/-- Every disk rotation is a disk automorphism. -/
lemma isDiscAutomorphism_of_isDiscRotation {φ : ℂ → ℂ} (h : IsDiscRotation φ) :
    IsDiscAutomorphism φ := by
  rcases isDiscRotation_iff_exists_norm_eq_one.mp h with ⟨u, hu, heq⟩
  refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, 0, fun z hz ↦ ?_⟩
  simpa using heq hz

/-- A disk automorphism fixing the origin is a disk rotation. -/
theorem isDiscRotation_of_isDiscAutomorphism_of_map_zero {φ : ℂ → ℂ}
    (h : IsDiscAutomorphism φ) (h0 : φ 0 = 0) : IsDiscRotation φ := by
  rcases h with ⟨u, a, heq⟩
  have hval := heq (mem_ball_self one_pos)
  dsimp only at hval
  rw [h0, zero_sub, mul_zero, sub_zero, div_one] at hval
  have hu_ne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have ha0 : (a : ℂ) = 0 := by
    have : (u : ℂ) * (-(a : ℂ)) = 0 := hval.symm
    rcases mul_eq_zero.mp this with hu0 | ha
    · exact absurd hu0 hu_ne
    · exact neg_eq_zero.mp ha
  refine isDiscRotation_iff_exists_norm_eq_one.mpr ⟨(u : ℂ), Circle.norm_coe u, fun z hz ↦ ?_⟩
  simpa [ha0] using heq hz

/-- Equivalence between `IsDiscAutomorphism φ` and membership in `TauCeti.unitDiscAut`. -/
lemma isDiscAutomorphism_iff_exists_unitDiscAut {φ : ℂ → ℂ} :
    IsDiscAutomorphism φ ↔
      ∃ e ∈ TauCeti.unitDiscAut, ∀ z : Complex.UnitDisc, φ z = (e z : ℂ) := by
  constructor
  · rintro ⟨u, a, heq⟩
    refine ⟨TauCeti.unitDiscStandardAutomorphismEquiv u a,
      TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a, fun z ↦ ?_⟩
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply]
    exact heq (mem_ball_zero_iff.mpr z.norm_lt_one)
  · rintro ⟨e, he, hfe⟩
    obtain ⟨u, a, rfl⟩ := TauCeti.mem_unitDiscAut_iff.mp he
    refine ⟨u, a, fun z hz ↦ ?_⟩
    have h1 := hfe (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at h1
    exact h1

/-- Any disk automorphism is holomorphic on `ball 0 1` and maps `ball 0 1` into itself. -/
lemma isDiscAutomorphism_differentiableOn_and_mapsTo {φ : ℂ → ℂ} (h : IsDiscAutomorphism φ) :
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  rcases h with ⟨u, a, heq⟩
  have hd : DifferentiableOn ℂ
      (fun z : ℂ ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - star (a : ℂ) * z))) (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a
  refine ⟨hd.congr fun z hz ↦ heq hz, fun z hz ↦ ?_⟩
  rw [heq hz]
  have hz_ball := (TauCeti.unitDiscStandardAutomorphismEquiv u a
    (Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz))).norm_lt_one
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hz_ball
  exact mem_ball_zero_iff.mpr hz_ball

/-- Every disk automorphism has `tauWeight 1 φ z = 1` at every `z ∈ ball 0 1`. -/
theorem tauWeight_one_eq_one_of_isDiscAutomorphism {φ : ℂ → ℂ} (h : IsDiscAutomorphism φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : tauWeight 1 φ z = 1 := by
  rcases h with ⟨u, a, heq⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha1 : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
  have hden : (1 : ℂ) - star (a : ℂ) * z ≠ 0 :=
    one_sub_star_mul_ne_zero (mem_ball_zero_iff.mpr ha1) hz
  let f : ℂ → ℂ := fun w ↦ (u : ℂ) * ((w - (a : ℂ)) / (1 - star (a : ℂ) * w))
  have hm_deriv : HasDerivAt (fun w : ℂ ↦ (w - (a : ℂ)) / (1 - star (a : ℂ) * w))
      ((1 - star (a : ℂ) * (a : ℂ)) / (1 - star (a : ℂ) * z) ^ 2) z :=
    TauCeti.hasDerivAt_unitDiscMoebiusFormula (a : ℂ) z hden
  have hf_deriv : HasDerivAt f
      ((u : ℂ) * ((1 - star (a : ℂ) * (a : ℂ)) / (1 - star (a : ℂ) * z) ^ 2)) z :=
    hm_deriv.const_mul (u : ℂ)
  have hderiv_eq : deriv φ z = deriv f z :=
    (eventuallyEq_on_ball heq hz).deriv_eq
  have hφz_eq : φ z = f z := heq hz
  rw [tauWeight_apply, Real.rpow_one, Real.rpow_one, hderiv_eq, hf_deriv.deriv, hφz_eq]
  have hnorm_u : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have h1a : 0 ≤ 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (a : ℂ)]
  have hnorm_num : ‖(1 : ℂ) - star (a : ℂ) * (a : ℂ)‖ = 1 - ‖(a : ℂ)‖ ^ 2 := by
    have hca : (1 : ℂ) - star (a : ℂ) * (a : ℂ) = (((1 - ‖(a : ℂ)‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; ring
    rw [hca, Complex.norm_real, Real.norm_of_nonneg h1a]
  have hnorm_fz : 1 - ‖f z‖ ^ 2 =
      (1 - ‖(a : ℂ)‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - star (a : ℂ) * z‖ ^ 2 := by
    have hfz_norm : ‖f z‖ = ‖z - (a : ℂ)‖ / ‖(1 : ℂ) - star (a : ℂ) * z‖ := by
      simp [f, hnorm_u]
    rw [hfz_norm, div_pow, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr hden)).ne']
    have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (a : ℂ)
    rw [show starRingEnd ℂ (a : ℂ) = star (a : ℂ) from rfl] at hsq
    rw [hsq, mul_comm (1 - ‖z‖ ^ 2) (1 - ‖(a : ℂ)‖ ^ 2)]
  have h1a_pos : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (a : ℂ)]
  have hden_pos : 0 < ‖(1 : ℂ) - star (a : ℂ) * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  rw [norm_mul, hnorm_u, one_mul, norm_div, hnorm_num, norm_pow, hnorm_fz]
  field_simp [h1a_pos.ne', hden_pos.ne', h1z_pos.ne']

/-- Schwarz–Pick derivative rigidity: for a holomorphic self-map `φ` of `ball 0 1` and
`z₀ ∈ ball 0 1`, `tauWeight 1 φ z₀ = 1` if and only if `φ` is a disk automorphism. -/
theorem tauWeight_one_eq_one_iff_isDiscAutomorphism {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    tauWeight 1 φ z₀ = 1 ↔ IsDiscAutomorphism φ := by
  constructor
  · intro heq
    have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have hφz₀1 : ‖φ z₀‖ < 1 := mem_ball_zero_iff.mp (hφ_maps hz₀)
    obtain ⟨hg_diff, hg_maps, hg_zero⟩ :=
      TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
        hφ_diff hφ_maps hz₀1
    have hg_schw : IsSchwarzMap (TauCeti.schwarzPickConjugate φ z₀) :=
      isSchwarzMap_iff.mpr ⟨hg_diff, hg_maps, hg_zero⟩
    have hφ_at : HasDerivAt φ (deriv φ z₀) z₀ :=
      (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
    have hp_outer : (1 : ℂ) - starRingEnd ℂ (φ z₀) * φ z₀ ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hφz₀1.le hφz₀1
    have hg_deriv := (TauCeti.hasDerivAt_schwarzPickConjugate_zero hp_outer hφ_at).deriv
    have hg_norm : ‖deriv (TauCeti.schwarzPickConjugate φ z₀) 0‖ = 1 := by
      rw [hg_deriv, norm_div, norm_mul,
        TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hz₀1.le,
        TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hφz₀1.le]
      simpa [tauWeight_apply, mul_comm] using heq
    have hg_rot : IsDiscRotation (TauCeti.schwarzPickConjugate φ z₀) :=
      (norm_deriv_zero_eq_one_iff_isDiscRotation hg_schw).mp hg_norm
    rcases isDiscRotation_iff_exists_norm_eq_one.mp hg_rot with ⟨u, hu, hgu⟩
    let uC : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    let a₀ : Complex.UnitDisc := Complex.UnitDisc.mk z₀ hz₀1
    let b₀ : Complex.UnitDisc := Complex.UnitDisc.mk (φ z₀) hφz₀1
    let e_src : Equiv.Perm Complex.UnitDisc := TauCeti.unitDiscMoebiusEquiv a₀
    let e_tgt : Equiv.Perm Complex.UnitDisc := TauCeti.unitDiscMoebiusEquiv b₀
    let e_rot : Equiv.Perm Complex.UnitDisc :=
      TauCeti.unitDiscStandardAutomorphismEquiv uC 0
    let e : Equiv.Perm Complex.UnitDisc := e_tgt.symm * (e_rot * e_src)
    have he_mem : e ∈ TauCeti.unitDiscAut := by
      refine Subgroup.mul_mem _ (Subgroup.inv_mem _ ?_) (Subgroup.mul_mem _ ?_ ?_)
      · rw [show e_tgt = TauCeti.unitDiscStandardAutomorphismEquiv 1 b₀ from
          (TauCeti.unitDiscStandardAutomorphismEquiv_one b₀).symm]
        exact TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut 1 b₀
      · exact TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut uC 0
      · rw [show e_src = TauCeti.unitDiscStandardAutomorphismEquiv 1 a₀ from
          (TauCeti.unitDiscStandardAutomorphismEquiv_one a₀).symm]
        exact TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut 1 a₀
    refine isDiscAutomorphism_iff_exists_unitDiscAut.mpr ⟨e, he_mem, fun z ↦ ?_⟩
    have hz_ball : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr z.norm_lt_one
    let fz : Complex.UnitDisc :=
      Complex.UnitDisc.mk (φ (z : ℂ)) (mem_ball_zero_iff.mp (hφ_maps hz_ball))
    have hconj_eq : TauCeti.schwarzPickConjugate φ z₀ (e_src z : ℂ) = u * (e_src z : ℂ) :=
      hgu (mem_ball_zero_iff.mpr (e_src z).norm_lt_one)
    have hsrc_cancel :
        (((e_src z : ℂ) - (-z₀)) / (1 - starRingEnd ℂ (-z₀) * (e_src z : ℂ))) = (z : ℂ) := by
      have hmoeb : (e_src z : ℂ) = (TauCeti.unitDiscMoebius a₀ z : ℂ) := by
        dsimp only [e_src]; rw [TauCeti.unitDiscMoebiusEquiv_apply]
      have hcomp := congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ))
        (congrFun (TauCeti.unitDiscMoebius_neg_comp_unitDiscMoebius a₀) z)
      simp only [Function.comp_apply, id_eq] at hcomp
      rw [TauCeti.coe_unitDiscMoebius, ← hmoeb] at hcomp
      simpa [a₀] using hcomp
    have hconj_lhs : TauCeti.schwarzPickConjugate φ z₀ (e_src z : ℂ) =
        (e_tgt fz : ℂ) := by
      rw [TauCeti.schwarzPickConjugate_def, Function.comp_apply, Function.comp_apply, hsrc_cancel]
      have het : (e_tgt fz : ℂ) = (TauCeti.unitDiscMoebius b₀ fz : ℂ) := by
        dsimp only [e_tgt]; rw [TauCeti.unitDiscMoebiusEquiv_apply]
      rw [het, TauCeti.coe_unitDiscMoebius]
      rfl
    have he_rot_val : (e_rot (e_src z) : ℂ) = u * (e_src z : ℂ) := by
      dsimp only [e_rot]
      rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply]
      simp [uC]
    have hetgt_eq : e_tgt fz = e_rot (e_src z) := by
      apply Complex.UnitDisc.coe_injective
      rw [← hconj_lhs, hconj_eq, he_rot_val]
    have hfinal : fz = e z := by
      change fz = e_tgt.symm (e_rot (e_src z))
      exact e_tgt.eq_symm_apply.mpr hetgt_eq
    exact congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ)) hfinal
  · intro h
    exact tauWeight_one_eq_one_of_isDiscAutomorphism h hz₀

/-- Strict Schwarz–Pick inequality for non-automorphisms. -/
theorem tauWeight_one_lt_one_of_not_isDiscAutomorphism {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnot : ¬ IsDiscAutomorphism φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    tauWeight 1 φ z < 1 := by
  refine lt_of_le_of_ne (tauWeight_one_le_one hφ_diff hφ_maps hz) fun heq ↦ hnot ?_
  exact (tauWeight_one_eq_one_iff_isDiscAutomorphism hφ_diff hφ_maps hz).mp heq

end WeightAndAutomorphisms

/-! ### 2. Iteration Sequences and Order-`m` Harmonic Subspaces -/

section IterationAndOrderSubspace

/-- An iteration sequence `(z_k)_{k=-K}^\infty` in `ball 0 1` generated by `φ : ℂ → ℂ`. -/
def IsIterationSequence (φ : ℂ → ℂ) (K : ℕ) (z : ℤ → ℂ) : Prop :=
  (∀ k : ℤ, -(K : ℤ) ≤ k → z k ∈ ball (0 : ℂ) 1) ∧
    (∀ k : ℤ, -(K : ℤ) ≤ k → z (k + 1) = φ (z k))

/-- Definitional unfolding of `IsIterationSequence`. -/
lemma isIterationSequence_def (φ : ℂ → ℂ) (K : ℕ) (z : ℤ → ℂ) :
    IsIterationSequence φ K z =
      ((∀ k : ℤ, -(K : ℤ) ≤ k → z k ∈ ball (0 : ℂ) 1) ∧
        (∀ k : ℤ, -(K : ℤ) ≤ k → z (k + 1) = φ (z k))) := by
  rfl

/-- Logical equivalence unfolding `IsIterationSequence`. -/
@[simp, grind =]
lemma isIterationSequence_iff {φ : ℂ → ℂ} {K : ℕ} {z : ℤ → ℂ} :
    IsIterationSequence φ K z ↔
      (∀ k : ℤ, -(K : ℤ) ≤ k → z k ∈ ball (0 : ℂ) 1) ∧
        (∀ k : ℤ, -(K : ℤ) ≤ k → z (k + 1) = φ (z k)) := by
  exact Iff.rfl

/-- Closed harmonic subspace of `HarmonicBlochSpace α` consisting of functions having a zero of
order at least `m` at `0` (i.e., vanishing at `0` for `m ≥ 1` and having vanishing Wirtinger
Taylor derivatives of order `< m - 1` at `0`). -/
noncomputable def harmonicBlochOrderSubspace (α : ℝ) (m : ℕ) :
    Submodule ℂ (HarmonicBlochSpace α) where
  carrier := {f : HarmonicBlochSpace α |
    (1 ≤ m → f 0 = 0) ∧
      ∀ k : ℕ, k + 1 < m →
        iteratedDeriv k (planarWirtingerDeriv f) 0 = 0 ∧
          iteratedDeriv k (fun z ↦ star (planarWirtingerDerivBar f z)) 0 = 0}
  zero_mem' := by
    refine ⟨fun _ ↦ HarmonicBlochSpace.zero_apply 0, fun k _ ↦ ?_⟩
    have h0 : (⇑(0 : HarmonicBlochSpace α) : ℂ → ℂ) = 0 := funext HarmonicBlochSpace.zero_apply
    have hw1 : planarWirtingerDeriv (0 : HarmonicBlochSpace α) = 0 := by
      ext z; rw [h0]; simp [planarWirtingerDeriv_eq_fderiv]
    have hw2 : (fun z ↦ star (planarWirtingerDerivBar (0 : HarmonicBlochSpace α) z)) = 0 := by
      ext z; rw [h0]; simp [planarWirtingerDerivBar_eq_fderiv]
    rw [hw1, hw2, iteratedDeriv_const_zero]
    exact ⟨rfl, rfl⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun hm ↦ ?_, fun k hk ↦ ?_⟩
    · rw [HarmonicBlochSpace.add_apply, hf.1 hm, hg.1 hm, add_zero]
    · have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
      have hev1 : planarWirtingerDeriv (⇑(f + g)) =ᶠ[𝓝 0]
          fun z ↦ planarWirtingerDeriv f z + planarWirtingerDeriv g z := by
        filter_upwards [hball] with z hz
        have hfun : (⇑(f + g) : ℂ → ℂ) = fun w ↦ f w + g w := funext fun w ↦
          HarmonicBlochSpace.add_apply f g w
        rw [hfun]
        exact planarWirtingerDeriv_add (f.differentiableAt_real hz) (g.differentiableAt_real hz)
      have hev2 : (fun z ↦ star (planarWirtingerDerivBar (⇑(f + g)) z)) =ᶠ[𝓝 0]
          fun z ↦ star (planarWirtingerDerivBar f z) + star (planarWirtingerDerivBar g z) := by
        filter_upwards [hball] with z hz
        have hfun : (⇑(f + g) : ℂ → ℂ) = fun w ↦ f w + g w := funext fun w ↦
          HarmonicBlochSpace.add_apply f g w
        rw [hfun, planarWirtingerDerivBar_add (f.differentiableAt_real hz)
          (g.differentiableAt_real hz), star_add]
      have haf : AnalyticAt ℂ (planarWirtingerDeriv f) 0 :=
        f.analyticOnNhd_planarWirtingerDeriv 0 (mem_ball_self one_pos)
      have hag : AnalyticAt ℂ (planarWirtingerDeriv g) 0 :=
        g.analyticOnNhd_planarWirtingerDeriv 0 (mem_ball_self one_pos)
      have hbf : AnalyticAt ℂ (fun z ↦ star (planarWirtingerDerivBar f z)) 0 :=
        f.analyticOnNhd_conj_planarWirtingerDerivBar 0 (mem_ball_self one_pos)
      have hbg : AnalyticAt ℂ (fun z ↦ star (planarWirtingerDerivBar g z)) 0 :=
        g.analyticOnNhd_conj_planarWirtingerDerivBar 0 (mem_ball_self one_pos)
      refine ⟨?_, ?_⟩
      · rw [hev1.iteratedDeriv_eq]
        change iteratedDeriv k (planarWirtingerDeriv f + planarWirtingerDeriv g) 0 = 0
        rw [iteratedDeriv_add (haf.contDiffAt.of_le le_top)
          (hag.contDiffAt.of_le le_top), (hf.2 k hk).1, (hg.2 k hk).1, add_zero]
      · rw [hev2.iteratedDeriv_eq]
        change iteratedDeriv k
          ((fun z ↦ star (planarWirtingerDerivBar f z)) +
            fun z ↦ star (planarWirtingerDerivBar g z)) 0 = 0
        rw [iteratedDeriv_add (hbf.contDiffAt.of_le le_top)
          (hbg.contDiffAt.of_le le_top), (hf.2 k hk).2, (hg.2 k hk).2, add_zero]
  smul_mem' c f hf := by
    refine ⟨fun hm ↦ ?_, fun k hk ↦ ?_⟩
    · rw [HarmonicBlochSpace.smul_apply, hf.1 hm, mul_zero]
    · have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
      have hev1 : planarWirtingerDeriv (⇑(c • f)) =ᶠ[𝓝 0]
          fun z ↦ c * planarWirtingerDeriv f z := by
        filter_upwards [hball] with z _
        have hfun : (⇑(c • f) : ℂ → ℂ) = fun w ↦ c * f w := funext fun w ↦
          HarmonicBlochSpace.smul_apply c f w
        rw [hfun, Complex.planarWirtingerDeriv_const_mul_apply]
      have hev2 : (fun z ↦ star (planarWirtingerDerivBar (⇑(c • f)) z)) =ᶠ[𝓝 0]
          fun z ↦ star c * star (planarWirtingerDerivBar f z) := by
        filter_upwards [hball] with z _
        have hfun : (⇑(c • f) : ℂ → ℂ) = fun w ↦ c * f w := funext fun w ↦
          HarmonicBlochSpace.smul_apply c f w
        rw [hfun, Complex.planarWirtingerDerivBar_const_mul_apply, star_mul']
      refine ⟨?_, ?_⟩
      · rw [hev1.iteratedDeriv_eq, iteratedDeriv_const_mul_field, (hf.2 k hk).1, mul_zero]
      · rw [hev2.iteratedDeriv_eq, iteratedDeriv_const_mul_field, (hf.2 k hk).2, mul_zero]

/-- Membership characterization for `harmonicBlochOrderSubspace`. -/
@[simp, grind =]
lemma mem_harmonicBlochOrderSubspace_iff {α : ℝ} {m : ℕ} {f : HarmonicBlochSpace α} :
    f ∈ harmonicBlochOrderSubspace α m ↔
      (1 ≤ m → f 0 = 0) ∧
        ∀ k : ℕ, k + 1 < m →
          iteratedDeriv k (planarWirtingerDeriv f) 0 = 0 ∧
            iteratedDeriv k (fun z ↦ star (planarWirtingerDerivBar f z)) 0 = 0 := by
  exact Iff.rfl

/-- Every harmonic monomial `z^m` of degree `m` belongs to `harmonicBlochOrderSubspace α m`. -/
theorem monomial_mem_harmonicBlochOrderSubspace {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    HarmonicBlochSpace.monomial hα m ∈ harmonicBlochOrderSubspace α m := by
  refine mem_harmonicBlochOrderSubspace_iff.mpr ⟨fun hm ↦ ?_, fun k hk ↦ ?_⟩
  · rw [HarmonicBlochSpace.monomial_apply_of_mem hα m (mem_ball_self one_pos),
      zero_pow (by omega)]
  · have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
    have hev1 : planarWirtingerDeriv (HarmonicBlochSpace.monomial hα m) =ᶠ[𝓝 0]
        fun z : ℂ ↦ (m : ℂ) * z ^ (m - 1) := by
      filter_upwards [hball] with z hz
      exact HarmonicBlochSpace.planarWirtingerDeriv_monomial_of_mem hα m hz
    have hev2 : (fun z ↦ star (planarWirtingerDerivBar (HarmonicBlochSpace.monomial hα m) z)) =ᶠ[
        𝓝 0] (0 : ℂ → ℂ) := by
      filter_upwards [hball] with z hz
      simp [HarmonicBlochSpace.planarWirtingerDerivBar_monomial_of_mem hα m hz]
    refine ⟨?_, ?_⟩
    · rw [hev1.iteratedDeriv_eq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs with heq
      · exact absurd heq (by omega)
      · simp
    · rw [hev2.iteratedDeriv_eq, iteratedDeriv_const_zero]

/-- Point evaluation functional `δ_w` restricted to `harmonicBlochOrderSubspace α m`. -/
noncomputable def evalSubspaceCLM (α : ℝ) (m : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicBlochOrderSubspace α m →L[ℂ] ℂ :=
  (HarmonicBlochSpace.evalCLM hw).comp (harmonicBlochOrderSubspace α m).subtypeL

/-- Definitional unfolding of `evalSubspaceCLM`. -/
lemma evalSubspaceCLM_def (α : ℝ) (m : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : harmonicBlochOrderSubspace α m) :
    evalSubspaceCLM α m hw f = (f : HarmonicBlochSpace α) w := by
  rfl

/-- Pointwise evaluation of `evalSubspaceCLM`. -/
@[simp, grind =]
lemma evalSubspaceCLM_apply (α : ℝ) (m : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : harmonicBlochOrderSubspace α m) :
    evalSubspaceCLM α m hw f = (f : HarmonicBlochSpace α) w := by
  rfl

/-- Operator norm of evaluation on `harmonicBlochOrderSubspace α m` is bounded above by the
operator norm of evaluation on `HarmonicBlochSpace α`. -/
theorem norm_evalSubspaceCLM_le (α : ℝ) (m : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖evalSubspaceCLM α m hw‖ ≤ ‖HarmonicBlochSpace.evalCLM (α := α) hw‖ := by
  calc ‖evalSubspaceCLM α m hw‖
      ≤ ‖HarmonicBlochSpace.evalCLM (α := α) hw‖ *
          ‖(harmonicBlochOrderSubspace α m).subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖HarmonicBlochSpace.evalCLM (α := α) hw‖ * 1 :=
        mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le _) (norm_nonneg _)
    _ = ‖HarmonicBlochSpace.evalCLM (α := α) hw‖ := mul_one _

end IterationAndOrderSubspace

/-! ### 3. Isometric Composition Operators, Rotations, and Compact `(I/2)z` Operators -/

section CompositionOperators

/-- A self-map `φ` induces an isometric composition operator on `HarmonicBlochSpace α` if every
`f : HarmonicBlochSpace α` satisfies `f ∘ φ ∈ HB(α)` with the same extended harmonic Bloch norm.
-/
def IsCompositionIsometry (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ f : HarmonicBlochSpace α, harmonicBlochENorm α (f ∘ φ) = harmonicBlochENorm α f

/-- Definitional unfolding of `IsCompositionIsometry`. -/
lemma isCompositionIsometry_def (α : ℝ) (φ : ℂ → ℂ) :
    IsCompositionIsometry α φ =
      ∀ f : HarmonicBlochSpace α, harmonicBlochENorm α (f ∘ φ) = harmonicBlochENorm α f := by
  rfl

/-- Equivalence unfolding of `IsCompositionIsometry`. -/
@[simp, grind =]
lemma isCompositionIsometry_iff {α : ℝ} {φ : ℂ → ℂ} :
    IsCompositionIsometry α φ ↔
      ∀ f : HarmonicBlochSpace α, harmonicBlochENorm α (f ∘ φ) = harmonicBlochENorm α f := by
  exact Iff.rfl

/-- If `IsCompositionIsometry α φ` holds for an analytic self-map `φ`, then `f ∘ φ` satisfies
`SatisfiesHarmonicBlochBound α` and its bundled norm in `HarmonicBlochSpace α` equals `‖f‖`. -/
theorem norm_mkOfHarmonicOnNhd_comp_eq {α : ℝ} {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : IsCompositionIsometry α φ) (f : HarmonicBlochSpace α) :
    ∃ hbd : SatisfiesHarmonicBlochBound α (f ∘ φ),
      ‖HarmonicBlochSpace.mkOfHarmonicOnNhd α (f ∘ φ)
        (harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hφ_diff hφ_maps) hbd‖ = ‖f‖ := by
  have hnorm_eq := hiso f
  rw [← HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm f] at hnorm_eq
  rw [harmonicBlochENorm_def] at hnorm_eq
  have hes_lt : harmonicBlochESeminorm α (f ∘ φ) < ⊤ := by
    have hadd_lt : ‖(f ∘ φ) 0‖ₑ + harmonicBlochESeminorm α (f ∘ φ) < ⊤ := by
      rw [hnorm_eq]; exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt le_add_self hadd_lt
  have hbd : SatisfiesHarmonicBlochBound α (f ∘ φ) :=
    satisfiesHarmonicBlochBound_iff_harmonicBlochESeminorm_lt_top.mpr hes_lt
  refine ⟨hbd, ?_⟩
  let g := HarmonicBlochSpace.mkOfHarmonicOnNhd α (f ∘ φ)
    (harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hφ_diff hφ_maps) hbd
  have hcongr : EqOn g (f ∘ φ) (ball (0 : ℂ) 1) := fun _ hz ↦
    HarmonicBlochSpace.mkOfHarmonicOnNhd_of_mem α (f ∘ φ) _ _ hz
  have he_g : harmonicBlochENorm α g = harmonicBlochENorm α (f ∘ φ) := by
    simp only [harmonicBlochENorm_def, harmonicBlochESeminorm_def]
    have hg0 : g 0 = (f ∘ φ) 0 := hcongr (mem_ball_self one_pos)
    rw [hg0]
    congr 1
    refine iSup_congr fun z ↦ ?_
    rw [harmonicBlochWeight_congr α hcongr z.2]
  have he_ofReal : ENNReal.ofReal ‖g‖ = ENNReal.ofReal ‖f‖ := by
    rw [HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm, he_g, hiso f,
      HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm]
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg g) (norm_nonneg f)).mp he_ofReal

/-- For `1 ≤ α`, `IsCompositionIsometry α φ` is equivalent to `Isometry (compCLMOfOneLe ...)`. -/
theorem isCompositionIsometry_iff_isometry_compCLMOfOneLe {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    IsCompositionIsometry α φ ↔
      Isometry (HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps) := by
  have he_eq : ∀ f : HarmonicBlochSpace α,
      harmonicBlochENorm α (HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps f) =
        harmonicBlochENorm α (f ∘ φ) := by
    intro f
    have hcongr : EqOn (HarmonicBlochSpace.compCLMOfOneLe hα hφ_diff hφ_maps f) (f ∘ φ)
        (ball (0 : ℂ) 1) := fun _ hz ↦
      HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα hφ_diff hφ_maps f hz
    simp only [harmonicBlochENorm_def, harmonicBlochESeminorm_def]
    rw [hcongr (mem_ball_self one_pos)]
    congr 1
    refine iSup_congr fun z ↦ ?_
    rw [harmonicBlochWeight_congr α hcongr z.2]
  rw [AddMonoidHomClass.isometry_iff_norm]
  constructor
  · intro hiso f
    have he := hiso f
    rw [← he_eq f, ← HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm,
      ← HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp he
  · intro hiso f
    rw [← he_eq f, ← HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm, hiso f,
      HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm]

/-- Every disk rotation `z ↦ u * z` (`‖u‖ = 1`) defines a bounded linear operator on
`HarmonicBlochSpace α`. -/
noncomputable def rotationCLM (α : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  HarmonicBlochSpace.compCLMOfBound α
    (show DifferentiableOn ℂ (fun w : ℂ ↦ u * w) (ball (0 : ℂ) 1) from
      (differentiable_id.const_mul u).differentiableOn)
    (fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, hu] using mem_ball_zero_iff.mp hz)
    1
    (fun z hz ↦ by
      have hderiv : deriv (fun w : ℂ ↦ u * w) z = u := by simp
      have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
      rw [hderiv, hu, mul_one, norm_mul, hu, one_mul,
        div_self (Real.rpow_pos_of_pos h1z α).ne'])

/-- Definitional unfolding of `rotationCLM`. -/
lemma rotationCLM_def (α : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (f : HarmonicBlochSpace α) (z : ℂ) :
    rotationCLM α u hu f z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then f (u * z) else 0 :=
  HarmonicBlochSpace.compCLMOfBound_def α _ _ _ _ f z

/-- Pointwise evaluation of `rotationCLM` on `ball 0 1`. -/
@[simp, grind =]
lemma rotationCLM_apply_of_mem (α : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    rotationCLM α u hu f z = f (u * z) := by
  classical simp [rotationCLM_def, hz]

/-- `rotationCLM` preserves norms on `HarmonicBlochSpace α`. -/
theorem norm_rotationCLM_apply (α : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (f : HarmonicBlochSpace α) : ‖rotationCLM α u hu f‖ = ‖f‖ := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hu_inv : ‖u⁻¹‖ = 1 := by simp [hu]
  have hle1 : ‖rotationCLM α u hu f‖ ≤ ‖f‖ := by
    have hsem : (rotationCLM α u hu f).seminorm ≤ 1 * f.seminorm :=
      HarmonicBlochSpace.seminorm_compCLMOfBound_le α _ _ _ _ f
    have h0 : rotationCLM α u hu f 0 = f 0 := by
      simp [rotationCLM_apply_of_mem α u hu f (mem_ball_self one_pos)]
    rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm,
      HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, h0]
    linarith
  have hcomp : rotationCLM α u⁻¹ hu_inv (rotationCLM α u hu f) = f := by
    refine HarmonicBlochSpace.ext_on_ball fun z hz ↦ ?_
    have huz : u * z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, norm_mul, hu] using mem_ball_zero_iff.mp hz
    have huinvz : u⁻¹ * z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, norm_mul, hu_inv] using mem_ball_zero_iff.mp hz
    rw [rotationCLM_apply_of_mem α u⁻¹ hu_inv _ hz, rotationCLM_apply_of_mem α u hu f huinvz,
      ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
  have hle2 : ‖f‖ ≤ ‖rotationCLM α u hu f‖ := by
    calc ‖f‖ = ‖rotationCLM α u⁻¹ hu_inv (rotationCLM α u hu f)‖ := by rw [hcomp]
      _ ≤ ‖rotationCLM α u hu f‖ := by
        have hsem : (rotationCLM α u⁻¹ hu_inv (rotationCLM α u hu f)).seminorm ≤
            1 * (rotationCLM α u hu f).seminorm :=
          HarmonicBlochSpace.seminorm_compCLMOfBound_le α _ _ _ _ _
        have h0 : rotationCLM α u⁻¹ hu_inv (rotationCLM α u hu f) 0 =
            rotationCLM α u hu f 0 := by
          simp [rotationCLM_apply_of_mem α u⁻¹ hu_inv _ (mem_ball_self one_pos)]
        rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm,
          HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, h0]
        linarith
  exact le_antisymm hle1 hle2

/-- Any disk rotation induces an isometric composition operator on `HarmonicBlochSpace α`. -/
theorem isCompositionIsometry_of_isDiscRotation (α : ℝ) {φ : ℂ → ℂ}
    (hrot : IsDiscRotation φ) : IsCompositionIsometry α φ := by
  rcases isDiscRotation_iff_exists_norm_eq_one.mp hrot with ⟨u, hu, heq⟩
  intro f
  have hcongr : EqOn (rotationCLM α u hu f) (f ∘ φ) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [rotationCLM_apply_of_mem α u hu f hz, Function.comp_apply, heq hz]
  have he_eq : harmonicBlochENorm α (rotationCLM α u hu f) = harmonicBlochENorm α (f ∘ φ) := by
    simp only [harmonicBlochENorm_def, harmonicBlochESeminorm_def]
    rw [hcongr (mem_ball_self one_pos)]
    congr 1
    refine iSup_congr fun z ↦ ?_
    rw [harmonicBlochWeight_congr α hcongr z.2]
  rw [← he_eq, ← HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm,
    norm_rotationCLM_apply α u hu f, HarmonicBlochSpace.ofReal_norm_eq_harmonicBlochENorm]

/-- Restriction of `rotationCLM` to `LittleHarmonicBlochSpace α`. -/
noncomputable def littleRotationCLM (α : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    HarmonicBlochSpace.LittleHarmonicBlochSpace α →L[ℂ]
      HarmonicBlochSpace.LittleHarmonicBlochSpace α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨rotationCLM α u hu (f : HarmonicBlochSpace α), by
          rw [HarmonicBlochSpace.mem_littleHarmonicBlochSubmodule_iff,
            satisfiesLittleHarmonicBlochBound_iff_forall_lt]
          intro ε hε
          have hf_lit := (HarmonicBlochSpace.mem_littleHarmonicBlochSubmodule_iff.mp f.2)
          rw [satisfiesLittleHarmonicBlochBound_iff_forall_lt] at hf_lit
          obtain ⟨r, hr, hr_bd⟩ := hf_lit ε hε
          refine ⟨r, hr, fun z hz hrz ↦ ?_⟩
          have huz : u * z ∈ ball (0 : ℂ) 1 := by
            simpa [mem_ball_zero_iff, norm_mul, hu] using mem_ball_zero_iff.mp hz
          have hcongr : EqOn (rotationCLM α u hu (f : HarmonicBlochSpace α))
              (fun w ↦ (f : HarmonicBlochSpace α) (u * w)) (ball (0 : ℂ) 1) :=
            fun _ hw ↦ rotationCLM_apply_of_mem α u hu _ hw
          rw [harmonicBlochWeight_congr α hcongr hz]
          have hcomp := harmonicBlochWeight_comp_eq_div_mul α
            ((f : HarmonicBlochSpace α).differentiableAt_real huz)
            ((differentiable_id.const_mul u).differentiableAt) huz
          dsimp only [Function.comp_def] at hcomp
          rw [hcomp]
          have hderiv : deriv (fun w : ℂ ↦ u * w) z = u := by simp
          have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
          rw [hderiv, hu, mul_one, norm_mul, hu, one_mul,
            div_self (Real.rpow_pos_of_pos h1z α).ne', one_mul]
          exact hr_bd (u * z) huz (by simpa [norm_mul, hu] using hrz)⟩
      map_add' := fun f g ↦ Subtype.ext (map_add (rotationCLM α u hu) _ _)
      map_smul' := fun c f ↦ Subtype.ext (map_smul (rotationCLM α u hu) c _) }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← Submodule.norm_coe f]
      exact (norm_rotationCLM_apply α u hu (f : HarmonicBlochSpace α)).le)

/-- Pointwise coercion of `littleRotationCLM` to `HarmonicBlochSpace α`. -/
@[simp, grind =]
lemma coe_littleRotationCLM_apply (α : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (f : HarmonicBlochSpace.LittleHarmonicBlochSpace α) :
    ((littleRotationCLM α u hu f : HarmonicBlochSpace.LittleHarmonicBlochSpace α) :
      HarmonicBlochSpace α) = rotationCLM α u hu (f : HarmonicBlochSpace α) := by
  rfl

/-- Composition operator induced by `φ(z) = (I / 2) * z` on `HarmonicBlochSpace α` (`α > 0`),
factored through `radialDilationCLM` at `r = 1 / 2` and `rotationCLM` at `u = I`. -/
noncomputable def halfICompCLM {α : ℝ} (hα : 0 < α) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  (HarmonicBlochSpace.radialDilationCLM hα.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (rotationCLM α Complex.I Complex.norm_I)

/-- Definitional unfolding of `halfICompCLM`. -/
lemma halfICompCLM_def {α : ℝ} (hα : 0 < α) :
    halfICompCLM hα =
      (HarmonicBlochSpace.radialDilationCLM hα.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (rotationCLM α Complex.I Complex.norm_I) := by
  rfl

/-- Pointwise evaluation of `halfICompCLM` on `ball 0 1`. -/
@[simp, grind =]
lemma halfICompCLM_apply_of_mem {α : ℝ} (hα : 0 < α) (f : HarmonicBlochSpace α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    halfICompCLM hα f z = f ((Complex.I / 2) * z) := by
  have hz2 : ((1 / 2 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by norm_num)]
    have hz1 := mem_ball_zero_iff.mp hz
    linarith
  rw [halfICompCLM_def, ContinuousLinearMap.comp_apply,
    HarmonicBlochSpace.radialDilationCLM_apply_of_mem hα.le (by norm_num) (by norm_num) _ hz,
    rotationCLM_apply_of_mem α Complex.I Complex.norm_I f hz2]
  congr 1
  push_cast
  ring

/-- For `1 < α`, `halfICompCLM hα` coincides with `compCLMOfOneLe` for `φ(z) = (I / 2) * z`. -/
lemma halfICompCLM_eq_compCLMOfOneLe {α : ℝ} (hα : 1 < α)
    (hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (Complex.I / 2) * z) (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun z : ℂ ↦ (Complex.I / 2) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    halfICompCLM (by linarith : 0 < α) =
      HarmonicBlochSpace.compCLMOfOneLe hα.le hdiff hmaps := by
  ext f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [halfICompCLM_apply_of_mem (by linarith) f hz,
      HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem hα.le hdiff hmaps f hz]
  · rw [HarmonicBlochSpace.apply_eq_zero_of_notMem _ hz,
      HarmonicBlochSpace.apply_eq_zero_of_notMem _ hz]

/-- `halfICompCLM hα` is a compact operator on `HarmonicBlochSpace α` for every `α > 0`. -/
theorem isCompactOperator_halfICompCLM {α : ℝ} (hα : 0 < α) :
    IsCompactOperator (halfICompCLM hα) := by
  rw [halfICompCLM_def]
  exact (HarmonicBlochSpace.isCompactOperator_radialDilationCLM hα
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp_clm
    (rotationCLM α Complex.I Complex.norm_I)

/-- Composition operator induced by `φ(z) = (I / 2) * z` on `LittleHarmonicBlochSpace α` (`α > 0`).
-/
noncomputable def halfILittleCompCLM {α : ℝ} (hα : 0 < α) :
    HarmonicBlochSpace.LittleHarmonicBlochSpace α →L[ℂ]
      HarmonicBlochSpace.LittleHarmonicBlochSpace α :=
  (HarmonicBlochSpace.littleRadialDilationCLM hα (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (littleRotationCLM α Complex.I Complex.norm_I)

/-- Definitional unfolding of `halfILittleCompCLM`. -/
lemma halfILittleCompCLM_def {α : ℝ} (hα : 0 < α) :
    halfILittleCompCLM hα =
      (HarmonicBlochSpace.littleRadialDilationCLM hα (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (littleRotationCLM α Complex.I Complex.norm_I) := by
  rfl

/-- Pointwise evaluation of `halfILittleCompCLM` inside `ball 0 1`. -/
@[simp, grind =]
lemma coe_halfILittleCompCLM_apply_of_mem {α : ℝ} (hα : 0 < α)
    (f : HarmonicBlochSpace.LittleHarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (halfILittleCompCLM hα f : HarmonicBlochSpace α) z =
      (f : HarmonicBlochSpace α) ((Complex.I / 2) * z) := by
  have hz2 : ((1 / 2 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by norm_num)]
    linarith [mem_ball_zero_iff.mp hz]
  rw [halfILittleCompCLM_def, ContinuousLinearMap.comp_apply,
    HarmonicBlochSpace.coe_littleRadialDilationCLM_apply,
    HarmonicBlochSpace.radialDilationCLM_apply_of_mem hα.le (by norm_num) (by norm_num) _ hz,
    coe_littleRotationCLM_apply,
    rotationCLM_apply_of_mem α Complex.I Complex.norm_I (f : HarmonicBlochSpace α) hz2]
  congr 1; push_cast; ring

/-- `halfILittleCompCLM hα` is a compact operator on `LittleHarmonicBlochSpace α` (`α > 0`). -/
theorem isCompactOperator_halfILittleCompCLM {α : ℝ} (hα : 0 < α) :
    IsCompactOperator (halfILittleCompCLM hα) := by
  rw [halfILittleCompCLM_def]
  exact (HarmonicBlochSpace.isCompactOperator_littleRadialDilationCLM hα
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp_clm
    (littleRotationCLM α Complex.I Complex.norm_I)

end CompositionOperators

/-! ### 4. Möbius Harmonic Test Functions -/

section MoebiusTestFunctions

/-- The paper's involutive unit-disc Möbius map $\varphi_a(z) = \frac{a - z}{1 - \bar a z}$. -/
noncomputable def discMoebius (a z : ℂ) : ℂ :=
  (a - z) / (1 - star a * z)

/-- Definitional unfolding of `discMoebius`. -/
lemma discMoebius_def (a : ℂ) : discMoebius a = fun z ↦ (a - z) / (1 - star a * z) := by
  rfl

/-- Pointwise evaluation of `discMoebius`. -/
@[simp, grind =]
lemma discMoebius_apply (a z : ℂ) : discMoebius a z = (a - z) / (1 - star a * z) := by
  rfl

/-- Value of `discMoebius a` at `0` equals `a`. -/
lemma discMoebius_zero (a : ℂ) : discMoebius a 0 = a := by
  simp [discMoebius_apply]

/-- Value of `discMoebius a` at `a` equals `0`. -/
lemma discMoebius_self (a : ℂ) : discMoebius a a = 0 := by
  simp [discMoebius_apply]

/-- `discMoebius a` is a disk automorphism for `a ∈ ball 0 1`. -/
theorem isDiscAutomorphism_discMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    IsDiscAutomorphism (discMoebius a) := by
  refine ⟨(-1 : Circle), Complex.UnitDisc.mk a (mem_ball_zero_iff.mp ha), fun z _ ↦ ?_⟩
  rw [discMoebius_apply]
  change (a - z) / (1 - star a * z) = (-1 : ℂ) * ((z - a) / (1 - star a * z))
  ring

/-- Holomorphicity and self-map property of `discMoebius a` on `ball 0 1`. -/
theorem differentiableOn_and_mapsTo_discMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (discMoebius a) (ball (0 : ℂ) 1) ∧
      MapsTo (discMoebius a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  isDiscAutomorphism_differentiableOn_and_mapsTo (isDiscAutomorphism_discMoebius ha)

/-- Derivative norm identity `(1 - ‖z‖^2) * ‖deriv (discMoebius a) z‖ = 1 - ‖discMoebius a z‖^2`
for `a, z ∈ ball 0 1`. -/
theorem one_sub_norm_sq_mul_norm_deriv_discMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (discMoebius a) z‖ = 1 - ‖discMoebius a z‖ ^ 2 := by
  have hmaps := (differentiableOn_and_mapsTo_discMoebius ha).2
  have hτ := tauWeight_one_eq_one_of_isDiscAutomorphism (isDiscAutomorphism_discMoebius ha) hz
  have h1φ_pos : 0 < 1 - ‖discMoebius a z‖ ^ 2 := one_sub_norm_sq_pos (hmaps hz)
  rw [tauWeight_apply, Real.rpow_one, Real.rpow_one, div_eq_one_iff_eq h1φ_pos.ne'] at hτ
  exact hτ

/-- The symmetric harmonic test function $f_a(z) = \bar a \varphi_a(z) + a \overline{\varphi_a(z)}$
used in the $\alpha = 1$ isometry characterization, bundled in `HarmonicBlochSpace 1`. -/
noncomputable def moebiusSymmTest {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    HarmonicBlochSpace 1 :=
  let g : ℂ → ℂ := fun z ↦ star a * discMoebius a z + a * star (discMoebius a z)
  have hdiff := (differentiableOn_and_mapsTo_discMoebius ha).1
  have han : AnalyticOnNhd ℂ (fun z ↦ star a * discMoebius a z) (ball (0 : ℂ) 1) :=
    ((differentiableOn_const (star a)).mul hdiff).analyticOnNhd isOpen_ball
  have hharm : HarmonicOnNhd g (ball (0 : ℂ) 1) := by
    have hcomp : HarmonicOnNhd
        (fun z ↦ (star a * discMoebius a z) + conj (star a * discMoebius a z))
        (ball (0 : ℂ) 1) :=
      harmonicOnNhd_add_conj_of_analyticOnNhd han han
    refine fun z hz ↦ (harmonicAt_congr_nhds (Eventually.of_forall fun w ↦ ?_)).mpr
      (hcomp z hz)
    simp [g, mul_comm]
  have hbd : SatisfiesHarmonicBlochBound 1 g := by
    refine satisfiesHarmonicBlochBound_iff.mpr ⟨2 * ‖a‖, fun z hz ↦ ?_⟩
    have hd : DifferentiableAt ℂ (discMoebius a) z :=
      hdiff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hfun : (fun w ↦ star a * discMoebius a w + conj (star a * discMoebius a w)) = g := by
      ext w; simp [g, mul_comm]
    have hpw : planarWirtingerDeriv g z = star a * deriv (discMoebius a) z := by
      have h1 := planarWirtingerDeriv_add_conj (hd.const_mul (star a)) (hd.const_mul (star a))
      rw [hfun] at h1
      rw [h1, deriv_const_mul _ hd]
    have hpwb : planarWirtingerDerivBar g z = a * star (deriv (discMoebius a) z) := by
      have h1 := planarWirtingerDerivBar_add_conj (hd.const_mul (star a)) (hd.const_mul (star a))
      rw [hfun] at h1
      rw [h1, deriv_const_mul _ hd, map_mul, Complex.star_def, starRingEnd_self_apply]
    rw [harmonicBlochWeight_apply, Real.rpow_one, hpw, hpwb, norm_mul, norm_mul, norm_star,
      norm_star]
    have h1 := one_sub_norm_sq_mul_norm_deriv_discMoebius ha hz
    have h2 : 1 - ‖discMoebius a z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖discMoebius a z‖]
    calc (1 - ‖z‖ ^ 2) * (‖a‖ * ‖deriv (discMoebius a) z‖ + ‖a‖ * ‖deriv (discMoebius a) z‖)
        = 2 * ‖a‖ * ((1 - ‖z‖ ^ 2) * ‖deriv (discMoebius a) z‖) := by ring
      _ = 2 * ‖a‖ * (1 - ‖discMoebius a z‖ ^ 2) := by rw [h1]
      _ ≤ 2 * ‖a‖ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * ‖a‖ := mul_one _
  HarmonicBlochSpace.mkOfHarmonicOnNhd 1 g hharm hbd

/-- Pointwise value of `moebiusSymmTest ha` inside `ball 0 1`. -/
@[simp, grind =]
lemma moebiusSymmTest_apply_of_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusSymmTest ha z = star a * discMoebius a z + a * star (discMoebius a z) := by
  rw [moebiusSymmTest]
  exact HarmonicBlochSpace.mkOfHarmonicOnNhd_of_mem 1 _ _ _ hz

/-- Value of `moebiusSymmTest ha` at `0` equals `2 * ‖a‖^2`. -/
lemma moebiusSymmTest_apply_zero {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    moebiusSymmTest ha 0 = ((2 * ‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [moebiusSymmTest_apply_of_mem ha (mem_ball_self one_pos), discMoebius_zero]
  have hca : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  rw [show a * star a = star a * a by ring, hca]
  push_cast; ring

/-- Value of `moebiusSymmTest ha` at `a` equals `0`. -/
lemma moebiusSymmTest_apply_self {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    moebiusSymmTest ha a = 0 := by
  rw [moebiusSymmTest_apply_of_mem ha ha, discMoebius_self a]
  simp

/-- Pointwise harmonic Bloch weight of `moebiusSymmTest ha` inside `ball 0 1`. -/
theorem harmonicBlochWeight_moebiusSymmTest_of_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight 1 (moebiusSymmTest ha) z =
      2 * ‖a‖ * (1 - ‖discMoebius a z‖ ^ 2) := by
  have hdiff := (differentiableOn_and_mapsTo_discMoebius ha).1
  have hd : DifferentiableAt ℂ (discMoebius a) z :=
    hdiff.differentiableAt (isOpen_ball.mem_nhds hz)
  have heq : EqOn (moebiusSymmTest ha)
      (fun w ↦ star a * discMoebius a w + conj (star a * discMoebius a w)) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by
      dsimp only
      rw [moebiusSymmTest_apply_of_mem ha hw]
      simp [mul_comm]
  rw [harmonicBlochWeight_congr 1 heq hz, harmonicBlochWeight_apply, Real.rpow_one,
    planarWirtingerDeriv_add_conj (hd.const_mul (star a)) (hd.const_mul (star a)),
    planarWirtingerDerivBar_add_conj (hd.const_mul (star a)) (hd.const_mul (star a)),
    deriv_const_mul _ hd, norm_mul, norm_star, Complex.norm_conj, norm_mul, norm_star]
  have h1 := one_sub_norm_sq_mul_norm_deriv_discMoebius ha hz
  calc (1 - ‖z‖ ^ 2) * (‖a‖ * ‖deriv (discMoebius a) z‖ + ‖a‖ * ‖deriv (discMoebius a) z‖)
      = 2 * ‖a‖ * ((1 - ‖z‖ ^ 2) * ‖deriv (discMoebius a) z‖) := by ring
    _ = 2 * ‖a‖ * (1 - ‖discMoebius a z‖ ^ 2) := by rw [h1]

/-- Exact norm of `moebiusSymmTest ha` in `HarmonicBlochSpace 1`: `2 * ‖a‖^2 + 2 * ‖a‖`. -/
theorem norm_moebiusSymmTest {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖moebiusSymmTest ha‖ = 2 * ‖a‖ ^ 2 + 2 * ‖a‖ := by
  rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, moebiusSymmTest_apply_zero ha,
    Complex.norm_of_nonneg (by positivity)]
  have hsem : (moebiusSymmTest ha).seminorm = 2 * ‖a‖ := by
    refine le_antisymm ?_ ?_
    · refine (HarmonicBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ ?_
      rw [harmonicBlochWeight_moebiusSymmTest_of_mem ha hz]
      have h1 : 1 - ‖discMoebius a z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖discMoebius a z‖]
      nlinarith [norm_nonneg a]
    · have ha_wt := (moebiusSymmTest ha).harmonicBlochWeight_le_seminorm ha
      rw [harmonicBlochWeight_moebiusSymmTest_of_mem ha ha, discMoebius_self a,
        norm_zero, zero_pow two_ne_zero, sub_zero, mul_one] at ha_wt
      exact ha_wt
  rw [hsem]

end MoebiusTestFunctions

end Papers.arxiv_2202_06553
