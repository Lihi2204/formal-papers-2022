module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spectral Problem, Characteristic Determinant, and Elementary Beam Modes

This module defines the mechanical parameters (`BeamParams`), the fourth-order boundary/interface
spectral problem (`IsBeamEigenfunction`), the characteristic determinant (`beamCharDet`), the
printed-sign counterexample (`printedBeamCharDet_midpoint_counterexample`), and the elementary
left/right smooth beam basis modes (`leftBeamBasis`, `rightBeamBasis`) in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2211_01918.BeamParams`, `Papers.arxiv_2211_01918.benchmarkBeamParams`,
  `Papers.arxiv_2211_01918.midpointBeamParams`: mechanical beam parameters and instances.
* `Papers.arxiv_2211_01918.IsBeamEigenfunction`: fourth-order boundary/interface spectral
  problem on $W \in C^2[0, l]$ with shear jump at $l_0 \in (0, l)$.
* `Papers.arxiv_2211_01918.beamMu`, `Papers.arxiv_2211_01918.beamCharDet`,
  `Papers.arxiv_2211_01918.printedBeamCharDet`,
  `Papers.arxiv_2211_01918.printedBeamCharDet_midpoint_counterexample`: wavenumber, repaired and
  printed characteristic determinants, and sign-typo counterexample.
* `Papers.arxiv_2211_01918.leftBeamBasis`, `Papers.arxiv_2211_01918.rightBeamBasis`,
  `Papers.arxiv_2211_01918.piecewise_beamBasis_isBeamEigenfunction`: elementary smooth modes
  and piecewise matching criterion.

## Source correspondence

* `root.tex`, Section VI (`\label{sec_beam}`, lines 423–465):
  parameters (line 437), spectral problem `\label{spectral}` (lines 440–446), characteristic
  equation `\label{chareq}` (lines 450–463), and benchmark parameters (`l = 1.875`, `l0 = 1.378`,
  line 540).

## Formalization Notes

* Sign typo in the printed characteristic determinant formula (lines 456–461): the coefficient of
  $\sinh(\mu l)$ inside the $\varkappa / (4 E I \mu^5)$ term is printed as
  $-(\cos \mu(l - 2 l_0) + \cos \mu l)\sinh \mu l$ rather than
  $-(\cos \mu(l - 2 l_0) - \cos \mu l)\sinh \mu l$; see
  `printedBeamCharDet_midpoint_counterexample`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2211_01918

/-! ### 1. Mechanical Beam Parameters and Concrete Witnesses -/

/-- Mechanical parameters of the pinned-pinned Euler–Bernoulli beam of length `l` with an
attached point mass `m` and translational spring stiffness `kappa` at interior point `l0`. -/
@[ext]
structure BeamParams where
  /-- Linear mass density `ρ > 0`. -/
  rho : ℝ
  /-- Young's modulus `E > 0`. -/
  E : ℝ
  /-- Area moment of inertia `I > 0`. -/
  I : ℝ
  /-- Attached rigid-body mass `m > 0`. -/
  m : ℝ
  /-- Spring stiffness `κ > 0`. -/
  kappa : ℝ
  /-- Beam length `l > 0`. -/
  l : ℝ
  /-- Attachment coordinate `l₀ ∈ (0, l)`. -/
  l0 : ℝ
  rho_pos : 0 < rho
  E_pos : 0 < E
  I_pos : 0 < I
  m_pos : 0 < m
  kappa_pos : 0 < kappa
  l_pos : 0 < l
  l0_pos : 0 < l0
  l0_lt_l : l0 < l

theorem BeamParams.EI_pos (p : BeamParams) : 0 < p.E * p.I := mul_pos p.E_pos p.I_pos
theorem BeamParams.l_sub_l0_pos (p : BeamParams) : 0 < p.l - p.l0 := sub_pos.mpr p.l0_lt_l
theorem BeamParams.l_nonneg (p : BeamParams) : 0 ≤ p.l := p.l_pos.le
theorem BeamParams.l0_mem_Icc (p : BeamParams) : p.l0 ∈ Icc 0 p.l :=
  ⟨p.l0_pos.le, p.l0_lt_l.le⟩

/-- Benchmark mechanical parameters (`l = 1.875`, `l₀ = 1.378`, `ρ = E = I = m = κ = 1`). -/
def benchmarkBeamParams : BeamParams where
  rho := 1; E := 1; I := 1; m := 1; kappa := 1; l := 1.875; l0 := 1.378
  rho_pos := one_pos; E_pos := one_pos; I_pos := one_pos; m_pos := one_pos
  kappa_pos := one_pos
  l_pos := by norm_num
  l0_pos := by norm_num
  l0_lt_l := by norm_num

/-- Symmetric midpoint beam parameters (`l = 2`, `l₀ = 1`, `ρ = E = I = m = 1`). -/
def midpointBeamParams (kappa : ℝ) (hkappa : 0 < kappa) : BeamParams where
  rho := 1; E := 1; I := 1; m := 1; kappa := kappa; l := 2; l0 := 1
  rho_pos := one_pos; E_pos := one_pos; I_pos := one_pos; m_pos := one_pos
  kappa_pos := hkappa
  l_pos := by norm_num
  l0_pos := one_pos
  l0_lt_l := by norm_num

@[simp, grind =] theorem midpointBeamParams_rho (κ : ℝ) (h : 0 < κ) :
    (midpointBeamParams κ h).rho = 1 := rfl
@[simp, grind =] theorem midpointBeamParams_E (κ : ℝ) (h : 0 < κ) :
    (midpointBeamParams κ h).E = 1 := rfl
@[simp, grind =] theorem midpointBeamParams_I (κ : ℝ) (h : 0 < κ) :
    (midpointBeamParams κ h).I = 1 := rfl
@[simp, grind =] theorem midpointBeamParams_m (κ : ℝ) (h : 0 < κ) :
    (midpointBeamParams κ h).m = 1 := rfl
@[simp, grind =] theorem midpointBeamParams_kappa (κ : ℝ) (h : 0 < κ) :
    (midpointBeamParams κ h).kappa = κ := rfl
@[simp, grind =] theorem midpointBeamParams_l (κ : ℝ) (h : 0 < κ) :
    (midpointBeamParams κ h).l = 2 := rfl
@[simp, grind =] theorem midpointBeamParams_l0 (κ : ℝ) (h : 0 < κ) :
    (midpointBeamParams κ h).l0 = 1 := rfl

/-! ### 2. Fourth-Order Boundary/Interface Spectral Problem -/

/-- Fourth-order boundary/interface spectral problem on `[0, l]` for frequency `ω` and mode `W`:
`W ∈ C²[0, l]`, `W(0) = W(l) = W''(0) = W''(l) = 0`, `W'''' = ω² (ρ / (EI)) W` on
`(0, l) \ {l₀}`, and shear jump `W'''(l₀⁻) - W'''(l₀⁺) = ((κ - ω² m) / (EI)) W(l₀)`. -/
def IsBeamEigenfunction (p : BeamParams) (ω : ℝ) (W : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 W (Icc 0 p.l) ∧
    W 0 = 0 ∧ W p.l = 0 ∧
    iteratedDerivWithin 2 W (Icc 0 p.l) 0 = 0 ∧
    iteratedDerivWithin 2 W (Icc 0 p.l) p.l = 0 ∧
    (∀ x ∈ Ioo 0 p.l, x ≠ p.l0 →
      ContDiffAt ℝ 4 W x ∧ iteratedDeriv 4 W x = ω ^ 2 * (p.rho / (p.E * p.I)) * W x) ∧
    ∃ dL dR : ℝ,
      Tendsto (iteratedDeriv 3 W) (𝓝[<] p.l0) (𝓝 dL) ∧
      Tendsto (iteratedDeriv 3 W) (𝓝[>] p.l0) (𝓝 dR) ∧
      dL - dR = ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0

theorem isBeamEigenfunction_def (p : BeamParams) (ω : ℝ) (W : ℝ → ℝ) :
    IsBeamEigenfunction p ω W =
      (ContDiffOn ℝ 2 W (Icc 0 p.l) ∧
        W 0 = 0 ∧ W p.l = 0 ∧
        iteratedDerivWithin 2 W (Icc 0 p.l) 0 = 0 ∧
        iteratedDerivWithin 2 W (Icc 0 p.l) p.l = 0 ∧
        (∀ x ∈ Ioo 0 p.l, x ≠ p.l0 →
          ContDiffAt ℝ 4 W x ∧ iteratedDeriv 4 W x = ω ^ 2 * (p.rho / (p.E * p.I)) * W x) ∧
        ∃ dL dR : ℝ,
          Tendsto (iteratedDeriv 3 W) (𝓝[<] p.l0) (𝓝 dL) ∧
          Tendsto (iteratedDeriv 3 W) (𝓝[>] p.l0) (𝓝 dR) ∧
          dL - dR = ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0) := rfl

@[simp, grind =]
theorem isBeamEigenfunction_iff {p : BeamParams} {ω : ℝ} {W : ℝ → ℝ} :
    IsBeamEigenfunction p ω W ↔
      ContDiffOn ℝ 2 W (Icc 0 p.l) ∧
        W 0 = 0 ∧ W p.l = 0 ∧
        iteratedDerivWithin 2 W (Icc 0 p.l) 0 = 0 ∧
        iteratedDerivWithin 2 W (Icc 0 p.l) p.l = 0 ∧
        (∀ x ∈ Ioo 0 p.l, x ≠ p.l0 →
          ContDiffAt ℝ 4 W x ∧ iteratedDeriv 4 W x = ω ^ 2 * (p.rho / (p.E * p.I)) * W x) ∧
        ∃ dL dR : ℝ,
          Tendsto (iteratedDeriv 3 W) (𝓝[<] p.l0) (𝓝 dL) ∧
          Tendsto (iteratedDeriv 3 W) (𝓝[>] p.l0) (𝓝 dR) ∧
          dL - dR = ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * W p.l0 := Iff.rfl

theorem IsBeamEigenfunction.contDiffOn {p : BeamParams} {ω : ℝ} {W : ℝ → ℝ}
    (h : IsBeamEigenfunction p ω W) : ContDiffOn ℝ 2 W (Icc 0 p.l) := h.1

theorem IsBeamEigenfunction.continuousOn {p : BeamParams} {ω : ℝ} {W : ℝ → ℝ}
    (h : IsBeamEigenfunction p ω W) : ContinuousOn W (Icc 0 p.l) := h.1.continuousOn

theorem isBeamEigenfunction_zero (p : BeamParams) (ω : ℝ) :
    IsBeamEigenfunction p ω (0 : ℝ → ℝ) := by
  refine ⟨contDiffOn_const, rfl, rfl, ?_, ?_, fun x _ _ ↦ ⟨contDiffAt_const, by simp⟩,
    0, 0, tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ by simp),
    tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ by simp), by simp⟩
  · change iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 p.l) 0 = 0; simp
  · change iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 p.l) p.l = 0; simp

theorem IsBeamEigenfunction.smul {p : BeamParams} {ω : ℝ} {W : ℝ → ℝ}
    (h : IsBeamEigenfunction p ω W) (c : ℝ) : IsBeamEigenfunction p ω (c • W) := by
  rcases h with ⟨hc2, h0, hl, hd20, hd2l, hode, dL, dR, hdL, hdR, hjump⟩
  have hd2_eq : ∀ x, iteratedDerivWithin 2 (c • W) (Icc 0 p.l) x =
      c * iteratedDerivWithin 2 W (Icc 0 p.l) x := fun x ↦
    iteratedDerivWithin_const_smul_field c W
  refine ⟨contDiffOn_const.mul hc2, by simp [h0], by simp [hl], by simp [hd2_eq, hd20],
    by simp [hd2_eq, hd2l], ?_, c * dL, c * dR, ?_, ?_, ?_⟩
  · intro x hx hne
    obtain ⟨hcx, h4x⟩ := hode x hx hne
    refine ⟨hcx.const_smul c, ?_⟩
    rw [iteratedDeriv_const_smul_field, smul_eq_mul, h4x]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · exact (hdL.const_mul c).congr fun x ↦ (iteratedDeriv_const_smul_field c W (x := x)).symm
  · exact (hdR.const_mul c).congr fun x ↦ (iteratedDeriv_const_smul_field c W (x := x)).symm
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * dL - c * dR = c * (dL - dR) := by ring
      _ = ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * (c * W p.l0) := by rw [hjump]; ring

theorem IsBeamEigenfunction.add {p : BeamParams} {ω : ℝ} {W₁ W₂ : ℝ → ℝ}
    (h₁ : IsBeamEigenfunction p ω W₁) (h₂ : IsBeamEigenfunction p ω W₂) :
    IsBeamEigenfunction p ω (W₁ + W₂) := by
  rcases h₁ with ⟨hc2₁, h0₁, hl₁, hd20₁, hd2l₁, hode₁, dL₁, dR₁, hdL₁, hdR₁, hjump₁⟩
  rcases h₂ with ⟨hc2₂, h0₂, hl₂, hd20₂, hd2l₂, hode₂, dL₂, dR₂, hdL₂, hdR₂, hjump₂⟩
  have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
  have hd2_add : ∀ x ∈ Icc 0 p.l, iteratedDerivWithin 2 (W₁ + W₂) (Icc 0 p.l) x =
      iteratedDerivWithin 2 W₁ (Icc 0 p.l) x + iteratedDerivWithin 2 W₂ (Icc 0 p.l) x :=
    fun x hx ↦ iteratedDerivWithin_add hx hU (hc2₁ x hx) (hc2₂ x hx)
  refine ⟨hc2₁.add hc2₂, by simp [h0₁, h0₂], by simp [hl₁, hl₂], ?_, ?_, ?_,
    dL₁ + dL₂, dR₁ + dR₂, ?_, ?_, ?_⟩
  · rw [hd2_add 0 ⟨le_rfl, p.l_nonneg⟩, hd20₁, hd20₂, add_zero]
  · rw [hd2_add p.l ⟨p.l_nonneg, le_rfl⟩, hd2l₁, hd2l₂, add_zero]
  · intro x hx hne
    obtain ⟨hcx₁, h4x₁⟩ := hode₁ x hx hne
    obtain ⟨hcx₂, h4x₂⟩ := hode₂ x hx hne
    refine ⟨hcx₁.add hcx₂, ?_⟩
    rw [iteratedDeriv_add hcx₁ hcx₂, h4x₁, h4x₂]; simp only [Pi.add_apply]; ring
  · refine (hdL₁.add hdL₂).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT p.l0_pos] with x hx
    have hx' : x ∈ Ioo 0 p.l := ⟨hx.1, hx.2.trans p.l0_lt_l⟩
    exact (iteratedDeriv_add ((hode₁ x hx' hx.2.ne).1.of_le (by norm_num))
      ((hode₂ x hx' hx.2.ne).1.of_le (by norm_num))).symm
  · refine (hdR₁.add hdR₂).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT p.l0_lt_l] with x hx
    have hx' : x ∈ Ioo 0 p.l := ⟨p.l0_pos.trans hx.1, hx.2⟩
    exact (iteratedDeriv_add ((hode₁ x hx' hx.1.ne').1.of_le (by norm_num))
      ((hode₂ x hx' hx.1.ne').1.of_le (by norm_num))).symm
  · simp only [Pi.add_apply]
    calc (dL₁ + dL₂) - (dR₁ + dR₂) = (dL₁ - dR₁) + (dL₂ - dR₂) := by ring
      _ = ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * (W₁ p.l0 + W₂ p.l0) := by
          rw [hjump₁, hjump₂]; ring

theorem IsBeamEigenfunction.sub {p : BeamParams} {ω : ℝ} {W₁ W₂ : ℝ → ℝ}
    (h₁ : IsBeamEigenfunction p ω W₁) (h₂ : IsBeamEigenfunction p ω W₂) :
    IsBeamEigenfunction p ω (W₁ - W₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ W₂]; exact h₁.add (h₂.smul (-1))

/-! #### Piecewise Smooth Gluing Helpers -/

lemma hasDerivAt_if_le {fL fR fL' fR' : ℝ → ℝ} {l0 x : ℝ}
    (hfL : ∀ y, HasDerivAt fL (fL' y) y) (hfR : ∀ y, HasDerivAt fR (fR' y) y)
    (h0 : fL l0 = fR l0) (h1 : fL' l0 = fR' l0) :
    HasDerivAt (fun y ↦ if y ≤ l0 then fL y else fR y)
      (if x ≤ l0 then fL' x else fR' x) x := by
  let g : ℝ → ℝ := fun y ↦ if y ≤ l0 then fL y else fR y
  change HasDerivAt g _ x
  rcases lt_trichotomy x l0 with hx | rfl | hx
  · have hev : g =ᶠ[𝓝 x] fL := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [g, le_of_lt hy]
    split_ifs with hle
    · exact (hfL x).congr_of_eventuallyEq hev
    · exact False.elim (hle hx.le)
  · split_ifs with hle
    · have hL : HasDerivWithinAt g (fL' x) (Iic x) x := by
        refine (hfL x).hasDerivWithinAt.congr_of_mem (fun y hy ↦ ?_) le_rfl
        simp [g, mem_Iic.mp hy]
      have hR : HasDerivWithinAt g (fL' x) (Ici x) x := by
        rw [← hasDerivWithinAt_Ioi_iff_Ici]
        refine ((hfR x).hasDerivWithinAt.congr_deriv h1.symm).congr (fun y hy ↦ ?_) ?_
        · simp [g, not_le.mpr (mem_Ioi.mp hy)]
        · simp [g, h0]
      have hunion := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · exact False.elim (hle le_rfl)
  · have hev : g =ᶠ[𝓝 x] fR := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [g, not_le.mpr hy]
    split_ifs with hle
    · exact False.elim ((not_le.mpr hx) hle)
    · exact (hfR x).congr_of_eventuallyEq hev

lemma contDiff_two_if_le {fL fR : ℝ → ℝ} {l0 : ℝ}
    (hcL : ContDiff ℝ 2 fL) (hcR : ContDiff ℝ 2 fR)
    (h0 : fL l0 = fR l0) (h1 : deriv fL l0 = deriv fR l0)
    (h2 : iteratedDeriv 2 fL l0 = iteratedDeriv 2 fR l0) :
    ContDiff ℝ 2 (fun x ↦ if x ≤ l0 then fL x else fR x) := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ l0 then fL x else fR x
  let g' : ℝ → ℝ := fun x ↦ if x ≤ l0 then deriv fL x else deriv fR x
  let g'' : ℝ → ℝ := fun x ↦ if x ≤ l0 then iteratedDeriv 2 fL x else iteratedDeriv 2 fR x
  have hdL : ∀ y, HasDerivAt fL (deriv fL y) y := fun y ↦
    (hcL.differentiable (by norm_num) y).hasDerivAt
  have hdR : ∀ y, HasDerivAt fR (deriv fR y) y := fun y ↦
    (hcR.differentiable (by norm_num) y).hasDerivAt
  have hc1L : ContDiff ℝ 1 (deriv fL) := (contDiff_succ_iff_deriv.mp hcL).2.2
  have hc1R : ContDiff ℝ 1 (deriv fR) := (contDiff_succ_iff_deriv.mp hcR).2.2
  have hd2L : ∀ y, HasDerivAt (deriv fL) (iteratedDeriv 2 fL y) y := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hc1L.differentiable (by norm_num) y).hasDerivAt
  have hd2R : ∀ y, HasDerivAt (deriv fR) (iteratedDeriv 2 fR y) y := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hc1R.differentiable (by norm_num) y).hasDerivAt
  have hg_deriv : ∀ y, HasDerivAt g (g' y) y := fun y ↦ hasDerivAt_if_le hdL hdR h0 h1
  have hg'_deriv : ∀ y, HasDerivAt g' (g'' y) y := fun y ↦ hasDerivAt_if_le hd2L hd2R h1 h2
  have hg''_cont : Continuous g'' :=
    Continuous.if_le (hcL.continuous_iteratedDeriv 2 le_rfl) (hcR.continuous_iteratedDeriv 2 le_rfl)
      continuous_id continuous_const fun x hx ↦ by rw [hx, h2]
  have hg'_contDiff : ContDiff ℝ 1 g' := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hg'_deriv y).differentiableAt, ?_⟩
    rw [show deriv g' = g'' from funext fun y ↦ (hg'_deriv y).deriv]
    exact hg''_cont
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun y ↦ (hg_deriv y).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv g = g' from funext fun y ↦ (hg_deriv y).deriv]
  exact hg'_contDiff

lemma isBeamEigenfunction_if_le {p : BeamParams} {ω : ℝ} {fL fR : ℝ → ℝ}
    (hfL : ContDiff ℝ ⊤ fL) (hfR : ContDiff ℝ ⊤ fR)
    (hfL0 : fL 0 = 0) (hfL0'' : iteratedDeriv 2 fL 0 = 0)
    (hfRl : fR p.l = 0) (hfRl'' : iteratedDeriv 2 fR p.l = 0)
    (hodeL : ∀ x, iteratedDeriv 4 fL x = ω ^ 2 * (p.rho / (p.E * p.I)) * fL x)
    (hodeR : ∀ x, iteratedDeriv 4 fR x = ω ^ 2 * (p.rho / (p.E * p.I)) * fR x)
    (hm0 : fL p.l0 = fR p.l0) (hm1 : deriv fL p.l0 = deriv fR p.l0)
    (hm2 : iteratedDeriv 2 fL p.l0 = iteratedDeriv 2 fR p.l0)
    (hjump : iteratedDeriv 3 fL p.l0 - iteratedDeriv 3 fR p.l0 =
      ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) * fL p.l0) :
    IsBeamEigenfunction p ω (fun x ↦ if x ≤ p.l0 then fL x else fR x) := by
  let W : ℝ → ℝ := fun x ↦ if x ≤ p.l0 then fL x else fR x
  have hW_c2 : ContDiff ℝ 2 W :=
    contDiff_two_if_le (hfL.of_le le_top) (hfR.of_le le_top) hm0 hm1 hm2
  have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
  have hev0 : W =ᶠ[𝓝 0] fL := by
    filter_upwards [Iio_mem_nhds p.l0_pos] with x hx
    simp [W, le_of_lt hx]
  have hevl : W =ᶠ[𝓝 p.l] fR := by
    filter_upwards [Ioi_mem_nhds p.l0_lt_l] with x hx
    simp [W, not_le.mpr hx]
  have hW0'' : iteratedDerivWithin 2 W (Icc 0 p.l) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c2.of_le le_rfl).contDiffAt
      ⟨le_rfl, p.l_nonneg⟩, hev0.iteratedDeriv_eq 2, hfL0'']
  have hWl'' : iteratedDerivWithin 2 W (Icc 0 p.l) p.l = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c2.of_le le_rfl).contDiffAt
      ⟨p.l_nonneg, le_rfl⟩, hevl.iteratedDeriv_eq 2, hfRl'']
  refine ⟨hW_c2.contDiffOn, ?_, ?_, hW0'', hWl'', ?_,
    iteratedDeriv 3 fL p.l0, iteratedDeriv 3 fR p.l0, ?_, ?_, ?_⟩
  · simp [p.l0_pos.le, hfL0]
  · simp [not_le.mpr p.l0_lt_l, hfRl]
  · intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hevx : W =ᶠ[𝓝 x] fL := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        simp [W, le_of_lt hy]
      refine ⟨((hfL.of_le le_top).contDiffAt).congr_of_eventuallyEq hevx, ?_⟩
      rw [hevx.iteratedDeriv_eq 4, hodeL x]
      simp [hlt.le]
    · have hevx : W =ᶠ[𝓝 x] fR := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        simp [W, not_le.mpr hy]
      refine ⟨((hfR.of_le le_top).contDiffAt).congr_of_eventuallyEq hevx, ?_⟩
      rw [hevx.iteratedDeriv_eq 4, hodeR x]
      simp [not_le.mpr hgt]
  · have hcont : ContinuousAt (iteratedDeriv 3 fL) p.l0 :=
      (hfL.continuous_iteratedDeriv 3 le_top).continuousAt
    have hev : iteratedDeriv 3 W =ᶠ[𝓝[<] p.l0] iteratedDeriv 3 fL := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hevx : W =ᶠ[𝓝 x] fL := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [W, le_of_lt hy]
      exact hevx.iteratedDeriv_eq 3
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hcont : ContinuousAt (iteratedDeriv 3 fR) p.l0 :=
      (hfR.continuous_iteratedDeriv 3 le_top).continuousAt
    have hev : iteratedDeriv 3 W =ᶠ[𝓝[>] p.l0] iteratedDeriv 3 fR := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hevx : W =ᶠ[𝓝 x] fR := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [W, not_le.mpr hy]
      exact hevx.iteratedDeriv_eq 3
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · simpa [W, le_refl] using hjump

/-! ### 3. Characteristic Determinant and Elementary Smooth Beam Modes -/

/-- Wavenumber parameter `μ = √ω · (ρ / (EI))^{1/4}` associated with frequency `ω`. -/
def beamMu (p : BeamParams) (ω : ℝ) : ℝ :=
  Real.sqrt ω * (p.rho / (p.E * p.I)) ^ ((1 : ℝ) / 4)

theorem beamMu_def (p : BeamParams) (ω : ℝ) :
    beamMu p ω = Real.sqrt ω * (p.rho / (p.E * p.I)) ^ ((1 : ℝ) / 4) := rfl

theorem beamMu_apply (p : BeamParams) (ω : ℝ) :
    beamMu p ω = Real.sqrt ω * (p.rho / (p.E * p.I)) ^ ((1 : ℝ) / 4) := rfl

theorem beamMu_pos (p : BeamParams) {ω : ℝ} (hω : 0 < ω) : 0 < beamMu p ω :=
  mul_pos (Real.sqrt_pos.mpr hω) (Real.rpow_pos_of_pos (div_pos p.rho_pos p.EI_pos) _)

theorem beamMu_pow_four (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    (beamMu p ω) ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := by
  have h1 : 0 ≤ p.rho / (p.E * p.I) := (div_pos p.rho_pos p.EI_pos).le
  rw [beamMu, mul_pow, ← Real.rpow_natCast ((p.rho / (p.E * p.I)) ^ ((1 : ℝ) / 4)) 4,
    ← Real.rpow_mul h1, show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
    show (Real.sqrt ω) ^ 4 = ((Real.sqrt ω) ^ 2) ^ 2 by ring, Real.sq_sqrt hω.le]

theorem beamMu_sq (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    (beamMu p ω) ^ 2 = ω * Real.sqrt (p.rho / (p.E * p.I)) := by
  have h1 : 0 ≤ p.rho / (p.E * p.I) := (div_pos p.rho_pos p.EI_pos).le
  rw [beamMu, mul_pow, Real.sq_sqrt hω.le, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((p.rho / (p.E * p.I)) ^ ((1 : ℝ) / 4)) 2,
    ← Real.rpow_mul h1, show ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 by norm_num]

theorem eq_beamMu_sq_mul_sqrt (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    ω = (beamMu p ω) ^ 2 * Real.sqrt (p.E * p.I / p.rho) := by
  rw [beamMu_sq p hω, mul_assoc, ← Real.sqrt_mul (div_pos p.rho_pos p.EI_pos).le,
    div_mul_div_cancel₀ p.EI_pos.ne', div_self p.rho_pos.ne', Real.sqrt_one, mul_one]

/-- Repaired characteristic determinant $\Delta(\omega)$ (correcting the printed sign on the
$\cos(\mu l)\sinh(\mu l)$ subterm inside the $\varkappa / (4 E I \mu^5)$ bracket). -/
def beamCharDet (p : BeamParams) (ω : ℝ) : ℝ :=
  let μ := beamMu p ω
  (p.m / (4 * μ * p.rho)) *
      ((Real.cosh (μ * (p.l - 2 * p.l0)) - Real.cosh (μ * p.l)) * Real.sin (μ * p.l) +
        (Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l)) * Real.sinh (μ * p.l)) -
    Real.sin (μ * p.l) * Real.sinh (μ * p.l) / μ ^ 2 +
    (p.kappa / (4 * p.E * p.I * μ ^ 5)) *
      ((Real.cosh (μ * p.l) - Real.cosh (μ * (p.l - 2 * p.l0))) * Real.sin (μ * p.l) -
        (Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l)) * Real.sinh (μ * p.l))

/-- Verbatim printed characteristic determinant from `root.tex` (lines 456–461). -/
def printedBeamCharDet (p : BeamParams) (ω : ℝ) : ℝ :=
  let μ := beamMu p ω
  (p.m / (4 * μ * p.rho)) *
      ((Real.cosh (μ * (p.l - 2 * p.l0)) - Real.cosh (μ * p.l)) * Real.sin (μ * p.l) +
        (Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l)) * Real.sinh (μ * p.l)) -
    Real.sin (μ * p.l) * Real.sinh (μ * p.l) / μ ^ 2 +
    (p.kappa / (4 * p.E * p.I * μ ^ 5)) *
      ((Real.cosh (μ * p.l) - Real.cosh (μ * (p.l - 2 * p.l0))) * Real.sin (μ * p.l) -
        (Real.cos (μ * (p.l - 2 * p.l0)) + Real.cos (μ * p.l)) * Real.sinh (μ * p.l))

theorem beamCharDet_def (p : BeamParams) (ω : ℝ) :
    beamCharDet p ω =
      let μ := beamMu p ω
      (p.m / (4 * μ * p.rho)) *
          ((Real.cosh (μ * (p.l - 2 * p.l0)) - Real.cosh (μ * p.l)) * Real.sin (μ * p.l) +
            (Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l)) * Real.sinh (μ * p.l)) -
        Real.sin (μ * p.l) * Real.sinh (μ * p.l) / μ ^ 2 +
        (p.kappa / (4 * p.E * p.I * μ ^ 5)) *
          ((Real.cosh (μ * p.l) - Real.cosh (μ * (p.l - 2 * p.l0))) * Real.sin (μ * p.l) -
            (Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l)) * Real.sinh (μ * p.l)) := rfl

/-- Erratum counterexample 1: for `midpointBeamParams 1`, `ω = π²` admits the nonzero eigenfunction
`W(x) = sin(π x)` and satisfies `beamCharDet p (π²) = 0`, whereas `printedBeamCharDet p (π²) < 0`.
-/
theorem printedBeamCharDet_midpoint_counterexample :
    let p := midpointBeamParams 1 zero_lt_one
    let ω := Real.pi ^ 2
    let W : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    IsBeamEigenfunction p ω W ∧ W (1 / 2) = 1 ∧ W (1 / 2) ≠ 0 ∧
      beamCharDet p ω = 0 ∧ printedBeamCharDet p ω < 0 ∧ printedBeamCharDet p ω ≠ 0 := by
  dsimp only
  let p := midpointBeamParams 1 zero_lt_one
  let ω := Real.pi ^ 2
  let W : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hμ : beamMu p ω = Real.pi := by
    simp only [beamMu, p, ω, midpointBeamParams]
    rw [Real.sqrt_sq hpi.le]; norm_num
  have hW_c : ContDiff ℝ ⊤ W := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hd1 : deriv W = fun x ↦ Real.pi * Real.cos (Real.pi * x) := by
    ext x
    exact ((Real.hasDerivAt_sin (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi |>.congr_deriv (mul_one _))).deriv.trans (by ring)
  have hd2 : iteratedDeriv 2 W = fun x ↦ -Real.pi ^ 2 * Real.sin (Real.pi * x) := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi |>.congr_deriv (mul_one _))).const_mul
      Real.pi).deriv.trans (by ring)
  have hd3 : iteratedDeriv 3 W = fun x ↦ -Real.pi ^ 3 * Real.cos (Real.pi * x) := by
    ext x; rw [iteratedDeriv_succ, hd2]
    exact (((Real.hasDerivAt_sin (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi |>.congr_deriv (mul_one _))).const_mul
      (-Real.pi ^ 2)).deriv.trans (by ring)
  have hd4 : iteratedDeriv 4 W = fun x ↦ Real.pi ^ 4 * Real.sin (Real.pi * x) := by
    ext x; rw [iteratedDeriv_succ, hd3]
    exact (((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi |>.congr_deriv (mul_one _))).const_mul
      (-Real.pi ^ 3)).deriv.trans (by ring)
  have heig : IsBeamEigenfunction p ω W := by
    have hU : UniqueDiffOn ℝ (Icc 0 p.l) := uniqueDiffOn_Icc p.l_pos
    have hd20 : iteratedDerivWithin 2 W (Icc 0 p.l) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c.of_le le_top).contDiffAt
        ⟨le_rfl, p.l_nonneg⟩, hd2]; simp
    have hd2l : iteratedDerivWithin 2 W (Icc 0 p.l) p.l = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hU (hW_c.of_le le_top).contDiffAt
        ⟨p.l_nonneg, le_rfl⟩, hd2]
      simp [p, midpointBeamParams, show Real.pi * 2 = 2 * Real.pi by ring]
    refine ⟨(hW_c.of_le le_top).contDiffOn, by simp [W], ?_, hd20, hd2l, ?_,
      iteratedDeriv 3 W p.l0, iteratedDeriv 3 W p.l0, ?_, ?_, ?_⟩
    · simp [W, p, midpointBeamParams, show Real.pi * 2 = 2 * Real.pi by ring]
    · intro x _ _
      refine ⟨(hW_c.of_le le_top).contDiffAt, ?_⟩
      rw [hd4]; simp only [W, p, ω, midpointBeamParams]; ring
    · exact ((hW_c.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · exact ((hW_c.continuous_iteratedDeriv 3 le_top).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · simp [W, p, midpointBeamParams]
  have hW_half : W (1 / 2) = 1 := by
    dsimp only [W]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hdet_zero : beamCharDet p ω = 0 := by
    rw [beamCharDet_def]; dsimp only; rw [hμ]; dsimp only [p, midpointBeamParams]
    have h1 : (2 : ℝ) - 2 * 1 = 0 := by ring
    have hsin : Real.sin (Real.pi * 2) = 0 := by
      rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.sin_two_pi]
    have hcos : Real.cos (Real.pi * 2) = 1 := by
      rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi]
    rw [h1, mul_zero, Real.cos_zero, Real.cosh_zero, hsin, hcos]; ring
  have hprt_neg : printedBeamCharDet p ω < 0 := by
    dsimp only [printedBeamCharDet]; rw [hμ]; dsimp only [p, midpointBeamParams]
    have h1 : (2 : ℝ) - 2 * 1 = 0 := by ring
    have hsin : Real.sin (Real.pi * 2) = 0 := by
      rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.sin_two_pi]
    have hcos : Real.cos (Real.pi * 2) = 1 := by
      rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.cos_two_pi]
    rw [h1, mul_zero, Real.cos_zero, Real.cosh_zero, hsin, hcos]
    have hsh : 0 < Real.sinh (Real.pi * 2) := Real.sinh_pos_iff.mpr (by positivity)
    have hneg : -(Real.sinh (Real.pi * 2) * (1 / (2 * Real.pi ^ 5))) < 0 :=
      neg_neg_of_pos (mul_pos hsh (div_pos one_pos (by positivity)))
    linarith [show 1 / (4 * Real.pi * 1) * ((1 - Real.cosh (Real.pi * 2)) * 0 +
        (1 - 1) * Real.sinh (Real.pi * 2)) - 0 * Real.sinh (Real.pi * 2) / Real.pi ^ 2 +
        1 / (4 * 1 * 1 * Real.pi ^ 5) * ((Real.cosh (Real.pi * 2) - 1) * 0 -
        (1 + 1) * Real.sinh (Real.pi * 2)) =
      -(Real.sinh (Real.pi * 2) * (1 / (2 * Real.pi ^ 5))) by ring]
  exact ⟨heig, hW_half, by change W (1 / 2) ≠ 0; rw [hW_half]; exact one_ne_zero,
    hdet_zero, hprt_neg, hprt_neg.ne⟩

/-! #### Elementary Smooth Mode Calculus and Algebraic Elimination -/

/-- Left-anchored elementary beam mode `A * sin(μ x) + B * sinh(μ x)`. -/
def leftBeamBasis (μ A B x : ℝ) : ℝ :=
  A * Real.sin (μ * x) + B * Real.sinh (μ * x)

theorem leftBeamBasis_def (μ A B x : ℝ) :
    leftBeamBasis μ A B x = A * Real.sin (μ * x) + B * Real.sinh (μ * x) := rfl

@[simp, grind =]
theorem leftBeamBasis_apply (μ A B x : ℝ) :
    leftBeamBasis μ A B x = A * Real.sin (μ * x) + B * Real.sinh (μ * x) := rfl

/-- Right-anchored elementary beam mode `A * sin(μ (l - x)) + B * sinh(μ (l - x))`. -/
def rightBeamBasis (μ l A B x : ℝ) : ℝ :=
  A * Real.sin (μ * (l - x)) + B * Real.sinh (μ * (l - x))

theorem rightBeamBasis_def (μ l A B x : ℝ) :
    rightBeamBasis μ l A B x = A * Real.sin (μ * (l - x)) + B * Real.sinh (μ * (l - x)) := rfl

@[simp, grind =]
theorem rightBeamBasis_apply (μ l A B x : ℝ) :
    rightBeamBasis μ l A B x = A * Real.sin (μ * (l - x)) + B * Real.sinh (μ * (l - x)) := rfl

lemma contDiff_leftBeamBasis (μ A B : ℝ) : ContDiff ℝ ⊤ (leftBeamBasis μ A B) := by
  unfold leftBeamBasis
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))

lemma contDiff_rightBeamBasis (μ l A B : ℝ) : ContDiff ℝ ⊤ (rightBeamBasis μ l A B) := by
  unfold rightBeamBasis
  have harg : ContDiff ℝ ⊤ (fun x : ℝ ↦ μ * (l - x)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  exact (contDiff_const.mul (Real.contDiff_sin.comp harg)).add
    (contDiff_const.mul (Real.contDiff_sinh.comp harg))

lemma deriv_leftBeamBasis (μ A B x : ℝ) :
    deriv (leftBeamBasis μ A B) x = μ * (A * Real.cos (μ * x) + B * Real.cosh (μ * x)) := by
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (μ * y)) (μ * Real.cos (μ * x)) x :=
    ((Real.hasDerivAt_sin (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (μ * y)) (μ * Real.cosh (μ * x)) x :=
    ((Real.hasDerivAt_sinh (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  exact ((hsin.const_mul A).add (hsinh.const_mul B)).deriv.trans (by ring)

lemma iteratedDeriv_two_leftBeamBasis (μ A B x : ℝ) :
    iteratedDeriv 2 (leftBeamBasis μ A B) x =
      μ ^ 2 * (-A * Real.sin (μ * x) + B * Real.sinh (μ * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (leftBeamBasis μ A B) = fun y ↦ μ * (A * Real.cos (μ * y) + B * Real.cosh (μ * y))
      from funext (deriv_leftBeamBasis μ A B)]
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (μ * y)) (-μ * Real.sin (μ * x)) x :=
    ((Real.hasDerivAt_cos (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (μ * y)) (μ * Real.sinh (μ * x)) x :=
    ((Real.hasDerivAt_cosh (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  exact (((hcos.const_mul A).add (hcosh.const_mul B)).const_mul μ).deriv.trans (by ring)

lemma iteratedDeriv_three_leftBeamBasis (μ A B x : ℝ) :
    iteratedDeriv 3 (leftBeamBasis μ A B) x =
      μ ^ 3 * (-A * Real.cos (μ * x) + B * Real.cosh (μ * x)) := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 (leftBeamBasis μ A B) =
      fun y ↦ μ ^ 2 * (-A * Real.sin (μ * y) + B * Real.sinh (μ * y))
      from funext (iteratedDeriv_two_leftBeamBasis μ A B)]
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (μ * y)) (μ * Real.cos (μ * x)) x :=
    ((Real.hasDerivAt_sin (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (μ * y)) (μ * Real.cosh (μ * x)) x :=
    ((Real.hasDerivAt_sinh (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  exact (((hsin.const_mul (-A)).add (hsinh.const_mul B)).const_mul (μ ^ 2)).deriv.trans (by ring)

lemma iteratedDeriv_four_leftBeamBasis (μ A B x : ℝ) :
    iteratedDeriv 4 (leftBeamBasis μ A B) x = μ ^ 4 * leftBeamBasis μ A B x := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 3 (leftBeamBasis μ A B) =
      fun y ↦ μ ^ 3 * (-A * Real.cos (μ * y) + B * Real.cosh (μ * y))
      from funext (iteratedDeriv_three_leftBeamBasis μ A B)]
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (μ * y)) (-μ * Real.sin (μ * x)) x :=
    ((Real.hasDerivAt_cos (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (μ * y)) (μ * Real.sinh (μ * x)) x :=
    ((Real.hasDerivAt_cosh (μ * x)).comp x
      ((hasDerivAt_id x).const_mul μ |>.congr_deriv (mul_one _))).congr_deriv (by ring)
  exact (((hcos.const_mul (-A)).add (hcosh.const_mul B)).const_mul (μ ^ 3)).deriv.trans (by
    unfold leftBeamBasis; ring)

lemma deriv_rightBeamBasis (μ l A B x : ℝ) :
    deriv (rightBeamBasis μ l A B) x =
      -μ * (A * Real.cos (μ * (l - x)) + B * Real.cosh (μ * (l - x))) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ μ * (l - y)) (-μ) x :=
    ((hasDerivAt_id x).const_sub l |>.const_mul μ).congr_deriv (by ring)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (μ * (l - y)))
      (-μ * Real.cos (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_sin (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (μ * (l - y)))
      (-μ * Real.cosh (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_sinh (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  exact ((hsin.const_mul A).add (hsinh.const_mul B)).deriv.trans (by ring)

lemma iteratedDeriv_two_rightBeamBasis (μ l A B x : ℝ) :
    iteratedDeriv 2 (rightBeamBasis μ l A B) x =
      μ ^ 2 * (-A * Real.sin (μ * (l - x)) + B * Real.sinh (μ * (l - x))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (rightBeamBasis μ l A B) =
      fun y ↦ -μ * (A * Real.cos (μ * (l - y)) + B * Real.cosh (μ * (l - y)))
      from funext (deriv_rightBeamBasis μ l A B)]
  have hlin : HasDerivAt (fun y : ℝ ↦ μ * (l - y)) (-μ) x :=
    ((hasDerivAt_id x).const_sub l |>.const_mul μ).congr_deriv (by ring)
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (μ * (l - y)))
      (μ * Real.sin (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_cos (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (μ * (l - y)))
      (-μ * Real.sinh (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_cosh (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  exact (((hcos.const_mul A).add (hcosh.const_mul B)).const_mul (-μ)).deriv.trans (by ring)

lemma iteratedDeriv_three_rightBeamBasis (μ l A B x : ℝ) :
    iteratedDeriv 3 (rightBeamBasis μ l A B) x =
      μ ^ 3 * (A * Real.cos (μ * (l - x)) - B * Real.cosh (μ * (l - x))) := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 (rightBeamBasis μ l A B) =
      fun y ↦ μ ^ 2 * (-A * Real.sin (μ * (l - y)) + B * Real.sinh (μ * (l - y)))
      from funext (iteratedDeriv_two_rightBeamBasis μ l A B)]
  have hlin : HasDerivAt (fun y : ℝ ↦ μ * (l - y)) (-μ) x :=
    ((hasDerivAt_id x).const_sub l |>.const_mul μ).congr_deriv (by ring)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (μ * (l - y)))
      (-μ * Real.cos (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_sin (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (μ * (l - y)))
      (-μ * Real.cosh (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_sinh (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  exact (((hsin.const_mul (-A)).add (hsinh.const_mul B)).const_mul (μ ^ 2)).deriv.trans (by ring)

lemma iteratedDeriv_four_rightBeamBasis (μ l A B x : ℝ) :
    iteratedDeriv 4 (rightBeamBasis μ l A B) x = μ ^ 4 * rightBeamBasis μ l A B x := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 3 (rightBeamBasis μ l A B) =
      fun y ↦ μ ^ 3 * (A * Real.cos (μ * (l - y)) - B * Real.cosh (μ * (l - y)))
      from funext (iteratedDeriv_three_rightBeamBasis μ l A B)]
  have hlin : HasDerivAt (fun y : ℝ ↦ μ * (l - y)) (-μ) x :=
    ((hasDerivAt_id x).const_sub l |>.const_mul μ).congr_deriv (by ring)
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (μ * (l - y)))
      (μ * Real.sin (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_cos (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (μ * (l - y)))
      (-μ * Real.sinh (μ * (l - x))) x := by
    have h1 := (Real.hasDerivAt_cosh (μ * (l - x))).comp x hlin
    exact h1.congr_deriv (by ring)
  exact (((hcos.const_mul A).sub (hcosh.const_mul B)).const_mul (μ ^ 3)).deriv.trans (by
    unfold rightBeamBasis; ring)

lemma beamCharDet_mul_eq (p : BeamParams) {ω : ℝ} (hω : 0 < ω) :
    let μ := beamMu p ω
    let a := μ * p.l0
    let b := μ * (p.l - p.l0)
    let α := (p.kappa - ω ^ 2 * p.m) / (p.E * p.I)
    (-2 * μ ^ 5) * beamCharDet p ω =
      2 * μ ^ 3 * Real.sin (μ * p.l) * Real.sinh (μ * p.l) +
        α * (Real.sin a * Real.sin b * Real.sinh (μ * p.l) -
          Real.sinh a * Real.sinh b * Real.sin (μ * p.l)) := by
  intro μ a b α
  have hμ_pos : 0 < μ := beamMu_pos p hω
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hμ4 : μ ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω
  have hab_add : a + b = μ * p.l := by simp only [a, b]; ring
  have hab_sub : b - a = μ * (p.l - 2 * p.l0) := by simp only [a, b]; ring
  have hcosh_diff : Real.cosh (μ * (p.l - 2 * p.l0)) - Real.cosh (μ * p.l) =
      -2 * Real.sinh a * Real.sinh b := by
    rw [← hab_sub, ← hab_add, Real.cosh_sub, Real.cosh_add]; ring
  have hcos_diff : Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l) =
      2 * Real.sin a * Real.sin b := by
    rw [← hab_sub, ← hab_add, Real.cos_sub, Real.cos_add]; ring
  have hEI : p.E * p.I ≠ 0 := p.EI_pos.ne'
  have hrho : p.rho ≠ 0 := p.rho_pos.ne'
  have hcoeff : p.m / (4 * μ * p.rho) - p.kappa / (4 * p.E * p.I * μ ^ 5) =
      (-α) / (4 * μ ^ 5) := by
    have hmu4_mul : μ ^ 4 * (p.E * p.I) = ω ^ 2 * p.rho := by
      rw [hμ4, mul_assoc, div_mul_cancel₀ _ hEI]
    have hmu4_eq : p.m / (4 * μ * p.rho) = (ω ^ 2 * p.m / (p.E * p.I)) / (4 * μ ^ 5) := by
      rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
      calc p.m * (p.E * p.I * (4 * μ ^ 5)) = 4 * μ * p.m * (μ ^ 4 * (p.E * p.I)) := by ring
        _ = 4 * μ * p.m * (ω ^ 2 * p.rho) := by rw [hmu4_mul]
        _ = ω ^ 2 * p.m * (4 * μ * p.rho) := by ring
    rw [hmu4_eq]
    simp only [α]
    ring
  dsimp only [beamCharDet]
  change (-2 * μ ^ 5) *
      ((p.m / (4 * μ * p.rho)) *
          ((Real.cosh (μ * (p.l - 2 * p.l0)) - Real.cosh (μ * p.l)) * Real.sin (μ * p.l) +
            (Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l)) * Real.sinh (μ * p.l)) -
        Real.sin (μ * p.l) * Real.sinh (μ * p.l) / μ ^ 2 +
        (p.kappa / (4 * p.E * p.I * μ ^ 5)) *
          ((Real.cosh (μ * p.l) - Real.cosh (μ * (p.l - 2 * p.l0))) * Real.sin (μ * p.l) -
            (Real.cos (μ * (p.l - 2 * p.l0)) - Real.cos (μ * p.l)) * Real.sinh (μ * p.l))) = _
  rw [show Real.cosh (μ * p.l) - Real.cosh (μ * (p.l - 2 * p.l0)) =
      -(Real.cosh (μ * (p.l - 2 * p.l0)) - Real.cosh (μ * p.l)) by ring,
    hcosh_diff, hcos_diff]
  have hfac :
      (p.m / (4 * μ * p.rho)) *
          ((-2 * Real.sinh a * Real.sinh b) * Real.sin (μ * p.l) +
            (2 * Real.sin a * Real.sin b) * Real.sinh (μ * p.l)) -
        Real.sin (μ * p.l) * Real.sinh (μ * p.l) / μ ^ 2 +
        (p.kappa / (4 * p.E * p.I * μ ^ 5)) *
          ((-(-2 * Real.sinh a * Real.sinh b)) * Real.sin (μ * p.l) -
            (2 * Real.sin a * Real.sin b) * Real.sinh (μ * p.l)) =
      (p.m / (4 * μ * p.rho) - p.kappa / (4 * p.E * p.I * μ ^ 5)) *
          ((-2 * Real.sinh a * Real.sinh b) * Real.sin (μ * p.l) +
            (2 * Real.sin a * Real.sin b) * Real.sinh (μ * p.l)) -
        Real.sin (μ * p.l) * Real.sinh (μ * p.l) / μ ^ 2 := by ring
  rw [hfac, hcoeff]
  field_simp
  ring

lemma piecewise_beamBasis_isBeamEigenfunction (p : BeamParams) {ω : ℝ} (hω : 0 < ω)
    (A₁ B₁ A₂ B₂ : ℝ)
    (hm0 : leftBeamBasis (beamMu p ω) A₁ B₁ p.l0 =
      rightBeamBasis (beamMu p ω) p.l A₂ B₂ p.l0)
    (hm1 : deriv (leftBeamBasis (beamMu p ω) A₁ B₁) p.l0 =
      deriv (rightBeamBasis (beamMu p ω) p.l A₂ B₂) p.l0)
    (hm2 : iteratedDeriv 2 (leftBeamBasis (beamMu p ω) A₁ B₁) p.l0 =
      iteratedDeriv 2 (rightBeamBasis (beamMu p ω) p.l A₂ B₂) p.l0)
    (hjump : iteratedDeriv 3 (leftBeamBasis (beamMu p ω) A₁ B₁) p.l0 -
      iteratedDeriv 3 (rightBeamBasis (beamMu p ω) p.l A₂ B₂) p.l0 =
      ((p.kappa - ω ^ 2 * p.m) / (p.E * p.I)) *
        leftBeamBasis (beamMu p ω) A₁ B₁ p.l0) :
    IsBeamEigenfunction p ω (fun x ↦
      if x ≤ p.l0 then leftBeamBasis (beamMu p ω) A₁ B₁ x
      else rightBeamBasis (beamMu p ω) p.l A₂ B₂ x) := by
  let μ := beamMu p ω
  have hμ4 : μ ^ 4 = ω ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω
  refine isBeamEigenfunction_if_le (contDiff_leftBeamBasis μ A₁ B₁)
    (contDiff_rightBeamBasis μ p.l A₂ B₂) ?_ ?_ ?_ ?_ ?_ ?_ hm0 hm1 hm2 hjump
  · simp [leftBeamBasis]
  · simp [iteratedDeriv_two_leftBeamBasis]
  · simp [rightBeamBasis]
  · simp [iteratedDeriv_two_rightBeamBasis]
  · intro x; rw [iteratedDeriv_four_leftBeamBasis, hμ4]
  · intro x; rw [iteratedDeriv_four_rightBeamBasis, hμ4]

end Papers.arxiv_2211_01918
