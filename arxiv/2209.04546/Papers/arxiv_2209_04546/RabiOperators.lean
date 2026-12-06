/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Hirokawa, "Can quantum Rabi model
   with A^2-term avoid no-go theorem for spontaneous SUSY breaking?", arXiv:2209.04546 (v1),
   https://arxiv.org/abs/2209.04546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.BlockClosure
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Papers.arxiv_2209_04546.Unitaries
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Unbounded Boson Number-Half Operator and Quantum Rabi Hamiltonian Core

Constructs the self-adjoint bosonic free-energy operator `a† a + 1/2` on `BosonHilbert` and
`RabiHilbert`, bridges its action on `𝓢(ℝ, ℂ)` to `bosonNumberHalfSchwartz`, and defines the
quantum Rabi Hamiltonian `H(ω_a, ω_c, g, C)` on the dense Schwartz spinor core
`schwartzSpinSubmodule` (`rabiCoreH`) together with its closure (`rabiHamiltonian`, `rabiModelH`).

## Main declarations

* `Papers.«arxiv-2209.04546».bosonNumberHalfOp`, `rabiBosonNumberHalfOp`: self-adjoint
  `a† a + 1/2` on `BosonHilbert` and `RabiHilbert`, lower bound `1/2`, and compact resolvent.
* `Papers.«arxiv-2209.04546».rabiSchwartzLin`, `rabiCoreH`: equation `(1)` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)`
  and on `schwartzSpinSubmodule`.
* `Papers.«arxiv-2209.04546».rabiHamiltonian`, `rabiModelH`: closures `H(ω_a, ω_c, g, C)` and
  `H_Rabi(g) + A²`.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v1`):
  lines 110–128 (`eq:hamiltonian_0`), lines 215–218 (`H_Rabi(g)`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2209_04546

private lemma rabi_ext {ψ φ : RabiHilbert} (h1 : ψ.fst = φ.fst) (h2 : ψ.snd = φ.snd) :
    ψ = φ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma rabi_toLp_add (a₁ a₂ b₁ b₂ : BosonHilbert) :
    WithLp.toLp 2 (a₁ + a₂, b₁ + b₂) =
      WithLp.toLp 2 (a₁, b₁) + WithLp.toLp 2 (a₂, b₂) :=
  rabi_ext (by simp) (by simp)

/-! ### 1. Self-Adjoint Boson Number-Half Operator and Schwartz Core -/

/-- Self-adjoint bosonic number-half operator `a† a + 1/2 = (1/2) * harmonicOscillator1D` on
`BosonHilbert`. -/
def bosonNumberHalfOp : BosonHilbert →ₗ.[ℂ] BosonHilbert :=
  (1 / 2 : ℂ) • TauCeti.harmonicOscillator1D

theorem bosonNumberHalfOp_def :
    bosonNumberHalfOp = (1 / 2 : ℂ) • TauCeti.harmonicOscillator1D := by rfl

@[simp]
theorem bosonNumberHalfOp_domain :
    bosonNumberHalfOp.domain = TauCeti.harmonicOscillator1D.domain := by
  rfl

theorem isSelfAdjoint_bosonNumberHalfOp : IsSelfAdjoint bosonNumberHalfOp := by
  rw [bosonNumberHalfOp_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact LinearPMap.isSelfAdjoint_real_smul TauCeti.isSelfAdjoint_harmonicOscillator1D (by norm_num)

theorem hermiteFunctionLp_mem_bosonNumberHalfOp_domain (n : ℕ) :
    TauCeti.hermiteFunctionLp ℂ n ∈ bosonNumberHalfOp.domain :=
  TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain n

@[simp]
theorem bosonNumberHalfOp_hermiteFunctionLp (n : ℕ) :
    bosonNumberHalfOp
        ⟨TauCeti.hermiteFunctionLp ℂ n, hermiteFunctionLp_mem_bosonNumberHalfOp_domain n⟩ =
      (((n : ℝ) + 1 / 2 : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ n := by
  change (1 / 2 : ℂ) •
      TauCeti.harmonicOscillator1D
        ⟨TauCeti.hermiteFunctionLp ℂ n,
          TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain n⟩ = _
  rw [TauCeti.harmonicOscillator1D_hermiteFunctionLp n, smul_smul]
  congr 1
  push_cast
  ring

private lemma harmonicOscillator1D_hasCompactResolvent :
    TauCeti.harmonicOscillator1D.HasCompactResolvent := by
  let Λ : ℕ → ℂ := fun j ↦ ((2 * j + 1 : ℝ) : ℂ)
  have hreal : ∀ j, (Λ j).im = 0 := fun _ ↦ Complex.ofReal_im _
  have hI : Complex.I ∈ (MeasureTheory.lpDiagonalOp Λ).resolventSet :=
    MeasureTheory.lpDiagonalOp_mem_resolventSet hreal (by simp)
  have hd_bd : BddAbove (Set.range fun j : ℕ ↦ ‖(Complex.I - Λ j)⁻¹‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [norm_inv, Complex.norm_def, Complex.normSq_apply]
    simp only [Λ, Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub,
      Complex.sub_im, Complex.I_im, Complex.ofReal_im, sub_zero, neg_mul, mul_one]
    refine inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  let d : lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨fun j ↦ (Complex.I - Λ j)⁻¹, memℓp_infty hd_bd⟩
  have hres_eq : (MeasureTheory.lpDiagonalOp Λ).resolvent Complex.I =
      lp.diagonalCLM (p := 2) d := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    ext j
    rw [MeasureTheory.lpDiagonalOp_resolvent_apply hreal (by simp) x j, lp.diagonalCLM_apply]
  have hlim : Tendsto (fun j : ℕ ↦ ‖d j‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    change ‖(Complex.I - ((2 * (j : ℝ) + 1 : ℝ) : ℂ))⁻¹‖ ≤ 1 / ((j : ℝ) + 1)
    rw [norm_inv, one_div, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub,
      Complex.sub_im, Complex.I_im, Complex.ofReal_im, sub_zero, neg_mul, mul_one]
    refine inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hcomp_lp : IsCompactOperator ((MeasureTheory.lpDiagonalOp Λ).resolvent Complex.I) :=
    hres_eq ▸ lp.isCompactOperator_diagonalCLM (p := 2) d hlim
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    TauCeti.isSelfAdjoint_harmonicOscillator1D.I_mem_resolventSet ?_
  rw [TauCeti.harmonicOscillator1D_def, LinearPMap.resolvent_unitaryConj _ hI]
  exact ((hcomp_lp.comp_clm ((TauCeti.hermiteHilbertBasis ℂ).repr.symm.symm :
    BosonHilbert →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)).clm_comp
    ((TauCeti.hermiteHilbertBasis ℂ).repr.symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] BosonHilbert))

private lemma hasLowerBound_harmonicOscillator1D :
    TauCeti.harmonicOscillator1D.HasLowerBound 1 := by
  intro f
  change 1 * ‖(f : BosonHilbert)‖ ^ 2 ≤
    RCLike.re ⟪(f : BosonHilbert), TauCeti.harmonicOscillator1D f⟫_ℂ
  rw [one_mul, ← TauCeti.tsum_norm_sq_inner_hermiteFunctionLp (f : BosonHilbert)]
  have hhas := (TauCeti.hermiteHilbertBasis ℂ).hasSum_inner_mul_inner (f : BosonHilbert)
    (TauCeti.harmonicOscillator1D f)
  have hre : HasSum
      (fun j : ℕ ↦ (2 * (j : ℝ) + 1) * ‖⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ‖ ^ 2)
      (Complex.re ⟪(f : BosonHilbert), TauCeti.harmonicOscillator1D f⟫_ℂ) := by
    refine (Complex.reCLM.hasSum hhas).congr_fun fun j ↦ ?_
    have hinner :
        ⟪(f : BosonHilbert), TauCeti.hermiteFunctionLp ℂ j⟫_ℂ *
          ⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ =
          ((‖⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪(f : BosonHilbert), TauCeti.hermiteFunctionLp ℂ j⟫_ℂ *
            ⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ
          = (starRingEnd ℂ) ⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ *
              ⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ := by
            congr 1; exact (inner_conj_symm _ _).symm
        _ = ((‖⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow]
            exact Complex.conj_mul' _
    rw [TauCeti.coe_hermiteHilbertBasis, TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D f j,
      ← mul_assoc, mul_comm ⟪(f : BosonHilbert), TauCeti.hermiteFunctionLp ℂ j⟫_ℂ _, mul_assoc,
      hinner, Complex.reCLM_apply]
    have hreal_eq :
        ((2 * (j : ℝ) + 1 : ℝ) : ℂ) *
            ((‖⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
          (((2 * (j : ℝ) + 1) *
            ‖⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal_eq, Complex.ofReal_re]
  exact hasSum_le (fun j ↦ le_mul_of_one_le_left (sq_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    (TauCeti.summable_norm_sq_inner_hermiteFunctionLp (f : BosonHilbert)).hasSum hre

theorem hasLowerBound_bosonNumberHalfOp : bosonNumberHalfOp.HasLowerBound (1 / 2) := by
  intro f
  change (1 / 2 : ℝ) * ‖(f : BosonHilbert)‖ ^ 2 ≤
    RCLike.re ⟪(f : BosonHilbert), (1 / 2 : ℂ) • TauCeti.harmonicOscillator1D ⟨f, f.2⟩⟫_ℂ
  rw [inner_smul_right, RCLike.re_eq_complex_re,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hf' : (f : BosonHilbert) ∈ TauCeti.harmonicOscillator1D.domain := by
    rw [← bosonNumberHalfOp_domain]; exact f.2
  have hlb := hasLowerBound_harmonicOscillator1D.le_re_inner ⟨(f : BosonHilbert), hf'⟩
  rw [one_mul, RCLike.re_eq_complex_re] at hlb
  exact mul_le_mul_of_nonneg_left hlb (by norm_num)

theorem isResolventAt_real_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} {c : ℝ} (hc : c ≠ 0) {z : ℂ}
    {R : H →L[ℂ] H} (hR : LinearPMap.IsResolventAt A z R) :
    LinearPMap.IsResolventAt ((c : ℂ) • A) ((c : ℂ) * z) ((c : ℂ)⁻¹ • R) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  refine ⟨fun y ↦ A.domain.smul_mem _ (hR.mem_domain y), fun y ↦ ?_, fun x ↦ ?_⟩
  · have hmem : ((c : ℂ)⁻¹ • R) y ∈ A.domain := A.domain.smul_mem _ (hR.mem_domain y)
    have hsmul : (⟨((c : ℂ)⁻¹ • R) y, hmem⟩ : A.domain) =
        (c : ℂ)⁻¹ • (⟨R y, hR.mem_domain y⟩ : A.domain) := rfl
    change ((c : ℂ) * z) • ((c : ℂ)⁻¹ • R y) - (c : ℂ) • A ⟨((c : ℂ)⁻¹ • R) y, hmem⟩ = y
    rw [hsmul, A.map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hc', one_smul,
      show (c : ℂ) * z * (c : ℂ)⁻¹ = z by field_simp [hc']]
    exact hR.smul_sub_apply y
  · have hx' : (x : H) ∈ A.domain := x.2
    change ((c : ℂ)⁻¹ • R) (((c : ℂ) * z) • (x : H) - (c : ℂ) • A ⟨(x : H), hx'⟩) = (x : H)
    rw [show ((c : ℂ) * z) • (x : H) - (c : ℂ) • A ⟨(x : H), hx'⟩ =
        (c : ℂ) • (z • (x : H) - A ⟨(x : H), hx'⟩) by module,
      smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hc', one_smul,
      hR.apply_smul_sub ⟨(x : H), hx'⟩]

theorem hasCompactResolvent_real_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {c : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) • A).HasCompactResolvent := by
  have hRes := isResolventAt_real_smul hc (LinearPMap.isResolventAt_resolvent hA.I_mem_resolventSet)
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hRes.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hRes]
  exact (hcomp.isCompactOperator_resolvent hA.I_mem_resolventSet).smul (c : ℂ)⁻¹

theorem hasCompactResolvent_bosonNumberHalfOp : bosonNumberHalfOp.HasCompactResolvent := by
  rw [bosonNumberHalfOp_def, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  exact hasCompactResolvent_real_smul TauCeti.isSelfAdjoint_harmonicOscillator1D
    harmonicOscillator1D_hasCompactResolvent (by norm_num)

private lemma inner_hermite_two_bosonNumberHalfSchwartz (f : 𝓢(ℝ, ℂ)) (j : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ j, ((2 : ℂ) • bosonNumberHalfSchwartz f).toLp 2 volume⟫_ℂ =
      ((2 * (j : ℝ) + 1 : ℝ) : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ j, f.toLp 2 volume⟫_ℂ := by
  let h : 𝓢(ℝ, ℂ) := MeasureTheory.hermiteComplexSchwartz j
  have hh : h.toLp 2 volume = TauCeti.hermiteFunctionLp ℂ j :=
    MeasureTheory.hermiteComplexSchwartz_toLp j
  have hg : (2 : ℂ) • bosonNumberHalfSchwartz f =
      MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM f) +
      MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM f) := by
    have hbh := congrArg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ (2 : ℂ) • T f)
      bosonNumberHalfSchwartz_eq_half_oscillator
    simpa [smul_smul] using hbh
  have hq_sym := MeasureTheory.isSelfAdjoint_positionOp.isFormalAdjoint
  have hp_sym := MeasureTheory.isSelfAdjoint_momentumOp.isFormalAdjoint
  have hq2 : ⟪h.toLp 2 volume,
      (MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM f)).toLp 2 volume⟫_ℂ =
      ⟪(MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM h)).toLp 2 volume,
        f.toLp 2 volume⟫_ℂ := by
    have h1 := hq_sym ⟨h.toLp 2 volume, MeasureTheory.toLp_mem_positionOp_domain h⟩
      ⟨(MeasureTheory.positionSchwartzCLM f).toLp 2 volume,
        MeasureTheory.toLp_mem_positionOp_domain _⟩
    have h2 := hq_sym
      ⟨(MeasureTheory.positionSchwartzCLM h).toLp 2 volume,
        MeasureTheory.toLp_mem_positionOp_domain _⟩
      ⟨f.toLp 2 volume, MeasureTheory.toLp_mem_positionOp_domain f⟩
    simp only [MeasureTheory.positionOp_toLp] at h1 h2
    exact h1.symm.trans h2.symm
  have hp2 : ⟪h.toLp 2 volume,
      (MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM f)).toLp 2 volume⟫_ℂ =
      ⟪(MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM h)).toLp 2 volume,
        f.toLp 2 volume⟫_ℂ := by
    have h1 := hp_sym ⟨h.toLp 2 volume, MeasureTheory.toLp_mem_momentumOp_domain h⟩
      ⟨(MeasureTheory.momentumSchwartzCLM f).toLp 2 volume,
        MeasureTheory.toLp_mem_momentumOp_domain _⟩
    have h2 := hp_sym
      ⟨(MeasureTheory.momentumSchwartzCLM h).toLp 2 volume,
        MeasureTheory.toLp_mem_momentumOp_domain _⟩
      ⟨f.toLp 2 volume, MeasureTheory.toLp_mem_momentumOp_domain f⟩
    simp only [MeasureTheory.momentumOp_toLp] at h1 h2
    exact h1.symm.trans h2.symm
  have hadd_toLp : ∀ a b : 𝓢(ℝ, ℂ),
      (a + b).toLp 2 volume = a.toLp 2 volume + b.toLp 2 volume := fun a b ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_add]
  have heig : MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM h) +
      MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM h) =
      ((2 * (j : ℝ) + 1 : ℝ) : ℂ) • h := by
    have hbh := congrArg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ (2 : ℂ) • T h)
      bosonNumberHalfSchwartz_eq_half_oscillator
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_smul,
      show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul] at hbh
    rw [← hbh, show h = MeasureTheory.hermiteComplexSchwartz j from rfl,
      bosonNumberHalfSchwartz_hermite j, smul_smul]
    congr 1
    push_cast
    ring
  rw [← hh, hg, hadd_toLp, inner_add_right, hq2, hp2, ← inner_add_left, ← hadd_toLp, heig,
    ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_smul,
    SchwartzMap.toLpCLM_apply, inner_smul_left, Complex.conj_ofReal]

theorem toLp_mem_bosonNumberHalfOp_domain (f : 𝓢(ℝ, ℂ)) :
    f.toLp 2 volume ∈ bosonNumberHalfOp.domain := by
  rw [bosonNumberHalfOp_domain, TauCeti.mem_harmonicOscillator1D_domain_iff_summable]
  have hs := TauCeti.summable_norm_sq_inner_hermiteFunctionLp
    (((2 : ℂ) • bosonNumberHalfSchwartz f).toLp 2 volume)
  refine hs.congr fun j ↦ ?_
  rw [inner_hermite_two_bosonNumberHalfSchwartz f j, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

@[simp]
theorem bosonNumberHalfOp_toLp (f : 𝓢(ℝ, ℂ)) :
    bosonNumberHalfOp ⟨f.toLp 2 volume, toLp_mem_bosonNumberHalfOp_domain f⟩ =
      (bosonNumberHalfSchwartz f).toLp 2 volume := by
  have hf_mem : f.toLp 2 volume ∈ TauCeti.harmonicOscillator1D.domain :=
    toLp_mem_bosonNumberHalfOp_domain f
  have hharm : TauCeti.harmonicOscillator1D ⟨f.toLp 2 volume, hf_mem⟩ =
      ((2 : ℂ) • bosonNumberHalfSchwartz f).toLp 2 volume := by
    apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
    ext j
    rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
      TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D ⟨f.toLp 2 volume, hf_mem⟩ j,
      inner_hermite_two_bosonNumberHalfSchwartz f j]
  change (1 / 2 : ℂ) • TauCeti.harmonicOscillator1D ⟨f.toLp 2 volume, hf_mem⟩ = _
  rw [hharm, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
    ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_smul, smul_smul]
  norm_num

private lemma bosonNumberHalfCore_adjoint_eq :
    (bosonNumberHalfOp.domRestrict schwartzSubmodule)† = bosonNumberHalfOp := by
  let S := bosonNumberHalfOp.domRestrict schwartzSubmodule
  have hS_dom : S.domain = schwartzSubmodule := by
    ext ψ
    simp only [S, LinearPMap.domRestrict_domain, Submodule.mem_inf, mem_schwartzSubmodule_iff,
      and_iff_left_iff_imp]
    rintro ⟨f, rfl⟩; exact toLp_mem_bosonNumberHalfOp_domain f
  have hS_dense : Dense (S.domain : Set BosonHilbert) := hS_dom ▸ dense_schwartzSubmodule
  have hS_le : S ≤ bosonNumberHalfOp := LinearPMap.domRestrict_le
  have hge : bosonNumberHalfOp ≤ S† := by
    rw [← LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_bosonNumberHalfOp]
    exact LinearPMap.adjoint_antitone hS_dense hS_le
  have hinner_adj : ∀ (y : S†.domain) (j : ℕ),
      ⟪TauCeti.hermiteFunctionLp ℂ j, S† y⟫_ℂ =
        (((j : ℝ) + 1 / 2 : ℝ) : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ j, (y : BosonHilbert)⟫_ℂ := by
    intro y j
    have hj_mem : TauCeti.hermiteFunctionLp ℂ j ∈ S.domain :=
      ⟨mem_schwartzSubmodule_iff.mpr
          ⟨MeasureTheory.hermiteComplexSchwartz j, MeasureTheory.hermiteComplexSchwartz_toLp j⟩,
        hermiteFunctionLp_mem_bosonNumberHalfOp_domain j⟩
    have hfa := (LinearPMap.adjoint_isFormalAdjoint (T := S) hS_dense)
      y ⟨TauCeti.hermiteFunctionLp ℂ j, hj_mem⟩
    have hS_apply : S ⟨TauCeti.hermiteFunctionLp ℂ j, hj_mem⟩ =
        (((j : ℝ) + 1 / 2 : ℝ) : ℂ) • TauCeti.hermiteFunctionLp ℂ j :=
      (LinearPMap.domRestrict_apply
        (x := (⟨TauCeti.hermiteFunctionLp ℂ j, hj_mem⟩ :
          (bosonNumberHalfOp.domRestrict schwartzSubmodule).domain))
        (y := ⟨TauCeti.hermiteFunctionLp ℂ j,
          hermiteFunctionLp_mem_bosonNumberHalfOp_domain j⟩) rfl).trans
        (bosonNumberHalfOp_hermiteFunctionLp j)
    calc ⟪TauCeti.hermiteFunctionLp ℂ j, S† y⟫_ℂ
        = (starRingEnd ℂ) ⟪S† y, TauCeti.hermiteFunctionLp ℂ j⟫_ℂ := (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) ⟪(y : BosonHilbert), S ⟨TauCeti.hermiteFunctionLp ℂ j, hj_mem⟩⟫_ℂ := by
          rw [hfa]
      _ = ⟪S ⟨TauCeti.hermiteFunctionLp ℂ j, hj_mem⟩, (y : BosonHilbert)⟫_ℂ :=
          inner_conj_symm _ _
      _ = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ j, (y : BosonHilbert)⟫_ℂ := by
          rw [hS_apply, inner_smul_left]
          simp only [Complex.conj_ofReal]
  refine le_antisymm ?_ hge
  refine ⟨fun y hy ↦ ?_, fun {y₁ y₂} hy ↦ ?_⟩
  · rw [bosonNumberHalfOp_domain, TauCeti.mem_harmonicOscillator1D_domain_iff_summable]
    have hs := (TauCeti.summable_norm_sq_inner_hermiteFunctionLp (S† ⟨y, hy⟩)).const_smul (4 : ℝ)
    refine hs.congr fun j ↦ ?_
    have hj := hinner_adj ⟨y, hy⟩ j
    have hj2 : (((2 * (j : ℝ) + 1 : ℝ) : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ j, y⟫_ℂ) =
        (2 : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ j, S† ⟨y, hy⟩⟫_ℂ := by
      rw [hj]; push_cast; ring
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hj2
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), show ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) by norm_num] at hnorm
    exact hnorm.symm
  · apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
    ext j
    rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply,
      hinner_adj y₁ j, hy]
    change _ = ⟪TauCeti.hermiteFunctionLp ℂ j,
      (1 / 2 : ℂ) • TauCeti.harmonicOscillator1D ⟨(y₂ : BosonHilbert), y₂.2⟩⟫_ℂ
    rw [inner_smul_right, TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D ⟨_, y₂.2⟩ j]
    push_cast; ring

theorem isEssentiallySelfAdjoint_bosonNumberHalfCore :
    (bosonNumberHalfOp.domRestrict schwartzSubmodule).IsEssentiallySelfAdjoint := by
  let S := bosonNumberHalfOp.domRestrict schwartzSubmodule
  have hS_dom : S.domain = schwartzSubmodule := by
    ext ψ
    simp only [S, LinearPMap.domRestrict_domain, Submodule.mem_inf, mem_schwartzSubmodule_iff,
      and_iff_left_iff_imp]
    rintro ⟨f, rfl⟩; exact toLp_mem_bosonNumberHalfOp_domain f
  have hS_dense : Dense (S.domain : Set BosonHilbert) := hS_dom ▸ dense_schwartzSubmodule
  have hS_sym : S.IsFormalAdjoint S :=
    isSelfAdjoint_bosonNumberHalfOp.isFormalAdjoint.mono
      LinearPMap.domRestrict_le LinearPMap.domRestrict_le
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hS_dense hS_sym]
  show IsSelfAdjoint S†
  rw [bosonNumberHalfCore_adjoint_eq]
  exact isSelfAdjoint_bosonNumberHalfOp

theorem closure_bosonNumberHalfCore :
    (bosonNumberHalfOp.domRestrict schwartzSubmodule).closure = bosonNumberHalfOp :=
  (isEssentiallySelfAdjoint_bosonNumberHalfCore.eq_closure_of_le_of_isSelfAdjoint
    isSelfAdjoint_bosonNumberHalfOp LinearPMap.domRestrict_le).symm

private lemma rabi_fst_sub (a b : RabiHilbert) : (a - b).fst = a.fst - b.fst := rfl
private lemma rabi_snd_sub (a b : RabiHilbert) : (a - b).snd = a.snd - b.snd := rfl
private lemma rabi_fst_smul (c : ℂ) (a : RabiHilbert) : (c • a).fst = c • a.fst := rfl
private lemma rabi_snd_smul (c : ℂ) (a : RabiHilbert) : (c • a).snd = c • a.snd := rfl

/-- Free bosonic number-half operator `(a† a + 1/2) ⊗ I_spin` on `RabiHilbert`. -/
def rabiBosonNumberHalfOp : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  LinearPMap.diagBlockPMap bosonNumberHalfOp bosonNumberHalfOp

theorem rabiBosonNumberHalfOp_def :
    rabiBosonNumberHalfOp = LinearPMap.diagBlockPMap bosonNumberHalfOp bosonNumberHalfOp := by rfl

theorem mem_rabiBosonNumberHalfOp_domain_iff {ψ : RabiHilbert} :
    ψ ∈ rabiBosonNumberHalfOp.domain ↔
      ψ.fst ∈ bosonNumberHalfOp.domain ∧ ψ.snd ∈ bosonNumberHalfOp.domain :=
  LinearPMap.mem_diagBlockPMap_domain_iff

@[simp]
theorem rabiBosonNumberHalfOp_apply_fst (x : rabiBosonNumberHalfOp.domain) :
    (rabiBosonNumberHalfOp x).fst =
      bosonNumberHalfOp ⟨(x : RabiHilbert).fst, (mem_rabiBosonNumberHalfOp_domain_iff.mp x.2).1⟩ :=
  LinearPMap.diagBlockPMap_apply_fst _ _ ⟨(x : RabiHilbert), rabiBosonNumberHalfOp_def ▸ x.2⟩

@[simp]
theorem rabiBosonNumberHalfOp_apply_snd (x : rabiBosonNumberHalfOp.domain) :
    (rabiBosonNumberHalfOp x).snd =
      bosonNumberHalfOp ⟨(x : RabiHilbert).snd, (mem_rabiBosonNumberHalfOp_domain_iff.mp x.2).2⟩ :=
  LinearPMap.diagBlockPMap_apply_snd _ _ ⟨(x : RabiHilbert), rabiBosonNumberHalfOp_def ▸ x.2⟩

theorem isSelfAdjoint_rabiBosonNumberHalfOp : IsSelfAdjoint rabiBosonNumberHalfOp := by
  rw [rabiBosonNumberHalfOp_def]
  let S := LinearPMap.diagBlockPMap bosonNumberHalfOp bosonNumberHalfOp
  have hS_dense : Dense (S.domain : Set RabiHilbert) := by
    refine dense_schwartzSpinSubmodule.mono fun ψ hψ ↦ ?_
    rw [SetLike.mem_coe, mem_schwartzSpinSubmodule_iff] at hψ
    obtain ⟨f, k, rfl⟩ := hψ
    rw [SetLike.mem_coe, LinearPMap.mem_diagBlockPMap_domain_iff, WithLp.toLp_fst, WithLp.toLp_snd]
    exact ⟨toLp_mem_bosonNumberHalfOp_domain f, toLp_mem_bosonNumberHalfOp_domain k⟩
  have hsym : S.IsFormalAdjoint S := by
    intro x y
    change ⟪(S x).fst, (y : RabiHilbert).fst⟫_ℂ + ⟪(S x).snd, (y : RabiHilbert).snd⟫_ℂ =
      ⟪(x : RabiHilbert).fst, (S y).fst⟫_ℂ + ⟪(x : RabiHilbert).snd, (S y).snd⟫_ℂ
    rw [LinearPMap.diagBlockPMap_apply_fst, LinearPMap.diagBlockPMap_apply_fst,
      LinearPMap.diagBlockPMap_apply_snd, LinearPMap.diagBlockPMap_apply_snd]
    have hs := isSelfAdjoint_bosonNumberHalfOp.isFormalAdjoint
    rw [hs ⟨(x : RabiHilbert).fst, (LinearPMap.mem_diagBlockPMap_domain_iff.mp x.2).1⟩
        ⟨(y : RabiHilbert).fst, (LinearPMap.mem_diagBlockPMap_domain_iff.mp y.2).1⟩,
      hs ⟨(x : RabiHilbert).snd, (LinearPMap.mem_diagBlockPMap_domain_iff.mp x.2).2⟩
        ⟨(y : RabiHilbert).snd, (LinearPMap.mem_diagBlockPMap_domain_iff.mp y.2).2⟩]
  have hnegI_surj :
      ∀ φ : RabiHilbert, ∃ x : S.domain, (-Complex.I) • (x : RabiHilbert) - S x = φ := by
    intro φ
    have hnegI := isSelfAdjoint_bosonNumberHalfOp.neg_I_mem_resolventSet
    let R := bosonNumberHalfOp.resolvent (-Complex.I)
    let u₁ := R φ.fst; let u₂ := R φ.snd
    have hu₁ := LinearPMap.resolvent_mem_domain hnegI φ.fst
    have hu₂ := LinearPMap.resolvent_mem_domain hnegI φ.snd
    refine ⟨⟨WithLp.toLp 2 (u₁, u₂),
      LinearPMap.toLp_mem_diagBlockPMap_domain ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩⟩, ?_⟩
    rw [LinearPMap.diagBlockPMap_apply_toLp ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩]
    refine rabi_ext ?_ ?_
    · exact LinearPMap.smul_sub_apply_resolvent hnegI φ.fst
    · exact LinearPMap.smul_sub_apply_resolvent hnegI φ.snd
  have hI_surj :
      ∀ φ : RabiHilbert, ∃ x : S.domain, Complex.I • (x : RabiHilbert) - S x = φ := by
    intro φ
    have hI := isSelfAdjoint_bosonNumberHalfOp.I_mem_resolventSet
    let R := bosonNumberHalfOp.resolvent Complex.I
    let u₁ := R φ.fst; let u₂ := R φ.snd
    have hu₁ := LinearPMap.resolvent_mem_domain hI φ.fst
    have hu₂ := LinearPMap.resolvent_mem_domain hI φ.snd
    refine ⟨⟨WithLp.toLp 2 (u₁, u₂),
      LinearPMap.toLp_mem_diagBlockPMap_domain ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩⟩, ?_⟩
    rw [LinearPMap.diagBlockPMap_apply_toLp ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩]
    refine rabi_ext ?_ ?_
    · exact LinearPMap.smul_sub_apply_resolvent hI φ.fst
    · exact LinearPMap.smul_sub_apply_resolvent hI φ.snd
  have hadj_le : S† ≤ S := by
    refine ⟨fun y hy ↦ ?_, fun {y₁ y₂} hy ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hnegI_surj ((-Complex.I) • y - S† ⟨y, hy⟩)
      obtain ⟨w, hw⟩ := hI_surj (y - (x : RabiHilbert))
      have horth : ⟪y - (x : RabiHilbert), Complex.I • (w : RabiHilbert) - S w⟫_ℂ = 0 := by
        have hfa := LinearPMap.adjoint_isFormalAdjoint (T := S) hS_dense ⟨y, hy⟩ w
        have hxs := hsym x w
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          ← hfa, ← hxs]
        have h1 : Complex.I * ⟪y, (w : RabiHilbert)⟫_ℂ - ⟪S† ⟨y, hy⟩, (w : RabiHilbert)⟫_ℂ =
            ⟪(-Complex.I) • y - S† ⟨y, hy⟩, (w : RabiHilbert)⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left]
          simp only [map_neg, Complex.conj_I, neg_neg]
        have h2 :
            Complex.I * ⟪(x : RabiHilbert), (w : RabiHilbert)⟫_ℂ - ⟪S x, (w : RabiHilbert)⟫_ℂ =
            ⟪(-Complex.I) • (x : RabiHilbert) - S x, (w : RabiHilbert)⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left]
          simp only [map_neg, Complex.conj_I, neg_neg]
        rw [h1, h2, hx, sub_self]
      rw [hw, inner_self_eq_zero, sub_eq_zero] at horth
      rw [horth]
      exact x.2
    · obtain ⟨x, hx⟩ := hnegI_surj ((-Complex.I) • (y₁ : RabiHilbert) - S† y₁)
      obtain ⟨w, hw⟩ := hI_surj ((y₁ : RabiHilbert) - (x : RabiHilbert))
      have horth : ⟪(y₁ : RabiHilbert) - (x : RabiHilbert),
          Complex.I • (w : RabiHilbert) - S w⟫_ℂ = 0 := by
        have hfa := LinearPMap.adjoint_isFormalAdjoint (T := S) hS_dense y₁ w
        have hxs := hsym x w
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          ← hfa, ← hxs]
        have h1 : Complex.I * ⟪(y₁ : RabiHilbert), (w : RabiHilbert)⟫_ℂ -
              ⟪S† y₁, (w : RabiHilbert)⟫_ℂ =
            ⟪(-Complex.I) • (y₁ : RabiHilbert) - S† y₁, (w : RabiHilbert)⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left]
          simp only [map_neg, Complex.conj_I, neg_neg]
        have h2 :
            Complex.I * ⟪(x : RabiHilbert), (w : RabiHilbert)⟫_ℂ - ⟪S x, (w : RabiHilbert)⟫_ℂ =
            ⟪(-Complex.I) • (x : RabiHilbert) - S x, (w : RabiHilbert)⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left]
          simp only [map_neg, Complex.conj_I, neg_neg]
        rw [h1, h2, hx, sub_self]
      rw [hw, inner_self_eq_zero, sub_eq_zero] at horth
      have hxy₂ : x = y₂ := Subtype.ext (horth.symm.trans hy)
      rw [← horth] at hx
      exact (sub_right_inj.mp hx.symm).trans (congrArg S hxy₂)
  exact LinearPMap.isSelfAdjoint_def.mpr (le_antisymm hadj_le (hsym.le_adjoint hS_dense))

theorem hasLowerBound_rabiBosonNumberHalfOp : rabiBosonNumberHalfOp.HasLowerBound (1 / 2) := by
  intro ψ
  change (1 / 2 : ℝ) * ‖(ψ : RabiHilbert)‖ ^ 2 ≤
    RCLike.re ⟪(ψ : RabiHilbert), rabiBosonNumberHalfOp ψ⟫_ℂ
  have hin : ⟪(ψ : RabiHilbert), rabiBosonNumberHalfOp ψ⟫_ℂ =
      ⟪(ψ : RabiHilbert).fst,
          bosonNumberHalfOp ⟨(ψ : RabiHilbert).fst,
            (mem_rabiBosonNumberHalfOp_domain_iff.mp ψ.2).1⟩⟫_ℂ +
        ⟪(ψ : RabiHilbert).snd,
          bosonNumberHalfOp ⟨(ψ : RabiHilbert).snd,
            (mem_rabiBosonNumberHalfOp_domain_iff.mp ψ.2).2⟩⟫_ℂ := by
    rw [← rabiBosonNumberHalfOp_apply_fst ψ, ← rabiBosonNumberHalfOp_apply_snd ψ]
    exact WithLp.prod_inner_apply (ψ : RabiHilbert) (rabiBosonNumberHalfOp ψ)
  rw [WithLp.prod_norm_sq_eq_of_L2, hin, map_add, mul_add]
  exact add_le_add
    (hasLowerBound_bosonNumberHalfOp.le_re_inner
      ⟨(ψ : RabiHilbert).fst, (mem_rabiBosonNumberHalfOp_domain_iff.mp ψ.2).1⟩)
    (hasLowerBound_bosonNumberHalfOp.le_re_inner
      ⟨(ψ : RabiHilbert).snd, (mem_rabiBosonNumberHalfOp_domain_iff.mp ψ.2).2⟩)

theorem hasCompactResolvent_rabiBosonNumberHalfOp : rabiBosonNumberHalfOp.HasCompactResolvent := by
  have hI := isSelfAdjoint_bosonNumberHalfOp.I_mem_resolventSet
  let R₁ := bosonNumberHalfOp.resolvent Complex.I
  let R := ContinuousLinearMap.blockOp R₁ 0 0 R₁
  have hRfst : ∀ y : RabiHilbert, (R y).fst = R₁ y.fst := fun y ↦ by
    rw [ContinuousLinearMap.fst_blockOp_apply]
    simp only [zero_apply, add_zero]
  have hRsnd : ∀ y : RabiHilbert, (R y).snd = R₁ y.snd := fun y ↦ by
    rw [ContinuousLinearMap.snd_blockOp_apply]
    simp only [zero_apply, zero_add]
  have hres : LinearPMap.IsResolventAt rabiBosonNumberHalfOp Complex.I R := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [mem_rabiBosonNumberHalfOp_domain_iff, hRfst y, hRsnd y]
      exact ⟨LinearPMap.resolvent_mem_domain hI _, LinearPMap.resolvent_mem_domain hI _⟩
    · have hmem : R y ∈ rabiBosonNumberHalfOp.domain := by
        rw [mem_rabiBosonNumberHalfOp_domain_iff, hRfst y, hRsnd y]
        exact ⟨LinearPMap.resolvent_mem_domain hI _, LinearPMap.resolvent_mem_domain hI _⟩
      refine rabi_ext ?_ ?_
      · have heq : (⟨(R y).fst, (mem_rabiBosonNumberHalfOp_domain_iff.mp hmem).1⟩ :
            bosonNumberHalfOp.domain) =
            ⟨R₁ y.fst, LinearPMap.resolvent_mem_domain hI y.fst⟩ := Subtype.ext (hRfst y)
        rw [rabi_fst_sub, rabi_fst_smul, rabiBosonNumberHalfOp_apply_fst, heq, hRfst y]
        exact LinearPMap.smul_sub_apply_resolvent hI y.fst
      · have heq : (⟨(R y).snd, (mem_rabiBosonNumberHalfOp_domain_iff.mp hmem).2⟩ :
            bosonNumberHalfOp.domain) =
            ⟨R₁ y.snd, LinearPMap.resolvent_mem_domain hI y.snd⟩ := Subtype.ext (hRsnd y)
        rw [rabi_snd_sub, rabi_snd_smul, rabiBosonNumberHalfOp_apply_snd, heq, hRsnd y]
        exact LinearPMap.smul_sub_apply_resolvent hI y.snd
    · refine rabi_ext ?_ ?_
      · rw [hRfst _, rabi_fst_sub, rabi_fst_smul, rabiBosonNumberHalfOp_apply_fst]
        exact LinearPMap.resolvent_smul_sub_apply hI _
      · rw [hRsnd _, rabi_snd_sub, rabi_snd_smul, rabiBosonNumberHalfOp_apply_snd]
        exact LinearPMap.resolvent_smul_sub_apply hI _
  have hR₁ := hasCompactResolvent_bosonNumberHalfOp.isCompactOperator_resolvent hI
  have hR_eq : R = WithLp.inlL 2 ℂ BosonHilbert BosonHilbert ∘L
      (R₁ ∘L WithLp.fstL 2 ℂ BosonHilbert BosonHilbert) +
      WithLp.inrL 2 ℂ BosonHilbert BosonHilbert ∘L
      (R₁ ∘L WithLp.sndL 2 ℂ BosonHilbert BosonHilbert) := by
    change ContinuousLinearMap.blockOp R₁ 0 0 R₁ = _
    rw [ContinuousLinearMap.blockOp_def]
    simp only [ContinuousLinearMap.zero_comp, add_zero, zero_add]
  have hR_comp : IsCompactOperator R := by
    rw [hR_eq]
    have hc1 : IsCompactOperator (WithLp.inlL 2 ℂ BosonHilbert BosonHilbert ∘L
        (R₁ ∘L WithLp.fstL 2 ℂ BosonHilbert BosonHilbert)) :=
      (hR₁.comp_clm (WithLp.fstL 2 ℂ BosonHilbert BosonHilbert)).clm_comp
        (WithLp.inlL 2 ℂ BosonHilbert BosonHilbert)
    have hc2 : IsCompactOperator (WithLp.inrL 2 ℂ BosonHilbert BosonHilbert ∘L
        (R₁ ∘L WithLp.sndL 2 ℂ BosonHilbert BosonHilbert)) :=
      (hR₁.comp_clm (WithLp.sndL 2 ℂ BosonHilbert BosonHilbert)).clm_comp
        (WithLp.inrL 2 ℂ BosonHilbert BosonHilbert)
    exact hc1.add hc2
  exact LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_resolventSet
    (LinearPMap.resolvent_eq_of_isResolventAt hres ▸ hR_comp)

theorem rabiBosonCore_eq_diagBlockPMap :
    rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule =
      LinearPMap.diagBlockPMap (bosonNumberHalfOp.domRestrict schwartzSubmodule)
        (bosonNumberHalfOp.domRestrict schwartzSubmodule) := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext ψ
    simp only [LinearPMap.domRestrict_domain, Submodule.mem_inf,
      mem_rabiBosonNumberHalfOp_domain_iff, LinearPMap.mem_diagBlockPMap_domain_iff,
      mem_schwartzSpinSubmodule_iff, mem_schwartzSubmodule_iff]
    constructor
    · rintro ⟨⟨f, g, rfl⟩, _⟩
      exact ⟨⟨⟨f, rfl⟩, toLp_mem_bosonNumberHalfOp_domain f⟩,
        ⟨⟨g, rfl⟩, toLp_mem_bosonNumberHalfOp_domain g⟩⟩
    · rintro ⟨⟨⟨f, hf⟩, _⟩, ⟨⟨g, hg⟩, _⟩⟩
      refine ⟨⟨f, g, rabi_ext hf.symm hg.symm⟩, ?_⟩
      exact ⟨hf ▸ toLp_mem_bosonNumberHalfOp_domain f, hg ▸ toLp_mem_bosonNumberHalfOp_domain g⟩
  · have hL : rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule ⟨x, hx₁⟩ =
        rabiBosonNumberHalfOp ⟨x, hx₁.2⟩ :=
      LinearPMap.domRestrict_apply rfl
    refine rabi_ext ?_ ?_
    · rw [congrArg WithLp.fst hL, rabiBosonNumberHalfOp_apply_fst,
        LinearPMap.diagBlockPMap_apply_fst]
      exact (LinearPMap.domRestrict_apply
        (x := (⟨x.fst, (LinearPMap.mem_diagBlockPMap_domain_iff.mp hx₂).1⟩ :
          (bosonNumberHalfOp.domRestrict schwartzSubmodule).domain))
        (y := ⟨x.fst, (mem_rabiBosonNumberHalfOp_domain_iff.mp hx₁.2).1⟩) rfl).symm
    · rw [congrArg WithLp.snd hL, rabiBosonNumberHalfOp_apply_snd,
        LinearPMap.diagBlockPMap_apply_snd]
      exact (LinearPMap.domRestrict_apply
        (x := (⟨x.snd, (LinearPMap.mem_diagBlockPMap_domain_iff.mp hx₂).2⟩ :
          (bosonNumberHalfOp.domRestrict schwartzSubmodule).domain))
        (y := ⟨x.snd, (mem_rabiBosonNumberHalfOp_domain_iff.mp hx₁.2).2⟩) rfl).symm

theorem closure_rabiBosonNumberHalfCore :
    (rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule).closure = rabiBosonNumberHalfOp := by
  rw [rabiBosonCore_eq_diagBlockPMap,
    LinearPMap.closure_diagBlockPMap isEssentiallySelfAdjoint_bosonNumberHalfCore.isClosable
      isEssentiallySelfAdjoint_bosonNumberHalfCore.isClosable,
    closure_bosonNumberHalfCore, ← rabiBosonNumberHalfOp_def]

theorem isEssentiallySelfAdjoint_rabiBosonNumberHalfCore :
    (rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule).IsEssentiallySelfAdjoint := by
  refine ⟨?_, ?_, ?_⟩
  · have hdom : (rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule).domain =
        schwartzSpinSubmodule := by
      ext ψ
      simp only [LinearPMap.domRestrict_domain, Submodule.mem_inf, mem_schwartzSpinSubmodule_iff,
        mem_rabiBosonNumberHalfOp_domain_iff, and_iff_left_iff_imp]
      rintro ⟨f, k, rfl⟩
      exact ⟨toLp_mem_bosonNumberHalfOp_domain f, toLp_mem_bosonNumberHalfOp_domain k⟩
    rw [hdom]
    exact dense_schwartzSpinSubmodule
  · have hcl := isSelfAdjoint_rabiBosonNumberHalfOp.isEssentiallySelfAdjoint.isClosable
    exact hcl.leIsClosable LinearPMap.domRestrict_le
  · rw [closure_rabiBosonNumberHalfCore]
    exact isSelfAdjoint_rabiBosonNumberHalfOp

/-! ### 2. Quantum Rabi Hamiltonian with A²-Term `H(ω_a, ω_c, g, C)` -/

/-- Schwartz-space action of `H(ω_a, ω_c, g, C)` on `𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)` from eq. `(1)`. -/
def rabiSchwartzLin (hbar ω_a ω_c g C : ℝ) :
    (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) →ₗ[ℂ] (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) where
  toFun p :=
    ( ((hbar * ω_a / 2 : ℝ) : ℂ) • p.1 + ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.1 +
        ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.2 +
        ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.1,
      -((hbar * ω_a / 2 : ℝ) : ℂ) • p.2 + ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.2 +
        ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.1 +
        ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.2 )
  map_add' p q := by
    refine Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_) <;>
    · simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, smul_apply, smul_eq_mul]
      ring
  map_smul' c p := by
    have h1 : (c • p).1 = c • p.1 := rfl
    have h2 : (c • p).2 = c • p.2 := rfl
    refine Prod.ext (SchwartzMap.ext fun x ↦ ?_) (SchwartzMap.ext fun x ↦ ?_)
    · rw [h1, h2]
      change (((hbar * ω_a / 2 : ℝ) : ℂ) • (c • p.1) +
            ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz (c • p.1) +
            ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz (c • p.2) +
            ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz (c • p.1)) x =
          c * (((hbar * ω_a / 2 : ℝ) : ℂ) • p.1 +
            ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.1 +
            ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.2 +
            ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.1) x
      simp only [map_smul, add_apply, smul_apply, smul_eq_mul]; ring
    · rw [h1, h2]
      change (-((hbar * ω_a / 2 : ℝ) : ℂ) • (c • p.2) +
            ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz (c • p.2) +
            ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz (c • p.1) +
            ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz (c • p.2)) x =
          c * (-((hbar * ω_a / 2 : ℝ) : ℂ) • p.2 +
            ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.2 +
            ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.1 +
            ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.2) x
      simp only [map_smul, add_apply, smul_apply, smul_eq_mul]; ring

theorem rabiSchwartzLin_apply (hbar ω_a ω_c g C : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    rabiSchwartzLin hbar ω_a ω_c g C p =
      ( ((hbar * ω_a / 2 : ℝ) : ℂ) • p.1 +
          ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.1 +
          ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.2 +
          ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.1,
        -((hbar * ω_a / 2 : ℝ) : ℂ) • p.2 +
          ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.2 +
          ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.1 +
          ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.2 ) := by rfl

@[simp]
theorem rabiSchwartzLin_fst (hbar ω_a ω_c g C : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    (rabiSchwartzLin hbar ω_a ω_c g C p).1 =
      ((hbar * ω_a / 2 : ℝ) : ℂ) • p.1 +
        ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.1 +
        ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.2 +
        ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.1 := by rfl

@[simp]
theorem rabiSchwartzLin_snd (hbar ω_a ω_c g C : ℝ) (p : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) :
    (rabiSchwartzLin hbar ω_a ω_c g C p).2 =
      -((hbar * ω_a / 2 : ℝ) : ℂ) • p.2 +
        ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz p.2 +
        ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz p.1 +
        ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz p.2 := by rfl

private def schwartzSpinToLpLM : (𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)) →ₗ[ℂ] RabiHilbert where
  toFun p := WithLp.toLp 2 (p.1.toLp 2 volume, p.2.toLp 2 volume)
  map_add' p q := by
    refine rabi_ext ?_ ?_
    · change (p.1 + q.1).toLp 2 volume = p.1.toLp 2 volume + q.1.toLp 2 volume
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_add]
    · change (p.2 + q.2).toLp 2 volume = p.2.toLp 2 volume + q.2.toLp 2 volume
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_add]
  map_smul' c p := by
    refine rabi_ext ?_ ?_
    · change (c • p.1).toLp 2 volume = c • p.1.toLp 2 volume
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_smul]
    · change (c • p.2).toLp 2 volume = c • p.2.toLp 2 volume
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_smul]

private lemma injective_schwartzSpinToLpLM : Function.Injective schwartzSpinToLpLM := by
  intro p q hpq
  exact Prod.ext
    (toLp_schwartz_injective (by simpa [schwartzSpinToLpLM] using congrArg WithLp.fst hpq))
    (toLp_schwartz_injective (by simpa [schwartzSpinToLpLM] using congrArg WithLp.snd hpq))

private lemma range_schwartzSpinToLpLM :
    LinearMap.range schwartzSpinToLpLM = schwartzSpinSubmodule := by
  ext ψ
  simp only [LinearMap.mem_range, mem_schwartzSpinSubmodule_iff, schwartzSpinToLpLM,
    LinearMap.coe_mk, AddHom.coe_mk, Prod.exists]
  exact ⟨fun ⟨f, k, h⟩ ↦ ⟨f, k, h.symm⟩, fun ⟨f, k, h⟩ ↦ ⟨f, k, h.symm⟩⟩

/-- Quantum Rabi Hamiltonian `H(ω_a, ω_c, g, C)` from eq. `(1)` restricted to the dense Schwartz
spinor core `schwartzSpinSubmodule`. -/
def rabiCoreH (hbar ω_a ω_c g C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  let equiv := LinearEquiv.ofInjective schwartzSpinToLpLM injective_schwartzSpinToLpLM
  { domain := schwartzSpinSubmodule
    toFun := (schwartzSpinToLpLM.comp (rabiSchwartzLin hbar ω_a ω_c g C)).comp
      ((equiv.symm : LinearMap.range schwartzSpinToLpLM →ₗ[ℂ] 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ)).comp
        (LinearEquiv.ofEq _ _ range_schwartzSpinToLpLM.symm : _ →ₗ[ℂ] _)) }

@[simp]
theorem rabiCoreH_domain (hbar ω_a ω_c g C : ℝ) :
    (rabiCoreH hbar ω_a ω_c g C).domain = schwartzSpinSubmodule := by rfl

theorem toLp_mem_rabiCoreH_domain (hbar ω_a ω_c g C : ℝ) (f k : 𝓢(ℝ, ℂ)) :
    WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume) ∈ (rabiCoreH hbar ω_a ω_c g C).domain :=
  mem_schwartzSpinSubmodule_iff.mpr ⟨f, k, rfl⟩

@[simp]
theorem rabiCoreH_apply_toLp (hbar ω_a ω_c g C : ℝ) (f k : 𝓢(ℝ, ℂ)) :
    rabiCoreH hbar ω_a ω_c g C
        ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume),
          toLp_mem_rabiCoreH_domain hbar ω_a ω_c g C f k⟩ =
      WithLp.toLp 2
        ((rabiSchwartzLin hbar ω_a ω_c g C (f, k)).1.toLp 2 volume,
          (rabiSchwartzLin hbar ω_a ω_c g C (f, k)).2.toLp 2 volume) := by
  exact congrArg (fun p ↦ schwartzSpinToLpLM (rabiSchwartzLin hbar ω_a ω_c g C p))
    ((LinearEquiv.ofInjective schwartzSpinToLpLM injective_schwartzSpinToLpLM).symm_apply_apply
      (f, k))

/-- Self-adjoint quantum Rabi Hamiltonian `H(ω_a, ω_c, g, C)` on `RabiHilbert`, defined as the
operator closure of `rabiCoreH hbar ω_a ω_c g C`. -/
def rabiHamiltonian (hbar ω_a ω_c g C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  (rabiCoreH hbar ω_a ω_c g C).closure

theorem rabiHamiltonian_def (hbar ω_a ω_c g C : ℝ) :
    rabiHamiltonian hbar ω_a ω_c g C = (rabiCoreH hbar ω_a ω_c g C).closure := by rfl

/-- Diagonal quantum Rabi Hamiltonian `H_Rabi(g) := H(ω, ω, g, 0)` from lines 215–218. -/
def rabiModelH (hbar ω g C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  rabiHamiltonian hbar ω ω g C

theorem rabiModelH_def (hbar ω g C : ℝ) :
    rabiModelH hbar ω g C = rabiHamiltonian hbar ω ω g C := by rfl

theorem rabiCoreH_le_rabiHamiltonian (hbar ω_a ω_c g C : ℝ) :
    rabiCoreH hbar ω_a ω_c g C ≤ rabiHamiltonian hbar ω_a ω_c g C := by
  rw [rabiHamiltonian_def]
  exact LinearPMap.le_closure _

theorem rabiCoreH_sub_zeroC_apply_toLp (hbar ω_a ω_c g C : ℝ) (f k : 𝓢(ℝ, ℂ)) :
    rabiCoreH hbar ω_a ω_c g C
        ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume),
          toLp_mem_rabiCoreH_domain hbar ω_a ω_c g C f k⟩ -
      rabiCoreH hbar ω_a ω_c g 0
        ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume),
          toLp_mem_rabiCoreH_domain hbar ω_a ω_c g 0 f k⟩ =
      ((hbar * C * g ^ 2 : ℝ) : ℂ) •
        WithLp.toLp 2 ((bosonFieldSqSchwartz f).toLp 2 volume,
          (bosonFieldSqSchwartz k).toLp 2 volume) := by
  have h1 : (rabiSchwartzLin hbar ω_a ω_c g C (f, k)).1 -
      (rabiSchwartzLin hbar ω_a ω_c g 0 (f, k)).1 =
      ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz f := by
    ext x; simp [rabiSchwartzLin]
  have h2 : (rabiSchwartzLin hbar ω_a ω_c g C (f, k)).2 -
      (rabiSchwartzLin hbar ω_a ω_c g 0 (f, k)).2 =
      ((hbar * C * g ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz k := by
    ext x; simp [rabiSchwartzLin]
  rw [rabiCoreH_apply_toLp, rabiCoreH_apply_toLp]
  refine rabi_ext ?_ ?_
  · change (rabiSchwartzLin hbar ω_a ω_c g C (f, k)).1.toLp 2 volume -
        (rabiSchwartzLin hbar ω_a ω_c g 0 (f, k)).1.toLp 2 volume =
      ((hbar * C * g ^ 2 : ℝ) : ℂ) • (bosonFieldSqSchwartz f).toLp 2 volume
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← map_sub, h1, map_smul]
  · change (rabiSchwartzLin hbar ω_a ω_c g C (f, k)).2.toLp 2 volume -
        (rabiSchwartzLin hbar ω_a ω_c g 0 (f, k)).2.toLp 2 volume =
      ((hbar * C * g ^ 2 : ℝ) : ℂ) • (bosonFieldSqSchwartz k).toLp 2 volume
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← map_sub, h2, map_smul]

end Papers.arxiv_2209_04546

end
