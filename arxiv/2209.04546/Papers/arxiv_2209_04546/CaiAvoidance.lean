/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Hirokawa, "Can quantum Rabi model
   with A^2-term avoid no-go theorem for spontaneous SUSY breaking?", arXiv:2209.04546 (v3),
   https://arxiv.org/abs/2209.04546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04546.Hamiltonian
public import Papers.arxiv_2209_04546.ResolventLimits

/-!
# Cai et al. Path, Unitary Conjugation, and Avoidance Resolvent Convergence

Formalizes the Cai et al. adiabatic path `H(ω_a(r), ω, r g₀, C) + ħ g̃(r)² / ω̃(r)` (`r ∈ [0, 1]`)
with `ω_a(r) → 0` as `r → 1`, the strong continuity of the Hopfield–Bogoliubov and composite
unitaries `caiUnitary`, the unitary conjugation identity onto the spin-displacement interaction
perturbation of `ħ ω̃(r) (a† a + 1/2)`, and norm-resolvent convergence `(eq:approx3)` at all
nonreal spectral parameters and real parameters below `ħ ω / 2`.

## Main declarations

* `Papers.«arxiv-2209.04546».caiOmegaTilde`, `caiCouplingTilde`, `caiShiftedH`,
  `caiUnitary`, `caiLimitUnitary`, `caiLimitH`: Cai et al. path objects and limiting Hamiltonian.
* `Papers.«arxiv-2209.04546».caiOmegaTilde_one_gt_of_pos`, `caiOmegaTilde_one_strictMono`:
  strict spectral elevation `ω < ω̃(1)` and strict monotonicity in `C ≥ 0`.
* `Papers.«arxiv-2209.04546».tendsto_hopfieldBogoliubovUnitary_strong`,
  `tendsto_caiUnitary_strong`: strong `L²` continuity of the Hopfield–Bogoliubov and Cai unitaries.
* `Papers.«arxiv-2209.04546».unitaryConj_caiUnitary_symm_caiShiftedH`: exact unitary conjugation of
  `caiShiftedH`.
* `Papers.«arxiv-2209.04546».tendsto_norm_resolvent_conj_caiShiftedH`,
  `tendsto_norm_resolvent_conj_caiShiftedH_ofReal`, `tendsto_norm_resolvent_caiShiftedH`,
  `tendsto_norm_resolvent_caiShiftedH_ofReal`: norm-resolvent convergence along `𝓝[Set.Icc 0 1] 1`
  (and general filter variants `*_of_tendsto`) at nonreal `z` and real `lam < ħ ω / 2`.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v3`):
  lines 355–392 (`eq:approx3` and the $A^2$-shifted path).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2209_04546

/-! ### 1. Cai et al. Path Definitions and Basic Properties -/

/-- Renormalized boson frequency `ω̃(r) = √(ω² + 4 C ω r² g₀²)` along the coupling path. -/
def caiOmegaTilde (ω g₀ C r : ℝ) : ℝ :=
  hbOmega ω (r * g₀) C

/-- Renormalized coupling `g̃(r) = r g₀ √(ω / ω̃(r))` along the coupling path. -/
def caiCouplingTilde (ω g₀ C r : ℝ) : ℝ :=
  hbCoupling ω (r * g₀) C

/-- Shifted Rabi Hamiltonian `H(ω_a(r), ω, r g₀, C) + ħ g̃(r)² / ω̃(r)` along the path. -/
def caiShiftedH (hbar : ℝ) (ω_a : ℝ → ℝ) (ω g₀ C r : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  (rabiHamiltonian hbar (ω_a r) ω (r * g₀) C).subScalar
    (-((hbar * (caiCouplingTilde ω g₀ C r) ^ 2 / caiOmegaTilde ω g₀ C r : ℝ) : ℂ))

/-- Composite unitary `U_{A²}(r g₀) ∘ U(g̃(r) / ω̃(r))` diagonalizing the bosonic sector. -/
def caiUnitary (ω g₀ C r : ℝ) : RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert :=
  (rabiDisplacementUnitary (caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r)).trans
    (hopfieldBogoliubovUnitary ω (r * g₀) C)

/-- Endpoint unitary `caiUnitary ω g₀ C 1` at `r = 1`. -/
def caiLimitUnitary (ω g₀ C : ℝ) : RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert :=
  caiUnitary ω g₀ C 1

/-- Limiting Hamiltonian `U_lim (ħ ω̃(1) (a† a + 1/2)) U_lim*` at `r = 1` with `ω_a = 0`. -/
def caiLimitH (hbar ω g₀ C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  LinearPMap.unitaryConj (caiLimitUnitary ω g₀ C)
    (((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp)

theorem caiOmegaTilde_def (ω g₀ C r : ℝ) :
    caiOmegaTilde ω g₀ C r = hbOmega ω (r * g₀) C := by rfl

theorem caiCouplingTilde_def (ω g₀ C r : ℝ) :
    caiCouplingTilde ω g₀ C r = hbCoupling ω (r * g₀) C := by rfl

theorem caiShiftedH_def (hbar : ℝ) (ω_a : ℝ → ℝ) (ω g₀ C r : ℝ) :
    caiShiftedH hbar ω_a ω g₀ C r =
      (rabiHamiltonian hbar (ω_a r) ω (r * g₀) C).subScalar
        (-((hbar * (caiCouplingTilde ω g₀ C r) ^ 2 / caiOmegaTilde ω g₀ C r : ℝ) : ℂ)) := by rfl

theorem caiUnitary_def (ω g₀ C r : ℝ) :
    caiUnitary ω g₀ C r =
      (rabiDisplacementUnitary (caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r)).trans
        (hopfieldBogoliubovUnitary ω (r * g₀) C) := by rfl

theorem caiUnitary_apply (ω g₀ C r : ℝ) (ψ : RabiHilbert) :
    caiUnitary ω g₀ C r ψ =
      hopfieldBogoliubovUnitary ω (r * g₀) C
        (rabiDisplacementUnitary (caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r) ψ) := by rfl

theorem caiUnitary_symm_apply (ω g₀ C r : ℝ) (ψ : RabiHilbert) :
    (caiUnitary ω g₀ C r).symm ψ =
      (rabiDisplacementUnitary (caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r)).symm
        ((hopfieldBogoliubovUnitary ω (r * g₀) C).symm ψ) := by rfl

theorem caiLimitUnitary_def (ω g₀ C : ℝ) :
    caiLimitUnitary ω g₀ C = caiUnitary ω g₀ C 1 := by rfl

theorem caiLimitH_def (hbar ω g₀ C : ℝ) :
    caiLimitH hbar ω g₀ C =
      LinearPMap.unitaryConj (caiLimitUnitary ω g₀ C)
        (((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp) := by rfl

theorem caiOmegaTilde_pos {ω C : ℝ} (hω : 0 < ω) (hC : 0 ≤ C) (g₀ r : ℝ) :
    0 < caiOmegaTilde ω g₀ C r :=
  hbOmega_pos hω hC (r * g₀)

theorem caiOmegaTilde_ge {ω C : ℝ} (hω : 0 ≤ ω) (hC : 0 ≤ C) (g₀ r : ℝ) :
    ω ≤ caiOmegaTilde ω g₀ C r := by
  rw [caiOmegaTilde_def, hbOmega_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hnonneg : 0 ≤ 4 * C * ω * (r * g₀) ^ 2 := by positivity
  linarith

theorem caiOmegaTilde_zero {ω : ℝ} (hω : 0 ≤ ω) (g₀ C : ℝ) :
    caiOmegaTilde ω g₀ C 0 = ω := by
  rw [caiOmegaTilde_def, zero_mul, hbOmega_def]
  simp [Real.sqrt_sq hω]

theorem caiOmegaTilde_continuous (ω g₀ C : ℝ) : Continuous (caiOmegaTilde ω g₀ C) := by
  have hfun : caiOmegaTilde ω g₀ C = fun r ↦ Real.sqrt (ω ^ 2 + 4 * C * ω * (r * g₀) ^ 2) :=
    funext fun r ↦ by rw [caiOmegaTilde_def, hbOmega_def]
  rw [hfun]; fun_prop

theorem caiCouplingTilde_continuous {ω C : ℝ} (hω : 0 < ω) (hC : 0 ≤ C) (g₀ : ℝ) :
    Continuous (caiCouplingTilde ω g₀ C) := by
  have hfun : caiCouplingTilde ω g₀ C =
      fun r ↦ (r * g₀) * Real.sqrt (ω / caiOmegaTilde ω g₀ C r) :=
    funext fun r ↦ by rw [caiCouplingTilde_def, hbCoupling_def, caiOmegaTilde_def]
  rw [hfun]
  exact (continuous_id.mul continuous_const).mul
    (Real.continuous_sqrt.comp (continuous_const.div (caiOmegaTilde_continuous ω g₀ C)
      fun r ↦ (caiOmegaTilde_pos hω hC g₀ r).ne'))

theorem caiOmegaTilde_one_gt_of_pos {ω g₀ C : ℝ} (hω : 0 < ω) (hg₀ : 0 < g₀) (hC : 0 < C) :
    ω < caiOmegaTilde ω g₀ C 1 := by
  rw [caiOmegaTilde_def, one_mul, hbOmega_def]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [mul_pos hC hω, sq_pos_of_pos hg₀])

theorem hbar_mul_caiOmegaTilde_one_gt_of_pos {hbar ω g₀ C : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (hg₀ : 0 < g₀) (hC : 0 < C) :
    hbar * ω < hbar * caiOmegaTilde ω g₀ C 1 :=
  mul_lt_mul_of_pos_left (caiOmegaTilde_one_gt_of_pos hω hg₀ hC) hh

theorem caiOmegaTilde_one_strictMono {ω g₀ : ℝ} (hω : 0 < ω) (hg₀ : g₀ ≠ 0) :
    StrictMonoOn (fun C ↦ caiOmegaTilde ω g₀ C 1) (Set.Ici 0) := by
  intro C₁ hC₁ C₂ _ hlt
  have hC₁_nn : 0 ≤ C₁ := hC₁
  dsimp only
  rw [caiOmegaTilde_def, caiOmegaTilde_def, one_mul, hbOmega_def, hbOmega_def]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hg_sq : 0 < g₀ ^ 2 := sq_pos_of_ne_zero hg₀
  nlinarith [mul_pos hω hg_sq]

theorem isSelfAdjoint_caiShiftedH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    (ω_a : ℝ → ℝ) (g₀ r : ℝ) :
    IsSelfAdjoint (caiShiftedH hbar ω_a ω g₀ C r) := by
  rw [caiShiftedH_def, ← Complex.ofReal_neg]
  exact LinearPMap.isSelfAdjoint_subScalar_ofReal
    (isSelfAdjoint_rabiHamiltonian hh hω hC (ω_a r) (r * g₀)) _

theorem hasLowerBound_caiShiftedH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    (ω_a : ℝ → ℝ) (g₀ r : ℝ) :
    (caiShiftedH hbar ω_a ω g₀ C r).HasLowerBound
      (hbar * caiOmegaTilde ω g₀ C r / 2 - |hbar * ω_a r / 2|) := by
  rw [caiShiftedH_def, ← Complex.ofReal_neg]
  have hlb := hasLowerBound_subScalar_ofReal
    (hasLowerBound_rabiHamiltonian hh hω hC (ω_a r) (r * g₀))
    (c := -(hbar * (caiCouplingTilde ω g₀ C r) ^ 2 / caiOmegaTilde ω g₀ C r))
  rwa [← caiOmegaTilde_def, ← caiCouplingTilde_def, sub_neg_eq_add, sub_add_cancel] at hlb

theorem hasCompactResolvent_caiShiftedH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    (ω_a : ℝ → ℝ) (g₀ r : ℝ) :
    (caiShiftedH hbar ω_a ω g₀ C r).HasCompactResolvent := by
  rw [caiShiftedH_def]
  exact hasCompactResolvent_subScalar
    (hasCompactResolvent_rabiHamiltonian hh hω hC (ω_a r) (r * g₀)) _

theorem isSelfAdjoint_caiLimitH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    (g₀ : ℝ) :
    IsSelfAdjoint (caiLimitH hbar ω g₀ C) := by
  rw [caiLimitH_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj
    (LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
      (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)).ne')

theorem hasLowerBound_caiLimitH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    (g₀ : ℝ) :
    (caiLimitH hbar ω g₀ C).HasLowerBound (hbar * caiOmegaTilde ω g₀ C 1 / 2) := by
  rw [caiLimitH_def, LinearPMap.hasLowerBound_unitaryConj_iff]
  have hlb := hasLowerBound_real_smul hasLowerBound_rabiBosonNumberHalfOp
    (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)).le
  rwa [show hbar * caiOmegaTilde ω g₀ C 1 * (1 / 2) =
      hbar * caiOmegaTilde ω g₀ C 1 / 2 by ring] at hlb

theorem hasCompactResolvent_caiLimitH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    (g₀ : ℝ) :
    (caiLimitH hbar ω g₀ C).HasCompactResolvent := by
  rw [caiLimitH_def]
  exact hasCompactResolvent_unitaryConj _
    (hasCompactResolvent_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
      hasCompactResolvent_rabiBosonNumberHalfOp
      (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)).ne')

/-! ### 2. Strong Continuity of Hopfield–Bogoliubov and Cai Unitaries -/

private lemma continuous_hbScale {ω C : ℝ} (hω : 0 < ω) (hC : 0 ≤ C) :
    Continuous (fun g ↦ hbScale ω g C) := by
  have hωg : Continuous (fun g ↦ hbOmega ω g C) := by
    have hfun : (fun g ↦ hbOmega ω g C) = fun g ↦ Real.sqrt (ω ^ 2 + 4 * C * ω * g ^ 2) := by
      funext g; rw [hbOmega_def]
    rw [hfun]
    fun_prop
  have hfun : (fun g ↦ hbScale ω g C) = fun g ↦ Real.sqrt (ω / hbOmega ω g C) := by
    funext g; rw [hbScale_def]
  rw [hfun]
  exact Real.continuous_sqrt.comp (continuous_const.div hωg fun g ↦ (hbOmega_pos hω hC g).ne')

/-- Strong `L²` continuity of the Hopfield–Bogoliubov squeezing unitary in `g`. -/
theorem tendsto_hopfieldBogoliubovUnitary_strong {ω C : ℝ} (hω : 0 < ω) (hC : 0 ≤ C)
    (g₀ : ℝ) (ψ : RabiHilbert) :
    Tendsto (fun g : ℝ ↦ hopfieldBogoliubovUnitary ω g C ψ)
      (𝓝 g₀) (𝓝 (hopfieldBogoliubovUnitary ω g₀ C ψ)) := by
  have hcomp : ∀ φ : BosonHilbert,
      Tendsto (fun g : ℝ ↦ MeasureTheory.scaleLIE (hbScale ω g C) (hbScale_ne_zero hω hC g) φ)
        (𝓝 g₀)
        (𝓝 (MeasureTheory.scaleLIE (hbScale ω g₀ C) (hbScale_ne_zero hω hC g₀) φ)) := by
    intro φ
    have hlim := (MeasureTheory.tendsto_scaleLIE (hbScale_ne_zero hω hC g₀) φ).comp
      (continuous_hbScale hω hC).continuousAt.tendsto
    refine hlim.congr fun g ↦ ?_
    simp only [Function.comp_apply, dite_eq_left (hbScale_ne_zero hω hC g)]
  have htoLp := (WithLp.prodContinuousLinearEquiv 2 ℂ BosonHilbert BosonHilbert).symm.continuous
  have heq : ∀ g, hopfieldBogoliubovUnitary ω g C ψ =
      (WithLp.prodContinuousLinearEquiv 2 ℂ BosonHilbert BosonHilbert).symm
        (MeasureTheory.scaleLIE (hbScale ω g C) (hbScale_ne_zero hω hC g) ψ.fst,
         MeasureTheory.scaleLIE (hbScale ω g C) (hbScale_ne_zero hω hC g) ψ.snd) := fun g ↦ by
    rw [hopfieldBogoliubovUnitary_of_pos hω hC g, spinDiagLIE_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply]
  simp_rw [heq]
  exact htoLp.continuousAt.tendsto.comp ((hcomp ψ.fst).prodMk_nhds (hcomp ψ.snd))

/-- Strong `L²` continuity of the composite Cai unitary along `r`. -/
theorem tendsto_caiUnitary_strong {ω C : ℝ} (hω : 0 < ω) (hC : 0 ≤ C)
    (g₀ r₀ : ℝ) (ψ : RabiHilbert) :
    Tendsto (fun r : ℝ ↦ caiUnitary ω g₀ C r ψ) (𝓝 r₀) (𝓝 (caiUnitary ω g₀ C r₀ ψ)) := by
  let α : ℝ → ℝ := fun r ↦ caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r
  have hα_cont : Continuous α :=
    (caiCouplingTilde_continuous hω hC g₀).div (caiOmegaTilde_continuous ω g₀ C)
      fun r ↦ (caiOmegaTilde_pos hω hC g₀ r).ne'
  have hD : Tendsto (fun r : ℝ ↦ ‖rabiDisplacementUnitary (α r) ψ -
      rabiDisplacementUnitary (α r₀) ψ‖) (𝓝 r₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((tendsto_rabiDisplacementUnitary_strong ψ (α r₀)).comp hα_cont.continuousAt.tendsto)
  have hHB : Tendsto (fun r : ℝ ↦ ‖hopfieldBogoliubovUnitary ω (r * g₀) C
      (rabiDisplacementUnitary (α r₀) ψ) -
      hopfieldBogoliubovUnitary ω (r₀ * g₀) C (rabiDisplacementUnitary (α r₀) ψ)‖) (𝓝 r₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      ((tendsto_hopfieldBogoliubovUnitary_strong hω hC (r₀ * g₀) _).comp
        (continuous_id.mul continuous_const).continuousAt.tendsto)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (by simpa only [add_zero] using hD.add hHB)
  rw [caiUnitary_apply, caiUnitary_apply]
  let U := hopfieldBogoliubovUnitary ω (r * g₀) C
  calc ‖U (rabiDisplacementUnitary (α r) ψ) -
          hopfieldBogoliubovUnitary ω (r₀ * g₀) C (rabiDisplacementUnitary (α r₀) ψ)‖
      ≤ ‖U (rabiDisplacementUnitary (α r) ψ) - U (rabiDisplacementUnitary (α r₀) ψ)‖ +
          ‖U (rabiDisplacementUnitary (α r₀) ψ) -
            hopfieldBogoliubovUnitary ω (r₀ * g₀) C (rabiDisplacementUnitary (α r₀) ψ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖rabiDisplacementUnitary (α r) ψ - rabiDisplacementUnitary (α r₀) ψ‖ +
          ‖U (rabiDisplacementUnitary (α r₀) ψ) -
            hopfieldBogoliubovUnitary ω (r₀ * g₀) C (rabiDisplacementUnitary (α r₀) ψ)‖ := by
        rw [← U.map_sub, U.norm_map]

/-! ### 3. Unitary Conjugation Identity and Norm-Resolvent Convergence -/

private lemma unitaryConj_trans_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U₁ U₂ : H ≃ₗᵢ[ℂ] H) (T : H →ₗ.[ℂ] H) :
    LinearPMap.unitaryConj (U₁.trans U₂).symm T =
      LinearPMap.unitaryConj U₁.symm (LinearPMap.unitaryConj U₂.symm T) := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext y
    simp only [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply]
  · simp only [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply]
    rfl

private lemma unitaryConj_subScalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (T : H →ₗ.[ℂ] H) (c : ℂ) :
    LinearPMap.unitaryConj U (T.subScalar c) = (LinearPMap.unitaryConj U T).subScalar c := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext y
    simp only [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.subScalar_domain]
  · simp only [LinearPMap.unitaryConj_apply, LinearPMap.subScalar_apply, map_sub, map_smul,
      LinearIsometryEquiv.apply_symm_apply]

/-- Exact unitary conjugation of `caiShiftedH` by `(caiUnitary ω g₀ C r).symm` into the
spin-displacement interaction perturbation of `ħ ω̃(r) (a† a + 1/2)`. -/
theorem unitaryConj_caiUnitary_symm_caiShiftedH {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (ω_a : ℝ → ℝ) (g₀ r : ℝ) :
    LinearPMap.unitaryConj (caiUnitary ω g₀ C r).symm (caiShiftedH hbar ω_a ω g₀ C r) =
      ((utInteractionOp hbar (ω_a r) (caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r) :
          RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * caiOmegaTilde ω g₀ C r : ℝ) : ℂ) • rabiBosonNumberHalfOp) := by
  rw [caiShiftedH_def, caiUnitary_def, unitaryConj_trans_symm, unitaryConj_subScalar,
    rabiHamiltonian_hb_trans hω hC hbar (ω_a r) (r * g₀), ← caiOmegaTilde_def,
    ← caiCouplingTilde_def]
  exact rabiHamiltonian_C_zero_eq_ut hh (caiOmegaTilde_pos hω hC g₀ r) (ω_a r)
    (caiCouplingTilde ω g₀ C r)

private lemma caiShiftedH_eq_unitaryConj {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (ω_a : ℝ → ℝ) (g₀ r : ℝ) :
    caiShiftedH hbar ω_a ω g₀ C r =
      LinearPMap.unitaryConj (caiUnitary ω g₀ C r)
        (((utInteractionOp hbar (ω_a r) (caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r) :
            RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
          (((hbar * caiOmegaTilde ω g₀ C r : ℝ) : ℂ) • rabiBosonNumberHalfOp)) := by
  rw [← unitaryConj_caiUnitary_symm_caiShiftedH hh hω hC ω_a g₀ r,
    LinearPMap.unitaryConj_unitaryConj_symm]

private lemma tendsto_abs_half_hbar_mul {hbar : ℝ} {ω_a : ℝ → ℝ} {l : Filter ℝ}
    (hωa : Tendsto ω_a l (𝓝 0)) :
    Tendsto (fun r ↦ |hbar * ω_a r / 2|) l (𝓝 0) := by
  have hlim : Tendsto (fun r ↦ hbar * ω_a r / 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_div] using (hωa.const_mul hbar).div_const 2
  simpa only [abs_zero] using hlim.abs

/-- General-filter norm-resolvent convergence of the conjugated shifted Hamiltonian at any nonreal
spectral parameter `z`. -/
theorem tendsto_norm_resolvent_conj_caiShiftedH_of_tendsto {l : Filter ℝ} {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hr : Tendsto id l (𝓝 1)) (hωa : Tendsto ω_a l (𝓝 0)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun r : ℝ ↦ (LinearPMap.unitaryConj (caiUnitary ω g₀ C r).symm
        (caiShiftedH hbar ω_a ω g₀ C r)).resolvent z)
      l (𝓝 ((((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp).resolvent z)) := by
  simp_rw [unitaryConj_caiUnitary_symm_caiShiftedH hh hω hC ω_a g₀]
  have hc_lim : Tendsto (fun r ↦ hbar * caiOmegaTilde ω g₀ C r) l
      (𝓝 (hbar * caiOmegaTilde ω g₀ C 1)) :=
    ((caiOmegaTilde_continuous ω g₀ C).continuousAt.tendsto.comp hr).const_mul hbar
  have hV_norm : Tendsto (fun r ↦ utInteractionOp hbar (ω_a r)
      (caiCouplingTilde ω g₀ C r / caiOmegaTilde ω g₀ C r)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ norm_utInteractionOp_le hbar (ω_a r) _) (tendsto_abs_half_hbar_mul hωa)
  exact tendsto_norm_resolvent_vadd_smul isSelfAdjoint_rabiBosonNumberHalfOp
    (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)).ne' hc_lim
    (Eventually.of_forall fun r ↦ isSelfAdjoint_utInteractionOp hbar (ω_a r) _) hV_norm hz

/-- General-filter norm-resolvent convergence of the conjugated shifted Hamiltonian at any real
parameter `lam < ħ ω / 2`. -/
theorem tendsto_norm_resolvent_conj_caiShiftedH_ofReal_of_tendsto {l : Filter ℝ} {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hr : Tendsto id l (𝓝 1)) (hωa : Tendsto ω_a l (𝓝 0)) {lam : ℝ} (hlam : lam < hbar * ω / 2) :
    Tendsto (fun r : ℝ ↦ (LinearPMap.unitaryConj (caiUnitary ω g₀ C r).symm
        (caiShiftedH hbar ω_a ω g₀ C r)).resolvent (lam : ℂ))
      l
      (𝓝 ((((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp).resolvent
        (lam : ℂ))) := by
  let γ : ℝ := (lam + hbar * ω / 2) / 2
  have hlam_lt : lam < γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < hbar * ω / 2 := by dsimp only [γ]; linarith
  let T : ℝ → RabiHilbert →ₗ.[ℂ] RabiHilbert :=
    fun r ↦ LinearPMap.unitaryConj (caiUnitary ω g₀ C r).symm (caiShiftedH hbar ω_a ω g₀ C r)
  let T₀ : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
    ((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp
  have hT_sa : ∀ r, IsSelfAdjoint (T r) := fun r ↦
    LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_caiShiftedH hh hω hC ω_a g₀ r)
  have hT₀_sa : IsSelfAdjoint T₀ :=
    LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
      (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)).ne'
  have hev_bd : ∀ᶠ r in l, |hbar * ω_a r / 2| < hbar * ω / 2 - γ :=
    (tendsto_abs_half_hbar_mul hωa).eventually (gt_mem_nhds (sub_pos.mpr hγ_lt))
  have hT_lb : ∀ᶠ r in l, (T r).HasLowerBound γ := by
    refine hev_bd.mono fun r hr_bd ↦ ?_
    have hlb : (T r).HasLowerBound (hbar * caiOmegaTilde ω g₀ C r / 2 - |hbar * ω_a r / 2|) :=
      (LinearPMap.hasLowerBound_unitaryConj_iff _ _ _).mpr
        (hasLowerBound_caiShiftedH hh hω hC ω_a g₀ r)
    have hω_le : hbar * ω / 2 ≤ hbar * caiOmegaTilde ω g₀ C r / 2 := by
      have hge := caiOmegaTilde_ge hω.le hC g₀ r
      nlinarith
    exact hlb.mono (by linarith)
  have hT₀_lb : T₀.HasLowerBound γ := by
    have hlb := hasLowerBound_real_smul hasLowerBound_rabiBosonNumberHalfOp
      (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)).le
    have hge := caiOmegaTilde_ge hω.le hC g₀ 1
    exact hlb.mono (by nlinarith)
  exact tendsto_norm_resolvent_ofReal_of_hasLowerBound (Eventually.of_forall hT_sa) hT₀_sa
    hT_lb hT₀_lb (Eventually.of_forall fun r ↦ (hT_sa r).I_mem_resolventSet)
    hT₀_sa.I_mem_resolventSet
    (tendsto_norm_resolvent_conj_caiShiftedH_of_tendsto hh hω hC g₀ hr hωa (by simp)) hlam_lt

/-- General-filter norm-resolvent convergence of `caiShiftedH` to `caiLimitH` at any nonreal
spectral parameter `z`. -/
theorem tendsto_norm_resolvent_caiShiftedH_of_tendsto {l : Filter ℝ} {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hr : Tendsto id l (𝓝 1)) (hωa : Tendsto ω_a l (𝓝 0)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun r : ℝ ↦ (caiShiftedH hbar ω_a ω g₀ C r).resolvent z)
      l (𝓝 ((caiLimitH hbar ω g₀ C).resolvent z)) := by
  let T : ℝ → RabiHilbert →ₗ.[ℂ] RabiHilbert :=
    fun r ↦ LinearPMap.unitaryConj (caiUnitary ω g₀ C r).symm (caiShiftedH hbar ω_a ω g₀ C r)
  let T₀ : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
    ((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp
  have hT_sa : ∀ r, IsSelfAdjoint (T r) := fun r ↦
    LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_caiShiftedH hh hω hC ω_a g₀ r)
  have hc₀ : hbar * caiOmegaTilde ω g₀ C 1 ≠ 0 := (mul_pos hh (caiOmegaTilde_pos hω hC g₀ 1)).ne'
  have hT₀_sa : IsSelfAdjoint T₀ :=
    LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp hc₀
  have hT₀_comp : T₀.HasCompactResolvent :=
    hasCompactResolvent_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
      hasCompactResolvent_rabiBosonNumberHalfOp hc₀
  have hU : ∀ ψ : RabiHilbert,
      Tendsto (fun r ↦ caiUnitary ω g₀ C r ψ) l (𝓝 (caiLimitUnitary ω g₀ C ψ)) := fun ψ ↦
    (tendsto_caiUnitary_strong hω hC g₀ 1 ψ).comp hr
  have hlim := tendsto_norm_resolvent_unitaryConj_of_hasCompactResolvent
    (Eventually.of_forall hT_sa) hT₀_sa hT₀_comp
    (Eventually.of_forall fun r ↦ (hT_sa r).I_mem_resolventSet) hT₀_sa.I_mem_resolventSet
    (tendsto_norm_resolvent_conj_caiShiftedH_of_tendsto hh hω hC g₀ hr hωa (by simp)) hU hz
  refine hlim.congr' (Eventually.of_forall fun r ↦ ?_)
  dsimp only [T]
  rw [LinearPMap.unitaryConj_unitaryConj_symm]

/-- General-filter norm-resolvent convergence of `caiShiftedH` to `caiLimitH` at any real
parameter `lam < ħ ω / 2`. -/
theorem tendsto_norm_resolvent_caiShiftedH_ofReal_of_tendsto {l : Filter ℝ} {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hr : Tendsto id l (𝓝 1)) (hωa : Tendsto ω_a l (𝓝 0)) {lam : ℝ} (hlam : lam < hbar * ω / 2) :
    Tendsto (fun r : ℝ ↦ (caiShiftedH hbar ω_a ω g₀ C r).resolvent (lam : ℂ))
      l (𝓝 ((caiLimitH hbar ω g₀ C).resolvent (lam : ℂ))) := by
  let γ : ℝ := (lam + hbar * ω / 2) / 2
  have hlam_lt : lam < γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < hbar * ω / 2 := by dsimp only [γ]; linarith
  have hT_sa : ∀ r, IsSelfAdjoint (caiShiftedH hbar ω_a ω g₀ C r) :=
    isSelfAdjoint_caiShiftedH hh hω hC ω_a g₀
  have hT₀_sa : IsSelfAdjoint (caiLimitH hbar ω g₀ C) :=
    isSelfAdjoint_caiLimitH hh hω hC g₀
  have hev_bd : ∀ᶠ r in l, |hbar * ω_a r / 2| < hbar * ω / 2 - γ :=
    (tendsto_abs_half_hbar_mul hωa).eventually (gt_mem_nhds (sub_pos.mpr hγ_lt))
  have hT_lb : ∀ᶠ r in l, (caiShiftedH hbar ω_a ω g₀ C r).HasLowerBound γ := by
    refine hev_bd.mono fun r hr_bd ↦ ?_
    have hge := caiOmegaTilde_ge hω.le hC g₀ r
    exact (hasLowerBound_caiShiftedH hh hω hC ω_a g₀ r).mono (by nlinarith)
  have hT₀_lb : (caiLimitH hbar ω g₀ C).HasLowerBound γ := by
    have hge := caiOmegaTilde_ge hω.le hC g₀ 1
    exact (hasLowerBound_caiLimitH hh hω hC g₀).mono (by nlinarith)
  exact tendsto_norm_resolvent_ofReal_of_hasLowerBound (Eventually.of_forall hT_sa) hT₀_sa
    hT_lb hT₀_lb (Eventually.of_forall fun r ↦ (hT_sa r).I_mem_resolventSet)
    hT₀_sa.I_mem_resolventSet
    (tendsto_norm_resolvent_caiShiftedH_of_tendsto hh hω hC g₀ hr hωa (by simp)) hlam_lt

/-- Conjugated norm-resolvent convergence along `r → 1` in `[0, 1]` at any nonreal `z`. -/
theorem tendsto_norm_resolvent_conj_caiShiftedH {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hωa_cont : ContinuousWithinAt ω_a (Set.Icc 0 1) 1) (hωa_one : ω_a 1 = 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun r : ℝ ↦ (LinearPMap.unitaryConj (caiUnitary ω g₀ C r).symm
        (caiShiftedH hbar ω_a ω g₀ C r)).resolvent z)
      (𝓝[Set.Icc 0 1] 1)
      (𝓝 ((((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp).resolvent z)) :=
  tendsto_norm_resolvent_conj_caiShiftedH_of_tendsto hh hω hC g₀
    continuousWithinAt_id.tendsto (hωa_one ▸ hωa_cont.tendsto) hz

/-- Conjugated norm-resolvent convergence along `r → 1` in `[0, 1]` at real `lam < ħ ω / 2`. -/
theorem tendsto_norm_resolvent_conj_caiShiftedH_ofReal {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hωa_cont : ContinuousWithinAt ω_a (Set.Icc 0 1) 1) (hωa_one : ω_a 1 = 0)
    {lam : ℝ} (hlam : lam < hbar * ω / 2) :
    Tendsto (fun r : ℝ ↦ (LinearPMap.unitaryConj (caiUnitary ω g₀ C r).symm
        (caiShiftedH hbar ω_a ω g₀ C r)).resolvent (lam : ℂ))
      (𝓝[Set.Icc 0 1] 1)
      (𝓝 ((((hbar * caiOmegaTilde ω g₀ C 1 : ℝ) : ℂ) • rabiBosonNumberHalfOp).resolvent
        (lam : ℂ))) :=
  tendsto_norm_resolvent_conj_caiShiftedH_ofReal_of_tendsto hh hω hC g₀
    continuousWithinAt_id.tendsto (hωa_one ▸ hωa_cont.tendsto) hlam

/-- Norm-resolvent convergence along `r → 1` in `[0, 1]` at any nonreal spectral parameter `z`. -/
theorem tendsto_norm_resolvent_caiShiftedH {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hωa_cont : ContinuousWithinAt ω_a (Set.Icc 0 1) 1) (hωa_one : ω_a 1 = 0)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun r : ℝ ↦ (caiShiftedH hbar ω_a ω g₀ C r).resolvent z)
      (𝓝[Set.Icc 0 1] 1) (𝓝 ((caiLimitH hbar ω g₀ C).resolvent z)) :=
  tendsto_norm_resolvent_caiShiftedH_of_tendsto hh hω hC g₀
    continuousWithinAt_id.tendsto (hωa_one ▸ hωa_cont.tendsto) hz

/-- Norm-resolvent convergence along `r → 1` in `[0, 1]` at any real `lam < ħ ω / 2`. -/
theorem tendsto_norm_resolvent_caiShiftedH_ofReal {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) {ω_a : ℝ → ℝ} (g₀ : ℝ)
    (hωa_cont : ContinuousWithinAt ω_a (Set.Icc 0 1) 1) (hωa_one : ω_a 1 = 0)
    {lam : ℝ} (hlam : lam < hbar * ω / 2) :
    Tendsto (fun r : ℝ ↦ (caiShiftedH hbar ω_a ω g₀ C r).resolvent (lam : ℂ))
      (𝓝[Set.Icc 0 1] 1) (𝓝 ((caiLimitH hbar ω g₀ C).resolvent (lam : ℂ))) :=
  tendsto_norm_resolvent_caiShiftedH_ofReal_of_tendsto hh hω hC g₀
    continuousWithinAt_id.tendsto (hωa_one ▸ hωa_cont.tendsto) hlam

end Papers.arxiv_2209_04546

end
