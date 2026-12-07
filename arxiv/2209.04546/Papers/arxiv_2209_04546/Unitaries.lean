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

public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import PaperLib.Analysis.UnboundedOperator.HeisenbergAlgebra
public import Papers.arxiv_2209_04546.SpinAndBoson
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Bosonic Displacement, Hopfield–Bogoliubov, and Spin-Boson Unitary Operators

Formalizes the displacement unitary $D(\alpha) = \exp[\alpha(a^\dagger - a)]$ with strong
continuity and weak-operator-topology (WOT) decay as $|\alpha| \to \infty$, the
Hopfield–Bogoliubov squeezing unitary $U_{A^2}$, and the unitary operator $U(\alpha)$ on
`RabiHilbert`.

## Main declarations

* `Papers.«arxiv-2209.04546».bosonDisplacementSchwartz`, `bosonDisplacementOp`: $D(\alpha)$ on
  `𝓢(ℝ, ℂ)` and `BosonHilbert`, conjugation rules on $a, a^\dagger, a^\dagger a + 1/2$, strong
  continuity `tendsto_bosonDisplacementOp_strong`, and WOT decay
  `tendsto_bosonDisplacementOp_wot_zero`.
* `Papers.«arxiv-2209.04546».hbOmega`, `hbCoupling`, `hbScale`, `hopfieldBogoliubovUnitary`:
  renormalized frequency $\omega(g)$, coupling $\widetilde{g}$, squeezing scale, and $U_{A^2}$.
* `Papers.«arxiv-2209.04546».rabiDisplacementUnitary`: unitary $U(\alpha)$ from eq. `(3)` and
  strong continuity `tendsto_rabiDisplacementUnitary_strong`.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v3`):
  lines 148–181 ($U_{A^2}$, $D(g/\omega_c)$, $U(g/\omega_c)$),
  lines 250–255 ($D(\pm \mathrm{g}/\omega) \to 0$ weakly),
  lines 297–300 ($D(\pm \widetilde{\mathrm{g}}/\omega(\mathrm{g})) \to I$).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2209_04546

private lemma rabi_ext {ψ φ : RabiHilbert} (h1 : ψ.fst = φ.fst) (h2 : ψ.snd = φ.snd) :
    ψ = φ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-! ### 1. Displacement Operator on Schwartz Space -/

/-- Displacement operator `D(α) f (x) = f (x - √2 α)` on `𝓢(ℝ, ℂ)`. -/
def bosonDisplacementSchwartz (α : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compSubConstCLM ℂ (Real.sqrt 2 * α))
    (SchwartzMap.compSubConstCLM ℂ (-(Real.sqrt 2 * α)))
    (fun f ↦ by ext x; simp)
    (fun f ↦ by ext x; simp)

theorem bosonDisplacementSchwartz_def (α : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bosonDisplacementSchwartz α f x = f (x - Real.sqrt 2 * α) := by rfl

@[simp]
theorem bosonDisplacementSchwartz_apply (α : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bosonDisplacementSchwartz α f x = f (x - Real.sqrt 2 * α) := by rfl

@[simp]
theorem bosonDisplacementSchwartz_symm (α : ℝ) :
    (bosonDisplacementSchwartz α).symm = bosonDisplacementSchwartz (-α) := by
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext x
  simp [bosonDisplacementSchwartz_apply, mul_neg]

theorem bosonDisplacementSchwartz_symm_positionSchwartzCLM (α : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (bosonDisplacementSchwartz α).symm
        (MeasureTheory.positionSchwartzCLM (bosonDisplacementSchwartz α f)) =
      MeasureTheory.positionSchwartzCLM f + ((Real.sqrt 2 * α : ℝ) : ℂ) • f := by
  ext x
  simp only [bosonDisplacementSchwartz_symm, bosonDisplacementSchwartz_apply,
    MeasureTheory.positionSchwartzCLM_apply, add_apply, smul_apply, smul_eq_mul]
  push_cast
  ring

theorem bosonDisplacementSchwartz_symm_momentumSchwartzCLM (α : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (bosonDisplacementSchwartz α).symm
        (MeasureTheory.momentumSchwartzCLM (bosonDisplacementSchwartz α f)) =
      MeasureTheory.momentumSchwartzCLM f := by
  ext x
  simp only [bosonDisplacementSchwartz_symm, bosonDisplacementSchwartz_apply,
    MeasureTheory.momentumSchwartzCLM_apply]
  change -Complex.I * deriv (fun y ↦ f (y - Real.sqrt 2 * α)) (x - Real.sqrt 2 * (-α)) =
    -Complex.I * deriv f x
  rw [deriv_comp_sub_const, show (x - Real.sqrt 2 * (-α)) - Real.sqrt 2 * α = x by ring]

theorem bosonDisplacementSchwartz_symm_annihilationSchwartz (α : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (bosonDisplacementSchwartz α).symm
        (annihilationSchwartz (bosonDisplacementSchwartz α f)) =
      annihilationSchwartz f + (α : ℂ) • f := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hcancel : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ hs
  ext x
  simp only [annihilationSchwartz_def, smul_apply, add_apply, map_smul, map_add,
    bosonDisplacementSchwartz_symm_positionSchwartzCLM,
    bosonDisplacementSchwartz_symm_momentumSchwartzCLM, smul_eq_mul]
  push_cast
  linear_combination ((α : ℂ) * f x) * hcancel

theorem bosonDisplacementSchwartz_symm_creationSchwartz (α : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (bosonDisplacementSchwartz α).symm
        (creationSchwartz (bosonDisplacementSchwartz α f)) =
      creationSchwartz f + (α : ℂ) • f := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hcancel : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ hs
  ext x
  simp only [creationSchwartz_def, smul_apply, sub_apply, add_apply, map_smul, map_sub,
    bosonDisplacementSchwartz_symm_positionSchwartzCLM,
    bosonDisplacementSchwartz_symm_momentumSchwartzCLM, smul_eq_mul]
  push_cast
  linear_combination ((α : ℂ) * f x) * hcancel

theorem bosonDisplacementSchwartz_symm_bosonFieldSchwartz (α : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (bosonDisplacementSchwartz α).symm
        (bosonFieldSchwartz (bosonDisplacementSchwartz α f)) =
      bosonFieldSchwartz f + ((2 * α : ℝ) : ℂ) • f := by
  rw [bosonFieldSchwartz_def, add_apply, add_apply, map_add,
    bosonDisplacementSchwartz_symm_annihilationSchwartz,
    bosonDisplacementSchwartz_symm_creationSchwartz]
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem bosonDisplacementSchwartz_symm_bosonNumberHalfSchwartz (α : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (bosonDisplacementSchwartz α).symm
        (bosonNumberHalfSchwartz (bosonDisplacementSchwartz α f)) =
      bosonNumberHalfSchwartz f + (α : ℂ) • bosonFieldSchwartz f + ((α ^ 2 : ℝ) : ℂ) • f := by
  have hconj : ∀ g : 𝓢(ℝ, ℂ),
      (bosonDisplacementSchwartz α).symm (creationSchwartz g) =
        creationSchwartz ((bosonDisplacementSchwartz α).symm g) +
          (α : ℂ) • ((bosonDisplacementSchwartz α).symm g) := fun g ↦ by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      bosonDisplacementSchwartz_symm_creationSchwartz α ((bosonDisplacementSchwartz α).symm g)
  rw [bosonNumberHalfSchwartz_def, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, hconj,
    bosonDisplacementSchwartz_symm_annihilationSchwartz]
  ext x
  simp only [bosonFieldSchwartz_def, add_apply, smul_apply, map_add, map_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul,
    Complex.ofReal_pow, ContinuousLinearMap.id_apply]
  ring

/-! ### 2. Displacement Unitary on `L²(ℝ; ℂ)`, Strong Continuity, and WOT Decay -/

/-- Unitary bosonic displacement operator `D(α) = exp[α (a† - a)]` realized as spatial
translation `(D(α) ψ)(x) = ψ(x - √2 α)` on `BosonHilbert`. -/
def bosonDisplacementOp (α : ℝ) : BosonHilbert ≃ₗᵢ[ℂ] BosonHilbert :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-(Real.sqrt 2 * α)))
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (Real.sqrt 2 * α))
    (Eventually.of_forall fun x ↦ by simp)

theorem bosonDisplacementOp_def (α : ℝ) :
    bosonDisplacementOp α =
      MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
        (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-(Real.sqrt 2 * α)))
        (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (Real.sqrt 2 * α))
        (Eventually.of_forall fun x ↦ by simp) := by rfl

theorem coeFn_bosonDisplacementOp_ae (α : ℝ) (ψ : BosonHilbert) :
    (bosonDisplacementOp α ψ : ℝ → ℂ) =ᵐ[volume] fun x ↦ ψ (x - Real.sqrt 2 * α) := by
  rw [bosonDisplacementOp_def]
  filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-(Real.sqrt 2 * α)))
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (Real.sqrt 2 * α))
    (Eventually.of_forall fun x ↦ by simp) ψ] with x hx
  simpa [sub_eq_add_neg] using hx

@[simp]
theorem bosonDisplacementOp_toLp (α : ℝ) (f : 𝓢(ℝ, ℂ)) :
    bosonDisplacementOp α (f.toLp 2 volume) = (bosonDisplacementSchwartz α f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [coeFn_bosonDisplacementOp_ae α (f.toLp 2 volume),
    f.coeFn_toLp 2 volume,
    (bosonDisplacementSchwartz α f).coeFn_toLp 2 volume,
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
      (-(Real.sqrt 2 * α))).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp 2 volume)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, ← sub_eq_add_neg] at h4
  rw [h1, h3, h4, bosonDisplacementSchwartz_apply]

@[simp]
theorem bosonDisplacementOp_symm (α : ℝ) :
    (bosonDisplacementOp α).symm = bosonDisplacementOp (-α) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  apply Lp.ext
  rw [bosonDisplacementOp_def α]
  filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (-(Real.sqrt 2 * α)))
    (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (Real.sqrt 2 * α))
    (Eventually.of_forall fun x ↦ by simp) ψ,
    coeFn_bosonDisplacementOp_ae (-α) ψ] with x h1 h2
  simp only [Function.comp_apply] at h1
  rw [h1, h2]
  ring_nf

@[simp]
theorem bosonDisplacementOp_zero :
    bosonDisplacementOp 0 = LinearIsometryEquiv.refl ℂ BosonHilbert := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  apply Lp.ext
  filter_upwards [coeFn_bosonDisplacementOp_ae 0 ψ] with x hx
  simpa using hx

theorem bosonDisplacementOp_add (α β : ℝ) (ψ : BosonHilbert) :
    bosonDisplacementOp (α + β) ψ = bosonDisplacementOp α (bosonDisplacementOp β ψ) := by
  apply Lp.ext
  have q1 := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
    (-(Real.sqrt 2 * α))).quasiMeasurePreserving.ae_eq_comp
    (coeFn_bosonDisplacementOp_ae β ψ)
  filter_upwards [coeFn_bosonDisplacementOp_ae (α + β) ψ,
    coeFn_bosonDisplacementOp_ae α (bosonDisplacementOp β ψ), q1] with x h1 h2 h3
  simp only [Function.comp_apply, ← sub_eq_add_neg] at h3
  rw [h1, h2, h3]
  ring_nf

/-- Strong `L²` continuity of the displacement group `α ↦ bosonDisplacementOp α ψ`. -/
theorem tendsto_bosonDisplacementOp_strong (ψ : BosonHilbert) (α₀ : ℝ) :
    Tendsto (fun α : ℝ ↦ bosonDisplacementOp α ψ) (𝓝 α₀) (𝓝 (bosonDisplacementOp α₀ ψ)) := by
  have hcont : Continuous fun h : ℝ ↦
      MeasureTheory.Lp.compMeasurePreserving (· + h)
        (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) h) ψ :=
    MeasureTheory.Lp.continuous_compMeasurePreserving_add_right (by norm_num) ψ
  have heq : (fun α : ℝ ↦ bosonDisplacementOp α ψ) =
      fun α : ℝ ↦ MeasureTheory.Lp.compMeasurePreserving (· + (-(Real.sqrt 2 * α)))
        (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
          (-(Real.sqrt 2 * α))) ψ := by
    funext α
    exact MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_apply ℂ _ _ _ ψ
  rw [heq, congrFun heq α₀]
  exact (hcont.continuousAt.comp ((continuous_const.mul continuous_id).neg.continuousAt)).tendsto

private lemma l1_bound_schwartz (f : 𝓢(ℝ, ℂ)) :
    ∃ C > 0, ∀ x : ℝ, (1 + |x|) ^ 2 * ‖f x‖ ≤ C := by
  let M := max (1 : ℝ) (SchwartzMap.seminorm ℂ 0 0 f + 2 * SchwartzMap.seminorm ℂ 1 0 f +
    SchwartzMap.seminorm ℂ 2 0 f)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
  have h0 := SchwartzMap.norm_le_seminorm ℂ f x
  have h1 : |x| * ‖f x‖ ≤ SchwartzMap.seminorm ℂ 1 0 f := by
    simpa [Real.norm_eq_abs, pow_one] using SchwartzMap.norm_pow_mul_le_seminorm ℂ f 1 x
  have h2 : |x| ^ 2 * ‖f x‖ ≤ SchwartzMap.seminorm ℂ 2 0 f := by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℂ f 2 x
  calc (1 + |x|) ^ 2 * ‖f x‖
      = ‖f x‖ + 2 * (|x| * ‖f x‖) + |x| ^ 2 * ‖f x‖ := by ring
    _ ≤ SchwartzMap.seminorm ℂ 0 0 f + 2 * SchwartzMap.seminorm ℂ 1 0 f +
        SchwartzMap.seminorm ℂ 2 0 f := by gcongr
    _ ≤ M := le_max_right _ _

private lemma l1_decay_schwartz (f : 𝓢(ℝ, ℂ)) :
    ∃ C > 0, ∀ x : ℝ, (1 + |x|) ^ 3 * ‖f x‖ ≤ C := by
  let M := max (1 : ℝ) (SchwartzMap.seminorm ℂ 0 0 f + 3 * SchwartzMap.seminorm ℂ 1 0 f +
    3 * SchwartzMap.seminorm ℂ 2 0 f + SchwartzMap.seminorm ℂ 3 0 f)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
  have h0 := SchwartzMap.norm_le_seminorm ℂ f x
  have h1 : |x| * ‖f x‖ ≤ SchwartzMap.seminorm ℂ 1 0 f := by
    simpa [Real.norm_eq_abs, pow_one] using SchwartzMap.norm_pow_mul_le_seminorm ℂ f 1 x
  have h2 : |x| ^ 2 * ‖f x‖ ≤ SchwartzMap.seminorm ℂ 2 0 f := by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℂ f 2 x
  have h3 : |x| ^ 3 * ‖f x‖ ≤ SchwartzMap.seminorm ℂ 3 0 f := by
    simpa [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℂ f 3 x
  calc (1 + |x|) ^ 3 * ‖f x‖
      = ‖f x‖ + 3 * (|x| * ‖f x‖) + 3 * (|x| ^ 2 * ‖f x‖) + |x| ^ 3 * ‖f x‖ := by ring
    _ ≤ SchwartzMap.seminorm ℂ 0 0 f + 3 * SchwartzMap.seminorm ℂ 1 0 f +
        3 * SchwartzMap.seminorm ℂ 2 0 f + SchwartzMap.seminorm ℂ 3 0 f := by gcongr
    _ ≤ M := le_max_right _ _

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-(2 : ℝ))) (volume : Measure ℝ) := by
  have hint : Integrable (fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ))) (volume : Measure ℝ) := by
    simpa [Module.finrank_self] using
      (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := 2) (by norm_num))
  have hcont : Continuous (fun x : ℝ ↦ (1 + |x|) ^ (-(2 : ℝ))) :=
    (continuous_const.add continuous_abs).rpow_const fun x ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)).ne'
  refine hint.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hx0 : 0 < 1 + |x| := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le,
    Real.rpow_neg (by positivity), Real.rpow_two, Real.rpow_one, Real.norm_eq_abs]
  exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg x, sq_abs x])

private lemma pointwise_disp_bound {f g : 𝓢(ℝ, ℂ)} {Cf Cg α : ℝ}
    (hCf : 0 < Cf) (hCg : 0 < Cg) (hα : 0 ≤ α)
    (hf_bd : ∀ x : ℝ, (1 + |x|) ^ 3 * ‖f x‖ ≤ Cf)
    (hg_bd : ∀ x : ℝ, (1 + |x|) ^ 2 * ‖g x‖ ≤ Cg) (x : ℝ) :
    ‖conj (f x) * g (x - Real.sqrt 2 * α)‖ ≤
      ((Cf * Cg) / (1 + Real.sqrt 2 * α / 2)) * (1 + |x|) ^ (-(2 : ℝ)) := by
  have hc_nn : 0 ≤ Real.sqrt 2 * α := mul_nonneg (Real.sqrt_nonneg 2) hα
  have hden : 0 < 1 + Real.sqrt 2 * α / 2 := by linarith
  have hx0 : 0 < 1 + |x| := by positivity
  have hy0 : 0 < 1 + |x - Real.sqrt 2 * α| := by positivity
  have hf3 : ‖f x‖ ≤ Cf / (1 + |x|) ^ 3 := (le_div_iff₀' (by positivity)).mpr (hf_bd x)
  have hf2 : ‖f x‖ ≤ Cf / (1 + |x|) ^ 2 := by
    have hle : (1 + |x|) ^ 2 * ‖f x‖ ≤ (1 + |x|) ^ 3 * ‖f x‖ := by
      have : (1 + |x|) ^ 2 ≤ (1 + |x|) ^ 3 := by nlinarith [abs_nonneg x]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    exact (le_div_iff₀' (by positivity)).mpr (hle.trans (hf_bd x))
  have hg0 : ‖g (x - Real.sqrt 2 * α)‖ ≤ Cg := by
    have hle : 1 * ‖g (x - Real.sqrt 2 * α)‖ ≤
        (1 + |x - Real.sqrt 2 * α|) ^ 2 * ‖g (x - Real.sqrt 2 * α)‖ := by
      have hsq1 : (1 : ℝ) ≤ (1 + |x - Real.sqrt 2 * α|) ^ 2 := by
        nlinarith [abs_nonneg (x - Real.sqrt 2 * α)]
      exact mul_le_mul_of_nonneg_right hsq1 (norm_nonneg _)
    linarith [hg_bd (x - Real.sqrt 2 * α)]
  have hg1 : ‖g (x - Real.sqrt 2 * α)‖ ≤ Cg / (1 + |x - Real.sqrt 2 * α|) := by
    have hle : (1 + |x - Real.sqrt 2 * α|) * ‖g (x - Real.sqrt 2 * α)‖ ≤
        (1 + |x - Real.sqrt 2 * α|) ^ 2 * ‖g (x - Real.sqrt 2 * α)‖ := by
      have hsq2 : 1 + |x - Real.sqrt 2 * α| ≤ (1 + |x - Real.sqrt 2 * α|) ^ 2 := by
        nlinarith [abs_nonneg (x - Real.sqrt 2 * α)]
      exact mul_le_mul_of_nonneg_right hsq2 (norm_nonneg _)
    exact (le_div_iff₀' hy0).mpr (hle.trans (hg_bd (x - Real.sqrt 2 * α)))
  rw [norm_mul, Complex.norm_conj, Real.rpow_neg hx0.le, Real.rpow_two]
  by_cases hsplit : Real.sqrt 2 * α / 2 ≤ |x|
  · have h1x : 1 + Real.sqrt 2 * α / 2 ≤ 1 + |x| := by linarith
    have hinv : (1 + |x|)⁻¹ ≤ (1 + Real.sqrt 2 * α / 2)⁻¹ :=
      inv_anti₀ hden h1x
    calc ‖f x‖ * ‖g (x - Real.sqrt 2 * α)‖
        ≤ (Cf / (1 + |x|) ^ 3) * Cg := mul_le_mul hf3 hg0 (norm_nonneg _) (by positivity)
      _ = (Cf * Cg) * (1 + |x|)⁻¹ * ((1 + |x|) ^ 2)⁻¹ := by field_simp
      _ ≤ (Cf * Cg) * (1 + Real.sqrt 2 * α / 2)⁻¹ * ((1 + |x|) ^ 2)⁻¹ := by gcongr
      _ = ((Cf * Cg) / (1 + Real.sqrt 2 * α / 2)) * ((1 + |x|) ^ 2)⁻¹ := by ring
  · push Not at hsplit
    have hdist : Real.sqrt 2 * α / 2 ≤ |x - Real.sqrt 2 * α| := by
      have htri := abs_sub_abs_le_abs_sub (Real.sqrt 2 * α) x
      rw [abs_of_nonneg hc_nn, abs_sub_comm] at htri
      linarith
    have hinv : Cg / (1 + |x - Real.sqrt 2 * α|) ≤ Cg / (1 + Real.sqrt 2 * α / 2) :=
      div_le_div_of_nonneg_left hCg.le hden (by linarith)
    calc ‖f x‖ * ‖g (x - Real.sqrt 2 * α)‖
        ≤ (Cf / (1 + |x|) ^ 2) * (Cg / (1 + Real.sqrt 2 * α / 2)) :=
          mul_le_mul hf2 (hg1.trans hinv) (norm_nonneg _) (by positivity)
      _ = ((Cf * Cg) / (1 + Real.sqrt 2 * α / 2)) * ((1 + |x|) ^ 2)⁻¹ := by ring

private lemma tendsto_inner_bosonDisplacementOp_schwartz (f g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun α : ℝ ↦ ⟪f.toLp 2 volume, bosonDisplacementOp α (g.toLp 2 volume)⟫_ℂ)
      atTop (𝓝 0) := by
  obtain ⟨Cf, hCf, hf_bd⟩ := l1_decay_schwartz f
  obtain ⟨Cg, hCg, hg_bd⟩ := l1_bound_schwartz g
  let I0 : ℝ := ∫ x : ℝ, (1 + |x|) ^ (-(2 : ℝ))
  have hlim : Tendsto (fun α : ℝ ↦ (Cf * Cg * I0) / (1 + Real.sqrt 2 * α / 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.tendsto_atTop_add_const_left atTop 1
      ((Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) tendsto_id).atTop_div_const
        (by norm_num : (0 : ℝ) < 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
  have hinner : ⟪f.toLp 2 volume, bosonDisplacementOp α (g.toLp 2 volume)⟫_ℂ =
      ∫ x : ℝ, conj (f x) * g (x - Real.sqrt 2 * α) := by
    rw [bosonDisplacementOp_toLp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp 2 volume,
      (bosonDisplacementSchwartz α g).coeFn_toLp 2 volume] with x hfx hgx
    rw [hfx, hgx, bosonDisplacementSchwartz_apply, RCLike.inner_apply, mul_comm]
  rw [hinner]
  have hint_bd := integrable_inv_one_add_abs_sq.const_mul ((Cf * Cg) / (1 + Real.sqrt 2 * α / 2))
  calc ‖∫ x : ℝ, conj (f x) * g (x - Real.sqrt 2 * α)‖
      ≤ ∫ x : ℝ, ‖conj (f x) * g (x - Real.sqrt 2 * α)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, ((Cf * Cg) / (1 + Real.sqrt 2 * α / 2)) * (1 + |x|) ^ (-(2 : ℝ)) :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_bd
          (.of_forall (pointwise_disp_bound hCf hCg hα hf_bd hg_bd))
    _ = ((Cf * Cg) / (1 + Real.sqrt 2 * α / 2)) * I0 := integral_const_mul _ _
    _ = (Cf * Cg * I0) / (1 + Real.sqrt 2 * α / 2) := by ring

/-- Weak-operator-topology (WOT) decay of the displacement operator: for any
`ψ, φ ∈ BosonHilbert`, `⟪ψ, D(α) φ⟫ → 0` as `α → ∞`. -/
theorem tendsto_bosonDisplacementOp_wot_zero (ψ φ : BosonHilbert) :
    Tendsto (fun α : ℝ ↦ ⟪ψ, bosonDisplacementOp α φ⟫_ℂ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, hu, hf⟩ := Metric.mem_closure_iff.mp
    (dense_schwartzSubmodule.closure_eq ▸ Set.mem_univ ψ) (ε / (3 * (‖φ‖ + 1))) (by positivity)
  rw [SetLike.mem_coe, mem_schwartzSubmodule_iff] at hu
  obtain ⟨f, rfl⟩ := hu
  obtain ⟨v, hv, hg⟩ := Metric.mem_closure_iff.mp
    (dense_schwartzSubmodule.closure_eq ▸ Set.mem_univ φ)
    (ε / (3 * (‖f.toLp 2 volume‖ + 1))) (by positivity)
  rw [SetLike.mem_coe, mem_schwartzSubmodule_iff] at hv
  obtain ⟨g, rfl⟩ := hv
  have hsch := Metric.tendsto_nhds.mp (tendsto_inner_bosonDisplacementOp_schwartz f g)
    (ε / 3) (by positivity)
  filter_upwards [hsch] with α hα
  rw [dist_zero_right] at hα ⊢
  rw [dist_eq_norm] at hf hg
  have hsplit : ⟪ψ, bosonDisplacementOp α φ⟫_ℂ =
      ⟪ψ - f.toLp 2 volume, bosonDisplacementOp α φ⟫_ℂ +
        ⟪f.toLp 2 volume, bosonDisplacementOp α (φ - g.toLp 2 volume)⟫_ℂ +
        ⟪f.toLp 2 volume, bosonDisplacementOp α (g.toLp 2 volume)⟫_ℂ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [hsplit]
  have hb1 : ‖⟪ψ - f.toLp 2 volume, bosonDisplacementOp α φ⟫_ℂ‖ ≤
      ‖ψ - f.toLp 2 volume‖ * ‖φ‖ :=
    (norm_inner_le_norm _ _).trans_eq (by rw [(bosonDisplacementOp α).norm_map])
  have hb2 : ‖⟪f.toLp 2 volume, bosonDisplacementOp α (φ - g.toLp 2 volume)⟫_ℂ‖ ≤
      ‖f.toLp 2 volume‖ * ‖φ - g.toLp 2 volume‖ :=
    (norm_inner_le_norm _ _).trans_eq (by rw [(bosonDisplacementOp α).norm_map])
  have ht1 : ‖ψ - f.toLp 2 volume‖ * ‖φ‖ < ε / 3 := by
    have hle := mul_le_mul_of_nonneg_right hf.le (norm_nonneg φ)
    refine hle.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg φ]
  have ht2 : ‖f.toLp 2 volume‖ * ‖φ - g.toLp 2 volume‖ < ε / 3 := by
    have hle := mul_le_mul_of_nonneg_left hg.le (norm_nonneg (f.toLp 2 volume))
    refine hle.trans_lt ?_
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg (f.toLp 2 volume)]
  calc ‖⟪ψ - f.toLp 2 volume, bosonDisplacementOp α φ⟫_ℂ +
        ⟪f.toLp 2 volume, bosonDisplacementOp α (φ - g.toLp 2 volume)⟫_ℂ +
        ⟪f.toLp 2 volume, bosonDisplacementOp α (g.toLp 2 volume)⟫_ℂ‖
      ≤ ‖⟪ψ - f.toLp 2 volume, bosonDisplacementOp α φ⟫_ℂ‖ +
          ‖⟪f.toLp 2 volume, bosonDisplacementOp α (φ - g.toLp 2 volume)⟫_ℂ‖ +
          ‖⟪f.toLp 2 volume, bosonDisplacementOp α (g.toLp 2 volume)⟫_ℂ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

theorem tendsto_bosonDisplacementOp_neg_wot_zero (ψ φ : BosonHilbert) :
    Tendsto (fun α : ℝ ↦ ⟪ψ, bosonDisplacementOp (-α) φ⟫_ℂ) atTop (𝓝 0) := by
  have heq : (fun α : ℝ ↦ ⟪ψ, bosonDisplacementOp (-α) φ⟫_ℂ) =
      fun α : ℝ ↦ conj ⟪φ, bosonDisplacementOp α ψ⟫_ℂ := by
    funext α
    have hin := (bosonDisplacementOp α).inner_map_map ψ ((bosonDisplacementOp α).symm φ)
    rw [LinearIsometryEquiv.apply_symm_apply, bosonDisplacementOp_symm] at hin
    rw [← hin, inner_conj_symm]
  rw [heq]
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp
    (tendsto_bosonDisplacementOp_wot_zero φ ψ)
  simpa only [Function.comp_def, map_zero] using hconj

/-! ### 3. Composite Spin-Boson Unitary Operators ($U_{A^2}$ and $U(\alpha)$) -/

/-- Lift a bosonic unitary `U : BosonHilbert ≃ₗᵢ[ℂ] BosonHilbert` diagonally to `I ⊗ U` on
`RabiHilbert`. -/
def spinDiagLIE (U : BosonHilbert ≃ₗᵢ[ℂ] BosonHilbert) :
    RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert where
  toFun ψ := WithLp.toLp 2 (U ψ.fst, U ψ.snd)
  invFun ψ := WithLp.toLp 2 (U.symm ψ.fst, U.symm ψ.snd)
  left_inv ψ := rabi_ext
    (by dsimp only; rw [WithLp.toLp_fst]; exact U.symm_apply_apply ψ.fst)
    (by dsimp only; rw [WithLp.toLp_snd]; exact U.symm_apply_apply ψ.snd)
  right_inv ψ := rabi_ext
    (by dsimp only; rw [WithLp.toLp_fst]; exact U.apply_symm_apply ψ.fst)
    (by dsimp only; rw [WithLp.toLp_snd]; exact U.apply_symm_apply ψ.snd)
  map_add' x y := by
    refine rabi_ext ?_ ?_
    · change (WithLp.toLp 2 (U (x + y).fst, U (x + y).snd)).fst =
        (WithLp.toLp 2 (U x.fst, U x.snd) + WithLp.toLp 2 (U y.fst, U y.snd)).fst
      simp only [WithLp.ofLp_add, WithLp.fst, Prod.fst_add]
      exact U.map_add x.fst y.fst
    · change (WithLp.toLp 2 (U (x + y).fst, U (x + y).snd)).snd =
        (WithLp.toLp 2 (U x.fst, U x.snd) + WithLp.toLp 2 (U y.fst, U y.snd)).snd
      simp only [WithLp.ofLp_add, WithLp.snd, Prod.snd_add]
      exact U.map_add x.snd y.snd
  map_smul' c x := by
    refine rabi_ext ?_ ?_
    · change (WithLp.toLp 2 (U (c • x).fst, U (c • x).snd)).fst =
        (c • WithLp.toLp 2 (U x.fst, U x.snd)).fst
      exact U.map_smul c x.fst
    · change (WithLp.toLp 2 (U (c • x).fst, U (c • x).snd)).snd =
        (c • WithLp.toLp 2 (U x.fst, U x.snd)).snd
      exact U.map_smul c x.snd
  norm_map' ψ := by
    change ‖WithLp.toLp 2 (U ψ.fst, U ψ.snd)‖ = ‖ψ‖
    simp only [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, U.norm_map]

@[simp]
theorem spinDiagLIE_apply (U : BosonHilbert ≃ₗᵢ[ℂ] BosonHilbert) (ψ : RabiHilbert) :
    spinDiagLIE U ψ = WithLp.toLp 2 (U ψ.fst, U ψ.snd) := by rfl

@[simp]
theorem spinDiagLIE_symm (U : BosonHilbert ≃ₗᵢ[ℂ] BosonHilbert) :
    (spinDiagLIE U).symm = spinDiagLIE U.symm := by rfl

@[simp]
theorem spinDiagLIE_refl :
    spinDiagLIE (LinearIsometryEquiv.refl ℂ BosonHilbert) =
      LinearIsometryEquiv.refl ℂ RabiHilbert := by
  refine LinearIsometryEquiv.ext fun ψ ↦ rabi_ext ?_ ?_ <;> simp

/-- Renormalized frequency `ω(g) = √(ω_c² + 4 C ω_c g²)` of the Hopfield–Bogoliubov
transformation. -/
def hbOmega (ω_c g C : ℝ) : ℝ :=
  Real.sqrt (ω_c ^ 2 + 4 * C * ω_c * g ^ 2)

/-- Renormalized coupling `g̃ = g √(ω_c / ω(g))` of the Hopfield–Bogoliubov transformation. -/
def hbCoupling (ω_c g C : ℝ) : ℝ :=
  g * Real.sqrt (ω_c / hbOmega ω_c g C)

/-- Squeezing scale parameter `s = √(ω_c / ω(g))` in `(0, 1]` for `0 < ω_c`, `0 ≤ C`. -/
def hbScale (ω_c g C : ℝ) : ℝ :=
  Real.sqrt (ω_c / hbOmega ω_c g C)

theorem hbOmega_def (ω_c g C : ℝ) :
    hbOmega ω_c g C = Real.sqrt (ω_c ^ 2 + 4 * C * ω_c * g ^ 2) := by rfl

theorem hbCoupling_def (ω_c g C : ℝ) :
    hbCoupling ω_c g C = g * Real.sqrt (ω_c / hbOmega ω_c g C) := by rfl

theorem hbScale_def (ω_c g C : ℝ) :
    hbScale ω_c g C = Real.sqrt (ω_c / hbOmega ω_c g C) := by rfl

theorem hbOmega_pos {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C) (g : ℝ) :
    0 < hbOmega ω_c g C := by
  rw [hbOmega_def]
  exact Real.sqrt_pos.mpr (by positivity)

theorem hbOmega_sq {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C) (g : ℝ) :
    hbOmega ω_c g C ^ 2 = ω_c ^ 2 + 4 * C * ω_c * g ^ 2 := by
  rw [hbOmega_def, Real.sq_sqrt (by positivity)]

theorem hbScale_pos {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C) (g : ℝ) :
    0 < hbScale ω_c g C := by
  rw [hbScale_def]
  exact Real.sqrt_pos.mpr (div_pos hω (hbOmega_pos hω hC g))

theorem hbScale_ne_zero {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C) (g : ℝ) :
    hbScale ω_c g C ≠ 0 :=
  (hbScale_pos hω hC g).ne'

theorem hbOmega_zero_C {ω_c : ℝ} (hω : 0 < ω_c) (g : ℝ) :
    hbOmega ω_c g 0 = ω_c := by
  rw [hbOmega_def]
  simp [Real.sqrt_sq hω.le]

theorem hbCoupling_zero_C {ω_c : ℝ} (hω : 0 < ω_c) (g : ℝ) :
    hbCoupling ω_c g 0 = g := by
  rw [hbCoupling_def, hbOmega_zero_C hω, div_self hω.ne', Real.sqrt_one, mul_one]

theorem hbScale_zero_C {ω_c : ℝ} (hω : 0 < ω_c) (g : ℝ) :
    hbScale ω_c g 0 = 1 := by
  rw [hbScale_def, hbOmega_zero_C hω, div_self hω.ne', Real.sqrt_one]

/-- Hopfield–Bogoliubov squeezing unitary `U_{A²}` on `RabiHilbert`: applies the bosonic `L²`
dilation `scaleLIE (hbScale ω_c g C)` on each spin component when `0 < ω_c` and `0 ≤ C`, and
reduces to the identity otherwise (including `C = 0`). -/
def hopfieldBogoliubovUnitary (ω_c g C : ℝ) : RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert :=
  if h : 0 < ω_c ∧ 0 ≤ C then
    spinDiagLIE (MeasureTheory.scaleLIE (hbScale ω_c g C) (hbScale_ne_zero h.1 h.2 g))
  else
    LinearIsometryEquiv.refl ℂ RabiHilbert

theorem hopfieldBogoliubovUnitary_of_pos {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C) (g : ℝ) :
    hopfieldBogoliubovUnitary ω_c g C =
      spinDiagLIE (MeasureTheory.scaleLIE (hbScale ω_c g C) (hbScale_ne_zero hω hC g)) := by
  rw [hopfieldBogoliubovUnitary, dite_eq_left ⟨hω, hC⟩]

@[simp]
theorem hopfieldBogoliubovUnitary_zero_C {ω_c : ℝ} (hω : 0 < ω_c) (g : ℝ) :
    hopfieldBogoliubovUnitary ω_c g 0 = LinearIsometryEquiv.refl ℂ RabiHilbert := by
  rw [hopfieldBogoliubovUnitary_of_pos hω le_rfl g]
  have hid : MeasureTheory.scaleLIE (hbScale ω_c g 0) (hbScale_ne_zero hω le_rfl g) =
      LinearIsometryEquiv.refl ℂ BosonHilbert := by
    refine LinearIsometryEquiv.ext fun ψ ↦ ?_
    have heq := (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).equalizer
      (MeasureTheory.scaleLIE (hbScale ω_c g 0) (hbScale_ne_zero hω le_rfl g)).continuous
      continuous_id (funext fun φ ↦ ?_)
    · exact congrFun heq ψ
    · simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, MeasureTheory.scaleLIE_toLp,
        id_eq]
      congr 1
      ext x
      simp [MeasureTheory.scaleCLE_apply, hbScale_zero_C hω]
  rw [hid, spinDiagLIE_refl]

theorem hopfieldBogoliubovUnitary_mem_schwartzSpinSubmodule {ω_c C : ℝ} (hω : 0 < ω_c)
    (hC : 0 ≤ C) (g : ℝ) {ψ : RabiHilbert} (hψ : ψ ∈ schwartzSpinSubmodule) :
    hopfieldBogoliubovUnitary ω_c g C ψ ∈ schwartzSpinSubmodule ∧
      (hopfieldBogoliubovUnitary ω_c g C).symm ψ ∈ schwartzSpinSubmodule := by
  rw [mem_schwartzSpinSubmodule_iff] at hψ
  obtain ⟨f, k, rfl⟩ := hψ
  rw [hopfieldBogoliubovUnitary_of_pos hω hC g]
  refine ⟨?_, ?_⟩
  · refine mem_schwartzSpinSubmodule_iff.mpr
      ⟨MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g) f,
       MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g) k, ?_⟩
    simp [MeasureTheory.scaleLIE_toLp]
  · refine mem_schwartzSpinSubmodule_iff.mpr
      ⟨(MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g)).symm f,
       (MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g)).symm k, ?_⟩
    simp [MeasureTheory.scaleLIE_symm, MeasureTheory.scaleCLE_symm, MeasureTheory.scaleLIE_toLp]

/-- Bounded linear form of `U(α) := (1 / √2) * { (σ₋ - 1) σ₊ D(α) + (σ₊ + 1) σ₋ D(-α) }` on
`RabiHilbert`. -/
def rabiDisplacementCLM (α : ℝ) : RabiHilbert →L[ℂ] RabiHilbert :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (spinTensorOp ((sigmaMinusMat - 1) * sigmaPlusMat)
        (bosonDisplacementOp α).toContinuousLinearEquiv.toContinuousLinearMap +
      spinTensorOp ((sigmaPlusMat + 1) * sigmaMinusMat)
        (bosonDisplacementOp (-α)).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem rabiDisplacementCLM_apply (α : ℝ) (ψ : RabiHilbert) :
    rabiDisplacementCLM α ψ =
      WithLp.toLp 2
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (bosonDisplacementOp (-α) ψ.fst - bosonDisplacementOp α ψ.snd),
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (bosonDisplacementOp (-α) ψ.fst + bosonDisplacementOp α ψ.snd)) := by
  refine rabi_ext ?_ ?_ <;>
  · simp [rabiDisplacementCLM, Matrix.mul_apply, Fin.sum_univ_two, smul_add,
      sub_eq_add_neg]
    abel

private def rabiDisplacementLinearEquiv (α : ℝ) : RabiHilbert ≃ₗ[ℂ] RabiHilbert where
  toFun ψ := rabiDisplacementCLM α ψ
  invFun ψ := WithLp.toLp 2
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementOp α (ψ.fst + ψ.snd),
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementOp (-α) (ψ.snd - ψ.fst))
  left_inv ψ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    have hinv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, h2]
    have hLR : ∀ u, bosonDisplacementOp (-α) (bosonDisplacementOp α u) = u := fun u ↦ by
      rw [← bosonDisplacementOp_symm]
      exact (bosonDisplacementOp α).symm_apply_apply u
    have hRL : ∀ u, bosonDisplacementOp α (bosonDisplacementOp (-α) u) = u := fun u ↦ by
      rw [← bosonDisplacementOp_symm]
      exact (bosonDisplacementOp α).apply_symm_apply u
    refine rabi_ext ?_ ?_ <;> simp only [rabiDisplacementCLM_apply, WithLp.toLp_fst,
        WithLp.toLp_snd]
    · rw [← smul_add, map_smul, smul_smul, hinv,
        show (bosonDisplacementOp (-α) ψ.fst - bosonDisplacementOp α ψ.snd) +
            (bosonDisplacementOp (-α) ψ.fst + bosonDisplacementOp α ψ.snd) =
          (2 : ℂ) • bosonDisplacementOp (-α) ψ.fst by module,
        map_smul, smul_smul, hRL]
      norm_num
    · rw [← smul_sub, map_smul, smul_smul, hinv,
        show (bosonDisplacementOp (-α) ψ.fst + bosonDisplacementOp α ψ.snd) -
            (bosonDisplacementOp (-α) ψ.fst - bosonDisplacementOp α ψ.snd) =
          (2 : ℂ) • bosonDisplacementOp α ψ.snd by module,
        map_smul, smul_smul, hLR]
      norm_num
  right_inv ψ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    have hinv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, h2]
    have hLR : ∀ u, bosonDisplacementOp (-α) (bosonDisplacementOp α u) = u := fun u ↦ by
      rw [← bosonDisplacementOp_symm]
      exact (bosonDisplacementOp α).symm_apply_apply u
    have hRL : ∀ u, bosonDisplacementOp α (bosonDisplacementOp (-α) u) = u := fun u ↦ by
      rw [← bosonDisplacementOp_symm]
      exact (bosonDisplacementOp α).apply_symm_apply u
    refine rabi_ext ?_ ?_ <;> simp only [rabiDisplacementCLM_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, map_smul, hLR, hRL]
    · rw [← smul_sub, smul_smul, hinv,
        show (ψ.fst + ψ.snd) - (ψ.snd - ψ.fst) = (2 : ℂ) • ψ.fst by module, smul_smul]
      norm_num
    · rw [← smul_add, smul_smul, hinv,
        show (ψ.fst + ψ.snd) + (ψ.snd - ψ.fst) = (2 : ℂ) • ψ.snd by module, smul_smul]
      norm_num
  map_add' x y := (rabiDisplacementCLM α).map_add x y
  map_smul' c x := (rabiDisplacementCLM α).map_smul c x

/-- Unitary operator `U(α) : RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert` from equation `(3)`. -/
def rabiDisplacementUnitary (α : ℝ) : RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert where
  toLinearEquiv := rabiDisplacementLinearEquiv α
  norm_map' ψ := by
    change ‖rabiDisplacementCLM α ψ‖ = ‖ψ‖
    simp only [rabiDisplacementCLM_apply, WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst,
      WithLp.toLp_snd]
    have hsq : ∀ u v : BosonHilbert,
        ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u - v)‖ ^ 2 +
          ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u + v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := fun u v ↦ by
      have hin := parallelogram_law_with_norm ℂ u v
      rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
        (Real.sqrt_nonneg 2), mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
      linarith
    rw [hsq, (bosonDisplacementOp (-α)).norm_map, (bosonDisplacementOp α).norm_map,
      ← WithLp.prod_norm_eq_of_L2]

@[simp]
theorem rabiDisplacementUnitary_apply (α : ℝ) (ψ : RabiHilbert) :
    rabiDisplacementUnitary α ψ =
      WithLp.toLp 2
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (bosonDisplacementOp (-α) ψ.fst - bosonDisplacementOp α ψ.snd),
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (bosonDisplacementOp (-α) ψ.fst + bosonDisplacementOp α ψ.snd)) :=
  rabiDisplacementCLM_apply α ψ

@[simp]
theorem rabiDisplacementUnitary_symm_apply (α : ℝ) (ψ : RabiHilbert) :
    (rabiDisplacementUnitary α).symm ψ =
      WithLp.toLp 2
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementOp α (ψ.fst + ψ.snd),
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementOp (-α) (ψ.snd - ψ.fst)) := by rfl

theorem rabiDisplacementUnitary_mem_schwartzSpinSubmodule (α : ℝ) {ψ : RabiHilbert}
    (hψ : ψ ∈ schwartzSpinSubmodule) :
    rabiDisplacementUnitary α ψ ∈ schwartzSpinSubmodule ∧
      (rabiDisplacementUnitary α).symm ψ ∈ schwartzSpinSubmodule := by
  rw [mem_schwartzSpinSubmodule_iff] at hψ
  obtain ⟨f, k, rfl⟩ := hψ
  have hsub : ∀ (c : ℂ) (a b : 𝓢(ℝ, ℂ)),
      c • (a.toLp 2 volume - b.toLp 2 volume) = (c • (a - b)).toLp 2 volume := fun c a b ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_sub, ← map_smul]
  have hadd : ∀ (c : ℂ) (a b : 𝓢(ℝ, ℂ)),
      c • (a.toLp 2 volume + b.toLp 2 volume) = (c • (a + b)).toLp 2 volume := fun c a b ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_add, ← map_smul]
  refine ⟨?_, ?_⟩
  · refine mem_schwartzSpinSubmodule_iff.mpr
      ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (bosonDisplacementSchwartz (-α) f - bosonDisplacementSchwartz α k),
       ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (bosonDisplacementSchwartz (-α) f + bosonDisplacementSchwartz α k), ?_⟩
    simp only [rabiDisplacementUnitary_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      bosonDisplacementOp_toLp, hsub, hadd]
  · refine mem_schwartzSpinSubmodule_iff.mpr
      ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementSchwartz α (f + k),
       ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementSchwartz (-α) (k - f), ?_⟩
    have hadd0 : ∀ a b : 𝓢(ℝ, ℂ),
        a.toLp 2 volume + b.toLp 2 volume = (a + b).toLp 2 volume := fun a b ↦ by
      simpa using hadd 1 a b
    have hsub0 : ∀ a b : 𝓢(ℝ, ℂ),
        a.toLp 2 volume - b.toLp 2 volume = (a - b).toLp 2 volume := fun a b ↦ by
      simpa using hsub 1 a b
    have hsmul : ∀ (c : ℂ) (a : 𝓢(ℝ, ℂ)),
        c • a.toLp 2 volume = (c • a).toLp 2 volume := fun c a ↦ by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_smul]
    simp only [rabiDisplacementUnitary_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      hadd0, hsub0, bosonDisplacementOp_toLp, hsmul]

/-- Strong `L²` continuity of `α ↦ rabiDisplacementUnitary α ψ` and its adjoint. -/
theorem tendsto_rabiDisplacementUnitary_strong (ψ : RabiHilbert) (α₀ : ℝ) :
    Tendsto (fun α : ℝ ↦ rabiDisplacementUnitary α ψ)
      (𝓝 α₀) (𝓝 (rabiDisplacementUnitary α₀ ψ)) := by
  have h1 := (tendsto_bosonDisplacementOp_strong ψ.fst (-α₀)).comp continuous_neg.continuousAt
  have h2 := tendsto_bosonDisplacementOp_strong ψ.snd α₀
  have htop := ((h1.sub h2).const_smul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
  have hbot := ((h1.add h2).const_smul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
  have htoLp := (WithLp.prodContinuousLinearEquiv 2 ℂ BosonHilbert BosonHilbert).symm.continuous
  have hpair := htoLp.continuousAt.tendsto.comp (htop.prodMk_nhds hbot)
  simpa only [Function.comp_def, WithLp.prodContinuousLinearEquiv_symm_apply,
    rabiDisplacementUnitary_apply] using hpair

theorem tendsto_rabiDisplacementUnitary_symm_strong (ψ : RabiHilbert) (α₀ : ℝ) :
    Tendsto (fun α : ℝ ↦ (rabiDisplacementUnitary α).symm ψ)
      (𝓝 α₀) (𝓝 ((rabiDisplacementUnitary α₀).symm ψ)) := by
  have h1 := tendsto_bosonDisplacementOp_strong (ψ.fst + ψ.snd) α₀
  have h2 := (tendsto_bosonDisplacementOp_strong (ψ.snd - ψ.fst) (-α₀)).comp
    continuous_neg.continuousAt
  have htop := h1.const_smul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
  have hbot := h2.const_smul (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
  have htoLp := (WithLp.prodContinuousLinearEquiv 2 ℂ BosonHilbert BosonHilbert).symm.continuous
  have hpair := htoLp.continuousAt.tendsto.comp (htop.prodMk_nhds hbot)
  simpa only [Function.comp_def, WithLp.prodContinuousLinearEquiv_symm_apply,
    rabiDisplacementUnitary_symm_apply] using hpair

end Papers.arxiv_2209_04546

end
