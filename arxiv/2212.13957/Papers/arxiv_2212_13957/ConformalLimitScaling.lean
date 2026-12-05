module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13957.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Ultraviolet Conformal Field Theory Scaling Limit

Formalization of the ultraviolet conformal field theory (CFT) scaling limit in Appendix A of
`arXiv:2212.13957v1` (Eqs. `(A.1)`–`(A.5)`): the left- and right-moving scaling coordinates
`cftCoord`, `cftInvCoord`, and finite spectral parameter `cftSpectralE`, rescaling of the modified
sinh-Gordon potential and holomorphic/anti-holomorphic Schwarzian potentials, reduction of the
left- and right-moving Schrödinger equations, and the sign discrepancy witness
`erratum_eqA5_rightScaling_counterexample`.

## Main declarations

* `Papers.arxiv_2212_13957.cftCoord`, `cftInvCoord`, `cftSpectralE`: UV scaling variables.
* `Papers.arxiv_2212_13957.cft_mShGPotential_scaling`, `cft_schwarzianPot_scaling`,
  `cft_schwarzianPotBar_scaling`: potential and Schwarzian rescaling identities.
* `Papers.arxiv_2212_13957.cft_left_schrodinger_reduction`,
  `cft_right_schrodinger_reduction`: CFT scaling reductions of the mShG Schrödinger equations.
* `Papers.arxiv_2212_13957.erratum_eqA5_rightScaling_counterexample`: counterexample to the
  printed right-moving scaling sign in `(A.5)`.

## Source correspondence

`main.tex` (`arXiv:2212.13957v1`), Appendix A, equations
`\eqref{CFTlimit}`–`\eqref{schro:monst}` and `(A.1)`–`(A.5)`.

## Formalization Notes

In `(A.5)` (`main.tex:820–822`), the right-moving UV scaling limit is printed as
`\bar{z} = y e^{-\vartheta/(1+\alpha)}` with `\vartheta \to -\infty, |\bar{z}| \sim s \to 0^+`,
instead of `\bar{z} = y e^{+\vartheta/(1+\alpha)}` (`cftCoord α (-ϑ)`).
-/

public section

open Complex Filter TauCeti
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### CFT scaling limit (Appendix A.0) -/

section CFTScaling

/-- The left-moving UV scaling coordinate `z(y) = y * exp(-ϑ / (1 + α))`. -/
noncomputable def cftCoord (α ϑ : ℝ) (y : ℂ) : ℂ :=
  y * Complex.exp (-(ϑ : ℂ) / (1 + (α : ℂ)))

/-- The inverse UV scaling coordinate `y(z) = z * exp(ϑ / (1 + α))`. -/
noncomputable def cftInvCoord (α ϑ : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp ((ϑ : ℂ) / (1 + (α : ℂ)))

/-- The finite CFT spectral parameter `E = exp(2 * α * ϑ / (1 + α)) * s ^ (2 * α)`. -/
noncomputable def cftSpectralE (α ϑ s : ℝ) : ℝ :=
  Real.exp (2 * α * ϑ / (1 + α)) * s ^ (2 * α)

lemma cftCoord_def :
    cftCoord = fun (α ϑ : ℝ) (y : ℂ) ↦ y * Complex.exp (-(ϑ : ℂ) / (1 + (α : ℂ))) := by rfl
lemma cftInvCoord_def :
    cftInvCoord = fun (α ϑ : ℝ) (z : ℂ) ↦ z * Complex.exp ((ϑ : ℂ) / (1 + (α : ℂ))) := by rfl
lemma cftSpectralE_def :
    cftSpectralE = fun α ϑ s ↦ Real.exp (2 * α * ϑ / (1 + α)) * s ^ (2 * α) := by rfl

@[simp] lemma cftCoord_apply (α ϑ : ℝ) (y : ℂ) :
    cftCoord α ϑ y = y * Complex.exp (-(ϑ : ℂ) / (1 + (α : ℂ))) := by rfl
@[simp] lemma cftInvCoord_apply (α ϑ : ℝ) (z : ℂ) :
    cftInvCoord α ϑ z = z * Complex.exp ((ϑ : ℂ) / (1 + (α : ℂ))) := by rfl
@[simp] lemma cftSpectralE_apply (α ϑ s : ℝ) :
    cftSpectralE α ϑ s = Real.exp (2 * α * ϑ / (1 + α)) * s ^ (2 * α) := by rfl

lemma cftInvCoord_cftCoord (α ϑ : ℝ) (y : ℂ) : cftInvCoord α ϑ (cftCoord α ϑ y) = y := by
  simp only [cftInvCoord_apply, cftCoord_apply, mul_assoc, ← Complex.exp_add]
  rw [show -(ϑ : ℂ) / (1 + (α : ℂ)) + (ϑ : ℂ) / (1 + (α : ℂ)) = 0 by ring, Complex.exp_zero,
    mul_one]

lemma cftCoord_cftInvCoord (α ϑ : ℝ) (z : ℂ) : cftCoord α ϑ (cftInvCoord α ϑ z) = z := by
  simp only [cftCoord_apply, cftInvCoord_apply, mul_assoc, ← Complex.exp_add]
  rw [show (ϑ : ℂ) / (1 + (α : ℂ)) + -(ϑ : ℂ) / (1 + (α : ℂ)) = 0 by ring, Complex.exp_zero,
    mul_one]

/-- Rescaling of the modified sinh-Gordon potential `p(z, s)` in the UV CFT limit. -/
theorem cft_mShGPotential_scaling {α s : ℝ} (hα : -1 < α) (hs : 0 ≤ s) (ϑ : ℝ) (y : ℂ) :
    Complex.exp (2 * (ϑ : ℂ)) * mShGPotential α s (cftCoord α ϑ y) =
      Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) *
        (y ^ (2 * (α : ℂ)) - (cftSpectralE α ϑ s : ℂ)) := by
  have h1α : (1 + α : ℝ) ≠ 0 := by linarith
  have h1αc : (1 + (α : ℂ)) ≠ 0 := by exact_mod_cast h1α
  have hpos_exp : 0 < Real.exp (-ϑ / (1 + α)) := Real.exp_pos _
  have h2α : (2 * (α : ℂ)) = ((2 * α : ℝ) : ℂ) := by push_cast; rfl
  have hexp_real :
      Complex.exp (-(ϑ : ℂ) / (1 + (α : ℂ))) = ((Real.exp (-ϑ / (1 + α)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hcpow_exp :
      ((Real.exp (-ϑ / (1 + α)) : ℝ) : ℂ) ^ (2 * (α : ℂ)) =
        Complex.exp (-2 * (α : ℂ) * (ϑ : ℂ) / (1 + (α : ℂ))) := by
    rw [h2α, ← Complex.ofReal_cpow hpos_exp.le (2 * α), ← Real.exp_mul, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have h1 : Complex.exp (2 * (ϑ : ℂ)) * (cftCoord α ϑ y) ^ (2 * (α : ℂ)) =
      Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) * y ^ (2 * (α : ℂ)) := by
    rw [cftCoord_apply, mul_comm y _, hexp_real, TauCeti.ofReal_mul_cpow hpos_exp.le,
      hcpow_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2; field_simp [h1αc]; ring
  have h2 : Complex.exp (2 * (ϑ : ℂ)) * (s : ℂ) ^ (2 * (α : ℂ)) =
      Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) * (cftSpectralE α ϑ s : ℂ) := by
    rw [cftSpectralE_apply, Complex.ofReal_mul, Complex.ofReal_exp, h2α,
      ← Complex.ofReal_cpow hs (2 * α), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; field_simp [h1αc]
  rw [mShGPotential_def, mul_sub, h1, h2, mul_sub]

/-- Rescaling of the holomorphic Schwarzian potential `u(z) = (∂_z η)^2 - ∂_z^2 η`
under the UV CFT scaling map `z ↦ y(z)`, bridging `\eqref{potential1}` to `\eqref{schro:monst}`. -/
theorem cft_schwarzianPot_scaling {α : ℝ} (hα : -1 < α) (ϑ : ℝ) {η₀ : ℂ → ℂ} {y : ℂ}
    (hη : ContDiffAt ℝ 2 η₀ y) :
    schwarzianPot (fun z ↦ η₀ (cftInvCoord α ϑ z)) (cftCoord α ϑ y) =
      Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) * schwarzianPot η₀ y := by
  set c : ℂ := Complex.exp ((ϑ : ℂ) / (1 + (α : ℂ)))
  set z₀ : ℂ := cftCoord α ϑ y
  have hinv_diff : Differentiable ℂ (cftInvCoord α ϑ) := fun w ↦ by
    simp only [cftInvCoord_def]; exact differentiableAt_id.mul_const c
  have hinv_deriv : ∀ w : ℂ, deriv (cftInvCoord α ϑ) w = c := fun w ↦ by
    have hd : HasDerivAt (cftInvCoord α ϑ) (1 * c) w := by
      rw [cftInvCoord_def]; exact (hasDerivAt_id' w).mul_const c
    rw [hd.deriv, one_mul]
  have h1α : (1 + (α : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + α : ℝ) ≠ 0)
  have hy_eq : cftInvCoord α ϑ z₀ = y := by
    simp only [z₀, cftInvCoord_apply, cftCoord_apply, mul_assoc, ← Complex.exp_add]
    rw [show -(ϑ : ℂ) / (1 + (α : ℂ)) + (ϑ : ℂ) / (1 + (α : ℂ)) = 0 by field_simp [h1α]; ring,
      Complex.exp_zero, mul_one]
  have hη_nhds : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ η₀ u := by
    filter_upwards [hη.eventually (by norm_num)] with u hu using hu.differentiableAt (by norm_num)
  have hdel1_nhds : ∀ᶠ w in 𝓝 z₀,
      delZ (fun ζ ↦ η₀ (cftInvCoord α ϑ ζ)) w = c * delZ η₀ (cftInvCoord α ϑ w) := by
    have hcont : Tendsto (cftInvCoord α ϑ) (𝓝 z₀) (𝓝 y) := by
      simpa only [hy_eq] using (hinv_diff z₀).continuousAt.tendsto
    filter_upwards [hcont.eventually hη_nhds] with w hw
    rw [delZ_comp_holomorphic hw (hinv_diff w), hinv_deriv w, smul_eq_mul]
  have hdel1_at : delZ (fun ζ ↦ η₀ (cftInvCoord α ϑ ζ)) z₀ = c * delZ η₀ y := by
    rw [EventuallyEq.eq_of_nhds hdel1_nhds, hy_eq]
  have hdη_diff : DifferentiableAt ℝ (fun u ↦ delZ η₀ u) (cftInvCoord α ϑ z₀) :=
    hy_eq.symm ▸ differentiableAt_delZ_of_contDiffAt hη
  have hdel2_at :
      delZ (fun w ↦ delZ (fun ζ ↦ η₀ (cftInvCoord α ϑ ζ)) w) z₀ =
        c ^ 2 * delZ (fun u ↦ delZ η₀ u) y := by
    rw [delZ_congr_nhds hdel1_nhds, delZ_const_mul,
      delZ_comp_holomorphic hdη_diff (hinv_diff z₀), hinv_deriv z₀, hy_eq, smul_eq_mul]
    ring
  have hc_sq : c ^ 2 = Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) := by
    simp only [c, sq, ← Complex.exp_add]; congr 1; ring
  rw [schwarzianPot_def, schwarzianPot_def, hdel1_at, hdel2_at, ← hc_sq]
  ring

/-- Left-moving UV CFT reduction of the `z`-plane Schrödinger operator. -/
theorem cft_left_schrodinger_reduction {α s : ℝ} (hα : -1 < α) (hs : 0 ≤ s) (ϑ : ℝ)
    {ψCFT V : ℂ → ℂ} {y : ℂ} (hψ : ContDiffAt ℂ 2 ψCFT y) :
    let ψ := fun z ↦ ψCFT (cftInvCoord α ϑ z)
    let u := fun z ↦ Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) * V (cftInvCoord α ϑ z)
    let z := cftCoord α ϑ y
    delZ (fun w ↦ delZ ψ w) z - (u z + Complex.exp (2 * (ϑ : ℂ)) * mShGPotential α s z) * ψ z =
      Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) *
        (deriv (deriv ψCFT) y -
          (V y + y ^ (2 * (α : ℂ)) - (cftSpectralE α ϑ s : ℂ)) * ψCFT y) := by
  dsimp only
  set c : ℂ := Complex.exp ((ϑ : ℂ) / (1 + (α : ℂ)))
  have hinv_diff : Differentiable ℂ (cftInvCoord α ϑ) := fun w ↦ by
    simp only [cftInvCoord_def]; exact differentiableAt_id.mul_const c
  have hinv_deriv : ∀ w : ℂ, deriv (cftInvCoord α ϑ) w = c := fun w ↦ by
    have hd : HasDerivAt (cftInvCoord α ϑ) (1 * c) w := by
      rw [cftInvCoord_def]; exact (hasDerivAt_id' w).mul_const c
    rw [hd.deriv, one_mul]
  have hy_eq : cftInvCoord α ϑ (cftCoord α ϑ y) = y := cftInvCoord_cftCoord α ϑ y
  have hψ_nhds : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ ψCFT u := by
    filter_upwards [hψ.eventually (by norm_num)] with u hu using hu.differentiableAt (by norm_num)
  have hdel1_nhds : ∀ᶠ w in 𝓝 (cftCoord α ϑ y),
      delZ (fun ζ ↦ ψCFT (cftInvCoord α ϑ ζ)) w = c * deriv ψCFT (cftInvCoord α ϑ w) := by
    have hcont : Tendsto (cftInvCoord α ϑ) (𝓝 (cftCoord α ϑ y)) (𝓝 y) := by
      simpa only [hy_eq] using (hinv_diff (cftCoord α ϑ y)).continuousAt.tendsto
    filter_upwards [hcont.eventually hψ_nhds] with w hw
    have hd : deriv (ψCFT ∘ cftInvCoord α ϑ) w =
        deriv ψCFT (cftInvCoord α ϑ w) * deriv (cftInvCoord α ϑ) w := deriv_comp w hw (hinv_diff w)
    change delZ (ψCFT ∘ cftInvCoord α ϑ) w = _
    rw [delZ_of_differentiableAt_complex (hw.comp w (hinv_diff w)), hd, hinv_deriv w, mul_comm]
  have hψ'_diff : DifferentiableAt ℂ (deriv ψCFT) y := by
    have h1 : ContDiffAt ℂ 1 (deriv ψCFT) y := by
      change ContDiffAt ℂ 1 (fun u ↦ fderiv ℂ ψCFT u 1) y
      exact (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.differentiableAt (by norm_num)
  have hψ'_at : DifferentiableAt ℂ (deriv ψCFT) (cftInvCoord α ϑ (cftCoord α ϑ y)) :=
    hy_eq.symm ▸ hψ'_diff
  have hdel2_diff : DifferentiableAt ℂ
      (fun w ↦ c * deriv ψCFT (cftInvCoord α ϑ w)) (cftCoord α ϑ y) :=
    (hψ'_at.comp (cftCoord α ϑ y) (hinv_diff _)).const_mul c
  have hdc : deriv (fun w ↦ c * deriv ψCFT (cftInvCoord α ϑ w)) (cftCoord α ϑ y) =
      c * deriv (fun w ↦ deriv ψCFT (cftInvCoord α ϑ w)) (cftCoord α ϑ y) :=
    deriv_const_mul c (hψ'_at.comp (cftCoord α ϑ y) (hinv_diff _))
  have hdel2 : delZ (fun w ↦ delZ (fun ζ ↦ ψCFT (cftInvCoord α ϑ ζ)) w) (cftCoord α ϑ y) =
      c ^ 2 * deriv (deriv ψCFT) y := by
    have hd2 : deriv (deriv ψCFT ∘ cftInvCoord α ϑ) (cftCoord α ϑ y) =
        deriv (deriv ψCFT) (cftInvCoord α ϑ (cftCoord α ϑ y)) *
          deriv (cftInvCoord α ϑ) (cftCoord α ϑ y) :=
      deriv_comp (cftCoord α ϑ y) hψ'_at (hinv_diff _)
    rw [delZ_congr_nhds hdel1_nhds, delZ_of_differentiableAt_complex hdel2_diff, hdc]
    change c * deriv (deriv ψCFT ∘ cftInvCoord α ϑ) (cftCoord α ϑ y) = _
    rw [hd2, hinv_deriv, hy_eq]; ring
  have hc_sq : c ^ 2 = Complex.exp (2 * (ϑ : ℂ) / (1 + (α : ℂ))) := by
    simp only [c, sq, ← Complex.exp_add]; congr 1; ring
  rw [hdel2, hc_sq, hy_eq, cft_mShGPotential_scaling hα hs ϑ y]; ring

/-- Right-moving UV CFT reduction of the `\bar{z}`-plane Schrödinger operator. -/
theorem cft_right_schrodinger_reduction {α s : ℝ} (hα : -1 < α) (hs : 0 ≤ s) (ϑ : ℝ)
    {ψBarCFT VBar : ℂ → ℂ} {y : ℂ} (hψ : ContDiffAt ℂ 2 ψBarCFT (conj y)) :
    let ψBar := fun z ↦ ψBarCFT (cftInvCoord α (-ϑ) (conj z))
    let uBar := fun z ↦ Complex.exp (-2 * (ϑ : ℂ) / (1 + (α : ℂ))) *
      VBar (cftInvCoord α (-ϑ) (conj z))
    let z := cftCoord α (-ϑ) y
    delZBar (fun w ↦ delZBar ψBar w) z -
        (uBar z + Complex.exp (-2 * (ϑ : ℂ)) * mShGPotential α s (conj z)) * ψBar z =
      Complex.exp (-2 * (ϑ : ℂ) / (1 + (α : ℂ))) *
        (deriv (deriv ψBarCFT) (conj y) -
          (VBar (conj y) + (conj y) ^ (2 * (α : ℂ)) - (cftSpectralE α (-ϑ) s : ℂ)) *
            ψBarCFT (conj y)) := by
  dsimp only
  set c : ℂ := Complex.exp (((-ϑ : ℝ) : ℂ) / (1 + (α : ℂ)))
  let F : ℂ → ℂ := ψBarCFT ∘ cftInvCoord α (-ϑ)
  have hinv_diff : Differentiable ℂ (cftInvCoord α (-ϑ)) := fun w ↦ by
    simp only [cftInvCoord_def]; exact differentiableAt_id.mul_const c
  have hinv_deriv : ∀ w : ℂ, deriv (cftInvCoord α (-ϑ)) w = c := fun w ↦ by
    have hd : HasDerivAt (cftInvCoord α (-ϑ)) (1 * c) w := by
      rw [cftInvCoord_def]; exact (hasDerivAt_id' w).mul_const c
    rw [hd.deriv, one_mul]
  have hψ_nhds : ∀ᶠ u in 𝓝 (conj y), DifferentiableAt ℂ ψBarCFT u := by
    filter_upwards [hψ.eventually (by norm_num)] with u hu using hu.differentiableAt (by norm_num)
  have hconj_coord : conj (cftCoord α (-ϑ) y) = cftCoord α (-ϑ) (conj y) := by
    have hc_real : Complex.exp (-((-ϑ : ℝ) : ℂ) / (1 + (α : ℂ))) =
        ((Real.exp (-(-ϑ) / (1 + α)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [cftCoord_apply, cftCoord_apply, map_mul, hc_real, Complex.conj_ofReal]
  have hconj_z : cftInvCoord α (-ϑ) (conj (cftCoord α (-ϑ) y)) = conj y := by
    rw [hconj_coord, cftInvCoord_cftCoord]
  have hdel1_nhds : ∀ᶠ w in 𝓝 (cftCoord α (-ϑ) y),
      delZBar (fun ζ ↦ F (conj ζ)) w = c * deriv ψBarCFT (cftInvCoord α (-ϑ) (conj w)) := by
    have hcont : Tendsto (fun w : ℂ ↦ cftInvCoord α (-ϑ) (conj w))
        (𝓝 (cftCoord α (-ϑ) y)) (𝓝 (conj y)) := by
      have hc : ContinuousAt (fun w : ℂ ↦ cftInvCoord α (-ϑ) (conj w)) (cftCoord α (-ϑ) y) :=
        ((hinv_diff (conj (cftCoord α (-ϑ) y))).continuousAt).comp
          Complex.continuous_conj.continuousAt
      simpa only [hconj_z] using hc.tendsto
    filter_upwards [hcont.eventually hψ_nhds] with w hw
    have hF_diff : DifferentiableAt ℂ F (conj w) := hw.comp (conj w) (hinv_diff _)
    rw [delZBar_comp_conj_complex hF_diff]
    change deriv (ψBarCFT ∘ cftInvCoord α (-ϑ)) (conj w) = _
    rw [deriv_comp (conj w) hw (hinv_diff _), hinv_deriv _, mul_comm]
  have hψ'_diff : DifferentiableAt ℂ (deriv ψBarCFT) (conj y) := by
    have h1 : ContDiffAt ℂ 1 (deriv ψBarCFT) (conj y) := by
      change ContDiffAt ℂ 1 (fun u ↦ fderiv ℂ ψBarCFT u 1) (conj y)
      exact (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.differentiableAt (by norm_num)
  have hψ'_at :
      DifferentiableAt ℂ (deriv ψBarCFT) (cftInvCoord α (-ϑ) (conj (cftCoord α (-ϑ) y))) :=
    hconj_z.symm ▸ hψ'_diff
  let G : ℂ → ℂ := fun ζ ↦ c * deriv ψBarCFT (cftInvCoord α (-ϑ) ζ)
  have hG_diff : DifferentiableAt ℂ G (conj (cftCoord α (-ϑ) y)) :=
    (hψ'_at.comp _ (hinv_diff _)).const_mul c
  have hdc : deriv (fun ζ ↦ c * deriv ψBarCFT (cftInvCoord α (-ϑ) ζ))
      (conj (cftCoord α (-ϑ) y)) =
      c * deriv (fun ζ ↦ deriv ψBarCFT (cftInvCoord α (-ϑ) ζ)) (conj (cftCoord α (-ϑ) y)) :=
    deriv_const_mul c (hψ'_at.comp _ (hinv_diff _))
  have hdel2 : delZBar (fun w ↦ delZBar (fun ζ ↦ F (conj ζ)) w) (cftCoord α (-ϑ) y) =
      c ^ 2 * deriv (deriv ψBarCFT) (conj y) := by
    have hd2 : deriv (deriv ψBarCFT ∘ cftInvCoord α (-ϑ)) (conj (cftCoord α (-ϑ) y)) =
        deriv (deriv ψBarCFT) (cftInvCoord α (-ϑ) (conj (cftCoord α (-ϑ) y))) *
          deriv (cftInvCoord α (-ϑ)) (conj (cftCoord α (-ϑ) y)) :=
      deriv_comp _ hψ'_at (hinv_diff _)
    rw [delZBar_congr_nhds hdel1_nhds,
      show (fun w ↦ c * deriv ψBarCFT (cftInvCoord α (-ϑ) (conj w))) =
        fun w ↦ G (conj w) from rfl,
      delZBar_comp_conj_complex hG_diff]
    dsimp only [G]; rw [hdc]
    change c * deriv (deriv ψBarCFT ∘ cftInvCoord α (-ϑ)) (conj (cftCoord α (-ϑ) y)) = _
    rw [hd2, hinv_deriv, hconj_z]; ring
  have hc_sq : c ^ 2 = Complex.exp (-2 * (ϑ : ℂ) / (1 + (α : ℂ))) := by
    simp only [c, sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hscale := cft_mShGPotential_scaling hα hs (-ϑ) (conj y)
  rw [show (2 : ℂ) * ((-ϑ : ℝ) : ℂ) = -2 * (ϑ : ℂ) by push_cast; ring] at hscale
  change delZBar (fun w ↦ delZBar (fun ζ ↦ F (conj ζ)) w) (cftCoord α (-ϑ) y) - _ = _
  rw [hdel2, hc_sq, hconj_z, hconj_coord, hscale]; ring

private lemma delZBar_comp_conj {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (conj z)) :
    delZBar (fun w ↦ F (conj w)) z = delZ F (conj z) := by
  have hchain := hF.hasFDerivAt.comp z conjCLE.hasFDerivAt
  rw [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ F (conj w)) z = _ from hchain.fderiv,
    delZ_def, TauCeti.wirtingerDeriv_apply]
  have hI1 : (I • (1 : ℂ)) = I := by simp
  simp only [hI1, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_one, conj_I, map_neg, smul_neg]
  module

/-- Rescaling of the anti-holomorphic Schwarzian potential `\bar{u}(z)` under the right-moving
UV CFT scaling map `z ↦ cftInvCoord α (-ϑ) (conj z)` at `z = cftCoord α (-ϑ) y`. -/
theorem cft_schwarzianPotBar_scaling {α : ℝ} (_hα : -1 < α) (ϑ : ℝ) {η₀ : ℂ → ℂ} {y : ℂ}
    (hη : ContDiffAt ℝ 2 η₀ (conj y)) :
    schwarzianPotBar (fun z ↦ η₀ (cftInvCoord α (-ϑ) (conj z))) (cftCoord α (-ϑ) y) =
      Complex.exp (-2 * (ϑ : ℂ) / (1 + (α : ℂ))) * schwarzianPot η₀ (conj y) := by
  set c : ℂ := Complex.exp (((-ϑ : ℝ) : ℂ) / (1 + (α : ℂ))); set z₀ : ℂ := cftCoord α (-ϑ) y
  let F : ℂ → ℂ := fun ζ ↦ η₀ (cftInvCoord α (-ϑ) ζ)
  have hinv_diff : Differentiable ℂ (cftInvCoord α (-ϑ)) := fun _ ↦ by
    simp only [cftInvCoord_def]; exact differentiableAt_id.mul_const c
  have hinv_deriv : ∀ w : ℂ, deriv (cftInvCoord α (-ϑ)) w = c := fun w ↦ by
    rw [cftInvCoord_def]; exact ((hasDerivAt_id' w).mul_const c).deriv.trans (one_mul c)
  have hconj_coord : conj z₀ = cftCoord α (-ϑ) (conj y) := by
    have hc : Complex.exp (-((-ϑ : ℝ) : ℂ) / (1 + (α : ℂ))) =
        ((Real.exp (-(-ϑ) / (1 + α)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [show z₀ = cftCoord α (-ϑ) y from rfl, cftCoord_apply, cftCoord_apply, map_mul, hc,
      Complex.conj_ofReal]
  have hconj_z : cftInvCoord α (-ϑ) (conj z₀) = conj y := by rw [hconj_coord, cftInvCoord_cftCoord]
  have hη_nhds : ∀ᶠ u in 𝓝 (conj y), DifferentiableAt ℝ η₀ u :=
    (hη.eventually (by norm_num)).mono fun _ hu ↦ hu.differentiableAt (by norm_num)
  have hdel1_nhds : ∀ᶠ w in 𝓝 z₀,
      delZBar (fun ζ ↦ F (conj ζ)) w = c * delZ η₀ (cftInvCoord α (-ϑ) (conj w)) := by
    have hcont : Tendsto (fun w : ℂ ↦ cftInvCoord α (-ϑ) (conj w)) (𝓝 z₀) (𝓝 (conj y)) := by
      simpa only [Function.comp_def, hconj_z] using
        (((hinv_diff (conj z₀)).continuousAt).comp Complex.continuous_conj.continuousAt).tendsto
    filter_upwards [hcont.eventually hη_nhds] with w hw
    rw [delZBar_comp_conj (F := F) (hw.comp (conj w) ((hinv_diff _).restrictScalars ℝ)),
      delZ_comp_holomorphic hw (hinv_diff _), hinv_deriv _, smul_eq_mul]
  have hdel1_at : delZBar (fun ζ ↦ F (conj ζ)) z₀ = c * delZ η₀ (conj y) := by
    rw [EventuallyEq.eq_of_nhds hdel1_nhds, hconj_z]
  have hdη : DifferentiableAt ℝ (fun u ↦ delZ η₀ u) (cftInvCoord α (-ϑ) (conj z₀)) :=
    hconj_z.symm ▸ differentiableAt_delZ_of_contDiffAt hη
  let G : ℂ → ℂ := fun ζ ↦ c * delZ η₀ (cftInvCoord α (-ϑ) ζ)
  have hdel2_at : delZBar (fun w ↦ delZBar (fun ζ ↦ F (conj ζ)) w) z₀ =
      c ^ 2 * delZ (fun u ↦ delZ η₀ u) (conj y) := by
    rw [delZBar_congr_nhds hdel1_nhds, show (fun w ↦ c * delZ η₀ (cftInvCoord α (-ϑ) (conj w))) =
        fun w ↦ G (conj w) from rfl,
      delZBar_comp_conj (F := G)
        ((hdη.comp (conj z₀) ((hinv_diff _).restrictScalars ℝ)).const_mul c)]
    dsimp only [G]
    rw [delZ_const_mul, delZ_comp_holomorphic hdη (hinv_diff _), hinv_deriv _, hconj_z, smul_eq_mul]
    ring
  have hc_sq : c ^ 2 = Complex.exp (-2 * (ϑ : ℂ) / (1 + (α : ℂ))) := by
    simp only [c, sq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [schwarzianPotBar_def, schwarzianPot_def, hdel1_at, hdel2_at, ← hc_sq]; ring

/-- Counterexample witnessing the sign typo in `(A.5)` (`main.tex:820–822`): with the printed
right-moving scaling `z_printed(ϑ) = y * exp(-ϑ/(1+α))` (`cftCoord 2 ϑ 1`), `‖z_printed(ϑ)‖ → +∞`
as `ϑ → -∞` rather than `0`, and at `ϑ = -1`, `α = 2`, `s = 1`, `y = 1` it violates the
right-moving potential scaling identity. -/
theorem erratum_eqA5_rightScaling_counterexample :
    Tendsto (fun ϑ : ℝ ↦ ‖cftCoord 2 ϑ (1 : ℂ)‖) atBot atTop ∧
      Complex.exp (-2 * ((-1 : ℝ) : ℂ)) * mShGPotential 2 1 (conj (cftCoord 2 (-1) 1)) ≠
        Complex.exp (-2 * ((-1 : ℝ) : ℂ) / (1 + (2 : ℂ))) *
          ((conj (1 : ℂ)) ^ (2 * (2 : ℂ)) - (cftSpectralE 2 (-(-1)) 1 : ℂ)) := by
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hnorm : (fun ϑ : ℝ ↦ ‖cftCoord 2 ϑ (1 : ℂ)‖) = fun ϑ : ℝ ↦ Real.exp (-ϑ * (1 / 3)) := by
      ext ϑ; rw [cftCoord_apply, one_mul, show -(ϑ : ℂ) / (1 + ((2 : ℝ) : ℂ)) =
        ((-ϑ * (1 / 3) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm]
    exact Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.atTop_mul_const (by norm_num))
  · have hre := congrArg Complex.re heq
    have hcoord : conj (cftCoord 2 (-1) (1 : ℂ)) = ((Real.exp (1 / 3) : ℝ) : ℂ) := by
      rw [cftCoord_apply, one_mul, show -((-1 : ℝ) : ℂ) / (1 + ((2 : ℝ) : ℂ)) =
        ((1 / 3 : ℝ) : ℂ) by push_cast; norm_num, ← Complex.ofReal_exp, Complex.conj_ofReal]
    have hexp1 : Complex.exp (-2 * ((-1 : ℝ) : ℂ)) = ((Real.exp 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; norm_num
    have hexp2 : Complex.exp (-2 * ((-1 : ℝ) : ℂ) / (1 + (2 : ℂ))) =
        ((Real.exp (2 / 3) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; norm_num
    rw [mShGPotential_def, hcoord, hexp1, hexp2,
      show (2 : ℂ) * ((2 : ℝ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (Real.exp_pos _).le 4, Complex.ofReal_one, Complex.one_cpow,
      cftSpectralE_apply, map_one, Complex.one_cpow, Real.one_rpow, mul_one,
      show 2 * (2 : ℝ) * -(-1 : ℝ) / (1 + 2) = 4 / 3 by norm_num,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
      ← Real.exp_mul, mul_sub, ← Real.exp_add, mul_one, mul_sub, ← Real.exp_add, mul_one,
      show (2 : ℝ) + 1 / 3 * 4 = 10 / 3 by norm_num,
      show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num] at hre
    linarith [Real.exp_lt_exp.mpr (by norm_num : (2 / 3 : ℝ) < 10 / 3)]

end CFTScaling

end Papers.arxiv_2212_13957
