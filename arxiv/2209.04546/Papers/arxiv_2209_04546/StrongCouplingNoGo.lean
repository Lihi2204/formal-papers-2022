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

public import Papers.arxiv_2209_04546.StrongCoupling
public import Papers.arxiv_2209_04546.SpectralConvergence

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Zero-Point-Shifted Eq. `(eq:approx2)` and Strong-Coupling SUSY No-Go Theorem

Formalizes the zero-point-shifted norm-resolvent convergence and spectral no-go theorem for the
quantum Rabi model with $A^2$-term (`C > 0`, `g → +∞`) from Hirokawa (`arXiv:2209.04546v3`),
proved under standard Lean axioms:

1. **Ground-state doublet `nogoGroundPlus`, `nogoGroundMinus` and rank-2 limiting resolvent
   `nogoLimitResolvent hbar ω z`**:
   exact spectrum `{0, (z₀ + ħ ω / 2)⁻¹, (z₀ - ħ ω / 2)⁻¹}` with simple (`finrank = 1`) nonzero
   eigenvalues (`spectrum_nogoLimitResolvent`).
2. **Zero-point-energy shifted norm-resolvent convergence (`eq:approx2`)**:
   convergence of `U(g̃/ω(g))* U_{A²}* (H_Rabi(g) + ħ C g² (a+a†)² + ħ g̃²/ω(g) - ħ ω(g)/2) ...`
   to `nogoLimitResolvent hbar ω z` at every nonreal `z` and real `z₀ < -(ħ ω / 2)`.
3. **Strong-coupling SUSY no-go theorem (`nogo_ground_splitting_and_higher_escape`)**:
   the two lowest eigenvalues `E₀(g) < E₁(g)` converge to `-(ħ ω / 2)` and `+(ħ ω / 2)` with
   non-zero splitting `E₁(g) - E₀(g) → ħ ω > 0` while all higher spectral levels escape to `+∞`,
   destroying spontaneous $N = 2$ SUSY breaking for `C > 0`.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v3`):
  lines 258–313 and Fig. 1b (`eq:approx2` and the strong-coupling no-go theorem).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace Papers.arxiv_2209_04546

private lemma rabi_ext {ψ φ : RabiHilbert} (h1 : ψ.fst = φ.fst) (h2 : ψ.snd = φ.snd) : ψ = φ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma toLp_inner_left (a b : BosonHilbert) (x : RabiHilbert) :
    ⟪WithLp.toLp 2 (a, b), x⟫_ℂ = ⟪a, x.fst⟫_ℂ + ⟪b, x.snd⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; rfl

private lemma tendsto_atTop_sub_const_right {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) (c : ℝ) : Tendsto (fun i ↦ f i - c) l atTop := by
  simpa only [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right l (-c) hf

private lemma linearPMap_congr_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →ₗ.[ℂ] H) (hAB : A = B) {u : H} (hu : u ∈ A.domain) :
    A ⟨u, hu⟩ = B ⟨u, hAB ▸ hu⟩ := by
  subst hAB; rfl

private lemma re_inner_sub_smul_self_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x u : H) (z : ℂ) {γ : ℝ} (hge : γ * ‖x‖ ^ 2 ≤ Complex.re ⟪x, u⟫_ℂ) :
    (γ - z.re) * ‖x‖ ^ 2 ≤ Complex.re ⟪x, u - z • x⟫_ℂ := by
  have hzx : Complex.re (z * ⟪x, x⟫_ℂ) = z.re * ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, hzx]; nlinarith

private lemma isSelfAdjoint_neg_half_hbar_omega_sigmaX (hbar ω : ℝ) :
    IsSelfAdjoint (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) := by
  rw [← Complex.ofReal_neg]; exact IsSelfAdjoint.smul (Complex.conj_ofReal _) isSelfAdjoint_sigmaXOp

private lemma norm_neg_half_hbar_omega_sigmaX_le {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) :
    ‖-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp‖ ≤ hbar * ω / 2 := by
  rw [← utInteractionOp_zero hbar ω]
  exact (norm_utInteractionOp_le hbar ω 0).trans_eq (abs_of_pos (by positivity))

private lemma unitaryConj_subScalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (T : H →ₗ.[ℂ] H) (c : ℂ) :
    LinearPMap.unitaryConj U (T.subScalar c) = (LinearPMap.unitaryConj U T).subScalar c := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext y; simp only [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.subScalar_domain]
  · simp only [LinearPMap.unitaryConj_apply, LinearPMap.subScalar_apply, map_sub, map_smul,
      LinearIsometryEquiv.apply_symm_apply]

/-! ### 1. Ground-State Doublet and Rank-2 Limiting Resolvent -/

/-- Ground-state doublet vector `(|0⟩ ⊕ |0⟩) / √2` (eigenstate `+1` of `σₓ`) in `RabiHilbert`. -/
def nogoGroundPlus : RabiHilbert :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    WithLp.toLp 2 (TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp ℂ 0)

/-- Ground-state doublet vector `(|0⟩ ⊕ (-|0⟩)) / √2` (eigenstate `-1` of `σₓ`) in `RabiHilbert`. -/
def nogoGroundMinus : RabiHilbert :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    WithLp.toLp 2 (TauCeti.hermiteFunctionLp ℂ 0, -TauCeti.hermiteFunctionLp ℂ 0)

theorem nogoGroundPlus_def : nogoGroundPlus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    WithLp.toLp 2 (TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp ℂ 0) := by rfl

theorem nogoGroundMinus_def : nogoGroundMinus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    WithLp.toLp 2 (TauCeti.hermiteFunctionLp ℂ 0, -TauCeti.hermiteFunctionLp ℂ 0) := by rfl

private lemma inv_sqrt_two_conj_mul :
    conj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem inner_nogoGroundPlus_self : ⟪nogoGroundPlus, nogoGroundPlus⟫_ℂ = 1 := by
  rw [nogoGroundPlus_def, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp, TauCeti.inner_hermiteFunctionLp]
  simp only [↓reduceIte, ← mul_assoc, inv_sqrt_two_conj_mul]; norm_num

theorem inner_nogoGroundMinus_self : ⟪nogoGroundMinus, nogoGroundMinus⟫_ℂ = 1 := by
  rw [nogoGroundMinus_def, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp, inner_neg_left, inner_neg_right, neg_neg, TauCeti.inner_hermiteFunctionLp]
  simp only [↓reduceIte, ← mul_assoc, inv_sqrt_two_conj_mul]; norm_num

theorem inner_nogoGroundPlus_nogoGroundMinus : ⟪nogoGroundPlus, nogoGroundMinus⟫_ℂ = 0 := by
  rw [nogoGroundPlus_def, nogoGroundMinus_def, inner_smul_left, inner_smul_right,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_neg_right,
    TauCeti.inner_hermiteFunctionLp]
  simp

theorem inner_nogoGroundMinus_nogoGroundPlus : ⟪nogoGroundMinus, nogoGroundPlus⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_nogoGroundPlus_nogoGroundMinus, map_zero]

@[simp] theorem norm_nogoGroundPlus : ‖nogoGroundPlus‖ = 1 := by
  nlinarith [norm_nonneg nogoGroundPlus, show ‖nogoGroundPlus‖ ^ 2 = 1 by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_nogoGroundPlus_self, RCLike.one_re]]

@[simp] theorem norm_nogoGroundMinus : ‖nogoGroundMinus‖ = 1 := by
  nlinarith [norm_nonneg nogoGroundMinus, show ‖nogoGroundMinus‖ ^ 2 = 1 by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_nogoGroundMinus_self, RCLike.one_re]]

theorem sigmaXOp_nogoGroundPlus : sigmaXOp nogoGroundPlus = nogoGroundPlus := by
  rw [nogoGroundPlus_def, map_smul, sigmaXOp_apply]; exact rabi_ext rfl rfl

theorem sigmaXOp_nogoGroundMinus : sigmaXOp nogoGroundMinus = -nogoGroundMinus := by
  rw [nogoGroundMinus_def, map_smul, sigmaXOp_apply, ← smul_neg]
  congr 1; exact rabi_ext rfl (neg_neg _).symm

theorem nogoGroundPlus_mem_rabiBosonNumberHalfOp_domain :
    nogoGroundPlus ∈ rabiBosonNumberHalfOp.domain := by
  rw [mem_rabiBosonNumberHalfOp_domain_iff]
  exact ⟨bosonNumberHalfOp.domain.smul_mem _ (hermiteFunctionLp_mem_bosonNumberHalfOp_domain 0),
    bosonNumberHalfOp.domain.smul_mem _ (hermiteFunctionLp_mem_bosonNumberHalfOp_domain 0)⟩

theorem nogoGroundMinus_mem_rabiBosonNumberHalfOp_domain :
    nogoGroundMinus ∈ rabiBosonNumberHalfOp.domain := by
  rw [mem_rabiBosonNumberHalfOp_domain_iff]
  exact ⟨bosonNumberHalfOp.domain.smul_mem _ (hermiteFunctionLp_mem_bosonNumberHalfOp_domain 0),
    bosonNumberHalfOp.domain.smul_mem _
      (bosonNumberHalfOp.domain.neg_mem (hermiteFunctionLp_mem_bosonNumberHalfOp_domain 0))⟩

private lemma bosonNumberHalfOp_hermite0 :
    bosonNumberHalfOp
        ⟨TauCeti.hermiteFunctionLp ℂ 0, hermiteFunctionLp_mem_bosonNumberHalfOp_domain 0⟩ =
      (1 / 2 : ℂ) • TauCeti.hermiteFunctionLp ℂ 0 := by
  simpa only [Nat.cast_zero, zero_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using bosonNumberHalfOp_hermiteFunctionLp 0

private lemma bosonNumberHalfOp_smul_eig {f : BosonHilbert} (hf : f ∈ bosonNumberHalfOp.domain)
    (heig : bosonNumberHalfOp ⟨f, hf⟩ = (1 / 2 : ℂ) • f) (c : ℂ)
    (h : c • f ∈ bosonNumberHalfOp.domain) :
    bosonNumberHalfOp ⟨c • f, h⟩ = (1 / 2 : ℂ) • (c • f) := by
  have hsm : (⟨c • f, h⟩ : bosonNumberHalfOp.domain) = c • ⟨f, hf⟩ := rfl
  rw [hsm, bosonNumberHalfOp.map_smul, heig, smul_comm (1 / 2 : ℂ) c f]

@[simp] theorem rabiBosonNumberHalfOp_nogoGroundPlus :
    rabiBosonNumberHalfOp ⟨nogoGroundPlus, nogoGroundPlus_mem_rabiBosonNumberHalfOp_domain⟩ =
      (1 / 2 : ℂ) • nogoGroundPlus := by
  have h0 := hermiteFunctionLp_mem_bosonNumberHalfOp_domain 0
  refine rabi_ext ?_ ?_
  · rw [rabiBosonNumberHalfOp_apply_fst]
    exact bosonNumberHalfOp_smul_eig h0 bosonNumberHalfOp_hermite0 _ _
  · rw [rabiBosonNumberHalfOp_apply_snd]
    exact bosonNumberHalfOp_smul_eig h0 bosonNumberHalfOp_hermite0 _ _

@[simp] theorem rabiBosonNumberHalfOp_nogoGroundMinus :
    rabiBosonNumberHalfOp ⟨nogoGroundMinus, nogoGroundMinus_mem_rabiBosonNumberHalfOp_domain⟩ =
      (1 / 2 : ℂ) • nogoGroundMinus := by
  have h0 := hermiteFunctionLp_mem_bosonNumberHalfOp_domain 0
  have hneg := bosonNumberHalfOp.domain.neg_mem h0
  have hneg_eig : bosonNumberHalfOp ⟨-TauCeti.hermiteFunctionLp ℂ 0, hneg⟩ =
      (1 / 2 : ℂ) • (-TauCeti.hermiteFunctionLp ℂ 0) :=
    (bosonNumberHalfOp.map_neg ⟨TauCeti.hermiteFunctionLp ℂ 0, h0⟩).trans
      (by rw [bosonNumberHalfOp_hermite0, smul_neg])
  refine rabi_ext ?_ ?_
  · rw [rabiBosonNumberHalfOp_apply_fst]
    exact bosonNumberHalfOp_smul_eig h0 bosonNumberHalfOp_hermite0 _ _
  · rw [rabiBosonNumberHalfOp_apply_snd]
    exact bosonNumberHalfOp_smul_eig hneg hneg_eig _ _

/-- Limiting rank-2 resolvent operator
`S₀(z) = (z + ħ ω / 2)⁻¹ |+⟩⟨+| + (z - ħ ω / 2)⁻¹ |−⟩⟨−|` for the zero-point-shifted
strong-coupling Rabi Hamiltonian as `g → +∞` (`C > 0`). -/
def nogoLimitResolvent (hbar ω : ℝ) (z : ℂ) : RabiHilbert →L[ℂ] RabiHilbert :=
  (z - (-(hbar * ω / 2 : ℝ) : ℂ))⁻¹ •
      ContinuousLinearMap.smulRight (innerSL ℂ nogoGroundPlus) nogoGroundPlus +
    (z - ((hbar * ω / 2 : ℝ) : ℂ))⁻¹ •
      ContinuousLinearMap.smulRight (innerSL ℂ nogoGroundMinus) nogoGroundMinus

theorem nogoLimitResolvent_def (hbar ω : ℝ) (z : ℂ) : nogoLimitResolvent hbar ω z =
    (z - (-(hbar * ω / 2 : ℝ) : ℂ))⁻¹ •
        ContinuousLinearMap.smulRight (innerSL ℂ nogoGroundPlus) nogoGroundPlus +
      (z - ((hbar * ω / 2 : ℝ) : ℂ))⁻¹ •
        ContinuousLinearMap.smulRight (innerSL ℂ nogoGroundMinus) nogoGroundMinus := by rfl

@[simp] theorem nogoLimitResolvent_apply (hbar ω : ℝ) (z : ℂ) (ψ : RabiHilbert) :
    nogoLimitResolvent hbar ω z ψ =
      (z - (-(hbar * ω / 2 : ℝ) : ℂ))⁻¹ • (⟪nogoGroundPlus, ψ⟫_ℂ • nogoGroundPlus) +
        (z - ((hbar * ω / 2 : ℝ) : ℂ))⁻¹ • (⟪nogoGroundMinus, ψ⟫_ℂ • nogoGroundMinus) := by
  simp only [nogoLimitResolvent_def, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem nogoLimitResolvent_nogoGroundPlus (hbar ω : ℝ) (z : ℂ) :
    nogoLimitResolvent hbar ω z nogoGroundPlus =
      (z - (-(hbar * ω / 2 : ℝ) : ℂ))⁻¹ • nogoGroundPlus := by
  rw [nogoLimitResolvent_apply, inner_nogoGroundPlus_self, inner_nogoGroundMinus_nogoGroundPlus,
    one_smul, zero_smul, smul_zero, add_zero]

theorem nogoLimitResolvent_nogoGroundMinus (hbar ω : ℝ) (z : ℂ) :
    nogoLimitResolvent hbar ω z nogoGroundMinus =
      (z - ((hbar * ω / 2 : ℝ) : ℂ))⁻¹ • nogoGroundMinus := by
  rw [nogoLimitResolvent_apply, inner_nogoGroundPlus_nogoGroundMinus, inner_nogoGroundMinus_self,
    zero_smul, smul_zero, one_smul, zero_add]

/-- For any real parameter `z₀ : ℝ`, `nogoLimitResolvent hbar ω (z₀ : ℂ)` is self-adjoint. -/
theorem isSelfAdjoint_nogoLimitResolvent_ofReal (hbar ω z₀ : ℝ) :
    IsSelfAdjoint (nogoLimitResolvent hbar ω (z₀ : ℂ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪nogoLimitResolvent hbar ω (z₀ : ℂ) x, y⟫_ℂ = ⟪x, nogoLimitResolvent hbar ω (z₀ : ℂ) y⟫_ℂ
  simp only [nogoLimitResolvent_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, ← Complex.ofReal_neg, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
    Complex.conj_ofReal]
  rw [inner_conj_symm x nogoGroundPlus, inner_conj_symm x nogoGroundMinus]; ring

private lemma notMem_spectrum_of_unit_witness {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (S : H →L[ℂ] H) {ν : ℂ} (Tinv : H →L[ℂ] H)
    (h1 : (ν • (1 : H →L[ℂ] H) - S) * Tinv = 1)
    (h2 : Tinv * (ν • (1 : H →L[ℂ] H) - S) = 1) : ν ∉ spectrum ℂ S := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not]
  exact ⟨⟨ν • (1 : H →L[ℂ] H) - S, Tinv, h1, h2⟩, rfl⟩

private lemma mem_spectrum_of_eigenvector {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] H) {ν : ℂ} {v : H} (hv : v ≠ 0) (heig : S v = ν • v) :
    ν ∈ spectrum ℂ S := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rintro ⟨u, hu⟩
  have huv : (u : H →L[ℂ] H) v = 0 := by rw [hu]; simp [heig]
  exact hv (by calc v = ((u.inv * u : H →L[ℂ] H)) v := by simp
    _ = u.inv ((u : H →L[ℂ] H) v) := rfl
    _ = 0 := by rw [huv, map_zero])

private lemma finrank_ker_rankTwo_eig {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) {e₁ e₂ : H} (he₁ : e₁ ≠ 0) (he₂ : ⟪e₂, e₂⟫_ℂ = 1) (h12 : ⟪e₂, e₁⟫_ℂ = 0)
    {μ₁ μ₂ : ℂ} (hμ₁ : μ₁ ≠ 0) (hμ_ne : μ₁ ≠ μ₂)
    (hS : ∀ ψ : H, S ψ = μ₁ • (⟪e₁, ψ⟫_ℂ • e₁) + μ₂ • (⟪e₂, ψ⟫_ℂ • e₂))
    (hSe₁ : S e₁ = μ₁ • e₁) :
    Module.finrank ℂ (LinearMap.ker ((μ₁ • (1 : H →L[ℂ] H) - S).toLinearMap)) = 1 := by
  have hker : LinearMap.ker ((μ₁ • (1 : H →L[ℂ] H) - S).toLinearMap) =
      Submodule.span ℂ {e₁} := by
    ext ψ
    simp only [LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, one_apply_eq_self, Submodule.mem_span_singleton, sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by rw [map_smul, hSe₁, smul_comm]⟩
    have hm := congrArg (inner ℂ e₂) h
    simp only [inner_smul_right, hS, inner_add_right, h12, he₂, mul_zero, mul_one, zero_add] at hm
    have hc2 : ⟪e₂, ψ⟫_ℂ = 0 :=
      (mul_eq_zero.mp (by rw [sub_mul, hm, sub_self] : (μ₁ - μ₂) * ⟪e₂, ψ⟫_ℂ = 0)).resolve_left
        (sub_ne_zero.mpr hμ_ne)
    rw [hS, hc2, zero_smul, smul_zero, add_zero] at h
    exact ⟨⟪e₁, ψ⟫_ℂ, ((smul_right_inj hμ₁).mp h).symm⟩
  rw [hker, finrank_span_singleton he₁]

private lemma rankTwo_notMem_spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (e₁ e₂ : H) (he₁ : ⟪e₁, e₁⟫_ℂ = 1) (he₂ : ⟪e₂, e₂⟫_ℂ = 1)
    (h12 : ⟪e₁, e₂⟫_ℂ = 0) (h21 : ⟪e₂, e₁⟫_ℂ = 0) (μ₁ μ₂ : ℂ)
    (hS : ∀ ψ : H, S ψ = μ₁ • (⟪e₁, ψ⟫_ℂ • e₁) + μ₂ • (⟪e₂, ψ⟫_ℂ • e₂))
    (hSe₁ : S e₁ = μ₁ • e₁) (hSe₂ : S e₂ = μ₂ • e₂)
    {ν : ℂ} (hν0 : ν ≠ 0) (hν1 : ν ≠ μ₁) (hν2 : ν ≠ μ₂) :
    ν ∉ spectrum ℂ S := by
  let Tinv : H →L[ℂ] H := ν⁻¹ • (1 : H →L[ℂ] H) +
    ((ν - μ₁)⁻¹ - ν⁻¹) • ContinuousLinearMap.smulRight (innerSL ℂ e₁) e₁ +
    ((ν - μ₂)⁻¹ - ν⁻¹) • ContinuousLinearMap.smulRight (innerSL ℂ e₂) e₂
  have hcA : ∀ μ ≠ ν, ν * ((ν - μ)⁻¹ - ν⁻¹) - ν⁻¹ * μ - μ * ((ν - μ)⁻¹ - ν⁻¹) = 0 :=
    fun μ hμ ↦ by field_simp [hν0, sub_ne_zero.mpr hμ.symm]; ring
  have hcB : ∀ μ ≠ ν, -ν⁻¹ * μ + ((ν - μ)⁻¹ - ν⁻¹) * (ν - μ) = 0 :=
    fun μ hμ ↦ by field_simp [hν0, sub_ne_zero.mpr hμ.symm]; ring
  refine notMem_spectrum_of_unit_witness S Tinv (ContinuousLinearMap.ext fun ψ ↦ ?_)
    (ContinuousLinearMap.ext fun ψ ↦ ?_)
  · change ν • Tinv ψ - S (Tinv ψ) = ψ
    rw [show Tinv ψ = ν⁻¹ • ψ + ((ν - μ₁)⁻¹ - ν⁻¹) • (⟪e₁, ψ⟫_ℂ • e₁) +
      ((ν - μ₂)⁻¹ - ν⁻¹) • (⟪e₂, ψ⟫_ℂ • e₂) from rfl]
    simp only [map_add, map_smul, hS ψ, hSe₁, hSe₂]
    have hmod : ν • (ν⁻¹ • ψ + ((ν - μ₁)⁻¹ - ν⁻¹) • (⟪e₁, ψ⟫_ℂ • e₁) +
          ((ν - μ₂)⁻¹ - ν⁻¹) • (⟪e₂, ψ⟫_ℂ • e₂)) -
        (ν⁻¹ • (μ₁ • (⟪e₁, ψ⟫_ℂ • e₁) + μ₂ • (⟪e₂, ψ⟫_ℂ • e₂)) +
          ((ν - μ₁)⁻¹ - ν⁻¹) • (⟪e₁, ψ⟫_ℂ • (μ₁ • e₁)) +
          ((ν - μ₂)⁻¹ - ν⁻¹) • (⟪e₂, ψ⟫_ℂ • (μ₂ • e₂))) =
        (ν * ν⁻¹) • ψ +
          ((ν * ((ν - μ₁)⁻¹ - ν⁻¹) - ν⁻¹ * μ₁ - μ₁ * ((ν - μ₁)⁻¹ - ν⁻¹)) * ⟪e₁, ψ⟫_ℂ) • e₁ +
          ((ν * ((ν - μ₂)⁻¹ - ν⁻¹) - ν⁻¹ * μ₂ - μ₂ * ((ν - μ₂)⁻¹ - ν⁻¹)) * ⟪e₂, ψ⟫_ℂ) • e₂ := by
      module
    rw [hmod, mul_inv_cancel₀ hν0, one_smul, hcA μ₁ hν1.symm, hcA μ₂ hν2.symm]; simp
  · change Tinv (ν • ψ - S ψ) = ψ
    rw [show Tinv (ν • ψ - S ψ) = ν⁻¹ • (ν • ψ - S ψ) +
      ((ν - μ₁)⁻¹ - ν⁻¹) • (⟪e₁, ν • ψ - S ψ⟫_ℂ • e₁) +
      ((ν - μ₂)⁻¹ - ν⁻¹) • (⟪e₂, ν • ψ - S ψ⟫_ℂ • e₂) from rfl]
    simp only [hS ψ, inner_sub_right, inner_smul_right, inner_add_right,
      he₁, he₂, h12, h21, mul_one, mul_zero, add_zero, zero_add]
    have hmod : ν⁻¹ • (ν • ψ - (μ₁ • (⟪e₁, ψ⟫_ℂ • e₁) + μ₂ • (⟪e₂, ψ⟫_ℂ • e₂))) +
          ((ν - μ₁)⁻¹ - ν⁻¹) • ((ν * ⟪e₁, ψ⟫_ℂ - μ₁ * ⟪e₁, ψ⟫_ℂ) • e₁) +
          ((ν - μ₂)⁻¹ - ν⁻¹) • ((ν * ⟪e₂, ψ⟫_ℂ - μ₂ * ⟪e₂, ψ⟫_ℂ) • e₂) =
        (ν⁻¹ * ν) • ψ +
          ((-ν⁻¹ * μ₁ + ((ν - μ₁)⁻¹ - ν⁻¹) * (ν - μ₁)) * ⟪e₁, ψ⟫_ℂ) • e₁ +
          ((-ν⁻¹ * μ₂ + ((ν - μ₂)⁻¹ - ν⁻¹) * (ν - μ₂)) * ⟪e₂, ψ⟫_ℂ) • e₂ := by
      module
    rw [hmod, inv_mul_cancel₀ hν0, one_smul, hcB μ₁ hν1.symm, hcB μ₂ hν2.symm]; simp

/-- Exact spectrum and eigenspace simplicity of `nogoLimitResolvent hbar ω (z₀ : ℂ)` for
`z₀ < -(ħ ω / 2)`:
`spectrum = {0, (z₀ + ħ ω / 2)⁻¹, (z₀ - ħ ω / 2)⁻¹}`, and the two nonzero eigenvalues each have
geometric multiplicity `1`. -/
theorem spectrum_nogoLimitResolvent {hbar ω z₀ : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hz₀ : z₀ < -(hbar * ω / 2)) :
    spectrum ℂ (nogoLimitResolvent hbar ω (z₀ : ℂ)) =
        {0, (((z₀ - (-(hbar * ω / 2)))⁻¹ : ℝ) : ℂ), (((z₀ - (hbar * ω / 2))⁻¹ : ℝ) : ℂ)} ∧
      Module.finrank ℂ (LinearMap.ker (((((z₀ - (-(hbar * ω / 2)))⁻¹ : ℝ) : ℂ) •
        (1 : RabiHilbert →L[ℂ] RabiHilbert) - nogoLimitResolvent hbar ω (z₀ : ℂ)).toLinearMap)) =
        1 ∧
      Module.finrank ℂ (LinearMap.ker (((((z₀ - (hbar * ω / 2))⁻¹ : ℝ) : ℂ) •
        (1 : RabiHilbert →L[ℂ] RabiHilbert) - nogoLimitResolvent hbar ω (z₀ : ℂ)).toLinearMap)) =
        1 := by
  let S₀ := nogoLimitResolvent hbar ω (z₀ : ℂ)
  let muPlus : ℝ := (z₀ - (-(hbar * ω / 2)))⁻¹
  let muMinus : ℝ := (z₀ - (hbar * ω / 2))⁻¹
  have hmuPlus_ne0 : muPlus ≠ 0 := inv_ne_zero (by linarith)
  have hmuMinus_ne0 : muMinus ≠ 0 := inv_ne_zero (by linarith [mul_pos hh hω])
  have hmu_ne : muPlus ≠ muMinus := fun h ↦ by have := inv_inj.mp h; linarith [mul_pos hh hω]
  have hS₀_apply : ∀ ψ : RabiHilbert,
      S₀ ψ = (muPlus : ℂ) • (⟪nogoGroundPlus, ψ⟫_ℂ • nogoGroundPlus) +
        (muMinus : ℂ) • (⟪nogoGroundMinus, ψ⟫_ℂ • nogoGroundMinus) := fun ψ ↦ by
    dsimp only [S₀, muPlus, muMinus]; rw [nogoLimitResolvent_apply]; push_cast; rfl
  have hS₀_plus : S₀ nogoGroundPlus = (muPlus : ℂ) • nogoGroundPlus := by
    dsimp only [S₀, muPlus]; rw [nogoLimitResolvent_nogoGroundPlus]; push_cast; rfl
  have hS₀_minus : S₀ nogoGroundMinus = (muMinus : ℂ) • nogoGroundMinus := by
    dsimp only [S₀, muMinus]; rw [nogoLimitResolvent_nogoGroundMinus]; push_cast; rfl
  have hplus_ne0 : nogoGroundPlus ≠ 0 := fun h ↦ by simpa [h] using norm_nogoGroundPlus
  have hminus_ne0 : nogoGroundMinus ≠ 0 := fun h ↦ by simpa [h] using norm_nogoGroundMinus
  let ψ₂ : RabiHilbert := WithLp.toLp 2 (TauCeti.hermiteFunctionLp ℂ 1, 0)
  have hψ₂_ne0 : ψ₂ ≠ 0 := fun h ↦ by
    have hn : ‖ψ₂‖ = 1 := by simp [ψ₂, TauCeti.norm_hermiteFunctionLp]
    rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hS₀_ψ₂ : S₀ ψ₂ = 0 := by
    simp [hS₀_apply, nogoGroundPlus_def, nogoGroundMinus_def, ψ₂, WithLp.prod_inner_apply,
      TauCeti.inner_hermiteFunctionLp]
  have hspec_eq : spectrum ℂ S₀ = {0, (muPlus : ℂ), (muMinus : ℂ)} := by
    refine Subset.antisymm (fun ν hν ↦ ?_) ?_
    · by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact rankTwo_notMem_spectrum S₀ nogoGroundPlus nogoGroundMinus
        inner_nogoGroundPlus_self inner_nogoGroundMinus_self
        inner_nogoGroundPlus_nogoGroundMinus inner_nogoGroundMinus_nogoGroundPlus
        (muPlus : ℂ) (muMinus : ℂ) hS₀_apply hS₀_plus hS₀_minus hnot.1 hnot.2.1 hnot.2.2 hν
    · rintro x (hx | hx | hx) <;> rw [hx]
      · exact mem_spectrum_of_eigenvector S₀ hψ₂_ne0 (by simpa using hS₀_ψ₂)
      · exact mem_spectrum_of_eigenvector S₀ hplus_ne0 hS₀_plus
      · exact mem_spectrum_of_eigenvector S₀ hminus_ne0 hS₀_minus
  refine ⟨hspec_eq,
    finrank_ker_rankTwo_eig S₀ hplus_ne0 inner_nogoGroundMinus_self
      inner_nogoGroundMinus_nogoGroundPlus (Complex.ofReal_ne_zero.mpr hmuPlus_ne0)
      (mt Complex.ofReal_inj.mp hmu_ne) hS₀_apply hS₀_plus,
    finrank_ker_rankTwo_eig S₀ hminus_ne0 inner_nogoGroundPlus_self
      inner_nogoGroundPlus_nogoGroundMinus (Complex.ofReal_ne_zero.mpr hmuMinus_ne0)
      (mt Complex.ofReal_inj.mp hmu_ne.symm) (fun ψ ↦ (hS₀_apply ψ).trans (add_comm _ _))
      hS₀_minus⟩

/-! ### 2. Zero-Point-Shifted Norm-Resolvent Convergence (`eq:approx2`, `C > 0`) -/

private def rabiBosonNumberOp : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  rabiBosonNumberHalfOp.subScalar ((1 / 2 : ℝ) : ℂ)

private lemma isSelfAdjoint_rabiBosonNumberOp : IsSelfAdjoint rabiBosonNumberOp :=
  LinearPMap.isSelfAdjoint_subScalar_ofReal isSelfAdjoint_rabiBosonNumberHalfOp (1 / 2)

private lemma hasLowerBound_rabiBosonNumberOp : rabiBosonNumberOp.HasLowerBound 0 := by
  dsimp only [rabiBosonNumberOp]
  simpa using hasLowerBound_subScalar_ofReal hasLowerBound_rabiBosonNumberHalfOp (c := 1 / 2)

private lemma nogoGroundPlus_mem_rabiBosonNumberOp_domain :
    nogoGroundPlus ∈ rabiBosonNumberOp.domain :=
  (LinearPMap.subScalar_domain rabiBosonNumberHalfOp _).symm ▸
    nogoGroundPlus_mem_rabiBosonNumberHalfOp_domain

private lemma nogoGroundMinus_mem_rabiBosonNumberOp_domain :
    nogoGroundMinus ∈ rabiBosonNumberOp.domain :=
  (LinearPMap.subScalar_domain rabiBosonNumberHalfOp _).symm ▸
    nogoGroundMinus_mem_rabiBosonNumberHalfOp_domain

private lemma rabiBosonNumberOp_nogoGroundPlus :
    rabiBosonNumberOp ⟨nogoGroundPlus, nogoGroundPlus_mem_rabiBosonNumberOp_domain⟩ = 0 := by
  dsimp only [rabiBosonNumberOp]
  rw [LinearPMap.subScalar_apply, rabiBosonNumberHalfOp_nogoGroundPlus]; norm_num

private lemma rabiBosonNumberOp_nogoGroundMinus :
    rabiBosonNumberOp ⟨nogoGroundMinus, nogoGroundMinus_mem_rabiBosonNumberOp_domain⟩ = 0 := by
  dsimp only [rabiBosonNumberOp]
  rw [LinearPMap.subScalar_apply, rabiBosonNumberHalfOp_nogoGroundMinus]; norm_num

private lemma vadd_smul_subScalar (B : RabiHilbert →L[ℂ] RabiHilbert) (d : ℝ) :
    ((B : RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ ((d : ℂ) • rabiBosonNumberHalfOp)).subScalar
        ((d / 2 : ℝ) : ℂ) =
      (B : RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ ((d : ℂ) • rabiBosonNumberOp) := by
  refine LinearPMap.ext (by simp [rabiBosonNumberOp]) fun x hx₁ hx₂ ↦ ?_
  rw [LinearPMap.subScalar_apply, LinearPMap.vadd_apply, LinearPMap.smul_apply,
    LinearPMap.vadd_apply, LinearPMap.smul_apply]
  change B (x : RabiHilbert) +
      (d : ℂ) • rabiBosonNumberHalfOp ⟨x, by simpa [rabiBosonNumberOp] using hx₁⟩ -
      ((d / 2 : ℝ) : ℂ) • (x : RabiHilbert) =
    B (x : RabiHilbert) + (d : ℂ) • rabiBosonNumberOp ⟨x, hx₂⟩
  dsimp only [rabiBosonNumberOp]
  rw [LinearPMap.subScalar_apply, smul_sub, smul_smul,
    show (d : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((d / 2 : ℝ) : ℂ) by push_cast; ring]
  abel

private lemma inner_hermite_bosonNumberHalfOp (f : bosonNumberHalfOp.domain) (j : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ j, bosonNumberHalfOp f⟫_ℂ =
      (((j : ℝ) + 1 / 2 : ℝ) : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ j, (f : BosonHilbert)⟫_ℂ := by
  rcases f with ⟨f, hf⟩
  rw [linearPMap_congr_apply bosonNumberHalfOp ((1 / 2 : ℂ) • TauCeti.harmonicOscillator1D)
      bosonNumberHalfOp_def hf,
    LinearPMap.smul_apply, inner_smul_right, TauCeti.inner_hermiteFunctionLp_harmonicOscillator1D]
  push_cast; ring

private lemma bosonNumberSubHalf_re_ge_of_inner_zero {f : BosonHilbert}
    (hf : f ∈ bosonNumberHalfOp.domain) (hf0 : ⟪TauCeti.hermiteFunctionLp ℂ 0, f⟫_ℂ = 0) :
    ‖f‖ ^ 2 ≤ Complex.re ⟪f, bosonNumberHalfOp ⟨f, hf⟩ - ((1 / 2 : ℝ) : ℂ) • f⟫_ℂ := by
  have hhas := (TauCeti.hermiteHilbertBasis ℂ).hasSum_inner_mul_inner f
    (bosonNumberHalfOp ⟨f, hf⟩ - ((1 / 2 : ℝ) : ℂ) • f)
  have hre : HasSum (fun j : ℕ ↦ (j : ℝ) * ‖⟪TauCeti.hermiteFunctionLp ℂ j, f⟫_ℂ‖ ^ 2)
      (Complex.re ⟪f, bosonNumberHalfOp ⟨f, hf⟩ - ((1 / 2 : ℝ) : ℂ) • f⟫_ℂ) := by
    refine (Complex.reCLM.hasSum hhas).congr_fun fun j ↦ ?_
    have hbh : ⟪TauCeti.hermiteFunctionLp ℂ j,
          bosonNumberHalfOp ⟨f, hf⟩ - ((1 / 2 : ℝ) : ℂ) • f⟫_ℂ =
        (j : ℂ) * ⟪TauCeti.hermiteFunctionLp ℂ j, f⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, inner_hermite_bosonNumberHalfOp ⟨f, hf⟩ j]
      push_cast; ring
    rw [TauCeti.coe_hermiteHilbertBasis, hbh, ← mul_assoc,
      mul_comm ⟪f, TauCeti.hermiteFunctionLp ℂ j⟫_ℂ _, mul_assoc,
      ← inner_conj_symm f (TauCeti.hermiteFunctionLp ℂ j), Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.reCLM_apply, Complex.ofReal_re]
  rw [← TauCeti.tsum_norm_sq_inner_hermiteFunctionLp f]
  refine hasSum_le (fun j ↦ ?_) (TauCeti.summable_norm_sq_inner_hermiteFunctionLp f).hasSum hre
  cases j with
  | zero => simp [hf0]
  | succ m => exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_pos m)

private lemma rabiBosonNumberOp_re_ge_of_orth {x : RabiHilbert}
    (hx : x ∈ rabiBosonNumberOp.domain)
    (hplus : ⟪nogoGroundPlus, x⟫_ℂ = 0) (hminus : ⟪nogoGroundMinus, x⟫_ℂ = 0) :
    ‖x‖ ^ 2 ≤ Complex.re ⟪x, rabiBosonNumberOp ⟨x, hx⟩⟫_ℂ := by
  let ψ₀ := TauCeti.hermiteFunctionLp ℂ 0
  have hc_ne : conj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ≠ 0 := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hsum0 : ⟪ψ₀, x.fst⟫_ℂ + ⟪ψ₀, x.snd⟫_ℂ = 0 :=
    (mul_eq_zero.mp (by
      simpa only [nogoGroundPlus_def, inner_smul_left, toLp_inner_left] using hplus)).resolve_left
      hc_ne
  have hsub0 : ⟪ψ₀, x.fst⟫_ℂ - ⟪ψ₀, x.snd⟫_ℂ = 0 :=
    (mul_eq_zero.mp (by
      simpa only [nogoGroundMinus_def, inner_smul_left, toLp_inner_left, inner_neg_left,
        sub_eq_add_neg] using hminus)).resolve_left hc_ne
  have h0_fst : ⟪ψ₀, x.fst⟫_ℂ = 0 :=
    (mul_eq_zero.mp (by linear_combination hsum0 + hsub0 :
      (2 : ℂ) * ⟪ψ₀, x.fst⟫_ℂ = 0)).resolve_left (by norm_num)
  have h0_snd : ⟪ψ₀, x.snd⟫_ℂ = 0 :=
    (mul_eq_zero.mp (by linear_combination hsum0 - hsub0 :
      (2 : ℂ) * ⟪ψ₀, x.snd⟫_ℂ = 0)).resolve_left (by norm_num)
  obtain ⟨hf1, hf2⟩ := mem_rabiBosonNumberHalfOp_domain_iff.mp
    (by simpa [rabiBosonNumberOp] using hx : x ∈ rabiBosonNumberHalfOp.domain)
  have hin : ⟪x, rabiBosonNumberOp ⟨x, hx⟩⟫_ℂ =
      ⟪x.fst, bosonNumberHalfOp ⟨x.fst, hf1⟩ - ((1 / 2 : ℝ) : ℂ) • x.fst⟫_ℂ +
        ⟪x.snd, bosonNumberHalfOp ⟨x.snd, hf2⟩ - ((1 / 2 : ℝ) : ℂ) • x.snd⟫_ℂ := by
    dsimp only [rabiBosonNumberOp]
    rw [WithLp.prod_inner_apply, LinearPMap.subScalar_apply]
    change ⟪x.fst, (rabiBosonNumberHalfOp ⟨x, by simpa [rabiBosonNumberOp] using hx⟩).fst -
        ((1 / 2 : ℝ) : ℂ) • x.fst⟫_ℂ +
      ⟪x.snd, (rabiBosonNumberHalfOp ⟨x, by simpa [rabiBosonNumberOp] using hx⟩).snd -
        ((1 / 2 : ℝ) : ℂ) • x.snd⟫_ℂ = _
    rw [rabiBosonNumberHalfOp_apply_fst, rabiBosonNumberHalfOp_apply_snd]
  rw [WithLp.prod_norm_sq_eq_of_L2, hin, Complex.add_re]
  exact add_le_add (bosonNumberSubHalf_re_ge_of_inner_zero hf1 h0_fst)
    (bosonNumberSubHalf_re_ge_of_inner_zero hf2 h0_snd)

private lemma approx2ZeroPoint_conj_eq (hbar ω g C : ℝ) :
    LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
        (approx2ZeroPointShiftedH hbar ω g C) =
      ((-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp) := by
  rw [approx2ZeroPointShiftedH_def, approx2ModelH_def, unitaryConj_subScalar,
    LinearPMap.unitaryConj_symm_unitaryConj]
  exact vadd_smul_subScalar (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) (hbar * hbOmega ω g C)

private lemma strongCouplingZeroPoint_conj_eq {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
        (strongCouplingZeroPointShiftedH hbar ω g C) =
      ((utInteractionOp hbar ω (hbCoupling ω g C / hbOmega ω g C) :
          RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp) := by
  rw [strongCouplingZeroPointShiftedH_def, unitaryConj_subScalar,
    unitaryConj_strongCouplingUnitary_symm_shiftedH hh hω hC g]
  exact vadd_smul_subScalar (utInteractionOp hbar ω (hbCoupling ω g C / hbOmega ω g C))
    (hbar * hbOmega ω g C)

private lemma isSelfAdjoint_vadd_rabiBosonNumberOp (B : RabiHilbert →L[ℂ] RabiHilbert)
    (hB : IsSelfAdjoint B) {d : ℝ} (hd : 0 < d) :
    IsSelfAdjoint ((B : RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ ((d : ℂ) • rabiBosonNumberOp)) :=
  isSelfAdjoint_vadd (B := B)
    (LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberOp hd.ne') hB

private lemma hasLowerBound_vadd_rabiBosonNumberOp {hbar ω : ℝ}
    (B : RabiHilbert →L[ℂ] RabiHilbert) (hB : ‖B‖ ≤ hbar * ω / 2) {d : ℝ} (hd : 0 < d) :
    ((B : RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ ((d : ℂ) • rabiBosonNumberOp)).HasLowerBound
      (-(hbar * ω / 2)) := by
  rw [← LinearPMap.add_toPMap_top_eq_vadd]
  have hbos : (((d : ℂ)) • rabiBosonNumberOp).HasLowerBound 0 := by
    simpa using hasLowerBound_real_smul hasLowerBound_rabiBosonNumberOp hd.le
  exact (hbos.add_bounded B).mono (by linarith)

private lemma isSelfAdjoint_approx2ZeroPoint_conj {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    IsSelfAdjoint (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C)) :=
  approx2ZeroPoint_conj_eq hbar ω g C ▸ isSelfAdjoint_vadd_rabiBosonNumberOp _
    (isSelfAdjoint_neg_half_hbar_omega_sigmaX hbar ω) (mul_pos hh (hbOmega_pos hω hC g))

private lemma hasLowerBound_approx2ZeroPoint_conj {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C)).HasLowerBound (-(hbar * ω / 2)) :=
  approx2ZeroPoint_conj_eq hbar ω g C ▸ hasLowerBound_vadd_rabiBosonNumberOp _
    (norm_neg_half_hbar_omega_sigmaX_le hh hω) (mul_pos hh (hbOmega_pos hω hC g))

private lemma isSelfAdjoint_strongCouplingZeroPoint_conj {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    IsSelfAdjoint (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)) :=
  strongCouplingZeroPoint_conj_eq hh hω hC g ▸ isSelfAdjoint_vadd_rabiBosonNumberOp _
    (isSelfAdjoint_utInteractionOp hbar ω _) (mul_pos hh (hbOmega_pos hω hC g))

private lemma hasLowerBound_strongCouplingZeroPoint_conj {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)).HasLowerBound (-(hbar * ω / 2)) :=
  strongCouplingZeroPoint_conj_eq hh hω hC g ▸ hasLowerBound_vadd_rabiBosonNumberOp _
    ((norm_utInteractionOp_le hbar ω _).trans_eq (abs_of_pos (by positivity)))
    (mul_pos hh (hbOmega_pos hω hC g))

private lemma inner_orth_proj_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e₁ e₂ ψ : H) (he₁ : ⟪e₁, e₁⟫_ℂ = 1) (h12 : ⟪e₁, e₂⟫_ℂ = 0) :
    ⟪e₁, ψ - (⟪e₁, ψ⟫_ℂ • e₁ + ⟪e₂, ψ⟫_ℂ • e₂)⟫_ℂ = 0 := by
  simp only [inner_sub_right, inner_add_right, inner_smul_right, he₁, h12, mul_one, mul_zero,
    add_zero, sub_self]

private lemma tendsto_norm_resolvent_conj_approx2ZeroPoint_at {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z : ℂ}
    (hz_neg : z ≠ -((hbar * ω / 2 : ℝ) : ℂ)) (hz_pos : z ≠ ((hbar * ω / 2 : ℝ) : ℂ))
    (hz_res : ∀ᶠ g in atTop, z ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C)).resolventSet) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
          (approx2ZeroPointShiftedH hbar ω g C)).resolvent z)
      atTop (𝓝 (nogoLimitResolvent hbar ω z)) := by
  let M : ℝ → RabiHilbert →ₗ.[ℂ] RabiHilbert := fun g ↦
    ((-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
      (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp)
  have hM_eq : ∀ g, LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C) = M g := fun g ↦ approx2ZeroPoint_conj_eq hbar ω g C
  simp_rw [hM_eq] at hz_res ⊢
  have hM_sa : ∀ g, IsSelfAdjoint (M g) := fun g ↦
    hM_eq g ▸ isSelfAdjoint_approx2ZeroPoint_conj hh hω hC.le g
  have hplus_dom : ∀ g, nogoGroundPlus ∈ (M g).domain := fun g ↦
    nogoGroundPlus_mem_rabiBosonNumberOp_domain
  have hminus_dom : ∀ g, nogoGroundMinus ∈ (M g).domain := fun g ↦
    nogoGroundMinus_mem_rabiBosonNumberOp_domain
  have hM_plus : ∀ g, M g ⟨nogoGroundPlus, hplus_dom g⟩ =
      (-(hbar * ω / 2 : ℝ) : ℂ) • nogoGroundPlus := fun g ↦ by
    change (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) nogoGroundPlus +
      ((hbar * hbOmega ω g C : ℝ) : ℂ) •
        rabiBosonNumberOp ⟨nogoGroundPlus, nogoGroundPlus_mem_rabiBosonNumberOp_domain⟩ = _
    simp only [neg_apply, smul_apply, sigmaXOp_nogoGroundPlus, rabiBosonNumberOp_nogoGroundPlus,
      smul_zero, add_zero, neg_smul]
  have hM_minus : ∀ g, M g ⟨nogoGroundMinus, hminus_dom g⟩ =
      ((hbar * ω / 2 : ℝ) : ℂ) • nogoGroundMinus := fun g ↦ by
    change (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) nogoGroundMinus +
      ((hbar * hbOmega ω g C : ℝ) : ℂ) •
        rabiBosonNumberOp ⟨nogoGroundMinus, nogoGroundMinus_mem_rabiBosonNumberOp_domain⟩ = _
    simp only [neg_apply, smul_apply, sigmaXOp_nogoGroundMinus, rabiBosonNumberOp_nogoGroundMinus,
      smul_zero, add_zero, smul_neg, neg_smul, neg_neg]
  have hR_eig : ∀ (g : ℝ) (v : RabiHilbert) (hv : v ∈ (M g).domain) (μ : ℂ),
      z - μ ≠ 0 → M g ⟨v, hv⟩ = μ • v →
      z ∈ (M g).resolventSet → (M g).resolvent z v = (z - μ)⁻¹ • v := fun g v hv μ hne heig hg ↦ by
    have hr := LinearPMap.resolvent_smul_sub_apply hg ⟨v, hv⟩
    rw [heig] at hr; dsimp only at hr; rw [← sub_smul, map_smul] at hr
    exact ((inv_smul_eq_iff₀ hne).mpr hr.symm).symm
  have hrate : Tendsto (fun g : ℝ ↦ (hbar * hbOmega ω g C - hbar * ω / 2 - z.re)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_sub_const_right
      (tendsto_atTop_sub_const_right (tendsto_hbar_mul_hbOmega_atTop hh hω hC) (hbar * ω / 2)) z.re)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrate
  filter_upwards [hz_res, (tendsto_hbar_mul_hbOmega_atTop hh hω hC).eventually_gt_atTop
    (hbar * ω / 2 + z.re)] with g hg hg_gt
  have hden : 0 < hbar * hbOmega ω g C - hbar * ω / 2 - z.re := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hden.le) fun ψ ↦ ?_
  let P0 : RabiHilbert :=
    ⟪nogoGroundPlus, ψ⟫_ℂ • nogoGroundPlus + ⟪nogoGroundMinus, ψ⟫_ℂ • nogoGroundMinus
  let psiPerp : RabiHilbert := ψ - P0
  have hp_perp : ⟪nogoGroundPlus, psiPerp⟫_ℂ = 0 :=
    inner_orth_proj_sub nogoGroundPlus nogoGroundMinus ψ inner_nogoGroundPlus_self
      inner_nogoGroundPlus_nogoGroundMinus
  have hm_perp : ⟪nogoGroundMinus, psiPerp⟫_ℂ = 0 := by
    simpa only [psiPerp, P0, add_comm (⟪nogoGroundPlus, ψ⟫_ℂ • nogoGroundPlus)] using
      inner_orth_proj_sub nogoGroundMinus nogoGroundPlus ψ inner_nogoGroundMinus_self
        inner_nogoGroundMinus_nogoGroundPlus
  have hperp_norm : ‖psiPerp‖ ≤ ‖ψ‖ := by
    have horth : ⟪P0, psiPerp⟫_ℂ = 0 := by
      simp only [P0, inner_add_left, inner_smul_left, hp_perp, hm_perp, mul_zero, add_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero P0 psiPerp horth
    rw [show P0 + psiPerp = ψ by simp [psiPerp]] at hpyth
    nlinarith [sq_nonneg ‖P0‖, norm_nonneg psiPerp, norm_nonneg ψ]
  have hRP0 : (M g).resolvent z P0 = nogoLimitResolvent hbar ω z ψ := by
    dsimp only [P0]
    rw [map_add, map_smul, map_smul,
      hR_eig g nogoGroundPlus (hplus_dom g) (-(hbar * ω / 2 : ℝ) : ℂ) (sub_ne_zero.mpr hz_neg)
        (hM_plus g) hg,
      hR_eig g nogoGroundMinus (hminus_dom g) ((hbar * ω / 2 : ℝ) : ℂ) (sub_ne_zero.mpr hz_pos)
        (hM_minus g) hg,
      nogoLimitResolvent_apply, smul_comm ⟪nogoGroundPlus, ψ⟫_ℂ, smul_comm ⟪nogoGroundMinus, ψ⟫_ℂ]
  rw [sub_apply, ← hRP0, ← map_sub]
  set x : RabiHilbert := (M g).resolvent z psiPerp
  have hx_dom : x ∈ (M g).domain := LinearPMap.resolvent_mem_domain hg psiPerp
  have hx_eq : z • x - M g ⟨x, hx_dom⟩ = psiPerp := LinearPMap.smul_sub_apply_resolvent hg psiPerp
  have hx_orth : ∀ (v : RabiHilbert) (hv : v ∈ (M g).domain) (μ : ℝ),
      ⟪v, psiPerp⟫_ℂ = 0 → M g ⟨v, hv⟩ = (μ : ℂ) • v → z - (μ : ℂ) ≠ 0 → ⟪v, x⟫_ℂ = 0 :=
    fun v hv μ hv_perp heig hne ↦ by
      have hin : ⟪v, z • x - M g ⟨x, hx_dom⟩⟫_ℂ = 0 := by rw [hx_eq, hv_perp]
      have hadj := (hM_sa g).isFormalAdjoint ⟨v, hv⟩ ⟨x, hx_dom⟩
      change ⟪M g ⟨v, hv⟩, x⟫_ℂ = ⟪v, M g ⟨x, hx_dom⟩⟫_ℂ at hadj
      rw [inner_sub_right, inner_smul_right, ← hadj, heig, inner_smul_left,
        Complex.conj_ofReal, ← sub_mul] at hin
      exact (mul_eq_zero.mp hin).resolve_left hne
  have hx_plus : ⟪nogoGroundPlus, x⟫_ℂ = 0 := hx_orth nogoGroundPlus (hplus_dom g) (-(hbar * ω / 2))
    hp_perp (by simpa using hM_plus g) (sub_ne_zero.mpr (by simpa using hz_neg))
  have hx_minus : ⟪nogoGroundMinus, x⟫_ℂ = 0 :=
    hx_orth nogoGroundMinus (hminus_dom g) (hbar * ω / 2) hm_perp (hM_minus g)
      (sub_ne_zero.mpr hz_pos)
  have hre_ge : (hbar * hbOmega ω g C - hbar * ω / 2) * ‖x‖ ^ 2 ≤
      Complex.re ⟪x, M g ⟨x, hx_dom⟩⟫_ℂ := by
    have hbos := mul_le_mul_of_nonneg_left
      (rabiBosonNumberOp_re_ge_of_orth hx_dom hx_plus hx_minus)
      (mul_pos hh (hbOmega_pos hω hC.le g)).le
    have hV_re : -(hbar * ω / 2 * ‖x‖ ^ 2) ≤
        Complex.re ⟪x, (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) x⟫_ℂ := by
      have hle := (norm_inner_le_norm (𝕜 := ℂ) x ((-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) x)).trans
        (mul_le_mul_of_nonneg_left
          (((-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (norm_neg_half_hbar_omega_sigmaX_le hh hω) (norm_nonneg x)))
          (norm_nonneg x))
      linarith [neg_abs_le (Complex.re ⟪x, (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) x⟫_ℂ),
        Complex.abs_re_le_norm ⟪x, (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) x⟫_ℂ,
        show ‖x‖ * (hbar * ω / 2 * ‖x‖) = hbar * ω / 2 * ‖x‖ ^ 2 by ring]
    change (hbar * hbOmega ω g C - hbar * ω / 2) * ‖x‖ ^ 2 ≤
      Complex.re ⟪x, (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) x +
        ((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp ⟨x, hx_dom⟩⟫_ℂ
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]; linarith
  have hnorm_x : (hbar * hbOmega ω g C - hbar * ω / 2 - z.re) * ‖x‖ ≤ ‖psiPerp‖ := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hx0)
      have hin := re_inner_sub_smul_self_ge x (M g ⟨x, hx_dom⟩) z hre_ge
      have hbd : Complex.re ⟪x, M g ⟨x, hx_dom⟩ - z • x⟫_ℂ ≤ ‖x‖ * ‖psiPerp‖ :=
        (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
          (by rw [norm_sub_rev, hx_eq]))
      nlinarith [sq ‖x‖]
  exact ((le_inv_mul_iff₀ hden).mpr hnorm_x).trans
    (mul_le_mul_of_nonneg_left hperp_norm (inv_nonneg.mpr hden.le))

/-- Conjugated zero-point-shifted Eq. `(eq:approx2)` for `approx2ZeroPointShiftedH` at any nonreal
`z`. -/
theorem tendsto_norm_resolvent_conj_approx2ZeroPoint {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
          (approx2ZeroPointShiftedH hbar ω g C)).resolvent z)
      atTop (𝓝 (nogoLimitResolvent hbar ω z)) := by
  have hz_im : RCLike.im z ≠ 0 := by simpa using hz
  exact tendsto_norm_resolvent_conj_approx2ZeroPoint_at hh hω hC
    (fun h ↦ hz (by simp [h])) (fun h ↦ hz (by simp [h]))
    (Eventually.of_forall fun g ↦
      (isSelfAdjoint_approx2ZeroPoint_conj hh hω hC.le g).mem_resolventSet_of_im_ne_zero hz_im)

/-- Conjugated zero-point-shifted Eq. `(eq:approx2)` for `approx2ZeroPointShiftedH` at any real
`z₀ < -(ħ ω / 2)`. -/
theorem tendsto_norm_resolvent_conj_approx2ZeroPoint_ofReal {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z₀ : ℝ} (hz₀ : z₀ < -(hbar * ω / 2)) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
          (approx2ZeroPointShiftedH hbar ω g C)).resolvent (z₀ : ℂ))
      atTop (𝓝 (nogoLimitResolvent hbar ω (z₀ : ℂ))) :=
  tendsto_norm_resolvent_conj_approx2ZeroPoint_at hh hω hC
    (fun h ↦ by have hr := congrArg Complex.re h; simp at hr; linarith)
    (fun h ↦ by have hr := congrArg Complex.re h; simp at hr; linarith [mul_pos hh hω])
    (Eventually.of_forall fun g ↦
      (hasLowerBound_approx2ZeroPoint_conj hh hω hC.le g).ofReal_mem_resolventSet
        (isSelfAdjoint_approx2ZeroPoint_conj hh hω hC.le g) hz₀)

private lemma tendsto_utInteractionOp_strong_zero {hbar ω C : ℝ}
    (hω : 0 < ω) (hC : 0 < C) (φ : RabiHilbert) :
    Tendsto (fun g : ℝ ↦
        utInteractionOp hbar ω (hbCoupling ω g C / hbOmega ω g C) φ -
          utInteractionOp hbar ω 0 φ)
      atTop (𝓝 0) := by
  let α : ℝ → ℝ := fun g ↦ hbCoupling ω g C / hbOmega ω g C
  have hα := tendsto_hbCoupling_div_hbOmega_pos_C hω hC
  have h1 : Tendsto (fun g ↦ bosonDisplacementOp (2 * α g) φ.snd) atTop (𝓝 φ.snd) := by
    simpa only [Function.comp_def, bosonDisplacementOp_zero, LinearIsometryEquiv.coe_refl,
      id_eq] using (tendsto_bosonDisplacementOp_strong φ.snd 0).comp
        (by simpa only [mul_zero] using hα.const_mul 2)
  have h2 : Tendsto (fun g ↦ bosonDisplacementOp (-(2 * α g)) φ.fst) atTop (𝓝 φ.fst) := by
    simpa only [Function.comp_def, bosonDisplacementOp_zero, LinearIsometryEquiv.coe_refl,
      id_eq] using (tendsto_bosonDisplacementOp_strong φ.fst 0).comp
        (by simpa only [neg_zero, mul_zero] using (hα.const_mul 2).neg)
  have hpair := (WithLp.prodContinuousLinearEquiv 2 ℂ
    BosonHilbert BosonHilbert).symm.continuous.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
  refine tendsto_sub_nhds_zero_iff.mpr ?_
  rw [show (fun g ↦ utInteractionOp hbar ω (α g) φ) = fun g ↦
      -((hbar * ω / 2 : ℝ) : ℂ) • WithLp.toLp 2
        (bosonDisplacementOp (2 * α g) φ.snd, bosonDisplacementOp (-(2 * α g)) φ.fst) from
      funext fun g ↦ utInteractionOp_apply hbar ω (α g) φ,
    show utInteractionOp hbar ω 0 φ = -((hbar * ω / 2 : ℝ) : ℂ) • WithLp.toLp 2 (φ.snd, φ.fst) by
      rw [utInteractionOp_apply]; simp]
  exact hpair.const_smul (-((hbar * ω / 2 : ℝ) : ℂ))

private lemma tendsto_norm_resolvent_conj_strongCouplingZeroPoint_at {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z : ℂ}
    (hzT : ∀ᶠ g in atTop, z ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)).resolventSet)
    (hzM : ∀ᶠ g in atTop, z ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C)).resolventSet)
    (K_R : ℝ)
    (hRT_bd : ∀ᶠ g in atTop, ‖(LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)).resolvent z‖ ≤ K_R)
    (hRM_lim : Tendsto (fun g : ℝ ↦
      (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
        (approx2ZeroPointShiftedH hbar ω g C)).resolvent z)
      atTop (𝓝 (nogoLimitResolvent hbar ω z))) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
          (strongCouplingZeroPointShiftedH hbar ω g C)).resolvent z)
      atTop (𝓝 (nogoLimitResolvent hbar ω z)) := by
  let T : ℝ → RabiHilbert →ₗ.[ℂ] RabiHilbert := fun g ↦
    LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)
  let M : ℝ → RabiHilbert →ₗ.[ℂ] RabiHilbert := fun g ↦
    LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C)
  let V : ℝ → RabiHilbert →L[ℂ] RabiHilbert := fun g ↦
    utInteractionOp hbar ω (hbCoupling ω g C / hbOmega ω g C)
  let V₀ : RabiHilbert →L[ℂ] RabiHilbert := utInteractionOp hbar ω 0
  let S₀ : RabiHilbert →L[ℂ] RabiHilbert := nogoLimitResolvent hbar ω z
  have hT_eq : ∀ g, T g = ((V g : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
      (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp) :=
    strongCouplingZeroPoint_conj_eq hh hω hC.le
  have hM_eq : ∀ g, M g = ((V₀ : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
      (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp) := fun g ↦ by
    dsimp only [M, V₀]; rw [approx2ZeroPoint_conj_eq, utInteractionOp_zero]
    simp only [ContinuousLinearMap.toLinearMap_smul]
  have hW_sa : ∀ g, IsSelfAdjoint (V g - V₀) := fun g ↦
    (isSelfAdjoint_utInteractionOp hbar ω _).sub (isSelfAdjoint_utInteractionOp hbar ω 0)
  have hW_bd : ∀ g, ‖V g - V₀‖ ≤ hbar * ω := fun g ↦ by
    have h1 := norm_utInteractionOp_le hbar ω (hbCoupling ω g C / hbOmega ω g C)
    have h2 := norm_utInteractionOp_le hbar ω 0
    rw [abs_of_pos (by positivity : 0 < hbar * ω / 2)] at h1 h2
    exact (norm_sub_le _ _).trans (by linarith)
  have hS₀W_lim : Tendsto (fun g ↦ ‖S₀ ∘L (V g - V₀)‖) atTop (𝓝 0) := by
    let cPlus : ℂ := (z - (-(hbar * ω / 2 : ℝ) : ℂ))⁻¹
    let cMinus : ℂ := (z - ((hbar * ω / 2 : ℝ) : ℂ))⁻¹
    have hterm : ∀ (c : ℂ) (v : RabiHilbert),
        Tendsto (fun g ↦ ‖c‖ * ‖(V g - V₀) v‖) atTop (𝓝 0) := fun c v ↦ by
      simp only [V, V₀, sub_apply]
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_utInteractionOp_strong_zero (hbar := hbar) hω hC v)).const_mul ‖c‖
    have hsum0 : Tendsto (fun g ↦ ‖cPlus‖ * ‖(V g - V₀) nogoGroundPlus‖ +
        ‖cMinus‖ * ‖(V g - V₀) nogoGroundMinus‖) atTop (𝓝 0) := by
      simpa only [add_zero] using (hterm cPlus nogoGroundPlus).add (hterm cMinus nogoGroundMinus)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hsum0
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, nogoLimitResolvent_apply]
    have hadj := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hW_sa g)
    have hn : ∀ (c : ℂ) (v : RabiHilbert), ‖v‖ = 1 →
        ‖c • (⟪v, (V g - V₀) ψ⟫_ℂ • v)‖ ≤ ‖c‖ * ‖(V g - V₀) v‖ * ‖ψ‖ := fun c v hv ↦ by
      have h : ⟪(V g - V₀) v, ψ⟫_ℂ = ⟪v, (V g - V₀) ψ⟫_ℂ := hadj v ψ
      simp only [norm_smul, hv, mul_one]
      exact (mul_le_mul_of_nonneg_left (h ▸ norm_inner_le_norm _ _) (norm_nonneg c)).trans_eq
        (mul_assoc _ _ _).symm
    exact (norm_add_le _ _).trans ((add_le_add (hn cPlus nogoGroundPlus norm_nogoGroundPlus)
      (hn cMinus nogoGroundMinus norm_nogoGroundMinus)).trans_eq (add_mul _ _ _).symm)
  have hdiff_lim : Tendsto (fun g ↦ ‖(T g).resolvent z - (M g).resolvent z‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun g ↦ ‖S₀ ∘L (V g - V₀)‖ * K_R +
        ‖(M g).resolvent z - S₀‖ * (hbar * ω) * K_R) atTop (𝓝 0) := by
      simpa only [zero_mul, add_zero] using (hS₀W_lim.mul_const K_R).add
        (((tendsto_iff_norm_sub_tendsto_zero.mp hRM_lim).mul_const (hbar * ω)).mul_const K_R)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
    filter_upwards [hzT, hzM, hRT_bd] with g hgT hgM hgRT
    have hres_eq : (T g).resolvent z - (M g).resolvent z =
        (M g).resolvent z ∘L (V g - V₀) ∘L (T g).resolvent z := by
      ext y
      set w : RabiHilbert := (T g).resolvent z y
      have hmemT : w ∈ (T g).domain := LinearPMap.resolvent_mem_domain hgT y
      have hmem_num : w ∈ rabiBosonNumberOp.domain := by
        have h : w ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
            (strongCouplingZeroPointShiftedH hbar ω g C)).domain := hmemT
        rwa [strongCouplingZeroPoint_conj_eq hh hω hC.le g, LinearPMap.vadd_domain,
          LinearPMap.smul_domain] at h
      have hmem : w ∈ (M g).domain := by
        change w ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
          (approx2ZeroPointShiftedH hbar ω g C)).domain
        rw [approx2ZeroPoint_conj_eq, LinearPMap.vadd_domain,
          LinearPMap.smul_domain]; exact hmem_num
      have hsmul : z • w - T g ⟨w, hmemT⟩ = y := LinearPMap.smul_sub_apply_resolvent hgT y
      have hT_app : T g ⟨w, hmemT⟩ =
          V g w + ((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp ⟨w, hmem_num⟩ := by
        rw [linearPMap_congr_apply _ _ (hT_eq g) hmemT, LinearPMap.vadd_apply,
          LinearPMap.smul_apply]; rfl
      have hM_app : M g ⟨w, hmem⟩ =
          V₀ w + ((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberOp ⟨w, hmem_num⟩ := by
        rw [linearPMap_congr_apply _ _ (hM_eq g) hmem, LinearPMap.vadd_apply,
          LinearPMap.smul_apply]; rfl
      have happ := congrArg ((M g).resolvent z)
        (show z • w - M g ⟨w, hmem⟩ = y + (V g - V₀) w by
          rw [hT_app] at hsmul; rw [hM_app, sub_apply, ← hsmul]; abel)
      rw [LinearPMap.resolvent_smul_sub_apply hgM ⟨w, hmem⟩, map_add] at happ
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
      exact sub_eq_iff_eq_add'.mpr happ
    have hsplit : (M g).resolvent z ∘L (V g - V₀) ∘L (T g).resolvent z =
        (S₀ ∘L (V g - V₀)) ∘L (T g).resolvent z +
          ((M g).resolvent z - S₀) ∘L (V g - V₀) ∘L (T g).resolvent z := by
      ext y; simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply]; abel
    rw [hres_eq, hsplit]
    refine (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hgRT (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le ((M g).resolvent z - S₀)
        ((V g - V₀) ∘L (T g).resolvent z)).trans ((mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le (V g - V₀) ((T g).resolvent z)).trans
            (mul_le_mul (hW_bd g) hgRT (norm_nonneg _) (by positivity)))
          (norm_nonneg _)).trans_eq (mul_assoc ‖(M g).resolvent z - S₀‖ (hbar * ω) K_R).symm)))
  have hlim : Tendsto (fun g ↦ ((T g).resolvent z - (M g).resolvent z) + (M g).resolvent z)
      atTop (𝓝 (0 + S₀)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hdiff_lim)).add hRM_lim
  simpa only [sub_add_cancel, zero_add] using hlim

private lemma sc_zp_conj_mem_res {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    {z : ℂ} (hz : z.im ≠ 0) (g : ℝ) :
    z ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)).resolventSet :=
  (isSelfAdjoint_strongCouplingZeroPoint_conj hh hω hC g).mem_resolventSet_of_im_ne_zero
    (by simpa using hz)

private lemma a2_zp_conj_mem_res {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    {z : ℂ} (hz : z.im ≠ 0) (g : ℝ) :
    z ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C)).resolventSet :=
  (isSelfAdjoint_approx2ZeroPoint_conj hh hω hC g).mem_resolventSet_of_im_ne_zero
    (by simpa using hz)

private lemma sc_zp_conj_mem_res_ofReal {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    {z₀ : ℝ} (hz₀ : z₀ < -(hbar * ω / 2)) (g : ℝ) :
    (z₀ : ℂ) ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)).resolventSet :=
  (hasLowerBound_strongCouplingZeroPoint_conj hh hω hC g).ofReal_mem_resolventSet
    (isSelfAdjoint_strongCouplingZeroPoint_conj hh hω hC g) hz₀

private lemma a2_zp_conj_mem_res_ofReal {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C)
    {z₀ : ℝ} (hz₀ : z₀ < -(hbar * ω / 2)) (g : ℝ) :
    (z₀ : ℂ) ∈ (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (approx2ZeroPointShiftedH hbar ω g C)).resolventSet :=
  (hasLowerBound_approx2ZeroPoint_conj hh hω hC g).ofReal_mem_resolventSet
    (isSelfAdjoint_approx2ZeroPoint_conj hh hω hC g) hz₀

/-- Conjugated zero-point-shifted Eq. `(eq:approx2)` for `strongCouplingZeroPointShiftedH` at any
nonreal `z`. -/
theorem tendsto_norm_resolvent_conj_strongCouplingZeroPoint {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
          (strongCouplingZeroPointShiftedH hbar ω g C)).resolvent z)
      atTop (𝓝 (nogoLimitResolvent hbar ω z)) :=
  tendsto_norm_resolvent_conj_strongCouplingZeroPoint_at hh hω hC
    (Eventually.of_forall (sc_zp_conj_mem_res hh hω hC.le hz))
    (Eventually.of_forall (a2_zp_conj_mem_res hh hω hC.le hz)) (|z.im|⁻¹)
    (Eventually.of_forall fun g ↦ by
      simpa using (isSelfAdjoint_strongCouplingZeroPoint_conj hh hω hC.le g).norm_resolvent_le
        (by simpa using hz))
    (tendsto_norm_resolvent_conj_approx2ZeroPoint hh hω hC hz)

/-- Conjugated zero-point-shifted Eq. `(eq:approx2)` for `strongCouplingZeroPointShiftedH` at any
real `z₀ < -(ħ ω / 2)`. -/
theorem tendsto_norm_resolvent_conj_strongCouplingZeroPoint_ofReal {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z₀ : ℝ} (hz₀ : z₀ < -(hbar * ω / 2)) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
          (strongCouplingZeroPointShiftedH hbar ω g C)).resolvent (z₀ : ℂ))
      atTop (𝓝 (nogoLimitResolvent hbar ω (z₀ : ℂ))) :=
  tendsto_norm_resolvent_conj_strongCouplingZeroPoint_at hh hω hC
    (Eventually.of_forall (sc_zp_conj_mem_res_ofReal hh hω hC.le hz₀))
    (Eventually.of_forall (a2_zp_conj_mem_res_ofReal hh hω hC.le hz₀))
    ((-(hbar * ω / 2) - z₀)⁻¹)
    (Eventually.of_forall fun g ↦ norm_resolvent_ofReal_le_of_hasLowerBound
      (isSelfAdjoint_strongCouplingZeroPoint_conj hh hω hC.le g)
      (hasLowerBound_strongCouplingZeroPoint_conj hh hω hC.le g) hz₀)
    (tendsto_norm_resolvent_conj_approx2ZeroPoint_ofReal hh hω hC hz₀)

/-- Zero-point-shifted norm-resolvent difference `(eq:approx2)` for `C > 0` at any nonreal `z`. -/
theorem tendsto_norm_resolvent_diff_approx2ZeroPoint {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun g : ℝ ↦
        ‖(strongCouplingZeroPointShiftedH hbar ω g C).resolvent z -
          (approx2ZeroPointShiftedH hbar ω g C).resolvent z‖)
      atTop (𝓝 0) :=
  tendsto_norm_resolvent_conj_diff (strongCouplingUnitary ω · C)
    (strongCouplingZeroPointShiftedH hbar ω · C) (approx2ZeroPointShiftedH hbar ω · C) z
    (sc_zp_conj_mem_res hh hω hC.le hz) (a2_zp_conj_mem_res hh hω hC.le hz)
    (by simpa only [sub_self] using (tendsto_norm_resolvent_conj_strongCouplingZeroPoint
      hh hω hC hz).sub (tendsto_norm_resolvent_conj_approx2ZeroPoint hh hω hC hz))

/-- Zero-point-shifted norm-resolvent difference `(eq:approx2)` for `C > 0` at any real
`z₀ < -(ħ ω / 2)`. -/
theorem tendsto_norm_resolvent_diff_approx2ZeroPoint_ofReal {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) {z₀ : ℝ} (hz₀ : z₀ < -(hbar * ω / 2)) :
    Tendsto (fun g : ℝ ↦
        ‖(strongCouplingZeroPointShiftedH hbar ω g C).resolvent (z₀ : ℂ) -
          (approx2ZeroPointShiftedH hbar ω g C).resolvent (z₀ : ℂ)‖)
      atTop (𝓝 0) :=
  tendsto_norm_resolvent_conj_diff (strongCouplingUnitary ω · C)
    (strongCouplingZeroPointShiftedH hbar ω · C) (approx2ZeroPointShiftedH hbar ω · C) (z₀ : ℂ)
    (sc_zp_conj_mem_res_ofReal hh hω hC.le hz₀) (a2_zp_conj_mem_res_ofReal hh hω hC.le hz₀)
    (by simpa only [sub_self] using (tendsto_norm_resolvent_conj_strongCouplingZeroPoint_ofReal
      hh hω hC hz₀).sub (tendsto_norm_resolvent_conj_approx2ZeroPoint_ofReal hh hω hC hz₀))

/-! ### 3. No-Go Spectral Theorem (`C > 0`, `g → ∞`) -/

private lemma mem_spectrum_unitaryConj_iff {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    z ∈ (LinearPMap.unitaryConj U T).spectrum ↔ z ∈ T.spectrum := by
  simp only [LinearPMap.mem_spectrum_iff, LinearPMap.mem_resolventSet_unitaryConj_iff]

private lemma ball_inter_nogoSpec {a b r : ℝ} (hr : 0 < r) (ha : r ≤ |a|) (hb : r ≤ |b - a|) :
    Metric.ball (a : ℂ) r ∩ {(0 : ℂ), (a : ℂ), (b : ℂ)} = {(a : ℂ)} := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Metric.mem_ball]
  refine ⟨?_, fun h ↦ h ▸ ⟨by simp [hr], Or.inr (Or.inl rfl)⟩⟩
  rintro ⟨hw, rfl | rfl | rfl⟩
  · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs] at hw; linarith
  · rfl
  · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw; linarith

private lemma eq_of_inv_sub_mem_ball {T : RabiHilbert →ₗ.[ℂ] RabiHilbert}
    {z₀ M_B E_lim E_g δ ε E : ℝ} (hEz_pos : 0 < E - z₀) (hEz_le : E - z₀ ≤ M_B - z₀)
    (hE_gt : 0 < E_lim - z₀) (hε_pos : 0 < ε) (hMB_gt : 0 < M_B - z₀)
    (hle_ε : ε ≤ δ / ((M_B - z₀) * (E_lim - z₀)))
    (hball : (((z₀ - E)⁻¹ : ℝ) : ℂ) ∈ Metric.ball ((((z₀ - E_lim)⁻¹ : ℝ) : ℂ)) ε)
    (hspecT : (E : ℂ) ∈ T.spectrum)
    (huniq : Metric.ball (E_lim : ℂ) δ ∩ T.spectrum = {(E_g : ℂ)}) :
    E = E_g := by
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hball
  have h1 : (z₀ - E)⁻¹ - (z₀ - E_lim)⁻¹ = (E - E_lim) / ((E - z₀) * (E_lim - z₀)) := by
    field_simp [show z₀ - E ≠ 0 by linarith, show z₀ - E_lim ≠ 0 by linarith]; ring
  have hlt_δ : |E - E_lim| < δ := by
    rw [show |E - E_lim| = |(z₀ - E)⁻¹ - (z₀ - E_lim)⁻¹| * ((E - z₀) * (E_lim - z₀)) by
      rw [h1, abs_div, abs_of_pos (mul_pos hEz_pos hE_gt),
        div_mul_cancel₀ _ (mul_pos hEz_pos hE_gt).ne']]
    calc |(z₀ - E)⁻¹ - (z₀ - E_lim)⁻¹| * ((E - z₀) * (E_lim - z₀))
        < ε * ((E - z₀) * (E_lim - z₀)) := mul_lt_mul_of_pos_right hball (mul_pos hEz_pos hE_gt)
      _ ≤ ε * ((M_B - z₀) * (E_lim - z₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEz_le hE_gt.le) hε_pos.le
      _ ≤ (δ / ((M_B - z₀) * (E_lim - z₀))) * ((M_B - z₀) * (E_lim - z₀)) :=
          mul_le_mul_of_nonneg_right hle_ε (mul_pos hMB_gt hE_gt).le
      _ = δ := div_mul_cancel₀ _ (mul_pos hMB_gt hE_gt).ne'
  have hmemB : (E : ℂ) ∈ Metric.ball (E_lim : ℂ) δ ∩ T.spectrum :=
    ⟨by simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hlt_δ, hspecT⟩
  rwa [huniq, Set.mem_singleton_iff, Complex.ofReal_inj] at hmemB

/-- **No-go theorem for spontaneous SUSY breaking in the strong-coupling limit (`C > 0`, `g → ∞`)**:
for `strongCouplingZeroPointShiftedH hbar ω g C`, as `g → +∞`:
1. Eventually there are two simple (`finrank = 1`) real eigenvalues `E₀ g < E₁ g`.
2. `E₀ g → -(ħ ω / 2)` and `E₁ g → ħ ω / 2`, so the ground-state splitting
   `E₁ g - E₀ g → ħ ω > 0` (crushing the two-fold ground-state degeneracy).
3. For every energy cutoff `B : ℝ`, eventually every real spectral point `E ≤ B` is either `E₀ g`
   or `E₁ g` (all higher levels escape to `+∞`). -/
theorem nogo_ground_splitting_and_higher_escape {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) :
    ∃ E₀ E₁ : ℝ → ℝ,
      (∀ᶠ g in atTop,
        (E₀ g : ℂ) ∈ (strongCouplingZeroPointShiftedH hbar ω g C).spectrum ∧
        Module.finrank ℂ (LinearMap.ker ((E₀ g : ℂ) •
          (strongCouplingZeroPointShiftedH hbar ω g C).domain.subtype -
          (strongCouplingZeroPointShiftedH hbar ω g C).toFun)) = 1 ∧
        (E₁ g : ℂ) ∈ (strongCouplingZeroPointShiftedH hbar ω g C).spectrum ∧
        Module.finrank ℂ (LinearMap.ker ((E₁ g : ℂ) •
          (strongCouplingZeroPointShiftedH hbar ω g C).domain.subtype -
          (strongCouplingZeroPointShiftedH hbar ω g C).toFun)) = 1 ∧
        E₀ g < E₁ g) ∧
      Tendsto E₀ atTop (𝓝 (-(hbar * ω / 2))) ∧
      Tendsto E₁ atTop (𝓝 (hbar * ω / 2)) ∧
      Tendsto (fun g ↦ E₁ g - E₀ g) atTop (𝓝 (hbar * ω)) ∧
      ∀ B : ℝ, ∀ᶠ g in atTop, ∀ E : ℝ, E ≤ B →
        (E : ℂ) ∈ (strongCouplingZeroPointShiftedH hbar ω g C).spectrum →
        E = E₀ g ∨ E = E₁ g := by
  let T : ℝ → RabiHilbert →ₗ.[ℂ] RabiHilbert := fun g ↦
    LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
      (strongCouplingZeroPointShiftedH hbar ω g C)
  let z₀ : ℝ := -(hbar * ω)
  have hz₀_lt : z₀ < -(hbar * ω / 2) := by dsimp only [z₀]; linarith [mul_pos hh hω]
  let S₀ : RabiHilbert →L[ℂ] RabiHilbert := nogoLimitResolvent hbar ω (z₀ : ℂ)
  have hS₀_sa : IsSelfAdjoint S₀ := isSelfAdjoint_nogoLimitResolvent_ofReal hbar ω z₀
  obtain ⟨hS₀_spec, hdimPlus, hdimMinus⟩ := spectrum_nogoLimitResolvent hh hω hz₀_lt
  have hT_sa : ∀ g, IsSelfAdjoint (T g) := isSelfAdjoint_strongCouplingZeroPoint_conj hh hω hC.le
  have hT_lb : ∀ g, (T g).HasLowerBound (-(hbar * ω / 2)) :=
    hasLowerBound_strongCouplingZeroPoint_conj hh hω hC.le
  have hT_res : ∀ g, (z₀ : ℂ) ∈ (T g).resolventSet := fun g ↦
    (hT_lb g).ofReal_mem_resolventSet (hT_sa g) hz₀_lt
  have hres_lim : Tendsto (fun g ↦ (T g).resolvent (z₀ : ℂ)) atTop (𝓝 S₀) :=
    tendsto_norm_resolvent_conj_strongCouplingZeroPoint_ofReal hh hω hC hz₀_lt
  let E₀_lim : ℝ := -(hbar * ω / 2)
  let E₁_lim : ℝ := hbar * ω / 2
  let muPlus : ℝ := (z₀ - E₀_lim)⁻¹
  let muMinus : ℝ := (z₀ - E₁_lim)⁻¹
  have hpos : 0 < hbar * ω := mul_pos hh hω
  have hEz₀ : E₀_lim - z₀ = hbar * ω / 2 := by ring
  have hEz₁ : E₁_lim - z₀ = 3 / 2 * (hbar * ω) := by ring
  have hEz₀_pos : 0 < E₀_lim - z₀ := by linarith only [hpos, hEz₀]
  have hEz₁_pos : 0 < E₁_lim - z₀ := by linarith only [hpos, hEz₁]
  have hEz_lt : E₀_lim - z₀ < E₁_lim - z₀ := by linarith only [hpos, hEz₀, hEz₁]
  have hmu_ord : muPlus < muMinus ∧ muMinus < 0 := by
    have hinv := (inv_lt_inv₀ hEz₁_pos hEz₀_pos).mpr hEz_lt
    have hmp : muPlus = -((E₀_lim - z₀)⁻¹) := by
      change (z₀ - E₀_lim)⁻¹ = -((E₀_lim - z₀)⁻¹)
      rw [← inv_neg, neg_sub]
    have hmm : muMinus = -((E₁_lim - z₀)⁻¹) := by
      change (z₀ - E₁_lim)⁻¹ = -((E₁_lim - z₀)⁻¹)
      rw [← inv_neg, neg_sub]
    rw [hmp, hmm]
    exact ⟨neg_lt_neg hinv, neg_lt_zero.mpr (inv_pos.mpr hEz₁_pos)⟩
  let r : ℝ := min ((muMinus - muPlus) / 2) ((-muMinus) / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r ≤ (muMinus - muPlus) / 2 := min_le_left _ _
  have hr2 : r ≤ (-muMinus) / 2 := min_le_right _ _
  have hisoPlus : Metric.ball (muPlus : ℂ) r ∩ spectrum ℂ S₀ = {(muPlus : ℂ)} :=
    hS₀_spec ▸ ball_inter_nogoSpec hr_pos (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_pos (by linarith)]; linarith)
  have hisoMinus : Metric.ball (muMinus : ℂ) r ∩ spectrum ℂ S₀ = {(muMinus : ℂ)} := by
    rw [hS₀_spec, show ({0, (muPlus : ℂ), (muMinus : ℂ)} : Set ℂ) =
      {0, (muMinus : ℂ), (muPlus : ℂ)} by ext w; simp; tauto]
    exact ball_inter_nogoSpec hr_pos (by rw [abs_of_neg hmu_ord.2]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨E₀, hE₀_ev, ⟨δ₀, hδ₀_pos, hδ₀_ev⟩, hE₀_lim⟩ :=
    eventually_unbounded_simple_eigenvalue_of_tendsto_resolvent
      (Eventually.of_forall hT_sa) (Eventually.of_forall hT_res) hS₀_sa hres_lim
      (show E₀_lim ≠ z₀ by dsimp only [E₀_lim, z₀]; linarith [mul_pos hh hω])
      hr_pos hisoPlus hdimPlus
  obtain ⟨E₁, hE₁_ev, ⟨δ₁, hδ₁_pos, hδ₁_ev⟩, hE₁_lim⟩ :=
    eventually_unbounded_simple_eigenvalue_of_tendsto_resolvent
      (Eventually.of_forall hT_sa) (Eventually.of_forall hT_res) hS₀_sa hres_lim
      (show E₁_lim ≠ z₀ by dsimp only [E₁_lim, z₀]; linarith [mul_pos hh hω])
      hr_pos hisoMinus hdimMinus
  have hconj : ∀ g, strongCouplingZeroPointShiftedH hbar ω g C =
      LinearPMap.unitaryConj (strongCouplingUnitary ω g C) (T g) := fun g ↦
    (LinearPMap.unitaryConj_unitaryConj_symm _ _).symm
  refine ⟨E₀, E₁, ?_, hE₀_lim, hE₁_lim, ?_, fun B ↦ ?_⟩
  · filter_upwards [hE₀_ev, hE₁_ev,
      hE₀_lim.eventually (gt_mem_nhds (by linarith [mul_pos hh hω] : -(hbar * ω / 2) < 0)),
      hE₁_lim.eventually (lt_mem_nhds (by linarith [mul_pos hh hω] : (0 : ℝ) < hbar * ω / 2))]
      with g ⟨hs0, hf0⟩ ⟨hs1, hf1⟩ hlt0 hgt1
    rw [hconj g]; simp only [mem_spectrum_unitaryConj_iff, finrank_eigenspace_unitaryConj]
    exact ⟨hs0, hf0, hs1, hf1, hlt0.trans hgt1⟩
  · simpa only [E₁_lim, E₀_lim, sub_neg_eq_add, add_halves] using hE₁_lim.sub hE₀_lim
  · let M_B : ℝ := max B (z₀ + 1)
    have hMB_gt : 0 < M_B - z₀ := by linarith [le_max_right B (z₀ + 1)]
    have hE₀_gt : 0 < E₀_lim - z₀ := by dsimp only [E₀_lim, z₀]; linarith [mul_pos hh hω]
    have hE₁_gt : 0 < E₁_lim - z₀ := by dsimp only [E₁_lim, z₀]; linarith [mul_pos hh hω]
    let ε : ℝ := min (M_B - z₀)⁻¹
      (min (δ₀ / ((M_B - z₀) * (E₀_lim - z₀))) (δ₁ / ((M_B - z₀) * (E₁_lim - z₀))))
    have hε_pos : 0 < ε := lt_min (inv_pos.mpr hMB_gt)
      (lt_min (div_pos hδ₀_pos (mul_pos hMB_gt hE₀_gt)) (div_pos hδ₁_pos (mul_pos hMB_gt hE₁_gt)))
    let U : Set ℂ := Metric.ball (0 : ℂ) ε ∪ Metric.ball (muPlus : ℂ) ε ∪
      Metric.ball (muMinus : ℂ) ε
    have hU_sub : spectrum ℂ S₀ ⊆ U := by
      rw [hS₀_spec]; rintro w (rfl | rfl | rfl)
      · exact Or.inl (Or.inl (Metric.mem_ball_self hε_pos))
      · exact Or.inl (Or.inr (Metric.mem_ball_self hε_pos))
      · exact Or.inr (Metric.mem_ball_self hε_pos)
    have hesc := eventually_forall_le_realSpectrum_mem_ball_of_tendsto_resolvent
      (Eventually.of_forall hT_sa) (Eventually.of_forall hT_lb) hz₀_lt hres_lim
      (B := B) ((Metric.isOpen_ball.union Metric.isOpen_ball).union Metric.isOpen_ball) hU_sub
    filter_upwards [hesc, hδ₀_ev, hδ₁_ev] with g hmemU hball0 hball1 E hEB hspecE
    have hspecT : (E : ℂ) ∈ (T g).spectrum := by
      rwa [hconj g, mem_spectrum_unitaryConj_iff] at hspecE
    have hE_ge : -(hbar * ω / 2) ≤ E := by
      by_contra hlt; push Not at hlt
      exact (LinearPMap.mem_spectrum_iff _ _).mp hspecT
        ((hT_lb g).ofReal_mem_resolventSet (hT_sa g) hlt)
    have hEz_pos : 0 < E - z₀ := by linarith
    have hEz_le : E - z₀ ≤ M_B - z₀ := by linarith [le_max_left B (z₀ + 1)]
    rcases hmemU E hEB hspecT with (h0 | hp) | hm
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (inv_lt_zero.mpr (by linarith : z₀ - E < 0)), ← inv_neg, neg_sub] at h0
      have hlt_MB := (inv_lt_inv₀ hEz_pos hMB_gt).mp (h0.trans_le (min_le_left _ _))
      linarith [le_max_left B (z₀ + 1)]
    · exact Or.inl (eq_of_inv_sub_mem_ball hEz_pos hEz_le hE₀_gt hε_pos hMB_gt
        ((min_le_right _ _).trans (min_le_left _ _)) hp hspecT hball0)
    · exact Or.inr (eq_of_inv_sub_mem_ball hEz_pos hEz_le hE₁_gt hε_pos hMB_gt
        ((min_le_right _ _).trans (min_le_right _ _)) hm hspecT hball1)

/-- Concrete instantiation of the strong-coupling no-go theorem for Fig. 1b
(`ħ = 1`, `ω = 6.2832`, `C = 0.3770`). -/
theorem fig1b_nogo_ground_splitting :
    ∃ E₀ E₁ : ℝ → ℝ,
      (∀ᶠ g in atTop,
        (E₀ g : ℂ) ∈ (strongCouplingZeroPointShiftedH 1 6.2832 g 0.3770).spectrum ∧
        Module.finrank ℂ (LinearMap.ker ((E₀ g : ℂ) •
          (strongCouplingZeroPointShiftedH 1 6.2832 g 0.3770).domain.subtype -
          (strongCouplingZeroPointShiftedH 1 6.2832 g 0.3770).toFun)) = 1 ∧
        (E₁ g : ℂ) ∈ (strongCouplingZeroPointShiftedH 1 6.2832 g 0.3770).spectrum ∧
        Module.finrank ℂ (LinearMap.ker ((E₁ g : ℂ) •
          (strongCouplingZeroPointShiftedH 1 6.2832 g 0.3770).domain.subtype -
          (strongCouplingZeroPointShiftedH 1 6.2832 g 0.3770).toFun)) = 1 ∧
        E₀ g < E₁ g) ∧
      Tendsto E₀ atTop (𝓝 (-(1 * 6.2832 / 2))) ∧
      Tendsto E₁ atTop (𝓝 (1 * 6.2832 / 2)) ∧
      Tendsto (fun g ↦ E₁ g - E₀ g) atTop (𝓝 (1 * 6.2832)) ∧
      ∀ B : ℝ, ∀ᶠ g in atTop, ∀ E : ℝ, E ≤ B →
        (E : ℂ) ∈ (strongCouplingZeroPointShiftedH 1 6.2832 g 0.3770).spectrum →
        E = E₀ g ∨ E = E₁ g :=
  nogo_ground_splitting_and_higher_escape (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2209_04546

end
