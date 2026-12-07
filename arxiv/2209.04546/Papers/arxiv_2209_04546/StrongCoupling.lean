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
# Strong-Coupling Asymptotics and Norm-Resolvent Limits `eq:approx1` and `eq:approx2`

Formalizes the strong-coupling (`g → ∞`) parameter asymptotics and norm-resolvent limits
(`eq:approx1` for `C = 0` and unshifted `eq:approx2` for `C > 0`) of the quantum Rabi model with
$A^2$-term from Hirokawa (`arXiv:2209.04546v3`), proved under standard Lean axioms:

1. **Parameter asymptotics (`g → ∞`)**:
   - `C = 0`: `g̃ / ω(g) = g / ω → +∞`.
   - `C > 0`: `ω(g) → +∞`, `ħ ω(g) → +∞`, `g̃ / ω(g) → 0`, and `ħ g̃² / ω(g) → ħ / (4 C)`.
2. **Case `C = 0` (`eq:approx1`)**:
   - Weak-operator-topology decay `utInteractionOp hbar ω_a α → 0` as `α → +∞`.
   - Norm-resolvent convergence of `H_Rabi(g) + ħ g² / ω` to
     `U(g/ω) [ħ ω (a† a + 1/2)] U(g/ω)*` at every nonreal `z` and real `lam < 0`.
3. **Case `C > 0` (unshifted `eq:approx2`)**:
   - Unshifted norm-resolvent convergence of both `strongCouplingShiftedH` and `approx2ModelH`
     to `0` at every `z : ℂ`.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v3`):
  lines 220–301 (`eq:approx1`, unshifted `eq:approx2`, and parameter limits in Fig. 1 caption).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace Papers.arxiv_2209_04546

private lemma tendsto_atTop_sub_const_right {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l atTop) (c : ℝ) : Tendsto (fun i ↦ f i - c) l atTop := by
  simpa only [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right l (-c) hf

/-! ### 1. Parameter Asymptotics as `g → ∞` -/

/-- For `C = 0` and `0 < ω`, the displaced coupling ratio `g̃ / ω(g) = g / ω` diverges to `+∞`
as `g → +∞`. -/
theorem tendsto_hbCoupling_div_hbOmega_zero_C {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun g : ℝ ↦ hbCoupling ω g 0 / hbOmega ω g 0) atTop atTop := by
  simpa only [hbCoupling_zero_C hω, hbOmega_zero_C hω, id_eq] using tendsto_id.atTop_div_const hω

/-- For `0 < ω` and `0 < C`, the renormalized frequency `ω(g) = √(ω² + 4 C ω g²)` diverges to `+∞`
as `g → +∞`. -/
theorem tendsto_hbOmega_atTop {ω C : ℝ} (hω : 0 < ω) (hC : 0 < C) :
    Tendsto (fun g : ℝ ↦ hbOmega ω g C) atTop atTop := by
  have hadd : Tendsto (fun g : ℝ ↦ ω ^ 2 + (4 * C * ω) * g ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop (ω ^ 2)
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity))
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hadd (max b 0 ^ 2)
  refine ⟨M, fun g hg ↦ (le_max_left b 0).trans ?_⟩
  rw [hbOmega_def]
  exact Real.le_sqrt_of_sq_le (hM g hg)

/-- For `0 < ħ`, `0 < ω`, and `0 < C`, `ħ ω(g) → +∞` as `g → +∞`. -/
theorem tendsto_hbar_mul_hbOmega_atTop {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) :
    Tendsto (fun g : ℝ ↦ hbar * hbOmega ω g C) atTop atTop :=
  (tendsto_hbOmega_atTop hω hC).const_mul_atTop hh

/-- For `0 < ω` and `0 < C`, the effective displacement parameter `g̃ / ω(g)` vanishes as
`g → +∞`. -/
theorem tendsto_hbCoupling_div_hbOmega_pos_C {ω C : ℝ} (hω : 0 < ω) (hC : 0 < C) :
    Tendsto (fun g : ℝ ↦ hbCoupling ω g C / hbOmega ω g C) atTop (𝓝 0) := by
  let k : ℝ := Real.sqrt (4 * C * ω)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_lim : Tendsto (fun g : ℝ ↦ k⁻¹ * Real.sqrt (ω / hbOmega ω g C)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := ω)).div_atTop (tendsto_hbOmega_atTop hω hC))).const_mul k⁻¹
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
  have hωg : 0 < hbOmega ω g C := hbOmega_pos hω hC.le g
  have hkg : k * g ≤ hbOmega ω g C := by
    rw [hbOmega_def]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg ω]
  have hg_div : g / hbOmega ω g C ≤ k⁻¹ :=
    (div_le_iff₀ hωg).mpr ((le_inv_mul_iff₀ hk_pos).mpr (by linarith [hkg]))
  have hgc_nonneg : 0 ≤ hbCoupling ω g C := by
    rw [hbCoupling_def]; positivity
  rw [Real.norm_of_nonneg (div_nonneg hgc_nonneg hωg.le), hbCoupling_def, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hg_div (Real.sqrt_nonneg _)

/-- For `0 < ω` and `0 < C`, the scalar energy shift `ħ g̃² / ω(g)` converges to `ħ / (4 C)` as
`g → +∞`. -/
theorem tendsto_hbar_mul_hbCoupling_sq_div_hbOmega_pos_C {ω C : ℝ} (hω : 0 < ω) (hC : 0 < C)
    (hbar : ℝ) :
    Tendsto (fun g : ℝ ↦ hbar * (hbCoupling ω g C) ^ 2 / hbOmega ω g C)
      atTop (𝓝 (hbar / (4 * C))) := by
  have hsq_lim : Tendsto (fun g : ℝ ↦ ω / g ^ 2 + 4 * C) atTop (𝓝 (4 * C)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))).add_const
        (4 * C)
  have hlim : Tendsto (fun g : ℝ ↦ hbar * (ω / g ^ 2 + 4 * C)⁻¹) atTop (𝓝 (hbar / (4 * C))) := by
    simpa only [div_eq_mul_inv] using (hsq_lim.inv₀ (by positivity)).const_mul hbar
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with g hg
  have hωg : 0 < hbOmega ω g C := hbOmega_pos hω hC.le g
  have hden : ω ^ 2 + 4 * C * ω * g ^ 2 ≠ 0 := by positivity
  rw [hbCoupling_def, mul_pow, Real.sq_sqrt (div_pos hω hωg).le,
    show hbar * (g ^ 2 * (ω / hbOmega ω g C)) / hbOmega ω g C =
      hbar * g ^ 2 * ω / hbOmega ω g C ^ 2 by ring, hbOmega_sq hω hC.le g]
  field_simp [hg, hω.ne', hden]

/-! ### 2. Strong-Coupling Shifted Hamiltonians and Eq. `(eq:approx1)` (`C = 0`) -/

/-- Strong-coupling shifted Rabi Hamiltonian `H(ω, ω, g, C) + ħ g̃² / ω(g)` from eqs. `(4)`
and `(5)`. -/
def strongCouplingShiftedH (hbar ω g C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  (rabiModelH hbar ω g C).subScalar (-((hbar * (hbCoupling ω g C) ^ 2 / hbOmega ω g C : ℝ) : ℂ))

/-- Strong-coupling `C = 0` limiting Hamiltonian `U(g/ω) [ħ ω (a†a + 1/2)] U(g/ω)*` from
eq. `(4)`. -/
def approx1ModelH (hbar ω g : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω))
    (((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp)

/-- Composite strong-coupling unitary `U_{A²} U(g̃ / ω(g))` from eq. `(5)`. -/
def strongCouplingUnitary (ω g C : ℝ) : RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert :=
  (rabiDisplacementUnitary (hbCoupling ω g C / hbOmega ω g C)).trans
    (hopfieldBogoliubovUnitary ω g C)

/-- Strong-coupling `C > 0` approximating Hamiltonian
`U_{A²} U(g̃/ω(g)) [ħ ω(g) (a†a + 1/2) - (ħ ω / 2) σₓ] U(g̃/ω(g))* U_{A²}*` from eq. `(5)`. -/
def approx2ModelH (hbar ω g C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  LinearPMap.unitaryConj (strongCouplingUnitary ω g C)
    (((-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
      (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberHalfOp))

/-- Zero-point-energy shifted Hamiltonian `H(ω, ω, g, C) + ħ g̃² / ω(g) - ħ ω(g) / 2` isolating
the low-energy doublet as `g → +∞`. -/
def strongCouplingZeroPointShiftedH (hbar ω g C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  (strongCouplingShiftedH hbar ω g C).subScalar ((hbar * hbOmega ω g C / 2 : ℝ) : ℂ)

/-- Zero-point-energy shifted approximating Hamiltonian `approx2ModelH hbar ω g C - ħ ω(g) / 2`. -/
def approx2ZeroPointShiftedH (hbar ω g C : ℝ) : RabiHilbert →ₗ.[ℂ] RabiHilbert :=
  (approx2ModelH hbar ω g C).subScalar ((hbar * hbOmega ω g C / 2 : ℝ) : ℂ)

theorem strongCouplingShiftedH_def (hbar ω g C : ℝ) : strongCouplingShiftedH hbar ω g C =
    (rabiModelH hbar ω g C).subScalar
      (-((hbar * (hbCoupling ω g C) ^ 2 / hbOmega ω g C : ℝ) : ℂ)) := by rfl

theorem approx1ModelH_def (hbar ω g : ℝ) : approx1ModelH hbar ω g =
    LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω))
      (((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp) := by rfl

theorem strongCouplingUnitary_def (ω g C : ℝ) : strongCouplingUnitary ω g C =
    (rabiDisplacementUnitary (hbCoupling ω g C / hbOmega ω g C)).trans
      (hopfieldBogoliubovUnitary ω g C) := by rfl

@[simp] theorem strongCouplingUnitary_apply (ω g C : ℝ) (ψ : RabiHilbert) :
    strongCouplingUnitary ω g C ψ = hopfieldBogoliubovUnitary ω g C
      (rabiDisplacementUnitary (hbCoupling ω g C / hbOmega ω g C) ψ) := by rfl

@[simp] theorem strongCouplingUnitary_symm_apply (ω g C : ℝ) (ψ : RabiHilbert) :
    (strongCouplingUnitary ω g C).symm ψ =
      (rabiDisplacementUnitary (hbCoupling ω g C / hbOmega ω g C)).symm
        ((hopfieldBogoliubovUnitary ω g C).symm ψ) := by rfl

theorem approx2ModelH_def (hbar ω g C : ℝ) : approx2ModelH hbar ω g C =
    LinearPMap.unitaryConj (strongCouplingUnitary ω g C)
      (((-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberHalfOp)) := by rfl

theorem strongCouplingZeroPointShiftedH_def (hbar ω g C : ℝ) :
    strongCouplingZeroPointShiftedH hbar ω g C =
      (strongCouplingShiftedH hbar ω g C).subScalar ((hbar * hbOmega ω g C / 2 : ℝ) : ℂ) := by rfl

theorem approx2ZeroPointShiftedH_def (hbar ω g C : ℝ) : approx2ZeroPointShiftedH hbar ω g C =
    (approx2ModelH hbar ω g C).subScalar ((hbar * hbOmega ω g C / 2 : ℝ) : ℂ) := by rfl

theorem strongCouplingShiftedH_zero_C {ω : ℝ} (hω : 0 < ω) (hbar g : ℝ) :
    strongCouplingShiftedH hbar ω g 0 =
      (rabiModelH hbar ω g 0).subScalar (-((hbar * g ^ 2 / ω : ℝ) : ℂ)) := by
  rw [strongCouplingShiftedH_def, hbCoupling_zero_C hω, hbOmega_zero_C hω]

private lemma unitaryConj_trans_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U₁ U₂ : H ≃ₗᵢ[ℂ] H) (T : H →ₗ.[ℂ] H) :
    LinearPMap.unitaryConj (U₁.trans U₂).symm T =
      LinearPMap.unitaryConj U₁.symm (LinearPMap.unitaryConj U₂.symm T) := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext y; simp only [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply]
  · simp only [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.trans_apply]; rfl

private lemma unitaryConj_subScalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (T : H →ₗ.[ℂ] H) (c : ℂ) :
    LinearPMap.unitaryConj U (T.subScalar c) = (LinearPMap.unitaryConj U T).subScalar c := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext y; simp only [LinearPMap.mem_unitaryConj_domain_iff, LinearPMap.subScalar_domain]
  · simp only [LinearPMap.unitaryConj_apply, LinearPMap.subScalar_apply, map_sub, map_smul,
      LinearIsometryEquiv.apply_symm_apply]

/-- Exact unitary conjugation of `strongCouplingShiftedH` by `(strongCouplingUnitary ω g C).symm`
into the spin-displacement interaction perturbation of `ħ ω(g) (a† a + 1/2)`. -/
theorem unitaryConj_strongCouplingUnitary_symm_shiftedH {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    LinearPMap.unitaryConj (strongCouplingUnitary ω g C).symm
        (strongCouplingShiftedH hbar ω g C) =
      ((utInteractionOp hbar ω (hbCoupling ω g C / hbOmega ω g C) :
          RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberHalfOp) := by
  rw [strongCouplingShiftedH_def, strongCouplingUnitary_def, unitaryConj_trans_symm,
    unitaryConj_subScalar, rabiModelH_def, rabiHamiltonian_hb_trans hω hC hbar ω g]
  exact rabiHamiltonian_C_zero_eq_ut hh (hbOmega_pos hω hC g) ω (hbCoupling ω g C)

theorem isSelfAdjoint_strongCouplingShiftedH {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    IsSelfAdjoint (strongCouplingShiftedH hbar ω g C) := by
  rw [strongCouplingShiftedH_def, rabiModelH_def, ← Complex.ofReal_neg]
  exact LinearPMap.isSelfAdjoint_subScalar_ofReal (isSelfAdjoint_rabiHamiltonian hh hω hC ω g) _

theorem hasLowerBound_strongCouplingShiftedH {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    (strongCouplingShiftedH hbar ω g C).HasLowerBound
      (hbar * hbOmega ω g C / 2 - hbar * ω / 2) := by
  rw [strongCouplingShiftedH_def, rabiModelH_def, ← Complex.ofReal_neg]
  have hlb := hasLowerBound_subScalar_ofReal (hasLowerBound_rabiHamiltonian hh hω hC ω g)
    (c := -(hbar * (hbCoupling ω g C) ^ 2 / hbOmega ω g C))
  rwa [abs_of_pos (by positivity : 0 < hbar * ω / 2), sub_neg_eq_add, sub_add_cancel] at hlb

theorem hasCompactResolvent_strongCouplingShiftedH {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 ≤ C) (g : ℝ) :
    (strongCouplingShiftedH hbar ω g C).HasCompactResolvent := by
  rw [strongCouplingShiftedH_def, rabiModelH_def]
  exact hasCompactResolvent_subScalar (hasCompactResolvent_rabiHamiltonian hh hω hC ω g) _

/-- Weak-operator-topology (WOT) decay `utInteractionOp hbar ω_a α → 0` as `α → +∞`. -/
theorem tendsto_utInteractionOp_wot_zero (hbar ω_a : ℝ) (ψ φ : RabiHilbert) :
    Tendsto (fun α : ℝ ↦ ⟪ψ, utInteractionOp hbar ω_a α φ⟫_ℂ) atTop (𝓝 0) := by
  rw [show (fun α : ℝ ↦ ⟪ψ, utInteractionOp hbar ω_a α φ⟫_ℂ) = fun α : ℝ ↦
      -((hbar * ω_a / 2 : ℝ) : ℂ) * (⟪ψ.fst, bosonDisplacementOp (2 * α) φ.snd⟫_ℂ +
        ⟪ψ.snd, bosonDisplacementOp (-(2 * α)) φ.fst⟫_ℂ) from funext fun α ↦ by
      rw [utInteractionOp_apply, inner_smul_right, WithLp.prod_inner_apply]; rfl]
  have h1 := (tendsto_bosonDisplacementOp_wot_zero ψ.fst φ.snd).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 := (tendsto_bosonDisplacementOp_neg_wot_zero ψ.snd φ.fst).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  simpa only [Function.comp_def, id_eq, add_zero, mul_zero] using
    (h1.add h2).const_mul (-((hbar * ω_a / 2 : ℝ) : ℂ))

private lemma approx1_conj_hasLowerBound {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) (g : ℝ) :
    (LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω)).symm
      (strongCouplingShiftedH hbar ω g 0)).HasLowerBound 0 := by
  rw [LinearPMap.hasLowerBound_unitaryConj_iff]
  have h := hasLowerBound_strongCouplingShiftedH hh hω le_rfl g
  rwa [hbOmega_zero_C hω, sub_self] at h

/-- Conjugated norm-resolvent convergence for `C = 0` (`eq:approx1`) at any nonreal `z`. -/
theorem tendsto_norm_resolvent_conj_approx1 {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω)).symm
          (strongCouplingShiftedH hbar ω g 0)).resolvent z)
      atTop (𝓝 ((((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp).resolvent z)) := by
  have heq : ∀ g : ℝ,
      LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω)).symm
        (strongCouplingShiftedH hbar ω g 0) =
      ((utInteractionOp hbar ω (g / ω) : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp) := fun g ↦ by
    rw [strongCouplingShiftedH_zero_C hω, rabiModelH_def]
    exact rabiHamiltonian_C_zero_eq_ut hh hω ω g
  simp_rw [heq]
  exact tendsto_norm_resolvent_vadd_of_wot_zero
    (LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp (mul_pos hh hω).ne')
    (hasCompactResolvent_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
      hasCompactResolvent_rabiBosonNumberHalfOp (mul_pos hh hω).ne')
    (Eventually.of_forall fun g ↦ isSelfAdjoint_utInteractionOp hbar ω (g / ω))
    ⟨|hbar * ω / 2|, Eventually.of_forall fun g ↦ norm_utInteractionOp_le hbar ω (g / ω)⟩
    (fun ψ φ ↦ (tendsto_utInteractionOp_wot_zero hbar ω ψ φ).comp (tendsto_id.atTop_div_const hω))
    hz

/-- Conjugated norm-resolvent convergence for `C = 0` (`eq:approx1`) at any real `lam < 0`. -/
theorem tendsto_norm_resolvent_conj_approx1_ofReal {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω)).symm
          (strongCouplingShiftedH hbar ω g 0)).resolvent (lam : ℂ))
      atTop (𝓝 ((((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp).resolvent (lam : ℂ))) := by
  have hT_sa : ∀ g, IsSelfAdjoint (LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω)).symm
      (strongCouplingShiftedH hbar ω g 0)) := fun g ↦
    LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_strongCouplingShiftedH hh hω le_rfl g)
  have hT₀_sa := LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
    (mul_pos hh hω).ne'
  have hT₀_lb : (((hbar * ω : ℝ) : ℂ) • rabiBosonNumberHalfOp).HasLowerBound 0 :=
    (hasLowerBound_real_smul hasLowerBound_rabiBosonNumberHalfOp (mul_pos hh hω).le).mono
      (by positivity)
  exact tendsto_norm_resolvent_ofReal_of_hasLowerBound (Eventually.of_forall hT_sa) hT₀_sa
    (Eventually.of_forall (approx1_conj_hasLowerBound hh hω)) hT₀_lb
    (Eventually.of_forall fun g ↦ (hT_sa g).I_mem_resolventSet) hT₀_sa.I_mem_resolventSet
    (tendsto_norm_resolvent_conj_approx1 hh hω (by simp)) hlam

/-- Norm-resolvent difference bound under common unitary conjugation. -/
theorem tendsto_norm_resolvent_conj_diff
    (U : ℝ → RabiHilbert ≃ₗᵢ[ℂ] RabiHilbert) (A B : ℝ → RabiHilbert →ₗ.[ℂ] RabiHilbert) (z : ℂ)
    (hA : ∀ g, z ∈ (LinearPMap.unitaryConj (U g).symm (A g)).resolventSet)
    (hB : ∀ g, z ∈ (LinearPMap.unitaryConj (U g).symm (B g)).resolventSet)
    (hlim : Tendsto (fun g : ℝ ↦
        (LinearPMap.unitaryConj (U g).symm (A g)).resolvent z -
          (LinearPMap.unitaryConj (U g).symm (B g)).resolvent z)
      atTop (𝓝 0)) :
    Tendsto (fun g : ℝ ↦ ‖(A g).resolvent z - (B g).resolvent z‖) atTop (𝓝 0) := by
  have heq : (fun g : ℝ ↦ ‖(A g).resolvent z - (B g).resolvent z‖) = fun g : ℝ ↦
      ‖(LinearPMap.unitaryConj (U g).symm (A g)).resolvent z -
        (LinearPMap.unitaryConj (U g).symm (B g)).resolvent z‖ := by
    funext g
    have hdiff := norm_unitaryConj_resolvent_sub (U g) (hA g) (hB g)
    rwa [LinearPMap.unitaryConj_unitaryConj_symm, LinearPMap.unitaryConj_unitaryConj_symm] at hdiff
  rw [heq]; exact tendsto_zero_iff_norm_tendsto_zero.mp hlim

/-- Norm-resolvent approximation `(eq:approx1)` for `C = 0` at every nonreal `z`:
`‖(H_Rabi(g) + ħ g² / ω - z)⁻¹ - (U(g/ω) [ħ ω (a†a + 1/2)] U(g/ω)* - z)⁻¹‖ → 0` as `g → ∞`. -/
theorem tendsto_norm_resolvent_diff_approx1 {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun g : ℝ ↦
        ‖(strongCouplingShiftedH hbar ω g 0).resolvent z - (approx1ModelH hbar ω g).resolvent z‖)
      atTop (𝓝 0) := by
  have hz_im : RCLike.im z ≠ 0 := by simpa using hz
  refine tendsto_norm_resolvent_conj_diff (fun g ↦ rabiDisplacementUnitary (g / ω))
    (fun g ↦ strongCouplingShiftedH hbar ω g 0) (approx1ModelH hbar ω) z
    (fun g ↦ (LinearPMap.isSelfAdjoint_unitaryConj
      (isSelfAdjoint_strongCouplingShiftedH hh hω le_rfl g)).mem_resolventSet_of_im_ne_zero hz_im)
    (fun g ↦ by
      rw [approx1ModelH_def, LinearPMap.unitaryConj_symm_unitaryConj]
      exact (LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
        (mul_pos hh hω).ne').mem_resolventSet_of_im_ne_zero hz_im)
    (by
      simp only [approx1ModelH_def, LinearPMap.unitaryConj_symm_unitaryConj]
      exact tendsto_sub_nhds_zero_iff.mpr (tendsto_norm_resolvent_conj_approx1 hh hω hz))

/-- Norm-resolvent approximation `(eq:approx1)` for `C = 0` at every real `lam < 0`. -/
theorem tendsto_norm_resolvent_diff_approx1_ofReal {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun g : ℝ ↦
        ‖(strongCouplingShiftedH hbar ω g 0).resolvent (lam : ℂ) -
          (approx1ModelH hbar ω g).resolvent (lam : ℂ)‖)
      atTop (𝓝 0) :=
  tendsto_norm_resolvent_conj_diff (fun g ↦ rabiDisplacementUnitary (g / ω))
    (fun g ↦ strongCouplingShiftedH hbar ω g 0) (approx1ModelH hbar ω) (lam : ℂ)
    (fun g ↦ (approx1_conj_hasLowerBound hh hω g).ofReal_mem_resolventSet
      (LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_strongCouplingShiftedH hh hω le_rfl g))
      hlam)
    (fun g ↦ by
      rw [approx1ModelH_def, LinearPMap.unitaryConj_symm_unitaryConj]
      exact ((hasLowerBound_real_smul hasLowerBound_rabiBosonNumberHalfOp
        (mul_pos hh hω).le).mono (by positivity)).ofReal_mem_resolventSet
        (LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp (mul_pos hh hω).ne')
        hlam)
    (by
      simp only [approx1ModelH_def, LinearPMap.unitaryConj_symm_unitaryConj]
      exact tendsto_sub_nhds_zero_iff.mpr (tendsto_norm_resolvent_conj_approx1_ofReal hh hω hlam))

/-! ### 3. Unshifted Eq. `(eq:approx2)` (`C > 0`, `g → ∞`) -/

private lemma re_inner_sub_smul_self_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x u : H) (z : ℂ) {γ : ℝ} (hge : γ * ‖x‖ ^ 2 ≤ Complex.re ⟪x, u⟫_ℂ) :
    (γ - z.re) * ‖x‖ ^ 2 ≤ Complex.re ⟪x, u - z • x⟫_ℂ := by
  have hzx : Complex.re (z * ⟪x, x⟫_ℂ) = z.re * ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [inner_sub_right, inner_smul_right, Complex.sub_re, hzx]; nlinarith

private lemma mul_norm_le_norm_smul_sub_of_hasLowerBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} {γ : ℝ} (hA_lb : A.HasLowerBound γ)
    (z : ℂ) (x : A.domain) : (γ - z.re) * ‖(x : H)‖ ≤ ‖z • (x : H) - A x‖ := by
  by_cases hx : (x : H) = 0
  · simp [hx]
  · refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hx)
    have hlb := hA_lb.le_re_inner x; rw [RCLike.re_eq_complex_re] at hlb
    have hin := re_inner_sub_smul_self_ge (x : H) (A x) z hlb
    have hnorm : Complex.re ⟪(x : H), A x - z • (x : H)⟫_ℂ ≤
        ‖(x : H)‖ * ‖z • (x : H) - A x‖ :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev]))
    nlinarith [sq ‖(x : H)‖]

private lemma tendsto_resolvent_zero_of_tendsto_lowerBound {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι} {T : ι → H →ₗ.[ℂ] H}
    {γ : ι → ℝ} (hT_sa : ∀ᶠ i in l, IsSelfAdjoint (T i))
    (hT_lb : ∀ᶠ i in l, (T i).HasLowerBound (γ i))
    (hγ_top : Tendsto γ l atTop) (z : ℂ) :
    Tendsto (fun i ↦ (T i).resolvent z) l (𝓝 0) := by
  have hinv : Tendsto (fun i ↦ (γ i - z.re)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_sub_const_right hγ_top z.re)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
  filter_upwards [hT_sa, hT_lb, hγ_top.eventually_gt_atTop z.re] with i hi_sa hi_lb hi_gt
  exact hi_sa.norm_resolvent_le_of_norm_le (sub_pos.mpr hi_gt)
    (mul_norm_le_norm_smul_sub_of_hasLowerBound hi_lb z)

private lemma isSelfAdjoint_neg_half_hbar_omega_sigmaX (hbar ω : ℝ) :
    IsSelfAdjoint (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp) := by
  rw [← Complex.ofReal_neg]; exact IsSelfAdjoint.smul (Complex.conj_ofReal _) isSelfAdjoint_sigmaXOp

private lemma norm_neg_half_hbar_omega_sigmaX_le {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω) :
    ‖-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp‖ ≤ hbar * ω / 2 := by
  rw [← utInteractionOp_zero hbar ω]
  exact (norm_utInteractionOp_le hbar ω 0).trans_eq (abs_of_pos (by positivity))

private lemma isSelfAdjoint_approx2ModelH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (hC : 0 ≤ C) (g : ℝ) : IsSelfAdjoint (approx2ModelH hbar ω g C) := by
  rw [approx2ModelH_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_vadd
    (B := -((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp)
    (LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
      (mul_pos hh (hbOmega_pos hω hC g)).ne')
    (isSelfAdjoint_neg_half_hbar_omega_sigmaX hbar ω))

private lemma hasLowerBound_approx2ModelH {hbar ω C : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (hC : 0 ≤ C) (g : ℝ) :
    (approx2ModelH hbar ω g C).HasLowerBound (hbar * hbOmega ω g C / 2 - hbar * ω / 2) := by
  rw [approx2ModelH_def, LinearPMap.hasLowerBound_unitaryConj_iff,
    ← LinearPMap.add_toPMap_top_eq_vadd]
  have hbos : (((hbar * hbOmega ω g C : ℝ) : ℂ) • rabiBosonNumberHalfOp).HasLowerBound
      (hbar * hbOmega ω g C / 2) := by
    have h1 := hasLowerBound_real_smul hasLowerBound_rabiBosonNumberHalfOp
      (mul_pos hh (hbOmega_pos hω hC g)).le
    rwa [show hbar * hbOmega ω g C * (1 / 2) = hbar * hbOmega ω g C / 2 by ring] at h1
  exact (hbos.add_bounded (-((hbar * ω / 2 : ℝ) : ℂ) • sigmaXOp)).mono
    (sub_le_sub_left (norm_neg_half_hbar_omega_sigmaX_le hh hω) _)

/-- Unshifted literal Eq. `(eq:approx2)`: for `C > 0`, the resolvent of `strongCouplingShiftedH`
tends to `0` in operator norm at every `z : ℂ` as `g → +∞`. -/
theorem tendsto_norm_resolvent_strongCouplingShiftedH_zero_pos_C {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) (z : ℂ) :
    Tendsto (fun g : ℝ ↦ (strongCouplingShiftedH hbar ω g C).resolvent z) atTop (𝓝 0) :=
  tendsto_resolvent_zero_of_tendsto_lowerBound
    (Eventually.of_forall fun g ↦ isSelfAdjoint_strongCouplingShiftedH hh hω hC.le g)
    (Eventually.of_forall fun g ↦ hasLowerBound_strongCouplingShiftedH hh hω hC.le g)
    (tendsto_atTop_sub_const_right
      ((tendsto_hbar_mul_hbOmega_atTop hh hω hC).atTop_div_const two_pos) (hbar * ω / 2)) z

/-- Unshifted literal Eq. `(eq:approx2)`: for `C > 0`, the resolvent of `approx2ModelH` tends to
`0` in operator norm at every `z : ℂ` as `g → +∞`. -/
theorem tendsto_norm_resolvent_approx2ModelH_zero_pos_C {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) (z : ℂ) :
    Tendsto (fun g : ℝ ↦ (approx2ModelH hbar ω g C).resolvent z) atTop (𝓝 0) :=
  tendsto_resolvent_zero_of_tendsto_lowerBound
    (Eventually.of_forall fun g ↦ isSelfAdjoint_approx2ModelH hh hω hC.le g)
    (Eventually.of_forall fun g ↦ hasLowerBound_approx2ModelH hh hω hC.le g)
    (tendsto_atTop_sub_const_right
      ((tendsto_hbar_mul_hbOmega_atTop hh hω hC).atTop_div_const two_pos) (hbar * ω / 2)) z

/-- Unshifted norm-resolvent difference `(eq:approx2)` for `C > 0` at any `z : ℂ`. -/
theorem tendsto_norm_resolvent_diff_approx2 {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) (z : ℂ) :
    Tendsto (fun g : ℝ ↦
        ‖(strongCouplingShiftedH hbar ω g C).resolvent z -
          (approx2ModelH hbar ω g C).resolvent z‖)
      atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using
    ((tendsto_norm_resolvent_strongCouplingShiftedH_zero_pos_C hh hω hC z).sub
      (tendsto_norm_resolvent_approx2ModelH_zero_pos_C hh hω hC z)).norm

/-- Unshifted norm-resolvent difference `(eq:approx2)` for `C > 0` at any real `lam : ℝ`. -/
theorem tendsto_norm_resolvent_diff_approx2_ofReal {hbar ω C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω) (hC : 0 < C) (lam : ℝ) :
    Tendsto (fun g : ℝ ↦
        ‖(strongCouplingShiftedH hbar ω g C).resolvent (lam : ℂ) -
          (approx2ModelH hbar ω g C).resolvent (lam : ℂ)‖)
      atTop (𝓝 0) :=
  tendsto_norm_resolvent_diff_approx2 hh hω hC (lam : ℂ)

end Papers.arxiv_2209_04546

end
