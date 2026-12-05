module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.BootstrapEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Riccati Inequalities and Slab Lifespan Bounds (`arXiv:2212.11072v2`)

Integral Riccati inequalities on $[0, T]$ (`\eqref{q-ineq}`), rational blow-up comparison bounds,
slab lifespan bounds for Theorem 1.1 across all $x_0 \in \mathbb{R}$, and derivative-smallness-free
lifespan bounds for Remark 1.3 in `arXiv:2212.11072v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.riccatiQuadConst`, `Papers.arxiv_2212_11072.riccatiSmallErrorConst`,
  `Papers.arxiv_2212_11072.riccatiPerturbErrorConst`,
  `Papers.arxiv_2212_11072.riccatiQ_integral_ineq_on_slab`,
  `Papers.arxiv_2212_11072.riccatiY_integral_ineq_on_slab`: integral Riccati inequalities.
- `Papers.arxiv_2212_11072.blowUpThreshold`, `Papers.arxiv_2212_11072.blowUpEps0`,
  `Papers.arxiv_2212_11072.blowUpLifespanConst`, `Papers.arxiv_2212_11072.riccatiInitGap`,
  `Papers.arxiv_2212_11072.riccatiQ_blowup_slab_bound`,
  `Papers.arxiv_2212_11072.riccatiY_blowup_slab_bound`,
  `Papers.arxiv_2212_11072.slab_horizon_lt_of_perturbedInit`: Theorem 1.1 slab lifespan bounds.
- `Papers.arxiv_2212_11072.smallRiemannBlowUpThreshold`,
  `Papers.arxiv_2212_11072.smallRiemannLifespanConst`,
  `Papers.arxiv_2212_11072.slab_horizon_lt_of_small_riemann_init`,
  `Papers.arxiv_2212_11072.not_remark_small_riemann_literal_sign`: Remark 1.3 bounds and
  statement-discrepancy counterexample.

## Source correspondence

`main.tex` (`arXiv:2212.11072v2`), lines 156–203 and 1445–1492.

## Formalization notes

- Remark 1.3 (`main.tex`, `v2` lines 187–203): the displayed
  conditions $r_x(0, 0) > -K^*$ or $s_x(0, 0) > -K^*$ with $C / (r_x(0, 0) - K^*)$ or
  $C / (s_x(0, 0) - K^*)$ fail on $(u, v) = (1, 0)$ with `canonicalDamping`
  (`not_remark_small_riemann_literal_sign`); the reversed inequalities hold
  (`slab_horizon_lt_of_small_riemann_init`).
-/

public section
noncomputable section
namespace Papers.arxiv_2212_11072
open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Quadratic Coefficient and Linear Damping-Error Constants -/

section RiccatiConstants
/-- Lower-bound constant for the Riccati quadratic coefficient on $u \in [1/2, 2]$. -/
def riccatiQuadConst (γ Ca : ℝ) : ℝ :=
  (dampingFactorBound γ Ca)⁻¹ * ((γ + 1) / 4) *
    min ((1 / 2 : ℝ) ^ ((γ - 3) / 4)) ((2 : ℝ) ^ ((γ - 3) / 4))
/-- Defining equation for `riccatiQuadConst`. -/
theorem riccatiQuadConst_def (γ Ca : ℝ) : riccatiQuadConst γ Ca = (dampingFactorBound γ Ca)⁻¹ *
    ((γ + 1) / 4) * min ((1 / 2 : ℝ) ^ ((γ - 3) / 4)) ((2 : ℝ) ^ ((γ - 3) / 4)) := by rfl
/-- Strict positivity of `riccatiQuadConst γ Ca` for $\gamma > 1$. -/
theorem riccatiQuadConst_pos {γ : ℝ} (hγ : 1 < γ) (Ca : ℝ) : 0 < riccatiQuadConst γ Ca := by
  rw [riccatiQuadConst_def]
  exact mul_pos (mul_pos (inv_pos.mpr (dampingFactorBound_pos γ Ca))
    (div_pos (by linarith) (by norm_num)))
    (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
/-- Pointwise lower bound `riccatiQuadConst γ Ca ≤ A⁻¹ * ((γ + 1) / 4) * u ^ ((γ - 3) / 4)`. -/
theorem riccatiQuadConst_le_inv_mul_rpow {γ Ca A u : ℝ} (hγ : 1 < γ)
    (hu : u ∈ Icc (1 / 2 : ℝ) 2) (hA0 : 0 < A) (hA : A ≤ dampingFactorBound γ Ca) :
    riccatiQuadConst γ Ca ≤ A⁻¹ * ((γ + 1) / 4) * u ^ ((γ - 3) / 4) := by
  rw [riccatiQuadConst_def]
  have hrpow : min ((1 / 2 : ℝ) ^ ((γ - 3) / 4)) ((2 : ℝ) ^ ((γ - 3) / 4)) ≤
      u ^ ((γ - 3) / 4) := by
    rcases le_or_gt 0 ((γ - 3) / 4) with hexp | hexp
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hu.1 hexp)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hu.1) hu.2 hexp.le)
  have hmin_nn : 0 ≤ min ((1 / 2 : ℝ) ^ ((γ - 3) / 4)) ((2 : ℝ) ^ ((γ - 3) / 4)) :=
    (lt_min (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)).le
  exact mul_le_mul (mul_le_mul_of_nonneg_right (inv_anti₀ hA0 hA) (by linarith)) hrpow hmin_nn
    (mul_nonneg (inv_nonneg.mpr hA0.le) (by linarith))
/-- Constant depending only on $(\gamma, C_a)$ bounding the linear/boundary damping error. -/
def riccatiSmallErrorConst (γ Ca : ℝ) : ℝ :=
  dampingFactorBound γ Ca * riemannBoundConst γ Ca *
    ((max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4)) * smallRiemannLipConst γ) *
      ((5 / 2) * max Ca 0 * (max Ca 0 / 2 + 2) + max Ca 0) + 5 * max Ca 0 + 1)
/-- Defining equation for `riccatiSmallErrorConst`. -/
theorem riccatiSmallErrorConst_def (γ Ca : ℝ) :
    riccatiSmallErrorConst γ Ca = dampingFactorBound γ Ca * riemannBoundConst γ Ca *
      ((max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4)) * smallRiemannLipConst γ) *
        ((5 / 2) * max Ca 0 * (max Ca 0 / 2 + 2) + max Ca 0) + 5 * max Ca 0 + 1) := by rfl
/-- Strict positivity of `riccatiSmallErrorConst γ Ca`. -/
theorem riccatiSmallErrorConst_pos (γ Ca : ℝ) : 0 < riccatiSmallErrorConst γ Ca := by
  rw [riccatiSmallErrorConst_def]
  have hθ : 0 ≤ max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4)) *
      smallRiemannLipConst γ :=
    mul_nonneg ((Real.rpow_pos_of_pos (by norm_num) _).le.trans (le_max_left _ _))
      (smallRiemannLipConst_pos γ).le
  have hCa : 0 ≤ max Ca 0 := le_max_right Ca 0
  exact mul_pos (mul_pos (dampingFactorBound_pos γ Ca) (riemannBoundConst_pos γ Ca)) (by positivity)
end RiccatiConstants

/-! ### 2. Integral Riccati Inequalities on $[0, T]$ -/

section IntegralRiccatiInequalities
private lemma continuousOn_deriv_halfSpace_space {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ a p.1 y) p.2) (Ici 0 ×ˢ univ) := by
  refine ((ha.continuousOn_fderivWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
    le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have hmap : MapsTo (fun y : ℝ ↦ (p.1, y)) univ (Ici (0 : ℝ) ×ˢ univ) := fun _ _ ↦ ⟨hp.1, trivial⟩
  have hslice := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt hmap
  change HasDerivWithinAt (fun y ↦ a p.1 y) _ univ p.2 at hslice
  exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma continuousOn_derivWithin_halfSpace_time {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ a s p.2) (Ici 0) p.1) (Ici 0 ×ˢ univ) := by
  refine ((ha.continuousOn_fderivWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
    le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have hmap : MapsTo (fun s : ℝ ↦ (s, p.2)) (Ici 0) (Ici (0 : ℝ) ×ˢ univ) :=
    fun _ hs ↦ ⟨hs, trivial⟩
  have hslice := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.1
    ((hasDerivWithinAt_id p.1 (Ici 0)).prodMk (hasDerivWithinAt_const p.1 (Ici 0) p.2)) hmap
  change HasDerivWithinAt (fun s ↦ a s p.2) _ (Ici 0) p.1 at hslice
  exact hslice.derivWithin (uniqueDiffOn_Ici 0 p.1 hp.1)

private lemma integral_le_const_mul_of_le {t K B : ℝ} {f D : ℝ → ℝ} (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hf : ContinuousOn f (uIcc 0 t)) (hD : ContinuousOn D (uIcc 0 t))
    (hD_int : (∫ τ in (0 : ℝ)..t, D τ) ≤ B) (hle : ∀ τ ∈ Icc 0 t, f τ ≤ K * D τ) :
    (∫ τ in (0 : ℝ)..t, f τ) ≤ K * B := by
  have hmono := intervalIntegral.integral_mono_on ht (hf.intervalIntegrable (μ := volume))
    ((hD.const_mul K).intervalIntegrable (μ := volume)) hle
  change (∫ τ in (0 : ℝ)..t, f τ) ≤ ∫ τ in (0 : ℝ)..t, K * D τ at hmono
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hD_int hK)

private lemma riccati_integral_ineq_along_curve {γ Ca T x₀ t Φ₀ sign : ℝ}
    {a u v : ℝ → ℝ → ℝ} {a₁ a₂ u₀ v₀ Φ A F : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T)
    (hΦ₀_nn : 0 ≤ Φ₀) (hsign : |sign| = 1) (hΦ_cont : ContinuousOn Φ (Icc 0 T)) (hΦ0 : Φ 0 = x₀)
    (hA_def : ∀ τ, A τ = Real.exp (∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2))
    (hA_on : ContinuousOn A (Icc 0 T)) (hF_cont : ContinuousOn F (Icc 0 T))
    (heq : F t = F 0 + (1 / 2) * (∫ τ in (0 : ℝ)..t,
        derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ * thetaAux γ (u τ (Φ τ))) -
      (1 / 2) * (A t * a t (Φ t) * thetaAux γ (u t (Φ t)) - a 0 x₀ * thetaAux γ (u 0 x₀)) -
      (∫ τ in (0 : ℝ)..t, A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
        Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
        (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))) -
      ∫ τ in (0 : ℝ)..t, (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (F τ) ^ 2)
    (hdw_eq : 0 < T → ∀ τ ∈ Icc 0 T, derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ =
      A τ * (a τ (Φ τ) ^ 2 / 2 + derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ +
        sign * (lagrangianSoundSpeed γ (u τ (Φ τ)) * deriv (fun z ↦ a τ z) (Φ τ))))
    (hdamp_int : ∀ s ∈ Icc 0 T, (∫ τ in (0 : ℝ)..s, (|a τ (Φ τ)| +
      |derivWithin (fun r ↦ a r (Φ τ)) (Ici 0) τ| + |deriv (fun z ↦ a τ z) (Φ τ)|)) ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca)
    (hstate : ∀ τ ∈ Icc 0 T, lagrangianSoundSpeed γ (u τ (Φ τ)) ≤ 2 * lagrangianSoundSpeed γ 1 ∧
      u τ (Φ τ) ∈ Icc (1 / 2 : ℝ) 2 ∧
      |u τ (Φ τ) - 1| ≤ smallRiemannLipConst γ * (riemannBoundConst γ Ca * Φ₀) ∧
      |riemannR γ (u τ (Φ τ)) (v τ (Φ τ))| + |riemannS γ (u τ (Φ τ)) (v τ (Φ τ))| ≤
        riemannBoundConst γ Ca * Φ₀) :
    F t ≤ F 0 + riccatiSmallErrorConst γ Ca * Φ₀ -
      riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (F τ) ^ 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [intervalIntegral.integral_same, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (riccatiSmallErrorConst_pos γ Ca).le hΦ₀_nn)
  have hcl := hsol.isClassicalEulerDampedSolOn; have hsub : Icc 0 t ⊆ Icc 0 T :=
    Icc_subset_Icc_right ht.2
  have huIcc : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact hsub
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1
  have hp_half : MapsTo (fun s ↦ (s, Φ s)) (Icc 0 T) (Ici 0 ×ˢ univ) := fun _ hs ↦ ⟨hs.1, trivial⟩
  have hp_slab : MapsTo (fun s : ℝ ↦ (s, Φ s)) (Icc 0 T) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  have ha_on : ContinuousOn (fun τ ↦ a τ (Φ τ)) (Icc 0 T) :=
    ha_c1.continuousOn.comp (continuousOn_id.prodMk hΦ_cont) hp_half
  have hat_on := (continuousOn_derivWithin_halfSpace_time ha_c1).comp
    (continuousOn_id.prodMk hΦ_cont) hp_half
  have hax_on := (continuousOn_deriv_halfSpace_space ha_c1).comp
    (continuousOn_id.prodMk hΦ_cont) hp_half
  let D : ℝ → ℝ := fun τ ↦
    |a τ (Φ τ)| + |derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ| + |deriv (fun z ↦ a τ z) (Φ τ)|
  have hD_on : ContinuousOn D (Icc 0 T) := (ha_on.abs.add hat_on.abs).add hax_on.abs
  have hD_int_t : (∫ τ in (0 : ℝ)..t, D τ) ≤ 5 * Ca := by
    have hb := hdamp_int t ht; rw [lagrangianSoundSpeed_one] at hb; linarith
  have hA_pos : ∀ τ, 0 < A τ := fun τ ↦ by rw [hA_def τ]; exact Real.exp_pos _
  have hA_le : ∀ τ ∈ Icc 0 T, A τ ≤ dampingFactorBound γ Ca := fun τ hτ ↦ by
    rw [hA_def τ, dampingFactorBound_def]; refine Real.exp_le_exp.mpr ?_
    have huτ : uIcc 0 τ ⊆ Icc 0 T := by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2
    exact (integral_le_const_mul_of_le (K := 1 / 2) hτ.1 (by norm_num)
      ((ha_on.div_const 2).mono huτ) (hD_on.mono huτ) (hdamp_int τ hτ) fun σ _ ↦ by
        dsimp only [Pi.div_apply, D]; linarith [le_abs_self (a σ (Φ σ)),
          abs_nonneg (derivWithin (fun s ↦ a s (Φ σ)) (Ici 0) σ),
          abs_nonneg (deriv (fun z ↦ a σ z) (Φ σ))]).trans_eq (by ring)
  have hu_on : ContinuousOn (fun τ ↦ u τ (Φ τ)) (Icc 0 T) :=
    hcl.contDiffOn_u.continuousOn.comp (continuousOn_id.prodMk hΦ_cont) hp_slab
  have hv_on : ContinuousOn (fun τ ↦ v τ (Φ τ)) (Icc 0 T) :=
    hcl.contDiffOn_v.continuousOn.comp (continuousOn_id.prodMk hΦ_cont) hp_slab
  have hθ_on := (contDiffOn_thetaAux γ).continuousOn.comp hu_on fun τ hτ ↦ hcl.u_pos hτ (Φ τ)
  have hc_on := (contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_on
    fun τ hτ ↦ hcl.u_pos hτ (Φ τ)
  have hdw_on : ContinuousOn
      (fun τ ↦ derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ) (Icc 0 T) :=
    (hA_on.mul ((((ha_on.pow 2).div_const 2).add hat_on).add
      ((hc_on.mul hax_on).const_mul sign))).congr (hdw_eq (ht_pos.trans_le ht.2))
  let Cθ : ℝ := max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4))
  let Mθ : ℝ := Cθ * smallRiemannLipConst γ
  let BA : ℝ := dampingFactorBound γ Ca; let CR : ℝ := riemannBoundConst γ Ca
  have hCθ_pos : 0 < Cθ := (Real.rpow_pos_of_pos (by norm_num) _).trans_le (le_max_left _ _)
  have hMθ_pos : 0 < Mθ := mul_pos hCθ_pos (smallRiemannLipConst_pos γ)
  have hBA_pos : 0 < BA := dampingFactorBound_pos γ Ca
  have hCR_pos : 0 < CR := riemannBoundConst_pos γ Ca
  have hθ_bound : ∀ τ ∈ Icc 0 T, |thetaAux γ (u τ (Φ τ))| ≤ Mθ * CR * Φ₀ := fun τ hτ ↦
    ((abs_thetaAux_le_mul_abs_sub_one_on_Icc (by norm_num) (by norm_num) (by norm_num)
      (hstate τ hτ).2.1).trans (mul_le_mul_of_nonneg_left (hstate τ hτ).2.2.1
      hCθ_pos.le)).trans_eq (by dsimp only [Mθ]; ring)
  have hterm1 : (1 / 2) * (∫ τ in (0 : ℝ)..t,
      derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ * thetaAux γ (u τ (Φ τ))) ≤
      (1 / 2) * (BA * (Ca / 2 + 2) * Mθ * CR * Φ₀) * (5 * Ca) := by
    have hCa_nn := ha.ca_nonneg
    have hint := integral_le_const_mul_of_le ht.1 (by positivity)
      ((hdw_on.mul hθ_on).mono huIcc) (hD_on.mono huIcc) hD_int_t
      (K := BA * (Ca / 2 + 2) * Mθ * CR * Φ₀) fun τ hτ ↦ by
        have hτT := hsub hτ; have ha_abs := abs_damping_le_of_isSeparatedDampingBound ha hτT.1 (Φ τ)
        have hc_hi : lagrangianSoundSpeed γ (u τ (Φ τ)) ≤ 2 := by
          have hc2 := (hstate τ hτT).1; rwa [lagrangianSoundSpeed_one, mul_one] at hc2
        have htri := (abs_add_le
          (a τ (Φ τ) ^ 2 / 2 + derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ)
          (sign * (lagrangianSoundSpeed γ (u τ (Φ τ)) * deriv (fun z ↦ a τ z) (Φ τ)))).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_of_nonneg (div_nonneg (sq_nonneg (a τ (Φ τ))) two_pos.le), abs_mul, hsign, one_mul,
          abs_mul, abs_of_nonneg (lagrangianSoundSpeed_nonneg (hcl.u_pos hτT (Φ τ)).le)] at htri
        have hbr : |a τ (Φ τ) ^ 2 / 2 + derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ +
            sign * (lagrangianSoundSpeed γ (u τ (Φ τ)) * deriv (fun z ↦ a τ z) (Φ τ))| ≤
            (Ca / 2 + 2) * D τ := by
          dsimp only [D]; nlinarith [sq_abs (a τ (Φ τ)),
            mul_le_mul_of_nonneg_right ha_abs (abs_nonneg (a τ (Φ τ))), abs_nonneg (a τ (Φ τ)),
            abs_nonneg (derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ),
            abs_nonneg (deriv (fun z ↦ a τ z) (Φ τ))]
        have hdw_b : |derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ| ≤
            BA * ((Ca / 2 + 2) * D τ) := by
          rw [hdw_eq (ht_pos.trans_le ht.2) τ hτT, abs_mul, abs_of_pos (hA_pos τ)]
          exact mul_le_mul (hA_le τ hτT) hbr (abs_nonneg _) hBA_pos.le
        exact ((le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul hdw_b (hθ_bound τ hτT) (abs_nonneg _) (by positivity)))).trans_eq (by ring)
    change (∫ τ in (0 : ℝ)..t, derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ *
      thetaAux γ (u τ (Φ τ))) ≤ BA * (Ca / 2 + 2) * Mθ * CR * Φ₀ * (5 * Ca) at hint
    linarith
  have hterm2 : -(1 / 2) * (A t * a t (Φ t) * thetaAux γ (u t (Φ t)) -
      a 0 x₀ * thetaAux γ (u 0 x₀)) ≤ BA * Ca * Mθ * CR * Φ₀ := by
    have hCa_nn := ha.ca_nonneg; have hBA_ge1 : 1 ≤ BA := one_le_dampingFactorBound γ hCa_nn
    have hb_t : |A t * a t (Φ t) * thetaAux γ (u t (Φ t))| ≤ BA * Ca * (Mθ * CR * Φ₀) := by
      rw [abs_mul, abs_mul, abs_of_pos (hA_pos t)]
      exact mul_le_mul (mul_le_mul (hA_le t ht)
        (abs_damping_le_of_isSeparatedDampingBound ha ht.1 (Φ t)) (abs_nonneg _) hBA_pos.le)
        (hθ_bound t ht) (abs_nonneg _) (mul_nonneg hBA_pos.le hCa_nn)
    have hb_0 : |a 0 x₀ * thetaAux γ (u 0 x₀)| ≤ Ca * (Mθ * CR * Φ₀) := by
      rw [abs_mul]; have hθ0 := hθ_bound 0 ⟨le_rfl, hcl.nonneg⟩; rw [hΦ0] at hθ0
      exact mul_le_mul (abs_damping_le_of_isSeparatedDampingBound ha le_rfl x₀) hθ0
        (abs_nonneg _) hCa_nn
    have hprod_nn : 0 ≤ Ca * (Mθ * CR * Φ₀) := by positivity
    nlinarith [neg_abs_le (A t * a t (Φ t) * thetaAux γ (u t (Φ t))),
      le_abs_self (a 0 x₀ * thetaAux γ (u 0 x₀))]
  have hterm3 : -(∫ τ in (0 : ℝ)..t, A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
      Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
      (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))) ≤
      BA * CR * Φ₀ * (5 * Ca) := by
    rw [← intervalIntegral.integral_neg]
    have hrs_on : ContinuousOn
        (fun τ ↦ riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))
        (Icc 0 T) := by
      rw [funext fun τ ↦ riemannR_add_riemannS γ (u τ (Φ τ)) (v τ (Φ τ))]; exact hv_on.const_mul 2
    exact integral_le_const_mul_of_le ht.1 (by positivity)
      (((((hA_on.mul (hax_on.div_const 2)).mul
        (Real.continuous_sqrt.comp_continuousOn hc_on)).mul hrs_on).neg).mono huIcc)
      (hD_on.mono huIcc) hD_int_t (K := BA * CR * Φ₀) fun τ hτ ↦ by
        have hτT := hsub hτ
        have hc_hi : lagrangianSoundSpeed γ (u τ (Φ τ)) ≤ 2 := by
          have hc2 := (hstate τ hτT).1; rwa [lagrangianSoundSpeed_one, mul_one] at hc2
        have hsqrt_le : Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
        have hax_le : |deriv (fun z ↦ a τ z) (Φ τ) / 2| ≤ D τ / 2 := by
          rw [abs_div, abs_two]; dsimp only [D]
          linarith [abs_nonneg (a τ (Φ τ)), abs_nonneg (derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ)]
        have hle := neg_le_abs (A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
          (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ))))
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hA_pos τ),
          abs_of_nonneg (Real.sqrt_nonneg _)] at hle
        exact (hle.trans (mul_le_mul (mul_le_mul (mul_le_mul (hA_le τ hτT) hax_le (abs_nonneg _)
          hBA_pos.le) hsqrt_le (Real.sqrt_nonneg _) (by positivity))
          ((abs_add_le _ _).trans (hstate τ hτT).2.2.2) (abs_nonneg _)
          (by positivity))).trans_eq (by ring)
  have hquad : riccatiQuadConst γ Ca * (∫ τ in (0 : ℝ)..t, (F τ) ^ 2) ≤
      ∫ τ in (0 : ℝ)..t, (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (F τ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hq_rhs : ContinuousOn
        (fun τ ↦ (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (F τ) ^ 2) (uIcc 0 t) :=
      ((((hA_on.inv₀ fun τ _ ↦ (hA_pos τ).ne').mul continuousOn_const).mul
        (hu_on.rpow_const fun τ hτ ↦ Or.inl (hcl.u_pos hτ (Φ τ)).ne')).mul
        (hF_cont.pow 2)).mono huIcc
    exact intervalIntegral.integral_mono_on ht.1
      (((hF_cont.pow 2).const_mul (riccatiQuadConst γ Ca)).mono huIcc).intervalIntegrable
      hq_rhs.intervalIntegrable fun τ hτ ↦ mul_le_mul_of_nonneg_right
        (riccatiQuadConst_le_inv_mul_rpow hγ (hstate τ (hsub hτ)).2.1 (hA_pos τ)
          (hA_le τ (hsub hτ))) (sq_nonneg _)
  have herr_sum : (1 / 2) * (BA * (Ca / 2 + 2) * Mθ * CR * Φ₀) * (5 * Ca) +
      BA * Ca * Mθ * CR * Φ₀ + BA * CR * Φ₀ * (5 * Ca) ≤ riccatiSmallErrorConst γ Ca * Φ₀ := by
    rw [riccatiSmallErrorConst_def, max_eq_left ha.ca_nonneg]; dsimp only [BA, CR, Mθ, Cθ]
    have hnn : 0 ≤ dampingFactorBound γ Ca * riemannBoundConst γ Ca * Φ₀ := by positivity
    linarith
  linarith

/-- Integral Riccati inequality for `riccatiQ` on $[0, T]$ under small $\Phi_{+, x_0}(0)$. -/
theorem riccatiQ_integral_ineq_of_small_riemann_init {γ Ca T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ u₀ v₀ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (hx₀ : 0 ≤ x₀)
    (hinit : riemannPhiPlus γ u v x₀ 0 ≤ smallInitRiemannDelta γ Ca) :
    ∀ t ∈ Icc 0 T, riccatiQ γ a u v x₀ t ≤
      riccatiQ γ a u v x₀ 0 + riccatiSmallErrorConst γ Ca * riemannPhiPlus γ u v x₀ 0 -
        riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (riccatiQ γ a u v x₀ τ) ^ 2 := fun t ht ↦ by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have ha_on := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
  have hboot := bootstrap_estimates_slab_plus_of_small_riemann_init hγ ha hsol hx₀ hinit
  refine riccati_integral_ineq_along_curve (sign := 1) hγ ha hsol ht
    (riemannPhiPlus_nonneg γ u v x₀ 0) abs_one (continuousOn_charCurvePlus hsol h0 x₀)
    (charCurvePlus_self γ u le_rfl x₀) (fun τ ↦ dampingFactorPlus_def γ a u τ 0 x₀)
    (fun s hs ↦ (hasDerivWithinAt_dampingFactorPlus hsol ha_on h0 hs x₀).continuousWithinAt)
    (continuousOn_riccatiQ hγ hsol ha_on x₀) (riccatiQ_eq hγ hsol ha.boundedC1HalfSpace ht x₀)
    (fun hT τ hτ ↦ by
      rw [derivWithin_dampingFactorPlus_mul_damping hsol ha.boundedC1HalfSpace hT hτ x₀, one_mul])
    (fun s hs ↦ integral_damping_derivs_charCurvePlus_le ha hsol (fun σ hσ y hy ↦ by
      linarith [(hboot σ hσ y hy).1, lagrangianSoundSpeed_pos (γ := γ) one_pos]) hs) fun τ hτ ↦ ?_
  have hb := hboot τ hτ (charCurvePlus γ u 0 x₀ τ) (mem_exteriorDomainPlus_iff.mpr le_rfl)
  exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2⟩

/-- Integral Riccati inequality for `riccatiY` on $[0, T]$ under small $\Phi_{-, x_0}(0)$. -/
theorem riccatiY_integral_ineq_of_small_riemann_init {γ Ca T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ u₀ v₀ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (hx₀ : x₀ ≤ 0)
    (hinit : riemannPhiMinus γ u v x₀ 0 ≤ smallInitRiemannDelta γ Ca) :
    ∀ t ∈ Icc 0 T, riccatiY γ a u v x₀ t ≤
      riccatiY γ a u v x₀ 0 + riccatiSmallErrorConst γ Ca * riemannPhiMinus γ u v x₀ 0 -
        riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (riccatiY γ a u v x₀ τ) ^ 2 := fun t ht ↦ by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have ha_on := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
  have hboot := bootstrap_estimates_slab_minus_of_small_riemann_init hγ ha hsol hx₀ hinit
  refine riccati_integral_ineq_along_curve (sign := -1) hγ ha hsol ht
    (riemannPhiMinus_nonneg γ u v x₀ 0) (by norm_num) (continuousOn_charCurveMinus hsol h0 x₀)
    (charCurveMinus_self γ u le_rfl x₀) (fun τ ↦ dampingFactorMinus_def γ a u τ 0 x₀)
    (fun s hs ↦ (hasDerivWithinAt_dampingFactorMinus hsol ha_on h0 hs x₀).continuousWithinAt)
    (continuousOn_riccatiY hγ hsol ha_on x₀) (riccatiY_eq hγ hsol ha.boundedC1HalfSpace ht x₀)
    (fun hT τ hτ ↦ by
      rw [derivWithin_dampingFactorMinus_mul_damping hsol ha.boundedC1HalfSpace hT hτ x₀]; ring)
    (fun s hs ↦ integral_damping_derivs_charCurveMinus_le ha hsol (fun σ hσ y hy ↦ by
      linarith [(hboot σ hσ y hy).1, lagrangianSoundSpeed_pos (γ := γ) one_pos]) hs) fun τ hτ ↦ ?_
  have hb := hboot τ hτ (charCurveMinus γ u 0 x₀ τ) (mem_exteriorDomainMinus_iff.mpr le_rfl)
  exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2⟩

/-- Constant $K^*(\gamma, C_a, \|\varphi\|_{L^\infty}, \|\psi\|_{L^\infty})$ in `\eqref{q-ineq}`. -/
def riccatiPerturbErrorConst (γ Ca m₁ m₂ : ℝ) : ℝ :=
  riccatiSmallErrorConst γ Ca * initRiemannConst γ m₁ m₂
/-- Defining equation for `riccatiPerturbErrorConst`. -/
theorem riccatiPerturbErrorConst_def (γ Ca m₁ m₂ : ℝ) :
    riccatiPerturbErrorConst γ Ca m₁ m₂ = riccatiSmallErrorConst γ Ca * initRiemannConst γ m₁ m₂ :=
  by rfl
/-- Strict positivity of `riccatiPerturbErrorConst` for nonnegative $L^\infty$ bounds. -/
theorem riccatiPerturbErrorConst_pos (γ Ca : ℝ) {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    0 < riccatiPerturbErrorConst γ Ca m₁ m₂ :=
  mul_pos (riccatiSmallErrorConst_pos γ Ca) (initRiemannConst_pos γ h₁ h₂)

private lemma bootstrapEps0_le_initPerturbEps0_of_nonneg {γ Ca m₁ m₂ : ℝ}
    (hγ : 1 < γ) (hCa : 0 ≤ Ca) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    bootstrapEps0 γ Ca m₁ m₂ ≤ initPerturbEps0 γ m₁ m₂ := by
  rw [bootstrapEps0_def, initPerturbEps0_def]
  have hC_ge1 := one_le_riemannBoundConst γ hCa; have hI_pos := initRiemannConst_pos γ h₁ h₂
  exact min_le_min_left _ (div_le_div_of_nonneg_left (smallRiemannDelta_pos hγ).le hI_pos
    (by nlinarith))

private lemma perturbed_riccati_ineq_aux {γ Ca ε m₁ m₂ Φ₀ T : ℝ} {F : ℝ → ℝ}
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hε : ε ≤ bootstrapEps0 γ Ca m₁ m₂)
    (hΦ₀ : Φ₀ ≤ initRiemannConst γ m₁ m₂ * ε)
    (hsmall : Φ₀ ≤ smallInitRiemannDelta γ Ca → ∀ t ∈ Icc 0 T,
      F t ≤ F 0 + riccatiSmallErrorConst γ Ca * Φ₀ -
        riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (F τ) ^ 2) :
    ∀ t ∈ Icc 0 T, F t ≤ F 0 + riccatiPerturbErrorConst γ Ca m₁ m₂ * ε -
      riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (F τ) ^ 2 := fun t ht ↦ by
  have hC_pos := riemannBoundConst_pos γ Ca; have hI_pos := initRiemannConst_pos γ h₁ h₂
  have hδ : Φ₀ ≤ smallInitRiemannDelta γ Ca := by
    rw [smallInitRiemannDelta_def]; rw [bootstrapEps0_def] at hε
    exact hΦ₀.trans ((mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hI_pos.le).trans_eq
      (by field_simp [hI_pos.ne', hC_pos.ne']))
  rw [riccatiPerturbErrorConst_def, mul_assoc]
  linarith [hsmall hδ t ht, mul_le_mul_of_nonneg_left hΦ₀ (riccatiSmallErrorConst_pos γ Ca).le]

/-- Integral Riccati inequality `\eqref{q-ineq}` for `riccatiQ` on $[0, T]$ ($x_0 \ge 0$). -/
theorem riccatiQ_integral_ineq_on_slab {γ Ca ε T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    (hx₀ : 0 ≤ x₀) : ∀ t ∈ Icc 0 T, riccatiQ γ a u v x₀ t ≤ riccatiQ γ a u v x₀ 0 +
      riccatiPerturbErrorConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε -
        riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (riccatiQ γ a u v x₀ τ) ^ 2 :=
  perturbed_riccati_ineq_aux (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ) hε
    (riemannPhiPlus_zero_le_of_perturbedInit hγ hφ hψ hε0
      (hε.trans (bootstrapEps0_le_initPerturbEps0_of_nonneg hγ ha.ca_nonneg
        (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ)))
      (funext hu.isClassicalEulerDampedSolOn.init_u)
      (funext hu.isClassicalEulerDampedSolOn.init_v) x₀)
    (riccatiQ_integral_ineq_of_small_riemann_init hγ ha hu hx₀)

/-- Integral Riccati inequality for `riccatiY` on $[0, T]$ ($x_0 \le 0$). -/
theorem riccatiY_integral_ineq_on_slab {γ Ca ε T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    (hx₀ : x₀ ≤ 0) : ∀ t ∈ Icc 0 T, riccatiY γ a u v x₀ t ≤ riccatiY γ a u v x₀ 0 +
      riccatiPerturbErrorConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε -
        riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (riccatiY γ a u v x₀ τ) ^ 2 :=
  perturbed_riccati_ineq_aux (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ) hε
    (riemannPhiMinus_zero_le_of_perturbedInit hγ hφ hψ hε0
      (hε.trans (bootstrapEps0_le_initPerturbEps0_of_nonneg hγ ha.ca_nonneg
        (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ)))
      (funext hu.isClassicalEulerDampedSolOn.init_u)
      (funext hu.isClassicalEulerDampedSolOn.init_v) x₀)
    (riccatiY_integral_ineq_of_small_riemann_init hγ ha hu hx₀)
end IntegralRiccatiInequalities

/-! ### 3. Compressive Slope Threshold, Rational Comparison, and Slab Lifespan Bounds -/

section PerturbedSlabBlowUp
/-- Base slope offset $K_0(\gamma, C_a, \|\varphi\|_{C^1}, \|\psi\|_{L^\infty}) > 0$. -/
def blowUpBaseSlope (γ Ca m₁ m₂ : ℝ) : ℝ :=
  2 * max m₁ 0 + 2 * riccatiPerturbErrorConst γ Ca (max m₁ 0) (max m₂ 0)
/-- Compressive slope threshold $K = 2 K_0 > 0$ in Theorem 1.1 (`\eqref{KK}`). -/
def blowUpThreshold (γ Ca m₁ m₂ : ℝ) : ℝ := 2 * blowUpBaseSlope γ Ca m₁ m₂
/-- Smallness threshold $\varepsilon_0(\gamma, C_a, \|\varphi\|_{C^1}, \|\psi\|_{L^\infty})$. -/
def blowUpEps0 (γ Ca m₁ m₂ : ℝ) : ℝ := bootstrapEps0 γ Ca m₁ m₂
/-- Slab lifespan constant $C(\gamma, C_a, \|\varphi\|_{C^1}, \|\psi\|_{L^\infty}) > 0$. -/
def blowUpLifespanConst (γ Ca m₁ m₂ : ℝ) : ℝ :=
  2 / (riccatiQuadConst γ Ca * blowUpBaseSlope γ Ca m₁ m₂)
/-- Net negative initial Riccati forcing amplitude $A = \frac{1}{2} \varepsilon (K - K_0)$. -/
def riccatiInitGap (γ Ca m₁ m₂ ε K : ℝ) : ℝ := (1 / 2) * ε * (K - blowUpBaseSlope γ Ca m₁ m₂)
/-- Defining equation for `blowUpBaseSlope`. -/
theorem blowUpBaseSlope_def (γ Ca m₁ m₂ : ℝ) : blowUpBaseSlope γ Ca m₁ m₂ =
    2 * max m₁ 0 + 2 * riccatiPerturbErrorConst γ Ca (max m₁ 0) (max m₂ 0) := by rfl
/-- Defining equation for `blowUpThreshold`. -/
theorem blowUpThreshold_def (γ Ca m₁ m₂ : ℝ) :
    blowUpThreshold γ Ca m₁ m₂ = 2 * blowUpBaseSlope γ Ca m₁ m₂ := by rfl
/-- Defining equation for `blowUpEps0`. -/
theorem blowUpEps0_def (γ Ca m₁ m₂ : ℝ) : blowUpEps0 γ Ca m₁ m₂ = bootstrapEps0 γ Ca m₁ m₂ := by rfl
/-- Defining equation for `blowUpLifespanConst`. -/
theorem blowUpLifespanConst_def (γ Ca m₁ m₂ : ℝ) :
    blowUpLifespanConst γ Ca m₁ m₂ = 2 / (riccatiQuadConst γ Ca * blowUpBaseSlope γ Ca m₁ m₂) := by
  rfl
/-- Defining equation for `riccatiInitGap`. -/
theorem riccatiInitGap_def (γ Ca m₁ m₂ ε K : ℝ) :
    riccatiInitGap γ Ca m₁ m₂ ε K = (1 / 2) * ε * (K - blowUpBaseSlope γ Ca m₁ m₂) := by rfl
/-- Strict positivity of `blowUpBaseSlope` for all real inputs. -/
theorem blowUpBaseSlope_pos (γ Ca m₁ m₂ : ℝ) : 0 < blowUpBaseSlope γ Ca m₁ m₂ := by
  rw [blowUpBaseSlope_def]
  linarith [le_max_right m₁ 0, riccatiPerturbErrorConst_pos γ Ca (le_max_right m₁ 0)
    (le_max_right m₂ 0)]
/-- Strict positivity of `blowUpThreshold` for all real inputs. -/
theorem blowUpThreshold_pos (γ Ca m₁ m₂ : ℝ) : 0 < blowUpThreshold γ Ca m₁ m₂ := by
  rw [blowUpThreshold_def]; exact mul_pos two_pos (blowUpBaseSlope_pos γ Ca m₁ m₂)
/-- Strict positivity of `blowUpEps0` for $\gamma > 1$ and nonnegative norm bounds. -/
theorem blowUpEps0_pos {γ m₁ m₂ : ℝ} (hγ : 1 < γ) (Ca : ℝ) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    0 < blowUpEps0 γ Ca m₁ m₂ := bootstrapEps0_pos hγ Ca h₁ h₂
/-- Monotonicity bound `blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤
bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ)`. -/
theorem blowUpEps0_le_bootstrapEps0 {γ : ℝ} (hγ : 1 < γ) (Ca : ℝ) (φ ψ : ℝ → ℝ) :
    blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤
      bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ) := by
  rw [blowUpEps0_def, bootstrapEps0_def, bootstrapEps0_def]
  have hφ_le : linfRealNorm φ ≤ c1RealNorm φ := by
    rw [c1RealNorm_eq_linfRealNorm_add]; exact le_add_of_nonneg_right (linfRealNorm_nonneg _)
  refine min_le_min (div_le_div_of_nonneg_left zero_le_one
    (by have := linfRealNorm_nonneg φ; positivity) (by linarith)) ?_
  have hI_pos := initRiemannConst_pos γ (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ)
  have hC_pos := riemannBoundConst_pos γ Ca
  have hI_le : initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) ≤
      initRiemannConst γ (c1RealNorm φ) (linfRealNorm ψ) := by
    rw [initRiemannConst_def, initRiemannConst_def]
    have hpow : 0 ≤ 2 * (2 : ℝ) ^ ((γ + 1) / 2) := by positivity
    nlinarith
  exact div_le_div_of_nonneg_left (smallRiemannDelta_pos hγ).le (mul_pos hC_pos hI_pos)
    (mul_le_mul_of_nonneg_left hI_le hC_pos.le)
/-- Strict positivity of `blowUpLifespanConst` for $\gamma > 1$. -/
theorem blowUpLifespanConst_pos {γ : ℝ} (hγ : 1 < γ) (Ca m₁ m₂ : ℝ) :
    0 < blowUpLifespanConst γ Ca m₁ m₂ := by
  rw [blowUpLifespanConst_def]
  exact div_pos two_pos (mul_pos (riccatiQuadConst_pos hγ Ca) (blowUpBaseSlope_pos γ Ca m₁ m₂))
/-- Strict positivity of `riccatiInitGap` when $\varepsilon > 0$ and
$K \ge \mathrm{blowUpThreshold}$. -/
theorem riccatiInitGap_pos {γ Ca m₁ m₂ ε K : ℝ} (hε0 : 0 < ε)
    (hK : blowUpThreshold γ Ca m₁ m₂ ≤ K) : 0 < riccatiInitGap γ Ca m₁ m₂ ε K := by
  rw [riccatiInitGap_def]; rw [blowUpThreshold_def] at hK
  have hK0 := blowUpBaseSlope_pos γ Ca m₁ m₂
  exact mul_pos (mul_pos (by norm_num) hε0) (by linarith)

private lemma deriv_riemann_perturbedInit {γ ε x₀ : ℝ} {φ ψ : ℝ → ℝ} (hγ : 1 < γ)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hu_pos : 0 < perturbedInitU ε φ x₀) :
    deriv (fun y ↦ riemannS γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y)) x₀ =
        ε * (deriv ψ x₀ - lagrangianSoundSpeed γ (perturbedInitU ε φ x₀) * deriv φ x₀) ∧
      deriv (fun y ↦ riemannR γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y)) x₀ =
        ε * (deriv ψ x₀ + lagrangianSoundSpeed γ (perturbedInitU ε φ x₀) * deriv φ x₀) := by
  have hd_u : HasDerivAt (perturbedInitU ε φ) (ε * deriv φ x₀) x₀ := by
    rw [funext (perturbedInitU_def ε φ)]
    exact ((hφ.differentiable x₀).hasDerivAt.const_mul ε).const_add 1
  have hd_v : HasDerivAt (perturbedInitV ε ψ) (ε * deriv ψ x₀) x₀ := by
    rw [funext (perturbedInitV_def ε ψ)]; exact (hψ.differentiable x₀).hasDerivAt.const_mul ε
  have hd_η := (hasDerivAt_lagrangianEnthalpyAux hγ hu_pos).comp x₀ hd_u
  have hd_s := ((hd_v.add hd_η).sub_const (2 / (γ - 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ riemannS_def γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y))
  have hd_r := ((hd_v.sub hd_η).add_const (2 / (γ - 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ riemannR_def γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y))
  rw [hd_s.deriv, hd_r.deriv]; exact ⟨by ring, by ring⟩

private lemma riccati_zero_add_error_le_neg_initGap {γ Ca ε K x₀ : ℝ} {φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (hCa : 0 ≤ Ca) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    Real.sqrt (lagrangianSoundSpeed γ (perturbedInitU ε φ x₀)) *
        deriv (fun y ↦ riemannS γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y)) x₀ +
        riccatiPerturbErrorConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ≤
      -riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K ∧
    Real.sqrt (lagrangianSoundSpeed γ (perturbedInitU ε φ x₀)) *
        deriv (fun y ↦ riemannR γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y)) x₀ +
        riccatiPerturbErrorConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ≤
      -riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K := by
  have hε_init := (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)).trans
    (bootstrapEps0_le_initPerturbEps0_of_nonneg hγ hCa
      (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ))
  have hu_pos : 0 < perturbedInitU ε φ x₀ := lt_of_lt_of_le (by norm_num)
    (perturbedInitU_bounds_of_le_initPerturbEps0 hγ hφ hψ hε0 hε_init x₀).1
  have hc_b := lagrangianSoundSpeed_perturbedInitU_bounds hγ hφ hψ hε0 hε_init x₀
  rw [lagrangianSoundSpeed_one, mul_one] at hc_b
  have hsqrt_lo : (1 / 2 : ℝ) ≤ Real.sqrt (lagrangianSoundSpeed γ (perturbedInitU ε φ x₀)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hφ_le : linfRealNorm φ ≤ c1RealNorm φ := by
    rw [c1RealNorm_eq_linfRealNorm_add]; exact le_add_of_nonneg_right (linfRealNorm_nonneg _)
  have herr_mono : riccatiPerturbErrorConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) ≤
      riccatiPerturbErrorConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) := by
    rw [riccatiPerturbErrorConst_def, riccatiPerturbErrorConst_def, initRiemannConst_def,
      initRiemannConst_def]
    refine mul_le_mul_of_nonneg_left ?_ (riccatiSmallErrorConst_pos γ Ca).le
    have hpow : 0 ≤ 2 * (2 : ℝ) ^ ((γ + 1) / 2) := by positivity
    nlinarith
  have hbase_eq : blowUpBaseSlope γ Ca (c1RealNorm φ) (linfRealNorm ψ) =
      2 * c1RealNorm φ + 2 * riccatiPerturbErrorConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) := by
    rw [blowUpBaseSlope_def, max_eq_left (c1RealNorm_nonneg φ), max_eq_left (linfRealNorm_nonneg ψ)]
  have hK_ge_2φ : 2 * c1RealNorm φ ≤ K := by
    have herr_pos := riccatiPerturbErrorConst_pos γ Ca (c1RealNorm_nonneg φ) (linfRealNorm_nonneg ψ)
    rw [blowUpThreshold_def, hbase_eq] at hK; linarith [c1RealNorm_nonneg φ]
  have hcφ_abs : |lagrangianSoundSpeed γ (perturbedInitU ε φ x₀) * deriv φ x₀| ≤
      2 * c1RealNorm φ := by
    rw [abs_mul, abs_of_nonneg (by linarith [hc_b.1])]
    exact mul_le_mul hc_b.2 (hφ.abs_deriv_le_c1RealNorm x₀) (abs_nonneg _) zero_le_two
  obtain ⟨hds, hdr⟩ := deriv_riemann_perturbedInit hγ hφ hψ hu_pos
  rw [hds, hdr, riccatiInitGap_def, hbase_eq]
  have hstep (d : ℝ) (hd : |d| ≤ 2 * c1RealNorm φ) :
      Real.sqrt (lagrangianSoundSpeed γ (perturbedInitU ε φ x₀)) * (ε * (deriv ψ x₀ + d)) +
        riccatiPerturbErrorConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ≤
      -(1 / 2 * ε * (K - (2 * c1RealNorm φ +
        2 * riccatiPerturbErrorConst γ Ca (c1RealNorm φ) (linfRealNorm ψ)))) := by
    have hd' := abs_le.mp hd
    have h1 := (mul_le_mul_of_nonneg_left
      (by nlinarith : ε * (deriv ψ x₀ + d) ≤ -ε * (K - 2 * c1RealNorm φ))
      (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonpos_right hsqrt_lo (by nlinarith))
    nlinarith
  exact ⟨by simpa [sub_eq_add_neg] using hstep _ ((abs_neg _).trans_le hcφ_abs), hstep _ hcφ_abs⟩

private lemma riccati_blowup_slab_aux {γ Ca m₁ m₂ ε K T : ℝ} {F : ℝ → ℝ} (hγ : 1 < γ)
    (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T)) (hε0 : 0 < ε) (hK : blowUpThreshold γ Ca m₁ m₂ ≤ K)
    (hineq : ∀ t ∈ Icc 0 T, F t ≤ -riccatiInitGap γ Ca m₁ m₂ ε K -
      riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (F τ) ^ 2) :
    T < 2 / (riccatiQuadConst γ Ca * ε * (K - blowUpBaseSlope γ Ca m₁ m₂)) ∧
      T < blowUpLifespanConst γ Ca m₁ m₂ * ε⁻¹ ∧
      ∀ t ∈ Icc 0 T, 0 < 1 - riccatiInitGap γ Ca m₁ m₂ ε K * riccatiQuadConst γ Ca * t ∧
        riccatiInitGap γ Ca m₁ m₂ ε K /
          (1 - riccatiInitGap γ Ca m₁ m₂ ε K * riccatiQuadConst γ Ca * t) ≤ -F t := by
  have hB := riccatiQuadConst_pos hγ Ca; have hK0 := blowUpBaseSlope_pos γ Ca m₁ m₂
  have hcomp := riccati_integral_blowup_bound hT hF (riccatiInitGap_pos hε0 hK) hB hineq
  have hgap : blowUpBaseSlope γ Ca m₁ m₂ ≤ K - blowUpBaseSlope γ Ca m₁ m₂ := by
    rw [blowUpThreshold_def] at hK; linarith
  have hsharp : T < 2 / (riccatiQuadConst γ Ca * ε * (K - blowUpBaseSlope γ Ca m₁ m₂)) := by
    rw [lt_div_iff₀ (mul_pos (mul_pos hB hε0) (lt_of_lt_of_le hK0 hgap))]
    have hab := hcomp.1; rw [riccatiInitGap_def] at hab; linarith
  refine ⟨hsharp, hsharp.trans_le ?_, hcomp.2⟩
  rw [blowUpLifespanConst_def, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left zero_le_two (mul_pos (mul_pos hB hK0) hε0)
    ((by ring : riccatiQuadConst γ Ca * blowUpBaseSlope γ Ca m₁ m₂ * ε =
        riccatiQuadConst γ Ca * ε * blowUpBaseSlope γ Ca m₁ m₂).trans_le
      (mul_le_mul_of_nonneg_left hgap (mul_pos hB hε0).le))

/-- Rational blow-up comparison and slab lifespan bounds for `riccatiQ` ($x_0 \ge 0$). -/
theorem riccatiQ_blowup_slab_bound {γ Ca ε K T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hx₀ : 0 ≤ x₀)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    T < 2 / (riccatiQuadConst γ Ca * ε *
          (K - blowUpBaseSlope γ Ca (c1RealNorm φ) (linfRealNorm ψ))) ∧
      T < blowUpLifespanConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) * ε⁻¹ ∧
      ∀ t ∈ Icc 0 T, 0 < 1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
            riccatiQuadConst γ Ca * t ∧
          riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K /
            (1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
              riccatiQuadConst γ Ca * t) ≤ -riccatiQ γ a u v x₀ t := by
  have hcl := hu.isClassicalEulerDampedSolOn
  refine riccati_blowup_slab_aux hγ hcl.nonneg (continuousOn_riccatiQ hγ hu
    (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn x₀) hε0 hK fun t ht ↦ ?_
  have hineq := riccatiQ_integral_ineq_on_slab hγ ha hφ hψ hε0
    (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)) hu hx₀ t ht
  rw [riccatiQ_zero, funext hcl.init_u, funext hcl.init_v] at hineq
  linarith [(riccati_zero_add_error_le_neg_initGap hγ ha.ca_nonneg hφ hψ hK hψx hε0 hε).1]

/-- Rational blow-up comparison and slab lifespan bounds for `riccatiY` ($x_0 \le 0$). -/
theorem riccatiY_blowup_slab_bound {γ Ca ε K T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hx₀ : x₀ ≤ 0)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    T < 2 / (riccatiQuadConst γ Ca * ε *
          (K - blowUpBaseSlope γ Ca (c1RealNorm φ) (linfRealNorm ψ))) ∧
      T < blowUpLifespanConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) * ε⁻¹ ∧
      ∀ t ∈ Icc 0 T, 0 < 1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
            riccatiQuadConst γ Ca * t ∧
          riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K /
            (1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
              riccatiQuadConst γ Ca * t) ≤ -riccatiY γ a u v x₀ t := by
  have hcl := hu.isClassicalEulerDampedSolOn
  refine riccati_blowup_slab_aux hγ hcl.nonneg (continuousOn_riccatiY hγ hu
    (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn x₀) hε0 hK fun t ht ↦ ?_
  have hineq := riccatiY_integral_ineq_on_slab hγ ha hφ hψ hε0
    (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)) hu hx₀ t ht
  rw [riccatiY_zero, funext hcl.init_u, funext hcl.init_v] at hineq
  linarith [(riccati_zero_add_error_le_neg_initGap hγ ha.ca_nonneg hφ hψ hK hψx hε0 hε).2]

/-- Quantitative $K$-dependent slab lifespan bound (`main.tex` line 1473) on $\mathbb{R}$. -/
theorem slab_horizon_lt_sharp_of_perturbedInit {γ Ca ε K T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K) (hψx : deriv ψ x₀ ≤ -K)
    (hε0 : 0 < ε) (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    T < 2 / (riccatiQuadConst γ Ca * ε *
      (K - blowUpBaseSlope γ Ca (c1RealNorm φ) (linfRealNorm ψ))) := by
  rcases le_or_gt 0 x₀ with hx₀ | hx₀
  · exact (riccatiQ_blowup_slab_bound hγ ha hφ hψ hx₀ hK hψx hε0 hε hu).1
  · exact (riccatiY_blowup_slab_bound hγ ha hφ hψ hx₀.le hK hψx hε0 hε hu).1

/-- Slab lifespan upper bound $T < C \varepsilon^{-1}$ (Theorem 1.1) for all
$x_0 \in \mathbb{R}$. -/
theorem slab_horizon_lt_of_perturbedInit {γ Ca ε K T x₀ : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K) (hψx : deriv ψ x₀ ≤ -K)
    (hε0 : 0 < ε) (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ))
    (hu : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    T < blowUpLifespanConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) * ε⁻¹ := by
  rcases le_or_gt 0 x₀ with hx₀ | hx₀
  · exact (riccatiQ_blowup_slab_bound hγ ha hφ hψ hx₀ hK hψx hε0 hε hu).2.1
  · exact (riccatiY_blowup_slab_bound hγ ha hφ hψ hx₀.le hK hψx hε0 hε hu).2.1
end PerturbedSlabBlowUp

/-! ### 4. Remark 1.3: Lifespan Bounds Without Smallness of Initial Derivatives -/

section SmallRiemannBlowUp
/-- Compressive slope threshold $K^*(\gamma, C_a) > 0$ in Remark 1.3. -/
def smallRiemannBlowUpThreshold (γ Ca : ℝ) : ℝ :=
  2 * riccatiSmallErrorConst γ Ca * smallInitRiemannDelta γ Ca
/-- Lifespan numerator constant $C(\gamma, C_a) = 2 / C_{\mathrm{quad}}(\gamma, C_a) > 0$. -/
def smallRiemannLifespanConst (γ Ca : ℝ) : ℝ := 2 / riccatiQuadConst γ Ca
/-- Defining equation for `smallRiemannBlowUpThreshold`. -/
theorem smallRiemannBlowUpThreshold_def (γ Ca : ℝ) : smallRiemannBlowUpThreshold γ Ca =
    2 * riccatiSmallErrorConst γ Ca * smallInitRiemannDelta γ Ca := by rfl
/-- Defining equation for `smallRiemannLifespanConst`. -/
theorem smallRiemannLifespanConst_def (γ Ca : ℝ) :
    smallRiemannLifespanConst γ Ca = 2 / riccatiQuadConst γ Ca := by rfl
/-- Strict positivity of `smallRiemannBlowUpThreshold γ Ca` for $\gamma > 1$. -/
theorem smallRiemannBlowUpThreshold_pos {γ : ℝ} (hγ : 1 < γ) (Ca : ℝ) :
    0 < smallRiemannBlowUpThreshold γ Ca := by
  rw [smallRiemannBlowUpThreshold_def]
  exact mul_pos (mul_pos two_pos (riccatiSmallErrorConst_pos γ Ca))
    (smallInitRiemannDelta_pos hγ Ca)
/-- Strict positivity of `smallRiemannLifespanConst γ Ca` for $\gamma > 1$. -/
theorem smallRiemannLifespanConst_pos {γ : ℝ} (hγ : 1 < γ) (Ca : ℝ) :
    0 < smallRiemannLifespanConst γ Ca := by
  rw [smallRiemannLifespanConst_def]; exact div_pos two_pos (riccatiQuadConst_pos hγ Ca)

private lemma riemannPhiPlus_zero_le_riemannPhi_zero {γ T : ℝ} (hγ : 1 < γ) {a u v : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    riemannPhiPlus γ u v x₀ 0 ≤ riemannPhi γ u v 0 ∧
      riemannPhiMinus γ u v x₀ 0 ≤ riemannPhi γ u v 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  obtain ⟨M, _, hM⟩ := (isCompactlyEnclosedDiagSolOn_riemannField hγ hsol).isBoundedC1Slab
    |>.exists_bound
  have hbR := bddAbove_abs_image_of_forall_le fun x (_ : x ∈ (univ : Set ℝ)) ↦ by
    simpa only [riemannField_zero] using (hM 0 h0 x 0).1
  have hbS := bddAbove_abs_image_of_forall_le fun x (_ : x ∈ (univ : Set ℝ)) ↦ by
    simpa only [riemannField_one] using (hM 0 h0 x 1).1
  rw [riemannPhiPlus_zero, riemannPhiMinus_zero, riemannPhi_zero, ← setSupNorm_univ,
    ← setSupNorm_univ]
  exact ⟨add_le_add (setSupNorm_mono_set nonempty_Ici (subset_univ _) hbR)
      (setSupNorm_mono_set nonempty_Ici (subset_univ _) hbS),
    add_le_add (setSupNorm_mono_set nonempty_Iic (subset_univ _) hbR)
      (setSupNorm_mono_set nonempty_Iic (subset_univ _) hbS)⟩

private lemma small_riemann_horizon_aux {γ Ca T Φ₀ slope c₀ : ℝ} {F : ℝ → ℝ}
    (hγ : 1 < γ) (hT : 0 ≤ T) (hF_cont : ContinuousOn F (Icc 0 T))
    (hΦ₀ : Φ₀ ≤ smallInitRiemannDelta γ Ca) (hc₀ : lagrangianSoundSpeed γ 1 / 2 ≤ c₀)
    (hF0 : F 0 = Real.sqrt c₀ * slope) (hslope : slope < -smallRiemannBlowUpThreshold γ Ca)
    (hineq : ∀ t ∈ Icc 0 T, F t ≤ F 0 + riccatiSmallErrorConst γ Ca * Φ₀ -
      riccatiQuadConst γ Ca * ∫ τ in (0 : ℝ)..t, (F τ) ^ 2) :
    T < smallRiemannLifespanConst γ Ca / (-slope - smallRiemannBlowUpThreshold γ Ca) := by
  rw [lagrangianSoundSpeed_one] at hc₀
  have hsqrt0 : (1 / 2 : ℝ) ≤ Real.sqrt c₀ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hF0_le : F 0 ≤ (1 / 2) * slope := by
    rw [hF0]; exact mul_le_mul_of_nonpos_right hsqrt0
      (hslope.trans (neg_lt_zero.mpr (smallRiemannBlowUpThreshold_pos hγ Ca))).le
  have herr : riccatiSmallErrorConst γ Ca * Φ₀ ≤ (1 / 2) * smallRiemannBlowUpThreshold γ Ca := by
    rw [smallRiemannBlowUpThreshold_def]
    linarith [mul_le_mul_of_nonneg_left hΦ₀ (riccatiSmallErrorConst_pos γ Ca).le]
  have hden_pos : 0 < -slope - smallRiemannBlowUpThreshold γ Ca := by linarith
  have hB_pos := riccatiQuadConst_pos hγ Ca
  have hcomp := riccati_integral_blowup_bound hT hF_cont
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hden_pos) hB_pos fun t ht ↦ by linarith [hineq t ht]
  rw [smallRiemannLifespanConst_def, div_div, lt_div_iff₀ (mul_pos hB_pos hden_pos)]
  linarith [hcomp.1]

/-- Forward-wave case of Remark 1.3 (`main.tex` lines 187–203): $s_x(0, 0) < -K^*$. -/
theorem slab_horizon_lt_of_small_riemann_init_s {γ Ca T : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ u₀ v₀ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hinit : riemannPhi γ u v 0 ≤ smallInitRiemannDelta γ Ca)
    (hsx : deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 < -smallRiemannBlowUpThreshold γ Ca) :
    T < smallRiemannLifespanConst γ Ca /
      (-deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca) := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hinit_p := (riemannPhiPlus_zero_le_riemannPhi_zero hγ hsol 0).1.trans hinit
  have hboot0 := bootstrap_estimates_slab_plus_of_small_riemann_init hγ ha hsol le_rfl hinit_p
    0 ⟨le_rfl, hcl.nonneg⟩ 0
    (mem_exteriorDomainPlus_iff.mpr (by rw [charCurvePlus_self γ u le_rfl]))
  refine small_riemann_horizon_aux hγ hcl.nonneg (continuousOn_riccatiQ hγ hsol
    (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn 0) hinit_p hboot0.1 ?_ hsx
    (riccatiQ_integral_ineq_of_small_riemann_init hγ ha hsol le_rfl hinit_p)
  rw [riccatiQ_zero, funext hcl.init_u, funext hcl.init_v]

/-- Backward-wave case of Remark 1.3 (`main.tex` lines 187–203): $r_x(0, 0) < -K^*$. -/
theorem slab_horizon_lt_of_small_riemann_init_r {γ Ca T : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ u₀ v₀ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hinit : riemannPhi γ u v 0 ≤ smallInitRiemannDelta γ Ca)
    (hrx : deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 < -smallRiemannBlowUpThreshold γ Ca) :
    T < smallRiemannLifespanConst γ Ca /
      (-deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca) := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hinit_m := (riemannPhiPlus_zero_le_riemannPhi_zero hγ hsol 0).2.trans hinit
  have hboot0 := bootstrap_estimates_slab_minus_of_small_riemann_init hγ ha hsol le_rfl hinit_m
    0 ⟨le_rfl, hcl.nonneg⟩ 0
    (mem_exteriorDomainMinus_iff.mpr (by rw [charCurveMinus_self γ u le_rfl]))
  refine small_riemann_horizon_aux hγ hcl.nonneg (continuousOn_riccatiY hγ hsol
    (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn 0) hinit_m hboot0.1 ?_ hrx
    (riccatiY_integral_ineq_of_small_riemann_init hγ ha hsol le_rfl hinit_m)
  rw [riccatiY_zero, funext hcl.init_u, funext hcl.init_v]

/-- Combined disjunctive Remark 1.3 slab lifespan theorem (`main.tex` lines 187–203). -/
theorem slab_horizon_lt_of_small_riemann_init {γ Ca T : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ u₀ v₀ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hinit : riemannPhi γ u v 0 ≤ smallInitRiemannDelta γ Ca)
    (hslope : deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 < -smallRiemannBlowUpThreshold γ Ca ∨
      deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 < -smallRiemannBlowUpThreshold γ Ca) :
    (0 < -deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca ∧
      T < smallRiemannLifespanConst γ Ca /
        (-deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca)) ∨
    (0 < -deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca ∧
      T < smallRiemannLifespanConst γ Ca /
        (-deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca)) := by
  rcases hslope with hrx | hsx
  · exact Or.inl ⟨by linarith, slab_horizon_lt_of_small_riemann_init_r hγ ha hsol hinit hrx⟩
  · exact Or.inr ⟨by linarith, slab_horizon_lt_of_small_riemann_init_s hγ ha hsol hinit hsx⟩

/-- Genuine-carrier counterexample to the literal inequality direction in Remark 1.3 (`main.tex`
lines 193 and 199) on the global stationary solution $(u, v) = (1, 0)$ with `canonicalDamping`
(so $\Phi(0) = 0$, satisfying every smallness threshold $\delta > 0$). -/
theorem not_remark_small_riemann_literal_sign :
    ∃ (γ : ℝ) (a : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (Ca T : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      1 < γ ∧ IsSeparatedDampingBound a a₁ a₂ Ca ∧
      IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v ∧
      riemannPhi γ u v 0 = 0 ∧
      ∀ Kstar > 0, ∀ C > 0,
        (deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 > -Kstar ∧
          deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 > -Kstar) ∧
        ¬ (T ≤ C / (deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - Kstar) ∨
          T ≤ C / (deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 - Kstar)) := by
  refine ⟨2, canonicalDamping, canonicalDampingTime, canonicalDampingSpace, 3 + 2 * Real.pi, 1,
    fun _ ↦ 1, 0, fun _ _ ↦ 1, fun _ _ ↦ 0, by norm_num, isSeparatedDampingBound_canonicalDamping,
    isSeparatedVacuumEulerSolOn_const 2 canonicalDamping one_pos zero_le_one, ?_, ?_⟩
  · rw [riemannPhi_zero, linfRealNorm_def, linfRealNorm_def]
    simp [riemannR_one_zero, riemannS_one_zero]
  · intro Kstar hKstar C hC
    simp only [Pi.zero_apply, deriv_const]
    have hneg : C / (0 - Kstar) < 0 := div_neg_of_pos_of_neg hC (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    push Not; exact ⟨by linarith, by linarith⟩
end SmallRiemannBlowUp
end Papers.arxiv_2212_11072
