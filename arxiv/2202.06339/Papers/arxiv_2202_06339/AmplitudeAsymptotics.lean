module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Douglas Wright, "A simple model of
   radiating solitary waves", arXiv:2202.06339, https://arxiv.org/abs/2202.06339. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06339.DelayEquation
public import Papers.arxiv_2202_06339.ResolventPole

import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Long-Time Solitary-Wave Amplitude Asymptotics

This module formalizes the long-time radiation-damping asymptotics for the solitary-wave amplitude
`a(t)` in J. Douglas Wright, "A simple model of radiating solitary waves" (`arXiv:2202.06339v1`),
under standard Lean axioms:

1. **Flow linearity**: continuity of `modelAmp`, `ℝ`-linearity (`modelFlowLp_smul`,
   `modelFlowLp_add`), homogeneous scaling `a(t) = a₀ v_ω(t)` at `ψ₀ = 0`, and solution transfer
   `IsModelSolution.eq_modelAmp`.
2. **Resolvent residue and pole-subtracted transforms**: `resolvResidue`
   (`r_ω = (1 + Re K'_ω(-θ_ω))⁻¹`), simple-pole limit `(z + θ_ω) V_ω(z) → r_ω`, high-frequency
   bound `|r_ω - 1| ≤ 2 ‖K'_ω(-θ_ω)‖`, holomorphic extensions on `{Re(z) > -ρ/2}` of
   `subtractedResolv` (`W_ω`) and `regSubtractedResolv` (`B_ω`), and large-`|z|` limits
   `z W_ω(z) → 1 - r_ω` and `z² B_ω(z) → (-2 r_ω + 2) ρ + r_ω θ_ω` giving `O(|z|⁻²)` decay.
3. **Forcing transform and Bromwich inversion**: analyticity of `laplaceForcing` (`J_ω`) on
   `{Re(z) > -ρ}`, real-axis symmetry, `O(|z|⁻¹)` decay on `{Re(z) ≥ -ρ/2}`, and Bromwich
   half-plane inversion proving the radiation-damping decompositions for `ψ₀ = 0` and
   `e^{ρ|x|} ψ₀ ∈ L^∞(ℝ; ℂ)`.

## Source correspondence

- `simplestmodel.tex` (`arXiv:2202.06339v1`), Section 3:
  - Theorem 3.2 (, `\eqref{first}`, `\eqref{second}`, `lines 534–558`):
    `exists_pole_and_modelAmp_asymptotics`, `exists_modelAmp_zero_init_asymptotics`,
    `exists_modelAmp_asymptotics`, `exists_isModelSolution_asymptotics`.
  - Resolvent residue and `W_ω`, `B_ω` analysis (`lines 560–613`): `resolvResidue` through
    `exists_norm_regSubtractedResolv_le_div_norm_sq`, `exists_fundAmp_asymptotics_of_pole`, and
    `modelAmp_zero_init_eq_mul_fundAmp`.
  - Nonzero initial field `J_ω` analysis (`lines 615–629`):
    `exists_expSupNorm_forcingJ_le_div_abs_omega` through `exists_zero_amp_asymptotics_of_pole`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_06339

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Linearity, Scaling, and Superposition of `modelFlowLp` and `modelAmp` -/

/-- Continuity of the canonical solitary-wave amplitude trajectory `modelAmp` on `ℝ`. -/
theorem continuous_modelAmp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ) :
    Continuous (modelAmp q hq ω ψ₀ hψ₀ a₀) := by
  rw [funext (modelAmp_def q hq ω ψ₀ hψ₀ a₀)]
  exact continuous_snd.comp (continuous_modelFlowLp (hq.toLp q) ω (hψ₀.toLp ψ₀, a₀))

/-- Real homogeneity of the global Banach-space solution flow `modelFlowLp` in the initial state. -/
theorem modelFlowLp_smul (q : Lp ℝ 2 (volume : Measure ℝ)) (ω r : ℝ)
    (ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ) (t : ℝ) :
    modelFlowLp q ω (r • ic) t = r • modelFlowLp q ω ic t := by
  let γ : ℝ → Lp ℂ 2 (volume : Measure ℝ) × ℝ := fun s ↦ r • modelFlowLp q ω ic s
  have hderiv : ∀ s : ℝ, HasDerivAt γ (modelRHS q ω s (γ s)) s := fun s ↦
    ((hasDerivAt_modelFlowLp q ω ic s).const_smul r).congr_deriv
      (modelRHS_smul q ω s r (modelFlowLp q ω ic s)).symm
  rw [modelFlowLp_def]
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_modelRHS q ω)
    (lipschitz_modelRHS q ω) (by simp [γ]) hderiv t).symm

/-- Additivity of the global Banach-space solution flow `modelFlowLp` in the initial state. -/
theorem modelFlowLp_add (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ)
    (ic₁ ic₂ : Lp ℂ 2 (volume : Measure ℝ) × ℝ) (t : ℝ) :
    modelFlowLp q ω (ic₁ + ic₂) t = modelFlowLp q ω ic₁ t + modelFlowLp q ω ic₂ t := by
  let γ : ℝ → Lp ℂ 2 (volume : Measure ℝ) × ℝ :=
    fun s ↦ modelFlowLp q ω ic₁ s + modelFlowLp q ω ic₂ s
  have hderiv : ∀ s : ℝ, HasDerivAt γ (modelRHS q ω s (γ s)) s := fun s ↦
    ((hasDerivAt_modelFlowLp q ω ic₁ s).add (hasDerivAt_modelFlowLp q ω ic₂ s)).congr_deriv
      (modelRHS_add q ω s (modelFlowLp q ω ic₁ s) (modelFlowLp q ω ic₂ s)).symm
  rw [modelFlowLp_def]
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_modelRHS q ω)
    (lipschitz_modelRHS q ω) (by simp [γ]) hderiv t).symm

/-- At zero initial oscillator field (`ψ₀ = 0`), `modelAmp` scales linearly with `a₀` via the
fundamental amplitude `fundAmp`. -/
theorem modelAmp_zero_init_eq_mul_fundAmp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω a₀ t : ℝ) :
    modelAmp q hq ω 0 MemLp.zero a₀ t = a₀ * fundAmp q hq ω t := by
  rw [modelAmp_def, fundAmp_def, modelAmp_def]
  have hic : ((MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (volume : Measure ℝ)).toLp 0, a₀) =
      a₀ • ((MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (volume : Measure ℝ)).toLp 0, (1 : ℝ)) := by
    ext1 <;> simp
  rw [hic, modelFlowLp_smul, Prod.smul_snd, smul_eq_mul]

/-- Superposition decomposition of `modelAmp` into `a₀ * fundAmp` plus
`modelAmp q hq ω ψ₀ hψ₀ 0`. -/
theorem modelAmp_eq_add_zero_amp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    modelAmp q hq ω ψ₀ hψ₀ a₀ t = a₀ * fundAmp q hq ω t + modelAmp q hq ω ψ₀ hψ₀ 0 t := by
  rw [← modelAmp_zero_init_eq_mul_fundAmp q hq ω a₀ t, modelAmp_def, modelAmp_def, modelAmp_def]
  have hic : (hψ₀.toLp ψ₀, a₀) =
      ((MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (volume : Measure ℝ)).toLp 0, a₀) +
        (hψ₀.toLp ψ₀, (0 : ℝ)) := by ext1 <;> simp
  rw [hic, modelFlowLp_add, Prod.snd_add]

/-- The amplitude component of any global solution `(ψ, a)` starting from `(hψ₀.toLp ψ₀, a₀)`
coincides with `modelAmp q hq ω ψ₀ hψ₀ a₀`. -/
theorem IsModelSolution.eq_modelAmp {q : ℝ → ℝ} {hq : MemLp q 2 (volume : Measure ℝ)}
    {ω : ℝ} {ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ → ℝ}
    (hsol : IsModelSolution q hq ω ψ a) {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) {a₀ : ℝ}
    (hψ0 : ψ 0 = hψ₀.toLp ψ₀) (ha0 : a 0 = a₀) (t : ℝ) :
    a t = modelAmp q hq ω ψ₀ hψ₀ a₀ t := by
  have h := congrArg Prod.snd (eq_modelFlowLp_of_isModelSolution hsol t)
  dsimp only at h
  rw [hψ0, ha0] at h
  exact h.trans (modelAmp_def q hq ω ψ₀ hψ₀ a₀ t).symm

/-! ### 2. Resolvent Residue `resolvResidue` and Subtracted Transforms `W_ω`, `B_ω` -/

/-- Real simple-pole residue `(1 + Re K'_ω(-θ))⁻¹` of `laplaceResolv` at `z = -θ`. -/
def resolvResidue (q : ℝ → ℝ) (ω θ : ℝ) : ℝ :=
  (1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re)⁻¹

/-- Defining formula for `Papers.arxiv_2202_06339.resolvResidue`. -/
theorem resolvResidue_def (q : ℝ → ℝ) (ω θ : ℝ) :
    resolvResidue q ω θ = (1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re)⁻¹ := rfl

private lemma hasDerivAt_add_laplaceKernel_neg_ofReal {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω θ : ℝ) (hθ : -ρ < -θ) :
    HasDerivAt (fun z : ℂ ↦ z + laplaceKernel q ω z)
      (((1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re : ℝ) : ℂ)) (-(θ : ℝ) : ℂ) := by
  have hd_K := ((differentiableOn_laplaceKernel hqq ω).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by rw [Set.mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re]; exact hθ))).hasDerivAt
  have him : (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).im = 0 := by
    simpa [Complex.ofReal_neg] using deriv_laplaceKernel_ofReal_im_eq_zero hqq ω (-θ) hθ
  exact ((hasDerivAt_id (-(θ : ℝ) : ℂ)).add hd_K).congr_deriv
    (Complex.ext (by simp) (by simp [him]))

/-- Complex derivative of `z ↦ z + laplaceKernel q ω z` at `z = -θ` in terms of `resolvResidue`. -/
theorem deriv_add_laplaceKernel_neg_ofReal {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) (ω θ : ℝ) (hθ : -ρ < -θ) :
    deriv (fun z : ℂ ↦ z + laplaceKernel q ω z) (-(θ : ℝ) : ℂ) =
      (((resolvResidue q ω θ)⁻¹ : ℝ) : ℂ) := by
  rw [resolvResidue_def, inv_inv]
  exact (hasDerivAt_add_laplaceKernel_neg_ofReal hqq ω θ hθ).deriv

/-- Strict positivity of `resolvResidue` when `1 / 2 ≤ 1 + Re K'_ω(-θ)`. -/
theorem resolvResidue_pos {q : ℝ → ℝ} {ω θ : ℝ}
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    0 < resolvResidue q ω θ :=
  resolvResidue_def q ω θ ▸ inv_pos.mpr (by linarith)

/-- Upper bound `resolvResidue q ω θ ≤ 2` when `1 / 2 ≤ 1 + Re K'_ω(-θ)`. -/
theorem resolvResidue_le_two {q : ℝ → ℝ} {ω θ : ℝ}
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    resolvResidue q ω θ ≤ 2 := by
  rw [resolvResidue_def, ← one_div]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- High-frequency residue bound `|resolvResidue q ω θ - 1| ≤ 2 * ‖deriv (laplaceKernel q ω) (-θ)‖`
when `1 / 2 ≤ 1 + Re K'_ω(-θ)`. -/
theorem abs_resolvResidue_sub_one_le {q : ℝ → ℝ} {ω θ : ℝ}
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    |resolvResidue q ω θ - 1| ≤ 2 * ‖deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)‖ := by
  set δ : ℝ := (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re
  have hpos : 0 < 1 + δ := by linarith
  have hdiff : resolvResidue q ω θ - 1 = -δ / (1 + δ) := by
    rw [resolvResidue_def]; change (1 + δ)⁻¹ - 1 = -δ / (1 + δ); field_simp [hpos.ne']; ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [Complex.abs_re_le_norm (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)), abs_nonneg δ]

/-- Simple-pole residue limit `(z + θ) * laplaceResolv q ω z → resolvResidue q ω θ` as
`z → -θ` (`z ≠ -θ`). -/
theorem tendsto_mul_laplaceResolv_nhdsWithin {ρ : ℝ} {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ (autoCorr q)) {ω θ : ℝ} (hθ : -ρ < -θ)
    (hzero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    Tendsto (fun z : ℂ ↦ (z + (θ : ℂ)) * laplaceResolv q ω z)
      (𝓝[≠] (-(θ : ℝ) : ℂ)) (𝓝 (resolvResidue q ω θ : ℂ)) := by
  let f : ℂ → ℂ := fun z ↦ z + laplaceKernel q ω z
  have hdf : HasDerivAt f (((resolvResidue q ω θ)⁻¹ : ℝ) : ℂ) (-(θ : ℝ) : ℂ) := by
    rw [resolvResidue_def, inv_inv]; exact hasDerivAt_add_laplaceKernel_neg_ofReal hqq ω θ hθ
  have hinv := hdf.tendsto_slope.inv₀
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (resolvResidue_pos hd).ne'))
  rw [← Complex.ofReal_inv, inv_inv] at hinv
  refine hinv.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ ?_)
  dsimp only [Function.comp_apply]
  have hfc : f (-(θ : ℝ) : ℂ) = 0 := hzero
  rw [slope_def_field, hfc, sub_zero, show z - (-(θ : ℝ) : ℂ) = z + (θ : ℂ) by ring,
    div_eq_mul_inv, mul_inv_rev, inv_inv, ← laplaceResolv_def]

/-- Pole-subtracted Laplace resolvent `W_ω(z) = V_ω(z) - r_ω (z + θ)⁻¹`. -/
def subtractedResolv (q : ℝ → ℝ) (ω θ : ℝ) (z : ℂ) : ℂ :=
  laplaceResolv q ω z - (resolvResidue q ω θ : ℂ) * (z + (θ : ℂ))⁻¹

/-- Defining formula for `Papers.arxiv_2202_06339.subtractedResolv`. -/
theorem subtractedResolv_def (q : ℝ → ℝ) (ω θ : ℝ) (z : ℂ) :
    subtractedResolv q ω θ z =
      laplaceResolv q ω z - (resolvResidue q ω θ : ℂ) * (z + (θ : ℂ))⁻¹ := rfl

/-- Regularized pole-subtracted Laplace resolvent
`B_ω(z) = V_ω(z) - r_ω (z + θ)⁻¹ - (1 - r_ω) (z + 2 ρ)⁻¹`. -/
def regSubtractedResolv (q : ℝ → ℝ) (ρ ω θ : ℝ) (z : ℂ) : ℂ :=
  subtractedResolv q ω θ z - ((1 - resolvResidue q ω θ : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹

/-- Defining formula for `Papers.arxiv_2202_06339.regSubtractedResolv`. -/
theorem regSubtractedResolv_def (q : ℝ → ℝ) (ρ ω θ : ℝ) (z : ℂ) :
    regSubtractedResolv q ρ ω θ z =
      subtractedResolv q ω θ z - ((1 - resolvResidue q ω θ : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹ := rfl

private lemma exists_holomorphic_ext_mul_laplaceResolv {ρ ρ_k : ℝ} (hρ_k : ρ / 2 < ρ_k)
    {q : ℝ → ℝ} (hqq : MeasureTheory.ExpBoundedOnIci ρ_k (autoCorr q)) {M : ℂ → ℂ}
    (hM : DifferentiableOn ℂ M {z : ℂ | -(ρ / 2) < z.re}) {ω θ : ℝ} (hθ : θ < ρ / 2)
    (hzero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (huniq : ∀ z : ℂ, -(ρ / 2) < z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ))
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {z : ℂ | -(ρ / 2) < z.re} ∧
      ∀ z : ℂ, -(ρ / 2) < z.re → z ≠ (-(θ : ℝ) : ℂ) →
        W z = M z * laplaceResolv q ω z -
          M (-(θ : ℝ) : ℂ) * (resolvResidue q ω θ : ℂ) * (z + (θ : ℂ))⁻¹ := by
  let U : Set ℂ := {z : ℂ | -(ρ / 2) < z.re}
  let f : ℂ → ℂ := fun z ↦ z + laplaceKernel q ω z
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : (-(θ : ℝ) : ℂ) ∈ U := by
    rw [Set.mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re]; linarith
  have hf : DifferentiableOn ℂ f U := differentiableOn_id.add
    ((differentiableOn_laplaceKernel hqq ω).mono fun z hz ↦ by
      rw [Set.mem_ofPred_eq] at hz ⊢; linarith)
  have hdf := deriv_add_laplaceKernel_neg_ofReal hqq ω θ (by linarith)
  have hf'c : deriv f (-(θ : ℝ) : ℂ) ≠ 0 :=
    hdf ▸ Complex.ofReal_ne_zero.mpr (inv_ne_zero (resolvResidue_pos hd).ne')
  obtain ⟨W, hW_diff, hW_eq⟩ := differentiableOn_sub_simple_pole_of_dslope hU hc hf hM hzero hf'c
    (fun z hz hne hfz ↦ hne (huniq z hz hfz))
  refine ⟨W, hW_diff, fun z hz hne ↦ ?_⟩
  rw [hW_eq z hz hne, ← laplaceResolv_def, hdf, ← Complex.ofReal_inv, inv_inv,
    show z - (-(θ : ℝ) : ℂ) = z + (θ : ℂ) by ring]

/-- Holomorphic extension of `subtractedResolv q ω θ` across `z = -θ` on `{Re(z) > -(ρ / 2)}`. -/
theorem exists_holomorphic_ext_subtractedResolv {ρ ρ_k : ℝ} (hρ_k : ρ / 2 < ρ_k) {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ_k (autoCorr q)) {ω θ : ℝ} (hθ : θ < ρ / 2)
    (hzero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (huniq : ∀ z : ℂ, -(ρ / 2) < z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ))
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {z : ℂ | -(ρ / 2) < z.re} ∧
      ∀ z : ℂ, -(ρ / 2) < z.re → z ≠ (-(θ : ℝ) : ℂ) → W z = subtractedResolv q ω θ z := by
  obtain ⟨W, hW_diff, hW_eq⟩ := exists_holomorphic_ext_mul_laplaceResolv hρ_k hqq
    (differentiableOn_const (1 : ℂ)) hθ hzero huniq hd
  refine ⟨W, hW_diff, fun z hz hne ↦ ?_⟩
  rw [hW_eq z hz hne, one_mul, one_mul, subtractedResolv_def]

private lemma add_two_rho_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : -(ρ / 2) < z.re) :
    z + 2 * (ρ : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith

/-- Holomorphic extension of `regSubtractedResolv q ρ ω θ` across `z = -θ` on
`{z : ℂ | -(ρ / 2) < z.re}`. -/
theorem exists_holomorphic_ext_regSubtractedResolv {ρ ρ_k : ℝ} (hρ : 0 < ρ)
    (hρ_k : ρ / 2 < ρ_k) {q : ℝ → ℝ}
    (hqq : MeasureTheory.ExpBoundedOnIci ρ_k (autoCorr q)) {ω θ : ℝ} (hθ : θ < ρ / 2)
    (hzero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (huniq : ∀ z : ℂ, -(ρ / 2) < z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ))
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B {z : ℂ | -(ρ / 2) < z.re} ∧
      ∀ z : ℂ, -(ρ / 2) < z.re → z ≠ (-(θ : ℝ) : ℂ) →
        B z = regSubtractedResolv q ρ ω θ z := by
  obtain ⟨W, hW_diff, hW_eq⟩ :=
    exists_holomorphic_ext_subtractedResolv hρ_k hqq hθ hzero huniq hd
  refine ⟨fun z ↦ W z - ((1 - resolvResidue q ω θ : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹,
    hW_diff.sub ((differentiableOn_const _).mul
      ((differentiableOn_id.add (differentiableOn_const _)).inv
        fun _ hz ↦ add_two_rho_ne_zero hρ hz)),
    fun z hz hne ↦ by dsimp only; rw [hW_eq z hz hne, regSubtractedResolv_def]⟩

private lemma norm_half_le_norm_add {z w : ℂ} (hw : 2 * ‖w‖ ≤ ‖z‖) : ‖z‖ / 2 ≤ ‖z + w‖ := by
  have htri := norm_add_le (z + w) (-w); rw [add_neg_cancel_right, norm_neg] at htri; linarith

private lemma norm_inv_add_le_two_div {z w : ℂ} (hz : 0 < ‖z‖) (hw : 2 * ‖w‖ ≤ ‖z‖) :
    ‖(z + w)⁻¹‖ ≤ 2 / ‖z‖ := by
  rw [norm_inv, ← one_div]
  exact (div_le_div_iff₀ (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hw)) hz).mpr
    (by linarith [norm_half_le_norm_add hw])

private lemma tendsto_zero_halfPlane_cobounded_of_le_div {ρ C R : ℝ} {Φ : ℂ → ℂ}
    (hbd : ∀ z : ℂ, -(ρ / 2) ≤ z.re → R ≤ ‖z‖ → ‖Φ z‖ ≤ C / ‖z‖) :
    Tendsto Φ (𝓟 {z : ℂ | -(ρ / 2) ≤ z.re} ⊓ Bornology.cobounded ℂ) (𝓝 0) := by
  let l : Filter ℂ := 𝓟 {z : ℂ | -(ρ / 2) ≤ z.re} ⊓ Bornology.cobounded ℂ
  have hdiv : Tendsto (fun z : ℂ ↦ C / ‖z‖) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_norm_cobounded_atTop.mono_left inf_le_right).inv_tendsto_atTop
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdiv (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Filter.Eventually.filter_mono inf_le_left (mem_principal_self _),
    (eventually_cobounded_le_norm (max R 1)).filter_mono inf_le_right] with z hz_re hz_R
  exact hbd z hz_re ((le_max_left R 1).trans hz_R)

/-- Large-`|z|` asymptotic limit `z * W_ω(z) → 1 - r_ω` on `{z : ℂ | -(ρ / 2) ≤ z.re}`. -/
theorem tendsto_mul_subtractedResolv {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) (ω θ : ℝ) :
    Tendsto (fun z : ℂ ↦ z * subtractedResolv q ω θ z)
      (𝓟 {z : ℂ | -(ρ / 2) ≤ z.re} ⊓ Bornology.cobounded ℂ)
      (𝓝 ((1 - resolvResidue q ω θ : ℝ) : ℂ)) := by
  obtain ⟨M_K, hM_K, hMK_bd⟩ := exists_uniform_laplaceKernel_bound_of_memExpW1Infty hρ hq
  set r : ℝ := resolvResidue q ω θ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_halfPlane_cobounded_of_le_div
    (C := 2 * M_K + 2 * (|r| * |θ|)) (R := max (2 * M_K + 1) (2 * |θ| + 1)) fun z hz_re hz_R ↦ ?_)
  obtain ⟨hz_MK, hz_θ⟩ := max_le_iff.mp hz_R
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_MK
  have hK_le : 2 * ‖laplaceKernel q ω z‖ ≤ ‖z‖ := by linarith [hMK_bd ω z hz_re]
  have hθ_le : 2 * ‖(θ : ℂ)‖ ≤ ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hzK_ne : z + laplaceKernel q ω z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hK_le))
  have hzθ_ne : z + (θ : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hθ_le))
  have hid : z * subtractedResolv q ω θ z - ((1 - r : ℝ) : ℂ) =
      -(laplaceKernel q ω z * (z + laplaceKernel q ω z)⁻¹) +
        ((r * θ : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ := by
    rw [subtractedResolv_def, laplaceResolv_def]
    change z * ((z + laplaceKernel q ω z)⁻¹ - (r : ℂ) * (z + (θ : ℂ))⁻¹) - ((1 - r : ℝ) : ℂ) = _
    push_cast; field_simp [hzK_ne, hzθ_ne]; ring
  rw [hid]
  have hnorm_le : ‖-(laplaceKernel q ω z * (z + laplaceKernel q ω z)⁻¹) +
      ((r * θ : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹‖ ≤
      ‖laplaceKernel q ω z‖ * ‖(z + laplaceKernel q ω z)⁻¹‖ +
        |r| * |θ| * ‖(z + (θ : ℂ))⁻¹‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine hnorm_le.trans ?_
  refine (add_le_add (mul_le_mul (hMK_bd ω z hz_re) (norm_inv_add_le_two_div hz_pos hK_le)
      (norm_nonneg _) hM_K)
    (mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos hθ_le) (by positivity))).trans_eq
      (by ring)

private lemma exists_norm_laplaceKernel_le_div_norm {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) (ω : ℝ) :
    ∃ C_K ≥ 0, ∃ R_K > 0, ∀ z : ℂ, -(ρ / 2) ≤ z.re → R_K ≤ ‖z‖ →
      ‖laplaceKernel q ω z‖ ≤ C_K / ‖z‖ := by
  have hqq : MeasureTheory.MemExpW1InftyPos (3 * ρ / 4) (autoCorr q) := by
    rw [show autoCorr q = fun t : ℝ ↦ ∫ x : ℝ, q (x + t) * q x from funext (autoCorr_def q)]
    exact MeasureTheory.memExpW1InftyPos_autoCorr_of_memExpW1Infty hρ hq (by linarith)
  have hac_cont : ContinuousOn (autoCorr q) (Set.Ici 0) :=
    (continuous_autoCorr (hq.memLp_two hρ)).continuousOn
  obtain ⟨C₁, hC₁, hlap⟩ := exists_norm_complexLaplace_le_of_memExpW1InftyPos hqq hac_cont
  let A : ℝ := |autoCorr q 0| + C₁ / (ρ / 4)
  refine ⟨2 * A, by positivity, 2 * |ω| + 1, by positivity, fun z hz_re hz_R ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_R
  rw [laplaceKernel_eq_half_add (hqq.expBoundedOnIci_of_continuousOn hac_cont) ω
    (by linarith : -(3 * ρ / 4) < z.re)]
  have hshift : ∀ w : ℂ, w.re = z.re → 2 * ‖w - z‖ ≤ ‖z‖ →
      ‖LaplaceTransform.complexLaplace (fun t ↦ (autoCorr q t : ℂ)) w‖ ≤ 2 * A / ‖z‖ :=
    fun w hw_re hw_sub ↦ by
      have hw_norm : ‖z‖ / 2 ≤ ‖w‖ := by
        simpa [add_sub_cancel] using norm_half_le_norm_add hw_sub
      have hinv : ‖w‖⁻¹ ≤ 2 / ‖z‖ := by
        rw [← one_div, div_le_div_iff₀ (by linarith) hz_pos]; linarith
      have hw_gt : -(3 * ρ / 4) < w.re := by linarith [hw_re]
      have hw_den : ρ / 4 ≤ w.re + 3 * ρ / 4 := by linarith [hw_re]
      refine (hlap w hw_gt (norm_pos_iff.mp (by linarith))).trans ?_
      exact (mul_le_mul hinv
        (add_le_add le_rfl (div_le_div_of_nonneg_left hC₁ (by positivity) hw_den))
        (add_nonneg (abs_nonneg _) (div_nonneg hC₁ (by linarith))) (by positivity)).trans_eq
        (by dsimp only [A]; ring)
  have hbp := hshift (z + Complex.I * (ω : ℂ)) (by simp) (by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; linarith)
  have hbm := hshift (z - Complex.I * (ω : ℂ)) (by simp) (by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; linarith)
  refine ((norm_add_le _ _).trans ?_).trans_eq (by ring : (1 / 2 : ℝ) * (2 * A / ‖z‖) +
    (1 / 2 : ℝ) * (2 * A / ‖z‖) = 2 * A / ‖z‖)
  rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  exact add_le_add (mul_le_mul_of_nonneg_left hbp (by norm_num))
    (mul_le_mul_of_nonneg_left hbm (by norm_num))

/-- Large-`|z|` asymptotic limit
`z ^ 2 * B_ω(z) → (-2 * r_ω + 2) * ρ + r_ω * θ` on `{z : ℂ | -(ρ / 2) ≤ z.re}`. -/
theorem tendsto_sq_mul_regSubtractedResolv {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) (ω θ : ℝ) :
    Tendsto (fun z : ℂ ↦ z ^ 2 * regSubtractedResolv q ρ ω θ z)
      (𝓟 {z : ℂ | -(ρ / 2) ≤ z.re} ⊓ Bornology.cobounded ℂ)
      (𝓝 (((-2 * resolvResidue q ω θ + 2) * ρ + resolvResidue q ω θ * θ : ℝ) : ℂ)) := by
  obtain ⟨M_K, hM_K, hMK_bd⟩ := exists_uniform_laplaceKernel_bound_of_memExpW1Infty hρ hq
  obtain ⟨C_K, _, R_K, _, hCK_bd⟩ := exists_norm_laplaceKernel_le_div_norm hρ hq ω
  set r : ℝ := resolvResidue q ω θ
  let R : ℝ := max (max (2 * M_K + 1) R_K) (max (2 * |θ| + 1) (4 * ρ + 1))
  let D : ℝ := 2 * (|r| * |θ ^ 2|) + 2 * (4 * |1 - r| * |ρ ^ 2|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_zero_halfPlane_cobounded_of_le_div
    (C := 2 * C_K + D) (R := R) fun z hz_re hz_R ↦ ?_)
  simp only [R, max_le_iff] at hz_R
  rcases hz_R with ⟨⟨hz_MK, hz_RK⟩, hz_θ, hz_2ρ⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_MK
  have hK_le : 2 * ‖laplaceKernel q ω z‖ ≤ ‖z‖ := by linarith [hMK_bd ω z hz_re]
  have hθ_c : 2 * ‖(θ : ℂ)‖ ≤ ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have h2ρ_c : 2 * ‖2 * (ρ : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
  have hzK_ne : z + laplaceKernel q ω z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hK_le))
  have hzθ_ne : z + (θ : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hθ_c))
  have hz2ρ_ne : z + 2 * (ρ : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add h2ρ_c))
  have hid : z ^ 2 * regSubtractedResolv q ρ ω θ z -
        (((-2 * r + 2) * ρ + r * θ : ℝ) : ℂ) =
      -(laplaceKernel q ω z * (z * (z + laplaceKernel q ω z)⁻¹)) -
        ((r * θ ^ 2 : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ -
        ((4 * (1 - r) * ρ ^ 2 : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹ := by
    rw [regSubtractedResolv_def, subtractedResolv_def, laplaceResolv_def]
    change z ^ 2 * ((z + laplaceKernel q ω z)⁻¹ - (r : ℂ) * (z + (θ : ℂ))⁻¹ -
        ((1 - r : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹) - (((-2 * r + 2) * ρ + r * θ : ℝ) : ℂ) = _
    push_cast; field_simp [hzK_ne, hzθ_ne, hz2ρ_ne]; ring
  have hz_inv : ‖z‖ * ‖(z + laplaceKernel q ω z)⁻¹‖ ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos hK_le) hz_pos.le
    rwa [mul_div_cancel₀ _ hz_pos.ne'] at h
  rw [hid]
  have hnorm_le : ‖-(laplaceKernel q ω z * (z * (z + laplaceKernel q ω z)⁻¹)) -
      ((r * θ ^ 2 : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ -
      ((4 * (1 - r) * ρ ^ 2 : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹‖ ≤
      ‖laplaceKernel q ω z‖ * (‖z‖ * ‖(z + laplaceKernel q ω z)⁻¹‖) +
        |r| * |θ ^ 2| * ‖(z + (θ : ℂ))⁻¹‖ +
        4 * |1 - r| * |ρ ^ 2| * ‖(z + 2 * (ρ : ℂ))⁻¹‖ := by
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_eq ?_
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 4)]
  refine hnorm_le.trans ?_
  refine (add_le_add (add_le_add
      ((mul_le_mul_of_nonneg_left hz_inv (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hCK_bd z hz_re hz_RK) zero_le_two))
      (mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos hθ_c) (by positivity)))
    (mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos h2ρ_c) (by positivity))).trans_eq
      (by dsimp only [D]; ring)

/-- Quadratic `O(1 / ‖z‖ ^ 2)` decay of `regSubtractedResolv q ρ ω θ` on
`{z : ℂ | -(ρ / 2) ≤ z.re}` for large `‖z‖`. -/
theorem exists_norm_regSubtractedResolv_le_div_norm_sq {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) (ω θ : ℝ) :
    ∃ C ≥ 0, ∃ R > 0, ∀ z : ℂ, -(ρ / 2) ≤ z.re → R ≤ ‖z‖ →
      ‖regSubtractedResolv q ρ ω θ z‖ ≤ C / ‖z‖ ^ 2 := by
  obtain ⟨M_K, hM_K, hMK_bd⟩ := exists_uniform_laplaceKernel_bound_of_memExpW1Infty hρ hq
  obtain ⟨C_K, hC_K, R_K, hR_K, hCK_bd⟩ := exists_norm_laplaceKernel_le_div_norm hρ hq ω
  set r : ℝ := resolvResidue q ω θ
  let L : ℂ := (((-2 * r + 2) * ρ + r * θ : ℝ) : ℂ)
  let R₀ : ℝ := max (max (2 * M_K + 1) R_K) (max (2 * |θ| + 1) (4 * ρ + 1))
  let D : ℝ := 2 * (|r| * |θ ^ 2|) + 2 * (4 * |1 - r| * |ρ ^ 2|)
  refine ⟨‖L‖ + 1, by positivity, max R₀ (2 * C_K + D + 1),
    lt_of_lt_of_le (by positivity) (le_max_right _ _), fun z hz_re hz_R ↦ ?_⟩
  obtain ⟨hz_R₀, hz_D⟩ := max_le_iff.mp hz_R
  simp only [R₀, max_le_iff] at hz_R₀
  rcases hz_R₀ with ⟨⟨hz_MK, hz_RK⟩, hz_θ, hz_2ρ⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_MK
  have hK_le : 2 * ‖laplaceKernel q ω z‖ ≤ ‖z‖ := by linarith [hMK_bd ω z hz_re]
  have hθ_c : 2 * ‖(θ : ℂ)‖ ≤ ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have h2ρ_c : 2 * ‖2 * (ρ : ℂ)‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
  have hzK_ne : z + laplaceKernel q ω z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hK_le))
  have hzθ_ne : z + (θ : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hθ_c))
  have hz2ρ_ne : z + 2 * (ρ : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add h2ρ_c))
  have hid : z ^ 2 * regSubtractedResolv q ρ ω θ z - L =
      -(laplaceKernel q ω z * (z * (z + laplaceKernel q ω z)⁻¹)) -
        ((r * θ ^ 2 : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ -
        ((4 * (1 - r) * ρ ^ 2 : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹ := by
    rw [regSubtractedResolv_def, subtractedResolv_def, laplaceResolv_def]
    change z ^ 2 * ((z + laplaceKernel q ω z)⁻¹ - (r : ℂ) * (z + (θ : ℂ))⁻¹ -
        ((1 - r : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹) - (((-2 * r + 2) * ρ + r * θ : ℝ) : ℂ) = _
    push_cast; field_simp [hzK_ne, hzθ_ne, hz2ρ_ne]; ring
  have hz_inv : ‖z‖ * ‖(z + laplaceKernel q ω z)⁻¹‖ ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos hK_le) hz_pos.le
    rwa [mul_div_cancel₀ _ hz_pos.ne'] at h
  have hdiff_le : ‖z ^ 2 * regSubtractedResolv q ρ ω θ z - L‖ ≤ (2 * C_K + D) / ‖z‖ := by
    rw [hid]
    have hnorm_le : ‖-(laplaceKernel q ω z * (z * (z + laplaceKernel q ω z)⁻¹)) -
        ((r * θ ^ 2 : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ -
        ((4 * (1 - r) * ρ ^ 2 : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹‖ ≤
        ‖laplaceKernel q ω z‖ * (‖z‖ * ‖(z + laplaceKernel q ω z)⁻¹‖) +
          |r| * |θ ^ 2| * ‖(z + (θ : ℂ))⁻¹‖ +
          4 * |1 - r| * |ρ ^ 2| * ‖(z + 2 * (ρ : ℂ))⁻¹‖ := by
      refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_eq ?_
      simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 4)]
    refine hnorm_le.trans ?_
    refine (add_le_add (add_le_add
        ((mul_le_mul_of_nonneg_left hz_inv (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hCK_bd z hz_re hz_RK) zero_le_two))
        (mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos hθ_c) (by positivity)))
      (mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos h2ρ_c) (by positivity))).trans_eq
        (by dsimp only [D]; ring)
  have hle_one : ‖z ^ 2 * regSubtractedResolv q ρ ω θ z - L‖ ≤ 1 :=
    hdiff_le.trans ((div_le_one hz_pos).mpr (by linarith))
  have htri := norm_add_le L (z ^ 2 * regSubtractedResolv q ρ ω θ z - L)
  rw [add_sub_cancel, norm_mul, norm_pow] at htri
  exact (le_div_iff₀' (pow_pos hz_pos 2)).mpr (by linarith)

/-! ### 3. Forcing Laplace Transform `J_ω(z)` Analyticity and Decay -/

/-- Weighted exponential bounds and `MemExpW1InftyPos` regularity for `forcingJ q ω ψ₀` at any
strictly smaller exponential rate `ρ₁ < ρ`. -/
theorem exists_expSupNorm_forcingJ_le_div_abs_omega {ρ ρ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ₁ < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) :
    ∃ C₀ ≥ 0, ∀ {ω : ℝ}, ω ≠ 0 →
      MeasureTheory.ExpBoundedOnIci ρ₁ (forcingJ q ω ψ₀) ∧
        MeasureTheory.expSupNorm ρ₁ (forcingJ q ω ψ₀) ≤ C₀ / |ω| ∧
        MeasureTheory.MemExpW1InftyPos ρ₁ (forcingJ q ω ψ₀) := by
  obtain ⟨C₀, hC₀, _, _, hbd⟩ := MeasureTheory.exists_oscillatoryCrossCorr_bounds hρ hq hψ₀ hρ₁
  refine ⟨C₀, hC₀, fun {ω} hω ↦ ?_⟩
  obtain ⟨_, hexp, hsup, hw, _, _⟩ := hbd hω
  have hj : (fun t : ℝ ↦ -(1 / ω) *
      ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q (x - t)) =
      forcingJ q ω ψ₀ := funext fun t ↦ (forcingJ_def q ω ψ₀ t).symm
  rw [hj] at hexp hsup hw
  exact ⟨hexp, hsup, hw⟩

/-- Complex differentiability (analyticity) of `laplaceForcing q ω ψ₀` on `{z : ℂ | -ρ < z.re}`. -/
theorem differentiableOn_laplaceForcing {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) (ω : ℝ)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) :
    DifferentiableOn ℂ (laplaceForcing q ω ψ₀) {z : ℂ | -ρ < z.re} := by
  by_cases hω : ω = 0
  · subst hω
    have hzero : laplaceForcing q 0 ψ₀ = 0 := by
      ext z; rw [laplaceForcing_def,
        show (fun t : ℝ ↦ (forcingJ q 0 ψ₀ t : ℂ)) = 0 by ext t; simp [forcingJ_def],
        LaplaceTransform.complexLaplace_zero, Pi.zero_apply]
    exact hzero ▸ differentiableOn_const 0
  · intro z hz
    rw [Set.mem_ofPred_eq] at hz
    let ρ₁ : ℝ := (ρ - z.re) / 2
    obtain ⟨_, _, hbd⟩ := exists_expSupNorm_forcingJ_le_div_abs_omega hρ
      (by dsimp [ρ₁]; linarith : ρ₁ < ρ) hq hψ₀
    have hdiff₁ : DifferentiableOn ℂ (laplaceForcing q ω ψ₀) {w : ℂ | -ρ₁ < w.re} := by
      rw [show laplaceForcing q ω ψ₀ = fun w : ℂ ↦
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-w * (t : ℂ)) * (forcingJ q ω ψ₀ t : ℂ) from
        funext fun w ↦ by rw [laplaceForcing_def, LaplaceTransform.complexLaplace_def]]
      exact MeasureTheory.differentiableOn_integral_cexp_neg_mul_of_expBoundedOnIci (hbd hω).1
    exact (hdiff₁.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by dsimp [ρ₁]; linarith))).differentiableWithinAt

/-- On the real axis `z = (s : ℂ)`, `laplaceForcing q ω ψ₀ (s : ℂ)` has zero imaginary part. -/
theorem laplaceForcing_ofReal_im_eq_zero (q : ℝ → ℝ) (ω : ℝ) (ψ₀ : ℝ → ℂ) (s : ℝ) :
    (laplaceForcing q ω ψ₀ (s : ℂ)).im = 0 := by
  rw [laplaceForcing_def, LaplaceTransform.complexLaplace_def]
  have hfun : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (forcingJ q ω ψ₀ t : ℂ)) =
      fun t : ℝ ↦ ((Real.exp (-s * t) * forcingJ q ω ψ₀ t : ℝ) : ℂ) := by
    ext1 t; rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
  rw [hfun]
  exact Complex.ofReal_im _ ▸ congrArg Complex.im (integral_ofReal
    (f := fun t : ℝ ↦ Real.exp (-s * t) * forcingJ q ω ψ₀ t) (μ := volume.restrict (Set.Ioi 0)))

/-- `O(1 / ‖z‖)` decay bound for `laplaceForcing q ω ψ₀` on `{z : ℂ | -(ρ / 2) ≤ z.re}`. -/
theorem exists_norm_laplaceForcing_le_div_norm {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) (ω : ℝ)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) :
    ∃ C_J ≥ 0, ∀ z : ℂ, -(ρ / 2) ≤ z.re → z ≠ 0 →
      ‖laplaceForcing q ω ψ₀ z‖ ≤ C_J / ‖z‖ := by
  by_cases hω : ω = 0
  · subst hω; refine ⟨0, le_rfl, fun z _ _ ↦ ?_⟩
    rw [laplaceForcing_def,
      show (fun t : ℝ ↦ (forcingJ q 0 ψ₀ t : ℂ)) = 0 by ext t; simp [forcingJ_def],
      LaplaceTransform.complexLaplace_zero, norm_zero, zero_div]
  · obtain ⟨_, _, hbd⟩ :=
      exists_expSupNorm_forcingJ_le_div_abs_omega hρ (by linarith : 3 * ρ / 4 < ρ) hq hψ₀
    have hψ_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    obtain ⟨C₁, hC₁, hlap⟩ := exists_norm_complexLaplace_le_of_memExpW1InftyPos (hbd hω).2.2
      (continuous_forcingJ (hq.memLp_two hρ) ω hψ_l2).continuousOn
    refine ⟨|forcingJ q ω ψ₀ 0| + C₁ / (ρ / 4), by positivity, fun z hz_re hz0 ↦ ?_⟩
    rw [laplaceForcing_def]
    exact (hlap z (by linarith) hz0).trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_left hC₁ (by positivity) (by linarith)))
      (inv_nonneg.mpr (norm_nonneg z))).trans_eq (inv_mul_eq_div _ _))

/-! ### 4. Bromwich Residue Inversion and Main Amplitude Asymptotics -/

private lemma expBoundedOnIci_and_tendsto_of_fudge_bromwich {ρ θ c_θ c_2ρ : ℝ}
    (hρ : 0 < ρ) (hθ0 : 0 ≤ θ) {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_bd : MeasureTheory.ExpBoundedOnIci 0 u) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | -(ρ / 2) < z.re})
    (hF_decay : ∃ C R : ℝ, ∀ z : ℂ, -(ρ / 2) < z.re → R ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2)
    (hlap_u : ∀ s : ℝ, 0 < s →
      LaplaceTransform.complexLaplace (fun t ↦ (u t : ℂ)) (s : ℂ) =
        (c_θ : ℂ) * ((s : ℂ) + (θ : ℂ))⁻¹ + (c_2ρ : ℂ) * ((s : ℂ) + 2 * (ρ : ℂ))⁻¹ + F (s : ℂ)) :
    let b : ℝ → ℝ := fun t ↦ u t - c_θ * Real.exp (-θ * t)
    ∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b ∧
      Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b t|) atTop (𝓝 0) := by
  dsimp only
  let g_R : ℝ → ℝ := fun t ↦ u t - c_θ * Real.exp (-θ * t) - c_2ρ * Real.exp (-2 * ρ * t)
  let g : ℝ → ℂ := fun t ↦ (g_R t : ℂ)
  have hgR_cont : Continuous g_R := by fun_prop
  obtain ⟨M_u, hM_u⟩ := (MeasureTheory.expBoundedOnIci_iff 0 u).mp hu_bd
  have hu_le : ∀ t ≥ 0, |u t| ≤ max M_u 0 := fun t ht ↦ by
    have h := hM_u t ht; rw [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hg_bound : ∃ M σg : ℝ, ∀ t ≥ 0, ‖g t‖ ≤ M * Real.exp (σg * t) := by
    refine ⟨max M_u 0 + |c_θ| + |c_2ρ|, 0, fun t ht ↦ ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (abs_sub (u t - c_θ * Real.exp (-θ * t)) (c_2ρ * Real.exp (-2 * ρ * t))).trans
      (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at h1
    exact h1.trans (add_le_add (add_le_add (hu_le t ht)
        (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))))
  have hdecay : ∀ ρ' < ρ / 2, ∃ C R : ℝ, ∀ z : ℂ, -ρ' ≤ z.re → R ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2 := by
    obtain ⟨C, R, hCR⟩ := hF_decay
    exact fun ρ' hρ' ↦ ⟨C, R, fun z hz hR ↦ hCR z (by linarith) hR⟩
  have hlap : ∃ s₀ : ℝ, ∀ s : ℝ, s₀ < s →
      LaplaceTransform.complexLaplace g (s : ℂ) = F (s : ℂ) := by
    refine ⟨0, fun s hs ↦ ?_⟩
    have hu_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (u t : ℂ)) (Set.Ioi 0) :=
      LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound (M := max M_u 0) (σ := 0)
        (Complex.continuous_ofReal.comp hu_cont).aestronglyMeasurable
        (fun t ht ↦ by simp [Complex.norm_real, hu_le t ht]) (by simpa using hs)
    have hexp_mode : ∀ (c r_e : ℝ), 0 ≤ r_e →
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
          ((c * Real.exp (-r_e * t) : ℝ) : ℂ)) (Set.Ioi 0) ∧
        LaplaceTransform.complexLaplace (fun t : ℝ ↦ ((c * Real.exp (-r_e * t) : ℝ) : ℂ)) (s : ℂ) =
          (c : ℂ) * ((s : ℂ) + (r_e : ℂ))⁻¹ := fun c r_e hr ↦ by
      have hfun : (fun t : ℝ ↦ ((c * Real.exp (-r_e * t) : ℝ) : ℂ)) =
          fun t : ℝ ↦ (c : ℂ) * Complex.exp (-(r_e : ℂ) * (t : ℂ)) := by
        ext1 t; rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
      refine ⟨LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound (M := |c|) (σ := 0)
        (by fun_prop : Continuous fun t : ℝ ↦
          ((c * Real.exp (-r_e * t) : ℝ) : ℂ)).aestronglyMeasurable
        (fun t ht ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
            zero_mul, Real.exp_zero, mul_one]
          exact mul_le_of_le_one_right (abs_nonneg c) (Real.exp_le_one_iff.mpr (by nlinarith)))
        (by simpa using hs), ?_⟩
      rw [hfun, LaplaceTransform.complexLaplace_const_mul,
        LaplaceTransform.complexLaplace_exp_neg_mul' (by simp; linarith)]
    obtain ⟨hθ_int, hθ_lap⟩ := hexp_mode c_θ θ hθ0
    obtain ⟨h2ρ_int, h2ρ_lap⟩ := hexp_mode c_2ρ (2 * ρ) (by positivity)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h2ρ_lap
    have huθ_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ((fun t : ℝ ↦ (u t : ℂ)) - (fun t : ℝ ↦ ((c_θ * Real.exp (-θ * t) : ℝ) : ℂ))) t)
        (Set.Ioi 0) :=
      (hu_int.sub hθ_int).congr (Eventually.of_forall fun t ↦ by simp [mul_sub])
    have hg_split : g = ((fun t : ℝ ↦ (u t : ℂ)) -
        (fun t : ℝ ↦ ((c_θ * Real.exp (-θ * t) : ℝ) : ℂ))) -
        (fun t : ℝ ↦ ((c_2ρ * Real.exp (-(2 * ρ) * t) : ℝ) : ℂ)) := by
      ext1 t; dsimp only [g, g_R, Pi.sub_apply]; rw [neg_mul, neg_mul]; push_cast; rfl
    rw [hg_split, LaplaceTransform.complexLaplace_sub huθ_int h2ρ_int,
      LaplaceTransform.complexLaplace_sub hu_int hθ_int, hlap_u s hs, hθ_lap, h2ρ_lap]
    ring
  have hexp_dec := LaplaceTransform.exists_exp_decay_of_complexLaplace_eq
    hF_diff hdecay
    (Complex.continuous_ofReal.comp hgR_cont).continuousOn hg_bound hlap
  intro ρ' hρ'
  obtain ⟨⟨K_g, hK_g⟩, hlim_g⟩ := hexp_dec ρ' hρ'
  have hgR_bd : MeasureTheory.ExpBoundedOnIci ρ' g_R :=
    (MeasureTheory.expBoundedOnIci_iff ρ' g_R).mpr
      ⟨K_g, fun t ht ↦ by simpa [g, Complex.norm_real] using hK_g t ht⟩
  have hfudge_bd : MeasureTheory.ExpBoundedOnIci ρ' (fun t : ℝ ↦ c_2ρ * Real.exp (-2 * ρ * t)) :=
    (MeasureTheory.expBoundedOnIci_iff ρ' _).mpr ⟨|c_2ρ|, fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc,
        mul_comm (Real.exp (ρ' * t)), mul_assoc, ← Real.exp_add]
      exact mul_le_of_le_one_right (abs_nonneg c_2ρ) (Real.exp_le_one_iff.mpr (by nlinarith))⟩
  have hb_eq : (fun t : ℝ ↦ u t - c_θ * Real.exp (-θ * t)) =
      g_R + fun t : ℝ ↦ c_2ρ * Real.exp (-2 * ρ * t) := by
    ext1 t; change u t - c_θ * Real.exp (-θ * t) = g_R t + c_2ρ * Real.exp (-2 * ρ * t); ring
  have hfudge_lim : Tendsto
      (fun t : ℝ ↦ Real.exp (ρ' * t) * |c_2ρ * Real.exp (-2 * ρ * t)|) atTop (𝓝 0) := by
    have haux := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : ρ' - 2 * ρ < 0))).const_mul |c_2ρ|
    rw [mul_zero] at haux
    refine haux.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, mul_comm (Real.exp (ρ' * t)),
      mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlim_gR : Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |g_R t|) atTop (𝓝 0) := by
    refine hlim_g.congr fun t ↦ ?_
    rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
  have hsum_lim := hlim_gR.add hfudge_lim; rw [add_zero] at hsum_lim
  refine ⟨hb_eq ▸ hgR_bd.add hfudge_bd, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    (Eventually.of_forall fun t ↦ ?_)⟩
  rw [show u t - c_θ * Real.exp (-θ * t) = g_R t + c_2ρ * Real.exp (-2 * ρ * t) by ring, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le

private lemma tendsto_exp_mul_of_sub_tendsto_zero {θ c : ℝ} {u : ℝ → ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ Real.exp (θ * t) * |u t - c * Real.exp (-θ * t)|) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ Real.exp (θ * t) * u t) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, show Real.exp (θ * t) * u t - c =
      Real.exp (θ * t) * (u t - c * Real.exp (-θ * t)) by
    rw [mul_sub, mul_left_comm (Real.exp (θ * t)) c, ← Real.exp_add,
      show θ * t + -θ * t = 0 by ring, Real.exp_zero, mul_one],
    abs_mul, abs_of_pos (Real.exp_pos _)]

private lemma exists_modelAmp_asymptotics_of_pole {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) (a₀ : ℝ) {ω θ : ℝ}
    (hω : ω ≠ 0) (hθ0 : 0 ≤ θ) (hθ : θ < ρ / 2)
    (hzero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (huniq : ∀ z : ℂ, -(ρ / 2) ≤ z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ))
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    let α := (a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) * resolvResidue q ω θ
    let b : ℝ → ℝ := fun t ↦
      modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t - α * Real.exp (-θ * t)
    (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b ∧
      Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b t|) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (θ * t) * modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t)
        atTop (𝓝 α) := by
  dsimp only
  have hq_l2 : MemLp q 2 volume := hq.memLp_two hρ
  let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
  set r : ℝ := resolvResidue q ω θ
  set α_J : ℝ := (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re * r
  set α : ℝ := (a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) * r
  have hqq_pos : MeasureTheory.MemExpW1InftyPos (3 * ρ / 4) (autoCorr q) := by
    rw [show autoCorr q = fun t : ℝ ↦ ∫ x : ℝ, q (x + t) * q x from funext (autoCorr_def q)]
    exact MeasureTheory.memExpW1InftyPos_autoCorr_of_memExpW1Infty hρ hq (by linarith)
  have hac_cont : ContinuousOn (autoCorr q) (Set.Ici 0) := (continuous_autoCorr hq_l2).continuousOn
  have hbd_ac := hqq_pos.expBoundedOnIci_of_continuousOn hac_cont
  obtain ⟨_, _, hfj_all⟩ :=
    exists_expSupNorm_forcingJ_le_div_abs_omega hρ (by linarith : 3 * ρ / 4 < ρ) hq hψ₀
  let M : ℂ → ℂ := fun z ↦ (a₀ : ℂ) + laplaceForcing q ω ψ₀ z
  have hM_diff : DifferentiableOn ℂ M {z : ℂ | -(ρ / 2) < z.re} :=
    (differentiableOn_const (a₀ : ℂ)).add
      ((differentiableOn_laplaceForcing hρ hq ω hψ₀).mono fun z hz ↦ by
        rw [Set.mem_ofPred_eq] at hz ⊢; linarith)
  obtain ⟨W_M, hWM_diff, hWM_eq⟩ := exists_holomorphic_ext_mul_laplaceResolv
    (by linarith : ρ / 2 < 3 * ρ / 4) hbd_ac hM_diff hθ hzero (fun z hz h0 ↦ huniq z hz.le h0) hd
  let F : ℂ → ℂ := fun z ↦ W_M z - ((a₀ - α : ℝ) : ℂ) * (z + 2 * (ρ : ℂ))⁻¹
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | -(ρ / 2) < z.re} :=
    hWM_diff.sub ((differentiableOn_const _).mul
      ((differentiableOn_id.add (differentiableOn_const _)).inv
        fun _ hz ↦ add_two_rho_ne_zero hρ hz))
  have hJ_real : laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ) =
      ((laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simpa [Complex.ofReal_neg] using
      laplaceForcing_ofReal_im_eq_zero q ω ψ₀ (-θ))
  have hF_eq : ∀ z : ℂ, -(ρ / 2) < z.re → z ≠ (-(θ : ℝ) : ℂ) →
      F z = (a₀ : ℂ) * regSubtractedResolv q ρ ω θ z +
        (laplaceForcing q ω ψ₀ z * laplaceResolv q ω z -
          (α_J : ℂ) * ((z + (θ : ℂ))⁻¹ - (z + 2 * (ρ : ℂ))⁻¹)) := fun z hz hne ↦ by
    dsimp only [F, α, α_J, r]
    rw [hWM_eq z hz hne, regSubtractedResolv_def, subtractedResolv_def]
    dsimp only [M]
    rw [hJ_real]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_one]
    ring
  obtain ⟨M_K, _, hMK_bd⟩ := exists_uniform_laplaceKernel_bound_of_memExpW1Infty hρ hq
  obtain ⟨C_B, _, R_B, _, hCB_bd⟩ := exists_norm_regSubtractedResolv_le_div_norm_sq hρ hq ω θ
  obtain ⟨C_J, hC_J, hCJ_bd⟩ := exists_norm_laplaceForcing_le_div_norm hρ hq ω hψ₀
  have hF_decay : ∃ C R : ℝ, ∀ z : ℂ, -(ρ / 2) < z.re → R ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2 := by
    let R : ℝ := max (max R_B (2 * M_K + 1)) (max (2 * θ + 1) (4 * ρ + 1))
    let C : ℝ := |a₀| * C_B + 2 * C_J + 4 * (|α_J| * |2 * ρ - θ|)
    refine ⟨C, R, fun z hz hz_R ↦ ?_⟩
    simp only [R, max_le_iff] at hz_R
    rcases hz_R with ⟨⟨hz_RB, hz_MK⟩, hz_θ, hz_2ρ⟩
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_MK
    have hne : z ≠ (-(θ : ℝ) : ℂ) := fun heq ↦ by
      have hn : ‖z‖ = θ := by rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hθ0]
      linarith
    have hK_le : 2 * ‖laplaceKernel q ω z‖ ≤ ‖z‖ := by linarith [hMK_bd ω z hz.le]
    have hθ_le : 2 * ‖(θ : ℂ)‖ ≤ ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hθ0]; linarith
    have h2ρ_le : 2 * ‖2 * (ρ : ℂ)‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
    have hzθ_ne : z + (θ : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add hθ_le))
    have hz2ρ_ne : z + 2 * (ρ : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_half_le_norm_add h2ρ_le))
    have hdiff_inv : (α_J : ℂ) * ((z + (θ : ℂ))⁻¹ - (z + 2 * (ρ : ℂ))⁻¹) =
        ((α_J * (2 * ρ - θ) : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ * (z + 2 * (ρ : ℂ))⁻¹ := by
      push_cast; field_simp [hzθ_ne, hz2ρ_ne]; ring
    rw [hF_eq z hz hne, hdiff_inv, laplaceResolv_def]
    have hB_le : ‖(a₀ : ℂ) * regSubtractedResolv q ρ ω θ z‖ ≤ |a₀| * (C_B / ‖z‖ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCB_bd z hz.le hz_RB) (abs_nonneg _)
    have hJ_norm : ‖laplaceForcing q ω ψ₀ z * (z + laplaceKernel q ω z)⁻¹ -
          ((α_J * (2 * ρ - θ) : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ * (z + 2 * (ρ : ℂ))⁻¹‖ ≤
        ‖laplaceForcing q ω ψ₀ z‖ * ‖(z + laplaceKernel q ω z)⁻¹‖ +
          |α_J| * |2 * ρ - θ| * ‖(z + (θ : ℂ))⁻¹‖ * ‖(z + 2 * (ρ : ℂ))⁻¹‖ := by
      refine (norm_sub_le _ _).trans_eq ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hJ_le : ‖laplaceForcing q ω ψ₀ z * (z + laplaceKernel q ω z)⁻¹ -
          ((α_J * (2 * ρ - θ) : ℝ) : ℂ) * (z + (θ : ℂ))⁻¹ * (z + 2 * (ρ : ℂ))⁻¹‖ ≤
        (C_J / ‖z‖) * (2 / ‖z‖) + |α_J| * |2 * ρ - θ| * (2 / ‖z‖) * (2 / ‖z‖) :=
      hJ_norm.trans (add_le_add
        (mul_le_mul (hCJ_bd z hz.le (norm_pos_iff.mp hz_pos))
          (norm_inv_add_le_two_div hz_pos hK_le) (norm_nonneg _) (div_nonneg hC_J hz_pos.le))
        (mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_inv_add_le_two_div hz_pos hθ_le) (by positivity))
          (norm_inv_add_le_two_div hz_pos h2ρ_le) (norm_nonneg _) (by positivity)))
    exact (norm_add_le _ _).trans ((add_le_add hB_le hJ_le).trans_eq (by dsimp [C]; ring))
  have hlap_u : ∀ s : ℝ, 0 < s →
      LaplaceTransform.complexLaplace
        (fun t ↦ (modelAmp q hq_l2 ω ψ₀ hψ₀_l2 a₀ t : ℂ)) (s : ℂ) =
        (α : ℂ) * ((s : ℂ) + (θ : ℂ))⁻¹ + ((a₀ - α : ℝ) : ℂ) * ((s : ℂ) + 2 * (ρ : ℂ))⁻¹ +
          F (s : ℂ) := fun s hs ↦ by
    have hs_ne : (s : ℂ) ≠ (-(θ : ℝ) : ℂ) := fun heq ↦ by
      have hre := congrArg Complex.re heq; simp at hre; linarith
    have hlap := (laplace_modelAmp_eq q hq_l2 hω ψ₀ hψ₀_l2 a₀
      (by positivity : 0 < 3 * ρ / 4) hbd_ac (hfj_all hω).1 (by simpa using hs : 0 < (s : ℂ).re)).2
      fun h0 ↦ hs_ne (huniq (s : ℂ) (by rw [Complex.ofReal_re]; linarith) h0)
    rw [hlap]; dsimp only [F, α, r]
    rw [hWM_eq (s : ℂ) (by rw [Complex.ofReal_re]; linarith) hs_ne]
    dsimp only [M]
    rw [hJ_real]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hb := expBoundedOnIci_and_tendsto_of_fudge_bromwich hρ hθ0
    (continuous_modelAmp q hq_l2 ω ψ₀ hψ₀_l2 a₀)
    (expBoundedOnIci_zero_modelAmp q hq_l2 ω ψ₀ hψ₀_l2 a₀) hF_diff hF_decay hlap_u
  exact ⟨hb, tendsto_exp_mul_of_sub_tendsto_zero (hb θ hθ).2⟩

/-- Exponential radiation-damping asymptotics for `fundAmp` once the unique simple pole `-θ` of
`laplaceResolv q ω` in `{z : ℂ | -(ρ / 2) ≤ z.re}` is located. -/
theorem exists_fundAmp_asymptotics_of_pole {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) {ω θ : ℝ} (hω : ω ≠ 0)
    (hθ0 : 0 ≤ θ) (hθ : θ < ρ / 2)
    (hzero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (huniq : ∀ z : ℂ, -(ρ / 2) ≤ z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ))
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    let r := resolvResidue q ω θ
    let b₀ : ℝ → ℝ := fun t ↦ fundAmp q (hq.memLp_two hρ) ω t - r * Real.exp (-θ * t)
    (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b₀ ∧
      Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b₀ t|) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (θ * t) * fundAmp q (hq.memLp_two hρ) ω t)
        atTop (𝓝 (resolvResidue q ω θ)) := by
  have h0 : MemLp (fun x : ℝ ↦ Real.exp (ρ * |x|) • (0 : ℝ → ℂ) x) ⊤ volume := by simp
  have h := exists_modelAmp_asymptotics_of_pole hρ hq h0 1 hω hθ0 hθ hzero huniq hd
  dsimp only at h ⊢
  have hv : modelAmp q (hq.memLp_two hρ) ω 0
      (MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ h0 one_le_two) 1 =
      fundAmp q (hq.memLp_two hρ) ω := funext fun t ↦ (fundAmp_def _ _ _ _).symm
  simpa only [hv, laplaceForcing_zero_init, Complex.zero_re, add_zero, one_mul] using h

/-- Exponential radiation-damping asymptotics for `modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 0`
(the inverse Laplace transform of `J_ω V_ω`) given the unique simple pole `-θ`. -/
theorem exists_zero_amp_asymptotics_of_pole {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MeasureTheory.MemExpW1Infty ρ q) {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) {ω θ : ℝ} (hω : ω ≠ 0)
    (hθ0 : 0 ≤ θ) (hθ : θ < ρ / 2)
    (hzero : (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0)
    (huniq : ∀ z : ℂ, -(ρ / 2) ≤ z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ))
    (hd : 1 / 2 ≤ 1 + (deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)).re) :
    let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    let α_J := (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re * resolvResidue q ω θ
    let b_J : ℝ → ℝ := fun t ↦
      modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 0 t - α_J * Real.exp (-θ * t)
    (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b_J ∧
      Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b_J t|) atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (θ * t) * modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 0 t)
        atTop (𝓝 α_J) := by
  simpa only [zero_add] using
    exists_modelAmp_asymptotics_of_pole hρ hq hψ₀ 0 hω hθ0 hθ hzero huniq hd

/-- Uniform resolvent-pole and radiation-damping theorem: for `0 < ρ` and
`hq : MeasureTheory.MemExpW1Infty ρ q`, there exist `ω₀ > 0` and `C > 0` (independent of
`(ψ₀, a₀)`) such that for every `ω ≥ ω₀`, the unique simple pole `-θ` of `laplaceResolv q ω` in
`{z : ℂ | -(ρ / 2) ≤ z.re}` and its residue `r = resolvResidue q ω θ` govern `modelAmp` for all
exponentially localized initial data. -/
theorem exists_pole_and_modelAmp_asymptotics {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        (∀ z : ℂ, -(ρ / 2) ≤ z.re → z + laplaceKernel q ω z = 0 → z = (-(θ : ℝ) : ℂ)) ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) (a₀ : ℝ),
          let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
          let α := (a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) * r
          ∃ b : ℝ → ℝ, Continuous b ∧
            (∀ t : ℝ, modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t =
              α * Real.exp (-θ * t) + b t) ∧
            (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b ∧
              Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b t|) atTop (𝓝 0)) := by
  have hq_int : Integrable q volume := hq.integrable hρ
  have hq_l2 : MemLp q 2 volume := hq.memLp_two hρ
  set ρ₁ : ℝ := 3 * ρ / 4
  have hρ₁ : 0 < ρ₁ := by positivity
  have hqq : MeasureTheory.MemExpW1InftyPos ρ₁ (autoCorr q) := by
    rw [show autoCorr q = fun t : ℝ ↦ ∫ x : ℝ, q (x + t) * q x from funext (autoCorr_def q)]
    exact MeasureTheory.memExpW1InftyPos_autoCorr_of_memExpW1Infty hρ hq (by dsimp [ρ₁]; linarith)
  have hac_cont : ContinuousOn (autoCorr q) (Set.Ici 0) := (continuous_autoCorr hq_l2).continuousOn
  have hbd_ac := hqq.expBoundedOnIci_of_continuousOn hac_cont
  obtain ⟨ω₁, hω₁, C₁, hC₁, hpole⟩ := existsUnique_pole_laplaceResolv_of_memExpW1Infty hρ hq
  obtain ⟨ω₂, _, C₂, _, hK_est⟩ := exists_norm_laplaceKernel_le_div_omega hρ₁ hq_l2 hqq
  obtain ⟨ω₃, _, C₃, _, hK'_est⟩ := exists_norm_deriv_laplaceKernel_le_div_omega hρ₁ hq_l2 hqq
  let C : ℝ := max C₁ (2 * C₃)
  let ω₀ : ℝ := max (max ω₁ (max ω₂ ω₃)) (max (2 * C) (4 * C₂ / ρ₁ + 1))
  have hω₀_pos : 0 < ω₀ := lt_of_lt_of_le hω₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨ω₀, hω₀_pos, C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun ω hω ↦ ?_⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le hω₀_pos hω
  simp only [ω₀, max_le_iff] at hω
  rcases hω with ⟨⟨hω₁_le, hω₂_le, hω₃_le⟩, h2C_le, h4C₂_le⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, huniq, _, hd_re, herr₁⟩ := hpole ω hω₁_le
  have hK0_bd : 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 ≤ C₂ / ω := by
    have hk0 := hK_est ω hω₂_le 0 (by rw [Complex.zero_re]; linarith)
      (by simp [div_nonneg (mul_nonneg zero_le_two (MeasureTheory.expSupNorm_nonneg _ _)) hρ₁.le])
    rwa [laplaceKernel_zero hq_int ω, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hk0
  have hθ_le_half_ρ₁ : θ ≤ ρ₁ / 2 := by
    have hC₁_div : C₁ / ω ≤ 1 := (div_le_one hω_pos).mpr (by linarith [le_max_left C₁ (2 * C₃)])
    have h2C₂_lt : 2 * (C₂ / ω) < ρ₁ / 2 := by
      rw [show 2 * (C₂ / ω) = (2 * C₂) / ω by ring, div_lt_iff₀ hω_pos]
      have hmul := mul_lt_mul_of_pos_right (by linarith : 4 * C₂ / ρ₁ < ω) hρ₁
      rw [div_mul_cancel₀ _ hρ₁.ne'] at hmul; linarith
    linarith [(abs_le.mp herr₁).2,
      mul_le_mul_of_nonneg_right hC₁_div (by positivity : 0 ≤ 2 * Real.pi ^ 2 *
        ‖paperFourierReal q ω‖ ^ 2),
      mul_le_mul_of_nonneg_left hK0_bd zero_le_two]
  have hθ_in_U : ‖(-(θ : ℝ) : ℂ)‖ ≤ 2 * MeasureTheory.expSupNorm ρ₁ (autoCorr q) / ρ₁ := by
    rw [show ‖(-(θ : ℝ) : ℂ)‖ = ‖laplaceKernel q ω (-(θ : ℝ) : ℂ)‖ by
      simpa [norm_neg] using congrArg norm (eq_neg_of_add_eq_zero_left hzero)]
    refine (norm_laplaceKernel_le_of_expBoundedOnIci hbd_ac ω
      (by rw [Complex.neg_re, Complex.ofReal_re]; linarith)).trans ?_
    rw [Complex.neg_re, Complex.ofReal_re]
    exact (div_le_div_of_nonneg_left (MeasureTheory.expSupNorm_nonneg _ _) (by positivity)
      (by linarith : ρ₁ / 2 ≤ -θ + ρ₁)).trans_eq (by ring)
  have hK'_θ : ‖deriv (laplaceKernel q ω) (-(θ : ℝ) : ℂ)‖ ≤ C₃ / ω :=
    hK'_est ω hω₃_le (-(θ : ℝ) : ℂ) (by rw [Complex.neg_re, Complex.ofReal_re]; linarith) hθ_in_U
  set r : ℝ := resolvResidue q ω θ
  have hr_err : |r - 1| ≤ C / ω :=
    (abs_resolvResidue_sub_one_le hd_re).trans ((mul_le_mul_of_nonneg_left hK'_θ zero_le_two).trans
      ((le_of_eq (by ring : 2 * (C₃ / ω) = (2 * C₃) / ω)).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hω_pos.le)))
  have hr_ge_half : 1 / 2 ≤ r := by
    linarith [(abs_le.mp hr_err).1, (div_le_iff₀ hω_pos).mpr (by linarith : C ≤ 1 / 2 * ω)]
  have herr : |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
      (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) :=
    herr₁.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hω_pos.le) (by positivity))
  refine ⟨θ, hθ0, hθ_lt, hzero, huniq, hr_ge_half, herr, hr_err, fun {ψ₀} hψ₀ a₀ ↦ ?_⟩
  let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
  let α : ℝ := (a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) * r
  have hc_amp := continuous_modelAmp q hq_l2 ω ψ₀ hψ₀_l2 a₀
  refine ⟨fun t ↦ modelAmp q hq_l2 ω ψ₀ hψ₀_l2 a₀ t - α * Real.exp (-θ * t), by fun_prop,
    fun _ ↦ by ring,
    (exists_modelAmp_asymptotics_of_pole hρ hq hψ₀ a₀ hω_pos.ne' hθ0 hθ_lt hzero huniq hd_re).1⟩

/-- **Zero-initial-field amplitude asymptotics**: if `0 < ρ` and `e^{ρ|x|} q ∈ W^{1,∞}(ℝ; ℝ)`,
then for all sufficiently large `ω`, the solitary-wave amplitude with `ψ(0) = 0` and `a(0) = a₀`
satisfies `a(t) = a₀ r_ω e^{-θ_ω t} + b_ω(t)`, where `θ_ω = 2π² ‖q̂(ω)‖² (1 + O(1/ω))`,
`r_ω = 1 + O(1/ω)`, and `e^{ρ' t} |b_ω(t)|` is bounded and tends to `0` for every `ρ' < ρ / 2`. -/
theorem exists_modelAmp_zero_init_asymptotics {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ a₀ : ℝ, ∃ b : ℝ → ℝ,
          (∀ t : ℝ, modelAmp q (hq.memLp_two hρ) ω 0 MemLp.zero a₀ t =
            a₀ * r * Real.exp (-θ * t) + b t) ∧
          (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b ∧
            Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b t|) atTop (𝓝 0)) := by
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ := exists_pole_and_modelAmp_asymptotics hρ hq
  have h0 : MemLp (fun x : ℝ ↦ Real.exp (ρ * |x|) • (0 : ℝ → ℂ) x) ⊤ volume := by simp
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, _, hr_half, herr, hr_err, hasymp⟩ := hmain ω hω
  refine ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, fun a₀ ↦ ?_⟩
  obtain ⟨b, _, hb_eq, hb_dec⟩ := hasymp h0 a₀
  refine ⟨b, fun t ↦ ?_, hb_dec⟩
  have h := hb_eq t; simp only [laplaceForcing_zero_init, Complex.zero_re, add_zero] at h; exact h

/-- **General amplitude asymptotics**: if `0 < ρ`, `e^{ρ|x|} q ∈ W^{1,∞}(ℝ; ℝ)`, and
`e^{ρ|x|} ψ₀ ∈ L^∞(ℝ; ℂ)`, then for all sufficiently large `ω`, the solitary-wave amplitude with
`ψ(0) = ψ₀` and `a(0) = a₀` satisfies `a(t) = α e^{-θ_ω t} + b_ω(t)` with
`α = (a₀ + Re J_ω(-θ_ω)) r_ω` and `e^{ρ' t} |b_ω(t)| → 0` for every `ρ' < ρ / 2`. -/
theorem exists_modelAmp_asymptotics {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) :
    let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ a₀ : ℝ,
          ∃ α : ℝ, α = (a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) * r ∧
            ∃ b : ℝ → ℝ,
              (∀ t : ℝ, modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t =
                α * Real.exp (-θ * t) + b t) ∧
              (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b ∧
                Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b t|) atTop (𝓝 0)) := by
  dsimp only
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ := exists_pole_and_modelAmp_asymptotics hρ hq
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, _, hr_half, herr, hr_err, hasymp⟩ := hmain ω hω
  refine ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, fun a₀ ↦ ?_⟩
  obtain ⟨b, _, hb_eq, hb_dec⟩ := hasymp hψ₀ a₀
  exact ⟨(a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) * resolvResidue q ω θ, rfl,
    b, hb_eq, hb_dec⟩

/-- Transfer of amplitude radiation-damping asymptotics to any global solution `(ψ, a)` satisfying
`IsModelSolution q (hq.memLp_two hρ) ω ψ a` with `ψ 0 = hψ₀_l2.toLp ψ₀` and `a 0 = a₀` (covering
`ψ 0 = 0` at `ψ₀ = 0`, where `α = a₀ * r`). -/
theorem exists_isModelSolution_asymptotics {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) :
    let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ → ℝ) (a₀ : ℝ),
          IsModelSolution q (hq.memLp_two hρ) ω ψ a → ψ 0 = hψ₀_l2.toLp ψ₀ → a 0 = a₀ →
            ∃ α : ℝ, α = (a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) * r ∧
              ∃ b : ℝ → ℝ,
                (∀ t : ℝ, a t = α * Real.exp (-θ * t) + b t) ∧
                (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b ∧
                  Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b t|) atTop (𝓝 0)) := by
  dsimp only
  let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ := exists_modelAmp_asymptotics hρ hq hψ₀
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, hasymp⟩ := hmain ω hω
  refine ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, fun ψ a a₀ hsol hψ0 ha0 ↦ ?_⟩
  obtain ⟨α, hα, b, hb_eq, hb_dec⟩ := hasymp a₀
  exact ⟨α, hα, b, fun t ↦ by rw [hsol.eq_modelAmp hψ₀_l2 hψ0 ha0 t, hb_eq t], hb_dec⟩

/-- Concrete Gaussian non-vacuity witness instantiating `exists_modelAmp_asymptotics` on the
nonzero smooth profile `q(x) = exp(-x²)` and initial oscillator field `ψ₀(x) = exp(-x²)` at
exponential decay rate `ρ = 1`. -/
theorem gaussian_modelAmp_asymptotics_witness :
    let q : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2))
    let ψ₀ : ℝ → ℂ := fun x ↦ (Real.exp (-(x ^ 2)) : ℂ)
    ∃ hq : MeasureTheory.MemExpW1Infty 1 q,
      ∃ hψ₀ : MemLp (fun x ↦ Real.exp (1 * |x|) • ψ₀ x) ⊤ volume,
        let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs zero_lt_one hψ₀ one_le_two
        ∃ ω₀ > 0, ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 / 2 ∧ ∃ α : ℝ, ∃ b : ℝ → ℝ,
            (∀ t : ℝ, modelAmp q (hq.memLp_two zero_lt_one) ω ψ₀ hψ₀_l2 1 t =
              α * Real.exp (-θ * t) + b t) ∧
            Tendsto (fun t : ℝ ↦ Real.exp ((1 / 4 : ℝ) * t) * |b t|) atTop (𝓝 0) := by
  dsimp only
  have hq := MeasureTheory.memExpW1Infty_gaussian 1
  have hψ₀ : MemLp
      (fun x : ℝ ↦ Real.exp (1 * |x|) • ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)) ⊤ volume := by
    refine memLp_top_of_bound (by fun_prop : Continuous fun x : ℝ ↦
        Real.exp (1 * |x|) • ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)).aestronglyMeasurable
      (Real.exp (1 / 4)) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x])
  obtain ⟨ω₀, hω₀, _, _, hmain⟩ := exists_modelAmp_asymptotics zero_lt_one hq hψ₀
  refine ⟨hq, hψ₀, ω₀, hω₀, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, _, _, _, _, hasymp⟩ := hmain ω hω
  obtain ⟨α, _, b, hb_eq, hb_dec⟩ := hasymp 1
  exact ⟨θ, hθ0, hθ_lt, α, b, hb_eq, (hb_dec (1 / 4) (by norm_num)).2⟩

end Papers.arxiv_2202_06339
