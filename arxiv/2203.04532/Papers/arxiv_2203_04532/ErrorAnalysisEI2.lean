module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_04532.ErrorAnalysisHelpers
public import Papers.arxiv_2203_04532.Schemes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temporal Truncation Analysis for the Second-Order GSAV-EI2 Scheme (Lemma 3.12)

This module formalizes the $C^2$ regularity bootstrap for exact solutions of the space-discrete
Allen--Cahn ODE (`IsSemidiscreteSolutionOn`) and the second-order midpoint temporal truncation
estimates for the GSAV-EI2 scheme:

1. **$C^2$ Regularity Bootstrap**: `IsSemidiscreteSolutionOn.contDiffOn_two`,
   `IsSemidiscreteSolutionOn.contDiffOn_two_comp`, and
   `IsSemidiscreteSolutionOn.contDiffOn_two_bulkEnergy`.
2. **GSAV-EI2 Midpoint Truncation Residuals and Identities**:
   `gsavEI2MidExact`, `gsavEI2TruncU`, `gsavEI2TruncUAt`, `gsavEI2TruncS`, and the exact one-step
   truncation equations `gsavEI2TruncU_eq`, `gsavEI2TruncUAt_eq`, and `gsavEI2TruncS_eq`.
3. **Second-Order Truncation Bounds (Lemma 3.12 / Appendix A)**:
   `gsavEI2_truncation_bounds` and `gsavEI2_truncation_bounds_at` proving
   $\|R_{2u}^n\| \le C_{e,h} \tau^2$ and $|R_{2s}^n| \le C_{e,h} \tau^2$ with a constant
   $C_{e,h} > 0$ independent of $\tau$ and $n$.

## Main declarations

* `IsSemidiscreteSolutionOn.contDiffOn_two`,
  `IsSemidiscreteSolutionOn.contDiffOn_two_comp`,
  `IsSemidiscreteSolutionOn.contDiffOn_two_bulkEnergy`.
* `gsavEI2MidExact`, `gsavEI2TruncU`, `gsavEI2TruncUAt`, `gsavEI2TruncS`,
  `gsavEI2TruncU_eq`, `gsavEI2TruncUAt_eq`, `gsavEI2TruncS_eq`.
* `gsavEI2_truncation_bounds`, `gsavEI2_truncation_bounds_at`.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`):
  * Section 3.2.2, Eq. (3.35): `gsavEI2MidExact`, `gsavEI2TruncU`,
    `gsavEI2TruncUAt`, `gsavEI2TruncS`, `gsavEI2TruncU_eq`, `gsavEI2TruncUAt_eq`,
    `gsavEI2TruncS_eq`.
  * Lemma 3.12 / Appendix A (, Eq. (3.36) ,
    ): `IsSemidiscreteSolutionOn.contDiffOn_two`, `gsavEI2_truncation_bounds`,
    `gsavEI2_truncation_bounds_at`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2203_04532

open NumericalAnalysis

/-! ### 1. $C^2$ Regularity Bootstrap for Semidiscrete Allen--Cahn Solutions -/

section SemidiscreteRegularity

variable {M : ℕ} [NeZero M]

/-- Regularity bootstrap: if `0 < T`, `f` is `C²` on `ℝ`, and `u_e` solves
`IsSemidiscreteSolutionOn h ε f T u_e`, then `u_e` is `C²` on `[0, T]`. -/
theorem IsSemidiscreteSolutionOn.contDiffOn_two {h ε : ℝ} {f : ℝ → ℝ} {T : ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu : IsSemidiscreteSolutionOn h ε f T u_e) (hT : 0 < T) (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 u_e (Icc 0 T) := by
  have hud := uniqueDiffOn_Icc hT
  have hu1 : ContDiffOn ℝ 1 u_e (Icc 0 T) := hu.contDiffOn_one hf.continuous
  have hdiff : DifferentiableOn ℝ u_e (Icc 0 T) := hu1.differentiableOn one_ne_zero
  let rhs : ℝ → ZMod M × ZMod M → ℝ := fun t ↦
    ε ^ 2 • (discreteLaplacian M h *ᵥ u_e t) + fun p ↦ f (u_e t p)
  have hderiv : Set.EqOn (derivWithin u_e (Icc 0 T)) rhs (Icc 0 T) := fun t ht ↦
    (hu t ht).hasDerivWithinAt.derivWithin (hud.uniqueDiffWithinAt ht)
  have hcd1_lap : ContDiffOn ℝ 1 (fun t ↦ ε ^ 2 • (discreteLaplacian M h *ᵥ u_e t)) (Icc 0 T) := by
    rw [contDiffOn_pi]
    intro p
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact contDiffOn_const.mul (ContDiffOn.sum fun q _ ↦
      contDiffOn_const.mul ((contDiffOn_pi.mp hu1) q))
  have hcd1_f : ContDiffOn ℝ 1 (fun t p ↦ f (u_e t p)) (Icc 0 T) :=
    contDiffOn_comp_grid (hf.of_le (by norm_num)) hu1
  have hcd1_rhs : ContDiffOn ℝ 1 rhs (Icc 0 T) := hcd1_lap.add hcd1_f
  change ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u_e (Icc 0 T)
  rw [contDiffOn_succ_iff_derivWithin hud]
  exact ⟨hdiff, fun htop ↦ absurd htop (by decide), hcd1_rhs.congr fun t ht ↦ hderiv ht⟩

/-- Time-regularity of the composed nonlinear reaction `t ↦ (fun p ↦ f (u_e t p))` on `[0, T]`
when `0 < T`, `f` is `C²`, and `u_e` solves `IsSemidiscreteSolutionOn h ε f T u_e`. -/
theorem IsSemidiscreteSolutionOn.contDiffOn_two_comp {h ε : ℝ} {f : ℝ → ℝ} {T : ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu : IsSemidiscreteSolutionOn h ε f T u_e) (hT : 0 < T) (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 (fun t p ↦ f (u_e t p)) (Icc 0 T) :=
  contDiffOn_comp_grid hf (hu.contDiffOn_two hT hf)

/-- Time-regularity of the discrete bulk energy `t ↦ bulkEnergy h F (u_e t)` on `[0, T]` when
`0 < T`, `F' = -f`, `f` is `C²`, and `u_e` solves `IsSemidiscreteSolutionOn h ε f T u_e`. -/
theorem IsSemidiscreteSolutionOn.contDiffOn_two_bulkEnergy {h ε : ℝ} {F f : ℝ → ℝ} {T : ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hu : IsSemidiscreteSolutionOn h ε f T u_e) (hT : 0 < T)
    (hF : ∀ x : ℝ, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 2 (fun t ↦ bulkEnergy h F (u_e t)) (Icc 0 T) :=
  contDiffOn_bulkEnergy h hF (hf.of_le (by norm_num)) (hu.contDiffOn_two hT hf)

end SemidiscreteRegularity

/-! ### 2. GSAV-EI2 Midpoint Truncation Residuals and Exact Step Identities -/

section EI2Truncation

variable {M : ℕ} [NeZero M]

/-- Exact-solution midpoint state $(\widetilde{u}_{h,e}^{n+1/2}, \widetilde{s}_{h,e}^{n+1/2})$
at step $n$. -/
noncomputable def gsavEI2MidExact (h : ℝ) (F : ℝ → ℝ) (u_e : ℝ → ZMod M × ZMod M → ℝ)
    (τ : ℝ) (n : ℕ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  let t0 := (n : ℝ) * τ
  let t1 := ((n + 1 : ℕ) : ℝ) * τ
  ((1 / 2 : ℝ) • (u_e t0 + u_e t1), (bulkEnergy h F (u_e t0) + bulkEnergy h F (u_e t1)) / 2)

theorem gsavEI2MidExact_def (h : ℝ) (F : ℝ → ℝ) (u_e : ℝ → ZMod M × ZMod M → ℝ)
    (τ : ℝ) (n : ℕ) :
    gsavEI2MidExact h F u_e τ n =
      ((1 / 2 : ℝ) • (u_e ((n : ℝ) * τ) + u_e (((n + 1 : ℕ) : ℝ) * τ)),
        (bulkEnergy h F (u_e ((n : ℝ) * τ)) +
          bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ))) / 2) := rfl

/-- Exact-solution midpoint truncation residual $R_{2u}^n$ for the $u$-equation of GSAV-EI2
evaluated at the midpoint average $(\widetilde{u}_{h,e}^{n+1/2}, \widetilde{s}_{h,e}^{n+1/2})$. -/
noncomputable def gsavEI2TruncU (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) : ZMod M × ZMod M → ℝ :=
  let mid := gsavEI2MidExact h F u_e τ n
  let L_mid := gsavLinearOp M h ε κ (gsavFactor h F σ mid.1 mid.2)
  let N_mid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
  τ⁻¹ • (u_e (((n + 1 : ℕ) : ℝ) * τ) - (NormedSpace.exp (-τ • L_mid) *ᵥ u_e ((n : ℝ) * τ) +
    τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ N_mid)))

theorem gsavEI2TruncU_def (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    gsavEI2TruncU h ε κ τ F f σ u_e n =
      let mid := gsavEI2MidExact h F u_e τ n
      let L_mid := gsavLinearOp M h ε κ (gsavFactor h F σ mid.1 mid.2)
      let N_mid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
      τ⁻¹ • (u_e (((n + 1 : ℕ) : ℝ) * τ) - (NormedSpace.exp (-τ • L_mid) *ᵥ u_e ((n : ℝ) * τ) +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ N_mid))) := rfl

/-- Exact-solution midpoint truncation residual $R_{2s}^n$ for the auxiliary scalar equation of
GSAV-EI2. -/
noncomputable def gsavEI2TruncS (h τ : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) : ℝ :=
  let mid := gsavEI2MidExact h F u_e τ n
  τ⁻¹ * (bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ)) - (bulkEnergy h F (u_e ((n : ℝ) * τ)) -
    gsavFactor h F σ mid.1 mid.2 *
      discInner h (fun p ↦ f (mid.1 p)) (u_e (((n + 1 : ℕ) : ℝ) * τ) - u_e ((n : ℝ) * τ))))

theorem gsavEI2TruncS_def (h τ : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    gsavEI2TruncS h τ F f σ u_e n =
      let mid := gsavEI2MidExact h F u_e τ n
      τ⁻¹ * (bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ)) - (bulkEnergy h F (u_e ((n : ℝ) * τ)) -
        gsavFactor h F σ mid.1 mid.2 *
          discInner h (fun p ↦ f (mid.1 p))
            (u_e (((n + 1 : ℕ) : ℝ) * τ) - u_e ((n : ℝ) * τ)))) := rfl

/-- Exact one-step $u$-truncation identity for GSAV-EI2 when `τ ≠ 0`. -/
theorem gsavEI2TruncU_eq {h ε κ τ : ℝ} (hτ : τ ≠ 0) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    let mid := gsavEI2MidExact h F u_e τ n
    let L_mid := gsavLinearOp M h ε κ (gsavFactor h F σ mid.1 mid.2)
    let N_mid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
    u_e (((n + 1 : ℕ) : ℝ) * τ) = NormedSpace.exp (-τ • L_mid) *ᵥ u_e ((n : ℝ) * τ) +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ N_mid) +
      τ • gsavEI2TruncU h ε κ τ F f σ u_e n := by
  intro mid L_mid N_mid
  rw [gsavEI2TruncU_def]
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]
  abel

/-- Exact one-step $s$-truncation identity for GSAV-EI2 when `τ ≠ 0`. -/
theorem gsavEI2TruncS_eq {h τ : ℝ} (hτ : τ ≠ 0) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    let mid := gsavEI2MidExact h F u_e τ n
    bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ)) = bulkEnergy h F (u_e ((n : ℝ) * τ)) -
      gsavFactor h F σ mid.1 mid.2 *
        discInner h (fun p ↦ f (mid.1 p)) (u_e (((n + 1 : ℕ) : ℝ) * τ) - u_e ((n : ℝ) * τ)) +
      τ * gsavEI2TruncS h τ F f σ u_e n := by
  intro mid
  rw [gsavEI2TruncS_def]
  change bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ)) = bulkEnergy h F (u_e ((n : ℝ) * τ)) -
    gsavFactor h F σ mid.1 mid.2 *
      discInner h (fun p ↦ f (mid.1 p)) (u_e (((n + 1 : ℕ) : ℝ) * τ) - u_e ((n : ℝ) * τ)) +
    τ * (τ⁻¹ * (bulkEnergy h F (u_e (((n + 1 : ℕ) : ℝ) * τ)) - (bulkEnergy h F (u_e ((n : ℝ) * τ)) -
      gsavFactor h F σ mid.1 mid.2 *
        discInner h (fun p ↦ f (mid.1 p)) (u_e (((n + 1 : ℕ) : ℝ) * τ) - u_e ((n : ℝ) * τ)))))
  field_simp [hτ]
  ring

end EI2Truncation

/-! ### 3. Second-Order Truncation Error Bounds (Lemma 3.12 / Appendix A) -/

section TruncationBounds

variable {M : ℕ} [NeZero M]

private lemma gsavEI2TruncU_eq_integral {h ε κ τ T : ℝ} {F f σ : ℝ → ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hτ : 0 < τ) (hf : Continuous f) (hσ : IsGSAVSigma σ)
    (hu : IsSemidiscreteSolutionOn h ε f T u_e)
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) * τ ≤ T) :
    let t0 := (n : ℝ) * τ
    let mid := gsavEI2MidExact h F u_e τ n
    let L_mid := gsavLinearOp M h ε κ (gsavFactor h F σ mid.1 mid.2)
    let N_mid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
    let q : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      gsavNonlinearOp h F f σ κ mid.1 mid.2 (u_e (t0 + θ)) (bulkEnergy h F (u_e (t0 + θ)))
    gsavEI2TruncU h ε κ τ F f σ u_e n =
      τ⁻¹ • ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ (q θ - N_mid) := by
  intro t0 mid L_mid N_mid q
  let t1 : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  let g_mid : ℝ := gsavFactor h F σ mid.1 mid.2
  have ht1_eq : t0 + τ = t1 := by dsimp only [t0, t1]; push_cast; ring
  have ht_mem : ∀ θ ∈ Icc 0 τ, t0 + θ ∈ Icc 0 T := fun θ hθ ↦
    ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hτ.le, hθ.1], by linarith [hθ.2, ht1_eq, hn]⟩
  have hq_eq : ∀ θ : ℝ,
      q θ = (fun p ↦ f (u_e (t0 + θ) p)) + (κ * g_mid) • u_e (t0 + θ) := by
    intro θ
    ext p
    have hg_one : gsavFactor h F σ (u_e (t0 + θ)) (bulkEnergy h F (u_e (t0 + θ))) = 1 :=
      gsavFactor_self_bulkEnergy (hσ.ne_zero _)
    simp only [q, gsavNonlinearOp_apply, hg_one, one_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, g_mid]
  have hz_cont : ContinuousOn (fun θ ↦ u_e (t0 + θ)) (Icc 0 τ) := fun θ hθ ↦
    ((hu (t0 + θ) (ht_mem θ hθ)).continuousAt.comp_continuousWithinAt
      (continuous_const.add continuous_id).continuousAt.continuousWithinAt)
  have hq_cont : ContinuousOn q (Icc 0 τ) := by
    have heq : q = fun θ ↦ (fun p ↦ f (u_e (t0 + θ) p)) + (κ * g_mid) • u_e (t0 + θ) :=
      funext hq_eq
    rw [heq]
    refine ContinuousOn.add (continuousOn_pi.mpr fun p ↦
      hf.comp_continuousOn ((continuous_apply p).comp_continuousOn hz_cont)) ?_
    exact hz_cont.const_smul (κ * g_mid)
  have hz_deriv : ∀ θ ∈ Icc 0 τ,
      HasDerivAt (fun s ↦ u_e (t0 + s)) (-(L_mid *ᵥ u_e (t0 + θ)) + q θ) θ := by
    intro θ hθ
    have hadd : HasDerivAt (fun s : ℝ ↦ t0 + s) 1 θ := (hasDerivAt_id θ).const_add t0
    have hd := (hu (t0 + θ) (ht_mem θ hθ)).scomp θ hadd
    have h1 : (1 : ℝ) • (ε ^ 2 • (discreteLaplacian M h *ᵥ u_e (t0 + θ)) +
        fun p ↦ f (u_e (t0 + θ) p)) = -(L_mid *ᵥ u_e (t0 + θ)) + q θ := by
      rw [one_smul]
      have hsplit := neg_gsavLinearOp_mulVec_add_gsavNonlinearOp (M := M) h ε F f σ κ
        mid.1 mid.2 (u_e (t0 + θ)) (bulkEnergy h F (u_e (t0 + θ)))
      have hg_one : gsavFactor h F σ (u_e (t0 + θ)) (bulkEnergy h F (u_e (t0 + θ))) = 1 :=
        gsavFactor_self_bulkEnergy (hσ.ne_zero _)
      simpa only [L_mid, q, hg_one, one_mul] using hsplit.symm
    exact h1 ▸ hd
  have hduh := duhamel_step_of_hasDerivAt_Icc L_mid hτ.le hq_cont hz_deriv
  simp only [add_zero] at hduh
  rw [ht1_eq] at hduh
  have hconst := duhamel_const_forcing_eq L_mid τ N_mid
  have hint_q : IntervalIntegrable
      (fun θ ↦ NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ q θ) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hτ.le ?_
    refine continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L_mid) := by
      open scoped Matrix.Norms.Operator in
      exact (differentiable_exp_smul_const ℝ L_mid).continuous.comp
        (continuous_const.sub continuous_id).neg
    exact (hexp.matrix_elem p j).continuousOn.mul ((continuous_apply j).comp_continuousOn hq_cont)
  have hint_N : IntervalIntegrable
      (fun θ ↦ NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ N_mid) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hτ.le ?_
    refine continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L_mid) := by
      open scoped Matrix.Norms.Operator in
      exact (differentiable_exp_smul_const ℝ L_mid).continuous.comp
        (continuous_const.sub continuous_id).neg
    exact (hexp.matrix_elem p j).continuousOn.mul continuousOn_const
  rw [gsavEI2TruncU_def]
  dsimp only
  have hsub : u_e t1 - (NormedSpace.exp (-τ • L_mid) *ᵥ u_e t0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ N_mid)) =
      ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ (q θ - N_mid) := by
    calc u_e t1 - (NormedSpace.exp (-τ • L_mid) *ᵥ u_e t0 +
          τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ N_mid))
        = (∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ q θ) -
            ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ N_mid := by
          rw [hduh, ← hconst]; abel
      _ = ∫ θ in (0 : ℝ)..τ, (NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ q θ -
            NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ N_mid) :=
          (intervalIntegral.integral_sub hint_q hint_N).symm
      _ = ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ (q θ - N_mid) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [← Matrix.mulVec_sub]
  change τ⁻¹ • (u_e t1 - (NormedSpace.exp (-τ • L_mid) *ᵥ u_e t0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_mid) *ᵥ N_mid))) = _
  rw [hsub]

private lemma scalar_antideriv_midpoint_sub_abs_le {B M_f2 : ℝ}
    {F f : ℝ → ℝ} (hF : ∀ x : ℝ, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 2 f)
    (hf2 : ∀ x ∈ Icc (-B) B, |iteratedDeriv 2 f x| ≤ M_f2)
    {a b : ℝ} (ha : a ∈ Icc (-B) B) (hb : b ∈ Icc (-B) B) :
    |F b - F a + f ((a + b) / 2) * (b - a)| ≤ (7 / 24 : ℝ) * M_f2 * |b - a| ^ 3 := by
  let ψ : ℝ → ℝ := fun θ ↦ f (a + θ * (b - a))
  have hψ_cd2 : ContDiffOn ℝ 2 ψ (Icc 0 1) := by
    have hlin : ContDiff ℝ 2 (fun θ : ℝ ↦ a + θ * (b - a)) :=
      contDiff_const.add (contDiff_id.mul contDiff_const)
    exact (hf.comp hlin).contDiffOn
  have hF_ftc : F b - F a = -(b - a) * ∫ θ in (0 : ℝ)..1, ψ θ := by
    let G : ℝ → ℝ := fun θ ↦ F (a + θ * (b - a))
    have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (-(b - a) * ψ θ) θ := fun θ _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (b - a) θ := by
        simpa using ((hasDerivAt_id θ).mul_const (b - a)).const_add a
      exact ((hF (a + θ * (b - a))).comp θ harg).congr_deriv (by dsimp only [ψ]; ring)
    have hG_int : IntervalIntegrable (fun θ ↦ -(b - a) * ψ θ) volume 0 1 :=
      (Continuous.const_mul (hf.continuous.comp
        (continuous_const.add (continuous_id.mul continuous_const))) _).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int
    rw [intervalIntegral.integral_const_mul] at hftc
    have hG1 : G 1 = F b := by simp only [G, one_mul, add_sub_cancel]
    have hG0 : G 0 = F a := by simp only [G, zero_mul, add_zero]
    rw [hG1, hG0] at hftc
    exact hftc.symm
  have hψ_mid : ψ (1 / 2) = f ((a + b) / 2) := by
    dsimp only [ψ]; congr 1; ring
  have hrew : F b - F a + f ((a + b) / 2) * (b - a) =
      -(b - a) * ∫ θ in (0 : ℝ)..1, (ψ θ - ψ (1 / 2)) := by
    rw [hF_ftc, ← hψ_mid, intervalIntegral.integral_sub
      (hψ_cd2.continuousOn.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    ring
  have hψ_deriv2 : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 2 ψ (Icc 0 1) θ‖ ≤ (b - a) ^ 2 * M_f2 := by
    intro θ hθ
    have hψ_cd_all : ContDiff ℝ 2 ψ :=
      hf.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    have hEq_within := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hψ_cd_all.contDiffAt) hθ
    have hderiv1 : deriv ψ = fun s : ℝ ↦ (b - a) * deriv f (a + s * (b - a)) := by
      ext s
      have harg : HasDerivAt (fun t : ℝ ↦ a + t * (b - a)) (b - a) s := by
        simpa using ((hasDerivAt_id s).mul_const (b - a)).const_add a
      have hf1 : DifferentiableAt ℝ f (a + s * (b - a)) :=
        (hf.differentiable (by norm_num)).differentiableAt
      exact ((hf1.hasDerivAt.comp s harg).congr_deriv (by ring)).deriv
    have hderiv2 : deriv (deriv ψ) θ = (b - a) ^ 2 * deriv (deriv f) (a + θ * (b - a)) := by
      rw [hderiv1]
      have harg : HasDerivAt (fun t : ℝ ↦ a + t * (b - a)) (b - a) θ := by
        simpa using ((hasDerivAt_id θ).mul_const (b - a)).const_add a
      have hf_deriv_cd : ContDiff ℝ 1 (deriv f) := by
        change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f at hf
        rw [contDiff_succ_iff_deriv] at hf
        exact hf.2.2
      have hf_deriv_diff : DifferentiableAt ℝ (deriv f) (a + θ * (b - a)) :=
        (hf_deriv_cd.differentiable one_ne_zero).differentiableAt
      have hcomp := (hf_deriv_diff.hasDerivAt.comp θ harg).const_mul (b - a)
      exact (hcomp.congr_deriv (by ring)).deriv
    have hpt_mem : a + θ * (b - a) ∈ Icc (-B) B := by
      refine ⟨by nlinarith [ha.1, hb.1, hθ.1, hθ.2], by nlinarith [ha.2, hb.2, hθ.1, hθ.2]⟩
    have hit2 : iteratedDeriv 2 ψ θ = deriv (deriv ψ) θ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hit2_f : iteratedDeriv 2 f (a + θ * (b - a)) = deriv (deriv f) (a + θ * (b - a)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hEq_within, hit2, hderiv2, Real.norm_eq_abs, abs_mul, abs_pow, sq_abs, ← hit2_f]
    exact mul_le_mul_of_nonneg_left (hf2 _ hpt_mem) (sq_nonneg _)
  have hint_sub := norm_intervalIntegral_sub_midpoint_le (a := (0 : ℝ)) (b := 1)
    (t := 0) (τ := 1) zero_lt_one zero_le_one hψ_cd2 hψ_deriv2
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  have hmid_sub := norm_midpoint_avg_sub_le (a := (0 : ℝ)) (b := 1)
    (t := 0) (τ := 1) zero_lt_one zero_le_one hψ_cd2 hψ_deriv2
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
  simp only [zero_add, one_pow, mul_one, smul_eq_mul, Real.norm_eq_abs] at hint_sub hmid_sub
  have hint_mid : |∫ θ in (0 : ℝ)..1, (ψ θ - ψ (1 / 2))| ≤
      (7 / 24 : ℝ) * ((b - a) ^ 2 * M_f2) := by
    have heq_int : ∫ θ in (0 : ℝ)..1, (ψ θ - ψ (1 / 2)) =
        (∫ θ in (0 : ℝ)..1, (ψ θ - (1 / 2 : ℝ) * (ψ 0 + ψ 1))) +
          ((1 / 2 : ℝ) * (ψ 0 + ψ 1) - ψ (1 / 2)) := by
      have h1 : IntervalIntegrable (fun θ ↦ ψ θ - (1 / 2 : ℝ) * (ψ 0 + ψ 1)) volume 0 1 :=
        (hψ_cd2.continuousOn.intervalIntegrable_of_Icc zero_le_one).sub intervalIntegrable_const
      have hconst1 : ∫ _θ in (0 : ℝ)..1, ((1 / 2 : ℝ) * (ψ 0 + ψ 1) - ψ (1 / 2)) =
          (1 / 2 : ℝ) * (ψ 0 + ψ 1) - ψ (1 / 2) := by simp
      rw [← hconst1, ← intervalIntegral.integral_add h1 intervalIntegrable_const]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [heq_int]
    calc |(∫ θ in (0 : ℝ)..1, (ψ θ - (1 / 2 : ℝ) * (ψ 0 + ψ 1))) +
            ((1 / 2 : ℝ) * (ψ 0 + ψ 1) - ψ (1 / 2))|
        ≤ |∫ θ in (0 : ℝ)..1, (ψ θ - (1 / 2 : ℝ) * (ψ 0 + ψ 1))| +
            |(1 / 2 : ℝ) * (ψ 0 + ψ 1) - ψ (1 / 2)| := abs_add_le _ _
      _ ≤ (b - a) ^ 2 * M_f2 / 6 + (b - a) ^ 2 * M_f2 / 8 := add_le_add hint_sub hmid_sub
      _ = (7 / 24 : ℝ) * ((b - a) ^ 2 * M_f2) := by ring
  rw [hrew, abs_mul, abs_neg]
  calc |b - a| * |∫ θ in (0 : ℝ)..1, (ψ θ - ψ (1 / 2))|
      ≤ |b - a| * ((7 / 24 : ℝ) * ((b - a) ^ 2 * M_f2)) :=
        mul_le_mul_of_nonneg_left hint_mid (abs_nonneg _)
    _ = (7 / 24 : ℝ) * M_f2 * |b - a| ^ 3 := by rw [← sq_abs (b - a)]; ring

/-- Second-order temporal truncation error bounds $\|R_{2u}^n\| \le C_{e,h} \tau^2$ and
$|R_{2s}^n| \le C_{e,h} \tau^2$ for the GSAV-EI2 midpoint scheme along any semidiscrete solution
`u_e`, with $C_{e,h} > 0$ independent of $\tau$ and $n$. -/
theorem gsavEI2_truncation_bounds {h ε κ T : ℝ} {F f σ : ℝ → ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hh : 0 < h) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hF : ∀ x : ℝ, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 2 f) (hσ : IsGSAVSigma σ)
    (hu : IsSemidiscreteSolutionOn h ε f T u_e) :
    ∃ C_eh > 0, ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      discL2Norm h (gsavEI2TruncU h ε κ τ F f σ u_e n) ≤ C_eh * τ ^ 2 ∧
        |gsavEI2TruncS h τ F f σ u_e n| ≤ C_eh * τ ^ 2 := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hu_cd2 := hu.contDiffOn_two hT hf
  have hf_cd2 := hu.contDiffOn_two_comp hT hf
  have hs_cd2 := hu.contDiffOn_two_bulkEnergy hT hF hf
  let s_e : ℝ → ℝ := fun t ↦ bulkEnergy h F (u_e t)
  let F_e : ℝ → ZMod M × ZMod M → ℝ := fun t p ↦ f (u_e t p)
  obtain ⟨B_u_raw, hB_u_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cd2.continuousOn
  let B_u : ℝ := max B_u_raw 0
  have hB_u_nn : 0 ≤ B_u := le_max_right _ _
  have hu_bd : ∀ t ∈ Icc 0 T, discLinfNorm (u_e t) ≤ B_u := fun t ht ↦ by
    rw [discLinfNorm_def]
    exact (hB_u_raw t ht).trans (le_max_left _ _)
  let C_star : ℝ := bulkEnergyBound M h B_u F
  have hC_star_nn : 0 ≤ C_star := bulkEnergyBound_nonneg M h hB_u_nn F
  have hC_star_le : -C_star ≤ C_star := by linarith
  obtain ⟨_, _, G_hi, hG_hi, hG_bd⟩ := exists_sav_ratio_bounds (M := M) (h := h) (β := B_u)
    hC_star_le hF_cont hσ.pos hσ.contDiff
  obtain ⟨K_σ, hK_σ, hσ_div⟩ := exists_abs_sigma_div_sub_one_le hC_star_le hσ.pos hσ.contDiff
  obtain ⟨K_u_lip, hK_u_lip, hu_lip⟩ := exists_norm_sub_le_of_contDiffOn_one hT.le
    (hu_cd2.of_le (by norm_num))
  obtain ⟨K_u1, hK_u1, K_u2, hK_u2, hu_mid⟩ := exists_midpoint_quadrature_bounds hT.le hu_cd2
  obtain ⟨K_f1, hK_f1, K_f2, hK_f2, hf_mid⟩ := exists_midpoint_quadrature_bounds hT.le hf_cd2
  obtain ⟨K_s1, _, K_s2, hK_s2, hs_mid⟩ := exists_midpoint_quadrature_bounds hT.le hs_cd2
  let F0 : ℝ := c0NormOn B_u f
  let L_f : ℝ := c0NormOn B_u (deriv f)
  let M_f2 : ℝ := c0NormOn B_u (iteratedDeriv 2 f)
  have hF0_nn : 0 ≤ F0 := c0NormOn_nonneg hB_u_nn f
  have hL_f_nn : 0 ≤ L_f := c0NormOn_nonneg hB_u_nn (deriv f)
  have hM_f2_nn : 0 ≤ M_f2 := c0NormOn_nonneg hB_u_nn (iteratedDeriv 2 f)
  have hf_lip : ∀ x ∈ Icc (-B_u) B_u, ∀ y ∈ Icc (-B_u) B_u, |f x - f y| ≤ L_f * |x - y| :=
    fun x hx y hy ↦ by
      simpa only [Real.norm_eq_abs] using (convex_Icc (-B_u) B_u).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (hf.differentiable (by norm_num)).differentiableAt)
        (fun z hz ↦ by
          simpa only [Real.norm_eq_abs] using
            abs_le_c0NormOn (hf.continuous_deriv (by norm_num)).continuousOn hz)
        hy hx
  have hf2_bd : ∀ x ∈ Icc (-B_u) B_u, |iteratedDeriv 2 f x| ≤ M_f2 := fun x hx ↦
    abs_le_c0NormOn (hf.continuous_iteratedDeriv (m := 2) (by norm_num)).continuousOn hx
  let M_h : ℝ := G_hi * κ + 8 * ε ^ 2 / h ^ 2
  have hM_h_nn : 0 ≤ M_h := by positivity
  let C_g1 : ℝ := K_σ * (K_s2 + (M * h) ^ 2 * F0 * K_u2)
  let C_1 : ℝ := K_f2 + L_f * K_u2 + C_g1 * F0
  let C_R1 : ℝ := (K_f2 + κ * G_hi * K_u2 + C_1) * ((M : ℝ) * h)
  let C_q : ℝ := (K_f1 + κ * G_hi * K_u1 + C_1 * T) * ((M : ℝ) * h)
  let C_R2 : ℝ := (1 / 2 : ℝ) * M_h * C_q
  let C_u : ℝ := C_R1 + C_R2
  let C_s : ℝ := h ^ 2 * (M : ℝ) ^ 2 * ((7 / 24 : ℝ) * M_f2 * K_u_lip ^ 3) +
    C_g1 * (F0 * ((M : ℝ) * h)) * (K_u_lip * ((M : ℝ) * h))
  let C_eh : ℝ := max 1 (max C_u C_s)
  refine ⟨C_eh, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun τ hτ n hn ↦ ?_⟩
  let t0 : ℝ := (n : ℝ) * τ
  let t1 : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  have ht1_eq : t0 + τ = t1 := by dsimp only [t0, t1]; push_cast; ring
  have ht0_mem : t0 ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le, by linarith⟩
  have ht1_mem : t1 ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hτ.le, hn⟩
  have htm_mem : t0 + τ / 2 ∈ Icc 0 T := ⟨by linarith [ht0_mem.1], by linarith [ht1_mem.2, ht1_eq]⟩
  have hτ_le_T : τ ≤ T := by linarith [ht0_mem.1, ht1_mem.2, ht1_eq]
  let mid : (ZMod M × ZMod M → ℝ) × ℝ := gsavEI2MidExact h F u_e τ n
  let u_mid : ZMod M × ZMod M → ℝ := mid.1
  let s_mid : ℝ := mid.2
  let g_mid : ℝ := gsavFactor h F σ u_mid s_mid
  let L_mid : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ := gsavLinearOp M h ε κ g_mid
  let N_mid : ZMod M × ZMod M → ℝ := gsavNonlinearOp h F f σ κ u_mid s_mid u_mid s_mid
  have hu_mid_inf : discLinfNorm u_mid ≤ B_u := by
    rw [show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, discLinfNorm_smul,
      abs_of_nonneg (by positivity)]
    have hadd := (discLinfNorm_add_le (u_e t0) (u_e t1)).trans
      (add_le_add (hu_bd t0 ht0_mem) (hu_bd t1 ht1_mem))
    linarith
  have hs_mid_mem : s_mid ∈ Icc (-C_star) C_star := by
    have hs0 := abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont (hu_bd t0 ht0_mem))
    have hs1 := abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont (hu_bd t1 ht1_mem))
    exact ⟨by dsimp only [s_mid, mid, gsavEI2MidExact, s_e]; linarith,
      by dsimp only [s_mid, mid, gsavEI2MidExact, s_e]; linarith⟩
  have hE_mid_mem : bulkEnergy h F u_mid ∈ Icc (-C_star) C_star :=
    abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont hu_mid_inf)
  have hg_mid_pos : 0 < g_mid := gsavFactor_pos hσ.pos u_mid s_mid
  have hg_mid_le : g_mid ≤ G_hi := (hG_bd u_mid s_mid hu_mid_inf hs_mid_mem).2
  obtain ⟨hu_q1, hu_q2, hu_qint⟩ := hu_mid t0 τ hτ.le ht0_mem (ht1_eq ▸ ht1_mem)
  obtain ⟨hf_q1, hf_q2, hf_qint⟩ := hf_mid t0 τ hτ.le ht0_mem (ht1_eq ▸ ht1_mem)
  obtain ⟨_, hs_q2, _⟩ := hs_mid t0 τ hτ.le ht0_mem (ht1_eq ▸ ht1_mem)
  have hg_sub_one : |g_mid - 1| ≤ C_g1 * τ ^ 2 := by
    have hrat := hσ_div s_mid hs_mid_mem (bulkEnergy h F u_mid) hE_mid_mem
    have hs_split : |s_mid - bulkEnergy h F u_mid| ≤
        |s_mid - s_e (t0 + τ / 2)| +
          |bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid| := by
      have heq : s_mid - bulkEnergy h F u_mid =
          (s_mid - s_e (t0 + τ / 2)) +
            (bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid) := by
        dsimp only [s_e]; ring
      rw [heq]
      exact abs_add_le _ _
    have hs_t1 : |s_mid - s_e (t0 + τ / 2)| ≤ K_s2 * τ ^ 2 := by
      rw [show s_mid = (s_e t0 + s_e t1) / 2 from rfl, ← ht1_eq]
      simpa only [s_e, smul_eq_mul, Real.norm_eq_abs, one_div, inv_mul_eq_div, add_div] using hs_q2
    have hE_lip := bulkEnergy_sub_abs_le (M := M) hh.le hB_u_nn hF hf.continuous.continuousOn
      (hu_bd (t0 + τ / 2) htm_mem) hu_mid_inf
    have hu_mid_l2 : discL2Norm h (u_e (t0 + τ / 2) - u_mid) ≤ K_u2 * ((M : ℝ) * h) * τ ^ 2 := by
      have hlinf : discLinfNorm (u_e (t0 + τ / 2) - u_mid) ≤ K_u2 * τ ^ 2 := by
        rw [discLinfNorm_def, norm_sub_rev,
          show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
        exact hu_q2
      calc discL2Norm h (u_e (t0 + τ / 2) - u_mid)
          ≤ discLinfNorm (u_e (t0 + τ / 2) - u_mid) * ((M : ℝ) * h) :=
            discL2Norm_le_discLinfNorm_mul hh.le _
        _ ≤ (K_u2 * τ ^ 2) * ((M : ℝ) * h) := mul_le_mul_of_nonneg_right hlinf (by positivity)
        _ = K_u2 * ((M : ℝ) * h) * τ ^ 2 := by ring
    have hs_t2 : |bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid| ≤
        (M * h) ^ 2 * F0 * K_u2 * τ ^ 2 := by
      calc |bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid|
          ≤ ((M : ℝ) * h) * F0 * discL2Norm h (u_e (t0 + τ / 2) - u_mid) := hE_lip
        _ ≤ ((M : ℝ) * h) * F0 * (K_u2 * ((M : ℝ) * h) * τ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_mid_l2 (by positivity)
        _ = (M * h) ^ 2 * F0 * K_u2 * τ ^ 2 := by ring
    calc |g_mid - 1| ≤ K_σ * |s_mid - bulkEnergy h F u_mid| := hrat
      _ ≤ K_σ * (K_s2 * τ ^ 2 + (M * h) ^ 2 * F0 * K_u2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_left (hs_split.trans (add_le_add hs_t1 hs_t2)) hK_σ.le
      _ = C_g1 * τ ^ 2 := by dsimp only [C_g1]; ring
  have hnorm_fu_mid : discLinfNorm (fun p ↦ f (u_mid p)) ≤ F0 := by
    rw [discLinfNorm_le_iff hF0_nn]
    intro p
    exact abs_le_c0NormOn hf.continuous.continuousOn
      (abs_le.mp ((abs_apply_le_discLinfNorm u_mid p).trans hu_mid_inf))
  -- Bounds for the $u$-truncation residual $R_{2u}^n$
  have hRu_bound : discL2Norm h (gsavEI2TruncU h ε κ τ F f σ u_e n) ≤ C_u * τ ^ 2 := by
    let q : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      gsavNonlinearOp h F f σ κ u_mid s_mid (u_e (t0 + θ)) (bulkEnergy h F (u_e (t0 + θ)))
    have htrunc_int := gsavEI2TruncU_eq_integral (M := M) (h := h) (ε := ε) (κ := κ) (F := F)
      hτ hf.continuous hσ hu hn
    dsimp only at htrunc_int
    let A : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      F_e (t0 + θ) - (1 / 2 : ℝ) • (F_e t0 + F_e t1)
    let B : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      (κ * g_mid) • (u_e (t0 + θ) - u_mid)
    let Cvec : ZMod M × ZMod M → ℝ :=
      ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - (fun p ↦ f (u_mid p))) +
        (1 - g_mid) • (fun p ↦ f (u_mid p))
    have hq_split : ∀ θ : ℝ, q θ - N_mid = A θ + B θ + Cvec := by
      intro θ
      ext p
      have hg_one : gsavFactor h F σ (u_e (t0 + θ)) (bulkEnergy h F (u_e (t0 + θ))) = 1 :=
        gsavFactor_self_bulkEnergy (hσ.ne_zero _)
      simp only [q, N_mid, A, B, Cvec, F_e, gsavNonlinearOp_apply, hg_one, one_mul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g_mid]
      ring
    have hCvec_inf : discLinfNorm Cvec ≤ C_1 * τ ^ 2 := by
      have h1 : discLinfNorm ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) ≤
          K_f2 * τ ^ 2 := by
        rw [discLinfNorm_def]
        simpa only [ht1_eq] using hf_q2
      have h2 : discLinfNorm (F_e (t0 + τ / 2) - (fun p ↦ f (u_mid p))) ≤ L_f * K_u2 * τ ^ 2 := by
        rw [discLinfNorm_le_iff (mul_nonneg (mul_nonneg hL_f_nn hK_u2) (sq_nonneg τ))]
        intro p
        have htm_p : u_e (t0 + τ / 2) p ∈ Icc (-B_u) B_u :=
          abs_le.mp ((abs_apply_le_discLinfNorm _ p).trans (hu_bd (t0 + τ / 2) htm_mem))
        have hmid_p : u_mid p ∈ Icc (-B_u) B_u :=
          abs_le.mp ((abs_apply_le_discLinfNorm _ p).trans hu_mid_inf)
        have hdiff_p : |u_e (t0 + τ / 2) p - u_mid p| ≤ K_u2 * τ ^ 2 := by
          refine (abs_apply_le_discLinfNorm (u_e (t0 + τ / 2) - u_mid) p).trans ?_
          rw [discLinfNorm_def, norm_sub_rev,
            show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
          exact hu_q2
        calc |F_e (t0 + τ / 2) p - f (u_mid p)|
            ≤ L_f * |u_e (t0 + τ / 2) p - u_mid p| := hf_lip _ htm_p _ hmid_p
          _ ≤ L_f * (K_u2 * τ ^ 2) := mul_le_mul_of_nonneg_left hdiff_p hL_f_nn
          _ = L_f * K_u2 * τ ^ 2 := by ring
      have h3 : discLinfNorm ((1 - g_mid) • (fun p ↦ f (u_mid p))) ≤ C_g1 * F0 * τ ^ 2 := by
        rw [discLinfNorm_smul, abs_sub_comm]
        calc |g_mid - 1| * discLinfNorm (fun p ↦ f (u_mid p))
            ≤ (C_g1 * τ ^ 2) * F0 :=
              mul_le_mul hg_sub_one hnorm_fu_mid (discLinfNorm_nonneg _) (by positivity)
          _ = C_g1 * F0 * τ ^ 2 := by ring
      have hsplit_C : Cvec = ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) +
          (F_e (t0 + τ / 2) - (fun p ↦ f (u_mid p))) +
          (1 - g_mid) • (fun p ↦ f (u_mid p)) := by
        ext p; simp only [Cvec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsplit_C]
      have htri := (discLinfNorm_add_le
          (((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) +
            (F_e (t0 + τ / 2) - fun p ↦ f (u_mid p)))
          ((1 - g_mid) • fun p ↦ f (u_mid p))).trans
        (add_le_add (discLinfNorm_add_le
          ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2))
          (F_e (t0 + τ / 2) - fun p ↦ f (u_mid p))) le_rfl)
      calc discLinfNorm (((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) +
              (F_e (t0 + τ / 2) - (fun p ↦ f (u_mid p))) +
              (1 - g_mid) • (fun p ↦ f (u_mid p)))
          ≤ K_f2 * τ ^ 2 + L_f * K_u2 * τ ^ 2 + C_g1 * F0 * τ ^ 2 :=
            htri.trans (add_le_add (add_le_add h1 h2) h3)
        _ = C_1 * τ ^ 2 := by dsimp only [C_1]; ring
    have hq_cont : ContinuousOn (fun θ ↦ q θ - N_mid) (Icc 0 τ) := by
      have hA_cont : ContinuousOn A (Icc 0 τ) := by
        have hcomp : ContinuousOn (fun θ ↦ F_e (t0 + θ)) (Icc 0 τ) :=
          hf_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact hcomp.sub continuousOn_const
      have hB_cont : ContinuousOn B (Icc 0 τ) := by
        have hcomp : ContinuousOn (fun θ ↦ u_e (t0 + θ)) (Icc 0 τ) :=
          hu_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact (hcomp.sub continuousOn_const).const_smul (κ * g_mid)
      have heq_sub : (fun θ ↦ q θ - N_mid) = fun θ ↦ A θ + B θ + Cvec := funext hq_split
      rw [heq_sub]
      exact (hA_cont.add hB_cont).add continuousOn_const
    have hq_pt : ∀ θ ∈ Icc 0 τ, discL2Norm h (q θ - N_mid) ≤ C_q * τ := by
      intro θ hθ
      rw [hq_split θ]
      have hA_inf : discLinfNorm (A θ) ≤ K_f1 * τ := by
        rw [discLinfNorm_def]
        simpa only [A, ht1_eq] using hf_q1 θ hθ
      have hB_inf : discLinfNorm (B θ) ≤ κ * G_hi * K_u1 * τ := by
        rw [discLinfNorm_smul, abs_of_nonneg (mul_nonneg hκ hg_mid_pos.le)]
        have hu_θ : discLinfNorm (u_e (t0 + θ) - u_mid) ≤ K_u1 * τ := by
          rw [discLinfNorm_def,
            show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
          exact hu_q1 θ hθ
        calc κ * g_mid * discLinfNorm (u_e (t0 + θ) - u_mid)
            ≤ (κ * G_hi) * (K_u1 * τ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_mid_le hκ) hu_θ (discLinfNorm_nonneg _)
                (mul_nonneg hκ (hg_mid_pos.le.trans hg_mid_le))
          _ = κ * G_hi * K_u1 * τ := by ring
      have hC_τ : discLinfNorm Cvec ≤ C_1 * T * τ := by
        have hC1_nn : 0 ≤ C_1 := by
          dsimp only [C_1, C_g1]; positivity
        have hτ2_le : τ ^ 2 ≤ T * τ := by
          nlinarith [hτ.le, hτ_le_T]
        calc discLinfNorm Cvec ≤ C_1 * τ ^ 2 := hCvec_inf
          _ ≤ C_1 * (T * τ) := mul_le_mul_of_nonneg_left hτ2_le hC1_nn
          _ = C_1 * T * τ := by ring
      have hinf : discLinfNorm (A θ + B θ + Cvec) ≤ (K_f1 + κ * G_hi * K_u1 + C_1 * T) * τ := by
        have htri := (discLinfNorm_add_le (A θ + B θ) Cvec).trans
          (add_le_add (discLinfNorm_add_le (A θ) (B θ)) le_rfl)
        linarith
      exact (discL2Norm_le_discLinfNorm_mul hh.le _).trans <| by
        calc discLinfNorm (A θ + B θ + Cvec) * ((M : ℝ) * h)
            ≤ ((K_f1 + κ * G_hi * K_u1 + C_1 * T) * τ) * ((M : ℝ) * h) :=
              mul_le_mul_of_nonneg_right hinf (by positivity)
          _ = C_q * τ := by dsimp only [C_q]; ring
    have hR1_bd : discL2Norm h (∫ θ in (0 : ℝ)..τ, (q θ - N_mid)) ≤ C_R1 * τ ^ 3 := by
      have hA_int : IntervalIntegrable A volume 0 τ := by
        have hcomp : ContinuousOn (fun θ ↦ F_e (t0 + θ)) (Icc 0 τ) :=
          hf_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact (hcomp.sub continuousOn_const).intervalIntegrable_of_Icc hτ.le
      have hB_int : IntervalIntegrable B volume 0 τ := by
        have hcomp : ContinuousOn (fun θ ↦ u_e (t0 + θ)) (Icc 0 τ) :=
          hu_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact ((hcomp.sub continuousOn_const).const_smul (κ * g_mid)).intervalIntegrable_of_Icc
          hτ.le
      have heq_int : ∫ θ in (0 : ℝ)..τ, (q θ - N_mid) =
          (∫ θ in (0 : ℝ)..τ, A θ) + (∫ θ in (0 : ℝ)..τ, B θ) + τ • Cvec := by
        have hsub : (fun θ ↦ q θ - N_mid) = fun θ ↦ A θ + B θ + Cvec := funext hq_split
        rw [hsub, intervalIntegral.integral_add (hA_int.add hB_int) intervalIntegrable_const,
          intervalIntegral.integral_add hA_int hB_int, intervalIntegral.integral_const, sub_zero]
      have h1 : discLinfNorm (∫ θ in (0 : ℝ)..τ, A θ) ≤ K_f2 * τ ^ 3 := by
        rw [discLinfNorm_def]
        simpa only [A, ht1_eq] using hf_qint
      have h2 : discLinfNorm (∫ θ in (0 : ℝ)..τ, B θ) ≤ κ * G_hi * K_u2 * τ ^ 3 := by
        have hpull : ∫ θ in (0 : ℝ)..τ, B θ =
            (κ * g_mid) • ∫ θ in (0 : ℝ)..τ, (u_e (t0 + θ) - u_mid) := by
          simp only [B]
          rw [intervalIntegral.integral_smul]
        rw [hpull, discLinfNorm_smul, abs_of_nonneg (mul_nonneg hκ hg_mid_pos.le)]
        have hu_i : discLinfNorm (∫ θ in (0 : ℝ)..τ, (u_e (t0 + θ) - u_mid)) ≤ K_u2 * τ ^ 3 := by
          rw [discLinfNorm_def,
            show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
          exact hu_qint
        calc κ * g_mid * discLinfNorm (∫ θ in (0 : ℝ)..τ, (u_e (t0 + θ) - u_mid))
            ≤ (κ * G_hi) * (K_u2 * τ ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_mid_le hκ) hu_i (discLinfNorm_nonneg _)
                (mul_nonneg hκ (hg_mid_pos.le.trans hg_mid_le))
          _ = κ * G_hi * K_u2 * τ ^ 3 := by ring
      have h3 : discLinfNorm (τ • Cvec) ≤ C_1 * τ ^ 3 := by
        rw [discLinfNorm_smul, abs_of_pos hτ]
        calc τ * discLinfNorm Cvec ≤ τ * (C_1 * τ ^ 2) :=
              mul_le_mul_of_nonneg_left hCvec_inf hτ.le
          _ = C_1 * τ ^ 3 := by ring
      have hinf : discLinfNorm (∫ θ in (0 : ℝ)..τ, (q θ - N_mid)) ≤
          (K_f2 + κ * G_hi * K_u2 + C_1) * τ ^ 3 := by
        rw [heq_int]
        have htri := (discLinfNorm_add_le
            ((∫ θ in (0 : ℝ)..τ, A θ) + ∫ θ in (0 : ℝ)..τ, B θ) (τ • Cvec)).trans
          (add_le_add (discLinfNorm_add_le
            (∫ θ in (0 : ℝ)..τ, A θ) (∫ θ in (0 : ℝ)..τ, B θ)) le_rfl)
        linarith
      exact (discL2Norm_le_discLinfNorm_mul hh.le _).trans <| by
        calc discLinfNorm (∫ θ in (0 : ℝ)..τ, (q θ - N_mid)) * ((M : ℝ) * h)
            ≤ ((K_f2 + κ * G_hi * K_u2 + C_1) * τ ^ 3) * ((M : ℝ) * h) :=
              mul_le_mul_of_nonneg_right hinf (by positivity)
          _ = C_R1 * τ ^ 3 := by dsimp only [C_R1]; ring
    have hR2_bd : discL2Norm h (∫ θ in (0 : ℝ)..τ,
        (NormedSpace.exp (-(τ - θ) • L_mid) - 1) *ᵥ (q θ - N_mid)) ≤ C_R2 * τ ^ 3 := by
      have hL_psd : L_mid.PosSemidef :=
        posSemidef_gsavLinearOp M (mul_nonneg hκ hg_mid_pos.le)
      have hspec : ∀ μ ∈ spectrum ℝ L_mid, μ ≤ M_h := fun μ hμ ↦ by
        have hbd := (spectrum_gsavLinearOp_bounds M h ε κ g_mid μ hμ).2
        have h1 : κ * g_mid ≤ G_hi * κ := by
          rw [mul_comm κ g_mid]; exact mul_le_mul_of_nonneg_right hg_mid_le hκ
        dsimp only [M_h]; linarith
      calc discL2Norm h (∫ θ in (0 : ℝ)..τ,
              (NormedSpace.exp (-(τ - θ) • L_mid) - 1) *ᵥ (q θ - N_mid))
          ≤ (1 / 2 : ℝ) * M_h * (C_q * τ) * τ ^ 2 :=
            discL2Norm_intervalIntegral_exp_neg_smul_sub_one_mulVec_le hh.le hτ.le hM_h_nn
              hL_psd hspec hq_cont hq_pt
        _ = C_R2 * τ ^ 3 := by dsimp only [C_R2]; ring
    have hsplit_int : ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_mid) *ᵥ (q θ - N_mid) =
        (∫ θ in (0 : ℝ)..τ, (q θ - N_mid)) +
          ∫ θ in (0 : ℝ)..τ, (NormedSpace.exp (-(τ - θ) • L_mid) - 1) *ᵥ (q θ - N_mid) := by
      have hint1 : IntervalIntegrable (fun θ ↦ q θ - N_mid) volume 0 τ :=
        hq_cont.intervalIntegrable_of_Icc hτ.le
      have hint2 : IntervalIntegrable
          (fun θ ↦ ((NormedSpace.exp (-(τ - θ) • L_mid) - 1) *ᵥ (q θ - N_mid) :
            ZMod M × ZMod M → ℝ)) volume 0 τ := by
        refine ContinuousOn.intervalIntegrable_of_Icc hτ.le ?_
        refine continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
        have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L_mid) - 1 := by
          open scoped Matrix.Norms.Operator in
          exact ((differentiable_exp_smul_const ℝ L_mid).continuous.comp
            (continuous_const.sub continuous_id).neg).sub continuous_const
        exact (hexp.matrix_elem p j).continuousOn.mul
          ((continuous_apply j).comp_continuousOn hq_cont)
      have hadd := intervalIntegral.integral_add hint1 hint2
      rw [← hadd]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [htrunc_int, discL2Norm_smul, abs_inv, abs_of_pos hτ, hsplit_int]
    have htot := (discL2Norm_add_le h _ _).trans (add_le_add hR1_bd hR2_bd)
    calc τ⁻¹ * discL2Norm h ((∫ θ in (0 : ℝ)..τ, (q θ - N_mid)) +
            ∫ θ in (0 : ℝ)..τ, (NormedSpace.exp (-(τ - θ) • L_mid) - 1) *ᵥ (q θ - N_mid))
        ≤ τ⁻¹ * (C_R1 * τ ^ 3 + C_R2 * τ ^ 3) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hτ.le)
      _ = C_u * τ ^ 2 := by dsimp only [C_u]; field_simp [hτ.ne']
  -- Bounds for the $s$-truncation residual $R_{2s}^n$
  have hRs_bound : |gsavEI2TruncS h τ F f σ u_e n| ≤ C_s * τ ^ 2 := by
    have hE_diff : |bulkEnergy h F (u_e t1) - bulkEnergy h F (u_e t0) +
        discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)| ≤
        h ^ 2 * (M : ℝ) ^ 2 * ((7 / 24 : ℝ) * M_f2 * K_u_lip ^ 3) * τ ^ 3 := by
      have heq : bulkEnergy h F (u_e t1) - bulkEnergy h F (u_e t0) +
          discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0) =
          h ^ 2 * ∑ p : ZMod M × ZMod M,
            (F (u_e t1 p) - F (u_e t0 p) + f (u_mid p) * (u_e t1 p - u_e t0 p)) := by
        rw [bulkEnergy_eq_sum, bulkEnergy_eq_sum, discInner_def]
        simp only [Pi.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_add,
          ← Finset.sum_add_distrib]
      have hu_step_inf : ‖u_e t1 - u_e t0‖ ≤ K_u_lip * τ := by
        have h := hu_lip t0 ht0_mem t1 ht1_mem
        rwa [show t1 - t0 = τ by linarith [ht1_eq], abs_of_pos hτ] at h
      have hpt : ∀ p : ZMod M × ZMod M,
          |F (u_e t1 p) - F (u_e t0 p) + f (u_mid p) * (u_e t1 p - u_e t0 p)| ≤
            (7 / 24 : ℝ) * M_f2 * K_u_lip ^ 3 * τ ^ 3 := by
        intro p
        have hp0 : u_e t0 p ∈ Icc (-B_u) B_u :=
          abs_le.mp ((abs_apply_le_discLinfNorm (u_e t0) p).trans (hu_bd t0 ht0_mem))
        have hp1 : u_e t1 p ∈ Icc (-B_u) B_u :=
          abs_le.mp ((abs_apply_le_discLinfNorm (u_e t1) p).trans (hu_bd t1 ht1_mem))
        have hmid_p : u_mid p = (u_e t0 p + u_e t1 p) / 2 := by
          rw [show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl]
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        have hsc := scalar_antideriv_midpoint_sub_abs_le hF hf hf2_bd hp0 hp1
        rw [← hmid_p] at hsc
        have hdiff_p : |u_e t1 p - u_e t0 p| ≤ K_u_lip * τ :=
          (abs_apply_le_discLinfNorm (u_e t1 - u_e t0) p).trans
            (by simpa only [discLinfNorm_def] using hu_step_inf)
        have hpow : |u_e t1 p - u_e t0 p| ^ 3 ≤ (K_u_lip * τ) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hdiff_p 3
        calc |F (u_e t1 p) - F (u_e t0 p) + f (u_mid p) * (u_e t1 p - u_e t0 p)|
            ≤ (7 / 24 : ℝ) * M_f2 * |u_e t1 p - u_e t0 p| ^ 3 := hsc
          _ ≤ (7 / 24 : ℝ) * M_f2 * (K_u_lip * τ) ^ 3 :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (7 / 24 : ℝ) * M_f2 * K_u_lip ^ 3 * τ ^ 3 := by ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg h)]
      calc h ^ 2 * |∑ p : ZMod M × ZMod M,
              (F (u_e t1 p) - F (u_e t0 p) + f (u_mid p) * (u_e t1 p - u_e t0 p))|
          ≤ h ^ 2 * ∑ p : ZMod M × ZMod M,
              |F (u_e t1 p) - F (u_e t0 p) + f (u_mid p) * (u_e t1 p - u_e t0 p)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg h)
        _ ≤ h ^ 2 * ∑ _p : ZMod M × ZMod M, ((7 / 24 : ℝ) * M_f2 * K_u_lip ^ 3 * τ ^ 3) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (sq_nonneg h)
        _ = h ^ 2 * (M : ℝ) ^ 2 * ((7 / 24 : ℝ) * M_f2 * K_u_lip ^ 3) * τ ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
            push_cast; ring
    have hg_term : |(g_mid - 1) * discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)| ≤
        C_g1 * (F0 * ((M : ℝ) * h)) * (K_u_lip * ((M : ℝ) * h)) * τ ^ 3 := by
      have hfu2 : discL2Norm h (fun p ↦ f (u_mid p)) ≤ F0 * ((M : ℝ) * h) :=
        (discL2Norm_le_discLinfNorm_mul hh.le _).trans
          (mul_le_mul_of_nonneg_right hnorm_fu_mid (by positivity))
      have hdu2 : discL2Norm h (u_e t1 - u_e t0) ≤ K_u_lip * ((M : ℝ) * h) * τ := by
        have hlinf : discLinfNorm (u_e t1 - u_e t0) ≤ K_u_lip * τ := by
          rw [discLinfNorm_def]
          have h := hu_lip t0 ht0_mem t1 ht1_mem
          rwa [show t1 - t0 = τ by linarith [ht1_eq], abs_of_pos hτ] at h
        calc discL2Norm h (u_e t1 - u_e t0)
            ≤ discLinfNorm (u_e t1 - u_e t0) * ((M : ℝ) * h) :=
              discL2Norm_le_discLinfNorm_mul hh.le _
          _ ≤ (K_u_lip * τ) * ((M : ℝ) * h) := mul_le_mul_of_nonneg_right hlinf (by positivity)
          _ = K_u_lip * ((M : ℝ) * h) * τ := by ring
      have hcs : |discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)| ≤
          (F0 * ((M : ℝ) * h)) * (K_u_lip * ((M : ℝ) * h) * τ) :=
        (abs_discInner_le h _ _).trans
          (mul_le_mul hfu2 hdu2 (discL2Norm_nonneg h _) (by positivity))
      rw [abs_mul]
      calc |g_mid - 1| * |discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)|
          ≤ (C_g1 * τ ^ 2) * ((F0 * ((M : ℝ) * h)) * (K_u_lip * ((M : ℝ) * h) * τ)) :=
            mul_le_mul hg_sub_one hcs (abs_nonneg _) (by dsimp only [C_g1]; positivity)
        _ = C_g1 * (F0 * ((M : ℝ) * h)) * (K_u_lip * ((M : ℝ) * h)) * τ ^ 3 := by ring
    rw [gsavEI2TruncS_def]
    dsimp only
    change |τ⁻¹ * (s_e t1 - (s_e t0 -
        g_mid * discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)))| ≤ C_s * τ ^ 2
    have hsplit_s : s_e t1 - (s_e t0 -
          g_mid * discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)) =
        (s_e t1 - s_e t0 + discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)) +
          (g_mid - 1) * discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0) := by ring
    rw [abs_mul, abs_inv, abs_of_pos hτ, hsplit_s]
    have hsum_s : |(s_e t1 - s_e t0 + discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)) +
          (g_mid - 1) * discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)| ≤ C_s * τ ^ 3 := by
      calc _ ≤ |s_e t1 - s_e t0 + discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)| +
              |(g_mid - 1) * discInner h (fun p ↦ f (u_mid p)) (u_e t1 - u_e t0)| := abs_add_le _ _
        _ ≤ h ^ 2 * (M : ℝ) ^ 2 * ((7 / 24 : ℝ) * M_f2 * K_u_lip ^ 3) * τ ^ 3 +
              C_g1 * (F0 * ((M : ℝ) * h)) * (K_u_lip * ((M : ℝ) * h)) * τ ^ 3 :=
            add_le_add hE_diff hg_term
        _ = C_s * τ ^ 3 := by dsimp only [C_s]; ring
    calc τ⁻¹ * _ ≤ τ⁻¹ * (C_s * τ ^ 3) := mul_le_mul_of_nonneg_left hsum_s (inv_nonneg.mpr hτ.le)
      _ = C_s * τ ^ 2 := by field_simp [hτ.ne']
  have hCu_le : C_u ≤ C_eh := (le_max_left _ _).trans (le_max_right _ _)
  have hCs_le : C_s ≤ C_eh := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hRu_bound.trans (mul_le_mul_of_nonneg_right hCu_le (sq_nonneg τ)),
    hRs_bound.trans (mul_le_mul_of_nonneg_right hCs_le (sq_nonneg τ))⟩

/-- Reference-factor parameterized GSAV-EI2 midpoint $u$-truncation residual $R_{2u}^n$ evaluated
with the linear operator $L_\kappa(g_{\mathrm{ref}}) = \kappa g_{\mathrm{ref}} I - \varepsilon^2
\Delta_h$ and corresponding nonlinear operator $N_\kappa(g_{\mathrm{ref}})(v, r) =
g(v, r) f(v) + \kappa g_{\mathrm{ref}} v$. -/
noncomputable def gsavEI2TruncUAt (h ε κ τ g_ref : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) : ZMod M × ZMod M → ℝ :=
  let mid := gsavEI2MidExact h F u_e τ n
  let L_ref := gsavLinearOp M h ε κ g_ref
  let N_ref := (fun p ↦ gsavFactor h F σ mid.1 mid.2 * f (mid.1 p)) + (κ * g_ref) • mid.1
  τ⁻¹ • (u_e (((n + 1 : ℕ) : ℝ) * τ) - (NormedSpace.exp (-τ • L_ref) *ᵥ u_e ((n : ℝ) * τ) +
    τ • (NumericalAnalysis.phiSeries 1 (-τ • L_ref) *ᵥ N_ref)))

theorem gsavEI2TruncUAt_def (h ε κ τ g_ref : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    gsavEI2TruncUAt h ε κ τ g_ref F f σ u_e n =
      let mid := gsavEI2MidExact h F u_e τ n
      let L_ref := gsavLinearOp M h ε κ g_ref
      let N_ref := (fun p ↦ gsavFactor h F σ mid.1 mid.2 * f (mid.1 p)) + (κ * g_ref) • mid.1
      τ⁻¹ • (u_e (((n + 1 : ℕ) : ℝ) * τ) - (NormedSpace.exp (-τ • L_ref) *ᵥ u_e ((n : ℝ) * τ) +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L_ref) *ᵥ N_ref))) := rfl

/-- Exact one-step $u$-truncation identity for `gsavEI2TruncUAt` when `τ ≠ 0`. -/
theorem gsavEI2TruncUAt_eq {h ε κ τ : ℝ} (hτ : τ ≠ 0) (g_ref : ℝ) (F f σ : ℝ → ℝ)
    (u_e : ℝ → ZMod M × ZMod M → ℝ) (n : ℕ) :
    let mid := gsavEI2MidExact h F u_e τ n
    let L_ref := gsavLinearOp M h ε κ g_ref
    let N_ref := (fun p ↦ gsavFactor h F σ mid.1 mid.2 * f (mid.1 p)) + (κ * g_ref) • mid.1
    u_e (((n + 1 : ℕ) : ℝ) * τ) = NormedSpace.exp (-τ • L_ref) *ᵥ u_e ((n : ℝ) * τ) +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_ref) *ᵥ N_ref) +
      τ • gsavEI2TruncUAt h ε κ τ g_ref F f σ u_e n := by
  intro mid L_ref N_ref
  rw [gsavEI2TruncUAt_def]
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hτ, one_smul]
  abel

private lemma gsavEI2TruncUAt_eq_integral {h ε κ τ T : ℝ} {F f σ : ℝ → ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hτ : 0 < τ) (g_ref : ℝ) (hf : Continuous f)
    (hu : IsSemidiscreteSolutionOn h ε f T u_e)
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) * τ ≤ T) :
    let t0 := (n : ℝ) * τ
    let mid := gsavEI2MidExact h F u_e τ n
    let L_ref := gsavLinearOp M h ε κ g_ref
    let N_ref := (fun p ↦ gsavFactor h F σ mid.1 mid.2 * f (mid.1 p)) + (κ * g_ref) • mid.1
    let q : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      (fun p ↦ f (u_e (t0 + θ) p)) + (κ * g_ref) • u_e (t0 + θ)
    gsavEI2TruncUAt h ε κ τ g_ref F f σ u_e n =
      τ⁻¹ • ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ (q θ - N_ref) := by
  intro t0 mid L_ref N_ref q
  let t1 : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  have ht1_eq : t0 + τ = t1 := by dsimp only [t0, t1]; push_cast; ring
  have ht_mem : ∀ θ ∈ Icc 0 τ, t0 + θ ∈ Icc 0 T := fun θ hθ ↦
    ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hτ.le, hθ.1], by linarith [hθ.2, ht1_eq, hn]⟩
  have hz_cont : ContinuousOn (fun θ ↦ u_e (t0 + θ)) (Icc 0 τ) := fun θ hθ ↦
    ((hu (t0 + θ) (ht_mem θ hθ)).continuousAt.comp_continuousWithinAt
      (continuous_const.add continuous_id).continuousAt.continuousWithinAt)
  have hq_cont : ContinuousOn q (Icc 0 τ) := by
    refine ContinuousOn.add (continuousOn_pi.mpr fun p ↦
      hf.comp_continuousOn ((continuous_apply p).comp_continuousOn hz_cont)) ?_
    exact hz_cont.const_smul (κ * g_ref)
  have hz_deriv : ∀ θ ∈ Icc 0 τ,
      HasDerivAt (fun s ↦ u_e (t0 + s)) (-(L_ref *ᵥ u_e (t0 + θ)) + q θ) θ := by
    intro θ hθ
    have hadd : HasDerivAt (fun s : ℝ ↦ t0 + s) 1 θ := (hasDerivAt_id θ).const_add t0
    have hd := (hu (t0 + θ) (ht_mem θ hθ)).scomp θ hadd
    have h1 : (1 : ℝ) • (ε ^ 2 • (discreteLaplacian M h *ᵥ u_e (t0 + θ)) +
        fun p ↦ f (u_e (t0 + θ) p)) = -(L_ref *ᵥ u_e (t0 + θ)) + q θ := by
      ext p
      simp only [L_ref, q, gsavLinearOp_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact h1 ▸ hd
  have hduh := duhamel_step_of_hasDerivAt_Icc L_ref hτ.le hq_cont hz_deriv
  simp only [add_zero] at hduh
  rw [ht1_eq] at hduh
  have hconst := duhamel_const_forcing_eq L_ref τ N_ref
  have hint_q : IntervalIntegrable
      (fun θ ↦ NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ q θ) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hτ.le ?_
    refine continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L_ref) := by
      open scoped Matrix.Norms.Operator in
      exact (differentiable_exp_smul_const ℝ L_ref).continuous.comp
        (continuous_const.sub continuous_id).neg
    exact (hexp.matrix_elem p j).continuousOn.mul ((continuous_apply j).comp_continuousOn hq_cont)
  have hint_N : IntervalIntegrable
      (fun θ ↦ NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ N_ref) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hτ.le ?_
    refine continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L_ref) := by
      open scoped Matrix.Norms.Operator in
      exact (differentiable_exp_smul_const ℝ L_ref).continuous.comp
        (continuous_const.sub continuous_id).neg
    exact (hexp.matrix_elem p j).continuousOn.mul continuousOn_const
  rw [gsavEI2TruncUAt_def]
  dsimp only
  have hsub : u_e t1 - (NormedSpace.exp (-τ • L_ref) *ᵥ u_e t0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_ref) *ᵥ N_ref)) =
      ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ (q θ - N_ref) := by
    calc u_e t1 - (NormedSpace.exp (-τ • L_ref) *ᵥ u_e t0 +
          τ • (NumericalAnalysis.phiSeries 1 (-τ • L_ref) *ᵥ N_ref))
        = (∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ q θ) -
            ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ N_ref := by
          rw [hduh, ← hconst]; abel
      _ = ∫ θ in (0 : ℝ)..τ, (NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ q θ -
            NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ N_ref) :=
          (intervalIntegral.integral_sub hint_q hint_N).symm
      _ = ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ (q θ - N_ref) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          rw [← Matrix.mulVec_sub]
  change τ⁻¹ • (u_e t1 - (NormedSpace.exp (-τ • L_ref) *ᵥ u_e t0 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L_ref) *ᵥ N_ref))) = _
  rw [hsub]

/-- Reference-factor parameterized second-order truncation error bounds: for $g_{\mathrm{ref}} \in
[0, G_{\mathrm{up}}]$, there exists a constant $C_{e,h} > 0$ independent of $\tau$, $n$, and
$g_{\mathrm{ref}} \in [0, G_{\mathrm{up}}]$ such that
$\|R_{2u}^n(g_{\mathrm{ref}})\| \le C_{e,h} \tau^2$ and $|R_{2s}^n| \le C_{e,h} \tau^2$. -/
theorem gsavEI2_truncation_bounds_at {h ε κ T G_up : ℝ} {F f σ : ℝ → ℝ}
    {u_e : ℝ → ZMod M × ZMod M → ℝ}
    (hh : 0 < h) (hκ : 0 ≤ κ) (hT : 0 < T) (hG_up : 0 ≤ G_up)
    (hF : ∀ x : ℝ, HasDerivAt F (-f x) x) (hf : ContDiff ℝ 2 f) (hσ : IsGSAVSigma σ)
    (hu : IsSemidiscreteSolutionOn h ε f T u_e) :
    ∃ C_eh > 0, ∀ τ : ℝ, 0 < τ → ∀ g_ref : ℝ, g_ref ∈ Icc 0 G_up →
      ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
        discL2Norm h (gsavEI2TruncUAt h ε κ τ g_ref F f σ u_e n) ≤ C_eh * τ ^ 2 ∧
          |gsavEI2TruncS h τ F f σ u_e n| ≤ C_eh * τ ^ 2 := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  obtain ⟨C_eh0, hC_eh0, htrunc0⟩ := gsavEI2_truncation_bounds hh hκ hT hF hf hσ hu
  have hu_cd2 := hu.contDiffOn_two hT hf
  have hf_cd2 := hu.contDiffOn_two_comp hT hf
  have hs_cd2 := hu.contDiffOn_two_bulkEnergy hT hF hf
  let s_e : ℝ → ℝ := fun t ↦ bulkEnergy h F (u_e t)
  let F_e : ℝ → ZMod M × ZMod M → ℝ := fun t p ↦ f (u_e t p)
  obtain ⟨B_u_raw, hB_u_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cd2.continuousOn
  let B_u : ℝ := max B_u_raw 0
  have hB_u_nn : 0 ≤ B_u := le_max_right _ _
  have hu_bd : ∀ t ∈ Icc 0 T, discLinfNorm (u_e t) ≤ B_u := fun t ht ↦ by
    rw [discLinfNorm_def]
    exact (hB_u_raw t ht).trans (le_max_left _ _)
  let C_star : ℝ := bulkEnergyBound M h B_u F
  have hC_star_nn : 0 ≤ C_star := bulkEnergyBound_nonneg M h hB_u_nn F
  have hC_star_le : -C_star ≤ C_star := by linarith
  obtain ⟨K_σ, hK_σ, hσ_div⟩ := exists_abs_sigma_div_sub_one_le hC_star_le hσ.pos hσ.contDiff
  obtain ⟨K_u1, hK_u1, K_u2, hK_u2, hu_mid⟩ := exists_midpoint_quadrature_bounds hT.le hu_cd2
  obtain ⟨K_f1, hK_f1, K_f2, hK_f2, hf_mid⟩ := exists_midpoint_quadrature_bounds hT.le hf_cd2
  obtain ⟨_, _, K_s2, hK_s2, hs_mid⟩ := exists_midpoint_quadrature_bounds hT.le hs_cd2
  let F0 : ℝ := c0NormOn B_u f
  let L_f : ℝ := c0NormOn B_u (deriv f)
  have hF0_nn : 0 ≤ F0 := c0NormOn_nonneg hB_u_nn f
  have hL_f_nn : 0 ≤ L_f := c0NormOn_nonneg hB_u_nn (deriv f)
  have hf_lip : ∀ x ∈ Icc (-B_u) B_u, ∀ y ∈ Icc (-B_u) B_u, |f x - f y| ≤ L_f * |x - y| :=
    fun x hx y hy ↦ by
      simpa only [Real.norm_eq_abs] using (convex_Icc (-B_u) B_u).norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (hf.differentiable (by norm_num)).differentiableAt)
        (fun z hz ↦ by
          simpa only [Real.norm_eq_abs] using
            abs_le_c0NormOn (hf.continuous_deriv (by norm_num)).continuousOn hz)
        hy hx
  let M_h : ℝ := G_up * κ + 8 * ε ^ 2 / h ^ 2
  have hM_h_nn : 0 ≤ M_h := by positivity
  let C_g1 : ℝ := K_σ * (K_s2 + (M * h) ^ 2 * F0 * K_u2)
  let C_1 : ℝ := K_f2 + L_f * K_u2 + C_g1 * F0
  let C_R1 : ℝ := (K_f2 + κ * G_up * K_u2 + C_1) * ((M : ℝ) * h)
  let C_q : ℝ := (K_f1 + κ * G_up * K_u1 + C_1 * T) * ((M : ℝ) * h)
  let C_R2 : ℝ := (1 / 2 : ℝ) * M_h * C_q
  let C_u : ℝ := C_R1 + C_R2
  let C_eh : ℝ := max C_eh0 C_u
  refine ⟨C_eh, lt_of_lt_of_le hC_eh0 (le_max_left _ _), fun τ hτ g_ref hg_ref n hn ↦ ?_⟩
  have hRs_bound : |gsavEI2TruncS h τ F f σ u_e n| ≤ C_eh * τ ^ 2 :=
    (htrunc0 τ hτ n hn).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg τ))
  let t0 : ℝ := (n : ℝ) * τ
  let t1 : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  have ht1_eq : t0 + τ = t1 := by dsimp only [t0, t1]; push_cast; ring
  have ht0_mem : t0 ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hτ.le, by linarith⟩
  have ht1_mem : t1 ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hτ.le, hn⟩
  have htm_mem : t0 + τ / 2 ∈ Icc 0 T := ⟨by linarith [ht0_mem.1], by linarith [ht1_mem.2, ht1_eq]⟩
  have hτ_le_T : τ ≤ T := by linarith [ht0_mem.1, ht1_mem.2, ht1_eq]
  let mid : (ZMod M × ZMod M → ℝ) × ℝ := gsavEI2MidExact h F u_e τ n
  let u_mid : ZMod M × ZMod M → ℝ := mid.1
  let s_mid : ℝ := mid.2
  let g_mid : ℝ := gsavFactor h F σ u_mid s_mid
  let L_ref : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ := gsavLinearOp M h ε κ g_ref
  let N_ref : ZMod M × ZMod M → ℝ :=
    (fun p ↦ g_mid * f (u_mid p)) + (κ * g_ref) • u_mid
  have hu_mid_inf : discLinfNorm u_mid ≤ B_u := by
    rw [show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, discLinfNorm_smul,
      abs_of_nonneg (by positivity)]
    have hadd := (discLinfNorm_add_le (u_e t0) (u_e t1)).trans
      (add_le_add (hu_bd t0 ht0_mem) (hu_bd t1 ht1_mem))
    linarith
  have hs_mid_mem : s_mid ∈ Icc (-C_star) C_star := by
    have hs0 := abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont (hu_bd t0 ht0_mem))
    have hs1 := abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont (hu_bd t1 ht1_mem))
    exact ⟨by dsimp only [s_mid, mid, gsavEI2MidExact, s_e]; linarith,
      by dsimp only [s_mid, mid, gsavEI2MidExact, s_e]; linarith⟩
  have hE_mid_mem : bulkEnergy h F u_mid ∈ Icc (-C_star) C_star :=
    abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF_cont hu_mid_inf)
  obtain ⟨hu_q1, hu_q2, hu_qint⟩ := hu_mid t0 τ hτ.le ht0_mem (ht1_eq ▸ ht1_mem)
  obtain ⟨hf_q1, hf_q2, hf_qint⟩ := hf_mid t0 τ hτ.le ht0_mem (ht1_eq ▸ ht1_mem)
  obtain ⟨_, hs_q2, _⟩ := hs_mid t0 τ hτ.le ht0_mem (ht1_eq ▸ ht1_mem)
  have hg_sub_one : |g_mid - 1| ≤ C_g1 * τ ^ 2 := by
    have hrat := hσ_div s_mid hs_mid_mem (bulkEnergy h F u_mid) hE_mid_mem
    have hs_split : |s_mid - bulkEnergy h F u_mid| ≤
        |s_mid - s_e (t0 + τ / 2)| +
          |bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid| := by
      have heq : s_mid - bulkEnergy h F u_mid =
          (s_mid - s_e (t0 + τ / 2)) +
            (bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid) := by
        dsimp only [s_e]; ring
      rw [heq]
      exact abs_add_le _ _
    have hs_t1 : |s_mid - s_e (t0 + τ / 2)| ≤ K_s2 * τ ^ 2 := by
      rw [show s_mid = (s_e t0 + s_e t1) / 2 from rfl, ← ht1_eq]
      simpa only [s_e, smul_eq_mul, Real.norm_eq_abs, one_div, inv_mul_eq_div, add_div] using hs_q2
    have hE_lip := bulkEnergy_sub_abs_le (M := M) hh.le hB_u_nn hF hf.continuous.continuousOn
      (hu_bd (t0 + τ / 2) htm_mem) hu_mid_inf
    have hu_mid_l2 : discL2Norm h (u_e (t0 + τ / 2) - u_mid) ≤ K_u2 * ((M : ℝ) * h) * τ ^ 2 := by
      have hlinf : discLinfNorm (u_e (t0 + τ / 2) - u_mid) ≤ K_u2 * τ ^ 2 := by
        rw [discLinfNorm_def, norm_sub_rev,
          show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
        exact hu_q2
      calc discL2Norm h (u_e (t0 + τ / 2) - u_mid)
          ≤ discLinfNorm (u_e (t0 + τ / 2) - u_mid) * ((M : ℝ) * h) :=
            discL2Norm_le_discLinfNorm_mul hh.le _
        _ ≤ (K_u2 * τ ^ 2) * ((M : ℝ) * h) := mul_le_mul_of_nonneg_right hlinf (by positivity)
        _ = K_u2 * ((M : ℝ) * h) * τ ^ 2 := by ring
    have hs_t2 : |bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid| ≤
        (M * h) ^ 2 * F0 * K_u2 * τ ^ 2 := by
      calc |bulkEnergy h F (u_e (t0 + τ / 2)) - bulkEnergy h F u_mid|
          ≤ ((M : ℝ) * h) * F0 * discL2Norm h (u_e (t0 + τ / 2) - u_mid) := hE_lip
        _ ≤ ((M : ℝ) * h) * F0 * (K_u2 * ((M : ℝ) * h) * τ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_mid_l2 (by positivity)
        _ = (M * h) ^ 2 * F0 * K_u2 * τ ^ 2 := by ring
    calc |g_mid - 1| ≤ K_σ * |s_mid - bulkEnergy h F u_mid| := hrat
      _ ≤ K_σ * (K_s2 * τ ^ 2 + (M * h) ^ 2 * F0 * K_u2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_left (hs_split.trans (add_le_add hs_t1 hs_t2)) hK_σ.le
      _ = C_g1 * τ ^ 2 := by dsimp only [C_g1]; ring
  have hnorm_fu_mid : discLinfNorm (fun p ↦ f (u_mid p)) ≤ F0 := by
    rw [discLinfNorm_le_iff hF0_nn]
    intro p
    exact abs_le_c0NormOn hf.continuous.continuousOn
      (abs_le.mp ((abs_apply_le_discLinfNorm u_mid p).trans hu_mid_inf))
  have hRu_bound : discL2Norm h (gsavEI2TruncUAt h ε κ τ g_ref F f σ u_e n) ≤ C_u * τ ^ 2 := by
    let q : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      (fun p ↦ f (u_e (t0 + θ) p)) + (κ * g_ref) • u_e (t0 + θ)
    have htrunc_int := gsavEI2TruncUAt_eq_integral (M := M) (h := h) (ε := ε) (κ := κ) (F := F)
      (σ := σ) hτ g_ref hf.continuous hu hn
    dsimp only at htrunc_int
    let A : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      F_e (t0 + θ) - (1 / 2 : ℝ) • (F_e t0 + F_e t1)
    let B : ℝ → ZMod M × ZMod M → ℝ := fun θ ↦
      (κ * g_ref) • (u_e (t0 + θ) - u_mid)
    let Cvec : ZMod M × ZMod M → ℝ :=
      ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - (fun p ↦ f (u_mid p))) +
        (1 - g_mid) • (fun p ↦ f (u_mid p))
    have hq_split : ∀ θ : ℝ, q θ - N_ref = A θ + B θ + Cvec := by
      intro θ
      ext p
      simp only [q, N_ref, A, B, Cvec, F_e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, g_mid]
      ring
    have hCvec_inf : discLinfNorm Cvec ≤ C_1 * τ ^ 2 := by
      have h1 : discLinfNorm ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) ≤
          K_f2 * τ ^ 2 := by
        rw [discLinfNorm_def]; simpa only [ht1_eq] using hf_q2
      have h2 : discLinfNorm (F_e (t0 + τ / 2) - (fun p ↦ f (u_mid p))) ≤ L_f * K_u2 * τ ^ 2 := by
        rw [discLinfNorm_le_iff (mul_nonneg (mul_nonneg hL_f_nn hK_u2) (sq_nonneg τ))]
        intro p
        have htm_p : u_e (t0 + τ / 2) p ∈ Icc (-B_u) B_u :=
          abs_le.mp ((abs_apply_le_discLinfNorm _ p).trans (hu_bd (t0 + τ / 2) htm_mem))
        have hmid_p : u_mid p ∈ Icc (-B_u) B_u :=
          abs_le.mp ((abs_apply_le_discLinfNorm _ p).trans hu_mid_inf)
        have hdiff_p : |u_e (t0 + τ / 2) p - u_mid p| ≤ K_u2 * τ ^ 2 := by
          refine (abs_apply_le_discLinfNorm (u_e (t0 + τ / 2) - u_mid) p).trans ?_
          rw [discLinfNorm_def, norm_sub_rev,
            show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
          exact hu_q2
        calc |F_e (t0 + τ / 2) p - f (u_mid p)|
            ≤ L_f * |u_e (t0 + τ / 2) p - u_mid p| := hf_lip _ htm_p _ hmid_p
          _ ≤ L_f * (K_u2 * τ ^ 2) := mul_le_mul_of_nonneg_left hdiff_p hL_f_nn
          _ = L_f * K_u2 * τ ^ 2 := by ring
      have h3 : discLinfNorm ((1 - g_mid) • (fun p ↦ f (u_mid p))) ≤ C_g1 * F0 * τ ^ 2 := by
        rw [discLinfNorm_smul, abs_sub_comm]
        calc |g_mid - 1| * discLinfNorm (fun p ↦ f (u_mid p))
            ≤ (C_g1 * τ ^ 2) * F0 :=
              mul_le_mul hg_sub_one hnorm_fu_mid (discLinfNorm_nonneg _) (by positivity)
          _ = C_g1 * F0 * τ ^ 2 := by ring
      have hsplit_C : Cvec = ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) +
          (F_e (t0 + τ / 2) - (fun p ↦ f (u_mid p))) +
          (1 - g_mid) • (fun p ↦ f (u_mid p)) := by
        ext p; simp only [Cvec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsplit_C]
      have htri := (discLinfNorm_add_le
          (((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) +
            (F_e (t0 + τ / 2) - fun p ↦ f (u_mid p)))
          ((1 - g_mid) • fun p ↦ f (u_mid p))).trans
        (add_le_add (discLinfNorm_add_le
          ((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2))
          (F_e (t0 + τ / 2) - fun p ↦ f (u_mid p))) le_rfl)
      calc discLinfNorm (((1 / 2 : ℝ) • (F_e t0 + F_e t1) - F_e (t0 + τ / 2)) +
              (F_e (t0 + τ / 2) - (fun p ↦ f (u_mid p))) +
              (1 - g_mid) • (fun p ↦ f (u_mid p)))
          ≤ K_f2 * τ ^ 2 + L_f * K_u2 * τ ^ 2 + C_g1 * F0 * τ ^ 2 :=
            htri.trans (add_le_add (add_le_add h1 h2) h3)
        _ = C_1 * τ ^ 2 := by dsimp only [C_1]; ring
    have hq_cont : ContinuousOn (fun θ ↦ q θ - N_ref) (Icc 0 τ) := by
      have hA_cont : ContinuousOn A (Icc 0 τ) := by
        have hcomp : ContinuousOn (fun θ ↦ F_e (t0 + θ)) (Icc 0 τ) :=
          hf_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact hcomp.sub continuousOn_const
      have hB_cont : ContinuousOn B (Icc 0 τ) := by
        have hcomp : ContinuousOn (fun θ ↦ u_e (t0 + θ)) (Icc 0 τ) :=
          hu_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact (hcomp.sub continuousOn_const).const_smul (κ * g_ref)
      have heq_sub : (fun θ ↦ q θ - N_ref) = fun θ ↦ A θ + B θ + Cvec := funext hq_split
      rw [heq_sub]
      exact (hA_cont.add hB_cont).add continuousOn_const
    have hq_pt : ∀ θ ∈ Icc 0 τ, discL2Norm h (q θ - N_ref) ≤ C_q * τ := by
      intro θ hθ
      rw [hq_split θ]
      have hA_inf : discLinfNorm (A θ) ≤ K_f1 * τ := by
        rw [discLinfNorm_def]; simpa only [A, ht1_eq] using hf_q1 θ hθ
      have hB_inf : discLinfNorm (B θ) ≤ κ * G_up * K_u1 * τ := by
        rw [discLinfNorm_smul, abs_of_nonneg (mul_nonneg hκ hg_ref.1)]
        have hu_θ : discLinfNorm (u_e (t0 + θ) - u_mid) ≤ K_u1 * τ := by
          rw [discLinfNorm_def,
            show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
          exact hu_q1 θ hθ
        calc κ * g_ref * discLinfNorm (u_e (t0 + θ) - u_mid)
            ≤ (κ * G_up) * (K_u1 * τ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_ref.2 hκ) hu_θ (discLinfNorm_nonneg _)
                (mul_nonneg hκ hG_up)
          _ = κ * G_up * K_u1 * τ := by ring
      have hC_τ : discLinfNorm Cvec ≤ C_1 * T * τ := by
        have hC1_nn : 0 ≤ C_1 := by dsimp only [C_1, C_g1]; positivity
        have hτ2_le : τ ^ 2 ≤ T * τ := by nlinarith [hτ.le, hτ_le_T]
        calc discLinfNorm Cvec ≤ C_1 * τ ^ 2 := hCvec_inf
          _ ≤ C_1 * (T * τ) := mul_le_mul_of_nonneg_left hτ2_le hC1_nn
          _ = C_1 * T * τ := by ring
      have hinf : discLinfNorm (A θ + B θ + Cvec) ≤ (K_f1 + κ * G_up * K_u1 + C_1 * T) * τ := by
        have htri := (discLinfNorm_add_le (A θ + B θ) Cvec).trans
          (add_le_add (discLinfNorm_add_le (A θ) (B θ)) le_rfl)
        linarith
      exact (discL2Norm_le_discLinfNorm_mul hh.le _).trans <| by
        calc discLinfNorm (A θ + B θ + Cvec) * ((M : ℝ) * h)
            ≤ ((K_f1 + κ * G_up * K_u1 + C_1 * T) * τ) * ((M : ℝ) * h) :=
              mul_le_mul_of_nonneg_right hinf (by positivity)
          _ = C_q * τ := by dsimp only [C_q]; ring
    have hR1_bd : discL2Norm h (∫ θ in (0 : ℝ)..τ, (q θ - N_ref)) ≤ C_R1 * τ ^ 3 := by
      have hA_int : IntervalIntegrable A volume 0 τ := by
        have hcomp : ContinuousOn (fun θ ↦ F_e (t0 + θ)) (Icc 0 τ) :=
          hf_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact (hcomp.sub continuousOn_const).intervalIntegrable_of_Icc hτ.le
      have hB_int : IntervalIntegrable B volume 0 τ := by
        have hcomp : ContinuousOn (fun θ ↦ u_e (t0 + θ)) (Icc 0 τ) :=
          hu_cd2.continuousOn.comp (f := fun θ : ℝ ↦ t0 + θ)
            (continuous_const.add continuous_id).continuousOn
            fun θ hθ ↦ ⟨by linarith [ht0_mem.1, hθ.1], by linarith [ht1_mem.2, ht1_eq, hθ.2]⟩
        exact ((hcomp.sub continuousOn_const).const_smul (κ * g_ref)).intervalIntegrable_of_Icc
          hτ.le
      have heq_int : ∫ θ in (0 : ℝ)..τ, (q θ - N_ref) =
          (∫ θ in (0 : ℝ)..τ, A θ) + (∫ θ in (0 : ℝ)..τ, B θ) + τ • Cvec := by
        have hsub : (fun θ ↦ q θ - N_ref) = fun θ ↦ A θ + B θ + Cvec := funext hq_split
        rw [hsub, intervalIntegral.integral_add (hA_int.add hB_int) intervalIntegrable_const,
          intervalIntegral.integral_add hA_int hB_int, intervalIntegral.integral_const, sub_zero]
      have h1 : discLinfNorm (∫ θ in (0 : ℝ)..τ, A θ) ≤ K_f2 * τ ^ 3 := by
        rw [discLinfNorm_def]; simpa only [A, ht1_eq] using hf_qint
      have h2 : discLinfNorm (∫ θ in (0 : ℝ)..τ, B θ) ≤ κ * G_up * K_u2 * τ ^ 3 := by
        have hpull : ∫ θ in (0 : ℝ)..τ, B θ =
            (κ * g_ref) • ∫ θ in (0 : ℝ)..τ, (u_e (t0 + θ) - u_mid) := by
          simp only [B]; rw [intervalIntegral.integral_smul]
        rw [hpull, discLinfNorm_smul, abs_of_nonneg (mul_nonneg hκ hg_ref.1)]
        have hu_i : discLinfNorm (∫ θ in (0 : ℝ)..τ, (u_e (t0 + θ) - u_mid)) ≤ K_u2 * τ ^ 3 := by
          rw [discLinfNorm_def,
            show u_mid = (1 / 2 : ℝ) • (u_e t0 + u_e t1) from rfl, ← ht1_eq]
          exact hu_qint
        calc κ * g_ref * discLinfNorm (∫ θ in (0 : ℝ)..τ, (u_e (t0 + θ) - u_mid))
            ≤ (κ * G_up) * (K_u2 * τ ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_ref.2 hκ) hu_i (discLinfNorm_nonneg _)
                (mul_nonneg hκ hG_up)
          _ = κ * G_up * K_u2 * τ ^ 3 := by ring
      have h3 : discLinfNorm (τ • Cvec) ≤ C_1 * τ ^ 3 := by
        rw [discLinfNorm_smul, abs_of_pos hτ]
        calc τ * discLinfNorm Cvec ≤ τ * (C_1 * τ ^ 2) :=
              mul_le_mul_of_nonneg_left hCvec_inf hτ.le
          _ = C_1 * τ ^ 3 := by ring
      have hinf : discLinfNorm (∫ θ in (0 : ℝ)..τ, (q θ - N_ref)) ≤
          (K_f2 + κ * G_up * K_u2 + C_1) * τ ^ 3 := by
        rw [heq_int]
        have htri := (discLinfNorm_add_le
            ((∫ θ in (0 : ℝ)..τ, A θ) + ∫ θ in (0 : ℝ)..τ, B θ) (τ • Cvec)).trans
          (add_le_add (discLinfNorm_add_le
            (∫ θ in (0 : ℝ)..τ, A θ) (∫ θ in (0 : ℝ)..τ, B θ)) le_rfl)
        linarith
      exact (discL2Norm_le_discLinfNorm_mul hh.le _).trans <| by
        calc discLinfNorm (∫ θ in (0 : ℝ)..τ, (q θ - N_ref)) * ((M : ℝ) * h)
            ≤ ((K_f2 + κ * G_up * K_u2 + C_1) * τ ^ 3) * ((M : ℝ) * h) :=
              mul_le_mul_of_nonneg_right hinf (by positivity)
          _ = C_R1 * τ ^ 3 := by dsimp only [C_R1]; ring
    have hR2_bd : discL2Norm h (∫ θ in (0 : ℝ)..τ,
        (NormedSpace.exp (-(τ - θ) • L_ref) - 1) *ᵥ (q θ - N_ref)) ≤ C_R2 * τ ^ 3 := by
      have hL_psd : L_ref.PosSemidef :=
        posSemidef_gsavLinearOp M (mul_nonneg hκ hg_ref.1)
      have hspec : ∀ μ ∈ spectrum ℝ L_ref, μ ≤ M_h := fun μ hμ ↦ by
        have hbd := (spectrum_gsavLinearOp_bounds M h ε κ g_ref μ hμ).2
        have h1 : κ * g_ref ≤ G_up * κ := by
          rw [mul_comm κ g_ref]; exact mul_le_mul_of_nonneg_right hg_ref.2 hκ
        dsimp only [M_h]; linarith
      calc discL2Norm h (∫ θ in (0 : ℝ)..τ,
              (NormedSpace.exp (-(τ - θ) • L_ref) - 1) *ᵥ (q θ - N_ref))
          ≤ (1 / 2 : ℝ) * M_h * (C_q * τ) * τ ^ 2 :=
            discL2Norm_intervalIntegral_exp_neg_smul_sub_one_mulVec_le hh.le hτ.le hM_h_nn
              hL_psd hspec hq_cont hq_pt
        _ = C_R2 * τ ^ 3 := by dsimp only [C_R2]; ring
    have hsplit_int : ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-(τ - θ) • L_ref) *ᵥ (q θ - N_ref) =
        (∫ θ in (0 : ℝ)..τ, (q θ - N_ref)) +
          ∫ θ in (0 : ℝ)..τ, (NormedSpace.exp (-(τ - θ) • L_ref) - 1) *ᵥ (q θ - N_ref) := by
      have hint1 : IntervalIntegrable (fun θ ↦ q θ - N_ref) volume 0 τ :=
        hq_cont.intervalIntegrable_of_Icc hτ.le
      have hint2 : IntervalIntegrable
          (fun θ ↦ ((NormedSpace.exp (-(τ - θ) • L_ref) - 1) *ᵥ (q θ - N_ref) :
            ZMod M × ZMod M → ℝ)) volume 0 τ := by
        refine ContinuousOn.intervalIntegrable_of_Icc hτ.le ?_
        refine continuousOn_pi.mpr fun p ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
        have hexp : Continuous fun θ : ℝ ↦ NormedSpace.exp (-(τ - θ) • L_ref) - 1 := by
          open scoped Matrix.Norms.Operator in
          exact ((differentiable_exp_smul_const ℝ L_ref).continuous.comp
            (continuous_const.sub continuous_id).neg).sub continuous_const
        exact (hexp.matrix_elem p j).continuousOn.mul
          ((continuous_apply j).comp_continuousOn hq_cont)
      have hadd := intervalIntegral.integral_add hint1 hint2
      rw [← hadd]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [htrunc_int, discL2Norm_smul, abs_inv, abs_of_pos hτ, hsplit_int]
    have htot := (discL2Norm_add_le h _ _).trans (add_le_add hR1_bd hR2_bd)
    calc τ⁻¹ * discL2Norm h ((∫ θ in (0 : ℝ)..τ, (q θ - N_ref)) +
            ∫ θ in (0 : ℝ)..τ, (NormedSpace.exp (-(τ - θ) • L_ref) - 1) *ᵥ (q θ - N_ref))
        ≤ τ⁻¹ * (C_R1 * τ ^ 3 + C_R2 * τ ^ 3) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hτ.le)
      _ = C_u * τ ^ 2 := by dsimp only [C_u]; field_simp [hτ.ne']
  exact ⟨hRu_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg τ)), hRs_bound⟩

end TruncationBounds

end Papers.arxiv_2203_04532
