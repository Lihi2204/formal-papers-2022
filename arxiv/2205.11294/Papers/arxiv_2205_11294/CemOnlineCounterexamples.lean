module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemDiagonalSpace

/-!
# Genuine-Carrier Counterexamples for Section 4.4 of `arXiv:2205.11294v1`

Provides genuine-carrier counterexamples on the 1-dimensional coupled multiscale space
`singleCellDiagMsSubmodule` ($N = 2$, $\Omega = (0, 1)^2$) under standard Lean axioms showing
why the three literal Section 4.4 formulations require repair:

1. `counterexample_cemPicardStepComponentwise_overdetermined`: literal componentwise
   `\eqref{ongmspicard}` (`IsCemPicardStepComponentwise`) has no solution for an asymmetric
   forcing $\mathbf{f}_0 \in [L^2((0, 1)^2)]^2$, whereas coupled `IsCemPicardStep` has a unique
   solution for every guess.
2. `counterexample_initialCemProjectionComponentwise_overdetermined`: literal componentwise
   `\eqref{pms0}` (`IsInitialCemProjectionComponentwise`) has no solution for a nonzero fine-grid
   datum $\mathbf{p}_{h,0} \in \mathbf{V}_h$, whereas coupled `IsInitialCemProjection` has a
   unique solution.
3. `counterexample_literal_predatacem_fails_step_two`: literal `\eqref{predatacem}`
   (`IsLiteralPredatacemTrajectory`), resetting every step $s + 1$ to step-1 data, violates
   `IsCemBackwardEulerTrajectory` at step $s = 1$, whereas repaired `IsCemOnlineTrajectory`
   realizes the exact backward-Euler trajectory on the same data.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`):
  - Section 4.4 (, lines 1061--1086): `\eqref{pms0}`, `\eqref{ongmspicard}`, and
    `\eqref{predatacem}`.

## Formalization notes

- `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`): Notes 4 and 5 (literal
  componentwise testing on coupled $\mathbf{V}_{\mathrm{ms}}$ and literal step-1 reset typo in
  `\eqref{predatacem}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

section Counterexamples

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma valueL_zero (D : Opens (EuclideanSpace ℝ (Fin 2))) :
    (TauCeti.W1p0.valueL (mu := volume) (Omega := D) (p := 2) 0) = 0 :=
  (TauCeti.W1p0.valueL (mu := volume) (Omega := D) (p := 2)).map_zero

private lemma valueL_coeFn_eq {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : RichardsSpace D) (x : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.W1p0.valueL u : EuclideanSpace ℝ (Fin 2) → ℝ) x = TauCeti.W1p.value u.1 x :=
  congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x) (TauCeti.W1p0.valueL_apply u)

private lemma valueL_sub {D : Opens (EuclideanSpace ℝ (Fin 2))} (u v : RichardsSpace D) :
    TauCeti.W1p0.valueL (u - v) = TauCeti.W1p.value u.1 - TauCeti.W1p.value v.1 := by
  rw [(TauCeti.W1p0.valueL (mu := volume) (Omega := D) (p := 2)).map_sub,
    TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply]

private lemma richards_grad_sub_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (c : ℝ) (a b : RichardsSpace Ω) :
    TauCeti.W1p.gradient (a - c • b).1 =
      TauCeti.W1p.gradient a.1 - c • TauCeti.W1p.gradient b.1 := by
  have hsub : (a - c • b).1 = a.1 - c • b.1 := by rw [Submodule.coe_sub, Submodule.coe_smul]
  rw [hsub, ← TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL.map_sub,
    TauCeti.W1p.gradientL.map_smul, TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]

private lemma richards_grad_neg_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (c : ℝ) (b : RichardsSpace Ω) :
    TauCeti.W1p.gradient (-(c • b)).1 = -(c • TauCeti.W1p.gradient b.1) := by
  have hneg : (-(c • b)).1 = -(c • b.1) := by rw [Submodule.coe_neg, Submodule.coe_smul]
  rw [hneg, ← TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL.map_neg,
    TauCeti.W1p.gradientL.map_smul, TauCeti.W1p.gradientL_apply]

private lemma kappa10_diffusionIntegral {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (i : Fin 2) (s u v : RichardsSpace Ω) :
    richardsDiffusionIntegral diagConstKappa Ω i s u v =
      10 * ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient v.1⟫_ℝ := by
  rw [richardsDiffusionIntegral_def]
  simp only [diagConstKappa_apply, integral_const_mul, ← L2.inner_def]

private lemma exchange_diag_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u s : MultiContinuumSpace 2 Ω) (hu : u 0 = u 1) (i : Fin 2) (v : RichardsSpace Ω) :
    richardsExchangeIntegral diagConstExch Ω i s u v = 0 := by
  rw [richardsExchangeIntegral_def, Fin.sum_univ_two]
  rcases fin2_cases i with rfl | rfl <;> simp [hu, diagConstExch_apply]

private lemma exchOne_exchangeIntegral_pair {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (s u : MultiContinuumSpace 2 Ω) (v : RichardsSpace Ω) (a b : Fin 2) :
    ∫ x in Ω, diagConstExch a b x (TauCeti.W1p.value (s a).1 x) (TauCeti.W1p.value (s b).1 x) *
        (TauCeti.W1p.value (u a).1 x - TauCeti.W1p.value (u b).1 x) * TauCeti.W1p.value v.1 x =
      ⟪TauCeti.W1p0.valueL (u a - u b), TauCeti.W1p0.valueL v⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (u a).1) (TauCeti.W1p.value (u b).1)] with x hx
  have hxs : (TauCeti.W1p0.valueL (u a - u b) : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      TauCeti.W1p.value (u a).1 x - TauCeti.W1p.value (u b).1 x :=
    (congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      (valueL_sub (u a) (u b))).trans hx
  rw [RCLike.inner_apply, conj_trivial, valueL_coeFn_eq v x, hxs]
  simp only [diagConstExch_apply, one_mul]
  ring

private lemma exchOne_exchangeIntegral_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (s u : MultiContinuumSpace 2 Ω) (v : RichardsSpace Ω) :
    richardsExchangeIntegral diagConstExch Ω 0 s u v =
      ⟪TauCeti.W1p0.valueL (u 0 - u 1), TauCeti.W1p0.valueL v⟫_ℝ := by
  have hdef := (richardsExchangeIntegral_def diagConstExch Ω 0 s u v).trans (Fin.sum_univ_two _)
  have hl0 : (∫ x in Ω, diagConstExch 0 0 x (TauCeti.W1p.value (s 0).1 x)
      (TauCeti.W1p.value (s 0).1 x) *
      (TauCeti.W1p.value (u 0).1 x - TauCeti.W1p.value (u 0).1 x) *
      TauCeti.W1p.value v.1 x) = 0 := by
    simp only [sub_self, mul_zero, zero_mul, integral_zero]
  exact hdef.trans ((congrArg (· + _) hl0).trans
    ((zero_add _).trans (exchOne_exchangeIntegral_pair s u v 0 1)))

private lemma exchOne_exchangeIntegral_one {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (s u : MultiContinuumSpace 2 Ω) (v : RichardsSpace Ω) :
    richardsExchangeIntegral diagConstExch Ω 1 s u v =
      ⟪TauCeti.W1p0.valueL (u 1 - u 0), TauCeti.W1p0.valueL v⟫_ℝ := by
  have hdef := (richardsExchangeIntegral_def diagConstExch Ω 1 s u v).trans (Fin.sum_univ_two _)
  have hl1 : (∫ x in Ω, diagConstExch 1 1 x (TauCeti.W1p.value (s 1).1 x)
      (TauCeti.W1p.value (s 1).1 x) *
      (TauCeti.W1p.value (u 1).1 x - TauCeti.W1p.value (u 1).1 x) *
      TauCeti.W1p.value v.1 x) = 0 := by
    simp only [sub_self, mul_zero, zero_mul, integral_zero]
  exact hdef.trans ((congrArg (_ + ·) hl1).trans
    ((add_zero _).trans (exchOne_exchangeIntegral_pair s u v 1 0)))

private lemma cemPicardStep_unique
    (W : Submodule ℝ (MultiContinuumSpace 2 unitSquareDomain)) [CompleteSpace W] {τ : ℝ}
    (hτ : 0 < τ) (p_prev : MultiContinuumSpace 2 unitSquareDomain)
    (f_curr : MultiContinuumL2 2 unitSquareDomain) (p_guess : W) :
    ∃! p_next : W,
      IsCemPicardStep W diagConstKappa diagConstExch τ p_prev f_curr p_guess p_next := by
  simp_rw [isCemPicardStep_iff_picardStepForm W isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch τ p_prev f_curr p_guess, and_iff_right hτ]
  exact existsUnique_subspacePicardStep W isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch τ
    (isCoercive_picardStepForm_of_symmetric isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch unitSquareDomain hτ
      ↑p_guess)
    p_prev f_curr

private lemma diag_step_component_eq (p_guess p_next : singleCellDiagMsSubmodule) :
    (1 : ℝ)⁻¹ *
          ⟪TauCeti.W1p0.valueL (p_next.1 0 - 0), TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ +
        richardsDiffusionIntegral diagConstKappa unitSquareDomain 0 (p_guess.1 0) (p_next.1 0)
          (diagBasisFun 0) +
        richardsExchangeIntegral diagConstExch unitSquareDomain 0 p_guess.1 p_next.1
          (diagBasisFun 0) =
      (1 : ℝ)⁻¹ *
            ⟪TauCeti.W1p0.valueL (p_next.1 1 - 0), TauCeti.W1p0.valueL (diagBasisFun 1)⟫_ℝ +
          richardsDiffusionIntegral diagConstKappa unitSquareDomain 1 (p_guess.1 1) (p_next.1 1)
            (diagBasisFun 1) +
          richardsExchangeIntegral diagConstExch unitSquareDomain 1 p_guess.1 p_next.1
            (diagBasisFun 1) := by
  have hp_n : p_next.1 0 = p_next.1 1 := singleCellDiagMsSubmodule_eq_comps p_next.2
  have ht0 : (1 : ℝ)⁻¹ *
        ⟪TauCeti.W1p0.valueL (p_next.1 0 - 0), TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ =
      (1 : ℝ)⁻¹ *
        ⟪TauCeti.W1p0.valueL (p_next.1 1 - 0), TauCeti.W1p0.valueL (diagBasisFun 1)⟫_ℝ :=
    congrArg ((1 : ℝ)⁻¹ * ·)
      (congrArg₂ (⟪·, ·⟫_ℝ) (congrArg (fun z ↦ TauCeti.W1p0.valueL (z - 0)) hp_n)
        (congrArg TauCeti.W1p0.valueL diagBasisFun_diag))
  have hd :
      richardsDiffusionIntegral diagConstKappa unitSquareDomain 0 (p_guess.1 0) (p_next.1 0)
          (diagBasisFun 0) =
        richardsDiffusionIntegral diagConstKappa unitSquareDomain 1 (p_guess.1 1) (p_next.1 1)
          (diagBasisFun 1) :=
    (kappa10_diffusionIntegral 0 (p_guess.1 0) (p_next.1 0) (diagBasisFun 0)).trans
      ((congrArg₂ (fun a b : RichardsSpace unitSquareDomain ↦
        10 * ⟪TauCeti.W1p.gradient a.1, TauCeti.W1p.gradient b.1⟫_ℝ)
        hp_n diagBasisFun_diag).trans
      (kappa10_diffusionIntegral 1 (p_guess.1 1) (p_next.1 1) (diagBasisFun 1)).symm)
  have he :
      richardsExchangeIntegral diagConstExch unitSquareDomain 0 p_guess.1 p_next.1
          (diagBasisFun 0) =
        richardsExchangeIntegral diagConstExch unitSquareDomain 1 p_guess.1 p_next.1
          (diagBasisFun 1) :=
    (exchange_diag_eq_zero p_next.1 p_guess.1 hp_n 0 (diagBasisFun 0)).trans
      (exchange_diag_eq_zero p_next.1 p_guess.1 hp_n 1 (diagBasisFun 1)).symm
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ht0 hd) he

/-- Genuine-carrier counterexample showing that literal componentwise `\eqref{ongmspicard}`
(`IsCemPicardStepComponentwise`) is overdetermined on `singleCellDiagMsSubmodule` (`N = 2`):
for explicit asymmetric forcing $\mathbf{f}_0 \in [L^2((0, 1)^2)]^2$, the coupled Galerkin step
`IsCemPicardStep` has a unique solution for every guess, whereas `IsCemPicardStepComponentwise`
has no solution. -/
theorem counterexample_cemPicardStepComponentwise_overdetermined :
    ∃ f₀ : MultiContinuumL2 2 unitSquareDomain,
      (∀ p_guess : singleCellDiagMsSubmodule, ∃! p_next : singleCellDiagMsSubmodule,
        IsCemPicardStep singleCellDiagMsSubmodule diagConstKappa diagConstExch 1 0 f₀
          p_guess p_next) ∧
      ∀ p_guess p_next : singleCellDiagMsSubmodule,
        ¬ IsCemPicardStepComponentwise singleCellDiagMsSubmodule diagConstKappa diagConstExch 1 0 f₀
          p_guess p_next := by
  let f₀ : MultiContinuumL2 2 unitSquareDomain :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then TauCeti.W1p0.valueL (diagBasisFun 0) else 0
  refine ⟨f₀, fun p_guess ↦ cemPicardStep_unique singleCellDiagMsSubmodule one_pos 0 f₀ p_guess,
    fun p_guess p_next hc ↦ ?_⟩
  have hcomp := (isCemPicardStepComponentwise_iff.mp hc).2
  have h0 := (hcomp 0 diagBasisFun diagBasisFun_mem_singleCellDiagMsSubmodule).2.2
  have h1 := (hcomp 1 diagBasisFun diagBasisFun_mem_singleCellDiagMsSubmodule).2.2
  change (1 : ℝ)⁻¹ *
        ⟪TauCeti.W1p0.valueL (p_next.1 0 - 0), TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ +
      richardsDiffusionIntegral diagConstKappa unitSquareDomain 0 (p_guess.1 0) (p_next.1 0)
        (diagBasisFun 0) +
      richardsExchangeIntegral diagConstExch unitSquareDomain 0 p_guess.1 p_next.1
        (diagBasisFun 0) =
    ⟪f₀ 0, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ at h0
  change (1 : ℝ)⁻¹ *
        ⟪TauCeti.W1p0.valueL (p_next.1 1 - 0), TauCeti.W1p0.valueL (diagBasisFun 1)⟫_ℝ +
      richardsDiffusionIntegral diagConstKappa unitSquareDomain 1 (p_guess.1 1) (p_next.1 1)
        (diagBasisFun 1) +
      richardsExchangeIntegral diagConstExch unitSquareDomain 1 p_guess.1 p_next.1
        (diagBasisFun 1) =
    ⟪f₀ 1, TauCeti.W1p0.valueL (diagBasisFun 1)⟫_ℝ at h1
  have h0_rhs :
      ⟪f₀ 0, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ =
        ‖TauCeti.W1p0.valueL (diagBasisFun 0)‖ ^ 2 := by
    change ⟪TauCeti.W1p0.valueL (diagBasisFun 0), TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ = _
    exact real_inner_self_eq_norm_sq _
  have h1_rhs : ⟪f₀ 1, TauCeti.W1p0.valueL (diagBasisFun 1)⟫_ℝ = 0 := by
    change ⟪(0 : Lp ℝ 2 _), TauCeti.W1p0.valueL (diagBasisFun 1)⟫_ℝ = 0
    exact inner_zero_left _
  have heq := diag_step_component_eq p_guess p_next
  have hsq0 : ‖TauCeti.W1p0.valueL (diagBasisFun 0)‖ ^ 2 = 0 := by
    linarith only [h0, h1, h0_rhs, h1_rhs, heq]
  exact diagBasisFun_zero_val_ne_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

private lemma inner_smul_grad_self (c : ℝ) (u : RichardsSpace unitSquareDomain) :
    ⟪c • TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient u.1⟫_ℝ =
      c * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
  rw [real_inner_smul_left _ _ c, real_inner_self_eq_norm_sq]

private lemma initial_comp_diff_pos (p_ms0 : singleCellDiagMsSubmodule) :
    let p_h0 : MultiContinuumSpace 2 unitSquareDomain :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then benchmarkFineHat else 0
    (richardsDiffusionIntegral diagConstKappa unitSquareDomain 0 (p_h0 0) (p_h0 0 - p_ms0.1 0)
          (diagBasisFun 0) +
        richardsExchangeIntegral diagConstExch unitSquareDomain 0 p_h0 (p_h0 - p_ms0.1)
          (diagBasisFun 0)) -
      (richardsDiffusionIntegral diagConstKappa unitSquareDomain 1 (p_h0 1) (p_h0 1 - p_ms0.1 1)
          (diagBasisFun 1) +
        richardsExchangeIntegral diagConstExch unitSquareDomain 1 p_h0 (p_h0 - p_ms0.1)
          (diagBasisFun 1)) =
      10 * ⟪TauCeti.W1p.gradient benchmarkFineHat.1,
          TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ +
        2 * ⟪TauCeti.W1p0.valueL benchmarkFineHat, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ := by
  intro p_h0
  obtain ⟨c, hc⟩ := (mem_singleCellDiagMsSubmodule_iff p_ms0.1).mp p_ms0.2
  have hp0 : p_h0 0 = benchmarkFineHat := rfl
  have hp1 : p_h0 1 = 0 := rfl
  have hm0 : p_ms0.1 0 = c • diagBasisFun 0 :=
    congrArg (fun z : MultiContinuumSpace 2 unitSquareDomain ↦ z 0) hc.symm
  have hm1 : p_ms0.1 1 = c • diagBasisFun 0 :=
    (congrArg (fun z : MultiContinuumSpace 2 unitSquareDomain ↦ z 1) hc.symm).trans
      (congrArg (c • ·) diagBasisFun_diag.symm)
  have hdiff0 : richardsDiffusionIntegral diagConstKappa unitSquareDomain 0 (p_h0 0)
      (p_h0 0 - p_ms0.1 0) (diagBasisFun 0) =
      10 * ⟪TauCeti.W1p.gradient benchmarkFineHat.1,
          TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ -
        10 * c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2 := by
    have h1 := kappa10_diffusionIntegral 0 (p_h0 0) (p_h0 0 - p_ms0.1 0) (diagBasisFun 0)
    have h2 : p_h0 0 - p_ms0.1 0 = benchmarkFineHat - c • diagBasisFun 0 :=
      congrArg₂ (· - ·) hp0 hm0
    have h3 : TauCeti.W1p.gradient (p_h0 0 - p_ms0.1 0).1 =
        TauCeti.W1p.gradient benchmarkFineHat.1 - c • TauCeti.W1p.gradient (diagBasisFun 0).1 :=
      (congrArg (fun z : RichardsSpace unitSquareDomain ↦ TauCeti.W1p.gradient z.1) h2).trans
        (richards_grad_sub_smul c benchmarkFineHat (diagBasisFun 0))
    have h4 : ⟪TauCeti.W1p.gradient (p_h0 0 - p_ms0.1 0).1,
          TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ =
        ⟪TauCeti.W1p.gradient benchmarkFineHat.1,
          TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ -
        c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2 := by
      have hi1 := congrArg (⟪·, TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ) h3
      have hi2 := inner_sub_left (𝕜 := ℝ) (TauCeti.W1p.gradient benchmarkFineHat.1)
        (c • TauCeti.W1p.gradient (diagBasisFun 0).1) (TauCeti.W1p.gradient (diagBasisFun 0).1)
      have hi3 := inner_smul_grad_self c (diagBasisFun 0)
      exact hi1.trans (hi2.trans (congrArg (_ - ·) hi3))
    calc richardsDiffusionIntegral diagConstKappa unitSquareDomain 0 (p_h0 0)
          (p_h0 0 - p_ms0.1 0) (diagBasisFun 0)
        = 10 * ⟪TauCeti.W1p.gradient (p_h0 0 - p_ms0.1 0).1,
            TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ := h1
      _ = 10 * (⟪TauCeti.W1p.gradient benchmarkFineHat.1,
            TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ -
            c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2) := congrArg (10 * ·) h4
      _ = 10 * ⟪TauCeti.W1p.gradient benchmarkFineHat.1,
            TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ -
            10 * c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2 := by ring
  have hdiff1 : richardsDiffusionIntegral diagConstKappa unitSquareDomain 1 (p_h0 1)
      (p_h0 1 - p_ms0.1 1) (diagBasisFun 1) =
      -10 * c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2 := by
    have h1 := kappa10_diffusionIntegral 1 (p_h0 1) (p_h0 1 - p_ms0.1 1) (diagBasisFun 1)
    have h2 : p_h0 1 - p_ms0.1 1 = -(c • diagBasisFun 0) :=
      (congrArg₂ (· - ·) hp1 hm1).trans (zero_sub _)
    have h3 : TauCeti.W1p.gradient (p_h0 1 - p_ms0.1 1).1 =
        -(c • TauCeti.W1p.gradient (diagBasisFun 0).1) :=
      (congrArg (fun z : RichardsSpace unitSquareDomain ↦ TauCeti.W1p.gradient z.1) h2).trans
        (richards_grad_neg_smul c (diagBasisFun 0))
    have h4 : ⟪TauCeti.W1p.gradient (p_h0 1 - p_ms0.1 1).1,
          TauCeti.W1p.gradient (diagBasisFun 1).1⟫_ℝ =
        -(c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2) := by
      have hi1 := congrArg₂ (⟪·, TauCeti.W1p.gradient ·.1⟫_ℝ) h3 diagBasisFun_diag.symm
      have hi2 := inner_neg_left (𝕜 := ℝ) (c • TauCeti.W1p.gradient (diagBasisFun 0).1)
        (TauCeti.W1p.gradient (diagBasisFun 0).1)
      have hi3 := inner_smul_grad_self c (diagBasisFun 0)
      exact hi1.trans (hi2.trans (congrArg (-·) hi3))
    calc richardsDiffusionIntegral diagConstKappa unitSquareDomain 1 (p_h0 1)
          (p_h0 1 - p_ms0.1 1) (diagBasisFun 1)
        = 10 * ⟪TauCeti.W1p.gradient (p_h0 1 - p_ms0.1 1).1,
            TauCeti.W1p.gradient (diagBasisFun 1).1⟫_ℝ := h1
      _ = 10 * -(c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2) := congrArg (10 * ·) h4
      _ = -10 * c * ‖TauCeti.W1p.gradient (diagBasisFun 0).1‖ ^ 2 := by ring
  have hsub1 : (p_h0 - p_ms0.1) 0 - (p_h0 - p_ms0.1) 1 = benchmarkFineHat := by
    have h0 : (p_h0 - p_ms0.1) 0 - (p_h0 - p_ms0.1) 1 =
        (p_h0 0 - p_ms0.1 0) - (p_h0 1 - p_ms0.1 1) := rfl
    have h1 : (p_h0 0 - p_ms0.1 0) - (p_h0 1 - p_ms0.1 1) =
        (benchmarkFineHat - c • diagBasisFun 0) - (0 - c • diagBasisFun 0) :=
      congrArg₂ (· - ·) (congrArg₂ (· - ·) hp0 hm0) (congrArg₂ (· - ·) hp1 hm1)
    exact h0.trans (h1.trans (by abel))
  have hsub0 : (p_h0 - p_ms0.1) 1 - (p_h0 - p_ms0.1) 0 = -benchmarkFineHat :=
    (neg_sub _ _).symm.trans (congrArg (-·) hsub1)
  have hexch0 : richardsExchangeIntegral diagConstExch unitSquareDomain 0 p_h0
      (p_h0 - p_ms0.1) (diagBasisFun 0) =
      ⟪TauCeti.W1p0.valueL benchmarkFineHat, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ :=
    (exchOne_exchangeIntegral_zero p_h0 (p_h0 - p_ms0.1) (diagBasisFun 0)).trans
      (congrArg (fun z ↦ ⟪TauCeti.W1p0.valueL z, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ) hsub1)
  have hexch1 : richardsExchangeIntegral diagConstExch unitSquareDomain 1 p_h0
      (p_h0 - p_ms0.1) (diagBasisFun 1) =
      -⟪TauCeti.W1p0.valueL benchmarkFineHat, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ :=
    (exchOne_exchangeIntegral_one p_h0 (p_h0 - p_ms0.1) (diagBasisFun 1)).trans
      ((congrArg₂ (⟪·, ·⟫_ℝ)
        ((congrArg TauCeti.W1p0.valueL hsub0).trans
          ((TauCeti.W1p0.valueL (mu := volume) (Omega := unitSquareDomain) (p := 2)).map_neg
            benchmarkFineHat))
        (congrArg TauCeti.W1p0.valueL diagBasisFun_diag.symm)).trans
      (inner_neg_left _ _))
  linarith only [hdiff0, hdiff1, hexch0, hexch1]

/-- Genuine-carrier counterexample showing that literal componentwise `\eqref{pms0}`
(`IsInitialCemProjectionComponentwise`) has no solution on `singleCellDiagMsSubmodule` for an
explicit fine-grid datum $\mathbf{p}_{h,0} \in \mathbf{V}_h$, while the coupled initial
projection `IsInitialCemProjection` has a unique solution. -/
theorem counterexample_initialCemProjectionComponentwise_overdetermined :
    ∃ p_h0 : MultiContinuumSpace 2 unitSquareDomain,
      p_h0 ∈ multiContinuumQ1Submodule 2 benchmarkFineGrid ∧ p_h0 ≠ 0 ∧
      (∃! p_ms0 : singleCellDiagMsSubmodule,
        IsInitialCemProjection singleCellDiagMsSubmodule diagConstKappa diagConstExch p_h0
          p_ms0) ∧
      ∀ p_ms0 : singleCellDiagMsSubmodule,
        ¬ IsInitialCemProjectionComponentwise singleCellDiagMsSubmodule diagConstKappa
          diagConstExch p_h0 p_ms0 := by
  let p_h0 : MultiContinuumSpace 2 unitSquareDomain :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then benchmarkFineHat else 0
  have hp_mem : p_h0 ∈ multiContinuumQ1Submodule 2 benchmarkFineGrid :=
    (mem_multiContinuumQ1Submodule_iff benchmarkFineGrid).mpr fun i ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact benchmarkFineHat_mem_bilinearQ1
      · exact Submodule.zero_mem _
  have hp_ne : p_h0 ≠ 0 := fun h ↦
    benchmarkFineHat_ne_zero (congrArg (fun z : MultiContinuumSpace 2 unitSquareDomain ↦ z 0) h)
  refine ⟨p_h0, hp_mem, hp_ne,
    existsUnique_initialCemProjection_of_symmetric singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
      isSymmetricExchange_diagConstExch (by decide) isBounded_unitSquareDomain p_h0,
    fun p_ms0 hc ↦ ?_⟩
  have hcomp := isInitialCemProjectionComponentwise_iff.mp hc
  have h0 := (hcomp 0 diagBasisFun diagBasisFun_mem_singleCellDiagMsSubmodule).2.2
  have h1 := (hcomp 1 diagBasisFun diagBasisFun_mem_singleCellDiagMsSubmodule).2.2
  change richardsDiffusionIntegral diagConstKappa unitSquareDomain 0 (p_h0 0) (p_h0 0 - p_ms0.1 0)
      (diagBasisFun 0) +
    richardsExchangeIntegral diagConstExch unitSquareDomain 0 p_h0 (p_h0 - p_ms0.1)
      (diagBasisFun 0) = 0 at h0
  change richardsDiffusionIntegral diagConstKappa unitSquareDomain 1 (p_h0 1) (p_h0 1 - p_ms0.1 1)
      (diagBasisFun 1) +
    richardsExchangeIntegral diagConstExch unitSquareDomain 1 p_h0 (p_h0 - p_ms0.1)
      (diagBasisFun 1) = 0 at h1
  have hdiff := initial_comp_diff_pos p_ms0
  have hpos : 0 < 10 * ⟪TauCeti.W1p.gradient benchmarkFineHat.1,
      TauCeti.W1p.gradient (diagBasisFun 0).1⟫_ℝ +
      2 * ⟪TauCeti.W1p0.valueL benchmarkFineHat, TauCeti.W1p0.valueL (diagBasisFun 0)⟫_ℝ :=
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) inner_grad_q1Hat_diagBasisFun_pos)
      (mul_nonneg zero_le_two inner_val_q1Hat_diagBasisFun_nonneg)
  linarith only [h0, h1, hdiff, hpos]

private lemma picardStepForm_constCoeff_indep (τ : ℝ)
    (u w v : MultiContinuumSpace 2 unitSquareDomain) :
    picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        unitSquareDomain τ u w v =
      picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        unitSquareDomain τ 0 w v := by
  simp only [picardStepForm_apply, coupledRichardsForm_apply, richardsDiffusionIntegral_def,
    richardsExchangeIntegral_def, diagConstKappa_apply, diagConstExch_apply]

private lemma picardStepForm_zero_apply (u v : MultiContinuumSpace 2 unitSquareDomain) :
    picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
      unitSquareDomain 1 u 0 v = 0 := by
  let P := picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
    unitSquareDomain 1 u
  change P 0 v = 0
  rw [P.map_zero, zero_apply]

private lemma isCemPicardStep_constCoeff_eq
    (p_prev : MultiContinuumSpace 2 unitSquareDomain) (f_curr : MultiContinuumL2 2 unitSquareDomain)
    (u p : singleCellDiagMsSubmodule)
    (hp : IsCemPicardStep singleCellDiagMsSubmodule diagConstKappa diagConstExch 1 p_prev
      f_curr u p) :
    let hcoerc := isCoercive_picardStepForm_of_symmetric isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch unitSquareDomain one_pos
    p = subspacePicardMap singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch 1 hcoerc p_prev f_curr 0 := by
  intro hcoerc
  have hp' := ((isCemPicardStep_iff_picardStepForm singleCellDiagMsSubmodule
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 p_prev f_curr u p).mp hp).2
  exact eq_subspacePicardMap singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch 1 hcoerc (u := 0) (p := p)
    fun v ↦ (picardStepForm_constCoeff_indep 1 u.1 p.1 v.1).symm.trans (hp' v)

private lemma constantCoeff_picardIterates_succ (p_prev : MultiContinuumSpace 2 unitSquareDomain)
    (f_curr : MultiContinuumL2 2 unitSquareDomain) (p_guess : singleCellDiagMsSubmodule) (n : ℕ) :
    let hcoerc := isCoercive_picardStepForm_of_symmetric isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch unitSquareDomain one_pos
    picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch 1 hcoerc p_prev f_curr p_guess (n + 1) =
      subspacePicardMap singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch 1 hcoerc p_prev f_curr 0 :=
  isCemPicardStep_constCoeff_eq p_prev f_curr _ _
    (isCemPicardStep_picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch 1 one_pos _ p_prev f_curr p_guess n)

private lemma isInitialCemProjection_zero_iff (p_ms0 : singleCellDiagMsSubmodule) :
    IsInitialCemProjection singleCellDiagMsSubmodule diagConstKappa diagConstExch 0 p_ms0 ↔
      p_ms0 = 0 := by
  have h0 : IsInitialCemProjection singleCellDiagMsSubmodule diagConstKappa diagConstExch 0
      (0 : singleCellDiagMsSubmodule) :=
    (isInitialCemProjection_iff_coupledRichardsForm singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 0 0).mpr
      fun v ↦ by simp only [Submodule.coe_zero, map_zero, zero_apply]
  refine ⟨fun hp ↦ (existsUnique_initialCemProjection_of_symmetric singleCellDiagMsSubmodule
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
    isSymmetricExchange_diagConstExch (by decide) isBounded_unitSquareDomain 0).unique hp h0,
    fun h ↦ h ▸ h0⟩

private lemma msSpace_comp_ne_zero {w : singleCellDiagMsSubmodule} (hw : w ≠ 0) (i : Fin 2) :
    w.1 i ≠ 0 := by
  obtain ⟨c, hc⟩ := (mem_singleCellDiagMsSubmodule_iff w.1).mp w.2
  have hc0 : c ≠ 0 := fun h0 ↦ hw (Subtype.ext (by rw [← hc, h0, zero_smul]; rfl))
  intro hi
  have hv0i : diagBasisFun i = 0 :=
    (smul_eq_zero.mp ((congrArg (fun z : MultiContinuumSpace 2 unitSquareDomain ↦ z i) hc).trans
      hi)).resolve_left hc0
  rcases fin2_cases i with rfl | rfl
  · exact diagBasisFun_zero_ne_zero hv0i
  · exact diagBasisFun_zero_ne_zero (diagBasisFun_diag.trans hv0i)

private lemma msSpace_val_norm_pos {w : singleCellDiagMsSubmodule} (hw : w ≠ 0) (i : Fin 2) :
    0 < ‖TauCeti.W1p0.valueL (w.1 i)‖ :=
  norm_pos_iff.mpr fun h0 ↦
    msSpace_comp_ne_zero hw i
      (w1p0_valueL_injective unitSquareDomain (h0.trans (valueL_zero unitSquareDomain).symm))

private lemma msSpace_val_ne_zero {w : singleCellDiagMsSubmodule} (hw : w ≠ 0) :
    multiContinuumValueL 2 unitSquareDomain w.1 ≠ 0 := fun hz ↦
  (msSpace_val_norm_pos hw 0).ne' (norm_eq_zero.mpr (by
    have h0 := congrArg (fun z : MultiContinuumL2 2 unitSquareDomain ↦ z 0) hz
    rwa [multiContinuumValueL_apply_eq_valueL, PiLp.zero_apply] at h0))

private lemma meetsPicardStoppingCriterion_self {w : MultiContinuumSpace 2 unitSquareDomain}
    (hw : ∀ i : Fin 2, 0 < ‖TauCeti.W1p0.valueL (w i)‖) :
    MeetsPicardStoppingCriterion unitSquareDomain (1 / 2) w w := by
  refine meetsPicardStoppingCriterion_iff.mpr ⟨by norm_num, fun i ↦ ⟨hw i, ?_⟩⟩
  have hdiff : TauCeti.W1p0.valueL (w i - w i) = 0 :=
    (congrArg TauCeti.W1p0.valueL (sub_self (w i))).trans (valueL_zero unitSquareDomain)
  rw [hdiff, norm_zero, zero_div]
  norm_num

/-- Genuine-carrier counterexample showing that literal `\eqref{predatacem}`
(`IsLiteralPredatacemTrajectory`, resetting every time step $s + 1$ to $\mathbf{p}_{\mathrm{ms},
1}^{\alpha_0}$) fails `IsCemBackwardEulerTrajectory` at step $s = 1$, whereas the repaired
`IsCemOnlineTrajectory` realizes the exact `IsCemBackwardEulerTrajectory` on the same data. -/
theorem counterexample_literal_predatacem_fails_step_two :
    ∃ (f : ℕ → MultiContinuumL2 2 unitSquareDomain)
      (p_guess : ℕ → singleCellDiagMsSubmodule)
      (iter : ℕ → ℕ → singleCellDiagMsSubmodule)
      (p_ms : ℕ → singleCellDiagMsSubmodule),
      IsLiteralPredatacemTrajectory singleCellDiagMsSubmodule diagConstKappa diagConstExch 2 2
        (1 / 2) 0 f p_guess iter p_ms ∧
      (∀ (p_guess' : ℕ → singleCellDiagMsSubmodule)
        (iter' : ℕ → ℕ → singleCellDiagMsSubmodule)
        (p_ms' : ℕ → singleCellDiagMsSubmodule),
        IsLiteralPredatacemTrajectory singleCellDiagMsSubmodule diagConstKappa diagConstExch 2 2
          (1 / 2) 0 f p_guess' iter' p_ms' →
          ¬ IsCemBackwardEulerTrajectory singleCellDiagMsSubmodule diagConstKappa diagConstExch 2 2
            0 f p_ms') ∧
      ∃ (p_guess' : ℕ → singleCellDiagMsSubmodule)
        (iter' : ℕ → ℕ → singleCellDiagMsSubmodule)
        (p_ms' : ℕ → singleCellDiagMsSubmodule),
        IsCemOnlineTrajectory singleCellDiagMsSubmodule diagConstKappa diagConstExch 2 2
          (1 / 2) 0 f p_guess' iter' p_ms' ∧
        IsCemBackwardEulerTrajectory singleCellDiagMsSubmodule diagConstKappa diagConstExch 2 2
          0 f p_ms' := by
  let hcoerc := isCoercive_picardStepForm_of_symmetric isConductivityFamily_diagConstKappa
    isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch unitSquareDomain one_pos
  let f : ℕ → MultiContinuumL2 2 unitSquareDomain :=
    fun s ↦ if s = 1 then multiContinuumValueL 2 unitSquareDomain diagBasisFun else 0
  let p_step1 : singleCellDiagMsSubmodule :=
    subspacePicardMap singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch 1 hcoerc 0 (f 1) 0
  let p_step2 : singleCellDiagMsSubmodule :=
    subspacePicardMap singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch 1 hcoerc p_step1.1 (f 2) 0
  have hτ : temporalStepSize 2 2 = 1 := by norm_num [temporalStepSize_def]
  let diagElem : singleCellDiagMsSubmodule :=
    ⟨diagBasisFun, diagBasisFun_mem_singleCellDiagMsSubmodule⟩
  have hdiag_ne : diagElem ≠ 0 := fun h0 ↦
    diagBasisFun_zero_ne_zero (congrArg (fun z : singleCellDiagMsSubmodule ↦ z.1 0) h0)
  have hdiag_val_nz : multiContinuumValueL 2 unitSquareDomain diagBasisFun ≠ 0 :=
    msSpace_val_ne_zero hdiag_ne
  have hmcv_zero : multiContinuumValueL 2 unitSquareDomain 0 = 0 :=
    (multiContinuumValueL 2 unitSquareDomain).map_zero
  have hp1_ne : p_step1 ≠ 0 := by
    intro h0
    have hs := ((isCemPicardStep_iff_picardStepForm singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 0 (f 1)
      0 p_step1).mp (isCemPicardStep_subspacePicardMap singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 one_pos hcoerc
      0 (f 1) 0)).2 diagElem
    have hlhs :
        picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
          unitSquareDomain 1 ((0 : singleCellDiagMsSubmodule) :
            MultiContinuumSpace 2 unitSquareDomain) p_step1.1 diagElem.1 = 0 := by
      have h1 := congrArg (fun z : singleCellDiagMsSubmodule ↦
        picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
          unitSquareDomain 1 ((0 : singleCellDiagMsSubmodule) :
            MultiContinuumSpace 2 unitSquareDomain) z.1 diagElem.1) h0
      exact h1.trans (picardStepForm_zero_apply _ diagElem.1)
    have hrhs :
        picardStepRHS unitSquareDomain 1 0 (f 1) diagElem.1 =
          ‖multiContinuumValueL 2 unitSquareDomain diagBasisFun‖ ^ 2 := by
      have h1 := picardStepRHS_apply unitSquareDomain 1 0 (f 1) diagElem.1
      have h2 : (1 : ℝ)⁻¹ * ⟪multiContinuumValueL 2 unitSquareDomain 0,
          multiContinuumValueL 2 unitSquareDomain diagElem.1⟫_ℝ = 0 :=
        (congrArg (fun z ↦ (1 : ℝ)⁻¹ * ⟪z, multiContinuumValueL 2 unitSquareDomain diagElem.1⟫_ℝ)
          hmcv_zero).trans ((congrArg ((1 : ℝ)⁻¹ * ·) (inner_zero_left _)).trans (mul_zero _))
      have hf1 : f 1 = multiContinuumValueL 2 unitSquareDomain diagBasisFun := rfl
      have hd1 : diagElem.1 = diagBasisFun := rfl
      have h3 : ⟪f 1, multiContinuumValueL 2 unitSquareDomain diagElem.1⟫_ℝ =
          ‖multiContinuumValueL 2 unitSquareDomain diagBasisFun‖ ^ 2 :=
        (congrArg₂ (⟪·, multiContinuumValueL 2 unitSquareDomain ·⟫_ℝ) hf1 hd1).trans
          (real_inner_self_eq_norm_sq _)
      exact h1.trans ((congrArg₂ (· + ·) h3 h2).trans (add_zero _))
    have hsq : ‖multiContinuumValueL 2 unitSquareDomain diagBasisFun‖ ^ 2 = 0 :=
      (hlhs.symm.trans (hs.trans hrhs)).symm
    exact hdiag_val_nz (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hp2_ne : p_step2 ≠ 0 := by
    intro h0
    have hs := ((isCemPicardStep_iff_picardStepForm singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 p_step1.1 (f 2)
      0 p_step2).mp (isCemPicardStep_subspacePicardMap singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 one_pos hcoerc
      p_step1.1 (f 2) 0)).2 p_step1
    have hlhs :
        picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
          unitSquareDomain 1 ((0 : singleCellDiagMsSubmodule) :
            MultiContinuumSpace 2 unitSquareDomain) p_step2.1 p_step1.1 = 0 := by
      have h1 := congrArg (fun z : singleCellDiagMsSubmodule ↦
        picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
          unitSquareDomain 1 ((0 : singleCellDiagMsSubmodule) :
            MultiContinuumSpace 2 unitSquareDomain) z.1 p_step1.1) h0
      exact h1.trans (picardStepForm_zero_apply _ p_step1.1)
    have hrhs :
        picardStepRHS unitSquareDomain 1 p_step1.1 (f 2) p_step1.1 =
          ‖multiContinuumValueL 2 unitSquareDomain p_step1.1‖ ^ 2 := by
      have h1 := picardStepRHS_apply unitSquareDomain 1 p_step1.1 (f 2) p_step1.1
      have hf2 : f 2 = 0 := rfl
      have h2 : ⟪f 2, multiContinuumValueL 2 unitSquareDomain p_step1.1⟫_ℝ = 0 :=
        (congrArg (⟪·, multiContinuumValueL 2 unitSquareDomain p_step1.1⟫_ℝ) hf2).trans
          (inner_zero_left _)
      have h3 : (1 : ℝ)⁻¹ * ⟪multiContinuumValueL 2 unitSquareDomain p_step1.1,
          multiContinuumValueL 2 unitSquareDomain p_step1.1⟫_ℝ =
          ‖multiContinuumValueL 2 unitSquareDomain p_step1.1‖ ^ 2 :=
        (congrArg (· * _) inv_one).trans ((one_mul _).trans (real_inner_self_eq_norm_sq _))
      exact h1.trans ((congrArg₂ (· + ·) h2 h3).trans (zero_add _))
    have hsq : ‖multiContinuumValueL 2 unitSquareDomain p_step1.1‖ ^ 2 = 0 :=
      (hlhs.symm.trans (hs.trans hrhs)).symm
    exact msSpace_val_ne_zero hp1_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let p_guess : ℕ → singleCellDiagMsSubmodule := fun _ ↦ 0
  let p_lit : ℕ → singleCellDiagMsSubmodule := fun s ↦ if s = 0 then 0 else p_step1
  let iter_lit (s n : ℕ) : singleCellDiagMsSubmodule :=
    picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch 1 hcoerc (p_lit s).1 (f (s + 1)) 0 n
  have hstop (w : singleCellDiagMsSubmodule) (hw : w ≠ 0) :
      MeetsPicardStoppingCriterion unitSquareDomain (1 / 2) w.1 w.1 :=
    meetsPicardStoppingCriterion_self (msSpace_val_norm_pos hw)
  have hlit_ok : IsLiteralPredatacemTrajectory singleCellDiagMsSubmodule diagConstKappa
      diagConstExch 2 2 (1 / 2) 0 f p_guess iter_lit p_lit := by
    refine (isLiteralPredatacemTrajectory_iff).mpr ⟨by norm_num, by decide, by norm_num,
      (isInitialCemProjection_zero_iff 0).mpr rfl, 1, ?_, fun s hs ↦ ?_⟩
    · have hi1 : iter_lit 0 1 = p_step1 :=
        constantCoeff_picardIterates_succ (p_lit 0).1 (f 1) 0 0
      have hi2 : iter_lit 0 2 = p_step1 :=
        constantCoeff_picardIterates_succ (p_lit 0).1 (f 1) 0 1
      exact (congrArg₂ (fun a b : singleCellDiagMsSubmodule ↦
          MeetsPicardStoppingCriterion unitSquareDomain (1 / 2) a.1 b.1)
        hi1 hi2).mpr (hstop p_step1 hp1_ne)
    · refine ⟨picardIterates_zero _ _ _ _ _ _ _ _, fun n ↦ ?_, ?_⟩
      · exact (congrArg (fun t ↦ IsCemPicardStep singleCellDiagMsSubmodule diagConstKappa
            diagConstExch t (p_lit s).1 (f (s + 1)) (iter_lit s n) (iter_lit s (n + 1)))
          hτ).mpr (isCemPicardStep_picardIterates singleCellDiagMsSubmodule
            isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 one_pos hcoerc
            (p_lit s).1 (f (s + 1)) 0 n)
      · have hi2 : iter_lit 0 2 = p_step1 :=
          constantCoeff_picardIterates_succ (p_lit 0).1 (f 1) 0 1
        exact (ite_eq_right (Nat.succ_ne_zero s)).trans hi2.symm
  refine ⟨f, p_guess, iter_lit, p_lit, hlit_ok, fun pg it p_ms hlit hbe ↦ ?_, ?_⟩
  · obtain ⟨-, -, -, hinit, n₀, -, hstep⟩ := isLiteralPredatacemTrajectory_iff.mp hlit
    have hp0 : p_ms 0 = 0 := (isInitialCemProjection_zero_iff (p_ms 0)).mp hinit
    have hstep0 : IsCemPicardStep singleCellDiagMsSubmodule diagConstKappa diagConstExch 1
        (0 : singleCellDiagMsSubmodule).1 (f 1) (it 0 n₀) (it 0 (n₀ + 1)) :=
      (congrArg₂ (fun t p ↦ IsCemPicardStep singleCellDiagMsSubmodule diagConstKappa
          diagConstExch t p (f 1) (it 0 n₀) (it 0 (n₀ + 1)))
        hτ (congrArg Subtype.val hp0)).mp ((hstep 0 (by decide)).2.1 n₀)
    have hn0 : it 0 (n₀ + 1) = p_step1 :=
      isCemPicardStep_constCoeff_eq 0 (f 1) (it 0 n₀) _ hstep0
    have hp1 : p_ms 1 = p_step1 := (hstep 0 (by decide)).2.2.trans hn0
    have hp2 : p_ms 2 = p_step1 := (hstep 1 (by decide)).2.2.trans hn0
    have hbe_raw : IsSubspaceBackwardEulerStep singleCellDiagMsSubmodule diagConstKappa
        diagConstExch (temporalStepSize 2 2) (p_ms 1).1 (f 2) (p_ms 2) :=
      (isCemBackwardEulerTrajectory_iff.mp hbe).2.2.2 1 (by decide)
    have hbe1 : IsSubspaceBackwardEulerStep singleCellDiagMsSubmodule diagConstKappa
        diagConstExch 1 p_step1.1 (f 2) p_step1 :=
      (congrArg (fun p : singleCellDiagMsSubmodule ↦
          IsSubspaceBackwardEulerStep singleCellDiagMsSubmodule diagConstKappa
            diagConstExch 1 p.1 (f 2) p_step1) hp1).mp
        ((congrArg (fun q : singleCellDiagMsSubmodule ↦
            IsSubspaceBackwardEulerStep singleCellDiagMsSubmodule diagConstKappa
              diagConstExch 1 (p_ms 1).1 (f 2) q) hp2).mp
          ((congrArg (fun t ↦ IsSubspaceBackwardEulerStep singleCellDiagMsSubmodule diagConstKappa
              diagConstExch t (p_ms 1).1 (f 2) (p_ms 2)) hτ).mp hbe_raw))
    have hform := ((isSubspaceBackwardEulerStep_iff_coupledRichardsForm singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 p_step1.1 (f 2)
      p_step1).mp hbe1).2 p_step1.1 p_step1.2
    have hlhs_t : (1 : ℝ)⁻¹ * ⟪multiContinuumValueL 2 unitSquareDomain (p_step1.1 - p_step1.1),
        multiContinuumValueL 2 unitSquareDomain p_step1.1⟫_ℝ = 0 := by
      have hv0 : multiContinuumValueL 2 unitSquareDomain (p_step1.1 - p_step1.1) = 0 :=
        (congrArg (multiContinuumValueL 2 unitSquareDomain) (sub_self p_step1.1)).trans hmcv_zero
      exact (congrArg (fun z ↦ (1 : ℝ)⁻¹ * ⟪z, multiContinuumValueL 2 unitSquareDomain
        p_step1.1⟫_ℝ) hv0).trans ((congrArg ((1 : ℝ)⁻¹ * ·) (inner_zero_left _)).trans
          (mul_zero _))
    have hf2 : f 2 = 0 := rfl
    have hrhs_t : ⟪f 2, multiContinuumValueL 2 unitSquareDomain p_step1.1⟫_ℝ = 0 :=
      (congrArg (⟪·, multiContinuumValueL 2 unitSquareDomain p_step1.1⟫_ℝ) hf2).trans
        (inner_zero_left _)
    have hform0 : coupledRichardsForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain p_step1.1 p_step1.1 p_step1.1 = 0 := by
      linarith only [hform, hlhs_t, hrhs_t]
    obtain ⟨ce, hce_pos, hce⟩ := isCoercive_coupledRichardsForm isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch (by decide : 0 < 2)
      isBounded_unitSquareDomain p_step1.1
    have hle0 := hce p_step1.1
    have hnorm0 : p_step1.1 = 0 := by
      by_contra hnz
      have hlt : 0 < ‖p_step1.1‖ := norm_pos_iff.mpr hnz
      have hpos : 0 < ce * ‖p_step1.1‖ * ‖p_step1.1‖ := mul_pos (mul_pos hce_pos hlt) hlt
      linarith only [hpos, hle0, hform0]
    exact hp1_ne (Subtype.ext hnorm0)
  · let p_rep : ℕ → singleCellDiagMsSubmodule :=
      fun s ↦ if s = 0 then 0 else if s = 1 then p_step1 else p_step2
    let iter_rep (s n : ℕ) : singleCellDiagMsSubmodule :=
      picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch 1 hcoerc (p_rep s).1 (f (s + 1)) 0 n
    have hsucc (s : ℕ) (hs : s < 2) :
        p_rep (s + 1) = subspacePicardMap singleCellDiagMsSubmodule
          isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc
          (p_rep s).1 (f (s + 1)) 0 := by
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · have h0 : (p_rep 0).1 = 0 :=
          (congrArg Subtype.val (ite_eq_left (c := (0 : ℕ) = 0) rfl)).trans Submodule.coe_zero
        have h1 : p_rep 1 = p_step1 :=
          (ite_eq_right (by decide : (1 : ℕ) ≠ 0)).trans (ite_eq_left (rfl : (1 : ℕ) = 1))
        exact h1.trans (congrArg (fun p ↦ subspacePicardMap singleCellDiagMsSubmodule
          isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc
          p (f 1) 0) h0.symm)
      · have h1 : p_rep 1 = p_step1 :=
          (ite_eq_right (by decide : (1 : ℕ) ≠ 0)).trans (ite_eq_left (rfl : (1 : ℕ) = 1))
        have h2 : p_rep 2 = p_step2 :=
          (ite_eq_right (by decide : (2 : ℕ) ≠ 0)).trans (ite_eq_right (by decide : (2 : ℕ) ≠ 1))
        exact h2.trans (congrArg (fun p : singleCellDiagMsSubmodule ↦
          subspacePicardMap singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
            isExchangeFamily_diagConstExch 1 hcoerc p.1 (f 2) 0) h1.symm)
    refine ⟨p_guess, iter_rep, p_rep,
      (isCemOnlineTrajectory_iff).mpr ⟨by norm_num, by decide, by norm_num,
        (isInitialCemProjection_zero_iff 0).mpr rfl, fun s hs ↦ ?_⟩,
      (isCemBackwardEulerTrajectory_iff).mpr ⟨by norm_num, by decide,
        (isInitialCemProjection_zero_iff 0).mpr rfl, fun s hs ↦ ?_⟩⟩
    · refine ⟨picardIterates_zero _ _ _ _ _ _ _ _, fun n ↦ ?_, 1, ?_, ?_⟩
      · exact (congrArg (fun t ↦ IsCemPicardStep singleCellDiagMsSubmodule diagConstKappa
            diagConstExch t (p_rep s).1 (f (s + 1)) (iter_rep s n) (iter_rep s (n + 1)))
          hτ).mpr (isCemPicardStep_picardIterates singleCellDiagMsSubmodule
            isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 one_pos hcoerc
            (p_rep s).1 (f (s + 1)) 0 n)
      · have hi1 : iter_rep s 1 = subspacePicardMap singleCellDiagMsSubmodule
            isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc
            (p_rep s).1 (f (s + 1)) 0 :=
          constantCoeff_picardIterates_succ (p_rep s).1 (f (s + 1)) 0 0
        have hi2 : iter_rep s 2 = subspacePicardMap singleCellDiagMsSubmodule
            isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc
            (p_rep s).1 (f (s + 1)) 0 :=
          constantCoeff_picardIterates_succ (p_rep s).1 (f (s + 1)) 0 1
        refine (congrArg₂ (fun a b : singleCellDiagMsSubmodule ↦
            MeetsPicardStoppingCriterion unitSquareDomain (1 / 2) a.1 b.1)
          hi1 hi2).mpr ?_
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact hstop p_step1 hp1_ne
        · exact hstop p_step2 hp2_ne
      · have hi2 : iter_rep s 2 = subspacePicardMap singleCellDiagMsSubmodule
            isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc
            (p_rep s).1 (f (s + 1)) 0 :=
          constantCoeff_picardIterates_succ (p_rep s).1 (f (s + 1)) 0 1
        exact (hsucc s hs).trans hi2.symm
    · refine (congrArg (fun t ↦ IsSubspaceBackwardEulerStep singleCellDiagMsSubmodule
          diagConstKappa diagConstExch t (p_rep s).1 (f (s + 1)) (p_rep (s + 1)))
        hτ).mpr ((isSubspaceBackwardEulerStep_iff_coupledRichardsForm singleCellDiagMsSubmodule
          isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 (p_rep s).1
          (f (s + 1)) (p_rep (s + 1))).mpr ⟨one_pos, fun v hv ↦ ?_⟩)
      refine (picardStepForm_eq_picardStepRHS_iff isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain 1 (p_rep s).1 (f (s + 1))
        (p_rep (s + 1)).1 (p_rep (s + 1)).1 v).mp ?_
      have hconst := picardStepForm_constCoeff_indep 1 (p_rep (s + 1)).1 (p_rep (s + 1)).1 v
      have hmap := ((isCemPicardStep_iff_picardStepForm singleCellDiagMsSubmodule
        isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 (p_rep s).1
        (f (s + 1)) 0 (subspacePicardMap singleCellDiagMsSubmodule
          isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc
          (p_rep s).1 (f (s + 1)) 0)).mp
        (isCemPicardStep_subspacePicardMap singleCellDiagMsSubmodule
          isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 one_pos hcoerc
          (p_rep s).1 (f (s + 1)) 0)).2 ⟨v, hv⟩
      have hconst' : picardStepForm isConductivityFamily_diagConstKappa
          isExchangeFamily_diagConstExch unitSquareDomain 1 (p_rep (s + 1)).1
          (p_rep (s + 1)).1 v =
          picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
            unitSquareDomain 1 0
            (subspacePicardMap singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
              isExchangeFamily_diagConstExch 1 hcoerc (p_rep s).1 (f (s + 1)) 0).1 v :=
        hconst.trans (congrArg (fun p : singleCellDiagMsSubmodule ↦
          picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
            unitSquareDomain 1 0 p.1 v) (hsucc s hs))
      exact hconst'.trans hmap

private lemma witness_diag_step_coeff_pos
    (hcoerc : ∀ u : MultiContinuumSpace 2 unitSquareDomain,
      IsCoercive (picardStepForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain 1 u))
    (p_prev : singleCellDiagMsSubmodule)
    (hprev_nonneg : 0 ≤ ⟪multiContinuumValueL 2 unitSquareDomain p_prev.1,
      multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ) :
    ∃ c > (0 : ℝ),
      c • diagBasisFun = (subspacePicardMap singleCellDiagMsSubmodule
        isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc p_prev.1
        (multiContinuumValueL 2 unitSquareDomain diagBasisFun) 0).1 := by
  let diagElem : singleCellDiagMsSubmodule :=
    ⟨diagBasisFun, diagBasisFun_mem_singleCellDiagMsSubmodule⟩
  have hdiag_ne : diagElem ≠ 0 := fun h ↦
    diagBasisFun_zero_ne_zero (congrArg (fun z : singleCellDiagMsSubmodule ↦ z.1 0) h)
  have hval_pos : 0 < ‖multiContinuumValueL 2 unitSquareDomain diagBasisFun‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (msSpace_val_ne_zero hdiag_ne))
  let p_sol : singleCellDiagMsSubmodule := subspacePicardMap singleCellDiagMsSubmodule
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc p_prev.1
    (multiContinuumValueL 2 unitSquareDomain diagBasisFun) 0
  obtain ⟨c, hc_eq⟩ := (mem_singleCellDiagMsSubmodule_iff p_sol.1).mp p_sol.2
  have hvar : picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
        unitSquareDomain 1 0 p_sol.1 diagBasisFun =
      picardStepRHS unitSquareDomain 1 p_prev.1
        (multiContinuumValueL 2 unitSquareDomain diagBasisFun) diagBasisFun :=
    (picardStepForm_constCoeff_indep 1 (0 : singleCellDiagMsSubmodule).1 p_sol.1
      diagBasisFun).symm.trans
      (picardStepForm_subspacePicardMap singleCellDiagMsSubmodule
        isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc p_prev.1
        (multiContinuumValueL 2 unitSquareDomain diagBasisFun) 0 diagElem)
  have hrhs_pos : 0 < picardStepRHS unitSquareDomain 1 p_prev.1
      (multiContinuumValueL 2 unitSquareDomain diagBasisFun) diagBasisFun := by
    have h1 := picardStepRHS_apply unitSquareDomain 1 p_prev.1
      (multiContinuumValueL 2 unitSquareDomain diagBasisFun) diagBasisFun
    have h2 : 0 < ⟪multiContinuumValueL 2 unitSquareDomain diagBasisFun,
        multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ :=
      (real_inner_self_eq_norm_sq
        (multiContinuumValueL 2 unitSquareDomain diagBasisFun)).symm ▸ hval_pos
    have h3 : 0 ≤ (1 : ℝ)⁻¹ * ⟪multiContinuumValueL 2 unitSquareDomain p_prev.1,
        multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ :=
      mul_nonneg (inv_nonneg.mpr zero_le_one) hprev_nonneg
    exact h1.symm ▸ add_pos_of_pos_of_nonneg h2 h3
  have hdiag_pos : 0 < picardStepForm isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch unitSquareDomain 1 0 diagBasisFun diagBasisFun := by
    obtain ⟨α, hα, hge⟩ := hcoerc 0
    have hbd_ne : diagBasisFun ≠ 0 := fun h0 ↦ hdiag_ne (Subtype.ext h0)
    exact (mul_pos (mul_pos hα (norm_pos_iff.mpr hbd_ne)) (norm_pos_iff.mpr hbd_ne)).trans_le
      (hge diagBasisFun)
  have hmul_eq : c * picardStepForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain 1 0 diagBasisFun diagBasisFun =
      picardStepRHS unitSquareDomain 1 p_prev.1
        (multiContinuumValueL 2 unitSquareDomain diagBasisFun) diagBasisFun := by
    let B := picardStepForm isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch
      unitSquareDomain 1 0
    have h1 : B p_sol.1 diagBasisFun = c * B diagBasisFun diagBasisFun :=
      (congrArg (fun z ↦ B z diagBasisFun) hc_eq.symm).trans
        ((congrArg (fun f : MultiContinuumSpace 2 unitSquareDomain →L[ℝ] ℝ ↦ f diagBasisFun)
          (B.map_smul c diagBasisFun)).trans rfl)
    exact h1.symm.trans hvar
  have hc_pos : 0 < c := by
    by_contra hc_le
    have hle0 : c * picardStepForm isConductivityFamily_diagConstKappa
          isExchangeFamily_diagConstExch unitSquareDomain 1 0 diagBasisFun diagBasisFun ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc_le) hdiag_pos.le
    exact not_lt_of_ge (hmul_eq ▸ hle0) hrhs_pos
  exact ⟨c, hc_pos, hc_eq⟩

private lemma witness_diag_step
    (hcoerc : ∀ u : MultiContinuumSpace 2 unitSquareDomain,
      IsCoercive (picardStepForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain 1 u))
    (p_prev : singleCellDiagMsSubmodule)
    (hprev_nonneg : 0 ≤ ⟪multiContinuumValueL 2 unitSquareDomain p_prev.1,
      multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ) :
    ∃ p_sol : singleCellDiagMsSubmodule,
      (∀ i : Fin 2, p_sol.1 i ≠ 0) ∧
      {v : singleCellDiagMsSubmodule |
        0 < ⟪multiContinuumValueL 2 unitSquareDomain v.1,
          multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ} ∈ nhds p_sol ∧
      Filter.Tendsto
        (picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
          isExchangeFamily_diagConstExch 1 hcoerc p_prev.1
          (multiContinuumValueL 2 unitSquareDomain diagBasisFun) 0)
        Filter.atTop (nhds p_sol) := by
  let diagElem : singleCellDiagMsSubmodule :=
    ⟨diagBasisFun, diagBasisFun_mem_singleCellDiagMsSubmodule⟩
  have hdiag_ne : diagElem ≠ 0 := fun h ↦
    diagBasisFun_zero_ne_zero (congrArg (fun z : singleCellDiagMsSubmodule ↦ z.1 0) h)
  have hval_pos : 0 < ‖multiContinuumValueL 2 unitSquareDomain diagBasisFun‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (msSpace_val_ne_zero hdiag_ne))
  obtain ⟨c, hc_pos, hc_eq⟩ := witness_diag_step_coeff_pos hcoerc p_prev hprev_nonneg
  let p_sol : singleCellDiagMsSubmodule := subspacePicardMap singleCellDiagMsSubmodule
    isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch 1 hcoerc p_prev.1
    (multiContinuumValueL 2 unitSquareDomain diagBasisFun) 0
  have hp_nz : ∀ i : Fin 2, p_sol.1 i ≠ 0 := fun i ↦ by
    have hi : p_sol.1 i = c • diagBasisFun i :=
      congrArg (fun z : MultiContinuumSpace 2 unitSquareDomain ↦ z i) hc_eq.symm
    rw [hi]
    fin_cases i
    · exact smul_ne_zero hc_pos.ne' diagBasisFun_zero_ne_zero
    · change c • diagBasisFun 1 ≠ 0
      rw [← diagBasisFun_diag]; exact smul_ne_zero hc_pos.ne' diagBasisFun_zero_ne_zero
  have hopen : IsOpen {v : singleCellDiagMsSubmodule |
      0 < ⟪multiContinuumValueL 2 unitSquareDomain v.1,
        multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ} :=
    isOpen_lt continuous_const
      (((multiContinuumValueL 2 unitSquareDomain).continuous.comp continuous_subtype_val).inner
        continuous_const)
  have hp_mem : 0 < ⟪multiContinuumValueL 2 unitSquareDomain p_sol.1,
      multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ := by
    have hsm : multiContinuumValueL 2 unitSquareDomain p_sol.1 =
        c • multiContinuumValueL 2 unitSquareDomain diagBasisFun :=
      (congrArg (multiContinuumValueL 2 unitSquareDomain) hc_eq.symm).trans
        ((multiContinuumValueL 2 unitSquareDomain).map_smul c diagBasisFun)
    have hinn : ⟪multiContinuumValueL 2 unitSquareDomain p_sol.1,
        multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ =
        c * ‖multiContinuumValueL 2 unitSquareDomain diagBasisFun‖ ^ 2 :=
      (congrArg (⟪·, multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ) hsm).trans
        ((real_inner_smul_left _ _ c).trans
          (congrArg (c * ·)
            (real_inner_self_eq_norm_sq (multiContinuumValueL 2 unitSquareDomain diagBasisFun))))
    exact hinn.symm ▸ mul_pos hc_pos hval_pos
  have htend : Filter.Tendsto
      (picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch 1 hcoerc p_prev.1
        (multiContinuumValueL 2 unitSquareDomain diagBasisFun) 0)
      Filter.atTop (nhds p_sol) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ k =>
      exact (constantCoeff_picardIterates_succ p_prev.1
        (multiContinuumValueL 2 unitSquareDomain diagBasisFun) 0 k).symm
  exact ⟨p_sol, hp_nz, hopen.mem_nhds hp_mem, htend⟩

/-- Non-vacuity witness for `exists_cemOnlineTrajectory_of_convergent` on the genuine
finite-dimensional CEM-GMsFEM multiscale space `singleCellDiagMsSubmodule` ($N = 2$,
$\Omega = (0, 1)^2$): for any number of time steps $S > 0$ (with $T = S$, $\tau = 1$) and stopping
tolerance $\delta_0 > 0$, there exist forcing `f` and admissible sets `A` jointly satisfying all
hypotheses of `exists_cemOnlineTrajectory_of_convergent` and yielding a halted online trajectory
`IsCemOnlineTrajectory`. -/
theorem witness_exists_cemOnlineTrajectory_of_convergent {S : ℕ} (hS : 0 < S) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) :
    ∃ (hcoerc : ∀ u : MultiContinuumSpace 2 unitSquareDomain,
        IsCoercive (picardStepForm isConductivityFamily_diagConstKappa
          isExchangeFamily_diagConstExch unitSquareDomain (temporalStepSize (S : ℝ) S) u))
      (f : ℕ → MultiContinuumL2 2 unitSquareDomain) (A : ℕ → Set singleCellDiagMsSubmodule),
      (∃ p₀ ∈ A 0,
        IsInitialCemProjection singleCellDiagMsSubmodule diagConstKappa diagConstExch 0 p₀) ∧
      (∀ s < S, ∀ p_prev ∈ A s, ∃ p_sol : singleCellDiagMsSubmodule,
        (∀ i : Fin 2, p_sol.1 i ≠ 0) ∧ A (s + 1) ∈ nhds p_sol ∧
        Filter.Tendsto
          (picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
            isExchangeFamily_diagConstExch (temporalStepSize (S : ℝ) S) hcoerc p_prev.1
            (f (s + 1)) 0)
          Filter.atTop (nhds p_sol)) ∧
      ∃ iter p_ms,
        IsCemOnlineTrajectory singleCellDiagMsSubmodule diagConstKappa diagConstExch (S : ℝ) S δ₀ 0
          f (fun _ ↦ 0) iter p_ms := by
  have hT : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hτ : temporalStepSize (S : ℝ) S = 1 := by
    rw [temporalStepSize_def, div_self hT.ne']
  have hcoerc : ∀ u : MultiContinuumSpace 2 unitSquareDomain,
      IsCoercive (picardStepForm isConductivityFamily_diagConstKappa
        isExchangeFamily_diagConstExch unitSquareDomain (temporalStepSize (S : ℝ) S) u) :=
    isCoercive_picardStepForm_of_symmetric isConductivityFamily_diagConstKappa
      isExchangeFamily_diagConstExch isSymmetricExchange_diagConstExch unitSquareDomain
      (temporalStepSize_pos hT hS)
  let f : ℕ → MultiContinuumL2 2 unitSquareDomain :=
    fun _ ↦ multiContinuumValueL 2 unitSquareDomain diagBasisFun
  let A : ℕ → Set singleCellDiagMsSubmodule := fun s ↦ match s with
    | 0 => {0}
    | _ + 1 => {v : singleCellDiagMsSubmodule |
        0 < ⟪multiContinuumValueL 2 unitSquareDomain v.1,
          multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ}
  have hinit : ∃ p₀ ∈ A 0,
      IsInitialCemProjection singleCellDiagMsSubmodule diagConstKappa diagConstExch 0 p₀ :=
    ⟨0, Set.mem_singleton (0 : singleCellDiagMsSubmodule),
      (isInitialCemProjection_zero_iff 0).mpr rfl⟩
  have hconv : ∀ s < S, ∀ p_prev ∈ A s, ∃ p_sol : singleCellDiagMsSubmodule,
      (∀ i : Fin 2, p_sol.1 i ≠ 0) ∧ A (s + 1) ∈ nhds p_sol ∧
      Filter.Tendsto
        (picardIterates singleCellDiagMsSubmodule isConductivityFamily_diagConstKappa
          isExchangeFamily_diagConstExch (temporalStepSize (S : ℝ) S) hcoerc p_prev.1
          (f (s + 1)) 0)
        Filter.atTop (nhds p_sol) := fun s _ p_prev hp_prev ↦ by
    have hprev_nonneg : 0 ≤ ⟪multiContinuumValueL 2 unitSquareDomain p_prev.1,
        multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ := by
      cases s with
      | zero =>
        have hp0 : p_prev = 0 := Set.mem_singleton_iff.mp hp_prev
        have hp0' : p_prev.1 = 0 := (congrArg Subtype.val hp0).trans Submodule.coe_zero
        have hm0 : multiContinuumValueL 2 unitSquareDomain p_prev.1 = 0 :=
          (congrArg (multiContinuumValueL 2 unitSquareDomain) hp0').trans
            (multiContinuumValueL 2 unitSquareDomain).map_zero
        rw [hm0, inner_zero_left]
      | succ _ =>
        have hpos : 0 < ⟪multiContinuumValueL 2 unitSquareDomain p_prev.1,
            multiContinuumValueL 2 unitSquareDomain diagBasisFun⟫_ℝ := hp_prev
        exact hpos.le
    revert hcoerc
    rw [hτ]
    intro hcoerc1
    exact witness_diag_step hcoerc1 p_prev hprev_nonneg
  exact ⟨hcoerc, f, A, hinit, hconv,
    exists_cemOnlineTrajectory_of_convergent singleCellDiagMsSubmodule
      isConductivityFamily_diagConstKappa isExchangeFamily_diagConstExch hT hS hδ₀ 0 A hinit
      hcoerc f (fun _ ↦ 0) hconv⟩

end Counterexamples

end Papers.arxiv_2205_11294
