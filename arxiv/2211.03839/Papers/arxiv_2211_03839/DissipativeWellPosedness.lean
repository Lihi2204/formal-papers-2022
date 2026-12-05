module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03839.LocalAgreement
public import Papers.arxiv_2211_03839.SupermartingaleBound

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Section 4.1–4.2: Dissipative SDE/ODE Well-Posedness (Theorem 4.2), Escape Tails, and Eq. (1.5.2)

This module establishes global existence and uniqueness of local strong solutions for perturbed
dissipative stochastic differential equations and unperturbed ordinary differential equations under
dissipativity and local Lipschitz continuity, together with the uniform escape-tail inequality,
uniform $L^2$ moment bound (Equation `(1.5.2)`), and deterministic/bounded-initial-condition ODE
a priori growth bound from Section 4 (`main.tex`, lines 326–506) of Luca Di Persio, Yuri
Kondratiev, and Viktorya Vardanyan, *Diffusion Approximation for Transport Equations with
Dissipative Drifts for Time Dependent Coefficients* (`arXiv:2211.03839v1`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03839.exists_isLocalPerturbedSDESolution_dissipative`:
  existence of a local strong solution to the perturbed SDE under dissipativity and local
  Lipschitz continuity for any $\mathcal{F}_0$-measurable initial condition and
  $\varepsilon^2 \le 2$.
* `Papers.arxiv_2211_03839.theorem_dissipative_sde_existence_uniqueness`:
  **Theorem 4.2 (`\label{Existence, Uniqueness}`, `main.tex`, lines 326–429)**: complete existence
  and pathwise uniqueness statement for the perturbed dissipative SDE.
* `Papers.arxiv_2211_03839.exists_isLocalODESolution_dissipative`,
  `Papers.arxiv_2211_03839.theorem_dissipative_ode_existence_uniqueness`:
  existence and uniqueness for the unperturbed dissipative ODE ($\varepsilon = 0$, no Brownian
  motion required).
* `Papers.arxiv_2211_03839.measureReal_sSup_local_gt_le`,
  `Papers.arxiv_2211_03839.tendsto_measureReal_sSup_local_gt_zero`,
  `Papers.arxiv_2211_03839.measureReal_sSup_local_ode_gt_le`,
  `Papers.arxiv_2211_03839.tendsto_measureReal_sSup_local_ode_gt_zero`:
  uniform escape-tail bound and vanishing as $N \to \infty$ for any local dissipative SDE or ODE
  solution (`main.tex`, lines 499–505).
* `Papers.arxiv_2211_03839.one_add_integral_norm_sq_local_le`:
  uniform $L^2$ moment estimate (Equation `(1.5.2)`, `main.tex`, line 489) for any local
  dissipative SDE solution with square-integrable initial condition.
* `Papers.arxiv_2211_03839.norm_ode_sq_le_of_bounded_init`:
  pathwise a priori bound $1 + \|x(t)\|^2 \le (1 + R^2) e^{2 K_T^2 t}$ for any local dissipative
  ODE solution with bounded initial condition $\|x_0\| \le R$ almost surely.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Private Helpers: Radial Truncation, Empty Driver, and Horizon Time-Cutoffs -/

section Helpers

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma norm_radialTrunc_le_norm {N : ℝ} (hN : 0 ≤ N) (x : EuclideanSpace ℝ n) :
    ‖radialTrunc N x‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ ≤ N
  · rw [radialTrunc_of_norm_le hx]
  · exact (norm_radialTrunc_le hN x).trans (not_le.mp hx).le

private lemma eq_of_norm_radialTrunc_add_one_le {N : ℝ} (hN : 0 ≤ N) {x : EuclideanSpace ℝ n}
    (hx : ‖radialTrunc (N + 1) x‖ ≤ N) :
    ‖x‖ ≤ N ∧ radialTrunc (N + 1) x = x := by
  have hle1 : ‖x‖ ≤ N + 1 := by
    by_contra hgt
    have hlt : N + 1 < ‖x‖ := not_le.mp hgt
    have heq := norm_radialTrunc_eq_of_lt (by linarith : 0 ≤ N + 1) hlt
    linarith
  have htr : radialTrunc (N + 1) x = x := radialTrunc_of_norm_le hle1
  rw [htr] at hx
  exact ⟨hx, htr⟩

private lemma isFilteredIndepPreBrownian_empty (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsFilteredIndepPreBrownian ℱ (Empty.elim : Empty → ℝ≥0 → Ω → ℝ) P := by
  rw [isFilteredIndepPreBrownian_iff]
  refine ⟨inferInstance, fun i ↦ i.elim, fun i ↦ i.elim, fun s t _ ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S _ _
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [measure_univ]
  · have hcomap :
        MeasurableSpace.comap (fun (ω : Ω) (i : Empty) ↦ (i.elim : ℝ≥0 → Ω → ℝ) t ω -
          (i.elim : ℝ≥0 → Ω → ℝ) s ω) inferInstance = ⊥ := by
      refine le_antisymm ?_ bot_le
      rintro A ⟨B, _, rfl⟩
      by_cases hB : (Empty.elim : Empty → ℝ) ∈ B
      · have hpre : (fun (ω : Ω) (i : Empty) ↦ (i.elim : ℝ≥0 → Ω → ℝ) t ω -
            (i.elim : ℝ≥0 → Ω → ℝ) s ω) ⁻¹' B = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          convert hB
        rw [hpre]
        exact @MeasurableSet.univ Ω ⊥
      · have hpre : (fun (ω : Ω) (i : Empty) ↦ (i.elim : ℝ≥0 → Ω → ℝ) t ω -
            (i.elim : ℝ≥0 → Ω → ℝ) s ω) ⁻¹' B = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hmem
          apply hB
          convert hmem
        rw [hpre]
        exact @MeasurableSet.empty Ω ⊥
    rw [hcomap]
    exact indep_bot_left (ℱ s)

private def timeCutDrift (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ≥0) :
    ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun t x ↦ if t ≤ T then b t x else 0

private def timeCutDiffusion (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (T : ℝ≥0) :
    ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun k t x ↦ if t ≤ T then σ k t x else 0

omit [Fintype n] in
private lemma measurable_uncurry_timeCutDrift
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb : Measurable (Function.uncurry b)) (T : ℝ≥0) :
    Measurable (Function.uncurry (timeCutDrift b T)) := by
  have heq : Function.uncurry (timeCutDrift b T) =
      fun p : ℝ≥0 × EuclideanSpace ℝ n ↦ if p.1 ≤ T then b p.1 p.2 else 0 := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hb measurable_const

omit [Fintype n] [Fintype ι] in
private lemma measurable_uncurry_timeCutDiffusion
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} {k : ι}
    (hσ : Measurable (Function.uncurry (σ k))) (T : ℝ≥0) :
    Measurable (Function.uncurry (timeCutDiffusion σ T k)) := by
  have heq : Function.uncurry (timeCutDiffusion σ T k) =
      fun p : ℝ≥0 × EuclideanSpace ℝ n ↦ if p.1 ≤ T then σ k p.1 p.2 else 0 := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hσ measurable_const

private lemma hasDissipativeCoeff_timeCut {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ) (S : ℝ≥0) :
    HasDissipativeCoeff S K_T (timeCutDrift b T) (timeCutDiffusion σ T) := by
  rw [hasDissipativeCoeff_iff] at hdiss ⊢
  refine ⟨hdiss.1, fun t _ x ↦ ?_⟩
  by_cases ht : t ≤ T
  · have hb : timeCutDrift b T t x = b t x := by simp [timeCutDrift, ht]
    have hσ : diffusionNormSq (timeCutDiffusion σ T) t x = diffusionNormSq σ t x := by
      simp [diffusionNormSq_apply, timeCutDiffusion, ht]
    rw [hb, hσ]
    exact hdiss.2 t ht x
  · have hb : timeCutDrift b T t x = 0 := by simp [timeCutDrift, ht]
    have hσ : diffusionNormSq (timeCutDiffusion σ T) t x = 0 := by
      simp [diffusionNormSq_apply, timeCutDiffusion, ht]
    rw [hb, hσ, inner_zero_right, add_zero]
    positivity

private lemma hasLocalLipschitzCoeff_timeCut {T : ℝ≥0} {M L_MT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hloc : HasLocalLipschitzCoeff T M L_MT b σ) (S : ℝ≥0) :
    HasLocalLipschitzCoeff S M L_MT (timeCutDrift b T) (timeCutDiffusion σ T) := by
  rw [hasLocalLipschitzCoeff_iff] at hloc ⊢
  refine ⟨hloc.1, fun t _ x y hx hy ↦ ?_⟩
  by_cases ht : t ≤ T
  · have hb₁ : timeCutDrift b T t x = b t x := by simp [timeCutDrift, ht]
    have hb₂ : timeCutDrift b T t y = b t y := by simp [timeCutDrift, ht]
    have hσ : diffusionDistSq (timeCutDiffusion σ T) (timeCutDiffusion σ T) t x y =
        diffusionDistSq σ σ t x y := by
      simp [diffusionDistSq_apply, timeCutDiffusion, ht]
    rw [hb₁, hb₂, hσ]
    exact hloc.2 t ht x y hx hy
  · have hb₁ : timeCutDrift b T t x = 0 := by simp [timeCutDrift, ht]
    have hb₂ : timeCutDrift b T t y = 0 := by simp [timeCutDrift, ht]
    have hσ : diffusionDistSq (timeCutDiffusion σ T) (timeCutDiffusion σ T) t x y = 0 := by
      simp [diffusionDistSq_apply, timeCutDiffusion, ht]
    rw [hb₁, hb₂, hσ, sub_self, norm_zero, Real.sqrt_zero, add_zero]
    exact mul_nonneg hloc.1 (norm_nonneg _)

private lemma exists_trunc_solution_on_horizon
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T N ε : ℝ} (hN : 0 ≤ N)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀' : Ω → EuclideanSpace ℝ n} (hx₀'_meas : StronglyMeasurable[ℱ 0] x₀')
    (hx₀'_lp : MemLp x₀' 2 P) :
    ∃ X_N : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
        (truncDrift (timeCutDrift b T) N) (truncDiffusion (timeCutDiffusion σ T) N) ε x₀' X_N := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨L_1, hL1⟩ := hloc 1 zero_le_one
  obtain ⟨L_N, hLN⟩ := hloc N hN
  refine exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth
    hW.coord_isFilteredPreBrownianReal hW_cont
    (measurable_uncurry_truncDrift (measurable_uncurry_timeCutDrift hb_meas T) N)
    (fun k ↦ measurable_uncurry_truncDiffusion
      (measurable_uncurry_timeCutDiffusion (hσ_meas k) T) N)
    (fun S ↦ (hasDissipativeCoeff_timeCut hdiss S).trunc_hasLinearGrowthCoeff
      (hasLocalLipschitzCoeff_timeCut hL1 S) (hasLocalLipschitzCoeff_timeCut hLN S) hN)
    (fun S ↦ ⟨L_N, (hasLocalLipschitzCoeff_timeCut hLN S).trunc_hasSumLipschitzCoeff hN⟩)
    ε hx₀'_meas hx₀'_lp

end Helpers

/-! ### 2. Global Existence and Uniqueness for Dissipative SDEs (Theorem 4.2) and ODEs -/

section WellPosedness

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Existence of a local strong solution for the dissipative perturbed SDE**
(`\eqref{perturbed sde}`, Theorem 4.2 existence, `main.tex`, lines 348–408): under dissipativity
(`HasDissipativeCoeff`), local Lipschitz continuity (`HasLocalLipschitzCoeff`) on every compact
horizon $[0, T]$, joint measurability of the coefficients, $\varepsilon^2 \le 2$, and any
$\mathcal{F}_0$-measurable initial condition $x_0$, there exists a continuous strongly predictable
local strong solution. -/
theorem exists_isLocalPerturbedSDESolution_dissipative
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ)
    {ε : ℝ} (hε : ε ^ 2 ≤ 2)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let hWc := hW.coord_isFilteredPreBrownianReal
  let x₀_N (N : ℕ) (ω : Ω) : EuclideanSpace ℝ n := radialTrunc ((N : ℝ) + 1) (x₀ ω)
  have hx₀_N_sm (N : ℕ) : StronglyMeasurable[ℱ 0] (x₀_N N) :=
    (continuous_radialTrunc (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)).stronglyMeasurable
      |>.comp_measurable hx₀_meas.measurable
  have hx₀_N_lp (N : ℕ) : MemLp (x₀_N N) 2 P :=
    MemLp.of_bound ((hx₀_N_sm N).mono (ℱ.le 0)).aestronglyMeasurable ((N : ℝ) + 1)
      (.of_forall fun ω ↦ norm_radialTrunc_le (by positivity) (x₀ ω))
  have hx₀_N_le (N : ℕ) : ∀ᵐ ω ∂P, ‖x₀_N N ω‖ ≤ ‖x₀ ω‖ :=
    .of_forall fun ω ↦ norm_radialTrunc_le_norm (by positivity) (x₀ ω)
  have hex_N (N : ℕ) : ∃ X_N : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsPerturbedSDESolution ℱ W P hWc
        (truncDrift b (N : ℝ)) (truncDiffusion σ (N : ℝ)) ε (x₀_N N) X_N := by
    refine exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth hWc hW_cont
      (measurable_uncurry_truncDrift hb_meas (N : ℝ))
      (fun k ↦ measurable_uncurry_truncDiffusion (hσ_meas k) (N : ℝ))
      (fun T ↦ by
        obtain ⟨K_T, hK⟩ := hdiss T
        obtain ⟨L_1, hL1⟩ := hloc T 1 zero_le_one
        obtain ⟨L_N, hLN⟩ := hloc T (N : ℝ) (Nat.cast_nonneg N)
        exact hK.trunc_hasLinearGrowthCoeff hL1 hLN (Nat.cast_nonneg N))
      (fun T ↦ by
        obtain ⟨L_N, hLN⟩ := hloc T (N : ℝ) (Nat.cast_nonneg N)
        exact ⟨L_N, hLN.trunc_hasSumLipschitzCoeff (Nat.cast_nonneg N)⟩)
      ε (hx₀_N_sm N) (hx₀_N_lp N)
  choose X_N hX_N using hex_N
  -- Pairwise agreement on [0, T] whenever X_N N remains in the closed ball of radius N
  have hagree_NM (T N M : ℕ) (hNM : N ≤ M) :
      ∀ᵐ ω ∂P, ‖X_N N 0 ω‖ ≤ (N : ℝ) →
        ∀ s ≤ ballExitTime (X_N N) (T : ℝ≥0) (N : ℝ) ω, X_N N s ω = X_N M s ω := by
    obtain ⟨L_M, hLM⟩ := hloc (T : ℝ≥0) (M : ℝ) (Nat.cast_nonneg M)
    refine local_agreement_lipschitz_of_init_ball hW_cont (hX_N N) (hX_N M) (Nat.cast_nonneg N)
      (.of_forall fun ω hω ↦ ?_) (fun t _ x hx ↦ ?_)
      (hLM.trunc_hasSumLipschitzCoeff (Nat.cast_nonneg M))
    · obtain ⟨hx_le, htrN⟩ := eq_of_norm_radialTrunc_add_one_le (Nat.cast_nonneg N) hω
      have hxM : ‖x₀ ω‖ ≤ (M : ℝ) + 1 :=
        hx_le.trans (by exact_mod_cast Nat.le_succ_of_le hNM)
      dsimp only [x₀_N]
      rw [htrN, radialTrunc_of_norm_le hxM]
    · have hxM : ‖x‖ ≤ (M : ℝ) := hx.trans (Nat.cast_le.mpr hNM)
      exact ⟨by rw [truncDrift_of_norm_le b t hx, truncDrift_of_norm_le b t hxM],
        fun k ↦ by rw [truncDiffusion_of_norm_le σ k t hx, truncDiffusion_of_norm_le σ k t hxM]⟩
  -- For each horizon T : ℕ, almost surely some N ≥ 1 traps X_N N in the ball of radius N
  have htrap (T : ℕ) :
      ∀ᵐ ω ∂P, ∃ N : ℕ, 1 ≤ N ∧
        sSup ((fun s ↦ ‖X_N N s ω‖) '' Set.Icc 0 (T : ℝ≥0)) ≤ (N : ℝ) := by
    obtain ⟨K_T, hKT⟩ := hdiss (T : ℝ≥0)
    have hlim := tendsto_measureReal_sSup_trunc_gt_zero hW hW_cont hε hKT
      (fun N _ ↦ hloc (T : ℝ≥0) (N : ℝ) (Nat.cast_nonneg N)) hx₀_meas
      (fun N _ ↦ hx₀_N_le N) (fun N _ ↦ hX_N N)
    let E : Set Ω :=
      {ω | ∀ N : ℕ, 1 ≤ N → (N : ℝ) < sSup ((fun s ↦ ‖X_N N s ω‖) '' Set.Icc 0 (T : ℝ≥0))}
    have hE_le : ∀ᶠ N : ℕ in atTop,
        P.real E ≤ P.real {ω | (N : ℝ) < sSup ((fun s ↦ ‖X_N N s ω‖) '' Set.Icc 0 (T : ℝ≥0))} :=
      eventually_atTop.mpr ⟨1, fun N hN ↦ measureReal_mono fun _ hω ↦ hω N hN⟩
    have hE_nonpos : P.real E ≤ 0 := ge_of_tendsto hlim hE_le
    have hE_real0 : P.real E = 0 := le_antisymm hE_nonpos measureReal_nonneg
    have hE_zero : P E = 0 := by
      by_contra hne
      have hpos : 0 < (P E).toReal := ENNReal.toReal_pos hne (measure_ne_top P E)
      have h0 : (P E).toReal = 0 := by simpa only [Measure.real_def] using hE_real0
      linarith
    have hae : ∀ᵐ ω ∂P, ω ∉ E := by
      rw [ae_iff]
      simpa [Set.compl_def] using hE_zero
    filter_upwards [hae] with ω hω
    dsimp only [E, Set.mem_ofPred_eq] at hω
    push Not at hω
    exact hω
  -- Assemble the full-measure stabilization event
  have hstab : ∀ᵐ ω ∂P,
      (∀ N : ℕ, Continuous (fun t ↦ X_N N t ω)) ∧
      (∀ T : ℕ, ∃ N : ℕ, 1 ≤ N ∧
        (∀ s ≤ (T : ℝ≥0), ‖X_N N s ω‖ ≤ (N : ℝ)) ∧
        (∀ M : ℕ, N ≤ M → ∀ s ≤ (T : ℝ≥0), X_N M s ω = X_N N s ω) ∧
        x₀_N N ω = x₀ ω) := by
    have hcont_all : ∀ᵐ ω ∂P, ∀ N : ℕ, Continuous (fun t ↦ X_N N t ω) :=
      ae_all_iff.mpr fun N ↦ (hX_N N).isVectorMultiItoProcess.ae_continuous
    have hzero_all : ∀ᵐ ω ∂P, ∀ N : ℕ, X_N N 0 ω = x₀_N N ω :=
      ae_all_iff.mpr fun N ↦ (hX_N N).isVectorMultiItoProcess.zero_ae_eq hW_cont
    have hagree_all : ∀ᵐ ω ∂P, ∀ T N M : ℕ, N ≤ M →
        ‖X_N N 0 ω‖ ≤ (N : ℝ) →
        ∀ s ≤ ballExitTime (X_N N) (T : ℝ≥0) (N : ℝ) ω, X_N N s ω = X_N M s ω :=
      ae_all_iff.mpr fun T ↦ ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun M ↦
        ae_all_iff.mpr fun hNM ↦ hagree_NM T N M hNM
    filter_upwards [hcont_all, hzero_all, hagree_all, ae_all_iff.mpr htrap]
      with ω hc h0 hagr htr
    refine ⟨hc, fun T ↦ ?_⟩
    obtain ⟨N, hN1, hsup⟩ := htr T
    have hbdd : BddAbove ((fun s ↦ ‖X_N N s ω‖) '' Set.Icc 0 (T : ℝ≥0)) :=
      (isCompact_Icc.image (hc N).norm).bddAbove
    have hnorm : ∀ s ≤ (T : ℝ≥0), ‖X_N N s ω‖ ≤ (N : ℝ) := fun s hs ↦
      (le_csSup hbdd ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans hsup
    have hexit : ballExitTime (X_N N) (T : ℝ≥0) (N : ℝ) ω = (T : ℝ≥0) :=
      ballExitTime_eq_of_forall_norm_le hnorm
    have h0_le : ‖X_N N 0 ω‖ ≤ (N : ℝ) := hnorm 0 zero_le
    have hx0_eq : x₀_N N ω = x₀ ω := by
      rw [h0 N] at h0_le
      exact (eq_of_norm_radialTrunc_add_one_le (Nat.cast_nonneg N) h0_le).2
    refine ⟨N, hN1, hnorm, fun M hNM s hs ↦ ?_, hx0_eq⟩
    exact (hagr T N M hNM h0_le s (hs.trans_eq hexit.symm)).symm
  -- Define the pointwise limit process X
  let X (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ n := limUnder atTop (fun N : ℕ ↦ X_N N t ω)
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun N ↦
      (hX_N N).isVectorMultiItoProcess.isStronglyPredictable
  have hX_stab_eq : ∀ᵐ ω ∂P,
      (∀ N : ℕ, Continuous (fun t ↦ X_N N t ω)) ∧
      (∀ T : ℕ, ∃ N : ℕ, 1 ≤ N ∧
        (∀ s ≤ (T : ℝ≥0), X s ω = X_N N s ω) ∧
        (∀ s ≤ (T : ℝ≥0), ‖X_N N s ω‖ ≤ (N : ℝ)) ∧
        x₀_N N ω = x₀ ω) := by
    filter_upwards [hstab] with ω ⟨hc, hT⟩
    refine ⟨hc, fun T ↦ ?_⟩
    obtain ⟨N, hN1, hnorm, hM, hx0_eq⟩ := hT T
    refine ⟨N, hN1, fun s hs ↦ ?_, hnorm, hx0_eq⟩
    have htend : Tendsto (fun M : ℕ ↦ X_N M s ω) atTop (𝓝 (X_N N s ω)) :=
      tendsto_atTop_of_eventually_const (i₀ := N) fun M hNM ↦ hM M hNM s hs
    exact htend.limUnder_eq
  -- Continuity of X
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hX_stab_eq] with ω ⟨hc, hT⟩
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨T, hT_gt⟩ := exists_nat_gt t
    obtain ⟨N, _, hX_eq, _, _⟩ := hT T
    refine ((hc N).continuousAt).congr ?_
    exact Filter.mem_of_superset (Iic_mem_nhds hT_gt) fun s hs ↦ (hX_eq s hs).symm
  -- Pathwise drift integrability
  have hb_int (i : n) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ (b s (X s ω)).ofLp i) (Set.Ioc 0 T) nnvolume := by
    have hN_int : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ S : ℝ≥0,
        IntegrableOn (fun s ↦ (truncDrift b (N : ℝ) s (X_N N s ω)).ofLp i)
          (Set.Ioc 0 S) nnvolume :=
      ae_all_iff.mpr fun N ↦
        ((hX_N N).coord i).brownianIntegrable_drift.locallyBrownianIntegrable.ae_integrableOn
    filter_upwards [hX_stab_eq, hN_int] with ω ⟨_, hT⟩ hNi T
    obtain ⟨M, hTM⟩ := exists_nat_ge T
    obtain ⟨N, _, hX_eq, hnorm, _⟩ := hT M
    refine (hNi N T).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have hsM : s ≤ (M : ℝ≥0) := hs.2.trans hTM
    dsimp only
    rw [hX_eq s hsM, truncDrift_of_norm_le b s (hnorm s hsM)]
  -- Local Brownian integrability of the diffusion columns
  have hσ_loc (k : ι) (i : n) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ ε * (σ k s (X s ω)).ofLp i) := by
    rw [TauCeti.locallyBrownianIntegrable_iff_nat]
    have hpred : IsStronglyPredictable ℱ (fun s ω ↦ ε * (σ k s (X s ω)).ofLp i) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hpair : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1, X p.1 p.2)) :=
        ℱ.measurable_fst_predictable.prodMk hX_pred.measurable
      have hcoord : Measurable (fun v : EuclideanSpace ℝ n ↦ ε * v.ofLp i) :=
        measurable_const.mul (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).measurable
      exact (hcoord.comp ((hσ_meas k).comp hpair)).stronglyMeasurable
    refine ⟨hpred, fun T ↦ ?_⟩
    have hN_lp : ∀ᵐ ω ∂P, ∀ N : ℕ,
        MemLp (fun s ↦ (ε • truncDiffusion σ (N : ℝ) k s (X_N N s ω)).ofLp i) 2
          ((volume.restrict (Set.Ioc 0 ((T : ℝ≥0) : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) :=
      ae_all_iff.mpr fun N ↦
        (((hX_N N).coord i).brownianIntegrable_diff k).locallyBrownianIntegrable.ae_memLp.mono
          fun _ hω ↦ hω (T : ℝ≥0)
    filter_upwards [hX_stab_eq, hN_lp] with ω ⟨_, hT⟩ hNlp
    obtain ⟨N, _, hX_eq, hnorm, _⟩ := hT T
    have hae_s : (fun s ↦ (ε • truncDiffusion σ (N : ℝ) k s (X_N N s ω)).ofLp i) =ᵐ[
        ((volume.restrict (Set.Ioc 0 ((T : ℝ≥0) : ℝ))).comap ((↑) : ℝ≥0 → ℝ))]
        fun s ↦ ε * (σ k s (X s ω)).ofLp i := by
      rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [PiLp.smul_apply, smul_eq_mul]
      rw [hX_eq s hs.2, truncDiffusion_of_norm_le σ k s (hnorm s hs.2)]
    exact (hNlp N).ae_eq hae_s
  -- Assemble IsLocalPerturbedSDESolution and verify the integral equation
  refine ⟨X, isLocalPerturbedSDESolution_iff.mpr
    ⟨hx₀_meas, hX_pred, hX_cont, hb_int, hσ_loc, fun i t ↦ ?_⟩⟩
  obtain ⟨T, htT⟩ := exists_nat_ge t
  have hloc_eq : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ k : ι,
      (∀ s ∈ Set.Ioc 0 t,
        ε * (σ k s (X s ω)).ofLp i =
          (ε • truncDiffusion σ (N : ℝ) k s (X_N N s ω)).ofLp i) →
      (hWc k).localItoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω =
        (hWc k).itoIntegral
          (fun s ω' ↦ (ε • truncDiffusion σ (N : ℝ) k s (X_N N s ω')).ofLp i) t ω :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦
      (hWc k).localItoIntegral_eq_itoIntegral_on_event_ae (hW_cont k) (hσ_loc k i)
        ((hX_N N).coord i |>.brownianIntegrable_diff k) t
  have hX_N_eq : ∀ᵐ ω ∂P, ∀ N : ℕ, (X_N N t ω).ofLp i =
      (x₀_N N ω).ofLp i +
        (∫ s in Set.Ioc 0 t, (truncDrift b (N : ℝ) s (X_N N s ω)).ofLp i ∂nnvolume) +
        ∑ k : ι, (hWc k).itoIntegral
          (fun s ω' ↦ ε * (truncDiffusion σ (N : ℝ) k s (X_N N s ω')).ofLp i) t ω :=
    ae_all_iff.mpr fun N ↦ (hX_N N).ae_eq_coord t i
  filter_upwards [hX_stab_eq, hloc_eq, hX_N_eq] with ω ⟨_, hT⟩ hlocω hXNω
  obtain ⟨N, _, hX_eq, hnorm, hx0_eq⟩ := hT T
  have hXt : (X t ω).ofLp i = (X_N N t ω).ofLp i := by rw [hX_eq t htT]
  have hdrift : ∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume =
      ∫ s in Set.Ioc 0 t, (truncDrift b (N : ℝ) s (X_N N s ω)).ofLp i ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s ≤ (T : ℝ≥0) := hs.2.trans htT
    rw [hX_eq s hsT, truncDrift_of_norm_le b s (hnorm s hsT)]
  have hdiff : ∑ k : ι, (hWc k).localItoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω =
      ∑ k : ι, (hWc k).itoIntegral
        (fun s ω' ↦ ε * (truncDiffusion σ (N : ℝ) k s (X_N N s ω')).ofLp i) t ω := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmatch : ∀ s ∈ Set.Ioc 0 t,
        ε * (σ k s (X s ω)).ofLp i =
          (ε • truncDiffusion σ (N : ℝ) k s (X_N N s ω)).ofLp i := fun s hs ↦ by
      have hsT : s ≤ (T : ℝ≥0) := hs.2.trans htT
      dsimp only [PiLp.smul_apply, smul_eq_mul]
      rw [hX_eq s hsT, truncDiffusion_of_norm_le σ k s (hnorm s hsT)]
    simpa only [PiLp.smul_apply, smul_eq_mul] using hlocω N k hmatch
  rw [hXt, hXNω N, hx0_eq, hdrift, hdiff]

/-- **Theorem 4.2 (`\label{Existence, Uniqueness}`, `main.tex`, lines 326–429)**:
under dissipativity (`HasDissipativeCoeff`) and local Lipschitz continuity
(`HasLocalLipschitzCoeff`) on every compact horizon $[0, T]$, with $\varepsilon^2 \le 2$ and an
$\mathcal{F}_0$-measurable initial condition $x_0$, the perturbed SDE `\eqref{perturbed sde}` admits
a local strong solution, and any two local strong solutions $X_1^\varepsilon, X_2^\varepsilon$
satisfy $P\{\sup_{0 \le t \le T} |X_1^\varepsilon(t) - X_2^\varepsilon(t)| = 0\} = 1$ for every
$T \ge 0$. -/
theorem theorem_dissipative_sde_existence_uniqueness
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ)
    {ε : ℝ} (hε : ε ^ 2 ≤ 2)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) :
    (∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X) ∧
      ∀ X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n,
        IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X₁ →
        IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X₂ →
        ∀ T : ℝ≥0,
          P.real {ω | sSup ((fun t ↦ ‖X₁ t ω - X₂ t ω‖) '' Set.Icc 0 T) = 0} = 1 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact ⟨exists_isLocalPerturbedSDESolution_dissipative hW hW_cont hb_meas hσ_meas hdiss hloc hε
    hx₀_meas, fun _ _ hX₁ hX₂ T ↦ dissipative_sde_uniqueness hW_cont hX₁ hX₂ (hloc T)⟩

/-- **Existence of a local strong solution for the dissipative unperturbed ODE** ($\varepsilon = 0$,
requiring no driving Brownian motion): under one-sided dissipativity and local Lipschitz continuity
of $b$ on every compact horizon $[0, T]$, there exists a local strong ODE solution for every
$\mathcal{F}_0$-measurable initial condition $x_0$. -/
theorem exists_isLocalODESolution_dissipative
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, 0 ≤ K_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
      ⟪x, b t x⟫_ℝ ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2))
    (hloc : ∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, 0 ≤ L_NT ∧
      ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N → ‖y‖ ≤ N →
        ‖b t x - b t y‖ ≤ L_NT * ‖x - y‖)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) :
    ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ n, IsLocalODESolution ℱ P b x₀ x := by
  let W0 : Empty → ℝ≥0 → Ω → ℝ := Empty.elim
  let σ0 : Empty → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := Empty.elim
  have hW0 : IsFilteredIndepPreBrownian ℱ W0 P := isFilteredIndepPreBrownian_empty ℱ P
  have hdiss0 : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasDissipativeCoeff T K_T b σ0 := fun T ↦ by
    obtain ⟨K_T, hK0, hK⟩ := hdiss T
    refine ⟨K_T, hasDissipativeCoeff_iff.mpr ⟨hK0, fun t ht x ↦ ?_⟩⟩
    simpa [diffusionNormSq_apply] using hK t ht x
  have hloc0 : ∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ0 :=
    fun T N hN ↦ by
      obtain ⟨L_NT, hL0, hL⟩ := hloc T N hN
      refine ⟨L_NT, hasLocalLipschitzCoeff_iff.mpr ⟨hL0, fun t ht x y hx hy ↦ ?_⟩⟩
      simpa [diffusionDistSq_apply] using hL t ht x y hx hy
  obtain ⟨x, hx⟩ := exists_isLocalPerturbedSDESolution_dissipative hW0 (fun k ↦ k.elim) hb_meas
    (fun k ↦ k.elim) hdiss0 hloc0 (ε := 0) (by norm_num) hx₀_meas
  rw [isLocalPerturbedSDESolution_iff] at hx
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := hx
  refine ⟨x, isLocalODESolution_iff.mpr ⟨h1, h2, h3, h4, fun i t ↦ ?_⟩⟩
  filter_upwards [h6 i t] with ω hω
  simpa using hω

/-- **Existence and uniqueness for the dissipative unperturbed ODE** ($\varepsilon = 0$
specialization of Theorem 4.2, requiring no driving Brownian motion). -/
theorem theorem_dissipative_ode_existence_uniqueness
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hdiss : ∀ T : ℝ≥0, ∃ K_T : ℝ, 0 ≤ K_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
      ⟪x, b t x⟫_ℝ ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2))
    (hloc : ∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, 0 ≤ L_NT ∧
      ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N → ‖y‖ ≤ N →
        ‖b t x - b t y‖ ≤ L_NT * ‖x - y‖)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) :
    (∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ n, IsLocalODESolution ℱ P b x₀ x) ∧
      ∀ x₁ x₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n,
        IsLocalODESolution ℱ P b x₀ x₁ → IsLocalODESolution ℱ P b x₀ x₂ →
        ∀ T : ℝ≥0,
          P.real {ω | sSup ((fun t ↦ ‖x₁ t ω - x₂ t ω‖) '' Set.Icc 0 T) = 0} = 1 :=
  ⟨exists_isLocalODESolution_dissipative hb_meas hdiss hloc hx₀_meas,
    fun _ _ hx₁ hx₂ T ↦ dissipative_ode_uniqueness hx₁ hx₂ (hloc T)⟩

end WellPosedness

/-! ### 3. Uniform Escape-Tail Bounds for Any Local Dissipative Solution -/

section LocalEscapeTail

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Uniform escape-tail bound for any local dissipative SDE solution**:
for any local strong solution `X` of the perturbed dissipative SDE with $\varepsilon^2 \le 2$,
$N \ge 1$, and $\delta > 0$,
$$\mathbb{P}\!\left(\sup_{0 \le s \le T} \|X(s)\| > N\right)
  \le \frac{e^{(2 + \varepsilon^2) K_T^2 T}}{\delta (1 + N^2)}
      + \mathbb{P}(\psi(x_0) \le \delta),$$
without requiring $x_0 \in L^2$. -/
theorem measureReal_sSup_local_gt_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T N ε δ : ℝ} (hN : 1 ≤ N) (hε : ε ^ 2 ≤ 2) (hδ : 0 < δ)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X) :
    P.real {ω | N < sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)} ≤
      Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ)) / (δ * (1 + N ^ 2)) +
        P.real {ω | psiWeight (x₀ ω) ≤ δ} := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hN0 : 0 ≤ N := by linarith
  have hx₀_meas : StronglyMeasurable[ℱ 0] x₀ := (isLocalPerturbedSDESolution_iff.mp hX).1
  let x₀_N (ω : Ω) : EuclideanSpace ℝ n := radialTrunc (N + 1) (x₀ ω)
  have hx₀_N_sm : StronglyMeasurable[ℱ 0] x₀_N :=
    (continuous_radialTrunc (by linarith : 0 ≤ N + 1)).stronglyMeasurable.comp_measurable
      hx₀_meas.measurable
  have hx₀_N_lp : MemLp x₀_N 2 P :=
    MemLp.of_bound (hx₀_N_sm.mono (ℱ.le 0)).aestronglyMeasurable (N + 1)
      (.of_forall fun ω ↦ norm_radialTrunc_le (by linarith) (x₀ ω))
  obtain ⟨X_N, hX_N⟩ := exists_trunc_solution_on_horizon hW hW_cont hN0 hb_meas hσ_meas hdiss hloc
    hx₀_N_sm hx₀_N_lp (ε := ε)
  obtain ⟨L_NT, hlipN⟩ := hloc N hN0
  have htrunc_bound := measureReal_sSup_trunc_gt_le hW hW_cont hN hε hδ
    (hasDissipativeCoeff_timeCut hdiss T) (hasLocalLipschitzCoeff_timeCut hlipN T)
    hx₀_meas (.of_forall fun ω ↦ norm_radialTrunc_le_norm (by linarith) (x₀ ω)) hX_N
  have hagree := local_agreement_of_ball_agree hW_cont
    (hX_N.isLocalPerturbedSDESolution hW_cont) hX hN0
    (.of_forall fun ω hω ↦ (eq_of_norm_radialTrunc_add_one_le hN0 hω).2)
    (fun t ht x hx ↦ ⟨by rw [truncDrift_of_norm_le _ t hx]; simp [timeCutDrift, ht],
      fun k ↦ by rw [truncDiffusion_of_norm_le _ k t hx]; simp [timeCutDiffusion, ht]⟩)
    hloc
  have hsub_ae : ({ω | N < sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)} : Set Ω) ≤ᵐ[P]
      {ω | N < sSup ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T)} := by
    filter_upwards [(hX_N.isVectorMultiItoProcess).ae_continuous, hagree] with ω hcN hagr hlt
    by_contra hnot
    have hsupN : sSup ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T) ≤ N := not_lt.mp hnot
    have hbddN : BddAbove ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hcN.norm).bddAbove
    have hnormN : ∀ s ≤ T, ‖X_N s ω‖ ≤ N := fun s hs ↦
      (le_csSup hbddN ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans hsupN
    have hexit : ballExitTime X_N T N ω = T := ballExitTime_eq_of_forall_norm_le hnormN
    have hnormX : ∀ s ≤ T, ‖X s ω‖ ≤ N := fun s hs ↦ by
      rw [← hagr (hnormN 0 zero_le) s (hs.trans_eq hexit.symm)]
      exact hnormN s hs
    have hne : ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T).Nonempty :=
      ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hsupX : sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T) ≤ N :=
      csSup_le hne fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hnormX s hs.2
    linarith
  have hmono : P.real {ω | N < sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)} ≤
      P.real {ω | N < sSup ((fun s ↦ ‖X_N s ω‖) '' Set.Icc 0 T)} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  exact hmono.trans htrunc_bound

/-- **Asymptotic vanishing of the escape probability for any local dissipative SDE solution**
(`main.tex`, line 501):
$$\lim_{N \to \infty} \mathbb{P}\!\left(\sup_{0 \le s \le T} \|X^\varepsilon(s)\| > N\right)
  = 0.$$ -/
theorem tendsto_measureReal_sSup_local_gt_zero
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T ε : ℝ} (hε : ε ^ 2 ≤ 2)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X) :
    Tendsto
      (fun N : ℕ ↦ P.real {ω | (N : ℝ) < sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hx₀_meas : StronglyMeasurable[ℱ 0] x₀ := (isLocalPerturbedSDESolution_iff.mp hX).1
  rw [Metric.tendsto_atTop]
  intro η hη
  let A (k : ℕ) : Set Ω := {ω | psiWeight (x₀ ω) ≤ 1 / ((k : ℝ) + 1)}
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    measurableSet_le (measurable_psiWeight.comp (hx₀_meas.mono (ℱ.le 0)).measurable)
      measurable_const
  have hA_anti : Antitone A := by
    intro k₁ k₂ hk ω hω
    simp only [A, Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hk 1))
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]
    exact exists_nat_one_div_lt (psiWeight_pos (x₀ ω))
  have hA_lim : Tendsto (fun k : ℕ ↦ P.real (A k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P)
      (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti ⟨0, measure_ne_top P _⟩
    rw [hA_inter, measure_empty] at h1
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hA_lim (η / 2) (half_pos hη)
  have hAk_lt : P.real (A k) < η / 2 := by
    have h := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let C : ℝ := Real.exp ((2 + ε ^ 2) * K_T ^ 2 * (T : ℝ))
  have hdenom : Tendsto (fun N : ℕ ↦ δ * (1 + (N : ℝ) ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop hδ
      (tendsto_atTop_add_const_left atTop 1
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_const_nhds (x := C).div_atTop hdenom)
    (η / 2) (half_pos hη)
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right N₁ 1).trans hN
  have hbound := measureReal_sSup_local_gt_le hW hW_cont hN1 hε hδ hb_meas hσ_meas hdiss hloc hX
  have hfrac_lt : C / (δ * (1 + (N : ℝ) ^ 2)) < η / 2 := by
    have h := hN₁ N ((le_max_left N₁ 1).trans hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change P.real {ω | (N : ℝ) < sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc 0 T)} < η
  have hδ_lt : P.real {ω | psiWeight (x₀ ω) ≤ δ} < η / 2 := hAk_lt
  dsimp only [C] at hfrac_lt
  linarith

/-- **Uniform escape-tail bound for any local dissipative ODE solution** ($\varepsilon = 0$
specialization of `measureReal_sSup_local_gt_le`, requiring no Brownian motion). -/
theorem measureReal_sSup_local_ode_gt_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {K_T N δ : ℝ} (hK : 0 ≤ K_T) (hN : 1 ≤ N) (hδ : 0 < δ)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hdiss : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ⟪x, b t x⟫_ℝ ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2))
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, 0 ≤ L_MT ∧
      ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ M → ‖y‖ ≤ M →
        ‖b t x - b t y‖ ≤ L_MT * ‖x - y‖)
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsLocalODESolution ℱ P b x₀ x) :
    P.real {ω | N < sSup ((fun s ↦ ‖x s ω‖) '' Set.Icc 0 T)} ≤
      Real.exp (2 * K_T ^ 2 * (T : ℝ)) / (δ * (1 + N ^ 2)) +
        P.real {ω | psiWeight (x₀ ω) ≤ δ} := by
  let W0 : Empty → ℝ≥0 → Ω → ℝ := Empty.elim
  let σ0 : Empty → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := Empty.elim
  have hW0 : IsFilteredIndepPreBrownian ℱ W0 P := isFilteredIndepPreBrownian_empty ℱ P
  have hdiss0 : HasDissipativeCoeff T K_T b σ0 :=
    hasDissipativeCoeff_iff.mpr
      ⟨hK, fun t ht z ↦ by simpa [diffusionNormSq_apply] using hdiss t ht z⟩
  have hloc0 : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ0 := fun M hM ↦ by
    obtain ⟨L, hL0, hL⟩ := hloc M hM
    exact ⟨L, hasLocalLipschitzCoeff_iff.mpr
      ⟨hL0, fun t ht y z hy hz ↦ by simpa [diffusionDistSq_apply] using hL t ht y z hy hz⟩⟩
  have h := measureReal_sSup_local_gt_le hW0 (fun k ↦ k.elim) hN (ε := 0) (by norm_num) hδ
    hb_meas (fun k ↦ k.elim) hdiss0 hloc0 (hx.isLocalPerturbedSDESolution_zero (fun k ↦ k.elim) σ0)
  simpa using h

/-- **Asymptotic vanishing of the escape probability for any local dissipative ODE solution**
(`main.tex`, line 505):
$$\lim_{N \to \infty} \mathbb{P}\!\left(\sup_{0 \le s \le T} \|x(s)\| > N\right) = 0.$$ -/
theorem tendsto_measureReal_sSup_local_ode_gt_zero
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {K_T : ℝ} (hK : 0 ≤ K_T)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hdiss : ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n, ⟪x, b t x⟫_ℝ ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2))
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, 0 ≤ L_MT ∧
      ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ M → ‖y‖ ≤ M →
        ‖b t x - b t y‖ ≤ L_MT * ‖x - y‖)
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsLocalODESolution ℱ P b x₀ x) :
    Tendsto
      (fun N : ℕ ↦ P.real {ω | (N : ℝ) < sSup ((fun s ↦ ‖x s ω‖) '' Set.Icc 0 T)})
      atTop (𝓝 0) := by
  let W0 : Empty → ℝ≥0 → Ω → ℝ := Empty.elim
  let σ0 : Empty → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := Empty.elim
  have hW0 : IsFilteredIndepPreBrownian ℱ W0 P := isFilteredIndepPreBrownian_empty ℱ P
  have hdiss0 : HasDissipativeCoeff T K_T b σ0 :=
    hasDissipativeCoeff_iff.mpr
      ⟨hK, fun t ht z ↦ by simpa [diffusionNormSq_apply] using hdiss t ht z⟩
  have hloc0 : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ0 := fun M hM ↦ by
    obtain ⟨L, hL0, hL⟩ := hloc M hM
    exact ⟨L, hasLocalLipschitzCoeff_iff.mpr
      ⟨hL0, fun t ht y z hy hz ↦ by simpa [diffusionDistSq_apply] using hL t ht y z hy hz⟩⟩
  exact tendsto_measureReal_sSup_local_gt_zero hW0 (fun k ↦ k.elim) (ε := 0) (by norm_num)
    hb_meas (fun k ↦ k.elim) hdiss0 hloc0 (hx.isLocalPerturbedSDESolution_zero (fun k ↦ k.elim) σ0)

end LocalEscapeTail

/-! ### 4. Uniform $L^2$ Moment Bound (Equation `(1.5.2)`) for Any Local Dissipative Solution -/

section UniformL2Local

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- **Uniform $L^2$ moment estimate (Equation `(1.5.2)`, `main.tex`, line 489)** for any local
strong solution `X` of the perturbed dissipative SDE with square-integrable initial condition
`x₀` and $\varepsilon^2 \le 2$: for every $t \le T$, $\|X(t)\|^2$ is integrable and
$$1 + \mathbb{E}\|X(t)\|^2 \le
  \bigl(1 + \mathbb{E}\|x_0\|^2\bigr) e^{(2 K_T^2 + \varepsilon^2 K_T^2) t}.$$ -/
theorem one_add_integral_norm_sq_local_le
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {T : ℝ≥0} {K_T ε : ℝ} (hε : ε ^ 2 ≤ 2)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hdiss : HasDissipativeCoeff T K_T b σ)
    (hloc : ∀ M : ℝ, 0 ≤ M → ∃ L_MT : ℝ, HasLocalLipschitzCoeff T M L_MT b σ)
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_lp : MemLp x₀ 2 P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsLocalPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal b σ ε x₀ X)
    {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ ‖X t ω‖ ^ 2) P ∧
      1 + ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
        (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2) * (t : ℝ)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hx₀_meas : StronglyMeasurable[ℱ 0] x₀ := (isLocalPerturbedSDESolution_iff.mp hX).1
  have hX_pred : IsStronglyPredictable ℱ X := (isLocalPerturbedSDESolution_iff.mp hX).2.1
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω) :=
    (isLocalPerturbedSDESolution_iff.mp hX).2.2.1
  have hW_orth := isCrossOrthogonalBrownian_of_indep hW hW_cont
  have hex_N (N : ℕ) : ∃ X_N : ℝ≥0 → Ω → EuclideanSpace ℝ n,
      IsPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
        (truncDrift (timeCutDrift b T) (N : ℝ))
        (truncDiffusion (timeCutDiffusion σ T) (N : ℝ)) ε x₀ X_N :=
    exists_trunc_solution_on_horizon hW hW_cont (Nat.cast_nonneg N) hb_meas hσ_meas hdiss hloc
      hx₀_meas hx₀_lp (ε := ε)
  choose X_N hX_N using hex_N
  -- On every compact horizon [0, T], X_N N t ω eventually equals X t ω almost surely
  have hagree_N (N : ℕ) : ∀ᵐ ω ∂P, ‖X 0 ω‖ ≤ (N : ℝ) →
      ∀ s ≤ ballExitTime X T (N : ℝ) ω, X s ω = X_N N s ω := by
    obtain ⟨L_N, hLN⟩ := hloc (N : ℝ) (Nat.cast_nonneg N)
    refine local_agreement_of_ball_agree hW_cont hX
      ((hX_N N).isLocalPerturbedSDESolution hW_cont) (Nat.cast_nonneg N)
      (.of_forall fun _ _ ↦ rfl)
      (fun s hs x hx ↦ ⟨by rw [truncDrift_of_norm_le _ s hx]; simp [timeCutDrift, hs],
        fun k ↦ by rw [truncDiffusion_of_norm_le _ k s hx]; simp [timeCutDiffusion, hs]⟩)
      (fun M _ ↦ ⟨L_N, ((hasLocalLipschitzCoeff_timeCut hLN T).trunc_hasSumLipschitzCoeff
        (Nat.cast_nonneg N)).hasLocalLipschitzCoeff M⟩)
  have hev_eq : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, X_N N t ω = X t ω := by
    filter_upwards [hX_cont, ae_all_iff.mpr hagree_N] with ω hcX hagr
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hcX.continuousOn
    obtain ⟨M, hM⟩ := exists_nat_ge C
    refine eventually_atTop.mpr ⟨M, fun N hMN ↦ ?_⟩
    have hnorm : ∀ s ≤ T, ‖X s ω‖ ≤ (N : ℝ) := fun s hs ↦
      ((hC s ⟨zero_le, hs⟩).trans hM).trans (Nat.cast_le.mpr hMN)
    have hexit : ballExitTime X T (N : ℝ) ω = T := ballExitTime_eq_of_forall_norm_le hnorm
    exact (hagr N (hnorm 0 zero_le) t (ht.trans_eq hexit.symm)).symm
  -- Apply Fatou's lemma to ENNReal.ofReal (‖X_N N t ω‖ ^ 2)
  let B : ℝ :=
    (1 + ∫ ω, ‖x₀ ω‖ ^ 2 ∂P) * Real.exp ((2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2) * (t : ℝ)) - 1
  have hB_nn : 0 ≤ B := by
    have hx0_nn : 0 ≤ ∫ ω, ‖x₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp_ge : 1 ≤ Real.exp ((2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2) * (t : ℝ)) :=
      Real.one_le_exp (by positivity)
    dsimp only [B]
    nlinarith
  let f (N : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (‖X_N N t ω‖ ^ 2)
  let g (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (‖X t ω‖ ^ 2)
  have hf_meas (N : ℕ) : AEMeasurable (f N) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((hX_N N).isVectorMultiItoProcess.memLp t).aestronglyMeasurable.norm.pow 2).aemeasurable)
  have hf_lint_le (N : ℕ) (hN : 1 ≤ N) : ∫⁻ ω, f N ω ∂P ≤ ENNReal.ofReal B := by
    have hlp := (hX_N N).isVectorMultiItoProcess.memLp t
    have hint : Integrable (fun ω ↦ ‖X_N N t ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := one_add_integral_norm_sq_trunc_le hW_cont hW_orth
      (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ)) hε
      (hasDissipativeCoeff_timeCut hdiss T) (hX_N N) ht
    dsimp only [B]
    linarith
  have hfatou : ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal B := by
    have hcongr : ∫⁻ ω, g ω ∂P = ∫⁻ ω, liminf (fun N ↦ f N ω) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hev_eq] with ω hω
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω
      have htend : Tendsto (fun N ↦ f N ω) atTop (𝓝 (g ω)) :=
        tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ by simp [f, g, hN₀ N hN]
      exact htend.liminf_eq.symm
    rw [hcongr]
    refine (lintegral_liminf_le' hf_meas).trans ?_
    exact liminf_le_of_frequently_le' (eventually_atTop.mpr ⟨1, hf_lint_le⟩).frequently
  have hX_asm : AEStronglyMeasurable (fun ω ↦ ‖X t ω‖ ^ 2) P :=
    (((hX_pred.stronglyAdapted t).mono (ℱ.le t)).norm.pow 2).aestronglyMeasurable
  have hX_int : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) P :=
    ⟨hX_asm, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)⟩
  have hX_le : ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hX_int (.of_forall fun _ ↦ sq_nonneg _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hfatou
  refine ⟨hX_int, ?_⟩
  dsimp only [B] at hX_le
  linarith

end UniformL2Local

/-! ### 5. Deterministic / Bounded-Initial-Condition ODE A Priori Bound -/

section BoundedInitODE

variable {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω}

private lemma nnvolume_singleton (a : ℝ≥0) : nnvolume ({a} : Set ℝ≥0) = 0 := by
  rw [nnvolume_def, Measure.comap_apply NNReal.toReal Subtype.val_injective
    (fun s hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs) _
    (measurableSet_singleton a), Set.image_singleton, Real.volume_singleton]

private lemma prod_diag_zero (μ : Measure ℝ≥0) [SFinite μ] (hμ : ∀ a : ℝ≥0, μ {a} = 0) :
    (μ.prod μ) {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  rw [Measure.prod_apply hmeas]
  have hsec (s : ℝ≥0) : μ (Prod.mk s ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2}) = 0 := by
    have heq : Prod.mk s ⁻¹' {p : ℝ≥0 × ℝ≥0 | p.1 = p.2} = {s} := by
      ext u; simp [eq_comm]
    rw [heq, hμ s]
  simp only [hsec, lintegral_zero]

/-- Elementary Fubini identity for absolutely continuous 1D primitives on `(0, t]`:
$$(y_0 + \int_0^t g(s)\,ds)^2 - y_0^2
  = 2 \int_0^t \Bigl(y_0 + \int_0^s g(u)\,du\Bigr) g(s)\,ds.$$ -/
private lemma sq_sub_sq_eq_two_mul_integral_Ioc {g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : IntegrableOn g (Set.Ioc 0 t) nnvolume) (y₀ : ℝ) :
    (y₀ + ∫ s in Set.Ioc 0 t, g s ∂nnvolume) ^ 2 - y₀ ^ 2 =
      2 * ∫ s in Set.Ioc 0 t, (y₀ + ∫ u in Set.Ioc 0 s, g u ∂nnvolume) * g s ∂nnvolume := by
  let μ : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 t)
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp only [μ]; rw [← timeMeasure_eq_nnvolume_restrict]; infer_instance
  have hμ_sing (a : ℝ≥0) : μ {a} = 0 := by
    dsimp only [μ]
    rw [Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left (nnvolume_singleton a)
  have hg_prod : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 * g p.2) (μ.prod μ) := hg.mul_prod hg
  let L : Set (ℝ≥0 × ℝ≥0) := {p | p.2 ≤ p.1}
  let L' : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  let U : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
  let D : Set (ℝ≥0 × ℝ≥0) := {p | p.1 = p.2}
  have hL_meas : MeasurableSet L := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hL'_meas : MeasurableSet L' := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hD_zero : (μ.prod μ) D = 0 := prod_diag_zero μ hμ_sing
  have hLU_union : L ∪ U = Set.univ := by
    ext ⟨s, u⟩; simp [L, U, le_or_gt]
  have hLU_disj : Disjoint L U := Set.disjoint_left.mpr fun ⟨s, u⟩ h1 h2 ↦ not_lt_of_ge h1 h2
  have hLL'_ae : (L : Set (ℝ≥0 × ℝ≥0)) =ᵐ[μ.prod μ] L' := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun p hp ↦ ?_) hD_zero,
      measure_mono_null (fun p hp ↦ ?_) measure_empty⟩
    · simp only [Set.mem_sdiff, L, L', Set.mem_ofPred_eq, not_lt] at hp
      exact le_antisymm hp.2 hp.1
    · simp only [Set.mem_sdiff, L', L, Set.mem_ofPred_eq] at hp
      exact absurd hp.1.le hp.2
  have hU_eq_L : ∫ p in U, g p.1 * g p.2 ∂(μ.prod μ) = ∫ p in L, g p.1 * g p.2 ∂(μ.prod μ) := by
    have hswap : ∫ p in U, g p.1 * g p.2 ∂(μ.prod μ) =
        ∫ p in L', g p.2 * g p.1 ∂(μ.prod μ) := by
      have hg_swap : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ g p.2 * g p.1) (μ.prod μ) :=
        hg_prod.congr (.of_forall fun p ↦ mul_comm (g p.1) (g p.2))
      rw [← integral_indicator hU_meas, ← integral_indicator hL'_meas,
        integral_prod_symm _ (hg_prod.indicator hU_meas),
        integral_prod _ (hg_swap.indicator hL'_meas)]
      refine integral_congr_ae (.of_forall fun u ↦ integral_congr_ae (.of_forall fun s ↦ ?_))
      simp [Set.indicator, U, L']
    rw [hswap, setIntegral_congr_set hLL'_ae.symm]
    refine setIntegral_congr_fun hL_meas fun p _ ↦ mul_comm (g p.2) (g p.1)
  have hsq_eq : (∫ s, g s ∂μ) ^ 2 = 2 * ∫ p in L, g p.1 * g p.2 ∂(μ.prod μ) := by
    have h1 : (∫ s, g s ∂μ) ^ 2 = ∫ p, g p.1 * g p.2 ∂(μ.prod μ) := by
      rw [sq, ← integral_prod_mul]
    rw [h1, ← setIntegral_univ (f := fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 * g p.2) (μ := μ.prod μ),
      ← hLU_union, setIntegral_union hLU_disj hU_meas hg_prod.integrableOn hg_prod.integrableOn,
      hU_eq_L]
    ring
  have hL_fubini : ∫ p in L, g p.1 * g p.2 ∂(μ.prod μ) =
      ∫ s in Set.Ioc 0 t, (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * g s ∂nnvolume := by
    rw [← integral_indicator hL_meas, integral_prod _ (hg_prod.indicator hL_meas)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsec : (fun u : ℝ≥0 ↦ L.indicator (fun p : ℝ≥0 × ℝ≥0 ↦ g p.1 * g p.2) (s, u)) =
        (Set.Iic s).indicator (fun u ↦ g s * g u) := by
      ext u; simp [Set.indicator, L]
    rw [hsec, integral_indicator measurableSet_Iic, integral_const_mul, mul_comm]
    congr 1
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hinter]
  have hint_prod : IntegrableOn (fun s ↦ (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * g s)
      (Set.Ioc 0 t) nnvolume := by
    have hbdd : ∀ s ∈ Set.Ioc 0 t, ‖∫ u in Set.Ioc 0 s, g u ∂nnvolume‖ ≤
        ∫ u in Set.Ioc 0 t, ‖g u‖ ∂nnvolume := fun s hs ↦
      (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hg.norm (.of_forall fun _ ↦ norm_nonneg _)
          (.of_forall (Set.Ioc_subset_Ioc_right hs.2)))
    have hcont : Continuous
        (fun s : ℝ≥0 ↦ ∫ u in Set.Ioc 0 s, (if u ≤ t then g u else 0) ∂nnvolume) :=
      continuous_integral_Ioc_of_forall_integrable fun S ↦ by
        have hsub : IntegrableOn g (Set.Iic t) (nnvolume.restrict (Set.Ioc 0 S)) := by
          rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
          exact hg.mono_set fun u hu ↦ ⟨hu.2.1, hu.1⟩
        have hind : IntegrableOn ((Set.Iic t).indicator g) (Set.Ioc 0 S) nnvolume :=
          (integrable_indicator_iff measurableSet_Iic).mpr hsub
        exact hind.congr_fun (fun u _ ↦ by simp [Set.indicator]) measurableSet_Ioc
    have hasm : AEStronglyMeasurable (fun s ↦ ∫ u in Set.Ioc 0 s, g u ∂nnvolume) μ := by
      refine hcont.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hu.2.trans hs.2))
    refine Integrable.bdd_mul (c := ∫ u in Set.Ioc 0 t, ‖g u‖ ∂nnvolume) hg hasm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hbdd s hs
  have hrhs_split :
      ∫ s in Set.Ioc 0 t, (y₀ + ∫ u in Set.Ioc 0 s, g u ∂nnvolume) * g s ∂nnvolume =
        y₀ * (∫ s in Set.Ioc 0 t, g s ∂nnvolume) +
          ∫ s in Set.Ioc 0 t, (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * g s ∂nnvolume := by
    have hrew : (fun s ↦ (y₀ + ∫ u in Set.Ioc 0 s, g u ∂nnvolume) * g s) =
        fun s ↦ y₀ * g s + (∫ u in Set.Ioc 0 s, g u ∂nnvolume) * g s := by
      ext s; ring
    rw [hrew, integral_add (hg.const_mul y₀) hint_prod, integral_const_mul]
  rw [hrhs_split, ← hL_fubini]
  change (y₀ + ∫ s, g s ∂μ) ^ 2 - y₀ ^ 2 =
    2 * (y₀ * ∫ s, g s ∂μ + ∫ p in L, g p.1 * g p.2 ∂(μ.prod μ))
  linarith [hsq_eq]

/-- **Deterministic / bounded-initial-condition ODE a priori bound**:
if `x` is any local ODE solution of $x'(t) = b(t, x(t))$, $x(0) = x_0$, with drift satisfying
$\langle z, b(t, z) \rangle \le K_T^2 (1 + \|z\|^2)$ on $[0, T]$ and $\|x_0(\omega)\| \le R$ almost
surely, then almost surely
$$\forall t \le T, \qquad 1 + \|x(t, \omega)\|^2 \le (1 + R^2) e^{2 K_T^2 t}.$$ -/
theorem norm_ode_sq_le_of_bounded_init
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {K_T R : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss_b : ∀ t ≤ T, ∀ z : EuclideanSpace ℝ n, ⟪z, b t z⟫_ℝ ≤ K_T ^ 2 * (1 + ‖z‖ ^ 2))
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_bdd : ∀ᵐ ω ∂P, ‖x₀ ω‖ ≤ R)
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ n} (hx : IsLocalODESolution ℱ P b x₀ x) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, 1 + ‖x t ω‖ ^ 2 ≤ (1 + R ^ 2) * Real.exp (2 * K_T ^ 2 * (t : ℝ)) := by
  rw [isLocalODESolution_iff] at hx
  obtain ⟨_, _, hx_cont, hb_int, heq⟩ := hx
  have hpath_eq (i : n) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (x t ω).ofLp i = (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume := by
    have hrhs_cont : ∀ᵐ ω ∂P, Continuous
        (fun t ↦ (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume) :=
      (hb_int i).mono fun _ hbi ↦
        continuous_const.add (continuous_integral_Ioc_of_forall_integrable hbi)
    exact (indist_iff_forall_ae_eq ((ae_continuous_euclidean_iff.mp hx_cont) i) hrhs_cont).mpr
      (heq i)
  filter_upwards [hx₀_bdd, hx_cont, ae_all_iff.mpr hb_int, ae_all_iff.mpr hpath_eq]
    with ω hRω hcω hbiω hpeq
  let m (t : ℝ≥0) : ℝ := 1 + ‖x t ω‖ ^ 2
  have hm_int : IntegrableOn m (Set.Ioc 0 T) nnvolume :=
    ((continuous_const.add (hcω.norm.pow 2)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hineq : ∀ t ≤ T, m t ≤ (1 + R ^ 2) + (2 * K_T ^ 2) * ∫ s in Set.Ioc 0 t, m s ∂nnvolume := by
    intro t ht
    have hcoord_sq (i : n) :
        ((x t ω).ofLp i) ^ 2 - ((x₀ ω).ofLp i) ^ 2 =
          2 * ∫ s in Set.Ioc 0 t, (x s ω).ofLp i * (b s (x s ω)).ofLp i ∂nnvolume := by
      have hid := sq_sub_sq_eq_two_mul_integral_Ioc (hbiω i t) ((x₀ ω).ofLp i)
      rw [← hpeq i t] at hid
      rw [hid]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [← hpeq i s]
    have hcoord_int (i : n) :
        IntegrableOn (fun s ↦ (x s ω).ofLp i * (b s (x s ω)).ofLp i) (Set.Ioc 0 t) nnvolume := by
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
          ((PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).comp hcω).continuousOn
      refine Integrable.bdd_mul (c := C) (hbiω i t)
        ((PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).comp hcω).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hC s ⟨zero_le, hs.2⟩
    have hnorm_id : ‖x t ω‖ ^ 2 - ‖x₀ ω‖ ^ 2 =
        2 * ∫ s in Set.Ioc 0 t, ⟪x s ω, b s (x s ω)⟫_ℝ ∂nnvolume := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
      have hsum : (∑ i : n, (‖(x t ω).ofLp i‖ ^ 2 - ‖(x₀ ω).ofLp i‖ ^ 2)) =
          ∑ i : n, (2 * ∫ s in Set.Ioc 0 t, (x s ω).ofLp i * (b s (x s ω)).ofLp i ∂nnvolume) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs]
        exact hcoord_sq i
      rw [hsum, ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    have hinner_int : IntegrableOn (fun s ↦ ⟪x s ω, b s (x s ω)⟫_ℝ) (Set.Ioc 0 t) nnvolume := by
      have heq_in : (fun s ↦ ⟪x s ω, b s (x s ω)⟫_ℝ) =
          fun s ↦ ∑ i : n, (x s ω).ofLp i * (b s (x s ω)).ofLp i := by
        ext s
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
      rw [heq_in]
      exact integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i
    have hint_le : ∫ s in Set.Ioc 0 t, ⟪x s ω, b s (x s ω)⟫_ℝ ∂nnvolume ≤
        K_T ^ 2 * ∫ s in Set.Ioc 0 t, m s ∂nnvolume := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hinner_int
        ((hm_int.mono_set (Set.Ioc_subset_Ioc_right ht)).const_mul (K_T ^ 2))
        measurableSet_Ioc fun s hs ↦ ?_
      exact hdiss_b s (hs.2.trans ht) (x s ω)
    have hRsq : ‖x₀ ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRω 2
    dsimp only [m]
    linarith
  exact gronwall_lemma_Ioc (by positivity : (0 : ℝ) ≤ 2 * K_T ^ 2) hm_int hineq

end BoundedInitODE

end Papers.arxiv_2211_03839

end
end
