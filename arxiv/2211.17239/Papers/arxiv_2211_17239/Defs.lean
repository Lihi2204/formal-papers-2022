module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Terry Haut, Beth
   Wingate, "Multilevel Parareal Algorithm with Averaging for Oscillatory Problems",
   arXiv:2211.17239, https://arxiv.org/abs/2211.17239, DOI: https://doi.org/10.1137/23m1547123.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ModulationAveraging
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Multilevel Parareal with Averaging (`arXiv:2211.17239v4`)

Core definitions for Rosemeier, Haut, and Wingate, *"Multilevel Parareal Algorithm with Averaging
for Oscillatory Problems"* (`arXiv:2211.17239v4`), stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

1. **Oscillatory and modulation ODEs (§1–2, Appendix B)**: solution predicates
   `isOscillatoryODESol`, `isModulationSol`, `isAveragedModulationSol`, slow-time rescaled vector
   fields `slowRescaledVecField`, `slowRescaledAvgVecField`, flows `modulationFlow`,
   `averagedModulationFlow`, flow time-shift equivalence, and error decomposition operators
   `modErrorM0` and `modErrorM1`.
2. **Multilevel Parareal parameters (§3)**: level step sizes `levelStep`, binomial error/amp
   coefficients `binomLevelErrorTerm` and `binomLevelAmpFactor`, and general non-autonomous
   Parareal recurrence wrappers.
3. **Computational complexity (§4)**: `twoLevelComplexity`, `threeLevelComplexity`,
   `vCycleStepsReal`, `optimalCoarseningFactor`, and `vCycleLevelRhsEvals`.
4. **Benchmark ODE and PDE models (§5)**: single-scale exponential decay, oscillatory scalar
   equation and exact rational-exponential solution, three-scale diagonal quadratic system,
   six-dimensional swinging spring, and 1D rotating shallow water equations (RSWE).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2211_17239

/-! ### 1. Oscillatory, Modulation, and Averaged Differential Equations -/

section ModulationDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Oscillatory differential equation `u'(t) + (1 / ε) • L (u t) = N₀ (u t)` on `I`. -/
def isOscillatoryODESol (L : E →L[ℝ] E) (ε : ℝ) (N₀ : E → E) (u : ℝ → E)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt u (-(1 / ε) • L (u t) + N₀ (u t)) t

/-- Modulation equation `w'(t) = exp ((t / ε) • L) (N₀ (exp (-(t / ε) • L) (w t)))` on `I`. -/
def isModulationSol (L : E →L[ℝ] E) (ε : ℝ) (N₀ : E → E) (w : ℝ → E)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt w (NumericalAnalysis.modulationVecField L ε N₀ t (w t)) t

/-- Averaged modulation equation `wbar'(t) = averagedVecField (modulationVecField L ε N₀) η t
(wbar t)` on `I`. -/
def isAveragedModulationSol (L : E →L[ℝ] E) (ε η : ℝ) (N₀ : E → E) (wbar : ℝ → E)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt wbar
    (NumericalAnalysis.averagedVecField (NumericalAnalysis.modulationVecField L ε N₀) η t
      (wbar t)) t

/-- Exact equivalence between solutions of the oscillatory problem `isOscillatoryODESol` and the
modulation equation `isModulationSol` via `w(t) = exp ((t / ε) • L) (u t)`. -/
theorem isOscillatoryODESol_iff_isModulationSol [CompleteSpace E] (L : E →L[ℝ] E) {ε : ℝ}
    (hε : ε ≠ 0) (N₀ : E → E) (u : ℝ → E) (I : Set ℝ) :
    isOscillatoryODESol L ε N₀ u I ↔
      isModulationSol L ε N₀
        (fun t ↦ NumericalAnalysis.modulationTransform L ε t (u t)) I := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · exact (NumericalAnalysis.hasDerivAt_modulationTransform_iff L hε N₀ u t).mp (h t ht)
  · exact (NumericalAnalysis.hasDerivAt_modulationTransform_iff L hε N₀ u t).mpr (h t ht)

/-- Slow-time rescaled modulation vector field `τ x ↦ ε • N τ x`. -/
@[expose] def slowRescaledVecField (N : ℝ → E → E) (ε : ℝ) : ℝ → E → E :=
  fun τ x ↦ ε • N τ x

@[simp]
lemma slowRescaledVecField_apply (N : ℝ → E → E) (ε τ : ℝ) (x : E) :
    slowRescaledVecField N ε τ x = ε • N τ x := by rfl

/-- Slow-time rescaled averaged modulation vector field
`τ x ↦ ε • averagedVecField N η τ x`. -/
@[expose] noncomputable def slowRescaledAvgVecField (N : ℝ → E → E) (ε η : ℝ) : ℝ → E → E :=
  fun τ x ↦ ε • NumericalAnalysis.averagedVecField N η τ x

@[simp]
lemma slowRescaledAvgVecField_apply (N : ℝ → E → E) (ε η τ : ℝ) (x : E) :
    slowRescaledAvgVecField N ε η τ x = ε • NumericalAnalysis.averagedVecField N η τ x := by rfl

/-- Time-shifted vector field `τ x ↦ v (t₀ + τ) x`. -/
@[expose] def shiftedVecField (v : ℝ → E → E) (t₀ : ℝ) : ℝ → E → E :=
  fun τ x ↦ v (t₀ + τ) x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
lemma shiftedVecField_apply (v : ℝ → E → E) (t₀ τ : ℝ) (x : E) :
    shiftedVecField v t₀ τ x = v (t₀ + τ) x := by rfl

omit [NormedSpace ℝ E] in
/-- Time shift preserves Lipschitzness of `TauCeti.timeDependentSuspension`. -/
theorem lipschitzWith_timeDependentSuspension_shifted {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (t₀ : ℝ) :
    LipschitzWith K (TauCeti.timeDependentSuspension (shiftedVecField v t₀)) := by
  intro p q
  have hp : TauCeti.timeDependentSuspension (shiftedVecField v t₀) p =
      TauCeti.timeDependentSuspension v (t₀ + p.1, p.2) := by
    conv_lhs => rw [← Prod.eta p]
    rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
      shiftedVecField_apply]
  have hq : TauCeti.timeDependentSuspension (shiftedVecField v t₀) q =
      TauCeti.timeDependentSuspension v (t₀ + q.1, q.2) := by
    conv_lhs => rw [← Prod.eta q]
    rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
      shiftedVecField_apply]
  rw [hp, hq]
  have hdist : edist (t₀ + p.1, p.2) (t₀ + q.1, q.2) = edist p q := by
    simp only [edist_dist, Prod.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub]
  simpa only [hdist] using hv (t₀ + p.1, p.2) (t₀ + q.1, q.2)

/-- Shifting `averagedVecField N η` in time commutes with averaging `N`. -/
theorem shiftedVecField_averagedVecField (N : ℝ → E → E) (η t₀ : ℝ) :
    shiftedVecField (NumericalAnalysis.averagedVecField N η) t₀ =
      NumericalAnalysis.averagedVecField (shiftedVecField N t₀) η := by
  ext τ x
  simp only [shiftedVecField_apply, NumericalAnalysis.averagedVecField_def, add_assoc]

/-- Averaging preserves global Lipschitzness of the time-dependent suspension under fast-time
rescaling `t ↦ t / ε` for `0 < ε`. -/
theorem lipschitzWith_timeDependentSuspension_averaged_div (N : ℝ → E → E) {ε : ℝ}
    (hε : 0 < ε) (η : ℝ) {K : ℝ≥0}
    (hN : LipschitzWith K (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x)) :
    LipschitzWith K
      (TauCeti.timeDependentSuspension fun t x ↦
        NumericalAnalysis.averagedVecField N η (t / ε) x) := by
  have heq : (fun t x ↦ NumericalAnalysis.averagedVecField N η (t / ε) x) =
      NumericalAnalysis.averagedVecField (fun t x ↦ N (t / ε) x) (ε * η) := by
    ext t x
    by_cases hη : 0 < η
    · have hεη : 0 < ε * η := mul_pos hε hη
      rw [NumericalAnalysis.averagedVecField_eq_normalized N hη,
        NumericalAnalysis.averagedVecField_eq_normalized _ hεη]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show (t + ε * η * u) / ε = t / ε + η * u by
        rw [add_div, mul_assoc, mul_div_cancel_left₀ _ hε.ne']]
    · have hle : ε * η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le (not_lt.mp hη)
      simp [NumericalAnalysis.averagedVecField_def, hη, hle.not_gt]
  rw [heq]
  exact NumericalAnalysis.lipschitzWith_timeDependentSuspension_averagedVecField _ (ε * η) hN

/-- Exact slow-time unaveraged flow
`timeDependentFlow (slowRescaledVecField N ε) hN s t x`. -/
noncomputable def modulationFlow [CompleteSpace E] (N : ℝ → E → E) (ε : ℝ) {K : ℝ≥0}
    (hN : LipschitzWith K (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)))
    (s t : ℝ) (x : E) : E :=
  TauCeti.timeDependentFlow (slowRescaledVecField N ε) hN s t x

lemma modulationFlow_def [CompleteSpace E] (N : ℝ → E → E) (ε : ℝ) {K : ℝ≥0}
    (hN : LipschitzWith K (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)))
    (s t : ℝ) (x : E) :
    modulationFlow N ε hN s t x =
      TauCeti.timeDependentFlow (slowRescaledVecField N ε) hN s t x := by rfl

/-- Exact slow-time averaged flow
`timeDependentFlow (slowRescaledAvgVecField N ε η) hNavg s t x`. -/
noncomputable def averagedModulationFlow [CompleteSpace E] (N : ℝ → E → E) (ε η : ℝ) {K : ℝ≥0}
    (hNavg : LipschitzWith K (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N ε η)))
    (s t : ℝ) (x : E) : E :=
  TauCeti.timeDependentFlow (slowRescaledAvgVecField N ε η) hNavg s t x

lemma averagedModulationFlow_def [CompleteSpace E] (N : ℝ → E → E) (ε η : ℝ) {K : ℝ≥0}
    (hNavg : LipschitzWith K (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N ε η)))
    (s t : ℝ) (x : E) :
    averagedModulationFlow N ε η hNavg s t x =
      TauCeti.timeDependentFlow (slowRescaledAvgVecField N ε η) hNavg s t x := by rfl

/-- Flow-shift invariance: evolving `v` from `s` to `s + δ` agrees with evolving
`shiftedVecField v s` from `0` to `δ`. -/
theorem timeDependentFlow_shift [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (s δ : ℝ) (x : E) :
    TauCeti.timeDependentFlow v hv s (s + δ) x =
      TauCeti.timeDependentFlow (shiftedVecField v s)
        (lipschitzWith_timeDependentSuspension_shifted hv s) 0 δ x := by
  let y : ℝ → E := fun r ↦ TauCeti.timeDependentFlow v hv s (s + r) x
  have hy : ∀ r : ℝ, HasDerivAt y (shiftedVecField v s r (y r)) r := by
    intro r
    have hd := TauCeti.hasDerivAt_timeDependentFlow v hv s (s + r) x
    have hc := hd.scomp r ((hasDerivAt_id r).const_add s)
    simpa only [Function.comp_def, id_eq, one_smul, shiftedVecField_apply] using hc
  have heq := TauCeti.eq_timeDependentFlow (shiftedVecField v s)
    (lipschitzWith_timeDependentSuspension_shifted hv s) hy 0 δ
  simpa only [y, add_zero, TauCeti.timeDependentFlow_self] using heq

/-- Physical-time versus slow-time flow equivalence for `w'(t) = N (t / ε) (w t)` and
`w_s'(τ) = ε • N τ (w_s τ)` (`ε ≠ 0`). -/
theorem timeDependentFlow_physical_eq_slow [CompleteSpace E] (N : ℝ → E → E) {ε : ℝ}
    (hε : ε ≠ 0) {K_phys K_slow : ℝ≥0}
    (hphys : LipschitzWith K_phys (TauCeti.timeDependentSuspension fun t x ↦ N (t / ε) x))
    (hslow : LipschitzWith K_slow (TauCeti.timeDependentSuspension (slowRescaledVecField N ε)))
    (s t : ℝ) (x : E) :
    TauCeti.timeDependentFlow (fun t x ↦ N (t / ε) x) hphys s t x =
      TauCeti.timeDependentFlow (slowRescaledVecField N ε) hslow (s / ε) (t / ε) x := by
  let y : ℝ → E := fun u ↦
    TauCeti.timeDependentFlow (slowRescaledVecField N ε) hslow (s / ε) (u / ε) x
  have hy : ∀ u : ℝ, HasDerivAt y (N (u / ε) (y u)) u := by
    intro u
    have hd :=
      TauCeti.hasDerivAt_timeDependentFlow (slowRescaledVecField N ε) hslow (s / ε) (u / ε) x
    have hdiv : HasDerivAt (fun r : ℝ ↦ r / ε) (1 / ε) u := by
      simpa only [one_div, id_eq] using (hasDerivAt_id u).div_const ε
    have hc := hd.scomp u hdiv
    rw [slowRescaledVecField_apply, smul_smul, one_div, inv_mul_cancel₀ hε, one_smul] at hc
    exact hc
  have heq := TauCeti.eq_timeDependentFlow (fun t x ↦ N (t / ε) x) hphys hy s t
  simpa only [y, TauCeti.timeDependentFlow_self] using heq.symm

/-- Physical-time versus slow-time flow equivalence for the averaged equation
`w̄'(t) = averagedVecField N η (t / ε) (w̄ t)` and `slowRescaledAvgVecField N ε η`. -/
theorem timeDependentFlow_avg_physical_eq_slow [CompleteSpace E] (N : ℝ → E → E) {ε : ℝ}
    (hε : ε ≠ 0) (η : ℝ) {K_phys K_slow : ℝ≥0}
    (hphys : LipschitzWith K_phys
      (TauCeti.timeDependentSuspension fun t x ↦ NumericalAnalysis.averagedVecField N η (t / ε) x))
    (hslow : LipschitzWith K_slow
      (TauCeti.timeDependentSuspension (slowRescaledAvgVecField N ε η)))
    (s t : ℝ) (x : E) :
    TauCeti.timeDependentFlow (fun t x ↦ NumericalAnalysis.averagedVecField N η (t / ε) x)
        hphys s t x =
      TauCeti.timeDependentFlow (slowRescaledAvgVecField N ε η) hslow (s / ε) (t / ε) x :=
  timeDependentFlow_physical_eq_slow (NumericalAnalysis.averagedVecField N η) hε hphys hslow s t x

/-- Error decomposition operator `M₀(u₀) = exactAvg u₀ - coarse u₀`. -/
def modErrorM0 (exactAvg coarse : E → E) (u₀ : E) : E :=
  exactAvg u₀ - coarse u₀

omit [NormedSpace ℝ E] in
@[simp]
lemma modErrorM0_apply (exactAvg coarse : E → E) (u₀ : E) :
    modErrorM0 exactAvg coarse u₀ = exactAvg u₀ - coarse u₀ := by rfl

/-- Error decomposition operator `M₁(u₀) = exactUnavg u₀ - exactAvg u₀`. -/
def modErrorM1 (exactUnavg exactAvg : E → E) (u₀ : E) : E :=
  exactUnavg u₀ - exactAvg u₀

omit [NormedSpace ℝ E] in
@[simp]
lemma modErrorM1_apply (exactUnavg exactAvg : E → E) (u₀ : E) :
    modErrorM1 exactUnavg exactAvg u₀ = exactUnavg u₀ - exactAvg u₀ := by rfl

omit [NormedSpace ℝ E] in
lemma modErrorM1_add_modErrorM0 (exactUnavg exactAvg coarse : E → E) (u₀ : E) :
    modErrorM1 exactUnavg exactAvg u₀ + modErrorM0 exactAvg coarse u₀ =
      exactUnavg u₀ - coarse u₀ := by
  simp only [modErrorM1_apply, modErrorM0_apply]; abel

end ModulationDefs

/-! ### 2. Multilevel Grid & Parareal Error Terms -/

section MultilevelDefs

/-- Uniform-coarsening level step size `ΔT l = N ^ l * ΔT₀`. -/
def levelStep (ΔT₀ : ℝ) (N l : ℕ) : ℝ :=
  (N : ℝ) ^ l * ΔT₀

@[simp]
lemma levelStep_zero (ΔT₀ : ℝ) (N : ℕ) : levelStep ΔT₀ N 0 = ΔT₀ := by
  simp [levelStep]

@[simp]
lemma levelStep_succ (ΔT₀ : ℝ) (N l : ℕ) :
    levelStep ΔT₀ N (l + 1) = (N : ℝ) * levelStep ΔT₀ N l := by
  simp [levelStep, pow_succ]; ring

lemma levelStep_eq_coarsest_div (ΔT₀ : ℝ) {N l L : ℕ} (hN : 0 < N) (hl : l ≤ L - 1) :
    levelStep ΔT₀ N l = levelStep ΔT₀ N (L - 1) / (N : ℝ) ^ (L - 1 - l) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp only [levelStep]
  rw [eq_div_iff (pow_ne_zero _ hN_ne), mul_right_comm, ← pow_add, Nat.add_sub_of_le hl]

/-- Binomial level error term `choose N (k + 1) * γ * α ^ k * β ^ (N - k - 1)`. -/
def binomLevelErrorTerm (γ α β : ℝ) (N k : ℕ) : ℝ :=
  (N.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (N - k - 1)

@[simp]
lemma binomLevelErrorTerm_apply (γ α β : ℝ) (N k : ℕ) :
    binomLevelErrorTerm γ α β N k =
      (N.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (N - k - 1) := by rfl

/-- Binomial level amplification factor `N * β ^ (N - 1) * (1 + α₀) ^ (N - 1)`. -/
def binomLevelAmpFactor (β α₀ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * β ^ (N - 1) * (1 + α₀) ^ (N - 1)

@[simp]
lemma binomLevelAmpFactor_apply (β α₀ : ℝ) (N : ℕ) :
    binomLevelAmpFactor β α₀ N = (N : ℝ) * β ^ (N - 1) * (1 + α₀) ^ (N - 1) := by rfl

end MultilevelDefs

/-! ### 3. Computational Complexity (§4) -/

section ComplexityDefs

/-- Serial step count for a two-level Parareal scheme with `N₁` coarse steps, `N₀` fine steps
per coarse interval, and `k₁` correction iterations. -/
def twoLevelComplexity (N₀ N₁ k₁ : ℕ) : ℕ :=
  k₁ * (N₁ + N₀) + N₁

@[simp]
lemma twoLevelComplexity_apply (N₀ N₁ k₁ : ℕ) :
    twoLevelComplexity N₀ N₁ k₁ = k₁ * (N₁ + N₀) + N₁ := by rfl

/-- Serial step count for a three-level Parareal scheme:
`k₂ * (N₂ + k₁ * (N₁ + N₀) + N₁) + N₂`. -/
def threeLevelComplexity (k₁ k₂ N₀ N₁ N₂ : ℕ) : ℕ :=
  k₂ * (N₂ + k₁ * (N₁ + N₀) + N₁) + N₂

@[simp]
lemma threeLevelComplexity_apply (k₁ k₂ N₀ N₁ N₂ : ℕ) :
    threeLevelComplexity k₁ k₂ N₀ N₁ N₂ = k₂ * (N₂ + k₁ * (N₁ + N₀) + N₁) + N₂ := by rfl

/-- Continuous real-valued V-cycle serial step count `f_L(N)` as a function of coarsening factor
`N` and total fine steps `X̃`: `f_1(N) = X̃`, and
`f_L(N) = 2 * (L - 2) * N + N + 2 * X̃ / N ^ (L - 1)` for `L ≥ 2`. -/
noncomputable def vCycleStepsReal (L : ℕ) (Xtilde N : ℝ) : ℝ :=
  if L ≤ 1 then Xtilde
  else 2 * ((L : ℝ) - 2) * N + N + 2 * Xtilde / N ^ (L - 1)

lemma vCycleStepsReal_one (Xtilde N : ℝ) : vCycleStepsReal 1 Xtilde N = Xtilde := by
  simp [vCycleStepsReal]

lemma vCycleStepsReal_of_two_le {L : ℕ} (hL : 2 ≤ L) (Xtilde N : ℝ) :
    vCycleStepsReal L Xtilde N =
      2 * ((L : ℝ) - 2) * N + N + 2 * Xtilde / N ^ (L - 1) := by
  simp [vCycleStepsReal, show ¬ L ≤ 1 by omega]

lemma vCycleStepsReal_two (Xtilde N : ℝ) :
    vCycleStepsReal 2 Xtilde N = N + 2 * Xtilde / N := by
  rw [vCycleStepsReal_of_two_le (le_refl 2)]; norm_num

lemma vCycleStepsReal_three (Xtilde N : ℝ) :
    vCycleStepsReal 3 Xtilde N = 3 * N + 2 * Xtilde / N ^ 2 := by
  rw [vCycleStepsReal_of_two_le (by omega)]; norm_num; ring

/-- Optimal V-cycle coarsening factor `(X̃ + X̃ / (2 * L - 3)) ^ (1 / L)`. -/
noncomputable def optimalCoarseningFactor (L : ℕ) (Xtilde : ℝ) : ℝ :=
  (Xtilde + Xtilde / (2 * (L : ℝ) - 3)) ^ ((1 : ℝ) / (L : ℝ))

lemma optimalCoarseningFactor_def (L : ℕ) (Xtilde : ℝ) :
    optimalCoarseningFactor L Xtilde =
      (Xtilde + Xtilde / (2 * (L : ℝ) - 3)) ^ ((1 : ℝ) / (L : ℝ)) := by rfl

/-- Total right-hand-side evaluation count on level `l` in a V-cycle with `X̃` finest steps and
coarsening factor `N`: `X̃` on level `0`, and `2 * X̃ / N ^ l` on level `l ≥ 1`. -/
noncomputable def vCycleLevelRhsEvals (Xtilde N : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then Xtilde else 2 * Xtilde / N ^ l

@[simp]
lemma vCycleLevelRhsEvals_zero (Xtilde N : ℝ) : vCycleLevelRhsEvals Xtilde N 0 = Xtilde := by
  simp [vCycleLevelRhsEvals]

@[simp]
lemma vCycleLevelRhsEvals_succ (Xtilde N : ℝ) (l : ℕ) :
    vCycleLevelRhsEvals Xtilde N (l + 1) = 2 * Xtilde / N ^ (l + 1) := by
  simp [vCycleLevelRhsEvals]

end ComplexityDefs

/-! ### 4. Benchmark ODE and PDE Systems (§5) -/

section ExampleSystems

/-- Right-hand side for the single-scale exponential decay problem `dx/dt = -x`. -/
def singleScaleRHS (x : ℝ) : ℝ := -x

lemma singleScaleRHS_def (x : ℝ) : singleScaleRHS x = -x := by rfl

/-- Exact solution `x(t) = exp (-t)` for `dx/dt = -x`, `x(0) = 1`. -/
@[expose] noncomputable def singleScaleExact (t : ℝ) : ℝ := Real.exp (-t)

lemma singleScaleExact_def (t : ℝ) : singleScaleExact t = Real.exp (-t) := by rfl

/-- Oscillatory scalar modulation right-hand side `dw/dt = -exp(i * r * t) * w^2`. -/
noncomputable def oscScalarRHS (r t : ℝ) (w : ℂ) : ℂ :=
  -Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) * w ^ 2

@[simp]
lemma oscScalarRHS_apply (r t : ℝ) (w : ℂ) :
    oscScalarRHS r t w = -Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) * w ^ 2 := by rfl

/-- Explicit exact solution `w(t) = r * w₀ / (-i * w₀ * exp(i * r * t) + i * w₀ + r)` of the
oscillatory scalar modulation ODE. -/
@[expose] noncomputable def oscScalarExact (r : ℝ) (w₀ : ℂ) (t : ℝ) : ℂ :=
  (r : ℂ) * w₀ / (-Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
    Complex.I * w₀ + (r : ℂ))

lemma oscScalarExact_def (r : ℝ) (w₀ : ℂ) (t : ℝ) :
    oscScalarExact r w₀ t =
      (r : ℂ) * w₀ / (-Complex.I * w₀ * Complex.exp (Complex.I * ((r * t : ℝ) : ℂ)) +
        Complex.I * w₀ + (r : ℂ)) := by rfl

/-- Diagonal linear oscillatory operator `j ↦ i * ω_j * u_j` on `Fin 3 → ℂ`. -/
def threeScaleLinear (ω : Fin 3 → ℝ) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j ↦ Complex.I * (ω j : ℂ) * u j

/-- Componentwise quadratic nonlinearity `j ↦ u_j^2` on `Fin 3 → ℂ`. -/
def threeScaleNonlin (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j ↦ u j ^ 2

/-- Three-scale system right-hand side `du/dt = -(L u + u^2)`. -/
def threeScaleRHS (ω : Fin 3 → ℝ) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  -(threeScaleLinear ω u + threeScaleNonlin u)

lemma threeScaleRHS_def (ω : Fin 3 → ℝ) (u : Fin 3 → ℂ) (j : Fin 3) :
    threeScaleRHS ω u j = -(Complex.I * (ω j : ℂ) * u j + u j ^ 2) := by rfl

/-- Modulation right-hand side `dw_j/dt = -exp(i * ω_j * t) * w_j^2` for the three-scale system.
-/
noncomputable def threeScaleModulationRHS (ω : Fin 3 → ℝ) (t : ℝ) (w : Fin 3 → ℂ) :
    Fin 3 → ℂ :=
  fun j ↦ -Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * w j ^ 2

lemma threeScaleModulationRHS_def (ω : Fin 3 → ℝ) (t : ℝ) (w : Fin 3 → ℂ) (j : Fin 3) :
    threeScaleModulationRHS ω t w j =
      -Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) * w j ^ 2 := by rfl

/-- Swinging spring linear operator as an `ℝ`-linear map on `Fin 6 → ℝ`. -/
def swingingSpringLinear (ωR ωZ : ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun w := ![w 1, -(ωR ^ 2) * w 0, w 3, -(ωR ^ 2) * w 2, w 5, -(ωZ ^ 2) * w 4]
  map_add' x y := by
    ext i; fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

lemma swingingSpringLinear_def (ωR ωZ : ℝ) (w : Fin 6 → ℝ) :
    swingingSpringLinear ωR ωZ w =
      ![w 1, -(ωR ^ 2) * w 0, w 3, -(ωR ^ 2) * w 2, w 5, -(ωZ ^ 2) * w 4] := by rfl

/-- Swinging spring quadratic nonlinearity on `Fin 6 → ℝ`. -/
noncomputable def swingingSpringNonlin (lam : ℝ) (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![0, lam * w 0 * w 4, 0, lam * w 2 * w 4, 0, (1 / 2 : ℝ) * lam * (w 0 ^ 2 + w 2 ^ 2)]

/-- Swinging spring full right-hand side `swingingSpringLinear + swingingSpringNonlin`. -/
noncomputable def swingingSpringRHS (ωR ωZ lam : ℝ) (w : Fin 6 → ℝ) : Fin 6 → ℝ :=
  swingingSpringLinear ωR ωZ w + swingingSpringNonlin lam w

/-- Raw height profile `exp(-4(x - π/4)^2) sin(3(x - π/2)) + exp(-2(x - π)^2) sin(8(x - π))`
before scaling and zero-mean shift. -/
@[expose] noncomputable def rsweRawHeight (x : ℝ) : ℝ :=
  Real.exp (-4 * (x - Real.pi / 4) ^ 2) * Real.sin (3 * (x - Real.pi / 2)) +
    Real.exp (-2 * (x - Real.pi) ^ 2) * Real.sin (8 * (x - Real.pi))

lemma rsweRawHeight_def (x : ℝ) :
    rsweRawHeight x =
      Real.exp (-4 * (x - Real.pi / 4) ^ 2) * Real.sin (3 * (x - Real.pi / 2)) +
        Real.exp (-2 * (x - Real.pi) ^ 2) * Real.sin (8 * (x - Real.pi)) := by rfl

/-- Initial surface height `h(x, 0) = c₁ * rsweRawHeight x + c₀` for the 1D rotating shallow
water equations. -/
@[expose] noncomputable def rsweInitHeight (c₁ c₀ x : ℝ) : ℝ :=
  c₁ * rsweRawHeight x + c₀

lemma rsweInitHeight_def (c₁ c₀ x : ℝ) :
    rsweInitHeight c₁ c₀ x = c₁ * rsweRawHeight x + c₀ := by rfl

/-- Pointwise 1D rotating shallow water equations (RSWE) right-hand side `(dv₁/dt, dv₂/dt, dh/dt)`
in terms of spatial derivatives and hyperviscosity. -/
noncomputable def rsweTimeDeriv (ε F μ : ℝ) (v₁ v₂ dv₁ dx_v₁ dx_v₂ dx_h d4v₁ d4v₂ d4h dhv₁ : ℝ) :
    ℝ × ℝ × ℝ :=
  (μ * d4v₁ - (1 / ε) * (-v₂ + F ^ (-(1 / 2 : ℝ)) * dx_h) - v₁ * dx_v₁,
   μ * d4v₂ - (1 / ε) * v₁ - v₁ * dx_v₂,
   μ * d4h - (F ^ (-(1 / 2 : ℝ)) / ε) * dv₁ - dhv₁)

end ExampleSystems

end Papers.arxiv_2211_17239
