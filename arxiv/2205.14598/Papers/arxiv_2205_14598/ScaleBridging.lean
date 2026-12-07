module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Joseph Baader, Philipp Althaus,
   André Bardow, Manuel Dahmen, "Demand Response for Flat Nonlinear MIMO Processes using Dynamic
   Ramping Constraints", arXiv:2205.14598, https://arxiv.org/abs/2205.14598, DOI:
   https://doi.org/10.1016/j.compchemeng.2023.108171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14598.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Scale-Bridging Model Comparison and Coupled Two-Production-Rate Extension

Comparison between first-order linear scale-bridging models (SBMs) and affine dynamic ramping
constraints (`ms.tex` Section 3.3, Eqs. `(11)`–`(13)`), together with the coupled
two-production-rate differential-flatness reduction and joint dynamic ramping constraints
(`ms.tex` Section 5, Eqs. `(18)`–`(19)`), for Baader, Althaus, Bardow, and Dahmen
(`arXiv:2205.14598v3`).

## Main declarations

- **Linear scale-bridging models (`ms.tex` Section 3.3)**: `IsScaleBridgingTraj`, `sbmLowerLimit`,
  `sbmUpperLimit`, `sbm_mem_Icc_iff_deriv_mem_Icc`, `sbm_iff_linearDRC`,
  `sbm_tau_sufficient_of_bounds`, `linearDRC_matches_sbm_conservative`,
  `sbm_strict_subset_general_affineDRC`.
- **Coupled two-production-rate flatness reduction (`ms.tex` Section 5, `(18)`–`(19)`)**:
  `IsTwoRateFlatBacktransformationOn`, `twoRateStrategyStateJet`, `twoRateStrategyJet`,
  `twoRateReducedStateMap`, `twoRateReducedInputMap`, `IsTwoRateCoupledRamping`,
  `IsTwoRateCoupledRamping.mono_conservative`, `twoRateReducedTraj_solves_ODE_and_boxBounds`,
  `twoRate_coupled_quadratic_solves_ode`, and the general bivariate distinct-order extension
  `bivariateJetEval`, `twoRateGenStrategyStateJet`, `twoRateGenStrategyJet`,
  `twoRateGenReducedStateMap`, `twoRateGenReducedInputMap`, `IsTwoRateGenCoupledRamping`,
  `twoRateGenReducedTraj_solves_ODE_and_boxBounds`, `twoRate_bivariate_distinctOrders_solves_ode`.

## Source correspondence

- `ms.tex`: Eqs. `(11)`–`(13)` (`ll. 521–538`) and `(18)`–`(19)` (`ll. 804–812`).
-/

public section

namespace Papers.arxiv_2205_14598

open Filter Set
open scoped Topology ContDiff

/-! ### Linear scale-bridging models vs. first-order dynamic ramping (`ms.tex` Section 3.3) -/

section ScaleBridgingModels

/-- First-order linear **scale-bridging model (SBM)** trajectory (`ms.tex:521`, Eq. `(11)`):
$\tau \dot{y}(t) = y_{\mathrm{SP}}(t) - y(t)$ and $y_{\mathrm{SP}}(t) \in [y^{\min}, y^{\max}]$. -/
def IsScaleBridgingTraj (τ yMin yMax : ℝ) (y ySP : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ y t ∧ τ * deriv y t = ySP t - y t ∧ ySP t ∈ Set.Icc yMin yMax

theorem isScaleBridgingTraj_def (τ yMin yMax : ℝ) (y ySP : ℝ → ℝ) (T : Set ℝ) :
    IsScaleBridgingTraj τ yMin yMax y ySP T =
      (∀ t ∈ T, DifferentiableAt ℝ y t ∧ τ * deriv y t = ySP t - y t ∧
        ySP t ∈ Set.Icc yMin yMax) := by rfl

@[simp, grind =] theorem isScaleBridgingTraj_iff {τ yMin yMax : ℝ} {y ySP : ℝ → ℝ} {T : Set ℝ} :
    IsScaleBridgingTraj τ yMin yMax y ySP T ↔
      ∀ t ∈ T, DifferentiableAt ℝ y t ∧ τ * deriv y t = ySP t - y t ∧
        ySP t ∈ Set.Icc yMin yMax := Iff.rfl

/-- Lower ramping limit `(yMin - y) / τ` of the linear SBM parallelogram (`ms.tex:531`, `(13)`). -/
noncomputable def sbmLowerLimit (τ yMin y : ℝ) : ℝ := (yMin - y) / τ

theorem sbmLowerLimit_def (τ yMin y : ℝ) : sbmLowerLimit τ yMin y = (yMin - y) / τ := by rfl

@[simp, grind =] theorem sbmLowerLimit_apply (τ yMin y : ℝ) :
    sbmLowerLimit τ yMin y = (yMin - y) / τ := by rfl

/-- Upper ramping limit `(yMax - y) / τ` of the linear SBM parallelogram (`ms.tex:527`, `(12)`). -/
noncomputable def sbmUpperLimit (τ yMax y : ℝ) : ℝ := (yMax - y) / τ

theorem sbmUpperLimit_def (τ yMax y : ℝ) : sbmUpperLimit τ yMax y = (yMax - y) / τ := by rfl

@[simp, grind =] theorem sbmUpperLimit_apply (τ yMax y : ℝ) :
    sbmUpperLimit τ yMax y = (yMax - y) / τ := by rfl

/-- Pointwise equivalence between `ySP ∈ [yMin, yMax]` and derivative bounds for `0 < τ`. -/
theorem sbm_mem_Icc_iff_deriv_mem_Icc {τ yMin yMax y ySP : ℝ} (hτ : 0 < τ) :
    ySP ∈ Set.Icc yMin yMax ↔
      (ySP - y) / τ ∈ Set.Icc (sbmLowerLimit τ yMin y) (sbmUpperLimit τ yMax y) := by
  rw [sbmLowerLimit_def, sbmUpperLimit_def, Set.mem_Icc, Set.mem_Icc,
    div_le_div_iff_of_pos_right hτ, div_le_div_iff_of_pos_right hτ]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **SBM vs. first-order affine DRC equivalence (`ms.tex:526–535`)**: for `0 < τ`, a trajectory
`y` admits `ySP : ℝ → ℝ` satisfying `IsScaleBridgingTraj` on `T` iff `(y, deriv y)` satisfies
`IsDynamicRamping 1` with bounds `(sbmLowerLimit τ yMin, sbmUpperLimit τ yMax)`. -/
theorem sbm_iff_linearDRC {τ yMin yMax : ℝ} {y : ℝ → ℝ} {T : Set ℝ} (hτ : 0 < τ) :
    (∃ ySP : ℝ → ℝ, IsScaleBridgingTraj τ yMin yMax y ySP T) ↔
      IsDynamicRamping 1 (fun _ φ ↦ sbmLowerLimit τ yMin (φ 0))
        (fun _ φ ↦ sbmUpperLimit τ yMax (φ 0)) y (deriv y) T := by
  rw [isDynamicRamping_iff]; constructor
  · rintro ⟨ySP, hsbm⟩ t ht; obtain ⟨hdiff, hode, hmem⟩ := hsbm t ht
    refine ⟨fun k ↦ by fin_cases k; simpa using hdiff, by rw [iteratedDeriv_one], fun k ↦ ?_⟩
    fin_cases k
    have hd : deriv y t = (ySP t - y t) / τ := (eq_div_iff hτ.ne').mpr (by linarith)
    simpa [iteratedDeriv_one, hd] using (sbm_mem_Icc_iff_deriv_mem_Icc hτ).mp hmem
  · intro hdrc; refine ⟨fun t ↦ y t + τ * deriv y t, fun t ht ↦ ?_⟩
    refine ⟨by simpa using (hdrc t ht).1 0, by ring,
      (sbm_mem_Icc_iff_deriv_mem_Icc (y := y t) hτ).mpr ?_⟩
    have hdiv : (y t + τ * deriv y t - y t) / τ = deriv y t := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hτ.ne']
    rw [hdiv]; simpa [iteratedDeriv_one] using (hdrc t ht).2.2 0

/-- **Rigorous time-constant selection (`ms.tex:538`)**: for `0 < τ` and bidirectional true ramping
limits `lo y < 0 < hi y` on `S`, `max ((yMax - y) / hi y) ((y - yMin) / (-lo y)) ≤ τ` is necessary
and sufficient for `(sbmLowerLimit τ yMin, sbmUpperLimit τ yMax)` to be conservative on `S`. -/
theorem sbm_tau_sufficient_of_bounds {τ yMin yMax : ℝ} {lo hi : ℝ → ℝ} {S : Set ℝ}
    (hτ : 0 < τ) (hlo : ∀ y ∈ S, lo y < 0) (hhi : ∀ y ∈ S, 0 < hi y) :
    (∀ y ∈ S, max ((yMax - y) / hi y) ((y - yMin) / (-lo y)) ≤ τ) ↔
      IsConservativeBound (sbmLowerLimit τ yMin) (sbmUpperLimit τ yMax) lo hi S := by
  rw [isConservativeBound_iff]; constructor
  · intro hbound y hy
    have h1 := (div_le_iff₀ (hhi y hy)).mp ((le_max_left _ _).trans (hbound y hy))
    have h2 := (div_le_iff₀ (neg_pos.mpr (hlo y hy))).mp ((le_max_right _ _).trans (hbound y hy))
    rw [sbmLowerLimit_def, sbmUpperLimit_def, le_div_iff₀ hτ, div_le_iff₀ hτ]
    exact ⟨by linarith, by linarith⟩
  · intro hcons y hy; obtain ⟨hc1, hc2⟩ := hcons y hy
    rw [sbmLowerLimit_def, le_div_iff₀ hτ] at hc1; rw [sbmUpperLimit_def, div_le_iff₀ hτ] at hc2
    exact max_le ((div_le_iff₀ (hhi y hy)).mpr (by linarith))
      ((div_le_iff₀ (neg_pos.mpr (hlo y hy))).mpr (by linarith))

/-- **Affine dynamic ramping subsumes and dominates linear SBM (`ms.tex:535–538`)**: every `τ`-SBM
is an equal-slope affine DRC `(-1/τ) y + const`, and whenever an affine DRC sandwiches the `τ`-SBM
inside `(lo, hi)` on `S`, every SBM trajectory in `S` satisfies `IsDynamicRamping 1` for both. -/
theorem linearDRC_matches_sbm_conservative {τ yMin yMax a₀Min a₁Min a₀Max a₁Max : ℝ}
    {lo hi : ℝ → ℝ} {S : Set ℝ} (hτ : 0 < τ)
    (hSBM_aff : IsConservativeBound (sbmLowerLimit τ yMin) (sbmUpperLimit τ yMax)
      (fun y ↦ a₀Min + a₁Min * y) (fun y ↦ a₀Max + a₁Max * y) S)
    (haff_true : IsConservativeBound
      (fun y ↦ a₀Min + a₁Min * y) (fun y ↦ a₀Max + a₁Max * y) lo hi S) :
    (∀ y : ℝ, sbmLowerLimit τ yMin y = yMin / τ + (-1 / τ) * y ∧
      sbmUpperLimit τ yMax y = yMax / τ + (-1 / τ) * y) ∧
    IsConservativeBound (sbmLowerLimit τ yMin) (sbmUpperLimit τ yMax) lo hi S ∧
    ({p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ Set.Icc (sbmLowerLimit τ yMin p.1)
        (sbmUpperLimit τ yMax p.1)} ⊆
      {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ Set.Icc (a₀Min + a₁Min * p.1) (a₀Max + a₁Max * p.1)}) ∧
    ∀ {y ySP : ℝ → ℝ} {T : Set ℝ}, IsScaleBridgingTraj τ yMin yMax y ySP T →
      (∀ t ∈ T, y t ∈ S) →
      IsDynamicRamping 1 (fun _ φ ↦ a₀Min + a₁Min * φ 0) (fun _ φ ↦ a₀Max + a₁Max * φ 0)
        y (deriv y) T ∧
      IsDynamicRamping 1 (fun _ φ ↦ lo (φ 0)) (fun _ φ ↦ hi (φ 0)) y (deriv y) T := by
  refine ⟨fun y ↦ ⟨by rw [sbmLowerLimit_def]; ring, by rw [sbmUpperLimit_def]; ring⟩,
    hSBM_aff.trans haff_true, fun ⟨r, d⟩ ⟨hr, hd⟩ ↦ ⟨hr, hSBM_aff.subset_Icc hr hd⟩, ?_⟩
  intro y ySP T hsbm hyS
  have hsbm_drc : ∀ t ∈ T,
      deriv y t ∈ Set.Icc (sbmLowerLimit τ yMin (y t)) (sbmUpperLimit τ yMax (y t)) := by
    intro t ht; obtain ⟨_, hode, hmem⟩ := hsbm t ht
    rw [(eq_div_iff hτ.ne').mpr (by linarith : deriv y t * τ = ySP t - y t)]
    exact (sbm_mem_Icc_iff_deriv_mem_Icc hτ).mp hmem
  refine ⟨isDynamicRamping_iff.mpr fun t ht ↦
      ⟨fun k ↦ by fin_cases k; simpa using (hsbm t ht).1, by rw [iteratedDeriv_one], fun k ↦ ?_⟩,
    isDynamicRamping_iff.mpr fun t ht ↦
      ⟨fun k ↦ by fin_cases k; simpa using (hsbm t ht).1, by rw [iteratedDeriv_one], fun k ↦ ?_⟩⟩
  · fin_cases k; simpa [iteratedDeriv_one] using hSBM_aff.subset_Icc (hyS t ht) (hsbm_drc t ht)
  · fin_cases k
    simpa [iteratedDeriv_one] using (hSBM_aff.trans haff_true).subset_Icc (hyS t ht) (hsbm_drc t ht)

/-- **Strict inclusion of single-parameter `τ`-SBM inside general affine DRC (`ms.tex:535–537`)**:
on `[1, 3]` with nonlinear limits `lo y = (y - 2)^2 - 3` and `hi y = 4 - (y - 2)^2`, `τ = 1` is the
minimal conservative SBM time constant, and for every conservative `τ > 0` the SBM parallelogram is
a strict subset of the conservative affine DRC region `[-2, 3]`. -/
theorem sbm_strict_subset_general_affineDRC :
    let S : Set ℝ := Set.Icc 1 3
    let lo : ℝ → ℝ := fun y ↦ (y - 2) ^ 2 - 3; let hi : ℝ → ℝ := fun y ↦ 4 - (y - 2) ^ 2
    let affLo : ℝ → ℝ := fun y ↦ -2 + 0 * y; let affHi : ℝ → ℝ := fun y ↦ 3 + 0 * y
    IsConservativeBound affLo affHi lo hi S ∧
      IsConservativeBound (sbmLowerLimit 1 1) (sbmUpperLimit 1 3) lo hi S ∧
      IsScaleBridgingTraj 1 1 3 (fun t ↦ 1 + t / 2) (fun t ↦ 3 / 2 + t / 2) (Set.Icc 0 1) ∧
      ∀ τ : ℝ, 0 < τ → IsConservativeBound (sbmLowerLimit τ 1) (sbmUpperLimit τ 3) lo hi S →
        1 ≤ τ ∧
          {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ Set.Icc (sbmLowerLimit τ 1 p.1) (sbmUpperLimit τ 3 p.1)} ⊂
            {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ Set.Icc (affLo p.1) (affHi p.1)} := by
  intro S lo hi affLo affHi
  have haff : IsConservativeBound affLo affHi lo hi S := isConservativeBound_iff.mpr
    fun y ⟨hy1, hy3⟩ ↦ ⟨by dsimp [affLo, lo]; nlinarith, by dsimp [affHi, hi]; nlinarith⟩
  have hsbm1 : IsConservativeBound (sbmLowerLimit 1 1) (sbmUpperLimit 1 3) lo hi S :=
    isConservativeBound_iff.mpr fun y ⟨hy1, hy3⟩ ↦
      ⟨by simp only [sbmLowerLimit_apply, div_one, lo]; nlinarith,
       by simp only [sbmUpperLimit_apply, div_one, hi]; nlinarith⟩
  have htraj :
      IsScaleBridgingTraj 1 1 3 (fun t ↦ 1 + t / 2) (fun t ↦ 3 / 2 + t / 2) (Set.Icc 0 1) := by
    intro t ⟨ht0, ht1⟩
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const 2)).congr_deriv (by ring)
    exact ⟨hd.differentiableAt, by rw [hd.deriv]; ring, ⟨by linarith, by linarith⟩⟩
  refine ⟨haff, hsbm1, htraj, fun τ hτ hcons ↦ ?_⟩
  have hτ1 : 1 ≤ τ := by
    have h3 := (isConservativeBound_iff.mp hcons 3 ⟨by norm_num, le_rfl⟩).1
    rw [sbmLowerLimit_def, le_div_iff₀ hτ] at h3; dsimp [lo] at h3; linarith
  refine ⟨hτ1, ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · rintro ⟨y, d⟩ ⟨⟨hy1, hy3⟩, hd1, hd2⟩; dsimp only at hy1 hy3 hd1 hd2 ⊢
    rw [sbmLowerLimit_def] at hd1; rw [sbmUpperLimit_def] at hd2
    have hlo2 : -2 ≤ (1 - y) / τ := (le_div_iff₀ hτ).mpr (by nlinarith)
    have hhi2 : (3 - y) / τ ≤ 3 := (div_le_iff₀ hτ).mpr (by nlinarith)
    exact ⟨⟨hy1, hy3⟩, by dsimp [affLo]; linarith, by dsimp [affHi]; linarith⟩
  · intro heq
    have hmem : ((2 : ℝ), (3 : ℝ)) ∈
        {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ Set.Icc (affLo p.1) (affHi p.1)} := by
      simp only [Set.mem_ofPred_eq, S, affLo, affHi, Set.mem_Icc]; norm_num
    rw [← heq] at hmem; have hup : (3 : ℝ) ≤ sbmUpperLimit τ 3 2 := hmem.2.2
    rw [sbmUpperLimit_def, le_div_iff₀ hτ] at hup; linarith

end ScaleBridgingModels

/-! ### Coupled two-production-rate flatness extension (`ms.tex` Section 5, Eqs. `(18)`–`(19)`) -/

section TwoProductionRateExtension

/-- Flat backtransformation `(ψ₁, ψ₂)` of derivative orders `(β, ζ)` for a two-production-rate
nonlinear MIMO process $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, \mathbf{u}, \rho_1, \rho_2)$
(`ms.tex:805`), matching `Dynamics.IsFlatBacktransformationOn`. -/
def IsTwoRateFlatBacktransformationOn {n m : ℕ} (β ζ : ℕ)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → Fin n → ℝ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin 2 → Fin (ζ + 1) → ℝ))) : Prop :=
  ∀ (Y : Fin m → Fin (β + 1) → ℝ) (R : Fin 2 → Fin (ζ + 1) → ℝ), (Y, R) ∈ D →
    DifferentiableAt ℝ (Function.uncurry ψ₁) (fun k ↦ Fin.init (Y k), fun r ↦ Fin.init (R r)) ∧
      fderiv ℝ (Function.uncurry ψ₁) (fun k ↦ Fin.init (Y k), fun r ↦ Fin.init (R r))
          (fun k ↦ Fin.tail (Y k), fun r ↦ Fin.tail (R r)) =
        f (ψ₁ (fun k ↦ Fin.init (Y k)) (fun r ↦ Fin.init (R r))) (ψ₂ Y R) (fun r ↦ R r 0)

theorem isTwoRateFlatBacktransformationOn_def {n m : ℕ} (β ζ : ℕ)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → Fin n → ℝ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin 2 → Fin (ζ + 1) → ℝ))) :
    IsTwoRateFlatBacktransformationOn β ζ f ψ₁ ψ₂ D =
      (∀ (Y : Fin m → Fin (β + 1) → ℝ) (R : Fin 2 → Fin (ζ + 1) → ℝ), (Y, R) ∈ D →
        DifferentiableAt ℝ (Function.uncurry ψ₁) (fun k ↦ Fin.init (Y k), fun r ↦ Fin.init (R r)) ∧
          fderiv ℝ (Function.uncurry ψ₁) (fun k ↦ Fin.init (Y k), fun r ↦ Fin.init (R r))
              (fun k ↦ Fin.tail (Y k), fun r ↦ Fin.tail (R r)) =
            f (ψ₁ (fun k ↦ Fin.init (Y k)) (fun r ↦ Fin.init (R r)))
              (ψ₂ Y R) (fun r ↦ R r 0)) := by rfl

@[simp, grind =] theorem isTwoRateFlatBacktransformationOn_iff {n m β ζ : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → Fin n → ℝ}
    {ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ}
    {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin 2 → Fin (ζ + 1) → ℝ))} :
    IsTwoRateFlatBacktransformationOn β ζ f ψ₁ ψ₂ D ↔
      ∀ (Y : Fin m → Fin (β + 1) → ℝ) (R : Fin 2 → Fin (ζ + 1) → ℝ), (Y, R) ∈ D →
        DifferentiableAt ℝ (Function.uncurry ψ₁) (fun k ↦ Fin.init (Y k), fun r ↦ Fin.init (R r)) ∧
          fderiv ℝ (Function.uncurry ψ₁) (fun k ↦ Fin.init (Y k), fun r ↦ Fin.init (R r))
              (fun k ↦ Fin.tail (Y k), fun r ↦ Fin.tail (R r)) =
            f (ψ₁ (fun k ↦ Fin.init (Y k)) (fun r ↦ Fin.init (R r)))
              (ψ₂ Y R) (fun r ↦ R r 0) := Iff.rfl

/-- State-order Faà di Bruno jet `(ξ_k, ..., ξ_k^{(β-1)})` for `ξ_k = π_k(ρ_{sel(k)})`. -/
noncomputable def twoRateStrategyStateJet {m : ℕ} (β ζ : ℕ) (sel : Fin m → Fin 2)
    (π : Fin m → ℝ → ℝ) (φ : Fin 2 → Fin (max β ζ) → ℝ) (k : Fin m) (i : Fin β) : ℝ :=
  operatingStrategyStateJet β ζ π (φ (sel k)) k i

theorem twoRateStrategyStateJet_def {m : ℕ} (β ζ : ℕ) (sel : Fin m → Fin 2)
    (π : Fin m → ℝ → ℝ) (φ : Fin 2 → Fin (max β ζ) → ℝ) :
    twoRateStrategyStateJet β ζ sel π φ =
      fun k i ↦ operatingStrategyStateJet β ζ π (φ (sel k)) k i := by rfl

@[simp, grind =] theorem twoRateStrategyStateJet_apply {m : ℕ} (β ζ : ℕ) (sel : Fin m → Fin 2)
    (π : Fin m → ℝ → ℝ) (φ : Fin 2 → Fin (max β ζ) → ℝ) (k : Fin m) (i : Fin β) :
    twoRateStrategyStateJet β ζ sel π φ k i =
      operatingStrategyStateJet β ζ π (φ (sel k)) k i := by rfl

/-- Full `γ`-jet `(ξ_k, ..., ξ_k^{(γ)})` of `ξ_k = π_k(ρ_{sel(k)})` from two `δ`-jets (`γ ≤ δ`). -/
noncomputable def twoRateStrategyJet {m : ℕ} (γ δ : ℕ) (hγδ : γ ≤ δ) (sel : Fin m → Fin 2)
    (π : Fin m → ℝ → ℝ) (r : Fin 2 → Fin (δ + 1) → ℝ) (k : Fin m) (i : Fin (γ + 1)) : ℝ :=
  operatingStrategyJet γ δ hγδ π (r (sel k)) k i

theorem twoRateStrategyJet_def {m : ℕ} (γ δ : ℕ) (hγδ : γ ≤ δ) (sel : Fin m → Fin 2)
    (π : Fin m → ℝ → ℝ) (r : Fin 2 → Fin (δ + 1) → ℝ) :
    twoRateStrategyJet γ δ hγδ sel π r =
      fun k i ↦ operatingStrategyJet γ δ hγδ π (r (sel k)) k i := by rfl

@[simp, grind =] theorem twoRateStrategyJet_apply {m : ℕ} (γ δ : ℕ) (hγδ : γ ≤ δ)
    (sel : Fin m → Fin 2) (π : Fin m → ℝ → ℝ) (r : Fin 2 → Fin (δ + 1) → ℝ)
    (k : Fin m) (i : Fin (γ + 1)) :
    twoRateStrategyJet γ δ hγδ sel π r k i =
      operatingStrategyJet γ δ hγδ π (r (sel k)) k i := by rfl

/-- **Two-rate reduced state map** `x = ψ₁(φ₁, φ₂)` depending solely on `φ` (`ms.tex:805–807`). -/
noncomputable def twoRateReducedStateMap {n m : ℕ} (β ζ : ℕ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ)
    (sel : Fin m → Fin 2) (π : Fin m → ℝ → ℝ) (φ : Fin 2 → Fin (max β ζ) → ℝ) : Fin n → ℝ :=
  ψ₁ (twoRateStrategyStateJet β ζ sel π φ)
    (fun r j ↦ φ r ⟨j.1, lt_of_lt_of_le j.2 (le_max_right β ζ)⟩)

theorem twoRateReducedStateMap_def {n m : ℕ} (β ζ : ℕ)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ)
    (sel : Fin m → Fin 2) (π : Fin m → ℝ → ℝ) (φ : Fin 2 → Fin (max β ζ) → ℝ) :
    twoRateReducedStateMap β ζ ψ₁ sel π φ = ψ₁ (twoRateStrategyStateJet β ζ sel π φ)
      (fun r j ↦ φ r ⟨j.1, lt_of_lt_of_le j.2 (le_max_right β ζ)⟩) := by rfl

/-- **Two-rate reduced input map** `u = ψ₂(φ₁, φ₂, ν₁, ν₂)` on `(φ, ν)`. -/
noncomputable def twoRateReducedInputMap {m : ℕ} (β ζ : ℕ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (sel : Fin m → Fin 2) (π : Fin m → ℝ → ℝ)
    (φ : Fin 2 → Fin (max β ζ) → ℝ) (ν : Fin 2 → ℝ) : Fin m → ℝ :=
  ψ₂ (twoRateStrategyJet β (max β ζ) (le_max_left β ζ) sel π (fun r ↦ Fin.snoc (φ r) (ν r)))
    (fun r ↦ Dynamics.jetTrunc (le_max_right β ζ) (Fin.snoc (φ r) (ν r)))

theorem twoRateReducedInputMap_def {m : ℕ} (β ζ : ℕ)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (sel : Fin m → Fin 2) (π : Fin m → ℝ → ℝ) (φ : Fin 2 → Fin (max β ζ) → ℝ) (ν : Fin 2 → ℝ) :
    twoRateReducedInputMap β ζ ψ₂ sel π φ ν =
      ψ₂ (twoRateStrategyJet β (max β ζ) (le_max_left β ζ) sel π (fun r ↦ Fin.snoc (φ r) (ν r)))
        (fun r ↦ Dynamics.jetTrunc (le_max_right β ζ) (Fin.snoc (φ r) (ν r))) := by rfl

/-- **Coupled two-rate dynamic ramping constraints** (`ms.tex:805–812`, Eqs. `(18)`–`(19)`). -/
def IsTwoRateCoupledRamping (δ : ℕ)
    (interMin interMax : Fin 2 → (k : Fin (δ - 1)) → (Fin 2 → Fin (k.1 + 1) → ℝ) → ℝ)
    (ν₁Lo ν₁Hi ν₂Lo ν₂Hi : (Fin 2 → Fin δ → ℝ) → ℝ → ℝ) (ρ ν : Fin 2 → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, (∀ r : Fin 2, ∀ k : Fin δ, DifferentiableAt ℝ (iteratedDeriv k.1 (ρ r)) t) ∧
    (∀ r : Fin 2, iteratedDeriv δ (ρ r) t = ν r t) ∧
    (∀ r : Fin 2, ∀ k : Fin (δ - 1), iteratedDeriv (k.1 + 1) (ρ r) t ∈
      Set.Icc (interMin r k (fun r' ↦ Dynamics.integratorChainState (k.1 + 1) (ρ r') t))
        (interMax r k (fun r' ↦ Dynamics.integratorChainState (k.1 + 1) (ρ r') t))) ∧
    ν 0 t ∈ Set.Icc (ν₁Lo (fun r ↦ rampingStateVec δ (ρ r) t) (ν 1 t))
      (ν₁Hi (fun r ↦ rampingStateVec δ (ρ r) t) (ν 1 t)) ∧
    ν 1 t ∈ Set.Icc (ν₂Lo (fun r ↦ rampingStateVec δ (ρ r) t) (ν 0 t))
      (ν₂Hi (fun r ↦ rampingStateVec δ (ρ r) t) (ν 0 t))

theorem isTwoRateCoupledRamping_def (δ : ℕ)
    (interMin interMax : Fin 2 → (k : Fin (δ - 1)) → (Fin 2 → Fin (k.1 + 1) → ℝ) → ℝ)
    (ν₁Lo ν₁Hi ν₂Lo ν₂Hi : (Fin 2 → Fin δ → ℝ) → ℝ → ℝ) (ρ ν : Fin 2 → ℝ → ℝ) (T : Set ℝ) :
    IsTwoRateCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν T =
      (∀ t ∈ T, (∀ r : Fin 2, ∀ k : Fin δ, DifferentiableAt ℝ (iteratedDeriv k.1 (ρ r)) t) ∧
        (∀ r : Fin 2, iteratedDeriv δ (ρ r) t = ν r t) ∧
        (∀ r : Fin 2, ∀ k : Fin (δ - 1), iteratedDeriv (k.1 + 1) (ρ r) t ∈
          Set.Icc (interMin r k (fun r' ↦ Dynamics.integratorChainState (k.1 + 1) (ρ r') t))
            (interMax r k (fun r' ↦ Dynamics.integratorChainState (k.1 + 1) (ρ r') t))) ∧
        ν 0 t ∈ Set.Icc (ν₁Lo (fun r ↦ rampingStateVec δ (ρ r) t) (ν 1 t))
          (ν₁Hi (fun r ↦ rampingStateVec δ (ρ r) t) (ν 1 t)) ∧
        ν 1 t ∈ Set.Icc (ν₂Lo (fun r ↦ rampingStateVec δ (ρ r) t) (ν 0 t))
          (ν₂Hi (fun r ↦ rampingStateVec δ (ρ r) t) (ν 0 t))) := by rfl

@[simp, grind =] theorem isTwoRateCoupledRamping_iff {δ : ℕ}
    {interMin interMax : Fin 2 → (k : Fin (δ - 1)) → (Fin 2 → Fin (k.1 + 1) → ℝ) → ℝ}
    {ν₁Lo ν₁Hi ν₂Lo ν₂Hi : (Fin 2 → Fin δ → ℝ) → ℝ → ℝ} {ρ ν : Fin 2 → ℝ → ℝ} {T : Set ℝ} :
    IsTwoRateCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν T ↔
      ∀ t ∈ T, (∀ r : Fin 2, ∀ k : Fin δ, DifferentiableAt ℝ (iteratedDeriv k.1 (ρ r)) t) ∧
        (∀ r : Fin 2, iteratedDeriv δ (ρ r) t = ν r t) ∧
        (∀ r : Fin 2, ∀ k : Fin (δ - 1), iteratedDeriv (k.1 + 1) (ρ r) t ∈
          Set.Icc (interMin r k (fun r' ↦ Dynamics.integratorChainState (k.1 + 1) (ρ r') t))
            (interMax r k (fun r' ↦ Dynamics.integratorChainState (k.1 + 1) (ρ r') t))) ∧
        ν 0 t ∈ Set.Icc (ν₁Lo (fun r ↦ rampingStateVec δ (ρ r) t) (ν 1 t))
          (ν₁Hi (fun r ↦ rampingStateVec δ (ρ r) t) (ν 1 t)) ∧
        ν 1 t ∈ Set.Icc (ν₂Lo (fun r ↦ rampingStateVec δ (ρ r) t) (ν 0 t))
          (ν₂Hi (fun r ↦ rampingStateVec δ (ρ r) t) (ν 0 t)) := Iff.rfl

/-- Conservative-bound monotonicity for `IsTwoRateCoupledRamping`. -/
theorem IsTwoRateCoupledRamping.mono_conservative {δ : ℕ}
    {interMin_c interMax_c interMin interMax :
      Fin 2 → (k : Fin (δ - 1)) → (Fin 2 → Fin (k.1 + 1) → ℝ) → ℝ}
    {ν₁Lo_c ν₁Hi_c ν₁Lo ν₁Hi ν₂Lo_c ν₂Hi_c ν₂Lo ν₂Hi : (Fin 2 → Fin δ → ℝ) → ℝ → ℝ}
    {ρ ν : Fin 2 → ℝ → ℝ} {T : Set ℝ}
    (hinter : ∀ r k, IsConservativeBound (interMin_c r k) (interMax_c r k)
      (interMin r k) (interMax r k) Set.univ)
    (hν₁ : IsConservativeBound (fun p : (Fin 2 → Fin δ → ℝ) × ℝ ↦ ν₁Lo_c p.1 p.2)
      (fun p ↦ ν₁Hi_c p.1 p.2) (fun p ↦ ν₁Lo p.1 p.2) (fun p ↦ ν₁Hi p.1 p.2) Set.univ)
    (hν₂ : IsConservativeBound (fun p : (Fin 2 → Fin δ → ℝ) × ℝ ↦ ν₂Lo_c p.1 p.2)
      (fun p ↦ ν₂Hi_c p.1 p.2) (fun p ↦ ν₂Lo p.1 p.2) (fun p ↦ ν₂Hi p.1 p.2) Set.univ)
    (hfeas : IsTwoRateCoupledRamping δ interMin_c interMax_c ν₁Lo_c ν₁Hi_c ν₂Lo_c ν₂Hi_c ρ ν T) :
    IsTwoRateCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν T := by
  intro t ht; obtain ⟨hdiff, hderiv, hint, h1, h2⟩ := hfeas t ht
  let φt : Fin 2 → Fin δ → ℝ := fun r ↦ rampingStateVec δ (ρ r) t
  exact ⟨hdiff, hderiv, fun r k ↦ (hinter r k).subset_Icc (Set.mem_univ _) (hint r k),
    hν₁.subset_Icc (z := (φt, ν 1 t)) (Set.mem_univ _) h1,
    hν₂.subset_Icc (z := (φt, ν 0 t)) (Set.mem_univ _) h2⟩

private lemma differentiableAt_iteratedDeriv_lt {k n : ℕ} {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ n g t) (hk : k < n) : DifferentiableAt ℝ (iteratedDeriv k g) t := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt).comp t
    (hg.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hk))

private lemma hasDerivAt_integratorChainState_of_contDiff {d : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (d : ℕ) g) (t : ℝ) :
    HasDerivAt (Dynamics.integratorChainState d g) (Fin.tail (Dynamics.jetVector d g t)) t := by
  rw [hasDerivAt_pi]; intro i
  simpa only [Dynamics.integratorChainState_apply, Fin.tail, Dynamics.jetVector_apply,
    Fin.val_succ, ← iteratedDeriv_succ] using
      (differentiableAt_iteratedDeriv_lt (hg.contDiffAt (x := t)) i.isLt).hasDerivAt

private lemma init_jetVector_eq_chain {d : ℕ} (g : ℝ → ℝ) (t : ℝ) :
    Fin.init (Dynamics.jetVector d g t) = Dynamics.integratorChainState d g t := by
  ext i; simp [Fin.init, Fin.val_castSucc]

private lemma twoRateStrategyStateJet_eq_integratorChain {m β ζ : ℕ}
    (sel : Fin m → Fin 2) {π : Fin m → ℝ → ℝ} {ρ : Fin 2 → ℝ → ℝ}
    (hπ : ∀ k, ContDiff ℝ (β : ℕ) (π k)) (hρ : ∀ r, ContDiff ℝ (max β ζ : ℕ) (ρ r))
    (t : ℝ) (k : Fin m) :
    twoRateStrategyStateJet β ζ sel π (fun r ↦ rampingStateVec (max β ζ) (ρ r) t) k =
      Dynamics.integratorChainState β (fun τ ↦ π k (ρ (sel k) τ)) t := by
  ext i
  have hiβ : (i.1 : ℕ∞ω) ≤ (β : ℕ∞ω) := Nat.cast_le.mpr (le_of_lt i.2)
  have hiδ : (i.1 : ℕ∞ω) ≤ (max β ζ : ℕ∞ω) :=
    Nat.cast_le.mpr (le_of_lt (lt_of_lt_of_le i.2 (le_max_left β ζ)))
  have hcomp := Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet (x := t) (i := i.1)
    (((hπ k).contDiffAt (x := ρ (sel k) t)).of_le hiβ)
    (((hρ (sel k)).contDiffAt (x := t)).of_le hiδ)
  rw [Dynamics.integratorChainState_apply]; change _ = iteratedDeriv i.1 ((π k) ∘ (ρ (sel k))) t
  rw [hcomp, twoRateStrategyStateJet_apply, operatingStrategyStateJet_apply]; congr 1
  · simp [rampingStateVec_apply]
  · ext j; simp [rampingStateVec_apply]

private lemma twoRateStrategyJet_snoc_eq_jetVector {m β ζ : ℕ}
    (sel : Fin m → Fin 2) {π : Fin m → ℝ → ℝ} {ρ ν : Fin 2 → ℝ → ℝ} {t : ℝ}
    (hπ : ∀ k, ContDiff ℝ (β : ℕ) (π k)) (hρ : ∀ r, ContDiff ℝ (max β ζ : ℕ) (ρ r))
    (hν : ∀ r, iteratedDeriv (max β ζ) (ρ r) t = ν r t) (k : Fin m) :
    twoRateStrategyJet β (max β ζ) (le_max_left β ζ) sel π
        (fun r ↦ Fin.snoc (rampingStateVec (max β ζ) (ρ r) t) (ν r t)) k =
      Dynamics.jetVector β (fun τ ↦ π k (ρ (sel k) τ)) t := by
  have hsnoc : ∀ r, Fin.snoc (rampingStateVec (max β ζ) (ρ r) t) (ν r t) =
      Dynamics.jetVector (max β ζ) (ρ r) t := fun r ↦ by
    ext j; refine Fin.lastCases (by simp [hν r]) (fun l ↦ by simp [Fin.snoc_castSucc]) j
  ext i
  have hiβ : (i.1 : ℕ∞ω) ≤ (β : ℕ∞ω) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)
  have hiδ : (i.1 : ℕ∞ω) ≤ (max β ζ : ℕ∞ω) :=
    Nat.cast_le.mpr (le_trans (Nat.le_of_lt_succ i.2) (le_max_left β ζ))
  have hcomp := Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet (x := t) (i := i.1)
    (((hπ k).contDiffAt (x := ρ (sel k) t)).of_le hiβ)
    (((hρ (sel k)).contDiffAt (x := t)).of_le hiδ)
  rw [Dynamics.jetVector_apply]; change _ = iteratedDeriv i.1 ((π k) ∘ (ρ (sel k))) t
  rw [hcomp, twoRateStrategyJet_apply, operatingStrategyJet_apply, hsnoc (sel k)]; congr 1
  · simp
  · ext j; simp

/-- **Two-production-rate flatness trajectory reconstruction and box-bound soundness
(`ms.tex:805–812`, Eqs. `(18)`–`(19)`)**: any smooth two-rate trajectory `(ρ₁, ρ₂)` satisfying
`IsTwoRateCoupledRamping` along single-variable operating strategies `ξ_k = π_k(ρ_{sel(k)})`
reconstructs an exact controlled ODE solution `(x, u)` satisfying `Dynamics.IsBoxConstrainedOn`. -/
theorem twoRateReducedTraj_solves_ODE_and_boxBounds {n m β ζ : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → Fin n → ℝ}
    {ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ}
    {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin 2 → Fin (ζ + 1) → ℝ))}
    (hflat : IsTwoRateFlatBacktransformationOn β ζ f ψ₁ ψ₂ D)
    {sel : Fin m → Fin 2} {π : Fin m → ℝ → ℝ} {ρ ν : Fin 2 → ℝ → ℝ} {T : Set ℝ}
    {S : Set (Fin 2 → Fin (max β ζ) → ℝ)}
    {interMin interMax : Fin 2 → (k : Fin (max β ζ - 1)) → (Fin 2 → Fin (k.1 + 1) → ℝ) → ℝ}
    {ν₁Lo ν₁Hi ν₂Lo ν₂Hi : (Fin 2 → Fin (max β ζ) → ℝ) → ℝ → ℝ}
    {xLo xHi : Fin n → ℝ} {uLo uHi : Fin m → ℝ}
    (hπ : ∀ k, ContDiff ℝ (β : ℕ) (π k)) (hρ : ∀ r, ContDiff ℝ (max β ζ : ℕ) (ρ r))
    (hD : ∀ t ∈ T, (fun k ↦ Dynamics.jetVector β (fun τ ↦ π k (ρ (sel k) τ)) t,
      fun r ↦ Dynamics.jetVector ζ (ρ r) t) ∈ D)
    (hS : ∀ t ∈ T, (fun r ↦ rampingStateVec (max β ζ) (ρ r) t) ∈ S)
    (hdrc : IsTwoRateCoupledRamping (max β ζ) interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν T)
    (hbox : ∀ (φ : Fin 2 → Fin (max β ζ) → ℝ) (ν₀ : Fin 2 → ℝ), φ ∈ S →
      (∀ r : Fin 2, ∀ k : Fin (max β ζ - 1), φ r ⟨k.1 + 1, by omega⟩ ∈
        Set.Icc (interMin r k (fun r' j ↦ φ r' ⟨j.1, by omega⟩))
          (interMax r k (fun r' j ↦ φ r' ⟨j.1, by omega⟩))) →
      ν₀ 0 ∈ Set.Icc (ν₁Lo φ (ν₀ 1)) (ν₁Hi φ (ν₀ 1)) →
      ν₀ 1 ∈ Set.Icc (ν₂Lo φ (ν₀ 0)) (ν₂Hi φ (ν₀ 0)) →
      (∀ i, twoRateReducedStateMap β ζ ψ₁ sel π φ i ∈ Set.Icc (xLo i) (xHi i)) ∧
      (∀ j, twoRateReducedInputMap β ζ ψ₂ sel π φ ν₀ j ∈ Set.Icc (uLo j) (uHi j))) :
    let x := fun t ↦ twoRateReducedStateMap β ζ ψ₁ sel π
      (fun r ↦ rampingStateVec (max β ζ) (ρ r) t)
    let u := fun t ↦ twoRateReducedInputMap β ζ ψ₂ sel π
      (fun r ↦ rampingStateVec (max β ζ) (ρ r) t) (fun r ↦ ν r t)
    Dynamics.IsControlledODESolOn f x u (fun t r ↦ ρ r t) T ∧
      Dynamics.IsBoxConstrainedOn xLo xHi x T ∧ Dynamics.IsBoxConstrainedOn uLo uHi u T := by
  intro x u; let y : Fin m → ℝ → ℝ := fun k τ ↦ π k (ρ (sel k) τ)
  have hx_eq : x = fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β (y k) t)
      (fun r ↦ Dynamics.integratorChainState ζ (ρ r) t) := by
    ext t i; simp only [x, twoRateReducedStateMap_def]
    have hY := funext (twoRateStrategyStateJet_eq_integratorChain sel hπ hρ t)
    have hR : (fun r (j : Fin ζ) ↦ rampingStateVec (max β ζ) (ρ r) t
        ⟨j.1, lt_of_lt_of_le j.2 (le_max_right β ζ)⟩) =
        fun r ↦ Dynamics.integratorChainState ζ (ρ r) t := by ext r j; simp [rampingStateVec_apply]
    rw [hY, hR]
  have hode : Dynamics.IsControlledODESolOn f x u (fun t r ↦ ρ r t) T := by
    rw [Dynamics.isControlledODESolOn_iff]; intro t ht; obtain ⟨-, hνt, -, -, -⟩ := hdrc t ht
    have hu_t : u t = ψ₂ (fun k ↦ Dynamics.jetVector β (y k) t)
        (fun r ↦ Dynamics.jetVector ζ (ρ r) t) := by
      simp only [u, twoRateReducedInputMap_def]
      have hY := funext (twoRateStrategyJet_snoc_eq_jetVector sel hπ hρ hνt)
      have hR : (fun r ↦ Dynamics.jetTrunc (le_max_right β ζ)
          (Fin.snoc (rampingStateVec (max β ζ) (ρ r) t) (ν r t))) =
          fun r ↦ Dynamics.jetVector ζ (ρ r) t := by
        ext r j
        have hsnoc : Fin.snoc (rampingStateVec (max β ζ) (ρ r) t) (ν r t) =
            Dynamics.jetVector (max β ζ) (ρ r) t := by
          ext q; refine Fin.lastCases (by simp [hνt r]) (fun l ↦ by simp [Fin.snoc_castSucc]) q
        rw [Dynamics.jetTrunc_apply, hsnoc, Dynamics.jetVector_apply, Dynamics.jetVector_apply]
      rw [hY, hR]
    let Y := fun k ↦ Dynamics.jetVector β (y k) t; let R := fun r ↦ Dynamics.jetVector ζ (ρ r) t
    obtain ⟨hdiff, hfderiv⟩ := hflat Y R (hD t ht)
    have hinitY : (fun k ↦ Fin.init (Y k)) = fun k ↦ Dynamics.integratorChainState β (y k) t :=
      funext fun k ↦ init_jetVector_eq_chain (y k) t
    have hinitR : (fun r ↦ Fin.init (R r)) = fun r ↦ Dynamics.integratorChainState ζ (ρ r) t :=
      funext fun r ↦ init_jetVector_eq_chain (ρ r) t
    have hdY : HasDerivAt (fun τ k ↦ Dynamics.integratorChainState β (y k) τ)
        (fun k ↦ Fin.tail (Y k)) t := hasDerivAt_pi.mpr fun k ↦
      hasDerivAt_integratorChainState_of_contDiff
        ((hπ k).comp ((hρ (sel k)).of_le (Nat.cast_le.mpr (le_max_left β ζ)))) t
    have hdR : HasDerivAt (fun τ r ↦ Dynamics.integratorChainState ζ (ρ r) τ)
        (fun r ↦ Fin.tail (R r)) t := hasDerivAt_pi.mpr fun r ↦
      hasDerivAt_integratorChainState_of_contDiff
        ((hρ r).of_le (Nat.cast_le.mpr (le_max_right β ζ))) t
    rw [hx_eq, hu_t]; rw [hinitY, hinitR] at hdiff hfderiv
    have hcomp := (hdiff.hasFDerivAt).comp_hasDerivAt t (hdY.prodMk hdR)
    rw [hfderiv] at hcomp
    simpa only [Function.comp_def, Function.uncurry, R, Dynamics.jetVector_zero_apply] using hcomp
  have hbounds : ∀ t ∈ T,
      (∀ i, x t i ∈ Set.Icc (xLo i) (xHi i)) ∧ (∀ j, u t j ∈ Set.Icc (uLo j) (uHi j)) := by
    intro t ht; obtain ⟨-, -, hint, h1, h2⟩ := hdrc t ht
    refine hbox (fun r ↦ rampingStateVec (max β ζ) (ρ r) t) (fun r ↦ ν r t) (hS t ht)
      (fun r k ↦ ?_) h1 h2
    have hch : (fun r' (j : Fin (k.1 + 1)) ↦
        rampingStateVec (max β ζ) (ρ r') t ⟨j.1, by omega⟩) =
        fun r' ↦ Dynamics.integratorChainState (k.1 + 1) (ρ r') t := by
      ext r' j; simp [rampingStateVec_apply]
    rw [hch, rampingStateVec_apply]; exact hint r k
  exact ⟨hode, Dynamics.isBoxConstrainedOn_iff.mpr fun t ht i ↦ (hbounds t ht).1 i,
    Dynamics.isBoxConstrainedOn_iff.mpr fun t ht j ↦ (hbounds t ht).2 j⟩

/-- Genuine nonlinear 2-rate coupled MIMO instantiation (`n = 3, m = 2, β = 2, ζ = 1, δ = 2`):
`ẋ₀ = u₀`, `ẋ₁ = x₂ + ρ₀ - u₀`, `ẋ₂ = x₀^2 + x₁ * ρ₁ + u₁` driven by smooth quadratic production
trajectories `ρ₀(t) = 1 + t^2 / 2` and `ρ₁(t) = 1 + t + t^2 / 4` on `[0, 1]`. -/
theorem twoRate_coupled_quadratic_solves_ode :
    let f (x : Fin 3 → ℝ) (u ρ : Fin 2 → ℝ) : Fin 3 → ℝ :=
      ![u 0, x 2 + ρ 0 - u 0, x 0 ^ 2 + x 1 * ρ 1 + u 1]
    let ψ₁ (Y : Fin 2 → Fin 2 → ℝ) (R : Fin 2 → Fin 1 → ℝ) : Fin 3 → ℝ :=
      ![Y 0 0, Y 1 0, Y 0 1 + Y 1 1 - R 0 0]
    let ψ₂ (Y : Fin 2 → Fin 3 → ℝ) (R : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
      ![Y 0 1, Y 0 2 + Y 1 2 - R 0 1 - Y 0 0 ^ 2 - Y 1 0 * R 1 0]
    let sel : Fin 2 → Fin 2 := ![0, 1]; let π : Fin 2 → ℝ → ℝ := ![fun r ↦ r, fun r ↦ 2 * r]
    let ρ : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 + t ^ 2 / 2, fun t ↦ 1 + t + t ^ 2 / 4]
    let ν : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1 / 2]
    let interMin (r : Fin 2) (k : Fin 1) (z : Fin 2 → Fin (k.1 + 1) → ℝ) : ℝ :=
      if r = 0 then 0 else (-1 + z 0 0) / 2
    let interMax (r : Fin 2) (k : Fin 1) (z : Fin 2 → Fin (k.1 + 1) → ℝ) : ℝ :=
      if r = 0 then 2 else (3 + z 0 0) / 2
    let q (φ : Fin 2 → Fin 2 → ℝ) : ℝ := φ 0 1 + φ 0 0 ^ 2 + 2 * φ 1 0 ^ 2
    let ν₁Lo (φ : Fin 2 → Fin 2 → ℝ) (ν₂ : ℝ) : ℝ := -25 + q φ - 2 * ν₂
    let ν₁Hi (φ : Fin 2 → Fin 2 → ℝ) (ν₂ : ℝ) : ℝ := 10 + q φ - 2 * ν₂
    let ν₂Lo (φ : Fin 2 → Fin 2 → ℝ) (ν₁ : ℝ) : ℝ := (-25 + q φ - ν₁) / 2
    let ν₂Hi (φ : Fin 2 → Fin 2 → ℝ) (ν₁ : ℝ) : ℝ := (10 + q φ - ν₁) / 2
    let x := fun t ↦ twoRateReducedStateMap 2 1 ψ₁ sel π (fun r ↦ rampingStateVec 2 (ρ r) t)
    let u := fun t ↦ twoRateReducedInputMap 2 1 ψ₂ sel π
      (fun r ↦ rampingStateVec 2 (ρ r) t) (fun r ↦ ν r t)
    IsTwoRateFlatBacktransformationOn 2 1 f ψ₁ ψ₂ Set.univ ∧
      IsTwoRateCoupledRamping 2 interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν (Icc 0 1) ∧
      Dynamics.IsControlledODESolOn f x u (fun t r ↦ ρ r t) (Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, 2, -3] ![3, 6, 5] x (Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![0, -25] ![2, 10] u (Icc 0 1) := by
  intro f ψ₁ ψ₂ sel π ρ ν interMin interMax q ν₁Lo ν₁Hi ν₂Lo ν₂Hi x u
  have hflat : IsTwoRateFlatBacktransformationOn 2 1 f ψ₁ ψ₂ Set.univ := by
    intro Y R _
    let fst := ContinuousLinearMap.fst ℝ (Fin 2 → Fin 2 → ℝ) (Fin 2 → Fin 1 → ℝ)
    let snd := ContinuousLinearMap.snd ℝ (Fin 2 → Fin 2 → ℝ) (Fin 2 → Fin 1 → ℝ)
    let projF (a b : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) b).comp
      ((ContinuousLinearMap.proj (R := ℝ) a).comp fst)
    let r00 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp snd)
    let L : ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi ![projF 0 0, projF 1 0, projF 0 1 + projF 1 1 - r00]
    have hL : Function.uncurry ψ₁ = L := by ext p i; fin_cases i <;> rfl
    rw [hL]; refine ⟨L.differentiableAt, ?_⟩; rw [L.fderiv]; ext i; fin_cases i
    · rfl
    · change Y 1 1 = (Y 0 1 + Y 1 1 - R 0 0) + R 0 0 - Y 0 1; ring
    · change Y 0 2 + Y 1 2 - R 0 1 =
        Y 0 0 ^ 2 + Y 1 0 * R 1 0 + (Y 0 2 + Y 1 2 - R 0 1 - Y 0 0 ^ 2 - Y 1 0 * R 1 0); ring
  have hd0_1 : deriv (ρ 0) = fun t ↦ t := funext fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv
      (by ring)).deriv
  have hd0_2 : ∀ t, iteratedDeriv 2 (ρ 0) t = 1 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd0_1]; exact (hasDerivAt_id' t).deriv
  have hd1_1 : deriv (ρ 1) = fun t ↦ 1 + t / 2 := funext fun t ↦
    ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
      (((hasDerivAt_id' t).pow 2).div_const 4)).congr_deriv (by ring)).deriv
  have hd1_2 : ∀ t, iteratedDeriv 2 (ρ 1) t = 1 / 2 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_1]
    exact (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).div_const 2)).congr_deriv
      (by ring)).deriv
  have hπ : ∀ k : Fin 2, ContDiff ℝ (2 : ℕ) (π k) := fun k ↦ by
    fin_cases k <;> [exact contDiff_id; exact contDiff_const.mul contDiff_id]
  have hρ : ∀ r : Fin 2, ContDiff ℝ (max 2 1 : ℕ) (ρ r) := fun r ↦ by
    fin_cases r
    · exact contDiff_const.add ((contDiff_id.pow 2).div_const 2)
    · exact (contDiff_const.add contDiff_id).add ((contDiff_id.pow 2).div_const 4)
  have hdrc : IsTwoRateCoupledRamping 2 interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν (Icc 0 1) := by
    intro t ⟨ht0, ht1⟩
    have hr0 : 1 ≤ ρ 0 t ∧ ρ 0 t ≤ 3 / 2 := ⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩
    have hr1 : 1 ≤ ρ 1 t ∧ ρ 1 t ≤ 9 / 4 := ⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩
    refine ⟨fun r k ↦ differentiableAt_iteratedDeriv_lt ((hρ r).contDiffAt (x := t)) k.isLt,
      fun r ↦ ?_, fun r k ↦ ?_, ?_, ?_⟩
    · fin_cases r <;> [exact hd0_2 t; exact hd1_2 t]
    · fin_cases k; fin_cases r <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero]
      · rw [iteratedDeriv_one, hd0_1]; simp only [interMin, interMax, ↓reduceIte, Set.mem_Icc]
        exact ⟨ht0, by linarith⟩
      · rw [iteratedDeriv_one, hd1_1]
        simp only [interMin, interMax, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Dynamics.integratorChainState_apply, Fin.val_zero, iteratedDeriv_zero, Set.mem_Icc]
        exact ⟨by linarith [hr0.2], by linarith [hr0.1]⟩
    · simp only [ν, ν₁Lo, ν₁Hi, q, rampingStateVec_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
        iteratedDeriv_zero, iteratedDeriv_one, hd0_1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_Icc]
      change -25 + (t + (ρ 0 t) ^ 2 + 2 * (ρ 1 t) ^ 2) - 2 * (1 / 2) ≤ 1 ∧
        1 ≤ 10 + (t + (ρ 0 t) ^ 2 + 2 * (ρ 1 t) ^ 2) - 2 * (1 / 2)
      exact ⟨by nlinarith [hr0.2, hr1.2], by nlinarith [hr0.1, hr1.1]⟩
    · simp only [ν, ν₂Lo, ν₂Hi, q, rampingStateVec_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
        iteratedDeriv_zero, iteratedDeriv_one, hd0_1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_Icc]
      change (-25 + (t + (ρ 0 t) ^ 2 + 2 * (ρ 1 t) ^ 2) - 1) / 2 ≤ 1 / 2 ∧
        1 / 2 ≤ (10 + (t + (ρ 0 t) ^ 2 + 2 * (ρ 1 t) ^ 2) - 1) / 2
      exact ⟨by nlinarith [hr0.2, hr1.2], by nlinarith [hr0.1, hr1.1]⟩
  let S : Set (Fin 2 → Fin 2 → ℝ) := {φ | φ 0 0 ∈ Icc 1 3 ∧ φ 1 0 ∈ Icc 1 3}
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, (fun r ↦ rampingStateVec 2 (ρ r) t) ∈ S := fun t ⟨_, _⟩ ↦ by
    simp only [S, Set.mem_ofPred_eq, rampingStateVec_apply, Fin.val_zero, iteratedDeriv_zero,
      Set.mem_Icc]
    exact ⟨⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩,
      ⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩⟩
  have hpi0_1 : ∀ a, deriv (π 0) a = 1 := fun a ↦ (hasDerivAt_id' a).deriv
  have hpi0_2 : ∀ a, iteratedDeriv 2 (π 0) a = 0 := fun a ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hpi0_1, deriv_const]
  have hpi1_1 : ∀ a, deriv (π 1) a = 2 := fun a ↦
    (((hasDerivAt_id' a).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
  have hpi1_2 : ∀ a, iteratedDeriv 2 (π 1) a = 0 := fun a ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hpi1_1, deriv_const]
  have hbox : ∀ (φ : Fin 2 → Fin 2 → ℝ) (ν₀ : Fin 2 → ℝ), φ ∈ S →
      (∀ r : Fin 2, ∀ k : Fin 1, φ r ⟨k.1 + 1, by omega⟩ ∈
        Set.Icc (interMin r k (fun r' j ↦ φ r' ⟨j.1, by omega⟩))
          (interMax r k (fun r' j ↦ φ r' ⟨j.1, by omega⟩))) →
      ν₀ 0 ∈ Set.Icc (ν₁Lo φ (ν₀ 1)) (ν₁Hi φ (ν₀ 1)) →
      ν₀ 1 ∈ Set.Icc (ν₂Lo φ (ν₀ 0)) (ν₂Hi φ (ν₀ 0)) →
      (∀ i, twoRateReducedStateMap 2 1 ψ₁ sel π φ i ∈ Set.Icc (![1, 2, -3] i) (![3, 6, 5] i)) ∧
      (∀ j, twoRateReducedInputMap 2 1 ψ₂ sel π φ ν₀ j ∈ Set.Icc (![0, -25] j) (![2, 10] j)) := by
    intro φ ν₀ ⟨hφ0, hφ1⟩ hinter hν1 _
    have hi0 : φ 0 1 ∈ Set.Icc 0 2 := by
      simpa only [interMin, interMax, Fin.val_zero, zero_add, Fin.mk_one, ↓reduceIte]
        using hinter 0 0
    have hi1 : φ 1 1 ∈ Set.Icc ((-1 + φ 0 0) / 2) ((3 + φ 0 0) / 2) := by
      simpa only [interMin, interMax, Fin.isValue, Fin.reduceEq, Fin.val_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte] using hinter 1 0
    have hsj00 : twoRateStrategyStateJet 2 1 sel π φ 0 0 = φ 0 0 := by
      simp [twoRateStrategyStateJet_apply, operatingStrategyStateJet_apply, sel, π]
    have hsj10 : twoRateStrategyStateJet 2 1 sel π φ 1 0 = 2 * φ 1 0 := by
      simp [twoRateStrategyStateJet_apply, operatingStrategyStateJet_apply, sel, π]
    have hsj01 : twoRateStrategyStateJet 2 1 sel π φ 0 1 = φ 0 1 := by
      simp [twoRateStrategyStateJet_apply, operatingStrategyStateJet_apply,
        Dynamics.faaDiBrunoJet_one, Dynamics.jetVector_apply, iteratedDeriv_one, sel, hpi0_1]
    have hsj11 : twoRateStrategyStateJet 2 1 sel π φ 1 1 = 2 * φ 1 1 := by
      simp [twoRateStrategyStateJet_apply, operatingStrategyStateJet_apply,
        Dynamics.faaDiBrunoJet_one, Dynamics.jetVector_apply, iteratedDeriv_one, sel, hpi1_1]
    let J := twoRateStrategyJet 2 (max 2 1) (le_max_left 2 1) sel π (fun r ↦ Fin.snoc (φ r) (ν₀ r))
    have hj00 : J 0 0 = φ 0 0 := by
      simp [J, twoRateStrategyJet_apply, operatingStrategyJet_apply, sel, π, Fin.snoc]; rfl
    have hj10 : J 1 0 = 2 * φ 1 0 := by
      simp [J, twoRateStrategyJet_apply, operatingStrategyJet_apply, sel, π, Fin.snoc]; rfl
    have hj01 : J 0 1 = φ 0 1 := by
      simp [J, twoRateStrategyJet_apply, operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_one,
        Dynamics.jetVector_apply, iteratedDeriv_one, sel, hpi0_1, Fin.snoc]
    have hj02 : J 0 2 = ν₀ 0 := by
      simp [J, twoRateStrategyJet_apply, operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_two,
        Dynamics.jetVector_apply, iteratedDeriv_one, sel, hpi0_1, hpi0_2, Fin.snoc]
    have hj12 : J 1 2 = 2 * ν₀ 1 := by
      simp [J, twoRateStrategyJet_apply, operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_two,
        Dynamics.jetVector_apply, iteratedDeriv_one, sel, hpi1_1, hpi1_2, Fin.snoc]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · simp only [twoRateReducedStateMap_def, ψ₁, hsj00]; exact hφ0
      · simp only [twoRateReducedStateMap_def, ψ₁, hsj10]
        change 2 * φ 1 0 ∈ Set.Icc 2 6; exact ⟨by linarith [hφ1.1], by linarith [hφ1.2]⟩
      · simp only [twoRateReducedStateMap_def, ψ₁, hsj01, hsj11]
        change φ 0 1 + 2 * φ 1 1 - φ 0 0 ∈ Set.Icc (-3) 5
        exact ⟨by linarith [hi0.1, hi1.1], by linarith [hi0.2, hi1.2]⟩
    · fin_cases j
      · rw [twoRateReducedInputMap_def]; change J 0 1 ∈ Set.Icc 0 2; rwa [hj01]
      · rw [twoRateReducedInputMap_def]
        have ht01 : Dynamics.jetTrunc (le_max_right 2 1) (Fin.snoc (φ 0) (ν₀ 0)) 1 = φ 0 1 := by
          simp [Dynamics.jetTrunc_apply, Fin.snoc]
        have ht10 : Dynamics.jetTrunc (le_max_right 2 1) (Fin.snoc (φ 1) (ν₀ 1)) 0 = φ 1 0 := by
          simp [Dynamics.jetTrunc_apply, Fin.snoc]; rfl
        change J 0 2 + J 1 2 - Dynamics.jetTrunc (le_max_right 2 1) (Fin.snoc (φ 0) (ν₀ 0)) 1 -
          J 0 0 ^ 2 - J 1 0 * Dynamics.jetTrunc (le_max_right 2 1) (Fin.snoc (φ 1) (ν₀ 1)) 0 ∈
          Set.Icc (-25) 10
        rw [hj02, hj12, hj00, hj10, ht01, ht10]
        exact ⟨by nlinarith [hν1.1], by nlinarith [hν1.2]⟩
  have hmain := twoRateReducedTraj_solves_ODE_and_boxBounds (β := 2) (ζ := 1)
    hflat hπ hρ (fun _ _ ↦ Set.mem_univ _) hS hdrc hbox
  exact ⟨hflat, hdrc, hmain.1, hmain.2.1, hmain.2.2⟩

/-! ### General bivariate distinct-order extension (`ms.tex` Section 5, Eqs. `(18)`–`(19)`) -/

/-- Exact order-`i` Faà di Bruno polynomial evaluating `d^i/dt^i [g(ρ₀(t), ρ₁(t))]` from
the bivariate rate jets `r : Fin 2 → Fin (i + 1) → ℝ` via Mathlib's `OrderedFinpartition i`. -/
noncomputable def bivariateJetEval (i : ℕ) (g : (Fin 2 → ℝ) → ℝ)
    (r : Fin 2 → Fin (i + 1) → ℝ) : ℝ :=
  ∑ c : OrderedFinpartition i,
    iteratedFDeriv ℝ c.length g (fun q ↦ r q 0)
      (fun j q ↦ r q ⟨c.partSize j, Nat.lt_succ_of_le (c.partSize_le j)⟩)

theorem bivariateJetEval_def (i : ℕ) (g : (Fin 2 → ℝ) → ℝ) (r : Fin 2 → Fin (i + 1) → ℝ) :
    bivariateJetEval i g r =
      ∑ c : OrderedFinpartition i,
        iteratedFDeriv ℝ c.length g (fun q ↦ r q 0)
          (fun j q ↦ r q ⟨c.partSize j, Nat.lt_succ_of_le (c.partSize_le j)⟩) := by rfl

/-- Bivariate state-order Faà di Bruno jet `(ξ_k, ..., ξ_k^{(β-1)})` of a joint operating strategy
`ξ_k(ρ₀, ρ₁) = π_k(ρ₀, ρ₁)` from two distinct-order ramping state vectors `φ r : Fin (δ r) → ℝ`. -/
noncomputable def twoRateGenStrategyStateJet {m : ℕ} (β : ℕ) (δ : Fin 2 → ℕ)
    (hβδ : ∀ r, β ≤ δ r) (π : Fin m → (Fin 2 → ℝ) → ℝ)
    (φ : ∀ r : Fin 2, Fin (δ r) → ℝ) (k : Fin m) (i : Fin β) : ℝ :=
  bivariateJetEval i.1 (π k) fun r j ↦
    φ r ⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) (lt_of_lt_of_le i.2 (hβδ r))⟩

/-- Bivariate full `β`-jet `(ξ_k, ..., ξ_k^{(β)})` of `ξ_k(ρ₀, ρ₁) = π_k(ρ₀, ρ₁)` from two
distinct-order rate jets `rJet r : Fin (δ r + 1) → ℝ`. -/
noncomputable def twoRateGenStrategyJet {m : ℕ} (β : ℕ) (δ : Fin 2 → ℕ)
    (hβδ : ∀ r, β ≤ δ r) (π : Fin m → (Fin 2 → ℝ) → ℝ)
    (rJet : ∀ r : Fin 2, Fin (δ r + 1) → ℝ) (k : Fin m) (i : Fin (β + 1)) : ℝ :=
  bivariateJetEval i.1 (π k) fun r j ↦
    rJet r ⟨j.1, Nat.lt_succ_of_le
      (le_trans (Nat.le_of_lt_succ j.2) (le_trans (Nat.le_of_lt_succ i.2) (hβδ r)))⟩

/-- **General two-rate reduced state map** `x = ψ₁(φ₁, φ₂)` with bivariate operating strategy
`π : Fin m → (Fin 2 → ℝ) → ℝ` and distinct orders `δ : Fin 2 → ℕ`. -/
noncomputable def twoRateGenReducedStateMap {n m : ℕ} (β ζ : ℕ) (δ : Fin 2 → ℕ)
    (hβδ : ∀ r, β ≤ δ r) (hζδ : ∀ r, ζ ≤ δ r)
    (ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ)
    (π : Fin m → (Fin 2 → ℝ) → ℝ) (φ : ∀ r : Fin 2, Fin (δ r) → ℝ) : Fin n → ℝ :=
  ψ₁ (twoRateGenStrategyStateJet β δ hβδ π φ)
    (fun r j ↦ φ r ⟨j.1, lt_of_lt_of_le j.2 (hζδ r)⟩)

/-- **General two-rate reduced input map** `u = ψ₂(φ₁, φ₂, ν₁, ν₂)` with bivariate operating
strategy `π : Fin m → (Fin 2 → ℝ) → ℝ` and distinct orders `δ : Fin 2 → ℕ`. -/
noncomputable def twoRateGenReducedInputMap {m : ℕ} (β ζ : ℕ) (δ : Fin 2 → ℕ)
    (hβδ : ∀ r, β ≤ δ r) (hζδ : ∀ r, ζ ≤ δ r)
    (ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ)
    (π : Fin m → (Fin 2 → ℝ) → ℝ) (φ : ∀ r : Fin 2, Fin (δ r) → ℝ)
    (ν : Fin 2 → ℝ) : Fin m → ℝ :=
  ψ₂ (twoRateGenStrategyJet β δ hβδ π (fun r ↦ Fin.snoc (φ r) (ν r)))
    (fun r ↦ Dynamics.jetTrunc (hζδ r) (Fin.snoc (φ r) (ν r)))

/-- **General coupled two-rate dynamic ramping constraints** with distinct per-rate integrator
orders `δ : Fin 2 → ℕ` (`ms.tex:805–812`, Eqs. `(18)`–`(19)`). -/
def IsTwoRateGenCoupledRamping (δ : Fin 2 → ℕ)
    (interMin interMax : ∀ r : Fin 2, Fin (δ r - 1) → (∀ r', Fin (δ r') → ℝ) → ℝ)
    (ν₁Lo ν₁Hi ν₂Lo ν₂Hi : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ)
    (ρ ν : Fin 2 → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, (∀ r : Fin 2, ∀ k : Fin (δ r), DifferentiableAt ℝ (iteratedDeriv k.1 (ρ r)) t) ∧
    (∀ r : Fin 2, iteratedDeriv (δ r) (ρ r) t = ν r t) ∧
    (∀ r : Fin 2, ∀ k : Fin (δ r - 1), iteratedDeriv (k.1 + 1) (ρ r) t ∈
      Set.Icc (interMin r k (fun r' ↦ rampingStateVec (δ r') (ρ r') t))
        (interMax r k (fun r' ↦ rampingStateVec (δ r') (ρ r') t))) ∧
    ν 0 t ∈ Set.Icc (ν₁Lo (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 1 t))
      (ν₁Hi (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 1 t)) ∧
    ν 1 t ∈ Set.Icc (ν₂Lo (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 0 t))
      (ν₂Hi (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 0 t))

theorem isTwoRateGenCoupledRamping_iff {δ : Fin 2 → ℕ}
    {interMin interMax : ∀ r : Fin 2, Fin (δ r - 1) → (∀ r', Fin (δ r') → ℝ) → ℝ}
    {ν₁Lo ν₁Hi ν₂Lo ν₂Hi : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ}
    {ρ ν : Fin 2 → ℝ → ℝ} {T : Set ℝ} :
    IsTwoRateGenCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν T ↔
      ∀ t ∈ T, (∀ r : Fin 2, ∀ k : Fin (δ r), DifferentiableAt ℝ (iteratedDeriv k.1 (ρ r)) t) ∧
        (∀ r : Fin 2, iteratedDeriv (δ r) (ρ r) t = ν r t) ∧
        (∀ r : Fin 2, ∀ k : Fin (δ r - 1), iteratedDeriv (k.1 + 1) (ρ r) t ∈
          Set.Icc (interMin r k (fun r' ↦ rampingStateVec (δ r') (ρ r') t))
            (interMax r k (fun r' ↦ rampingStateVec (δ r') (ρ r') t))) ∧
        ν 0 t ∈ Set.Icc (ν₁Lo (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 1 t))
          (ν₁Hi (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 1 t)) ∧
        ν 1 t ∈ Set.Icc (ν₂Lo (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 0 t))
          (ν₂Hi (fun r ↦ rampingStateVec (δ r) (ρ r) t) (ν 0 t)) := Iff.rfl

private lemma iteratedDeriv_pi_apply {ι : Type*} [Fintype ι] {ρ : ι → ℝ → ℝ} :
    ∀ {n : ℕ}, (∀ q, ContDiff ℝ (n : ℕ) (ρ q)) →
      ∀ t q, iteratedDeriv n (fun τ q' ↦ ρ q' τ) t q = iteratedDeriv n (ρ q) t
  | 0, _, t, q => by simp [iteratedDeriv_zero]
  | n + 1, hρ, t, q => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hprev : iteratedDeriv n (fun τ q' ↦ ρ q' τ) = fun τ q' ↦ iteratedDeriv n (ρ q') τ := by
      ext τ q'
      exact iteratedDeriv_pi_apply (fun q'' ↦ (hρ q'').of_le (Nat.cast_le.mpr (Nat.le_succ n)))
        τ q'
    rw [hprev, deriv_pi (fun q' ↦
      differentiableAt_iteratedDeriv_lt ((hρ q').contDiffAt (x := t)) (Nat.lt_succ_self n))]

private lemma bivariateJetEval_eq_iteratedDeriv {i : ℕ} {g : (Fin 2 → ℝ) → ℝ}
    {ρ : Fin 2 → ℝ → ℝ} {t : ℝ}
    (hg : ContDiff ℝ (i : ℕ) g) (hρ : ∀ q, ContDiff ℝ (i : ℕ) (ρ q)) :
    bivariateJetEval i g (fun q j ↦ iteratedDeriv j.1 (ρ q) t) =
      iteratedDeriv i (fun τ ↦ g (fun q ↦ ρ q τ)) t := by
  have hf : ContDiffAt ℝ (i : ℕ∞ω) (fun τ q ↦ ρ q τ) t :=
    (contDiff_pi.mpr hρ).contDiffAt
  have hcomp := iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n := (i : ℕ∞ω))
    (hg.contDiffAt (x := fun q ↦ ρ q t)) hf le_rfl
  change _ = iteratedDeriv i (g ∘ fun τ q ↦ ρ q τ) t
  rw [hcomp, bivariateJetEval]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h0 : (fun q ↦ iteratedDeriv (0 : Fin (i + 1)).1 (ρ q) t) = fun q ↦ ρ q t := by
    ext q; simp [iteratedDeriv_zero]
  rw [h0]; congr 1; ext j q
  exact (iteratedDeriv_pi_apply (fun q' ↦
    (hρ q').of_le (Nat.cast_le.mpr (c.partSize_le j))) t q).symm

private lemma bivariateJetEval_eq_poly_iteratedDeriv {i : ℕ} {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ (i : ℕ) g) (r : Fin 2 → Fin (i + 1) → ℝ) :
    bivariateJetEval i g r =
      iteratedDeriv i (fun τ ↦ g fun q ↦
        ∑ j : Fin (i + 1), (r q j / (j.1.factorial : ℝ)) * τ ^ j.1) 0 := by
  let p : Fin 2 → ℝ → ℝ := fun q τ ↦
    ∑ j : Fin (i + 1), (r q j / (j.1.factorial : ℝ)) * τ ^ j.1
  have hp_cd : ∀ q, ContDiff ℝ (i : ℕ) (p q) := fun q ↦ by fun_prop
  have hp_deriv : ∀ q (j : Fin (i + 1)), iteratedDeriv j.1 (p q) 0 = r q j := fun q j ↦ by
    have hf_cd : ∀ k ∈ (Finset.univ : Finset (Fin (i + 1))),
        ContDiffAt ℝ (j.1 : ℕ∞ω) (fun τ : ℝ ↦ (r q k / (k.1.factorial : ℝ)) * τ ^ k.1) 0 :=
      fun k _ ↦ by fun_prop
    have hsum : iteratedDeriv j.1 (p q) 0 =
        ∑ k : Fin (i + 1), iteratedDeriv j.1
          (fun τ : ℝ ↦ (r q k / (k.1.factorial : ℝ)) * τ ^ k.1) 0 := by
      simpa only [p, Finset.sum_fn] using iteratedDeriv_sum hf_cd
    rw [hsum, Finset.sum_eq_single j]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp only [↓reduceIte]
      have hfac : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)
      field_simp [hfac]
    · intro k _ hkj
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
        ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.val_ne_of_ne hkj.symm) (not_not.mpr heq)),
        Nat.cast_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hr_eq : (fun q (j : Fin (i + 1)) ↦ iteratedDeriv j.1 (p q) 0) = r := by
    ext q j; exact hp_deriv q j
  have hev := bivariateJetEval_eq_iteratedDeriv (i := i) hg hp_cd (t := 0)
  rwa [hr_eq] at hev

private lemma twoRateGenStrategyStateJet_eq_integratorChain {m β : ℕ} (δ : Fin 2 → ℕ)
    (hβδ : ∀ r, β ≤ δ r) {π : Fin m → (Fin 2 → ℝ) → ℝ} {ρ : Fin 2 → ℝ → ℝ}
    (hπ : ∀ k, ContDiff ℝ (β : ℕ) (π k)) (hρ : ∀ r, ContDiff ℝ (δ r : ℕ) (ρ r))
    (t : ℝ) (k : Fin m) :
    twoRateGenStrategyStateJet β δ hβδ π (fun r ↦ rampingStateVec (δ r) (ρ r) t) k =
      Dynamics.integratorChainState β (fun τ ↦ π k (fun r ↦ ρ r τ)) t := by
  ext i
  have hiβ : (i.1 : ℕ∞ω) ≤ (β : ℕ∞ω) := Nat.cast_le.mpr (le_of_lt i.2)
  have hev := bivariateJetEval_eq_iteratedDeriv (i := i.1) ((hπ k).of_le hiβ)
    (fun r ↦ (hρ r).of_le (Nat.cast_le.mpr (le_of_lt (lt_of_lt_of_le i.2 (hβδ r))))) (t := t)
  rw [Dynamics.integratorChainState_apply, ← hev, twoRateGenStrategyStateJet]
  congr 1; ext r j; simp [rampingStateVec_apply]

private lemma twoRateGenStrategyJet_snoc_eq_jetVector {m β : ℕ} (δ : Fin 2 → ℕ)
    (hβδ : ∀ r, β ≤ δ r) {π : Fin m → (Fin 2 → ℝ) → ℝ} {ρ ν : Fin 2 → ℝ → ℝ} {t : ℝ}
    (hπ : ∀ k, ContDiff ℝ (β : ℕ) (π k)) (hρ : ∀ r, ContDiff ℝ (δ r : ℕ) (ρ r))
    (hν : ∀ r, iteratedDeriv (δ r) (ρ r) t = ν r t) (k : Fin m) :
    twoRateGenStrategyJet β δ hβδ π
        (fun r ↦ Fin.snoc (rampingStateVec (δ r) (ρ r) t) (ν r t)) k =
      Dynamics.jetVector β (fun τ ↦ π k (fun r ↦ ρ r τ)) t := by
  have hsnoc : ∀ r, Fin.snoc (rampingStateVec (δ r) (ρ r) t) (ν r t) =
      Dynamics.jetVector (δ r) (ρ r) t := fun r ↦ by
    ext j; refine Fin.lastCases (by simp [hν r]) (fun l ↦ by simp [Fin.snoc_castSucc]) j
  ext i
  have hiβ : (i.1 : ℕ∞ω) ≤ (β : ℕ∞ω) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)
  have hev := bivariateJetEval_eq_iteratedDeriv (i := i.1) ((hπ k).of_le hiβ)
    (fun r ↦ (hρ r).of_le (Nat.cast_le.mpr (le_trans (Nat.le_of_lt_succ i.2) (hβδ r)))) (t := t)
  rw [Dynamics.jetVector_apply, ← hev, twoRateGenStrategyJet]
  congr 1; ext r j; rw [hsnoc r, Dynamics.jetVector_apply]

/-- **General two-production-rate flatness trajectory reconstruction and box-bound soundness
(`ms.tex:804–812`, Eqs. `(18)`–`(19)`)**: any smooth two-rate trajectory `(ρ₁, ρ₂)` with
distinct per-rate integrator orders `δ : Fin 2 → ℕ` satisfying `IsTwoRateGenCoupledRamping` along
genuinely bivariate operating strategies `ξ_k = π_k(ρ₁, ρ₂)` reconstructs an exact controlled ODE
solution `(x, u)` satisfying `Dynamics.IsBoxConstrainedOn`. -/
theorem twoRateGenReducedTraj_solves_ODE_and_boxBounds {n m β ζ : ℕ} (δ : Fin 2 → ℕ)
    (hβδ : ∀ r, β ≤ δ r) (hζδ : ∀ r, ζ ≤ δ r)
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin 2 → ℝ) → Fin n → ℝ}
    {ψ₁ : (Fin m → Fin β → ℝ) → (Fin 2 → Fin ζ → ℝ) → Fin n → ℝ}
    {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin 2 → Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    {D : Set ((Fin m → Fin (β + 1) → ℝ) × (Fin 2 → Fin (ζ + 1) → ℝ))}
    (hflat : IsTwoRateFlatBacktransformationOn β ζ f ψ₁ ψ₂ D)
    {π : Fin m → (Fin 2 → ℝ) → ℝ} {ρ ν : Fin 2 → ℝ → ℝ} {T : Set ℝ}
    {S : Set (∀ r : Fin 2, Fin (δ r) → ℝ)}
    {interMin interMax : ∀ r : Fin 2, Fin (δ r - 1) → (∀ r', Fin (δ r') → ℝ) → ℝ}
    {ν₁Lo ν₁Hi ν₂Lo ν₂Hi : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ}
    {xLo xHi : Fin n → ℝ} {uLo uHi : Fin m → ℝ}
    (hπ : ∀ k, ContDiff ℝ (β : ℕ) (π k)) (hρ : ∀ r, ContDiff ℝ (δ r : ℕ) (ρ r))
    (hD : ∀ t ∈ T, (fun k ↦ Dynamics.jetVector β (fun τ ↦ π k (fun r ↦ ρ r τ)) t,
      fun r ↦ Dynamics.jetVector ζ (ρ r) t) ∈ D)
    (hS : ∀ t ∈ T, (fun r ↦ rampingStateVec (δ r) (ρ r) t) ∈ S)
    (hdrc : IsTwoRateGenCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν T)
    (hbox : ∀ (φ : ∀ r : Fin 2, Fin (δ r) → ℝ) (ν₀ : Fin 2 → ℝ), φ ∈ S →
      (∀ r : Fin 2, ∀ k : Fin (δ r - 1), φ r ⟨k.1 + 1, by omega⟩ ∈
        Set.Icc (interMin r k φ) (interMax r k φ)) →
      ν₀ 0 ∈ Set.Icc (ν₁Lo φ (ν₀ 1)) (ν₁Hi φ (ν₀ 1)) →
      ν₀ 1 ∈ Set.Icc (ν₂Lo φ (ν₀ 0)) (ν₂Hi φ (ν₀ 0)) →
      (∀ i, twoRateGenReducedStateMap β ζ δ hβδ hζδ ψ₁ π φ i ∈ Set.Icc (xLo i) (xHi i)) ∧
      (∀ j, twoRateGenReducedInputMap β ζ δ hβδ hζδ ψ₂ π φ ν₀ j ∈ Set.Icc (uLo j) (uHi j))) :
    let x := fun t ↦ twoRateGenReducedStateMap β ζ δ hβδ hζδ ψ₁ π
      (fun r ↦ rampingStateVec (δ r) (ρ r) t)
    let u := fun t ↦ twoRateGenReducedInputMap β ζ δ hβδ hζδ ψ₂ π
      (fun r ↦ rampingStateVec (δ r) (ρ r) t) (fun r ↦ ν r t)
    Dynamics.IsControlledODESolOn f x u (fun t r ↦ ρ r t) T ∧
      Dynamics.IsBoxConstrainedOn xLo xHi x T ∧ Dynamics.IsBoxConstrainedOn uLo uHi u T := by
  intro x u; let y : Fin m → ℝ → ℝ := fun k τ ↦ π k (fun r ↦ ρ r τ)
  have hx_eq : x = fun t ↦ ψ₁ (fun k ↦ Dynamics.integratorChainState β (y k) t)
      (fun r ↦ Dynamics.integratorChainState ζ (ρ r) t) := by
    ext t i; simp only [x, twoRateGenReducedStateMap]
    have hY := funext (twoRateGenStrategyStateJet_eq_integratorChain δ hβδ hπ hρ t)
    have hR : (fun r (j : Fin ζ) ↦ rampingStateVec (δ r) (ρ r) t
        ⟨j.1, lt_of_lt_of_le j.2 (hζδ r)⟩) =
        fun r ↦ Dynamics.integratorChainState ζ (ρ r) t := by ext r j; simp [rampingStateVec_apply]
    rw [hY, hR]
  have hode : Dynamics.IsControlledODESolOn f x u (fun t r ↦ ρ r t) T := by
    rw [Dynamics.isControlledODESolOn_iff]; intro t ht; obtain ⟨-, hνt, -, -, -⟩ := hdrc t ht
    have hu_t : u t = ψ₂ (fun k ↦ Dynamics.jetVector β (y k) t)
        (fun r ↦ Dynamics.jetVector ζ (ρ r) t) := by
      simp only [u, twoRateGenReducedInputMap]
      have hY := funext (twoRateGenStrategyJet_snoc_eq_jetVector δ hβδ hπ hρ hνt)
      have hR : (fun r ↦ Dynamics.jetTrunc (hζδ r)
          (Fin.snoc (rampingStateVec (δ r) (ρ r) t) (ν r t))) =
          fun r ↦ Dynamics.jetVector ζ (ρ r) t := by
        ext r j
        have hsnoc : Fin.snoc (rampingStateVec (δ r) (ρ r) t) (ν r t) =
            Dynamics.jetVector (δ r) (ρ r) t := by
          ext q; refine Fin.lastCases (by simp [hνt r]) (fun l ↦ by simp [Fin.snoc_castSucc]) q
        rw [Dynamics.jetTrunc_apply, hsnoc, Dynamics.jetVector_apply, Dynamics.jetVector_apply]
      rw [hY, hR]
    let Y := fun k ↦ Dynamics.jetVector β (y k) t; let R := fun r ↦ Dynamics.jetVector ζ (ρ r) t
    obtain ⟨hdiff, hfderiv⟩ := hflat Y R (hD t ht)
    have hinitY : (fun k ↦ Fin.init (Y k)) = fun k ↦ Dynamics.integratorChainState β (y k) t :=
      funext fun k ↦ init_jetVector_eq_chain (y k) t
    have hinitR : (fun r ↦ Fin.init (R r)) = fun r ↦ Dynamics.integratorChainState ζ (ρ r) t :=
      funext fun r ↦ init_jetVector_eq_chain (ρ r) t
    have hdY : HasDerivAt (fun τ k ↦ Dynamics.integratorChainState β (y k) τ)
        (fun k ↦ Fin.tail (Y k)) t := hasDerivAt_pi.mpr fun k ↦
      hasDerivAt_integratorChainState_of_contDiff
        ((hπ k).comp (contDiff_pi.mpr fun r ↦ (hρ r).of_le (Nat.cast_le.mpr (hβδ r)))) t
    have hdR : HasDerivAt (fun τ r ↦ Dynamics.integratorChainState ζ (ρ r) τ)
        (fun r ↦ Fin.tail (R r)) t := hasDerivAt_pi.mpr fun r ↦
      hasDerivAt_integratorChainState_of_contDiff
        ((hρ r).of_le (Nat.cast_le.mpr (hζδ r))) t
    rw [hx_eq, hu_t]; rw [hinitY, hinitR] at hdiff hfderiv
    have hcomp := (hdiff.hasFDerivAt).comp_hasDerivAt t (hdY.prodMk hdR)
    rw [hfderiv] at hcomp
    simpa only [Function.comp_def, Function.uncurry, R, Dynamics.jetVector_zero_apply] using hcomp
  have hbounds : ∀ t ∈ T,
      (∀ i, x t i ∈ Set.Icc (xLo i) (xHi i)) ∧ (∀ j, u t j ∈ Set.Icc (uLo j) (uHi j)) := by
    intro t ht; obtain ⟨-, -, hint, h1, h2⟩ := hdrc t ht
    refine hbox (fun r ↦ rampingStateVec (δ r) (ρ r) t) (fun r ↦ ν r t) (hS t ht)
      (fun r k ↦ by simpa [rampingStateVec_apply] using hint r k) h1 h2
  exact ⟨hode, Dynamics.isBoxConstrainedOn_iff.mpr fun t ht i ↦ (hbounds t ht).1 i,
    Dynamics.isBoxConstrainedOn_iff.mpr fun t ht j ↦ (hbounds t ht).2 j⟩

private lemma twoRateEx_isFlat :
    IsTwoRateFlatBacktransformationOn 2 1
      (fun (x : Fin 3 → ℝ) (u ρ : Fin 2 → ℝ) ↦ ![u 0, x 2 + ρ 0 - u 0, x 0 ^ 2 + x 1 * ρ 1 + u 1])
      (fun (Y : Fin 2 → Fin 2 → ℝ) (R : Fin 2 → Fin 1 → ℝ) ↦
        ![Y 0 0, Y 1 0, Y 0 1 + Y 1 1 - R 0 0])
      (fun (Y : Fin 2 → Fin 3 → ℝ) (R : Fin 2 → Fin 2 → ℝ) ↦
        ![Y 0 1, Y 0 2 + Y 1 2 - R 0 1 - Y 0 0 ^ 2 - Y 1 0 * R 1 0]) Set.univ := by
  intro Y R _
  let fst := ContinuousLinearMap.fst ℝ (Fin 2 → Fin 2 → ℝ) (Fin 2 → Fin 1 → ℝ)
  let snd := ContinuousLinearMap.snd ℝ (Fin 2 → Fin 2 → ℝ) (Fin 2 → Fin 1 → ℝ)
  let projF (a b : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) b).comp
    ((ContinuousLinearMap.proj (R := ℝ) a).comp fst)
  let r00 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp snd)
  let L : ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 1 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![projF 0 0, projF 1 0, projF 0 1 + projF 1 1 - r00]
  have hL : Function.uncurry (fun (Y : Fin 2 → Fin 2 → ℝ) (R : Fin 2 → Fin 1 → ℝ) ↦
      ![Y 0 0, Y 1 0, Y 0 1 + Y 1 1 - R 0 0]) = L := by ext p i; fin_cases i <;> rfl
  rw [hL]; refine ⟨L.differentiableAt, ?_⟩; rw [L.fderiv]; ext i; fin_cases i
  · rfl
  · change Y 1 1 = (Y 0 1 + Y 1 1 - R 0 0) + R 0 0 - Y 0 1; ring
  · change Y 0 2 + Y 1 2 - R 0 1 =
      Y 0 0 ^ 2 + Y 1 0 * R 1 0 + (Y 0 2 + Y 1 2 - R 0 1 - Y 0 0 ^ 2 - Y 1 0 * R 1 0); ring

private lemma twoRateEx_hpi :
    let π : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun r ↦ r 0 * r 1, fun r ↦ r 0 + 2 * r 1]
    ∀ k : Fin 2, ContDiff ℝ (2 : ℕ) (π k) := fun k ↦ by
  have hp (q : Fin 2) : ContDiff ℝ (2 : ℕ) (fun r : Fin 2 → ℝ ↦ r q) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) q).contDiff
  fin_cases k
  · exact (hp 0).mul (hp 1)
  · exact (hp 0).add (contDiff_const.mul (hp 1))

private lemma twoRateEx_hbj0_0 (r : Fin 2 → Fin 1 → ℝ) :
    bivariateJetEval 0 (fun q : Fin 2 → ℝ ↦ q 0 * q 1) r = r 0 0 * r 1 0 := by
  have hcd : ContDiff ℝ (0 : ℕ) (fun q : Fin 2 → ℝ ↦ q 0 * q 1) :=
    (twoRateEx_hpi 0).of_le (by norm_num)
  rw [bivariateJetEval_eq_poly_iteratedDeriv hcd]; simp [iteratedDeriv_zero]

private lemma twoRateEx_hbj1_0 (r : Fin 2 → Fin 1 → ℝ) :
    bivariateJetEval 0 (fun q : Fin 2 → ℝ ↦ q 0 + 2 * q 1) r = r 0 0 + 2 * r 1 0 := by
  have hcd : ContDiff ℝ (0 : ℕ) (fun q : Fin 2 → ℝ ↦ q 0 + 2 * q 1) :=
    (twoRateEx_hpi 1).of_le (by norm_num)
  rw [bivariateJetEval_eq_poly_iteratedDeriv hcd]; simp [iteratedDeriv_zero]

private lemma twoRateEx_hbj0_1 (r : Fin 2 → Fin 2 → ℝ) :
    bivariateJetEval 1 (fun q : Fin 2 → ℝ ↦ q 0 * q 1) r = r 0 1 * r 1 0 + r 0 0 * r 1 1 := by
  have hcd : ContDiff ℝ (1 : ℕ) (fun q : Fin 2 → ℝ ↦ q 0 * q 1) :=
    (twoRateEx_hpi 0).of_le (by norm_num)
  rw [bivariateJetEval_eq_poly_iteratedDeriv hcd, iteratedDeriv_one]
  have hd : HasDerivAt (fun τ : ℝ ↦ (r 0 0 + r 0 1 * τ) * (r 1 0 + r 1 1 * τ))
      (r 0 1 * r 1 0 + r 0 0 * r 1 1) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) (r 0 0)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (r 0 1))
    have h1 := (hasDerivAt_const (0 : ℝ) (r 1 0)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (r 1 1))
    simpa using (h0.fun_mul h1).congr_deriv (by ring)
  simpa [Fin.sum_univ_two] using hd.deriv

private lemma twoRateEx_hbj1_1 (r : Fin 2 → Fin 2 → ℝ) :
    bivariateJetEval 1 (fun q : Fin 2 → ℝ ↦ q 0 + 2 * q 1) r = r 0 1 + 2 * r 1 1 := by
  have hcd : ContDiff ℝ (1 : ℕ) (fun q : Fin 2 → ℝ ↦ q 0 + 2 * q 1) :=
    (twoRateEx_hpi 1).of_le (by norm_num)
  rw [bivariateJetEval_eq_poly_iteratedDeriv hcd, iteratedDeriv_one]
  have hd : HasDerivAt (fun τ : ℝ ↦ (r 0 0 + r 0 1 * τ) + 2 * (r 1 0 + r 1 1 * τ))
      (r 0 1 + 2 * r 1 1) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) (r 0 0)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (r 0 1))
    have h1 := (hasDerivAt_const (0 : ℝ) (r 1 0)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (r 1 1))
    simpa using (h0.fun_add (h1.const_mul 2)).congr_deriv (by ring)
  simpa [Fin.sum_univ_two] using hd.deriv

private lemma twoRateEx_hbj0_2 (r : Fin 2 → Fin 3 → ℝ) :
    bivariateJetEval 2 (fun q : Fin 2 → ℝ ↦ q 0 * q 1) r =
      r 0 2 * r 1 0 + 2 * r 0 1 * r 1 1 + r 0 0 * r 1 2 := by
  have hcd : ContDiff ℝ (2 : ℕ) (fun q : Fin 2 → ℝ ↦ q 0 * q 1) := twoRateEx_hpi 0
  rw [bivariateJetEval_eq_poly_iteratedDeriv hcd, iteratedDeriv_succ, iteratedDeriv_one]
  let q₀ (τ : ℝ) := r 0 0 + r 0 1 * τ + r 0 2 / 2 * τ ^ 2
  let q₁ (τ : ℝ) := r 1 0 + r 1 1 * τ + r 1 2 / 2 * τ ^ 2
  have hsum_eq : (fun τ ↦ (fun q : Fin 2 → ℝ ↦ q 0 * q 1) fun q ↦
      ∑ j : Fin 3, (r q j / (j.1.factorial : ℝ)) * τ ^ j.1) = fun τ ↦ q₀ τ * q₁ τ := by
    ext τ; simp [Fin.sum_univ_three, Nat.factorial, q₀, q₁]
  have hd1 : deriv (fun τ ↦ q₀ τ * q₁ τ) = fun τ ↦
      (r 0 1 + r 0 2 * τ) * q₁ τ + q₀ τ * (r 1 1 + r 1 2 * τ) := funext fun τ ↦ by
    have hq0 : HasDerivAt q₀ (r 0 1 + r 0 2 * τ) τ :=
      (((hasDerivAt_const τ (r 0 0)).fun_add ((hasDerivAt_id' τ).const_mul (r 0 1))).fun_add
        (((hasDerivAt_id' τ).fun_pow 2).const_mul (r 0 2 / 2))).congr_deriv (by ring)
    have hq1 : HasDerivAt q₁ (r 1 1 + r 1 2 * τ) τ :=
      (((hasDerivAt_const τ (r 1 0)).fun_add ((hasDerivAt_id' τ).const_mul (r 1 1))).fun_add
        (((hasDerivAt_id' τ).fun_pow 2).const_mul (r 1 2 / 2))).congr_deriv (by ring)
    exact ((hq0.fun_mul hq1).congr_deriv (by ring)).deriv
  have hd2 : HasDerivAt (fun τ ↦ (r 0 1 + r 0 2 * τ) * q₁ τ + q₀ τ * (r 1 1 + r 1 2 * τ))
      (r 0 2 * r 1 0 + 2 * r 0 1 * r 1 1 + r 0 0 * r 1 2) 0 := by
    have hq0 : HasDerivAt q₀ (r 0 1) 0 :=
      (((hasDerivAt_const (0 : ℝ) (r 0 0)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).const_mul (r 0 1))).fun_add
        (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul (r 0 2 / 2))).congr_deriv (by ring)
    have hq1 : HasDerivAt q₁ (r 1 1) 0 :=
      (((hasDerivAt_const (0 : ℝ) (r 1 0)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).const_mul (r 1 1))).fun_add
        (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul (r 1 2 / 2))).congr_deriv (by ring)
    have hl := ((hasDerivAt_const (0 : ℝ) (r 0 1)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (r 0 2))).fun_mul hq1
    have hr := hq0.fun_mul ((hasDerivAt_const (0 : ℝ) (r 1 1)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (r 1 2)))
    exact (hl.fun_add hr).congr_deriv (by simp [q₀, q₁]; ring)
  rw [hsum_eq, hd1]; exact hd2.deriv

private lemma twoRateEx_hbj1_2 (r : Fin 2 → Fin 3 → ℝ) :
    bivariateJetEval 2 (fun q : Fin 2 → ℝ ↦ q 0 + 2 * q 1) r = r 0 2 + 2 * r 1 2 := by
  have hcd : ContDiff ℝ (2 : ℕ) (fun q : Fin 2 → ℝ ↦ q 0 + 2 * q 1) := twoRateEx_hpi 1
  rw [bivariateJetEval_eq_poly_iteratedDeriv hcd, iteratedDeriv_succ, iteratedDeriv_one]
  let q₀ (τ : ℝ) := r 0 0 + r 0 1 * τ + r 0 2 / 2 * τ ^ 2
  let q₁ (τ : ℝ) := r 1 0 + r 1 1 * τ + r 1 2 / 2 * τ ^ 2
  have hsum_eq : (fun τ ↦ (fun q : Fin 2 → ℝ ↦ q 0 + 2 * q 1) fun q ↦
      ∑ j : Fin 3, (r q j / (j.1.factorial : ℝ)) * τ ^ j.1) = fun τ ↦ q₀ τ + 2 * q₁ τ := by
    ext τ; simp [Fin.sum_univ_three, Nat.factorial, q₀, q₁]
  have hd1 : deriv (fun τ ↦ q₀ τ + 2 * q₁ τ) = fun τ ↦
      (r 0 1 + r 0 2 * τ) + 2 * (r 1 1 + r 1 2 * τ) := funext fun τ ↦ by
    have hq0 : HasDerivAt q₀ (r 0 1 + r 0 2 * τ) τ :=
      (((hasDerivAt_const τ (r 0 0)).fun_add ((hasDerivAt_id' τ).const_mul (r 0 1))).fun_add
        (((hasDerivAt_id' τ).fun_pow 2).const_mul (r 0 2 / 2))).congr_deriv (by ring)
    have hq1 : HasDerivAt q₁ (r 1 1 + r 1 2 * τ) τ :=
      (((hasDerivAt_const τ (r 1 0)).fun_add ((hasDerivAt_id' τ).const_mul (r 1 1))).fun_add
        (((hasDerivAt_id' τ).fun_pow 2).const_mul (r 1 2 / 2))).congr_deriv (by ring)
    exact ((hq0.fun_add (hq1.const_mul 2)).congr_deriv (by ring)).deriv
  have hd2 : HasDerivAt (fun τ ↦ (r 0 1 + r 0 2 * τ) + 2 * (r 1 1 + r 1 2 * τ))
      (r 0 2 + 2 * r 1 2) 0 :=
    (((hasDerivAt_const (0 : ℝ) (r 0 1)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (r 0 2))).fun_add
      (((hasDerivAt_const (0 : ℝ) (r 1 1)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).const_mul (r 1 2))).const_mul 2)).congr_deriv (by ring)
  rw [hsum_eq, hd1]; exact hd2.deriv

/-- **Genuine bivariate operating-strategy and distinct-order instantiation** (`β = 2, ζ = 1`,
`δ = ![3, 2]` with `δ 0 ≠ δ 1`, `ξ₀ = ρ₀ * ρ₁`, `ξ₁ = ρ₀ + 2 * ρ₁`): reconstructs an exact
controlled ODE solution and box constraints via `twoRateGenReducedTraj_solves_ODE_and_boxBounds`. -/
theorem twoRate_bivariate_distinctOrders_solves_ode :
    let f (x : Fin 3 → ℝ) (u ρ : Fin 2 → ℝ) : Fin 3 → ℝ :=
      ![u 0, x 2 + ρ 0 - u 0, x 0 ^ 2 + x 1 * ρ 1 + u 1]
    let ψ₁ (Y : Fin 2 → Fin 2 → ℝ) (R : Fin 2 → Fin 1 → ℝ) : Fin 3 → ℝ :=
      ![Y 0 0, Y 1 0, Y 0 1 + Y 1 1 - R 0 0]
    let ψ₂ (Y : Fin 2 → Fin 3 → ℝ) (R : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
      ![Y 0 1, Y 0 2 + Y 1 2 - R 0 1 - Y 0 0 ^ 2 - Y 1 0 * R 1 0]
    let δ : Fin 2 → ℕ := ![3, 2]
    let hβδ : ∀ r, 2 ≤ δ r := fun | 0 => by decide | 1 => by decide
    let hζδ : ∀ r, 1 ≤ δ r := fun | 0 => by decide | 1 => by decide
    let π : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun r ↦ r 0 * r 1, fun r ↦ r 0 + 2 * r 1]
    let ρ : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 + t ^ 2 / 2, fun t ↦ 1 + t]
    let ν : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun _ ↦ 0]
    let x := fun t ↦ twoRateGenReducedStateMap 2 1 δ hβδ hζδ ψ₁ π
      (fun r ↦ rampingStateVec (δ r) (ρ r) t)
    let u := fun t ↦ twoRateGenReducedInputMap 2 1 δ hβδ hζδ ψ₂ π
      (fun r ↦ rampingStateVec (δ r) (ρ r) t) (fun r ↦ ν r t)
    δ 0 ≠ δ 1 ∧ IsTwoRateFlatBacktransformationOn 2 1 f ψ₁ ψ₂ Set.univ ∧
      Dynamics.IsControlledODESolOn f x u (fun t r ↦ ρ r t) (Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, 3, 2] ![3, 6, 8] x (Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, -21] ![5, 6] u (Icc 0 1) := by
  intro f ψ₁ ψ₂ δ hβδ hζδ π ρ ν x u
  have hflat : IsTwoRateFlatBacktransformationOn 2 1 f ψ₁ ψ₂ Set.univ := twoRateEx_isFlat
  have hπ : ∀ k : Fin 2, ContDiff ℝ (2 : ℕ) (π k) := twoRateEx_hpi
  have hρ : ∀ r : Fin 2, ContDiff ℝ (δ r : ℕ) (ρ r) := fun r ↦ by
    fin_cases r
    · exact contDiff_const.add ((contDiff_id.pow 2).div_const 2)
    · exact contDiff_const.add contDiff_id
  have hd0_1 : deriv (ρ 0) = fun t ↦ t := funext fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv
      (by ring)).deriv
  have hd0_2 : iteratedDeriv 2 (ρ 0) = fun _ ↦ 1 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd0_1]; exact (hasDerivAt_id' t).deriv
  have hd0_3 : iteratedDeriv 3 (ρ 0) = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd0_2]; exact deriv_const _ _
  have hd1_1 : deriv (ρ 1) = fun _ ↦ 1 := funext fun t ↦ by simp [ρ]
  have hd1_2 : iteratedDeriv 2 (ρ 1) = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_1]; exact deriv_const _ _
  let interMin : ∀ r : Fin 2, Fin (δ r - 1) → (∀ r', Fin (δ r') → ℝ) → ℝ := fun
    | 0, ⟨0, _⟩, _ => 0 | 0, ⟨1, _⟩, _ => 1 | 1, ⟨0, _⟩, _ => 1
  let interMax : ∀ r : Fin 2, Fin (δ r - 1) → (∀ r', Fin (δ r') → ℝ) → ℝ := fun
    | 0, ⟨0, _⟩, _ => 1 | 0, ⟨1, _⟩, _ => 1 | 1, ⟨0, _⟩, _ => 1
  let ν₁Lo : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun _ _ ↦ -1
  let ν₁Hi : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun _ _ ↦ 1
  let ν₂Lo : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun _ _ ↦ -1
  let ν₂Hi : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun _ _ ↦ 1
  have hdrc : IsTwoRateGenCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν (Icc 0 1) := by
    intro t ⟨ht0, ht1⟩
    refine ⟨fun r k ↦ differentiableAt_iteratedDeriv_lt ((hρ r).contDiffAt (x := t)) k.isLt,
      fun r ↦ ?_, fun r k ↦ ?_, ?_, ?_⟩
    · fin_cases r <;> [exact congrFun hd0_3 t; exact congrFun hd1_2 t]
    · fin_cases r
      · fin_cases k
        · change iteratedDeriv 1 (ρ 0) t ∈ Set.Icc 0 1
          rw [iteratedDeriv_one, hd0_1]; exact ⟨ht0, ht1⟩
        · change iteratedDeriv 2 (ρ 0) t ∈ Set.Icc 1 1; rw [hd0_2]; simp
      · fin_cases k
        · change iteratedDeriv 1 (ρ 1) t ∈ Set.Icc 1 1; rw [iteratedDeriv_one, hd1_1]; simp
    · simp [ν, ν₁Lo, ν₁Hi]
    · simp [ν, ν₂Lo, ν₂Hi]
  have hd0 : δ 0 = 3 := rfl
  have hd1 : δ 1 = 2 := rfl
  let S : Set (∀ r : Fin 2, Fin (δ r) → ℝ) :=
    {φ | φ 0 ⟨0, by simp [hd0]⟩ ∈ Icc 1 (3 / 2) ∧ φ 1 ⟨0, by simp [hd1]⟩ ∈ Icc 1 2}
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, (fun r ↦ rampingStateVec (δ r) (ρ r) t) ∈ S := fun t ⟨_, _⟩ ↦ by
    simp only [S, Set.mem_ofPred_eq, rampingStateVec_apply, iteratedDeriv_zero, Set.mem_Icc]
    exact ⟨⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩,
      ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩⟩
  have hbox : ∀ (φ : ∀ r : Fin 2, Fin (δ r) → ℝ) (ν₀ : Fin 2 → ℝ), φ ∈ S →
      (∀ r : Fin 2, ∀ k : Fin (δ r - 1), φ r ⟨k.1 + 1, by omega⟩ ∈
        Set.Icc (interMin r k φ) (interMax r k φ)) →
      ν₀ 0 ∈ Set.Icc (ν₁Lo φ (ν₀ 1)) (ν₁Hi φ (ν₀ 1)) →
      ν₀ 1 ∈ Set.Icc (ν₂Lo φ (ν₀ 0)) (ν₂Hi φ (ν₀ 0)) →
      (∀ i, twoRateGenReducedStateMap 2 1 δ hβδ hζδ ψ₁ π φ i ∈
        Set.Icc (![1, 3, 2] i) (![3, 6, 8] i)) ∧
      (∀ j, twoRateGenReducedInputMap 2 1 δ hβδ hζδ ψ₂ π φ ν₀ j ∈
        Set.Icc (![1, -21] j) (![5, 6] j)) := by
    intro φ ν₀ ⟨hφ0, hφ1⟩ hinter hν1 hν2
    set a0 := φ 0 ⟨0, by simp [hd0]⟩; set a1 := φ 0 ⟨1, by simp [hd0]⟩
    set a2 := φ 0 ⟨2, by simp [hd0]⟩
    set b0 := φ 1 ⟨0, by simp [hd1]⟩; set b1 := φ 1 ⟨1, by simp [hd1]⟩
    have h01 : a1 ∈ Set.Icc 0 1 := hinter 0 ⟨0, by simp [hd0]⟩
    have h02 : a2 ∈ Set.Icc 1 1 := hinter 0 ⟨1, by simp [hd0]⟩
    have h11 : b1 ∈ Set.Icc 1 1 := hinter 1 ⟨0, by simp [hd1]⟩
    rw [Set.mem_Icc] at hφ0 hφ1 h01 h02 h11
    have h02_eq : a2 = 1 := le_antisymm h02.2 h02.1
    have h11_eq : b1 = 1 := le_antisymm h11.2 h11.1
    have hν2_b : -1 ≤ ν₀ 1 ∧ ν₀ 1 ≤ 1 := hν2
    have hsj00 : twoRateGenStrategyStateJet 2 δ hβδ π φ 0 0 = a0 * b0 := by
      change bivariateJetEval 0 (π 0) _ = _; erw [twoRateEx_hbj0_0]; rfl
    have hsj10 : twoRateGenStrategyStateJet 2 δ hβδ π φ 1 0 = a0 + 2 * b0 := by
      change bivariateJetEval 0 (π 1) _ = _; erw [twoRateEx_hbj1_0]; rfl
    have hsj01 : twoRateGenStrategyStateJet 2 δ hβδ π φ 0 1 = a1 * b0 + a0 * b1 := by
      change bivariateJetEval 1 (π 0) _ = _; erw [twoRateEx_hbj0_1]; rfl
    have hsj11 : twoRateGenStrategyStateJet 2 δ hβδ π φ 1 1 = a1 + 2 * b1 := by
      change bivariateJetEval 1 (π 1) _ = _; erw [twoRateEx_hbj1_1]; rfl
    let rJet : ∀ r : Fin 2, Fin (δ r + 1) → ℝ := fun r ↦ Fin.snoc (φ r) (ν₀ r)
    have hr12 : rJet 1 ⟨2, by simp [hd1]⟩ = ν₀ 1 := by
      dsimp [rJet]
      trans Fin.snoc (α := fun _ ↦ ℝ) (φ 1) (ν₀ 1) ⟨δ 1, Nat.lt_succ_self (δ 1)⟩
      · simp [hd1]
      · exact Fin.snoc_last _ _
    have hj00 : twoRateGenStrategyJet 2 δ hβδ π rJet 0 0 = a0 * b0 := by
      change bivariateJetEval 0 (π 0) _ = _; erw [twoRateEx_hbj0_0]; rfl
    have hj10 : twoRateGenStrategyJet 2 δ hβδ π rJet 1 0 = a0 + 2 * b0 := by
      change bivariateJetEval 0 (π 1) _ = _; erw [twoRateEx_hbj1_0]; rfl
    have hj01 : twoRateGenStrategyJet 2 δ hβδ π rJet 0 1 = a1 * b0 + a0 * b1 := by
      change bivariateJetEval 1 (π 0) _ = _; erw [twoRateEx_hbj0_1]; rfl
    have hj02 : twoRateGenStrategyJet 2 δ hβδ π rJet 0 2 =
        a2 * b0 + 2 * a1 * b1 + a0 * ν₀ 1 := by
      change bivariateJetEval 2 (π 0) _ = _; erw [twoRateEx_hbj0_2]
      change rJet 0 ⟨2, _⟩ * rJet 1 ⟨0, _⟩ + 2 * rJet 0 ⟨1, _⟩ * rJet 1 ⟨1, _⟩ +
        rJet 0 ⟨0, _⟩ * rJet 1 ⟨2, _⟩ = _
      rw [hr12]; rfl
    have hj12 : twoRateGenStrategyJet 2 δ hβδ π rJet 1 2 = a2 + 2 * ν₀ 1 := by
      change bivariateJetEval 2 (π 1) _ = _; erw [twoRateEx_hbj1_2]
      change rJet 0 ⟨2, _⟩ + 2 * rJet 1 ⟨2, _⟩ = _
      rw [hr12]; rfl
    have hab_lo : 1 ≤ a0 * b0 := by nlinarith only [hφ0.1, hφ1.1]
    have hab_hi : a0 * b0 ≤ 3 := by nlinarith only [hφ0.1, hφ0.2, hφ1.1, hφ1.2]
    have ha1b_lo : 0 ≤ a1 * b0 := by nlinarith only [h01.1, hφ1.1]
    have ha1b_hi : a1 * b0 ≤ 2 := by nlinarith only [h01.1, h01.2, hφ1.1, hφ1.2]
    have hab2_lo : 1 ≤ (a0 * b0) ^ 2 := by nlinarith only [hab_lo]
    have hab2_hi : (a0 * b0) ^ 2 ≤ 9 := by nlinarith only [hab_lo, hab_hi]
    have hb_lo : -6 ≤ b0 - 2 * b0 ^ 2 := by nlinarith only [hφ1.1, hφ1.2]
    have hb_hi : b0 - 2 * b0 ^ 2 ≤ -1 := by nlinarith only [hφ1.1, hφ1.2]
    have han_lo : -(3 / 2 : ℝ) ≤ a0 * ν₀ 1 := by nlinarith only [hφ0.1, hφ0.2, hν2_b.1, hν2_b.2]
    have han_hi : a0 * ν₀ 1 ≤ 3 / 2 := by nlinarith only [hφ0.1, hφ0.2, hν2_b.1, hν2_b.2]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · change twoRateGenStrategyStateJet 2 δ hβδ π φ 0 0 ∈ Set.Icc 1 3
        rw [hsj00, Set.mem_Icc]; exact ⟨hab_lo, hab_hi⟩
      · change twoRateGenStrategyStateJet 2 δ hβδ π φ 1 0 ∈ Set.Icc 3 6
        rw [hsj10, Set.mem_Icc]
        exact ⟨by linarith only [hφ0.1, hφ1.1], by linarith only [hφ0.2, hφ1.2]⟩
      · change twoRateGenStrategyStateJet 2 δ hβδ π φ 0 1 +
            twoRateGenStrategyStateJet 2 δ hβδ π φ 1 1 - a0 ∈ Set.Icc 2 8
        rw [hsj01, hsj11, h11_eq, Set.mem_Icc]
        exact ⟨by linarith only [ha1b_lo, h01.1], by linarith only [ha1b_hi, h01.2]⟩
    · fin_cases j
      · change twoRateGenStrategyJet 2 δ hβδ π rJet 0 1 ∈ Set.Icc 1 5
        rw [hj01, h11_eq, Set.mem_Icc]
        exact ⟨by linarith only [ha1b_lo, hφ0.1], by linarith only [ha1b_hi, hφ0.2]⟩
      · change twoRateGenStrategyJet 2 δ hβδ π rJet 0 2 +
            twoRateGenStrategyJet 2 δ hβδ π rJet 1 2 -
            Dynamics.jetTrunc (hζδ 0) (rJet 0) 1 -
            (twoRateGenStrategyJet 2 δ hβδ π rJet 0 0) ^ 2 -
            twoRateGenStrategyJet 2 δ hβδ π rJet 1 0 *
            Dynamics.jetTrunc (hζδ 1) (rJet 1) 0 ∈ Set.Icc (-21) 6
        have ht01 : Dynamics.jetTrunc (hζδ 0) (rJet 0) 1 = a1 := by
          rw [Dynamics.jetTrunc_apply]; rfl
        have ht10 : Dynamics.jetTrunc (hζδ 1) (rJet 1) 0 = b0 := by
          rw [Dynamics.jetTrunc_apply]; rfl
        rw [hj02, hj12, hj00, hj10, ht01, ht10, h02_eq, h11_eq, Set.mem_Icc]
        have heq : 1 * b0 + 2 * a1 * 1 + a0 * ν₀ 1 + (1 + 2 * ν₀ 1) - a1 - (a0 * b0) ^ 2 -
            (a0 + 2 * b0) * b0 =
            (b0 - 2 * b0 ^ 2) + a1 + a0 * ν₀ 1 + 1 + 2 * ν₀ 1 - (a0 * b0) ^ 2 - a0 * b0 := by
          ring
        rw [heq]
        exact ⟨by linarith only [hb_lo, h01.1, han_lo, hν2_b.1, hab2_hi, hab_hi],
          by linarith only [hb_hi, h01.2, han_hi, hν2_b.2, hab2_lo, hab_lo]⟩
  have hmain := twoRateGenReducedTraj_solves_ODE_and_boxBounds δ hβδ hζδ hflat hπ hρ
    (fun _ _ ↦ Set.mem_univ _) hS hdrc hbox
  exact ⟨by simp [hd0, hd1], hflat, hmain.1, hmain.2.1, hmain.2.2⟩

/-- **Joint-hypothesis witness for `IsTwoRateGenCoupledRamping` and
`twoRateGenReducedTraj_solves_ODE_and_boxBounds`** (`δ = ![3, 2]`, genuinely coupled `interMin`/
`interMax` and `(ν₁Lo, ν₁Hi, ν₂Lo, ν₂Hi)` depending on both rates' states and top derivatives). -/
theorem twoRateGenCoupledRamping_distinctOrders_example :
    let δ : Fin 2 → ℕ := ![3, 2]
    let f (x : Fin 3 → ℝ) (u ρ : Fin 2 → ℝ) : Fin 3 → ℝ :=
      ![u 0, x 2 + ρ 0 - u 0, x 0 ^ 2 + x 1 * ρ 1 + u 1]
    let hβδ : ∀ r, 2 ≤ δ r := fun | 0 => by decide | 1 => by decide
    let ψ₁ (Y : Fin 2 → Fin 2 → ℝ) (R : Fin 2 → Fin 1 → ℝ) : Fin 3 → ℝ :=
      ![Y 0 0, Y 1 0, Y 0 1 + Y 1 1 - R 0 0]
    let hζδ : ∀ r, 1 ≤ δ r := fun | 0 => by decide | 1 => by decide
    let ψ₂ (Y : Fin 2 → Fin 3 → ℝ) (R : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
      ![Y 0 1, Y 0 2 + Y 1 2 - R 0 1 - Y 0 0 ^ 2 - Y 1 0 * R 1 0]
    let π : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun r ↦ r 0 * r 1, fun r ↦ r 0 + 2 * r 1]
    let ρ : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 + t ^ 2 / 2, fun t ↦ 1 + t]
    let ν : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun _ ↦ 0]
    let interMin : ∀ r : Fin 2, Fin (δ r - 1) → (∀ r', Fin (δ r') → ℝ) → ℝ := fun
      | 0, ⟨0, _⟩, z => z 1 ⟨0, by decide⟩ - 1
      | 0, ⟨1, _⟩, _ => 1
      | 1, ⟨0, _⟩, z => z 0 ⟨0, by decide⟩ - 1 / 2
    let interMax : ∀ r : Fin 2, Fin (δ r - 1) → (∀ r', Fin (δ r') → ℝ) → ℝ := fun
      | 0, ⟨0, _⟩, z => z 1 ⟨0, by decide⟩
      | 0, ⟨1, _⟩, _ => 1
      | 1, ⟨0, _⟩, z => z 0 ⟨0, by decide⟩
    let ν₁Lo : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun φ ν₂ ↦ ν₂ / 2 - φ 0 ⟨0, by decide⟩
    let ν₁Hi : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun φ ν₂ ↦ ν₂ / 2 + φ 0 ⟨0, by decide⟩
    let ν₂Lo : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun φ ν₁ ↦ ν₁ / 2 - φ 1 ⟨0, by decide⟩
    let ν₂Hi : (∀ r, Fin (δ r) → ℝ) → ℝ → ℝ := fun φ ν₁ ↦ ν₁ / 2 + φ 1 ⟨0, by decide⟩
    let S : Set (∀ r : Fin 2, Fin (δ r) → ℝ) :=
      {φ | φ 0 ⟨0, by decide⟩ ∈ Icc 1 (3 / 2) ∧ φ 1 ⟨0, by decide⟩ ∈ Icc 1 2}
    let x := fun t ↦ twoRateGenReducedStateMap 2 1 δ hβδ hζδ ψ₁ π
      (fun r ↦ rampingStateVec (δ r) (ρ r) t)
    let u := fun t ↦ twoRateGenReducedInputMap 2 1 δ hβδ hζδ ψ₂ π
      (fun r ↦ rampingStateVec (δ r) (ρ r) t) (fun r ↦ ν r t)
    δ 0 ≠ δ 1 ∧ IsTwoRateFlatBacktransformationOn 2 1 f ψ₁ ψ₂ Set.univ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (fun r ↦ rampingStateVec (δ r) (ρ r) t) ∈ S) ∧
      IsTwoRateGenCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν (Icc 0 1) ∧
      (∀ (φ : ∀ r : Fin 2, Fin (δ r) → ℝ) (ν₀ : Fin 2 → ℝ), φ ∈ S →
        (∀ r : Fin 2, ∀ k : Fin (δ r - 1), φ r ⟨k.1 + 1, by omega⟩ ∈
          Set.Icc (interMin r k φ) (interMax r k φ)) →
        ν₀ 0 ∈ Set.Icc (ν₁Lo φ (ν₀ 1)) (ν₁Hi φ (ν₀ 1)) →
        ν₀ 1 ∈ Set.Icc (ν₂Lo φ (ν₀ 0)) (ν₂Hi φ (ν₀ 0)) →
        (∀ i, twoRateGenReducedStateMap 2 1 δ hβδ hζδ ψ₁ π φ i ∈
          Set.Icc (![1, 3, 0] i) (![3, 6, 11] i)) ∧
        (∀ j, twoRateGenReducedInputMap 2 1 δ hβδ hζδ ψ₂ π φ ν₀ j ∈
          Set.Icc (![0, -35] j) (![7, 20] j))) ∧
      Dynamics.IsControlledODESolOn f x u (fun t r ↦ ρ r t) (Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![1, 3, 0] ![3, 6, 11] x (Icc 0 1) ∧
      Dynamics.IsBoxConstrainedOn ![0, -35] ![7, 20] u (Icc 0 1) := by
  intro δ f hβδ ψ₁ hζδ ψ₂ π ρ ν interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi S x u
  have hflat : IsTwoRateFlatBacktransformationOn 2 1 f ψ₁ ψ₂ Set.univ := twoRateEx_isFlat
  have hπ : ∀ k : Fin 2, ContDiff ℝ (2 : ℕ) (π k) := twoRateEx_hpi
  have hρ : ∀ r : Fin 2, ContDiff ℝ (δ r : ℕ) (ρ r) := fun r ↦ by
    fin_cases r
    · exact contDiff_const.add ((contDiff_id.pow 2).div_const 2)
    · exact contDiff_const.add contDiff_id
  have hd0_1 : deriv (ρ 0) = fun t ↦ t := funext fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv
      (by ring)).deriv
  have hd0_2 : iteratedDeriv 2 (ρ 0) = fun _ ↦ 1 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd0_1]; exact (hasDerivAt_id' t).deriv
  have hd0_3 : iteratedDeriv 3 (ρ 0) = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd0_2]; exact deriv_const _ _
  have hd1_1 : deriv (ρ 1) = fun _ ↦ 1 := funext fun t ↦ by simp [ρ]
  have hd1_2 : iteratedDeriv 2 (ρ 1) = fun _ ↦ 0 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_1]; exact deriv_const _ _
  have hdrc : IsTwoRateGenCoupledRamping δ interMin interMax ν₁Lo ν₁Hi ν₂Lo ν₂Hi ρ ν (Icc 0 1) := by
    intro t ⟨ht0, ht1⟩
    refine ⟨fun r k ↦ differentiableAt_iteratedDeriv_lt ((hρ r).contDiffAt (x := t)) k.isLt,
      fun r ↦ ?_, fun r k ↦ ?_, ?_, ?_⟩
    · fin_cases r <;> [exact congrFun hd0_3 t; exact congrFun hd1_2 t]
    · fin_cases r
      · fin_cases k
        · change iteratedDeriv 1 (ρ 0) t ∈
            Set.Icc (rampingStateVec 2 (ρ 1) t 0 - 1) (rampingStateVec 2 (ρ 1) t 0)
          rw [iteratedDeriv_one, hd0_1]
          simp only [rampingStateVec_apply, Fin.val_zero, iteratedDeriv_zero, Set.mem_Icc]
          dsimp [ρ]; constructor <;> linarith
        · change iteratedDeriv 2 (ρ 0) t ∈ Set.Icc 1 1; rw [hd0_2]; simp
      · fin_cases k
        · change iteratedDeriv 1 (ρ 1) t ∈
            Set.Icc (rampingStateVec 3 (ρ 0) t 0 - 1 / 2) (rampingStateVec 3 (ρ 0) t 0)
          rw [iteratedDeriv_one, hd1_1]
          simp only [rampingStateVec_apply, Fin.val_zero, iteratedDeriv_zero, Set.mem_Icc]
          dsimp [ρ]; constructor <;> nlinarith
    · simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one, ν₁Lo, ν₁Hi, Set.mem_Icc,
        rampingStateVec_apply, iteratedDeriv_zero]
      dsimp [ρ]; constructor <;> nlinarith
    · simp only [ν, Matrix.cons_val_one, Matrix.cons_val_zero, ν₂Lo, ν₂Hi, Set.mem_Icc,
        rampingStateVec_apply, iteratedDeriv_zero]
      dsimp [ρ]; constructor <;> linarith
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, (fun r ↦ rampingStateVec (δ r) (ρ r) t) ∈ S := fun t ⟨_, _⟩ ↦ by
    simp only [S, Set.mem_ofPred_eq, rampingStateVec_apply, iteratedDeriv_zero, Set.mem_Icc]
    exact ⟨⟨by dsimp [ρ]; nlinarith, by dsimp [ρ]; nlinarith⟩,
      ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩⟩
  have hbox : ∀ (φ : ∀ r : Fin 2, Fin (δ r) → ℝ) (ν₀ : Fin 2 → ℝ), φ ∈ S →
      (∀ r : Fin 2, ∀ k : Fin (δ r - 1), φ r ⟨k.1 + 1, by omega⟩ ∈
        Set.Icc (interMin r k φ) (interMax r k φ)) →
      ν₀ 0 ∈ Set.Icc (ν₁Lo φ (ν₀ 1)) (ν₁Hi φ (ν₀ 1)) →
      ν₀ 1 ∈ Set.Icc (ν₂Lo φ (ν₀ 0)) (ν₂Hi φ (ν₀ 0)) →
      (∀ i, twoRateGenReducedStateMap 2 1 δ hβδ hζδ ψ₁ π φ i ∈
        Set.Icc (![1, 3, 0] i) (![3, 6, 11] i)) ∧
      (∀ j, twoRateGenReducedInputMap 2 1 δ hβδ hζδ ψ₂ π φ ν₀ j ∈
        Set.Icc (![0, -35] j) (![7, 20] j)) := by
    intro φ ν₀ ⟨hφ0, hφ1⟩ hinter hν1 hν2
    set a0 := φ 0 ⟨0, by decide⟩; set a1 := φ 0 ⟨1, by decide⟩; set a2 := φ 0 ⟨2, by decide⟩
    set b0 := φ 1 ⟨0, by decide⟩; set b1 := φ 1 ⟨1, by decide⟩
    have h01 : a1 ∈ Set.Icc (b0 - 1) b0 := hinter 0 ⟨0, by decide⟩
    have h02 : a2 ∈ Set.Icc 1 1 := hinter 0 ⟨1, by decide⟩
    have h11 : b1 ∈ Set.Icc (a0 - 1 / 2) a0 := hinter 1 ⟨0, by decide⟩
    rw [Set.mem_Icc] at hφ0 hφ1 h01 h02 h11
    have h02_eq : a2 = 1 := le_antisymm h02.2 h02.1
    have h11_lo : (1 / 2 : ℝ) ≤ b1 := by linarith only [h11.1, hφ0.1]
    have h11_hi : b1 ≤ 3 / 2 := by linarith only [h11.2, hφ0.2]
    have ha1_lo : 0 ≤ a1 := by linarith only [h01.1, hφ1.1]
    have ha1_hi : a1 ≤ 2 := by linarith only [h01.2, hφ1.2]
    have hν2_b : -4 ≤ ν₀ 1 ∧ ν₀ 1 ≤ 4 := by
      dsimp only [ν₁Lo, ν₁Hi, ν₂Lo, ν₂Hi, Set.mem_Icc] at hν1 hν2
      exact ⟨by linarith only [hν1.1, hν2.1, hφ0.2, hφ1.2],
        by linarith only [hν1.2, hν2.2, hφ0.2, hφ1.2]⟩
    have hsj00 : twoRateGenStrategyStateJet 2 δ hβδ π φ 0 0 = a0 * b0 := by
      change bivariateJetEval 0 (π 0) _ = _; erw [twoRateEx_hbj0_0]; rfl
    have hsj10 : twoRateGenStrategyStateJet 2 δ hβδ π φ 1 0 = a0 + 2 * b0 := by
      change bivariateJetEval 0 (π 1) _ = _; erw [twoRateEx_hbj1_0]; rfl
    have hsj01 : twoRateGenStrategyStateJet 2 δ hβδ π φ 0 1 = a1 * b0 + a0 * b1 := by
      change bivariateJetEval 1 (π 0) _ = _; erw [twoRateEx_hbj0_1]; rfl
    have hsj11 : twoRateGenStrategyStateJet 2 δ hβδ π φ 1 1 = a1 + 2 * b1 := by
      change bivariateJetEval 1 (π 1) _ = _; erw [twoRateEx_hbj1_1]; rfl
    let rJet : ∀ r : Fin 2, Fin (δ r + 1) → ℝ := fun r ↦ Fin.snoc (φ r) (ν₀ r)
    have hr12 : rJet 1 ⟨2, by decide⟩ = ν₀ 1 := by
      dsimp [rJet]
      trans Fin.snoc (α := fun _ ↦ ℝ) (φ 1) (ν₀ 1) ⟨δ 1, Nat.lt_succ_self (δ 1)⟩
      · rfl
      · exact Fin.snoc_last _ _
    have hj00 : twoRateGenStrategyJet 2 δ hβδ π rJet 0 0 = a0 * b0 := by
      change bivariateJetEval 0 (π 0) _ = _; erw [twoRateEx_hbj0_0]; rfl
    have hj10 : twoRateGenStrategyJet 2 δ hβδ π rJet 1 0 = a0 + 2 * b0 := by
      change bivariateJetEval 0 (π 1) _ = _; erw [twoRateEx_hbj1_0]; rfl
    have hj01 : twoRateGenStrategyJet 2 δ hβδ π rJet 0 1 = a1 * b0 + a0 * b1 := by
      change bivariateJetEval 1 (π 0) _ = _; erw [twoRateEx_hbj0_1]; rfl
    have hj02 : twoRateGenStrategyJet 2 δ hβδ π rJet 0 2 =
        a2 * b0 + 2 * a1 * b1 + a0 * ν₀ 1 := by
      change bivariateJetEval 2 (π 0) _ = _; erw [twoRateEx_hbj0_2]
      change rJet 0 ⟨2, _⟩ * rJet 1 ⟨0, _⟩ + 2 * rJet 0 ⟨1, _⟩ * rJet 1 ⟨1, _⟩ +
        rJet 0 ⟨0, _⟩ * rJet 1 ⟨2, _⟩ = _
      rw [hr12]; rfl
    have hj12 : twoRateGenStrategyJet 2 δ hβδ π rJet 1 2 = a2 + 2 * ν₀ 1 := by
      change bivariateJetEval 2 (π 1) _ = _; erw [twoRateEx_hbj1_2]
      change rJet 0 ⟨2, _⟩ + 2 * rJet 1 ⟨2, _⟩ = _
      rw [hr12]; rfl
    have hab_lo : 1 ≤ a0 * b0 := by nlinarith only [hφ0.1, hφ1.1]
    have hab_hi : a0 * b0 ≤ 3 := by nlinarith only [hφ0.1, hφ0.2, hφ1.1, hφ1.2]
    have ha1b_lo : 0 ≤ a1 * b0 := by nlinarith only [ha1_lo, hφ1.1]
    have ha1b_hi : a1 * b0 ≤ 4 := by nlinarith only [ha1_lo, ha1_hi, hφ1.1, hφ1.2]
    have ha0b1_lo : 1 / 2 ≤ a0 * b1 := by nlinarith only [hφ0.1, h11_lo]
    have ha0b1_hi : a0 * b1 ≤ 9 / 4 := by nlinarith only [hφ0.1, hφ0.2, h11_lo, h11_hi]
    have ha1b1_lo : 0 ≤ 2 * a1 * b1 - a1 := by nlinarith only [ha1_lo, h11_lo]
    have ha1b1_hi : 2 * a1 * b1 - a1 ≤ 4 := by nlinarith only [ha1_lo, ha1_hi, h11_lo, h11_hi]
    have hab2_lo : 1 ≤ (a0 * b0) ^ 2 := by nlinarith only [hab_lo]
    have hab2_hi : (a0 * b0) ^ 2 ≤ 9 := by nlinarith only [hab_lo, hab_hi]
    have hb_lo : -6 ≤ b0 - 2 * b0 ^ 2 := by nlinarith only [hφ1.1, hφ1.2]
    have hb_hi : b0 - 2 * b0 ^ 2 ≤ -1 := by nlinarith only [hφ1.1, hφ1.2]
    have han_lo : -6 ≤ a0 * ν₀ 1 := by nlinarith only [hφ0.1, hφ0.2, hν2_b.1, hν2_b.2]
    have han_hi : a0 * ν₀ 1 ≤ 6 := by nlinarith only [hφ0.1, hφ0.2, hν2_b.1, hν2_b.2]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · change twoRateGenStrategyStateJet 2 δ hβδ π φ 0 0 ∈ Set.Icc 1 3
        rw [hsj00, Set.mem_Icc]; exact ⟨hab_lo, hab_hi⟩
      · change twoRateGenStrategyStateJet 2 δ hβδ π φ 1 0 ∈ Set.Icc 3 6
        rw [hsj10, Set.mem_Icc]
        exact ⟨by linarith only [hφ0.1, hφ1.1], by linarith only [hφ0.2, hφ1.2]⟩
      · change twoRateGenStrategyStateJet 2 δ hβδ π φ 0 1 +
            twoRateGenStrategyStateJet 2 δ hβδ π φ 1 1 - a0 ∈ Set.Icc 0 11
        rw [hsj01, hsj11, Set.mem_Icc]
        exact ⟨by linarith only [ha1b_lo, ha0b1_lo, ha1_lo, h11_lo, hφ0.2],
          by linarith only [ha1b_hi, ha0b1_hi, ha1_hi, h11_hi, hφ0.1]⟩
    · fin_cases j
      · change twoRateGenStrategyJet 2 δ hβδ π rJet 0 1 ∈ Set.Icc 0 7
        rw [hj01, Set.mem_Icc]
        exact ⟨by linarith only [ha1b_lo, ha0b1_lo], by linarith only [ha1b_hi, ha0b1_hi]⟩
      · change twoRateGenStrategyJet 2 δ hβδ π rJet 0 2 +
            twoRateGenStrategyJet 2 δ hβδ π rJet 1 2 -
            Dynamics.jetTrunc (hζδ 0) (rJet 0) 1 -
            (twoRateGenStrategyJet 2 δ hβδ π rJet 0 0) ^ 2 -
            twoRateGenStrategyJet 2 δ hβδ π rJet 1 0 *
            Dynamics.jetTrunc (hζδ 1) (rJet 1) 0 ∈ Set.Icc (-35) 20
        have ht01 : Dynamics.jetTrunc (hζδ 0) (rJet 0) 1 = a1 := by
          rw [Dynamics.jetTrunc_apply]; rfl
        have ht10 : Dynamics.jetTrunc (hζδ 1) (rJet 1) 0 = b0 := by
          rw [Dynamics.jetTrunc_apply]; rfl
        rw [hj02, hj12, hj00, hj10, ht01, ht10, h02_eq, Set.mem_Icc]
        have heq : 1 * b0 + 2 * a1 * b1 + a0 * ν₀ 1 + (1 + 2 * ν₀ 1) - a1 - (a0 * b0) ^ 2 -
            (a0 + 2 * b0) * b0 =
            (b0 - 2 * b0 ^ 2) + (2 * a1 * b1 - a1) + a0 * ν₀ 1 + 1 + 2 * ν₀ 1 -
              (a0 * b0) ^ 2 - a0 * b0 := by ring
        rw [heq]
        exact ⟨by linarith only [hb_lo, ha1b1_lo, han_lo, hν2_b.1, hab2_hi, hab_hi],
          by linarith only [hb_hi, ha1b1_hi, han_hi, hν2_b.2, hab2_lo, hab_lo]⟩
  have hmain := twoRateGenReducedTraj_solves_ODE_and_boxBounds δ hβδ hζδ hflat hπ hρ
    (fun _ _ ↦ Set.mem_univ _) hS hdrc hbox
  exact ⟨by decide, hflat, hS, hdrc, hbox, hmain.1, hmain.2.1, hmain.2.2⟩
end TwoProductionRateExtension
end Papers.arxiv_2205_14598
end
