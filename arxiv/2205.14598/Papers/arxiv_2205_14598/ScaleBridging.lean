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
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Scale-Bridging Model Comparison and Coupled Two-Production-Rate Extension

Comparison between first-order linear scale-bridging models (SBMs) and affine dynamic ramping
constraints (`ms.tex` Section 3.3, Eqs. `(13)`–`(15)`), together with the coupled
two-production-rate differential-flatness reduction and joint dynamic ramping constraints
(`ms.tex` Section 5, Eqs. `(16)`–`(17)`), for Baader, Althaus, Bardow, and Dahmen
(`arXiv:2205.14598v1`).

## Main declarations

- **Linear scale-bridging models (`ms.tex` Section 3.3)**: `IsScaleBridgingTraj`, `sbmLowerLimit`,
  `sbmUpperLimit`, `sbm_mem_Icc_iff_deriv_mem_Icc`, `sbm_iff_linearDRC`,
  `sbm_tau_sufficient_of_bounds`, `linearDRC_matches_sbm_conservative`,
  `sbm_strict_subset_general_affineDRC`.
- **Coupled two-production-rate flatness reduction (`ms.tex` Section 5, `(16)`–`(17)`)**:
  `IsTwoRateFlatBacktransformationOn`, `twoRateStrategyStateJet`, `twoRateStrategyJet`,
  `twoRateReducedStateMap`, `twoRateReducedInputMap`, `IsTwoRateCoupledRamping`,
  `IsTwoRateCoupledRamping.mono_conservative`, `twoRateReducedTraj_solves_ODE_and_boxBounds`,
  `twoRate_coupled_quadratic_solves_ode`.

## Source correspondence & errata

- `ms.tex`: Eqs. `(13)`–`(15)` (`ll. 523–539`) and `(16)`–`(17)`
  (`ll. 805–812`).
- Errata: see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_14598

open Filter Set
open scoped Topology ContDiff

/-! ### Linear scale-bridging models vs. first-order dynamic ramping (`ms.tex` Section 3.3) -/

section ScaleBridgingModels

/-- First-order linear **scale-bridging model (SBM)** trajectory (`ms.tex:523`, Eq. `(13)`):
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

/-- Lower ramping limit `(yMin - y) / τ` of the linear SBM parallelogram (`ms.tex:531`, `(15)`). -/
noncomputable def sbmLowerLimit (τ yMin y : ℝ) : ℝ := (yMin - y) / τ

theorem sbmLowerLimit_def (τ yMin y : ℝ) : sbmLowerLimit τ yMin y = (yMin - y) / τ := by rfl

@[simp, grind =] theorem sbmLowerLimit_apply (τ yMin y : ℝ) :
    sbmLowerLimit τ yMin y = (yMin - y) / τ := by rfl

/-- Upper ramping limit `(yMax - y) / τ` of the linear SBM parallelogram (`ms.tex:529`, `(14)`). -/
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

/-! ### Coupled two-production-rate flatness extension (`ms.tex` Section 5, Eqs. `(16)`–`(17)`) -/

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

/-- **Coupled two-rate dynamic ramping constraints** (`ms.tex:805–812`, Eqs. `(16)`–`(17)`). -/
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
(`ms.tex:805–812`, Eqs. `(16)`–`(17)`)**: any smooth two-rate trajectory `(ρ₁, ρ₂)` satisfying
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
end TwoProductionRateExtension
end Papers.arxiv_2205_14598
end
