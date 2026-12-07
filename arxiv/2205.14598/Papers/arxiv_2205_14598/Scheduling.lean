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

public import PaperLib.Optimization.Control.DirectTranscription
public import Papers.arxiv_2205_14598.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Simultaneous Dynamic-Ramping Scheduling, Binary PWA Models, and Multi-Energy Case Study

Analytic, conservative-approximation, mixed-integer piecewise-affine (PWA), and multi-energy system
results for `(P)` in Baader, Althaus, Bardow, and Dahmen (`arXiv:2205.14598v3`).

## Main declarations

- **Properties of `(P)` (`ms.tex` Section 2)**: `isStaticRamping_iff_isDynamicRamping_one`,
  `IsDynamicRamping.nu_mem_Icc`, `isProcessDemand_eq_jetVector`, `productStorage_sub_eq_integral`,
  `productStorage_end_eq_start_iff_avg`, `energyCost_sub_eq_integral`, `unitOutput_eq_zero_of_off`,
  `unitOutput_mem_Icc_of_on`, `unitOutput_eq_zero_or_mem_Icc`, `unitOutput_mem_Icc_zero_qMax`,
  `isDynamicRamping_mono_conservative`, `isSchedulingFeasible_mono_conservative`,
  `conservative_min_cost_ge`.
- **4-segment Big-$M$ PWA ramping and heat demand (`supplement.tex:497–567`)**: `operatingBox`,
  `quadrantSet`, `disjointQuadrant`, `quadrantIndicator`, `quadrantBigM_mem_quadrantSet`,
  `pwaAffineBound`, `pwaSegmentIndex`, `pwaRampingBound`, `isConservativeBound_pwaRamping`,
  `pwaRamping_coverage_mem_Icc`, `linear_vs_pwa_conservative_coverage`,
  `fourSegment_pwa_conservative_example`, `pwaHeatDemand`, `pwaRamping_and_heatDemand_bigM_exact`.
- **6-unit multi-energy case study (`ms.tex:718–739`, Table S5)**: `caseStudyUnits`,
  `caseStudyUnits_isOrdered`, `caseStudyProblem`, `caseStudySteadyTrajectory`,
  `caseStudyProblem_isWellPosed`, `caseStudySteadyTrajectory_isFeasible`,
  `caseStudy_collocation_and_binary_counts`.

## Source correspondence

- `ms.tex`: `ll. 159–273` and `ll. 718–739`.
- `supplement.tex`: `(S28)`–`(S30)` and `ll. 497–575`; see `README.md#formalization-notes` for
  discrepancy and empirical-data notes.
-/

public section

namespace Papers.arxiv_2205_14598

open MeasureTheory Set

/-! ### Analytic and conservative properties of `(P)` (`ms.tex` Section 2) -/

section ProblemProperties

/-- Static ramping `(1)` coincides with order-`1` dynamic ramping with constant limits. -/
theorem isStaticRamping_iff_isDynamicRamping_one (νMin νMax : ℝ) (ρ ν : ℝ → ℝ) (T : Set ℝ) :
    IsStaticRamping νMin νMax ρ ν T ↔
      IsDynamicRamping 1 (fun _ _ ↦ νMin) (fun _ _ ↦ νMax) ρ ν T := by
  simp only [isStaticRamping_def, isDynamicRamping_def]
  refine forall₂_congr fun t _ ↦ and_congr ?_ (and_congr_right fun hν ↦ ?_)
  · exact ⟨fun h k ↦ by fin_cases k; simpa using h, fun h ↦ by simpa using h 0⟩
  · exact ⟨fun hmem k ↦ by fin_cases k; simpa [hν] using hmem, fun hk ↦ by simpa [hν] using hk 0⟩

/-- For `1 ≤ delta`, `IsDynamicRamping` implies the terminal ramping bound `(DRCd)` on `ν(t)`. -/
theorem IsDynamicRamping.nu_mem_Icc {delta : ℕ} (hdelta : 1 ≤ delta)
    {rampMin rampMax : (k : Fin delta) → (Fin (k.1 + 1) → ℝ) → ℝ} {ρ ν : ℝ → ℝ} {T : Set ℝ}
    (h : IsDynamicRamping delta rampMin rampMax ρ ν T) {t : ℝ} (ht : t ∈ T) :
    ν t ∈ Set.Icc (rampMin ⟨delta - 1, Nat.sub_lt hdelta zero_lt_one⟩
        (Dynamics.integratorChainState (delta - 1 + 1) ρ t))
      (rampMax ⟨delta - 1, Nat.sub_lt hdelta zero_lt_one⟩
        (Dynamics.integratorChainState (delta - 1 + 1) ρ t)) := by
  obtain ⟨_, hν, hk⟩ := isDynamicRamping_iff.mp h t ht
  have hadd : delta - 1 + 1 = delta := Nat.sub_add_cancel hdelta
  simpa only [hadd, hν] using hk ⟨delta - 1, Nat.sub_lt hdelta zero_lt_one⟩

/-- Appending `ν t = iteratedDeriv delta ρ t` to `integratorChainState` recovers `jetVector`
(`Eq. (3)`). -/
theorem isProcessDemand_eq_jetVector {nE delta : ℕ}
    {procDem : Fin nE → (Fin (delta + 1) → ℝ) → ℝ} {ρ ν : ℝ → ℝ}
    {qDemProc : Fin nE → ℝ → ℝ} {T : Set ℝ} (hderiv : ∀ t ∈ T, iteratedDeriv delta ρ t = ν t)
    (hdem : IsProcessDemand delta procDem ρ ν qDemProc T) {t : ℝ} (ht : t ∈ T) (e : Fin nE) :
    Fin.snoc (Dynamics.integratorChainState delta ρ t) (ν t) = Dynamics.jetVector delta ρ t ∧
      qDemProc e t = procDem e (Dynamics.jetVector delta ρ t) := by
  have hvec : Fin.snoc (Dynamics.integratorChainState delta ρ t) (ν t) =
      Dynamics.jetVector delta ρ t := by
    ext i; refine Fin.lastCases (by simp [hderiv t ht]) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  exact ⟨hvec, by rw [isProcessDemand_iff.mp hdem t ht e, hvec]⟩

/-- Integral representation of product storage `(Pd)`. -/
theorem productStorage_sub_eq_integral {t₀ tf ρNom : ℝ} {ρ S : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hS : IsProductStorage ρNom ρ S (Set.Icc t₀ tf))
    (hInt : IntervalIntegrable ρ volume t₀ tf) :
    S tf - S t₀ = ∫ t in t₀..tf, (ρ t - ρNom) := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ tf, HasDerivAt S (ρ t - ρNom) t := fun t htMem ↦ by
    rw [Set.uIcc_of_le ht] at htMem; exact isProductStorage_iff.mp hS t htMem
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hInt.sub intervalIntegrable_const)).symm

/-- Cyclic storage balance characterizes average nominal production (`t₀ < tf`). -/
theorem productStorage_end_eq_start_iff_avg {t₀ tf ρNom : ℝ} {ρ S : ℝ → ℝ}
    (ht : t₀ < tf) (hS : IsProductStorage ρNom ρ S (Set.Icc t₀ tf))
    (hInt : IntervalIntegrable ρ volume t₀ tf) :
    S tf = S t₀ ↔ (∫ t in t₀..tf, ρ t) / (tf - t₀) = ρNom := by
  have hsub := productStorage_sub_eq_integral ht.le hS hInt
  rw [intervalIntegral.integral_sub hInt intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hsub
  rw [← sub_eq_zero, hsub, sub_eq_zero, div_eq_iff (sub_pos.mpr ht).ne', mul_comm ρNom (tf - t₀)]

/-- Integral representation of cumulative energy cost `(Pe)`. -/
theorem energyCost_sub_eq_integral {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {price : Fin nE → ℝ → ℝ} {qIn : Fin nC → ℝ → ℝ} {deltaP : Fin nE → ℝ → ℝ}
    {phi : ℝ → ℝ} {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    (hPhi : IsEnergyCost units price qIn deltaP phi (Set.Icc t₀ tf))
    (hInt : IntervalIntegrable (fun t ↦ ∑ e : Fin nE, price e t *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).consumes e), qIn i t) +
        deltaP e t)) volume t₀ tf) :
    phi tf - phi t₀ = ∫ t in t₀..tf, ∑ e : Fin nE, price e t *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).consumes e), qIn i t) +
        deltaP e t) := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ tf, HasDerivAt phi (∑ e : Fin nE, price e t *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin nC ↦ (units i).consumes e), qIn i t) +
        deltaP e t)) t := fun t htMem ↦ by
    rw [Set.uIcc_of_le ht] at htMem; exact isEnergyCost_iff.mp hPhi t htMem
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt).symm

/-- When unit `i` is off (`zOn i t = 0`), part-load constraints `(Pg)` force `qOut i t = 0`. -/
theorem unitOutput_eq_zero_of_off {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {qIn qOut zOn : Fin nC → ℝ → ℝ} {T : Set ℝ} {i : Fin nC} {t : ℝ}
    (hop : IsUnitOperating units qIn qOut zOn T) (ht : t ∈ T) (hoff : zOn i t = 0) :
    qOut i t = 0 := by
  obtain ⟨_, _, hlo, hhi⟩ := isUnitOperating_iff.mp hop i t ht
  rw [hoff, zero_mul] at hlo hhi; linarith

/-- When unit `i` is on (`zOn i t = 1`), part-load constraints `(Pg)` confine output to
`[qMin, qMax]`. -/
theorem unitOutput_mem_Icc_of_on {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {qIn qOut zOn : Fin nC → ℝ → ℝ} {T : Set ℝ} {i : Fin nC} {t : ℝ}
    (hop : IsUnitOperating units qIn qOut zOn T) (ht : t ∈ T) (hon : zOn i t = 1) :
    qOut i t ∈ Set.Icc (units i).qMin (units i).qMax := by
  obtain ⟨_, _, hlo, hhi⟩ := isUnitOperating_iff.mp hop i t ht
  rw [hon, one_mul] at hlo hhi; exact ⟨hlo, hhi⟩

/-- Exact binary part-load disjunction under `(Pf)`–`(Pg)`. -/
theorem unitOutput_eq_zero_or_mem_Icc {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {qIn qOut zOn : Fin nC → ℝ → ℝ} {T : Set ℝ} {i : Fin nC} {t : ℝ}
    (hop : IsUnitOperating units qIn qOut zOn T) (ht : t ∈ T) :
    qOut i t = (units i).effCurve (qIn i t) ∧
      (qOut i t = 0 ∨ qOut i t ∈ Set.Icc (units i).qMin (units i).qMax) := by
  obtain ⟨hbin, heff, _, _⟩ := isUnitOperating_iff.mp hop i t ht
  exact ⟨heff, hbin.elim (fun h0 ↦ Or.inl (unitOutput_eq_zero_of_off hop ht h0))
    (fun h1 ↦ Or.inr (unitOutput_mem_Icc_of_on hop ht h1))⟩

/-- Under `EnergyConverter.IsOrdered` and `(Pf)`–`(Pg)`, unit output always lies in `[0, qMax]`. -/
theorem unitOutput_mem_Icc_zero_qMax {nE nC : ℕ} {units : Fin nC → EnergyConverter nE}
    {qIn qOut zOn : Fin nC → ℝ → ℝ} {T : Set ℝ} {i : Fin nC} {t : ℝ}
    (hord : (units i).IsOrdered) (hop : IsUnitOperating units qIn qOut zOn T) (ht : t ∈ T) :
    qOut i t ∈ Set.Icc 0 (units i).qMax := by
  obtain ⟨hq0, hq12⟩ := EnergyConverter.isOrdered_iff.mp hord
  rcases (unitOutput_eq_zero_or_mem_Icc hop ht).2 with h0 | hmem
  · rw [h0]; exact ⟨le_rfl, hq0.trans hq12⟩
  · exact ⟨hq0.trans hmem.1, hmem.2⟩

/-- **Conservative dynamic-ramping monotonicity**: replacing `(rampMinTrue, rampMaxTrue)` by
conservative bounds on sets `S k` containing all trajectory jets preserves `IsDynamicRamping`. -/
theorem isDynamicRamping_mono_conservative {delta : ℕ}
    {rampMinCons rampMaxCons rampMinTrue rampMaxTrue : (k : Fin delta) → (Fin (k.1 + 1) → ℝ) → ℝ}
    {ρ ν : ℝ → ℝ} {T : Set ℝ} {S : (k : Fin delta) → Set (Fin (k.1 + 1) → ℝ)}
    (hS : ∀ k : Fin delta, ∀ t ∈ T, Dynamics.integratorChainState (k.1 + 1) ρ t ∈ S k)
    (hcons : ∀ k : Fin delta,
      IsConservativeBound (rampMinCons k) (rampMaxCons k) (rampMinTrue k) (rampMaxTrue k) (S k))
    (hfeas : IsDynamicRamping delta rampMinCons rampMaxCons ρ ν T) :
    IsDynamicRamping delta rampMinTrue rampMaxTrue ρ ν T := by
  rw [isDynamicRamping_iff] at hfeas ⊢
  exact fun t ht ↦ ⟨(hfeas t ht).1, (hfeas t ht).2.1,
    fun k ↦ (hcons k).subset_Icc (hS k t ht) ((hfeas t ht).2.2 k)⟩

/-- **Conservative scheduling feasibility**: trajectories feasible under conservative ramping bounds
are feasible under the true nonlinear ramping bounds. -/
theorem isSchedulingFeasible_mono_conservative {nE nC : ℕ} (P : SchedulingProblem nE nC)
    (rampMinCons rampMaxCons : (k : Fin P.delta) → (Fin (k.1 + 1) → ℝ) → ℝ)
    {S : (k : Fin P.delta) → Set (Fin (k.1 + 1) → ℝ)} {traj : SchedulingTrajectory nE nC}
    (hS : ∀ k : Fin P.delta, ∀ t ∈ P.horizon,
      Dynamics.integratorChainState (k.1 + 1) traj.ρ t ∈ S k)
    (hcons : ∀ k : Fin P.delta,
      IsConservativeBound (rampMinCons k) (rampMaxCons k) (P.rampMin k) (P.rampMax k) (S k))
    (hfeas : IsSchedulingFeasible { P with rampMin := rampMinCons, rampMax := rampMaxCons } traj) :
    IsSchedulingFeasible P traj := by
  have hhor : ({ P with rampMin := rampMinCons, rampMax := rampMaxCons } :
      SchedulingProblem nE nC).horizon = P.horizon := by simp [SchedulingProblem.horizon_def]
  rw [isSchedulingFeasible_iff, isTrajectoryBounded_iff] at hfeas ⊢; rw [hhor] at hfeas
  rcases hfeas with ⟨hbox, hdr, hdem, hS_ode, hPhi, hUnit, hBal⟩
  exact ⟨hbox, isDynamicRamping_mono_conservative hS hcons hdr, hdem, hS_ode, hPhi, hUnit, hBal⟩

/-- **Conservative terminal-cost lower bound**: the true-bound optimal terminal cost bounds from
below the terminal cost of every trajectory feasible under conservative ramping bounds. -/
theorem conservative_min_cost_ge {nE nC : ℕ} (P : SchedulingProblem nE nC)
    (rampMinCons rampMaxCons : (k : Fin P.delta) → (Fin (k.1 + 1) → ℝ) → ℝ)
    {S : (k : Fin P.delta) → Set (Fin (k.1 + 1) → ℝ)}
    {trajTrueOpt trajCons : SchedulingTrajectory nE nC}
    (hS : ∀ k : Fin P.delta, ∀ t ∈ P.horizon,
      Dynamics.integratorChainState (k.1 + 1) trajCons.ρ t ∈ S k)
    (hcons : ∀ k : Fin P.delta,
      IsConservativeBound (rampMinCons k) (rampMaxCons k) (P.rampMin k) (P.rampMax k) (S k))
    (hmin : IsMinOn (fun tr ↦ tr.phi P.tf) {tr | IsSchedulingFeasible P tr} trajTrueOpt)
    (hfeas : IsSchedulingFeasible
      { P with rampMin := rampMinCons, rampMax := rampMaxCons } trajCons) :
    trajTrueOpt.phi P.tf ≤ trajCons.phi P.tf :=
  hmin (isSchedulingFeasible_mono_conservative P rampMinCons rampMaxCons hS hcons hfeas)

end ProblemProperties

/-! ### 4-segment binary Big-$M$ PWA ramping and process heat demand (`supplement.tex`) -/

section FourSegmentPWA

/-- Operating box `[ρMin, ρMax] × [drhoMin, drhoMax]` in `(ρ, ρ') : Fin 2 → ℝ`. -/
def operatingBox (ρMin ρMax drhoMin drhoMax : ℝ) : Set (Fin 2 → ℝ) :=
  {z | z 0 ∈ Set.Icc ρMin ρMax ∧ z 1 ∈ Set.Icc drhoMin drhoMax}

theorem operatingBox_def (ρMin ρMax drhoMin drhoMax : ℝ) : operatingBox ρMin ρMax drhoMin drhoMax =
    {z | z 0 ∈ Set.Icc ρMin ρMax ∧ z 1 ∈ Set.Icc drhoMin drhoMax} := by rfl

@[simp, grind =] theorem mem_operatingBox_iff {ρMin ρMax drhoMin drhoMax : ℝ} {z : Fin 2 → ℝ} :
    z ∈ operatingBox ρMin ρMax drhoMin drhoMax ↔
      z 0 ∈ Set.Icc ρMin ρMax ∧ z 1 ∈ Set.Icc drhoMin drhoMax := Iff.rfl

/-- Closed quadrant segment `(bRho, bDrho)` splitting `ρ` at `ρNom` and `ρ'` at `0`. -/
def quadrantSet (ρMin ρMax ρNom drhoMin drhoMax : ℝ) (bRho bDrho : Fin 2) : Set (Fin 2 → ℝ) :=
  {z | (if bRho = 0 then z 0 ∈ Set.Icc ρMin ρNom else z 0 ∈ Set.Icc ρNom ρMax) ∧
    (if bDrho = 0 then z 1 ∈ Set.Icc drhoMin 0 else z 1 ∈ Set.Icc 0 drhoMax)}

theorem quadrantSet_def (ρMin ρMax ρNom drhoMin drhoMax : ℝ) (bRho bDrho : Fin 2) :
    quadrantSet ρMin ρMax ρNom drhoMin drhoMax bRho bDrho =
      {z | (if bRho = 0 then z 0 ∈ Set.Icc ρMin ρNom else z 0 ∈ Set.Icc ρNom ρMax) ∧
        (if bDrho = 0 then z 1 ∈ Set.Icc drhoMin 0 else z 1 ∈ Set.Icc 0 drhoMax)} := by rfl

@[simp, grind =] theorem mem_quadrantSet_iff {ρMin ρMax ρNom drhoMin drhoMax : ℝ}
    {bRho bDrho : Fin 2} {z : Fin 2 → ℝ} :
    z ∈ quadrantSet ρMin ρMax ρNom drhoMin drhoMax bRho bDrho ↔
      (if bRho = 0 then z 0 ∈ Set.Icc ρMin ρNom else z 0 ∈ Set.Icc ρNom ρMax) ∧
        (if bDrho = 0 then z 1 ∈ Set.Icc drhoMin 0 else z 1 ∈ Set.Icc 0 drhoMax) := Iff.rfl

/-- Pairwise-disjoint half-open quadrant partition of `Fin 2 → ℝ` around `(ρNom, 0)`. -/
def disjointQuadrant (ρNom : ℝ) (bRho bDrho : Fin 2) : Set (Fin 2 → ℝ) :=
  {z | (if bRho = 0 then z 0 < ρNom else ρNom ≤ z 0) ∧ (if bDrho = 0 then z 1 < 0 else 0 ≤ z 1)}

theorem disjointQuadrant_def (ρNom : ℝ) (bRho bDrho : Fin 2) : disjointQuadrant ρNom bRho bDrho =
    {z | (if bRho = 0 then z 0 < ρNom else ρNom ≤ z 0) ∧
      (if bDrho = 0 then z 1 < 0 else 0 ≤ z 1)} := by rfl

@[simp, grind =] theorem mem_disjointQuadrant_iff {ρNom : ℝ} {bRho bDrho : Fin 2} {z : Fin 2 → ℝ} :
    z ∈ disjointQuadrant ρNom bRho bDrho ↔
      (if bRho = 0 then z 0 < ρNom else ρNom ≤ z 0) ∧
        (if bDrho = 0 then z 1 < 0 else 0 ≤ z 1) := Iff.rfl

/-- Bilinear 4-segment binary activation weight induced by two binary indicators `(z₁, z₂)`. -/
def quadrantIndicator (z₁ z₂ : ℝ) (b₁ b₂ : Fin 2) : ℝ :=
  (if b₁ = 0 then 1 - z₁ else z₁) * (if b₂ = 0 then 1 - z₂ else z₂)

theorem quadrantIndicator_def (z₁ z₂ : ℝ) (b₁ b₂ : Fin 2) : quadrantIndicator z₁ z₂ b₁ b₂ =
    (if b₁ = 0 then 1 - z₁ else z₁) * (if b₂ = 0 then 1 - z₂ else z₂) := by rfl

@[simp, grind =] theorem quadrantIndicator_apply (z₁ z₂ : ℝ) (b₁ b₂ : Fin 2) :
    quadrantIndicator z₁ z₂ b₁ b₂ =
      (if b₁ = 0 then 1 - z₁ else z₁) * (if b₂ = 0 then 1 - z₂ else z₂) := by rfl

/-- When `z₁` and `z₂` are binary, every `quadrantIndicator` weight is binary. -/
theorem isBinary_quadrantIndicator {z₁ z₂ : ℝ}
    (hz₁ : Optimization.IsBinary z₁) (hz₂ : Optimization.IsBinary z₂) (b₁ b₂ : Fin 2) :
    Optimization.IsBinary (quadrantIndicator z₁ z₂ b₁ b₂) := by
  fin_cases b₁ <;> fin_cases b₂ <;> simp only [quadrantIndicator_apply]
  · exact hz₁.one_sub.mul hz₂.one_sub
  · exact hz₁.one_sub.mul hz₂
  · exact hz₁.mul hz₂.one_sub
  · exact hz₁.mul hz₂

/-- The four quadrant indicator weights sum to `1`. -/
theorem sum_quadrantIndicator_eq_one (z₁ z₂ : ℝ) :
    ∑ p : Fin 2 × Fin 2, quadrantIndicator z₁ z₂ p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, quadrantIndicator_apply]; ring

/-- The four closed quadrants cover `operatingBox` whenever `(ρNom, 0)` lies in it. -/
theorem operatingBox_eq_iUnion_quadrantSet {ρMin ρMax ρNom drhoMin drhoMax : ℝ}
    (hρ : ρNom ∈ Set.Icc ρMin ρMax) (hd : (0 : ℝ) ∈ Set.Icc drhoMin drhoMax) :
    operatingBox ρMin ρMax drhoMin drhoMax =
      ⋃ p : Fin 2 × Fin 2, quadrantSet ρMin ρMax ρNom drhoMin drhoMax p.1 p.2 := by
  ext z; simp only [mem_operatingBox_iff, Set.mem_iUnion, mem_quadrantSet_iff, Prod.exists]
  refine ⟨fun ⟨hz0, hz1⟩ ↦ ?_, fun ⟨bRho, bDrho, h0, h1⟩ ↦ ?_⟩
  · rcases le_total (z 0) ρNom with hz0le | hρle <;> rcases le_total (z 1) 0 with hz1le | hdle
    · exact ⟨0, 0, ⟨hz0.1, hz0le⟩, ⟨hz1.1, hz1le⟩⟩
    · exact ⟨0, 1, ⟨hz0.1, hz0le⟩, ⟨hdle, hz1.2⟩⟩
    · exact ⟨1, 0, ⟨hρle, hz0.2⟩, ⟨hz1.1, hz1le⟩⟩
    · exact ⟨1, 1, ⟨hρle, hz0.2⟩, ⟨hdle, hz1.2⟩⟩
  · fin_cases bRho <;> fin_cases bDrho <;> simp only at h0 h1
    · exact ⟨⟨h0.1, h0.2.trans hρ.2⟩, ⟨h1.1, h1.2.trans hd.2⟩⟩
    · exact ⟨⟨h0.1, h0.2.trans hρ.2⟩, ⟨hd.1.trans h1.1, h1.2⟩⟩
    · exact ⟨⟨hρ.1.trans h0.1, h0.2⟩, ⟨h1.1, h1.2.trans hd.2⟩⟩
    · exact ⟨⟨hρ.1.trans h0.1, h0.2⟩, ⟨hd.1.trans h1.1, h1.2⟩⟩

/-- The four half-open quadrants form a pairwise-disjoint partition of `Fin 2 → ℝ`. -/
theorem pairwise_disjoint_disjointQuadrant (ρNom : ℝ) : Pairwise (fun p q : Fin 2 × Fin 2 ↦
    Disjoint (disjointQuadrant ρNom p.1 p.2) (disjointQuadrant ρNom q.1 q.2)) := by
  intro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq; rw [Set.disjoint_left]; intro z hp hq
  rcases (by omega : p1 = 0 ∨ p1 = 1) with rfl | rfl <;>
    rcases (by omega : p2 = 0 ∨ p2 = 1) with rfl | rfl <;>
    rcases (by omega : q1 = 0 ∨ q1 = 1) with rfl | rfl <;>
    rcases (by omega : q2 = 0 ∨ q2 = 1) with rfl | rfl <;>
    simp only [mem_disjointQuadrant_iff, ↓reduceIte, one_ne_zero] at hp hq
  all_goals first | exact absurd rfl hpq | linarith

/-- Every point of `Fin 2 → ℝ` belongs to the half-open quadrant partition. -/
theorem iUnion_disjointQuadrant_eq_univ (ρNom : ℝ) :
    ⋃ p : Fin 2 × Fin 2, disjointQuadrant ρNom p.1 p.2 = Set.univ := by
  ext z; simp only [Set.mem_iUnion, mem_disjointQuadrant_iff, Prod.exists, Set.mem_univ, iff_true]
  rcases lt_or_ge (z 0) ρNom with hz0 | hz0 <;> rcases lt_or_ge (z 1) 0 with hz1 | hz1
  · exact ⟨0, 0, hz0, hz1⟩
  · exact ⟨0, 1, hz0, hz1⟩
  · exact ⟨1, 0, hz0, hz1⟩
  · exact ⟨1, 1, hz0, hz1⟩

/-- **Big-$M$ binary quadrant selection** via `Optimization.SatisfiesLowerBigM`: for any
operating-box point `z` and binary `(zRho, zDrho)` satisfying the Big-$M$ switching systems at
`ρNom` and `0`, the active quadrant `(bRho, bDrho)` is uniquely selected with weight `1`. -/
theorem quadrantBigM_mem_quadrantSet {ρMin ρMax ρNom drhoMin drhoMax zRho zDrho : ℝ}
    {z : Fin 2 → ℝ} (hz : z ∈ operatingBox ρMin ρMax drhoMin drhoMax)
    (hRhoBin : Optimization.IsBinary zRho) (hDrhoBin : Optimization.IsBinary zDrho)
    (hBigMRho : Optimization.SatisfiesLowerBigM ρNom (z 0) 0 (ρMax - ρNom) (ρNom - ρMin) zRho)
    (hBigMDrho : Optimization.SatisfiesLowerBigM 0 (z 1) 0 drhoMax (-drhoMin) zDrho) :
    let bRho : Fin 2 := if zRho = 0 then 0 else 1
    let bDrho : Fin 2 := if zDrho = 0 then 0 else 1
    z ∈ quadrantSet ρMin ρMax ρNom drhoMin drhoMax bRho bDrho ∧
      quadrantIndicator zRho zDrho bRho bDrho = 1 ∧
      ∀ p : Fin 2 × Fin 2, p ≠ (bRho, bDrho) → quadrantIndicator zRho zDrho p.1 p.2 = 0 := by
  intro bRho bDrho; obtain ⟨hz0, hz1⟩ := mem_operatingBox_iff.mp hz
  rcases hRhoBin with rfl | rfl <;> rcases hDrhoBin with rfl | rfl
  all_goals
    simp only [Optimization.satisfiesLowerBigM_iff, mul_zero, mul_one, sub_zero, sub_self,
      sub_nonpos, add_zero] at hBigMRho hBigMDrho
    simp only [bRho, bDrho, ↓reduceIte, one_ne_zero, mem_quadrantSet_iff,
      quadrantIndicator_apply, sub_zero, sub_self, mul_one, Set.mem_Icc, true_and]
  · refine ⟨⟨⟨hz0.1, by linarith⟩, ⟨hz1.1, by linarith⟩⟩, fun ⟨p1, p2⟩ hp ↦ ?_⟩
    fin_cases p1 <;> fin_cases p2 <;> simp_all
  · refine ⟨⟨⟨hz0.1, by linarith⟩, ⟨by linarith, hz1.2⟩⟩, fun ⟨p1, p2⟩ hp ↦ ?_⟩
    fin_cases p1 <;> fin_cases p2 <;> simp_all
  · refine ⟨⟨⟨by linarith, hz0.2⟩, ⟨hz1.1, by linarith⟩⟩, fun ⟨p1, p2⟩ hp ↦ ?_⟩
    fin_cases p1 <;> fin_cases p2 <;> simp_all
  · refine ⟨⟨⟨by linarith, hz0.2⟩, ⟨by linarith, hz1.2⟩⟩, fun ⟨p1, p2⟩ hp ↦ ?_⟩
    fin_cases p1 <;> fin_cases p2 <;> simp_all

/-- Duality between lower Big-$M$ indicator `z` and upper Big-$M$ complement `1 - z`. -/
private theorem quadrantUpperBigM_iff_lowerBigM (a x ε M₁ M₂ z : ℝ) :
    Optimization.SatisfiesUpperBigM a x ε M₂ M₁ (1 - z) ↔
      Optimization.SatisfiesLowerBigM a x ε M₁ M₂ z := by
  rw [Optimization.satisfiesUpperBigM_iff_satisfiesLowerBigM_one_sub, sub_sub_cancel]

/-- Affine ramping limit `a₀ + aRho * ρ + aDrho * ρ'` on one segment (`supplement.tex:501–502`). -/
def pwaAffineBound (a₀ aRho aDrho : ℝ) (z : Fin 2 → ℝ) : ℝ := a₀ + aRho * z 0 + aDrho * z 1

theorem pwaAffineBound_def (a₀ aRho aDrho : ℝ) (z : Fin 2 → ℝ) :
    pwaAffineBound a₀ aRho aDrho z = a₀ + aRho * z 0 + aDrho * z 1 := by rfl

@[simp, grind =] theorem pwaAffineBound_apply (a₀ aRho aDrho : ℝ) (z : Fin 2 → ℝ) :
    pwaAffineBound a₀ aRho aDrho z = a₀ + aRho * z 0 + aDrho * z 1 := by rfl

/-- Active quadrant index `(z 0 ≥ ρNom, z 1 ≥ 0)` in `Fin 2 × Fin 2`. -/
noncomputable def pwaSegmentIndex (ρNom : ℝ) (z : Fin 2 → ℝ) : Fin 2 × Fin 2 :=
  (if z 0 < ρNom then 0 else 1, if z 1 < 0 then 0 else 1)

theorem pwaSegmentIndex_def (ρNom : ℝ) (z : Fin 2 → ℝ) :
    pwaSegmentIndex ρNom z = (if z 0 < ρNom then 0 else 1, if z 1 < 0 then 0 else 1) := by rfl

/-- Global 4-segment piecewise-affine ramping limit (`supplement.tex`, `(S28)`–`(S29)`). -/
noncomputable def pwaRampingBound (ρNom : ℝ) (a₀ aRho aDrho : Fin 2 × Fin 2 → ℝ)
    (z : Fin 2 → ℝ) : ℝ :=
  let p := pwaSegmentIndex ρNom z; pwaAffineBound (a₀ p) (aRho p) (aDrho p) z

theorem pwaRampingBound_def (ρNom : ℝ) (a₀ aRho aDrho : Fin 2 × Fin 2 → ℝ) (z : Fin 2 → ℝ) :
    pwaRampingBound ρNom a₀ aRho aDrho z =
      (let p := pwaSegmentIndex ρNom z; pwaAffineBound (a₀ p) (aRho p) (aDrho p) z) := by rfl

/-- **Global conservative ramping theorem for 4-segment PWA bounds**: if each affine piece is
conservative on its closed quadrant `quadrantSet`, then `pwaRampingBound` satisfies
`IsConservativeBound` across `operatingBox`. -/
theorem isConservativeBound_pwaRamping {ρMin ρMax ρNom drhoMin drhoMax : ℝ}
    {a₀Min aRhoMin aDrhoMin a₀Max aRhoMax aDrhoMax : Fin 2 × Fin 2 → ℝ}
    {nuTrueMin nuTrueMax : (Fin 2 → ℝ) → ℝ}
    (hseg : ∀ p : Fin 2 × Fin 2, IsConservativeBound
      (pwaAffineBound (a₀Min p) (aRhoMin p) (aDrhoMin p))
      (pwaAffineBound (a₀Max p) (aRhoMax p) (aDrhoMax p))
      nuTrueMin nuTrueMax (quadrantSet ρMin ρMax ρNom drhoMin drhoMax p.1 p.2)) :
    IsConservativeBound (pwaRampingBound ρNom a₀Min aRhoMin aDrhoMin)
      (pwaRampingBound ρNom a₀Max aRhoMax aDrhoMax)
      nuTrueMin nuTrueMax (operatingBox ρMin ρMax drhoMin drhoMax) := by
  rw [isConservativeBound_iff]; intro z hz; obtain ⟨hz0, hz1⟩ := mem_operatingBox_iff.mp hz
  rcases lt_or_ge (z 0) ρNom with h0 | h0 <;> rcases lt_or_ge (z 1) 0 with h1 | h1
  · simpa [pwaRampingBound_def, pwaSegmentIndex_def, h0, h1] using
      isConservativeBound_iff.mp (hseg (0, 0)) z
        (mem_quadrantSet_iff.mpr ⟨⟨hz0.1, h0.le⟩, ⟨hz1.1, h1.le⟩⟩)
  · simpa [pwaRampingBound_def, pwaSegmentIndex_def, h0, h1.not_gt] using
      isConservativeBound_iff.mp (hseg (0, 1)) z
        (mem_quadrantSet_iff.mpr ⟨⟨hz0.1, h0.le⟩, ⟨h1, hz1.2⟩⟩)
  · simpa [pwaRampingBound_def, pwaSegmentIndex_def, h0.not_gt, h1] using
      isConservativeBound_iff.mp (hseg (1, 0)) z
        (mem_quadrantSet_iff.mpr ⟨⟨h0, hz0.2⟩, ⟨hz1.1, h1.le⟩⟩)
  · simpa [pwaRampingBound_def, pwaSegmentIndex_def, h0.not_gt, h1.not_gt] using
      isConservativeBound_iff.mp (hseg (1, 1)) z
        (mem_quadrantSet_iff.mpr ⟨⟨h0, hz0.2⟩, ⟨h1, hz1.2⟩⟩)

/-- **Ramping coverage bounds** `(S30)`: on non-degenerate true intervals, conservative nonempty
PWA bounds have `rampingCoverage` in `[0, 1]`. -/
theorem pwaRamping_coverage_mem_Icc {S : Set (Fin 2 → ℝ)}
    {pwaMin pwaMax nuTrueMin nuTrueMax : (Fin 2 → ℝ) → ℝ}
    (hnondeg : ∀ z ∈ S, nuTrueMin z < nuTrueMax z) (hnonempty : ∀ z ∈ S, pwaMin z ≤ pwaMax z)
    (hcons : IsConservativeBound pwaMin pwaMax nuTrueMin nuTrueMax S) :
    ∀ z ∈ S, rampingCoverage (pwaMin z) (pwaMax z) (nuTrueMin z) (nuTrueMax z) ∈ Set.Icc 0 1 := by
  intro z hz
  have hpos : 0 < nuTrueMax z - nuTrueMin z := sub_pos.mpr (hnondeg z hz)
  obtain ⟨hc1, hc2⟩ := isConservativeBound_iff.mp hcons z hz
  rw [rampingCoverage_def, Set.mem_Icc, div_nonneg_iff, div_le_one hpos]
  exact ⟨Or.inl ⟨sub_nonneg.mpr (hnonempty z hz), hpos.le⟩, by linarith⟩

/-- **Coverage monotonicity for nested conservative bounds**: a linear approximation conservative
relative to a PWA approximation achieves at most the PWA coverage fraction. -/
theorem linear_vs_pwa_conservative_coverage {S : Set (Fin 2 → ℝ)}
    {linMin linMax pwaMin pwaMax nuTrueMin nuTrueMax : (Fin 2 → ℝ) → ℝ}
    (hnondeg : ∀ z ∈ S, nuTrueMin z < nuTrueMax z)
    (hlinPwa : IsConservativeBound linMin linMax pwaMin pwaMax S)
    (hpwaTrue : IsConservativeBound pwaMin pwaMax nuTrueMin nuTrueMax S) :
    IsConservativeBound linMin linMax nuTrueMin nuTrueMax S ∧
      ∀ z ∈ S, rampingCoverage (linMin z) (linMax z) (nuTrueMin z) (nuTrueMax z) ≤
        rampingCoverage (pwaMin z) (pwaMax z) (nuTrueMin z) (nuTrueMax z) := by
  refine ⟨hlinPwa.trans hpwaTrue, fun z hz ↦ ?_⟩
  obtain ⟨hl1, hl2⟩ := isConservativeBound_iff.mp hlinPwa z hz
  rw [rampingCoverage_def, rampingCoverage_def]
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr (hnondeg z hz)).le

/-- Concrete 4-segment conservative PWA ramping construction on `[4.2, 6.3] × [-2, 2]` around
`ρNom = 5.25` against quadratic nonlinear true bounds. -/
theorem fourSegment_pwa_conservative_example :
    let ρNom : ℝ := 21 / 4
    let nuTrueMin : (Fin 2 → ℝ) → ℝ := fun z ↦ -4 + (z 0 - ρNom) ^ 2 / 4
    let nuTrueMax : (Fin 2 → ℝ) → ℝ := fun z ↦ 4 - (z 0 - ρNom) ^ 2 / 4 - (z 1) ^ 2 / 8
    let a₀Max : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 5 / 2 else 7 / 2
    let aRhoMax : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 / 10 else -(1 / 10)
    let aDrhoMax : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 / 10 else -(1 / 10)
    let box := operatingBox (42 / 10) (63 / 10) (-2) 2
    IsConservativeBound (pwaRampingBound ρNom (fun _ ↦ -3) (fun _ ↦ 0) (fun _ ↦ 0))
      (pwaRampingBound ρNom a₀Max aRhoMax aDrhoMax) nuTrueMin nuTrueMax box ∧
    ∀ z ∈ box, rampingCoverage (pwaRampingBound ρNom (fun _ ↦ -3) (fun _ ↦ 0) (fun _ ↦ 0) z)
      (pwaRampingBound ρNom a₀Max aRhoMax aDrhoMax z)
      (nuTrueMin z) (nuTrueMax z) ∈ Set.Icc 0 1 := by
  intro ρNom nuTrueMin nuTrueMax a₀Max aRhoMax aDrhoMax box
  have hseg : ∀ p : Fin 2 × Fin 2, IsConservativeBound (pwaAffineBound (-3) 0 0)
      (pwaAffineBound (a₀Max p) (aRhoMax p) (aDrhoMax p)) nuTrueMin nuTrueMax
      (quadrantSet (42 / 10) (63 / 10) ρNom (-2) 2 p.1 p.2) := by
    rintro ⟨p1, p2⟩; rw [isConservativeBound_iff]; intro z hz
    simp only [mem_quadrantSet_iff, Set.mem_Icc, ρNom] at hz
    have hρdiff : (z 0 - ρNom) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by
      have habs : |z 0 - ρNom| ≤ 21 / 20 := by
        rcases (by omega : p1 = 0 ∨ p1 = 1) with rfl | rfl <;>
          simp only [↓reduceIte, one_ne_zero] at hz <;>
          rw [abs_le] <;> constructor <;> linarith [show ρNom = 21 / 4 from rfl]
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (z 0 - ρNom)]) habs
    have hz1sq : (z 1) ^ 2 ≤ 4 := by
      have habs : |z 1| ≤ 2 := by
        rcases (by omega : p2 = 0 ∨ p2 = 1) with rfl | rfl <;>
          simp only [↓reduceIte, one_ne_zero] at hz <;> rw [abs_le] <;> constructor <;> linarith
      have hsq := sq_le_sq' (by linarith [abs_nonneg (z 1)]) habs; rw [sq_abs] at hsq; linarith
    refine ⟨by simp only [nuTrueMin, pwaAffineBound_apply]; nlinarith, ?_⟩
    simp only [nuTrueMax, pwaAffineBound_apply, a₀Max, aRhoMax, aDrhoMax]
    rcases (by omega : p1 = 0 ∨ p1 = 1) with rfl | rfl <;>
      rcases (by omega : p2 = 0 ∨ p2 = 1) with rfl | rfl <;>
      simp only [↓reduceIte, one_ne_zero] at hz ⊢ <;>
      nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2, hρdiff, hz1sq, show ρNom = 21 / 4 from rfl]
  have hcons := isConservativeBound_pwaRamping hseg
  refine ⟨hcons, pwaRamping_coverage_mem_Icc ?_ ?_ hcons⟩
  · intro z hz; simp only [box, mem_operatingBox_iff, Set.mem_Icc] at hz
    dsimp only [ρNom, nuTrueMin, nuTrueMax]
    have hρsq : (z 0 - 21 / 4) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by
      have habs : |z 0 - 21 / 4| ≤ 21 / 20 := by rw [abs_le]; constructor <;> linarith
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (z 0 - 21 / 4)]) habs
    have hz1sq : (z 1) ^ 2 ≤ 4 := by
      have habs : |z 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      have hsq := sq_le_sq' (by linarith [abs_nonneg (z 1)]) habs; rw [sq_abs] at hsq; linarith
    nlinarith
  · intro z hz; simp only [box, mem_operatingBox_iff, Set.mem_Icc] at hz
    simp only [pwaRampingBound_def, pwaSegmentIndex_def, pwaAffineBound_apply, ρNom,
      a₀Max, aRhoMax, aDrhoMax]
    split_ifs <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]

/-- Single-segment affine process heat demand `c₀ + cRho * ρ + cDrho * ρ' + cNu * ν` on
`w = (ρ, ρ', ν) : Fin 3 → ℝ` (`supplement.tex:556–566`). -/
def pwaHeatAffine (c₀ cRho cDrho cNu : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  c₀ + cRho * w 0 + cDrho * w 1 + cNu * w 2

theorem pwaHeatAffine_def (c₀ cRho cDrho cNu : ℝ) (w : Fin 3 → ℝ) :
    pwaHeatAffine c₀ cRho cDrho cNu w = c₀ + cRho * w 0 + cDrho * w 1 + cNu * w 2 := by rfl

@[simp, grind =] theorem pwaHeatAffine_apply (c₀ cRho cDrho cNu : ℝ) (w : Fin 3 → ℝ) :
    pwaHeatAffine c₀ cRho cDrho cNu w = c₀ + cRho * w 0 + cDrho * w 1 + cNu * w 2 := by rfl

/-- Active `(ρ' ≷ 0, ν ≷ 0)` quadrant index for the 4-segment PWA heat demand model. -/
noncomputable def pwaHeatSegmentIndex (w : Fin 3 → ℝ) : Fin 2 × Fin 2 :=
  (if w 1 < 0 then 0 else 1, if w 2 < 0 then 0 else 1)

theorem pwaHeatSegmentIndex_def (w : Fin 3 → ℝ) :
    pwaHeatSegmentIndex w = (if w 1 < 0 then 0 else 1, if w 2 < 0 then 0 else 1) := by rfl

/-- **4-segment piecewise-affine process heat demand** (`supplement.tex:556–567`), splitting on
`(ρ' ≷ 0, ν ≷ 0)`. -/
noncomputable def pwaHeatDemand (c₀ cRho cDrho cNu : Fin 2 × Fin 2 → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  let q := pwaHeatSegmentIndex w; pwaHeatAffine (c₀ q) (cRho q) (cDrho q) (cNu q) w

theorem pwaHeatDemand_def (c₀ cRho cDrho cNu : Fin 2 × Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    pwaHeatDemand c₀ cRho cDrho cNu w =
      (let q := pwaHeatSegmentIndex w; pwaHeatAffine (c₀ q) (cRho q) (cDrho q) (cNu q) w) := by rfl

/-- Binary indicator sum for `pwaRampingBound` parameterized by `(zRho, zDrho)`. -/
def pwaRampingIndicatorEval (a₀ aRho aDrho : Fin 2 × Fin 2 → ℝ) (zRho zDrho : ℝ)
    (z : Fin 2 → ℝ) : ℝ :=
  ∑ p : Fin 2 × Fin 2,
    quadrantIndicator zRho zDrho p.1 p.2 * pwaAffineBound (a₀ p) (aRho p) (aDrho p) z

/-- Binary indicator sum for `pwaHeatDemand` parameterized by `(zDrho, zNu)`, sharing `zDrho` with
`pwaRampingIndicatorEval` so only `1` additional binary `zNu` is needed (`2 + 1 = 3` total). -/
def pwaHeatIndicatorEval (c₀ cRho cDrho cNu : Fin 2 × Fin 2 → ℝ) (zDrho zNu : ℝ)
    (w : Fin 3 → ℝ) : ℝ :=
  ∑ q : Fin 2 × Fin 2,
    quadrantIndicator zDrho zNu q.1 q.2 * pwaHeatAffine (c₀ q) (cRho q) (cDrho q) (cNu q) w

private lemma sum_quadrantIndicator_ite_eval {f : Fin 2 × Fin 2 → ℝ} (P Q : Prop)
    [Decidable P] [Decidable Q] :
    (∑ p : Fin 2 × Fin 2,
      quadrantIndicator (if P then 0 else 1) (if Q then 0 else 1) p.1 p.2 * f p) =
      f (if P then 0 else 1, if Q then 0 else 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, quadrantIndicator_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  split_ifs <;> ring

/-- **Joint Big-$M$ exactness of 3-binary PWA ramping and heat demand (`supplement.tex:563–573`)**:
when binary indicators `(zRho, zDrho, zNu)` satisfy `Optimization.SatisfiesLowerBigM` on
`(ρ - ρNom, ρ', ν)` with `0 < ε`, the indicator sums evaluate to `pwaRampingBound` and
`pwaHeatDemand` and match the exact active affine segment on every orthant. -/
theorem pwaRamping_and_heatDemand_bigM_exact
    {ρNom ε M₁ M₂ M₃ M₄ M₅ M₆ zRho zDrho zNu : ℝ} {w : Fin 3 → ℝ}
    (a₀ aRho aDrho c₀ cRho cDrho cNu : Fin 2 × Fin 2 → ℝ) (hε : 0 < ε)
    (hRhoBin : Optimization.IsBinary zRho) (hDrhoBin : Optimization.IsBinary zDrho)
    (hNuBin : Optimization.IsBinary zNu)
    (hBigMRho : Optimization.SatisfiesLowerBigM 0 (w 0 - ρNom) ε M₁ M₂ zRho)
    (hBigMDrho : Optimization.SatisfiesLowerBigM 0 (w 1) ε M₃ M₄ zDrho)
    (hBigMNu : Optimization.SatisfiesLowerBigM 0 (w 2) ε M₅ M₆ zNu) :
    let p := pwaSegmentIndex ρNom (Fin.init w); let q := pwaHeatSegmentIndex w
    zRho = (if w 0 < ρNom then 0 else 1) ∧ zDrho = (if w 1 < 0 then 0 else 1) ∧
      zNu = (if w 2 < 0 then 0 else 1) ∧
      pwaRampingIndicatorEval a₀ aRho aDrho zRho zDrho (Fin.init w) =
        pwaRampingBound ρNom a₀ aRho aDrho (Fin.init w) ∧
      pwaRampingBound ρNom a₀ aRho aDrho (Fin.init w) =
        pwaAffineBound (a₀ p) (aRho p) (aDrho p) (Fin.init w) ∧
      pwaHeatIndicatorEval c₀ cRho cDrho cNu zDrho zNu w = pwaHeatDemand c₀ cRho cDrho cNu w ∧
      pwaHeatDemand c₀ cRho cDrho cNu w = pwaHeatAffine (c₀ q) (cRho q) (cDrho q) (cNu q) w := by
  have hzRho : zRho = if w 0 < ρNom then 0 else 1 := by
    rw [hBigMRho.eq_ite_of_pos hε hRhoBin]; split_ifs <;> [linarith; rfl; rfl; linarith]
  have hzDrho : zDrho = if w 1 < 0 then 0 else 1 := by
    rw [hBigMDrho.eq_ite_of_pos hε hDrhoBin]; split_ifs <;> [linarith; rfl; rfl; linarith]
  have hzNu : zNu = if w 2 < 0 then 0 else 1 := by
    rw [hBigMNu.eq_ite_of_pos hε hNuBin]; split_ifs <;> [linarith; rfl; rfl; linarith]
  have hinit0 : (Fin.init w) 0 = w 0 := rfl; have hinit1 : (Fin.init w) 1 = w 1 := rfl
  refine ⟨hzRho, hzDrho, hzNu, ?_, by rfl, ?_, by rfl⟩
  · simp only [pwaRampingIndicatorEval, pwaRampingBound_def, pwaSegmentIndex_def,
      hinit0, hinit1, hzRho, hzDrho]
    exact sum_quadrantIndicator_ite_eval (w 0 < ρNom) (w 1 < 0)
  · simp only [pwaHeatIndicatorEval, pwaHeatDemand_def, pwaHeatSegmentIndex_def, hzDrho, hzNu]
    exact sum_quadrantIndicator_ite_eval (w 1 < 0) (w 2 < 0)

end FourSegmentPWA

/-! ### 6-unit multi-energy case study and discretization counts (`ms.tex` Section 4.4) -/

section CaseStudyMultiEnergy

/-- Heat energy form index in `(heat, electricity, gas)`. -/ def heatForm : Fin 3 := 0
/-- Electricity energy form index in `(heat, electricity, gas)`. -/ def elecForm : Fin 3 := 1
/-- Fuel/natural-gas energy form index in `(heat, electricity, gas)`. -/ def gasForm : Fin 3 := 2
/-- Nominal thermal efficiencies from Table S5 (`79.2%, 80.8%` boilers; `48.3%–51.3%` CHPs). -/
noncomputable def caseStudyThermalEff : Fin 6 → ℝ :=
  ![792 / 1000, 808 / 1000, 483 / 1000, 493 / 1000, 503 / 1000, 513 / 1000]
/-- Nominal electric efficiencies from Table S5 (`0` boilers; `37.7%, 38.4%, 39.2%, 39.9%` CHPs). -/
noncomputable def caseStudyElecEff : Fin 6 → ℝ :=
  ![0, 0, 377 / 1000, 384 / 1000, 392 / 1000, 399 / 1000]
/-- Nominal thermal output capacities (`530 kW` for `B1, B2`; `450 kW` for `CHP1`–`CHP4`). -/
def caseStudyQMax : Fin 6 → ℝ := ![530, 530, 450, 450, 450, 450]
/-- Minimum part-load fractions (`20%` for `B1, B2`; `50%` for `CHP1`–`CHP4`). -/
noncomputable def caseStudyPartLoadFrac : Fin 6 → ℝ :=
  ![20 / 100, 20 / 100, 50 / 100, 50 / 100, 50 / 100, 50 / 100]
/-- The 6 energy conversion units `(B1, B2, CHP1, CHP2, CHP3, CHP4)` as `EnergyConverter 3`, where
`B1, B2` supply `heatForm` and `CHP1`–`CHP4` cogenerate both `heatForm` and `elecForm`. -/
noncomputable def caseStudyUnits (i : Fin 6) : EnergyConverter 3 where
  qMin := caseStudyPartLoadFrac i * caseStudyQMax i; qMax := caseStudyQMax i
  effCurve := fun q ↦ caseStudyThermalEff i * q
  carrierOut := fun e q ↦ if e = heatForm then q
    else if e = elecForm then (caseStudyElecEff i / caseStudyThermalEff i) * q else 0
  consumes := fun e ↦ decide (e = gasForm)
  supplies := fun e ↦ if i.1 < 2 then decide (e = heatForm)
    else decide (e = heatForm ∨ e = elecForm)

/-- All 6 multi-energy conversion units satisfy `EnergyConverter.IsOrdered`, with minimum thermal
part-loads `106 kW` (`B1, B2`) and `225 kW` (`CHP1`–`CHP4`) and total efficiencies `< 1`. -/
theorem caseStudyUnits_isOrdered :
    (∀ i : Fin 6, (caseStudyUnits i).IsOrdered) ∧
      (caseStudyUnits 0).qMin = 106 ∧ (caseStudyUnits 1).qMin = 106 ∧
      (caseStudyUnits 2).qMin = 225 ∧ (caseStudyUnits 3).qMin = 225 ∧
      (caseStudyUnits 4).qMin = 225 ∧ (caseStudyUnits 5).qMin = 225 ∧
      ∀ i : Fin 6, caseStudyThermalEff i + caseStudyElecEff i < 1 := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i <;>
      simp only [EnergyConverter.isOrdered_iff, caseStudyUnits, caseStudyPartLoadFrac,
        caseStudyQMax] <;> norm_num
  any_goals simp only [caseStudyUnits, caseStudyPartLoadFrac, caseStudyQMax]; norm_num
  fin_cases i <;> simp only [caseStudyThermalEff, caseStudyElecEff] <;> norm_num

/-- Exact thermal and electrical cogeneration outputs of `caseStudyUnits`: boilers (`i < 2`) supply
only heat, `CHP1`–`CHP4` (`2 ≤ i`) supply both heat and electricity, and fuel input `qIn` yields
`caseStudyThermalEff i * qIn` thermal power and `caseStudyElecEff i * qIn` electrical power. -/
theorem caseStudyUnits_cogeneration_output :
    (∀ i : Fin 6, ∀ qIn : ℝ,
      (caseStudyUnits i).carrierOut heatForm ((caseStudyUnits i).effCurve qIn) =
        caseStudyThermalEff i * qIn ∧
      (caseStudyUnits i).carrierOut elecForm ((caseStudyUnits i).effCurve qIn) =
        caseStudyElecEff i * qIn) ∧
    (∀ i : Fin 6, i.1 < 2 →
      (caseStudyUnits i).supplies heatForm = true ∧ (caseStudyUnits i).supplies elecForm = false) ∧
    (∀ i : Fin 6, 2 ≤ i.1 →
      (caseStudyUnits i).supplies heatForm = true ∧ (caseStudyUnits i).supplies elecForm = true) :=
  ⟨fun i qIn ↦ by
    have hth : caseStudyThermalEff i ≠ 0 := by fin_cases i <;> simp [caseStudyThermalEff]
    simp only [caseStudyUnits, heatForm, elecForm, Fin.isValue, Fin.reduceEq, ↓reduceIte, true_and]
    field_simp [hth],
   fun i hi ↦ by fin_cases i <;> simp_all [caseStudyUnits, heatForm, elecForm],
   fun i hi ↦ by fin_cases i <;> simp_all [caseStudyUnits, heatForm, elecForm]⟩

/-- 24-hour simultaneous scheduling problem `SchedulingProblem 3 6` for the 6-unit multi-energy
system (`ms.tex:718–778`, `supplement.tex:516–575`). Uses the exact Table S5 capacities,
efficiencies, and minimum part-load fractions (`caseStudyUnits`, with 1-segment proportional
efficiency curves) and exact Table S4 production-rate bounds `[4.2, 6.3]`, while substituting
illustrative synthetic electricity/gas prices, inflexible demands, and 4-segment PWA
ramping/heat-demand regression coefficients for the external SMARD/HECI datasets and numerical
`51×51` / `11×11×11` regression fits not printed in the manuscript. -/
noncomputable def caseStudyProblem : SchedulingProblem 3 6 where
  t₀ := 0; tf := 24; ρNom := 21 / 4; delta := 2
  rampMin := fun
    | ⟨0, _⟩, _ => -2
    | ⟨1, _⟩, z => pwaRampingBound (21 / 4) (fun _ ↦ -3) (fun _ ↦ 0) (fun _ ↦ 0) z
  rampMax := fun
    | ⟨0, _⟩, _ => 2
    | ⟨1, _⟩, z => pwaRampingBound (21 / 4) (fun p ↦ if p.1 = 0 then 5 / 2 else 7 / 2)
        (fun p ↦ if p.1 = 0 then 1 / 10 else -(1 / 10))
        (fun p ↦ if p.2 = 0 then 1 / 10 else -(1 / 10)) z
  procDem := fun e w ↦ if e = heatForm then
      pwaHeatDemand (fun _ ↦ 580) (fun _ ↦ 80) (fun q ↦ if q.1 = 0 then 15 else 25)
        (fun q ↦ if q.2 = 0 then 5 else 10) w
    else if e = elecForm then 100 else 0
  price := fun e _ ↦ if e = elecForm then 1 / 10 else if e = gasForm then 1 / 20 else 0
  inflexDem := fun e _ ↦ if e = heatForm then 390 else if e = elecForm then 200 else 0
  units := caseStudyUnits; νMin := -3; νMax := 3
  qDemProcMin := fun _ ↦ 0; qDemProcMax := fun _ ↦ 2000; ρMin := 42 / 10; ρMax := 63 / 10
  sMin := -10; sMax := 10; phiMin := -50000; phiMax := 50000
  qInMin := fun _ ↦ 0; qInMax := fun _ ↦ 2000; qOutMin := fun _ ↦ 0; qOutMax := fun _ ↦ 600
  deltaPMin := fun _ ↦ -1000; deltaPMax := fun _ ↦ 1000

private def caseStudySteadyQOut : Fin 6 → ℝ := ![0, 265, 450, 450, 0, 225]
private noncomputable def caseStudySteadyQIn (i : Fin 6) : ℝ :=
  caseStudySteadyQOut i / caseStudyThermalEff i
private noncomputable def caseStudySteadyElecGen : ℝ :=
  ∑ i : Fin 6, (caseStudyElecEff i / caseStudyThermalEff i) * caseStudySteadyQOut i
private def caseStudySteadyZOn : Fin 6 → ℝ := ![0, 1, 1, 1, 0, 1]
private noncomputable def caseStudySteadyCostRate : ℝ :=
  (1 / 20 : ℝ) * (∑ i : Fin 6, caseStudySteadyQIn i) + (1 / 10 : ℝ) * (300 - caseStudySteadyElecGen)
/-- Steady-state multi-energy trajectory operating `B2` at `265 kW`, `CHP1, CHP2` at full load
`450 kW`, `CHP4` at minimum part-load `225 kW`, and `B1, CHP3` off over `[0, 24]`, exporting excess
cogenerated CHP electricity (`deltaP elecForm = 300 - caseStudySteadyElecGen < 0`) to the grid. -/
noncomputable def caseStudySteadyTrajectory : SchedulingTrajectory 3 6 where
  ν := fun _ ↦ 0; ρ := fun _ ↦ 21 / 4; S := fun _ ↦ 0; phi := fun t ↦ caseStudySteadyCostRate * t
  qDemProc := fun e _ ↦ if e = heatForm then 1000 else if e = elecForm then 100 else 0
  qIn := fun i _ ↦ caseStudySteadyQIn i; qOut := fun i _ ↦ caseStudySteadyQOut i
  deltaP := fun e _ ↦ if e = elecForm then 300 - caseStudySteadyElecGen else 0
  zOn := fun i _ ↦ caseStudySteadyZOn i
/-- `caseStudyProblem` satisfies `SchedulingProblem.IsWellPosed`. -/
theorem caseStudyProblem_isWellPosed : caseStudyProblem.IsWellPosed :=
  SchedulingProblem.isWellPosed_iff.mpr
    ⟨by norm_num [caseStudyProblem], by norm_num [caseStudyProblem], caseStudyUnits_isOrdered.1⟩
private lemma sum_filter_eq_sum_cond {α : Type*} [Fintype α] (p : α → Bool) (f : α → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ p i), f i) = ∑ i, cond (p i) (f i) 0 := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; cases p i <;> simp

/-- `caseStudySteadyTrajectory` is feasible for `caseStudyProblem` (`IsSchedulingFeasible`), with
cyclic storage balance `S 24 = S 0`. -/
theorem caseStudySteadyTrajectory_isFeasible :
    IsSchedulingFeasible caseStudyProblem caseStudySteadyTrajectory ∧
      caseStudySteadyTrajectory.S 24 = caseStudySteadyTrajectory.S 0 := by
  have hrate_bounds : 0 ≤ caseStudySteadyCostRate ∧ caseStudySteadyCostRate ≤ 500 := by
    simp only [caseStudySteadyCostRate, caseStudySteadyElecGen, Fin.sum_univ_six,
      caseStudySteadyQIn, caseStudySteadyQOut, caseStudyThermalEff, caseStudyElecEff]; norm_num
  refine ⟨isSchedulingFeasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rfl⟩
  · rw [isTrajectoryBounded_iff]; intro t ht
    simp only [SchedulingProblem.mem_horizon_iff, caseStudyProblem] at ht
    refine ⟨by norm_num [caseStudySteadyTrajectory, caseStudyProblem],
      by norm_num [caseStudySteadyTrajectory, caseStudyProblem],
      by norm_num [caseStudySteadyTrajectory, caseStudyProblem], ?_, ?_, ?_⟩
    · dsimp only [caseStudySteadyTrajectory, caseStudyProblem]
      exact ⟨by nlinarith [hrate_bounds.1, ht.1], by nlinarith [hrate_bounds.2, ht.2]⟩
    · intro e; fin_cases e <;>
        simp [caseStudySteadyTrajectory, caseStudyProblem, caseStudySteadyElecGen,
          Fin.sum_univ_six, caseStudySteadyQOut, caseStudyThermalEff, caseStudyElecEff,
          heatForm, elecForm] <;> norm_num
    · intro i; fin_cases i <;>
        simp only [caseStudySteadyTrajectory, caseStudyProblem, caseStudySteadyQIn,
          caseStudySteadyQOut, caseStudyThermalEff, Set.mem_Icc] <;> norm_num
  · rw [isDynamicRamping_iff]; intro t _
    refine ⟨fun k ↦ by
        dsimp only [caseStudyProblem, caseStudySteadyTrajectory] at k ⊢
        fin_cases k <;> simp [iteratedDeriv_one],
      by simp [caseStudySteadyTrajectory, caseStudyProblem, iteratedDeriv_const], fun k ↦ ?_⟩
    fin_cases k
    · change iteratedDeriv 1 (fun _ ↦ (21 / 4 : ℝ)) t ∈ Set.Icc (-2) 2; simp [iteratedDeriv_const]
    · let z₀ := Dynamics.integratorChainState 2 (fun _ ↦ (21 / 4 : ℝ)) t
      have hz0 : z₀ 0 = 21 / 4 := by simp [z₀]
      have hz1 : z₀ 1 = 0 := by simp [z₀, iteratedDeriv_const]
      change iteratedDeriv 2 (fun _ ↦ (21 / 4 : ℝ)) t ∈
        Set.Icc (pwaRampingBound (21 / 4) (fun _ ↦ -3) (fun _ ↦ 0) (fun _ ↦ 0) z₀)
          (pwaRampingBound (21 / 4) (fun p ↦ if p.1 = 0 then 5 / 2 else 7 / 2)
            (fun p ↦ if p.1 = 0 then 1 / 10 else -(1 / 10))
            (fun p ↦ if p.2 = 0 then 1 / 10 else -(1 / 10)) z₀)
      rw [iteratedDeriv_const, pwaRampingBound_def, pwaRampingBound_def, pwaSegmentIndex_def,
        pwaAffineBound_apply, pwaAffineBound_apply, hz0, hz1]; norm_num
  · rw [isProcessDemand_iff]; intro t _ e; fin_cases e
    · let w₀ : Fin 3 → ℝ :=
        Fin.snoc (α := fun _ ↦ ℝ) (Dynamics.integratorChainState 2 (fun _ ↦ (21 / 4 : ℝ)) t) 0
      have hw0 : w₀ 0 = 21 / 4 := by simp [w₀]
      have hw1 : w₀ 1 = 0 := by simp [w₀, Fin.snoc, iteratedDeriv_const]
      have hw2 : w₀ 2 = 0 := Fin.snoc_last (α := fun _ ↦ ℝ) 0 _
      change (1000 : ℝ) = pwaHeatDemand (fun _ ↦ 580) (fun _ ↦ 80)
        (fun q ↦ if q.1 = 0 then 15 else 25) (fun q ↦ if q.2 = 0 then 5 else 10) w₀
      rw [pwaHeatDemand_def, pwaHeatSegmentIndex_def, pwaHeatAffine_apply, hw0, hw1, hw2]; norm_num
    · rfl
    · rfl
  · rw [isProductStorage_iff]; intro t _
    simpa [caseStudySteadyTrajectory, caseStudyProblem] using hasDerivAt_const t (0 : ℝ)
  · rw [isEnergyCost_iff]; intro t _
    have hrhs : (∑ e : Fin 3, caseStudyProblem.price e t *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (caseStudyProblem.units i).consumes e),
            caseStudySteadyTrajectory.qIn i t) +
          caseStudySteadyTrajectory.deltaP e t)) = caseStudySteadyCostRate := by
      simp_rw [sum_filter_eq_sum_cond]; rw [Fin.sum_univ_three]
      simp only [caseStudyProblem, caseStudySteadyTrajectory, caseStudyUnits, heatForm, elecForm,
        gasForm, Fin.isValue, Fin.reduceEq, ↓reduceIte, decide_false, decide_true, Bool.cond_false,
        Bool.cond_true, Finset.sum_const_zero, zero_add, zero_mul, add_zero]
      dsimp only [caseStudySteadyCostRate]; ring
    rw [hrhs]
    simpa [caseStudySteadyTrajectory] using (hasDerivAt_id' t).const_mul caseStudySteadyCostRate
  · rw [isUnitOperating_iff]; intro i t _
    have hbin : Optimization.IsBinary (caseStudySteadyZOn i) := by
      fin_cases i <;> simp [caseStudySteadyZOn, Optimization.isBinary_iff]
    have heff : caseStudySteadyQOut i = (caseStudyUnits i).effCurve (caseStudySteadyQIn i) := by
      have hpos : caseStudyThermalEff i ≠ 0 := by fin_cases i <;> simp [caseStudyThermalEff]
      simp only [caseStudyUnits, caseStudySteadyQIn]; exact (mul_div_cancel₀ _ hpos).symm
    have hbounds : caseStudySteadyZOn i * (caseStudyUnits i).qMin ≤ caseStudySteadyQOut i ∧
        caseStudySteadyQOut i ≤ caseStudySteadyZOn i * (caseStudyUnits i).qMax := by
      fin_cases i <;> simp only [caseStudySteadyZOn, caseStudySteadyQOut, caseStudyUnits,
        caseStudyPartLoadFrac, caseStudyQMax] <;> norm_num
    exact ⟨hbin, heff, hbounds⟩
  · rw [isEnergyBalanced_iff]; intro e t _
    simp_rw [sum_filter_eq_sum_cond, caseStudySteadyTrajectory, caseStudySteadyElecGen,
      Fin.sum_univ_six]
    fin_cases e <;>
      dsimp [caseStudyProblem, caseStudyUnits, heatForm, elecForm, caseStudySteadyQOut,
        caseStudyElecEff, caseStudyThermalEff] <;> norm_num

/-- Total orthogonal-collocation point count `elemPerHour * collPtsPerElem * horizonHours`. -/
def collocationPointCount (elemPerHour collPtsPerElem horizonHours : ℕ) : ℕ :=
  elemPerHour * collPtsPerElem * horizonHours
/-- Total MILP binary count `(unitCount + rampBinCount + extraHeatBinCount) * horizonHours`. -/
def milpBinaryCount (unitCount rampBinCount extraHeatBinCount horizonHours : ℕ) : ℕ :=
  (unitCount + rampBinCount + extraHeatBinCount) * horizonHours

/-- Exact orthogonal-collocation (`2 * 3 * 24 = 144`, `timeGridStep 0 24 48 = 1/2`) and hourly MILP
binary (`(6 + 2 + 1) * 24 = 216`) identities from `ms.tex:732–738` and `supplement.tex:570–575`. -/
theorem caseStudy_collocation_and_binary_counts :
    collocationPointCount 2 3 24 = 144 ∧ milpBinaryCount 6 2 1 24 = 216 ∧
      Dynamics.timeGridStep 0 24 48 = 1 / 2 ∧ Dynamics.timeGridStep 0 24 24 = 1 :=
  ⟨by rfl, by rfl, by simp [Dynamics.timeGridStep_apply]; norm_num,
    by simp [Dynamics.timeGridStep_apply]⟩
end CaseStudyMultiEnergy
end Papers.arxiv_2205_14598
end
