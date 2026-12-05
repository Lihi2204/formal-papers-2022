module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Petrella, Remi Abgrall, Siddhartha
   Mishra, "On the discrete equation model for compressible multiphase fluid flows",
   arXiv:2204.01083, https://arxiv.org/abs/2204.01083, DOI:
   https://doi.org/10.1016/j.jcp.2023.111974. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IntervalClamp
public import PaperLib.Probability.Copula.Measure

import TauCeti.MeasureTheory.Measure.Real

/-!
# Interface Probability Coefficients and Local Convexity for Two-Phase Flow

Measure-theoretic and convex-analytic theory of two-point cell-interface probability matrices for
one-dimensional two-phase discrete equation models (`arXiv:2204.01083v1`). We construct canonical
two-point interface probabilities `interfaceEventProb` and marginal volume fractions `eventVolFrac`
on arbitrary probability spaces, connect consistent `2 × 2` matrices to bivariate Fréchet–Hoeffding
copula bounds and mixtures (`Copula.frechetUpper`, `Copula.frechetLower`, `Copula.mix`), establish
extremal bounds for stratified (`stratifiedProb`) and dispersed (`dispersedProb`) regimes, prove the
local convexity theorem (`oneParamProb`) with phase-independent `r ∈ [0, 1]`, exhibit the concrete
standing-hypothesis witness `interfaceEventProb_nonvacuity_witness`, and derive nearly-pure phase
evaluations and `1`-Lipschitz clamping bounds via `Real.clampUnit`.

## Main declarations

* `Papers.«arxiv-2204.01083».IsSaturatedVolFrac`,
  `Papers.«arxiv-2204.01083».interfaceEventProb`, `Papers.«arxiv-2204.01083».eventVolFrac`,
  `Papers.«arxiv-2204.01083».literalDisplayEventProb`,
  `Papers.«arxiv-2204.01083».exists_open_nonmixing_saturated_literalDisplay_ne`,
  `Papers.«arxiv-2204.01083».max_sub_zero_add_min`.
* `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb`,
  `Papers.«arxiv-2204.01083».IsConsistentInterfaceProb`,
  `Papers.«arxiv-2204.01083».consistentInterfaceProb_of_marginallyConsistent_of_saturated`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_isConsistentInterfaceProb`,
  `Papers.«arxiv-2204.01083».stratifiedProb`, `Papers.«arxiv-2204.01083».dispersedProb`,
  `Papers.«arxiv-2204.01083».comonotonePhaseEvent`,
  `Papers.«arxiv-2204.01083».countermonotonePhaseEvent`.
* `Papers.«arxiv-2204.01083».oneParamProb`,
  `Papers.«arxiv-2204.01083».interfaceMinVolFrac`,
  `Papers.«arxiv-2204.01083».exists_mem_Icc_oneParamProb_eq`,
  `Papers.«arxiv-2204.01083».exists_mem_Icc_convex_interface_prob`,
  `Papers.«arxiv-2204.01083».exists_mem_Icc_interfaceEventProb_eq_oneParamProb`,
  `Papers.«arxiv-2204.01083».setOf_isConsistentInterfaceProb_eq_image`,
  `Papers.«arxiv-2204.01083».existsUnique_mem_Icc_oneParamProb_eq`,
  `Papers.«arxiv-2204.01083».copulaLeftPhaseEvent`,
  `Papers.«arxiv-2204.01083».copulaRightPhaseEvent`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_measure_mix_frechet`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_nonvacuity_witness`.
* `Papers.«arxiv-2204.01083».isSaturatedVolFrac_of_nearlyPure`,
  `Papers.«arxiv-2204.01083».oneParamProb_singlePhase_region`,
  `Papers.«arxiv-2204.01083».oneParamProb_pure_singlePhase`,
  `Papers.«arxiv-2204.01083».oneParamProb_sharpInterface`,
  `Papers.«arxiv-2204.01083».oneParamProb_pure_sharpInterface`,
  `Papers.«arxiv-2204.01083».abs_clampUnit_add_mul_sub_le`,
  `Papers.«arxiv-2204.01083».clampUnit_zero_add_mul_of_nonpos`,
  `Papers.«arxiv-2204.01083».clampUnit_one_add_mul_of_nonneg`,
  `Papers.«arxiv-2204.01083».ae_mem_Icc_and_abs_sub_le_of_clampUnit`,
  `Papers.«arxiv-2204.01083».integrable_abs_clampUnit_sub`,
  `Papers.«arxiv-2204.01083».integral_abs_clampUnit_sub_le_of_integrable`,
  `Papers.«arxiv-2204.01083».integral_abs_clampUnit_sub_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.01083v1`):
* `\label{sec:onePar}`, `\label{Prob_def}`: `Papers.«arxiv-2204.01083».interfaceEventProb`,
  `Papers.«arxiv-2204.01083».eventVolFrac`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_eq_sdiff_of_ne`,
  `Papers.«arxiv-2204.01083».literalDisplayEventProb`,
  `Papers.«arxiv-2204.01083».literalDisplayEventProb_eq_interfaceEventProb_diag`,
  `Papers.«arxiv-2204.01083».exists_open_nonmixing_saturated_literalDisplay_ne`.
* `\label{vol}`, `\label{ConsistencyCondsA}`, `\label{Condi}`, `\label{Condi+1}`,
  `\label{ConsistencyConds}`, `\label{Condmin}`, `\label{Condmax}`:
  `Papers.«arxiv-2204.01083».IsSaturatedVolFrac`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb`,
  `Papers.«arxiv-2204.01083».IsConsistentInterfaceProb`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.diag_le_min`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.max_sub_le_offDiag`,
  `Papers.«arxiv-2204.01083».isConsistentInterfaceProb_iff_isMarginallyConsistentProb`,
  `Papers.«arxiv-2204.01083».consistentInterfaceProb_of_marginallyConsistent_of_saturated`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_isConsistentInterfaceProb`.
* `\label{Rem:Strat}`, `\label{AS_prob}`, `\label{Fig:Strat}`, `\label{Prop:NewProbs}`,
  `\label{NewProbs}`, `\label{Condmin2}`, `\label{Condmax2}`, `\label{Rem:Disp}`,
  `\label{Fig:Disp}`, `\label{Rem:Rel}`, `\label{Rel-pp}`, `\label{Rel-pq}`:
  `Papers.«arxiv-2204.01083».stratifiedProb`,
  `Papers.«arxiv-2204.01083».isConsistentInterfaceProb_stratifiedProb`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.diag_eq_stratifiedProb_iff`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.offDiag_eq_stratifiedProb_iff`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.eq_stratifiedProb_of_diag_eq`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.eq_stratifiedProb_of_offDiag_eq`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_comonotonePhaseEvent`,
  `Papers.«arxiv-2204.01083».stratifiedProb_diag_eq_frechetUpper`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.offDiag_le_min`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.max_sub_le_diag`,
  `Papers.«arxiv-2204.01083».dispersedProb`,
  `Papers.«arxiv-2204.01083».isConsistentInterfaceProb_dispersedProb`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.diag_eq_dispersedProb_iff`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.diag_mem_Icc_of_ne`,
  `Papers.«arxiv-2204.01083».IsMarginallyConsistentProb.offDiag_mem_Icc_of_ne`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_countermonotonePhaseEvent`,
  `Papers.«arxiv-2204.01083».dispersedProb_diag_eq_frechetLower`.
* `\label{Thm:Convex}`, `\label{eq:r_probs}`, `\label{Convex-pp}`, `\label{Convex-pq}`,
  `\label{appendix:Proof}`, `\label{fact}`, `\label{almost_r}`, `\label{r}`, `\label{den}`,
  `\label{nom}`, `\label{r_equiv}`, `\label{independence}`, `\label{pro_change}`,
  `\label{max_change}`, `\label{min_change}`: `Papers.«arxiv-2204.01083».max_sub_zero_add_min`,
  `Papers.«arxiv-2204.01083».oneParamProb`,
  `Papers.«arxiv-2204.01083».interfaceMinVolFrac`,
  `Papers.«arxiv-2204.01083».exists_mem_Icc_oneParamProb_eq`,
  `Papers.«arxiv-2204.01083».exists_mem_Icc_convex_interface_prob`,
  `Papers.«arxiv-2204.01083».exists_mem_Icc_interfaceEventProb_eq_oneParamProb`,
  `Papers.«arxiv-2204.01083».isConsistentInterfaceProb_oneParamProb`,
  `Papers.«arxiv-2204.01083».setOf_isConsistentInterfaceProb_eq_image`,
  `Papers.«arxiv-2204.01083».oneParamProb_diag_eq_mix_frechet`,
  `Papers.«arxiv-2204.01083».copulaLeftPhaseEvent`,
  `Papers.«arxiv-2204.01083».copulaRightPhaseEvent`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_measure_mix_frechet`,
  `Papers.«arxiv-2204.01083».interfaceEventProb_nonvacuity_witness`,
  `Papers.«arxiv-2204.01083».quotient_offDiag_eq_swap`,
  `Papers.«arxiv-2204.01083».quotient_offDiag_eq_quotient_diag`,
  `Papers.«arxiv-2204.01083».existsUnique_mem_Icc_oneParamProb_eq`,
  `Papers.«arxiv-2204.01083».stratifiedProb_eq_dispersedProb_iff`.
* Section 5.2 pure / nearly-pure phase identities and `\label{eps}` clamping transition (using
  canonical `Real.clampUnit` from `PaperLib.Analysis.SpecialFunctions.IntervalClamp`):
  `Papers.«arxiv-2204.01083».isSaturatedVolFrac_of_nearlyPure`,
  `Papers.«arxiv-2204.01083».oneParamProb_singlePhase_region`,
  `Papers.«arxiv-2204.01083».oneParamProb_pure_singlePhase`,
  `Papers.«arxiv-2204.01083».oneParamProb_sharpInterface`,
  `Papers.«arxiv-2204.01083».oneParamProb_pure_sharpInterface`,
  `Papers.«arxiv-2204.01083».abs_clampUnit_add_mul_sub_le`,
  `Papers.«arxiv-2204.01083».clampUnit_zero_add_mul_of_nonpos`,
  `Papers.«arxiv-2204.01083».clampUnit_one_add_mul_of_nonneg`,
  `Papers.«arxiv-2204.01083».ae_mem_Icc_and_abs_sub_le_of_clampUnit`,
  `Papers.«arxiv-2204.01083».integrable_abs_clampUnit_sub`,
  `Papers.«arxiv-2204.01083».integral_abs_clampUnit_sub_le_of_integrable`,
  `Papers.«arxiv-2204.01083».integral_abs_clampUnit_sub_le`.

## Formalization notes

* Statement discrepancy in `arXiv:2204.01083v1`, Section 3 (`\label{Prob_def}`, lines 432 and 440):
  `\mathcal{P}[\Sigma_p, \Sigma_q]` (`p ≠ q`) is printed as
  `\mathcal{P}[\{X^{(p)}(x^+) = 1, X^{(q)}(x^-) = 0\}]`, whereas Appendix A (line 1456) and
  (`\label{Condi}`)–(`\label{Condi+1}`) use `\{X^{(p)}(x^-) = 1, X^{(p)}(x^+) = 0\}`. Under a binary
  left partition, `ER p ∩ (EL q)ᶜ = EL p ∩ ER p`
  (`literalDisplayEventProb_eq_interfaceEventProb_diag`), violating `\label{Condi}` on open
  non-mixing saturated phase domains under `unitUniformMeasure`
  (`exists_open_nonmixing_saturated_literalDisplay_ne`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2204_01083

private lemma fin2_eq_zero_or_one (p : Fin 2) : p = 0 ∨ p = 1 := by fin_cases p <;> simp
private lemma fin2_cases_ne {p q : Fin 2} (hpq : p ≠ q) : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  rcases fin2_eq_zero_or_one p with rfl | rfl <;>
    rcases fin2_eq_zero_or_one q with rfl | rfl <;> simp_all
private lemma fin2_one_sub_eq_of_ne {p q : Fin 2} (hpq : p ≠ q) : 1 - p = q := by
  rcases fin2_cases_ne hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
private lemma fin2_ne_one_sub (p : Fin 2) : p ≠ 1 - p := by
  rcases fin2_eq_zero_or_one p with rfl | rfl <;> decide

private lemma compl_eq_of_binary_partition {Ω : Type*} {E : Fin 2 → Set Ω}
    (hdisj : Disjoint (E 0) (E 1)) (huniv : E 0 ∪ E 1 = Set.univ)
    {p q : Fin 2} (hpq : p ≠ q) : (E q)ᶜ = E p := by
  have hd : Disjoint (E p) (E q) := by
    rcases fin2_cases_ne hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hdisj, hdisj.symm]
  have hu : E p ∪ E q = Set.univ := by
    rcases fin2_cases_ne hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huniv, union_comm _ _ ▸ huniv]
  ext ω; simp only [Set.mem_compl_iff]
  exact ⟨fun h ↦ (hu ▸ Set.mem_univ ω).resolve_right h, fun hp hq ↦ Set.disjoint_left.mp hd hp hq⟩

/-! ### 1. Volume-Fraction Saturation and Measure-Theoretic Interface Probabilities -/

/-- Two-phase **saturation condition** on `α : Fin 2 → ℝ`: `α p ∈ [0, 1]` and `α 0 + α 1 = 1`. -/
def IsSaturatedVolFrac (α : Fin 2 → ℝ) : Prop := (∀ p, α p ∈ Set.Icc 0 1) ∧ α 0 + α 1 = 1
theorem isSaturatedVolFrac_def (α : Fin 2 → ℝ) :
    IsSaturatedVolFrac α ↔ (∀ p, α p ∈ Set.Icc 0 1) ∧ α 0 + α 1 = 1 := Iff.rfl
@[simp, grind =] theorem isSaturatedVolFrac_iff {α : Fin 2 → ℝ} :
    IsSaturatedVolFrac α ↔ (∀ p, α p ∈ Set.Icc 0 1) ∧ α 0 + α 1 = 1 := Iff.rfl

namespace IsSaturatedVolFrac
theorem mem_Icc {α : Fin 2 → ℝ} (hα : IsSaturatedVolFrac α) (p : Fin 2) : α p ∈ Set.Icc 0 1 :=
  hα.1 p
theorem nonneg {α : Fin 2 → ℝ} (hα : IsSaturatedVolFrac α) (p : Fin 2) : 0 ≤ α p := (hα.1 p).1
theorem le_one {α : Fin 2 → ℝ} (hα : IsSaturatedVolFrac α) (p : Fin 2) : α p ≤ 1 := (hα.1 p).2
theorem add_eq_one {α : Fin 2 → ℝ} (hα : IsSaturatedVolFrac α) : α 0 + α 1 = 1 := hα.2
theorem add_eq_one_of_ne {α : Fin 2 → ℝ} {p q : Fin 2}
    (hα : IsSaturatedVolFrac α) (hpq : p ≠ q) : α p + α q = 1 := by
  rcases fin2_cases_ne hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hα.2, add_comm (α 1) (α 0) ▸ hα.2]
theorem eq_one_sub_of_ne {α : Fin 2 → ℝ} {p q : Fin 2}
    (hα : IsSaturatedVolFrac α) (hpq : p ≠ q) : α p = 1 - α q := by
  linarith [hα.add_eq_one_of_ne hpq]
theorem of_nonneg_of_add_eq_one {α : Fin 2 → ℝ}
    (h0 : ∀ p, 0 ≤ α p) (hsum : α 0 + α 1 = 1) : IsSaturatedVolFrac α :=
  ⟨fun p ↦ ⟨h0 p, by rcases fin2_eq_zero_or_one p with rfl | rfl <;> linarith [h0 0, h0 1]⟩, hsum⟩
end IsSaturatedVolFrac

section EventProb

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Canonical two-point interface probability `μ.real (EL p ∩ ER q)` of phase `p` on the left and
phase `q` on the right of an interface under a measure `μ`. -/
def interfaceEventProb (μ : Measure Ω) (EL ER : Fin 2 → Set Ω) (p q : Fin 2) : ℝ :=
  μ.real (EL p ∩ ER q)
theorem interfaceEventProb_def (μ : Measure Ω) (EL ER : Fin 2 → Set Ω) (p q : Fin 2) :
    interfaceEventProb μ EL ER p q = μ.real (EL p ∩ ER q) := (rfl)

/-- Marginal phase volume fraction `μ.real (E p)` associated with phase events `E`. -/
def eventVolFrac (μ : Measure Ω) (E : Fin 2 → Set Ω) (p : Fin 2) : ℝ := μ.real (E p)
theorem eventVolFrac_def (μ : Measure Ω) (E : Fin 2 → Set Ω) (p : Fin 2) :
    eventVolFrac μ E p = μ.real (E p) := (rfl)

/-- Literal display event probability `μ.real (ER p ∩ (EL q)ᶜ)` corresponding to the printed event
`{X^{(p)}(x^+) = 1, X^{(q)}(x^-) = 0}`. -/
def literalDisplayEventProb (μ : Measure Ω) (EL ER : Fin 2 → Set Ω) (p q : Fin 2) : ℝ :=
  μ.real (ER p ∩ (EL q)ᶜ)
theorem literalDisplayEventProb_def (μ : Measure Ω) (EL ER : Fin 2 → Set Ω) (p q : Fin 2) :
    literalDisplayEventProb μ EL ER p q = μ.real (ER p ∩ (EL q)ᶜ) := (rfl)

theorem interfaceEventProb_nonneg (μ : Measure Ω) (EL ER : Fin 2 → Set Ω) (p q : Fin 2) :
    0 ≤ interfaceEventProb μ EL ER p q := measureReal_nonneg

/-- Single-indicator cross-phase formula (`p ≠ q`). -/
theorem interfaceEventProb_eq_sdiff_of_ne (μ : Measure Ω) {EL ER : Fin 2 → Set Ω}
    (hER_disj : Disjoint (ER 0) (ER 1)) (hER_univ : ER 0 ∪ ER 1 = Set.univ)
    {p q : Fin 2} (hpq : p ≠ q) : interfaceEventProb μ EL ER p q = μ.real (EL p \ ER p) := by
  rw [interfaceEventProb_def, ← compl_eq_of_binary_partition hER_disj hER_univ hpq.symm]; rfl

/-- Under a measurable binary phase partition `E`, `eventVolFrac μ E` is saturated. -/
theorem isSaturatedVolFrac_eventVolFrac (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Fin 2 → Set Ω} (hE_meas : ∀ p, MeasurableSet (E p))
    (hE_disj : Disjoint (E 0) (E 1)) (hE_univ : E 0 ∪ E 1 = Set.univ) :
    IsSaturatedVolFrac (eventVolFrac μ E) := by
  refine IsSaturatedVolFrac.of_nonneg_of_add_eq_one (fun _ ↦ measureReal_nonneg) ?_
  rw [eventVolFrac_def, eventVolFrac_def, ← measureReal_union hE_disj (hE_meas 1),
    hE_univ, probReal_univ]

/-- Left (row) marginal identity (`p ≠ q`). -/
theorem interfaceEventProb_add_eq_eventVolFrac_left (μ : Measure Ω) [IsProbabilityMeasure μ]
    {EL ER : Fin 2 → Set Ω} (hEL_meas : ∀ r, MeasurableSet (EL r))
    (hER_meas : ∀ r, MeasurableSet (ER r)) (hER_disj : Disjoint (ER 0) (ER 1))
    (hER_univ : ER 0 ∪ ER 1 = Set.univ) {p q : Fin 2} (hpq : p ≠ q) :
    interfaceEventProb μ EL ER p p + interfaceEventProb μ EL ER p q = eventVolFrac μ EL p := by
  have hd : Disjoint (ER p) (ER q) := by
    rcases fin2_cases_ne hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hER_disj, hER_disj.symm]
  have hu : ER p ∪ ER q = Set.univ := by
    rcases fin2_cases_ne hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hER_univ, union_comm _ _ ▸ hER_univ]
  rw [interfaceEventProb_def, interfaceEventProb_def, eventVolFrac_def,
    ← measureReal_union (hd.mono Set.inter_subset_right Set.inter_subset_right)
      ((hEL_meas p).inter (hER_meas q)), ← Set.inter_union_distrib_left, hu, Set.inter_univ]

/-- Right (column) marginal identity (`p ≠ q`). -/
theorem interfaceEventProb_add_eq_eventVolFrac_right (μ : Measure Ω) [IsProbabilityMeasure μ]
    {EL ER : Fin 2 → Set Ω} (hEL_meas : ∀ r, MeasurableSet (EL r))
    (hER_meas : ∀ r, MeasurableSet (ER r)) (hEL_disj : Disjoint (EL 0) (EL 1))
    (hEL_univ : EL 0 ∪ EL 1 = Set.univ) {p q : Fin 2} (hpq : p ≠ q) :
    interfaceEventProb μ EL ER p p + interfaceEventProb μ EL ER q p = eventVolFrac μ ER p := by
  have hsymm : ∀ a b, interfaceEventProb μ EL ER a b = interfaceEventProb μ ER EL b a := fun a b ↦
    by rw [interfaceEventProb_def, interfaceEventProb_def, Set.inter_comm]
  rw [hsymm p p, hsymm q p]
  exact interfaceEventProb_add_eq_eventVolFrac_left μ hER_meas hEL_meas hEL_disj hEL_univ hpq

/-- Under a binary left phase partition `EL`, for `p ≠ q` the literal printed event probability
`literalDisplayEventProb μ EL ER p q` collapses to `interfaceEventProb μ EL ER p p`. -/
theorem literalDisplayEventProb_eq_interfaceEventProb_diag (μ : Measure Ω)
    {EL ER : Fin 2 → Set Ω} (hEL_disj : Disjoint (EL 0) (EL 1))
    (hEL_univ : EL 0 ∪ EL 1 = Set.univ) {p q : Fin 2} (hpq : p ≠ q) :
    literalDisplayEventProb μ EL ER p q = interfaceEventProb μ EL ER p p := by
  rw [literalDisplayEventProb_def, interfaceEventProb_def,
    compl_eq_of_binary_partition hEL_disj hEL_univ hpq, Set.inter_comm]

end EventProb

private lemma measureReal_Iio_unitUniformMeasure_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : unitUniformMeasure.real (Set.Iio x) = x := by
  have hd : Disjoint (Set.Iio x) ({x} : Set ℝ) := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  have hu := measureReal_union (μ := unitUniformMeasure) hd (measurableSet_singleton x)
  have hs : unitUniformMeasure.real ({x} : Set ℝ) = 0 := by
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  rw [Set.Iio_union_right, measureReal_Iic_unitUniformMeasure_of_mem_Icc hx, hs, add_zero] at hu
  exact hu.symm

private lemma measureReal_Ici_unitUniformMeasure_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : unitUniformMeasure.real (Set.Ici x) = 1 - x := by
  have hd : Disjoint (Set.Iio x) (Set.Ici x) :=
    Set.disjoint_left.mpr fun _ hlt hge ↦ not_lt_of_ge hge hlt
  have hu := measureReal_union (μ := unitUniformMeasure) hd measurableSet_Ici
  rw [Set.Iio_union_Ici, probReal_univ, measureReal_Iio_unitUniformMeasure_of_mem_Icc hx] at hu
  linarith

/-- Comonotone unit-interval phase partition: `(-∞, α 0)` and `[α 0, ∞)`. -/
def comonotonePhaseEvent (α : Fin 2 → ℝ) (p : Fin 2) : Set ℝ :=
  if p = 0 then Set.Iio (α 0) else Set.Ici (α 0)
theorem comonotonePhaseEvent_def (α : Fin 2 → ℝ) (p : Fin 2) :
    comonotonePhaseEvent α p = if p = 0 then Set.Iio (α 0) else Set.Ici (α 0) := (rfl)
@[simp, grind =] theorem comonotonePhaseEvent_zero (α : Fin 2 → ℝ) :
    comonotonePhaseEvent α 0 = Set.Iio (α 0) := (rfl)
@[simp, grind =] theorem comonotonePhaseEvent_one (α : Fin 2 → ℝ) :
    comonotonePhaseEvent α 1 = Set.Ici (α 0) := (rfl)
private lemma partition_comonotonePhaseEvent (α : Fin 2 → ℝ) :
    (∀ p, MeasurableSet (comonotonePhaseEvent α p)) ∧
      Disjoint (comonotonePhaseEvent α 0) (comonotonePhaseEvent α 1) ∧
      comonotonePhaseEvent α 0 ∪ comonotonePhaseEvent α 1 = Set.univ :=
  ⟨fun p ↦ by rcases fin2_eq_zero_or_one p with rfl | rfl; exacts [measurableSet_Iio,
      measurableSet_Ici],
    Set.disjoint_left.mpr fun _ hlt hge ↦ not_lt_of_ge hge hlt, Set.Iio_union_Ici⟩
/-- Under saturation, `comonotonePhaseEvent α` has marginal volume fraction `α` under
`unitUniformMeasure`. -/
theorem eventVolFrac_comonotonePhaseEvent {α : Fin 2 → ℝ} (hα : IsSaturatedVolFrac α)
    (p : Fin 2) : eventVolFrac unitUniformMeasure (comonotonePhaseEvent α) p = α p := by
  rcases fin2_eq_zero_or_one p with rfl | rfl
  · exact measureReal_Iio_unitUniformMeasure_of_mem_Icc (hα.mem_Icc 0)
  · rw [eventVolFrac_def, comonotonePhaseEvent_one,
      measureReal_Ici_unitUniformMeasure_of_mem_Icc (hα.mem_Icc 0),
      hα.eq_one_sub_of_ne (by decide : (1 : Fin 2) ≠ 0)]

/-- Concrete genuine witness on `ProbabilityTheory.unitUniformMeasure`: open non-mixing
closure-saturated phase domains `D₀ = (0, 1/2)` and `D₁ = (1/2, 1)` inside `(0, 1)` agree a.e. with
a measurable binary partition `EL`, yet for `ER = EL` the literal printed cross-phase event yields
`interfaceEventProb ... 0 0 + literalDisplayEventProb ... 0 1 = 1 ≠ 1 / 2 = eventVolFrac ... 0`. -/
theorem exists_open_nonmixing_saturated_literalDisplay_ne :
    ∃ (D₀ D₁ : Set ℝ) (EL : Fin 2 → Set ℝ),
      IsOpen D₀ ∧ IsOpen D₁ ∧ D₀ ⊆ Set.Ioo (0 : ℝ) 1 ∧ D₁ ⊆ Set.Ioo (0 : ℝ) 1 ∧ Disjoint D₀ D₁ ∧
      (closure D₀ ∪ closure D₁) \ frontier (Set.Ioo (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 ∧
      (∀ p, MeasurableSet (EL p)) ∧ Disjoint (EL 0) (EL 1) ∧ EL 0 ∪ EL 1 = Set.univ ∧
      D₀ =ᵐ[unitUniformMeasure] EL 0 ∧ D₁ =ᵐ[unitUniformMeasure] EL 1 ∧
      interfaceEventProb unitUniformMeasure EL EL 0 0 +
        literalDisplayEventProb unitUniformMeasure EL EL 0 1 = 1 ∧
      eventVolFrac unitUniformMeasure EL 0 = 1 / 2 ∧
      interfaceEventProb unitUniformMeasure EL EL 0 0 +
        literalDisplayEventProb unitUniformMeasure EL EL 0 1 ≠
          eventVolFrac unitUniformMeasure EL 0 := by
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hα : IsSaturatedVolFrac α :=
    IsSaturatedVolFrac.of_nonneg_of_add_eq_one (fun _ ↦ by norm_num [α]) (by norm_num [α])
  obtain ⟨hm, hd, hu⟩ := partition_comonotonePhaseEvent α
  have hne : ∀ᵐ x ∂unitUniformMeasure, x ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
  have hsum : interfaceEventProb unitUniformMeasure (comonotonePhaseEvent α)
      (comonotonePhaseEvent α) 0 0 + literalDisplayEventProb unitUniformMeasure
      (comonotonePhaseEvent α) (comonotonePhaseEvent α) 0 1 = 1 := by
    rw [literalDisplayEventProb_eq_interfaceEventProb_diag unitUniformMeasure hd hu
        (by decide : (0 : Fin 2) ≠ 1), interfaceEventProb_def, Set.inter_self,
      comonotonePhaseEvent_zero, measureReal_Iio_unitUniformMeasure_of_mem_Icc (hα.mem_Icc 0)]
    norm_num [α]
  have hvol : eventVolFrac unitUniformMeasure (comonotonePhaseEvent α) 0 = 1 / 2 :=
    eventVolFrac_comonotonePhaseEvent hα 0
  refine ⟨Set.Ioo 0 (1 / 2), Set.Ioo (1 / 2) 1, comonotonePhaseEvent α, isOpen_Ioo, isOpen_Ioo,
    Set.Ioo_subset_Ioo_right (by norm_num), Set.Ioo_subset_Ioo_left (by norm_num),
    Set.disjoint_left.mpr (fun _ h₀ h₁ ↦ not_lt_of_ge h₁.1.le h₀.2),
    ?_, hm, hd, hu, ?_, ?_, hsum, hvol, by rw [hsum, hvol]; norm_num⟩
  · rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2), closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1),
      frontier_Ioo (zero_lt_one : (0 : ℝ) < 1)]
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_Ioo]; grind
  · filter_upwards [ae_mem_Ioo_unitUniformMeasure] with x hx
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx.1, h⟩⟩
  · filter_upwards [ae_mem_Ioo_unitUniformMeasure, hne] with x hx hnehalf
    exact ⟨fun h ↦ h.1.le, fun h ↦ ⟨lt_of_le_of_ne h hnehalf.symm, hx.2⟩⟩

/-! ### 2. Consistent Interface Probability Matrices and Extremal Flow Regimes -/

/-- Fundamental min–max identity on `ℝ`: `max (a - b) 0 + min a b = a`. -/
theorem max_sub_zero_add_min (a b : ℝ) : max (a - b) 0 + min a b = a := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right (sub_nonpos.mpr hab), min_eq_left hab, zero_add]
  · rw [max_eq_left (sub_nonneg.mpr hba), min_eq_right hba, sub_add_cancel]

/-- Marginal consistency of a nonnegative `2 × 2` interface probability matrix `P` with left and
right phase volume fractions `αL, αR : Fin 2 → ℝ`. -/
def IsMarginallyConsistentProb (αL αR : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ p q, 0 ≤ P p q) ∧ (∀ p q, p ≠ q → P p p + P p q = αL p) ∧
  (∀ p q, p ≠ q → P p p + P q p = αR p)
theorem isMarginallyConsistentProb_def (αL αR : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ) :
    IsMarginallyConsistentProb αL αR P ↔ (∀ p q, 0 ≤ P p q) ∧
      (∀ p q, p ≠ q → P p p + P p q = αL p) ∧ (∀ p q, p ≠ q → P p p + P q p = αR p) := Iff.rfl
@[simp, grind =] theorem isMarginallyConsistentProb_iff {αL αR : Fin 2 → ℝ}
    {P : Fin 2 → Fin 2 → ℝ} : IsMarginallyConsistentProb αL αR P ↔ (∀ p q, 0 ≤ P p q) ∧
      (∀ p q, p ≠ q → P p p + P p q = αL p) ∧ (∀ p q, p ≠ q → P p p + P q p = αR p) := Iff.rfl

/-- Full consistency of a `2 × 2` interface probability matrix `P`. -/
def IsConsistentInterfaceProb (αL αR : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ) : Prop :=
  IsMarginallyConsistentProb αL αR P ∧ (∀ p, P p p ≤ min (αL p) (αR p)) ∧
  (∀ p q, p ≠ q → max (αL p - αR p) 0 ≤ P p q)
theorem isConsistentInterfaceProb_def (αL αR : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ) :
    IsConsistentInterfaceProb αL αR P ↔ IsMarginallyConsistentProb αL αR P ∧
      (∀ p, P p p ≤ min (αL p) (αR p)) ∧ (∀ p q, p ≠ q → max (αL p - αR p) 0 ≤ P p q) := Iff.rfl
@[simp, grind =] theorem isConsistentInterfaceProb_iff {αL αR : Fin 2 → ℝ}
    {P : Fin 2 → Fin 2 → ℝ} : IsConsistentInterfaceProb αL αR P ↔
      IsMarginallyConsistentProb αL αR P ∧ (∀ p, P p p ≤ min (αL p) (αR p)) ∧
      (∀ p q, p ≠ q → max (αL p - αR p) 0 ≤ P p q) := Iff.rfl
theorem isMarginallyConsistentProb_interfaceEventProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {EL ER : Fin 2 → Set Ω}
    (hEL_meas : ∀ p, MeasurableSet (EL p)) (hEL_disj : Disjoint (EL 0) (EL 1))
    (hEL_univ : EL 0 ∪ EL 1 = Set.univ)
    (hER_meas : ∀ p, MeasurableSet (ER p)) (hER_disj : Disjoint (ER 0) (ER 1))
    (hER_univ : ER 0 ∪ ER 1 = Set.univ) :
    IsMarginallyConsistentProb (eventVolFrac μ EL) (eventVolFrac μ ER)
      (interfaceEventProb μ EL ER) :=
  ⟨interfaceEventProb_nonneg μ EL ER,
    fun _ _ hpq ↦ interfaceEventProb_add_eq_eventVolFrac_left μ hEL_meas hER_meas hER_disj
      hER_univ hpq,
    fun _ _ hpq ↦ interfaceEventProb_add_eq_eventVolFrac_right μ hEL_meas hER_meas hEL_disj
      hEL_univ hpq⟩

namespace IsMarginallyConsistentProb
theorem nonneg {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) (p q : Fin 2) : 0 ≤ P p q := hP.1 p q
theorem row_sum {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p p + P p q = αL p := hP.2.1 p q hpq
theorem col_sum {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p p + P q p = αR p := hP.2.2 p q hpq
theorem ext_zero_zero {αL αR : Fin 2 → ℝ} {P Q : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) (hQ : IsMarginallyConsistentProb αL αR Q)
    (h00 : P 0 0 = Q 0 0) (p q : Fin 2) : P p q = Q p q := by
  have h01 : P 0 1 = Q 0 1 := by
    linarith [hP.row_sum (by decide : (0 : Fin 2) ≠ 1), hQ.row_sum (by decide : (0 : Fin 2) ≠ 1)]
  have h10 : P 1 0 = Q 1 0 := by
    linarith [hP.col_sum (by decide : (0 : Fin 2) ≠ 1), hQ.col_sum (by decide : (0 : Fin 2) ≠ 1)]
  have h11 : P 1 1 = Q 1 1 := by
    linarith [hP.row_sum (by decide : (1 : Fin 2) ≠ 0), hQ.row_sum (by decide : (1 : Fin 2) ≠ 0)]
  rcases fin2_eq_zero_or_one p with rfl | rfl <;>
    rcases fin2_eq_zero_or_one q with rfl | rfl <;> assumption

/-- Diagonal upper bound: `P p p ≤ min (αL p) (αR p)`. -/
theorem diag_le_min {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) (p : Fin 2) : P p p ≤ min (αL p) (αR p) := by
  have hpq : p ≠ 1 - p := fin2_ne_one_sub p
  exact le_min (by linarith [hP.row_sum hpq, hP.nonneg p (1 - p)])
    (by linarith [hP.col_sum hpq, hP.nonneg (1 - p) p])
/-- Off-diagonal lower bound: `max (αL p - αR p) 0 ≤ P p q` for `p ≠ q`. -/
theorem max_sub_le_offDiag {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    max (αL p - αR p) 0 ≤ P p q :=
  max_le (by linarith [hP.row_sum hpq, hP.col_sum hpq, hP.nonneg q p]) (hP.nonneg p q)
theorem isConsistentInterfaceProb {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) : IsConsistentInterfaceProb αL αR P :=
  ⟨hP, hP.diag_le_min, fun _ _ hpq ↦ hP.max_sub_le_offDiag hpq⟩
theorem sum_eq_one {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) (hαL : IsSaturatedVolFrac αL) :
    P 0 0 + P 0 1 + P 1 0 + P 1 1 = 1 := by
  linarith [hP.row_sum (by decide : (0 : Fin 2) ≠ 1),
    hP.row_sum (by decide : (1 : Fin 2) ≠ 0), hαL.add_eq_one]
theorem offDiag_eq_add_sub {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p q = P q p + αL p - αR p := by linarith [hP.row_sum hpq, hP.col_sum hpq]
/-- Complementary off-diagonal upper bound: `P p q ≤ min (αL p) (αR q)` for `p ≠ q`. -/
theorem offDiag_le_min {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p q ≤ min (αL p) (αR q) :=
  le_min (by linarith [hP.row_sum hpq, hP.nonneg p p])
    (by linarith [hP.col_sum hpq.symm, hP.nonneg q q])
/-- Complementary diagonal lower bound: `max (αL p - αR q) 0 ≤ P p p` for `p ≠ q`. -/
theorem max_sub_le_diag {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    max (αL p - αR q) 0 ≤ P p p :=
  max_le (by linarith [hP.row_sum hpq, hP.col_sum hpq.symm, hP.nonneg q q]) (hP.nonneg p p)
/-- Two-sided Fréchet–Hoeffding interval enclosure for diagonal entries (`p ≠ q`). -/
theorem diag_mem_Icc_of_ne {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p p ∈ Set.Icc (max (αL p - αR q) 0) (min (αL p) (αR p)) :=
  ⟨hP.max_sub_le_diag hpq, hP.diag_le_min p⟩
/-- Two-sided Fréchet–Hoeffding interval enclosure for off-diagonal entries (`p ≠ q`). -/
theorem offDiag_mem_Icc_of_ne {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p q ∈ Set.Icc (max (αL p - αR p) 0) (min (αL p) (αR q)) :=
  ⟨hP.max_sub_le_offDiag hpq, hP.offDiag_le_min hpq⟩
end IsMarginallyConsistentProb
/-- Full consistency `IsConsistentInterfaceProb` is equivalent to `IsMarginallyConsistentProb`. -/
theorem isConsistentInterfaceProb_iff_isMarginallyConsistentProb
    {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ} :
    IsConsistentInterfaceProb αL αR P ↔ IsMarginallyConsistentProb αL αR P :=
  ⟨And.left, IsMarginallyConsistentProb.isConsistentInterfaceProb⟩

/-- **Proposition 1** (direct saturated wrapper): under two-phase volume-fraction saturation
`IsSaturatedVolFrac αL` and `IsSaturatedVolFrac αR`, any marginally consistent `2 × 2` interface
probability matrix `P` satisfies `IsConsistentInterfaceProb αL αR P`. -/
theorem consistentInterfaceProb_of_marginallyConsistent_of_saturated
    {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR)
    (hP : IsMarginallyConsistentProb αL αR P) :
    IsConsistentInterfaceProb αL αR P := by
  refine ⟨hP, fun p ↦ le_min ?_ ?_, fun p q hpq ↦ max_le ?_ (hP.nonneg p q)⟩
  · have hpq : p ≠ 1 - p := fin2_ne_one_sub p
    linarith [hP.row_sum hpq, hP.nonneg p (1 - p)]
  · have hpq : p ≠ 1 - p := fin2_ne_one_sub p
    have hsum := hP.sum_eq_one hαL
    have hRsum := hαR.add_eq_one_of_ne hpq
    have hcol := hP.col_sum hpq.symm
    rcases fin2_eq_zero_or_one p with rfl | rfl
    · have h10 : (1 - (0 : Fin 2)) = 1 := rfl
      rw [h10] at hRsum hcol
      linarith [hP.nonneg 1 0]
    · have h11 : (1 - (1 : Fin 2)) = 0 := rfl
      rw [h11] at hRsum hcol
      linarith [hP.nonneg 0 1]
  · have hL := hαL.eq_one_sub_of_ne hpq
    have hR := hαR.eq_one_sub_of_ne hpq
    linarith [hP.row_sum hpq.symm, hP.col_sum hpq.symm, hP.nonneg q p]

/-- **Proposition 1** (measure-theoretic form): on any probability space `(Ω, μ)`, measurable
binary left and right phase partitions `EL, ER : Fin 2 → Set Ω` induce a consistent `2 × 2`
interface probability matrix `interfaceEventProb μ EL ER`. -/
theorem interfaceEventProb_isConsistentInterfaceProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {EL ER : Fin 2 → Set Ω}
    (hEL_meas : ∀ p, MeasurableSet (EL p)) (hEL_disj : Disjoint (EL 0) (EL 1))
    (hEL_univ : EL 0 ∪ EL 1 = Set.univ)
    (hER_meas : ∀ p, MeasurableSet (ER p)) (hER_disj : Disjoint (ER 0) (ER 1))
    (hER_univ : ER 0 ∪ ER 1 = Set.univ) :
    IsConsistentInterfaceProb (eventVolFrac μ EL) (eventVolFrac μ ER)
      (interfaceEventProb μ EL ER) :=
  consistentInterfaceProb_of_marginallyConsistent_of_saturated
    (isSaturatedVolFrac_eventVolFrac μ hEL_meas hEL_disj hEL_univ)
    (isSaturatedVolFrac_eventVolFrac μ hER_meas hER_disj hER_univ)
    (isMarginallyConsistentProb_interfaceEventProb μ
      hEL_meas hEL_disj hEL_univ hER_meas hER_disj hER_univ)

/-! ### 3. Stratified and Dispersed Extreme Probability Matrices -/

/-- The **stratified-flow interface probability matrix** (`r = 0`). -/
def stratifiedProb (αL αR : Fin 2 → ℝ) (p q : Fin 2) : ℝ :=
  if p = q then min (αL p) (αR p) else max (αL p - αR p) 0
theorem stratifiedProb_def (αL αR : Fin 2 → ℝ) (p q : Fin 2) :
    stratifiedProb αL αR p q = if p = q then min (αL p) (αR p) else max (αL p - αR p) 0 := (rfl)
@[simp, grind =] theorem stratifiedProb_diag (αL αR : Fin 2 → ℝ) (p : Fin 2) :
    stratifiedProb αL αR p p = min (αL p) (αR p) := by simp [stratifiedProb_def]
@[grind =] theorem stratifiedProb_of_ne (αL αR : Fin 2 → ℝ) {p q : Fin 2} (hpq : p ≠ q) :
    stratifiedProb αL αR p q = max (αL p - αR p) 0 := by simp [stratifiedProb_def, hpq]

theorem isMarginallyConsistentProb_stratifiedProb {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    IsMarginallyConsistentProb αL αR (stratifiedProb αL αR) := by
  refine ⟨fun p q ↦ ?_, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [stratifiedProb_def]; split_ifs
    exacts [le_min (hαL.nonneg p) (hαR.nonneg p), le_max_right _ 0]
  · rw [stratifiedProb_diag, stratifiedProb_of_ne αL αR hpq, add_comm]
    exact max_sub_zero_add_min (αL p) (αR p)
  · rw [stratifiedProb_diag, stratifiedProb_of_ne αL αR hpq.symm, show αL q - αR q = αR p - αL p by
      rw [hαL.eq_one_sub_of_ne hpq.symm, hαR.eq_one_sub_of_ne hpq.symm]; ring, min_comm, add_comm]
    exact max_sub_zero_add_min (αR p) (αL p)

/-- Under saturation, `stratifiedProb αL αR` satisfies `IsConsistentInterfaceProb`. -/
theorem isConsistentInterfaceProb_stratifiedProb {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    IsConsistentInterfaceProb αL αR (stratifiedProb αL αR) :=
  (isMarginallyConsistentProb_stratifiedProb hαL hαR).isConsistentInterfaceProb

/-- Extreme-point rigidity at the stratified bound (`p ≠ q`). -/
theorem IsMarginallyConsistentProb.diag_eq_stratifiedProb_iff {αL αR : Fin 2 → ℝ}
    {P : Fin 2 → Fin 2 → ℝ} (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p p = stratifiedProb αL αR p p ↔ P p q = stratifiedProb αL αR p q := by
  have hs : stratifiedProb αL αR p p + stratifiedProb αL αR p q = αL p := by
    rw [stratifiedProb_diag, stratifiedProb_of_ne αL αR hpq, add_comm]
    exact max_sub_zero_add_min (αL p) (αR p)
  constructor <;> intro h <;> linarith [hP.row_sum hpq]

/-- Extreme-point off-diagonal rigidity at the stratified bound (`p ≠ q`). -/
theorem IsMarginallyConsistentProb.offDiag_eq_stratifiedProb_iff {αL αR : Fin 2 → ℝ}
    {P : Fin 2 → Fin 2 → ℝ} (hP : IsMarginallyConsistentProb αL αR P)
    {p q : Fin 2} (hpq : p ≠ q) :
    P p q = stratifiedProb αL αR p q ↔ P q p = stratifiedProb αL αR q p := by
  rw [stratifiedProb_of_ne αL αR hpq, stratifiedProb_of_ne αL αR hpq.symm]
  have hdiff : αL p - αR p = -(αL q - αR q) := by
    linarith [hP.row_sum hpq, hP.col_sum hpq, hP.row_sum hpq.symm, hP.col_sum hpq.symm]
  have hmax : max (αL p - αR p) 0 - max (αL q - αR q) 0 = αL p - αR p := by
    rw [hdiff]
    rcases le_total (αL q - αR q) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, sub_zero]
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, zero_sub]
  have hoff := hP.offDiag_eq_add_sub hpq
  constructor <;> intro h <;> linarith

/-- **Remark 1** (full-matrix stratified rigidity from a diagonal entry): if a marginally
consistent matrix `P` attains `stratifiedProb αL αR p p` on a diagonal entry `p`, then `P`
coincides entrywise with `stratifiedProb αL αR`. -/
theorem IsMarginallyConsistentProb.eq_stratifiedProb_of_diag_eq {αL αR : Fin 2 → ℝ}
    {P : Fin 2 → Fin 2 → ℝ} (hP : IsMarginallyConsistentProb αL αR P) {p : Fin 2}
    (hp : P p p = stratifiedProb αL αR p p) :
    ∀ r s : Fin 2, P r s = stratifiedProb αL αR r s := by
  let q : Fin 2 := 1 - p
  have hpq : p ≠ q := fin2_ne_one_sub p
  have hpq_eq : P p q = stratifiedProb αL αR p q :=
    (hP.diag_eq_stratifiedProb_iff hpq).mp hp
  have hqp_eq : P q p = stratifiedProb αL αR q p :=
    (hP.offDiag_eq_stratifiedProb_iff hpq).mp hpq_eq
  have hqq_eq : P q q = stratifiedProb αL αR q q :=
    (hP.diag_eq_stratifiedProb_iff hpq.symm).mpr hqp_eq
  intro r s
  rcases fin2_eq_zero_or_one p with rfl | rfl <;>
    rcases fin2_eq_zero_or_one r with rfl | rfl <;>
    rcases fin2_eq_zero_or_one s with rfl | rfl <;>
    assumption

/-- **Remark 1** (full-matrix stratified rigidity from an off-diagonal entry): if a marginally
consistent matrix `P` attains `stratifiedProb αL αR p q` for `p ≠ q`, then `P` coincides
entrywise with `stratifiedProb αL αR`. -/
theorem IsMarginallyConsistentProb.eq_stratifiedProb_of_offDiag_eq {αL αR : Fin 2 → ℝ}
    {P : Fin 2 → Fin 2 → ℝ} (hP : IsMarginallyConsistentProb αL αR P)
    {p q : Fin 2} (hpq : p ≠ q) (hpq_eq : P p q = stratifiedProb αL αR p q) :
    ∀ r s : Fin 2, P r s = stratifiedProb αL αR r s :=
  hP.eq_stratifiedProb_of_diag_eq ((hP.diag_eq_stratifiedProb_iff hpq).mpr hpq_eq)

/-- Realization of `stratifiedProb` on `unitUniformMeasure` via comonotone phase intervals. -/
theorem interfaceEventProb_comonotonePhaseEvent {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p q : Fin 2) :
    interfaceEventProb unitUniformMeasure (comonotonePhaseEvent αL) (comonotonePhaseEvent αR) p q =
      stratifiedProb αL αR p q := by
  obtain ⟨hmL, hdL, huL⟩ := partition_comonotonePhaseEvent αL
  obtain ⟨hmR, hdR, huR⟩ := partition_comonotonePhaseEvent αR
  have hmc_ev : IsMarginallyConsistentProb αL αR (interfaceEventProb unitUniformMeasure
      (comonotonePhaseEvent αL) (comonotonePhaseEvent αR)) := by
    simpa [funext (eventVolFrac_comonotonePhaseEvent hαL),
      funext (eventVolFrac_comonotonePhaseEvent hαR)] using
      isMarginallyConsistentProb_interfaceEventProb unitUniformMeasure hmL hdL huL hmR hdR huR
  refine hmc_ev.ext_zero_zero (isMarginallyConsistentProb_stratifiedProb hαL hαR) ?_ p q
  rw [interfaceEventProb_def, comonotonePhaseEvent_zero, comonotonePhaseEvent_zero,
    Set.Iio_inter_Iio, stratifiedProb_diag]
  exact measureReal_Iio_unitUniformMeasure_of_mem_Icc
    ⟨le_min (hαL.nonneg 0) (hαR.nonneg 0), (min_le_left _ _).trans (hαL.le_one 0)⟩

/-- Diagonal entries of `stratifiedProb` evaluate `Copula.frechetUpper`. -/
theorem stratifiedProb_diag_eq_frechetUpper {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p : Fin 2) :
    stratifiedProb αL αR p p = Copula.frechetUpper ⟨αL p, hαL.mem_Icc p⟩ ⟨αR p, hαR.mem_Icc p⟩ := by
  rw [stratifiedProb_diag, Copula.frechetUpper_apply]

/-- The **dispersed-flow interface probability matrix** (`r = 1`). -/
def dispersedProb (αL αR : Fin 2 → ℝ) (p q : Fin 2) : ℝ :=
  if p = q then max (αL p - αR (1 - p)) 0 else min (αL p) (αR q)
theorem dispersedProb_def (αL αR : Fin 2 → ℝ) (p q : Fin 2) : dispersedProb αL αR p q =
    if p = q then max (αL p - αR (1 - p)) 0 else min (αL p) (αR q) := (rfl)
@[simp, grind =] theorem dispersedProb_diag (αL αR : Fin 2 → ℝ) (p : Fin 2) :
    dispersedProb αL αR p p = max (αL p - αR (1 - p)) 0 := by simp [dispersedProb_def]
theorem dispersedProb_diag_of_ne (αL αR : Fin 2 → ℝ) {p q : Fin 2} (hpq : p ≠ q) :
    dispersedProb αL αR p p = max (αL p - αR q) 0 := by
  rw [dispersedProb_diag, fin2_one_sub_eq_of_ne hpq]
@[grind =] theorem dispersedProb_of_ne (αL αR : Fin 2 → ℝ) {p q : Fin 2} (hpq : p ≠ q) :
    dispersedProb αL αR p q = min (αL p) (αR q) := by simp [dispersedProb_def, hpq]

theorem isMarginallyConsistentProb_dispersedProb {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    IsMarginallyConsistentProb αL αR (dispersedProb αL αR) := by
  refine ⟨fun p q ↦ ?_, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [dispersedProb_def]; split_ifs
    exacts [le_max_right _ 0, le_min (hαL.nonneg p) (hαR.nonneg q)]
  · rw [dispersedProb_diag_of_ne αL αR hpq, dispersedProb_of_ne αL αR hpq]
    exact max_sub_zero_add_min (αL p) (αR q)
  · rw [dispersedProb_diag_of_ne αL αR hpq, dispersedProb_of_ne αL αR hpq.symm,
      show αL p - αR q = αR p - αL q by
        rw [hαL.eq_one_sub_of_ne hpq, hαR.eq_one_sub_of_ne hpq.symm]; ring, min_comm]
    exact max_sub_zero_add_min (αR p) (αL q)

/-- Under saturation, `dispersedProb αL αR` satisfies `IsConsistentInterfaceProb`. -/
theorem isConsistentInterfaceProb_dispersedProb {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    IsConsistentInterfaceProb αL αR (dispersedProb αL αR) :=
  (isMarginallyConsistentProb_dispersedProb hαL hαR).isConsistentInterfaceProb

/-- Extreme-point rigidity at the dispersed bound (`p ≠ q`). -/
theorem IsMarginallyConsistentProb.diag_eq_dispersedProb_iff {αL αR : Fin 2 → ℝ}
    {P : Fin 2 → Fin 2 → ℝ} (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p p = dispersedProb αL αR p p ↔ P p q = dispersedProb αL αR p q := by
  have hd : dispersedProb αL αR p p + dispersedProb αL αR p q = αL p := by
    rw [dispersedProb_diag_of_ne αL αR hpq, dispersedProb_of_ne αL αR hpq]
    exact max_sub_zero_add_min (αL p) (αR q)
  constructor <;> intro h <;> linarith [hP.row_sum hpq]

/-- Diagonal entries of `dispersedProb` evaluate `Copula.frechetLower`. -/
theorem dispersedProb_diag_eq_frechetLower {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p : Fin 2) :
    dispersedProb αL αR p p = Copula.frechetLower ⟨αL p, hαL.mem_Icc p⟩ ⟨αR p, hαR.mem_Icc p⟩ := by
  rw [dispersedProb_diag_of_ne αL αR (fin2_ne_one_sub p), Copula.frechetLower_apply]
  change max (αL p - αR (1 - p)) 0 = max (αL p + αR p - 1) 0
  rw [hαR.eq_one_sub_of_ne (fin2_ne_one_sub p).symm]; ring_nf

/-- Countermonotone unit-interval phase partition: `[α 1, ∞)` and `(-∞, α 1)`. -/
def countermonotonePhaseEvent (α : Fin 2 → ℝ) (p : Fin 2) : Set ℝ :=
  if p = 0 then Set.Ici (α 1) else Set.Iio (α 1)
theorem countermonotonePhaseEvent_def (α : Fin 2 → ℝ) (p : Fin 2) :
    countermonotonePhaseEvent α p = if p = 0 then Set.Ici (α 1) else Set.Iio (α 1) := (rfl)
@[simp, grind =] theorem countermonotonePhaseEvent_zero (α : Fin 2 → ℝ) :
    countermonotonePhaseEvent α 0 = Set.Ici (α 1) := (rfl)
@[simp, grind =] theorem countermonotonePhaseEvent_one (α : Fin 2 → ℝ) :
    countermonotonePhaseEvent α 1 = Set.Iio (α 1) := (rfl)
private lemma partition_countermonotonePhaseEvent (α : Fin 2 → ℝ) :
    (∀ p, MeasurableSet (countermonotonePhaseEvent α p)) ∧
      Disjoint (countermonotonePhaseEvent α 0) (countermonotonePhaseEvent α 1) ∧
      countermonotonePhaseEvent α 0 ∪ countermonotonePhaseEvent α 1 = Set.univ :=
  ⟨fun p ↦ by rcases fin2_eq_zero_or_one p with rfl | rfl; exacts [measurableSet_Ici,
      measurableSet_Iio],
    Set.disjoint_left.mpr fun _ hge hlt ↦ not_lt_of_ge hge hlt,
    by rw [Set.union_comm]; exact Set.Iio_union_Ici⟩
/-- Under saturation, `countermonotonePhaseEvent α` has marginal volume fraction `α` under
`unitUniformMeasure`. -/
theorem eventVolFrac_countermonotonePhaseEvent {α : Fin 2 → ℝ} (hα : IsSaturatedVolFrac α)
    (p : Fin 2) : eventVolFrac unitUniformMeasure (countermonotonePhaseEvent α) p = α p := by
  rcases fin2_eq_zero_or_one p with rfl | rfl
  · rw [eventVolFrac_def, countermonotonePhaseEvent_zero,
      measureReal_Ici_unitUniformMeasure_of_mem_Icc (hα.mem_Icc 1),
      hα.eq_one_sub_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  · exact measureReal_Iio_unitUniformMeasure_of_mem_Icc (hα.mem_Icc 1)

/-- Realization of `dispersedProb` on `unitUniformMeasure` via countermonotone phase intervals. -/
theorem interfaceEventProb_countermonotonePhaseEvent {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p q : Fin 2) :
    interfaceEventProb unitUniformMeasure (comonotonePhaseEvent αL)
      (countermonotonePhaseEvent αR) p q = dispersedProb αL αR p q := by
  obtain ⟨hmL, hdL, huL⟩ := partition_comonotonePhaseEvent αL
  obtain ⟨hmR, hdR, huR⟩ := partition_countermonotonePhaseEvent αR
  have hmc_ev : IsMarginallyConsistentProb αL αR (interfaceEventProb unitUniformMeasure
      (comonotonePhaseEvent αL) (countermonotonePhaseEvent αR)) := by
    simpa [funext (eventVolFrac_comonotonePhaseEvent hαL),
      funext (eventVolFrac_countermonotonePhaseEvent hαR)] using
      isMarginallyConsistentProb_interfaceEventProb unitUniformMeasure hmL hdL huL hmR hdR huR
  refine hmc_ev.ext_zero_zero (isMarginallyConsistentProb_dispersedProb hαL hαR) ?_ p q
  rw [interfaceEventProb_def, comonotonePhaseEvent_zero, countermonotonePhaseEvent_zero,
    dispersedProb_diag_of_ne αL αR (by decide : (0 : Fin 2) ≠ 1)]
  rcases le_total (αL 0) (αR 1) with hle | hge
  · rw [Set.eq_empty_of_forall_notMem (s := Set.Iio (αL 0) ∩ Set.Ici (αR 1))
        fun _ ⟨hx1, hx2⟩ ↦ not_lt_of_ge (hle.trans hx2) hx1,
      measureReal_empty, max_eq_right (sub_nonpos.mpr hle)]
  · have hd : Disjoint (Set.Iio (αR 1)) (Set.Iio (αL 0) ∩ Set.Ici (αR 1)) :=
      Set.disjoint_left.mpr fun _ hlt ⟨_, hge'⟩ ↦ not_lt_of_ge hge' hlt
    have hu_set : Set.Iio (αR 1) ∪ (Set.Iio (αL 0) ∩ Set.Ici (αR 1)) = Set.Iio (αL 0) := by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_inter_iff, Set.mem_Ici]; grind
    have hu := measureReal_union (μ := unitUniformMeasure) hd
      (measurableSet_Iio.inter measurableSet_Ici)
    rw [hu_set, measureReal_Iio_unitUniformMeasure_of_mem_Icc (hαL.mem_Icc 0),
      measureReal_Iio_unitUniformMeasure_of_mem_Icc (hαR.mem_Icc 1)] at hu
    rw [max_eq_left (sub_nonneg.mpr hge)]; linarith

/-! ### 4. Local Convexity Theorem, Phase-Independence, and Copula Mixture Realization -/

/-- One-parameter convex family `P(r) = r P^1 + (1 - r) P^0` interpolating between stratified
(`r = 0`) and dispersed (`r = 1`) interface probability matrices. -/
def oneParamProb (r : ℝ) (αL αR : Fin 2 → ℝ) (p q : Fin 2) : ℝ :=
  r * dispersedProb αL αR p q + (1 - r) * stratifiedProb αL αR p q
theorem oneParamProb_def (r : ℝ) (αL αR : Fin 2 → ℝ) (p q : Fin 2) : oneParamProb r αL αR p q =
    r * dispersedProb αL αR p q + (1 - r) * stratifiedProb αL αR p q := (rfl)
@[simp, grind =] theorem oneParamProb_zero (αL αR : Fin 2 → ℝ) (p q : Fin 2) :
    oneParamProb 0 αL αR p q = stratifiedProb αL αR p q := by simp [oneParamProb_def]
@[simp, grind =] theorem oneParamProb_one (αL αR : Fin 2 → ℝ) (p q : Fin 2) :
    oneParamProb 1 αL αR p q = dispersedProb αL αR p q := by simp [oneParamProb_def]
theorem oneParamProb_diag_of_ne (r : ℝ) (αL αR : Fin 2 → ℝ) {p q : Fin 2} (hpq : p ≠ q) :
    oneParamProb r αL αR p p = r * max (αL p - αR q) 0 + (1 - r) * min (αL p) (αR p) := by
  rw [oneParamProb_def, dispersedProb_diag_of_ne αL αR hpq, stratifiedProb_diag]
theorem oneParamProb_of_ne (r : ℝ) (αL αR : Fin 2 → ℝ) {p q : Fin 2} (hpq : p ≠ q) :
    oneParamProb r αL αR p q = r * min (αL p) (αR q) + (1 - r) * max (αL p - αR p) 0 := by
  rw [oneParamProb_def, dispersedProb_of_ne αL αR hpq, stratifiedProb_of_ne αL αR hpq]
/-- Diagonal entries of `oneParamProb r` evaluate `Copula.mix ⟨r, hr⟩ frechetUpper frechetLower`. -/
theorem oneParamProb_diag_eq_mix_frechet {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {αL αR : Fin 2 → ℝ} (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p : Fin 2) :
    oneParamProb r αL αR p p = Copula.mix ⟨r, hr⟩ Copula.frechetUpper Copula.frechetLower
      ⟨αL p, hαL.mem_Icc p⟩ ⟨αR p, hαR.mem_Icc p⟩ := by
  rw [oneParamProb_def, stratifiedProb_diag_eq_frechetUpper hαL hαR p,
    dispersedProb_diag_eq_frechetLower hαL hαR p, Copula.mix_apply]
  change _ = (1 - r) * _ + r * _; ring

/-- Symmetric minimum phase volume fraction `min (min (αL 0) (αL 1)) (min (αR 0) (αR 1))`. -/
def interfaceMinVolFrac (αL αR : Fin 2 → ℝ) : ℝ := min (min (αL 0) (αL 1)) (min (αR 0) (αR 1))
theorem interfaceMinVolFrac_def (αL αR : Fin 2 → ℝ) :
    interfaceMinVolFrac αL αR = min (min (αL 0) (αL 1)) (min (αR 0) (αR 1)) := (rfl)
theorem interfaceMinVolFrac_mem_Icc {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    interfaceMinVolFrac αL αR ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rw [interfaceMinVolFrac_def]
  refine ⟨le_min (le_min (hαL.nonneg 0) (hαL.nonneg 1)) (le_min (hαR.nonneg 0) (hαR.nonneg 1)), ?_⟩
  have hL : min (αL 0) (αL 1) ≤ 1 / 2 := by
    rcases min_cases (αL 0) (αL 1) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [hαL.add_eq_one]
  exact (min_le_left _ _).trans hL
theorem min_sub_max_sub_same_eq_interfaceMinVolFrac {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) {p q : Fin 2} (hpq : p ≠ q) :
    min (αL p) (αR q) - max (αL p - αR p) 0 = interfaceMinVolFrac αL αR := by
  rw [interfaceMinVolFrac_def]; have hL := hαL.add_eq_one; have hR := hαR.add_eq_one
  rcases fin2_cases_ne hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
theorem min_same_sub_max_sub_eq_interfaceMinVolFrac {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) {p q : Fin 2} (hpq : p ≠ q) :
    min (αL p) (αR p) - max (αL p - αR q) 0 = interfaceMinVolFrac αL αR := by
  rw [show min (αL p) (αR p) - max (αL p - αR q) 0 = min (αL p) (αR q) - max (αL p - αR p) 0 by
    linarith [max_sub_zero_add_min (αL p) (αR p), max_sub_zero_add_min (αL p) (αR q)],
    min_sub_max_sub_same_eq_interfaceMinVolFrac hαL hαR hpq]
theorem oneParamProb_diag_eq_sub (r : ℝ) {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p : Fin 2) :
    oneParamProb r αL αR p p = stratifiedProb αL αR p p - r * interfaceMinVolFrac αL αR := by
  have hpq : p ≠ 1 - p := fin2_ne_one_sub p
  rw [oneParamProb_diag_of_ne r αL αR hpq, stratifiedProb_diag,
    ← min_same_sub_max_sub_eq_interfaceMinVolFrac hαL hαR hpq]; ring
theorem oneParamProb_of_ne_eq_add (r : ℝ) {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) {p q : Fin 2} (hpq : p ≠ q) :
    oneParamProb r αL αR p q = stratifiedProb αL αR p q + r * interfaceMinVolFrac αL αR := by
  rw [oneParamProb_of_ne r αL αR hpq, stratifiedProb_of_ne αL αR hpq,
    ← min_sub_max_sub_same_eq_interfaceMinVolFrac hαL hαR hpq]; ring
theorem abs_oneParamProb_sub_eq (r₁ r₂ : ℝ) {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p q : Fin 2) :
    |oneParamProb r₁ αL αR p q - oneParamProb r₂ αL αR p q| =
      |r₁ - r₂| * interfaceMinVolFrac αL αR := by
  have h0 : 0 ≤ interfaceMinVolFrac αL αR := (interfaceMinVolFrac_mem_Icc hαL hαR).1
  by_cases hpq : p = q
  · subst hpq
    rw [oneParamProb_diag_eq_sub r₁ hαL hαR p, oneParamProb_diag_eq_sub r₂ hαL hαR p,
      show stratifiedProb αL αR p p - r₁ * interfaceMinVolFrac αL αR -
        (stratifiedProb αL αR p p - r₂ * interfaceMinVolFrac αL αR) =
        -(r₁ - r₂) * interfaceMinVolFrac αL αR by ring, abs_mul, abs_neg, abs_of_nonneg h0]
  · rw [oneParamProb_of_ne_eq_add r₁ hαL hαR hpq, oneParamProb_of_ne_eq_add r₂ hαL hαR hpq,
      show stratifiedProb αL αR p q + r₁ * interfaceMinVolFrac αL αR -
        (stratifiedProb αL αR p q + r₂ * interfaceMinVolFrac αL αR) =
        (r₁ - r₂) * interfaceMinVolFrac αL αR by ring, abs_mul, abs_of_nonneg h0]
theorem isMarginallyConsistentProb_oneParamProb {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {αL αR : Fin 2 → ℝ} (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    IsMarginallyConsistentProb αL αR (oneParamProb r αL αR) := by
  have h0 := isMarginallyConsistentProb_stratifiedProb hαL hαR
  have h1 := isMarginallyConsistentProb_dispersedProb hαL hαR
  refine ⟨fun p q ↦ add_nonneg (mul_nonneg hr.1 (h1.nonneg p q))
      (mul_nonneg (sub_nonneg.mpr hr.2) (h0.nonneg p q)), fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
  · calc oneParamProb r αL αR p p + oneParamProb r αL αR p q
      _ = r * (dispersedProb αL αR p p + dispersedProb αL αR p q) +
          (1 - r) * (stratifiedProb αL αR p p + stratifiedProb αL αR p q) := by
        rw [oneParamProb_def, oneParamProb_def]; ring
      _ = αL p := by rw [h1.row_sum hpq, h0.row_sum hpq]; ring
  · calc oneParamProb r αL αR p p + oneParamProb r αL αR q p
      _ = r * (dispersedProb αL αR p p + dispersedProb αL αR q p) +
          (1 - r) * (stratifiedProb αL αR p p + stratifiedProb αL αR q p) := by
        rw [oneParamProb_def, oneParamProb_def]; ring
      _ = αR p := by rw [h1.col_sum hpq, h0.col_sum hpq]; ring
/-- Converse consistency of `oneParamProb r αL αR` for `r ∈ [0, 1]`. -/
theorem isConsistentInterfaceProb_oneParamProb {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {αL αR : Fin 2 → ℝ} (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    IsConsistentInterfaceProb αL αR (oneParamProb r αL αR) :=
  (isMarginallyConsistentProb_oneParamProb hr hαL hαR).isConsistentInterfaceProb

/-- **Local Convexity of Interface Probabilities**: under saturation and marginal consistency, there
exists a phase-independent `r ∈ [0, 1]` with `P p q = oneParamProb r αL αR p q` for all `p, q`. -/
theorem exists_mem_Icc_oneParamProb_eq {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR)
    (hP : IsMarginallyConsistentProb αL αR P) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∀ p q : Fin 2, P p q = oneParamProb r αL αR p q := by
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have hbnd := hP.offDiag_mem_Icc_of_ne h01_ne
  have hslope := min_sub_max_sub_same_eq_interfaceMinVolFrac hαL hαR h01_ne
  rcases eq_or_lt_of_le (interfaceMinVolFrac_mem_Icc hαL hαR).1 with hΔ0 | hΔ_pos
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun p q ↦ ?_⟩; rw [oneParamProb_zero]
    have hP01 : P 0 1 = stratifiedProb αL αR 0 1 := by
      rw [stratifiedProb_of_ne αL αR h01_ne]; linarith [hbnd.1, hbnd.2]
    exact hP.ext_zero_zero (isMarginallyConsistentProb_stratifiedProb hαL hαR)
      ((hP.diag_eq_stratifiedProb_iff h01_ne).mpr hP01) p q
  · let r : ℝ := (P 0 1 - max (αL 0 - αR 0) 0) / interfaceMinVolFrac αL αR
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hbnd.1) hΔ_pos.le,
      (div_le_one hΔ_pos).mpr (by linarith [hbnd.2])⟩
    have hmc_r := isMarginallyConsistentProb_oneParamProb hr_mem hαL hαR
    have hP01 : P 0 1 = oneParamProb r αL αR 0 1 := by
      rw [oneParamProb_of_ne_eq_add r hαL hαR h01_ne, stratifiedProb_of_ne αL αR h01_ne]
      dsimp only [r]; rw [div_mul_cancel₀ _ hΔ_pos.ne']; ring
    exact ⟨r, hr_mem, hP.ext_zero_zero hmc_r
      (by linarith [hP.row_sum h01_ne, hmc_r.row_sum h01_ne])⟩
/-- Explicit formula form of the local convexity theorem (`p ≠ q`). -/
theorem exists_mem_Icc_convex_interface_prob {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR)
    (hP : IsMarginallyConsistentProb αL αR P) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∀ p q : Fin 2, p ≠ q →
      P p p = r * max (αL p - αR q) 0 + (1 - r) * min (αL p) (αR p) ∧
      P p q = r * min (αL p) (αR q) + (1 - r) * max (αL p - αR p) 0 := by
  obtain ⟨r, hr, hPr⟩ := exists_mem_Icc_oneParamProb_eq hαL hαR hP
  exact ⟨r, hr, fun p q hpq ↦ ⟨(hPr p p).trans (oneParamProb_diag_of_ne r αL αR hpq),
    (hPr p q).trans (oneParamProb_of_ne r αL αR hpq)⟩⟩

/-- Direct measure-theoretic local convexity theorem: for any probability space `(Ω, μ)` and
measurable binary left/right phase partitions `EL, ER : Fin 2 → Set Ω`, there exists a
phase-independent `r ∈ [0, 1]` expressing `interfaceEventProb μ EL ER` as `oneParamProb r`. -/
theorem exists_mem_Icc_interfaceEventProb_eq_oneParamProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {EL ER : Fin 2 → Set Ω}
    (hEL_meas : ∀ p, MeasurableSet (EL p)) (hEL_disj : Disjoint (EL 0) (EL 1))
    (hEL_univ : EL 0 ∪ EL 1 = Set.univ)
    (hER_meas : ∀ p, MeasurableSet (ER p)) (hER_disj : Disjoint (ER 0) (ER 1))
    (hER_univ : ER 0 ∪ ER 1 = Set.univ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∀ p q : Fin 2,
      interfaceEventProb μ EL ER p q =
        oneParamProb r (eventVolFrac μ EL) (eventVolFrac μ ER) p q :=
  exists_mem_Icc_oneParamProb_eq
    (isSaturatedVolFrac_eventVolFrac μ hEL_meas hEL_disj hEL_univ)
    (isSaturatedVolFrac_eventVolFrac μ hER_meas hER_disj hER_univ)
    (isMarginallyConsistentProb_interfaceEventProb μ
      hEL_meas hEL_disj hEL_univ hER_meas hER_disj hER_univ)

/-- Exact set characterization of consistent `2 × 2` interface probability matrices. -/
theorem setOf_isConsistentInterfaceProb_eq_image {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    {P : Fin 2 → Fin 2 → ℝ | IsConsistentInterfaceProb αL αR P} =
      (fun r ↦ oneParamProb r αL αR) '' Set.Icc (0 : ℝ) 1 := by
  ext P; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hP ↦ ?_, fun ⟨r, hr, hPr⟩ ↦ hPr ▸ isConsistentInterfaceProb_oneParamProb hr hαL hαR⟩
  obtain ⟨r, hr, hPr⟩ := exists_mem_Icc_oneParamProb_eq hαL hαR hP.1
  exact ⟨r, hr, funext fun p ↦ funext fun q ↦ (hPr p q).symm⟩
theorem offDiag_sub_max_eq_swap {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR)
    (hP : IsMarginallyConsistentProb αL αR P) {p q : Fin 2} (hpq : p ≠ q) :
    P p q - max (αL p - αR p) 0 = P q p - max (αL q - αR q) 0 := by
  have hmax : αL p - αR p - max (αL p - αR p) 0 = -max (αL q - αR q) 0 := by
    rw [show αL p - αR p = αR q - αL q by
      rw [hαL.eq_one_sub_of_ne hpq, hαR.eq_one_sub_of_ne hpq]; ring]
    linarith [max_sub_zero_add_min (αR q) (αL q), max_sub_zero_add_min (αL q) (αR q),
      min_comm (αR q) (αL q)]
  linarith [hP.offDiag_eq_add_sub hpq, hmax]
/-- Phase-independence quotient identity for `(p, q)` and `(q, p)` (`p ≠ q`). -/
theorem quotient_offDiag_eq_swap {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR)
    (hP : IsMarginallyConsistentProb αL αR P) (hmin : 0 < interfaceMinVolFrac αL αR)
    {p q : Fin 2} (hpq : p ≠ q) :
    0 < min (αL p) (αR q) - max (αL p - αR p) 0 ∧ 0 < min (αL q) (αR p) - max (αL q - αR q) 0 ∧
    (P p q - max (αL p - αR p) 0) / (min (αL p) (αR q) - max (αL p - αR p) 0) =
      (P q p - max (αL q - αR q) 0) / (min (αL q) (αR p) - max (αL q - αR q) 0) := by
  have h1 := min_sub_max_sub_same_eq_interfaceMinVolFrac hαL hαR hpq
  have h2 := min_sub_max_sub_same_eq_interfaceMinVolFrac hαL hαR hpq.symm
  exact ⟨h1 ▸ hmin, h2 ▸ hmin, by rw [h1, h2, offDiag_sub_max_eq_swap hαL hαR hP hpq]⟩
/-- Equivalence of the off-diagonal and diagonal quotient formulas for `r` (`p ≠ q`). -/
theorem quotient_offDiag_eq_quotient_diag {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR)
    (hP : IsMarginallyConsistentProb αL αR P) (hmin : 0 < interfaceMinVolFrac αL αR)
    {p q : Fin 2} (hpq : p ≠ q) :
    max (αL p - αR q) 0 - min (αL p) (αR p) < 0 ∧
    (P p q - max (αL p - αR p) 0) / (min (αL p) (αR q) - max (αL p - αR p) 0) =
      (P p p - min (αL p) (αR p)) / (max (αL p - αR q) 0 - min (αL p) (αR p)) := by
  have hden_off := min_sub_max_sub_same_eq_interfaceMinVolFrac hαL hαR hpq
  have hden_diag := min_same_sub_max_sub_eq_interfaceMinVolFrac hαL hαR hpq
  have hnum : P p q - max (αL p - αR p) 0 = -(P p p - min (αL p) (αR p)) := by
    linarith [hP.row_sum hpq, max_sub_zero_add_min (αL p) (αR p)]
  refine ⟨by linarith, ?_⟩
  rw [hden_off, show max (αL p - αR q) 0 - min (αL p) (αR p) = -interfaceMinVolFrac αL αR by
    linarith [hden_diag], hnum, div_neg, neg_div]
/-- Degeneracy characterization: `stratifiedProb αL αR = dispersedProb αL αR` iff
`interfaceMinVolFrac αL αR = 0` under saturation. -/
theorem stratifiedProb_eq_dispersedProb_iff {αL αR : Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) :
    stratifiedProb αL αR = dispersedProb αL αR ↔ interfaceMinVolFrac αL αR = 0 := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ funext fun p ↦ funext fun q ↦ ?_⟩
  · have h01 := congrFun (congrFun h 0) 1
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    rw [stratifiedProb_of_ne αL αR h01_ne, dispersedProb_of_ne αL αR h01_ne] at h01
    rw [← min_sub_max_sub_same_eq_interfaceMinVolFrac hαL hαR h01_ne, h01, sub_self]
  · rw [← oneParamProb_zero αL αR p q, ← oneParamProb_one αL αR p q]
    have habs := abs_oneParamProb_sub_eq 0 1 hαL hαR p q
    rw [h0, mul_zero, abs_eq_zero, sub_eq_zero] at habs; exact habs
/-- **Uniqueness of the convexity parameter `r`** when `0 < interfaceMinVolFrac αL αR`. -/
theorem existsUnique_mem_Icc_oneParamProb_eq {αL αR : Fin 2 → ℝ} {P : Fin 2 → Fin 2 → ℝ}
    (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR)
    (hP : IsMarginallyConsistentProb αL αR P) (hmin : 0 < interfaceMinVolFrac αL αR) :
    ∃! r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ p q : Fin 2, P p q = oneParamProb r αL αR p q := by
  obtain ⟨r, hr, hPr⟩ := exists_mem_Icc_oneParamProb_eq hαL hαR hP
  refine ⟨r, ⟨hr, hPr⟩, fun r' ⟨_, hPr'⟩ ↦ ?_⟩
  have habs := abs_oneParamProb_sub_eq r' r hαL hαR 0 1
  rw [(hPr' 0 1).symm.trans (hPr 0 1), sub_self, abs_zero, eq_comm, mul_eq_zero,
    abs_eq_zero, sub_eq_zero] at habs
  exact habs.resolve_right hmin.ne'
/-- Left phase partition on `ℝ × ℝ` at threshold `αL 0`. -/
def copulaLeftPhaseEvent (αL : Fin 2 → ℝ) (p : Fin 2) : Set (ℝ × ℝ) :=
  if p = 0 then Prod.fst ⁻¹' Set.Iic (αL 0) else Prod.fst ⁻¹' Set.Ioi (αL 0)
/-- Right phase partition on `ℝ × ℝ` at threshold `αR 0`. -/
def copulaRightPhaseEvent (αR : Fin 2 → ℝ) (p : Fin 2) : Set (ℝ × ℝ) :=
  if p = 0 then Prod.snd ⁻¹' Set.Iic (αR 0) else Prod.snd ⁻¹' Set.Ioi (αR 0)

/-- Bridge to `Copula.mix`: for `r ∈ [0, 1]`, `oneParamProb r αL αR` is realized as the two-point
interface probability matrix of the convex-mixture copula measure. -/
theorem interfaceEventProb_measure_mix_frechet {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {αL αR : Fin 2 → ℝ} (hαL : IsSaturatedVolFrac αL) (hαR : IsSaturatedVolFrac αR) (p q : Fin 2) :
    interfaceEventProb (Copula.mix ⟨r, hr⟩ Copula.frechetUpper Copula.frechetLower).measure
      (copulaLeftPhaseEvent αL) (copulaRightPhaseEvent αR) p q = oneParamProb r αL αR p q := by
  let C : Copula := Copula.mix ⟨r, hr⟩ Copula.frechetUpper Copula.frechetLower
  have hp : ∀ {f : ℝ × ℝ → ℝ} (hf : Measurable f) {α : Fin 2 → ℝ} (hα : IsSaturatedVolFrac α)
      (hmap : C.measure.map f = unitUniformMeasure),
      let E : Fin 2 → Set (ℝ × ℝ) := fun s ↦
        if s = 0 then f ⁻¹' Set.Iic (α 0) else f ⁻¹' Set.Ioi (α 0)
      (∀ s, MeasurableSet (E s)) ∧ Disjoint (E 0) (E 1) ∧ E 0 ∪ E 1 = Set.univ ∧
        eventVolFrac C.measure E = α := by
    intro f hf α hα hmap E
    have hm : ∀ s, MeasurableSet (E s) := fun s ↦ by
      rcases fin2_eq_zero_or_one s with rfl | rfl
      exacts [measurableSet_Iic.preimage hf, measurableSet_Ioi.preimage hf]
    have hd : Disjoint (E 0) (E 1) := Set.disjoint_left.mpr fun _ hle hgt ↦ not_lt_of_ge hle hgt
    have hu : E 0 ∪ E 1 = Set.univ := by
      change _ ⁻¹' _ ∪ _ ⁻¹' _ = _; rw [← Set.preimage_union, Set.Iic_union_Ioi, Set.preimage_univ]
    have h0 : eventVolFrac C.measure E 0 = α 0 := by
      rw [eventVolFrac_def]; change C.measure.real (f ⁻¹' Set.Iic (α 0)) = α 0
      rw [measureReal_def, ← Measure.map_apply hf measurableSet_Iic, hmap, ← measureReal_def,
        measureReal_Iic_unitUniformMeasure_of_mem_Icc (hα.mem_Icc 0)]
    refine ⟨hm, hd, hu, funext fun s ↦ ?_⟩
    rcases fin2_eq_zero_or_one s with rfl | rfl; · exact h0
    linarith [(isSaturatedVolFrac_eventVolFrac C.measure hm hd hu).add_eq_one, hα.add_eq_one]
  obtain ⟨hmL, hdL, huL, hL⟩ := hp measurable_fst hαL C.fst_measure
  obtain ⟨hmR, hdR, huR, hR⟩ := hp measurable_snd hαR C.snd_measure
  have hmc : IsMarginallyConsistentProb αL αR
      (interfaceEventProb C.measure (copulaLeftPhaseEvent αL) (copulaRightPhaseEvent αR)) := by
    have h := isMarginallyConsistentProb_interfaceEventProb C.measure hmL hdL huL hmR hdR huR
    rwa [hL, hR] at h
  refine hmc.ext_zero_zero (isMarginallyConsistentProb_oneParamProb hr hαL hαR) ?_ p q
  rw [interfaceEventProb_def]; change C.measure.real (Set.Iic (αL 0) ×ˢ Set.Iic (αR 0)) = _
  rw [← jointCdf_def, C.jointCdf_measure, C.cdf_of_mem_Icc (hαL.mem_Icc 0) (hαR.mem_Icc 0),
    oneParamProb_diag_eq_mix_frechet hr hαL hαR 0]

/-- Unconditional standing-hypothesis non-vacuity witness for consistent two-point interface
probability matrices: distinct saturated volume fractions `αL = ![1 / 4, 3 / 4]` and
`αR = ![1 / 2, 1 / 2]`, `0 < interfaceMinVolFrac αL αR`, and `P = interfaceEventProb` on the
`(1 / 3)`-mixture of `Copula.frechetUpper` and `Copula.frechetLower`, yielding a unique interior
convexity parameter `r = 1 / 3` strictly between `stratifiedProb αL αR` and
`dispersedProb αL αR`. -/
theorem interfaceEventProb_nonvacuity_witness :
    ∃ (αL αR : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → ℝ),
      αL ≠ αR ∧ IsSaturatedVolFrac αL ∧ IsSaturatedVolFrac αR ∧
      IsConsistentInterfaceProb αL αR P ∧ 0 < interfaceMinVolFrac αL αR ∧
      (∃! r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ p q : Fin 2, P p q = oneParamProb r αL αR p q) ∧
      P ≠ stratifiedProb αL αR ∧ P ≠ dispersedProb αL αR := by
  let αL : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let αR : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hαL : IsSaturatedVolFrac αL :=
    IsSaturatedVolFrac.of_nonneg_of_add_eq_one
      (fun p ↦ by fin_cases p <;> norm_num [αL]) (by norm_num [αL])
  have hαR : IsSaturatedVolFrac αR :=
    IsSaturatedVolFrac.of_nonneg_of_add_eq_one
      (fun p ↦ by fin_cases p <;> norm_num [αR]) (by norm_num [αR])
  have hr : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  let C : Copula := Copula.mix ⟨1 / 3, hr⟩ Copula.frechetUpper Copula.frechetLower
  let P : Fin 2 → Fin 2 → ℝ :=
    interfaceEventProb C.measure (copulaLeftPhaseEvent αL) (copulaRightPhaseEvent αR)
  have hP_eq : ∀ p q : Fin 2, P p q = oneParamProb (1 / 3) αL αR p q :=
    fun p q ↦ interfaceEventProb_measure_mix_frechet hr hαL hαR p q
  have hP_cons : IsConsistentInterfaceProb αL αR P := by
    have h := isConsistentInterfaceProb_oneParamProb hr hαL hαR
    rwa [show oneParamProb (1 / 3) αL αR = P from funext fun p ↦ funext fun q ↦ (hP_eq p q).symm]
      at h
  have hmin : 0 < interfaceMinVolFrac αL αR := by
    rw [interfaceMinVolFrac_def]
    norm_num [αL, αR]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hne_strat : P ≠ stratifiedProb αL αR := by
    intro h
    have h01_eq := congrFun (congrFun h 0) 1
    rw [hP_eq 0 1, oneParamProb_of_ne_eq_add (1 / 3) hαL hαR h01] at h01_eq
    linarith
  have hne_disp : P ≠ dispersedProb αL αR := by
    intro h
    have h01_eq := congrFun (congrFun h 0) 1
    rw [hP_eq 0 1, ← oneParamProb_one αL αR 0 1] at h01_eq
    have habs := abs_oneParamProb_sub_eq (1 / 3) 1 hαL hαR 0 1
    rw [h01_eq, sub_self, abs_zero, eq_comm, mul_eq_zero] at habs
    rcases habs with habs' | hmin0
    · norm_num at habs'
    · exact hmin.ne' hmin0
  refine ⟨αL, αR, P, fun h ↦ by have := congrFun h 0; norm_num [αL, αR] at this,
    hαL, hαR, hP_cons, hmin, ⟨1 / 3, ⟨hr, hP_eq⟩, fun r' ⟨_, hPr'⟩ ↦ ?_⟩,
    hne_strat, hne_disp⟩
  have habs := abs_oneParamProb_sub_eq r' (1 / 3) hαL hαR 0 1
  rw [(hPr' 0 1).symm.trans (hP_eq 0 1), sub_self, abs_zero, eq_comm, mul_eq_zero,
    abs_eq_zero, sub_eq_zero] at habs
  exact habs.resolve_right hmin.ne'

/-! ### 5. Pure and Nearly-Pure Phase Formulas and Regime-Transition Clamping -/

theorem isSaturatedVolFrac_of_nearlyPure {α : Fin 2 → ℝ} {k l : Fin 2} (hkl : k ≠ l)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hk : α k = 1 - ε) (hl : α l = ε) :
    IsSaturatedVolFrac α := by
  refine IsSaturatedVolFrac.of_nonneg_of_add_eq_one (fun p ↦ ?_) ?_
  · rcases fin2_cases_ne hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases fin2_eq_zero_or_one p with rfl | rfl <;> linarith
  · rcases fin2_cases_ne hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
/-- Nearly-pure single-phase region formulas (`αL k = αR k = 1 - ε`, `αL l = αR l = ε`, `k ≠ l`,
`ε ≤ 1 / 2`). -/
theorem oneParamProb_singlePhase_region (r : ℝ) {αL αR : Fin 2 → ℝ} {k l : Fin 2} (hkl : k ≠ l)
    {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hLk : αL k = 1 - ε) (hLl : αL l = ε) (hRk : αR k = 1 - ε) (hRl : αR l = ε) :
    oneParamProb r αL αR k k = 1 - (1 + r) * ε ∧ oneParamProb r αL αR k l = r * ε ∧
    oneParamProb r αL αR l l = (1 - r) * ε ∧ oneParamProb r αL αR l k = r * ε :=
  ⟨by rw [oneParamProb_diag_of_ne r αL αR hkl, hLk, hRk, hRl, min_self,
        max_eq_left (by linarith)]; ring,
   by rw [oneParamProb_of_ne r αL αR hkl, hLk, hRk, hRl, sub_self, max_self,
        min_eq_right (by linarith)]; ring,
   by rw [oneParamProb_diag_of_ne r αL αR hkl.symm, hLl, hRl, hRk, min_self,
        max_eq_right (by linarith)]; ring,
   by rw [oneParamProb_of_ne r αL αR hkl.symm, hLl, hRl, hRk, sub_self, max_self,
        min_eq_left (by linarith)]; ring⟩
/-- Pure single-phase region (`ε = 0`): `oneParamProb r αL αR` is independent of `r`. -/
theorem oneParamProb_pure_singlePhase (r : ℝ) {αL αR : Fin 2 → ℝ} {k l : Fin 2} (hkl : k ≠ l)
    (hLk : αL k = 1) (hLl : αL l = 0) (hRk : αR k = 1) (hRl : αR l = 0) :
    oneParamProb r αL αR k k = 1 ∧ oneParamProb r αL αR k l = 0 ∧
    oneParamProb r αL αR l l = 0 ∧ oneParamProb r αL αR l k = 0 := by
  simpa using oneParamProb_singlePhase_region r hkl (ε := 0) (by norm_num)
    (by linarith) hLl (by linarith) hRl
/-- Sharp material interface formulas (`αL k = 1 - ε`, `αL l = ε`, `αR k = ε`, `αR l = 1 - ε`,
`k ≠ l`, `ε ≤ 1 / 2`). -/
theorem oneParamProb_sharpInterface (r : ℝ) {αL αR : Fin 2 → ℝ} {k l : Fin 2} (hkl : k ≠ l)
    {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hLk : αL k = 1 - ε) (hLl : αL l = ε) (hRk : αR k = ε) (hRl : αR l = 1 - ε) :
    oneParamProb r αL αR k k = (1 - r) * ε ∧ oneParamProb r αL αR k l = 1 - (2 - r) * ε ∧
    oneParamProb r αL αR l l = (1 - r) * ε ∧ oneParamProb r αL αR l k = r * ε :=
  ⟨by rw [oneParamProb_diag_of_ne r αL αR hkl, hLk, hRk, hRl, sub_self, max_self,
        min_eq_right (by linarith)]; ring,
   by rw [oneParamProb_of_ne r αL αR hkl, hLk, hRk, hRl, min_self,
        max_eq_left (by linarith)]; ring,
   by rw [oneParamProb_diag_of_ne r αL αR hkl.symm, hLl, hRl, hRk, sub_self, max_self,
        min_eq_left (by linarith)]; ring,
   by rw [oneParamProb_of_ne r αL αR hkl.symm, hLl, hRl, hRk, min_self,
        max_eq_right (by linarith)]; ring⟩
/-- Ideal sharp material interface (`ε = 0`): `oneParamProb r αL αR` is independent of `r`. -/
theorem oneParamProb_pure_sharpInterface (r : ℝ) {αL αR : Fin 2 → ℝ} {k l : Fin 2} (hkl : k ≠ l)
    (hLk : αL k = 1) (hLl : αL l = 0) (hRk : αR k = 0) (hRl : αR l = 1) :
    oneParamProb r αL αR k k = 0 ∧ oneParamProb r αL αR k l = 1 ∧
    oneParamProb r αL αR l l = 0 ∧ oneParamProb r αL αR l k = 0 := by
  simpa using oneParamProb_sharpInterface r hkl (ε := 0) (by norm_num)
    (by linarith) hLl hRk (by linarith)

/-- Perturbation bound for random regime transitions: `|Real.clampUnit (r + ε * q) - r| ≤ |ε|`. -/
theorem abs_clampUnit_add_mul_sub_le {r ε q : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.clampUnit (r + ε * q) - r| ≤ |ε| := by
  calc |Real.clampUnit (r + ε * q) - r|
      = |Real.clampUnit (r + ε * q) - Real.clampUnit r| := by
        rw [Real.clampUnit_of_mem_Icc hr]
    _ ≤ |(r + ε * q) - r| := Real.abs_clampUnit_sub_clampUnit_le (r + ε * q) r
    _ = |ε| * |q| := by rw [add_sub_cancel_left, abs_mul]
    _ ≤ |ε| * 1 := by gcongr; exact abs_le.mpr hq
    _ = |ε| := mul_one |ε|

/-- Stratified lower-boundary absorption (`r = 0`, `0 ≤ ε`, `q ≤ 0`). -/
theorem clampUnit_zero_add_mul_of_nonpos {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ≤ 0) :
    Real.clampUnit (0 + ε * q) = 0 := Real.clampUnit_of_nonpos (by nlinarith)

/-- Dispersed upper-boundary absorption (`r = 1`, `0 ≤ ε`, `0 ≤ q`). -/
theorem clampUnit_one_add_mul_of_nonneg {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q) :
    Real.clampUnit (1 + ε * q) = 1 := Real.clampUnit_of_one_le (by nlinarith)

/-- **Section 5.5 random regime transition** (`(\ref{eps})`): on any probability space `(Ω, μ)`
with random perturbation `q : Ω → ℝ` satisfying `q ω ∈ [-1, 1]` almost everywhere, for
`r ∈ [0, 1]` and `ε : ℝ`, the updated regime `Real.clampUnit (r + ε * q ω)` stays in `[0, 1]` and
deviates from `r` by at most `|ε|` almost everywhere. -/
theorem ae_mem_Icc_and_abs_sub_le_of_clampUnit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : Ω → ℝ} (hq : ∀ᵐ ω ∂μ, q ω ∈ Set.Icc (-1 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) :
    ∀ᵐ ω ∂μ, Real.clampUnit (r + ε * q ω) ∈ Set.Icc (0 : ℝ) 1 ∧
      |Real.clampUnit (r + ε * q ω) - r| ≤ |ε| := by
  filter_upwards [hq] with ω hω
  exact ⟨Real.clampUnit_mem_Icc _, abs_clampUnit_add_mul_sub_le hr hω⟩

/-- On a probability space, `ω ↦ |Real.clampUnit (r + ε * q ω) - r|` is integrable whenever `q` is
`AEStronglyMeasurable` and a.e. valued in `[-1, 1]`. -/
theorem integrable_abs_clampUnit_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {q : Ω → ℝ}
    (hq_meas : AEStronglyMeasurable q μ) (hq : ∀ᵐ ω ∂μ, q ω ∈ Set.Icc (-1 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) :
    Integrable (fun ω ↦ |Real.clampUnit (r + ε * q ω) - r|) μ := by
  have hcont : Continuous (fun x : ℝ ↦ |Real.clampUnit (r + ε * x) - r|) :=
    ((Real.continuous_clampUnit.comp
      (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).abs
  refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hq_meas) |ε| ?_
  filter_upwards [ae_mem_Icc_and_abs_sub_le_of_clampUnit μ hq hr ε] with ω ⟨_, hω⟩
  simpa [Real.norm_eq_abs] using hω

/-- Expected `L¹` regime-transition bound under explicit integrability of the clamped
perturbation increment. -/
theorem integral_abs_clampUnit_sub_le_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {q : Ω → ℝ}
    (hq : ∀ᵐ ω ∂μ, q ω ∈ Set.Icc (-1 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ)
    (hint : Integrable (fun ω ↦ |Real.clampUnit (r + ε * q ω) - r|) μ) :
    ∫ ω, |Real.clampUnit (r + ε * q ω) - r| ∂μ ≤ |ε| := by
  have hle : (fun ω ↦ |Real.clampUnit (r + ε * q ω) - r|) ≤ᵐ[μ] fun _ ↦ |ε| := by
    filter_upwards [ae_mem_Icc_and_abs_sub_le_of_clampUnit μ hq hr ε] with ω ⟨_, hω⟩
    exact hω
  calc ∫ ω, |Real.clampUnit (r + ε * q ω) - r| ∂μ
      ≤ ∫ _ : Ω, |ε| ∂μ := integral_mono_ae hint (integrable_const |ε|) hle
    _ = |ε| := by rw [integral_const, probReal_univ, one_smul]

/-- **Section 5.5 expected regime transition bound** (`(\ref{eps})`): on any probability space
`(Ω, μ)` with a measurable random perturbation `q : Ω → ℝ` satisfying `q ω ∈ [-1, 1]` almost
everywhere and `r ∈ [0, 1]`, the expected regime step satisfies
`∫ ω, |Real.clampUnit (r + ε * q ω) - r| ∂μ ≤ |ε|`. -/
theorem integral_abs_clampUnit_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {q : Ω → ℝ}
    (hq_meas : AEStronglyMeasurable q μ) (hq : ∀ᵐ ω ∂μ, q ω ∈ Set.Icc (-1 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) :
    ∫ ω, |Real.clampUnit (r + ε * q ω) - r| ∂μ ≤ |ε| :=
  integral_abs_clampUnit_sub_le_of_integrable μ hq hr ε
    (integrable_abs_clampUnit_sub μ hq_meas hq hr ε)

end Papers.arxiv_2204_01083
