module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Ozdaglar, Sarath Pattathil, Jiawei
   Zhang, Kaiqing Zhang, "What is a Good Metric to Study Generalization of Minimax Learners?",
   arXiv:2206.04502 (v1), https://arxiv.org/abs/2206.04502. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2206_04502.Defs

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Algorithmic Stability and Minimax Generalization Bounds

Formalizes Section 2 and Appendix A of Ozdaglar, Pattathil, Zhang, and Zhang, *What is a Good
Metric to Study Generalization of Minimax Learners?* (`arXiv:2206.04502v1`):

* Minimization primal risk decomposition (`Preliminary.tex:64-88`).
* Hardt–Recht–Singer stability bound (`Preliminary.tex:96-106`, `\label{hardt}`).
* Minimax generalization under interchangeability (`Preliminary.tex:113-150`, `\label{exc}`;
  `Metric.tex:85-94`, `\label{remark:interchange}`).
* Adversarial training interchangeability and sign-typo witness (`Preliminary.tex:155-172`,
  `\label{adv}`).
* Farnia–Ozdaglar interchange and strongly concave bounds (`Appendix.tex:29-36`,
  `\label{thm:farnia_1}`).

## Main declarations

* `empRiskMin`, `popRiskMin`, `genErrPrimalRiskMin`,
  `integral_sInf_empRiskMin_le_sInf_popRiskMin`, `popRiskMin_sub_sInf_le_of_genErrPrimalRiskMin_le`:
  minimization risks and excess-risk bounds.
* `IsStableMinAlg`, `measurePreserving_update_swap_prod`, `hardt_stability_bound`, `thm_hardt`:
  algorithmic stability and the Hardt–Recht–Singer generalization bound.
* `fMax`, `fMax_lipschitz`, `thm_exc_abs`, `thm_exc`, `remark_interchange`: pointwise max envelope
  and minimax generalization under max–expectation interchangeability.
* `advBallDomain`, `advObj`, `adv_interchange`, `adv_genErrPrimalRisk_le`,
  `adv_pos_infty_indicator_trivial`: adversarial training over closed balls and `+\infty`
  indicator degeneracy witness.
* `farnia_interchange_bound`, `farnia_interchange_bound_one`, `popMaxArg`, `popMaxArg_lipschitz`,
  `farnia_stronglyConcave_bound`, `not_abs_genErrPrimalRisk_le_farnia_bound`: Farnia–Ozdaglar
  interchange and nonconvex–strongly-concave stability bounds.

## Formalization notes

* In `Preliminary.tex:159` (`\label{adv}`), stating `ι_B(v) = +∞` off `B(z, ε₀)` for a
  maximization problem collapses `sup_θ` to `+∞` whenever `B(z, ε₀) ≠ univ`
  (`adv_pos_infty_indicator_trivial`); we formalize the intended domain restriction
  `θ_z ∈ Metric.closedBall z ε₀`.

## Sharpness remarks

* In `Appendix.tex:34` (`\label{thm:farnia_1}`), the compiled one-sided strongly concave bound
  `ζ_gen^P(A) ≤ L√(κ²+1)ε` is true as stated (`farnia_stronglyConcave_bound`);
  `not_abs_genErrPrimalRisk_le_farnia_bound` shows that an unstated two-sided absolute-value bound
  does not hold in general.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace Papers.arxiv_2206_04502

private lemma integral_sub_const_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ∫ x, (f x - c) ∂μ = (∫ x, f x ∂μ) - c := by
  rw [integral_sub hf (integrable_const c), integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {φ : β → ℝ} (hφ : Integrable φ ν) :
    ∫ x, φ (f x) ∂μ = ∫ y, φ y ∂ν := by
  have h := integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hφ.aestronglyMeasurable)
  rw [hf.map_eq] at h
  exact h.symm

section MinimizationDecomposition

variable {Hw Z ΩA : Type*}

/-- Empirical minimization objective `r_S(w) = (1 / n) ∑ i, g(w; z_i)`. -/
def empRiskMin (g : Hw → Z → ℝ) {n : ℕ} (S : Fin n → Z) (w : Hw) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, g w (S i)

theorem empRiskMin_def (g : Hw → Z → ℝ) {n : ℕ} (S : Fin n → Z) :
    empRiskMin g S = fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g w (S i) := by rfl

@[simp, grind =]
theorem empRiskMin_apply (g : Hw → Z → ℝ) {n : ℕ} (S : Fin n → Z) (w : Hw) :
    empRiskMin g S w = (n : ℝ)⁻¹ * ∑ i : Fin n, g w (S i) := by rfl

/-- Population minimization objective `r(w) = ∫ z, g(w; z) ∂Pz`. -/
def popRiskMin [MeasurableSpace Z] (g : Hw → Z → ℝ) (Pz : Measure Z) (w : Hw) : ℝ :=
  ∫ z, g w z ∂Pz

theorem popRiskMin_def [MeasurableSpace Z] (g : Hw → Z → ℝ) (Pz : Measure Z) :
    popRiskMin g Pz = fun w ↦ ∫ z, g w z ∂Pz := by rfl

@[simp, grind =]
theorem popRiskMin_apply [MeasurableSpace Z] (g : Hw → Z → ℝ) (Pz : Measure Z) (w : Hw) :
    popRiskMin g Pz w = ∫ z, g w z ∂Pz := by rfl

/-- Minimization primal-risk generalization error `ζ_{gen}^{P,min}(A)`. -/
def genErrPrimalRiskMin [MeasurableSpace Z] [MeasurableSpace ΩA] (g : Hw → Z → ℝ)
    (Pz : Measure Z) (PA : Measure ΩA) {n : ℕ} (alg : (Fin n → Z) → ΩA → Hw) : ℝ :=
  ∫ S, ∫ ω, (popRiskMin g Pz (alg S ω) - empRiskMin g S (alg S ω)) ∂PA
    ∂(Measure.pi fun _ : Fin n ↦ Pz)

theorem genErrPrimalRiskMin_def [MeasurableSpace Z] [MeasurableSpace ΩA] (g : Hw → Z → ℝ)
    (Pz : Measure Z) (PA : Measure ΩA) {n : ℕ} (alg : (Fin n → Z) → ΩA → Hw) :
    genErrPrimalRiskMin g Pz PA alg =
      ∫ S, ∫ ω, (popRiskMin g Pz (alg S ω) - empRiskMin g S (alg S ω)) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) := by rfl

theorem empRiskMin_eq_empRisk (g : Hw → Z → ℝ) {n : ℕ} (S : Fin n → Z) (w : Hw) :
    empRiskMin g S w = empRisk (fun w (_ : Unit) z ↦ g w z) S w () := by
  rw [empRiskMin_apply, empRisk_def]

theorem popRiskMin_eq_popRisk [MeasurableSpace Z] (g : Hw → Z → ℝ) (Pz : Measure Z) (w : Hw) :
    popRiskMin g Pz w = popRisk (fun w (_ : Unit) z ↦ g w z) Pz w () := by
  rw [popRiskMin_apply, popRisk_def]

theorem primalEmpRisk_unit (g : Hw → Z → ℝ) {n : ℕ} (S : Fin n → Z) (w : Hw) :
    primalEmpRisk (fun w (_ : Unit) z ↦ g w z) ({()} : Set Unit) S w = empRiskMin g S w := by
  rw [primalEmpRisk_def, Set.image_singleton, csSup_singleton, empRiskMin_eq_empRisk]

theorem primalPopRisk_unit [MeasurableSpace Z] (g : Hw → Z → ℝ) (Pz : Measure Z) (w : Hw) :
    primalPopRisk (fun w (_ : Unit) z ↦ g w z) Pz ({()} : Set Unit) w = popRiskMin g Pz w := by
  rw [primalPopRisk_def, Set.image_singleton, csSup_singleton, popRiskMin_eq_popRisk]

theorem genErrPrimalRisk_unit [MeasurableSpace Z] [MeasurableSpace ΩA] (g : Hw → Z → ℝ)
    (Pz : Measure Z) (PA : Measure ΩA) {n : ℕ} (alg : (Fin n → Z) → ΩA → Hw) :
    genErrPrimalRisk (fun w (_ : Unit) z ↦ g w z) Pz ({()} : Set Unit) PA
        (fun S ω ↦ (alg S ω, ())) = genErrPrimalRiskMin g Pz PA alg := by
  rw [genErrPrimalRisk_def, genErrPrimalRiskMin_def]
  simp only [primalPopRisk_unit, primalEmpRisk_unit]

/-- For `1 ≤ n` and fixed `w`, `S ↦ empRiskMin g S w` is integrable with expectation
`popRiskMin g Pz w`. -/
theorem integral_empRiskMin_eq_popRiskMin [MeasurableSpace Z] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {g : Hw → Z → ℝ} {n : ℕ} (hn : 1 ≤ n) {w : Hw}
    (hInt : Integrable (fun z ↦ g w z) Pz) :
    Integrable (fun S : Fin n → Z ↦ empRiskMin g S w) (Measure.pi fun _ : Fin n ↦ Pz) ∧
      ∫ S, empRiskMin g S w ∂(Measure.pi fun _ : Fin n ↦ Pz) = popRiskMin g Pz w := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  have hterm (i : Fin n) : Integrable (fun S : Fin n → Z ↦ g w (S i)) PS :=
    (measurePreserving_eval (fun _ : Fin n ↦ Pz) i).integrable_comp_of_integrable hInt
  have hsumInt : Integrable (fun S : Fin n → Z ↦ ∑ i : Fin n, g w (S i)) PS :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  refine ⟨by simpa only [empRiskMin_def] using hsumInt.const_mul (n : ℝ)⁻¹, ?_⟩
  have heval (i : Fin n) : ∫ S, g w (S i) ∂PS = ∫ z, g w z ∂Pz :=
    integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ Pz) i) hInt
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  calc ∫ S, empRiskMin g S w ∂PS
      = (n : ℝ)⁻¹ * ∫ S, (∑ i : Fin n, g w (S i)) ∂PS := by
        simp only [empRiskMin_apply, integral_const_mul]
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ S, g w (S i) ∂PS := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hterm i]
    _ = (n : ℝ)⁻¹ * ∑ _ : Fin n, ∫ z, g w z ∂Pz := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ heval i
    _ = popRiskMin g Pz w := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, popRiskMin_apply]

/-- Jensen's inequality for empirical minima (`Preliminary.tex:80`):
`E_S [inf_{w ∈ W} r_S(w)] ≤ inf_{w ∈ W} r(w)`. -/
theorem integral_sInf_empRiskMin_le_sInf_popRiskMin [MeasurableSpace Z] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {g : Hw → Z → ℝ} {W : Set Hw} {n : ℕ} (hn : 1 ≤ n)
    (hWne : W.Nonempty) (hInt : ∀ w ∈ W, Integrable (fun z ↦ g w z) Pz)
    (hBddS : ∀ S : Fin n → Z, BddBelow (empRiskMin g S '' W))
    (hIntInf : Integrable (fun S ↦ sInf (empRiskMin g S '' W)) (Measure.pi fun _ : Fin n ↦ Pz)) :
    ∫ S, sInf (empRiskMin g S '' W) ∂(Measure.pi fun _ : Fin n ↦ Pz) ≤
      sInf (popRiskMin g Pz '' W) := by
  refine le_csInf (hWne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hIntEmp, hEq⟩ := integral_empRiskMin_eq_popRiskMin hn (hInt w hw)
  exact (integral_mono hIntInf hIntEmp fun S ↦ csInf_le (hBddS S) ⟨w, hw, rfl⟩).trans_eq hEq

/-- General minimization excess-risk inequality (`Preliminary.tex:76-83`). -/
theorem popRiskMin_sub_sInf_le_empRiskMin_sub_sInf_add [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {g : Hw → Z → ℝ} {W : Set Hw} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw} {ε : ℝ}
    (hn : 1 ≤ n) (hWne : W.Nonempty) (hInt : ∀ w ∈ W, Integrable (fun z ↦ g w z) Pz)
    (hBddS : ∀ S : Fin n → Z, BddBelow (empRiskMin g S '' W))
    (hIntInf : Integrable (fun S ↦ sInf (empRiskMin g S '' W)) (Measure.pi fun _ : Fin n ↦ Pz))
    (hIntPop : Integrable (fun S ↦ ∫ ω, popRiskMin g Pz (alg S ω) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hIntEmp : Integrable (fun S ↦ ∫ ω, empRiskMin g S (alg S ω) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hAlgPop : ∀ S, Integrable (fun ω ↦ popRiskMin g Pz (alg S ω)) PA)
    (hAlgEmp : ∀ S, Integrable (fun ω ↦ empRiskMin g S (alg S ω)) PA)
    (hgen : genErrPrimalRiskMin g Pz PA alg ≤ ε) :
    ∫ S, ∫ ω, (popRiskMin g Pz (alg S ω) - sInf (popRiskMin g Pz '' W)) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) ≤
      (∫ S, ∫ ω, (empRiskMin g S (alg S ω) - sInf (empRiskMin g S '' W)) ∂PA
          ∂(Measure.pi fun _ : Fin n ↦ Pz)) + ε := by
  let PS : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ Pz
  have hLHS :
      (∫ S, ∫ ω, (popRiskMin g Pz (alg S ω) - sInf (popRiskMin g Pz '' W)) ∂PA ∂PS) =
        (∫ S, ∫ ω, popRiskMin g Pz (alg S ω) ∂PA ∂PS) - sInf (popRiskMin g Pz '' W) := by
    simp_rw [fun S ↦ integral_sub_const_prob (hAlgPop S) (sInf (popRiskMin g Pz '' W))]
    exact integral_sub_const_prob hIntPop _
  have hRHS :
      (∫ S, ∫ ω, (empRiskMin g S (alg S ω) - sInf (empRiskMin g S '' W)) ∂PA ∂PS) =
        (∫ S, ∫ ω, empRiskMin g S (alg S ω) ∂PA ∂PS) -
          ∫ S, sInf (empRiskMin g S '' W) ∂PS := by
    simp_rw [fun S ↦ integral_sub_const_prob (hAlgEmp S) (sInf (empRiskMin g S '' W))]
    exact integral_sub hIntEmp hIntInf
  have hgenEq : genErrPrimalRiskMin g Pz PA alg =
      (∫ S, ∫ ω, popRiskMin g Pz (alg S ω) ∂PA ∂PS) -
        (∫ S, ∫ ω, empRiskMin g S (alg S ω) ∂PA ∂PS) := by
    rw [genErrPrimalRiskMin_def]
    simp_rw [fun S ↦ integral_sub (hAlgPop S) (hAlgEmp S)]
    exact integral_sub hIntPop hIntEmp
  have hjensen := integral_sInf_empRiskMin_le_sInf_popRiskMin hn hWne hInt hBddS hIntInf
  change (∫ S, ∫ ω, (popRiskMin g Pz (alg S ω) - sInf (popRiskMin g Pz '' W)) ∂PA ∂PS) ≤
    (∫ S, ∫ ω, (empRiskMin g S (alg S ω) - sInf (empRiskMin g S '' W)) ∂PA ∂PS) + ε
  rw [hLHS, hRHS]
  rw [hgenEq] at hgen
  linarith

/-- Empirical-risk-minimizer excess-risk bound (`Preliminary.tex:82-87`):
if `alg` achieves the empirical minimum on `W` and `genErrPrimalRiskMin g Pz PA alg ≤ ε`, then
`E_S E_A[r(w_S^A) - inf_{w ∈ W} r(w)] ≤ ε`. -/
theorem popRiskMin_sub_sInf_le_of_genErrPrimalRiskMin_le [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {g : Hw → Z → ℝ} {W : Set Hw} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw} {ε : ℝ}
    (hn : 1 ≤ n) (hWne : W.Nonempty) (hInt : ∀ w ∈ W, Integrable (fun z ↦ g w z) Pz)
    (hIntInf : Integrable (fun S ↦ sInf (empRiskMin g S '' W)) (Measure.pi fun _ : Fin n ↦ Pz))
    (hIntPop : Integrable (fun S ↦ ∫ ω, popRiskMin g Pz (alg S ω) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hIntEmp : Integrable (fun S ↦ ∫ ω, empRiskMin g S (alg S ω) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hAlgPop : ∀ S, Integrable (fun ω ↦ popRiskMin g Pz (alg S ω)) PA)
    (hAlgEmp : ∀ S, Integrable (fun ω ↦ empRiskMin g S (alg S ω)) PA)
    (hERM : ∀ S ω, alg S ω ∈ W ∧ IsMinOn (empRiskMin g S) W (alg S ω))
    (hgen : genErrPrimalRiskMin g Pz PA alg ≤ ε) :
    ∫ S, ∫ ω, (popRiskMin g Pz (alg S ω) - sInf (popRiskMin g Pz '' W)) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) ≤ ε := by
  have hBddS : ∀ S : Fin n → Z, BddBelow (empRiskMin g S '' W) := fun S ↦ by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure PA
    exact ⟨empRiskMin g S (alg S ω₀), by rintro _ ⟨w, hw, rfl⟩; exact (hERM S ω₀).2 hw⟩
  have hmain := popRiskMin_sub_sInf_le_empRiskMin_sub_sInf_add hn hWne hInt hBddS hIntInf
    hIntPop hIntEmp hAlgPop hAlgEmp hgen
  have hzero : ∀ S ω, empRiskMin g S (alg S ω) - sInf (empRiskMin g S '' W) = 0 := fun S ω ↦ by
    obtain ⟨hmem, hmin⟩ := hERM S ω
    have hleast : IsLeast (empRiskMin g S '' W) (empRiskMin g S (alg S ω)) :=
      ⟨⟨alg S ω, hmem, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmin hw⟩
    rw [hleast.csInf_eq, sub_self]
  simpa only [hzero, integral_zero, zero_add] using hmain

end MinimizationDecomposition

section HardtRechtSinger

variable {Hw Z ΩA : Type*}

/-- Algorithmic stability for stochastic minimization (`Preliminary.tex:96-99`, `Θ = {()}`). -/
def IsStableMinAlg [SeminormedAddCommGroup Hw] [MeasurableSpace ΩA]
    {n : ℕ} (ε : ℝ) (PA : Measure ΩA) (alg : (Fin n → Z) → ΩA → Hw) : Prop :=
  0 ≤ ε ∧ ∀ S S' : Fin n → Z, Neighboring S S' → ∫ ω, ‖alg S ω - alg S' ω‖ ∂PA ≤ ε

theorem isStableMinAlg_def [SeminormedAddCommGroup Hw] [MeasurableSpace ΩA]
    {n : ℕ} (ε : ℝ) (PA : Measure ΩA) (alg : (Fin n → Z) → ΩA → Hw) :
    IsStableMinAlg ε PA alg =
      (0 ≤ ε ∧ ∀ S S' : Fin n → Z, Neighboring S S' → ∫ ω, ‖alg S ω - alg S' ω‖ ∂PA ≤ ε) := by
  rfl

@[simp, grind =]
theorem isStableMinAlg_iff [SeminormedAddCommGroup Hw] [MeasurableSpace ΩA]
    {n : ℕ} {ε : ℝ} {PA : Measure ΩA} {alg : (Fin n → Z) → ΩA → Hw} :
    IsStableMinAlg ε PA alg ↔
      0 ≤ ε ∧ ∀ S S' : Fin n → Z, Neighboring S S' → ∫ ω, ‖alg S ω - alg S' ω‖ ∂PA ≤ ε := by
  rfl

theorem IsStableAlg.isStableMinAlg_fst {Hθ : Type*} [SeminormedAddCommGroup Hw]
    [SeminormedAddCommGroup Hθ] [MeasurableSpace ΩA] {n : ℕ} {ε : ℝ} {PA : Measure ΩA}
    {alg : (Fin n → Z) → ΩA → Hw × Hθ} (h : IsStableAlg ε PA alg) :
    IsStableMinAlg ε PA (fun S ω ↦ (alg S ω).1) := by
  rw [isStableAlg_iff] at h
  exact ⟨h.1, fun S S' hne ↦ (h.2 S S' hne).1⟩

theorem isStableAlg_unit_iff [SeminormedAddCommGroup Hw] [MeasurableSpace ΩA]
    {n : ℕ} {ε : ℝ} {PA : Measure ΩA} {alg : (Fin n → Z) → ΩA → Hw} :
    IsStableAlg ε PA (fun S ω ↦ (alg S ω, ())) ↔ IsStableMinAlg ε PA alg := by
  rw [isStableAlg_iff, isStableMinAlg_iff]
  simp only [sub_self, norm_zero, integral_zero]
  exact ⟨fun ⟨hε, h⟩ ↦ ⟨hε, fun S S' hne ↦ (h S S' hne).1⟩,
    fun ⟨hε, h⟩ ↦ ⟨hε, fun S S' hne ↦ ⟨h S S' hne, hε⟩⟩⟩

private def updateSwapEquiv [MeasurableSpace Z] (n : ℕ) (i : Fin n) :
    (Fin n → Z) × Z ≃ᵐ (Fin n → Z) × Z :=
  let f : (Fin n → Z) × Z → (Fin n → Z) × Z := fun p ↦ (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive f := fun ⟨S, z'⟩ ↦
    Prod.ext (by ext j; by_cases hj : j = i <;> simp [f, hj]) (by simp [f])
  have hm : Measurable f :=
    measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst)
  ⟨hinv.toPerm f, hm, hm⟩

/-- Resampling the `i`-th coordinate while keeping the replaced entry as the fresh coordinate
preserves `(Measure.pi fun _ : Fin n ↦ Pz).prod Pz`. -/
theorem measurePreserving_update_swap_prod [MeasurableSpace Z] (Pz : Measure Z)
    [IsProbabilityMeasure Pz] (n : ℕ) (i : Fin n) :
    MeasurePreserving (fun p : (Fin n → Z) × Z ↦ (Function.update p.1 i p.2, p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod Pz)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod Pz) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  let T : (Fin n → Z) × Z → (Fin n → Z) × Z := fun p ↦ (Function.update p.1 i p.2, p.1 i)
  have hTmeas : Measurable T :=
    measurable_update'.prodMk ((measurable_pi_apply i).comp measurable_fst)
  refine ⟨hTmeas, ?_⟩
  have hmap_eq : (PS.prod Pz).map Prod.swap = ((PS.prod Pz).map T).map Prod.swap := by
    refine Measure.ext_prod_pi fun B hB s hs ↦ ?_
    have hpre : T ⁻¹' (Set.univ.pi s ×ˢ B) = Set.univ.pi (Function.update s i B) ×ˢ s i := by
      ext ⟨S, z'⟩
      simp only [T, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · rintro ⟨hS, hz⟩
        refine ⟨fun j ↦ ?_, by simpa using hS i⟩
        by_cases hj : j = i
        · subst hj; simpa using hz
        · simpa [Function.update_of_ne hj] using hS j
      · rintro ⟨hS, hz⟩
        refine ⟨fun j ↦ ?_, by simpa using hS i⟩
        by_cases hj : j = i
        · subst hj; simpa using hz
        · simpa [Function.update_of_ne hj] using hS j
    have hpre_swap : Prod.swap ⁻¹' (B ×ˢ Set.univ.pi s) = Set.univ.pi s ×ˢ B := by
      ext ⟨S, z'⟩; simp [and_comm]
    rw [Measure.map_apply measurable_swap (hB.prod (MeasurableSet.univ_pi hs)),
      Measure.map_apply measurable_swap (hB.prod (MeasurableSet.univ_pi hs)),
      Measure.map_apply hTmeas (by simpa [hpre_swap] using (MeasurableSet.univ_pi hs).prod hB),
      hpre_swap, hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Pz (s j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ Pz (Function.update s i B j))
        (Finset.mem_univ i)]
    have hprod_erase :
        ∏ j ∈ Finset.univ.erase i, Pz (Function.update s i B j) =
          ∏ j ∈ Finset.univ.erase i, Pz (s j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod_erase, Function.update_self]
    ring
  have hinj :
      Function.Injective (Measure.map (Prod.swap : (Fin n → Z) × Z → Z × (Fin n → Z))) := by
    intro μ ν h
    calc μ = (μ.map Prod.swap).map Prod.swap := by
          rw [Measure.map_map measurable_swap measurable_swap]; simp
      _ = (ν.map Prod.swap).map Prod.swap := by rw [h]
      _ = ν := by rw [Measure.map_map measurable_swap measurable_swap]; simp
  exact (hinj hmap_eq).symm

private lemma hardt_pop_avg_eq {U Z ΩA : Type*} [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {g : U → Z → ℝ} {n : ℕ} (hn : 1 ≤ n) (alg : (Fin n → Z) → ΩA → U)
    (hIntPop : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ g (alg q.1.1 q.1.2) q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz)) :
    Integrable (fun q : ((Fin n → Z) × Z) × ΩA ↦ g (alg q.1.1 q.2) q.1.2)
        (((Measure.pi fun _ : Fin n ↦ Pz).prod Pz).prod PA) ∧
      (∫ p : (Fin n → Z) × ΩA, popRiskMin g Pz (alg p.1 p.2)
          ∂((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ q : (Fin n → Z) × Z,
          (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA)
          ∂((Measure.pi fun _ : Fin n ↦ Pz).prod Pz) := by
  let PS : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ Pz
  let eShuffle : ((Fin n → Z) × ΩA) × Z ≃ᵐ ((Fin n → Z) × Z) × ΩA :=
    MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hmpShuffle : MeasurePreserving eShuffle ((PS.prod PA).prod Pz) ((PS.prod Pz).prod PA) :=
    (measurePreserving_prodAssoc PS Pz PA).symm.comp
      (((MeasurePreserving.id PS).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc PS PA Pz))
  have heShuffle_symm (q : ((Fin n → Z) × Z) × ΩA) :
      eShuffle.symm q = ((q.1.1, q.2), q.1.2) := rfl
  have hPopOnProd : Integrable (fun q : ((Fin n → Z) × Z) × ΩA ↦ g (alg q.1.1 q.2) q.1.2)
      ((PS.prod Pz).prod PA) := by
    have h := (hmpShuffle.symm.integrable_comp_emb eShuffle.symm.measurableEmbedding).2 hIntPop
    simpa only [Function.comp_def, heShuffle_symm] using h
  refine ⟨hPopOnProd, ?_⟩
  have hPopIntEq :
      (∫ p : (Fin n → Z) × ΩA, popRiskMin g Pz (alg p.1 p.2) ∂(PS.prod PA)) =
        ∫ q : (Fin n → Z) × Z, (∫ ω, g (alg q.1 ω) q.2 ∂PA) ∂(PS.prod Pz) := by
    calc (∫ p : (Fin n → Z) × ΩA, popRiskMin g Pz (alg p.1 p.2) ∂(PS.prod PA))
        = ∫ q : ((Fin n → Z) × ΩA) × Z, g (alg q.1.1 q.1.2) q.2 ∂((PS.prod PA).prod Pz) := by
          rw [integral_prod _ hIntPop]; rfl
      _ = ∫ q : ((Fin n → Z) × Z) × ΩA, g (alg q.1.1 q.2) q.1.2 ∂((PS.prod Pz).prod PA) := by
          rw [← hmpShuffle.symm.integral_comp' (fun q ↦ g (alg q.1.1 q.1.2) q.2)]; rfl
      _ = ∫ q : (Fin n → Z) × Z, (∫ ω, g (alg q.1 ω) q.2 ∂PA) ∂(PS.prod Pz) :=
          integral_prod _ hPopOnProd
  have hSwapTerm (i : Fin n) :
      (∫ q : (Fin n → Z) × Z, (∫ ω, g (alg q.1 ω) q.2 ∂PA) ∂(PS.prod Pz)) =
        ∫ q : (Fin n → Z) × Z, (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA)
          ∂(PS.prod Pz) := by
    have hmpE : MeasurePreserving (updateSwapEquiv n i) (PS.prod Pz) (PS.prod Pz) :=
      measurePreserving_update_swap_prod Pz n i
    rw [← hmpE.integral_comp' (fun q : (Fin n → Z) × Z ↦ ∫ ω, g (alg q.1 ω) q.2 ∂PA)]
    rfl
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [hPopIntEq]
  have hcongr :
      (∑ i : Fin n, ∫ q : (Fin n → Z) × Z,
          (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) ∂(PS.prod Pz)) =
        ∑ _ : Fin n, ∫ q : (Fin n → Z) × Z, (∫ ω, g (alg q.1 ω) q.2 ∂PA) ∂(PS.prod Pz) :=
    Finset.sum_congr rfl fun i _ ↦ (hSwapTerm i).symm
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

private lemma hardt_emp_avg_eq {U Z ΩA : Type*} [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {g : U → Z → ℝ} {n : ℕ} (alg : (Fin n → Z) → ΩA → U)
    (hIntEmp : ∀ i : Fin n, Integrable (fun p : (Fin n → Z) × ΩA ↦ g (alg p.1 p.2) (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) :
    (∫ p : (Fin n → Z) × ΩA, empRiskMin g p.1 (alg p.1 p.2)
        ∂((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ q : (Fin n → Z) × Z,
        (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA) ∂((Measure.pi fun _ : Fin n ↦ Pz).prod Pz) := by
  let PS : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ Pz
  have hmpDrop : MeasurePreserving (fun q : ((Fin n → Z) × Z) × ΩA ↦ (q.1.1, q.2))
      ((PS.prod Pz).prod PA) (PS.prod PA) :=
    measurePreserving_fst.prod (MeasurePreserving.id PA)
  have hEmpIntEq (i : Fin n) :
      (∫ p : (Fin n → Z) × ΩA, g (alg p.1 p.2) (p.1 i) ∂(PS.prod PA)) =
        ∫ q : (Fin n → Z) × Z, (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA) ∂(PS.prod Pz) := by
    rw [← integral_comp_measurePreserving hmpDrop (hIntEmp i)]
    exact integral_prod _ (hmpDrop.integrable_comp_of_integrable (hIntEmp i))
  simp only [empRiskMin_def, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hIntEmp i]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hEmpIntEq i

private lemma hardt_coord_diff_le {U Z ΩA : Type*} [SeminormedAddCommGroup U] [MeasurableSpace Z]
    [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA}
    [IsProbabilityMeasure PA] {K : Set U} {g : U → Z → ℝ} {n : ℕ}
    {alg : (Fin n → Z) → ΩA → U} {Lbar ε : ℝ} (hL : 0 ≤ Lbar) (hK : ∀ S ω, alg S ω ∈ K)
    (hLip : ∀ w₁ ∈ K, ∀ w₂ ∈ K, ∀ z : Z, |g w₁ z - g w₂ z| ≤ Lbar * ‖w₁ - w₂‖)
    (hStab : ∀ S S' : Fin n → Z, Neighboring S S' → ∫ ω, ‖alg S ω - alg S' ω‖ ∂PA ≤ ε)
    (hPopOnProd : Integrable (fun q : ((Fin n → Z) × Z) × ΩA ↦ g (alg q.1.1 q.2) q.1.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod Pz).prod PA))
    (hIntEmp : ∀ i : Fin n, Integrable (fun p : (Fin n → Z) × ΩA ↦ g (alg p.1 p.2) (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖alg S ω - alg S' ω‖) PA)
    (i : Fin n) :
    |((∫ q : (Fin n → Z) × Z,
          (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA)
          ∂((Measure.pi fun _ : Fin n ↦ Pz).prod Pz)) -
        (∫ q : (Fin n → Z) × Z, (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA)
          ∂((Measure.pi fun _ : Fin n ↦ Pz).prod Pz)))| ≤ Lbar * ε := by
  let PS : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ Pz
  have hmpE : MeasurePreserving (updateSwapEquiv n i) (PS.prod Pz) (PS.prod Pz) :=
    measurePreserving_update_swap_prod Pz n i
  have hSwappedOnProd : Integrable
      (fun q : ((Fin n → Z) × Z) × ΩA ↦ g (alg (Function.update q.1.1 i q.1.2) q.2) (q.1.1 i))
      ((PS.prod Pz).prod PA) :=
    (hmpE.prod (MeasurePreserving.id PA)).integrable_comp_of_integrable hPopOnProd
  have hEmpOnProd : Integrable
      (fun q : ((Fin n → Z) × Z) × ΩA ↦ g (alg q.1.1 q.2) (q.1.1 i)) ((PS.prod Pz).prod PA) :=
    (measurePreserving_fst.prod (MeasurePreserving.id PA)).integrable_comp_of_integrable
      (hIntEmp i)
  have hI1 := hSwappedOnProd.integral_prod_left
  have hI2 := hEmpOnProd.integral_prod_left
  have haeBound : ∀ᵐ q : (Fin n → Z) × Z ∂(PS.prod Pz),
      |(∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) -
        (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA)| ≤ Lbar * ε := by
    filter_upwards [hSwappedOnProd.prod_right_ae, hEmpOnProd.prod_right_ae] with q hq1 hq2
    rw [← integral_sub hq1 hq2]
    have hnb : Neighboring (Function.update q.1 i q.2) q.1 :=
      neighboring_symm (neighboring_update q.1 i q.2)
    have hnorm_le : |∫ ω, (g (alg (Function.update q.1 i q.2) ω) (q.1 i) -
        g (alg q.1 ω) (q.1 i)) ∂PA| ≤
        ∫ ω, |g (alg (Function.update q.1 i q.2) ω) (q.1 i) - g (alg q.1 ω) (q.1 i)| ∂PA := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω ↦ g (alg (Function.update q.1 i q.2) ω) (q.1 i) - g (alg q.1 ω) (q.1 i))
    have hlip_ω : ∫ ω, |g (alg (Function.update q.1 i q.2) ω) (q.1 i) -
          g (alg q.1 ω) (q.1 i)| ∂PA ≤
        ∫ ω, Lbar * ‖alg (Function.update q.1 i q.2) ω - alg q.1 ω‖ ∂PA :=
      integral_mono (hq1.sub hq2).abs ((hIntNorm _ _ hnb).const_mul Lbar)
        fun ω ↦ hLip _ (hK _ ω) _ (hK _ ω) (q.1 i)
    rw [integral_const_mul] at hlip_ω
    exact hnorm_le.trans (hlip_ω.trans (mul_le_mul_of_nonneg_left (hStab _ _ hnb) hL))
  calc |((∫ q : (Fin n → Z) × Z,
            (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) ∂(PS.prod Pz)) -
          (∫ q : (Fin n → Z) × Z, (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA) ∂(PS.prod Pz)))|
      = |∫ q : (Fin n → Z) × Z,
          ((∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) -
            (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA)) ∂(PS.prod Pz)| := by rw [integral_sub hI1 hI2]
    _ ≤ ∫ q : (Fin n → Z) × Z,
          |(∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) -
            (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA)| ∂(PS.prod Pz) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun q : (Fin n → Z) × Z ↦
            (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) -
              (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA))
    _ ≤ ∫ _ : (Fin n → Z) × Z, Lbar * ε ∂(PS.prod Pz) :=
        integral_mono_ae (hI1.sub hI2).abs (integrable_const _) haeBound
    _ = Lbar * ε := by simp [integral_const, probReal_univ]

/-- **Hardt–Recht–Singer stability bound** (general normed-space form):
for a `K`-valued algorithm with `ε`-stability and `Lbar`-Lipschitz loss `g(·; z)` on `K`,
`|E_S E_A [popRiskMin g Pz (alg S ω) - empRiskMin g S (alg S ω)]| ≤ Lbar * ε`. -/
theorem hardt_stability_bound {U : Type*} [SeminormedAddCommGroup U] [MeasurableSpace Z]
    [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA}
    [IsProbabilityMeasure PA] {K : Set U} {g : U → Z → ℝ} {n : ℕ}
    {alg : (Fin n → Z) → ΩA → U} {Lbar ε : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ Lbar) (_hε : 0 ≤ ε)
    (hK : ∀ S ω, alg S ω ∈ K)
    (hLip : ∀ w₁ ∈ K, ∀ w₂ ∈ K, ∀ z : Z, |g w₁ z - g w₂ z| ≤ Lbar * ‖w₁ - w₂‖)
    (hStab : ∀ S S' : Fin n → Z, Neighboring S S' → ∫ ω, ‖alg S ω - alg S' ω‖ ∂PA ≤ ε)
    (hIntPop : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ g (alg q.1.1 q.1.2) q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable (fun p : (Fin n → Z) × ΩA ↦ g (alg p.1 p.2) (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖alg S ω - alg S' ω‖) PA) :
    |genErrPrimalRiskMin g Pz PA alg| ≤ Lbar * ε := by
  let PS : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ Pz
  have hPopProd : Integrable (fun p : (Fin n → Z) × ΩA ↦ popRiskMin g Pz (alg p.1 p.2))
      (PS.prod PA) := by
    simpa only [popRiskMin_def] using hIntPop.integral_prod_left
  have hEmpProd : Integrable (fun p : (Fin n → Z) × ΩA ↦ empRiskMin g p.1 (alg p.1 p.2))
      (PS.prod PA) := by
    simpa only [empRiskMin_def] using
      (integrable_finsetSum Finset.univ fun i _ ↦ hIntEmp i).const_mul (n : ℝ)⁻¹
  have hgenEq : genErrPrimalRiskMin g Pz PA alg =
      (∫ p : (Fin n → Z) × ΩA, popRiskMin g Pz (alg p.1 p.2) ∂(PS.prod PA)) -
        (∫ p : (Fin n → Z) × ΩA, empRiskMin g p.1 (alg p.1 p.2) ∂(PS.prod PA)) := by
    rw [genErrPrimalRiskMin_def]
    change (∫ S, ∫ ω, (popRiskMin g Pz (alg S ω) - empRiskMin g S (alg S ω)) ∂PA ∂PS) = _
    rw [← integral_prod (fun p : (Fin n → Z) × ΩA ↦
      popRiskMin g Pz (alg p.1 p.2) - empRiskMin g p.1 (alg p.1 p.2)) (hPopProd.sub hEmpProd)]
    exact integral_sub hPopProd hEmpProd
  obtain ⟨hPopOnProd, hPopAvg⟩ := hardt_pop_avg_eq hn alg hIntPop
  have hEmpAvg := hardt_emp_avg_eq alg hIntEmp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [hgenEq, hPopAvg, hEmpAvg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hsum_abs :
      |∑ i : Fin n,
          ((∫ q : (Fin n → Z) × Z,
              (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) ∂(PS.prod Pz)) -
            (∫ q : (Fin n → Z) × Z,
              (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA) ∂(PS.prod Pz)))| ≤ (n : ℝ) * (Lbar * ε) := by
    calc |∑ i : Fin n, _|
        ≤ ∑ i : Fin n, |((∫ q : (Fin n → Z) × Z,
              (∫ ω, g (alg (Function.update q.1 i q.2) ω) (q.1 i) ∂PA) ∂(PS.prod Pz)) -
            (∫ q : (Fin n → Z) × Z,
              (∫ ω, g (alg q.1 ω) (q.1 i) ∂PA) ∂(PS.prod Pz)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (Lbar * ε) :=
          Finset.sum_le_sum fun i _ ↦
            hardt_coord_diff_le hL hK hLip hStab hPopOnProd hIntEmp hIntNorm i
      _ = (n : ℝ) * (Lbar * ε) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (Lbar * ε)) :=
        mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = Lbar * ε := by rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- **Theorem (`thm:hardt`, `Preliminary.tex:102-106`)**:
for an `ε`-stable stochastic minimization algorithm `alg` taking values in `W` and an
`Lbar`-Lipschitz loss `g(·; z)` on `W`, `|E_S E_A [r(w_S^A) - r_S(w_S^A)]| ≤ Lbar * ε`. -/
theorem thm_hardt [SeminormedAddCommGroup Hw] [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {W : Set Hw} {g : Hw → Z → ℝ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw} {Lbar ε : ℝ}
    (hn : 1 ≤ n) (hL : 0 ≤ Lbar) (hW : ∀ S ω, alg S ω ∈ W)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ z : Z, |g w₁ z - g w₂ z| ≤ Lbar * ‖w₁ - w₂‖)
    (hStab : IsStableMinAlg ε PA alg)
    (hIntPop : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ g (alg q.1.1 q.1.2) q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable (fun p : (Fin n → Z) × ΩA ↦ g (alg p.1 p.2) (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖alg S ω - alg S' ω‖) PA) :
    |genErrPrimalRiskMin g Pz PA alg| ≤ Lbar * ε :=
  hardt_stability_bound hn hL hStab.1 hW hLip hStab.2 hIntPop hIntEmp hIntNorm

end HardtRechtSinger

section Interchangeability

variable {Hw Hθ Z ΩA : Type*}

/-- Pointwise inner-maximization envelope `f_max(w; z) = sup_{θ ∈ Θ} f(w, θ; z)`. -/
def fMax (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) (w : Hw) (z : Z) : ℝ :=
  sSup ((fun θ ↦ f w θ z) '' Θ)

theorem fMax_def (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) (w : Hw) :
    fMax f Θ w = fun z ↦ sSup ((fun θ ↦ f w θ z) '' Θ) := by rfl

@[simp, grind =]
theorem fMax_apply (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) (w : Hw) (z : Z) :
    fMax f Θ w z = sSup ((fun θ ↦ f w θ z) '' Θ) := by rfl

/-- Lipschitz continuity of the pointwise max envelope `fMax` (`Preliminary.tex:140-149`). -/
theorem fMax_lipschitz [SeminormedAddCommGroup Hw] {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ}
    {w₁ w₂ : Hw} {z : Z} {Lbar : ℝ} (hΘ : Θ.Nonempty)
    (hBdd₁ : BddAbove ((fun θ ↦ f w₁ θ z) '' Θ))
    (hBdd₂ : BddAbove ((fun θ ↦ f w₂ θ z) '' Θ))
    (hLip : ∀ θ ∈ Θ, |f w₁ θ z - f w₂ θ z| ≤ Lbar * ‖w₁ - w₂‖) :
    |fMax f Θ w₁ z - fMax f Θ w₂ z| ≤ Lbar * ‖w₁ - w₂‖ := by
  have h12 : fMax f Θ w₁ z - fMax f Θ w₂ z ≤ Lbar * ‖w₁ - w₂‖ := by
    refine sub_le_iff_le_add'.mpr (csSup_le (hΘ.image _) ?_)
    rintro _ ⟨θ, hθ, rfl⟩
    have hpt := (abs_le.mp (hLip θ hθ)).2
    have hsup : f w₂ θ z ≤ fMax f Θ w₂ z := le_csSup hBdd₂ ⟨θ, hθ, rfl⟩
    linarith
  have h21 : fMax f Θ w₂ z - fMax f Θ w₁ z ≤ Lbar * ‖w₁ - w₂‖ := by
    refine sub_le_iff_le_add'.mpr (csSup_le (hΘ.image _) ?_)
    rintro _ ⟨θ, hθ, rfl⟩
    have hpt := (abs_le.mp (hLip θ hθ)).1
    have hsup : f w₁ θ z ≤ fMax f Θ w₁ z := le_csSup hBdd₁ ⟨θ, hθ, rfl⟩
    linarith
  exact abs_le.mpr ⟨by linarith, h12⟩

/-- **Theorem (`thm:exc`, two-sided form, `Preliminary.tex:136-150`)**:
under max–expectation interchange and `Lbar`-Lipschitzness in `w`, `|ζ_{gen}^P(A)| ≤ Lbar * ε`. -/
theorem thm_exc_abs [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ]
    [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {W : Set Hw}
    {Θ : Set Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {Lbar ε : ℝ}
    (hn : 1 ≤ n) (hL : 0 ≤ Lbar) (hΘ : Θ.Nonempty)
    (hBdd : ∀ w ∈ W, ∀ z : Z, BddAbove ((fun θ ↦ f w θ z) '' Θ))
    (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ∀ z : Z, |f w₁ θ z - f w₂ θ z| ≤ Lbar * ‖w₁ - w₂‖)
    (hStab : IsStableAlg ε PA alg)
    (hSwapPop : ∀ w ∈ W, primalPopRisk f Pz Θ w = popRiskMin (fMax f Θ) Pz w)
    (hSwapEmp : ∀ S : Fin n → Z, ∀ w ∈ W, primalEmpRisk f Θ S w = empRiskMin (fMax f Θ) S w)
    (hIntPop : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ fMax f Θ (alg q.1.1 q.1.2).1 q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable
      (fun p : (Fin n → Z) × ΩA ↦ fMax f Θ (alg p.1 p.2).1 (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    |genErrPrimalRisk f Pz Θ PA alg| ≤ Lbar * ε := by
  have heq : genErrPrimalRisk f Pz Θ PA alg =
      genErrPrimalRiskMin (fMax f Θ) Pz PA (fun S ω ↦ (alg S ω).1) := by
    rw [genErrPrimalRisk_def, genErrPrimalRiskMin_def]
    congr 1; ext S; congr 1; ext ω
    rw [hSwapPop _ (hW S ω), hSwapEmp S _ (hW S ω)]
  rw [heq]
  refine thm_hardt hn hL hW (fun w₁ hw₁ w₂ hw₂ z ↦ ?_) hStab.isStableMinAlg_fst
    hIntPop hIntEmp hIntNorm
  exact fMax_lipschitz hΘ (hBdd w₁ hw₁ z) (hBdd w₂ hw₂ z) fun θ hθ ↦ hLip w₁ hw₁ w₂ hw₂ θ hθ z

/-- **Theorem (`thm:exc`, `Preliminary.tex:136-138`)**:
under max–expectation interchange and `Lbar`-Lipschitzness in `w`, `ζ_{gen}^P(A) ≤ Lbar * ε`. -/
theorem thm_exc [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ]
    [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {W : Set Hw}
    {Θ : Set Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {Lbar ε : ℝ}
    (hn : 1 ≤ n) (hL : 0 ≤ Lbar) (hΘ : Θ.Nonempty)
    (hBdd : ∀ w ∈ W, ∀ z : Z, BddAbove ((fun θ ↦ f w θ z) '' Θ))
    (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ∀ z : Z, |f w₁ θ z - f w₂ θ z| ≤ Lbar * ‖w₁ - w₂‖)
    (hStab : IsStableAlg ε PA alg)
    (hSwapPop : ∀ w ∈ W, primalPopRisk f Pz Θ w = popRiskMin (fMax f Θ) Pz w)
    (hSwapEmp : ∀ S : Fin n → Z, ∀ w ∈ W, primalEmpRisk f Θ S w = empRiskMin (fMax f Θ) S w)
    (hIntPop : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ fMax f Θ (alg q.1.1 q.1.2).1 q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable
      (fun p : (Fin n → Z) × ΩA ↦ fMax f Θ (alg p.1 p.2).1 (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    genErrPrimalRisk f Pz Θ PA alg ≤ Lbar * ε :=
  (le_abs_self _).trans (thm_exc_abs hn hL hΘ hBdd hW hLip hStab hSwapPop hSwapEmp
    hIntPop hIntEmp hIntNorm)

/-- **Remark (`remark:interchange`, `Metric.tex:85-94`)**:
when maximization and expectation interchange for both `Pz` and empirical distributions,
`E_S[inf_{w ∈ W} r_S(w)] ≤ inf_{w ∈ W} r(w)` and hence `ζ_{gen}^{PG}(A) ≤ ζ_{gen}^P(A)`. -/
theorem remark_interchange [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {f : Hw → Hθ → Z → ℝ} {W : Set Hw} {Θ : Set Hθ} {n : ℕ}
    {alg : (Fin n → Z) → ΩA → Hw × Hθ}
    (hn : 1 ≤ n) (hWne : W.Nonempty)
    (hSwapPop : ∀ w ∈ W, primalPopRisk f Pz Θ w = popRiskMin (fMax f Θ) Pz w)
    (hSwapEmp : ∀ S : Fin n → Z, ∀ w ∈ W, primalEmpRisk f Θ S w = empRiskMin (fMax f Θ) S w)
    (hInt_fMax : ∀ w ∈ W, Integrable (fun z ↦ fMax f Θ w z) Pz)
    (hBddS : ∀ S : Fin n → Z, BddBelow (primalEmpRisk f Θ S '' W))
    (hIntMin : Integrable (fun S : Fin n → Z ↦ sInf (primalEmpRisk f Θ S '' W))
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hintP : Integrable
      (fun S ↦ ∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hAlgInt : ∀ S, Integrable
      (fun ω ↦ primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA) :
    genErrPrimalGap f Pz W Θ PA alg ≤ genErrPrimalRisk f Pz Θ PA alg := by
  have hImgEmp (S : Fin n → Z) : primalEmpRisk f Θ S '' W = empRiskMin (fMax f Θ) S '' W :=
    Set.image_congr fun w hw ↦ hSwapEmp S w hw
  have hImgPop : primalPopRisk f Pz Θ '' W = popRiskMin (fMax f Θ) Pz '' W :=
    Set.image_congr fun w hw ↦ hSwapPop w hw
  have hBddS' : ∀ S : Fin n → Z, BddBelow (empRiskMin (fMax f Θ) S '' W) := fun S ↦ by
    rw [← hImgEmp S]; exact hBddS S
  have hIntInf' : Integrable (fun S ↦ sInf (empRiskMin (fMax f Θ) S '' W))
      (Measure.pi fun _ : Fin n ↦ Pz) := by
    simpa only [hImgEmp] using hIntMin
  have hjensen : ∫ S, sInf (primalEmpRisk f Θ S '' W) ∂(Measure.pi fun _ : Fin n ↦ Pz) ≤
      sInf (primalPopRisk f Pz Θ '' W) := by
    simp_rw [hImgEmp, hImgPop]
    exact integral_sInf_empRiskMin_le_sInf_popRiskMin hn hWne hInt_fMax hBddS' hIntInf'
  have hDecomp := genErrPrimalGap_eq_add hintP (hIntMin.sub (integrable_const _)) hAlgInt
  have hNonpos :
      ∫ S, (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W))
        ∂(Measure.pi fun _ : Fin n ↦ Pz) ≤ 0 := by
    rw [integral_sub_const_prob hIntMin]; exact sub_nonpos.mpr hjensen
  linarith

end Interchangeability

section AdversarialTraining

variable {Hw Z ΩA : Type*}

/-- Domain-restricted adversarial perturbation functionals: measurable maps `θ : Z → Z`
satisfying `θ z ∈ Metric.closedBall z ε₀` for every sample `z` (`Preliminary.tex:155-172`). -/
def advBallDomain (Z : Type*) [PseudoMetricSpace Z] [MeasurableSpace Z] (ε₀ : ℝ) : Set (Z → Z) :=
  {θ : Z → Z | Measurable θ ∧ ∀ z : Z, θ z ∈ Metric.closedBall z ε₀}

theorem advBallDomain_def (Z : Type*) [PseudoMetricSpace Z] [MeasurableSpace Z] (ε₀ : ℝ) :
    advBallDomain Z ε₀ = {θ : Z → Z | Measurable θ ∧ ∀ z : Z, θ z ∈ Metric.closedBall z ε₀} := by
  rfl

@[simp, grind =]
theorem mem_advBallDomain_iff [PseudoMetricSpace Z] [MeasurableSpace Z] {ε₀ : ℝ} {θ : Z → Z} :
    θ ∈ advBallDomain Z ε₀ ↔ Measurable θ ∧ ∀ z : Z, θ z ∈ Metric.closedBall z ε₀ := by rfl

/-- Adversarial minimax objective `f(w, θ; z) = g(w; θ(z))` (`Preliminary.tex:164`). -/
def advObj (g : Hw → Z → ℝ) (w : Hw) (θ : Z → Z) (z : Z) : ℝ :=
  g w (θ z)

theorem advObj_def (g : Hw → Z → ℝ) (w : Hw) (θ : Z → Z) :
    advObj g w θ = fun z ↦ g w (θ z) := by rfl

@[simp, grind =]
theorem advObj_apply (g : Hw → Z → ℝ) (w : Hw) (θ : Z → Z) (z : Z) :
    advObj g w θ z = g w (θ z) := by rfl

theorem advBallDomain_nonempty [PseudoMetricSpace Z] [MeasurableSpace Z] {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) : (advBallDomain Z ε₀).Nonempty :=
  ⟨id, measurable_id, fun _ ↦ Metric.mem_closedBall_self hε₀⟩

theorem fMax_advObj [PseudoMetricSpace Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {g : Hw → Z → ℝ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (w : Hw) (z : Z) :
    fMax (advObj g) (advBallDomain Z ε₀) w z = sSup ((g w) '' Metric.closedBall z ε₀) := by
  classical
  rw [fMax_apply]
  congr 1
  ext y
  simp only [Set.mem_image, advObj_apply, mem_advBallDomain_iff]
  constructor
  · rintro ⟨θ, ⟨_, hθ⟩, rfl⟩; exact ⟨θ z, hθ z, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Function.update id z u, ⟨?_, fun z' ↦ ?_⟩, by simp⟩
    · have heq : Function.update (id : Z → Z) z u = fun z' ↦ if z' = z then u else z' := by
        ext z'; simp [Function.update]
      rw [heq]
      exact Measurable.ite (measurableSet_singleton z) measurable_const measurable_id
    · by_cases hz : z' = z
      · subst hz; simpa using hu
      · simp [Function.update_of_ne hz, hε₀]

private lemma exists_advBallDomain_finset [PseudoMetricSpace Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (s : Finset Z) (u : Z → Z)
    (hu : ∀ z ∈ s, u z ∈ Metric.closedBall z ε₀) :
    ∃ θ ∈ advBallDomain Z ε₀, ∀ z ∈ s, θ z = u z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, ⟨measurable_id, fun _ ↦ Metric.mem_closedBall_self hε₀⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨θ, hθmem, hθeq⟩ := ih fun z hz ↦ hu z (Finset.mem_insert_of_mem hz)
    refine ⟨Function.update θ a (u a), ⟨?_, fun z ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have heq : Function.update θ a (u a) = fun z ↦ if z = a then u a else θ z := by
        ext z; simp [Function.update]
      rw [heq]
      exact Measurable.ite (measurableSet_singleton a) measurable_const hθmem.1
    · by_cases hza : z = a
      · subst hza; simpa using hu z (Finset.mem_insert_self z s)
      · rw [Function.update_of_ne hza]; exact hθmem.2 z
    · rcases Finset.mem_insert.mp hz with rfl | hzs
      · simp
      · rw [Function.update_of_ne fun h ↦ ha (by subst h; exact hzs), hθeq z hzs]

/-- Empirical max–expectation interchange for adversarial training (`Preliminary.tex:166-170`). -/
theorem adv_emp_interchange [PseudoMetricSpace Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {g : Hw → Z → ℝ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    {n : ℕ} (S : Fin n → Z) (w : Hw)
    (hBdd : ∀ i : Fin n, BddAbove ((g w) '' Metric.closedBall (S i) ε₀)) :
    primalEmpRisk (advObj g) (advBallDomain Z ε₀) S w =
      empRiskMin (fMax (advObj g) (advBallDomain Z ε₀)) S w := by
  rw [primalEmpRisk_def, empRiskMin_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have him : (fun _ : Z → Z ↦ (0 : ℝ)) '' advBallDomain Z ε₀ = {0} :=
      (advBallDomain_nonempty hε₀).image_const 0
    simp [empRisk_def, him]
  have hle_pt : ∀ θ ∈ advBallDomain Z ε₀, empRisk (advObj g) S w θ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, fMax (advObj g) (advBallDomain Z ε₀) w (S i) := by
    intro θ hθ
    rw [empRisk_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [fMax_advObj hε₀ w (S i)]
    exact le_csSup (hBdd i) ⟨θ (S i), hθ.2 (S i), rfl⟩
  have hle : sSup ((fun θ ↦ empRisk (advObj g) S w θ) '' advBallDomain Z ε₀) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, fMax (advObj g) (advBallDomain Z ε₀) w (S i) :=
    csSup_le ((advBallDomain_nonempty hε₀).image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hle_pt θ hθ)
  have hge : (n : ℝ)⁻¹ * ∑ i : Fin n, fMax (advObj g) (advBallDomain Z ε₀) w (S i) ≤
      sSup ((fun θ ↦ empRisk (advObj g) S w θ) '' advBallDomain Z ε₀) := by
    have hbddTop : BddAbove ((fun θ ↦ empRisk (advObj g) S w θ) '' advBallDomain Z ε₀) :=
      ⟨_, by rintro _ ⟨θ, hθ, rfl⟩; exact hle_pt θ hθ⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    classical
    have hpt (z : Z) (hz : z ∈ Finset.image S Finset.univ) :
        ∃ u ∈ Metric.closedBall z ε₀, fMax (advObj g) (advBallDomain Z ε₀) w z - δ < g w u := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hne_ball : ((g w) '' Metric.closedBall (S i) ε₀).Nonempty :=
        ⟨g w (S i), S i, Metric.mem_closedBall_self hε₀, rfl⟩
      have hlt : fMax (advObj g) (advBallDomain Z ε₀) w (S i) - δ <
          sSup ((g w) '' Metric.closedBall (S i) ε₀) := by
        rw [← fMax_advObj hε₀ w (S i)]; linarith
      exact let ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := exists_lt_of_lt_csSup hne_ball hlt; ⟨u, hu, hgu⟩
    choose u hu_mem hu_gt using fun z (hz : z ∈ Finset.image S Finset.univ) ↦ hpt z hz
    let uTotal : Z → Z := fun z ↦ if hz : z ∈ Finset.image S Finset.univ then u z hz else z
    have huTotal_eq (z : Z) (hz : z ∈ Finset.image S Finset.univ) : uTotal z = u z hz := by
      simp only [uTotal]; split_ifs; rfl
    obtain ⟨θ, hθmem, hθeq⟩ := exists_advBallDomain_finset hε₀ (Finset.image S Finset.univ)
      uTotal fun z hz ↦ by rw [huTotal_eq z hz]; exact hu_mem z hz
    have hθ_sup : empRisk (advObj g) S w θ ≤
        sSup ((fun θ' ↦ empRisk (advObj g) S w θ') '' advBallDomain Z ε₀) :=
      le_csSup hbddTop ⟨θ, hθmem, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_gt : (∑ i : Fin n, fMax (advObj g) (advBallDomain Z ε₀) w (S i)) - (n : ℝ) * δ <
        ∑ i : Fin n, advObj g w θ (S i) := by
      have hlt_i (i : Fin n) :
          fMax (advObj g) (advBallDomain Z ε₀) w (S i) - δ < advObj g w θ (S i) := by
        have hmem : S i ∈ Finset.image S Finset.univ :=
          Finset.mem_image_of_mem S (Finset.mem_univ i)
        rw [advObj_apply, hθeq (S i) hmem, huTotal_eq (S i) hmem]
        exact hu_gt (S i) hmem
      simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ hlt_i i
    have havg_lt :
        (n : ℝ)⁻¹ * ∑ i : Fin n, fMax (advObj g) (advBallDomain Z ε₀) w (S i) - δ <
          empRisk (advObj g) S w θ := by
      rw [empRisk_def]
      have hmul := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hn_pos)
      rwa [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
    linarith
  exact le_antisymm hle hge

/-- Population max–expectation interchange for adversarial training
(`Preliminary.tex:166-170`). -/
theorem adv_pop_interchange [PseudoMetricSpace Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {g : Hw → Z → ℝ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (w : Hw)
    (hBdd : ∀ z : Z, BddAbove ((g w) '' Metric.closedBall z ε₀))
    (hInt : ∀ θ ∈ advBallDomain Z ε₀, Integrable (fun z ↦ g w (θ z)) Pz)
    (hIntMax : Integrable (fun z ↦ fMax (advObj g) (advBallDomain Z ε₀) w z) Pz)
    (hSel : ∀ δ > 0, ∃ θ ∈ advBallDomain Z ε₀,
      ∀ᵐ z ∂Pz, fMax (advObj g) (advBallDomain Z ε₀) w z - δ ≤ g w (θ z)) :
    primalPopRisk (advObj g) Pz (advBallDomain Z ε₀) w =
      popRiskMin (fMax (advObj g) (advBallDomain Z ε₀)) Pz w := by
  rw [primalPopRisk_def, popRiskMin_apply]
  have hle_pt : ∀ θ ∈ advBallDomain Z ε₀,
      popRisk (advObj g) Pz w θ ≤ ∫ z, fMax (advObj g) (advBallDomain Z ε₀) w z ∂Pz := by
    intro θ hθ
    rw [popRisk_def]
    refine integral_mono (hInt θ hθ) hIntMax fun z ↦ ?_
    rw [advObj_apply, fMax_advObj hε₀ w z]
    exact le_csSup (hBdd z) ⟨θ z, hθ.2 z, rfl⟩
  have hle : sSup ((fun θ ↦ popRisk (advObj g) Pz w θ) '' advBallDomain Z ε₀) ≤
      ∫ z, fMax (advObj g) (advBallDomain Z ε₀) w z ∂Pz :=
    csSup_le ((advBallDomain_nonempty hε₀).image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hle_pt θ hθ)
  have hge : ∫ z, fMax (advObj g) (advBallDomain Z ε₀) w z ∂Pz ≤
      sSup ((fun θ ↦ popRisk (advObj g) Pz w θ) '' advBallDomain Z ε₀) := by
    have hbddTop : BddAbove ((fun θ ↦ popRisk (advObj g) Pz w θ) '' advBallDomain Z ε₀) :=
      ⟨_, by rintro _ ⟨θ, hθ, rfl⟩; exact hle_pt θ hθ⟩
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨θ, hθ, hθae⟩ := hSel (δ / 2) (half_pos hδ)
    have hmono :
        ∫ z, (fMax (advObj g) (advBallDomain Z ε₀) w z - δ / 2) ∂Pz ≤
          popRisk (advObj g) Pz w θ := by
      rw [popRisk_def]
      exact integral_mono_ae (hIntMax.sub (integrable_const _)) (hInt θ hθ) hθae
    rw [integral_sub_const_prob hIntMax] at hmono
    have hsup := le_csSup hbddTop ⟨θ, hθ, rfl⟩
    linarith
  exact le_antisymm hle hge

theorem adv_pop_interchange_of_selector [PseudoMetricSpace Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {g : Hw → Z → ℝ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (w : Hw)
    (hBdd : ∀ z : Z, BddAbove ((g w) '' Metric.closedBall z ε₀))
    (hInt : ∀ θ ∈ advBallDomain Z ε₀, Integrable (fun z ↦ g w (θ z)) Pz)
    (hIntMax : Integrable (fun z ↦ fMax (advObj g) (advBallDomain Z ε₀) w z) Pz)
    (hExact : ∃ θ ∈ advBallDomain Z ε₀,
      ∀ᵐ z ∂Pz, IsMaxOn (g w) (Metric.closedBall z ε₀) (θ z)) :
    primalPopRisk (advObj g) Pz (advBallDomain Z ε₀) w =
      popRiskMin (fMax (advObj g) (advBallDomain Z ε₀)) Pz w := by
  refine adv_pop_interchange hε₀ w hBdd hInt hIntMax fun δ hδ ↦ ?_
  obtain ⟨θ, hθ, hae⟩ := hExact
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hae] with z hz
  rw [fMax_advObj hε₀ w z]
  have heq : sSup ((g w) '' Metric.closedBall z ε₀) = g w (θ z) :=
    IsGreatest.csSup_eq ⟨⟨θ z, hθ.2 z, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hz hu⟩
  linarith

/-- Combined population and empirical max–expectation interchangeability for adversarial
training (`Example \ref{adv}`, `Preliminary.tex:166-170`). -/
theorem adv_interchange [PseudoMetricSpace Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {g : Hw → Z → ℝ} {W : Set Hw} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hBdd : ∀ w ∈ W, ∀ z : Z, BddAbove ((g w) '' Metric.closedBall z ε₀))
    (hInt : ∀ w ∈ W, ∀ θ ∈ advBallDomain Z ε₀, Integrable (fun z ↦ g w (θ z)) Pz)
    (hIntMax : ∀ w ∈ W, Integrable (fun z ↦ fMax (advObj g) (advBallDomain Z ε₀) w z) Pz)
    (hSel : ∀ w ∈ W, ∀ δ > 0, ∃ θ ∈ advBallDomain Z ε₀,
      ∀ᵐ z ∂Pz, fMax (advObj g) (advBallDomain Z ε₀) w z - δ ≤ g w (θ z)) :
    (∀ w ∈ W, primalPopRisk (advObj g) Pz (advBallDomain Z ε₀) w =
        popRiskMin (fMax (advObj g) (advBallDomain Z ε₀)) Pz w) ∧
      (∀ (n : ℕ) (S : Fin n → Z), ∀ w ∈ W,
        primalEmpRisk (advObj g) (advBallDomain Z ε₀) S w =
          empRiskMin (fMax (advObj g) (advBallDomain Z ε₀)) S w) :=
  ⟨fun w hw ↦ adv_pop_interchange hε₀ w (hBdd w hw) (hInt w hw) (hIntMax w hw) (hSel w hw),
    fun _ S w hw ↦ adv_emp_interchange hε₀ S w fun i ↦ hBdd w hw (S i)⟩

/-- **Adversarial training generalization bound (`Example \ref{adv}`,
`Preliminary.tex:155-172`)**: applying `thm_exc` via `adv_interchange` yields
`|ζ_{gen}^P(A)| ≤ Lbar * ε`. -/
theorem adv_genErrPrimalRisk_le [SeminormedAddCommGroup Hw] [PseudoMetricSpace Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {g : Hw → Z → ℝ} {W : Set Hw} {ε₀ : ℝ} {n : ℕ}
    {alg : (Fin n → Z) → ΩA → Hw × (Z → Z)} {Lbar ε : ℝ}
    (hn : 1 ≤ n) (hL : 0 ≤ Lbar) (hε₀ : 0 ≤ ε₀)
    (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ z : Z, |g w₁ z - g w₂ z| ≤ Lbar * ‖w₁ - w₂‖)
    (hStab : 0 ≤ ε ∧ ∀ S S' : Fin n → Z, Neighboring S S' →
      ∫ ω, ‖(alg S ω).1 - (alg S' ω).1‖ ∂PA ≤ ε)
    (hBdd : ∀ w ∈ W, ∀ z : Z, BddAbove ((g w) '' Metric.closedBall z ε₀))
    (hInt : ∀ w ∈ W, ∀ θ ∈ advBallDomain Z ε₀, Integrable (fun z ↦ g w (θ z)) Pz)
    (hIntMax : ∀ w ∈ W, Integrable (fun z ↦ fMax (advObj g) (advBallDomain Z ε₀) w z) Pz)
    (hSel : ∀ w ∈ W, ∀ δ > 0, ∃ θ ∈ advBallDomain Z ε₀,
      ∀ᵐ z ∂Pz, fMax (advObj g) (advBallDomain Z ε₀) w z - δ ≤ g w (θ z))
    (hIntPop : Integrable
      (fun q : ((Fin n → Z) × ΩA) × Z ↦
        fMax (advObj g) (advBallDomain Z ε₀) (alg q.1.1 q.1.2).1 q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable
      (fun p : (Fin n → Z) × ΩA ↦ fMax (advObj g) (advBallDomain Z ε₀) (alg p.1 p.2).1 (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    |genErrPrimalRisk (advObj g) Pz (advBallDomain Z ε₀) PA alg| ≤ Lbar * ε := by
  obtain ⟨hSwapPop, hSwapEmp⟩ := adv_interchange hε₀ hBdd hInt hIntMax hSel
  have heq : genErrPrimalRisk (advObj g) Pz (advBallDomain Z ε₀) PA alg =
      genErrPrimalRiskMin (fMax (advObj g) (advBallDomain Z ε₀)) Pz PA
        (fun S ω ↦ (alg S ω).1) := by
    rw [genErrPrimalRisk_def, genErrPrimalRiskMin_def]
    congr 1; ext S; congr 1; ext ω
    rw [hSwapPop _ (hW S ω), hSwapEmp n S _ (hW S ω)]
  rw [heq]
  have hBddObj (w : Hw) (hw : w ∈ W) (z : Z) :
      BddAbove ((fun θ ↦ advObj g w θ z) '' advBallDomain Z ε₀) :=
    ⟨sSup ((g w) '' Metric.closedBall z ε₀), by
      rintro _ ⟨θ, hθ, rfl⟩; exact le_csSup (hBdd w hw z) ⟨θ z, hθ.2 z, rfl⟩⟩
  refine thm_hardt hn hL hW (fun w₁ hw₁ w₂ hw₂ z ↦ ?_) hStab hIntPop hIntEmp hIntNorm
  exact fMax_lipschitz (advBallDomain_nonempty hε₀) (hBddObj w₁ hw₁ z) (hBddObj w₂ hw₂ z)
    fun θ _ ↦ hLip w₁ hw₁ w₂ hw₂ (θ z)

/-- Literal `+∞` indicator penalty `ι_B(v)` from `Preliminary.tex:159`
(`0` on `B`, `⊤` off `B`). -/
def advPosInd (B : Set Z) (v : Z) : EReal := by
  classical
  exact if v ∈ B then 0 else ⊤

theorem advPosInd_def (B : Set Z) :
    advPosInd B = fun v ↦ @ite EReal (v ∈ B) (Classical.propDecidable _) 0 ⊤ := by
  ext v; rfl

@[simp]
theorem advPosInd_apply_mem {B : Set Z} {v : Z} (hv : v ∈ B) : advPosInd B v = 0 := by
  classical
  rw [advPosInd_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

@[simp]
theorem advPosInd_apply_not_mem {B : Set Z} {v : Z} (hv : v ∉ B) : advPosInd B v = ⊤ := by
  classical
  rw [advPosInd_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hv

/-- Errata witness for `Preliminary.tex:159`: if `Metric.closedBall z ε₀ ≠ univ`, adding `+∞`
outside `B(z, ε₀)` collapses `sup_θ (g(w; θ_z) + ι_{B(z, ε₀)}(θ_z))` to `+∞`. -/
theorem adv_pos_infty_indicator_trivial [PseudoMetricSpace Z] {g : Hw → Z → ℝ} {ε₀ : ℝ}
    {w : Hw} {z : Z} (hex : ∃ z' : Z, z' ∉ Metric.closedBall z ε₀) :
    ⨆ θ : Z → Z, ((g w (θ z) : ℝ) : EReal) +
      advPosInd (Metric.closedBall z ε₀) (θ z) = ⊤ := by
  obtain ⟨z', hz'⟩ := hex
  refine top_le_iff.mp (le_iSup_of_le (fun _ ↦ z') ?_)
  rw [advPosInd_apply_not_mem hz', EReal.coe_add_top]

theorem adv_pos_infty_indicator_trivial_normed [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Nontrivial Z] (g : Hw → Z → ℝ) (ε₀ : ℝ) (w : Hw) (z : Z) :
    ⨆ θ : Z → Z, ((g w (θ z) : ℝ) : EReal) +
      advPosInd (Metric.closedBall z ε₀) (θ z) = ⊤ := by
  refine adv_pos_infty_indicator_trivial ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : Z)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨z + ((max 0 ε₀ + 1) / ‖v‖) • v, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (div_nonneg (by positivity) hvpos.le), div_mul_cancel₀ _ hvpos.ne']
  linarith [le_max_right (0 : ℝ) ε₀]

end AdversarialTraining

section FarniaOzdaglar

variable {Hw Hθ Z ΩA : Type*}

/-- **Theorem (`thm:farnia_1`, Claim 1, `Appendix.tex:33`)**:
under max–expectation interchangeability and `Lbar`-Lipschitzness in `w`,
`|ζ_{gen}^P(A)| ≤ Lbar * ε`. -/
theorem farnia_interchange_bound [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ]
    [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {W : Set Hw}
    {Θ : Set Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {Lbar ε : ℝ}
    (hn : 1 ≤ n) (hL : 0 ≤ Lbar) (hΘ : Θ.Nonempty)
    (hBdd : ∀ w ∈ W, ∀ z : Z, BddAbove ((fun θ ↦ f w θ z) '' Θ))
    (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ∀ z : Z, |f w₁ θ z - f w₂ θ z| ≤ Lbar * ‖w₁ - w₂‖)
    (hStab : IsStableAlg ε PA alg)
    (hSwapPop : ∀ w ∈ W, primalPopRisk f Pz Θ w = popRiskMin (fMax f Θ) Pz w)
    (hSwapEmp : ∀ S : Fin n → Z, ∀ w ∈ W, primalEmpRisk f Θ S w = empRiskMin (fMax f Θ) S w)
    (hIntPop : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ fMax f Θ (alg q.1.1 q.1.2).1 q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable
      (fun p : (Fin n → Z) × ΩA ↦ fMax f Θ (alg p.1 p.2).1 (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    |genErrPrimalRisk f Pz Θ PA alg| ≤ Lbar * ε :=
  thm_exc_abs hn hL hΘ hBdd hW hLip hStab hSwapPop hSwapEmp hIntPop hIntEmp hIntNorm

/-- Normalized `Lbar = 1` specialization of `farnia_interchange_bound` (`Appendix.tex:33`):
`ζ_{gen}^P(A) ≤ ε`. -/
theorem farnia_interchange_bound_one [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ]
    [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {W : Set Hw}
    {Θ : Set Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {ε : ℝ}
    (hn : 1 ≤ n) (hΘ : Θ.Nonempty)
    (hBdd : ∀ w ∈ W, ∀ z : Z, BddAbove ((fun θ ↦ f w θ z) '' Θ))
    (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ∀ z : Z, |f w₁ θ z - f w₂ θ z| ≤ ‖w₁ - w₂‖)
    (hStab : IsStableAlg ε PA alg)
    (hSwapPop : ∀ w ∈ W, primalPopRisk f Pz Θ w = popRiskMin (fMax f Θ) Pz w)
    (hSwapEmp : ∀ S : Fin n → Z, ∀ w ∈ W, primalEmpRisk f Θ S w = empRiskMin (fMax f Θ) S w)
    (hIntPop : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ fMax f Θ (alg q.1.1 q.1.2).1 q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable
      (fun p : (Fin n → Z) × ΩA ↦ fMax f Θ (alg p.1 p.2).1 (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    genErrPrimalRisk f Pz Θ PA alg ≤ ε := by
  simpa only [one_mul] using
    thm_exc hn zero_le_one hΘ hBdd hW (by simpa using hLip) hStab hSwapPop hSwapEmp
      hIntPop hIntEmp hIntNorm

theorem strongConcaveOn_popRisk [NormedAddCommGroup Hθ] [NormedSpace ℝ Hθ] [MeasurableSpace Z]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {μ : ℝ}
    {w : Hw} (hConc : ∀ z : Z, StrongConcaveOn Θ μ (fun θ ↦ f w θ z))
    (hInt : ∀ θ ∈ Θ, Integrable (fun z ↦ f w θ z) Pz) :
    StrongConcaveOn Θ μ (popRisk f Pz w) := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure Pz
  refine ⟨(hConc z₀).1, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, popRisk_def]
  have hmono :
      ∫ z, (a * f w θ₁ z + b * f w θ₂ z + a * b * (μ / 2 * ‖θ₁ - θ₂‖ ^ 2)) ∂Pz ≤
        ∫ z, f w (a • θ₁ + b • θ₂) z ∂Pz := by
    refine integral_mono (((hInt θ₁ hθ₁).const_mul a).add ((hInt θ₂ hθ₂).const_mul b) |>.add
      (integrable_const _)) (hInt _ ((hConc z₀).1 hθ₁ hθ₂ ha hb hab)) fun z ↦ ?_
    simpa only [smul_eq_mul] using (hConc z).2 hθ₁ hθ₂ ha hb hab
  have hadd₁ :
      ∫ z, (a * f w θ₁ z + b * f w θ₂ z + a * b * (μ / 2 * ‖θ₁ - θ₂‖ ^ 2)) ∂Pz =
        (∫ z, (a * f w θ₁ z + b * f w θ₂ z) ∂Pz) +
          ∫ _ : Z, a * b * (μ / 2 * ‖θ₁ - θ₂‖ ^ 2) ∂Pz :=
    integral_add (((hInt θ₁ hθ₁).const_mul a).add ((hInt θ₂ hθ₂).const_mul b))
      (integrable_const _)
  have hadd₂ :
      ∫ z, (a * f w θ₁ z + b * f w θ₂ z) ∂Pz =
        (∫ z, a * f w θ₁ z ∂Pz) + ∫ z, b * f w θ₂ z ∂Pz :=
    integral_add ((hInt θ₁ hθ₁).const_mul a) ((hInt θ₂ hθ₂).const_mul b)
  rw [hadd₁, hadd₂, integral_const_mul, integral_const_mul, integral_const] at hmono
  simpa only [smul_eq_mul, probReal_univ, one_mul] using hmono

theorem strongConcaveOn_empRisk [NormedAddCommGroup Hθ] [NormedSpace ℝ Hθ] {f : Hw → Hθ → Z → ℝ}
    {Θ : Set Hθ} {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (S : Fin n → Z) (w : Hw)
    (hConc : ∀ i : Fin n, StrongConcaveOn Θ μ (fun θ ↦ f w θ (S i))) :
    StrongConcaveOn Θ μ (empRisk f S w) := by
  refine ⟨(hConc ⟨0, Nat.pos_of_ne_zero (by omega)⟩).1, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, empRisk_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum :
      ∑ i : Fin n, (a * f w θ₁ (S i) + b * f w θ₂ (S i) + a * b * (μ / 2 * ‖θ₁ - θ₂‖ ^ 2)) ≤
        ∑ i : Fin n, f w (a • θ₁ + b • θ₂) (S i) :=
    Finset.sum_le_sum fun i _ ↦ by simpa only [smul_eq_mul] using (hConc i).2 hθ₁ hθ₂ ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add] at hmul
  have hc : (n : ℝ)⁻¹ * (a * b * (μ / 2 * ((n : ℝ) * ‖θ₁ - θ₂‖ ^ 2))) =
      a * b * (μ / 2 * ‖θ₁ - θ₂‖ ^ 2) := by
    field_simp [hn_pos.ne']
  linarith

theorem continuousOn_popRisk_of_lipschitz [SeminormedAddCommGroup Hθ] [MeasurableSpace Z]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {L : ℝ}
    {w : Hw} (hL : 0 ≤ L) (hInt : ∀ θ ∈ Θ, Integrable (fun z ↦ f w θ z) Pz)
    (hLip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w θ₁ z - f w θ₂ z| ≤ L * ‖θ₁ - θ₂‖) :
    ContinuousOn (popRisk f Pz w) Θ := by
  refine LipschitzOnWith.continuousOn (K := ⟨L, hL⟩) (lipschitzOnWith_iff_dist_le_mul.mpr ?_)
  intro θ₁ hθ₁ θ₂ hθ₂
  rw [Real.dist_eq, dist_eq_norm, popRisk_def, popRisk_def,
    ← integral_sub (hInt θ₁ hθ₁) (hInt θ₂ hθ₂)]
  calc |∫ z, (f w θ₁ z - f w θ₂ z) ∂Pz|
      ≤ ∫ z, |f w θ₁ z - f w θ₂ z| ∂Pz := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z ↦ f w θ₁ z - f w θ₂ z)
    _ ≤ ∫ _ : Z, L * ‖θ₁ - θ₂‖ ∂Pz :=
        integral_mono ((hInt θ₁ hθ₁).sub (hInt θ₂ hθ₂)).abs (integrable_const _)
          fun z ↦ hLip θ₁ hθ₁ θ₂ hθ₂ z
    _ = (⟨L, hL⟩ : NNReal) * ‖θ₁ - θ₂‖ := by simp [integral_const, probReal_univ]

theorem continuousOn_empRisk_of_lipschitz [SeminormedAddCommGroup Hθ] {f : Hw → Hθ → Z → ℝ}
    {Θ : Set Hθ} {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (S : Fin n → Z) (w : Hw) (hL : 0 ≤ L)
    (hLip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w θ₁ z - f w θ₂ z| ≤ L * ‖θ₁ - θ₂‖) :
    ContinuousOn (empRisk f S w) Θ := by
  refine LipschitzOnWith.continuousOn (K := ⟨L, hL⟩) (lipschitzOnWith_iff_dist_le_mul.mpr ?_)
  intro θ₁ hθ₁ θ₂ hθ₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [Real.dist_eq, dist_eq_norm, empRisk_def, empRisk_def, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, (f w θ₁ (S i) - f w θ₂ (S i))|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f w θ₁ (S i) - f w θ₂ (S i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (L * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hLip θ₁ hθ₁ θ₂ hθ₂ (S i))
          (inv_nonneg.mpr hn_pos.le)
    _ = (⟨L, hL⟩ : NNReal) * ‖θ₁ - θ₂‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne']

theorem existsUnique_popMaxSet [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ]
    [MeasurableSpace Z] {Pz : Measure Z} {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {μ : ℝ} {w : Hw}
    (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hμ : 0 < μ)
    (hConc : StrongConcaveOn Θ μ (popRisk f Pz w)) (hCont : ContinuousOn (popRisk f Pz w) Θ) :
    ∃! θ : Hθ, θ ∈ popMaxSet f Pz Θ w := by
  simpa only [mem_popMaxSet_iff] using
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn hΘne hΘcl hCont hConc hμ

/-- Canonical population maximizer `θ^*(w) ∈ argmax_{θ ∈ Θ} r(w, θ)` (defaulting to `0` when
`popMaxSet` is empty). -/
def popMaxArg [Zero Hθ] [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z)
    (Θ : Set Hθ) (w : Hw) : Hθ := by
  classical
  exact if h : (popMaxSet f Pz Θ w).Nonempty then h.some else 0

theorem popMaxArg_mem [Zero Hθ] [MeasurableSpace Z] {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z}
    {Θ : Set Hθ} {w : Hw} (hne : (popMaxSet f Pz Θ w).Nonempty) :
    popMaxArg f Pz Θ w ∈ Θ := by
  classical
  have h : popMaxArg f Pz Θ w = hne.some := by
    change (if h : (popMaxSet f Pz Θ w).Nonempty then h.some else 0) = hne.some
    split_ifs; rfl
  rw [h]
  exact ((mem_popMaxSet_iff).mp hne.some_mem).1

theorem popMaxArg_isMaxOn [Zero Hθ] [MeasurableSpace Z] {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z}
    {Θ : Set Hθ} {w : Hw} (hne : (popMaxSet f Pz Θ w).Nonempty) :
    IsMaxOn (popRisk f Pz w) Θ (popMaxArg f Pz Θ w) := by
  classical
  have h : popMaxArg f Pz Θ w = hne.some := by
    change (if h : (popMaxSet f Pz Θ w).Nonempty then h.some else 0) = hne.some
    split_ifs; rfl
  rw [h]
  exact ((mem_popMaxSet_iff).mp hne.some_mem).2

theorem popMaxArg_mem_popMaxSet [Zero Hθ] [MeasurableSpace Z] {f : Hw → Hθ → Z → ℝ}
    {Pz : Measure Z} {Θ : Set Hθ} {w : Hw} (hne : (popMaxSet f Pz Θ w).Nonempty) :
    popMaxArg f Pz Θ w ∈ popMaxSet f Pz Θ w :=
  (mem_popMaxSet_iff).mpr ⟨popMaxArg_mem hne, popMaxArg_isMaxOn hne⟩

theorem primalPopRisk_eq_popRisk_popMaxArg [Zero Hθ] [MeasurableSpace Z] {f : Hw → Hθ → Z → ℝ}
    {Pz : Measure Z} {Θ : Set Hθ} {w : Hw} (hne : (popMaxSet f Pz Θ w).Nonempty) :
    primalPopRisk f Pz Θ w = popRisk f Pz w (popMaxArg f Pz Θ w) :=
  primalPopRisk_eq_of_mem_popMaxSet (popMaxArg_mem_popMaxSet hne)

/-- **Lipschitz continuity of the population best-response `θ^*(w)`**:
`‖θ^*(w₁) - θ^*(w₂)‖ ≤ (ℓ / μ) * ‖w₁ - w₂‖`. -/
theorem popMaxArg_lipschitz [SeminormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ] [MeasurableSpace Z]
    {Pz : Measure Z} {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Hθ} {W : Set Hw} {Θ : Set Hθ}
    {μ ℓ : ℝ} (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ) (hμ : 0 < μ)
    (hConc : ∀ w ∈ W, StrongConcaveOn Θ μ (popRisk f Pz w))
    (hCont : ∀ w ∈ W, ContinuousOn (popRisk f Pz w) Θ)
    (hGrad : ∀ w ∈ W, ∀ θ ∈ Θ, HasGradientAt (popRisk f Pz w) (gθ w θ) θ)
    (hLipGrad : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθ w₁ θ - gθ w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    {w₁ w₂ : Hw} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    ‖popMaxArg f Pz Θ w₁ - popMaxArg f Pz Θ w₂‖ ≤ (ℓ / μ) * ‖w₁ - w₂‖ := by
  have hex₁ := existsUnique_popMaxSet hΘne hΘcl hμ (hConc w₁ hw₁) (hCont w₁ hw₁)
  have hex₂ := existsUnique_popMaxSet hΘne hΘcl hμ (hConc w₂ hw₂) (hCont w₂ hw₂)
  have hne₁ : (popMaxSet f Pz Θ w₁).Nonempty := ⟨hex₁.choose, hex₁.choose_spec.1⟩
  have hne₂ : (popMaxSet f Pz Θ w₂).Nonempty := ⟨hex₂.choose, hex₂.choose_spec.1⟩
  have hu₁ := popMaxArg_mem hne₁
  have hu₂ := popMaxArg_mem hne₂
  have hstab := Optimization.norm_sub_le_of_isMaxOn_strongConcaveOn hμ (hConc w₁ hw₁)
    hu₁ hu₂ (popMaxArg_isMaxOn hne₁) (popMaxArg_isMaxOn hne₂)
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hGrad w₁ hw₁ _ hu₁))
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hGrad w₁ hw₁ _ hu₂))
    (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hGrad w₂ hw₂ _ hu₂))
  calc ‖popMaxArg f Pz Θ w₁ - popMaxArg f Pz Θ w₂‖
      ≤ ‖gθ w₁ (popMaxArg f Pz Θ w₂) - gθ w₂ (popMaxArg f Pz Θ w₂)‖ / μ := hstab
    _ ≤ (ℓ * ‖w₁ - w₂‖) / μ := div_le_div_of_nonneg_right (hLipGrad w₁ hw₁ w₂ hw₂ _ hu₂) hμ.le
    _ = (ℓ / μ) * ‖w₁ - w₂‖ := by ring

/-- **Theorem (`thm:farnia_1`, Claim 2, `Appendix.tex:34` & `136-147`)**:
for a `μ`-strongly concave inner maximization problem (`0 < μ`) over nonempty closed convex `Θ`
in a Hilbert space `Hθ`, with `ℓ`-Lipschitz `∇_θ r(w, ·)` in `w` (`κ = ℓ / μ`) and `L`-Lipschitz
`f(·, ·; z)` on `W ×ˢ Θ` wrt `WithLp 2 (Hw × Hθ)`, any `ε`-stable algorithm satisfies
`ζ_{gen}^P(A) ≤ L * Real.sqrt (κ ^ 2 + 1) * ε`. -/
theorem farnia_stronglyConcave_bound [SeminormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ] [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Hθ} {W : Set Hw} {Θ : Set Hθ} {n : ℕ}
    {alg : (Fin n → Z) → ΩA → Hw × Hθ} {μ ℓ L ε : ℝ}
    (hn : 1 ≤ n) (hΘne : Θ.Nonempty) (hΘcl : IsClosed Θ)
    (hμ : 0 < μ) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L)
    (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hConc : ∀ w ∈ W, ∀ z : Z, StrongConcaveOn Θ μ (fun θ ↦ f w θ z))
    (hInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (fun z ↦ f w θ z) Pz)
    (hGrad : ∀ w ∈ W, ∀ θ ∈ Θ, HasGradientAt (popRisk f Pz w) (gθ w θ) θ)
    (hLipGrad : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθ w₁ θ - gθ w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖)
    (hStab : IsStableAlg ε PA alg)
    (hIntPop : Integrable
      (fun q : ((Fin n → Z) × ΩA) × Z ↦
        f (alg q.1.1 q.1.2).1 (popMaxArg f Pz Θ (alg q.1.1 q.1.2).1) q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz))
    (hIntEmp : ∀ i : Fin n, Integrable
      (fun p : (Fin n → Z) × ΩA ↦ f (alg p.1 p.2).1 (popMaxArg f Pz Θ (alg p.1 p.2).1) (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntEmpRisk : Integrable
      (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ p.1 (alg p.1 p.2).1)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    genErrPrimalRisk f Pz Θ PA alg ≤ L * Real.sqrt ((ℓ / μ) ^ 2 + 1) * ε := by
  have hLipθ (w : Hw) (hw : w ∈ W) :
      ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w θ₁ z - f w θ₂ z| ≤ L * ‖θ₁ - θ₂‖ := fun θ₁ h₁ θ₂ h₂ z ↦ by
    have hnorm : ‖WithLp.toLp 2 (w, θ₁) - WithLp.toLp 2 (w, θ₂)‖ = ‖θ₁ - θ₂‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp)
    simpa only [hnorm] using hLip w hw w hw θ₁ h₁ θ₂ h₂ z
  have hConcPop (w : Hw) (hw : w ∈ W) := strongConcaveOn_popRisk (hConc w hw) (hInt w hw)
  have hContPop (w : Hw) (hw : w ∈ W) :=
    continuousOn_popRisk_of_lipschitz hL (hInt w hw) (hLipθ w hw)
  have hnePop (w : Hw) (hw : w ∈ W) : (popMaxSet f Pz Θ w).Nonempty := by
    obtain ⟨θ, hθ, _⟩ := existsUnique_popMaxSet hΘne hΘcl hμ (hConcPop w hw) (hContPop w hw)
    exact ⟨θ, hθ⟩
  have hθLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      ‖popMaxArg f Pz Θ w₁ - popMaxArg f Pz Θ w₂‖ ≤ (ℓ / μ) * ‖w₁ - w₂‖ :=
    fun w₁ hw₁ w₂ hw₂ ↦ popMaxArg_lipschitz hΘne hΘcl hμ hConcPop hContPop hGrad hLipGrad hw₁ hw₂
  let gTilde : Hw → Z → ℝ := fun w z ↦ f w (popMaxArg f Pz Θ w) z
  have hgTilde_lip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ z : Z,
      |gTilde w₁ z - gTilde w₂ z| ≤ (L * Real.sqrt ((ℓ / μ) ^ 2 + 1)) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂ z
    have hpt := hLip w₁ hw₁ w₂ hw₂ _ (popMaxArg_mem (hnePop w₁ hw₁))
      _ (popMaxArg_mem (hnePop w₂ hw₂)) z
    have hsq :
        ‖WithLp.toLp 2 (w₁, popMaxArg f Pz Θ w₁) - WithLp.toLp 2 (w₂, popMaxArg f Pz Θ w₂)‖ ^ 2 ≤
          ((ℓ / μ) ^ 2 + 1) * ‖w₁ - w₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.sub_fst, WithLp.sub_snd]
      have harg := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (div_nonneg hℓ hμ.le) (norm_nonneg _))).mpr (hθLip w₁ hw₁ w₂ hw₂)
      change ‖w₁ - w₂‖ ^ 2 + ‖popMaxArg f Pz Θ w₁ - popMaxArg f Pz Θ w₂‖ ^ 2 ≤ _
      nlinarith [sq_nonneg ‖w₁ - w₂‖]
    have hprod_le :
        ‖WithLp.toLp 2 (w₁, popMaxArg f Pz Θ w₁) - WithLp.toLp 2 (w₂, popMaxArg f Pz Θ w₂)‖ ≤
          Real.sqrt ((ℓ / μ) ^ 2 + 1) * ‖w₁ - w₂‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (w₁ - w₂)),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hsq
    calc |gTilde w₁ z - gTilde w₂ z|
        ≤ L * ‖WithLp.toLp 2 (w₁, popMaxArg f Pz Θ w₁) -
            WithLp.toLp 2 (w₂, popMaxArg f Pz Θ w₂)‖ := hpt
      _ ≤ L * (Real.sqrt ((ℓ / μ) ^ 2 + 1) * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hprod_le hL
      _ = (L * Real.sqrt ((ℓ / μ) ^ 2 + 1)) * ‖w₁ - w₂‖ := by ring
  have hMinBound := thm_hardt hn (mul_nonneg hL (Real.sqrt_nonneg _)) hW hgTilde_lip
    hStab.isStableMinAlg_fst hIntPop hIntEmp hIntNorm
  let PS : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ Pz
  have hPopProdMin : Integrable
      (fun p : (Fin n → Z) × ΩA ↦ popRiskMin gTilde Pz (alg p.1 p.2).1) (PS.prod PA) := by
    simpa only [popRiskMin_def, gTilde] using hIntPop.integral_prod_left
  have hEmpProdMin : Integrable
      (fun p : (Fin n → Z) × ΩA ↦ empRiskMin gTilde p.1 (alg p.1 p.2).1) (PS.prod PA) := by
    simpa only [empRiskMin_def] using
      (integrable_finsetSum Finset.univ fun i _ ↦ hIntEmp i).const_mul (n : ℝ)⁻¹
  have hPopProd : Integrable
      (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk f Pz Θ (alg p.1 p.2).1) (PS.prod PA) := by
    refine hPopProdMin.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [popRiskMin_apply, primalPopRisk_eq_popRisk_popMaxArg (hnePop _ (hW p.1 p.2)), popRisk_def]
  have hGenLe : genErrPrimalRisk f Pz Θ PA alg ≤
      genErrPrimalRiskMin gTilde Pz PA (fun S ω ↦ (alg S ω).1) := by
    rw [genErrPrimalRisk_def, genErrPrimalRiskMin_def]
    change (∫ S, ∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA
        ∂PS) ≤
      ∫ S, ∫ ω, (popRiskMin gTilde Pz (alg S ω).1 - empRiskMin gTilde S (alg S ω).1) ∂PA ∂PS
    rw [← integral_prod (fun p : (Fin n → Z) × ΩA ↦
        primalPopRisk f Pz Θ (alg p.1 p.2).1 - primalEmpRisk f Θ p.1 (alg p.1 p.2).1)
        (hPopProd.sub hIntEmpRisk),
      ← integral_prod (fun p : (Fin n → Z) × ΩA ↦
        popRiskMin gTilde Pz (alg p.1 p.2).1 - empRiskMin gTilde p.1 (alg p.1 p.2).1)
        (hPopProdMin.sub hEmpProdMin)]
    refine integral_mono (hPopProd.sub hIntEmpRisk) (hPopProdMin.sub hEmpProdMin) fun p ↦ ?_
    have hp1 : primalPopRisk f Pz Θ (alg p.1 p.2).1 = popRiskMin gTilde Pz (alg p.1 p.2).1 := by
      rw [primalPopRisk_eq_popRisk_popMaxArg (hnePop _ (hW p.1 p.2)),
        popRiskMin_apply, popRisk_def]
    have hEmpBdd : BddAbove ((fun θ ↦ empRisk f p.1 (alg p.1 p.2).1 θ) '' Θ) :=
      Optimization.bddAbove_image_of_strongConcaveOn
        (continuousOn_empRisk_of_lipschitz hn p.1 _ hL (hLipθ _ (hW p.1 p.2)))
        (strongConcaveOn_empRisk hn p.1 _ fun i ↦ hConc _ (hW p.1 p.2) (p.1 i)) hμ
    have hp2 : empRiskMin gTilde p.1 (alg p.1 p.2).1 ≤ primalEmpRisk f Θ p.1 (alg p.1 p.2).1 := by
      rw [primalEmpRisk_def, empRiskMin_apply, ← empRisk_def]
      exact le_csSup hEmpBdd ⟨popMaxArg f Pz Θ (alg p.1 p.2).1,
        popMaxArg_mem (hnePop _ (hW p.1 p.2)), rfl⟩
    linarith
  exact hGenLe.trans ((le_abs_self _).trans hMinBound)

/-- Sharpness witness showing that the two-sided absolute value bound
`|ζ_{gen}^P(A)| ≤ L * √(κ² + 1) * ε` fails in general even when all hypotheses of
`farnia_stronglyConcave_bound` hold with `ε = 0` (`W = {0}`, `Θ = [-1, 1]`,
`f(w, θ; z) = (if z then 1 else -1) * θ - θ² / 2`, `n = 1`): here `ζ_{gen}^P(A) = -1 / 2`. -/
theorem not_abs_genErrPrimalRisk_le_farnia_bound :
    ∃ (Pz : Measure Bool) (_ : IsProbabilityMeasure Pz) (PA : Measure Unit)
      (_ : IsProbabilityMeasure PA) (f : ℝ → ℝ → Bool → ℝ) (gθ : ℝ → ℝ → ℝ)
      (W Θ : Set ℝ) (alg : (Fin 1 → Bool) → Unit → ℝ × ℝ) (μ ℓ L ε : ℝ),
      0 < μ ∧ 0 ≤ ℓ ∧ 0 ≤ L ∧ Θ.Nonempty ∧ IsClosed Θ ∧
      (∀ S ω, (alg S ω).1 ∈ W) ∧
      (∀ w ∈ W, ∀ z : Bool, StrongConcaveOn Θ μ (fun θ ↦ f w θ z)) ∧
      (∀ w ∈ W, ∀ θ ∈ Θ, Integrable (fun z ↦ f w θ z) Pz) ∧
      (∀ w ∈ W, ∀ θ ∈ Θ, HasGradientAt (popRisk f Pz w) (gθ w θ) θ) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθ w₁ θ - gθ w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Bool,
        |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖) ∧
      IsStableAlg ε PA alg ∧
      genErrPrimalRisk f Pz Θ PA alg = -(1 / 2 : ℝ) ∧
      L * Real.sqrt ((ℓ / μ) ^ 2 + 1) * ε < |genErrPrimalRisk f Pz Θ PA alg| := by
  let Pz : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hPz : IsProbabilityMeasure Pz := ⟨by
    simp only [Pz, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let PA : Measure Unit := Measure.dirac ()
  let f : ℝ → ℝ → Bool → ℝ := fun _ θ z ↦ (if z then (1 : ℝ) else -1) * θ - (1 / 2 : ℝ) * θ ^ 2
  let gθ : ℝ → ℝ → ℝ := fun _ θ ↦ -θ
  let W : Set ℝ := {0}
  let Θ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let alg : (Fin 1 → Bool) → Unit → ℝ × ℝ := fun _ _ ↦ (0, 0)
  have hpop (w θ : ℝ) : popRisk f Pz w θ = -(1 / 2 : ℝ) * θ ^ 2 := by
    have hfin (b : Bool) : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac b) := ⟨by simp⟩
    rw [popRisk_def]
    dsimp only [Pz]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, f,
      ↓reduceIte, Bool.false_eq_true]
    ring
  have hgen : genErrPrimalRisk f Pz Θ PA alg = -(1 / 2 : ℝ) := by
    have hprimalPop : primalPopRisk f Pz Θ 0 = 0 := by
      rw [primalPopRisk_def]
      refine IsGreatest.csSup_eq ⟨⟨0, by norm_num [Θ], by simp [hpop]⟩, ?_⟩
      rintro _ ⟨θ, _, rfl⟩
      dsimp only
      rw [hpop]
      nlinarith [sq_nonneg θ]
    have hprimalEmp (S : Fin 1 → Bool) : primalEmpRisk f Θ S 0 = 1 / 2 := by
      rw [primalEmpRisk_def]
      have hemp (θ : ℝ) : empRisk f S 0 θ = f 0 θ (S 0) := by simp [empRisk_def]
      let θ₀ : ℝ := if S 0 then 1 else -1
      refine IsGreatest.csSup_eq ⟨⟨θ₀, by dsimp only [θ₀]; cases S 0 <;> norm_num [Θ], ?_⟩, ?_⟩
      · dsimp only; rw [hemp]; cases hS0 : S 0 <;> simp [θ₀, hS0, f] <;> ring
      · rintro _ ⟨θ, _, rfl⟩
        cases hS0 : S 0 <;> simp only [hemp, hS0, Bool.false_eq_true, ↓reduceIte, f] <;>
          nlinarith [sq_nonneg (θ - 1), sq_nonneg (θ + 1)]
    rw [genErrPrimalRisk_def]
    simp only [alg, hprimalPop, hprimalEmp, zero_sub, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  refine ⟨Pz, hPz, PA, inferInstance, f, gθ, W, Θ, alg, 1, 0, 2, 0,
    zero_lt_one, le_rfl, by norm_num, ⟨0, by norm_num [Θ]⟩, isClosed_Icc,
    fun _ _ ↦ Set.mem_singleton 0, ?_, ?_, ?_, ?_, ?_, ?_, hgen, ?_⟩
  · intro w _ z
    rw [strongConcaveOn_iff_convex]
    have heq : (fun θ : ℝ ↦ f w θ z + (1 : ℝ) / 2 * ‖θ‖ ^ 2) =
        fun θ : ℝ ↦ (if z then (1 : ℝ) else -1) * θ := by
      ext θ; simp only [f, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact (LinearMap.mul ℝ ℝ (if z then (1 : ℝ) else -1)).concaveOn (convex_Icc (-1) 1)
  · intro _ _ _ _; exact Integrable.of_finite
  · intro w _ θ _
    have hfn : popRisk f Pz w = fun t : ℝ ↦ -(1 / 2 : ℝ) * (t * t) := by
      ext t; rw [hpop]; ring
    rw [hfn]
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * θ + θ * 1) θ :=
      (hasDerivAt_id θ).mul (hasDerivAt_id θ)
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (t * t)) (-θ) θ := by
      convert hmul.const_mul (-(1 / 2 : ℝ)) using 1; ring
    exact hd.hasGradientAt
  · intro _ _ _ _ _ _; simp [gθ]
  · intro w₁ _ w₂ _ θ₁ hθ₁ θ₂ hθ₂ z
    have hdiff : f w₁ θ₁ z - f w₂ θ₂ z =
        ((if z then (1 : ℝ) else -1) - (θ₁ + θ₂) / 2) * (θ₁ - θ₂) := by simp only [f]; ring
    have hbd1 : |(if z then (1 : ℝ) else -1)| ≤ (1 : ℝ) := by cases z <;> norm_num
    have hbd2 : |θ₁ + θ₂| ≤ 2 := by
      have h1 : |θ₁| ≤ 1 := abs_le.mpr hθ₁
      have h2 : |θ₂| ≤ 1 := abs_le.mpr hθ₂
      linarith [abs_add_le θ₁ θ₂]
    have hcoef : |(if z then (1 : ℝ) else -1) - (θ₁ + θ₂) / 2| ≤ 2 := by
      have h := abs_sub_le (if z then (1 : ℝ) else -1) 0 ((θ₁ + θ₂) / 2)
      rw [sub_zero, zero_sub, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num] at h
      linarith
    have hθ_norm : |θ₁ - θ₂| ≤ ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖ := by
      rw [← Real.norm_eq_abs]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [sq_nonneg]
    rw [hdiff, abs_mul]
    calc |(if z then (1 : ℝ) else -1) - (θ₁ + θ₂) / 2| * |θ₁ - θ₂|
        ≤ 2 * |θ₁ - θ₂| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ ≤ 2 * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖ :=
          mul_le_mul_of_nonneg_left hθ_norm (by norm_num)
  · simp [isStableAlg_iff, alg]
  · rw [hgen]; norm_num

end FarniaOzdaglar

end Papers.arxiv_2206_04502
