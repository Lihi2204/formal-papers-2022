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

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Generalization of Stochastic Minimax Learners

Formalizes the core definitions from Sections 2, 3, and Appendix D of Ozdaglar, Pattathil, Zhang,
and Zhang, *What is a Good Metric to Study Generalization of Minimax Learners?*
(`arXiv:2206.04502v1`).

## Main declarations

* `empRisk`, `popRisk`: empirical and population minimax objective `r_S(w, θ)` and `r(w, θ)`.
* `primalPopRisk`, `primalEmpRisk`, `genErrPrimalRisk`: primal risks `r(w)`, `r_S(w)` and the
  primal-risk generalization error `ζ_{gen}^P(A)`.
* `popPrimalGap`, `empPrimalGap`, `genErrPrimalGap`: primal gaps `Δ(w)`, `Δ_S(w)` and the
  primal-gap generalization error `ζ_{gen}^{PG}(A)`.
* `dualPopMin`, `dualEmpMin`, `popPrimalDualRisk`, `empPrimalDualRisk`, `genErrPrimalDual`:
  primal-dual risks `Δ^{PD}(w, θ)`, `Δ_S^{PD}(w, θ)` and `ζ_{gen}^{PD}(A)`.
* `Neighboring`, `IsStableAlg`: neighboring datasets and `ε`-stability of a randomized learner.
* `popMaxSet`, `empMaxSet`, `popThetaCapacity`, `empThetaCapacity`, `popWMinSet`, `empWMinSet`,
  `popWCapacity`, `empWCapacity`: solution sets `Θ(w)`, `Θ_S(w)`, `W^*(θ)`, `W_S(θ)` and
  model-complexity capacity constants `C_p`, `C_e`, `C_p^w`, `C_e^w`.
* `negSwapObj`: negated swapped objective `f^-(θ, w; z) = -f(w, θ; z)`.
* `genErrPrimalGap_eq_add`, `genErrPrimalDual_eq_add`: exact expectation decompositions.

## Source correspondence

* `Preliminary.tex:23-58` (`\label{def:exp_risk}`): `empRisk`, `popRisk`, `primalPopRisk`,
  `primalEmpRisk`, `genErrPrimalRisk`.
* `Preliminary.tex:96-99`: `Neighboring`, `IsStableAlg`.
* `Metric.tex:73-82` (`\label{def:exp_pg}`): `popPrimalGap`, `empPrimalGap`, `genErrPrimalGap`.
* `Metric.tex:110-123` (`\label{def:capacity}`): `popMaxSet`, `empMaxSet`, `popThetaCapacity`,
  `empThetaCapacity`.
* `Metric.tex:163-166`: `genErrPrimalGap_eq_add`.
* `Appendix.tex:569-613` (`\label{def:Wcapacity}`): `dualPopMin`, `dualEmpMin`,
  `popPrimalDualRisk`, `empPrimalDualRisk`, `genErrPrimalDual`, `popWMinSet`, `empWMinSet`,
  `popWCapacity`, `empWCapacity`, `negSwapObj`.
* `Appendix.tex:622-625`: `genErrPrimalDual_eq_add`.

## Formalization notes

The `min` vs `argmin` notation in `def:Wcapacity` is represented directly via `IsMinOn`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Pointwise

namespace Papers.arxiv_2206_04502

section RiskDefinitions

variable {Hw Hθ Z : Type*}

/-- Empirical minimax objective `r_S(w, θ) = (1 / n) ∑ i, f(w, θ; z_i)`. -/
def empRisk (f : Hw → Hθ → Z → ℝ) {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f w θ (S i)

theorem empRisk_def (f : Hw → Hθ → Z → ℝ) {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) :
    empRisk f S w θ = (n : ℝ)⁻¹ * ∑ i : Fin n, f w θ (S i) := rfl

/-- Population minimax objective `r(w, θ) = ∫ z, f(w, θ; z) ∂Pz`. -/
def popRisk [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (w : Hw) (θ : Hθ) : ℝ :=
  ∫ z, f w θ z ∂Pz

theorem popRisk_def [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (w : Hw)
    (θ : Hθ) : popRisk f Pz w θ = ∫ z, f w θ z ∂Pz := rfl

/-- Primal population risk `r(w) = sup_{θ ∈ Θ} r(w, θ)`. -/
def primalPopRisk [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (Θ : Set Hθ)
    (w : Hw) : ℝ :=
  sSup ((fun θ ↦ popRisk f Pz w θ) '' Θ)

theorem primalPopRisk_def [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z)
    (Θ : Set Hθ) (w : Hw) :
    primalPopRisk f Pz Θ w = sSup ((fun θ ↦ popRisk f Pz w θ) '' Θ) := rfl

/-- Primal empirical risk `r_S(w) = sup_{θ ∈ Θ} r_S(w, θ)`. -/
def primalEmpRisk (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) {n : ℕ} (S : Fin n → Z) (w : Hw) : ℝ :=
  sSup ((fun θ ↦ empRisk f S w θ) '' Θ)

theorem primalEmpRisk_def (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) {n : ℕ} (S : Fin n → Z) (w : Hw) :
    primalEmpRisk f Θ S w = sSup ((fun θ ↦ empRisk f S w θ) '' Θ) := rfl

/-- Population primal gap `Δ(w) = r(w) - inf_{w' ∈ W} r(w')`. -/
def popPrimalGap [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw)
    (Θ : Set Hθ) (w : Hw) : ℝ :=
  primalPopRisk f Pz Θ w - sInf (primalPopRisk f Pz Θ '' W)

theorem popPrimalGap_def [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw)
    (Θ : Set Hθ) (w : Hw) :
    popPrimalGap f Pz W Θ w = primalPopRisk f Pz Θ w - sInf (primalPopRisk f Pz Θ '' W) := rfl

/-- Empirical primal gap `Δ_S(w) = r_S(w) - inf_{w' ∈ W} r_S(w')`. -/
def empPrimalGap (f : Hw → Hθ → Z → ℝ) (W : Set Hw) (Θ : Set Hθ) {n : ℕ} (S : Fin n → Z)
    (w : Hw) : ℝ :=
  primalEmpRisk f Θ S w - sInf (primalEmpRisk f Θ S '' W)

theorem empPrimalGap_def (f : Hw → Hθ → Z → ℝ) (W : Set Hw) (Θ : Set Hθ) {n : ℕ}
    (S : Fin n → Z) (w : Hw) :
    empPrimalGap f W Θ S w = primalEmpRisk f Θ S w - sInf (primalEmpRisk f Θ S '' W) := rfl

/-- Dual population infimum `inf_{w' ∈ W} r(w', θ)`. -/
def dualPopMin [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw)
    (θ : Hθ) : ℝ :=
  sInf ((fun w' ↦ popRisk f Pz w' θ) '' W)

theorem dualPopMin_def [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw)
    (θ : Hθ) : dualPopMin f Pz W θ = sInf ((fun w' ↦ popRisk f Pz w' θ) '' W) := rfl

/-- Dual empirical infimum `inf_{w' ∈ W} r_S(w', θ)`. -/
def dualEmpMin (f : Hw → Hθ → Z → ℝ) (W : Set Hw) {n : ℕ} (S : Fin n → Z) (θ : Hθ) : ℝ :=
  sInf ((fun w' ↦ empRisk f S w' θ) '' W)

theorem dualEmpMin_def (f : Hw → Hθ → Z → ℝ) (W : Set Hw) {n : ℕ} (S : Fin n → Z) (θ : Hθ) :
    dualEmpMin f W S θ = sInf ((fun w' ↦ empRisk f S w' θ) '' W) := rfl

/-- Population primal-dual risk `Δ^{PD}(w, θ) = sup_{θ' ∈ Θ} r(w, θ') - inf_{w' ∈ W} r(w', θ)`. -/
def popPrimalDualRisk [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw)
    (Θ : Set Hθ) (w : Hw) (θ : Hθ) : ℝ :=
  primalPopRisk f Pz Θ w - dualPopMin f Pz W θ

theorem popPrimalDualRisk_def [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z)
    (W : Set Hw) (Θ : Set Hθ) (w : Hw) (θ : Hθ) :
    popPrimalDualRisk f Pz W Θ w θ = primalPopRisk f Pz Θ w - dualPopMin f Pz W θ := rfl

/-- Empirical primal-dual risk
`Δ_S^{PD}(w, θ) = sup_{θ' ∈ Θ} r_S(w, θ') - inf_{w' ∈ W} r_S(w', θ)`. -/
def empPrimalDualRisk (f : Hw → Hθ → Z → ℝ) (W : Set Hw) (Θ : Set Hθ) {n : ℕ} (S : Fin n → Z)
    (w : Hw) (θ : Hθ) : ℝ :=
  primalEmpRisk f Θ S w - dualEmpMin f W S θ

theorem empPrimalDualRisk_def (f : Hw → Hθ → Z → ℝ) (W : Set Hw) (Θ : Set Hθ) {n : ℕ}
    (S : Fin n → Z) (w : Hw) (θ : Hθ) :
    empPrimalDualRisk f W Θ S w θ = primalEmpRisk f Θ S w - dualEmpMin f W S θ := rfl

/-- Negated swapped objective `f^-(θ, w; z) = -f(w, θ; z)` from Appendix D. -/
def negSwapObj (f : Hw → Hθ → Z → ℝ) (θ : Hθ) (w : Hw) (z : Z) : ℝ :=
  -f w θ z

theorem negSwapObj_def (f : Hw → Hθ → Z → ℝ) (θ : Hθ) (w : Hw) (z : Z) :
    negSwapObj f θ w z = -f w θ z := rfl

@[simp]
theorem negSwapObj_apply (f : Hw → Hθ → Z → ℝ) (θ : Hθ) (w : Hw) (z : Z) :
    negSwapObj f θ w z = -f w θ z := rfl

theorem empRisk_negSwapObj (f : Hw → Hθ → Z → ℝ) {n : ℕ} (S : Fin n → Z) (θ : Hθ) (w : Hw) :
    empRisk (negSwapObj f) S θ w = -empRisk f S w θ := by
  simp [empRisk_def, Finset.sum_neg_distrib]

theorem popRisk_negSwapObj [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (θ : Hθ)
    (w : Hw) : popRisk (negSwapObj f) Pz θ w = -popRisk f Pz w θ := by
  simp [popRisk_def, integral_neg]

theorem primalPopRisk_negSwapObj [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z)
    (W : Set Hw) (θ : Hθ) :
    primalPopRisk (negSwapObj f) Pz W θ = -dualPopMin f Pz W θ := by
  rw [primalPopRisk_def, dualPopMin_def]
  have him : (fun w ↦ popRisk (negSwapObj f) Pz θ w) '' W =
      -((fun w ↦ popRisk f Pz w θ) '' W) := by
    ext y; simp [popRisk_negSwapObj, neg_eq_iff_eq_neg]
  rw [him, Real.sSup_neg]

theorem primalEmpRisk_negSwapObj (f : Hw → Hθ → Z → ℝ) (W : Set Hw) {n : ℕ} (S : Fin n → Z)
    (θ : Hθ) : primalEmpRisk (negSwapObj f) W S θ = -dualEmpMin f W S θ := by
  rw [primalEmpRisk_def, dualEmpMin_def]
  have him : (fun w ↦ empRisk (negSwapObj f) S θ w) '' W =
      -((fun w ↦ empRisk f S w θ) '' W) := by
    ext y; simp [empRisk_negSwapObj, neg_eq_iff_eq_neg]
  rw [him, Real.sSup_neg]

end RiskDefinitions

section StabilityAndGeneralization

variable {Hw Hθ Z ΩA : Type*}

/-- Two datasets of size `n` are neighboring if they agree at all coordinates except possibly
one index `i`. -/
def Neighboring {n : ℕ} (S S' : Fin n → Z) : Prop :=
  ∃ i : Fin n, ∀ j : Fin n, j ≠ i → S j = S' j

theorem neighboring_def {n : ℕ} (S S' : Fin n → Z) :
    Neighboring S S' = ∃ i : Fin n, ∀ j : Fin n, j ≠ i → S j = S' j := rfl

@[simp]
theorem neighboring_iff {n : ℕ} {S S' : Fin n → Z} :
    Neighboring S S' ↔ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → S j = S' j := Iff.rfl

theorem neighboring_symm {n : ℕ} {S S' : Fin n → Z} (h : Neighboring S S') :
    Neighboring S' S :=
  let ⟨i, hi⟩ := h
  ⟨i, fun j hj ↦ (hi j hj).symm⟩

theorem neighboring_update {n : ℕ} (S : Fin n → Z) (i : Fin n) (z' : Z) :
    Neighboring S (Function.update S i z') :=
  ⟨i, fun _ hj ↦ (Function.update_of_ne hj z' S).symm⟩

/-- An algorithm `alg : (Fin n → Z) → ΩA → Hw × Hθ` is `ε`-stable (under probability measure
`PA` on internal randomness `ΩA`) if `0 ≤ ε` and for all neighboring datasets `S, S'`,
`E_A ‖w_S^A - w_{S'}^A‖ ≤ ε` and `E_A ‖θ_S^A - θ_{S'}^A‖ ≤ ε`. -/
def IsStableAlg [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ] [MeasurableSpace ΩA]
    {n : ℕ} (ε : ℝ) (PA : Measure ΩA) (alg : (Fin n → Z) → ΩA → Hw × Hθ) : Prop :=
  0 ≤ ε ∧ ∀ S S' : Fin n → Z, Neighboring S S' →
    (∫ ω, ‖(alg S ω).1 - (alg S' ω).1‖ ∂PA ≤ ε) ∧
    (∫ ω, ‖(alg S ω).2 - (alg S' ω).2‖ ∂PA ≤ ε)

theorem isStableAlg_def [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ]
    [MeasurableSpace ΩA] {n : ℕ} (ε : ℝ) (PA : Measure ΩA)
    (alg : (Fin n → Z) → ΩA → Hw × Hθ) :
    IsStableAlg ε PA alg = (0 ≤ ε ∧ ∀ S S' : Fin n → Z, Neighboring S S' →
      (∫ ω, ‖(alg S ω).1 - (alg S' ω).1‖ ∂PA ≤ ε) ∧
      (∫ ω, ‖(alg S ω).2 - (alg S' ω).2‖ ∂PA ≤ ε)) := rfl

@[simp]
theorem isStableAlg_iff [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ]
    [MeasurableSpace ΩA] {n : ℕ} {ε : ℝ} {PA : Measure ΩA}
    {alg : (Fin n → Z) → ΩA → Hw × Hθ} :
    IsStableAlg ε PA alg ↔ 0 ≤ ε ∧ ∀ S S' : Fin n → Z, Neighboring S S' →
      (∫ ω, ‖(alg S ω).1 - (alg S' ω).1‖ ∂PA ≤ ε) ∧
      (∫ ω, ‖(alg S ω).2 - (alg S' ω).2‖ ∂PA ≤ ε) := Iff.rfl

/-- Generalization error of the primal risk: `ζ_{gen}^P(A) = E_S E_A [r(w_S^A) - r_S(w_S^A)]`. -/
def genErrPrimalRisk [MeasurableSpace Z] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ)
    (Pz : Measure Z) (Θ : Set Hθ) (PA : Measure ΩA) {n : ℕ}
    (alg : (Fin n → Z) → ΩA → Hw × Hθ) : ℝ :=
  ∫ S, ∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA
    ∂(Measure.pi fun _ : Fin n ↦ Pz)

theorem genErrPrimalRisk_def [MeasurableSpace Z] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ)
    (Pz : Measure Z) (Θ : Set Hθ) (PA : Measure ΩA) {n : ℕ}
    (alg : (Fin n → Z) → ΩA → Hw × Hθ) :
    genErrPrimalRisk f Pz Θ PA alg =
      ∫ S, ∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) := rfl

/-- Generalization error of the primal gap:
`ζ_{gen}^{PG}(A) = E_S E_A [Δ(w_S^A) - Δ_S(w_S^A)]`. -/
def genErrPrimalGap [MeasurableSpace Z] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ)
    (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) (PA : Measure ΩA) {n : ℕ}
    (alg : (Fin n → Z) → ΩA → Hw × Hθ) : ℝ :=
  ∫ S, ∫ ω, (popPrimalGap f Pz W Θ (alg S ω).1 - empPrimalGap f W Θ S (alg S ω).1) ∂PA
    ∂(Measure.pi fun _ : Fin n ↦ Pz)

theorem genErrPrimalGap_def [MeasurableSpace Z] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ)
    (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) (PA : Measure ΩA) {n : ℕ}
    (alg : (Fin n → Z) → ΩA → Hw × Hθ) :
    genErrPrimalGap f Pz W Θ PA alg =
      ∫ S, ∫ ω, (popPrimalGap f Pz W Θ (alg S ω).1 - empPrimalGap f W Θ S (alg S ω).1) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) := rfl

/-- Generalization error of the primal-dual risk:
`ζ_{gen}^{PD}(A) = E_S E_A [Δ^{PD}(w_S^A, θ_S^A) - Δ_S^{PD}(w_S^A, θ_S^A)]`. -/
def genErrPrimalDual [MeasurableSpace Z] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ)
    (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) (PA : Measure ΩA) {n : ℕ}
    (alg : (Fin n → Z) → ΩA → Hw × Hθ) : ℝ :=
  ∫ S, ∫ ω,
    (popPrimalDualRisk f Pz W Θ (alg S ω).1 (alg S ω).2 -
      empPrimalDualRisk f W Θ S (alg S ω).1 (alg S ω).2) ∂PA
    ∂(Measure.pi fun _ : Fin n ↦ Pz)

theorem genErrPrimalDual_def [MeasurableSpace Z] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ)
    (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) (PA : Measure ΩA) {n : ℕ}
    (alg : (Fin n → Z) → ΩA → Hw × Hθ) :
    genErrPrimalDual f Pz W Θ PA alg =
      ∫ S, ∫ ω,
        (popPrimalDualRisk f Pz W Θ (alg S ω).1 (alg S ω).2 -
          empPrimalDualRisk f W Θ S (alg S ω).1 (alg S ω).2) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) := rfl

/-- Primal-gap generalization error decomposition (Equation in `Metric.tex:164-165`):
`ζ_{gen}^{PG}(A) = ζ_{gen}^P(A) + E_S [inf_{w ∈ W} r_S(w) - inf_{w ∈ W} r(w)]`. -/
theorem genErrPrimalGap_eq_add [MeasurableSpace Z] [MeasurableSpace ΩA]
    {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z}
    {W : Set Hw} {Θ : Set Hθ} {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ}
    (hintP : Integrable
      (fun S ↦ ∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hintMin : Integrable
      (fun S ↦ sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W))
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hAlgInt : ∀ S, Integrable
      (fun ω ↦ primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA) :
    genErrPrimalGap f Pz W Θ PA alg =
      genErrPrimalRisk f Pz Θ PA alg +
        ∫ S, (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W))
          ∂(Measure.pi fun _ : Fin n ↦ Pz) := by
  have hinner (S : Fin n → Z) :
      (∫ ω, (popPrimalGap f Pz W Θ (alg S ω).1 - empPrimalGap f W Θ S (alg S ω).1) ∂PA) =
        (∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA) +
          (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W)) := by
    have heq :
        (fun ω ↦ popPrimalGap f Pz W Θ (alg S ω).1 - empPrimalGap f W Θ S (alg S ω).1) =
          fun ω ↦ (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) +
            (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W)) := by
      ext ω
      simp only [popPrimalGap_def, empPrimalGap_def]
      ring
    rw [heq, integral_add (hAlgInt S) (integrable_const _)]
    simp [integral_const, probReal_univ]
  rw [genErrPrimalGap_def, genErrPrimalRisk_def]
  simp_rw [hinner]
  exact integral_add hintP hintMin

/-- Primal-dual generalization error decomposition (`Appendix.tex:622-624`):
`ζ_{gen}^{PD}(A) = ζ_{gen}^P(A) + ζ_{gen}^{P,-}(A)`, where the second term is the primal-risk
generalization error of the swapped negated problem `f^-(θ, w; z) = -f(w, θ; z)`. -/
theorem genErrPrimalDual_eq_add [MeasurableSpace Z] [MeasurableSpace ΩA]
    {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z}
    {W : Set Hw} {Θ : Set Hθ} {PA : Measure ΩA}
    {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ}
    (hintP : Integrable
      (fun S ↦ ∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hintNeg : Integrable
      (fun S ↦ ∫ ω,
        (primalPopRisk (negSwapObj f) Pz W (alg S ω).2 -
          primalEmpRisk (negSwapObj f) W S (alg S ω).2) ∂PA)
      (Measure.pi fun _ : Fin n ↦ Pz))
    (hAlgP : ∀ S, Integrable
      (fun ω ↦ primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA)
    (hAlgNeg : ∀ S, Integrable
      (fun ω ↦ primalPopRisk (negSwapObj f) Pz W (alg S ω).2 -
        primalEmpRisk (negSwapObj f) W S (alg S ω).2) PA) :
    genErrPrimalDual f Pz W Θ PA alg =
      genErrPrimalRisk f Pz Θ PA alg +
        genErrPrimalRisk (negSwapObj f) Pz W PA (fun S ω ↦ ((alg S ω).2, (alg S ω).1)) := by
  have hinner (S : Fin n → Z) :
      (∫ ω, (popPrimalDualRisk f Pz W Θ (alg S ω).1 (alg S ω).2 -
          empPrimalDualRisk f W Θ S (alg S ω).1 (alg S ω).2) ∂PA) =
        (∫ ω, (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) ∂PA) +
          (∫ ω, (primalPopRisk (negSwapObj f) Pz W (alg S ω).2 -
            primalEmpRisk (negSwapObj f) W S (alg S ω).2) ∂PA) := by
    have heq :
        (fun ω ↦ popPrimalDualRisk f Pz W Θ (alg S ω).1 (alg S ω).2 -
            empPrimalDualRisk f W Θ S (alg S ω).1 (alg S ω).2) =
          fun ω ↦
            (primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) +
              (primalPopRisk (negSwapObj f) Pz W (alg S ω).2 -
                primalEmpRisk (negSwapObj f) W S (alg S ω).2) := by
      ext ω
      rw [popPrimalDualRisk_def, empPrimalDualRisk_def,
        primalPopRisk_negSwapObj, primalEmpRisk_negSwapObj]
      ring
    rw [heq, integral_add (hAlgP S) (hAlgNeg S)]
  rw [genErrPrimalDual_def, genErrPrimalRisk_def, genErrPrimalRisk_def]
  simp_rw [hinner]
  exact integral_add hintP hintNeg

end StabilityAndGeneralization

section SolutionSetsAndCapacities

variable {Hw Hθ Z : Type*}

/-- Population best-response set `Θ(w) = argmax_{θ ∈ Θ} r(w, θ)`. -/
def popMaxSet [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (Θ : Set Hθ)
    (w : Hw) : Set Hθ :=
  {θ ∈ Θ | IsMaxOn (popRisk f Pz w) Θ θ}

theorem popMaxSet_def [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (Θ : Set Hθ)
    (w : Hw) : popMaxSet f Pz Θ w = {θ ∈ Θ | IsMaxOn (popRisk f Pz w) Θ θ} := rfl

@[simp]
theorem mem_popMaxSet_iff [MeasurableSpace Z] {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z}
    {Θ : Set Hθ} {w : Hw} {θ : Hθ} :
    θ ∈ popMaxSet f Pz Θ w ↔ θ ∈ Θ ∧ IsMaxOn (popRisk f Pz w) Θ θ := Iff.rfl

/-- Empirical best-response set `Θ_S(w) = argmax_{θ ∈ Θ} r_S(w, θ)`. -/
def empMaxSet (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) {n : ℕ} (S : Fin n → Z) (w : Hw) : Set Hθ :=
  {θ ∈ Θ | IsMaxOn (empRisk f S w) Θ θ}

theorem empMaxSet_def (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) {n : ℕ} (S : Fin n → Z) (w : Hw) :
    empMaxSet f Θ S w = {θ ∈ Θ | IsMaxOn (empRisk f S w) Θ θ} := rfl

@[simp]
theorem mem_empMaxSet_iff {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {n : ℕ} {S : Fin n → Z}
    {w : Hw} {θ : Hθ} :
    θ ∈ empMaxSet f Θ S w ↔ θ ∈ Θ ∧ IsMaxOn (empRisk f S w) Θ θ := Iff.rfl

/-- Primal population best-response set `W^*(θ) = argmin_{w ∈ W} r(w, θ)`. -/
def popWMinSet [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw)
    (θ : Hθ) : Set Hw :=
  {w ∈ W | IsMinOn (fun w' ↦ popRisk f Pz w' θ) W w}

theorem popWMinSet_def [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw)
    (θ : Hθ) : popWMinSet f Pz W θ = {w ∈ W | IsMinOn (fun w' ↦ popRisk f Pz w' θ) W w} := rfl

@[simp]
theorem mem_popWMinSet_iff [MeasurableSpace Z] {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z}
    {W : Set Hw} {θ : Hθ} {w : Hw} :
    w ∈ popWMinSet f Pz W θ ↔ w ∈ W ∧ IsMinOn (fun w' ↦ popRisk f Pz w' θ) W w := Iff.rfl

/-- Primal empirical best-response set `W_S(θ) = argmin_{w ∈ W} r_S(w, θ)`. -/
def empWMinSet (f : Hw → Hθ → Z → ℝ) (W : Set Hw) {n : ℕ} (S : Fin n → Z) (θ : Hθ) : Set Hw :=
  {w ∈ W | IsMinOn (fun w' ↦ empRisk f S w' θ) W w}

theorem empWMinSet_def (f : Hw → Hθ → Z → ℝ) (W : Set Hw) {n : ℕ} (S : Fin n → Z) (θ : Hθ) :
    empWMinSet f W S θ = {w ∈ W | IsMinOn (fun w' ↦ empRisk f S w' θ) W w} := rfl

@[simp]
theorem mem_empWMinSet_iff {f : Hw → Hθ → Z → ℝ} {W : Set Hw} {n : ℕ} {S : Fin n → Z}
    {θ : Hθ} {w : Hw} :
    w ∈ empWMinSet f W S θ ↔ w ∈ W ∧ IsMinOn (fun w' ↦ empRisk f S w' θ) W w := Iff.rfl

/-- Population `W`-best-response set matches `popMaxSet` of `f^-`. -/
theorem popMaxSet_negSwapObj [MeasurableSpace Z] (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z)
    (W : Set Hw) (θ : Hθ) :
    popMaxSet (negSwapObj f) Pz W θ = popWMinSet f Pz W θ := by
  ext w
  simp only [mem_popMaxSet_iff, mem_popWMinSet_iff, isMaxOn_iff, isMinOn_iff,
    popRisk_negSwapObj, neg_le_neg_iff]

/-- Empirical `W`-best-response set matches `empMaxSet` of `f^-`. -/
theorem empMaxSet_negSwapObj (f : Hw → Hθ → Z → ℝ) (W : Set Hw) {n : ℕ} (S : Fin n → Z)
    (θ : Hθ) : empMaxSet (negSwapObj f) W S θ = empWMinSet f W S θ := by
  ext w
  simp only [mem_empMaxSet_iff, mem_empWMinSet_iff, isMaxOn_iff, isMinOn_iff,
    empRisk_negSwapObj, neg_le_neg_iff]

/-- Population `Θ`-capacity `C_p(Θ) = sup_{w ∈ W} dist(0, Θ(w))`. -/
def popThetaCapacity [PseudoMetricSpace Hθ] [Zero Hθ] [MeasurableSpace Z]
    (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) : ℝ :=
  sSup ((fun w ↦ Metric.infDist 0 (popMaxSet f Pz Θ w)) '' W)

theorem popThetaCapacity_def [PseudoMetricSpace Hθ] [Zero Hθ] [MeasurableSpace Z]
    (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) :
    popThetaCapacity f Pz W Θ =
      sSup ((fun w ↦ Metric.infDist 0 (popMaxSet f Pz Θ w)) '' W) := rfl

/-- Empirical `Θ`-capacity `C_e(Θ) = sup_{S} sup_{w ∈ W} dist(0, Θ_S(w))`. -/
def empThetaCapacity [PseudoMetricSpace Hθ] [Zero Hθ] (f : Hw → Hθ → Z → ℝ)
    (W : Set Hw) (Θ : Set Hθ) (n : ℕ) : ℝ :=
  sSup ((fun p : (Fin n → Z) × Hw ↦ Metric.infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W))

theorem empThetaCapacity_def [PseudoMetricSpace Hθ] [Zero Hθ] (f : Hw → Hθ → Z → ℝ)
    (W : Set Hw) (Θ : Set Hθ) (n : ℕ) :
    empThetaCapacity f W Θ n =
      sSup ((fun p : (Fin n → Z) × Hw ↦ Metric.infDist 0 (empMaxSet f Θ p.1 p.2)) ''
        (univ ×ˢ W)) := rfl

/-- Population `W`-capacity `C_p^w = sup_{θ ∈ Θ} dist(0, W^*(θ))`. -/
def popWCapacity [PseudoMetricSpace Hw] [Zero Hw] [MeasurableSpace Z]
    (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) : ℝ :=
  sSup ((fun θ ↦ Metric.infDist 0 (popWMinSet f Pz W θ)) '' Θ)

theorem popWCapacity_def [PseudoMetricSpace Hw] [Zero Hw] [MeasurableSpace Z]
    (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) :
    popWCapacity f Pz W Θ =
      sSup ((fun θ ↦ Metric.infDist 0 (popWMinSet f Pz W θ)) '' Θ) := rfl

/-- Empirical `W`-capacity `C_e^w = sup_{S, θ ∈ Θ} dist(0, W_S(θ))`. -/
def empWCapacity [PseudoMetricSpace Hw] [Zero Hw] (f : Hw → Hθ → Z → ℝ)
    (W : Set Hw) (Θ : Set Hθ) (n : ℕ) : ℝ :=
  sSup ((fun p : (Fin n → Z) × Hθ ↦ Metric.infDist 0 (empWMinSet f W p.1 p.2)) '' (univ ×ˢ Θ))

theorem empWCapacity_def [PseudoMetricSpace Hw] [Zero Hw] (f : Hw → Hθ → Z → ℝ)
    (W : Set Hw) (Θ : Set Hθ) (n : ℕ) :
    empWCapacity f W Θ n =
      sSup ((fun p : (Fin n → Z) × Hθ ↦ Metric.infDist 0 (empWMinSet f W p.1 p.2)) ''
        (univ ×ˢ Θ)) := rfl

theorem popThetaCapacity_negSwapObj [PseudoMetricSpace Hw] [Zero Hw] [MeasurableSpace Z]
    (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) :
    popThetaCapacity (negSwapObj f) Pz Θ W = popWCapacity f Pz W Θ := by
  simp [popThetaCapacity_def, popWCapacity_def, popMaxSet_negSwapObj]

theorem empThetaCapacity_negSwapObj [PseudoMetricSpace Hw] [Zero Hw] (f : Hw → Hθ → Z → ℝ)
    (W : Set Hw) (Θ : Set Hθ) (n : ℕ) :
    empThetaCapacity (negSwapObj f) Θ W n = empWCapacity f W Θ n := by
  simp [empThetaCapacity_def, empWCapacity_def, empMaxSet_negSwapObj]

section NormedCapacities

/-- When `Θ(w)` is nonempty and closed in a finite-dimensional normed space and
`dist(0, Θ(w)) ≤ Cp` for every `w ∈ W`, every `w ∈ W` admits a maximizer `θ^* ∈ Θ(w)` with
`‖θ^*‖ ≤ Cp`. -/
theorem exists_mem_popMaxSet_norm_le {Hw' Hθ' Z' : Type*} [NormedAddCommGroup Hθ']
    [MeasurableSpace Z'] [ProperSpace Hθ']
    {f : Hw' → Hθ' → Z' → ℝ} {Pz : Measure Z'} {W : Set Hw'} {Θ : Set Hθ'} {Cp : ℝ}
    (hbdd : BddAbove ((fun w ↦ Metric.infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) {w : Hw'} (hw : w ∈ W)
    (hne : (popMaxSet f Pz Θ w).Nonempty) (hcl : IsClosed (popMaxSet f Pz Θ w)) :
    ∃ θ ∈ popMaxSet f Pz Θ w, ‖θ‖ ≤ Cp := by
  obtain ⟨θ, hθmem, hdist⟩ := hcl.exists_infDist_eq_dist hne 0
  have hinf : Metric.infDist 0 (popMaxSet f Pz Θ w) ≤ Cp :=
    (le_csSup hbdd ⟨w, hw, rfl⟩).trans hCp
  exact ⟨θ, hθmem, by simpa [dist_zero_left, hdist] using hinf⟩

/-- Empirical analog of `exists_mem_popMaxSet_norm_le`: under bounded empirical capacity `C_e`,
every `(S, w)` with nonempty closed `Θ_S(w)` admits a maximizer `θ^* ∈ Θ_S(w)` with `‖θ^*‖ ≤ Ce`. -/
theorem exists_mem_empMaxSet_norm_le {Hw' Hθ' Z' : Type*} [NormedAddCommGroup Hθ']
    [ProperSpace Hθ']
    {f : Hw' → Hθ' → Z' → ℝ} {W : Set Hw'} {Θ : Set Hθ'} {n : ℕ} {Ce : ℝ}
    (hbdd : BddAbove
      ((fun p : (Fin n → Z') × Hw' ↦ Metric.infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce) {S : Fin n → Z'} {w : Hw'} (hw : w ∈ W)
    (hne : (empMaxSet f Θ S w).Nonempty) (hcl : IsClosed (empMaxSet f Θ S w)) :
    ∃ θ ∈ empMaxSet f Θ S w, ‖θ‖ ≤ Ce := by
  obtain ⟨θ, hθmem, hdist⟩ := hcl.exists_infDist_eq_dist hne 0
  have hinf : Metric.infDist 0 (empMaxSet f Θ S w) ≤ Ce :=
    (le_csSup hbdd ⟨(S, w), ⟨mem_univ S, hw⟩, rfl⟩).trans hCe
  exact ⟨θ, hθmem, by simpa [dist_zero_left, hdist] using hinf⟩

/-- `primalPopRisk f Pz Θ w` equals `popRisk f Pz w θ` for any `θ ∈ popMaxSet f Pz Θ w`. -/
theorem primalPopRisk_eq_of_mem_popMaxSet {Hw' Hθ' Z' : Type*} [MeasurableSpace Z']
    {f : Hw' → Hθ' → Z' → ℝ} {Pz : Measure Z'} {Θ : Set Hθ'} {w : Hw'} {θ : Hθ'}
    (hθ : θ ∈ popMaxSet f Pz Θ w) :
    primalPopRisk f Pz Θ w = popRisk f Pz w θ := by
  rw [primalPopRisk_def]
  exact le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨θ, hθ.1⟩) (by rintro _ ⟨θ', hθ', rfl⟩; exact hθ.2 hθ'))
    (le_csSup ⟨popRisk f Pz w θ, by rintro _ ⟨θ', hθ', rfl⟩; exact hθ.2 hθ'⟩ ⟨θ, hθ.1, rfl⟩)

/-- Empirical primal risk `r_S(w)` equals `r_S(w, θ)` for any `θ ∈ Θ_S(w)`. -/
theorem primalEmpRisk_eq_of_mem_empMaxSet {Hw' Hθ' Z' : Type*}
    {f : Hw' → Hθ' → Z' → ℝ} {Θ : Set Hθ'} {n : ℕ} {S : Fin n → Z'} {w : Hw'} {θ : Hθ'}
    (hθ : θ ∈ empMaxSet f Θ S w) :
    primalEmpRisk f Θ S w = empRisk f S w θ := by
  rw [primalEmpRisk_def]
  exact le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨θ, hθ.1⟩) (by rintro _ ⟨θ', hθ', rfl⟩; exact hθ.2 hθ'))
    (le_csSup ⟨empRisk f S w θ, by rintro _ ⟨θ', hθ', rfl⟩; exact hθ.2 hθ'⟩ ⟨θ, hθ.1, rfl⟩)

end NormedCapacities

end SolutionSetsAndCapacities

end Papers.arxiv_2206_04502
