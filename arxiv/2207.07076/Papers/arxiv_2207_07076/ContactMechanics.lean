/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunru Bai, Nicusor Costea, Shengda Zeng,
   "Existence results for variational-hemivariational inequality systems with nonlinear
   couplings", arXiv:2207.07076, https://arxiv.org/abs/2207.07076, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07076.ContactFormulation

import PaperLib.Analysis.Convex.Bipotential
import PaperLib.Analysis.Variational.AubinClarke
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Contact Mechanics Formulations, Bipotentials, and Variational Equivalence

In Lean with standard axioms, this module formalizes the boundary partition, constitutive and
friction hypotheses, separable bipotential coupling, and variational/bipotential formulations in
Section 3 ("Applications to Contact Mechanics") of Yunru Bai, Nicușor Costea, and Shengda Zeng,
*Existence results for variational-quasi-hemivariational inequality systems with nonlinear
couplings* (`arXiv:2207.07076v3`, `ERVHIS.tex`, lines 1031–1180):

1. **Boundary partition and hypotheses `(\mathcal{H}_1)`–`(\mathcal{H}_3)`**: defines
   `IsContactBoundaryPartition`, `CondH1`, `CondH2`, and `CondH3`.
2. **Separable bipotential `b` and integral coupling `B`**: defines `contactBipotential`
   (`b(τ, μ) = χ(τ) + χ*(μ)`) and `contactCouplingB` (`B(v, μ) = ∫_Ω b(ε(v), μ) dx`),
   establishing Fenchel–Young lower bounds, quadratic coercivity via
   `korn_first_clamped_inequality`, joint convexity, and joint continuity.
3. **Classical, variational, and bipotential formulations**: defines `IsClassicalContactSolution`
   (`(P)`), `IsVarFor1Solution` (`(VarFor1)`), and `IsWeakContactSolution` (`(BipVarForm)`), and
   proves `(P) → (VarFor1)` via `green_formula_h1Symm` together with the variational-bipotential
   implications `(VarFor1) ↔ (BipVarForm)` and `(BipVarForm5)`.

## Main declarations
* `Papers.arxiv_2207_07076.IsContactBoundaryPartition`,
  `Papers.arxiv_2207_07076.CondH1`, `Papers.arxiv_2207_07076.CondH2`,
  `Papers.arxiv_2207_07076.CondH3`,
  `Papers.arxiv_2207_07076.contactBipotential`,
  `Papers.arxiv_2207_07076.inner_le_contactBipotential`,
  `Papers.arxiv_2207_07076.coercive_contactBipotential`,
  `Papers.arxiv_2207_07076.contactBipotential_le_quadratic`,
  `Papers.arxiv_2207_07076.convexOn_contactBipotential`,
  `Papers.arxiv_2207_07076.continuous_contactBipotential`,
  `Papers.arxiv_2207_07076.contactBipotential_eq_inner_of_mem_subdifferential`,
  `Papers.arxiv_2207_07076.contactCouplingB`,
  `Papers.arxiv_2207_07076.integrable_contactBipotential_comp`,
  `Papers.arxiv_2207_07076.inner_le_contactCouplingB`,
  `Papers.arxiv_2207_07076.exists_pos_mul_norm_sq_le_contactCouplingB`,
  `Papers.arxiv_2207_07076.convexOn_contactCouplingB`,
  `Papers.arxiv_2207_07076.continuous_contactCouplingB`.
* `Papers.arxiv_2207_07076.IsClassicalContactSolution`,
  `Papers.arxiv_2207_07076.IsVarFor1Solution`,
  `Papers.arxiv_2207_07076.IsWeakContactSolution`,
  `Papers.arxiv_2207_07076.contactCouplingB_eq_inner_of_ae_mem_subdifferential`,
  `Papers.arxiv_2207_07076.isVarFor1Solution_of_isClassicalContactSolution`,
  `Papers.arxiv_2207_07076.mem_contactAdmissibleStressSet_of_isVarFor1Solution`,
  `Papers.arxiv_2207_07076.bipVarForm3_of_mem_contactAdmissibleStressSet`,
  `Papers.arxiv_2207_07076.bipVarForm4_of_isVarFor1Solution`,
  `Papers.arxiv_2207_07076.bipVarForm5_of_isVarFor1Solution`,
  `mem_contactAdmissibleStressSet_and_isWeakContactSolution_of_isVarFor1Solution`,
  `Papers.arxiv_2207_07076.sub_contactCouplingB_ge_inner_of_eq_inner`,
  `Papers.arxiv_2207_07076.bipVarForm5_of_isWeakContactSolution`,
  `Papers.arxiv_2207_07076.isVarFor1Solution_of_isWeakContactSolution_of_le_inner`.

## Source correspondence
`ERVHIS.tex` (`arXiv:2207.07076v3`, Section 3, lines 1031–1180):
* Classical contact problem `(P)`, `\label{P1Eqn1}`–`\label{P1Eqn6}` (1031–1041):
  `IsContactBoundaryPartition`, `IsClassicalContactSolution`.
* Hypotheses `(\mathcal{H}_1)`–`(\mathcal{H}_3)` (1049–1072): `CondH1`, `CondH2`, `CondH3`.
* Derivation of `\label{VarFor1}` from `(P)` (1078–1108): `IsVarFor1Solution`,
  `isVarFor1Solution_of_isClassicalContactSolution`.
* Separable bipotential `b`, `B`, `\label{BipVarForm2}`–`\label{BipVarForm5}` (1113–1156):
  `contactBipotential`, `contactCouplingB`, `exists_pos_mul_norm_sq_le_contactCouplingB`,
  `mem_contactAdmissibleStressSet_of_isVarFor1Solution`,
  `bipVarForm3_of_mem_contactAdmissibleStressSet`, `bipVarForm4_of_isVarFor1Solution`,
  `bipVarForm5_of_isVarFor1Solution`.
* Bipotential variational formulation `\label{BipVarForm}` and properties (1157–1178):
  `IsWeakContactSolution`,
  `mem_contactAdmissibleStressSet_and_isWeakContactSolution_of_isVarFor1Solution`,
  `sub_contactCouplingB_ge_inner_of_eq_inner`, `bipVarForm5_of_isWeakContactSolution`, and
  `isVarFor1Solution_of_isWeakContactSolution_of_le_inner`.

## Formalization Notes
1. **Converse implication from `(BipVarForm)` to `(VarFor1)` (`ERVHIS.tex` line 1171,
   `arXiv:2207.07076v3`)**:
   Line 1171 states that any weak solution `(u, σ)` of `\label{BipVarForm}` automatically satisfies
   `\label{VarFor1}` and `\label{BipVarForm5}` via `B(v, σ) - B(u, σ) ≥ (σ, ε(v - u))_H`. While
   `B(v, σ) - B(u, σ) ≥ (σ, ε(v - u))_H` (`sub_contactCouplingB_ge_inner_of_eq_inner`) and
   `\label{BipVarForm5}` (`bipVarForm5_of_isWeakContactSolution`) hold unconditionally, both
   `\label{BipVarForm}` and `B(v, σ) - B(u, σ) ≥ (σ, ε(v - u))_H` are lower bounds on
   `B(v, σ) - B(u, σ) + ∫_{Γ_3^a} j^0_{,2}(x, u_τ; v_τ - u_τ) dΓ` and therefore do not imply
   `\label{VarFor1}` unless `B(v, σ) ≤ (σ, ε(v))_H`
   (`isVarFor1Solution_of_isWeakContactSolution_of_le_inner`).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal
open TauCeti TauCeti.PDE VariationalAnalysis ConvexAnalysis
open PaperLib.Analysis.Sobolev (euclideanFrontierTraceL)

namespace Papers.arxiv_2207_07076

/-! ### Hypotheses `(\mathcal{H}_1)`–`(\mathcal{H}_3)`, Bipotential, and Formulations -/

section HypothesesAndFormulations

variable {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}

/-- Measurable pairwise-disjoint boundary partition `∂Ω = Γ₁ ∪ Γ₂ ∪ Γ₃a ∪ Γ₃b` with positive
clamping surface measure `σ_∂(Γ₁) > 0`. -/
def IsContactBoundaryPartition (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃a ∧ MeasurableSet Γ₃b ∧
    Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃a ∧ Disjoint Γ₁ Γ₃b ∧
    Disjoint Γ₂ Γ₃a ∧ Disjoint Γ₂ Γ₃b ∧ Disjoint Γ₃a Γ₃b ∧
    Γ₁ ∪ Γ₂ ∪ Γ₃a ∪ Γ₃b = frontier Ω ∧
    0 < euclideanSurfaceMeasure Ω Γ₁

/-- Definitional unfolding of `IsContactBoundaryPartition`. -/
theorem isContactBoundaryPartition_def (Ω : Set (EuclideanSpace ℝ (Fin m)))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))) :
    IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃a Γ₃b =
      (MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃a ∧ MeasurableSet Γ₃b ∧
        Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃a ∧ Disjoint Γ₁ Γ₃b ∧
        Disjoint Γ₂ Γ₃a ∧ Disjoint Γ₂ Γ₃b ∧ Disjoint Γ₃a Γ₃b ∧
        Γ₁ ∪ Γ₂ ∪ Γ₃a ∪ Γ₃b = frontier Ω ∧
        0 < euclideanSurfaceMeasure Ω Γ₁) := by rfl

@[simp, grind =] theorem isContactBoundaryPartition_iff
    {Ω : Set (EuclideanSpace ℝ (Fin m))} {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))} :
    IsContactBoundaryPartition Ω Γ₁ Γ₂ Γ₃a Γ₃b ↔
      MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ MeasurableSet Γ₃a ∧ MeasurableSet Γ₃b ∧
        Disjoint Γ₁ Γ₂ ∧ Disjoint Γ₁ Γ₃a ∧ Disjoint Γ₁ Γ₃b ∧
        Disjoint Γ₂ Γ₃a ∧ Disjoint Γ₂ Γ₃b ∧ Disjoint Γ₃a Γ₃b ∧
        Γ₁ ∪ Γ₂ ∪ Γ₃a ∪ Γ₃b = frontier Ω ∧
        0 < euclideanSurfaceMeasure Ω Γ₁ := by unfold IsContactBoundaryPartition; exact Iff.rfl

/-- Hypothesis `(\mathcal{H}_1)`: `f₀ ∈ L²(Ω; ℝ^m)` and `f₂ ∈ L²(Γ₂; ℝ^m)`. -/
def CondH1 (Ω : Set (EuclideanSpace ℝ (Fin m))) (Γ₂ : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (f₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 ((euclideanSurfaceMeasure Ω).restrict Γ₂)) : Prop :=
  MemLp (f₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) ∧
    MemLp (f₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2
      ((euclideanSurfaceMeasure Ω).restrict Γ₂)

/-- Definitional unfolding of `CondH1`. -/
theorem condH1_def (Ω : Set (EuclideanSpace ℝ (Fin m))) (Γ₂ : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (f₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 ((euclideanSurfaceMeasure Ω).restrict Γ₂)) :
    CondH1 Ω Γ₂ f₀ f₂ =
      (MemLp (f₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) ∧
        MemLp (f₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2
          ((euclideanSurfaceMeasure Ω).restrict Γ₂)) := by rfl

@[simp, grind =] theorem condH1_iff {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {Γ₂ : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {f₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 ((euclideanSurfaceMeasure Ω).restrict Γ₂)} :
    CondH1 Ω Γ₂ f₀ f₂ ↔
      MemLp (f₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) ∧
        MemLp (f₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) 2
          ((euclideanSurfaceMeasure Ω).restrict Γ₂) := by unfold CondH1; exact Iff.rfl

/-- `CondH1` holds automatically for any `L²` force pair `(f₀, f₂)`. -/
theorem condH1_of_lp (Ω : Set (EuclideanSpace ℝ (Fin m))) (Γ₂ : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (f₂ : Lp (EuclideanSpace ℝ (Fin m)) 2 ((euclideanSurfaceMeasure Ω).restrict Γ₂)) :
    CondH1 Ω Γ₂ f₀ f₂ := ⟨Lp.memLp f₀, Lp.memLp f₂⟩

/-- Hypothesis `(\mathcal{H}_2)`: `χ : 𝒮^m → ℝ` is convex, lower semicontinuous, and satisfies
`α ‖μ‖² ≤ χ μ ≤ β ‖μ‖²` for some `α, β ∈ (0, 1)`. -/
def CondH2 (χ : SymmMat m → ℝ) : Prop :=
  ConvexOn ℝ Set.univ χ ∧ LowerSemicontinuous χ ∧
    ∃ α β : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ μ : SymmMat m, α * ‖μ‖ ^ 2 ≤ χ μ ∧ χ μ ≤ β * ‖μ‖ ^ 2

/-- Definitional unfolding of `CondH2`. -/
theorem condH2_def (χ : SymmMat m → ℝ) :
    CondH2 χ = (ConvexOn ℝ Set.univ χ ∧ LowerSemicontinuous χ ∧
      ∃ α β : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ μ : SymmMat m, α * ‖μ‖ ^ 2 ≤ χ μ ∧ χ μ ≤ β * ‖μ‖ ^ 2) := by rfl

@[simp, grind =] theorem condH2_iff {χ : SymmMat m → ℝ} :
    CondH2 χ ↔ ConvexOn ℝ Set.univ χ ∧ LowerSemicontinuous χ ∧
      ∃ α β : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ μ : SymmMat m, α * ‖μ‖ ^ 2 ≤ χ μ ∧ χ μ ≤ β * ‖μ‖ ^ 2 := by unfold CondH2; exact Iff.rfl

/-- Under `CondH2`, `χ` is globally continuous on `SymmMat m`. -/
theorem CondH2.continuous {χ : SymmMat m → ℝ} (h2 : CondH2 χ) : Continuous χ := by
  rcases condH2_iff.mp h2 with ⟨hconv, _, ⟨α, β, hα, _, hsand⟩⟩
  exact (isInnerBipotential_coe_add_realFenchelConjugateInner hconv hα.1 hsand).1

/-- Hypothesis `(\mathcal{H}_3)`: when `σ_∂(Γ₃a) > 0`, `j` is measurable in `x`, `j · 0 ∈ L¹(Γ₃a)`,
and `j x` is `p x`-Lipschitz a.e. on `Γ₃a` for some `p ∈ L²(Γ₃a)`. -/
def CondH3 (Ω : Set (EuclideanSpace ℝ (Fin m))) (Γ₃a : Set (EuclideanSpace ℝ (Fin m)))
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  0 < euclideanSurfaceMeasure Ω Γ₃a →
    (∀ t : EuclideanSpace ℝ (Fin m), Measurable (fun x ↦ j x t)) ∧
      Integrable (fun x ↦ j x 0) ((euclideanSurfaceMeasure Ω).restrict Γ₃a) ∧
      ∃ p : Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict Γ₃a),
        ∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict Γ₃a,
          ∀ t₁ t₂ : EuclideanSpace ℝ (Fin m), |j x t₁ - j x t₂| ≤ p x * ‖t₁ - t₂‖

/-- Definitional unfolding of `CondH3`. -/
theorem condH3_def (Ω : Set (EuclideanSpace ℝ (Fin m))) (Γ₃a : Set (EuclideanSpace ℝ (Fin m)))
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) :
    CondH3 Ω Γ₃a j = (0 < euclideanSurfaceMeasure Ω Γ₃a →
      (∀ t : EuclideanSpace ℝ (Fin m), Measurable (fun x ↦ j x t)) ∧
        Integrable (fun x ↦ j x 0) ((euclideanSurfaceMeasure Ω).restrict Γ₃a) ∧
        ∃ p : Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict Γ₃a),
          ∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict Γ₃a,
            ∀ t₁ t₂ : EuclideanSpace ℝ (Fin m), |j x t₁ - j x t₂| ≤ p x * ‖t₁ - t₂‖) := by rfl

@[simp, grind =] theorem condH3_iff {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ} :
    CondH3 Ω Γ₃a j ↔ (0 < euclideanSurfaceMeasure Ω Γ₃a →
      (∀ t : EuclideanSpace ℝ (Fin m), Measurable (fun x ↦ j x t)) ∧
        Integrable (fun x ↦ j x 0) ((euclideanSurfaceMeasure Ω).restrict Γ₃a) ∧
        ∃ p : Lp ℝ 2 ((euclideanSurfaceMeasure Ω).restrict Γ₃a),
          ∀ᵐ x ∂(euclideanSurfaceMeasure Ω).restrict Γ₃a,
            ∀ t₁ t₂ : EuclideanSpace ℝ (Fin m), |j x t₁ - j x t₂| ≤ p x * ‖t₁ - t₂‖) := by
  unfold CondH3; exact Iff.rfl

private lemma integrable_clarkeDirDeriv_tangential (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j) (u w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    Integrable (fun x ↦ clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a) := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  by_cases hpos : 0 < euclideanSurfaceMeasure (Ω : Set _) Γ₃a
  · rcases condH3_iff.mp h3 hpos with ⟨hj_meas, _, p, hp⟩
    exact integrable_clarkeDirDeriv_comp_lp hj_meas
      (hp.mono fun x hx t₁ t₂ ↦ (hx t₁ t₂).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) _ _
  · have hμ0 : μΓ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    change Integrable _ μΓ; rw [hμ0]; exact integrable_zero_measure

private lemma ae_zero_le_clarkeDirDeriv_add_neg_tangential (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j) (u : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a,
      0 ≤ clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x) +
        clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) x) := by
  let μΓ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a
  by_cases hpos : 0 < euclideanSurfaceMeasure (Ω : Set _) Γ₃a
  · rcases condH3_iff.mp h3 hpos with ⟨_, _, p, hp⟩
    filter_upwards [hp, Lp.coeFn_neg (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u)] with x hpx hneg
    have hlip : LocallyLipschitz (j x) :=
      LipschitzWith.locallyLipschitz
        (LipschitzWith.of_dist_le_mul (f := j x)
          (K := (⟨max (p x) 0, le_max_right _ _⟩ : ℝ≥0)) fun t₁ t₂ ↦
          (hpx t₁ t₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    have hneg_eq : tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) x =
        -tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x :=
      (congrArg (fun g : L2GammaVec Ω Γ₃a ↦ g x)
        (ContinuousLinearMap.map_neg (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a) u)).trans hneg
    let v : EuclideanSpace ℝ (Fin m) := tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x
    have hadd := clarkeDirDeriv_add_le_of_locallyLipschitz hlip v v (-v)
    rw [add_neg_cancel, clarkeDirDeriv_zero_right] at hadd
    have hcongr := congrArg
      (fun z : EuclideanSpace ℝ (Fin m) ↦ clarkeDirDeriv (j x) v v + clarkeDirDeriv (j x) v z)
      hneg_eq.symm
    exact hadd.trans_eq hcongr
  · have hμ0 : μΓ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ]
      exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    change ∀ᵐ x ∂μΓ, _; rw [hμ0, ae_iff]; simp

/-- Separable bipotential `b(τ, μ) := χ(τ) + χ⋆(μ)` on `SymmMat m × SymmMat m`. -/
def contactBipotential (χ : SymmMat m → ℝ) (τ μ : SymmMat m) : ℝ :=
  χ τ + realFenchelConjugateInner χ μ

/-- Definitional unfolding of `contactBipotential`. -/
theorem contactBipotential_def (χ : SymmMat m → ℝ) (τ μ : SymmMat m) :
    contactBipotential χ τ μ = χ τ + realFenchelConjugateInner χ μ := by rfl

@[simp, grind =] theorem contactBipotential_apply (χ : SymmMat m → ℝ) (τ μ : SymmMat m) :
    contactBipotential χ τ μ = χ τ + realFenchelConjugateInner χ μ := by
  unfold contactBipotential; rfl

/-- Fenchel–Young lower bound `⟪τ, μ⟫_ℝ ≤ contactBipotential χ τ μ`. -/
theorem inner_le_contactBipotential {χ : SymmMat m → ℝ} (h2 : CondH2 χ) (τ μ : SymmMat m) :
    ⟪τ, μ⟫_ℝ ≤ contactBipotential χ τ μ := by
  rcases condH2_iff.mp h2 with ⟨hconv, _, ⟨α, _, hα, _, hsand⟩⟩
  rw [contactBipotential_apply]
  exact EReal.coe_le_coe_iff.mp
    ((isInnerBipotential_coe_add_realFenchelConjugateInner hconv hα.1 hsand).2.1.2.1 τ μ)

/-- Joint quadratic coercivity of `contactBipotential` under `CondH2`. -/
theorem coercive_contactBipotential {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ μ : SymmMat m, c * (‖τ‖ ^ 2 + ‖μ‖ ^ 2) ≤ contactBipotential χ τ μ := by
  rcases condH2_iff.mp h2 with ⟨hconv, _, ⟨α, β, hα, hβ, hsand⟩⟩
  refine ⟨min α (1 - β), lt_min hα.1 (sub_pos.mpr hβ.2), fun τ μ ↦ ?_⟩
  rw [contactBipotential_apply]
  exact (isInnerBipotential_coe_add_realFenchelConjugateInner hconv hα.1 hsand).2.2 τ μ

/-- Nonnegativity and quadratic upper bound for `contactBipotential` under `CondH2`. -/
theorem contactBipotential_le_quadratic {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ μ : SymmMat m,
      0 ≤ contactBipotential χ τ μ ∧ contactBipotential χ τ μ ≤ C * (‖τ‖ ^ 2 + ‖μ‖ ^ 2) := by
  obtain ⟨c, hc, hlow⟩ := coercive_contactBipotential h2
  rcases condH2_iff.mp h2 with ⟨_, _, ⟨α, β, hα, hβ, hsand⟩⟩
  refine ⟨max β (1 / (4 * α)), lt_of_lt_of_le hβ.1 (le_max_left _ _), fun τ μ ↦ ⟨?_, ?_⟩⟩
  · exact (mul_nonneg hc.le (by positivity)).trans (hlow τ μ)
  · rw [contactBipotential_apply]
    have h1 := (hsand τ).2
    have h2' := realFenchelConjugateInner_le_one_div_four_mul hα.1 (fun z ↦ (hsand z).1) μ
    have hm1 : β ≤ max β (1 / (4 * α)) := le_max_left _ _
    have hm2 : 1 / (4 * α) ≤ max β (1 / (4 * α)) := le_max_right _ _
    nlinarith [sq_nonneg ‖τ‖, sq_nonneg ‖μ‖]

/-- Joint convexity of `contactBipotential` on `SymmMat m × SymmMat m`. -/
theorem convexOn_contactBipotential {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    ConvexOn ℝ Set.univ (fun p : SymmMat m × SymmMat m ↦ contactBipotential χ p.1 p.2) := by
  rcases condH2_iff.mp h2 with ⟨hconv, _, ⟨α, _, hα, _, hsand⟩⟩
  refine ⟨convex_univ, fun ⟨p1, p2⟩ _ ⟨q1, q2⟩ _ a b ha hb hab ↦ ?_⟩
  have h1 := hconv.2 (mem_univ p1) (mem_univ q1) ha hb hab
  have h2' := (convexOn_realFenchelConjugateInner hα.1 (fun z ↦ (hsand z).1)).2
    (mem_univ p2) (mem_univ q2) ha hb hab
  simp only [smul_eq_mul] at h1 h2'
  dsimp only [contactBipotential, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  linarith only [h1, h2']

/-- Joint continuity of `contactBipotential` on `SymmMat m × SymmMat m`. -/
theorem continuous_contactBipotential {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    Continuous (fun p : SymmMat m × SymmMat m ↦ contactBipotential χ p.1 p.2) := by
  have hχ := h2.continuous
  rcases condH2_iff.mp h2 with ⟨_, _, ⟨α, β, hα, hβ, hsand⟩⟩
  exact hχ.fst'.add ((continuous_realFenchelConjugateInner hα.1 hβ.1 hsand).snd')

/-- Subdifferential inclusion `μ ∈ ∂χ(ε)` implies `contactBipotential χ ε μ = ⟪ε, μ⟫_ℝ`. -/
theorem contactBipotential_eq_inner_of_mem_subdifferential {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {ε μ : SymmMat m}
    (hsub : μ ∈ subdifferential (innerₗ (SymmMat m)) (fun τ ↦ (χ τ : EReal)) ε) :
    contactBipotential χ ε μ = ⟪ε, μ⟫_ℝ := by
  have hχ := h2.continuous
  rcases condH2_iff.mp h2 with ⟨hconv, _, ⟨α, _, hα, _, hsand⟩⟩
  have hepi : Convex ℝ {p : SymmMat m × ℝ | (χ p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using hconv.convex_epigraph
  have hrec := subdifferential_fenchelConjugate_innerₗ_reciprocity hepi
    (continuous_coe_real_ereal.comp hχ).lowerSemicontinuous
    (fun z ↦ EReal.coe_ne_bot (χ z)) ε μ
  have heq := (hrec.1.trans hrec.2).mp hsub
  change (χ ε : EReal) + fenchelConjugate (innerₗ (SymmMat m)) (fun τ ↦ (χ τ : EReal)) μ =
    (⟪ε, μ⟫_ℝ : EReal) at heq
  rw [← coe_realFenchelConjugateInner_eq hα.1 (fun z ↦ (hsand z).1) μ,
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  rw [contactBipotential_apply]
  exact heq

/-- Integral bipotential coupling `B(v, μ) := ∫ x in Ω, b(ε(v)(x), μ(x))`. -/
def contactCouplingB (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m))) (χ : SymmMat m → ℝ)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) (μ : L2OmegaSymm Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
    contactBipotential χ (symmStrainToL2SymmL (v : SobolevH1Vec Ω) x) (μ x)

/-- Definitional unfolding of `contactCouplingB`. -/
theorem contactCouplingB_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m))) (χ : SymmMat m → ℝ)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) (μ : L2OmegaSymm Ω) :
    contactCouplingB hm_pos hΩ Γ₁ χ v μ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin m))),
        contactBipotential χ (symmStrainToL2SymmL (v : SobolevH1Vec Ω) x) (μ x) := by rfl

/-- Integrability of `x ↦ contactBipotential χ (τ x) (μ x)` on `Ω` for `τ, μ ∈ L²(Ω; 𝒮^m)`. -/
theorem integrable_contactBipotential_comp {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    (τ μ : L2OmegaSymm Ω) :
    Integrable (fun x ↦ contactBipotential χ (τ x) (μ x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨C, _, hquad⟩ := contactBipotential_le_quadratic h2
  exact Integrable.mono'
    (((Lp.memLp τ).norm.integrable_sq.add (Lp.memLp μ).norm.integrable_sq).const_mul C)
    ((continuous_contactBipotential h2).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable τ).prodMk (Lp.aestronglyMeasurable μ)))
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hquad (τ x) (μ x)).1]
      exact (hquad (τ x) (μ x)).2)

/-- Integral Fenchel–Young inequality `⟪μ, ε(v)⟫_ℝ ≤ B(v, μ)`. -/
theorem inner_le_contactCouplingB (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m))) {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) (μ : L2OmegaSymm Ω) :
    ⟪μ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ ≤ contactCouplingB hm_pos hΩ Γ₁ χ v μ := by
  rw [contactCouplingB_def, real_inner_comm, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
    (integrable_contactBipotential_comp h2 _ _) (Eventually.of_forall fun x ↦ ?_)
  exact inner_le_contactBipotential h2 (symmStrainToL2SymmL (v : SobolevH1Vec Ω) x) (μ x)

/-- Coercivity `C (‖v‖² + ‖μ‖²) ≤ B(v, μ)` via `korn_first_clamped_inequality`. -/
theorem exists_pos_mul_norm_sq_le_contactCouplingB (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (hpart : IsContactBoundaryPartition (Ω : Set _) Γ₁ Γ₂ Γ₃a Γ₃b)
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) (μ : L2OmegaSymm Ω),
      C * (‖v‖ ^ 2 + ‖μ‖ ^ 2) ≤ contactCouplingB hm_pos hΩ Γ₁ χ v μ := by
  rcases isContactBoundaryPartition_iff.mp hpart with
    ⟨hΓ₁_meas, _, _, _, _, _, _, _, _, _, hcover, hΓ₁_pos⟩
  have hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [← hcover]; exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  obtain ⟨c₁, hc₁, hcoerc⟩ := coercive_contactBipotential h2
  obtain ⟨C_K, hCK, hKorn⟩ :=
    korn_first_clamped_inequality hm_pos hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
  refine ⟨c₁ * min C_K 1, mul_pos hc₁ (lt_min hCK zero_lt_one), fun v μ ↦ ?_⟩
  let εv := symmStrainToL2SymmL (v : SobolevH1Vec Ω)
  have hint_le : c₁ * (‖εv‖ ^ 2 + ‖μ‖ ^ 2) ≤ contactCouplingB hm_pos hΩ Γ₁ χ v μ := by
    rw [contactCouplingB_def, ← Lp.integral_norm_sq_eq_norm_sq εv,
      ← Lp.integral_norm_sq_eq_norm_sq μ,
      ← integral_add (Lp.memLp εv).norm.integrable_sq (Lp.memLp μ).norm.integrable_sq,
      ← integral_const_mul]
    exact integral_mono_ae
      (((Lp.memLp εv).norm.integrable_sq.add (Lp.memLp μ).norm.integrable_sq).const_mul c₁)
      (integrable_contactBipotential_comp h2 εv μ)
      (Eventually.of_forall fun x ↦ hcoerc (εv x) (μ x))
  have hεv : ‖εv‖ ^ 2 = ‖sobolevSymmStrainL (v : SobolevH1Vec Ω)‖ ^ 2 := by
    rw [norm_symmStrainToL2SymmL_eq]
  have hmin1 : min C_K 1 ≤ C_K := min_le_left _ _
  have hmin2 : min C_K 1 ≤ 1 := min_le_right _ _
  have h1 : min C_K 1 * ‖v‖ ^ 2 ≤ ‖εv‖ ^ 2 := by
    rw [hεv]; exact (mul_le_mul_of_nonneg_right hmin1 (sq_nonneg _)).trans (hKorn v)
  have h2' : min C_K 1 * ‖μ‖ ^ 2 ≤ ‖μ‖ ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hmin2 (sq_nonneg ‖μ‖)
  have h3' : c₁ * (min C_K 1 * (‖v‖ ^ 2 + ‖μ‖ ^ 2)) ≤ c₁ * (‖εv‖ ^ 2 + ‖μ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc₁.le
  linarith

private lemma ae_contactBipotential_convex_le {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    (u₁ u₂ : SobolevH1Vec Ω) (σ₁ σ₂ : L2OmegaSymm Ω)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (fun x ↦ contactBipotential χ
        (symmStrainToL2SymmL (a • u₁ + b • u₂) x) ((a • σ₁ + b • σ₂) x)) ≤ᵐ[
          volume.restrict (Ω : Set _)]
      fun x ↦ a * contactBipotential χ (symmStrainToL2SymmL u₁ x) (σ₁ x) +
        b * contactBipotential χ (symmStrainToL2SymmL u₂ x) (σ₂ x) := by
  have hconv := convexOn_contactBipotential h2
  let μvol := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hlin : symmStrainToL2SymmL (a • u₁ + b • u₂) =
      a • symmStrainToL2SymmL u₁ + b • symmStrainToL2SymmL u₂ :=
    (symmStrainToL2SymmL.map_add _ _).trans
      (congrArg₂ (· + ·) (symmStrainToL2SymmL.map_smul a u₁)
        (symmStrainToL2SymmL.map_smul b u₂))
  have hae1 : ∀ᵐ x ∂μvol,
      (a • symmStrainToL2SymmL u₁ + b • symmStrainToL2SymmL u₂) x =
      a • symmStrainToL2SymmL u₁ x + b • symmStrainToL2SymmL u₂ x := by
    filter_upwards [Lp.coeFn_add (a • symmStrainToL2SymmL u₁) (b • symmStrainToL2SymmL u₂),
      Lp.coeFn_smul a (symmStrainToL2SymmL u₁),
      Lp.coeFn_smul b (symmStrainToL2SymmL u₂)] with x h1 h2' h3'
    exact h1.trans (congrArg₂ (· + ·) h2' h3')
  have hae2 : ∀ᵐ x ∂μvol,
      (a • σ₁ + b • σ₂) x = a • σ₁ x + b • σ₂ x := by
    filter_upwards [Lp.coeFn_add (a • σ₁) (b • σ₂),
      Lp.coeFn_smul a σ₁, Lp.coeFn_smul b σ₂] with x h4 h5 h6
    exact h4.trans (congrArg₂ (· + ·) h5 h6)
  rw [hlin]
  refine (hae1.and hae2).mono fun x ⟨hpt1, hpt2⟩ ↦ ?_
  have hc := hconv.2 (mem_univ (symmStrainToL2SymmL u₁ x, σ₁ x))
    (mem_univ (symmStrainToL2SymmL u₂ x, σ₂ x)) ha hb hab
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hc
  exact (congrArg₂ (contactBipotential χ) hpt1 hpt2).trans_le hc

private lemma convexOn_contactCouplingB_sobolev {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    ConvexOn ℝ Set.univ (fun p : SobolevH1Vec Ω × L2OmegaSymm Ω ↦
      ∫ x, contactBipotential χ (symmStrainToL2SymmL p.1 x) (p.2 x)
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  let μvol := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  calc ∫ x, contactBipotential χ (symmStrainToL2SymmL (a • p₁.1 + b • p₂.1) x)
          ((a • p₁.2 + b • p₂.2) x) ∂μvol
      ≤ ∫ x, (a * contactBipotential χ (symmStrainToL2SymmL p₁.1 x) (p₁.2 x) +
          b * contactBipotential χ (symmStrainToL2SymmL p₂.1 x) (p₂.2 x)) ∂μvol :=
        integral_mono_ae (integrable_contactBipotential_comp h2 _ _)
          (((integrable_contactBipotential_comp h2 _ _).const_mul a).add
            ((integrable_contactBipotential_comp h2 _ _).const_mul b))
          (ae_contactBipotential_convex_le h2 p₁.1 p₂.1 p₁.2 p₂.2 ha hb hab)
    _ = a * (∫ x, contactBipotential χ (symmStrainToL2SymmL p₁.1 x) (p₁.2 x) ∂μvol) +
          b * (∫ x, contactBipotential χ (symmStrainToL2SymmL p₂.1 x) (p₂.2 x) ∂μvol) :=
        (integral_add ((integrable_contactBipotential_comp h2 _ _).const_mul a)
            ((integrable_contactBipotential_comp h2 _ _).const_mul b)).trans
          (congrArg₂ (· + ·) (integral_const_mul a _) (integral_const_mul b _))

private lemma continuous_contactCouplingB_sobolev {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    Continuous (fun p : SobolevH1Vec Ω × L2OmegaSymm Ω ↦
      ∫ x, contactBipotential χ (symmStrainToL2SymmL p.1 x) (p.2 x)
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  obtain ⟨C, hC, hquad⟩ := contactBipotential_le_quadratic h2
  let sNorm : ℝ := ‖symmStrainToL2SymmL (Ω := Ω)‖
  let M : ℝ := C * (2 * sNorm ^ 2 + 2)
  refine (convexOn_contactCouplingB_sobolev h2).continuous_of_abs_le_mul_norm_sq_add_one
    (M := M) fun p ↦ ?_
  let εv := symmStrainToL2SymmL p.1
  have hnonneg : 0 ≤ ∫ x, contactBipotential χ (εv x) (p.2 x)
      ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    integral_nonneg fun x ↦ (hquad (εv x) (p.2 x)).1
  have hup : ∫ x, contactBipotential χ (εv x) (p.2 x)
      ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))) ≤ C * (‖εv‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq εv, ← Lp.integral_norm_sq_eq_norm_sq p.2,
      ← integral_add (Lp.memLp εv).norm.integrable_sq (Lp.memLp p.2).norm.integrable_sq,
      ← integral_const_mul]
    exact integral_mono_ae (integrable_contactBipotential_comp h2 εv p.2)
      (((Lp.memLp εv).norm.integrable_sq.add (Lp.memLp p.2).norm.integrable_sq).const_mul C)
      (Eventually.of_forall fun x ↦ (hquad (εv x) (p.2 x)).2)
  have hε_norm : ‖εv‖ ≤ sNorm * ‖p.1‖ := symmStrainToL2SymmL.le_opNorm p.1
  have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hsq1 : ‖εv‖ ^ 2 ≤ sNorm ^ 2 * ‖p.1‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hε_norm 2).trans_eq (mul_pow _ _ 2)
  have hsq2 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp1 2
  have hsq3 : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp2 2
  have hsq4 : sNorm ^ 2 * ‖p.1‖ ^ 2 ≤ sNorm ^ 2 * ‖p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
  have hsum : ‖εv‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (2 * sNorm ^ 2 + 2) * ‖p‖ ^ 2 + 2 := by
    have hnonneg_p : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
    have hnonneg_s : 0 ≤ sNorm ^ 2 * ‖p‖ ^ 2 := mul_nonneg (sq_nonneg _) hnonneg_p
    linarith only [hsq1, hsq3, hsq4, hnonneg_p, hnonneg_s]
  have hmul : C * (‖εv‖ ^ 2 + ‖p.2‖ ^ 2) ≤ M * ‖p‖ ^ 2 + M := by
    have h2C : 2 * C ≤ M := by
      have hs2 : 0 ≤ sNorm ^ 2 := sq_nonneg _
      have hC0 : 0 ≤ C := hC.le
      dsimp only [M]
      nlinarith only [hs2, hC0]
    calc C * (‖εv‖ ^ 2 + ‖p.2‖ ^ 2)
        ≤ C * ((2 * sNorm ^ 2 + 2) * ‖p‖ ^ 2 + 2) := mul_le_mul_of_nonneg_left hsum hC.le
      _ = M * ‖p‖ ^ 2 + 2 * C := by dsimp only [M]; ring
      _ ≤ M * ‖p‖ ^ 2 + M := add_le_add_right h2C _
  rw [abs_of_nonneg hnonneg]; linarith only [hup, hmul]

/-- Joint convexity of `contactCouplingB` on `MixedDirichletH1Vec × L2OmegaSymm Ω`. -/
theorem convexOn_contactCouplingB (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m))) {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    ConvexOn ℝ Set.univ (fun p : MixedDirichletH1Vec hm_pos hΩ Γ₁ × L2OmegaSymm Ω ↦
      contactCouplingB hm_pos hΩ Γ₁ χ p.1 p.2) :=
  ⟨convex_univ, fun p₁ _ p₂ _ _a _b ha hb hab ↦
    (convexOn_contactCouplingB_sobolev h2).2
      (mem_univ ((p₁.1 : SobolevH1Vec Ω), p₁.2))
      (mem_univ ((p₂.1 : SobolevH1Vec Ω), p₂.2)) ha hb hab⟩

/-- Joint continuity of `contactCouplingB` on `MixedDirichletH1Vec × L2OmegaSymm Ω`. -/
theorem continuous_contactCouplingB (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m))) {χ : SymmMat m → ℝ} (h2 : CondH2 χ) :
    Continuous (fun p : MixedDirichletH1Vec hm_pos hΩ Γ₁ × L2OmegaSymm Ω ↦
      contactCouplingB hm_pos hΩ Γ₁ χ p.1 p.2) :=
  (continuous_contactCouplingB_sobolev h2).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Classical strong solution predicate for contact problem `(P)`
(`\label{P1Eqn1}`–`\label{P1Eqn6}`). -/
def IsClassicalContactSolution (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (χ : SymmMat m → ℝ) (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : MixedDirichletH1Vec hm_pos hΩ Γ₁)
    (σ : Fin m → Fin m → W1p volume Ω 2) : Prop :=
  (∀ i j : Fin m, σ i j = σ j i) ∧
    -h1SymmDiv σ = f₀ ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))),
      h1SymmToL2Symm σ x ∈ subdifferential (innerₗ (SymmMat m)) (fun τ ↦ (χ τ : EReal))
        (symmStrainToL2SymmL (u : SobolevH1Vec Ω) x)) ∧
    h1SymmTraction hm_pos hΩ σ =ᵐ[(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₂] f₂ ∧
    normalTraceL hm_pos hΩ Γ₁ Γ₃a u = 0 ∧
    (∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a,
      -innerSL ℝ (tangentialComp (euclideanOuterNormal (Ω : Set _) y)
        (h1SymmTraction hm_pos hΩ σ y)) ∈
        clarkeSubdiff (j y) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u y)) ∧
    (∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃b,
      tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) = 0 ∧
      normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) ≤ 0 ∧
      normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
        normalTraceL hm_pos hΩ Γ₁ Γ₃b u y = 0) ∧
    normalTraceL hm_pos hΩ Γ₁ Γ₃b u ≤ 0

/-- Definitional unfolding of `IsClassicalContactSolution`. -/
theorem isClassicalContactSolution_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (χ : SymmMat m → ℝ) (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : MixedDirichletH1Vec hm_pos hΩ Γ₁)
    (σ : Fin m → Fin m → W1p volume Ω 2) :
    IsClassicalContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ =
      ((∀ i j : Fin m, σ i j = σ j i) ∧
        -h1SymmDiv σ = f₀ ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))),
          h1SymmToL2Symm σ x ∈ subdifferential (innerₗ (SymmMat m)) (fun τ ↦ (χ τ : EReal))
            (symmStrainToL2SymmL (u : SobolevH1Vec Ω) x)) ∧
        h1SymmTraction hm_pos hΩ σ =ᵐ[(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₂] f₂ ∧
        normalTraceL hm_pos hΩ Γ₁ Γ₃a u = 0 ∧
        (∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a,
          -innerSL ℝ (tangentialComp (euclideanOuterNormal (Ω : Set _) y)
            (h1SymmTraction hm_pos hΩ σ y)) ∈
            clarkeSubdiff (j y) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u y)) ∧
        (∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃b,
          tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) = 0 ∧
          normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) ≤ 0 ∧
          normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
            normalTraceL hm_pos hΩ Γ₁ Γ₃b u y = 0) ∧
        normalTraceL hm_pos hΩ Γ₁ Γ₃b u ≤ 0) := by rfl

@[simp, grind =] theorem isClassicalContactSolution_iff (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : Fin m → Fin m → W1p volume Ω 2} :
    IsClassicalContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ ↔
      (∀ i j : Fin m, σ i j = σ j i) ∧
        -h1SymmDiv σ = f₀ ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))),
          h1SymmToL2Symm σ x ∈ subdifferential (innerₗ (SymmMat m)) (fun τ ↦ (χ τ : EReal))
            (symmStrainToL2SymmL (u : SobolevH1Vec Ω) x)) ∧
        h1SymmTraction hm_pos hΩ σ =ᵐ[(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₂] f₂ ∧
        normalTraceL hm_pos hΩ Γ₁ Γ₃a u = 0 ∧
        (∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃a,
          -innerSL ℝ (tangentialComp (euclideanOuterNormal (Ω : Set _) y)
            (h1SymmTraction hm_pos hΩ σ y)) ∈
            clarkeSubdiff (j y) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u y)) ∧
        (∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ₃b,
          tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) = 0 ∧
          normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) ≤ 0 ∧
          normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
            normalTraceL hm_pos hΩ Γ₁ Γ₃b u y = 0) ∧
        normalTraceL hm_pos hΩ Γ₁ Γ₃b u ≤ 0 := by
  unfold IsClassicalContactSolution; exact Iff.rfl

/-- Primal variational-hemivariational formulation. -/
def IsVarFor1Solution (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : MixedDirichletH1Vec hm_pos hΩ Γ₁) (σ : L2OmegaSymm Ω) : Prop :=
  u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b ∧
    ∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
      ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
          (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ +
        ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ ≤
      ⟪σ, symmStrainToL2SymmL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ +
        ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))

/-- Definitional unfolding of `IsVarFor1Solution`. -/
theorem isVarFor1Solution_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : MixedDirichletH1Vec hm_pos hΩ Γ₁) (σ : L2OmegaSymm Ω) :
    IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u σ =
      (u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b ∧
        ∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
          ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
              (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ +
            ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ ≤
          ⟪σ, symmStrainToL2SymmL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ +
            ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
              (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by rfl

theorem isVarFor1Solution_iff (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω} :
    IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u σ ↔
      u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b ∧
        ∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
          ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
              (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ +
            ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ ≤
          ⟪σ, symmStrainToL2SymmL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ +
            ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
              (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  unfold IsVarFor1Solution; exact Iff.rfl

/-- Bipotential variational formulation. -/
def IsWeakContactSolution (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (χ : SymmMat m → ℝ) (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : MixedDirichletH1Vec hm_pos hΩ Γ₁) (σ : L2OmegaSymm Ω) : Prop :=
  u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b ∧
    σ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u ∧
    (∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
      ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
          (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ +
        ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ ≤
      contactCouplingB hm_pos hΩ Γ₁ χ v σ - contactCouplingB hm_pos hΩ Γ₁ χ u σ +
        ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ∧
    (∀ μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u,
      0 ≤ contactCouplingB hm_pos hΩ Γ₁ χ u μ - contactCouplingB hm_pos hΩ Γ₁ χ u σ)

/-- Definitional unfolding of `IsWeakContactSolution`. -/
theorem isWeakContactSolution_def (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ : L2OmegaVec Ω) (f₂ : L2GammaVec Ω Γ₂)
    (χ : SymmMat m → ℝ) (j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : MixedDirichletH1Vec hm_pos hΩ Γ₁) (σ : L2OmegaSymm Ω) :
    IsWeakContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ =
      (u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b ∧
        σ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u ∧
        (∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
          ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
              (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ +
            ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ ≤
          contactCouplingB hm_pos hΩ Γ₁ χ v σ - contactCouplingB hm_pos hΩ Γ₁ χ u σ +
            ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
              (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ∧
        (∀ μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u,
          0 ≤ contactCouplingB hm_pos hΩ Γ₁ χ u μ - contactCouplingB hm_pos hΩ Γ₁ χ u σ)) := by rfl

theorem isWeakContactSolution_iff (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω} :
    IsWeakContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ ↔
      u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b ∧
        σ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u ∧
        (∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
          ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
              (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ +
            ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ ≤
          contactCouplingB hm_pos hΩ Γ₁ χ v σ - contactCouplingB hm_pos hΩ Γ₁ χ u σ +
            ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
              (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ∧
        (∀ μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u,
          0 ≤ contactCouplingB hm_pos hΩ Γ₁ χ u μ - contactCouplingB hm_pos hΩ Γ₁ χ u σ) := by
  unfold IsWeakContactSolution; exact Iff.rfl

/-- Constitutive subdifferential inclusion `σ ∈ ∂χ(ε(u))` a.e. in `Ω` implies
`B(u, σ) = ⟪σ, ε(u)⟫_ℝ`. -/
theorem contactCouplingB_eq_inner_of_ae_mem_subdifferential (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m))) {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    (u : MixedDirichletH1Vec hm_pos hΩ Γ₁) (σ : L2OmegaSymm Ω)
    (hsub : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))),
      σ x ∈ subdifferential (innerₗ (SymmMat m)) (fun τ ↦ (χ τ : EReal))
        (symmStrainToL2SymmL (u : SobolevH1Vec Ω) x)) :
    contactCouplingB hm_pos hΩ Γ₁ χ u σ = ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ := by
  rw [contactCouplingB_def, real_inner_comm, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hsub] with x hx
  rw [contactBipotential_eq_inner_of_mem_subdifferential h2 hx, real_inner_comm]

private lemma integral_contact_signorini_nonpos (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {σ : Fin m → Fin m → W1p volume Ω 2}
    {u v : MixedDirichletH1Vec hm_pos hΩ Γ₁}
    (hcond_b : ∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃b,
      tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) = 0 ∧
        normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) ≤ 0 ∧
        normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
          normalTraceL hm_pos hΩ Γ₁ Γ₃b u y = 0)
    (hv_b : normalTraceL hm_pos hΩ Γ₁ Γ₃b v ≤ 0) :
    -(∫ y in Γ₃b, ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦
          frontierTraceEuclidL hm_pos hΩ ((v - u).1 i) y)⟫_ℝ
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤ 0 := by
  let μΓ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let w : MixedDirichletH1Vec hm_pos hΩ Γ₁ := v - u
  rw [neg_nonpos]
  refine integral_nonneg_of_ae ?_
  have hI3b_1 : ∀ᵐ y ∂μΓ.restrict Γ₃b,
      (tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) = 0 ∧
        normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) ≤ 0 ∧
        normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
          normalTraceL hm_pos hΩ Γ₁ Γ₃b u y = 0) ∧
      ⟪h1SymmTraction hm_pos hΩ σ y,
          WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ =
        normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
          normalComp (euclideanOuterNormal (Ω : Set _) y) (contactTraceL hm_pos hΩ Γ₁ Γ₃b w y) +
        ⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y),
          tangentialComp (euclideanOuterNormal (Ω : Set _) y)
            (contactTraceL hm_pos hΩ Γ₁ Γ₃b w y)⟫_ℝ := by
    filter_upwards [hcond_b, contactTraceL_apply_ae hm_pos hΩ Γ₁ Γ₃b w] with y hb hyw
    have hw_eq : WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y) =
        contactTraceL hm_pos hΩ Γ₁ Γ₃b w y := PiLp.ext fun i ↦ (hyw i).symm
    refine ⟨hb, ?_⟩
    exact (congrArg (inner ℝ (h1SymmTraction hm_pos hΩ σ y)) hw_eq).trans
      (inner_eq_normalComp_mul_add_inner_tangentialComp_euclideanOuterNormal
        (Ω : Set _) y (h1SymmTraction hm_pos hΩ σ y) (contactTraceL hm_pos hΩ Γ₁ Γ₃b w y))
  have hI3b_2 : ∀ᵐ y ∂μΓ.restrict Γ₃b,
      normalComp (euclideanOuterNormal (Ω : Set _) y) (contactTraceL hm_pos hΩ Γ₁ Γ₃b w y) =
        normalTraceL hm_pos hΩ Γ₁ Γ₃b v y - normalTraceL hm_pos hΩ Γ₁ Γ₃b u y ∧
      normalTraceL hm_pos hΩ Γ₁ Γ₃b v y ≤ 0 := by
    filter_upwards [normalTraceL_apply_ae hm_pos hΩ Γ₁ Γ₃b w,
      Lp.coeFn_sub (normalTraceL hm_pos hΩ Γ₁ Γ₃b v) (normalTraceL hm_pos hΩ Γ₁ Γ₃b u),
      (Lp.coeFn_le _ _).mpr hv_b, Lp.coeFn_zero ℝ 2 (μΓ.restrict Γ₃b)]
      with y hnw hsub_b hv_le hz0
    refine ⟨?_, hv_le.trans_eq (hz0.trans (Pi.zero_apply y))⟩
    exact hnw.symm.trans
      ((congrArg (fun f : L2GammaReal Ω Γ₃b ↦ f y)
          (ContinuousLinearMap.map_sub (normalTraceL hm_pos hΩ Γ₁ Γ₃b) v u)).trans hsub_b)
  refine (Filter.Eventually.and hI3b_1 hI3b_2).mono fun y h ↦ ?_
  let hστ := h.1.1.1
  let hσν := h.1.1.2.1
  let hσνu := h.1.1.2.2
  let hg_y := h.1.2
  let hnw_eq := h.2.1
  let hv_nonpos := h.2.2
  let s_n : ℝ := normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y)
  let tc_b : EuclideanSpace ℝ (Fin m) :=
    tangentialComp (euclideanOuterNormal (Ω : Set _) y) (contactTraceL hm_pos hΩ Γ₁ Γ₃b w y)
  have hg_eq : ⟪h1SymmTraction hm_pos hΩ σ y,
      WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ =
      s_n * normalTraceL hm_pos hΩ Γ₁ Γ₃b v y :=
    calc ⟪h1SymmTraction hm_pos hΩ σ y,
          WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ =
        s_n * normalComp (euclideanOuterNormal (Ω : Set _) y)
          (contactTraceL hm_pos hΩ Γ₁ Γ₃b w y) +
        ⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y),
          tc_b⟫_ℝ := hg_y
      _ = s_n * (normalTraceL hm_pos hΩ Γ₁ Γ₃b v y - normalTraceL hm_pos hΩ Γ₁ Γ₃b u y) +
        ⟪(0 : EuclideanSpace ℝ (Fin m)), tc_b⟫_ℝ :=
        congrArg₂ (· + ·) (congrArg (HMul.hMul s_n) hnw_eq)
          (congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ ⟪z, tc_b⟫_ℝ) hστ)
      _ = s_n * normalTraceL hm_pos hΩ Γ₁ Γ₃b v y -
        s_n * normalTraceL hm_pos hΩ Γ₁ Γ₃b u y + 0 :=
        congrArg₂ (· + ·) (mul_sub s_n _ _) (inner_zero_left tc_b)
      _ = s_n * normalTraceL hm_pos hΩ Γ₁ Γ₃b v y :=
        (congrArg₂ (· + ·) ((congrArg (fun r : ℝ ↦ s_n * normalTraceL hm_pos hΩ Γ₁ Γ₃b v y - r)
          hσνu).trans (sub_zero _)) rfl).trans (add_zero _)
  exact (mul_nonneg_of_nonpos_of_nonpos hσν hv_nonpos).trans_eq hg_eq.symm

private lemma integral_contact_clarke_le (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₃a : Set (EuclideanSpace ℝ (Fin m))}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    {σ : Fin m → Fin m → W1p volume Ω 2}
    {u v : MixedDirichletH1Vec hm_pos hΩ Γ₁}
    (hu_ν_a : normalTraceL hm_pos hΩ Γ₁ Γ₃a u = 0)
    (hv_ν_a : normalTraceL hm_pos hΩ Γ₁ Γ₃a v = 0)
    (hsub_a : ∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₃a,
      -(innerSL ℝ) (tangentialComp (euclideanOuterNormal (Ω : Set _) y)
          (h1SymmTraction hm_pos hΩ σ y)) ∈
        clarkeSubdiff (j y) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u y))
    (hg_int : Integrable (fun y ↦ ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦
          frontierTraceEuclidL hm_pos hΩ ((v - u).1 i) y)⟫_ℝ)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    -(∫ y in Γ₃a, ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦
          frontierTraceEuclidL hm_pos hΩ ((v - u).1 i) y)⟫_ℝ
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤
      ∫ y in Γ₃a, clarkeDirDeriv (j y) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u y)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) y)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  let μΓ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let w : MixedDirichletH1Vec hm_pos hΩ Γ₁ := v - u
  rw [← integral_neg]
  refine integral_mono_ae hg_int.integrableOn.neg
    (integrable_clarkeDirDeriv_tangential hm_pos h3 u w) ?_
  have hnw_zero : normalTraceL hm_pos hΩ Γ₁ Γ₃a w = 0 :=
    (ContinuousLinearMap.map_sub (normalTraceL hm_pos hΩ Γ₁ Γ₃a) v u).trans
      ((congrArg₂ (· - ·) hv_ν_a hu_ν_a).trans (sub_zero 0))
  have hnw_ae : normalTraceL hm_pos hΩ Γ₁ Γ₃a w =ᵐ[μΓ.restrict Γ₃a] 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mp hnw_zero
  filter_upwards [hsub_a, contactTraceL_apply_ae hm_pos hΩ Γ₁ Γ₃a w,
    normalTraceL_apply_ae hm_pos hΩ Γ₁ Γ₃a w, tangentialTraceL_apply_ae hm_pos hΩ Γ₁ Γ₃a w,
    hnw_ae] with y hsub hyw hnw htw hnw0
  have hw_eq : WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y) =
      contactTraceL hm_pos hΩ Γ₁ Γ₃a w y := PiLp.ext fun i ↦ (hyw i).symm
  have hg_y : ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ =
      normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
        normalComp (euclideanOuterNormal (Ω : Set _) y) (contactTraceL hm_pos hΩ Γ₁ Γ₃a w y) +
      ⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y),
        tangentialComp (euclideanOuterNormal (Ω : Set _) y)
          (contactTraceL hm_pos hΩ Γ₁ Γ₃a w y)⟫_ℝ :=
    (congrArg (inner ℝ (h1SymmTraction hm_pos hΩ σ y)) hw_eq).trans
      (inner_eq_normalComp_mul_add_inner_tangentialComp_euclideanOuterNormal
        (Ω : Set _) y (h1SymmTraction hm_pos hΩ σ y) (contactTraceL hm_pos hΩ Γ₁ Γ₃a w y))
  let tu : EuclideanSpace ℝ (Fin m) := tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u y
  let tw : EuclideanSpace ℝ (Fin m) := tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w y
  let tc : EuclideanSpace ℝ (Fin m) :=
    tangentialComp (euclideanOuterNormal (Ω : Set _) y) (contactTraceL hm_pos hΩ Γ₁ Γ₃a w y)
  have hnc : normalComp (euclideanOuterNormal (Ω : Set _) y)
      (contactTraceL hm_pos hΩ Γ₁ Γ₃a w y) = 0 :=
    hnw.symm.trans (hnw0.trans (Pi.zero_apply y))
  have hg_y' : ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ =
      normalComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y) *
        normalComp (euclideanOuterNormal (Ω : Set _) y) (contactTraceL hm_pos hΩ Γ₁ Γ₃a w y) +
      ⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y),
        tc⟫_ℝ := hg_y
  have hneg_g : -⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ =
      -⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y) (h1SymmTraction hm_pos hΩ σ y),
        tc⟫_ℝ := by
    rw [hg_y', hnc, mul_zero, zero_add]
  have hcl' : -⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y)
      (h1SymmTraction hm_pos hΩ σ y), tc⟫_ℝ ≤ clarkeDirDeriv (j y) tu tw := by
    have hcl : -⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y)
        (h1SymmTraction hm_pos hΩ σ y), tw⟫_ℝ ≤ clarkeDirDeriv (j y) tu tw := by
      simpa [innerSL_apply_apply, real_inner_comm] using
        (TauCeti.mem_clarkeSubdiff_iff.mp hsub) tw
    exact (congrArg
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        -⟪tangentialComp (euclideanOuterNormal (Ω : Set _) y)
          (h1SymmTraction hm_pos hΩ σ y), z⟫_ℝ) htw.symm).trans_le hcl
  exact hneg_g.trans_le hcl'

private lemma setIntegral_traction_gamma1_eq_zero (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ : Set (EuclideanSpace ℝ (Fin m))}
    (σ : Fin m → Fin m → W1p volume Ω 2)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∫ y in Γ₁, ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) = 0 := by
  let μΓ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  refine integral_eq_zero_of_ae ?_
  have hw_tr : vecPartialBoundaryTraceL hm_pos hΩ Γ₁ (w : SobolevH1Vec Ω) = 0 :=
    (mem_mixedDirichletSubmodule_iff hm_pos hΩ Γ₁ (w : SobolevH1Vec Ω)).mp w.2
  have hcoord (i : Fin m) : frontierTraceEuclidL hm_pos hΩ (w.1 i) =ᵐ[μΓ.restrict Γ₁] 0 := by
    have hi : partialBoundaryTraceL hm_pos hΩ Γ₁ (w.1 i) = 0 := by
      simpa [vecPartialBoundaryTraceL_apply] using congrArg (fun z ↦ z i) hw_tr
    exact (partialBoundaryTraceL_ae_eq hm_pos hΩ Γ₁ (w.1 i)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hi)
  refine (ae_all_iff.mpr hcoord).mono fun y hy ↦ ?_
  have hw0 : (WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y) :
      EuclideanSpace ℝ (Fin m)) = 0 := PiLp.ext fun i ↦ hy i
  simp [hw0]

private lemma setIntegral_traction_gamma2_eq_inner (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin m))}
    {f₂ : L2GammaVec Ω Γ₂}
    {σ : Fin m → Fin m → W1p volume Ω 2}
    (hf₂_ae : ∀ᵐ y ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₂,
      h1SymmTraction hm_pos hΩ σ y = f₂ y)
    (w : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ∫ y in Γ₂, ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ w⟫_ℝ := by
  let μΓ₂ := (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))).restrict Γ₂
  have heq_int : ∫ y in Γ₂, ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      ∫ y, ⟪contactTraceL hm_pos hΩ Γ₁ Γ₂ w y, f₂ y⟫_ℝ ∂μΓ₂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂_ae, contactTraceL_apply_ae hm_pos hΩ Γ₁ Γ₂ w] with y hyf hyw
    have hw_eq : WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y) =
        contactTraceL hm_pos hΩ Γ₁ Γ₂ w y := PiLp.ext fun i ↦ (hyw i).symm
    rw [hw_eq, hyf, real_inner_comm]
  exact heq_int.trans ((L2.inner_def (𝕜 := ℝ) (contactTraceL hm_pos hΩ Γ₁ Γ₂ w) f₂).symm.trans
    (real_inner_comm _ _))

private lemma integrable_traction_pairing (hm_pos : 0 < m)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (σ : Fin m → Fin m → W1p volume Ω 2) (w : SobolevH1Vec Ω) :
    Integrable (fun y ↦ ⟪h1SymmTraction hm_pos hΩ σ y,
        WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w i) y)⟫_ℝ)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have htr_eq : frontierTraceEuclidL hm_pos hΩ = euclideanFrontierTraceL hΩ :=
    frontierTraceEuclidL_eq_euclideanFrontierTraceL hm_pos hΩ
  have hsum_int : Integrable (fun y ↦ ∑ i : Fin m, ∑ j : Fin m,
      euclideanFrontierTraceL hΩ (σ i j) y * euclideanFrontierTraceL hΩ (w i) y *
        euclideanOuterNormal (Ω : Set _) y j)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_euclideanFrontierTraceL_mul_outerNormal hΩ j (σ i j) (w i)
  refine hsum_int.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [PiLp.inner_apply, h1SymmTraction_def, htr_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_traction_eq_sum_parts {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (hpart : IsContactBoundaryPartition (Ω : Set _) Γ₁ Γ₂ Γ₃a Γ₃b)
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg_int : Integrable g (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))) :
    ∫ y, g y ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      (∫ y in Γ₁, g y ∂euclideanSurfaceMeasure (Ω : Set _)) +
        (∫ y in Γ₂, g y ∂euclideanSurfaceMeasure (Ω : Set _)) +
        (∫ y in Γ₃a, g y ∂euclideanSurfaceMeasure (Ω : Set _)) +
        (∫ y in Γ₃b, g y ∂euclideanSurfaceMeasure (Ω : Set _)) := by
  rcases isContactBoundaryPartition_iff.mp hpart with
    ⟨_, hΓ₂_m, hΓ₃a_m, hΓ₃b_m, hd12, hd13a, hd13b, hd23a, hd23b, hd3ab, hcover, _⟩
  let μΓ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have huni : ∫ y, g y ∂μΓ = ∫ y in Γ₁ ∪ Γ₂ ∪ Γ₃a ∪ Γ₃b, g y ∂μΓ := by
    rw [hcover]
    change ∫ y, g y ∂euclideanSurfaceMeasure (Ω : Set _) =
      ∫ y in frontier (Ω : Set _), g y ∂euclideanSurfaceMeasure (Ω : Set _)
    rw [euclideanSurfaceMeasure_def,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
  rw [huni, setIntegral_union (Disjoint.union_left (Disjoint.union_left hd13b hd23b) hd3ab)
      hΓ₃b_m hg_int.integrableOn hg_int.integrableOn,
    setIntegral_union (Disjoint.union_left hd13a hd23a) hΓ₃a_m
      hg_int.integrableOn hg_int.integrableOn,
    setIntegral_union hd12 hΓ₂_m hg_int.integrableOn hg_int.integrableOn]

/-- Derivation of variational formulation `(VarFor1)` from classical contact solution `(P)` via
`green_formula_h1Symm` (lines 1078–1108). -/
theorem isVarFor1Solution_of_isClassicalContactSolution (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    (hpart : IsContactBoundaryPartition (Ω : Set _) Γ₁ Γ₂ Γ₃a Γ₃b)
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁}
    {σ : Fin m → Fin m → W1p volume Ω 2}
    (hsol : IsClassicalContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ) :
    IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u (h1SymmToL2Symm σ) := by
  rw [isClassicalContactSolution_iff] at hsol
  rcases hsol with ⟨hσ_symm, hdiv, _, hf₂_ae, hu_ν_a, hsub_a, hcond_b, hu_ν_b⟩
  rw [isVarFor1Solution_iff]
  refine ⟨(mem_admissibleDispSet_iff hm_pos).mpr ⟨hu_ν_a, hu_ν_b⟩, fun v hv ↦ ?_⟩
  rw [mem_admissibleDispSet_iff] at hv
  let w : MixedDirichletH1Vec hm_pos hΩ Γ₁ := v - u
  let μvol := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let μΓ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
    ⟪h1SymmTraction hm_pos hΩ σ y,
      WithLp.toLp 2 (fun i : Fin m ↦ frontierTraceEuclidL hm_pos hΩ (w.1 i) y)⟫_ℝ
  have hg_int : Integrable g μΓ := integrable_traction_pairing hm_pos hΩ σ (w : SobolevH1Vec Ω)
  have hgreen := green_formula_h1Symm hm_pos hΩ σ hσ_symm (w : SobolevH1Vec Ω)
  have hdiv_w : ⟪f₀, piLp2EquivLpEuclid m μvol (sobolevH1VecValueL (w : SobolevH1Vec Ω))⟫_ℝ =
      -⟪h1SymmDiv σ, piLp2EquivLpEuclid m μvol (sobolevH1VecValueL (w : SobolevH1Vec Ω))⟫_ℝ := by
    rw [← hdiv, inner_neg_left]
  have hsplit := integral_traction_eq_sum_parts hpart hg_int
  have hI1 : ∫ y in Γ₁, g y ∂μΓ = 0 := setIntegral_traction_gamma1_eq_zero hm_pos σ w
  have hI2 : ∫ y in Γ₂, g y ∂μΓ = ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ w⟫_ℝ :=
    setIntegral_traction_gamma2_eq_inner hm_pos hf₂_ae w
  have hI3a : -(∫ y in Γ₃a, g y ∂μΓ) ≤
      ∫ y in Γ₃a, clarkeDirDeriv (j y) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u y)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w y) ∂μΓ :=
    integral_contact_clarke_le hm_pos h3 hu_ν_a hv.1 hsub_a hg_int
  have hI3b : -(∫ y in Γ₃b, g y ∂μΓ) ≤ 0 :=
    integral_contact_signorini_nonpos hm_pos hcond_b hv.2
  let a1 : ℝ := ⟪h1SymmToL2Symm σ, symmStrainToL2SymmL (w : SobolevH1Vec Ω)⟫_ℝ
  let a2 : ℝ := ⟪h1SymmDiv σ, piLp2EquivLpEuclid m μvol (sobolevH1VecValueL (w : SobolevH1Vec Ω))⟫_ℝ
  let a3 : ℝ := ⟪f₀, piLp2EquivLpEuclid m μvol (sobolevH1VecValueL (w : SobolevH1Vec Ω))⟫_ℝ
  let a4 : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ w⟫_ℝ
  let ig : ℝ := ∫ y, g y ∂μΓ
  let ig1 : ℝ := ∫ y in Γ₁, g y ∂μΓ
  let ig2 : ℝ := ∫ y in Γ₂, g y ∂μΓ
  let ig3a : ℝ := ∫ y in Γ₃a, g y ∂μΓ
  let ig3b : ℝ := ∫ y in Γ₃b, g y ∂μΓ
  let ij : ℝ := ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a w x) ∂μΓ
  change a1 + a2 = ig at hgreen
  change a3 = -a2 at hdiv_w
  change ig = ig1 + ig2 + ig3a + ig3b at hsplit
  change ig1 = 0 at hI1
  change ig2 = a4 at hI2
  change -ig3a ≤ ij at hI3a
  change -ig3b ≤ 0 at hI3b
  change a3 + a4 ≤ a1 + ij
  linarith only [hgreen, hdiv_w, hsplit, hI1, hI2, hI3a, hI3b]

/-- Any solution `(u, σ)` of `(VarFor1)` satisfies `σ ∈ Θ(u)` (line 1145). -/
theorem mem_contactAdmissibleStressSet_of_isVarFor1Solution (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω}
    (hvar : IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u σ) :
    σ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u := by
  rw [isVarFor1Solution_iff] at hvar
  rw [mem_contactAdmissibleStressSet_iff]
  intro w hw
  have h := hvar.2 (u + w) (add_mem_admissibleDispSet hm_pos hvar.1 hw)
  have hsub_coe : ((u + w : MixedDirichletH1Vec hm_pos hΩ Γ₁) : SobolevH1Vec Ω) -
      (u : SobolevH1Vec Ω) = (w : SobolevH1Vec Ω) := by
    rw [Submodule.coe_add, add_sub_cancel_left]
  have hsub_m : (u + w) - u = w := add_sub_cancel_left u w
  have e1 := congrArg (fun z : SobolevH1Vec Ω ↦
    ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL z)⟫_ℝ) hsub_coe
  have e2 := congrArg (fun z : MixedDirichletH1Vec hm_pos hΩ Γ₁ ↦
    ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ z⟫_ℝ) hsub_m
  have e3 := congrArg (fun z : SobolevH1Vec Ω ↦
    ⟪σ, symmStrainToL2SymmL z⟫_ℝ) hsub_coe
  have e4 := congrArg (fun z : MixedDirichletH1Vec hm_pos hΩ Γ₁ ↦
    ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a z x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) hsub_m
  linarith only [h, e1, e2, e3, e4]

/-- Bipotential stress estimate `\label{BipVarForm3}` for `μ ∈ Θ(u)` (line 1147). -/
theorem bipVarForm3_of_mem_contactAdmissibleStressSet (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} (hu : u ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
    {μ : L2OmegaSymm Ω}
    (hμ : μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u) :
    ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
        (sobolevH1VecValueL (u : SobolevH1Vec Ω))⟫_ℝ +
      ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ u⟫_ℝ ≤
    contactCouplingB hm_pos hΩ Γ₁ χ u μ +
      ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [mem_contactAdmissibleStressSet_iff] at hμ
  linarith only [hμ u hu, inner_le_contactCouplingB hm_pos hΩ Γ₁ h2 u μ]

/-- Bipotential energy lower bound `\label{BipVarForm4}` for a `(VarFor1)` solution
satisfying `B(u, σ) = ⟪σ, ε(u)⟫_ℝ` (line 1151). -/
theorem bipVarForm4_of_isVarFor1Solution (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω}
    (hvar : IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u σ)
    (hconst : contactCouplingB hm_pos hΩ Γ₁ χ u σ =
      ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ) :
    -(⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
        (sobolevH1VecValueL (u : SobolevH1Vec Ω))⟫_ℝ +
      ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ u⟫_ℝ) ≤
    -contactCouplingB hm_pos hΩ Γ₁ χ u σ +
      ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [isVarFor1Solution_iff] at hvar
  have h0 := hvar.2 0 (zero_mem_admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b)
  simp only [Submodule.coe_zero, zero_sub, map_neg, inner_neg_right] at h0
  have hneg_tr : tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) =
      -tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u := ContinuousLinearMap.map_neg _ u
  rw [hneg_tr]
  linarith only [h0, hconst]

/-- Bipotential stress comparison `\label{BipVarForm5}` (line 1155). -/
theorem bipVarForm5_of_isVarFor1Solution (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω}
    (hvar : IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u σ)
    (hconst : contactCouplingB hm_pos hΩ Γ₁ χ u σ = ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ)
    {μ : L2OmegaSymm Ω}
    (hμ : μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u) :
    -(∫ x in Γ₃a, (clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x) +
        clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) x))
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤
    contactCouplingB hm_pos hΩ Γ₁ χ u μ - contactCouplingB hm_pos hΩ Γ₁ χ u σ := by
  have hu := (isVarFor1Solution_iff hm_pos).mp hvar |>.1
  have h3' := bipVarForm3_of_mem_contactAdmissibleStressSet hm_pos h2 hu hμ
  have h4' := bipVarForm4_of_isVarFor1Solution hm_pos hvar hconst
  rw [integral_add (integrable_clarkeDirDeriv_tangential hm_pos h3 u u)
    (integrable_clarkeDirDeriv_tangential hm_pos h3 u (-u))]
  linarith only [h3', h4']

private lemma inner_piLp2_sobolevH1VecValueL_sub
    (f₀ : L2OmegaVec Ω) (v u : SobolevH1Vec Ω) :
    ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
        (sobolevH1VecValueL (v - u))⟫_ℝ =
      ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
          (sobolevH1VecValueL v)⟫_ℝ -
        ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
          (sobolevH1VecValueL u)⟫_ℝ := by
  let μvol := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have h1 : sobolevH1VecValueL (v - u) = sobolevH1VecValueL v - sobolevH1VecValueL u :=
    ContinuousLinearMap.map_sub sobolevH1VecValueL v u
  have h2 : piLp2EquivLpEuclid m μvol (sobolevH1VecValueL v - sobolevH1VecValueL u) =
      piLp2EquivLpEuclid m μvol (sobolevH1VecValueL v) -
        piLp2EquivLpEuclid m μvol (sobolevH1VecValueL u) :=
    map_sub (piLp2EquivLpEuclid m μvol) _ _
  exact (congrArg (inner ℝ f₀) ((congrArg (piLp2EquivLpEuclid m μvol) h1).trans h2)).trans
    (inner_sub_right _ _ _)

private lemma inner_symmStrainToL2SymmL_sub (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ : Set (EuclideanSpace ℝ (Fin m))}
    (σ : L2OmegaSymm Ω) (v u : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ⟪σ, symmStrainToL2SymmL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ =
      ⟪σ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ -
        ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ :=
  (congrArg (inner ℝ σ)
    (ContinuousLinearMap.map_sub symmStrainToL2SymmL
      (v : SobolevH1Vec Ω) (u : SobolevH1Vec Ω))).trans
    (inner_sub_right _ _ _)

/-- Derivation of `σ ∈ Θ(u)` and `(BipVarForm)` from `(VarFor1)` (lines 1145–1170). -/
theorem mem_contactAdmissibleStressSet_and_isWeakContactSolution_of_isVarFor1Solution
    (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω}
    (hvar : IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u σ)
    (hconst : contactCouplingB hm_pos hΩ Γ₁ χ u σ = ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ)
    (hsym : ∫ x in Γ₃a, (clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x) +
        clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) x))
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) ≤ 0) :
    σ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u ∧
      IsWeakContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ := by
  have hσ := mem_contactAdmissibleStressSet_of_isVarFor1Solution hm_pos hvar
  have hvar' := (isVarFor1Solution_iff hm_pos).mp hvar
  rw [isWeakContactSolution_iff]
  refine ⟨hσ, hvar'.1, hσ, fun v hv ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hv' := hvar'.2 v hv
    have hv1 := inner_piLp2_sobolevH1VecValueL_sub f₀ (v : SobolevH1Vec Ω) (u : SobolevH1Vec Ω)
    have hv2 := inner_symmStrainToL2SymmL_sub hm_pos σ v u
    have hb := inner_le_contactCouplingB hm_pos hΩ Γ₁ h2 v σ
    let av : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL (v : SobolevH1Vec Ω))⟫_ℝ
    let au : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL (u : SobolevH1Vec Ω))⟫_ℝ
    let avu : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ
    let bvu : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ
    let sv : ℝ := ⟪σ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ
    let su : ℝ := ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ
    let svu : ℝ := ⟪σ, symmStrainToL2SymmL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ
    let Bv : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ v σ
    let Bu : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u σ
    let Jvu : ℝ := ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
      (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
    change avu + bvu ≤ svu + Jvu at hv'
    change avu = av - au at hv1
    change svu = sv - su at hv2
    change Bu = su at hconst
    change sv ≤ Bv at hb
    change avu + bvu ≤ Bv - Bu + Jvu
    linarith only [hv', hv1, hv2, hconst, hb]
  · linarith only [hsym, bipVarForm5_of_isVarFor1Solution hm_pos h2 h3 hvar hconst hμ]

/-- Bipotential difference lower bound `B(v, σ) - B(u, σ) ≥ ⟪σ, ε(v - u)⟫_ℝ` when
`B(u, σ) = ⟪σ, ε(u)⟫_ℝ` (displayed equation on line 1173 of `ERVHIS.tex`). -/
theorem sub_contactCouplingB_ge_inner_of_eq_inner (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    (Γ₁ : Set (EuclideanSpace ℝ (Fin m)))
    {χ : SymmMat m → ℝ} (h2 : CondH2 χ)
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω}
    (hconst : contactCouplingB hm_pos hΩ Γ₁ χ u σ = ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ)
    (v : MixedDirichletH1Vec hm_pos hΩ Γ₁) :
    ⟪σ, symmStrainToL2SymmL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ ≤
      contactCouplingB hm_pos hΩ Γ₁ χ v σ - contactCouplingB hm_pos hΩ Γ₁ χ u σ := by
  have hv2 := inner_symmStrainToL2SymmL_sub hm_pos σ v u
  have hb := inner_le_contactCouplingB hm_pos hΩ Γ₁ h2 v σ
  linarith only [hv2, hb, hconst]

/-- Every weak solution of `(BipVarForm)` automatically satisfies `(BipVarForm5)`
(lines 1175–1178 of `ERVHIS.tex`). -/
theorem bipVarForm5_of_isWeakContactSolution (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ}
    {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (h3 : CondH3 (Ω : Set _) Γ₃a j)
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω}
    (hw : IsWeakContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ)
    {μ : L2OmegaSymm Ω}
    (hμ : μ ∈ contactAdmissibleStressSet hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u) :
    -(∫ x in Γ₃a, (clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x) +
        clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
          (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) x))
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤
    contactCouplingB hm_pos hΩ Γ₁ χ u μ - contactCouplingB hm_pos hΩ Γ₁ χ u σ := by
  rw [isWeakContactSolution_iff] at hw
  have hnonneg : 0 ≤ ∫ x in Γ₃a, (clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x) +
      clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
        (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (-u) x))
    ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
    integral_nonneg_of_ae (ae_zero_le_clarkeDirDeriv_add_neg_tangential hm_pos h3 u)
  linarith only [hnonneg, hw.2.2.2 μ hμ]

/-- Under subdifferential equality `B(v, σ) ≤ ⟪σ, ε(v)⟫_ℝ` on `admissibleDispSet`, every weak
solution of `(BipVarForm)` with `B(u, σ) = ⟪σ, ε(u)⟫_ℝ` solves `(VarFor1)` (line 1171). -/
theorem isVarFor1Solution_of_isWeakContactSolution_of_le_inner (hm_pos : 0 < m)
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))}
    {Γ₁ Γ₂ Γ₃a Γ₃b : Set (EuclideanSpace ℝ (Fin m))}
    {f₀ : L2OmegaVec Ω} {f₂ : L2GammaVec Ω Γ₂}
    {χ : SymmMat m → ℝ} {j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {u : MixedDirichletH1Vec hm_pos hΩ Γ₁} {σ : L2OmegaSymm Ω}
    (hw : IsWeakContactSolution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ χ j u σ)
    (hconst : contactCouplingB hm_pos hΩ Γ₁ χ u σ = ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ)
    (hle : ∀ v ∈ admissibleDispSet hm_pos hΩ Γ₁ Γ₃a Γ₃b,
      contactCouplingB hm_pos hΩ Γ₁ χ v σ ≤ ⟪σ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ) :
    IsVarFor1Solution hm_pos hΩ Γ₁ Γ₂ Γ₃a Γ₃b f₀ f₂ j u σ := by
  rw [isWeakContactSolution_iff] at hw
  rw [isVarFor1Solution_iff]
  refine ⟨hw.1, fun v hv ↦ ?_⟩
  have hv' := hw.2.2.1 v hv
  have hv2 := inner_symmStrainToL2SymmL_sub hm_pos σ v u
  have hbv := hle v hv
  let avu : ℝ := ⟪f₀, piLp2EquivLpEuclid m (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (sobolevH1VecValueL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω)))⟫_ℝ
  let bvu : ℝ := ⟪f₂, contactTraceL hm_pos hΩ Γ₁ Γ₂ (v - u)⟫_ℝ
  let sv : ℝ := ⟪σ, symmStrainToL2SymmL (v : SobolevH1Vec Ω)⟫_ℝ
  let su : ℝ := ⟪σ, symmStrainToL2SymmL (u : SobolevH1Vec Ω)⟫_ℝ
  let svu : ℝ := ⟪σ, symmStrainToL2SymmL ((v : SobolevH1Vec Ω) - (u : SobolevH1Vec Ω))⟫_ℝ
  let Bv : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ v σ
  let Bu : ℝ := contactCouplingB hm_pos hΩ Γ₁ χ u σ
  let Jvu : ℝ := ∫ x in Γ₃a, clarkeDirDeriv (j x) (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a u x)
    (tangentialTraceL hm_pos hΩ Γ₁ Γ₃a (v - u) x)
    ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  change avu + bvu ≤ Bv - Bu + Jvu at hv'
  change svu = sv - su at hv2
  change Bu = su at hconst
  change Bv ≤ sv at hbv
  change avu + bvu ≤ svu + Jvu
  linarith only [hv', hv2, hconst, hbv]

end HypothesesAndFormulations

end Papers.arxiv_2207_07076
