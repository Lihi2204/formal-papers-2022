module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Qing, Henry B. Moss, Tom Dhaene,
   Ivo Couckuyt, "$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for
   Multi-Objective Bayesian Optimization", arXiv:2204.05411 (v1),
   https://arxiv.org/abs/2204.05411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Linear.Scalarization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Data.Finset.Sort

/-!
# Shared Definitions for `arxiv-2204.05411` ($\{\text{PF}\}^2$ES)

Core mathematical definitions and basic API for the paper
*$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for Multi-Objective
Bayesian Optimization* (`arXiv:2204.05411v1`), built on canonical `Mathlib` and `PaperLib`
carriers (`Multiobjective.maxParetoSet`, `ProbabilityTheory.gaussianReal`,
`ProbabilityTheory.cdf`, `Real.sigmoid`, `MeasureTheory.Measure.pi`).

## Main declarations

- `feasibleSet`, `feasibleParetoSet`, `feasibleParetoFront`, `IsParetoFront` (Section 2.1, Eq. 1)
- `gpPosteriorMean`, `gpPosteriorVar` (Section 2.2, Eq. 2)
- `unconstrainedDomRegion`, `unconstrainedNonDomRegion`, `feasibleNonDomRegion`,
  `feasibleDomRegion` (Section 3.1, Fig. 1)
- `pf2esIntegrand`, `pf2esExact`, `pf2esExactENNReal`, `pf2esEmpirical`, `genericMooAcq`, `mopi`,
  `pof` (Section 3.1, Eq. 6, Eq. 8, Appendix A Eq. 15)
- `standardNormalCDF`, `indepGaussianMeasure`, `AxisBox`, `axisBoxSet`, `axisBoxClosedSet`
  (Section 4, Eq. 7–9)
- `shiftFront`, `heuristicShift`, `sortedCoords`, `maxSpacingShift`
  (Section 4, Eq. 10, Appendix D Prop. 1)
- `batchNonDomRegion`, `batchDomRegion`, `sigmoidBoxRelax`, `qPf2esMCUtility`, `qPf2esApprox`
  (Section 4.1, Eq. 11–12, Appendix C Eq. 16–20)

## Source correspondence

Formalized from `sample_paper.tex` (`arXiv:2204.05411v1`):
- Section 2.1 Eq. (1), Section 2.2 Eq. (2), Section 3.1 Eq. (5)–(6),
  Section 4 Eq. (7)–(10), Section 4.1 Eq. (11)–(12), Appendix A Eq. (15), Appendix C Eq. (16)–(21),
  Appendix D.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05411

open MeasureTheory ProbabilityTheory Set PaperLib
open scoped NNReal ENNReal BigOperators

/-! ### Section 2.1: Constrained Multi-Objective Optimization & Pareto Frontiers -/

/-- The feasible subset of a design space `X` under `C` unknown constraints `g x c ≥ 0`
(Section 2.1, Eq. 1). -/
def feasibleSet {D : Type*} {C : ℕ} (X : Set D) (g : D → Fin C → ℝ) : Set D :=
  {x ∈ X | ∀ c : Fin C, 0 ≤ g x c}

theorem feasibleSet_def {D : Type*} {C : ℕ} (X : Set D) (g : D → Fin C → ℝ) :
    feasibleSet X g = {x ∈ X | ∀ c : Fin C, 0 ≤ g x c} := by rfl

@[simp]
theorem mem_feasibleSet_iff {D : Type*} {C : ℕ} {X : Set D} {g : D → Fin C → ℝ} {x : D} :
    x ∈ feasibleSet X g ↔ x ∈ X ∧ ∀ c : Fin C, 0 ≤ g x c := by
  rw [feasibleSet_def]; rfl

theorem feasibleSet_subset {D : Type*} {C : ℕ} (X : Set D) (g : D → Fin C → ℝ) :
    feasibleSet X g ⊆ X := fun _ hx ↦ (mem_feasibleSet_iff.mp hx).1

@[simp]
theorem feasibleSet_zero {D : Type*} (X : Set D) (g : D → Fin 0 → ℝ) :
    feasibleSet X g = X := by
  ext x
  simp

/-- The feasible Pareto set of a maximization problem `(f, g)` on `X`, defined directly via
`Multiobjective.maxParetoSet` (Section 2.1, Eq. 1). -/
def feasibleParetoSet {D : Type*} {M C : ℕ} (X : Set D) (f : D → Fin M → ℝ)
    (g : D → Fin C → ℝ) : Set D :=
  Multiobjective.maxParetoSet (feasibleSet X g) f

theorem feasibleParetoSet_def {D : Type*} {M C : ℕ} (X : Set D) (f : D → Fin M → ℝ)
    (g : D → Fin C → ℝ) :
    feasibleParetoSet X f g = Multiobjective.maxParetoSet (feasibleSet X g) f := by rfl

@[simp]
theorem mem_feasibleParetoSet_iff {D : Type*} {M C : ℕ} {X : Set D} {f : D → Fin M → ℝ}
    {g : D → Fin C → ℝ} {x : D} :
    x ∈ feasibleParetoSet X f g ↔ Multiobjective.IsMaxEfficient (feasibleSet X g) f x := by
  rw [feasibleParetoSet_def, Multiobjective.mem_maxParetoSet_iff]

/-- The feasible Pareto frontier `ℱ = f '' x_ℱ` in objective space `ℝ^M` (Section 2.1). -/
def feasibleParetoFront {D : Type*} {M C : ℕ} (X : Set D) (f : D → Fin M → ℝ)
    (g : D → Fin C → ℝ) : Set (Fin M → ℝ) :=
  f '' feasibleParetoSet X f g

theorem feasibleParetoFront_def {D : Type*} {M C : ℕ} (X : Set D) (f : D → Fin M → ℝ)
    (g : D → Fin C → ℝ) :
    feasibleParetoFront X f g = f '' feasibleParetoSet X f g := by rfl

@[simp]
theorem mem_feasibleParetoFront_iff {D : Type*} {M C : ℕ} {X : Set D} {f : D → Fin M → ℝ}
    {g : D → Fin C → ℝ} {y : Fin M → ℝ} :
    y ∈ feasibleParetoFront X f g ↔
      ∃ x ∈ feasibleParetoSet X f g, f x = y := by
  rw [feasibleParetoFront_def]; rfl

/-- A set `F ⊆ ℝ^M` is a Pareto frontier (pairwise non-dominated antichain under coordinatewise
dominance `≤`). -/
def IsParetoFront {M : ℕ} (F : Set (Fin M → ℝ)) : Prop :=
  ∀ y ∈ F, ∀ y' ∈ F, ¬ y < y'

theorem isParetoFront_def {M : ℕ} (F : Set (Fin M → ℝ)) :
    IsParetoFront F = ∀ y ∈ F, ∀ y' ∈ F, ¬ y < y' := by rfl

@[simp]
theorem isParetoFront_iff {M : ℕ} {F : Set (Fin M → ℝ)} :
    IsParetoFront F ↔ ∀ y ∈ F, ∀ y' ∈ F, ¬ y < y' := by
  rw [isParetoFront_def]

theorem isParetoFront_eq_of_le {M : ℕ} {F : Set (Fin M → ℝ)} (hF : IsParetoFront F)
    {y y' : Fin M → ℝ} (hy : y ∈ F) (hy' : y' ∈ F) (hle : y ≤ y') : y = y' := by
  by_contra hne
  exact (isParetoFront_iff.mp hF) y hy y' hy' (lt_of_le_of_ne hle hne)

theorem isParetoFront_feasibleParetoFront {D : Type*} {M C : ℕ} (X : Set D) (f : D → Fin M → ℝ)
    (g : D → Fin C → ℝ) :
    IsParetoFront (feasibleParetoFront X f g) := by
  rw [isParetoFront_iff]
  rintro y hy y' hy'
  rw [mem_feasibleParetoFront_iff] at hy hy'
  rcases hy with ⟨x, hx, rfl⟩
  rcases hy' with ⟨x', hx', rfl⟩
  rw [mem_feasibleParetoSet_iff] at hx hx'
  exact hx.not_lt hx'.mem

theorem isParetoFront_subset {M : ℕ} {F₁ F₂ : Set (Fin M → ℝ)} (hsub : F₁ ⊆ F₂)
    (hF₂ : IsParetoFront F₂) : IsParetoFront F₁ :=
  isParetoFront_iff.mpr fun _ hy _ hy' ↦ (isParetoFront_iff.mp hF₂) _ (hsub hy) _ (hsub hy')

/-! ### Section 2.2: Gaussian Process Posterior Formulas -/

/-- Gaussian Process posterior mean `m(x | D) = k(x)ᵀ K⁻¹ H` (Section 2.2, Eq. 2). -/
noncomputable def gpPosteriorMean {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (kx H : Fin N → ℝ) : ℝ :=
  dotProduct kx (K⁻¹.mulVec H)

theorem gpPosteriorMean_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (kx H : Fin N → ℝ) :
    gpPosteriorMean K kx H = dotProduct kx (K⁻¹.mulVec H) := by rfl

/-- Gaussian Process posterior variance `V(x | D) = k(x, x) - k(x)ᵀ K⁻¹ k(x)`
(Section 2.2, Eq. 2). -/
noncomputable def gpPosteriorVar {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (kxx : ℝ) (kx : Fin N → ℝ) : ℝ :=
  kxx - dotProduct kx (K⁻¹.mulVec kx)

theorem gpPosteriorVar_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (kxx : ℝ) (kx : Fin N → ℝ) :
    gpPosteriorVar K kxx kx = kxx - dotProduct kx (K⁻¹.mulVec kx) := by rfl

/-! ### Section 3.1: Dominated and Non-Dominated Regions -/

/-- Dominated region `Ā(ℱ) = {y ∈ ℝ^M | ∃ f ∈ ℱ, y ≤ f}` in objective space
(Section 3.1 & Section 4, L335). -/
def unconstrainedDomRegion {M : ℕ} (F : Set (Fin M → ℝ)) : Set (Fin M → ℝ) :=
  {y | ∃ f ∈ F, y ≤ f}

theorem unconstrainedDomRegion_def {M : ℕ} (F : Set (Fin M → ℝ)) :
    unconstrainedDomRegion F = {y | ∃ f ∈ F, y ≤ f} := by rfl

@[simp]
theorem mem_unconstrainedDomRegion_iff {M : ℕ} {F : Set (Fin M → ℝ)} {y : Fin M → ℝ} :
    y ∈ unconstrainedDomRegion F ↔ ∃ f ∈ F, y ≤ f := by
  rw [unconstrainedDomRegion_def]; rfl

/-- Non-dominated region `A(ℱ) = (Ā(ℱ))ᶜ = {y ∈ ℝ^M | ∀ f ∈ ℱ, ¬ y ≤ f}` in objective space
(Section 3.1, Fig. 1a & Section 4, L335). -/
def unconstrainedNonDomRegion {M : ℕ} (F : Set (Fin M → ℝ)) : Set (Fin M → ℝ) :=
  (unconstrainedDomRegion F)ᶜ

theorem unconstrainedNonDomRegion_def {M : ℕ} (F : Set (Fin M → ℝ)) :
    unconstrainedNonDomRegion F = (unconstrainedDomRegion F)ᶜ := by rfl

@[simp]
theorem mem_unconstrainedNonDomRegion_iff {M : ℕ} {F : Set (Fin M → ℝ)} {y : Fin M → ℝ} :
    y ∈ unconstrainedNonDomRegion F ↔ ∀ f ∈ F, ¬ y ≤ f := by
  simp [unconstrainedNonDomRegion_def]

@[simp]
theorem compl_unconstrainedNonDomRegion {M : ℕ} (F : Set (Fin M → ℝ)) :
    (unconstrainedNonDomRegion F)ᶜ = unconstrainedDomRegion F := by
  rw [unconstrainedNonDomRegion_def, compl_compl]

theorem unconstrainedNonDomRegion_anti {M : ℕ} {F₁ F₂ : Set (Fin M → ℝ)} (h : F₁ ⊆ F₂) :
    unconstrainedNonDomRegion F₂ ⊆ unconstrainedNonDomRegion F₁ := by
  intro y hy
  rw [mem_unconstrainedNonDomRegion_iff] at hy ⊢
  exact fun f hf ↦ hy f (h hf)

/-- Strict non-dominated region `{y ∈ ℝ^M | ∀ f ∈ ℱ, ¬ y < f}` (Section 3.1, L256). -/
def strictNonDomRegion {M : ℕ} (F : Set (Fin M → ℝ)) : Set (Fin M → ℝ) :=
  {y | ∀ f ∈ F, ¬ y < f}

theorem strictNonDomRegion_def {M : ℕ} (F : Set (Fin M → ℝ)) :
    strictNonDomRegion F = {y | ∀ f ∈ F, ¬ y < f} := by rfl

@[simp]
theorem mem_strictNonDomRegion_iff {M : ℕ} {F : Set (Fin M → ℝ)} {y : Fin M → ℝ} :
    y ∈ strictNonDomRegion F ↔ ∀ f ∈ F, ¬ y < f := by
  rw [strictNonDomRegion_def]; rfl

theorem unconstrainedNonDomRegion_subset_strictNonDomRegion {M : ℕ} (F : Set (Fin M → ℝ)) :
    unconstrainedNonDomRegion F ⊆ strictNonDomRegion F := by
  intro y hy
  rw [mem_unconstrainedNonDomRegion_iff] at hy
  rw [mem_strictNonDomRegion_iff]
  exact fun f hf hlt ↦ hy f hf (le_of_lt hlt)

/-- Feasible non-dominated region in joint objective-constraint output space
`ℝ^M × ℝ^C`: `{(y, g) | y ∈ A(ℱ) ∧ g ≥ 0}` (Section 3.1, Fig. 1c). -/
def feasibleNonDomRegion {M C : ℕ} (F : Set (Fin M → ℝ)) :
    Set ((Fin M → ℝ) × (Fin C → ℝ)) :=
  unconstrainedNonDomRegion F ×ˢ {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c}

theorem feasibleNonDomRegion_def {M C : ℕ} (F : Set (Fin M → ℝ)) :
    feasibleNonDomRegion (C := C) F =
      unconstrainedNonDomRegion F ×ˢ {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c} := by rfl

@[simp]
theorem mem_feasibleNonDomRegion_iff {M C : ℕ} {F : Set (Fin M → ℝ)}
    {p : (Fin M → ℝ) × (Fin C → ℝ)} :
    p ∈ feasibleNonDomRegion F ↔
      (∀ f ∈ F, ¬ p.1 ≤ f) ∧ ∀ c : Fin C, 0 ≤ p.2 c := by
  simp [feasibleNonDomRegion_def]

/-- Complementary feasible-dominated / infeasible region `Ā(ℱ)` in `ℝ^M × ℝ^C`
(Section 3.1). -/
def feasibleDomRegion {M C : ℕ} (F : Set (Fin M → ℝ)) :
    Set ((Fin M → ℝ) × (Fin C → ℝ)) :=
  (feasibleNonDomRegion F)ᶜ

theorem feasibleDomRegion_def {M C : ℕ} (F : Set (Fin M → ℝ)) :
    feasibleDomRegion (C := C) F = (feasibleNonDomRegion F)ᶜ := by rfl

theorem feasibleNonDomRegion_union_feasibleDomRegion {M C : ℕ} (F : Set (Fin M → ℝ)) :
    feasibleNonDomRegion (C := C) F ∪ feasibleDomRegion F = Set.univ := by
  rw [feasibleDomRegion_def]
  exact Set.union_compl_self _

theorem feasibleNonDomRegion_anti {M C : ℕ} {F₁ F₂ : Set (Fin M → ℝ)} (h : F₁ ⊆ F₂) :
    feasibleNonDomRegion (C := C) F₂ ⊆ feasibleNonDomRegion F₁ := by
  intro p hp
  rw [feasibleNonDomRegion_def] at hp ⊢
  exact ⟨unconstrainedNonDomRegion_anti h hp.1, hp.2⟩

theorem measurableSet_unconstrainedDomRegion_finset {M : ℕ} (F : Finset (Fin M → ℝ)) :
    MeasurableSet (unconstrainedDomRegion (F : Set (Fin M → ℝ))) := by
  have heq : unconstrainedDomRegion (F : Set (Fin M → ℝ)) = ⋃ f ∈ F, Set.Iic f := by
    ext y; simp
  rw [heq]
  exact Finset.measurableSet_biUnion F (fun _ _ ↦ measurableSet_Iic)

theorem measurableSet_unconstrainedNonDomRegion_finset {M : ℕ} (F : Finset (Fin M → ℝ)) :
    MeasurableSet (unconstrainedNonDomRegion (F : Set (Fin M → ℝ))) := by
  rw [unconstrainedNonDomRegion_def]
  exact (measurableSet_unconstrainedDomRegion_finset F).compl

theorem measurableSet_feasibleNonDomRegion_finset {M C : ℕ} (F : Finset (Fin M → ℝ)) :
    MeasurableSet (feasibleNonDomRegion (C := C) (F : Set (Fin M → ℝ))) := by
  rw [feasibleNonDomRegion_def]
  refine (measurableSet_unconstrainedNonDomRegion_finset F).prod ?_
  have hfeas : {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c} = Set.Ici (0 : Fin C → ℝ) := by
    ext g; simp [Pi.le_def]
  rw [hfeas]
  exact measurableSet_Ici

/-! ### Section 3.1 & Appendix A: $\{\text{PF}\}^2$ES, MOPI, and Generic Acquisition Functions -/

/-- The scalar transformation `g(z) = -log(1 - z)` of $\{\text{PF}\}^2$ES (Eq. 6, Appendix A). -/
noncomputable def pf2esIntegrand (z : ℝ) : ℝ :=
  -Real.log (1 - z)

theorem pf2esIntegrand_def (z : ℝ) : pf2esIntegrand z = -Real.log (1 - z) := by rfl

@[simp]
theorem pf2esIntegrand_zero : pf2esIntegrand 0 = 0 := by
  simp [pf2esIntegrand_def]

theorem pf2esIntegrand_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ pf2esIntegrand z := by
  rw [pf2esIntegrand_def, neg_nonneg]
  exact Real.log_nonpos (by linarith) (by linarith)

theorem strictMonoOn_pf2esIntegrand : StrictMonoOn pf2esIntegrand (Set.Ico 0 1) := by
  intro a ha b hb hab
  rw [pf2esIntegrand_def, pf2esIntegrand_def, neg_lt_neg_iff]
  exact Real.log_lt_log (by linarith [hb.2]) (by linarith)

theorem pf2esIntegrand_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (hab : a ≤ b) :
    pf2esIntegrand a ≤ pf2esIntegrand b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (strictMonoOn_pf2esIntegrand ⟨ha, lt_of_lt_of_le hlt (le_of_lt hb)⟩
      ⟨le_trans ha hab, hb⟩ hlt)

/-- Exact $\{\text{PF}\}^2$ES acquisition value `-𝔼_ℱ [log(1 - Z_{A(ℱ)})]` (Section 3.1, Eq. 6). -/
noncomputable def pf2esExact {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    (μ : Measure ΩF) (ν : Measure H) (A : ΩF → Set H) : ℝ :=
  ∫ F, pf2esIntegrand (ν.real (A F)) ∂μ

theorem pf2esExact_def {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    (μ : Measure ΩF) (ν : Measure H) (A : ΩF → Set H) :
    pf2esExact μ ν A = ∫ F, pf2esIntegrand (ν.real (A F)) ∂μ := by rfl

/-- Extended-real (`ℝ≥0∞`) version of the exact $\{\text{PF}\}^2$ES lower bound
`∫⁻ F, ofReal (-log(1 - ν.real (A F))) ∂μ` matching `InformationTheory.mutualInfo : ℝ≥0∞`. -/
noncomputable def pf2esExactENNReal {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    (μ : Measure ΩF) (ν : Measure H) (A : ΩF → Set H) : ℝ≥0∞ :=
  ∫⁻ F, ENNReal.ofReal (pf2esIntegrand (ν.real (A F))) ∂μ

theorem pf2esExactENNReal_def {ΩF H : Type*} [MeasurableSpace ΩF] [MeasurableSpace H]
    (μ : Measure ΩF) (ν : Measure H) (A : ΩF → Set H) :
    pf2esExactENNReal μ ν A = ∫⁻ F, ENNReal.ofReal (pf2esIntegrand (ν.real (A F))) ∂μ := by rfl

/-- Monte Carlo empirical $\{\text{PF}\}^2$ES approximation
`-(1 / N) ∑_{i=1}^N log(1 - Z_i)` (Section 4, Eq. 8 & Eq. 10). -/
noncomputable def pf2esEmpirical {N : ℕ} (Z : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, pf2esIntegrand (Z i)

theorem pf2esEmpirical_def {N : ℕ} (Z : Fin N → ℝ) :
    pf2esEmpirical Z = (N : ℝ)⁻¹ * ∑ i : Fin N, pf2esIntegrand (Z i) := by rfl

@[simp]
theorem pf2esEmpirical_one (Z : Fin 1 → ℝ) :
    pf2esEmpirical Z = pf2esIntegrand (Z 0) := by
  simp [pf2esEmpirical_def]

/-- Generic MOO acquisition function formulation
`α_MOO = ∫_E g(∫_F ℓ(F, E) dP_F) dP_E` (Appendix A, Eq. 15). -/
noncomputable def genericMooAcq {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μE : Measure E) (μF : Measure F) (g : ℝ → ℝ) (ℓ : F → E → ℝ) : ℝ :=
  ∫ e, g (∫ f, ℓ f e ∂μF) ∂μE

theorem genericMooAcq_def {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μE : Measure E) (μF : Measure F) (g : ℝ → ℝ) (ℓ : F → E → ℝ) :
    genericMooAcq μE μF g ℓ = ∫ e, g (∫ f, ℓ f e ∂μF) ∂μE := by rfl

/-- Multi-Objective Probability of Improvement (MOPI) for a reference Pareto frontier `F`
(Section 3.1 & Appendix A). -/
noncomputable def mopi {M : ℕ} (μf : Measure (Fin M → ℝ)) (F : Set (Fin M → ℝ)) : ℝ :=
  μf.real (unconstrainedNonDomRegion F)

theorem mopi_def {M : ℕ} (μf : Measure (Fin M → ℝ)) (F : Set (Fin M → ℝ)) :
    mopi μf F = μf.real (unconstrainedNonDomRegion F) := by rfl

theorem mopi_nonneg {M : ℕ} (μf : Measure (Fin M → ℝ)) (F : Set (Fin M → ℝ)) :
    0 ≤ mopi μf F := by
  rw [mopi_def]
  exact measureReal_nonneg

theorem mopi_le_one {M : ℕ} (μf : Measure (Fin M → ℝ)) [IsProbabilityMeasure μf]
    (F : Set (Fin M → ℝ)) :
    mopi μf F ≤ 1 := by
  rw [mopi_def]
  exact measureReal_le_one

/-- Probability of Feasibility (PoF) `ℙ(g(x) ≥ 0)` for `C` constraints
(Section 3.1 & Appendix A). -/
noncomputable def pof {C : ℕ} (μg : Measure (Fin C → ℝ)) : ℝ :=
  μg.real {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c}

theorem pof_def {C : ℕ} (μg : Measure (Fin C → ℝ)) :
    pof μg = μg.real {g : Fin C → ℝ | ∀ c : Fin C, 0 ≤ g c} := by rfl

theorem pof_nonneg {C : ℕ} (μg : Measure (Fin C → ℝ)) :
    0 ≤ pof μg := by
  rw [pof_def]
  exact measureReal_nonneg

theorem pof_le_one {C : ℕ} (μg : Measure (Fin C → ℝ)) [IsProbabilityMeasure μg] :
    pof μg ≤ 1 := by
  rw [pof_def]
  exact measureReal_le_one

/-! ### Section 4: Independent Gaussian Surrogate, Boxes & Frontier Shifts -/

/-- Standard normal CDF `Φ(t) = ℙ_{Z ~ 𝒩(0, 1)}(Z ≤ t)` via `ProbabilityTheory.cdf`
and `ProbabilityTheory.gaussianReal 0 1` (Section 4, Eq. 9). -/
noncomputable def standardNormalCDF (t : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t

theorem standardNormalCDF_def (t : ℝ) :
    standardNormalCDF t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by rfl

/-- Independent Gaussian product posterior measure on `ℝ^K` with coordinate means `m` and
variances `v` (Section 2.2 & Section 4, Eq. 9). -/
noncomputable def indepGaussianMeasure {K : ℕ} (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    Measure (Fin K → ℝ) :=
  Measure.pi (fun k ↦ ProbabilityTheory.gaussianReal (m k) (v k))

theorem indepGaussianMeasure_def {K : ℕ} (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    indepGaussianMeasure m v =
      Measure.pi (fun k ↦ ProbabilityTheory.gaussianReal (m k) (v k)) := by rfl

instance instIsProbabilityMeasureIndepGaussianMeasure {K : ℕ}
    (m : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    IsProbabilityMeasure (indepGaussianMeasure m v) := by
  rw [indepGaussianMeasure_def]
  infer_instance

/-- An axis-aligned hyperrectangle (hypercube cell) in `ℝ^K` defined by coordinate lower and
upper bounds `(l_k, u_k)` (Section 4, Eq. 7 & Eq. 9). -/
@[ext]
structure AxisBox (K : ℕ) where
  /-- Coordinatewise lower bounds `A_{i_l}^k`. -/
  lower : Fin K → ℝ
  /-- Coordinatewise upper bounds `A_{i_u}^k`. -/
  upper : Fin K → ℝ

/-- Half-open axis-aligned hyperrectangle `∏_k (l_k, u_k]` associated with `b : AxisBox K`. -/
def axisBoxSet {K : ℕ} (b : AxisBox K) : Set (Fin K → ℝ) :=
  Set.univ.pi (fun k ↦ Set.Ioc (b.lower k) (b.upper k))

theorem axisBoxSet_def {K : ℕ} (b : AxisBox K) :
    axisBoxSet b = Set.univ.pi (fun k ↦ Set.Ioc (b.lower k) (b.upper k)) := by rfl

@[simp]
theorem mem_axisBoxSet_iff {K : ℕ} {b : AxisBox K} {y : Fin K → ℝ} :
    y ∈ axisBoxSet b ↔ ∀ k : Fin K, b.lower k < y k ∧ y k ≤ b.upper k := by
  simp [axisBoxSet_def]

/-- Closed axis-aligned hyperrectangle `∏_k [l_k, u_k]` associated with `b : AxisBox K`
(Section 4.1, Eq. 12 & Appendix C, Eq. 19). -/
def axisBoxClosedSet {K : ℕ} (b : AxisBox K) : Set (Fin K → ℝ) :=
  Set.univ.pi (fun k ↦ Set.Icc (b.lower k) (b.upper k))

theorem axisBoxClosedSet_def {K : ℕ} (b : AxisBox K) :
    axisBoxClosedSet b = Set.univ.pi (fun k ↦ Set.Icc (b.lower k) (b.upper k)) := by rfl

@[simp]
theorem mem_axisBoxClosedSet_iff {K : ℕ} {b : AxisBox K} {y : Fin K → ℝ} :
    y ∈ axisBoxClosedSet b ↔ ∀ k : Fin K, b.lower k ≤ y k ∧ y k ≤ b.upper k := by
  simp only [axisBoxClosedSet_def, Set.mem_univ_pi, Set.mem_Icc]

theorem measurableSet_axisBoxSet {K : ℕ} (b : AxisBox K) :
    MeasurableSet (axisBoxSet b) := by
  rw [axisBoxSet_def]
  exact MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)

theorem measurableSet_axisBoxClosedSet {K : ℕ} (b : AxisBox K) :
    MeasurableSet (axisBoxClosedSet b) := by
  rw [axisBoxClosedSet_def]
  exact MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

/-- Shifted finite Pareto frontier `F_ε = {f + ε | f ∈ F}` (Section 4, L391 & Appendix D). -/
noncomputable def shiftFront {M : ℕ} (F : Finset (Fin M → ℝ)) (ε : Fin M → ℝ) :
    Finset (Fin M → ℝ) :=
  let := Classical.decEq (Fin M → ℝ)
  F.image (fun f ↦ f + ε)

theorem shiftFront_def {M : ℕ} (F : Finset (Fin M → ℝ)) (ε : Fin M → ℝ) :
    shiftFront F ε =
      (let := Classical.decEq (Fin M → ℝ); F.image (fun f ↦ f + ε)) := by rfl

@[simp]
theorem mem_shiftFront_iff {M : ℕ} {F : Finset (Fin M → ℝ)} {ε y : Fin M → ℝ} :
    y ∈ shiftFront F ε ↔ ∃ f ∈ F, f + ε = y := by
  rw [shiftFront_def]
  let := Classical.decEq (Fin M → ℝ)
  exact Finset.mem_image

theorem card_shiftFront {M : ℕ} (F : Finset (Fin M → ℝ)) (ε : Fin M → ℝ) :
    (shiftFront F ε).card = F.card := by
  rw [shiftFront_def]
  let := Classical.decEq (Fin M → ℝ)
  exact Finset.card_image_of_injective F (add_left_injective ε)

theorem isParetoFront_shiftFront {M : ℕ} {F : Finset (Fin M → ℝ)} (ε : Fin M → ℝ)
    (hF : IsParetoFront (F : Set (Fin M → ℝ))) :
    IsParetoFront ((shiftFront F ε : Finset (Fin M → ℝ)) : Set (Fin M → ℝ)) := by
  rw [isParetoFront_iff] at hF ⊢
  intro y hy y' hy' hlt
  rw [Finset.mem_coe, mem_shiftFront_iff] at hy hy'
  rcases hy with ⟨f, hf, rfl⟩
  rcases hy' with ⟨f', hf', rfl⟩
  have hlt' : f < f' := by
    have hle : f ≤ f' := fun k ↦ by
      have hk := hlt.le k
      simp only [Pi.add_apply] at hk
      linarith
    have hne : f ≠ f' := fun h ↦ hlt.ne (by simp [h])
    exact lt_of_le_of_ne hle hne
  exact hF f (Finset.mem_coe.mpr hf) f' (Finset.mem_coe.mpr hf') hlt'

theorem unconstrainedNonDomRegion_shiftFront_anti {M : ℕ} (F : Finset (Fin M → ℝ))
    {ε₁ ε₂ : Fin M → ℝ} (hε : ε₁ ≤ ε₂) :
    unconstrainedNonDomRegion (shiftFront F ε₂ : Set (Fin M → ℝ)) ⊆
      unconstrainedNonDomRegion (shiftFront F ε₁ : Set (Fin M → ℝ)) := by
  intro y hy
  rw [mem_unconstrainedNonDomRegion_iff] at hy ⊢
  intro p hp hle
  rw [Finset.mem_coe, mem_shiftFront_iff] at hp
  rcases hp with ⟨f, hf, rfl⟩
  refine hy (f + ε₂) (Finset.mem_coe.mpr (mem_shiftFront_iff.mpr ⟨f, hf, rfl⟩)) ?_
  intro k
  exact le_trans (hle k) (add_le_add_right (hε k) (f k))

/-- Heuristic shift `ε_k = c · (max(F^k) - min(F^k))` (Section 4, L391 & Algorithm 1). -/
noncomputable def heuristicShift {M : ℕ} (F : Finset (Fin M → ℝ)) (hF : F.Nonempty)
    (c : ℝ) : Fin M → ℝ :=
  fun k ↦ c * (F.sup' hF (fun f ↦ f k) - F.inf' hF (fun f ↦ f k))

theorem heuristicShift_def {M : ℕ} (F : Finset (Fin M → ℝ)) (hF : F.Nonempty) (c : ℝ) :
    heuristicShift F hF c =
      fun k ↦ c * (F.sup' hF (fun f ↦ f k) - F.inf' hF (fun f ↦ f k)) := by rfl

theorem heuristicShift_nonneg {M : ℕ} (F : Finset (Fin M → ℝ)) (hF : F.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (k : Fin M) : 0 ≤ heuristicShift F hF c k := by
  rw [heuristicShift_def]
  refine mul_nonneg hc (sub_nonneg.mpr ?_)
  rcases hF with ⟨f, hf⟩
  exact le_trans (Finset.inf'_le (fun p ↦ p k) hf) (Finset.le_sup' (fun p ↦ p k) hf)

/-- The sorted list of `k`-th coordinates of a finite frontier `F`, ordered nondecreasingly
(`F^k_{ord}` in Appendix D, Proposition 1). -/
noncomputable def sortedCoords {M : ℕ} (F : Finset (Fin M → ℝ)) (k : Fin M) : List ℝ :=
  (F.val.map (fun f ↦ f k)).sort (· ≤ ·)

theorem sortedCoords_def {M : ℕ} (F : Finset (Fin M → ℝ)) (k : Fin M) :
    sortedCoords F k = (F.val.map (fun f ↦ f k)).sort (· ≤ ·) := by rfl

theorem length_sortedCoords {M : ℕ} (F : Finset (Fin M → ℝ)) (k : Fin M) :
    (sortedCoords F k).length = F.card := by
  rw [sortedCoords_def, Multiset.length_sort, Multiset.card_map, Finset.card_def]

/-- Maximum adjacent spacing `ε_k = max_{1 ≤ i ≤ |F|-1} (F^k_{ord, i+1} - F^k_{ord, i})`
for each coordinate `k` (Appendix D, Proposition 1 & Algorithm 2). Returns `0` if `|F| < 2`. -/
noncomputable def maxSpacingShift {M : ℕ} (F : Finset (Fin M → ℝ)) : Fin M → ℝ :=
  fun k ↦
    let L := sortedCoords F k
    if h : 0 < L.length - 1 then
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
        (fun i : Fin (L.length - 1) ↦
          L.get ⟨i.1 + 1, by omega⟩ - L.get ⟨i.1, by omega⟩)
    else 0

theorem maxSpacingShift_def {M : ℕ} (F : Finset (Fin M → ℝ)) (k : Fin M) :
    maxSpacingShift F k =
      let L := sortedCoords F k
      if h : 0 < L.length - 1 then
        Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
          (fun i : Fin (L.length - 1) ↦
            L.get ⟨i.1 + 1, by omega⟩ - L.get ⟨i.1, by omega⟩)
      else 0 := by rfl

/-! ### Section 4.1 & Appendix C: Batch Parallelization `q-{PF}²ES` -/

/-- Batch non-dominated feasible region `A_q = {h ∈ H^q | ∃ l, h_l ∈ A}`
(Section 4.1 & Appendix C.1, L770–772). -/
def batchNonDomRegion {H : Type*} (q : ℕ) (A : Set H) : Set (Fin q → H) :=
  {h | ∃ l : Fin q, h l ∈ A}

theorem batchNonDomRegion_def {H : Type*} (q : ℕ) (A : Set H) :
    batchNonDomRegion q A = {h | ∃ l : Fin q, h l ∈ A} := by rfl

@[simp]
theorem mem_batchNonDomRegion_iff {H : Type*} {q : ℕ} {A : Set H} {h : Fin q → H} :
    h ∈ batchNonDomRegion q A ↔ ∃ l : Fin q, h l ∈ A := by
  rw [batchNonDomRegion_def]; rfl

/-- Batch complementary region `Ā_q = {h ∈ H^q | ∀ l, h_l ∈ Aᶜ}`
(Appendix C.1, L770–772). -/
def batchDomRegion {H : Type*} (q : ℕ) (A : Set H) : Set (Fin q → H) :=
  (batchNonDomRegion q A)ᶜ

theorem batchDomRegion_def {H : Type*} (q : ℕ) (A : Set H) :
    batchDomRegion q A = (batchNonDomRegion q A)ᶜ := by rfl

@[simp]
theorem mem_batchDomRegion_iff {H : Type*} {q : ℕ} {A : Set H} {h : Fin q → H} :
    h ∈ batchDomRegion q A ↔ ∀ l : Fin q, h l ∈ Aᶜ := by
  simp [batchDomRegion_def, batchNonDomRegion_def]

theorem measurableSet_batchNonDomRegion {H : Type*} [MeasurableSpace H] {q : ℕ}
    {A : Set H} (hA : MeasurableSet A) :
    MeasurableSet (batchNonDomRegion q A) := by
  have heq : batchNonDomRegion q A = ⋃ l : Fin q, (fun h : Fin q → H ↦ h l) ⁻¹' A := by
    ext h; simp
  rw [heq]
  exact MeasurableSet.iUnion (fun l ↦ (measurable_pi_apply l) hA)

/-- Smooth sigmoid relaxation of the box membership indicator
`∏_{k=1}^K σ((h_k - l_k) / τ) · σ((u_k - h_k) / τ)` (Section 4.1, Eq. 12 & Appendix C, Eq. 20). -/
noncomputable def sigmoidBoxRelax {K : ℕ} (τ : ℝ) (b : AxisBox K) (h : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, Real.sigmoid ((h k - b.lower k) / τ) * Real.sigmoid ((b.upper k - h k) / τ)

theorem sigmoidBoxRelax_def {K : ℕ} (τ : ℝ) (b : AxisBox K) (h : Fin K → ℝ) :
    sigmoidBoxRelax τ b h =
      ∏ k : Fin K,
        Real.sigmoid ((h k - b.lower k) / τ) * Real.sigmoid ((b.upper k - h k) / τ) := by rfl

/-- Smooth Monte Carlo batch utility `ℓ(h_X, Ã_q) = max_i max_l sigmoidBoxRelax τ (boxes i) (h l)`
(Section 4.1, Eq. 12 & Appendix C, Eq. 20–21). Returns `0` if `Np = 0` or `q = 0`. -/
noncomputable def qPf2esMCUtility {Np q K : ℕ} (τ : ℝ) (boxes : Fin Np → AxisBox K)
    (h : Fin q → Fin K → ℝ) : ℝ :=
  if hNp : 0 < Np then
    if hq : 0 < q then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNp))
        (fun i : Fin Np ↦
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
            (fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i) (h l)))
    else 0
  else 0

theorem qPf2esMCUtility_def {Np q K : ℕ} (τ : ℝ) (boxes : Fin Np → AxisBox K)
    (h : Fin q → Fin K → ℝ) :
    qPf2esMCUtility τ boxes h =
      if hNp : 0 < Np then
        if hq : 0 < q then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNp))
            (fun i : Fin Np ↦
              Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
                (fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i) (h l)))
        else 0
      else 0 := by rfl

/-- Monte Carlo approximation of `q-{PF}²ES` (Appendix C.2, Eq. 21):
`-(1 / |F̃|) ∑_s log(1 - (1 / N_MC) ∑_j ℓ(h_{X,j}, Ã_q(F̃_s)))`. -/
noncomputable def qPf2esApprox {NF Nmc : ℕ} {H : Type*}
    (ℓ : Fin NF → H → ℝ) (samples : Fin Nmc → H) : ℝ :=
  pf2esEmpirical (fun s : Fin NF ↦ (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, ℓ s (samples j))

theorem qPf2esApprox_def {NF Nmc : ℕ} {H : Type*}
    (ℓ : Fin NF → H → ℝ) (samples : Fin Nmc → H) :
    qPf2esApprox ℓ samples =
      pf2esEmpirical (fun s : Fin NF ↦ (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, ℓ s (samples j)) := by rfl

end Papers.arxiv_2204_05411

end
