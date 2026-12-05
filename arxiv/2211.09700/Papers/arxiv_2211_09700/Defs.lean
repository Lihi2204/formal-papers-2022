module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abha Tripathi, S. P. Tiwari, J. Kavikumar,
   "Granular F-transform and its application", arXiv:2211.09700 (v1),
   https://arxiv.org/abs/2211.09700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FuzzyTransform
public import PaperLib.NumericalAnalysis.IntervalArithmetic.GranularCalculus
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Granular $F$-Transforms and the Fuzzy Prey-Predator System

Core definitions and foundational APIs for `arXiv:2211.09700v1` (*Granular $F$-transform and its
application* by Abha Tripathi, S. P. Tiwari, and J. Kavikumar), stated on canonical
`NumericalAnalysis.FuzzyNumber`, `NumericalAnalysis.FuzzyPartition`, `Polynomial ℝ`, and
`Matrix (Fin 3) (Fin 3) ℝ` carriers under standard Lean axioms.

## Main declarations

- **Multivariable HMF and granular fuzzy polynomials**: `hmfComp`, `grFuzzyPolyAt`,
  `grFuzzyPolyEval`, `IsFuzzyRoot`, `IsDecoupledFuzzyRoot`.
- **Direct and inverse granular $F$-transforms**: `grFTransformComp`, `grFTransform`,
  `invGrFTransform`, together with HMF commutation (`grFTransformComp_hmf`, `invGrFTransform_hmf`),
  crisp specialization (`grFTransformComp_ofReal`, `invGrFTransform_ofReal`), nodal exactness
  (`invGrFTransform_nodes`), and granular continuity (`grContinuousOn_basis_smul`,
  `grContinuousOn_invGrFTransform`).
- **Fuzzy prey-predator vector field, equilibria, and variational matrix**: `preyPredatorField`,
  `hmfPreyPredatorField`, `preyPredatorJacobian`, `hmfPreyPredatorJacobian`, `eqE0`, `eqE1`,
  `eqE2`, `eqE3`, `eqE4`, `eqE5`, `eqE6`, `eqE7`.

## Source correspondence

From `abb.tex` (`arXiv:2211.09700v1`):
- Unlabelled Definition (`abb.tex:85-87`): `hmfComp`.
- `\label{grgrpol}` (`abb.tex:116-118`) and `\label{grroot}` (`abb.tex:120-122`):
  `grFuzzyPolyAt`, `grFuzzyPolyEval`, `IsFuzzyRoot`, `IsDecoupledFuzzyRoot`.
- `\label{grgrft}` (`abb.tex:161-164`) and `\label{grr3}` (`abb.tex:171-174`):
  `grFTransformComp`, `grFTransform`, `grFTransformComp_hmf`, `grFTransformComp_ofReal`.
- `\label{grgrift}` (`abb.tex:269-272`) and unlabelled Remark (`abb.tex:273-276`):
  `invGrFTransform`, `invGrFTransform_hmf`, `invGrFTransform_ofReal`.
- `\label{gr1}`–`\label{gr2a}` (`abb.tex:358-387`), equilibria (`abb.tex:404-458`), and
  `\label{grm}`–`\label{grm1}` (`abb.tex:483-504`): `preyPredatorField`, `hmfPreyPredatorField`,
  `eqE0`–`eqE7`, `preyPredatorJacobian`, `hmfPreyPredatorJacobian`.
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis

/-! ### Multivariable HMF composition and granular fuzzy polynomials -/

/-- Multivariable horizontal membership function evaluation of an $m$-ary real kernel
$G : (\mathrm{Fin}\,m \to \mathbb{R}) \to \mathbb{R}$ composed with fuzzy functions
$p : \mathrm{Fin}\,m \to \mathbb{R} \to \mathrm{FuzzyNumber}$ at point $u$, level $\alpha$,
and RDM parameter vector $\mu$. -/
def hmfComp {m : ℕ} (G : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ → FuzzyNumber)
    (u α : ℝ) (μ : Fin m → ℝ) : ℝ :=
  G (fun i ↦ (p i u).hmf α (μ i))

theorem hmfComp_def {m : ℕ} (G : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ → FuzzyNumber) :
    hmfComp G p = fun u α μ ↦ G (fun i ↦ (p i u).hmf α (μ i)) := by rfl

@[simp, grind =]
theorem hmfComp_apply {m : ℕ} (G : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ → FuzzyNumber)
    (u α : ℝ) (μ : Fin m → ℝ) :
    hmfComp G p u α μ = G (fun i ↦ (p i u).hmf α (μ i)) := by rfl

/-- Real polynomial specialization $\sum_{k=0}^n a_k^{\mathrm{gr}}(\alpha, \mu_k) X^k$ in
$\mathbb{R}[X]$ of a granular fuzzy polynomial with fuzzy coefficients
$a : \mathrm{Fin}\,(n + 1) \to \mathrm{FuzzyNumber}$ at level $\alpha$ and RDM vector $\mu_a$. -/
noncomputable def grFuzzyPolyAt {n : ℕ} (a : Fin (n + 1) → FuzzyNumber)
    (α : ℝ) (μa : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (n + 1), Polynomial.C ((a k).hmf α (μa k)) * Polynomial.X ^ (k : ℕ)

theorem grFuzzyPolyAt_def {n : ℕ} (a : Fin (n + 1) → FuzzyNumber)
    (α : ℝ) (μa : Fin (n + 1) → ℝ) :
    grFuzzyPolyAt a α μa =
      ∑ k : Fin (n + 1), Polynomial.C ((a k).hmf α (μa k)) * Polynomial.X ^ (k : ℕ) := by rfl

/-- Granular HMF evaluation of a granular fuzzy polynomial with coefficients $a$ at a fuzzy number
$p$, level $\alpha$, coefficient RDM vector $\mu_a$, and variable RDM parameter $\mu_p$. -/
noncomputable def grFuzzyPolyEval {n : ℕ} (a : Fin (n + 1) → FuzzyNumber)
    (p : FuzzyNumber) (α : ℝ) (μa : Fin (n + 1) → ℝ) (μp : ℝ) : ℝ :=
  (grFuzzyPolyAt a α μa).eval (p.hmf α μp)

theorem grFuzzyPolyEval_def {n : ℕ} (a : Fin (n + 1) → FuzzyNumber) :
    grFuzzyPolyEval a = fun p α μa μp ↦ (grFuzzyPolyAt a α μa).eval (p.hmf α μp) := by rfl

@[simp, grind =]
theorem grFuzzyPolyEval_apply {n : ℕ} (a : Fin (n + 1) → FuzzyNumber)
    (p : FuzzyNumber) (α : ℝ) (μa : Fin (n + 1) → ℝ) (μp : ℝ) :
    grFuzzyPolyEval a p α μa μp =
      ∑ k : Fin (n + 1), (a k).hmf α (μa k) * (p.hmf α μp) ^ (k : ℕ) := by
  rw [grFuzzyPolyEval, grFuzzyPolyAt, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Coupled-RDM fuzzy root predicate: $p \in E^1$ is a fuzzy root of the granular fuzzy polynomial
with coefficients $a$ when $p^{\mathrm{gr}}(\alpha, \mu)$ is a root of the specialized polynomial
at every $(\alpha, \mu) \in [0, 1]^2$. -/
def IsFuzzyRoot {n : ℕ} (a : Fin (n + 1) → FuzzyNumber) (p : FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
    grFuzzyPolyEval a p α (fun _ ↦ μ) μ = 0

@[simp, grind =]
theorem isFuzzyRoot_iff {n : ℕ} (a : Fin (n + 1) → FuzzyNumber) (p : FuzzyNumber) :
    IsFuzzyRoot a p ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        grFuzzyPolyEval a p α (fun _ ↦ μ) μ = 0 := by rfl

/-- Decoupled-RDM fuzzy root predicate across independent coefficient and variable RDM parameters
in $[0, 1]$. -/
def IsDecoupledFuzzyRoot {n : ℕ} (a : Fin (n + 1) → FuzzyNumber) (p : FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin (n + 1) → ℝ,
    (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ μp ∈ Set.Icc (0 : ℝ) 1,
      grFuzzyPolyEval a p α μa μp = 0

@[simp, grind =]
theorem isDecoupledFuzzyRoot_iff {n : ℕ} (a : Fin (n + 1) → FuzzyNumber) (p : FuzzyNumber) :
    IsDecoupledFuzzyRoot a p ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin (n + 1) → ℝ,
        (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ μp ∈ Set.Icc (0 : ℝ) 1,
          grFuzzyPolyEval a p α μa μp = 0 := by rfl

/-! ### Direct and inverse granular $F$-transforms -/

/-- The $i$-th component $F^{\mathrm{gr}}_i[\widehat{g}] =
\bigl(\int_{a_1}^{a_2} P_i(u)\,du\bigr)^{-1} \oint_{a_1}^{a_2} P_i(u)\,\widehat{g}(u)\,du \in E^1$
of the direct granular $F$-transform with respect to a fuzzy partition $P$. -/
noncomputable def grFTransformComp {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (i : Fin m) : FuzzyNumber :=
  (∫ u in a₁..a₂, P.basis i u)⁻¹ • grIntegral (fun u ↦ P.basis i u • g u) a₁ a₂

theorem grFTransformComp_def {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (i : Fin m) :
    grFTransformComp P g i =
      (∫ u in a₁..a₂, P.basis i u)⁻¹ • grIntegral (fun u ↦ P.basis i u • g u) a₁ a₂ := by rfl

/-- The full direct granular $F$-transform tuple $i \mapsto F^{\mathrm{gr}}_i[\widehat{g}]$. -/
noncomputable def grFTransform {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) : Fin m → FuzzyNumber :=
  fun i ↦ grFTransformComp P g i

theorem grFTransform_def {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) :
    grFTransform P g = fun i ↦ grFTransformComp P g i := by rfl

@[simp, grind =]
theorem grFTransform_apply {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (i : Fin m) :
    grFTransform P g i = grFTransformComp P g i := by rfl

/-- The granular inverse $F$-transform $\widehat{g}^{\mathrm{gr}}_m(u) =
\sum_{i=0}^{m-1} P_i(u)\,F^{\mathrm{gr}}_i[\widehat{g}] \in E^1$. -/
noncomputable def invGrFTransform {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (u : ℝ) : FuzzyNumber :=
  ∑ i : Fin m, P.basis i u • grFTransformComp P g i

theorem invGrFTransform_def {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) :
    invGrFTransform P g = fun u ↦ ∑ i : Fin m, P.basis i u • grFTransformComp P g i := by rfl

theorem invGrFTransform_apply {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (u : ℝ) :
    invGrFTransform P g u = ∑ i : Fin m, P.basis i u • grFTransformComp P g i := by rfl

/-- Weighted product `u ↦ P.basis i u • g u` is granular continuous on `[a₁, a₂]` whenever `g` is
granular continuous on `[a₁, a₂]`. -/
theorem grContinuousOn_basis_smul {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) (i : Fin m) :
    GrContinuousOn (fun u ↦ P.basis i u • g u) (Set.Icc a₁ a₂) :=
  GrContinuousOn.smul_nonneg (P.continuousOn_basis i) (fun u hu ↦ P.nonneg i u hu) hg

/-- Weighted product `u ↦ P.basis i u • g u` is granular integrable on `[a₁, a₂]` whenever `g` is
granular integrable on `[a₁, a₂]`. -/
theorem grIntegrableOn_basis_smul {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) (i : Fin m) :
    GrIntegrableOn (fun u ↦ P.basis i u • g u) a₁ a₂ := by
  rw [grIntegrableOn_def] at hg ⊢
  intro α hα
  have hcont : ContinuousOn (P.basis i) (Set.uIcc a₁ a₂) :=
    (Set.uIcc_of_le P.hab.le).symm ▸ P.continuousOn_basis i
  have hlo : IntervalIntegrable (fun u ↦ P.basis i u * (g u).lower α)
      MeasureTheory.volume a₁ a₂ := (hg α hα).1.continuousOn_mul hcont
  have hhi : IntervalIntegrable (fun u ↦ P.basis i u * (g u).upper α)
      MeasureTheory.volume a₁ a₂ := (hg α hα).2.continuousOn_mul hcont
  refine ⟨hlo.congr (fun u hu ↦ ?_), hhi.congr (fun u hu ↦ ?_)⟩
  · rw [Set.uIoc_of_le P.hab.le] at hu
    exact (FuzzyNumber.smul_lower_of_nonneg
      (P.nonneg i u (Set.Ioc_subset_Icc_self hu)) (g u) α).symm
  · rw [Set.uIoc_of_le P.hab.le] at hu
    exact (FuzzyNumber.smul_upper_of_nonneg
      (P.nonneg i u (Set.Ioc_subset_Icc_self hu)) (g u) α).symm

/-- HMF commutation for `grFTransformComp`: the HMF of the $i$-th granular $F$-transform component
equals the $i$-th classical $F$-transform component of the HMF. -/
theorem grFTransformComp_hmf {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) (i : Fin m)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    (grFTransformComp P g i).hmf α μ = fTransformComp P (fun u ↦ (g u).hmf α μ) i := by
  have hpos : 0 ≤ (∫ u in a₁..a₂, P.basis i u)⁻¹ :=
    inv_nonneg.mpr (P.intervalIntegral_basis_pos i).le
  rw [grFTransformComp_def, FuzzyNumber.hmf_smul_of_nonneg hpos,
    grIntegral_hmf P.hab.le (grIntegrableOn_basis_smul P hg i) hα μ, fTransformComp_def,
    div_eq_inv_mul]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le P.hab.le] at hu
  rw [FuzzyNumber.hmf_smul_of_nonneg (P.nonneg i u hu), mul_comm]

/-- Crisp specialization of `grFTransformComp`: on a crisp real function `u ↦ ofReal (g u)`,
the granular $F$-transform agrees with `ofReal` of the classical $F$-transform. -/
theorem grFTransformComp_ofReal {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a₁ a₂) (i : Fin m) :
    grFTransformComp P (fun u ↦ FuzzyNumber.ofReal (g u)) i =
      FuzzyNumber.ofReal (fTransformComp P g i) := by
  have hg_gr : GrIntegrableOn (fun u ↦ FuzzyNumber.ofReal (g u)) a₁ a₂ :=
    (grIntegrableOn_def _ a₁ a₂).mpr fun _ _ ↦ ⟨by simpa using hg, by simpa using hg⟩
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [grFTransformComp_hmf P hg_gr i hα μ]
  simp

/-- HMF commutation for `invGrFTransform`: on `[a₁, a₂]`, the HMF of the granular inverse
$F$-transform equals the classical inverse $F$-transform of the HMF. -/
theorem invGrFTransform_hmf {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → FuzzyNumber}
    (hg : GrIntegrableOn g a₁ a₂) {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    (invGrFTransform P g u).hmf α μ = invFTransform P (fun v ↦ (g v).hmf α μ) u := by
  rw [invGrFTransform_apply, FuzzyNumber.hmf_sum, invFTransform_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FuzzyNumber.hmf_smul_of_nonneg (P.nonneg i u hu), grFTransformComp_hmf P hg i hα μ, mul_comm]

/-- Crisp specialization of `invGrFTransform`: on `[a₁, a₂]`, the granular inverse $F$-transform
of a crisp function equals `ofReal` of the classical inverse $F$-transform. -/
theorem invGrFTransform_ofReal {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a₁ a₂)
    {u : ℝ} (hu : u ∈ Set.Icc a₁ a₂) :
    invGrFTransform P (fun v ↦ FuzzyNumber.ofReal (g v)) u =
      FuzzyNumber.ofReal (invFTransform P g u) := by
  have hg_gr : GrIntegrableOn (fun v ↦ FuzzyNumber.ofReal (g v)) a₁ a₂ :=
    (grIntegrableOn_def _ a₁ a₂).mpr fun _ _ ↦ ⟨by simpa using hg, by simpa using hg⟩
  refine FuzzyNumber.ext_hmf fun α hα μ _ ↦ ?_
  rw [invGrFTransform_hmf P hg_gr hu hα μ]
  simp

/-- Nodal exactness: at each partition node `P.nodes j`, `invGrFTransform P g (P.nodes j)` equals
the $j$-th component `grFTransformComp P g j`. -/
@[simp, grind =]
theorem invGrFTransform_nodes {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) (j : Fin m) :
    invGrFTransform P g (P.nodes j) = grFTransformComp P g j := by
  rw [invGrFTransform_apply, Finset.sum_eq_single j]
  · rw [P.basis_nodes, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_smul]
  · intro i _ hij
    rw [P.basis_nodes, ite_eq_right_iff.mpr fun h ↦ absurd h hij, FuzzyNumber.zero_smul_fuzzy]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Every granular inverse $F$-transform is granular continuous on `[a₁, a₂]`. -/
theorem grContinuousOn_invGrFTransform {a₁ a₂ : ℝ} {m : ℕ}
    (P : FuzzyPartition a₁ a₂ m) (g : ℝ → FuzzyNumber) :
    GrContinuousOn (invGrFTransform P g) (Set.Icc a₁ a₂) := by
  rw [invGrFTransform_def]
  exact GrContinuousOn.finset_sum Finset.univ fun i _ ↦
    GrContinuousOn.smul_nonneg (P.continuousOn_basis i) (fun u hu ↦ P.nonneg i u hu)
      (grContinuousOn_const (grFTransformComp P g i))

/-! ### Fuzzy prey-predator vector field, equilibria, and variational matrix -/

/-- Autonomous three-species (two-prey, one-predator) ODE vector field on `Fin 3 → ℝ` for scalar
parameter specializations `(a₁, a₂, a₃, a₄, a₅)`. -/
def preyPredatorField (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a₁ * x 0 * (1 - x 0) - x 0 * x 2 + x 0 * x 1 * x 2,
    a₂ * x 1 * (1 - x 1) - x 1 * x 2 + x 0 * x 1 * x 2,
    -a₃ * (x 2) ^ 2 + a₄ * x 0 * x 2 + a₅ * x 1 * x 2]

theorem preyPredatorField_def (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorField a₁ a₂ a₃ a₄ a₅ x =
      ![a₁ * x 0 * (1 - x 0) - x 0 * x 2 + x 0 * x 1 * x 2,
        a₂ * x 1 * (1 - x 1) - x 1 * x 2 + x 0 * x 1 * x 2,
        -a₃ * (x 2) ^ 2 + a₄ * x 0 * x 2 + a₅ * x 1 * x 2] := by rfl

@[simp, grind =]
theorem preyPredatorField_zero (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorField a₁ a₂ a₃ a₄ a₅ x 0 =
      a₁ * x 0 * (1 - x 0) - x 0 * x 2 + x 0 * x 1 * x 2 := by rfl

@[simp, grind =]
theorem preyPredatorField_one (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorField a₁ a₂ a₃ a₄ a₅ x 1 =
      a₂ * x 1 * (1 - x 1) - x 1 * x 2 + x 0 * x 1 * x 2 := by rfl

@[simp, grind =]
theorem preyPredatorField_two (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorField a₁ a₂ a₃ a₄ a₅ x 2 =
      -a₃ * (x 2) ^ 2 + a₄ * x 0 * x 2 + a₅ * x 1 * x 2 := by rfl

/-- HMF specialization of the fuzzy prey-predator vector field at membership level `α` and RDM
parameter vector `μa : Fin 5 → ℝ` for fuzzy parameters `a : Fin 5 → FuzzyNumber`. -/
def hmfPreyPredatorField (a : Fin 5 → FuzzyNumber) (α : ℝ) (μa : Fin 5 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  preyPredatorField
    ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
    ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) x

theorem hmfPreyPredatorField_def (a : Fin 5 → FuzzyNumber) (α : ℝ) (μa : Fin 5 → ℝ) :
    hmfPreyPredatorField a α μa =
      preyPredatorField
        ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) := by rfl

/-- Variational (Jacobian) $3 \times 3$ matrix of `preyPredatorField` at state `x : Fin 3 → ℝ`. -/
def preyPredatorJacobian (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a₁ - 2 * a₁ * x 0 - x 2 + x 1 * x 2
    | 0, 1 => x 0 * x 2
    | 0, 2 => -x 0 + x 0 * x 1
    | 1, 0 => x 1 * x 2
    | 1, 1 => a₂ - 2 * a₂ * x 1 - x 2 + x 0 * x 2
    | 1, 2 => -x 1 + x 0 * x 1
    | 2, 0 => a₄ * x 2
    | 2, 1 => a₅ * x 2
    | 2, 2 => -2 * a₃ * x 2 + a₄ * x 0 + a₅ * x 1

@[simp] theorem preyPredatorJacobian_00 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 0 0 = a₁ - 2 * a₁ * x 0 - x 2 + x 1 * x 2 := by rfl
@[simp] theorem preyPredatorJacobian_01 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 0 1 = x 0 * x 2 := by rfl
@[simp] theorem preyPredatorJacobian_02 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 0 2 = -x 0 + x 0 * x 1 := by rfl
@[simp] theorem preyPredatorJacobian_10 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 1 0 = x 1 * x 2 := by rfl
@[simp] theorem preyPredatorJacobian_11 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 1 1 = a₂ - 2 * a₂ * x 1 - x 2 + x 0 * x 2 := by rfl
@[simp] theorem preyPredatorJacobian_12 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 1 2 = -x 1 + x 0 * x 1 := by rfl
@[simp] theorem preyPredatorJacobian_20 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 2 0 = a₄ * x 2 := by rfl
@[simp] theorem preyPredatorJacobian_21 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 2 1 = a₅ * x 2 := by rfl
@[simp] theorem preyPredatorJacobian_22 (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x 2 2 = -2 * a₃ * x 2 + a₄ * x 0 + a₅ * x 1 := by rfl

/-- HMF specialization of the variational matrix $\mathbb{K}(\widehat{M}_1)$. -/
def hmfPreyPredatorJacobian (a : Fin 5 → FuzzyNumber) (α : ℝ) (μa : Fin 5 → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  preyPredatorJacobian
    ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
    ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) x

theorem hmfPreyPredatorJacobian_def (a : Fin 5 → FuzzyNumber) (α : ℝ) (μa : Fin 5 → ℝ) :
    hmfPreyPredatorJacobian a α μa =
      preyPredatorJacobian
        ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) := by rfl

/-- Trivial extinction equilibrium $E_0 = (0, 0, 0)$. -/
def eqE0 : Fin 3 → ℝ := ![0, 0, 0]

/-- First single-prey axial equilibrium $E_1 = (1, 0, 0)$. -/
def eqE1 : Fin 3 → ℝ := ![1, 0, 0]

/-- Second single-prey axial equilibrium $E_2 = (0, 1, 0)$. -/
def eqE2 : Fin 3 → ℝ := ![0, 1, 0]

/-- Predator-free two-prey equilibrium $E_3 = (1, 1, 0)$. -/
def eqE3 : Fin 3 → ℝ := ![1, 1, 0]

/-- First boundary prey-predator equilibrium
$E_4 = \bigl(0, \frac{a_2 a_3}{a_2 a_3 + a_5}, \frac{a_2 a_5}{a_2 a_3 + a_5}\bigr)$. -/
noncomputable def eqE4 (a₂ a₃ a₅ : ℝ) : Fin 3 → ℝ :=
  ![0, a₂ * a₃ / (a₂ * a₃ + a₅), a₂ * a₅ / (a₂ * a₃ + a₅)]

/-- Second boundary prey-predator equilibrium
$E_5 = \bigl(\frac{a_1 a_3}{a_1 a_3 + a_4}, 0, \frac{a_1 a_4}{a_1 a_3 + a_4}\bigr)$. -/
noncomputable def eqE5 (a₁ a₃ a₄ : ℝ) : Fin 3 → ℝ :=
  ![a₁ * a₃ / (a₁ * a₃ + a₄), 0, a₁ * a₄ / (a₁ * a₃ + a₄)]

/-- Carrying-capacity coexistence equilibrium
$E_6 = \bigl(1, 1, \frac{a_4 + a_5}{a_3}\bigr)$. -/
noncomputable def eqE6 (a₃ a₄ a₅ : ℝ) : Fin 3 → ℝ :=
  ![1, 1, (a₄ + a₅) / a₃]

/-- Interior coexistence equilibrium $E_7 = (p_{e_7}, q_{e_7}, r_{e_7})$ with
$r_{e_7} = \sqrt{a_1 a_2}$. -/
noncomputable def eqE7 (a₁ a₂ a₃ a₄ a₅ : ℝ) : Fin 3 → ℝ :=
  ![(a₂ * a₃ + a₅ * (1 - Real.sqrt (a₂ / a₁))) / (a₅ + a₄ * Real.sqrt (a₂ / a₁)),
    (a₃ * Real.sqrt (a₁ * a₂) - a₄ * (1 - Real.sqrt (a₂ / a₁))) /
      (a₅ + a₄ * Real.sqrt (a₂ / a₁)),
    Real.sqrt (a₁ * a₂)]

@[simp] theorem eqE0_zero : eqE0 0 = 0 := by rfl
@[simp] theorem eqE0_one : eqE0 1 = 0 := by rfl
@[simp] theorem eqE0_two : eqE0 2 = 0 := by rfl

@[simp] theorem eqE1_zero : eqE1 0 = 1 := by rfl
@[simp] theorem eqE1_one : eqE1 1 = 0 := by rfl
@[simp] theorem eqE1_two : eqE1 2 = 0 := by rfl

@[simp] theorem eqE2_zero : eqE2 0 = 0 := by rfl
@[simp] theorem eqE2_one : eqE2 1 = 1 := by rfl
@[simp] theorem eqE2_two : eqE2 2 = 0 := by rfl

@[simp] theorem eqE3_zero : eqE3 0 = 1 := by rfl
@[simp] theorem eqE3_one : eqE3 1 = 1 := by rfl
@[simp] theorem eqE3_two : eqE3 2 = 0 := by rfl

@[simp] theorem eqE4_zero (a₂ a₃ a₅ : ℝ) : eqE4 a₂ a₃ a₅ 0 = 0 := by rfl
@[simp] theorem eqE4_one (a₂ a₃ a₅ : ℝ) : eqE4 a₂ a₃ a₅ 1 = a₂ * a₃ / (a₂ * a₃ + a₅) := by rfl
@[simp] theorem eqE4_two (a₂ a₃ a₅ : ℝ) : eqE4 a₂ a₃ a₅ 2 = a₂ * a₅ / (a₂ * a₃ + a₅) := by rfl

@[simp] theorem eqE5_zero (a₁ a₃ a₄ : ℝ) : eqE5 a₁ a₃ a₄ 0 = a₁ * a₃ / (a₁ * a₃ + a₄) := by rfl
@[simp] theorem eqE5_one (a₁ a₃ a₄ : ℝ) : eqE5 a₁ a₃ a₄ 1 = 0 := by rfl
@[simp] theorem eqE5_two (a₁ a₃ a₄ : ℝ) : eqE5 a₁ a₃ a₄ 2 = a₁ * a₄ / (a₁ * a₃ + a₄) := by rfl

@[simp] theorem eqE6_zero (a₃ a₄ a₅ : ℝ) : eqE6 a₃ a₄ a₅ 0 = 1 := by rfl
@[simp] theorem eqE6_one (a₃ a₄ a₅ : ℝ) : eqE6 a₃ a₄ a₅ 1 = 1 := by rfl
@[simp] theorem eqE6_two (a₃ a₄ a₅ : ℝ) : eqE6 a₃ a₄ a₅ 2 = (a₄ + a₅) / a₃ := by rfl

@[simp] theorem eqE7_zero (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    eqE7 a₁ a₂ a₃ a₄ a₅ 0 =
      (a₂ * a₃ + a₅ * (1 - Real.sqrt (a₂ / a₁))) / (a₅ + a₄ * Real.sqrt (a₂ / a₁)) := by rfl
@[simp] theorem eqE7_one (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    eqE7 a₁ a₂ a₃ a₄ a₅ 1 =
      (a₃ * Real.sqrt (a₁ * a₂) - a₄ * (1 - Real.sqrt (a₂ / a₁))) /
        (a₅ + a₄ * Real.sqrt (a₂ / a₁)) := by rfl
@[simp] theorem eqE7_two (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    eqE7 a₁ a₂ a₃ a₄ a₅ 2 = Real.sqrt (a₁ * a₂) := by rfl

end Papers.arxiv_2211_09700
