module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11679.ThermalCorrelators
public import Papers.arxiv_2204_11679.DiagramsAndNoncrossing
public import Papers.arxiv_2204_11679.ThermalFreeCumulants
public import TauCeti.Probability.FreeProbability.Cumulant.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.Product
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# ETH Ensembles, Möbius Inversion, Multiplicative Consistency, and Energy-Frequency Coordinates

This module formalizes the probabilistic Eigenstate Thermalization Hypothesis (ETH) ensemble,
free cumulants via Möbius inversion on noncrossing partitions, ensemble-averaged diagram
expansions for $q = 4$, multiplicative consistency of ETH under operator products, and the
unit-Jacobian continuum energy-frequency coordinate change with entropy Taylor cancellation
(`arXiv:2204.11679v2`, Eqs. (1)–(4), (7)–(9), and Supplemental Material Secs. 2, 3, and 5).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open scoped BigOperators Finset MeasureTheory Topology
open MeasureTheory Filter

/-! ### 1. Probabilistic ETH Ensemble and ETH Ansatz -/

section EthEnsemble

/-- The ensemble average $\mathbb{E}[f] = \int_\Omega f(\omega)\, d\mathbb{P}(\omega)$. -/
noncomputable def ensembleAvg {Ω : Type*} [MeasureSpace Ω] (f : Ω → ℂ) : ℂ := ∫ ω, f ω
theorem ensembleAvg_def {Ω : Type*} [MeasureSpace Ω] :
    (ensembleAvg : (Ω → ℂ) → ℂ) = fun f ↦ ∫ ω, f ω := by ext f; rw [ensembleAvg]
@[simp] theorem ensembleAvg_apply {Ω : Type*} [MeasureSpace Ω] (f : Ω → ℂ) :
    ensembleAvg f = ∫ ω, f ω := by rw [ensembleAvg]
theorem ensembleAvg_const {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (c : ℂ) :
    ensembleAvg (fun _ : Ω ↦ c) = c := by simp
theorem ensembleAvg_add {Ω : Type*} [MeasureSpace Ω] {f g : Ω → ℂ} (hf : Integrable f)
    (hg : Integrable g) : ensembleAvg (fun ω ↦ f ω + g ω) = ensembleAvg f + ensembleAvg g :=
  integral_add hf hg
theorem ensembleAvg_smul {Ω : Type*} [MeasureSpace Ω] (c : ℂ) (f : Ω → ℂ) :
    ensembleAvg (fun ω ↦ c * f ω) = c * ensembleAvg f := integral_const_mul c f

/-- Second-order diagonal and off-diagonal ETH ansatz. -/
def SatisfiesETH2 {Ω ι : Type*} [MeasureSpace Ω] (E : ι → ℝ) (S : ℝ → ℝ)
    (A_diag : ℝ → ℂ) (F₂ : ℝ → ℝ → ℂ) (A : Ω → Matrix ι ι ℂ) : Prop :=
  (∀ i, ensembleAvg (fun ω ↦ A ω i i) = A_diag (E i)) ∧ ∀ i j, i ≠ j → ensembleAvg
    (fun ω ↦ A ω i j * A ω j i) = F₂ ((E i + E j) / 2) (omega E i j) *
      (Real.exp (-S ((E i + E j) / 2)) : ℂ)
@[simp] theorem satisfiesETH2_iff {Ω ι : Type*} [MeasureSpace Ω] (E : ι → ℝ) (S : ℝ → ℝ)
    (A_diag : ℝ → ℂ) (F₂ : ℝ → ℝ → ℂ) (A : Ω → Matrix ι ι ℂ) :
    SatisfiesETH2 E S A_diag F₂ A ↔ (∀ i, ensembleAvg (fun ω ↦ A ω i i) = A_diag (E i)) ∧
      ∀ i j, i ≠ j → ensembleAvg (fun ω ↦ A ω i j * A ω j i) =
        F₂ ((E i + E j) / 2) (omega E i j) * (Real.exp (-S ((E i + E j) / 2)) : ℂ) := by
  rw [SatisfiesETH2]
theorem satisfiesETH2_def {Ω ι : Type*} [MeasureSpace Ω] (E : ι → ℝ) (S : ℝ → ℝ)
    (A_diag : ℝ → ℂ) (F₂ : ℝ → ℝ → ℂ) :
    SatisfiesETH2 (Ω := Ω) E S A_diag F₂ = fun A ↦ (∀ i, ensembleAvg (fun ω ↦ A ω i i) =
      A_diag (E i)) ∧ ∀ i j, i ≠ j → ensembleAvg (fun ω ↦ A ω i j * A ω j i) =
        F₂ ((E i + E j) / 2) (omega E i j) * (Real.exp (-S ((E i + E j) / 2)) : ℂ) := by
  ext A; rw [satisfiesETH2_iff]

/-- Two-operator off-diagonal ETH ansatz $\mathbb{E}[A_{ij} B_{ji}]$. -/
def SatisfiesETH2Cross {Ω ι : Type*} [MeasureSpace Ω] (E : ι → ℝ) (S : ℝ → ℝ)
    (F₂ : ℝ → ℝ → ℂ) (A B : Ω → Matrix ι ι ℂ) : Prop :=
  ∀ i j, i ≠ j → ensembleAvg (fun ω ↦ A ω i j * B ω j i) =
    F₂ ((E i + E j) / 2) (omega E i j) * (Real.exp (-S ((E i + E j) / 2)) : ℂ)
@[simp] theorem satisfiesETH2Cross_iff {Ω ι : Type*} [MeasureSpace Ω] (E : ι → ℝ) (S : ℝ → ℝ)
    (F₂ : ℝ → ℝ → ℂ) (A B : Ω → Matrix ι ι ℂ) :
    SatisfiesETH2Cross E S F₂ A B ↔ ∀ i j, i ≠ j → ensembleAvg (fun ω ↦ A ω i j * B ω j i) =
      F₂ ((E i + E j) / 2) (omega E i j) * (Real.exp (-S ((E i + E j) / 2)) : ℂ) := by
  rw [SatisfiesETH2Cross]
theorem satisfiesETH2Cross_def {Ω ι : Type*} [MeasureSpace Ω] (E : ι → ℝ) (S : ℝ → ℝ)
    (F₂ : ℝ → ℝ → ℂ) (A : Ω → Matrix ι ι ℂ) :
    SatisfiesETH2Cross E S F₂ A = fun B ↦ ∀ i j, i ≠ j → ensembleAvg
      (fun ω ↦ A ω i j * B ω j i) = F₂ ((E i + E j) / 2) (omega E i j) *
        (Real.exp (-S ((E i + E j) / 2)) : ℂ) := by ext B; rw [satisfiesETH2Cross_iff]

/-- General $q$-th order ETH ansatz on simple loops for injective `idx : Fin q → ι`. -/
def SatisfiesETHq {Ω ι : Type*} [MeasureSpace Ω] {q : ℕ} [NeZero q] (E : ι → ℝ) (S : ℝ → ℝ)
    (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (A : Ω → Matrix ι ι ℂ) : Prop :=
  ∀ idx : Fin q → ι, Function.Injective idx →
    ensembleAvg (fun ω ↦ ∏ r : Fin q, A ω (idx r) (idx (r + 1))) =
      (Real.exp (-((q - 1 : ℕ) : ℝ) * S (avgEnergy E idx)) : ℂ) * F_q (avgEnergy E idx)
        (fun m ↦ omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
          (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩))
@[simp] theorem satisfiesETHq_iff {Ω ι : Type*} [MeasureSpace Ω] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (S : ℝ → ℝ) (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) (A : Ω → Matrix ι ι ℂ) :
    SatisfiesETHq E S F_q A ↔ ∀ idx : Fin q → ι, Function.Injective idx →
      ensembleAvg (fun ω ↦ ∏ r : Fin q, A ω (idx r) (idx (r + 1))) =
        (Real.exp (-((q - 1 : ℕ) : ℝ) * S (avgEnergy E idx)) : ℂ) * F_q (avgEnergy E idx)
          (fun m ↦ omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
            (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) := by rw [SatisfiesETHq]
theorem satisfiesETHq_def {Ω ι : Type*} [MeasureSpace Ω] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (S : ℝ → ℝ) (F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ) :
    SatisfiesETHq (Ω := Ω) (q := q) E S F_q = fun A ↦ ∀ idx : Fin q → ι, Function.Injective idx →
      ensembleAvg (fun ω ↦ ∏ r : Fin q, A ω (idx r) (idx (r + 1))) =
        (Real.exp (-((q - 1 : ℕ) : ℝ) * S (avgEnergy E idx)) : ℂ) * F_q (avgEnergy E idx)
          (fun m ↦ omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
            (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) := by ext A; rw [satisfiesETHq_iff]

/-- Repeated-vertex cactus ETH factorization ansatz across two simple loops joined solely at
`idx₁ 0 = idx₂ 0`. -/
def SatisfiesETHFactorization {Ω ι : Type*} [MeasureSpace Ω] (A : Ω → Matrix ι ι ℂ) : Prop :=
  ∀ (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] (idx₁ : Fin p₁ → ι) (idx₂ : Fin p₂ → ι),
    Function.Injective idx₁ → Function.Injective idx₂ →
    (∀ a b, idx₁ a = idx₂ b → a = 0 ∧ b = 0) → idx₁ 0 = idx₂ 0 →
      ensembleAvg (fun ω ↦ (∏ r, A ω (idx₁ r) (idx₁ (r + 1))) *
        ∏ r, A ω (idx₂ r) (idx₂ (r + 1))) =
        ensembleAvg (fun ω ↦ ∏ r, A ω (idx₁ r) (idx₁ (r + 1))) *
          ensembleAvg (fun ω ↦ ∏ r, A ω (idx₂ r) (idx₂ (r + 1)))
@[simp] theorem satisfiesETHFactorization_iff {Ω ι : Type*} [MeasureSpace Ω]
    (A : Ω → Matrix ι ι ℂ) : SatisfiesETHFactorization A ↔ ∀ (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂]
      (idx₁ : Fin p₁ → ι) (idx₂ : Fin p₂ → ι),
      Function.Injective idx₁ → Function.Injective idx₂ →
      (∀ a b, idx₁ a = idx₂ b → a = 0 ∧ b = 0) → idx₁ 0 = idx₂ 0 →
        ensembleAvg (fun ω ↦ (∏ r, A ω (idx₁ r) (idx₁ (r + 1))) *
          ∏ r, A ω (idx₂ r) (idx₂ (r + 1))) = ensembleAvg (fun ω ↦ ∏ r, A ω (idx₁ r)
            (idx₁ (r + 1))) * ensembleAvg (fun ω ↦ ∏ r, A ω (idx₂ r) (idx₂ (r + 1))) := by
  rw [SatisfiesETHFactorization]
theorem satisfiesETHFactorization_def {Ω ι : Type*} [MeasureSpace Ω] :
    (SatisfiesETHFactorization : (Ω → Matrix ι ι ℂ) → Prop) = fun A ↦
      ∀ (p₁ p₂ : ℕ) [NeZero p₁] [NeZero p₂] (idx₁ : Fin p₁ → ι) (idx₂ : Fin p₂ → ι),
        Function.Injective idx₁ → Function.Injective idx₂ →
        (∀ a b, idx₁ a = idx₂ b → a = 0 ∧ b = 0) → idx₁ 0 = idx₂ 0 →
          ensembleAvg (fun ω ↦ (∏ r, A ω (idx₁ r) (idx₁ (r + 1))) *
            ∏ r, A ω (idx₂ r) (idx₂ (r + 1))) = ensembleAvg (fun ω ↦ ∏ r, A ω (idx₁ r)
              (idx₁ (r + 1))) * ensembleAvg (fun ω ↦ ∏ r, A ω (idx₂ r) (idx₂ (r + 1))) := by
  ext A; rw [satisfiesETHFactorization_iff]

/-- Compatibility between `SatisfiesETHq` at $q = 2$ and `SatisfiesETH2`. -/
theorem satisfiesETHq_two_of_satisfiesETH2 {Ω ι : Type*} [MeasureSpace Ω]
    {E : ι → ℝ} {S : ℝ → ℝ} {A_diag : ℝ → ℂ} {F₂ : ℝ → ℝ → ℂ} {A : Ω → Matrix ι ι ℂ}
    (h : SatisfiesETH2 E S A_diag F₂ A) :
    SatisfiesETHq (q := 2) E S (fun e ω ↦ F₂ e (ω 0)) A := by
  rw [satisfiesETHq_iff]; intro idx hinj
  have h01 := h.2 (idx 0) (idx 1) (hinj.ne (by decide))
  have havg : avgEnergy E idx = (E (idx 0) + E (idx 1)) / 2 := by
    simp [avgEnergy_apply, Fin.sum_univ_two]
  have hprod : ∀ ω, (∏ r : Fin 2, A ω (idx r) (idx (r + 1))) =
      A ω (idx 0) (idx 1) * A ω (idx 1) (idx 0) := fun ω ↦ Fin.prod_univ_two _
  simp_rw [hprod, havg]; rw [show (-((2 - 1 : ℕ) : ℝ) * S ((E (idx 0) + E (idx 1)) / 2)) =
    -S ((E (idx 0) + E (idx 1)) / 2) by norm_num, h01, mul_comm]; rfl

/-- Free cumulants equal ETH cumulants via Möbius inversion on $NC(q)$. -/
theorem freeCumulant_eq_ethCumulant_of_ncExpansion {M : Type*} [Monoid M] {q : ℕ} [NeZero q]
    (φbar : M → ℂ) (a : Fin q → M) (kETH : Finset (Fin q) → ℂ)
    (hexp : ∀ X ⊆ (Finset.univ : Finset (Fin q)), X.Nonempty → φbar ((X.sort.map a).prod) =
      ∑ π : TauCeti.NoncrossingPartition X, ∏ C ∈ π.1.parts, kETH C) :
    TauCeti.freeCumulant φbar a Finset.univ = kETH Finset.univ :=
  TauCeti.freeCumulant_eq_of_forall_apply_prod_eq_sum_prod φbar a kETH hexp Finset.univ_nonempty

/-- The ensemble-averaged Gibbs state on random matrix observables `Ω → Matrix ι ι ℂ`. -/
noncomputable def thermalEnsembleState {Ω ι : Type*} [MeasureSpace Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) (X : Ω → Matrix ι ι ℂ) : ℂ :=
  ensembleAvg (fun ω ↦
    Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β (X ω))
@[simp] theorem thermalEnsembleState_apply {Ω ι : Type*} [MeasureSpace Ω] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (E : ι → ℝ) (β : ℝ) (X : Ω → Matrix ι ι ℂ) :
    thermalEnsembleState E β X = ensembleAvg (fun ω ↦
      Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β (X ω)) := by
  rw [thermalEnsembleState]
theorem thermalEnsembleState_def {Ω ι : Type*} [MeasureSpace Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (E : ι → ℝ) (β : ℝ) : thermalEnsembleState (Ω := Ω) E β = fun X ↦ ensembleAvg
      (fun ω ↦ Matrix.gibbsState (hamiltonianMatrix E) (isHermitian_hamiltonianMatrix E) β (X ω)) :=
  by ext X; exact thermalEnsembleState_apply E β X

private lemma sort_map_eq_list_ofFn_comp {α β : Type*} [LinearOrder α] (X : Finset α)
    (f : α → β) : (X.sort.map f) = List.ofFn (f ∘ X.orderEmbOfFin rfl) := by
  refine List.ext_getElem (by simp [Finset.length_sort]) fun i hi _ ↦ ?_
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, Finset.orderEmbOfFin_apply]
  rfl

/-- Thermal free cumulants equal ETH loop cumulants via Möbius inversion on $NC(q)$. -/
theorem freeCumulant_thermal_eq_ethLoopCumulant {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [NeZero q] (E : ι → ℝ)
    (A : Ω → Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) (kETH : Finset (Fin q) → ℂ)
    (hexp : ∀ X ⊆ (Finset.univ : Finset (Fin q)), X.Nonempty →
      ensembleAvg (fun ω ↦ thermalCorrelator E (A ω) β (t ∘ X.orderEmbOfFin rfl)) =
        ∑ π : TauCeti.NoncrossingPartition X, ∏ C ∈ π.1.parts, kETH C) :
    TauCeti.freeCumulant (thermalEnsembleState E β)
      (fun r ω ↦ heisenbergEvolve E (A ω) (t r)) Finset.univ = kETH Finset.univ := by
  refine freeCumulant_eq_ethCumulant_of_ncExpansion (thermalEnsembleState E β) _ kETH
    fun X hXsub hXne ↦ ?_
  have hprod : ∀ ω, ((X.sort.map (fun r ω' ↦ heisenbergEvolve E (A ω') (t r))).prod) ω =
      (List.ofFn (fun j : Fin #X ↦ heisenbergEvolve E (A ω) ((t ∘ X.orderEmbOfFin rfl) j))).prod :=
    fun ω ↦ by
      have heval : ((X.sort.map (fun r ω' ↦ heisenbergEvolve E (A ω') (t r))).prod) ω =
          (X.sort.map (fun r ↦ heisenbergEvolve E (A ω) (t r))).prod := by
        induction X.sort with | nil => simp | cons a l ih => simp [ih]
      rw [heval, sort_map_eq_list_ofFn_comp]; rfl
  have hstate : thermalEnsembleState E β
      (X.sort.map (fun r ω ↦ heisenbergEvolve E (A ω) (t r))).prod =
      ensembleAvg (fun ω ↦ thermalCorrelator E (A ω) β (t ∘ X.orderEmbOfFin rfl)) := by
    rw [thermalEnsembleState_apply]; congr 1; ext ω; rw [hprod ω, thermalCorrelator_eq_gibbsState]
  exact hstate.trans (hexp X hXsub hXne)

/-- The contribution of index-kernel partition `P` to the $q$-point thermal correlator. -/
noncomputable def finPartitionTerm {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) : ℂ :=
  (1 / (partitionFunction E β : ℂ)) * ∑ idx : Fin q → ι with kernelPartition idx = P,
    (Real.exp (-β * E (idx 0)) : ℂ) * ∏ r : Fin q,
      Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
        A (idx r) (idx (r + 1))
@[simp] theorem finPartitionTerm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    [NeZero q] (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    finPartitionTerm E A β t P = (1 / (partitionFunction E β : ℂ)) *
      ∑ idx : Fin q → ι with kernelPartition idx = P, (Real.exp (-β * E (idx 0)) : ℂ) * ∏ r,
        Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
          A (idx r) (idx (r + 1)) := by rw [finPartitionTerm]
theorem finPartitionTerm_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (E : ι → ℝ) (A : Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ) :
    finPartitionTerm E A β t = fun P ↦ (1 / (partitionFunction E β : ℂ)) *
      ∑ idx : Fin q → ι with kernelPartition idx = P, (Real.exp (-β * E (idx 0)) : ℂ) * ∏ r,
        Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
          A (idx r) (idx (r + 1)) := by ext P; exact finPartitionTerm_apply E A β t P

private lemma integrable_finPartitionTerm {Ω ι : Type*} [MeasureSpace Ω] [Fintype ι]
    [DecidableEq ι] {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Ω → Matrix ι ι ℂ) (β : ℝ) (t : Fin q → ℝ)
    (hint : ∀ idx : Fin q → ι, Integrable (fun ω ↦ ∏ r : Fin q, A ω (idx r) (idx (r + 1))))
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    Integrable (fun ω ↦ finPartitionTerm E (A ω) β t P) := by
  simp_rw [finPartitionTerm_apply]; refine Integrable.const_mul (integrable_finsetSum _ fun idx _ ↦
    ?_) _
  have heq : (fun ω ↦ (Real.exp (-β * E (idx 0)) : ℂ) * ∏ r : Fin q,
      Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ)) *
        A ω (idx r) (idx (r + 1))) = fun ω ↦ ((Real.exp (-β * E (idx 0)) : ℂ) * ∏ r : Fin q,
        Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))) *
        ∏ r : Fin q, A ω (idx r) (idx (r + 1)) := by ext ω; rw [Finset.prod_mul_distrib, mul_assoc]
  rw [heq]; exact (hint idx).const_mul _

/-- Finite-$N$ ensemble-averaged $4$-point loop reduction for zero-diagonal observables. -/
theorem thermalCorrelator_fin4_ensemble_eq {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (A : Ω → Matrix ι ι ℂ)
    (hdiag : ∀ ω i, A ω i i = 0) (β : ℝ) (t : Fin 4 → ℝ)
    (hint : ∀ idx : Fin 4 → ι, Integrable (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1)))) :
    ensembleAvg (fun ω ↦ thermalCorrelator E (A ω) β t) =
      ensembleAvg (fun ω ↦ ethLoopCumulant E (A ω) β t) +
        ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t fin4Pair02) +
        ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t fin4Pair13) +
        ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t fin4Cross0213) := by
  have hpoint : ∀ ω, thermalCorrelator E (A ω) β t = ethLoopCumulant E (A ω) β t +
      finPartitionTerm E (A ω) β t fin4Pair02 + finPartitionTerm E (A ω) β t fin4Pair13 +
      finPartitionTerm E (A ω) β t fin4Cross0213 := fun ω ↦ by
    simpa [finPartitionTerm_apply] using
      thermalCorrelator_fin4_eq_sum_surviving_partitions E (hdiag ω) β t
  have hbot : Integrable (fun ω ↦ ethLoopCumulant E (A ω) β t) := by
    simp_rw [show ∀ ω, ethLoopCumulant E (A ω) β t = finPartitionTerm E (A ω) β t ⊥ from
      fun ω ↦ by rw [finPartitionTerm_apply, bot_finpartition_term_eq_ethLoopCumulant]]
    exact integrable_finPartitionTerm E A β t hint ⊥
  have h02 := integrable_finPartitionTerm E A β t hint fin4Pair02
  have h13 := integrable_finPartitionTerm E A β t hint fin4Pair13
  have hc := integrable_finPartitionTerm E A β t hint fin4Cross0213
  have h1 := integral_add hbot h02; have h2 := integral_add (hbot.add h02) h13
  have h3 := integral_add ((hbot.add h02).add h13) hc
  simp only [Pi.add_apply] at h1 h2 h3; simp only [ensembleAvg_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), h3, h2, h1]

/-- Distinct-level $A_{ij} A_{ji} = A_{ji} A_{ij}$ symmetry implies $F_2(E^+, -\omega) =
F_2(E^+, \omega)$ on distinct energy pairs in `SatisfiesETH2`. -/
theorem satisfiesETH2_even_of_distinct {Ω ι : Type*} [MeasureSpace Ω]
    {E : ι → ℝ} {S : ℝ → ℝ} {A_diag : ℝ → ℂ} {F₂ : ℝ → ℝ → ℂ} {A : Ω → Matrix ι ι ℂ}
    (h : SatisfiesETH2 E S A_diag F₂ A) {i j : ι} (hij : i ≠ j) :
    F₂ ((E i + E j) / 2) (omega E i j) = F₂ ((E i + E j) / 2) (-omega E i j) := by
  have h1 := h.2 i j hij
  have h2 := h.2 j i hij.symm
  have havg_eq : ensembleAvg (fun ω ↦ A ω i j * A ω j i) =
      ensembleAvg (fun ω ↦ A ω j i * A ω i j) := by
    simp_rw [mul_comm]
  rw [h1, h2, show (E j + E i) / 2 = (E i + E j) / 2 by ring,
    show omega E j i = -omega E i j by rw [omega_antisymm]] at havg_eq
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) havg_eq

/-- Ensemble-averaged $q$-point ETH loop cumulant evaluated via `SatisfiesETHq`. -/
theorem ensembleAvg_ethLoopCumulant_eq {Ω ι : Type*} [MeasureSpace Ω] [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {E : ι → ℝ} {S : ℝ → ℝ} {F_q : ℝ → (Fin (q - 1) → ℝ) → ℂ}
    {A : Ω → Matrix ι ι ℂ} (h : SatisfiesETHq (q := q) E S F_q A) (β : ℝ) (t : Fin q → ℝ)
    (hint : ∀ idx : Fin q → ι, Function.Injective idx →
      Integrable (fun ω ↦ ∏ r : Fin q, A ω (idx r) (idx (r + 1)))) :
    ensembleAvg (fun ω ↦ ethLoopCumulant E (A ω) β t) =
      (1 / (partitionFunction E β : ℂ)) *
        ∑ idx : Fin q → ι with Function.Injective idx,
          (Real.exp (-β * E (idx 0) - ((q - 1 : ℕ) : ℝ) * S (avgEnergy E idx)) : ℂ) *
            (∏ r : Fin q,
              Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))) *
            F_q (avgEnergy E idx)
              (fun m ↦ omega E (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
                (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) := by
  let w : (Fin q → ι) → ℂ := fun idx ↦ (Real.exp (-β * E (idx 0)) : ℂ) *
    ∏ r : Fin q, Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))
  have hint_term : ∀ idx ∈ Finset.univ.filter (Function.Injective : (Fin q → ι) → Prop),
      Integrable (fun ω ↦ w idx * ∏ r : Fin q, A ω (idx r) (idx (r + 1))) := fun idx hidx ↦
    (hint idx (Finset.mem_filter.mp hidx).2).const_mul (w idx)
  have hpt : ∀ ω, ethLoopCumulant E (A ω) β t = (1 / (partitionFunction E β : ℂ)) *
      ∑ idx : Fin q → ι with Function.Injective idx,
        w idx * ∏ r : Fin q, A ω (idx r) (idx (r + 1)) := fun ω ↦ by
    rw [ethLoopCumulant_apply]; congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [w]; rw [Finset.prod_mul_distrib, mul_assoc]
  rw [ensembleAvg_apply, integral_congr_ae (.of_forall hpt), integral_const_mul,
    integral_finsetSum _ hint_term]
  congr 1; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  have hinj : Function.Injective idx := (Finset.mem_filter.mp hidx).2
  rw [integral_const_mul]
  change w idx * ensembleAvg (fun ω ↦ ∏ r : Fin q, A ω (idx r) (idx (r + 1))) = _
  rw [h idx hinj]; dsimp only [w]
  rw [show -β * E (idx 0) - ((q - 1 : ℕ) : ℝ) * S (avgEnergy E idx) =
      -β * E (idx 0) + -((q - 1 : ℕ) : ℝ) * S (avgEnergy E idx) by ring,
    Real.exp_add, Complex.ofReal_mul]
  ring

private lemma kernelPartition_eq_fin4Pair02_iff {ι : Type*} [DecidableEq ι] (idx : Fin 4 → ι) :
    kernelPartition idx = fin4Pair02 ↔
      idx 0 = idx 2 ∧ idx 0 ≠ idx 1 ∧ idx 0 ≠ idx 3 ∧ idx 1 ≠ idx 3 := by
  constructor
  · intro h
    have hp0 := congrArg (fun P : Finpartition _ ↦ (0 : Fin 4) ∈ P.part 0) h
    have hp2 := congrArg (fun P : Finpartition _ ↦ (2 : Fin 4) ∈ P.part 0) h
    have hp1 := congrArg (fun P : Finpartition _ ↦ (1 : Fin 4) ∈ P.part 0) h
    have hp3 := congrArg (fun P : Finpartition _ ↦ (3 : Fin 4) ∈ P.part 0) h
    have hp13 := congrArg (fun P : Finpartition _ ↦ (3 : Fin 4) ∈ P.part 1) h
    have h0_eq : fin4Pair02.part 0 = {0, 2} :=
      fin4Pair02.part_eq_of_mem (by simp) (by decide)
    have h1_eq : fin4Pair02.part 1 = {1} :=
      fin4Pair02.part_eq_of_mem (by simp) (by decide)
    simp only [mem_part_kernelPartition_iff, h0_eq, h1_eq, Finset.mem_insert,
      Finset.mem_singleton] at hp0 hp2 hp1 hp3 hp13
    exact ⟨hp2.mpr (by decide), fun h01 ↦ by simp [h01] at hp1,
      fun h03 ↦ by simp [h03] at hp3, fun h13 ↦ by simp [h13] at hp13⟩
  · rintro ⟨h02, h01, h03, h13⟩
    refine Finpartition.ext_of_part fun a _ ↦ ?_
    fin_cases a
    · have h0 : fin4Pair02.part 0 = {0, 2} := fin4Pair02.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 0 = fin4Pair02.part 0
      rw [h0]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h1 : fin4Pair02.part 1 = {1} := fin4Pair02.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 1 = fin4Pair02.part 1
      rw [h1]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h2 : fin4Pair02.part 2 = {0, 2} := fin4Pair02.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 2 = fin4Pair02.part 2
      rw [h2]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h3 : fin4Pair02.part 3 = {3} := fin4Pair02.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 3 = fin4Pair02.part 3
      rw [h3]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind

private lemma kernelPartition_eq_fin4Pair13_iff {ι : Type*} [DecidableEq ι] (idx : Fin 4 → ι) :
    kernelPartition idx = fin4Pair13 ↔
      idx 1 = idx 3 ∧ idx 0 ≠ idx 1 ∧ idx 0 ≠ idx 2 ∧ idx 1 ≠ idx 2 := by
  constructor
  · intro h
    have hp1 := congrArg (fun P : Finpartition _ ↦ (3 : Fin 4) ∈ P.part 1) h
    have hp01 := congrArg (fun P : Finpartition _ ↦ (1 : Fin 4) ∈ P.part 0) h
    have hp02 := congrArg (fun P : Finpartition _ ↦ (2 : Fin 4) ∈ P.part 0) h
    have hp12 := congrArg (fun P : Finpartition _ ↦ (2 : Fin 4) ∈ P.part 1) h
    have h0_eq : fin4Pair13.part 0 = {0} := fin4Pair13.part_eq_of_mem (by simp) (by decide)
    have h1_eq : fin4Pair13.part 1 = {1, 3} := fin4Pair13.part_eq_of_mem (by simp) (by decide)
    simp only [mem_part_kernelPartition_iff, h0_eq, h1_eq, Finset.mem_insert,
      Finset.mem_singleton] at hp1 hp01 hp02 hp12
    exact ⟨hp1.mpr (by decide), fun h01 ↦ by simp [h01] at hp01,
      fun h02 ↦ by simp [h02] at hp02, fun h12 ↦ by simp [h12] at hp12⟩
  · rintro ⟨h13, h01, h02, h12⟩
    refine Finpartition.ext_of_part fun a _ ↦ ?_
    fin_cases a
    · have h0 : fin4Pair13.part 0 = {0} := fin4Pair13.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 0 = fin4Pair13.part 0
      rw [h0]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h1 : fin4Pair13.part 1 = {1, 3} := fin4Pair13.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 1 = fin4Pair13.part 1
      rw [h1]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h2 : fin4Pair13.part 2 = {2} := fin4Pair13.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 2 = fin4Pair13.part 2
      rw [h2]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h3 : fin4Pair13.part 3 = {1, 3} := fin4Pair13.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 3 = fin4Pair13.part 3
      rw [h3]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind

private lemma kernelPartition_eq_fin4Cross0213_iff {ι : Type*} [DecidableEq ι] (idx : Fin 4 → ι) :
    kernelPartition idx = fin4Cross0213 ↔
      idx 0 = idx 2 ∧ idx 1 = idx 3 ∧ idx 0 ≠ idx 1 := by
  constructor
  · intro h
    have hp02 := congrArg (fun P : Finpartition _ ↦ (2 : Fin 4) ∈ P.part 0) h
    have hp13 := congrArg (fun P : Finpartition _ ↦ (3 : Fin 4) ∈ P.part 1) h
    have hp01 := congrArg (fun P : Finpartition _ ↦ (1 : Fin 4) ∈ P.part 0) h
    have h0_eq : fin4Cross0213.part 0 = {0, 2} :=
      fin4Cross0213.part_eq_of_mem (by simp) (by decide)
    have h1_eq : fin4Cross0213.part 1 = {1, 3} :=
      fin4Cross0213.part_eq_of_mem (by simp) (by decide)
    simp only [mem_part_kernelPartition_iff, h0_eq, h1_eq, Finset.mem_insert,
      Finset.mem_singleton] at hp02 hp13 hp01
    exact ⟨hp02.mpr (by decide), hp13.mpr (by decide), fun h01 ↦ by simp [h01] at hp01⟩
  · rintro ⟨h02, h13, h01⟩
    refine Finpartition.ext_of_part fun a _ ↦ ?_
    fin_cases a
    · have h0 : fin4Cross0213.part 0 = {0, 2} :=
        fin4Cross0213.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 0 = fin4Cross0213.part 0
      rw [h0]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h1 : fin4Cross0213.part 1 = {1, 3} :=
        fin4Cross0213.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 1 = fin4Cross0213.part 1
      rw [h1]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h2 : fin4Cross0213.part 2 = {0, 2} :=
        fin4Cross0213.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 2 = fin4Cross0213.part 2
      rw [h2]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind
    · have h3 : fin4Cross0213.part 3 = {1, 3} :=
        fin4Cross0213.part_eq_of_mem (by simp) (by decide)
      change (kernelPartition idx).part 3 = fin4Cross0213.part 3
      rw [h3]; ext b; rw [mem_part_kernelPartition_iff]; fin_cases b <;> simp <;> grind

private lemma integrable_finPartitionTerm_const_prod {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (E : ι → ℝ) (A : Ω → Matrix ι ι ℂ)
    (β : ℝ) (t : Fin q → ℝ)
    (hint : ∀ idx : Fin q → ι, Integrable (fun ω ↦ ∏ r : Fin q, A ω (idx r) (idx (r + 1))))
    (P : Finpartition (Finset.univ : Finset (Fin q))) :
    ∀ idx ∈ Finset.univ.filter (fun idx : Fin q → ι ↦ kernelPartition idx = P),
      Integrable (fun ω ↦ ((Real.exp (-β * E (idx 0)) : ℂ) * ∏ r : Fin q,
        Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))) *
        ∏ r : Fin q, A ω (idx r) (idx (r + 1))) := fun idx _ ↦ (hint idx).const_mul _

private lemma ensembleAvg_finPartitionTerm_eq {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (A : Ω → Matrix ι ι ℂ) (β : ℝ) (t : Fin 4 → ℝ)
    (hint : ∀ idx : Fin 4 → ι, Integrable (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1))))
    (P : Finpartition (Finset.univ : Finset (Fin 4))) :
    ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t P) =
      (1 / (partitionFunction E β : ℂ)) * ∑ idx : Fin 4 → ι with kernelPartition idx = P,
        ((Real.exp (-β * E (idx 0)) : ℂ) * ∏ r : Fin 4,
          Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))) *
          ensembleAvg (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1))) := by
  let w : (Fin 4 → ι) → ℂ := fun idx ↦ (Real.exp (-β * E (idx 0)) : ℂ) *
    ∏ r : Fin 4, Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))
  have hpt : ∀ ω, finPartitionTerm E (A ω) β t P = (1 / (partitionFunction E β : ℂ)) *
      ∑ idx : Fin 4 → ι with kernelPartition idx = P,
        w idx * ∏ r : Fin 4, A ω (idx r) (idx (r + 1)) := fun ω ↦ by
    rw [finPartitionTerm_apply]; congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [w]; rw [Finset.prod_mul_distrib, mul_assoc]
  rw [ensembleAvg_apply, integral_congr_ae (.of_forall hpt), integral_const_mul,
    integral_finsetSum _ (integrable_finPartitionTerm_const_prod E A β t hint P)]
  congr 1; refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [integral_const_mul]; rfl

private lemma ensembleAvg_finPartitionTerm_congr_prod {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (A : Ω → Matrix ι ι ℂ) (β : ℝ) (t : Fin 4 → ℝ)
    (hint : ∀ idx : Fin 4 → ι, Integrable (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1))))
    (P : Finpartition (Finset.univ : Finset (Fin 4))) (g : (Fin 4 → ι) → ℂ)
    (hg : ∀ idx : Fin 4 → ι, kernelPartition idx = P →
      ensembleAvg (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1))) = g idx) :
    ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t P) =
      (1 / (partitionFunction E β : ℂ)) * ∑ idx : Fin 4 → ι with kernelPartition idx = P,
        ((Real.exp (-β * E (idx 0)) : ℂ) * ∏ r : Fin 4,
          Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))) * g idx := by
  rw [ensembleAvg_finPartitionTerm_eq E A β t hint P]
  congr 1
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [hg idx (Finset.mem_filter.mp hidx).2]

private lemma prod_exp_omega_fin4 {ι : Type*} (E : ι → ℝ) (t : Fin 4 → ℝ) (idx : Fin 4 → ι) :
    (∏ r : Fin 4, Complex.exp (Complex.I * ((omega E (idx r) (idx (r + 1)) * t r : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((omega E (idx 0) (idx 1) * t 0 +
        omega E (idx 1) (idx 2) * t 1 + omega E (idx 2) (idx 3) * t 2 +
        omega E (idx 3) (idx 0) * t 3 : ℝ) : ℂ)) := by
  rw [Fin.prod_univ_four, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  simp only [Fin.zero_add, Fin.isValue, Fin.reduceAdd]
  congr 1; push_cast; ring

/-- Ensemble average of `fin4Pair02` via `SatisfiesETH2` and cactus `SatisfiesETHFactorization`. -/
theorem ensembleAvg_finPartitionTerm_fin4Pair02_eq {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] {E : ι → ℝ} {S : ℝ → ℝ} {A_diag : ℝ → ℂ} {F₂ : ℝ → ℝ → ℂ}
    {A : Ω → Matrix ι ι ℂ} (h2 : SatisfiesETH2 E S A_diag F₂ A)
    (hfac : SatisfiesETHFactorization A) (β : ℝ) (t : Fin 4 → ℝ)
    (hint : ∀ idx : Fin 4 → ι, Integrable (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1)))) :
    ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t fin4Pair02) =
      (1 / (partitionFunction E β : ℂ)) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (Real.exp (-β * E i - S ((E i + E j) / 2) - S ((E i + E k) / 2)) : ℂ) *
            Complex.exp (Complex.I *
              ((omega E i j * (t 0 - t 1) + omega E i k * (t 2 - t 3) : ℝ) : ℂ)) *
            (F₂ ((E i + E j) / 2) (omega E i j) * F₂ ((E i + E k) / 2) (omega E i k)) := by
  rw [ensembleAvg_finPartitionTerm_congr_prod E A β t hint fin4Pair02
    (fun idx ↦ (F₂ ((E (idx 0) + E (idx 1)) / 2) (omega E (idx 0) (idx 1)) *
        (Real.exp (-S ((E (idx 0) + E (idx 1)) / 2)) : ℂ)) *
      (F₂ ((E (idx 0) + E (idx 3)) / 2) (omega E (idx 0) (idx 3)) *
        (Real.exp (-S ((E (idx 0) + E (idx 3)) / 2)) : ℂ)))
    fun idx hidx ↦ by
      obtain ⟨h02, h01, h03, h13⟩ := (kernelPartition_eq_fin4Pair02_iff idx).mp hidx
      let idx₁ : Fin 2 → ι := ![idx 0, idx 1]
      let idx₂ : Fin 2 → ι := ![idx 0, idx 3]
      have hinj1 : Function.Injective idx₁ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd hab h01 | exact absurd hab.symm h01
      have hinj2 : Function.Injective idx₂ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd hab h03 | exact absurd hab.symm h03
      have hdisj : ∀ a b, idx₁ a = idx₂ b → a = 0 ∧ b = 0 := fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact ⟨rfl, rfl⟩
        · change idx 0 = idx 3 at hab; exact absurd hab h03
        · change idx 1 = idx 0 at hab; exact absurd hab.symm h01
        · change idx 1 = idx 3 at hab; exact absurd hab h13
      have hprod_eq : ∀ ω, (∏ r : Fin 4, A ω (idx r) (idx (r + 1))) =
          (∏ r : Fin 2, A ω (idx₁ r) (idx₁ (r + 1))) *
            (∏ r : Fin 2, A ω (idx₂ r) (idx₂ (r + 1))) := fun ω ↦ by
        rw [Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [idx₁, idx₂, Fin.zero_add, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
          Matrix.cons_val_one, h02, mul_assoc]
      simp_rw [hprod_eq]
      rw [hfac 2 2 idx₁ idx₂ hinj1 hinj2 hdisj rfl]
      simp_rw [Fin.prod_univ_two]
      simp only [idx₁, idx₂, Fin.zero_add, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [h2.2 (idx 0) (idx 1) h01, h2.2 (idx 0) (idx 3) h03]]
  let S₃ : Finset (ι × ι × ι) := Finset.univ.sigma (fun i ↦
      (Finset.univ.erase i).sigma (fun j ↦ (Finset.univ.erase i).erase j)) |>.map
    ⟨fun ⟨i, j, k⟩ ↦ (i, j, k), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl⟩
  have htriple : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      (Real.exp (-β * E i - S ((E i + E j) / 2) - S ((E i + E k) / 2)) : ℂ) *
        Complex.exp (Complex.I *
          ((omega E i j * (t 0 - t 1) + omega E i k * (t 2 - t 3) : ℝ) : ℂ)) *
        (F₂ ((E i + E j) / 2) (omega E i j) * F₂ ((E i + E k) / 2) (omega E i k))) =
      ∑ p ∈ S₃,
        (Real.exp (-β * E p.1 - S ((E p.1 + E p.2.1) / 2) - S ((E p.1 + E p.2.2) / 2)) : ℂ) *
          Complex.exp (Complex.I *
            ((omega E p.1 p.2.1 * (t 0 - t 1) + omega E p.1 p.2.2 * (t 2 - t 3) : ℝ) : ℂ)) *
          (F₂ ((E p.1 + E p.2.1) / 2) (omega E p.1 p.2.1) *
            F₂ ((E p.1 + E p.2.2) / 2) (omega E p.1 p.2.2)) := by
    dsimp only [S₃]; symm; rw [Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_sigma]; rfl
  rw [htriple]
  refine congrArg _ (Finset.sum_bij (fun idx _ ↦ (idx 0, idx 1, idx 3)) ?_ ?_ ?_ ?_)
  · intro idx hidx
    obtain ⟨_, h01, h03, h13⟩ :=
      (kernelPartition_eq_fin4Pair02_iff idx).mp (Finset.mem_filter.mp hidx).2
    simp only [S₃, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
      true_and, and_true]
    exact ⟨⟨idx 0, idx 1, idx 3⟩, ⟨h01.symm, h13.symm, h03.symm⟩, rfl⟩
  · intro a ha b hb hab
    obtain ⟨ha02, _⟩ := (kernelPartition_eq_fin4Pair02_iff a).mp (Finset.mem_filter.mp ha).2
    obtain ⟨hb02, _⟩ := (kernelPartition_eq_fin4Pair02_iff b).mp (Finset.mem_filter.mp hb).2
    have h0 : a 0 = b 0 := congrArg Prod.fst hab
    have h1 : a 1 = b 1 := congrArg (fun p ↦ p.2.1) hab
    have h3 : a 3 = b 3 := congrArg (fun p ↦ p.2.2) hab
    ext r; fin_cases r <;>
      first | exact h0 | exact h1 | exact (ha02.symm.trans h0).trans hb02 | exact h3
  · intro p hp
    simp only [S₃, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
      true_and, and_true] at hp
    rcases hp with ⟨⟨i, j, k⟩, ⟨hji, hkj, hki⟩, rfl⟩
    refine ⟨![i, j, i, k], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (kernelPartition_eq_fin4Pair02_iff _).mpr ⟨rfl, hji.symm, hki.symm, hkj.symm⟩⟩, rfl⟩
  · intro idx hidx
    obtain ⟨h02, _⟩ := (kernelPartition_eq_fin4Pair02_iff idx).mp (Finset.mem_filter.mp hidx).2
    rw [prod_exp_omega_fin4]
    have hphase : omega E (idx 0) (idx 1) * t 0 + omega E (idx 1) (idx 2) * t 1 +
        omega E (idx 2) (idx 3) * t 2 + omega E (idx 3) (idx 0) * t 3 =
        omega E (idx 0) (idx 1) * (t 0 - t 1) + omega E (idx 0) (idx 3) * (t 2 - t 3) := by
      rw [← h02, omega_antisymm E (idx 1) (idx 0), omega_antisymm E (idx 3) (idx 0)]; ring
    rw [hphase, show -β * E (idx 0) - S ((E (idx 0) + E (idx 1)) / 2) -
        S ((E (idx 0) + E (idx 3)) / 2) =
        (-β * E (idx 0) + -S ((E (idx 0) + E (idx 1)) / 2)) +
          -S ((E (idx 0) + E (idx 3)) / 2) by ring, Real.exp_add, Real.exp_add,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring

/-- Ensemble average of `fin4Pair13` via `SatisfiesETH2` and cactus `SatisfiesETHFactorization`. -/
theorem ensembleAvg_finPartitionTerm_fin4Pair13_eq {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] {E : ι → ℝ} {S : ℝ → ℝ} {A_diag : ℝ → ℂ} {F₂ : ℝ → ℝ → ℂ}
    {A : Ω → Matrix ι ι ℂ} (h2 : SatisfiesETH2 E S A_diag F₂ A)
    (hfac : SatisfiesETHFactorization A) (β : ℝ) (t : Fin 4 → ℝ)
    (hint : ∀ idx : Fin 4 → ι, Integrable (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1)))) :
    ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t fin4Pair13) =
      (1 / (partitionFunction E β : ℂ)) * ∑ j : ι, ∑ i ∈ Finset.univ.erase j,
        ∑ k ∈ (Finset.univ.erase j).erase i,
          (Real.exp (-β * E i - S ((E i + E j) / 2) - S ((E j + E k) / 2)) : ℂ) *
            Complex.exp (Complex.I *
              ((omega E i j * (t 0 - t 3) + omega E j k * (t 1 - t 2) : ℝ) : ℂ)) *
            (F₂ ((E i + E j) / 2) (omega E i j) * F₂ ((E j + E k) / 2) (omega E j k)) := by
  rw [ensembleAvg_finPartitionTerm_congr_prod E A β t hint fin4Pair13
    (fun idx ↦ (F₂ ((E (idx 0) + E (idx 1)) / 2) (omega E (idx 0) (idx 1)) *
        (Real.exp (-S ((E (idx 0) + E (idx 1)) / 2)) : ℂ)) *
      (F₂ ((E (idx 1) + E (idx 2)) / 2) (omega E (idx 1) (idx 2)) *
        (Real.exp (-S ((E (idx 1) + E (idx 2)) / 2)) : ℂ)))
    fun idx hidx ↦ by
      obtain ⟨h13, h01, h02, h12⟩ := (kernelPartition_eq_fin4Pair13_iff idx).mp hidx
      let idx₁ : Fin 2 → ι := ![idx 1, idx 0]
      let idx₂ : Fin 2 → ι := ![idx 1, idx 2]
      have hinj1 : Function.Injective idx₁ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd hab h01.symm | exact absurd hab.symm h01.symm
      have hinj2 : Function.Injective idx₂ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd hab h12 | exact absurd hab.symm h12
      have hdisj : ∀ a b, idx₁ a = idx₂ b → a = 0 ∧ b = 0 := fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · exact ⟨rfl, rfl⟩
        · change idx 1 = idx 2 at hab; exact absurd hab h12
        · change idx 0 = idx 1 at hab; exact absurd hab h01
        · change idx 0 = idx 2 at hab; exact absurd hab h02
      have hprod_eq : ∀ ω, (∏ r : Fin 4, A ω (idx r) (idx (r + 1))) =
          (∏ r : Fin 2, A ω (idx₁ r) (idx₁ (r + 1))) *
            (∏ r : Fin 2, A ω (idx₂ r) (idx₂ (r + 1))) := fun ω ↦ by
        rw [Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [idx₁, idx₂, Fin.zero_add, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
          Matrix.cons_val_one, h13]; ring
      simp_rw [hprod_eq]
      rw [hfac 2 2 idx₁ idx₂ hinj1 hinj2 hdisj rfl]
      simp_rw [Fin.prod_univ_two]
      simp only [idx₁, idx₂, Fin.zero_add, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [show (fun ω ↦ A ω (idx 1) (idx 0) * A ω (idx 0) (idx 1)) =
          fun ω ↦ A ω (idx 0) (idx 1) * A ω (idx 1) (idx 0) by ext ω; ring,
        h2.2 (idx 0) (idx 1) h01, h2.2 (idx 1) (idx 2) h12]]
  let S₃ : Finset (ι × ι × ι) := Finset.univ.sigma (fun j ↦
      (Finset.univ.erase j).sigma (fun i ↦ (Finset.univ.erase j).erase i)) |>.map
    ⟨fun ⟨j, i, k⟩ ↦ (j, i, k), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl⟩
  have htriple : (∑ j : ι, ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
      (Real.exp (-β * E i - S ((E i + E j) / 2) - S ((E j + E k) / 2)) : ℂ) *
        Complex.exp (Complex.I *
          ((omega E i j * (t 0 - t 3) + omega E j k * (t 1 - t 2) : ℝ) : ℂ)) *
        (F₂ ((E i + E j) / 2) (omega E i j) * F₂ ((E j + E k) / 2) (omega E j k))) =
      ∑ p ∈ S₃,
        (Real.exp (-β * E p.2.1 - S ((E p.2.1 + E p.1) / 2) - S ((E p.1 + E p.2.2) / 2)) : ℂ) *
          Complex.exp (Complex.I *
            ((omega E p.2.1 p.1 * (t 0 - t 3) + omega E p.1 p.2.2 * (t 1 - t 2) : ℝ) : ℂ)) *
          (F₂ ((E p.2.1 + E p.1) / 2) (omega E p.2.1 p.1) *
            F₂ ((E p.1 + E p.2.2) / 2) (omega E p.1 p.2.2)) := by
    dsimp only [S₃]; symm; rw [Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sigma]; rfl
  rw [htriple]
  refine congrArg _ (Finset.sum_bij (fun idx _ ↦ (idx 1, idx 0, idx 2)) ?_ ?_ ?_ ?_)
  · intro idx hidx
    obtain ⟨_, h01, h02, h12⟩ :=
      (kernelPartition_eq_fin4Pair13_iff idx).mp (Finset.mem_filter.mp hidx).2
    simp only [S₃, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
      true_and, and_true]
    exact ⟨⟨idx 1, idx 0, idx 2⟩, ⟨h01, h02.symm, h12.symm⟩, rfl⟩
  · intro a ha b hb hab
    obtain ⟨ha13, _⟩ := (kernelPartition_eq_fin4Pair13_iff a).mp (Finset.mem_filter.mp ha).2
    obtain ⟨hb13, _⟩ := (kernelPartition_eq_fin4Pair13_iff b).mp (Finset.mem_filter.mp hb).2
    have h1 : a 1 = b 1 := congrArg Prod.fst hab
    have h0 : a 0 = b 0 := congrArg (fun p ↦ p.2.1) hab
    have h2 : a 2 = b 2 := congrArg (fun p ↦ p.2.2) hab
    ext r; fin_cases r <;>
      first | exact h0 | exact h1 | exact h2 | exact (ha13.symm.trans h1).trans hb13
  · intro p hp
    simp only [S₃, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
      true_and, and_true] at hp
    rcases hp with ⟨⟨j, i, k⟩, ⟨hij, hki, hkj⟩, rfl⟩
    refine ⟨![i, j, k, j], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (kernelPartition_eq_fin4Pair13_iff _).mpr ⟨rfl, hij, hki.symm, hkj.symm⟩⟩, rfl⟩
  · intro idx hidx
    obtain ⟨h13, _⟩ := (kernelPartition_eq_fin4Pair13_iff idx).mp (Finset.mem_filter.mp hidx).2
    rw [prod_exp_omega_fin4]
    have hphase : omega E (idx 0) (idx 1) * t 0 + omega E (idx 1) (idx 2) * t 1 +
        omega E (idx 2) (idx 3) * t 2 + omega E (idx 3) (idx 0) * t 3 =
        omega E (idx 0) (idx 1) * (t 0 - t 3) + omega E (idx 1) (idx 2) * (t 1 - t 2) := by
      rw [← h13, omega_antisymm E (idx 2) (idx 1), omega_antisymm E (idx 1) (idx 0)]; ring
    rw [hphase, show -β * E (idx 0) - S ((E (idx 0) + E (idx 1)) / 2) -
        S ((E (idx 1) + E (idx 2)) / 2) =
        (-β * E (idx 0) + -S ((E (idx 0) + E (idx 1)) / 2)) +
          -S ((E (idx 1) + E (idx 2)) / 2) by ring, Real.exp_add, Real.exp_add,
      Complex.ofReal_mul, Complex.ofReal_mul]
    ring

/-- Ensemble average of the non-cactus double-edge term `fin4Cross0213`. -/
theorem ensembleAvg_finPartitionTerm_fin4Cross0213_eq {Ω ι : Type*} [MeasureSpace Ω]
    [Fintype ι] [DecidableEq ι] (E : ι → ℝ) (A : Ω → Matrix ι ι ℂ) (β : ℝ) (t : Fin 4 → ℝ)
    (hint : ∀ idx : Fin 4 → ι, Integrable (fun ω ↦ ∏ r : Fin 4, A ω (idx r) (idx (r + 1)))) :
    ensembleAvg (fun ω ↦ finPartitionTerm E (A ω) β t fin4Cross0213) =
      (1 / (partitionFunction E β : ℂ)) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (Real.exp (-β * E i) : ℂ) *
          Complex.exp (Complex.I * ((omega E i j * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
          ensembleAvg (fun ω ↦ (A ω i j * A ω j i) ^ 2) := by
  rw [ensembleAvg_finPartitionTerm_congr_prod E A β t hint fin4Cross0213
    (fun idx ↦ ensembleAvg (fun ω ↦ (A ω (idx 0) (idx 1) * A ω (idx 1) (idx 0)) ^ 2))
    fun idx hidx ↦ by
      obtain ⟨h02, h13, _⟩ := (kernelPartition_eq_fin4Cross0213_iff idx).mp hidx
      have hprod_eq : ∀ ω, (∏ r : Fin 4, A ω (idx r) (idx (r + 1))) =
          (A ω (idx 0) (idx 1) * A ω (idx 1) (idx 0)) ^ 2 := fun ω ↦ by
        rw [Fin.prod_univ_four]; simp only [Fin.zero_add, Fin.isValue, Fin.reduceAdd]
        rw [← h02, ← h13]; ring
      simp_rw [hprod_eq]]
  let S₂ : Finset (ι × ι) := (Finset.univ.sigma fun i ↦ Finset.univ.erase i).map
    ⟨fun ⟨i, j⟩ ↦ (i, j), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  have hpair : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      (Real.exp (-β * E i) : ℂ) *
        Complex.exp (Complex.I * ((omega E i j * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
        ensembleAvg (fun ω ↦ (A ω i j * A ω j i) ^ 2)) =
      ∑ p ∈ S₂, (Real.exp (-β * E p.1) : ℂ) *
        Complex.exp (Complex.I * ((omega E p.1 p.2 * (t 0 - t 1 + t 2 - t 3) : ℝ) : ℂ)) *
        ensembleAvg (fun ω ↦ (A ω p.1 p.2 * A ω p.2 p.1) ^ 2) := by
    dsimp only [S₂]; symm; rw [Finset.sum_map, Finset.sum_sigma]; rfl
  rw [hpair]
  refine congrArg _ (Finset.sum_bij (fun idx _ ↦ (idx 0, idx 1)) ?_ ?_ ?_ ?_)
  · intro idx hidx
    obtain ⟨_, _, h01⟩ :=
      (kernelPartition_eq_fin4Cross0213_iff idx).mp (Finset.mem_filter.mp hidx).2
    simp only [S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
      true_and, and_true]
    exact ⟨⟨idx 0, idx 1⟩, h01.symm, rfl⟩
  · intro a ha b hb hab
    obtain ⟨ha02, ha13, _⟩ :=
      (kernelPartition_eq_fin4Cross0213_iff a).mp (Finset.mem_filter.mp ha).2
    obtain ⟨hb02, hb13, _⟩ :=
      (kernelPartition_eq_fin4Cross0213_iff b).mp (Finset.mem_filter.mp hb).2
    have h0 : a 0 = b 0 := congrArg Prod.fst hab
    have h1 : a 1 = b 1 := congrArg Prod.snd hab
    ext r; fin_cases r <;>
      first | exact h0 | exact h1 | exact (ha02.symm.trans h0).trans hb02 |
        exact (ha13.symm.trans h1).trans hb13
  · intro p hp
    simp only [S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
      true_and, and_true] at hp
    rcases p with ⟨i, j⟩
    obtain ⟨⟨i', j'⟩, hji, heq⟩ := hp
    cases heq
    refine ⟨![i', j', i', j'], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (kernelPartition_eq_fin4Cross0213_iff _).mpr ⟨rfl, rfl, hji.symm⟩⟩, rfl⟩
  · intro idx hidx
    obtain ⟨h02, h13, _⟩ :=
      (kernelPartition_eq_fin4Cross0213_iff idx).mp (Finset.mem_filter.mp hidx).2
    rw [prod_exp_omega_fin4]
    have hphase : omega E (idx 0) (idx 1) * t 0 + omega E (idx 1) (idx 2) * t 1 +
        omega E (idx 2) (idx 3) * t 2 + omega E (idx 3) (idx 0) * t 3 =
        omega E (idx 0) (idx 1) * (t 0 - t 1 + t 2 - t 3) := by
      rw [← h02, ← h13, omega_antisymm E (idx 1) (idx 0)]; ring
    rw [hphase]

end EthEnsemble

/-! ### 2. Multiplicative Consistency of ETH -/

section MultiplicativeConsistency

/-- Hidden-index algebraic split for a matrix product `(A₁ * A₂) i k`. -/
theorem matrix_mul_apply_split_endpoints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁ A₂ : Matrix ι ι ℂ) (i k : ι) :
    (A₁ * A₂) i k = A₁ i i * A₂ i k + (if i = k then 0 else A₁ i k * A₂ k k) +
      ∑ j : ι with j ≠ i ∧ j ≠ k, A₁ i j * A₂ j k := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte, add_zero, ne_eq, and_self]
    congr 1; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  · simp only [hik, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩),
      ← add_assoc]
    congr 1; exact Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl

/-- Diagonal hidden-index identity splitting off the repeated index `i`. -/
theorem matrix_mul_apply_diag_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁ A₂ : Matrix ι ι ℂ) (i : ι) :
    (∑ j : ι with j ≠ i, A₁ i j * A₂ j i) + A₁ i i * A₂ i i = (A₁ * A₂) i i := by
  have h := matrix_mul_apply_split_endpoints A₁ A₂ i i
  simp only [↓reduceIte, add_zero, ne_eq, and_self] at h; rw [h, add_comm]

/-- Diagonal product ETH bridge:
$\mathbb{E}[(A B)_{ii}] = \sum_{j \ne i} F_2(E_{ij}^+, \omega_{ij}) e^{-S(E_{ij}^+)} +
\mathbb{E}[A_{ii} B_{ii}]$. -/
theorem ensembleAvg_mul_diag_eq {Ω ι : Type*} [MeasureSpace Ω] [Fintype ι] [DecidableEq ι]
    {E : ι → ℝ} {S : ℝ → ℝ} {F₂ : ℝ → ℝ → ℂ} {A B : Ω → Matrix ι ι ℂ}
    (h : SatisfiesETH2Cross E S F₂ A B) (i : ι)
    (hint_off : ∀ j, j ≠ i → Integrable (fun ω ↦ A ω i j * B ω j i))
    (hint_diag : Integrable (fun ω ↦ A ω i i * B ω i i)) :
    ensembleAvg (fun ω ↦ (A ω * B ω) i i) =
      (∑ j : ι with j ≠ i,
        F₂ ((E i + E j) / 2) (omega E i j) * (Real.exp (-S ((E i + E j) / 2)) : ℂ)) +
      ensembleAvg (fun ω ↦ A ω i i * B ω i i) := by
  have hsplit : ∀ ω, (A ω * B ω) i i =
      (∑ j : ι with j ≠ i, A ω i j * B ω j i) + A ω i i * B ω i i := fun ω ↦
    (matrix_mul_apply_diag_split (A ω) (B ω) i).symm
  have hint_sum : Integrable (fun ω ↦ ∑ j : ι with j ≠ i, A ω i j * B ω j i) :=
    integrable_finsetSum _ fun j hj ↦ hint_off j (Finset.mem_filter.mp hj).2
  simp only [ensembleAvg_apply]
  rw [integral_congr_ae (.of_forall hsplit), integral_add hint_sum hint_diag,
    integral_finsetSum _ fun j hj ↦ hint_off j (Finset.mem_filter.mp hj).2]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact h i j (Finset.mem_filter.mp hj).2.symm

/-- General $n$-fold product cumulant consistency across surjective monotone groupings. -/
theorem freeCumulant_fiberProd_univ_eq_sum_prod {R A : Type*} [CommRing R] [Monoid A]
    {m n : ℕ} (φ : A → R) (a : Fin m → A) (f : Fin m → Fin n)
    (hf : Monotone f) (hsurj : Function.Surjective f) :
    TauCeti.freeCumulant φ (TauCeti.fiberProd a Finset.univ f) Finset.univ =
      ∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin m)) with
        π ⊔ TauCeti.NoncrossingPartition.comap (hf.monotoneOn _) ⊥ = ⊤,
        ∏ C ∈ π.1.parts, TauCeti.freeCumulant φ a C := by
  have hs : (Finset.univ : Finset (Fin m)).image f = Finset.univ := by ext y; simpa using hsurj y
  simpa only [hs] using TauCeti.freeCumulant_fiberProd_eq_sum_prod φ a
    (hf.monotoneOn (Finset.univ : Finset (Fin m)))

/-- Explicit $4$-to-$2$ multiplicative consistency identity over $NC(4)$. -/
theorem freeCumulant_pairProd_consistency_fin4 {R A : Type*} [CommRing R] [Monoid A]
    (φ : A → R) (a : Fin 4 → A) :
    φ ((a 0 * a 1) * (a 2 * a 3)) =
      TauCeti.freeCumulant φ (TauCeti.fiberProd a Finset.univ pairCollapse) Finset.univ +
        TauCeti.freeCumulant φ (fun _ : Fin 1 ↦ a 0 * a 1) Finset.univ *
          TauCeti.freeCumulant φ (fun _ : Fin 1 ↦ a 2 * a 3) Finset.univ ∧
      φ ((a 0 * a 1) * (a 2 * a 3)) =
        ∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)),
          ∏ C ∈ π.1.parts, TauCeti.freeCumulant φ a C := by
  have hsplit := card_nc4_sublattice_split
  have hsum : TauCeti.freeCumulant φ (TauCeti.fiberProd a Finset.univ pairCollapse) Finset.univ +
      TauCeti.freeCumulant φ (fun _ : Fin 1 ↦ a 0 * a 1) Finset.univ *
        TauCeti.freeCumulant φ (fun _ : Fin 1 ↦ a 2 * a 3) Finset.univ =
      ∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)),
        ∏ C ∈ π.1.parts, TauCeti.freeCumulant φ a C := by
    rw [freeCumulant_pairProd_two φ a, freeCumulant_pairProd_one_one φ a]
    have hdisj : Disjoint
        (Finset.univ.filter fun π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)) ↦
          π ⊔ pairFiberPartition = ⊤)
        (Finset.univ.filter fun π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)) ↦
          π ⊔ pairFiberPartition = pairFiberPartition) :=
      Finset.disjoint_left.mpr fun π h₁ h₂ ↦ by
        rw [Finset.mem_filter] at h₁ h₂
        have hne : pairFiberPartition ≠ ⊤ := fun heq ↦ by
          have h1 := hsplit.1; have h2 := hsplit.2.1; rw [heq] at h1 h2; omega
        exact hne (h₂.2.symm.trans h₁.2)
    have hunion :
        (Finset.univ.filter fun π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)) ↦
          π ⊔ pairFiberPartition = ⊤) ∪ (Finset.univ.filter fun π :
            TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)) ↦
          π ⊔ pairFiberPartition = pairFiberPartition) = Finset.univ := by
      ext π; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hsplit.2.2 π).symm
    rw [← Finset.sum_union hdisj, hunion]
  have hprod4 : (List.ofFn a).prod = (a 0 * a 1) * (a 2 * a 3) := by
    simp [List.ofFn_succ, mul_assoc]
  have hmom := TauCeti.apply_prod_ofFn_eq_sum_prod_freeCumulant φ (by decide : 4 ≠ 0) a
  rw [hprod4] at hmom; exact ⟨hmom.trans hsum.symm, hmom⟩

/-- Heisenberg time evolution is a multiplicative homomorphism:
$(A_1 A_2)(t) = A_1(t) A_2(t)$. -/
theorem heisenbergEvolve_mul {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (A₁ A₂ : Matrix ι ι ℂ) (t : ℝ) :
    heisenbergEvolve E (A₁ * A₂) t = heisenbergEvolve E A₁ t * heisenbergEvolve E A₂ t := by
  ext i k
  simp only [heisenbergEvolve_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfreq : Complex.exp (Complex.I * ((omega E i k * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((omega E i j * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((omega E j k * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← omega_add_cycle E i j k]; congr 1; push_cast; ring
  rw [hfreq]; ring

/-- Multiplicative consistency of thermal correlators on `gibbsStateOfEnergy`: grouping
$a_0 a_1$ and $a_2 a_3$ splits $NC(4)$ into $4 + 10$ sublattices. -/
theorem multiThermalCorrelator_pairProd_consistency {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (E : ι → ℝ) (As : Fin 4 → Matrix ι ι ℂ) (β : ℝ) (t : Fin 4 → ℝ) :
    multiThermalCorrelator E As β t =
      TauCeti.freeCumulant (gibbsStateOfEnergy E β)
        ![heisenbergEvolve E (As 0) (t 0) * heisenbergEvolve E (As 1) (t 1),
          heisenbergEvolve E (As 2) (t 2) * heisenbergEvolve E (As 3) (t 3)] Finset.univ +
      gibbsStateOfEnergy E β
          (heisenbergEvolve E (As 0) (t 0) * heisenbergEvolve E (As 1) (t 1)) *
        gibbsStateOfEnergy E β
          (heisenbergEvolve E (As 2) (t 2) * heisenbergEvolve E (As 3) (t 3)) ∧
    multiThermalCorrelator E As β t =
      ∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)),
        ∏ C ∈ π.1.parts, TauCeti.freeCumulant (gibbsStateOfEnergy E β)
          (fun r ↦ heisenbergEvolve E (As r) (t r)) C := by
  let a : Fin 4 → Matrix ι ι ℂ := fun r ↦ heisenbergEvolve E (As r) (t r)
  have h := freeCumulant_pairProd_consistency_fin4 (gibbsStateOfEnergy E β) a
  have hfib : TauCeti.fiberProd a Finset.univ pairCollapse = ![a 0 * a 1, a 2 * a 3] := by
    funext j; fin_cases j
    · exact fiberProd_pairCollapse_zero a
    · exact fiberProd_pairCollapse_one a
  have h01 : TauCeti.freeCumulant (gibbsStateOfEnergy E β) (fun _ : Fin 1 ↦ a 0 * a 1)
      Finset.univ = gibbsStateOfEnergy E β (a 0 * a 1) :=
    freeCumulant_one_eq_moment (⇑(gibbsStateOfEnergy E β)) (a 0 * a 1)
  have h23 : TauCeti.freeCumulant (gibbsStateOfEnergy E β) (fun _ : Fin 1 ↦ a 2 * a 3)
      Finset.univ = gibbsStateOfEnergy E β (a 2 * a 3) :=
    freeCumulant_one_eq_moment (⇑(gibbsStateOfEnergy E β)) (a 2 * a 3)
  have hcorr : multiThermalCorrelator E As β t =
      gibbsStateOfEnergy E β ((a 0 * a 1) * (a 2 * a 3)) := by
    rw [multiThermalCorrelator_eq_gibbsState, gibbsStateOfEnergy_apply]
    congr 1; simp [a, List.ofFn_succ, mul_assoc]
  rw [hfib, h01, h23, ← hcorr] at h
  exact h

/-- Equal-block-time specialization (`t = ![τ₀, τ₀, τ₁, τ₁]`): thermal correlators of
$B_0 = A_0 A_1$ and $B_1 = A_2 A_3$ satisfy the $2$-point cumulant-moment formula over $NC(4)$. -/
theorem multiThermalCorrelator_mul_pair_consistency {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (E : ι → ℝ) (As : Fin 4 → Matrix ι ι ℂ) (β τ₀ τ₁ : ℝ) :
    multiThermalCorrelator E ![As 0 * As 1, As 2 * As 3] β ![τ₀, τ₁] =
      multiThermalFreeCumulant E ![As 0 * As 1, As 2 * As 3] β ![τ₀, τ₁] Finset.univ +
      gibbsStateOfEnergy E β (As 0 * As 1) * gibbsStateOfEnergy E β (As 2 * As 3) ∧
    multiThermalCorrelator E ![As 0 * As 1, As 2 * As 3] β ![τ₀, τ₁] =
      ∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)),
        ∏ C ∈ π.1.parts, TauCeti.freeCumulant (gibbsStateOfEnergy E β)
          (fun r ↦ heisenbergEvolve E (As r) (![τ₀, τ₀, τ₁, τ₁] r)) C := by
  have h := multiThermalCorrelator_pairProd_consistency E As β ![τ₀, τ₀, τ₁, τ₁]
  have hB : multiThermalCorrelator E As β ![τ₀, τ₀, τ₁, τ₁] =
      multiThermalCorrelator E ![As 0 * As 1, As 2 * As 3] β ![τ₀, τ₁] := by
    rw [multiThermalCorrelator_eq_gibbsState, multiThermalCorrelator_eq_gibbsState]
    congr 1
    simp [List.ofFn_succ, heisenbergEvolve_mul, mul_assoc]
  have hk2 : TauCeti.freeCumulant (gibbsStateOfEnergy E β)
      ![heisenbergEvolve E (As 0) τ₀ * heisenbergEvolve E (As 1) τ₀,
        heisenbergEvolve E (As 2) τ₁ * heisenbergEvolve E (As 3) τ₁] Finset.univ =
      multiThermalFreeCumulant E ![As 0 * As 1, As 2 * As 3] β ![τ₀, τ₁] Finset.univ := by
    rw [multiThermalFreeCumulant_apply]; congr 1; funext r; fin_cases r
    · exact (heisenbergEvolve_mul E (As 0) (As 1) τ₀).symm
    · exact (heisenbergEvolve_mul E (As 2) (As 3) τ₁).symm
  have h01 : gibbsStateOfEnergy E β
      (heisenbergEvolve E (As 0) τ₀ * heisenbergEvolve E (As 1) τ₀) =
      gibbsStateOfEnergy E β (As 0 * As 1) := by
    rw [← heisenbergEvolve_mul, gibbsStateOfEnergy_heisenbergEvolve]
  have h23 : gibbsStateOfEnergy E β
      (heisenbergEvolve E (As 2) τ₁ * heisenbergEvolve E (As 3) τ₁) =
      gibbsStateOfEnergy E β (As 2 * As 3) := by
    rw [← heisenbergEvolve_mul, gibbsStateOfEnergy_heisenbergEvolve]
  have h' : multiThermalCorrelator E As β ![τ₀, τ₀, τ₁, τ₁] =
      TauCeti.freeCumulant (gibbsStateOfEnergy E β)
        ![heisenbergEvolve E (As 0) τ₀ * heisenbergEvolve E (As 1) τ₀,
          heisenbergEvolve E (As 2) τ₁ * heisenbergEvolve E (As 3) τ₁] Finset.univ +
      gibbsStateOfEnergy E β (heisenbergEvolve E (As 0) τ₀ * heisenbergEvolve E (As 1) τ₀) *
        gibbsStateOfEnergy E β
          (heisenbergEvolve E (As 2) τ₁ * heisenbergEvolve E (As 3) τ₁) ∧
      multiThermalCorrelator E As β ![τ₀, τ₀, τ₁, τ₁] =
        ∑ π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 4)),
          ∏ C ∈ π.1.parts, TauCeti.freeCumulant (gibbsStateOfEnergy E β)
            (fun r ↦ heisenbergEvolve E (As r) (![τ₀, τ₀, τ₁, τ₁] r)) C := h
  rw [hB, hk2, h01, h23] at h'
  exact h'

end MultiplicativeConsistency

/-! ### 3. Continuum Energy-Frequency Change of Variables and Entropy Cancellation -/

section EnergyFreqCoordinates

private def ladderCumSum (q : ℕ) (ω : Fin (q - 1) → ℝ) (r : Fin q) : ℝ :=
  ∑ k : Fin (q - 1), if k.val < r.val then ω k else 0

private lemma ladderCumSum_succ_sub {q : ℕ} (ω : Fin (q - 1) → ℝ) (m : Fin (q - 1)) :
    ladderCumSum q ω ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ -
      ladderCumSum q ω ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ = ω m := by
  simp only [ladderCumSum, ← Finset.sum_sub_distrib]; rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hkm; have hval : k.val ≠ m.val := fun h ↦ hkm (Fin.ext h)
    by_cases hlt : k.val < m.val <;> simp [hlt, show k.val < m.val + 1 ↔ k.val ≤ m.val by omega,
      show k.val ≤ m.val ↔ k.val < m.val ∨ k.val = m.val by omega, hval]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private lemma sum_ladderCumSum_div {q : ℕ} (ω : Fin (q - 1) → ℝ) :
    (∑ r : Fin q, ladderCumSum q ω r) / q = ∑ k : Fin (q - 1), ladderShift q k * ω k := by
  simp only [ladderCumSum, Finset.sum_div]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_div]
  have hcard : (Finset.univ.filter fun r : Fin q ↦ k.val < r.val).card = q - 1 - k.val := by
    let e : {r : Fin q // k.val < r.val} ≃ Fin (q - 1 - k.val) :=
      { toFun := fun ⟨r, hr⟩ ↦ ⟨r.val - (k.val + 1), by have := r.isLt; omega⟩
        invFun := fun j ↦ ⟨⟨k.val + 1 + j.val, by have := k.isLt; omega⟩, by simp; omega⟩
        left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (Fin.ext (by dsimp; omega))
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_coe]; simpa using Fintype.card_congr e
  rw [show (∑ r : Fin q, if k.val < r.val then ω k else 0) = ((q - 1 - k.val : ℕ) : ℝ) * ω k
    by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard], ladderShift_apply]; ring

private lemma ladderCumSum_diff_eq {q : ℕ} [NeZero q] (e : Fin q → ℝ) (r : Fin q) :
    ladderCumSum q (fun m : Fin (q - 1) ↦ e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
      e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) r = e 0 - e r := by
  obtain ⟨n, hn⟩ := r
  induction n with
  | zero => simp [ladderCumSum]
  | succ n ih =>
    have hstep := ladderCumSum_succ_sub (fun m : Fin (q - 1) ↦ e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
      e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) ⟨n, Nat.lt_pred_iff.mpr hn⟩
    have ih' := ih (Nat.lt_of_succ_lt hn); linarith

/-- The linear equivalence $E \mapsto (E^+, (E_m - E_{m+1})_{m < q-1})$ from $\mathbb{R}^q$ to
$\mathbb{R} \times \mathbb{R}^{q-1}$, with explicit inverse constructed via `ladderShift`. -/
noncomputable def energyToAvgFreq (q : ℕ) [NeZero q] :
    (Fin q → ℝ) ≃ₗ[ℝ] ℝ × (Fin (q - 1) → ℝ) where
  toFun e := ((∑ r : Fin q, e r) / q, fun m : Fin (q - 1) ↦
    e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ - e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
  invFun p r := p.1 + (∑ m : Fin (q - 1), ladderShift q m * p.2 m) - ladderCumSum q p.2 r
  map_add' e₁ e₂ := by
    ext x <;> [simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib, add_div];
      (simp only [Prod.snd_add, Pi.add_apply]; ring)]
  map_smul' c e := by
    ext x <;> [simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum, mul_div_assoc];
      (simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)]
  left_inv e := by
    ext r; dsimp only; rw [← energy_zero_eq_avg_add_ladderShift e, ladderCumSum_diff_eq]; ring
  right_inv p := by
    ext x
    · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div]
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q)), sum_ladderCumSum_div]; ring
    · dsimp only; have hstep := ladderCumSum_succ_sub p.2 x; linarith
@[simp] theorem energyToAvgFreq_apply_fst (q : ℕ) [NeZero q] (e : Fin q → ℝ) :
    (energyToAvgFreq q e).1 = (∑ r : Fin q, e r) / q := by rw [energyToAvgFreq]; rfl
@[simp] theorem energyToAvgFreq_apply_snd (q : ℕ) [NeZero q] (e : Fin q → ℝ) (m : Fin (q - 1)) :
    (energyToAvgFreq q e).2 m =
      e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ - e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ := by
  rw [energyToAvgFreq]; rfl
@[simp] theorem energyToAvgFreq_symm_apply (q : ℕ) [NeZero q] (p : ℝ × (Fin (q - 1) → ℝ))
    (r : Fin q) : (energyToAvgFreq q).symm p r = p.1 + (∑ m : Fin (q - 1), ladderShift q m *
      p.2 m) - ∑ k : Fin (q - 1), if k.val < r.val then p.2 k else 0 := by
  rw [energyToAvgFreq]; rfl
theorem energyToAvgFreq_symm_apply_zero (q : ℕ) [NeZero q] (p : ℝ × (Fin (q - 1) → ℝ)) :
    (energyToAvgFreq q).symm p 0 = p.1 + ∑ m : Fin (q - 1), ladderShift q m * p.2 m := by
  simp [energyToAvgFreq_symm_apply]

/-- Canonical linear equivalence between `ℝ × (Fin (q - 1) → ℝ)` and `Fin q → ℝ`. -/
def prodFinEquivFin (q : ℕ) [NeZero q] : (ℝ × (Fin (q - 1) → ℝ)) ≃ₗ[ℝ] (Fin q → ℝ) where
  toFun p r := if h : r.val = 0 then p.1 else p.2 ⟨r.val - 1, by have := r.isLt; omega⟩
  invFun e := (e 0, fun m ↦ e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)
  map_add' p₁ p₂ := by ext r; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' c p := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl
  left_inv p := by ext x <;> simp
  right_inv e := by
    ext r; dsimp only; split_ifs with h
    · exact congrArg e (Fin.ext h.symm)
    · exact congrArg e (Fin.ext (by dsimp; omega))
@[simp] theorem prodFinEquivFin_apply (q : ℕ) [NeZero q] (p : ℝ × (Fin (q - 1) → ℝ))
    (r : Fin q) : prodFinEquivFin q p r =
      if h : r.val = 0 then p.1 else p.2 ⟨r.val - 1, by have := r.isLt; omega⟩ := by
  rw [prodFinEquivFin]; rfl

/-- Endomorphism form of `energyToAvgFreq` on `Fin q → ℝ`. -/
noncomputable def energyToAvgFreqEndo (q : ℕ) [NeZero q] : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ) :=
  (energyToAvgFreq q).trans (prodFinEquivFin q)

private def lowerEnergyMap (q : ℕ) [NeZero q] : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) where
  toFun e r := if h : r.val = 0 then e 0 else e ⟨r.val - 1, by have := r.isLt; omega⟩ - e r
  map_add' e₁ e₂ := by ext r; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c e := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private noncomputable def upperLadderMap (q : ℕ) [NeZero q] : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) where
  toFun y r := if r.val = 0 then
    y 0 - ∑ m : Fin (q - 1), ladderShift q m * y ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ else y r
  map_add' y₁ y₂ := by
    ext r; simp only [Pi.add_apply]; split_ifs
    · simp only [mul_add, Finset.sum_add_distrib]; ring
    · rfl
  map_smul' c y := by
    ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · have hs : (∑ m : Fin (q - 1),
          ladderShift q m * (c * y ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) =
          c * ∑ m : Fin (q - 1), ladderShift q m * y ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    · rfl

private lemma energyToAvgFreqEndo_eq_comp (q : ℕ) [NeZero q] :
    (energyToAvgFreqEndo q).toLinearMap = (upperLadderMap q).comp (lowerEnergyMap q) := by
  refine LinearMap.ext fun e ↦ funext fun r ↦ ?_
  simp only [energyToAvgFreqEndo, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    prodFinEquivFin_apply, LinearMap.comp_apply, upperLadderMap, lowerEnergyMap, LinearMap.coe_mk,
    AddHom.coe_mk]
  by_cases hr : r.val = 0
  · obtain rfl : r = 0 := Fin.ext hr
    have he0 := energy_zero_eq_avg_add_ladderShift e
    simp only [Fin.val_zero, ↓reduceDIte, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      energyToAvgFreq_apply_fst]
    have hsub : (∑ m : Fin (q - 1), ladderShift q m * (e ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
        e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) = ∑ m : Fin (q - 1), ladderShift q m *
        (e ⟨(⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩ : Fin q).val - 1, by simp; omega⟩ -
          e ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) := Finset.sum_congr rfl fun _ _ ↦ rfl
    linarith
  · simp only [hr, ↓reduceDIte, ↓reduceIte, energyToAvgFreq_apply_snd]
    have hm1 : (⟨r.val - 1, by omega⟩ : Fin q) =
        ⟨(⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (q - 1)).val,
          Nat.lt_of_lt_pred (by dsimp; have := r.isLt; omega)⟩ := rfl
    have hm2 : r = ⟨(⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (q - 1)).val + 1,
        Nat.add_lt_of_lt_sub (by dsimp; have := r.isLt; omega)⟩ := Fin.ext (by dsimp; omega)
    rw [hm1, ← hm2]

/-- The determinant of `energyToAvgFreqEndo q` equals `(-1) ^ (q - 1)`. -/
theorem det_energyToAvgFreqEndo (q : ℕ) [NeZero q] :
    LinearMap.det (energyToAvgFreqEndo q).toLinearMap = (-1 : ℝ) ^ (q - 1) := by
  classical
  rw [energyToAvgFreqEndo_eq_comp, LinearMap.det_comp, ← LinearMap.det_toMatrix',
    ← LinearMap.det_toMatrix']
  have hu : (LinearMap.toMatrix' (upperLadderMap q)).IsUpperTriangular := by
    intro i j hji; rw [LinearMap.toMatrix'_apply]; change j.val < i.val at hji
    dsimp only [upperLadderMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_right_iff.mpr (by omega)]; simp [Fin.ne_of_lt hji]
  have hl : (LinearMap.toMatrix' (lowerEnergyMap q)).IsLowerTriangular := by
    intro i j hij; rw [LinearMap.toMatrix'_apply]; change i.val < j.val at hij
    dsimp only [lowerEnergyMap, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with hi0
    · simp [show (0 : Fin q) ≠ j from fun h ↦ by subst h; simp at hij]
    · have h1 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin q) ≠ j :=
        fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
      simp [h1, Fin.ne_of_lt hij]
  rw [Matrix.det_of_isUpperTriangular hu, Matrix.det_of_isLowerTriangular _ hl]
  have hdu : (∏ i : Fin q, LinearMap.toMatrix' (upperLadderMap q) i i) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [LinearMap.toMatrix'_apply]; dsimp only [upperLadderMap, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hi0
      · obtain rfl : i = 0 := Fin.ext hi0; simp [Fin.ext_iff]
      · simp
  have hdl : (∏ i : Fin q, LinearMap.toMatrix' (lowerEnergyMap q) i i) = (-1 : ℝ) ^ (q - 1) := by
    have hterm : ∀ i : Fin q, LinearMap.toMatrix' (lowerEnergyMap q) i i =
        if i = 0 then 1 else -1 := fun i ↦ by
      rw [LinearMap.toMatrix'_apply]; dsimp only [lowerEnergyMap, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hiv : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have hne : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin q) ≠ i :=
          fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        simp [hi0, hiv, hne]
    simp_rw [hterm]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
    rw [Fin.prod_univ_succ]; simp
  rw [hdu, hdl, one_mul]

/-- The Jacobian determinant of the energy-frequency change of variables has absolute value `1`. -/
theorem abs_det_energyToAvgFreq_eq_one (q : ℕ) [NeZero q] :
    |LinearMap.det (energyToAvgFreqEndo q).toLinearMap| = 1 := by
  rw [det_energyToAvgFreqEndo, abs_pow, abs_neg, abs_one, one_pow]

/-- The change of variables `energyToAvgFreq q` preserves Lebesgue volume. -/
theorem measurePreserving_energyToAvgFreq (q : ℕ) [NeZero q] :
    MeasurePreserving (energyToAvgFreq q) volume volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have hdet_ne : LinearMap.det (energyToAvgFreqEndo (m + 1)).toLinearMap ≠ 0 := by
    rw [det_energyToAvgFreqEndo]; exact pow_ne_zero _ (by norm_num)
  have hmap : Measure.map (energyToAvgFreqEndo (m + 1)) volume = volume := by
    change Measure.map (energyToAvgFreqEndo (m + 1)).toLinearMap volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne,
      abs_inv, abs_det_energyToAvgFreq_eq_one, inv_one, ENNReal.ofReal_one, one_smul]
  have hmp_endo : MeasurePreserving (energyToAvgFreqEndo (m + 1)) volume volume :=
    ⟨(energyToAvgFreqEndo (m + 1)).toLinearMap.continuous_on_pi.measurable, hmap⟩
  let piEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hpi : ⇑(prodFinEquivFin (m + 1)) = ⇑piEquiv.symm := by
    ext p r
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero]
    refine Fin.cases ?_ (fun i ↦ ?_) r <;> (rw [prodFinEquivFin]; dsimp; simp)
  have heq : ⇑(energyToAvgFreq (m + 1)) = ⇑piEquiv ∘ ⇑(energyToAvgFreqEndo (m + 1)) := by
    funext e; simp only [Function.comp_apply, energyToAvgFreqEndo, LinearEquiv.trans_apply, hpi]
    exact (piEquiv.apply_symm_apply _).symm
  rw [heq]; exact (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp hmp_endo

/-- The inverse coordinate transformation `(energyToAvgFreq q).symm` preserves Lebesgue volume. -/
theorem measurePreserving_energyToAvgFreq_symm (q : ℕ) [NeZero q] :
    MeasurePreserving (energyToAvgFreq q).symm volume volume := by
  let e : (Fin q → ℝ) ≃ᵐ ℝ × (Fin (q - 1) → ℝ) :=
    { toEquiv := (energyToAvgFreq q).toEquiv
      measurable_toFun := (measurePreserving_energyToAvgFreq q).measurable
      measurable_invFun :=
        (energyToAvgFreq q).symm.toLinearMap.continuous_of_finiteDimensional.measurable }
  exact (⟨(measurePreserving_energyToAvgFreq q).measurable,
    (measurePreserving_energyToAvgFreq q).map_eq⟩ : MeasurePreserving e volume volume).symm

/-- Exact change-of-variables formula for Lebesgue integrals under `E = (energyToAvgFreq q).symm
(E⁺, ω)`. -/
theorem integral_energyToAvgFreq_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ℕ) [NeZero q] (f : (Fin q → ℝ) → F) :
    ∫ E : Fin q → ℝ, f E = ∫ p : ℝ × (Fin (q - 1) → ℝ), f ((energyToAvgFreq q).symm p) := by
  let e : (ℝ × (Fin (q - 1) → ℝ)) ≃ᵐ (Fin q → ℝ) :=
    { toEquiv := (energyToAvgFreq q).symm.toEquiv
      measurable_toFun := (measurePreserving_energyToAvgFreq_symm q).measurable
      measurable_invFun := (measurePreserving_energyToAvgFreq q).measurable }
  exact ((measurePreserving_energyToAvgFreq_symm q).integral_comp' (f := e) f).symm

/-- The energy deviations around the average energy sum identically to zero. -/
theorem sum_sub_avg_eq_zero {q : ℕ} [NeZero q] (e : Fin q → ℝ) :
    ∑ r : Fin q, (e r - (∑ j : Fin q, e j) / q) = 0 := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q)), sub_self]

private lemma taylor_order1_eval (s : ℝ → ℝ) (x₀ x : ℝ) :
    taylorWithinEval s 1 Set.univ x₀ x = s x₀ + deriv s x₀ * (x - x₀) := by
  simp [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one, mul_comm]

private lemma sum_entropy_sub_mul_eq {q : ℕ} [NeZero q] (s : ℝ → ℝ) {N : ℝ} (hN : 0 < N)
    (e : Fin q → ℝ) :
    ∑ r : Fin q, N * s (e r / N) - (q : ℝ) * (N * s (((∑ j : Fin q, e j) / q) / N)) =
      ∑ r : Fin q, N * (s (e r / N) - (s (((∑ j : Fin q, e j) / q) / N) +
        deriv s (((∑ j : Fin q, e j) / q) / N) *
          (e r / N - ((∑ j : Fin q, e j) / q) / N))) := by
  have hlin : ∑ r : Fin q, deriv s (((∑ j : Fin q, e j) / q) / N) *
      (e r - (∑ j : Fin q, e j) / q) = 0 := by
    rw [← Finset.mul_sum, sum_sub_avg_eq_zero, mul_zero]
  have hterm : ∀ r : Fin q, N * (deriv s (((∑ j : Fin q, e j) / q) / N) *
      (e r / N - ((∑ j : Fin q, e j) / q) / N)) = deriv s (((∑ j : Fin q, e j) / q) / N) *
        (e r - (∑ j : Fin q, e j) / q) := fun r ↦ by field_simp [hN.ne']
  calc ∑ r : Fin q, N * s (e r / N) - (q : ℝ) * (N * s (((∑ j : Fin q, e j) / q) / N))
    _ = ∑ r : Fin q, (N * s (e r / N) - N * s (((∑ j : Fin q, e j) / q) / N) -
          deriv s (((∑ j : Fin q, e j) / q) / N) * (e r - (∑ j : Fin q, e j) / q)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hlin, sub_zero]
    _ = _ := Finset.sum_congr rfl fun r _ ↦ by rw [← hterm r]; ring

/-- Exact entropy Taylor cancellation bound in terms of squared energy deviations. -/
theorem abs_sum_entropy_sub_mul_le {q : ℕ} [NeZero q] {s : ℝ → ℝ} {M N : ℝ}
    (hs : ContDiff ℝ 2 s) (hM : ∀ x, |iteratedDeriv 2 s x| ≤ M) (hN : 0 < N)
    (e : Fin q → ℝ) :
    |∑ r : Fin q, N * s (e r / N) - (q : ℝ) * (N * s (((∑ j : Fin q, e j) / q) / N))| ≤
      M / (2 * N) * ∑ r : Fin q, (e r - (∑ j : Fin q, e j) / q) ^ 2 := by
  rw [sum_entropy_sub_mul_eq s hN e]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
  have htay := TauCeti.abs_sub_taylorWithinEval_le (f := s) (n := 1) (M := M)
    (x₀ := ((∑ j : Fin q, e j) / q) / N) (x := e r / N) (fun _ _ ↦ hs.contDiffAt) (fun t _ ↦ hM t)
  rw [taylor_order1_eval] at htay; rw [abs_mul, abs_of_pos hN]
  refine (mul_le_mul_of_nonneg_left htay hN.le).trans_eq ?_
  rw [show (1 + 1 : ℕ) = 2 by rfl, sq_abs]; norm_num [Nat.factorial]; field_simp [hN.ne']

/-- Concavity sign of the entropy remainder: when $s'' \le 0$,
$\sum_{r=0}^{q-1} S_N(E_r) - q S_N(E^+) \le 0$. -/
theorem sum_entropy_sub_mul_nonpos {q : ℕ} [NeZero q] {s : ℝ → ℝ} {N : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0) (hN : 0 < N)
    (e : Fin q → ℝ) :
    ∑ r : Fin q, N * s (e r / N) - (q : ℝ) * (N * s (((∑ j : Fin q, e j) / q) / N)) ≤ 0 := by
  rw [sum_entropy_sub_mul_eq s hN e]
  refine Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonneg_of_nonpos hN.le ?_
  rcases eq_or_ne (((∑ j : Fin q, e j) / q) / N) (e r / N) with hr | hr
  · rw [← hr]; simp
  · obtain ⟨ξ, _, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hr
      (hs.contDiffOn : ContDiffOn ℝ 2 s (Set.uIcc (((∑ j : Fin q, e j) / q) / N) (e r / N)))
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ (n := 1) hr (hs.contDiffAt.of_le (by norm_num)),
      taylor_order1_eval] at hlag
    rw [hlag, show (1 + 1 : ℕ) = 2 by rfl]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hconc ξ) (sq_nonneg _)) (by positivity)

/-- Pairwise entropy difference Taylor bound. -/
theorem abs_pair_entropy_diff_le {s : ℝ → ℝ} {M N : ℝ}
    (hs : ContDiff ℝ 2 s) (hM : ∀ x, |iteratedDeriv 2 s x| ≤ M) (hN : 0 < N) (E₁ E₂ : ℝ) :
    |N * s (E₂ / N) - N * s (((E₁ + E₂) / 2) / N) + deriv s (E₁ / N) * ((E₁ - E₂) / 2)| ≤
      5 * M / (8 * N) * (E₁ - E₂) ^ 2 := by
  have h1 := TauCeti.abs_sub_taylorWithinEval_le (f := s) (n := 1) (M := M)
    (x₀ := E₁ / N) (x := E₂ / N) (fun _ _ ↦ hs.contDiffAt) (fun t _ ↦ hM t)
  have h2 := TauCeti.abs_sub_taylorWithinEval_le (f := s) (n := 1) (M := M)
    (x₀ := E₁ / N) (x := ((E₁ + E₂) / 2) / N) (fun _ _ ↦ hs.contDiffAt) (fun t _ ↦ hM t)
  rw [taylor_order1_eval] at h1 h2
  have hdiff : N * s (E₂ / N) - N * s (((E₁ + E₂) / 2) / N) + deriv s (E₁ / N) * ((E₁ - E₂) / 2) =
      N * (s (E₂ / N) - (s (E₁ / N) + deriv s (E₁ / N) * (E₂ / N - E₁ / N))) - N *
        (s (((E₁ + E₂) / 2) / N) - (s (E₁ / N) + deriv s (E₁ / N) * (((E₁ + E₂) / 2) / N -
          E₁ / N))) := by field_simp [hN.ne']; ring
  rw [hdiff]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos hN]
  have hM1 : N * |s (E₂ / N) - (s (E₁ / N) + deriv s (E₁ / N) * (E₂ / N - E₁ / N))| ≤
      M / (2 * N) * (E₁ - E₂) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h1 hN.le).trans_eq ?_
    rw [show (1 + 1 : ℕ) = 2 by rfl, sq_abs]; norm_num [Nat.factorial]; field_simp [hN.ne']; ring
  have hM2 : N * |s (((E₁ + E₂) / 2) / N) - (s (E₁ / N) + deriv s (E₁ / N) *
      (((E₁ + E₂) / 2) / N - E₁ / N))| ≤ M / (8 * N) * (E₁ - E₂) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left h2 hN.le).trans_eq ?_
    rw [show (1 + 1 : ℕ) = 2 by rfl, sq_abs]; norm_num [Nat.factorial]; field_simp [hN.ne']; ring
  have hsum : M / (2 * N) * (E₁ - E₂) ^ 2 + M / (8 * N) * (E₁ - E₂) ^ 2 =
      5 * M / (8 * N) * (E₁ - E₂) ^ 2 := by ring
  linarith

/-- Concavity sign for the pairwise entropy remainder: when $s'' \le 0$ everywhere,
$S_N(E_1 - \omega) - S_N(E_1 - \omega/2) + s'(E_1/N)\frac{\omega}{2} \le 0$. -/
theorem pair_entropy_diff_nonpos {s : ℝ → ℝ} {N : ℝ}
    (hs : ContDiff ℝ 2 s) (hconc : ∀ x, iteratedDeriv 2 s x ≤ 0) (hN : 0 < N) (E₁ ω : ℝ) :
    N * s ((E₁ - ω) / N) - N * s ((E₁ - ω / 2) / N) + deriv s (E₁ / N) * (ω / 2) ≤ 0 := by
  have hs1 : ContDiff ℝ 1 (deriv s) := (contDiff_succ_iff_deriv.mp hs).2.2
  have hanti : Antitone (deriv s) := antitone_of_deriv_nonpos (hs1.differentiable (by decide))
    fun x ↦ by rw [← iteratedDeriv_one, ← iteratedDeriv_succ']; exact hconc x
  set x₀ := E₁ / N; set u := ω / N
  have hmul : N * s ((E₁ - ω) / N) - N * s ((E₁ - ω / 2) / N) + deriv s (E₁ / N) * (ω / 2) =
      N * (s (x₀ - u) - s (x₀ - u / 2) + deriv s x₀ * (u / 2)) := by
    dsimp only [x₀, u]; rw [show (E₁ - ω) / N = E₁ / N - ω / N by ring,
      show (E₁ - ω / 2) / N = E₁ / N - (ω / N) / 2 by ring]; field_simp [hN.ne']
  rw [hmul]; refine mul_nonpos_of_nonneg_of_nonpos hN.le ?_
  rcases lt_trichotomy u 0 with hu | hu | hu
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope s (by linarith : x₀ - u / 2 < x₀ - u)
      hs.continuous.continuousOn (hs.differentiable (by decide)).differentiableOn
    have hder : deriv s ξ ≤ deriv s x₀ := hanti (by linarith [hξ.1] : x₀ ≤ ξ)
    have hdiv := (div_eq_iff (by linarith : x₀ - u - (x₀ - u / 2) ≠ 0)).mp hslope.symm
    nlinarith [hu, hder, hdiv]
  · rw [hu]; simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope s (by linarith : x₀ - u < x₀ - u / 2)
      hs.continuous.continuousOn (hs.differentiable (by decide)).differentiableOn
    have hder : deriv s x₀ ≤ deriv s ξ := hanti (by linarith [hξ.2] : ξ ≤ x₀)
    have hdiv := (div_eq_iff (by linarith : x₀ - u / 2 - (x₀ - u) ≠ 0)).mp hslope.symm
    nlinarith [hu, hder, hdiv]

end EnergyFreqCoordinates

end Papers.arxiv_2204_11679
