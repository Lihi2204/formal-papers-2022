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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2205_14598.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Illustrative Flat MIMO Processes: Digraph Path Covers, Structural Index, and Disconnected Regions

Formalization of the two supplementary mathematical models in Baader, Althaus, Bardow, and Dahmen
(`arXiv:2205.14598v1`), proved under standard Lean axioms: (1) Example `(E)` (`supplement.tex`
Section 1), proving exact Jacobian influence digraph edges, path-cover failure for `(x₁, x₂)` and
disjoint cover for `(x₃, x₂)`, Table S2 `6 × 6` structural solvability and Jacobian determinant
`-9`, and flatness of orders `(2, 0)`; and (2) Illustrative Model `(IM)` (`supplement.tex`
Section 2), proving flatness of orders `(2, 1)`, closed-form reduction under `π(ρ) = (a ρ, b ρ)`,
and the two-disconnected-intervals (`FR1 ∪ FR2`) vs. single-interval and binary characterizations.

## Main declarations

- **Example `(E)`**: `Papers.«arxiv-2205.14598».exampleEVecField`,
  `Papers.«arxiv-2205.14598».exampleEForwardFlatMap`,
  `Papers.«arxiv-2205.14598».exampleEInfluenceDigraph`,
  `Papers.«arxiv-2205.14598».exampleEInfluenceDigraph_adj_iff`,
  `Papers.«arxiv-2205.14598».exampleE_candidate1_no_pathCover`,
  `Papers.«arxiv-2205.14598».exampleE_candidate2_has_pathCover`,
  `Papers.«arxiv-2205.14598».exampleEProlongedMap`, `Papers.«arxiv-2205.14598».tableS2Incidence`,
  `Papers.«arxiv-2205.14598».tableS2Perm`, `Papers.«arxiv-2205.14598».tableS2Jacobian`,
  `Papers.«arxiv-2205.14598».tableS2Incidence_isStructurallySolvable`,
  `Papers.«arxiv-2205.14598».fderiv_exampleEProlongedMap_eq_tableS2Jacobian`,
  `Papers.«arxiv-2205.14598».tableS2Jacobian_eq_zero_iff`,
  `Papers.«arxiv-2205.14598».tableS2Jacobian_det`,
  `Papers.«arxiv-2205.14598».exampleEStateBacktrans`,
  `Papers.«arxiv-2205.14598».exampleEInputBacktrans`,
  `Papers.«arxiv-2205.14598».exampleE_isFlatMIMOProcess`,
  `Papers.«arxiv-2205.14598».exampleE_backtransformation_solves_ode`,
  `Papers.«arxiv-2205.14598».exampleE_operatingStrategy_solves_ode`.
- **Illustrative Model `(IM)`**: `Papers.«arxiv-2205.14598».illustrativeVecField`,
  `Papers.«arxiv-2205.14598».illustrativeForwardFlatMap`,
  `Papers.«arxiv-2205.14598».illustrativeFlatStateBacktrans`,
  `Papers.«arxiv-2205.14598».illustrativeFlatInputBacktrans`,
  `Papers.«arxiv-2205.14598».illustrativeModel_isFlatMIMOProcess`,
  `Papers.«arxiv-2205.14598».illustrativeStrategy`, `Papers.«arxiv-2205.14598».illustrativeU2`,
  `Papers.«arxiv-2205.14598».illustrativeReducedState`,
  `Papers.«arxiv-2205.14598».illustrativeReducedInput`,
  `Papers.«arxiv-2205.14598».reducedStateMap_illustrative_eq`,
  `Papers.«arxiv-2205.14598».reducedInputMap_illustrative_eq`,
  `Papers.«arxiv-2205.14598».illustrativeModel_solves_ode`,
  `Papers.«arxiv-2205.14598».illustrativeModel_output_eq`,
  `Papers.«arxiv-2205.14598».illustrativeU2_complete_square`,
  `Papers.«arxiv-2205.14598».illustrativeU2_le_peak`,
  `Papers.«arxiv-2205.14598».illustrativeU2_at_center`,
  `Papers.«arxiv-2205.14598».illustrativeU2_mem_Icc_iff_two_intervals`,
  `Papers.«arxiv-2205.14598».illustrativeU2_feasibleSet_eq_two_intervals`,
  `Papers.«arxiv-2205.14598».illustrativeU2_mem_Icc_iff_single_interval`,
  `Papers.«arxiv-2205.14598».illustrativeU2_mem_Icc_iff_binary_region`,
  `Papers.«arxiv-2205.14598».illustrativeModel_conservative_region_feasible`,
  `Papers.«arxiv-2205.14598».illustrativeU2_two_intervals_at_zero`,
  `Papers.«arxiv-2205.14598».illustrativeU2_two_intervals_at_nominal`.

## Source correspondence

- `supplement.tex`: Section 1 (`ll. 126–170`, `(Ea)`–`(Ec)`, Fig. S1,
  `(S1)`–`(S3)`, Table S2) and Section 2 (`ll. 171–207`, `(IMa)`–`(IMc)`, `(S4)`–`(S6)`, Fig. S2).
- `ms.tex`: Sections 3.2.1 (`ll. 385–412`) and 3.2.3 (`l. 484`).
-/

public section

namespace Papers.arxiv_2205_14598

open Filter Set
open scoped Topology ContDiff

private lemma reduced_solves_ode_of_flat {n m β ζ : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → Fin n → ℝ}
    {ψ₁ : (Fin m → Fin β → ℝ) → (Fin ζ → ℝ) → Fin n → ℝ}
    {ψ₂ : (Fin m → Fin (β + 1) → ℝ) → (Fin (ζ + 1) → ℝ) → Fin m → ℝ}
    (hflat : Dynamics.IsFlatBacktransformationOn β ζ f ψ₁ ψ₂ Set.univ) {π : Fin m → ℝ → ℝ}
    {ρ : ℝ → ℝ} (hπ : ∀ k, ContDiff ℝ (max β ζ : ℕ) (π k)) (hρ : ContDiff ℝ (max β ζ : ℕ) ρ)
    (s : Set ℝ) : Dynamics.IsControlledODESolOn f
      (fun t ↦ reducedStateMap β ζ ψ₁ π (rampingStateVec (max β ζ) ρ t))
      (fun t ↦ reducedInputMap β ζ ψ₂ π (rampingStateVec (max β ζ) ρ t)
        (iteratedDeriv (max β ζ) ρ t)) ρ s := by
  have hπ_β := fun k ↦ (hπ k).of_le (Nat.cast_le.mpr (le_max_left β ζ))
  have hρ_β := hρ.of_le (Nat.cast_le.mpr (le_max_left β ζ))
  have hρ_ζ := hρ.of_le (Nat.cast_le.mpr (le_max_right β ζ))
  have hsol := Dynamics.isControlledODESolOn_of_flatBacktransformation hflat
    (y := fun k ↦ (π k) ∘ ρ) (p := ρ) (s := s)
    (fun k _ _ ↦ ((hπ_β k).comp hρ_β).contDiffAt) (fun _ _ ↦ hρ_ζ.contDiffAt)
    (fun _ _ ↦ Set.mem_univ _)
  have hsnoc : ∀ t, Fin.snoc (rampingStateVec (max β ζ) ρ t) (iteratedDeriv (max β ζ) ρ t) =
      Dynamics.jetVector (max β ζ) ρ t := fun t ↦ by
    ext j; refine Fin.lastCases ?_ (fun _ ↦ by simp [Fin.val_castSucc]) j; rw [Fin.snoc_last]; simp
  have hx : (fun t ↦ reducedStateMap β ζ ψ₁ π (rampingStateVec (max β ζ) ρ t)) = fun t ↦
      ψ₁ (fun k ↦ Dynamics.integratorChainState β ((π k) ∘ ρ) t)
        (Dynamics.integratorChainState ζ ρ t) := by
    ext t i; rw [reducedStateMap_def]
    have hY : operatingStrategyStateJet β ζ π (rampingStateVec (max β ζ) ρ t) =
        fun k ↦ Dynamics.integratorChainState β ((π k) ∘ ρ) t := by
      ext k j; rw [operatingStrategyStateJet_apply, Dynamics.integratorChainState_apply]
      have h0 : rampingStateVec (max β ζ) ρ t
          ⟨0, lt_of_le_of_lt (Nat.zero_le j.1) (lt_of_lt_of_le j.2 (le_max_left β ζ))⟩ = ρ t := by
        simp
      have hr : (fun l : Fin (j.1 + 1) ↦ rampingStateVec (max β ζ) ρ t
          ⟨l.1, lt_of_lt_of_le l.2 (lt_of_lt_of_le j.2 (le_max_left β ζ))⟩) =
          Dynamics.jetVector j.1 ρ t := by ext l; simp
      rw [h0, hr, ← Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet
        ((hπ_β k).contDiffAt.of_le (Nat.cast_le.mpr j.2.le))
        (hρ_β.contDiffAt.of_le (Nat.cast_le.mpr j.2.le))]
    have hR : (fun l : Fin ζ ↦ rampingStateVec (max β ζ) ρ t
        ⟨l.1, lt_of_lt_of_le l.2 (le_max_right β ζ)⟩) = Dynamics.integratorChainState ζ ρ t := by
      ext l; simp
    rw [hY, hR]
  have hu : (fun t ↦ reducedInputMap β ζ ψ₂ π (rampingStateVec (max β ζ) ρ t)
      (iteratedDeriv (max β ζ) ρ t)) = fun t ↦
      ψ₂ (fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t) (Dynamics.jetVector ζ ρ t) := by
    ext t j; rw [reducedInputMap_def]
    have hY : operatingStrategyJet β (max β ζ) (le_max_left β ζ) π
        (Fin.snoc (rampingStateVec (max β ζ) ρ t) (iteratedDeriv (max β ζ) ρ t)) =
        fun k ↦ Dynamics.jetVector β ((π k) ∘ ρ) t := by
      rw [hsnoc t]; ext k i
      simp only [operatingStrategyJet_apply, Dynamics.jetVector_apply, Fin.val_zero,
        iteratedDeriv_zero]
      have htr : Dynamics.jetTrunc (Nat.le_trans (Nat.le_of_lt_succ i.2) (le_max_left β ζ))
          (Dynamics.jetVector (max β ζ) ρ t) = Dynamics.jetVector i.1 ρ t := by ext l; simp
      rw [htr, ← Dynamics.iteratedDeriv_comp_eq_faaDiBrunoJet
        ((hπ_β k).contDiffAt.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)))
        (hρ_β.contDiffAt.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)))]
    have hR : Dynamics.jetTrunc (le_max_right β ζ)
        (Fin.snoc (rampingStateVec (max β ζ) ρ t) (iteratedDeriv (max β ζ) ρ t)) =
        Dynamics.jetVector ζ ρ t := by rw [hsnoc t]; ext l; simp
    rw [hY, hR]
  rwa [hx, hu]

/-! ### Example `(E)`: Linear 3-state, 2-input process, influence digraph, and Table S2 -/

/-- Vector field `(Ea)`–`(Ec)` in 0-based indexing: `ẋ₀ = -x₀ - u₀`, `ẋ₁ = -x₁ + x₀ + u₁`,
`ẋ₂ = -x₂ + 2 * x₀ - u₁` (independent of `ρ`). -/
def exampleEVecField (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (_ : ℝ) : Fin 3 → ℝ :=
  ![-x 0 - u 0, -x 1 + x 0 + u 1, -x 2 + 2 * x 0 - u 1]
theorem exampleEVecField_def (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (r : ℝ) :
    exampleEVecField x u r = ![-x 0 - u 0, -x 1 + x 0 + u 1, -x 2 + 2 * x 0 - u 1] := by rfl
@[simp, grind =] theorem exampleEVecField_apply (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (r : ℝ)
    (i : Fin 3) : exampleEVecField x u r i =
      ![-x 0 - u 0, -x 1 + x 0 + u 1, -x 2 + 2 * x 0 - u 1] i := by rfl

/-- Forward flat-output map `φ(x) = (x₂, x₁)` (`(x₃, x₂)` in 1-based indexing). -/
def exampleEForwardFlatMap (x : Fin 3 → ℝ) (_ : Fin 2 → Fin 1 → ℝ) (_ : Fin 1 → ℝ) :
    Fin 2 → ℝ := ![x 2, x 1]
@[simp, grind =] theorem exampleEForwardFlatMap_apply (x : Fin 3 → ℝ) (U : Fin 2 → Fin 1 → ℝ)
    (R : Fin 1 → ℝ) (k : Fin 2) : exampleEForwardFlatMap x U R k = ![x 2, x 1] k := by rfl

/-- Fréchet Jacobian influence digraph of `exampleEVecField` at `(x₀, u₀) = (0, 0)`. -/
noncomputable def exampleEInfluenceDigraph : Digraph (Fin 3 ⊕ Fin 2) :=
  Digraph.jacobianInfluenceDigraph (fun x u ↦ exampleEVecField x u 0) 0 0
theorem exampleEInfluenceDigraph_def : exampleEInfluenceDigraph =
    Digraph.jacobianInfluenceDigraph (fun x u ↦ exampleEVecField x u 0) 0 0 := by rfl

private noncomputable def exampleEStateLin : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let p (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  ContinuousLinearMap.pi ![-(p 0), -(p 1) + p 0, -(p 2) + (2 : ℝ) • p 0]

private noncomputable def exampleEInputLin : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let q (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  ContinuousLinearMap.pi ![-(q 0), q 1, -(q 1)]

private lemma fderiv_exampleE_state (i : Fin 3) :
    fderiv ℝ (fun x : Fin 3 → ℝ ↦ exampleEVecField x 0 0 i) 0 =
      (ContinuousLinearMap.proj (R := ℝ) i).comp exampleEStateLin := by
  have hfun : (fun x : Fin 3 → ℝ ↦ exampleEVecField x 0 0 i) =
      ((ContinuousLinearMap.proj (R := ℝ) i).comp exampleEStateLin) := by
    ext x; fin_cases i <;> simp [exampleEStateLin]
  rw [hfun]; exact ((ContinuousLinearMap.proj (R := ℝ) i).comp exampleEStateLin).hasFDerivAt.fderiv

private lemma fderiv_exampleE_input (i : Fin 3) :
    fderiv ℝ (fun u : Fin 2 → ℝ ↦ exampleEVecField 0 u 0 i) 0 =
      (ContinuousLinearMap.proj (R := ℝ) i).comp exampleEInputLin := by
  have hfun : (fun u : Fin 2 → ℝ ↦ exampleEVecField 0 u 0 i) =
      ((ContinuousLinearMap.proj (R := ℝ) i).comp exampleEInputLin) := by
    ext u; fin_cases i <;> simp [exampleEInputLin]
  rw [hfun]; exact ((ContinuousLinearMap.proj (R := ℝ) i).comp exampleEInputLin).hasFDerivAt.fderiv

/-- Exact directed-edge characterization of `exampleEInfluenceDigraph` matching Figure S1. -/
theorem exampleEInfluenceDigraph_adj_iff (v w : Fin 3 ⊕ Fin 2) :
    exampleEInfluenceDigraph.Adj v w ↔
      (v = .inr 0 ∧ w = .inl 0) ∨ (v = .inr 1 ∧ w = .inl 1) ∨
      (v = .inr 1 ∧ w = .inl 2) ∨ (v = .inl 0 ∧ w = .inl 0) ∨
      (v = .inl 0 ∧ w = .inl 1) ∨ (v = .inl 1 ∧ w = .inl 1) ∨
      (v = .inl 0 ∧ w = .inl 2) ∨ (v = .inl 2 ∧ w = .inl 2) := by
  rw [exampleEInfluenceDigraph_def]; rcases v with j | k <;> rcases w with i | l
  · rw [Digraph.jacobianInfluenceDigraph_adj_inl_inl, fderiv_exampleE_state i]
    fin_cases j <;> fin_cases i <;> simp [exampleEStateLin]
  · simp [Digraph.jacobianInfluenceDigraph_not_adj_inr]
  · rw [Digraph.jacobianInfluenceDigraph_adj_inr_inl, fderiv_exampleE_input i]
    fin_cases k <;> fin_cases i <;> simp [exampleEInputLin]
  · simp [Digraph.jacobianInfluenceDigraph_not_adj_inr]

/-- Candidate output pair `![0, 1]` (`(x₁, x₂)`) admits no input-output path cover (`x₂` unreached).
-/
theorem exampleE_candidate1_no_pathCover :
    ¬ exampleEInfluenceDigraph.IsInputOutputPathCover ![0, 1] := by
  refine Digraph.not_isInputOutputPathCover_of_not_reachable ⟨2, fun k hwalk ↦ ?_⟩
  have hfixed : ∀ {w : Fin 3 ⊕ Fin 2},
      Relation.ReflTransGen exampleEInfluenceDigraph.Adj (.inl 2) w → w = .inl 2 := by
    intro w hw; induction hw with
    | refl => rfl
    | @tail y z _ hyz ih =>
      rw [ih, exampleEInfluenceDigraph_adj_iff] at hyz
      rcases hyz with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      all_goals try cases h1
      exact h2
  have heq := hfixed hwalk; fin_cases k <;> simp at heq

/-- Candidate output pair `![2, 1]` (`(x₃, x₂)`) admits disjoint cover `u₀ → x₀ → x₂`, `u₁ → x₁`. -/
theorem exampleE_candidate2_has_pathCover :
    exampleEInfluenceDigraph.IsInputOutputPathCover ![2, 1] := by
  rw [Digraph.isInputOutputPathCover_iff]
  have he0 : exampleEInfluenceDigraph.AdjHom (.inr 0) (.inl 0) :=
    ⟨(exampleEInfluenceDigraph_adj_iff (.inr 0) (.inl 0)).mpr (by simp)⟩
  have he1 : exampleEInfluenceDigraph.AdjHom (.inr 1) (.inl 1) :=
    ⟨(exampleEInfluenceDigraph_adj_iff (.inr 1) (.inl 1)).mpr (by simp)⟩
  have he2 : exampleEInfluenceDigraph.AdjHom (.inl 0) (.inl 2) :=
    ⟨(exampleEInfluenceDigraph_adj_iff (.inl 0) (.inl 2)).mpr (by simp)⟩
  let P0 : TauCeti.ArrowWalk exampleEInfluenceDigraph.AdjHom (.inr 0) (.inl 2) :=
    ((TauCeti.ArrowWalk.nil _).cons he0).cons he2
  let P1 : TauCeti.ArrowWalk exampleEInfluenceDigraph.AdjHom (.inr 1) (.inl 1) :=
    (TauCeti.ArrowWalk.nil _).cons he1
  let P : ∀ k : Fin 2, TauCeti.ArrowWalk exampleEInfluenceDigraph.AdjHom
      (.inr (Equiv.refl (Fin 2) k)) (.inl (![2, 1] k)) | 0 => P0 | 1 => P1
  refine ⟨Equiv.refl (Fin 2), P, fun k ↦ ?_, fun j k hjk ↦ ?_, fun i ↦ ?_⟩
  · fin_cases k <;> [change P0.IsPath; change P1.IsPath] <;>
      rw [TauCeti.ArrowWalk.isPath_def] <;> simp [P0, P1]
  · fin_cases j <;> fin_cases k <;>
      first | exact (hjk rfl).elim |
        (change P0.vertices.Disjoint P1.vertices; simp [P0, P1, List.Disjoint]) |
        (change P1.vertices.Disjoint P0.vertices; simp [P0, P1, List.Disjoint])
  · fin_cases i
    · exact ⟨0, by change Sum.inl 0 ∈ P0.vertices; simp [P0]⟩
    · exact ⟨1, by change Sum.inl 1 ∈ P1.vertices; simp [P1]⟩
    · exact ⟨0, by change Sum.inl 2 ∈ P0.vertices; simp [P0]⟩

/-- Prolonged flat-output map `(x₀, x₁, x₂, u₀, u₁, u̇₁) ↦ (ξ₀, ξ₁, ξ₀', ξ₁', ξ₀'', ξ₁'')`. -/
def exampleEProlongedMap (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![z 2, z 1, exampleEVecField ![z 0, z 1, z 2] ![z 3, z 4] 0 2,
    exampleEVecField ![z 0, z 1, z 2] ![z 3, z 4] 0 1,
    -exampleEVecField ![z 0, z 1, z 2] ![z 3, z 4] 0 2 +
      2 * exampleEVecField ![z 0, z 1, z 2] ![z 3, z 4] 0 0 - z 5,
    -exampleEVecField ![z 0, z 1, z 2] ![z 3, z 4] 0 1 +
      exampleEVecField ![z 0, z 1, z 2] ![z 3, z 4] 0 0 + z 5]

/-- The `6 × 6` structural incidence matrix of Table S2. -/
def tableS2Incidence : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 | 1, 1 | 2, 0 | 2, 2 | 2, 4 | 3, 0 | 3, 1 | 3, 4 => 1
    | 4, 0 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 5, 0 | 5, 1 | 5, 3 | 5, 4 | 5, 5 => 1
    | _, _ => 0

/-- Circled structural transversal permutation `![2, 1, 0, 4, 3, 5]` of Table S2. -/
def tableS2Perm : Equiv.Perm (Fin 6) where
  toFun := ![2, 1, 0, 4, 3, 5]
  invFun := ![2, 1, 0, 4, 3, 5]
  left_inv := fun i ↦ by fin_cases i <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

/-- Structural solvability of `tableS2Incidence` via the transversal `tableS2Perm`. -/
theorem tableS2Incidence_isStructurallySolvable : tableS2Incidence.IsStructurallySolvable := by
  rw [Matrix.isStructurallySolvable_iff_exists_perm]
  exact ⟨tableS2Perm, fun i ↦ by fin_cases i <;> simp [tableS2Incidence, tableS2Perm]⟩

/-- Exact `6 × 6` Jacobian matrix of `exampleEProlongedMap`. -/
def tableS2Jacobian : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 | 1, 1 | 3, 0 | 3, 4 | 4, 2 | 4, 4 | 5, 1 | 5, 5 => 1
    | 2, 0 => 2
    | 2, 2 | 2, 4 | 3, 1 | 4, 5 | 5, 3 | 5, 4 => -1
    | 4, 0 => -4
    | 4, 3 | 5, 0 => -2
    | _, _ => 0

private noncomputable def exampleEProlongedLin : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  let p (j : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
  ContinuousLinearMap.pi
    ![p 2, p 1, (2 : ℝ) • p 0 - p 2 - p 4, p 0 - p 1 + p 4,
      (-4 : ℝ) • p 0 + p 2 - (2 : ℝ) • p 3 + p 4 - p 5,
      (-2 : ℝ) • p 0 + p 1 - p 3 - p 4 + p 5]

/-- Every partial Fréchet derivative of `exampleEProlongedMap` equals `tableS2Jacobian i j`. -/
theorem fderiv_exampleEProlongedMap_eq_tableS2Jacobian (z₀ : Fin 6 → ℝ) (i j : Fin 6) :
    fderiv ℝ (fun z ↦ exampleEProlongedMap z i) z₀ (Pi.single j 1) = tableS2Jacobian i j := by
  have hfun : (fun z : Fin 6 → ℝ ↦ exampleEProlongedMap z i) =
      (ContinuousLinearMap.proj (R := ℝ) i).comp exampleEProlongedLin := by
    ext z; fin_cases i <;> simp [exampleEProlongedMap, exampleEProlongedLin] <;> ring
  rw [hfun, ((ContinuousLinearMap.proj (R := ℝ) i).comp exampleEProlongedLin).hasFDerivAt.fderiv]
  fin_cases i <;> fin_cases j <;> simp [exampleEProlongedLin, tableS2Jacobian]

/-- `tableS2Jacobian` has the exact same zero/nonzero sparsity pattern as `tableS2Incidence`. -/
theorem tableS2Jacobian_eq_zero_iff (i j : Fin 6) :
    tableS2Jacobian i j = 0 ↔ tableS2Incidence i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [tableS2Jacobian, tableS2Incidence]

/-- Determinant of `tableS2Jacobian` equals `-9 ≠ 0`. -/
theorem tableS2Jacobian_det : tableS2Jacobian.det = -9 := by
  rw [Matrix.det_succ_row_zero]
  have hcol0 : ∀ j : Fin 6, j ≠ 2 → tableS2Jacobian 0 j = 0 := fun j hj ↦ by
    fin_cases j <;> first | exact (hj rfl).elim | rfl
  rw [Finset.sum_eq_single (2 : Fin 6) (fun j _ hj ↦ by simp [hcol0 j hj]) (by simp)]
  have h02 : tableS2Jacobian 0 2 = 1 := rfl
  rw [h02, mul_one, show (-1 : ℝ) ^ ((2 : Fin 6) : ℕ) = 1 by simp, one_mul,
    Matrix.det_succ_row_zero]
  have hcol1 : ∀ j : Fin 5, j ≠ 1 → tableS2Jacobian 1 (Fin.succAbove 2 j) = 0 := fun j hj ↦ by
    fin_cases j <;> first | exact (hj rfl).elim | rfl
  rw [Finset.sum_eq_single (1 : Fin 5) (fun j _ hj ↦ by simp [hcol1 j hj]) (by simp)]
  have h11 : tableS2Jacobian 1 (Fin.succAbove 2 1) = 1 := rfl
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one]
  rw [h11, mul_one, show (-1 : ℝ) ^ ((1 : Fin 5) : ℕ) = -1 by simp, Matrix.det_succ_row_zero,
    Fin.sum_univ_four]
  have hd0 : (((tableS2Jacobian.submatrix Fin.succ (Fin.succAbove 2)).submatrix
      Fin.succ (Fin.succAbove 1)).submatrix Fin.succ (Fin.succAbove 0)).det = 3 := by
    rw [Matrix.det_fin_three]; dsimp [tableS2Jacobian, Fin.succAbove]; norm_num
  have hd2 : (((tableS2Jacobian.submatrix Fin.succ (Fin.succAbove 2)).submatrix
      Fin.succ (Fin.succAbove 1)).submatrix Fin.succ (Fin.succAbove 2)).det = -3 := by
    rw [Matrix.det_fin_three]; dsimp [tableS2Jacobian, Fin.succAbove]; norm_num
  have h20 : tableS2Jacobian 2 (Fin.succAbove 2 (Fin.succAbove 1 0)) = 2 := rfl
  have h21 : tableS2Jacobian 2 (Fin.succAbove 2 (Fin.succAbove 1 1)) = 0 := rfl
  have h22 : tableS2Jacobian 2 (Fin.succAbove 2 (Fin.succAbove 1 2)) = -1 := rfl
  have h23 : tableS2Jacobian 2 (Fin.succAbove 2 (Fin.succAbove 1 3)) = 0 := rfl
  rw [hd0, hd2]; dsimp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [h20, h21, h22, h23]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; norm_num

/-- Exact state backtransformation of orders `(β, ζ) = (2, 0)` for `exampleEVecField`. -/
noncomputable def exampleEStateBacktrans (Y : Fin 2 → Fin 2 → ℝ) (_ : Fin 0 → ℝ) : Fin 3 → ℝ :=
  ![(Y 0 0 + Y 1 0 + Y 0 1 + Y 1 1) / 3, Y 1 0, Y 0 0]

/-- Exact input backtransformation of orders `(β, ζ) = (2, 0)` for `exampleEVecField`. -/
noncomputable def exampleEInputBacktrans (Y : Fin 2 → Fin 3 → ℝ) (_ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![-(Y 0 0 + Y 1 0 + 2 * Y 0 1 + 2 * Y 1 1 + Y 0 2 + Y 1 2) / 3,
    (-Y 0 0 + 2 * Y 1 0 - Y 0 1 + 2 * Y 1 1) / 3]

private noncomputable def exampleEStateBacktransLin :
    ((Fin 2 → Fin 2 → ℝ) × (Fin 0 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
  let fst := ContinuousLinearMap.fst ℝ (Fin 2 → Fin 2 → ℝ) (Fin 0 → ℝ)
  let y (k i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) i).comp
    ((ContinuousLinearMap.proj (R := ℝ) k).comp fst)
  ContinuousLinearMap.pi ![(1 / 3 : ℝ) • (y 0 0 + y 1 0 + y 0 1 + y 1 1), y 1 0, y 0 0]

private lemma exampleEStateBacktrans_eq_lin :
    Function.uncurry exampleEStateBacktrans = exampleEStateBacktransLin := by
  ext p i; fin_cases i <;>
    first | rfl | (simp [Function.uncurry, exampleEStateBacktrans, exampleEStateBacktransLin]; ring)

/-- `exampleEVecField` satisfies `IsFlatMIMOProcessOn` globally with `(α, κ, β, ζ) = (0, 0, 2, 0)`.
-/
theorem exampleE_isFlatMIMOProcess :
    IsFlatMIMOProcessOn (α := 0) (κ := 0) (β := 2) (ζ := 0)
      exampleEVecField exampleEForwardFlatMap exampleEStateBacktrans exampleEInputBacktrans
      Set.univ := by
  rw [isFlatMIMOProcessOn_def]
  have hflat : Dynamics.IsFlatBacktransformationOn 2 0 exampleEVecField
      exampleEStateBacktrans exampleEInputBacktrans Set.univ := by
    rw [Dynamics.isFlatBacktransformationOn_iff]; intro Y R _
    rw [exampleEStateBacktrans_eq_lin]; refine ⟨exampleEStateBacktransLin.differentiableAt, ?_⟩
    rw [exampleEStateBacktransLin.fderiv]; ext i; fin_cases i <;>
      simp [exampleEStateBacktransLin, exampleEVecField, exampleEStateBacktrans,
        exampleEInputBacktrans, Fin.init, Fin.tail] <;> ring
  refine ⟨hflat, fun _ _ _ _ _ _ ↦ isForwardFlatMapOn_iff.mpr fun _ _ k ↦ by
    fin_cases k <;> simp [exampleEStateBacktrans], fun Y R _ ↦ ?_⟩
  let x₀ := exampleEStateBacktrans (fun k ↦ Fin.init (Y k)) (Fin.init R)
  let u₀ := exampleEInputBacktrans Y R
  have hfu : HasFDerivAt (fun u : Fin 2 → ℝ ↦ exampleEVecField x₀ u (R 0)) exampleEInputLin u₀ := by
    refine hasFDerivAt_pi.mpr fun i : Fin 3 ↦ ?_; fin_cases i
    · simpa [exampleEVecField, exampleEInputLin, sub_eq_add_neg] using
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := u₀)).const_sub (-x₀ 0)
    · simpa [exampleEVecField, exampleEInputLin] using
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt
          (x := u₀)).const_add (-x₀ 1 + x₀ 0)
    · simpa [exampleEVecField, exampleEInputLin, sub_eq_add_neg] using
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt
          (x := u₀)).const_sub (-x₀ 2 + 2 * x₀ 0)
  have hinj : Function.Injective exampleEInputLin.toLinearMap := fun v₁ v₂ hv ↦ by
    ext j; fin_cases j
    · have h0 := congrFun hv 0; dsimp [exampleEInputLin] at h0; simpa using neg_inj.mp h0
    · exact congrFun hv 1
  exact ⟨hfu.differentiableAt,
    by rw [hfu.fderiv, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]⟩

/-- Every `C^2` flat-output trajectory `ξ` and arbitrary signal `ρ` reconstruct an ODE solution. -/
theorem exampleE_backtransformation_solves_ode {ξ : Fin 2 → ℝ → ℝ}
    (hξ : ∀ k, ContDiff ℝ 2 (ξ k)) (ρ : ℝ → ℝ) (s : Set ℝ) :
    Dynamics.IsControlledODESolOn exampleEVecField
      (fun t ↦ exampleEStateBacktrans (fun k ↦ Dynamics.integratorChainState 2 (ξ k) t)
        (Dynamics.integratorChainState 0 ρ t))
      (fun t ↦ exampleEInputBacktrans (fun k ↦ Dynamics.jetVector 2 (ξ k) t)
        (Dynamics.jetVector 0 ρ t)) ρ s := by
  have hsys := exampleE_isFlatMIMOProcess; rw [isFlatMIMOProcessOn_def] at hsys
  have h0 := Dynamics.isControlledODESolOn_of_flatBacktransformation hsys.1
    (y := ξ) (p := fun _ ↦ (0 : ℝ)) (s := s) (fun k _ _ ↦ (hξ k).contDiffAt)
    (fun _ _ ↦ contDiff_const.contDiffAt) (fun _ _ ↦ Set.mem_univ _)
  exact Dynamics.isControlledODESolOn_iff.mpr fun t ht ↦
    Dynamics.isControlledODESolOn_iff.mp h0 t ht

/-- Any `C^2` operating strategy `π` and `C^2` rate `ρ` solve `exampleEVecField`. -/
theorem exampleE_operatingStrategy_solves_ode {π : Fin 2 → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hπ : ∀ k, ContDiff ℝ 2 (π k)) (hρ : ContDiff ℝ 2 ρ) (s : Set ℝ) :
    Dynamics.IsControlledODESolOn exampleEVecField
      (fun t ↦ reducedStateMap 2 0 exampleEStateBacktrans π (rampingStateVec 2 ρ t))
      (fun t ↦ reducedInputMap 2 0 exampleEInputBacktrans π (rampingStateVec 2 ρ t)
        (iteratedDeriv 2 ρ t)) ρ s := by
  have hsys := exampleE_isFlatMIMOProcess; rw [isFlatMIMOProcessOn_def] at hsys
  exact reduced_solves_ode_of_flat hsys.1 hπ hρ s

/-! ### Illustrative Model `(IM)`: Quadratic MIMO process and two disconnected feasible regions -/

/-- Vector field `(IMa)`–`(IMc)` in 0-based indexing: `ẋ₀ = x₁ + ρ`, `ẋ₁ = -x₁ + u₀`,
`ẋ₂ = x₁^2 + u₁`. -/
def illustrativeVecField (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (r : ℝ) : Fin 3 → ℝ :=
  ![x 1 + r, -x 1 + u 0, x 1 ^ 2 + u 1]
theorem illustrativeVecField_def (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (r : ℝ) :
    illustrativeVecField x u r = ![x 1 + r, -x 1 + u 0, x 1 ^ 2 + u 1] := by rfl
@[simp, grind =] theorem illustrativeVecField_apply (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (r : ℝ)
    (i : Fin 3) : illustrativeVecField x u r i = ![x 1 + r, -x 1 + u 0, x 1 ^ 2 + u 1] i := by rfl

/-- Forward flat-output map `φ(x) = (x₀, x₂)` (`(x₁, x₃)` in 1-based indexing). -/
def illustrativeForwardFlatMap (x : Fin 3 → ℝ) (_ : Fin 2 → Fin 1 → ℝ) (_ : Fin 1 → ℝ) :
    Fin 2 → ℝ := ![x 0, x 2]
@[simp, grind =] theorem illustrativeForwardFlatMap_apply (x : Fin 3 → ℝ) (U : Fin 2 → Fin 1 → ℝ)
    (R : Fin 1 → ℝ) (k : Fin 2) : illustrativeForwardFlatMap x U R k = ![x 0, x 2] k := by rfl

/-- Exact MIMO state backtransformation of orders `(β, ζ) = (2, 1)`: `x₀ = ξ₀`, `x₁ = ξ₀' - ρ`,
`x₂ = ξ₁`. -/
def illustrativeFlatStateBacktrans (Y : Fin 2 → Fin 2 → ℝ) (R : Fin 1 → ℝ) : Fin 3 → ℝ :=
  ![Y 0 0, Y 0 1 - R 0, Y 1 0]

/-- Exact MIMO input backtransformation of orders `(β, ζ) = (2, 1)`: `u₀ = ξ₀'' - ρ' + (ξ₀' - ρ)`,
`u₁ = ξ₁' - (ξ₀' - ρ)^2`. -/
def illustrativeFlatInputBacktrans (Y : Fin 2 → Fin 3 → ℝ) (R : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Y 0 2 - R 1 + (Y 0 1 - R 0), Y 1 1 - (Y 0 1 - R 0) ^ 2]

/-- Global flatness of `illustrativeVecField` with exact orders `(α, κ, β, ζ) = (0, 0, 2, 1)`. -/
theorem illustrativeModel_isFlatMIMOProcess :
    IsFlatMIMOProcessOn (α := 0) (κ := 0) (β := 2) (ζ := 1) illustrativeVecField
      illustrativeForwardFlatMap illustrativeFlatStateBacktrans illustrativeFlatInputBacktrans
      Set.univ := by
  rw [isFlatMIMOProcessOn_def]
  have hflat : Dynamics.IsFlatBacktransformationOn 2 1 illustrativeVecField
      illustrativeFlatStateBacktrans illustrativeFlatInputBacktrans Set.univ := by
    have hcq := Dynamics.isFlatBacktransformationOn_coupledQuadratic
    rw [Dynamics.isFlatBacktransformationOn_iff] at hcq ⊢; intro Y R hYR
    have hf_eq : illustrativeVecField = fun x u p ↦ ![x 1 + p, u 0 - x 1, x 1 ^ 2 + u 1] := by
      ext x u p i; fin_cases i <;> simp [illustrativeVecField]; ring
    rw [hf_eq]; exact hcq Y R hYR
  refine ⟨hflat, fun _ _ _ _ _ _ ↦ isForwardFlatMapOn_iff.mpr fun _ _ k ↦ by
    fin_cases k <;> simp [illustrativeFlatStateBacktrans], fun Y R _ ↦ ?_⟩
  let x₀ := illustrativeFlatStateBacktrans (fun k ↦ Fin.init (Y k)) (Fin.init R)
  let u₀ := illustrativeFlatInputBacktrans Y R
  let Bu : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
    ![0, ContinuousLinearMap.proj (R := ℝ) 0, ContinuousLinearMap.proj (R := ℝ) 1]
  have hfu : HasFDerivAt (fun u : Fin 2 → ℝ ↦ illustrativeVecField x₀ u (R 0)) Bu u₀ := by
    refine hasFDerivAt_pi.mpr fun i : Fin 3 ↦ ?_; fin_cases i
    · simpa [illustrativeVecField, Bu] using (hasFDerivAt_const (𝕜 := ℝ) (x₀ 1 + R 0) u₀)
    · simpa [illustrativeVecField, Bu] using
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := u₀)).const_add (-x₀ 1)
    · simpa [illustrativeVecField, Bu] using
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt (x := u₀)).const_add (x₀ 1 ^ 2)
  have hinj : Function.Injective Bu.toLinearMap := fun v₁ v₂ hv ↦ by
    ext j; fin_cases j <;> [exact congrFun hv 1; exact congrFun hv 2]
  exact ⟨hfu.differentiableAt,
    by rw [hfu.fderiv, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]⟩

/-- Linear operating strategy `π k r = ![a, b] k * r`. -/
def illustrativeStrategy (a b : ℝ) (k : Fin 2) (r : ℝ) : ℝ := ![a, b] k * r
@[simp, grind =] theorem illustrativeStrategy_apply (a b : ℝ) (k : Fin 2) (r : ℝ) :
    illustrativeStrategy a b k r = ![a, b] k * r := by rfl

/-- Closed-form reduced state map `(S4)`: `x₀ = a * ρ`, `x₁ = a * ρ' - ρ`, `x₂ = b * ρ`. -/
def illustrativeReducedState (a b : ℝ) (φ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![a * φ 0, a * φ 1 - φ 0, b * φ 0]
@[simp, grind =] theorem illustrativeReducedState_apply (a b : ℝ) (φ : Fin 2 → ℝ) (i : Fin 3) :
    illustrativeReducedState a b φ i = ![a * φ 0, a * φ 1 - φ 0, b * φ 0] i := by rfl

/-- Closed-form reduced input map `(S5)`–`(S6)`: `u₀ = (a - 1) * ρ' - ρ + a * ν`,
`u₁ = b * ρ' - (a * ρ' - ρ)^2`. -/
def illustrativeReducedInput (a b : ℝ) (φ : Fin 2 → ℝ) (ν : ℝ) : Fin 2 → ℝ :=
  ![(a - 1) * φ 1 - φ 0 + a * ν, b * φ 1 - (a * φ 1 - φ 0) ^ 2]
@[simp, grind =] theorem illustrativeReducedInput_apply (a b : ℝ) (φ : Fin 2 → ℝ) (ν : ℝ)
    (j : Fin 2) : illustrativeReducedInput a b φ ν j =
      ![(a - 1) * φ 1 - φ 0 + a * ν, b * φ 1 - (a * φ 1 - φ 0) ^ 2] j := by rfl

private lemma deriv_illustrativeStrategy (a b : ℝ) (k : Fin 2) (r : ℝ) :
    deriv (illustrativeStrategy a b k) r = ![a, b] k :=
  (((hasDerivAt_id' r).const_mul (![a, b] k)).congr_deriv (by ring)).deriv

private lemma iteratedDeriv_two_illustrativeStrategy (a b : ℝ) (k : Fin 2) (r : ℝ) :
    iteratedDeriv 2 (illustrativeStrategy a b k) r = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (illustrativeStrategy a b k) =
    fun _ ↦ ![a, b] k from funext (deriv_illustrativeStrategy a b k), deriv_const]

/-- `reducedStateMap 2 1` under `illustrativeStrategy a b` equals `illustrativeReducedState a b`. -/
theorem reducedStateMap_illustrative_eq (a b : ℝ) (φ : Fin 2 → ℝ) :
    reducedStateMap 2 1 illustrativeFlatStateBacktrans (illustrativeStrategy a b) φ =
      illustrativeReducedState a b φ := by
  rw [reducedStateMap_def]; ext i
  fin_cases i <;> simp [illustrativeFlatStateBacktrans, deriv_illustrativeStrategy]

/-- `reducedInputMap 2 1` under `illustrativeStrategy a b` equals `illustrativeReducedInput a b`. -/
theorem reducedInputMap_illustrative_eq (a b : ℝ) (φ : Fin 2 → ℝ) (ν : ℝ) :
    reducedInputMap 2 1 illustrativeFlatInputBacktrans (illustrativeStrategy a b) φ ν =
      illustrativeReducedInput a b φ ν := by
  have hs : Fin.snoc (α := fun _ ↦ ℝ) (n := max 2 1) φ ν = ![φ 0, φ 1, ν] := by
    ext (i : Fin 3); fin_cases i <;> rfl
  have ht0 : Dynamics.jetTrunc (le_max_right 2 1) ![φ 0, φ 1, ν] 0 = φ 0 := by
    simp [Dynamics.jetTrunc_apply]
  have ht1 : Dynamics.jetTrunc (le_max_right 2 1) ![φ 0, φ 1, ν] 1 = φ 1 := by
    simp [Dynamics.jetTrunc_apply]
  have h1_0 : operatingStrategyJet 2 (max 2 1) (le_max_left 2 1) (illustrativeStrategy a b)
      ![φ 0, φ 1, ν] 0 1 = a * φ 1 := by
    simp [operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_one, Dynamics.jetVector_apply,
      Dynamics.jetTrunc_apply, iteratedDeriv_one, deriv_illustrativeStrategy]
  have h2_0 : operatingStrategyJet 2 (max 2 1) (le_max_left 2 1) (illustrativeStrategy a b)
      ![φ 0, φ 1, ν] 0 2 = a * ν := by
    simp [operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_two, Dynamics.jetVector_apply,
      Dynamics.jetTrunc_apply, iteratedDeriv_one, deriv_illustrativeStrategy,
      iteratedDeriv_two_illustrativeStrategy]
  have h1_1 : operatingStrategyJet 2 (max 2 1) (le_max_left 2 1) (illustrativeStrategy a b)
      ![φ 0, φ 1, ν] 1 1 = b * φ 1 := by
    simp [operatingStrategyJet_apply, Dynamics.faaDiBrunoJet_one, Dynamics.jetVector_apply,
      Dynamics.jetTrunc_apply, iteratedDeriv_one, deriv_illustrativeStrategy]
  rw [reducedInputMap_def, hs]; ext j; fin_cases j
  · simp only [illustrativeFlatInputBacktrans, illustrativeReducedInput, Fin.zero_eta,
      Matrix.cons_val_zero]; rw [h2_0, h1_0, ht1, ht0]; ring
  · simp only [illustrativeFlatInputBacktrans, illustrativeReducedInput, Fin.mk_one,
      Matrix.cons_val_one]; rw [h1_1, h1_0, ht0]

/-- Every `C^2` rate `ρ` lifts under `illustrativeStrategy a b` to an exact ODE solution. -/
theorem illustrativeModel_solves_ode (a b : ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (s : Set ℝ) :
    Dynamics.IsControlledODESolOn illustrativeVecField
      (fun t ↦ illustrativeReducedState a b (rampingStateVec 2 ρ t))
      (fun t ↦ illustrativeReducedInput a b (rampingStateVec 2 ρ t) (iteratedDeriv 2 ρ t)) ρ s := by
  have hsys := illustrativeModel_isFlatMIMOProcess; rw [isFlatMIMOProcessOn_def] at hsys
  have hred := reduced_solves_ode_of_flat hsys.1
    (π := illustrativeStrategy a b) (fun _ ↦ contDiff_const.mul contDiff_id) hρ s
  change Dynamics.IsControlledODESolOn illustrativeVecField
    (fun t ↦ reducedStateMap 2 1 illustrativeFlatStateBacktrans (illustrativeStrategy a b)
      (rampingStateVec 2 ρ t))
    (fun t ↦ reducedInputMap 2 1 illustrativeFlatInputBacktrans (illustrativeStrategy a b)
      (rampingStateVec 2 ρ t) (iteratedDeriv 2 ρ t)) ρ s at hred
  have hx := funext fun t ↦ reducedStateMap_illustrative_eq a b (rampingStateVec 2 ρ t)
  have hu := funext fun t ↦
    reducedInputMap_illustrative_eq a b (rampingStateVec 2 ρ t) (iteratedDeriv 2 ρ t)
  rwa [hx, hu] at hred

/-- Along `illustrativeReducedState a b (rampingStateVec 2 ρ t)`, `(x₀, x₂) = (a * ρ t, b * ρ t)`.
-/
theorem illustrativeModel_output_eq (a b : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    let x := illustrativeReducedState a b (rampingStateVec 2 ρ t)
    ![x 0, x 2] = ![a * ρ t, b * ρ t] := by ext k; fin_cases k <;> simp

/-! ### Quadratic input `u₂` and exact two-disconnected-intervals characterization -/

/-- Second control input `u₂(ρ, ρ') = b * v - (a * v - r)^2` (`v = ρ'`, `r = ρ`). -/
def illustrativeU2 (a b r v : ℝ) : ℝ := b * v - (a * v - r) ^ 2
theorem illustrativeU2_def (a b r v : ℝ) :
    illustrativeU2 a b r v = b * v - (a * v - r) ^ 2 := by rfl

/-- Second coordinate of `illustrativeReducedInput` equals `illustrativeU2 a b (φ 0) (φ 1)`. -/
theorem illustrativeReducedInput_one (a b : ℝ) (φ : Fin 2 → ℝ) (ν : ℝ) :
    illustrativeReducedInput a b φ ν 1 = illustrativeU2 a b (φ 0) (φ 1) := by rfl

/-- Completing the square for `illustrativeU2` when `a ≠ 0`. -/
theorem illustrativeU2_complete_square {a : ℝ} (ha : a ≠ 0) (b r v : ℝ) :
    illustrativeU2 a b r v =
      (b * r / a + b ^ 2 / (4 * a ^ 2)) - (a * v - (r + b / (2 * a))) ^ 2 := by
  rw [illustrativeU2_def]; field_simp [ha]; ring

/-- Global vertex upper bound `illustrativeU2 a b r v ≤ b * r / a + b^2 / (4 * a^2)` for `a ≠ 0`. -/
theorem illustrativeU2_le_peak {a : ℝ} (ha : a ≠ 0) (b r v : ℝ) :
    illustrativeU2 a b r v ≤ b * r / a + b ^ 2 / (4 * a ^ 2) := by
  rw [illustrativeU2_complete_square ha]; linarith [sq_nonneg (a * v - (r + b / (2 * a)))]

/-- Attainment of the vertex peak `b * r / a + b^2 / (4 * a^2)` at `v = r / a + b / (2 * a^2)`. -/
theorem illustrativeU2_at_center {a : ℝ} (ha : a ≠ 0) (b r : ℝ) :
    illustrativeU2 a b r (r / a + b / (2 * a ^ 2)) = b * r / a + b ^ 2 / (4 * a ^ 2) := by
  rw [illustrativeU2_complete_square ha]
  have hzero : a * (r / a + b / (2 * a ^ 2)) - (r + b / (2 * a)) = 0 := by field_simp [ha]; ring
  rw [hzero]; ring

private lemma abs_sub_mem_Icc_iff_union {c d₁ d₂ v : ℝ} (hd₁ : 0 < d₁) :
    (d₁ ≤ |v - c| ∧ |v - c| ≤ d₂) ↔
      v ∈ Set.Icc (c - d₂) (c - d₁) ∪ Set.Icc (c + d₁) (c + d₂) := by
  rcases le_or_gt v c with hvc | hcv
  · rw [show |v - c| = c - v by rw [abs_of_nonpos (sub_nonpos.mpr hvc)]; ring]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨by linarith, by linarith⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, _⟩) <;> [exact ⟨by linarith, by linarith⟩; (exfalso; linarith)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hcv.le)]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨by linarith, by linarith⟩, ?_⟩
    rintro (⟨_, h2⟩ | ⟨h1, h2⟩) <;> [(exfalso; linarith); exact ⟨by linarith, by linarith⟩]

private lemma illustrativeU2_radii_lt {a b r u₂Min u₂Max : ℝ} (ha : a ≠ 0) (hmin : u₂Min < u₂Max)
    (hmax : u₂Max < b * r / a + b ^ 2 / (4 * a ^ 2)) :
    0 < Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Max) / |a| ∧
      Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Max) / |a| <
        Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Min) / |a| := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hgap₁ : 0 < b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Max := sub_pos.mpr hmax
  exact ⟨div_pos (Real.sqrt_pos.mpr hgap₁) ha_pos,
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hgap₁.le (by linarith)) ha_pos⟩

/-- **Exact two-disconnected-intervals characterization**: when `a ≠ 0` and `u₂Min < u₂Max < peak`,
`illustrativeU2 a b r v ∈ [u₂Min, u₂Max]` iff `v` lies in two symmetric intervals (`FR1 ∪ FR2`). -/
theorem illustrativeU2_mem_Icc_iff_two_intervals
    {a b r u₂Min u₂Max v : ℝ} (ha : a ≠ 0) (hmin : u₂Min < u₂Max)
    (hmax : u₂Max < b * r / a + b ^ 2 / (4 * a ^ 2)) :
    illustrativeU2 a b r v ∈ Set.Icc u₂Min u₂Max ↔
      v ∈ Set.Icc
          (r / a + b / (2 * a ^ 2) - Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Min) / |a|)
          (r / a + b / (2 * a ^ 2) - Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Max) / |a|) ∪
        Set.Icc
          (r / a + b / (2 * a ^ 2) + Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Max) / |a|)
          (r / a + b / (2 * a ^ 2) +
            Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Min) / |a|) := by
  let peak := b * r / a + b ^ 2 / (4 * a ^ 2); let c := r / a + b / (2 * a ^ 2)
  have hshift : a * v - (r + b / (2 * a)) = a * (v - c) := by dsimp only [c]; field_simp [ha]
  have hsq : illustrativeU2 a b r v = peak - (a * (v - c)) ^ 2 := by
    rw [illustrativeU2_complete_square ha, hshift]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨hd₁, _⟩ := illustrativeU2_radii_lt ha hmin hmax
  have hiff₁ : u₂Min ≤ peak - (a * (v - c)) ^ 2 ↔ |a * (v - c)| ≤ Real.sqrt (peak - u₂Min) := by
    rw [← Real.sqrt_sq_eq_abs (a * (v - c)), Real.sqrt_le_sqrt_iff (by linarith)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hiff₂ : peak - (a * (v - c)) ^ 2 ≤ u₂Max ↔ Real.sqrt (peak - u₂Max) ≤ |a * (v - c)| := by
    rw [← Real.sqrt_sq_eq_abs (a * (v - c)), Real.sqrt_le_sqrt_iff (sq_nonneg _)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hiff_abs : (Real.sqrt (peak - u₂Max) / |a| ≤ |v - c| ∧
      |v - c| ≤ Real.sqrt (peak - u₂Min) / |a|) ↔
      (Real.sqrt (peak - u₂Max) ≤ |a * (v - c)| ∧ |a * (v - c)| ≤ Real.sqrt (peak - u₂Min)) := by
    rw [abs_mul, div_le_iff₀' ha_pos, le_div_iff₀' ha_pos]
  rw [Set.mem_Icc, hsq, hiff₁, hiff₂, and_comm, ← hiff_abs]; exact abs_sub_mem_Icc_iff_union hd₁

/-- Set-level decomposition into two strictly separated disjoint intervals `FR1` and `FR2`. -/
theorem illustrativeU2_feasibleSet_eq_two_intervals {a b r u₂Min u₂Max : ℝ} (ha : a ≠ 0)
    (hmin : u₂Min < u₂Max) (hmax : u₂Max < b * r / a + b ^ 2 / (4 * a ^ 2)) :
    let peak := b * r / a + b ^ 2 / (4 * a ^ 2); let c := r / a + b / (2 * a ^ 2)
    let r₁Lo := c - Real.sqrt (peak - u₂Min) / |a|; let r₁Hi := c - Real.sqrt (peak - u₂Max) / |a|
    let r₂Lo := c + Real.sqrt (peak - u₂Max) / |a|; let r₂Hi := c + Real.sqrt (peak - u₂Min) / |a|
    {v : ℝ | illustrativeU2 a b r v ∈ Set.Icc u₂Min u₂Max} =
        Set.Icc r₁Lo r₁Hi ∪ Set.Icc r₂Lo r₂Hi ∧ r₁Lo < r₁Hi ∧ r₁Hi < r₂Lo ∧ r₂Lo < r₂Hi ∧
      Disjoint (Set.Icc r₁Lo r₁Hi) (Set.Icc r₂Lo r₂Hi) := by
  intro peak c r₁Lo r₁Hi r₂Lo r₂Hi; obtain ⟨hd₁, hd₂⟩ := illustrativeU2_radii_lt ha hmin hmax
  refine ⟨Set.ext fun v ↦ illustrativeU2_mem_Icc_iff_two_intervals ha hmin hmax,
    by linarith, by linarith, by linarith,
    Set.disjoint_iff.mpr fun v ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]⟩

/-- Above the vertex threshold (`u₂Min ≤ peak ≤ u₂Max`), the feasible set is a single interval. -/
theorem illustrativeU2_mem_Icc_iff_single_interval {a b r u₂Min u₂Max v : ℝ} (ha : a ≠ 0)
    (hmin : u₂Min ≤ b * r / a + b ^ 2 / (4 * a ^ 2))
    (hmax : b * r / a + b ^ 2 / (4 * a ^ 2) ≤ u₂Max) :
    illustrativeU2 a b r v ∈ Set.Icc u₂Min u₂Max ↔ v ∈ Set.Icc
      (r / a + b / (2 * a ^ 2) - Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Min) / |a|)
      (r / a + b / (2 * a ^ 2) + Real.sqrt (b * r / a + b ^ 2 / (4 * a ^ 2) - u₂Min) / |a|) := by
  let peak := b * r / a + b ^ 2 / (4 * a ^ 2); let c := r / a + b / (2 * a ^ 2)
  have hshift : a * v - (r + b / (2 * a)) = a * (v - c) := by dsimp only [c]; field_simp [ha]
  have hsq : illustrativeU2 a b r v = peak - (a * (v - c)) ^ 2 := by
    rw [illustrativeU2_complete_square ha, hshift]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hup : peak - (a * (v - c)) ^ 2 ≤ u₂Max := by linarith [sq_nonneg (a * (v - c))]
  have hiff₁ : u₂Min ≤ peak - (a * (v - c)) ^ 2 ↔ |v - c| ≤ Real.sqrt (peak - u₂Min) / |a| := by
    rw [le_div_iff₀' ha_pos, ← abs_mul, ← Real.sqrt_sq_eq_abs (a * (v - c)),
      Real.sqrt_le_sqrt_iff (sub_nonneg.mpr hmin)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Set.mem_Icc, hsq, and_iff_left hup, hiff₁, abs_sub_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Binary active-region indicator characterization (`z ∈ {0, 1}`) in the two-region regime. -/
theorem illustrativeU2_mem_Icc_iff_binary_region {a b r u₂Min u₂Max v : ℝ} (ha : a ≠ 0)
    (hmin : u₂Min < u₂Max) (hmax : u₂Max < b * r / a + b ^ 2 / (4 * a ^ 2)) :
    let peak := b * r / a + b ^ 2 / (4 * a ^ 2); let c := r / a + b / (2 * a ^ 2)
    let r₁Lo := c - Real.sqrt (peak - u₂Min) / |a|; let r₁Hi := c - Real.sqrt (peak - u₂Max) / |a|
    let r₂Lo := c + Real.sqrt (peak - u₂Max) / |a|; let r₂Hi := c + Real.sqrt (peak - u₂Min) / |a|
    illustrativeU2 a b r v ∈ Set.Icc u₂Min u₂Max ↔ ∃ z : ℝ, Optimization.IsBinary z ∧
      (1 - z) * r₁Lo + z * r₂Lo ≤ v ∧ v ≤ (1 - z) * r₁Hi + z * r₂Hi := by
  intro peak c r₁Lo r₁Hi r₂Lo r₂Hi
  rw [illustrativeU2_mem_Icc_iff_two_intervals ha hmin hmax]; constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, Or.inl rfl, by dsimp only [r₁Lo, c, peak]; linarith,
        by dsimp only [r₁Hi, c, peak]; linarith⟩
    · exact ⟨1, Or.inr rfl, by dsimp only [r₂Lo, c, peak]; linarith,
        by dsimp only [r₂Hi, c, peak]; linarith⟩
  · rintro ⟨z, rfl | rfl, h1, h2⟩
    · exact Or.inl ⟨by dsimp only [r₁Lo, c, peak] at h1; linarith,
        by dsimp only [r₁Hi, c, peak] at h2; linarith⟩
    · exact Or.inr ⟨by dsimp only [r₂Lo, c, peak] at h1; linarith,
        by dsimp only [r₂Hi, c, peak] at h2; linarith⟩

/-- Conservative single-interval restriction soundness (`FR1` or `FR2`) via `IsBoundFeasible`. -/
theorem illustrativeModel_conservative_region_feasible
    {a b u₂Min u₂Max : ℝ} (ha : a ≠ 0) (hmin : u₂Min < u₂Max) {ρ : ℝ → ℝ} {s : Set ℝ}
    (hmax : ∀ t ∈ s, u₂Max < b * ρ t / a + b ^ 2 / (4 * a ^ 2))
    (hreg : IsBoundFeasible
        (fun t ↦ ρ t / a + b / (2 * a ^ 2) -
          Real.sqrt (b * ρ t / a + b ^ 2 / (4 * a ^ 2) - u₂Min) / |a|)
        (fun t ↦ ρ t / a + b / (2 * a ^ 2) -
          Real.sqrt (b * ρ t / a + b ^ 2 / (4 * a ^ 2) - u₂Max) / |a|) (deriv ρ) s ∨
      IsBoundFeasible
        (fun t ↦ ρ t / a + b / (2 * a ^ 2) +
          Real.sqrt (b * ρ t / a + b ^ 2 / (4 * a ^ 2) - u₂Max) / |a|)
        (fun t ↦ ρ t / a + b / (2 * a ^ 2) +
          Real.sqrt (b * ρ t / a + b ^ 2 / (4 * a ^ 2) - u₂Min) / |a|) (deriv ρ) s) :
    ∀ t ∈ s, illustrativeReducedInput a b (rampingStateVec 2 ρ t) (iteratedDeriv 2 ρ t) 1 ∈
      Set.Icc u₂Min u₂Max := by
  intro t ht; rw [illustrativeReducedInput_one, rampingStateVec_apply, rampingStateVec_apply]
  change illustrativeU2 a b (iteratedDeriv 0 ρ t) (iteratedDeriv 1 ρ t) ∈ Set.Icc u₂Min u₂Max
  rw [iteratedDeriv_zero, iteratedDeriv_one,
    illustrativeU2_mem_Icc_iff_two_intervals ha hmin (hmax t ht)]
  exact hreg.elim (fun h1 ↦ Or.inl ((isBoundFeasible_iff.mp h1) t ht))
    fun h2 ↦ Or.inr ((isBoundFeasible_iff.mp h2) t ht)

/-- Concrete verification at `(a, b, r) = (1, 0, 0)` with `[-4, -1]`, giving `[-2, -1] ∪ [1, 2]`. -/
theorem illustrativeU2_two_intervals_at_zero :
    {v : ℝ | illustrativeU2 1 0 0 v ∈ Set.Icc (-4) (-1)} = Set.Icc (-2) (-1) ∪ Set.Icc 1 2 ∧
      (-2 : ℝ) < -1 ∧ (-1 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc 1 2) := by
  refine ⟨Set.ext fun v ↦ ?_, by norm_num, by norm_num, by norm_num,
    Set.disjoint_iff.mpr fun v ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]⟩
  have h := illustrativeU2_mem_Icc_iff_two_intervals (a := 1) (b := 0) (r := 0) (u₂Min := -4)
    (u₂Max := -1) (v := v) one_ne_zero (by norm_num) (by norm_num)
  rw [show (0 : ℝ) * 0 / 1 + 0 ^ 2 / (4 * 1 ^ 2) - (-4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num),
    show (0 : ℝ) * 0 / 1 + 0 ^ 2 / (4 * 1 ^ 2) - (-1 : ℝ) = 1 by norm_num, Real.sqrt_one] at h
  norm_num at h; exact h

/-- Concrete verification at `(a, b, r) = (1, 2, 1)` with `[-1, 2]`, giving `[0, 1] ∪ [3, 4]`. -/
theorem illustrativeU2_two_intervals_at_nominal :
    {v : ℝ | illustrativeU2 1 2 1 v ∈ Set.Icc (-1) 2} = Set.Icc 0 1 ∪ Set.Icc 3 4 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 ∧ (3 : ℝ) < 4 ∧ Disjoint (Set.Icc (0 : ℝ) 1) (Set.Icc 3 4) := by
  refine ⟨Set.ext fun v ↦ ?_, by norm_num, by norm_num, by norm_num,
    Set.disjoint_iff.mpr fun v ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]⟩
  have h := illustrativeU2_mem_Icc_iff_two_intervals (a := 1) (b := 2) (r := 1) (u₂Min := -1)
    (u₂Max := 2) (v := v) one_ne_zero (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * 1 / 1 + 2 ^ 2 / (4 * 1 ^ 2) - (-1 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num),
    show (2 : ℝ) * 1 / 1 + 2 ^ 2 / (4 * 1 ^ 2) - (2 : ℝ) = 1 by norm_num, Real.sqrt_one] at h
  norm_num at h; exact h

end Papers.arxiv_2205_14598

end
