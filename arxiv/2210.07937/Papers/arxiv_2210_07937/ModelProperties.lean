module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Omenyi, Aloysius Ezaka, Henry O.
   Adagba, Friday Oyakhire, Kafayat Elebute, Akachukwu Offia, Monday Ekhator, "Perturbation and
   bifurcation analysis of a gonorrhoea dynamics model with control", arXiv:2210.07937 (v1),
   https://arxiv.org/abs/2210.07937. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07937.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sound Model Properties and Linear Algebra of System (3.9b)

This module proves the mathematically sound algebraic, differential, and spectral properties of the
controlled gonorrhoea dynamics model `(3.9b)` from `Bifurcation_paper_4.tex` (`arXiv:2210.07937v1`):

* Total population derivative law `dN/dt = σ - μ N - γ I` and forward-invariant bound
  `dN/dt ≤ σ - μ N` on non-negative states.
* Exact disease-free steady-state characterization: a disease-free equilibrium exists for
  `vectorField p` if and only if `p.k₂ = 1`, in which case it is uniquely `trueDFEWhenK2One p`.
* Exact lower-triangular inverse `nextGenV p * nextGenVInv p = 1`, exact characteristic polynomial
  of `nextGenF p S * nextGenVInv p`, and the spectral-radius identity matching `reproductionNumber`.
* Constant-trajectory `IsSolution` and `IsForwardSolution` producers from equilibria, plus an
  explicit `k₂ < 1` non-negative endemic equilibrium and forward-solution witness.
* Exact numerical verification of the uncontrolled formula `(4.5.4)` on `table1Params`
  (`209 / 3813 < 1`) and comparison with `reproductionNumber table1Params 2000`.
* Exact nullity of `paperJacobian p (criticalPsi p)` (together with explicit right and left null
  vectors satisfying `v ⬝ᵥ h = 1`).
* Differentiability (`HasFDerivAt`) of `vectorField p` and exact formula for its Fréchet
  derivative (Jacobian matrix) at any state `x : State`.

## Main declarations

* `Papers.arxiv_2210_07937.hasDerivAt_totalPopulation`: `dN/dt = σ - μ N - γ I` along solutions.
* `Papers.arxiv_2210_07937.isEquilibrium_isDiseaseFree_iff`: DFE exists iff `p.k₂ = 1`.
* `Papers.arxiv_2210_07937.isSolution_const_of_isEquilibrium`: equilibria give global solutions.
* `Papers.arxiv_2210_07937.isForwardSolution_const_of_isEquilibrium`: equilibria give forward
  solutions.
* `Papers.arxiv_2210_07937.k2_lt_1_endemic_equilibrium_witness`: explicit `k₂ < 1` endemic
  equilibrium and constant forward-solution witness.
* `Papers.arxiv_2210_07937.nextGenV_mul_nextGenVInv`: `V * V⁻¹ = 1`.
* `Papers.arxiv_2210_07937.nextGen_det_sub_smul_eq`: exact characteristic polynomial of `F V⁻¹`.
* `Papers.arxiv_2210_07937.uncontrolledReproductionNumber_table1`: exact Table 1 value `< 1`.
* `Papers.arxiv_2210_07937.paperJacobian_det_eq_zero_iff`: `det (J(ψ)) = 0 ↔ ψ = ψ_crit`.
* `Papers.arxiv_2210_07937.hasFDerivAt_vectorField`: exact Fréchet derivative of `vectorField`.
-/

namespace Papers.arxiv_2210_07937

public section

/-- Total population ODE along any solution `x` of `(3.9b)`:
`dN/dt = σ - μ N(t) - γ I(t)`. Note that all internal transmission and treatment flows cancel
identically, leaving only recruitment `σ`, natural mortality `μ N`, and disease-induced mortality
`γ I`. -/
theorem hasDerivAt_totalPopulation (p : Params) {x : ℝ → State} (hx : IsSolution p x) (t : ℝ) :
    HasDerivAt (fun s => totalPopulation (x s))
      (p.σ - p.μ * totalPopulation (x t) - p.γ * stateI (x t)) t := by
  rw [isSolution_iff] at hx
  have hdt := hx t
  have hcoord : ∀ i : Fin 6, HasDerivAt (fun s => x s i) (vectorField p (x t) i) t :=
    fun i => (hasDerivAt_pi.mp hdt) i
  have hsum : HasDerivAt (fun s => totalPopulation (x s))
      (vectorField p (x t) 0 + vectorField p (x t) 1 + vectorField p (x t) 2
        + vectorField p (x t) 3 + vectorField p (x t) 4 + vectorField p (x t) 5) t := by
    simp only [totalPopulation_def]
    exact (((((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)).add
      (hcoord 4)).add (hcoord 5)
  convert hsum using 1
  simp only [vectorField_Q, vectorField_S, vectorField_L, vectorField_I, vectorField_R,
    vectorField_T, totalPopulation_def]
  ring

/-- Along any solution `x` with `I(t) ≥ 0`, the total population satisfies the standard
dissipation bound `dN/dt ≤ σ - μ N(t)`. -/
theorem totalPopulation_deriv_le (p : Params) {x : ℝ → State} (hx : IsSolution p x) (t : ℝ)
    (hI : 0 ≤ stateI (x t)) :
    deriv (fun s => totalPopulation (x s)) t ≤ p.σ - p.μ * totalPopulation (x t) := by
  have hd := (hasDerivAt_totalPopulation p hx t).deriv
  rw [hd]
  have hγI : 0 ≤ p.γ * stateI (x t) := mul_nonneg p.hγ.le hI
  linarith

/-- Any equilibrium of `(3.9b)` has `Q = f σ / (μ + υ)`. -/
theorem equilibrium_Q_eq (p : Params) {x : State} (hx : IsEquilibrium p x) :
    x 0 = p.f * p.σ / (p.μ + p.υ) := by
  rw [isEquilibrium_iff] at hx
  have h0 : vectorField p x 0 = 0 := congrFun hx 0
  rw [vectorField_Q] at h0
  have hμυ : p.μ + p.υ ≠ 0 := by linarith [p.hμ, p.hυ]
  field_simp [hμυ]
  linarith

/-- Any equilibrium of `(3.9b)` satisfies `T = (η(1+k₁) L + α(1+k₂) I) / (μ + ω)`. -/
theorem equilibrium_T_eq (p : Params) {x : State} (hx : IsEquilibrium p x) :
    x 5 = (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3) / (p.μ + p.ω) := by
  rw [isEquilibrium_iff] at hx
  have h5 : vectorField p x 5 = 0 := congrFun hx 5
  rw [vectorField_T] at h5
  have hμω : p.μ + p.ω ≠ 0 := by linarith [p.hμ, p.hω]
  field_simp [hμω]
  linarith

/-- Any equilibrium of `(3.9b)` satisfies `R = ω T / (μ + δ)`. -/
theorem equilibrium_R_eq (p : Params) {x : State} (hx : IsEquilibrium p x) :
    x 4 = p.ω * x 5 / (p.μ + p.δ) := by
  rw [isEquilibrium_iff] at hx
  have h4 : vectorField p x 4 = 0 := congrFun hx 4
  rw [vectorField_R] at h4
  have hμδ : p.μ + p.δ ≠ 0 := by linarith [p.hμ, p.hδ]
  field_simp [hμδ]
  linarith

/-- Exact characterization of disease-free equilibria of `(3.9b)`: a disease-free state
`x` (`L = I = R = T = 0`) is an equilibrium of `vectorField p` if and only if `p.k₂ = 1` and
`x = trueDFEWhenK2One p`. -/
theorem isEquilibrium_isDiseaseFree_iff (p : Params) (x : State) (hdf : IsDiseaseFree x) :
    IsEquilibrium p x ↔ p.k₂ = 1 ∧ x = trueDFEWhenK2One p := by
  rcases (isDiseaseFree_iff x).mp hdf with ⟨hL, hI, hR, hT⟩
  constructor
  · intro hx
    have hQ : x 0 = p.f * p.σ / (p.μ + p.υ) := equilibrium_Q_eq p hx
    rw [isEquilibrium_iff] at hx
    have h1 : vectorField p x 1 = 0 := congrFun hx 1
    have h3 : vectorField p x 3 = 0 := congrFun hx 3
    rw [vectorField_I, hL, hI] at h3
    simp only [mul_zero, zero_add, sub_zero] at h3
    rw [vectorField_S, hI, hR] at h1
    simp only [mul_zero, add_zero, sub_zero] at h1
    have hk2_or_S : p.θ * x 1 = 0 ∨ 1 - p.k₂ = 0 :=
      mul_eq_zero.mp (by linarith)
    have hS_pos : x 1 ≠ 0 := by
      intro hS0
      rw [hS0, mul_zero, zero_mul, sub_zero, hQ] at h1
      have h1f : 0 < 1 - p.f := by linarith [p.hf₁]
      have hμυ : 0 < p.μ + p.υ := by linarith [p.hμ, p.hυ]
      have hnum_pos : 0 < p.υ * (p.f * p.σ) + (p.μ + p.υ) * ((1 - p.f) * p.σ) := by
        positivity [p.hυ, p.hf₀, p.hσ]
      have h1' : p.υ * (p.f * p.σ) + (p.μ + p.υ) * ((1 - p.f) * p.σ) = 0 := by
        field_simp [hμυ.ne'] at h1
        linarith
      linarith
    have hk2 : p.k₂ = 1 := by
      rcases hk2_or_S with hθS | h1k2
      · exfalso
        exact hS_pos ((mul_eq_zero.mp hθS).resolve_left p.hθ.ne')
      · linarith
    refine ⟨hk2, ?_⟩
    rw [hk2] at h1
    simp only [sub_self, mul_zero, sub_zero] at h1
    have hS_eq : x 1 =
        (p.υ * p.f * p.σ + (p.μ + p.υ) * (1 - p.f) * p.σ) / ((p.μ + p.υ) * p.μ) := by
      have hμυ : p.μ + p.υ ≠ 0 := by linarith [p.hμ, p.hυ]
      have hμ : p.μ ≠ 0 := p.hμ.ne'
      rw [hQ] at h1
      field_simp [hμυ, hμ] at h1 ⊢
      linarith
    ext i
    fin_cases i
    · simpa [trueDFEWhenK2One_0] using hQ
    · simpa [trueDFEWhenK2One_1] using hS_eq
    · simpa [trueDFEWhenK2One_2] using hL
    · simpa [trueDFEWhenK2One_3] using hI
    · simpa [trueDFEWhenK2One_4] using hR
    · simpa [trueDFEWhenK2One_5] using hT
  · rintro ⟨hk2, rfl⟩
    rw [isEquilibrium_iff]
    ext i
    have hμυ : p.μ + p.υ ≠ 0 := by linarith [p.hμ, p.hυ]
    have hμ : p.μ ≠ 0 := p.hμ.ne'
    fin_cases i
    · change vectorField p (trueDFEWhenK2One p) 0 = 0
      rw [vectorField_Q, trueDFEWhenK2One_0]
      field_simp [hμυ]
      ring
    · change vectorField p (trueDFEWhenK2One p) 1 = 0
      rw [vectorField_S, trueDFEWhenK2One_0, trueDFEWhenK2One_1, trueDFEWhenK2One_3,
        trueDFEWhenK2One_4, hk2]
      field_simp [hμυ, hμ]
      ring
    · change vectorField p (trueDFEWhenK2One p) 2 = 0
      rw [vectorField_L, trueDFEWhenK2One_2, trueDFEWhenK2One_3]
      ring
    · change vectorField p (trueDFEWhenK2One p) 3 = 0
      rw [vectorField_I, trueDFEWhenK2One_2, trueDFEWhenK2One_3, hk2]
      ring
    · change vectorField p (trueDFEWhenK2One p) 4 = 0
      rw [vectorField_R, trueDFEWhenK2One_4, trueDFEWhenK2One_5]
      ring
    · change vectorField p (trueDFEWhenK2One p) 5 = 0
      rw [vectorField_T, trueDFEWhenK2One_2, trueDFEWhenK2One_3, trueDFEWhenK2One_5]
      ring

/-- At `p.k₂ = 1`, `trueDFEWhenK2One p` is strictly positive in `Q` and `S` and is a genuine
non-negative equilibrium of `(3.9b)`. -/
theorem trueDFEWhenK2One_nonneg_and_eq (p : Params) (hk2 : p.k₂ = 1) :
    IsNonnegState (trueDFEWhenK2One p) ∧ IsEquilibrium p (trueDFEWhenK2One p) := by
  refine ⟨?_, ?_⟩
  · rw [isNonnegState_iff]
    intro i
    have h1f : 0 < 1 - p.f := by linarith [p.hf₁]
    have hμυ : 0 < p.μ + p.υ := by linarith [p.hμ, p.hυ]
    fin_cases i
    · change 0 ≤ trueDFEWhenK2One p 0
      rw [trueDFEWhenK2One_0]
      positivity [p.hf₀, p.hσ]
    · change 0 ≤ trueDFEWhenK2One p 1
      rw [trueDFEWhenK2One_1]
      positivity [p.hυ, p.hf₀, p.hσ, p.hμ]
    · change 0 ≤ trueDFEWhenK2One p 2; rw [trueDFEWhenK2One_2]
    · change 0 ≤ trueDFEWhenK2One p 3; rw [trueDFEWhenK2One_3]
    · change 0 ≤ trueDFEWhenK2One p 4; rw [trueDFEWhenK2One_4]
    · change 0 ≤ trueDFEWhenK2One p 5; rw [trueDFEWhenK2One_5]
  · refine (isEquilibrium_isDiseaseFree_iff p (trueDFEWhenK2One p) ?_).mpr ⟨hk2, rfl⟩
    rw [isDiseaseFree_iff]
    exact ⟨trueDFEWhenK2One_2 p, trueDFEWhenK2One_3 p, trueDFEWhenK2One_4 p, trueDFEWhenK2One_5 p⟩

/-- Any equilibrium `x` of `(3.9b)` yields a constant global solution `t ↦ x`. -/
theorem isSolution_const_of_isEquilibrium (p : Params) {x : State}
    (hx : IsEquilibrium p x) : IsSolution p (fun _ => x) := by
  rw [isSolution_iff]
  intro t
  rw [(isEquilibrium_iff p x).mp hx]
  have hc : HasFDerivAt (fun _ : ℝ => x) (0 : ℝ →L[ℝ] State) t := hasFDerivAt_const x t
  simpa using hc.hasDerivAt

/-- Every global solution of `(3.9b)` is in particular a forward solution on `[0, ∞)`. -/
theorem isForwardSolution_of_isSolution (p : Params) {x : ℝ → State}
    (hx : IsSolution p x) : IsForwardSolution p x := by
  rw [isForwardSolution_iff]
  rw [isSolution_iff] at hx
  exact fun t _ => hx t

/-- Any equilibrium `x` of `(3.9b)` yields a constant forward solution `t ↦ x` on `[0, ∞)`. -/
theorem isForwardSolution_const_of_isEquilibrium (p : Params) {x : State}
    (hx : IsEquilibrium p x) : IsForwardSolution p (fun _ => x) :=
  isForwardSolution_of_isSolution p (isSolution_const_of_isEquilibrium p hx)

/-- Concrete positive parameter witness with `0 < k₂ < 1` (`k₂ = 1 / 2`) admitting the explicit
strictly positive endemic equilibrium `mkState 1 1 1 1 1 1`. -/
noncomputable def k2Lt1WitnessParams : Params where
  σ := 25 / 4
  υ := 1
  μ := 1
  η := 3 / 4
  γ := 1 / 4
  α := 1
  β := 1
  ω := 2
  δ := 1
  θ := 7 / 2
  k₁ := 1
  k₂ := 1 / 2
  f := 8 / 25
  hσ := by norm_num
  hυ := by norm_num
  hμ := by norm_num
  hη := by norm_num
  hγ := by norm_num
  hα := by norm_num
  hβ := by norm_num
  hω := by norm_num
  hδ := by norm_num
  hθ := by norm_num
  hk₁ := by norm_num
  hk₂ := by norm_num
  hf₀ := by norm_num
  hf₁ := by norm_num

/-- `mkState 1 1 1 1 1 1` is an equilibrium of `(3.9b)` at `k2Lt1WitnessParams`. -/
theorem k2Lt1WitnessParams_equilibrium :
    IsEquilibrium k2Lt1WitnessParams (mkState 1 1 1 1 1 1) := by
  have hσ : k2Lt1WitnessParams.σ = 25 / 4 := rfl
  have hυ : k2Lt1WitnessParams.υ = 1 := rfl
  have hμ : k2Lt1WitnessParams.μ = 1 := rfl
  have hη : k2Lt1WitnessParams.η = 3 / 4 := rfl
  have hγ : k2Lt1WitnessParams.γ = 1 / 4 := rfl
  have hα : k2Lt1WitnessParams.α = 1 := rfl
  have hβ : k2Lt1WitnessParams.β = 1 := rfl
  have hω : k2Lt1WitnessParams.ω = 2 := rfl
  have hδ : k2Lt1WitnessParams.δ = 1 := rfl
  have hθ : k2Lt1WitnessParams.θ = 7 / 2 := rfl
  have hk₁ : k2Lt1WitnessParams.k₁ = 1 := rfl
  have hk₂ : k2Lt1WitnessParams.k₂ = 1 / 2 := rfl
  have hf : k2Lt1WitnessParams.f = 8 / 25 := rfl
  rw [isEquilibrium_iff]
  ext i
  fin_cases i
  · change vectorField k2Lt1WitnessParams (mkState 1 1 1 1 1 1) 0 = 0
    rw [vectorField_Q, mkState_0]
    norm_num [hσ, hυ, hμ, hf]
  · change vectorField k2Lt1WitnessParams (mkState 1 1 1 1 1 1) 1 = 0
    rw [vectorField_S, mkState_0, mkState_1, mkState_3, mkState_4]
    norm_num [hσ, hυ, hμ, hδ, hθ, hk₂, hf]
  · change vectorField k2Lt1WitnessParams (mkState 1 1 1 1 1 1) 2 = 0
    rw [vectorField_L, mkState_1, mkState_2, mkState_3]
    norm_num [hμ, hη, hβ, hθ, hk₁]
  · change vectorField k2Lt1WitnessParams (mkState 1 1 1 1 1 1) 3 = 0
    rw [vectorField_I, mkState_1, mkState_2, mkState_3]
    norm_num [hμ, hγ, hα, hβ, hθ, hk₂]
  · change vectorField k2Lt1WitnessParams (mkState 1 1 1 1 1 1) 4 = 0
    rw [vectorField_R, mkState_4, mkState_5]
    norm_num [hμ, hω, hδ]
  · change vectorField k2Lt1WitnessParams (mkState 1 1 1 1 1 1) 5 = 0
    rw [vectorField_T, mkState_2, mkState_3, mkState_5]
    norm_num [hμ, hη, hα, hω, hk₁, hk₂]

/-- The constant endemic trajectory `t ↦ mkState 1 1 1 1 1 1` is a global solution of `(3.9b)`
at `k2Lt1WitnessParams`. -/
theorem k2Lt1WitnessParams_isSolution :
    IsSolution k2Lt1WitnessParams (fun _ => mkState 1 1 1 1 1 1) :=
  isSolution_const_of_isEquilibrium k2Lt1WitnessParams k2Lt1WitnessParams_equilibrium

/-- The constant endemic trajectory `t ↦ mkState 1 1 1 1 1 1` is a forward solution of `(3.9b)`
at `k2Lt1WitnessParams` (with `k₂ = 1 / 2 < 1`). -/
theorem k2Lt1WitnessParams_isForwardSolution :
    IsForwardSolution k2Lt1WitnessParams (fun _ => mkState 1 1 1 1 1 1) :=
  isForwardSolution_const_of_isEquilibrium k2Lt1WitnessParams k2Lt1WitnessParams_equilibrium

/-- Non-vacuity witness showing that when `p.k₂ < 1`, `(3.9b)` admits a non-negative endemic
equilibrium (`¬ IsDiseaseFree x`) together with constant global and forward trajectories solving
the ODE system. -/
theorem k2_lt_1_endemic_equilibrium_witness :
    ∃ (p : Params) (x : State),
      p.k₂ < 1 ∧
      IsNonnegState x ∧
      IsEquilibrium p x ∧
      ¬ IsDiseaseFree x ∧
      IsSolution p (fun _ => x) ∧
      IsForwardSolution p (fun _ => x) := by
  refine ⟨k2Lt1WitnessParams, mkState 1 1 1 1 1 1, ?_, ?_, k2Lt1WitnessParams_equilibrium, ?_,
    k2Lt1WitnessParams_isSolution, k2Lt1WitnessParams_isForwardSolution⟩
  · have hk₂ : k2Lt1WitnessParams.k₂ = 1 / 2 := rfl
    norm_num [hk₂]
  · rw [isNonnegState_iff]
    intro i
    fin_cases i <;> simp
  · rw [isDiseaseFree_iff]
    rintro ⟨hL, _, _, _⟩
    rw [mkState_2] at hL
    norm_num at hL

/-- Exact matrix inverse verification: `nextGenV p * nextGenVInv p = 1`. -/
theorem nextGenV_mul_nextGenVInv (p : Params) :
    nextGenV p * nextGenVInv p = 1 := by
  have ha₁ : latentExitRate p ≠ 0 := (latentExitRate_pos p).ne'
  have ha₂ : infectiousExitRate p ≠ 0 := (infectiousExitRate_pos p).ne'
  have ha₃ : p.μ + p.ω ≠ 0 := by linarith [p.hμ, p.hω]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [ha₁, ha₂, ha₃] <;>
    ring

/-- Exact matrix inverse verification: `nextGenVInv p * nextGenV p = 1`. -/
theorem nextGenVInv_mul_nextGenV (p : Params) :
    nextGenVInv p * nextGenV p = 1 := by
  have ha₁ : latentExitRate p ≠ 0 := (latentExitRate_pos p).ne'
  have ha₂ : infectiousExitRate p ≠ 0 := (infectiousExitRate_pos p).ne'
  have ha₃ : p.μ + p.ω ≠ 0 := by linarith [p.hμ, p.hω]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [ha₁, ha₂, ha₃] <;>
    ring

/-- Explicit entries of the true next-generation matrix `F V⁻¹`:
entry `(0, 0)` equals `R_e = β θ S / (A₁ A₂)`, entry `(0, 1)` equals `θ S / A₂` (note: there is
NO `(1 - k₂)` factor here, contrary to line 603 of `Bifurcation_paper_4.tex`), and rows 1 and 2
are identically zero. -/
theorem nextGenF_mul_nextGenVInv (p : Params) (S : ℝ) :
    nextGenF p S * nextGenVInv p =
      mat3 (reproductionNumber p S) (p.θ * S / infectiousExitRate p) 0 0 0 0 0 0 0 := by
  have ha₁ : latentExitRate p ≠ 0 := (latentExitRate_pos p).ne'
  have ha₂ : infectiousExitRate p ≠ 0 := (infectiousExitRate_pos p).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reproductionNumber_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [ha₁, ha₂]

/-- The characteristic equation `det (F V⁻¹ - λ I) = 0` holds if and only if
`λ² * (R_e - λ) = 0`, so `reproductionNumber p S` is the exact dominant eigenvalue of `F V⁻¹`. -/
theorem nextGen_det_sub_smul_eq (p : Params) (S lam : ℝ) :
    Matrix.det (nextGenF p S * nextGenVInv p - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      lam ^ 2 * (reproductionNumber p S - lam) := by
  rw [nextGenF_mul_nextGenVInv]
  rw [Matrix.det_fin_three]
  simp [mat3_apply]
  ring

/-- Numerical verification of the uncontrolled formula `(4.5.4)` on `table1Params`:
`uncontrolledReproductionNumber table1Params = 209 / 3813 < 1` (approx. `0.05481...`, whereas
equation `(4.5.4)` prints `0.09700176367 ≈ 55 / 567`). -/
theorem uncontrolledReproductionNumber_table1 :
    uncontrolledReproductionNumber table1Params = 209 / 3813 ∧
      uncontrolledReproductionNumber table1Params < 1 := by
  have hval : uncontrolledReproductionNumber table1Params = 209 / 3813 := by
    rw [uncontrolledReproductionNumber_def, paperMu0_def, paperMu1_def, paperMu2_def,
      table1Params_σ, table1Params_β, table1Params_θ, table1Params_μ, table1Params_υ,
      table1Params_f, table1Params_α, table1Params_γ, table1Params_η]
    norm_num
  exact ⟨hval, by linarith⟩

/-- At `table1Params` with the Table 1 susceptible value `S = 2000`, the controlled reproduction
number `reproductionNumber table1Params 2000` actually exceeds `1` (`25000 / 513 > 48`), in
contrast to the paper's uncontrolled value `< 1` used in `(4.5.4)`. -/
theorem table1_controlled_reproductionNumber_gt_one :
    reproductionNumber table1Params 2000 = 25000 / 513 ∧
      1 < reproductionNumber table1Params 2000 := by
  have hval : reproductionNumber table1Params 2000 = 25000 / 513 := by
    rw [reproductionNumber_def, latentExitRate_def, infectiousExitRate_def,
      table1Params_β, table1Params_θ, table1Params_μ, table1Params_η, table1Params_k₁,
      table1Params_γ, table1Params_α, table1Params_k₂]
    norm_num
  exact ⟨hval, by linarith⟩

/-- Explicit formula for the determinant of `paperJacobian p ψ`:
`det J = (μ+υ) μ (μ+ω) (μ+δ) (A₁ A₂ - β ψ)`. -/
theorem paperJacobian_det (p : Params) (ψ : ℝ) :
    Matrix.det (paperJacobian p ψ) =
      (p.μ + p.υ) * p.μ * (p.μ + p.ω) * (p.μ + p.δ) *
        (latentExitRate p * infectiousExitRate p - p.β * ψ) := by
  rw [Matrix.det_succ_column (paperJacobian p ψ) 1]
  rw [Finset.sum_eq_single 1
    (fun i _ hi => by
      fin_cases i <;> simp_all [paperJacobian_apply])
    (fun h => absurd (Finset.mem_univ 1) h)]
  let M5 : Matrix (Fin 5) (Fin 5) ℝ :=
    (paperJacobian p ψ).submatrix (Fin.succAbove 1) (Fin.succAbove 1)
  have hM5 : Matrix.det M5 = -(p.μ + p.υ) *
      ((p.μ + p.ω) * (p.μ + p.δ) *
        (latentExitRate p * infectiousExitRate p - p.β * ψ)) := by
    rw [Matrix.det_succ_row M5 0]
    rw [Finset.sum_eq_single 0
      (fun j _ hj => by
        fin_cases j <;> simp_all [M5, paperJacobian_apply, Fin.succAbove])
      (fun h => absurd (Finset.mem_univ 0) h)]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ := M5.submatrix Fin.succ Fin.succ
    have hM4 : Matrix.det M4 = (p.μ + p.ω) * (p.μ + p.δ) *
        (latentExitRate p * infectiousExitRate p - p.β * ψ) := by
      rw [Matrix.det_succ_column M4 3]
      rw [Finset.sum_eq_single 3
        (fun i _ hi => by
          fin_cases i <;> simp_all [M4, M5, paperJacobian_apply, Fin.succAbove])
        (fun h => absurd (Finset.mem_univ 3) h)]
      let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
        M4.submatrix (Fin.succAbove 3) (Fin.succAbove 3)
      have hM3 : Matrix.det M3 = -(p.μ + p.ω) *
          (latentExitRate p * infectiousExitRate p - p.β * ψ) := by
        rw [Matrix.det_fin_three]
        have he : ∀ i j : Fin 3, M3 i j = match i, j with
            | 0, 0 => -latentExitRate p
            | 0, 1 => ψ
            | 1, 0 => p.β
            | 1, 1 => -infectiousExitRate p
            | 2, 0 => p.η * (1 + p.k₁)
            | 2, 1 => p.α * (1 + p.k₂)
            | 2, 2 => -(p.μ + p.ω)
            | _, _ => 0 := by
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [M3, M4, M5, paperJacobian_apply, Fin.succAbove]
        simp only [he]
        ring
      have hM4_33 : M4 3 3 = -(p.μ + p.δ) := by
        simp [M4, M5, paperJacobian_apply, Fin.succAbove]
      have h33_sign : (-1 : ℝ) ^ (((3 : Fin 4) : ℕ) + ((3 : Fin 4) : ℕ)) = 1 := by
        have hsum : ((3 : Fin 4) : ℕ) + ((3 : Fin 4) : ℕ) = 6 := by rfl
        rw [hsum]; norm_num
      change (-1 : ℝ) ^ (((3 : Fin 4) : ℕ) + ((3 : Fin 4) : ℕ)) * M4 3 3 * Matrix.det M3 = _
      rw [h33_sign, hM4_33, hM3]
      ring
    have hM5_00 : M5 0 0 = -(p.μ + p.υ) := by
      simp [M5, paperJacobian_apply, Fin.succAbove]
    have h00_sign : (-1 : ℝ) ^ (((0 : Fin 5) : ℕ) + ((0 : Fin 5) : ℕ)) = 1 := by
      have hsum : ((0 : Fin 5) : ℕ) + ((0 : Fin 5) : ℕ) = 0 := by rfl
      rw [hsum]; norm_num
    change (-1 : ℝ) ^ (((0 : Fin 5) : ℕ) + ((0 : Fin 5) : ℕ)) * M5 0 0 * Matrix.det M4 = _
    rw [h00_sign, hM5_00, hM4]
    ring
  have h11 : paperJacobian p ψ 1 1 = -p.μ := by simp [paperJacobian_apply]
  have h11_sign : (-1 : ℝ) ^ (((1 : Fin 6) : ℕ) + ((1 : Fin 6) : ℕ)) = 1 := by
    have hsum : ((1 : Fin 6) : ℕ) + ((1 : Fin 6) : ℕ) = 2 := by rfl
    rw [hsum]; norm_num
  change (-1 : ℝ) ^ (((1 : Fin 6) : ℕ) + ((1 : Fin 6) : ℕ)) *
    paperJacobian p ψ 1 1 * Matrix.det M5 = _
  rw [h11_sign, h11, hM5]
  ring

/-- The paper's `6 × 6` Jacobian `paperJacobian p ψ` is singular if and only if
`ψ = criticalPsi p`. -/
theorem paperJacobian_det_eq_zero_iff (p : Params) (ψ : ℝ) :
    Matrix.det (paperJacobian p ψ) = 0 ↔ ψ = criticalPsi p := by
  rw [paperJacobian_det]
  have h1 : p.μ + p.υ ≠ 0 := by linarith [p.hμ, p.hυ]
  have h2 : p.μ ≠ 0 := p.hμ.ne'
  have h3 : p.μ + p.ω ≠ 0 := by linarith [p.hμ, p.hω]
  have h4 : p.μ + p.δ ≠ 0 := by linarith [p.hμ, p.hδ]
  have hβ : p.β ≠ 0 := p.hβ.ne'
  constructor
  · intro hdet
    have hfac : latentExitRate p * infectiousExitRate p - p.β * ψ = 0 := by
      rcases mul_eq_zero.mp hdet with hrest | h0
      · exfalso
        rcases mul_eq_zero.mp hrest with hrest' | h4'
        · rcases mul_eq_zero.mp hrest' with hrest'' | h3'
          · rcases mul_eq_zero.mp hrest'' with h1' | h2'
            · exact h1 h1'
            · exact h2 h2'
          · exact h3 h3'
        · exact h4 h4'
      · exact h0
    rw [criticalPsi_def]
    field_simp [hβ]
    linarith
  · intro hψ
    rw [hψ, criticalPsi_def]
    field_simp [hβ]
    ring

/-- At `ψ = criticalPsi p`, there exist exact right and left null vectors `h` and `v` of
`paperJacobian p (criticalPsi p)` satisfying `dotProduct v h = 1`. -/
theorem paperJacobian_critical_eigenvectors (p : Params) :
    ∃ h v : State,
      Matrix.mulVec (paperJacobian p (criticalPsi p)) h = 0 ∧
      Matrix.mulVec (Matrix.transpose (paperJacobian p (criticalPsi p))) v = 0 ∧
      dotProduct v h = 1 := by
  let a₁ := latentExitRate p
  let a₂ := infectiousExitRate p
  have ha₁ : a₁ ≠ 0 := (latentExitRate_pos p).ne'
  have ha₂ : a₂ ≠ 0 := (infectiousExitRate_pos p).ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hμ : p.μ ≠ 0 := p.hμ.ne'
  have hμω : p.μ + p.ω ≠ 0 := by linarith [p.hμ, p.hω]
  have hμδ : p.μ + p.δ ≠ 0 := by linarith [p.hμ, p.hδ]
  let h₃ : ℝ := a₂ / p.β
  let h₄ : ℝ := 1
  let h₅ : ℝ := (p.η * (1 + p.k₁) * h₃ + p.α * (1 + p.k₂) * h₄) / (p.μ + p.ω)
  let h₆ : ℝ := p.ω * h₅ / (p.μ + p.δ)
  let h₂ : ℝ := (p.δ * h₆ - criticalPsi p * h₄) / p.μ
  let h : State := mkState 0 h₂ h₃ h₄ h₅ h₆
  let d : ℝ := a₂ / a₁ + 1
  have hd_pos : 0 < d := by
    have ha₁p : 0 < a₁ := latentExitRate_pos p
    have ha₂p : 0 < a₂ := infectiousExitRate_pos p
    positivity
  let v : State := mkState 0 0 (p.β / (a₁ * d)) (1 / d) 0 0
  refine ⟨h, v, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (Matrix.mulVec (paperJacobian p (criticalPsi p)) h) 0 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h]
    · change (Matrix.mulVec (paperJacobian p (criticalPsi p)) h) 1 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h, h₂, h₄, h₆, criticalPsi_def]
      field_simp [hμ]
      ring
    · change (Matrix.mulVec (paperJacobian p (criticalPsi p)) h) 2 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h, h₃, h₄, criticalPsi_def, a₂]
      field_simp [hβ]
      ring
    · change (Matrix.mulVec (paperJacobian p (criticalPsi p)) h) 3 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h, h₃, h₄, a₂]
      field_simp [hβ]
      ring
    · change (Matrix.mulVec (paperJacobian p (criticalPsi p)) h) 4 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h, h₅]
      field_simp [hμω]
      ring
    · change (Matrix.mulVec (paperJacobian p (criticalPsi p)) h) 5 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h, h₆]
      field_simp [hμδ]
      ring
  · ext i
    fin_cases i
    · change (Matrix.mulVec (Matrix.transpose (paperJacobian p (criticalPsi p))) v) 0 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v]
    · change (Matrix.mulVec (Matrix.transpose (paperJacobian p (criticalPsi p))) v) 1 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v]
    · change (Matrix.mulVec (Matrix.transpose (paperJacobian p (criticalPsi p))) v) 2 = 0
      have hlat : latentExitRate p ≠ 0 := (latentExitRate_pos p).ne'
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v, a₁]
      field_simp [hlat, hd_pos.ne']
      ring
    · change (Matrix.mulVec (Matrix.transpose (paperJacobian p (criticalPsi p))) v) 3 = 0
      have hlat : latentExitRate p ≠ 0 := (latentExitRate_pos p).ne'
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v, criticalPsi_def, a₁]
      field_simp [hlat, hβ, hd_pos.ne']
      ring
    · change (Matrix.mulVec (Matrix.transpose (paperJacobian p (criticalPsi p))) v) 4 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v]
    · change (Matrix.mulVec (Matrix.transpose (paperJacobian p (criticalPsi p))) v) 5 = 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v]
  · have hlat : latentExitRate p ≠ 0 := (latentExitRate_pos p).ne'
    have hdot : dotProduct v h = p.β / (a₁ * d) * (a₂ / p.β) + 1 / d * 1 := by
      simp [v, h, dotProduct, Fin.sum_univ_six, h₃, h₄]
    have hd_val : d = a₂ / a₁ + 1 := rfl
    rw [hdot]
    field_simp [hlat, hβ, hd_pos.ne']
    rw [hd_val]
    field_simp [hlat]

/-- The true Fréchet derivative matrix of `vectorField p` at any state `x : State`.
Note the nonlinear `-θ I` and `-θ S` entries in row 1 (`dS/dt`) and `+θ I` in row 2 (`dL/dt`),
as well as `-θ(1 - k₂)` in row 1 and `+θ(1 - k₂)` in row 3 (`dI/dt`). -/
def trueJacobianMatrix (p : Params) (x : State) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => -(p.μ + p.υ)
    | 1, 0 => p.υ
    | 1, 1 => -p.μ - p.θ * (1 - p.k₂) - p.θ * x 3
    | 1, 3 => -p.θ * x 1
    | 1, 4 => p.δ
    | 2, 1 => p.θ * x 3
    | 2, 2 => -latentExitRate p
    | 2, 3 => p.θ * x 1
    | 3, 1 => p.θ * (1 - p.k₂)
    | 3, 2 => p.β
    | 3, 3 => -infectiousExitRate p
    | 4, 4 => -(p.μ + p.δ)
    | 4, 5 => p.ω
    | 5, 2 => p.η * (1 + p.k₁)
    | 5, 3 => p.α * (1 + p.k₂)
    | 5, 5 => -(p.μ + p.ω)
    | _, _ => 0

@[simp] theorem trueJacobianMatrix_apply (p : Params) (x : State) (i j : Fin 6) :
    trueJacobianMatrix p x i j = match i, j with
      | 0, 0 => -(p.μ + p.υ)
      | 1, 0 => p.υ
      | 1, 1 => -p.μ - p.θ * (1 - p.k₂) - p.θ * x 3
      | 1, 3 => -p.θ * x 1
      | 1, 4 => p.δ
      | 2, 1 => p.θ * x 3
      | 2, 2 => -latentExitRate p
      | 2, 3 => p.θ * x 1
      | 3, 1 => p.θ * (1 - p.k₂)
      | 3, 2 => p.β
      | 3, 3 => -infectiousExitRate p
      | 4, 4 => -(p.μ + p.δ)
      | 4, 5 => p.ω
      | 5, 2 => p.η * (1 + p.k₁)
      | 5, 3 => p.α * (1 + p.k₂)
      | 5, 5 => -(p.μ + p.ω)
      | _, _ => 0 := by rfl

/-- `vectorField p` is Fréchet differentiable everywhere on `State` with derivative given by
`LinearMap.toContinuousLinearMap (Matrix.toLin' (trueJacobianMatrix p x))`. -/
theorem hasFDerivAt_vectorField (p : Params) (x : State) :
    HasFDerivAt (vectorField p)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (trueJacobianMatrix p x))) x := by
  have hpi : ∀ i : Fin 6, HasFDerivAt (fun y : State => vectorField p y i)
      (ContinuousLinearMap.proj i ∘L
        LinearMap.toContinuousLinearMap (Matrix.toLin' (trueJacobianMatrix p x))) x := by
    intro i
    let proj : Fin 6 → (State →L[ℝ] ℝ) :=
      fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) j
    have hproj : ∀ j : Fin 6, HasFDerivAt (fun y : State => y j) (proj j) x :=
      fun j => (proj j).hasFDerivAt
    fin_cases i
    · have h := ((hasFDerivAt_const (p.f * p.σ) x).sub
        ((hproj 0).const_mul p.υ)).sub ((hproj 0).const_mul p.μ)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        change vectorField p y 0 = _; rw [vectorField_Q]; rfl)
      apply ContinuousLinearMap.ext
      intro v
      simp [proj, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      ring
    · have hprod : HasFDerivAt (fun y : State => p.θ * y 1 * y 3)
          (((p.θ * x 1) • proj 3) + (x 3 • (p.θ • proj 1))) x := by
        have hmul := ((hproj 1).const_mul p.θ).mul (hproj 3)
        simpa [mul_assoc] using hmul.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by simp [mul_assoc])
      have h := ((((((hproj 0).const_mul p.υ).add
        (hasFDerivAt_const ((1 - p.f) * p.σ) x)).sub
        (((hproj 1).const_mul p.θ).mul_const (1 - p.k₂))).add
        ((hproj 4).const_mul p.δ)).sub ((hproj 1).const_mul p.μ)).sub hprod
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        change vectorField p y 1 = _; rw [vectorField_S]; rfl)
      apply ContinuousLinearMap.ext
      intro v
      simp [proj, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      ring
    · have hprod : HasFDerivAt (fun y : State => p.θ * y 1 * y 3)
          (((p.θ * x 1) • proj 3) + (x 3 • (p.θ • proj 1))) x := by
        have hmul := ((hproj 1).const_mul p.θ).mul (hproj 3)
        simpa [mul_assoc] using hmul.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by simp [mul_assoc])
      have h := ((hprod.sub ((hproj 2).const_mul p.β)).sub
        ((hproj 2).const_mul p.μ)).sub ((hproj 2).const_mul (p.η * (1 + p.k₁)))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        change vectorField p y 2 = _; rw [vectorField_L]; rfl)
      apply ContinuousLinearMap.ext
      intro v
      simp [proj, Matrix.mulVec, dotProduct, Fin.sum_univ_six, latentExitRate_def]
      ring
    · have h := ((((hproj 2).const_mul p.β).add
        (((hproj 1).const_mul p.θ).mul_const (1 - p.k₂))).sub
        ((hproj 3).const_mul ((p.μ + p.γ) + p.α * (1 + p.k₂))))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        change vectorField p y 3 = _; rw [vectorField_I]; rfl)
      apply ContinuousLinearMap.ext
      intro v
      simp [proj, Matrix.mulVec, dotProduct, Fin.sum_univ_six, infectiousExitRate_def]
      ring
    · have h := (((hproj 5).const_mul p.ω).sub ((hproj 4).const_mul p.μ)).sub
        ((hproj 4).const_mul p.δ)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        change vectorField p y 4 = _; rw [vectorField_R]; rfl)
      apply ContinuousLinearMap.ext
      intro v
      simp [proj, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      ring
    · have h := (((((hproj 2).const_mul (p.η * (1 + p.k₁))).add
        ((hproj 3).const_mul (p.α * (1 + p.k₂)))).sub ((hproj 5).const_mul p.μ)).sub
        ((hproj 5).const_mul p.ω))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        change vectorField p y 5 = _; rw [vectorField_T]; rfl)
      apply ContinuousLinearMap.ext
      intro v
      simp [proj, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      ring
  exact hasFDerivAt_pi.mpr hpi

end

end Papers.arxiv_2210_07937
