module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Zachary Stevens,
   "Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations",
   arXiv:2206.02905, https://arxiv.org/abs/2206.02905. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02905.AdjointError
public import Papers.arxiv_2206_02905.NonstandardQoI
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ODE Applications: Harmonic Oscillator, Lorenz, and Two-Body (`arXiv:2206.02905`, §5.2–5.4)

This module formalizes the three ordinary differential equation applications in Section 5
(`\S 5.2`--`\S 5.4`) of Jehanzeb Chaudhry and Zachary Stevens,
*Adjoint-based Adaptive Multi-Level Monte Carlo for Differential Equations* (`arXiv:2206.02905`),
verified under standard Lean axioms:

1. **Harmonic oscillator (`\S 5.2`)**: second-order-to-first-order system
   equivalence (`harmonicOscillator_secondOrder_iff_strongSolution`), standard QoI adjoint error
   representation at `T = 3` (`harmonicOscillator_standard_error_representation`), and
   nonstandard time-to-event two-adjoint representation (`harmonicOscillator_nsqoi_two_adjoints`).
2. **Nonlinear Lorenz system (`\S 5.3`)**: exact `3 × 3` spatial Fréchet
   derivative (`hasFDerivAt_lorenzRHS`), two-adjoint error representation
   (`lorenz_nsqoi_two_adjoints`), and a concrete Lorenz state at `(σ, r, b) = (10, 28, 8/3)`
   exhibiting the denominator discrepancy in `\eqref{eq:nsqoi_ode}`
   (`lorenz_nonlinear_denominator_discrepancy`).
3. **Two-body problem (`\S 5.4`)**: collision-guarded Fréchet
   differentiability (`differentiableAt_twoBodyRHS`, `contDiffAt_twoBodyRHS`) and two-adjoint
   nonstandard QoI error representation (`twoBody_nsqoi_two_adjoints`).

## Main declarations

- Harmonic oscillator (`\S 5.2`):
  `Papers.arxiv_2206_02905.harmonicOscillatorMatrix`,
  `Papers.arxiv_2206_02905.harmonicOscillatorForcing`,
  `Papers.arxiv_2206_02905.harmonicOscillatorRHS`,
  `Papers.arxiv_2206_02905.harmonicOscillatorInit`, `Papers.arxiv_2206_02905.harmonicStdWeight`,
  `Papers.arxiv_2206_02905.harmonicOscillator_secondOrder_iff_strongSolution`,
  `Papers.arxiv_2206_02905.harmonicOscillator_standard_error_representation`,
  `Papers.arxiv_2206_02905.harmonicOscillator_nsqoi_denominator_eq`,
  `Papers.arxiv_2206_02905.harmonicOscillator_nsqoi_two_adjoints`.
- Lorenz system (`\S 5.3`):
  `Papers.arxiv_2206_02905.lorenzRHS`, `Papers.arxiv_2206_02905.lorenzInit`,
  `Papers.arxiv_2206_02905.lorenzStdWeight`, `Papers.arxiv_2206_02905.lorenzJacobian`,
  `Papers.arxiv_2206_02905.hasFDerivAt_lorenzRHS`,
  `Papers.arxiv_2206_02905.lorenz_nsqoi_two_adjoints`,
  `Papers.arxiv_2206_02905.lorenz_nonlinear_denominator_discrepancy`.
- Two-body problem (`\S 5.4`):
  `Papers.arxiv_2206_02905.twoBodyRadiusSq`, `Papers.arxiv_2206_02905.twoBodyRHS`,
  `Papers.arxiv_2206_02905.twoBodyInit`, `Papers.arxiv_2206_02905.twoBodyStdWeight`,
  `Papers.arxiv_2206_02905.contDiffAt_twoBodyRHS`,
  `Papers.arxiv_2206_02905.differentiableAt_twoBodyRHS`,
  `Papers.arxiv_2206_02905.twoBody_nsqoi_two_adjoints`.

## Source correspondence

- `main.tex` (`arXiv:2206.02905`), Section 5.2
  (`main.tex:568-615`, `733-756`):
  harmonic oscillator system, standard QoI error representation (where `\phi(T) = 1` in
  `main.tex:612` denotes the 2-vector terminal condition `\phi(T) = \psi = (1, 0)^\top`), and
  nonstandard QoI two-adjoint decomposition.
- `main.tex:868-911`: Lorenz system, Jacobian, two-adjoint formulas, and
  nonlinear denominator discrepancy.
- `main.tex:1006-1042`: planar two-body ODE,
  differentiability away from collision, and two-adjoint error formulas.

## Formalization notes

See `Papers/arxiv_2206_02905/README.md` (`## Formalization Notes`) for documented statement
discrepancies and machine-checked counterexamples.
-/

public section

namespace Papers.arxiv_2206_02905

open MeasureTheory Set TopologicalSpace Filter
open scoped RealInnerProductSpace Topology ContDiff

/-! ### Private EuclideanSpace Basis-Decomposition Helpers -/

section EuclideanHelpers

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, (v.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma hasDerivAt_euclideanSpace_iff {d : ℕ}
    (u u' : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt u (u' t) t ↔
      ∀ i : Fin d, HasDerivAt (fun s ↦ (u s).ofLp i) ((u' t).ofLp i) t := by
  constructor
  · intro hu i
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hu)
  · intro hcoord
    have hsum0 := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦
      (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
    have hfun : (∑ i : Fin d, fun s ↦ (u s).ofLp i • EuclideanSpace.single i (1 : ℝ)) =
        fun s ↦ ∑ i : Fin d, (u s).ofLp i • EuclideanSpace.single i (1 : ℝ) :=
      funext fun s ↦ Finset.sum_apply s Finset.univ _
    rw [hfun] at hsum0
    have hu_eq : (fun s ↦ ∑ i : Fin d, (u s).ofLp i • EuclideanSpace.single i (1 : ℝ)) = u :=
      funext fun s ↦ (euclideanSpace_eq_sum_single (u s)).symm
    rw [hu_eq, ← euclideanSpace_eq_sum_single (u' t)] at hsum0
    exact hsum0

private lemma continuous_euclideanSpace_of_coords {d : ℕ} {X : Type*} [TopologicalSpace X]
    (g : X → EuclideanSpace ℝ (Fin d))
    (h : ∀ i : Fin d, Continuous (fun x ↦ (g x).ofLp i)) :
    Continuous g := by
  have hsum : Continuous (fun x ↦ ∑ i : Fin d, (g x).ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((h a).smul continuous_const).add ih
  have hg_eq : (fun x ↦ ∑ i : Fin d, (g x).ofLp i • EuclideanSpace.single i (1 : ℝ)) = g :=
    funext fun x ↦ (euclideanSpace_eq_sum_single (g x)).symm
  rwa [hg_eq] at hsum

private lemma contDiff_euclideanSpace_of_coords {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : WithTop ℕ∞) (g : E → EuclideanSpace ℝ (Fin d))
    (h : ∀ i : Fin d, ContDiff ℝ n (fun x ↦ (g x).ofLp i)) :
    ContDiff ℝ n g := by
  have hsum : ContDiff ℝ n (fun x ↦ ∑ i : Fin d, (g x).ofLp i • EuclideanSpace.single i (1 : ℝ)) :=
    ContDiff.sum fun i _ ↦ (h i).smul contDiff_const
  have hg_eq : (fun x ↦ ∑ i : Fin d, (g x).ofLp i • EuclideanSpace.single i (1 : ℝ)) = g :=
    funext fun x ↦ (euclideanSpace_eq_sum_single (g x)).symm
  rwa [hg_eq] at hsum

private lemma contDiffAt_euclideanSpace_of_coords {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : WithTop ℕ∞) (g : E → EuclideanSpace ℝ (Fin d)) (x : E)
    (h : ∀ i : Fin d, ContDiffAt ℝ n (fun z ↦ (g z).ofLp i) x) :
    ContDiffAt ℝ n g x := by
  have hsum : ContDiffAt ℝ n
      (fun z ↦ ∑ i : Fin d, (g z).ofLp i • EuclideanSpace.single i (1 : ℝ)) x :=
    ContDiffAt.sum fun i _ ↦ (h i).smul contDiffAt_const
  have hg_eq : (fun z ↦ ∑ i : Fin d, (g z).ofLp i • EuclideanSpace.single i (1 : ℝ)) = g :=
    funext fun z ↦ (euclideanSpace_eq_sum_single (g z)).symm
  rwa [hg_eq] at hsum

end EuclideanHelpers

/-! ### 1. Section 5.2: Harmonic Oscillator -/

section HarmonicOscillator

/-- First-order harmonic oscillator matrix `A = [[0, -1], [k/m, c/m]]` on `ℝ²`
(`\eqref{eq:harm_osc}`, `main.tex:585-588`, where `c = 1`). -/
noncomputable def harmonicOscillatorMatrix (k m c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![-(u.ofLp 1), (k / m) * u.ofLp 0 + (c / m) * u.ofLp 1]
      map_add' := fun u v ↦ by
        ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp [add_comm], by simp; ring⟩
      map_smul' := fun a u ↦ by
        ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp, by simp; ring⟩ }

lemma harmonicOscillatorMatrix_def (k m c : ℝ) :
    harmonicOscillatorMatrix k m c =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦
            WithLp.toLp 2 ![-(u.ofLp 1), (k / m) * u.ofLp 0 + (c / m) * u.ofLp 1]
          map_add' := fun u v ↦ by
            ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp [add_comm], by simp; ring⟩
          map_smul' := fun a u ↦ by
            ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp, by simp; ring⟩ } := by
  rfl

@[simp, grind =]
lemma harmonicOscillatorMatrix_apply_ofLp_zero (k m c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (harmonicOscillatorMatrix k m c u).ofLp 0 = -(u.ofLp 1) := by
  rw [harmonicOscillatorMatrix_def, LinearMap.coe_toContinuousLinearMap']; simp

@[simp, grind =]
lemma harmonicOscillatorMatrix_apply_ofLp_one (k m c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (harmonicOscillatorMatrix k m c u).ofLp 1 = (k / m) * u.ofLp 0 + (c / m) * u.ofLp 1 := by
  rw [harmonicOscillatorMatrix_def, LinearMap.coe_toContinuousLinearMap']; simp

@[simp, grind =]
lemma harmonicOscillatorMatrix_adjoint_ofLp_zero (k m c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ((harmonicOscillatorMatrix k m c).adjoint v).ofLp 0 = (k / m) * v.ofLp 1 := by
  have h : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      (harmonicOscillatorMatrix k m c).adjoint v⟫ = (k / m) * v.ofLp 1 := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, mul_comm]
  simpa [EuclideanSpace.inner_single_left] using h

@[simp, grind =]
lemma harmonicOscillatorMatrix_adjoint_ofLp_one (k m c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ((harmonicOscillatorMatrix k m c).adjoint v).ofLp 1 = -(v.ofLp 0) + (c / m) * v.ofLp 1 := by
  have h : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      (harmonicOscillatorMatrix k m c).adjoint v⟫ = -(v.ofLp 0) + (c / m) * v.ofLp 1 := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply]
    ring
  simpa [EuclideanSpace.inner_single_left] using h

/-- Harmonic oscillator forcing vector `f̃(t) = (0, (F₀ / m) cos(ν t + θ_d))`
(`\eqref{eq:harm_osc}`, `main.tex:593-595`, with `F₀ = 50, ν = 10, θ_d = 0`). -/
noncomputable def harmonicOscillatorForcing (F₀ m ν θ_d t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, (F₀ / m) * Real.cos (ν * t + θ_d)]

lemma harmonicOscillatorForcing_def (F₀ m ν θ_d : ℝ) :
    harmonicOscillatorForcing F₀ m ν θ_d =
      fun t ↦ WithLp.toLp 2 ![0, (F₀ / m) * Real.cos (ν * t + θ_d)] := by rfl

@[simp, grind =]
lemma harmonicOscillatorForcing_ofLp_zero (F₀ m ν θ_d t : ℝ) :
    (harmonicOscillatorForcing F₀ m ν θ_d t).ofLp 0 = 0 := by simp [harmonicOscillatorForcing]

@[simp, grind =]
lemma harmonicOscillatorForcing_ofLp_one (F₀ m ν θ_d t : ℝ) :
    (harmonicOscillatorForcing F₀ m ν θ_d t).ofLp 1 =
      (F₀ / m) * Real.cos (ν * t + θ_d) := by simp [harmonicOscillatorForcing]

/-- First-order right-hand side `f(u, t) = f̃(t) - A u` for the harmonic oscillator
(`\eqref{eq:harm_osc}`, `main.tex:579-597`). -/
noncomputable def harmonicOscillatorRHS (k m c F₀ ν θ_d : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  harmonicOscillatorForcing F₀ m ν θ_d t - harmonicOscillatorMatrix k m c u

lemma harmonicOscillatorRHS_def (k m c F₀ ν θ_d : ℝ) :
    harmonicOscillatorRHS k m c F₀ ν θ_d =
      fun u t ↦ harmonicOscillatorForcing F₀ m ν θ_d t - harmonicOscillatorMatrix k m c u := by rfl

@[simp, grind =]
lemma harmonicOscillatorRHS_apply (k m c F₀ ν θ_d : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicOscillatorRHS k m c F₀ ν θ_d u t =
      harmonicOscillatorForcing F₀ m ν θ_d t - harmonicOscillatorMatrix k m c u := by rfl

/-- Initial state `u(0) = (5, 0)^T` for the harmonic oscillator (`main.tex:572, 598`). -/
noncomputable def harmonicOscillatorInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]

lemma harmonicOscillatorInit_def : harmonicOscillatorInit = WithLp.toLp 2 ![5, 0] := by rfl

@[simp, grind =]
lemma harmonicOscillatorInit_ofLp_zero : harmonicOscillatorInit.ofLp 0 = 5 := by
  simp [harmonicOscillatorInit]

@[simp, grind =]
lemma harmonicOscillatorInit_ofLp_one : harmonicOscillatorInit.ofLp 1 = 0 := by
  simp [harmonicOscillatorInit]

/-- QoI weight `ψ = (1, 0)^T` selecting position `u₁` (`main.tex:604, 734`). -/
noncomputable def harmonicStdWeight : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

lemma harmonicStdWeight_def : harmonicStdWeight = WithLp.toLp 2 ![1, 0] := by rfl

@[simp, grind =]
lemma harmonicStdWeight_ofLp_zero : harmonicStdWeight.ofLp 0 = 1 := by simp [harmonicStdWeight]

@[simp, grind =]
lemma harmonicStdWeight_ofLp_one : harmonicStdWeight.ofLp 1 = 0 := by simp [harmonicStdWeight]

/-- Equivalence between the second-order scalar harmonic oscillator IVP
`pos'' = -(k/m) pos - (c/m) vel + (F₀/m) cos(ν t + θ_d)` with `pos(0) = 5, vel(0) = 0`
(`main.tex:570-573`) and the first-order system `u' = f̃(t) - A u` (`\eqref{eq:harm_osc}`) for
`u(t) = (pos(t), vel(t))^T`. -/
theorem harmonicOscillator_secondOrder_iff_strongSolution
    (pos vel : ℝ → ℝ) (k m c F₀ ν θ_d T : ℝ) :
    IsODEStrongSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d) harmonicOscillatorInit T
        (fun t ↦ WithLp.toLp 2 ![pos t, vel t]) ↔
      (pos 0 = 5 ∧ vel 0 = 0) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          HasDerivAt pos (vel t) t ∧
          HasDerivAt vel
            (-(k / m) * pos t - (c / m) * vel t + (F₀ / m) * Real.cos (ν * t + θ_d)) t := by
  rw [isODEStrongSolutionOn_iff]
  constructor
  · rintro ⟨hinit, hode⟩
    refine ⟨⟨?_, ?_⟩, fun t ht ↦ ?_⟩
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hinit
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hinit
    · have hc := (hasDerivAt_euclideanSpace_iff _ _ t).mp (hode t ht)
      refine ⟨by simpa using hc 0, ?_⟩
      have h1 := hc 1
      rw [harmonicOscillatorRHS_apply, PiLp.sub_apply, harmonicOscillatorForcing_ofLp_one,
        harmonicOscillatorMatrix_apply_ofLp_one] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      convert h1 using 2
      ring
  · rintro ⟨⟨hpos0, hvel0⟩, hode⟩
    refine ⟨by ext i; fin_cases i <;> simp [hpos0, hvel0], fun t ht ↦ ?_⟩
    rw [hasDerivAt_euclideanSpace_iff]
    intro i
    fin_cases i
    · simpa using (hode t ht).1
    · change HasDerivAt (fun s ↦ (!₂[pos s, vel s]).ofLp 1)
        ((harmonicOscillatorRHS k m c F₀ ν θ_d !₂[pos t, vel t] t).ofLp 1) t
      have h2 := (hode t ht).2
      rw [harmonicOscillatorRHS_apply, PiLp.sub_apply, harmonicOscillatorForcing_ofLp_one,
        harmonicOscillatorMatrix_apply_ofLp_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      convert h2 using 2
      ring

private lemma continuous_harmonicOscillatorForcing (F₀ m ν θ_d : ℝ) :
    Continuous (harmonicOscillatorForcing F₀ m ν θ_d) := by
  refine continuous_euclideanSpace_of_coords _ fun i ↦ ?_
  fin_cases i
  · simp [continuous_const]
  · simp only
    exact continuous_const.mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))

/-- **Section 5.2.1 (`main.tex:604-614`)**: Standard QoI error representation for the harmonic
oscillator (`T = 3` in the paper), specializing Theorem 3.2 (`ode_standard_error_representation`)
and the linear-adjoint coincidence (`isODEAdjointSolutionOn_affine_iff`). Here `φ` satisfies
`-φ'(t) + Aᵀ φ(t) = 0` on `[0, T]` with vector terminal condition `φ(T) = ψ = (1, 0)^T`. -/
theorem harmonicOscillator_standard_error_representation
    {k m c F₀ ν θ_d T : ℝ} {u U U' φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hT : 0 < T)
    (hu : IsODEStrongSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      harmonicOscillatorInit T u)
    (hU0 : U 0 = harmonicOscillatorInit)
    (hU : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt U (U' t) t)
    (hU'_cont : ContinuousOn U' (Icc 0 T))
    (hφ : IsLinearizedODEAdjointSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      U T harmonicStdWeight φ) :
    odeStandardQoI T harmonicStdWeight u - odeStandardQoI T harmonicStdWeight U =
      ∫ t in (0 : ℝ)..T,
        ⟪harmonicOscillatorForcing F₀ m ν θ_d t - U' t - harmonicOscillatorMatrix k m c (U t),
          φ t⟫ := by
  have hf_c1 : ∀ t ∈ Icc (0 : ℝ) T,
      ContDiff ℝ 1 (fun z ↦ harmonicOscillatorRHS k m c F₀ ν θ_d z t) := fun t _ ↦ by
    rw [harmonicOscillatorRHS_def]
    exact contDiff_const.sub (harmonicOscillatorMatrix k m c).contDiff
  have hU_cont : ContinuousOn U (Icc 0 T) := fun t ht ↦
    (hU t ht).differentiableAt.continuousAt.continuousWithinAt
  have hfU_cont : ContinuousOn (fun t ↦ harmonicOscillatorRHS k m c F₀ ν θ_d (U t) t) (Icc 0 T) :=
    (continuous_harmonicOscillatorForcing F₀ m ν θ_d).continuousOn.sub
      ((harmonicOscillatorMatrix k m c).continuous.comp_continuousOn hU_cont)
  have hφ' : IsODEAdjointSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      u U T harmonicStdWeight φ :=
    (isODEAdjointSolutionOn_affine_iff (harmonicOscillatorForcing F₀ m ν θ_d)
      (harmonicOscillatorMatrix k m c) u U T harmonicStdWeight φ).mpr hφ
  rw [ode_standard_error_representation hT le_rfl hu hU0 hU hf_c1 hfU_cont hU'_cont hφ']
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [harmonicOscillatorRHS_apply, ← inner_sub_left]
  congr 1
  module

/-- **Section 5.2.2 (`main.tex:739`)**: Exact linear-ODE denominator formula for the harmonic
oscillator nonstandard QoI, specializing `nsqoi_linear_ode_denominator_eq`. -/
theorem harmonicOscillator_nsqoi_denominator_eq
    (k m c F₀ ν θ_d : ℝ) (U : ℝ → EuclideanSpace ℝ (Fin 2))
    (e_c : EuclideanSpace ℝ (Fin 2)) (t_c : ℝ) :
    nsqoiDenominator harmonicStdWeight (harmonicOscillatorRHS k m c F₀ ν θ_d) U e_c t_c =
      ⟪U t_c, (harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight⟫ -
        ⟪harmonicOscillatorForcing F₀ m ν θ_d t_c, harmonicStdWeight⟫ +
        ⟪e_c, (harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight⟫ :=
  nsqoi_linear_ode_denominator_eq harmonicStdWeight
    (harmonicOscillatorForcing F₀ m ν θ_d) (harmonicOscillatorMatrix k m c) U e_c t_c

/-- **Section 5.2.2 (`main.tex:738-755`)**: Two-adjoint error representation for the nonstandard
time-to-event QoI on the harmonic oscillator, expressing both `⟪e(t_c), ψ⟫` and
`⟪e(t_c), Aᵀ ψ⟫` via `φ₁` (`φ₁(t_c) = ψ`) and `φ₂` (`φ₂(t_c) = Aᵀ ψ`), together with the exact
ratio for `t_t - t_c`. -/
theorem harmonicOscillator_nsqoi_two_adjoints
    {k m c F₀ ν θ_d R T t_t t_c : ℝ} {u U U' φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (htc0 : 0 < t_c) (htcT : t_c ≤ T)
    (hu : IsODEStrongSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      harmonicOscillatorInit T u)
    (hU0 : U 0 = harmonicOscillatorInit)
    (hU : ∀ t ∈ Icc (0 : ℝ) t_c, HasDerivAt U (U' t) t)
    (hU'_cont : ContinuousOn U' (Icc 0 t_c))
    (hφ₁ : IsLinearizedODEAdjointSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      U t_c harmonicStdWeight φ₁)
    (hφ₂ : IsLinearizedODEAdjointSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      U t_c ((harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight) φ₂)
    (huR : ⟪u t_t, harmonicStdWeight⟫ = R)
    (hUR : ⟪U t_c, harmonicStdWeight⟫ = R)
    (hden : nsqoiDenominator harmonicStdWeight (harmonicOscillatorRHS k m c F₀ ν θ_d) U
      (u t_c - U t_c) t_c -
      nsqoiStateRemainder harmonicStdWeight (harmonicOscillatorRHS k m c F₀ ν θ_d) u U t_c ≠ 0) :
    ⟪u t_c - U t_c, harmonicStdWeight⟫ =
      (∫ t in (0 : ℝ)..t_c,
        ⟪harmonicOscillatorForcing F₀ m ν θ_d t - U' t - harmonicOscillatorMatrix k m c (U t),
          φ₁ t⟫) ∧
    ⟪u t_c - U t_c, (harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight⟫ =
      (∫ t in (0 : ℝ)..t_c,
        ⟪harmonicOscillatorForcing F₀ m ν θ_d t - U' t - harmonicOscillatorMatrix k m c (U t),
          φ₂ t⟫) ∧
    t_t - t_c =
      (⟪u t_c - U t_c, harmonicStdWeight⟫ +
        nsqoiTimeRemainder harmonicStdWeight (harmonicOscillatorRHS k m c F₀ ν θ_d) u t_c t_t) /
        (⟪U t_c, (harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight⟫ -
          ⟪harmonicOscillatorForcing F₀ m ν θ_d t_c, harmonicStdWeight⟫ +
          ⟪u t_c - U t_c, (harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight⟫ -
          nsqoiStateRemainder harmonicStdWeight (harmonicOscillatorRHS k m c F₀ ν θ_d)
            u U t_c) := by
  have hf_c1 : ∀ t ∈ Icc (0 : ℝ) t_c,
      ContDiff ℝ 1 (fun z ↦ harmonicOscillatorRHS k m c F₀ ν θ_d z t) := fun t _ ↦ by
    rw [harmonicOscillatorRHS_def]
    exact contDiff_const.sub (harmonicOscillatorMatrix k m c).contDiff
  have hU_cont : ContinuousOn U (Icc 0 t_c) := fun t ht ↦
    (hU t ht).differentiableAt.continuousAt.continuousWithinAt
  have hfU_cont : ContinuousOn (fun t ↦ harmonicOscillatorRHS k m c F₀ ν θ_d (U t) t) (Icc 0 t_c) :=
    (continuous_harmonicOscillatorForcing F₀ m ν θ_d).continuousOn.sub
      ((harmonicOscillatorMatrix k m c).continuous.comp_continuousOn hU_cont)
  have hφ₁' : IsODEAdjointSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      u U t_c harmonicStdWeight φ₁ :=
    (isODEAdjointSolutionOn_affine_iff (harmonicOscillatorForcing F₀ m ν θ_d)
      (harmonicOscillatorMatrix k m c) u U t_c harmonicStdWeight φ₁).mpr hφ₁
  have hφ₂' : IsODEAdjointSolutionOn (harmonicOscillatorRHS k m c F₀ ν θ_d)
      u U t_c ((harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight) φ₂ :=
    (isODEAdjointSolutionOn_affine_iff (harmonicOscillatorForcing F₀ m ν θ_d)
      (harmonicOscillatorMatrix k m c) u U t_c
      ((harmonicOscillatorMatrix k m c).adjoint harmonicStdWeight) φ₂).mpr hφ₂
  have h1 := ode_standard_error_representation htc0 htcT hu hU0 hU hf_c1 hfU_cont hU'_cont hφ₁'
  have h2 := ode_standard_error_representation htc0 htcT hu hU0 hU hf_c1 hfU_cont hU'_cont hφ₂'
  simp only [odeStandardQoI_apply, ← inner_sub_left] at h1 h2
  have hres1 : ∫ t in (0 : ℝ)..t_c,
      ⟪harmonicOscillatorRHS k m c F₀ ν θ_d (U t) t - U' t, φ₁ t⟫ =
      ∫ t in (0 : ℝ)..t_c,
        ⟪harmonicOscillatorForcing F₀ m ν θ_d t - U' t - harmonicOscillatorMatrix k m c (U t),
          φ₁ t⟫ := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [harmonicOscillatorRHS_apply]
    congr 1
    module
  have hres2 : ∫ t in (0 : ℝ)..t_c,
      ⟪harmonicOscillatorRHS k m c F₀ ν θ_d (U t) t - U' t, φ₂ t⟫ =
      ∫ t in (0 : ℝ)..t_c,
        ⟪harmonicOscillatorForcing F₀ m ν θ_d t - U' t - harmonicOscillatorMatrix k m c (U t),
          φ₂ t⟫ := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [harmonicOscillatorRHS_apply]
    congr 1
    module
  have hf_diff : DifferentiableAt ℝ
      (fun z ↦ harmonicOscillatorRHS k m c F₀ ν θ_d z t_c) (U t_c) :=
    (hf_c1 t_c ⟨htc0.le, le_rfl⟩).differentiable_one.differentiableAt
  have hns := nsqoi_error_representation huR hUR hf_diff hden
  rw [harmonicOscillator_nsqoi_denominator_eq] at hns
  exact ⟨h1.trans hres1, h2.trans hres2, hns⟩

end HarmonicOscillator

/-! ### 2. Section 5.3: Nonlinear Lorenz System -/

section LorenzSystem

/-- Autonomous nonlinear Lorenz right-hand side (`\eqref{eq:Lorenz}`, `main.tex:873-875`):
`f(u) = (σ(u₂ - u₁), r u₁ - u₂ - u₁ u₃, u₁ u₂ - b u₃)^T` (with `σ = 10, r = 28, b = 8/3`). -/
noncomputable def lorenzRHS (σ r b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![σ * (u.ofLp 1 - u.ofLp 0),
      r * u.ofLp 0 - u.ofLp 1 - u.ofLp 0 * u.ofLp 2,
      u.ofLp 0 * u.ofLp 1 - b * u.ofLp 2]

lemma lorenzRHS_def (σ r b : ℝ) :
    lorenzRHS σ r b = fun u ↦ WithLp.toLp 2
      ![σ * (u.ofLp 1 - u.ofLp 0),
        r * u.ofLp 0 - u.ofLp 1 - u.ofLp 0 * u.ofLp 2,
        u.ofLp 0 * u.ofLp 1 - b * u.ofLp 2] := by
  rfl

@[simp, grind =]
lemma lorenzRHS_ofLp_zero (σ r b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (lorenzRHS σ r b u).ofLp 0 = σ * (u.ofLp 1 - u.ofLp 0) := by
  simp [lorenzRHS]

@[simp, grind =]
lemma lorenzRHS_ofLp_one (σ r b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (lorenzRHS σ r b u).ofLp 1 = r * u.ofLp 0 - u.ofLp 1 - u.ofLp 0 * u.ofLp 2 := by
  simp [lorenzRHS]

@[simp, grind =]
lemma lorenzRHS_ofLp_two (σ r b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (lorenzRHS σ r b u).ofLp 2 = u.ofLp 0 * u.ofLp 1 - b * u.ofLp 2 := by simp [lorenzRHS]

/-- Initial condition `u(0) = (θ, 0, 24)^T` for the Lorenz system (`\eqref{eq:Lorenz}`,
`main.tex:881-883`). -/
noncomputable def lorenzInit (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![θ, 0, 24]

lemma lorenzInit_def (θ : ℝ) : lorenzInit θ = WithLp.toLp 2 ![θ, 0, 24] := by rfl

@[simp, grind =]
lemma lorenzInit_ofLp_zero (θ : ℝ) : (lorenzInit θ).ofLp 0 = θ := by simp [lorenzInit]

@[simp, grind =]
lemma lorenzInit_ofLp_one (θ : ℝ) : (lorenzInit θ).ofLp 1 = 0 := by simp [lorenzInit]

@[simp, grind =]
lemma lorenzInit_ofLp_two (θ : ℝ) : (lorenzInit θ).ofLp 2 = 24 := by simp [lorenzInit]

/-- QoI weight `ψ = (1, 0, 0)^T` selecting the first Lorenz coordinate (`main.tex:889`). -/
noncomputable def lorenzStdWeight : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

lemma lorenzStdWeight_def : lorenzStdWeight = WithLp.toLp 2 ![1, 0, 0] := by rfl

@[simp, grind =]
lemma lorenzStdWeight_ofLp_zero : lorenzStdWeight.ofLp 0 = 1 := by simp [lorenzStdWeight]

@[simp, grind =]
lemma lorenzStdWeight_ofLp_one : lorenzStdWeight.ofLp 1 = 0 := by simp [lorenzStdWeight]

@[simp, grind =]
lemma lorenzStdWeight_ofLp_two : lorenzStdWeight.ofLp 2 = 0 := by simp [lorenzStdWeight]

/-- Spatial Jacobian `∇_u f(u) = [[-σ, σ, 0], [r - u₃, -1, -u₁], [u₂, u₁, -b]]` of the Lorenz
vector field (`main.tex:894-910`). -/
noncomputable def lorenzJacobian (σ r b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        ![-σ * v.ofLp 0 + σ * v.ofLp 1,
          (r - u.ofLp 2) * v.ofLp 0 - v.ofLp 1 - u.ofLp 0 * v.ofLp 2,
          u.ofLp 1 * v.ofLp 0 + u.ofLp 0 * v.ofLp 1 - b * v.ofLp 2]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp <;> ring }

lemma lorenzJacobian_def (σ r b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzJacobian σ r b u =
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2
            ![-σ * v.ofLp 0 + σ * v.ofLp 1,
              (r - u.ofLp 2) * v.ofLp 0 - v.ofLp 1 - u.ofLp 0 * v.ofLp 2,
              u.ofLp 1 * v.ofLp 0 + u.ofLp 0 * v.ofLp 1 - b * v.ofLp 2]
          map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp <;> ring } := by rfl

@[simp, grind =]
lemma lorenzJacobian_apply_ofLp_zero (σ r b : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    (lorenzJacobian σ r b u v).ofLp 0 = -σ * v.ofLp 0 + σ * v.ofLp 1 := by
  rw [lorenzJacobian_def, LinearMap.coe_toContinuousLinearMap']; simp

@[simp, grind =]
lemma lorenzJacobian_apply_ofLp_one (σ r b : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    (lorenzJacobian σ r b u v).ofLp 1 =
      (r - u.ofLp 2) * v.ofLp 0 - v.ofLp 1 - u.ofLp 0 * v.ofLp 2 := by
  rw [lorenzJacobian_def, LinearMap.coe_toContinuousLinearMap']; simp

@[simp, grind =]
lemma lorenzJacobian_apply_ofLp_two (σ r b : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    (lorenzJacobian σ r b u v).ofLp 2 =
      u.ofLp 1 * v.ofLp 0 + u.ofLp 0 * v.ofLp 1 - b * v.ofLp 2 := by
  rw [lorenzJacobian_def, LinearMap.coe_toContinuousLinearMap']; simp

@[simp, grind =]
lemma lorenzJacobian_adjoint_ofLp_zero (σ r b : ℝ) (u ψ : EuclideanSpace ℝ (Fin 3)) :
    ((lorenzJacobian σ r b u).adjoint ψ).ofLp 0 =
      -σ * ψ.ofLp 0 + (r - u.ofLp 2) * ψ.ofLp 1 + u.ofLp 1 * ψ.ofLp 2 := by
  have h : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      (lorenzJacobian σ r b u).adjoint ψ⟫ =
      -σ * ψ.ofLp 0 + (r - u.ofLp 2) * ψ.ofLp 1 + u.ofLp 1 * ψ.ofLp 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]; ring
  simpa [EuclideanSpace.inner_single_left] using h

@[simp, grind =]
lemma lorenzJacobian_adjoint_ofLp_one (σ r b : ℝ) (u ψ : EuclideanSpace ℝ (Fin 3)) :
    ((lorenzJacobian σ r b u).adjoint ψ).ofLp 1 =
      σ * ψ.ofLp 0 - ψ.ofLp 1 + u.ofLp 0 * ψ.ofLp 2 := by
  have h : ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
      (lorenzJacobian σ r b u).adjoint ψ⟫ =
      σ * ψ.ofLp 0 - ψ.ofLp 1 + u.ofLp 0 * ψ.ofLp 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]; ring
  simpa [EuclideanSpace.inner_single_left] using h

@[simp, grind =]
lemma lorenzJacobian_adjoint_ofLp_two (σ r b : ℝ) (u ψ : EuclideanSpace ℝ (Fin 3)) :
    ((lorenzJacobian σ r b u).adjoint ψ).ofLp 2 = -u.ofLp 0 * ψ.ofLp 1 - b * ψ.ofLp 2 := by
  have h : ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
      (lorenzJacobian σ r b u).adjoint ψ⟫ = -u.ofLp 0 * ψ.ofLp 1 - b * ψ.ofLp 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]; ring
  simpa [EuclideanSpace.inner_single_left] using h

/-- Exact spatial Fréchet derivative of `lorenzRHS σ r b` at any state `u ∈ ℝ³`. -/
theorem hasFDerivAt_lorenzRHS (σ r b : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenzRHS σ r b) (lorenzJacobian σ r b u) u := by
  let p (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp i) (p i) u :=
    fun i ↦ (p i).hasFDerivAt
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ σ * (v.ofLp 1 - v.ofLp 0))
      (σ • (p 1 - p 0)) u := ((hp 1).sub (hp 0)).const_mul σ
  have h1 : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ r * v.ofLp 0 - v.ofLp 1 - v.ofLp 0 * v.ofLp 2)
      ((r • p 0 - p 1) - (u.ofLp 0 • p 2 + u.ofLp 2 • p 0)) u :=
    (((hp 0).const_mul r).sub (hp 1)).sub ((hp 0).mul (hp 2))
  have h2 : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0 * v.ofLp 1 - b * v.ofLp 2)
      ((u.ofLp 0 • p 1 + u.ofLp 1 • p 0) - b • p 2) u :=
    ((hp 0).mul (hp 1)).sub ((hp 2).const_mul b)
  let e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hsum := ((h0.smul_const e0).add (h1.smul_const e1)).add (h2.smul_const e2)
  have hfun : (((fun y : EuclideanSpace ℝ (Fin 3) ↦ (σ * (y.ofLp 1 - y.ofLp 0)) • e0) +
      fun y ↦ (r * y.ofLp 0 - y.ofLp 1 - y.ofLp 0 * y.ofLp 2) • e1) +
      fun y ↦ (y.ofLp 0 * y.ofLp 1 - b * y.ofLp 2) • e2) = lorenzRHS σ r b := by
    funext v; simp only [Pi.add_apply]
    rw [euclideanSpace_eq_sum_single (lorenzRHS σ r b v), Fin.sum_univ_three]
    simp [e0, e1, e2, add_assoc]
  rw [hfun] at hsum
  convert hsum using 1
  ext v i; fin_cases i <;> simp [p, e0, e1, e2] <;> ring

private lemma contDiff_lorenzRHS (σ r b : ℝ) : ContDiff ℝ 1 (lorenzRHS σ r b) := by
  refine contDiff_euclideanSpace_of_coords 1 (lorenzRHS σ r b) fun i ↦ ?_
  have hp : ∀ j : Fin 3, ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp j) :=
    fun j ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  fin_cases i
  · simpa using contDiff_const.mul ((hp 1).sub (hp 0))
  · simpa using ((contDiff_const.mul (hp 0)).sub (hp 1)).sub ((hp 0).mul (hp 2))
  · simpa using ((hp 0).mul (hp 1)).sub (contDiff_const.mul (hp 2))

/-- **Section 5.3 (`\eqref{eq:nsqoi_adjoints_ode}`, `main.tex:897-910`)**: Two-adjoint error
formulas for the nonlinear Lorenz system using the secant-averaged adjoints `φ₁` (`φ₁(t_c) = ψ`)
and `φ₂` (`φ₂(t_c) = (∇_u f(U(t_c)))ᵀ ψ`). -/
theorem lorenz_nsqoi_two_adjoints
    {σ r b θ T t_c : ℝ} {u U U' φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (htc0 : 0 < t_c) (htcT : t_c ≤ T)
    (hu : IsODEStrongSolutionOn (fun z _ ↦ lorenzRHS σ r b z) (lorenzInit θ) T u)
    (hU0 : U 0 = lorenzInit θ)
    (hU : ∀ t ∈ Icc (0 : ℝ) t_c, HasDerivAt U (U' t) t)
    (hU'_cont : ContinuousOn U' (Icc 0 t_c))
    (hφ₁ : IsODEAdjointSolutionOn (fun z _ ↦ lorenzRHS σ r b z) u U t_c lorenzStdWeight φ₁)
    (hφ₂ : IsODEAdjointSolutionOn (fun z _ ↦ lorenzRHS σ r b z) u U t_c
      ((fderiv ℝ (lorenzRHS σ r b) (U t_c)).adjoint lorenzStdWeight) φ₂) :
    ⟪u t_c - U t_c, lorenzStdWeight⟫ =
      (∫ t in (0 : ℝ)..t_c, ⟪lorenzRHS σ r b (U t) - U' t, φ₁ t⟫) ∧
    ⟪u t_c - U t_c, (fderiv ℝ (lorenzRHS σ r b) (U t_c)).adjoint lorenzStdWeight⟫ =
      (∫ t in (0 : ℝ)..t_c, ⟪lorenzRHS σ r b (U t) - U' t, φ₂ t⟫) := by
  have hf_c1 : ∀ t ∈ Icc (0 : ℝ) t_c, ContDiff ℝ 1 (lorenzRHS σ r b) :=
    fun _ _ ↦ contDiff_lorenzRHS σ r b
  have hU_cont : ContinuousOn U (Icc 0 t_c) := fun t ht ↦
    (hU t ht).differentiableAt.continuousAt.continuousWithinAt
  have hfU_cont : ContinuousOn (fun t ↦ lorenzRHS σ r b (U t)) (Icc 0 t_c) :=
    (contDiff_lorenzRHS σ r b).continuous.comp_continuousOn hU_cont
  have h1 := ode_standard_error_representation htc0 htcT hu hU0 hU hf_c1 hfU_cont hU'_cont hφ₁
  have h2 := ode_standard_error_representation htc0 htcT hu hU0 hU hf_c1 hfU_cont hU'_cont hφ₂
  simp only [odeStandardQoI_apply, ← inner_sub_left] at h1 h2
  exact ⟨h1, h2⟩

/-- **Section 5.3 (`\eqref{eq:nsqoi_ode}`, `main.tex:894`)**: Concrete state on the canonical Lorenz
system `(σ, r, b) = (10, 28, 8/3)` with `ψ = (1, 0, 0)^T`, `U(t_c) = (1, 2, 0)^T`, and `e_c = 0`
where the denominator printed in `\eqref{eq:nsqoi_ode}` vanishes (`0`), whereas the exact
first-order Taylor denominator `nsqoiDenominator` equals `-10`. -/
theorem lorenz_nonlinear_denominator_discrepancy :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun z _ ↦ lorenzRHS 10 28 (8 / 3) z
    let U : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 2, 0]
    let e_c : EuclideanSpace ℝ (Fin 3) := 0
    let t_c : ℝ := 1
    nsqoiDenominator lorenzStdWeight f U e_c t_c = -10 ∧
      nsqoiNonlinearPaperDenominator lorenzStdWeight f U e_c t_c = 0 ∧
      nsqoiNonlinearPaperDenominator lorenzStdWeight f U e_c t_c ≠
        nsqoiDenominator lorenzStdWeight f U e_c t_c := by
  intro f U e_c t_c
  have hfd : fderiv ℝ (fun z ↦ f z t_c) (U t_c) = lorenzJacobian 10 28 (8 / 3) (U t_c) :=
    (hasFDerivAt_lorenzRHS 10 28 (8 / 3) (U t_c)).fderiv
  have hf_inner : ⟪f (U t_c) t_c, lorenzStdWeight⟫ = 10 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [f, U, RCLike.inner_apply]; norm_num
  have hU_adj : ⟪U t_c, (lorenzJacobian 10 28 (8 / 3) (U t_c)).adjoint lorenzStdWeight⟫ = 10 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [U, RCLike.inner_apply]; norm_num
  have hden : nsqoiDenominator lorenzStdWeight f U e_c t_c = -10 := by
    rw [nsqoiDenominator_apply, hf_inner]; dsimp only [e_c]; rw [inner_zero_left, add_zero]
  have hpaper : nsqoiNonlinearPaperDenominator lorenzStdWeight f U e_c t_c = 0 := by
    rw [nsqoiNonlinearPaperDenominator_apply, hfd, hU_adj, hf_inner]
    dsimp only [e_c]; rw [inner_zero_left, add_zero]; ring
  refine ⟨hden, hpaper, ?_⟩
  rw [hden, hpaper]; norm_num

end LorenzSystem

/-! ### 3. Section 5.4: Two-Body Problem -/

section TwoBodyProblem

/-- Squared planar orbital radius `r² = u₁² + u₂²` (`\eqref{twobody_NS}`, `main.tex:1013-1014`). -/
def twoBodyRadiusSq (u : EuclideanSpace ℝ (Fin 4)) : ℝ := (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2

lemma twoBodyRadiusSq_def :
    twoBodyRadiusSq = fun u ↦ (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by rfl

@[simp, grind =]
lemma twoBodyRadiusSq_apply (u : EuclideanSpace ℝ (Fin 4)) :
    twoBodyRadiusSq u = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by rfl

/-- Autonomous two-body right-hand side
`f(u) = (u₃, u₄, -u₁ / (u₁² + u₂²)^(3/2), -u₂ / (u₁² + u₂²)^(3/2))^T` (`\eqref{twobody_NS}`,
`main.tex:1011-1014`). -/
noncomputable def twoBodyRHS (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![u.ofLp 2, u.ofLp 3, -u.ofLp 0 / (twoBodyRadiusSq u) ^ ((3 : ℝ) / 2),
      -u.ofLp 1 / (twoBodyRadiusSq u) ^ ((3 : ℝ) / 2)]

lemma twoBodyRHS_def :
    twoBodyRHS = fun u ↦ WithLp.toLp 2
      ![u.ofLp 2, u.ofLp 3, -u.ofLp 0 / (twoBodyRadiusSq u) ^ ((3 : ℝ) / 2),
        -u.ofLp 1 / (twoBodyRadiusSq u) ^ ((3 : ℝ) / 2)] := by rfl

@[simp, grind =]
lemma twoBodyRHS_ofLp_zero (u : EuclideanSpace ℝ (Fin 4)) : (twoBodyRHS u).ofLp 0 = u.ofLp 2 := by
  simp [twoBodyRHS]

@[simp, grind =]
lemma twoBodyRHS_ofLp_one (u : EuclideanSpace ℝ (Fin 4)) : (twoBodyRHS u).ofLp 1 = u.ofLp 3 := by
  simp [twoBodyRHS]

@[simp, grind =]
lemma twoBodyRHS_ofLp_two (u : EuclideanSpace ℝ (Fin 4)) :
    (twoBodyRHS u).ofLp 2 = -u.ofLp 0 / (twoBodyRadiusSq u) ^ ((3 : ℝ) / 2) := by simp [twoBodyRHS]

@[simp, grind =]
lemma twoBodyRHS_ofLp_three (u : EuclideanSpace ℝ (Fin 4)) :
    (twoBodyRHS u).ofLp 3 = -u.ofLp 1 / (twoBodyRadiusSq u) ^ ((3 : ℝ) / 2) := by simp [twoBodyRHS]

/-- Initial condition `u(0) = (2/5, 0, 0, θ)^T` for the two-body problem (`main.tex:1017`). -/
noncomputable def twoBodyInit (θ : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2 / 5, 0, 0, θ]

lemma twoBodyInit_def (θ : ℝ) : twoBodyInit θ = WithLp.toLp 2 ![2 / 5, 0, 0, θ] := by rfl

@[simp, grind =]
lemma twoBodyInit_ofLp_zero (θ : ℝ) : (twoBodyInit θ).ofLp 0 = 2 / 5 := by simp [twoBodyInit]

@[simp, grind =]
lemma twoBodyInit_ofLp_one (θ : ℝ) : (twoBodyInit θ).ofLp 1 = 0 := by simp [twoBodyInit]

@[simp, grind =]
lemma twoBodyInit_ofLp_two (θ : ℝ) : (twoBodyInit θ).ofLp 2 = 0 := by simp [twoBodyInit]

@[simp, grind =]
lemma twoBodyInit_ofLp_three (θ : ℝ) : (twoBodyInit θ).ofLp 3 = θ := by simp [twoBodyInit]

/-- QoI weight `ψ = (1, 0, 0, 0)^T` selecting the first position coordinate (`main.tex:1021`). -/
noncomputable def twoBodyStdWeight : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]

lemma twoBodyStdWeight_def : twoBodyStdWeight = WithLp.toLp 2 ![1, 0, 0, 0] := by rfl

@[simp, grind =]
lemma twoBodyStdWeight_ofLp_zero : twoBodyStdWeight.ofLp 0 = 1 := by simp [twoBodyStdWeight]

@[simp, grind =]
lemma twoBodyStdWeight_ofLp_one : twoBodyStdWeight.ofLp 1 = 0 := by simp [twoBodyStdWeight]

@[simp, grind =]
lemma twoBodyStdWeight_ofLp_two : twoBodyStdWeight.ofLp 2 = 0 := by simp [twoBodyStdWeight]

@[simp, grind =]
lemma twoBodyStdWeight_ofLp_three : twoBodyStdWeight.ofLp 3 = 0 := by simp [twoBodyStdWeight]

/-- Away from collision (`0 < twoBodyRadiusSq u`), `twoBodyRHS` is `C¹` (`ContDiffAt ℝ 1`). -/
theorem contDiffAt_twoBodyRHS {u : EuclideanSpace ℝ (Fin 4)} (hu : 0 < twoBodyRadiusSq u) :
    ContDiffAt ℝ 1 twoBodyRHS u := by
  refine contDiffAt_euclideanSpace_of_coords 1 twoBodyRHS u fun i ↦ ?_
  have hp : ∀ j : Fin 4, ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp j) u :=
    fun j ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt
  have hr2 : ContDiffAt ℝ 1 twoBodyRadiusSq u := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hrpow : ContDiffAt ℝ 1 (fun z ↦ (twoBodyRadiusSq z) ^ ((3 : ℝ) / 2)) u :=
    hr2.rpow_const_of_ne hu.ne'
  have hrpow_ne : (twoBodyRadiusSq u) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hu ((3 : ℝ) / 2)).ne'
  fin_cases i
  · change ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 2) u
    exact hp 2
  · change ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 4) ↦ z.ofLp 3) u
    exact hp 3
  · change ContDiffAt ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ -z.ofLp 0 / (twoBodyRadiusSq z) ^ ((3 : ℝ) / 2)) u
    exact (hp 0).neg.div hrpow hrpow_ne
  · change ContDiffAt ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ -z.ofLp 1 / (twoBodyRadiusSq z) ^ ((3 : ℝ) / 2)) u
    exact (hp 1).neg.div hrpow hrpow_ne

/-- Away from collision (`0 < twoBodyRadiusSq u`), `twoBodyRHS` is Fréchet differentiable at `u`. -/
theorem differentiableAt_twoBodyRHS {u : EuclideanSpace ℝ (Fin 4)} (hu : 0 < twoBodyRadiusSq u) :
    DifferentiableAt ℝ twoBodyRHS u :=
  (contDiffAt_twoBodyRHS hu).differentiableAt one_ne_zero

/-- **Section 5.4 (`main.tex:1026-1041`)**: Two-adjoint nonstandard QoI error representations for
the planar two-body ODE along any collision-free secant tube (`0 < twoBodyRadiusSq` on the segment
connecting `U(t)` and `u(t)` for `t ∈ [0, t_c]`). -/
theorem twoBody_nsqoi_two_adjoints
    {θ T t_c : ℝ} {u U U' φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (htc0 : 0 < t_c) (htcT : t_c ≤ T)
    (hu : IsODEStrongSolutionOn (fun z _ ↦ twoBodyRHS z) (twoBodyInit θ) T u)
    (hU0 : U 0 = twoBodyInit θ)
    (hU : ∀ t ∈ Icc (0 : ℝ) t_c, HasDerivAt U (U' t) t)
    (hU'_cont : ContinuousOn U' (Icc 0 t_c))
    (hsec : ∀ t ∈ Icc (0 : ℝ) t_c, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < twoBodyRadiusSq (secantState (u t) (U t) s))
    (hφ₁ : IsODEAdjointSolutionOn (fun z _ ↦ twoBodyRHS z) u U t_c twoBodyStdWeight φ₁)
    (hφ₂ : IsODEAdjointSolutionOn (fun z _ ↦ twoBodyRHS z) u U t_c
      ((fderiv ℝ twoBodyRHS (U t_c)).adjoint twoBodyStdWeight) φ₂) :
    ⟪u t_c - U t_c, twoBodyStdWeight⟫ =
      (∫ t in (0 : ℝ)..t_c, ⟪twoBodyRHS (U t) - U' t, φ₁ t⟫) ∧
    ⟪u t_c - U t_c, (fderiv ℝ twoBodyRHS (U t_c)).adjoint twoBodyStdWeight⟫ =
      (∫ t in (0 : ℝ)..t_c, ⟪twoBodyRHS (U t) - U' t, φ₂ t⟫) := by
  have hU_noncoll : ∀ t ∈ Icc (0 : ℝ) t_c, 0 < twoBodyRadiusSq (U t) := fun t ht ↦ by
    simpa [secantState_zero] using hsec t ht 0 ⟨le_rfl, zero_le_one⟩
  have hf_diff : ∀ t ∈ Icc (0 : ℝ) t_c, ∀ s ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ twoBodyRHS (secantState (u t) (U t) s) :=
    fun t ht s hs ↦ differentiableAt_twoBodyRHS (hsec t ht s hs)
  have hf_cont : ∀ t ∈ Icc (0 : ℝ) t_c,
      ContinuousOn (fun s ↦ fderiv ℝ twoBodyRHS (secantState (u t) (U t) s)) (Icc 0 1) := by
    intro t ht s hs
    have hsc : ContinuousAt (secantState (u t) (U t)) s := by
      rw [secantState_def]
      exact ((continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)).continuousAt
    have hfd_cont : ContinuousAt (fderiv ℝ twoBodyRHS) (secantState (u t) (U t) s) :=
      (contDiffAt_twoBodyRHS (hsec t ht s hs)).continuousAt_fderiv one_ne_zero
    exact (hfd_cont.comp hsc).continuousWithinAt
  have hfU_cont : ContinuousOn (fun t ↦ twoBodyRHS (U t)) (Icc 0 t_c) := by
    intro t ht
    have hUt : ContinuousWithinAt U (Icc 0 t_c) t :=
      (hU t ht).differentiableAt.continuousAt.continuousWithinAt
    exact (differentiableAt_twoBodyRHS (hU_noncoll t ht)).continuousAt.comp_continuousWithinAt hUt
  rw [isODEStrongSolutionOn_iff] at hu
  have hinit : u 0 - U 0 = 0 := by rw [hu.1, hU0, sub_self]
  have h1 := ode_standard_error_representation_general htc0.le
    (fun t ht ↦ hu.2 t ⟨ht.1, ht.2.trans htcT⟩) hU hf_diff hf_cont hfU_cont hU'_cont hφ₁
  have h2 := ode_standard_error_representation_general htc0.le
    (fun t ht ↦ hu.2 t ⟨ht.1, ht.2.trans htcT⟩) hU hf_diff hf_cont hfU_cont hU'_cont hφ₂
  rw [hinit, inner_zero_left, zero_add] at h1 h2
  simp only [odeStandardQoI_apply, ← inner_sub_left] at h1 h2
  exact ⟨h1, h2⟩

end TwoBodyProblem

end Papers.arxiv_2206_02905
