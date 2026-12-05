module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Regularized Interior
   Point Methods for Constrained Optimization and Control", arXiv:2210.15825 (v1),
   https://arxiv.org/abs/2210.15825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15825.BarriersAndSubproblems

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regularized Interior Point Method (Algorithm 3.1) and Trajectory Properties

Algorithmic parameter bundles, inner tolerance schedule, iterate sequences, finite termination,
standing well-posedness assumption, subproblem KKT existence,
trajectory well-definedness, and monotonicity of penalty and barrier parameters
(`arXiv:2210.15825v1`, Section 3 & Section 4 setup; permitting `0 ≤ p.tol` to unify finite
termination for `ε > 0` and asymptotic convergence for `ε = 0`).

## Main declarations

- Parameters & tolerance schedule: `RIPMParams`, `RIPMParams.IsAdmissible`, `RIPMParams.innerTol`,
  `RIPMParams.innerTol_pos`, `RIPMParams.tendsto_innerTol_zero`,
  `RIPMParams.eventually_innerTol_eq_tol`.
- Algorithm 3.1 trajectories & well-posedness: `RIPMTrace`, `IsRIPMStepSeq`, `IsRIPMGenerated`,
  `IsRIPMFiniteTermination`, `IsSubproblemWellPosed`.
- Parameter monotonicity, subproblem KKT existence, & trajectory existence:
  `IsRIPMStepSeq.rho_pos`, `IsRIPMStepSeq.rho_antitone`, `IsRIPMStepSeq.mu_pos`,
  `IsRIPMStepSeq.mu_antitone`, `IsRIPMFiniteTermination.isEpsKKTStationary`,
  `IsRIPMStepSeq.isRIPMFiniteTermination`,
  `IsRIPMStepSeq.exists_isRIPMFiniteTermination_of_exists_epsKKTTriple`,
  `IsRIPMStepSeq.isRIPMGenerated_or_exists_finiteTermination`,
  `IsRIPMFiniteTermination.vecMin_eq_zero_of_tol_zero`,
  `IsSubproblemWellPosed.exists_isSubproblemEpsKKT`,
  `IsSubproblemWellPosed.exists_ripmTrace`.
- Joint non-vacuity witnesses live in `Papers.arxiv_2210_15825.Witnesses`:
  `exists_admissible_ripmTrace_example`, `exists_admissible_ripmTrace_nondegenerate_fin2`,
  `exists_admissible_ripmFiniteTermination_fin2`.

## Source correspondence

Formalizes Algorithm 3.1 (`TeX/Alg/ProxIP.tex`) and standing assumptions `(A1)`–
`(A2)` (`TeX/Text/convergence.tex`, lines 1–5) of `arXiv:2210.15825v1`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_15825

/-! ### 1. Algorithmic Parameters and Inner Tolerance Schedule -/

/-- Algorithmic parameters for the regularized interior point method. -/
@[ext]
structure RIPMParams (m : ℕ) where
  /-- Initial inner subproblem stationarity tolerance `ε₀`. -/
  eps0 : ℝ
  /-- Initial proximal penalty parameter `ρ₀`. -/
  rho0 : ℝ
  /-- Initial barrier parameter `μ₀`. -/
  mu0 : ℝ
  /-- Penalty contraction factor `κ_ρ`. -/
  kappaRho : ℝ
  /-- Barrier contraction factor `κ_μ`. -/
  kappaMu : ℝ
  /-- Inner tolerance contraction factor `κ_ε`. -/
  kappaEps : ℝ
  /-- Constraint-violation progress factor `θ_ρ`. -/
  thetaRho : ℝ
  /-- Complementarity progress factor `θ_μ`. -/
  thetaMu : ℝ
  /-- Safeguard set `Y ⊆ ℝ^m` for dual estimates `ŷ^k`. -/
  safeguardSet : Set (EuclideanSpace ℝ (Fin m))
  /-- Outer stopping tolerance `ε ≥ 0` (`ε = 0` in asymptotic convergence analysis). -/
  tol : ℝ

namespace RIPMParams
variable {m : ℕ}

/-- Admissibility conditions on `RIPMParams`. -/
def IsAdmissible (p : RIPMParams m) : Prop :=
  0 < p.eps0 ∧ 0 < p.rho0 ∧ 0 < p.mu0 ∧
    p.kappaRho ∈ Set.Ioo 0 1 ∧ p.kappaMu ∈ Set.Ioo 0 1 ∧ p.kappaEps ∈ Set.Ioo 0 1 ∧
    p.thetaRho ∈ Set.Ico 0 1 ∧ p.thetaMu ∈ Set.Ico 0 1 ∧
    p.safeguardSet.Nonempty ∧ Bornology.IsBounded p.safeguardSet ∧ 0 ≤ p.tol
theorem isAdmissible_def (p : RIPMParams m) : p.IsAdmissible =
    (0 < p.eps0 ∧ 0 < p.rho0 ∧ 0 < p.mu0 ∧
      p.kappaRho ∈ Set.Ioo 0 1 ∧ p.kappaMu ∈ Set.Ioo 0 1 ∧ p.kappaEps ∈ Set.Ioo 0 1 ∧
      p.thetaRho ∈ Set.Ico 0 1 ∧ p.thetaMu ∈ Set.Ico 0 1 ∧
      p.safeguardSet.Nonempty ∧ Bornology.IsBounded p.safeguardSet ∧ 0 ≤ p.tol) := rfl
@[simp, grind =] theorem isAdmissible_iff {p : RIPMParams m} : p.IsAdmissible ↔
    0 < p.eps0 ∧ 0 < p.rho0 ∧ 0 < p.mu0 ∧
      p.kappaRho ∈ Set.Ioo 0 1 ∧ p.kappaMu ∈ Set.Ioo 0 1 ∧ p.kappaEps ∈ Set.Ioo 0 1 ∧
      p.thetaRho ∈ Set.Ico 0 1 ∧ p.thetaMu ∈ Set.Ico 0 1 ∧
      p.safeguardSet.Nonempty ∧ Bornology.IsBounded p.safeguardSet ∧ 0 ≤ p.tol := Iff.rfl

section Projections
variable {p : RIPMParams m}
theorem IsAdmissible.eps0_pos (hp : p.IsAdmissible) : 0 < p.eps0 := hp.1
theorem IsAdmissible.rho0_pos (hp : p.IsAdmissible) : 0 < p.rho0 := hp.2.1
theorem IsAdmissible.mu0_pos (hp : p.IsAdmissible) : 0 < p.mu0 := hp.2.2.1
theorem IsAdmissible.kappaRho_pos (hp : p.IsAdmissible) : 0 < p.kappaRho := hp.2.2.2.1.1
theorem IsAdmissible.kappaRho_lt_one (hp : p.IsAdmissible) : p.kappaRho < 1 := hp.2.2.2.1.2
theorem IsAdmissible.kappaMu_pos (hp : p.IsAdmissible) : 0 < p.kappaMu := hp.2.2.2.2.1.1
theorem IsAdmissible.kappaMu_lt_one (hp : p.IsAdmissible) : p.kappaMu < 1 := hp.2.2.2.2.1.2
theorem IsAdmissible.kappaEps_pos (hp : p.IsAdmissible) : 0 < p.kappaEps := hp.2.2.2.2.2.1.1
theorem IsAdmissible.kappaEps_lt_one (hp : p.IsAdmissible) : p.kappaEps < 1 := hp.2.2.2.2.2.1.2
theorem IsAdmissible.thetaRho_nonneg (hp : p.IsAdmissible) : 0 ≤ p.thetaRho := hp.2.2.2.2.2.2.1.1
theorem IsAdmissible.thetaRho_lt_one (hp : p.IsAdmissible) : p.thetaRho < 1 := hp.2.2.2.2.2.2.1.2
theorem IsAdmissible.thetaMu_nonneg (hp : p.IsAdmissible) : 0 ≤ p.thetaMu := hp.2.2.2.2.2.2.2.1.1
theorem IsAdmissible.thetaMu_lt_one (hp : p.IsAdmissible) : p.thetaMu < 1 := hp.2.2.2.2.2.2.2.1.2
theorem IsAdmissible.safeguardSet_nonempty (hp : p.IsAdmissible) : p.safeguardSet.Nonempty :=
  hp.2.2.2.2.2.2.2.2.1
theorem IsAdmissible.isBounded_safeguardSet (hp : p.IsAdmissible) :
    Bornology.IsBounded p.safeguardSet := hp.2.2.2.2.2.2.2.2.2.1
theorem IsAdmissible.tol_nonneg (hp : p.IsAdmissible) : 0 ≤ p.tol := hp.2.2.2.2.2.2.2.2.2.2
end Projections

/-- Inner subproblem tolerance schedule $\epsilon_0 = \mathtt{eps0}$ and
$\epsilon_{k+1} = \max\{\varepsilon, \kappa_\epsilon \epsilon_k\}$. -/
noncomputable def innerTol (p : RIPMParams m) : ℕ → ℝ
  | 0 => p.eps0
  | k + 1 => max p.tol (p.kappaEps * p.innerTol k)
@[simp, grind =] theorem innerTol_zero (p : RIPMParams m) : p.innerTol 0 = p.eps0 := rfl
@[simp, grind =] theorem innerTol_succ (p : RIPMParams m) (k : ℕ) :
    p.innerTol (k + 1) = max p.tol (p.kappaEps * p.innerTol k) := rfl

section InnerTolLemmas
variable {p : RIPMParams m}

private lemma innerTol_succ_eq (hp : p.IsAdmissible) (k : ℕ) :
    p.innerTol (k + 1) = max p.tol (p.kappaEps ^ (k + 1) * p.eps0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [innerTol_succ, ih, mul_max_of_nonneg _ _ hp.kappaEps_pos.le, ← max_assoc,
      max_eq_left (mul_le_of_le_one_left hp.tol_nonneg hp.kappaEps_lt_one.le)]; ring_nf

/-- Positivity `0 < p.innerTol k` for all `k` under `p.IsAdmissible`. -/
theorem innerTol_pos (hp : p.IsAdmissible) (k : ℕ) : 0 < p.innerTol k := by
  induction k with
  | zero => exact hp.eps0_pos
  | succ _ ih => rw [innerTol_succ]; exact lt_max_of_lt_right (mul_pos hp.kappaEps_pos ih)

/-- When `p.tol = 0` and `p.IsAdmissible`, `p.innerTol k → 0`. -/
theorem tendsto_innerTol_zero (hp : p.IsAdmissible) (htol : p.tol = 0) :
    Tendsto p.innerTol atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun k ↦ p.innerTol (k + 1)) = fun k ↦ p.kappaEps ^ (k + 1) * p.eps0 := by
    ext k; rw [innerTol_succ_eq hp k, htol, max_eq_right]
    exact mul_nonneg (pow_nonneg hp.kappaEps_pos.le _) hp.eps0_pos.le
  rw [heq]
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.kappaEps_pos.le hp.kappaEps_lt_one).comp
    (tendsto_add_atTop_nat 1)
  simpa using hpow.mul_const p.eps0

/-- When `0 < p.tol` and `p.IsAdmissible`, `p.innerTol k = p.tol` eventually. -/
theorem eventually_innerTol_eq_tol (hp : p.IsAdmissible) (htol : 0 < p.tol) :
    ∀ᶠ k in atTop, p.innerTol k = p.tol := by
  have hpow : Tendsto (fun k : ℕ ↦ p.kappaEps ^ k * p.eps0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.kappaEps_pos.le
      hp.kappaEps_lt_one).mul_const p.eps0
  filter_upwards [hpow.eventually (Iio_mem_nhds htol), eventually_ge_atTop 1] with k hk hk1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk1)
  rw [innerTol_succ_eq hp j]; exact max_eq_left (le_of_lt hk)
end InnerTolLemmas
end RIPMParams

/-! ### 2. Algorithm 3.1 Iterate Sequences and Standing Well-Posedness -/

/-- Primal-dual-parameter iterate trajectory `(x^k, y^k, z^k, ŷ^k, λ^k, ρ_k, μ_k)` of the
regularized interior point method. -/
@[ext]
structure RIPMTrace (n m : ℕ) where
  /-- Primal iterate sequence `x^k ∈ ℝ^n`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Equality-constraint multiplier sequence `y^k ∈ ℝ^m`. -/
  y : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Bound-constraint multiplier sequence `z^k ∈ ℝ^n`. -/
  z : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Safeguarded dual estimate sequence `ŷ^k ∈ ℝ^m`. -/
  yHat : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Auxiliary proximal variable sequence `λ^k ∈ ℝ^m`. -/
  lam : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Proximal penalty parameter sequence `ρ_k ∈ ℝ`. -/
  rho : ℕ → ℝ
  /-- Barrier parameter sequence `μ_k ∈ ℝ`. -/
  mu : ℕ → ℝ

section TrajectoryDefs
variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (b : Fin n → ℝ → WithTop ℝ)
  (p : RIPMParams m)

/-- Outer-iteration transition relations of the regularized interior point method without the
stopping negation. -/
def IsRIPMStepSeq (tr : RIPMTrace n m) : Prop :=
  tr.rho 0 = p.rho0 ∧ tr.mu 0 = p.mu0 ∧ (∀ k, tr.yHat k ∈ p.safeguardSet) ∧
    (∀ k, IsSubproblemEpsKKT f c b (tr.rho k) (tr.mu k) (tr.yHat k) (p.innerTol k)
      (tr.x k) (tr.lam k) (tr.y k)) ∧
    (∀ k, tr.z k = tr.mu k • barrierGrad b (tr.x k)) ∧ tr.rho 1 = tr.rho 0 ∧
    (∀ k, if ‖c (tr.x (k + 1))‖ ≤ max p.tol (p.thetaRho * ‖c (tr.x k)‖) then
      tr.rho (k + 2) = tr.rho (k + 1) else tr.rho (k + 2) ∈ Set.Ioc 0 (p.kappaRho * tr.rho (k + 1)))
    ∧ tr.mu 1 = tr.mu 0 ∧
    (∀ k, if ‖vecMin (tr.x (k + 1)) (-tr.z (k + 1))‖ ≤
        max p.tol (p.thetaMu * ‖vecMin (tr.x k) (-tr.z k)‖) then
      tr.mu (k + 2) = tr.mu (k + 1) else tr.mu (k + 2) ∈ Set.Ioc 0 (p.kappaMu * tr.mu (k + 1)))
theorem isRIPMStepSeq_def (tr : RIPMTrace n m) : IsRIPMStepSeq f c b p tr =
    (tr.rho 0 = p.rho0 ∧ tr.mu 0 = p.mu0 ∧ (∀ k, tr.yHat k ∈ p.safeguardSet) ∧
      (∀ k, IsSubproblemEpsKKT f c b (tr.rho k) (tr.mu k) (tr.yHat k) (p.innerTol k)
        (tr.x k) (tr.lam k) (tr.y k)) ∧
      (∀ k, tr.z k = tr.mu k • barrierGrad b (tr.x k)) ∧ tr.rho 1 = tr.rho 0 ∧
      (∀ k, if ‖c (tr.x (k + 1))‖ ≤ max p.tol (p.thetaRho * ‖c (tr.x k)‖) then
        tr.rho (k + 2) = tr.rho (k + 1)
      else tr.rho (k + 2) ∈ Set.Ioc 0 (p.kappaRho * tr.rho (k + 1))) ∧ tr.mu 1 = tr.mu 0 ∧
      (∀ k, if ‖vecMin (tr.x (k + 1)) (-tr.z (k + 1))‖ ≤
          max p.tol (p.thetaMu * ‖vecMin (tr.x k) (-tr.z k)‖) then
        tr.mu (k + 2) = tr.mu (k + 1)
      else tr.mu (k + 2) ∈ Set.Ioc 0 (p.kappaMu * tr.mu (k + 1)))) := rfl

/-- Non-terminating infinite execution of the regularized interior point method. -/
def IsRIPMGenerated (tr : RIPMTrace n m) : Prop :=
  IsRIPMStepSeq f c b p tr ∧ ∀ k, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k)
theorem isRIPMGenerated_def (tr : RIPMTrace n m) : IsRIPMGenerated f c b p tr =
    (IsRIPMStepSeq f c b p tr ∧ ∀ k, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k)) := rfl

/-- Finite termination of the regularized interior point method at outer iteration `K : ℕ`. -/
def IsRIPMFiniteTermination (K : ℕ) (tr : RIPMTrace n m) : Prop :=
  tr.rho 0 = p.rho0 ∧ tr.mu 0 = p.mu0 ∧ (∀ k ≤ K, tr.yHat k ∈ p.safeguardSet) ∧
    (∀ k ≤ K, IsSubproblemEpsKKT f c b (tr.rho k) (tr.mu k) (tr.yHat k) (p.innerTol k)
      (tr.x k) (tr.lam k) (tr.y k)) ∧
    (∀ k ≤ K, tr.z k = tr.mu k • barrierGrad b (tr.x k)) ∧
    (0 < K → tr.rho 1 = tr.rho 0 ∧ tr.mu 1 = tr.mu 0) ∧
    (∀ k, k + 2 ≤ K →
      (if ‖c (tr.x (k + 1))‖ ≤ max p.tol (p.thetaRho * ‖c (tr.x k)‖) then
        tr.rho (k + 2) = tr.rho (k + 1)
      else tr.rho (k + 2) ∈ Set.Ioc 0 (p.kappaRho * tr.rho (k + 1))) ∧
      (if ‖vecMin (tr.x (k + 1)) (-tr.z (k + 1))‖ ≤
          max p.tol (p.thetaMu * ‖vecMin (tr.x k) (-tr.z k)‖) then
        tr.mu (k + 2) = tr.mu (k + 1)
      else tr.mu (k + 2) ∈ Set.Ioc 0 (p.kappaMu * tr.mu (k + 1)))) ∧
    (∀ k < K, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k)) ∧
    IsEpsKKTTriple f c p.tol (tr.x K) (tr.y K) (tr.z K)
theorem isRIPMFiniteTermination_def (K : ℕ) (tr : RIPMTrace n m) :
    IsRIPMFiniteTermination f c b p K tr =
      (tr.rho 0 = p.rho0 ∧ tr.mu 0 = p.mu0 ∧ (∀ k ≤ K, tr.yHat k ∈ p.safeguardSet) ∧
        (∀ k ≤ K, IsSubproblemEpsKKT f c b (tr.rho k) (tr.mu k) (tr.yHat k) (p.innerTol k)
          (tr.x k) (tr.lam k) (tr.y k)) ∧
        (∀ k ≤ K, tr.z k = tr.mu k • barrierGrad b (tr.x k)) ∧
        (0 < K → tr.rho 1 = tr.rho 0 ∧ tr.mu 1 = tr.mu 0) ∧
        (∀ k, k + 2 ≤ K →
          (if ‖c (tr.x (k + 1))‖ ≤ max p.tol (p.thetaRho * ‖c (tr.x k)‖) then
            tr.rho (k + 2) = tr.rho (k + 1)
          else tr.rho (k + 2) ∈ Set.Ioc 0 (p.kappaRho * tr.rho (k + 1))) ∧
          (if ‖vecMin (tr.x (k + 1)) (-tr.z (k + 1))‖ ≤
              max p.tol (p.thetaMu * ‖vecMin (tr.x k) (-tr.z k)‖) then
            tr.mu (k + 2) = tr.mu (k + 1)
          else tr.mu (k + 2) ∈ Set.Ioc 0 (p.kappaMu * tr.mu (k + 1)))) ∧
        (∀ k < K, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k)) ∧
        IsEpsKKTTriple f c p.tol (tr.x K) (tr.y K) (tr.z K)) := rfl

/-- Standing subproblem well-posedness assumption across all admissible `(ρ, μ, yHat)`. -/
def IsSubproblemWellPosed : Prop :=
  ∀ (ρ μ : ℝ) (yHat : EuclideanSpace ℝ (Fin m)),
    0 < ρ → ρ ≤ p.rho0 → 0 < μ → μ ≤ p.mu0 → yHat ∈ p.safeguardSet →
    ∃ w₀ ∈ {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
        w.ofLp.1 ∈ effectiveDom (coordBarrier b) ∧ proximalBarrierEqCon c ρ yHat w = 0},
      IsMinOn (proximalBarrierObj f b ρ μ)
        {w | w.ofLp.1 ∈ effectiveDom (coordBarrier b) ∧ proximalBarrierEqCon c ρ yHat w = 0} w₀
theorem isSubproblemWellPosed_def : IsSubproblemWellPosed f c b p =
    ∀ (ρ μ : ℝ) (yHat : EuclideanSpace ℝ (Fin m)),
      0 < ρ → ρ ≤ p.rho0 → 0 < μ → μ ≤ p.mu0 → yHat ∈ p.safeguardSet →
      ∃ w₀ ∈ {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
          w.ofLp.1 ∈ effectiveDom (coordBarrier b) ∧ proximalBarrierEqCon c ρ yHat w = 0},
        IsMinOn (proximalBarrierObj f b ρ μ)
          {w | w.ofLp.1 ∈ effectiveDom (coordBarrier b) ∧
            proximalBarrierEqCon c ρ yHat w = 0} w₀ := rfl
end TrajectoryDefs

section TrajectoryLemmas
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {b : Fin n → ℝ → WithTop ℝ}
  {p : RIPMParams m}

@[simp, grind =] theorem isRIPMStepSeq_iff {tr : RIPMTrace n m} : IsRIPMStepSeq f c b p tr ↔
    tr.rho 0 = p.rho0 ∧ tr.mu 0 = p.mu0 ∧ (∀ k, tr.yHat k ∈ p.safeguardSet) ∧
      (∀ k, IsSubproblemEpsKKT f c b (tr.rho k) (tr.mu k) (tr.yHat k) (p.innerTol k)
        (tr.x k) (tr.lam k) (tr.y k)) ∧
      (∀ k, tr.z k = tr.mu k • barrierGrad b (tr.x k)) ∧ tr.rho 1 = tr.rho 0 ∧
      (∀ k, if ‖c (tr.x (k + 1))‖ ≤ max p.tol (p.thetaRho * ‖c (tr.x k)‖) then
        tr.rho (k + 2) = tr.rho (k + 1)
      else tr.rho (k + 2) ∈ Set.Ioc 0 (p.kappaRho * tr.rho (k + 1))) ∧ tr.mu 1 = tr.mu 0 ∧
      (∀ k, if ‖vecMin (tr.x (k + 1)) (-tr.z (k + 1))‖ ≤
          max p.tol (p.thetaMu * ‖vecMin (tr.x k) (-tr.z k)‖) then
        tr.mu (k + 2) = tr.mu (k + 1)
      else tr.mu (k + 2) ∈ Set.Ioc 0 (p.kappaMu * tr.mu (k + 1))) := Iff.rfl

/-- Every penalty parameter `tr.rho k` in an admissible RIPM step sequence is strictly positive. -/
theorem IsRIPMStepSeq.rho_pos {tr : RIPMTrace n m} (hstep : IsRIPMStepSeq f c b p tr)
    (hp : p.IsAdmissible) : ∀ k, 0 < tr.rho k
  | 0 => hstep.1 ▸ hp.rho0_pos
  | 1 => (hstep.2.2.2.2.2.1.trans hstep.1) ▸ hp.rho0_pos
  | k + 2 => by
    have hupd := hstep.2.2.2.2.2.2.1 k
    split_ifs at hupd <;> [exact hupd ▸ hstep.rho_pos hp (k + 1); exact hupd.1]

/-- The penalty parameter sequence `tr.rho` is nonincreasing (`Antitone`) under `p.IsAdmissible`. -/
theorem IsRIPMStepSeq.rho_antitone {tr : RIPMTrace n m} (hstep : IsRIPMStepSeq f c b p tr)
    (hp : p.IsAdmissible) : Antitone tr.rho :=
  antitone_nat_of_succ_le fun
    | 0 => hstep.2.2.2.2.2.1.le
    | k + 1 => by
      have hupd := hstep.2.2.2.2.2.2.1 k; split_ifs at hupd
      · exact hupd.le
      · exact hupd.2.trans
          (mul_le_of_le_one_left (hstep.rho_pos hp (k + 1)).le hp.kappaRho_lt_one.le)

/-- Every barrier parameter `tr.mu k` in an admissible RIPM step sequence is strictly positive. -/
theorem IsRIPMStepSeq.mu_pos {tr : RIPMTrace n m} (hstep : IsRIPMStepSeq f c b p tr)
    (hp : p.IsAdmissible) : ∀ k, 0 < tr.mu k
  | 0 => hstep.2.1 ▸ hp.mu0_pos
  | 1 => (hstep.2.2.2.2.2.2.2.1.trans hstep.2.1) ▸ hp.mu0_pos
  | k + 2 => by
    have hupd := hstep.2.2.2.2.2.2.2.2 k
    split_ifs at hupd <;> [exact hupd ▸ hstep.mu_pos hp (k + 1); exact hupd.1]

/-- The barrier parameter sequence `tr.mu` is nonincreasing (`Antitone`) under `p.IsAdmissible`. -/
theorem IsRIPMStepSeq.mu_antitone {tr : RIPMTrace n m} (hstep : IsRIPMStepSeq f c b p tr)
    (hp : p.IsAdmissible) : Antitone tr.mu :=
  antitone_nat_of_succ_le fun
    | 0 => hstep.2.2.2.2.2.2.2.1.le
    | k + 1 => by
      have hupd := hstep.2.2.2.2.2.2.2.2 k; split_ifs at hupd
      · exact hupd.le
      · exact hupd.2.trans
          (mul_le_of_le_one_left (hstep.mu_pos hp (k + 1)).le hp.kappaMu_lt_one.le)

@[simp, grind =] theorem isRIPMGenerated_iff {tr : RIPMTrace n m} : IsRIPMGenerated f c b p tr ↔
    IsRIPMStepSeq f c b p tr ∧ ∀ k, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k) := Iff.rfl
theorem IsRIPMGenerated.isRIPMStepSeq {tr : RIPMTrace n m} (h : IsRIPMGenerated f c b p tr) :
    IsRIPMStepSeq f c b p tr := h.1
theorem IsRIPMGenerated.not_isEpsKKTTriple {tr : RIPMTrace n m} (h : IsRIPMGenerated f c b p tr)
    (k : ℕ) : ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k) := h.2 k

@[simp, grind =] theorem isRIPMFiniteTermination_iff {K : ℕ} {tr : RIPMTrace n m} :
    IsRIPMFiniteTermination f c b p K tr ↔
      tr.rho 0 = p.rho0 ∧ tr.mu 0 = p.mu0 ∧ (∀ k ≤ K, tr.yHat k ∈ p.safeguardSet) ∧
        (∀ k ≤ K, IsSubproblemEpsKKT f c b (tr.rho k) (tr.mu k) (tr.yHat k) (p.innerTol k)
          (tr.x k) (tr.lam k) (tr.y k)) ∧
        (∀ k ≤ K, tr.z k = tr.mu k • barrierGrad b (tr.x k)) ∧
        (0 < K → tr.rho 1 = tr.rho 0 ∧ tr.mu 1 = tr.mu 0) ∧
        (∀ k, k + 2 ≤ K →
          (if ‖c (tr.x (k + 1))‖ ≤ max p.tol (p.thetaRho * ‖c (tr.x k)‖) then
            tr.rho (k + 2) = tr.rho (k + 1)
          else tr.rho (k + 2) ∈ Set.Ioc 0 (p.kappaRho * tr.rho (k + 1))) ∧
          (if ‖vecMin (tr.x (k + 1)) (-tr.z (k + 1))‖ ≤
              max p.tol (p.thetaMu * ‖vecMin (tr.x k) (-tr.z k)‖) then
            tr.mu (k + 2) = tr.mu (k + 1)
          else tr.mu (k + 2) ∈ Set.Ioc 0 (p.kappaMu * tr.mu (k + 1)))) ∧
        (∀ k < K, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k)) ∧
        IsEpsKKTTriple f c p.tol (tr.x K) (tr.y K) (tr.z K) := Iff.rfl

/-- At finite termination index `K`, `tr.x K` is `p.tol`-KKT stationary. -/
theorem IsRIPMFiniteTermination.isEpsKKTStationary {K : ℕ} {tr : RIPMTrace n m}
    (h : IsRIPMFiniteTermination f c b p K tr) : IsEpsKKTStationary f c p.tol (tr.x K) :=
  ⟨tr.y K, tr.z K, h.2.2.2.2.2.2.2.2⟩

/-- Any full step sequence hitting `IsEpsKKTTriple` first at `K` satisfies
`IsRIPMFiniteTermination` at `K`. -/
theorem IsRIPMStepSeq.isRIPMFiniteTermination {K : ℕ} {tr : RIPMTrace n m}
    (hstep : IsRIPMStepSeq f c b p tr)
    (hbefore : ∀ k < K, ¬ IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k))
    (hatK : IsEpsKKTTriple f c p.tol (tr.x K) (tr.y K) (tr.z K)) :
    IsRIPMFiniteTermination f c b p K tr :=
  ⟨hstep.1, hstep.2.1, fun k _ ↦ hstep.2.2.1 k, fun k _ ↦ hstep.2.2.2.1 k,
    fun k _ ↦ hstep.2.2.2.2.1 k, fun _ ↦ ⟨hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.1⟩,
    fun k _ ↦ ⟨hstep.2.2.2.2.2.2.1 k, hstep.2.2.2.2.2.2.2.2 k⟩, hbefore, hatK⟩

@[simp, grind =] theorem isSubproblemWellPosed_iff : IsSubproblemWellPosed f c b p ↔
    ∀ (ρ μ : ℝ) (yHat : EuclideanSpace ℝ (Fin m)),
      0 < ρ → ρ ≤ p.rho0 → 0 < μ → μ ≤ p.mu0 → yHat ∈ p.safeguardSet →
      ∃ w₀ ∈ {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
          w.ofLp.1 ∈ effectiveDom (coordBarrier b) ∧ proximalBarrierEqCon c ρ yHat w = 0},
        IsMinOn (proximalBarrierObj f b ρ μ)
          {w | w.ofLp.1 ∈ effectiveDom (coordBarrier b) ∧
            proximalBarrierEqCon c ρ yHat w = 0} w₀ := Iff.rfl

private noncomputable def prodFstL (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

private noncomputable def prodSndL (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

private lemma adjoint_fderiv_eq_sum_smul_gradient_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ}
    {g : E → EuclideanSpace ℝ (Fin k)} {x : E} (hg : DifferentiableAt ℝ g x)
    (y : EuclideanSpace ℝ (Fin k)) :
    (fderiv ℝ g x).adjoint y = ∑ i : Fin k, y.ofLp i • ∇ (fun z ↦ (g z).ofLp i) x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgrad : ⟪∇ (fun z ↦ (g z).ofLp i) x, v⟫_ℝ = fderiv ℝ (fun z ↦ (g z).ofLp i) x v :=
    InnerProductSpace.toDual_symm_apply
  have hcomp : fderiv ℝ (fun z ↦ (g z).ofLp i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ g x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  rw [real_inner_smul_left, hgrad, hcomp, ContinuousLinearMap.comp_apply,
    RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- Under `(A1)` and `(A2)` (`IsSubproblemWellPosed`), every admissible regularized barrier
subproblem admits an exact `0`-KKT (hence `ε`-KKT for any `ε ≥ 0`) stationary point `(x, λ, y)`. -/
theorem IsSubproblemWellPosed.exists_isSubproblemEpsKKT
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hb : ∀ i, IsScalarBarrier (b i))
    (hwp : IsSubproblemWellPosed f c b p)
    {ρ μ ε : ℝ} {yHat : EuclideanSpace ℝ (Fin m)}
    (hρ0 : 0 < ρ) (hρ : ρ ≤ p.rho0) (hμ0 : 0 < μ) (hμ : μ ≤ p.mu0)
    (hyHat : yHat ∈ p.safeguardSet) (hε : 0 ≤ ε) :
    ∃ (x : EuclideanSpace ℝ (Fin n)) (lam y : EuclideanSpace ℝ (Fin m)),
      IsSubproblemEpsKKT f c b ρ μ yHat ε x lam y := by
  obtain ⟨w₀, ⟨hw₀_dom, hw₀_eq⟩, hw₀_min⟩ := hwp ρ μ yHat hρ0 hρ hμ0 hμ hyHat
  have hx₀_pos : ∀ i, 0 < w₀.ofLp.1.ofLp i := by rwa [effectiveDom_coordBarrier hb] at hw₀_dom
  let E := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  let P : Optimization.NonlinearProgram E (Fin m) Empty :=
    ⟨proximalBarrierObj f b ρ μ, fun i w ↦ (proximalBarrierEqCon c ρ yHat w).ofLp i, Empty.elim⟩
  have hP_feas : P.IsFeasible w₀ :=
    ⟨fun i ↦ congr_arg (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp i) hw₀_eq, isEmptyElim⟩
  have hU_open : IsOpen {w : E | ∀ i : Fin n, 0 < w.ofLp.1.ofLp i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i : Fin n ↦
      isOpen_Ioi.preimage ((EuclideanSpace.proj (𝕜 :=
        ℝ) i).continuous.comp (prodFstL n m).continuous)
  have hP_min : IsLocalMinOn P.obj P.feasibleSet w₀ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [hU_open.mem_nhds hx₀_pos] with w hwU hwFeas
    exact hw₀_min ⟨(effectiveDom_coordBarrier hb).superset hwU, by ext i; exact hwFeas.1 i⟩
  have hP_licq : P.HasLICQ w₀ := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff]
    let e := Equiv.sumEmpty (Fin m) {j : Empty // P.ineqCon j w₀ = 0}
    have hcomp : Sum.elim (fun i : Fin m ↦ fderiv ℝ (P.eqCon i) w₀)
        (fun j : {j : Empty // P.ineqCon j w₀ = 0} ↦ fderiv ℝ (P.ineqCon j.1) w₀) =
        (fun i : Fin m ↦ fderiv ℝ (fun z ↦ (proximalBarrierEqCon c ρ yHat z).ofLp i) w₀) ∘ e := by
      funext k; rcases k with i | ⟨j, _⟩
      · rfl
      · exact j.elim
    rw [hcomp]
    exact (proximalBarrierEqCon_hasLICQ hρ0.ne'
      (hc.differentiable one_ne_zero w₀.ofLp.1)).comp e e.injective
  have hobj_diff : DifferentiableAt ℝ P.obj w₀ := by
    have h1 := (hf.differentiable one_ne_zero w₀.ofLp.1).comp w₀ (prodFstL n m).differentiableAt
    have h2 : DifferentiableAt ℝ (fun w : E ↦ (ρ / 2) * ‖w.ofLp.2‖ ^ 2) w₀ := by
      convert ((hasGradientAt_half_norm_sq_comp
        (differentiableAt_id : DifferentiableAt ℝ id w₀.ofLp.2)).differentiableAt.comp
        w₀ (prodSndL n m).differentiableAt).const_mul ρ using 1
      ext w; simp [prodSndL]; ring
    have h3 := (((contDiffAt_realPart_coordBarrier hb hx₀_pos).differentiableAt one_ne_zero).comp
      w₀ (prodFstL n m).differentiableAt).const_mul μ
    exact (h1.add h2).add h3
  have hEq_cd : ContDiffAt ℝ 1 (proximalBarrierEqCon c ρ yHat) w₀ :=
    ((hc.contDiffAt (x := w₀.ofLp.1)).comp w₀ (prodFstL n m).contDiff.contDiffAt).add
      ((contDiffAt_const.sub (prodSndL n m).contDiff.contDiffAt).const_smul ρ)
  obtain ⟨μLam, lamEmpty, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hP_feas hP_min hobj_diff
    (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp w₀ hEq_cd)
    isEmptyElim hP_licq
  have hstat : ∇ P.obj w₀ - ∑ i : Fin m, μLam i • ∇ (P.eqCon i) w₀ = 0 := by
    simpa using ((P.isKKTPoint_iff_gradient w₀ μLam lamEmpty).1 hkkt).2.2.2
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ -μLam i)
  have hadj := adjoint_fderiv_eq_sum_smul_gradient_on (hEq_cd.differentiableAt one_ne_zero) y
  have hgrad_zero : ∇ (proximalBarrierObj f b ρ μ) (WithLp.toLp 2 (w₀.ofLp.1, w₀.ofLp.2)) +
      (fderiv ℝ (proximalBarrierEqCon c ρ yHat)
        (WithLp.toLp 2 (w₀.ofLp.1, w₀.ofLp.2))).adjoint y = 0 := by
    change ∇ P.obj w₀ + (fderiv ℝ (proximalBarrierEqCon c ρ yHat) w₀).adjoint y = 0
    rw [hadj]; simp only [y, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]; exact hstat
  refine ⟨w₀.ofLp.1, w₀.ofLp.2, y, hw₀_dom, by rw [hgrad_zero, norm_zero]; exact hε, ?_⟩
  change ‖proximalBarrierEqCon c ρ yHat w₀‖ ≤ ε; rw [hw₀_eq, norm_zero]; exact hε

private structure RIPMStepState {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (b : Fin n → ℝ → WithTop ℝ)
    (p : RIPMParams m) (yHat0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) where
  (rho mu : ℝ) (x z : EuclideanSpace ℝ (Fin n)) (lam y : EuclideanSpace ℝ (Fin m))
  (rho_pos : 0 < rho) (rho_le : rho ≤ p.rho0)
  (mu_pos : 0 < mu) (mu_le : mu ≤ p.mu0)
  kkt : IsSubproblemEpsKKT f c b rho mu yHat0 (p.innerTol k) x lam y
  z_eq : z = mu • barrierGrad b x

/-- Well-definedness of Algorithm 3.1: under `(A1)`, `(A2)` (`IsSubproblemWellPosed`),
scalar barriers `b`, and admissible parameters `p`, there exists an iterate trajectory `tr`
satisfying `IsRIPMStepSeq f c b p tr` (hence either `IsRIPMGenerated` or
`∃ K, IsRIPMFiniteTermination`). -/
theorem IsSubproblemWellPosed.exists_ripmTrace
    (hf : ContDiff ℝ 1 f) (hc : ContDiff ℝ 1 c) (hb : ∀ i, IsScalarBarrier (b i))
    (hp : p.IsAdmissible) (hwp : IsSubproblemWellPosed f c b p) :
    ∃ tr : RIPMTrace n m, IsRIPMStepSeq f c b p tr := by
  obtain ⟨yHat0, hyHat0⟩ := hp.safeguardSet_nonempty
  let mkStep : ∀ (k : ℕ) {ρ μ : ℝ}, 0 < ρ → ρ ≤ p.rho0 → 0 < μ → μ ≤ p.mu0 →
      RIPMStepState f c b p yHat0 k := fun k {ρ μ} hρ0 hρ hμ0 hμ ↦
    let hex := hwp.exists_isSubproblemEpsKKT hf hc hb hρ0 hρ hμ0 hμ hyHat0
      (RIPMParams.innerTol_pos hp k).le
    ⟨ρ, μ, Classical.choose hex, μ • barrierGrad b (Classical.choose hex),
      Classical.choose (Classical.choose_spec hex),
      Classical.choose (Classical.choose_spec (Classical.choose_spec hex)), hρ0, hρ, hμ0, hμ,
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)), rfl⟩
  let advancePair : ∀ {k : ℕ},
      RIPMStepState f c b p yHat0 k × RIPMStepState f c b p yHat0 (k + 1) →
      RIPMStepState f c b p yHat0 (k + 1) × RIPMStepState f c b p yHat0 (k + 2) := fun {k} st ↦
    let rho2 : ℝ := if ‖c st.2.x‖ ≤ max p.tol (p.thetaRho * ‖c st.1.x‖) then
      st.2.rho else p.kappaRho * st.2.rho
    let mu2 : ℝ := if ‖vecMin st.2.x (-st.2.z)‖ ≤
        max p.tol (p.thetaMu * ‖vecMin st.1.x (-st.1.z)‖) then
      st.2.mu else p.kappaMu * st.2.mu
    have hrho2 : 0 < rho2 ∧ rho2 ≤ p.rho0 := by
      dsimp only [rho2]; split_ifs <;> [exact ⟨st.2.rho_pos, st.2.rho_le⟩;
        exact ⟨mul_pos hp.kappaRho_pos st.2.rho_pos,
          (mul_le_of_le_one_left st.2.rho_pos.le hp.kappaRho_lt_one.le).trans st.2.rho_le⟩]
    have hmu2 : 0 < mu2 ∧ mu2 ≤ p.mu0 := by
      dsimp only [mu2]; split_ifs <;> [exact ⟨st.2.mu_pos, st.2.mu_le⟩;
        exact ⟨mul_pos hp.kappaMu_pos st.2.mu_pos,
          (mul_le_of_le_one_left st.2.mu_pos.le hp.kappaMu_lt_one.le).trans st.2.mu_le⟩]
    ⟨st.2, mkStep (k + 2) hrho2.1 hrho2.2 hmu2.1 hmu2.2⟩
  let pair : ∀ k : ℕ, RIPMStepState f c b p yHat0 k × RIPMStepState f c b p yHat0 (k + 1) :=
    Nat.rec (motive := fun k ↦ RIPMStepState f c b p yHat0 k × RIPMStepState f c b p yHat0 (k + 1))
      ⟨mkStep 0 hp.rho0_pos le_rfl hp.mu0_pos le_rfl,
       mkStep 1 hp.rho0_pos le_rfl hp.mu0_pos le_rfl⟩
      fun _ st ↦ advancePair st
  let tr : RIPMTrace n m :=
    { x := fun k ↦ (pair k).1.x, y := fun k ↦ (pair k).1.y, z := fun k ↦ (pair k).1.z,
      yHat := fun _ ↦ yHat0, lam := fun k ↦ (pair k).1.lam, rho := fun k ↦ (pair k).1.rho,
      mu := fun k ↦ (pair k).1.mu }
  refine ⟨tr, rfl, rfl, fun _ ↦ hyHat0, fun k ↦ (pair k).1.kkt,
    fun k ↦ (pair k).1.z_eq, rfl, fun k ↦ ?_, rfl, fun k ↦ ?_⟩
  · dsimp only [tr, pair, advancePair, mkStep]
    split_ifs <;> [rfl; exact ⟨mul_pos hp.kappaRho_pos (pair k).2.rho_pos, le_rfl⟩]
  · dsimp only [tr, pair, advancePair, mkStep]
    split_ifs <;> [rfl; exact ⟨mul_pos hp.kappaMu_pos (pair k).2.mu_pos, le_rfl⟩]

/-- If an `IsRIPMStepSeq` trajectory hits `IsEpsKKTTriple` at some iterate, then it
satisfies `IsRIPMFiniteTermination` at the first such index `K`. -/
theorem IsRIPMStepSeq.exists_isRIPMFiniteTermination_of_exists_epsKKTTriple
    {tr : RIPMTrace n m} (hstep : IsRIPMStepSeq f c b p tr)
    (hex : ∃ k, IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k)) :
    ∃ K, IsRIPMFiniteTermination f c b p K tr := by
  classical
  exact ⟨Nat.find hex,
    hstep.isRIPMFiniteTermination (fun k hk ↦ Nat.find_min hex hk) (Nat.find_spec hex)⟩

/-- Every `IsRIPMStepSeq` trajectory either executes forever (`IsRIPMGenerated`) or terminates
finitely at some iteration `K` (`IsRIPMFiniteTermination`). -/
theorem IsRIPMStepSeq.isRIPMGenerated_or_exists_finiteTermination
    {tr : RIPMTrace n m} (hstep : IsRIPMStepSeq f c b p tr) :
    IsRIPMGenerated f c b p tr ∨ ∃ K, IsRIPMFiniteTermination f c b p K tr := by
  by_cases h : ∃ k, IsEpsKKTTriple f c p.tol (tr.x k) (tr.y k) (tr.z k)
  · exact Or.inr (hstep.exists_isRIPMFiniteTermination_of_exists_epsKKTTriple h)
  · exact Or.inl ⟨hstep, not_exists.mp h⟩

/-- At finite termination with `p.tol = 0`, exact complementarity `vecMin (tr.x K) (-tr.z K) = 0`
holds. -/
theorem IsRIPMFiniteTermination.vecMin_eq_zero_of_tol_zero
    {K : ℕ} {tr : RIPMTrace n m} (hfin : IsRIPMFiniteTermination f c b p K tr)
    (htol : p.tol = 0) : vecMin (tr.x K) (-tr.z K) = 0 := by
  have hkkt : IsEpsKKTTriple f c 0 (tr.x K) (tr.y K) (tr.z K) := htol ▸ hfin.2.2.2.2.2.2.2.2
  ext i
  rw [vecMin_apply, WithLp.ofLp_zero, Pi.zero_apply]
  exact le_antisymm (hkkt.2.2.2.2 i)
    (le_min (by simpa using hkkt.2.2.1 i) (neg_nonneg.2 (hkkt.2.2.2.1 i)))
end TrajectoryLemmas

end Papers.arxiv_2210_15825
