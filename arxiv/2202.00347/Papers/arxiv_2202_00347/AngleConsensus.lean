module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhang, "Finite-time enclosing control
   for multiple moving targets: a continuous estimator approach", arXiv:2202.00347,
   https://arxiv.org/abs/2202.00347. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HomogeneousStability
public import PaperLib.Analysis.PlanarHamiltonian.Basic
public import Papers.arxiv_2202_00347.Preliminaries
public import Papers.arxiv_2202_00347.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Included-Angle Consensus Dynamics and Weighted Lyapunov Stability

Formalizes the included-angle error dynamics in Section V.A of Liang Zhang, *"Finite-time
enclosing control for multiple moving targets: a continuous estimator approach"*
(`arXiv:2202.00347`, `contineous_main.tex`, lines 498, 530–569), together with the Case-1
correction to Lemma 3:

1. **Directed cycle Laplacian and invariant hyperplane**: `cycleLaplacianVec`,
   `angleConsensusField`, `weightedZeroHyperplane`, and the restricted field
   `angleConsensusSubField`.
2. **Case-1 counterexamples for literal Lemma 3**: `paperAngleLyapunov` (unweighted $V_2$),
   `paperAngleLyapunov_deriv_pos_counterexample` showing $\dot{V}_2 > 0$ along the invariant
   hyperplane for heterogeneous weights, and `angleConsensus_nonzero_equilibrium_counterexample`
   showing nonzero constant equilibria outside the hyperplane.
3. **Repaired weighted Lyapunov stability, invariance, and finite-time convergence**:
   `weightedAngleLyapunov`, `weightedAngleLyapunov_hasDerivAt`,
   `angleConsensus_invariant_weighted_sum`, `angleConsensus_strict_bound_preserved`,
   `angleConsensus_globalAsymptoticStable` (repaired Lemma 3), `angleConsensus_homogeneous`
   (Lemma 4), and `angleConsensus_finiteTimeStable`.

## Main declarations

* `Papers.arxiv_2202_00347.cycleLaplacianVec`,
  `Papers.arxiv_2202_00347.angleConsensusField`,
  `Papers.arxiv_2202_00347.weightedZeroHyperplane`,
  `Papers.arxiv_2202_00347.angleConsensusSubField`.
* `Papers.arxiv_2202_00347.paperAngleLyapunov`,
  `Papers.arxiv_2202_00347.paperAngleLyapunov_deriv_pos_counterexample`,
  `Papers.arxiv_2202_00347.angleConsensus_nonzero_equilibrium_counterexample`.
* `Papers.arxiv_2202_00347.weightedAngleLyapunov`,
  `Papers.arxiv_2202_00347.weightedAngleLyapunov_hasDerivAt`,
  `Papers.arxiv_2202_00347.weightedAngleLyapunov_dissipation_ineq`,
  `Papers.arxiv_2202_00347.angleConsensus_invariant_weighted_sum`,
  `Papers.arxiv_2202_00347.angleConsensus_strict_bound_preserved`,
  `Papers.arxiv_2202_00347.angleConsensus_strict_upper_bound_preserved`,
  `Papers.arxiv_2202_00347.angleConsensus_lyapunov_finiteTime_decay`,
  `Papers.arxiv_2202_00347.angleConsensus_globalAsymptoticStable`,
  `Papers.arxiv_2202_00347.angleConsensus_homogeneous`,
  `Papers.arxiv_2202_00347.angleConsensus_finiteTimeStable`,
  `Papers.arxiv_2202_00347.angleConsensus_sub_trajectory_of_trajectory`.

## Formalization Notes

* Lemma 3 (, `contineous_main.tex:531–545`) states global asymptotic
  stability of $\dot{\delta} = -k_\delta D^{-1}\Lambda^{-1} L_\theta \delta^{1/\alpha_3}$ on all
  of $\mathbb{R}^n$ and attempts to prove it using the unweighted Lyapunov candidate
  $V_2 = \frac{\alpha_3+1}{\alpha_3} \sum_{i=1}^n \delta_i^{1 + 1/\alpha_3}$ and symmetric
  Laplacian identities. Both fail as written: nonzero constant vectors $e\mathbf{1}$ are equilibria
  in $\mathbb{R}^n$, and with heterogeneous $a_i \rho_i$ the unweighted $V_2$ can satisfy
  $\dot{V}_2 > 0$ even inside the invariant hyperplane $\sum_{i=1}^n a_i \rho_i \delta_i = 0$.
  Restricting to `weightedZeroHyperplane (fun i ↦ a i * ρ i)` and weighting each term by
  $a_i \rho_i / k_\delta$ in `weightedAngleLyapunov` repairs Lemma 3 under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_00347

open Filter Set Topology

/-! ### 1. Directed Cycle Laplacian, Angular Consensus Field, and Invariant Hyperplane -/

/-- Directed cycle Laplacian operator `(L_θ x)_i = x_i - x_{i_+}` from
`contineous_main.tex:498`. -/
def cycleLaplacianVec {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - x (cyclicNext i)

theorem cycleLaplacianVec_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    cycleLaplacianVec x = fun i ↦ x i - x (cyclicNext i) := by
  rfl

@[simp]
theorem cycleLaplacianVec_apply {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    cycleLaplacianVec x i = x i - x (cyclicNext i) := by
  rfl

theorem cycleLaplacianVec_zero {n : ℕ} [NeZero n] :
    cycleLaplacianVec (0 : Fin n → ℝ) = 0 := by
  ext i
  simp

theorem cycleLaplacianVec_const {n : ℕ} [NeZero n] (c : ℝ) :
    cycleLaplacianVec (fun _ : Fin n ↦ c) = 0 := by
  ext i
  simp

/-- The directed cycle Laplacian components sum identically to `0`. -/
theorem sum_cycleLaplacianVec {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ∑ i : Fin n, cycleLaplacianVec x i = 0 := by
  have hperm : ∑ i : Fin n, x (cyclicNext i) = ∑ i : Fin n, x i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) x
  simp only [cycleLaplacianVec_apply, Finset.sum_sub_distrib, hperm, sub_self]

/-- Cycle-Laplacian quadratic symmetrization identity:
`∑ i, y i * (y i - y (cyclicNext i)) = (1 / 2) * ∑ i, (y i - y (cyclicNext i)) ^ 2`. -/
theorem sum_mul_cycleLaplacianVec_self {n : ℕ} [NeZero n] (y : Fin n → ℝ) :
    ∑ i : Fin n, y i * cycleLaplacianVec y i =
      (1 / 2 : ℝ) * ∑ i : Fin n, (cycleLaplacianVec y i) ^ 2 := by
  have hperm : ∑ i : Fin n, y (cyclicNext i) ^ 2 = ∑ i : Fin n, y i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun i ↦ y i ^ 2
  have hsq : ∑ i : Fin n, (cycleLaplacianVec y i) ^ 2 =
      2 * ∑ i : Fin n, y i ^ 2 - 2 * ∑ i : Fin n, y i * y (cyclicNext i) := by
    calc ∑ i : Fin n, (cycleLaplacianVec y i) ^ 2
        = ∑ i : Fin n, (y i ^ 2 - 2 * (y i * y (cyclicNext i)) + y (cyclicNext i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cycleLaplacianVec_apply]
          ring
      _ = ∑ i : Fin n, y i ^ 2 - 2 * ∑ i : Fin n, y i * y (cyclicNext i) +
            ∑ i : Fin n, y (cyclicNext i) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 2 * ∑ i : Fin n, y i ^ 2 - 2 * ∑ i : Fin n, y i * y (cyclicNext i) := by
          rw [hperm]; ring
  have hmul : ∑ i : Fin n, y i * cycleLaplacianVec y i =
      ∑ i : Fin n, y i ^ 2 - ∑ i : Fin n, y i * y (cyclicNext i) := by
    calc ∑ i : Fin n, y i * cycleLaplacianVec y i
        = ∑ i : Fin n, (y i ^ 2 - y i * y (cyclicNext i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cycleLaplacianVec_apply]
          ring
      _ = ∑ i : Fin n, y i ^ 2 - ∑ i : Fin n, y i * y (cyclicNext i) := by
          rw [Finset.sum_sub_distrib]
  linarith

/-- The kernel of `cycleLaplacianVec` on `Fin n → ℝ` (`n ≥ 1`) consists precisely of constant
vectors. -/
theorem cycleLaplacianVec_eq_zero_iff {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    cycleLaplacianVec x = 0 ↔ ∀ i j : Fin n, x i = x j := by
  constructor
  · intro h
    have hstep : ∀ k : ℕ, x (Fin.ofNat n k) = x 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk : cycleLaplacianVec x (Fin.ofNat n k) = 0 := congrFun h _
        rw [cycleLaplacianVec_apply, cyclicNext_apply, sub_eq_zero] at hk
        have hsucc : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
          ext
          simp only [Fin.val_ofNat, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
        rw [hsucc]
        exact hk.symm.trans ih
    have hzero : ∀ i : Fin n, x i = x 0 := fun i ↦ by
      have hi : Fin.ofNat n i.val = i := by
        ext
        simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
      simpa [hi] using hstep i.val
    intro i j
    exact (hzero i).trans (hzero j).symm
  · intro h
    ext i
    simp [h i (cyclicNext i)]

/-- Decoupled included-angle consensus vector field
`-(k_δ / (a_i * ρ_i)) * (signedPow (1 / α₃) (δ_i) - signedPow (1 / α₃) (δ_{i_+}))`
from `contineous_main.tex:533, 557`. -/
noncomputable def angleConsensusField {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ)
    (δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(k_δ / (a i * ρ i)) *
    (ODE.signedPow (1 / α₃) (δ i) - ODE.signedPow (1 / α₃) (δ (cyclicNext i)))

theorem angleConsensusField_def {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ) :
    angleConsensusField k_δ α₃ a ρ = fun δ i ↦
      -(k_δ / (a i * ρ i)) *
        (ODE.signedPow (1 / α₃) (δ i) - ODE.signedPow (1 / α₃) (δ (cyclicNext i))) := by
  rfl

@[simp]
theorem angleConsensusField_apply {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ δ : Fin n → ℝ)
    (i : Fin n) :
    angleConsensusField k_δ α₃ a ρ δ i =
      -(k_δ / (a i * ρ i)) *
        (ODE.signedPow (1 / α₃) (δ i) - ODE.signedPow (1 / α₃) (δ (cyclicNext i))) := by
  rfl

theorem angleConsensusField_zero {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ) :
    angleConsensusField k_δ α₃ a ρ 0 = 0 := by
  ext i
  simp

theorem angleConsensusField_neg {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ δ : Fin n → ℝ) :
    angleConsensusField k_δ α₃ a ρ (-δ) = -angleConsensusField k_δ α₃ a ρ δ := by
  ext i
  simp only [angleConsensusField_apply, Pi.neg_apply, ODE.signedPow_neg]
  ring

theorem angleConsensusField_const {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ) (e : ℝ) :
    angleConsensusField k_δ α₃ a ρ (fun _ ↦ e) = 0 := by
  ext i
  simp

theorem continuous_angleConsensusField {n : ℕ} [NeZero n] (k_δ : ℝ) {α₃ : ℝ} (hα₃ : 0 < α₃)
    (a ρ : Fin n → ℝ) :
    Continuous (angleConsensusField k_δ α₃ a ρ) := by
  have hsp : Continuous (ODE.signedPow (1 / α₃)) :=
    ODE.continuous_signedPow_of_pos (one_div_pos.mpr hα₃)
  refine continuous_pi fun i ↦ ?_
  exact continuous_const.mul
    ((hsp.comp (continuous_apply i)).sub (hsp.comp (continuous_apply (cyclicNext i))))

/-- Weighted zero-sum invariant hyperplane `{δ : Fin n → ℝ | ∑ i, w i * δ i = 0}`. -/
def weightedZeroHyperplane {n : ℕ} (w : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {δ : Fin n → ℝ | ∑ i : Fin n, w i * δ i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    linarith
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    calc ∑ i : Fin n, w i * (c * x i)
        = c * ∑ i : Fin n, w i * x i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hx, mul_zero]

theorem weightedZeroHyperplane_def {n : ℕ} (w : Fin n → ℝ) :
    (weightedZeroHyperplane w : Set (Fin n → ℝ)) =
      {δ : Fin n → ℝ | ∑ i : Fin n, w i * δ i = 0} := by
  rfl

@[simp, grind =]
theorem mem_weightedZeroHyperplane {n : ℕ} {w δ : Fin n → ℝ} :
    δ ∈ weightedZeroHyperplane w ↔ ∑ i : Fin n, w i * δ i = 0 := by
  rfl

/-- Non-vacuity of `weightedZeroHyperplane w` whenever `2 ≤ n` and `w` is nowhere zero. -/
theorem weightedZeroHyperplane_nontrivial {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i : Fin n, w i ≠ 0) :
    Nontrivial (weightedZeroHyperplane w) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let v : Fin n → ℝ := fun i ↦ if i = i₀ then w i₁ else if i = i₁ then -w i₀ else 0
  have hv_mem : v ∈ weightedZeroHyperplane w := by
    rw [mem_weightedZeroHyperplane]
    have hterm : ∀ i : Fin n, w i * v i =
        (if i = i₀ then w i₀ * w i₁ else 0) + (if i = i₁ then -(w i₁ * w i₀) else 0) := by
      intro i
      by_cases h0 : i = i₀
      · subst h0; simp [v, hne]
      · by_cases h1 : i = i₁
        · subst h1; simp [v, hne.symm]
        · simp [v, h0, h1]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨⟨⟨v, hv_mem⟩, 0, fun h ↦ ?_⟩⟩
  have h0 : v i₀ = 0 := congrFun (congrArg Subtype.val h) i₀
  simp only [v, ite_true] at h0
  exact hw i₁ h0

/-- The angular consensus vector field always maps into `weightedZeroHyperplane (fun i ↦ a i * ρ i)`
whenever `∀ i, a i * ρ i ≠ 0`. -/
theorem angleConsensusField_mem_weightedZeroHyperplane {n : ℕ} [NeZero n] (k_δ α₃ : ℝ)
    (a ρ : Fin n → ℝ) (hw : ∀ i : Fin n, a i * ρ i ≠ 0) (δ : Fin n → ℝ) :
    angleConsensusField k_δ α₃ a ρ δ ∈ weightedZeroHyperplane (fun i ↦ a i * ρ i) := by
  rw [mem_weightedZeroHyperplane]
  have hterm : ∀ i : Fin n,
      (a i * ρ i) * angleConsensusField k_δ α₃ a ρ δ i =
        -k_δ * cycleLaplacianVec (fun j ↦ ODE.signedPow (1 / α₃) (δ j)) i := fun i ↦ by
    rw [angleConsensusField_apply, cycleLaplacianVec_apply, ← mul_assoc, mul_neg,
      mul_div_cancel₀ _ (hw i)]
  simp_rw [hterm, ← Finset.mul_sum, sum_cycleLaplacianVec, mul_zero]

/-- Restriction of `angleConsensusField` to the invariant hyperplane
`weightedZeroHyperplane (fun i ↦ a i * ρ i)`. -/
noncomputable def angleConsensusSubField {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0)
    (δ : weightedZeroHyperplane (fun i ↦ a i * ρ i)) :
    weightedZeroHyperplane (fun i ↦ a i * ρ i) :=
  ⟨angleConsensusField k_δ α₃ a ρ (δ : Fin n → ℝ),
    angleConsensusField_mem_weightedZeroHyperplane k_δ α₃ a ρ hw (δ : Fin n → ℝ)⟩

theorem angleConsensusSubField_def {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0) :
    angleConsensusSubField k_δ α₃ a ρ hw = fun δ ↦
      ⟨angleConsensusField k_δ α₃ a ρ (δ : Fin n → ℝ),
        angleConsensusField_mem_weightedZeroHyperplane k_δ α₃ a ρ hw (δ : Fin n → ℝ)⟩ := by
  rfl

@[simp]
theorem coe_angleConsensusSubField {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0)
    (δ : weightedZeroHyperplane (fun i ↦ a i * ρ i)) :
    ((angleConsensusSubField k_δ α₃ a ρ hw δ :
        weightedZeroHyperplane (fun i ↦ a i * ρ i)) : Fin n → ℝ) =
      angleConsensusField k_δ α₃ a ρ (δ : Fin n → ℝ) := by
  rfl

@[simp]
theorem angleConsensusSubField_apply {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0)
    (δ : weightedZeroHyperplane (fun i ↦ a i * ρ i)) (i : Fin n) :
    ((angleConsensusSubField k_δ α₃ a ρ hw δ :
        weightedZeroHyperplane (fun i ↦ a i * ρ i)) : Fin n → ℝ) i =
      angleConsensusField k_δ α₃ a ρ (δ : Fin n → ℝ) i := by
  rfl

theorem angleConsensusSubField_zero {n : ℕ} [NeZero n] (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0) :
    angleConsensusSubField k_δ α₃ a ρ hw 0 = 0 := by
  ext i
  simp

theorem continuous_angleConsensusSubField {n : ℕ} [NeZero n] (k_δ : ℝ) {α₃ : ℝ} (hα₃ : 0 < α₃)
    (a ρ : Fin n → ℝ) (hw : ∀ i : Fin n, a i * ρ i ≠ 0) :
    Continuous (angleConsensusSubField k_δ α₃ a ρ hw) := by
  rw [angleConsensusSubField_def]
  exact ((continuous_angleConsensusField k_δ hα₃ a ρ).comp continuous_subtype_val).subtype_mk _

/-! ### 2. Case-1 Counterexamples for Literal Lemma 3 (`contineous_main.tex:531–545`) -/

/-- Unweighted Lyapunov candidate
$V_2(\delta) = \frac{\alpha_3 + 1}{\alpha_3} \sum_{i=1}^n |\delta_i|^{1 + 1/\alpha_3}$
used in the attempted proof of Lemma 3 (`contineous_main.tex:537`). -/
noncomputable def paperAngleLyapunov {n : ℕ} (α₃ : ℝ) (δ : Fin n → ℝ) : ℝ :=
  ((α₃ + 1) / α₃) * ∑ i : Fin n, |δ i| ^ (1 + 1 / α₃)

theorem paperAngleLyapunov_def {n : ℕ} (α₃ : ℝ) :
    paperAngleLyapunov α₃ = fun δ : Fin n → ℝ ↦
      ((α₃ + 1) / α₃) * ∑ i : Fin n, |δ i| ^ (1 + 1 / α₃) := by
  rfl

@[simp]
theorem paperAngleLyapunov_apply {n : ℕ} (α₃ : ℝ) (δ : Fin n → ℝ) :
    paperAngleLyapunov α₃ δ = ((α₃ + 1) / α₃) * ∑ i : Fin n, |δ i| ^ (1 + 1 / α₃) := by
  rfl

/-- Time derivative of `paperAngleLyapunov α₃ (γ s)` along a differentiable curve `γ` with
velocity `v` at time `t`. -/
theorem paperAngleLyapunov_hasDerivAt {n : ℕ} {α₃ : ℝ} (hα₃ : 0 < α₃)
    {γ : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hγ : ∀ i : Fin n, HasDerivAt (fun s ↦ γ s i) (v i) t) :
    HasDerivAt (fun s ↦ paperAngleLyapunov α₃ (γ s))
      (((α₃ + 1) / α₃) * (1 / α₃ + 1) *
        ∑ i : Fin n, ODE.signedPow (1 / α₃) (γ t i) * v i) t := by
  have h1α : 0 < 1 / α₃ := one_div_pos.mpr hα₃
  have hterm : ∀ i : Fin n, HasDerivAt (fun s ↦ |γ s i| ^ (1 + 1 / α₃))
      ((1 / α₃ + 1) * (ODE.signedPow (1 / α₃) (γ t i) * v i)) t := fun i ↦ by
    have hpow : HasDerivAt (fun u : ℝ ↦ |u| ^ (1 + 1 / α₃))
        ((1 / α₃ + 1) * ODE.signedPow (1 / α₃) (γ t i)) (γ t i) := by
      simpa [add_comm] using ODE.hasDerivAt_abs_rpow_add_one h1α (γ t i)
    refine (hpow.scomp t (hγ i)).congr_deriv ?_
    ring
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, |γ s i| ^ (1 + 1 / α₃))
      (∑ i : Fin n, (1 / α₃ + 1) * (ODE.signedPow (1 / α₃) (γ t i) * v i)) t := by
    simpa using HasDerivAt.fun_sum fun i _ ↦ hterm i
  refine (hsum.const_mul ((α₃ + 1) / α₃)).congr_deriv ?_
  rw [← Finset.mul_sum]
  ring

/-- **Case-1 counterexample to the proof of Lemma 3** (`contineous_main.tex:537–545`):
for $n = 3$, $k_\delta = 1$, $\alpha_3 = 9/3 = 3$ ($p_3 = 9 > q_3 = 3 > 1$ odd), $\rho \equiv 1$,
$a = [8, 999, 1000]^T \cdot (2\pi / 2007)$ ($\sum a_i = 2\pi$, $a_i > 0$), and
$\delta_0 = [1, 8, -8]^T$ satisfying $\sum_{i=1}^3 a_i \rho_i \delta_{0,i} = 0$, the unweighted
Lyapunov candidate `paperAngleLyapunov` has strictly positive directional derivative $\dot{V}_2 > 0$
along `angleConsensusField`, including along the invariant-hyperplane curve
$\gamma(s) = \delta_0 + s \cdot f(\delta_0)$. -/
theorem paperAngleLyapunov_deriv_pos_counterexample :
    ∃ (k_δ : ℝ) (p₃ q₃ : ℕ) (a ρ δ₀ : Fin 3 → ℝ),
      0 < k_δ ∧ Odd p₃ ∧ Odd q₃ ∧ 1 < q₃ ∧ q₃ < p₃ ∧
        (∀ i : Fin 3, 0 < a i) ∧ (∑ i : Fin 3, a i = 2 * Real.pi) ∧
        (∀ i : Fin 3, 0 < ρ i) ∧ (∑ i : Fin 3, a i * ρ i * δ₀ i = 0) ∧
        ∃ dV : ℝ, 0 < dV ∧
          (∀ γ : ℝ → Fin 3 → ℝ, γ 0 = δ₀ →
            (∀ i : Fin 3, HasDerivAt (fun s ↦ γ s i)
              (angleConsensusField k_δ ((p₃ : ℝ) / q₃) a ρ δ₀ i) 0) →
            HasDerivAt (fun s ↦ paperAngleLyapunov ((p₃ : ℝ) / q₃) (γ s)) dV 0) ∧
          (let γ : ℝ → Fin 3 → ℝ :=
            fun s i ↦ δ₀ i + s * angleConsensusField k_δ ((p₃ : ℝ) / q₃) a ρ δ₀ i
          (∀ s : ℝ, γ s ∈ weightedZeroHyperplane (fun i ↦ a i * ρ i)) ∧
            HasDerivAt (fun s ↦ paperAngleLyapunov ((p₃ : ℝ) / q₃) (γ s)) dV 0 ∧
            0 < deriv (fun s ↦ paperAngleLyapunov ((p₃ : ℝ) / q₃) (γ s)) 0) := by
  let a : Fin 3 → ℝ := fun i ↦ (![8, 999, 1000] i : ℝ) * (2 * Real.pi / 2007)
  let ρ : Fin 3 → ℝ := fun _ ↦ 1
  let δ₀ : Fin 3 → ℝ := ![1, 8, -8]
  have hα_eq : ((9 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 3 := by norm_num
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i ↦ by
    fin_cases i <;> dsimp [a] <;> positivity
  have ha_sum : ∑ i : Fin 3, a i = 2 * Real.pi := by
    rw [Fin.sum_univ_three]
    dsimp [a]
    ring
  have hδ_mem : ∑ i : Fin 3, a i * ρ i * δ₀ i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [a, ρ, δ₀]
    ring
  have hpow8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    have h2 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h2, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsp0 : ODE.signedPow (1 / 3 : ℝ) (δ₀ 0) = 1 := by
    simp [δ₀]
  have hsp1 : ODE.signedPow (1 / 3 : ℝ) (δ₀ 1) = 2 := by
    change ODE.signedPow (1 / 3 : ℝ) 8 = 2
    rw [ODE.signedPow_of_pos (by norm_num), hpow8]
  have hsp2 : ODE.signedPow (1 / 3 : ℝ) (δ₀ 2) = -2 := by
    change ODE.signedPow (1 / 3 : ℝ) (-8) = -2
    rw [ODE.signedPow_of_neg (by norm_num)]
    norm_num [hpow8]
  have hcn0 : cyclicNext (0 : Fin 3) = 1 := by decide
  have hcn1 : cyclicNext (1 : Fin 3) = 2 := by decide
  have hcn2 : cyclicNext (2 : Fin 3) = 0 := by decide
  let f₀ : Fin 3 → ℝ := angleConsensusField 1 3 a ρ δ₀
  have hf₀0 : f₀ 0 = 2007 / (16 * Real.pi) := by
    dsimp [f₀, a, ρ]
    rw [angleConsensusField_apply, hcn0, hsp0, hsp1]
    simp only [Matrix.cons_val_zero]
    field_simp [hpi.ne']
    norm_num
  have hf₀1 : f₀ 1 = -4 * 2007 / (2 * 999 * Real.pi) := by
    dsimp [f₀, a, ρ]
    rw [angleConsensusField_apply, hcn1, hsp1, hsp2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hpi.ne']
    norm_num
  have hf₀2 : f₀ 2 = 3 * 2007 / (2 * 1000 * Real.pi) := by
    dsimp [f₀, a, ρ]
    rw [angleConsensusField_apply, hcn2, hsp2, hsp0]
    simp only [Matrix.cons_val_two]
    field_simp [hpi.ne']
    norm_num
  let dV : ℝ :=
    ((3 + 1 : ℝ) / 3) * (1 / 3 + 1 : ℝ) * ∑ i : Fin 3, ODE.signedPow (1 / 3) (δ₀ i) * f₀ i
  have hsum_eq : ∑ i : Fin 3, ODE.signedPow (1 / 3) (δ₀ i) * f₀ i =
      (2007 / (2 * Real.pi)) * (1 / 8 - 8 / 999 - 6 / 1000) := by
    rw [Fin.sum_univ_three, hsp0, hsp1, hsp2, hf₀0, hf₀1, hf₀2]
    field_simp [hpi.ne']
    ring
  have hdV_eq : dV = (16 / 9) * (2007 / (2 * Real.pi)) * (1 / 8 - 8 / 999 - 6 / 1000) := by
    change ((3 + 1 : ℝ) / 3) * (1 / 3 + 1 : ℝ) *
        ∑ i : Fin 3, ODE.signedPow (1 / 3) (δ₀ i) * f₀ i = _
    rw [hsum_eq]
    ring
  have hdV_pos : 0 < dV := by
    rw [hdV_eq]
    have hrat : (0 : ℝ) < 1 / 8 - 8 / 999 - 6 / 1000 := by norm_num
    positivity
  refine ⟨1, 9, 3, a, ρ, δ₀, zero_lt_one, by decide, by decide, by omega, by omega,
    ha_pos, ha_sum, fun _ ↦ zero_lt_one, hδ_mem, dV, hdV_pos, ?_, ?_⟩
  · intro γ hγ0 hγd
    rw [hα_eq]
    rw [hα_eq] at hγd
    have hraw := paperAngleLyapunov_hasDerivAt (α₃ := 3) (by norm_num) hγd
    simpa [dV, f₀, hγ0] using hraw
  · dsimp only
    rw [hα_eq]
    have hw_ne : ∀ i : Fin 3, a i * ρ i ≠ 0 := fun i ↦ by
      have hi := ha_pos i
      dsimp [ρ]
      linarith
    have hf₀_mem : angleConsensusField 1 3 a ρ δ₀ ∈
        weightedZeroHyperplane (fun i ↦ a i * ρ i) :=
      angleConsensusField_mem_weightedZeroHyperplane 1 3 a ρ hw_ne δ₀
    have hδ_mem' : δ₀ ∈ weightedZeroHyperplane (fun i ↦ a i * ρ i) :=
      mem_weightedZeroHyperplane.mpr hδ_mem
    refine ⟨fun s ↦ ?_, ?_, ?_⟩
    · have hlin : (fun i ↦ δ₀ i + s * angleConsensusField 1 3 a ρ δ₀ i) =
          δ₀ + s • angleConsensusField 1 3 a ρ δ₀ := rfl
      rw [hlin]
      exact (weightedZeroHyperplane (fun i ↦ a i * ρ i)).add_mem hδ_mem'
        ((weightedZeroHyperplane (fun i ↦ a i * ρ i)).smul_mem s hf₀_mem)
    · have hline_deriv : ∀ i : Fin 3, HasDerivAt
          (fun s ↦ δ₀ i + s * angleConsensusField 1 3 a ρ δ₀ i)
          (angleConsensusField 1 3 a ρ δ₀ i) 0 := fun i ↦ by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (angleConsensusField 1 3 a ρ δ₀ i)).const_add (δ₀ i)
      have hraw := paperAngleLyapunov_hasDerivAt (α₃ := 3) (by norm_num) hline_deriv
      simpa [dV, f₀] using hraw
    · have hline_deriv : ∀ i : Fin 3, HasDerivAt
          (fun s ↦ δ₀ i + s * angleConsensusField 1 3 a ρ δ₀ i)
          (angleConsensusField 1 3 a ρ δ₀ i) 0 := fun i ↦ by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (angleConsensusField 1 3 a ρ δ₀ i)).const_add (δ₀ i)
      have hraw := paperAngleLyapunov_hasDerivAt (α₃ := 3) (by norm_num) hline_deriv
      have hd : HasDerivAt (fun s ↦ paperAngleLyapunov (3 : ℝ)
          (fun i ↦ δ₀ i + s * angleConsensusField 1 3 a ρ δ₀ i)) dV 0 := by
        simpa [dV, f₀] using hraw
      rw [hd.deriv]
      exact hdV_pos

/-- **Case-1 counterexample to literal Lemma 3 on all of `Fin n → ℝ`** (`contineous_main.tex:532`):
for every `n ≥ 1`, any nonzero constant vector `fun _ ↦ e` is a steady equilibrium of
`angleConsensusField`, so global asymptotic stability fails on all of `Fin n → ℝ` and requires
restriction to `weightedZeroHyperplane (fun i ↦ a i * ρ i)`. -/
theorem angleConsensus_nonzero_equilibrium_counterexample {n : ℕ} [NeZero n]
    (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ) :
    ¬ IsGloballyAsymptoticallyStableField (angleConsensusField k_δ α₃ a ρ) := by
  intro hgas
  let x : ℝ → Fin n → ℝ := fun _ _ ↦ 1
  have hx : IsTrajAt (angleConsensusField k_δ α₃ a ρ) x := by
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have h0 : angleConsensusField k_δ α₃ a ρ (x t) = 0 := angleConsensusField_const k_δ α₃ a ρ 1
    rw [h0]
    exact hasDerivAt_const t (fun _ : Fin n ↦ (1 : ℝ))
  have htend : Tendsto x atTop (𝓝 0) := hgas.2 x hx
  have hxeq : (fun _ : Fin n ↦ (1 : ℝ)) = 0 := tendsto_const_nhds_iff.mp htend
  have h10 : (1 : ℝ) = 0 := congrFun hxeq 0
  exact one_ne_zero h10

/-! ### 3. Repaired Weighted Lyapunov Function, Invariance, and Strict Bounds -/

/-- Weighted Lyapunov function
$V_w(\delta) = \frac{\alpha_3}{\alpha_3 + 1} \sum_{i=1}^n \frac{a_i \rho_i}{k_\delta}
|\delta_i|^{1 + 1/\alpha_3}$ repairing the proof of Lemma 3. -/
noncomputable def weightedAngleLyapunov {n : ℕ} (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ)
    (δ : Fin n → ℝ) : ℝ :=
  (α₃ / (α₃ + 1)) * ∑ i : Fin n, (a i * ρ i / k_δ) * |δ i| ^ (1 + 1 / α₃)

theorem weightedAngleLyapunov_def {n : ℕ} (k_δ α₃ : ℝ) (a ρ : Fin n → ℝ) :
    weightedAngleLyapunov k_δ α₃ a ρ = fun δ ↦
      (α₃ / (α₃ + 1)) * ∑ i : Fin n, (a i * ρ i / k_δ) * |δ i| ^ (1 + 1 / α₃) := by
  rfl

@[simp]
theorem weightedAngleLyapunov_apply {n : ℕ} (k_δ α₃ : ℝ) (a ρ δ : Fin n → ℝ) :
    weightedAngleLyapunov k_δ α₃ a ρ δ =
      (α₃ / (α₃ + 1)) * ∑ i : Fin n, (a i * ρ i / k_δ) * |δ i| ^ (1 + 1 / α₃) := by
  rfl

theorem weightedAngleLyapunov_zero {n : ℕ} (k_δ : ℝ) {α₃ : ℝ} (hα₃ : 0 < α₃)
    (a ρ : Fin n → ℝ) :
    weightedAngleLyapunov k_δ α₃ a ρ 0 = 0 := by
  have hexp : 1 + 1 / α₃ ≠ 0 := by positivity
  simp only [weightedAngleLyapunov_apply, Pi.zero_apply, abs_zero,
    Real.zero_rpow hexp, mul_zero, Finset.sum_const_zero]

theorem weightedAngleLyapunov_nonneg {n : ℕ} {k_δ α₃ : ℝ} (hk : 0 < k_δ) (hα₃ : 0 < α₃)
    {a ρ : Fin n → ℝ} (ha : ∀ i : Fin n, 0 ≤ a i) (hρ : ∀ i : Fin n, 0 ≤ ρ i)
    (δ : Fin n → ℝ) :
    0 ≤ weightedAngleLyapunov k_δ α₃ a ρ δ := by
  rw [weightedAngleLyapunov_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (div_nonneg (mul_nonneg (ha i) (hρ i)) hk.le)
    (Real.rpow_nonneg (abs_nonneg _) _)

theorem weightedAngleLyapunov_eq_zero_iff {n : ℕ} {k_δ α₃ : ℝ} (hk : 0 < k_δ) (hα₃ : 0 < α₃)
    {a ρ : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i)
    (δ : Fin n → ℝ) :
    weightedAngleLyapunov k_δ α₃ a ρ δ = 0 ↔ δ = 0 := by
  constructor
  · intro h
    rw [weightedAngleLyapunov_apply] at h
    have hpref : (0 : ℝ) < α₃ / (α₃ + 1) := by positivity
    have hsum : ∑ i : Fin n, (a i * ρ i / k_δ) * |δ i| ^ (1 + 1 / α₃) = 0 :=
      (mul_eq_zero.mp h).resolve_left hpref.ne'
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (a i * ρ i / k_δ) * |δ i| ^ (1 + 1 / α₃) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (div_nonneg (mul_nonneg (ha i).le (hρ i).le) hk.le)
          (Real.rpow_nonneg (abs_nonneg _) _)).mp hsum
    ext i
    have hi := hterm i (Finset.mem_univ i)
    have hwi : 0 < a i * ρ i / k_δ := div_pos (mul_pos (ha i) (hρ i)) hk
    have hrp : |δ i| ^ (1 + 1 / α₃) = 0 := (mul_eq_zero.mp hi).resolve_left hwi.ne'
    have habs : |δ i| = 0 := by
      by_contra hne
      have hpos : 0 < |δ i| ^ (1 + 1 / α₃) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _
      linarith
    exact abs_eq_zero.mp habs
  · intro h
    subst h
    exact weightedAngleLyapunov_zero k_δ hα₃ a ρ

theorem weightedAngleLyapunov_pos_iff {n : ℕ} {k_δ α₃ : ℝ} (hk : 0 < k_δ) (hα₃ : 0 < α₃)
    {a ρ : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i)
    (δ : Fin n → ℝ) :
    0 < weightedAngleLyapunov k_δ α₃ a ρ δ ↔ δ ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, weightedAngleLyapunov_eq_zero_iff hk hα₃ ha hρ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨weightedAngleLyapunov_nonneg hk hα₃ (fun i ↦ (ha i).le)
    (fun i ↦ (hρ i).le) δ, h⟩⟩

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

private lemma continuousOn_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (f : ι → X → ℝ) (hf : ∀ i, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) S := by
  classical
  have hgen : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

theorem continuous_weightedAngleLyapunov {n : ℕ} (k_δ : ℝ) {α₃ : ℝ} (hα₃ : 0 < α₃)
    (a ρ : Fin n → ℝ) :
    Continuous (weightedAngleLyapunov k_δ α₃ a ρ) := by
  rw [weightedAngleLyapunov_def]
  refine continuous_const.mul (continuous_sum_univ _ fun i ↦ continuous_const.mul ?_)
  exact (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr (by positivity)

/-- Two-sided norm sandwich
`cmin * ‖δ‖ ^ (1 + 1 / α₃) ≤ weightedAngleLyapunov k_δ α₃ a ρ δ ≤ cmax * ‖δ‖ ^ (1 + 1 / α₃)`. -/
theorem weightedAngleLyapunov_norm_sandwich {n : ℕ} [NeZero n] {k_δ α₃ : ℝ} (hk : 0 < k_δ)
    (hα₃ : 0 < α₃) {a ρ : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i) :
    ∃ cmin cmax : ℝ, 0 < cmin ∧ 0 < cmax ∧ ∀ δ : Fin n → ℝ,
      cmin * ‖δ‖ ^ (1 + 1 / α₃) ≤ weightedAngleLyapunov k_δ α₃ a ρ δ ∧
        weightedAngleLyapunov k_δ α₃ a ρ δ ≤ cmax * ‖δ‖ ^ (1 + 1 / α₃) := by
  let w : Fin n → ℝ := fun i ↦ a i * ρ i / k_δ
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i ↦ div_pos (mul_pos (ha i) (hρ i)) hk
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hw_pos i
  have hwmin_le : ∀ i : Fin n, wmin ≤ w i := fun i ↦ Finset.inf'_le w (Finset.mem_univ i)
  let cmin : ℝ := (α₃ / (α₃ + 1)) * wmin
  let cmax : ℝ := (α₃ / (α₃ + 1)) * ∑ i : Fin n, w i
  have hcmin_pos : 0 < cmin := mul_pos (by positivity) hwmin_pos
  have hcmax_pos : 0 < cmax := mul_pos (by positivity)
    (Finset.sum_pos (fun i _ ↦ hw_pos i) Finset.univ_nonempty)
  refine ⟨cmin, cmax, hcmin_pos, hcmax_pos, fun δ ↦ ?_⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |δ i|) Finset.univ_nonempty
  have hnorm_eq : ‖δ‖ = |δ i₀| := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (δ i₀))]
      intro i
      simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm δ i₀
  have hpow_nonneg : 0 ≤ ‖δ‖ ^ (1 + 1 / α₃) := Real.rpow_nonneg (norm_nonneg _) _
  constructor
  · have hterm_le : wmin * |δ i₀| ^ (1 + 1 / α₃) ≤ w i₀ * |δ i₀| ^ (1 + 1 / α₃) :=
      mul_le_mul_of_nonneg_right (hwmin_le i₀) (Real.rpow_nonneg (abs_nonneg _) _)
    have hsingle : w i₀ * |δ i₀| ^ (1 + 1 / α₃) ≤ ∑ i : Fin n, w i * |δ i| ^ (1 + 1 / α₃) :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw_pos i).le
        (Real.rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i₀)
    have hmul := mul_le_mul_of_nonneg_left (hterm_le.trans hsingle)
      (by positivity : 0 ≤ α₃ / (α₃ + 1))
    rw [weightedAngleLyapunov_apply]
    simpa [cmin, w, hnorm_eq, mul_assoc] using hmul
  · have hle_sum : ∑ i : Fin n, w i * |δ i| ^ (1 + 1 / α₃) ≤
        ∑ i : Fin n, w i * ‖δ‖ ^ (1 + 1 / α₃) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_pos i).le
      have habs : |δ i| ≤ ‖δ‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm δ i
      exact Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)
    rw [← Finset.sum_mul] at hle_sum
    have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ α₃ / (α₃ + 1))
    rw [weightedAngleLyapunov_apply]
    simpa [cmax, w, mul_assoc] using hmul

/-- Derivative of `weightedAngleLyapunov` along any trajectory of `angleConsensusField`:
$\dot{V}_w = -\frac{1}{2} \sum_{i=1}^n \bigl(\mathrm{signedPow}(1/\alpha_3)(\delta_i) -
\mathrm{signedPow}(1/\alpha_3)(\delta_{i_+})\bigr)^2 \le 0$. -/
theorem weightedAngleLyapunov_hasDerivAt {n : ℕ} [NeZero n] {k_δ α₃ : ℝ} (hk : k_δ ≠ 0)
    (hα₃ : 0 < α₃) {a ρ : Fin n → ℝ} (hw : ∀ i : Fin n, a i * ρ i ≠ 0)
    {δ : ℝ → Fin n → ℝ} {t : ℝ}
    (hδ : ∀ i : Fin n, HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t) :
    HasDerivAt (fun s ↦ weightedAngleLyapunov k_δ α₃ a ρ (δ s))
      (-(1 / 2 : ℝ) * ∑ i : Fin n,
        (ODE.signedPow (1 / α₃) (δ t i) -
          ODE.signedPow (1 / α₃) (δ t (cyclicNext i))) ^ 2) t := by
  have h1α : 0 < 1 / α₃ := one_div_pos.mpr hα₃
  let y : Fin n → ℝ := fun i ↦ ODE.signedPow (1 / α₃) (δ t i)
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s ↦ (a i * ρ i / k_δ) * |δ s i| ^ (1 + 1 / α₃))
        (-(1 / α₃ + 1) * (y i * cycleLaplacianVec y i)) t := fun i ↦ by
    have hpow : HasDerivAt (fun u : ℝ ↦ |u| ^ (1 + 1 / α₃))
        ((1 / α₃ + 1) * y i) (δ t i) := by
      simpa [add_comm, y] using ODE.hasDerivAt_abs_rpow_add_one h1α (δ t i)
    have hcomp := (hpow.scomp t (hδ i)).const_mul (a i * ρ i / k_δ)
    refine hcomp.congr_deriv ?_
    rw [angleConsensusField_apply, cycleLaplacianVec_apply]
    have hai : a i ≠ 0 := left_ne_zero_of_mul (hw i)
    have hρi : ρ i ≠ 0 := right_ne_zero_of_mul (hw i)
    change (a i * ρ i / k_δ) *
        (-(k_δ / (a i * ρ i)) * (y i - y (cyclicNext i)) * ((1 / α₃ + 1) * y i)) =
      -(1 / α₃ + 1) * (y i * (y i - y (cyclicNext i)))
    field_simp [hk, hai, hρi]
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, (a i * ρ i / k_δ) * |δ s i| ^ (1 + 1 / α₃))
      (∑ i : Fin n, -(1 / α₃ + 1) * (y i * cycleLaplacianVec y i)) t := by
    simpa using HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hfull := hsum.const_mul (α₃ / (α₃ + 1))
  refine hfull.congr_deriv ?_
  rw [← Finset.mul_sum, ← mul_assoc, show (α₃ / (α₃ + 1)) * -(1 / α₃ + 1) = -1 by
    field_simp [hα₃.ne', (by linarith : α₃ + 1 ≠ 0)]; ring]
  rw [sum_mul_cycleLaplacianVec_self y]
  simp only [cycleLaplacianVec_apply, y]
  ring

/-- Invariance of the weighted zero-sum $\sum_{i=1}^n a_i \rho_i \delta_i(t)$ along solutions
of `angleConsensusField`. -/
theorem angleConsensus_invariant_weighted_sum {n : ℕ} [NeZero n] {k_δ α₃ : ℝ}
    {a ρ : Fin n → ℝ} (hw : ∀ i : Fin n, a i * ρ i ≠ 0) {δ : ℝ → Fin n → ℝ}
    (hcont : ContinuousOn δ (Ici 0))
    (hderiv : ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t) :
    ∀ t ≥ 0, ∑ i : Fin n, a i * ρ i * δ t i = ∑ i : Fin n, a i * ρ i * δ 0 i := by
  let W : ℝ → ℝ := fun t ↦ ∑ i : Fin n, a i * ρ i * δ t i
  have hW_cont : ContinuousOn W (Ici 0) :=
    continuousOn_sum_univ _ fun i ↦
      continuousOn_const.mul ((continuous_apply i).comp_continuousOn hcont)
  have hW_deriv : ∀ t > 0, HasDerivAt W 0 t := by
    intro t ht
    have hsum : HasDerivAt W
        (∑ i : Fin n, a i * ρ i * angleConsensusField k_δ α₃ a ρ (δ t) i) t := by
      simpa [W] using HasDerivAt.fun_sum fun i _ ↦ (hderiv t ht i).const_mul (a i * ρ i)
    refine hsum.congr_deriv ?_
    have hmem := angleConsensusField_mem_weightedZeroHyperplane k_δ α₃ a ρ hw (δ t)
    rwa [mem_weightedZeroHyperplane] at hmem
  have hW_anti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hW_cont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hW_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hW_deriv t ht).deriv])
  have hW_mono : MonotoneOn W (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hW_cont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hW_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hW_deriv t ht).deriv])
  intro t ht
  exact le_antisymm (hW_anti (mem_Ici.mpr le_rfl) ht ht) (hW_mono (mem_Ici.mpr le_rfl) ht ht)

private def cyclicWalk {n : ℕ} [NeZero n] (i₀ : Fin n) : ℕ → Fin n
  | 0 => i₀
  | k + 1 => cyclicNext (cyclicWalk i₀ k)

private lemma cyclicWalk_val {n : ℕ} [NeZero n] (i₀ : Fin n) (k : ℕ) :
    (cyclicWalk i₀ k).val = (i₀.val + k) % n := by
  induction k with
  | zero => simp [cyclicWalk, Nat.mod_eq_of_lt i₀.isLt]
  | succ k ih =>
    simp only [cyclicWalk, cyclicNext_apply, Fin.val_add, Fin.val_one']
    rw [ih, ← Nat.add_mod, Nat.add_assoc]

private lemma cyclicWalk_injOn {n : ℕ} [NeZero n] (i₀ : Fin n) :
    Set.InjOn (cyclicWalk i₀) {k : ℕ | k < n} := by
  intro a (ha : a < n) b (hb : b < n) hab
  have ha_eq : cyclicWalk i₀ a = i₀ + ⟨a, ha⟩ := by
    ext
    rw [cyclicWalk_val, Fin.val_add]
  have hb_eq : cyclicWalk i₀ b = i₀ + ⟨b, hb⟩ := by
    ext
    rw [cyclicWalk_val, Fin.val_add]
  rw [ha_eq, hb_eq] at hab
  exact congrArg Fin.val (add_left_cancel hab)

private lemma exists_cyclicWalk_lt {n : ℕ} [NeZero n] (i₀ j₀ : Fin n) :
    ∃ m : ℕ, m < n ∧ cyclicWalk i₀ m = j₀ := by
  let m : ℕ := if i₀.val ≤ j₀.val then j₀.val - i₀.val else n - i₀.val + j₀.val
  refine ⟨m, ?_, ?_⟩
  · dsimp [m]
    split_ifs <;> omega
  · ext
    rw [cyclicWalk_val]
    dsimp [m]
    split_ifs with h
    · have heq : i₀.val + (j₀.val - i₀.val) = j₀.val := by omega
      rw [heq, Nat.mod_eq_of_lt j₀.isLt]
    · have heq : i₀.val + (n - i₀.val + j₀.val) = n + j₀.val := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt j₀.isLt]

/-- **Strict lower-bound invariance on the zero-sum hyperplane**: for any `m < 0`, if
`∀ i, m < δ 0 i` and `∑ i, a i * ρ i * δ 0 i = 0`, then `∀ t ≥ 0, ∀ i, m < δ t i`.
(Used in `Controller.lean` with `m = -1` to preserve positivity of wrapped included angles.) -/
theorem angleConsensus_strict_bound_preserved {n : ℕ} [NeZero n] {k_δ α₃ m : ℝ}
    (hk : 0 < k_δ) (hα₃ : 0 < α₃) (hm : m < 0) {a ρ : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i) {δ : ℝ → Fin n → ℝ}
    (hcont : ContinuousOn δ (Ici 0))
    (hderiv : ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t)
    (hsum0 : ∑ i : Fin n, a i * ρ i * δ 0 i = 0)
    (hm0 : ∀ i : Fin n, m < δ 0 i) :
    ∀ t ≥ 0, ∀ i : Fin n, m < δ t i := by
  intro t ht i
  by_contra hle
  have hle' : δ t i ≤ m := not_lt.mp hle
  let Z : Set ℝ := ⋃ j : Fin n, {s ∈ Icc (0 : ℝ) t | δ s j ≤ m}
  have hZ_closed : IsClosed Z := isClosed_iUnion_of_finite fun j ↦
    (((continuous_apply j).comp_continuousOn hcont).mono
      Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht_mem : t ∈ Z := Set.mem_iUnion.mpr ⟨i, ⟨ht, le_rfl⟩, hle'⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun s hs ↦ by
    obtain ⟨_, hs_mem, _⟩ := Set.mem_iUnion.mp hs
    exact hs_mem.1⟩
  let tstar : ℝ := sInf Z
  have htstar_mem : tstar ∈ Z := hZ_closed.csInf_mem ⟨t, ht_mem⟩ hZ_bdd
  obtain ⟨j₁, htstar_Icc, hj₁_le⟩ := Set.mem_iUnion.mp htstar_mem
  have htstar_pos : 0 < tstar := by
    refine lt_of_le_of_ne htstar_Icc.1 (fun h ↦ ?_)
    have h0 : δ 0 j₁ ≤ m := h ▸ hj₁_le
    linarith [hm0 j₁]
  have h_gt_before : ∀ s ∈ Ico (0 : ℝ) tstar, ∀ j : Fin n, m < δ s j := by
    intro s hs j
    by_contra hs_le
    have hmem : s ∈ Z := Set.mem_iUnion.mpr ⟨j, ⟨hs.1, hs.2.le.trans htstar_Icc.2⟩, not_lt.mp hs_le⟩
    exact (not_le_of_gt hs.2) (csInf_le hZ_bdd hmem)
  have h_ge_tstar : ∀ j : Fin n, m ≤ δ tstar j := by
    intro j
    have hc_at : ContinuousWithinAt (fun s ↦ δ s j) (Ico (0 : ℝ) tstar) tstar :=
      (((continuous_apply j).comp_continuousOn hcont) tstar htstar_Icc.1).mono fun s hs ↦ hs.1
    have hne : (𝓝[Ico (0 : ℝ) tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]
      infer_instance
    exact ge_of_tendsto hc_at
      (eventually_nhdsWithin_of_forall fun s hs ↦ (h_gt_before s hs j).le)
  have hj₁_eq : δ tstar j₁ = m := le_antisymm hj₁_le (h_ge_tstar j₁)
  have hw_ne : ∀ j : Fin n, a j * ρ j ≠ 0 := fun j ↦ (mul_pos (ha j) (hρ j)).ne'
  have hsum_tstar : ∑ j : Fin n, a j * ρ j * δ tstar j = 0 := by
    rw [angleConsensus_invariant_weighted_sum hw_ne hcont hderiv tstar htstar_Icc.1, hsum0]
  have hex_gt : ∃ j₂ : Fin n, m < δ tstar j₂ := by
    by_contra hall
    push Not at hall
    have hall_eq : ∀ j : Fin n, δ tstar j = m := fun j ↦ le_antisymm (hall j) (h_ge_tstar j)
    have hneg_sum : ∑ j : Fin n, a j * ρ j * δ tstar j < 0 := by
      simp_rw [hall_eq, ← Finset.sum_mul]
      exact mul_neg_of_pos_of_neg
        (Finset.sum_pos (fun j _ ↦ mul_pos (ha j) (hρ j)) Finset.univ_nonempty) hm
    linarith
  obtain ⟨j₂, hj₂_gt⟩ := hex_gt
  obtain ⟨mdist, _, hwalk_mdist⟩ := exists_cyclicWalk_lt j₁ j₂
  let P : ℕ → Prop := fun k ↦ m < δ tstar (cyclicWalk j₁ k)
  have hex_k : ∃ k : ℕ, P k := ⟨mdist, by
    dsimp [P]
    rwa [hwalk_mdist]⟩
  classical
  let kstar : ℕ := Nat.find hex_k
  have hkstar_spec : m < δ tstar (cyclicWalk j₁ kstar) := Nat.find_spec hex_k
  have hkstar_pos : 0 < kstar := by
    by_contra hk0
    have hk_eq0 : kstar = 0 := by omega
    rw [hk_eq0] at hkstar_spec
    have hw0 : cyclicWalk j₁ 0 = j₁ := rfl
    rw [hw0, hj₁_eq] at hkstar_spec
    exact lt_irrefl m hkstar_spec
  let k₀ : ℕ := kstar - 1
  have hk₀_succ : k₀ + 1 = kstar := Nat.sub_add_cancel hkstar_pos
  have hk₀_not : ¬ m < δ tstar (cyclicWalk j₁ k₀) := Nat.find_min hex_k (by omega)
  let i₀ : Fin n := cyclicWalk j₁ k₀
  have hi₀_eq : δ tstar i₀ = m := le_antisymm (not_lt.mp hk₀_not) (h_ge_tstar i₀)
  have hnext_gt : m < δ tstar (cyclicNext i₀) := by
    change m < δ tstar (cyclicWalk j₁ (k₀ + 1))
    rw [hk₀_succ]
    exact hkstar_spec
  have hd_pos : 0 < angleConsensusField k_δ α₃ a ρ (δ tstar) i₀ := by
    rw [angleConsensusField_apply]
    have hsp_lt : ODE.signedPow (1 / α₃) (δ tstar i₀) <
        ODE.signedPow (1 / α₃) (δ tstar (cyclicNext i₀)) :=
      ODE.strictMono_signedPow (one_div_pos.mpr hα₃) (by rw [hi₀_eq]; exact hnext_gt)
    have hcoeff : 0 < k_δ / (a i₀ * ρ i₀) := div_pos hk (mul_pos (ha i₀) (hρ i₀))
    nlinarith
  have hd_at := hderiv tstar htstar_pos i₀
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd_at
  have hev_pos : ∀ᶠ s in 𝓝[<] tstar, 0 < slope (fun u ↦ δ u i₀) tstar s :=
    (hslope.mono_left (nhdsWithin_mono tstar fun _ h ↦ ne_of_lt h)).eventually
      (Ioi_mem_nhds hd_pos)
  have hev_Ico : ∀ᶠ s in 𝓝[<] tstar, s ∈ Ico (0 : ℝ) tstar := Ico_mem_nhdsLT htstar_pos
  have hev_both :
      ∀ᶠ s in 𝓝[<] tstar, s ∈ Ico (0 : ℝ) tstar ∧ 0 < slope (fun u ↦ δ u i₀) tstar s :=
    hev_Ico.and hev_pos
  obtain ⟨s, hs_Ico, hs_slope⟩ := hev_both.exists
  have hs_sub : s - tstar < 0 := sub_neg.mpr hs_Ico.2
  rw [slope_def_field] at hs_slope
  have hdiff_neg : δ s i₀ - δ tstar i₀ < 0 := by
    by_contra hnn
    have hge0 : 0 ≤ δ s i₀ - δ tstar i₀ := not_lt.mp hnn
    exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hge0 hs_sub.le)) hs_slope
  have hs_lt : δ s i₀ < m := by linarith [hi₀_eq]
  exact (not_lt.mpr hs_lt.le) (h_gt_before s hs_Ico i₀)

/-- **Strict upper-bound invariance on the zero-sum hyperplane**: for any `M > 0`, if
`∀ i, δ 0 i < M` and `∑ i, a i * ρ i * δ 0 i = 0`, then `∀ t ≥ 0, ∀ i, δ t i < M`. -/
theorem angleConsensus_strict_upper_bound_preserved {n : ℕ} [NeZero n] {k_δ α₃ M : ℝ}
    (hk : 0 < k_δ) (hα₃ : 0 < α₃) (hM : 0 < M) {a ρ : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i) {δ : ℝ → Fin n → ℝ}
    (hcont : ContinuousOn δ (Ici 0))
    (hderiv : ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t)
    (hsum0 : ∑ i : Fin n, a i * ρ i * δ 0 i = 0)
    (hM0 : ∀ i : Fin n, δ 0 i < M) :
    ∀ t ≥ 0, ∀ i : Fin n, δ t i < M := by
  let η : ℝ → Fin n → ℝ := fun s ↦ -δ s
  have hη_cont : ContinuousOn η (Ici 0) := continuous_neg.comp_continuousOn hcont
  have hη_deriv : ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun s ↦ η s i) (angleConsensusField k_δ α₃ a ρ (η t) i) t := by
    intro t ht i
    have hneg : HasDerivAt (fun s ↦ η s i) (-angleConsensusField k_δ α₃ a ρ (δ t) i) t :=
      (hderiv t ht i).fun_neg
    have hfield : -angleConsensusField k_δ α₃ a ρ (δ t) i =
        angleConsensusField k_δ α₃ a ρ (η t) i := by
      dsimp [η]
      rw [angleConsensusField_neg, Pi.neg_apply]
    exact hneg.congr_deriv hfield
  have hη_sum0 : ∑ i : Fin n, a i * ρ i * η 0 i = 0 := by
    have hsplit : ∀ i : Fin n, a i * ρ i * η 0 i = -(a i * ρ i * δ 0 i) := fun i ↦ by
      dsimp [η]; ring
    simp_rw [hsplit, Finset.sum_neg_distrib, hsum0, neg_zero]
  have hres := angleConsensus_strict_bound_preserved hk hα₃ (neg_lt_zero.mpr hM) ha hρ
    hη_cont hη_deriv hη_sum0 (fun i ↦ neg_lt_neg (hM0 i))
  intro t ht i
  have hti := hres t ht i
  dsimp [η] at hti
  linarith

/-! ### 4. Coercive Dissipation, Repaired Lemma 3, Lemma 4, and Finite-Time Stability -/

private lemma cyclicWalk_sub_telescope {n : ℕ} [NeZero n] (y : Fin n → ℝ) (i₀ : Fin n)
    (m : ℕ) :
    y (cyclicWalk i₀ 0) - y (cyclicWalk i₀ m) =
      ∑ k ∈ Finset.range m, (y (cyclicWalk i₀ k) - y (cyclicWalk i₀ (k + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private lemma abs_sub_le_sum_cyclicNext {n : ℕ} [NeZero n] (y : Fin n → ℝ) (i₀ j₀ : Fin n) :
    |y i₀ - y j₀| ≤ ∑ i : Fin n, |y i - y (cyclicNext i)| := by
  obtain ⟨m, hm_lt, hwm⟩ := exists_cyclicWalk_lt i₀ j₀
  have htel : y i₀ - y j₀ =
      ∑ k ∈ Finset.range m, (y (cyclicWalk i₀ k) - y (cyclicWalk i₀ (k + 1))) := by
    rw [← hwm]
    exact cyclicWalk_sub_telescope y i₀ m
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hinj : Set.InjOn (cyclicWalk i₀) (Finset.range m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    exact cyclicWalk_injOn i₀ (ha.trans hm_lt) (hb.trans hm_lt) hab
  have himg : ∑ k ∈ Finset.range m, |y (cyclicWalk i₀ k) - y (cyclicWalk i₀ (k + 1))| =
      ∑ i ∈ (Finset.range m).image (cyclicWalk i₀), |y i - y (cyclicNext i)| := by
    rw [Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    rfl
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

private lemma norm_rpow_le_sum_sq_cyclicNext {n : ℕ} [NeZero n] {α₃ : ℝ} (hα₃ : 0 < α₃)
    {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 < w i) {δ : Fin n → ℝ}
    (hsum : ∑ i : Fin n, w i * δ i = 0) :
    (‖δ‖ ^ (1 / α₃)) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n,
        (ODE.signedPow (1 / α₃) (δ i) - ODE.signedPow (1 / α₃) (δ (cyclicNext i))) ^ 2 := by
  have h1α : 0 < 1 / α₃ := one_div_pos.mpr hα₃
  by_cases hδ0 : δ = 0
  · subst hδ0
    have h0 : ‖(0 : Fin n → ℝ)‖ ^ (1 / α₃) = 0 := by
      rw [norm_zero, Real.zero_rpow h1α.ne']
    rw [h0, zero_pow two_ne_zero]
    positivity
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |δ i|) Finset.univ_nonempty
    have hnorm_eq : ‖δ‖ = |δ i₀| := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (δ i₀))]
        intro i
        simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm δ i₀
    have hnorm_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
    have hi₀_ne : δ i₀ ≠ 0 := abs_pos.mp (hnorm_eq ▸ hnorm_pos)
    let y : Fin n → ℝ := fun i ↦ ODE.signedPow (1 / α₃) (δ i)
    have hex_opp : ∃ j₀ : Fin n, ‖δ‖ ^ (1 / α₃) ≤ |y i₀ - y j₀| := by
      rcases lt_or_gt_of_ne hi₀_ne with hi₀_neg | hi₀_pos
      · have hex_pos : ∃ j₀ : Fin n, 0 < δ j₀ := by
          by_contra hall
          push Not at hall
          have hle_neg : -(w i₀ * δ i₀) ≤ ∑ j : Fin n, -(w j * δ j) :=
            Finset.single_le_sum
              (fun j _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw j).le (hall j)))
              (Finset.mem_univ i₀)
          rw [Finset.sum_neg_distrib, hsum, neg_zero] at hle_neg
          have hneg : w i₀ * δ i₀ < 0 := mul_neg_of_pos_of_neg (hw i₀) hi₀_neg
          linarith
        obtain ⟨j₀, hj₀_pos⟩ := hex_pos
        refine ⟨j₀, ?_⟩
        have hyi₀ : y i₀ = -(‖δ‖ ^ (1 / α₃)) := by
          change ODE.signedPow (1 / α₃) (δ i₀) = -(‖δ‖ ^ (1 / α₃))
          rw [ODE.signedPow_of_neg hi₀_neg, hnorm_eq, abs_of_neg hi₀_neg]
        have hyj₀ : 0 < y j₀ := (ODE.signedPow_pos_iff (1 / α₃) (δ j₀)).mpr hj₀_pos
        have hle : ‖δ‖ ^ (1 / α₃) ≤ -(y i₀ - y j₀) := by linarith
        exact hle.trans (neg_le_abs _)
      · have hex_neg : ∃ j₀ : Fin n, δ j₀ < 0 := by
          by_contra hall
          push Not at hall
          have hle_term : w i₀ * δ i₀ ≤ ∑ j : Fin n, w j * δ j :=
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j).le (hall j)) (Finset.mem_univ i₀)
          have hpos : 0 < w i₀ * δ i₀ := mul_pos (hw i₀) hi₀_pos
          linarith
        obtain ⟨j₀, hj₀_neg⟩ := hex_neg
        refine ⟨j₀, ?_⟩
        have hyi₀ : y i₀ = ‖δ‖ ^ (1 / α₃) := by
          change ODE.signedPow (1 / α₃) (δ i₀) = ‖δ‖ ^ (1 / α₃)
          rw [ODE.signedPow_of_pos hi₀_pos, hnorm_eq, abs_of_pos hi₀_pos]
        have hyj₀ : y j₀ < 0 := (ODE.signedPow_neg_iff (1 / α₃) (δ j₀)).mpr hj₀_neg
        have hle : ‖δ‖ ^ (1 / α₃) ≤ y i₀ - y j₀ := by linarith
        exact hle.trans (le_abs_self _)
    obtain ⟨j₀, hj₀⟩ := hex_opp
    have hchain : ‖δ‖ ^ (1 / α₃) ≤ ∑ i : Fin n, |y i - y (cyclicNext i)| :=
      hj₀.trans (abs_sub_le_sum_cyclicNext y i₀ j₀)
    have hsq : (‖δ‖ ^ (1 / α₃)) ^ 2 ≤ (∑ i : Fin n, |y i - y (cyclicNext i)|) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hchain 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |y i - y (cyclicNext i)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    change (‖δ‖ ^ (1 / α₃)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (y i - y (cyclicNext i)) ^ 2
    exact hsq.trans hcs

/-- Coercive finite-time Lyapunov dissipation inequality on the weighted zero-sum hyperplane:
there exists `c > 0` such that on `∑ i, a i * ρ i * δ i = 0`,
`c * V_w(δ) ^ (2 / (α₃ + 1)) ≤ (1 / 2) * ∑ i, (y_i - y_{i_+}) ^ 2`. -/
theorem weightedAngleLyapunov_dissipation_ineq {n : ℕ} [NeZero n] {k_δ α₃ : ℝ}
    (hk : 0 < k_δ) (hα₃ : 1 < α₃) {a ρ : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i) :
    ∃ c > 0, ∀ δ : Fin n → ℝ, ∑ i : Fin n, a i * ρ i * δ i = 0 →
      c * (weightedAngleLyapunov k_δ α₃ a ρ δ) ^ (2 / (α₃ + 1)) ≤
        (1 / 2 : ℝ) * ∑ i : Fin n,
          (ODE.signedPow (1 / α₃) (δ i) -
            ODE.signedPow (1 / α₃) (δ (cyclicNext i))) ^ 2 := by
  have hα₀ : 0 < α₃ := by linarith
  obtain ⟨_, cmax, _, hcmax, hsand⟩ := weightedAngleLyapunov_norm_sandwich hk hα₀ ha hρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hexp_pos : 0 < 2 / (α₃ + 1) := by positivity
  let c : ℝ := 1 / (2 * (n : ℝ) * cmax ^ (2 / (α₃ + 1)))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun δ hsum ↦ ?_⟩
  have hV_nonneg : 0 ≤ weightedAngleLyapunov k_δ α₃ a ρ δ :=
    weightedAngleLyapunov_nonneg hk hα₀ (fun i ↦ (ha i).le) (fun i ↦ (hρ i).le) δ
  have hV_le : weightedAngleLyapunov k_δ α₃ a ρ δ ≤ cmax * ‖δ‖ ^ (1 + 1 / α₃) := (hsand δ).2
  have hV_pow : (weightedAngleLyapunov k_δ α₃ a ρ δ) ^ (2 / (α₃ + 1)) ≤
      (cmax * ‖δ‖ ^ (1 + 1 / α₃)) ^ (2 / (α₃ + 1)) :=
    Real.rpow_le_rpow hV_nonneg hV_le hexp_pos.le
  rw [Real.mul_rpow hcmax.le (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _)] at hV_pow
  have hexp_eq : (1 + 1 / α₃) * (2 / (α₃ + 1)) = (1 / α₃) * ((2 : ℕ) : ℝ) := by
    field_simp [hα₀.ne', (by linarith : α₃ + 1 ≠ 0)]
    norm_cast
  rw [hexp_eq, Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at hV_pow
  have hnorm_bnd := norm_rpow_le_sum_sq_cyclicNext hα₀ (fun i ↦ mul_pos (ha i) (hρ i)) hsum
  have hcomb : (weightedAngleLyapunov k_δ α₃ a ρ δ) ^ (2 / (α₃ + 1)) ≤
      cmax ^ (2 / (α₃ + 1)) * ((n : ℝ) * ∑ i : Fin n,
        (ODE.signedPow (1 / α₃) (δ i) -
          ODE.signedPow (1 / α₃) (δ (cyclicNext i))) ^ 2) :=
    hV_pow.trans (mul_le_mul_of_nonneg_left hnorm_bnd (Real.rpow_nonneg hcmax.le _))
  have hmul := mul_le_mul_of_nonneg_left hcomb hc_pos.le
  have hcoeff : c * (cmax ^ (2 / (α₃ + 1)) * (n : ℝ)) = 1 / 2 := by
    dsimp [c]
    have hcp : cmax ^ (2 / (α₃ + 1)) ≠ 0 := (Real.rpow_pos_of_pos hcmax _).ne'
    field_simp [hn_pos.ne', hcp]
  calc c * (weightedAngleLyapunov k_δ α₃ a ρ δ) ^ (2 / (α₃ + 1))
      ≤ c * (cmax ^ (2 / (α₃ + 1)) * (n : ℝ)) * ∑ i : Fin n,
          (ODE.signedPow (1 / α₃) (δ i) -
            ODE.signedPow (1 / α₃) (δ (cyclicNext i))) ^ 2 := by
        simpa [mul_assoc] using hmul
    _ = (1 / 2 : ℝ) * ∑ i : Fin n,
          (ODE.signedPow (1 / α₃) (δ i) -
            ODE.signedPow (1 / α₃) (δ (cyclicNext i))) ^ 2 := by
        rw [hcoeff]

/-- Non-increasing monotonicity of `weightedAngleLyapunov` along any solution of
`angleConsensusField`. -/
theorem weightedAngleLyapunov_antitoneOn {n : ℕ} [NeZero n] {k_δ α₃ : ℝ} (hk : k_δ ≠ 0)
    (hα₃ : 0 < α₃) {a ρ : Fin n → ℝ} (hw : ∀ i : Fin n, a i * ρ i ≠ 0)
    {δ : ℝ → Fin n → ℝ} (hcont : ContinuousOn δ (Ici 0))
    (hderiv : ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t) :
    AntitoneOn (fun t ↦ weightedAngleLyapunov k_δ α₃ a ρ (δ t)) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    ((continuous_weightedAngleLyapunov k_δ hα₃ a ρ).comp_continuousOn hcont) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    have hdt := weightedAngleLyapunov_hasDerivAt hk hα₃ hw (hderiv t ht)
    exact hdt.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(weightedAngleLyapunov_hasDerivAt hk hα₃ hw (hderiv t ht)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Direct finite-time Lyapunov decay and sublevel entrance for `angleConsensusField` on the
weighted zero-sum hyperplane when `1 < α₃`. -/
theorem angleConsensus_lyapunov_finiteTime_decay {n : ℕ} [NeZero n] {k_δ α₃ : ℝ}
    (hk : 0 < k_δ) (hα₃ : 1 < α₃) {a ρ : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i) :
    ∃ c > 0, ∀ δ : ℝ → Fin n → ℝ, ContinuousOn δ (Ici 0) →
      (∀ t > 0, ∀ i : Fin n,
        HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t) →
      ∑ i : Fin n, a i * ρ i * δ 0 i = 0 →
      (∀ t ≥ weightedAngleLyapunov k_δ α₃ a ρ (δ 0) ^ ((α₃ - 1) / (α₃ + 1)) /
          (c * ((α₃ - 1) / (α₃ + 1))), δ t = 0) ∧
        ∀ γ : ℝ, 0 < γ → γ < weightedAngleLyapunov k_δ α₃ a ρ (δ 0) →
          ∀ t > (weightedAngleLyapunov k_δ α₃ a ρ (δ 0) ^ ((α₃ - 1) / (α₃ + 1)) -
              γ ^ ((α₃ - 1) / (α₃ + 1))) / (c * ((α₃ - 1) / (α₃ + 1))),
            weightedAngleLyapunov k_δ α₃ a ρ (δ t) < γ := by
  have hα₀ : 0 < α₃ := by linarith
  have hw : ∀ i : Fin n, a i * ρ i ≠ 0 := fun i ↦ (mul_pos (ha i) (hρ i)).ne'
  obtain ⟨c, hc_pos, hdiss⟩ := weightedAngleLyapunov_dissipation_ineq hk hα₃ ha hρ
  have hα_pos : 0 < 2 / (α₃ + 1) := by positivity
  have hα_lt : 2 / (α₃ + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hexp_sub : 1 - 2 / (α₃ + 1) = (α₃ - 1) / (α₃ + 1) := by
    field_simp [(by linarith : α₃ + 1 ≠ 0)]
    ring
  refine ⟨c, hc_pos, fun δ hcont hderiv hsum0 ↦ ?_⟩
  let v' : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * ∑ i : Fin n,
    (ODE.signedPow (1 / α₃) (δ t i) - ODE.signedPow (1 / α₃) (δ t (cyclicNext i))) ^ 2
  have hdec := prelim_lyapunov_finiteTime_decay (E := Fin n → ℝ)
    (V := weightedAngleLyapunov k_δ α₃ a ρ) (v' := v') (x := δ)
    (c := c) (α := 2 / (α₃ + 1)) hc_pos hα_pos hα_lt
    (fun z ↦ weightedAngleLyapunov_nonneg hk hα₀ (fun i ↦ (ha i).le) (fun i ↦ (hρ i).le) z)
    (fun z hz ↦ (weightedAngleLyapunov_pos_iff hk hα₀ ha hρ z).mpr hz)
    ((continuous_weightedAngleLyapunov k_δ hα₀ a ρ).comp_continuousOn hcont)
    (fun t ht _ ↦ by
      have hsum_t : ∑ i : Fin n, a i * ρ i * δ t i = 0 := by
        rw [angleConsensus_invariant_weighted_sum hw hcont hderiv t ht.le, hsum0]
      refine ⟨weightedAngleLyapunov_hasDerivAt hk.ne' hα₀ hw (hderiv t ht), ?_⟩
      have hd := hdiss (δ t) hsum_t
      change -(1 / 2 : ℝ) * ∑ i : Fin n,
          (ODE.signedPow (1 / α₃) (δ t i) -
            ODE.signedPow (1 / α₃) (δ t (cyclicNext i))) ^ 2 ≤
        -c * weightedAngleLyapunov k_δ α₃ a ρ (δ t) ^ (2 / (α₃ + 1))
      linarith)
  rw [hexp_sub] at hdec
  exact hdec

/-- Finite-time Lyapunov decay for trajectories of the restricted vector field
`angleConsensusSubField` when `1 < α₃`. -/
theorem angleConsensusSub_lyapunov_finiteTime_decay {n : ℕ} [NeZero n] {k_δ α₃ : ℝ}
    (hk : 0 < k_δ) (hα₃ : 1 < α₃) {a ρ : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0 := fun i ↦ (mul_pos (ha i) (hρ i)).ne') :
    ∃ c > 0, ∀ x : ℝ → weightedZeroHyperplane (fun i ↦ a i * ρ i),
      IsTrajAt (angleConsensusSubField k_δ α₃ a ρ hw) x →
      ∀ t ≥ weightedAngleLyapunov k_δ α₃ a ρ (x 0 : Fin n → ℝ) ^ ((α₃ - 1) / (α₃ + 1)) /
          (c * ((α₃ - 1) / (α₃ + 1))), x t = 0 := by
  obtain ⟨c, hc_pos, hdec⟩ := angleConsensus_lyapunov_finiteTime_decay hk hα₃ ha hρ
  refine ⟨c, hc_pos, fun x hx t ht ↦ ?_⟩
  let δ : ℝ → Fin n → ℝ := fun s ↦ (x s : Fin n → ℝ)
  have hcont : ContinuousOn δ (Ici 0) := continuous_subtype_val.comp_continuousOn hx.1
  have hderiv : ∀ s > 0, ∀ i : Fin n,
      HasDerivAt (fun u ↦ δ u i) (angleConsensusField k_δ α₃ a ρ (δ s) i) s := by
    intro s hs i
    let L : weightedZeroHyperplane (fun j ↦ a j * ρ j) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (Submodule.subtypeL _)
    exact L.hasFDerivAt.comp_hasDerivAt s (hx.2 s hs.le)
  have hsum0 : ∑ i : Fin n, a i * ρ i * δ 0 i = 0 := mem_weightedZeroHyperplane.mp (x 0).property
  have hzero := (hdec δ hcont hderiv hsum0).1 t ht
  exact Subtype.ext hzero

/-- Global asymptotic stability of `angleConsensusSubField` on
`weightedZeroHyperplane (fun i ↦ a i * ρ i)` for any `1 < α₃`. -/
theorem angleConsensusSub_globalAsymptoticStable_of_one_lt {n : ℕ} [NeZero n] {k_δ α₃ : ℝ}
    (hk : 0 < k_δ) (hα₃ : 1 < α₃) {a ρ : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0 := fun i ↦ (mul_pos (ha i) (hρ i)).ne') :
    IsGloballyAsymptoticallyStableField (angleConsensusSubField k_δ α₃ a ρ hw) := by
  have hα₀ : 0 < α₃ := by linarith
  obtain ⟨cmin, cmax, hcmin, hcmax, hsand⟩ := weightedAngleLyapunov_norm_sandwich hk hα₀ ha hρ
  obtain ⟨c, hc_pos, hdec⟩ := angleConsensusSub_lyapunov_finiteTime_decay hk hα₃ ha hρ hw
  have hp_pos : 0 < 1 + 1 / α₃ := by positivity
  refine ⟨fun ε hε ↦ ?_, fun x hx ↦ ?_⟩
  · let r : ℝ := (cmin / (2 * cmax)) ^ (1 / (1 + 1 / α₃)) * ε
    have hr_pos : 0 < r := by positivity
    refine ⟨r, hr_pos, fun x hx hx0 t ht ↦ ?_⟩
    let δ : ℝ → Fin n → ℝ := fun s ↦ (x s : Fin n → ℝ)
    have hcont : ContinuousOn δ (Ici 0) := continuous_subtype_val.comp_continuousOn hx.1
    have hderiv : ∀ s > 0, ∀ i : Fin n,
        HasDerivAt (fun u ↦ δ u i) (angleConsensusField k_δ α₃ a ρ (δ s) i) s := by
      intro s hs i
      let L : weightedZeroHyperplane (fun j ↦ a j * ρ j) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj i).comp (Submodule.subtypeL _)
      exact L.hasFDerivAt.comp_hasDerivAt s (hx.2 s hs.le)
    have hanti := weightedAngleLyapunov_antitoneOn hk.ne' hα₀ hw hcont hderiv
    have hVt_le : weightedAngleLyapunov k_δ α₃ a ρ (δ t) ≤
        weightedAngleLyapunov k_δ α₃ a ρ (δ 0) :=
      hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hnorm0 : ‖δ 0‖ < r := by
      simpa [δ, AddSubgroupClass.coe_norm] using hx0
    have hV0_le : weightedAngleLyapunov k_δ α₃ a ρ (δ 0) ≤ cmax * r ^ (1 + 1 / α₃) :=
      (hsand (δ 0)).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hnorm0.le hp_pos.le) hcmax.le)
    have hr_pow : r ^ (1 + 1 / α₃) = (cmin / (2 * cmax)) * ε ^ (1 + 1 / α₃) := by
      dsimp [r]
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hε.le,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hV0_lt : weightedAngleLyapunov k_δ α₃ a ρ (δ 0) < cmin * ε ^ (1 + 1 / α₃) := by
      rw [hr_pow] at hV0_le
      have hhalf : cmax * ((cmin / (2 * cmax)) * ε ^ (1 + 1 / α₃)) =
          (1 / 2 : ℝ) * (cmin * ε ^ (1 + 1 / α₃)) := by
        field_simp [hcmax.ne']
      have hpos_eps : 0 < cmin * ε ^ (1 + 1 / α₃) := mul_pos hcmin (Real.rpow_pos_of_pos hε _)
      linarith
    have hnormt_pow : ‖δ t‖ ^ (1 + 1 / α₃) < ε ^ (1 + 1 / α₃) := by
      have hle := ((hsand (δ t)).1.trans hVt_le).trans_lt hV0_lt
      exact (lt_of_mul_lt_mul_left hle hcmin.le)
    have hnormt : ‖δ t‖ < ε := (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp_pos).mp hnormt_pow
    simpa [δ, AddSubgroupClass.coe_norm] using hnormt
  · let T : ℝ := weightedAngleLyapunov k_δ α₃ a ρ (x 0 : Fin n → ℝ) ^ ((α₃ - 1) / (α₃ + 1)) /
      (c * ((α₃ - 1) / (α₃ + 1)))
    have hev : x =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hdec x hx t ht
    exact tendsto_const_nhds.congr' hev.symm

/-- **Repaired Lemma 3**: for `0 < k_δ`, odd integers
`1 < q₃ < p₃` (`α₃ = p₃ / q₃ > 1`), and positive weights `a_i, ρ_i > 0`, the restricted
consensus field `angleConsensusSubField` is globally asymptotically stable on the invariant
hyperplane `weightedZeroHyperplane (fun i ↦ a i * ρ i)`, and every solution on the hyperplane
decays to zero in finite time bounded via `weightedAngleLyapunov`. -/
theorem angleConsensus_globalAsymptoticStable {n : ℕ} [NeZero n] {k_δ : ℝ} (hk : 0 < k_δ)
    {p₃ q₃ : ℕ} (_hp₃ : Odd p₃) (_hq₃ : Odd q₃) (hq₃_gt : 1 < q₃) (hpq₃ : q₃ < p₃)
    {a ρ : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0 := fun i ↦ (mul_pos (ha i) (hρ i)).ne') :
    let α₃ : ℝ := (p₃ : ℝ) / q₃
    IsGloballyAsymptoticallyStableField (angleConsensusSubField k_δ α₃ a ρ hw) ∧
      ∃ c > 0, ∀ δ : ℝ → Fin n → ℝ, ContinuousOn δ (Ici 0) →
        (∀ t > 0, ∀ i : Fin n,
          HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t) →
        ∑ i : Fin n, a i * ρ i * δ 0 i = 0 →
        ∀ t ≥ weightedAngleLyapunov k_δ α₃ a ρ (δ 0) ^ ((α₃ - 1) / (α₃ + 1)) /
            (c * ((α₃ - 1) / (α₃ + 1))), δ t = 0 := by
  intro α₃
  have hq_pos : (0 : ℝ) < q₃ := by exact_mod_cast (by omega : 0 < q₃)
  have hα₃ : 1 < α₃ := by
    dsimp [α₃]
    rw [one_lt_div hq_pos]
    exact_mod_cast hpq₃
  refine ⟨angleConsensusSub_globalAsymptoticStable_of_one_lt hk hα₃ ha hρ hw, ?_⟩
  obtain ⟨c, hc_pos, hdec⟩ := angleConsensus_lyapunov_finiteTime_decay hk hα₃ ha hρ
  exact ⟨c, hc_pos, fun δ hcont hderiv hsum0 t ht ↦ (hdec δ hcont hderiv hsum0).1 t ht⟩

/-- **Lemma 4**: for `1 < α₃`, both `angleConsensusField` and its
hyperplane restriction `angleConsensusSubField` are homogeneous of degree `1 / α₃ - 1 < 0` with
respect to `standardDilation`. -/
theorem angleConsensus_homogeneous {n : ℕ} [NeZero n] (k_δ : ℝ) {α₃ : ℝ} (hα₃ : 1 < α₃)
    (a ρ : Fin n → ℝ) (hw : ∀ i : Fin n, a i * ρ i ≠ 0) :
    IsStdHomogeneousVectorField (1 / α₃ - 1) (angleConsensusField k_δ α₃ a ρ) ∧
      IsStdHomogeneousVectorField (1 / α₃ - 1) (angleConsensusSubField k_δ α₃ a ρ hw) ∧
      1 / α₃ - 1 < 0 := by
  have hhom_amb : IsStdHomogeneousVectorField (1 / α₃ - 1) (angleConsensusField k_δ α₃ a ρ) := by
    intro c hc δ
    ext i
    simp only [standardDilation_apply, Pi.smul_apply, smul_eq_mul, angleConsensusField_apply,
      ODE.signedPow_mul, ODE.signedPow_of_pos hc]
    have hexp : (1 / α₃ - 1) + 1 = 1 / α₃ := by ring
    rw [hexp]
    ring
  have hhom_sub :
      IsStdHomogeneousVectorField (1 / α₃ - 1) (angleConsensusSubField k_δ α₃ a ρ hw) := by
    intro c hc δ
    ext i
    have hcomp := congrFun (hhom_amb c hc (δ : Fin n → ℝ)) i
    simpa [standardDilation_apply] using hcomp
  have hneg : 1 / α₃ - 1 < 0 := by
    rw [sub_neg, div_lt_one (by linarith)]
    exact hα₃
  exact ⟨hhom_amb, hhom_sub, hneg⟩

/-- Finite-time stability on `weightedZeroHyperplane (fun i ↦ a i * ρ i)` via Bhat--Bernstein
homogeneity (`homog_finiteTimeStable_of_asymptotic_neg`) for any `1 < α₃`, yielding the
homogeneous settling-time bound `C * ‖x 0‖ ^ (1 - 1 / α₃)`. -/
theorem angleConsensus_finiteTimeStable_of_one_lt {n : ℕ} [NeZero n] {k_δ α₃ : ℝ}
    (hk : 0 < k_δ) (hα₃ : 1 < α₃) {a ρ : Fin n → ℝ}
    (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0 := fun i ↦ (mul_pos (ha i) (hρ i)).ne') :
    IsFiniteTimeStableField (angleConsensusSubField k_δ α₃ a ρ hw) ∧
      ∃ C > 0, ∀ x : ℝ → weightedZeroHyperplane (fun i ↦ a i * ρ i),
        IsTrajAt (angleConsensusSubField k_δ α₃ a ρ hw) x →
        ∀ t ≥ C * ‖x 0‖ ^ (1 - 1 / α₃), x t = 0 := by
  have hα₀ : 0 < α₃ := by linarith
  have hgas := angleConsensusSub_globalAsymptoticStable_of_one_lt hk hα₃ ha hρ hw
  obtain ⟨_, hhom_sub, hdeg_neg⟩ := angleConsensus_homogeneous k_δ hα₃ a ρ hw
  have hcont := continuous_angleConsensusSubField k_δ hα₀ a ρ hw
  have hfts := homog_finiteTimeStable_of_asymptotic_neg hhom_sub hcont hdeg_neg hgas
  have hneg_deg : -(1 / α₃ - 1) = 1 - 1 / α₃ := by ring
  simpa [hneg_deg] using hfts

/-- Finite-time stability of `angleConsensusSubField` via Theorem 2, Lemma 3, and Lemma 4
for rational exponent parameters `α₃ = p₃ / q₃` (`1 < q₃ < p₃`, odd). -/
theorem angleConsensus_finiteTimeStable {n : ℕ} [NeZero n] {k_δ : ℝ} (hk : 0 < k_δ)
    {p₃ q₃ : ℕ} (_hp₃ : Odd p₃) (_hq₃ : Odd q₃) (hq₃_gt : 1 < q₃) (hpq₃ : q₃ < p₃)
    {a ρ : Fin n → ℝ} (ha : ∀ i : Fin n, 0 < a i) (hρ : ∀ i : Fin n, 0 < ρ i)
    (hw : ∀ i : Fin n, a i * ρ i ≠ 0 := fun i ↦ (mul_pos (ha i) (hρ i)).ne') :
    let α₃ : ℝ := (p₃ : ℝ) / q₃
    IsFiniteTimeStableField (angleConsensusSubField k_δ α₃ a ρ hw) ∧
      ∃ C > 0, ∀ x : ℝ → weightedZeroHyperplane (fun i ↦ a i * ρ i),
        IsTrajAt (angleConsensusSubField k_δ α₃ a ρ hw) x →
        ∀ t ≥ C * ‖x 0‖ ^ (1 - 1 / α₃), x t = 0 := by
  intro α₃
  have hq_pos : (0 : ℝ) < q₃ := by exact_mod_cast (by omega : 0 < q₃)
  have hα₃ : 1 < α₃ := by
    dsimp [α₃]
    rw [one_lt_div hq_pos]
    exact_mod_cast hpq₃
  exact angleConsensus_finiteTimeStable_of_one_lt hk hα₃ ha hρ hw

/-- Lifting an ambient `IsTrajAt (angleConsensusField k_δ α₃ a ρ) δ` starting on the weighted
zero-sum hyperplane to a trajectory `δ_sub` in `IsTrajAt (angleConsensusSubField k_δ α₃ a ρ hw)`
satisfying `(δ_sub t : Fin n → ℝ) = δ t` for all `t ≥ 0`. -/
theorem angleConsensus_sub_trajectory_of_trajectory {n : ℕ} [NeZero n] {k_δ α₃ : ℝ}
    {a ρ : Fin n → ℝ} (hw : ∀ i : Fin n, a i * ρ i ≠ 0) {δ : ℝ → Fin n → ℝ}
    (hδ : IsTrajAt (angleConsensusField k_δ α₃ a ρ) δ)
    (hsum0 : ∑ i : Fin n, a i * ρ i * δ 0 i = 0) :
    ∃ δ_sub : ℝ → weightedZeroHyperplane (fun i ↦ a i * ρ i),
      IsTrajAt (angleConsensusSubField k_δ α₃ a ρ hw) δ_sub ∧
      ∀ t ≥ 0, (δ_sub t : Fin n → ℝ) = δ t := by
  let w : Fin n → ℝ := fun i ↦ a i * ρ i
  let S : ℝ := ∑ j : Fin n, w j ^ 2
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ sq_pos_of_ne_zero (hw j)) Finset.univ_nonempty
  have hP_mem : ∀ x : Fin n → ℝ,
      (fun i ↦ x i - ((∑ j : Fin n, w j * x j) / S) * w i) ∈ weightedZeroHyperplane w := by
    intro x
    rw [mem_weightedZeroHyperplane]
    have hterm : ∀ i : Fin n,
        w i * (x i - ((∑ j : Fin n, w j * x j) / S) * w i) =
          w i * x i - ((∑ j : Fin n, w j * x j) / S) * w i ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i : Fin n, w i * x i) - ((∑ j : Fin n, w j * x j) / S) * S = 0
    rw [div_mul_cancel₀ _ hS_pos.ne', sub_self]
  let Pₗ : (Fin n → ℝ) →ₗ[ℝ] weightedZeroHyperplane w :=
    { toFun := fun x ↦ ⟨fun i ↦ x i - ((∑ j : Fin n, w j * x j) / S) * w i, hP_mem x⟩
      map_add' := fun x y ↦ by
        ext i
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum_smul : ∑ j : Fin n, w j * (c * x j) = c * ∑ j : Fin n, w j * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_smul]
        ring }
  let P : (Fin n → ℝ) →L[ℝ] weightedZeroHyperplane w := Pₗ.toContinuousLinearMap
  have hP_id : ∀ z : Fin n → ℝ, z ∈ weightedZeroHyperplane w → (P z : Fin n → ℝ) = z := by
    intro z hz
    rw [mem_weightedZeroHyperplane] at hz
    ext i
    change z i - ((∑ j : Fin n, w j * z j) / S) * w i = z i
    rw [hz, zero_div, zero_mul, sub_zero]
  have hP_sub : ∀ (z : Fin n → ℝ) (hz : z ∈ weightedZeroHyperplane w), P z = ⟨z, hz⟩ :=
    fun z hz ↦ Subtype.ext (hP_id z hz)
  have hderiv_comp : ∀ t > 0, ∀ i : Fin n,
      HasDerivAt (fun s ↦ δ s i) (angleConsensusField k_δ α₃ a ρ (δ t) i) t := fun t ht i ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hδ.2 t ht.le)
  have hinv : ∀ t ≥ 0, δ t ∈ weightedZeroHyperplane w := fun t ht ↦ by
    rw [mem_weightedZeroHyperplane]
    rw [angleConsensus_invariant_weighted_sum hw hδ.1 hderiv_comp t ht, hsum0]
  refine ⟨fun s ↦ P (δ s), ⟨P.continuous.comp_continuousOn hδ.1, fun t ht ↦ ?_⟩,
    fun t ht ↦ hP_id (δ t) (hinv t ht)⟩
  have hder : HasDerivAt (fun s ↦ P (δ s)) (P (angleConsensusField k_δ α₃ a ρ (δ t))) t :=
    P.hasFDerivAt.comp_hasDerivAt t (hδ.2 t ht)
  have hfield_mem : angleConsensusField k_δ α₃ a ρ (δ t) ∈ weightedZeroHyperplane w :=
    angleConsensusField_mem_weightedZeroHyperplane k_δ α₃ a ρ hw (δ t)
  have hP_eq : P (angleConsensusField k_δ α₃ a ρ (δ t)) =
      angleConsensusSubField k_δ α₃ a ρ hw (P (δ t)) := by
    rw [hP_sub _ hfield_mem]
    ext i
    simp only [angleConsensusSubField_apply, hP_id (δ t) (hinv t ht)]
  exact hder.congr_deriv hP_eq

end Papers.arxiv_2202_00347

