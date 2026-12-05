module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence and uniqueness of
solutions to Bogomol'nyi equations on graphs", arXiv:2202.05039v2,
https://arxiv.org/abs/2202.05039v2.
Original paper copyright (c) 2022 Yuanyang Hu (with template notice Korean Mathematical Society),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author or copyright holders is implied.
See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2202_05039.Preliminaries

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2202_05039.LinearOperator

/-!
# Existence and Uniqueness of Solutions to Bogomol'nyi Equations on Finite Graphs

This module completes the nonlinear existence and uniqueness theory for Yuanyang Hu, *Existence and
uniqueness of solutions to Bogomol'nyi equations on graphs* (`arXiv:2202.05039`). Given a connected
finite simple graph $G = (V, E)$ with compatible edge weight $w : V \to V \to \mathbb{R}$ and
strictly positive vertex measure $\mu : V \to \mathbb{R}$, we establish:

1. The necessary volume condition $4\pi N < \mathrm{Vol}(V)$ and uniqueness for the reduced
   Bogomol'nyi equation $\Delta v = e^{v + u_0} - 1 + 4\pi N f$ when $\int_V f \, d\mu = 1$.
2. Construction of ordered upper and lower solutions $Z \le U$ in the subcritical regime
   $4\pi N < \mathrm{Vol}(V)$ via Fredholm solvability of $(\Delta - e^{u_0}) U = 4\pi N f - 1$
   and shifted Poisson solutions $\Delta Z = 4\pi N f - 4\pi N / \mathrm{Vol}(V)$.
3. The monotone iterative scheme $(\Delta - K) w_{n+1} = e^{u_0 + w_n} - K w_n + 4\pi N f - 1$
   starting at $w_0 = U$, its pointwise convergence to the unique reduced solution $W$ satisfying
   $Z \le W \le U$, and global uniqueness for the original vortex equation.
4. The sharp necessary and sufficient condition
   $\sum_{s=1}^k n_s < \mathrm{Vol}(V) / (4\pi)$ (and $|V| / (4\pi)$ for $\mu \equiv 1$) for
   existence and uniqueness of solutions to the discrete Bogomol'nyi equation, together with
   explicit subcritical, critical, and supercritical multivortex witnesses.

## Main declarations

- **Comparison principle, necessary condition, and reduced uniqueness**:
  `Papers.arxiv_2202_05039.le_of_measureLaplacian_sub_exp_ge`,
  `Papers.arxiv_2202_05039.four_pi_mul_lt_measureVol_of_isReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.lt_measureVol_div_four_pi_of_isReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.eq_of_isReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.subsingleton_isReducedBogomolnyiSol`.
- **Ordered upper and lower solutions**:
  `Papers.arxiv_2202_05039.exists_upper_lower_reducedBogomolnyi`.
- **Monotone iteration and unique reduced solution**:
  `Papers.arxiv_2202_05039.bogomolnyiIter`,
  `Papers.arxiv_2202_05039.measureLaplacian_sub_mul_bogomolnyiIter_succ`,
  `Papers.arxiv_2202_05039.bogomolnyiIter_le_upper`,
  `Papers.arxiv_2202_05039.antitone_bogomolnyiIter`,
  `Papers.arxiv_2202_05039.lower_le_bogomolnyiIter`,
  `Papers.arxiv_2202_05039.exists_tendsto_bogomolnyiIter`,
  `Papers.arxiv_2202_05039.existsUnique_isReducedBogomolnyiSol`.
- **Uniqueness and main characterization for the Bogomol'nyi equation**:
  `Papers.arxiv_2202_05039.eq_of_isBogomolnyiSol`,
  `Papers.arxiv_2202_05039.subsingleton_isBogomolnyiSol`,
  `Papers.arxiv_2202_05039.not_exists_isBogomolnyiSol_of_measureVol_le`,
  `Papers.arxiv_2202_05039.not_exists_isBogomolnyiSol_of_four_pi_mul_eq_measureVol`,
  `Papers.arxiv_2202_05039.existsUnique_isBogomolnyiSol_iff`,
  `Papers.arxiv_2202_05039.exists_isBogomolnyiSol_iff`,
  `Papers.arxiv_2202_05039.existsUnique_isBogomolnyiSol_unitMeasure_iff`,
  `Papers.arxiv_2202_05039.exists_isBogomolnyiSol_unitMeasure_iff`.
- **Concrete subcritical, critical, and supercritical witnesses**:
  `Papers.arxiv_2202_05039.cycleGraphFourWeight`,
  `Papers.arxiv_2202_05039.cycleGraphFourWeight_zero_one_and_one_two`,
  `Papers.arxiv_2202_05039.isEdgeWeight_cycleGraphFourWeight`,
  `Papers.arxiv_2202_05039.exists_multivortex_cycleGraph_four_witness`,
  `Papers.arxiv_2202_05039.existsUnique_bogomolnyi_completeGraph_fin33_unitMeasure`,
  `Papers.arxiv_2202_05039.not_exists_bogomolnyi_completeGraph_fin4_unitMeasure`,
  `Papers.arxiv_2202_05039.not_exists_bogomolnyi_completeGraph_fin4_criticalMeasure`.

## Source correspondence

Corresponds to Section 2 (main theorem statement), Section 3 (nonlinear estimates and monotone
iteration), and Section 4 of `BKMStouairxiv.tex`:
- Eq. (1) & Theorem 2.5: `Papers.arxiv_2202_05039.existsUnique_isBogomolnyiSol_iff`,
  `Papers.arxiv_2202_05039.exists_isBogomolnyiSol_iff`,
  `Papers.arxiv_2202_05039.not_exists_isBogomolnyiSol_of_measureVol_le`,
  `Papers.arxiv_2202_05039.not_exists_isBogomolnyiSol_of_four_pi_mul_eq_measureVol`.
- Lemma 3.3:
  `Papers.arxiv_2202_05039.four_pi_mul_lt_measureVol_of_isReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.lt_measureVol_div_four_pi_of_isReducedBogomolnyiSol`.
- Lemma 3.4: `Papers.arxiv_2202_05039.le_of_measureLaplacian_sub_exp_ge`,
  `Papers.arxiv_2202_05039.eq_of_isReducedBogomolnyiSol`,
  `Papers.arxiv_2202_05039.subsingleton_isReducedBogomolnyiSol`.
- Lemma 3.5: `Papers.arxiv_2202_05039.exists_upper_lower_reducedBogomolnyi`.
- Lemma 3.6: `Papers.arxiv_2202_05039.bogomolnyiIter`,
  `Papers.arxiv_2202_05039.measureLaplacian_sub_mul_bogomolnyiIter_succ`,
  `Papers.arxiv_2202_05039.bogomolnyiIter_le_upper`,
  `Papers.arxiv_2202_05039.antitone_bogomolnyiIter`,
  `Papers.arxiv_2202_05039.lower_le_bogomolnyiIter`,
  `Papers.arxiv_2202_05039.exists_tendsto_bogomolnyiIter`,
  `Papers.arxiv_2202_05039.existsUnique_isReducedBogomolnyiSol`.
- Lemma 3.7: `Papers.arxiv_2202_05039.eq_of_isBogomolnyiSol`,
  `Papers.arxiv_2202_05039.subsingleton_isBogomolnyiSol`.
- Section 4: `Papers.arxiv_2202_05039.existsUnique_isBogomolnyiSol_unitMeasure_iff`,
  `Papers.arxiv_2202_05039.exists_isBogomolnyiSol_unitMeasure_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05039
open SimpleGraph

/-! ### Semilinear Comparison Principle, Necessary Condition, and Reduced Uniqueness -/

section ComparisonAndReducedUniqueness

variable {V : Type*} [Fintype V]

/-- Discrete maximum-principle comparison for the semilinear operator $\Delta - e^{\cdot + u_0}$:
if $(\Delta (z_1 - z_2))(x) \ge e^{z_1(x) + u_0(x)} - e^{z_2(x) + u_0(x)}$ for all $x \in V$ on a
finite weighted graph, then $z_1(x) \le z_2(x)$ for all $x \in V$. -/
theorem le_of_measureLaplacian_sub_exp_ge {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) {z₁ z₂ : V → ℝ}
    (hz : ∀ x : V,
      measureLaplacian G w μ (z₁ - z₂) x ≥ Real.exp (z₁ x + u₀ x) - Real.exp (z₂ x + u₀ x)) :
    ∀ x : V, z₁ x ≤ z₂ x := by
  intro x
  obtain ⟨x₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (z₁ - z₂) ⟨x, Finset.mem_univ x⟩
  have hlap : measureLaplacian G w μ (z₁ - z₂) x₀ ≤ 0 :=
    measureLaplacian_nonpos_of_forall_le G (fun a b ↦ hw.nonneg b a) (hμ x₀)
      (fun y ↦ hmax y (Finset.mem_univ y))
  have hexp_le : Real.exp (z₁ x₀ + u₀ x₀) ≤ Real.exp (z₂ x₀ + u₀ x₀) := by
    linarith [hz x₀]
  have hx₀ : (z₁ - z₂) x₀ ≤ 0 := by
    simp only [Pi.sub_apply]
    linarith [Real.exp_le_exp.mp hexp_le]
  have hx_le : (z₁ - z₂) x ≤ 0 := (hmax x (Finset.mem_univ x)).trans hx₀
  simp only [Pi.sub_apply] at hx_le
  linarith

/-- Necessary volume condition for the reduced Bogomol'nyi equation: if $\int_V f \, d\mu = 1$ and
$\Delta v = e^{v + u_0} - 1 + 4\pi N f$ admits a solution on a nonempty finite weighted graph, then
$4\pi N < \mathrm{Vol}(V)$. -/
theorem four_pi_mul_lt_measureVol_of_isReducedBogomolnyiSol [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    {u₀ f : V → ℝ} (hf : measureIntegral μ f = 1) {N : ℝ} {v : V → ℝ}
    (hv : IsReducedBogomolnyiSol G w μ u₀ f N v) :
    4 * Real.pi * N < measureVol μ := by
  have hlap_int : measureIntegral μ (measureLaplacian G w μ v) = 0 :=
    measureIntegral_measureLaplacian_eq_zero hw hμ v
  have hrhs : measureLaplacian G w μ v =
      ((fun x ↦ Real.exp (v x + u₀ x)) - fun _ ↦ (1 : ℝ)) +
        fun x ↦ (4 * Real.pi * N) * f x := by
    ext x
    rw [(isReducedBogomolnyiSol_iff G w μ u₀ f N v).mp hv x]
    simp only [Pi.add_apply, Pi.sub_apply]
  rw [hrhs, measureIntegral_add, measureIntegral_sub, measureIntegral_const, one_mul,
    measureIntegral_const_mul, hf, mul_one] at hlap_int
  have hexp_pos : 0 < measureIntegral μ (fun x ↦ Real.exp (v x + u₀ x)) :=
    measureIntegral_pos_of_forall_pos hμ fun x ↦ Real.exp_pos (v x + u₀ x)
  linarith

/-- Equivalent normalized necessary condition $N < \mathrm{Vol}(V) / (4\pi)$ for solvability of the
reduced Bogomol'nyi equation on a nonempty finite weighted graph when $\int_V f \, d\mu = 1$. -/
theorem lt_measureVol_div_four_pi_of_isReducedBogomolnyiSol [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    {u₀ f : V → ℝ} (hf : measureIntegral μ f = 1) {N : ℝ} {v : V → ℝ}
    (hv : IsReducedBogomolnyiSol G w μ u₀ f N v) :
    N < measureVol μ / (4 * Real.pi) := by
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [lt_div_iff₀ h4pi]
  linarith [four_pi_mul_lt_measureVol_of_isReducedBogomolnyiSol hw hμ hf hv]

/-- Uniqueness of solutions to the reduced Bogomol'nyi equation
$\Delta v = e^{v + u_0} - 1 + 4\pi N f$ on a finite weighted graph. -/
theorem eq_of_isReducedBogomolnyiSol {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {u₀ f : V → ℝ} {N : ℝ} {u v : V → ℝ}
    (hu : IsReducedBogomolnyiSol G w μ u₀ f N u)
    (hv : IsReducedBogomolnyiSol G w μ u₀ f N v) :
    u = v := by
  have hcomp : ∀ z₁ z₂ : V → ℝ, IsReducedBogomolnyiSol G w μ u₀ f N z₁ →
      IsReducedBogomolnyiSol G w μ u₀ f N z₂ → ∀ x : V, z₁ x ≤ z₂ x := by
    intro z₁ z₂ hz₁ hz₂
    refine le_of_measureLaplacian_sub_exp_ge hw hμ u₀ fun x ↦ ?_
    have hsub := congrFun (measureLaplacian_sub G w μ z₁ z₂) x
    simp only [Pi.sub_apply] at hsub
    linarith [(isReducedBogomolnyiSol_iff G w μ u₀ f N z₁).mp hz₁ x,
      (isReducedBogomolnyiSol_iff G w μ u₀ f N z₂).mp hz₂ x]
  ext x
  exact le_antisymm (hcomp u v hu hv x) (hcomp v u hv hu x)

/-- The solution set of the reduced Bogomol'nyi equation on a finite weighted graph is a
subsingleton. -/
theorem subsingleton_isReducedBogomolnyiSol {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ f : V → ℝ) (N : ℝ) :
    Set.Subsingleton {v : V → ℝ | IsReducedBogomolnyiSol G w μ u₀ f N v} :=
  fun _ hu _ hv ↦ eq_of_isReducedBogomolnyiSol hw hμ hu hv

end ComparisonAndReducedUniqueness

/-! ### Ordered Upper and Lower Solutions for the Reduced Equation -/

section UpperLowerSolutions

variable {V : Type*} [Fintype V]

/-- Existence of ordered upper and lower solutions $Z \le U$ for the reduced Bogomol'nyi equation
on a connected finite weighted graph under the subcritical volume condition
$4\pi N < \mathrm{Vol}(V)$ with $\int_V f \, d\mu = 1$. -/
theorem exists_upper_lower_reducedBogomolnyi {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    (u₀ : V → ℝ) {f : V → ℝ} (hf : measureIntegral μ f = 1) {N : ℝ}
    (hN : 4 * Real.pi * N < measureVol μ) :
    ∃ U Z : V → ℝ, (∀ x : V, Z x ≤ U x) ∧
      (∀ x : V,
        measureLaplacian G w μ U x - Real.exp (U x + u₀ x) - (4 * Real.pi * N * f x - 1) ≤ 0) ∧
      (∀ x : V,
        measureLaplacian G w μ Z x - Real.exp (Z x + u₀ x) - (4 * Real.pi * N * f x - 1) ≥ 0) := by
  have hne : Nonempty V := hG.nonempty
  have hvol_pos : 0 < measureVol μ := measureVol_pos hμ
  obtain ⟨U, hU_eq⟩ :=
    exists_measureLaplacian_sub_exp_mul_eq hw hμ u₀ (fun x ↦ 4 * Real.pi * N * f x - 1)
  have hU_upper : ∀ x : V,
      measureLaplacian G w μ U x - Real.exp (U x + u₀ x) - (4 * Real.pi * N * f x - 1) ≤ 0 := by
    intro x
    have hle_exp : U x ≤ Real.exp (U x) := by linarith [Real.add_one_le_exp (U x)]
    have hmul : Real.exp (u₀ x) * U x ≤ Real.exp (U x + u₀ x) := by
      rw [Real.exp_add, mul_comm (Real.exp (U x))]
      exact mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos (u₀ x)).le
    linarith [hU_eq x]
  let g : V → ℝ := fun x ↦ 4 * Real.pi * N * f x - 4 * Real.pi * N / measureVol μ
  have hg_int : measureIntegral μ g = 0 := by
    have hg_split : g = (fun x ↦ (4 * Real.pi * N) * f x) -
        fun _ ↦ 4 * Real.pi * N / measureVol μ := rfl
    rw [hg_split, measureIntegral_sub, measureIntegral_const_mul, measureIntegral_const, hf,
      mul_one, div_mul_cancel₀ _ hvol_pos.ne', sub_self]
  obtain ⟨Z₀, hZ₀_eq⟩ := (exists_measureLaplacian_eq_iff hG hw hμ g).mpr hg_int
  have harg_pos : 0 < 1 - 4 * Real.pi * N / measureVol μ := by
    have hdiv_lt : 4 * Real.pi * N / measureVol μ < 1 := (div_lt_one hvol_pos).mpr hN
    linarith
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun y ↦ Z₀ y + u₀ y)
  let c : ℝ := M - Real.log (1 - 4 * Real.pi * N / measureVol μ)
  let Z : V → ℝ := fun x ↦ Z₀ x - c
  have hZ_lower : ∀ x : V,
      measureLaplacian G w μ Z x - Real.exp (Z x + u₀ x) - (4 * Real.pi * N * f x - 1) ≥ 0 := by
    intro x
    have hlapZ : measureLaplacian G w μ Z x =
        4 * Real.pi * N * f x - 4 * Real.pi * N / measureVol μ := by
      rw [congrFun (measureLaplacian_sub_const G w μ Z₀ c) x, hZ₀_eq x]
    have hxM : Z₀ x + u₀ x ≤ M := Finset.le_sup' (fun y ↦ Z₀ y + u₀ y) (Finset.mem_univ x)
    have hZ_le_log : Z x + u₀ x ≤ Real.log (1 - 4 * Real.pi * N / measureVol μ) := by
      dsimp only [Z, c]
      linarith
    have hexpZ : Real.exp (Z x + u₀ x) ≤ 1 - 4 * Real.pi * N / measureVol μ :=
      (Real.exp_le_exp.mpr hZ_le_log).trans_eq (Real.exp_log harg_pos)
    linarith [hlapZ, hexpZ]
  have hZU : ∀ x : V, Z x ≤ U x := by
    refine le_of_measureLaplacian_sub_exp_ge hw hμ u₀ fun x ↦ ?_
    have hsub := congrFun (measureLaplacian_sub G w μ Z U) x
    simp only [Pi.sub_apply] at hsub
    linarith [hU_upper x, hZ_lower x]
  exact ⟨U, Z, hZU, hU_upper, hZ_lower⟩

end UpperLowerSolutions

/-! ### Monotone Iterative Scheme and Solvability of the Reduced Equation -/

section MonotoneIteration

variable {V : Type*}

/-- The monotone-iteration sequence $\{w_n\}_{n \in \mathbb{N}}$ starting at $w_0 = U$ and solving
$(\Delta - K) w_{n+1} = e^{u_0 + w_n} - K w_n + 4\pi N f - 1$ on a finite weighted graph for
$K > 0$. -/
noncomputable def bogomolnyiIter (G : SimpleGraph V) [Fintype V] {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ f : V → ℝ) (N : ℝ) {K : ℝ} (hK : 0 < K)
    (U : V → ℝ) : ℕ → (V → ℝ)
  | 0 => U
  | n + 1 =>
    (shiftedLaplacianLinearEquiv G hw hμ hK).symm fun x ↦
      Real.exp (u₀ x + bogomolnyiIter G hw hμ u₀ f N hK U n x) -
        K * bogomolnyiIter G hw hμ u₀ f N hK U n x + 4 * Real.pi * N * f x - 1

section MonotoneIterationLemmas

variable [Fintype V]

@[simp, grind =]
lemma bogomolnyiIter_zero (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ f : V → ℝ) (N : ℝ) {K : ℝ} (hK : 0 < K)
    (U : V → ℝ) :
    bogomolnyiIter G hw hμ u₀ f N hK U 0 = U := rfl

lemma bogomolnyiIter_succ (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ f : V → ℝ) (N : ℝ) {K : ℝ} (hK : 0 < K)
    (U : V → ℝ) (n : ℕ) :
    bogomolnyiIter G hw hμ u₀ f N hK U (n + 1) =
      (shiftedLaplacianLinearEquiv G hw hμ hK).symm fun x ↦
        Real.exp (u₀ x + bogomolnyiIter G hw hμ u₀ f N hK U n x) -
          K * bogomolnyiIter G hw hμ u₀ f N hK U n x + 4 * Real.pi * N * f x - 1 := rfl

/-- Pointwise shifted-Laplacian equation
$(\Delta - K) w_{n+1}(x) = e^{u_0(x) + w_n(x)} - K w_n(x) + 4\pi N f(x) - 1$ satisfied by
`Papers.arxiv_2202_05039.bogomolnyiIter`. -/
@[simp, grind =]
theorem measureLaplacian_sub_mul_bogomolnyiIter_succ (G : SimpleGraph V) {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ f : V → ℝ) (N : ℝ) {K : ℝ}
    (hK : 0 < K) (U : V → ℝ) (n : ℕ) (x : V) :
    measureLaplacian G w μ (bogomolnyiIter G hw hμ u₀ f N hK U (n + 1)) x -
        K * bogomolnyiIter G hw hμ u₀ f N hK U (n + 1) x =
      Real.exp (u₀ x + bogomolnyiIter G hw hμ u₀ f N hK U n x) -
        K * bogomolnyiIter G hw hμ u₀ f N hK U n x + 4 * Real.pi * N * f x - 1 := by
  rw [bogomolnyiIter_succ, measureLaplacian_sub_mul_shiftedLaplacianLinearEquiv_symm G hw hμ hK]

private lemma exp_add_sub_exp_add_le_mul_sub {u₀ a b K : ℝ} (hab : a ≤ b)
    (hbK : Real.exp (u₀ + b) ≤ K) :
    Real.exp (u₀ + b) - Real.exp (u₀ + a) ≤ K * (b - a) := by
  have hsplit : Real.exp (u₀ + a) = Real.exp (u₀ + b) * Real.exp (a - b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp : 1 - Real.exp (a - b) ≤ b - a := by
    linarith [Real.add_one_le_exp (a - b)]
  calc Real.exp (u₀ + b) - Real.exp (u₀ + a)
      = Real.exp (u₀ + b) * (1 - Real.exp (a - b)) := by rw [hsplit]; ring
    _ ≤ Real.exp (u₀ + b) * (b - a) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos (u₀ + b)).le
    _ ≤ K * (b - a) := mul_le_mul_of_nonneg_right hbK (sub_nonneg.mpr hab)

private lemma measureLaplacian_sub_mul_sub_apply {G : SimpleGraph V} (w : V → V → ℝ)
    (μ : V → ℝ) (K : ℝ) (u₁ u₂ : V → ℝ) (x : V) :
    measureLaplacian G w μ (u₁ - u₂) x - K * (u₁ - u₂) x =
      (measureLaplacian G w μ u₁ x - K * u₁ x) -
        (measureLaplacian G w μ u₂ x - K * u₂ x) := by
  have hlap := congrFun (measureLaplacian_sub G w μ u₁ u₂) x
  simp only [Pi.sub_apply] at hlap ⊢
  linarith

/-- Upper bound $w_n(x) \le U(x)$ for all $n \in \mathbb{N}$ and $x \in V$ when $U$ is an upper
solution and $e^{u_0 + U} \le K$. -/
theorem bogomolnyiIter_le_upper {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {u₀ f : V → ℝ} {N K : ℝ} (hK : 0 < K)
    {U : V → ℝ}
    (hU : ∀ x : V,
      measureLaplacian G w μ U x - Real.exp (U x + u₀ x) - (4 * Real.pi * N * f x - 1) ≤ 0)
    (hKU : ∀ x : V, Real.exp (u₀ x + U x) ≤ K) :
    ∀ (n : ℕ) (x : V), bogomolnyiIter G hw hμ u₀ f N hK U n x ≤ U x
  | 0, x => by rw [bogomolnyiIter_zero]
  | n + 1, x => by
    have ihn := bogomolnyiIter_le_upper hw hμ hK hU hKU n
    have hdiff : ∀ y : V,
        (bogomolnyiIter G hw hμ u₀ f N hK U (n + 1) - U) y ≤ 0 := by
      refine nonpos_of_measureLaplacian_sub_mul_nonneg hw hμ hK fun y ↦ ?_
      rw [measureLaplacian_sub_mul_sub_apply, measureLaplacian_sub_mul_bogomolnyiIter_succ]
      have hUy : measureLaplacian G w μ U y ≤
          Real.exp (u₀ y + U y) + 4 * Real.pi * N * f y - 1 := by
        rw [add_comm (u₀ y) (U y)]
        linarith [hU y]
      have hlip := exp_add_sub_exp_add_le_mul_sub (ihn y) (hKU y)
      linarith
    have hx := hdiff x
    simp only [Pi.sub_apply] at hx
    linarith

/-- Monotone decreasing property $w_n(x) \le w_m(x)$ for $m \le n$ of
`Papers.arxiv_2202_05039.bogomolnyiIter` when $U$ is an upper solution and $e^{u_0 + U} \le K$. -/
theorem antitone_bogomolnyiIter {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {u₀ f : V → ℝ} {N K : ℝ} (hK : 0 < K)
    {U : V → ℝ}
    (hU : ∀ x : V,
      measureLaplacian G w μ U x - Real.exp (U x + u₀ x) - (4 * Real.pi * N * f x - 1) ≤ 0)
    (hKU : ∀ x : V, Real.exp (u₀ x + U x) ≤ K) :
    Antitone (bogomolnyiIter G hw hμ u₀ f N hK U) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  induction n with
  | zero =>
    intro x
    rw [bogomolnyiIter_zero]
    exact bogomolnyiIter_le_upper hw hμ hK hU hKU 1 x
  | succ n ihn =>
    intro x
    have hdiff : ∀ y : V,
        (bogomolnyiIter G hw hμ u₀ f N hK U (n + 2) -
          bogomolnyiIter G hw hμ u₀ f N hK U (n + 1)) y ≤ 0 := by
      refine nonpos_of_measureLaplacian_sub_mul_nonneg hw hμ hK fun y ↦ ?_
      rw [measureLaplacian_sub_mul_sub_apply,
        measureLaplacian_sub_mul_bogomolnyiIter_succ,
        measureLaplacian_sub_mul_bogomolnyiIter_succ]
      have hwnU : bogomolnyiIter G hw hμ u₀ f N hK U n y ≤ U y :=
        bogomolnyiIter_le_upper hw hμ hK hU hKU n y
      have hwnK : Real.exp (u₀ y + bogomolnyiIter G hw hμ u₀ f N hK U n y) ≤ K :=
        (Real.exp_le_exp.mpr (by linarith)).trans (hKU y)
      have hlip := exp_add_sub_exp_add_le_mul_sub (ihn y) hwnK
      linarith
    have hx := hdiff x
    simp only [Pi.sub_apply] at hx
    linarith

/-- Lower bound $Z(x) \le w_n(x)$ for all $n \in \mathbb{N}$ and $x \in V$ when $Z \le U$ are
ordered lower and upper solutions and $e^{u_0 + U} \le K$. -/
theorem lower_le_bogomolnyiIter {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {u₀ f : V → ℝ} {N K : ℝ} (hK : 0 < K)
    {U Z : V → ℝ} (hZU : ∀ x : V, Z x ≤ U x)
    (hU : ∀ x : V,
      measureLaplacian G w μ U x - Real.exp (U x + u₀ x) - (4 * Real.pi * N * f x - 1) ≤ 0)
    (hZ : ∀ x : V,
      measureLaplacian G w μ Z x - Real.exp (Z x + u₀ x) - (4 * Real.pi * N * f x - 1) ≥ 0)
    (hKU : ∀ x : V, Real.exp (u₀ x + U x) ≤ K) :
    ∀ (n : ℕ) (x : V), Z x ≤ bogomolnyiIter G hw hμ u₀ f N hK U n x
  | 0, x => by
    rw [bogomolnyiIter_zero]
    exact hZU x
  | n + 1, x => by
    have ihn := lower_le_bogomolnyiIter hw hμ hK hZU hU hZ hKU n
    have hdiff : ∀ y : V,
        (Z - bogomolnyiIter G hw hμ u₀ f N hK U (n + 1)) y ≤ 0 := by
      refine nonpos_of_measureLaplacian_sub_mul_nonneg hw hμ hK fun y ↦ ?_
      rw [measureLaplacian_sub_mul_sub_apply, measureLaplacian_sub_mul_bogomolnyiIter_succ]
      have hZy : measureLaplacian G w μ Z y ≥
          Real.exp (u₀ y + Z y) + 4 * Real.pi * N * f y - 1 := by
        rw [add_comm (u₀ y) (Z y)]
        linarith [hZ y]
      have hwnU : bogomolnyiIter G hw hμ u₀ f N hK U n y ≤ U y :=
        bogomolnyiIter_le_upper hw hμ hK hU hKU n y
      have hwnK : Real.exp (u₀ y + bogomolnyiIter G hw hμ u₀ f N hK U n y) ≤ K :=
        (Real.exp_le_exp.mpr (by linarith)).trans (hKU y)
      have hlip := exp_add_sub_exp_add_le_mul_sub (ihn y) hwnK
      linarith
    have hx := hdiff x
    simp only [Pi.sub_apply] at hx
    linarith

/-- Pointwise convergence of `Papers.arxiv_2202_05039.bogomolnyiIter` to a solution $W$ of the
reduced Bogomol'nyi equation satisfying $Z \le W \le U$ on $V$. -/
theorem exists_tendsto_bogomolnyiIter {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {u₀ f : V → ℝ} {N K : ℝ} (hK : 0 < K)
    {U Z : V → ℝ} (hZU : ∀ x : V, Z x ≤ U x)
    (hU : ∀ x : V,
      measureLaplacian G w μ U x - Real.exp (U x + u₀ x) - (4 * Real.pi * N * f x - 1) ≤ 0)
    (hZ : ∀ x : V,
      measureLaplacian G w μ Z x - Real.exp (Z x + u₀ x) - (4 * Real.pi * N * f x - 1) ≥ 0)
    (hKU : ∀ x : V, Real.exp (u₀ x + U x) ≤ K) :
    ∃ W : V → ℝ,
      (∀ x : V,
        Filter.Tendsto (fun n ↦ bogomolnyiIter G hw hμ u₀ f N hK U n x)
          Filter.atTop (nhds (W x))) ∧
      (∀ x : V, Z x ≤ W x ∧ W x ≤ U x) ∧
      IsReducedBogomolnyiSol G w μ u₀ f N W := by
  let seq := bogomolnyiIter G hw hμ u₀ f N hK U
  have hanti_seq : Antitone seq := antitone_bogomolnyiIter hw hμ hK hU hKU
  have hlow : ∀ n x, Z x ≤ seq n x := lower_le_bogomolnyiIter hw hμ hK hZU hU hZ hKU
  have hbdd : ∀ x : V, BddBelow (Set.range fun n ↦ seq n x) := fun x ↦
    ⟨Z x, by rintro _ ⟨n, rfl⟩; exact hlow n x⟩
  let W : V → ℝ := fun x ↦ ⨅ n : ℕ, seq n x
  have htend : ∀ x : V, Filter.Tendsto (fun n ↦ seq n x) Filter.atTop (nhds (W x)) :=
    fun x ↦ tendsto_atTop_ciInf (fun m n hmn ↦ hanti_seq hmn x) (hbdd x)
  have hbounds : ∀ x : V, Z x ≤ W x ∧ W x ≤ U x := fun x ↦
    ⟨le_ciInf fun n ↦ hlow n x,
      (ciInf_le (hbdd x) 0).trans_eq (congrFun (bogomolnyiIter_zero G hw hμ u₀ f N hK U) x)⟩
  have hsol : IsReducedBogomolnyiSol G w μ u₀ f N W := by
    rw [isReducedBogomolnyiSol_iff]
    have htend_succ : Filter.Tendsto (fun n ↦ seq (n + 1)) Filter.atTop (nhds W) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_pi_nhds.mpr htend)
    intro x
    have hlhs_tend : Filter.Tendsto
        (fun n ↦ measureLaplacian G w μ (seq (n + 1)) x - K * seq (n + 1) x)
        Filter.atTop (nhds (measureLaplacian G w μ W x - K * W x)) :=
      (((continuous_apply x).comp
        (shiftedLaplacianLinearMap G w μ K).continuous_of_finiteDimensional).tendsto W).comp
        htend_succ
    have hrhs_tend : Filter.Tendsto
        (fun n ↦ Real.exp (u₀ x + seq n x) - K * seq n x + 4 * Real.pi * N * f x - 1)
        Filter.atTop (nhds (Real.exp (u₀ x + W x) - K * W x + 4 * Real.pi * N * f x - 1)) := by
      have hexp_tend : Filter.Tendsto (fun n ↦ Real.exp (u₀ x + seq n x))
          Filter.atTop (nhds (Real.exp (u₀ x + W x))) :=
        (Real.continuous_exp.tendsto (u₀ x + W x)).comp (tendsto_const_nhds.add (htend x))
      exact ((hexp_tend.sub (Filter.Tendsto.const_mul K (htend x))).add tendsto_const_nhds).sub
        tendsto_const_nhds
    have heq_seq :
        (fun n ↦ measureLaplacian G w μ (seq (n + 1)) x - K * seq (n + 1) x) =
          fun n ↦ Real.exp (u₀ x + seq n x) - K * seq n x + 4 * Real.pi * N * f x - 1 :=
      funext fun n ↦ measureLaplacian_sub_mul_bogomolnyiIter_succ G hw hμ u₀ f N hK U n x
    have hlim_eq : measureLaplacian G w μ W x - K * W x =
        Real.exp (u₀ x + W x) - K * W x + 4 * Real.pi * N * f x - 1 :=
      tendsto_nhds_unique (heq_seq ▸ hlhs_tend) hrhs_tend
    rw [add_comm (W x) (u₀ x)]
    linarith
  exact ⟨W, htend, hbounds, hsol⟩

/-- Existence and uniqueness of a solution $W : V \to \mathbb{R}$ to the reduced Bogomol'nyi
equation $\Delta W = e^{W + u_0} - 1 + 4\pi N f$ on a connected finite weighted graph whenever
$\int_V f \, d\mu = 1$ and $N < \mathrm{Vol}(V) / (4\pi)$. -/
theorem existsUnique_isReducedBogomolnyiSol {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    (u₀ : V → ℝ) {f : V → ℝ} (hf : measureIntegral μ f = 1) {N : ℝ}
    (hN : N < measureVol μ / (4 * Real.pi)) :
    ∃! W : V → ℝ, IsReducedBogomolnyiSol G w μ u₀ f N W := by
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hN_mul : 4 * Real.pi * N < measureVol μ := by
    linarith [(lt_div_iff₀ h4pi).mp hN]
  obtain ⟨U, Z, hZU, hU, hZ⟩ := exists_upper_lower_reducedBogomolnyi hG hw hμ u₀ hf hN_mul
  let K : ℝ := 1 + ∑ y : V, Real.exp (u₀ y + U y)
  have hK : 0 < K := by
    have hsum_nonneg : 0 ≤ ∑ y : V, Real.exp (u₀ y + U y) :=
      Finset.sum_nonneg fun y _ ↦ (Real.exp_pos (u₀ y + U y)).le
    linarith
  have hKU : ∀ x : V, Real.exp (u₀ x + U x) ≤ K := fun x ↦ by
    have hle_sum : Real.exp (u₀ x + U x) ≤ ∑ y : V, Real.exp (u₀ y + U y) :=
      Finset.single_le_sum (fun y _ ↦ (Real.exp_pos (u₀ y + U y)).le) (Finset.mem_univ x)
    dsimp only [K]
    linarith
  obtain ⟨W, _, _, hW_sol⟩ := exists_tendsto_bogomolnyiIter hw hμ hK hZU hU hZ hKU
  exact ⟨W, hW_sol, fun W' hW' ↦ eq_of_isReducedBogomolnyiSol hw hμ hW' hW_sol⟩

end MonotoneIterationLemmas

end MonotoneIteration

/-! ### Uniqueness and Necessary and Sufficient Condition for the Bogomol'nyi Equation -/

section MainTheorem

variable {V : Type*} [Fintype V]

/-- Uniqueness of solutions to the discrete Bogomol'nyi vortex equation
$\Delta u = e^u - 1 + 4\pi \sum_{s=1}^k n_s \delta_{z_s}$ on a finite weighted graph. -/
theorem eq_of_isBogomolnyiSol {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {k : ℕ} {z : Fin k → V} {n : Fin k → ℕ}
    {u v : V → ℝ} (hu : IsBogomolnyiSol G w μ z n u) (hv : IsBogomolnyiSol G w μ z n v) :
    u = v := by
  have hcomp : ∀ u₁ u₂ : V → ℝ, IsBogomolnyiSol G w μ z n u₁ →
      IsBogomolnyiSol G w μ z n u₂ → ∀ x : V, u₁ x ≤ u₂ x := by
    intro u₁ u₂ hu₁ hu₂
    refine le_of_measureLaplacian_sub_exp_ge hw hμ 0 fun x ↦ ?_
    have hsub := congrFun (measureLaplacian_sub G w μ u₁ u₂) x
    simp only [Pi.sub_apply, Pi.zero_apply, add_zero] at hsub ⊢
    linarith [(isBogomolnyiSol_iff G w μ z n u₁).mp hu₁ x,
      (isBogomolnyiSol_iff G w μ z n u₂).mp hu₂ x]
  ext x
  exact le_antisymm (hcomp u v hu hv x) (hcomp v u hv hu x)

/-- The solution set of the discrete Bogomol'nyi vortex equation on a finite weighted graph is a
subsingleton. -/
theorem subsingleton_isBogomolnyiSol {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) :
    Set.Subsingleton {u : V → ℝ | IsBogomolnyiSol G w μ z n u} :=
  fun _ hu _ hv ↦ eq_of_isBogomolnyiSol hw hμ hu hv

/-- Critical and supercritical non-existence for the Bogomol'nyi equation: if
$\mathrm{Vol}(V) \le 4\pi \sum_{s=1}^k n_s$ on a nonempty finite weighted graph, then no solution
exists. -/
theorem not_exists_isBogomolnyiSol_of_measureVol_le [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    {k : ℕ} {z : Fin k → V} {n : Fin k → ℕ}
    (hN : measureVol μ ≤ 4 * Real.pi * ∑ s : Fin k, (n s : ℝ)) :
    ¬ ∃ u : V → ℝ, IsBogomolnyiSol G w μ z n u := by
  rintro ⟨u, hu⟩
  have hlap_int : measureIntegral μ (measureLaplacian G w μ u) = 0 :=
    measureIntegral_measureLaplacian_eq_zero hw hμ u
  have hrhs : measureLaplacian G w μ u =
      ((fun x ↦ Real.exp (u x)) - fun _ ↦ (1 : ℝ)) + vortexSource μ z n := by
    ext x
    rw [(isBogomolnyiSol_iff G w μ z n u).mp hu x]
    simp only [Pi.add_apply, Pi.sub_apply]
  rw [hrhs, measureIntegral_add, measureIntegral_sub, measureIntegral_const, one_mul,
    measureIntegral_vortexSource hμ z n] at hlap_int
  have hexp_pos : 0 < measureIntegral μ (fun x ↦ Real.exp (u x)) :=
    measureIntegral_pos_of_forall_pos hμ fun x ↦ Real.exp_pos (u x)
  linarith

/-- Boundary-equality non-existence for the Bogomol'nyi equation: at the critical threshold
$4\pi \sum_{s=1}^k n_s = \mathrm{Vol}(V)$ on a nonempty finite weighted graph, no solution
exists. -/
theorem not_exists_isBogomolnyiSol_of_four_pi_mul_eq_measureVol [Nonempty V] {G : SimpleGraph V}
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    {k : ℕ} {z : Fin k → V} {n : Fin k → ℕ}
    (hN : 4 * Real.pi * (∑ s : Fin k, (n s : ℝ)) = measureVol μ) :
    ¬ ∃ u : V → ℝ, IsBogomolnyiSol G w μ z n u :=
  not_exists_isBogomolnyiSol_of_measureVol_le hw hμ hN.symm.le

/-- Main characterization for the discrete Bogomol'nyi vortex equation on a connected finite
weighted graph: $\Delta u = e^u - 1 + 4\pi \sum_{s=1}^k n_s \delta_{z_s}$ admits a unique solution
if and only if $\sum_{s=1}^k n_s < \mathrm{Vol}(V) / (4\pi)$. -/
theorem existsUnique_isBogomolnyiSol_iff {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) :
    (∃! u : V → ℝ, IsBogomolnyiSol G w μ z n u) ↔
      (∑ s : Fin k, (n s : ℝ)) < measureVol μ / (4 * Real.pi) := by
  have hne : Nonempty V := hG.nonempty
  have hvol_pos : 0 < measureVol μ := measureVol_pos hμ
  let f : V → ℝ := fun _ ↦ 1 / measureVol μ
  have hf : measureIntegral μ f = 1 := by
    dsimp only [f]
    rw [measureIntegral_const, one_div_mul_cancel hvol_pos.ne']
  obtain ⟨u₀, hu₀⟩ := exists_poissonBackground hG hw hμ hf z n
  refine ⟨fun ⟨u, hu, _⟩ ↦ ?_, fun hN ↦ ?_⟩
  · have hv : IsReducedBogomolnyiSol G w μ u₀ f (∑ s : Fin k, (n s : ℝ)) (u - u₀) :=
      (isBogomolnyiSol_iff_isReducedBogomolnyiSol G w μ z n u₀ f u hu₀).mp hu
    exact lt_measureVol_div_four_pi_of_isReducedBogomolnyiSol hw hμ hf hv
  · obtain ⟨W, hW, _⟩ := existsUnique_isReducedBogomolnyiSol hG hw hμ u₀ hf hN
    have hu : IsBogomolnyiSol G w μ z n (W + u₀) := by
      rw [isBogomolnyiSol_iff_isReducedBogomolnyiSol G w μ z n u₀ f (W + u₀) hu₀,
        add_sub_cancel_right]
      exact hW
    exact ⟨W + u₀, hu, fun u' hu' ↦ eq_of_isBogomolnyiSol hw hμ hu' hu⟩

/-- Existence characterization for the discrete Bogomol'nyi vortex equation on a connected finite
weighted graph: $\Delta u = e^u - 1 + 4\pi \sum_{s=1}^k n_s \delta_{z_s}$ admits a solution if and
only if $\sum_{s=1}^k n_s < \mathrm{Vol}(V) / (4\pi)$. -/
theorem exists_isBogomolnyiSol_iff {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) :
    (∃ u : V → ℝ, IsBogomolnyiSol G w μ z n u) ↔
      (∑ s : Fin k, (n s : ℝ)) < measureVol μ / (4 * Real.pi) := by
  rw [← existsUnique_isBogomolnyiSol_iff hG hw hμ z n]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu, fun v hv ↦ eq_of_isBogomolnyiSol hw hμ hv hu⟩,
    ExistsUnique.exists⟩

/-- Unit-measure specialization ($\mu \equiv 1$): on a connected finite weighted graph, the
Bogomol'nyi equation admits a unique solution if and only if
$\sum_{s=1}^k n_s < |V| / (4\pi)$. -/
theorem existsUnique_isBogomolnyiSol_unitMeasure_iff {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) :
    (∃! u : V → ℝ, IsBogomolnyiSol G w (fun _ ↦ 1) z n u) ↔
      (∑ s : Fin k, (n s : ℝ)) < (Fintype.card V : ℝ) / (4 * Real.pi) := by
  rw [existsUnique_isBogomolnyiSol_iff hG hw (fun _ ↦ zero_lt_one) z n, measureVol_const_one]

/-- Unit-measure existence characterization ($\mu \equiv 1$): on a connected finite weighted graph,
the Bogomol'nyi equation admits a solution if and only if
$\sum_{s=1}^k n_s < |V| / (4\pi)$. -/
theorem exists_isBogomolnyiSol_unitMeasure_iff {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : IsEdgeWeight G w) {k : ℕ} (z : Fin k → V) (n : Fin k → ℕ) :
    (∃ u : V → ℝ, IsBogomolnyiSol G w (fun _ ↦ 1) z n u) ↔
      (∑ s : Fin k, (n s : ℝ)) < (Fintype.card V : ℝ) / (4 * Real.pi) := by
  rw [exists_isBogomolnyiSol_iff hG hw (fun _ ↦ zero_lt_one) z n, measureVol_const_one]

end MainTheorem

/-! ### Concrete Subcritical, Critical, and Supercritical Multivortex Witnesses -/

section ConcreteWitnesses

/-- Non-constant symmetric edge weight on the $4$-cycle $C_4$, assigning weight $2$ to the edge
$\{0, 1\}$ and weight $1$ to the remaining three edges $\{1, 2\}$, $\{2, 3\}$, and $\{3, 0\}$. -/
def cycleGraphFourWeight (x y : Fin 4) : ℝ :=
  if (cycleGraph 4).Adj x y then
    if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 2 else 1
  else 0

lemma cycleGraphFourWeight_def (x y : Fin 4) :
    cycleGraphFourWeight x y =
      if (cycleGraph 4).Adj x y then
        if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 2 else 1
      else 0 := rfl

/-- `Papers.arxiv_2202_05039.cycleGraphFourWeight` assigns distinct positive weights $2$ and $1$ to
the adjacent edges $\{0, 1\}$ and $\{1, 2\}$ of `cycleGraph 4`. -/
theorem cycleGraphFourWeight_zero_one_and_one_two :
    cycleGraphFourWeight 0 1 = 2 ∧ cycleGraphFourWeight 1 2 = 1 := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  rw [cycleGraphFourWeight_def, cycleGraphFourWeight_def]
  simp [h01, h12]

/-- `Papers.arxiv_2202_05039.cycleGraphFourWeight` is a compatible non-constant edge weight on
`cycleGraph 4`. -/
theorem isEdgeWeight_cycleGraphFourWeight :
    IsEdgeWeight (cycleGraph 4) cycleGraphFourWeight := by
  rw [isEdgeWeight_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [cycleGraphFourWeight_def]
    split_ifs <;> norm_num
  · rw [cycleGraphFourWeight_def, cycleGraphFourWeight_def]
    by_cases hadj : (cycleGraph 4).Adj x y
    · have hadj' : (cycleGraph 4).Adj y x := hadj.symm
      simp only [hadj, hadj', ↓reduceIte]
      by_cases he : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
      · have he' : (y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 0) := by tauto
        simp [he, he']
      · have he' : ¬ ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 0)) := by tauto
        simp [he, he']
    · have hadj' : ¬ (cycleGraph 4).Adj y x := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  · rw [cycleGraphFourWeight_def]
    by_cases hadj : (cycleGraph 4).Adj x y
    · simp only [hadj, iff_true]
      split_ifs <;> norm_num
    · simp [hadj]

/-- Joint subcritical non-vacuity witness on $C_4$ with non-constant edge weight
`cycleGraphFourWeight`, non-constant positive vertex measure $\mu = (12, 13, 14, 15)$ of total
volume $54 > 12\pi$, two distinct vortex vertices $z = (0, 2)$, and positive multiplicities
$n = (1, 2)$ ($N = 3$). -/
theorem exists_multivortex_cycleGraph_four_witness :
    (cycleGraph 4).Connected ∧
      IsEdgeWeight (cycleGraph 4) cycleGraphFourWeight ∧
      (∀ x : Fin 4, 0 < (![12, 13, 14, 15] : Fin 4 → ℝ) x) ∧
      Function.Injective (![0, 2] : Fin 2 → Fin 4) ∧
      (∀ s : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) s) ∧
      ∃! u : Fin 4 → ℝ,
        IsBogomolnyiSol (cycleGraph 4) cycleGraphFourWeight ![12, 13, 14, 15]
          ![0, 2] ![1, 2] u := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hw : IsEdgeWeight (cycleGraph 4) cycleGraphFourWeight := isEdgeWeight_cycleGraphFourWeight
  have hμ : ∀ x : Fin 4, 0 < (![12, 13, 14, 15] : Fin 4 → ℝ) x := by
    intro x
    fin_cases x <;> norm_num
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 4) := by decide
  have hn_pos : ∀ s : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) s := by decide
  refine ⟨hconn, hw, hμ, hinj, hn_pos, ?_⟩
  rw [existsUnique_isBogomolnyiSol_iff hconn hw hμ ![0, 2] ![1, 2]]
  rw [Fin.sum_univ_two, measureVol_def, Fin.sum_univ_four]
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [lt_div_iff₀ h4pi]
  norm_num
  linarith [Real.pi_lt_four]

/-- Subcritical unit-measure multivortex witness on $K_{33}$ with unit edge weights, unit vertex
measure, two distinct vertices $z = (0, 1)$, and multiplicities $n = (1, 1)$ ($N = 2 < 33 / (4\pi)$
since $8\pi < 32 < 33$). -/
theorem existsUnique_bogomolnyi_completeGraph_fin33_unitMeasure :
    ∃! u : Fin 33 → ℝ,
      IsBogomolnyiSol (completeGraph (Fin 33))
        (WeightedGraph.simpleGraphWeight (completeGraph (Fin 33)))
        (fun _ ↦ 1) ![0, 1] ![1, 1] u := by
  rw [existsUnique_isBogomolnyiSol_unitMeasure_iff connected_top
    (isEdgeWeight_simpleGraphWeight (completeGraph (Fin 33))) ![0, 1] ![1, 1]]
  rw [Fin.sum_univ_two, Fintype.card_fin]
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [lt_div_iff₀ h4pi]
  norm_num
  linarith [Real.pi_lt_four]

/-- Supercritical non-existence witness on $K_4$ with unit edge weights, unit vertex measure
($|V| = 4 < 4\pi$), single vortex $z = (0)$, and multiplicity $n = (1)$. -/
theorem not_exists_bogomolnyi_completeGraph_fin4_unitMeasure :
    ¬ ∃ u : Fin 4 → ℝ,
      IsBogomolnyiSol (completeGraph (Fin 4))
        (WeightedGraph.simpleGraphWeight (completeGraph (Fin 4))) (fun _ ↦ 1) ![0] ![1] u := by
  rw [exists_isBogomolnyiSol_unitMeasure_iff connected_top
    (isEdgeWeight_simpleGraphWeight (completeGraph (Fin 4))) ![0] ![1]]
  rw [Fin.sum_univ_one, Fintype.card_fin]
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [lt_div_iff₀ h4pi]
  norm_num
  linarith [Real.pi_gt_three]

/-- Critical boundary-equality non-existence witness on $K_4$ with constant vertex measure
$\mu \equiv \pi$, where $4\pi = \mathrm{Vol}(V)$ and no solution to the single-vortex Bogomol'nyi
equation with multiplicity $1$ exists. -/
theorem not_exists_bogomolnyi_completeGraph_fin4_criticalMeasure :
    4 * Real.pi = measureVol (fun _ : Fin 4 ↦ Real.pi) ∧
      ¬ ∃ u : Fin 4 → ℝ,
        IsBogomolnyiSol (completeGraph (Fin 4))
          (WeightedGraph.simpleGraphWeight (completeGraph (Fin 4)))
          (fun _ ↦ Real.pi) ![0] ![1] u := by
  have hvol : 4 * Real.pi = measureVol (fun _ : Fin 4 ↦ Real.pi) := by
    rw [measureVol_def, Fin.sum_univ_four]
    ring
  refine ⟨hvol, ?_⟩
  refine not_exists_isBogomolnyiSol_of_four_pi_mul_eq_measureVol
    (isEdgeWeight_simpleGraphWeight (completeGraph (Fin 4))) (fun _ ↦ Real.pi_pos) ?_
  rw [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, mul_one, hvol]

end ConcreteWitnesses

end Papers.arxiv_2202_05039
