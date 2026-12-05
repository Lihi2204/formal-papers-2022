/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Alireza Aghasi, Themistoklis Charalambous, "Distributed Constraint-Coupled Optimization
   over Lossy Networks", arXiv:2208.14116, https://arxiv.org/abs/2208.14116. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Mohammadreza Doostmohammadian, Usman A. Khan, Alireza Aghasi,
  and Themistoklis Charalambous
Title: Distributed Constraint-Coupled Optimization over Lossy Networks
Source: arXiv:2208.14116 (v1), https://arxiv.org/abs/2208.14116
Copyright: Copyright (c) 2022 The Author(s).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided without warranties (see Section 5 of the CC BY 4.0 license).
Modifications: Adapted (AI-generated Lean 4 formalization) from arXiv:2208.14116 (v1).
Notice of non-endorsement: Neither the authors nor the licensor endorse this formalization.
-/

public import «Papers».arxiv_2208_14116.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Convergence of Distributed Nonlinear Gradient-Tracking Allocation (Theorem 1)

This module formalizes the convergence theory of Algorithm 1 (`Eq. eq_sol`) in
`arXiv:2208.14116v1` (Section 3):

1. **Step-size threshold & gradient dispersion**: `stepSizeThreshold`
   ($\overline{\eta} = \frac{\kappa_n \kappa_l \lambda_2}{u \lambda_n^2 \mathcal{K}_n^2
   \mathcal{K}_l^2}$), `dispersion` ($\xi_i(\mathbf{x}) = f_i'(x_i) - \frac{1}{|V|}\sum_j
   f_j'(x_j)$), zero-sum identity (`sum_dispersion`), and KKT characterization
   (`dispersion_eq_zero_iff_optimal`).
2. **Main convergence theorem (`thm_conv` / `thm_conv_of_optimal`)**: under
   `RepairedLocalObjectiveAss`, `UniformSpectralBounds`, and `RepairedNonlinearityAss`, for every
   feasible initialization $\mathbf{x}_0$ and step size $\eta > 0$ satisfying
   $\eta (B + 1) < \overline{\eta}$, the trajectory `allocSeq f' W_seq g_n g_l η x₀ k` converges to
   the unique global minimizer $\mathbf{x}^*$ of Problem $\mathcal{P}_1$ and
   $F(\mathbf{x}(k)) \to F(\mathbf{x}^*)$ monotonically.
3. **Spanning-tree step-size bound (`spanning_tree_stepSizeThreshold_le`)**: lower bound on
   $\overline{\eta}$ from a spanning tree contained in every $(B + 1)$-step union graph.
-/

@[expose] public section

namespace Papers.arxiv_2208_14116

open scoped Matrix

private lemma continuous_sum_pi {V : Type*} (s : Finset V) (g : V → (V → ℝ) → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-! ### 1. Step-Size Threshold and Gradient Dispersion -/

section ThresholdAndDispersion

/-- Maximum admissible step-size product threshold from Theorem 1 (`thm_conv` / `eq_eta`):
$$\overline{\eta} = \frac{\kappa_n \kappa_l \lambda_2}{u \lambda_n^2 \mathcal{K}_n^2
\mathcal{K}_l^2}.$$ -/
noncomputable def stepSizeThreshold (κ_n K_n κ_l K_l u lam2 lamn : ℝ) : ℝ :=
  (κ_n * κ_l * lam2) / (u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2)

@[simp]
theorem stepSizeThreshold_def (κ_n K_n κ_l K_l u lam2 lamn : ℝ) :
    stepSizeThreshold κ_n K_n κ_l K_l u lam2 lamn =
      (κ_n * κ_l * lam2) / (u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2) :=
  rfl

theorem stepSizeThreshold_pos {κ_n K_n κ_l K_l u lam2 lamn : ℝ} (hκn : 0 < κ_n)
    (hKn : κ_n ≤ K_n) (hκl : 0 < κ_l) (hKl : κ_l ≤ K_l) (hu : 0 < u) (h2 : 0 < lam2)
    (hn : lam2 ≤ lamn) : 0 < stepSizeThreshold κ_n K_n κ_l K_l u lam2 lamn := by
  have hKn_pos : 0 < K_n := hκn.trans_le hKn
  have hKl_pos : 0 < K_l := hκl.trans_le hKl
  have hn_pos : 0 < lamn := h2.trans_le hn
  rw [stepSizeThreshold_def]
  positivity

/-- Gradient dispersion vector $\xi_i(\mathbf{x}) = f_i'(x_i) - \frac{1}{|V|} \sum_{j \in V}
f_j'(x_j)$ (`Eq. eq_proof_rho` / `drop_comm.tex` line 256). -/
noncomputable def dispersion {V : Type*} [Fintype V] (f' : V → ℝ → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  f' i (x i) - (∑ j : V, f' j (x j)) / (Fintype.card V : ℝ)

@[simp]
theorem dispersion_def {V : Type*} [Fintype V] (f' : V → ℝ → ℝ) (x : V → ℝ) (i : V) :
    dispersion f' x i = f' i (x i) - (∑ j : V, f' j (x j)) / (Fintype.card V : ℝ) :=
  rfl

/-- For any nonempty finite vertex set `V`, the gradient dispersion sums to `0`. -/
theorem sum_dispersion {V : Type*} [Fintype V] [Nonempty V] (f' : V → ℝ → ℝ) (x : V → ℝ) :
    ∑ i : V, dispersion f' x i = 0 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dispersion_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hcard, sub_self]

/-- On a nonempty finite vertex set, vanishing gradient dispersion (`dispersion f' x = 0`) together
with feasibility characterizes global optimality in Problem $\mathcal{P}_1$. -/
theorem dispersion_eq_zero_iff_optimal {V : Type*} [Fintype V] [Nonempty V]
    {f f' : V → ℝ → ℝ} {b : ℝ} (hconv : ∀ i : V, StrictConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i : V, ∀ z : ℝ, HasDerivAt (f i) (f' i z) z) {x : V → ℝ}
    (hfeas : IsFeasibleAllocation b x) :
    (∀ i : V, dispersion f' x i = 0) ↔ IsOptimalAllocation f b x := by
  rw [kkt_iff_optimal hconv hderiv hfeas]
  refine ⟨fun h ↦ ⟨(∑ j : V, f' j (x j)) / (Fintype.card V : ℝ), fun i ↦ sub_eq_zero.mp (h i)⟩,
    fun ⟨φ_star, hφ⟩ i ↦ ?_⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dispersion_def, hφ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard, sub_self]

end ThresholdAndDispersion

/-! ### 2. Spectral, Lyapunov Descent, and Telescoping Helpers -/

section ConvergenceHelpers

private lemma sum_fin_sub (g : ℕ → ℝ) :
    ∀ N : ℕ, ∑ s : Fin N, (g (s.val + 1) - g s.val) = g N - g 0
  | 0 => by simp
  | N + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_sub g N]
    ring

/-- The sum of symmetric weight matrices over any finite time window is weight-balanced. -/
theorem unionMatrix_isWeightBalanced {V : Type*} [Fintype V]
    (W_seq : ℕ → Matrix V V ℝ) (hsymm : ∀ k : ℕ, (W_seq k).IsSymm) (k N : ℕ) :
    (∑ s : Fin N, W_seq (k + s.val)).IsWeightBalanced := by
  intro i
  simp only [Matrix.outWeight, Matrix.inWeight, Matrix.sum_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ (hsymm (k + s.val)).isWeightBalanced i

private lemma unionMatrix_dirichlet {V : Type*} [Fintype V]
    (W_seq : ℕ → Matrix V V ℝ) (k N : ℕ) (v : V → ℝ) :
    (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (∑ s : Fin N, W_seq (k + s.val)) i j * (v i - v j) ^ 2 =
      ∑ s : Fin N, (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq (k + s.val) i j * (v i - v j) ^ 2 := by
  have hterm : ∀ i j : V, (∑ s : Fin N, W_seq (k + s.val)) i j * (v i - v j) ^ 2 =
      ∑ s : Fin N, W_seq (k + s.val) i j * (v i - v j) ^ 2 := fun i j ↦ by
    rw [Matrix.sum_apply, Finset.sum_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ y : V, (∑ x : V, ∑ s : Fin N, W_seq (k + s.val) x y * (v x - v y) ^ 2) =
      ∑ s : Fin N, ∑ x : V, W_seq (k + s.val) x y * (v x - v y) ^ 2 := fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]

private lemma maxLapEigenvalue_smul_le {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hbal : A.IsWeightBalanced) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).maxLapEigenvalue ≤ c * A.maxLapEigenvalue := by
  classical
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let hH := (c • A).isHermitian_symOutLaplacian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hpos⟩
    let u : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hnorm
    have humax : u ⬝ᵥ ((c • A).outLaplacian *ᵥ u) = (c • A).maxLapEigenvalue := by
      rw [← Matrix.dotProduct_symOutLaplacian_mulVec, hH.mulVec_eigenvectorBasis i₀,
        dotProduct_smul, smul_eq_mul, hu1, mul_one, Matrix.maxLapEigenvalue_def]
      simp [hpos, Matrix.IsHermitian.eigenvalues, i₀, e]
    have hbal_c : (c • A).IsWeightBalanced := fun i ↦ by
      have hbal_i : ∑ j : V, A i j = ∑ j : V, A j i := hbal i
      simp only [Matrix.outWeight, Matrix.inWeight, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, hbal_i]
    have hdir : u ⬝ᵥ ((c • A).outLaplacian *ᵥ u) = c * (u ⬝ᵥ (A.outLaplacian *ᵥ u)) := by
      rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbal_c,
        Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hbal]
      have hterm : ∀ x y : V, (c • A) x y * (u x - u y) ^ 2 = c * (A x y * (u x - u y) ^ 2) :=
        fun x y ↦ by simp [smul_eq_mul, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hAmax := Matrix.dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue hA hbal u
    rw [hu1, mul_one] at hAmax
    rw [← humax, hdir]
    exact mul_le_mul_of_nonneg_left hAmax hc
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [Matrix.maxLapEigenvalue_isEmpty, Matrix.maxLapEigenvalue_isEmpty, mul_zero]

/-- Positive algebraic connectivity in `UniformSpectralBounds` automatically implies `Nontrivial V`.
-/
lemma nontrivial_of_uniformSpectralBounds {V : Type*} [Fintype V]
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn) : Nontrivial V := by
  by_contra hnot
  have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
  have h0 : (∑ s : Fin (B + 1), W_seq (0 + s.val)).algebraicConnectivity = 0 :=
    Matrix.algebraicConnectivity_of_subsingleton _
  linarith [hspec.1, (hspec.2.2.2.2 0).1]

private lemma pair_lower {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hn : NodeNonlinearityAss g_n κ_n K_n) (hl : LinkNonlinearityAss g_l κ_l K_l)
    (z₁ z₂ : ℝ) :
    κ_n * κ_l * (z₁ - z₂) ^ 2 ≤ (z₁ - z₂) * g_n (g_l z₁ - g_l z₂) := by
  rcases hn with ⟨hκn, _, _, hg_n0, hsec_n⟩
  rcases hl with ⟨hκl, _, _, _, hsec_l⟩
  by_cases hz : z₁ = z₂
  · subst hz; simp [hg_n0]
  · obtain ⟨hr_low, _⟩ := hsec_l z₁ z₂ hz
    set r : ℝ := (g_l z₁ - g_l z₂) / (z₁ - z₂)
    have hz_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz
    have hq_eq : g_l z₁ - g_l z₂ = r * (z₁ - z₂) := (div_eq_iff hz_ne).mp rfl
    have hr_pos : 0 < r := hκl.trans_le hr_low
    have hq_ne : g_l z₁ - g_l z₂ ≠ 0 := by rw [hq_eq]; exact mul_ne_zero hr_pos.ne' hz_ne
    obtain ⟨hw_low, _⟩ := hsec_n (g_l z₁ - g_l z₂) hq_ne
    set w : ℝ := g_n (g_l z₁ - g_l z₂) / (g_l z₁ - g_l z₂)
    have hgn_eq : g_n (g_l z₁ - g_l z₂) = w * (g_l z₁ - g_l z₂) := (div_eq_iff hq_ne).mp rfl
    have hprod_eq : (z₁ - z₂) * g_n (g_l z₁ - g_l z₂) = (w * r) * (z₁ - z₂) ^ 2 := by
      rw [hgn_eq, hq_eq]; ring
    have hwr : κ_n * κ_l ≤ w * r := mul_le_mul hw_low hr_low hκl.le (hκn.trans_le hw_low).le
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right hwr (sq_nonneg _)

private lemma pair_upper_link {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hn : NodeNonlinearityAss g_n κ_n K_n) (hl : LinkNonlinearityAss g_l κ_l K_l)
    (z₁ z₂ : ℝ) :
    (g_l z₁ - g_l z₂) * g_n (g_l z₁ - g_l z₂) ≤ K_l * ((z₁ - z₂) * g_n (g_l z₁ - g_l z₂)) := by
  rcases hn with ⟨hκn, _, _, hg_n0, hsec_n⟩
  rcases hl with ⟨hκl, _, _, _, hsec_l⟩
  by_cases hz : z₁ = z₂
  · subst hz; simp [hg_n0]
  · obtain ⟨hr_low, hr_high⟩ := hsec_l z₁ z₂ hz
    set r : ℝ := (g_l z₁ - g_l z₂) / (z₁ - z₂)
    have hz_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz
    have hq_eq : g_l z₁ - g_l z₂ = r * (z₁ - z₂) := (div_eq_iff hz_ne).mp rfl
    have hr_pos : 0 < r := hκl.trans_le hr_low
    have hq_ne : g_l z₁ - g_l z₂ ≠ 0 := by rw [hq_eq]; exact mul_ne_zero hr_pos.ne' hz_ne
    obtain ⟨hw_low, _⟩ := hsec_n (g_l z₁ - g_l z₂) hq_ne
    set w : ℝ := g_n (g_l z₁ - g_l z₂) / (g_l z₁ - g_l z₂)
    have hgn_eq : g_n (g_l z₁ - g_l z₂) = w * (g_l z₁ - g_l z₂) := (div_eq_iff hq_ne).mp rfl
    have hw_pos : 0 < w := hκn.trans_le hw_low
    have hlhs : (g_l z₁ - g_l z₂) * g_n (g_l z₁ - g_l z₂) = (w * r) * r * (z₁ - z₂) ^ 2 := by
      rw [hgn_eq, hq_eq]; ring
    have hrhs : K_l * ((z₁ - z₂) * g_n (g_l z₁ - g_l z₂)) = (w * r) * K_l * (z₁ - z₂) ^ 2 := by
      rw [hgn_eq, hq_eq]; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr_high (mul_nonneg hw_pos.le hr_pos.le)) (sq_nonneg _)

private lemma sum_fin_le_of_le {m N : ℕ} (hmn : m ≤ N) {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ r : Fin m, g r.val ≤ ∑ r : Fin N, g r.val := by
  classical
  have himg : ∑ r : Fin m, g r.val =
      ∑ r ∈ Finset.univ.image (Fin.castLE hmn), g r.val := by
    rw [Finset.sum_image fun a _ b _ h ↦ Fin.castLE_injective hmn h]
    rfl
  rw [himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ hg r.val

private lemma seq_sub_eq_sum {V : Type*} (y : ℕ → V → ℝ) (step : ℕ → V → ℝ) (η : ℝ)
    (hstep : ∀ t i, y (t + 1) i = y t i - η * step t i) (k : ℕ) (i : V) :
    ∀ m : ℕ, y (k + m) i - y k i = -η * ∑ r : Fin m, step (k + r.val) i
  | 0 => by simp
  | m + 1 => by
    rw [← add_assoc, hstep, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := seq_sub_eq_sum y step η hstep k i m
    linarith

/-- Single-step Dirichlet lower bound, squared-step upper bound, and Descent-Lemma objective bound
for Algorithm 1 (`Eq. eq_sol`) at time `t`. -/
theorem single_step_bounds_at {V : Type*} [Fintype V]
    {f f' : V → ℝ → ℝ} {b u : ℝ} (hloc : RepairedLocalObjectiveAss f f' b u)
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn)
    {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hnonlin : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l)
    (η : ℝ) (t : ℕ) (x_t : V → ℝ) :
    let z_t : V → ℝ := fun i ↦ f' i (x_t i)
    let q_t : V → ℝ := fun i ↦ g_l (z_t i)
    let φ_t : V → ℝ := fun i ↦ ∑ j : V, W_seq t i j * g_n (q_t i - q_t j)
    let D_t : ℝ := ∑ i : V, z_t i * φ_t i
    (κ_n * κ_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq t i j * (z_t i - z_t j) ^ 2) ≤ D_t) ∧
      (∑ i : V, φ_t i ^ 2 ≤ K_n * K_l * lamn * D_t) ∧
      (totalObjective f (allocStep f' (W_seq t) g_n g_l η x_t) ≤
        totalObjective f x_t - η * (1 - u * η * K_n * K_l * lamn) * D_t) := by
  classical
  intro z_t q_t φ_t D_t
  have ⟨_, _, hderiv, hlip, _⟩ := hloc
  have ⟨_, _, hnonneg, hsymm, hWB⟩ := hspec
  have ⟨hn, hl⟩ := hnonlin
  have ⟨hκn, hKn, hodd_n, hg_n0, hsec_n⟩ := hn
  have ⟨hκl, hKl, _, _, _⟩ := hl
  have hD_dir :
      D_t = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq t i j * (z_t i - z_t j) * g_n (q_t i - q_t j) :=
    sum_mul_pair_odd_eq (hsymm t) hodd_n z_t q_t
  have hD_low :
      κ_n * κ_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq t i j * (z_t i - z_t j) ^ 2) ≤ D_t := by
    rw [hD_dir]
    have hmul :
        κ_n * κ_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq t i j * (z_t i - z_t j) ^ 2) =
          (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq t i j * (κ_n * κ_l * (z_t i - z_t j) ^ 2) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (by norm_num)
    have hpair := mul_le_mul_of_nonneg_left (pair_lower hn hl (z_t i) (z_t j)) (hnonneg t i j)
    linarith
  have hqD : ∑ i : V, q_t i * φ_t i ≤ K_l * D_t := by
    rw [sum_mul_pair_odd_eq (hsymm t) hodd_n q_t q_t, hD_dir]
    have hmul :
        K_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          W_seq t i j * (z_t i - z_t j) * g_n (q_t i - q_t j)) =
          (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq t i j * (K_l * ((z_t i - z_t j) * g_n (q_t i - q_t j))) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pair_upper_link hn hl (z_t i) (z_t j)) (hnonneg t i j)
  let W_tilde : Matrix V V ℝ := Matrix.of fun i j ↦
    W_seq t i j * if q_t i = q_t j then κ_n else g_n (q_t i - q_t j) / (q_t i - q_t j)
  have hWt_nonneg : ∀ i j : V, 0 ≤ W_tilde i j := fun i j ↦ by
    dsimp [W_tilde]
    refine mul_nonneg (hnonneg t i j) ?_
    split_ifs with hq
    · exact hκn.le
    · exact hκn.le.trans (hsec_n _ (sub_ne_zero.mpr hq)).1
  have hWt_symm : W_tilde.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, W_tilde, Matrix.of_apply]
    rw [(hsymm t).apply j i]
    congr 1
    by_cases hq : q_t j = q_t i
    · simp [hq]
    · have hq' : q_t i ≠ q_t j := Ne.symm hq
      simp only [hq, hq', ↓reduceIte]
      rw [← neg_sub (q_t i) (q_t j), hodd_n (q_t i - q_t j), neg_div_neg_eq]
  have hWt_mul : W_tilde.outLaplacian *ᵥ q_t = φ_t := by
    ext i
    simp only [Matrix.outLaplacian_mulVec_apply, φ_t, W_tilde, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hq : q_t i = q_t j
    · simp [hq, hg_n0]
    · simp only [hq, ↓reduceIte]
      rw [mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hq)]
  have hWt_le_smul : ∀ i j : V, W_tilde i j ≤ (K_n • W_seq t) i j := fun i j ↦ by
    simp only [W_tilde, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm K_n]
    refine mul_le_mul_of_nonneg_left ?_ (hnonneg t i j)
    split_ifs with hq
    · exact hKn
    · exact (hsec_n _ (sub_ne_zero.mpr hq)).2
  let W_B : Matrix V V ℝ := ∑ s : Fin (B + 1), W_seq (t + s.val)
  have hWt_max : W_tilde.maxLapEigenvalue ≤ K_n * lamn := by
    have hbal_kn : (K_n • W_seq t).IsWeightBalanced := fun i ↦ by
      have hbal_i : ∑ j : V, W_seq t i j = ∑ j : V, W_seq t j i := (hsymm t).isWeightBalanced i
      simp only [Matrix.outWeight, Matrix.inWeight, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, hbal_i]
    have h1 : W_tilde.maxLapEigenvalue ≤ (K_n • W_seq t).maxLapEigenvalue :=
      Matrix.maxLapEigenvalue_mono hWt_nonneg hWt_symm.isWeightBalanced hbal_kn hWt_le_smul
    have h2 : (K_n • W_seq t).maxLapEigenvalue ≤ K_n * (W_seq t).maxLapEigenvalue :=
      maxLapEigenvalue_smul_le (hnonneg t) (hsymm t).isWeightBalanced (hκn.le.trans hKn)
    have hle_WB : ∀ i j : V, W_seq t i j ≤ W_B i j := fun i j ↦ by
      dsimp [W_B]; rw [Matrix.sum_apply]
      let s₀ : Fin (B + 1) := ⟨0, Nat.succ_pos B⟩
      simpa [s₀] using Finset.single_le_sum (fun s _ ↦ hnonneg (t + s.val) i j)
        (Finset.mem_univ s₀)
    have hWB_bal : W_B.IsWeightBalanced := unionMatrix_isWeightBalanced W_seq hsymm t (B + 1)
    have h3 : (W_seq t).maxLapEigenvalue ≤ W_B.maxLapEigenvalue :=
      Matrix.maxLapEigenvalue_mono (hnonneg t) (hsymm t).isWeightBalanced hWB_bal hle_WB
    calc W_tilde.maxLapEigenvalue ≤ (K_n • W_seq t).maxLapEigenvalue := h1
      _ ≤ K_n * (W_seq t).maxLapEigenvalue := h2
      _ ≤ K_n * W_B.maxLapEigenvalue := mul_le_mul_of_nonneg_left h3 (hκn.le.trans hKn)
      _ ≤ K_n * lamn := mul_le_mul_of_nonneg_left (hWB t).2 (hκn.le.trans hKn)
  have hφ_sq : ∑ i : V, φ_t i ^ 2 ≤ K_n * K_l * lamn * D_t := by
    have hspec_sq := Matrix.sum_sq_outLaplacian_mulVec_le_mul_dotProduct hWt_nonneg hWt_symm q_t
    rw [hWt_mul] at hspec_sq
    have hdot_eq : q_t ⬝ᵥ φ_t = ∑ i : V, q_t i * φ_t i := rfl
    rw [hdot_eq] at hspec_sq
    have hdot_nn : 0 ≤ ∑ i : V, q_t i * φ_t i := by
      rw [sum_mul_pair_odd_eq (hsymm t) hodd_n q_t q_t]
      refine mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      rw [mul_assoc]
      refine mul_nonneg (hnonneg t i j) ?_
      by_cases hq : q_t i = q_t j
      · simp [hq, hg_n0]
      · have hpos := (hsec_n _ (sub_ne_zero.mpr hq)).1
        have hmul : (q_t i - q_t j) * g_n (q_t i - q_t j) =
            (g_n (q_t i - q_t j) / (q_t i - q_t j)) * (q_t i - q_t j) ^ 2 := by
          field_simp [sub_ne_zero.mpr hq]
        rw [hmul]
        exact mul_nonneg (hκn.le.trans hpos) (sq_nonneg _)
    calc ∑ i : V, φ_t i ^ 2
          ≤ W_tilde.maxLapEigenvalue * ∑ i : V, q_t i * φ_t i := hspec_sq
      _ ≤ (K_n * lamn) * (K_l * D_t) :=
            mul_le_mul hWt_max hqD hdot_nn (le_trans
              (Matrix.maxLapEigenvalue_nonneg hWt_nonneg hWt_symm.isWeightBalanced) hWt_max)
      _ = K_n * K_l * lamn * D_t := by ring
  refine ⟨hD_low, hφ_sq, ?_⟩
  have hterm : ∀ i : V,
      f i (allocStep f' (W_seq t) g_n g_l η x_t i) ≤
        f i (x_t i) - η * (z_t i * φ_t i) + u * η ^ 2 * φ_t i ^ 2 := by
    intro i
    rw [allocStep_apply]
    have hdesc := descent_lemma_of_lipschitz_deriv (hderiv i) (hlip i)
      (x_t i) (x_t i - η * φ_t i)
    have hdiff : (x_t i - η * φ_t i) - x_t i = -η * φ_t i := by ring
    have hrate : ((2 * u) / 2) * (-η * φ_t i) ^ 2 = u * η ^ 2 * φ_t i ^ 2 := by ring
    change f i (x_t i - η * φ_t i) ≤ f i (x_t i) + z_t i * ((x_t i - η * φ_t i) - x_t i) +
      ((2 * u) / 2) * ((x_t i - η * φ_t i) - x_t i) ^ 2 at hdesc
    rw [hdiff, hrate] at hdesc
    linarith
  have hsum : totalObjective f (allocStep f' (W_seq t) g_n g_l η x_t) ≤
      totalObjective f x_t - η * D_t + u * η ^ 2 * ∑ i : V, φ_t i ^ 2 := by
    calc totalObjective f (allocStep f' (W_seq t) g_n g_l η x_t)
          = ∑ i : V, f i (allocStep f' (W_seq t) g_n g_l η x_t i) := rfl
      _ ≤ ∑ i : V, (f i (x_t i) - η * (z_t i * φ_t i) + u * η ^ 2 * φ_t i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = totalObjective f x_t - η * D_t + u * η ^ 2 * ∑ i : V, φ_t i ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rfl
  have huη : u * η ^ 2 * ∑ i : V, φ_t i ^ 2 ≤ u * η ^ 2 * (K_n * K_l * lamn * D_t) :=
    mul_le_mul_of_nonneg_left hφ_sq (by positivity)
  linarith

/-- $(B + 1)$-step window Dirichlet lower bound bounding $\lambda_2 \sum_{i \in V} \xi_i(y(k))^2$
by the cumulative step dissipation $S_B$ and perturbation energy $P_B$. -/
theorem window_dirichlet_lower {V : Type*} [Fintype V]
    {f f' : V → ℝ → ℝ} {b u : ℝ} (hloc : RepairedLocalObjectiveAss f f' b u)
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn)
    {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hnonlin : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l)
    (y : ℕ → V → ℝ) (ψ : ℕ → V → ℝ) (η : ℝ) (k : ℕ)
    (hstep_eq : ∀ t i, y (t + 1) i = y t i -
      η * ((∑ j : V, W_seq t i j * g_n (g_l (f' i (y t i)) - g_l (f' j (y t j)))) + ψ t i)) :
    let z : ℕ → V → ℝ := fun t i ↦ f' i (y t i)
    let φ : ℕ → V → ℝ := fun t i ↦ ∑ j : V, W_seq t i j * g_n (g_l (z t i) - g_l (z t j))
    let D : ℕ → ℝ := fun t ↦ ∑ i : V, z t i * φ t i
    let S_B : ℝ := ∑ s : Fin (B + 1), D (k + s.val)
    let P_B : ℝ := ∑ r : Fin (B + 1), ∑ i : V, ψ (k + r.val) i ^ 2
    let C_inv : ℝ :=
      2 / (κ_n * κ_l) + 16 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn ^ 2
    let C_psi : ℝ := 16 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * lamn
    lam2 * ∑ i : V, dispersion f' (y k) i ^ 2 ≤ C_inv * S_B + C_psi * P_B := by
  classical
  intro z φ D S_B P_B C_inv C_psi
  have : Nontrivial V := nontrivial_of_uniformSpectralBounds hspec
  have ⟨hu, _, _, hlip, _⟩ := hloc
  have ⟨h2, hn, hnonneg, hsymm, hWB⟩ := hspec
  have ⟨hnode, hlink⟩ := hnonlin
  have hκn : 0 < κ_n := hnode.1
  have hκl : 0 < κ_l := hlink.1
  have hn_pos : 0 < lamn := h2.trans_le hn
  have hC_bound : ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2 ≤
      (1 / (κ_n * κ_l)) * S_B := by
    have hterm : ∀ s : Fin (B + 1),
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2 ≤
          (1 / (κ_n * κ_l)) * D (k + s.val) := fun s ↦ by
      obtain ⟨hD_low, _, _⟩ :=
        single_step_bounds_at hloc hspec hnonlin η (k + s.val) (y (k + s.val))
      change κ_n * κ_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2) ≤ D (k + s.val) at hD_low
      calc (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2
          = (κ_n * κ_l)⁻¹ * (κ_n * κ_l * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
              W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2)) := by
            field_simp [hκn.ne', hκl.ne']
        _ ≤ (κ_n * κ_l)⁻¹ * D (k + s.val) :=
            mul_le_mul_of_nonneg_left hD_low (by positivity)
        _ = (1 / (κ_n * κ_l)) * D (k + s.val) := by ring
    calc ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2
          ≤ ∑ s : Fin (B + 1), (1 / (κ_n * κ_l)) * D (k + s.val) :=
            Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (1 / (κ_n * κ_l)) * S_B := by rw [← Finset.mul_sum]
  let w : Fin (B + 1) → V → ℝ := fun s i ↦ z (k + s.val) i - z k i
  have hw_sq_sum : ∑ s : Fin (B + 1), ∑ i : V, w s i ^ 2 ≤
      8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn * S_B +
        8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * P_B := by
    have hφ_sum_sq : ∑ r : Fin (B + 1), ∑ i : V, φ (k + r.val) i ^ 2 ≤
        K_n * K_l * lamn * S_B := by
      have h1 : ∀ r : Fin (B + 1), ∑ i : V, φ (k + r.val) i ^ 2 ≤
          K_n * K_l * lamn * D (k + r.val) := fun r ↦
        (single_step_bounds_at hloc hspec hnonlin η (k + r.val) (y (k + r.val))).2.1
      calc ∑ r : Fin (B + 1), ∑ i : V, φ (k + r.val) i ^ 2
            ≤ ∑ r : Fin (B + 1), K_n * K_l * lamn * D (k + r.val) :=
              Finset.sum_le_sum fun r _ ↦ h1 r
        _ = K_n * K_l * lamn * S_B := by rw [← Finset.mul_sum]
    have hterm_s : ∀ s : Fin (B + 1), ∑ i : V, w s i ^ 2 ≤
        8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) *
          ((∑ r : Fin (B + 1), ∑ i : V, φ (k + r.val) i ^ 2) + P_B) := by
      intro s
      have hterm_i : ∀ i : V, w s i ^ 2 ≤
          8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) *
            ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
              ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2) := by
        intro i
        have hlip_i : |w s i| ≤ 2 * u * |y (k + s.val) i - y k i| := hlip i _ _
        have hw_le_dx : w s i ^ 2 ≤ (2 * u) ^ 2 * (y (k + s.val) i - y k i) ^ 2 := by
          rw [← sq_abs (w s i), ← sq_abs (y (k + s.val) i - y k i), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip_i 2
        have hsub_eq := seq_sub_eq_sum y (fun t i ↦ φ t i + ψ t i) η hstep_eq k i s.val
        have hcs : (∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i)) ^ 2 ≤
            (s.val : ℝ) * ∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i) ^ 2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : Fin s.val ↦ (1 : ℝ))
            (fun r : Fin s.val ↦ φ (k + r.val) i + ψ (k + r.val) i)
        have hsplit_sq : ∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i) ^ 2 ≤
            2 * (∑ r : Fin s.val, φ (k + r.val) i ^ 2) +
              2 * (∑ r : Fin s.val, ψ (k + r.val) i ^ 2) := by
          have hpt : ∀ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i) ^ 2 ≤
              2 * φ (k + r.val) i ^ 2 + 2 * ψ (k + r.val) i ^ 2 := fun r ↦ by
            nlinarith [sq_nonneg (φ (k + r.val) i - ψ (k + r.val) i)]
          have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hpt r
          rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
        have hsum_φ : ∑ r : Fin s.val, φ (k + r.val) i ^ 2 ≤
            ∑ r : Fin (B + 1), φ (k + r.val) i ^ 2 :=
          sum_fin_le_of_le (g := fun m ↦ φ (k + m) i ^ 2) s.isLt.le (fun m ↦ sq_nonneg _)
        have hsum_ψ : ∑ r : Fin s.val, ψ (k + r.val) i ^ 2 ≤
            ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2 :=
          sum_fin_le_of_le (g := fun m ↦ ψ (k + m) i ^ 2) s.isLt.le (fun m ↦ sq_nonneg _)
        have hs_le : (s.val : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast s.isLt.le
        have hdx_sq : (y (k + s.val) i - y k i) ^ 2 =
            η ^ 2 * (∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i)) ^ 2 := by
          rw [hsub_eq]; ring
        have hcomb : (s.val : ℝ) * ∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i) ^ 2 ≤
            2 * ((B : ℝ) + 1) * ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
              ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2) := by
          have h2 : ∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i) ^ 2 ≤
              2 * ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
                ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2) := by
            linarith
          have h2_nn : 0 ≤ 2 * ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
              ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2) :=
            mul_nonneg zero_le_two (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          calc (s.val : ℝ) * ∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i) ^ 2
                ≤ ((B : ℝ) + 1) * (2 * ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
                    ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2)) :=
                  mul_le_mul hs_le h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            _ = 2 * ((B : ℝ) + 1) * ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
                  ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2) := by ring
        calc w s i ^ 2
              ≤ (2 * u) ^ 2 * (y (k + s.val) i - y k i) ^ 2 := hw_le_dx
          _ = 4 * u ^ 2 * η ^ 2 *
                (∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i)) ^ 2 := by
                rw [hdx_sq]; ring
          _ ≤ 4 * u ^ 2 * η ^ 2 *
                ((s.val : ℝ) * ∑ r : Fin s.val, (φ (k + r.val) i + ψ (k + r.val) i) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ 4 * u ^ 2 * η ^ 2 *
                (2 * ((B : ℝ) + 1) * ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
                  ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2)) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = 8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) *
                ((∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) +
                  ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2) := by
                ring
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_i i
      have hcomm1 : (∑ i : V, ∑ r : Fin (B + 1), φ (k + r.val) i ^ 2) =
          ∑ r : Fin (B + 1), ∑ i : V, φ (k + r.val) i ^ 2 := Finset.sum_comm
      have hcomm2 : (∑ i : V, ∑ r : Fin (B + 1), ψ (k + r.val) i ^ 2) = P_B := Finset.sum_comm
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hcomm1, hcomm2] at hsum_i
      exact hsum_i
    have hsum_s := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hterm_s s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at hsum_s
    have hmul_p :
        ((B : ℝ) + 1) * (8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) *
          ((∑ r : Fin (B + 1), ∑ i : V, φ (k + r.val) i ^ 2) + P_B)) ≤
          ((B : ℝ) + 1) * (8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) * (K_n * K_l * lamn * S_B + P_B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hφ_sum_sq le_rfl) (by positivity))
        (by positivity)
    linarith
  let W_B : Matrix V V ℝ := ∑ s : Fin (B + 1), W_seq (k + s.val)
  have hWB_bal : W_B.IsWeightBalanced := unionMatrix_isWeightBalanced W_seq hsymm k (B + 1)
  have hB_bound : ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      W_seq (k + s.val) i j * (w s i - w s j) ^ 2 ≤
      8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn ^ 2 * S_B +
        8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * lamn * P_B := by
    have hterm_w : ∀ s : Fin (B + 1),
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq (k + s.val) i j * (w s i - w s j) ^ 2 ≤
          lamn * ∑ i : V, w s i ^ 2 := by
      intro s
      rw [one_div,
        ← Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet (hsymm (k + s.val)).isWeightBalanced]
      have hray := Matrix.dotProduct_outLaplacian_mulVec_le_maxLapEigenvalue
        (hnonneg (k + s.val)) (hsymm (k + s.val)).isWeightBalanced (w s)
      have hle_WB : ∀ i j : V, W_seq (k + s.val) i j ≤ W_B i j := fun i j ↦ by
        dsimp [W_B]; rw [Matrix.sum_apply]
        exact Finset.single_le_sum (fun r _ ↦ hnonneg (k + r.val) i j) (Finset.mem_univ s)
      have hmax_le : (W_seq (k + s.val)).maxLapEigenvalue ≤ lamn :=
        (Matrix.maxLapEigenvalue_mono (hnonneg (k + s.val))
          (hsymm (k + s.val)).isWeightBalanced hWB_bal hle_WB).trans (hWB k).2
      have hdot_nn : 0 ≤ w s ⬝ᵥ w s := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w s i)
      have hdot_eq : w s ⬝ᵥ w s = ∑ i : V, w s i ^ 2 := by simp [dotProduct, sq]
      calc w s ⬝ᵥ ((W_seq (k + s.val)).outLaplacian *ᵥ w s)
            ≤ (W_seq (k + s.val)).maxLapEigenvalue * (w s ⬝ᵥ w s) := hray
        _ ≤ lamn * (w s ⬝ᵥ w s) := mul_le_mul_of_nonneg_right hmax_le hdot_nn
        _ = lamn * ∑ i : V, w s i ^ 2 := by rw [hdot_eq]
    calc ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (w s i - w s j) ^ 2
          ≤ ∑ s : Fin (B + 1), lamn * ∑ i : V, w s i ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ hterm_w s
      _ = lamn * ∑ s : Fin (B + 1), ∑ i : V, w s i ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ lamn * (8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn * S_B +
            8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * P_B) :=
            mul_le_mul_of_nonneg_left hw_sq_sum hn_pos.le
      _ = 8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn ^ 2 * S_B +
            8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * lamn * P_B := by ring
  have hWB_nn : ∀ i j : V, 0 ≤ W_B i j := fun i j ↦ by
    dsimp [W_B]; rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun s _ ↦ hnonneg (k + s.val) i j
  let ξ_k : V → ℝ := dispersion f' (y k)
  have hξ_sum : ∑ i : V, ξ_k i = 0 := sum_dispersion f' (y k)
  have hξ_diff : ∀ i j : V, ξ_k i - ξ_k j = z k i - z k j := fun i j ↦ by
    simp only [ξ_k, dispersion_def, z]; ring
  have hA_low : lam2 * ∑ i : V, ξ_k i ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_B i j * (z k i - z k j) ^ 2 := by
    have hconn := Matrix.algebraicConnectivity_mul_dotProduct_le_outLaplacian
      hWB_nn hWB_bal hξ_sum
    rw [Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hWB_bal, ← one_div] at hconn
    have hdir_eq : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_B i j * (ξ_k i - ξ_k j) ^ 2 =
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_B i j * (z k i - z k j) ^ 2 := by
      simp_rw [hξ_diff]
    have hdot_eq : ξ_k ⬝ᵥ ξ_k = ∑ i : V, ξ_k i ^ 2 := by simp [dotProduct, sq]
    rw [hdir_eq, hdot_eq] at hconn
    exact le_trans (mul_le_mul_of_nonneg_right (hWB k).1
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hconn
  have hA_eq : (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_B i j * (z k i - z k j) ^ 2 =
      ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        W_seq (k + s.val) i j * (z k i - z k j) ^ 2 :=
    unionMatrix_dirichlet W_seq k (B + 1) (z k)
  have hA_split :
      ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        W_seq (k + s.val) i j * (z k i - z k j) ^ 2 ≤
        2 * (∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2) +
        2 * (∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          W_seq (k + s.val) i j * (w s i - w s j) ^ 2) := by
    have hterm_s : ∀ s : Fin (B + 1),
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_seq (k + s.val) i j * (z k i - z k j) ^ 2 ≤
          2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2) +
          2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (w s i - w s j) ^ 2) := by
      intro s
      have hterm_ij : ∀ i j : V,
          W_seq (k + s.val) i j * (z k i - z k j) ^ 2 ≤
            2 * (W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2) +
            2 * (W_seq (k + s.val) i j * (w s i - w s j) ^ 2) := fun i j ↦ by
        have hsq : (z k i - z k j) ^ 2 ≤
            2 * (z (k + s.val) i - z (k + s.val) j) ^ 2 + 2 * (w s i - w s j) ^ 2 := by
          have heq : z k i - z k j = (z (k + s.val) i - z (k + s.val) j) - (w s i - w s j) := by
            dsimp [w]; ring
          rw [heq]
          nlinarith [sq_nonneg ((z (k + s.val) i - z (k + s.val) j) + (w s i - w s j))]
        have hmul := mul_le_mul_of_nonneg_left hsq (hnonneg (k + s.val) i j)
        linarith
      have hsum_ij := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_ij i j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ij
      linarith
    calc ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (z k i - z k j) ^ 2
          ≤ ∑ s : Fin (B + 1),
              (2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
                W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2) +
              2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
                W_seq (k + s.val) i j * (w s i - w s j) ^ 2)) :=
            Finset.sum_le_sum fun s _ ↦ hterm_s s
      _ = 2 * (∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2) +
          2 * (∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            W_seq (k + s.val) i j * (w s i - w s j) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := 2), ← Finset.mul_sum (a := 2)]
  have hcomb_eq :
      2 * ((1 / (κ_n * κ_l)) * S_B) +
        2 * (8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn ^ 2 * S_B +
          8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * lamn * P_B) =
        C_inv * S_B + C_psi * P_B := by
    dsimp [C_inv, C_psi]; ring
  calc lam2 * ∑ i : V, ξ_k i ^ 2
        ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, W_B i j * (z k i - z k j) ^ 2 := hA_low
    _ = ∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          W_seq (k + s.val) i j * (z k i - z k j) ^ 2 := hA_eq
    _ ≤ 2 * (∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          W_seq (k + s.val) i j * (z (k + s.val) i - z (k + s.val) j) ^ 2) +
        2 * (∑ s : Fin (B + 1), (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          W_seq (k + s.val) i j * (w s i - w s j) ^ 2) := hA_split
    _ ≤ 2 * ((1 / (κ_n * κ_l)) * S_B) +
          2 * (8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn ^ 2 * S_B +
            8 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * lamn * P_B) :=
        add_le_add (mul_le_mul_of_nonneg_left hC_bound zero_le_two)
          (mul_le_mul_of_nonneg_left hB_bound zero_le_two)
    _ = C_inv * S_B + C_psi * P_B := hcomb_eq

private lemma window_dispersion_descent {V : Type*} [Fintype V]
    {f f' : V → ℝ → ℝ} {b u : ℝ} (hloc : RepairedLocalObjectiveAss f f' b u)
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn)
    {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hnonlin : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l)
    (x₀ : V → ℝ) (η : ℝ) (hη_pos : 0 < η)
    (hη_lt : η * ((B : ℝ) + 1) < stepSizeThreshold κ_n K_n κ_l K_l u lam2 lamn) :
    ∃ θ μ : ℝ, 0 < θ ∧ 0 < μ ∧
      (∀ t : ℕ, totalObjective f (allocSeq f' W_seq g_n g_l η x₀ (t + 1)) ≤
        totalObjective f (allocSeq f' W_seq g_n g_l η x₀ t)) ∧
      (∀ k : ℕ, totalObjective f (allocSeq f' W_seq g_n g_l η x₀ (k + B + 1)) ≤
        totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) -
          μ * ∑ i : V, dispersion f' (allocSeq f' W_seq g_n g_l η x₀ k) i ^ 2) := by
  classical
  have : Nontrivial V := nontrivial_of_uniformSpectralBounds hspec
  rcases hloc with ⟨hu, hconv, hderiv, hlip, hx_opt⟩
  rcases hspec with ⟨h2, hn, hnonneg, hsymm, hWB⟩
  rcases hnonlin with ⟨hnode, hlink⟩
  rcases hnode with ⟨hκn, hKn, hodd_n, hg_n0, hsec_n⟩
  rcases hlink with ⟨hκl, hKl, hodd_l, hg_l0, hsec_l⟩
  have hloc' : RepairedLocalObjectiveAss f f' b u := ⟨hu, hconv, hderiv, hlip, hx_opt⟩
  have hspec' : UniformSpectralBounds W_seq B lam2 lamn := ⟨h2, hn, hnonneg, hsymm, hWB⟩
  have hnonlin' : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l :=
    ⟨⟨hκn, hKn, hodd_n, hg_n0, hsec_n⟩, ⟨hκl, hKl, hodd_l, hg_l0, hsec_l⟩⟩
  have hKn_pos : 0 < K_n := hκn.trans_le hKn
  have hKl_pos : 0 < K_l := hκl.trans_le hKl
  have hn_pos : 0 < lamn := h2.trans_le hn
  have hden_pos : 0 < u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2 := by positivity
  have hη_scaled : η * ((B : ℝ) + 1) * (u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2) < κ_n * κ_l * lam2 :=
    (lt_div_iff₀ hden_pos).mp hη_lt
  have hprod_lt : (κ_n * κ_l * lam2) * (u * η * K_n * K_l * lamn) < κ_n * κ_l * lam2 := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by norm_num
    have h1 : κ_n * K_n ≤ K_n ^ 2 := by nlinarith
    have h2' : κ_l * K_l ≤ K_l ^ 2 := by nlinarith
    have h3 : lam2 * lamn ≤ lamn ^ 2 := by nlinarith
    calc (κ_n * κ_l * lam2) * (u * η * K_n * K_l * lamn)
          = η * 1 * u * (lam2 * lamn) * (κ_n * K_n) * (κ_l * K_l) := by ring
      _ ≤ η * ((B : ℝ) + 1) * u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2 := by gcongr
      _ = η * ((B : ℝ) + 1) * (u * lamn ^ 2 * K_n ^ 2 * K_l ^ 2) := by ring
      _ < κ_n * κ_l * lam2 := hη_scaled
  have huη_lt : u * η * K_n * K_l * lamn < 1 := by
    have hmul : (κ_n * κ_l * lam2) * (u * η * K_n * K_l * lamn) < (κ_n * κ_l * lam2) * 1 := by
      simpa using hprod_lt
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  set θ : ℝ := η * (1 - u * η * K_n * K_l * lamn)
  have hθ_pos : 0 < θ := mul_pos hη_pos (sub_pos.mpr huη_lt)
  set C_inv : ℝ :=
    2 / (κ_n * κ_l) + 16 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * K_n * K_l * lamn ^ 2
  have hC_pos : 0 < C_inv := by positivity
  set μ : ℝ := θ * (lam2 / C_inv)
  have hμ_pos : 0 < μ := mul_pos hθ_pos (div_pos h2 hC_pos)
  refine ⟨θ, μ, hθ_pos, hμ_pos, fun t ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hD_low, _, hstep⟩ := single_step_bounds_at hloc' hspec' hnonlin' η t
      (allocSeq f' W_seq g_n g_l η x₀ t)
    have hD_nn : 0 ≤ ∑ i : V, f' i (allocSeq f' W_seq g_n g_l η x₀ t i) *
        ∑ j : V, W_seq t i j * g_n (g_l (f' i (allocSeq f' W_seq g_n g_l η x₀ t i)) -
          g_l (f' j (allocSeq f' W_seq g_n g_l η x₀ t j))) := by
      refine le_trans ?_ hD_low
      exact mul_nonneg (mul_nonneg hκn.le hκl.le) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hnonneg t i j) (sq_nonneg _)))
    rw [allocSeq_succ]
    linarith [mul_nonneg hθ_pos.le hD_nn]
  · let x : ℕ → V → ℝ := allocSeq f' W_seq g_n g_l η x₀
    let z : ℕ → V → ℝ := fun t i ↦ f' i (x t i)
    let φ : ℕ → V → ℝ := fun t i ↦
      ∑ j : V, W_seq t i j * g_n (g_l (z t i) - g_l (z t j))
    let D : ℕ → ℝ := fun t ↦ ∑ i : V, z t i * φ t i
    let S_B : ℝ := ∑ s : Fin (B + 1), D (k + s.val)
    have htele : totalObjective f (x (k + B + 1)) ≤ totalObjective f (x k) - θ * S_B := by
      have hstep : ∀ s : Fin (B + 1),
          totalObjective f (x (k + s.val + 1)) - totalObjective f (x (k + s.val)) ≤
            -θ * D (k + s.val) := fun s ↦ by
        obtain ⟨_, _, hs⟩ :=
          single_step_bounds_at hloc' hspec' hnonlin' η (k + s.val) (x (k + s.val))
        change totalObjective f (x (k + s.val + 1)) ≤ totalObjective f (x (k + s.val)) -
          θ * D (k + s.val) at hs
        linarith
      have hsum_step := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hstep s
      have htele_sum :
          ∑ s : Fin (B + 1),
            (totalObjective f (x (k + s.val + 1)) - totalObjective f (x (k + s.val))) =
            totalObjective f (x (k + B + 1)) - totalObjective f (x k) := by
        have hdiff := sum_fin_sub (fun r : ℕ ↦ totalObjective f (x (k + r))) (B + 1)
        simpa [add_assoc] using hdiff
      rw [htele_sum, ← Finset.mul_sum] at hsum_step
      linarith
    have hdir := window_dirichlet_lower hloc' hspec' hnonlin' x (fun _ _ ↦ 0) η k
      (fun t i ↦ by simp [x, allocSeq_succ, allocStep_apply])
    have hP0 : (∑ r : Fin (B + 1), ∑ _i : V, (0 : ℝ) ^ 2) = 0 := by simp
    change lam2 * ∑ i : V, dispersion f' (x k) i ^ 2 ≤
      C_inv * S_B + (16 * u ^ 2 * η ^ 2 * ((B : ℝ) + 1) ^ 2 * lamn) *
        (∑ r : Fin (B + 1), ∑ _i : V, (0 : ℝ) ^ 2) at hdir
    rw [hP0, mul_zero, add_zero] at hdir
    have hSB_ge : (lam2 / C_inv) * ∑ i : V, dispersion f' (x k) i ^ 2 ≤ S_B := by
      calc (lam2 / C_inv) * ∑ i : V, dispersion f' (x k) i ^ 2
            = (lam2 * ∑ i : V, dispersion f' (x k) i ^ 2) / C_inv := by ring
        _ ≤ (C_inv * S_B) / C_inv := div_le_div_of_nonneg_right hdir hC_pos.le
        _ = S_B := mul_div_cancel_left₀ S_B hC_pos.ne'
    have hθ_ge : μ * ∑ i : V, dispersion f' (x k) i ^ 2 ≤ θ * S_B := by
      dsimp [μ]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSB_ge hθ_pos.le
    exact htele.trans (sub_le_sub_left hθ_ge (totalObjective f (x k)))

end ConvergenceHelpers

/-! ### 3. Main Convergence Theorem (Theorem 1 / `thm_conv`) -/

section MainConvergence

/-- **Theorem 1 (`thm_conv`, explicit optimizer form)**:
Let Assumptions 1–3 (`RepairedLocalObjectiveAss`, `UniformSpectralBounds`, and
`RepairedNonlinearityAss`) hold, let $\mathbf{x}_0$ be a feasible allocation for Problem
$\mathcal{P}_1$, let $\mathbf{x}^*$ be its unique global minimizer, and let $\eta > 0$ satisfy
$$\eta (B + 1) < \overline{\eta} = \frac{\kappa_n \kappa_l \lambda_2}{u \lambda_n^2 \mathcal{K}_n^2
\mathcal{K}_l^2}.$$
Then the trajectory `x k := allocSeq f' W_seq g_n g_l η x₀ k` generated by Algorithm 1
(`Eq. eq_sol`) maintains sum-preserving feasibility at every iteration, monotonically decreases the
global cost $F(\mathbf{x}(k))$, and converges to $\mathbf{x}^*$ both componentwise and in objective
value. -/
theorem thm_conv_of_optimal {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ} {b u : ℝ}
    (hloc : RepairedLocalObjectiveAss f f' b u)
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn)
    {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hnonlin : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l)
    (x₀ : V → ℝ) (hx₀ : IsFeasibleAllocation b x₀)
    {x_star : V → ℝ} (hx_star : IsOptimalAllocation f b x_star)
    (η : ℝ) (hη_pos : 0 < η)
    (hη_lt : η * ((B : ℝ) + 1) < stepSizeThreshold κ_n K_n κ_l K_l u lam2 lamn) :
    (∀ k : ℕ, IsFeasibleAllocation b (allocSeq f' W_seq g_n g_l η x₀ k)) ∧
      Antitone (fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k)) ∧
      (∀ i : V, Filter.Tendsto (fun k : ℕ ↦ allocSeq f' W_seq g_n g_l η x₀ k i)
        Filter.atTop (nhds (x_star i))) ∧
      Filter.Tendsto (fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k))
        Filter.atTop (nhds (totalObjective f x_star)) := by
  classical
  have : Nontrivial V := nontrivial_of_uniformSpectralBounds hspec
  obtain ⟨_, μ, _, hμ_pos, hstep, hwin⟩ :=
    window_dispersion_descent hloc hspec hnonlin x₀ η hη_pos hη_lt
  rcases hloc with ⟨hu, hconv, hderiv, hlip, _⟩
  have hfeas_all : ∀ k : ℕ, IsFeasibleAllocation b (allocSeq f' W_seq g_n g_l η x₀ k) := fun k ↦ by
    rw [isFeasibleAllocation_iff,
      all_time_feasibility f' W_seq hspec.2.2.2.1 hnonlin.1.2.2.1 g_l η x₀ k]
    exact hx₀
  have hanti : Antitone (fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k)) :=
    antitone_nat_of_succ_le hstep
  have hbdd :
      BddBelow (Set.range fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k)) :=
    ⟨totalObjective f x_star, by rintro _ ⟨k, rfl⟩; exact hx_star.2 _ (hfeas_all k)⟩
  set L : ℝ := ⨅ k : ℕ, totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k)
  have hF_lim :
      Filter.Tendsto (fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k))
        Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hF_shift :
      Filter.Tendsto (fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ (k + B + 1)))
        Filter.atTop (nhds L) := by
    have hcomp := hF_lim.comp (Filter.tendsto_add_atTop_nat (B + 1))
    simpa only [Function.comp_def, ← add_assoc] using hcomp
  have hdiff_lim :
      Filter.Tendsto (fun k : ℕ ↦
        totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) -
          totalObjective f (allocSeq f' W_seq g_n g_l η x₀ (k + B + 1)))
        Filter.atTop (nhds 0) := by
    simpa using hF_lim.sub hF_shift
  have hξ_sq_lim :
      Filter.Tendsto (fun k : ℕ ↦
        ∑ i : V, dispersion f' (allocSeq f' W_seq g_n g_l η x₀ k) i ^ 2)
        Filter.atTop (nhds 0) := by
    have h0 : ∀ k : ℕ, 0 ≤ ∑ i : V, dispersion f' (allocSeq f' W_seq g_n g_l η x₀ k) i ^ 2 :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hupper : ∀ k : ℕ,
        ∑ i : V, dispersion f' (allocSeq f' W_seq g_n g_l η x₀ k) i ^ 2 ≤
          (totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) -
            totalObjective f (allocSeq f' W_seq g_n g_l η x₀ (k + B + 1))) / μ := fun k ↦ by
      rw [le_div_iff₀ hμ_pos, mul_comm]
      linarith [hwin k]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdiff_lim.div_const μ) h0 hupper
  have hξ_lim : ∀ i : V,
      Filter.Tendsto (fun k : ℕ ↦ dispersion f' (allocSeq f' W_seq g_n g_l η x₀ k) i)
        Filter.atTop (nhds 0) := by
    intro i
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hsq_lim :
        Filter.Tendsto (fun k : ℕ ↦
          |dispersion f' (allocSeq f' W_seq g_n g_l η x₀ k) i| ^ 2)
          Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hξ_sq_lim
        (fun _ ↦ sq_nonneg _)
        (fun k ↦ by
          rw [sq_abs]
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have hsqrt := hsq_lim.sqrt
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, abs_abs] using hsqrt
  have hloc' : RepairedLocalObjectiveAss f f' b u := ⟨hu, hconv, hderiv, hlip, ⟨x_star, hx_star⟩⟩
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := sublevel_ball_of_unique_optimal hloc' hx_star zero_lt_one
  let D₀ : ℝ := totalObjective f x₀ - totalObjective f x_star + 1
  have hD₀_def : D₀ = totalObjective f x₀ - totalObjective f x_star + 1 := rfl
  have hD₀_pos : 0 < D₀ := by
    have := hx_star.2 x₀ hx₀
    rw [hD₀_def]; linarith
  let t₀ : ℝ := min 1 (δ₁ / (2 * D₀))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hδ₁_pos (by positivity))
  have ht₀_le : t₀ ≤ 1 := min_le_left _ _
  let R : ℝ := t₀⁻¹
  have hx_bdd : ∀ k : ℕ, ∀ i : V,
      |allocSeq f' W_seq g_n g_l η x₀ k i - x_star i| ≤ R := by
    intro k i
    let z_k : V → ℝ := fun j ↦ (1 - t₀) * x_star j + t₀ * allocSeq f' W_seq g_n g_l η x₀ k j
    have hz_feas : IsFeasibleAllocation b z_k := by
      rw [isFeasibleAllocation_iff]
      have hxs : ∑ j : V, x_star j = b := hx_star.1
      have hxk : ∑ j : V, allocSeq f' W_seq g_n g_l η x₀ k j = b := hfeas_all k
      have hsum : ∑ j : V, ((1 - t₀) * x_star j + t₀ * allocSeq f' W_seq g_n g_l η x₀ k j) =
          (1 - t₀) * ∑ j : V, x_star j + t₀ * ∑ j : V, allocSeq f' W_seq g_n g_l η x₀ k j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum, hxs, hxk]
      ring
    have hFz_le : totalObjective f z_k - totalObjective f x_star < δ₁ := by
      have hterm : ∀ j : V,
          f j (z_k j) ≤
            (1 - t₀) * f j (x_star j) + t₀ * f j (allocSeq f' W_seq g_n g_l η x₀ k j) :=
        fun j ↦ by
          simpa [z_k, smul_eq_mul] using (hconv j).convexOn.2 (Set.mem_univ (x_star j))
            (Set.mem_univ (allocSeq f' W_seq g_n g_l η x₀ k j)) (sub_nonneg.mpr ht₀_le) ht₀_pos.le
            (sub_add_cancel 1 t₀)
      have hconv_sum : totalObjective f z_k ≤
          (1 - t₀) * totalObjective f x_star +
            t₀ * totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) := by
        calc totalObjective f z_k = ∑ j : V, f j (z_k j) := rfl
          _ ≤ ∑ j : V,
                ((1 - t₀) * f j (x_star j) + t₀ * f j (allocSeq f' W_seq g_n g_l η x₀ k j)) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (1 - t₀) * totalObjective f x_star +
                t₀ * totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      have hanti_k : totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) ≤ totalObjective f x₀ :=
        hanti (Nat.zero_le k)
      have hsub_le : totalObjective f z_k - totalObjective f x_star ≤ t₀ * D₀ := by
        have h1 : (1 - t₀) * totalObjective f x_star +
            t₀ * totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) - totalObjective f x_star =
            t₀ * (totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) -
              totalObjective f x_star) := by
          ring
        have h2 : t₀ * (totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) -
            totalObjective f x_star) ≤ t₀ * D₀ := by
          rw [hD₀_def]
          exact mul_le_mul_of_nonneg_left (by linarith) ht₀_pos.le
        linarith
      have htD_lt : t₀ * D₀ < δ₁ := by
        calc t₀ * D₀ ≤ (δ₁ / (2 * D₀)) * D₀ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hD₀_pos.le
          _ = δ₁ / 2 := by field_simp
          _ < δ₁ := half_lt_self hδ₁_pos
      exact hsub_le.trans_lt htD_lt
    have hlt1 := hball₁ z_k hz_feas hFz_le i
    have hz_diff : z_k i - x_star i = t₀ * (allocSeq f' W_seq g_n g_l η x₀ k i - x_star i) := by
      dsimp [z_k]; ring
    rw [hz_diff, abs_mul, abs_of_pos ht₀_pos] at hlt1
    have hinv := mul_le_mul_of_nonneg_left hlt1.le (inv_nonneg.mpr ht₀_pos.le)
    rwa [inv_mul_cancel_left₀ ht₀_pos.ne', mul_one] at hinv
  have hL_eq : L = totalObjective f x_star := by
    let K : Set (V → ℝ) := {y : V → ℝ | ∀ i : V, |y i - x_star i| ≤ R}
    have hK_closed : IsClosed K := by
      have hK_eq : K = ⋂ i : V, {y : V → ℝ | |y i - x_star i| ≤ R} := by
        ext y; simp [K]
      rw [hK_eq]
      exact isClosed_iInter fun i ↦
        isClosed_le (continuous_abs.comp ((continuous_apply i).sub continuous_const))
          continuous_const
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff]
      refine ⟨2 * R, fun x hx y hy ↦ ?_⟩
      rw [dist_pi_le_iff (by positivity)]
      intro i
      calc dist (x i) (y i) = |(x i - x_star i) - (y i - x_star i)| := by rw [Real.dist_eq]; ring_nf
        _ ≤ |x i - x_star i| + |y i - x_star i| := abs_sub _ _
        _ ≤ R + R := add_le_add (hx i) (hy i)
        _ = 2 * R := by ring
    have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hx_bdd
    have hy_feas : IsFeasibleAllocation b y := by
      rw [isFeasibleAllocation_iff]
      have hsum_cont : Continuous (fun z : V → ℝ ↦ ∑ i : V, z i) :=
        continuous_sum_pi Finset.univ (fun i z ↦ z i) fun i _ ↦ continuous_apply i
      have hlim_b : Filter.Tendsto (fun m : ℕ ↦ ∑ i : V, allocSeq f' W_seq g_n g_l η x₀ (φ m) i)
          Filter.atTop (nhds (∑ i : V, y i)) :=
        (hsum_cont.tendsto y).comp hφ_lim
      have hconst_b :
          (fun m : ℕ ↦ ∑ i : V, allocSeq f' W_seq g_n g_l η x₀ (φ m) i) = fun _ ↦ b :=
        funext fun m ↦ hfeas_all (φ m)
      rw [hconst_b] at hlim_b
      exact tendsto_nhds_unique hlim_b tendsto_const_nhds
    have hderiv_cont : ∀ i : V, Continuous (f' i) := fun i ↦
      Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε / (2 * u), by positivity, fun w hw ↦
        (hlip i w z).trans_lt (by rw [mul_comm, ← lt_div_iff₀ (by positivity)]; exact hw)⟩
    have hy_disp : ∀ i : V, dispersion f' y i = 0 := by
      intro i
      have hdisp_cont : Continuous (fun z : V → ℝ ↦ dispersion f' z i) := by
        simp only [dispersion_def]
        exact ((hderiv_cont i).comp (continuous_apply i)).sub
          ((continuous_sum_pi Finset.univ (fun j z ↦ f' j (z j))
            fun j _ ↦ (hderiv_cont j).comp (continuous_apply j)).div_const _)
      have h1 : Filter.Tendsto (fun m : ℕ ↦ dispersion f' (allocSeq f' W_seq g_n g_l η x₀ (φ m)) i)
          Filter.atTop (nhds (dispersion f' y i)) :=
        (hdisp_cont.tendsto y).comp hφ_lim
      have h2 : Filter.Tendsto (fun m : ℕ ↦ dispersion f' (allocSeq f' W_seq g_n g_l η x₀ (φ m)) i)
          Filter.atTop (nhds 0) :=
        (hξ_lim i).comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hy_opt : IsOptimalAllocation f b y :=
      (dispersion_eq_zero_iff_optimal hconv hderiv hy_feas).mp hy_disp
    have hy_eq : y = x_star := optimal_unique_of_strictConvex hconv hderiv hy_opt hx_star
    have hF_cont : Continuous (totalObjective f) :=
      continuous_sum_pi Finset.univ (fun i z ↦ f i (z i)) fun i _ ↦
        (continuous_iff_continuousAt.mpr fun z ↦
          (hderiv i z).continuousAt).comp (continuous_apply i)
    have hlim_L :
        Filter.Tendsto (fun m : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ (φ m)))
          Filter.atTop (nhds L) :=
      hF_lim.comp hφ_mono.tendsto_atTop
    have hlim_Fy :
        Filter.Tendsto (fun m : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ (φ m)))
          Filter.atTop (nhds (totalObjective f y)) :=
      (hF_cont.tendsto y).comp hφ_lim
    rw [tendsto_nhds_unique hlim_L hlim_Fy, hy_eq]
  rw [hL_eq] at hF_lim
  refine ⟨hfeas_all, hanti, fun i ↦ ?_, hF_lim⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hball⟩ := sublevel_ball_of_unique_optimal hloc' hx_star hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hF_lim δ hδ_pos
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hk_le : totalObjective f x_star ≤ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k) :=
    hx_star.2 _ (hfeas_all k)
  have hk_dist := hK₀ k hk
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_le)] at hk_dist
  exact hball (allocSeq f' W_seq g_n g_l η x₀ k) (hfeas_all k) hk_dist i

/-- **Theorem 1 (`thm_conv`)**:
Let Assumptions 1–3 (`RepairedLocalObjectiveAss`, `UniformSpectralBounds`, and
`RepairedNonlinearityAss`) hold, let $\mathbf{x}_0$ be a feasible allocation for Problem
$\mathcal{P}_1$, and let $\eta > 0$ satisfy
$$\eta (B + 1) < \overline{\eta} = \frac{\kappa_n \kappa_l \lambda_2}{u \lambda_n^2 \mathcal{K}_n^2
\mathcal{K}_l^2}.$$
Then Problem $\mathcal{P}_1$ admits a unique optimal solution $\mathbf{x}^*$, the trajectory
`allocSeq f' W_seq g_n g_l η x₀ k` remains feasible for all $k \in \mathbb{N}$ with non-increasing
cost $k \mapsto F(\mathbf{x}(k))$, and $\mathbf{x}(k) \to \mathbf{x}^*$ as $k \to \infty$. -/
theorem thm_conv {V : Type*} [Fintype V] {f f' : V → ℝ → ℝ} {b u : ℝ}
    (hloc : RepairedLocalObjectiveAss f f' b u)
    {W_seq : ℕ → Matrix V V ℝ} {B : ℕ} {lam2 lamn : ℝ}
    (hspec : UniformSpectralBounds W_seq B lam2 lamn)
    {g_n g_l : ℝ → ℝ} {κ_n K_n κ_l K_l : ℝ}
    (hnonlin : RepairedNonlinearityAss g_n g_l κ_n K_n κ_l K_l)
    (x₀ : V → ℝ) (hx₀ : IsFeasibleAllocation b x₀)
    (η : ℝ) (hη_pos : 0 < η)
    (hη_lt : η * ((B : ℝ) + 1) < stepSizeThreshold κ_n K_n κ_l K_l u lam2 lamn) :
    ∃ x_star : V → ℝ, IsOptimalAllocation f b x_star ∧
      (∀ y : V → ℝ, IsOptimalAllocation f b y → y = x_star) ∧
      (∀ k : ℕ, IsFeasibleAllocation b (allocSeq f' W_seq g_n g_l η x₀ k)) ∧
      Antitone (fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k)) ∧
      (∀ i : V, Filter.Tendsto (fun k : ℕ ↦ allocSeq f' W_seq g_n g_l η x₀ k i)
        Filter.atTop (nhds (x_star i))) ∧
      Filter.Tendsto (fun k : ℕ ↦ totalObjective f (allocSeq f' W_seq g_n g_l η x₀ k))
        Filter.atTop (nhds (totalObjective f x_star)) := by
  obtain ⟨x_star, hx_star⟩ := hloc.2.2.2.2
  have huniq : ∀ y : V → ℝ, IsOptimalAllocation f b y → y = x_star :=
    fun y hy ↦ optimal_unique_of_strictConvex hloc.2.1 hloc.2.2.1 hy hx_star
  obtain ⟨hfeas_all, hanti, hlim_x, hlim_F⟩ :=
    thm_conv_of_optimal hloc hspec hnonlin x₀ hx₀ hx_star η hη_pos hη_lt
  exact ⟨x_star, hx_star, huniq, hfeas_all, hanti, hlim_x, hlim_F⟩

end MainConvergence

/-! ### 4. Spanning-Tree Step-Size Bound -/

section SpanningTree

/-- **Spanning-tree step-size threshold bound** (`drop_comm.tex` line 272):
if every $(B + 1)$-step union matrix $W_B(k) = \sum_{s=0}^{B} W_{\mathrm{seq}}(k + s)$ dominates
$w_{\min} > 0$ on every edge of a spanning tree $T$ (`SimpleGraph.IsTree T`), and every vertex
out-weight of $W_B(k)$ is at most $d_{\max} > 0$, then `UniformSpectralBounds` holds with
$\lambda_2 = w_{\min} \lambda_2(T) > 0$ and $\lambda_n = 2 d_{\max}$, giving an explicit
spanning-tree lower bound on $\overline{\eta}$. -/
theorem spanning_tree_stepSizeThreshold_le {V : Type*} [Fintype V] [Nontrivial V]
    (W_seq : ℕ → Matrix V V ℝ) (B : ℕ) (hnonneg : ∀ k : ℕ, ∀ i j : V, 0 ≤ W_seq k i j)
    (hsymm : ∀ k : ℕ, (W_seq k).IsSymm) (T : SimpleGraph V) (hT : T.IsTree)
    {wmin dmax : ℝ} (hwmin : 0 < wmin) (hdmax : 0 < dmax)
    (hcover : ∀ k : ℕ, ∀ x y : V, T.Adj x y → wmin ≤ (∑ s : Fin (B + 1), W_seq (k + s.val)) x y)
    (hdeg : ∀ k : ℕ, ∀ v : V, (∑ s : Fin (B + 1), W_seq (k + s.val)).outWeight v ≤ dmax)
    {κ_n K_n κ_l K_l u : ℝ} (hκn : 0 < κ_n) (hKn : κ_n ≤ K_n) (hκl : 0 < κ_l) (hKl : κ_l ≤ K_l)
    (hu : 0 < u) :
    let lam2_T : ℝ := wmin * T.algebraicConnectivity
    let lamn_T : ℝ := 2 * dmax
    UniformSpectralBounds W_seq B lam2_T lamn_T ∧
      ∀ lam2 lamn : ℝ,
        (∀ k : ℕ, lam2 ≤ (∑ s : Fin (B + 1), W_seq (k + s.val)).algebraicConnectivity) →
        (∀ k : ℕ, (∑ s : Fin (B + 1), W_seq (k + s.val)).maxLapEigenvalue ≤ lamn) →
        lam2_T ≤ lam2 → lamn ≤ lamn_T →
        stepSizeThreshold κ_n K_n κ_l K_l u lam2_T lamn_T ≤
          stepSizeThreshold κ_n K_n κ_l K_l u lam2 lamn := by
  intro lam2_T lamn_T
  let W_B : ℕ → Matrix V V ℝ := fun k ↦ ∑ s : Fin (B + 1), W_seq (k + s.val)
  have hWB_nn : ∀ k : ℕ, ∀ i j : V, 0 ≤ W_B k i j := fun k i j ↦ by
    dsimp [W_B]; rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun s _ ↦ hnonneg (k + s.val) i j
  have hWB_bal : ∀ k : ℕ, (W_B k).IsWeightBalanced :=
    fun k ↦ unionMatrix_isWeightBalanced W_seq hsymm k (B + 1)
  have hT_pos : 0 < T.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected T).mpr hT.connected
  have hlam2_T_pos : 0 < lam2_T := mul_pos hwmin hT_pos
  have h2_le : ∀ k : ℕ, lam2_T ≤ (W_B k).algebraicConnectivity := fun k ↦
    Matrix.mul_algebraicConnectivity_le_of_adj_le T (hWB_nn k) hwmin.le (hcover k)
  have hn_le : ∀ k : ℕ, (W_B k).maxLapEigenvalue ≤ lamn_T := fun k ↦
    Matrix.maxLapEigenvalue_le_two_mul_of_forall_outWeight_le (hWB_nn k) (hWB_bal k) hdmax.le
      (hdeg k)
  have h2n : lam2_T ≤ lamn_T := by
    calc lam2_T ≤ (W_B 0).algebraicConnectivity := h2_le 0
      _ ≤ (W_B 0).maxLapEigenvalue :=
            Matrix.algebraicConnectivity_le_maxLapEigenvalue (hWB_nn 0) (hWB_bal 0)
      _ ≤ lamn_T := hn_le 0
  refine ⟨⟨hlam2_T_pos, h2n, hnonneg, hsymm, fun k ↦ ⟨h2_le k, hn_le k⟩⟩,
    fun lam2 lamn _ hmax_le h22 hnn ↦ ?_⟩
  have hKn_pos : 0 < K_n := hκn.trans_le hKn
  have hKl_pos : 0 < K_l := hκl.trans_le hKl
  have hlam2_pos : 0 < lam2 := hlam2_T_pos.trans_le h22
  have hlamn_pos : 0 < lamn :=
    hlam2_T_pos.trans_le ((h2_le 0).trans
      ((Matrix.algebraicConnectivity_le_maxLapEigenvalue (hWB_nn 0) (hWB_bal 0)).trans (hmax_le 0)))
  simp only [stepSizeThreshold_def]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h22 (by positivity))
    (by positivity) (by gcongr)


end SpanningTree

end Papers.arxiv_2208_14116
